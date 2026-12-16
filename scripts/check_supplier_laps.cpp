// Verify all selected schedules against physical positions recovered
// from the independent direction tape. Recompute zero-deficit records
// from turn equality and lap parity, with no phase information.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Num=std::int64_t;
constexpr int H=4096,W=2*H;
void require(bool ok) { if(!ok) throw std::runtime_error("assignment mismatch"); }
using Row=std::vector<Num>;
using Data=std::map<int,std::vector<Row>>;
Data table(std::string name,int cols) {
    std::ifstream f(name);
    std::string line;
    require(bool(std::getline(f,line)) && line.find("area,")==0);
    Data result;
    while(std::getline(f,line)) {
        std::replace(line.begin(),line.end(),',',' ');
        std::istringstream in(line);
        Row row(cols);
        for(auto& x:row) require(bool(in>>x));
        result[int(row[0])].push_back(row);
    }
    require(f.eof() && result.size()==719);
    return result;
}
int pos(int x,int y) {
    require(std::abs(x)<H-1 && std::abs(y)<H-1);
    return (H+y)*W+(H+x);
}
struct State {
    int n=0,lap=-1,at=-1;
    unsigned char turn=0,kind=0;
};
struct Pair {
    int x,piece,prior,opening,from,to;
};
struct Line {
    int size=0,latest=-1,prior=-1;
    std::vector<Pair> hits;
};
struct Audit {
    std::vector<State> g=std::vector<State>(W*W);
    std::vector<Line> line=std::vector<Line>(2*W);
    std::vector<int> path,starts,touched;
    Num base=0;

    void read(std::istream& tape,const Row& pose) {
        base=pose[1]; int x=pose[3],y=pose[4],h=pose[5],bits=0;
        starts.push_back(0);
        for(int j=0;j<pose[2]-base;++j) {
            if(j%8==0) {bits=tape.get(); require(bits>=0);}
            int r=(bits&1)?1:3;bits>>=1;
            int z=pos(x,y),p=int(starts.size())-1;
            path.push_back(z);
            h=(h+r)%4;
            int k=h%2?H+x:W+H+y;
            Line& l=line[k]; State& a=g[z];
            if(!a.n++) {++l.size;touched.push_back(z);}
            if(l.latest!=p) {l.prior=l.latest;l.latest=p;}
            if(a.turn/4==r && k!=W+H-1) {
                bool same=(p-a.lap)%2!=0;
                require(same==(a.turn%4==h));
                if(same) {
                    bool out=h%2 ? (h==1? x>0:x<=0) : (h==0? y>=0:y< -1);
                    l.hits.push_back({out?z:-z,p,l.prior,a.lap,a.at,j});
                }
            }
            a.turn=4*r+h;a.lap=p;a.at=j;
            x+=(h==1)-(h==3); y+=(h==0)-(h==2);
            if(!x && !y && !h) starts.push_back(j+1);
        }
        require(!bits && x==pose[6] && y==pose[7] && h==pose[8]);
    }
    // Reconstruct the overlap table directly from the four neighbouring
    // clocks. A lap counts at most once for any given destination.
    void overlap(const Row& scan,const Row& totals,const std::vector<bool>& blocked) {
        std::map<int,int> freq;
        int count=0,eligible=0,rich=0,largest=0;
        for(int x:touched) { g[x].lap=-1; g[x].at=-1; }
        std::set<int> covered;
        std::vector<std::pair<int,int>> pairs;
        for(int j=0;j<int(starts.size());++j) {
            int stop=j+1<int(starts.size())?starts[j+1]:int(path.size());
            if(blocked[j]) {
                for(int t=starts[j];t<stop;++t) {
                    auto& s=g[path[t]];
                    if(s.n<=32 && covered.insert(path[t]).second) ++count;
                }
                continue;
            }
            if(!j || j+1==int(starts.size())) continue;
            bool any=false;
            pairs.clear();
            for(int t=starts[j];t<stop;++t) {
                auto& s=g[path[t]];
                if(s.lap==j) {
                    if(s.turn) any=true;
                    if(s.kind==1 || s.kind==2) pairs.emplace_back(s.at,t);
                }
                s.lap=j;
                s.at=t;
            }
            if(!any) continue;
            ++eligible;
            std::set<int> found;
            for(auto [u,v]:pairs) for(int t:{u-1,u+1,v-1,v+1}) {
                if(g[path[t]].kind==g[path[u]].kind+1) found.insert(path[t]);
            }
            rich+=!found.empty();
            largest=std::max(largest,int(found.size()));
            for(int z:found) ++freq[z];
        }
        require(count==scan[4] && Num(freq.size())==scan[17] && largest==scan[20]);
        Row result={scan[0],scan[3],eligible,rich,Num(freq.size()),0,0,0,0,0,0,0,0};
        for(auto [z,n]:freq) {
            require(n<=g[z].n);
            int c=std::min(n,4);
            result[5]+=n; result[6]+=n*n; result[7]=std::max(result[7],Num(n));
            if(n<=3) ++result[7+n];
            result[11]+=c; result[12]+=c*c;
        }
        require(totals==result);
    }
    void check(int m,const Row& scan,const Row& totals,const std::vector<Row>& records,
               const std::vector<Row>& laps,const std::vector<Row>& sites) {
        require(scan[1]==base && scan[2]==base+Num(path.size()) && scan[7]==Num(records.size()));
        int home=pos(0,0);
        require(g[home].n>32);
        std::vector<int> stack{home};
        g[home].kind=1;
        while(!stack.empty()) {
            int x=stack.back();stack.pop_back();
            for(int d:{1,-1,W,-W}) if(!g[x+d].kind && g[x+d].n>32) {
                g[x+d].kind=1; stack.push_back(x+d);
            }
        }
        for(int layer:{2,3}) {
            int count=0;
            for(int x:touched) {
                if(g[x].n>32 || g[x].kind) continue;
                for(int d:{1,-1,W,-W}) if(g[x+d].kind==layer-1) {
                    g[x].kind=layer; ++count; break;
                }
            }
            require(count==scan[layer+3]);
        }
        std::map<Num,Row> claims;
        std::map<int,int> need;
        std::set<std::pair<int,int>> permitted;
        std::vector<bool> blocked(starts.size());
        for(int x:touched) g[x].turn=0;
        for(auto r:records) {
            require(claims.emplace(r[9],r).second);
            g[pos(r[4],r[5])].turn=1;
        }
        int units=0;
        for(auto& l:line) {
            int score=0,peak=l.size/8;
            for(size_t i=0,j;i<l.hits.size();i=j) {
                int p=l.hits[i].piece,f=0,q=0;
                std::vector<Pair> older;
                for(j=i;j<l.hits.size() && l.hits[j].piece==p;++j) {
                    auto r=l.hits[j];
                    if(r.x<0) {++q;continue;}
                    ++f;
                    if(g[r.x].n>32 && r.opening<r.prior) older.push_back(r);
                }
                int h=int(older.size());
                if(score==peak && h>q) {
                    int group=-1;
                    for(auto r:older) {
                        auto row=claims.at(base+r.from);
                        if(group<0) group=row[1];
                        require(row[1]==group && row[2]==h && row[3]==q && pos(row[4],row[5])==r.x);
                        require(row[6]==r.opening && row[7]==r.prior && row[8]==p && row[10]==base+r.to);
                        require(permitted.emplace(group,r.x).second);
                        for(int j=r.opening;j<=p;++j) blocked[j]=true;
                        claims.erase(base+r.from);
                    }
                    require(need.emplace(group,h-q).second);
                    units+=h-q;
                }
                score+=f-q; peak=std::max(peak,score);
            }
            l=Line{};
        }
        require(claims.empty() && units==scan[3] && units==int(laps.size()));
        overlap(scan,totals,blocked);
        std::map<int,int> picked;
        auto verify=[&](int j,int x,Num t,Num u) {
            require(j>0 && j+1<int(starts.size()) && t>=base+starts[j] && t<u && u<base+starts[j+1]);
            require(path[t-base]==x && path[u-base]==x);
        };
        for(auto r:laps) {
            int i=r[1],x=pos(r[2],r[3]),j=r[4];
            require(need.at(i)-- >0 && permitted.erase({i,x}) && picked.emplace(j,0).second);
            verify(j,x,r[7],r[8]);
            require(!blocked[j] && base+starts[j]==r[5] && base+starts[j+1]==r[6]);
        }
        for(auto f:need) require(!f.second);
        std::set<int> distinct;
        int total[2]={};
        for(auto r:sites) {
            int j=r[1],x=pos(r[2],r[3]),z=pos(r[7],r[8]),k=r[6];
            verify(j,x,r[4],r[5]);
            require((k==1 || k==2) && g[x].kind==k && g[z].kind==k+1 && g[z].n==r[9]);
            require(distinct.insert(z).second);
            ++picked.at(j); ++total[k-1];
            int u=r[4]-base,v=r[5]-base;
            require(path[u-1]==z || path[u+1]==z || path[v-1]==z || path[v+1]==z);
        }
        for(auto f:picked) require(f.second==units);
        require(total[0]==scan[22] && total[1]==scan[23] && total[0]+total[1]==units*units);
        std::cout<<m<<','<<units<<','<<records.size()<<','<<picked.size()<<','<<total[0]<<','<<total[1]<<'\n';
        for(int c:touched) g[c]=State{};
        path.clear();starts.clear();touched.clear();
    }
};
}
int main(int argc,char** argv) {
    require(argc==3);
    std::string dir=argv[1],e=argv[2];
    auto repeat=table(e+"/spread_repeats.csv",13);
    auto poses=table(dir+"/poses.csv",9),scan=table(e+"/spread_scan.csv",24),
         records=table(e+"/spread_records.csv",11),laps=table(e+"/spread_laps.csv",9),
         sites=table(e+"/spread_sites.csv",10);
    std::ifstream tape(dir+"/turns.bin",std::ios::binary);
    Audit a;
    std::cout<<"area,H,offers,laps,first,second\n";
    for(auto& pair:poses) {
        int m=pair.first;
        require(pair.second.size()==1 && scan.at(m).size()==1);
        a.read(tape,pair.second.front());
        a.check(m,scan.at(m).front(),repeat.at(m).front(),records.at(m),laps.at(m),sites.at(m));
    }
    require(tape.get()==-1 && bool(std::cout.flush()));
}
