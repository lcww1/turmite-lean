// Independent tape audit. Infer openings from turns and predict the
// sign at the next visit from lap parity. Record each contact on each line.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
constexpr int H=4096,W=H*2;
using Clock=std::uint64_t;
void require(bool ok) { if(!ok) throw std::runtime_error("record mismatch"); }

struct Match { int lap,cell,opened; };
struct Line { int sites=0; std::vector<Match> hits; std::vector<int> contact,reach,added,shared; };
struct Site { int lap=-1; unsigned char code=0; };
struct Audit {
    std::vector<Site> last=std::vector<Site>(W*W);
    std::vector<Line> lines=std::vector<Line>(2*W);
    Clock time;
    int x,y,h,r=0;
    Audit(int x0,int y0,int h0,Clock a):time(a),x(x0),y(y0),h(h0) {}
    void read(int d) {
        require(0<=d && d<4 && std::abs(x)<H && std::abs(y)<H);
        int turn=(d-h+4)%4,cell=(H+y)*W+H+x;
        require(turn%2==1);
        int k=d%2?H+x:W+H+y;
        auto& l=lines[k];
        auto& prev=last[cell];
        if(!prev.code) ++l.sites;
        bool inward=d%2 ? (d==1?x<=0:x>0) : (d==0?y< -1:y>=0);
        if(l.contact.empty() || l.contact.back()!=r) {
            l.contact.push_back(r); l.added.push_back(0); l.shared.push_back(0);
        }
        if(prev.lap!=r) {
            bool same=l.contact.size()>1 && prev.lap==l.contact[l.contact.size()-2];
            if(same) ++l.shared.back(); else ++l.added.back();
        }
        if(!inward && (l.reach.empty() || l.reach.back()!=r)) l.reach.push_back(r);
        if(prev.code/4==turn && k!=W+H-1) {
            bool odd=(r-prev.lap)%2==1;
            int old=prev.code%4;
            require(odd==(old==d));
            if(odd) {
                bool plus=old%2 ? (old==1?x>0:x<=0) : (old==0?y>=0:y< -1);
                l.hits.push_back({r,plus?cell:-cell,prev.lap});
            }
        }
        prev.code=turn*4+d; prev.lap=r;
        x+=(d==1)-(d==3); y+=(d==0)-(d==2); h=d;
        ++time;
        if(x==0 && y==0 && h==0) ++r;
    }
    void report(int area,std::ostream& events) {
        int A=0,D=0,recent=0,remote=0,miss=0,graze=0,crossed=0,recentA=0;
        int paid=0,all=0,fromRecord=0,earlier=0,opened=0,back=0;
        auto prior=[](const std::vector<int>& v,int i) {
            auto it=std::lower_bound(v.begin(),v.end(),i);
            return it==v.begin()?-1:*--it;
        };
        for(int k=0;k<2*W;++k) {
            auto& l=lines[k];
            int score=0,high=l.sites/8,lastChange=-1,lastRecord=-1;
            for(size_t i=0,e;i<l.hits.size();i=e) {
                int j=l.hits[i].lap,p=0,q=0;
                for(e=i;e<l.hits.size() && l.hits[e].lap==j;++e)
                    if(l.hits[e].cell>0) ++p; else ++q;
                if(p>q && score==high) {
                    int b=lastChange,contact=prior(l.contact,j),reach=prior(l.reach,j);
                    size_t pos=std::lower_bound(l.contact.begin(),l.contact.end(),j)-l.contact.begin();
                    int added=l.added.at(pos),shared=l.shared.at(pos);
                    require(p+q<=added+shared);
                    if((j-contact)%2==0) require(p+q<=added);
                    int co=0,on=0,pre=0,n=0;
                    for(size_t t=i;t<e;++t) {
                        auto u=l.hits[t];
                        if(u.cell<0) continue;
                        require(u.opened<=reach && reach<=contact);
                        co+=u.opened==contact;
                        on+=u.opened==b;
                        pre+=u.opened<b;
                        n+=u.opened>b;
                    }
                    require(co<=shared && p-co<=added);
                    A+=p-q; recentA+=std::min(co,p-q);
                    if(b>=0 && b==lastRecord && b+1<j) {
                        int gain=p-q;
                        D+=gain; ++all;
                        recent+=std::min(co,gain); remote+=std::max(0,gain-co);
                        if(contact==b) miss+=gain;
                        else if(reach==b) graze+=gain;
                        else crossed+=gain;
                        paid+=on+pre; fromRecord+=on; earlier+=pre; opened+=n; back+=q;
                        if(area==2538664) events<<j<<','<<(k<W?'x':'y')<<','<<(k%W-H)<<','<<b
                            <<','<<contact<<','<<reach<<','<<p<<','<<q<<','<<on+pre<<','<<on
                            <<','<<pre<<','<<co<<','<<added<<','<<shared<<'\n';
                    }
                }
                score+=p-q;
                if(score>high) {high=score; lastRecord=j;}
                if(p!=q) lastChange=j;
            }
        }
        std::cout<<area<<','<<A<<','<<D<<','<<all<<','<<miss<<','<<graze<<','<<crossed
                 <<','<<paid<<','<<fromRecord<<','<<earlier<<','<<opened<<','<<back
                 <<','<<recent<<','<<remote<<','<<recentA<<','<<A-recentA<<'\n';
    }
};
// Find two cases outside the archived tapes by area alone on
// an independently initialized board, using the positive-y-down layout.
void stress(int target,Clock opening,Clock closing,std::ostream& events) {
    std::vector<unsigned char> board(W*W);
    constexpr int jump[4]={-W,1,W,-1};
    int c=W*H+H,h=0,m=0;
    for(Clock j=0;;++j) {
        require(c>=W && c<W*(W-1) && c%W!=0 && c%W!=W-1);
        auto& s=board[c];
        if(!s) {++m; s=1;}
        h=(h+(s<3?3:1))%4;
        s=s%4+1;
        c+=jump[h];
        if(m!=target) continue;
        require(j+1==opening);
        Audit a(c%W-H,H-c/W,h,j+1);
        while(board[c]) {
            require(c>=W && c<W*(W-1) && c%W!=0 && c%W!=W-1);
            auto& v=board[c];
            h=(h+(v<3?3:1))%4;
            a.read(h);
            v=v%4+1;
            c+=jump[h];
            ++j;
        }
        require(j+1==closing);
        a.report(m,events);
        return;
    }
}
}
int main(int argc,char** argv) {
    require(argc==3);
    std::string dir=argv[1];
    std::ifstream file(dir+"/windows.txt");
    std::ofstream events;
    events.exceptions(std::ios::failbit|std::ios::badbit);
    events.open(std::string(argv[2])+"/contacts.csv");
    events<<"piece,axis,coordinate,record,contact,reach,outward,inward,carried,on_record,older,on_contact,added,shared\n";
    Clock key,a,b;
    int m,x,y,h,n=0;
    std::cout<<"area,A,D,records,miss,grazed,crossed,carried,on_record,older,new,inward,recent,remote,recent_A,remote_A\n";
    while(file>>key>>a>>b>>m>>x>>y>>h) {
        std::ifstream tape(dir+"/"+std::to_string(key)+".bin",std::ios::binary);
        Audit check(x,y,h,a);
        for(Clock j=a;j<b;j++) check.read(tape.get());
        require(tape.get()==-1);
        check.report(m,events);
        ++n;
    }
    require(n==4);
    std::cout.flush();
    stress(204,3841,4091,events);
    stress(1434966,9340743729ULL,9346843321ULL,events);
    events.close();
    require(bool(std::cout.flush()));
}
