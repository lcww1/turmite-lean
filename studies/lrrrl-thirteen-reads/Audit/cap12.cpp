// C++17. Enumerate visible clockwise-room histories and eliminate
// histories without four compatible sides. Reads a text certificate. No solver.
#include <fstream>
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
#ifdef NDEBUG
#error Enable assertions
#endif

// A label records a,b for successive entries/exits and the number
// of visible passes before switch 5 or 10. Trailing passes stay separate.
map<string,int> number;
vector<string> label;
int code(const string &s){
    auto [it,added]=number.emplace(s,(int)label.size());
    if(added)label.push_back(s);
    return it->second;
}
string opposite(string s){
    for(char &c:s)c=(c=='a'?'b':c=='b'?'a':'3'-(c-'0'));
    return s;
}

struct Side {
    int src,dst;   // second label complemented
    int len;
    unsigned word; // bit i is one for a switch at the second endpoint
    vector<int> choices;
};
struct Detail {
    int side;
    unsigned linked;   // bit i: next switch ends this same run
    unsigned external; // bit i: a private switch intervenes BEFORE switch i
    int startTail,endTail;
};
struct Room {array<int,4> sides; int heavy;};
vector<Side> sides;
vector<Detail> details;
vector<Room> rooms;
unordered_map<uint64_t,int> sideIndex,detailIndex;
string history[4];
int tail[4];
vector<int> switches;
int makeSide(int j){
    int k=(j+1)%4;
    int u=code(history[j]),v=code(opposite(history[k]));
    int last=-1,n=0;
    unsigned word=0,linked=0,external=0;
    for(int r=0;r<(int)switches.size();r++){
        if(switches[r]!=j && switches[r]!=k)continue;
        if(switches[r]==k)word|=1u<<n;
        if(n>0){
            if(r!=last+1)external|=1u<<n;
            else if(last%2==0)linked|=1u<<(n-1);
        }
        ++n;last=r;
    }
    assert(n<=10 && u<1024 && v<1024);
    uint64_t key=((u*1024ULL+v)*1024+word)*16+n;
    auto [a,add]=sideIndex.emplace(key,(int)sides.size());
    if(add)sides.push_back({u,v,n,word,{}});
    int s=a->second;
    uint64_t detailKey=(((s*1024ULL+linked)*1024+external)*4+tail[j])*4+tail[k];
    auto [b,more]=detailIndex.emplace(detailKey,(int)details.size());
    if(more)details.push_back({s,linked,external,tail[j],tail[k]});
    return b->second;
}

void visit(int due=-1){
    if(due<0){
        Room room{};
        for(int j=0;j<4;j++){
            room.sides[j]=makeSide(j);
            room.heavy+=history[j].size()>=3;
        }
        rooms.push_back(room);
    }
    // Fix the first entry at zero by rotation. Try a pass before a switch.
    int first=(due<0?0:due),stop=(due>=0?due+1:switches.empty()?1:4);
    for(int j=first;j<stop;j++){
        size_t n=history[j].size();
        if(n==7){
            if(due>=0 && tail[j]<1){
                ++tail[j];visit((j+1)%4);--tail[j];
            }
            continue;
        }
        bool triple=(n==1||n==4);
        if(triple&&due>=0&&tail[j]<3){
            ++tail[j];visit((j+1)%4);--tail[j];
        }
        int saved=tail[j];
        if(triple)history[j]+=char('0'+saved);
        tail[j]=0;
        history[j]+=(due<0?'a':'b');
        switches.push_back(j);
        visit(due<0?(j+1)%4:-1);
        switches.pop_back();
        history[j].resize(n);
        tail[j]=saved;
    }
}

// Indices of the next switch in each of the four lists. Side i
// meets side i+1 at endpoint 1 of i and endpoint 0 of i+1.
using Quad=array<int,4>;
bool ready(const Side &s,int p,int end){
    return p<s.len && int(s.word>>p&1)==end;
}
// Delete one whole forced chain, never pausing between joined switches.
// When a room is reached twice in one chain no external switch can
// have intervened. Try every possible start. Any successful chain can
// be taken first because it consumes prefixes of the four lists.
bool fits(int a,int b,int c,int d){
    const Detail* f[]={&details[a],&details[b],&details[c],&details[d]};
    const Side* e[4];
    int remaining=0;
    for(int i=0;i<4;i++){
        e[i]=&sides[f[i]->side];
        remaining+=e[i]->len;
    }
    Quad p{};
    while(remaining){
        bool found=false;
        for(int i=0;i<4&&!found;i++){
            int j=(i+1)%4;
            if(!ready(*e[i],p[i],1)||!ready(*e[j],p[j],0))continue;
            Quad q=p;
            int left=i,right=j;
            while(true){
                if(!ready(*e[left],q[left],1)||!ready(*e[right],q[right],0))break;
                if(q[left]!=p[left] && (f[left]->external>>q[left]&1))break;
                if(q[right]!=p[right] && (f[right]->external>>q[right]&1))break;
                bool x=(f[left]->linked>>q[left]++)&1;
                bool y=(f[right]->linked>>q[right]++)&1;
                assert(!x||!y);
                if(!x&&!y){
                    for(int k=0;k<4;k++)remaining-=q[k]-p[k];
                    p=q;found=true;break;
                }
                // The destination has a compulsory exit at one of its two
                // internal ports. That exit fixes the next pair of rooms.
                int dest=x?left:right;
                if(e[dest]->word>>q[dest]&1){
                    left=dest;right=(dest+1)%4;
                }else{
                    right=dest;left=(dest+3)%4;
                }
            }
        }
        if(!found)return false;
    }
    return true;
}

vector<vector<int>> outgoing,closing;
int N;
void indexLive(const vector<int>&live){
    vector<char> used(details.size());
    for(int r:live)for(int k:rooms[r].sides)used[k]=true;
    for(auto &e:sides)e.choices.clear();
    for(int k=0;k<(int)details.size();k++)if(used[k])
        sides[details[k].side].choices.push_back(k);
    outgoing.assign(N,{});closing.assign(N*N,{});
    for(int i=0;i<(int)sides.size();i++){
        const auto &s=sides[i];if(s.choices.empty())continue;
        outgoing[s.src].push_back(i);closing[s.src*N+s.dst].push_back(i);
    }
}

// For the first few rounds use just the interleaved switches. The
// four lists admit a common order iff repeated head matching empties them.
bool ordered(int a,int b,int c,int d){
    const Side* s[]={&sides[a],&sides[b],&sides[c],&sides[d]};
    Quad p{};
    for(;;){
        bool change=false;
        for(int i=0;i<4;i++){
            int j=(i+1)%4;
            if(ready(*s[i],p[i],1)&&ready(*s[j],p[j],0)){
                ++p[i];++p[j];change=true;
            }
        }
        if(!change)break;
    }
    for(int i=0;i<4;i++)if(p[i]!=s[i]->len)return false;
    return true;
}
bool match(int a,int b){return details[a].endTail+details[b].startTail<=(label[sides[details[b].side].src].size()==7?1:3);}
int mixed(const vector<int>&s){
    int m=0;for(int i:s)m+=rooms[i].heavy%4!=0;return m;
}
void reduce(vector<int>&live,bool physical){
    indexLive(live);
    vector<char> ok(details.size());
    vector<int> need(sides.size());
    for(int i=0;i<(int)sides.size();i++)need[i]=(int)sides[i].choices.size();
    auto mark=[&](int t){if(!ok[t]){ok[t]=1;--need[details[t].side];}};
    for(int a=0;a<(int)sides.size();a++){
        const auto &x=sides[a];if(x.choices.empty())continue;
        for(int b:outgoing[x.dst])if(b>=a)
        for(int c:outgoing[sides[b].dst])if(c>=a)
        for(int d:closing[sides[c].dst*N+x.src])if(d>=a){
            if(!(need[a]||need[b]||need[c]||need[d]))continue;
            if(!ordered(a,b,c,d))continue;
            if(!physical){
                for(int i:{a,b,c,d})for(int k:sides[i].choices)mark(k);
                continue;
            }
            for(int i:x.choices)
            for(int j:sides[b].choices)if(match(i,j))
            for(int k:sides[c].choices)if(match(j,k))
            for(int l:sides[d].choices)if(match(k,l)&&match(l,i)){
                if(ok[i]&&ok[j]&&ok[k]&&ok[l])continue;
                if(fits(i,j,k,l)){mark(i);mark(j);mark(k);mark(l);}
            }
        }
    }
    vector<int> next;
    for(int r:live){
        auto v=rooms[r].sides;
        if(ok[v[0]]&&ok[v[1]]&&ok[v[2]]&&ok[v[3]])next.push_back(r);
    }
    live.swap(next);
    cout<<(physical?"runs ":"order ")<<live.size()<<" mixed "<<mixed(live)<<endl;
}
// Test the possible neighbours of each selected occurrence. An
// occurrence is 4*record+port with 0-based depth-first record numbers.
int start(int p){return rooms[p/4].sides[p%4];}
int finish(int p){return rooms[p/4].sides[(p+3)%4];}
int tag(int p){return sides[details[start(p)].side].src;}

// Cache the existence of extensions for an ordered pair of side details.
// Value 0 is unknown, 1 impossible, 2 possible.
vector<vector<unsigned char>> cache;
vector<int> offset;
void initialiseCache(){
    vector<int> size(N);
    offset.assign(details.size(),-1);
    for(auto &s:sides)for(int i:s.choices)offset[i]=size[s.src]++;
    cache.resize(details.size());
    for(auto &s:sides)for(int i:s.choices)cache[i].resize(size[s.dst]);
}
bool extend(int a,int b){
    auto &x=sides[details[a].side],&y=sides[details[b].side];
    assert(x.dst==y.src && offset[b]>=0);
    auto &val=cache[a][offset[b]];
    if(val)return val==2;
    val=1;
    if(!match(a,b))return false;
    for(int z:outgoing[y.dst])for(int w:closing[sides[z].dst*N+x.src]){
        for(int c:sides[z].choices)if(match(b,c))
        for(int d:sides[w].choices)if(match(c,d)&&match(d,a)&&fits(a,b,c,d)){
            val=2;return true;
        }
    }
    return false;
}
bool neighbours(int p,int q){
    return extend(finish(p),start(q)) && extend(finish(q),start(p));
}

// +1 for a circuit, -1 for an idle interval, 0 otherwise. Each gap
// consists of L ranks 1 and 2 or 3 and 4 (counting the first L as 0).
int gap(int p,int g){
    auto &f=details[start(p)];auto &s=sides[f.side];int count=0;
    for(int i=0;i<s.len;i++)if(!(s.word>>i&1)){
        if(count++==1+2*g){
            if(i+1==s.len || (s.word>>(i+1)&1) || (f.external>>(i+1)&1))return 0;
            return f.linked>>i&1 ? 1:-1;
        }
    }
    return 0;
}

using Int=int64_t;
void verify(const vector<int>&live,const string &path){
    indexLive(live);initialiseCache();
    vector<vector<int>> slots(N);
    vector<char> present(rooms.size(),false);
    for(int i:live){
        present[i]=true;
        for(int j=0;j<4;j++)slots[tag(4*i+j)].push_back(4*i+j);
    }
    vector<Int> score(4*rooms.size()),fees(N),bonus[2];
    for(auto &z:bonus)z.resize(N);
    ifstream file(path);assert(file);
    string kind;
    Int timeFee=0,highFee=0; int cuts=0,lines=0;
    while(file>>kind){
        assert(++lines<=10000);
        Int w;string t;file>>w;
        if(kind=="T"){assert(file && w>=0 && w<=100000000);timeFee+=w;continue;}
        if(kind=="H"){assert(file && w>=0 && w<=100000000);highFee+=w;continue;}
        file>>t;
        assert(file && number.count(t) && t.size()>=3 && -100000000<=w && w<=100000000);
        int x=number.at(t),y=number.at(opposite(t));
        if(kind=="Q"){
            fees[x]+=w;fees[y]-=w;
        }else if(kind=="B"){
            int g;file>>g;
            assert(file && (g==0||g==1) && w>=0 && t.substr(2+3*g,2)=="ab");
            bonus[g][x]+=w;
        }else{
            assert(kind=="P" && w>0);
            int n;file>>n;assert(file && n>=1 && n<10000);
            vector<int> selected;
            for(int j=0;j<n;j++){
                int p;file>>p;
                assert(file && p>=0 && p/4<(int)rooms.size() && present[p/4] && tag(p)==x);
                assert(find(selected.begin(),selected.end(),p)==selected.end());
                selected.push_back(p);score[p]+=w;
            }
            // One debit per eligible opposite slot, even when several
            // selected slots could use it. Actual matching is injective.
            for(int q:slots[y])for(int p:selected)if(neighbours(p,q)){
                score[q]-=w;break;
            }
            if(++cuts%100==0)cout<<"partner tests "<<cuts<<endl;
        }
    }
    assert(file.eof());
    Int least[5]={INT64_MAX,INT64_MAX,INT64_MAX,INT64_MAX,INT64_MAX};
    int bad=0; Int maxPort=0;
    for(int i:live){
        Int total=0;
        for(int p=4*i;p<4*i+4;p++){
            int x=tag(p);score[p]+=fees[x];
            const int rank[8]={0,1,0,5,6,0,10,11};
            score[p]+=timeFee*(rank[label[x].size()]+2*details[start(p)].startTail);
            if(label[x].size()==7)score[p]+=highFee;
            for(int g=0;g<2;g++){
                int v=gap(p,g);
                if(v>0)score[p]+=bonus[g][x];
                if(v<0)score[p]-=bonus[g][number.at(opposite(label[x]))];
            }
            total+=score[p];maxPort=max(maxPort,score[p]);
        }
        int k=rooms[i].heavy;
        least[k]=min(least[k],total);
        if(total<(k>0&&k<4)){
            if(bad<5)cout<<"bad "<<i<<" k "<<k<<" score "<<total<<endl;
            bad++;
        }
    }
    cout<<"tests "<<cuts<<" minima";for(auto x:least)cout<<" "<<x;cout<<" violations "<<bad<<endl;
    cout<<"time fee "<<timeFee<<endl;
    cout<<"eleven fee "<<highFee<<endl;
    cout<<"maximum slot score "<<maxPort<<endl;
    assert(bad==0 && cuts>0);
    cout<<"PASS"<<endl;
}

int main(int argc,char **argv){
    visit();N=(int)label.size();
    cout<<"enumerated "<<rooms.size()<<" labels "<<N<<" sides "<<sides.size()<<" details "<<details.size()<<endl;
    vector<int> live;
    for(int i=0;i<(int)rooms.size();i++)live.push_back(i);
    for(int j=0;j<3;j++)reduce(live,false);
    for(int j=0;j<3;j++)reduce(live,true);
    if(argc==2){verify(live,argv[1]);return 0;}
    indexLive(live);initialiseCache();
    ofstream L("labels.txt");
    for(int i=0;i<N;i++)L<<i<<" "<<label[i]<<" "<<number.at(opposite(label[i]))<<"\n";
    L.close();
    FILE *out=fopen("active","wb");
    for(int i:live){
        int z[17];z[0]=i;
        for(int j=0;j<4;j++){
            int p=4*i+j;
            z[1+4*j]=tag(p);z[2+4*j]=gap(p,0);z[3+4*j]=gap(p,1);
            z[4+4*j]=details[start(p)].startTail;
        }
        fwrite(z,4,17,out);
    }
    fclose(out);
    vector<vector<int>> slots(N);
    for(int r:live)for(int j=0;j<4;j++)slots[tag(4*r+j)].push_back(4*r+j);
    cout<<"READY"<<endl;
    int n;
    while(cin>>n && n>0){
        vector<int> P(n);for(int &p:P)cin>>p;
        int y=number.at(opposite(label[tag(P[0])]));
        for(int q:slots[y])for(int p:P)if(neighbours(p,q)){
            cout<<q<<' ';break;
        }
        cout<<-1<<endl;
    }
    return 0;
}
