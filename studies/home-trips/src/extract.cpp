// Literal LLRRL replay for the selected crossings on rings 1..21.
// Jump only when there are no outstanding queries. From every first read
// to each assigned inward crossing, the replay is continuous.
#include <array>
#include <cassert>
#include <cstdio>
#include <algorithm>
#include <vector>
#include <map>
#include <string>
#include <cstdint>
using namespace std;
using L=long long;
struct Seed{int x,y,d,pad;uint8_t c[9216];};
static_assert(sizeof(Seed)==9232);
struct Job{L start;int k;L trip;int x,y;L orig;};
struct Hit{int k;L n,t;int x,y,d,c;};
int main(int argc,char **argv){
 assert(argc==3);
 vector<Job> jobs;Job a;
 while(scanf("%lld%d%lld%d%d%lld",&a.start,&a.k,&a.trip,&a.x,&a.y,&a.orig)==6)jobs.push_back(a);
 assert(feof(stdin)&&!jobs.empty());
 sort(jobs.begin(),jobs.end(),[](Job a,Job b){return a.start<b.start;});
 int ring[9216],step[]={96,1,-96,-1};
 for(int j=0;j<9216;j++){int x=j%96-48,y=j/96-48;ring[j]=max({x+1,-x,y+1,-y});}
 L t=-1,effort=0,nseek=0;Seed s={};
 int j=0,d=0;size_t idx=0;
 array<L,22> y={};int live=0;
 array<map<L,int>,22> want;
 vector<Hit> out;
 constexpr L A=1LL<<38,B=41LL<<34,C=1000000000000LL,D=1500000000000LL,stepSize=1<<24;
 while(idx<jobs.size()||live){
    if(!live && (t<0||jobs[idx].start-t>stepSize)){
        L next=jobs[idx].start-1;
        string name=next<A?"head":next<B?"middle":next<C?"reverse":next<D?"past":"test";
        L base=next<A?0:next<B?A:next<C?B:next<D?C:D;
        L pos=(next-base)/stepSize;
        L lo=base+pos*stepSize;
        if(name=="reverse"){
            pos=(C-next+stepSize-1)/stepSize-1;
            lo=C-(pos+1)*stepSize;++pos;
            if(lo<B){name="reverse.end";lo=B;pos=0;}
        }
        if(lo>t){
            string path=string(name=="test"?argv[2]:argv[1])+"/"+name+(name=="reverse.end"?"":".seeds");
            FILE *in=fopen(path.c_str(),"rb");assert(in&&!fseek(in,sizeof(Seed)*pos,SEEK_SET));
            assert(fread(&s,sizeof s,1,in)==1&&!fclose(in)&&!s.pad);
            j=96*(s.y+48)+s.x+48;d=s.d;
            t=lo;nseek++;
        }
    }
    assert(0<=j&&j<9216&&ring[j]<46);
    ++t;++effort;
    int c=s.c[j],r=ring[j];
    while(idx<jobs.size()&&jobs[idx].start==t){
        auto a=jobs[idx++];int k=a.k;
        assert(k>0&&k<22&&k<r&&a.trip>a.orig);
        if(c||j!=96*(a.y+48)+a.x+48){fprintf(stderr,"mismatch at %lld, read %d at %d,%d expected %d,%d\n",t,c,j%96-48,j/96-48,a.x,a.y);abort();}
        if(want[k].empty()){live++;y[k]=2*a.orig-1;}
        else assert(y[k]==2*a.orig-1);
        assert(want[k].emplace(2*a.trip-1,1).second&&want[k].emplace(2*a.trip,1).second);
    }
    if(r<22&&!want[r].empty()&&(c==2||c==3)){
        ++y[r];
        if(want[r].erase(y[r])){
            int x=j%96-48,v=j/96-48;
            int from=max(abs(x+(d==2||d==3)),abs(v+(d==1||d==2)));
            assert(from==r-int(y[r]&1));
            out.push_back({r,y[r],t,x,v,d,c});
            if(want[r].empty())--live;
        }
    }
    d=(d+(c==2||c==3?1:3))%4;s.c[j]=(c+1)%5;j+=step[d];
 }
 assert(out.size()==jobs.size()*2);
 for(auto h:out)printf("%d,%lld,%lld,%d,%d,%d,%d\n",h.k,h.n,h.t,h.x,h.y,h.d,h.c);
 fprintf(stderr,"%zu switches, %lld replayed moves, %lld seed loads\n",out.size(),effort,nseek);
}
