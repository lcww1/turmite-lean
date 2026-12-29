// Literal LLRRL through the 13th obstruction, with no intermediate reseeding.
// Start from the closest earlier full state, compare every byte at the end.
#include <cstdio>
#include <cassert>
#include <algorithm>
#include <cstdint>
#include <cstring>
#include <set>
using namespace std;
using L=long long;
struct Board {int x,y,d,pad;uint8_t v[96*96];};
static_assert(sizeof(Board)==9232);
constexpr L A=680635606915LL,B=712660710175LL,step=1<<24,base=1000000000000LL;
constexpr L start=A/step*step,stop=base-(base-B)/step*step;
Board read(const char*f){
    Board b;auto fp=fopen(f,"rb");assert(fp);
    assert(fread(&b,sizeof b,1,fp)==1&&fgetc(fp)==EOF&&!fclose(fp));return b;
}
int main(){
    Board s=read("evidence/pair/start.bin"),ref=read("evidence/pair/stop.bin");
    L since=0,first=38938787881LL,end=40770879006LL;
    int x=s.x,y=s.y,d=s.d,dx[]={0,1,0,-1},dy[]={1,0,-1,0};
    set<L> elig,shorter;
    printf("Endpoints %lld through %lld (%lld moves)\n",start,stop,stop-start);
    for(L t=start+1;t<=stop;t++){
        assert(x>-47&&x<47&&y>-47&&y<47);
        auto& a=s.v[(y+48)*96+x+48];int c=a;
        if(t>=A&&t<=B){
            if(c==2||c==3){
                int f=max(abs(x+(d==3||d==2)),abs(y+(d==1||d==2)));
                if(!f)++since;
                int r=max({x+1,y+1,-x,-y});
                if(f+1==r && since>0 && first+since<end){
                    if(r==33)shorter.insert(first+since);
                    if(r==34){
                        elig.insert(first+since);
                        printf("Reached 34 at %lld on trip %lld at %d,%d %d colour %d\n",t,first+since,x,y,d,c);
                    }
                }
            }
            if(x==-35&&(y==1||y==-1)){
                printf("Read %lld at %d,%d heading %d colour %d trip %lld\n",t,x,y,d,c,first+since);
                if(t==A||t==A+4)assert(!c&&!since);
                if(t==B||t==B-4)assert(c==2&&first+since==end);
            }
        }
        a=c==4?0:c+1;
        d=(d+("LLRRL"[c]=='R'?1:3))%4;x+=dx[d];y+=dy[d];
    }
    s.x=x;s.y=y;s.d=d;
    assert(!memcmp(&s,&ref,sizeof(Board)));
    assert(elig==set<L>{40482374666LL}&&shorter.size()>=2);
    printf("Whole state matched. Distinct eligible trips reaching 34: %zu, reaching 33: %zu.\n",elig.size(),shorter.size());
}
