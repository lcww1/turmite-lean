// Forward and inverse literal LLRRL. Start and finish at times divisible by 8.
// Sparse output. A one-based move records the incoming heading and old colour.
// Fast four-move update follows Welsh's layer-visits implementation.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <algorithm>
#include <cassert>
#include <cstring>
#include <ctime>
using namespace std;
using L=long long;
struct State{int x,y,d,pad;uint8_t cells[9216];};
static_assert(sizeof(State)==9232);
int shell[9216];
inline int fx(int d){return d==2||d==3;}
inline int fy(int d){return d==1||d==2;}
int hop[]={96,1,-96,-1};
template<bool rev> inline int flip(State&s,int&j,unsigned &z,int a){
 if(rev)j-=a*(int(z&2)-1);
 auto&v=s.cells[j];
 if(rev)v=v==0?4:v-1;
 z^=v;
 if(!rev)v=v==4?0:v+1;
 if(!rev)j+=a*(int(z&2)-1);
 return j;
}
template<bool rev> void process(State&s,L lo,L hi,int g,FILE*out,FILE*seeds){
 int j=(s.y+48)*96+s.x+48; unsigned z=s.d;
 assert(s.pad==0 && (z==0||z==2));
 assert(lo%8==0&&hi%8==0&&lo<hi);
 int peak=0;
 for(L b=0;b<hi-lo;b+=8){
    if(!(b%16777216)){
        s.x=j%96-48;s.y=j/96-48;s.d=z&2;
        assert(fwrite(&s,sizeof s,1,seeds)==1);
        if(!(b%(1LL<<32))){fprintf(stderr,"%lld %.3f\n",b,clock()/double(CLOCKS_PER_SEC));fflush(out);}
    }
    int r=shell[j];
    if(r+4<g){
      // In eight moves there are at most four changes to each coordinate.
      #pragma GCC unroll 2
      for(int a=0;a<2;a++){
        flip<rev>(s,j,z,rev?-96:1);
        flip<rev>(s,j,z,rev?-1:96);
        flip<rev>(s,j,z,rev?96:-1);
        flip<rev>(s,j,z,rev?1:-96);
      }
    }else{
      int d=z&2;
      for(int k=0;k<8;k++){
        if(rev)j-=hop[d];
        assert(j>=0&&j<9216&&shell[j]<46);
        auto&c=s.cells[j];
        if(rev){
          c=c==0?4:c-1;d=(d+1-(c&2))&3;
        }
        if(shell[j]>=g){
          int x=j%96-48,y=j/96-48;
          int f=max(abs(x+fx(d)),abs(y+fy(d)));
          fprintf(out,"%lld,%d,%d,%d,%d,%d,%d\n",rev?hi-b-k:lo+b+k+1,x,y,d,c,shell[j],f);
          if(!rev){
            peak=max(peak,f);
            g=max(g,min(22,peak-2));
          }
        }
        if(!rev){
          d=(d+3+(c&2))&3;c=c==4?0:c+1;j+=hop[d];
        }
      }
      assert(d==0||d==2);z=d;
    }
 }
 s.x=j%96-48;s.y=j/96-48;s.d=z&2;
 fprintf(stderr,"done %lld %lld %d %d %d %.2f\n",lo,hi,s.x,s.y,s.d,clock()/double(CLOCKS_PER_SEC));
}
int main(int argc,char**argv){
 assert(argc==9);
 State s={}; if(strcmp(argv[1],"-")){auto f=fopen(argv[1],"rb");assert(f&&fread(&s,sizeof s,1,f)==1&&fgetc(f)==EOF&&fclose(f)==0);}
 for(int i=0;i<9216;i++){int x=i%96-48,y=i/96-48;shell[i]=max({-x,x+1,-y,y+1});}
 auto out=fopen(argv[2],"w"), seeds=fopen(argv[3],"wb");assert(out&&seeds);
 L lo=atoll(argv[5]),hi=atoll(argv[6]);int g=atoi(argv[7]);assert(g>=1&&g<=22);
 if(atoi(argv[8]))process<true>(s,lo,hi,g,out,seeds);else process<false>(s,lo,hi,g,out,seeds);
 assert(!fclose(out)&&!fclose(seeds));
 auto f=fopen(argv[4],"wb");assert(f&&fwrite(&s,sizeof s,1,f)==1&&!fclose(f));
}
