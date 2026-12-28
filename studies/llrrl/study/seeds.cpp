// Independent blank LLRRL walk in atlas coordinates (+y north). Each checkpoint
// is the entire finite state, immediately BEFORE the read at the indicated time.
#include <cstdio>
#include <cassert>
#include <cstdlib>
#include <cstdint>
#include <algorithm>
struct Seed { int32_t x,y,d,pad; uint8_t board[96*96]; };
int main(int argc,char**argv){
 if(argc!=3&&argc!=5)return 2; unsigned n=atoi(argv[1]);if(n<18||n>36)return 3;
 auto f=fopen(argv[2],"wb");assert(f);
 Seed s={};int j=96*48+48;
 if(argc==5){
  FILE *in=fopen(argv[3],"rb");assert(in&&fread(&s,sizeof(s),1,in)==1);fclose(in);
  j=(s.y+48)*96+s.x+48;
 }
 constexpr int jump[4]={96,1,-96,-1};
 constexpr int turn[5]={3,3,1,1,3};
 for(unsigned b=0;b<(1u<<(n-18));b++){
  s.x=j%96-48;s.y=j/96-48;
  assert(fwrite(&s,1,sizeof(s),f)==sizeof(s));
  for(unsigned t=0;t<(1<<18);t++){
   auto &a=s.board[j];s.d=(s.d+turn[a])&3;a=a==4?0:a+1;
   j+=jump[s.d]; if(j<96||j>=96*95||j%96==0||j%96==95){fprintf(stderr,"edge\n");return 8;}
  }
  if((b&(b+1))==0){fflush(f);fprintf(stderr,"%lld,%d,%d,%d\n",(long long)(b+1)<<18,j%96-48,j/96-48,s.d);}
 }
 assert(fclose(f)==0);
 if(argc==5){
  s.x=j%96-48;s.y=j/96-48;
  FILE *end=fopen(argv[4],"wb");assert(end&&fwrite(&s,sizeof(s),1,end)==1&&fclose(end)==0);
 }
}
