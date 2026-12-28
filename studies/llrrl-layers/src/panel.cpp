// Five uniform starts. Atlas coordinates. Record after landing, before the next turn.
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <string>
using namespace std;
using L=long long;
constexpr int N=80,W=2*N;
int ring(int x,int y){return max({abs(x),abs(y),abs(x+1),abs(y+1)});}
int main(int argc,char**argv){
 assert(argc==4);
 int phase=atoi(argv[1]),n=atoi(argv[2]);string stem=argv[3];
 assert(0<=phase&&phase<5&&18<=n&&n<=38);
 string words[]={"LLLRR","LLRRL","LRRLL","RRLLL","RLLLR"};
 string word=words[phase];
 int dx[]={0,1,0,-1},dy[]={1,0,-1,0},w[]={0,2,4,6,3};
 int x=0,y=0,dir=0,R=0,M=0;
 unsigned char board[W][W]={};
 L hits[N]={},reads[N]={},crosses[N]={};
 auto file=[&](string name){auto f=fopen((stem+"/"+name+"-"+to_string(phase)+".csv").c_str(),"w");assert(f);return f;};
 FILE*cuts=file("cuts"),*grids=file("grid"),*faces=file("faces");
 fprintf(cuts,"p,word,T,R,x,y,d,U,V,I,C,S,positive,negative\n");
 fprintf(grids,"R,y,colours\n");fprintf(faces,"m,t,x,y,k,home_tail\n");
 for(L t=1;t<=(1LL<<n);t++){
   int r=ring(x,y);
   int f=max(abs(x+(dir==2||dir==3)),abs(y+(dir==1||dir==2)));
   assert(r<N&&f<N&&f<=r&&r<=f+1);
   auto &sym=board[y+N][x+N];
   int c=word[sym]=='R';
   ++hits[f];++reads[r];crosses[r]+=c;
   sym=(sym+1)%5;
   dir=(dir+(c?1:3))&3;x+=dx[dir];y+=dy[dir];
   if(c){
    int X=-x-(dir==2||dir==3),Y=-y-(dir==1||dir==2);
    if(max(abs(X),abs(Y))>M){
      ++M;L u=t;
      for(int k=0;k<=M;k++){fprintf(faces,"%d,%lld,%d,%d,%d,%lld\n",M,t,X,Y,k,u);u-=hits[k];}
    }
   }
   if(max(abs(x),abs(y))<=R)continue;
   ++R;assert(R+1<N);
   int pos[N]={},neg[N]={};
   for(int yy=R;yy>=-R;yy--){
     fprintf(grids,"%d,%d,",R,yy);
     for(int xx=-R;xx<=R;xx++){
       int v=board[yy+N][xx+N];
       fputc('0'+v,grids);
       int z=w[phase]-w[(phase+v)%5],j=ring(xx,yy);
       pos[j]+=max(0,z);neg[j]+=max(0,-z);
     }
     fputc('\n',grids);
   }
   L U=t,I=t,C=0,A=0,B=0;
   for(int j=1;j<=R;j++){C+=crosses[j];A+=pos[j];B+=neg[j];}
   for(int d=0;d<R;d++){
     L V=U-hits[d];
     assert(A-B==5*C-2*I&&I<=U&&20*V<=49*C+140);
     fprintf(cuts,"%d,%s,%lld,%d,%d,%d,%d,%lld,%lld,%lld,%lld,%lld,%lld,%lld\n",phase,word.c_str(),t,R,x,y,d,U,V,I,C,A-B,A,B);
     U=V;I-=reads[d+1];C-=crosses[d+1];A-=pos[d+1];B-=neg[d+1];
   }
   assert(!I&&!C&&!A&&!B);
   fflush(cuts);
 }
 printf("%d %s %lld radius=%d maxFace=%d endpoint=%d,%d,%d\n",phase,word.c_str(),1LL<<n,R,M,x,y,dir);
}
