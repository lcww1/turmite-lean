// North, origin, RRLLR in Miller coordinates. Count exact pre-turn prefixes.
// A layer can only improve on a crossing. Bound whole chunks before rescanning.
#include <algorithm>
#include <array>
#include <cassert>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <climits>
#include <string>
using namespace std;
using L = long long;
constexpr int N=128, W=2*N+4, K=8192;
struct tick {uint8_t f,e,c;};
struct Best { L x=LLONG_MIN,t=0,c=0,i=0;
  void take(L time,L C,L I) {L X=5*C-2*I;if(X>x)*this={X,time,C,I};}
  void show(FILE*fp,L n,int d,const char*kind) {
    fprintf(fp,"RRLLR,%lld,%d,%s,%lld,%lld,%lld,%lld\n",n,d,kind,t,c,i,x);
  }
};
struct Stats {L c=0,i=0,u=0;Best a,b;};
int main(int argc,char**argv){
 if(argc!=3)return 2;
 int top=atoi(argv[1]);if(top<20||top>44)return 2;
 string path=argv[2];auto open=[&](const char*f){auto a=fopen((path+"/"+f).c_str(),"w");assert(a);return a;};
 FILE*r=open("records.csv"), *p=open("prefix.csv"),*h=open("layers.csv"),*q=open("stops.csv");
 fprintf(r,"m,t,x,y,first_U,first_I,first_C,site_radius\n");
 fprintf(p,"rule,budget,d,kind,t,crossings,reads,excess\n");
 fprintf(h,"m,t,d,V,U,I,C,excessI,excessU,slack\n");
 fprintf(q,"t,m,x,y,dir,sites,siteRadius\n");
 static unsigned char cells[W*W]; static bool seen[W*W];
 static tick block[K]; static Stats a[N+1];
 int x=0,y=0,d=0,fx=0,fy=0,m=0,sr=0,area=0;
 constexpr int dx[]={0,1,0,-1},dy[]={-1,0,1,0};
 for (L base=0;base<(1LL<<top);) {
   int end=0, largest=0;int cf[N+1]={},ci[N+1]={},cc[N+1]={};
   L stop=base?min<L>(K,(1LL<<bit_width((unsigned long long)base))-base):K;
   for (;end<stop;) {
     int f=max(abs(fx),abs(fy)), ex=2*x-1-fx, ey=2*y-1-fy;
     int e=max(f,max(abs(ex),abs(ey)));
     if (e>=N) {fprintf(stderr,"frontier cap before %lld\n",base+end);return 3;}
     int j=(y+N)*W+x+N, k=cells[j];bool cross=(k==2||k==3);
     area+=!seen[j];seen[j]=true;cells[j]=k==4?0:k+1;
     ++cf[f];++ci[e];cc[e]+=cross;
     block[end++]={(uint8_t)f,(uint8_t)e,(uint8_t)cross};
     largest=max(largest,max(e,f+1));
     d=(d+(cross?3:1))&3;x+=dx[d];y+=dy[d];
     sr=max(sr,max(abs(x),abs(y)));
     if (cross){fx=ex;fy=ey;if(max(abs(fx),abs(fy))>m)break;}
   }
   int C=0,I=0,U=cf[largest];
   for(int j=largest;j>=1;--j){
     C+=cc[j];I+=ci[j];U+=cf[j-1];auto &s=a[j];
     if(C && (5*(s.c+C)-2*s.i>s.a.x || 5*(s.c+C)-2*s.u>s.b.x)){
       L c=s.c,i=s.i,u=s.u;
       for(int l=0;l<end;l++){
         auto b=block[l];u+=(b.f+1>=j);i+=(b.e>=j);
         if(b.c && b.e>=j){++c;s.a.take(base+l+1,c,i);s.b.take(base+l+1,c,u);}
       }
       assert(c==s.c+C&&i==s.i+I&&u==s.u+U);
     }
     s.c+=C;s.i+=I;s.u+=U;
   }
   base+=end;
   if(max(abs(fx),abs(fy))>m){
     ++m;assert(max(abs(fx),abs(fy))==m && a[m].c==1);
     fprintf(r,"%d,%lld,%d,%d,%lld,%lld,%lld,%d\n",m,base,fx,fy,a[m].u,a[m].i,a[m].c,sr);
     for(int j=1;j<=m;++j){
       auto &s=a[j]; L V=a[j+1].u;
       fprintf(h,"%d,%lld,%d,%lld,%lld,%lld,%lld,%lld,%lld,%lld\n",m,base,j,V,s.u,s.i,s.c,5*s.c-2*s.i,5*s.c-2*s.u,49*s.u-50*V);
     }fflush(h);fflush(r);
   }
   if(base>=(1LL<<20) && !(base&(base-1))) {
     fprintf(q,"%lld,%d,%d,%d,%d,%d,%d\n",base,m,x,y,d,area,sr);fflush(q);
     for(int j=1;j<=m;++j){a[j].a.show(p,base,j,"incident");a[j].b.show(p,base,j,"expanded");}
     fflush(p);
   }
 }
}
