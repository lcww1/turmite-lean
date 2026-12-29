// Independent one-move LLRRL counter. No checkpoint, profile or recording floor.
// Blank start, headings N,E,S,W. Inspect every new activation above the Lean cutoff.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using I=int64_t;
constexpr int W=128;
struct Point{int x,y; int high()const{return max(abs(x),abs(y));}};
int index(Point v){return (v.y+64)*W+(v.x+64);}
unsigned char board[W*W]{};
I birth[W*W]{},firstRead[W*W]{},peaks[65]{},faces[65]{};
bool active[W*W]{};
struct Credit{I id,date;int peak;};
vector<Credit> high;
struct Case{int shift,k;I t,home,m;bool closed;};
vector<Case> outstanding;
int main(){
 const int dx[4]={0,1,0,-1},dy[4]={1,0,-1,0};
 Point z{0,0},face{0,0};
 int dir=0,top=0,highest=0;I home=0;int count=0,late=0;
 for(I t=1;t<=8551472546LL;t++){
   assert(z.high()<61);
   const int idx=index(z);
   const int c=board[idx];assert(c<5);
   if(!firstRead[idx]){firstRead[idx]=t;birth[idx]=home;}
   board[idx]=(c+1)%5;
   int turn="LLRRL"[c]=='R'?1:-1;
   dir=(dir+turn+4)%4;
   z.x+=dx[dir];z.y+=dy[dir];
   Point dest{z.x+(dir==2||dir==3),z.y+(dir==1||dir==2)};
   int r=face.high(),s=dest.high();top=max(top,r);
   if(r==0&&s!=0){
     if(home>0)peaks[top]++;
     if(top>=13){
       if(top>=28)high.push_back({home,t,top});
       for(auto &w:outstanding)if(!w.closed&&(top==w.k||top==w.k+1)){
          assert(peaks[w.k]+peaks[w.k+1]==w.m+1);
          cout<<"close "<<w.shift<<" "<<w.t<<" "<<home<<" "<<t<<" "<<top<<"\n";
          w.closed=true;
       }
     }
     home++;top=0;
   }
   if(c==2){
     assert(abs(r-s)==1);
     Point owner=r>s?face:dest;
     int a=owner.high();
     if(!active[index(owner)]){
       active[index(owner)]=true;faces[a]++;highest=max(a,highest);
       if(t>2561920)for(int middle=a-2;middle<a;middle++){
         if(middle<13)continue;
         I n=faces[middle+1],N=n+faces[middle+2];
         I g=peaks[middle-1],f=peaks[middle],h=peaks[middle+1];
         I reqA=min(n,max<I>(0,N-h)),reqB=g>=2*n?0:max<I>(0,2*N-g);
         assert(f>=max(reqA,reqB));
         for(int p=0;p<=1;p++){
           int k=middle-p, q=p+1;
           I m=peaks[k]+peaks[k+1];
           if(k<13||peaks[k]>=q*n||m>=q*4*(2*middle+3))continue;
           count++;late+=t>12405772;
           cout<<"test "<<p<<" "<<k<<" "<<t<<" "<<home<<" "<<a<<" "<<owner.x<<" "<<owner.y
               <<" "<<n<<" "<<N-n<<" "<<peaks[k]<<" "<<peaks[k+1]<<" "<<m-q*N<<" "<<highest<<"\n";
           cout<<"middle "<<t<<" "<<p<<" "<<g<<" "<<f<<" "<<h<<" "<<reqA<<" "<<reqB<<"\n";
           if(t>12405772){
              cout<<"first "<<t<<" "<<firstRead[idx]<<" "<<birth[idx]<<"\n";
              for(auto v:high)cout<<"prior "<<t<<" "<<v.id<<" "<<v.date<<" "<<v.peak<<"\n";
           }
           outstanding.push_back({p,k,t,home,m,false});
         }
       }
     }
   }
   face=dest;
 }
 for(const auto&w:outstanding)assert(w.closed);
 cout<<"end "<<count<<" "<<late<<" "<<home<<" "<<z.x<<" "<<z.y<<" "<<dir<<" "<<highest<<"\n";
 assert(count==15&&late==2);
}
