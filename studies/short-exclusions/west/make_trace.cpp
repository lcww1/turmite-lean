// Untrusted state proposals for kernel checking. Each line has time, offset, heading and 3-bit colours.
#include <iostream>
#include <array>
#include <string>
#include <cstdlib>
using namespace std;
int main(int argc,char**argv) {
    constexpr int T=6572617;
    int step=argc>1?atoi(argv[1]):1024;
    if(step<=0)return 1;
    array<unsigned char,315*320> plane={};
    string word="LLRRLRLL";
    int x=0,y=0,d=0;
    for(int t=0;t<=T;t++){
        if(x<=-180||x>=134||y<=-140||y>=179)return 2;
        int idx=(x+180)*320+y+140;
        if(t%step==0||t==T){
            string s;
            for(int k=int(plane.size())-4;k>=0;k-=4){
                int q=plane[k]+8*plane[k+1]+64*plane[k+2]+512*plane[k+3];
                for(int j:{8,4,0})if(int v=(q>>j)&15; v||s.size())s.push_back("0123456789abcdef"[v]);
            }
            cout<<t<<" "<<idx<<" "<<d<<" "<<(s.empty()?"0":s)<<"\n";
        }
        if(t==T)break;
        auto& c=plane[idx];
        d=(d+(word[c]=='R'?1:3))%4;c=(c+1)%8;
        if(d==0)++y;else if(d==1)++x;else if(d==2)--y;else --x;
    }
    return x!=-167||y!=150||d!=3;
}
