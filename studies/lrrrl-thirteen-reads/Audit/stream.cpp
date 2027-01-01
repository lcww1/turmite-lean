#include <cstdio>
#include <array>
#include <cstdint>
#include <cassert>
#include <algorithm>
#include <iostream>
#include <vector>
using namespace std;
int main(){
 vector<int32_t> w(1391936);
 auto f=fopen("../sides.i32","rb");assert(f&&fread(w.data(),4,w.size(),f)==w.size());fclose(f);
 using Q=array<int32_t,4>;
 vector<Q>b(1<<18);f=fopen("cells.bin","rb");assert(f);
 int64_t n=0,tie=0,bad=0;int best=-100000000;
 while(size_t k=fread(b.data(),16,b.size(),f)){
 for(size_t i=0;i<k;i++){
 auto &q=b[i];int s=w[q[0]]+w[q[1]]+w[q[2]]+w[q[3]];best=max(s,best);tie+=s==0;bad+=s>0;
 }
 if((n>>28)!=((n+k)>>28))cout<<n+k<<" "<<bad<<" "<<best<<endl;n+=k;
 }
 assert(feof(f));cout<<"total "<<n<<" tight "<<tie<<" positive "<<bad<<" max "<<best<<endl;
 assert(n==2226611805LL&&best==0&&bad==0);cout<<"PASS"<<endl;
}
