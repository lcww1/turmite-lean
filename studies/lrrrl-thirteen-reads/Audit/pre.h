#define main oldMain
#include "cap12.cpp"
#undef main
#include <set>
#include <chrono>
#include <numeric>
#include <cmath>
using VI=vector<int>;
VI live;
auto tic=chrono::steady_clock::now();
double now(){return chrono::duration<double>(chrono::steady_clock::now()-tic).count();}
void boot(){
 visit();N=label.size();int p[17];FILE*f=fopen("active","rb");assert(f);
 while(fread(p,sizeof p,1,f)==1)live.push_back(p[0]);
 fclose(f);indexLive(live);
 cerr<<"boot "<<now()<<endl;
}
