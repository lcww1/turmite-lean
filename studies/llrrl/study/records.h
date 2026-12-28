// Refine on CPU only those blocks that contain a new record, first positive
// score or final read needed by the permanent threshold.
struct Detail {
 L read[48]={},cross[48]={},done[48]={},bad[48]={},weak[48]={};
 int reach=0;
 FILE *f,*boards;
 Detail(const char *path,const char *out){
   boards=fopen(out,"w");assert(boards);fprintf(boards,"R,y,colours\n");f=fopen(path,"w");assert(f);
   fprintf(f,"R,T,x,y,ring,i,c,Z,relaxed,n0,n1,n2,n3,n4\n");}
 void save(const Seed& s,L t){
   for(int y=reach;y>=-reach;--y){
     fprintf(boards,"%d,%d,",reach,y);
     for(int x=-reach;x<=reach;++x)fputc('0'+s.board[(y+48)*96+x+48],boards);
     fputc('\n',boards);
   }
   int n[48][5]={};
   for(int i=0;i<9216;i++){
      int x=i%96-48,y=i/96-48;
      if(abs(x)>reach||abs(y)>reach)assert(!s.board[i]);
      int r=max({abs(x),abs(y),abs(x+1),abs(y+1)});
      if(r<48)++n[r][s.board[i]];
   }
   L total=0;
   for(int r=1;r<48;r++){
     L a=read[r],b=cross[r];total+=a;
     auto v=n[r];
     assert(v[0]+v[1]+v[2]+v[3]+v[4]==8*r-4);
     assert(5*b-2*a==2*v[4]-v[3]-4*v[2]-2*v[1]);
     assert(a>=v[1]+2*v[2]+3*v[3]+4*v[4] && (a-v[1]-2*v[2]-3*v[3]-4*v[4])%5==0);
     if(a)fprintf(f,"%d,%lld,%d,%d,%d,%lld,%lld,%lld,%lld,%d,%d,%d,%d,%d\n",reach,t,s.x,s.y,r,a,b,5*b-2*a,99*b-40*a,v[0],v[1],v[2],v[3],v[4]);
   }assert(total==t);
 }
 void update(int block,Seed s,const Seed& last,const V* m){
   bool scan=m[0].change>reach;
   L goal[48],target[48];
   for(int r=1;r<48;r++){
     V a=m[r],b=m[r+48];L cut=99*(8*r-4);
     goal[r]=read[r]+(5*a.c-a.change)/2;target[r]=cross[r]+a.c;
     if((!done[r]&&goal[r]>=cut)||(!bad[r]&&a.t&&5*cross[r]-2*read[r]+a.peak>0)
        ||(!weak[r]&&b.t&&99*cross[r]-40*read[r]+b.peak>0))scan=true;
   }
   if(scan){
     int peak=0;
     for(int l=1;l<=262144;l++){
       auto &k=s.board[96*(s.y+48)+s.x+48];
       int r=max({abs(s.x),abs(s.y),abs(1+s.x),abs(1+s.y)});
       L t=(L(block)<<18)+l;
       int turn="LLRRL"[k]=='R';
       k=(k+1)%5;cross[r]+=turn;read[r]++;
       if(read[r]==99*(8*r-4))done[r]=t;
       if(!bad[r]&&5*cross[r]>2*read[r])bad[r]=t;
       if(!weak[r]&&99*cross[r]>40*read[r])weak[r]=t;
       s.d=(s.d+(turn?1:3))%4;s.x+=(s.d==1)-(s.d==3);s.y+=(s.d==0)-(s.d==2);
       peak=max({peak,abs(s.x),abs(s.y)});
       if(peak>reach){assert(peak==reach+1);reach=peak;save(s,t);}
     }
     assert(m[0].change==peak && memcmp(&s,&last,sizeof(s))==0);
     for(int r=1;r<48;r++)assert(read[r]==goal[r]&&cross[r]==target[r]);
   }
   for(int r=1;r<48;r++){read[r]=goal[r];cross[r]=target[r];}
 }
 void close(const char* path){
  assert(!fclose(boards));
  assert(!fclose(f));f=fopen(path,"w");assert(f);fprintf(f,"ring,reads,crossings,firstPositive,firstRelaxedPositive,matureAt\n");
  for(int r=1;r<48;++r)if(read[r])fprintf(f,"%d,%lld,%lld,%lld,%lld,%lld\n",r,read[r],cross[r],bad[r],weak[r],done[r]);
  assert(!fclose(f));
 }
};
