// CPU refinement of the radii reported by the other Metal pass. The
// expanded score at the block start is 5*C - 2*H(d). Recover the face
// histogram by differencing consecutive H values.
struct Times {
  L next[48]={}; int count=0,at=1; FILE*csv;
  Times(const char*input,const char*output){
    auto a=fopen(input,"r");assert(a);char s[512];
    assert(fgets(s,512,a));
    while(fgets(s,512,a)){
      int r;L t;assert(sscanf(s,"%d,%lld",&r,&t)==2);
      assert(r>=1&&r<47);
      if(r>count){assert(r==count+1);next[++count]=t;}
      else assert(r==count&&next[r]==t);
    }
    fclose(a);csv=fopen(output,"w");assert(csv);
    fprintf(csv,"R,T,r,faceVisits\n");
  }
  void walk(int b,const Seed& before,const Seed& after,L *crossings,L *score){
    L base=L(b)<<18;
    if(at>count||next[at]>base+262144)return;
    assert(next[at]>base);L u[48]={},v[48]={};
    for(int j=1;j<48;j++){
      L z=5*crossings[j]-score[j];
      assert(z>=0 && !(z%2));
      u[j-1]=z/2;
    }
    assert(u[0]==base);
    for(int d=0;d<47;d++){v[d]=u[d]-u[d+1];assert(v[d]>=0);}
    Seed s=before;
    for(int l=1;l<=262144;l++){
      int face=max(abs(s.x+(s.d==2||s.d==3)),abs(s.y+(s.d==1||s.d==2)));
      assert(face<47);
      v[face]++;
      auto &k=s.board[96*(s.y+48)+s.x+48];
      s.d=(s.d+("LLRRL"[k]=='L'?3:1))%4;
      k=(k+1)%5;s.x+=(s.d==1)-(s.d==3);s.y+=(s.d==0)-(s.d==2);
      if(at<=count&&base+l==next[at]){
        assert(max(abs(s.x),abs(s.y))==at);
        L total=0;
        for(int j=0;j<=at;j++){fprintf(csv,"%d,%lld,%d,%lld\n",at,base+l,j,v[j]);total+=v[j];}
        assert(total==base+l);at++;
      }
    }
    assert(!memcmp(&s,&after,sizeof(Seed)));
  }
  ~Times(){assert(at==count+1&&!fclose(csv));}
};
