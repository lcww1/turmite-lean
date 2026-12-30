// Literal word walkers. The frozen geometry is a prediction, never a movement command.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

using std::string;
using std::vector;
using Byte = std::uint8_t;

void require(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

struct Pose {
    int x, y, h;
    bool operator==(Pose p) const { return x == p.x && y == p.y && h == p.h; }
};
constexpr Pose home{0,0,0};

string repeat(const string& v, int k) {
    string w;
    for (char c : v) w.append(k,c);
    return w;
}

struct Grid {
    int width;
    bool torus;
    int size() const { return width*width; }
    int coordinate(int v) const {
        const int half = width/2;
        if (torus) return ((v+half)%width+width)%width-half;
        require(-half <= v && v < half, "plane boundary");
        return v;
    }
    int index(int x, int y) const {
        return (coordinate(y)+width/2)*width + coordinate(x)+width/2;
    }
    int cell(Pose p) const { return index(p.x,p.y); }
    int side(Pose p) const {
        require(((p.x+p.y-p.h)%2)==0, "improper heading");
        return 2*cell(p)+(p.h>=2);
    }
    Pose entry(int e) const {
        int x=(e/2)%width-width/2, y=(e/2)/width-width/2;
        return {x,y,(x+y+width)%2+2*(e%2)};
    }
    Pose move(Pose p, char turn) const {
        constexpr int dx[]={0,1,0,-1}, dy[]={1,0,-1,0};
        int h=(p.h+(turn=='L'?3:1))%4;
        return {coordinate(p.x+dx[h]),coordinate(p.y+dy[h]),h};
    }
};

struct Ant {
    Grid grid;
    string word;
    vector<Byte> board;
    Pose head=home;
    Ant(Grid g, string w, int bg) : grid(g), word(w), board(g.size(),bg) {
        require(!w.empty() && w.size()<=256 && bg>=0 && bg<int(w.size()), "alphabet");
    }
    void step() {
        Byte& s=board[grid.cell(head)];
        const char turn=word.at(s);
        s=(s+1)%word.size();
        head=grid.move(head,turn);
    }
    int next(int e) const {
        return grid.side(grid.move(grid.entry(e),word.at(board.at(e/2))));
    }
    vector<int> contour(int e) const {
        vector<int> path;
        int f=e;
        do {
            require(int(path.size())<2*grid.size(),"unclosed frozen contour");
            path.push_back(f);
            f=next(f);
        } while (f!=e);
        return path;
    }
};

// Check every touched cell and its neighbours. Outside this set both fields and
// crossing counts are still uniform, with the original analytically known labels.
struct Region {
    Grid g;
    vector<Byte> marked;
    vector<int> cells;
    explicit Region(Grid grid) : g(grid), marked(g.size()) {}
    void add(int z) {
        Pose p=g.entry(2*z);
        for (int dy=-1;dy<=1;dy++) for (int dx=-1;dx<=1;dx++) {
            int c=g.index(p.x+dx,p.y+dy);
            if (!marked[c]) { cells.push_back(c); marked[c]=1; }
        }
    }
};

struct Totals {
    long long tests=0, laps=0, steps=0;
    void print(const char* mode) const {
        std::cout << mode << " tests " << tests << " laps " << laps << " base_moves " << steps << '\n';
    }
};

vector<Byte> labels(const Ant& a, int bg) {
    vector<Byte> l(2*a.grid.size());
    if (bg%2) {
        for (int e=0; e<int(l.size()); ++e) {
            Pose p=a.grid.entry(e);
            bool right=a.word[bg]=='R';
            int delta=(p.h==3 || (p.h==0 && right) || (p.h==2 && !right));
            l[e]=(p.x+delta+a.grid.width)%2;
        }
    }
    return l;
}

void seedBoard(Ant& a, vector<Byte>& l, Region& region, int seed, int bg) {
    if (!seed) return;
    Grid g=a.grid;
    std::mt19937 rng(seed);
    int r=g.torus?g.width/2:4;
    const int span=g.torus ? g.width : 2*r+1;
    for (int x=-r;x<span-r;++x) for (int y=-r;y<span-r;++y) {
        int c=g.index(x,y);
        if (a.board[c]%2==0) a.board[c]=2*(rng()%(a.word.size()/2));
        region.add(c);
    }
    if (bg%2==0 && seed%2) return;
    // Create odd cells by toggling twelve complete frozen contours.
    for (int t=0;t<12;++t) {
        int x=int(rng()%span)-r;
        int y=int(rng()%span)-r;
        int start=2*g.index(x,y)+int(rng()%2);
        for (int e : a.contour(start)) {
            l[e]^=1;
            a.board[e/2]=(a.board[e/2]+1)%a.word.size();
            region.add(e/2);
        }
    }
}

bool parity(const Ant& a, const vector<Byte>& l, int c) {
    return a.board[c]%2 == (l[2*c]^l[2*c+1]);
}

bool residue(const Ant& b, const vector<int>& count, const vector<Byte>& initial,
             int e, int weight, int modulus) {
    auto value=[&](int f){return (count[f]+weight*initial[f])%modulus;};
    return value(e)==value(b.next(e));
}

void certified(Grid g, const string& v, int k, int bg, int seed, int laps, Totals& totals) {
    Ant a(g,repeat(v,2),bg), b(g,repeat(v,2*k),k*bg);
    Region region(g);
    region.add(g.cell(home));
    if (g.torus) for (int c=0;c<g.size();++c) region.add(c);
    auto l=labels(a,bg);
    seedBoard(a,l,region,seed,bg);
    auto initial=l;
    for (int c : region.cells) b.board[c]=k*a.board[c];
    vector<int> count(2*g.size()), first(g.size(),-1), second(g.size(),-1);
    vector<Byte> base(g.size()), passes(g.size()), used(g.size());
    first[g.cell(home)]=second[g.cell(home)]=0;
    const bool symmetric=seed==0;
    auto checkReturn=[&](const Ant& w, bool isBase) {
        require(w.head==home,"missed return");
        for (int c : region.cells) {
            if (symmetric) {
                Pose p=g.entry(2*c);
                require(w.board[c]==w.board[g.index(p.x,-1-p.y)],"mirror");
            }
            if (isBase) {
                require(parity(a,l,c),"C2");
                for (int e : {2*c,2*c+1}) require(l[e]==l[a.next(e)],"C1");
            } else {
                for (int e : {2*c,2*c+1}) require(residue(b,count,initial,e,k,2*k),"crossing residue");
            }
        }
    };
    int T=0;
    for (int i=0; i<laps; ++i) {
        auto path=a.contour(g.side(home));
        int L=int(path.size());
        for (int e : path) region.add(e/2);
        checkReturn(a,true);
        for (int c : region.cells) { base[c]=a.board[c]; passes[c]=used[c]=0; }
        for (int e : path) require(++passes[e/2]<=2,"third entry");
        for (int c : region.cells)
            require(passes[c]!=2 || base[c]%2==0,"odd double entry");
        for (int q=0;q<L;++q) {
            require(a.head==g.entry(path[q]) && (!q || !(a.head==home)),"base path");
            a.step();
            int& f=first[g.cell(a.head)];
            if (f<0) f=T+q+1;
        }
        require(a.head==home,"base endpoint");
        for (int c : region.cells)
            require(a.board[c]==(base[c]+passes[c])%a.word.size(),"base update");
        for (int m=0; m<k; ++m) {
            checkReturn(b,false);
            for (int c : region.cells) {
                require(b.board[c]==(k*base[c]+m*passes[c])%b.word.size(),"round board");
                require(b.word[b.board[c]]==a.word[base[c]],"displayed letter");
            }
            for (int q=0;q<L;++q) {
                int c=path[q]/2;
                require(b.head==g.entry(path[q]),"dilated path");
                require(b.board[c]==(k*base[c]+used[c])%b.word.size(),"prefix state");
                require(b.word[b.board[c]]==a.word[base[c]],"turn before write");
                ++used[c];
                b.step();
                ++count[g.side(b.head)];
                int& f=second[g.cell(b.head)];
                if (f<0) f=k*T+m*L+q+1;
            }
        }
        for (int c : region.cells) {
            require(b.board[c]==k*a.board[c],"scaled board");
            require((first[c]<0)==(second[c]<0),"footprint membership");
            if (first[c]>T) {
                require(second[c]==k*T+(first[c]-T),"first arrival");
                require(first[c]<=second[c] && second[c]<=k*first[c],"footprint inclusions");
            }
        }
        for (int e : path) l[e]^=1;
        T+=L;
        ++totals.laps;
    }
    checkReturn(a,true);
    checkReturn(b,false);
    ++totals.tests;
    totals.steps+=T;
}

void longRun(const string& v, int k, int bg, Totals& totals) {
    Grid g{1200,false};
    Ant a(g,repeat(v,2),bg),b(g,repeat(v,2*k),k*bg);
    vector<Pose> path;
    int T=0;
    while (T<600000) {
        path.clear();
        do {
            require(int(path.size())<2*g.size(),"no base return within side limit");
            path.push_back(a.head);
            a.step();
            ++T;
        } while (!(a.head==home));
        for (int m=0; m<k; ++m) {
            for (Pose p : path) {
                require(b.head==p,"long trajectory");
                b.step();
            }
            require(b.head==home,"long endpoint");
        }
        ++totals.laps;
    }
    for (int c=0;c<g.size();++c) require(b.board[c]==k*a.board[c],"long final board");
    ++totals.tests;
    totals.steps+=T;
}

// A negative control succeeds only on the specific expected discrepancy.
void controls() {
    Grid g{200,false};
    const int e=g.side(home);
    Ant a(g,"LLRR",0);
    auto l=labels(a,0);
    a.board[g.cell(home)]=1;
    require(!parity(a,l,g.cell(home)),"C2 accepted one odd cell");
    auto check=[&](const string& v,int k,int bg,int t,int modulus,int raw,int weight,bool expected) {
        Ant b(g,repeat(v,2*k),k*bg);
        auto start=labels(Ant(g,repeat(v,2),bg),bg);
        vector<int> N(2*g.size());
        for (int j=0;j<t;++j) { b.step(); ++N[g.side(b.head)]; }
        require(b.head==home && N[e]==raw && N[b.next(e)]==0,"wrong control witness");
        require(residue(b,N,start,e,weight,modulus)==expected,"wrong control residue");
    };
    check("RL",2,1,8,4,2,0,false);
    check("RL",2,1,8,4,2,2,true);
    check("LR",2,0,16,8,4,0,false);
    check("LR",2,0,16,4,4,0,true);
    // Too large a modulus for RRRRLL. Find the precise type of failure at a return.
    Ant w(g,"RRRRLL",0);
    vector<int> N(2*g.size());
    bool mismatch=false;
    for (int t=1;t<=1000 && !mismatch;++t) {
        w.step(); ++N[g.side(w.head)];
        if (w.head==home) for (int y=-20;y<=20;++y) for (int x=-20;x<=20;++x)
            for (int f : {2*g.index(x,y),2*g.index(x,y)+1}) {
                require(residue(w,N,l,f,0,2),"mod 2 should hold");
                if (!residue(w,N,l,f,0,4)) mismatch=true;
            }
    }
    require(mismatch,"missing mod 4 discrepancy for RRRRLL");
    std::cout << "controls 6 passed\n";
}

int main(int argc,char** argv) {
    string context;
    try {
        require(argc==2,"usage: laps controls|cert|long");
        string mode=argv[1];
        if (mode=="controls") { controls(); return 0; }
        require(mode=="cert" || mode=="long","unknown mode");
        Totals totals;
        for (int n=1;n<=5;++n) for (int u=0;u<(1<<n);++u) {
            string v;
            for (int j=0;j<n;++j) v+=(u>>j&1)?'R':'L';
            context=v;
            if (mode=="cert") for (int k=1;k<=4;++k) {
                for (int bg=0;bg<2*n;++bg) certified({200,false},v,k,bg,0,150,totals);
                for (int s=1;s<=6;++s) certified({200,false},v,k,s>4,100*u+s,40,totals);
                for (int side : {4,6,8}) {
                    for (int s=1;s<=5;++s) certified({side,true},v,k,0,7*u+s,60,totals);
                    for (int bg=0;bg<2;++bg) certified({side,true},v,k,bg,0,60,totals);
                }
            }
            if (mode=="long" && u>0 && u<(1<<n)-1)
                for (int bg=0;bg<2;++bg) for (int k=2;k<=3;++k) longRun(v,k,bg,totals);
        }
        if (mode=="cert") require(totals.tests==8760 && totals.laps==681600,"incomplete certificate tests");
        if (mode=="long") require(totals.tests==208 && totals.steps>=208LL*600000,"incomplete long runs");
        totals.print(mode.c_str());
    } catch (const std::exception& ex) {
        std::cerr << "FAIL " << context << " " << ex.what() << '\n';
        return 1;
    }
}
