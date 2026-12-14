#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

constexpr int K=8, H=700, L=16, G=K+2*L;
using Budgets = array<int,G>;
using U64 = uint64_t;
int k, horizon, lags;
U64 visited, limit;
int deepest;
int word[H+1], allowed[H+1];
vector<pair<int,int>> changes;

struct Cone {
    int group=0,used=0,pivot[K]={};
    Cone add(int p,int c) const {
        Cone next=*this;
        next.used |= 1<<c; next.pivot[c]=p;
        return next;
    }
    bool hit(int x) const {
        for(int b=used;b;b&=b-1){
            int c=__builtin_ctz(b);
            if(word[x-pivot[c]]!=c)return false;
        }
        return true;
    }
    bool possible(int y) const {
        if(y>horizon)return true;
        for(int b=used;b;b&=b-1){
            int c=__builtin_ctz(b);
            if(!(allowed[y-pivot[c]]&(1<<c)))return false;
        }
        return true;
    }
};
struct Demand { Cone cone; int twice; };
struct State {
    vector<Cone> waiting;
    vector<Demand> live;
    Budgets slack{};
};
State level[H+1];

void narrow(int x,int m){
    assert(1<=x && x<=horizon && m && (m&allowed[x])==m);
    if(m!=allowed[x]){
        changes.emplace_back(x,allowed[x]); allowed[x]=m;
    }
}
void restore(size_t checkpoint){
    while(changes.size()>checkpoint){
        auto p=changes.back();changes.pop_back();allowed[p.first]=p.second;
    }
}

bool fix_letter(int x){
    int m=allowed[x];
    auto pair_ok = [m](int y,int z){
        if(allowed[z]==m)swap(y,z);
        if(allowed[y]!=m || !(allowed[z]&m))return true;
        if(allowed[z]==m)return false;
        narrow(z,allowed[z]^m);return true;
    };
    for(int y=1; x+y<=horizon; ++y)
        if(y!=x && !pair_ok(y,x+y))return false;
    for(int y=1; 2*y<x; ++y)
        if(!pair_ok(y,x-y))return false;
    return true;
}

bool close(State& S,size_t head){
    for(;;){
        while(head<changes.size()){
            auto change=changes[head++];
            int x=change.first;
            if(__builtin_popcount(allowed[x])==1 && !fix_letter(x))return false;
        }
        bool again=false;
        size_t kept=0;
        for(const Demand &rule:S.live){
            const Cone &P=rule.cone;
            int &slack=S.slack[P.group];
            int unique=0;
            for(int m=P.used;m;m&=m-1){
                int y=rule.twice-P.pivot[__builtin_ctz(m)];
                if(P.possible(y)){
                    if(unique){unique=-1;break;}
                    unique=y;
                }
            }
            if(!unique){
                if(--slack<0)return false;
                if(!slack)again=true;
            }else if(unique>0 && !slack){
                if(unique<=horizon){
                    for(int m=P.used;m;m&=m-1){
                        int c=__builtin_ctz(m);
                        narrow(unique-P.pivot[c],1<<c);
                    }
                }
            }else S.live[kept++]=rule;
        }
        S.live.resize(kept);
        if(!again && head==changes.size())return true;
    }
}

int tail_cap(int d,int a){
    int best=1;
    for(int s=(1<<d)-1;s>0;--s){
        if(__builtin_popcount(s)<=best)continue;
        bool valid=true;
        for(int j=1;j<d;++j)if(word[j]==a && (s&(s>>j))){valid=false;break;}
        if(valid)best=__builtin_popcount(s);
    }
    return best;
}

bool advance(int x,int a,State& S,const State& prev){
    S.slack=prev.slack;
    S.live=prev.live;S.waiting.clear();
    for(const Cone& P:prev.waiting){
        if(!P.hit(x)){
            S.waiting.push_back(P);
            continue;
        }
        if(2*x<=horizon)S.live.push_back({P,2*x});
        for(int c=0;c<k;++c)
            if(!(P.used&(1<<c)))S.waiting.push_back(P.add(x,c));
    }
    if(x<=lags){
        int d=level[0].slack[a];
        int count=0;
        for(int i=1;i<=x;++i)count+=word[i]==a;
        for(int out=0;out<=1;++out){
            if(!out && count==1)continue;
            int g=K+2*(x-1)+out;
            S.slack[g]=d+(out?tail_cap(x,a):count)-1;
            for(int c=0;c<k;++c)if(c!=a){
                Cone P;P.group=g;
                S.waiting.push_back(P.add(0,out?c:a).add(x,out?a:c));
            }
            Cone P;P.group=g;
            S.live.push_back({P.add(0,a),2*x});
        }
    }
    return true;
}

bool search(int x,int used){
    if(++visited>limit)throw runtime_error("visit limit reached");
    deepest=max(deepest,x-1);
    if(x>horizon){
        printf("prefix: ");for(int i=1;i<=horizon;i++)printf("%d",word[i]+1);
        puts("");return true;
    }
    State& S=level[x];const State& prev=level[x-1];
    size_t checkpoint=changes.size();
    int options=allowed[x]&((1<<(used+1))-1);
    for(int m=options;m;m&=m-1){
        int c=__builtin_ctz(m);word[x]=c;narrow(x,1<<c);
        if(advance(x,c,S,prev) && close(S,checkpoint) && search(x+1,max(used,c+1)))return true;
        restore(checkpoint);
    }
    return false;
}

bool run(){
    level[0].waiting.clear();
    for(int i=0;i<k;i++){
        Cone P;P.group=i;level[0].waiting.push_back(P.add(0,i));
    }
    for(int i=1;i<=horizon;i++)allowed[i]=(1<<k)-1;
    visited=0;deepest=0;changes.clear();
    printf("k=%d H=%d lags=%d deficits=",k,horizon,lags);
    for(int i=0;i<k;i++)printf(" %d",level[0].slack[i]);
    fflush(stdout);
    bool result=search(1,0);
    printf(": nodes=%llu deepest=%d %s\n",(unsigned long long)visited,deepest,result?"SURVIVOR":"excluded");
    fflush(stdout);return result;
}

bool distribute(int i,int d){
    if(i==k-1){level[0].slack[i]=d;return run();}
    for(int v=0;v<=d;v++){
        level[0].slack[i]=v;
        if(distribute(i+1,d-v))return true;
    }
    return false;
}

int main(int argc,char**argv){
    if(argc<5){fprintf(stderr,"args: k horizon lags total_deficit [--vec d0,d1,...]\n");return 2;}
    k=atoi(argv[1]);horizon=atoi(argv[2]);lags=atoi(argv[3]);int d=atoi(argv[4]);
    limit=10000000000ULL;
    if(k<2||k>K||horizon<2*lags||horizon<4||horizon>H||lags<0||lags>L||d<0)return 2;
    try{
        if(argc>=7 && string(argv[5])=="--vec"){
            stringstream ss(argv[6]); string tok; int idx=0, sum=0;
            while(getline(ss,tok,',')){
                int v=atoi(tok.c_str()); if(idx>=k||v<0)return 2;
                level[0].slack[idx++]=v; sum+=v;
            }
            if(idx!=k||sum!=d)return 2;
            return run()?1:0;
        }
        return distribute(0,d)?1:0;
    }catch(const exception&e){fprintf(stderr," %s\n",e.what());return 2;}
}
