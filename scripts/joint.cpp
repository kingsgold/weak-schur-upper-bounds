#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <sstream>
#include <string>
#include <vector>
using namespace std;

namespace {
constexpr int M=8, L=14, W=800, G=M+2*L;
int k,N,R,D;
bool pool=false;
int upper[M];
long long calls=0;
int deepest=0;
using Mask=uint16_t;
using Color=uint8_t;
Mask dom[W+1];
int a[W+1];
struct Fix { int i,c; };
vector<Fix> queue;
vector<pair<int,Mask>> history;
vector<int> known[M];

bool restrict_to(int x,Mask m){
    Mask t=dom[x]&m;
    if(t==dom[x])return true;
    if(!t)return false;
    history.push_back({x,dom[x]});dom[x]=t;
    if(!(t&(t-1)))queue.push_back({x,__builtin_ctz(t)});
    return true;
}
bool weak_sums(){
    while(!queue.empty()){
        auto [x,c]=queue.back();queue.pop_back();
        Mask other=~(1<<c);
        for(int y:known[c]){
            if(x+y<=N && !restrict_to(x+y,other))return false;
            int d=abs(x-y);
            if(d!=x && d!=y && !restrict_to(d,other))return false;
        }
        known[c].push_back(x);
    }
    return true;
}

struct Pattern {
    uint8_t group=0,len=0;
    Mask used=0;
    uint16_t p[M]={};
    Color col[M]={};
    Pattern append(int t,int c)const{
        Pattern v=*this;
        v.p[len]=t;v.col[len]=c;v.used|=1<<c;v.len++;
        return v;
    }
    bool fits(int x)const{
        for(int j=0;j<len;j++)if(a[x-p[j]]!=col[j])return false;
        return true;
    }
    bool possible(int x)const{
        for(int j=0;j<len;j++){
            int i=x-p[j];
            if(i<=N && !(dom[i]>>col[j]&1))return false;
        }
        return true;
    }
    bool force(int x)const{
        for(int j=0;j<len;j++){
            int i=x-p[j];
            if(i<=N && !restrict_to(i,1<<col[j]))return false;
        }
        return true;
    }
};
struct Choice {
    Pattern pat;
    int anchor;
    int sole()const{
        int candidate=0;
        for(int j=0;j<pat.len;j++){
            int y=2*anchor-pat.p[j];
            if(pat.possible(y)){
                if(candidate)return -1;
                candidate=y;
            }
        }
        return candidate;
    }
};
struct Node {
    vector<Pattern> front[M];
    vector<Choice> conditions;
    int cost[G]={};
    int owner[G]={};
    int groups=0;
    int add_group(int c,int credit){
        int g=groups++;owner[g]=c;cost[g]=-credit;return g;
    }
    void add(Pattern P){front[P.col[0]].push_back(P);}
    bool check(){
        for(;;){
            if(!weak_sums())return false;
            int need[M]={};
            size_t i=0;
            while(i<conditions.size()){
                const Choice& C=conditions[i];
                if(C.sole()){++i;continue;}
                ++cost[C.pat.group];
                conditions[i]=conditions.back();conditions.pop_back();
            }
            for(int g=0;g<groups;g++)need[owner[g]]=max(need[owner[g]],cost[g]);
            if(pool){
                int total=0;for(int c=0;c<k;c++)total+=need[c];
                if(total>D)return false;
                if(total<D)return true;
            }else{
                for(int c=0;c<k;c++){
                    if(need[c]>upper[c])return false;
                    need[c]=upper[c];
                }
            }
            i=0;
            while(i<conditions.size()){
                const Choice& C=conditions[i];
                int g=C.pat.group;
                if(cost[g]!=need[owner[g]]){++i;continue;}
                int y=C.sole();
                if(y<0){++i;continue;}
                if(!y || !C.pat.force(y))return false;
                conditions[i]=conditions.back();conditions.pop_back();
            }
            if(queue.empty())return true;
        }
    }
};
Node layers[W+1];

int packing(int d,int c){
    int block=1;
    for(int i=1;i<d;i++)if(a[i]==c)block|=1<<i;
    auto visit=[&](auto&& self,int avail)->int{
        int best=0;
        while(__builtin_popcount(avail)>best){
            int j=__builtin_ctz(avail);
            best=max(best,1+self(self,avail&~(block<<j)));
            avail&=avail-1;
        }
        return best;
    };
    return visit(visit,(1<<d)-1);
}

void extend(const Node& prev,Node& next,int x,int c){
    next.groups=prev.groups;
    copy_n(prev.cost,prev.groups,next.cost);
    copy_n(prev.owner,prev.groups,next.owner);
    next.conditions=prev.conditions;
    for(int b=0;b<k;b++){
        if(b==c)next.front[b].clear();
        else next.front[b]=prev.front[b];
    }
    for(const Pattern& P:prev.front[c]){
        if(!P.fits(x))next.add(P);
        else{
            next.conditions.push_back({P,x});
            for(int b=0;b<k;b++)if(!(P.used>>b&1))next.add(P.append(x,b));
        }
    }
    if(x<=R){
        int occurrences=count(a+1,a+x+1,c);
        for(bool out:{true,false}){
            Pattern P;
            P.group=next.add_group(c,(out?packing(x,c):occurrences)-1);
            next.conditions.push_back({P.append(0,c),x});
            for(int b=0;b<k;b++)if(b!=c){
                if(out)next.add(P.append(0,b).append(x,c));
                else next.add(P.append(0,c).append(x,b));
            }
        }
    }
}

bool walk(int x,int next_color){
    ++calls;deepest=max(deepest,x-1);
    if(x>N){
        printf("Survivor: ");for(int i=1;i<=N;i++)printf("%d",a[i]+1);puts("");
        return true;
    }
    size_t back=history.size(),sizes[M];
    for(int c=0;c<k;c++)sizes[c]=known[c].size();
    for(int c=0;c<=next_color && c<k;c++)if(dom[x]>>c&1){
        a[x]=c;
        restrict_to(x,1<<c);
        if(weak_sums()){
            extend(layers[x-1],layers[x],x,c);
            if(layers[x].check() && walk(x+1,max(next_color,c+1)))return true;
        }
        queue.clear();
        for(int j=0;j<k;j++)known[j].resize(sizes[j]);
        while(history.size()>back){auto [i,t]=history.back();history.pop_back();dom[i]=t;}
    }
    return false;
}

bool assign_deficits(int c,int left){
    if(c==k-1){upper[c]=left;return walk(1,0);}
    for(int i=left;i>=0;--i){
        upper[c]=i;
        if(assign_deficits(c+1,left-i))return true;
    }
    return false;
}
}
int main(int argc,char**argv){
    if(argc<5){fprintf(stderr,"args: k horizon lag_count total_deficit [--pool | --vec d0,d1,...]\n");return 2;}
    bool use_vec = (argc>=7 && string(argv[5])=="--vec");
    pool = (argc==6 && string(argv[5])=="--pool");
    k=atoi(argv[1]);N=atoi(argv[2]);R=atoi(argv[3]);D=atoi(argv[4]);
    if(k<2||k>M||R<0||R>L||N>W||N<2*R||N<1||D<0)return 2;
    for(int i=1;i<=N;i++)dom[i]=(1<<k)-1;
    Node& base=layers[0];
    for(int c=0;c<k;c++){
        Pattern P;P.group=base.add_group(c,0);base.add(P.append(0,c));
    }
    bool model=false;
    if(use_vec){
        stringstream ss(argv[6]); string tok; int idx=0, sum=0;
        while(getline(ss,tok,',')){
            int v=atoi(tok.c_str()); if(idx>=k||v<0)return 2;
            upper[idx++]=v; sum+=v;
        }
        if(idx!=k||sum!=D)return 2;
        model=walk(1,0);
    } else {
        model=pool?walk(1,0):assign_deficits(0,D);
    }
    printf("k=%d H=%d lags=%d loss<=%d nodes=%lld deepest=%d %s\n",k,N,R,D,calls,deepest,model?"survivor":"excluded");
    return model?1:0;
}
