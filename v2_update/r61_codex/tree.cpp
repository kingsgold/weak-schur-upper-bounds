// r61. Rebuild all patterns from the coloured prefix. Coordinates 1..2H
// are in the head. Coordinates BASE+i refer to N-i, including offset zero.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <stdexcept>
#include <string>
#include <cstdint>
using namespace std;
constexpr int H=70, BASE=2*H+1, L=16, W=BASE+L, M=6, K=62;
constexpr int R=60;
using Mask=uint64_t;
Mask bit(int c) { return Mask(1)<<c; }
int first(Mask m){return __builtin_ctzll(m);}
bool unit(Mask m){return m && !(m&(m-1));}
bool trace=false;
string pin;
int fixedA,fixedB,firstExtra=-1,secondExtra=-1;
int w[H+1],k,D,h,endlen,depth,peak;
long long nodes,limit,edges;
Mask dom[W];
vector<int> queue1;
bool changed;
bool restrictTo(int x,Mask mask){
    Mask old=dom[x], v=old&mask;
    if(v==old)return true;
    if(!v)return false;
    dom[x]=v; changed=true;
    if(unit(v))queue1.push_back(x);
    return true;
}
bool weak(){
    for(int u=0;u<int(queue1.size());u++){
        int x=queue1[u]; Mask b=dom[x];
        auto step=[b](int i,int j){
            if(dom[i]==b)return restrictTo(j,~b);
            if(dom[j]==b)return restrictTo(i,~b);
            return true;
        };
        if(x<BASE){
            for(int i=1;i+x<=2*h;i++)if(i!=x&&!step(i,i+x))return false;
            for(int i=1;2*i<x;i++)if(!step(i,x-i))return false;
            for(int i=BASE;i+x<BASE+endlen;i++)if(!step(i,i+x))return false;
        }else{
            for(int i=BASE;i<BASE+endlen;i++)if(i!=x&&!step(i,abs(i-x)))return false;
        }
    }
    queue1.clear();return true;
}
struct Pat {
    int n,x[M],c[M]; Mask seen;
    Pat add(int pos,int a) const{
        Pat p=*this; p.x[p.n]=pos;p.c[p.n++]=a;p.seen|=bit(a);return p;
    }
    bool can(int y) const{
        for(int i=0;i<n;i++)if(!(dom[y-x[i]]&bit(c[i])))return false;
        return true;
    }
    bool force(int y) const{
        for(int i=0;i<n;i++)if(!restrictTo(y-x[i],bit(c[i])))return false;
        return true;
    }
};
struct Rule {
    Pat p;
    int y,only; // y<0: a single specified candidate at -y
    bool choice(int i) const {
        int u=y/2;
        if(p.x[i]>=u)return false;
        int z=y-p.x[i];
        for(int q=0;q<p.n;q++)if(z<=p.x[q])return false;
        return p.can(z);
    }
    bool tighten() const {
        if(only>0)return p.force(only);
        if(only==0)return true;
        int x=-1,z=-1;
        for(int i=0;i<p.n;i++)if(choice(i)){
            if(x==-1)x=i;
            else if(z==-1)z=i;
            else return true;
        }
        if(x==-1)return false;
        if(z==-1)return p.force(y-p.x[x]);
        return restrictTo(y-p.x[x]-p.x[z],bit(p.c[x])|bit(p.c[z]));
    }
    bool failed(){
        if(y<0){only=p.can(-y)?-y:0;return only==0;}
        only=0;
        for(int i=0;i<p.n;i++){
            int z=y-p.x[i];
            if(!choice(i))continue;
            if(only){only=-1;break;}
            only=z;
        }
        return only==0;
    }
};
vector<Rule> rules;
struct Pack {
    int a=0,b=0,r=0,t=0; // b<0 means only a at offsets <t. Otherwise require b at offset i+r
    unsigned mask=0,conflict=0;
    int cap=0;
    unsigned allbest=0;
    void expand(unsigned left,unsigned chosen,int size){
        if(size+__builtin_popcount(left)<cap)return;
        if(!left){
            if(size>cap){cap=size;allbest=chosen;}
            else allbest&=chosen;
            return;
        }
        int i=__builtin_ctz(left);left&=left-1;
        expand(left&~(conflict<<i),chosen|(1u<<i),size+1);
        expand(left,chosen,size);
    }
    int refresh(){
        if(!t)return 0;
        if(t+r>endlen)return cap=t;
        mask=conflict=0;
        for(int i=0;i<t;i++){
            if((dom[BASE+i]&bit(a)) && (b<0||(dom[BASE+i+r]&bit(b))))mask|=1u<<i;
            if(i && (dom[i]==bit(a) || (b>=0&&(i==r||dom[i]==bit(b)))))conflict|=1u<<i;
        }
        cap=0; allbest=0;
        expand(mask,0,0);
        return cap;
    }
    bool force(int slack){
        if(!t||t+r>endlen||slack!=0)return true;
        for(unsigned m=allbest;m;m&=m-1){
            int i=__builtin_ctz(m);
            if(!restrictTo(BASE+i,bit(a)) || (b>=0&&!restrictTo(BASE+i+r,bit(b))))return false;
        }
        return true;
    }
};
#include "paired.hpp"
struct Group {int owner,lag,boundary,lo,hi,loss; Pack tail;};
// Each cell stores alternative cuts of one pattern. Only children of
// a single cut can be added. Indices survive vector reallocation.
struct Alt {int lo,hi,base,loss;Pack tail;vector<int> child;};
struct Cell {int loss=0;vector<int> cuts;};
vector<Alt> alts;
vector<Cell> cells;
vector<int> pairs_;
vector<Group> groups;
using Hits=vector<int>;
int countRules(){return int(rules.size());}
int expandCell(Pat p,const Hits& hits,int len){
    Cell cell;
    int top=*max_element(p.x,p.x+p.n);
    Hits inner;
    for(int i=1;i<top;i++){
        int j=0;
        while(j<p.n && i!=p.x[j] && w[abs(i-p.x[j])]==p.c[j])j++;
        if(j==p.n)inner.push_back(i);
    }
    auto cut=[&](int u,int lo,int base){
        Alt alt{lo,countRules(),base,0,{},{}};
        Pat parent=p;
        if(u<0){
            alt.tail={p.c[0],p.c[1],top,-u};
            for(int j=0;j<p.n;j++)parent.x[j]-=u;
        }
        if(p.n<M){
            // A previous hit x can split even an as-yet unseen child
            // with new colour c(u-x). Include such children explicitly.
            Mask next=0;
            for(int y:hits)if(y!=u&&y+max(-u,0)<=len)next|=bit(w[abs(y-u)]);
            for(int i:inner)if(i!=u)next|=bit(w[abs(i-u)]);
            if(u<0)for(int t=1;t< -u;t++)if(w[t]==p.c[0]&&w[t+top]==p.c[1])next|=bit(w[-u-t]);
            for(Mask m=next&~p.seen;m;m&=m-1){
                int a=first(m);
                Hits branch;
                for(int y:hits)if(y>u&&y+max(-u,0)<=len&&w[y-u]==a)
                    branch.push_back(y+max(-u,0));
                int j=expandCell(parent.add(max(u,0),a),branch,len);
                if(j>=0)alt.child.push_back(j);
            }
        }
        cell.cuts.push_back(int(alts.size()));
        alts.push_back(move(alt));
    };
    const int pivots=p.n==2?5:1;
    for(int i=0;i<min(pivots,(int)hits.size());i++){
        int lo=countRules();
        rules.push_back({p,2*hits[i],0});
        cut(hits[i],lo,-i);
    }
    // Take an interior pivot u. At most one old exception on the
    // left, and at most one per right pole q, namely 2q-u.
    for(int u:inner){
        int lo=countRules(),base=1;
        rules.push_back({p,2*u,0});
        for(int j=0;j<p.n;j++)if(u<p.x[j]){
            int y=2*p.x[j]-u;
            if(y>top){
                // At y the q-entry reads c(q-u), known already. Replace
                // that test by the necessary colour of the gap y-u.
                Pat right=p;
                right.x[j]=u;
                rules.push_back({right,-y,0});base--;
            }
        }
        cut(u,lo,base);
    }
    if(p.n==2)for(int t=1;t+top<=len;t++)if(w[t]==p.c[0]&&w[t+top]==p.c[1]){
        int lo=countRules(),cost=0;
        if(t<=top||w[t-top]!=p.c[1])cost++;else rules.push_back({Pat{}.add(0,p.c[0]),-2*t,0});
        rules.push_back({Pat{}.add(0,p.c[1]).add(t,p.c[0]),-2*(t+top),0});
        cut(-t,lo,cost);
    }
    if(cell.cuts.empty())return -1;
    cells.push_back(move(cell));return (int)cells.size()-1;
}
void addPair(int a,int b,int r,int len){
    Hits hits;
    for(int y=r+1;y<=len;y++)if(w[y]==a&&w[y-r]==b)hits.push_back(y);
    int j=expandCell(Pat{}.add(0,a).add(r,b),hits,len);
    if(j>=0)pairs_.push_back(j);
}
int price(int id){
    Cell &p=cells[id];
    p.loss=0;
    for(int z:p.cuts){
        Alt& v=alts[z];
        v.loss=v.base-v.tail.refresh();
        for(int q=v.lo;q<v.hi;q++)v.loss+=rules[q].failed();
        for(int child:v.child)v.loss+=price(child);
        p.loss=max(p.loss,v.loss);
    }
    return p.loss;
}
bool enforce(int id,int slack){
    const Cell &p=cells[id];
    for(int z:p.cuts){
        Alt& v=alts[z];
        int room=slack+p.loss-v.loss;
        request(v.tail,room);
        if(room)continue; // all child patterns have at least 3 points, hence no tail
        if(!v.tail.force(0))return false;
        for(int q=v.lo;q<v.hi;q++)if(!rules[q].tighten())return false;
        for(int child:v.child)if(!enforce(child,0))return false;
    }
    return true;
}
void build(int len,int used){
    rules.clear(); alts.clear(); cells.clear(); pairs_.clear();groups.clear();
    int count[K]={};
    for(int r=1;r<=min(R,len);r++){
        int a=w[r];count[a]++;
        for(int out=0;out<2;out++){

            int lo=int(pairs_.size());
            for(int b=0;b<used;b++)if(a!=b)addPair(out?b:a,out?a:b,r,len);
            groups.push_back({a,r,out?0:count[a],lo,int(pairs_.size()),0,
                              {a,-1,0,out?r:0}});
        }
    }
}
// Each colour must meet all its deadlines in the same tail.
bool fits(const int *lower,int total){
    int amount[K]={},due[K][L]={},order[L]={},n=0,slots=0;
    unsigned ban[K]={},freeAt[K]={};
    for(const Group &g:groups)if(!g.boundary&&g.lag<=endlen){
        int a=g.owner;
        int rem=a<2?0:D-total;
        int required=g.loss+g.tail.cap-lower[a]-rem;
        if(required<=amount[a])continue;
        slots+=required-amount[a];
        if(slots>g.lag)return false;
        if(!amount[a])order[n++]=a;
        while(amount[a]<required)due[a][amount[a]++]=g.lag;
    }
    for(int i=0;i<n;i++){
        int a=order[i];
        for(int j=0;j<endlen;j++){
            if(dom[BASE+j]&bit(a))freeAt[a]|=1u<<j;
            if(j && dom[j]==bit(a))ban[a]|=1u<<j;
        }
    }
    auto go=[&](auto&& self,int i,int j,unsigned used,unsigned restricted)->bool{
        if(i==n)return true;
        int a=order[i];
        unsigned avail=freeAt[a]&~used&~restricted&((1u<<due[a][j])-1);
        for(;avail;avail&=avail-1){
            int x=__builtin_ctz(avail);
            unsigned now=used|(1u<<x);
            if(j+1==amount[a]){
                if(self(self,i+1,0,now,0))return true;
            }else if(self(self,i,j+1,now,restricted|((1u<<x)-1)|(ban[a]<<x)))return true;
        }
        return false;
    };
    return go(go,0,0,0,0);
}

#include "deadline.hpp"
bool test(int len,int used){
    queue1.clear();
    fill(dom,dom+W,bit(k)-1);
    for(int x=1;x<=len;x++)if(!restrictTo(x,bit(w[x])))return false;
    if(!weak())return false;
    build(len,used);
    for(;;){
        changed=false;
        int lower[K]={fixedA,fixedB},total=fixedA+fixedB;
        if(firstExtra>=2){lower[firstExtra]++;total++;}
        if(secondExtra>=2){lower[secondExtra]++;total++;}
        for(auto &g:groups){
            int a=g.owner,r=g.lag;
            g.loss=1+!(dom[2*r]&bit(a))-g.boundary-g.tail.refresh();
            for(int j=g.lo;j<g.hi;j++){
                g.loss+=price(pairs_[j]);
            }
            if(a<2 && g.loss>lower[a])return false;
            if(g.loss>lower[a]){
                total+=g.loss-lower[a];lower[a]=g.loss;
                if(total>D)return false;
            }
        }
        wants.clear();
        for(auto &g:groups){
            // Only a tight inequality can force any of its remaining slots.
            int slack=(g.owner<2?0:D-total)+lower[g.owner]-g.loss;
            request(g.tail,slack);
            if(!g.tail.force(slack))return false;
            if(!slack && (dom[2*g.lag]&bit(g.owner))&&!restrictTo(2*g.lag,bit(g.owner)))return false;
            for(int j=g.lo;j<g.hi;j++){
                if(!enforce(pairs_[j],slack))return false;
            }
        }
        if(!weak())return false;
        if(!changed){
            if(!deadlines(lower,total,len))return false;
            if(!fits(lower,total))return false;
            return possible();
        }
    }
}
bool visit(int len,int used){
    if(++nodes>limit)throw runtime_error("limit");
    depth=max(len,depth);
    if(len==h){for(int i=1;i<=len;i++)printf("%d ",w[i]);puts("");return true;}
    Mask branch=len?dom[len+1]:bit(0);
    for(int a=0;a<=used&&a<k;a++){
        if(!(branch&bit(a)) || (!pin.empty() && pin[len]!=65+a))continue;
        peak=max(peak,a+1);edges++;
        w[len+1]=a;
        if(trace){
            for(int i=1;i<=len+1;i++)putchar(65+w[i]);
            putchar('\n');
        }
        if(test(len+1,max(used,a+1))&&visit(len+1,max(used,a+1)))return true;
    }
    return false;
}
int main(int argc,char**argv){
    if(argc<8||argc>10)return 2;
    if(argc>8)firstExtra=atoi(argv[8]);
    if(argc>9)secondExtra=atoi(argv[9]);
    trace=getenv("TRACE")!=nullptr;
    if(getenv("PIN"))pin=getenv("PIN");
    fixedA=atoi(argv[6]);fixedB=atoi(argv[7]);
    k=atoi(argv[1]);D=atoi(argv[2]);h=atoi(argv[3]);endlen=atoi(argv[4]);limit=atoll(argv[5]);
    if(k<2||k>K||D<0||h<2||h>H||endlen<0||endlen>L||endlen>h||limit<1)return 2;
    if(fixedA < 0 || fixedB < 0 || fixedA+fixedB>D)return 2;
    if(!pin.empty() && (int(pin.size())!=h || trace))return 2;
    if(argc>8 && (firstExtra<2||firstExtra>=k||fixedA+fixedB+argc-8!=D))return 2;
    if(argc>9 && (secondExtra<firstExtra||secondExtra>=k))return 2;
    int rc=0;
    try{if(visit(0,0))rc=1;}catch(const runtime_error&){rc=3;}
    if(argc>8)printf("extra=%d,%d ",firstExtra,secondExtra);
    printf("a=%d b=%d k=%d D=%d H=%d L=%d nodes=%lld edges=%lld depth=%d peak=%d %s\n",fixedA,fixedB,k,D,h,endlen,nodes,edges,depth,peak,rc==0?"excluded":rc==1?"survivor":"incomplete");
    return rc;
}
