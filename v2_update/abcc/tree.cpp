#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <cstdlib>
#include <string>
#include <vector>
#include <iostream>
using namespace std;
using Bits = unsigned __int128;
constexpr int M=126, K=11, L=16;
int k=6,D=6,H=100,n=0,q=0,B[K+1],a[M+1],lim=0;
Bits pos[K], ban[K], poss[K], rev[K];
inline Bits around(int c,int s){return (pos[c]<<s)|(rev[c]>>(127-s));}
int low[K],charge[K][M+1];
int alpha_cache[1<<L];
inline Bits bit(int p){return Bits(1)<<p;}
inline int first(Bits b){return uint64_t(b)?__builtin_ctzll(b):64+__builtin_ctzll(uint64_t(b>>64));}
inline int cnt(Bits b){return __builtin_popcountll(b)+__builtin_popcountll(b>>64);}
int alpha(unsigned forbid,int len){
 if(len>L)return len;
 unsigned key=(forbid&((1u<<len)-2))|(1u<<len);
 if(len<2)return len;
 int &v=alpha_cache[key>>1]; if(v)return v;
 auto rec=[&](auto &self,int mask)->int{
  if(!mask)return 0;
  int i=__builtin_ctz(mask);
  int rem=mask&(mask-1);
  if(!(rem&(forbid<<i)))return 1+self(self,rem);
  return max(1+self(self,rem&~(forbid<<i)),self(self,rem));
 };
 return v=rec(rec,(1<<len)-1);
}
struct Mark {int p,c;};
using Pat=array<Mark,K+1>;
inline bool ok(int p,int c){return p>M || bool(poss[c]&bit(p));}
inline bool fits(const Pat &P,int m,int y){
 for(int i=0;i<m;i++)if(y<=P[i].p || !ok(y-P[i].p,P[i].c)) return false;
 return true;
}
int cut(Pat &P,int m,Bits hits,int used,int mx,int s,int shift);
int bound(Pat &P,int m,Bits hits,int used,int mx){
 if(!hits)return 0;
 Bits after=hits&~(bit(mx)-1);
 // Capacity cut deliberately omitted. The same test works at every true k.
 int ans=0;
 int i=0;
 for(Bits h=after;h && i<3;h&=h-1){
  int x=first(h);
  ans=max(ans,cut(P,m,hits,used,mx,x,0)-++i);
 }
 for(Bits h=hits&(bit(mx)-1);h;h&=h-1)
   ans=max(ans,cut(P,m,hits,used,mx,first(h),0));
 return ans;
}
int cut(Pat &P,int m,Bits hits,int used,int mx,int s,int shift){
 int old=0,left=0;
 for(int j=0;j<m;j++){
  int p=P[j].p;
  int y=p<s?2*s-p:2*p-s;
  if(y>max(s,mx) && fits(P,m,y) && ok(y-s,P[j].c)){
   if(p<s)left=1;else old++;
  }
 }
 int v=2-old-left;
 if(m<k){
  P[m]={s,0};
  for(int c=0;c<q;c++)if(!(used>>c&1)){
   Bits g=hits & (s<0?pos[c]:around(c,s));
   if(g){
    P[m].c=c;
    // For exterior children use translated marks.
    if(s<0){
     Pat R; R[0]={0,c};
     for(int j=0;j<m;j++)R[j+1]={P[j].p+shift,P[j].c};
     v+=bound(R,m+1,g,used|(1<<c),mx+shift);
    }else v+=bound(P,m+1,g,used|(1<<c),max(mx,s));
   }
  }
 }
 return v;
}
struct Row {
 int r,c,side,base;
 int p[K],v[M+1];
};
Row rows[2*M];
int nr;
#include "tail.hpp"
int reject(){
 nr=0;
 for(int c=0;c<q;c++){
  poss[c]=pos[c] | (~(bit(n+1)-1)&~ban[c]);
  low[c]=0;
  fill(charge[c],charge[c]+n+1,0);

 }
 int total=0;
 for(int r=1;r<=n;r++){
  int c=a[r];
  for(int side=0;side<2;side++){
   Row &R=rows[nr++]; R.r=r;R.c=c;R.side=side;
   int m=1+(!ok(2*r,c));
   int e=side?alpha(unsigned(pos[c]),r):cnt(pos[c]&(bit(r+1)-1));
   R.base=m-(side?0:e);
   fill(R.p,R.p+q,0);
   fill(R.v,R.v+n-r+1,0);
   for(int b=0;b<q;b++)if(b!=c){
    int x=side?b:c,y=side?c:b;
    Pat P;P[0]={0,x};P[1]={r,y};
    Bits hits=pos[x]&around(y,r);
    int used=(1<<x)|(1<<y);
    int p=bound(P,2,hits,used,r);
    for(Bits h=pos[x]&(pos[y]>>r);h;h&=h-1){
     int t=first(h);
     int w=cut(P,2,around(x,t)&around(y,r+t),used,r,-t,t);
     R.v[t]=w;
     p=max(p,w-alpha(unsigned(pos[x]|pos[y]),t));
    }
    R.p[b]=p;R.base+=p;
   }
   int step=R.base;
   int f[K]; copy(R.p,R.p+q,f);
   if(side)charge[c][r]=max(charge[c][r],step);
   int d=step-(side?e:0);
   for(int t=1;t<=n-r;t++)if(R.v[t]){
    int b=a[side?t:t+r];
    int w=R.v[t];
    if(w<=f[b])continue;
    step+=w-f[b];f[b]=w;
    int s=side?r+t:t;
    charge[c][s]=max(charge[c][s],step);
    d=max(d,step-alpha(unsigned(pos[c]),s));
   }
   if(d>low[c]){
    total+=d-low[c];low[c]=d;
    if(total>D)return 2;
   }
  }
 }
 int last[K]={};
 for(int s=1;s<=n;s++){
  int sum=0;
  for(int c=0;c<q;c++){
   last[c]=max(last[c],charge[c][s]);
   sum+=max(low[c],last[c]);
  }
  if(sum>D+s)return 3;
 }
 steps=0;slack=D-total;return pack()?0:4;
}
long long nodes=0,edges=0;int deepest=0;
vector<unsigned char> trace;long long tags[5]={};
string prefix;
bool dfs(){
 deepest=max(deepest,n);
 nodes++;
 if(n==H || (lim && nodes>lim)){
  for(int i=1;i<=n;i++) cout<<char(65+a[i]);
  cout<<"\n";return false;
 }
 int end=min(k,q+1);
 for(int c=0;c<end;c++){
  if(!prefix.empty() && n<int(prefix.size()) && c!=prefix[n]-65)continue;
  if(ban[c]&bit(n+1))continue;
  int old=q; q=max(q,c+1);a[++n]=c;
  Bits tmp=ban[c];ban[c]|=pos[c]<<n;
  pos[c]|=bit(n);rev[c]|=bit(127-n);edges++;
  int reason=reject();
  trace.push_back(reason);tags[reason]++;
  if(reason==0 && !dfs())return false;
  pos[c]^=bit(n);rev[c]^=bit(127-n);ban[c]=tmp;q=old;a[n--]=-1;
 }
 return true;
}
int main(int argc,char**argv){
 if(argc<5 || argc>7)return 1;
 k=atoi(argv[1]);D=atoi(argv[2]);H=atoi(argv[3]);lim=atoi(argv[4]);
 if(argc>6)prefix=argv[6];
 assert(k>=2 && k<=K && H>=1 && H<=M && D>=0);
 B[0]=2;for(int i=1;i<=k;i++)B[i]=B[i-1]*i+2;
 assert(2*H<=k*B[k-1]-D);
 fill(a,a+M+1,-1);
 bool ok=dfs();

 cout<<k<<" D="<<D<<" H="<<H<<" nodes="<<nodes<<" edges="<<edges<<" depth="<<deepest<<" "<<(ok?"excluded":(n==H?"survivor":"limit"))<<" tags";
 for(auto t:tags)cout<<" "<<t;
 cout<<endl;
 if(!ok)return n==H?2:3;
 if(argc>5 && strcmp(argv[5],"-")){
  FILE *f=fopen(argv[5],"wb");
  if(!f || fwrite(trace.data(),1,trace.size(),f)!=trace.size() || fclose(f))return 4;
 }
}
