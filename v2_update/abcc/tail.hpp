// A witness fills only the positions it actually needs. Unfilled cells stay free.
constexpr int T=16;
int slack,steps;
unsigned tmasks[K];
int available(int c,int len) {
 unsigned s=(1u<<len)-1;
 for(int b=0;b<q;b++)if(c!=b)s&=~tmasks[b];
 for(unsigned h=tmasks[c];h;h&=h-1){
  int i=__builtin_ctz(h);
  s&=~(unsigned(pos[c])<<i);
  for(int j=0;j<i;j++)if(a[i-j]==c)s&=~(1u<<j);
 }
 return s;
}
int tally(int c,int s){return __builtin_popcount(tmasks[c]&((1u<<s)-1));}
bool pack(){
 if(++steps>160)return true; // no pruning on timeout
 for(int s=1;s<=min(T,n);s++)for(int c=0;c<q;c++){
  if(charge[c][s]<=low[c]+tally(c,s))continue;
  if(slack){
   low[c]++;slack--;bool yes=pack();slack++;low[c]--;
   if(yes)return true;
  }
  for(unsigned h=available(c,s)&~tmasks[c];h;h&=h-1){
   auto u=h&-h;tmasks[c]|=u;bool yes=pack();tmasks[c]^=u;
   if(yes)return true;
   // Every additional witness of this color is considered independently.
  }
  return false;
 }
 for(int i=0;i<min(n,T)*2;i++){
  Row &R=rows[i];
  int c=R.c,r=R.r;
  int miss=R.base-low[c]-(R.side?tally(c,r):0);
  int due[K]={},cost[K]={};
  for(int t=1;t<=min(T,n)-r;t++)if(R.v[t]){
   int x=a[t],y=a[t+r],b=R.side?x:y;
   int count=__builtin_popcount(tmasks[x]&(tmasks[y]>>r)&((1u<<t)-1));
   int v=R.v[t]-R.p[b]-count;
   if(v>cost[b]){miss+=v-cost[b];cost[b]=v;due[b]=t;}
  }
  if(miss<=0)continue;
  if(slack){
   low[c]++;slack--;bool yes=pack();slack++;low[c]--;
   if(yes)return true;
  }
  if(R.side)for(unsigned h=available(c,r)&~tmasks[c];h;h&=h-1){
   auto u=h&-h;tmasks[c]|=u;bool yes=pack();tmasks[c]^=u;
   if(yes)return true;
  }
  for(int b=0;b<q;b++)if(due[b]){
   int t=due[b],x=a[t],y=a[t+r];
   unsigned f=tmasks[x],g=tmasks[y];
   for(unsigned h=available(x,t)&(available(y,r+t)>>r)&~(f&(g>>r));h;h&=h-1){
    auto u=h&-h;
    tmasks[x]=f|u;tmasks[y]=g|(u<<r);
    bool yes=pack();tmasks[x]=f;tmasks[y]=g;
    if(yes)return true;
   }
  }
  return false;
 }
 return true;
}
