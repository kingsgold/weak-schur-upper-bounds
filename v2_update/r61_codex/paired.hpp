// Single positions and pairs share offsets in the same terminal word.
struct Need{int a,b,r,n;unsigned starts;};
vector<Need> wants;
bool possible(){
    int a=-1,b=-1,r=0,size=999;
    unsigned take=0;
    for(auto& d:wants){
        int n=d.n;
        unsigned can=0;
        Mask x=bit(d.a),y=d.b<0?0:bit(d.b);
        for(unsigned m=d.starts;m;m&=m-1){
            int i=__builtin_ctz(m);
            Mask u=dom[BASE+i],v=dom[BASE+i+d.r];
            if(!(u&x)||(y&&!(v&y)))continue;
            if(u==x&&(!y||v==y))n--;
            else can|=1u<<i;
        }
        if(n<=0)continue;
        int count=__builtin_popcount(can);
        if(count<n)return false;
        if(count<size){
            a=d.a;b=d.b;r=d.r;take=can;size=count;
        }
    }
    if(a<0)return true;
    Mask saved[L];copy(dom+BASE,dom+BASE+endlen,saved);
    auto put=[](int i,int c){
        for(int j=0;j<endlen;j++)if(i!=j&&dom[abs(i-j)]==bit(c)){
            // Empty offsets may stay empty, even if they no longer have
            // a legal colour. Only conflict with actual placements.
            if(dom[BASE+j]==bit(c))return false;
        }
        dom[BASE+i]=bit(c);return true;
    };
    for(;take;take&=take-1){
        int i=__builtin_ctz(take);
        bool ok=put(i,a)&&(b<0||put(i+r,b))&&possible();
        copy(saved,saved+endlen,dom+BASE);
        if(ok)return true;
    }
    return false;
}
void request(const Pack& p,int slack){
    if(p.t+p.r<=endlen&&p.t<=14&&p.cap>slack)wants.push_back({p.a,p.b,p.r,p.cap-slack,p.mask});
}
