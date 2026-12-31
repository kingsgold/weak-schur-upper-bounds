// For any one row, negative cuts having distinct partner colours use
// disjoint anchors. One charge for the row's slack, even across partners.
bool deadlines(const int *lower,int total,int len){
    int due[K][H+1]={}, spent[H+1]={};
    for(auto &g:groups){
        int a=g.owner,r=g.lag;
        bool out=!g.boundary;
        int cost=g.loss+(out?g.tail.cap:0)-lower[a]-(a<2?0:D-total);
        int slack=(out?g.tail.cap:0)-cost;
        int boost[H+1]={},last=0;
        if(out)due[a][r]=max(due[a][r],cost);
        for(int i=g.lo;i<g.hi;i++){
            auto &p=cells[pairs_[i]];
            int extra=0;
            for(int id:p.cuts){
                auto &alt=alts[id];
                auto &q=alt.tail;
                if(!q.t)continue;
                int v=alt.loss+q.cap-p.loss;
                if(v<=extra)continue;
                int b=out?q.a:q.b, limit=q.t+(out?0:r);
                due[b][limit]=max(due[b][limit],v-slack);
                boost[q.t]+=v-extra;
                extra=v;
                last=q.t;
            }
        }
        if(last){
            int need=cost;
            for(int t=1;t+r<=len;t++)if(boost[t]){
                need+=boost[t];
                int horizon=t+(out?r:0);
                due[a][horizon]=max(due[a][horizon],need);
            }
        }
    }
    for(int a=0;a<K;a++){
        int cnt=0;
        for(int t=1;t<=len;t++){
            cnt=max(cnt,due[a][t]);
            spent[t]+=cnt;
            if(spent[t]>t)return false;
            if(cnt && t<=14 && t<=endlen && cnt==due[a][t] &&
                 (t==1||due[a][t]>due[a][t-1])){
                Pack q{a,-1,0,t};
                if(q.refresh()<cnt)return false;
                request(q,q.cap-cnt);
            }
            due[a][t]=cnt;
        }
    }
    return true;
}
