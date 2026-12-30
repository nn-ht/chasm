/* Copyright (C) 2026 Nunziante Immediata. GNU GPL version 3 only. */
/* Recover the old route or expand it using a different shortcut tree.
   No operation that reads or changes a mask is moved. */
static int walkEnd(int *p,int *from,const int *jump){
    int i=*p,tag=muImage[i];
    if(tag>=MU_HOP){*from=tag-MU_HOP;*p=i+1;return jump[*from];}
    *from=tag-MU_WALK;
    do{i++;}while(i<mc&&muImage[i]<MU_DEST);
    assert(i<mc&&muImage[i]<MU_HOP);
    *p=i+1;return muImage[i]-MU_DEST;
}
static int loadCost[30][30];
static long long bankPrice(int freq[][30],int *jump){
    long long sum=0;
    for(int i=2;i<29;i++)if(jump[i])sum+=loadCost[i][jump[i]];
    return sum+travelMU(jump,freq);
}
/* Optimize the complete observed histogram. Three initial trees avoid
   trapping the most frequent leaves behind expensive prefixes. */
static int recodeMU(int start,int d,int first,int *jump,int more){
    int freq[30][30]={{0}},orig=first-start,limit=mc;
    for(int i=first;i<mc;){
        if(muImage[i]<MU_WALK||muImage[i]==MU_CUT){i++;continue;}
        int at=i,a,b=walkEnd(&i,&a,jump);
        freq[a][b]++;orig+=i-at;
    }
    /* Price the prologue by emitting the actual constant synthesis.
       The extra masks are not yet installed at this point. */
    int count=nm,where=md,initial=d;
    int prices[33];
    if(more){memcpy(prices,price,sizeof price);memset(price,0,sizeof price);}
    nm-=more;
    if(more)muPaths(&standard,MEM+H,0);
    muShort=muReset=0;
    for(int k=3;k<29;k++){
        int i=k==3?4:k==4?2:k;
        if(!jump[i])continue;
        for(int t=i+2;t<=29;t++){
            mc=limit;md=d;muSet(i,t-1);loadCost[i][t]=mc-limit;
        }
        d=i+1;
    }
    int alt[30],tree[30];
    long long best=INT64_MAX;
    for(int run=0;run<3;run++){
        memcpy(alt,jump,sizeof alt);
        if(run)for(int i=2;i<=27;i++)if(alt[i])alt[i]=run==1?29:(i+31)/2;
        long long cost=bankPrice(freq,alt),prev;
        do{
            prev=cost;
            for(int k=2;k<=27;k++){
                int i=run==1?29-k:k;
                if(!alt[i])continue;
                int next=alt[i];
                for(int t=i+2;t<=29;t++){
                    alt[i]=t;
                    long long c=bankPrice(freq,alt);
                    if(c<cost){cost=c;next=t;}
                }
                alt[i]=next;
            }
        }while(cost<prev);
        if(cost<best){best=cost;memcpy(tree,alt,sizeof tree);}
    }
    /* Shorten the setup itself as each shortcut becomes available. */
    int installed[30]={0};
    mc=limit;md=initial;muShort=29;
    for(int k=3;k<29;k++){
        int i=k==3?4:k==4?2:k;
        if(!tree[i])continue;
        routes(29,installed,1);
        muSet(i,tree[i]-1);
        installed[i]=tree[i];
    }
    routes(29,tree,1);
    muAt(30,'j');
    int prefix=mc-limit;
    mc=limit;md=where;muReset=30;nm=count;
    if(more){muPaths(&standard,MEM+H,0);memcpy(price,prices,sizeof price);}
    long long size=limit-start-orig+travelMU(tree,freq)+prefix;
    unsigned char *buf=size<limit-start&&where==1?malloc(size):NULL;
    int out=0,a=0,b=0;
    unsigned char fitted[34][34];
    memcpy(fitted,hop,sizeof fitted);
    routes(29,jump,1);
    if(buf){
        for(int j=0;j<prefix;j++)buf[out++]=X[(muImage[limit+j]+limit+j)%94];
    }
    for(int i=first;i<limit;){
        int x=muImage[i];
        if(x<MU_WALK||x==MU_CUT){
            if(x==MU_CUT)muImage[i]=code(i,'j');
            if(buf)buf[out++]=X[(muImage[i]+i)%94];
            if(x==MU_CUT&&buf){
                if(start+out<=muRoom)a=b=start+out;
                else if(a&&records!=ROM&&start+out-a<39366-30054-32)b=start+out;
            }
            i++;
        }else{
            int at=i,u,t=walkEnd(&i,&u,jump);
            for(int v=u;v<t;){
                int j=hop[v][t];
                muImage[at]=code(at,j?'j':'o');at++;v=j?j:v+1;
            }
            assert(at==i);
            if(buf)for(;u<t;){
                int j=fitted[u][t];
                buf[out++]=j?'j':'o';u=j?j:u+1;
            }
        }
    }
    if(!buf)return 0;
    int saved=0;
    assert(out==size);
    if(!muGap||(a>MEM+5&&start+out-b<=limit-muSplit&&((a==b)==(muMid==muSplit)))){
        for(int i=0;i<out;i++)muImage[start+i]=code(start+i,buf[i]);
        memcpy(jump,tree,sizeof tree);routes(29,jump,1);
        saved=mc-start-out;
        fprintf(stderr,"MU    saved %d decoder instructions before relocation\n",saved);
        mc=start+out;
        if(muGap){muMid=a;muSplit=b;}
    }
    free(buf);return saved;
}
/* Once the native writes are finished, the block pointer is dead.
   Look for a hole that fits the whole exit. Keep every live gate and
   the entry to the native thread, including the jump predecessor.
   The first power load discards the accumulator left by the transfer. */
static void packExit(int low,int high,int begin,int budget){
    int end=mc,len=end-begin,rom=records==ROM;
    if(isHeap||has[IN])return;
    if(rom){
        if(!muGap||muMid!=muSplit||high>begin||low+begin-high>=COMPARE)return;
    }else if(!lowMU)return;
    int first=rom?pos+2:seedStart+3,last=rom?J-5:BASE-5;
    int hole=0,run=0;
    for(int q=first;q<last;q++){
        if(mem[q]||muImage[q]!=code(q,'o')||(sparsePage&&q>=sparsePage-1&&q<=sparsePage+729))
            run=0;
        else if(++run==len+2){hole=q-len;break;}
    }
    if(!hole)return;
    for(int q=begin;q<end;q++){
        int op=X[(muImage[q]+q)%94];
        if(op=='p')return;
        if(op=='*')break;
    }
    int d=md,zero=muLoc[0],one=muLoc[1];
    muLoc[0]=1;muLoc[1]=3;md=1;muReset=30;muShort=29;
    muSet(29,hole-1);muJump(1);muAt(29,'i');md=30;muJump(1);
    int cost=mc-end;
    muLoc[0]=zero;muLoc[1]=one;muReset=muShort=0;md=d;mc=end;
    int at=rom?low+begin-high:begin;
    if(cost>budget||cost>=len||(rom&&at+cost-1>muGap+muRoom-MEM+25))return;
    for(int j=0;j<len;j++)muImage[hole+j+1]=code(hole+j+1,X[(muImage[begin+j]+begin+j)%94]);
    if(rom)for(int j=0;j<begin-high;j++)muImage[low+j]=code(low+j,X[(muImage[high+j]+high+j)%94]);
    for(int j=0;j<cost;j++){
        int dest=j==cost-1?hole:at+j;
        muImage[dest]=code(dest,X[(muImage[end+j]+end+j)%94]);
    }
    mc=rom?MEM:at+cost-1;
}
static void fitExit(void){
    /* The block pointer is dead. Reuse it for the most expensive
       cluster of exit operands, counting only guaranteed visits. */
    int save=mc,win=0,dest=0;
    for(int i=0;i<(records==ROM?4:1);i++){
        int t=records==ROM?ends[i]:94;
        if(t<=30||t>96)continue;
        int visits=0;
        if(records==ROM){
            for(int j=0;j<4;j++)if(ends[j]>=t)visits+=2;
        }else visits=2;
        muSet(29,t-1);muJump(1);
        int gain=visits*2*(t-30)-(mc-save);
        if(gain>win){win=gain;dest=t;}
        mc=save;
    }
    if(dest){muSet(29,dest-1);muJump(1);exitJump=dest;}
}
/* A sparse table ends unmatched inputs through an odd glyph and
   the following zero. With the fixed twenty-trit EOF convention,
   input 3^10 selects the same offset one page higher. Choose an
   inert tail whose generated word follows that same halt route. */
static void sparseTail(void){
    int q=MEM+sparsePage;
    const char *ops="i</*jpov";
    for(int extra=0;extra<564&&mc+extra<=q;extra++){
        int n=q-mc-extra+1;
        if(n>12)n=12+n%6;
        for(int i=0;i<(extra>=2?8:1);i++)for(int j=0;j<(extra?8:1);j++){
            int a=extra>=2?code(mc+extra-2,ops[i]):muImage[mc+extra-2];
            int b=extra?code(mc+extra-1,ops[j]):muImage[mc-1];
            for(int k=0;k<n;k++){int c=muOp(b,a);a=b;b=c;}
            if(b<45||b>93||!(b&1))continue;
            for(int k=2;k<extra;k++)muByte('o');
            if(extra>=2)muByte(ops[i]);
            if(extra)muByte(ops[j]);
            return;
        }
    }
}
