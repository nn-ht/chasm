/* Copyright (C) 2026 Nunziante Immediata. GNU GPL version 3 only. */
/* Jump over a data bank, then let D revisit its cells. Unlike the
   monotone overlap search, every path carries the words left by its
   own rotations, mixes and instruction translations. C never retreats.
   Unread data glyphs are chosen only when first used. */
enum { BANK_TEXT=9000, REND=154, RHASH=1<<20, UNKNOWN_WORD=65535 };
typedef struct {
    uint64_t hash;
    int a,d,k,path,unused;
    uint16_t word[REND];
} Reuse;
typedef struct {
    uint64_t hash;
    int score;
    uint16_t from,a,d,k,value;
    unsigned char op,raw;
} BankMove;
typedef struct {int prev;uint16_t refs;unsigned char pos,raw,op;} BankRecord;
typedef struct {
    int mode,cap,count,*weight,focused,top,bottom;
    unsigned char *want;
    Reuse *beam;
    BankMove *moves;
} Recycle;
static uint64_t cellKey(int d,int v){
    uint64_t x=(d*61067+v+19)*UINT64_C(0x9e3779b97f4a7c15);
    return x^((x>>21)*UINT64_C(0xe7037ed1a0b428db));
}
/* An Unshackled operand represents ten trits with the upper trit
   repeated indefinitely. A rotate is width-independent only if the
   trit shifted in agrees with this extension. Dis halts on output F. */
static int bankHit(int m,int a,int want){
    return m==2?a==want:(m||a!=F)&&(a&255)==want;
}
static int bankMix(int m,int a,int v){
    return m?mixByte(a,v):subD[a%243][v%243]+243*subD[a/243][v/243];
}
static int bankRotate(int m,int v){return m!=2||v%3==v/19683;}
static int bankNear(int m,int a,int v,int want){
    return (bankRotate(m,v)&&bankHit(m,ro(v),want))||bankHit(m,bankMix(m,a,v),want);
}
/* Estimate the distance to the next output, including a possible
   redirect. An unassigned cell still has eight legal spellings. */
static int bankReach(const Reuse *b,int a,int d,int x,int want,int cap,int m,int focus){
    if(bankHit(m,a,want))return focus?3640:3370;
    int v=d==b->d?x:b->word[d];
    if(v==UNKNOWN_WORD)return (focus?2600:2050)*2/3;
    int r=ro(v),p=bankMix(m,a,v);
    if((bankRotate(m,v)&&bankHit(m,r,want))||bankHit(m,p,want))return focus?2600:2050;
    if(d+1>=cap)return 0;
    int q=d+1==b->d?x:b->word[d+1];
    if(q==UNKNOWN_WORD)return (focus?1650:1000)*2/3;
    if(bankNear(m,a,q,want)||(emptyInput&&bankHit(m,bankMix(m,F,q),want))||
       (bankRotate(m,v)&&bankHit(m,bankMix(m,r,q),want))||bankHit(m,bankMix(m,p,q),want))return focus?1650:1000;
    if(v+1<cap){
        int y=v+1==b->d?x:b->word[v+1];
        if(y==UNKNOWN_WORD)return (focus?1650:1000)*2/3;
        if(bankNear(m,a,y,want))return focus?1650:1000;
    }
    return 0;
}
static void reuseMove(Recycle *r,int j,int cmd,int raw,int d,int a,int value,int k){
    if(d>=r->cap)return;
    const Reuse *b=r->beam+j;
    int old=b->word[b->d],used=raw&&old==UNKNOWN_WORD;
    if(used&&cmd=='j')value=raw;
    int factor=r->focused?580:r->mode==2?540:r->mode?440:950;
    int score=r->weight[k]+factor*(b->unused-used);
    score+=bankReach(b,a,d,value<0?old:value,r->want[k],r->cap,r->mode,r->focused);
    uint64_t hash=b->hash;
    if(value>=0){
        hash^=cellKey(b->d,value)^cellKey(b->d,old);
        score+=(r->mode==2?50:r->mode?30:90)*((value+1<r->cap)-(old+1<r->cap));
    }
    if(d+5>=r->cap)score-=200*(d+6-r->cap);
    score+=tieBreak()%(r->focused?1675:r->mode==2?1600:2480);
    if(score>r->top)r->top=score;
    if(score<r->bottom)r->bottom=score;
    r->moves[r->count++]=(BankMove){hash,score,j,a,d,k,value<0?UNKNOWN_WORD:value,cmd,used?raw:0};
}
/* Stable counting sort. The trailing code is a shared chain. Drop
   dead paths after each round, keeping just the live ancestors. */
static void recycleBank(Choice *best,int m,int focus){
    if((priceFile&&m)||n<=1||n>BANK_TEXT||!best->len||src[n-1].op!=HALT)return;
    const int base=streamOp(m,0,'i'),original=m==1&&golf;
    if(original&&!focus&&(!emptyInput||n<=50||n>1025||best->len<4*(n-1)))return;
    if(best->len<=base+n+1)return;
    int weight[BANK_TEXT]={0};
    unsigned char want[BANK_TEXT]={0};
    Recycle r={.mode=m,.focused=focus,.weight=weight,.want=want};
    int repeats=0,distinct=0,seen[256]={0};
    for(int i=0;i<n-1;i++){
        int x=src[i].a;
        if(src[i].op!=OUT||(unsigned)x>255)return;
        r.want[i]=x;
        int same=i&&src[i-1].a==x;
        repeats+=same;distinct+=!seen[x]++;
        r.weight[i+1]=r.weight[i]+(same?1000:focus?4500:5000);
    }
    /* Writes and changes of A give a lower bound before the beam
       allocates its history. Retain the original Malbolge golf search. */
    int least=n+1+(n-2-repeats)+(r.want[0]!=0);
    if(best->len<=base+least||(!original&&best->steps<least))return;
    if(original&&!focus){
        if(distinct>24)return;
        int wide=n>130&&distinct<=16&&8*repeats>=n-1;
        recycleBank(best,m,1500);
        if(n<=201)recycleBank(best,m,3600);
        if(!wide||inputs)return;
        recycleBank(best,m,5000);
    }
    /* Dis can dispatch a whole phrase with one selector. Limit the
       competing cell search to two changes per addressable word on
       average. Runs of identical output do not consume this budget. */
    if(!m&&n-2-repeats>2*REND)return;
    int width=focus?focus:original?44000:m==1?512:n>4096?1280:n>1025?2048:3800;
    if(m)initLow();else words();
    Reuse *pool=allocate(2*width,sizeof *pool),*next=pool+width;
    r.beam=pool;pool->d=1;pool->unused=base-1;
    for(int i=0;i<base;i++)pool->word[i]=UNKNOWN_WORD;
    pool->word[base]=m?Y[code(base,'o')-33]:'_';
    r.moves=allocate(26*width,sizeof *r.moves);
    uint64_t *seenWord=allocate(RHASH,sizeof *seenWord);
    uint16_t *local=allocate(RHASH,sizeof *local);
    int *order=allocate(26*width,sizeof *order),*bin=allocate(65536,sizeof *bin);
    int used=1,available=0,limit=width*4,size=1;
    int *unused=allocate(limit,sizeof *unused);
    BankRecord *path=allocate(limit,sizeof *path);
    unsigned saved=tie;tie=focus?1:original?34:m==2?15:22;
    for(int c=base+1;c+1<best->len&&c<MEM&&size;c++){
        if(!original&&c-base+1>best->steps)break;
        r.count=0;r.cap=c<REND?c:REND;
        /* Generate in beam order so each move receives its tie break
           and updates the score range in a single pass. */
        r.top=0;r.bottom=INT32_MAX;
        for(int j=0;j<size;j++){
            const Reuse *b=r.beam+j;
            int k=b->k,d=b->d,a=b->a;
            int ready=bankHit(m,a,r.want[k]);
            if(ready)reuseMove(&r,j,'<',0,d+1,a,-1,k+1);
            else{
                reuseMove(&r,j,'o',0,d+1,a,-1,k);
                if(emptyInput)reuseMove(&r,j,'/',0,d+1,F,-1,k);
            }
            int operand=b->word[d];
            for(int i=0;i<(operand==UNKNOWN_WORD?8:1);i++){
                int v=operand==UNKNOWN_WORD?streamOp(m,d,"op*/<vji"[i]):operand;
                if(v+1<r.cap)reuseMove(&r,j,'j',v,v+1,a,-1,k);
                if(ready)continue;
                int p=bankMix(m,a,v),y=ro(v);
                reuseMove(&r,j,'p',v,d+1,p,p,k);
                if(bankRotate(m,v))reuseMove(&r,j,'*',v,d+1,y,y,k);
            }
        }
        if(!r.count)break;
        int range=r.top-r.bottom;
        int bins=range>=65535?65536:range+1;
        memset(bin,0,bins*sizeof *bin);
        for(int i=0;i<r.count;i++){
            int d=r.top-r.moves[i].score;
            bin[r.moves[i].score=d<65535?d:65535]++;
        }
        int start=0;
        for(int j=0;j<bins;j++){int count=bin[j];bin[j]=start;start+=count;}
        for(int i=0;i<r.count;i++)order[bin[r.moves[i].score]++]=i;
        int keep=0;
        /* Issue unrelated table reads together. The bucket index
           determines the low 20 hash bits when the others are known.
           Pack the generation into their place without losing identity. */
        if(!(c&4095))memset(local,0,RHASH*sizeof *local);
        enum { BATCH=32 };
        uint64_t keys[BATCH];
        unsigned slots[BATCH];
        int quota=focus?2:m==2?12:m?3:8;
        for(int i=0;i<r.count&&keep<width;i++){
            if(!(i%BATCH)){
#ifdef __GNUC__
                /* Warm the next parents before the quota check. */
                for(int j=i+BATCH;j<i+2*BATCH&&j<r.count;j++){
                    BankMove *e=r.moves+order[j];
                    const Reuse *b=r.beam+e->from;
                    __builtin_prefetch(b);
                    __builtin_prefetch(b->word+e->d);
                    if(j+BATCH<r.count)__builtin_prefetch(r.moves+order[j+BATCH]);
                }
#endif
                    for(int j=0;j<BATCH&&i+j<r.count;j++){
                    BankMove e=r.moves[order[i+j]];
                    const Reuse *b=r.beam+e.from;
                    int d=e.d;
                    uint64_t h=e.hash+d*UINT64_C(0xe7037ed1a0b428db)+
                        e.a*UINT64_C(0xa0761d6478bd642f)+e.k*UINT64_C(0x918d2171293b8c17);
                    keys[j]=h;
                    h=(uint64_t)(e.k*65537+e.a)*127+d%8;
                    if(d+2<r.cap&&d>b->d){
                        for(int q=d;q<d+3;q++)h=h*UINT64_C(0xe7037ed1a0b428db)+b->word[q];
                    }else for(int q=d;q<r.cap&&q<d+3;q++)
                        h=h*UINT64_C(0xe7037ed1a0b428db)+(q==b->d&&e.value!=UNKNOWN_WORD?e.value:b->word[q]);
                    slots[j]=(h^(h>>26))&(RHASH-1);
#ifdef __GNUC__
                    __builtin_prefetch(seenWord+((keys[j]^(keys[j]>>32))&(RHASH-1)),1);
                    __builtin_prefetch(local+slots[j],1);
#endif
                }
            }
            uint64_t h=keys[i%BATCH],tag=(h&~(uint64_t)(RHASH-1))|c;
            uint64_t *at=seenWord+((h^(h>>32))&(RHASH-1));
            if(*at==tag)continue;
            *at=tag;
            unsigned epoch=(c&4095)*16u;
            uint16_t *freq=local+slots[i%BATCH];
            if(*freq<epoch)*freq=epoch;
            if(*freq>=epoch+quota)continue;
            ++*freq;
            BankMove e=r.moves[order[i]];
            const Reuse *b=r.beam+e.from;
            int id;
            if(available)id=unused[--available];
            else{
                if(used==limit){
                    if(limit>=1<<24)goto done;
                    limit*=2;
                    BankRecord *p=realloc(path,limit*sizeof *path);
                    if(!p)goto done;
                    path=p;
                    int *u=realloc(unused,limit*sizeof *unused);
                    if(!u)goto done;
                    unused=u;
                }
                id=used++;
            }
            path[id]=(BankRecord){b->path,1,b->d,e.raw,e.op};
            if(b->path)path[b->path].refs++;
            Reuse *v=next+keep++;*v=*b;
            v->k=e.k;v->d=e.d;v->a=e.a;v->hash=e.hash;v->path=id;
            v->unused-=!!e.raw;
            if(e.value!=UNKNOWN_WORD)v->word[b->d]=e.value;
            if(v->k==n-1){
                if(c+2>=best->len||(!original&&c-base+2>best->steps))goto done;
                c++;b=v;
                unsigned char bytes[MEM];
                bytes[0]=base;bytes[c]=streamOp(m,c,'v');
                for(int i=1;i<=base;i++)bytes[i]=streamOp(m,i,'o');
                for(int i=c-1,id=b->path;id;i--){
                    BankRecord u=path[id];id=u.prev;
                    bytes[i]=streamOp(m,i,u.op);
                    if(u.raw)bytes[u.pos]=u.raw;
                }
                offer(best,bytes,c+1,c-base+1);
                goto done;
            }
            if(c<REND){
                v->word[c]=m?Y[code(c,e.op)-33]:streamOp(m,c,e.op);
                v->hash^=cellKey(c,v->word[c]);
            }
        }
        for(int j=0;j<size;j++){
            int id=r.beam[j].path;
            while(id&&!--path[id].refs){
                int prev=path[id].prev;
                unused[available++]=id;id=prev;
            }
        }
        Reuse *swap=next;next=r.beam;r.beam=swap;size=keep;
    }
done:
    tie=saved;
    free(pool);free(seenWord);free(local);free(order);free(bin);free(unused);free(path);free(r.moves);
}

static void reuseBank(Choice *best,int m){
    recycleBank(best,m,0);
}

/* A normal-mode bank may be thousands of words from the code. Rotate
   cell 40, revisit it through cell 42 and use it to start D on a fresh
   page. With no overlap, histories reaching the same A at the same
   depth need only retain the furthest output position. */
static void distantBank(Choice *best,int first){
    int data=ro(first)+2,c=code(data-1,'i');
    if(c<43)c=code(data-1,'o');
    int start=c+1;
    if(start<44||data+n>best->len)return;
    int limit=n>1025?1<<23:1<<21;
    Route *pool=allocate(limit,sizeof *pool);
    int *index=allocate(MEM,sizeof *index);
    int lo=1,hi=2;
    pool[1].a=ro(92);
    for(int q=0;lo<hi&&q+start<data&&data+q<=best->len&&q+8<=best->steps;q++){
        int next=hi,top=0;
        for(int i=lo;i<hi;i++)if(pool[i].k>top)top=pool[i].k;
        for(int i=lo;i<hi;i++){
            int a=pool[i].a,k=pool[i].k;
            if(k==n-1){
                unsigned char b[MEM];
                int len=data+q;
                for(int j=0;j<len;j++)b[j]=code(j,'o');
                for(int j=0;j<7;j++)b[j]=code(j,"oj**jji"[j]);
                b[40]=first;b[41]=92;b[42]=39;b[data-1]=c;
                b[start+q]=code(start+q,'v');
                for(int j=q,u=i;j;u=pool[u].prev){
                    j--;
                    b[start+j]=code(start+j,pool[u].ins);
                    if(pool[u].data)b[data+j]=pool[u].data;
                }
                offer(best,b,len,q+8);
                goto done;
            }
            if(k+1<top)continue;
            int emit=(a&255)==src[k].a;
            for(int j=emit?16:0;j<=16+(emptyInput&&!emit);j++){
                int v=j<16?spell[(data+q)%94][j%8]:0;
                int x=j==17?F:j==16?a:j<8?mixByte(a,v):ro(v);
                int id=index[x];
                if(!id){
                    if(next==limit)goto done;
                    index[x]=id=next++;
                }else if(pool[id].k>=k+emit)continue;
                int cmd=j==17?'/':j==16?(emit?'<':'o'):j<8?'p':'*';
                pool[id]=(Route){x,k+emit,0,i,cmd,v};
            }
        }
        lo=hi;hi=next;
        for(int i=lo;i<hi;i++)index[pool[i].a]=0;
    }
done:
    free(index);free(pool);
}
