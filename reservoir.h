/* Copyright (C) 2026 Nunziante Immediata. GNU GPL version 3 only. */
/* Jump over a data bank, then let D revisit its cells. Unlike the
   monotone overlap search, every path carries the words left by its
   own rotations, mixes and instruction translations. C never retreats.
   Unread data glyphs are chosen only when first used. */
enum { BANK_TEXT=9000, REND=154, RHASH=1<<20, UNKNOWN_WORD=65535 };
typedef struct {
    int path;
    uint16_t a,d,k,unused;
    uint16_t word[REND];
} Reuse;
typedef struct {
    uint64_t key;
    unsigned packed;
    uint16_t from,a;
} BankMove;
typedef struct {int prev;unsigned char pos,raw,op;} BankRecord;
typedef struct {
    int mode,cap,count,last,*weight,focused;
    unsigned char *want;
    int factor,bonus,hit,unknown,common;
    const unsigned char *jumps;
    uint64_t *history;
    Reuse *beam;
    BankMove *moves;
    int *score,cut,peak;
} Recycle;
/* A tie step is linear over XOR. Advance a chunk by 256 moves
   at once, then handle the remainder with the ordinary generator. */
static void skipTies(int count){
    static unsigned skip[4][256];
    if(!skip[0][1]){
        unsigned old=tie;
        for(int i=0;i<4;i++)for(unsigned j=1;j<256;j++){
            tie=j<<(8*i);
            for(int k=0;k<256;k++)tieBreak();
            skip[i][j]=tie;
        }
        tie=old;
    }
    for(;count>=256;count-=256)
        tie=skip[0][tie&255]^skip[1][tie>>8&255]^skip[2][tie>>16&255]^skip[3][tie>>24];
    while(count--)tieBreak();
}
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
static inline int bankNear(int m,int a,int v,int want){
    return (bankRotate(m,v)&&bankHit(m,ro(v),want))||bankHit(m,bankMix(m,a,v),want);
}
/* All forward moves see the same two following words. Test the
   operations that discard A once, even for an unassigned operand
   with eight possible spellings. */
static inline int fixedReach(const Reuse *b,int d,int x,int want,int cap,int m){
    int v=d==b->d?x:b->word[d];
    if(v==UNKNOWN_WORD)return 0;
    int r=ro(v),ok=bankRotate(m,v);
    if(ok&&bankHit(m,r,want))return 2;
    if(d+1>=cap)return 0;
    int q=d+1==b->d?x:b->word[d+1];
    if(q==UNKNOWN_WORD)return 0;
    return (bankRotate(m,q)&&bankHit(m,ro(q),want))||
           (emptyInput&&bankHit(m,bankMix(m,F,q),want))||
           (ok&&bankHit(m,bankMix(m,r,q),want));
}
static inline int bankReach(const Reuse *b,int a,int d,int x,int want,int cap,int m,int focus,int need,int common){
    if(bankHit(m,a,want))return focus?3640:3370;
    int v=d==b->d?x:b->word[d];
    if(v==UNKNOWN_WORD)return (focus?2600:2050)*2/3;
    int p=bankMix(m,a,v);
    if(common==2||bankHit(m,p,want))return focus?2600:2050;
    if(need>(focus?1650:1000)||d+1>=cap)return 0;
    int q=d+1==b->d?x:b->word[d+1];
    if(q==UNKNOWN_WORD)return (focus?1650:1000)*2/3;
    if(common||bankHit(m,bankMix(m,a,q),want)||bankHit(m,bankMix(m,p,q),want))return focus?1650:1000;
    if(v+1<cap){
        int y=v+1==b->d?x:b->word[v+1];
        if(y==UNKNOWN_WORD)return (focus?1650:1000)*2/3;
        if(bankNear(m,a,y,want))return focus?1650:1000;
    }
    return 0;
}
static uint64_t bankKey(int d,int a,int k){
    return d*UINT64_C(0xe7037ed1a0b428db)+a*UINT64_C(0xa0761d6478bd642f)+k*UINT64_C(0x918d2171293b8c17);
}
/* A move fits in 16 bytes. Store the bucket, next fanout, glyph
   index and operation in 20, 5, 3 and 3 bits. Derive the new cursor
   and changed word from the parent only for surviving moves. */
enum { WAIT,READ_EOF,REDIRECT,MIXED,ROTATED,PRINTED,FINAL };
static const char moveOp[]="o/jp*<<";
static inline void reuseMove(Recycle *r,int j,int cmd,int raw,int d,int a,int value,int k,int digit){
    if(d>=r->cap)return;
    const Reuse *b=r->beam+j;
    int old=b->word[b->d],used=raw&&old==UNKNOWN_WORD;
    if(used&&cmd==REDIRECT)value=raw;
    int score=r->weight[k]+r->factor*(b->unused-used);
    int x=value<0?old:value,want=r->want[k];
    if(value>=0)score+=r->bonus*((value+1<r->cap)-(old+1<r->cap));
    if(d+5>=r->cap)score-=200*(d+6-r->cap);
    if(r->cut){
        unsigned u=tieBreak();
        score+=r->focused?u%1675:r->mode==2?u%1600:u%2480;
        if(score+(r->focused?2600:2050)<r->cut&&!bankHit(r->mode,a,want))return;
    }
    if(d!=b->d&&b->word[d]==UNKNOWN_WORD)
        score+=bankHit(r->mode,a,want)?r->hit:r->unknown;
    else{
        int common=cmd==REDIRECT?fixedReach(b,d,x,want,r->cap,r->mode):r->common;
        score+=bankReach(b,a,d,x,want,r->cap,r->mode,r->focused,
                         !r->cut?0:r->cut-score,common);
    }
    if(r->cut){
        if(score<r->cut)return;
        if(score>r->peak)r->peak=score;
    }
    uint64_t hash=r->history[j];
    if(value>=0)hash^=cellKey(b->d,value)^cellKey(b->d,old);
    uint64_t h=(uint64_t)(k*65537+a)*127+d%8;
    if(d+2<r->cap&&d>b->d){
        for(int q=d;q<d+3;q++)h=h*UINT64_C(0xe7037ed1a0b428db)+b->word[q];
    }else for(int q=d;q<r->cap&&q<d+3;q++)
        h=h*UINT64_C(0xe7037ed1a0b428db)+(q==b->d&&value>=0?value:b->word[q]);
    unsigned slot=(h^(h>>26))&(RHASH-1);
    /* Count legal redirects even before the whole alphabet fits.
       Each chunk must consume exactly its assigned tie sequence. */
    int fan=0;
    if(r->mode==1&&!r->focused){
        int cap=r->cap+(r->cap<REND),v=d==b->d?x:b->word[d];
        fan=(v==UNKNOWN_WORD?r->jumps[d]:v+1<cap)+(d+1>=cap?0:(a&255)==want?1:v==UNKNOWN_WORD?18:4);
    }
    r->score[r->count]=score;
    unsigned op=cmd==PRINTED&&k==r->last?FINAL:cmd;
    unsigned packed=slot|((unsigned)fan<<20)|(digit<<25)|(op<<29);
    r->moves[r->count++]=(BankMove){hash+bankKey(d,a,k),packed,j,a};
}
/* When three cells have already been assigned, every forward
   successor reads the same window. Derive their group and next
   fanout from that window and specialize the four operations. */
#ifdef __GNUC__
__attribute__((always_inline))
#endif
static inline void advanceFour(Recycle *r,int j,int k,int a,int d,int old,int m,int focus,int eof){
    const Reuse *b=r->beam+j;
    const uint16_t *w=b->word;
    int v=w[d+1],q=w[d+2],x=ro(v),y=ro(q);
    int want=r->want[k],base=r->weight[k]+r->factor*b->unused;
    int z[5]={a,F,0,bankMix(m,a,old),ro(old)};
    int fan=4+(v+1<REND),jump=old+1<REND;
    int first=bankRotate(m,v),near=first&&bankHit(m,x,want);
    int direct=focus?2600:2050,indirect=focus?1650:1000;
    unsigned spread=focus?1675:m==2?1600:2480;
    int second=(bankRotate(m,q)&&bankHit(m,y,want))|
               (eof&&bankHit(m,bankMix(m,F,q),want))|
               (first&&bankHit(m,bankMix(m,x,q),want));
    const uint64_t mult=UINT64_C(0xe7037ed1a0b428db);
    uint64_t slot=((((uint64_t)k*65537*127+(d+1)%8)*mult+v)*mult+q)*mult+w[d+3];
    uint64_t bk=bankKey(d+1,0,k);
#if defined(__GNUC__) && __GNUC__ >= 8
    #pragma GCC unroll 5
#endif
    for(int op=0;op<5;op++){
        if((op==READ_EOF&&!eof)||(op==ROTATED&&!bankRotate(m,old)))continue;
        if(op==REDIRECT){
            if(jump)reuseMove(r,j,REDIRECT,old,old+1,a,-1,k,0);
            continue;
        }
        int val=z[op],write=op>=MIXED;
        int score=base+tieBreak()%spread;
        if(write)score+=r->bonus*((val+1<REND)-jump);
        int hit=bankHit(m,val,want);
        if(hit)score+=r->hit;
        else{
            if(score+direct<r->cut)continue;
            int p=bankMix(m,val,v);
            if(near|bankHit(m,p,want))score+=direct;
            else{
                if(score+indirect<r->cut)continue;
                if(second|bankHit(m,bankMix(m,val,q),want)|bankHit(m,bankMix(m,p,q),want))score+=indirect;
                else if(v+1<REND){
                    int u=v+1==d&&write?val:w[v+1];
                    if(u==UNKNOWN_WORD)score+=indirect*2/3;
                    else if(bankNear(m,val,u,want))score+=indirect;
                }
            }
        }
        if(score<r->cut)continue;
        if(score>r->peak)r->peak=score;
        uint64_t h=slot+(uint64_t)val*(127*mult*mult*mult);
        uint64_t key=write?r->history[j]^cellKey(d,val)^cellKey(d,old):r->history[j];
        unsigned packed=((h^(h>>26))&(RHASH-1))|((m==1&&!focus?fan-3*hit:0)<<20)|((unsigned)op<<29);
        r->score[r->count]=score;
        r->moves[r->count++]=(BankMove){key+bk+bankKey(0,val,0),packed,j,val};
    }
}
/* Parents precede children. Mark only paths reaching the current
   frontier, then renumber the live records in creation order. */
static int trimBank(BankRecord *path,int used,Reuse *beam,int size){
    int *map=allocate(used,sizeof *map),end=1;
    for(int j=0;j<size;j++)
        for(int p=beam[j].path;p&&!map[p];p=path[p].prev)map[p]=1;
    for(int p=1;p<used;p++)if(map[p]){
        BankRecord b=path[p];b.prev=map[b.prev];
        path[end]=b;map[p]=end++;
    }
    for(int j=0;j<size;j++)beam[j].path=map[beam[j].path];
    free(map);
    return end;
}
static void runBank(Choice *best,int m,int focus,int single);
static int focusedBanks(Choice *best,int wide){
    int widths[4]={1500,3600},count=n<=201?2:1;
    if(wide)widths[count++]=5000;
#ifdef _OPENMP
    if(count>1&&workers()>1){
        Choice result[4];
        unsigned char *data[4];
        /* A shorter incumbent only cuts off later columns. Start
           each search with the same bound and merge in order. */
        int combined=0,threads=workers()<count?workers():count;
#if _OPENMP >= 201511
        if(wide){
            combined=1;widths[count++]=0;
            threads=workers();
        }
#endif
        Ins *program=src;int length=n;
        #pragma omp parallel num_threads(threads)
        #pragma omp single
        for(int i=count-1;i>=0;i--){
            #pragma omp task firstprivate(i)
            {
                Ins *orig=src;int old=n,cap=imageCapacity;
                src=program;n=length;
                unsigned char *save=image;
                image=allocate(imageCapacity=MEM,1);
                result[i]=*best;
                runBank(result+i,1,widths[i],1);
                data[i]=image;image=save;imageCapacity=cap;src=orig;n=old;
            }
        }
        for(int i=0;i<count;i++){
            if(result[i].len<best->len)offer(best,data[i],result[i].len,result[i].steps);
            free(data[i]);
        }
        return combined;
    }
#endif
    for(int i=0;i<count;i++)runBank(best,1,widths[i],1);
    return 0;
}
static void runBank(Choice *best,int m,int focus,int single){
    if((priceFile&&m)||n<=1||n>BANK_TEXT||!best->len||src[n-1].op!=HALT)return;
    const int base=streamOp(m,0,'i'),original=m==1&&golf;
    if(original&&!single&&(!emptyInput||n<=50||n>1025||best->len<4*(n-1)))return;
    if(best->len<=base+n+1)return;
    int weight[BANK_TEXT]={0};
    unsigned char want[BANK_TEXT]={0};
    Recycle r={.mode=m,.last=n-1,.focused=focus,.weight=weight,.want=want};
    r.factor=focus?580:m==2?540:m?440:950;
    r.bonus=m==2?50:m?30:90;
    r.hit=focus?3640:3370;r.unknown=(focus?2600:2050)*2/3;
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
    if(original&&!single){
        if(distinct>24)return;
        int wide=n>130&&distinct<=16&&8*repeats>=n-1&&!inputs;
        if(focusedBanks(best,wide)||!wide)return;
    }
    /* Dis can dispatch a whole phrase with one selector. Limit the
       competing cell search to two changes per addressable word on
       average. Runs of identical output do not consume this budget. */
    if(!m&&n-2-repeats>2*REND)return;
    uint16_t left[BANK_TEXT];
    left[n-1]=0;
    for(int i=n-2;i>=0;i--)
        left[i]=1+left[i+1]+(i<n-2&&want[i]!=want[i+1]);
    int width=focus?focus:original?44000:m==1?512:n>4096?1280:n>1025?2048:3800;
    /* Five cache lines cover the entire word bank and cursors.
       Hashes belong to the current layer only. */
    void *rawPool=allocate(2*width+1,sizeof(Reuse));
    Reuse *pool=(Reuse *)(((uintptr_t)rawPool+63)&~(uintptr_t)63),*next=pool+width;
    r.history=allocate(width,sizeof *r.history);
    r.beam=pool;pool->d=1;pool->unused=base-1;
    for(int i=0;i<base;i++)pool->word[i]=UNKNOWN_WORD;
    pool->word[base]=m?Y[code(base,'o')-33]:'_';
    r.score=allocate(26*width,sizeof *r.score);
    r.moves=allocate(26*width,sizeof *r.moves);
    uint32_t serial=1,*seenWord=allocate(RHASH,sizeof *seenWord);
    uint8_t *local=allocate(RHASH,sizeof *local);
    BankMove *ranked=allocate(26*width,sizeof *ranked);
    int *bin=allocate(65536,sizeof *bin);
    /* A fresh word has the same eight operands in every history.
       All are below 243, so their high half is zero. */
    unsigned char glyphs[REND][8];
    int high[243];
    for(int i=0;i<243;i++)high[i]=243*(m?low[i][0]:subD[i][0]);
    for(int i=0;i<REND;i++)for(int j=0;j<8;j++)glyphs[i][j]=streamOp(m,i,"op*/<vji"[j]);
    unsigned char jumps[REND];
    memset(jumps,8,sizeof jumps);r.jumps=jumps;
    int used=1,limit=width*64,size=1;
#if defined(_OPENMP) && _OPENMP < 201511
    int teams=1;if(original&&!focus)teams=workers()>3?3:workers();
#endif
    BankMove *selected=allocate(width,sizeof *selected);
    BankRecord *path=allocate(limit,sizeof *path);
    unsigned saved=tie;tie=focus?1:original?34:m==2?15:22;
    /* Predict a score floor from the last full beam. In the
       wide search, children count their next moves
       so each chunk can start at the correct tie. If fewer than
       width survive, or the sort would clip, replay this column
       without the floor. Keep the parent words and reset the tags. */
    enum { CHUNK=2000,CHUNKS=32 };
    int budget=width*2;
    int cut=0,wave=0,calls[CHUNKS]={0},parallel=original&&!focus;
    for(int c=base+1;c+1<best->len&&c<MEM&&size;c++){
        if(!original&&c-base+1>best->steps)break;
        r.cap=c<REND?c:REND;
        if(parallel&&c<=127)for(int d=1;d<c;d++){
            int count=0;
            for(int j=0;j<8;j++)count+=glyphs[d][j]<c;
            jumps[d]=count;
        }
        /* Unassigned words have eight spellings. Split large
           frontiers into chunks so a worker can take another
           range when its parents need only one spelling. */
        int offset[CHUNKS],length[CHUNKS],parts=parallel?(size+CHUNK-1)/CHUNK:1;
        int peak[CHUNKS];
        unsigned seed[CHUNKS+1];
        seed[0]=tie;
        if(cut&&parallel){
            for(int i=0;i<parts;i++){skipTies(calls[i]);seed[i+1]=tie;}
        }
        memset(calls,0,sizeof calls);
        /* Expand a child while its words are still hot. The first
           frontier is already initialized. Partition the output
           buffers by parent and keep tie breaks in global order. */
        Reuse *prev=r.beam;
        if(c>base+1){r.beam=next;next=prev;}
        int replay=0;
again:
        r.cut=cut;tie=seed[0];
#if _OPENMP >= 201511
        /* Workers from completed trials can help with the wide beam.
           No new team is needed for each column. */
        #pragma omp taskloop if(parallel&&parts>1) grainsize(1) shared(offset,length,peak,seed,glyphs,high)
#elif defined(_OPENMP)
        #pragma omp parallel for if(teams>1&&parts>1) num_threads(teams) schedule(dynamic,1)
#endif
        for(int t=0;t<parts;t++){
            int begin=t*CHUNK,end=begin+CHUNK;
            if(!parallel||end>size)end=size;
            unsigned savedTie=tie;
            if(cut)tie=seed[t];
            Recycle part=r;
            part.count=0;part.moves+=26*begin;part.score+=26*begin;
            for(int j=begin;j<end;j++){
                Reuse *b=part.beam+j;
                if(c>base+1&&!replay){
#ifdef __GNUC__
                    if(j+12<end){
                        const Reuse *q=prev+selected[j+12].from;
                        for(int z=0;z<320;z+=64)__builtin_prefetch((const char *)q+z);
                    }
#endif
                    BankMove e=selected[j];
                    const Reuse *p=prev+e.from;
                    int op=e.packed>>29,raw=0,old=p->word[p->d];
                    if(old==UNKNOWN_WORD&&op>=REDIRECT&&op<=ROTATED)raw=glyphs[p->d][(e.packed>>25)&7];
                    path[used+j]=(BankRecord){p->path,p->d,raw,moveOp[op]};
                    for(int i=0;i<128;i+=32)memcpy(b->word+i,p->word+i,32*sizeof *p->word);
                    memcpy(b->word+128,p->word+128,(REND-128)*sizeof *p->word);
                    b->k=p->k+(op==PRINTED);
                    b->d=op==REDIRECT?(raw?raw:old)+1:p->d+1;
                    b->a=e.a;b->path=used+j;b->unused=p->unused-!!raw;
                    part.history[j]=e.key-bankKey(b->d,b->a,b->k);
                    if(op==MIXED||op==ROTATED)b->word[p->d]=e.a;
                    else if(raw)b->word[p->d]=raw;
                    if(c<=REND){
                        b->word[c-1]=m?Y[code(c-1,moveOp[op])-33]:streamOp(m,c-1,moveOp[op]);
                        part.history[j]^=cellKey(c-1,b->word[c-1]);
                    }
                }
                int k=b->k,d=b->d,a=b->a;
                int ready=bankHit(m,a,part.want[k]);
                if(cut&&c>=REND&&d+6<REND&&!ready&&b->word[d]!=UNKNOWN_WORD&&
                   b->word[d+1]!=UNKNOWN_WORD&&b->word[d+2]!=UNKNOWN_WORD){
                    if(parallel&&emptyInput)advanceFour(&part,j,k,a,d,b->word[d],1,0,1);
                    else advanceFour(&part,j,k,a,d,b->word[d],m,focus,emptyInput);
                    continue;
                }
                if(d+1<part.cap)part.common=fixedReach(b,d+1,0,part.want[k+ready],part.cap,m);
                if(ready)reuseMove(&part,j,PRINTED,0,d+1,a,-1,k+1,0);
                else{
                    reuseMove(&part,j,WAIT,0,d+1,a,-1,k,0);
                    if(emptyInput)reuseMove(&part,j,READ_EOF,0,d+1,F,-1,k,0);
                }
                int operand=b->word[d];
                int fresh=operand==UNKNOWN_WORD;
                const unsigned char *mix=m?low[a%243]:subD[a%243];
                for(int i=0;i<(fresh?8:1);i++){
                    int v=fresh?glyphs[d][i]:operand;
                    if(v+1<part.cap)reuseMove(&part,j,REDIRECT,v,v+1,a,-1,k,i);
                    if(ready)continue;
                    int p=fresh?high[a/243]+mix[v]:bankMix(m,a,v),y=ro(v);
                    reuseMove(&part,j,MIXED,v,d+1,p,p,k,i);
                    if(bankRotate(m,v))reuseMove(&part,j,ROTATED,v,d+1,y,y,k,i);
                }
            }
            if(cut&&parallel)assert(tie==seed[t+1]);
            if(cut&&!parallel)seed[1]=tie;
            tie=savedTie;
            peak[t]=part.peak;
            offset[t]=26*begin;length[t]=part.count;
        }
        if(cut)tie=seed[parts];
        int top=0,bottom=INT32_MAX;
        int spread=focus?1675:m==2?1600:2480;
        r.count=0;
        for(int t=0;t<parts;t++){
            r.count+=length[t];
            if(cut){
                if(peak[t]>top)top=peak[t];
                bottom=cut;continue;
            }
            for(int i=offset[t];i<offset[t]+length[t];i++){
                unsigned u=tieBreak();
                int score=r.score[i]+=spread==2480?u%2480:spread==1675?u%1675:u%1600;
                if(score>top)top=score;
                if(score<bottom)bottom=score;
            }
        }
        if(cut&&(!r.count||top-cut>=65535)){cut=0;replay=1;goto again;}
        if(!r.count)break;
        int range=top-bottom,bins=range>=65535?65536:range+1;
        memset(bin,0,bins*sizeof *bin);
        for(int t=0;t<parts;t++)for(int i=offset[t];i<offset[t]+length[t];i++){
            int d=top-r.score[i];
            bin[r.score[i]=d<65535?d:65535]++;
        }
        /* Usually only the first few score buckets can contribute.
           If they fill too few distinct slots, finish the stable
           counting sort without regenerating or rescoring a move. */
        int start=0,take=bins,stop=r.count;
        for(int j=0;j<bins;j++){int count=bin[j];bin[j]=start;start+=count;}
        if(r.count>budget+width){
            int lo=1;
            while(lo<take){
                int j=(lo+take)/2;
                if(bin[j]<budget)lo=j+1;else take=j;
            }
            if(take<bins)stop=bin[take];
        }
        if(take==bins){
            for(int t=0;t<parts;t++)for(int i=offset[t];i<offset[t]+length[t];i++)
                ranked[bin[r.score[i]]++]=r.moves[i];
        }else{
            for(int t=0;t<parts;t++)for(int i=offset[t];i<offset[t]+length[t];i++)
                if(r.score[i]<take)ranked[bin[r.score[i]]++]=r.moves[i];
        }
        int keep=0,winner=width,floor=0;
        /* A bucket stores the latest rank that used it. Compare
           full keys on a hit, even across a counting-sort refill. */
        if(serial>UINT32_MAX-r.count){
            memset(seenWord,0,RHASH*sizeof *seenWord);
            serial=1;
        }
        uint32_t firstRank=serial;
        serial+=r.count;
        wave++;
        if(!(wave&15))memset(local,0,RHASH*sizeof *local);
        enum { BATCH=40 };
        int quota=focus?2:m==2?12:m?3:8;
        unsigned epoch=(wave&15)*16u;
        for(int i=0;i<r.count&&keep<width;i++){
            if(i==stop){
                for(int t=0;t<parts;t++)for(int u=offset[t];u<offset[t]+length[t];u++)
                    if(r.score[u]>=take)ranked[bin[r.score[u]]++]=r.moves[u];
                take=bins;stop=r.count;
            }
#ifdef __GNUC__
            if(i+BATCH<stop){
                const BankMove *b=ranked+i+BATCH;
                __builtin_prefetch(seenWord+((b->key^(b->key>>32))&(RHASH-1)),1);
                __builtin_prefetch(local+(b->packed&(RHASH-1)),1);
            }
#endif
            const BankMove *e=ranked+i;
            uint64_t h=e->key;
            uint32_t *at=seenWord+((h^(h>>32))&(RHASH-1));
            uint32_t last=*at;
            *at=firstRank+i;
            if(last>=firstRank&&ranked[last-firstRank].key==h)continue;
            uint8_t *freq=local+(e->packed&(RHASH-1));
            unsigned f=*freq<epoch?epoch:*freq;
            int accept=f<epoch+quota;
            *freq=f+accept;
            selected[keep]=*e;
            if(accept&&(e->packed>>29)==FINAL){winner=keep++;break;}
            calls[keep/CHUNK]+=accept*((e->packed>>20)&31);
            keep+=accept;
            if(keep==width){
                budget=i+1+width/3;
                int k=take-1;while(k&&bin[k-1]>i)k--;
                int f=top-k-(parallel||focus?0:m==2?110:140);
                if(f>0)floor=f;
            }
        }
        if(cut&&keep<width&&winner>=keep){
            memset(calls,0,sizeof calls);cut=0;replay=1;goto again;
        }
        cut=floor;
        if(c>base+1)used+=size;
        if(winner<keep){
            if(c+2>=best->len||(!original&&c-base+2>best->steps))goto done;
            unsigned char bytes[MEM];
            bytes[0]=base;bytes[c+1]=streamOp(m,c+1,'v');
            for(int i=1;i<=base;i++)bytes[i]=streamOp(m,i,'o');
            BankMove e=selected[winner];
            const Reuse *b=r.beam+e.from;
            bytes[c]=streamOp(m,c,'<');
            for(int i=c-1,id=b->path;id;i--){
                BankRecord u=path[id];id=u.prev;
                bytes[i]=streamOp(m,i,u.op);
                if(u.raw)bytes[u.pos]=u.raw;
            }
            offer(best,bytes,c+2,c-base+2);
            goto done;
        }
        /* Even the furthest survivor must emit every remaining
           byte and change A between distinct consecutive bytes. */
        if(!(c&31)){
            int k=0;
            for(int j=0;j<keep;j++){
                BankMove e=selected[j];
                int p=r.beam[e.from].k+((e.packed>>29)==PRINTED);
                if(p>k)k=p;
            }
            int end=c+left[k]+2;
            if(end>=best->len||(!original&&end-base>best->steps))break;
        }
        if(used+keep>limit){
            used=trimBank(path,used,r.beam,size);
            if(used+keep>limit){
                if(limit>=1<<24)goto done;
                limit*=2;
                BankRecord *p=realloc(path,limit*sizeof *path);
                if(!p)goto done;
                path=p;
            }
        }
        size=keep;
    }
done:
    tie=saved;
    free(rawPool);free(r.history);free(seenWord);free(local);free(ranked);free(bin);free(selected);free(path);free(r.moves);free(r.score);
}

static void reuseBank(Choice *best,int m){
    runBank(best,m,0,0);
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
