/* Copyright (C) 2026 Nunziante Immediata. GNU GPL version 3 only. */
/* Literal layout search. A pass compares complete legal images including
   redirects, data and padding. No trial touches live linker state. */
static int distinctCost,prices[127],unitPrice[127];
static const char *priceFile;
static int scheduleCost,exactCounts;
static void readPrices(void){
    for(int i=33;i<=126;i++)unitPrice[i]=prices[i]=1;
    if(!priceFile)return;
    FILE *f=fopen(priceFile,"r");
    if(!f){perror(priceFile);exit(1);}
    char word[12];
    if(fscanf(f,"%11s",word)!=1)error("empty cost file");
    if(!strcmp(word,"schedule")){scheduleCost=1;fclose(f);return;}
    exactCounts=!strcmp(word,"counts");
    if(!exactCounts&&strcmp(word,"sum")&&strcmp(word,"unique"))
        error("expected sum, unique, counts or schedule in %s",priceFile);
    distinctCost=!strcmp(word,"unique");
    for(int i=33;i<=126;i++){
        if(fscanf(f,"%11s",word)!=1||strlen(word)>5||strspn(word,"0123456789")!=strlen(word)
            ||(prices[i]=atoi(word))<1-exactCounts||prices[i]>65535){
            if(exactCounts)error("expected 94 counts in 0..65535 in %s",priceFile);
            else error("expected 94 weights in 1..65535 in %s",priceFile);
        }
    }
    if(fscanf(f,"%11s",word)==1||ferror(f)||fclose(f))error("invalid cost file %s",priceFile);
}
/* Positions in a residue class admit the same eight glyphs. Extend
   a closed thread with a suffix meeting the requested byte counts.
   An augmenting path may move a glyph to another class. */
static int placed[94][127],visited[94];
static int placeGlyph(int q,int epoch){
    if(visited[q]==epoch)return 0;
    visited[q]=epoch;
    for(int k=0;k<8;k++){
        int x=legal[q][k];
        if(prices[x]){prices[x]--;placed[q][x]++;return 1;}
    }
    for(int k=0;k<8;k++){
        int x=legal[q][k];
        for(int p=0;p<94;p++)if(placed[p][x]&&placeGlyph(p,epoch)){
            placed[p][x]--;placed[q][x]++;return 1;
        }
    }
    return 0;
}
static void completeCounts(void){
    int end=0;
    for(int x=33;x<=126;x++)end+=prices[x];
    if(end>MEM)error("glyph counts exceed Malbolge memory");
    for(int i=0;i<mbSize;i++)if(--prices[image[i]]<0)error("glyph budget exceeded for %c",image[i]);
    for(int i=mbSize;i<end;i++)
        if(!placeGlyph(i%94,i+1))error("no legal suffix for these glyph counts");
    for(;mbSize<end;mbSize++){
        int *r=placed[mbSize%94],x=33;
        while(x<=126&&!r[x])x++;
        assert(x<=126);r[x]--;image[mbSize]=x;
    }
}
static uint64_t imageCost(const unsigned char *b,int len){
    if(!priceFile)return len;
    uint64_t sum=0;
    unsigned char paid[127]={0};
    for(int i=0;i<len;i++)if(!paid[b[i]]){
        sum+=prices[b[i]];paid[b[i]]=distinctCost;
    }
    return sum;
}
typedef struct {int len,steps;uint64_t score;} Choice;
static void offer(Choice *best,unsigned char *b,int len,int steps){
    uint64_t score=imageCost(b,len);
    if(best->len&&(golf?score>best->score||
       (score==best->score&&(priceFile||steps>=best->steps)):steps>best->steps||(steps==best->steps&&len>=best->len)))return;
    if(len>imageCapacity){
        image=realloc(image,imageCapacity=len);
        if(!image)error("no memory for output");
    }
    memcpy(image,b,len);*best=(Choice){len,steps,score};
}

/* When D leads C, jumps can place data immediately after the code.
   The second redirect operand can double as an instruction. At each
   depth keep paths within one output of the leader, merging equal
   (A, output index) states. The three adjacent indices use separate rows. */
enum {BANK=256,PATHS=90000};
typedef struct {int a,k,score,prev;unsigned char ins,data;} Route;
static unsigned char spell[94][8],cheap[BANK];
static const int *routePrice;
/* The high five trits of a source byte are zero. Cache the eight
   possible low halves together, in spelling order. */
static unsigned char mixes[94][243][8];
static int mixHigh[243];
static void searchBank(Choice *best,Route *pool,int (*slot)[MEM],unsigned char *base,
                       int start,int data,int lock,int slack,int prefix,int eof,int initial){
    /* The final run of equal bytes needs no data after its first
       write. Before it, each change consumes at least one operand. */
    int changes=0,last=0;
    for(int i=0;i<n-1;i++)if(src[i].a!=(i?src[i-1].a:0))last=i+(++changes);
    if(data-start<n-prefix+changes)return;
    if(best->len&&!priceFile&&(golf?data+last-prefix>best->len:start+n+changes>=best->steps))return;
    int lo=1,hi=2;
    pool[1]=(Route){initial,prefix,0,0,0,0};
    for(int c=start;c<data&&hi>lo&&hi<PATHS;c++){
        int next=hi,p=c-start+data,top=0;
        int uniform=!priceFile&&!base[c]&&!base[p],rotated[3]={0};
        unsigned char *ops=spell[c%94],*dataRow=spell[p%94];
        for(int i=lo;i<hi;i++)if(top<pool[i].k)top=pool[i].k;
        for(int i=lo;i<hi;i++){
            int a=pool[i].a,k=pool[i].k;
            if(k==n-1){
                if(base[c]&&code(c,'v')!=base[c])continue;
                unsigned char b[BANK],used[127]={0};
                memcpy(b,base,BANK);b[c]=code(c,'v');
                int len=(lock>c?lock:c)+1;
                for(int u=i,j=c-1;u>1;u=pool[u].prev,j--){
                    b[j]=pool[u].ins;
                    if(pool[u].data){
                        int q=data+j-start;b[q]=pool[u].data;
                        if(q+1>len)len=q+1;
                    }
                }
                for(int r=0;r<len;r++)used[b[r]]=1;
                for(int r=0;r<len;r++)if(!b[r]){
                    b[r]=cheap[r];
                    if(distinctCost&&slack)for(int j=0;j<8;j++){
                        int v=spell[r%94][j];if(used[v]){b[r]=v;break;}
                    }
                    used[b[r]]=1;
                }
                offer(best,b,len,c+1);
                continue;
            }
            if(n-k>data-c||k+slack<top)continue;
            int emit=(mu?a:a%256)==src[k].a;
            /* At equal prices only the first route to each state
               survives. Rotations and EOF ignore the old accumulator. */
            if(uniform){
                int o=k+emit,*row=slot[o%3],score=pool[i].score+2;
                if(!emit){
                    const unsigned char *l=mixes[p%94][a%243];
                    int h=mixHigh[a/243];
                    for(int j=0;j<8;j++){
                        int x=h+l[j];
                        if(!row[x]&&next<PATHS){
                            row[x]=next;pool[next++]=(Route){x,o,score,i,ops[5],dataRow[j]};
                        }
                    }
                    if(!rotated[k%3]++){
                        for(int j=0;j<8;j++){
                            int b=dataRow[j],x=ro(b);
                            if((!mu||b%3==0)&&!row[x]&&next<PATHS){
                                row[x]=next;pool[next++]=(Route){x,o,score,i,ops[3],b};
                            }
                        }
                    }
                }
                if(!row[a]&&next<PATHS){
                    row[a]=next;pool[next++]=(Route){a,o,score,i,ops[emit?1:6],0};
                }
                if(eof&&!emit&&!row[F]&&next<PATHS){
                    row[F]=next;pool[next++]=(Route){F,o,score,i,ops[2],0};
                }
                continue;
            }
            for(int j=emit?16:0;j<=16+(eof&&!emit);j++){
                int ins=spell[c%94][j==17?2:j==16?(emit?1:6):j<8?5:3];
                if(base[c]&&base[c]!=ins)continue;
                int b=j<16?spell[p%94][j%8]:0;
                if(b&&base[p]&&base[p]!=b)continue;
                if(mu&&j>=8&&b%3)continue;
                int x=j==17?F:j==16?a:j<8?mixByte(a,b):ro(b),o=k+emit;
                int score=pool[i].score+routePrice[ins]+routePrice[b?b:cheap[p]];
                int *idx=&slot[o%3][x];
                if(!*idx){
                    if(next==PATHS)continue;
                    *idx=next++;
                }else if(pool[*idx].score<=score)continue;
                pool[*idx]=(Route){x,o,score,i,ins,b};
            }
        }
        lo=hi;hi=next;
        for(int i=lo;i<hi;i++)slot[pool[i].k%3][pool[i].a]=0;
    }
}
static void banks(Choice *best,int slack,int third){
    routePrice=slack?prices:unitPrice;
    Route *pool=allocate(PATHS,sizeof *pool);
    int (*slot)[MEM]=allocate(3,sizeof *slot);
    for(int i=0;i<BANK;i++)for(int j=0;j<8;j++){
        int v=spell[i%94][j];
        if(!j||routePrice[v]<routePrice[cheap[i]])cheap[i]=v;
    }
    for(int k=0;k<=8;k++){
        unsigned char base[BANK]={0};
        int prefix=0;
        if(third)while(prefix<k&&prefix<n-1&&!src[prefix].a)prefix++;
        for(int j=0;j<k;j++)base[j]=code(j,j<prefix?'<':'o');
        base[k]=code(k,'j');
        int d=base[k]+1;
        if(!third)searchBank(best,pool,slot,base,k+1,d,-1,slack,0,0,0);
        /* With empty input a read can load all twos without reserving
           an operand. Try this separately so it cannot evict older paths. */
        if(third&&slack&&emptyInput)searchBank(best,pool,slot,base,k+1,d,-1,1,prefix,1,0);
        /* Before the first redirect C and D coincide. Mixing EOF
           with the instruction itself can produce a graphic constant
           at no cost in the operand bank. */
        if(third&&slack&&emptyInput&&k==prefix+2){
            int x=mixByte(F,code(k-1,'p'));
            if(x>=33&&x<=126){
                base[k-2]=code(k-2,'/');base[k-1]=code(k-1,'p');
                searchBank(best,pool,slot,base,k+1,d,-1,1,prefix,1,x);
                base[k-2]=code(k-2,'o');base[k-1]=code(k-1,'o');
            }
        }
        for(int at=k+1;at<=k+(third?1:7);at++){
            int t=d+at-k-1;
            base[at]=code(at,'j');
            for(int j=0;j<8;j++){
                int v=spell[t%94][j];
                if(v<=t||(golf&&!distinctCost&&best->len&&(unsigned)(v+1)>=best->score))continue;
                base[t]=v;
                if(!third)searchBank(best,pool,slot,base,at+1,v+1,t,slack,0,0,0);
                /* A third jump can point back between the first two
                   operands. A spacer changes the available addresses. */
                else for(int gap=0;gap<=1;gap++){
                    int u=v+1+gap,c=at+1+gap;
                    base[c]=code(c,'j');
                    for(int h=0;h<8;h++){
                        int b=spell[u%94][h];
                        if(b<t||b>=u-1)continue;
                        base[u]=b;
                        searchBank(best,pool,slot,base,c+1,b+1,u,slack,prefix,0,0);
                    }
                    base[u]=0;base[c]=code(c,'o');
                }
                base[at+1]=base[at+2]=base[t]=0;
            }
            base[at]=code(at,'o');
        }
    }
    free(slot);free(pool);
}

/* If C leads D, consume previously encrypted instructions as data.
   Search a bounded distance to each next output, retaining several
   histories since the exact opcodes determine later operands. */
enum {WINDOW=256, DELAY=128, SHIFT_BANK=256, TIGHT=512, REUSE=1024};
typedef struct {int a,c,d,k,len,cost,used;unsigned char raw[WINDOW];unsigned short ram[WINDOW];} Walk;
enum {BEAM=128,FAN=6,JOIN=5,GAP=16};
/* JOIN starts the overlapping stream at a state reached by weave. */
static Walk prefixWalk;
/* Stage just the new operands and instructions. Copy an older
   prefix only for a survivor, regardless of the distance to D. */
typedef struct {int rem;uint64_t allow[5];} Cell;
static int linked;
typedef struct {Cell *set;int a,pos,cut,k,read,before,cursor;uint64_t flex;unsigned char *b,data[24],tail[25];} History;
typedef struct {int id,key;} Rank;
static unsigned tie;
static int allowEOF,padRuns,streamCap,origin;
/* A nonzero packing width enables path search. Read cursors follow
   each candidate. Never change a read or a preceding branch's data. */
static int encrypted,refine,discard,frontier,prospect,packing,launchA,locked;
static int *feed,aligning,readStop;
static int ceiling;
#ifdef _OPENMP
#pragma omp threadprivate(prefixWalk,ceiling,tie,allowEOF,padRuns,streamCap,origin,linked,encrypted,refine,discard,frontier,prospect,packing,launchA,locked,feed,aligning,readStop)
#endif
static unsigned tieBreak(void){
    tie^=tie<<13;tie^=tie>>17;tie^=tie<<5;return tie;
}
/* Stably rank on the score alone. Entries start in generation order,
   which provides the secondary key even when many scores coincide. */
static Rank *rankMoves(Rank *p,Rank *temp,int n){
    if(n<36){
        for(int i=1;i<n;i++){
            int j=i;Rank x=p[i];
            while(j&&p[j-1].key>x.key){p[j]=p[j-1];j--;}
            p[j]=x;
        }
        return p;
    }
    int low=p[0].key,high=low;
    for(int i=1;i<n;i++){
        if(p[i].key<low)low=p[i].key;
        if(p[i].key>high)high=p[i].key;
    }
    unsigned range=(unsigned)high-low;
    for(int shift=0;range;shift+=8,range>>=8){
        int bin[256]={0},sum=0;
        for(int i=0;i<n;i++)bin[(((unsigned)p[i].key-low)>>shift)&255]++;
        for(int i=0;i<256;i++){int x=bin[i];bin[i]=sum;sum+=x;}
        for(int i=0;i<n;i++)temp[bin[(((unsigned)p[i].key-low)>>shift)&255]++]=p[i];
        Rank *swap=p;p=temp;temp=swap;
    }
    return p;
}
/* A no-op keeps a reachable accumulator alive at every later
   position. Keep a single list for all distances, storing only
   the instructions that changed the accumulator. */
typedef struct {int a,read;uint64_t ops,data;} Trail;
/* Allow a speculative write past a full set of 16-bit keys.
   Only the first occurrence advances the tail. */
static Trail trails[65537];
#ifdef _OPENMP
#pragma omp threadprivate(trails)
#endif
/* Each instruction also supplies an operand when D catches up.
   For an output segment, propagate the set of allowable trit values
   backwards, intersecting the preimages of the retained operations.
   Any combination of the recorded choices preserves the final A. */
static unsigned planes[MEM];
#ifdef _OPENMP
#pragma omp threadprivate(planes)
#endif
static uint64_t alternatives(const History *r,int lag){
    int len=r->pos-r->cut;
    uint64_t bits=len<16?r->flex<<(4*len):0;
    if(len<2||lag>16)return bits;
    if(!planes[0])for(int i=0;i<MEM;i++)for(int j=0,x=i;j<10;j++,x/=3)
        planes[i]|=1u<<(j+x%3*10);
    int val[24],last[24],a=r->before,p=r->cursor;
    for(int i=0;i<len-1;i++){
        int q=r->cut+i,d=q-lag,op=X[(q+r->tail[i])%94];
        int v=val[i]=Y[(i<r->k?r->data[i]:d<r->cut?r->b[d-origin]:r->tail[i-lag])-33];
        last[i]=a;
        if(op=='p')a=mixByte(a,v);
        if(op=='*')a=ro(v);
        if(op=='/')a=feed?feed[p]:F,p+=feed&&a!=F;
    }
    assert(a==r->a);
    unsigned live=planes[a];
    for(int i=len-2;i>=0&&len-i<=16;i--){
        int q=r->cut+i,v=val[i];
        if(feed&&X[(q+r->tail[i])%94]=='/'){live=(1u<<30)-1;continue;}
        unsigned b=planes[v],z=b&1023,y=(b>>10)&1023,x=b>>20;
        unsigned f=live&1023,g=(live>>10)&1023,h=live>>20;
        unsigned pre=(g&(z|y))|(h&x)|(((f&(z|y))|(h&x))<<10)|(((f&z)|(h&y)|(g&x))<<20);
        unsigned prev=planes[last[i]],rotated=planes[ro(v)];
        unsigned mask=((live&prev)==prev)+2*((pre&prev)==prev);
        if((!mu||v%3==0)&&(rotated&live)==rotated)mask|=4;
        if(allowEOF&&!feed&&(planes[F]&live)==planes[F])mask|=8;
        assert(mask);
        live=(mask&1?live:(1u<<30)-1)&(mask&2?pre:(1u<<30)-1);
        bits|=(uint64_t)mask<<(4*(len-1-i));
    }
    return bits;
}

/* Each bit denotes one way of producing a past output. A later
   operand need only leave one common solution for its segment. */
enum { MATCH_ALL=(1u<<30)-1 };
static const char variantOp[]="op*/<";
static const unsigned char variant[128]={['p']=1,['*']=2,['/']=3,['<']=4};
typedef struct {
    int word[24],ops[24],read[24],stop,steps,made,eof;
    unsigned incoming,goal;
    unsigned char mask[24];
    Cell *cells;
} Segment;

static void permit(Segment *s,int i,unsigned live,int put){
    if(s->made==64||--s->steps<0)return;
    if(i<s->stop){
        if(!put||(s->incoming&live)!=s->incoming)return;
        uint64_t bit=1ULL<<s->made++;
        for(int j=0;j<s->cells[0].rem;j++){
            int set=s->mask[s->stop+j];
            for(int h=0;h<5;h++)if(set&(1<<h))s->cells[j].allow[h]|=bit;
        }
        return;
    }
    int old=s->ops[i];
    if(live==MATCH_ALL&&put){
        for(int j=i;j>=s->stop;j--)
            s->mask[j]=feed&&!s->eof&&s->ops[j]==3?8:3+4*(!mu||s->word[j]%3==0)+8*(s->eof);
        permit(s,s->stop-1,live,put);
        return;
    }
    if(feed&&!s->eof&&old==3){
        if((planes[s->read[i]]&live)==planes[s->read[i]]){
            s->mask[i]=8;permit(s,i-1,MATCH_ALL,put);
        }
        return;
    }
    int v=s->word[i];
    unsigned b=planes[v],z=b&1023,y=(b>>10)&1023,x=b>>20;
    unsigned f=live&1023,g=(live>>10)&1023,h=live>>20;
    unsigned pre=(g&(z|y))|(h&x)|(((f&(z|y))|(h&x))<<10)|(((f&z)|(h&y)|(g&x))<<20);
    int mix=((pre|(pre>>10)|(pre>>20))&1023)==1023;
    int rotate=(!mu||v%3==0)&&(planes[ro(v)]&live)==planes[ro(v)];
    int eof=s->eof&&(planes[F]&live)==planes[F];
    int emit=!put&&(s->goal&live)==s->goal;
    unsigned choices=1+(mix<<1)+(rotate<<2)+(eof<<3)+(emit<<4);
    while(choices){
        unsigned bit=choices&(1u<<old);
        if(!bit)bit=choices&-choices;
        choices-=bit;s->mask[i]=bit;
        unsigned next=bit==1?live:bit==2?pre:bit==16?s->goal:MATCH_ALL;
        permit(s,i-1,next,put||bit==16);
        if(s->made==64||s->steps<=0)return;
    }
}
static void domains(History *r,Cell *dst,int lag,int base,unsigned char *b){
    int len=r->pos-r->cut;
    memset(dst,0,lag*sizeof *dst);
    if(r->cut-lag<base||!r->set)return;
    /* Commit one consistent spelling for cells D has passed.
       The other cells retain all choices compatible with it. */
    for(int u=0;u<lag;){
        int next=u+r->set[u].rem;
        if(next==u){u++;continue;}
        uint64_t mask=0;for(int z=0;z<5;z++)mask|=r->set[u].allow[z];
        for(int i=u;i<next&&i<r->k;i++){
            int d=r->cut-lag+i,op=X[(r->cut+i+r->tail[i])%94];
            if(op=='p'||op=='*')
                mask&=r->set[i].allow[variant[(int)X[(d+r->data[i])%94]]];
        }
        assert(mask);
        for(int i=u;i<next;i++){
            int d=r->cut-lag+i;
            Cell *src=r->set+i;
            int k=0;
            uint64_t hit=mask&-mask;
            while(k<5&&!(src->allow[k]&hit))k++;
            assert(k<5);
            int op=i<r->k?X[(r->cut+i+r->tail[i])%94]:0;
            if(op!='p'&&op!='*')b[d-origin]=code(d,variantOp[k]);
            if(i<len)mask&=src->allow[variant[(int)X[(d+b[d-origin])%94]]];
            if(i<r->k)r->data[i]=b[d-origin];
            if(i>=len){
                Cell *z=dst+i-len;
                z->rem=src->rem;
                for(int l=0;l<5;l++)z->allow[l]=src->allow[l]&mask;
            }
        }
        u=next;
    }
    if(!planes[0])for(int i=0;i<MEM;i++)for(int j=0,x=i;j<10;j++,x/=3)
        planes[i]|=1u<<(j+x%3*10);
    int a=r->before,p=r->cursor;
    Segment s={0};
    /* At EOF every further read yields the same value and leaves
       the input cursor in place. Earlier reads must stay ordered. */
    s.eof=feed?aligning==8&&feed[r->cursor]==F:allowEOF;
    s.stop=len>lag?len-lag:0;s.steps=350;s.made=0;s.goal=planes[r->a];
    s.cells=dst+(lag-len+s.stop);
    for(int i=0;i<len;i++){
        int q=r->cut+i,d=q-lag,op=X[(q+r->tail[i])%94];
        int v=s.word[i]=Y[b[d-origin]-33];
        s.ops[i]=variant[op];
        if(i==s.stop)s.incoming=planes[a];
        if(i>=s.stop)s.cells[i-s.stop].rem=len-i;
        if(op=='p')a=mixByte(a,v);
        if(op=='*')a=ro(v);
        if(op=='/')s.read[i]=a=feed?feed[p]:F,p+=feed&&a!=F;
    }
    assert(a==r->a);
    permit(&s,len-1,s.goal,0);
    assert(s.made);
}
static const int trailOp[]={6,5,3,2,1};
static uint64_t viable[65537];
static signed char stop[65537];
#ifdef _OPENMP
#pragma omp threadprivate(viable,stop)
#endif
typedef struct {
    History *s,*out;
    int lag,found,limit;
    unsigned char choices[21][8];
} Frontier;
/* Only successful paths need to decode the packed instructions. */
static int finishTrail(Frontier *f,int k,int x,int p,uint64_t ops,uint64_t data){
    History *s=f->s,*t=f->out+f->found++;
    int c=s->pos+k;
    t->set=s->set;t->flex=s->flex;t->before=s->a;t->cursor=s->read;
    t->b=s->b;t->cut=s->pos;t->a=x;t->pos=c+2;t->k=k+1;t->read=p;
    for(int u=0;u<=k;u++){
        t->tail[u]=spell[(s->pos+u)%94][trailOp[ops&3]];ops>>=2;
        t->data[u]=u<f->lag?f->choices[u][data&7]:t->tail[u-f->lag];data>>=3;
    }
    t->tail[k+1]=spell[(c+1)%94][1];
    if(f->found==packing)return 1;
    if(c+3<streamCap){
        History *u=f->out+f->found++;*u=*t;u->pos++;
        u->tail[k+1]=spell[(c+1)%94][6];u->tail[k+2]=spell[(c+2)%94][1];
        if(f->found==packing)return 1;
    }
    if(f->limit>k+5)f->limit=k+5;
    return k<0;
}
static inline int addTrail(Frontier *f,int k,int x,int p,int mask,int want,
                           uint64_t ops,uint64_t data,int until,uint64_t live,int *next){
    if((x&mask)==want)return finishTrail(f,k,x,p,ops,data);
    if(k+1>=f->limit)return 0;
    int key=feed?(x+2531*p)&65535:x;
    if(f->s->set)stop[*next]=until,viable[*next]=live;
    trails[*next]=(Trail){x,p,ops,data};
    *next+=visitA[key]!=turn;
    visitA[key]=turn;
    return 0;
}
/* Each fixed operand is tried against an entire frontier. */
static unsigned char operandMix[243][243];
static int advanceText(History *s,int base,int lag,int want,History *out,int cutoff){
    Frontier f;
    f.s=s;f.out=out;f.lag=lag;f.found=0;f.limit=21;
    int hi=1,mask=mu?-1:255,a=s->a,cursor=s->read;
    if(f.limit>cutoff-s->pos-1)f.limit=cutoff-s->pos-1;
    if(f.limit>streamCap-s->pos-2)f.limit=streamCap-s->pos-2;
    if(f.limit<0)return 0;
    if((a&mask)==want){finishTrail(&f,-1,a,cursor,0,0);return f.found;}
    stop[0]=-1;viable[0]=~0ULL;
    trails[0]=(Trail){a,cursor,0,0};turn++;
    visitA[feed?(a+2531*cursor)&65535:a]=turn;
    for(int k=0;k<f.limit;k++){
        int next=hi,c=s->pos+k,d=c-lag,count=1,v[8];
        Cell *cell=k<lag&&s->set&&s->set[k].rem?s->set+k:NULL;
        uint64_t options[5];
        int until=cell?k+cell->rem:0;
        if(cell){
            count=0;
            for(int j=0;j<5;j++)if(cell->allow[j]){
                int b=f.choices[k][count]=spell[d%94][trailOp[j]];
                options[count]=cell->allow[j];v[count++]=Y[b-33];
            }
        }else if(k<lag){
            int mask=lag<=16?(s->flex>>(4*(lag-1-k)))&15:0;
            int dead=0;
            if(!mask&&d>base+discard&&d>=locked){
                int z=X[(s->b[d-origin]+d)%94];
                if(z!='<'&&!(z=='/'&&feed))for(int j=d+1;j<s->pos;j++){
                    int op=X[(s->b[j-origin]+j)%94];
                    if(op=='<')break;
                    if(op=='*'||op=='/'){dead=1;break;}
                }
            }
            count=d<locked?1:d<base?8:dead?3+allowEOF:1;
            if(mask){
                count=0;
                for(int j=0;j<4;j++)if(mask>>j&1){
                    int b=f.choices[k][count]=spell[d%94][trailOp[j]];
                    v[count++]=Y[b-33];
                }
            }else for(int j=0;j<count;j++){
                int b=count==1?s->b[d-origin]:spell[d%94][count==8?j:trailOp[j]];
                f.choices[k][j]=b;
                v[j]=d<locked?(encrypted&&d>=encrypted?Y[b-33]:b):d<base-1?b:Y[b-33];
            }
        }
        uint64_t bit=1ULL<<(2*k);
        for(int i=0;i<hi;i++){
            Trail r=trails[i];
            if(k>=lag)v[0]=Y[spell[d%94][trailOp[r.ops>>(2*(k-lag))&3]]-33];
            uint64_t live=cell&&stop[i]==until?viable[i]:~0ULL;
            unsigned a=r.a;
            int high=mixHigh[a/243];
            const unsigned char *l=low[a%243];
            for(int j=0;j<count;j++){
                uint64_t open=cell?live&options[j]:live;
                if(open&&addTrail(&f,k,high+l[v[j]],r.read,mask,want,r.ops|bit,
                   r.data|((uint64_t)j<<(3*k)),until,open,&next))return f.found;
            }
            if(!i||k>=lag||(aligning>=4&&feed&&r.read!=s->read)){
                for(int j=0;j<count;j++){
                    if(mu&&v[j]%3)continue;
                    uint64_t open=cell?live&options[j]:live;
                    if(open&&addTrail(&f,k,ro(v[j]),r.read,mask,want,r.ops|(2*bit),
                       r.data|((uint64_t)j<<(3*k)),until,open,&next))return f.found;
                }
            }
            /* A read either hits or reaches the same new state for
               every old accumulator. Only the newest cursor is live. */
            if(feed?r.read>=cursor:!i&&allowEOF){
                int ch=feed?feed[r.read]:F;
                if(feed&&readStop&&r.read+1>=readStop)ch=-1;
                if(ch>=0&&addTrail(&f,k,ch,r.read+(feed&&ch!=F),mask,want,
                   r.ops|(3*bit),r.data,until,live,&next))return f.found;
                if(ch<0||(ch&mask)!=want)cursor=r.read+1;
            }
        }
        hi=next;
    }
    return f.found;
}
/* Several instructions can spell the same output byte while
   leaving different operands. Keep all hits in a packed beam. */
static inline void stepText(int *next,int i,int byte,int op,int x,int read,int key,int keep){
    if(visitA[key]==turn&&!keep)return;
    if(*next>=MEM*12){*next=MEM*12+1;return;}
    visitA[key]=turn;
    bfs[(*next)++]=(Step){x,i,byte,op,read};
}
static int extendText(History *s,int base,int lag,int want,History *out,int cutoff,int *draws){
    int joined=padRuns>=JOIN,fan=packing?packing:joined?10:FAN;
    int lo=0,hi=1,found=0;
    bfs[0]=(Step){s->a,-1,0,0,s->read};
    for(int k=0;k<=24&&k<=lag+prospect&&s->pos+k+1<streamCap;k++){
        int next=hi,c=s->pos+k,d=c-lag;
        if(c>=cutoff||(joined&&found&&k>out->k+4)||(packing&&found&&k>out->k+6))break;
        if(!k&&(packing||joined)&&(mu?s->a:s->a%256)==want){
            History *t=out;
            t->read=t->cursor=s->read;t->a=t->before=s->a;
            t->set=s->set;t->flex=s->flex;t->b=s->b;
            t->pos=c+1;t->cut=c;t->k=0;t->tail[0]=spell[c%94][1];
            if(fan>1&&c+2<streamCap){
                t[1]=*t;t[1].pos++;t[1].tail[0]=spell[c%94][6];
                t[1].tail[1]=spell[(c+1)%94][1];return 2;
            }
            return 1;
        }
        /* D never turns back. Behind C we can respell any calculation
           whose result is overwritten before the next output. */
        int dead=0,first=1;
        if(!(s->flex&&frontier)&&padRuns>=3&&d>=base+!!packing+discard&&d<s->pos&&X[(s->b[d-origin]+d)%94]!='<'&&
           (!feed||X[(s->b[d-origin]+d)%94]!='/'))
            for(int j=d+1;j<s->pos;j++){
                int op=X[(s->b[j-origin]+j)%94];
                if(op=='*'||op=='/'){dead=1;break;}
                if(op=='<'||padRuns==3)break;
            }
        int fixed=d<locked||(joined&&d<base&&prefixWalk.raw[d]);
        int choices=k==lag+prospect||k==24||c+1>=cutoff?0:fixed?1:d<base?8:dead?3+allowEOF:1;
        int v[8],b[8],op[4];
        for(int j=0;k<lag&&j<choices;j++){
            b[j]=d<locked?s->b[d-origin]:fixed?prefixWalk.raw[d]:d<base?spell[d%94][j]:dead?code(d,"op*/"[j]):s->b[d-origin];
            v[j]=d<locked?(encrypted&&d>=encrypted?Y[b[j]-33]:b[j]):fixed?prefixWalk.ram[d]:d<base-1?b[j]:Y[b[j]-33];
        }
        op[0]=spell[c%94][5];op[1]=spell[c%94][3];op[2]=spell[c%94][6];op[3]=spell[c%94][2];
        /* Most layers have one fixed operand. Compute its rotation
           once. Without a cursor, repeats merge unless we keep hits. */
        int plain=choices==1&&k<lag&&v[0]<243;
        int all=packing||joined,mask=mu?-1:255;
        int rot=plain&&(!mu||v[0]%3==0)?ro(v[0]):-1;
        int repeat=all&&rot>=0&&(rot&mask)==want;
        /* At the last frontier only hits can be observed. Packed
           searches retain every hit, including duplicate states. */
        int final=packing&&hi<MEM*2&&(k+1==lag+prospect||k==23||
                 c+2>=cutoff||c+3>=streamCap||(found&&k+1>=out->k+6));
        int previous=-1,root=-1,lastOp=0;
        if(packing&&found&&k>=out->k+6)choices=0;
        turn++;
        /* Until a hit, a fixed operand with no input cursor
           needs only the accumulator to identify a successor. */
        if(choices&&plain&&all&&!feed&&d>=base&&hi<MEM*2){
            int i=lo;
            const unsigned char *mix=operandMix[v[0]];
            while(i<hi&&(bfs[i].a&mask)!=want){
                unsigned a=bfs[i].a;
                int x=mix[a%243]+mixHigh[a/243];
                bfs[next]=(Step){x,i,b[0],op[0],s->read};
                next+=(visitA[x]!=turn)|((x&mask)==want);visitA[x]=turn;
                if(rot>=0&&(first||repeat))
                    stepText(&next,i,b[0],op[1],rot,s->read,rot,repeat);
                bfs[next]=(Step){a,i,b[0],op[2],s->read};
                next+=visitA[a]!=turn;visitA[a]=turn;
                if(first&&allowEOF)stepText(&next,i,b[0],op[3],F,s->read,F,(F&mask)==want);
                i++;first=0;
            }
            if(!packing){
                *draws+=i-lo;
                for(int z=lo;z<i;z++)tieBreak();
            }
            if(i>lo){previous=s->read;final=0;}
            lo=i;
        }
        for(int i=lo;i<hi;i++){
            unsigned a=bfs[i].a;
            if((int)(a&mask)==want){
                History *t=out+found++;
                t->read=bfs[i].read;
                t->set=s->set;t->flex=s->flex;t->before=s->a;t->cursor=s->read;
                t->b=s->b;t->cut=s->pos;t->a=a;t->pos=c+1;t->k=k;
                t->tail[k]=spell[c%94][1];
                for(int u=i,j=k-1;u;u=bfs[u].prev,j--){
                    t->tail[j]=bfs[u].op;t->data[j]=bfs[u].byte;
                }
                /* A spacer can replace an encrypted operand that
                   would otherwise be fixed by a long run of writes. */
                int pads=packing||joined?1:k?0:padRuns>=3?1:padRuns;
                for(int z=1;z<=pads&&found<fan&&k+z<=24&&c+z+1<streamCap;z++){
                    History *u=out+found++;
                    *u=*t;u->pos+=z;
                    for(int j=0;j<z;j++)u->tail[k+j]=spell[(c+j)%94][6];
                    u->tail[k+z]=spell[(c+z)%94][1];
                }
                if(found==fan||!k)return found;
                if(packing&&k>=out->k+6)choices=0;
                continue;
            }
            if(!choices)continue;
            /* Rotation and input are independent of the previous A.
               Explore them just once per frontier. */
            int start=0;
            if(!packing){(*draws)++;start=tieBreak()%8;}
            int read=bfs[i].read,ch=feed?feed[read]:F;
            if(feed&&readStop&&read+1>=readStop)ch=-1;
            int byInput=prospect&&feed&&ch>=0&&ch!=F;
            int bias=byInput?2531*read:0;
            if((found&&joined&&k>=out->k+4)||c+2>=streamCap)continue;
            if(final&&plain){
                int x=operandMix[v[0]][a%243]+mixHigh[a/243];
                if((x&mask)==want)bfs[next++]=(Step){x,i,b[0],op[0],read};
                if(repeat)bfs[next++]=(Step){rot,i,b[0],op[1],read};
                if((feed?ch>=0:first&&allowEOF)&&(ch&mask)==want)
                    bfs[next++]=(Step){ch,i,b[0],op[3],read+(ch!=F)};
                first=0;continue;
            }
            if(plain&&next<=MEM*12-4){
                int x=operandMix[v[0]][a%243]+mixHigh[a/243];
                int key=(bias+x)&65535;
                bfs[next]=(Step){x,i,b[0],op[0],read};
                next+=(visitA[key]!=turn)|(all&&((x&mask)==want));
                visitA[key]=turn;
                if(rot>=0&&(read!=previous||repeat))
                    stepText(&next,i,b[0],op[1],rot,read,(bias+rot)&65535,all&&(rot&mask)==want);
                key=(bias+a)&65535;
                bfs[next]=(Step){a,i,b[0],op[2],read};
                next+=visitA[key]!=turn;
                visitA[key]=turn;
                if(feed?ch>=0&&(read!=previous||(all&&(ch&mask)==want)):first&&allowEOF)
                    stepText(&next,i,b[0],op[3],ch,read+(ch!=F),(bias+ch+byInput*2531)&65535,
                             all&&(ch&mask)==want);
                previous=read;first=0;continue;
            }
            if(k>=lag){
                if(lag==1||root!=bfs[i].prev){
                    root=bfs[i].prev;
                    int w=i;
                    for(int e=1;e<lag;e++)w=bfs[w].prev;
                    lastOp=bfs[w].op;
                }
                b[0]=lastOp;v[0]=Y[lastOp-33];
            }
            for(int j=0;j<choices;j++){
                int t=!fixed&&d<base?(j+start)%8:j;
                int y=v[t],byte=b[t];
                int x=y<243?low[a%243][y]+mixHigh[a/243]:mixByte(a,y);
                stepText(&next,i,byte,op[0],x,read,(bias+x)&65535,all&&(mu?x:x%256)==want);
                if(j&&(feed||!first))continue;
                x=ro(y);
                if(!mu||y%3==y/19683)
                    stepText(&next,i,byte,op[1],x,read,(bias+x)&65535,all&&(mu?x:x%256)==want);
                stepText(&next,i,byte,op[2],a,read,(bias+a)&65535,0);
                if(feed?ch>=0:first&&allowEOF)
                    stepText(&next,i,byte,op[3],ch,read+(ch!=F),(bias+ch+byInput*2531)&65535,
                             all&&(mu?ch:ch%256)==want);
            }
            if(next>MEM*12)return found;
            first=0;
        }
        lo=hi;hi=next;
        if(hi>MEM*11)break;
    }
    return found;
}
/* Before D arrives, each instruction killed by a reset can still
   supply several operands. Reward that freedom in a second beam. */
/* All children of one parent share the bytes before its last
   write. Score that prefix only once, for all possible tail lengths. */
typedef struct {unsigned char *b;int prefix[26];} Freedom;
static int flexibility(Freedom *f,History *r,int lag,int base){
    int len=r->pos-r->cut;
    if(f->b!=r->b){
        int slots=0,dead=0;
        f->b=r->b;
        for(int i=lag;i>0;i--){
            if(i<=25)f->prefix[i]=slots;
            int q=r->cut-lag+i-1;
            if(q<base)continue;
            int x=X[(r->b[q-origin]+q)%94];
            if(x=='<')dead=0;
            else{slots+=dead;dead|=x=='*'||x=='/';}
        }
    }
    int slots=len<lag?f->prefix[len]:0;
    int start=len>lag?len-lag:0;
    for(int i=r->k-1;i>start;i--){
        int x=X[(r->cut+i+r->tail[i])%94];
        if(x=='*'||x=='/'){
            if(len<lag&&discard&&r->cut==base+discard)slots++;
            return slots+i-start;
        }
    }
    return slots;
}
/* Align known input with the writes. A copied byte saves a calculation.
   Skipped bytes cost one read each. Rows are computed backwards and only
   the directions are needed for tracing the cheapest path. */
static int *copyRun(void){
    if(!feed)return NULL;
    int m=0;
    while(m<MEM&&feed[m]>=0&&feed[m]!=F)m++;
    if(!m)return NULL;
    if(aligning==2){
        /* Align by distance from the end. Reserve the unmodified
           suffix until the input cursor catches up with the edits. */
        int *plan=allocate(n,sizeof *plan);
        for(int i=n-1;i-->0;){
            int p=i+m+1-n;
            plan[i]=p>=0&&src[i].a==feed[p]?p+1:-abs(plan[i+1]);
        }
        return plan;
    }
    if((size_t)n*m>64000000)return NULL;
    unsigned char *path=calloc(n,m);
    if(!path)return NULL;
    int *v=allocate(m+1,sizeof *v),*plan=allocate(n,sizeof *plan);
    for(int i=n-1;i-->0;){
        int w=i&&src[i].a==src[i-1].a?-1:4;
        for(int p=m,b=0;p-->0;){
            int a=v[p],h=v[p+1]-1,t=0;
            if(h>a)a=h,t=1;
            if(src[i].a==feed[p]&&b+w>=a)a=b+w,t=2;
            path[(size_t)i*m+p]=t;
            b=v[p];v[p]=a;
        }
    }
    int saved=v[0];
    for(int i=0,p=0;i<n-1;i++){
        while(p<m&&path[(size_t)i*m+p]==1)p++;
        plan[i]=p<m&&path[(size_t)i*m+p]==2?++p:0;
    }
    free(path);free(v);
    if(!saved){free(plan);return NULL;}
    for(int i=n-1;i-->0;)if(!plan[i])plan[i]=-abs(plan[i+1]);
    return plan;
}
/* An input byte need not be consumed on the earliest matching
   write. Price the remaining common subsequence at each read cursor,
   discounting skips which often fit in otherwise idle cells. */
static uint16_t *credits(int *stride){
    if(!feed)return NULL;
    int m=0;
    while(m<MEM&&feed[m]>=0&&feed[m]!=F)m++;
    if(!m||(size_t)n*(m+1)>25000000)return NULL;
    *stride=m+1;
    uint16_t *a=allocate(n*(m+1),sizeof *a);
    for(int i=n-1;i-->0;){
        int w=i&&src[i].a==src[i-1].a?0:aligning==3?13:aligning==6?5:aligning>=7?16:9;
        uint16_t *p=a+i*(m+1),*q=p+m+1;
        for(int j=m;j-->0;){
            /* A calculation that discards A can absorb a read.
               Allow one such skip per change and charge the rest. */
            int h=p[j+1]-(aligning>=7?4:2);
            if(aligning>=7&&w&&h<q[j+1])h=q[j+1];
            if(h<q[j])h=q[j];
            if(src[i].a==feed[j]&&w+q[j+1]>h)h=w+q[j+1];
            p[j]=h>UINT16_MAX?UINT16_MAX:h;
        }
    }
    return a;
}
/* Forward beams often differ only at the far end of the gap.
   D can inspect at most 24 bytes before a write. One further fact
   matters: whether the next reset precedes the next write. */
typedef struct {int row,id,start,count,span,limit,draws;} Prefix;
static int resetFirst(const History *h,int gap){
    for(int q=h->pos-gap;q<h->pos;q++){
        int op=X[(q+h->b[q-origin])%94];
        if(op=='<')break;
        if(op=='*'||op=='/')return 1;
    }
    return 0;
}
static int samePrefix(History *a,History *b,int lag,int span){
    if(a->pos!=b->pos||a->a!=b->a||a->read!=b->read)return 0;
    int offset=a->pos-lag-origin;
    if(memcmp(a->b+offset,b->b+offset,span))return 0;
    /* A refined path may allow alternative glyphs. The choices in
       the inspected span must agree, including linked segments. */
    if(a->set&&memcmp(a->set,b->set,span*sizeof *a->set))return 0;
    if(span&&lag<=16&&((a->flex^b->flex)>>(4*(lag-span))))return 0;
    if(span==lag||!span||X[(a->b[offset+span-1]+a->pos-lag+span-1)%94]=='<')return 1;
    return resetFirst(a,lag-span)==resetFirst(b,lag-span);
}
/* A glyph has zero upper half. Track possible upper halves of A
   under mixes, rotations and EOF, including any prefix operands. */
static void streamHigh(unsigned char *high,int base,int lag,int joined){
    high[0]=high[81]=high[162]=high[242]=1;
    if(joined){
        high[prefixWalk.a/243]=1;
        for(int i=base-lag;i<base;i++){
            int v=prefixWalk.raw[i]?prefixWalk.ram[i]:0;
            high[ro(v)/243]=1;
            for(int j=0;j<243;j++)if(high[j])high[low[j][v/243]]=1;
        }
    }
    /* After one mix against zero, further mixes alternate. */
    for(int j=0;j<243;j++)if(high[j]){
        int k=low[j][0];
        high[k]=high[low[k][0]]=1;
    }
}
/* Relax the last three cells before a write. After the last reset
   of A only mixes and spacers matter. Allow any emitted operation
   to supply each encrypted operand, independently of its history. */
static int mixPath(int a,int pos,int end,int y,int mask){
    if((a&mask)==y)return 1;
    for(int i=pos;i<=end;i++)for(int j=0;j<5;j++){
        int v=Y[spell[i%94][trailOp[j]]-33];
        if(mixPath(mixByte(a,v),i+1,end,y,mask))return 1;
    }
    return 0;
}
static int changeCost(int d,int x,int y,int base,const unsigned char *high){
    if((unsigned)x>255||(unsigned)y>255)return 1;
    int mask=mu?-1:255;
    for(int k=1;k<=3;k++){
        int p=d+1-k;
        if(p<base||mixPath(F,p+1,d,y,mask))return k;
        for(int j=0;j<5;j++){
            int v=Y[spell[p%94][trailOp[j]]-33];
            if((!mu||v%3==0)&&mixPath(ro(v),p+1,d,y,mask))return k;
            for(int z=x;z<MEM;z+=mu?MEM:256)
                if(high[z/243]&&mixPath(mixByte(z,v),p+1,d,y,mask))return k;
        }
    }
    return 4;
}
static void overlap(Choice *best,int base,int lag,unsigned seed,int skip,int width){
    /* Keep only the active suffix per history. Every prefix
       behind the data cursor is immutable. */
    int stride=streamCap=packing||n>1025||base>4096?MEM:8192;
    origin=0;
    int joined=padRuns>=JOIN,fan=packing?packing:joined?10:FAN;
    int start=joined?prefixWalk.k:0,need=n-1-start;
    for(int i=start+1;i<n-1;i++)need+=src[i].a!=src[i-1].a;
    if((!mu||n<=9000)&&base+need+1>stride)return;
    /* Work backwards from the last legal write. A late write
       leaves fewer cells in which to produce the next byte. */
    int last[9000];
    int bounded=golf&&best->len&&!priceFile&&!feed&&!locked&&!aligning&&skip>=0&&n>1025&&n<=9000;
    if(bounded){
        unsigned char high[243]={0};
        streamHigh(high,base,lag,joined);
        int end=best->len-2;
        for(int i=n-2;i>=start;i--){
            if(end<base)return;
            last[i]=end--;
            if(i>start&&src[i-1].a!=src[i].a)
                end-=changeCost(end-lag,src[i-1].a,src[i].a,base,high);
        }
    }
    History *beam=allocate(width*(1+fan),sizeof *beam),*out=beam+width;
    unsigned char *storage=allocate(2*width,stride);
    assert(lag>0&&lag<=base);
    beam->b=storage;
    Cell *sets=linked&&lag<=16?allocate(2*width*lag,sizeof *sets):NULL;
    beam->set=sets;
    Rank *rank=allocate(2*width*fan,sizeof *rank);
    enum { WAYS=4, HASH_SIZE=512 };
    Prefix *cache=((packing&&padRuns==4)||joined)&&lag>=7?allocate(HASH_SIZE*WAYS,sizeof *cache):NULL;
    /* Once D has passed a block, every future beam leaves that block
       in storage untouched. Keep its slot number instead of copying
       the entire prefix into every descendant. */
    enum { BLOCK=64 };
    int rows=2*width,done=0;
    int *parent=allocate(rows*(stride/BLOCK+1),sizeof *parent),*slot=parent;
    tie=seed;
    int size=1;
    beam->pos=base;
    for(int i=0;i<base;i++)beam->b[i]=code(i,'i');
    for(int i=0;i<skip;i++)beam->b[i]=code(i,'o');
    if(joined){
        beam->a=prefixWalk.a;
        for(int i=0;i<base;i++)if(prefixWalk.raw[i])beam->b[i]=prefixWalk.raw[i];
    }else if(skip<0){
        /* An indirect i encrypts base-2, then j consumes base-1. */
        beam->a=packing?launchA:base-lag-1;
        memcpy(beam->b,image,-skip);
        if(encrypted!=123)beam->b[base-1]=code(base-1,'j');
        for(int p=base;p<base+discard;p++)beam->b[p]=code(p,'/');
        beam->pos+=discard;
    }else if(base-lag>skip+1){
        beam->b[skip]=code(skip,'j');beam->b[base-lag-1]=base-1;
    }
    /* Every remaining byte needs a write, each change of value at
       least one more instruction. Stop when no path can improve. */
    int cols=0;
    uint16_t *credit=aligning>=3?credits(&cols):NULL;
    int *plan=aligning&&aligning<3?copyRun():NULL,aligned=aligning!=2||!plan;
    /* A whole run of copies can stay in the current beam buffer. */
    int bank=start%2;
    /* D never goes backwards. Every 512 writes commit a shared
       prefix, keeping alternative paths with the same bytes. */
    int cap=mu&&n>9000&&n<50000000?32*n+256:0;
    unsigned char *frozen=cap?allocate(cap,1):NULL;
    for(int i=start;i<n-1;i++){
        int count=0;
        if(frozen&&i&&i%512==0){
            int end=beam[0].pos-lag,keep=0;
            int used=end-origin;
            memcpy(frozen+origin,beam[0].b,used);
            for(int j=0;j<size;j++){
                if(beam[j].pos-lag<end||memcmp(beam[j].b,frozen+origin,used))continue;
                memmove(beam[j].b,beam[j].b+used,beam[j].pos-end);
                beam[keep++]=beam[j];
            }
            size=keep;origin=end;
            streamCap=origin+stride<cap?origin+stride:cap;
        }
        int lower=beam[0].pos;
        for(int j=1;j<size;j++)if(beam[j].pos<lower)lower=beam[j].pos;
        while(!frozen&&lower-lag>=done+BLOCK){
            done+=BLOCK;slot+=rows;
            for(int j=0;j<rows;j++)slot[j]=j;
        }
        if(bounded&&lower>last[i]){size=0;break;}
        lower+=need+1;
        if((!frozen&&lower>stride)||(ceiling&&lower>=ceiling)){size=0;break;}
        if(best->len&&!priceFile&&(golf?lower>best->len:
           lower-base+1+skip+(base-lag>skip+1)>=best->steps)){size=0;break;}
        if(!aligned&&plan[i]>0)for(int j=0;j<size;j++)
            if(beam[j].read<plan[i])aligned=1;
        readStop=aligned&&plan?-plan[i]:0;
        if(readStop<0){
            int count=0;
            for(int j=0;j<size;j++){
                History b=beam[j];
                if(b.read>=-readStop||b.pos-readStop-b.read+1>=stride)continue;
                while(b.read < -readStop){
                    b.b[b.pos]=code(b.pos,'/');b.pos++;b.read++;
                }
                b.b[b.pos]=code(b.pos,'<');b.pos++;b.a=src[i].a;
                b.flex=0;beam[count++]=b;
            }
            size=count;
            need-=1+(i<n-2&&src[i].a!=src[i+1].a);
            if(!size)break;
            continue;
        }
        int cutoff=streamCap;
        /* Before alignment try a calculation first. A read might
           consume the only operand for a later high byte. */
        for(int hold=!aligned;hold>=0&&!count;hold--){
            if(!aligned)readStop=hold;
            for(int j=0;j<size;j++){
                History *h=beam+j;
                int fast=frontier&&(!joined||h->pos-lag>=base),m=0;
                Prefix *p=NULL;
                int row=2*i+hold+1,hit=0;
                if(cache&&(!joined||h->pos-lag>=base)&&(mu?h->a:h->a%256)!=src[i].a){
                    unsigned u=(unsigned)h->pos*127+h->a*1741u+193u*h->read;
                    int d=h->pos-lag-origin;
                    for(int t=0;t<2;t++)u=(u^h->b[d+t])*16777619u;
                    Prefix *bucket=cache+((u^(u>>16))&(HASH_SIZE-1))*WAYS;
                    p=bucket;
                    for(int t=0;t<WAYS;t++){
                        Prefix *q=bucket+t;
                        if(q->row!=row){p=q;break;}
                        if((!joined||q->limit==cutoff)&&samePrefix(h,beam+q->id,lag,q->span)){p=q;hit=1;break;}
                        if(q->id<p->id)p=q;
                    }
                }
                /* The cutoff only tightens within a row. A cached
                   search therefore covers every admissible hit. */
                if(hit){
                    /* After D reaches the stream the draw no longer
                       changes the operand order. Preserve the sequence
                       used later for ranking, including on cache hits. */
                    for(int k=0;k<p->draws;k++)tieBreak();
                    for(;m<p->count&&h->pos+out[p->start+m].k<cutoff;m++){
                        History *q=out+count+m;
                        *q=out[p->start+m];q->b=h->b;q->set=h->set;q->flex=h->flex;
                    }
                }else{
                    int draws=0;
                    m=fast?advanceText(h,base-(skip<0),lag,src[i].a,out+count,cutoff):
                        extendText(h,base-(skip<0),lag,src[i].a,out+count,cutoff,&draws);
                    if(p){
                        int span=fast?21:24;
                        if(m==fan)span=out[count+m-1].k;
                        else if(m)span=out[count].k+(fast||joined?4:6);
                        if(span>=cutoff-h->pos)span=cutoff-h->pos-1;
                        if(span<0)span=0;
                        *p=(Prefix){row,j,count,m,span<lag?span:lag,cutoff,draws};
                    }
                }
                if(packing&&m){
                    int cap=out[count].pos+(frontier?4:6);
                    if(cap<cutoff)cutoff=cap;
                }
                if(joined&&m&&out[count].pos+7<cutoff)cutoff=out[count].pos+7;
                count+=m;
            }
        }
        need-=1+(i<n-2&&src[i].a!=src[i+1].a);
        if(!count&&frontier){
            for(int j=0;j<size;j++)
                count+=extendText(beam+j,base-(skip<0),lag,src[i].a,out+count,streamCap,&(int){0});
            for(int j=0;j<count;j++)out[j].set=NULL;
        }
        if(!count){size=0;break;}
        Freedom freedom={0};
        for(int j=0;j<count;j++){
            int bonus=padRuns>JOIN?padRuns*flexibility(&freedom,out+j,lag,base):0;
            if(refine){
                bonus+=(aligning>=7?450:aligning>=5?100*aligning:300)*flexibility(&freedom,out+j,lag,base);
                History *r=out+j;
                int q=r->pos-lag;
                if(q>=base&&q>=locked&&i+2<n){
                    int v=Y[(q<r->cut?r->b[q-origin]:r->tail[q-r->cut])-33],wanted=src[i+1].a;
                    int x=mixByte(r->a,v);
                    if((mu?x:x%256)==wanted||((!mu||v%3==0)&&(mu?ro(v):ro(v)%256)==wanted)||
                        (feed&&feed[r->read]==wanted))bonus+=4200;
                }
            }
            if(credit&&out[j].read<cols)bonus+=1024*credit[(i+1)*cols+out[j].read];
            if(!aligned)bonus-=8000*out[j].read;
            rank[j]=(Rank){j,4096*(out[j].pos-origin)-bonus+(int)(tieBreak()%((padRuns==1||padRuns>=3)?3500:6400))};
        }
        Rank *ordered=rankMoves(rank,rank+width*fan,count);
        size=0;turn++;bank^=1;
        /* Keep different read cursors in contention even when a
           single accumulator has many spellings at the same cost. */
        unsigned char bucket[2048];
        if(aligning>=4)memset(bucket,0,sizeof bucket);
        for(int h=0;h<count&&size<width;h++){
            History *r=out+ordered[h].id;
#ifdef __GNUC__
            if(h+7<count)__builtin_prefetch(out+ordered[h+7].id);
#endif
            if(padRuns){
                /* Only the last lag glyphs can still reach D. */
                unsigned u=r->pos*127u+r->a*1741u+(feed?193u*r->read:0);
                unsigned group=u&2047;
                if(aligning>=4&&bucket[group]>=(aligning==4?4:12))continue;
                int j=r->pos-(packing&&lag>24?24:lag);
                for(;j<r->cut;j++)u=(u^r->b[j-origin])*16777619u;
                for(;j<r->pos;j++)u=(u^r->tail[j-r->cut])*16777619u;
                u=(u^(u>>16))&65535;
                if(visitA[u]==turn)continue;
                visitA[u]=turn;
                if(aligning>=4)bucket[group]++;
            }
            int j=size++;
            unsigned char *b=storage+(bank*width+j)*stride;
            if(done)slot[bank*width+j]=slot[(r->b-storage)/stride];
            memcpy(b+done,r->b+done,r->cut-origin-done);
            memcpy(b+(r->cut-origin-lag),r->data,r->k);
            memcpy(b+(r->cut-origin),r->tail,r->pos-r->cut);
            if(sets){
                beam[j].set=sets+(bank*width+j)*lag;
                domains(r,beam[j].set,lag,base,b);
                beam[j].flex=0;
            }else beam[j].flex=refine&&frontier&&lag<=16&&r->cut-lag>=base?alternatives(r,lag):0;
            if(feed)beam[j].read=r->read;
            beam[j].a=r->a;beam[j].pos=r->pos;beam[j].b=b;
        }
    }
    unsigned char *joinedBytes=done?allocate(stride,1):NULL;
    for(int j=0;j<size;j++){
        int end=beam[j].pos;
        unsigned char *bytes=beam[j].b;
        if(origin){memcpy(frozen+origin,bytes,end-origin);bytes=frozen;}
        if(done){
            int id=(bytes-storage)/stride;
            for(int p=done;p;p-=BLOCK){
                id=parent[(p/BLOCK)*rows+id];
                memcpy(joinedBytes+p-BLOCK,storage+id*stride+p-BLOCK,BLOCK);
            }
            memcpy(joinedBytes+done,bytes+done,end-done);
            bytes=joinedBytes;
        }
        bytes[end]=code(end,'v');
        offer(best,bytes,end+1,end-base+1+(joined?prefixWalk.cost:1+skip+(base-lag>skip+1)));
    }
    free(credit);free(sets);free(frozen);free(plan);readStop=origin=0;
    free(cache);free(parent);free(joinedBytes);free(rank);free(storage);free(beam);
}
/* Short literals can use the six-cell tail of the machine's initial
   memory. Try short straight-line code with up to two seed glyphs
   after halt. D moves strictly forward so no operand is read twice. */
static void tailText(Choice *best,int prefix){
    unsigned char b[134];
    for(int i=0;i<prefix;i++)b[i]=code(i,src[i].op==READ?'/':'<');
    for(int stop=n;stop<n+6;stop++)for(int pad=0;pad<=2&&stop+pad<n+6;pad++){
        int len=stop+pad+1;
        if(!priceFile&&best->len&&(golf?len>=best->len:stop+1>=best->steps))continue;
        b[stop]=code(stop,'v');
        for(int emit=prefix+1;emit+n-prefix-2<stop;emit++)for(int bits=0;bits<1<<(2*(stop-n+1)+3*pad);bits++){
            int u=bits,first=-1;
            for(int i=prefix;i<stop;i++){
                if(i>=emit&&i<emit+n-prefix-1){b[i]=code(i,'<');continue;}
                int cmd="j*po"[u&3];u>>=2;
                if(first<0&&cmd!='o'){
                    if(cmd!='j')break;
                    first=i;
                }
                b[i]=code(i,cmd);
            }
            if(first<0||first>=emit)continue;
            for(int i=stop+1;i<len;i++){b[i]=spell[i%94][u&7];u>>=3;}
            int f[6],x=b[len-1],y=b[len-2],a=prefix?-1:0,d=b[first]+1;
            if(d<len+6)continue;
            for(int i=0;i<12;i++){
                int z=mixByte(x,y);y=x;x=z;f[i%6]=z;
            }
            /* Slide later writes right until A matches. Keep the two
               seed glyphs fixed or the simulated tail would change. */
            int i=first+1,out=prefix,seed=b[len-2];
            for(;i<stop;i++,d++){
                if(d>=MEM)break;
                if(i>=emit&&out<n-1&&(mu?a:a%256)==src[out].a){
                    b[i]=code(i,'<');out++;continue;
                }
                int j=i+(i>emit?n-1-out:0);
                if(i==emit||j>=stop)break;
                int v=f[(d-len)%6],cmd=X[(b[j]+j)%94];
                b[i]=code(i,cmd);
                if(cmd=='j'){
                    if(v<d||(mu&&v>=243))break;
                    d=v;
                }else if(cmd=='*'){
                    if(mu&&v%3!=v/19683)break;
                    a=ro(v);
                }else if(cmd=='p'){
                    if(a<0)break;
                    a=mixByte(a,v);
                }
            }
            if(i==stop&&d<MEM&&out==n-1&&b[len-2]==seed)offer(best,b,len,stop+1);
        }
    }
}
/* Search compact, interleaved code and data. A path binds each source
   glyph once and separately tracks its run-time value. Reject paths
   leaving the assigned window or fetching non-graphic instructions. */
typedef struct {int value;unsigned short from,b;unsigned char ins;} Edge;
static void assignG(Walk *s,int p,int b){
    s->ram[p]=s->raw[p]=b;s->cost+=prices[b];s->used++;
    if(p>=s->len)s->len=p+1;
}
/* A straight-line search can let D roam the entire machine. Each
   instruction changes at most one remote word. Log those writes
   separately from the source and share the untouched fill. */
enum { SHORT_CAP=96, REMOTE=2048 };
typedef struct {
    uint16_t a,d,k,used,count;
    unsigned char raw[SHORT_CAP];
    uint16_t word[SHORT_CAP],address[SHORT_CAP],value[SHORT_CAP];
} ShortWalk;
static int shortGet(const ShortWalk *s,int d,int cap,const uint16_t *fill){
    if(d<cap)return s->word[d];
    for(int i=s->count;i>0;i--)if(s->address[i-1]==d)return s->value[i-1];
    return fill[d];
}
static int shortInc(int d){return d==F?0:d+1;}
static void shortBind(ShortWalk *s,int p,int b){
    s->raw[p]=s->word[p]=b;s->used++;
}
/* Prefer a direct hit, then a hit after one intervening instruction.
   For an unassigned operand consider its eight legal spellings. */
static int shortNear(int a,int v,int q,int d,int cap,int t){
    if(!v&&d<cap){
        for(int i=0;i<8;i++){
            int b=spell[d%94][i],x=op(a,b);
            if((ro(b)<127&&ro(b)==t)||(x<127&&x==t))return 3;
        }
        return 0;
    }
    if((ro(v)&255)==t||(op(a,v)&255)==t)return 3;
    return (ro(q)&255)==t||(op(a,q)&255)==t||(op(F,q)&255)==t||
        (op(ro(v),q)&255)==t||(op(op(a,v),q)&255)==t;
}
static void remoteWalk(Choice *best,int cap,int width,unsigned seed,int last){
    assert(!mu&&allowEOF&&cap<=SHORT_CAP&&cap>2&&last>=0&&last<8);
    tie=seed;
    ShortWalk *pool=allocate(2*width,sizeof *pool),*beam=pool,*out=pool+width;
    Edge *edges=allocate(26*width,sizeof *edges);
    Rank *rank=allocate(52*width,sizeof *rank);
    int *hash=allocate(65536,sizeof *hash),count=1;
    uint16_t fill[MEM];
    fill[cap-2]=code(cap-2,'v');fill[cap-1]=spell[(cap-1)%94][last];
    for(int i=cap;i<MEM;i++)fill[i]=op(fill[i-1],fill[i-2]);
    shortBind(beam,cap-2,fill[cap-2]);shortBind(beam,cap-1,fill[cap-1]);
    shortBind(beam,0,code(0,'j'));
    beam->d=beam->word[0]+1;beam->word[0]=Y[beam->word[0]-33];
    for(int c=1;c<cap&&count;c++){
        int cnt=0;
        for(int i=0;i<count;i++){
            ShortWalk *s=beam+i;
            int a=s->a,d=s->d,k=s->k,w=s->word[c];
            if(s->raw[c]&&(w<33||w>126))continue;
            int fixed=w?X[(w+c)%94]:0;
            if(w&&!fixed)fixed='o';
            if(k==n-1&&(!fixed||fixed=='v')){
                if(!fixed)shortBind(s,c,code(c,'v'));
                for(int p=0;p<cap;p++)if(!s->raw[p])s->raw[p]=spell[p%94][6];
                offer(best,s->raw,cap,c+1);goto done;
            }
            if(c+1==cap)continue;
            int match=k<n-1&&(a&255)==src[k].a;
            int known=d>=cap||s->raw[d],word=shortGet(s,d,cap,fill);
            int f=shortInc(d),q=shortGet(s,f,cap,fill),next=shortGet(s,shortInc(f),cap,fill);
            for(int j=0;j<26;j+=known&&j<24?8:1){
                int cmd=j==25?'/':j==24?(match&&fixed!='o'?'<':'o'):"p*j"[j/8];
                if(fixed&&fixed!=cmd)continue;
                if(j<16&&match&&!fixed)continue;
                int v=j>=24?0:known?word:spell[d%94][j%8];
                if(c==d&&!w&&j<24&&v!=code(c,cmd))continue;
                int dd=cmd=='j'?shortInc(v):f;
                int x=cmd=='p'?op(a,v):cmd=='*'?ro(v):cmd=='/'?F:a;
                /* The current cell must be encryptable. Avoid breaking
                   future code, but allow writes to the two seed cells. */
                if(j<16&&(d==c||(d>c&&d<cap-2))&&(x<33||x>126))continue;
                int o=k+(cmd=='<'),ready=o==n-1||(x&255)==src[o].a;
                int used=s->used+!s->raw[c]+(d!=c&&j<24&&!known);
                int penalty=0;
                if(j<24&&d>c&&d<cap-2&&d!=v){
                    int ins=X[((j<16?x:v)+d)%94];
                    if(ins=='i'||ins=='v')penalty=(cap-d)*400;
                    if(ins=='<')penalty=3200;
                }
                int b=cmd=='j'?shortGet(s,dd,cap,fill):q;
                int b2=cmd=='j'?shortGet(s,shortInc(dd),cap,fill):next;
                int near=ready?0:shortNear(x,b,b2,dd,cap,src[o].a);
                int key=-o*17000-ready*9700-near*2200+(int)(tieBreak()%9900)+penalty+
                    (used-c-1)*1900+(s->raw[c+1]?3800:0)-(dd>=cap?1400:0);
                unsigned h=(x*323u+(c+1)*323237u+dd*1701u+o*15u+(i%29)*23567u)%65536;
                int e=hash[h]&65535;
                if((hash[h]>>16)!=c){e=cnt++;hash[h]=(c<<16)|e;}
                else if(rank[e].key<=key)continue;
                rank[e]=(Rank){e,key};edges[e]=(Edge){x,i,v,cmd};
            }
        }
        Rank *order=rankMoves(rank,rank+cnt,cnt);
        count=cnt<width?cnt:width;
        for(int i=0;i<count;i++){
            Edge e=edges[order[i].id];ShortWalk *s=out+i;*s=beam[e.from];
            int d=s->d,cmd=e.ins;
            if(!s->raw[c])shortBind(s,c,code(c,cmd));
            if(e.b&&d<cap&&!s->raw[d])shortBind(s,d,e.b);
            s->a=e.value;
            if(cmd=='p'||cmd=='*'){
                if(d<cap)s->word[d]=s->a;
                else{s->address[s->count]=d;s->value[s->count++]=s->a;}
            }
            if(cmd=='<')s->k++;
            s->word[c]=Y[s->word[c]-33];s->d=shortInc(cmd=='j'?e.b:d);
        }
        ShortWalk *tmp=beam;beam=out;out=tmp;
    }
done:
    free(hash);free(rank);free(edges);free(pool);
}
static void weave(Choice *best,int cap,int width,unsigned seed,int tail){
    if(tail&REMOTE){remoteWalk(best,cap,width,seed,tail-REMOTE);return;}
    tie=seed;
    Walk *storage=allocate(2*width,sizeof *storage),*beam=storage,*out=beam+width;
    Edge *edges=allocate(34*width,sizeof *edges);
    Rank *rank=allocate(68*width,sizeof *rank);
    int count=1,*hash=allocate(65536,sizeof *hash);

    int filler[WINDOW]={0},total=0;
    for(int i=33;i<=126;i++)total+=prices[i];
    for(int i=0;i<WINDOW;i++)for(int j=0;j<8;j++){
        int v=spell[i%94][j];
        if(!j||prices[v]<prices[filler[i]])filler[i]=v;
    }
    /* At a fixed length, the last two glyphs determine the entire
       memory suffix. 1 tries all pairs together, 2..65 select one,
       with optional delayed redirect and a second high address range. */
    int delay=!!(tail&DELAY),tight=tail&TIGHT;
    int reuse=tail&REUSE,split=reuse?128:156;
    int high=!mu&&(tail&(DELAY|SHIFT_BANK|REUSE)),offset=reuse?29316:tail&SHIFT_BANK?29274:29340;
    if(tail==1)count=64;
    for(int i=0;i<count;i++){
        Walk *s=beam+i;
        s->c=1;s->d=41;
        assignG(s,0,code(0,delay?(allowEOF?'/':'o'):'j'));
        if(!tail)break;
        int pair=tail==1?i:(tail-2)%64;
        if(delay){
            assignG(s,1,code(1,'j'));
            s->a=allowEOF?F:0;s->c=2;s->d=40;
        }
        assignG(s,cap-2,spell[(cap-2)%94][pair/8]);
        assignG(s,cap-1,spell[(cap-1)%94][pair%8]);
        for(int p=cap;p<WINDOW;p++){
            s->raw[p]=1;s->ram[p]=mixByte(s->ram[p-1],s->ram[p-2]);
        }
    }
    /* With no instruction jumps the remaining columns must hold
       every write, each change of A and the halt. Stop only when
       the entire beam is out of room, preserving the tie stream. */
    int least[WINDOW+1];
    if(tail>1&&!reuse){
        assert(n<=WINDOW);
        least[n-1]=1;
        for(int i=n-2;i>=0;i--)
            least[i]=least[i+1]+1+(i<n-2&&src[i].a!=src[i+1].a);
    }
    for(int step=1;step<2*cap&&count;step++){
        if(tail>1&&!reuse){
            int i=0;
            while(i<count&&beam[i].c+least[beam[i].k]>cap)i++;
            if(i==count)break;
        }
        int cnt=0;
        for(int i=0;i<count;i++){
            Walk *s=beam+i;
            int a=s->a,c=s->c,d=s->d,k=s->k;
            if(c==d||c>=cap)continue;
            /* Once C clears every bound cell, switch to straight-line
               output. Keep the actual memory at D, including writes. */
            if(padRuns==JOIN&&c-d==GAP&&c>=s->len&&k>4){
                /* Estimate five cells saved per byte already printed. */
                if(!prefixWalk.c||5*(k-prefixWalk.k)>c-prefixWalk.c){
                    prefixWalk=*s;prefixWalk.cost=step;
                }
                continue;
            }
            int fixed=s->raw[c]?X[(s->ram[c]+c)%94]:0;
            if(s->raw[c]&&(s->ram[c]<33||s->ram[c]>126))continue;
            if(s->raw[c]&&!fixed)fixed='o';
            if(k==n-1&&(!fixed||fixed=='v')){
                if(!fixed)assignG(s,c,code(c,'v'));
                for(int u=0;u<s->len;u++)if(!s->raw[u])s->raw[u]=filler[u];
                offer(best,s->raw,s->len,step+1+delay);continue;
            }
            if(k==n-1&&!reuse)continue;
            int match=k<n-1&&(mu?a:a%256)==src[k].a;
            for(int j=0;j<33+allowEOF;j+=j<32&&s->raw[d]?8:1){
                int cmd=j==33?'/':j>=32?(match?'<':'o'):"p*ji"[j/8];
                if(match&&j<16&&!(reuse&&fixed))continue;
                if(reuse&&j==32&&fixed=='o')cmd='o';
                if(tail>1&&cmd=='i'&&(!reuse||(d>c&&!s->raw[d])))continue;
                if(fixed&&fixed!=cmd)continue;
                if(j<32&&!tail&&d>=cap)continue;
                int v=j>=32?0:s->raw[d]?s->ram[d]:spell[d%94][j%8];
                int x=cmd=='/'?F:a,cc=c+1,dd=d+1,o=k+(cmd=='<');
                if(cmd=='p')x=mixByte(a,v);
                if(cmd=='*'){if(mu&&v%3!=v/19683)continue;x=ro(v);}
                if(cmd=='j')dd=v+1;
                /* Fixed Malbolge can point into the high part of
                   the six-cell fill. Reserve a disjoint window
                   displaced by a multiple of its period. */
                if(high&&dd>=split){
                    if(cmd=='j'){
                        if(dd<split+offset)continue;
                        dd-=offset;v=dd-1;
                    }else if(d<split)continue;
                }
                if(cmd=='i')cc=v+1;
                if(cc>=cap||dd>=WINDOW||cc==dd)continue;
                if(cmd=='i'&&s->raw[v]&&(s->ram[v]<33||s->ram[v]>126))continue;
                if(s->raw[cc]&&(s->ram[cc]<33||s->ram[cc]>126))continue;
                int len=s->len;
                if(c>=len)len=c+1;
                if(j<32&&d>=len)len=d+1;
                if(cmd=='i'&&cc>len)len=cc;
                int extra=!priceFile?0:(s->raw[c]?0:prices[code(c,cmd)])+(s->raw[d]||j>=32?0:prices[v]);
                if(priceFile&&!distinctCost&&best->len&&(uint64_t)(s->cost+extra)>=best->score)continue;
                int room=0;
                if(tail<=1)for(int l=0;l<5&&cc+l<cap&&!s->raw[cc+l];l++)room++;
                /* Prefer progress, then free cells and short runs of
                   unassigned code. The key only ranks partial paths. */
                int ready=o==n-1||(mu?x:x%256)==src[o].a;
                int occupied=s->used+!s->raw[c]+(j<32&&!s->raw[d]);
                int key= -o*7100-ready*3800+(int)(tieBreak()%5200)+len*19+
                    occupied*300-room*150+(s->raw[dd]?370:0)+(s->raw[cc]?1800:0)+
                    (cc>cap-7?1600:0)+(dd>cap-4?700:0)+(cmd=='i'?300:0);
                if(tail>1)key= -o*17000-ready*8300+(int)(tieBreak()%(tight?12000:delay?6000:9000))+occupied*180+
                    (s->raw[cc]?6500:0)+(dd>=cap?1250:s->raw[dd]?0:-900);
                /* With little space per output, favor tail operands
                   over fixing unexecuted instructions as data. */
                if(reuse){
                    /* A store to future code changes the instruction
                       that will run. Rank the new glyph, not the seed. */
                    if(j<32&&d>c&&d<cap){
                        int val=j<16?x:v;
                        if(val<33||val>126)continue;
                        int op=X[(d+val)%94];
                        if(op=='i'||(op=='v'&&d<cap-4))key+=9000;
                        if(op=='<')key+=5300;
                        if(op=='j')key+=1400;
                    }
                    key+=(cmd=='i'?6000:0)+(occupied-step-1)*2500-3500*((dd>=cap)+(dd>=split));
                }else if(tight){
                    if(j<32&&!s->raw[d]&&d>c){
                        if(j%8==0||(j%8==7&&d<cap-4))continue;
                        if(j%8==1)key+=3400;
                        if(j%8==4)key+=1100;
                    }
                    key+=(occupied-cc)*5100-3500*((dd>=cap)+(dd>=split));
                }
                if(padRuns==JOIN){
                    if(cc<dd&&cc>35&&cmd!='i')key+=1500;
                    if(cmd=='i'&&cc>=len)key+=500;
                    if(cc>dd&&cc>=len&&cmd=='j')key+=abs(cc-dd-GAP)*90;
                    if(k>4&&cc-dd==GAP&&cc>=len)key-=60000;
                }
                if(priceFile)key+=(s->cost+extra)*(total>1880?4:37);
                unsigned h=(x*323u+cc*323237u+dd*1701u+o*15u+(tight?(i%7)*23567u:0)+
                    (tail&&d+3>=cap?(s->raw[cap-1]*95u+s->raw[cap-2])*3u:0))%65536;
                /* At most one entry per 16-bit bucket. A step stamp
                   avoids clearing every unused bucket each time. */
                int e=hash[h]&65535;
                if((hash[h]>>16)!=step){e=cnt++;hash[h]=(step<<16)|e;}
                else if(rank[e].key<=key)continue;
                rank[e]=(Rank){e,key};
                edges[e]=(Edge){x,i,v,cmd};
            }
        }
        Rank *order=rankMoves(rank,rank+cnt,cnt);
        count=cnt<width?cnt:width;
        for(int i=0;i<count;i++){
            Edge e=edges[order[i].id];Walk *s=out+i;*s=beam[e.from];
            int c=s->c,d=s->d,v=e.b,cmd=e.ins;
            if(!s->raw[c])assignG(s,c,code(c,cmd));
            if(!s->raw[d]&&cmd!='o'&&cmd!='<'&&cmd!='/')assignG(s,d,v);
            s->a=e.value;
            if(cmd=='p'||cmd=='*')s->ram[d]=s->a;
            if(cmd=='<')s->k++;
            if(cmd=='j')d=v;
            /* i encrypts the landing cell instead of itself. */
            if(cmd=='i'){c=v;if(!s->raw[c])assignG(s,c,filler[c]);}
            s->ram[c]=Y[s->ram[c]-33];s->c=c+1;s->d=d+1;
        }
        Walk *temp=out;out=beam;beam=temp;
        if(best->len&&!golf&&step+2>=best->steps)break;
    }
    free(hash);free(rank);free(edges);free(storage);
}
/* Pre-rotate selected operands, rewind D, then use them again.
   The final rotation gives a known A regardless of earlier choices.
   Return the next free instruction, leaving A live for a loop. */
static int replay(unsigned char *b,int data,int back,int loop){
    /* A loop walks directly to the seed. A separate data bank
       needs another j at 1, using the operand at 41. */
    int start=loop||data==41?data-40:2,pos=data+1,c=start+back-data+1;
    b[0]=code(0,'j');
    if(start==2)b[1]=code(1,'j');
    b[c-2]=code(c-2,'*');b[back-1]=glyphAt(1,back-1,0);
    b[c-1]=code(c-1,'j');b[back]=data;
    int a=ro(b[back-1]);
    for(int i=0;i<(loop?1:n-1);i++){
        twice=1;
        int k=literalPath(1,pos,a,src[i].a,5,NULL);
        twice=0;
        if(k<0)return 0;
        int len=0;
        for(int u=k;u;u=bfs[u].prev)len++;
        if(pos+len>=back||c+len+!loop>=data)return 0;
        a=bfs[k].a;
        for(int j=len-1;j>=0;j--,k=bfs[k].prev){
            int pre=start+pos+j-data;
            if(bfs[k].op&128)b[pre]=code(pre,'*');
            b[pos+j]=bfs[k].byte;
            b[c+j]=code(c+j,bfs[k].op&127);
        }
        pos+=len;c+=len;
        if(!loop){b[c]=code(c,'<');c++;pos++;}
    }
    /* If execution crosses the initial redirect operand, it must be
       both the required instruction and the original pointer. */
    if(!loop)b[c]=code(c,'v');
    if(start==2){
        if(c>=41&&b[41]!=data-1)return 0;
        b[41]=data-1;
    }
    return c;
}
/* Longer straight-line paths through the six recurring tail cells.
   At a given instruction, merge by accumulator and phase, preferring
   longer output prefixes. For empty input, a linked history of writes
   lets D revisit previously modified tail cells. */
static void seeded(Choice *best,int history){
    typedef struct {int a,d,k,prev;unsigned char b[32];} State;
    enum {W=1024};
    State pool[2][W];
    struct {int d,z,prev;} *writes=emptyInput?allocate(W*32,sizeof *writes):NULL;
    int slot[2*W],stamp[2*W]={0},epoch=0;
    /* A leading read can move past setup, never past an output.
       MEM is the unmodified input byte when its value is unknown. */
    int mixed=src[0].op==READ;
    int input=readHi==readLo?readLo:MEM;
    int limit=emptyInput?(golf?32:28):24;
    assert(n<=32);
    /* Each change between literal writes also needs an operation.
       Drop only whole layers: an individual losing state can still
       displace a competing history in the same slot. */
    int least[32]={0};
    for(int i=n-2;i>=0;i--)
        least[i]=least[i+1]+1+(i<n-2&&src[i].op==OUT&&src[i+1].op==OUT&&src[i].a!=src[i+1].a);
    for(int len=n+2;len<=limit&&(!best->len||distinctCost||(unsigned)len<best->score);len++){
        for(int seed=0;seed<64;seed++){
            int u=spell[len-2][seed/8],v=spell[len-1][seed%8],f[6];
            int stop=len-1-(v==code(len-1,'v')?0:u==code(len-2,'v')?1:2);
            if(stop<n||stop<least[0]||(!golf&&!emptyInput&&best->len&&stop+1>best->steps))continue;
            int x=v,y=u,count=0;
            for(int i=0;i<12;i++){
                int z=mixByte(x,y);y=x;x=z;f[i%6]=z;
            }
            if(emptyInput||mixed)pool[0][count++]=(State){0};
            for(int c=emptyInput||mixed?0:1;c<stop;c++){
                State *s=pool[c%2],*t=pool[1-c%2];
                if(!emptyInput&&!mixed&&c<=8){
                    State *r=s+count++;r->prev=0;r->a=r->k=0;r->d=code(c-1,'j')+1;
                    for(int i=0;i<c;i++)r->b[i]=code(i,i==c-1?'j':'o');
                }
                int next=0,furthest=0;epoch++;
                for(int i=0;i<count;i++){
                    int d=s[i].d,a=s[i].a,k=s[i].k;
                    if(n-1-k>stop-c)continue;
                    int read=mixed&&!k;
                    int emit=k<n-1&&!read&&(src[k].op==WRITE?a==input:
                             a!=MEM&&(mu?a:a%256)==src[k].a);
                    int val=d==c?0:f[(d-len)%6];
                    for(int p=s[i].prev;p;p=writes[p].prev)if(writes[p].d==d){val=writes[p].z;break;}
                    for(int j=0;j<4+(emptyInput||read)+(priceFile&&emptyInput&&emit);j++){
                        int cmd="op*j/o"[j],z=a,e=d+1;
                        int w=d==c?code(c,cmd):val;
                        if(j==4)z=read?input:F;
                        if(j==1&&a==MEM)continue;
                        if(!j&&emit)cmd='<';
                        if(j==1)z=mixByte(a,w);
                        if(j==2){if(mu&&w%3!=w/19683)continue;z=ro(w);}
                        if(j==3){if((!emptyInput&&w<d)||w<len+5||w>=MEM-(emptyInput?32:25)||(mu&&w>=243))continue;e=w+1;}
                        if(c==d&&(j==1||j==2)&&(z<33||z>126))continue;
                        if(emptyInput&&c==stop-1&&stop==len-1&&code(c,cmd)!=u)continue;
                        int h=(z*7+e%6+(e==c+1?413:0))%(2*W),g=k+(cmd=='<'||(read&&j==4));
                        /* On a return through D, the last write can
                           matter more than the phase of the initial fill. */
                        if(history){
                            int p=s[i].prev;
                            h=(z*3391+e*7+a*31+writes[p].z*31+writes[p].d*1723)%(2*W);
                        }
                        /* With glyph costs a later output can be cheaper. */
                        if(priceFile)h=(h+g*43)%(2*W);
                        if(stamp[h]==epoch){
                            State *old=t+slot[h];
                            if(old->k>g)continue;
                            if(old->k==g){
                                if(!priceFile)continue;
                                s[i].b[c]=code(c,cmd);
                                if(imageCost(s[i].b,c+1)>=imageCost(old->b,c+1))continue;
                            }
                        }else{
                            if(next==W-1)continue;
                            slot[h]=next++;stamp[h]=epoch;
                        }
                        if(g>furthest)furthest=g;
                        State *r=t+slot[h];r->a=z;r->d=e;r->k=g;
                        r->prev=s[i].prev;
                        if(emptyInput&&c!=d&&(j==1||j==2)){
                            int p=1+c*W+slot[h];
                            writes[p].d=d;writes[p].z=z;writes[p].prev=r->prev;r->prev=p;
                        }
                        memcpy(r->b,s[i].b,c);r->b[c]=code(c,cmd);
                        /* A halt can precede either or both seed cells,
                           even when the last seed is itself a halt. */
                        int end=c+1;
                        if(g==n-1&&(golf||end==stop)&&
                           (end==len-3||(end==len-2&&u==code(end,'v'))||
                           (end==len-1&&r->b[c]==u))){
                            r->b[end]=code(end,'v');r->b[len-2]=u;r->b[len-1]=v;
                            offer(best,r->b,len,end+1);
                        }
                    }
                }
                if(least[furthest]>stop-c-1)break;
                count=next;
            }
        }
    }
    free(writes);
}
static void initSpelling(void){
    for(int i=0;i<94;i++)for(int j=0;j<8;j++)spell[i][j]=code(i,"i</*jpov"[j]);
    if(!mixHigh[0])for(int a=0;a<243;a++){
        for(int v=0;v<243;v++)operandMix[v][a]=low[a][v];
        mixHigh[a]=243*low[a][0];
        for(int p=0;p<94;p++)for(int j=0;j<8;j++)
            mixes[p][a][j]=low[a][spell[p][j]];
    }
}
#include "reservoir.h"

/* Literal sweeps reset their own random stream. In byte mode a
   tighter bound can discard only strictly larger images. Run from
   a common bound, then compare the results in the original order. */
typedef struct {int base,lag,seed,skip,width,pad;} Sweep;
/* The large Unshackled searches use the same layouts but produce
   variable-length images. Give each trial its own resizable buffer. */
typedef struct {int pack,front,fine,link;} StreamPlan;
static void sweepOne(Choice *best,Sweep p,const StreamPlan *mode){
    padRuns=p.pad;
    if(mode){
        packing=mode->pack;frontier=mode->front;prospect=frontier?6:0;
        refine=mode->fine;linked=mode->link;
    }
    if(!p.lag)weave(best,p.base,p.width,p.seed,p.skip);
    else overlap(best,p.base,p.lag,p.seed,p.skip,p.width);
}
/* A second prefix search can run before the first set of tails
   completes. Keep its predecessor for the first join. */
typedef struct {Walk prefix;int required;} Stage;
static int runSweeps(Choice *best,const Sweep *plan,int count,const StreamPlan *pack,int bank,const Stage *early){
#ifdef _OPENMP
    if((golf||bank)&&!priceFile&&count>1&&(n<=9000||pack)&&workers()>1){
        int jobs=(golf?count:1)+bank;
        int threads=workers()<jobs?workers():jobs;
        Choice result[8];
        unsigned char *data[8];
        Ins *program=src;int length=n;
        assert(count+bank<=8&&!feed&&!packing);
        #pragma omp parallel num_threads(threads) copyin(prefixWalk,allowEOF,discard,linked,encrypted,refine,frontier,prospect,packing,locked,aligning,ceiling)
        {
            Ins *orig=src;int old=n,cap=imageCapacity;
            unsigned char *save=image;
            Step *queue=bfs;
            if(plan->lag&&omp_get_thread_num())bfs=allocate(MEM*12,sizeof *bfs);
            src=program;n=length;
            #pragma omp for schedule(dynamic)
            for(int job=0;job<jobs;job++){
                int i=job-bank;
                if(early&&i>=0)i=(i+early->required-1)%count;
                if(i<0)i=count;
                else if(pack&&n>9000)i=count-1-i;
                imageCapacity=plan->lag?MEM:WINDOW;
                image=allocate(imageCapacity,1);result[i]=*best;
                if(i==count){
                    /* A bank consumes one column per instruction.
                       Keep only the bound which cannot increase. */
                    if(!best->len)result[i]=(Choice){MEM,MEM,MEM};
                    else if(golf)result[i].steps=MEM;
                    else result[i].len=MEM;
                    reuseBank(result+i,mu?2:1);
                }else if(early&&i==1&&early->prefix.c){
                    Walk save=prefixWalk;
                    prefixWalk=early->prefix;
                    sweepOne(result+i,plan[i],pack+i);
                    prefixWalk=save;
                }else if(!golf){
                    for(int j=0;j<count;j++)sweepOne(result,plan[j],pack+j);
                }else sweepOne(result+i,plan[i],pack?pack+i:NULL);
                data[i]=image;
            }
            if(bfs!=queue)free(bfs);
            bfs=queue;src=orig;n=old;image=save;imageCapacity=cap;
        }
        int valid=1;
        for(int i=0;i<(golf?count:1);i++){
            if(early&&i==early->required&&!best->len)valid=0;
            if(valid&&result[i].len&&(plan[i].lag||best->len>plan[i].base))
                offer(best,data[i],result[i].len,result[i].steps);
            free(data[i]);
        }
        if(bank){
            Choice b=result[count];
            if(b.len<MEM&&b.len<best->len&&b.steps<=best->steps)offer(best,data[count],b.len,b.steps);
            free(data[count]);
        }
        padRuns=plan[count-1].pad;return bank;
    }
#else
    (void)bank;(void)early;
#endif
    for(int i=0;i<count;i++)if(plan[i].lag||best->score>(unsigned)plan[i].base)
        sweepOne(best,plan[i],pack?pack+i:NULL);
    return 0;
}
static void sweeps(Choice *best,const Sweep *plan,int count){runSweeps(best,plan,count,NULL,0,NULL);}
/* A zero-lag sweep tries a fixed tail. Retain the first pair
   that fits, as in the serial search. */
static void tails(Choice *best,int cap,int width,int seed,int flags){
    for(int i=0;i<64&&best->score>(unsigned)cap;i+=8){
        Sweep plan[8];
        for(int j=0;j<8;j++)plan[j]=(Sweep){cap,0,seed,(i+j+2)|flags,width,0};
        sweeps(best,plan,8);
    }
}
/* A wider prefix search changes the starting accumulator and the
   reusable glyphs. Compare the resulting tails with the short search. */
static int joinedSweeps(Choice *best,Sweep *plan){
    padRuns=JOIN;prefixWalk.c=0;
    weave(best,96,1024,1,0);
    int c=prefixWalk.c;
    if(!c)return 0;
    plan[0]=(Sweep){c,GAP,1,0,n<=1025?1024:128,JOIN};
    plan[1]=(Sweep){c,GAP,1,0,n<=1025?768:128,5600};
    if(n>1025)return 2;
    plan[2]=(Sweep){c,GAP,1,0,768,1120};
    return 3;
}
static void joinText(Choice *best){
    Sweep plan[3];
    int count=joinedSweeps(best,plan);
    if(count)sweeps(best,plan,count);
}
static int refineText(Choice *best,int finish){
    Sweep plan[5]={{47,11,1,6,golf?576:256,4},{47,11,1,6,golf?400:176,4}};
    const StreamPlan pack[5]={{10,1,1,0},{10,1,1,1}};
    allowEOF=emptyInput;
    /* A 96-cell weave stops before step 192. With more writes it
       can only choose a prefix. Price its tails alongside the two
       refinement passes, keeping the original comparison order. */
    int together=finish&&n>192&&best->len;
    int bank=0;
    if(finish&&!best->len){
        sweepOne(best,plan[0],pack);
        if(best->len)sweepOne(best,plan[1],pack+1);
    }else{
        int extra=together?joinedSweeps(best,plan+2):0;
        bank=runSweeps(best,plan,2+extra,pack,
                       (mu||!golf)&&(!finish||together)&&best->len>0&&best->len<=MEM,NULL);
    }
    linked=refine=padRuns=packing=prospect=frontier=0;
    if(finish&&!together&&best->len)joinText(best);
    return bank;
}
static void layoutText(int *len,int *steps){
    padRuns=allowEOF=0;
    Choice best={*len,*steps,imageCost(image,*len)};
    initSpelling();
    if(golf&&!priceFile&&n>130&&n<=9000){
        /* High bytes often need the rotated operands of a second
           visit. Try a reusable bank before single-pass layouts. */
        if(!mu&&emptyInput&&!best.len&&n<=1025){
            int high=0;
            for(int i=0;i<n-1;i++)high+=src[i].a>=128;
            if(2*high>=n){
                Choice trial={MEM,MEM,MEM};
                reuseBank(&trial,1);
                if(trial.len<MEM){*len=trial.len;*steps=trial.steps;return;}
            }
        }
        allowEOF=emptyInput;
        StreamPlan pack[7]={{8,1,0,0},{8,1,0,0},{8,1,0,0}};
        Sweep plan[7]={{47,11,1,6,192,4}};
        int count=1;
        if(n<=1025){sweepOne(&best,plan[0],pack);count=0;}
        padRuns=JOIN;prefixWalk.c=0;
        weave(&best,96,768,1,0);
        if(prefixWalk.c)plan[count++]=(Sweep){prefixWalk.c,GAP,1,0,n<1026?384:192,JOIN};
        if(n>1025)plan[count++]=(Sweep){58,16,1,0,144,4};
        packing=0;
        int bank;
#ifdef _OPENMP
        if(n>1025&&workers()>2){
            /* Neither prefix can finish this many writes. Run all
               tails together. The second refinement and later jobs
               still require an image from the preceding attempts. */
            Stage early={prefixWalk,count+1};
            pack[count]=(StreamPlan){10,1,1,0};
            plan[count++]=(Sweep){47,11,1,6,576,4};
            pack[count]=(StreamPlan){10,1,1,1};
            plan[count++]=(Sweep){47,11,1,6,400,4};
            int extra=joinedSweeps(&best,plan+count);count+=extra;
            bank=runSweeps(&best,plan,count,pack,mu&&best.len<=MEM,&early);
        }else
#endif
        {
            if(count)runSweeps(&best,plan,count,pack,0,NULL);
            if(n<=1025&&!best.len)sweepOne(&best,(Sweep){58,16,1,0,144,4},pack);
            allowEOF=padRuns=packing=prospect=frontier=0;
            bank=refineText(&best,1);
        }
        allowEOF=padRuns=0;
        if(best.len){if(!bank)reuseBank(&best,mu?2:1);*len=best.len;*steps=best.steps;return;}
    }
    if(mu&&n>9000&&!priceFile){
        allowEOF=emptyInput;padRuns=4;
        if(golf){
            const Sweep plan[]={{47,11,1,6,96,4},{47,11,1,6,24,4},{58,16,2,0,40,4},
                                {99,98,1,0,64,4},{47,11,1,6,224,4},{47,11,1,6,180,4}};
            const StreamPlan pack[]={{8,1,0,0},{6,0,0,0},{6,0,0,0},{8,0,0,0},{10,1,1,0},{10,1,1,1}};
            /* A write per byte and an instruction per change bound
               every remaining literal. Once even that bound exceeds
               a page, pricing the counter early cannot change its
               eligibility. Keep the usual fallback if no trial fits. */
            int least=plan[0].base+n,first=0;
            if(n>MEM/2&&literalStream()&&!has[JMP]){
                unsigned char digits[20000];
                for(int i=1;i<n-1;i++)least+=src[i-1].a!=src[i].a;
                if(least>MEM&&decimalTape(digits,19999)){
                    first=4;
                    runSweeps(&best,plan,first,pack,0,NULL);
                    linked=refine=frontier=prospect=packing=0;
                    if(best.len)pricedNumbers=priceNumbers(best.len);
                }
            }
            if(!pricedNumbers||pricedNumbers>=least)
                runSweeps(&best,plan+first,6-first,pack+first,0,NULL);
        }else{
            packing=6;
            overlap(&best,47,11,1,6,24);
            if(!best.len)overlap(&best,58,16,2,0,40);
            if(!best.len){packing=8;overlap(&best,99,98,1,0,64);}
            refine=frontier=1;prospect=6;packing=10;
            overlap(&best,47,11,1,6,96);
            linked=1;overlap(&best,47,11,1,6,176);
            overlap(&best,47,11,1,6,180);
        }
        linked=refine=frontier=prospect=padRuns=packing=allowEOF=0;
        *len=best.len;*steps=best.steps;return;
    }
    if(n==2)tailText(&best,0);
    /* A nonzero byte in a separate data bank costs at least 33 cells. */
    if(n<=37&&(n!=2||!best.len||best.len>8||distinctCost||best.score>=33)){
        banks(&best,0,0);
        banks(&best,1,0);
    }
    int width=n>1025?8:BEAM;
    if(n>=25){
        Sweep plan[]={{58,16,1,0,width,0},{99,98,2,0,width,0},{59,17,1,0,width,0},
                      {97,94,1,2,width,0},{96,92,1,3,width,0}};
        sweeps(&best,plan,n>1025?2:n>130?3:5);
    }
    if(n>=4&&n<=130&&(!best.len||best.len>41)){
        int cap=5*n+9;
        if(cap<48)cap=48;
        if(cap<200)weave(&best,cap,1024,cap<80?3:2,0);
        if(n<=40)weave(&best,cap<80?80:124,1024,cap<80?2:3,0);
        if(n<=16)weave(&best,cap<65?cap+6:100,1024,cap<65?1:2,0);
        if(n>22)weave(&best,252,768,1,0);
    }
    if(!mu&&n<=24&&(!best.len||best.len>=58)){
        for(int j=0;j<8;j++){
            int d=glyphAt(1,41,j)+1;
            for(int r=d+n;r<2*d&&r<180;r++){
                if(3+r-d+n>d||!valid(r,d)||(!priceFile&&best.len&&r>=best.len))continue;
                unsigned char b[180];
                for(int i=0;i<=r;i++)b[i]=code(i,'o');
                int c=replay(b,d,r,0);
                if(c)offer(&best,b,r+1,c+1);
            }
        }
    }
    /* For n <= 24 the furthest seed is at 29 and D starts at
       36 or later, beyond the transient part of the recurrence. */
    if(n>2&&n<=24&&!priceFile)tailText(&best,0);
    if(emptyInput?n<=15:!priceFile&&golf&&n>=3&&n<=6)seeded(&best,0);
    if(golf&&emptyInput&&n<=15&&!priceFile&&best.len>n+3)seeded(&best,1);
    /* Keep the original search intact. Adding EOF to a bounded beam
       can otherwise evict a better path before it reaches halt. */
    if(emptyInput){
        allowEOF=1;
        if(n>1025){
            overlap(&best,99,98,2,0,12);
            if(golf){
                overlap(&best,59,18,1,1,48);
                padRuns=1;overlap(&best,59,18,1,1,96);padRuns=0;
            }
        }
        else if(n>=25){
            Sweep plan[]={{59,17,3,0,BEAM,0},{82,64,8,17,48,0},{97,94,1,2,64,0}};
            sweeps(&best,plan,golf?3:2);
        }
        if(n>=4&&n<=24&&(!best.len||best.len>41)){
            weave(&best,60,1024,3,0);
            if(golf&&!priceFile&&!mu&&best.len>=68)weave(&best,68,2304,36,0);
            weave(&best,80,1024,2,0);
            if(n>=9)weave(&best,5*n-1,1024,1,1);
            if(golf&&n>=9)weave(&best,6*(n-1),1024,2,0);
        }
        /* A joint beam can discard an entire six-cell fill before
           reaching it. For short texts give each final pair its own
           straight-line search, including data-pointer rewinds. */
        if(golf&&n>=6&&n<=18&&best.len>42&&best.len<90&&!priceFile){
            int cap=best.len,shorter=cap-3<5*n-1?cap-3:5*n-1;
            /* Compare each pair's four trials in their original
               order. A successful shorter image rules out later
               trials at the same or greater length. */
            for(int i=0;i<64;i+=2){
                int count=0;
                Sweep plan[8];
                for(int j=i+2;j<i+4;j++){
                    if(best.len>=cap)plan[count++]=(Sweep){cap-1,0,1,j,256,0};
                    if(best.len>=cap-1)plan[count++]=(Sweep){cap-2,0,3,j,64,0};
                    if(shorter>42&&best.len>shorter)plan[count++]=(Sweep){shorter,0,2,j|DELAY,768,0};
                    if(best.len>39+n)plan[count++]=(Sweep){39+n,0,2,j|SHIFT_BANK,64,0};
                }
                if(!count)break;
                sweeps(&best,plan,count);
            }
        }
        if(golf&&n>=10&&n<=24){
            /* Try half and nearly full operand banks. With weights,
               leave more space for avoiding expensive glyphs. */
            for(int j=0;j<2;j++){
                int cap=priceFile?5*n+1+j:j?38+n:41+n/2;
                tails(&best,cap,priceFile||j?768:512,2,SHIFT_BANK|TIGHT);
            }
            /* Five cells per output, with the EOF and redirect
               sharing bank cells or counted separately. */
            if(!priceFile)for(int j=0;j<3;j++){
                int cap=5*(n-1)+(j?j:-1);
                if(!j&&best.len<=6*(n-1))continue;
                tails(&best,cap,j?640:768,j?3:4,SHIFT_BANK|TIGHT|DELAY);
            }
        }
        allowEOF=0;
    }
    if(golf&&n>=25&&n<=1025){
        int runs=1;
        for(int i=1;i<n-1;i++)runs+=src[i-1].a!=src[i].a;
        if(2*runs<n){
            /* First break ties inside each length, then explore
               a wider range of alignments across lengths. */
            allowEOF=emptyInput;
            padRuns=1;overlap(&best,61,21,1,2,BEAM);
            padRuns=2;overlap(&best,61,21,3,2,2*BEAM);
            padRuns=allowEOF=0;
        }
    }
    /* Try the dense tail bank without relying on EOF. A movable
       spacer also lets long literal streams reuse encrypted code. */
    if(golf&&!emptyInput&&!priceFile){
        int cap=5*(n-1)+2;
        if(n>=10&&n<=24){
            tails(&best,cap,512,2,SHIFT_BANK|TIGHT);
            tails(&best,cap-3,768,2,DELAY|TIGHT);
        }
        if(n>=25){
            padRuns=1;overlap(&best,59,18,1,1,n>4096?32:96);padRuns=0;
        }
    }
    if(golf&&!priceFile&&n>=25){
        allowEOF=emptyInput;
        int w=n>4096?64:192;
        Sweep plan[]={{58,16,1,0,w,1},{59,18,1,1,2*BEAM,1},{58,16,1,0,2*BEAM,1},
                      {61,21,1,2,2*BEAM,2},{58,16,1,0,w,3},{58,16,1,0,w,4},{47,11,1,6,w,4}};
        if(n>4096){plan[3]=plan[0];sweeps(&best,plan+3,4);}
        else sweeps(&best,plan,7);
        packing=6;overlap(&best,47,11,1,6,36);packing=0;
        if(n>=40&&(!best.len||best.len>n+GAP))joinText(&best);
        allowEOF=padRuns=0;
    }
    /* Third jumps need at least 36 cells. Try them last so they
       cannot tighten the bounds on the earlier searches. */
    if(golf&&n<=37&&(!best.len||distinctCost||best.score>35)){
        banks(&best,0,1);
        banks(&best,1,1);
    }
    /* Leave two operands per output beyond the first redirect. */
    if(golf&&!priceFile&&n>=6&&n<=24&&best.len>42){
        allowEOF=emptyInput;
        int cap=best.len-1;
        if(cap>41+2*n)cap=41+2*n;
        tails(&best,cap,2048,4,REUSE|TIGHT);
        allowEOF=0;
    }
    /* The short banks can run out of trits for a Unicode scalar.
       A wider bank lets the search reuse EOF without a mask setup. */
    if(mu&&emptyInput&&n<=24&&!priceFile&&(!best.len||best.len>99)){
        allowEOF=frontier=1;packing=8;prospect=6;padRuns=4;
        overlap(&best,99,98,1,0,64);
        allowEOF=frontier=packing=prospect=padRuns=0;
    }
    int bank=0;
    if(!priceFile&&n>48&&n<=9000){
        bank=refineText(&best,0);
        allowEOF=0;
    }
    if(!bank)reuseBank(&best,mu?2:1);
    /* Revisit the unshifted bank once the other layouts give a tight
       length bound. Search each seed pair independently. */
    if(golf&&!priceFile&&emptyInput&&n>=6&&n<=24&&best.len>42&&best.len<90){
        allowEOF=1;
        tails(&best,best.len-2,768,2,TIGHT);
        /* A halt in the penultimate slot leaves one unexecuted
           operand. Try each legal ending with the full address space. */
        if(!mu&&best.len>42){
            for(int cap=best.len-5;cap<best.len;cap++){
                Sweep plan[8];
                for(int i=0;i<8;i++)plan[i]=(Sweep){cap,0,3,REMOTE+i,1536,0};
                sweeps(&best,plan,8);
            }
        }
        allowEOF=0;
    }
    *len=best.len;*steps=best.steps;
}

/* A folded prefix needs only a short undo log. Independent trials
   start from scratch and can follow code created in the zero tail. */
static int replayDis(int *ram,int len,int a,int d,int k,const unsigned char *cycle){
    int undo[4*24],saved[4*24],count=0,steps=k?len:0,c=steps,high=len;
    int restore=k!=0,result=0;
    for(int left=restore?4*len:64*MEM;left--;){
        if(c>=high){
            d=(d+MEM-c)%MEM;steps+=MEM-c;c=0;
            if(steps>(cycle?540:64)*MEM)break;
        }
        /* At offset two the next rotation discards A. Require the
           original data pointer and every memory cell to match. */
        if(cycle&&k==n-1&&c==2&&d==1){
            int i=0;
            while(i<MEM&&ram[i]==(i<len?cycle[i]:0))i++;
            if(i==MEM)return steps-2;
        }
        int op=ram[c],v=ram[d];
        steps++;
        if(op=='!'||(op=='{'&&a==F)){
            if(!cycle&&k==n-1)result=steps;
            break;
        }
        if(op=='{'&&(k==n-1||a%256!=src[k++].a))break;
        if(op=='}'){if(!emptyInput)break;a=F;}
        if(op=='*')d=v;
        if(op=='^')c=v;
        if(op=='>'||op=='|'){
            if(restore){undo[count]=d;saved[count++]=v;}
            a=ram[d]=op=='>'?ro(v):v?sub(a,v):a;
            if(d>=high&&a>=33&&a<=125&&strchr("!^*|>{}",a))high=d+1;
        }
        if(++c==MEM)c=0;
        if(++d==MEM)d=0;
    }
    while(count){count--;ram[undo[count]]=saved[count];}
    return result;
}
/* A Dis loop may print a periodic sequence from a rotating word and a
   chain of tritwise differences. Infer the seed from the first group,
   then verify every byte AND the exact return of all writable cells. */
static int periodic(int *seed,int size,int hidden,int i,int a){
    if(i<size){
        for(int j=0;j<8;j++){
            int b=seed[i]=glyph[j],x=i?sub(a,b):ro(b);
            if(i>=hidden&&(x==F||x%256!=src[i-hidden].a))continue;
            if(periodic(seed,size,hidden,i+1,x))return 1;
        }
        return 0;
    }
    int cells[18];
    memcpy(cells,seed,size*sizeof(int));
    for(int k=0;k<n-1;)for(int j=0;j<size;j++){
        a=cells[j]=j?sub(a,cells[j]):ro(cells[j]);
        if(j>=hidden&&(a==F||a%256!=src[k++].a))return 0;
    }
    return !memcmp(cells,seed,size*sizeof(int));
}
static int disCycle(void){
    if(n<100||src[n-1].op!=JMP||pc[src[n-1].a])return 0;
    for(int i=0;i<n-1;i++)if(src[i].op!=OUT)return 0;
    /* D trails C by one. An output glyph doubles as the next
       subtraction operand. Infer optional extra writes on pass one,
       then verify the entire cycle, including the intervening wraps. */
    if(golf&&!priceFile){
        unsigned char b[43]="**_>";
        if(emptyInput&&src[0].a==ro('}')%256)b[2]='}';
        int *ram=allocate(MEM,sizeof *ram),len=4,a=ro(b[2]);
        for(int i=0;i<n-1&&len<43&&a%256==src[i].a;i++){
            b[len++]='{';
            memset(ram,0,MEM*sizeof *ram);
            for(int j=0;j<len;j++)ram[j]=b[j];
            if(replayDis(ram,len,0,0,0,b)){
                free(ram);memcpy(image,b,len);disSize=len;
                fprintf(stderr,"Dis   periodic text, %d cells\n",len);
                return 1;
            }
            if(len<43&&i+1<n-1&&src[i+1].a!=src[i].a){
                b[len++]='|';a=sub(a,'{');
            }
        }
        free(ram);
    }
    for(int w=1;w<=9;w++){
        if((n-1)%w||540%((n-1)/w))continue;
        for(int h=0;h<=6&&2*w+h<=18;h++){
            int seed[18],q=0;
            if(!periodic(seed,h+w,h,0,0))continue;
            /* A zero jumps back to 1. In the compact layout two
               pointer resets reach the operands at 44, as on entry. */
            int small=golf&&!priceFile,c=small?4:63;
            memset(image,'_',83);
            image[0]='*';
            if(small)image[1]=image[2]=image[43]='*';
            else {image[1]='^';image[43]='>';}
            for(int j=0;j<h+w;j++){
                image[44+q]=seed[j];image[c+q++]=j?'|':'>';
                if(j>=h)image[c+q++]='{';
            }
            if(!small)image[44+q]=image[c+q]='*';
            image[c+q+!small]='^';
            disSize=(small?43:65)+q;
            fprintf(stderr,"Dis   periodic text, %d instructions per %d bytes\n",q+(small?4:2),w);
            return 1;
        }
    }
    return 0;
}

/* Cells 40 and 41 seed a six-word tail. The i at 36 always finds
   30, and the j at 31 resets D every sixth trip. Two setup passes
   make 32,34,35 inert. Cell 33 either stays on its output orbit
   or rotates to an inert glyph. Choose A in the remaining slots. */
static int ringValue(int m,int want,int c,int a,int first){
    static const int data[]={0,61,0,H+24,57,H-3,57,H+24,30};
    if(c==31)return (m==1?a%256:a)==want;
    if(c==24)return ringValue(m,want,25,a,first);
    int x=c==22?first:data[c-22];
    for(int k=0;k<3;k++){
        if(k==2&&m==2&&x%3!=x/19683)continue;
        if(ringValue(m,want,c+1,k==0?a:k==1?mixByte(a,x):ro(x),first)){
            image[c]=code(c,"op*"[k]);return 1;
        }
    }
    return 0;
}
static int shortRing(int m,int want){
    /* A silent back edge needs no accumulator or input port.
       Seed six jump targets of 16. Cell 17 resets D every sixth visit. */
    if(want<0){
        mbSize=21;
        for(int i=0;i<mbSize;i++)image[i]=code(i,"jjjjjj*o**po*o**pjioo"[i]);
        return 1;
    }
    /* Initial glyphs for cells 32,34,35,37. */
    static const unsigned char set[][4]={
        {124,47,33,96},{67,64,46,61},{67,99,46,44},
        {67,65,46,96},{67,64,46,80},{67,64,64,62}
    };
    for(int i=0;i<31;i++)image[i]=code(i,"j*opojopoppopjojooopoooojoooooo"[i]);
    for(int i=0;i<(int)(sizeof set/sizeof *set);i++){
        const unsigned char *r=set[i];
        int x=mixByte(mixByte(H+17,r[0]),r[1]),y=mixByte(mixByte(x,r[2]),r[3]);
        if(!ringValue(m,want,22,mixByte(y,x),y))continue;
        memcpy(image+31,(unsigned char[]){103,r[0],66,r[1],r[2],62,r[3],61,123,58,57},11);
        mbSize=42;return 1;
    }
    return 0;
}
/* The final j,i pair seeds alternating H-39 and 48. Cell 49
   cycles through j, a single output and seven no-ops. The j
   resets D to H-38. Every visit to 50 jumps back through 48.
   A second pass over 41..47 allows pre-rotated byte operands. */
static void outputRing(int u,int second){
    mbSize=51;
    for(int i=0;i<51;i++)image[i]=code(i,'o');
    image[0]=code(0,'j');image[49]=code(49,'j');image[50]=code(50,'i');
    image[48]=code(48,'i'); /* Match the nine-phase orbit at 49. */
    if(second){
        image[8]=code(8,'j');image[48]=33;
        image[9]=code(9,'*');image[34]=34;
    }
    int start=second?16:1,len=0;
    for(int q=u;q;q=bfs[q].prev)len++;
    image[start+9]=code(start+9,'i');
    while(u){
        --len;
        if(bfs[u].op&128)image[1+len]=code(1+len,'*');
        image[41+len]=bfs[u].byte;
        image[start+len]=code(start+len,bfs[u].op&127);
        u=bfs[u].prev;
    }
}
/* The longer ring leaves room for a conditional dispatch. */
static void branchRing(void){
    mbSize=66;
    for(int i=0;i<66;i++)image[i]=code(i,i<17?"joooooooopppooopj"[i]:'o');
    memcpy(image+49,(unsigned char[]){68,112,105},3);
    memcpy(image+53,(unsigned char[]){64,63,43,42},4);
    image[57]=code(57,'<');image[58]=code(58,'<');image[59]=code(59,'i');
    image[28]=code(28,'i');
    image[64]=code(64,'j');image[65]=code(65,'i');
}

/* One computed data address selects a literal. The lanes share the
   instructions but never write the same operand, even at a later step. */
static int lookupByte(int m,int *want){
    int start=m?14:5,end=m?46:43;
    if(readHi-readLo>3)return 0;
    for(int key=0;key<(m?64:8);key++){
        int u=glyphAt(m,46,key%8),v=glyphAt(m,47,key/8);
        int base[4],lo=end,hi=0;
        for(int x=readLo;x<=readHi;x++){
            int b=(m?op(op(x,u),v):sub(x,u))+1;
            base[x-readLo]=b;
            if(b<lo)lo=b;
            if(b>hi)hi=b;
        }
        for(int gap=1;gap<=4;gap++){
            int limit=0;
            while(limit<5&&start+limit*gap+2<lo&&hi+limit*gap<end)limit++;
            for(int i=1;i<=readHi-readLo;i++)for(int j=0;j<i;j++){
                int d=abs(base[i]-base[j]);
                if(d%gap==0&&limit>d/gap)limit=d/gap;
            }
            if(!limit)continue;
            for(int i=0;i<end;i++)image[i]=streamOp(m,i,'o');
            for(int w=1;w<=limit;w++){
                int x=readLo;
                for(;x<=readHi;x++){
                    int b=base[x-readLo],k=0;
                    for(;k<1<<(3*w);k++){
                        int a=b-1;
                        for(int j=0;j<w;j++){
                            int q=glyphAt(m,b+j*gap,k>>(3*j)&7);
                            a=m?mixByte(a,q):j?sub(a,q):ro(q);
                        }
                        if((m==2?a:a%256)==want[x]){
                            for(int j=0;j<w;j++)image[b+j*gap]=glyphAt(m,b+j*gap,k>>(3*j)&7);
                            break;
                        }
                    }
                    if(k==1<<(3*w))break;
                }
                if(x<=readHi)continue;
                if(m){
                    mbSize=53;
                    for(int i=0;i<start;i++)image[i]=code(i,"j/ooooppoooojj"[i]);
                    for(int i=46;i<53;i++)image[i]=code(i,'o');
                    image[46]=u;image[47]=v;image[52]=46;
                }else{
                    disSize=45;memcpy(image,"}*|**",5);image[43]=u;image[44]='*';
                }
                for(int j=0;j<w;j++)image[start+j*gap]=streamOp(m,start+j*gap,m||j?'p':'*');
                int p=start+(w-1)*gap+1;
                image[p]=streamOp(m,p,'<');image[p+1]=streamOp(m,p+1,'v');
                return 1;
            }
        }
    }
    return 0;
}

/* A single bounded read may lead to many different halts and a
   repeating output. Trace the entire interval, including back edges.
   With an immutable register the program counter is the full state. */
static int boundedIO(int m){
    if(n<2||n>256||firstOpen||lookup||src[0].op!=READ||has[READ]!=1)return 0;
    int tail[256],copies=-1,live=0,mapped=0;
    for(int x=readLo;x<=readHi;x++){
        int seen[256]={0},ip=1,count=0,value=-1,halt=0;
        while(!seen[ip]){
            seen[ip]=count+1;
            Ins t=src[ip++];
            if(t.op==HALT){halt=1;break;}
            if(t.op==JMP){ip=pc[t.a];continue;}
            if(t.op!=OUT&&t.a!=src[0].a)return 0;
            if(t.op==BEQ){if(t.b==x)ip=pc[t.c];continue;}
            if(t.op!=OUT&&t.op!=WRITE)return 0;
            int y=t.op==OUT?t.a:x;
            if(count&&value!=y)return 0;
            value=y;count++;
        }
        if(halt){
            if(copies>=0&&copies!=count)return 0;
            if(count&&value!=x)mapped=1;
            copies=count;tail[x]=value;
        }else{
            if(count<seen[ip])return 0;
            tail[x]=-2-value;live++;
        }
    }
    if(copies>2||(m==2&&readLo<=10&&readHi>=10))return 0;
    if(!live)return mapped&&copies==1&&lookupByte(m,tail);
    if(mapped)return 0;
    for(int x=readLo;x<=readHi;x++)tail[x]=tail[x]<-1?-2-tail[x]:-1;
    /* When every path repeats the input, leave it in A throughout. */
    if(live==readHi-readLo+1){
        int echo=1;
        for(int x=readLo;x<=readHi;x++)if(tail[x]!=x)echo=0;
        if(echo){
            if(m){
                if(!shortRing(m,0))return 0;
                image[30]=code(30,'/');
            }else{
                disSize=44;memset(image,'_',44);memcpy(image,"}*^",3);
                memcpy(image+34,"{{{{{{**^!",10);
            }
            return 1;
        }
    }
    if(copies<0)copies=0;
    if(copies)for(int x=readLo;x<=readHi;x++)if(tail[x]>=0&&tail[x]!=x)return 0;

    /* Seek a dispatch word for each byte. Both instructions and data
       must be legal at their source offsets. No branch may land inside
       a different arm, even if it is only a single halt. */
    int p=5+copies;
    for(int key=0;key<(m?64:8);key++){
        int u=glyphAt(m,46,key%8),v=glyphAt(m,47,key/8);
        int start=-1,goal=0,stop[256]={0},ok=1;
        for(int x=readLo;x<=readHi;x++){
            int a=m?op(op(x,u),v):sub(x,u),j=a+1;
            if(j<(m?28:p+2)||j>=(m?43:34)){ok=0;break;}
            if(tail[x]<0)stop[j]=1;
            else if(start<0){start=j;goal=tail[x];}
            else if(start!=j||goal!=tail[x]){ok=0;break;}
        }
        /* Reuse the first * as a writable dispatch operand. Two
           more subtractions of * restore the input before the jump.
           On the live path D visits a high zero and returns to 1. */
        if(!m&&ok&&u=='*'&&sub(goal,u)==start-1){
            int head=copies==2?17:15,end=start+4,fit=start>=head;
            for(int i=0;i<34;i++)if(stop[i]){
                if(i<head||(i>=start&&i<start+4))fit=0;
                if(i>=end)end=i+1;
            }
            if(fit){
                disSize=end;memset(image,'!',end);
                memcpy(image,copies==2?"}*{{*|**___|_|**^":"}*{*|**__|_|**^",head);
                if(!copies)image[2]='_';
                memcpy(image+start,"*{*^",4);
                return 1;
            }
        }
        int width=m?7:p+2;
        if(!ok||start+width>(m?43:34))continue;
        for(int i=0;i<width;i++)if(stop[start+i])ok=0;
        if(!ok)continue;
        if(m){
            branchRing();
            image[46]=u;image[47]=v;image[52]=46;
            for(int i=0;i<11;i++)image[17+i]=code(17+i,i&&i<=copies?'<':"/ooppooooji"[i]);
        }else{
            disSize=45;memset(image,'_',disSize);
            image[0]='}';memset(image+1,'{',copies);
            memcpy(image+1+copies,"*|*^",4);image[43]=u;image[44]='*';
            image[p]='!';image[p+1]='>';
            memcpy(image+34,"**",2);memset(image+36,'{',p-1);image[35+p]='^';
        }
        for(int i=0;i<43;i++)if(stop[i])image[i]=streamOp(m,i,'v');
        /* Restore A along the live arm using only disposable operands.
           In Dis the zero tail redirects D to the spent prefix. */
        for(int j=0;j<(m?8:1);j++)for(int mask=0;mask<(m?32:1<<p);mask++){
            int a=start-1;
            if(m)image[48]=glyphAt(m,48,j);
            for(int i=0;i<width-1;i++){
                int cmd='o',b=m?(i==1?op(0,68):i==3?op(56,105):image[48+i]):i?image[i-1]:'*';
                if(!m&&i==1)cmd='j';
                else if(m?(i!=2&&i!=5&&(mask>>i&1)):(mask>>(i?i-1:0)&1)){
                    cmd='p';a=m?op(a,b):sub(a,b);
                }else if(!m&&a%256==goal)cmd='<';
                image[start+i]=streamOp(m,start+i,cmd);
            }
            if((m==2?a:a%256)!=goal)continue;
            image[start+width-1]=streamOp(m,start+width-1,'i');
            return 1;
        }
    }
    return 0;
}

/* A complete two-symbol decision tree can be evaluated four lanes
   at a time. Follow control flow, independent of branch ordering. */
static int pairTable(int m){
    if(firstOpen||src[0].op!=IN||n>256)return 0;
    int want[4];
    for(int k=0;k<4;k++){
        int at=0,bits=2,steps=0;
        want[k]=-1;
        for(;;){
            if(++steps>n)return 0;
            Ins t=src[at++];
            if(t.op==HALT)break;
            if(t.op==JMP)at=pc[t.a];
            else if(t.op==IN&&bits){bits--;if(k>>bits&1)at=pc[t.a];}
            else if(t.op==OUT&&!bits&&want[k]<0)want[k]=t.a;
            else return 0;
        }
        if(want[k]<0)return 0;
    }
    if(!m){
        /* The first input selects entry 8 or 9. The second therefore
           subtracts either cells 45,46 or 46,47. Subtract the saved
           first selector to index four interleaved operand streams. */
        static const int base[]={58,59,31,32};
        memset(image,'_',68);memcpy(image,"}*|*^",5);
        memcpy(image+8,"*}_||_*|**",10);
        memcpy(image+43,"**!*>**",7);
        /* A rotation and at most four differences span every byte.
           All lanes execute the same number of instructions. */
        for(int w=1;w<=5;w++){
            int found=0;
            for(int j=0;j<1<<(3*w);j++){
                int a=ro(glyph[j%8]);
                for(int i=1;i<w;i++)a=sub(a,glyph[j>>(3*i)&7]);
                for(int k=0;k<4;k++)if(a%256==want[k]){
                    for(int i=0;i<w;i++)image[base[k]+2*i]=glyph[j>>(3*i)&7];
                    found|=1<<k;
                }
                if(found==15){
                    memcpy(image+18,">_|_|_|_|",2*w-1);
                    memcpy(image+17+2*w,"{!",2);disSize=58+2*w;
                    return 1;
                }
            }
        }
        return 0;
    }
    /* Store a transformed first input at 42, then read the second.
       Rewind to 38. Each layer either combines A with one operand
       or skips it. A prior tuple dominates by padding with no-ops. */
    typedef struct {uint64_t v;int prev,at,b;} Row;
    Row row[4096]={{0}};unsigned short slot[8192]={0};
    int used=1;
    uint64_t goal=0;
    for(int i=0;i<4;i++){
        goal=goal*65536+want[i];row[0].v=row[0].v*65536+40+i%2;
    }
    for(int d=38;d<56;d++){
        int count=used;
        for(int k=0;k<count;k++)if(row[k].v==goal){
            mbSize=d<45?45:d;
            for(int i=0;i<mbSize;i++)image[i]=code(i,i<5?"j/p/j"[i]:'o');
            image[42]=91;image[44]=37;
            image[d-33]=code(d-33,'<');image[d-32]=code(d-32,'v');
            while(k){
                int q=row[k].at;
                image[q-33]=code(q-33,'p');
                if(q!=42)image[q]=row[k].b;
                k=row[k].prev;
            }
            return 1;
        }
        for(int k=0;k<count&&used<4096;k++)for(int j=0;j<(d==42||d==44?1:8)&&used<4096;j++){
            int b=d==44?37:glyphAt(m,d,j);
            uint64_t v=0;
            for(int i=0;i<4;i++){
                int a=(row[k].v>>(16*i))&65535;
                v|=(uint64_t)mixByte(a,d==42?mixByte(41-i/2,91):b)<<(16*i);
            }
            unsigned h=((v^(v>>23))*UINT64_C(11400714819323198485))>>51;
            while(slot[h]&&row[slot[h]].v!=v)h=(h+1)%8192;
            if(!slot[h]&&v!=row[0].v){slot[h]=used;row[used++]=(Row){v,k,d,b};}
        }
    }
    return 0;
}

/* A long literal switch. With ten trits, rotating 104 and 97
   together scales both addresses by a power of three.
   The final i and j start independent code and data streams.
   Only use this layout if the complete input range maps to it. */
enum {WORD_LIMIT=4096};
static int longText(int reads,int *group,uint16_t words[][WORD_LIMIT+1],int num){
    int lane[3],mask[5],key;
    for(int i=0;i<142;i++)image[i]=code(i,'o');
    /* Four optional trit masks, then a mandatory one at 48. */
    for(key=0;key<8*6561;key++){
        int v=key;
        for(int p=0;p<5;p++,v/=9){
            mask[p]=v%9==8?0:spell[44+p][v%9];
            image[4+p]=code(4+p,mask[p]?'p':'o');
            image[44+p]=mask[p]?mask[p]:code(44+p,'o');
        }
        lane[0]=lane[1]=lane[2]=-1;
        int x=readLo;
        for(;x<=readHi;x++){
            int a=x;
            for(int j=0;j<5;j++)if(mask[j])a=mixByte(a,mask[j]);
            a-=12;
            if(a<0||a>=num||(lane[a]>=0&&lane[a]!=group[x]))break;
            lane[a]=group[x];
        }
        if(x>readHi)break;
    }
    if(key==8*6561)return 0;
    /* 13 falls through to 14. They jump via 50 and 49 respectively.
       15 continues in place. All three walk D to the same pair at 58. */
    image[0]=code(0,'j');
    for(int i=1;i<=reads;i++)image[i]=code(i,'/');
    image[11]=code(11,'j');image[12]=code(12,'i');image[14]=code(14,'i');
    image[49]=68;image[50]=106;image[51]=47;
    image[58]=104;image[59]=97;image[60]=57;
    int end=142;
    for(int j=0;j<num;j++){
        int c=(int[]){114,77,24}[j],r=j==2?6:9,h=j==2?81:3;
        while(97*h+1<end&&r>5){r--;h*=3;}
        for(int t=0;t<3*r;t++)image[c+t]=code(c+t,"**j"[t%3]);
        image[c+3*r]=code(c+3*r,'i');
        if(end>97*h+1)return 0;
        int old=n;uint16_t *w=words[lane[j]];
        Ins *saved=src;
        n=*w+1;src=allocate(n,sizeof *src);
        for(int k=1;k<n;k++)src[k-1].a=w[k];
        Choice best={0};
        overlap(&best,104*h+2,7*h+1,1,-end,48);
        if(n>128)overlap(&best,104*h+2,7*h+1,1,-end,192);
        free(src);src=saved;n=old;
        if(!best.len||best.len>=MEM-45)return 0;
        end=best.len;
    }
    mbSize=end;return 1;
}

/* Compile one read followed by a finite choice of short strings.
   A tritwise difference applied three times is the identity in Dis.
   Each table entry either halts or jumps to the shared write. */
static int pickText(int m){
    int longer=n>256&&m==1&&has[BEQ]&&n<4*WORD_LIMIT;
    if(firstOpen||lookup==2||(n>256&&!longer)||src[0].op!=READ||has[READ]!=1)return 0;
    if(m==2&&readLo<=10&&readHi>=10)return 0;
    int group[256]={0},num=0,begin=1,reads=1;
    unsigned char allowed[256]={0};
    if(inputs)for(int j=0;j<columns;j++)allowed[inputs->val[j]]=1;
    uint16_t words[3][WORD_LIMIT+1];
    /* Unroll a bounded flag-only prefix that overwrites the same input. */
    if(longer){
        int bits[MAXFLAGS+1]={0};
        for(int step=0;;step++){
            if(step>=n)return 0;
            Ins t=src[begin];
            if(!begin){if(++reads>3)return 0;begin++;}
            else if(t.op==JMP)begin=pc[t.a];
            else if(t.op==JBIT||t.op==BUMP||t.op==FLIP){
                if(t.op!=JBIT)bits[t.a]^=1;
                begin=t.op!=FLIP&&bits[t.a]?pc[t.b]:begin+1;
            }else break;
        }
    }
    for(int x=readLo;x<=readHi;x++){
        if(inputs&&!allowed[x])continue;
        int ip=begin;uint16_t s[WORD_LIMIT+1];s[0]=0;
        for(int steps=0;;steps++){
            if(steps>=n)return 0;
            Ins t=src[ip++];
            if(t.op==HALT)break;
            if(t.op==JMP){ip=pc[t.a];continue;}
            if(t.op!=OUT&&t.a!=src[0].a)return 0;
            if(t.op==BEQ){if(lookup?hits[op(F,x)%729]:t.b==x)ip=pc[t.c];continue;}
            if((t.op!=OUT&&t.op!=WRITE)||s[0]==(longer?WORD_LIMIT:3))return 0;
            s[++s[0]]=t.op==OUT?t.a:x;
        }
        if(!m){
            if(s[0]>1||(s[0]&&s[1]!=x))return 0;
            group[x]=s[0];num|=1<<s[0];
        }else{
            int g=0;
            while(g<num&&(words[g][0]!=s[0]||memcmp(s,words[g],(1+s[0])*sizeof *s)))g++;
            if(g==3)return 0;
            if(g==num)memcpy(words[num++],s,(1+s[0])*sizeof *s);
            group[x]=g;
        }
    }
    if(!m){
        if(num!=3||readLo<47)return 0;
        disSize=readHi+2;memset(image,'_',disSize);
        memcpy(image,"}*|||_*__^",10);memcpy(image+34,"{!",2);memcpy(image+43,"***!*",5);
        for(int x=readLo;x<=readHi;x++)image[x+1]=group[x]?'^':'!';
        return 1;
    }
    if(num<2)return 0;
    if(longer){initSpelling();return longText(reads,group,words,num);}
    /* Both masks may vary. A vacant run of selector slots can hold
       the second string at 40 instead of 98 or 104. The third route
       can redirect D through 78 and 56 to a separate operand bank. */
    unsigned char best[140];int bytes=0;
    for(int far=0;far<num-1;far++)
    for(int sm=0;sm<8;sm++)
    for(int mask=0;mask<(far?48:56);mask++)
    for(int k=0;k<(num==2?2:6);k++){
        int pos=50+mask/8,u=glyphAt(m,pos,mask%8),v=glyphAt(m,57,sm);
        int lane[3]={k%num,(k%num+1+k/3)%num,0};
        if(num==3)lane[2]=3-lane[0]-lane[1];
        int addr[3]={-1,-1,-1},slot[78]={0},ok=1;
        for(int x=readLo;x<=readHi;x++){
            if(inputs&&!allowed[x])continue;
            int a=mixByte(mixByte(x,u),v),j=a+1,y=lane[group[x]];
            if(!((j>=23&&j<=49)||(j>=73&&j<=76))||
               (slot[j]&&slot[j]!=y+1)||(y&&addr[y]>=0&&addr[y]!=a)){ok=0;break;}
            slot[j]=y+1;addr[y]=a;
        }
        if(!ok||addr[0]<0)continue;
        for(int j=23;j<=76;j++)if(slot[j]>1&&
            (j==49||j==76||slot[j+1]>1))ok=0;
        if(!ok)continue;
        int gap=1;
        for(int j=39;j<=49;j++)if(slot[j])gap=0;
        for(int front=gap;front>=0;front--)
        for(int bank=far;bank>=0;bank--)
        for(int seed=0;seed<8;seed++){
            int rot=glyphAt(m,60,seed);
            if(rot%3)continue;
            memset(image,0,140);
            int second=front?40:far?104:98;
            for(int j=0;j<77;j++)if(j<60||j>71)
                image[j]=code(j,j<23?"j/ooooooooooooooopoooji"[j]:"iioj"[slot[j]]);
            image[pos-40]=code(pos-40,'p');
            image[pos]=u;image[57]=v;image[58]=76;image[59]=second-1;
            image[60]=rot;image[61]=56;image[77]=code(77,'o');image[78]=code(78,'*');
            ok=1;
            int end=79,data=bank?107:120;
            if(far){
                image[56]=data-1;image[86]=code(86,'j');image[87]=code(87,'j');
            }
            for(int h=0;h<num&&ok;h++){
                int g=0;while(lane[g]!=h)g++;
                int c=h==0?79:h==1?second:86+2*far;
                int d=h==0?61:h==1?60:far?data:78;
                int a=h?addr[h]:ro(rot),stop=h==0?85:h==1?(front?49:second+11):far?102:94;
                if(h==2&&far&&end>d){ok=0;break;}
                for(int l=1;l<=words[g][0];l++){
                    int b=literalPath(m,d,a,words[g][l],stop-c,image);
                    if(b<0){ok=0;break;}
                    a=bfs[b].a;
                    for(int i=b;i;i=bfs[i].prev)c++,d++;
                    if(c>=stop){ok=0;break;}
                    for(int i=b,p=c,q=d;i;i=bfs[i].prev){
                        p--;q--;image[p]=code(p,bfs[i].op);
                        if(bfs[i].op!='o'){
                            image[q]=bfs[i].byte;
                            if(q>=end)end=q+1;
                        }
                    }
                    image[c]=code(c,'<');c++;d++;
                }
                if(ok){image[c]=code(c,'v');if(c>=end)end=c+1;}
            }
            if(ok&&(!bytes||end<bytes)){
                for(int j=60;j<end;j++)if(!image[j])image[j]=code(j,'o');
                memcpy(best,image,bytes=end);
            }
        }
    }
    if(bytes)memcpy(image,best,mbSize=bytes);
    return bytes!=0;
}

/* A single input byte interleaved with literal output. The low five
   trits of 121 are all ones. Two p's against it save the byte at 72.
   Revisiting 72 with EOF as A twice restores it. Between visits D
   cycles through two data banks. On Dis, subtracting three identical
   glyphs cancels. Subtracting the saved word from EOF twice restores
   it too. MEM and MEM+1 stand for the byte and its transformed value. */
static int interpolate(int m){
    enum {W=512,L=512};
    typedef struct {int a,k;unsigned char raw[L];unsigned short ram[82];} Path;
    if(!singleInput||!has[OUT]||!has[WRITE]||n<4||n>400||src[0].op!=READ||src[n-1].op!=HALT)return 0;
    if((m&&readHi>=243)||(m==2&&readLo<=10&&readHi>=10))return 0;
    for(int i=1;i<n-1;i++)if(src[i].op!=OUT&&(src[i].op!=WRITE||src[i].a!=src[0].a))return 0;
    if(m)initSpelling();
    Edge *edges=allocate(18*W,sizeof *edges);
    Rank *rank=allocate(36*W,sizeof *rank);
    int *hash=allocate(65536,sizeof *hash);
    Path *buf=allocate(2*W,sizeof *buf);
    int len=0,save=m?72:36,reset=m?71:34;
    for(int back=63;back<=64;back++){
        Path *s=buf,*t=buf+W;
        memset(s,0,sizeof *s);
        unsigned char *b=s->raw;
        if(m){
            b[0]=code(0,'j');b[1]=code(1,'i');b[41]=92;b[48]=69;
            b[71]=b[72]=121;b[81]=52;b[back]=70;
            for(int c=93;c<103;c++)b[c]=code(c,"ooooooj/pp"[c-93]);
        }else{
            b[0]='^';b[2]=b[34]=b[35]=b[36]=b[back]='!';
            memcpy(b+95,"}*|||",5);
        }
        s->a=MEM;s->k=1;tie=1;
        int count=1,parity=0;
        for(int c=m?103:100,d=save+1;c<(len?len-1:L)&&count;c++){
            int size=0;
            memset(hash,0,65536*sizeof *hash);
            for(int i=0;i<count;i++){
                int k=s[i].k,a=s[i].a;
                if(k==n-1){
                    for(int j=0;j<c;j++)image[j]=s[i].raw[j]?s[i].raw[j]:streamOp(m,j,'o');
                    image[c]=streamOp(m,c,'v');len=c+1;size=0;break;
                }
                int want=src[k].op==WRITE?MEM:src[k].a;
                for(int j=0;j<18;j++){
                    int op=j<8?'p':j<16?'*':j==16?'/':'o',v=s[i].ram[d],z=a;
                    if(d==81||d==back){if(j)break;op='j';}
                    else if(d<=save&&d>=reset){
                        if(j)break;
                        op=d<save?'/':'p';z=d<save?F:parity?MEM:MEM+1;
                    }
                    else if(want==a||(!m&&want<MEM&&a<MEM&&a!=F&&a%256==want)){if(j)break;op='<';}
                    else if(j<16){
                        if(s[i].raw[d]&&j%8)continue;
                        if(!s[i].raw[d])v=m?spell[d][j%8]:glyph[j%8];
                        if(j<8){if(a>=MEM)continue;z=m?mixByte(a,v):sub(a,v);}
                        else{if(m&&v%3!=v/19683)continue;z=ro(v);}
                    }else if(j==16)z=F;
                    int o=k+(op=='<');
                    unsigned h=(z*67+(o-1)*593+17*(i%9)+tieBreak()%2)%65536;
                    int cost=-o*7100-3500*(o==n-1||z==(src[o].op==WRITE?MEM:src[o].a))+(int)(tieBreak()%3400);
                    int e=hash[h]-1;
                    if(e<0){e=size++;hash[h]=e+1;}
                    else if(cost>=rank[e].key)continue;
                    rank[e]=(Rank){e,cost};edges[e]=(Edge){z,i,v,op};
                }
            }
            Rank *order=rankMoves(rank,rank+size,size);
            count=size<W?size:W;
            for(int i=0;i<count;i++){
                Edge e=edges[order[i].id];t[i]=s[e.from];t[i].raw[c]=streamOp(m,c,e.ins);
                t[i].a=e.value;t[i].k+=e.ins=='<';
                if(d!=save&&(e.ins=='p'||e.ins=='*')){
                    if(!t[i].raw[d])t[i].raw[d]=e.b;
                    t[i].ram[d]=e.value;
                }
            }
            if(d==save)parity^=1;
            d=d==81?53:d==back?reset:d+1;
            Path *r=s;s=t;t=r;
        }
    }
    free(buf);free(hash);free(rank);free(edges);
    if(len){if(m)mbSize=len;else disSize=len;}
    return len!=0;
}
