/* Copyright (C) 2026 Nunziante Immediata. GNU GPL version 3 only. */
/* Malbolge. A thread consists of native i targets and their operands.
   A two-state j gate stores a single return bit. Nested procedures use
   disjoint bits. Testing a flag restores it to its resting state. */
#include "cipher.h"
/* The only eight residues permitted in a source image. */
static const char X[94]={
    [4]='i',[5]='<',[23]='/',[39]='*',[40]='j',[62]='p',[68]='o',[81]='v'
};
static int code(int i,int o){
    static const unsigned char residue[128]={
        ['i']=4,['<']=5,['/']=23,['*']=39,['j']=40,['p']=62,['o']=68,['v']=81
    };
    assert((unsigned)o<128&&residue[o]);
    return (residue[o]+188-33-i%94)%94+33;
}
static int valid(int i,int x){return x>=33&&x<=126&&X[(x+i)%94];}
/* The final streaming decoder moves these gates above the data. */
static int seven, J=94*603+60,CJ=94*603+64,P=94*604+82,R=94*604+59,
      INPUT=94*605+43,OUTPUT=94*604+25;
/* Keep the same columns modulo 94. Without an allocator the
   thread and high gates can follow the comparison ports directly. */
enum {CUT_BANK=94*145};
static void moveGates(int offset){
    J-=offset;CJ-=offset;P-=offset;R-=offset;INPUT-=offset;OUTPUT-=offset;
}
enum {INJ=94*319+64,LOW_END=94*310+10,INPORT=94*312+64,
      HP=129,SECOND=30051,CAPACITY=(27702-HP+53214-SECOND)/3,UNIT=29430,
      ALEFT=60+94*314,ARIGHT=29+94*316,
      IFN=0,SIDE,PROBE,REVERSE,FIRST,COUNT,PAGE=COUNT+14,TRAP=PAGE+6,FLAGS=TRAP+1,INV='I',U='U',FREE='F',HEAP='H'};
static int ASW,probe,unitStart,testBase,twoMask,mergePairs,muOffset;
enum {FIRST_PAGE=32805, TABLE_PAGE=39366};
static int tableFloor,upper,BASE,STOP,EXIT,exitData,extraSlots,omitLeft,omitRight;
static int addr[MAX],id,last;
static int fresh(void){if(id+1>=MAX)full("too many Malbolge labels");return ++id;}
static void cell(int q,int w){
    if(q<0||q>=MEM||mem[q])error("Malbolge layout collision at %d",q);
    mem[q]=w;
}
enum {NG=54,SPARE=9,UNITVAL=8};
enum {EXT=128, FAR=2*MEM};
static int gateFloor,orderMU[NG+3];
static int gateCount=NG,gates[EXT],extended,farID,*thread,farCap;
static int local(void){return extended?++farID:fresh();}
/* The active instruction alternates with a no-op. Enter at i-1
   to execute it, or at i to flip it by jump encryption alone. */
static void gate(int i,int op){
    cell(i-1,code(i-1,'o'));cell(i,code(i,op));cell(i+1,code(i+1,'i'));
}
typedef struct {int kind,x;} Item;
static Item ir[MAX],*more;static int ni,space;
enum {WORD,LAB,CALL,BACK,REF,FALL,DATA,CUT};
typedef struct {int begin,end,*leaf,calls,bit,width,stride;} Func;
static int returnLabels[MAX];
static Func fn[MAX];
static int pinned[MAX],peak,firstBit,firstReturn,prologue;
static void add(int k,int a){
    if(extended&&ni>=space){
        if(space>INT32_MAX/2)error("thread too large");
        space=space?space*2:MAX;
        more=realloc(more,(size_t)space*sizeof *more);
        if(!more)error("out of memory");
    }
    if(!extended&&ni>=MAX)full("Malbolge instruction buffer full");
    (extended?more:ir)[ni++]=(Item){k,a};
}
static void w(int x){add(WORD,x);}
enum {EMPTY=60001,PAD=60002,SCRATCH=60004,ROTBYTE=61000};
/* The right port needs three reset walks and one exit encryption.
   The left port and shared test each use one reset walk and seven
   exit encryptions. A standalone test resets in a single walk. */
static int spanMB(int a){return a==ALEFT?24:a==ARIGHT?3:probe;}
static void port(int a){
    int e=spanMB(a);
    for(int k=0;k<(a==ARIGHT?3:1);k++){
        w(a);for(int i=0;i<e;i++)w(EMPTY);
    }
    for(int i=0;i<(a==ARIGHT?1:probe==3?7:0);i++)w(a+e);
}
static void mark(int l){add(LAB,l);}
static void jump(int l){w(J);w(J-1);add(REF,l);}
static void exhausted(void){
    if(spinFull){int f=fresh();mark(f);jump(f);}
    else w(STOP-1);
}
static void flag(int f){w(gates[f]);}
static void branch(int f,int label){w(gates[f]-1);add(REF,label);flag(f);}
static int proc(int *p){if(!*p)*p=fresh();return *p;}
static void call(int p){add(CALL,p);fn[p].calls++;}
static void cut(void){if(extended)add(CUT,0);}
static void begin(int p){last=p;mark(p);fn[p].begin=ni;}
static void end(void){fn[last].end=ni;add(BACK,last);}
static int folding,groupLimit,blockTarget,tooLarge,extraGap,dense,sites;

static int flatReturns;
static int shortReturns(void){
    return (mu||firstOpen)&&!golf&&!stage&&!records&&!extended&&!lookup&&!flatReturns;
}
static int home[MAX],refs[MAX];
/* Give common return paths shorter codes. A call in a shared body
   inherits the number of paths reaching its caller. The leaf at
   zero owns the inlined body, all other leaves use a branch. */
typedef struct {int site,score,key,left;} Return;
static Return leaves[MAX];
static int ownerOf[MAX],callRank[MAX],returnRank[MAX],mass[MAX];
static Return *sitesOf(Func *f){return leaves+(f->leaf-returnLabels);}
static int header,headerPos,active[EXT],landingOf[MAX];
static unsigned char dual[MAX],againMB[MAX];
static int dualGate;
/* An active return bit can transfer control to a subroutine while
   recording a zero. The test restores it on fallthrough. The taken
   path restores it at its destination. Exclude grouped returns and
   the implicit entry to a pinned register. */
static void guardCalls(void){
    for(int i=firstReturn;i<peak;i++)active[i]=1;
    for(int p=1;p<=id;p++)if(refs[p]){
        Func*f=fn+p;
        if(f->stride||p==header){
            int lo=f->stride?0:sitesOf(f)[0].left;
            for(int i=lo;i<f->width;i++)active[f->bit+i]=0;
        }
    }
}
static unsigned char divisor[MAX];
static int pathCount(int p);
static int siteCount(int j){
    int weight=pathCount(ownerOf[j]);
    return (weight+divisor[j]-1)/divisor[j];
}
static int pathCount(int p){
    if(!p)return mu?4:8;
    if(mass[p])return mass[p];
    int total=0;
    for(int i=0;i<refs[p]&&total<10000000;i++)
        total+=siteCount(sitesOf(&fn[p])[i].site);
    return mass[p]=total>10000000?10000000:total?total:1;
}
static int hotFirst(const void *x,const void *y){
    const Return *a=x,*b=y;
    return a->score!=b->score?b->score-a->score:a->site-b->site;
}
/* Split near half the total traffic, keeping enough codes for the
   deeper half. A shared prefix is tested at its leftmost leaf. */
static void partitionCalls(Return *t,int n,int bits,int key){
    if(n==1){t->key=key;t->left=bits;return;}
    assert(bits>0);
    int h=1<<(bits-1),k=0;
    int64_t total=0,sum=0;
    for(int i=0;i<n;i++)total+=t[i].score>>5;
    for(;k+1<n;k++){
        int v=t[k].score>>5;
        /* A one bit adds a gate write. Favor a slightly heavier
           zero branch on the growing machine. */
        if(k&&(sum*2+v)*50>=total*(50+mu))break;
        sum+=v;
    }
    if(k>h)k=h;
    if(k<n-h)k=n-h;
    partitionCalls(t,k,bits-1,key);
    partitionCalls(t+k,n-k,bits-1,key+h);
}
static void rankCalls(void){
    int parent=0,branches=0;
    memset(mass,0,sizeof mass);
    for(int j=0;j<ni;j++){
        if(ir[j].kind==LAB&&fn[ir[j].x].begin)parent=ir[j].x;
        if(ir[j].kind==BACK)parent=0;
        ownerOf[j]=parent;
        /* A conditional call inherits only a share of the paths
           into its parent. Bound the discount for deep chains. */
        if(!parent)branches=0;
        else if(!mu&&ir[j].kind==REF&&branches<5)branches++;
        divisor[j]=1+branches;
    }
    for(int p=1;p<=id;p++)if(refs[p])pathCount(p);
    for(int p=1;p<=id;p++)if(refs[p]){
        Func *f=fn+p;
        Return *t=sitesOf(f);
        for(int i=0;i<refs[p];i++){
            int j=t[i].site;
            int adjacent=j&&ir[j-1].kind==CALL;
            int tail=j+1<ni&&ir[j+1].kind==WORD&&ir[j+1].x==J;
            t[i].score=32*siteCount(j)+4*adjacent-6*tail;
        }
        /* Preserve fallthroughs between adjacent calls on a fixed
           machine. The wide loader benefits from a smaller call tree. */
        int keep=!mu&&home[p];
        if(keep)for(int j=0;j<refs[p];j++)if(t[j].site+1==home[p]){
            Return v=t[0];t[0]=t[j];t[j]=v;break;
        }
        qsort(t+keep,refs[p]-keep,sizeof *t,hotFirst);
        if(!pinned[p])home[p]=t[0].site+1;
        if(f->calls==2)f->stride=0;
        if(!f->stride)partitionCalls(t,refs[p],f->width,0);
        for(int i=0;i<refs[p];i++)callRank[t[i].site]=i;
        /* A jump can skip the three address ports before a register.
           If the primary caller follows a call to the same register,
           the first return can go straight back to the cell, leaving
           the second return free to fall through into the caller. */
        int j=t[0].site,h=f->begin-7;
        if(!mu&&!header&&!dual[p]&&pinned[p]&&h>=0&&!f->stride&&j&&ir[j-1].kind==CALL&&ir[j-1].x==p&&
           ir[h].kind==LAB&&ir[h+1].kind==WORD&&ir[h+1].x==ASW-5&&
           ir[h+2].kind==LAB&&ir[h+3].kind==WORD&&ir[h+4].kind==LAB&&ir[h+5].kind==WORD){
            Return prev=t[callRank[j-1]];
            if(prev.key&((2<<prev.left)-1)){
                header=p;headerPos=h;home[p]=j+1;
            }
        }
    }
}

/* Successive calls to a pinned crazy cell can reuse the return
   address. A separate gate sends the first result back through the
   cell, then falls through to the ordinary return tests. */
static void pairAccess(void){
    dualGate=0;
    memset(dual,0,sizeof dual);
    if(!shortReturns())return;
    static int pairs[MAX];
    memset(pairs,0,sizeof pairs);memset(againMB,0,sizeof againMB);
    for(int j=1;j<ni;j++){
        int p=ir[j].x;
        if(ir[j].kind==CALL&&pinned[p]&&ir[j-1].kind==CALL&&ir[j-1].x==p&&!againMB[j-1]){
            pairs[p]++;againMB[j]=1;
        }
    }
    for(int p=1;p<=id;p++)if(pairs[p]){
        Func *f=fn+p;
        if(f->calls-pairs[p]>=2&&f->end-f->begin==4&&ir[f->begin].kind==WORD&&ir[f->begin].x==P-1){
            dualGate=1;dual[p]=1;f->calls-=pairs[p];
        }
    }
}
static int level(int p){
    Func*f=fn+p;
    if(f->bit)return f->bit+f->width;
    int b=firstReturn+dualGate;
    Item *body=extended?more:ir;
    for(int i=f->begin;i<f->end;i++)
        if(body[i].kind==CALL){int h=level(body[i].x);if(b<h)b=h;}
    f->bit=b;
    if(extended||((!groupLimit||shortReturns())&&f->calls>=3)){
        f->stride=0;
        for(int k=f->calls-1;k>0;k/=2)f->width++;
        if(shortReturns()&&f->calls>3)f->width+=1+(!mu&&f->calls>=9);
        if(!extended&&b+f->width>gateCount)tooLarge=2;
        if(b+f->width>peak)peak=b+f->width;
        if(extended&&b+f->width>EXT)error("too many nested calls");
        return b+f->width;
    }
    /* One hot return gate per group, plus a shared set of gates for
       the offset within each group. The first site in every group
       hosts its local dispatch, so the tree needs no extra jumps. */
    int width=f->calls;
    if((groupLimit&&f->calls>=groupLimit)||b+f->calls-1>gateCount){
        width=3;
        while(width*width<f->calls)width++;
    }
    f->stride=width;
    f->width=width-1+(f->calls-1)/width;
    if(b+f->width>gateCount)tooLarge=2;
    if(b+f->width>peak)peak=b+f->width;
    return b+f->width;
}
typedef struct {int first,end;} Block;
static Block blocks[80];static int nb;
static int pos;
static void block(int a,int b){
    if(nb>=60){tooLarge=1;return;}
    assert(b>a&&a>=4&&b<MEM);
    blocks[nb++]=(Block){a,b};
}
/* The last 22 periods have gate pairs in columns 60 and 64.
   A decoder block can occupy columns 70 through 57 of the next
   period. Leave three cells before it and one after it for setup. */
static int needCmp,needPorts;
static int fitFlags,flagPlan,flagTail;
enum {TAIL_LAG=11};
static int sparsePage;
static int transduce,transfer[256],toByte[256],loTable,hiTable,endTable;
/* Fold a prefix of reads and byte comparisons into a single
   indirect jump. Select two crazy masks that separate every allowed
   input. If only two words fit, rearm the common jump once before
   entering the table instead of at each destination. */
static int pickSkip,pickN,pickTarget[8],pickOffset[8],pickA,pickB,pickEnd,pickStep;
static int splitOffsets(int *x,int skip){
    for(pickStep=3;pickStep>=2;pickStep--)
    for(int a=0;a<243;a++){
        int v[8];for(int i=0;i<pickN;i++)v[i]=op(x[i],a)%243;
        for(int b=0;b<243;b++){
            int i=0;
            for(;i<pickN;i++){
                pickOffset[i]=op(v[i],b)%243;
                int j=0;while(j<i&&abs(pickOffset[i]-pickOffset[j])>=pickStep)j++;
                if(j<i)break;
            }
            if(i==pickN){
                int lo=243,hi=0;
                for(int u=0;u<i;u++){
                    if(lo>pickOffset[u])lo=pickOffset[u];
                    if(hi<pickOffset[u])hi=pickOffset[u];
                }
                if(hi-lo<=32){pickA=MEM-243+a;pickB=b;return skip;}
            }
        }
    }
    return 0;
}
static int pickFlags(void){
    int r=has[READ],skip=r+has[BEQ],x[8];
    if(!r||!has[BEQ]||!inputs||columns>8||skip>=n)return 0;
    for(int i=0;i<skip;i++)if(entry[i]||(i<r?src[i].op!=READ:
        src[i].op!=BEQ||src[i].a!=src[r-1].a||pc[src[i].c]<skip))return 0;
    pickN=0;
    for(int j=0;j<columns;j++){
        int a=inputAt(r,j);
        if(a<0||a>242)return 0;
        int i=0;while(i<pickN&&x[i]!=a)i++;
        if(i<pickN)continue;
        x[i]=a;pickN++;
        int k=r;while(k<skip&&src[k].b!=a)k++;
        pickTarget[i]=k==skip?skip:pc[src[k].c];
    }
    return splitOffsets(x,skip);
}
static int tight,scatter,hole,gapPages,seedAt,resumeHeap;
static int spaced(void){return scatter&&stage==2;}
static void emit(int x){
    if(spaced()?pos>=58996||(pos+24)%94>81:pos>=(seven?57550:gateCount>NG?56082:56553-compactGolf*CUT_BANK)){tooLarge=1;return;}
    cell(pos++,x);
}
/* A binary return tests the bits below the lowest bit set by
   this caller. The zero leaf is the fallthrough continuation. */
static void binaryTests(Func*f,int k,int base,void (*putWord)(int)){
    if(!base&&shortReturns()){
        Return *t=sitesOf(f);
        for(int b=f->width-1;b>=t[k].left;b--){
            int bit=1<<b;
            if(t[k].key&(2*bit-1))continue;
            int i=k+1;
            while(i<f->calls&&t[i].key<t[k].key+bit)i++;
            assert(i<f->calls&&t[i].key==t[k].key+bit);
            int g=gates[f->bit+b];
            putWord(g-1);putWord(-f->leaf[i]);if(!active[f->bit+b])putWord(g);
        }
        return;
    }
    for(int bit=f->width-1;bit>=0;bit--){
        int mask=1<<bit;
        if((k&(2*mask-1))||k+mask>=f->calls)continue;
        int g=gates[f->bit+bit];
        putWord(g-1);putWord(base?-base-k-mask:-f->leaf[k+mask]);putWord(g);
    }
}
static void offsetTests(Func*f,int first){
    if(!f->stride){binaryTests(f,first,0,emit);return;}
    for(int i=1;i<f->stride&&first+i<f->calls;i++){
        int g=gates[f->bit+i-1];
        emit(g-1);emit(-f->leaf[first+i]);emit(g);
    }
}
static void ret(Func*f,int fall){
    for(int i=f->stride;i&&i<f->calls;i+=f->stride){
        int g=gates[f->bit+f->stride-2+i/f->stride];
        emit(g-1);emit(-f->leaf[i]);emit(g);
    }
    offsetTests(f,0);
    if(!fall){emit(J);emit(J-1);emit(-f->leaf[0]);}
}
/* Inline functions with a single static call site before assigning bits. */
static Item orig[MAX];
static void expand(int start,int end){
    for(int j=start;j<end;j++){
        Item t=orig[j];
        if(t.kind==CALL&&fn[t.x].calls==1&&!pinned[t.x]){
            Func*f=fn+t.x;expand(f->begin,f->end);
        }else add(t.kind,t.x);
    }
}
/* For a shared subroutine, schedule the body at one call site. Other
   callers still enter it via CJ. The primary caller falls straight
   through the return tests, saving a call and a return transfer. */
static void place(int lo,int hi){
    for(int j=lo;j<hi;j++){
        if(header&&j==headerPos){j=fn[header].end;continue;}
        Item t=orig[j];
        int p=t.x;
        if(t.kind==LAB&&home[p]){j=fn[p].end;continue;}
        if(t.kind==CALL&&dual[p]){
            if(againMB[j])continue;
            if(j+1>=hi||!againMB[j+1])w(gates[firstReturn]);
        }
        if(t.kind==CALL&&home[p]==j+1){
            Func *f=fn+p;
            if(shortReturns()&&!f->stride)
                for(int bit=sitesOf(f)[0].left;bit<f->width;bit++)
                    if(active[f->bit+bit])w(gates[f->bit+bit]);
            if(!ni||ir[ni-1].kind!=CALL)w(CJ);
            mark(p);
            place(fn[p].begin,fn[p].end);
            add(FALL,p);
        }else{
            if(t.kind==CALL&&shortReturns())returnRank[ni]=callRank[j];
            add(t.kind,p);
        }
    }
}
static void linkMB(void){
    header=headerPos=0;
    int stop=ni;
    memcpy(orig,ir,sizeof ir);ni=0;
    for(int j=0;j<stop;j++){
        Item t=orig[j];
        if(t.kind==LAB&&fn[t.x].begin){
            Func*f=fn+t.x;
            if(f->calls==1&&!pinned[t.x]){j=f->end;continue;}
            f->begin=ni+1;
        }
        if(t.kind==BACK)fn[t.x].end=ni;
        expand(j,j+1);
    }

    pairAccess();
    int usedLabels=0;
    for(int j=0;j<ni;j++)if(ir[j].kind==CALL){
        int p=ir[j].x;
        if(dual[p]&&againMB[j])continue;
        level(p);
        if(tooLarge)return;
        if(!refs[p]){
            if(usedLabels+fn[p].calls>MAX)full("too many static call sites");
            fn[p].leaf=returnLabels+usedLabels;
            usedLabels+=fn[p].calls;
        }
        assert(refs[p]<fn[p].calls);
        if(shortReturns())sitesOf(&fn[p])[refs[p]].site=j;
        fn[p].leaf[refs[p]++]=fresh();
    }

    for(int j=0;j<ni;j++)if(ir[j].kind==CALL&&!pinned[ir[j].x]){
        int p=ir[j].x;
        if(!home[p]||(j&&ir[j-1].kind==CALL))home[p]=j+1;
    }
    memset(active,0,sizeof active);memset(landingOf,0,sizeof landingOf);
    if(shortReturns()){rankCalls();guardCalls();}
    stop=ni;memcpy(orig,ir,sizeof ir);ni=0;place(0,stop);
    int index[MAX]={0},tail[MAX]={0};
    /* Discard reset words for gates the linker did not use. */
    int usedGate[MEM]={0};
    for(int j=prologue;j<ni;j++)if(ir[j].kind==WORD&&ir[j].x<MEM)
        usedGate[ir[j].x]=1;
    for(int g=firstReturn;g<peak;g++)usedGate[gates[g]]=!active[g];
    pos=BASE;
    int first=pos;
    if(seven)pos+=3;
    for(int j=0;j<ni;j++){
        if(tooLarge)return;
        if(!mu&&stage!=1&&pos-first>=blockTarget && (ir[j-1].kind==BACK || (ir[j-1].kind==REF && ir[j-2].kind==WORD && (ir[j-2].x==J-1||(transduce&&ir[j-2].x==CJ-1))))){
            block(first,pos);pos=spaced()?first+94:pos+4;first=pos;
            for(int pad=0;pad<extraGap;pad++)emit(SCRATCH);
        }
        int safe=ir[j].kind==FALL||(ir[j].kind==WORD&&ir[j].x==R-1);
        if(dense&&ir[j].kind==CALL)safe=1;
        if(!mu&&stage!=1&&pos-first>(dense?blockTarget:130)&&safe){
            emit(J);emit(J-1);emit((spaced()?first+93:pos+4)+extraGap);
            block(first,pos);pos=spaced()?first+94:pos+4;first=pos;
            for(int pad=0;pad<extraGap;pad++)emit(SCRATCH);
        }
        int x=ir[j].x;Func*f=(x<MAX?fn+x:fn);
        if(j>0&&j<prologue&&x<MEM&&x!=BASE-4&&!usedGate[x]&&!usedGate[x-1])continue;
        switch(ir[j].kind){
        case WORD:
            /* A relocatable gate can occupy the unused left port.
               Only an actual access port owns the following padding. */
            if(needPorts&&x==ALEFT&&stage!=1&&records!=ROM){
                emit(x);
                block(first,pos);pos+=spanMB(x);first=pos;j+=spanMB(x);
            }else emit(x);break;
        case DATA:emit(x);break;
        case REF:emit(-x);break;
        case LAB:
            if(header&&x==header){
                for(int h=headerPos;h<headerPos+6;h+=2){
                    addr[orig[h].x]=pos;emit(orig[h+1].x);
                }
            }
            addr[x]=pos;if(f->begin&&(f->calls>1||pinned[x]))emit(CJ);break;
        case CALL:{
            int k=shortReturns()?returnRank[j]:index[x]+++(home[x]!=0);
            int key=shortReturns()?sitesOf(f)[k].key:k;
            int node=shortReturns()?!(key&((2<<sitesOf(f)[k].left)-1)):!(k&1)&&k+1<f->calls;
            int group=0,offset=0,gateEntry=0,restore=0;
            if(f->stride){group=k/f->stride;offset=k%f->stride;}
            else if(shortReturns()){
                int b=sitesOf(f)[k].left;
                for(int bit=b;bit<f->width;bit++){
                    int g=f->bit+bit;
                    if(!active[g]){if((key>>bit)&1)emit(gates[g]);}
                    else if(!((key>>bit)&1)){
                        if(gateEntry)emit(gateEntry);
                        gateEntry=gates[g];
                    }
                }
                while(b<f->width&&!((key>>b)&1))b++;
                if(b<f->width&&active[f->bit+b])restore=gates[f->bit+b];
            }else for(int bit=0;key>>bit;bit++)if((key>>bit)&1)emit(gates[f->bit+bit]);
            if(group)emit(gates[f->bit+f->stride-2+group]);
            if(offset)emit(gates[f->bit+offset-1]);
            if(gateEntry){
                emit(gateEntry-1);if(!landingOf[x])landingOf[x]=fresh();emit(-landingOf[x]);
            }else {emit(CJ-1);emit(-x);}
            int l=f->leaf[k];
            if(restore||(group&&!offset)||(!f->stride&&k&&node)){
                addr[l]=pos;
                if(restore)emit(restore);
                if(!restore||node)offsetTests(f,k);
                if(j+1<ni&&ir[j+1].kind==LAB&&home[ir[j+1].x])emit(CJ);
            }else if(j+3<ni&&ir[j+1].kind==WORD&&ir[j+1].x==J&&
               ir[j+2].kind==WORD&&ir[j+2].x==J-1&&ir[j+3].kind==REF){
                tail[l]=ir[j+3].x;j+=3;
            }else if(j+1<ni&&ir[j+1].kind==LAB&&home[ir[j+1].x])
                tail[l]=-ir[j+1].x;
            else addr[l]=pos;
            break;
        }
        case BACK:case FALL:
            if(dual[x]){
                emit(gates[firstReturn]-1);
                if(!landingOf[x])landingOf[x]=fresh();
                emit(-landingOf[x]);
            }
            if(f->calls)ret(f,ir[j].kind==FALL);else emit(STOP-1);break;
        }
    }
    if(tooLarge)return;
    if(stage!=1)block(first,pos);
    for(int p=1;p<=id;p++)if(landingOf[p])addr[landingOf[p]]=addr[p]+1;
    for(int l=1;l<=id;l++){
        if(tail[l]>0)addr[l]=addr[tail[l]];
        if(tail[l]<0)addr[l]=addr[-tail[l]]+1;
    }
    for(int j=0;j<MEM;j++)if(mem[j]<0){
        assert(addr[-mem[j]]);mem[j]=addr[-mem[j]]-1;
    }
}

static int reg[128],rd[128],clear[128],init[128],test,alloc,take,give,ins,outs[2];
static int access[3],baseU;
static int rdcell(int x){return proc(rd+x);}
static int pcell(int x){return proc(reg+x);}
static int clcell(int x){return proc(clear+x);}
static void crazy(int x){call(pcell(x));}
static void fixedWord(int x);
static void power(int x){
    if(mu&&(x==F||x==F+MEM)){power(x==F?H:0);fixedWord(x);return;}
    w(R-1);w(mu&&x==H?H+MEM:x);w(R);
}
static void muLiteral(int x,int high){
    int mask=0;
    for(int p=1;p<MEM;p*=3)if(x/p%3==0)mask+=2*p;
    if(!high&&op(H,x)==x)power(H);
    else if(high&&op(0,x)==x)power(0);
    else {
        power(H);
        if(!high)fixedWord(F-mask);
        fixedWord(mask+(high?0:MEM));
    }
    fixedWord(x+high*MEM);
}
static void get(int x){
    if(x=='N')power(H);
    else if(x=='M'&&mu)muLiteral(0,1);
    else if(x=='M')power(0);
    else call(rdcell(x));
}
/* Keep register clears off the nested return path when folding
   both instructions and call pairs. */
static void wipe(int x){power(H);crazy(x);crazy(x);}
static void clearreg(int x){
    if(mergePairs&&folding&&x==INV)wipe(x);else call(clcell(x));
}
/* The crazy operation on a word of ones swaps trits 0 and 1.
   Keep general registers in this form, heap links and U in address
   form. A register-to-address transfer takes one such swap. */
static void copyreg(int y,int x){
    if(y==x)return;
    if(mergePairs&&folding&&y==U)wipe(y);else clearreg(y);
    if(x=='N')power(0);
    else if(x=='Y'&&y!=U)call(rdcell(UNITVAL));
    else if((x==U||y==U)&&x!=HEAP)get(x);
    else {clearreg(INV);get(x);crazy(INV);}
    crazy(y);
}

enum {LEFT=1,RIGHT=2};
static void load(int dst,int side){clearreg(dst);get(side);crazy(dst);}
static void put(int side,int src){get(src);crazy(side);}
static int toU[128],fromU[128],fetch[128][3],push2,pop1;
static void move(int y,int x){
    if(y==x)return;
    if(y==U)call(proc(toU+x));
    else if(x==U)call(proc(fromU+y));
    else copyreg(y,x);
}
static void pull(int y,int side){call(proc(&fetch[y][side]));}
static void check(int y,int label){move(U,y);call(test);branch(IFN,label);}
/* A site outside every backward edge runs at most once. Assign
   its address at link time and omit the allocator and free list. */
/* The two gate pairs at 58904 and 58998 leave a gap. Even the
   last left selector at FIXED + 9*3 + 24 stays inside it. */
enum { FIXED=58911 };
static void literalA(int value);
static int assigned;
static void reserveSlot(void){
    if(!sites){call(take);return;}
    int q=FIXED+3*assigned++;
    call(take);
    if(mu)muLiteral(op(q,H),1);else literalA(op(q,H));
    call(alloc);
}
static void pair(int y,int a,int b){
    if(y=='K')call(alloc);else reserveSlot();
    if(!omitLeft&&a!='M')put(LEFT,a);
    if(!omitRight)put(RIGHT,b);
    move(y,U);
}
static void pad(int x,int y){
    for(int i=x;i<y;i++)if(!mem[i])mem[i]=PAD;
}
enum {TMP1=5,TMP2=6,ROTOR=11,T=94*300+59};
static int COMPARE;
/* A constant can be its own destination. With all accumulator trits
   one, crazy leaves a word of zeros and twos unchanged. A two in
   just the zero positions of x then makes crazy(a,x) == x. All
   embedded data remain valid on every iteration through this code. */
static void fixedWord(int x){w(P-1);add(DATA,x);w(P);}
static void literalA(int value){
    if(mu){if(value)muLiteral(value,0);else power(0);return;}
    if(value==0||value==F||value==H){power(value);return;}
    if(op(H,value)==value)power(H);
    else if(op(0,value)==value)power(0);
    else {
        int mask=0;
        for(int p=1;p<MEM;p*=3)if(value/p%3==0)mask+=2*p;
        power(H);fixedWord(mask);
        assert(op(mask,value)==value);
    }
    fixedWord(value);
}
static void outputByte(int b){
    if(mu){literalA(b);return;}
    /* Choose a fixed point with the desired low byte. */
    for(int x=b;x<MEM;x+=256)
        if(op(0,x)==x||op(H,x)==x){literalA(x);return;}
    literalA(b);
}
static void prepare(int r,int x){
    if(x==H&&(!mu||r!=TMP1)){clearreg(r);return;}
    clearreg(r);
    /* A high zero here absorbs the repeating 2 of EOF and EOL. */
    if(mu&&r==TMP1)muLiteral(op(x,H),1);
    else literalA(op(x,H));
    crazy(r);
}
/* Byte equality. Zero in all six low trits selects the equal exit.
   High trits select the comparison page. EOF has low digits 222222. */
static int comparisons[128],compareProc[128],highMask;
static void io(int output);
static void readByte(int r){clearreg(r);io(0);crazy(r);}
static void compareInput(int r,int freshInput){
    if(freshInput)readByte(r);else get(r);
    crazy(TMP1);
}
static void finishCompare(int r,int mask,int freshInput){
    if(mask<0){
        compareInput(r,freshInput);crazy(U);crazy(TMP1);crazy(U);crazy(U);
        call(test);return;
    }
    prepare(U,mask);
    compareInput(r,freshInput);power(mu?F+MEM:F);crazy(TMP1);crazy(TMP2);crazy(U);
    call(test);
}
static void share(int lo);
/* Intern repeated chunks before the compact linker assigns return bits.
   Normalize the single exit of a guarded run to a local return. Never
   share one-shot output operands or arbitrary control transfers. */
static int head[MAX],lengths[MAX],alias[MAX],join[MAX];
static void chunk(int lo){
    if(extended){share(lo);return;}
    if(!folding||ni-lo<2)return;
    unsigned h=0;
    for(int j=lo;j<ni;j++){
        Item t=ir[j];
        if(t.kind==REF&&t.x==join[lo])t.x=0;
        else if(t.kind!=CALL&&t.kind!=DATA&&t.kind!=WORD)return;
        h=31*h+8u*t.x+t.kind;
    }
    h=(h^(h>>16))%MAX;
    int first=head[h],len=ni-lo;
    if(!first){head[h]=lo;lengths[lo]=len;return;}
    if(lengths[first]!=len)return;
    for(int j=0;j<len;j++){
        Item a=ir[lo+j],b=ir[first+j];
        if(a.kind!=b.kind||(a.kind!=REF&&a.x!=b.x))return;
    }
    if(!alias[first])alias[first]=fresh();
    alias[lo]=alias[first];lengths[lo]=len;
    for(int j=lo;j<ni;j++)if(ir[j].kind==CALL)fn[ir[j].x].calls--;
}
static void factor(void){
    int stop=ni;
    memcpy(orig,ir,ni*sizeof *ir);ni=0;
    for(int j=0;j<stop;j++){
        if(alias[j]){call(alias[j]);j+=lengths[j]-1;}
        else add(orig[j].kind,orig[j].x);
    }
    for(int j=0;j<stop;j++)if(alias[j]&&!fn[alias[j]].begin){
        begin(alias[j]);
        int done=join[j]?fresh():0;
        for(int k=j;k<j+lengths[j];k++)add(orig[k].kind,orig[k].kind==REF?done:orig[k].x);
        if(done)mark(done);
        end();
    }
}
/* For carries, all trits use the same outer masks. The middle
   mask selects one digit. 100 tests for zero, 210 for two and
   the 120 and 220 combinations ignore the other digits. */
static int carryProc[128][2],digitMask[2],carryHigh;
static void equalByte(int r,int x,int lab,int span,int freshInput){
    int lo=ni;
    int a=0,b=0,c=0;
    /* For raw trits 0,1,2 use writable masks AB = 11,12,22.
       Applying A B A B B to the encoded trit gives the mismatch bit.
       In high positions 01 and 12 map both 1 and 2 to 0 and 1. */
    int trit=span<0?-span:0;
    int small=twoMask&&twoMask!=3&&span==1&&(mu||x!=F);
    for(int p=1;p<MEM;p*=3){
        if(small){
            int d=p<729?x/p%3:COMPARE/p%3;
            /* For a low 1, 02 tests the same trits as 12. For a
               high 1, 21 also accepts both byte and EOF prefixes. */
            if(twoMask==2){
                a+=p*(p<729?(int[]){1,0,2}[d]:2*d);
                b+=p*(1+(p<729&&d!=0));
            }else{
                if(p<729||d)a+=p*(1+(d==2));
                b+=p*(1+(d!=0));
            }
            c=-1;continue;
        }
        /* Reserve 728 for a leading EOF guard. Map a byte to 484
           or 485 and Unshackled EOL to 727, outside the byte table. */
        if(lookup&&p<729){
            if(x!=F){a+=p;b+=p;c+=p;}
            else {a+=2*p;c+=2*p;if(p==1||p==243)b+=2*p;}
            continue;
        }
        if(trit&&x/trit!=1&&p<729){
            a+=p*(x?2:1);b+=p*(p==trit?(x?1:0):2);continue;
        }
        if(p<span||(trit&&p<729&&p!=trit)){a+=p;b+=2*p;continue;}
        int tr=x/p%3;
        a+=p*(p>=729||tr==2?2:1);
        b+=p*(p>=729?(COMPARE/p%3==0?2:0):(tr==0?1:2));
        c+=p*(p>=729?COMPARE/p%3:1);
    }
    if(trit&&x/trit!=1){
        digitMask[x!=0]=a;carryHigh=c;
        prepare(TMP2,b);call(proc(&carryProc[r][x!=0]));
    }else if(x==F&&!mu){
        /* Two masks suffice for EOF. In the compact layout, trit 5
           separates bytes (0 or 1) from EOF (2). Ignore lower trits. */
        a=lookup?486:728;b=lookup?728:testBase?243:364;
        for(int p=729;p<MEM;p*=3){
            int digit=COMPARE/p%3;
            if(digit==0)a+=2*p;
            if(digit==2)b+=2*p;
        }
        prepare(TMP1,a);prepare(U,b);
        compareInput(r,freshInput);crazy(U);call(test);
    }else{
        prepare(TMP1,a);prepare(small?U:TMP2,b);
        if(comparisons[r]>=3&&span==1){
            highMask=c;call(proc(compareProc+r));
        }else finishCompare(r,c,freshInput);
    }
    chunk(lo);
    if(!records||records==LOOPS)branch(IFN,lab);
}
/* Each mask transforms the encoded register directly. Unchanged
   trits see four twos. At the carry boundary, 2021 increments a
   non-two and 0212 decrements a nonzero. Below it 2022 and 0222
   wrap the lower digits. No rotation depends on machine precision. */
static void adjustByte(int a,int d){
    /* Only 242 and 243 can carry into the sixth trit after the
       byte wrap guard. Their encoded words need at most two masks. */
    if(abs(d)==6){
        if(d>0){power(H);crazy(a);}
        literalA(d>0?728:242);crazy(a);return;
    }
    int p=1;
    for(int j=1;j<abs(d);j++)p*=3;
    for(int j=0;j<4;j++){
        int edge=(d>0?"2021":"0212")[j]-'0';
        int rest=(d>0?"2022":"0222")[j]-'0';
        int mask=F-(2-edge)*p-(2-rest)*((p-1)/2);
        if(mask==F)power(F);else literalA(mask);
        crazy(a);
    }
}
static void io(int output){
    int normal=output?OUTPUT:INPUT;
    int rev=output?INPUT:OUTPUT;
    int flip=0,done=0;
    if(firstOpen&&!mu){flip=fresh();done=fresh();branch(REVERSE,flip);}
    w(normal-1);w(EMPTY);w(normal);
    if(firstOpen&&!mu){jump(done);mark(flip);flag(REVERSE);w(rev-1);w(EMPTY);w(rev);mark(done);}
}
/* A word reused by a loop must be unchanged after p. Carry the
   previous accumulator through writes and choose the cheapest chain
   among all words with the requested low bytes. */
enum {FLAG_LIMIT=990};
typedef struct {int first,end,offset,stop,back,lag;} Strand;
static Strand strand[FLAG_LIMIT/8];
static int strands,runBase,runSize;
static void repeatedBytes(const Ins *bytes,int lo,int end){
    int cost[2][231],b=0;
    static unsigned char prev[FLAG_LIMIT][231];
    assert(lo>=0&&end<=FLAG_LIMIT);
    for(int i=lo;i<end;i++){
        int *cur=cost[i&1],*last=cost[1-i%2],best=i==lo?0:last[b];
        int win=0;
        for(int x=bytes[i].a,j=0;x<MEM;x+=256,j++){
            cur[j]=best+(x==0||x==H||x==F?1:op(H,x)==x||op(0,x)==x?2:3);
            prev[i][j]=b;
            if(i>lo)for(int y=bytes[i-1].a,h=0;y<MEM;y+=256,h++){
                int v=last[h]+(x!=y);
                if(v<cur[j]&&(x==y||op(y,x)==x))cur[j]=v,prev[i][j]=h;
            }
            if(cur[j]<cur[win])win=j;
        }
        b=win;
    }
    int word[FLAG_LIMIT];
    for(int i=end;i-->lo;b=prev[i][b])word[i]=bytes[i].a+256*b;
    for(int i=lo;i<end;i++){
        if(i==lo)literalA(word[i]);
        else if(word[i]!=word[i-1]){
            if(op(word[i-1],word[i])==word[i])fixedWord(word[i]);
            else literalA(word[i]);
        }
        io(1);
    }
}
/* Active gate pairs 01, 00 and 10 encode a trit. Only one
   needs a third toggle. A two carries to the next position. */
static void carryTrit(int g,int mask,int next){
    w(gates[g+1]-1);add(REF,mask);
    w(gates[g]-1);add(REF,next);flag(g+1);
}
#include "token.h"
#include "large.h"
static int start(void);
static int recordWay[4],linear,paired;
#include "inflate.h"
#include "control.h"
static int muStart(void);
/* Grow the high bank in steps of 243 slots. A negative tail selects
   the original allocator and the complete set of linker retries. */
static int mbAttempt(int tail,const int *loops,int repeated,int drain){
    if(folding||extended){memset(join,0,sizeof join);memset(head,0,sizeof head);memset(alias,0,sizeof alias);}
    int rotor=mu?fresh():0,rotated=mu?fresh():0;
    int larger=tail>=0,wide=repeated&&!has[BEQ];
    int trapDigit=wide||larger?6:5;
    BASE=stage?30096:mu?49000+muOffset:53460+(larger?3*tail:0);
    int inlineCarry=mu?tight==3:hole==6&&tight;
    int compactCarry=shortReturns()&&isHeap&&!sites;
    if(mu&&tight>=2)BASE+=(inlineCarry?16:18)*94;
    if(hole){
        BASE=(tight&&hole==7?59-tight:hole==8?66:hole*9)*729+27;
        gapPages=7-tail/243;
        /* These valid final pairs generate alternating selectors
           127 and 29424 at multiples of three after the gap. */
        resumeHeap=BASE-27+gapPages*729;
        seedAt=resumeHeap-5;
        /* Moving the gap one group earlier frees a carry. Give
           part of the gap to the loader and pull the gates down. */
        if(inlineCarry)BASE+=1280;
        else if(tight==2){BASE+=300;seedAt-=2*94;}
        while(seedAt%3!=1||(seedAt%94!=14&&seedAt%94!=15))seedAt--;
        int z=(seedAt-66)/94*94;
        J=z+60;CJ=J+4;P=z-94+82;R=z-94+59;
        INPUT=z+43;OUTPUT=z+25;
    }
    if(!mu&&!stage&&has[TRIT]&&!isHeap&&n>48)BASE-=1880;
    if(testBase)BASE=testBase;else if(compactGolf)BASE-=CUT_BANK;
    int fullLow=larger&&wide;
    int directExit=wide||larger||(sites&&mu);
    extraSlots=(larger?tail:0)+(wide?243:0)+(fullLow?243:0);
    /* At the last wide slot U+24=29181. Leave both the exit
       instructions and the scratch data beyond that selector. */
    STOP=fullLow?29275:LOW_END;
    EXIT=fullLow?29204:29200;
    exitData=fullLow?29258:29252;
    omitLeft=larger&&!firstOpen&&!has[CAR];
    omitRight=larger&&!firstOpen&&!has[CDR];
    /* Keep one retired frame in a register. Alternating pop and push
       can then skip both traversals of a free-list link. */
    assigned=0;
    int recycle=has[POP]&&!sites&&!(larger&&drain);
    int cache=has[PUSH]&&recycle&&!tight;
    static int widths[MEM];
    int *width=extended&&!vm?allocate(n,sizeof *width):widths;
    linear=records==LOOPS||records==STREAM||(fourWay&&records==2&&(ioStream()||earlyExit));
    if(records==STREAM&&isHeap&&!sites)full("stream needs static slots");
    /* The three extra gates and unpacking code pay for themselves
       only on comparison-heavy tables. */
    paired=fourWay&&records!=LOOPS&&records>=3&&has[BEQ]>64;
    firstBit=fitFlags==4||(fitFlags&&strands)?0:records==LOOPS?FLAGS:linear?COUNT+18:isHeap&&!sites?FLAGS+cache:COUNT;
    peak=firstReturn=firstBit+nflags;
    if(firstReturn>(extended?EXT:gateCount))full("too many Malbolge flags");
    needCmp=(has[BEQ]||(vm&&(has[READ]||has[SAME])))&&!pickSkip&&transduce<2;
    needPorts=stage||isHeap||has[CAR]||has[CDR]||has[SETLEFT]||has[SETRIGHT];
    probe=needPorts?3:4;
    if(!testBase)ASW=94*318+(needPorts?64:60);
    unitStart=needPorts?UNIT+22:UNIT+18;
    COMPARE=needPorts?28431:26973;
    for(int i=0;i<NG;i++)gates[i]=94*(627-i/2-(i>=48))+60+4*(i%2);
    /* The frequent rotation and I/O targets live on high pages.
       Free their slot by putting one return gate in the middle. */
    gates[46]=94*311+60;
    gates[51]=94*601+64;gates[52]=94*311+64;gates[53]=94*319+60;
    if(records)for(int j=54;j<=(records==LOOPS?65:68+3*paired);j++)gates[j]=94*((records==LOOPS?295:lift&&records==STREAM?291:587)+(j-54)/2)+60+4*(j%2);
    /* Ten more gates fit in five periods below the last ordinary pair. */
    for(int i=NG;i<gateCount;i++)gates[i]=94*(596+(i-NG)/2)+60+4*(i%2);
    if(mu&&gateFloor)memcpy(gates,orderMU,NG*sizeof *gates);
    if(compactGolf)for(int i=0;i<NG;i++)if(gates[i]>BASE)gates[i]-=CUT_BANK;
    if(testBase){
        STOP=(gateFloor?gateFloor:J)-10;
        if(twoMask){
            EXIT=ASW+94;exitData=EXIT+52;
            COMPARE=(exitData+7+728)/729*729;
            /* The shorter comparison can only generate high zeros and ones. */
            while(twoMask!=3&&COMPARE<LOW_END&&op(0,COMPARE)!=H)COMPARE+=729;
            if(COMPARE+probe+729>=LOW_END)full("no compact comparison page");
        }else COMPARE=(J+10+728)/729*729;
        if(!gateFloor)for(int i=0;i<NG;i++)
            gates[i]=(mu&&i>=42?94*(112+(i-42)/2)+60:J+94*(3+i/2-(fitFlags==4)))+4*(i%2);
    }
    if(hole){
        int last=(seedAt-66)/94;
        /* Use ten vacant two-state gates between the heap banks. */
        int middle[]={311*94+60,311*94+64,317*94+60,317*94+64,316*94+64,
                      319*94+60,315*94+60,315*94+64,316*94+60,R+5};
        for(int i=0;i<gateCount;i++){
            int pair=i/2-(i>=26?5:0);
            gates[i]=i>=16&&i<26?middle[i-16]:94*(last-2-pair)+60+4*(i%2);
        }
    }
    if(scatter>1){
        /* Move the last gates below the comparison table, preserving
           every column modulo 94. Fixed Malbolge is emitted last. */
        J=94*293+60;CJ=J+4;P=94*292+82;R=94*292+59;
        INPUT=94*293+43;OUTPUT=94*293+25;gates[47]=R+5;
        for(int i=48;i<52;i++)gates[i]=94*(294+(i-48)/2)+60+4*(i%2);
        for(int i=54;i<66;i++)gates[i]+=94;
    }
    /* The packed dictionary addresses successors by row. No
       private label is needed for each source instruction. */
    int labels0[MAX],*label=extended&&!vm?allocate(n,sizeof *label):labels0;
    if(extended)for(int i=NG;i<EXT;i++)gates[i]=94*(236+(i-NG)/2)+60+4*(i%2);
    if(records!=2)for(int i=0;i<n;i++)label[i]=local();

    test=fresh();alloc=fresh();take=fresh();give=fresh();
    ins=fresh();outs[0]=fresh();outs[1]=fresh();
    baseU=fresh();
    for(int i=0;i<3;i++)access[i]=fresh();
    init[HEAP]=HP;init['K']=init[FREE]=H;
    init[INV]=H;

    /* A register, unlike a heap slot, can be reached by several statically
       known routes. Use a single shared routine for each common action. */
    push2=fresh();pop1=fresh();
    int pending=fresh(),swend=fresh();
    int normal=fresh(),isnil=fresh(),cal=fresh();
    int afterL=fresh(),afterR=fresh();
    int close=fresh(),finish=fresh(),detect=fresh(),spec=fresh();
    /* The first character is known. With A=10, / reads '(' on the reference
       machine or prints a newline and leaves A=10 under the written
       rules. The latter path sets REVERSE and consumes '(' using <.
       Both resume after the first input in the assembly program. */
    w(J);
    if(fitFlags==4||(fitFlags&&strands))w(BASE-4);
    /* A new gate starts active. Omit resets for the six page
       carries and for each nonzero trit of the initial slot index.
       Address 129 puts the first dynamic selector just beyond the
       live return table, so the entire spent loader is usable. */
    for(int i=0;i<(extended?EXT:gateCount);i++){
        /* Stop before any unused gate name can alias the switch. */
        if(testBase&&(mu?i>=42:gates[i]>=ASW))break;
        if(mu&&isHeap&&!sites&&i>=COUNT&&i<FLAGS){
            /* Start one increment before page zero. */
            if((tight&&!compactCarry)||i>=COUNT+18||!((i-COUNT)%2))continue;
        }else if(records!=LOOPS&&isHeap&&!sites&&i>=PAGE&&i<TRAP)continue;
        if(!mu&&records!=LOOPS&&isHeap&&!sites&&i>=COUNT&&i<PAGE){
            int digit=HP/3;
            for(int j=0;j<(i-COUNT)/2;j++)digit/=3;
            int odd=(i-COUNT)%2;
            if(compactCarry&&i<COUNT+10){
                if(digit%3==(odd?0:2))continue;
            }else if((digit%3==2-odd)^(tight&&odd))continue;
        }
        /* Invert user flags and the second gate of each digit so
           their test can consume the transition without a reset. */
        if((!records||tight)&&i>=firstBit&&i<firstReturn)continue;
        w(i==FIRST?BASE-4:gates[i]);
    }
    /* Reserve cleared flags after the user and heap flags. */
    int bands=mu&&extended&&isHeap&&!sites&&firstReturn+10<=EXT;
    int bandBase=firstReturn;
    if(bands)peak=firstReturn+=10;
    prologue=ni;
    if(records)for(int j=54;j<=(records==LOOPS?65:68+3*paired);j++)flag(j);
    if(firstOpen&&!mu){
    clearreg(10);literalA(10);
    w(INPUT-1);w(EMPTY);w(INPUT);crazy(10);jump(baseU);
    mark(spec);w(INJ);w(INPORT);flag(FIRST);flag(REVERSE);
    w(OUTPUT-1);w(EMPTY);w(OUTPUT);jump(label[1]);
    mark(detect);w(INJ);w(INPORT);branch(FIRST,label[1]);jump(finish);
    }
    int checks=0;
    if(records==LOOPS)loopInit();else if(records)controlInit();
    for(int i=pickSkip;i<n;i++)if(src[i].op==BEQ){
        Ins x=src[i];
        int k=records?1:byteSpan(i);
        width[i]=k;checks++;
        if(k==1&&x.b!=F)comparisons[x.a]++;
        i+=k-1;
    }
    /* The wide linker can call a closed loop as one procedure.
       Exclude one-shot operands and comparisons fused across labels. */
    int *lastOp=NULL,*which=NULL,group[64]={0},body=0,loOp=0,hiOp=0,firstLab=0,afterLab=0;
    if(extended&&!vm&&n>=1024&&has[JMP]>=32&&!firstOpen&&!has[OUT]&&!has[PENDING]){
        lastOp=allocate(n,3*sizeof *lastOp);which=lastOp+n;
        for(int i=0;i<n;i++){
            int k=i;
            if(entry[i])while(k-i<10&&adjacent(k))k++;
            lastOp[i]=k;which[i]=-1;
        }
        localLoops(lastOp,which,which+n,1);
    }
    /* U survives a read and a nil test. Follow it along straight paths. */
    /* Leave a shared carry chain in its only destination register. */
    int steps[2]={0},freq[2]={0},dest[2]={0};
    for(int i=0;i<n;i++)if(src[i].op==ADJ&&abs(src[i].c)==1){
        int s=src[i].c>0;
        if(!freq[s]++)dest[s]=src[i].a;
        else if(dest[s]!=src[i].a)dest[s]=122;
    }
    int owner=0,fuse=0,fused=0,run=0,until=-1,rowStart=0;
    int page=0;
    /* The low six trits pass through four swaps unchanged. Above
       them, 0 then 2 collapses both byte and EOF prefixes to 2.
       Two more masks select the table page. The two j instructions
       at ASW and ASW+4 read the pointer and the matching entry. */
    if(transduce){
        page=((ASW+15+728)/729)*729;
        int a=364,b=364,again=fresh(),out=fresh();
        endTable=fresh();
        for(int p=729;p<MEM;p*=3){
            int d=page/p%3;
            if(!d)a+=2*p;
            if(d==2)b+=2*p;
        }
        if(transduce>1){
            jump(again);mark(label[0]);port(ASW);
        }
        mark(again);
        int l=mu?6:5,r=mu?5:6;
        prepare(l,364);prepare(r,F-364);
        prepare(7,a);prepare(U,b);
        io(0);crazy(l);crazy(r);crazy(7);crazy(U);
        if(!mu)power(0);
        jump(access[0]);
        if(transduce>1){
            /* The last arm is the default. Fill backwards so the
               first test wins even for repeated byte values. */
            for(int i=0;i<256;i++)toByte[i]=label[transduce];
            endTable=label[transduce];
            for(int i=transduce-1;i>0;i--){
                int x=src[i].b,k=label[pc[src[i].c]];
                if(x==F)endTable=k;else toByte[x]=k;
            }
            /* When every omitted arm stops, only the live intervals
               need their own operands in the loader. */
            if(!mu){
                sparsePage=page+4;
                int used[256]={0};
                for(InputRow *r=inputs;r;r=r->prev)for(int k=0;k<columns;k++){
                    int x=r->val[k];
                    if(x!=F)used[(unsigned char)x]=1;
                }
                for(int i=0;i<256;i++)if(!used[i])toByte[i]=0;
            }else if(src[transduce].op==HALT&&endTable==label[transduce]&&toByte[10]==endTable){
                sparsePage=page+4;
                for(int i=0;i<256;i++)if(toByte[i]==endTable)toByte[i]=0;
            }
            if(!entry[transduce])mark(label[transduce]);
        }else{
            int dest[256]={0};
            for(int i=loTable;i<=hiTable;i++){
                int y=transfer[i];
                if(y<0)continue;
                if(!dest[y]){
                    dest[y]=fresh();mark(dest[y]);
                    int x=y;
                    while(x<MEM&&op(0,x)!=x)x+=256;
                    if(x>=MEM)outputByte(y);else fixedWord(x);
                    w(CJ-1);add(REF,out);
                }
                toByte[i]=dest[y];
            }
            mark(out);w(CJ);io(1);port(ASW);jump(again);
            mark(endTable);w(STOP-1);
        }
    }
    if(pickSkip){
        page=fitFlags==1?0:((ASW+10+242)/243)*243;
        /* Fit the selector between gates when the following
           cells are needed for single-use output code. */
        if(strands&&fitFlags!=1){
            int lo=243,hi=0;
            for(int k=0;k<pickN;k++){
                if(lo>pickOffset[k])lo=pickOffset[k];
                if(hi<pickOffset[k])hi=pickOffset[k];
            }
            for(int q=page-243;q+lo>J+2*94+6;q-=243){
                int ok=1;
                for(int i=0;i<peak;i++)if(q+lo-3<=gates[i]+1&&q+hi+4>=gates[i]-1)ok=0;
                if(ok){page=q;break;}
            }
            int base=page+hi+5;
            if(base<gates[peak-1]+2)base=gates[peak-1]+2;
            runBase=(base+93)/94*94;
            if(runBase+runSize>LOW_END)full("literal overflow");
        }
        if(page+243>=LOW_END)full("selector does not fit");
        for(int i=0;i<has[READ];i++)io(0);
        /* Only the second mask is read back. The temporary j
           revisits its mutated operand once, then enters the table. */
        fixedWord(pickA);
        int start=fresh(),again=fresh();
        jump(start);
        mark(again);if(pickStep==2)w(J);w(J+2*94-3);w(EMPTY);
        mark(start);fixedWord(op(F,page)+pickB);jump(again);
        if(!entry[pickSkip])mark(label[pickSkip]);
    }
    /* Flag tests preserve the accumulator. With a common successor,
       load a fixed point of crazy(0,x) at each leaf, then share the
       write and restore zero before visiting another leaf. */
    int part=0,frequent=-1,send=0;
    if(golf&&fitFlags&&(pickSkip||transduce>1)&&has[OUT]>12){
        int freq[FLAG_LIMIT]={0};
        for(int i=pickSkip;i+1<n;i++)if(src[i].op==OUT&&!entry[i+1]&&src[i+1].op==JMP){
            int k=pc[src[i+1].a];
            if(++freq[k]>(strands?5:has[OUT]/2))frequent=k;
        }
        if(frequent>=0)send=fresh();
    }
    if(vm)vbuild();else for(int i=transduce>1?transduce:pickSkip;transduce!=1&&i<n;i++){
        if(lastOp&&!body&&which[i]>=0){
            int *r=&group[which[i]];
            cut();mark(label[i]);
            if(*r){call(*r);i=lastOp[i];continue;}
            body=*r=fresh();call(body);loOp=i;hiOp=lastOp[i];
            /* Back edges stay inside the procedure. The one exit returns. */
            firstLab=label[i];afterLab=label[hiOp+1];jump(afterLab);
            begin(body);label[i]=local();label[hiOp+1]=local();
        }
        if(records==LOOPS){
            if(i==lead){mark(label[i]);enterTape();}
            if(i>=lead&&region[i]){
                mark(opLabel[region[i]-1]);
                branch(SEARCH,region[i]-1==OPEN?skipOpen:scan);
                if(cursor[0]&&src[i].op!=HALT){
                    int w=walkOp[region[i]-1];
                    if(w==2){int done=fresh();branch(63,done);mark(done);}
                    else call(w?writeBack:refresh);
                }
            }
            if(i!=lead&&entry[i])mark(label[i]);
        }else if(records&&i>until){
            if(!record[i])continue;
            until=region[i];rowStart=i;mark(opLabel[rowOp[stIndex[i]]]);
        }
        cut();
        if(!records&&(entry[i]||(firstOpen&&i==1)))mark(label[i]);
        if(send&&!strands)for(int j=0;j<pickN;j++)if(pickTarget[j]==i)power(0);
        int lo=ni,same=(records==LOOPS&&i>=lead&&region[i])||records==1||entry[i]||(records&&rowStart==i)?0:owner;
        owner=0;
        Ins t=src[i];int a=t.a,b=t.b;
        /* I/O, literals and flag operations leave the address register
           untouched. Carry the proof of equality up to the next join
           or a write that changes one of the two values. */
        switch(t.op){
        case OUT:case WRITE:case IN:case FLIP:case BUMP:case JBIT:
            owner=same;break;
        case READ:case LIT:case MOV:
            if(a!=same)owner=same;
            break;
        }
        if(!records&&folding&&i>until&&t.op==PAIR&&lo<MAX){
            int k=joinEnd(i);
            if(k>=0){run=lo;until=k-1;join[lo]=label[pc[src[k].a]];}
        }
        switch(t.op){
        case MOV:
            /* A preceding access may already have the source in U. */
            move(a,same==b?U:b);
            if(same==b)owner=a;
            break;
        case CAR:case CDR:
            if(same!=b)move(U,b);
            pull(a,t.op==CAR?LEFT:RIGHT);if(a!=b)owner=b;break;
        case PAIR:pair(a,b,t.c);owner=a;break;
        case SWAP:
            if(same!='K')move(U,'K');
            pull(a,LEFT);clearreg(LEFT);put(LEFT,b);owner='K';break;
        case PENDING:{
            if(same!=a)move(U,a);
            call(test);
            int next=local();
            if(src[i+1].op==TEST&&src[i+1].a==a&&!entry[i+1]){
                branch(SIDE,label[pc[b]]);mark(label[++i]);branch(IFN,label[pc[src[i].b]]);
            }else{
                branch(IFN,next);mark(next);branch(SIDE,label[pc[b]]);
            }
            owner=a;break;
        }
        case SETLEFT:case SETRIGHT:{
            int side=t.op==SETLEFT?LEFT:RIGHT;
            if(same!=a)move(U,a);
            if(side==RIGHT||a!='K'||!has[PENDING])clearreg(side);
            put(side,b);owner=a;break;
        }
        case TEST:
            if(same!=a)move(U,a);
            call(test);
            if(!records)branch(IFN,label[pc[b]]);
            else if(i<until)branch(IFN,directRow);
            owner=a;break;
        case IN:call(ins);if(!records)branch(IFN,label[pc[a]]);break;
        case OUT:{
            int shared=send&&i+1<n&&!entry[i+1]&&src[i+1].op==JMP&&pc[src[i+1].a]==frequent;
            if(fitFlags&&part<strands&&i==strand[part].first){
                Strand *p=strand+part++;
                int start=(fitFlags==1?94:runBase)+p->offset;
                power(0);w(start+p->lag-2);w(start-1);
                i=p->end-1;
                if(p->back)mark(p->back=fresh());
            }else if(send&&(!strands||shared)){
                if(strands)power(0);
                int y=a;
                while(y<MEM&&op(0,y)!=y)y+=256;
                if(y<MEM&&shared){
                    w(P-1);add(DATA,y);w(CJ-1);add(REF,send);i++;
                }else{
                    if(y<MEM)fixedWord(y);else outputByte(a);
                    io(1);power(0);
                }
            }else if(flagTail&&i==flagTail){
                int base=gates[peak-1]+2;
                power(0);w(base+TAIL_LAG-2);w(base-1);
                i=n-1;
            }else if(tight&&compactGolf&&loops[i]){
                int first=i;
                while(i+1<n&&src[i+1].op==OUT&&!entry[i+1])i++;
                repeatedBytes(src,first,i+1);
            }
            else if(pooled){six(H+364);io(1);}
            else if(!records&&!firstOpen&&!entry[i]&&i&&src[i-1].op==OUT&&src[i-1].a==a)
                io(1);
            else if(!firstOpen&&!loops[i]&&!stage){
                w(R-1);add(DATA,mu?3*a:ROTBYTE+a);w(R);io(1);
            }else if(a==40||a==41)call(outs[a==')']);
            else {if(firstOpen||mu)literalA(a);else outputByte(a);io(1);}
            break;
        }
        case FLIP:flag(firstBit+a-1);break;
        case BUMP:case JBIT:{
            int g=firstBit+a-1,l=local();
            if(!records||tight){
                /* A fresh gate jumps on zero. Bump consumes the
                   toggle. For a test, flip first so the jump sees
                   a one and restores the original state itself. */
                if(t.op==JBIT)flag(g);
                w(gates[g]-1);add(REF,label[pc[b]]);
            }else if(t.op==BUMP){
                branch(g,l);flag(g);
                if(records)flag(IFN);else jump(label[pc[b]]);
                mark(l);
            }else{
                int done=local();
                branch(g,l);jump(done);
                mark(l);flag(g);if(records)flag(IFN);else jump(label[pc[b]]);mark(done);
            }
            break;
        }
        case READ:
            /* Prepare the masks before the read so its encoded
               result goes straight into an unshared comparison. */
            fuse=!records&&!extended&&(mu||loops[i]||lookup)&&i+1<n&&!entry[i+1]&&
                 src[i+1].op==BEQ&&src[i+1].a==a&&comparisons[a]<3;
            if(mu&&(has[TRIT]||has[SAME])){
                int eol=local(),ready=local();
                fuse=0;readByte(a);equalByte(a,F-1,eol,1,0);jump(ready);
                mark(eol);clearreg(a);literalA(10);crazy(a);mark(ready);
            }else if(fuse)fused=1;else readByte(a);
            break;
        case WRITE:
            if(records||!i||entry[i]||src[i-1].op!=WRITE||src[i-1].a!=a){
                clearreg(INV);get(a);crazy(INV);
            }
            io(1);break;
        case LIT:
            clearreg(a);
            if(records&&records!=2&&rowStart==i)six(b==F?F:H+364);
            else literalA(b);
            crazy(a);break;
        case SAME:{
            /* For encoded trits x and y, (2 x) ((2 (y x)) 1)
               is 2 exactly on the diagonal. The last two masks
               map 2 to zero and supply the comparison page. */
            int left=728,right=364;
            for(int p=729;p<MEM;p*=3){
                int d=COMPARE/p%3;
                if(!d)left+=2*p;
                if(d==2)right+=2*p;
            }
            prepare(TMP2,left);prepare(U,right);
            move(123,a);move(124,a);clearreg(125);
            get(b);crazy(124);power(F);crazy(124);crazy(125);
            power(F);crazy(123);crazy(125);crazy(TMP2);crazy(U);
            call(test);branch(IFN,label[pc[t.c]]);break;
        }
        case TRIT:{
            /* The carry test through the final adjustment is one
               closed region. Keep its wrap guard at the caller, which
               may already have merged it with a preceding zero test. */
            if(i+15<n&&src[i+1].op==ADJ&&abs(src[i+1].c)==1&&freq[b!=0]>1){
                int r=dest[b!=0];
                move(r,a);call(proc(&steps[b!=0]));move(a,r);i+=15;
                break;
            }
            int p=1;
            for(int j=0;j<b/3;j++)p*=3;
            equalByte(a,p*(b%3),label[pc[t.c]],-p,0);
            break;
        }
        case ADJ:adjustByte(a,t.c);break;
        case BEQ:
            if(records&&records!=2&&records!=LOOPS&&!(records==STREAM&&i==guardEnd)){rowCompare(a);break;}
            equalByte(a,b,records==2?0:records==LOOPS&&i==testEnd?scan:label[pc[t.c]],width[i],fuse);fuse=0;
            if(earlyExit)branch(IFN,pc[t.c]==firstAction?beginOp:opLabel[rowOp[stIndex[earlyExit]]]);
            /* Unshackled reads a line ending as ...21. */
            if(mu&&!lookup&&b<=10&&b+width[i]>10)equalByte(a,F-1,label[pc[t.c]],1,0);
            i+=width[i]-1;break;
        case PUSH:reserveSlot();if(a!='M')put(LEFT,a);call(push2);owner='K';break;
        case POP:if(same!='K')move(U,'K');pull(a,LEFT);call(pop1);break;
        case JMP:jump(records==LOOPS&&i>=lead&&pc[a]==i?beginOp:label[pc[a]]);break;
        case HALT:w(STOP-1);break;
        }
        if(records==LOOPS){
            if(t.op!=BEQ)chunk(lo);
            if(i>=lead&&i+1<n&&region[i+1]&&t.op!=JMP&&t.op!=HALT)jump(beginOp);
            if(i==n-1&&t.op!=HALT&&t.op!=JMP)jump(beginOp);
            continue;
        }
        if(records){
            if((records==2||records==STREAM)&&t.op!=BEQ)chunk(lo);
            if(i==until)rowExit(rowStart);
            continue;
        }
        if(body&&i==hiOp){
            mark(label[i+1]);last=body;end();body=0;
            label[loOp]=firstLab;label[i+1]=afterLab;
        }
        if(i==until)chunk(run);
        else if(i>until&&t.op!=BEQ&&(t.op!=OUT||loops[i]))chunk(lo);
    }
    if(send){mark(send);w(CJ);w(P);io(1);if(!strands)power(0);jump(label[frequent]);}
    free(lastOp);
    if(folding)factor();
    if(records)controlEnd();
    for(int s=0;s<2;s++)if(steps[s]){
        cut();begin(steps[s]);
        int done=local();
        for(int i=0,p=1;i<6;i++,p*=3){
            int next=local();
            if(i<5)equalByte(dest[s],s?2*p:0,next,-p,0);
            adjustByte(dest[s],s?i+1:-i-1);jump(done);mark(next);
        }
        mark(done);end();
    }
    for(int i=0;i<128;i++)for(int s=0;s<2;s++)if(carryProc[i][s]){
        cut();begin(carryProc[i][s]);prepare(TMP1,digitMask[s]);
        finishCompare(i,carryHigh,0);end();
    }
    for(int i=0;i<128;i++)if(compareProc[i]){
        cut();begin(compareProc[i]);finishCompare(i,highMask,0);end();
    }
    /* Popped frames enter the free list. Both cons and push draw from it. */
    if(has[PUSH]){begin(push2);put(RIGHT,'K');move('K',U);end();}
    if(has[POP]){
        begin(pop1);
        /* Use the longer one-read pop for marked tree readers.
           The link is dead. F swaps 1/2 and H on the right swaps
           0/1, so five alternating swaps give the required 0/1. */
        if(wide&&firstOpen&&has[PENDING]){
            clearreg(INV);clearreg('K');power(F);crazy(RIGHT);
            crazy(INV);power(F);crazy(INV);
            crazy('K');power(F);crazy('K');
        }else load('K',RIGHT);
        if(recycle)call(give);
        end();
    }
    if(sites){
        begin(take);clearreg(U);end();
        begin(alloc);crazy(U);clearreg(LEFT);clearreg(RIGHT);end();
    }else if(fn[take].calls){
    begin(take);
    if(recycle){
    int useNew=fresh(),cached=fresh(),clean=fresh(),takeEnd=fresh();
    if(cache)branch(FLAGS,cached);
    check(FREE,useNew);load(FREE,RIGHT);
    if(cache){jump(clean);mark(cached);move(U,SPARE);mark(clean);}
    clearreg(LEFT);clearreg(RIGHT);jump(takeEnd);
    mark(useNew);call(alloc);mark(takeEnd);
    }else call(alloc);
    end();}
    if(recycle){
        begin(give);
        int spill=fresh(),finishPop=fresh();
        if(cache){
            branch(FLAGS,spill);flag(FLAGS);move(SPARE,U);jump(finishPop);
            mark(spill);flag(FLAGS);
        }
        clearreg(RIGHT);put(RIGHT,FREE);move(FREE,U);
        mark(finishPop);end();
    }
    /* Seven ternary digits select the carry mask for a stride of three.
       Every 2187 slots the page flags select a larger carry, bridge
       the live code at the middle of memory, or stop on exhaustion. */
    if(records==LOOPS){
        begin(alloc);
        clearreg(U);clearreg(INV);get(PCREG);crazy(INV);crazy(U);
        call(advancePC);clearreg(LEFT);clearreg(RIGHT);end();
    }else if(!sites&&fn[alloc].calls){
    cut();begin(alloc);
    if(!mu)move(U,HEAP);
    int allocated=fresh(),inc[9],mask[9],bridge=fresh();
    int edge=fresh(),partial=fresh(),extend=fresh();
    power(F);crazy(HEAP);
    /* Gate tests preserve A. All nine carries can share one prefix.
       A pivot trit of two leaves the literal mask unchanged. */
    if(inlineCarry)power(H);else if(!mu)power(F);
    for(int i=0,p=3;i<9;i++,p*=3){
        inc[i]=fresh();mask[i]=14+i;
        if(!mu&&!inlineCarry)init[mask[i]]=op(F,F-2*p-(p-3)/2);
    }
    for(int i=0;i<(mu?9:7);i++){
        if(!mu&&i==trapDigit)branch(TRAP,partial);
        int next=fresh(),second=fresh();
        /* The five low positions are below all page traps. */
        if(compactCarry&&(mu||i<5))carryTrit(COUNT+2*i,inc[i],next);
        else{
            branch(COUNT+2*i,next);
            if(tight){w(gates[COUNT+2*i+1]-1);add(REF,inc[i]);}
            else {branch(COUNT+2*i+1,second);flag(COUNT+2*i+1);jump(inc[i]);mark(second);}
            flag(COUNT+2*i);
        }
        jump(inc[i]);
        mark(next);
    }
    if(mu){
        /* In a fixed-width interpreter a single rotating high 2
           repeats after four pages. Use seven different patterns,
           each with a 2 in the units trit and a 0 next to it.
           The initial rotations move every nonzero digit above
           the ten address trits. The next two visits just shift
           the pattern. All 21 page markers differ at width 18 and start
           above the 20 MB source.
           A growing width still introduces fresh high positions. */
        int spin=fresh();
        for(int i=COUNT+18;i<COUNT+20;i++){
            int carry=fresh();
            branch(i,carry);flag(i);
            if(bands&&i==COUNT+19)flag(COUNT+18);
            jump(spin);mark(carry);
        }
        clearreg(ROTOR);
        if(bands){
            /* Skip ternary 2202, which selects code page two. */
            for(int j=0;j<7;j++){
                int next=fresh(),seed=2,skip=0,pattern=j+(j>=3);
                if(j<6)branch(bandBase+j,next);
                if(j<6)flag(bandBase+j);
                else for(int k=0;k<6;k++)flag(bandBase+k);
                for(int k=0,p=18;k<3;k++,p*=3)
                    if(pattern>>k&1){seed+=p;skip=k+2;}
                muLiteral(op(seed,H),1);crazy(ROTOR);
                for(int k=0;k<skip;k++)flag(bandBase+6+k);
                jump(spin);
                if(j<6){mark(next);flag(bandBase+j);}
            }
        }else{muLiteral(op(2,H),1);crazy(ROTOR);}
        mark(spin);
        clearreg(INV);clearreg(HEAP);
        flag(REVERSE);jump(rotor);
        mark(rotated);w(T);w(P);
        if(bands)for(int k=0;k<4;k++)branch(bandBase+6+k,spin);
        crazy(INV);crazy(HEAP);
        /* Offset the page by one so that U+3 and U+24 reach the
           two return glyphs of the repeating six-cell fill. */
        power(H);fixedWord(2);fixedWord(MEM+F-2);crazy(HEAP);
        jump(allocated);
    }else{
    branch(PAGE+5,inc[7]);branch(PAGE,inc[7]);branch(PAGE+1,inc[8]);branch(PAGE+2,edge);
    int skip=0,pre=0;
    if(hole){
        skip=fresh();
        if(tight&&hole==7){
            /* After six pages, allocate one 2187-cell group and
               optionally 729 more cells before skipping the thread. */
            int enter=fresh();pre=fresh();
            branch(PAGE+3,inc[7]);branch(PAGE+4,enter);
            flag(PAGE+5);flag(PAGE+1);flag(TRAP);jump(inc[7]);
            mark(enter);if(tight==1)flag(PAGE);flag(TRAP);jump(inc[8]);
            if(tight==1){mark(pre);flag(TRAP);flag(COUNT+10);jump(inc[6]);}
            mark(skip);
            if(gapPages>5)flag(COUNT+(tight==2||gapPages==6?11:10));
        }else{
            branch(PAGE+3,hole==5?skip:inc[7]);branch(PAGE+4,hole==6?skip:inc[8]);
            if(hole!=8)branch(FIRST,inc[7]);
            flag(PAGE+5);flag(PAGE+1);flag(TRAP);jump(inc[7]);
            mark(skip);
            if(hole==8){flag(TRAP);flag(PAGE);}
            else flag(COUNT+(gapPages==5?13:12));
            if(gapPages%3)flag(COUNT+(gapPages%3==1?11:10));
        }
        power(H);crazy(HEAP);crazy(HEAP);literalA(op(resumeHeap,H));crazy(HEAP);
        jump(allocated);
    }else{
        if(!records||tableFloor>TABLE_PAGE)branch(PAGE+3,inc[8]);
        if(records)exhausted();
        else branch(PAGE+4,inc[7]);
        /* Preset the 243s digit to 2, 1 or 0 at the high edge. At the
           low edge allow 486 slots with comparisons, 972 without them. */
        if((wide||larger)&&tail<486)flag(COUNT+(tail==243?11:10));
    }
    if(larger&&!wide){
        int lastEdge=fresh();jump(lastEdge);
        mark(edge);flag(COUNT+11);mark(lastEdge);
    }else mark(edge);
    flag(TRAP);jump(inc[7]);
    mark(partial);
    /* Both the original 486-slot and extended 972-slot tails
       cross the trap twice. The other layouts cross it only once. */
    int twoTraps=fullLow||(!larger&&!wide);
    if(twoTraps)branch(PAGE+3,extend);
    branch(PAGE+3+twoTraps,bridge);
    if(hole){
        int last1=fresh(),last2=fresh();
        /* Page seven can hold another 729 slots before the gap.
           In all layouts stop one 243-slot group before wrap. */
        if(tight&&hole==7){if(tight==1)branch(PAGE,pre);branch(FIRST,skip);branch(PAGE+5,last1);}
        else {branch(PAGE+5,hole==8?skip:last1);if(hole==8)branch(PAGE,last1);}
        branch(PAGE+1,last2);exhausted();
        mark(last2);flag(COUNT+11);
        mark(last1);flag(TRAP);jump(inc[6]);
    }else exhausted();
    if(twoTraps){
        mark(extend);flag(TRAP);
        if(wide){flag(COUNT+10);flag(COUNT+13);jump(inc[6]);}
        else {flag(COUNT+11);jump(inc[5]);}
    }
    /* The expansion stream is dead once control reaches the program.
       Resume allocation at the first free 243-slot boundary. The
       row interpreter stops when it reaches the first reserved table page. */
    mark(bridge);
    if(stage){
        int chunk=(upper-FIRST_PAGE)/729;
        if(chunk%3)flag(COUNT+(chunk%3==1?11:10));
        /* Each ternary digit has separate gates for 1 and 2.
           Only a full low bank leaves the high digit at 1. */
        if(fullLow!=(chunk/3==1))flag(COUNT+13);
        if(chunk>=6)flag(COUNT+12);
    }else{
        flag(COUNT+6);
        if(compactCarry)flag(COUNT+7);
        flag(COUNT+10);
        if(!larger&&!wide)flag(COUNT+11);
        if(!fullLow)flag(COUNT+13);
        if(!hole)flag(PAGE);
    }
    if(!records||tableFloor>TABLE_PAGE)flag(PAGE+3);
    if(!records&&twoTraps)flag(PAGE+4);
    power(H);crazy(HEAP);crazy(HEAP);literalA(op(upper,H));crazy(HEAP);
    jump(allocated);
    }
    int mergeCarry=compactCarry&&(mu||inlineCarry);
    int mergeAt=mergeCarry?fresh():0;
    for(int i=0,p=3;i<9;i++,p*=3){
        mark(inc[i]);
        if(mu||inlineCarry){
            if(!inlineCarry)power(H);
            if(mu||i||!compactCarry)fixedWord(2*p);
            fixedWord((mu?MEM:0)+F-2*p-(p-3)/2);
            if(mergeCarry){
                if(i<8)jump(mergeAt);
                continue;
            }
            crazy(HEAP);
        }else {crazy(mask[i]);crazy(HEAP);power(F);crazy(mask[i]);}
        jump(allocated);
    }
    if(mergeCarry){mark(mergeAt);crazy(HEAP);}
    mark(allocated);
    if(mu)move(U,HEAP);
    /* Fresh Unshackled cells at U+2 contain only zeros and ones.
       At U+22 the only twos are in places 3 and 27. Either parity
       clears to all ones in a single field access. Recycled slots
       above still need the general clear. */
    if(!omitLeft||isStack){
        if(mu){power(H);fixedWord(60);crazy(LEFT);}else clearreg(LEFT);
    }
    if(!omitRight||isStack){
        if(mu){power(0);crazy(RIGHT);}else clearreg(RIGHT);
    }
    end();
    }
    for(int i=0;i<128;i++){
        cut();if(toU[i]){begin(toU[i]);copyreg(U,i);end();}
        if(fromU[i]){begin(fromU[i]);copyreg(i,U);end();}
        for(int s=1;s<=2;s++)if(fetch[i][s]){begin(fetch[i][s]);load(i,s);end();}
    }

    /* Fields at U+2 and U+22 cannot touch selectors at U+3 and
       U+24. Each class occupies a different residue modulo three.
       Without field access every call is a test. Try the merged
       exits first, then separate them if the loader cannot fit. */
    if(needPorts||ptrTest){
    cut();begin(test);if(needPorts)flag(PROBE);jump(access[0]);
    if(!needPorts&&!has[PENDING]&&tail!=-2){
        mark(isnil);flag(IFN);mark(pending);mark(normal);
    }else{
        if(!larger){mark(isnil);flag(IFN);jump(cal);}
        mark(pending);flag(SIDE);jump(cal);
        if(larger){mark(isnil);flag(IFN);}
        if(!directExit){
            mark(normal);
            if(needPorts){branch(PROBE,swend);branch(SIDE,afterR);jump(afterL);}
        }
        mark(cal);if(needPorts)flag(PROBE);
    }
    mark(swend);port(ASW);end();

    if(needPorts){
    begin(pcell(LEFT));jump(access[LEFT]);
    if(directExit){mark(normal);branch(PROBE,swend);branch(SIDE,afterR);}
    mark(afterL);port(ALEFT);end();
    begin(pcell(RIGHT));flag(SIDE);jump(access[RIGHT]);
    mark(afterR);port(ARIGHT);end();

    }
    }
    if(has[IN]){
    begin(ins);
    clearreg(10);
    io(0);crazy(10);
    jump(baseU);
    if(!firstOpen||mu){mark(detect);w(INJ);w(INPORT);jump(finish);}
    mark(close);w(INJ);w(INPORT);flag(IFN);mark(finish);end();
    }
    for(int i=0;i<2;i++)if(fn[outs[i]].calls){
        begin(outs[i]);literalA(40+i);io(1);end();
    }
    for(int i=0;i<128;i++)if(rd[i]){
        cut();begin(rd[i]);
        /* Y is immutable. Emit its address or its register encoding directly. */
        /* Reads restore the natural prefix on address registers. */
        if(mu&&i=='Y')muLiteral(op(UNIT,H),1);
        else if(i=='Y'||i==UNITVAL)literalA(i=='Y'?op(UNIT,H):UNIT);
        else {power(F);crazy(i);power(mu&&(i==HEAP||i==U)?F+MEM:F);crazy(i);}
        end();
    }
    /* Crazy(H,x) maps every trit to 0 or 2. A self-operation then
       maps both to 1, clearing a register in two crazy operations. */

    for(int i=0;i<128;i++)if(clear[i]){
        cut();begin(clear[i]);wipe(i);end();
    }
    /* The compressed reader needs the selector labels even in
       scalar programs without an explicit pointer operation. */
    if(needPorts&&!reg[U])pcell(U);
    int pointer=0,input=0;
    for(int i=3;i<128;i++)if(reg[i]&&(!vm||i!=VPC)&&(!records||i!=PCREG)){
        cut();int lab=fresh();
        if(i==U)pointer=lab;
        if(i==10)input=lab;
        if(i==U){
            mark(access[0]);w(ASW-5);mark(access[RIGHT]);w(needPorts?ARIGHT-4:EMPTY);
            mark(access[LEFT]);w(needPorts?ALEFT-3:EMPTY);
        }
        if(i==10){mark(baseU);w(INPORT-3);}
        if(mu&&i==ROTOR){mark(rotor);w(T-3);pinned[reg[i]]=1;}
        begin(reg[i]);w(P-1);mark(lab);w(init[i]?init[i]:EMPTY);w(P);
        if(mu&&i==ROTOR)branch(REVERSE,rotated);
        end();
    }

    if(records==LOOPS||mergePairs)pairCalls();
    if(pointer)pinned[reg[U]]=1;
    if(input)pinned[reg[10]]=1;
    if(extended&&!vm){free(width);free(label);}
    /* Preserve the unlinked native operations. Changes to gate sharing
       or block boundaries move absolute operands as well as return
       addresses. Relink from this state for every attempt. */
    static Item saved[MAX];
    static struct {int begin,end,calls;} def[MAX];
    int labels=id,count=ni;
    if(!extended)memcpy(saved,ir,count*sizeof *ir);
    for(int i=1;i<=labels;i++){
        def[i].begin=fn[i].begin;def[i].end=fn[i].end;def[i].calls=fn[i].calls;
    }
    static const int plans[][3]={
        {8,75,0}, {8,75,1}, {128,75,0}, {6,58,0}, {12,88,0}, {128,64,1}, {0,75,0}
    };
    dense=has[OUT]>9||checks>=8;
    int fitted=0,gateOverflow=0;
    for(size_t plan=0;plan<sizeof plans/sizeof plans[0];plan++){
        if(plan&&(larger||stage||compactGolf))break;
        if(plan){
            id=labels;ni=count;nb=0;peak=firstReturn;
            memset(mem,0,sizeof mem);memset(addr,0,sizeof addr);
            memset(home,0,sizeof home);memset(refs,0,sizeof refs);
            memcpy(ir,saved,count*sizeof *ir);
            for(int i=1;i<=labels;i++){
                fn[i].begin=def[i].begin;fn[i].end=def[i].end;
                fn[i].calls=def[i].calls;fn[i].bit=fn[i].width=0;
            }
        }
        if(plan&&!firstOpen&&has[BEQ])dense=1;
        groupLimit=(sites&&mu)||folding||records?0:plans[plan][0];blockTarget=plans[plan][1];extraGap=plans[plan][2];
        if(!plan&&fused&&!needPorts)blockTarget=44;
        if(fullLow&&firstOpen)groupLimit=7;
        if(dense){
            blockTarget=(int[]){53,69,82,45,58,98,53}[plan];
            extraGap=(int[]){2,3,1,1,3,0,2}[plan];
        }
        if(fitFlags){
            blockTarget=fitFlags>=3?42+11*flagPlan%59:(int[]){53,75,97,47,63,82}[flagPlan%6];
            extraGap=fitFlags>=3?(flagPlan/2)%2:flagPlan%3;dense=1;
        }
        if(hole){
            if(tight){groupLimit=dense=extraGap=0;blockTarget=inlineCarry?55:tight==2?58:75;}
            else if(hole==8)groupLimit=dense=0;
            else {blockTarget=39;dense=1;extraGap=2;}
        }
        tooLarge=0;
        if(extended)linkLarge();else linkMB();
        if(tooLarge==2)gateOverflow=1;
        if(tooLarge)continue;
        if(fitFlags==1)return 1;
        if(mu&&!extended&&pos>=(gateFloor?gateFloor:J)-2)continue;
        if(hole&&pos+3>=gates[peak<=26?14:(peak-1)&~1])continue;
        if(testBase&&(pos>=STOP-1||(mu?peak>42:gates[peak-1]+10>=ASW)))full("compact gate overlap");
        fitted=1;
        if(pointer)assert(addr[pointer]==addr[access[0]]+5);
        if(pointer)assert(addr[pointer]==addr[access[LEFT]]+3);
        if(pointer)assert(addr[pointer]==addr[access[RIGHT]]+4);
        if(input)assert(addr[input]==addr[baseU]+3);
        for(int i=0;i<(extended?EXT:testBase||hole?peak:gateCount);i++)gate(gates[i],'j');
        if(records)for(int j=54;j<=(records==LOOPS?65:68+3*paired);j++)gate(gates[j],'j');
        if(sparsePage){
            for(int i=0;i<256;){
                if(!toByte[i]){i++;continue;}
                int first=i;
                do{cell(sparsePage+i,addr[toByte[i]]-1);i++;}while(i<256&&toByte[i]);
                if(nb>=52)full("too many input intervals");
                block(sparsePage+first,sparsePage+i);
            }
            if(!mu){int eof=sparsePage+728;cell(eof,addr[endTable]-1);block(eof,eof+1);pickEnd=eof+2;}
        }else if(transduce){
            int lo=page+4+loTable,hi=page+4+hiTable;
            for(int i=loTable;i<=hiTable;i++)
                cell(page+4+i,!mu&&transfer[i]<0?EMPTY:addr[toByte[i]]-1);
            block(lo,hi+1);
            int eof=page+4+728;
            /* Unshackled also encodes a line break just below EOF. */
            if(mu)cell(eof-1,addr[toByte[10]]-1);
            cell(eof,addr[endTable]-1);block(eof-mu,eof+1);
            pickEnd=eof+2;
        }
        if(pickSkip){
            int t=J+2*94;
            cell(t-3,code(t-3,'o'));cell(t-2,code(t-2,'o'));gate(t,'j');
            pickEnd=0;int lo=MEM;
            for(int i=0;i<pickN;i++){
                int q=page+pickOffset[i]+1;
                if(q<lo)lo=q;
                if(pickStep==3)cell(q++,J);
                cell(q,J-1);cell(q+1,addr[label[pickTarget[i]]]-1);
                if(pickEnd<q+3)pickEnd=q+3;
            }
            for(int i=lo;i<pickEnd-1;i++)if(!mem[i])mem[i]=EMPTY;
            block(lo,pickEnd-1);
        }
        if(vm){cell(VG-3,code(VG-3,'o'));cell(VG,code(VG,'j'));cell(VG+4,code(VG+4,'j'));
            cell(VG+5,code(VG+5,'i'));pad(VG-2,VG+4);block(VG-3,VG+6);}
        gate(J,'j');gate(CJ,'j');gate(P,'p');gate(R,'*');gate(INPUT,'/');gate(OUTPUT,'<');
        if(mu&&isHeap&&!sites){
            cell(T-3,code(T-3,'o'));pad(T-2,T);
            cell(T,code(T,'*'));cell(T+1,code(T+1,'i'));block(T-3,T+2);
        }
        if(has[IN]){gate(INJ,'j');gate(INPORT,'j');
        cell(INPORT-3,code(INPORT-3,'o'));mem[INPORT-1]=0;pad(INPORT-2,INPORT);}
        cell(STOP-1,code(STOP-1,'o'));cell(STOP,code(STOP,'v'));
        for(int i=0;i<(needPorts?3:(ptrTest||transduce?1:0));i++){
          int a=(int[]){ASW,ALEFT,ARIGHT}[i],l=(int[]){5,3,4}[i],e=spanMB(a);
          cell(a-l,code(a-l,'o'));cell(a,code(a,'j'));cell(a+e,code(a+e,'j'));cell(a+e+1,code(a+e+1,'i'));
          if(i)cell(a+(i==1?22:2),code(a+(i==1?22:2),'p'));
          pad(a-l+1,a+e);
        }
        /* Branch destinations embedded at data addresses. */
        mem[probe]=29493;
        mem[UNIT+2]=0;mem[UNIT+22]=0;
        if(needPorts)mem[UNIT+3]=mem[UNIT+24]=71; /* Both exits of the immutable pair. */
        if(needPorts)block(UNIT+2,UNIT+4);
        if(needPorts||(!testBase&&pos-BASE>1080)){
            block(unitStart,UNIT+28);mem[UNIT+27]=30052;
        }
        if(has[IN]||needPorts||has[TEST]||has[PENDING])
            block(has[IN]?29485:29494,firstOpen||has[PENDING]||has[TEST]?29529:29497);
        if(needPorts){block(ALEFT-3,ALEFT+spanMB(ALEFT)+2);block(ARIGHT-4,ARIGHT+spanMB(ARIGHT)+2);}
        if(needPorts||ptrTest||transduce)block(ASW-5,ASW+probe+2);
        if(has[IN])block(INPORT-3,INPORT+2);
        mem[29494]=J;mem[29495]=J-1;mem[29496]=addr[isnil]-1;
        mem[H+probe]=addr[pending]-1;
        if(hole){
            block(29425,29428);
            mem[29425]=J;mem[29426]=J-1;mem[29427]=addr[normal]-1;
        }
        mem[128]=J;mem[129]=J-1;mem[130]=addr[normal]-1;
        int a=op(40,H)+1,b=op(41,H)+1,t=op(10,H)+1;
        mem[a]=INJ-1;mem[a+1]=addr[detect]-1;
        mem[b]=INJ-1;mem[b+1]=addr[close]-1;
        if(firstOpen&&!mu){mem[t]=INJ-1;mem[t+1]=addr[spec]-1;}
        if(!has[IN]){mem[a]=mem[a+1]=mem[b]=mem[b+1]=EMPTY;}
        if(!needPorts&&!has[TEST]&&!has[PENDING])mem[29494]=mem[29495]=mem[29496]=mem[H+probe]=EMPTY;
        /* Each one-word block needs three setup cells and a return.
           Include the switch's own setup and return in the check. */
        if(testBase&&needCmp&&!twoMask)for(int p=COMPARE+probe;p<=COMPARE+probe+486;p+=486)
            for(int i=p-3;i<=p+1;i++)
                if(mem[i]||(i>=ASW-8&&i<=ASW+probe+2))full("compact comparison overlap");
        if(needCmp){
            if(!lookup)block(COMPARE+probe,COMPARE+probe+1);
            mem[COMPARE+probe]=addr[isnil]-1;
        }
        for(int i=unitStart;i<29529;i++)if(!mem[i]&&i!=unitStart&&i!=UNIT+(needPorts?22:26))mem[i]=EMPTY;
        mem[UNIT+94]=code(UNIT+94,'o');
        if(testBase&&needCmp&&!twoMask){
            int p=COMPARE+probe+486;
            block(p,p+1);mem[p]=addr[normal]-1;
        }else if(needPorts||ptrTest){
            cell(EXIT-1,code(EXIT-1,'o'));cell(EXIT,code(EXIT,'j'));
            pad(EXIT+1,EXIT+4);cell(EXIT+4,code(EXIT+4,'i'));
            block(EXIT-1,EXIT+5);
            cell(exitData,EXIT);for(int i=1;i<=3;i++)cell(exitData+i,EMPTY);
            cell(exitData+4,J);cell(exitData+5,J-1);cell(exitData+6,addr[normal]-1);
            block(exitData,exitData+7);
        }
        if(stage){
            if(peak>RUN||pos>=TABLE_PAGE)full("compressed thread too large");
            if(isHeap&&!sites&&pos>=upper){
                upper=FIRST_PAGE+729*((pos-FIRST_PAGE)/729+1);
                if(upper>=TABLE_PAGE)full("no room for upper bank");
                return 0;
            }
            /* An ordinary thread may follow a failed dictionary attempt. */
            for(int i=0;i<3+fourWay;i++)recordWay[i]=records?addr[callers[i]]:0;
            inflate(recAt[0]+3);
            if(records)placeRows();
            if(start())return 1;
            full("compressed loader full");
        }
        if(!tooLarge&&(mu?muStart():start()))return 1;
    }
    if(compactGolf)full("no compact Malbolge layout");
    if(sites||larger||(tail==-1&&!needPorts&&!has[PENDING]))return 0;
    full(fitted?"cannot fit Malbolge initializer after layout retries":gateOverflow?"Malbolge return gate limit exceeded":"Malbolge thread too large");
    return 0;
}
static void resetMB(void){
    id=ni=nb=0;
#define RESET(v) memset(v,0,sizeof v)
    RESET(mem);RESET(addr);RESET(fn);RESET(pinned);RESET(home);RESET(refs);
    RESET(reg);RESET(rd);RESET(clear);RESET(init);RESET(toU);RESET(fromU);
    RESET(fetch);RESET(comparisons);RESET(compareProc);RESET(carryProc);
#undef RESET
}
static void heapGolf(int tail,const int *loops,int drain);
static void mbCode(void){
    /* An output outside all backward-edge intervals runs at most
       once. Its operand may be rotated destructively. */

    farID=MAX;
    if(!extended&&n>=(records==2?MEM:MAX))full("native thread exceeds the linker buffer");
    int loops0[MEM]={0},*loops=extended&&!vm?allocate((size_t)n+1,sizeof *loops):loops0;
    for(int i=0;i<n;i++){
        int l=target(src[i]);
        if(l&&pc[l]<=i){loops[pc[l]]++;loops[i+1]--;}
    }
    for(int i=1;i<n;i++)loops[i]+=loops[i-1];
    /* Enlarge the suffix starting at the first pop until no jump
       can leave it. If all allocations precede it, no pop needs to
       return a frame to the free list. */
    int repeated=0,lastAlloc=-1,firstPop=n;
    for(int i=n-1;i>=0;i--){
        if(src[i].op==POP)firstPop=i;
        if(src[i].op==PAIR||src[i].op==PUSH){
            if(lastAlloc<0)lastAlloc=i;
            if(loops[i])repeated=1;
        }
    }
    for(int i=n-1;i>=firstPop;i--){
        int l=target(src[i]);
        if(l&&pc[l]<firstPop)firstPop=pc[l];
    }
    sites=has[PAIR]+has[PUSH];
    if(firstOpen||repeated||extended||(records&&records!=3&&records!=STREAM)||sites>10)sites=0;
    upper=stage?FIRST_PAGE:SECOND;
    for(int tail=stage?0:repeated?486:-1;;tail=stage?0:tail<=0?tail-1:tail-243){
        int startBank=upper;
        if(mbAttempt(tail,loops,repeated,firstPop>lastAlloc)){
            if(!mu&&repeated)heapGolf(tail,loops,firstPop>lastAlloc);
            if(extended){
                if(!vm)free(loops);
                free(more);free(thread);
                more=NULL;space=farCap=extended=0;thread=NULL;
            }
            return;
        }
        /* A failed link assigned physical labels and call sites. */
        if(stage&&startBank==upper)full("no compressed layout");
        resetMB();
        if(sites){sites=0;tail=0;}
    }
}
