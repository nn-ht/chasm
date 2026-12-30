/* Copyright (C) 2026 Nunziante Immediata. GNU GPL version 3 only. */
/* After a data bank, a fixed-output stream can use the rest of the
   machine as scratch space. Fix the file length and final print/halt
   or a pair of legal seed bytes first. This fixes the remote memory.
   The search never reads the suffix it is still constructing. */
#include <stddef.h>

enum { TAIL_LOW=160, TAIL_EXTRA=240, TAIL_HASH=1<<18 };
enum { TAIL_JUMP=4, TAIL_PRINT=5, TAIL_READ=23, TAIL_ROT=39, TAIL_MOVE=40, TAIL_MIX=62, TAIL_WAIT=68, TAIL_HALT=81 };
typedef uint16_t TailWord;
typedef uint64_t TailHash;
typedef struct { TailWord address,value; unsigned char prev; } TailCell;
typedef struct {
    TailHash hash;
    int a,d,k,count,unused;
    TailWord low[TAIL_LOW];
    unsigned char slot[256];
    TailCell other[TAIL_EXTRA+1];
} TailState;
typedef struct { TailHash hash; int score,local; TailWord parent,a,d,k; unsigned char op,raw; } TailMove;
/* An ordinary edge stores its instruction. A first read of a
   reassigned bank cell also needs the seven-bit position and glyph.
   These reads have just three possible operations. */
typedef struct { TailWord parent,action; } TailRecord;

typedef struct {
    unsigned char result[MEM],saved[MEM],text[MEM+1];
    const unsigned char *source;
    int mode,length,goal,start,width,pad,resumeDis,expand,reopen,weight[MEM+1],remain[MEM+1],count;
    TailWord memory[MEM],initial[MEM];
    TailMove *moves;
    int *sorted;
    TailState *pool;
    TailRecord *path;
    TailHash seen[TAIL_HASH];
    int frequency[TAIL_HASH],bins[65536];
    unsigned char pair[2];
    uint32_t seed;
} Tail;

static int tailInc(int d){return d==F?0:d+1;}
static int tailSpelling(const Tail *r,int c,int cmd){
    return streamOp(r->mode,c,X[cmd]);
}
static int tailDecode(int v){
    static const unsigned char dis[128]={
        ['^']=TAIL_JUMP,['{']=TAIL_PRINT,['}']=TAIL_READ,['>']=TAIL_ROT,
        ['*']=TAIL_MOVE,['|']=TAIL_MIX,['_']=TAIL_WAIT,['!']=TAIL_HALT
    };
    return (unsigned)v<128?dis[v]:0;
}
static int tailMix(const Tail *r,int a,int v){
    return r->mode?op(a,v):sub(a,v);
}
static int tailHit(const Tail *r,int a,int target){
    return bankHit(r->mode,a,target);
}
static void tailFill(const Tail *r,TailWord *w,int n){
    if(!r->mode)memset(w+n,0,(MEM-n)*sizeof *w);
    else for(int i=n;i<MEM;i++)w[i]=op(w[i-1],w[i-2]);
}

/* The prefix must be independent of all bytes to be replaced.
   Dis leaves executed cells unchanged and fills unused cells with zero.
   On Unshackled the top trit repeats indefinitely. Only rotate when
   the inserted trit agrees at every width, jump to finite addresses
   and print exact byte values. Reject any unsupported trace. */
static int tailReplay(Tail *r,const unsigned char *data,int size,TailState *root){
    for(int c=0;c<size;c++){
        int v=data[c];
        if(r->mode?!valid(c,v):!tailDecode(v))return 0;
        r->memory[c]=v;
    }
    if(r->memory[0]!=tailSpelling(r,0,TAIL_JUMP)||r->start<=r->memory[0]+1)return 0;
    tailFill(r,r->memory,size);
    int a=0,d=1,k=0,base=r->memory[0];
    unsigned char held[TAIL_LOW]={0};
    if(r->mode)r->memory[base]=Y[r->memory[base]-33];
    for(int c=base+1;c<size;c++,d=tailInc(d)){
        if(c==r->start&&root){
            if(d>=r->start&&(!r->resumeDis||d<size))return 0;
            root->a=a;root->d=d;root->k=k;
            memcpy(r->initial,r->memory,r->start*sizeof *r->memory);
            /* A Dis prefix may have written to the zero-filled region.
               It is independent of the file length above the old end. */
            if(r->resumeDis)memcpy(r->initial+size,r->memory+size,(MEM-size)*sizeof *r->memory);
            memcpy(root->low,r->memory,sizeof root->low);
            /* The initial jump encrypts cell base. Only the data
               strictly between it and the jump can be reassigned. */
            if(r->reopen)for(int i=1;i<base;i++)if(!held[i]){
                root->low[i]=UNKNOWN_WORD;root->unused++;
            }
        }
        int cmd=r->mode?(r->memory[c]+c)%94:tailDecode(r->memory[c]);
        if(r->memory[c]!=data[c])return 0;
        if(root&&c<r->start&&d>=c&&(!r->resumeDis||(d>=r->start&&d<size)))return 0;
        if(r->reopen&&root&&c<r->start&&d<base&&
           (cmd==TAIL_MIX||cmd==TAIL_ROT||cmd==TAIL_MOVE))held[d]=1;
        switch(cmd){
        case TAIL_PRINT:
            if((!r->mode&&a==F)||(r->mode==2&&a>255))return 0;
            if(root)r->text[k]=(unsigned char)a;
            else if(k>=r->length||r->text[k]!=(a&255))return 0;
            k++;break;
        case TAIL_READ:a=F;break;
        case TAIL_ROT:
            if(!bankRotate(r->mode,r->memory[d]))return 0;
            a=r->memory[d]=ro(r->memory[d]);break;
        case TAIL_MOVE:
            if(r->mode==2&&r->memory[d]>=19683)return 0;
            d=r->memory[d];break;
        case TAIL_MIX:a=r->memory[d]=tailMix(r,a,r->memory[d]);break;
        case TAIL_WAIT:break;
        case TAIL_HALT:
            if(c!=size-1-(root?0:r->pad))return 0;
            if(root)r->length=k;
            else if(k!=r->length)return 0;
            return 1;
        default:return 0;
        }
        /* A store to the current cell can invalidate encryption.
           Unshackled data addresses grow instead of wrapping at MEM. */
        if(r->mode){
            if(r->memory[c]<33||r->memory[c]>126)return 0;
            r->memory[c]=Y[r->memory[c]-33];
            if(r->mode==2&&d==F)return 0;
        }
    }
    return 0;
}

static uint32_t tailRandom32(Tail *r){
    r->seed^=r->seed<<13;r->seed^=r->seed>>17;r->seed^=r->seed<<5;
    return r->seed;
}
static TailHash tailKey(int d,int a){
    TailHash h=((uint32_t)d*65537u+a+157u)*UINT64_C(0xe7037ed1a0b428db);
    return h^((h>>23)*UINT64_C(0xa0761d6478bd642f));
}
/* Low addresses are dense. A sparse overlay holds writes to all
   other addresses, including cells initialized beyond the file. */
static int tailGet(Tail *r,const TailState *s,int d){
    if(d<TAIL_LOW)return s->low[d]==UNKNOWN_WORD?0:s->low[d];
    for(int i=s->slot[d&255];i;i=s->other[i].prev)
        if(s->other[i].address==d)return s->other[i].value;
    return r->initial[d];
}
static void tailPut(TailState *s,int d,int value){
    if(d<TAIL_LOW){s->low[d]=value;return;}
    unsigned char *slot=s->slot+(d&255);
    int i=*slot;
    while(i&&s->other[i].address!=d)i=s->other[i].prev;
    if(!i){
        i=++s->count;
        s->other[i]=(TailCell){d,value,*slot};
        *slot=i;
    }else s->other[i].value=value;
}
static int tailNearByte(const Tail *r,int a,int v,int t){
    return (bankRotate(r->mode,v)&&tailHit(r,ro(v),t))||tailHit(r,tailMix(r,a,v),t);
}
static void tailOffer(Tail *r,const TailState *s,int id,int cmd,int a,int d,int k,int old,int c){
    if((d>=r->start&&d<r->goal)||c+r->remain[k]>r->goal)return;
    int write=cmd==TAIL_MIX||cmd==TAIL_ROT;
    if(write&&s->d>=TAIL_LOW&&s->count==TAIL_EXTRA)return;
    TailHash h=s->hash;
    int bind=(write||cmd==TAIL_MOVE)&&s->d<TAIL_LOW&&s->low[s->d]==UNKNOWN_WORD;
    if(write||bind)h^=tailKey(s->d,write?a:old)^tailKey(s->d,bind?UNKNOWN_WORD:old);
    int v=write&&d==s->d?a:tailGet(r,s,d),q=tailGet(r,s,tailInc(d)),t=k==r->length?0:r->text[k];
    int score=r->weight[k]+tailRandom32(r)%1970;
    if(k==r->length)score+=12000;
    else if(tailHit(r,a,t))score+=3540;
    else if(tailNearByte(r,a,v,t))score+=2460;
    else if(tailNearByte(r,a,q,t)||tailHit(r,tailMix(r,F,q),t)||
            (bankRotate(r->mode,v)&&tailHit(r,tailMix(r,ro(v),q),t))||
            tailHit(r,tailMix(r,tailMix(r,a,v),q),t)||
            tailNearByte(r,a,tailGet(r,s,tailInc(v)),t))score+=1480;
    if(r->reopen){
        score+=(s->unused-bind)*1000;
        if(d<TAIL_LOW&&s->low[d]==UNKNOWN_WORD)score+=700;
    }
    TailHash local=tailKey(a,k)^tailKey(v,q)^tailKey(d%13,tailGet(r,s,tailInc(tailInc(d))));
    r->moves[r->count++]=(TailMove){h,score,local&(TAIL_HASH-1),id,a,d,k,cmd,bind?old:0};
}
static void tailRankMoves(Tail *r){
    int top=0,limit=0;
    for(int j=0;j<r->count;j++)if(r->moves[j].score>top)top=r->moves[j].score;
    for(int j=0;j<r->count;j++){
        int x=top-r->moves[j].score;
        if(x>65535)x=65535;
        if(x>limit)limit=x;
        r->bins[r->moves[j].score=x]++;
    }
    int offset=0;
    for(int i=0;i<=limit;i++){
        int n=r->bins[i];r->bins[i]=offset;offset+=n;
    }
    for(int j=0;j<r->count;j++)r->sorted[r->bins[r->moves[j].score]++]=j;
    memset(r->bins,0,(limit+1)*sizeof *r->bins);
}
static void tailFinish(Tail *r,int c,int id){
    memcpy(r->result,r->source,r->start);
    for(int i=c-1;i>=r->start;i--){
        TailRecord edge=r->path[(size_t)(i-r->start)*r->width+id];
        int cmd=edge.action;
        if(cmd>=512){
            r->result[(cmd>>2)&127]=cmd>>9;
            cmd=(cmd&3)==0?TAIL_MOVE:(cmd&3)==1?TAIL_ROT:TAIL_MIX;
        }
        r->result[i]=tailSpelling(r,i,cmd);id=edge.parent;
    }
    /* Leave A unchanged until the last print. Moving that print or
       the halt would change the initial values of the remote cells. */
    if(r->resumeDis)r->goal=c+2; /* Dis always fills with zero. */
    for(int i=c;i<r->goal-2;i++)r->result[i]=tailSpelling(r,i,TAIL_WAIT);
    r->result[r->goal-2]=tailSpelling(r,r->goal-2,TAIL_PRINT);
    r->result[r->goal-1]=tailSpelling(r,r->goal-1,TAIL_HALT);
}
static int tailSearch(Tail *r){
    TailState *beam=r->pool,*next=r->pool+r->width;
    int size=1;
    r->initial[r->goal-1]=tailSpelling(r,r->goal-1,TAIL_HALT);r->initial[r->goal-2]=tailSpelling(r,r->goal-2,TAIL_PRINT);
    for(int i=0;i<r->pad;i++)r->initial[r->goal+i]=r->pair[i];
    if(!r->resumeDis)tailFill(r,r->initial,r->goal+r->pad);
    for(int c=r->start;c<r->goal-1&&size;c++){
        r->count=0;
        for(int j=0;j<size;j++){
            const TailState *s=beam+j;
            int a=s->a,d=s->d,k=s->k,v=tailGet(r,s,d),x=tailInc(d);
            int fresh=d<TAIL_LOW&&s->low[d]==UNKNOWN_WORD;
            if(tailHit(r,a,r->text[k]))tailOffer(r,s,j,TAIL_PRINT,a,x,k+1,v,c);
            else{
                tailOffer(r,s,j,TAIL_WAIT,a,x,k,v,c);
                if(a!=F)tailOffer(r,s,j,TAIL_READ,F,x,k,v,c);
                if(fresh){
                    for(int i=0;i<8;i++){
                        int p=spell[d%94][i];
                        tailOffer(r,s,j,TAIL_ROT,ro(p),x,k,p,c);
                        tailOffer(r,s,j,TAIL_MIX,op(a,p),x,k,p,c);
                    }
                }else{
                    if(bankRotate(r->mode,v))tailOffer(r,s,j,TAIL_ROT,ro(v),x,k,v,c);
                    tailOffer(r,s,j,TAIL_MIX,tailMix(r,a,v),x,k,v,c);
                }
            }
            if(fresh){
                for(int i=0;i<8;i++){
                    int p=spell[d%94][i];
                    tailOffer(r,s,j,TAIL_MOVE,a,p+1,k,p,c);
                }
            }else if(v!=d&&(r->mode!=2||v<19683))tailOffer(r,s,j,TAIL_MOVE,a,tailInc(v),k,v,c);
        }
        tailRankMoves(r);
        int keep=0,stamp=c*8;
        int limit=r->expand&&c<r->goal-128?r->width/2:r->width;
        for(int j=0;j<r->count&&keep<limit;j++){
            TailMove u=r->moves[r->sorted[j]];
            TailHash h=u.hash^tailKey(u.d,u.a)^tailKey(u.k,c);
            if(r->seen[h&(TAIL_HASH-1)]==h)continue;
            r->seen[h&(TAIL_HASH-1)]=h;
            int *f=r->frequency+u.local;
            if(*f<stamp)*f=stamp;
            if(*f>=stamp+3)continue;
            ++*f;
            if(u.k==r->length){tailFinish(r,c,u.parent);return 1;}
            TailState *b=next+keep,*s=beam+u.parent;
            memcpy(b,s,offsetof(TailState,other)+(s->count+1)*sizeof(TailCell));
            b->hash=u.hash;b->d=u.d;b->a=u.a;b->k=u.k;
            if(u.raw){b->low[s->d]=u.raw;b->unused--;}
            if(u.op==TAIL_ROT||u.op==TAIL_MIX)tailPut(b,s->d,u.a);
            int action=u.op;
            if(u.raw){
                assert(s->d<128&&u.raw<128);
                action=(u.raw<<9)|(s->d<<2)|(u.op==TAIL_MOVE?0:u.op==TAIL_ROT?1:2);
            }
            r->path[(size_t)(c-r->start)*r->width+keep++]=(TailRecord){u.parent,action};
        }
        TailState *swap=beam;beam=next;next=swap;size=keep;
    }
    return 0;
}

/* Recompute address-dependent memory on every trial. The best
   candidate never becomes the source of a later prefix. */
static int tailTrial(Tail *r,int n,int prefix,int target,int beam,uint32_t tie){
    r->start=prefix;r->goal=target;r->width=beam;r->seed=tie;
    if(r->start<TAIL_LOW||r->start+2>r->goal||r->goal+r->pad>=n)return 0;
    if((size_t)(r->goal-r->start)*r->width>1u<<24)return 0;
    memset(r->initial,0,sizeof r->initial);
    memset(r->seen,0,sizeof r->seen);memset(r->frequency,0,sizeof r->frequency);
    TailState root={0};
    if(!tailReplay(r,r->source,n,&root))return 0;
    if(root.k>=r->length||(r->reopen&&!root.unused))return 0;
    r->remain[r->length]=1;
    for(int k=r->length-1;k>=0;k--)
        r->remain[k]=r->remain[k+1]+1+(k+1<r->length&&r->text[k]!=r->text[k+1]);
    if(r->start+r->remain[root.k]>r->goal)return 0;
    for(int k=0;k<r->length;k++)
        r->weight[k+1]=r->weight[k]+(k&&r->text[k]==r->text[k-1]?1000:4600);
    r->pool=calloc(2*r->width,sizeof *r->pool);if(r->pool)r->pool[0]=root;
    /* Wait, EOF and up to eight choices for each of rotate, mix and redirect. */
    int fan=r->reopen?26:5;
    r->moves=calloc(fan*r->width,sizeof *r->moves);
    r->sorted=calloc(fan*r->width,sizeof *r->sorted);
    r->path=calloc((size_t)(r->goal-r->start)*r->width,sizeof *r->path);
    int ok=r->pool&&r->moves&&r->sorted&&r->path&&tailSearch(r);
    if(ok){
        memcpy(r->result+r->goal,r->pair,r->pad);
        ok=tailReplay(r,r->result,r->goal+r->pad,NULL);
    }
    free(r->path);free(r->sorted);free(r->moves);free(r->pool);
    return ok;
}


/* A good fill can recur at shorter lengths with a phase shift.
   The last two bytes fix the recurrence. After its transient, two
   consecutive matching words suffice to identify the whole cycle. */
static void tailCycle(int *cycle,int x,int y){
    for(int i=0;i<12;i++){
        int z=op(y,x);x=y;y=z;
        if(i>=6)cycle[i-6]=z;
    }
}
static void rephaseTail(Tail *r,int n,int p,int *length){
    int old=*length,cycle[6],trial[6],tried[6]={0},budget=2;
    tailCycle(cycle,r->saved[old-2],r->saved[old-1]);
    /* Reopen some of the prefix to give D a different starting
       position. Double the beam only near the final writes. */
    int lower=old-32;
    if(r->reopen){
        /* The new bank may have finished well before the final
           print. Use that waiting run to bound the next two trials. */
        lower=old;
        while(lower>p+4&&r->saved[lower-5]==tailSpelling(r,lower-5,TAIL_WAIT))lower--;
    }else if(p>=TAIL_LOW+10)p-=10;
    r->expand=1;
    for(int g=lower;g<*length&&budget;g++){
        if(g<p+4)continue;
        for(int k=0;k<64;k++){
            int x=spell[(g-2)%94][k/8],y=spell[(g-1)%94][k%8];
            tailCycle(trial,x,y);
            int j=0;
            while(j<6&&(trial[0]!=cycle[j]||trial[1]!=cycle[(j+1)%6]))j++;
            if(j==6)continue;
            int shift=(old-g+j)%6;
            if(tried[shift])continue;
            tried[shift]=1;budget--;
            r->pair[0]=x;r->pair[1]=y;
            if(tailTrial(r,n,p,g-2,2048,3)){
                *length=g;memcpy(r->saved,r->result,g);
            }
            break;
        }
    }
    r->expand=0;
}

/* For repetitive output, prefer fills whose small words can serve
   both as pointers and as directly rotatable output. Break ties by
   counting different low operands reachable by rotation and mixing. */
static int bankCycleScore(int x,int y,const int *freq){
    int w[6],score=0,addresses=0;
    unsigned char seen[TAIL_LOW]={0};
    tailCycle(w,x,y);
    for(int i=0;i<6;i++){
        int v=w[i],u=w[(i+5)%6];
        if(v<TAIL_LOW&&ro(v)<256&&!(seen[v]&2)){
            score+=freq[ro(v)];seen[v]|=2;
        }
        int a[]={v,ro(v),op(F,v),op(ro(u),v),op(op(F,u),v),op(ro(ro(u)),v)};
        for(int j=0;j<6;j++)if(a[j]<TAIL_LOW&&!(seen[a[j]]&1)){
            addresses++;seen[a[j]]|=1;
        }
    }
    return score?score*(TAIL_LOW+1)+addresses:0;
}
static void reopenBank(Tail *r,int n,int *length,const int *freq){
    int p=280;
    if(*length<p+4||*length-p>2048)return;
    struct Pick {int score,goal,x,y;} top[2]={{0}};
    for(int g=*length-16;g<*length;g++)if(g>=p+4)for(int k=0;k<64;k++){
        int x=spell[(g-2)%94][k/8],y=spell[(g-1)%94][k%8];
        int score=bankCycleScore(x,y,freq);
        if(score<=top[1].score)continue;
        int i=score>top[0].score?0:1;
        if(!i)top[1]=top[0];
        top[i]=(struct Pick){score,g,x,y};
    }
    int prior=*length;
    r->reopen=r->expand=1;
    for(int i=0;i<2;i++)if(top[i].score&&top[i].goal<*length){
        r->pair[0]=top[i].x;r->pair[1]=top[i].y;
        if(tailTrial(r,n,p,top[i].goal-2,2048,3)){
            *length=top[i].goal;memcpy(r->saved,r->result,*length);
        }
    }
    if(*length<prior)rephaseTail(r,n,p,length);
    r->reopen=r->expand=0;
}

/* Two legal data cells after halt decouple the memory fill from the
   last two executed instructions. Rank fills by the frequency of
   output bytes available from neighbouring words. Try both cycles
   with recurring operands and cycles with six different operands. */
static void seededTail(Tail *r,int n,int p,int wide,int *length){
    int freq[256]={0},high[2]={0},goal[2]={0};
    unsigned char pair[2][2];
    for(int i=0;i<r->length;i++)freq[r->text[i]]++;
    initSpelling();
    for(int g=n-1;g>=n-16&&g>=p+4;g--)for(int k=0;k<64;k++){
        int x=spell[(g-2)%94][k/8],y=spell[(g-1)%94][k%8];
        int w[14]={x,y},score=0,repeat=0;
        for(int i=2;i<14;i++)w[i]=op(w[i-1],w[i-2]);
        unsigned char seen[256]={0};
        for(int i=8;i<14;i++){
            int u=w[i-1],v=w[i];
            repeat|=i>=10&&w[i-2]==v;
            int a[]={v,op(F,v),ro(v),op(u,v),op(ro(u),v)};
            for(int j=0;j<5;j++){
                if((j==2&&!bankRotate(r->mode,v))||(j==4&&!bankRotate(r->mode,u)))continue;
                int b=a[j]&255;
                if(!seen[b]&&tailHit(r,a[j],b)){score+=freq[b];seen[b]=1;}
            }
        }
        if(score>high[repeat]){
            high[repeat]=score;goal[repeat]=g;
            pair[repeat][0]=x;pair[repeat][1]=y;
        }
    }
    r->pad=2;
    for(int i=0;i<2;i++)if(goal[i]&&goal[i]<*length){
        memcpy(r->pair,pair[i],2);
        if(tailTrial(r,n,p,goal[i]-2,wide?2048:448,34)){
            *length=goal[i];memcpy(r->saved,r->result,*length);
        }
    }
    if(wide&&*length<n){
        rephaseTail(r,n,p,length);
        reopenBank(r,n,length,freq);
    }
    r->pad=0;
}

static int tailPrefix(int n){
    int p=n<620?n/3:n<1100?370:590;
    return p<TAIL_LOW?TAIL_LOW:p;
}

/* Once the first pass has chosen its length, try new alignments on
   that image. Keep the source immutable throughout this second pass. */
static void refineTail(Tail *r,int *length,int wide){
    int n=*length;
    if(n<TAIL_LOW+3)return;
    int p=tailPrefix(n);
    if(r->mode)seededTail(r,n,n-p>640&&!wide?n-640:p,wide,length);
    else r->resumeDis=1;
    const int cuts[]={12,7,3,1};
    for(int i=0;i<4;i++){
        int start=n-(192>>i),g=n-cuts[i];
        if(start<TAIL_LOW)start=TAIL_LOW;
        if(g>=*length||!tailTrial(r,n,start,g,512,2))continue;
        *length=r->goal;memcpy(r->saved,r->result,*length);
    }
    if(!r->mode){
        /* A loose upper bound suffices. The first reachable halt
           determines the actual size for a zero-filled machine. */
        for(int span=96;span<=768;span*=2){
            int start=n-span<TAIL_LOW?TAIL_LOW:n-span;
            if(tailTrial(r,n,start,*length-1,1024,34)){
                *length=r->goal;memcpy(r->saved,r->result,*length);
            }
            if(start==TAIL_LOW)break;
        }
    }
}

/* A compact alphabet with frequent repeats justifies a wider beam,
   as in the original reservoir search. Compete against the original
   image throughout, even after finding a shorter suffix. */
static void shortenTail(int mode,unsigned char *data,int *length){
    int n=*length;
    if(n<TAIL_LOW+3||n>MEM||data[0]!=streamOp(mode,0,'i'))return;
    if(!emptyInput){
        if(!inputs||!columns)return;
        for(int i=0;i<columns;i++)if(inputAt(1,i)!=F)return;
    }
    int repeats=0,distinct=0,used[256]={0};
    Tail *r=calloc(1,sizeof *r);
    if(!r)return;
    r->mode=mode;r->source=data;
    int p=tailPrefix(n);
    if(mode!=1&&n-p>640)p=n-640;
    int tail=n-(n/3>95?n/3:95);
    if(mode!=1&&n-tail>256)tail=n-256;
    r->start=TAIL_LOW;
    TailState root={0};
    if(!tailReplay(r,r->source,n,&root)||root.k==r->length){
        if(!mode){
            refineTail(r,length,0);
            if(*length<n)memcpy(data,r->saved,*length);
        }
        free(r);return;
    }
    for(int i=0;i<r->length;i++){
        distinct+=!used[r->text[i]]++;
        repeats+=i&&r->text[i]==r->text[i-1];
    }
    int span=n-p,compact=n<800?300:460;
    int wide=mode==1&&r->length>130&&distinct<=16&&8*repeats>=r->length;
    struct {int prefix,cut,beam,tie;} plan[]={
        {p,span/9,550,34},{p,span/14,550,34},{p,span/23,550,34},
        {p,wide?96:0,4200,34},{p,span/35,compact,34},{p,9,420,1},
        {tail,6,380,1},{p,4,350,34},{tail,3,350,1},{tail,2,350,1},
        {p,1,compact,34},{tail,1,260,1},
        {n-96,mode==1?0:4,600,1},{n-64,mode==1?0:1,600,1}
    };
    for(size_t i=0;i<sizeof plan/sizeof *plan;i++){
        int g=n-plan[i].cut;
        if(g>=*length||!tailTrial(r,n,plan[i].prefix,g,plan[i].beam,plan[i].tie))continue;
        memcpy(r->saved,r->result,g);*length=g;
    }
    if(*length<n)memcpy(data,r->saved,*length);
    int prior=*length;
    refineTail(r,length,wide);
    if(*length<prior)memcpy(data,r->saved,*length);
    free(r);
}
