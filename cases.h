/* Copyright (C) 2026 Nunziante Immediata. GNU GPL version 3 only. */
/* Sparse input contracts. Fold each allowed path independently, without
   assuming anything about unlisted bytes, termination, or heap data. */
/* D visits 58, 59, then resets through 60. Search short sequences
   computing both pointers. The first rotation discards unknown A. */
typedef struct {int c,d,a;unsigned path;} Launch;
static int packedLimit,pricedReplies;
static int longer;
#ifdef _OPENMP
#pragma omp threadprivate(longer)
#endif
typedef struct {Launch *at;unsigned char *seen;int high,spread;} Atlas;
static void launches(Atlas *t,int x,int y,int a,unsigned path,int depth){
    unsigned slot=((unsigned)x*317+(unsigned)y*31+a)*2654435761u>>12;
    if(t->seen[slot]&&t->seen[slot]<=depth+1)return;
    t->seen[slot]=(unsigned char)(depth+1);
    int left[]={mixByte(a,x),ro(x),x};
    int r=ro(y);
    for(int k=depth?0:3;k<8;k++){
        if(!depth&&k==6)continue;
        int p=k/3,q=k%3,b=left[p],e=y,u=p==2?a:b;
        if(q!=2)u=e=q?r:mixByte(u,e);
        unsigned w=8*path+k;
        if(e>=(refine?120:160)&&b-e>=(aligning>=4?5:prospect?8:10)&&b-e<=(t->spread?18000:1200)&&b+3<MEM&&(!t->at[b].c||e+1>t->at[b].d)){
            t->at[b]=(Launch){b+2,e+1,u,w};
            if(b>t->high)t->high=b;
        }
        /* The first walk has room for ten triples. Keep the
           best nine-triple route separately for the second. */
        if(longer&&depth<9&&e>=120&&b-e>=(aligning>=4?5:8)&&b-e<=1200&&b+3<MEM&&
            (!t->at[b+MEM].c||e+1>t->at[b+MEM].d))t->at[b+MEM]=(Launch){b+2,e+1,u,w};
        if(depth<8+longer)launches(t,b,e,u,w,depth+1);
    }
}
/* Launch addresses depend on the initial operands and the walk
   constraints, independently of the output order and beam width. */
static Atlas maps[15][32];
static Atlas launchMap(int pass,int high,int spread,int x,int y){
    Atlas *p=&maps[pass][!!high+2*!!prospect+4*refine+8*longer+16*spread],t;
#ifdef _OPENMP
#pragma omp critical(launch_map)
#endif
    t=*p;
    if(t.at)return t;
    t=(Atlas){allocate((1+longer)*MEM,sizeof *t.at),allocate(1<<20,1),0,spread};
    launches(&t,high?3*x:x,high?3*y:y,0,1,0);
    free(t.seen);t.seen=NULL;
#ifdef _OPENMP
#pragma omp critical(launch_map)
#endif
    {
        if(p->at){free(t.at);t=*p;}
        else *p=t;
    }
    return t;
}
enum {PORTS=512, WALKS=1024, PATH_LIMIT=8};
typedef struct {int *lane,start,dest[PATH_LIMIT];unsigned char (*reach)[PORTS];int tries;} Split;
static int connectLane(Split *t,int k,int d,int step){
    if(++t->tries>400||d>=PORTS||!(t->reach[step][d]&(1<<t->lane[k])))return 0;
    if(step==1)return k+1==columns||connectLane(t,k+1,t->dest[k+1],t->start);
    if(!(step&1))return connectLane(t,k,d+1,step/2);
    if(image[d])return connectLane(t,k,image[d]+1,step/2);
    for(int h=0;h<8;h++){
        image[d]=spell[d%94][h];
        if(connectLane(t,k,image[d]+1,step/2))return 1;
    }
    image[d]=0;return 0;
}
/* Work backwards from three i operands. A set bit in the walk
   selects a j. Unassigned data cells can still take any legal glyph. */
static void links(Split *t,int limit){
    t->reach[1][56]=1;t->reach[1][40]=2;t->reach[1][52]=4;
    for(int k=2;k<WALKS;k++){
        unsigned char *v=t->reach[k/2],*z=t->reach[k];
        if(!(k&1)){memcpy(z,v+1,PORTS-1);continue;}
        for(int d=31;d<limit;d++)if((d<42||d>50)&&d!=58&&d!=59){
            if(image[d])z[d]=v[image[d]+1];
            else for(int j=0;j<8;j++)z[d]|=v[spell[d%94][j]+1];
        }
    }
}
static void pathLiterals(unsigned char *s,int len){
    n=0;
    for(int j=0;j<len;j++)irOp(OUT,s[j],0,0);
    irOp(HALT,0,0,0);
}
/* Bring an arbitrary byte to D=41. For distant selectors a short
   bootstrap moves C above all three transfer sites before reading. */
static int preamble(int x,int y,int skip,unsigned char *s,int common){
    if(!skip){image[0]=code(0,'j');return 1;}
    image[0]=code(0,'j');image[1]=code(1,'o');image[2]=code(2,'j');
    for(int i=3;i<30;i++)image[i]=code(i,"**j"[i%3]);
    image[30]=code(30,'i');image[42]=57;
    int pos=3*x+2,d=3*y+1;
    image[pos-1]=code(pos-1,'j');
    /* In the high layout a common output prefix can run before
       the first read. Replace its provisional halt with the selector. */
    if(common){
        pathLiterals(s,common);
        allowEOF=0;launchA=3*y;
        Choice best={0};
        overlap(&best,pos,pos-d,1,-160,80);
        if(!best.len||best.len+skip+120>=MEM)return 0;
        d+=best.len-1-pos;pos=best.len-1;
    }
    for(int j=0;j<skip-1;j++,pos++,d++)image[pos]=code(pos,'/');
    for(int j=0;j<102;j++,pos++,d++){
        if(d!=3*x&&d!=3*x+1)for(int k=0;k<(d>=3*x+2?1:8);k++){
            int v=d>=3*x+2?Y[image[d]-33]:spell[d%94][k];
            if(v<31||v>40)continue;
            if(d<3*x)image[d]=v;
            image[pos]=code(pos,'j');pos++;
            while(++v<41){image[pos]=code(pos,'o');pos++;}
            return pos;
        }
        image[pos]=code(pos,'o');
    }
    return 0;
}
static int separate(int pos,int cap,InputRow *r,InputRow *last,int *lane,int end){
    Split t={lane,0,{0},allocate(WALKS,sizeof *t.reach),0};
    /* Only the selector has executed. Even a glyph in a future
       output path can be used as an unmodified jump operand. */
    /* A short program ends inside the bank. The interpreter fills
       every cell beyond it from the final two source bytes. */
    int limit=longer?PORTS:160;
    if(limit>end)limit=end;
    links(&t,limit);
    unsigned seed=917;
    int gap=last->pos-r->pos,ok=0;
    unsigned char *ops=allocate(gap*2+72,1);
    /* M[51] returns D to 48. Each turn can fold a new byte into
       the saved trits, rotate the masks, or advance through input. */
    /* Keep searching for a shorter selector after the first fit. All
       branches share this cost. Failed trials must not change the image. */
    int budget=50000;
    unsigned char *start=NULL,*saved=NULL;
    if(!golf){
        start=allocate(end,1);saved=allocate(end,1);
        memcpy(start,image,end);
    }
    for(int it=0;it<budget;it++){
        int a[PATH_LIMIT],v[PATH_LIMIT][3],c=0;
        unsigned char raw[10];
        for(int j=0;j<10;j++){
            seed=1664525u*seed+1013904223u;
            raw[j]=spell[41+j][seed>>29];
        }
        raw[0]=57;if(pos>40)raw[1]=57;
        for(int j=0;j<columns;j++)a[j]=r->val[j];
        int reads=pos==1?r->pos:1;
        for(int h=0;h<8;h++){
            seed=1664525u*seed+1013904223u;
            ops[c++]=h<reads?'/':h==7||(seed>>29)<(unsigned)(it%7+1)?'p':'o';
            if(ops[c-1]=='p')for(int k=0;k<columns;k++)a[k]=mixByte(a[k],raw[h]);
        }
        for(int k=0;k<columns;k++){v[k][0]=a[k];v[k][1]=raw[8];v[k][2]=raw[9];}
        int extra=gap?(seed>>29)%3:0;
        int turns=(gap+extra+2)/3+(seed>>25)%(gap?6:3);
        for(int j=0;j<4*turns;j++){
            int slot=(j+1)%4;
            if(slot==3){ops[c++]='j';continue;}
            seed=1664525u*seed+1013904223u;
            int at=j-j/4-(slot==0)-extra;
            int cmd=at<0?'o':at<gap?'/':"ppp**ooo"[seed>>29];
            if(!slot&&at>=gap&&j+1==4*turns)cmd='p';
            ops[c++]=cmd;
            for(int k=0;k<columns;k++){
                int *u=&v[k][slot];
                /* Consecutive reads discard all but the last. */
                if(cmd=='/')a[k]=last->val[k];
                if(cmd=='*')a[k]=*u=ro(*u);
                if(cmd=='p')a[k]=*u=mixByte(a[k],*u);
            }
        }
        /* D is at 49. Any of the three folded words can supply
           the first indirect jump. */
        int base=c;
        for(int idx=0;idx<(longer||ok?3:1);idx++){
            int j=0;
            for(;j<columns;j++){
                t.dest[j]=v[j][idx]+1;
                if(t.dest[j]>=limit)break;
                int k=0;
                while(k<j&&(lane[k]==lane[j]||t.dest[k]!=t.dest[j]))k++;
                if(k!=j)break;
            }
            if(j!=columns)continue;
            c=base;
            if(!idx){ops[c++]='o';ops[c++]='o';ops[c++]='j';}
            if(idx==2)ops[c++]='o';
            ops[c++]='j';
            for(int k=1;k<WALKS&&pos+c<cap;k++){
                for(j=0;j<columns;j++)if(!(t.reach[k][t.dest[j]]&(1<<lane[j])))break;
                if(j<columns)continue;
                int p=pos+c;
                for(int b=k;b>1;b/=2)p++;
                if(p>=cap||(ok&&p-pos+1>=ok))break;
                t.start=k;t.tries=0;
                if(!connectLane(&t,0,t.dest[0],k))continue;
                memcpy(image+41,raw,10);
                for(int z=0;z<c;z++)image[pos+z]=code(pos+z,ops[z]);
                image[p]=code(p,'i');
                for(int b=k;b>1;b/=2){image[pos+c]=code(pos+c,b&1?'j':'o');c++;}
                if(!ok&&it+4096<budget)budget=it+4096;
                ok=p-pos+1;
                if(golf||ok<=10+4*((gap+2)/3))goto done;
                memcpy(saved,image,end);memcpy(image,start,end);
                break;
            }
        }
    }
    if(ok)memcpy(image,saved,end);
done:
    free(start);free(saved);free(ops);free(t.reach);return ok;
}
static void supply(int k,int offset){
    feed=allocate(MEM,sizeof *feed);
    for(int i=0;i<MEM;i++)feed[i]=-1;
    for(InputRow *r=inputs;r;r=r->prev)
        if(r->pos>offset&&r->pos-offset<=MEM)feed[r->pos-offset-1]=r->val[k];
}
static void drain(void){
    free(feed);feed=NULL;
}
enum { NORMAL_BEAM, NARROW_BEAM, FULL_BEAM, WIDE_BEAM, FAST_BEAM };
/* Count the preamble and selected arm, including the jump and
   the data-pointer transfer just before its first output block. */
static int stepsByPath[PATH_LIMIT];
#ifdef _OPENMP
#pragma omp threadprivate(stepsByPath)
#endif
/* Different selectors can land at the same pair of cursors.
   Only the bytes at or ahead of D can affect the search.
   Match those operands too, including any encrypted ones. */
typedef struct {
    int key[16],*input,limit;
    unsigned char *text,*suffix;
    Choice result;
#ifdef _OPENMP
    omp_lock_t lock;
#endif
} Arm;
static Arm arms[128];
static int armCount;
static void searchArm(Choice *best,Launch l,int end,int width,const unsigned char *text){
    int span=end>l.d?end-l.d:0;
    int limit=ceiling?ceiling:INT32_MAX;
    int used=feed?MEM:0;
    while(used>1&&feed[used-1]==-1)used--;
    int bytes=used*(int)sizeof *feed;
    int key[]={l.c,l.d,l.a,n,width,bytes,allowEOF,aligning,prospect,frontier,
               packing,refine,linked,span,encrypted,discard};
    Arm *a=NULL;
    int owner=0;
    if(n>=128&&l.c>=end&&!priceFile&&packing&&padRuns==4){
#ifdef _OPENMP
        #pragma omp critical(arms)
#endif
        {
            for(int j=0;j<armCount;j++){
                Arm *q=arms+j;
                if(!memcmp(key,q->key,sizeof key)&&!memcmp(text,q->text,n-1)&&
                   (!span||!memcmp(image+l.d,q->text+n,span))&&
                   (!bytes||!memcmp(feed,q->input,bytes))){a=q;break;}
            }
            if(!a&&armCount<128){
                a=arms+armCount++;owner=1;
                memcpy(a->key,key,sizeof key);
                a->text=memcpy(allocate(n+span,1),text,n-1);
                if(span)memcpy(a->text+n,image+l.d,span);
                if(bytes)a->input=memcpy(allocate(bytes,1),feed,bytes);
#ifdef _OPENMP
                omp_init_lock(&a->lock);
                omp_set_lock(&a->lock);
#endif
            }
        }
    }
#ifdef _OPENMP
    if(a&&!owner)omp_set_lock(&a->lock);
#endif
    /* A failure also rules out tighter ceilings. A successful
       walk is the same at every looser ceiling, since a ceiling
       stops a whole search and never selects individual states. */
    if(!a||owner||(a->result.len?limit<a->limit:limit>a->limit)){
        overlap(best,l.c,l.c-l.d,1,-end,width);
        if(!a)return;
        if(owner||!a->result.len){
            a->limit=limit;a->result=*best;
            if(best->len){
                a->result.steps+=end;
                a->suffix=memcpy(allocate(best->len-l.d,1),image+l.d,best->len-l.d);
            }
        }
    }else if(a->result.len){
        *best=a->result;
        best->steps-=end;
        for(int i=end;i<l.d;i++)image[i]=code(i,'i');
        memcpy(image+l.d,a->suffix,best->len-l.d);
    }
#ifdef _OPENMP
    omp_unset_lock(&a->lock);
#endif
}
static int layoutPaths(InputRow *r,InputRow *last,unsigned char (*s)[MEM],int *len,int *lane,int count,int pass,int common,int mode,int order){
    static const int seeds[][2]={{98,75},{98,74},{104,97},{104,58},{104,103},{98,75},{104,75},{76,74},{76,75},
        {76,97},{59,58},{104,103},{59,97},{76,97},{41,74}};
    int x=seeds[pass][0],y=seeds[pass][1];
    int gap=last->pos-r->pos,high=common||r->pos>7||gap>8||(gap&&pass&&!refine);
    int direct=order>=count;
    if(last->pos>12000||(direct&&high))return 0;
    memset(image,0,MEM);
    image[41]=57;image[51]=47;image[58]=x;image[59]=y;image[60]=57;
    image[56]=61;image[40]=93;image[52]=123;
    int pos=preamble(x,y,high?r->pos:0,s[0],common);
    if(!pos)return 0;
    int end=high?pos+48+4*((gap+2)/3):160,cap=high?end:31;
    if(end>=MEM)return 0;
    for(int j=160;j<end;j++)if(!image[j])image[j]=code(j,'o');
    /* With two branches the last transfer occupies at most cells
       121 and 122. Reserve them as operands for the first branch. */
    int small=refine&&!high&&count==2&&!order;
    if(small){
        image[121]=code(121,'j');image[122]=code(122,'i');end=121;
    }
    /* The final selector already jumps beyond the other launch
       sites. Use its landing as the first output path. Rotate
       one known operand to discard the input-dependent value. */
    if(direct&&count==3){
        image[53]=45;image[57]=118;
        for(int q=119;q<129;q++)image[q]=code(q,q==119?'i':q==124?'*':q==128?'j':'o');
        end=129;
        if(longer){
            /* The last walk may now extend through 122.
               Let D advance past those operands untouched. */
            while(end<133){image[end]=code(end,'o');end++;}
        }
    }else if(direct){
        assert(y==97);
        image[94]=code(94,'j');
        for(int q=95;q<=107;q++)image[q]=code(q,q==95?'*':(q-95)%3==2?'j':'o');
        end=109;
    }
    int floor=end;
    int fast=mode==FAST_BEAM,spread=0;
    for(int k=0;k<count;k++)if(fast&&len[k]>1000)spread=1;
    Atlas t=launchMap(pass,high,spread,x,y);
    for(int i=0;i<count;i++){
        int k=(i+order)%count;
        Launch l={0};stepsByPath[k]=0;
        if(direct&&!i){
            l=count==3?(Launch){end,end-10,ro(45),0}:(Launch){109,98,ro(x),0};
            encrypted=count==3?123:93;
        }else{
            /* Only the selected branch executes. Its operand stream
               can read unchanged glyphs from the preceding branches. */
            int cost=2*MEM;
            for(int e=end;e<=t.high&&e<cost;e++){
                Launch a=t.at[e+(longer&&i==2?MEM:0)];
                if(!longer&&direct&&i==2&&a.path>=(1u<<27))continue;
                if(a.d<(pass&&aligning!=2&&!fast?floor:end))continue;
                int price=e+(pass==3&&a.c-a.d>20?len[k]/6:0);
                /* Leave room for alternate spellings of the last
                   two writes without opening a long gap. */
                if(aligning==8&&i==count-1)price+=4*abs(a.c-a.d-10);
                if(prospect&&a.c-a.d>14)price+=(a.c-a.d)/3+len[k]/4;
                if(fast){
                    /* Keep D behind the output. Every untouched operand
                       gives the beam a choice of eight legal glyphs.
                       Crossing a gap costs only the pointer setup. */
                    int range=4*len[k],limit=spread?16000:1040;
                    if(range>limit)range=limit;
                    int shortfall=range-(a.c-a.d);
                    price=e+(shortfall>0?shortfall*(spread?4:14):0);
                    for(unsigned w=a.path;w>1;w>>=3)price+=spread?125:800;
                }
                if(price<cost){l=a;cost=price;}
            }
            if(!l.c){end=0;break;}
            /* The three i operands at 56, 40 and 52 land at 62, 94
               and 124. Align D to 58 before replaying the chosen walk. */
            int arm=direct?i-1:k;
            int entry=arm==0?62:arm==1?94:124,c=entry;
            for(int stop=c+(arm==2?5:1);c<stop;c++)image[c]=code(c,arm==1?'j':'o');
            int p=c;
            for(unsigned w=l.path;w>1;w>>=3)p+=3;
            stepsByPath[k]=p-entry+2;
            image[p]=code(p,'i');
            for(unsigned w=l.path;w>1;w>>=3){
                int h=w&7;
                p-=3;
                image[p]=code(p,"p*o"[h/3]);image[p+1]=code(p+1,"p*o"[h%3]);
                image[p+2]=code(p+2,'j');
            }
        }
        pathLiterals(s[k]+common,len[k]-common);
        Choice best={0};
        allowEOF=count==columns&&inputAt(last->pos+1,k)==F;
        if(count==columns&&!allowEOF&&inputAt(last->pos+1,k)>=0)supply(k,last->pos);
        if(small&&!i)end=123;
        locked=end;launchA=l.a;
        int width=longer?114:refine?144:aligning?38:prospect?72:28;
        if(mode==NARROW_BEAM)width=18;
        if(mode==FULL_BEAM)width=aligning?36:prospect?(n>1200?144:68):pass==3?84:pass?36:24;
        if(mode==WIDE_BEAM)width=128;
        if(aligning>=3)width=aligning==6?352:aligning==3?128:112;
        if(aligning>=7)width=n<50?80:256;
        if(fast)width=spread?(n>1000?14:32):48;
        /* Each later arm needs a write for every byte and an
           instruction between adjacent writes of different values. */
        ceiling=packedLimit;
        /* Once a complete layout fits, later exhaustive size trials
           must improve it. Leave the failure-sensitive probes alone. */
        if(golf&&mbSize&&(mode==FULL_BEAM||mode==WIDE_BEAM||aligning>=3||linked)
           &&(!ceiling||mbSize<ceiling))ceiling=mbSize;
        if(ceiling)for(int j=i+1;j<count;j++){
            int u=(j+order)%count;
            ceiling-=len[u]-common+1;
            for(int z=common+1;z<len[u];z++)ceiling-=s[u][z]!=s[u][z-1];
        }
        searchArm(&best,l,end,width,s[k]+common);
        /* Widen the final long path. There is no following block
           whose placement could be displaced by this search. */
        if(pass==3&&i==count-1&&n>2048&&(!best.len||mode==FULL_BEAM)){
            packing=8;
            overlap(&best,l.c,l.c-l.d,1,-end,n>3072?3*BEAM:2*BEAM);
            packing=6;
        }
        /* Some bytes cannot be reached from graphic operands alone.
           Drain a bounded stream and reuse the all-twos EOF value. */
        if(!best.len&&prospect>6&&feed&&inputs->val[k]==F){
            int pos=inputs->pos;
            for(InputRow *t=inputs;t&&t->val[k]==F;t=t->prev)pos=t->pos;
            drain();
            if(pos-last->pos<MEM-l.c-2){
                discard=pos-last->pos;
                allowEOF=1;launchA=F;
                overlap(&best,l.c,l.c-l.d,1,-end,76);
                discard=0;
            }
        }
        drain();locked=encrypted=ceiling=0;
        if(!(end=best.len))break;
        stepsByPath[k]+=best.len-l.c;
    }
    int route[PATH_LIMIT];
    for(int k=0;k<columns;k++)route[k]=direct?(lane[k]+2*count-order-1)%count:lane[k];
    if(!end)return 0;
    int delay=separate(pos,cap,r,last,route,end);
    if(!delay)return 0;
    for(int k=0;k<count;k++)stepsByPath[k]+=delay+(high?32+pos-(3*x+2):1);
    for(int j=0;j<160;j++)if(!image[j])image[j]=code(j,'o');
    return end;
}
/* A single stream of reads and writes can serve different replies.
   Take the earliest matching row to leave the most input for later
   writes. Compare after linking so a failed literal search cannot
   hide a shorter stream, or displace a better ordinary program. */
static unsigned char *filter;
static int filterSize;
static void tryFilter(int m,unsigned char (*s)[MEM],int *lane,int *len){
    if(!len[0]||len[0]+1>=MEM)return;
    for(int k=1;k<columns;k++)if(len[lane[k]]!=len[0])return;
    InputRow **row=allocate(MEM,sizeof *row);
    for(InputRow *t=inputs;t;t=t->prev)if(t->pos<MEM)row[t->pos]=t;
    int p=0;
    filter=allocate(MEM,1);
    for(int j=0;j<len[0];j++){
        int k=0;
        while(k<columns){
            if(row[p-j]&&row[p-j]->val[k]==s[lane[k]][j]){k++;continue;}
            if(p+len[0]-j+2>MEM){free(row);return;}
            filter[p]=streamOp(m,p,'/');p++;k=0;
        }
        filter[p]=streamOp(m,p,'<');p++;
    }
    free(row);
    filter[p]=streamOp(m,p,'v');filterSize=p+1;
}
static void finishFilter(unsigned char *out,int *size){
    if(filterSize&&filterSize<*size){
        memcpy(out,filter,filterSize);*size=filterSize;
        fprintf(stderr,"%s input filter, %d cells\n",backend,*size);
    }
    free(filter);filter=NULL;filterSize=0;
}
/* Tables and diagrams often change a few bytes in place. Count
   matches in the input that remains after the branch selector. */
static int edits(InputRow *last,unsigned char (*s)[MEM],const int *len){
    for(int k=0;k<columns;k++){
        int matches=0,j=len[k];
        InputRow *r=inputs;
        while(r&&r->val[k]==F)r=r->prev;
        if(!r)return 0;
        int pos=r->pos;
        for(;r&&r!=last&&j&&r->pos==pos;r=r->prev,pos--)
            matches+=r->val[k]==s[k][--j];
        if(matches<32||2*matches<len[k])return 0;
    }
    return 1;
}
static void swapPaths(unsigned char (*s)[MEM],int *len,int j){
    for(InputRow *t=inputs;t;t=t->prev){
        int v=t->val[j];t->val[j]=t->val[2];t->val[2]=v;
    }
    int u=len[j];len[j]=len[2];len[2]=u;
    unsigned char line[MEM];
    memcpy(line,s[j],MEM);memcpy(s[j],s[2],MEM);memcpy(s[2],line,MEM);
}
/* Each layout owns its code and scratch space. Compare finished
   layouts in their original order, independent of worker count. */
typedef struct {
    int pass,common,mode,order;
    int front,depth,align,pack,fine,link,wide;
    int len,steps[PATH_LIMIT];
} Trial;
static Trial planTrial(int p,int c,int m,int o){
    return (Trial){p,c,m,o,frontier,prospect,aligning,packing,refine,linked,longer,0,{0}};
}
static void searchPaths(Trial *jobs,int total,unsigned char *out,InputRow *r,InputRow *last,
                        unsigned char (*s)[MEM],int *len,int *lane,int count){
    int large=0;
    for(int k=0;k<count;k++)large+=len[k];
    Trial state=planTrial(0,0,0,0);
    int eof=allowEOF;
    /* Start the widest single-stream trials first. Workers still
       store each result in its original slot for stable tie breaks. */
    int order[20];
    assert(total<=20);
    for(int i=0;i<total;i++){
        int j=i;
        if(count==1&&large>200)
            while(j&&jobs[order[j-1]].order<jobs[i].order){order[j]=order[j-1];j--;}
        order[j]=i;
    }
#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic) if(total>1&&large>200) num_threads(workers())
#endif
    for(int job=0;job<total;job++){
        int i=order[job];
        Trial *t=jobs+i;
        unsigned char *old=image;
        Ins *input=src;
        int oldCap=imageCapacity,oldN=n;
        image=out+i*MEM;imageCapacity=MEM;
        if(!input)src=allocate(MEM,sizeof *src);
        if(!old)bfs=allocate(MEM*12,sizeof *bfs);
        frontier=t->front;prospect=t->depth;aligning=t->align;packing=t->pack;
        refine=t->fine;linked=t->link;longer=t->wide;padRuns=4;
        if(count==1){
            allowEOF=eof;
            pathLiterals(s[0],len[0]);
            if(!eof&&columns==1)supply(0,0);
            Choice best={0};
            overlap(&best,t->pass,t->common,1,t->mode,t->order);
            t->len=best.len;t->steps[0]=best.steps;
            drain();
        }else{
            t->len=layoutPaths(r,last,s,len,lane,count,t->pass,t->common,t->mode,t->order);
            memcpy(t->steps,stepsByPath,sizeof t->steps);
        }
        if(!old){free(bfs);bfs=initial;}
        if(!input)free(src);
        src=input;n=oldN;image=old;imageCapacity=oldCap;
    }
    frontier=state.front;prospect=state.depth;aligning=state.align;packing=state.pack;
    refine=state.fine;linked=state.link;longer=state.wide;allowEOF=eof;
}
static int direct(int m);
static int caseText(int m){
    if(!inputs->prev&&inputs->pos==1&&n<=256){
        int lo=256,hi=-1;
        for(int k=0;k<columns;k++){
            if(inputs->val[k]<lo)lo=inputs->val[k];
            if(inputs->val[k]>hi)hi=inputs->val[k];
        }
        if(hi<256){
            readLo=lo;readHi=hi;
            int picked=pickText(m);
            readLo=0;readHi=-1;
            if(picked)return 1;
            memset(image,0,MEM);
        }
    }
    if(columns>PATH_LIMIT)return 0;
    int len[PATH_LIMIT]={0},lane[PATH_LIMIT],count=0,ok=0,empty=1;
    unsigned char (*s)[MEM]=allocate(columns,MEM);
    InputRow *r=inputs;
    while(r->prev)r=r->prev;
    for(int k=0;k<columns;k++){
        if((len[count]=simulate(k,-1,s[count],2000000))<0){free(s);return 0;}
        if(inputAt(1,k)!=F)empty=0;
        int j=0;
        while(j<count&&(len[count]!=len[j]||memcmp(s[count],s[j],len[j])))j++;
        lane[k]=j;
        if(j==count)count++;
    }
    if(!empty)tryFilter(m,s,lane,len);
    /* A direct filter this short already beats the dispatch prefix. */
    if(filterSize&&filterSize<=len[0]+4){
        memcpy(image,filter,filterSize);
        if(m)mbSize=filterSize;else disSize=filterSize;
        free(s);return 1;
    }
    int same=count==1;
    if(count>3||(!same&&m!=1)){free(s);return 0;}
    /* Later known input can supply literals once the paths diverge. */
    InputRow *last=NULL,*first=r;
    if(!golf&&!same)r=firstInput;
    for(;;){
        for(InputRow *t=inputs;t&&t->pos>=r->pos;t=t->prev){
            int ok=1;
            for(int i=1;i<columns;i++)for(int j=0;j<i;j++)
                if(lane[i]!=lane[j]&&r->val[i]==r->val[j]&&t->val[i]==t->val[j])ok=0;
            if(ok)last=t;
        }
        if(last||first==r)break;
        r=first;
    }
    if(!last){free(s);return 0;}
    Ins *orig=src;
    int old=n;
    src=allocate(MEM,sizeof *src);
    if(same&&(m!=1||len[0]<30)){
        pathLiterals(s[0],len[0]);
        InputRow *save=inputs;inputs=NULL;emptyInput=empty;
        int reads=has[READ];has[READ]=0;
        ok=direct(m);
        inputs=save;emptyInput=0;has[READ]=reads;
    }else{
        initSpelling();frontier=golf;packing=6;padRuns=4;
        Trial jobs[20];
        unsigned char *out=allocate(20,MEM);
        if(same){
            Choice best={0};
            if(empty&&!golf&&len[0]>1024&&len[0]<9000){
                pathLiterals(s[0],len[0]);
                emptyInput=1;best.len=best.steps=best.score=MEM;
                distantBank(&best,58);
                distantBank(&best,94);
                emptyInput=0;
                if(best.len<MEM){mbSize=best.len;goto chosen;}
                best=(Choice){0};
            }
            allowEOF=empty;
            int reads=!empty&&columns==1;
            n=len[0]+1;
            int total=0;
            prospect=6;
            for(frontier=0;frontier<=golf;frontier++){
                jobs[total++]=planTrial(47,11,6,112);
                jobs[total++]=planTrial(46,9,5,148);
                if(reads){
                    aligning=1;jobs[total++]=planTrial(46,9,5,72);aligning=0;
                }
            }
            frontier=golf;
            if(golf&&n>48){
                refine=1;packing=10;
                jobs[total++]=planTrial(47,11,6,336);
                if(reads)jobs[total++]=planTrial(46,9,5,222);
                if(reads&&n>2048&&inputs->pos>1024&&n>=inputs->pos&&inputs->pos*2>n){
                    supply(0,0);
                    int matched=0;
                    for(int i=0;i<n-1;i++)if(feed[matched]==s[0][i])matched++;
                    drain();
                    if(4*matched>=3*inputs->pos)jobs[total++]=planTrial(46,9,5,478);
                }
                refine=0;packing=6;
            }
            if(golf&&n>48){
                linked=refine=1;packing=10;
                jobs[total++]=planTrial(47,11,6,244);
                linked=refine=0;packing=6;
            }
            int extra=total;
            if(golf&&(reads||empty)){
                linked=refine=1;packing=10;
                jobs[total++]=planTrial(46,9,5,172);
                jobs[total++]=planTrial(45,7,4,144);
                jobs[total++]=planTrial(48,13,7,128);
                linked=refine=frontier=prospect=0;
                packing=6;
                jobs[total++]=planTrial(47,11,6,96);
                jobs[total++]=planTrial(58,16,0,44);
                if(n<=256)jobs[total++]=planTrial(99,98,0,48);
                packing=8;jobs[total++]=planTrial(47,11,6,240);
                prospect=6;jobs[total++]=planTrial(46,9,5,160);
                if(reads){packing=6;aligning=1;jobs[total++]=planTrial(46,9,5,64);}
            }
            /* A decoder can beat even a hypothetical stream with
               one calculation between each pair of distinct bytes.
               Start with an ordinary path so a failed direct build
               still falls through to the register linker. */
            int firstJob=0;
            if(golf&&!priceFile&&old==len[0]+1&&has[OUT]==old-1&&!has[JMP]&&
               len[0]>=7000&&!firstOpen&&J==94*603+60){
                int least=len[0]+46;
                for(int i=1;i<len[0];i++)least+=s[0][i]!=s[0][i-1];
                if(least>14000){
                    searchPaths(jobs,1,out,r,last,s,len,lane,count);
                    firstJob=1;
                    if(jobs[0].len){
                        Ins *tmp=src;src=orig;n=old;
                        memcpy(image,out,mbSize=jobs[0].len);
                        compareReader(0);
                        src=tmp;
                        if(mbSize<least){pricedReplies=1;goto chosen;}
                        mbSize=0;
                    }
                }
            }
            searchPaths(jobs+firstJob,total-firstJob,out+firstJob*MEM,r,last,s,len,lane,count);
            for(int i=0;i<total;i++){
                if(i==extra&&!best.len)break;
                if(jobs[i].len)offer(&best,out+i*MEM,jobs[i].len,jobs[i].steps[0]);
            }
            if(!best.len){
                /* Retry the wider lag only when the compact beams fail. */
                frontier=golf;prospect=6;aligning=0;packing=6;
                Trial fallback=planTrial(99,98,0,48);
                searchPaths(&fallback,1,out,r,last,s,len,lane,count);
                if(fallback.len)offer(&best,out,fallback.len,fallback.steps[0]);
            }
            if(golf&&empty&&!priceFile&&len[0]>=50&&len[0]<=1024){
                pathLiterals(s[0],len[0]);
                emptyInput=1;reuseBank(&best,1);emptyInput=0;
            }
            mbSize=best.len;
        }else{
            unsigned char *saved=allocate(MEM,1);
            mbSize=0;
            int common=len[0];
            for(int k=1;k<count;k++){
                int j=0;
                while(j<common&&j<len[k]&&s[k][j]==s[0][j])j++;
                common=j;
            }
            int totalBytes=0,changes=0;
            for(int i=0;i<count;i++){
                totalBytes+=len[i];
                for(int j=1;j<len[i];j++)changes+=s[i][j]!=s[i][j-1];
            }
            int packed=0;
            if(golf&&!firstOpen&&(!nflags||inputs->pos>1)&&count==columns&&J==94*603+60&&totalBytes>=3900){
                int heap=isHeap,pointers=ptrTest;
                Ins *tmp=src;src=orig;n=old;
                pricedReplies=1;
                if(packedReplies(MEM)){
                    memcpy(saved,image,packed=mbSize);
                    packedLimit=packed;
                }
                src=tmp;mbSize=0;isHeap=heap;ptrTest=pointers;
            }
            int passes=common>=32?6:4;
            int extra=count==columns&&inputs->pos>last->pos+1?4:2;
            /* Complete each search before comparing it with the
               narrower path. Otherwise an early result can change
               the linked pass and lose a better final layout. */
            int bestSteps[PATH_LIMIT]={0};
            /* A packed reader avoids arm copies for long replies.
               Once it is competitive with straight-line emission, the
               high-cost overlapping sweeps are unlikely to save space. */
            int brief=inputs->pos<totalBytes/4;
            int estimate=totalBytes+(brief?9*changes/2:isHeap?15*changes/4:3*changes);
            if(packed&&packed<=estimate-2*common)mbSize=packed;
            else if(golf&&brief&&count==3&&changes>=4800){
                /* For long, densely changing replies prioritize the
                   extended direct launch. Put the shortest arm on
                   either side of the main walk to minimize gaps. */
                int first=0;
                for(int i=1;i<3;i++)if(len[i]<len[first])first=i;
                prospect=6;packing=10;frontier=refine=linked=longer=1;
                jobs[0]=planTrial(9,0,0,3+(first+2)%3);
                jobs[1]=planTrial(9,0,0,3+(first+1)%3);
                searchPaths(jobs,2,out,r,last,s,len,lane,count);
                for(int i=0;i<2;i++)if(jobs[i].len&&(!mbSize||jobs[i].len<mbSize))
                    memcpy(saved,out+i*MEM,mbSize=jobs[i].len);
                longer=linked=refine=0;
            }
            /* A later byte can sometimes distinguish all three paths
               without combining two input positions. */
            InputRow *selector=r;
            if(golf&&!mbSize&&!packed&&!nflags&&brief&&count==3&&columns==3&&
               r!=last&&last->pos<=7&&inputs->pos>=128&&totalBytes>=3900&&
               changes*4>totalBytes*3&&last->val[0]!=last->val[1]&&
               last->val[1]!=last->val[2]&&last->val[0]!=last->val[2])selector=last;
            /* Price a narrow copy alignment first. On large, scattered
               streams start with the linked search instead of sweeping
               every width of the same unaligned layouts. */
            if(golf&&!mbSize&&!nflags&&count==3&&columns==3&&inputs->pos>=128&&
               selector==last&&totalBytes>=3900&&estimate>=16000&&(!packed||packed>=20000)){
                prospect=packing=6;aligning=1;
                jobs[0]=planTrial(1,0,0,0);
                searchPaths(jobs,1,out,selector,last,s,len,lane,count);
                aligning=0;
                if(jobs[0].len>=20000){
                    if(packed&&packed<=jobs[0].len)mbSize=packed;
                    else memcpy(saved,out,mbSize=jobs[0].len);
                }
            }
            if(!mbSize)for(int search=golf;search>=golf-2;search--){
                if(search<0&&!mbSize)break;
                int found=0,full=search<0,fast=search==-2;
                packing=6;frontier=search>0;
                int trials=fast?2:passes+extra+(full?0:extra/2);
                for(int i=0;i<trials;i++){
                    int narrow=i>=passes+extra;
                    int j=narrow?passes+2*(i-passes-extra):i;
                    prospect=j>=passes?6:0;
                    aligning=j>=passes+2;
                    int pass=aligning?(j==passes+2?1:4):prospect?4+j-passes:j<4?j:j-2;
                    /* A different beam can land closer to the next arm. */
                    int mode=full?FULL_BEAM:narrow?NARROW_BEAM:NORMAL_BEAM;
                    if(fast){
                        pass=1+2*i;mode=FAST_BEAM;
                        packing=10;frontier=1;prospect=6;refine=r==last;
                    }
                    jobs[i]=planTrial(pass,j<4||prospect?0:common,mode,0);
                    if(fast)frontier=refine=0;
                }
                /* Only two of the layouts depend on failure of the
                   first beam. Reserve the narrow retries for a miss. */
                if(full)searchPaths(jobs,trials,out,r,last,s,len,lane,count);
                else{
                    searchPaths(jobs,1,out,r,last,s,len,lane,count);
                    int j=jobs[0].len?3:1;
                    searchPaths(jobs+j,passes+extra-j,out+j*MEM,r,last,s,len,lane,count);
                }
                for(int i=0;i<trials;i++){
                    if(!full&&found&&((i>0&&i<3)||i>=passes+extra))continue;
                    if(!full&&i>=passes+extra)searchPaths(jobs+i,1,out+i*MEM,r,last,s,len,lane,count);
                    int size=jobs[i].len;
                    found|=size;
                    if(!size)continue;
                    /* Retain the compact layout as a baseline. The
                       speed pass may not slow any of its input paths. */
                    int take=!mbSize||size<mbSize;
                    if(!golf&&mbSize&&full){
                        take=1;
                        for(int k=0;k<count;k++)if(jobs[i].steps[k]>bestSteps[k])take=0;
                    }
                    if(take){
                        memcpy(saved,out+i*MEM,mbSize=size);
                        memcpy(bestSteps,jobs[i].steps,sizeof bestSteps);
                    }
                }
                /* Once one complete layout fits, price the packed
                   reader before spending time on the remaining arms. */
                if(search>0&&totalBytes<3900&&mbSize>=13000&&!firstOpen&&!nflags&&!isHeap&&
                   count==columns&&J==94*603+60){
                    Ins *tmp=src;src=orig;n=old;
                    int limit=mbSize;
                    if(packedReplies(limit)){
                        limit=mbSize;
                        memcpy(saved,image,limit);
                    }
                    src=tmp;mbSize=packedLimit=limit;
                }
                if(full&&golf&&mbSize>=13000&&count==3&&count==columns){
                    /* A large final arm can exhaust the reachable landing
                       sites. Try both other choices for the last reply. */
                    int both=mbSize>=MAX;
                    for(int j=0;j<2;j++){
                        swapPaths(s,len,j);
                        /* A short last arm leaves room for a wider
                           search on the paths that precede it. */
                        int wide=8*len[2]<len[0]+len[1];
                        int total=0;
                        for(frontier=!both;frontier<=1;frontier++)
                        for(int q=0;q<3+wide*frontier;q++){
                            prospect=q?6:0;aligning=q>=2;packing=6;
                            jobs[total++]=planTrial(q?4:3,0,q==3?WIDE_BEAM:FULL_BEAM,0);
                        }
                        searchPaths(jobs,total,out,r,last,s,len,lane,count);
                        for(int i=0;i<total;i++)if(jobs[i].len&&jobs[i].len<mbSize)
                            memcpy(saved,out+i*MEM,mbSize=jobs[i].len);
                        swapPaths(s,len,j);
                    }
                    frontier=0;
                }
                if(!frontier)continue;
                /* The dispatch addresses are fixed, but the responses can
                   occupy memory in any order. Repack the gaps around
                   the next reachable pair of code and data addresses. */
                aligning=0;prospect=6;packing=6;
                int total=0;
                for(int order=1;order<count;order++)jobs[total++]=planTrial(4,0,NARROW_BEAM,order);
                if(count==columns&&edits(last,s,len)){
                    aligning=2;packing=8;
                    for(int pass=3;pass<=4;pass++)for(int order=0;order<count;order++)
                        jobs[total++]=planTrial(pass,0,0,order);
                }
                int backup=total;
                prospect=13;packing=8;aligning=0;
                if(!mbSize)for(int pass=4;pass<6;pass++){
                    frontier=pass==4;
                    jobs[total++]=planTrial(pass,0,0,0);
                }
                int first=0;
                for(int i=1;i<count;i++)if(len[i]<len[first])first=i;
                int start=total,pass=6,order=0;
                frontier=refine=1;prospect=6;packing=10;
                for(int k=6;k<9;k++)jobs[total++]=planTrial(k,0,0,k==8);
                for(int i=0;i<count;i++)
                    jobs[total++]=planTrial(count==2?2:6+i,0,0,count+(first+i)%count);
                searchPaths(jobs,total,out,r,last,s,len,lane,count);
                for(int i=0;i<total;i++){
                    if(i==backup&&start>backup&&mbSize){i++;continue;}
                    if(jobs[i].len&&(!mbSize||jobs[i].len<mbSize)){
                        memcpy(saved,out+i*MEM,mbSize=jobs[i].len);
                        if(i>=start){pass=jobs[i].pass;order=jobs[i].order;}
                    }
                }
                linked=1;total=0;
                jobs[total++]=planTrial(pass,0,0,order);
                longer=1;
                for(int i=0;i<count+1;i++){
                    int k=count+(first+(i?i-1:count-1))%count;
                    jobs[total++]=planTrial(!i?9:count==2?12:i==1?10:i==2?9:11,0,0,k);
                }
                searchPaths(jobs,total,out,r,last,s,len,lane,count);
                for(int i=0;i<total;i++)if(jobs[i].len&&(!mbSize||jobs[i].len<mbSize))
                    memcpy(saved,out+i*MEM,mbSize=jobs[i].len);
                longer=linked=refine=0;
            }
            /* On long input-dependent arms, rank copies against the
               best remaining alignment instead of forcing a read. */
            if(golf&&mbSize>=20000&&count==3&&columns==3&&selector==last&&inputs->pos>=128){
                int first=0;
                for(int i=1;i<3;i++)if(len[i]<len[first])first=i;
                int trials=0;
                prospect=6;packing=10;frontier=refine=linked=longer=1;
                if(inputs->pos>=2048){
                    aligning=3;
                    jobs[trials++]=planTrial(9,0,0,3+(first+1)%3);
                    jobs[trials++]=planTrial(9,0,0,3+(first+2)%3);
                }
                /* Reserve separate maps for closer data cursors. */
                aligning=4;jobs[trials++]=planTrial(13,0,0,4);
                aligning=5;jobs[trials++]=planTrial(13,0,0,5);
                aligning=6;jobs[trials++]=planTrial(14,0,0,5);
                aligning=7;
                jobs[trials++]=planTrial(14,0,0,5);
                if(inputs->pos>totalBytes)jobs[trials++]=planTrial(13,0,0,4);
                if(brief)jobs[trials++]=planTrial(13,0,0,5);
                if(selector!=r){
                    aligning=8;jobs[trials++]=planTrial(14,0,0,5);
                }
                searchPaths(jobs,trials,out,selector,last,s,len,lane,count);
                for(int i=0;i<trials;i++)if(jobs[i].len&&jobs[i].len<mbSize)
                    memcpy(saved,out+i*MEM,mbSize=jobs[i].len);
                longer=linked=refine=0;
            }
            if(!mbSize)mbSize=packed;
            memcpy(image,saved,mbSize);free(saved);
            for(int j=0;j<15;j++)for(int k=0;k<32;k++)free(maps[j][k].at);
            memset(maps,0,sizeof maps);
        }
chosen:
        while(armCount){
            Arm *a=arms+--armCount;
#ifdef _OPENMP
            omp_destroy_lock(&a->lock);
#endif
            free(a->input);free(a->text);free(a->suffix);
            *a=(Arm){0};
        }
        free(out);
        frontier=aligning=prospect=padRuns=packing=allowEOF=0;
        ok=mbSize!=0;
    }
    free(src);free(s);src=orig;n=old;
    if(!ok)memset(image,0,MEM);
    return ok;
}
