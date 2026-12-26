/* Copyright (C) 2026 Nunziante Immediata. GNU GPL version 3 only. */
static int carry(int n){int k=0;while(n%3==2)n/=3,k++;return k;}
/* Dis. Each register is followed by a '*' so one instruction restores
   D to 43. The third cell in each pair both restores D and encodes the
   carry for advancing the allocation pointer. */
static const char glyph[]="*^>|{}_!";
static int sub(int a,int b){
    int s=0;for(int p=1;p<MEM;p*=3,a/=3,b/=3)s+=p*((a%3+3-b%3)%3);return s;
}
static int plus(int a,int b){return sub(a,sub(0,b));}
enum {SHORT=68, ROW=300, BRANCHES=2*ROW-1, NO=1300-2*ROW};
static int fastCarry,MAIN,loopBase,compactHeap,expandD,genD;
enum {BANK_INIT=1,BANK_CODE,BANK_TAIL};
static int seedD,cursorD,banksD,packD,tailEntry;
static int scoring,ip,dr[128],pool,stackTop,needStack;
static int dconst[MEM],bitAddr[MAXFLAGS+1],firstLiteral;
/* A trial register permutation can be longer than the winning one.
   Score its full length without writing beyond the target memory. */
static void glyphD(char c){
    if(ip<MEM)image[ip]=c;
    else if(!scoring||ip==INT32_MAX)full("Dis code exceeds memory");
    ip++;
}
static void raw(const char*s){while(*s)glyphD(*s++);}
static void gap(int k){assert(k>=0);while(k--)raw("_");}
/* From 43, _** follows the zero at 44 and '>' at 1 to reach 63.
   The pointer at 45 reaches 68 directly after a zero operation.
   Two adjacent operations can also skip the reset to 43 and walk
   forward from the first operand when that route is shorter. */
static int resume=-1,after;
enum {LARGE=MEM};
static int bankWidth;
static int largeCount,largeValue[520];
static int portal(int bank){return bank<6?5+bank:14+(bank-6);}
static void seek(int r){
    /* Once the loader has installed the three pointers, one extra
       jump replaces long walks across flags and literals. */
    if(banksD==BANK_TAIL&&r>=tailEntry&&r<43&&(packD||(resume==ip&&after==45))){
        if(resume!=ip||after!=45)raw("__*");
        raw("*");gap(r-tailEntry);return;
    }
    if(banksD==BANK_CODE&&r>=82&&r<LARGE){
        if(resume!=ip||after!=45)raw("__*");
        if(r>=116){raw("___*");gap(r-116);}
        else if(r>=104){raw("__*");gap(r-104);}
        else {raw("*");gap(r-82);}
        return;
    }
    if(resume==ip&&after==45&&image[45]!='*'){
        if(r>=SHORT&&r<LARGE){gap(r-SHORT);return;}
        if(r<43||r>=63)raw("_*");
    }
    if(r<43){raw("_*");gap(r-1);return;}
    if(r>=LARGE){
        int i=(r-LARGE)/2;
        if(resume==ip&&after>=LARGE&&r>=after&&r-after<6){
            ip--;gap(r-after);
        }else{
            raw("_*");gap(portal(i/bankWidth)-1);raw("*");gap(2*(i%bankWidth));
        }
        return;
    }
    int len=r>=SHORT?r-SHORT+3:r>=63?r-60:r-43;
    if(resume==ip && r>=after && r-after<len){ip--;gap(r-after);}
    else if(r>=63){
        raw(r>=SHORT?"__*":"_**");
        gap(r-(r>=SHORT?SHORT:63));
    }else gap(r-43);
}
static void act(int r,char c){seek(r);glyphD(c);raw("*");resume=ip;after=r+1;}
enum {BUF=46,LOOP=52,DEST=50,SRC=48,Z=44,ONE=54,SEED=56};
static int EQPAGE;
/* Keep byte hits separate from the leading EOF test. Its misses
   can reach any of the last 256 cells of the comparison page. */
static int eqAddr(int x){
    if(compactGolf&&x==F)return plus(EQPAGE,F);
    return EQPAGE+(lookup==2&&x!=F?-729:x%729);
}
static void zero(int r){act(r,'>');act(r,'|');}
static void z(void){act(Z,'>');}
static void readD(int r){z();act(r,'|');z();act(r,'|');}
static void immediate(int r,int x){
    /* Only a subtraction negates earlier trits. Rotations alone
       insert zero digits, and a leading run of zeros costs nothing. */
    int sign=0,live=0;
    for(int y=x;y;y/=3)sign^=y%3!=0;
    zero(r);
    for(int p=1;p<MEM;p*=3,x/=3){
        if(x%3){
            sign^=1;
            int a=((x%3==1)^sign)?ONE:58;
            /* The initial clear already left zero in A. */
            if(live)z();
            act(a,'|');z();act(a,'|');act(r,'|');live=1;
        }
        if(live)act(r,'>');
    }
}
/* Each run opens with a rotation, so it needs no initial clear.
   The 2+2+4 glyphs span every ten-trit word in three passes. */
static const int span[]={2,2,4},turns[]={2,2,0};
static uint32_t path[MEM],tmp[MEM];
static unsigned char subD[243][243];
static void words(void){
    if(path[0])return;
    for(int i=0;i<243;i++)for(int j=0;j<243;j++)subD[i][j]=sub(i,j);
    path[0]=1;
    for(int j=0;j<3;j++){
        int digits=3*span[j],count=1<<digits,group[4096],unique[4096],used=0;
        for(int k=0;k<count;k++){
            int v=ro(glyph[k>>(digits-3)]);
            for(int t=0;t<digits-3;t+=3)v=sub(v,glyph[(k>>t)&7]);
            group[k]=v;tmp[v]=k;
        }
        /* Equal group values have the same effect on every prefix.
           Preserve the final encoding, just as in the exhaustive loop. */
        for(int k=0;k<count;k++)if(tmp[group[k]]==(unsigned)k)unique[used++]=k;
        memset(tmp,0,sizeof tmp);
        for(int i=0;i<MEM;i++)if(path[i]){
            for(int u=0;u<used;u++){
                int k=unique[u],v=group[k],y=243*subD[v/243][i/243]+subD[v%243][i%243];
                for(int r=0;r<turns[j];r++)y=ro(y);
                tmp[y]=(path[i]<<digits)+k;
            }
        }
        memcpy(path,tmp,sizeof path);
    }
    for(int i=0;i<MEM;i++)assert(path[i]);
}
static void literal(int q,int x,int old){
    for(int i=0;i<4;i++)old=ro(old);
    uint32_t v=path[plus(x,old)];
    for(int i=7;i>=0;i--,v>>=3)image[q+i]=glyph[v&7];
}
/* Two adjacent subtractions produce -(x+y). When this directed
   graph visits every record in the same footprint, consume both
   glyphs in one walk. Otherwise use the wider difference graph. */
static int shortLink,quickBoot;
static void field(int from){
    int buffer=quickBoot?Z:BUF;
    int link=from==16;
    if(link&&shortLink){
        zero(buffer);seek(SRC);raw("*||");gap(16);raw("******");act(buffer,'|');return;
    }
    for(int j=0;j<(link?2:3);j++){
        int width=link?1:span[j];
        if(link&&!j)zero(buffer);else if(link)act(quickBoot?BUF:Z,'>');
        /* Put the two link glyphs first. A reset via the following
           record then sees a glyph or its negation, never a rotation. */
        int pos=link?j:2+(from==4?8:from>=8&&from<12?from-4:from);
        seek(SRC);raw("*");gap(pos);
        for(int k=0;k<width;k++)raw(!link&&!k?">":"|");
        from+=width;
        if(from==12)gap(4);
        if(from==18)gap(16);
        raw(from==16||from==18?"******":"***");act(buffer,'|');
        if(!link)for(int r=0;r<turns[j];r++)act(buffer,'>');
    }
}
enum {RECORDS=121,DATA_D=2188,PER_PAGE=120,STRIDE=2187,PAGES=12};
static int install[PAGES*PER_PAGE],num,earlyD;
/* With an unconditional dispatch row the loader fits in the middle
   third of the first page. Put 40 records in its last third. */
static int startPageD(int p){
    return p?DATA_D+(p-earlyD)*STRIDE:DATA_D-729*earlyD;
}
static int firstRecordD(int p){return p?p*PER_PAGE-81*earlyD:0;}
static void initD(int q,int x){
    if(num>=PAGES*PER_PAGE)full("Dis installation table is full");
    install[num++]=q;mem[q]=x;
}
static int loaderBody(int at){
    /* The decoder rotates the buffer repeatedly. Put it one step
       from the reset position until the native thread starts. */
    int buffer=quickBoot?Z:BUF;
    if(quickBoot)image[45]='*';
    resume=-1;ip=at;
    raw("*");field(0);act(DEST,'|');
    field(8);seek(DEST);raw(expandD?"*|****":"*|***");
    field(16);for(int i=0;i<8;i++)act(buffer,'>');
    /* buffer holds the negative displacement. Subtract from SRC by
       negating the first difference. No second read of buffer is needed. */
    act(SRC,'|');act(quickBoot?BUF:Z,'>');act(SRC,'|');seek(LOOP);raw("^");
    return ip-at;
}
static int diff[2*RECORDS+1][RECORDS],orderD[PAGES][RECORDS],pages,enterD[PAGES];
/* A record is two units of nine cells. The spare half record at
   the end of each later page holds its incoming link. */
static int layoutD(int page,int count,int fast){
    if(count>RECORDS)error("Dis loader needs %d records, limit is %d",count,RECORDS);
    memset(diff,0,sizeof diff);
    for(int i=0;i<=2*RECORDS;i++)for(int a=0;a<8;a++)for(int b=0;b<8;b++){
        int next=sub(i,sub(fast?sub(0,glyph[a]):glyph[a],glyph[b]));
        if(next<2*RECORDS&&next%2==0)diff[i][next/2]=glyph[a]*256+glyph[b];
    }
    unsigned seed=1;
    for(int length=count;length<=(fast?count:RECORDS);length++)for(int run=0;run<(fast?(page?512:64):page?16:1);run++){
        int degree[RECORDS]={0},used[RECORDS]={0};
        for(int i=0;i<length;i++)for(int j=0;j<length;j++)degree[i]+=!!diff[2*i][j];
        int here=0;
        if(page){
            enterD[page]=2*length;
            int skip=run%16;
            for(;here<length;here++)if(diff[enterD[page]][here]&&!skip--)break;
            if(here==length)continue;
        }
        for(int j=0;j<count;j++){
            orderD[page][j]=here;used[here]=1;
            if(j==count-1)return DATA_D+18*length+9*(page!=0);
            int next=-1,best=0;
            for(int k=0;k<length;k++){
                if(diff[2*k][here])degree[k]--;
                if(!diff[2*here][k]||used[k])continue;
                seed=seed*1664525u+1013904223u;
                int score=degree[k]*256+(seed>>24)*(run%4);
                if(next<0||score<best)next=k,best=score;
            }
            if(next<0)break;
            here=next;
        }
    }
    if(fast)return 0;
    error("no Dis relocation path for %d records",count);
    return 0;
}
static void setupD(void){
    int loop=loopBase,data=startPageD(0);
    if(quickBoot)image[45]='*';
    resume=-1;
    ip=packD&&fastCarry&&firstLiteral<=124?128:packD?162:256;
    act(Z,'>');raw("**");act(Z,'|');act(SEED,'|');z();act(SEED,'|');
    /* 125 - 124 is one in F3. */
    act(58,'|');zero(ONE);readD(58);act(ONE,'|');
    /* Ternary 1 - 42 - 42 - 33 - 33 = 67. Consume scratch words
       37..39 and turn cell 45 into the shortcut to 68. */
    if(!quickBoot)raw("__*___|||*__|*");
    /* From 67, three tritwise subtractions leave 43, 65 and
       the low carry correction 12. The decoder replaces the first two. */
    if(expandD==2){seek(cursorD);raw("|_|_|*");}
    z();act(58,'|');immediate(LOOP,loop-1);immediate(SRC,data-1);if(quickBoot)zero(BUF);seek(LOOP);raw("^");
    if((packD||earlyD)&&ip>570)full("no room after Dis setup");
    assert(ip<NO);
}
static void loader(void){
    int loop=loopBase;
    setupD();
    /* Install in address order so the following cell still restores D. */
    for(int j=0;j<num;j++)for(int k=j+1;k<num;k++)if(install[k]<install[j]){int t=install[j];install[j]=install[k];install[k]=t;}
    words();
    /* Track both cells across records, including the link at each page end. */
    int dest=image[DEST],buf=quickBoot?0:image[BUF];
    for(int p=0;p<pages;p++){
        int start=firstRecordD(p),count=num-start;
        if(count>firstRecordD(p+1)-start)count=firstRecordD(p+1)-start;
        for(int j=0;j<=count;j++){
            int cross=j==count&&p+1<pages;
            int here=orderD[p][j],next=j<count?orderD[p][j+1]:here;
            int u=startPageD(p)+18*here;
            /* Redirect SRC itself. The decoder reads its displacement
               on the new page. Only the final record changes LOOP. */
            int q=cross?SRC:j==count?LOOP:install[start+j];
            int old=cross?u-1:j==count?loop-1:image[q];
            int value=cross?startPageD(p+1)+9*enterD[p+1]-1:j==count?(expandD?genD:MAIN)-1:mem[q];
            int addr=plus(q-1,dest);
            literal(u+2,addr,buf);literal(u+10,plus(old,value),addr);
            for(int i=u+6;i<u+10;i++){
                int x=image[i];image[i]=image[i+4];image[i+4]=x;
            }
            dest=q-1;here*=2;
            if(cross){u=value+1;here=enterD[p+1];next=orderD[p+1][0];}
            buf=sub(9*here,18*next);
            int step=j==count&&!cross?'*'*257:diff[here][next];
            assert(step);
            image[u]=step/256;image[u+1]=step%256;
        }
    }
    if(expandD==2){image[cursorD]='!';image[cursorD+2]='>';}
    num+=pages;
}
static void getD(int r){if(r=='N')z();else readD(dr[r]);}
static void movD(int to,int from){
    if(to==from)return;
    zero(dr[to]);
    if(from!='N'){
        act(dr[from],'|');z();act(dr[from],'|');act(dr[to],'|');
    }
}
static void indirect(int r,int side,char c){
    if(compactHeap)side=1;
    seek(dr[r]);raw("*");gap(side);glyphD(c);gap(1-side);raw("***");
}
static void loadD(int y,int r,int side){
    int d=y==r?dr['W']:dr[y];
    zero(d);indirect(r,side,'|');
    if(y==r)act(d,'|'); /* Keep the negated field until r is free. */
    z();indirect(r,side,'|');
    if(y==r){zero(dr[y]);act(d,'|');}
    act(dr[y],'|');
}
static void setD(int r,int side,int x){
    if(spinFull&&side&&r=='H')z(); /* Already cleared as the frontier. */
    else {indirect(r,side,'>');indirect(r,side,'|');}
    if(x!='N'){act(dr[x],'|');z();act(dr[x],'|');indirect(r,side,'|');}
}
/* The two dispatch rows normally occupy 300 cells apiece. */
static int *loc,nf,fixups[BRANCHES][2];
/* One row can be reached directly. Optional pointers just before
   it reach the other rows. A pointer costs one step plus its offset,
   and each skipped branch costs one or two steps. Allocate the cheapest remaining
   path to the most frequently referenced destination. */
static int freq[BRANCHES],rowD[BRANCHES],sideD[BRANCHES],startD[17],nshort,planned;
enum { MAX_SKIP=9 };
enum {STREAM_D=5};
static int strideD=9;
static int threaded,skipD,maxSkip,closedD;
static int maxShort=16,stepD,outlines;

/* Approximate the number of visits to a basic block by propagating
   a uniform entry weight, favouring the fallthrough of a conditional.
   Score the cost of each register exchange over the whole thread. */
static int heatD[MAX],weightedD;
static void staticHeat(void){
    static int ahead[MAX];
    weightedD=fastCarry&&packD&&!threaded&&!outlines&&n<MAX;
    if(!weightedD)return;
    for(int i=0;i<n;i++)heatD[i]=64;
    for(int k=0;k<10;k++){
        for(int i=0;i<n;i++)ahead[i]=64;
        for(int i=0;i<n;i++){
            int t=target(src[i]),cost=heatD[i];
            if(t){
                int pass=src[i].op==JMP?cost:cost*3/10;
                ahead[pc[t]]+=pass;cost-=pass;
            }
            if(i+1<n&&src[i].op!=HALT)ahead[i+1]+=cost;
        }
        memcpy(heatD,ahead,n*sizeof *ahead);
    }
}
static void routeD(void){
    int lengths[17]={0},order[BRANCHES];
    nshort=nf<4?0:nf<10?1:nf<18?2:nf<26?3:nf>180?16:nf>150?9:4;
    /* Each shortcut costs two relocations. Keep the first 50
       entries within 100 cells before using the larger rows. */
    /* In a packed row D lands on the next destination. Follow
       that address to the reset glyph there, then restore D to 43.
       The unused final cell also makes this safe at a row boundary. */
    stepD=packD||nf>50?1:2;
    int room=(nf<=50?100:BRANCHES)-stepD*nf;
    if(nshort>room)nshort=room;
    if(nshort>maxShort)nshort=maxShort;
    for(int k=0;k<nf;k++){
        int j=k;
        while(j>0&&freq[order[j-1]]<freq[k]){
            order[j]=order[j-1];j--;
        }
        order[j]=k;
    }
    for(int k=0;k<nf;k++){
        int best=nshort,cost=nshort+stepD*lengths[best];
        for(int u=0;u<nshort;u++){
            int t=u+1+stepD*lengths[u];
            if(t<cost)cost=t,best=u;
        }
        rowD[order[k]]=best;
        sideD[order[k]]=stepD*lengths[best]++;
    }
    int addr=nshort;
    for(int j=nshort;j>=0;j--){
        startD[j]=addr;
        addr+=stepD*lengths[j];
    }
    planned=1;
}
static void db(int dst,int alt){
    /* An unconditional branch can reuse a matching first destination. */
    /* A conditional can dispatch straight through a following jump. */
    if(threaded&&alt>=0&&skipD<0){if(alt==1-skipD)alt=n;}
    else if(threaded&&alt>=0){dst=skipD?n:n+1;alt=skipD>1?n+3+skipD:skipD?n+1:n+2;}
    if(!threaded&&alt>=0&&src[dst].op==JMP&&!entry[dst])dst=pc[src[dst].a];
    int k=nf;
    if(packD||alt<0||outlines||threaded)for(k=0;k<nf;k++)if(fixups[k][0]==dst&&(alt<0||fixups[k][1]==alt))break;
    if(k>=BRANCHES)full("Dis branch table is full");
    if(k==nf){fixups[k][0]=dst;fixups[k][1]=alt;nf++;}
    if(!planned)freq[k]++;
    /* D=43 follows zero at 44 to 1. D=1360 uses its mask of
       78 to reach 79. One further step selects the dispatch table. */
    /* Output advances D just like the first skip. */
    raw(alt==-2?"{*_*":"_*_*");
    gap(rowD[k]);
    if(rowD[k]<nshort)raw("*");
    gap(sideD[k]);
    raw("^");
}
static void ifD(int r,int branch,int fall){
    seek(dr[r]);raw("*__***");db(fall,branch);
}
/* The heap grows up and the stack grows down over the same slots.
   The glyph selects a pair of masks for increment and decrement.
   Two reads restore the mask while leaving its value in A. */
static int slowCarry,carryEnd;
static void advance(int r,int back){
    if(fastCarry){
        /* The local zero and selector lead straight back to this mask. */
        z();seek(dr[r]);raw(back?"*_**___|>**___|_***":"*__**_|__>**_|*");
    }else for(int i=0;i<2;i++){
        z();seek(dr[r]);
        if(threaded==STREAM_D){raw("*");gap(strideD-1);raw("*");}
        else raw(!back?"*__*":compactHeap?"**":"*_*");
        raw(back||threaded==STREAM_D?"*___|*":"*_|*");
    }
    act(dr[r],'|');z();act(dr[r],'|');
}
static int finalPair;
static void pairD(int y,int a,int b,int j){
    if((firstOpen||has[CAR])&&(!firstOpen||a!='M'))setD('H',0,a);
    if(firstOpen||has[CDR])setD('H',1,b);
    movD(y,'H');if(spinFull||scoring||j!=finalPair)advance('H',0);
}
/* Byte comparison uses a displaced ternary subtraction. Ordinary
   differences land on page 79. EOF lands on page 2. Only the zero
   offset of either page contains the alternate dispatch glyph. */
static int allocD(int *slot);
static int constant(int value){
    if(dconst[value])return dconst[value];
    if(firstLiteral>=82){
        if(largeCount>=26*bankWidth)full("too many Dis literals");
        int q=LARGE+2*largeCount;
        largeValue[largeCount++]=value;
        return dconst[value]=q;
    }
    int q=allocD(&firstLiteral);
    dconst[value]=q;initD(q,value);
    return q;
}
/* Several identical writes require only one accumulator load.
   Every even offset from 4 through 12 reaches a reset glyph. */
static int outputD(int i){
    int end=i+1;
    while(!threaded&&end<n&&!entry[end]&&src[end].op==src[i].op&&src[end].a==src[i].a)end++;
    int left=end-i;
    while(left){
        int width=left>=12?12:left<=4?4:left+(left&1);
        for(int q=0;q<width;q++)if(left){raw("{");left--;}else raw("_");
        raw("*");
    }
    if(loc)for(int q=i+1;q<end;q++)loc[q]=ip;
    return end-1;
}
/* With a single live field we can stride by two. The low trit
   either changes by 2 alone or carries into a run of higher trits.
   Seven masks have printable selectors. The remaining selectors are
   at 2187*t + 1 + (t even). Synthesize each predecessor from ten
   reusable glyphs and three rotations, then negate that selector.
   A full relocation for each of these would slow down startup. */
enum {RARE=63};
static int prepareD;
static void selectors(int begin){
    ip=begin;resume=-1;
    int a[10];
    for(int i=0;i<10;i++)a[i]=image[14+i]="!^|>*^}_*!"[i];
    for(int t=27-prepareD/RARE;t<=26;t++){
        int select[243]={1},x=t+(t%2==0?27:0);
        for(int i=0;i<10;i++){
            int old[243];memcpy(old,select,sizeof old);
            for(int j=0;j<243;j++)if(old[j]&&!select[sub(j,a[i])])select[sub(j,a[i])]=old[j]|(2<<i);
        }
        assert(select[x]);
        zero(BUF);raw("_*");gap(13);
        int v=0;
        for(int i=0;i<10;i++)if(select[x]&(2<<i)){raw("|");a[i]=v=sub(v,a[i]);}else raw("_");
        raw("_*");act(BUF,'|');
        for(int i=0;i<3;i++)act(BUF,'>');
        z();seek(BUF);raw("*|*");
    }
    assert(ip==begin+prepareD);
}
/* For programs too large to inline, keep the continuation in K.
   The stack must be unused. W remains free for aliased field loads.
   A negative bank value is a relocation, resolved after placement. */
static int body[MAX],finish[MAX],linkD[MAX];
static int retSlot[MAX];
static int addressD(int dest){
    if(!retSlot[dest]){
        if(largeCount>=26*bankWidth)full("too many Dis continuations");
        retSlot[dest]=LARGE+2*largeCount;
        largeValue[largeCount++]=-1-dest;
    }
    return retSlot[dest];
}
static void groupD(void){
    memset(retSlot,0,sizeof retSlot);
    int first[128][33]={0};
    memset(body,0,sizeof body);
    for(int i=0;i<n;i++)if(src[i].op==PAIR){
        int k=joinEnd(i);
        if(k<0)continue;
        int *p=first[src[i].a]+(k-i);
        if(!*p){*p=i+1;finish[i]=k;continue;}
        int f=*p-1;
        int j=0;
        for(;i+j<k;j++){
            Ins a=src[i+j],b=src[f+j];
            if(a.op!=b.op||a.a!=b.a||(a.op!=TEST&&a.b!=b.b)||a.c!=b.c)break;
        }
        if(i+j==k){finish[i]=k;body[i]=body[f]=*p;}
    }
}
/* When inlining overflows, put the program in three-cell slots.
   Two glyphs select a native action. The third is the same carry
   selector used for allocation. The last first glyph means jump,
   with a relocated pointer instead of the second glyph. */
/* Follow the existing carry pointers to reach one of eight rows.
   The reset glyph '*' already points to 43. Use the same offset
   in that row and the seven carry rows to select a column. */
static int carryRow(int i){
    if(i==1)return 1360;
    if(!threaded)return 1300+6*i+6*(expandD==2);
    return has[PAIR]&&dr['H']==SEED?(i==6?1310:1300+10*i):(i==6?1320:1312+8*i);
}
static int defsD[512],offsetD[MEM],opsD[MEM],countD,sizeD,tableD[8];
/* The last literal layout caches the common columns of adjacent
   lines in registers. A changed column costs one store. Replaying a
   prefix plus the varying final byte takes just one thread entry. */
enum { TEXT_D=6 };
static void textRows(void){
    Ins *v=allocate(2*n,sizeof *v);
    int last[4]={-1,-1,-1,-1},j=0;
    for(int i=0;i<n-1;){
        int k=i;
        while(k<n-1&&src[k].a!=10)k++;
        /* At most four loads, four writes, and two literals. */
        int w=k-i-1;
        if(j+(w>=1&&w<=4?2*w+2:k-i+1)>=MEM){
            free(v);full("Dis text thread too long");
        }
        if(w>=1&&w<=4){
            for(int r=0;r<w;r++)if(last[r]!=src[i+r].a){
                last[r]=src[i+r].a;
                region[j]=j;v[j++]=(Ins){LIT,90+r,last[r],0,0};
            }
            if(nphys<w)nphys=w;
            region[j]=j+w+(k<n-1);
            for(int r=0;r<w;r++)v[j++]=(Ins){WRITE,90+r,0,0,0};
            v[j++]=src[k-1];
            if(k<n-1)v[j++]=src[k];
        }else for(int r=i;r<=k&&r<n-1;r++){
            int a=j;
            v[j++]=src[r];
            if(r+2<k&&src[r+1].a==src[r].a&&src[r+2].a==src[r].a)
                while(r+1<k&&src[r+1].a==src[r].a&&j-a<8)v[j++]=src[++r];
            region[a]=j-1;
        }
        i=k+1;
    }
    region[j]=j;v[j++]=src[n-1];
    free(entry);entry=allocate(j>n?j:n,sizeof *entry);
    src=v;pc=allocate(1,sizeof *pc);n=j;classify();
}
static int operand(int i){
    return threaded>=3&&threaded<TEXT_D&&(src[i].op==BEQ||src[i].op==LIT);
}
static unsigned char skips[MEM];
static int threadEdge(int i){
    int j=region[i];
    return j>i&&src[j].op==JMP?0:target(src[j]);
}
static void planD(void){
    int freqD[512]={0};
    countD=sizeD=maxSkip=0;
    if(threaded==1){phrases();if(closedD)localLoops(region,opsD,offsetD,0);}
    else if(threaded!=TEXT_D)for(int i=0;i<n;i++){
        int f=src[i].op;
        region[i]=i;
        /* One native branch can guard a private move. Its true
           edge advances the thread, its false edge runs the move. */
        if(threaded==3&&(f==BUMP||f==JBIT)&&pc[src[i].b]==i+2&&
           !entry[i+1]&&src[i+1].op==MOV)region[i]++;
    }
    /* Resolve short branches backwards. A grouped action can end
       in a test whose own jump takes another slot. Count the actual
       suffix, including jumps and literal operands, before sharing. */
    for(int i=0;i<n;i=region[i]+1)offsetD[region[i]]=i;
    int tail=0,fence=n;
    for(int j=n-1;j>=0;){
        int i=offsetD[j],t=threadEdge(i),k=0;
        if(t&&src[j].op!=JMP&&pc[t]>j+1){
            if(n>=MAX)k=pc[t]<=fence?tail-offsetD[pc[t]]:0;
            else k=pc[t]==j+2&&region[j+1]==j+1&&!target(src[j+1])&&!operand(j+1);
        }
        skips[i]=k<=MAX_SKIP?k:0;
        tail+=(src[i].op!=JMP)+operand(i)+(t&&!skips[i]);
        /* Keep ordinary tests and literal operands as boundaries. */
        if((target(src[i])&&src[i].op!=JMP)||operand(i))fence=i;
        offsetD[i]=tail;j=i-1;
    }
    for(int i=0;i<n;i=region[i]+1){
        offsetD[i]=sizeD;
        if(src[i].op!=JMP){
            int k=0;
            while(k<countD&&(skips[i]!=skips[defsD[k]]||!matchLoop(i,defsD[k],region,threaded>=3&&threaded<TEXT_D)))k++;
            if(k==512)full("Dis action table full");
            if(k==countD)defsD[countD++]=i;
            freqD[k]++;opsD[i]=k;sizeD+=operand(i)?6:3;
        }
        int skip=skips[i];
        if(skip>maxSkip)maxSkip=skip;
        if(threadEdge(i)&&!skip)sizeD+=3;
    }
    for(int i=0;i<n;i=region[i]+1)if(skips[i])
        assert(offsetD[pc[target(src[region[i]])]]==offsetD[i]+3*(1+operand(i)+skips[i]));
    /* Keep frequent actions in the glyph table. Each spilled
       occurrence costs an extra relocation in the loader. */
    if(countD>56)for(int k=0;k<48;k++){
        int b=k;
        for(int j=k+1;j<countD;j++)if(freqD[j]>freqD[b])b=j;
        if(b==k)continue;
        int x=defsD[k];defsD[k]=defsD[b];defsD[b]=x;freqD[b]=freqD[k];
        for(int i=0;i<n;i=region[i]+1)if(src[i].op!=JMP){
            if(opsD[i]==k)opsD[i]=b;else if(opsD[i]==b)opsD[i]=k;
        }
    }
}
/* The loader seed is restored before the first relocation.
   A live heap pointer may already have claimed it. */
static int columnD(void){return has[PAIR]&&dr['H']==SEED?19:13;}
static void fetchD(int j){
    seek(dr['Q']);raw("*");if(j)raw("_");raw("**");gap(columnD());raw("*");gap(j);raw("^");
}
static void threadD(void){
    movD('Q','A');db(n+4,-1);
    /* A conditional skips the following jump on its false path. */
    for(int k=maxSkip;k>=2;k--){
        loc[n+3+k]=ip;raw("**");advance('Q',0);
    }
    loc[n+1]=ip;raw("**");advance('Q',0);db(n,-1);
    loc[n+2]=ip;raw("**");advance('Q',0);
    loc[n+3]=ip;raw("**");loadD('Q','Q',1);db(n+4,-1);
    loc[n]=ip;raw("**");advance('Q',0);
    loc[n+4]=ip;raw("**");fetchD(0);
    for(int i=0;i*8<countD&&i<7;i++){
        tableD[i]=ip;raw("**");
        if(i==6&&countD>56){seek(dr['Q']);raw("*_^");}
        else fetchD(i+1);
    }
}
static void installD(int base){
    initD(dr['A'],base);
    for(int i=0;i<8;i++){
        initD((i?carryRow(i-1):43)+columnD(),129+8*i);
        if(i<7&&i*8<countD)initD(130+8*i,tableD[i]-1);
    }
    initD(130+8*7,loc[n+3]-1);
    for(int i=0;i<countD&&(i<48||countD<=56);i++)initD(131+8*(i%8)+i/8,loc[defsD[i]]-1);
    for(int i=0;i<n;i=region[i]+1){
        int q=base+offsetD[i],k=opsD[i],t=threadEdge(i);
        if(src[i].op!=JMP){
            /* Rare actions can jump via a relocated second cell.
               D then points to a carry selector, requiring one more reset. */
            if(countD>56&&k>=48){image[q+1]=glyph[6];initD(q+2,loc[defsD[k]]-1);}
            else {image[q+1]=glyph[k/8];image[q+2]=glyph[k%8];}
            q+=3;
            if(operand(i)){
                initD(q+2,src[i].op==BEQ?eqAddr(src[i].b):src[i].b);q+=3;
            }
        }
        if(t&&!skips[i]){image[q+1]=glyph[7];initD(q+2,base+offsetD[pc[t]]);}
    }
    for(int q=base;q<base+sizeD;q+=3){
        int k=carry(q/3);
        if(k>=7)initD(q+3,100+2*(k-7));else image[q+3]=glyph[k+1];
    }
}
/* For literal-heavy threads use an extra entry as the immediate.
   Advance exactly once, then read the second cell nondestructively. */
static void literalD(int i,int value){
    if(!operand(i)){readD(constant(value));return;}
    advance('Q',0);
    for(int k=0;k<2;k++){z();indirect('Q',1,'|');}
}
/* Two or eight stream selectors share one carry. The eighth symbol escapes
   to another selector, or pads the final position in a group. */
static int seqCode[16][8],lastColumn;
static int alphabetD[32],indexD[256],symbolsD,stopKey;
static unsigned char phrase[7][4],widthD[7],tokenD[4*MEM];
static int tokensD;
static void seqSelect(int k,int column){
    seek(dr['Q']);raw("*");gap(k);raw("**_*");gap(7+column);
}
static void seqDispatch(int k,int column){seqSelect(k,column);raw("^");}
/* A literal row shares the value across all eight columns. Two
   negations with zero restore the byte for its next use. */
static void seqByte(int k,int column){
    for(int j=0;j<2;j++){z();seqSelect(k,column);raw("|*");}
}
/* Each decimal position holds a pointer to a row. A row provides
   the sum with its successor, the printable byte and the two tests
   for carry and leading spaces. A blank becomes one at first carry. */
enum { D0=68,LF=64,RET=46,TRAIL=66,STOPD=26,SAVER=48,DEC=570,SHOW=652,HIDE=662,CARRYD=672,ENDD=682 };
static int digitMode,places;
static int patternD[7],bodyD[32],moreD[16],finalLF;
static int showD[5],hideD[5],stepDigit[5],resumeD,lfD,stopD;
static void digitRead(int slot,int offset){
    for(int t=0;t<2;t++){z();seek(slot);raw("*");gap(offset);raw("|*");}
}
static void digitTest(int slot,int offset,int d){
    seek(slot);raw("*");gap(offset);raw("*");gap(2*d);raw("^");
}
static void decimalD(void){
    movD('Q','A');db(n,-1);
    for(int k=0;k<strideD-1;k++){
        loc[n+k]=ip;raw("**");
        zero(SAVER);readD(10+2*k);act(SAVER,'|');
        seqDispatch(k,0);
    }
    loc[n+strideD-1]=ip;raw("**");advance('Q',0);db(n,-1);
    seqCode[7][0]=ip;
    if(!finalLF){raw("**");zero(TRAIL);readD(STOPD);act(TRAIL,'|');db(n+10,-1);}
    stopD=ip;raw("**!");
    /* Each phrase is a string of low bits with a leading sentinel.
       The suffix entered after incrementing shares its code. */
    memset(moreD,0,sizeof moreD);
    for(int k=0;k<7;k++)for(int x=patternD[k]>>1;x>1;x>>=1)moreD[x]=1;
    int slot=28;
    for(int i=2;i<16;i++)if(moreD[i]){
        if(slot==34)slot=80;
        if(slot>92)full("Dis phrase table is full");
        moreD[i]=slot;slot+=2;
    }
    for(int x=31;x>=2;x--){
        int use=x<16&&moreD[x];
        for(int k=0;k<7;k++)if(patternD[k]==x){seqCode[k][0]=ip;use=1;}
        if(!use)continue;
        bodyD[x]=ip;raw("**");
        zero(RET);readD(x<4?SAVER:moreD[x>>1]);act(RET,'|');
        db(n+9+(x&1),-1);
    }
    loc[n+10]=ip;raw("**");
    for(int i=places-1;i>=0;i--){
        if(i)digitTest(D0+2*i,5,i);
        showD[i]=ip;
        if(i)raw("*");
        digitRead(D0+2*i,2);raw("{****");
        hideD[i]=ip;raw("*");
    }
    seek(TRAIL);raw("^");
    lfD=ip;raw("*");readD(LF);raw("{****");
    loc[n+9]=ip;
    for(int i=0;i<places;i++){
        stepDigit[i]=ip;raw("**");
        digitRead(D0+2*i,0);act(D0+2*i,'|');
        digitTest(D0+2*i,4,i);
    }
    resumeD=ip;raw("*");seek(RET);raw("^");
}
static void decimalRows(void){
    for(int i=0;i<11;i++){
        int q=DEC+6*i;
        int next=i==10?1:(i+1)%10;
        initD(q,plus(q-1,DEC+6*next-1));
        initD(q+2,'0'+i);
        initD(q+4,(i?ENDD:CARRYD)-1);
        initD(q+5,(i==10?HIDE:SHOW)-1);
    }
    for(int i=0;i<places;i++){
        initD(D0+2*i,DEC+(i?60:0)-1);
        if(i){
            initD(SHOW+2*i,showD[i]-1);
            initD(HIDE+2*i,hideD[i]-1);
        }
        initD(CARRYD+2*i,(i+1<places?stepDigit[i+1]:resumeD)-1);
        initD(ENDD+2*i,resumeD-1);
    }
    for(int k=0;k<strideD-1;k++)initD(10+2*k,loc[n+k+1]-1);
    for(int i=2;i<16;i++)if(moreD[i])initD(moreD[i],bodyD[i]-1);
    initD(LF,10);initD(TRAIL,lfD-1);if(!finalLF)initD(STOPD,stopD-1);
}
static void seqD(void){
    if(digitMode){decimalD();return;}
    movD('Q','A');db(n,-1);
    for(int k=0;k<strideD-1;k++){
        loc[n+k]=ip;raw("**");seqDispatch(k,k);
        if(symbolsD){
            /* Shorter phrases enter the common output sequence later. */
            int active=0;
            for(int j=tokensD?3:0;j>=0;j--){
                int used=0;
                for(int i=0;i<symbolsD&&i<7;i++)if(!tokensD||widthD[i]==j+1){
                    seqCode[i][k]=ip;used=1;
                }
                if(used){raw("**");active=1;}
                if(active){
                    seqByte(k,tokensD||golf?9+2*j:-2);
                    if(j)raw("{****");
                }
            }
            db(n+k+1,-2);
            if(symbolsD<=7){
                if(k==lastColumn){seqCode[symbolsD][k]=ip;raw("**!");}
                continue;
            }
            seqCode[7][k]=ip;raw("**");
            if(k==strideD-2){db(n+strideD-1,-1);continue;}
            if(k==lastColumn){
                seqDispatch(k+1,tokensD?19:13);
                for(int i=7;i<symbolsD;i++)if(i!=stopKey)seqCode[i+1][5]=ip;
                raw("**");
            }
            seqByte(k+1,tokensD?17:11);db(n+k+2,-2);
            if(k==lastColumn){seqCode[stopKey+1][5]=ip;raw("**!");}
            continue;
        }
        for(int i=0;i<=2*nphys;i++){
            if(i==7){
                seqCode[7][k]=ip;raw("**");
                if(k==strideD-2){db(n+strideD-1,-1);break;}
                seqDispatch(k+1,8+k);
            }
            if(i==2*nphys&&k!=lastColumn)break;
            seqCode[i+(i>=7)][k]=ip;raw("**");
            if(i==2*nphys){raw("!");break;}
            int q=dr[90+i%nphys];
            if(i<nphys)readD(q);
            else {zero(q);act(Z,'}');act(q,'|');}
            db(n+k+1+(i>=7),i<nphys?-2:-1);
        }
    }
    loc[n+strideD-1]=ip;raw("**");advance('Q',0);db(n,-1);
}
static int seqTape(int base){
    int q=base,used[9]={0};
    if(base){
        initD(dr['A'],base);
        if(digitMode)decimalRows();
        for(int i=0;i<8;i++){
            /* The zero at 44 already points seven steps before row zero.
               The other selectors use the free cell before their masks. */
            /* A single literal fits two cells before its row. Leave
               space after the preceding halt selector for the reset. */
            /* The last extended row follows the setup at 256. */
            int row=!i?8:i==7&&tokensD&&symbolsD>7?570:tokensD?128+(symbolsD>7?21:17)*(i-1):!symbolsD||golf?128+16*i:132+18*(i-1);
            if(i)initD(carryRow(i-1)+1,row-8);
            if(symbolsD&&!digitMode){
                if(tokensD){
                    if(i<symbolsD&&i<7)for(int j=0;j<widthD[i];j++)
                        initD(row+9+2*j,phrase[i][widthD[i]-1-j]);
                }else if(i<symbolsD&&i<7)initD(row+(golf?9:-2),alphabetD[i]);
                if(i+7<symbolsD)initD(row+(tokensD?17:11),alphabetD[i+7]);
            }
            for(int j=0;j<8;j++){
                if(seqCode[i][j])initD(row+j,seqCode[i][j]-1);
                if(seqCode[i+8][j])initD(row+8+j+6*(tokensD&&symbolsD>7),seqCode[i+8][j]-1);
            }
        }
    }
    for(int i=0;i<(tokensD?tokensD+1:n);i++){
        if(q+3>=MEM)full("Dis stream too long");
        int k=tokensD?(i<tokensD?tokenD[i]:symbolsD):symbolsD?(src[i].op==HALT?symbolsD:indexD[src[i].a]):
              src[i].op==HALT?2*nphys:src[i].a-90+(src[i].op==READ?nphys:0);
        lastColumn=q%strideD;
        if(k>=7&&(!symbolsD||symbolsD>7)){
            image[++q]=glyph[7];
            if(q%strideD==strideD-1)i--;
            else{
                /* Only the last column needs a halt key. Any
                   extended literal absent there can donate its slot. */
                if(symbolsD&&k==symbolsD){
                    stopKey=k;
                    if(k==15){
                        for(k=7;k<15&&(used[lastColumn]>>(k-7)&1);k++);
                        if(k==15)full("no free halt key");
                        stopKey=k;
                    }
                }
                used[lastColumn]|=1<<(k-7);
                image[++q]=glyph[k-7];
            }
        }else image[++q]=glyph[k];
        if(q%strideD==strideD-1){
            q++;
            int b=carry(q/strideD-1);
            if(b<7)image[q]=glyph[b+1];else if(base)initD(q,100+2*(b-7));
        }
    }
    return q-base+1;
}
/* Start with three legal glyphs per row. Each triple after them
   updates x, y and z in a single sweep. The accumulator survives
   the walk between rows, so a later row may reuse an earlier mask. */
static const char *const masksD[]={
    "*!*>>_|_>_|>__|",
    "{>!>||>__|_|_|>|_|",
    "{{*_|||>>__|",
    "!*{>>||>__|>__|||>|__",
    "^>{_>_|_>|>_|_>|>_|>_|>_|_>__|_>__|_||>|__",
    "||||||_>_>__|>__>__>|_>__|>|||||_",
    "!_>|>|>||>>||>>__|_>>",
    ">_}|>>|>_|>>__|>>_|>__|_||>|__",
    ">!^|>>||>__||>__>_",
};
static int carryAddr(int i){return i<7?glyph[i+1]+1:101+2*(i-7);}
static void startCarry(void){
    if(quickBoot){
        /* The decoder used 44 as a buffer. Restore zero and build
           the shortcut to 68 before the first register walk. */
        image[45]='*';zero(Z);raw("_*");gap(13);raw("||||||*__|_*");image[45]='!';
    }
    static const int order[]={0,3,2,4,5,7,8,6,1};
    int d=0;
    for(int j=0;j<9;j++){
        int i=order[j],q=carryAddr(i);
        if(!d)seek(q);
        else if(q<d||q-d>24){raw("**");seek(q);}
        else gap(q-d);
        for(const char *p=masksD[i]+3;*p;p+=3){
            raw("*_");glyphD(p[0]);raw("_");glyphD(p[1]);glyphD(p[2]);raw("*");
        }
        d=q;
    }
    raw("**");carryEnd=ip;
}
static void emitD(void){
    int end=-1;
    int saved=-1,credit=0,guard=0;
    nf=0;resume=-1;
    ip=MAIN;raw("*");
    if(fastCarry)startCarry();
    /* The tail generator reaches its two low cursors through 3.
       Rotate that same pointer to 81 once before entering user code. */
    if(banksD)for(int i=0;i<7;i++)act(SHORT,'>');
    if(compactHeap)gap(prepareD);
    if(needStack)movD('K','D');
    if(threaded==STREAM_D){seqD();return;}
    if(threaded)threadD();
    int until=-1;
    for(int j=0;j<n;j++){
        if(threaded&&j>until){
            if(src[j].op==JMP)continue;
            until=region[j];
            if(defsD[opsD[j]]!=j){j=until;continue;}
            skipD=j<until&&(target(src[j])||src[until].op==JMP)?-until:skips[j];
            loc[j]=ip;raw(countD>56&&opsD[j]>=48?"***":"**");
        }
        else if(threaded&&skipD<0&&(target(src[j-1])||entry[j])){loc[j]=ip;raw("**");}
        Ins u=src[j];int a=u.a,b=u.b;
        /* Fallthrough paths already have D = 43. */
        if(!threaded){
            loc[j]=ip;
            if(u.op==JMP&&j&&!entry[j]&&(guard||target(src[j-1]))&&src[j-1].op!=JMP)continue;
            if(entry[j]||guard||(j&&target(src[j-1])))raw(stepD==1?"**":"*");
        }
        if(spinFull){
            if(entry[j])credit=0;
            if(u.op==POP)credit++;
            guard=(u.op==PAIR||u.op==PUSH)&&!credit;
            if(credit&&(u.op==PAIR||u.op==PUSH))credit--;
        }
        if(outlines&&body[j]){
            zero(dr['K']);readD(linkD[j]);act(dr['K'],'|');
            if(body[j]!=j+1){db(n+body[j]-1,-1);j=finish[j];continue;}
            loc[n+j]=ip;raw("**");end=finish[j];
        }
        if(j==end){raw("**");seek(dr['K']);raw("^");end=-1;continue;}
        switch(u.op){
        case MOV:movD(a,b);break;
        case CAR:case CDR:loadD(a,b,u.op==CDR);break;
        case SWAP:loadD(a,'K',0);setD('K',0,b);break;
        case PENDING:seek(dr[a]);raw("*__****");db(j+1,pc[b]);break;
        case SETLEFT:case SETRIGHT:setD(a,u.op==SETRIGHT,b);break;
        case PAIR:pairD(a,b,u.c,j);break;
        case PUSH:advance('K',1);setD('K',0,a);break;
        case POP:loadD(a,'K',0);advance('K',0);break;
        case OUT:
            if(a==40||a==41)getD(a);
            else if(!a){z();raw("_*");}else readD(constant(a));
            j=outputD(j);break;
        /* A flag alternates between 42 and -42 (75) in ternary.
           Its successor is either the usual reset or the true exit. */
        case FLIP:case BUMP:case JBIT:
            if(u.op!=JBIT){z();act(bitAddr[a],'|');}
            if(u.op!=FLIP){seek(bitAddr[a]);raw("***");db(j+1,pc[b]);}
            break;
        case IN:zero(dr['W']);act(Z,'}');act(dr['W'],'|');seek(dr['W']);raw("***");db(j+1,pc[a]);break;
        case TEST:ifD(a,end<0?pc[b]:end,j+1);break;
        case JMP:db(pc[a],-1);break;
        case HALT:raw("!");break;
        case READ:{
            /* Save the input in both destinations while A still holds it. */
            int test=!threaded&&j+1<n&&!entry[j+1]&&src[j+1].op==BEQ&&src[j+1].a==a;
            if(test)zero(dr['W']);
            zero(dr[a]);act(Z,'}');act(dr[a],'|');
            if(test){act(dr['W'],'|');saved=j+1;}
            break;
        }
        case WRITE:
            /* The preceding store leaves its value in A. */
            if(threaded||(scoring&&!freshRead(j))||entry[j]||!j||src[j-1].a!=a||
               (src[j-1].op!=READ&&src[j-1].op!=MOV&&src[j-1].op!=LIT&&
                src[j-1].op!=CAR&&src[j-1].op!=CDR))getD(a);
            j=outputD(j);break;
        case LIT:
            zero(dr[a]);
            if(operand(j)){literalD(j,b);act(dr[a],'|');}
            else if(b){int q=constant(b);act(q,'|');z();act(q,'|');act(dr[a],'|');}
            break;
        case ADJ:{
            int p=1;
            for(int i=0;i<abs(u.c);i++)p*=3;
            int delta=(p-1)/2;
            readD(constant(u.c>0?sub(0,delta):delta));
            act(dr[a],'|');z();act(dr[a],'|');break;
        }
        case SAME:
            movD('W',b);getD(a);act(dr['W'],'|');
            readD(constant(EQPAGE));act(dr['W'],'|');
            seek(dr['W']);raw("***");db(j+1,pc[u.c]);break;
        case TRIT:{
            int p=1;
            for(int i=0;i<b/3;i++)p*=3;
            movD('W',a);readD(constant(EQPAGE-(b/3+1)*729+p*(b%3)));
            act(dr['W'],'|');seek(dr['W']);raw("***");db(j+1,pc[u.c]);break;
        }
        case BEQ:
             if(saved!=j)movD('W',a);
             literalD(j,eqAddr(b));act(dr['W'],'|');
             seek(dr['W']);raw(compactGolf||expandD?"****":"***");db(j+1,pc[u.c]);break;
        }
        /* The next pair has a zero right field. Every slot above it
           has a nonzero backward carry. K+2 therefore tests collision
           without disturbing the live stack or comparing addresses.
           A preceding pop pays for one allocation in the same block. */
        if(spinFull&&u.op==PAIR){
            seek(dr['H']);raw("*_>****");seek(dr['H']);raw("*_|****");
        }
        if(guard){seek(dr['K']);raw("*_**__*");db(j+1,n);}
        if(threaded&&j==until&&!target(u)&&u.op!=HALT)db(n,-1);
    }
    if(spinFull){loc[n]=ip;raw("**");db(n,-1);}
}
/* Select short register walks by measuring the actual lowered program.
   Keep only improving exchanges. The boot scratch area is reusable. */
static int allocD(int *slot){
    if(*slot==56)*slot=60;
    if(*slot==62)*slot=64;
    if(spinFull&&*slot==64)*slot=66;
    if(banksD&&*slot==68)*slot=72;
    if(*slot==76&&(nflags||slot==&firstLiteral))*slot=78;
    if(*slot==80)*slot=82;
    if(*slot==94)*slot=104;
    if(*slot==124)*slot=128;
    /* A consumed first glyph can also be the reset path after the
       previous record. Keep all negated-glyph successors stable. */
    if(*slot==188)*slot=190;
    if(*slot==238)*slot=242;
    if(*slot>252)error("too many Dis register cells");
    *slot+=2;return *slot-2;
}
static long long costD(void){
    if(!weightedD)return ip;
    long long value=(long long)ip*128;
    for(int i=0;i<n;i++)value+=(long long)((i+1<n?loc[i+1]:ip)-loc[i])*heatD[i];
    return value;
}
static void placeD(const int *need){
    staticHeat();
    if(digitMode){
        dr['Q']=50;dr['A']=78;
        scoring=1;emitD();routeD();
        scoring=0;emitD();return;
    }
    int regs[41]={'K','W',0},count=2;
    for(int i=0;i<nphys;i++)regs[count++]=90+i;
    if(threaded)regs[count++]='Q';
    int slot=46;
    if(banksD){banksD=BANK_CODE;initD(68,3);initD(70,103);initD(71,115);}
    for(int i=0;i<count;i++)dr[regs[i]]=allocD(&slot);
    dr['H']=56;
    if(has[PAIR]&&slot<=64&&(packD||banksD||(!has[BEQ]&&!nflags))){
        dr['H']=spinFull?66:64;slot=dr['H']+2;
    }
    if(slot<64)slot=64;
    if(spinFull&&slot==64)slot=66;
    /* Keep a hot register and output literals near
       the shortcut even when a loop uses many counter bits. */
    if(!banksD&&nflags&&needStack&&nphys&&has[OUT]&&slot==64){
        dr[90]=SHORT;firstLiteral=SHORT+2;
        for(int i=0;i<n&&firstLiteral<SHORT+6;i++){
            int b=src[i].a;
            if(src[i].op==OUT&&b&&b!=40&&b!=41)constant(b);
        }
        slot=firstLiteral;
    }
    for(int i=1;i<=nflags;i++)bitAddr[i]=allocD(&slot);
    /* The low counter bits toggle most frequently. */
    if(!banksD&&nflags>=4&&bitAddr[1]==64){
        bitAddr[1]=68;bitAddr[2]=70;bitAddr[3]=64;bitAddr[4]=66;
    }
    int extras[]={'Y','M','D','(',')'};
    /* The empty-stack constant is read just once. */
    if(banksD)memcpy(extras,(int[]){'(',')','D','M','Y'},sizeof extras);
    else if(needStack&&slot==64){extras[0]='D';extras[2]='Y';}
    for(int i=0;i<5;i++)dr[extras[i]]=allocD(&slot);
    if(outlines)for(int i=4;i>=0&&!need[extras[i]];i--)slot=dr[extras[i]];
    if(threaded){
        dr['A']=allocD(&slot);
        if(slot>128)full("Dis registers overlap action table");
    }
    firstLiteral=slot;
    if(outlines){
        int heat[MEM]={0};
        for(int i=0;i<n;i++){
            Ins v=src[i];
            if(v.op==BEQ)heat[eqAddr(v.b)]++;
            if(v.op==LIT&&v.b)heat[v.b]++;
        }
        while(1){
            int best=0;
            for(int j=1;j<MEM;j++)if(heat[j]>heat[best])best=j;
            if(!best)break;
            constant(best);heat[best]=0;
        }
    }
    if(outlines)for(int i=0;i<n;i++)if(body[i])linkD[i]=addressD(pc[src[finish[i]].a]);
    /* Score complete register accesses before folding individual
       stores. Keep a single-use shortcut from moving a loop operand. */
    scoring=1;emitD();routeD();
    /* Without banked literals, two low pointer slots are free. */
    if(!largeCount){
        if(has[PAIR]&&dr['H']==56)dr['H']=5;
        else if(has[PAIR])regs[count++]='H';
        for(int j=0;j<count;j++)if(dr[regs[j]]==60)dr[regs[j]]=7;
    }else if((packD||banksD)&&has[PAIR])regs[count++]='H';
    /* Unused constants are additional candidates for short register walks. */
    for(int i=0;i<5;i++){
        int r=extras[i];
        if(!outlines&&!need[r]&&(r!='D'||!needStack))regs[count++]=r;
    }
    emitD();long long best=costD();
    for(int pass=0;pass<4;pass++){
        int changed=0;
        for(int i=count-1;i>=0;i--)for(int j=i-1;j>=0;j--){
            int a=regs[i],b=regs[j],x=dr[a],y=dr[b];
            /* The initial heap pointer must survive the loader. */
            if((a=='H'&&y>=BUF&&y<=58)||(b=='H'&&x>=BUF&&x<=58))continue;
            dr[a]=y;dr[b]=x;emitD();
            long long score=costD();
            if(score<best){best=score;changed=1;}
            else {dr[a]=x;dr[b]=y;}
        }
        if(!changed)break;
    }
    scoring=0;emitD();if(banksD)banksD=BANK_INIT;
}
/* Verify installed values before publishing either image. This
   simulates the loader only, independently of program input. */
static void verifyDis(void){
    static int loaded[MEM];
    for(int i=0;i<MEM;i++)loaded[i]=i<disSize?image[i]:0;
    int a=0,c=0,d=0,steps=0;
    while(c!=(fastCarry?carryEnd:compactHeap?MAIN+1+prepareD:MAIN)){
        if(++steps>(expandD==2?1200000:1000000)||c>=disSize||(!expandD&&d>=disSize))full("invalid Dis startup");
        switch(loaded[c]){
        case '^':c=loaded[d];break;
        case '*':d=loaded[d];break;
        case '>':a=loaded[d]=ro(loaded[d]);break;
        case '|':a=loaded[d]=sub(a,loaded[d]);break;
        case '_':break;
        default:error("unexpected Dis startup operation at %d",c);
        }
        c=(c+1)%MEM;d=(d+1)%MEM;
    }
    fprintf(stderr,"Dis   %d startup instructions, 3 runs per word\n",steps);
    if(compactHeap)for(int i=pool;i<stackTop;i+=2){
        int k=i%3?1+carry(i/3):0;
        int expected=k>=7?sub(0,">^|"[k-7]):glyph[k+1];
        if(loaded[i+3]!=expected)error("invalid Dis selector at %d",i+3);
    }
    if(fastCarry)for(int i=0,p=3;i<9;i++,p*=3){
        int q=carryRow(i),v=(3*p-3)/2;
        if(loaded[q+1]!=sub(0,v)||loaded[q+3]!=v||loaded[q+4])full("invalid Dis carry mask");
    }
    if(compactGolf&&(loaded[1]!=62||loaded[63]!=42||loaded[43]!=42||loaded[4]!=124))
        full("no compact Dis reset");
    if(expandD){
        for(int i=pool;i<stackTop;i+=3){
            int k=carry(i/3),g=k>=7?100+2*(k-7):glyph[k+1];
            if(loaded[i+3]!=g||(has[PUSH]&&loaded[i+5]!=g))full("invalid Dis carry");
        }
        if(loaded[stackTop+3]!=3)full("invalid Dis stack marker");
        /* A byte compared to EOF can land inside the retired
           decoder. Every source glyph must return D to 43. */
        for(int i=0;i<8;i++){
            int q=loaded[glyph[i]+1];
            if(q>=MEM-1||loaded[q+1]!=42)full("no Dis EOF reset");
        }
    }
    if(loaded[d]!=42||loaded[Z]||loaded[45]!=SHORT-1)error("invalid Dis entry state");
    for(int i=0;i<num-pages;i++){
        int q=install[i];
        if(expandD&&(q==cursorD||(expandD==2&&q==cursorD+2)||q==stackTop+3))continue;
        if(loaded[q]!=mem[q])error("Dis initializer mismatch at cell %d",q);
    }
}
/* Build nine slots at a time in the implicit zero tail. The
   cursor reads its own earlier output. Bias it by whole 2187-cell
   pages so carries below the sixth remain identical. Longer carries
   all select the same last mask for the ninth slot. */
static void expandTail(int yes){
    /* The word after the jump must still be a reset. Cell 82
       can hold a literal or the initial stack pointer. */
    int dual=expandD==2,Q=dual&&!mem[82]?81:packD&&firstLiteral<=84?84:97;
    int w=nshort+stepD*nf+2,base=2*6561;
    cursorD=dual?(largeCount?6:8):10;
    int data=dual?cursorD+2:BUF;
    if(w>62||largeCount>(dual?20:100)||firstLiteral>(dual?142:158)||pool>seedD-6)full("no Dis tail space");
    int v=cursorD+(dual?6:4);image[v]=glyph[1];image[v+2]=glyph[2];
    if(dual){
        base=(pool-seedD/9+2186)/2187*2187;
        if(seedD==14769)full("no shorter Dis carry prefix");
        image[cursorD]=43;image[data]=65;image[cursorD+4]='>';
        initD(data,seedD+2);
    }
    initD(cursorD,base+seedD/9);
    initD(stackTop+3,sub(glyph[1],3));
    /* A high miss visits 1, 63 and the carry row at 1360. */
    if(has[BEQ]){initD(26,NO-1);initD(EQPAGE+1,3);initD(1459,3);}
    for(int k=0;k<7+dual;k++){
        if(k<5)image[carryRow(k)+5]=glyph[k+3];
        else initD(carryRow(k)+5,k==5?100:102);
    }
    /* A register with no initial value is scratch until user code
       starts. Point the shortcut straight at the two cursors. */
    tailEntry=packD&&!nflags&&!mem[68]?cursorD:4;
    if(tailEntry!=4)initD(68,tailEntry-1);
    if(banksD||tailEntry!=4)banksD=BANK_TAIL;
    genD=ip=NO+w;resume=-1;
    raw("*");
    if(!dual){
        zero(BUF);readD(cursorD);act(BUF,'|');
        for(int i=0;i<8;i++)act(BUF,'>');
    }
    readD(v+2);seek(data);raw("*______|_|______|_|_****");
    readD(v);seek(data);raw("*|_||_|___|_||_|___|_||_|_**");
    gap(Q-63);raw("^");
    if(ip>=yes)full("no space after first Dis row");
    /* Two reads past the last slot reach 125 via the comparison
       marker or 1360 via wraparound at the end of memory. */
    ip=yes+w;resume=-1;
    initD(Q,ip-1);initD(Q-63+(has[BEQ]?125:1360),MAIN-1);
    raw("*");
    for(int i=0;i<2;i++){z();seek(cursorD);raw("*__**_____|*");}
    seek(data);raw("*");gap(24);raw("|_|****");
    if(dual){
        /* Add 27 via the ninth carry, cancelling its two low trits. */
        for(int i=0;i<2;i++){z();seek(cursorD);raw("*__**_____**_|*");}
        act(data,'|');z();act(data,'|');
        readD(cursorD+4);act(data,'|');z();act(data,'|');
    }
    for(int i=0;i<2;i++){z();seek(cursorD);raw("*__**_|*");}
    act(cursorD,'|');z();act(cursorD,'|');seek(LOOP);raw("^");
    if(banksD)banksD=packD?0:BANK_INIT;
    if(ip>=(dual?1306:1300))full("no space after second Dis row");
}
/* A conditional uses the dispatch table on both exits. Move a
   complete run of blocks into a gap without adding any transfers.
   Only move the suffix when the gap lies above the thread. */
static void fitD(int gapStart,int size){
    int a=0,b=0;
    for(int j=1;j<n;j++)if(loc[j]>=MAIN&&loc[j]<ip&&target(src[j-1])){
        int x=loc[j];
        if(ip-x<=size&&ip-x>b-a){a=x;b=ip;break;}
        if(packD||fastCarry)for(int k=j+1;k<n&&loc[k]>=MAIN&&loc[k]<ip&&loc[k]-x<=size;k++)
            if(target(src[k-1])&&loc[k]-x>b-a){a=x;b=loc[k];}
    }
    if(b==a)return;
    memcpy(image+gapStart,image+a,b-a);memmove(image+a,image+b,ip-b);
    /* Earlier moves can leave blocks in a gap above the heap.
       Only the still-contiguous part of the thread slides down. */
    for(int j=0;j<n+spinFull;j++)if(loc[j]>=a&&loc[j]<ip)
        loc[j]+=loc[j]<b?gapStart-a:a-b;
    ip-=b-a;

}
static int dis(void){
    /* Without a heap the adjacent ternary pages 0222 and 1000
       cover both ordinary bytes and the EOF displacement. */
    scoring=0;
    loc=allocate(outlines?2*n:n+4+MAX_SKIP,sizeof *loc);
    if(spinFull&&(threaded||outlines))full("checked Dis heap needs direct code");
    if(threaded==STREAM_D)sizeD=seqTape(0);else if(threaded)planD();
    EQPAGE=(!isHeap&&!firstOpen&&!has[TRIT])?26*729:79*729;
    /* The last pair needs no increment unless a back edge spans it. */
    finalPair=-1;
    for(int j=0;j<n;j++){
        int l=target(src[j]);
        if(src[j].op==PAIR)finalPair=j;
        if(l&&pc[l]<=finalPair)finalPair=-1;
    }
    int need[128]={0};
    for(int i=0;i<n;i++){
        int r[]={src[i].a,src[i].b,src[i].c};
        /* Ignore operands of field stores eliminated by pairD. */
        if(!firstOpen&&src[i].op==PAIR){
            if(!has[CAR])r[1]=0;
            if(!has[CDR])r[2]=0;
        }
        const char *p=ops[src[i].op].pattern;
        for(int j=0;p[j];j++)if(p[j]=='r')need[r[j]]=1;
        if(src[i].op==OUT&&(src[i].a==40||src[i].a==41))need[src[i].a]=1;
    }
    needStack=spinFull||isStack||firstOpen||need['K'];
    compactHeap=!spinFull&&!threaded&&isHeap&&!firstOpen&&!(has[CAR]&&has[CDR])&&
        (!has[SETLEFT]||has[CAR])&&(!has[SETRIGHT]||has[CDR]);
    if(expandD&&(has[TRIT]||has[SAME]))full("trit tables require full pages");
    if(expandD&&(compactHeap||need['Y']))full("incompatible Dis tail layout");
    earlyD=threaded==STREAM_D&&symbolsD!=0;
    MAIN=startPageD(0);prepareD=0;
    int shortPage,relaxed=0;
retry:
    shortPage=has[BEQ]&&EQPAGE<=26*729;
    loopBase=earlyD?730:has[BEQ]&&!shortPage&&!expandD?EQPAGE+730:1468;
    largeCount=num=planned=nshort=0;
    memset(dconst,0,sizeof dconst);memset(freq,0,sizeof freq);
    memset(rowD,0,sizeof rowD);memset(sideD,0,sizeof sideD);
    memset(mem,0,sizeof mem);memset(image,'*',MEM);
    image[0]='^';image[1]='>';image[39]='!';image[41]='*';image[42]='|';image[4]='|';
    image[45]='!';image[SEED]='}';image[58]='|';
    stackTop=has[BEQ]?eqAddr(0)-6-(has[TRIT]?6*729:0):59043;
    if(nflags)image[76]='|';
    bankWidth=outlines?6:20;
    if(outlines)groupD();
    fastCarry=!slowCarry&&!golf&&!threaded&&!compactHeap&&!spinFull&&has[PAIR]&&has[PUSH];
    quickBoot=fastCarry&&packD&&!has[BEQ];
    /* 1458 has just one nonzero trit, unlike 1467. Its successor
       is reserved only when an EOF comparison is present. */
    if(quickBoot)loopBase=1459;
    placeD(need);
    /* Both paths out of a conditional jump through the branch
       table. Put a whole suffix behind the decoder for free. */
    int endD=ip,limit=loopBase==1468||loopBase==1459?DATA_D:MEM;
    if(loopBase>DATA_D&&endD>loopBase)full("Dis program overlaps the heap");
    shortLink=0;
    int spare=loopBase+loaderBody(loopBase);
    if(earlyD&&spare>startPageD(0))full("Dis stream loader too large");
    assert(spare<=limit);
    ip=endD;
    if(!threaded&&!outlines){
        int start=570;
        /* The loader for page zero always begins with record zero.
           Measure its unused tail before packing the branch rows. */
        if(fastCarry&&packD){setupD();start=ip;ip=endD;}
        fitD(spare,limit-spare);
        if(fastCarry){
            /* The unused ends of both dispatch rows can hold whole
               basic blocks, reached via their existing branches. */
            int used=nshort+stepD*nf+2;
            if(used<ROW){
                fitD(NO+used,ROW-used);
                fitD(NO+ROW+used,ROW-used);
            }
            if(!has[BEQ])fitD(1366,92);
        }
        if(packD)fitD(start,NO-start);
    }
    /* When both dispatch rows no longer fit below the carry
       masks, give the first row the whole range and move the
       second just beyond the literal bank. Reserve its reset. */
    int end=ip+2*largeCount,yes=NO+ROW+(expandD==2?-64:40*expandD);
    if(nf+nshort>=ROW){yes=end;end+=nf+nshort+1;}
    int stride=threaded==STREAM_D?strideD:3;
    int tapeD=(end+stride-1)/stride*stride;
    if(threaded)end=tapeD+sizeD+4;
    pool=compactHeap?end+((stackTop-end)&1):(end+2)/3*3;
    /* A group needs an initializer only if its selector is in the
       live heap. Include the space taken by those initializers. */
    if(compactHeap){
        int low=end-prepareD,first=2;
        while(first<27&&low+RARE*(27-first)>2187*first-1-(first&1))first++;
        int cells=RARE*(27-first);
        if(largeCount>6*bankWidth||low+3*cells>=stackTop){
            compactHeap=0;MAIN=DATA_D;goto retry;
        }
        if(prepareD!=cells){prepareD=cells;goto retry;}
        if(pool<2187*(first-1))pool=2187*(first-1)|1;
    }
    /* With a leading zero trit, an EOF/byte mismatch lands on
       an implicit zero beyond the file. The extra '*' merges its
       path via cells 1 and 63 with the normal miss at 43. A hit
       takes the extra step via the fixed glyph at cell 4. */
    if(compactGolf){
        if(pool>=26*729-6)full("no compact Dis page");
        if(pool>=stackTop||EQPAGE-pool>735){
            EQPAGE=(pool+735)/729*729;goto retry;
        }
        initD(EQPAGE+1,3);
    }
    if(shortPage&&pool>=stackTop){EQPAGE=79*729;goto retry;}
    if(pool>=stackTop)full("Dis program overlaps the heap");
    /* A trial layout can extend past the final pool, including into
       a comparison page. Clear its entire tail before setting exits. */
    int stop=expandD?MEM:shortPage?28*729:has[BEQ]?loopBase:stackTop;
    memset(image+ip,'*',stop-ip);
    if(has[TRIT]){
        /* A displaced subtraction indexes one of six pages. A zero
           in the selected trit takes the ordinary equality exit. */
        for(int i=0,p=1;i<6;i++,p*=3)
            for(int j=0;j<729;j++)if(j/p%3==0)
                image[EQPAGE-(i+1)*729+j+1]='|';
    }
    if(lookup==2){
        for(int x=0;x<256;x++)if(hits[op(F,x)%729])
            image[sub(eqAddr(0),x)+1]='|';
        image[shortPage?27*729+1:1459]='|';
    }else if(lookup){
        for(int i=0;i<729;i++)if(hits[op(F,i)%729])
            image[sub(EQPAGE,i==728?F:i)+1]='|';
    }else if(has[BEQ])image[EQPAGE+1]=image[shortPage?27*729+1:1459]='|';
    for(int i=0;i<largeCount;i++){
        if(i%bankWidth==0)initD(portal(i/bankWidth),ip+2*i-1);
        int v=largeValue[i];initD(ip+2*i,v<0?loc[-1-v]-1:v);
    }
    if(threaded==STREAM_D)seqTape(tapeD);else if(threaded)installD(tapeD);
    if(quickBoot){
        if(largeCount>6*bankWidth)full("Dis boot literals overlap the constant bank");
        memcpy(image+14,"*^__!!",6);
    }
    if(threaded||isHeap)for(int i=0,p=compactHeap?1:stride;p<MEM;i++,p*=3){
        int q=i>=7&&compactHeap?sub(0,">^|"[i-7])+1:carryAddr(i);
        int row=carryRow(i);
        int delta=(p*3-stride)/2+2*compactHeap;
        initD(q,row-1);
        if(fastCarry){
            image[row+1]=masksD[i][0];image[row+3]=masksD[i][1];image[row+4]=masksD[i][2];
            if(i<7)image[row+5]=glyph[i+1];else initD(row+5,q-1);
        }else{
            initD(row+(threaded==STREAM_D?3:1),sub(0,delta));
            if(has[PUSH])initD(row+3,delta);
        }
    }
    /* The two exit paths reach different D values for a nil pointer
       or a closing parenthesis. Both select the second branch table. */
    if(!threaded&&!isHeap&&(has[IN]||has[TEST]||has[PENDING]||has[BEQ]||nflags)){initD(125,1359);initD(1361,78);}
    if(spinFull||has[PENDING]||has[TEST]||has[IN]||has[BEQ]||nflags)initD(compactHeap?27:80,yes-1);
    if(nf)initD(2,NO-1);
    if(has[PENDING])initD(36,2);
    if(has[TEST]||has[PENDING])initD(3,3);

    if(need['M'])initD(dr['M'],33);
    if(need['Y']){initD(dr['Y'],10);initD(11,0);initD(12,0);}
    if(has[PAIR])initD(dr['H'],pool);
    if(needStack)initD(dr['D'],stackTop);
    if(need[40])initD(dr[40],40);
    if(need[41])initD(dr[41],41);
    /* An unused car already contains the marker '!'. A fourth
       indirection distinguishes it from both nil and a real pointer. */
    seedD=14769;
    if(expandD==2){
        for(int b=10935;b>=2187;b-=2187){
            int d=(pool+32)/27*27;
            /* The first eight carries are already written when the
               ninth is looked up, even in the very first group. */
            while(b+d/9>=d+24*packD)d+=27;
            if(b+d/9>=pool&&d<seedD)seedD=d;
        }
    }
    if(compactHeap)for(int i=pool;i<stackTop;i+=2){
        int k=i%3?1+carry(i/3):0;
        if(k>=7)image[i+3]=">^|"[k-7];
        else image[i+3]=glyph[k+1];
    }
    else if(isHeap)for(int i=pool;i<(expandD?seedD:stackTop);i+=3){
        int k=carry(i/3);image[i+1]='!';
        /* Only the two rarest carry lengths need relocation. */
        if(k>=7){initD(i+3,100+2*(k-7));if(has[PUSH])initD(i+5,100+2*(k-7));}
        else image[i+3]=image[i+5]=glyph[k+1];
    }
    /* The zero path visits 1 and 63. Row+2 resets, 65 selects the true row. */
    if(spinFull){initD(pool+2,0);initD(65,carryRow(2)-1);}
    if(expandD)expandTail(yes);else if(needStack)initD(stackTop+3,3);
    for(int i=0;i<nshort;i++){
        initD(NO+i,NO-1+startD[i]);
        if(!earlyD)initD(yes+i,yes-1+startD[i]);
    }
    for(int j=0;j<nf;j++){
        int offset=startD[rowD[j]]+sideD[j];
        if(earlyD&&(NO+offset+2>=loopBase||fixups[j][1]>=0))full("Dis dispatch row too long");
        initD(NO+offset,loc[fixups[j][0]]-1);
        if(fixups[j][1]>=0)initD(yes+offset,loc[fixups[j][1]]-1);
    }
    /* Avoid a page crossing if a few fewer routing shortcuts suffice. */
    if(num>PER_PAGE&&num<=PER_PAGE+2*nshort&&nshort){maxShort=nshort-1;goto retry;}
    pages=(num+81*earlyD+PER_PAGE-1)/PER_PAGE;
    if(pages>PAGES)full("Dis stream page overflow");
    if(!pages)pages=1;
    int required=0;
    shortLink=num%PER_PAGE>=60||num%PER_PAGE==0;
    for(int p=0;p<pages;p++){
        int start=firstRecordD(p),count=num-start;
        if(count>firstRecordD(p+1)-start)count=firstRecordD(p+1)-start;
        int offset=layoutD(p,count+1,shortLink);
        if(!offset){shortLink=0;p=-1;continue;}
        if(earlyD&&!p&&offset>DATA_D+720)full("Dis first page full");
        required=offset-DATA_D+startPageD(p);
    }
    /* The decoder can only shrink. Keep the chosen suffix addresses. */
    if(shortLink)loaderBody(loopBase);
    if(MAIN<required||(packD&&MAIN>required&&!relaxed++)){MAIN=required;goto retry;}
    if(compactHeap)selectors(MAIN+1);
    ip=end;
    disSize=expandD?seedD+3:shortPage?28*729:isHeap||needStack||has[BEQ]?MEM:end;
    if(expandD)memset(image+disSize,0,MEM-disSize);
    loader();
    for(int i=0;i<disSize;i++)assert(image[i]&&strchr(glyph,image[i]));
    if(compactGolf)disSize=EQPAGE+3;
    verifyDis();free(loc);
    fprintf(stderr,"Dis   %d code cells, %d relocations\n",endD-MAIN,num);
    return isHeap?(stackTop-pool)/(compactHeap?2:3)-spinFull:0;
}


/* Merge frequent pairs while the dictionary fits in the seven
   single-cell selectors. The eighth terminates the stream. */
static void phrasesD(void){
    for(int i=0;i<symbolsD;i++){widthD[i]=1;phrase[i][0]=alphabetD[i];}
    for(int i=0;i<n-1;i++)tokenD[i]=indexD[src[i].a];
    tokensD=n-1;
}
static void mergeD(void){
    while(symbolsD<7){
        int count[7][7]={{0}},a=0,b=0,best=0;
        for(int i=1;i<tokensD;i++){
            int u=tokenD[i-1],v=tokenD[i];
            if(widthD[u]+widthD[v]<=4&&++count[u][v]>best)
                a=u,b=v,best=count[u][v];
        }
        if(!best)break;
        unsigned char *s=phrase[symbolsD];
        memcpy(s,phrase[a],widthD[a]);memcpy(s+widthD[a],phrase[b],widthD[b]);
        widthD[symbolsD]=widthD[a]+widthD[b];
        int q=0;
        for(int i=0;i<tokensD;i++){
            if(tokenD[i]==a&&i+1<tokensD&&tokenD[i+1]==b){
                tokenD[q++]=symbolsD;i++;
            }else tokenD[q++]=tokenD[i];
        }
        tokensD=q;symbolsD++;
    }
}
/* Compile a small output alphabet to a table built in place. Each pass
   visits D=34..126. Solve a column backwards, then pass the resulting
   accumulators to its neighbour. D=35 reloads A at every pass. */
static const unsigned char keysD[]="!*>^_{|}";
typedef struct {
    int a[18],at,stamp,budget,seen[MEM];
    unsigned char depth[MEM];
} SweepsD;
static int keyD(int x){return x>0&&x<=125&&strchr((const char*)keysD,x);}
static int columnInit(SweepsD *s,int x,int k){
    if(--s->budget<0)return 0;
    if(keyD(x)){image[s->at]=x;return 1;}
    if(!k||(s->seen[x]==s->stamp&&s->depth[x]>=k))return 0;
    s->seen[x]=s->stamp;s->depth[x]=k;
    for(int j=k-1;j>=0;j--){
        int a=s->a[j],z=243*subD[a/243][x/243]+subD[a%243][x%243];
        int op='|';
        if(!columnInit(s,z,j)){
            if(j!=k-1||!columnInit(s,x*3%MEM+x/19683,j))continue;
            op='>';
        }
        s->a[j]=x;image[94+95*j+s->at]=op;return 1;
    }
    return 0;
}
static unsigned drawD(unsigned *seed){
    *seed=(1664525u * *seed+1013904223u)&0xffffffffu;
    return *seed>>16;
}
static int bootTable(SweepsD *s,const int *goal,int k,unsigned seed){
    memset(image,'_',128+95*k);
    image[0]=image[95]='^';image[1]='}';image[34]='>';image[43]='!';
    image[2]=image[126]=image[127]='*';
    for(int j=0;j<k;j++){
        image[221+95*j]=image[222+95*j]='*';s->a[j]=0;
    }
    for(int i=35;i<=126;i++){
        if(i==43||i==95||i==126)continue;
        if(goal[i]>=0){
            s->stamp++;s->budget=20000;s->at=i;
            if(!columnInit(s,goal[i],k))return 0;
        }else if(i<=37||!(drawD(&seed)%4)){
            int b=image[i]=keysD[drawD(&seed)%8];
            for(int j=0;j<k;j++){
                int c=i==35?0:drawD(&seed)%4;
                if(c!=3){
                    image[94+95*j+i]=c?'|':'>';
                    b=s->a[j]=c?sub(s->a[j],b):ro(b);
                }
            }
        }
    }
    return 1;
}
/* A second token can be the literal subtrahend. Pick at most eight
   table entries covering the alphabet, including the stop word. */
typedef struct {int value[24],high[8],count,limit;uint32_t cover[24][8];} Palette;
static int colorsD(Palette *p,uint32_t mask,int used){
    if(!mask)return used;
    if(used==8||--p->limit<0)return 0;
    int j=0;while(!(mask>>j&1))j++;
    uint32_t tried[8];
    for(int i=0;i<8;i++){
        uint32_t bits=tried[i]=p->cover[j][i]&mask;
        int r=0;while(r<i&&(tried[r]&bits)!=bits)r++;
        if(r<i)continue;
        p->high[used]=plus(p->value[j],keysD[i]);
        int k=colorsD(p,mask^bits,used+1);
        if(k)return k;
    }
    return 0;
}
static int denseD(int size){
    Palette p={0};
    int number[257]={0},code[25][2];
    for(int i=0;i<n;i++){
        int x=i+1==n?256:src[i].a;
        if(number[x])continue;
        if(p.count==24)return size;
        p.value[p.count]=x==256?MEM-1:x;
        number[x]=++p.count;
    }
    int d=p.count<=8?1:2,span=n*d+(n*d+7)/8+1,rows=p.count;
    if(span+1000>(size?size:MEM))return size;
    if(d==1)memcpy(p.high,p.value,rows*sizeof(int));
    else{
        for(int j=0;j<p.count;j++)for(int i=0;i<8;i++){
            int h=plus(p.value[j],keysD[i]);
            for(int v=0;v<p.count;v++)if(keyD(sub(h,p.value[v])))p.cover[j][i]|=1u<<v;
        }
        p.limit=4096;rows=colorsD(&p,(1u<<p.count)-1,0);
        if(!rows)return size;
    }
    for(int i=0;i<p.count;i++){
        int j=0;
        while(d==1?p.high[j]!=p.value[i]:!keyD(sub(p.high[j],p.value[i])))j++;
        code[i+1][0]=keysD[j];code[i+1][1]=sub(p.high[j],p.value[i]);
    }
    /* Reading a table entry twice restores it. Each ninth cell
       selects the carry mask needed to advance the data pointer. */
    ip=0;raw("*");
    for(int i=0;i<=8;i+=d){
        for(int j=0;j<2;j++){
            if(!i||j)raw("_");
            raw(">*");gap(i);raw("**");gap(i==8?6:4);raw("|*");
        }
        if(i==8){raw("__|*_>|*_________^");break;}
        if(d==2){raw("__*");gap(i+1);raw("|**_____*");}
        raw("{");
    }
    unsigned char body[512];
    assert(ip<=(int)sizeof body);
    int len=ip;memcpy(body,image,len);
    words();
    SweepsD *s=allocate(1,sizeof *s);
    int goal[127],row[]={67,38,54,99,58,80,73,47};
    memset(goal,-1,sizeof goal);
    for(int i=0;i<8;i++){
        int r=row[i];
        goal[keysD[i]+1]=r-5;
        if(i<rows)goal[r]=p.high[i];
        goal[r+1]=goal[r+3]='*';
    }
    goal[44]=0;goal[46]=goal[53]='*';
    for(int k=7;k<=18;k++){
        int loop=126+k*95,ptr=(loop+len+8)/9*9;
        if(ptr+span>(size?size-1:MEM))break;
        int m=0;
        for(int i=ptr/9;i<=ptr/9+n*d/8;i++)if(carry(i)>m)m=carry(i);
        if(m>=8)break;
        goal[45]=ptr;goal[52]=loop-1;
        for(int i=0,w=27;i<=m;i++,w*=3)goal[row[i]+2]=w-9;
        int t=0;while(t<40&&!bootTable(s,goal,k,3117u*t+199))t++;
        if(t==40)continue;
        memcpy(image+loop,body,len);memset(image+loop+len,'_',ptr+1-loop-len);
        ip=ptr+1;
        for(int i=0;i<n;i++){
            int *v=code[number[i+1==n?256:src[i].a]];
            glyphD(v[0]);if(d==2)glyphD(v[1]);
            if(!(ip%9)||i+1==n)glyphD(keysD[carry((ip-1)/9)]);
        }
        assert(ip==ptr+span);
        memcpy(disImage,image,size=ip);break;
    }
    free(s);return size;
}
static int tapeLayouts(volatile int size){
    for(strideD=3;strideD<=9;strideD*=3){
        memset(seqCode,0,sizeof seqCode);
        if(!setjmp(overflow)){
            dis();
            if(!size||disSize<size)size=disSize,memcpy(disImage,image,size);
        }else free(loc);
    }
    return size;
}
/* Keep long phrases in the first seven slots. Up to eight more
   one-byte literals can share those rows via the escape selector.
   Prefer merges which remove intermediate symbols completely. */
static int phraseTape(int size,int distinct){
    enum { CAP=48 };
    unsigned char dict[CAP][4]={0};
    int len[CAP]={0},freq[CAP]={0};
    int total=n-1;
    for(int j=0;j<distinct;j++){dict[j][0]=alphabetD[j];len[j]=1;}
    unsigned char *data=allocate(total,1);
    for(int j=0;j<total;j++)freq[data[j]=indexD[src[j].a]]++;
    for(int t=distinct;t<CAP;t++){
        int count[CAP][CAP]={{0}},a=0,b=0,best=0;
        for(int i=1;i<total;i++){
            int u=data[i-1],v=data[i];
            if(len[u]+len[v]>4)continue;
            int c=++count[u][v];
            if(c<2)continue;
            int cut=(c*(1+(u==v))==freq[u])+(u!=v&&c==freq[v]);
            int score=c+(distinct>14?(n*cut):0);
            if(score>best)a=u,b=v,best=score;
        }
        if(!best)break;
        len[t]=len[a]+len[b];
        memcpy(dict[t],dict[a],len[a]);memcpy(dict[t]+len[a],dict[b],len[b]);
        int q=0;
        for(int i=0;i<total;i++){
            if(data[i]==a&&i+1<total&&data[i+1]==b){
                freq[a]--;freq[b]--;freq[t]++;
                data[q++]=t;i++;
            }else data[q++]=data[i];
        }
        total=q;
        int keys=0,wide=0;
        for(int i=0;i<=t;i++)if(freq[i]){keys++;wide+=len[i]>1;}
        if(keys>15||wide>7||keys<8)continue;
        int idx[CAP],cost=total;
        memset(idx,-1,sizeof idx);
        for(int j=0;j<keys;j++){
            int top=-1,h=0;
            for(int i=0;i<=t;i++)if(freq[i]&&idx[i]<0){
                int f=freq[i]+n*(len[i]>1);
                if(f>h){h=f;top=i;}
            }
            idx[top]=j;
            if(j<7){
                widthD[j]=len[top];memcpy(phrase[j],dict[top],len[top]);
            }else{alphabetD[j]=dict[top][0];cost+=freq[top];}
        }
        if(size&&cost+cost/8+2500>=size)continue;
        for(int i=0;i<total;i++)tokenD[i]=idx[data[i]];
        symbolsD=keys;tokensD=total;
        int before=size;
        size=tapeLayouts(size);
        /* Exchanging the last one-byte key moves the halt column. */
        if(keys==15&&widthD[6]==1)for(int j=7;j<15&&size==before;j++){
            for(int pass=0;pass<2;pass++){
                int tmp=phrase[6][0];phrase[6][0]=alphabetD[j];alphabetD[j]=tmp;
                for(int i=0;i<total;i++)
                    if(tokenD[i]==6||tokenD[i]==j)tokenD[i]^=6^j;
                if(!pass)size=tapeLayouts(size);
            }
        }
    }
    free(data);return size;
}
/* Give the shortest selectors to the most frequent literal bytes.
   Use the same stream reader as register I/O. */
static int traceDis(const unsigned char *,int,int);
static void literalTape(void){
    if(n<650||n>4*MEM||has[OUT]!=n-1||src[n-1].op!=HALT)return;
    int freq[256]={0},distinct=0;
    if(golf){
        memcpy(disImage,image,disSize);
        disSize=denseD(disSize);memcpy(image,disImage,disSize);
    }
    for(int i=0;i<n-1;i++)if(!freq[src[i].a]++&&++distinct>32)return;
    for(int j=0;j<distinct;j++){
        int x=0;
        for(int i=1;i<256;i++)if(freq[i]>freq[x])x=i;
        alphabetD[j]=x;indexD[x]=j;freq[x]=0;
    }
    volatile int size=disSize;
    memcpy(disImage,image,size);
    retry=1;threaded=STREAM_D;symbolsD=distinct;
    if(!golf&&size){
        if(n<MEM&&distinct<=14){
            strideD=9;memset(seqCode,0,sizeof seqCode);
            if(!setjmp(overflow)){
                dis();
                if(disSize<=size&&traceDis(image,disSize,0)<traceDis(disImage,size,0))
                    memcpy(disImage,image,size=disSize);
            }else free(loc);
        }
        goto done;
    }
    if(n<MEM&&distinct<=14)size=tapeLayouts(size);
    if(distinct<7){phrasesD();mergeD();size=tapeLayouts(size);}
    if(golf&&n>1700)size=phraseTape(size,distinct);
    if((tokensD=decimalTape(tokenD,99999))&&(!size||tokensD/4+DATA_D<size)){
        places=1;
        for(int i=tokensD-1;i>=10;i/=10)places++;
        finalLF=tokenD[tokensD-1]==3;
        if(!finalLF)tokensD--;
        else tokenD[tokensD-1]=1;
        for(int i=0;i<2;i++){widthD[i]=1;phrase[i][0]=i;}
        symbolsD=2;mergeD();
        for(int i=0;i<7;i++){
            int v=1;
            if(i<symbolsD)for(int j=widthD[i]-1;j>=0;j--)v=v*2+phrase[i][j];
            patternD[i]=v;
        }
        digitMode=1;symbolsD=7;
        size=tapeLayouts(size);
        digitMode=0;
    }
done:
    strideD=9;
    tokensD=symbolsD=retry=threaded=0;
    memcpy(image,disImage,disSize=size);
}
/* A Dis source ends in implicit zeroes. Drop an unused suffix only
   after a complete execution with a known control path. Unknown
   input contaminates data until a reset, and stops a pointer proof. */
static int traceDis(const unsigned char *b,int size,int trim){
    int steps=INT32_MAX,out=0;
    int *ram=allocate(MEM,sizeof *ram);
    int a=0,c=0,d=0,limit=0;
    for(int i=0;i<size;i++)ram[i]=b[i];
    for(int step=0;step<20000000;step++){
        int x=ram[c],v=ram[d];
        if(c>=limit&&c<size)limit=c+1;
        if(x<0||(trim&&limit>=size))break;
        if(x=='!'||(x=='{'&&a==F)){
            if(trim)disSize=limit;
            else if(out==n-1)steps=step+1;
            break;
        }
        if(!trim&&x=='{'&&(out>=n-1||a<0||src[out++].a!=a%256))break;
        if(x=='}')a=(emptyInput||(inputs&&columns==1&&inputAt(1,0)==F))?F:-1;
        if(x=='^'||x=='*'||x=='>'||x=='|'){
            if(d>=limit&&d<size)limit=d+1;
            if(x=='^'||x=='*'){
                if(v<0)break;
                if(x=='^')c=v;else d=v;
            }else ram[d]=a=v<0||(x=='|'&&a<0)?-1:x=='>'?ro(v):sub(a,v);
        }
        c=(c+1)%MEM;d=(d+1)%MEM;
    }
    free(ram);return steps;
}
