/* Copyright (C) 2026 Nunziante Immediata. GNU GPL version 3 only. */
/* A second stage for full images. The decoding thread runs only during
   initialization. A source byte selects one of three or four ranges.
   The final thread uses the ordinary machine gates and field ports. */
enum {PCREG=23,TAPE=30100, IPTR=3, OPTR=4, VALUE=7, D1=38,TWO=39, STORE=40, RUN=53, BITS=41, SEEN=65};
/* At every address each interval must contain a legal glyph.
   Leave a second cell for the continuation of every exit. */
static const int ends3[]={61,89,126},ends4[]={56,79,102,126},*ends=ends3;
static const int outlet[]={29312,29328,29344,29360};
static int way[4],prefix22,sourceAt,outputAt,outputEnd,nTape,stagePeak;
static unsigned char tape[MEM];
static int result[MEM];
static void digit(int v){
    if(nTape>=MEM)full("compressed data exceeds memory");
    tape[nTape++]=v;
}
static int fastROM,romWidth,romTop,packedNumbers;
enum { PAIRS, SHORT_PAIRS, PHRASES, RUNS, BIGRAMS };
static int phrasePlan;
static int carryMask[10],advancePC,bridgePC,loopPages,loopRetry;
static void nextCell(int r,int g,int width){
    power(F);crazy(r);
    /* During allocation, skip the units trit for a stride of
       three. The first 19683 carry arms the bridge at 26244. The
       program counter stays within the final 19683-cell page. */
    int share=r==PCREG&&records==LOOPS,skip=0;
    if(share)power(H);
    for(int i=0;i<width;i++){
        if(share){
            if(!i){skip=fresh();branch(COUNT+19,skip);}
            if(i==1){int cont=fresh();jump(cont);mark(skip);flag(COUNT+19);mark(cont);}
            if(i==8)branch(COUNT+18,bridgePC=fresh());
            if(i==9)flag(COUNT+18);
        }
        /* The two loader pointers and the linear program cross the
           highest pivot at most once. No high carry flags are needed. */
        if(fourWay&&(r!=PCREG||linear)&&i==width-1){jump(carryMask[i]);break;}
        int next=fresh(),second=fresh();
        branch(g+2*i,next);
        branch(g+2*i+1,second);
        flag(g+2*i+1);jump(carryMask[i]);
        mark(second);flag(g+2*i);jump(carryMask[i]);
        mark(next);
    }
}
enum {STOP_CODE=23,LIT_CODE=24};
static int keys[LIT_CODE+1],wordFreq[MEM],symbols[MEM],readTrit,putWord;
static int sym(int x){
    if(x==EMPTY)return 0;
    if(x<0||x>F)full("invalid compressed word");
    return x;
}
static void encode(int x,int len){
    if(len){encode(x/3,len-1);digit(x%3);}
}
static int factored;
static int compact(void){return records==LOOPS||factored;}
static void decode(int d,int v){
    if(d==1&&v==2){jump(keys[LIT_CODE]);return;}
    /* Four-way tree for the loop decoder. Three leaves use two
       digits. The final leaf branches on a fourth digit. */
    if(compact()){
        if(d==3&&v==31){
            int eof=fresh();call(readTrit);branch(D1,eof);jump(keys[STOP_CODE-1]);mark(eof);jump(keys[STOP_CODE]);return;
        }
        if((d==2&&v<3)||d==3){literalA(keys[d==2?v:v-9]);jump(putWord);return;}
        if(d){
            int a=fresh(),b=fresh(),c=fresh();
            call(readTrit);branch(D1,a);branch(TWO,b);
            decode(d+1,4*v);mark(a);branch(TWO,c);decode(d+1,4*v+1);
            mark(b);decode(d+1,4*v+2);mark(c);decode(d+1,4*v+3);return;
        }
    }
    if((d==3&&v<15)||d==4){
        if(d==4)v-=30;
        if(v==STOP_CODE||(fourWay&&v==STOP_CODE-1)){jump(keys[v]);return;}
        literalA(keys[v]);jump(putWord);return;
    }
    int a=fresh(),b=fresh();
    call(readTrit);branch(D1,a);branch(TWO,b);
    decode(d+1,3*v);mark(a);
    if(fourWay&&!d)branch(TWO,prefix22);
    decode(d+1,3*v+1);mark(b);decode(d+1,3*v+2);
}
static void inflate(int limit){
    int normal=mem[exitData+6],old=peak-firstReturn;
    outputAt=BASE;outputEnd=pos;
    int total=outputEnd-outputAt;
    ends=fourWay?ends4:ends3;
    nTape=0;memset(wordFreq,0,sizeof wordFreq);memset(symbols,0,sizeof symbols);
    /* 000..112 select 15 common words. 1200..1221 select eight
       more, 1222 stops, and 2 introduces a full ten-trit word.
       With four ranges, 1221 escapes, 2 and 3 supply the common
       address prefixes 11 and 22. Read the other eight trits. */
    for(int i=outputAt;i<outputEnd;i++){
        result[i]=mem[i];wordFreq[sym(mem[i])]++;mem[i]=0;
    }
    for(int k=0;k<STOP_CODE-fourWay;k++){
        int best=0;
        for(int i=0;i<MEM;i++)if(wordFreq[i]>wordFreq[best])best=i;
        keys[k]=best;wordFreq[best]=0;symbols[best]=k+1;
    }
    int high3=factored;
recode:
    nTape=0;
    for(int i=outputAt;i<outputEnd;i++){
        int t=sym(result[i]);
        if(compact()&&symbols[t]){
            int k=symbols[t]-1;
            if(k<3){digit(0);digit(k);}else{digit((k+9)/16);digit((k+9)/4%4);digit((k+9)%4);}
        }else if(symbols[t]){int k=symbols[t]-1;encode(k<15?k:k+30,k<15?3:4);}
        else if(fourWay&&t/6561==4){digit(2);encode(t%6561,8);}
        else if(fourWay&&(high3?t/2187==26:t/6561==8)){digit(3);encode(t,8-high3);}
        else{if(compact()){digit(1);digit(3);digit(3);digit(0);}else if(fourWay)encode(52,4);else digit(2);encode(t,10);}
    }
    if(compact()){digit(1);digit(3);digit(3);digit(1);}else encode(STOP_CODE+30,4);
    /* The common high prefix is often 222. Trade a longer
       decoder for shorter operands only to rescue an overlap. */
    if(records==LOOPS&&!high3&&TAPE+nTape>limit){
        high3=1;goto recode;
    }
    if(scatter&&TAPE+nTape>limit)full("linear stream overlaps data");
    sourceAt=TAPE;
    if(nTape>53460-4-sourceAt)full("compressed stream full");
    fprintf(stderr,"MB    %d words in %d trits\n",total,nTape);
    stage=2;
    id=ni=prologue=0;
#define CLEAN(v) memset(v,0,sizeof v)
    CLEAN(addr);CLEAN(fn);CLEAN(pinned);CLEAN(home);CLEAN(refs);CLEAN(reg);CLEAN(clear);CLEAN(rd);CLEAN(init);
#undef CLEAN
    firstReturn=peak=BITS+4+3*fourWay;
    int store=fresh(),literal=fresh(),halt=fresh();
    keys[STOP_CODE]=halt;keys[LIT_CODE]=literal;
    enum {HIGH=BITS+4,NEXT=HIGH+1,LAST=NEXT+1};
    if(fourWay){keys[STOP_CODE-1]=literal;keys[LIT_CODE]=fresh();prefix22=fresh();}
    putWord=fresh();readTrit=fresh();
    int loop=fresh(),reader=fresh(),writer=fresh(),got=fresh();
    int again=fresh();
    /* A read enters the selector at pointer + 3 after increment.
       A store writes the right field at pointer + 2. The output
       always stays behind the unread input, even for short codes. */
    init[IPTR]=sourceAt-4;init[OPTR]=outputAt-2;
    w(J);
    for(int i=0;i<NG;i++){
        if(fourWay&&(i==18||i==19||i==36||i==37))continue;
        int x=i<20?init[IPTR]:init[OPTR];
        for(int k=0;k<(i%20)/2;k++)x/=3;
        if(i>=38||x%3!=2-i%2)flag(i);
    }
    for(int i=0;i<10;i++)carryMask[i]=fresh();
    mark(loop);power(H);crazy(5);crazy(5);decode(0,0);
    if(fourWay){
        mark(prefix22);flag(HIGH);if(high3)flag(LAST);
        mark(keys[LIT_CODE]);flag(NEXT);
    }
    mark(literal);
    power(H);crazy(VALUE);crazy(VALUE);power(F);crazy(VALUE);
    flag(BITS+1);flag(BITS+2);
    mark(again);
    call(readTrit);power(F);crazy(VALUE);
    int skip0=fresh(),skip1=fresh(),turn=fresh();
    power(F-1);branch(D1,skip0);branch(TWO,skip1);crazy(VALUE);
    jump(turn);
    mark(skip1);power(F);crazy(VALUE);jump(turn);
    mark(skip0);flag(D1);
    mark(turn);power(F-2);
    int none=fresh(),set=fresh();branch(D1,set);jump(none);mark(set);crazy(VALUE);mark(none);
    for(int i=0;i<4;i++){
        int carry=fresh();
        branch(BITS+i,carry);flag(BITS+i);jump(again);mark(carry);
    }
    power(F);crazy(VALUE);power(F);crazy(VALUE);
    /* Store the decoded word through the normal right-field port.
       Two writes of H first clear any legal source glyph. */
    mark(putWord);
    crazy(5);
    power(H);call(store);call(store);
    power(F);crazy(5);power(F);crazy(5);
    call(store);
    flag(STORE);nextCell(OPTR,20,9);
    mark(halt);
    for(int i=0;i<NG;i++){
        if(fourWay&&(i==18||i==19||i==36||i==37))continue;
        int x=i<20?init[IPTR]+nTape:init[OPTR]+total;
        for(int k=0;k<(i%20)/2;k++)x/=3;
        if(i>=38||x%3!=2-i%2)flag(i);
    }
    w(J);w(J-1);w(outputAt);

    begin(readTrit);
    /* Replay both prefix digits without consuming another cell. */
    int fake=0,second=0,one=0;
    if(fourWay){fake=fresh();second=fresh();one=fresh();branch(NEXT,fake);branch(LAST,second);}
    nextCell(IPTR,0,10);
    int apply=fresh(),dest=fresh();
    for(int k=0;k<10;k++){
        int i=records==LOOPS?9-k:k,p=1;
        for(int j=0;j<i;j++)p*=3;
        mark(carryMask[i]);literalA(F-2*p-(p-1)/2);jump(apply);
    }
    mark(apply);branch(STORE,dest);crazy(IPTR);jump(reader);
    mark(dest);crazy(OPTR);jump(loop);
    for(int i=0;i<3+fourWay;i++){
        way[i]=fresh();mark(way[i]);
        int runtime=fresh();branch(RUN,runtime);
        branch(STORE,writer);
        if(i&1)flag(D1);
        if(i&2)flag(TWO);
        jump(got);
        mark(runtime);flag(RUN);
        if(recordWay[i]){
            int data=fresh();branch(SEEN,data);w(J);w(J-1);w(normal);
            mark(data);w(J);w(J-1);w(recordWay[i]-1);
        }else{w(J);w(J-1);w(normal);}
    }
    mark(got);port(ASW);
    if(fourWay){
        int done=fresh(),two=fresh(),high=fresh();jump(done);
        mark(fake);
        if(high3){
            int extra=fresh(),next=fresh();
            branch(LAST,extra);jump(next);mark(extra);
            flag(NEXT);flag(TWO);jump(done);mark(next);
        }
        flag(LAST);branch(HIGH,two);jump(one);
        mark(two);flag(HIGH);flag(TWO);jump(done);
        mark(second);branch(HIGH,high);
        mark(one);flag(D1);jump(done);mark(high);flag(TWO);mark(done);
    }
    end();
    begin(store);flag(STORE);
    int send=fresh();jump(send);mark(writer);port(ARIGHT);end();
    mark(reader);w(ASW-5);w(EMPTY);w(EMPTY);pinned[pcell(IPTR)]=1;
    begin(pcell(IPTR));w(P-1);w(init[IPTR]);w(P);end();
    mark(send);w(ARIGHT-4);w(EMPTY);pinned[pcell(OPTR)]=1;
    begin(pcell(OPTR));w(P-1);w(init[OPTR]);w(P);end();
    for(int i=5;i<=VALUE;i++)if(reg[i]){
        begin(reg[i]);w(P-1);w(H);w(P);end();
    }
    BASE=records==LOOPS?54964:53460+lift;blockTarget=decoderBlock;dense=1;extraGap=3;
    if(decoderBlock==51)extraGap=2;
    if(decoderBlock==72)extraGap=1;
    if(records==LOOPS){blockTarget=72;extraGap=1;}
    if(scatter){BASE=94*605+70+2*(scatter==2);blockTarget=scatter==3?62:65;}
    groupLimit=0;
    linkMB();
    fprintf(stderr,"MB    %d decoder cells\n",pos-BASE);
    if(tooLarge||peak>RUN||(!scatter&&pos+1>=(records&&records!=LOOPS&&!(lift&&records==STREAM)?gates[54]-1:56553)))full("decoder overflow");
    for(int i=0;i<3+fourWay;i++){
        int q=outlet[i];
        cell(q,EXIT);for(int j=1;j<=3;j++)cell(q+j,EMPTY);
        cell(q+4,J);cell(q+5,J-1);cell(q+6,addr[way[i]]-1);block(q,q+7);
    }
    stagePeak=old;
}
static void writeTrits(int base);
static void recordTape(void);
static void finishTape(void){
    image[outputAt-3]=code(outputAt-3,'i');
    for(int q=outputAt;q<=outputEnd;q++){int x=33;while(!valid(q,x))x++;image[q]=x;}
    writeTrits(sourceAt);
    if(records)recordTape();
}
static void writeTrits(int base){
    for(int i=0;i<nTape;i++){
        int y=tape[i],q=base+i;
        /* Dispatch walks from glyph+1 to the end of the range.
           Pick the closest legal entry to skip redundant jumps. */
        int x=ends[y]-1;
        while(x>=33&&!valid(q,x))x--;
        assert(x>=(y?ends[y-1]+1:33));image[q]=x;
    }
}
