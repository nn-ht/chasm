/* Copyright (C) 2026 Nunziante Immediata. GNU GPL version 3 only. */
/* A 27-cell row selects native actions. Aligned row addresses
   need only six variable trits. The first format shares bodies
   across immediate operands. The second packs whole sequences,
   including conditional successors, before an explicit row exit. */
enum {DIGIT=24,OB=54, TB=55, COUNTER=56, BIAS=62,MODE=66,DRY=67,B0=68,MASK,LOWER,HOLD};
static int readSix,symbolRead,callers[4],beginOp;
static int recAt[MAX],kind[MAX],arg[MAX];
static int pooled,skipOne,shortCodes,depth,radix;
static int shortOp(int k){return k<shortCodes;}
static void actionCode(int k){
    int width=depth-shortOp(k),x=shortOp(k)?k:k+(radix-1)*shortCodes;
    if(radix==3)encode(x,width);
    else while(width--)digit((x>>(2*width))&3);
}
static unsigned char inlineNext[MAX],guarded[MAX];
static unsigned char record[MEM];
static uint16_t stIndex[MEM];
static int rowOp[MAX],nextRow[MAX],altRow[MAX];
static int dispatch,directRow,actions,states,opLabel[81];
/* A loop with a common exit and short guards needs only one
   explicit transfer. Restore the cursor on the back edge. */
static int loopAt,guardEnd,latch,rewindPC,finishPC,afterPC;
static void findLoop(void){
    if(has[JMP]!=1||has[HALT]!=1||has[LIT]||has[TEST]||has[IN])full("nonlinear control stream");
    latch=0;while(src[latch].op!=JMP)latch++;
    loopAt=pc[src[latch].a];
    guardEnd=loopAt;
    while(guardEnd<latch&&!target(src[guardEnd]))guardEnd++;
    if(guardEnd>=latch||guardEnd==loopAt||src[loopAt].op!=READ||
       src[guardEnd].op!=BEQ||pc[target(src[guardEnd])]!=latch+1||latch+1>=n||src[n-1].op!=HALT)
        full("nonlocal stream branch");
    for(int i=0;i<n;i++)if(i<loopAt||i>latch){
        if(target(src[i]))full("nonlinear stream boundary");
    }
    rewindPC=fresh();finishPC=fresh();
}
/* An input guard can skip the rest of the first action. Every
   later test must go directly to the same final action. */
static int earlyExit,firstAction;
static int exitsOnly(void){
    if(n<MAX||!has[BEQ]||has[WRITE]+has[OUT]<=n/2||has[HALT]!=1||src[n-1].op!=HALT||
       has[BEQ]+has[READ]+has[WRITE]+has[OUT]+1!=n)return 0;
    earlyExit=firstAction=0;
    for(int i=0;i<n;i++)if(src[i].op==BEQ){
        int j=pc[src[i].c];
        if(j<=i)return 0;
        int *dest=j<16?&firstAction:&earlyExit;
        if((*dest&&*dest!=j)||(j>=16&&j<n-16))return 0;
        *dest=j;
    }
    return earlyExit!=0;
}
static void controlInit(void){
    int defs[81],run=0;
    radix=3;depth=3;memset(guarded,0,sizeof guarded);
    /* An upper-bank adjustment relinks the same actions at new labels. */
    skipOne=0;memset(record,0,sizeof record);memset(inlineNext,0,sizeof inlineNext);
    if(records==2){
        phrases();
        if(earlyExit){
            if(firstAction)region[0]=firstAction-1;
            region[earlyExit]=n-1;
        }
    }
    if(records==STREAM)findLoop();
    for(int i=0;i<n;i++)if(records!=STREAM&&src[i].op==JMP&&(!i||entry[i]))full("cyclic branch in record stream");
    dispatch=fresh();directRow=fresh();readSix=fresh();beginOp=fresh();actions=states=0;
    if(records==STREAM)opLabel[actions++]=rewindPC;
    else if(records>=2&&!linear)opLabel[actions++]=directRow;
    for(int i=0;i<n;i++){
        if(states>=MAX-1)full("record space full");
        stIndex[i]=states;
        int j=records==1&&src[i].op==PAIR?joinEnd(i):-1;
        if(records==STREAM){
            if(i==latch)continue;
            if(i<loopAt)j=loopAt;
            else if(i==loopAt)j=guardEnd+1;
            else if(i>latch)j=n;
            else if(target(src[i])){
                int end=pc[target(src[i])];
                if(end==loopAt)end=latch;
                if(end==i+1){
                    if(src[i].op!=BUMP)continue;
                }else{
                    if(end<i+2||end>i+4)full("long stream guard");
                    for(int h=i+1;h<end;h++)if(target(src[h])||src[h].op==LIT)full("nested stream guard");
                    guarded[states]=end-i-1;
                }
            }else if(i>guardEnd+1&&target(src[i-1])&&states&&guarded[states-1])
                j=i+guarded[states-1];
        }
        if(src[i].op==JMP)continue;
        if(j<0)j=i;else j--;
        if(records==2)j=region[i];
        region[i]=j;
        /* Inline a guarded write or toggle in the same row. Up to
           seven consecutive writes can share a single successor. */
        int t=target(src[i]),next=j+1<n&&!entry[j+1]?src[j+1].op:HALT;
        if(records==2)t=target(src[j]);
        else if(records==3){
            guarded[states]=!isHeap&&t&&pc[t]==i+2&&(next==WRITE||next==FLIP||next==MOV);
        }else if(records==1&&t&&pc[t]==i+2&&(next==WRITE||next==FLIP)){
            inlineNext[states]=1;run=6;
            if(!skipOne)skipOne=fresh();
        }else if(records==1&&i==j&&src[i].op==WRITE&&next==WRITE&&run<6){
            inlineNext[states]=1;run++;
        }else run=0;
        int k=records==STREAM||(records>=2&&!linear);
        for(;k<actions;k++){
            int u=defs[k];
            if(earlyExit&&firstAction&&!u)continue;
            if(records==STREAM&&(u<=guardEnd||i>=latch||i<=guardEnd))continue;
            if(records==1&&inlineNext[stIndex[u]]!=inlineNext[states])continue;
            if(sites&&(src[i].op==PAIR||src[i].op==PUSH))continue;
            if(!!guarded[stIndex[u]]!=!!guarded[states])continue;
            if(pooled&&src[i].op==OUT&&src[u].op==OUT)break;
            if(sameAction(i,u,region,records!=2))break;
        }
        if(k==actions){
            if(k>=(records==STREAM?64:records==3?81:27))full("action dictionary full. Reduce distinct operations or live operands");
            defs[k]=i;opLabel[k]=fresh();record[i]=1;actions++;
        }
        rowOp[states]=k;
        kind[states]=records==2?src[j].op:i==j?src[i].op:MOV;
        arg[states]=src[i].b;
        /* Reuse the six-trit literal operand for a shared output action. */
        if(pooled&&src[i].op==OUT){kind[states]=LIT;arg[states]=src[i].a;}
        int op=src[j].op;
        int dest=op==HALT?0:j+1;
        if(dest>=n)full("invalid record successor");
        if(op!=HALT&&src[dest].op==JMP)dest=pc[src[dest].a];
        nextRow[states]=dest;
        altRow[states++]=t?pc[t]:dest;
        i=j;
    }
    shortCodes=0;
    if(fourWay&&records>=2&&actions<=64)radix=4;
    if(records==2||actions>27||radix==4){
        /* One short leaf consumes a full set of sibling codes.
           Reserve the first for a row exit. An uncompressed test
           needs 24 operand trits. A guarded body must occupy three
           cells so the skip path never needs to decode its opcode. */
        int wide=radix==3&&actions>27,uses[81]={0};
        depth+=wide;
        int leaves=wide?81:radix*radix*radix;
        shortCodes=(leaves-actions)/(radix-1);
        if(shortCodes>actions)shortCodes=actions;
        if(wide)memset(guarded,0,sizeof guarded);
        int eligible=actions;
        for(int i=0;i<states;i++){
            int k=rowOp[i];
            if(radix==4&&i&&guarded[i-1]){
                if(uses[k]>=0)eligible--;
                uses[k]=-MAX;
            }else uses[k]+=wide&&kind[i]==BEQ?MAX:1;
        }
        if(shortCodes>eligible)shortCodes=eligible;
        for(int i=records==STREAM||!linear;i<shortCodes;i++){
            int b=i;
            for(int j=i+1;j<actions;j++)if(uses[j]>uses[b])b=j;
            int x=opLabel[b];opLabel[b]=opLabel[i];opLabel[i]=x;
            uses[b]=uses[i];
            for(int j=0;j<states;j++)if(rowOp[j]==i)rowOp[j]=b;else if(rowOp[j]==b)rowOp[j]=i;
        }
    }
    if(records==3){
        for(int i=0;i<n;i++){
            int f=stIndex[i],t=target(src[i]);
            if(src[i].op==JMP){run=0;continue;}
            int len=depth-shortOp(rowOp[f])+(kind[f]==BEQ?12-6*paired:kind[f]==LIT?6:0);
            if(len>15)full("comparison dictionary full");
            int next=depth-shortOp(0)+6;
            if(guarded[f]){
                assert(depth-shortOp(rowOp[f+1])==3);
                len+=3;if(!skipOne)skipOne=fresh();
            }
            if(!run||entry[i]>(f>=2&&guarded[f-2])||run+len+(t&&!guarded[f]?12:next)>27)run=0;
            if(f)inlineNext[f-1]=run!=0;
            if(guarded[f]){inlineNext[f]=1;i++;}
            run=t&&!guarded[f]?0:run+len;
        }
    }
    if(records==2){
        run=0;
        for(int i=0;i<n;i=region[i]+1){
            if(src[i].op==JMP){region[i]=i;run=0;continue;}
            int f=stIndex[i],length=3-shortOp(rowOp[f])+(target(src[region[i]])?6:0);
            if(!run||entry[i]||run+length>18+shortOp(0))run=0;
            if(f)inlineNext[f-1]=run!=0;
            run+=length;
        }
    }
    recAt[0]=486;
    fprintf(stderr,"MB    %d native actions for %d states\n",actions,states);
    for(int i=0;i<states;i++){nextRow[i]=stIndex[nextRow[i]];altRow[i]=stIndex[altRow[i]];}
    init[PCREG]=TABLE_PAGE+27*recAt[0];
    if(linear){
        /* Anchor the unbroken action stream just below the decoder.
           Advance a full pointer and omit row exits and branch logic. */
        int q=(53451+lift);
        if(records==STREAM){
            skipOne=fresh();
            q-=depth-shortOp(0);
            for(int i=stIndex[latch+1]-1;i>=0;i--){
                q-=depth-shortOp(rowOp[i]);
                if(kind[i]==BEQ)q-=12-6*paired;
                if(kind[i]==LIT)q-=6;
                if(i==stIndex[loopAt])afterPC=q;
            }
        }else for(int i=0;i<states;i++)q-=depth-shortOp(rowOp[i]);
        if(q<TAPE)full("linear stream too large");
        recAt[0]=init[PCREG]=q;
        for(int i=0;i<9;i++,q/=3)if(q%3)flag(COUNT+2*i+2-q%3);
    }
    jump(beginOp);
}
/* x supplies the four fixed trits. readSix rotates in the other
   six, either at the low end (literal) or above the row alignment. */
static void six(int x){
    power(H);crazy(DIGIT);crazy(DIGIT);
    literalA(x);crazy(DIGIT);call(readSix);
}
/* Read the low trits of both equality masks from the current row.
   Their high trits are common to every comparison. */
static void rowCompare(int r){
    int b=0;
    for(int p=729;p<MEM;p*=3)if(COMPARE/p%3==0)b+=2*p;
    if(paired)flag(MASK);
    clearreg(TMP1);six(F);crazy(TMP1);
    clearreg(TMP2);six(b+728);crazy(TMP2);
    if(paired)flag(MASK);
    finishCompare(r,COMPARE-COMPARE%729+364,0);
}
static void rowExit(int i){
    /* Only conditional actions need to choose between successors. */
    if(records==STREAM){
        if(i==loopAt)branch(IFN,opLabel[rowOp[stIndex[latch+1]]]);
        else if(i>guardEnd&&target(src[i])){jump(guarded[stIndex[i]]?skipOne:finishPC);return;}
        jump(beginOp);
    }else if(records==3)jump(guarded[stIndex[i]]?skipOne:target(src[i])?dispatch:beginOp);
    else if(records==2)jump(!linear&&target(src[region[i]])?dispatch:beginOp);
    else if(inlineNext[stIndex[i]])jump(target(src[i])?skipOne:beginOp);
    else jump(target(src[i])?dispatch:directRow);
}
static int leaf(int k,int p){
    if(k==depth-1&&p/radix<shortCodes)return opLabel[p/radix];
    return k==depth?opLabel[p-(radix-1)*shortCodes]:0;
}
/* Symbol 3 sets both gates. Test the second gate again in
   the 1 subtree only when a fourth child actually exists. */
static void trie(int k,int p){
    assert(k<depth);
    call(symbolRead);
    int span=1,lab[4]={0},last=actions+(radix-1)*shortCodes;
    for(int i=k+1;i<depth;i++)span*=radix;
    int high=radix==4&&p+3*span<last;
    for(int i=1;i<radix&&p+i*span<last;i++){
        int l=leaf(k+1,p+i*span);
        if(!l||(i==1&&high))lab[i]=l=fresh();
        if(i<3)branch(i==1?OB:TB,l);
    }
    int l=leaf(k+1,p);
    if(l)jump(l);else trie(k+1,p);
    for(int i=1;i<radix;i++)if(lab[i]){
        mark(lab[i]);
        if(i==1&&high)branch(TB,lab[3]?lab[3]:leaf(k+1,p+3*span));
        int child=leaf(k+1,p+i*span);
        if(child)jump(child);else trie(k+1,p+i*span);
    }
}
#include "loops.h"
static void branchesMB(void){
    int matched=fresh(),skip6=fresh();
    if(skipOne){
        int skip=fresh();
        mark(skipOne);branch(IFN,skip);jump(beginOp);
        /* The counter normally starts at 2 and wraps after six
           trits. Inverting those bits starts it at 5 for three. */
        mark(skip);flag(BIAS);flag(BIAS+1);flag(BIAS+2);
        if(records>=3){call(skip6);jump(beginOp);}
    }
    if(records==STREAM){
        mark(finishPC);
        int drop=fresh();branch(IFN,drop);mark(drop);jump(beginOp);
        mark(rewindPC);
        clearreg(PCREG);literalA(op(afterPC,H));crazy(PCREG);
        for(int i=0,p=1;i<9;i++,p*=3){
            int a=(53451+lift)/p%3,b=afterPC/p%3;
            if(a!=b){if(a)flag(COUNT+2*i+2-a);if(b)flag(COUNT+2*i+2-b);}
        }
    }else{
        mark(dispatch);
        branch(IFN,matched);
        call(skip6);if(records==2)jump(beginOp);
        mark(matched);mark(directRow);
        if(records!=2)flag(MODE);
        six(TABLE_PAGE+19656);
        power(H);crazy(PCREG);crazy(PCREG);power(F);crazy(DIGIT);power(F);crazy(DIGIT);crazy(PCREG);
        for(int i=0;i<6;i++){int skip=fresh();branch(COUNTER+i,skip);mark(skip);}
    }
    mark(beginOp);trie(0,0);
    begin(skip6);
    int ignore=fresh();
    flag(BIAS+1);mark(ignore);call(symbolRead);
    int e=fresh(),f=fresh();branch(OB,e);mark(e);branch(TB,f);mark(f);
    for(int i=0;i<3;i++){int carry=fresh();branch(BIAS+i,carry);flag(BIAS+i);jump(ignore);mark(carry);}
    end();
    begin(readSix);
    int again=fresh(),hot=fresh(),dry=fresh(),exit=fresh(),pcmode=fresh(),warm=fresh(),finish=fresh();
    /* Fused actions already contain their literals and comparison masks. */
    if(records!=2){
        branch(MODE,pcmode);flag(BIAS);flag(BIAS+2);flag(DRY);jump(again);
        mark(pcmode);flag(MODE);
    }
    mark(warm);flag(BIAS+1);
    mark(again);
    int idle1=fresh(),idle2=fresh();
    branch(DRY,idle1);
    if(paired){
        /* TB directly supplies the high digit. Defer OB until
           the next rotation of the mask, without another read. */
        int saved=fresh(),dual=fresh(),ready=fresh(),keep=fresh(),set=fresh();
        branch(LOWER,saved);call(symbolRead);branch(MASK,dual);jump(ready);
        mark(dual);flag(MASK);flag(LOWER);branch(OB,keep);jump(ready);
        mark(keep);flag(HOLD);jump(ready);
        mark(saved);branch(HOLD,set);jump(ready);mark(set);flag(TB);mark(ready);
    }else call(symbolRead);
    power(F);crazy(DIGIT);jump(hot);
    mark(idle1);flag(DRY);
    mark(hot);
    int skip0=fresh(),skip1=fresh(),turn=fresh();
    power(F-19683);branch(DRY,dry);branch(OB,skip0);branch(TB,skip1);crazy(DIGIT);
    jump(turn);
    mark(dry);flag(DRY);jump(turn);
    mark(skip1);power(F);crazy(DIGIT);jump(turn);
    mark(skip0);flag(OB);
    mark(turn);power(F-39366);
    int none=fresh(),set=fresh();branch(OB,set);jump(none);mark(set);crazy(DIGIT);mark(none);
    for(int i=0;i<3;i++){int carry=fresh();branch(BIAS+i,carry);flag(BIAS+i);jump(again);mark(carry);}
    branch(DRY,records!=2?idle2:finish);
    flag(DRY);
    if(records!=2){
        flag(B0);branch(MODE,exit);flag(BIAS);flag(BIAS+1);flag(BIAS+2);jump(again);
        mark(idle2);branch(B0,finish);jump(warm);
    }
    mark(exit);flag(BIAS+2);jump(again);
    mark(finish);power(F);crazy(DIGIT);power(F);crazy(DIGIT);end();
}
static void controlEnd(void){
    if(records!=ROM){
        symbolRead=fresh();
        if(records==LOOPS)scanLoops();
        else if(linear&&records!=STREAM){mark(beginOp);trie(0,0);}
        else branchesMB();
    }
    begin(symbolRead);
    int read=fresh(),got=fresh();
    if(records==LOOPS){
        int next=fresh();branch(BACKWARD,next);flag(SEEN);jump(read);
        mark(next);flag(BACKWARD);call(reverse);
    }
    if(records!=ROM)flag(SEEN);
    jump(read);
    /* Zero needs no flag. The low carry occurs twice every
       three trits. Let both paths fall through to the next step. */
    for(int i=2+fourWay;i>=0;i--){
        callers[i]=fresh();mark(callers[i]);
        if(i&1)flag(OB);
        if(i&2)flag(TB);
        if(i)jump(got);
    }
    mark(got);port(ASW);
    int noinc=0;
    if(records==LOOPS){
        noinc=fresh();branch(BACKWARD,noinc);
        int leave=fresh();call(advancePC);jump(leave);mark(noinc);flag(BACKWARD);mark(leave);end();
        begin(advancePC);
    }
    if(fastROM){
        power(F);crazy(PCREG);power(H);if(packedNumbers||phrasePlan)w(J);
        int apply=fresh();
        for(int i=0,p=1;i<romWidth;i++,p*=3){
            int next=fresh(),mask=fresh();
            if(i+1<romWidth){
                int g=COUNT+2*i;
                if(phrasePlan)carryTrit(g,mask,next);
                else{
                    branch(g,next);
                    w(gates[g+1]-1);add(REF,mask);flag(g);
                }
            }
            mark(mask);
            if(i||mu)fixedWord(2*p);
            fixedWord((mu?MEM:0)+F-2*p-(p-1)/2);
            if(packedNumbers||phrasePlan){w(J-1);add(REF,apply);mark(next);}
            else if(i+1<romWidth){jump(apply);mark(next);}
        }
        mark(apply);crazy(PCREG);
        if(phrasePlan>=RUNS)power(0);
    }else{
        int width=linear?10:3;
        for(int i=0;i<width;i++)carryMask[i]=fresh();
        nextCell(PCREG,linear?COUNT:COUNTER,width);
        int apply=fresh();
        if(records==LOOPS){
            mark(bridgePC);
            /* The lower bank ends at 26244. Reuse whole 6561-cell
               pages between the expanded thread and the loop stream.
               The last field selector reaches 24 cells beyond its base. */
            int endPage=(recAt[0]-18)/6561;
            if(endPage>7)endPage=7;
            int page=!loopRetry&&upper==FIRST_PAGE?5:6;
            loopPages=loopRetry==2||endPage<=page?0:endPage-page;
            if(loopPages){
                int stop=fresh();branch(TRAP,stop);flag(TRAP);
                /* Crossing 39366 arms the last-page stop naturally. */
                if(loopPages==1)flag(COUNT+18);
                /* The cursor holds crazy(F,26241). Transform it into
                   32805 or 39366 and synchronize the 6561s digit. */
                if(page==6)literalA(36085);
                else{flag(COUNT+16);literalA(3280);crazy(PCREG);power(F);}
                jump(apply);mark(stop);
            }
            w(STOP-1);
        }else jump(apply);
        for(int i=width-1,p=linear?19683:9;i>=0;i--,p/=3){
            mark(carryMask[i]);
            if(records==LOOPS){
                if(i)fixedWord(2*p);
                fixedWord(F-2*p-(p-1)/2);
            }else if(mu)muLiteral(F-2*p-(p-1)/2,1);
            else literalA(F-2*p-(p-1)/2);
            if(i)jump(apply);
        }
        mark(apply);crazy(PCREG);
    }
    end();
    mark(read);w(ASW-5);w(EMPTY);w(EMPTY);pinned[pcell(PCREG)]=1;
    begin(pcell(PCREG));w(P-1);w(init[PCREG]);w(P);end();
}

static void placeRows(void){
    if(linear){if(TAPE+nTape>recAt[0]+3)full("linear stream overlaps data");return;}
    if(TAPE+nTape>TABLE_PAGE+recAt[0]*27+3)full("control table overlaps compressed data");
    /* The last heap selector can reach 24 cells past its slot. */
    int k=isHeap+(tableFloor-TABLE_PAGE)/27;
    for(int i=1;i<states;i++){
        if(inlineNext[i-1])continue;
        for(;;k++){
            if(k==recAt[0])continue;
            int q=TABLE_PAGE+27*k+3;
            if(q+27>gates[1]+2)full("record space full");
            if((sites&&q+27>FIXED&&q<FIXED+3*sites+25)||q<TAPE+nTape||(q+27>BASE-4&&q<pos+1))continue;
            int j=0;
            while(j<27&&!mem[q+j])j++;
            if(j==27)break;
        }
        recAt[i]=k++;
    }
}
/* Encoded equality masks contain only 0 and 2. A four-way
   selector carries two such digits, high digit first. */
static void maskCode(int x){
    x=op(x,H)%729;
    if(paired)for(int p=81;p;p/=9)digit((x/(3*p)%3)+(x/p%3)/2);
    else encode(x,6);
}
static int conditional(int i){
    return kind[i]==BEQ||kind[i]==TEST||kind[i]==BUMP||kind[i]==JBIT||kind[i]==IN;
}
static void putAction(int i){
    actionCode(rowOp[i]);
    if(kind[i]==BEQ){
        int a=0,b=0;
        for(int p=1;p<729;p*=3){
            int t=arg[i]/p%3;
            a+=p*(t==2?2:1);b+=p*(t==0?1:2);
        }
        maskCode(a);maskCode(b);
    }else if(kind[i]==LIT)encode(arg[i]%729,6);
}
static void recordTape(void){
    if(records==LOOPS){
        nTape=0;for(int i=0;i<streamSize;i++)actionCode(sequence[i]);
        writeTrits(recAt[0]+3);return;
    }
    if(linear){
        nTape=0;
        for(int i=0;i<states;i++){
            if(records==STREAM&&i==stIndex[latch+1]){actionCode(0);break;}
            if(records==2)actionCode(rowOp[i]);else putAction(i);
        }
        assert(nTape+recAt[0]==(53451+lift));
        writeTrits(recAt[0]+3);return;
    }
    for(int i=0;i<states;i++){
        int q=TABLE_PAGE+recAt[i]*27+3;
        int saved=nTape;nTape=0;
        if(records==2){
            for(;;i++){
                actionCode(rowOp[i]);
                if(conditional(i))
                    encode(op(recAt[altRow[i]],H)%729,6);
                if(!inlineNext[i])break;
            }
            actionCode(0);encode(op(recAt[nextRow[i]],H)%729,6);
        }else{
            for(;;i++){
                putAction(i);
                if(!inlineNext[i])break;
            }
            if(records==3&&!conditional(i))actionCode(0);
            encode(op(recAt[altRow[i]],H)%729,6);
            if(conditional(i))
                encode(op(recAt[nextRow[i]],H)%729,6);
        }
        assert(nTape<=27);
        writeTrits(q);
        nTape=saved;
    }
}
