/* Copyright (C) 2026 Nunziante Immediata. GNU GPL version 3 only. */
/* chasm. Portable register assembly for Dis, Malbolge and Malbolge Unshackled.
   This is a single translation unit. Each header owns one compilation stage. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <ctype.h>
#include <stdarg.h>
#include <setjmp.h>
#undef NDEBUG
#include <assert.h>
#ifdef _OPENMP
#include <omp.h>
static int workers(void){
    int n=omp_get_max_threads();
    return n<8?n:8;
}
#endif

enum { MEM=59049,H=29524,F=59048,MAX=16384,MAXREG=60 };
static int ro(int a) { return a/3+a%3*19683; }
static int op(int a,int b){
    static const int c[3][3]={{1,1,2},{0,0,2},{0,2,1}};
    int s=0; for(int p=1;p<MEM;p*=3,a/=3,b/=3)s+=p*c[a%3][b%3];
    return s;
}
static const char *pathIn,*backend;
static int line;
static void error(const char *fmt,...){
    va_list ap;va_start(ap,fmt);fprintf(stderr,"%s",pathIn);
    if(line)fprintf(stderr,":%d",line);
    if(backend)fprintf(stderr,": %s",backend);
    fputs(": ",stderr);vfprintf(stderr,fmt,ap);fputc('\n',stderr);
    va_end(ap);exit(1);
}
static jmp_buf overflow;
static int retry;
static const char *failure;
static void full(const char *reason){
    if(retry){failure=reason;longjmp(overflow,1);}
    error("%s",reason);
}
static void *allocate(size_t count,size_t size){
    void *p=calloc(count,size);
    if(!p)error("out of memory");
    return p;
}
static unsigned char *image,disImage[MEM];
static int imageCapacity;
#ifdef _OPENMP
#pragma omp threadprivate(image,imageCapacity)
#endif
/* Stage 0 uses the ordinary linker. Stage 1 builds a dense payload
   and stage 2 links its one-use decoder. A sequential I/O image uses
   the selector ports directly. Fixed Malbolge is the last target emitted. */
enum {STREAM=4,ROM=5,LOOPS=6};
static int lift,extra,mu,stage,records,fourWay,decoderBlock=59;
static int mem[MEM],disSize,mbSize,compactGolf;
static void writefile(const char*file,const unsigned char*data,int count){
    FILE*f=fopen(file,"wb");
    if(!f){perror(file);exit(1);}
    size_t written=fwrite(data,1,count,f);
    if(fclose(f)||written!=(size_t)count){perror(file);exit(1);}
}
#include "front.h"
#include "eq.h"
/* A monotone decimal list is a bit set with a printable counter.
   Reject noncanonical records here, leaving them to the byte encoder. */
static int decimalList(unsigned char *dst,int limit,int sep){
    int prev=-1,used=0;
    for(int i=0;i<n-1;){
        int x=0,start=i;
        while(i<n-1&&src[i].a>='0'&&src[i].a<='9'){
            x=10*x+(src[i++].a-'0');
            if(x>limit)return 0;
        }
        if(i==start||(i-start>1&&src[start].a=='0')||x<=prev||
           (i<n-1&&src[i].a!=sep))return 0;
        while(used<x)dst[used++]=0;
        dst[used++]=i==n-1?2:i==n-2?3:1;
        prev=x;i++;
    }
    return used;
}
static int decimalTape(unsigned char *dst,int limit){return decimalList(dst,limit,10);}
static int golf;
#include "dis.h"
#include "malbolge.h"
static unsigned char *muImage;
#include "rom.h"
#include "synth.h"
#include "direct.h"
#include "unshackled.h"


static int trialDis(int slots){
    int size=expandD==2?disSize:MEM;
    memcpy(disImage,image,MEM);maxShort=packD?2:16;
    if(setjmp(overflow))free(loc);
    else{
        int candidate=dis();
        if(packD){
            if(disSize<=size&&candidate>=slots&&(disSize<size||candidate>slots))return candidate;
        }else if((!banksD||disSize<=size)&&(candidate>slots||(expandD&&candidate==slots)))return candidate;
    }
    memcpy(image,disImage,MEM);disSize=size;
    return slots;
}
static void unpack(Ins *original,int *labels,int length,int flags0){
    if(src==original)return;
    free(src);free(pc);src=original;pc=labels;n=length;nflags=flags0;classify();
}
/* Compare only straight-line I/O. Both decoders preserve the order
   of reads and writes and have no input-dependent branches. */
static void streamMB(int current){
    unsigned char saved[MEM];
    volatile int old=current?linearCost:0,bytes=current?mbSize:0;
    if(current)memcpy(saved,image,bytes);
    if(nphys<=5)permutations();
    retry=1;folding=0;
    for(volatile int pass=0;pass<1+(nphys<=5);pass++){
        resetMB();
        if(setjmp(overflow))continue;
        if(pass)sevenSymbols();else fourSymbols();
        if(!old||(golf&&!priceFile?mbSize<bytes:linearCost<old)){
            memcpy(saved,image,bytes=mbSize);old=linearCost;
        }
    }
    retry=0;
    if(!old)error("%s",failure);
    memcpy(image,saved,mbSize=bytes);
    fprintf(stderr,"MB    %d selected stream instructions\n",old);
}
/* Relocate the scalar thread and its comparison exits together.
   EOF alone needs two destinations. Byte tests need a selector page. */
static void compactTests(void){
    if((!needCmp&&(!nflags||ptrTest))||needPorts||lookup||has[IN]||has[TEST]||has[PENDING])return;
    for(int i=0;i<n;i++){
        Ins u=src[i];
        if(u.op==BEQ&&u.b!=F)twoMask=1;
        if((u.op==BEQ&&u.a<90)||(u.op==MOV&&u.b<90))return;
    }
    volatile int bytes=mbSize;
    unsigned char saved[MEM];
    memcpy(saved,image,bytes);
    /* A counter loop needs no comparison page. Invert its flag
       gates and measure the shorter thread before relocating it. */
    if(!needCmp){
        if(setjmp(overflow))goto done;
        tight=1;resetMB();layoutState=1;mbCode();
    }
    volatile int len=pos-BASE,pairs=(peak+1)/2,boot=needCmp?c:1650+13*len;
    if(!needCmp&&boot<3500)boot=3500;
    /* Move in whole 94-cell periods. The longer comparison also
       admits pages with high twos, below the gap ending at 3^9. */
    for(;;){
        for(testBase=64+94*(boot/94);testBase<boot+32*94;testBase+=!needCmp&&len>450?376:94){
            /* Round up to column 60 with room for halt and block return. */
            int j=94*((testBase+len+13+93-60)/94)+60;
            ASW=j+94*(3+pairs);
            if(ASW+2*729+(twoMask?188:0)>=LOW_END)break;
            moveGates(J-j);resetMB();layoutState=1;
            if(setjmp(overflow))continue;
            mbCode();
            if(mbSize<bytes){memcpy(saved,image,bytes=mbSize);break;}
        }
        if(twoMask!=1||bytes<=19683||boot+len+1458>=19683)break;
        twoMask=3;
    }
done:
    testBase=twoMask=tight=0;
    memcpy(image,saved,mbSize=bytes);
}
/* Compare complete linked images. A shorter file can use a longer
   thread if a different layout makes its return tree cheaper. */
static int threadSize(void){return pos-(pos>=FAR?FAR:BASE);}
static int trialMU(void){
    muImage=NULL;mc=md=muCap=muBase=muEnd=muReset=muShort=nm=0;
    memset(price,0,sizeof price);
    cachedPage=-1;
    resetMB();retry=1;
    if(setjmp(overflow)){
        if(lowMU||printMode||folding||extended||mergePairs)return 0;
        resetMB();folding=1;
    }
    if(printMode)fourSymbols();else mbCode();
    return 1;
}
/* A chain of tests on a freshly read byte is a switch if every
   arm only writes constants, stops, or returns to the read. */
static int byteSwitch(void){
    if(firstOpen||inputs||isHeap||nflags||extended||!entry[0]||
       has[READ]!=1||src[0].op!=READ||has[BEQ]<12||n>512||
       n!=1+has[BEQ]+has[OUT]+has[JMP]+has[HALT])return 0;
    int end=1+has[BEQ];
    if(end>=n)return 0;
    for(int i=1;i<end;i++){
        Ins u=src[i];
        if(entry[i]||u.op!=BEQ||u.a!=src[0].a||pc[u.c]<end||
           (u.b!=F&&(unsigned)u.b>255))return 0;
    }
    for(int i=end;i<n;i++)if(src[i].op==JMP&&pc[src[i].a])return 0;
    return end;
}
static void compareMU(void){
    if(priceFile||lookup||n>=MAX)return;
    int dispatch=byteSwitch(),startup=muEndCode;
    /* A gate permutation preserves the dynamic thread. Compare the
       executed loader only, excluding unreachable fill after its jump. */
    if(!golf&&!dispatch){
        if(!glyphs||extended||gateCount!=NG||pos>=J-2)return;
        int j=J,cj=CJ,p=P,bytes=mc,end=muEndCode,words=threadSize(),fold=folding;
        unsigned char *best=muImage;
        memcpy(guideMU,samplesMU,sizeof guideMU);
        /* Train on the same thread, then try placements in whole
           instruction periods without changing any dynamic calls. */
        static const int offsets[]={0,94,188,1410,1598,1692};
        for(int pass=0;pass<2;pass++){
            if(pass){
                speedFit=trainingMU=1;
                free(glyphs);glyphs=NULL;
            }
            for(size_t i=0;i<(pass?sizeof offsets/sizeof *offsets:1);i++){
                if(i==(size_t)pass){
                    if(!glyphs||gateCount!=NG||pos>=J-2)break;
                    priceGates();
                }
                muOffset=offsets[i];
                if(49000+muOffset+words>=j-2)break;
                folding=fold;
                int ok=trialMU();
                if(ok&&folding==fold&&threadSize()==words&&muEndCode<end){
                    free(best);best=muImage;bytes=mc;end=muEndCode;
                }else free(muImage);
                if(!ok||folding!=fold)break;
            }
            gateFloor=0;folding=fold;J=j;CJ=cj;P=p;
        }
        retry=trainingMU=muOffset=speedFit=0;muImage=best;mc=bytes;
        fprintf(stderr,"MU    kept %d source cells, %d thread cells\n",mc,words);
        return;
    }
    int bytes=mc,len=threadSize(),wide=pos>=FAR,fold=folding;
    unsigned char *best=muImage;
    /* Keep the old comparison first, then try equivalent masks.
       Only the low linker can pair calls. Try pairing alone, with
       folded blocks, then without nesting the new pairs. */
    int masks=!firstOpen&&needCmp&&!has[TRIT]&&!has[SAME],bestPlan=-1,bestMode=-1;
    for(int mode=!masks;golf&&mode<=(!wide&&!firstOpen?4+isHeap:1);mode++){
        glyphMode=mode!=0;tight=mode>=4?mode-2:mode>=2;
        /* A lower gate bank has cheaper ternary addresses. Its
           instruction columns are unchanged modulo 94. */
        if(glyphMode)moveGates(23*94);
        for(int k=-glyphMode;k<(wide?masks:5);k++){
            /* Train one mask set on the unpaired thread, then
               rescore the winner using its own word frequencies. */
            if(mode==3&&k!=bestPlan)continue;
            if(!masks&&k>=0&&(k<2||firstOpen))continue;
            extended=wide;
            twoMask=!masks||k<0?0:k?2:1;
            mergePairs=k<2?0:k==4?2:1;
            folding=mergePairs?k>=3:fold;
            if(trialMU()&&mc<bytes){
                free(best);best=muImage;bestPlan=k;bestMode=mode;
                memcpy(guideMU,samplesMU,sizeof guideMU);
                bytes=mc;len=threadSize();
            }else free(muImage);
        }
        if(glyphMode)moveGates(-23*94);
        free(glyphs);glyphs=NULL;
    }
    if(bestMode>=0&&!wide){
        glyphMode=bestMode!=0;tight=bestMode>=4?bestMode-2:bestMode>=2;
        if(glyphMode)moveGates(23*94);
        trainingMU=1;extended=0;
        twoMask=!masks||bestPlan<0?0:bestPlan?2:1;
        mergePairs=bestPlan<2?0:bestPlan==4?2:1;
        folding=mergePairs?bestPlan>=3:fold;
        /* Reprice the winning thread at whole instruction periods
           and different glyph alignments using the same mask bank. */
        static const int offsets[]={0,94,188,-3,50,-17};
        int j=J,cj=CJ,p=P;
        for(int pass=0;pass<2;pass++){
            if(pass){
                if(!glyphs||gateCount!=NG||pos>=J-2)break;
                priceGates();
            }
            int ok=0;
            for(size_t i=0;i<(pass?sizeof offsets/sizeof *offsets:1);i++){
                muOffset=offsets[i];
                ok=trialMU();
                if(ok&&(golf?mc<bytes:muEndCode<startup)){
                    startup=muEndCode;
                    free(best);best=muImage;bytes=mc;len=threadSize();
                }else free(muImage);
            }
            if(!ok)break;
        }
        gateFloor=0;J=j;CJ=cj;P=p;
        muOffset=trainingMU=0;
        if(glyphMode)moveGates(-23*94);
        free(glyphs);glyphs=NULL;
    }
    /* A nine-trit bank can load a self-contained byte thread
       without traversing the ten-trit gap. Compare full images. */
    if(dispatch||(!wide&&!firstOpen&&!isHeap&&!printMode&&!records&&!sites&&len<2000&&
       needCmp&&!needPorts&&!has[IN]&&!has[TEST]&&!has[PENDING])){
        if(dispatch){
            free(glyphs);glyphs=NULL;
            memset(guideMU,0,sizeof guideMU);
            ptrTest=loTable=0;hiTable=255;transduce=dispatch;
        }
        int offset=J-(94*72+60),save=ASW;
        moveGates(offset);testBase=4750;ASW=J+94*24;
        lowMU=glyphMode=trainingMU=speedFit=1;
        for(int i=0;i<(dispatch?1:3);i++){
            int j=J,cj=CJ,p=P;
            tight=1+(i==2);twoMask=2;folding=i!=0;mergePairs=1;
            for(int pass=0;pass<2;pass++){
                int ok=trialMU();
                if(ok&&(golf?mc<bytes:muEndCode<startup)){
                    startup=muEndCode;
                    free(best);best=muImage;bytes=mc;len=threadSize();
                }else free(muImage);
                if(!ok||pass||!glyphs||gateCount!=NG||pos>=J-2)break;
                priceGates();
            }
            gateFloor=0;J=j;CJ=cj;P=p;
            free(glyphs);glyphs=NULL;
        }
        if(dispatch){ptrTest=1;transduce=sparsePage=0;}
        lowMU=trainingMU=speedFit=testBase=0;
        moveGates(-offset);ASW=save;folding=fold;
    }
    glyphMode=tight=0;
    muImage=best;mc=bytes;
    extended=twoMask=mergePairs=retry=0;
    fprintf(stderr,"MU    kept %d source cells, %d thread cells\n",mc,len);
}
/* Let the spent bootstrap double as the low heap, then skip the
   linked thread once and allocate into the implicit six-word fill.
   Keep the same number of slots and the original image as fallback. */
static void heapGolf(int tail,const int *loops,int drain){
    if(has[TRIT]||has[SAME]||!golf||priceFile||firstOpen||sites||lookup||stage||records||tail<0)return;
    unsigned char saved[MEM];
    const int bytes=mbSize;
    memcpy(saved,image,bytes);
    retry=1;gateCount=NG+10;
    for(volatile int layout=5;layout<=(tail?7:10);layout++){
        hole=tail||layout<7?layout:layout==7?6:layout==8?7:layout-2;
        tight=!tail&&(layout==7||layout==8)?2:hole==7;
        resetMB();
        if(setjmp(overflow))continue;
        folding=0;mergePairs=tight||hole>=7;twoMask=mergePairs?2:0;
        if(mbAttempt(tail,loops,1,drain)&&mbSize<bytes)goto done;
    }
    memcpy(image,saved,mbSize=bytes);
done:
    tight=hole=mergePairs=twoMask=0;
}
/* Factor a bounded stream into a single byte function only when
   every declared input agrees, including the end of the stream. */
static int byteStream(void){
    if(!inputs||firstOpen||lookup||isHeap||nflags||columns>8||
       inputs->pos<160||inputs->pos>MEM||n>=MAX||mbSize<6000)return 0;
    loTable=255;hiTable=0;
    memset(transfer,-1,sizeof transfer);
    unsigned char out[MEM];
    for(int col=0;col<columns;col++){
        int len=simulate(col,-1,out,20000000);
        if(len<0||inputAt(len+1,col)!=F)return 0;
        for(int i=0;i<len;i++){
            int x=inputAt(i+1,col);
            if(x<0||x>255||(transfer[x]>=0&&transfer[x]!=out[i]))return 0;
            if(x<loTable)loTable=x;
            if(x>hiTable)hiTable=x;
            transfer[x]=out[i];
        }
    }
    return hiTable>=loTable&&hiTable-loTable<144;
}
/* A counter thread needs neither a heap nor selector ports. Link
   once to measure the code with inverted flags, then try the gates
   immediately above it. Keep the general linker as the fallback. */
static int flagLayout(void){
    if(!transduce&&(n<30||n>FLAG_LIMIT||!nflags||firstOpen||lookup||
       n!=has[OUT]+has[JMP]+has[HALT]+has[BUMP]+has[JBIT]+has[FLIP]+has[READ]+has[BEQ]))return 0;
    pickSkip=pickFlags();
    if((has[READ]||has[BEQ])&&!pickSkip)return 0;
    if(pickSkip)ptrTest=0;
    int j0=J;
    volatile int bytes=0;
    tight=retry=compactGolf=fitFlags=1;
    flagPlan=0;resetMB();
    if(setjmp(overflow))goto done;
    mbCode();
    volatile int size=pos-BASE;
    int pages=(peak+1)/2;
    /* Link the original and the denser block schedules independently.
       Only the initializer and the gaps between blocks can change. */
    unsigned char best[MEM];
    /* Pure counters can reuse all five reserved gate slots and the
       extra page normally kept for the input dispatcher. */
    volatile int reuse=golf&&!priceFile&&!pickSkip&&nflags>=5;
    for(fitFlags=2;fitFlags<=3+reuse;fitFlags++){
        if(fitFlags==3&&bytes&&!golf)break;
        volatile int densePlan=fitFlags>=3;
        int start=transduce?(hiTable-loTable+1)/(densePlan?8:12):0;
        volatile int limit=!densePlan?15:transduce&&size<400?68:36;
        for(flagPlan=start;flagPlan<limit;flagPlan++){
            int boot=(densePlan?1310:1820)+size*(17-!!pickSkip-densePlan)
                     +94*flagPlan*(2+(size>=500)-densePlan);
            if(boot<2010)boot=2010+94*flagPlan;
            if(fitFlags==4&&bytes){
                int near=bytes-size-94*(pages+8-flagPlan);
                if(near>boot)boot=near;
            }
            testBase=94*(boot/94)+64;
            int j=94*((testBase+size+93)/94)+60;
            ASW=j+94*(3+pages);
            if(ASW>LOW_END-15||(bytes&&j>=bytes))break;
            if(fitFlags==4&&bytes&&j+94*(pages-2)>=bytes)break;
            moveGates(J-j);resetMB();layoutState=1;
            if(setjmp(overflow))continue;
            mbCode();
            if(!bytes||mbSize<bytes)memcpy(best,image,bytes=mbSize);
            break;
        }
    }
    if(bytes)memcpy(image,best,mbSize=bytes);
done:
    if(pickSkip){pickSkip=0;ptrTest=1;}
    fitFlags=testBase=tight=compactGolf=twoMask=0;moveGates(J-j0);
    if(!bytes){resetMB();layoutState=1;return 0;}
    /* A long repeated literal can favor the ordinary initializer.
       Let it compete when both compact linkers apply. */
    if(n<256&&has[OUT]>n/2){
        unsigned char previous[MEM];
        memcpy(previous,image,bytes);
        resetMB();layoutState=compactGolf=retry=1;
        if(!setjmp(overflow)){
            moveGates(CUT_BANK);mbCode();compactTests();
            if(mbSize<bytes){compactGolf=0;return 1;}
        }
        compactGolf=0;moveGates(J-j0);
        memcpy(image,previous,mbSize=bytes);
    }
    return 1;
}
/* Only retry capacity failures. A parser or verifier error is final. */
static void compile(int target){
    Ins *original=src;
    int *labels=pc,flags0=nflags,phys0=nphys;
    volatile int length=n;
    volatile int common=0;
    for(int i=0;i<n;i++)if(src[i].op==PAIR&&joinEnd(i)>=0)common++;
    const volatile int prefer=target&&!firstOpen&&(common>=4||has[TRIT]);
    /* A chain of short guards benefits from mixed rows even if
       one action per row would fit. Keep the other layouts eligible. */
    const volatile int mixed=!isHeap&&has[JBIT]+has[BUMP]>30&&has[WRITE]<=n/2;
    strideOp=outlines=flatReturns=fastCarry=slowCarry=0;folding=prefer;retry=1;
    if(target==1&&!priceFile&&flagLayout()){retry=0;return;}
    /* The compact layouts use the same linker. Keep the original
       search, including its initial permutation, as the fallback. */
    if(!has[TRIT]&&!has[SAME]&&golf&&!priceFile&&target!=2&&!firstOpen&&!isHeap&&n<256&&
       (target||(!lookup&&has[BEQ]))){
        unsigned saved=layoutState;
        compactGolf=1;
        if(!setjmp(overflow)){
            if(target){moveGates(CUT_BANK);mbCode();compactTests();}else dis();
            compactGolf=retry=0;return;
        }
        compactGolf=0;layoutState=saved;
        if(target){resetMB();moveGates(-CUT_BANK);}
        else {free(loc);maxShort=16;}
    }
    if(setjmp(overflow)){
        if(!target){
            free(loc);maxShort=16;
            if(fastCarry){fastCarry=0;slowCarry=1;goto assemble;}
        }else resetMB();
        /* A shorter call path may need another gate or a longer
           initializer. Retain the original layout on overflow. */
        if(target&&shortReturns()&&(folding!=prefer||n>=MAX)){
            flatReturns=1;folding=prefer;goto assemble;
        }
        if(pooled){
            if(stage==2&&decoderBlock==85){stage=1;decoderBlock=51;goto assemble;}
            pooled=0;
            goto raw;
        }
        if(threaded>=4){
            /* The row dictionary may beat one selector per byte.
               Keep it first and use the selector stream on overflow. */
            if(!target){
                threaded=retry=0;nphys=phys0;
                unpack(original,labels,length,flags0);
                if(n<MEM&&has[OUT]==n-1&&src[n-1].op==HALT){
                    if(disText(0,0,3,0))return;
                    disSize=0;literalTape();
                    if(disSize)return;
                }
            }
            error("%s",failure);
        }
        if(threaded==1&&!closedD&&n>=MAX&&has[JMP]>=32){closedD=1;goto assemble;}
        if(threaded==1&&regroup())goto assemble;
        if(threaded){
            /* Preserve the packed path when it already fits the
               short linker. Try the original listing if it fails. */
            if(threaded==3&&length>=MAX&&length<MEM&&n<MAX){
                unpack(original,labels,length,flags0);threaded=1;
            }else{
                if(++threaded==4){
                    if(length>=MEM)error("%s",failure);
                    if(src==original){
                        if(has[OUT]==n-1&&src[n-1].op==HALT){
                            threaded=TEXT_D;loc=NULL;textRows();
                        }else if(ioStream()&&nphys<=7)threaded=STREAM_D;
                        else error("%s",failure);
                    }else unpack(original,labels,length,flags0);
                }
                if((threaded==3||threaded==4)&&src==original)splitOperands('W',threaded==3);
            }
        }
        else if(target&&!stage&&n<MAX&&folding==prefer)folding=!prefer;
        else if(!target&&!outlines&&!needStack&&n<MAX&&common>=2)outlines=1;
        else if(!stage&&src==original&&pack(target?0:isHeap?1:2)){
            outlines=0;folding=prefer;
        }else if(!target&&!firstOpen&&n<MEM){
            if(length<MAX||(length<MEM&&n>=MAX))unpack(original,labels,length,flags0);
            threaded=1;outlines=0;
        }else if(target&&!stage&&isHeap&&nflags&&gateCount==NG&&n<MAX&&
                 (firstReturn>NG||peak>NG)){
            gateCount=NG+10;
        }else if(mu){
            gateCount=NG;retry=folding=0;extended=1;
        }else if(target&&!stage&&n<MAX&&!lookup&&!firstOpen){
            gateCount=NG;stage=folding=1;
        }
        else if(stage&&!records&&!has[PENDING]&&!has[TRIT]&&!has[SAME]){
            /* Counted loops add actions and consume flag slots.
               Let the record layout group the original instructions. */
            if(length<MAX)unpack(original,labels,length,flags0);
            stage=1;records=mixed?3:1;
            folding=0;tableFloor=TABLE_PAGE;
        }
        else if(records==1){
            stage=1;records=2;folding=1;
            if(isHeap)tableFloor+=6561;
        }else if(records&&stage==2&&(decoderBlock==59||decoderBlock==85||(extra&&decoderBlock==51))){
            /* Moving a decoder boundary changes the legal glyphs at
               its hardest columns without changing the payload. */
            decoderBlock=decoderBlock==59?58:decoderBlock==85?51:72;stage=1;
        }else if(extra&&linear&&!lift&&stage==2&&decoderBlock==72){
            /* Keep the decoder's glyph residues. A guarded stream
               can move its gates below the equality table. */
            lift=94*(records==STREAM?15:4);decoderBlock=85;stage=1;
        }else if(records&&tableFloor>TABLE_PAGE){
            tableFloor=TABLE_PAGE;decoderBlock=fourWay?85:59;stage=1;
        }
        else if(records==3&&mixed){
            records=1;decoderBlock=fourWay?85:59;stage=1;
        }else if(records==2&&extra){
            if(!regroup()){
                if(literalStream()){printMB();return;}
                if(earlyExit||!exitsOnly())error("%s",failure);
                strideOp=16;
            }
            lift=0;decoderBlock=85;stage=1;
        }else if(records==2&&!mixed){
            records=3;decoderBlock=fourWay?85:59;stage=1;folding=0;
            if(src==original)splitOperands(U,0);
        }else if(records&&!fourWay){
            /* Retry the unsplit program with four selector ranges. */
            if(length<MAX)unpack(original,labels,length,flags0);
            fourWay=stage=1;decoderBlock=85;records=mixed?3:2;
            folding=!mixed;tableFloor=TABLE_PAGE+6561*isHeap;
        }else if(!has[TRIT]&&!has[SAME]&&target&&!mu&&!extra&&!firstOpen&&!lookup&&length<MEM){
            unpack(original,labels,length,flags0);
            extra=1;stage=records=fourWay=0;decoderBlock=59;
            if(n<MAX&&traceIO(1)){
                fprintf(stderr,"Trace %d -> %d instructions\n",length,n);
                compile(1);return;
            }
            /* The fixed target is last. These final layouts can
               consume the listing after ordinary retries are spent. */
            retry=0;
            if(ioStream()&&nphys<=11){streamMB(0);return;}
            if(has[PENDING])error("%s",failure);
            stage=fourWay=folding=1;decoderBlock=85;tableFloor=TABLE_PAGE;
            if(has[JMP]>1&&has[PAIR]&&has[HALT]==1&&src[n-1].op==HALT&&
               !nflags&&!has[IN]&&!has[TEST]&&!isStack&&!has[LIT]){
                records=LOOPS;structured(0);retry=1;
                if(setjmp(overflow)){
                    /* Try the upper page alone before dropping the bridge. */
                    if(loopRetry==2){
                        if(++scatter>3){
                            if(cursor[0]||!has[READ])error("%s",failure);
                            retry=0;structured(length);retry=1;scatter=2;
                        }
                        loopRetry=0;
                    }else loopRetry=!loopRetry&&loopPages==2?1:2;
                    stage=1;resetMB();
                }
                mbCode();retry=0;return;
            }
            if(n>=MAX){
                records=2;retry=1;mbCode();return;
            }
            if(has[JMP]!=1){
                if(isHeap)goto factor;
                if(has[OUT]){
                    pooled=retry=1;records=3;folding=0;goto assemble;
                }
raw:
                /* A wide decoder can also unpack an ordinary thread
                   when too many distinct actions defeat the dictionary. */
                retry=records=0;stage=folding=1;decoderBlock=51;
                if(literalStream()){
                    if(setjmp(overflow)){printMB();return;}
                    retry=1;
                }
                mbCode();return;
            }
            records=STREAM;
            if(isHeap){
                equalFlow();length=n;splitOperands(U,0);
            }
            retry=1;
        }else if(records==STREAM){
            /* After a failed loop dictionary, try the compact decoder
               on the original thread before rejecting a heapless loop. */
            if(!isHeap){factored=1;lift=0;goto raw;}
            unpack(original,labels,length,flags0);
factor:
            factored=retry=stage=1;records=3;decoderBlock=85;lift=0;
            splitOperands(U,2);
            if(src==original)error("%s",failure);
        }else error("%s",failure);
    }
assemble:
    if(target){
        mbCode();
        if(mu&&src==original&&!records)compareMU();
        if(records==2&&linear&&nphys<=5&&!earlyExit)streamMB(1);
    }
    else{
        int slots=dis();
        /* Packing can also rescue heap space in a program that
           fits unrolled. Keep the larger pool, favoring a tie
           without the counting loop. Try compact startup last. */
        if(!threaded&&slots&&src==original&&n<MAX&&!needStack&&!outlines&&nf>150&&common>=2){
            outlines=1;slots=trialDis(slots);
        }
        if(!threaded&&slots&&src==original&&n>100&&pack(1)){
            outlines=0;slots=trialDis(slots);
        }
        /* When less than one page remains, a thread can recover
           space that inlining would take away from the heap. */
        if(!threaded&&!firstOpen&&slots&&slots<STRIDE/3&&pages>1&&length<MEM){
            unpack(original,labels,length,flags0);
            outlines=0;
            for(threaded=1;threaded<=3&&slots<STRIDE/3;threaded++)slots=trialDis(slots);
        }
        /* For long direct threads, pack both dispatch rows. The
           shorter branch walks also free space for more basic blocks. */
        if(!golf&&fastCarry&&slots&&!threaded&&!outlines&&nf>=18&&nphys<=20){
            retry=packD=1;slots=trialDis(slots);packD=0;
        }
        if(golf&&!priceFile&&slots&&!firstOpen&&!threaded&&!outlines&&!lookup&&!compactHeap){
            retry=expandD=1;slots=trialDis(slots);
            if(disSize<MEM){expandD=2;slots=trialDis(slots);}
            if(disSize<MEM&&nflags>=6&&has[PAIR]){
                banksD=BANK_INIT;slots=trialDis(slots);banksD=0;
            }
            if((disSize<MEM||spinFull)&&nphys<=20){
                expandD=2;packD=1;slots=trialDis(slots);packD=banksD=0;
            }
            expandD=0;
        }
        if(slots<recordSlots)error("record needs %d slots, have %d",recordSlots,slots);
        fprintf(stderr,"Dis   %d available slots%s\n",slots,slots?spinFull?" (pairs + peak stack, loops on exhaustion)":" (pairs + peak stack, overflow unchecked)":"");
    }
    threaded=retry=0;nphys=phys0;
    unpack(original,labels,length,flags0);
}

/* A monotone decimal stream can drive a native counter. The loader
   always crosses the first page, so try it only above that size. */
static void numberLayout(void){
    int bytes=mc;
    unsigned char *best=muImage;
    glyphMode=1;printMode=tight=2;needCmp=folding=pooled=0;
    moveGates(23*94);
    int j=J,cj=CJ,p=P;
    static const int offsets[]={0,0,112,265};
    for(size_t k=0;k<sizeof offsets/sizeof *offsets;k++){
        if(k==1&&glyphs){
            memcpy(guideMU,samplesMU,sizeof guideMU);
            trainingMU=1;priceGates();
        }
        muOffset=offsets[k];
        if(!trialMU()){free(muImage);break;}
        if(mc<bytes){free(best);best=muImage;bytes=mc;}
        else free(muImage);
    }
    muImage=best;mc=bytes;
    J=j;CJ=cj;P=p;moveGates(-23*94);
    gateFloor=muOffset=trainingMU=0;
    free(glyphs);glyphs=NULL;
    retry=records=stage=fourWay=linear=tight=printMode=glyphMode=0;
    ends=ends3;
}
static void compareNumbers(void){
    if(!golf||priceFile||mc<=MEM||!literalStream()||has[JMP]||!numberTape())return;
    numberLayout();
    if(mc>MEM&&bitmap()){
        fastROM=packedNumbers=1;
        numberLayout();
        fastROM=packedNumbers=0;
    }
}
#include "schedule.h"
int main(int argc,char **argv){
    char prefix[2048],file[2100];
    const char *base=NULL;
    int wantD=1,wantM=1,wantU=0;
    for(int i=1;i<argc;i++){
        if(!strcmp(argv[i],"-o")&&i+1<argc)base=argv[++i];
        else if(!strcmp(argv[i],"-golf"))golf=1;
        else if(!strncmp(argv[i],"-golf=",6)&&argv[i][6]){golf=1;priceFile=argv[i]+6;}
        else if(!strcmp(argv[i],"-t")&&i+1<argc){
            const char *t=argv[++i];
            wantU=!strcmp(t,"mu")||!strcmp(t,"all");
            wantD=!strcmp(t,"dis")||!strcmp(t,"both")||!strcmp(t,"all");
            wantM=!strcmp(t,"mb")||!strcmp(t,"both")||!strcmp(t,"all");
            if(!wantD&&!wantM&&!wantU){fputs("expected dis, mb, mu, both or all\n",stderr);return 1;}
        }else if(argv[i][0]=='-'||pathIn){
            pathIn=NULL;break;
        }else pathIn=argv[i];
    }
    if(!pathIn){fputs("usage: chasm [-golf[=weights]] [-t both|all|dis|mb|mu] [-o output-prefix] source.chasm\n",stderr);return 1;}
    readPrices();
    if(scheduleCost&&(wantD||wantM==wantU))error("scheduling requires -t mb or -t mu");
    if(!base)base=pathIn;
    if(!*base||strlen(base)>=sizeof prefix)error("invalid output prefix");
    strcpy(prefix,base);
    char *suffix=strrchr(prefix,'.');
    if(base==pathIn&&suffix&&suffix!=prefix&&suffix[-1]!='/'&&!strcmp(suffix,".chasm"))*suffix=0;
    FILE *f=fopen(pathIn,"r");
    if(!f){perror(pathIn);return 1;}
    parse(f);
    for(int m=0;m<3;m++){
        if(!(m==2?wantU:m?wantM:wantD))continue;
        snprintf(file,sizeof file,"%s.%s",prefix,m==2?"mu":m?"mb":"dis");
        if(!strcmp(file,pathIn))error("output would overwrite source");
        if(priceFile&&!strcmp(file,priceFile))error("output would overwrite weights");
    }
    if(ferror(f)||fclose(f))error("cannot read source");
    if(wantM&&mathUsed)findMasks();
    int packedKey=wantU&&keyLayout();
    int original=n;
    /* A closed flag loop may be faster as a straight-line stream. */
    if(!golf&&emptyInput&&nflags&&!mathUsed)evaluate();
    lowerMath();
    int width=recordWidth();
    if(!width)streamRecord();
    if(width&&(!wantD||width>32||src[2].op==PUSH)){
        countedRecord(width);width=0;
    }
    recycleNames();
    int promoted=scalarize();
    optimize(original);
    if(!isHeap)spinFull=0;
    imageCapacity=n>MEM?n:MEM;
    image=allocate(imageCapacity,1);
    if(wantD){
        backend="Dis";
        int ready=direct(0);
        if(n>=MEM&&!ready&&!priceFile){
            disSize=0;literalTape();ready=disSize>0;
        }else if(golf&&!priceFile&&ready)literalTape();
        if(!ready){
            compile(0);
            if(!priceFile)literalTape();
        }
        finishFilter(image,&disSize);
        if(golf&&!priceFile&&disSize>=2&&image[disSize-1]=='_')traceDis(image,disSize,1);
        memcpy(disImage,image,disSize);
    }
    /* Dis keeps its faster register path while it fits. */
    if(width&&(wantM||wantU)){
        free(entry);countedRecord(width);optimize(original);
    }
    free(names);
    if(wantU){
        backend="Unshackled";mu=1;memset(mem,0,sizeof mem);
        /* Keep large scalarized streams eligible for counted loops. */
        if(scheduleCost||direct(2)){
            if(scheduleCost)scheduled();
            muImage=malloc(mbSize);
            if(!muImage)error("no memory");
            memcpy(muImage,image,mc=mbSize);
        }else if((!promoted||n<MAX)&&linearIO())muStart();
        else if(packedKey){
            rowMode=nb=1;muStart();rowMode=nb=0;
            fprintf(stderr,"MU    %d bytes, input table\n",mc);
        }else {
            glyphMode=!golf;
            compile(2);
            free(glyphs);glyphs=NULL;glyphMode=0;
        }
        compareNumbers();
        finishFilter(muImage,&mc);
        mu=0;gateCount=NG;resetMB();
    }
    if(scheduleCost&&wantM)scheduled();else if(wantM){
        backend="Malbolge";
        memset(mem,0,sizeof mem);memset(image,0,MEM);
        /* A single selector can drive a wide counter. Link the loop
           before expanding its arms into thousands of literals. */
        int counter=golf&&!priceFile&&inputs&&inputs->pos==1&&has[READ]&&nflags>=16&&flagLayout();
        int ready=counter||direct(1);
        if(!ready)compile(1);
        finishFilter(image,&mbSize);
        /* A bounded input can expand a short loop into thousands
           of writes. Keep the loop in the size comparison. */
        if(ready&&!counter&&golf&&!priceFile&&mbSize>=3000){
            transduce=byteStream();
            if(transduce||(has[READ]&&nflags)){
                int bytes=mbSize,len=n;
                Ins first=src[0];
                unsigned char before[MEM];
                memcpy(before,image,bytes);
                if(transduce){n=1;src[0]=(Ins){.op=HALT};classify();}
                if(!flagLayout()||mbSize>=bytes)memcpy(image,before,mbSize=bytes);
                if(transduce){transduce=0;n=len;src[0]=first;classify();}
            }
        }
        if(golf&&!priceFile&&!packedLimit)compareReader(ready||inputs!=NULL);
    }
    if(wantD){
        snprintf(file,sizeof file,"%s.dis",prefix);
        writefile(file,disImage,disSize);
    }
    if(wantM){
        snprintf(file,sizeof file,"%s.mb",prefix);
        writefile(file,image,mbSize);
    }
    if(wantU){
        snprintf(file,sizeof file,"%s.mu",prefix);
        writefile(file,muImage,mc);free(muImage);
    }
    while(inputs){InputRow *p=inputs;inputs=p->prev;free(p);}
    free(image);free(entry);free(src);free(pc);
    return 0;
}
