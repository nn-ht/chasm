/* Copyright (C) 2026 Nunziante Immediata. GNU GPL version 3 only. */
/* Direct lowering for streams, literals and simple loops. The layout
   must keep every instruction and operand valid on its actual visit.
   No thread or heap is needed. */
typedef struct {int a,prev;unsigned char byte,op;uint16_t read;} Step;
static Step initial[MEM*12],*bfs=initial;
static int visitA[65536],turn;
#ifdef _OPENMP
#pragma omp threadprivate(bfs,visitA,turn)
#endif
static int glyphAt(int m,int pos,int index){
    return m?code(pos,"ji*p</vo"[index]):glyph[index];
}
static int mixByte(int a,int b){return low[a%243][b%243]+243*low[a/243][b/243];}
static int twice;
static int literalPath(int m,int d0,int accum,int goal,int h,const unsigned char *fixed){
    int lo=0,hi=1;
    bfs[0]=(Step){accum,-1,0,0,0};
    for(int depth=0;depth<=h&&d0+depth<MEM;depth++){
        int nextIndex=hi;
        turn++;
        for(int i=lo;i<hi;i++){
            int y=bfs[i].a;
            if(m==2?y==goal:y%256==goal&&(m||y!=F))return i;
            for(int j=0;j<(twice?16:8);j++){
                int byte=glyphAt(m,d0+depth,j%8),v=j<8?byte:ro(byte);
                if(fixed&&fixed[d0+depth]&&fixed[d0+depth]!=byte)continue;
                for(int k=0;k<2;k++){
                    if(m==2&&k&&v%3)continue;
                    int z=k?ro(v):m?mixByte(y,v):sub(y,v);
                    if(visitA[z]==turn)continue;
                    visitA[z]=turn;
                    bfs[nextIndex]=(Step){z,i,byte,(k?'*':'p')|(j>=8?128:0),0};
                    if(m==2?z==goal:z%256==goal&&(m||z!=F))return nextIndex;
                    nextIndex++;
                }
            }
            if(visitA[y]!=turn){
                visitA[y]=turn;bfs[nextIndex++]=(Step){y,i,glyphAt(m,d0+depth,0),'o',0};
            }
        }
        lo=hi;hi=nextIndex;
        if(hi>MEM*11)break;
    }
    return -1;
}
static unsigned char streamOp(int m,int pos,int o){
    if(m)return code(pos,o);
    switch(o){
        case 'i':return '^';case 'j':return '*';case '*':return '>';
        case 'p':return '|';case '<':return '{';case '/':return '}';
        case 'v':return '!';default:return '_';
    }
}
/* Read/write streams with saved bytes still need no threaded code.
   Two writes to cleared cells cancel the input permutation. Store
   the raw value once so repeated outputs need only two visits. */
static int localBank;
static void bankAt(int q,int cmd){
    if(localBank){
        /* F, byte, return to F, output shortcut, input reset.
           Returning directly to the jump table skips the scratch cells. */
        int base=q-(q-52)%5;
        if(q>52&&q!=base&&d==q+1)at(base);
        if(d>q||(d>=52&&d+5<base)){
            if(d>=52&&q>=52&&(d-52)%5<=3){
                walk(d+3-(d-52)%5);at(40);
            }else{
                walk(d<40?39:d<52?51:d+4-(d-52)%5);at(36);
            }
        }
        if(q>=52&&d<=40+(q-52)/5){walk(40+(q-52)/5);at(base);}
    }else if(d>q){if(d==37)instruction('o');walk(d+(4-d%3)%3);at(36);}
    walk(q);instruction(cmd);
}
static void bankClear(int q){bankAt(37,'*');bankAt(q,'p');bankAt(q,'p');}
/* Adjacent writes can consume the input directly. Save it only
   if another write needs it before the next definition. */
static int saveRead(int i){
    int a=src[i++].a;
    while(i<n&&src[i].op==WRITE&&src[i].a==a)i++;
    for(;i<n;i++)if(src[i].a==a){
        if(src[i].op==WRITE)return 1;
        if(src[i].op==READ)return 0;
    }
    return 0;
}
static int bank(int m){
    if(m==2)return 0;
    /* Try the actual bank walks. Overflow falls back to the full
       linker, including counted loops. No image has been published. */
    retry=1;
    if(setjmp(overflow)){retry=0;memset(mem,0,sizeof mem);return 0;}
    if(!m){
        memset(image,'*',95);image[0]='^';ip=95;resume=-1;
        /* Two zero cells precede the high and low register runs.
           Output can take the place of the first forward step. */
        raw("*_>*_|*");
        if(nphys>2)raw("_*>*_*|*");
        int ahead=0;
        for(int i=0;i<n;i++){
            int r=(src[i].a-90)*(nphys<=2?2:1),low=r&1;
            if(src[i].op==HALT){raw("!");break;}
            int read=src[i].op==READ,save=read&&saveRead(i);
            /* A transient input can take the first step of its output
               run. Keep D at 44 after a single byte. */
            int first=read&&!save&&!ahead;
            if(!ahead&&!first)raw("_");
            ahead=0;
            if(read){
                if(save){
                    for(int j=0;j<2;j++){
                        raw(low?"*_":"_");gap(r-low);raw(j?"|*_":">*_");
                    }
                    if(low)raw("*");
                    raw("}");gap(r-low);raw("|*");
                }else if(!first)raw("}_*");
            }else{
                for(int j=0;j<2;j++){
                    if(j)raw("_");
                    if(low)raw("*");
                    raw(">");gap(r-low);raw("|*");
                }
            }
            int j=i+read;
            while(j<n&&src[j].op==WRITE&&src[j].a==src[i].a)j++;
            for(int left=j-i-read+first;left>0;){
                int width=left>43?43:left;
                for(int k=0;k<width;k++){raw(first?"}":"{");first=0;}
                left-=width;
                if(width==1)ahead=1;
                else {if(!(width&1))raw("_");raw("*");}
            }
            i=j-1;
        }
        retry=0;disSize=ip;return 1;
    }
    setup();mem[34]=mem[35]=EMPTY;mem[36]=F;mem[37]=H;
    for(int i=38;i<98;i++)mem[i]=i%3==1?35:EMPTY;
    localBank=n>=128&&nphys<=8;
    if(localBank){
        mem[36]=H;mem[37]=EMPTY;mem[38]=36;mem[39]=35;
        for(int i=40;i<98;i++)mem[i]=i%5==1?35:i>=55&&i%5==0?39:EMPTY;
        for(int i=0,q=52;i<nphys;i++,q+=5){
            mem[40+i]=mem[q+2]=q-1;mem[q]=F;
        }
    }
    rng=3;rounds=11;
    for(int k=0;!tabtrial();k++){
        if(k>100)error("cannot initialize byte registers");
        rng=k+4;rounds=12+k/20;
    }
    start();
    for(int i=0;i<n;i++){
        int r=src[i].a-89,q=localBank?48+5*r:38+r+r/2;
        if(src[i].op==HALT)instruction('v');
        else if(src[i].op==READ){
            int save=saveRead(i);
            if(save){
                /* Clearing the scratch leaves H in A. Reuse it to clear
                   the destination without a second trip to H. */
                if(localBank){
                    bankAt(36,'*');instruction('p');at(37);instruction('p');
                    bankAt(q,'p');bankAt(q,'p');
                }else{bankClear(q);bankClear(38);}
            }
            else if(d==(localBank?96:97))at(36);
            instruction('/');
            while(i+1<n&&src[i+1].op==WRITE&&src[i+1].a==src[i].a){
                if(d==(localBank?96:97))at(36);
                instruction('<');i++;
            }
            if(save){bankAt(38-localBank,'p');bankAt(q,'p');}
        }
        else {
            if(localBank){bankAt(q-1,'*');instruction('p');at(q-1);instruction('*');instruction('p');}
            else for(int j=0;j<2;j++){bankAt(36,'*');bankAt(q,'p');}
            if(d==(localBank?96:97))at(36);
            instruction('<');
            while(d<(localBank?96:97)&&i+1<n&&src[i+1].op==WRITE&&src[i+1].a==src[i].a){
                instruction('<');i++;
            }
        }
    }
    retry=0;mbSize=c;return 1;
}
#include "golf.h"
/* A single backward edge can repeat the accumulator forever. A guarded
   Dis copier can use the same ring since output halts on EOF. */
static int streamLoop(int m){
    int copies=0,constant=n==2&&src[0].op==OUT;
    int end=n-1,reads=0;
    if(!m&&n>=5&&src[n-1].op==HALT&&src[0].op==READ){
        /* A group of reads discards every byte except its last. */
        reads=1;
        if(golf)while(reads+4<n&&src[reads].op==READ)reads++;
        int reg=src[reads-1].a;
        if(src[reads].op!=BEQ||src[reads].a!=reg||src[reads].b!=F||pc[src[reads].c]!=n-1)return 0;
        copies=n-3-reads;end--;
        for(int i=reads+1;i<end;i++)if(src[i].op!=WRITE||src[i].a!=reg)return 0;
    }else if(!constant&&n!=1)return 0;
    if(src[end].op!=JMP||pc[src[end].a])return 0;
    int want=constant?src[0].a:0,dp=m?41:44;
    if(m==2&&want>=81)return 0;
    /* In size mode a zero-filled Dis tail can carry us back to 0.
       This costs one entire address space per trip around the loop. */
    if(!m&&golf&&!want){
        if(reads+copies>MEM)return 0;
        disSize=reads+copies+constant;
        if(constant)image[0]='{';
        memset(image,'}',reads);
        memset(image+reads,'{',copies);
        fprintf(stderr,"Dis   wrap loop, %d cells\n",disSize);
        return 1;
    }
    twice=0;
    if(m&&golf&&!priceFile){
        int ready=shortRing(m,constant?want:-1);
        if(!ready){
            int u=literalPath(m,41,0,want,6,NULL),second=u<0;
            if(second&&m==1){
                twice=1;u=literalPath(m,41,ro(34),want,6,NULL);twice=0;
            }
            if(u>=0){outputRing(u,second);ready=1;}
        }
        if(ready){
            fprintf(stderr,"%s direct loop, %d cells\n",m==2?"MU   ":"MB   ",mbSize);
            return 1;
        }
    }
    int fast=m&&constant&&!golf;
    int k=literalPath(m,dp,0,want,fast?9:10,NULL),size=0;
    if(k<0&&m!=1)return 0;
    for(int q=k;q>0;q=bfs[q].prev)size++;
    if(!m&&copies>49)return 0;
    if(!m&&constant&&golf&&!priceFile&&size<=2){
        /* Fall off the operand bank into a zero cell. It resets D to
           one. A spare '*' after the bootstrap points back at the
           first operand. All six writes are live on every trip. */
        disSize=44+size;
        memset(image,'_',disSize);
        image[0]=image[2+size]='*';image[1+size]='^';image[43+size]='!';
        memset(image+34,'{',8);
        image[39-2*size]=image[41-size]='*';image[42]='^';
        for(int i=size-1;i>=0;i--,k=bfs[k].prev){
            image[43+i]=bfs[k].byte;image[1+i]=streamOp(0,0,bfs[k].op);
        }
        size=0;
    }else if(m){
        /* Landing on 64 and executing the j there makes two cipher
           transitions per trip, restoring the same return gate. */
        mbSize=fast?125:101;
        for(int i=0;i<mbSize;i++)image[i]=code(i,'o');
        image[0]=code(0,'j');
        int gate=fast?11:18,reset=fast?111:98;
        if(k<0){
            if(!replay(image,fast?44:41,fast?54:57,1))return 0;
            gate=fast?21:34;
        }
        image[fast?51:58]=reset;
        image[gate]=code(gate,'j');image[gate+1]=code(gate+1,'i');
        image[64]=code(64,'j');image[65]=code(65,'i');
        image[reset]=64;image[reset+1]=63;image[reset+2]=fast?98:93;
        if(fast){
            /* Output periods 4,5,6,5,2,2 give 109 bytes in 60 trips.
               Each row describes an i operand, destination and final i. */
            static const int blocks[][3]={
                {99,36,36},{100,57,59},{103,90,92},
                {106,123,124},{108,68,68},{109,119,120}
            };
            for(int j=0;j<6;j++){
                const int *u=blocks[j];image[u[0]]=u[1]-1;
                for(int i=u[1];i<=u[2];i++)image[i]=code(i,i==u[2]?'i':'<');
            }
        }else{
            image[94]=81;image[83]=code(83,'i');
            if(constant){
                image[82]=code(82,'<');image[96]=38;
                image[39]=code(39,'<');image[40]=code(40,'i');
            }else{
                image[96]=79;image[97]=36;
                image[80]=code(80,'i');image[37]=code(37,'i');
            }
        }
    }else{
        /* Enter with D=44. Following the last write, * restores D to
           43 and ^ uses the same branch address on every pass. */
        int span=copies?copies+1:constant,shortForm=golf&&size<=7;
        int start=shortForm?34:95,width=shortForm?size:span?50/span*span:0;
        disSize=shortForm?45+width:97+width;
        memset(image,'_',disSize);
        image[0]='*';image[43]=start-1;
        if(size){
            image[2+size]=image[44+size]='*';image[3+size]='^';
        }else image[1]='^';
        for(int i=0;i<width;i++)image[start+i]=copies&&i%span==0?'}':'{';
        image[start+width]=image[44+width]='*';image[start+width+1]='^';
    }
    for(int i=size-1;i>=0;i--,k=bfs[k].prev){
        image[dp+i]=bfs[k].byte;
        image[(m?1:2)+i]=streamOp(m,(m?1:2)+i,bfs[k].op);
    }
    fprintf(stderr,"%s direct loop, %d cells\n",m==2?"MU   ":m?"MB   ":"Dis  ",m?mbSize:disSize);
    return 1;
}
/* With empty input the zero tail can terminate a literal thread.
   Enter at 1 on the final zero selector. The * now reads zero, so
   the next ^ uses a } in the header to reach { at 126 with EOF.
   Reuse the old halt slot at 43 for two consecutive dispatches. */
static int packThread(int len){
    if(!emptyInput||priceFile||!strchr("{^>!",image[128])||disSize+8>=MEM)return len;
    int freq[8][8]={{0}},best=0,a=0,b=0,width[128]={0};
    for(int i=0;i<8;i++){
        int g=glyph[i],j=g+1;
        if(g=='*')continue;
        while(image[j]!='^')j++;
        width[g]=j-g;
    }
    /* Cell 44 must remain a pointer to 124 or 125. Count only
       nonoverlapping copies of each pair. */
    for(int i=128,skip=0;image[i]!='*';i+=width[image[i]]){
        int x=image[i],y=image[i+width[x]];
        if(skip&&x==y){skip=0;continue;}
        skip=x==y;
        if(y=='*'||(x=='}'&&image[y+1]=='>'))continue;
        int n=++freq[strchr(glyph,x)-glyph][strchr(glyph,y)-glyph];
        if(n>best)best=n,a=x,b=y;
    }
    if(!best)return len;
    memcpy(image+43,image+a+1,width[a]-1);
    memcpy(image+42+width[a],image+b+1,width[b]);
    int start=image[44]=='|'?7:8;
    memcpy(image,start==7?"*}*}}}^":"*}*}}}}^",start);
    int p=128;
    for(int i=p;image[i]!='*';){
        int x=image[i];
        if(x==a&&image[i+width[x]]==b){
            image[p++]='*';i++;
            memmove(image+p,image+i,width[x]-1);p+=width[x]-1;i+=width[x];
            x=b;
        }else image[p++]=image[i++];
        memmove(image+p,image+i,width[x]-1);p+=width[x]-1;i+=width[x]-1;
    }
    int saved=disSize-p;
    disSize=p;
    return len+2*start-6-saved;
}
static int disSelector(int reset,int k){return reset?"{^>!"[k-1]:"}|_"[k];}
/* A rotation selects one of three high prefixes. EOF supplies a
   fourth on an empty stream. After the last reset only the shortest
   path through the 243 low-trit differences matters. */
static int disText(int compact,int eof,int mode,int pair){
    int dist[243]={0},from[243],via[243],list[243]={0},tail=1;
    for(int q=0;q<tail;q++)for(int j=0;j<8;j++){
        int a=list[q],x=sub(a,glyph[j]);
        if(!x||dist[x])continue;
        list[tail++]=x;dist[x]=dist[a]+1;from[x]=a;via[x]=glyph[j];
    }
    assert(tail==243);
    int thread=mode==3,entry=mode>3?mode-3:0;
    if(entry)mode=2;
    /* Optimize the chosen double dispatch along with the accumulator
       path. At equal cost prefer a prefix ending with an unused first
       selector. A more expensive prefix can only recover one byte. */
    int left=pair?glyph[(pair-1)/8]:0,right=pair?glyph[(pair-1)%8]:0;
    int ready[4]={0};
    for(;mode<3+thread;mode++){
        int initial=!mode||thread?0:mode==1?239:ro('}');
        if(entry)initial=entry==1?ro('|'):entry==2?ro('*'):sub(ro('|'),'*');
        int first=0,last=1,cost[4]={0},end=0;
        bfs[0].a=initial;
        for(int i=0;i<n-1;i++){
            int next=last,low=first;
            for(int j=first+1;j<last;j++)
                if(cost[j%4]<cost[low%4]||(cost[j%4]==cost[low%4]&&ready[j%4]))low=j;
            int price[4]={MEM,MEM,MEM,MEM},open[4]={0};
            for(int h=0;h<3+eof;h++){
                int y=h==3?F-242:h*19683,z=(src[i].a+256-y%256)%256;
                if(z>=243||y+z==F)continue;
                y+=z;
                for(int j=first-8-eof;j<last;j++){
                    int r=j==first-9?1:j<first?glyph[j+8-first]:0,prev=r?low:j;
                    int a=r==1?F:r?ro(r):bfs[j].a;
                    if(a-a%243!=y-z)continue;
                    int delta=sub(z,a%243),v=cost[prev%4]+!!r+dist[delta]+1;
                    if(thread&&(r?dist[delta]<1||dist[delta]>4:dist[delta]>2))continue;
                    int pending=0;
                    if(pair){
                        if(!i&&!r)continue;
                        int g=disSelector(r,dist[delta]);
                        if(ready[prev%4]&&g==right)v--;
                        else pending=g==left;
                    }
                    if(v<price[next%4]||(pending&&v==price[next%4]&&!open[next%4])){
                        price[next%4]=v;open[next%4]=pending;
                        bfs[next]=(Step){y,prev,r,delta,0};
                    }
                }
                if(price[next%4]<MEM)next++;
            }
            if(next==last)return 0;
            memcpy(cost,price,sizeof cost);memcpy(ready,open,sizeof ready);
            first=last;last=next;end=first;
            for(int j=first+1;j<last;j++)if(cost[j%4]<cost[end%4])end=j;
        }
        int len=cost[end%4],used=len;
        if(thread){
            /* Thread literal records through seven overlapping routines.
               D consumes one selector, the operands and an unused word
               per output. The last selector jumps to ! at address 43. */
            if(pair){
                len=0;
                for(int j=end;j;j=bfs[j].prev)len+=1+!!bfs[j].byte+dist[bfs[j].op];
            }
            if(len+n+128>MEM)return 0;
            int p=disSize=len+n+128;
            memset(image,'_',p);
            memcpy(image,"*_*__^",6);image[43]='!';image[44]='}';
            memcpy(image+34,">||||{^",7);memcpy(image+63,">|||{^",6);
            memcpy(image+95,">||{^",5);memcpy(image+124,">|{^",4);
            image[--p]='*';
            for(int j=end;j;j=bfs[j].prev){
                int r=bfs[j].byte,k=dist[bfs[j].op];
                p--;
                for(int x=bfs[j].op;x;x=from[x])image[--p]=via[x];
                if(r)image[--p]=r;
                image[--p]=disSelector(r,k);
            }
            assert(p==128);
            return packThread(len+n+6);
        }
        for(int j=end;j;j=bfs[j].prev){
            used--;if(bfs[j].byte||bfs[j].op)break;
        }
        int small=!mode&&len<=41;
        int c=mode==2?ro('|')+3:mode==1?99:small?1:95;
        int d=mode==2?46:mode==1?240:small?43:1;
        /* Split the remaining cells evenly between code and operands.
           Three subtractions make 121 at 44. Five rotations move its
           five ones to the high half. Subtracting * _ _ gives 29546
           at 47, then the jump and two setup steps restore A. */
        if(entry){c--;d--;}
        int wide=mode==2&&d+used>c;
        if(entry&&wide)return 0;
        if(wide){d=50;c=(MEM+d-1)/2;}
        if(c<d?c+len>=d:d+used>c)continue;
        disSize=c+len+1>d+used?c+len+1:d+used;
        if(disSize>MEM||d+len>=MEM)continue;
        /* A short program can point through cell 43 to start its
           operands at 34. Cell 43 must remain free for that pointer. */
        int gap=used>9;
        int close=compact&&small&&len+gap<=31&&used>1;
        if(close){c=2;d=34;disSize=gap?d+used+1:44;}
        /* Synthesize a jump just beyond the last operand. Subtract
           glyphs at 43 onward, then rotate the final word in place.
           Each '*' returns D to 43. Leave room for the prefix itself. */
        int x=0,turns=0,trim=-1;
        if(compact&&mode==2&&!wide)for(int v=1;v<243;v++){
            int q=dist[v],y=v;
            for(int r=1;r<10;r++){
                y=ro(y);
                if((q+1)*(r+2)>43)break;
                if(y+1>=45+q+used&&y+4+len<disSize){
                    x=v;turns=r;c=y+3;d=45+q;disSize=c+len+1;trim=-1;
                }
                /* After the final rotation the redirect '*' itself
                   can start a low-trit correction to close the gap. */
                int h=y-y%243;
                if(compact<2||h+243<46+q+used||h+4+len>=disSize)continue;
                int a=sub(y%243,'*');
                for(int z=h;z<h+243&&z+4+len<disSize;z++){
                    int delta=sub(z-h,a),t=1+dist[delta];
                    if((q+1)*(r+2)+2*t>43||z+1<45+q+t+used)continue;
                    x=v;turns=r;c=z+3;d=45+q+t;disSize=c+len+1;trim=delta;
                }
            }
        }
        /* A rotation inside the body can steer a second '*' to 63.
           Delay both redirects so the rotation itself is at 43. */
        if(compact&&!mode&&!small&&len<=60){
            int p=len;
            for(int j=end;j;j=bfs[j].prev){
                p-=1+dist[bfs[j].op]+!!bfs[j].byte;
                if(bfs[j].byte>1&&p<=41&&43-p+len<63){
                    c=43-p;d=63;disSize=d+used;break;
                }
            }
        }
        memset(image,'_',disSize);
        image[0]=small?'*':'^';
        int steps=wide?31:mode==2?8:mode==1?6:close?3:2;
        if(entry){
            /* Revisit the rotated jump target. Cell 44, the rewind
               operand, also supplies the initial accumulator adjustment. */
            memcpy(image,"*>*^",4);image[43]='|';image[44]='*';
            image[c-1]="_>|"[entry-1];steps=6;
        }else if(close){image[1]='*';image[43]='!';}
        else if(!mode&&d==63){
            image[0]='_';image[c-2]=image[c-1]='*';steps=c+1;
        }else if(x){
            int q=dist[x],i=1;
            image[0]='*';
            for(int u=x;u;u=from[u]){image[42+i]=via[u];image[i++]='|';}
            image[d-2]='*';image[d-1]='}';
            for(int r=0;r<turns;r++){image[i]='*';i+=q;image[i++]='>';}
            if(trim>=0){
                image[43+q++]='*';image[i++]='|';
                for(int u=trim;u;u=from[u]){image[43+q++]=via[u];image[i++]='|';}
            }
            image[i]='*';i+=q;image[i++]='^';
            image[c-1]='>';steps=i+3;
        }else if(mode==1){
            image[1]=image[44]='*';image[43]='|';memcpy(image+95,"*|**",4);
        }else if(wide){
            memcpy(image,"|*||*_>*_>*_>*_>*_>|||*____^",28);
            memcpy(image+43,"^!*__*}",7);
            image[c-1]='>';
        }else if(mode==2){
            memcpy(image,"*>>*^",5);memcpy(image+43,"|}*",3);
        }
        int p=len;
        image[c+p]='!';
        for(int j=end;j;j=bfs[j].prev){
            image[c+--p]='{';
            for(int x=bfs[j].op;x;x=from[x]){
                image[c+--p]='|';image[d+p]=via[x];
            }
            if(bfs[j].byte==1)image[c+--p]='}';
            else if(bfs[j].byte){image[c+--p]='>';image[d+p]=bfs[j].byte;}
        }
        assert(!p);
        if(close&&gap){
            /* Step both cursors past the live pointer at 43. */
            memmove(image+c+10,image+c+9,len-8);
            memmove(image+d+10,image+d+9,used-9);
            image[c+9]='_';image[43]='!';steps++;
        }
        return len+steps;
    }
    return 0;
}
/* Move a high-page literal stream down by whole cipher periods.
   A glyph rotated in place supplies the code address. At 100 the
   original rotation of 92 restores A. The operands begin at 105,
   congruent to ro(92)+1 modulo 94. Jump encryption touches only
   the cell immediately preceding the body. */
static void compactText(int *length,int *steps,int first,int last,int old,int replay){
    enum {DATA=105};
    int span=*length-old;
    int pad=0,via=0,end=DATA+span-1;
    if(replay){
        /* Redirect through two untouched low cells after the first
           pass. The original rewind went through a rotated cell. */
        while(!via){
            for(int q=43;q<100;q++)if(valid(end+pad,q-1)&&valid(q,DATA-1)){
                via=q;break;
            }
            if(!via&&++pad==94)return;
        }
    }
    /* When the high bank overflows the caller instead builds two
       temporary half banks. Only a successful relocation can run. */
    if(old==DATA)*length=0;
    int size=*length?*length:59005,d=0,k=0,r=0,value=0,at=0;
    for(int u=49;u<99;u++)if(valid(41,u-1)){
        int gap=1;
        while(!valid(u+gap,u-1))gap++;
        if(u+gap>=100||via==u||via==u+gap)continue;
        for(int v=33;v<=126;v++)if(valid(u,v)){
            int y=v;
            for(int j=1;j<=9&&3+j*(gap+1)<=41;j++){
                y=ro(y);
                int bytes=y+1+104-u+last-first+1+pad;
                if(y<=end+pad||bytes>=size)continue;
                size=bytes;d=u;k=gap;r=j;value=v;at=y+1;
            }
        }
    }
    if(!d)return;
    unsigned char b[MEM];
    for(int j=0;j<size;j++)b[j]=code(j,'o');
    b[0]=code(0,'j');b[1]=code(1,'j');b[41]=d-1;
    b[d]=value;b[d+k]=d-1;b[100]=92;
    int c=2;
    for(int j=0;j<r;j++){
        b[c]=code(c,'*');c+=k;b[c]=code(c,'j');c++;
    }
    b[c]=code(c,'i');c++;
    memcpy(b+DATA,image+old,span-replay);
    if(replay){b[via]=DATA-1;b[end+pad]=via-1;}
    b[at+99-d]=code(at+99-d,'*');
    c+=104-d+pad;
    int p=at+104-d;
    for(int j=first;j<=last;j++){
        int op=X[(j+image[j])%94];
        if(pad&&op=='j'){p+=pad;pad=0;}
        b[p]=code(p,op);p++;
    }
    assert(p==size);
    memcpy(image,b,size);*length=size;*steps=c+last-first+1;
}
static void foldDis(Choice *,unsigned char *,int *,int,int,int,int,int);
/* With a narrow preferred alphabet, try balanced permutations.
   Even a seed containing no output opcode can build its own writer. */
static int seedDis(Choice *best,int *ram,unsigned char *b,int *left,int len,int i){
    if(i==len){
        memset(ram,0,MEM*sizeof *ram);
        for(int j=0;j<len;j++)ram[j]=b[j];
        int steps=replayDis(ram,len,0,0,0,NULL);
        if(steps)offer(best,b,len,steps);
        return steps;
    }
    for(int j=0;j<8;j++)if(left[j]){
        b[i]=glyph[j];left[j]--;
        if(seedDis(best,ram,b,left,len,i+1))return 1;
        left[j]++;
    }
    return 0;
}
static void tryFold(Choice *best){
    unsigned char b[25];
    int *ram=allocate(MEM,sizeof *ram);
    int read=src[0].op==READ;
    if(read)b[0]=ram[0]='}';
    int a=read?(readLo==readHi?readLo:MEM):0;
    if(n<=25)foldDis(best,b,ram,read,emptyInput?10:11,a,read,read);
    if(priceFile&&emptyInput){
        int left[8],low=65535;
        for(int i=0;i<8;i++)if(prices[(int)glyph[i]]<low)low=prices[(int)glyph[i]];
        for(int copies=1;copies<=10;copies++){
            int len=0;
            for(int i=0;i<8;i++)len+=(left[i]=prices[(int)glyph[i]]==low?copies:0);
            if(len>10||len>4*copies||(!distinctCost&&(uint64_t)len*low>=best->score))break;
            if(seedDis(best,ram,b,left,len,0))break;
        }
    }
    free(ram);
}
/* Interleave fixed text and streaming I/O. Put the operands beyond
   halt. A read makes A unknown until a rotate establishes a constant.
   No live register other than the last byte may be read. */
static int mixedText(int m){
    if(n>127||!has[OUT]||!has[READ]||src[n-1].op!=HALT)return 0;
    for(int i=0;i<n-1;i++)
        if(src[i].op!=OUT&&src[i].op!=READ&&src[i].op!=WRITE)return 0;
    int prefix=0;
    while(prefix<n-1&&src[prefix].op!=OUT)prefix++;
    Choice best={0};
    twice=0;
    for(int delay=0;delay<=(m?8:1);delay++){
        unsigned char b[256]={0};
        int c=delay+1,a=0,reg=-1;
        b[delay]=streamOp(m,delay,'j');
        int bank=b[delay]+1,d=bank,end=0,i;
        for(i=0;i<delay;i++)b[i]=streamOp(m,i,'o');
        if(!m&&delay){
            if(best.len)break;
            b[0]='*';d=bank='}'+1;
        }
        if(n>bank-c)continue;
        for(i=0;i<n-1&&c<bank;i++){
            Ins u=src[i];
            if(u.op==READ){reg=u.a;a=-1;}
            if(u.op==WRITE&&(u.a<90||u.a!=reg))return 0;
            if(u.op==OUT){
                if(m==2&&u.a>=81)return 0;
                reg=-1;
                if(a<0){
                    b[d]=glyphAt(m,d,0);
                    if(m==2)for(int j=1;j<8&&b[d]%3;j++)b[d]=glyphAt(m,d,j);
                    if(m==2&&b[d]%3)break;
                    a=ro(b[d++]);b[c]=streamOp(m,c,'*');c++;end=d;
                }
                int k=literalPath(m,d,a,u.a,8,NULL),len=0;
                if(k<0)break;
                for(int p=k;p;p=bfs[p].prev)len++;
                if(c+len>=bank)break;
                a=bfs[k].a;
                for(int j=len-1;j>=0;j--,k=bfs[k].prev){
                    b[d+j]=bfs[k].byte;
                    b[c+j]=streamOp(m,c+j,bfs[k].op);
                }
                c+=len;d+=len;if(len)end=d;
            }
            b[c]=streamOp(m,c,u.op==READ?'/':'<');c++;d++;
        }
        if(i!=n-1||c>=bank)continue;
        b[c]=streamOp(m,c,'v');
        /* Delay the Dis redirect until the first operand is needed. */
        if(!m&&!delay&&prefix){
            memmove(b,b+1,prefix);b[prefix]='*';
            if(end){end-=prefix;memmove(b+bank,b+bank+prefix,end-bank);}
        }
        /* Dis operands are position independent. The second '*'
           takes its address from the instruction at cell 43. */
        if(!m&&delay){
            if(c<=43||c>b[43])continue;
            if(end){
                memmove(b+b[43]+1,b+bank,end-bank);
                end+=b[43]+1-bank;
            }
        }
        for(int j=c+1;j<end;j++)if(!b[j])b[j]=streamOp(m,j,'o');
        offer(&best,b,c+1>end?c+1:end,c+1);
    }
    /* After an input stream, a rotation can recover a constant
       from the generated tail without an explicit operand bank. */
    if(m&&best.len&&!priceFile&&prefix&&prefix==n-1-has[OUT]){
        initSpelling();
        tailText(&best,prefix);
    }
    if(golf&&best.len&&!priceFile&&has[READ]==1&&src[0].op==READ&&n<=12&&
       !(m==2&&readLo==10&&readHi==10)){
        if(m){initSpelling();seeded(&best,0);}
        else tryFold(&best);
    }
    if(!best.len)return 0;
    if(m)mbSize=best.len;else disSize=best.len;
    fprintf(stderr,"%s direct mixed text, %d instructions\n",backend,best.steps);
    return 1;
}
/* Each trit of a mask chain is a unary function on {0,1,2}.
   Three machine words therefore describe the entire map. The
   first word represents the lowest permitted input. A no-op
   keeps a function available at every later data position. */
static int tritMap(int m){
    if(readHi<0||(m==2&&readLo<=10&&readHi>=10))return 0;
    typedef struct {int v[3],from,at,byte;} Chain;
    enum {LIMIT=32768};
    static Chain row[LIMIT];
    initSpelling();
    int best=0;
    for(int skip=1;skip<=(m&&golf?7:1);skip++){
        int start=skip+1,d=m?41-skip:43;
        row[0]=(Chain){{readLo,plus(readLo,364),plus(readLo,728)},-1,0,0};
        int size=1;
        turn++;
        for(int p=d;p<d+16&&size<LIMIT&&(!best||p<best);p++){
            int top=size;
            for(int i=0;i<top&&size<LIMIT;i++)for(int j=0;j<8&&size<LIMIT;j++){
                int b=glyphAt(m,p,j),v[3];
                unsigned hash=0;
                for(int k=0;k<3;k++){
                    int a=row[i].v[k];
                    v[k]=m?mixByte(a,b):sub(a,b);
                    hash=hash*1000003u+v[k];
                }
                hash=(hash^(hash>>16))&65535;
                if(visitA[hash]==turn)continue;
                visitA[hash]=turn;
                row[size++]=(Chain){{v[0],v[1],v[2]},i,p,b};
                if((m==2?v[0]:v[0]%256)!=byteMap[readLo])continue;
                int x=readLo;
                for(;x<=readHi;x++){
                    int delta=sub(x,readLo),y=v[0]/729*729;
                    for(int t=1;t<=243;t*=3)y+=v[delta/t%3]/t%3*t;
                    if((!m&&y==F)||(m==2?y:y%256)!=byteMap[x])break;
                }
                if(x<=readHi)continue;
                best=p+1;
                for(int z=0;z<best;z++)image[z]=streamOp(m,z,'o');
                image[0]=streamOp(m,0,'/');image[skip]=streamOp(m,skip,'j');
                for(int h=size-1;h;h=row[h].from){
                    image[row[h].at]=row[h].byte;
                    int c=start+row[h].at-d;
                    image[c]=streamOp(m,c,'p');
                }
                int end=start+p-d+1;
                image[end]=streamOp(m,end,'<');image[end+1]=streamOp(m,end+1,'v');
                goto shorter;
            }
        }
shorter:;
    }
    if(m)mbSize=best;else disSize=best;
    return best!=0;
}
/* In Dis the running image can be its own operand bank. Search a
   straight prefix, then replay up to four passes worth of instructions. */
static void foldDis(Choice *best,unsigned char *b,int *ram,int len,int fuel,int a,int d,int k){
    if(!distinctCost&&(unsigned)len>=best->score)return;
    if(k==n-1){b[len]='!';offer(best,b,len+1,len+1);return;}
    if(k&&emptyInput){
        int steps=replayDis(ram,len,a,d,k,NULL);
        if(steps)offer(best,b,len,steps);
    }
    if(len>=24)return;
    if(d>len&&d<25)return;
    int want=src[k].op==WRITE?(readLo==readHi?readLo:MEM):src[k].a;
    int emit=a==want||(a!=MEM&&a!=F&&a%256==want);
    if(!fuel&&!emit)return;
    for(int j=-emit;j<(fuel&&(a!=want||!k)?3+emptyInput:0);j++){
        int op=j<0?'{':(emptyInput?"*}|>":"*|>")[j],x=a,p=d;
        b[len]=ram[len]=op;
        int v=ram[d];
        if(op=='*')p=v;
        if(op=='}')x=F;
        if(op=='|'&&a==MEM)continue;
        if(op=='>'||op=='|'){
            x=op=='>'?ro(v):sub(x,v);
            if(d>len&&x>=33&&x<=125&&strchr("!^*|>{}",x))continue;
            ram[d]=x;
        }
        foldDis(best,b,ram,len+1,fuel-(j>=0),x,(p+1)%MEM,k+(j<0));
        ram[d]=v;
    }
    ram[len]=0;
}
/* A byte used once can index a Dis operand row. Rotate left twice
   to give each byte nine cells. For a wide domain, subtracting '>'
   between rotations raises the first row to 2188. EOF then selects
   an implicit zero beyond the file, jumping back to the halt at 1. */
static int mapD(void){
    int lo=readHi<0?0:readLo,hi=readHi<0?255:readHi;
    int end=MEM,mask=0;
    for(int j=0;j<8;j++){
        int last=0;
        for(int x=lo;x<=hi;x++){
            int q=9*sub(x,glyph[j])+1;
            if(q<45){last=MEM;break;}
            if(q+5>last)last=q+5;
        }
        if(last<end)mask=glyph[j],end=last;
    }
    /* One rotation and four subtractions cover all byte residues. */
    unsigned char digits[256][5]={{0}};
    int left=256;
    for(int i=0;i<32768&&left;i++){
        int a=ro(glyph[i&7]);
        for(int j=3;j<=12;j+=3)a=sub(a,glyph[i>>j&7]);
        if(!digits[a&255][0]){
            for(int j=0;j<5;j++)digits[a&255][j]=glyph[i>>(3*j)&7];
            left--;
        }
    }
    assert(!left);
    memset(image,'*',MEM);
    if(mask&&readHi>=0){
        const char *code="}*|*>*>*>*>*>*>*>*>**>||||{!";
        memcpy(image,code,strlen(code));
        image[43]=mask;
    }else{
        mask=0;
        image[0]='^';image[1]='!';image[45]='>';
        memcpy(image+34,">||||{!",7);
        const char *code="}*|*>*>_|*__>*__>*__>*__>*__>*__>*__*^";
        memcpy(image+95,code,strlen(code));
    }
    disSize=0;
    for(int x=lo;x<=hi;x++){
        int q=sub(x,mask?mask:'*');
        if(mask)q=9*q+1;
        else{
            q=sub(ro(ro(q)),'>');
            for(int j=0;j<6;j++)q=ro(q);
            image[++q]='!';q++;
        }
        memcpy(image+q,digits[byteMap[x]],5);
        if(q+5>disSize)disSize=q+5;
    }
    return 1;
}
/* A full Malbolge byte map. Mixing with 121 preserves the low five
   trits. Rotate five places, mix with H+3 and rotate three more.
   D now selects a nine-cell row at 13123+9*x, or 37175 at EOF.
   Each row starts with its exit and ends with a route back to 104.
   Six independently rotated glyphs span every low byte at every
   column of the cipher. This layout requires ten-trit rotations. */
static int wideMap(void){
    static const int turns[]={2,0,1,4,5,5};
    static const int gate[]={53,59,72,90,108,124};
    static const unsigned char via[]={39,40,44,47,49,52,55,62,65,67,70,73,75,81,85,103,121,122,123};
    int depth[128]={0};
    initSpelling();
    int base=golf?6562:13123;
    int end=readHi<0?(golf?8869:37184):base+9*(readHi+1);
    for(int i=0;i<end;i++)image[i]=code(i,'o');
    image[0]=code(0,'i');image[99]=code(99,'j');image[100]=code(100,'i');
    image[1]=67;image[68]=125;image[69]=123;image[104]=123;image[107]=121;
    /* Three layers of jumps reach the start of the row again.
       Keep the launch addresses and the rotor cells out of the tree. */
    for(unsigned i=0;i<sizeof gate/sizeof *gate;i++){
        image[gate[i]]=103;depth[gate[i]]=1;
    }
    for(int l=2;l<=3;l++)for(int i=34;i<=123;i++){
        if(depth[i]||i==68||i==69||(i>=98&&i<=100)||(i>=104&&i<=108))continue;
        if(l==2&&!memchr(via,i,sizeof via))continue;
        for(int j=0;j<8;j++){
            int u=spell[i%94][j];
            if(depth[u+1]==l-1){depth[i]=l;image[i]=u;break;}
        }
    }
    /* With a second H+3, a five-place rotation puts a 2 at
       trit six. The address prefix halves and EOF wraps D to 0.
       The jump at zero reads 21 from cell 105. The final glyphs
       give cell 59048 a legal value (66) for encryption. */
    if(golf){
        image[105]=106;image[106]=105;
        if(readHi<0){image[22]=code(22,'v');image[8867]=67;image[8868]=66;}
    }
    const char *part[]={golf?"jjpppoj":"jjpo/pj","oo*oj","o/poj",golf?"oo*oj":"ooo*j","poooj","*oooj","j"};
    int c=126,repeat[]={1,5*golf,golf,5,1,3,1};
    for(int i=0;i<7;i++)while(repeat[i]--)
        for(const char *p=part[i];*p;p++){image[c]=code(c,*p);c++;}
    /* Save one pass by rotating the first glyph into A during
       the final fold. The other five supply crazy operands. */
    for(int k=5;k>=0;k--){
        for(int j=0;j<8;j++){
            int t=j<2?0:turns[j-2];
            int o=k?(t-(j==2)>=k?'*':'o'):j<2?'o':j==2?'*':'p';
            image[c]=code(c,o);c++;
        }
        for(int j=0;j<5;j++){image[c]=code(c,k||j<4?'j':'i');c++;}
    }
    for(int x=readHi<0?0:readLo;x<=(readHi<0?256:readHi);x++){
        int q=x==256?(golf?0:37175):base+9*x;
        if(q){image[q]=code(q,x==256?'v':'<');image[q+1]=code(q+1,'v');}
        int j=0;
        while(j<8&&depth[spell[(q+8)%94][j]+1]!=3)j++;
        assert(j<8);
        image[q+8]=spell[(q+8)%94][j];
        if(x==256)break;
        int cell[6][8];
        for(int t=0;t<6;t++)for(int h=0;h<8;h++){
            int a=spell[(q+2+t)%94][h];
            for(int i=0;i<turns[t];i++)a=ro(a);
            cell[t][h]=a;
        }
        for(unsigned k=0;;k++){
            assert(k<(1<<18));
            /* An odd stride visits every assignment and varies
               the high operand choices early in the search. */
            unsigned w=k*9771357u;
            int a=cell[0][w&7];
            for(int i=1;i<6;i++)a=mixByte(a,cell[i][w>>(3*i)&7]);
            if((a&255)!=byteMap[x])continue;
            for(int i=0;i<6;i++)image[q+2+i]=spell[(q+2+i)%94][w>>(3*i)&7];
            break;
        }
    }
    mbSize=end;return 1;
}
/* Two masks can scatter a bounded input across distinct data
   addresses. Interleave four operand columns in the resulting holes.
   The same instructions run for every input, including on MU. */
static int mapMB(int m){
    if(readHi<0||readHi-readLo>=16||(m==2&&readLo<=10&&readHi>=10))return 0;
    initSpelling();
    for(int q=53;q<58;q++)for(int j=0;j<64;j++){
        int u=spell[q][j/8],v=spell[58][j%8],row[16],count=readHi-readLo+1;
        int valid=1;
        for(int i=0;i<count;i++){
            int b=row[i]=mixByte(mixByte(i+readLo,u),v)+1;
            if(b<61||b>256)valid=0;
            for(int k=0;k<i;k++)if(row[k]==b)valid=0;
        }
        if(!valid)continue;
        /* j at 0 reaches 41. Its no-op glyph reaches 122, then
           123 sends D to 53. Cells 60 and 58 select the row. */
        int off[4],w=0,used[300]={[123]=1};
        for(int h=0;h<=37&&w<4;h++){
            /* Keep the early jump through 41 legal after execution. */
            if(13+h==41||(w==3&&(14+h==41||15+h==41)))continue;
            int i=0;
            while(i<count&&!used[row[i]+h])i++;
            if(i<count)continue;
            off[w++]=h;
            for(i=0;i<count;i++)used[row[i]+h]=1;
        }
        if(w<4)continue;
        int end=124;
        for(int i=0;i<300;i++)image[i]=code(i,'o');
        image[0]=code(0,'j');image[1]=code(1,'j');image[2]=code(2,'/');image[3]=code(3,'j');
        image[123]=52;image[q]=u;image[58]=v;image[60]=57;
        image[q-49]=code(q-49,'p');image[9]=code(9,'p');
        image[11]=code(11,'j');image[12]=code(12,'j');
        for(int i=0;i<4;i++)image[13+off[i]]=code(13+off[i],'p');
        image[14+off[3]]=code(14+off[3],'<');image[15+off[3]]=code(15+off[3],'v');
        for(int i=0;i<count;i++){
            int b=row[i],k=0;
            for(;k<4096;k++){
                int a=b-1;
                for(int h=0;h<4;h++)a=mixByte(a,spell[(b+off[h])%94][k>>(3*h)&7]);
                if((m==2?a:a%256)==byteMap[readLo+i])break;
            }
            if(k==4096){valid=0;break;}
            for(int h=0;h<4;h++)image[b+off[h]]=spell[(b+off[h])%94][k>>(3*h)&7];
            if(b+off[3]>=end)end=b+off[3]+1;
        }
        if(valid){mbSize=end;return 1;}
    }
    memset(image,0,MEM);
    return 0;
}
#include "cases.h"
/* A stream of independent byte transforms can read the masks
   directly from the initial memory recurrence. Enumerate pointer
   redirects and both seed cells. Every mask is consumed once. */
static unsigned char masks[160];
static int maskSize;
static void findMasks(void){
    if(n<4||n>124||n%3!=1||src[n-1].op!=HALT||inputs||priceFile)return;
    for(int i=0;i<n-1;i+=3)
        if(src[i].op!=READ||src[i+1].op!=MIX||src[i+1].b!=src[i].a||
           src[i+2].op!=WRITE||src[i+2].a!=src[i+1].a)return;
    initSpelling();
    int steps=0;
    for(int pre=1;pre<=12;pre++)for(int pad=0;pad<=12;pad++){
        int len=n+pre+pad;
        if(maskSize&&(golf?len>=maskSize:pre>steps||len>=maskSize))continue;
        for(int jump=-1;jump<(pre>1?8:0);jump++){
            int d=(jump<0?41:spell[41][jump]+1)+pre-1-(jump>=0);
            if(d+1<len)continue;
            unsigned char b[160];
            for(int i=0;i<len;i++)b[i]=code(i,i==0||(i==1&&jump>=0)?'j':
                i<pre||i>=n+pre?'o':i==n+pre-1?'v':"/p<"[(i-pre)%3]);
            for(int k=0;k<(pad>=2?64:pad?8:1);k++){
                for(int j=0;j<pad&&j<2;j++)b[len-1-j]=spell[(len-1-j)%94][(k>>(3*j))&7];
                if(jump>=0&&(len<=41||b[41]!=spell[41][jump]))continue;
                int x=b[len-1],y=b[len-2],q=len,i=1;
                for(;i<n;i+=3){
                    while(q<=d+i){int z=mixByte(x,y);y=x;x=z;q++;}
                    if(x!=src[i].c)break;
                }
                if(i==n){
                    memcpy(masks,b,maskSize=len);steps=pre;break;
                }
            }
        }
    }
}
static int direct(int m){
    if(m==1&&maskSize){
        memcpy(image,masks,mbSize=maskSize);
        fprintf(stderr,"MB    trit stream, %d cells\n",mbSize);return 1;
    }
    if(inputs&&!priceFile&&!lookup&&caseText(m)){
        fprintf(stderr,"%s input paths, %d cells\n",backend,m?mbSize:disSize);return 1;
    }
    if(!priceFile&&pairTable(m)){
        fprintf(stderr,"%s direct table, %d cells\n",backend,m?mbSize:disSize);return 1;
    }
    if(!priceFile&&readHi>=0){
        if(boundedIO(m)||pickText(m)||interpolate(m)){
            fprintf(stderr,"%s bounded input, %d cells\n",backend,m?mbSize:disSize);return 1;
        }
        memset(image,0,MEM);
        if(m)mbSize=0;else disSize=0;
    }
    if(mappedByte&&!priceFile&&(tritMap(m)||(!m?mapD():mapMB(m)||(m==1&&wideMap())))){
        fprintf(stderr,"%s byte map, %d cells\n",backend,m?mbSize:disSize);return 1;
    }
    if(mixedText(m)||streamLoop(m))return 1;
    if(!m&&disCycle())return 1;
    int streaming=1,printing=1;
    for(int i=0;i<n;i++){
        Ins u=src[i];
        if(u.op==HALT)continue;
        if(u.op==WRITE&&u.a<90)return 0;
        /* A declared empty stream gives access to all-2 EOF. This
           breaks the shared high-trit prefix of the glyph-only path. */
        if(m==2&&u.op==OUT&&u.a>=81){
            if(!emptyInput||(priceFile&&(distinctCost||n>15)))return 0;
            for(int j=0;j<n-1;j++)if(src[j].op!=OUT)return 0;
            int steps=0;
            mbSize=0;
            layoutText(&mbSize,&steps);
            /* The fallback starts execution at cell 99 after a jump.
               A sum priced below that prefix always wins. */
            if(!mbSize||(priceFile&&imageCost(image,mbSize)>99))return 0;
            fprintf(stderr,"%s direct text, %d instructions\n",backend,steps);
            return 1;
        }
        if(u.op!=OUT)printing=0;
        if(u.op!=READ&&u.op!=WRITE)streaming=0;
    }
    if(!streaming&&!printing)return 0;
    if(m!=2&&n>MEM)return 0;
    if(printing){
        int j=0;
        while(j<n-1&&!src[j].a)j++;
        if(j==n-1&&n>1){
            for(int i=0;i<n;i++)image[i]=streamOp(m,i,i==n-1?'v':'<');
            if(m)mbSize=n;else disSize=n;
            fprintf(stderr,"%s direct zeros, %d instructions\n",m==2?"MU   ":m?"MB   ":"Dis  ",n);
            return 1;
        }
    }
    int length=0;
    if(streaming){
        int regA=-1;
        for(int i=0;i<n;i++){
            if(src[i].op==READ)regA=src[i].a;
            if(src[i].op==WRITE&&src[i].a!=regA)return bank(m);
            image[i]=streamOp(m,i,src[i].op==HALT?'v':src[i].op==WRITE?'<':'/');
        }
        length=n;
        if(m&&length==1){image[1]=code(1,'o');length++;}
        fprintf(stderr,"%s direct stream, %d instructions\n",m==2?"MU   ":m?"MB   ":"Dis  ",n);
    }else{
        if(!m){
            int steps=disText(2*golf,0,0,0);
            /* A synthesized jump can beat the fixed second bank.
               Try it with and without the extra EOF operand. */
            for(int i=1;!priceFile&&i<=(golf&&n<=142?3:1);i++){
                if((i&1)&&!emptyInput)continue;
                int size=steps?disSize:0;
                memcpy(disImage,image,size);
                int alt=disText(2*golf,i&1,i&2,0);
                if(alt&&(!steps||(golf?disSize<size:alt<steps)))steps=alt;
                else memcpy(image,disImage,disSize=size);
            }
            if(!steps)return 0;
            if(!golf&&disSize>ro('|')){
                for(int i=4;i<=6;i++){
                    int size=disSize;
                    memcpy(disImage,image,size);
                    int alt=disText(0,emptyInput,i,0);
                    if(alt&&disSize<=size&&(alt<steps||(alt==steps&&disSize<size)))steps=alt;
                    else memcpy(image,disImage,disSize=size);
                }
            }
            /* Price the corrected jump, compact prefix alone and
               plain layout. Any one may avoid an expensive glyph. */
            for(int compact=1;priceFile&&compact>=0;compact--){
                int size=disSize;
                memcpy(disImage,image,size);
                int alt=disText(compact,0,0,0);
                if(alt&&imageCost(image,disSize)<=imageCost(disImage,size))steps=alt;
                else memcpy(image,disImage,disSize=size);
            }
            if(golf&&(priceFile||disSize>127+2*n)){
                int size=disSize;
                memcpy(disImage,image,size);
                for(int pair=0;pair<=(emptyInput&&!priceFile?64:0);pair++){
                    if(pair){
                        int a=glyph[(pair-1)/8],b=glyph[(pair-1)%8];
                        if(a=='*'||b=='*'||(a=='}'&&strchr("{^>!",b)))continue;
                    }
                    int alt=disText(0,0,3,pair);
                    if(alt&&imageCost(image,disSize)<imageCost(disImage,size)){
                        steps=alt;size=disSize;memcpy(disImage,image,size);
                    }
                }
                memcpy(image,disImage,disSize=size);
            }
            if(golf&&(n<=25||(priceFile&&emptyInput))){
                Choice best={disSize,steps,imageCost(image,disSize)};
                tryFold(&best);
                steps=best.steps;disSize=best.len;
            }
            Choice best={disSize,steps,imageCost(image,disSize)};
            reuseBank(&best,0);
            steps=best.steps;disSize=best.len;
            fprintf(stderr,"Dis   direct text, %d instructions\n",steps);
            return 1;
        }
        if(golf&&!priceFile&&n>130&&n<=9000){
            int count=0;
            /* Price the packed counter before the literal sweeps.
               A tied literal wins, as when the reader ran last. */
            if(m==1&&n>=3000&&!firstOpen&&J==94*603+60&&!filterSize&&
               !packedLimit&&!pricedReplies&&literalStream()&&!has[JMP]&&
               bitmap()&&bitmapReader(MEM)&&mbSize>14000){
                length=mbSize;count=INT32_MAX;
            }
            layoutText(&length,&count);
            bitmapChosen=count==INT32_MAX;
            if(length){mbSize=length;return 1;}
        }
        int acc=0,count=0;
        for(int longForm=0;longForm<(m==2?1:n>1025?4:3);longForm++){
            twice=longForm==2;
            for(int i=0;i<MEM;i++)image[i]=code(i,'o');
            image[0]=code(0,'i');
            int start=image[0]+1,iptr=start,dp=1;
            count=1;acc=0;
            if(longForm){
                /* o,j sets D to 40 in two instructions. Rotate two
                   glyphs, rewind D and jump to the high code page. */
                image[40]=58;image[41]=92;image[42]=39;
                for(int i=0;i<6;i++)image[i]=code(i,"oj**ji"[i]);
                iptr=ro(58)+1;image[iptr]=code(iptr,'j');iptr++;
                acc=ro(92);dp=acc+1;
                count=7;
            }
            /* Some high bytes require previously rotated data. Reserve
               a pass of nop/rotate instructions, then use m[41] to rewind D. */
            if(longForm==3){iptr=29600;dp=105;}
            int ok=1,pre=iptr,beginData=dp;
            if(twice){
                image[dp]=glyphAt(m,dp,0);
                acc=ro(image[dp++]);
                image[iptr++]=code(pre,'*');
            }
            for(int j=0;j<n-1;j++){
                int goal=src[j].a;
                int k=literalPath(m,dp,acc,goal,115,NULL),len=0;
                if(k<0){ok=0;break;}
                for(int i=k;i;i=bfs[i].prev)len++;
                if(iptr+len+1>=MEM||(len&&dp+len>=(longForm?MEM:start))||dp+len+1>=MEM){ok=0;break;}
                acc=bfs[k].a;
                for(int q=len-1;q>=0;q--){
                    image[dp+q]=bfs[k].byte;
                    if(twice&&(bfs[k].op&128))image[dp+q]|=128;
                    image[iptr+q]=streamOp(m,iptr+q,bfs[k].op&127);
                    k=bfs[k].prev;
                }
                iptr+=len;image[iptr]=streamOp(m,iptr,'<');iptr++;
                dp+=len+1;count+=len+1;
            }
            if(!ok)continue;
            if(twice){
                int end=dp;while(end<MEM&&!valid(end,40))end++;
                int shift=end-beginData+2;
                if(end>=MEM||iptr+shift>=beginData)continue;
                for(int q=iptr-1;q>=pre;q--)
                    image[q+shift]=code(q+shift,X[(image[q]+q)%94]);
                for(int q=beginData;q<end;q++){
                    int u=q-beginData+pre;
                    image[u]=code(u,image[q]&128?'*':'o');
                    image[q]&=127;
                }
                image[end]=40;
                image[pre+shift-2]=code(pre+shift-2,'j');
                image[pre+shift-1]=code(pre+shift-1,'j');
                iptr+=shift;count+=shift+1;dp=end+1;
            }
            image[iptr]=streamOp(m,iptr,'v');length=longForm?dp:iptr+1;count++;
            if(longForm==3||(longForm&&golf&&!priceFile)){
                compactText(&length,&count,pre,iptr,beginData,twice);
            }
            break;
        }
        if(m==2||n<=1025||((emptyInput||golf)&&n<=9000))layoutText(&length,&count);
        if(!length)return 0;
        if(!golf&&m==1&&length>ro(58)+n+1){
            Choice best={length,count,length};
            initSpelling();
            distantBank(&best,58);
            distantBank(&best,94);
            length=best.len;count=best.steps;
        }
        fprintf(stderr,"%s direct text, %d instructions\n",m==2?"MU   ":m?"MB   ":"Dis  ",count);
    }
    if(m)mbSize=length;else disSize=length;
    return 1;
}
