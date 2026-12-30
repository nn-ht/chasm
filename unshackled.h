/* Copyright (C) 2026 Nunziante Immediata. GNU GPL version 3 only. */
/* Malbolge Unshackled. The low ten trits are shared with the Malbolge
   linker. For constant synthesis a leading 1 is encoded by adding MEM.
   Constant synthesis rotates only trits matching the infinite prefix. */
static int rowMode,muEndCode,lowMU;
static int seedStart,seedEnd,glyphMode,slideMU;
static int speedFit,closingMU,touches,muGap,muSplit,muRoom,muMid,muStride=4;
static int mc,md,muCap,muBase,muEnd,muReset,muShort;
/* While measuring a native initializer, tag only the low D walks.
   These temporary bytes are outside the source alphabet. A single
   j encodes its start, longer walks encode both endpoints. */
enum { MU_WALK=128, MU_DEST=160, MU_HOP=192, MU_CUT=224 };
static int traceMU;
static void muByte(int o){
    if(mc>=muCap){
        if(muCap>INT32_MAX/2)error("Unshackled image too large for host offsets");
        muCap=muCap?2*muCap:65536;
        muImage=realloc(muImage,muCap);
        if(!muImage)error("no memory for Unshackled image");
    }
    muImage[mc]=code(mc,o);mc++;md++;
}
static void muJump(int to){muByte('j');md=to;}
/* Shortcuts replace infrequently used masks. Rotations and the
   remaining masks still cover both prefixes of every ten-trit word. */
static const int skip[30]={[2]=23,[4]=13,[6]=29,[8]=29,[12]=29,[13]=18,
    [16]=29,[17]=21,[20]=29,[23]=29,[26]=29};
/* Shortest forward paths. A jump past an earlier shortcut can
   leave a longer walk to the same destination. */
static unsigned char hop[34][34];
static void routes(int end,const int *jump,int sign){
    for(int t=1;t<=end;t++){
        int cost[34]={0};
        for(int i=t-1;i>=1;i--){
            int j=sign*jump[i];
            hop[i][t]=j>i&&j<=t&&cost[j]<cost[i+1]?j:0;
            cost[i]=1+cost[hop[i][t]?j:i+1];
        }
    }
}
/* Refit the jump operands to the actual mask traffic of a linked
   thread. Price a candidate by shortest paths between all pairs.
   Only forward shortcuts change, so all destinations stay reachable. */
static int samplesMU[30][30],guideMU[30][30],trainingMU,recordMU;
static long long travelMU(const int *jumps,int freq[][30]){
    long long cost=0;
    for(int t=2;t<=29;t++){
        int dist[30]={0};
        for(int p=t-1;p>=1;p--){
            int j=jumps[p];
            dist[p]=1+(j>p&&j<=t&&dist[j]<dist[p+1]?dist[j]:dist[p+1]);
            cost+=(long long)dist[p]*freq[p][t];
        }
    }
    return cost;
}
static void fitMU(int *jumps){
    long long price=travelMU(jumps,guideMU),prev;
    do{
        prev=price;
        for(int k=28;k>=2;k--)if(jumps[k]){
            int best=jumps[k];
            for(int j=k+2;j<=29;j++){
                jumps[k]=j;
                long long cost=travelMU(jumps,guideMU);
                if(cost<price){best=j;price=cost;}
            }
            jumps[k]=best;
        }
    }while(price<prev);
}
static void muWalk(int to){
    int off=mc,start=md;
    assert(to>=md);
    if(recordMU&&md>=1&&md<to&&md<29)samplesMU[md][to<29?to:29]++;
    while(md<to){
        int next=md>=0&&md<muShort?(muShort==29?hop[md][to<29?to:29]:skip[md]):0;
        if(next&&next<=to)muJump(next);else muByte('o');
    }
    if(traceMU&&start>=1&&start<29){
        int end=to<29?to:29;
        if(end>start+1){
            int last=mc-1-(to-end);
            if(last==off)muImage[off]=MU_HOP+start;
            else{muImage[off]=MU_WALK+start;muImage[last]=MU_DEST+end;}
        }
    }
}
/* The marker uses only a few of the low cells. Use other legal
   glyphs as shortcuts while constructing it and the mask bank. */
static unsigned char earlyRoute[100][100];
static int early,shortSeed;
static void routeSeed(int pass){
    int jump[100]={[1]=62,[2]=23,[3]=38,[4]=13,[33]=66,[39]=1,[58]=42,[59]=75,[60]=39,[65]=34,[79]=39,[97]=37};
    if(pass==1){
        jump[5]=35;jump[7]=34;jump[16]=47;
        jump[11]=52;jump[15]=54;
    }else{
        jump[42]=65;jump[43]=59;jump[45]=60;jump[46]=59;
        jump[48]=60;jump[49]=81;jump[52]=83;jump[53]=65;jump[54]=64;
        jump[55]=51;jump[66]=65;jump[67]=64;jump[68]=43;
        jump[58]=0;jump[84]=44;
    }
    for(int q=1;q<=97;q++){
        unsigned char distance[100];
        memset(distance,120,sizeof distance);distance[q]=0;
        int change=1;
        while(change){
            change=0;
            for(int i=97;i>=1;i--){
                int t=jump[i]&&distance[jump[i]]<distance[i+1]?jump[i]:i+1;
                if(distance[i]>1+distance[t]){
                    distance[i]=1+distance[t];earlyRoute[i][q]=t;change=1;
                }
            }
        }
    }
    early=pass;
}
static int exitJump;
static void muAt(int q,int o){
    if(closingMU==2&&md>30&&md>q){muWalk(129);muJump(1);}
    if(early){
        assert(md>0&&md<=97&&q<=97);
        if(early==3&&md>q){
            if(md==97){muJump(37);muWalk(39);}
            else if(md<=39)muWalk(39);
            else muWalk((md+muStride-1)/muStride*muStride);
            muJump(1);
        }
        while(md!=q){
            int x=earlyRoute[md][q];
            if(early==3&&x>q&&md<q)x=md+1;
            if(x==md+1)muByte('o');else muJump(x);
        }
        muByte(o);return;
    }
    if(q>=FAR){
        touches++;
        muAt(29,'j');md=muBase;
        muWalk(q);muByte(o);
        /* The first untouched odd cell holds 61 or 31. Both
           return directly to the mask bank. Count from this page. */
        int r=q%MEM+1;
        if(!(r&1)){muByte('o');r++;}
        muJump(r%6==3?32:62);muJump(1);
        return;
    }
    if(q>=MEM){
        muAt(29,'j');md=MEM;
        muWalk(q);muByte(o);muWalk(MEM+muEnd);muJump(62);muWalk(extended?62:64);muJump(1);
        return;
    }
    if(q>129||(vm&&q==129)){
        touches++;
        muAt(29,'j');md=muBase;
        muWalk(q);muByte(o);
        while(md<muEnd&&(muImage[md]<43||muImage[md]>(glyphMode?95:92)))muByte('o');
        muJump(muImage[md]+1);muWalk((md+muStride-1)/muStride*muStride);muJump(1);
        return;
    }
    /* Install the selector table in ascending order. A zero
       above the cursor is still available to return to the masks. */
    if(closingMU==1&&md>q){
        if(md<=30){muWalk(30);muJump(1);}
        else if(md>44&&md<=96){
            int stride=muGap||speedFit?muStride:4;
            muWalk((md+stride-1)/stride*stride);muJump(1);
        }
    }
    if(md>q&&muReset){
        int reset=md>30?44:muReset;
        if(rowMode&&md>44)reset=(md+3)/4*4;
        muWalk(reset);muJump(1);
    }
    if(md>q){
        if(md>39){muWalk(97);muJump(37);}
        if(md>q){muWalk(39);muJump(1);}
    }
    if(exitJump&&md<=29&&exitJump<=q){muWalk(29);muJump(exitJump);}
    muWalk(q);muByte(o);
}
static int muValue[32],muLoc[32],nm;
static int muOp(int a,int b){return op(a%MEM,b%MEM)+(a<MEM?MEM:0);}
/* After the last jump only the generated fill matters. A matching
   pair of consecutive words fixes every successor, including its
   infinite prefix. Check both the opcode and the six-word phase. */
static void muTail(int phase,int x,int y){
    if(golf&&!priceFile){
        int a=code(phase,x),b=code(phase+1,y),fill[6];
        for(int i=0;i<6;i++){
            int v=muOp(b,a);fill[(phase+i+2)%6]=v;a=b;b=v;
        }
        const char *ops="i</*jpov";
        while(mc%564!=phase){
            int want=fill[(mc+2)%6];
            for(int j=0;j<8;j++){
                b=code(mc+1,ops[j]);
                if(muOp(want,b)!=fill[(mc+3)%6])continue;
                for(int i=0;i<8;i++)if(muOp(b,code(mc,ops[i]))==want){
                    muByte(ops[i]);muByte(ops[j]);return;
                }
            }
            muByte('o');
        }
    }else while(mc%564!=phase)muByte('o');
    muByte(x);muByte(y);
}
typedef struct {int prev[2*MEM];unsigned char act[2*MEM];} Paths;
static Paths standard,*paths,priced,*glyphs;

static int price[33];
static int wordOp(int i,int x){
    if(i==nm)return x%3==x/MEM?ro(x%MEM)+x/MEM*MEM:-1;
    int a=muValue[i];
    return 243*low[a%MEM/243][x%MEM/243]+low[a%243][x%243]+(a<MEM?MEM:0);
}
static void muPower(int j){
    if(j<2)muAt(muLoc[j],'*');
    else {
        muPower(muValue[j]<MEM);muAt(muLoc[j],'p');
        if(muShort==29&&muLoc[j]>30)muJump(29);
    }
}
/* Price a visit by the walk to its mask and a return via 29.
   Revisit a word if a cheaper path is discovered after dequeuing.
   Direct text and remote pages still minimize the number of visits. */
static int *muPaths(Paths *t,int start,int weighted){
    static int todo[FAR+1],cost[FAR];
    static unsigned char queued[FAR];
    #ifdef _OPENMP
    #pragma omp threadprivate(todo,cost,queued)
    #endif
    memset(t->prev,-1,sizeof t->prev);
    for(int i=0;i<FAR;i++)cost[i]=INT32_MAX;
    int end=0,step[2][33];
    if(start<0){
        /* An unused bootstrap cell may start with any legal glyph.
           Price the first visit from the incoming D and all later
           ones from the cell just beyond the destination. */
        int q=-start,save=mc,where=md;
        for(int k=0;k<2;k++)for(int j=0;j<=nm;j++){
            mc=save;md=k?q+1:where;
            if(j<nm)muPower(j);
            muAt(q,j==nm?'*':'p');step[k][j]=mc-save;
        }
        mc=save;md=where;
        for(int x=33;x<=126;x++)if(valid(q,x)){
            t->prev[x]=x;todo[end++]=x;cost[x]=0;
        }
    }else{
        todo[end++]=start;cost[start]=0;t->prev[start]=start;
        if(start!=MEM+H){
            /* Two operations can always clear a fresh word to ones. */
            int x=MEM+H;
            cost[x]=weighted?12+price[1]+price[nm]:1280;
            t->prev[x]=x;todo[end++]=x;queued[x]=1;
        }
    }
    /* The two halves of a word transform independently. Keep each
       operand row contiguous across all masks in the inner loop. */
    int high[243][32];unsigned char lo[243][32];
    for(int j=0;j<nm;j++){
        int v=muValue[j];
        for(int i=0;i<243;i++){
            high[i][j]=(v<MEM?MEM:0)+243*low[v%MEM/243][i];
            lo[i][j]=low[v%243][i];
        }
    }
    int normal[33];
    for(int j=0;j<=nm;j++)normal[j]=(weighted?6:1024)+price[j];
    for(int i=0;i!=end;i=(i+1)%(FAR+1)){
        int b=todo[i];queued[b]=0;
        int *hi=high[b%MEM/243];unsigned char *l=lo[b%243];
        int *rate=start<0?step[cost[b]!=0]:normal;
        int base=cost[b];
        for(int j=0;j<=nm;j++){
            int x=j==nm?wordOp(j,b):hi[j]+l[j];
            if(x<0)continue;
            int c=base+rate[j];
            if(c>=cost[x])continue;
            t->prev[x]=b;t->act[x]=j;cost[x]=c;
            if(!queued[x]){
                queued[x]=1;todo[end]=x;end=(end+1)%(FAR+1);
            }
        }
    }
    return cost;
}
/* Every legal return glyph is already an initialized word. Reuse
   the same search from that word and cache it across linker trials. */
static void glyphSearch(void){
    if(glyphs)return;
    glyphs=malloc(53*sizeof *glyphs);
    if(!glyphs)return;
    #ifdef _OPENMP
    #pragma omp parallel for num_threads(workers())
    #endif
    for(int x=43;x<=95;x++)muPaths(glyphs+x-43,x,1);
}
static int cachedPage=-1,usePrice;
static int pageMask(int bit){return bit==1?43:31+bit+(bit>=8);}
enum { WIDE=4*MEM, WM=9*MEM, DPOST=355200, DMBASE=30200 };
static void muSet(int q,int v){
    if(vm&&v>=WIDE){
        int bits=(v-WIDE)/MEM;
        int one=bits!=10&&bits!=12;
        const char *path=bits==8?"231":bits==17?"23":bits==2?"21":bits==6?"31":
            bits==15?"312":bits==11?"2":bits==10?"3":bits==12?"2":bits==14?"2":bits==16?"3":NULL;
        /* 01,10 from zeros. 21,12 from ones. */
        if(!path)full("unsupported cursor prefix");
        int x=v%MEM;
        for(int i=0;path[i];i++)x=op(F,x);
        muSet(q,x+(one?MEM:0));
        for(;*path;path++){
            if(*path=='1')muPower(nm-1);
            else {muPower(1);muAt(*path=='2'?33:31,'p');}
            muAt(q,'p');
        }
        return;
    }
    if(v>=FAR){
        /* Mask trits are 2 at one high position and throughout the
           low ten places. A second 2 cancels the low permutation. */
        int page=v/MEM-2;
        muSet(q,MEM+op(F,v%MEM));
        if(page==cachedPage){
            muPower(0);muAt(27,'p');muAt(q,'p');return;
        }
        for(int i=0;;i++){
            muPower(0);muAt(pageMask(i),'p');muAt(q,'p');
            if(!page)break;
            muPower(nm-2);muAt(q,'p');
            while(!(page&1))page/=2,i++;
            page/=2;
        }
        return;
    }
    Paths *t=q>=FAR?paths+(int[]){0,1,2,3,2,1}[q%MEM%6]:
             usePrice==2?glyphs+(muImage[q]-43):usePrice?&priced:&standard;
    if(v<0||t->prev[v]<0)error("cannot construct %d at %d",v,q);
    /* A low source glyph can supply the first few trits for free. */
    if(usePrice!=2&&q>129&&q<MEM){
        int x=muImage[q];
        for(int j=0;j<nm;j++)if(muOp(muValue[j],x)==v){
            muPower(j);muAt(q,'p');return;
        }
    }
    if(t->prev[v]==v){
        if(v==H+MEM){muPower(1);muAt(q,'p');muAt(q,'p');}
        return;
    }
    muSet(q,t->prev[v]);
    if(t->act[v]==nm)muAt(q,'*');
    else {muPower(t->act[v]);muAt(q,'p');}
}
/* Search backwards along the synthesis path for the latest point
   reachable in one operation on a legal source cell. Restrict its
   glyph so that earlier writes can still use it as a return. */
static int muGlyph(int q,int v){
    for(;v>=0&&v<2*MEM;v=standard.prev[v]){
        for(int x=43;x<=92;x++)if(valid(q,x))
            for(int j=0;j<nm;j++)if(muOp(muValue[j],x)==v)return x;
        if(v==H+MEM)break;
    }
    int x=43;while(!valid(q,x))x++;return x;
}
static void muMask(int q,int a){
    assert(nm<32);muValue[nm]=a;muLoc[nm++]=q;
}
/* The marker loop needs permanently inert filler instructions. */
static void muFresh(int q,int target){
    /* The prefix is identical in every linker trial. */
    static unsigned char seed[85],op[85][32],length[85];
    if(!seed[q]){
        int *cost=muPaths(&priced,-q,0);
        if(target==PAD)for(int x=33;x<=126;x++)
            if(priced.prev[x]>=0&&quiet(q,x)&&(target==PAD||cost[x]<cost[target]))target=x;
        assert(target!=PAD&&priced.prev[target]>=0);
        while(priced.prev[target]!=target){
            assert(length[q]<32);
            op[q][length[q]++]=priced.act[target];target=priced.prev[target];
        }
        seed[q]=target;
    }
    muImage[q]=seed[q];
    for(int i=length[q];i;){
        int j=op[q][--i];
        if(j<nm)muPower(j);
        muAt(q,j==nm?'*':'p');
    }
}
/* Unused marker cells can start with no twos. One crazy with
   all ones then installs zero, without the two clearing visits. */
static void muZero(int q){
    if((q>68&&q<80)||q>84)for(int x=33;x<=126;x++)
        if(valid(q,x)&&op(H,x)==0){
            muImage[q]=x;muPower(1);muAt(q,'p');return;
        }
    muSet(q,0);
}
static void muSeed(void){
    for(int i=0;i<(vm?WM:MEM);i++)muByte('o');
    mc=99;md=1;
    muImage[0]=code(0,'i');
    muImage[35]=82;muImage[36]=81;muImage[37]=80;
    muImage[38]=118;muImage[39]=94;muImage[40]=41;
    muImage[41]=92;muImage[97]=36;
    muWalk(35);
    muByte('p');muByte('p');muByte('o');muByte('p');muByte('p');
    muAt(38,'*');muAt(40,'p');
    /* On the walk back to 36 the next rotation discards A.
       Rotate two legal source glyphs into free jumps to 23 and 13. */
    {
        muImage[4]=36;
        muWalk(97);muJump(37);muWalk(39);muJump(1);
        muWalk(2);muByte('*');muWalk(4);muByte('*');muShort=5;
    }
    muAt(36,'*');muAt(41,'p');
    muAt(38,'*');muAt(34,'p');muAt(34,'p');
    muAt(36,'*');muAt(37,'p');muAt(34,'p');
    muMask(36,0);muMask(38,H+MEM);muMask(34,80);
    muMask(37,H+MEM+40);muMask(40,2);muMask(41,H+MEM+1);
    muPaths(&standard,MEM+H,0);

    if(vm){
        /* Visit an address with a high rotated trit before the
           12-trit seed. The repeating-one address has residue five
           in the tail, so 61 returns through the zero at 62. */
        muSet(62,0);muSet(56,20);muAt(56,'*');muPower(0);muAt(56,'p');
        muAt(56,'j');muJump(62);muJump(1);
    }
    /* Offset the marker by six turns, or five for a smaller bank.
       When its 2 returns to trit two the other rotor holds 2*3^9
       or 2*3^8, independently of the initial rotation width.
       All jumps in the loop stay inside the width already visited. */
    muImage[44]=54;muImage[52]=82;muImage[58]=41;
    muImage[59]=code(59,'*');muImage[60]=code(60,'i');
    muImage[64]=code(64,'j');muImage[65]=code(65,'i');
    muImage[82]=code(82,'p');muImage[83]=code(83,'i');
    muImage[10]=code(10,'j');muImage[12]=code(12,'j');muImage[13]=code(13,'i');
    muImage[33]=code(33,'i');
    if(shortSeed){
        muImage[1]=61;muImage[3]=37;muImage[5]=34;muImage[7]=33;
        muImage[16]=46;muImage[11]=51;muImage[15]=53;muImage[79]=38;
        routeSeed(1);
    }
    int text=!nb&&!has[READ]&&has[OUT];
    for(int i=19;i<33;i++)muFresh(i,PAD);
    muFresh(66,64);muFresh(67,63);muFresh(68,42);
    muFresh(81,41);muFresh(84,43);
    int data[]={64,58,-1,59,58,H+MEM+9,59,80,-1,18,-1,64,63,50,-1,-1};
    for(int i=0;i<16;i++)if(data[i]>=0)muFresh(i+42,data[i]);
    int shift=vm?8:(text||rowMode||lowMU)?5:6;
    for(int i=0;i<shift;i++)muAt(47,'*');
    muAt(42,'i');
    seedStart=mc;
    int top=shift==5?6561:19683;
    assert(mc<2*top);
    /* Move whole writes into the gap after the actual bootstrap. */
    muGap=!vm&&!rowMode&&!lowMU&&nb&&golf&&!priceFile?mc+2:0;
    if(vm){
        mc=6*MEM+1;md=45;
        for(int q=31;q<=33;q+=2){
            muSet(q,MEM+H);
            muPower(1);muAt(44,'p');muAt(q,'p');muPower(1);muAt(q,'p');muAt(44,'*');
        }
        muAt(44,'i');
        if(mc>DPOST)full("wide seed too long");
    }
    mc=2*top+1;md=45;
    if(shortSeed)routeSeed(2);
    if(text)while(top>243){muAt(44,'*');top/=3;}

    /* Clone the high trit and shift it down to each lower place.
       Each mask is a fixed point under either zero or all ones. */
    int p=top;
    for(int i=0;p;i++,p/=3){
        int q=5+2*i;
        muSet(q,MEM+H);
        muPower(1);muAt(44,'p');muAt(q,'p');
        muPower(1);muAt(q,'p');
        for(int k=0;k<i;k++)muAt(q,'*');
        muSet(q+1,MEM+H);
        muPower(1);muAt(q,'p');muAt(q+1,'p');
        muMask(q,2*p);muMask(q+1,MEM+H+p);
    }
    muPaths(&standard,MEM+H,0);
    if(muGap){
        /* The first mask bank can only form some addresses. At most
           one high trit is needed to reach the next power of three. */
        while(muGap<=2*top&&standard.prev[muGap-1]<0)muGap++;
        assert(muGap<=2*top);
        muSet(27,muGap-1);
    }
    int last=text?17:rowMode||lowMU?23:25,mask=3*top-1;
    muSet(last,mask);if(lowMU)muSet(25,mask);muMask(last,mask);
    if(!nb&&!has[OUT]&&nphys<=20)return;
    for(int q=5,p=top;q<last;q+=2,p/=3){
        if(nb&&skip[q]&&skip[q+1])continue;
        muSet(q,MEM+H);
        muPower(last+1);muAt(q,'p');
        muPower(q+2);muAt(q,'p');
        muPower(1);muAt(q,'p');
        muValue[q+1]=mask-2*p;
        if(nb&&skip[q+1])continue;
        muSet(q+1,MEM+H);
        muPower(1);muAt(q,'p');muAt(q+1,'p');
        muValue[q+2]=H+mask/2-p+MEM;
    }
    if(text){muSet(18,MEM+H);muPower(last+1);muAt(18,'p');return;}
    muSet(28,MEM+H);muPower(last+1);muAt(28,'p');muMask(28,MEM+H+mask/2);
    if(rowMode)return;
    if(lowMU){
        muMask(25,mask);
        if(seedStart+4>=BASE||COMPARE+735>=13122)full("no room for compact thread");
    }
    /* Spend the space before the thread on return cells. Stop
       while another reset and the jump still fit below BASE. */
    muStride=slideMU?1:tight>=2||speedFit?2:4;
    int q=44;
    if(shortSeed){
        early=3;
        for(int i=96;i>=44;i-=muStride){
            if(i==79)muSet(i,0);else muZero(i);
        }
        early=0;q=97;
        if(lowMU)return;
        if(mc>=BASE-150)full("no room for marker");
    }else if(muGap)for(;q<=96&&mc+300<BASE;q+=muStride)muZero(q);
    if(vm){
        for(int q=31;q<=33;q+=2){
            muPower(0);muAt(q,'p');
            muPower(last+1);muAt(q,'p');muPower(1);muAt(q,'p');
        }
        muSet(27,WIDE+WM-1);
    }
    muAt(muGap||vm?27:25,'i');
    assert(mc<(muGap?BASE:49000)-3);
    seedEnd=mc;
    if(trainingMU&&gateFloor&&!printMode)for(int i=0;i<NG+3;i++){
        int v=orderMU[i];
        if(v<=seedStart+1||(v>39365&&v<=seedEnd+1))full("return near marker");
    }
    mc=vm?WM:MEM;md=muGap||vm?28:26;
    if(muGap)for(;q<=96;q+=muStride)muZero(q);
}
/* Straight-line byte programs need no linked return gates. Use
   one reusable register bank. Odd cells lead back to the masks.
   The emitted instruction stream can grow past any bank address. */
static int linearIO(void){
    if(has[OUT]+has[READ]+has[WRITE]!=n-1||has[HALT]!=1)return 0;
    for(int i=0;i<n;i++)if(src[i].op==WRITE&&src[i].a<90)return 0;
    return 1;
}
static void muLinear(int low){
    if(low){
        /* A byte register needs only the two powers and a single
           all-twos mask. Place them right before the live bank. */
        muShort=0;
        muSet(4,MEM+H);muPower(26);muAt(4,'p');
        int reset=5+nphys;
        muSet(reset,MEM+H);muAt(reset,'p');
        muAt(reset,'j');md=1;muReset=reset;
    }else if(has[READ]){
        muBase=49000;muEnd=muBase+2*nphys;
        muSet(29,muBase-1);
        for(int q=muBase+1;q<muEnd;q+=2){
            int x=43;while(!valid(q,x))x++;muImage[q]=x;
        }
    }
    for(int i=0;i<n;i++){
        Ins u=src[i];
        if(u.op==HALT){muByte('v');break;}
        int q=low?5+u.a-90:muBase+2*(u.a-90);
        if(u.op==READ){
            int save=saveRead(i);
            if(save){
                muPower(1);muAt(q,'p');muAt(q,'p');
                /* The second clear leaves H in A. Reuse it for the scratch. */
                if(low){muAt(2,'p');muAt(2,'p');}
            }
            if(md==muReset)muJump(1);
            muByte('/');
            while(i+1<n&&src[i+1].op==WRITE&&src[i+1].a==u.a){
                if(md==muReset)muJump(1);
                muByte('<');i++;
            }
            if(save){if(low)muAt(2,'p');muAt(q,'p');}
            continue;
        }
        if(!i||src[i-1].op!=u.op||src[i-1].a!=u.a){
            if(u.op==OUT)muSet(has[READ]?27:29,u.a);
            else {
                if(!low)muSet(26,MEM+H);
                for(int k=0;k<2;k++){
                    if(low){muPower(0);muAt(4,'p');}
                    else muPower(nm-2);
                    muAt(q,'p');
                }
                if(!low)muAt(26,'p');
            }
        }
        if(md==muReset)muJump(1);
        muByte('<');
    }
}
/* A compact run starts with a pointer in cell 29. Each subsequent
   pointer can be synthesized from scratch, or by changing only the
   trits that differ from the previous one. Price both before choosing
   the run boundaries. */
enum { MU_RUN=32 };
typedef struct {int cost;unsigned seq;} Move;
/* Adjacent destinations share the same upper five trits, except
   across a multiple of 243. Index the last mask by the upper half
   of its operand, keeping discovery order for equal costs. */
static unsigned char finalMask[243][33],finalCount[243];
static void pointerMasks(int lo,int hi){
    for(int x=0;x<243;x++){
        int n=0;
        for(int i=0;i<nm;i++){
            int v=muValue[i],y=low[v%MEM/243][x]+(v<MEM?243:0);
            if(y==lo||y==hi)finalMask[x][n++]=i;
        }
        finalMask[x][n++]=nm;
        finalCount[x]=n;
    }
}
static void pointerMoves(Move *m,int base,int x,int cost,unsigned seq,int depth,int wide){
    int h=x%MEM/243;
    int count=depth==1?finalCount[h]:nm+1;
    for(int j=0;j<count;j++){
        int i=depth==1?finalMask[h][j]:j;
        if(wide&&i==nm)continue;
        int y=wordOp(i,x);
        if(y<0)continue;
        int c=cost+price[i]+(seq!=0);
        unsigned w=(seq<<6)+i+1;
        if(y>base&&y<=base+MU_RUN&&c<m[y-base].cost)m[y-base]=(Move){c,w};
        if(depth>1)pointerMoves(m,base,y,c,w,depth-1,wide);
    }
}
static void shiftPointer(unsigned w){
    if(w>63)shiftPointer(w>>6);
    int j=(w&63)-1;
    if(j!=nm)muPower(j);
    muAt(29,j==nm?'*':'p');
}
/* A glyph is both the start of this word and the return from the
   preceding word. Distance from the last pointer and the residue of
   this return are the only parameters needed for the suffix. */
typedef struct {unsigned char glyph,plan,advance,tail;} PathStep;
static void routeBlock(int first,int count,int *data,int *visits,int *setup,
                       int *better,int *next,unsigned *plan,Move (*shifts)[MU_RUN+1]){
    PathStep (*path)[MU_RUN][4]=allocate(count,sizeof *path);
    typedef struct {int glyph,plan,visits,cost;} Recipe;
    static int afterMU[MEM];
    int save=mc;
    enum {INF=100000000};
    int a[MU_RUN][4],b[MU_RUN][4],nx=count;
    int (*cost)[4]=a,(*prev)[4]=b;
    for(int j=count-1;j>=0;j--)if(visits[j]){
        int q=first+j,v=data[j],old=muImage[q];
        afterMU[j]=nx;
        int ret=q+1;
        while(ret<first+nx&&(muImage[ret]<43||muImage[ret]>95))ret++;
        int via=nx<count&&ret==first+nx;
        int saved=via?muStride-1-muImage[ret]%muStride:0;
        Recipe opts[24];int nopts=0;
        muBase=q;
        for(int x=43;x<=95;x++)if(valid(q,x)){
            muImage[q]=x;
            for(usePrice=0;usePrice<=2;usePrice++){
                mc=save;md=1;touches=0;muSet(q,v);
                opts[nopts++]=(Recipe){x,usePrice,touches,mc-save-saved*touches};
            }
        }
        usePrice=0;muImage[q]=old;
        for(int d=0;d<MU_RUN&&d<=j;d++)if(visits[j-d]){
            int k=d+nx-j;
            Move m=nx==count?(Move){0,0}:k<=MU_RUN?shifts[j-d][k]:(Move){setup[nx],0};
            for(int r=0;r<muStride;r++)prev[d][r]=INF;
            for(int s=0;s<muStride;s++){
                int tail=nx==count?0:cost[0][s]+m.cost,reset=1;
                if(nx<count&&k<MU_RUN&&cost[k][s]<tail)tail=cost[k][s],reset=0;
                for(int l=0;l<nopts;l++){
                    Recipe t=opts[l];
                    int r=muStride-1-t.glyph%muStride;
                    int c=t.cost+(d+via*s)*t.visits+tail;
                    if(c<prev[d][r]){
                        prev[d][r]=c;
                        path[j][d][r]=(PathStep){t.glyph,t.plan,reset,s};
                    }
                }
            }
        }
        int (*tmp)[4]=cost;cost=prev;prev=tmp;nx=j;
    }
    if(nx==count){free(path);return;}
    int r=0,d=0;
    for(int s=1;s<muStride;s++)if(cost[0][s]<cost[0][r])r=s;
    for(int j=nx;j<count;j=afterMU[j]){
        PathStep p=path[j][d][r];
        muImage[first+j]=p.glyph;better[j]=p.plan;r=p.tail;
        int k=d+afterMU[j]-j;
        if(p.advance||afterMU[j]==count){
            next[j-d]=afterMU[j];
            plan[j-d]=afterMU[j]<count&&k<=MU_RUN?shifts[j-d][k].seq:0;
            d=0;
        }else d=k;
    }
    free(path);
}
/* Each sweep starts by loading one mask, then visits a whole run of
   cells. A write also supplies the accumulator for the next column.
   Search backwards from the desired word, using existing sweeps first
   and inserting new passes only where no shorter path was found. */
enum { NROW=32, NCOL=96 };
typedef struct {
    unsigned shift;
    int len,rows,acc[NROW],load[NROW],until[NROW],via[NROW];
    unsigned char cmd[NROW][NCOL],seed[NCOL];
} Stripe;
typedef uint32_t Pattern;
/* Ten triplets and two possible leading trits fit in 32 bits.
   Keep the full rank (including priced passes) in the other half. */
typedef uint64_t SeenMU;
static SeenMU seenMU[65536];
static Pattern masksMU[FAR],startsMU[8];
static int budgetMU,stampMU,seedMU[8],nstartMU,valueMU;
static Pattern operandsMU[NROW+32];
static int sweepOrder;
#ifdef _OPENMP
#pragma omp threadprivate(operandsMU,sweepOrder,seenMU,stampMU,budgetMU,seedMU,nstartMU,valueMU,startsMU)
#endif
static void nextMU(void){
    if(++stampMU==32768){memset(seenMU,0,sizeof seenMU);stampMU=1;}
}
static void masksInit(void){
    if(masksMU[0])return;
    for(int i=0;i<FAR;i++){
        int v=i;
        for(int j=0;j<11;j++,v/=3)masksMU[i]|=1ULL<<(3*j+v%3);
    }
}
/* A triplet gives the permitted values of one trit. Invert all ten
   trits and the repeated leading trit in parallel. */
static inline Pattern excludeMU(Pattern w){
    /* A lone zero rules out an accumulator zero, and a lone
       one rules out a one. Reuse this test for every row. */
    Pattern t=(w>>2)&011111111111ULL;
    Pattern z=w&011111111111ULL,o=(w>>1)&011111111111ULL;
    Pattern both=(z^o)&~t;
    return w&(both|(both<<1));
}
static inline Pattern fromOperand(Pattern w,Pattern b){
    const Pattern one=011111111111ULL;
    Pattern z=w&one,o=(w>>1)&one,t=(w>>2)&one;
    Pattern first=b&one,last=b>>2&one;
    Pattern x=z^(first&(z^o));
    return x|((x^(last&(x^t)))<<1)|((t^(last&(t^o)))<<2);
}
static Pattern undoMU(Pattern w,int a){
    Pattern b=masksMU[a];
    return (b&excludeMU(w))?0:fromOperand(w,b);
}
/* Work backward from a desired pointer. One ternary pattern describes
   every predecessor reaching it with the same sequence of masks. */
static void precedeMU(Pattern w,int end,int span,Move *moves,int cost,unsigned seq,int depth){
    if(depth){
        SeenMU *s=seenMU+((w*0x9E3779B97F4A7C15ULL)>>48);
        int rank=cost+depth*128;
        uint64_t tag=((uint64_t)w<<32)|((unsigned)stampMU<<17);
        if((*s>>17)==(tag>>17)&&*s<=(tag|rank))return;
        *s=tag|rank;
        /* Test all nearby pointers whose low trits satisfy the mask. */
        if(w&(1ULL<<30))for(int j=1;j<=span;j++){
            Pattern x=masksMU[end-j];
            if((x&w)==x&&cost<moves[j].cost)moves[j]=(Move){cost,seq};
        }
        if(depth==4||cost>=53)return;
    }
    for(int k=0;k<=nm;k++){
        int c=cost+price[k]+(depth!=0);
        unsigned path=seq|((unsigned)(k+1)<<(6*depth));
        if(k!=nm){
            Pattern x=undoMU(w,muValue[k]);
            if(x&&x!=w)precedeMU(x,end,span,moves,c,path,depth+1);
        }else for(int bits=(w>>30)&(w>>27)&3;bits;bits&=bits-1){
            Pattern p=bits&-bits,x=((w<<3)&((1ULL<<30)-1))|p|(p<<30);
            if(x!=w)precedeMU(x,end,span,moves,c,path,depth+1);
        }
    }
}
static int rowOrder[NROW+1];
static inline int visitStripe(Stripe *r,Pattern w,int stop,int extra){
    if(--budgetMU<0)return 0;
    SeenMU *s=seenMU+((w*0x9E3779B97F4A7C15ULL)>>48);
    uint64_t tag=((uint64_t)w<<32)|((unsigned)stampMU<<17);
    tag|=stop+128*extra;
    if((*s^tag)<(1u<<17)&&*s>=tag)return 0;
    *s=tag;
    /* A seed is below 127, so its five highest trits are zero. */
    if((w&(011111u<<18))==(011111u<<18)){
        for(int i=0;i<nstartMU;i++)if((startsMU[i]&w)==startsMU[i]){
            r->seed[r->len]=valueMU=seedMU[i];return 1;
        }
    }
    return 2;
}
/* Without a spare sweep, only the existing rows are reachable.
   The final row can also rotate, whatever accumulator it carries. */
static int finishStripe(Stripe *r,Pattern w,int stop){
    int seen=visitStripe(r,w,stop,0);
    if(seen!=2)return seen;
    Pattern ban=excludeMU(w);
    for(int j=stop-1;j>=0;j--){
        int i=sweepOrder==3?stop-1-j:j;
        if(i==stop-1)for(int bits=(w>>30)&(w>>27)&3;bits;bits&=bits-1){
            Pattern p=bits&-bits,x=((w<<3)&((1ULL<<30)-1))|p|(p<<30);
            if(x!=w&&(i?finishStripe(r,x,i):visitStripe(r,x,0,0)==1)){
                r->cmd[i][r->len]='*';
                r->acc[i]=valueMU=wordOp(nm,valueMU);
                return 1;
            }
            if(budgetMU<=0)return 0;
        }
        if(!operandsMU[i])continue;
        if(operandsMU[i]&ban)continue;
        Pattern x=fromOperand(w,operandsMU[i]);
        if(x&&x!=w&&(i?finishStripe(r,x,i):visitStripe(r,x,0,0)==1)){
            r->cmd[i][r->len]='p';
            r->acc[i]=valueMU=muOp(r->acc[i],valueMU);
            return 1;
        }
        if(budgetMU<=0)return 0;
    }
    return 0;
}
static int stripeSearch(Stripe *r,Pattern w,int stop,int extra,int room){
    if(!extra||!room)return finishStripe(r,w,stop);
    int seen=visitStripe(r,w,stop,extra);
    if(seen!=2)return seen;
    int rows=r->rows;
    int lead=sweepOrder;
    Pattern ban=excludeMU(w);
    for(int j=stop-1;j>=-nm-1;j--){
        int act=j>=stop-lead?j-stop:j>=-lead?j+lead:j;
        if(sweepOrder==3&&act>=0)act=stop-1-act;
        int k=act<0?rowOrder[-act-1]:0;
        int toll=act<0;
        if(toll&&sweepOrder==2){
            toll=price[k]+3+r->len;
            if(toll>extra){
                if(j< -lead)break;
                continue;
            }
        }
        int rotate=act==stop-1&&act>=0;
        for(int h=rotate;h>=0;h--){
            int rot=h||(act<0&&k==nm);
            if(!rot&&act>=0&&!operandsMU[act])continue;
            if(!rot&&(operandsMU[act<0?NROW+k:act]&ban))continue;
            int bits=rot?((w>>30)&(w>>27)&3):1;
            while(bits){
                int p=bits&-bits;bits-=p;
                Pattern prev=rot?((w<<3)&((1ULL<<30)-1))|p|((Pattern)p<<30):
                    fromOperand(w,operandsMU[act<0?NROW+k:act]);
                if(prev&&prev!=w&&stripeSearch(r,prev,act<0?stop:act,extra-toll,room-(act<0))){
                    int i=(act<0?stop:act)+r->rows-rows;
                    if(act<0){
                        for(int j=r->rows++;j>i;j--){
                            r->acc[j]=r->acc[j-1];r->load[j]=r->load[j-1];
                            r->until[j]=r->until[j-1];r->via[j]=r->via[j-1];
                            memcpy(r->cmd[j],r->cmd[j-1],r->len+1);
                        }
                        memset(r->cmd[i],'o',r->len);
                        r->load[i]=k;r->acc[i]=rot?-1:muValue[k];
                    }
                    r->cmd[i][r->len]=rot?'*':'p';
                    r->acc[i]=valueMU=rot?wordOp(nm,valueMU):muOp(r->acc[i],valueMU);
                    assert(valueMU>=0);return 1;
                }
                if(budgetMU<=0)return 0;
            }
        }
    }
    return 0;
}
/* Stop a sweep as soon as a useful return is in reach. A word
   installed by a previous sweep may itself be such a return. */
static void sweepEnds(Stripe *r){
    int i=r->len,x=r->seed[i];
    for(int k=0;k<r->rows;k++){
        if(r->cmd[k][i]!='o'){
            x=r->acc[k];r->until[k]=0;
        }else if(x>=43&&x<=95&&(!r->until[k]||
            i-x%muStride<r->until[k]-r->via[k]%muStride)){
            r->until[k]=i;r->via[k]=x;
        }
    }
}
/* Keep the uniform search orders as candidates. In the mixed
   order, price each extension before choosing a mask for the next
   word. Order two charges the mask load and the prefix it crosses. */
static int extendStripe(Stripe *run,int v,int exitCost,int plan,int *slope){
    int high=INT32_MAX,first=-1,last=-1;
    int common=0;
    int best=INT32_MAX;
    Stripe opt;
    /* Until the successful unwind the rows never change. */
    for(int i=0;i<run->rows;i++)operandsMU[i]=run->acc[i]<0?0:masksMU[run->acc[i]];
    for(int i=0;i<nm;i++)operandsMU[NROW+i]=masksMU[muValue[i]];
    for(int pass=0;pass<(plan==3?4:1);pass++){
        int order=plan==3?pass:plan;
        sweepOrder=(int[]){0,1,3,2}[order];
        /* With no spare rows sweep orders 0, 1 and 2 traverse the same
           tree. A completed search is decisive for all three. */
        int same=pass&&sweepOrder!=3;
        if(same&&common>0)continue;
        Stripe t=*run;
        for(int extra=same&&common<0;extra<=7&&run->rows+extra<=26;extra++){
            budgetMU=order==1?12000:3800;nextMU();
            int budget=sweepOrder==2?(run->len+12)*extra:extra;
            if(!stripeSearch(&t,masksMU[v],t.rows,budget,26-t.rows)){
                if(!pass&&!extra&&budgetMU>0)common=-1;
                continue;
            }
            if(!pass&&!extra)common=1;
            assert(valueMU==v);
            sweepEnds(&t);
            int cost=0,returns=0;
            for(int k=0;k<t.rows;k++){
                int end=t.len+1+exitCost;
                if(t.until[k])end=t.until[k]+2+muStride-1-t.via[k]%muStride;
                else returns++;
                cost+=price[t.load[k]]+end;
            }
            if(cost<best){best=cost;opt=t;first=pass;*slope=returns;}
            cost+=returns*(muStride-1);
            if(cost<high){high=cost;last=pass;}
            break;
        }
    }
    if(first!=last)*slope=-1;
    if(best<INT32_MAX)*run=opt;
    return best;
}
typedef struct {int cost,slope;Stripe run;} SweepOption;
static void sweepOptions(int start,int i,int count,const int *data,const int *exitCost,int plan,SweepOption *out){
    int used=0;
    Stripe run={0};
    for(int j=i;j<count&&run.len<NCOL;j++,run.len++){
        int q=start+j,v=data[j];
        for(int k=0;k<run.rows;k++)run.cmd[k][run.len]='o';
        if(v==EMPTY||v==SCRATCH||valid(q,v)){run.seed[run.len]=muImage[q];sweepEnds(&run);continue;}
        /* Cursor prefixes need the full single-word synthesizer. */
        if(v<0||v>=FAR)break;
        nstartMU=0;
        for(int h=muStride-1;h>=0;h--)for(int a=33;a<=126;a++){
            if(a%muStride!=h||!valid(q,a)||(!run.rows&&(a<43||a>95)))continue;
            startsMU[nstartMU]=masksMU[a];seedMU[nstartMU++]=a;
        }
        int slope=0,extra=extendStripe(&run,v,exitCost[j+1],plan,&slope);
        if(extra==INT32_MAX)break;
        out[used++]=(SweepOption){extra,slope,run};
    }
    if(used<NCOL)out[used].cost=INT32_MAX;
}
/* Choose run boundaries by total image cost. A following run's
   first untouched glyph supplies the return after each sweep. */

static void stripesMU(int start,int count,int *data){
    masksInit();
    for(int j=0;j<=nm;j++){
        int x=j;
        while(x&&price[j]<price[rowOrder[x-1]]){
            rowOrder[x]=rowOrder[x-1];x--;
        }
        rowOrder[x]=j;
    }
    int save=mc,where=md;
    Stripe *r=allocate(count,sizeof *r);
    int *cost=allocate(count+1,sizeof *cost);
    int *exitCost=allocate(count+1,sizeof *exitCost);
    int *setup=allocate(count+1,sizeof *setup),*after=allocate(count+1,sizeof *after);
    Move back[MU_RUN+1][MU_RUN+1];
    after[count]=count;
    exitCost[count]=2+muStride-1-muImage[start+count]%muStride;
    for(int i=0;i<count;i++)if(data[i]==PAD){
        int x=33;while(!quiet(start+i,x))x++;data[i]=x;
    }
    /* Batch adjacent starts with return costs in [2,1+muStride].
       Each choice costs a fixed prefix plus one return per open row.
       A winner at both endpoints wins throughout. Replay a mixed
       order only if a different price could change its choices. */
    int batch=1;
#ifdef _OPENMP
    if(count>48)batch=workers();
#endif
    SweepOption (*option)[4][NCOL]=allocate(batch,sizeof *option);
    for(int end=count;end;){
        int lo=end-1;
        while(lo&&end-lo<batch&&muImage[start+lo]>=43&&muImage[start+lo]<=95)
            exitCost[lo--]=2;
#ifdef _OPENMP
        #pragma omp parallel for schedule(dynamic) num_threads(workers()<4*(end-lo)?workers():4*(end-lo)) if(count>48&&workers()>1)
#endif
        for(int p=0;p<4*(end-lo);p++){
            int i=lo+p%(end-lo),plan=3-p/(end-lo);
            if(data[i]!=EMPTY&&data[i]!=SCRATCH&&!valid(start+i,data[i]))
                sweepOptions(start,i,count,data,exitCost,plan,option[i-lo][plan]);
        }
        for(int i=end;i-->lo;){
            int first=start+i;
            Stripe *t=r+i;
            int x=muImage[first];
            t->len=1;t->seed[0]=x;after[i]=after[i+1];
            cost[i]=cost[i+1];
            if(data[i]!=EMPTY&&data[i]!=SCRATCH&&!valid(first,data[i])){
                mc=save;md=1;usePrice=1;muSet(29,first-1);usePrice=0;
                /* Price every incoming move once, at its destination. */
                after[i]=i;
                int load=mc-save+1;
                int span=i<MU_RUN?i:MU_RUN;
                Move *delta=back[i%(MU_RUN+1)];
                for(int j=1;j<=span;j++)delta[j].cost=load-1,delta[j].seq=0;
                nextMU();precedeMU(masksMU[first-1],first-1,span,delta,0,0,0);
                setup[i]=load-1;
                t->rows=-1;cost[i]+=load+125;
                int fixed=end;
                if(muStride>1)for(int k=0;k<NCOL;k++){
                    SweepOption *o=option[i-lo][3]+k;
                    if(o->cost==INT32_MAX||i+o->run.len+1>=end)break;
                    if(o->slope<0&&exitCost[i+o->run.len+1]!=2){
                        sweepOptions(start,i,count,data,exitCost,3,option[i-lo][3]);
                        fixed=i;break;
                    }
                }
                for(int p=0;p<4;p++)for(int k=0;k<NCOL;k++){
                    SweepOption *o=option[i-lo][p]+k;
                    if(o->cost==INT32_MAX)break;
                    int j=i+o->run.len;
                    int sum=load+cost[j+1]+o->cost;
                    if(j+1<(p==3?fixed:end))sum+=(exitCost[j+1]-2)*o->slope;
                    int to=after[j+1];
                    unsigned shift=0;
                    if(to<count&&to-i<=MU_RUN){
                        Move m=back[to%(MU_RUN+1)][to-i];
                        sum+=m.cost-setup[to];shift=m.seq;
                    }
                    if(sum<cost[i]){cost[i]=sum;*t=o->run;t->len++;t->shift=shift;}
                }
                x=t->seed[0];
            }
            exitCost[i]=x<43||x>95?exitCost[i+1]+1:2+muStride-1-x%muStride;
        }
        end=lo;
    }
    free(option);
    for(int i=0;i<count;i+=r[i].len)memcpy(muImage+start+i,r[i].seed,r[i].len);
    mc=save;md=where;recordMU=1;
    unsigned plan=0;
    for(int i=0;i<count;i+=r[i].len){
        Stripe *t=r+i;
        if(!t->rows)continue;
        if(plan)shiftPointer(plan);
        else {usePrice=1;muSet(29,start+i-1);usePrice=0;}
        plan=t->shift;
        muBase=start+i;
        if(t->rows<0){muSet(start+i,data[i]);continue;}
        for(int j=0;j<t->rows;j++){
            if(t->load[j]!=nm)muPower(t->load[j]);
            muAt(29,'j');md=muBase;
            int end=t->until[j]?t->until[j]:t->len;
            for(int k=0;k<end;k++)muByte(t->cmd[j][k]);
            if(t->until[j])muJump(t->via[j]+1);
            else{
                while(md<muEnd&&(muImage[md]<43||muImage[md]>95))muByte('o');
                muJump(muImage[md]+1);
            }
            muWalk((md+muStride-1)/muStride*muStride);muJump(1);
            if(traceMU&&muGap&&md==1&&muImage[mc-1]==code(mc-1,'j'))muImage[mc-1]=MU_CUT;
            if(muGap&&mc<=muRoom)muMid=muSplit=mc;
            else if(muGap&&records!=ROM&&mc-muMid<39366-30054-32)muSplit=mc;
        }
    }
    recordMU=0;
    free(cost);free(exitCost);free(r);free(after);free(setup);
}

/* Each visit returns D to 1. Opening a run costs one pointer
   setup and a reset. Later visits pay their distance from the
   pointer. Price both with the emitter, then optimize each page. */
static void standardBlock(int first,int count,int *data){
    static int cost[MEM+1],next[MEM],visits[MEM],better[MEM],setup[MEM];
    static unsigned path[MEM];
    int save=mc,where=md;
    int joint=(trainingMU||printMode)&&glyphMode&&glyphs&&!extended&&first<MEM;
    /* Try the longer search on the first placement with fitted gates. */
    if(joint&&first>=BASE&&count>=20&&gateFloor&&muOffset==(golf||transduce?0:94)){
        int i=0;
        while(i<count&&data[i]>=0&&data[i]<FAR)i++;
        if(i==count){stripesMU(first,count,data);return;}
    }
    Move (*shifts)[MU_RUN+1]=joint?allocate(count,sizeof *shifts):NULL;
    int rowLow=-1,rowHigh=-1;
    cost[count]=0;
    for(int j=count-1;j>=0;j--){
        int v=data[j],q=first+j;
        visits[j]=0;cost[j]=cost[j+1];setup[j]=MEM;
        if(v==EMPTY)continue;
        if(first<FAR){
            if(valid(q,v)||v==SCRATCH)continue;
            if(v==PAD){v=33;while(!quiet(q,v))v++;data[j]=v;}
        }
        mc=save;md=1;muBase=q;touches=0;muSet(q,v);
        if(!touches)continue;
        visits[j]=touches;
        if(first<FAR&&!joint){
            /* A legal source glyph can shorten a write and the
               preceding return. For the extra search price that
               return at four visits. Compare full images afterwards. */
            int best=mc,initial=muImage[q],chosen=initial;
            better[j]=0;
            int alt=glyphMode&&glyphs&&v<FAR,rate=alt?4:0;
            best-=rate*(chosen%muStride);
            for(int x=43;x<=92;x++)if(valid(q,x)&&(rate||x%muStride>=initial%muStride)){
                muImage[q]=x;
                for(usePrice=0;usePrice<=1+alt;usePrice++){
                    mc=save;md=1;touches=0;muSet(q,v);
                    mc-=rate*(x%muStride);
                    if((rate||touches<=visits[j])&&(mc<best||(mc==best&&x%muStride>chosen%muStride))){
                        best=mc;chosen=x;better[j]=usePrice;visits[j]=touches;
                    }
                }
            }
            muImage[q]=chosen;
        }
        usePrice=1;mc=save;md=1;muSet(29,q-1);usePrice=0;
        setup[j]=mc-save;
        int k=0;
        cost[j]=INT32_MAX;path[j]=0;
        Move movesTo[MU_RUN+1];
        for(int i=1;i<=MU_RUN;i++)movesTo[i]=(Move){i+j<count?setup[j+i]:0,0};
        /* Page selectors contain only zeroes and twos. A low
           mask preserves each high two, and treats each other high
           trit like the leading trit. Forbid rotations across this
           boundary. Every winning move finishes with a zero prefix. */
        if(first<FAR||!priceFile){
            int a=first<FAR?q-1:(q-1)%MEM;
            int lo=(a+1)/243,hi=(a+MU_RUN)/243;
            if(lo!=rowLow||hi!=rowHigh){rowLow=lo;rowHigh=hi;pointerMasks(lo,hi);}
            pointerMoves(movesTo,a,a,0,0,3,first>=FAR);
        }
        if(joint){memcpy(shifts[j],movesTo,sizeof movesTo);continue;}
        /* cost[j] excludes the pointer setup at j. Destination i
           opens the next group. Omit holes, which require no visits. */
        for(int i=j+1;;i++){
            if(i<count&&!visits[i])continue;
            Move m=i==count?(Move){0,0}:i-j<=MU_RUN?movesTo[i-j]:(Move){setup[i],0};
            int c=k+m.cost+cost[i];
            if(c<cost[j])cost[j]=c,next[j]=i,path[j]=m.seq;
            if(i==count||i-j>=MU_RUN)break;
            k+=(i-j)*visits[i];
        }
    }
    if(joint){
        routeBlock(first,count,data,visits,setup,better,next,path,shifts);
        free(shifts);
    }
    mc=save;md=where;
    recordMU=golf||glyphMode;
    unsigned plan=0;
    for(int i=0,end=0;i<count;i++)if(visits[i]){
        if(i>=end){
            if(plan)shiftPointer(plan);
            else {usePrice=1;muSet(29,first+i-1);usePrice=0;}
            muBase=first+i;end=next[i];plan=path[i];
        }
        usePrice=first<FAR?better[i]:0;
        muSet(first+i,data[i]);usePrice=0;
        if(traceMU&&muGap&&md==1&&muImage[mc-1]==code(mc-1,'j'))muImage[mc-1]=MU_CUT;
        if(muGap&&mc<=muRoom)muMid=muSplit=mc;
        else if(muGap&&records!=ROM&&mc-muMid<39366-30054-32)muSplit=mc;
    }
    recordMU=0;
}
/* The native decoder has a mixture of ordinary words and wide
   cursor masks. A wide constant ends a shared sweep. Measure both
   encodings with the same linked words, mask bank and incoming D. */
static void muBlock(int first,int count,int *data){
    if(!vm||!golf||first!=DMBASE+1){standardBlock(first,count,data);return;}
    int start=mc,d=md;
    unsigned char *seed=allocate(count,1);
    memcpy(seed,muImage+first,count);
    standardBlock(first,count,data);
    int end=mc,where=md,base=muBase;
    unsigned char *original=allocate(end-start+count,1);
    memcpy(original,muImage+start,end-start);
    memcpy(original+end-start,muImage+first,count);
    memcpy(muImage+first,seed,count);
    mc=start;md=d;
    stripesMU(first,count,data);
    if(mc>=end||md!=where){
        memcpy(muImage+start,original,end-start);
        memcpy(muImage+first,original+end-start,count);
        mc=end;md=where;muBase=base;
    }
    free(seed);free(original);
}
static void muPages(void){
    /* Visit a ten-trit address so W >= 20. Construct every page
       bit before the first wide transfer can increase W. */
    int x=43;while(!valid(53000,x))x++;muImage[53000]=x;
    muSet(29,52999);muAt(29,'j');muJump(x+1);
    muWalk((md+3)/4*4);muJump(1);
    /* Two adjacent high 2s distinguish the code base from every
       rotating heap pattern, even on a fixed-width machine. */
    for(int i=0;i==0||(i<10&&(1<<(i-1))<=(pos-1-FAR)/MEM);i++){
        int q=pageMask(i);
        muSet(q,i==0?8:2);
        for(int j=0;j<=i+1;j++)muAt(q,'*');
        muPower(0);muAt(q,'p');muPower(nm-2);muAt(q,'p');
    }
    /* The six fill positions have just four distinct initial words.
       Find a shortest synthesis directly from each of them. */
    paths=allocate(4,sizeof *paths);
    for(int i=0;i<4;i++)muPaths(paths+i,(int[]){MEM+H-1,61,MEM+H+29,31}[i],0);
    for(int base=FAR;base<pos;base+=MEM){
        muSet(27,base+F);muPower(0);muAt(27,'p');
        cachedPage=base/MEM-2;
        /* Offset zero is the jump predecessor and holds no word. */
        int count=pos-base<MEM?pos-base:MEM;
        muBlock(base+1,count-1,thread+(base-FAR)+1);
    }
    free(paths);
}
/* Printable constants need only six trits. After a write the value
   of cell 19 is known, so start the next search there. Store only
   the small transition programs, once per distinct preceding byte. */
static void muText(void){
    static unsigned char path[256][256][16],seen[256];
    muReset=21;muShort=5;
    nm=2;
    for(int j=6;j<19;j++)muMask(muLoc[j],muValue[j]);
    muMask(18,MEM+H+364);
    muPaths(&standard,MEM+H,0);
    muSet(19,src[0].a);muByte('<');
    for(int i=1;i<n-1;i++){
        int a=src[i-1].a,b=src[i].a;
        if(!seen[a]){
            seen[a]=1;
            muPaths(&standard,a,0);
            for(int x=0;x<256;x++){
                unsigned char *p=path[a][x];
                int v=x;
                while(standard.prev[v]!=v){
                    assert(standard.prev[v]>=0&&p[0]<14);
                    p[++p[0]]=standard.act[v];v=standard.prev[v];
                }
                if(v!=a)p[++p[0]]=nm+1;
            }
        }
        unsigned char *p=path[a][b];
        for(int k=p[0];k;k--){
            int j=p[k];
            if(j==nm)muAt(19,'*');
            else if(j==nm+1){muPower(1);muAt(19,'p');muAt(19,'p');}
            else {muPower(j);muAt(19,'p');}
        }
        if(md==21)muJump(1);
        muByte('<');
    }
    muByte('v');
}
/* For short finite inputs, fold per-position masks into the six
   middle trits of a jump address. The high trit selects unused code
   below the marker. Two low zero trits leave nine cells per reply. */
enum {KEY=7, ABC=16};
static int keyField[KEY][ABC],alpha[ABC],entries,keyIndex[MAX_INPUTS][KEY],keySize;
static int keyValue[MAX_INPUTS],unary,answer[10],nanswers;
static int keyAddr(int k){
    int h=H+6561,a=h;
    for(int i=0;i<keySize;i++)a=mixByte(keyField[i][keyIndex[k][i]],a);
    return mixByte(a,h)+1;
}
static int collisions(int *bad){
    int taken[729]={0},cost=0;
    for(int k=0;k<columns;k++){
        int q=keyAddr(k),*entry=taken+(q-6562)/9;
        int end=unary?1+keyValue[k]:4+keyValue[k]%5;
        int clash=*entry&&*entry!=keyValue[k]+1;
        if(q+end>=13122)clash=1;
        else if(end>=9){
            if(entry[1]>0)clash=1;
            entry[1]=-1;
        }
        if(clash){cost++;*bad=k;}
        *entry=keyValue[k]+1;
    }
    return cost;
}
static int keyLayout(void){
    if(columns<16||inputs->pos>KEY||nreg>MAXREG||priceFile)return 0;
    unsigned char out[MEM];
    keySize=inputs->pos;unary=1;
    for(int k=0;k<columns;k++){
        int n=simulate(k,-1,out,9000000);
        if(n<0||n>9)return 0;
        if(n==1&&out[0])unary=0;
        else for(int i=0;i<n;i++)if(out[i])return 0;
        keyValue[k]=n!=1?-1-n:out[0];
        for(int i=0;i<keySize;i++){
            int c=inputAt(i+1,k),j=0;
            if(c<0||(c>242&&c!=F))return 0;
            while(j<entries&&alpha[j]!=c)j++;
            if(j==ABC)return 0;
            if(j==entries)alpha[entries++]=c;
            keyIndex[k][i]=j;
        }
    }
    for(int k=0;k<columns;k++){
        int c=keyValue[k];
        if(unary){keyValue[k]=c<0?-1-c:1;continue;}
        if(c<0)return 0;
        int j=0;
        while(j<nanswers&&answer[j]!=c)j++;
        if(j==10)return 0;
        if(j==nanswers)answer[nanswers++]=c;
        keyValue[k]=j;
    }
    /* Merge symbols at a position only if every use of one has a
       matching key and response under the substitution. */
    for(int i=0;i<keySize;i++)for(int x=1;x<entries;x++)for(int y=0;y<x;y++){
        int ok=1;
        for(int k=0;k<columns&&ok;k++)if(keyIndex[k][i]==x){
            int m;
            for(m=0;m<columns;m++)if(keyIndex[m][i]==y&&keyValue[m]==keyValue[k]){
                int j=0;
                while(j<keySize&&(i==j||keyIndex[k][j]==keyIndex[m][j]))j++;
                if(j==keySize)break;
            }
            if(m==columns)ok=0;
        }
        if(ok)for(int k=0;k<columns;k++)if(keyIndex[k][i]==x)keyIndex[k][i]=y;
    }
    uint32_t seed=40;
    for(int i=0;i<keySize;i++)for(int j=0;j<entries;j++){
        seed=seed*1664525u+1013904223u;
        keyField[i][j]=9*((seed>>8)%729);
    }
    /* Repair collisions on the full address. Replies with identical
       effects can share a row. Fall back if the bounded search fails. */
    int bad=0,cost=collisions(&bad);
    for(int t=0;cost&&t<40000;t++){
        int other=0;
        seed=seed*1664525u+1013904223u;
        int i=(seed>>16)%keySize;
        int k=seed&1?(int)((seed>>8)%columns):bad;
        int *v=&keyField[i][keyIndex[k][i]],old=*v,p=9;
        for(int j=0;j<(int)((seed>>8)%6);j++)p*=3;
        *v+=p*((old/p+1+(int)(seed>>31))%3-old/p%3);
        int score=collisions(&other);
        if(score<=cost||((seed&63)==0&&score==cost+1))cost=score,bad=other;
        else *v=old;
    }
    if(cost)return 0;
    for(int k=0;k<columns;k++)for(int i=0;i<keySize;i++){
        int j=0,c=inputAt(i+1,k);
        while(alpha[j]!=c)j++;
        keyField[i][j]=keyField[i][keyIndex[k][i]];
    }
    return 1;
}
static void muRows(void){
    /* 121 preserves the lower five trits after two applications.
       Two high twos in the second operand add 5832. */
    int base=5832;
    /* The masks of a symbol are consecutive. Finish each run with
       a legal glyph that jumps straight to one of the zero cells. */
    int data[243],tail=0,start[ABC],cursor=6100;
    for(int i=0;i<243;i++)data[i]=EMPTY;
    for(int j=0;j<entries;j++){
        int c=alpha[j],x=0;
        while(1){
            for(x=43;x<=91;x+=4)if(valid(cursor+keySize,x))break;
            if(x<=91)break;
            cursor++;
        }
        start[j]=cursor;
        if(c==10||c==F)tail=1;else data[c]=cursor-1;
        for(int i=0;i<keySize;i++)mem[cursor++]=3*keyField[i][j];
        mem[cursor++]=x;
    }
    assert(cursor<6561);
    for(int i=base+1;i<=cursor;i++){
        int a=43;while(!valid(i,a))a++;
        muImage[i]=valid(i,mem[i])?mem[i]:a;
    }

    muReset=0;
    for(int q=44;q<=96;q+=4)muZero(q);
    muAt(30,'j');md=1;muReset=30;
    muEnd=cursor;
    muBlock(base+1,243,data);
    for(int j=0;j<entries;j++)muBlock(start[j],keySize,mem+start[j]);
    /* LF and EOF have infinite prefixes. The two mixes put them
       on adjacent remote cells in the repeating-one region. */
    if(tail){
        muEnd=2;muSet(29,MEM+H+3036);
        for(int j=0;j<entries;j++){
            if(alpha[j]==10)muSet(MEM,start[j]-1);
            if(alpha[j]==F)muSet(MEM+1,start[j]-1);
        }
    }
    for(int i=0;i<keySize;i++){
        int q=45+4*i;
        muSet(q,121);muSet(q+1,base+121);muSet(q+2,q);
    }
    for(int i=0;i<nanswers;i++)muSet(31+i,3*answer[i]);
    /* Retire the last mask before reusing cell 28 for the jump. */
    nm--;muPaths(&standard,MEM+H,0);
    muSet(29,unary?0:29);muReset=44;muSet(30,35);
    int h=H+6561;
    muSet(27,MEM+h);muSet(28,MEM+h);
    for(int i=0;i<keySize;i++){
        int q=45+4*i;
        muAt(q-1,'/');muByte('p');muByte('p');muByte('j');muByte('j');muByte('j');
        for(int k=0;k<keySize;k++)muByte(i==k?'*':'o');
        muByte('j');muJump(1);muAt(27,'p');
    }
    muByte('p');muWalk(44);muJump(1);muAt(28,'i');
    if(tail)muTail(0,'*','p');
    for(int k=0;k<columns;k++){
        int q=keyAddr(k),j=keyValue[k];
        if(unary){
            muImage[q]=code(q,'*');q++;
            while(j--){muImage[q]=code(q,'<');q++;}
        }else{
            muImage[q]=code(q,j<5?'j':'o');q++;
            muImage[q]=code(q,j<5?'o':'j');q++;
            for(int z=0;z<j%5;z++){muImage[q]=code(q,'o');q++;}
            muImage[q]=code(q,'*');q++;
            muImage[q]=code(q,'<');q++;
        }
        assert(q<13122);muImage[q]=code(q,'v');
    }
}
static void saveExit(int q,int target){
    int inv=op(target,H),mask=0;
    for(int p=1;p<MEM;p*=3)if(inv/p%3==0)mask+=2*p;
    muSet(q,mask);muSet(q+1,MEM+inv);
}
static void copyExit(int q,int from){
    muSet(q,MEM+H);muAt(from,'p');muAt(from+1,'p');muAt(q,'p');
}
#include "foldmu.h"
#include "bank.h"
static int muStart(void){
    traceMU=exitJump=0;
    int bridge=extended?42:27,reset=extended?44:30;
    recordMU=0;memset(samplesMU,0,sizeof samplesMU);
    slideMU=nb&&golf&&!priceFile&&!extended&&!lookup&&!rowMode&&(needPorts||ptrTest||records==ROM);
    shortSeed=slideMU||transduce||(!golf&&nb&&!extended&&!lookup&&!rowMode&&!priceFile);early=0;
    muSeed();if(vm)dpack();
    /* Scalar threads use only tritwise operations above the byte.
       Drop one duplicate sign trit from all masks and constants.
       Every address, including the comparison page, fits below 2*3^8. */
    if(lowMU)for(int i=0;i<nb;i++)
        if(blocks[i].first<=seedStart||blocks[i].end>=13122)full("block outside compact page");
    for(int q=lowMU?seedStart+1:131;q<(lowMU?13122:MEM);q++){
        int v=mem[q];
        if(lowMU&&v!=PAD&&v!=EMPTY&&v!=SCRATCH)mem[q]=v%19683+(v>=MEM?MEM+19683:0);
        if(valid(q,mem[q]))muImage[q]=mem[q];
    }
    /* Odd glyphs send the second j to an even zero, so the i
       through that zero resumes at cell 1. Keep the same glyph
       at the end of each block for the loader's own return. */
    if(sparsePage)for(int i=0;i<=728;i++){
        if(i<256?toByte[i]!=0:i<727)continue;
        int q=sparsePage+i,x=45;
        while(!valid(q,x))x+=2;
        assert(x<=93);muImage[q]=x;
    }
    /* Rewind D through a nearby zero. Keep all masks
       between the two powers and the block pointer. */
    int low=!nb&&!has[OUT]&&nphys<=20;
    if(!shortSeed&&!muGap&&!low&&!rowMode&&(nb||has[READ])){
        for(int q=44;q<=96;q+=muStride){
            if(nb&&!extended)muZero(q);
            else muSet(q,0);
        }
    }
    if(extended){muSet(62,0);muSet(32,0);}
    muSet(1,0);muSet(3,H+MEM);muSet(30,0);
    muLoc[0]=1;muLoc[1]=3;
    if(!nb&&!has[READ]&&has[OUT]){
        muSet(21,0);muAt(30,'j');md=1;muReset=30;
        muText();
        fprintf(stderr,"MU    %d source cells, direct text\n",mc);return 1;
    }
    if(low){
        muAt(30,'j');md=1;muReset=30;
        muLinear(1);
        fprintf(stderr,"MU    %d source cells, direct I/O\n",mc);return 1;
    }
    nm=2;
    for(int i=6;i<(lowMU?27:rowMode?26:28);i++)if(!nb||!skip[muLoc[i]])muMask(muLoc[i],muValue[i]);
    muPaths(&standard,MEM+H,0);
    int jumps[30],baseMasks=nm;
    memcpy(jumps,skip,sizeof jumps);
    int trained=tight||speedFit?3:0,more=!rowMode&&(tight>=2||!golf)&&!extended&&nb?6:0;
    static int key[9];
    if((trained||more)&&nb){
        /* Trade three shortcuts for frequent masks. Freeze them
           for the lifetime of the paths computed by glyphSearch.
           The two masks use trits 0/2 and 1/2 respectively, so
           muPower can read them without changing them. */
        int q[]={6,13,17};
        if(!glyphs){
            int *freq=priced.prev;
            memset(freq,0,FAR*sizeof *freq);
            for(int i=BASE;i<pos;i++){
                int v=mem[i],x=0,y=MEM+H;
                if(v>=MEM)continue;
                for(int t=1;t<(lowMU?19683:MEM);t*=3){
                    int d=v/t%3;
                    if(d==1)x+=2*t;
                    if(d)y+=t;
                }
                freq[x]++;freq[y]++;
            }
            for(int i=0;i<nm;i++)freq[muValue[i]]=0;
            for(int i=0;i<trained+more;i++){
                int k=0;
                for(int j=1;j<FAR;j++)if(freq[j]>freq[k])k=j;
                key[i]=k;freq[k]=0;
            }
        }
        for(int i=0;i<trained;i++){jumps[q[i]]=0;muSet(q[i],key[i]);}
        for(int i=0;i<trained;i++)muMask(q[i],key[i]);
        muPaths(&standard,MEM+H,0);
    }
    int startCode=mc,startD=md;
    int adapt=golf&&!priceFile&&(trainingMU||extended)&&!vm&&!rowMode&&nb;
    if(trainingMU){
        muShort=0;fitMU(jumps);
        muSet(4,jumps[4]-1);muSet(2,jumps[2]-1);
    }else if(tight>=2){
        /* Split the long walk to the middle masks. Keep a second
           hop through 12 to reach the high masks in two jumps. */
        muShort=0;jumps[4]=15;jumps[2]=12;jumps[12]=23;
        muSet(4,14);muSet(2,11);
    }
    if(nb)for(int i=5;i<29;i++)if(jumps[i])muSet(i,jumps[i]-1);
    muAt(30,'j');md=1;muReset=30;muShort=nb?29:5;
    int firstCode=mc;
    traceMU=adapt;
    if(nb)routes(29,jumps,1);
    if(!nb){
        muLinear(0);
        fprintf(stderr,"MU    %d source cells, direct I/O\n",mc);return 1;
    }
    if(more){
        /* The marker bank is idle during compact thread setup.
           Follow each extra mask by a jump to the block pointer. */
        for(int i=0;i<more;i++){muSet(31+2*i,key[i+trained]);muSet(32+2*i,28);}
        muAt(44,'j');md=1;
        for(int i=0;i<more;i++)muMask(31+2*i,key[i+trained]);
        muPaths(&standard,MEM+H,0);
    }
    int save=mc;
    for(int j=0;j<=nm;j++){
        mc=save;md=1;
        if(j<nm)muPower(j);
        muAt(29,'j');price[j]=mc-save;
    }
    mc=save;md=1;muPaths(&priced,MEM+H,1);
    if(rowMode){muRows();return 1;}
    if(glyphMode)glyphSearch();
    if(muGap){
        /* Gates for remote pages and the heap rotor may precede the
           comparison page. Stop before the first occupied word. */
        int end=muGap;
        while(end<COMPARE&&!mem[end])end++;
        /* Reuse the entry pointer, or the spent marker between
           page masks when the wide linker needs 27 for its cache. */
        if(records!=ROM)muSet(bridge,30053);
        muAt(reset,'j');md=1;
        muRoom=MEM+end-muGap-25;muMid=muSplit=mc;
    }
    if(extended&&!vm)muPages();
    /* Use the same native thread and ports. One low pointer serves
       every block in turn. Its final glyph returns D to the masks. */
    if(has[IN]){
        /* Use the repeating-one prefix left by the input operation
           directly. After the four branch words a 61 leads back. */
        muEnd=6;muSet(29,MEM+H-40);
        for(int i=0;i<4;i++){muSet(MEM+i,mem[H-39+i]);mem[H-39+i]=EMPTY;}
    }
    for(int i=0;i<nb;i++){
        muBase=blocks[i].first;muEnd=blocks[i].end;
        for(int q=muBase;q<=muEnd;q++){
            if(sparsePage&&q==muEnd&&q>=sparsePage&&q<sparsePage+256)continue;
            if(q<muEnd&&valid(q,mem[q]))continue;
            int x=43;while(!valid(q,x))x++;
            if(q<muEnd&&mem[q]!=EMPTY&&mem[q]!=PAD&&mem[q]!=SCRATCH)x=muGlyph(q,mem[q]);
            if(needCmp&&q==COMPARE+probe+1){x=45;while(!valid(q,x))x+=2;}
            assert(x<=92);muImage[q]=x;
        }
        muBlock(muBase,muEnd-muBase,mem+muBase);
    }
    int budget=0;
    if(traceMU){
        traceMU=0;
        budget=recodeMU(startCode,startD,firstCode,jumps,more);
    }
    int lowEnd=0,highStart=0;
    /* Relocate whole writes into the unused spans below the thread.
       Only move straight-line code ending with D=1. The i through
       cell 25 then enters the high stream with D=26 as usual. */
    if(muGap){
        int end=mc,where=md;
        if(muSplit<=MEM+5||muMid>muRoom)full("Unshackled loader overlaps data");
        mc=muGap;md=1;
        for(int i=MEM;i<muSplit;i++){
            if(i==muMid){muAt(bridge,'i');mc=30054;muAt(reset,'j');md=1;}
            muImage[mc]=33+(muImage[i]-33+i-mc)%94;mc++;
        }
        lowEnd=mc;muAt(25,'i');
        mc=MEM;md=26;muAt(30,'j');md=where;highStart=mc;
        int shift=muSplit-mc;
        for(int i=muSplit;i<end;i++)muImage[mc++]=33+(muImage[i]-33+shift)%94;
    }
    if(isHeap&&!sites){
        /* The two remote selector residues hold 61 and ...1 + 29.
           The former reaches the low exits. Install the other exit
           in the repeating-one address space. */
        muEnd=3;muSet(29,MEM+H+29);muSet(MEM,EXIT-1);muSet(MEM+1,exitData-4);
    }
    if(trained||more){nm=baseMasks;muPaths(&standard,MEM+H,0);}
    if(more)muSet(39,0); /* Restore the exit writer's return. */
    int dendcode=vm?dpost():0;
    /* Retire only the two shortcuts used by the handoff. The
       remaining forward edges are still live during exit setup. */
    muShort=0;
    if(adapt){
        jumps[2]=jumps[4]=0;routes(29,jumps,1);muShort=29;
    }
    if(adapt&&slideMU&&more&&md==40){muAt(44,'j');md=1;}
    int closeAt=mc,closeD=md;
    if(adapt&&slideMU&&md==1)fitExit();
    muSet(2,BASE-1);
    muImage[BASE-3]=code(BASE-3,'i');
    if(records==ROM){
        muReset=0;closingMU=1;
        if(!slideMU)saveExit(31,BASE-4);
        for(int q=44;q<=96;q++){
            int x=BASE-4;
            for(int i=0;i<4;i++){
                if(q==ends[i])x=EXIT-1;
                if(q==ends[i]+1)x=outlet[i]+SHIFT-4;
            }
            if(x!=BASE-4)muSet(q,x);
            else if(!slideMU)copyExit(q,31);
        }
    }else if(lookup){
        muReset=0;muSet(probe,29493);
        for(int i=0;i<729;i++){
            int q=COMPARE+probe+i,x=hits[i]?66:91;
            while(!valid(q,x))x--;
            muImage[q]=x;
        }
        for(int q=46;q<=94;q++){
            int x=q==67||q==92?J:q==68||q==93?J-1:
                  q==69?mem[COMPARE+probe]:q==94?mem[130]:BASE-4;
            muSet(q,x);
        }
    }else if(needPorts||ptrTest){
        if(needPorts){muSet(4,H+MEM);muLoc[1]=4;}
        if(!lowMU)muSet(probe,29493);
        /* Choose only odd return glyphs. Each used return goes
           straight to EXIT, with no intermediate jump. */
        int used[96]={0};
        muReset=0;
        used[61]=1;if(needPorts)used[71]=1;
        /* Right selectors begin at FIXED+3. The left row is
           seven slots farther on, with the same stride. */
        for(int i=lowMU?0:sites?-9-sites:-2;i<(needCmp?728:0);i++){
            int q=i<-2?FIXED+3*(-2-i):i==-2?UNIT+probe:i==-1?UNIT+(needPorts?spanMB(ARIGHT):94):COMPARE+probe+1+i;
            /* The immutable pair already gets its selector (71) from
               the block writer. Keep its chosen source return intact. */
            if(glyphMode&&needPorts&&q==UNIT+probe)continue;
            int x=45;while(!valid(q,x))x+=2;
            assert(x<=93);muImage[q]=x;used[x]=1;
        }
        if(slideMU){
            closingMU=1;
            muSet(94,EXIT-1);muSet(95,exitData-4);
        }else{
            /* Prepare each repeated exit once. Clearing a destination
               leaves A full of ones. The mask and inverted address are
               fixed points, so these two cells serve every copy. */
            int count=0;
            for(int x=45;x<=93;x+=2)count+=used[x];
            int share=(golf||!firstOpen)&&!priceFile&&count>=6;
            if(share){saveExit(31,EXIT-1);saveExit(33,exitData-4);}
            closingMU=1;
            for(int x=45;x<=93;x+=2)if(used[x]){
                if(!share){muSet(x+1,EXIT-1);muSet(x+2,exitData-4);}
                else {copyExit(x+1,31);copyExit(x+2,33);}
            }
        }
    }
    if(sparsePage){
        muReset=0;closingMU=1;muLoc[0]=44;muSet(1,code(1,'v'));
    }else if(slideMU){muLoc[0]=44;muSet(1,code(1,'i'));}
    exitJump=closingMU=muShort=0;muAt(2,'j');md=BASE;muByte('i');muEndCode=mc;
    if(closeD==1&&budget&&(lowMU||records==ROM)){
        packExit(lowEnd,highStart,closeAt,budget);
        muEndCode=mc;
    }
    if(adapt&&lowMU&&sparsePage&&!slideMU&&muStride==2)sparseTail();
    if(vm){if(mc>=DSECOND-4)full("exit code does not fit");mc=dendcode;}
    if(extended||isHeap||has[IN]){
        /* The six fill residues for the 39,61 seed are
           ...1-1, 61, ...1+29, 31, ...1+29, 61. */
        muTail(0,'*','p');
    }
    if(vm)fprintf(stderr,"MU    %d source cells, %d decoder cells, growing heap\n",mc,pos-DMBASE);
    else fprintf(stderr,"MU    %d source cells, %d thread cells, %s\n",
            mc,pos-(extended?FAR:BASE),sites?"static slots":isHeap?"growing heap":"0 available slots");
    return 1;
}

/* Each return gate has the same two states, but its address and
   the preceding address have different costs at every reference.
   Exchange complete gates, then relink their users and prologue. */
static int gatePrice(int q,int v){
    int best=1000;
    for(int x=43;x<=92;x++)if(valid(q,x)){
        Paths *p=glyphs+x-43;
        int cost=0,y=v;
        while(y>=0&&p->prev[y]!=y){cost+=6+price[p->act[y]];y=p->prev[y];}
        if(y<0)continue;
        if(y==MEM+H)cost+=12+price[1]+price[nm];
        if(cost<best)best=cost;
    }
    return best;
}

/* Neither side of the marker loop is live after the bootstrap.
   A whole gate must also avoid blocks, selectors and static pairs. */
static int freeGate(int v){
    if(sparsePage&&v>=sparsePage-1&&v<=sparsePage+729)return 0;
    if(mem[v-1]||mem[v]||mem[v+1])return 0;
    if(lowMU){
        for(int i=0;i<NG;i++)if(v==gates[i])return 0;
        if(v<=seedStart+1||v>=13121||(v>=COMPARE-1&&v<=COMPARE+739)||
           (v>=BASE-4&&v<=(gateFloor?gateFloor:J)-5))return 0;
    }else if(!((v>seedStart+1&&!muGap&&v<26950)||
         (v>COMPARE+739&&v<30049&&(v<29200||v>29540))||
         (v>seedEnd+1&&v<47950)||(v>J+6&&v<58800)))return 0;
    for(int i=0;i<nb;i++)if(v+1>=blocks[i].first&&v-1<=blocks[i].end)return 0;
    return 1;
}
static void priceGates(void){
    enum {K=NG+2,M=K+2*626};
    int a[M],cost[K][M]={{0}},idx[K],m=K;
    int flexible=trainingMU&&!printMode;
    memcpy(a,gates,NG*sizeof *a);a[NG]=J;a[NG+1]=CJ;
    if(flexible){
        for(int j=0;j<626;j++)for(int x=60;x<=64;x+=4){
            int v=j*94+x;
            if(freeGate(v))a[m++]=v;
        }
    }else if(glyphMode&&J==94*580+60)for(int j=582;j<591;j++)for(int x=60;x<=64;x+=4){
        int v=j*94+x;
        if(!mem[v-1]&&!mem[v]&&!mem[v+1])a[m++]=v;
    }
    for(int i=0;i<K;i++){
        idx[i]=i;
        for(int q=BASE;q<pos;q++)if(mem[q]==a[i]||mem[q]==a[i]-1){
            for(int j=0;j<m;j++)cost[i][j]+=gatePrice(q,a[j]+mem[q]-a[i]);
        }
    }
    /* Minimum cost assignment of gates to distinct addresses. */
    int u[K+1]={0},v[M+1]={0},mate[M+1]={0},via[M+1];
    for(int i=1;i<=K;i++){
        int used[M+1]={0},slack[M+1],j=0;mate[0]=i;
        for(int k=1;k<=m;k++)slack[k]=1000000000;
        do{
            used[j]=1;
            int x=mate[j],d=1000000000,y=0;
            for(int k=1;k<=m;k++)if(!used[k]){
                int c=cost[x-1][k-1]-u[x]-v[k];
                if(!flexible&&x==NG+1&&a[k-1]<J)c+=10000000;
                if(c<slack[k])slack[k]=c,via[k]=j;
                if(slack[k]<d)d=slack[k],y=k;
            }
            for(int k=0;k<=m;k++){
                if(used[k])u[mate[k]]+=d,v[k]-=d;
                else slack[k]-=d;
            }
            j=y;
        }while(mate[j]);
        while(j){mate[j]=mate[via[j]];j=via[j];}
    }
    for(int k=1;k<=m;k++)if(mate[k])idx[mate[k]-1]=k-1;
    for(int i=0;i<K;i++)orderMU[i]=a[idx[i]];
    /* A crazy gate uses its own column in each period. Stop
       below the static pair slots. */
    int best=INT32_MAX;
    for(int v=flexible?82:J+22;v<58800;v+=94){
        if(flexible&&v!=P&&!freeGate(v))continue;
        if(v!=P&&(mem[v-1]||mem[v]||mem[v+1]))continue;
        int c=0;
        for(int q=BASE;q<pos;q++)if(mem[q]==P||mem[q]==P-1)c+=gatePrice(q,v+mem[q]-P);
        if(c<best){best=c;orderMU[K]=v;}
    }
    gateFloor=J;J=orderMU[NG];CJ=orderMU[NG+1];P=orderMU[NG+2];
}
