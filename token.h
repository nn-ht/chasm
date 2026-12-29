/* Copyright (C) 2026 Nunziante Immediata. GNU GPL version 3 only. */
/* A second threaded representation for large Unshackled programs. */
enum { VPC=12, VHI=13, VVAL=15, VLO=81, VSTART=5832, VG=94*295+60,
       VDIG=100 };
/* Only the supported opcodes enter the dictionary. Width-changing
   arithmetic, input ports and table layouts keep their original link. */
static int tokenCandidate(void){
    if(n<1024||n>=MAX||!isHeap||nflags>20||records||stage||transduce||lookup)return 0;
    for(int k=0;k<=SKIP;k++)if(has[k])switch(k){
    case MOV:case CAR:case CDR:case PAIR:case TEST:case OUT:case PUSH:case POP:
    case JMP:case SETLEFT:case SETRIGHT:case SWAP:case HALT:case READ:case WRITE:
    case LIT:case BEQ:case FLIP:case JBIT:case BUMP:case SAME:break;
    default:return 0;
    }
    return 1;
}
static int vm, vlen, vbegin, vnext, vskip, vfetch, vcode[MAX*3], vloc[MAX], vop[MAX], vn;
static Ins vkeys[MAX];
static void vtoken(int op,int a,int b,int c){
    if(vlen>=22240-VSTART-5||vn>=MAX-1)full("token table full");
    for(int i=0;i<vn;i++){
        Ins x=vkeys[i];
        if(x.op==op&&x.a==a&&x.b==b&&x.c==c){vcode[vlen++]=i;return;}
    }
    vkeys[vn]=(Ins){op,a,b,c,0};vop[vn]=local();vcode[vlen++]=vn++;
}
/* Two gates store a trit. The low and high parts of a branch
   target are installed independently. Avoid a carry into the high
   part between the two actions with a single padding token. */
static void vset(int a,int begin,int end){
    for(int i=0;i<end;i++,a/=3)if(i>=begin&&a%3)flag(VDIG+2*i+2-a%3);
}
static void vreset(int begin,int end){
    for(int i=2*begin;i<2*end;i++){
        int back=local();branch(VDIG+i,back);mark(back);
    }
}
enum {VTOP=100,VLOW,VCONST,VSTORE,VCMP,VCOND,VNOP,VCASE,VPUT,VGET,VFAST,VREST,VSMALL};
enum { VBIT=90, VTABLE=729 };
static int va[729],vh[729],vl[81],vclean[10],vtarget[512];
/* A long run of equality guards shares one byte classifier.
   Each leaf returns to a complete two-part token address. */
static void vtree(int x,int d){
    int i=x;
    while(i<x+(1<<d)&&vtarget[i]==vtarget[x])i++;
    if(i==x+(1<<d)){
        int dest=VSTART+vloc[vtarget[x]];
        if(d>0)call(proc(vclean+d));
        call(proc(vh+dest/VLO));jump(vl[dest%VLO]);return;
    }
    int one=local();
    branch(VBIT+d-1,one);vtree(x,d-1);mark(one);vtree(x+(1<<(d-1)),d-1);
}
/* Close small backward edges inside the native thread. Each source
   instruction remains a possible external entry. Internal branches
   retain the cursor and go directly to the destination. */
static int nativeAt[MAX];
static void vregions(void){
    int room=340;
    memset(nativeAt,0,sizeof nativeAt);
    for(int count=12;count>=1;count--)for(int i=1;i<n;i++){
        int k=target(src[i]);if(!k||pc[k]>=i||i-pc[k]>96)continue;
        int cost=0,score=0;
        for(int j=pc[k];j<=i;j++){
            cost+=!nativeAt[j];
            switch(src[j].op){
            case TEST:case BUMP:case JBIT:score++;break;
            case MOV:case CAR:case CDR:case PAIR:case SETLEFT:case SETRIGHT:
            case JMP:case FLIP:break;
            default:cost=MAX;break;
            }
        }
        if(cost>room||score<count||!cost)continue;
        room-=cost;
        for(int j=pc[k];j<=i;j++)nativeAt[j]=1;
    }
}
static void vgo(int i){
    if(nativeAt[i])jump(nativeAt[i]);
    else{
        int dest=VSTART+vloc[i];call(proc(vh+dest/VLO));jump(vl[dest%VLO]);
    }
}
static void vfast(int i){
    Ins t=src[i];int a=t.a,b=t.b;
    int cached=0;
    if(i&&nativeAt[i-1]&&!entry[i]){
        Ins p=src[i-1];
        if(p.op==TEST||p.op==PAIR||p.op==SETLEFT||p.op==SETRIGHT)cached=p.a;
        if((p.op==CAR||p.op==CDR)&&p.a!=p.b)cached=p.b;
    }
    switch(t.op){
    case TEST:case BUMP:case JBIT:{
        int dest=pc[b],g=t.op==TEST?IFN:firstBit+a-1;
        int out=nativeAt[dest]?nativeAt[dest]:local();
        if(t.op==TEST){if(a!=cached)move(U,a);call(test);branch(IFN,out);}
        else{if(t.op==JBIT)flag(g);w(gates[g]-1);add(REF,out);}
        if(!nativeAt[dest]){vgo(i+1);mark(out);vgo(dest);return;}
        break;
    }
    case MOV:move(a,b==cached?U:b);break;
    case JMP:vgo(pc[a]);return;
    case CAR:case CDR:if(cached!=b)move(U,b);pull(a,t.op==CAR?LEFT:RIGHT);break;
    case PAIR:pair(a,b,t.c);break;
    case SETLEFT:case SETRIGHT:{
        int side=t.op==SETLEFT?LEFT:RIGHT;move(U,a);clearreg(side);put(side,b);break;
    }
    case FLIP:flag(firstBit+a-1);break;
    default:full("unsupported token");
    }
    if(!nativeAt[i+1])vgo(i+1);
}
static void vbuild(void){
    vregions();
    memset(vh,0,sizeof vh);memset(vl,0,sizeof vl);memset(vclean,0,sizeof vclean);
    vn=0;vlen=VTABLE;
    for(int k=0;k<258;k++)va[k]=local();
    for(int k=0;k<VTABLE;k++)vcode[k]=0;
    int decoder=0,vprep=0,make[128]={0},store[128][128]={{0}};
    for(int i=0;i<n;i++){
        if(vlen>22240-VSTART-12)full("token table full");
        Ins x=src[i];int k=x.op,a=x.a,b=x.b,c=x.c,l=target(x);
        vloc[i]=vlen;
        if(nativeAt[i]){vtoken(VFAST,i,0,0);nativeAt[i]=vop[vn-1];continue;}
        if(k==MOV&&b>=90){vtoken(VGET,b,0,0);vtoken(VPUT,a,0,0);}
        else if(k==LIT&&b<32){vtoken(VSMALL,b,0,0);vtoken(VSTORE,a,0,0);}
        else if(k==LIT){vtoken(VCONST,b/27,0,0);vtoken(VREST,b%27,0,0);vtoken(VSTORE,a,0,0);}
        else if(k==BEQ){
            int j=i+1;
            while(j<n&&!entry[j]&&src[j].op==BEQ&&src[j].a==a)j++;
            if(j-i>=60&&j<n){
                vtoken(VCASE,a,i,j);i=j-1;continue;
            }
            vtoken(VCMP,b,0,0);vtoken(VCOND,a,0,0);
        }
        else if(k!=JMP){
            if(l){if(k==SAME)c=0;else b=0;}
            vtoken(k,a,b,c);
        }
        if(l){
            if((vlen+VSTART)%VLO==VLO-1){
                if(k!=JMP){int t=vcode[vlen-1];vlen--;vtoken(VNOP,0,0,0);vcode[vlen++]=t;}
                else vtoken(VNOP,0,0,0);
            }
            vcode[vlen++]=-pc[l]-1;vcode[vlen++]=-1;
        }
    }
    for(int i=0;i<vlen;i++)if(vcode[i]<0){
        int l=VSTART+vloc[-vcode[i]-1],end=vlen;
        vlen=i;vtoken(VTOP,l/VLO,0,0);vtoken(VLOW,l%VLO,0,0);vlen=end;i++;
    }
    fprintf(stderr,"MU    %d tokens, %d shared actions\n",vlen,vn);
    vnext=local();vskip=local();vfetch=local();vbegin=local();
    for(int i=0;i<vn;i++)if(vkeys[i].op==VLOW)vl[vkeys[i].a]=vop[i];
    for(int i=0;i<81;i++)if(!vl[i]){int l=vlen;vtoken(VLOW,i,0,0);vlen=l;vl[i]=vop[vn-1];}
    init[VPC]=VSTART+VTABLE;
    int lowDone=local(),pre=0,cond=local(),vc=local(),entryVM=local(),jf=0,cmp1[729]={0},cmp2[729]={0};
    mark(vbegin);vset(VSTART+VTABLE,0,10);jump(entryVM);
    int apply=local();
    /* A failed condition skips both address tokens in one carry. */
    mark(vskip);power(F);crazy(VPC);
    for(int i=1,p=3;i<10;i++,p*=3){
        int next=local(),second=local(),inc=local();
        branch(VDIG+2*i,next);branch(VDIG+2*i+1,second);
        flag(VDIG+2*i+1);jump(inc);mark(second);flag(VDIG+2*i);mark(inc);
        power(H);fixedWord(2*p);fixedWord(MEM+F-2*p-(p-3)/2);jump(apply);
        mark(next);
    }
    mark(vnext);
    /* Transform the PC in place. The flags identify the first
       non-two trit, and an all-two mask leaves the higher trits alone. */
    power(F);crazy(VPC);
    for(int i=0,p=1;i<10;i++,p*=3){
        int next=local(),second=local(),inc=local();
        branch(VDIG+2*i,next);
        branch(VDIG+2*i+1,second);
        flag(VDIG+2*i+1);jump(inc);
        mark(second);flag(VDIG+2*i);mark(inc);
        power(H);fixedWord(2*p);fixedWord(MEM+F-2*p-(p-1)/2);jump(apply);
        mark(next);
    }
    mark(apply);crazy(VPC);

    mark(vfetch);w(VG);for(int j=0;j<4;j++)w(EMPTY);mark(entryVM);jump(vc);
    mark(cond);branch(IFN,vnext);jump(vskip);
    for(int i=0;i<vn;i++){
        Ins t=vkeys[i];int a=t.a,b=t.b;
        mark(vop[i]);
        switch(t.op){
        case VFAST:vfast(a);continue;
        case VTOP:{
            call(proc(vh+a));
            jump(vnext);continue;
        }
        case VLOW:{call(proc(&pre));
            vset(a,0,4);

            muLiteral(F-(VLO-1)+op(a,H)%VLO,1);jump(lowDone);continue;
        }
        case MOV:move(a,b);break;
        case VGET:move(U,a);break;
        case VPUT:move(a,U);break;
        case VCASE:{
            call(proc(&vprep));get(a);
            call(proc(&decoder));
            for(int j=0;j<512;j++)vtarget[j]=t.c;
            for(int j=t.c-1;j>=b;j--)vtarget[src[j].b==F?256:src[j].b]=pc[src[j].c];
            vtree(0,9);continue;
        }
        case VSMALL:clearreg(VVAL);literalA(a);crazy(VVAL);break;
        case VCONST:{
            int x=op(op(F,op(a*27,H)),H);
            clearreg(VVAL);muLiteral(x/27*27,1);crazy(VVAL);break;
        }
        case VREST:muLiteral(F-26+a,0);crazy(VVAL);break;
        case VSTORE:move(a,VVAL);break;
        case VCMP:{
            int ma=0,mb=0;
            for(int p=1;p<MEM;p*=3){
                int tr=a/p%3;ma+=p*(p>=729||tr==2?2:1);
                mb+=p*(p>=729?(COMPARE/p%3==0?2:0):(tr==0?1:2));
            }
            call(proc(cmp1+ma%729));call(proc(cmp2+mb%729));break;
        }
        case VCOND:finishCompare(a,COMPARE+364,0);jump(cond);continue;
        case CAR:case CDR:move(U,b);pull(a,t.op==CAR?LEFT:RIGHT);break;
        case PAIR:
            if(a=='K'){pair(a,b,t.c);break;}
            call(proc(make+b));
            if(!store[a][t.c])store[a][t.c]=local();
            jump(store[a][t.c]);continue;
        case SETLEFT:case SETRIGHT:{
            int side=t.op==SETLEFT?LEFT:RIGHT;move(U,a);
            clearreg(side);put(side,b);break;
        }
        case SWAP:move(U,'K');pull(a,LEFT);clearreg(LEFT);put(LEFT,b);break;
        case TEST:move(U,a);call(test);jump(cond);continue;
        case OUT:literalA(a);io(1);break;
        case PUSH:reserveSlot();if(a!='M')put(LEFT,a);call(push2);break;
        case POP:move(U,'K');pull(a,LEFT);call(pop1);break;
        case READ:{
            int eol=local();readByte(a);
            {
                equalByte(a,F-1,eol,1,0);jump(vnext);mark(eol);clearreg(a);literalA(10);crazy(a);
            }
            break;
        }
        case WRITE:clearreg(INV);get(a);crazy(INV);io(1);break;
        case FLIP:flag(firstBit+a-1);break;
        case BUMP:case JBIT:{
            int g=firstBit+a-1;if(t.op==JBIT)flag(g);
            w(gates[g]-1);add(REF,vnext);jump(vskip);continue;
        }
        case SAME:{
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
            call(test);jump(cond);continue;
        }
        case VNOP:break;
        case HALT:w(STOP-1);continue;
        default:full("unsupported token");
        }
        jump(vnext);
    }
    for(int k=0;k<128;k++)if(make[k]){
        begin(make[k]);reserveSlot();if(k!='M')put(LEFT,k);end();
    }
    for(int a=0;a<128;a++)for(int k=0;k<128;k++)if(store[a][k]){
        mark(store[a][k]);put(RIGHT,k);move(a,U);jump(vnext);
    }
    if(decoder){
        begin(vprep);
        int ma=364,mb=364;
        for(int p=729;p<MEM;p*=3){
            if(VSTART/p%3==1)ma+=2*p;
            if(VSTART/p%3==2)mb+=2*p;
        }
        prepare(TMP1,ma);
        clearreg(TMP2);muLiteral(op(364,H),1);crazy(TMP2);
        clearreg(VPC);muLiteral(op(mb,H),1);crazy(VPC);
        end();begin(decoder);crazy(TMP1);crazy(TMP2);crazy(VPC);
        jump(vfetch);
        for(int j=257;j>=0;j--){
            mark(va[j]);
            if(j){int k=0;while(!((j>>k)&1))k++;flag(VBIT+k);jump(va[j-(1<<k)]);}
        }
        end();
        for(int j=1;j<=9;j++)if(vclean[j]){
            begin(vclean[j]);for(int i=0;i<j;i++){int b=local();branch(VBIT+i,b);mark(b);}end();
        }
    }
    for(int a=0;a<729;a++)if(vh[a]){
        begin(vh[a]);clearreg(VHI);
        call(proc(&jf));vset(a*VLO,4,10);
        int x=op(F,a*VLO)/VLO*VLO+VLO/2;
        muLiteral(x,0);crazy(VHI);end();
    }
    mark(lowDone);crazy(VPC);jump(vfetch);
    if(pre){begin(pre);vreset(0,4);clearreg(VPC);get(VHI);crazy(VPC);end();}
    if(jf){begin(jf);vreset(4,10);end();}
    for(int k=0;k<729;k++){
        if(cmp1[k]){begin(cmp1[k]);prepare(TMP1,k+F-728);end();}
        if(cmp2[k]){int x=k;for(int p=729;p<MEM;p*=3)if(COMPARE/p%3==0)x+=2*p;
                    begin(cmp2[k]);prepare(TMP2,x);end();}
    }
    mark(vc);w(VG-3);begin(pcell(VPC));w(P-1);w(init[VPC]);w(P);end();
}
