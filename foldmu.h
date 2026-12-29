/* Copyright (C) 2026 Nunziante Immediata. GNU GPL version 3 only. */
/* Machine-resident linker for large Unshackled programs. */
enum { DMBASE=30200, DSECOND=398000, DFIRST=MEM+3, DG=VG, DI=94*291+25,
       DREAD=0, DWRITE=24, DD1=44, DD2, DBUSY, DHIGH, DHOLD, DRELOAD, DRC=55, DMLIMIT=80 };
typedef struct {int count,id,up,part,kids[4];} DNode;
typedef struct {int size,root;DNode h[512];} DTree;
static DTree dc[5];
static int dorder[FAR],dfreq[FAR],dindex[FAR],dn,dk,dproc[8],dreg[8],djump[8],dlabel[5],dword,dloop,dadvance,ddone;
static int dnext[4]={57,80,103,127};
static int dcmp(const void *a,const void *b){
    int i=*(const int *)a,j=*(const int *)b;
    return dfreq[i]!=dfreq[j]?dfreq[j]-dfreq[i]:i-j;
}
/* Four disjoint intervals each admit a legal source byte at
   every address. Leave one word between intervals for a return.
   Pad a quaternary Huffman tree to 1 mod 3 leaves. */
static void dtree(DTree *t){
    int m=t->size;
    while(m%3!=1)m++;
    for(int q=0;q<m;q++)t->h[q].id=-1;
    for(int i=m;;i++){
        DNode *u=t->h+i;
        for(int j=0;j<4;j++){
            int k=-1;
            for(int z=0;z<i;z++)if(!t->h[z].up&&(k<0||t->h[z].count<t->h[k].count))k=z;
            assert(k!=-1);u->kids[j]=k;u->count+=t->h[k].count;t->h[k].up=i;t->h[k].part=j;
        }
        if(i==m+(m-1)/3-1){t->root=i;break;}
    }
}
static void dbits(int t,int i){
    DNode *p=dc[t].h+i;
    if(p->up){
        dbits(t,p->up);
        if(dn>=WM)full("linker input overrun");
        int x=dnext[p->part]-1;
        while(x>=33&&!valid(dn,x))x--;
        assert(x>=(p->part?dnext[p->part-1]+1:33));
        muImage[dn++]=x;
    }
}
static const int dbase[]={1,9,243,6561,59049};
static int dpart(int x,int i){
    return i==3?x/6561:x%dbase[i+1]/dbase[i];
}
static void dtext(int x){
    if(dn>=6*MEM-32&&dn<6*MEM){dbits(0,dk+3);dn=DSECOND;}
    if(x<0)dbits(0,dk-x);
    else if(dindex[x])dbits(0,dindex[x]-1);
    else{
        dbits(0,dk);
        for(int i=0;i<4;i++)dbits(i+1,dpart(x,i));
    }
}
static void dmark(int s){mark(dlabel[s]);}
static void dcall(int k){call(proc(dproc+k));}
static void dcr(int k){call(proc(dreg+k));}
static void dclear(int k){power(H);dcr(k);dcr(k);}
static void dport(void){w(DG);for(int j=0;j<4;j++)w(EMPTY);}
static void dwrite(void){dcall(1);}
/* Emit a decision tree in native gates. Frequent words go
   straight to a fixed point. Escapes supply four groups of trits
   (2,3,3,2 plus prefix). Each later group applies a trit swap
   to the earlier groups, which the encoder compensates here. */
static void ddec(int t,int q){
    DNode *u=dc[t].h+q;
    if(u->up&&u->id==-1){
        if(!u->count){w(STOP-1);return;}
        if(!t){
            if(q>=dk){jump(djump[q-dk]);return;}
            int v=dorder[q];
            if(v==EMPTY){jump(dadvance);return;}
            muLiteral(op(v,H),1-v/MEM);
            jump(dword);
        }else{
            int g=t-1,m=dbase[g],b=dbase[g+1];
            int x=op(q*m,H)%b/m*m;
            if((3-g)%2)x=op(F,x)%b/m*m;
            x=op(x,H)%b/m*m;
            muLiteral(x+m-1,t==4?q/9:0);
            jump(dlabel[t]);
        }
        return;
    }
    int one=local(),two=local(),three=local();
    dcall(0);branch(DD1,one);branch(DD2,two);
    ddec(t,u->kids[0]);mark(one);branch(DD2,three);
    ddec(t,u->kids[1]);mark(two);ddec(t,u->kids[2]);mark(three);ddec(t,u->kids[3]);
}
static void dflags(int r,int x,int n){
    for(int i=0;i<n;i++,x/=3)if(x%3)flag(r+2*i+2-x%3);
}
static void dreset(int r,int n){
    for(int i=0;i<2*n;i++){int b=local();branch(r+i,b);mark(b);}
}
static int drp,drtn;
static void dinc(int k,int g,int wide,int end){
    int use=local(),read=local();
    if(wide==1){drp=use;power(H);fixedWord(WIDE+WM-1);}else power(F);
    if(wide==1){flag(DHOLD);jump(use);}else dcr(k);
    mark(read);
    for(int i=0,p=1;i<(wide==1?12:10);i++,p*=3){
        int next=local(),other=local(),inc=local();
        branch(g+2*i,next);branch(g+2*i+1,other);flag(g+2*i+1);jump(inc);
        mark(other);flag(g+2*i);mark(inc);
        if(wide==1){
            power(H);fixedWord(p>=MEM?WIDE+2*p:2*p);fixedWord(WIDE+2*WM-1-2*p-(p-1)/2);
        }else if(wide==2)muLiteral(F-2*p-(p-1)/2,0);else{
            power(H);fixedWord(2*p);fixedWord(MEM+F-2*p-(p-1)/2);
        }
        jump(use);mark(next);
    }
    if(wide==1){
        mark(end);w(DG-3);w(EMPTY);mark(use);w(P-1);w(DFIRST-5);w(P);
        branch(DHOLD,read);branch(DRELOAD,drtn);jump(end);
    }else{mark(use);dcr(k);jump(end);}
}
static int draw[4],dsaved;
static void dpack(void){
    fprintf(stderr,"MU    %d native handler cells after linking\n",pos-VS-1-(vend?VE+1-vend:0));
    dk=39;
    memset(dfreq,0,sizeof dfreq);memset(dindex,0,sizeof dindex);memset(dc,0,sizeof dc);
    for(int q=VS+1;q<pos;q++){
        if(q==vend)q=VE+1;
        dfreq[thread[q-VS]]++;
    }
    for(int i=0;i<vlen;i++)dfreq[vcode[i]]++;
    for(int i=0;i<FAR;i++)dorder[i]=i;
    qsort(dorder,FAR,sizeof *dorder,dcmp);
    dc[0].size=dk+5;
    for(int i=0;i<dk;i++){dc[0].h[i].count=dfreq[dorder[i]];dindex[dorder[i]]=i+1;}
    for(int i=0;i<4;i++)dc[i+1].size=i==3?18:dbase[i+1]/dbase[i];
    for(int i=0;i<FAR;i++)if(dfreq[i]&&!dindex[i]){
        dc[0].h[dk].count+=dfreq[i];
        for(int j=0;j<4;j++)dc[j+1].h[dpart(i,j)].count+=dfreq[i];
    }
    for(int i=1;i<=4;i++)dc[0].h[dk+i].count=1;
    for(int i=0;i<5;i++)dtree(dc+i);
    if(VSTART+4<=seedStart||VSTART+4+vlen>=22240)full("cursor overlaps bootstrap");
    for(int q=VSTART+4;q<=VSTART+4+vlen;q++){int x=33;while(!valid(q,x)||x==57||x==80)x++;muImage[q]=x;}
    int guard=VSTART+5+vlen;
    if(muImage[guard]==57||muImage[guard]==80||muImage[guard]==103){
        int x=33;while(!valid(guard,x)||x==57||x==80)x++;muImage[guard]=x;
    }
    dn=DFIRST;
    for(int i=0;i<vlen;i++)dtext(vcode[i]);
    dtext(-1);
    for(int q=VS+1;q<pos;q++){
        if(q==vend){dtext(-2);q=VE+1;}
        dtext(thread[q-VS]);
    }
    dtext(-4);

    id=ni=prologue=0;farID=MAX;firstReturn=peak=DRC;
    memset(fn,0,sizeof fn);memset(refs,0,sizeof refs);memset(dproc,0,sizeof dproc);
    memset(dreg,0,sizeof dreg);
    for(int i=0;i<5;i++){dlabel[i]=local();djump[i]=local();}
    int go=local(),readIn=local(),put=local();
    int after=local(),got=local(),second=local();
    dloop=local();dword=local();dadvance=local();ddone=fresh();
    w(J);
    for(int i=0;i<DMLIMIT;i++)flag(i);
    dflags(DREAD,DFIRST-5,12);dflags(DWRITE,VSTART+2,10);
    jump(dloop);
    mark(dadvance);branch(DHIGH,second);dinc(1,DWRITE,0,dloop);
    mark(second);flag(DHIGH);dinc(1,DWRITE,2,dloop);
    mark(dloop);power(H);dwrite();dwrite();
    mark(go);ddec(0,dc[0].root);
    mark(djump[0]);dclear(2);
    for(int i=1;i<=4;i++){ddec(i,dc[i].root);dmark(i);dcr(2);}
    mark(dword);dwrite();jump(dadvance);
    mark(djump[1]);flag(DHIGH);dreset(DWRITE,10);dflags(DWRITE,VS-1,10);
    dclear(1);muLiteral(op(VS-1,H),0);dcr(1);jump(dloop);
    mark(djump[2]);dreset(DWRITE,10);dflags(DWRITE,VE-1,10);
    dclear(1);muLiteral(op(VE-1,H),0);dcr(1);jump(dloop);
    drtn=local();mark(djump[3]);dreset(DREAD,12);dflags(DREAD,DSECOND-5,12);dclear(0);
    {
        int x=op((DSECOND-5)%MEM,H),mask=0;
        for(int p=1;p<MEM;p*=3)if(x/p%3==0)mask+=2*p;
        power(H);fixedWord(mask);
        fixedWord(WIDE+16*MEM+x);dcr(0);
    }
    jump(go);
    mark(djump[4]);
    for(int i=0;i<DMLIMIT;i++){
        int skip=local();branch(i,skip);mark(skip);flag(i);
    }
    w(J);w(WIDE+DPOST-1);w(0);
    begin(dproc[0]);dinc(0,DREAD,1,readIn);
    for(int j=0;j<4;j++){
        draw[j]=fresh();mark(draw[j]);w(CJ);branch(DBUSY,after);
        if(j&1)flag(DD1);
        if(j&2)flag(DD2);
        jump(got);
    }
    mark(got);dport();end();
    begin(dproc[1]);flag(DBUSY);jump(put);
    mark(ddone);flag(DBUSY);
    mark(after);port(ARIGHT);end();
    begin(dreg[0]);flag(DRELOAD);jump(drp);mark(drtn);end();
    mark(put);w(ARIGHT-4);w(EMPTY);begin(dreg[1]);w(P-1);w(VSTART+2);w(P);end();
    begin(dreg[2]);w(P-1);w(H+MEM);w(P);end();
    dlayout=DMBASE;linkLarge();dlayout=0;
    if(peak>=DMLIMIT||pos>=BASE-7)full("decoder does not fit");
    for(int i=0;i<4;i++)draw[i]=addr[draw[i]]-1;
    dsaved=mem[exitData+6];mem[exitData+6]=addr[ddone]-1;
    for(int q=DMBASE+1;q<pos;q++)mem[q]=thread[q-DMBASE];
    block(DMBASE+1,pos);
    cell(DI-1,code(DI-1,'o'));cell(DI,code(DI,'i'));block(DI-1,DI+1);

}
/* Switch from the unrolled initializer to the machine-resident
   decoder. When it returns, recover the normal selector exits in
   a hole left between the two parts of the compressed data. */
static int dpost(void){
    muEnd=3;muSet(29,MEM+H-1);muSet(MEM,EXIT-1);muSet(MEM+1,exitData-4);
    /* Cells 129 and 130 have already been encrypted by the seed. */
    muSet(29,128);muBase=129;muEnd=130;muImage[129]=53;muImage[130]=64;
    muSet(129,0);muImage[129]=33;muImage[130]=126;
    muShort=0;muSet(2,DMBASE);
    closingMU=2;
    for(int q=32;q<=128;q++){
        int v=q==32?CJ-1:q==33?draw[0]:DI-1;
        for(int i=0;i<4;i++){
            if(q==dnext[i])v=CJ-1;
            if(q==dnext[i]+1)v=draw[i];
        }
        muSet(q,v);
    }
    muAt(2,'j');md=DMBASE+1;muByte('i');
    int save=mc;
    mc=DPOST;md=pos-1;
    muJump(1);
    for(int q=44;q<=96;q+=4)muSet(q,0);
    muSet(39,0);muSet(97,36);
    if(md>30){muWalk(129);muJump(1);}
    closingMU=0;
    muSet(29,exitData+5);muBase=exitData+6;muEnd=exitData+7;muSet(exitData+6,dsaved);
    return save;
}
