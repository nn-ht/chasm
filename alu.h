/* Copyright (C) 2026 Nunziante Immediata. GNU GPL version 3 only. */
/* Arithmetic is on unsigned bytes. Values above the register range
   denote immediates only until this pass. */
enum { IMM=128 };
static int calc(int o,int x,int y){
    switch(o){
    case ADD:return (x+y)&255;
    case SUB:return (x+256-y)&255;
    case MUL:return (x*y)&255;
    case DIV:return y?x/y:0;
    default:return y?x%y:x;
    }
}
static int valueOf(int *v,int r){return r>=IMM?r-IMM:v[r];}
/* Interpret one bounded input path. An unconstrained read stays
   unknown until it affects a branch, arithmetic or output. */
static int inputAt(int pos,int column){
    /* Tracing successive reads visits each sparse row only once. */
    static InputRow *r;
#ifdef _OPENMP
#pragma omp threadprivate(r)
#endif
    if(!inputs)return -1;
    if(!r)r=inputs;
    while(r->prev&&r->pos>pos)r=r->prev;
    while(r->next&&r->next->pos<=pos)r=r->next;
    return r->pos==pos||(r->pos<pos&&r->val[column]==F)?r->val[column]:-1;
}
static int traceInput(int column,int first,unsigned char *out,int fuel,unsigned char *visits){
    int v[128],ip=0,k=0,pos=0;
    uint64_t bits=0;
    /* -1 is unknown, -2 is nil. Remaining negative values name
       pairs. Reset the arena for each independent input path. */
    static int cell[MEM][2]={{0,0},{-2,-2}};
    int used=1,top=0;
    static int stack[MEM];
    if(linksStack)return -1;
    memset(v,-1,sizeof v);v['N']=-2;v['Y']=-3;
    while(fuel-->0&&ip<n){
        if(visits&&visits[ip]<2)visits[ip]++;
        Ins u=src[ip++];int a=u.a,b=u.b,c=u.c;
        switch(u.op){
        case READ:
            if(column>=0)v[a]=inputAt(++pos,column);
            else if(first<0)return -1;
            else if(!pos++)v[a]=first;
            else if(singleInput)v[a]=F;
            else return -1;
            break;
        case PAIR:
            if(++used>=MEM||a=='K')return -1;
            cell[used][0]=v[b];cell[used][1]=v[c];v[a]=-2-used;break;
        case PUSH:
            if(top==MEM)return -1;
            stack[top++]=v[a];break;
        case SWAP:case POP:
            if(!top)return -1;
            v[a]=stack[top-1];
            if(u.op==POP)top--;else stack[top-1]=v[b];
            break;
        case TEST:
            if(a=='K'){if(!top)ip=pc[b];break;}
            if(v[a]>-2)return -1;
            if(v[a]==-2)ip=pc[b];
            break;
        case CAR:case CDR:
            if(v[b]>-3)return -1;
            v[a]=cell[-2-v[b]][u.op==CDR];break;
        case SETLEFT:case SETRIGHT:
            if(v[a]>-4)return -1;
            cell[-2-v[a]][u.op==SETRIGHT]=v[b];break;
        case LIT:v[a]=b;break;
        case MOV:v[a]=v[b];break;
        case ADD:case SUB:case MUL:case DIV:case MOD:
            b=valueOf(v,b);c=valueOf(v,c);
            if((unsigned)b>255||(unsigned)c>255)return -1;
            v[a]=calc(u.op,b,c);break;
        case MIX:
            if((unsigned)v[b]>255&&v[b]!=F)return -1;
            v[a]=op(v[b],c)&255;break;
        case JEQ:case BLT:
            b=valueOf(v,b);
            if((unsigned)v[a]>255||(unsigned)b>255)return -1;
            if(u.op==JEQ?v[a]==b:v[a]<b)ip=pc[c];
            break;
        case TRIT:{
            int x=v[a];
            if((unsigned)x>255)return -1;
            for(int i=0;i<b/3;i++)x/=3;
            if(x%3==b%3)ip=pc[c];
            break;
        }
        case ADJ:if((unsigned)v[a]>255)return -1;v[a]+=c>0?1:-1;break;
        case SAME:
            if((unsigned)v[a]>255||(unsigned)v[b]>255)return -1;
            if(v[a]==v[b])ip=pc[c];
            break;
        case BEQ:if(v[a]<0)return -1;if(v[a]==b)ip=pc[c];break;
        case JMP:ip=pc[a];break;
        case FLIP:case BUMP:case JBIT:{
            uint64_t m=1ULL<<(a-1);
            if(u.op!=JBIT)bits^=m;
            if(u.op!=FLIP&&(bits&m))ip=pc[b];
            break;
        }
        case WRITE:a=v[a]; /* fall through */
        case OUT:if((unsigned)a>255||k>=MEM-1)return -1;out[k++]=a;break;
        case HALT:return k;
        default:return -1;
        }
    }
    return -1;
}
static int simulate(int column,int first,unsigned char *out,int fuel){
    return traceInput(column,first,out,fuel,NULL);
}
static int newLabel(void){
    if(nsym+1>=symtab.capacity){
        if(symtab.capacity>INT32_MAX/2)error("too many labels");
        symtab.capacity=symtab.capacity?2*symtab.capacity:128;
        pc=realloc(pc,(size_t)symtab.capacity*sizeof *pc);
        if(!pc)error("out of memory");
    }
    return ++nsym;
}
static void lowerOp(int op,int a,int b,int c){append((Ins){op,a,b,c,line});}
static void assignByte(int d,int x){lowerOp(x>=IMM?LIT:MOV,d,x>=IMM?x-IMM:x,0);}
static void goTo(int l){lowerOp(JMP,l,0,0);}
static void bindLabel(int l){pc[l]=n;}
static void testTrit(int r,int i,int d,int l){lowerOp(TRIT,r,3*i+d,l);}
/* One carry exit per trit. The selected correction changes the
   first non-wrapping trit and all lower trits simultaneously. */
static void stepByte(int r,int dir){
    int wrap=newLabel(),done=newLabel();
    lowerOp(BEQ,r,dir>0?255:0,wrap);
    for(int i=0;i<6;i++){
        int next=newLabel();
        if(i<5)testTrit(r,i,dir>0?2:0,next);
        lowerOp(ADJ,r,r,dir*(i+1));goTo(done);bindLabel(next);
    }
    bindLabel(wrap);lowerOp(LIT,r,dir>0?0:255,0);bindLabel(done);
}
/* Compare most significant trits first. Equal prefixes continue
   at the next digit. Every exit tests only byte-valued operands. */
static void compareBytes(int x,int y,int lt,int hit){
    int miss=newLabel();
    for(int i=5,p=243;i>=0;i--,p/=3){
        int next=i?newLabel():lt?miss:hit;
        if(y>=IMM){
            int d=(y-IMM)/p%3;
            if(lt)for(int j=0;j<d;j++)testTrit(x,i,j,hit);
            testTrit(x,i,d,next);goTo(miss);
        }else{
            int a=newLabel(),b=newLabel();
            testTrit(x,i,0,a);testTrit(x,i,1,b);
            testTrit(y,i,2,next);goTo(miss);
            bindLabel(b);testTrit(y,i,1,next);
            if(lt)testTrit(y,i,2,hit);
            goTo(miss);
            bindLabel(a);testTrit(y,i,0,next);goTo(lt?hit:miss);
        }
        if(i)bindLabel(next);
    }
    bindLabel(miss);
}
/* Trace only complete, terminating paths. Keep one result per input
   for the direct backends. Small maps can also become ordinary
   comparisons when a native selector does not fit. */
static unsigned char byteMap[256];
static int mappedByte;
/* Split the remaining alternatives on the first distinguishing
   column of input. The other branch can reuse the same read. */
static void replies(unsigned mask,int pos,int *len,unsigned char (*out)[MEM]){
    int i=0;
    while(!(mask>>i&1))i++;
    InputRow *row=NULL;
    for(int j=i+1;j<columns;j++)if(mask>>j&1){
        for(InputRow *r=inputs;r&&r->pos>=pos;r=r->prev)
            if(r->val[i]!=r->val[j]&&(!row||r->pos<row->pos))row=r;
    }
    if(!row){
        for(int j=0;j<len[i];j++)lowerOp(OUT,out[i][j],0,0);
        lowerOp(HALT,0,0,0);return;
    }
    while(pos<row->pos){lowerOp(READ,src[0].a,0,0);pos++;}
    int yes=newLabel();
    unsigned hit=0;
    for(int j=i;j<columns;j++)if(row->val[i]==row->val[j])hit|=mask&(1u<<j);
    lowerOp(BEQ,src[0].a,row->val[i],yes);
    replies(mask^hit,pos,len,out);bindLabel(yes);
    replies(hit,pos,len,out);
}
static int foldInputs(void){
    if(columns>8||firstOpen)return 0;
    int read=0;
    while(read<n&&src[read].op!=READ)read++;
    if(read==n)return 0;
    Ins input=src[read];
    /* A large sample is cheap if every path separates early. Bound
       the generated read prefix independently of the sample size. */
    if(inputs->pos>65535){
        int seen[8][8]={{0}};
        for(InputRow *r=inputs;r;r=r->prev)if(r->pos<=65535)
            for(int i=1;i<columns;i++)for(int j=0;j<i;j++)
                if(r->val[i]!=r->val[j])seen[i][j]=1;
        for(int i=1;i<columns;i++)for(int j=0;j<i;j++)if(!seen[i][j])return 0;
    }
    int len[8];
    unsigned char (*reply)[MEM]=allocate(columns,MEM);
    for(int i=0;i<columns;i++){
        len[i]=simulate(i,-1,reply[i],inputs->pos>65535?INT32_MAX:16000000);
        if(len[i]<0){free(reply);return 0;}
    }
    /* A constant reply has no remaining input dependency. Removing
       the provisional read keeps the literal encoders available. */
    n=0;nsym=nflags=0;
    for(int i=1;i<columns;i++)
        if(len[i]!=len[0]||memcmp(reply[0],reply[i],len[0]))n=1;
    if(n)src[0]=input;
    replies(n?(1u<<columns)-1:1,1,len,reply);
    free(reply);return 1;
}
static int evaluate(void){
    unsigned char out[MEM];
    /* Closed arithmetic over many digits can outlive a short trial.
       Reserve the larger budget for a declared empty stream. */
    int k=simulate(-1,-1,out,!mathUsed?2000000:emptyInput?INT32_MAX:64000000);
    if(k>=0){
        n=nsym=nflags=0;
        for(int i=0;i<k;i++)lowerOp(OUT,out[i],0,0);
        lowerOp(HALT,0,0,0);return 1;
    }
    if(inputs)return foldInputs();
    if(emptyInput||src[0].op!=READ||firstOpen)return 0;
    int lo=readHi<0?0:readLo,hi=readHi<0?255:readHi;
    if(readHi<0&&simulate(-1,F,out,4096)!=0)return 0;
    for(int x=lo;x<=hi;x++){
        if(simulate(-1,x,out,hi-lo<4?200000:4096)!=1)return 0;
        byteMap[x]=out[0];
    }
    if(readHi>=0){
        int identity=1,constant=1;
        for(int i=lo;i<=hi;i++){
            if(byteMap[i]!=i)identity=0;
            if(byteMap[i]!=byteMap[lo])constant=0;
        }
        if(identity||constant){
            n=1;nsym=nflags=0;
            if(identity)lowerOp(WRITE,src[0].a,0,0);
            else lowerOp(OUT,byteMap[lo],0,0);
            lowerOp(HALT,0,0,0);return 1;
        }
    }
    mappedByte=1;
    if(hi-lo>=4)return 0;
    n=1;nsym=nflags=0;
    for(int i=1;i<=hi-lo;i++)lowerOp(BEQ,src[0].a,lo+i,newLabel());
    for(int i=0;i<=hi-lo;i++){
        if(i)bindLabel(i);
        lowerOp(OUT,byteMap[lo+i],0,0);lowerOp(HALT,0,0,0);
    }
    return 1;
}
static void lowerMath(void){
    if(!mathUsed)return;
    if(nreg>MAXREG)error("too many registers for byte arithmetic");
    if(evaluate())return;
    Ins *old=src;
    int count=n,labels0=nsym,*map=allocate(n,sizeof *map);
    int base=nreg,extra=0,firstFlag=nflags;
    src=NULL;n=capacity=0;
    int known[128],*join=allocate(count,sizeof *join);
    for(int i=1;i<=labels0;i++)join[pc[i]]=1;
    for(int i=0;i<count;i++){
        Ins u=old[i];map[i]=n;line=u.line;
        if(!i||join[i])memset(known,-1,sizeof known);
        int a=u.a,b=u.b,c=u.c,o=u.op;
        if(o<ADD){
            if(ops[o].pattern[0]=='d')
                known[a]=o==LIT?b:o==MOV?known[b]:-1;
            append(u);continue;
        }
        if(o==MIX){
            /* Share all leaves with the same low byte, including EOF. */
            if(known[b]>=0){
                lowerOp(LIT,a,known[a]=op(known[b],c)&255,0);continue;
            }
            known[a]=-1;
            int leaf[256]={0},done=newLabel(),other=op(F,c)&255;
            for(int j=0;j<256;j++){
                int x=op(j,c)&255;
                if(x==other)continue;
                if(!leaf[x])leaf[x]=newLabel();
                lowerOp(BEQ,b,j,leaf[x]);
            }
            lowerOp(LIT,a,other,0);goTo(done);
            for(int j=0;j<256;j++)if(leaf[j]){
                bindLabel(leaf[j]);lowerOp(LIT,a,j,0);goTo(done);
            }
            bindLabel(done);continue;
        }
        if(b<IMM&&known[b]>=0&&known[b]<256)b=IMM+known[b];
        if(o==JEQ||o==BLT){
            if(b>=IMM&&o==JEQ)lowerOp(BEQ,a,b-IMM,c);
            else if(o==JEQ)lowerOp(SAME,a,b,c);
            else compareBytes(a,b,1,c);
            continue;
        }
        if(c<IMM&&known[c]>=0&&known[c]<256)c=IMM+known[c];
        known[a]=-1;
        if(b>=IMM&&c>=IMM){lowerOp(LIT,a,known[a]=calc(o,b-IMM,c-IMM),0);continue;}
        if((o==ADD||o==MUL)&&b>=IMM){int t=b;b=c;c=t;}
        if((b==c&&(o==SUB||o==MOD))||(b==IMM&&(o==DIV||o==MOD))){
            lowerOp(LIT,a,known[a]=0,0);continue;
        }
        if(c>=IMM){
            int q=c-IMM;
            if(o==MUL&&q==2){o=ADD;c=b;}
            else if(o==MUL&&q==255){o=SUB;c=b;b=IMM;}
            else if(o==MOD&&q==3){
                /* A remainder modulo three is just the low trit. */
                int zero=newLabel(),one=newLabel(),done=newLabel();
                testTrit(b,0,0,zero);testTrit(b,0,1,one);
                assignByte(a,IMM+2);goTo(done);
                bindLabel(zero);assignByte(a,IMM);goTo(done);
                bindLabel(one);assignByte(a,IMM+1);bindLabel(done);continue;
            }else if(o==ADD||o==SUB){
                if(!q||q==1||q==255){
                    assignByte(a,b);
                    if(q)stepByte(a,(o==ADD?1:-1)*(q==1?1:-1));
                    continue;
                }
                if(q>128){q=256-q;c=IMM+q;o=o==ADD?SUB:ADD;}
                /* A fixed trip count needs no byte decrementer.
                   Bump carries through the private flags and
                   leaves them all clear for the next operation. */
                int bits=0;
                while((1<<bits)<q)bits++;
                if(firstFlag+bits<=MAXFLAGS){
                    int loop=newLabel();
                    if(nflags<firstFlag+bits)nflags=firstFlag+bits;
                    assignByte(a,b);
                    for(int j=0;j<bits;j++)if((0u-q)>>j&1)lowerOp(FLIP,firstFlag+j+1,0,0);
                    bindLabel(loop);stepByte(a,o==ADD?1:-1);
                    for(int j=0;j<bits;j++)lowerOp(BUMP,firstFlag+j+1,loop,0);
                    continue;
                }
            }else if(q<2){
                assignByte(a,(o==MOD?!q:q)?b:IMM);continue;
            }
        }
        int x=base+1,y=x+1,z=y+1,h=z+1;
        int need=o==MUL||o==DIV||o==MOD?4:2;
        if(need>extra)extra=need;
        if(base+extra>MAXREG)error("no free arithmetic temporaries");
        int loop=newLabel(),done=newLabel();
        /* A byte coefficient may also be negative modulo 256.
           For a positive constant, seed the product with one copy. */
        int sign=o==MUL&&c>IMM+128?-1:1;
        int seed=o==MUL&&c>=IMM&&sign>0;
        if(sign<0)c=2*IMM+256-c;
        assignByte(x,b);assignByte(y,c-seed);
        if(o==ADD||o==SUB){
            bindLabel(loop);lowerOp(BEQ,y,0,done);
            stepByte(x,o==ADD?1:-1);stepByte(y,-1);goTo(loop);
            bindLabel(done);assignByte(a,x);
        }else if(o==MUL){
            int inner=newLabel();
            assignByte(z,seed?x:IMM);
            bindLabel(loop);lowerOp(BEQ,y,0,done);stepByte(y,-1);assignByte(h,x);
            bindLabel(inner);lowerOp(BEQ,h,0,loop);stepByte(h,-1);stepByte(z,sign);goTo(inner);
            bindLabel(done);assignByte(a,z);
        }else{
            int reset=newLabel(),finish=newLabel();
            assignByte(z,IMM);lowerOp(BEQ,y,0,finish);
            bindLabel(reset);assignByte(h,y);
            if(o==MOD)assignByte(z,IMM);
            bindLabel(loop);lowerOp(BEQ,x,0,done);stepByte(x,-1);stepByte(h,-1);
            if(o==MOD){lowerOp(BEQ,h,0,reset);stepByte(z,1);goTo(loop);}
            else {int carry=newLabel();lowerOp(BEQ,h,0,carry);goTo(loop);bindLabel(carry);stepByte(z,1);goTo(reset);}
            bindLabel(finish);if(o==MOD)assignByte(z,x);
            bindLabel(done);assignByte(a,z);
        }
    }
    for(int i=1;i<=labels0;i++)pc[i]=map[pc[i]];
    if(extra){
        nreg+=extra;
        names=realloc(names,(size_t)(nreg+1)*sizeof *names);
        if(!names)error("out of memory");
        for(int i=base+1;i<=nreg;i++)strcpy(names[i],"arithmetic temporary");
    }
    line=0;free(map);free(old);free(join);
}
