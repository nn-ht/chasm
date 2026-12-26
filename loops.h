/* Copyright (C) 2026 Nunziante Immediata. GNU GPL version 3 only. */
/* Replace repeated adjacent calls with one call to a shared pair.
   Return gates in the pair are mutually exclusive. */
static void pairCalls(void){
    static int keys[MAX],cnt[MAX];
    int limit=id;
    for(int pass=0;pass<72;pass++){
        int freq=0,a=0,b=0;
        memset(keys,0,sizeof keys);
        for(int i=1;i<ni;i++)if(ir[i-1].kind==CALL&&ir[i].kind==CALL){
            int x=ir[i-1].x,y=ir[i].x,k=(x*31+y)%MAX;
            /* Avoid extra return levels from doubling or nesting pairs. */
            if(mergePairs&&folding&&x==y)continue;
            if(mergePairs==2&&(x>limit||y>limit))continue;
            while(keys[k]&&(x!=ir[keys[k]-1].x||y!=ir[keys[k]].x))k=(k+1)%MAX;
            if(!keys[k]){keys[k]=i;cnt[k]=0;}
            if(++cnt[k]>freq){freq=cnt[k];a=x;b=y;}
        }
        if(freq<2)break;
        int p=fresh(),stop=ni;
        memcpy(orig,ir,ni*sizeof *ir);ni=0;
        for(int i=0;i<stop;i++){
            Item t=orig[i];
            if(t.kind==CALL&&t.x==a&&i+1<stop&&orig[i+1].kind==CALL&&orig[i+1].x==b){
                fn[a].calls--;fn[b].calls--;call(p);i++;
            }else{
                if(t.kind==LAB&&fn[t.x].begin)fn[t.x].begin=ni+1;
                if(t.kind==BACK)fn[t.x].end=ni;
                add(t.kind,t.x);
            }
        }
        begin(p);call(a);call(b);end();
    }
}
/* Compile a sequence of structured loops. A two-symbol instruction
   has the same boundaries in both directions. Reserve two palindromes
   for the test and the back edge so scans can share the dispatcher. */
enum {OPEN=0,CLOSE=5,SEARCH=61,BACKWARD=62};
static int scanBits,lead,scan,skipOpen,testEnd,streamSize,reverse,loopOps;
static unsigned char sequence[MEM];
/* A run of projections can have the same store and reload at
   both ends every time. Defer the reload until the next non-walk
   action. Adjacent runs must have an explicit boundary. */
static int cursor[3],walkOp[16],writeBack,refresh;
static int walks(int *from,int m,int *best,int retryInput){
    static int moving[MEM],tok[MEM],cost[MEM],take[MEM];
    int nr=0,p=-1,left=0,right=0,x=0;
    memset(moving,0,sizeof moving);
    for(int i=0;i<m;i++){
        int a=from[i];
        if(a>=0&&i+1<m&&from[i+1]==a+1&&src[a+1].op==SETLEFT&&src[a].op==CDR){
            if(i+3==m&&from[m-1]==n-1){tok[nr++]=a;tok[nr++]=a+1;i++;continue;}
            if((x&&(!sameOp(a,x,0)||!sameOp(a+1,x+1,0)))||p==nr)return 0;
            x=a;int r=src[a].b,t=src[a].a,v=src[a+1].b;
            if(src[a+1].a!=t)return 0;
            int beginAt=nr;i+=2;
            while(i<m&&(a=from[i])>=0&&src[a].a==r&&src[a].b==r&&(src[a].op==CAR||src[a].op==CDR)){
                if(src[a].op==CAR)left=a;else right=a;
                moving[nr]=1;tok[nr++]=a;i++;
            }
            if(nr==beginAt||i>=m)return 0;
            cursor[0]=r;cursor[1]=t;cursor[2]=v;
            /* A walk may end just before input without a reload.
               In that layout no input may require a pending reload. */
            if(retryInput&&a<=-3){p=nr;i--;continue;}
            if(retryInput&&i+2<m&&from[i+2]<=-3)return 0;
            if(i+1>=m||a<0||!sameOp(a,x,0)||from[i+1]!=a+1||src[a+1].op!=CAR||
               src[a+1].a!=v||src[a+1].b!=t)return 0;
            p=nr;i++;
        }else tok[nr++]=a;
    }
    if(!left||!right)return 0;
    int count=0;
    for(int i=0;i<nr;i++)if(tok[i]>=0){
        int a=tok[i];
        if((sameOp(a,left,0)||sameOp(a,right,0))&&!moving[i])return 0;
    }
    static int candidates[16][32],ids[MEM],len[MEM],sym[MEM];
    int kindOf[16],units[16];
    int num=0;
    for(int i=0;i<nr;){
        int a=tok[i],width=1,q=1;
        if(a>=0&&i+2<nr&&tok[i+1]==a+1&&tok[i+2]==a+2&&!moving[i]&&!moving[i+1]&&
           (src[a+2].op==WRITE||src[a+2].op==HALT))width=3;
        if(a>=0&&width==1)while(i+q<nr&&tok[i+q]==a+q&&sameOp(a,a+q,0))q++;
        int k=0;
        for(;k<num;k++){
            int b=best[2*k];
            if(a<0||b<0){if(a==b)break;continue;}
            if(width!=best[2*k+1]-b+1)continue;
            int j=0;while(j<width&&sameOp(a+j,b+j,0))j++;
            if(j==width)break;
        }
        if(k==num){
            if(num==16)return 0;
            best[k*2]=a;best[k*2+1]=a+width-1;num++;
        }
        ids[count]=i;sym[count]=k;len[count++]=q;i+=q+width-1;
    }
    /* Greedily add a new run to the dictionary, based on the
       reduction after optimal segmentation of all occurrences. */
    for(int k=0;k<num;k++){
        int g=0;
        for(int i=0;i<count;i++)if(sym[i]==k){
            int d=len[i];while(d){int r=g%d;g=d;d=r;}
        }
        kindOf[k]=k;units[k]=1;
        if(g==1||g>16)continue;
        best[2*k+1]=best[2*k]+g-1;
        for(int i=0;i<count;i++)if(sym[i]==k)len[i]/=g;
    }
    int base=num;
    for(;;){
        memset(candidates,0,sizeof candidates);
        streamSize=0;
        for(int i=0;i<count;i++){
            int k=sym[i],q=len[i];
            for(int j=1;j<=q;j++){
                cost[j]=cost[j-1]+1;take[j]=k;
                for(int l=base;l<num;l++)if(kindOf[l]==k){
                    int w=units[l];
                    if(w<=j&&cost[j-w]+1<cost[j]){cost[j]=cost[j-w]+1;take[j]=l;}
                }
            }
            if(num<16)for(int w=2;w<=q&&w*(best[2*k+1]-best[2*k]+1)<32;w++){
                int gain=0;
                for(int j=1;j*w<=q;j++)if(cost[q]-cost[q-j*w]-j>gain)gain=cost[q]-cost[q-j*w]-j;
                candidates[k][w]+=gain;
            }
            while(q){int v=take[q];sequence[streamSize++]=v;q-=units[v];}
        }
        int peak=0,kind=0,width=0;
        for(int k=0;k<base;k++)for(int w=2;w<32;w++)if(candidates[k][w]>peak){
            peak=candidates[k][w];kind=k;width=w;
        }
        if(!peak)break;
        int i=0;while(sym[i]!=kind||len[i]<width)i++;
        kindOf[num]=kind;units[num]=width;int a=tok[ids[i]];
        best[2*num]=a;best[2*num+1]=a+width*(best[2*kind+1]-best[2*kind]+1)-1;num++;
    }
    for(int k=0;k<num;k++){
        int a=best[2*k];if(a>=0&&(sameOp(a,left,0)||sameOp(a,right,0)))walkOp[k]=1;
        if(retryInput&&a<=-3)walkOp[k]=2;
    }
    return num;
}
static void boundary(int motion){
    int p=cursor[0],t=cursor[1],v=cursor[2];
    int access=motion?writeBack:refresh,go=fresh(),leave=fresh();
    begin(access);branch(63,motion?leave:go);
    if(!motion)jump(leave);
    mark(go);move(U,p);pull(t,RIGHT);move(U,t);
    if(motion){clearreg(LEFT);put(LEFT,v);}else pull(v,LEFT);
    mark(leave);if(motion)flag(63);end();
}
static void structured(int restore){
    static Ins saved[512];
    if(restore){memcpy(src+lead,saved,(n-lead)*sizeof *src);n=restore;classify();}
    int first=0,longRuns=(restore||n>=MAX)&&has[JMP]>2;
    for(int i=0;i<n;i++)if(src[i].op==PAIR)first=i+1;
    while(first<n&&src[first-1].op!=JMP)first++;
    while(longRuns&&first<n&&(src[first].op==MOV||src[first].op==SETLEFT||src[first].op==SETRIGHT))first++;
    if(first>=n||first>=MAX/2)full("no structured suffix");
    for(int i=0;i<first;i++)if(target(src[i])&&pc[target(src[i])]>first)full("branch crosses stream entry");
    static int from[MEM],end[MEM],symb[MEM],best[MEM];
    int stack[128],level=0,m=0,open=-1,input[2]={-1,-1};
    scanBits=5;
    /* Label resolution threads consecutive back edges together.
       The exit from each test must match the next enclosing header
       or the first instruction after the entire nest. */
    for(int i=first;i<n;){
        int dest;
        if(i+5<n&&src[i].op==MOV&&src[i+1].op==READ&&src[i+2].op==BEQ&&src[i+3].op==BEQ&&
           !target(src[i+4])&&src[i+5].op==JMP&&pc[src[i+5].a]==i+1){
            /* The first exit may run a final operation before joining
               the second, for instance to set an EOF value. */
            int extra=pc[src[i+2].c]!=pc[src[i+3].c];
            if(extra&&(i+6>=n||pc[src[i+2].c]!=i+6||target(src[i+6])||src[i+6].op==HALT))
                full("nonlocal input exit");
            /* A dead final operation may disappear at only some
               sites. Each form gets its own dictionary entry. */
            if(input[extra]<0)input[extra]=i;
            for(int j=0;j<6+extra;j++)if(!sameOp(input[extra]+j,i+j,0))full("different input actions");
            from[m]=-3-extra;end[m++]=0;
            dest=pc[src[i+3].c];i+=6+extra;
            if(extra&&i<n&&src[i].op==JMP&&pc[src[i].a]==dest)i++;
        }else if(src[i].op==JMP){
            dest=pc[src[i].a];i++;
        }else if(i+2<n&&!target(src[i])&&!target(src[i+1])&&src[i+2].op==BEQ){
            if(open<0)open=i;
            for(int j=0;j<3;j++)if(!sameOp(open+j,i+j,0))full("different loop tests");
            if(level==128)full("loop nesting too deep");
            if(level==(1<<scanBits))scanBits++;
            stack[level++]=i;from[m]=-1;end[m++]=0;i+=3;continue;
        }else{
            if(target(src[i]))full("nonlocal stream transfer");
            from[m]=i;end[m++]=i++;continue;
        }
        while(dest<i){
            if(!level||stack[--level]!=dest)full("unbalanced loop exit");
            from[m]=-2;end[m++]=0;dest=pc[src[dest+2].c];
        }
        if(dest!=i)full("nonlocal loop exit");
    }
    if(level||open<0)full("missing loop boundary");
    /* Replace frequent neighbors. Prefer joins which eliminate a
       dictionary entry and stop before the 16th leaf overflows. */
    streamSize=0;
    int defs[40],count=0;
    if(longRuns&&scanBits==5)count=walks(from,m,best,restore);
    if(restore&&!count)error("%s",failure);
    if(!count)cursor[0]=0;
    for(int pass=0;!cursor[0]&&pass<70;pass++){
        int pairs[40][40]={{0}},num=0,freq[40]={0};
        for(int i=0;i<m;i++){
            int k=0;
            for(;k<num;k++){
                int a=from[i],b=from[defs[k]];
                if(a<0||b<0){if(a==b)break;continue;}
                if(end[i]-a!=end[defs[k]]-b)continue;
                int j=0;while(j<=end[i]-a&&sameOp(a+j,b+j,0))j++;
                if(j>end[i]-a)break;
            }
            if(k==num){if(num==40)full("structured dictionary full");defs[num++]=i;}
            freq[symb[i]=k]++;
            if(i&&from[i-1]>=0&&from[i]>=0&&end[i]-from[i-1]<12)pairs[symb[i-1]][k]++;
        }
        if(num<=16){
            streamSize=m;count=num;
            for(int i=0;i<m;i++)sequence[i]=symb[i];
            for(int k=0;k<num;k++){best[2*k]=from[defs[k]];best[2*k+1]=end[defs[k]];}
        }
        int x=0,y=0,score=0;
        for(int a=0;a<num;a++)for(int b=0;b<num;b++)if(pairs[a][b]){
            int w=pairs[a][b];
            if(w==freq[a]||w==freq[b])w+=MEM;
            if(w>MEM+1&&freq[a]==freq[b])w+=MEM;
            if(w>score){x=a;y=b;score=w;}
        }
        if(score<2||num>25)break;
        int j=0;
        for(int i=0;i<m;i++){
            from[j]=from[i];
            if(i+1<m&&symb[i]==x&&symb[i+1]==y)i++;
            end[j++]=end[i];
        }
        m=j;
    }
    if(!streamSize)full("structured dictionary full");
    /* Keep one native copy of each action. Only the closed input
       action can branch internally. Its two exits share a return. */
    memset(region,0,sizeof region);
    Ins tmp[512];int order[16],next=1,k=0;
    if(n-first<512)full("short structured stream");
    pc=realloc(pc,(nsym+8)*sizeof *pc);if(!pc)error("no memory");
    for(int a=0;a<count;a++){
        int x=best[2*a],y=best[2*a+1];
        if(x==-2){order[a]=CLOSE;continue;}
        if(next==CLOSE)next++;
        order[a]=x==-1?OPEN:next++;
        region[first+k]=1+order[a];
        if(x==-1){x=open;y=x+2;testEnd=first+k+2;}
        else if(x<=-3){x=input[-3-x];y=x+5;}
        for(int j=x;j<=y;j++)tmp[k++]=src[j];
        if(x==input[0]||x==input[1]){
            int tail=x==input[1];
            pc[++nsym]=first+k-5;tmp[k-1].a=nsym;
            pc[++nsym]=first+k;tmp[k-4].c=nsym;
            if(tail){tmp[k++]=src[x+6];pc[++nsym]=first+k;}
            tmp[k-3-tail].c=nsym;
            tmp[k++]=(Ins){JMP,nsym,0,0,0};
        }
    }
    if(cursor[0]){
        int motion[16]={0};
        for(int a=0;a<count;a++)motion[order[a]]=walkOp[a];
        memcpy(walkOp,motion,sizeof motion);
    }
    loopOps=next;
    for(int i=0;i<streamSize;i++)sequence[i]=order[sequence[i]];
    pc[++nsym]=first;tmp[testEnd-first].c=nsym;
    if(!restore)memcpy(saved,src+first,k*sizeof *src);
    memcpy(src+first,tmp,k*sizeof *src);n=first+k;lead=first;
    classify();
    fprintf(stderr,"MB    %d loop words, %d actions, %d instructions\n",streamSize,count,n);
}
static void loopInit(void){
    /* Backwards scans see the reversed code, which need not be
       used in the forward direction. Decode both digits in full. */
    actions=16;depth=2;radix=4;shortCodes=0;
    beginOp=fresh();scan=fresh();reverse=fresh();skipOpen=fresh();
    for(int i=0;i<16;i++)opLabel[i]=fresh();
    if(cursor[0]){writeBack=fresh();refresh=fresh();}
    advancePC=fresh();init[PCREG]=HP;flag(COUNT+19);
    /* BASE-4 is encrypted on jumps and must stay outside the stream. */
    int ceiling=scatter>1?56923:scatter?56548:54957;
    recAt[0]=(ceiling-streamSize*2)/9*9;
    for(int i=0,q=HP;i<9;i++,q/=3)if(q%3)flag(COUNT+2*i+2-q%3);
    if(recAt[0]<TABLE_PAGE)full("loop stream full");
}
static void enterTape(void){
    /* All allocations precede the stream. Reuse the page gates. */
    clearreg(PCREG);literalA(op(recAt[0],H));crazy(PCREG);
    flag(COUNT+19);
    for(int i=2;i<19;i++){
        int skip=fresh();branch(COUNT+i,skip);mark(skip);
    }
    for(int i=0,q=recAt[0];i<9;i++,q/=3)if(q%3)flag(COUNT+2*i+2-q%3);
    jump(beginOp);
}
/* The first five bits precede the direction flags. */
static int scanBit(int i){return COUNTER+i+2*(i>=5);}
static void scanLoops(void){
    int finish=fresh(),up=fresh(),down=fresh(),back=fresh();
    /* The test branches to scan on equality. A closing marker
       backs up over itself before looking for the opening test. */
    if(cursor[0]){boundary(0);boundary(1);}
    mark(scan);flag(SEARCH);jump(beginOp);
    mark(beginOp);trie(0,0);
    if(loopOps<16){
        for(int i=loopOps;i<16;i++)if(i!=CLOSE)mark(opLabel[i]);
        branch(SEARCH,scan);w(STOP-1);
    }
    mark(opLabel[CLOSE]);branch(SEARCH,back);
    call(reverse);call(reverse);flag(BACKWARD);jump(scan);
    mark(skipOpen);branch(BACKWARD,finish);jump(up);
    mark(finish);flag(BACKWARD);jump(down);
    mark(back);int keep=fresh();branch(BACKWARD,keep);jump(down);mark(keep);flag(BACKWARD);
    mark(up);
    for(int i=0;i<scanBits;i++){
        int carry=fresh();branch(scanBit(i),carry);flag(scanBit(i));jump(scan);mark(carry);
    }
    w(STOP-1);
    mark(down);
    for(int i=0;i<scanBits;i++){
        branch(scanBit(i),scan);flag(scanBit(i));
    }
    for(int i=0;i<scanBits;i++)flag(scanBit(i));
    int done=fresh();branch(BACKWARD,done);mark(done);jump(beginOp);
    /* A decrement uses masks 22 above the borrow, 12 at the
       pivot and 02 below it. The second mask is all twos. */
    begin(reverse);
    int apply=fresh();
    for(int i=0,p=1;i<9;i++,p*=3){
        int two=fresh(),one=fresh(),cont=fresh();
        branch(COUNT+2*i,two);branch(COUNT+2*i+1,one);flag(COUNT+2*i);jump(cont);
        mark(two);flag(COUNT+2*i+1);mark(one);
        if(!i)literalA(F-1);
        else{fixedWord(p-1);fixedWord(F-2*p+1);}
        jump(apply);mark(cont);if(!i)power(H);
    }
    mark(apply);crazy(PCREG);power(F);crazy(PCREG);end();
}
