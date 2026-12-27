/* Copyright (C) 2026 Nunziante Immediata. GNU GPL version 3 only. */
/* A block returns D via its final byte. Its address limits the legal
   return slots. Find an injective assignment using augmenting paths.
   Adjacent unused slots serve as shortcuts for dynamic pointer tests. */
enum {ANY=60003};
static int fixed[160],owner[100],passes[80],split,bridgeSlot,unitSlot;
static int enciphered(int a,int o){return Y[code(a,o)-33];}
static unsigned layoutState=1;
static int pick(int n){
    layoutState=layoutState*1664525u+1013904223u;
    return (layoutState>>8)%(unsigned)n;
}
static int tried[100],epoch;
static int match(int k){
    int start=pick(61);
    for(int t=0;t<61;t++){
        int i=36+(start+t)%61;
        if(owner[i]==-2 || tried[i]==epoch || !valid(blocks[k].end,i-1))continue;
        tried[i]=epoch;
        if(owner[i]<0||match(owner[i])){owner[i]=k;return 1;}
    }
    return 0;
}
/* For a split loader add the two bridge inequalities below.
   The bridge return cannot precede the unit return. */
static int fits(int end){
    int lo=needCmp?COMPARE:LOW_END-1,hi=(stage?outputAt:BASE)-4;
    return end+80<=hi&&(end+90<=lo||end+29466-unitStart+30054+102<=lo+hi);
}
static int assign(int sweeps){
    int first=99+131+2+(packedNumbers||phrasePlan?7+103*sweeps:111*sweeps);
    int total=0,best=MEM,choice[100],br=0,un=0,cut=0;
    for(int k=0;k<nb;k++)total+=passes[k]*(blocks[k].end-blocks[k].first+5);
    if(!fits(first+total))return 0;
    for(int attempt=0;attempt<3500;attempt++){
        for(int i=36;i<=96;i++)owner[i]=-1;
        if(stage)for(int j=0;j<2;j++)owner[ends[j]]=owner[ends[j]+1]=-2;
        int pairs=needPorts&&!stage?(60-nb)/2:0;
        if(pairs>12)pairs=12;
        if(pairs<0)return 0;
        for(int j=0;j<pairs;j++){
            int span=60/pairs;
            int x=36+j*60/pairs+pick(span-1);
            owner[x]=owner[x+1]=-2;
        }
        int bn=0;
        for(;bn<nb;bn++){epoch++;if(!match(bn))break;}
        if(bn<nb)continue;
        int bt=0,ut=0;
        for(int i=36;i<=96;i++){
            if(owner[i]<0){if(owner[i]==-1)bt=i;continue;}
            if(blocks[owner[i]].first==unitStart)ut=i;
        }
        int score=0,highest=0,run=0;
        for(int i=36;i<=96;i++){
            run=owner[i]==-2?0:run+1;score+=run;
            if(run>highest)highest=run;
        }
        score+=10*highest;
        int used=first,mid=0;
        for(int i=36;i<=96;i++)if(owner[i]>=0){
            int k=owner[i];
            used+=passes[k]*(blocks[k].end-blocks[k].first+5);
            if(i<=bt&&i>=ut&&used+bt+29466-unitStart<=(needCmp?COMPARE:LOW_END-1)&&
               30054+total+first-used+102-ut<=(stage?outputAt:BASE)-4)mid=i;
        }
        if(used+90>(needCmp?COMPARE:LOW_END-1)&&(!mid||!ut))continue;
        if(used+90<=(needCmp?COMPARE:LOW_END-1))mid=0;
        if(score<best){
            best=score;memcpy(choice,owner,sizeof choice);br=bt;un=ut;cut=mid;
        }
        if(best<MEM&&attempt>110)break;
    }
    if(best==MEM)return 0;
    memcpy(owner,choice,sizeof choice);
    bridgeSlot=br;unitSlot=un;split=cut;
    return 1;
}
/* Only indirect tests need the selector table. */
static int needsSelectors(void){return needPorts||(ptrTest&&(!testBase||twoMask));}
static void table(void){
    for(int i=34;i<=127;i++)mem[i]=needPorts||(ptrTest&&i>=105)?ANY:EMPTY;
    for(int i=36;i<=96;i++){
        if(owner[i]==-2){mem[i]=EXIT-1;mem[++i]=exitData-4;}
        else if(owner[i]>=0)mem[i]=blocks[owner[i]].first-4;
    }
    if(stage){
        for(int i=34;i<=130;i++)if(mem[i]==EMPTY)mem[i]=ANY;
        for(int i=0;i<3+fourWay;i++){
            int y=ends[i];mem[y]=EXIT-1;mem[y+1]=outlet[i]-4+(records==ROM?SHIFT:0);
        }
        mem[97]=BASE-4;
        fixed[35]=21;
        for(int i=98;i<=130;i++)fixed[i]=enciphered(i,i==97+probe||i==130?'*':i==98+probe?'p':'o');
        return;
    }
    if(lookup){
        for(int i=79;i<=101;i++)if(mem[i]==EMPTY)mem[i]=ANY;
        mem[102]=J;mem[103]=J-1;mem[104]=mem[COMPARE+probe];
    }else if(!needPorts&&needCmp&&needsSelectors()){
        /* The byte after the comparison word doubles as the return
           slot. Its successor path also needs a valid exit. */
        int i=36;
        while(i<=96&&(owner[i]<0||blocks[owner[i]].first!=COMPARE+probe))i++;
        i++;
        while(i<=96&&(i==96||owner[i]>=0||owner[i+1]>=0)){
            if(owner[i]<0)mem[i]=ANY;
            i++;
        }
        if(i<96){mem[i]=EXIT-1;mem[i+1]=exitData-4;}
        else for(int j=98;j<=104;j++)mem[j]=ANY;
    }
    mem[97]=BASE-4;
    if(split)mem[bridgeSlot]=unitStart-4;
    if(!needsSelectors())return;
    /* More direct exits shorten pointer walks. Their fixed operands
       make the table harder to synthesize, so try longer sweeps sooner. */
    if(extraSlots>=486){
        for(int i=98;i<=126;i+=5){mem[i]=EXIT-1;mem[i+1]=exitData-4;}
    }else{
        mem[106]=EXIT-1;mem[107]=exitData-4;
        mem[117]=EXIT-1;mem[118]=exitData-4;
    }
    if(!needPorts){
        mem[127]=EXIT-1;mem[128]=exitData-4;
        mem[129]=mem[130]=EMPTY;
    }
    fixed[35]=21;
    for(int i=98;i<=130;i++)fixed[i]=enciphered(i,i==97+probe||i==130?'*':i==98+probe?'p':'o');
}
typedef uint64_t Bits;
typedef struct {int z,o,t;} Trit;
static Trit tri[MEM];
static int legal[94][8];
static int pass[27],nr,limit,slot;
static Bits acts[MEM],solutions[256];
static uint32_t rng;
#ifdef _OPENMP
#pragma omp threadprivate(rng)
#endif
static unsigned toss(void){rng=rng*1664525u+1013904223u;return rng>>8;}
static int rl(int i){return (i*2%1024+i/512);}
static int work,rounds,farthest,preferCrazy,order;
static unsigned short rot[MEM],q[MEM+1];
static int stamp,lazy;
/* Keep paths in traversal order. The high half of each index tags
   the current set, the low half locates its first path. */
static uint32_t seen[MEM],tag;
static Bits seq[MEM+1];
typedef struct { uint64_t key; int stamp,cost; } Miss;
static Miss misses[4096];
#ifdef _OPENMP
#pragma omp threadprivate(order,pass,nr,limit,slot,solutions,work,rounds,farthest,q,seen,tag,stamp,lazy,seq,misses)
#endif
static int weight[1024];
static void setup(void){
    for(int i=1;i<1024;i++)weight[i]=3*weight[i/2]+i%2;
    for(int i=0;i<MEM;i++){
        rot[i]=ro(i);
        for(int p=1,t=1;p<MEM;p*=3,t*=2){
            if(i/p%3==0)tri[i].z|=t;
            if(i/p%3==1)tri[i].o|=t;
            if(i/p%3==2)tri[i].t|=t;
        }
    }
    for(int i=0;i<94;i++){
        int n=0;
        for(int q=33;q<=126;q++)if(valid(i,q))legal[i][n++]=q;
        assert(n==8);
    }
}
enum {HALF=7};
/* Start with the smallest allowed word. Vary only ambiguous
   trits, least significant first, in the same numeric order. */
static int reaches(Trit s,int mask,int v,Bits b){
    if(seen[v]>=tag){solutions[nr++]=b|seq[seen[v]&65535];return 1;}
    /* For a fixed goal, invert the last forward layer on demand.
       A rotation has one parent. For a mix, vary the trits that
       admit both zero and one. The earliest parent wins, with a
       mix preceding a rotation at the same index. */
    if(lazy){
        uint32_t pos=seen[(v%19683)*3+v/19683];
        if(pos<tag)pos=UINT32_MAX;
        int op=2;
        Trit a=tri[pass[HALF-1]],d=tri[v];
        if(!((a.z&d.z)|(a.o&d.o))){
            int either=1023^(a.t|d.t);
            int y=2*weight[(~a.t&d.t)|(a.t&d.o)]+weight[a.t&d.t];
            for(int sub=either;;sub=(sub-1)&either){
                uint32_t id=seen[y+weight[sub]];
                if(id>=tag&&id<=pos){pos=id;op=1;}
                if(!sub)break;
            }
        }
        if(pos!=UINT32_MAX){
            solutions[nr++]=b|seq[pos&65535]|((Bits)op<<(8+2*(HALF-1)));
            return 1;
        }
    }
    for(int m=mask;m;m&=m-1){
        int digit=m&-m,lo=mask&(digit-1),step=weight[digit];
        if((s.o&digit)&&reaches(s,lo,v+step,b))return 1;
        if((s.z&s.t&digit)&&reaches(s,lo,v+2*step,b))return 1;
    }
    return 0;
}
static void search(int,Trit,Bits);
static void descend(int k,Trit s,Bits b){
    if(nr>=16||--limit<0)return;
    if(k==HALF){
        int v=weight[1023^s.z]+weight[1023^(s.z|s.o)];
        reaches(s,(s.o&(s.z|s.t))|(s.z&s.t),v,b);return;
    }
    Trit a=tri[pass[k-1]];
    Trit u={(s.z&~a.z)|(s.o&a.z),(s.z&a.o)|(s.o&a.z)|(s.t&a.t),(s.o&a.t)|(s.t&~a.t)};
    Bits x=1ULL<<(6+2*k);
    /* Low gate addresses often need a late rotation. Vary the
       order per pass to avoid filling the beam with idle suffixes. */
    if(fitFlags||fastROM){
        int p=(order>>((k%15)*2))&3;
        if(!p||p==3)search(k-1,s,b);
        if(p==2)search(k-1,(Trit){rl(s.z),rl(s.o),rl(s.t)},b|2*x);
        if((u.z|u.o|u.t)==1023)search(k-1,u,b|x);
        if(p&&p!=3)search(k-1,s,b);
        if(p!=2)search(k-1,(Trit){rl(s.z),rl(s.o),rl(s.t)},b|2*x);
        return;
    }
    if(!preferCrazy)search(k-1,s,b);
    if((u.z|u.o|u.t)==1023)search(k-1,u,b|x);
    if(preferCrazy)search(k-1,s,b);
    /* Rotating a uniform target adds no new preimages. */
    if(fourWay&&(!s.z||s.z==1023)&&(!s.o||s.o==1023))return;
    search(k-1,(Trit){rl(s.z),rl(s.o),rl(s.t)},b|2*x);
}
/* Different suffixes can require exactly the same preimage. Skip
   only complete failures in this column, charging the same work so
   the finite search visits the same successful paths in order. */
static void search(int k,Trit s,Bits b){
    if(k<HALF+1){descend(k,s,b);return;}
    if(nr>=16||limit<=0)return;
    uint64_t key=(uint64_t)k<<30|(unsigned)s.t<<20|(unsigned)s.o<<10|s.z;
    Miss *m=&misses[(key*11400714819323198485ULL)>>52];
    if(m->stamp==stamp&&m->key==key){limit-=m->cost;return;}
    int start=limit,before=nr;
    descend(k,s,b);
    if(limit>0&&nr==before)*m=(Miss){key,stamp,start-limit};
}
/* A padding instruction must remain inert for its whole encryption cycle. */
static int quiet(int i,int p){
    static signed char cache[94][127];
    #ifdef _OPENMP
    #pragma omp threadprivate(cache)
    #endif
    i%=94;
    assert(33<=p&&p<=126);
    if(cache[i][p])return cache[i][p]>0;
    int v=p;
    do{
        int ins=X[(i+v)%94];
        if(ins&&ins!='o'){
            cache[i][p]=-1;return 0;
        }
        v=Y[v-33];
    }while(v!=p);
    cache[i][p]=1;return 1;
}
/* Free pairs between the fixed ports can host an inert i transfer.
   Most forward searches already reach one of these addresses. */
static int landing(int y){
    if(testBase&&twoMask)return !(y&1)&&y>=exitData+8&&y<COMPARE-4;
    if(sourceRow&&y>=avoidLow&&y<=avoidHigh)return 0;
    if(records==ROM)y-=SHIFT;
    if(stage&&y>=29306&&y<=(fourWay?29368:29354))return 0;
    /* In the split heap the jump at 29422 encrypts its predecessor. */
    return !(y&1)&&((y>=29302&&y<=29380)||(y>=29400&&y<=(hole?29418:needPorts?29426:29428))||
                   (y>=29462&&y<=29478)||(y>=29530&&y<=(needPorts?ALEFT-8:29570)));
}
static void find(int target,int seed){
    int n=0;stamp++;nr=0;
    if(fitFlags||fastROM)order=(int)(toss()^toss()<<7);
    /* Backtracking may change only the later columns. Keep the
       identical forward half, including its traversal order. */
    static int prev[HALF],base,nq;
#ifdef _OPENMP
#pragma omp threadprivate(prev,base,nq)
#endif
    int first=seed<0?-1-slot:seed;
    int fold=(unsigned)target<MEM;
    if(target!=PAD&&nq&&(!lazy||fold)&&first==base&&
       !memcmp(prev,pass,(HALF-lazy)*sizeof *prev))n=nq;
    else{
        tag+=65536;
        if(!tag){memset(seen,0,sizeof seen);tag=65536;}
        for(int i=0;i<(seed<0?8:1);i++){
            int x=seed<0?legal[slot][i]:seed;
            seen[x]=tag+n;q[n]=x;seq[n++]=x;
        }
        lazy=fold;
        int prior=0;
        for(int j=0;j<(target==PAD?rounds:HALF-lazy);j++){
            int a=pass[j];unsigned char *l=low[a%243],*h=low[a/243];
            int len=n;
            Bits bit=1ULL<<(8+2*j);
            for(int i=0;i<prior;i++){
                unsigned b=q[i];
                int x=h[b/243]*243+l[b%243];
                uint32_t id=seen[x];
                seq[n]=seq[i]|bit;q[n]=x;
                seen[x]=id<tag?tag+n:id;n+=id<tag;
            }
            for(int i=prior;i<len;i++){
                unsigned b=q[i];
                int x=h[b/243]*243+l[b%243];
                uint32_t id=seen[x];
                seq[n]=seq[i]|bit;q[n]=x;
                seen[x]=id<tag?tag+n:id;n+=id<tag;
                if(target==PAD && x>32 && x<127 && quiet(slot,x)&&nr<230)solutions[nr++]=seq[i]|bit;
                x=rot[b];id=seen[x];
                seq[n]=seq[i]|(2*bit);q[n]=x;
                seen[x]=id<tag?tag+n:id;n+=id<tag;
                if(target==PAD && x>32 && x<127 && quiet(slot,x)&&nr<230)solutions[nr++]=seq[i]|(2*bit);
            }
            /* Earlier words already contributed their rotation at
               the preceding depth. Padding also counts duplicates. */
            if(target!=PAD)prior=len;
        }
        nq=target==PAD?0:n;base=first;memcpy(prev,pass,sizeof prev);
    }
    limit=target==PAD||target==ANY?200000:tight==2?11000:tight?6500:hole?hole!=5?15000:5500:dense?16000:200000;
    if(target>=ROTBYTE){
        int off=toss()%n;
        for(int p=0;p<n&&nr<16;p++){
            int y=q[(p+off)%n];
            if(rot[y]%256==target-ROTBYTE)solutions[nr++]=seq[(p+off)%n];
        }
    }else if(target==ANY){
        int off=toss()%n;
        for(int p=0;p<n&&nr<16;p++){
            int y=q[(p+off)%n];
            if(landing(y))solutions[nr++]=seq[(p+off)%n];
        }
        int i=toss()%nb;
        for(int p=0;p<nb&&nr<4;p++){
            int y=blocks[(i+p)%nb].first-4;
            limit=25000;search(rounds,tri[y],0);
        }
    }else if(target==PAD){
        for(int p=33;p<=126&&nr<256;p++)if(quiet(slot,p)&&seen[p]>=tag)solutions[nr++]=seq[seen[p]&65535];
    }else search(rounds,tri[target],0);
}
static int row(int cur,int end){
    if(cur>farthest)farthest=cur;
    if(cur==end)return 1;
    int v=mem[cur];
    if(valid(cur,v)){acts[cur]=v;return row(cur+1,end);}
    if(--work<0||cur+(hole?5:10)<farthest)return 0;
    slot=cur%94;
    if(v==EMPTY){
        nr=10;
        for(int e=0;e<nr;e++){
            int a=toss()%8;
            int kind=1+toss()%2;
            int step=toss()%rounds;
            int initial=cur<131&&fixed[cur]?fixed[cur]:cur==35?21:legal[slot][a];
            solutions[e]=initial|((Bits)kind<<(8+2*step));
        }
    }else find(v,cur<131&&fixed[cur]?fixed[cur]:-1);
    int size=nr,save[27];
    Bits list[256];memcpy(list,solutions,size*sizeof *list);
    memcpy(save,pass,sizeof save);
    for(int j=0;j<size&&j<8&&work>=0;j++){
        int r=j+toss()%(size-j);
        Bits b=list[r];list[r]=list[j];acts[cur]=b;
        int x=b%256;
        for(int i=0;i<rounds;i++){
            int y=(b>>(8+2*i))&3;
            if(y)pass[i]=x=y==1?low[pass[i]%243][x%243]+243*low[pass[i]/243][x/243]:rot[x];
        }
        assert((v>=ROTBYTE&&ro(x)%256==v-ROTBYTE)||v==ANY||v==x||v==EMPTY||(v==PAD&&quiet(cur,x)));
        /* A jump to the left port's block encrypts ALEFT-7. It
           cannot also be a reusable i for a different table slot. */
        if(!(v==ANY&&needPorts&&x==ALEFT-8)&&row(cur+1,end))return 1;
        memcpy(pass,save,sizeof save);
    }
    return 0;
}
static int trial(int x,int y){
    int h=legal[(x-2)%94][toss()%8];
    int t=legal[(x-1)%94][toss()%8];
    acts[x-2]=h;acts[x-1]=t;
    for(int i=0;i<rounds;i++){
        h=ro(h);int e=toss()%2+1;
        acts[x-2]|=2ULL<<(8+2*i);acts[x-1]|=(Bits)e<<(8+2*i);
        pass[i]=t=e==1?op(h,t):ro(t);
    }
    /* Free columns before a difficult block decorrelate the
       accumulator values without introducing any runtime instructions. */
    while(x<y&&mem[x]==SCRATCH){
        int v=legal[x%94][toss()%8];
        acts[x]=v;
        for(int i=0;i<rounds;i++){
            int choice=toss()%3;
            acts[x]|=(Bits)choice<<(8+2*i);
            if(choice)pass[i]=v=choice==1?op(pass[i],v):ro(v);
        }
        x++;
    }
    work=(hole&&x>=BASE?180:280)+4*(y-x);farthest=x;
    return row(x,y);
}
static int tabtrial(void){
    int h=legal[32][toss()%8];
    int t=legal[33][toss()%8];
    acts[32]=h;acts[33]=t;
    h=ro(h);t=ro(t);
    for(int i=0;i<rounds;i++){
        h=ro(h);int e=i==0?2:toss()%2+1;
        acts[32]|=2ULL<<(8+2*i);acts[33]|=(Bits)e<<(8+2*i);
        pass[i]=t=e==1?op(h,t):ro(t);
    }
    work=1700;farthest=34;
    return row(34,needsSelectors()?131:98);
}
/* The two fixed machine ports have long, inert padding orbits. These
   starting states depend solely on their opcodes and address residues.
   All linked words, block boundaries and return slots are solved anew. */
static int synthesize(int k){
    int x=blocks[k].first,y=blocks[k].end;
    if(seven){
        /* The seven-symbol decoder is independent of the stream.
           Replay the successful search starts for its seven blocks. */
        static const int count[]={18,15,15,15,15,14,15};
        static const unsigned seed[]={2712,3757,5051,6266,7772,8819,10442};
        rounds=count[k];rng=seed[k];
        return trial(x,y)?rounds:0;
    }
    if(records!=ROM&&(x==ALEFT-3||x==ARIGHT-4)){
        rounds=x==ALEFT-3?16:9;
        rng=x==ALEFT-3?10:1;
        return trial(x,y)?rounds:0;
    }
    int reached=x;
    int hot=dense&&x>=BASE&&y-x>16;
    int bank=hole&&x>=BASE;
    int budget=compactGolf&&tight?11000:fourWay?7500:stage?2400:hot?850:!isHeap&&has[BEQ]&&x>=BASE?1800:28000;
    if(romMove)budget=packedNumbers?1350:phrasePlan?730:fastROM?950:850;
    if(fitFlags)budget=fitFlags==3?1750:3500;
    if(bank)budget=tight==2?12000:tight?5800:hole==5?1700:2960;
    int first=y-x<17?9:(stage||!isHeap)&&hot?14:hot&&folding?15:hot?18:isHeap?11:9;
    for(rounds=fitFlags?17-fitFlags:phrasePlan?12:fastROM?14:bank?(hole==5?16:13):first;rounds<=(fitFlags||fastROM?25:bank?27:22);rounds++){
        int cost=0,tries=y-x>=17&&rounds<14?8:rounds<15?110:rounds<18?1350:1800;
        for(int i=0;i<tries&&cost<budget;i++){
            rng=1337*k+i+150*rounds;
            int before=stamp;
            if(trial(x,y))return rounds;
            cost+=stamp-before;
            if(farthest>reached)reached=farthest;
            /* A hard first column often depends on the address
               residue. Prefer another layout to an unbounded search. */
            if(!hot&&rounds>=20&&reached<x+3&&i>=128)return 0;
        }
    }
    return 0;
}
static int layout(void){
    static int ready;
    if(!ready){setup();ready=1;}
    /* No amount of column synthesis can rescue a layout with
       no injective assignment of legal block returns. */
    if(!seven){
        for(int i=36;i<=96;i++)owner[i]=-1;
        for(int k=0;k<nb;k++){epoch++;if(!match(k))return 0;}
    }
    /* Deep compact sweeps need more than the first few no-op
       extensions of the same column. Try crazy first in the blocks. */
    preferCrazy=hole||(romMove&&romSearch);
    layoutState=1;
    memset(fixed,0,sizeof fixed);
    /* Even an unsolved block must execute its first sweep count.
       Reject impossible loader positions before building the columns. */
    int base=232+(packedNumbers||phrasePlan?7+103*12:111*(needsSelectors()?16:testBase?9:12));
    int minimum=records!=ROM||seven||fitFlags?0:phrasePlan?12:fastROM?14:9;
    int batch=1,cost=0,left=0;
    for(int k=0;k<nb;k++)left+=minimum*(blocks[k].end-blocks[k].first+5);
    if(!seven&&!fits(base+left))return 0;
    #ifdef _OPENMP
    batch=workers();
    #endif
    for(int k=0;k<nb;k++){
        if(batch==1)passes[k]=synthesize(k);
        #ifdef _OPENMP
        else if(k%batch==0){
            int end=k+batch<nb?k+batch:nb;
            #pragma omp parallel for schedule(dynamic) num_threads(batch)
            for(int i=k;i<end;i++)passes[i]=synthesize(i);
        }
        #endif
        if(!passes[k])return 0;
        cost+=passes[k]*(blocks[k].end-blocks[k].first+5);
        left-=minimum*(blocks[k].end-blocks[k].first+5);
        if(!seven&&!fits(base+cost+left))return 0;
    }
    preferCrazy=0;
    fprintf(stderr,"MB    %d blocks, %d block initialization instructions\n",nb,cost);
    if(seven){
        /* Return slots are also runtime dispatch entries. The first
           three cells of each block jump to the selected action. */
        memset(owner,-1,sizeof owner);
        for(int p=34;p<=130;p++)mem[p]=p<37?EMPTY:choiceAddr[alphabet[p-37]-'0']-4;
        for(int k=0;k<nb;k++){
            int i=returns7[k];
            if(!valid(blocks[k].end,i-1))return 0;
            owner[i]=k;mem[i]=blocks[k].first-4;
        }
        mem[97]=BASE-4;fixed[35]=21;
        for(int i=98;i<=130;i++)fixed[i]=enciphered(i,i==97+probe||i==130?'*':i==98+probe?'p':'o');
        rounds=19;rng=1;
        return cost+292+111*rounds<outputAt&&tabtrial();
    }
    for(rounds=packedNumbers||phrasePlan?12:needsSelectors()?16:testBase?9:12;rounds<=21;rounds++){
        for(int j=0;j<(extraSlots>=486||rounds<12?1:6);j++){
            if(!assign(rounds))return 0;
            table();
            for(int i=0;i<16;i++){
                rng=1+24*j+i;
                if(tabtrial())return 1;
            }
        }
    }
    return 0;
}
static int c,d;
static void instruction(int x){if(c>=MEM)full("Malbolge code exceeds memory");image[c]=code(c,x);c++;d++;}
static void idle(int n){assert(n>=0);while(n--)instruction('o');}
static void walk(int v){idle(v-d);}
static void at(int v){instruction('j');d=v;}
static void sweep(int x,int y,int k){
    assert(d==x);
    for(int q=x;q<y;q++)instruction("op*"[(acts[q]>>(8+2*k))&3]);
}
/* Verify every solved column before opening an output file. For two
   competing straight-line I/O layouts the execution count is independent
   of input. Continue with dummy reads to price both images exactly. */
static int linearCost;
static void verifyPath(int route){
    static int loaded[MEM];
    int a=0,ip=0,dp=0,steps=0;
    for(int i=0;i<MEM;i++)loaded[i]=image[i];
    if(hole)for(int i=seedAt+2;i<MEM;i++){
        loaded[i]=op(loaded[i-1],loaded[i-2]);
        if(i%3==0&&i>=resumeHeap&&loaded[i]!=127&&loaded[i]!=29424)
            full("invalid Malbolge tail selector");
    }
    int checking=0,produced=0,cycles=0,reads=0,stop=n-1;
    if(sourceRow){
        for(int i=0;i<route;i++){
            while(produced<n&&src[produced].a!=DONE)produced++;
            produced++;
        }
        stop=produced;
        while(stop<n&&src[stop].a!=DONE)stop++;
    }
again:
    while(checking==2||(checking?(ip!=J+1||dp!=outputAt+1):ip!=(nb?c-1:c))){
        if(++steps>(checking?30000000:MEM)||loaded[ip]<33||loaded[ip]>126)
            {if(romMove)full("invalid compact reader");
             error("invalid Malbolge bootstrap at %d",ip);}
        int opcode=(loaded[ip]+ip)%94;
        if(checking==2){
            if(printMode&&opcode==5){
                if(produced>=stop||src[produced++].a!=a%256)full("literal stream mismatch");
                if(!sourceRow&&has[JMP]&&produced==n-1){
                    if(++cycles==2)return;
                    produced=0;
                }
            }
            if(opcode==81){
                if(printMode&&((!sourceRow&&has[JMP])||produced!=stop))full("short literal stream");
                linearCost=steps;return;
            }
            if(opcode==23){int x=inputs&&printMode?inputAt(++reads,route):-1;a=x<0?0:x;}
            if(opcode==23||opcode==5)opcode=68;
        }
        switch(opcode){
        case 4:ip=loaded[dp];break;
        case 40:dp=loaded[dp];break;
        case 39:a=loaded[dp]=ro(loaded[dp]);break;
        case 62:a=loaded[dp]=op(a,loaded[dp]);break;
        case 68:break;
        default:if(!checking||X[(loaded[ip]+ip)%94])error("unexpected opcode in bootstrap at %d",ip);
        }
        if(loaded[ip]<33||loaded[ip]>126){
            if(romMove)full("invalid compact encryption");
            error("invalid encryption at %d",ip);
        }
        loaded[ip]=Y[loaded[ip]-33];
        ip=(ip+1)%MEM;dp=(dp+1)%MEM;
    }
    if(checking){
        for(int p=outputAt;p<outputEnd;p++)if(loaded[p]!=sym(result[p]))
            error("Malbolge decompression mismatch at cell %d",p);
        fprintf(stderr,"MB    %d startup instructions before native thread\n",steps);
        if(records!=2||!linear||nphys>5||earlyExit)return;
        checking=2;goto again;
    }
    if(nb?(dp!=BASE+3*seven||loaded[ip]!=code(ip,'i')||loaded[probe]!=29493):dp!=32)
        error("bootstrap did not reach the entry point");
    for(int k=-1;k<nb;k++){
        int first=k<0?34:blocks[k].first;
        int last=k<0?(needsSelectors()?131:98):blocks[k].end;
        for(int p=first;p<last;p++){
            int t=mem[p],x=loaded[p];
            if(t==EMPTY||t==SCRATCH)continue;
            if(t>=ROTBYTE){
                if(ro(x)%256==t-ROTBYTE)continue;
            }else if(t==ANY){
                if(x+1<MEM&&loaded[x+1]==code(x+1,'i'))continue;
            }else if(t==PAD){
                if(x>=33&&x<=126&&quiet(p,x))continue;
            }else if(t==x)continue;
            if(romMove)full("invalid compact initialization");
            error("Malbolge initializer mismatch at cell %d",p);
        }
    }
    if(stage&&records!=ROM){checking=1;goto again;}
    fprintf(stderr,"MB    %d startup instructions before %s\n",steps+(nb!=0),
            nb?"native thread":"direct I/O");
    if(records==ROM&&retry){checking=2;goto again;}
}
static void verifyBoot(void){
    for(int col=0;col<(sourceRow?columns:1);col++)verifyPath(col);
}
/* A selector g enters the table at g+1. Count i hops to an exit.
   The tail at 128 goes directly through J, skipping nine steps of
   exit-gate setup and restoration. Only compare equivalent routes. */
static int hops[128];
static int selector(int p,int min){
    int best=127;
    for(int k=0;k<8;k++){
        int g=legal[p%94][k];
        if(g>=min&&hops[g]<hops[best])best=g;
    }
    assert(best<=126);
    return best;
}
static void freeSelectors(int lo,int hi){
    for(int i=lo;i<hi;i++)if(i%3==0&&!mem[i])image[i]=selector(i,33);
}
static int start(void){
    if(!nb)probe=4;
    if(nb&&!layout())return 0;
    for(int i=0;i<MEM;i++)image[i]=valid(i,mem[i])?mem[i]:code(i,'o');
    int ports=needsSelectors();
    hops[127]=100;
    int delay=-9;
    for(int g=126;g>=33;g--)hops[g]=delay=mem[g+1]==EXIT-1?0:delay+1;
    for(int i=32;i<98;i++)if(i!=35)image[i]=acts[i]%256;
    /* The first jump lands at 99. The first operations derive 29493
       at the test offset and prepare the two scratch words at cells 32 and 33. */
    for(int i=testBase&&twoMask?exitData+8:29302;i<=29570;i+=2){
        int y=i+(records==ROM?SHIFT:0);
        if(!seven&&landing(y))image[y+1]=code(y+1,'i');
    }
    image[35]=63;image[98]=code(98,ports?'o':'*');
    image[0]=code(0,'i');image[probe-1]=96;image[probe]=36;
    c=99;d=1;walk(probe-1);instruction('*');instruction('p');
    walk(32);instruction('*');instruction('*');instruction('o');instruction('*');
    /* Without pointer tests cell 98 encrypts to 93. Rotate it to
       31 and jump straight back to column 32 after every sweep. */
    if(!ports){walk(98);instruction('*');}
    else if(!isHeap)image[24]=93;
    walk(131);instruction('*');at(35);at(22);
    for(int i=0;i<rounds;i++){
        if(isHeap){
            /* The scratch walk ends in a rotation, so both the data
               and A are dead. Choose cheaper encrypted heap selectors. */
            while(d<32){
                int best='o';
                if(c%3==0)for(int k=0;k<2;k++){
                    int t="*p"[k];
                    if(hops[enciphered(c,t)]<hops[enciphered(c,best)])best=t;
                }
                instruction(best);
            }
        }else if(ports){
            walk(24);if(i)at(32);else instruction('*');
        }
        walk(32);sweep(32,ports?131:98,i);at(ports?21:32);
    }
    if(!nb){verifyBoot();return 1;}
    /* Visit the blocks in address-table order. D walks to a slot,
       jumps to a pair of scratch words, sweeps the block and jumps
       back. C advances through the one-use instructions throughout. */
    for(int i=36;i<=96;i++)if(owner[i]>=0){
        int k=owner[i],x=blocks[k].first,y=blocks[k].end;
        rounds=passes[k];
        image[x-3]=code(x-3,'i');
        for(int p=x-2;p<y;p++)image[p]=acts[p]%256;
        image[y]=i-1;
        walk(i);
        for(int r=0;r<rounds;r++){
            at(x-3);idle(1);sweep(x-2,y,r);at(i);
        }
        if(i==split){
            /* Skip the gates and constant data around the midpoint. */
            walk(bridgeSlot);at(unitStart-3);walk(29457);
            instruction('i');assert(c<=(needCmp?COMPARE:LOW_END-1));
            if(!stage&&isHeap)freeSelectors(c,needCmp?COMPARE:LOW_END-1);
            c=30053;at(unitSlot);
        }
    }
    walk(97);at(BASE-3);walk(BASE+3*seven);instruction('i');
    if(isHeap&&!stage){
        if(!split)freeSelectors(c,needCmp?COMPARE:LOW_END-1);
        freeSelectors(split?c:SECOND+4,BASE-4);
    }
    if(sites)freeSelectors(FIXED+3,FIXED+3*sites+22);
    if(needPorts&&needCmp)for(int p=COMPARE+5;p<=COMPARE+731;p++)
        if(!mem[p])image[p]=selector(p,33);
    /* With no dynamic pointer accesses we control all false selectors.
       There is a legal source byte in [104,126] at every position. */
    if(ports&&!needPorts&&!stage){
        int from=lookup?COMPARE+probe:needCmp?COMPARE+6:UNIT+4;
        for(int p=from;p<=from+(lookup?728:needCmp?726:0);p++){
            assert(p>=c||split);
            if(lookup&&hits[p-from]){
                int x=101;while(!valid(p,x))x--;
                assert(x>=78);image[p]=x;continue;
            }
            image[p]=selector(p,lookup?105:104);
            assert(image[p]>=104);
        }
        if(!lookup)image[UNIT+4]=selector(UNIT+4,104);
    }
    assert(c<=BASE-4);
    if((records==LOOPS||lift)&&c>=(scatter>1?R:gates[54])-1)return 0;
    if(seven)memcpy(image+outputAt+4,tape,nTape);
    else if(records==ROM){if(c>outputAt+3)full("tape overlap");writeTrits(outputAt+3);}else if(stage)finishTape();
    if(hole){
        /* The same selector stream starts closer to the last gate.
           Columns 73 and 92 leave all multiples of three unchanged. */
        seedAt-=seedAt%94==15?36:16;
        image[seedAt]=seedAt%94==73?102:100;
        image[seedAt+1]=118;
    }
    for(int i=0;i<MEM;i++)assert(valid(i,image[i]));
    verifyBoot();
    /* Keep the last comparison block's return byte or the last gate. */
    mbSize=hole?seedAt+2:testBase&&!needCmp?gates[peak-1]+2:testBase?COMPARE+probe+(twoMask?729:488):gates[1]+2;
    if(pickSkip||transduce)mbSize=pickEnd;
    if(testBase&&needCmp&&mbSize<ASW+probe+3)mbSize=ASW+probe+3;
    fprintf(stderr,"MB    %d thread cells, %d return gates, ",
            stage&&records!=ROM?outputEnd-outputAt:pos-BASE,stage&&records!=ROM?stagePeak:peak-firstReturn);
    if(stage&&sites)fprintf(stderr,"%d static slots\n",sites);
    else{
        int slots=records?(27702-HP+tableFloor-upper)/3-1:CAPACITY-(upper-SECOND)/3;
        if(records==LOOPS)slots=(26244-HP)/3-1+2187*loopPages;
        if(isHeap&&slots+extraSlots<recordSlots)error("record needs %d slots, have %d",recordSlots,slots+extraSlots);
        fprintf(stderr,"%d available slots%s\n",isHeap?slots+extraSlots:0,isHeap?spinFull?" (pairs + peak stack, loops on exhaustion)":" (pairs + peak stack, exhaustion halts output)":"");
    }
    return 1;
}
