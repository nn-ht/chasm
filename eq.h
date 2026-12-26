/* Copyright (C) 2026 Nunziante Immediata. GNU GPL version 3 only. */
/* Each bit certifies equality to the byte read by this loop, for one
   parity of the iteration number. Unknown guards can only lose facts.
   A store through an alias can touch any of the fixed objects. */
static void equalFlow(void){
    if(!has[PAIR]||has[JMP]!=1||has[TEST]||has[IN]||has[PENDING])return;
    int j=0;while(src[j].op!=JMP)j++;
    int h=pc[src[j].a];
    if(h+2>=j||src[h].op!=READ||src[h+1].op!=BEQ||pc[src[h+1].c]!=j+1)return;
    int base[128]={0},objects=0,toggle[MAXFLAGS+1]={0},unsafe[MAXFLAGS+1]={0},guard=0;
    for(int i=0;i<j;i++){
        Ins u=src[i];int a=u.a;
        if(i<h&&target(u))return;
        int r[3]={a,u.b,u.c};
        for(int p=0;ops[u.op].pattern[p];p++)
            if(ops[u.op].pattern[p]=='r'&&r[p]<90&&r[p]!='N')return;
        if(ops[u.op].pattern[0]=='d')base[a]=u.op==PAIR?++objects:0;
        if(u.op==FLIP)unsafe[a]=1;
        if(i<=h+1)continue;
        if(u.op==PAIR||u.op==PUSH||u.op==POP||u.op==READ||u.op==LIT||u.op==HALT)return;
        if(target(u)){
            guard=pc[target(u)];
            if(guard==h)guard=j;
            if(guard<=i||guard>j||guard>i+3)return;
            for(int k=i+1;k<guard;k++)if(target(src[k]))return;
            if(u.op==BUMP)toggle[a]^=2;
        }
    }
    if(!objects||objects>10)return;
    int v[128]={0},f[2][11]={{0}},top=0,x=src[h].a,may=3,must=3;
    v[x]=3;
    for(int i=h+2;i<j;i++){
        Ins u=src[i];int a=u.a,b=u.b;
        if(i>=guard)may=must=3;
        if(target(u)){
            guard=pc[target(u)];
            if(guard==h)guard=j;
            if(u.op==BUMP&&!unsafe[a]){may=must=toggle[a];toggle[a]^=3;}
            else {may=3;must=0;}
            continue;
        }
        if(u.op==FLIP||u.op==WRITE||u.op==OUT)continue;
        int *field=f[u.op==CDR||u.op==SETRIGHT];
        int srcVal=v[b],old=v[a],omit=0;
        if(u.op==SETLEFT||u.op==SETRIGHT){
            omit=1;
            for(int k=1;k<=objects;k++)if(!base[a]||k==base[a]){
                if((srcVal&field[k]&may)!=may)omit=0;
                field[k]=(field[k]&(srcVal|~may))|(base[a]?srcVal&must:0);
            }
        }else{
            if(u.op==CAR||u.op==CDR){
                srcVal=3;
                for(int k=1;k<=objects;k++)if(!base[b]||base[b]==k)srcVal&=field[k];
            }else if(u.op==SWAP){
                srcVal=top;top=(top&(v[b]|~may))|(v[b]&must);
            }else if(u.op!=MOV)full("unsupported stream operation");
            omit=(srcVal&old&may)==may&&(u.op!=SWAP||(v[b]&may)==may);
            v[a]=(old&(srcVal|~may))|(srcVal&must);
        }
        if(omit)src[i].op=SKIP;
    }
    int k=n;
    for(int i=j-1;i>h+1;i--)if(target(src[i])){
        int q=pc[target(src[i])];if(q==h)q=j;
        while(q>i+1&&src[q-1].op==SKIP)q--;
        if(q==i+1){src[i].op=src[i].op==BUMP?FLIP:SKIP;src[i].b=0;}
    }
    int *map=allocate(n,sizeof *map);n=0;
    for(int i=0;i<k;i++){map[i]=n;if(src[i].op!=SKIP)src[n++]=src[i];}
    for(int i=1;i<=nsym;i++)pc[i]=pc[i]<k?map[pc[i]]:n;
    free(map);classify();
}
