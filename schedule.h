/* Copyright (C) 2026 Nunziante Immediata. GNU GPL version 3 only. */
/* Malbolge instruction selection with a fixed I/O timetable.
   Source cells are shared across paths. Each path gets fresh versions
   of the accumulator and the cells it writes or translates. A table
   lists all locally possible transitions, never a preferred encoding. */
typedef struct Domain Domain;
typedef struct Constraint Constraint;
typedef struct Use {Constraint *table;struct Use *next;} Use;
typedef struct {unsigned value,mark;int live;} Option;
struct Domain {Domain *next;Use *uses;Option *v;int size,cap,left;unsigned activity;};
typedef struct {unsigned short ix[5];} Tuple;
struct Constraint {
    Domain *arg[5];Use link[5];Tuple *row;
    int count,capacity,queued;
    Constraint *next,*pending;
};
typedef struct {int *at,old;} Change;
typedef struct {
    Domain *vars;
    Constraint *tables,*queue;
    Change *log;
    int edits,space,record;
    unsigned stamp;
    size_t rows;
} Search;
static void *enlarge(void *a,int *cap,size_t size){
    *cap=*cap?2*(*cap):4;
    void *p=realloc(a,*cap*size);
    if(!p)error("out of memory");
    return p;
}
static Domain *variable(Search *s){
    Domain *v=allocate(1,sizeof *v);
    v->next=s->vars;s->vars=v;return v;
}
static int option(Domain *v,unsigned x){
    if(v->size>=65535)error("schedule domain too large");
    if(v->size==v->cap)v->v=enlarge(v->v,&v->cap,sizeof(Option));
    v->v[v->size]=(Option){x,0,1};v->left++;
    return v->size++;
}
static void enqueue(Search *s,Constraint *t){
    if(!t->queued){t->queued=1;t->pending=s->queue;s->queue=t;}
}
static Constraint *relation(Search *s,Domain *a,Domain *b,Domain *c,Domain *d,Domain *e){
    Constraint *t=allocate(1,sizeof *t);
    t->next=s->tables;s->tables=t;
    Domain *args[]={a,b,c,d,e};
    for(int i=0;i<5;i++)if(args[i]){
        Domain *v=t->arg[i]=args[i];
        t->link[i]=(Use){t,v->uses};v->uses=t->link+i;
    }
    enqueue(s,t);return t;
}
static void tuple(Search *s,Constraint *t,int a,int b,int c,int d,int e){
    if(++s->rows>10000000)error("schedule too broad");
    if(t->count==t->capacity)t->row=enlarge(t->row,&t->capacity,sizeof(Tuple));
    t->row[t->count++]=(Tuple){{a,b,c,d,e}};
}
static void updateValue(Search *s,int *p,int x){
    if(s->record){
        if(s->edits==s->space)s->log=enlarge(s->log,&s->space,sizeof(Change));
        s->log[s->edits++]=(Change){p,*p};
    }
    *p=x;
}
static void exclude(Search *s,Domain *v,int i,Constraint *skip){
    if(s->record)v->activity++;
    updateValue(s,&v->v[i].live,0);updateValue(s,&v->left,v->left-1);
    for(Use *u=v->uses;u;u=u->next)if(u->table!=skip)enqueue(s,u->table);
}
static Constraint *popTable(Search *s){
    Constraint *t=s->queue;s->queue=t->pending;t->queued=0;return t;
}
/* Only a row supported by every operand can support any one of them.
   Partition in place so undo only needs the original prefix length. */
static int propagate(Search *s){
    while(s->queue){
        Constraint *t=popTable(s);
        int n=t->count;unsigned stamp=++s->stamp;
        for(int i=0;i<n;){
            Tuple r=t->row[i];int j=0;
            while(j<5&&(!t->arg[j]||t->arg[j]->v[r.ix[j]].live))j++;
            if(j<5){t->row[i]=t->row[--n];t->row[n]=r;continue;}
            for(int k=0;k<5;k++)if(t->arg[k])t->arg[k]->v[r.ix[k]].mark=stamp;
            i++;
        }
        if(!n){
            for(int j=0;j<5;j++)if(t->arg[j])t->arg[j]->activity+=32;
            return 0;
        }
        if(n!=t->count)updateValue(s,&t->count,n);
        for(int j=0;j<5;j++)if(t->arg[j]){
            Domain *v=t->arg[j];
            for(int i=0;i<v->size;i++)if(v->v[i].live&&v->v[i].mark!=stamp)exclude(s,v,i,t);
        }
    }
    return 1;
}
static int numberAt(char **p){
    char *start=*p;unsigned x=0;
    while(**p>='0'&&**p<='9'){
        x=x*10+(*(*p)++-'0');
        if(x>MEM)error("schedule number too large");
    }
    if(*p==start)error("missing schedule number");
    return (int)x;
}
typedef struct {int c,d,event,goal,reads,base,remain,live;} Tick;
static int timetable(FILE *f,Tick *steps,int col){
    unsigned char reply[MEM];
    int nout=simulate(col,-1,reply,16000000),k=0,c=0,d=0,used=0,at=0;
    if(nout<0)error("cannot establish output for schedule path %d",col+1);
    for(;;){
        char b[40],*p=b;
        if(fscanf(f,"%39s",b)!=1)error("incomplete schedule");
        if(!strcmp(b,"loop")){
            if(mu||inputs||!emptyInput||k||at==MEM)error("loop requires empty Malbolge input and no earlier writes");
            steps[at]=(Tick){.c=c,.d=d,.event='l'};return at+1;
        }
        int span=numberAt(&p),reads=*p=='/'?(p++,numberAt(&p)):0;
        if(!span||at+span>MEM||reads>span)error("invalid schedule interval");
        int event,goal=0;
        int live=-1;
        if(*p=='-'){p++;live=-2;}
        else if(*p=='~'){
            p++;live=MEM+numberAt(&p);
            if(live>=MEM+81)error("invalid four-trit value");
        }else if(*p=='='){
            p++;live=numberAt(&p);
            if(live==MEM)error("invalid accumulator");
        }
        if(!*p){
            if(k>=nout)error("too many scheduled writes");
            event='<';goal=reply[k++];
        }else if(!strcmp(p,"read"))event='/';
        else if(!strcmp(p,"sync"))event='s';
        else if(!strcmp(p,"end")){
            if(k!=nout)error("missing scheduled writes");
            event='v';
        }else{
            if(*p!='c'&&*p!='d')error("invalid schedule event");
            event=*p++=='c'?'i':'j';goal=numberAt(&p);
            if(!goal||goal>=MEM||*p)error("invalid schedule destination");
        }
        if(event!='s'&&reads==span)error("no room for schedule event");
        for(int i=span-1;i>=0;i--){
            steps[at++]=(Tick){c,d,i?0:event,goal,reads,used,i,live};
            c=(c+1)%MEM;d=(d+1)%MEM;
        }
        if(event=='v')return at;
        if(event=='i')c=goal;
        if(event=='j')d=goal;
        used+=reads+(event=='/');
    }
}
static int accepts(int live,int x){
    if(live<0)return 1;
    return live>=MEM?x<MEM&&x%81==live-MEM:x==live;
}
static int permits(int x,int c,int event){
    if(x<33||x>126)return 0;
    int h=X[(x+c)%94];
    return event?h==event:h!='i'&&h!='j'&&h!='<'&&h!='v';
}
static void restrictCell(Search *s,Domain *v,Tick q){
    for(int i=0;i<v->size;i++)if(v->v[i].live&&!permits(v->v[i].value,q.c,q.event=='s'?0:q.event))
        exclude(s,v,i,NULL);
    if(!v->left)error("impossible fetch at %d",q.c);
}
/* Index states by both the word and the number of reads since the
   last milestone. Forget that cursor when the milestone is reached. */
typedef struct {Domain *owner[131072];int index[131072];} Interner;
static int stateIndex(Interner *h,Domain *v,unsigned value){
    unsigned i=(value*2654435761u)>>15;
    while(h->owner[i]==v){
        if(v->v[h->index[i]].value==value)return h->index[i];
        i=(i+1)&131071;
    }
    h->owner[i]=v;return h->index[i]=option(v,value);
}
static Domain *translateCell(Search *s,Domain *v){
    Domain *u=variable(s);Constraint *t=relation(s,v,u,NULL,NULL,NULL);
    for(int i=0;i<v->size;i++)if(v->v[i].live){
        unsigned x=v->v[i].value;
        if(x>=33&&x<=126)tuple(s,t,i,option(u,Y[x-33]),0,0,0);
    }
    return u;
}
/* Each trit pair enters a cycle of length dividing six. Tabulate
   the reachable words from the same two seeds, keeping correlations. */
static Domain *initialCell(Search *s,Domain *x,Domain *y,int delta,Interner *h){
    Domain *v=variable(s);Constraint *t=relation(s,x,y,v,NULL,NULL);
    for(int i=0;i<x->size;i++)if(x->v[i].live)
        for(int j=0;j<y->size;j++)if(y->v[j].live){
            int a=x->v[i].value,b=y->v[j].value;
            for(int k=0;k<=delta;k++){int z=mixByte(a,b);b=a;a=z;}
            tuple(s,t,i,j,stateIndex(h,v,a),0,0);
        }
    return v;
}
/* A repeated suffix can have millions of steps but touch only a few
   hundred unknown cells. Resolve those lazily on the first fetch or
   operand use. A failed sample or write rejects the entire branch. */
typedef struct {int step,reg,value;} Probe;
typedef struct {
    Search *s;
    Domain **ram;
    int len,nout,budget,choices;
    unsigned char reply[MEM];
    Probe *first;
} Replay;
typedef struct {int c,d,a,n,t; Probe *p;} State;
static void undoSearch(Search *s,int base){
    while(s->queue)popTable(s);
    while(s->edits>base){Change c=s->log[--s->edits];*c.at=c.old;}
}
/* Prefer transfers, cycling gates, inert landing pads and uniform words. */
static int rankCell(int addr,unsigned v,int fetch,int pad){
    if(fetch&&v>=33&&v<=126){
        int x=X[(addr+v)%94];
        if(x=='i')return 0;
        if(x=='j')return 1;
        if(x=='*')return 2;
        if(x=='p')return 3;
        if(!x){
            int y=v;
            for(int i=0;i<9;i++){
                y=Y[y-33];if(X[(addr+y)%94]=='j')return 3;
            }
        }
    }
    if(pad&&v==(unsigned)code(addr,'o'))return 0;
    if(v==H||!v||v==F)return 1;
    return 4;
}
static int replayStep(Replay *r,State m,unsigned short *mem,int level){
    Search *s=r->s;
    while(--r->budget>0){
        if(m.c>=r->len||m.d>=r->len)return 0;
        while(m.p->step==m.t&&m.p->reg!='e'){
            Probe p=*m.p++;
            if((p.reg=='c'?m.c:p.reg=='d'?m.d:m.a)!=p.value)return 0;
        }
        int g=mem[m.c];
        if(g!=MEM&&(g<33||g>126))return 0;
        int inst=g==MEM?0:X[(g+m.c)%94];
        int addr=g==MEM?m.c:inst&&strchr("ij*p",inst)?m.d:-1;
        if(inst=='i'&&mem[m.d]!=MEM){
            addr=mem[m.d];
            if(addr>=r->len)return 0;
        }
        if(addr>=0&&mem[addr]==MEM){
            Domain *v=r->ram[addr];
            int i=0;
            while(!v->v[i].live)i++;
            if(v->left==1){mem[addr]=v->v[i].value;continue;}
            if(level>=1024||++r->choices>50000)error("loop search exhausted");
            int base=s->edits;
            unsigned short *copy=allocate(r->len,sizeof *copy);
            int start=i,pad=inst=='i'&&addr!=m.d;
            for(int rank=0;rank<=4;rank++)for(i=start;i<v->size;i++){
                if(!v->v[i].live||rankCell(addr,v->v[i].value,addr==m.c,pad)!=rank)continue;
                for(int j=0;j<v->size;j++)if(j!=i&&v->v[j].live)exclude(s,v,j,NULL);
                if(propagate(s)){
                    memcpy(copy,mem,r->len*sizeof *copy);
                    copy[addr]=v->v[i].value;
                    if(replayStep(r,m,copy,level+1)){free(copy);return 1;}
                }
                undoSearch(s,base);
            }
            free(copy);return 0;
        }
        if(m.p->step==m.t)return inst=='v'&&m.n==r->nout;
        if(inst=='v')return 0;
        if(inst=='i')m.c=mem[m.d];
        if(inst=='j')m.d=mem[m.d];
        if(inst=='*')m.a=mem[m.d]=ro(mem[m.d]);
        if(inst=='p')m.a=mem[m.d]=mixByte(m.a,mem[m.d]);
        if(inst=='/')m.a=F;
        if(inst=='<'&&(m.n>=r->nout||r->reply[m.n++]!=(m.a&255)))return 0;
        if(m.c>=r->len)return 0;
        g=mem[m.c];
        if(g<33||g>126)return 0;
        mem[m.c]=Y[g-33];m.c=(m.c+1)%MEM;m.d=(m.d+1)%MEM;m.t++;
    }
    error("loop step limit exceeded");return 0;
}
static void loopSamples(FILE *f,Search *s,Domain **ram,Domain *acc,Tick q,int len){
    Replay r={.s=s,.ram=ram,.len=len,.budget=500000000};
    r.nout=simulate(-1,-1,r.reply,16000000);
    if(r.nout<0||acc->left!=1)error("unknown loop entry");
    int n=0,cap=0,t=0;
    for(;;){
        char b[40],*p=b;
        if(fscanf(f,"%39s",b)!=1||!isdigit((unsigned char)*p))error("missing loop checkpoint");
        long a=strtol(b,&p,10);
        if(a<t||a>200000000)error("invalid checkpoint step");
        if(n==MEM)error("too many loop samples");
        if(n==cap)r.first=enlarge(r.first,&cap,sizeof(Probe));
        t=a;
        if(!strcmp(p,"end")){r.first[n]=(Probe){t,'e',0};break;}
        if(!*p||!strchr("cda",*p))error("invalid checkpoint register");
        int reg=*p++;
        int v=numberAt(&p);
        if(*p||v>=MEM)error("invalid checkpoint");
        r.first[n++]=(Probe){t,reg,v};
    }
    int a=0;
    for(int j=0;j<acc->size;j++)if(acc->v[j].live)a=acc->v[j].value;
    unsigned short *mem=allocate(len,sizeof *mem);
    for(int i=0;i<len;i++)mem[i]=MEM;
    s->record=1;
    if(!replayStep(&r,(State){q.c,q.d,a,0,0,r.first},mem,0))error("loop has no solution");
    s->edits=0;free(mem);free(r.first);
}
static void constrainPath(FILE *f,Search *s,Domain **init,Tick *steps,int count,int col,int len,Interner *h){
    int *last=allocate(MEM,sizeof *last),top=0;
    Domain **ram=allocate(MEM,sizeof *ram);
    for(int i=0;i<count;i++){
        Tick q=steps[i];int e=q.event=='i'?q.goal-1:q.c;
        last[q.c]=last[q.d]=last[e]=i;
        if(q.event=='l'){
            for(int j=0;j<len;j++)last[j]=count;
            if(top<len-1)top=len-1;
        }
        if(mu&&(e>=len||q.c>=len||q.d>=len))error("Unshackled schedule outside source");
        if(e>top)top=e;
        if(q.c>top)top=q.c;
        if(q.d>top)top=q.d;
    }
    for(int i=len;i<=top;i++)if(!init[i])
        init[i]=i>=len+18?init[i-6]:initialCell(s,init[len-1],init[len-2],i-len,h);
    memcpy(ram,init,(top+1)*sizeof *ram);
    Domain *acc=variable(s);option(acc,0);
    for(int i=0;i<count;i++){
        Tick q=steps[i];
        Domain *g=ram[q.c],*b=ram[q.d];
        if(q.event=='l'){loopSamples(f,s,ram,acc,q,len);break;}
        restrictCell(s,g,q);
        if(q.event=='i'||q.event=='j'){
            for(int j=0;j<b->size;j++)if(b->v[j].live&&b->v[j].value!=(unsigned)q.goal-1)exclude(s,b,j,NULL);
            if(!b->left)error("unreachable transfer at %d",q.c);
        }
        if(q.event=='v'){
            for(int j=0;j<acc->size;j++)if(acc->v[j].live){
                unsigned x=acc->v[j].value;
                if((x>>16)!=(unsigned)q.reads||!accepts(q.live,x&65535))exclude(s,acc,j,NULL);
            }
            if(!acc->left)error("impossible halt");
            break;
        }
        int data=!q.event||q.event=='s';
        Domain *a=variable(s),*m=data&&(last[q.d]>i||q.c==q.d)?variable(s):NULL;
        Constraint *t=relation(s,g,acc,data?b:NULL,a,m);
        for(int j=0;j<g->size;j++)if(g->v[j].live){
            int inst=X[(g->v[j].value+q.c)%94];
            if(q.live==-2&&(inst=='*'||inst=='p'))continue;
            for(int k=0;k<acc->size;k++)if(acc->v[k].live){
                unsigned word=acc->v[k].value;
                int x=word&65535,cursor=(word>>16)+(inst=='/'&&data);
                if(cursor>q.reads||cursor+q.remain<q.reads)continue;
                if(q.event&&!data&&!accepts(q.live,x))continue;
                if(inst=='<'&&(x==MEM||(mu?x:x&255)!=q.goal))continue;
                if(inst=='/'){
                    x=inputs?inputAt(q.base+cursor+(q.event=='/'),col):emptyInput?F:-1;
                    if(x<0)x=MEM;
                    if(mu&&x==10)x=F-1;
                }
                for(int l=0;l<(data?b->size:1);l++){
                    if(data&&(!b->v[l].live||(b==g&&l!=j)))continue;
                    int z=data?(int)b->v[l].value:0,y=x;
                    /* Ten trits represent words with a uniform high tail.
                       Rotate only if the removed trit matches that tail.
                       Otherwise the value must die before observation. */
                    if(inst=='*')y=z=z<MEM&&(!mu||z%3==z/19683)?ro(z):MEM;
                    if(inst=='p')y=z=z<MEM&&x<MEM?mixByte(x,z):MEM;
                    if(q.event=='s'&&!accepts(q.live,y))continue;
                    int post=stateIndex(h,a,(unsigned)y+(!q.event?(unsigned)cursor<<16:0));
                    int next=m?stateIndex(h+1,m,z):0;
                    tuple(s,t,j,k,l,post,next);
                }
            }
        }
        if(m)ram[q.d]=m;
        int e=q.event=='i'?q.goal-1:q.c;
        if(last[e]>i||q.event=='i'||q.c==q.d)ram[e]=translateCell(s,ram[e]);
        acc=a;
        if(!propagate(s))error("schedule conflict near %d on path %d",q.c,col+1);
    }
    free(ram);free(last);
}
static int solveCells(Search *s,Domain **init,int len){
    typedef struct {int base,cell,next,start;} Frame;
    Frame *stack=allocate(len+1,sizeof *stack);
    int level=0,pos=0;
    s->record=1;
    for(int it=0;it<200000;it++){
        while(pos<len&&init[pos]->left==1)pos++;
        if(pos==len){free(stack);return 1;}
        Frame *f=stack+level;
        if(!f->next){
            f->base=s->edits;f->start=pos;
            int best=pos;
            for(int i=pos+1;i<len&&i<pos+200;i++)if(init[i]->left>1&&
                (init[i]->activity+1)*init[best]->left>(init[best]->activity+1)*init[i]->left)best=i;
            f->cell=best;
        }
        Domain *v=init[f->cell];
        while(f->next<v->size&&!v->v[f->next].live)f->next++;
        if(f->next==v->size){
            if(!level)break;
            f--;level--;
        }else{
            int pick=f->next++;
            for(int j=0;j<v->size;j++)if(j!=pick&&v->v[j].live)exclude(s,v,j,NULL);
            if(propagate(s)){stack[++level].next=0;continue;}
        }
        undoSearch(s,f->base);
        pos=f->start;
    }
    free(stack);return 0;
}
static void scheduled(void){
    Search s={0};initSpelling();
    FILE *f=fopen(priceFile,"r");char word[40],*p=word;
    if(!f||fscanf(f,"%39s",word)!=1||strcmp(word,"schedule")||fscanf(f,"%39s",word)!=1)
        error("missing schedule header");
    int len=numberAt(&p);
    if(*p||len<2)error("invalid schedule size");
    unsigned char avoid[127]={0};
    int skip;
    do skip=fgetc(f);while(skip!=EOF&&isspace(skip));
    if(skip=='!'){
        while((skip=fgetc(f))>=33&&skip<=126)avoid[skip]=1;
    }else if(skip!=EOF)ungetc(skip,f);
    int paths=inputs?columns:1;
    Tick **path=allocate(paths,sizeof *path);int *count=allocate(paths,sizeof *count);
    Domain **init=allocate(MEM,sizeof *init);
    for(int i=0;i<len;i++){
        init[i]=variable(&s);
        for(int j=0;j<8;j++){
            int b=code(i,"op*/i<jv"[j]);
            if(!avoid[b])option(init[i],b);
        }
        if(!init[i]->size)error("alphabet cannot cover cell %d",i);
    }
    for(int k=0;k<paths;k++){
        path[k]=allocate(MEM,sizeof(Tick));
        count[k]=timetable(f,path[k],inputs?k:-1);
        unsigned char changed[MEM]={0};
        for(int i=0;i<count[k];i++){
            Tick q=path[k][i];
            if(q.event=='l')break;
            if(q.c<len&&!changed[q.c])restrictCell(&s,init[q.c],q);
            if(!q.event||q.event=='s')changed[q.d]=1;
            changed[q.event=='i'?q.goal-1:q.c]=1;
        }
    }
    Interner *h=allocate(2,sizeof *h);
    for(int k=0;k<paths;k++){
        constrainPath(f,&s,init,path[k],count[k],k,len,h);
        free(path[k]);
    }
    if(fscanf(f,"%39s",word)==1||ferror(f)||fclose(f))error("invalid schedule trailer");
    free(h);free(path);free(count);
    if(!propagate(&s)||!solveCells(&s,init,len))error("schedule search exhausted");
    mbSize=len;
    for(int i=0;i<len;i++)for(int j=0;j<init[i]->size;j++)
        if(init[i]->v[j].live)image[i]=init[i]->v[j].value;
    free(s.log);free(init);
    while(s.vars){Domain *v=s.vars;s.vars=v->next;free(v->v);free(v);}
    while(s.tables){Constraint *t=s.tables;s.tables=t->next;free(t->row);free(t);}
}
