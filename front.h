/* Copyright (C) 2026 Nunziante Immediata. GNU GPL version 3 only. */
/* d = destination, r = source, l = label, b = byte, w = scalar literal, f = flag. */
enum {MOV,CAR,CDR,PAIR,TEST,IN,OUT,PUSH,POP,JMP,PENDING,SETLEFT,SETRIGHT,
      SWAP,HALT,READ,WRITE,LIT,BEQ,FLIP,JBIT,BUMP,NL,ADD,SUB,MUL,DIV,MOD,MIX,JEQ,BLT,TRIT,ADJ,SAME,SKIP};
static const struct {const char *name,*pattern;} ops[]={
    {"mov","dr"},{"car","dr"},{"cdr","dr"},{"pair","drr"},{"null","rl"},
    {"input","l"},{"out","b"},{"push","r"},{"pop","d"},{"jmp","l"},
    {"pending","rl"},{"setleft","rr"},{"setright","rr"},{"swap","dr"},
    {"halt",""},{"read","d"},{"write","r"},{"lit","dw"},{"beq","rwl"},
    {"flip","f"},{"jbit","fl"},{"bump","fl"},{"newline",""},
    {"add","dvv"},{"sub","dvv"},{"mul","dvv"},{"div","dvv"},{"mod","dvv"},
    {"mix","drt"},{"jeq","rvl"},{"blt","rvl"},{NULL,"rbl"},{NULL,"drb"},{NULL,"rrl"}
};
typedef struct {int op,a,b,c,line;} Ins;
static Ins *src;
static int n,nsym,*pc,*defined,nreg,nphys,firstOpen,linksStack;
#ifdef _OPENMP
#pragma omp threadprivate(src,n)
#endif
static int has[SKIP+1],*entry,isStack,isHeap,ptrTest;
static int ioStream(void){
    if(has[READ]+has[WRITE]+1!=n||!has[HALT]||!nphys)return 0;
    for(int i=0;i<n;i++)if(src[i].op==WRITE&&src[i].a<90)return 0;
    return 1;
}
static int identifier(const char *s);
enum {MAXFLAGS=48};
static int nflags;
static char flags[MAXFLAGS+1][64];
static int flagId(const char *s){
    if(!identifier(s))error("invalid flag '%s'",s);
    for(int i=1;i<=nflags;i++)if(!strcmp(flags[i],s))return i;
    if(nflags==MAXFLAGS)error("too many flags");
    strcpy(flags[++nflags],s);return nflags;
}
static char (*labels)[64],(*names)[64];
typedef struct {int capacity,*bucket,*chain;} Index;
static Index symtab,regtab;
static unsigned nameHash(const char *s,int size){
    unsigned h=0;
    while(*s)h=31*h+(unsigned char)*s++;
    return h%(unsigned)size;
}
static int identifier(const char *s){
    if(!isalpha((unsigned char)*s)&&*s!='_')return 0;
    for(;*s;s++)if(!isalnum((unsigned char)*s)&&*s!='_')return 0;
    return 1;
}
static int intern(Index *t,char (**list)[64],int *count,const char *s){
    int size=t->capacity;
    if(*count+1>=size){
        if(size>INT32_MAX/2)error("too many names");
        t->capacity=size=size?2*size:256;
        *list=realloc(*list,(size_t)size*sizeof **list);
        t->chain=realloc(t->chain,(size_t)size*sizeof *t->chain);
        if(!*list||!t->chain)error("out of memory");
        free(t->bucket);t->bucket=allocate(size,sizeof *t->bucket);
        for(int i=1;i<=*count;i++){
            int b=nameHash((*list)[i],size);t->chain[i]=t->bucket[b];t->bucket[b]=i;
        }
    }
    int b=nameHash(s,size);
    for(int i=t->bucket[b];i;i=t->chain[i])if(!strcmp((*list)[i],s))return i;
    int i=++*count;
    strcpy((*list)[i],s);
    t->chain[i]=t->bucket[b];return t->bucket[b]=i;
}
static int symbol(const char*s){
    if(!identifier(s))error("invalid label '%s'",s);
    int prev=nsym,size=symtab.capacity,i=intern(&symtab,&labels,&nsym,s);
    if(symtab.capacity!=size){
        pc=realloc(pc,(size_t)symtab.capacity*sizeof *pc);
        defined=realloc(defined,(size_t)symtab.capacity*sizeof *defined);
        if(!pc||!defined)error("out of memory");
    }
    if(i>prev)defined[i]=0;
    return i;
}
static int regno(const char*s,int write){
    if(!identifier(s))error("invalid register '%s'",s);
    if(!s[1]&&strchr("NYMK",*s)){
        if(write&&*s!='K')error("reserved register %s",s);
        return *s;
    }
    int i=intern(&regtab,&names,&nreg,s);
    /* Negative identifiers keep extra temporaries distinct from N, Y, M and K. */
    return i>MAXREG?-i:i;
}
static int number(const char*s,int allowEOF){
    if(!s[1]&&(*s=='('||*s==')'))return *s;
    if(allowEOF&&!strcmp(s,"eof"))return F;
    if(*s=='\''&&strlen(s)==3&&s[2]=='\'')return (unsigned char)s[1];
    char *end;long x=strtol(s,&end,10);
    if(*end||end==s||x<0||x>255)error("expected a byte, got '%s'",s);
    return (int)x;
}
static int target(Ins t){
    switch(t.op){
    case IN:case JMP:return t.a;
    case TEST:case PENDING:case BUMP:case JBIT:return t.b;
    case BEQ:case TRIT:case SAME:case BLT:case JEQ:return t.c;
    default:return 0;
    }
}
static int spinFull;
static int emptyInput,singleInput,readLo,readHi=-1;
/* Each column is one allowed set of byte positions. Unlisted bytes
   are unconstrained. Bounds are promises, never runtime checks. */
typedef struct InputRow {struct InputRow *prev,*next; int pos,val[];} InputRow;
static InputRow *inputs,*firstInput;
enum { MAX_INPUTS=512 };
static int columns;
static void inputRow(char token[][64],int count){
    char *end;
    long pos=strtol(token[1],&end,10);
    if(*end||pos<=0||pos>=INT32_MAX||count<3)error("expected .input position byte ...");
    if(columns&&columns!=count-2)error("input columns do not match");
    columns=count-2;
    InputRow *r=allocate(1,sizeof *r+columns*sizeof(int));
    if(!inputs)firstInput=r;
    r->pos=(int)pos;
    InputRow **at=&inputs,*next=NULL;
    while(*at&&(*at)->pos>pos){next=*at;at=&next->prev;}
    if(*at&&(*at)->pos==pos)error("duplicate input position");
    r->prev=*at;r->next=next;
    if(*at)(*at)->next=r;
    *at=r;
    for(int k=0;k<columns;k++){
        int x=r->val[k]=number(token[k+2],1);
        if(x==F?next&&next->val[k]!=F:r->prev&&r->prev->val[k]==F)
            error("byte after EOF in input column %d",k+1);
    }
}
static int capacity;
static void append(Ins u){
    if(n+2>capacity){
        if(capacity>INT32_MAX/2)error("program too long");
        capacity=capacity?2*capacity:1024;
        src=realloc(src,(size_t)capacity*sizeof *src);
        if(!src)error("out of memory");
    }
    src[n++]=u;
}
static int unquote(char **at){
    unsigned char *p=(unsigned char *)*at;
    int x=*p++;
    if(x=='\\'){
        x=*p++;
        if(x=='n')x=10;
        else if(x=='r')x=13;
        else if(x=='t')x=9;
        else if(x=='x'&&isxdigit(p[0])&&isxdigit(p[1])){
            char hex[]={(char)p[0],(char)p[1],0};x=(int)strtol(hex,NULL,16);p+=2;
        }else if(x!='\\'&&x!='"')error("invalid string escape");
    }else if(!x||x==10||x==13)error("unterminated string");
    *at=(char *)p;return x;
}
static int mathUsed;
#include "alu.h"
static void parse(FILE *f){
    char buf[4096];
    while(fgets(buf,sizeof buf,f)){
        line++;
        if(!strchr(buf,'\n')&&!feof(f))error("line too long");
        char token[MAX_INPUTS+2][64];int nt=0,strings=0;
        for(char *s=buf;*s;){
            while(isspace((unsigned char)*s)||*s==',')s++;
            if(!*s||*s==';')break;
            if(*s=='"'&&nt&&(!strcmp(token[nt-1],"out")||!strcmp(token[0],".input"))){
                if(!strcmp(token[0],".input")){
                    if(nt<2||nt>=MAX_INPUTS+2)error("invalid input column");
                    int len=0;s++;
                    while(*s!='"'){
                        if(len==62)error("input segment too long");
                        token[nt][++len]=(char)unquote(&s);
                    }
                    token[nt++][0]=len;strings++;s++;continue;
                }
                if(nt>2||(nt==2&&token[0][strlen(token[0])-1]!=':'))error("invalid out");
                if(nt==2){
                    token[0][strlen(token[0])-1]=0;
                    int k=symbol(token[0]);
                    if(defined[k])error("duplicate label '%s'",token[0]);
                    defined[k]=line;pc[k]=n;
                }
                s++;
                while(*s!='"')append((Ins){OUT,unquote(&s),0,0,line});
                s++;
                while(isspace((unsigned char)*s))s++;
                if(*s&&*s!=';')error("unexpected operand after string");
                nt=0;break;
            }
            if(nt==MAX_INPUTS+2||(nt>=6&&strcmp(token[0],".input")))error("too many fields");
            char *p=s;
            if(*s=='\''&&s[1]&&s[2]=='\'')s+=3;
            else while(*s&&!isspace((unsigned char)*s)&&*s!=','&&*s!=';')s++;
            if(s-p>=64)error("token too long");
            memcpy(token[nt],p,s-p);token[nt++][s-p]=0;
        }
        if(!nt)continue;
        if(!strcmp(token[0],".input")){
            if(n||firstOpen||spinFull||nsym||nt<3)error(".input requires a position and values before the code");
            if(!strings){inputRow(token,nt);continue;}
            if(strings!=nt-2)error("use a string for every column");
            char *end,fields[MAX_INPUTS+2][64];
            long pos=strtol(token[1],&end,10);
            if(*end||pos<=0||pos>INT32_MAX-64)error("invalid input position");
            int width=0;
            for(int k=2;k<nt;k++)if(width<token[k][0])width=token[k][0];
            if(!width)error("empty input segment");
            for(int j=1;j<=width;j++){
                snprintf(fields[1],64,"%ld",pos+j-1);
                for(int k=2;k<nt;k++){
                    if(j>token[k][0])strcpy(fields[k],"eof");
                    else snprintf(fields[k],64,"%u",(unsigned char)token[k][j]);
                }
                inputRow(fields,nt);
            }
            continue;
        }
        int offset=0;
        char *s=token[0];size_t len=strlen(s);
        if(s[len-1]==':'){
            s[len-1]=0;int k=symbol(s);
            if(defined[k])error("duplicate label '%s'",s);
            defined[k]=line;pc[k]=n;
            if(nt==1)continue;
            s=token[++offset];
        }
        if(!n&&nt==2&&!firstOpen&&!spinFull&&!strcmp(s,".onfull")&&!strcmp(token[1],"loop")){
            spinFull=1;continue;
        }
        int copy=!strcmp(s,"copy");
        if(copy&&nt-offset!=3)error("copy expects a register and a count");
        int o=copy?READ:0;
        if(!copy)while(o<=BLT&&strcmp(ops[o].name,s))o++;
        if(o>BLT)error("unknown operation '%s'",s);
        if(o==IN&&!n&&nt-offset==3&&number(token[nt-1],0)=='('){
            firstOpen=1;nt--;
        }
        if(o==BEQ&&nt-offset==4&&identifier(token[offset+2])&&strcmp(token[offset+2],"eof"))o=JEQ;
        if(o>=ADD)mathUsed=1;
        const char*p=ops[o].pattern;
        /* Optional inclusive byte range promised by the caller. */
        if(!n&&o==READ&&nt-offset==5&&!strcmp(token[nt-1],"eof")){
            singleInput=1;nt--;
        }
        if(!n&&o==READ&&nt-offset==4){
            readLo=number(token[offset+2],1);readHi=number(token[offset+3],1);
            if(readHi==F){
                if(singleInput||readLo!=F)error("EOF must be the only input value");
                emptyInput=1;readHi=readLo=-1;
            }
            if(readLo>readHi)error("empty input range");
            nt-=2;
        }
        if(o==READ&&nt-offset==3){
            char *end;
            long count=strtol(token[offset+2],&end,10);
            if(*end||count<1||count>65535)error("invalid read count");
            int d=regno(token[offset+1],1);
            if(d=='K')error("invalid stack access");
            if(copy&&emptyInput)error("cannot copy an empty stream");
            for(long i=0;i<count;i++){
                append(emptyInput?(Ins){LIT,d,F,0,line}:(Ins){READ,d,0,0,line});
                if(copy)append((Ins){WRITE,d,0,0,line});
            }
            continue;
        }
        if(nt-offset-1!=(int)strlen(p))error("%s expects %d operands",s,(int)strlen(p));
        int a[3]={0};
        for(int j=0;p[j];j++){
            char *v=token[offset+1+j];
            if(p[j]=='l')a[j]=symbol(v);
            else if(p[j]=='f')a[j]=flagId(v);
            else if(p[j]=='b'||p[j]=='w')a[j]=number(v,p[j]=='w');
            else if(p[j]=='t'){
                char *end;long x=strtol(v,&end,10);
                if(*end||v==end||x<0||x>=MEM)error("expected a ten-trit word");
                a[j]=(int)x;
            }
            else if(p[j]=='v'&&!identifier(v))a[j]=IMM+number(v,0);
            else {
                a[j]=regno(v,p[j]=='d');
                if(o>=ADD&&a[j]>MAXREG)error("arithmetic requires byte registers");
            }
        }
        if(emptyInput&&o==READ){o=LIT;a[1]=F;}
        if(o==PUSH&&a[0]=='K')error("K cannot be pushed");
        if(o==NL){o=OUT;a[0]=10;p=ops[OUT].pattern;}
        for(int j=0;p[j];j++)if(a[j]=='K'&&(p[j]=='r'||p[j]=='d')&&o!=TEST){
            if(o!=PAIR&&o!=MOV&&o!=CAR&&o!=CDR&&o!=SETLEFT&&o!=SETRIGHT)
                error("invalid stack access");
            if(o==PAIR&&a[0]=='K'&&a[1]!='N'&&a[1]!='M')error("invalid frame tag");
            if(p[j]=='d'&&o!=PAIR&&(o!=MOV||a[1]>MAXREG))error("invalid stack link");
            linksStack=1;
        }
        if(o==PAIR&&a[0]=='K'&&a[2]!='K')error("reader frames must link to K");
        if((o==SETLEFT||o==SETRIGHT)&&(a[0]=='Y'||a[0]=='M'||a[0]=='N'))
            error("a constant is not a writable pair");
        if(o==SWAP&&a[0]==a[1])error("swap operands must be distinct");
        append((Ins){o,a[0],a[1],a[2],line});
    }
    line=0;
    if(!n)error("empty program");
    if(inputs&&(emptyInput||readHi>=0))error("use .input or read bounds, not both");
    if(!firstOpen)for(int i=1;i<n;i++)if((i>1||readHi<0)&&src[i].op==WRITE&&src[i-1].op==READ&&src[i].line!=src[i-1].line&&src[i].a==src[i-1].a){
        fprintf(stderr,"%s:%d: note: read followed by write requires a byte. Guard with beq before writing if EOF is possible.\n",pathIn,src[i].line);
        break;
    }
    /* A trailing label names the implicit halt, even after a jump. */
    int stop=src[n-1].op!=HALT&&src[n-1].op!=JMP;
    for(int i=1;i<=nsym;i++){
        if(!defined[i])error("undefined label '%s'",labels[i]);
        if(pc[i]==n)stop=1;
    }
    free(labels);free(defined);free(symtab.bucket);free(symtab.chain);
    free(regtab.bucket);free(regtab.chain);
    if(stop)src[n++]=(Ins){HALT,0,0,0,0};
}
static int sameOp(int i,int j,int single);
/* After renaming long loops, consecutive iterations can become identical.
   Fold a cycle only if all its branch destinations agree modulo its period.
   Incoming edges can use the same mapping, including those from outside. */
static int wrap(int k,int a,int end,int period){
    return k<a||k>=end?k:a+(k-a)%period;
}
static void foldCycle(void){
    int end=n-1;
    if(src[end].op==HALT)end--;
    if(end<1||src[end].op!=JMP)return;
    int a=pc[src[end].a],len=end-a;
    for(int w=1;w<=len/2&&w<=256;w++)if(len%w==0){
        int i=a+w;
        for(;i<end;i++){
            int l=target(src[i]);
            if(!sameOp(i,i-w,0)||(l&&wrap(pc[l],a,end,w)!=wrap(pc[target(src[i-w])],a,end,w)))break;
        }
        if(i<end)continue;
        for(int j=1;j<=nsym;j++)
            pc[j]=pc[j]>=end?pc[j]-(len-w):wrap(pc[j],a,end,w);
        memmove(src+a+w,src+end,(n-end)*sizeof *src);
        n-=len-w;
        break;
    }
}
/* Recycle block-local names before coloring. If that runs out of
   names, allow labels inside a lifetime only when every incoming
   branch originates inside it. All paths must enter at a definition. */
static void recycleNames(void){
    if(nreg<=MAXREG)return;
    int *last=allocate(nreg+1,3*sizeof *last),*id=last+nreg+1,*first=id+nreg+1;
    int *lo=allocate(n,2*sizeof *lo),*hi=lo+n;
    for(int i=1;i<=nsym;i++)lo[pc[i]]=n+1;
    int used=0,block=0;
    for(int i=0;i<n;i++){
        Ins t=src[i];int v[]={t.a,t.b,t.c},l=target(t);
        if(l){
            int k=pc[l];if(lo[k]>i+1)lo[k]=i+1;hi[k]=i+1;
        }
        if(lo[i])block=i+1;
        const char *sig=ops[t.op].pattern;
        for(int j=(int)strlen(sig)-1;j>=0;j--){
            int r=abs(v[j]);
            if((sig[j]!='r'&&sig[j]!='d')||v[j]>MAXREG)continue;
            if(!last[r]&&sig[j]=='d')first[r]=i+1;
            if(!id[r]&&(!first[r]||(last[r]&&last[r]<block)))id[r]=++used;
            last[r]=i+1;
        }
    }
    int pass=0;
    for(;;pass++){
        int until[MAXREG+1]={0},i=1;
        if(pass){
            size_t span=0;
            used=0;
            for(int r=1;r<=nreg;r++){
                int k=first[r];
                while(k&&k<last[r]&&(!hi[k]||(lo[k]>=first[r]&&hi[k]<=last[r])))k++;
                id[r]=k<last[r]?++used:0;
                if(!id[r]&&(span+=last[r]-first[r]+1)>(size_t)n*MAXREG)
                    error("too many overlapping register names");
                if(used>MAXREG)error("too many registers crossing labels");
            }
        }
        if(used<=MAXREG){
            for(int k=1;k<=used;k++)until[k]=n;
            for(;i<=nreg;i++)if(!id[i]){
                int k=1;while(k<=used&&until[k]>=first[i])k++;
                if(k>MAXREG)break;
                id[i]=k;until[k]=last[i];if(k>used)used=k;
            }
        }
        if(i>nreg)break;
        if(pass)error("too many overlapping register names");
    }
    for(int i=0;i<n;i++){
        Ins *t=src+i;int *v[]={&t->a,&t->b,&t->c};
        const char *sig=ops[t->op].pattern;
        for(int j=0;sig[j];j++)if((sig[j]=='r'||sig[j]=='d')&&*v[j]<=MAXREG)
            *v[j]=id[abs(*v[j])];
    }
    char tmp[MAXREG+1][64]={{0}};
    for(int i=1;i<=nreg;i++)strcpy(tmp[id[i]],names[i]);
    memcpy(names,tmp,sizeof tmp);nreg=used;
    free(last);free(lo);
    if(pass)foldCycle();
}
typedef uint64_t Set;
static Set bit(int a){return a>0&&a<=MAXREG?UINT64_C(1)<<a:0;}
static void reach(int *visit,int *work){
    int top=0;
    work[top++]=0;
    while(top){
        int i=work[--top];
        while(i<n&&!visit[i]){
            visit[i]=1;Ins t=src[i];
            if(target(t))work[top++]=pc[target(t)];
            if(t.op==HALT||t.op==JMP)break;
            i++;
        }
    }
}
/* Memoize terminating jump chains. A cycle retains its old bounded
   walk so the choice of entry into a loop does not change. */
static void resolve(int *path,int *memo){
    memset(memo,0,n*sizeof *memo);
    for(int l=1;l<=nsym;l++){
        int i=pc[l],k=0;
        while(k<n&&!memo[i]&&(src[i].op==SKIP||src[i].op==JMP)){
            path[k++]=i;
            i=src[i].op==SKIP?i+1:pc[src[i].a];
        }
        pc[l]=memo[i]?memo[i]-1:i;
        if(k<n)while(k)memo[path[--k]]=pc[l]+1;
    }
}
static int countbits(Set a){int r=0;for(;a;a&=a-1)r++;return r;}
static int freshRead(int i){
    return i&&src[i-1].op==READ&&src[i-1].a==src[i].a;
}
/* A single run of comparisons to one destination can use the
   machine's existing comparison page as a byte membership table. */
static int lookup;
static unsigned char hits[729];
static void classify(void){
    memset(has,0,sizeof has);
    memset(entry,0,n*sizeof *entry);
    for(int i=0;i<n;i++){
        int o=src[i].op;
        has[o]++;
        if(target(src[i]))entry[pc[target(src[i])]]++;
    }
    has[BEQ]+=has[TRIT]+has[SAME];
    isStack=has[POP]||has[PUSH]||has[SWAP];
    isHeap=isStack||has[PAIR];
    ptrTest=has[TEST]||has[PENDING]||has[BEQ]||isStack;
}
/* A single mask can test an aligned power-of-three interval. */
static int byteSpan(int i){
    Ins x=src[i];
    int run=1,k=1;
    while(i+run<n&&!entry[i+run]&&src[i+run].op==BEQ&&
          src[i+run].a==x.a&&src[i+run].b==x.b+run&&pc[src[i+run].c]==pc[x.c])run++;
    while(k*3<=run&&x.b%(k*3)==0)k*=3;
    return k;
}
static void foldTests(void){
    if(inputs||has[SAME]||has[TRIT]||has[BEQ]<2||firstOpen||isHeap||has[PENDING]||has[TEST]||
       has[CAR]||has[CDR]||has[SETLEFT]||has[SETRIGHT])return;
    int j=0;
    while(src[j].op!=BEQ)j++;
    /* A leading EOF guard may have a separate destination. */
    int guarded=src[j].b==F&&has[BEQ]>=11&&src[j+1].op==BEQ&&
                pc[src[j].c]!=pc[src[j+1].c]&&!entry[j+1]&&src[j].a==src[j+1].a;
    if(guarded&&(has[IN]||n-has[BEQ]>32))return;
    j+=guarded;
    int drop=has[BEQ]-guarded-1;
    for(int k=0;k<=drop;k++){
        Ins u=src[j+k];
        if(u.op!=BEQ||u.a!=src[j].a||pc[u.c]!=pc[src[j].c]||(k&&entry[j+k]))return;
        if(guarded&&u.b==F)return;
        hits[op(F,u.b)%729]=1;
    }
    if(guarded){
        /* Keep short chains when interval folding already suffices. */
        int tests=0;
        for(int i=j;i<=j+drop&&tests<4;i+=byteSpan(i))tests++;
        if(tests<4)return;
        hits[728]=1;
    }
    /* Unshackled also represents a line ending by ...21. */
    hits[op(F,F-1)%729]=hits[op(F,10)%729];
    lookup=1+guarded;src[j].b=0;
    n-=drop;
    memmove(src+j+1,src+j+1+drop,(n-j-1)*sizeof *src);
    for(int i=1;i<=nsym;i++)if(pc[i]>j)pc[i]=pc[i]>j+drop?pc[i]-drop:j;
    classify();
}

/* Trace a bounded computation when its control flow is independent
   of input. Negative values name pair identities, positive ones
   through cap identify reads and larger values encode constants.
   Commit only after the entire trace reaches halt or repeats.
   For input loops, give each live input its own register. A repeated
   symbolic state at the same read closes a cycle valid for every
   possible byte stream. Stop tracing on any unknown branch except
   a direct exit on EOF. */
typedef struct {int ip,stack,last,v[128],bits[MAXFLAGS+1],heap[32][2];} Trace;
static void trace(Ins *output,int pair[][2],int cap,int cycle){
    Trace history[8]={0};
    int start[8],saved=0,regsUsed=0;
    int v[128]={['Y']=-1,['M']=-1},bits[MAXFLAGS+1]={0};
    pair[1][0]=pair[1][1]=0;
    int ip=0,k=0,last=1,stack=0,reads=0;
    for(int steps=0;steps<cap;steps++){
        if(cycle&&k+3>=cap)return;
        Ins u=src[ip++];int a=u.a,b=u.b;
        switch(u.op){
        case READ:
            if(!cycle){reads++;v[a]=k+1;output[k++]=u;break;}
            if(last>=32||ip>=n)return;
            if(src[ip].op==BEQ&&src[ip].a==a&&src[ip].b==F&&src[pc[src[ip].c]].op==HALT){
                Trace t={.ip=ip,.stack=stack,.last=last};
                memcpy(t.v,v,sizeof v);memcpy(t.bits,bits,sizeof bits);
                memcpy(t.heap,pair,(last+1)*sizeof *pair);
                for(int j=0;j<saved;j++)if(!memcmp(&history[j],&t,sizeof t)){
                    if(k+2>=n)return;
                    output[k++]=(Ins){JMP,1,0,0,0};
                    pc[1]=start[j];pc[2]=k;
                    output[k++]=(Ins){HALT,0,0,0,0};
                    memcpy(src,output,k*sizeof *src);
                    n=k;nphys=regsUsed;nsym=2;nflags=0;classify();return;
                }
                if(saved==8)return;
                start[saved]=k;history[saved++]=t;
            }
            Set live=0;
            for(int j=0;j<128;j++)if(j!=a)live|=bit(v[j]);
            for(int j=1;j<=last;j++)live|=bit(pair[j][0])|bit(pair[j][1]);
            int r=1;while(live&bit(r))r++;
            if(r>32)return;
            if(r>regsUsed)regsUsed=r;
            v[a]=r;u.a=89+r;output[k++]=u;
            if(saved&&start[saved-1]==k-1){
                output[k++]=(Ins){BEQ,u.a,F,2,0};ip++;
            }
            break;
        case LIT:v[a]=INT32_MAX-b;break;
        case BEQ:
            if(v[a]<=cap)return;
            if(v[a]==INT32_MAX-b)ip=pc[u.c];
            break;
        case WRITE:
            if(v[a]<=0)return;
            if(v[a]>cap){
                if(INT32_MAX-v[a]>255)return;
                u.op=OUT;u.a=INT32_MAX-v[a];output[k++]=u;break;
            }
            if(cycle)u.a=89+v[a];
            else {u.a=v[a]-1;output[u.a].b=k;}
            output[k++]=u;break;
        case OUT:output[k++]=u;break;
        case MOV:v[a]=v[b];break;
        case PAIR:pair[++last][0]=v[b];pair[last][1]=v[u.c];v[a]=-last;break;
        case CAR:case CDR:
            if(v[b]>=0)return;
            v[a]=pair[-v[b]][u.op==CDR];break;
        case SETLEFT:case SETRIGHT:
            if(v[a]>=-1)return;
            pair[-v[a]][u.op==SETRIGHT]=v[b];break;
        case PUSH:pair[++last][0]=v[a];pair[last][1]=stack;stack=last;break;
        case SWAP:case POP:
            if(!stack)return;
            v[a]=pair[stack][0];
            if(u.op==POP)stack=pair[stack][1];else pair[stack][0]=v[b];
            break;
        case TEST:
            if(v[a]>0)return;
            if(!(a=='K'?stack:v[a]))ip=pc[b];
            break;
        case FLIP:case BUMP:case JBIT:
            if(u.op!=JBIT)bits[a]^=1;
            if(u.op!=FLIP&&bits[a])ip=pc[b];
            break;
        case JMP:ip=pc[a];break;
        case HALT:{
            if(cycle||(k>=n&&(reads||k>32)))return;
            /* A write names its read. Reuse the lowest register
               whose last write has already passed. */
            int end[32],regs=0;
            for(int i=0;i<k;i++){
                Ins *t=output+i;
                if(t->op==WRITE)t->a=output[t->a].a;
                if(t->op!=READ)continue;
                int r=0;while(r<regs&&end[r]>i)r++;
                if(r==32)return;
                if(r==regs)regs++;
                end[r]=t->b;t->a=90+r;t->b=0;
            }
            if(k>=n){
                src=realloc(src,(k+1)*sizeof *src);entry=realloc(entry,(k+1)*sizeof *entry);
                if(!src||!entry)error("no memory");
            }
            output[k++]=u;
            memcpy(src,output,k*sizeof *src);n=k;nphys=regs;nflags=nsym=0;
            classify();return;
        }
        default:return;
        }
    }
}
static int traceIO(int cycle){
    if(linksStack||firstOpen||(!isHeap&&!nflags&&!has[MOV])||n>=INT32_MAX-F|| (cycle&&!has[BEQ]))return 0;
    int before=n,cap=cycle?8*n:n<MAX?MAX:n;
    Ins *output=allocate(cap+1,sizeof *output);
    int (*pair)[2]=allocate((size_t)cap+2,sizeof *pair);
    trace(output,pair,cap,cycle);
    free(pair);free(output);return n<before;
}
/* A complete fixed-size record read with a common short-read exit.
   Separate registers must be distinct and consumed in reverse order.
   The stack variant must own and drain the whole stack. */
static int recordWidth(void){
    if(firstOpen||nflags||n<49||src[n-1].op!=HALT)return 0;
    int stack=src[2].op==PUSH,k=(n-(stack?5:1))/3;
    if(k<16||k>16384||n!=3*k+(stack?5:1)||(!stack&&nreg!=k))return 0;
    for(int i=0;i<k;i++){
        Ins *r=src+(stack?3:2)*i;
        if(r->op!=READ||r[1].op!=BEQ||r[1].a!=r->a||r[1].b!=F||pc[r[1].c]!=n-1)return 0;
        Ins v=stack?r[2]:src[n-2-i];
        if(v.op!=(stack?PUSH:WRITE)||v.a!=r->a)return 0;
    }
    Ins *d=src+3*k;
    if(stack&&(d->op!=TEST||d->a!='K'||pc[d->b]!=n-1||d[1].op!=POP||
       d[2].op!=WRITE||d[2].a!=d[1].a||d[3].op!=JMP||pc[d[3].a]!=3*k))return 0;
    return k;
}
static void irOp(int op,int a,int b,int c){src[n++]=(Ins){op,a,b,c,0};}
static int recordSlots;
static void readFields(int list,int width,int mask){
    for(int j=0;j<width;j++){
        int r=list?3:1;
        irOp(READ,r,0,0);irOp(BEQ,r,F,3);
        if(!(mask&(1<<(list?j:width-1-j))))continue;
        if(list){irOp(SETLEFT,2,r,0);irOp(CDR,2,2,0);}
        else irOp(PUSH,r,0,0);
    }
}
/* Either push one whole record, or allocate a reusable forward list. */
static void fillRecord(int k,int list,int width,int mask){
    int bits=0;while((1<<bits)<k)bits++;
    nflags=bits;
    if(list)irOp(MOV,1,'N',0);
    for(int b=0;b<bits;b++)if((0u-k)&(1u<<b))irOp(FLIP,b+1,0,0);
    pc[1]=n;
    if(list)irOp(PAIR,1,'N',1);
    else readFields(0,width,mask);
    for(int b=0;b<bits;b++)irOp(BUMP,b+1,1,0);
}
static void countedRecord(int k){
    n=0;nsym=3;nreg=1;nphys=0;
    fillRecord(k,0,1,1);
    pc[2]=n;
    irOp(TEST,'K',3,0);irOp(POP,1,0,0);irOp(WRITE,1,0,0);irOp(JMP,2,0,0);
    pc[3]=n;irOp(HALT,0,0,0);
}
/* Large guarded records can emit a repeating pattern of byte fields
   and literals. Verify every group, in either direction, before
   replacing any reads. Only rescue listings beyond the color limit. */
static void streamRecord(void){
    int k=nreg;
    if(firstOpen||nflags||k<=32||k>(n-2)/2||src[n-1].op!=HALT)return;
    for(int i=0;i<k;i++){
        Ins a=src[2*i],b=src[2*i+1];
        if(a.op!=READ||abs(a.a)!=i+1||b.op!=BEQ||b.a!=a.a||b.b!=F||pc[b.c]!=n-1)return;
    }
    int loop=src[n-2].op==JMP,limit=n-1-loop,first=2*k,writes=0;
    if(loop&&pc[src[n-2].a])return;
    while(first<limit&&src[first].op==OUT)first++;
    for(int i=first;i<limit;i++){
        if(src[i].op==OUT)continue;
        if(src[i].op!=WRITE||src[i].a>MAXREG)return;
        writes++;
    }
    if(!writes)return;
    for(int d=1;d<=8;d++)if(k%d==0&&writes%(k/d)==0){
        int groups=k/d,period=0,left=writes/groups;
        while(left||src[first+period].op==OUT)left-=src[first+period++].op==WRITE;
        if(period>(limit-first)/groups)continue;
        int forward=abs(src[first].a)<=d,used=0,i=0;
        for(;i<period*groups;i++){
            Ins a=src[first+i%period],b=src[first+i];
            if(a.op!=b.op)break;
            if(a.op==OUT){if(a.a!=b.a)break;continue;}
            int off=forward?abs(b.a)-1:k-abs(b.a);
            if(off/d!=i/period||(abs(b.a)-abs(a.a))%d)break;
            used|=1<<(off%d);
        }
        int slots=groups*countbits(used);
        if(i<period*groups||slots<=32)continue;
        /* Read full groups only when some fields can be discarded. */
        recordSlots=slots;
        int span=slots==k?1:d;
        /* The discarded read prefix alone covers the generated loops. */
        n=0;nreg=d+2;nsym=7;pc[4]=pc[5]=0;
        fillRecord(forward?slots:k/span,forward,span,used);
        if(forward){
            pc[4]=n;irOp(MOV,2,1,0);
            pc[5]=n;readFields(1,span,used);
            irOp(TEST,2,2,0);irOp(JMP,5,0,0);
        }
        pc[2]=n;
        for(int j=2*k;j<first;j++)src[n++]=src[j];
        if(forward)irOp(MOV,2,1,0);
        pc[6]=n;
        for(int j=0;j<d;j++)if(used&(1<<j)){
            if(forward){irOp(CAR,3+j,2,0);irOp(CDR,2,2,0);}
            else irOp(POP,3+j,0,0);
        }
        for(int j=0;j<period;j++){
            Ins a=src[first+j];
            if(a.op==WRITE)a.a=3+(forward?abs(a.a)-1:k-abs(a.a));
            src[n++]=a;
        }
        irOp(TEST,forward?2:'K',7,0);irOp(JMP,6,0,0);
        pc[7]=n;
        for(int j=first+i;j<limit;j++)src[n++]=src[j];
        if(loop)irOp(JMP,4,0,0);
        pc[3]=n;irOp(HALT,0,0,0);return;
    }
}
/* Split private pairs created on the entry path into registers.
   A handle must never escape, be redefined or be tested for identity. */
static int scalarize(void){
    if(linksStack||nreg>=32)return 0;
    int field[128]={0},old=nreg,straight=1;
    for(int i=0;i<n;i++){
        Ins u=src[i];int v[]={u.a,u.b,u.c};
        if(target(u))straight=0;
        const char*p=ops[u.op].pattern;
        for(int j=0;p[j];j++)if(p[j]=='r'||p[j]=='d'){
            int r=v[j];
            if(r>old)continue;
            if(!j&&u.op==PAIR&&straight&&!field[r])field[r]=1;
            else if(!(field[r]==1&&((!j&&(u.op==SETLEFT||u.op==SETRIGHT))||
                            (j==1&&(u.op==CAR||u.op==CDR)))))field[r]=-1;
        }
    }
    for(int i=1;i<=old;i++)if(field[i]==1)field[i]=nreg<32?++nreg:0;
    if(nreg==old)return 0;
    int *map=allocate(n,sizeof *map),k=0;
    Ins *out=allocate(n+nreg-old,sizeof *out);
    for(int i=0;i<n;i++){
        Ins u=src[i];map[i]=k;
        if(u.op==PAIR&&field[u.a]>0){
            out[k++]=(Ins){MOV,u.a,u.b,0,u.line};
            u=(Ins){MOV,field[u.a],u.c,0,u.line};
        }else if((u.op==SETLEFT||u.op==SETRIGHT)&&field[u.a]>0){
            if(u.op==SETRIGHT)u.a=field[u.a];
            u.op=MOV;
        }else if((u.op==CAR||u.op==CDR)&&field[u.b]>0){
            if(u.op==CDR)u.b=field[u.b];
            u.op=MOV;
        }
        out[k++]=u;
    }
    for(int i=1;i<=nsym;i++)pc[i]=map[pc[i]];
    free(map);free(src);src=out;n=k;return 1;
}
/* A merged state may forget correlations between decisions. On a
   diagnostic only, follow distinct flag and comparison histories.
   Unknown tests take both edges. A full worklist proves nothing. */
static int proved(Set r,Set *use,Set *def,Set *live){
    typedef struct {int ip,prev,stack;uint64_t flags;Set yes,no;} Path;
    if(n>MAX)return 0;
    int keys[64],count=0,cap=16*n;
    Set mask[128]={0},*test=allocate(n,sizeof *test);
    for(int i=0;i<n;i++)if(src[i].op==BEQ){
        int j=0,a=src[i].a;
        while(j<count&&(src[keys[j]].a!=a||src[keys[j]].b!=src[i].b))j++;
        if(j==64)continue;
        if(j==count)keys[count++]=i;
        mask[a]|=test[i]=UINT64_C(1)<<j;
    }
    Path *q=allocate(cap+1,sizeof *q);
    int *head=allocate(n,sizeof *head),end=1,ok=0;
    head[0]=1;
    for(int h=1;h<=end;h++){
        Path p=q[h];int i=p.ip;
        if(!(r&live[i]))continue;
        Ins t=src[i];
        if(t.op!=SKIP){
            if(use[i]&r)goto done;
            if(def[i]&r)continue;
            if(def[i]){p.yes&=~mask[t.a];p.no&=~mask[t.a];}
        }
        int lab=target(t),jump=lab!=0,next=t.op!=HALT&&t.op!=JMP;
        /* Explicit stack links invalidate the depth model. */
        if(!linksStack){
            if(t.op==PUSH)p.stack++;
            if(t.op==POP&&--p.stack<0)goto done;
            if(t.op==TEST&&t.a=='K'){jump=!p.stack;next=!jump;}
        }
        if(t.op==BEQ){jump=!(p.no&test[i]);next=!(p.yes&test[i]);}
        if(t.op==FLIP||t.op==BUMP||t.op==JBIT){
            uint64_t m=1ULL<<(t.a-1);
            if(t.op!=JBIT)p.flags^=m;
            if(lab){jump=(p.flags&m)!=0;next=!jump;}
        }
        for(int j=0;j<=1;j++)if(j?jump:next){
            Path b=p;
            int k=j?pc[lab]:i+1;
            if(k>=n||!(live[k]&r))continue;
            if(t.op==BEQ){
                if(j){b.yes|=test[i];b.no|=mask[t.a]&~test[i];}
                else b.no|=test[i];
            }
            int u=head[k],depth=0;
            while(u&&(b.stack!=q[u].stack||b.flags!=q[u].flags||b.yes!=q[u].yes||b.no!=q[u].no)){
                if(++depth==64)goto done;
                u=q[u].prev;
            }
            if(u)continue;
            if(end==cap)goto done;
            b.ip=k;b.prev=head[k];head[k]=++end;q[end]=b;
        }
    }
    ok=1;
done:
    free(head);free(q);free(test);return ok;
}
/* Follow only paths still lacking an assignment. A join keeps
   facts common to all such paths. Back edges can only remove facts
   at an already visited instruction, so iteration terminates. */
typedef struct {uint64_t zero,one;int eq,ne,seen;} Facts;
static int unassigned(Set r,Set *use,Set *def,Set *live){
    Facts *at=allocate(n,sizeof *at);
    at[0]=(Facts){.zero=UINT64_MAX,.seen=1};
    int bad=0,again=1;
    while(again&&!bad){
        again=0;
        for(int i=0;i<n&&!bad;i++)if(at[i].seen&&(live[i]&r)){
            Facts a=at[i];Ins t=src[i];
            if(t.op!=SKIP){
                if(use[i]&r){bad=t.line?t.line:1;break;}
                if(def[i]&r)continue;
                if(a.eq&&(def[i]&bit(src[a.eq-1].a)))a.eq=0;
                if(a.ne&&(def[i]&bit(src[a.ne-1].a)))a.ne=0;
            }
            int lab=target(t),jump=lab!=0,next=t.op!=JMP&&t.op!=HALT;
            if(t.op==BEQ){
                if(a.eq&&src[a.eq-1].a==t.a){jump=src[a.eq-1].b==t.b;next=!jump;}
                if(a.ne&&src[a.ne-1].a==t.a&&src[a.ne-1].b==t.b)jump=0;
            }
            if(t.op==FLIP||t.op==BUMP||t.op==JBIT){
                uint64_t mask=1ULL<<(t.a-1);
                if(t.op!=JBIT){
                    uint64_t change=(a.zero^a.one)&mask;
                    a.zero^=change;a.one^=change;
                }
                if(a.zero&mask)jump=0;
                if(lab&&(a.one&mask))next=0;
            }
            for(int j=0;j<=1;j++)if(j?jump:next){
                int k=j?pc[lab]:i+1;
                if(k>=n||!(live[k]&r))continue;
                Facts b=a,*p=at+k;
                if(t.op==BEQ){
                    if(j)b.eq=i+1;
                    else if(!b.ne||t.b!=F)b.ne=i+1;
                }
                if(p->seen){
                    b.zero&=p->zero;b.one&=p->one;
                    if(p->eq!=b.eq)b.eq=0;
                    if(p->ne!=b.ne)b.ne=0;
                    if(b.zero==p->zero&&b.one==p->one&&b.eq==p->eq&&b.ne==p->ne)continue;
                }
                *p=b;if(k<=i)again=1;
            }
        }
    }
    free(at);return bad&&!proved(r,use,def,live)?bad:0;
}
/* Backward liveness, dead pure definitions, then color the interference
   graph. The three persistent constants and K never enter this graph. */
static void optimize(int original){
    int *visit=allocate(n,sizeof *visit),*next=allocate(n,sizeof *next);
    int *incoming=allocate(n,sizeof *incoming);
    for(int i=1;i<=nsym;i++)incoming[pc[i]]=1;
    /* Collapse adjacent stack transfers only when no branch can
       enter at the pop. Reads and writes of K itself stay explicit. */
    for(int i=1;i<n;i++)if(!incoming[i]&&src[i-1].op==PUSH&&src[i].op==POP&&
                           src[i-1].a!='K'&&src[i].a!='K'){
        src[i-1].op=SKIP;src[i].op=MOV;src[i].b=src[i-1].a;
    }
    for(int i=1;i<n;i++)if(!incoming[i]){
        Ins *p=src+i-1,*q=src+i;
        if(p->op==FLIP&&p->a==q->a&&(q->op==FLIP||q->op==JBIT)){
            p->op=SKIP;q->op=q->op==FLIP?SKIP:BUMP;
        }
        if(p->op==POP&&q->op==PUSH&&p->a!=q->a&&p->a!='K'&&q->a!='K'){
            p->op=SWAP;p->b=q->a;q->op=SKIP;
        }
        if(p->op==BEQ&&q->op==BEQ&&p->a==q->a&&p->b==q->b)q->op=SKIP;
    }
    /* Straight-line code cannot observe a flag. Keep the established
       gate assignment for programs with branches. */
    int straight=1;
    for(int i=0;i<n;i++)if(target(src[i]))straight=0;
    if(straight)for(int i=0;i<n;i++)if(src[i].op==FLIP)src[i].op=SKIP;
    /* Propagate scalar literals along straight-line paths. Flush at
       every possible join, even if a predecessor was just folded. */
    int val[128];
    for(int i=0;i<n;i++){
        if(i==0||incoming[i]){
            for(int j=0;j<128;j++)val[j]=-1;
            val['N']=0;
        }
        Ins *t=src+i;
        if(t->op==SKIP)continue;
        if(t->op==WRITE&&val[t->a]>=0&&val[t->a]<=255){
            t->op=OUT;t->a=val[t->a];
        }
        if(t->op==BEQ&&val[t->a]>=0){
            t->op=val[t->a]==t->b?JMP:SKIP;t->a=t->c;
        }
        if(t->op==MOV&&val[t->b]>0){t->op=LIT;t->b=val[t->b];}
        if(t->op!=SKIP&&ops[t->op].pattern[0]=='d')
            val[t->a]=t->op==LIT?t->b:t->op==MOV?val[t->b]:-1;
    }
    for(int i=0;i<n;i++){
        Ins*t=&src[i];
        if(t->op==MOV&&t->a==t->b)t->op=SKIP;
        if((t->op==CAR||t->op==CDR)&&(t->b=='Y'||t->b=='N')){
            t->op=MOV;t->b='N';
        }
        if((t->op==TEST||t->op==PENDING)&&(t->a=='N'||t->a=='Y'||t->a=='M')){
            int yes=t->op==TEST?t->a=='N':t->a=='M';
            t->op=yes?JMP:SKIP;t->a=t->b;
        }
    }
    free(incoming);
    Set *use=allocate(n,4*sizeof *use),*def=use+n,*live=def+n,*out=live+n;
    for(int i=0;i<n;i++)if(src[i].op!=SKIP){
        Ins t=src[i];int v[]={t.a,t.b,t.c};
        const char*p=ops[t.op].pattern;
        for(int j=0;p[j];j++){
            if(p[j]=='d')def[i]|=bit(v[j]);
            if(p[j]=='r')use[i]|=bit(v[j]);
        }
    }
    int changed;
    do{
        resolve(visit,next);
        memset(visit,0,n*sizeof *visit);reach(visit,next);
        memset(live,0,n*sizeof *live);
        do{
            changed=0;
            for(int i=n-1;i>=0;i--)if(visit[i]){
                Ins t=src[i];int lab=target(t);
                Set s=lab?live[pc[lab]]:0;
                if(i+1<n&&t.op!=JMP&&t.op!=HALT)s|=live[i+1];
                out[i]=s;
                Set w=t.op==SKIP?s:(s&~def[i])|use[i];
                if(live[i]!=w)changed=1;
                live[i]=w;
            }
        }while(changed);
        for(int i=0;i<n;i++)if(visit[i]){
            int o=src[i].op;
            if(def[i]&&!(def[i]&out[i])&&(o==MOV||o==CAR||o==CDR||o==LIT||o==PAIR)){
                src[i].op=SKIP;changed=1;
            }
        }
    }while(changed);
    if(live[0]){
        for(int i=1;i<=nreg;i++)if((live[0]&bit(i))&&(line=unassigned(bit(i),use,def,live)))
            error("register '%s' may be used before assignment",names[i]);
    }
    Set neighbors[MAXREG+1]={0},used=0;
    int weight[MAXREG+1]={0},color[MAXREG+1]={0};
    for(int i=0;i<n;i++)if(visit[i]&&src[i].op!=SKIP){
        Set s=def[i]|out[i];
        if(src[i].op==SWAP)s|=use[i];
        used|=use[i]|def[i];
        for(int j=1;j<=nreg;j++){
            if(s&bit(j))neighbors[j]|=s&~bit(j);
            if((use[i]|def[i])&bit(j))weight[j]++;
        }
    }
    while(used){
        int best=0,score=-1;
        for(int i=1;i<=nreg;i++)if(used&bit(i)){
            int cost=1024*countbits(neighbors[i])+weight[i];
            if(cost>score)best=i,score=cost;
        }
        Set taken=0;
        for(int i=1;i<=nreg;i++)if(neighbors[best]&bit(i))taken|=bit(color[i]);
        int c=1;while(taken&bit(c))c++;
        if(c>32)error("needs more than 32 physical registers. Shorten live ranges or use push and pop");
        color[best]=c;if(c>nphys)nphys=c;
        used&=~bit(best);
    }
    /* Internal register IDs 90..121 do not overlap the runtime. */
    int count=0;
    for(int i=0;i<n;i++){
        next[i]=count;
        if(!visit[i]||src[i].op==SKIP)continue;
        Ins t=src[i];int *v[]={&t.a,&t.b,&t.c};
        const char*p=ops[t.op].pattern;
        for(int j=0;p[j];j++)if((p[j]=='d'||p[j]=='r')&&bit(*v[j]))
            *v[j]=89+color[*v[j]];
        if(t.op==MOV&&t.a==t.b)continue;
        if(t.op==JMP&&pc[t.a]>i){
            int k=i+1;while(k<n&&(!visit[k]||src[k].op==SKIP))k++;
            if(k==pc[t.a])continue;
        }
        src[count++]=t;
    }
    free(use);free(visit);
    n=count;entry=allocate(n,sizeof *entry);
    int compact[MAXFLAGS+1]={0};
    nflags=0;
    for(int i=0;i<n;i++)if(ops[src[i].op].pattern[0]=='f'){
        int flag=src[i].a;
        if(!compact[flag])compact[flag]=++nflags;
        src[i].a=compact[flag];
    }
    for(int i=1;i<=nsym;i++)pc[i]=next[pc[i]];
    free(next);classify();traceIO(0);foldTests();
    fprintf(stderr,"IR    %d -> %d instructions, %d virtual -> %d physical registers\n",
            original,n,nreg,nphys);
}
/* Compare copies with their labels expressed as relative offsets.
   No outside branch may enter any instruction except the first.
   A jump to the end of one copy continues through the counter. */
static void retarget(Ins *p,int label){
    if(p->op==BEQ||p->op==TRIT||p->op==SAME)p->c=label;
    else if(p->op==JMP||p->op==IN)p->a=label;
    else p->b=label;
}
/* Compare actions independently of their successor labels. */
static int sameOp(int i,int j,int single){
    Ins a=src[i],b=src[j];
    if(a.op!=b.op)return 0;
    if(single&&(a.op==BEQ||a.op==LIT)){if((a.b==F)!=(b.b==F))return 0;a.b=b.b;}
    if(target(a))retarget(&a,target(b));
    return a.a==b.a&&a.b==b.b&&a.c==b.c;
}
static int region[MEM];
static int sameAction(int i,int j,const int *last,int generic){
    int len=last[i]-i;
    if(len!=last[j]-j)return 0;
    for(int k=0;k<=len;k++)if(!sameOp(i+k,j+k,generic&&!len))return 0;
    return 1;
}
/* Form straight-line actions. Join rare neighbors, then replace
   the most frequent adjacent pair with one action at a time. */
static int adjacent(int i){
    return i+1<n&&!entry[i+1]&&!target(src[i])&&src[i].op!=HALT&&src[i+1].op!=JMP;
}
static int strideOp;
static int regroup(void){
    if(n<MAX||has[WRITE]+has[OUT]<=n/2||strideOp==4)strideOp=0;
    else strideOp=strideOp?strideOp-1:16;
    return strideOp;
}
static void phrases(void){
    /* Pair replacement can straddle a repeated output pattern.
       After a failed link try uniform runs bounded by control flow. */
    if(strideOp){
        for(int j=n-1;j>=0;){
            int i=j;
            while(i&&j-i+1<strideOp&&src[i-1].op==src[j].op&&adjacent(i-1))i--;
            region[i]=j;j=i-1;
        }
        return;
    }
    /* Join rare neighbors, then repeatedly join the most frequent pair. */
    static int stop[MEM],codeId[MEM],freq[MEM],defs[MEM];
    int count=0;
    for(int i=0;i<n;i++){
        int k=0;
        while(k<count&&!sameOp(i,defs[k],0))k++;
        if(k==count){defs[count++]=i;freq[k]=0;}
        freq[codeId[i]=k]++;stop[i]=i;
    }
    for(int i=0;i<n;i=stop[i]+1)
        while(adjacent(stop[i])&&freq[codeId[stop[i]]]<6&&freq[codeId[stop[i]+1]]<6)stop[i]++;
    /* Leave room for short codes and an exit in the ternary
       decoder. Keep a wider dictionary if no smaller one fits. */
    int saved=0,limit=n>=MAX?26:20,width=n>=MAX?10:7;
    for(int pass=0;pass<40;pass++){
        int pairs[40][40]={{0}},num=0,x=0,y=0,score=0;
        for(int i=0;i<n;i=stop[i]+1)if(src[i].op!=JMP){
            int k=0;
            while(k<num&&!sameAction(i,defs[k],stop,0))k++;
            if(k==num){
                if(num==40)full("action dictionary full");
                defs[num++]=i;
            }
            codeId[i]=k;
        }
        if(num<=limit||(!saved&&num<=24)){memcpy(region,stop,n*sizeof *stop);saved=1;}
        if(num>30)break;
        for(int i=0;i<n;i=stop[i]+1)if(adjacent(stop[i])&&stop[stop[i]+1]-i<width){
            int a=codeId[i],b=codeId[stop[i]+1];
            if(++pairs[a][b]>score){x=a;y=b;score=pairs[a][b];}
        }
        if(score<2)break;
        for(int i=0;i<n;i=stop[i]+1)
            if(adjacent(stop[i])&&codeId[i]==x&&codeId[stop[i]+1]==y)stop[i]=stop[stop[i]+1];
    }
    if(!saved)full("action dictionary full");
}
/* A repeated single-entry loop can be one native action. Its
   first test exits to the next instruction. All other edges stay
   local. Count internal predecessors to exclude incoming jumps. */
static int matchLoop(int i,int j,int *last,int generic){
    if(!sameAction(i,j,last,generic))return 0;
    if(src[last[i]].op==JMP)for(int k=0;i+k<=last[i];k++){
        int l=target(src[i+k]);
        if(l&&pc[l]-i!=pc[target(src[j+k])]-j)return 0;
    }
    return 1;
}
static void localLoops(int *last,int *ids,int *stop,int headings){
    int defs[64],count[64]={0},num=0;
    for(int i=0;i<n;i=last[i]+1){
        int j=last[i],l=target(src[j]);
        ids[i]=-1;
        if(!l||src[j].op==JMP||(headings&&!entry[i]))continue;
        int k=pc[l]-1;
        if(k<=j+1||k-i>=96||src[k].op!=JMP)continue;
        int balance=0,t=j+1;
        for(;t<=k;t++){
            balance-=entry[t];
            int b=target(src[t]);
            if(!b)continue;
            if(pc[b]<i||pc[b]>k)break;
            if(pc[b]>i)balance++;
        }
        if(t<=k||balance)continue;
        stop[i]=k;
        int h=0;while(h<num&&!matchLoop(i,defs[h],stop,0))h++;
        if(h==num){if(num==64)continue;defs[num++]=i;}
        count[h]++;ids[i]=h;
    }
    for(int i=0;i<n;i=last[i]+1)
        if(ids[i]>=0&&count[ids[i]]>=32)last[i]=stop[i];else ids[i]=-1;
}
static int copies(int i,int w,int limit){
    int incoming=0;
    for(int j=0;j<w;j++){
        int l=target(src[i+j]);
        if(l&&(pc[l]<=i||pc[l]>i+w))return 1;
        incoming+=!!l;
        if(j)incoming-=entry[i+j];
    }
    int k=1;
    while(k<limit&&i+(k+1)*w<=n){
        int at=i+k*w;
        if(entry[at]!=incoming)return k;
        for(int j=0;j<w;j++){
            Ins a=src[i+j],b=src[at+j];
            if(a.op!=b.op||(j&&entry[i+j]!=entry[at+j]))return k;
            if(target(a)){
                if(pc[target(a)]+k*w!=pc[target(b)])return k;
                retarget(&b,target(a));
            }
            if(a.a!=b.a||a.b!=b.b||a.c!=b.c)return k;
        }
        k++;
    }
    return k;
}
/* Collapse repeated regions into counted loops. Bias each counter to wrap on the
   last iteration so all temporary flags are zero on exit. */
static int pack(int batch){
    Ins *out=allocate(n,sizeof *out);
    int *map=allocate(n,sizeof *map),*dest=allocate((size_t)nsym+n+1,sizeof *dest);
    int count=0,bits=0,labels=nsym;
    /* Stop matching when the spare flags cannot count another copy. */
    int limit=nflags<=MAXFLAGS-30?n:1<<(MAXFLAGS-nflags);
    for(int i=0;i<n;){
        map[i]=count;
        if(firstOpen&&!i){out[count++]=src[i++];continue;}
        /* At most one of a sequence of distinct comparisons can
           suppress a copy of the same output byte. Share that exit. */
        int j=i;
        while(j+2<n&&src[j].op==BEQ&&src[j].a==src[i].a&&src[j].b==src[i].b+(j-i)/2&&
              pc[src[j].c]==j+2&&(j==i||entry[j]==1)&&!entry[j+1]&&
              src[j+1].op==OUT&&src[j+1].a==src[i+1].a)j+=2;
        if(j-i>=6){
            dest[++labels]=count+(j-i)/2+1;
            for(int u=i;u<j;u+=2){out[count]=src[u];out[count++].c=labels;}
            for(int u=i;u<j;u+=2)out[count++]=src[i+1];
            i=j;continue;
        }
        int w,k=1,width=0;
        for(w=limit>1?1:33;w<=32&&i+2*w<=n;w++){
            k=copies(i,w,limit);width=0;
            for(int x=k-1;x;x/=2)width++;
            /* Amortize a Dis counter over several cheap outputs. */
            if(((batch==1&&src[i].op==OUT&&w<10)||(batch==2&&src[i].op==WRITE&&w<8))&&k>=8)continue;
            if(w*(k-1)>2*width)break;
        }
        if(w>32||i+2*w>n){out[count++]=src[i++];continue;}
        if(width>bits)bits=width;
        for(int b=0;b<width;b++)if((0u-k)&(1u<<b))
            out[count++]=(Ins){FLIP,nflags+1+b,0,0,0};
        int loop=++labels;
        dest[loop]=count;
        for(int u=0;u<w;u++){
            Ins t=src[i+u];
            if(target(t)){
                dest[++labels]=dest[loop]+pc[target(t)]-i;
                retarget(&t,labels);
            }
            out[count++]=t;
        }
        for(int b=0;b<width;b++)out[count++]=(Ins){BUMP,nflags+1+b,loop,0,0};
        i+=k*w;
    }
    /* A label on a discarded suffix maps one past the last
       instruction. It has no live incoming edge or map entry. */
    for(int i=1;i<=nsym;i++)dest[i]=pc[i]<n?map[pc[i]]:count;
    free(map);
    if(labels==nsym){free(dest);free(out);return 0;}
    fprintf(stderr,"Pack  %d -> %d instructions, %d counter bits\n",n,count,bits);
    src=out;pc=dest;n=count;nflags+=bits;classify();return 1;
}

/* A single-exit region may skip a suffix with a nil test. Its
   continuation is data, independent of the body being shared. */
static int joinEnd(int i){
    int dest=-1;
    for(int k=i;k<n&&k-i<=32&&(k==i||!entry[k]);k++){
        Ins u=src[k];
        if(u.op==JMP)return dest==pc[u.a]&&src[k-1].op!=TEST?k:-1;
        if(u.op==TEST&&dest<0)dest=pc[u.b];
        else if((u.op!=PAIR||k!=i)&&u.op!=CAR&&u.op!=CDR&&u.op!=MOV&&u.op!=LIT)return -1;
    }
    return -1;
}

/* Reduce the number of distinct actions by routing register operands
   through a scratch register. Dis dispatch preserves W. Malbolge
   row changes preserve the raw address U, while swap and comparison
   can use encoded scratch words beyond the 32 user registers. */
static void splitOperands(int temp,int byField){
    int dis=temp=='W',scale=byField==2?6:3;
    if(n>=(dis?MEM:MAX)/scale||nphys<3||(!has[CAR]&&!has[CDR]&&!has[SWAP]))return;
    /* When combinations of registers dominate, share the value
       side of field accesses. Keep the more common store and
       pointer assignments intact for short guarded paths. */
    int ptr[128]={0},keep=has[SETLEFT]>=has[SETRIGHT]?SETLEFT:SETRIGHT;
    for(int i=0;byField==1&&i<n;i++){
        Ins t=src[i];
        if(t.op==SETLEFT||t.op==SETRIGHT)ptr[t.a]=1;
        if(t.op==CAR||t.op==CDR)ptr[t.b]=1;
    }
    Ins *v=allocate(scale*n,sizeof *v);
    free(entry);entry=allocate(scale*n,sizeof *entry);
    int *map=allocate(n,sizeof *map),*labels=allocate(nsym+1,sizeof *labels);
    int k=0;
    for(int i=0;i<n;i++){
        map[i]=k;
        Ins t=src[i];
        if(byField==2){
            /* Factor register combinations out of the action table.
               Stage values before loading an address into U. A pair
               uses at most six instructions including the result. */
            int *r[]={&t.a,&t.b,&t.c},dst=t.a;
            const char *sig=ops[t.op].pattern;
            for(int j=(int)strlen(sig)-1;j>=0;j--)if(sig[j]=='r'&&*r[j]>=90){
                v[k++]=(Ins){MOV,temp,*r[j],0,t.line};
                if(t.op==MOV||t.op==CAR||t.op==CDR||(!j&&(t.op==SETLEFT||t.op==SETRIGHT)))
                    *r[j]=temp;
                else{
                    *r[j]=122+(j==1);
                    v[k++]=(Ins){MOV,*r[j],temp,0,t.line};
                }
            }
            if(*sig=='d'&&t.op!=MOV)t.a=t.op==PAIR?temp:122;
            v[k++]=t;
            if(*sig=='d'&&t.a!=dst){
                if(t.a!=temp)v[k++]=(Ins){MOV,temp,t.a,0,t.line};
                v[k++]=(Ins){MOV,dst,temp,0,t.line};
            }
            continue;
        }
        if(byField&&(t.op==keep||(t.op==MOV&&ptr[t.a]))){v[k++]=t;continue;}
        if(byField&&(t.op==CAR||t.op==CDR)){
            v[k++]=(Ins){t.op,temp,t.b,0,t.line};t.op=MOV;t.b=temp;
        }else if(byField&&(t.op==SETLEFT||t.op==SETRIGHT)){
            v[k++]=(Ins){MOV,temp,t.b,0,t.line};t.b=temp;
        }else if((t.op==MOV||t.op==CAR||t.op==CDR)&&t.b>=90){
            v[k++]=(Ins){MOV,temp,t.b,0,t.line};t.b=temp;
        }else if(t.op==SETLEFT||t.op==SETRIGHT){
            v[k++]=(Ins){MOV,temp,t.a,0,t.line};t.a=temp;
        }else if(t.op==SWAP){
            v[k++]=(Ins){SWAP,dis?temp:122,t.b,0,t.line};
            if(!dis)v[k++]=(Ins){MOV,temp,122,0,t.line};
            t.op=MOV;t.b=temp;
        }else if(!dis&&t.op==BEQ&&t.b!=F&&t.a>=90){
            v[k++]=(Ins){MOV,temp,t.a,0,t.line};
            v[k++]=(Ins){MOV,122,temp,0,t.line};t.a=122;
        }
        v[k++]=t;
    }
    for(int i=1;i<=nsym;i++)labels[i]=pc[i]<n?map[pc[i]]:k;
    free(map);src=v;pc=labels;n=k;classify();
}
