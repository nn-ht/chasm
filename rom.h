/* Copyright (C) 2026 Nunziante Immediata. GNU GPL version 3 only. */
/* Sequential byte I/O needs no expandable heap or unpacker. Leave the
   middle of the image to the operands by placing all ports at the top. */
enum { TOP=54700 };
static int romMove,romSearch,SHIFT=94*282;
enum {PERMS=120};
static int phys[PERMS][5],exch[PERMS][5][5];
/* Two registers have short writes and one has a long read.
   A read can take the name of any dead register. Work backwards
   over the 5! assignments, then emit the least-cost path. */
static void pack4(int startPC){
    /* Fixed initial PC keeps the native decoder independent of the listing.
       The entire range up to TOP is available for packed actions. */
    if(n>TOP-startPC-3)full("register stream too long");
    unsigned char (*choice)[PERMS]=allocate(n,sizeof *choice);
    int cost[PERMS]={0},step[PERMS],live=0;
    for(int i=n-2;i>=0;i--){
        int r=src[i].a-90;
        if(src[i].op==WRITE){
            live|=1<<r;
            for(int j=0;j<PERMS;j++)cost[j]+=1+(phys[j][r]>=2);
        }else{
            live&=~(1<<r);
            for(int j=0;j<PERMS;j++)step[j]=cost[j]+2+(phys[j][r]==4);
            for(int j=0;j<PERMS;j++){
                int best=j;
                for(int k=0;k<5;k++)if(!(live>>k&1)){
                    int s=exch[j][r][k];
                    if(step[s]<step[best])best=s;
                }
                choice[i][j]=best;cost[j]=step[best];
            }
        }
    }
    int j=0;
    for(int a=1;a<PERMS;a++)if(cost[a]<cost[j])j=a;
    if(cost[j]+3>TOP-startPC-3){free(choice);full("register stream too long");}
    nTape=0;ends=ends4;
    for(int i=0;i<n;i++){
        if(src[i].op==READ)j=choice[i][j];
        int k=i==n-1?10:phys[j][src[i].a-90]+5*(src[i].op==READ);
        if(k<2)digit(k);
        else if(k<9){digit((k+6)/4);digit((k+6)%4);}
        else {digit(3);digit(3);digit(k-9);}
    }
    free(choice);
}
static int numberTape(void){nTape=decimalTape(tape,19999);return nTape&&nTape<n;}
static int lastLine,tenK,shortK,oddList,separator;
/* Two membership decisions per symbol. Full thousands let the
   decimal carry stop the stream without an explicit terminator. */
static int bitmap(void){
    int i=0;
    while(i<n-1&&src[i].a>='0'&&src[i].a<='9')i++;
    if(i==n-1)return 0;
    separator=src[i].a;
    int len=decimalList(tape,10000,separator);
    if(len<2||n<3000)return 0;
    lastLine=tape[len-1]==3;
    tenK=len==10001;
    tape[len-1]=1;
    shortK=len<=2000;
    nTape=shortK?1000:5000;
    if(len<2*nTape)memset(tape+len,0,2*nTape-len);
    /* The wide loader has room for only two full symbol ranges. */
    if(mu){nTape*=2;return 1;}
    /* Odd-only sequences need no even decisions. Keep the low bit
       set and test for a carry on every other digit value. */
    oddList=1;
    for(int k=0;k<len;k+=2)if(tape[k]){oddList=0;break;}
    if(oddList){
        for(int k=0;k<nTape;k++)tape[k]=tape[2*k+1];
        nTape/=2;
    }
    for(int i=0;i<nTape;i++)tape[i]=tape[2*i]+2*tape[2*i+1];
    return 1;
}
static void printDigit(int b,int bit,int v,int done){
    if(bit<0){
        if(mu||!packedNumbers){outputByte('0'+v);jump(done);return;}
        /* Every digit has a representative fixed by crazy(0,x).
           Load zero once before traversing the ten leaves. */
        int x='0'+v;
        while(op(0,x)!=x)x+=256;
        assert(x<MEM);
        fixedWord(x);w(J-1);add(REF,done);return;
    }
    if(v+(1<<bit)>9){printDigit(b,bit-1,v,done);return;}
    int one=fresh();
    branch(b+bit,one);printDigit(b,bit-1,v+(b<40?1<<bit:0),done);
    mark(one);if(b<40)flag(b+bit);printDigit(b,bit-1,v+(b<40?0:1<<bit),done);
}
static void bitmapCode(void){
    int put=fresh(),second=fresh(),advance=fresh(),printer=fresh(),first=fresh();
    if(mu){call(symbolRead);branch(OB,put);jump(advance);}
    else{
        branch(23,second);
        flag(23);call(symbolRead);branch(OB,put);jump(advance);
        mark(second);branch(TB,put);jump(advance);
    }
    mark(put);branch(3,first);outputByte(separator);io(1);mark(first);
    for(int k=3;k>=0;k--){
        int done=fresh();
        if(k){w(gates[k-1]-1);add(REF,done);}
        if(k==3&&shortK){outputByte('1');io(1);}
        else if(!mu&&!golf){
            /* Test the live counter directly and restore each set
               bit on the taken edge. Avoid copying four bits per digit. */
            int emit=fresh();
            power(0);w(J);printDigit(24+4*k,3,0,emit);mark(emit);io(1);
        }else {
            for(int bit=0;bit<4;bit++){
                int next=fresh(),src=24+4*k+bit;
                w(gates[src]-1);add(REF,next);flag(40+bit);
                mark(next);flag(src);
            }
            call(printer);
        }
        mark(done);if(k)flag(k-1);
    }
    mark(advance);
    for(int k=0;k<4;k++){
        int b=24+4*k,carry=fresh(),live=fresh();
        for(int i=0;i<4;i++){
            if(i||k||!oddList){w(gates[b+i]-1);add(REF,beginOp);}
            if(!i){flag(b+3);w(gates[b+3]-1);add(REF,carry);}
        }
        mark(carry);flag(b+3);
        if(k==2&&shortK){w(gates[k]-1);add(REF,beginOp);break;}
        if(k!=3){w(gates[k]-1);add(REF,live);flag(k);mark(live);}
    }
    if(tenK){
        outputByte(separator);io(1);outputByte('1');io(1);
        outputByte('0');for(int i=0;i<4;i++)io(1);
    }
    if(lastLine){outputByte(separator);io(1);}
    w(STOP-1);
    if(!mu&&!golf)return;
    int endPrint=fresh();
    begin(printer);
    if(!mu){power(0);w(J);}
    printDigit(40,3,0,endPrint);mark(endPrint);io(1);end();
}
static void numberCode(void){
    int put=fresh(),final=fresh(),advance=fresh(),printer=fresh();
    call(symbolRead);branch(OB,put);branch(TB,final);jump(advance);
    mark(final);flag(23);
    mark(put);
    for(int k=nTape>10000?4:3;k>=0;k--){
        int show=fresh(),done=fresh();
        if(k){branch(k-1,show);jump(done);mark(show);flag(k-1);}
        if(k==4){outputByte('1');io(1);}
        else {
            for(int bit=0;bit<4;bit++){
                int copy=fresh(),next=fresh(),src=24+4*k+bit;
                branch(src,copy);jump(next);
                mark(copy);flag(src);flag(40+bit);mark(next);
            }
            call(printer);
        }
        mark(done);
    }
    int stop=fresh();
    branch(23,stop);outputByte(10);io(1);branch(TB,stop);
    mark(advance);
    for(int k=0;k<4;k++){
        int b=24+4*k,carry=fresh();
        for(int i=0;i<3;i++){
            int next=fresh();branch(b+i,next);flag(b+i);jump(beginOp);
            mark(next);if(!i)branch(b+3,carry);
        }
        flag(b+3);jump(beginOp);mark(carry);
        int live=fresh();branch(k,live);mark(live);flag(k);
    }
    jump(beginOp);mark(stop);w(STOP-1);
    int endPrint=fresh();
    begin(printer);printDigit(40,3,0,endPrint);mark(endPrint);io(1);end();
}
/* Huffman code over the four selector ranges. Keep frequent bytes
   whole. For a wide alphabet, factor the remaining bytes into two
   three-trit pieces so the decoder needs at most 10 + 27 leaves. */
enum { DONE=256,HIGH=DONE+1,LOW=HIGH+10,NODE=LOW+27 };
typedef struct { int freq,parent,branch,child[4]; } Symbol;
static Symbol book[NODE+32];
static int nextNode,upperRoot,lowerRoot,thirdRoot,splitText;
static int buildTree(int lo,int hi){
    int q[64],count=0;
    for(int i=lo;i<hi;i++)if(book[i].freq)q[count++]=i;
    while(count>1){
        int root=nextNode++,k=(count-2)%3+2;
        for(int j=0;j<k;j++){
            int u=0;
            for(int i=1;i<count;i++)if(book[q[i]].freq<book[q[u]].freq)u=i;
            int x=q[u];q[u]=q[--count];
            book[root].child[j]=x;book[root].freq+=book[x].freq;
            book[x].parent=root;book[x].branch=j;
        }
        q[count++]=root;
    }
    return count?q[0]:-1;
}
static void putSymbol(int x){
    if(book[x].parent){putSymbol(book[x].parent);digit(book[x].branch);}
}
/* Replace frequent adjacent symbols by a shared routine. Compare
   four-way code lengths after each merge, charging for the extra
   decoder leaves and calls. Only keep a fully linked improvement. */
static int sourceRow,priorRow,normalize,starts[3],avoidLow,avoidHigh;
enum {RULES=128,COPY_INPUT=257};
static int rules,parts[RULES][2],refsOf[RULES],runOf[RULES],lengthOf[RULES];
/* Find known input runs retained in the output, in stream order.
   A copied byte is an instruction in the phrase grammar, so the
   decoder can share common fields even when their values differ. */
static int copyRuns(unsigned char *token){
    if(!inputs||columns!=1||n<1000||n>MEM)return 0;
    int pos=0,matched=0;
    for(int k=1;k<=inputs->pos&&pos<n-1;k++){
        int x=inputAt(k,0);
        if(x<0||x==F)break;
        int best=-1,length=0;
        for(int i=pos;i<n-1&&i<pos+24;i++){
            if(src[i].a!=x){
                if(src[i].a==10)break;
                continue;
            }
            int len=1;
            while(len<24&&i+len<n-1&&src[i+len].a==inputAt(k+len,0))len++;
            if(len>length){best=i;length=len;}
            if(i==pos||len==24)break;
        }
        if(best<0)break;
        memset(token+best,1,length);
        matched+=length;k+=length-1;pos=best+length;
    }
    return matched*(phrasePlan==PHRASES?4:2)>n;
}
static int alphabetSize,uses[RULES];
static int shortBook(void){return phrasePlan==PHRASES&&nTape<243;}
/* Count live references, including the calls from each decoder leaf.
   Single-use phrases disappear when linked. */
static int sharedCost(int next){
    memset(uses,0,sizeof uses);
    for(int i=0;i<next;i++)uses[i]=book[i].freq!=0;
    for(int i=next-1;i>=alphabetSize;i--)if(uses[i]){
        uses[parts[i][0]]++;
        uses[parts[i][1]]++;
    }
    int cost=0;
    for(int i=0;i<next;i++)if(uses[i]>1)cost+=uses[i]*68;
    return cost;
}
static int pairTape(void){
    if(n<1000||n>MEM)return 0;
    int seen[COPY_INPUT+1]={0},distinct=0;
    static unsigned char token[MEM],saved[MEM];
    memset(token,0,n);
    int copies=!sourceRow&&copyRuns(token);
    if(!copies&&n<3800)return 0;
    int phrases=phrasePlan==PHRASES;
    for(int i=0;i<n-1;i++){
        int x=copies&&token[i]?COPY_INPUT:src[i].a;
        if(x==DONE){token[i]=RULES;continue;}
        if(!seen[x]){
            if(distinct>=(phrases?96:copies?18:8))return 0;
            runOf[distinct]=x;lengthOf[distinct]=1;
            seen[x]=++distinct;
        }
        token[i]=seen[x]-1;
    }
    if(phrases&&!copies&&distinct<=8)return 0;
    alphabetSize=distinct;
    int best=INT32_MAX,size=0,cost=0,len=n-1;

    for(int next=distinct;next<=(phrases?RULES:32);next++){
        int count[RULES][RULES]={{0}},num=0;
        memset(book,0,sizeof book);
        for(int i=0;i<len;i++){
            int k=token[i];
            if(k==RULES)continue;
            if(!(book[k].freq++))num++;
            if(i&&token[i-1]!=RULES)count[token[i-1]][k]++;
        }
        if(num<=32){
            book[DONE].freq=sourceRow?columns:1;nextNode=NODE;
            upperRoot=buildTree(0,HIGH);lowerRoot=-1;
            int data=0;
            for(int i=0;i<next+1;i++){
                int k=i==next?DONE:i;
                for(int j=k;book[j].parent;j=book[j].parent)data+=book[k].freq;
            }
            int score=data+(phrases?sharedCost(next)+num*132:cost+num*165);
            /* A whole tape in one five-trit page needs no high
               carries. Stop before more merges deepen the calls. */
            int fitsPage=phrases&&data<243;
            if(score<best||fitsPage){
                best=score;rules=next;size=len;
                memcpy(saved,token,len);
                if(fitsPage)break;
            }
        }
        if(phrases?next>=RULES:next>=32||next>rules+6)break;
        int a=0,b=0;
        for(int i=0;i<next;i++)for(int j=0;j<next;j++)
            if(count[i][j]>count[a][b]){a=i;b=j;}
        if(count[a][b]<(phrases?12:32))break;
        int k=0;
        for(int i=0;i<len;i++){
            if(i+1<len&&token[i]==a&&token[i+1]==b){token[k++]=next;i++;}
            else token[k++]=token[i];
        }
        len=k;
        parts[next][0]=a;parts[next][1]=b;
        lengthOf[next]=lengthOf[a]+lengthOf[b];
        runOf[next]=runOf[a]==runOf[b]?runOf[a]:-1;
        cost+=16*(runOf[next]>=0?6:9);
    }
    if(!size)return 0;
    memset(book,0,sizeof book);
    for(int i=0;i<size;i++)if(saved[i]!=RULES)book[saved[i]].freq++;
    if(phrases)sharedCost(rules);
    for(int i=rules;i>0;i--)book[i]=book[i-1];
    book[0].freq=0;
    book[DONE].freq=sourceRow?columns:1;nextNode=NODE;
    upperRoot=buildTree(0,HIGH);lowerRoot=-1;
    nTape=0;fastROM=1;
    for(int i=0;i<size;i++)putSymbol(saved[i]==RULES?DONE:1+saved[i]);
    putSymbol(DONE);return 1;
}
static void emitToken(int x){
    if(runOf[x]==COPY_INPUT&&lengthOf[x]<=3){
        for(int i=0;i<lengthOf[x];i++){io(0);io(1);}
    }else if(runOf[x]>=0&&runOf[x]!=COPY_INPUT&&lengthOf[x]<=6){
        outputByte(runOf[x]);
        for(int i=0;i<lengthOf[x];i++)io(1);
    }else{
        call(proc(&refsOf[parts[x][0]]));
        call(proc(&refsOf[parts[x][1]]));
    }
}
/* Keep long constant fields together so the accumulator can
   flow between their bytes, even inside a repeated dictionary rule. */
static Ins phraseData[FLAG_LIMIT];
static int pendingBytes;
static void flushBytes(void){
    if(pendingBytes)repeatedBytes(phraseData,0,pendingBytes);
    pendingBytes=0;
}
static void emitPhrase(int x,int first){
    if(!first&&uses[x]>(x<alphabetSize?2:1)&&!(shortBook()&&x<alphabetSize)){
        flushBytes();call(proc(&refsOf[x]));
    }else if(x>=alphabetSize){
        emitPhrase(parts[x][0],0);
        emitPhrase(parts[x][1],0);
    }else if(runOf[x]==COPY_INPUT){
        flushBytes();io(0);io(1);
    }else{
        phraseData[pendingBytes++].a=runOf[x];
        if(pendingBytes==FLAG_LIMIT)flushBytes();
    }
}
static void textRules(void){
    pendingBytes=0;
    for(int i=rules-1;i>=0;i--)if(refsOf[i]){
        begin(refsOf[i]);
        if(phrasePlan==PHRASES){emitPhrase(i,1);flushBytes();}
        else emitToken(i);
        end();
    }
}
static void textTape(void){
    /* After an overflow, split bytes into pairs of trits. A uniform
       alphabet gives one reusable decoder with only 4 + 9 + 9 leaves. */
    if(splitText){
        for(int i=0;i<256;i++){
            book[HIGH+i/81].freq++;book[LOW+i/9%9].freq++;book[LOW+9+i%9].freq++;
        }
        book[DONE].freq=1;nextNode=NODE;
        upperRoot=buildTree(DONE,LOW);lowerRoot=buildTree(LOW,LOW+9);thirdRoot=buildTree(LOW+9,LOW+18);
        nTape=0;
        for(int i=0;i<n-1;i++){
            int b=src[i].a;
            putSymbol(HIGH+b/81);putSymbol(LOW+b/9%9);putSymbol(LOW+9+b%9);
        }
        putSymbol(DONE);return;
    }
    int freq[256]={0},distinct=0;
    for(int i=0;i<n-1;i++)if(!freq[src[i].a]++)distinct++;
    for(int i=0;i<(distinct<=36?distinct:5);i++){
        int b=0;
        for(int x=1;x<256;x++)if(freq[x]>freq[b])b=x;
        book[b].freq=freq[b];freq[b]=0;
    }
    for(int i=0;i<256;i++){
        book[HIGH+i/27].freq+=freq[i];book[LOW+i%27].freq+=freq[i];
    }
    book[DONE].freq=1;nextNode=NODE;
    upperRoot=buildTree(0,LOW);lowerRoot=buildTree(LOW,NODE);
    nTape=0;
    for(int i=0;i<n-1;i++){
        int b=src[i].a;
        if(!freq[b])putSymbol(b);
        else{putSymbol(HIGH+b/27);putSymbol(LOW+b%27);}
    }
    putSymbol(DONE);
}
/* Prefix followed by an integral number of copies of a suffix.
   A prefix table on the reversed text gives all candidate periods. */
static int cyclesROM,tailROM,bitsROM,secondCycles;
static int cyclicTape(void){
    if(n<1000||n>MEM||sourceRow)return 0;
    static int back[MEM];
    int distinct=0,all=n-1;
    for(int i=1,j=0;i<all;i++){
        int x=src[all-1-i].a;
        while(j&&src[all-1-j].a!=x)j=back[j-1];
        if(src[all-1-j].a==x)j++;
        back[i]=j;
    }
    int length=all;
    for(int k=all;k>all/2;k--){
        int p=k-back[k-1],len=all-(k/p-1)*p;
        if(len<length){length=len;cyclesROM=k/p;tailROM=len-p;}
    }
    if(!cyclesROM||cyclesROM>1024||length>all/2)return 0;

    memset(book,0,sizeof book);
    for(int i=0;i<length;i++){
        if(!src[i].a)return 0;
        if(!book[src[i].a].freq++)distinct++;
    }
    if(distinct>18)return 0;
    book[DONE].freq=1;nextNode=NODE;
    upperRoot=buildTree(0,HIGH);lowerRoot=-1;
    while((1<<bitsROM)<cyclesROM)bitsROM++;
    nTape=0;fastROM=1;
    int start=tailROM;
    for(int i=0;i<length;i++){
        if(i==start)tailROM=nTape;
        putSymbol(src[i].a);
    }
    putSymbol(DONE);
    return 1;
}
/* A run leaf selects its byte, then enters a shared tail of writes.
   Price each possible run length by re-parsing the input under the
   resulting prefix code. A run never crosses a reply separator. */
enum { MAX_RUN=16, RUN_ALPHABET=22 };
static int longest,runLabel[MAX_RUN+1],mixedRuns,plainRuns;
static unsigned short lettersIn[MEM];
static int endLetters,pairX,pairY,pairLimit,pairLabel[5];
static int priceRuns(int commit){
    static int cost[MEM];
    static unsigned char id[MEM];
    static unsigned short list[MEM],last[MEM];
    int best=INT32_MAX,w[RUN_ALPHABET+3],len=0;
    for(int k=0;k<rules;k++)w[k]=1;
    for(int pass=0;pass<6;pass++){
        int c=0;
        memset(book,0,sizeof book);
        for(int i=0;i<endLetters;){
            int x=lettersIn[i];
            if(x==DONE){list[c++]=DONE;i++;continue;}
            int y=i+1;
            while(y<endLetters&&lettersIn[y]==x)y++;
            for(int j=1;j<=y-i;j++){
                int m=INT32_MAX;
                for(int k=0;k<rules;k++){
                    if(runOf[k]!=x||lengthOf[k]>j)continue;
                    int v=cost[j-lengthOf[k]]+w[k];
                    if(v<m)m=v,id[j]=k;
                }
                cost[j]=m;
            }
            for(int j=y-i;j>0;j-=lengthOf[id[j]]){
                list[c++]=1+id[j];
                book[1+id[j]].freq++;
            }
            i=y;
        }
        book[DONE].freq=sourceRow?columns:1;nextNode=NODE;
        upperRoot=buildTree(0,HIGH);lowerRoot=-1;
        int data=0;
        for(int i=0;i<=rules;i++){
            int k=i==rules?DONE:i+1,v=0;
            for(int t=k;book[t].parent;t=book[t].parent)v++;
            if(i<rules)w[i]=v?v:3;
            data+=v*book[k].freq;
        }
        if(data>=best)break;
        best=data;
        if(commit){memcpy(last,list,c*sizeof *list);len=c;}
    }
    if(commit){
        memset(book,0,sizeof book);
        for(int i=0;i<len;i++)book[last[i]].freq++;
        book[DONE].freq++;nextNode=NODE;
        upperRoot=buildTree(0,HIGH);lowerRoot=-1;
        nTape=0;fastROM=1;
        for(int i=0;i<len;i++)putSymbol(last[i]);
        putSymbol(DONE);
    }
    return best;
}
static int fields,sharedWrite;
static int runTape(void){
    if(n<3000||n>MEM)return 0;
    endLetters=pairLimit=0;
    if(phrasePlan==BIGRAMS){
        /* Turn the most frequent adjacent pair into one more
           letter, allowing the same parser to price runs of pairs. */
        static unsigned short freq[256][256];
        int best=0;
        memset(freq,0,sizeof freq);
        for(int i=1;i<n-1;i++){
            int x=src[i-1].a,y=src[i].a;
            if(x!=y&&x<DONE&&y<DONE&&++freq[x][y]>best){
                best=freq[x][y];pairX=x;pairY=y;
            }
        }
        if(best<n/14)return 0;
    }
    for(int i=0;i<n-1;i++){
        int x=src[i].a;
        if(phrasePlan==BIGRAMS&&x==pairX&&i+1<n-1&&src[i+1].a==pairY){x=HIGH;i++;}
        lettersIn[endLetters++]=x;
    }
    /* Three-byte fields need just one trit counter for implicit
       spaces. A line break sets a flag before the third byte. */
    if(fields){
        int m=0;
        for(int i=0;i<endLetters;){
            if(lettersIn[i]==DONE){lettersIn[m++]=DONE;i++;continue;}
            if(i+4>endLetters)return 0;
            int c=lettersIn[i+3];
            if(c!=' '&&c!='\n')return 0;
            for(int j=0;j<3;j++){
                if(lettersIn[i+j]==DONE||lettersIn[i+j]=='\n')return 0;
                lettersIn[m++]=lettersIn[i+j];
                if(j==1&&c=='\n')lettersIn[m++]='\n';
            }
            i+=4;
        }
        endLetters=m;
    }
    int seen[HIGH+1]={0},high[RUN_ALPHABET]={0},saved=0;
    rules=mixedRuns=0;longest=1;
    for(int i=0;i<endLetters;){
        int x=lettersIn[i];
        if(x==DONE){i++;continue;}
        if(!seen[x]){
            if(rules>=RUN_ALPHABET)return 0;
            runOf[rules]=x;lengthOf[rules]=1;
            seen[x]=++rules;
        }
        int k=seen[x]-1,y=i+1;
        while(y<endLetters&&lettersIn[y]==x)y++;
        if(high[k]<y-i)high[k]=y-i;
        saved+=y-i-1;i=y;
    }
    /* A small, dense alphabet can share a single write even
       without runs. Each leaf loads one fixed point of crazy. */
    plainRuns=rules>6||2*saved<n;
    int letters=rules,best=priceRuns(0)+54;
    while(!fields&&saved>(endLetters+1)/9&&rules<letters+3){
        int symbol=-1,len=0;
        for(int i=0;i<letters;i++)for(int j=2;j<=(runOf[i]==HIGH?4:MAX_RUN)&&j<=high[i];j++){
            runOf[rules]=runOf[i];lengthOf[rules++]=j;
            int price=priceRuns(0)+54*(j>longest?j:longest);
            rules--;
            if(price<best)best=price,symbol=i,len=j;
        }
        if(symbol<0)break;
        runOf[rules]=runOf[symbol];lengthOf[rules++]=len;
        if(len>longest)longest=len;
        if(runOf[letters]!=runOf[symbol]){mixedRuns=1;break;}
    }
    if(rules>=12)mixedRuns=1;
    priceRuns(1);
    if(phrasePlan==BIGRAMS){
        longest=1;
        for(int i=0;i<rules;i++){
            int *k=runOf[i]==HIGH?&pairLimit:&longest;
            if(*k<lengthOf[i])*k=lengthOf[i];
        }
    }
    return 1;
}

/* Compile a finite dictionary of repeated substrings. Each occurrence
   refers back to one shared sequence of writes. Parse again under the
   actual four-way code lengths, including the stop at each boundary. */
enum { WORDS=28, WORDLEN=16 };
static int wordMode,wordCount,wordLen[WORDS],wordData[WORDS][WORDLEN];
/* A filter often replaces a short prefix and copies the rest of each
   line. Encode runs of reads and echoes alongside shared literals. */
enum { SKIP_RUN=12, COPY_RUN=5 };
static int lineTape,runStart[2][2];
static int lineReplies(void){
    static unsigned char path[MEM];
    int used=0,pos=0;
    wordCount=0;
    for(int k=0;k<columns;k++){
        InputRow *p=inputs;
        while(p&&p->pos>sourceRow+1)p=p->prev;
        if(!p||p->pos!=sourceRow+1)return 0;
        while(pos<n&&src[pos].a!=DONE){
            int end=pos,len=0;
            while(end<n&&src[end].a!=DONE&&src[end].a!=10)end++;
            if(end>=n||src[end].a!=10||!p)return 0;
            int first=p->pos;
            while(p&&p->val[k]!=F&&p->val[k]!=10){p=p->next;len++;}
            if(!p||p->val[k]!=10||p->pos!=first+len)return 0;
            int skip=len,cut=end;
            for(InputRow *r=p->prev;skip&&cut>pos&&r->val[k]==src[cut-1].a;r=r->prev)skip--,cut--;
            if(used+skip+end-pos+2>=MEM)return 0;
            while(skip>=SKIP_RUN)path[used++]=2,skip-=SKIP_RUN;
            while(skip-->0)path[used++]=1;
            while(pos<cut){
                int j=1;
                for(;j<=wordCount;j++){
                    int h=0;
                    while(h<wordLen[j]&&pos+h<cut&&wordData[j][h]==src[pos+h].a)h++;
                    if(h==wordLen[j])break;
                }
                if(j>wordCount){
                    if(wordCount==6||cut-pos>WORDLEN)return 0;
                    wordLen[++wordCount]=cut-pos;
                    for(int t=pos;t<cut;t++)wordData[j][t-pos]=src[t].a;
                }
                path[used++]=4+j;pos+=wordLen[j];
            }
            int copy=end-cut+1;
            while(copy>=COPY_RUN)path[used++]=4,copy-=COPY_RUN;
            while(copy-->0)path[used++]=3;
            pos=end+1;
            if(p->next&&p->next->pos!=p->pos+1)return 0;
            p=p->next;
        }
        if(pos>=n||used>=MEM)return 0;
        path[used++]=0;pos++;
    }
    if(pos!=n||used>=n||!wordCount)return 0;
    memset(book,0,sizeof book);
    for(int i=0;i<used;i++)book[path[i]?path[i]:DONE].freq++;
    nextNode=NODE;upperRoot=buildTree(1,HIGH);lowerRoot=-1;
    nTape=0;fastROM=1;
    for(int i=0;i<used;i++)putSymbol(path[i]?path[i]:DONE);
    return 1;
}
static int phraseTapeMB(void){
    if(n<1000||n>MEM)return 0;
    int id[256]={0},width[WORDS]={0},alphabet=0;
    static int cost[MEM],prev[MEM],pair[WORDS][WORDS];
    static unsigned char path[MEM],saved[MEM];
    for(int i=0;i<n-1;i++){
        int x=src[i].a;
        if(x==DONE)continue;
        if(!id[x]){
            if(alphabet==WORDS-1)return 0;
            id[x]=++alphabet;
            wordData[alphabet][0]=x;wordLen[alphabet]=1;
        }
    }
    if(!alphabet)return 0;
    int best=INT32_MAX,keep=0,count=0;
    for(int size=alphabet;size<WORDS;size++){
        width[size]=1;
        if(size==alphabet)for(int j=1;j<size;j++)width[j]=1;
        int length=0;
        for(int pass=0;pass<4;pass++){
            cost[n-1]=0;
            for(int i=n-2;i>=0;i--){
                int b=src[i].a;
                if(b==DONE){cost[i]=cost[i+1];prev[i]=0;continue;}
                int k=id[b],v=width[k]+cost[i+1];
                for(int j=alphabet+1;j<=size;j++){
                    int l=wordLen[j];
                    if(i+l>=n||wordData[j][0]!=b||width[j]+cost[i+l]>v)continue;
                    int h=1;
                    while(h<l&&wordData[j][h]==src[i+h].a)h++;
                    if(h==l){k=j;v=width[j]+cost[i+l];}
                }
                cost[i]=v;prev[i]=k;
            }
            length=0;
            memset(book,0,sizeof book);
            for(int i=0;i<n-1;){
                int j=prev[i];
                path[length++]=j;
                book[j?j:DONE].freq++;
                i+=j?wordLen[j]:1;
            }
            book[DONE].freq++;nextNode=NODE;
            buildTree(1,HIGH);
            int bytes=0;
            for(int j=1;j<=size+1;j++){
                int k=j>size?DONE:j,d=0;
                for(int u=k;book[u].parent;u=book[u].parent)d++;
                if(j<=size)width[j]=d?d:3;
                if(book[k].freq)bytes+=d*book[k].freq;
                if(j<=size&&book[k].freq)bytes+=95+54*wordLen[j];
            }
            if(bytes<best){
                best=bytes;keep=size;count=length;
                memcpy(saved,path,length);
            }
        }
        if(size+1==WORDS)break;
        memset(pair,0,sizeof pair);
        int a=0,b=0,high=0;
        for(int i=1;i<length;i++){
            int u=path[i-1],v=path[i];
            if(!u||!v||wordLen[u]+wordLen[v]>WORDLEN)continue;
            int w=++pair[u][v]*(width[u]+width[v]);
            if(w>high){high=w;a=u;b=v;}
        }
        if(high<36)break;
        int x=size+1;
        wordLen[x]=wordLen[a]+wordLen[b];
        memcpy(wordData[x],wordData[a],wordLen[a]*sizeof(int));
        memcpy(wordData[x]+wordLen[a],wordData[b],wordLen[b]*sizeof(int));
        width[x]=1;
    }
    if(keep<=alphabet)return 0;
    memset(book,0,sizeof book);
    for(int i=0;i<count;i++)book[saved[i]?saved[i]:DONE].freq++;
    book[DONE].freq++;nextNode=NODE;
    upperRoot=buildTree(1,HIGH);lowerRoot=-1;
    nTape=0;fastROM=1;wordCount=keep;
    for(int i=0;i<count;i++)putSymbol(saved[i]?saved[i]:DONE);
    putSymbol(DONE);
    return 1;
}
static void readTree(int x,int output,int lower,int merge,int stop){
    if(x>=NODE){
        int l=fresh(),r=fresh(),b=fresh(),*c=book[x].child;
        /* In the split code, zero always means an absent child. */
        int third=(!fastROM&&!splitText)||c[2],fourth=(!fastROM&&!splitText)||c[3];
        call(symbolRead);branch(OB,l);if(third)branch(TB,r);
        readTree(c[0],output,lower,merge,stop);
        mark(l);if(fourth)branch(TB,b);
        readTree(c[1],output,lower,merge,stop);
        if(third){mark(r);readTree(c[2],output,lower,merge,stop);}
        if(fourth){mark(b);readTree(c[3],output,lower,merge,stop);}
    }else if(x==DONE)jump(stop);
    else if(lineTape&&x<=4)jump(runStart[(x-1)/2][(x-1)%2]);
    else if(wordMode){
        if(lineTape)x-=4;
        if(x<1||x>wordCount)full("invalid dictionary reference");
        for(int i=0;i<wordLen[x];i++)phraseData[i].a=wordData[x][i];
        repeatedBytes(phraseData,0,wordLen[x]);jump(beginOp);
    }else if(phrasePlan>=RUNS){
        int y=runOf[x-1];
        if(y==HIGH){jump(pairLabel[lengthOf[x-1]]);return;}
        if(fields&&y=='\n'){flag(FIRST);jump(beginOp);return;}
        while(y<MEM&&op(0,y)!=y)y+=256;
        if(fields||sharedWrite){
            if(y>=MEM)full("no fixed point");
            w(P-1);add(DATA,y);w(CJ-1);add(REF,runLabel[1]);return;
        }
        if(y<MEM)fixedWord(y);else outputByte(runOf[x-1]);
        jump(runLabel[lengthOf[x-1]]);
    }else if(fastROM&&!cyclesROM){
        call(proc(&refsOf[x-1]));jump(beginOp);
    }else if(x<HIGH){outputByte(x);jump(output);}
    else if(splitText){
        if(x<LOW){clearreg(INV);literalA(op(81*(x-HIGH)+40,H));jump(lower);}
        else if(x<LOW+9){
            /* The final merge swaps 1 and 2 in the middle pair.
               The upper pair undergoes this swap twice. */
            int a=x-LOW,y=(3-a%3)%3+3*((3-a/3)%3);
            literalA(F-80+op(9*y+4,H)%81);jump(merge);
        }else{literalA(F-8+op(x-LOW-9,H)%9);jump(merge);}
    }else if(x<LOW){
        int y=0;
        for(int p=1;p<=9;p*=3)y+=p*((3-(x-HIGH)/p%3)%3);
        clearreg(INV);literalA(op(27*y+13,H));jump(lower);
    }else{literalA(F-26+op(x-LOW,H)%27);jump(merge);}
}
static void textCode(int startPC){
    int output=fresh(),lower=fresh(),merge=fresh(),stop=fresh();
    memset(refsOf,0,sizeof refsOf);
    if(wordMode)longest=pairLimit=0;
    if(lineTape)for(int k=0;k<2;k++)for(int j=0;j<2;j++)runStart[k][j]=fresh();
    if(phrasePlan>=RUNS){
        for(int i=1;i<=longest;i++)runLabel[i]=fresh();
        for(int i=1;i<=pairLimit;i++)pairLabel[i]=fresh();
    }
    readTree(upperRoot,output,lower,merge,stop);
    if(lowerRoot>=0){
        /* With 111 in the low trits of memory, crazy swaps 0 and 1.
           With 222 in the upper group of A it swaps 1 and 2. */
        mark(lower);crazy(INV);readTree(lowerRoot,output,lower,merge,stop);
        mark(merge);crazy(INV);
        if(splitText){
            int last=fresh();readTree(thirdRoot,output,lower,last,stop);
            mark(last);crazy(INV);
        }
    }
    if(phrasePlan>=RUNS){
        for(int i=pairLimit;i>0;i--){
            mark(pairLabel[i]);
            outputByte(pairX);io(1);outputByte(pairY);io(1);
        }
        if(pairLimit)jump(beginOp);
        if(fields){
            int again=fresh(),space=fresh();
            mark(runLabel[1]);w(CJ);w(P);io(1);
            carryTrit(2,again,space);
            mark(again);jump(beginOp);
            mark(space);
            int sep=fresh(),print=fresh();
            w(gates[FIRST]-1);add(REF,sep);
            literalA(10);jump(print);
            mark(sep);flag(FIRST);literalA(' ');mark(print);io(1);
        }else for(int i=longest;i>0;i--){
            mark(runLabel[i]);
            if(sharedWrite){w(CJ);w(P);}
            io(1);
        }
        jump(beginOp);
    }else if(fastROM&&!cyclesROM)textRules();else{mark(output);io(1);jump(beginOp);}
    if(lineTape)for(int k=0;k<2;k++){
        mark(runStart[k][1]);
        for(int j=k?COPY_RUN:SKIP_RUN;j;j--){
            if(j==1)mark(runStart[k][0]);
            io(0);if(k)io(1);
        }
        jump(beginOp);
    }
    mark(stop);
    /* Output normally toggles twice. Invert it once on entry to
       drain earlier replies silently. Reopen it at the separator. */
    if(sourceRow&&!secondCycles){
        int activate=fresh();
        if(columns>2)branch(1,beginOp);
        branch(0,activate);w(STOP-1);mark(activate);w(OUTPUT);if(lineTape)w(INPUT);jump(beginOp);
    }else if(cyclesROM||has[JMP]){
        int restart=startPC;
        if(cyclesROM){
            int loop=fresh();
            for(int i=0;i<bitsROM;i++){w(gates[24+i]-1);add(REF,loop);}
            w(STOP-1);mark(loop);restart+=tailROM;
        }
        power(H);crazy(PCREG);crazy(PCREG);literalA(op(restart,H));crazy(PCREG);
        for(int i=0,q=restart,r=startPC+nTape;i<(fastROM?romWidth-1:9);i++,q/=3,r/=3)if(q%3!=r%3){
            if(q%3)flag(COUNT+2*i+2-q%3);
            if(r%3)flag(COUNT+2*i+2-r%3);
        }
        jump(beginOp);
    }else w(STOP-1);
}

static int printMode,printPlan;
static int literalStream(void){
    return n>1&&has[OUT]==n-1&&(src[n-1].op==HALT||
        (src[n-1].op==JMP&&!pc[src[n-1].a]));
}
static void fourSymbols(void){
    /* Wider banks use the existing prefix tree. Reserve room for
       the longer initializer and move the native actions down. */
    int regs=!printMode&&nphys>5?nphys:5;
    static const int offsets[]={16137,18137,20137,22137,24137,23137,25000};
    int startPC=offsets[regs-5];
    int top=TOP-94*(regs-5);
    static const int plans[][2]={{54000,48},{54112,56},{54042,64},{53884,72},{53948,53},{53948,47},{54112,90},
                                 {54171,70},{54214,78}};
    if(printMode){
        top=plans[printPlan][0]-romMove+(packedNumbers?(golf?750:540):shortBook()?756:phrasePlan==PHRASES?500:phrasePlan==BIGRAMS?600:phrasePlan?1032:980*fastROM);
        startPC=top-3-nTape;
        /* Reuse one solved decoder for a range of bitmap sizes. */
        if(printMode==2&&!packedNumbers&&nTape<=10001)startPC=top-10003;
        /* Align the split decoder's tape on a five-trit boundary. */
        if(splitText&&startPC>69*243)startPC=69*243;
        if(startPC>45000)startPC=45000;
        if(shortBook()&&startPC/243!=(startPC+nTape)/243)
            startPC-=(startPC+nTape)%243+1;
        if(startPC<4000)full("literal stream too long");
        ends=ends4;
    }else if(regs==5)pack4(startPC);
    else{
        nTape=0;ends=ends4;
        radix=4;actions=2*regs+1;depth=actions>16?3:2;
        shortCodes=((1<<(2*depth))-actions)/3;
        for(int i=0;i<n;i++)actionCode(i==n-1?2*regs:src[i].a-90+regs*(src[i].op==READ));
        if(nTape>top-startPC-3)full("register stream too long");
    }
    if(mu){
        /* Two full glyph ranges for membership bits. Only the
           final digit needs a stop, so align it to a short range. */
        static const int range[]={66,89,92,95};
        ends=range;startPC=TABLE_PAGE-6-nTape;
        while(!valid(startPC+2+nTape,range[tape[nTape-1]]-1))startPC--;
        COMPARE=startPC;
    }
    fprintf(stderr,"ROM   %d data cells, %d before data\n",nTape,startPC);
    tooLarge=0;needPorts=1;probe=3;linear=fourWay=1;stage=2;records=ROM;
    STOP=LOW_END+SHIFT;EXIT=29200+SHIFT;ASW=94*318+64+SHIFT;
    BASE=mu?49000+muOffset:top+30;outputAt=startPC;
    firstReturn=peak=printMode==2?44:24+bitsROM;
    w(J);
    if(mu&&gateFloor)memcpy(gates,orderMU,NG*sizeof *gates);
    int enabled=packedNumbers?46:cyclesROM?30+2*((bitsROM+1)/2):phrasePlan==PHRASES&&!shortBook()?36:fastROM?30:46;
    romTop=romWidth=1;
    while(fastROM&&startPC/(3*romTop)!=(startPC+nTape)/(3*romTop)){romTop*=3;romWidth++;}
    if(fields)enabled=27;
    for(int i=0;i<enabled;i++){
        if(!mu||!gateFloor){
            int page=627-(46-enabled)/2-i/2;
            if(phrasePlan){
                /* Return gates can use the gaps on the pages of
                   the rotate, dispatch and selector ports. */
                if(i==FIRST)w(BASE-4);
                if((!fields&&i>=2&&i<COUNT)||(i>=COUNT+18&&i<24)){gates[i]=0;continue;}
                int t=i<2?i:i<24?i-3:i-4;
                if(fields&&i>=2&&i<COUNT){
                    gates[i]=94*(601+(i==2))+60+4*(i!=3)-romMove;
                    if(i==2)flag(i);
                    continue;
                }
                int bank=fields?30:enabled,left=t-(bank-8);
                page=615+(bank-30)/2-t/2;
                if(left>=0)page=left==0?604:left==1?602:601;
                int second=left<0?t%2:left!=2;
                gates[i]=94*page+60+4*second-romMove;
                if(sharedWrite&&i<2)continue;
                if((shortBook()||sharedWrite)&&i>=COUNT+2*(romWidth-1)&&i<COUNT+18)continue;
                if(i<COUNT||i>=COUNT+18||!((i-COUNT)%2))flag(i);
                continue;
            }
            if(packedNumbers&&!mu){
                /* Fill the gaps near the ports, skipping the common
                   jumps, selector bits, switch and selector exit. */
                page=616-i/2;
                if(page<=604)page-=2;
                if(page<=600)page-=2;
                if(page<=592)page--;
            }
            gates[i]=94*page+60+4*(i%2)-romMove;
        }
        if(packedNumbers&&(i<4||(i>=24&&i<40)))continue;
        if(cyclesROM&&i>=24&&i<24+bitsROM&&!((-(unsigned)cyclesROM>>(i-24))&1))continue;
        if(fastROM&&i>=COUNT&&i<COUNT+18&&((i-COUNT)%2))continue;
        if(i==FIRST)w(BASE-4);else flag(i);
    }
    gates[OB]=94*599+60-romMove;gates[TB]=94*599+64-romMove;
    if(mu){
        /* Include the two symbol bits in the return gate assignment.
           The six unused entries supply alternate addresses. */
        if(!gateFloor){
            gates[46]=gates[OB];gates[47]=gates[TB];
            for(int i=48;i<NG;i++)gates[i]=94*(604-(i-48)/2)+60+4*(i%2);
        }else {gates[OB]=gates[46];gates[TB]=gates[47];}
    }
    flag(OB);flag(TB);
    if(packedNumbers&&oddList)flag(24);
    prologue=ni;
    init[PCREG]=startPC;
    if(secondCycles){
        /* The nine carry gates start active. Borrow them before
           setting the initial tape address and user counters. */
        int more=fresh(),bits=0;
        while(1<<bits<sourceRow)bits++;
        for(int i=0;i<bits;i++)if((-(unsigned)sourceRow>>i)&1)flag(COUNT+2*i+1);
        mark(more);io(0);
        for(int i=0;i<bits;i++){
            w(gates[COUNT+2*i+1]-1);add(REF,more);
        }
    }
    for(int i=0,q=startPC;i<(fastROM?romWidth-1:9);i++,q/=3)if(q%3){
        flag(COUNT+2*i+2-q%3);
        if(phrasePlan&&q%3==2)flag(COUNT+2*i+1);
    }
    beginOp=fresh();symbolRead=fresh();
    int selection=(55885-romMove+242)/243*243;
    if(sourceRow){
        if(!secondCycles)for(int i=1;i<=sourceRow;i++){
            io(0);
            if(priorRow&&(i==sourceRow||i==priorRow))crazy(126);
        }
        if(normalize)fixedWord(H%243);
        fixedWord(pickA);
        int start=fresh(),again=fresh();
        jump(start);
        mark(again);if(pickStep==2)w(J);w(J-94-3);w(EMPTY);
        mark(start);fixedWord(op(F,selection)+pickB);jump(again);
        starts[0]=beginOp;
        if(columns>2){mark(starts[2]=fresh());flag(1);}
        mark(starts[1]=fresh());
        if(secondCycles){
            unsigned delta=-(unsigned)cyclesROM^-(unsigned)secondCycles;
            for(int i=0;i<bitsROM;i++)if(delta>>i&1)flag(24+i);
        }else{flag(0);w(OUTPUT);if(lineTape)w(INPUT);}
    }
    if(printMode){
        mark(beginOp);
        if(packedNumbers)bitmapCode();else if(printMode==2)numberCode();else textCode(startPC);
    }else{
        for(int i=0;i<=2*regs;i++)opLabel[i]=fresh();
        mark(beginOp);
        if(regs==5){
            int esc=fresh(),out=fresh(),join=fresh();
            call(symbolRead);
            branch(OB,esc);branch(TB,join);jump(opLabel[0]);
            mark(esc);branch(TB,out);jump(opLabel[1]);
            radix=4;shortCodes=0;depth=2;actions=10;
            mark(join);trie(1,2);mark(out);trie(1,6);
            esc=fresh();mark(opLabel[9]);call(symbolRead);branch(OB,esc);jump(opLabel[10]);
            mark(esc);
        }else{trie(0,0);mark(opLabel[2*regs]);}
        w(STOP-1);
        int input=fresh(),emitByte=fresh();
        for(int i=0;i<2*regs;i++){
            int a=90+i%regs;
            mark(opLabel[i+(regs==5&&i>=9)]);
            if(i<regs){get(a);jump(emitByte);}
            else{clearreg(a);call(input);crazy(a);jump(beginOp);}
        }
        mark(emitByte);io(1);jump(beginOp);
        begin(input);clearreg(INV);io(0);crazy(INV);end();
    }
    for(int i=0;i<128;i++)if(rd[i]){
        begin(rd[i]);power(F);crazy(i);power(F);crazy(i);end();
    }
    for(int i=0;i<128;i++)if(clear[i]){
        begin(clear[i]);power(H);crazy(i);crazy(i);end();
    }
    for(int i=0;i<128;i++)if(reg[i]){
        begin(reg[i]);w(P-1);w(i==126&&priorRow?F:H);w(P);end();
    }
    controlEnd();
    dense=1;blockTarget=regs==6||regs==8?56:48;groupLimit=0;extraGap=3;
    if(printMode)blockTarget=plans[printPlan][1];
    if(packedNumbers||phrasePlan)extraGap=0;
    if(shortBook())blockTarget=86+7*(printPlan%4);
    if(phrasePlan==BIGRAMS)blockTarget=67+7*(printPlan%4);
    if(phrasePlan==RUNS&&printPlan<6&&(plainRuns||mixedRuns))blockTarget=(plainRuns?59:61)+7*(printPlan%4);
    linkMB();
    fprintf(stderr,"ROM   %d words peak %d\n",pos-BASE,peak);
    if(tooLarge||peak>enabled||pos>(packedNumbers?gates[44]:LOW_END+SHIFT)-6)full("byte stream decoder too large");
    if(sourceRow){
        int t=J-94,lo=MEM,hi=0;
        cell(t-3,code(t-3,'o'));cell(t-2,code(t-2,'o'));gate(t,'j');
        for(int i=0;i<pickN;i++){
            int q=selection+pickOffset[i]+1;
            if(q+5>=gates[OB])full("table overflow");
            if(q<lo)lo=q;
            if(pickStep==3)cell(q++,J);
            cell(q,J-1);cell(q+1,addr[starts[i]]-1);
            if(q+2>hi)hi=q+2;
        }
        for(int i=lo;i<hi;i++)if(!mem[i])mem[i]=EMPTY;
        block(lo,hi);avoidLow=lo-5;avoidHigh=hi+1;
    }
    for(int i=0;i<enabled;i++)if(gates[i])gate(gates[i],'j');
    gate(gates[OB],'j');gate(gates[TB],'j');
    gate(J,'j');gate(CJ,'j');gate(P,'p');gate(R,'*');gate(INPUT,'/');gate(OUTPUT,'<');
    cell(STOP-1,code(STOP-1,'o'));cell(STOP,code(STOP,'v'));
    cell(ASW-5,code(ASW-5,'o'));cell(ASW,code(ASW,'j'));
    cell(ASW+3,code(ASW+3,'j'));cell(ASW+4,code(ASW+4,'i'));
    pad(ASW-4,ASW+3);block(ASW-5,ASW+5);
    cell(EXIT-1,code(EXIT-1,'o'));cell(EXIT,code(EXIT,'j'));
    pad(EXIT+1,EXIT+4);cell(EXIT+4,code(EXIT+4,'i'));block(EXIT-1,EXIT+5);
    for(int i=0;i<4;i++){
        int q=outlet[i]+SHIFT;
        cell(q,EXIT);for(int j=1;j<=3;j++)cell(q+j,EMPTY);
        cell(q+4,J);cell(q+5,J-1);cell(q+6,addr[callers[i]]-1);block(q,q+7);
    }
    if(mu){
        muStart();
        unsigned char *save=image;image=muImage;
        writeTrits(startPC+3);image=save;
    }else if(!start())full("register stream loader full");
    else if(sharedWrite)mbSize=gates[COUNT+1]+2;
}

/* Move the complete reader, tape and return gates in whole cipher
   periods. The one-use initializer grows from the other end. Try
   tight placements first and leave more space after a failed fit. */
static int compactReader(int limit){
    int data=printMode==2&&!packedNumbers&&nTape<10000?10000:nTape;
    int boot=packedNumbers?(shortK?9200:tenK?10600:10000):fastROM?(cyclesROM?7700:6800)+(rules>6?(rules-6)*230:0):printMode==2?16500:10300;
    int wide=phrasePlan==PHRASES&&rules>24&&rules<38;
    if(phrasePlan==PHRASES)boot=shortBook()?14400:wide?11200:10200;
    else if(phrasePlan==RUNS)boot=fields?8020:plainRuns?6200:mixedRuns?6575:6650;
    else if(phrasePlan==BIGRAMS)boot=9450;
    else if(phrasePlan)boot=5990;
    if(secondCycles)boot=9300;
    if(lineTape)boot=9000;
    if(!golf&&packedNumbers)boot=19000;
    volatile int space=(54000-data-boot)/94;
    if(!fastROM&&space>282)space=282;
    /* A long tape of individual symbols can start one period
       earlier if we combine adjacent initialization blocks. */
    volatile int stagger=phrasePlan==RUNS&&!sourceRow&&plainRuns&&!mixedRuns&&longest==1&&nTape>=6000;
    volatile int count=phrasePlan==PHRASES?22:phrasePlan?36:priorRow?32:18;
    volatile int step=shortBook()||(phrasePlan==RUNS&&mixedRuns)?1:phrasePlan==PHRASES&&!wide?3:
             phrasePlan?2:packedNumbers||priorRow?1:fastROM?4:5;
    /* A flat alphabet can share the jump and the output continuation.
       With no input selector the last two gates are unused. Try to fit
       the stream, decoder and gates entirely below the ninth-trit carry. */
    enum { EDGE=(614*94+66-19683+93)/94 };
    volatile int small=golf&&!sourceRow&&phrasePlan==RUNS&&!wordMode&&longest==1&&
        (614-EDGE)*94+66<limit&&data+boot<=55246-EDGE*94;
    volatile int layout=0;
    for(volatile int trial=0;trial<count*(1+stagger);trial++){
        int i=trial/(1+stagger),extra=stagger&&trial%2;
        int periods=space-(fields?trial/6:i*step+extra);
        if(small&&periods<=EDGE&&layout<2){
            sharedWrite=1;periods=EDGE;printPlan=7+layout++;trial--;
        }else{
            if(periods<1||59004-(periods+(phrasePlan?12:packedNumbers?11:8*fastROM))*94>=limit)break;
            printPlan=fields?trial%6:extra?6:phrasePlan?(periods+i*3)%6:packedNumbers||priorRow?periods%6:fastROM?(periods+i)%6:(i*5+1)%6;
        }
        romMove=periods*94;romSearch=fastROM||i%3!=2;
        SHIFT-=romMove;moveGates(romMove);resetMB();retry=1;
        volatile int ok=0;
        if(!setjmp(overflow)){fourSymbols();ok=1;}
        moveGates(-romMove);SHIFT+=romMove;romMove=retry=sharedWrite=0;
        if(ok&&mbSize<limit)return 1;
    }
    return 0;
}
static int dictionary(int limit){
    static unsigned char best[MEM];
    volatile int size=limit;
    if(golf&&sourceRow&&n>=3000&&inputs->pos>=n){
        phrasePlan=RUNS;lineTape=wordMode=retry=1;plainRuns=mixedRuns=0;
        if(!setjmp(overflow)&&lineReplies()&&compactReader(size))
            memcpy(best,image,size=mbSize);
        lineTape=wordMode=fastROM=0;
    }
    if(golf&&sourceRow&&n>=3000){
        fields=retry=1;phrasePlan=RUNS;fastROM=0;
        if(!setjmp(overflow)&&runTape()&&compactReader(size))
            memcpy(best,image,size=mbSize);
        fields=0;
    }
    for(phrasePlan=PAIRS;phrasePlan<=BIGRAMS;phrasePlan++){
        retry=1;fastROM=0;
        if(setjmp(overflow))continue;
        if(!(phrasePlan>=RUNS?runTape():pairTape()))continue;
        if(compactReader(size))memcpy(best,image,size=mbSize);
    }
    if(!sourceRow&&size>11500&&size<n){
        phrasePlan=RUNS;wordMode=1;retry=1;plainRuns=mixedRuns=0;
        if(!setjmp(overflow)&&phraseTapeMB()&&compactReader(size))
            memcpy(best,image,size=mbSize);
        wordMode=0;
    }
    phrasePlan=retry=fastROM=0;
    if(size>=limit)return 0;
    memcpy(image,best,mbSize=size);return 1;
}
/* When only the repetition count depends on a late input byte,
   reuse the carry gates to skip the common prefix. Store one period
   and toggle only the counter bits that differ on the second path. */
static int repeatReplies(int limit){
    int row=sourceRow,q=0,count=n;
    while(src[q].a!=DONE)q++;
    if(!q||count<=q+2||(count-2)%q)return 0;
    for(int j=q+1;j<count-1;j++)if(src[j].a!=src[(j-q-1)%q].a)return 0;
    retry=1;sourceRow=0;n=q+1;
    if(setjmp(overflow)||!cyclicTape()||tailROM)return 0;
    secondCycles=cyclesROM*((count-2)/q-1);
    while((1<<bitsROM)<secondCycles)bitsROM++;
    n=count;sourceRow=row;
    return bitsROM<=10&&compactReader(limit);
}
/* This is the last candidate for the last target. Reuse the
   prefix selector and never allow a match across two replies. */
static int packedReplies(int limit){
    if(!inputs||columns>3||columns<2||firstOpen)return 0;
    int x[8];pickN=columns;
    /* Some alternatives share each single byte. Fold a pair of rows
       into one selector. Clear high trits before a byte or EOF lookup. */
    priorRow=0;
    for(int pass=0;pass<=(columns==2?3:2)&&!sourceRow;pass++){
        normalize=pass!=0;
        for(int row=pass==3?17:1;!sourceRow&&row<=(pass==3?512:16)&&row<=inputs->pos;row++){
            for(int j=pass==2;j<(pass==2?row:1);j++){
                int i=0;
                for(;i<columns;i++){
                    int v=inputAt(row,i);
                    if(v<0||(!pass&&v>242))break;
                    if(j){
                        int a=inputAt(j,i);
                        if(a<0)break;
                        v=op(v,op(a,F));
                    }
                    x[i]=pass?op(v,H%243)%243:v;
                    int k=0;
                    while(k<i&&x[k]!=x[i])k++;
                    if(k<i)break;
                }
                if(i==columns&&splitOffsets(x,row)){sourceRow=row;priorRow=j;break;}
            }
        }
    }
    if(!sourceRow)return 0;
    Ins *orig=src,*v=allocate(MEM,sizeof *v);
    int count=0,len=n;
    unsigned char out[MEM];
    for(int j=0;j<columns;j++){
        int size=simulate(j,-1,out,20000000);
        if(size<0||count+size+1>=MEM){free(v);sourceRow=0;return 0;}
        for(int i=0;i<size;i++)v[count++].a=out[i];
        v[count++].a=DONE;
    }
    src=v;n=count;printMode=1;ptrTest=isHeap=needCmp=folding=pooled=splitText=0;
    int ok=sourceRow>16?repeatReplies(limit):dictionary(limit);
    secondCycles=cyclesROM=tailROM=bitsROM=0;
    src=orig;n=len;retry=sourceRow=fastROM=0;free(v);
    return ok;
}
static int bitmapChosen;
static int bitmapReader(int limit){
    needCmp=folding=pooled=splitText=0;
    printMode=2;fastROM=packedNumbers=1;
    int ok=compactReader(limit);
    packedNumbers=fastROM=0;
    return ok;
}
static void compareReader(int directIO){
    if(bitmapChosen||mbSize<13000||J!=94*603+60||firstOpen)return;
    static unsigned char saved[MEM];
    volatile int bytes=mbSize;
    memcpy(saved,image,bytes);
    if(literalStream()&&!has[JMP]){
        needCmp=folding=pooled=splitText=0;
        if(bytes>14000&&bitmap()&&bitmapReader(bytes))return;
        printMode=numberTape()?2:1;
        retry=1;
        if(bytes>=32000&&!setjmp(overflow)){
            if(printMode==1){memset(book,0,sizeof book);textTape();}
            if(compactReader(bytes))memcpy(saved,image,bytes=mbSize);
        }
        retry=1;
        if(printMode==1&&!setjmp(overflow)&&cyclicTape()&&compactReader(bytes))
            memcpy(saved,image,bytes=mbSize);
        cyclesROM=bitsROM=fastROM=0;retry=1;
        if(printMode==1&&dictionary(bytes))return;
    }else if(directIO&&packedReplies(bytes))return;
    fastROM=retry=0;memcpy(image,saved,mbSize=bytes);
}
/* Keep all prior layouts ahead of this fallback. A different block
   size also changes the legal glyphs at difficult loader columns. */
static void printMB(void){
    needCmp=folding=pooled=retry=0;
    if(!golf&&n>9000&&!has[JMP]&&bitmap()){
        printMode=2;fastROM=packedNumbers=1;
        int ok=compactReader(MEM);
        fastROM=packedNumbers=0;
        if(ok)return;
    }
    printMode=!has[JMP]&&numberTape()?2:1;
    for(splitText=0;splitText<=(printMode==1);splitText++){
        if(printMode==1){
            retry=1;
            if(setjmp(overflow))continue;
            if(splitText)memset(book,0,sizeof book);
            textTape();
            if(!golf&&!has[JMP]&&n>9000&&nTape>=16000&&compactReader(MEM))return;
        }
        retry=1;
        for(volatile int i=0;i<6;i++){
            printPlan=splitText?(i+4)%6:printMode==2||nTape<22000?i^1:i;
            resetMB();
            if(setjmp(overflow))continue;
            fourSymbols();retry=0;return;
        }
        retry=0;
    }
    /* The literal tape itself can overflow before linking. Try
       repeated symbols and shared phrases on the original text. */
    splitText=retry=0;
    if(printMode==1&&!has[JMP]&&dictionary(MEM))return;
    error("%s",failure);
}

/* Address-specific choices. Count cells to halt for each register
   assignment and the current position modulo 94. A bare 6 reads into
   the first register. A 5 prefixes a read, 55 skips, 56 halts. */
enum { WIDTH=94, CHUNK=256, INF=60000 };
typedef unsigned short Costs[PERMS][WIDTH+2];
static int ok[WIDTH+2][7];
static int cheaper(int a,int b){return a<b?a:b;}
static void rowCost(Costs dest,Costs next,Ins u,int live){
    int r=u.a-90;
    for(int k=0;k<PERMS;k++){
        unsigned short *v=dest[k];
        if(u.op==HALT){
            for(int j=0;j<WIDTH;j++)v[j]=ok[j+1][6]?2:INF;
        }else if(u.op==WRITE){
            int a=phys[k][r];
            for(int j=0;j<WIDTH;j++)v[j]=ok[j][a]?cheaper(INF,next[k][j+1]+1):INF;
        }else{
            for(int j=0;j<WIDTH;j++)v[j]=INF;
            for(int b=0;b<5;b++)if(!(live>>b&1)){
                int q=exch[k][r][b],a=phys[k][b];
                for(int j=0;j<WIDTH;j++){
                    if(ok[j+1][a])v[j]=cheaper(v[j],next[q][j+2]+2);
                    if(!a&&ok[j][6])v[j]=cheaper(v[j],next[q][j+1]+1);
                }
            }
        }
        for(int p=0;p<2;p++){
            v[94]=v[0];v[95]=v[1];
            for(int j=93;j>=0;j--)v[j]=cheaper(v[j],v[j+2]+2);
            if(v[0]==v[94]&&v[1]==v[95])break;
        }
        v[94]=v[0];v[95]=v[1];
    }
}
static int flipLive(int live,Ins u){
    if(u.op==HALT)return 0;
    int b=1<<(u.a-90);
    return u.op==WRITE?live|b:live&~b;
}
static void permutations(void){
    int rank[3125],weight[5]={1,5,25,125,625},num=0;
    for(int q=0;q<3125;q++){
        int used=0;
        for(int i=0;i<5;i++)used|=1<<(q/weight[i]%5);
        if(used!=31)continue;
        rank[q]=num;
        for(int i=0;i<5;i++)phys[num][i]=q/weight[i]%5;
        num++;
    }
    for(int k=0;k<num;k++){
        int key=0;for(int a=0;a<5;a++)key+=phys[k][a]*weight[a];
        for(int r=0;r<5;r++)for(int b=0;b<5;b++)
            exch[k][r][b]=rank[key+(phys[k][b]-phys[k][r])*(weight[r]-weight[b])];
    }
}
/* The 94 classes apply to the glyph itself. They were chosen to
   maximize coverage of the five writes, with 5 legal at every offset.
   A pair of escapes advances two cells without doing I/O. */
static const char alphabet[]=
    "52304065230405021010313141062315153434525243451"
    "52304025210405123010623161036315652234515243452";
static const int returns7[]={82,83,45,93,79,92,90};
static int choiceAddr[7];
/* Store suffix costs at chunk boundaries. Recompute just one chunk
   at a time to recover the path without keeping n full matrices. */
static void pack7(int lo,int hi){
    if(n>hi-lo)full("register stream too long");
    for(int j=0;j<WIDTH+2;j++){
        for(int x=33;x<=126;x++)if(valid(j,x))ok[j][alphabet[x-33]-'0']=x;
        assert(ok[j][5]);
    }
    int *live=allocate(n,sizeof *live);
    Costs *v=allocate(CHUNK+1,sizeof *v),*saved=allocate(n/CHUNK+2,sizeof *saved);
    for(int i=n-1;i>=0;i--){
        live[i]=flipLive(i==n-1?0:live[i+1],src[i]);
        rowCost(v[i&1],v[1-(i&1)],src[i],live[i]);
        if(i%CHUNK==0)memcpy(saved[i/CHUNK],v[i&1],sizeof *v);
    }
    int k=0,p=0;
    if(v[0][0][lo%94]>hi-lo){
        free(live);free(v);free(saved);full("register stream too long");
    }
    for(int i=0;i<n;i++){
        int a=i%CHUNK;
        if(!a){
            memcpy(v[CHUNK],saved[i/CHUNK+1],sizeof *v);
            for(int b=CHUNK-1;b>=0;b--)if(i+b<n)rowCost(v[b],v[b+1],src[i+b],live[i+b]);
        }
        int j=(lo+p)%94,r=src[i].a-90;
        unsigned short *s=v[a][k];
        while(s[j]==s[j+2]+2){tape[p++]=ok[j][5];tape[p++]=ok[j+1][5];j=(lo+p)%94;}
        if(src[i].op==HALT){tape[p++]=ok[j][5];tape[p++]=ok[j+1][6];}
        else if(src[i].op==WRITE)tape[p++]=ok[j][phys[k][r]];
        else{
            int b=0;
            for(;b<5;b++)if(!(live[i]>>b&1)){
                int q=exch[k][r][b],x=phys[k][b];
                if(!x&&ok[j][6]&&s[j]==1+v[a+1][q][j+1])tape[p++]=ok[j][6];
                else if(ok[j+1][x]&&s[j]==2+v[a+1][q][j+2]){tape[p++]=ok[j][5];tape[p++]=ok[j+1][x];}
                else continue;
                k=q;break;
            }
            assert(b<5);
        }
    }
    nTape=p;assert(nTape==saved[0][0][lo%94]);
    fprintf(stderr,"ROM   %d data cells, seven symbols\n",nTape);
    free(live);free(v);free(saved);
}

/* Each data lookup runs three j operations. The first selects
   the program counter, the next indexes the low table with the
   glyph, and the last transfers D to the chosen native action. */
static void sevenSymbols(void){
    enum {origin=56932,beginData=10008};
    pack7(beginData,origin-4);
    seven=1;tooLarge=0;
    J=94*626+60;CJ=J+4;P=94*626+82;R=94*613+59;
    INPUT=94*626+43;OUTPUT=94*626+25;
    int startPC=beginData-4;
    needPorts=1;probe=3;linear=fourWay=1;stage=2;records=ROM;
    BASE=origin;firstReturn=peak=30;blockTarget=72;extraGap=3;dense=1;groupLimit=0;
    STOP=58946; ASW=625*94+60;outputAt=beginData-4;
    w(J);
    for(int i=0;i<32;i++)gates[i]=94*(627-i/2)+60+4*(i%2)-romMove;
    gates[5]=gates[1];
    int set[32]={0};
    for(int i=0,q=startPC;i<9;i++,q/=3)if(q%3)set[COUNT+2*i+2-q%3]=1;
    for(int i=0;i<32;i++){
        if(set[i])continue;
        if(i==FIRST)w(BASE-4);else if(!i||(i>=5&&i<=27)||i>=29)flag(i);
    }
    prologue=ni;
    init[PCREG]=startPC;

    int inc=fresh(),read=fresh(),mask=fresh(),again=fresh(),label[7];
    jump(read);
    /* Enter the selected register at its mutable operand. A write
       visits the operand twice with F. A read clears it in two
       visits and stores the input on the third. Gate 23 selects
       the second visit, gate 29 the third. Only later visits
       need the one-hot routing flags in gates 24 through 27. */
    int after=fresh(),second=fresh(),clear=fresh(),store=fresh(),route=fresh(),value[5];
    mark(label[5]=fresh());branch(0,inc);flag(0);jump(inc);
    mark(label[6]=fresh());branch(0,again);flag(0);power(H);
    for(int i=0;i<5;i++){
        mark(label[i]=fresh());if(i<4)flag(24+i);
        mark(value[i]=fresh());w(P-1);w(H);w(P);
        if(i<4)jump(after);
    }
    mark(after);branch(23,second);branch(29,inc);flag(23);branch(0,clear);
    power(F);jump(route);
    mark(clear);flag(0);
    for(int i=0;i<4;i++)branch(24+i,label[i]);
    jump(label[4]);
    mark(second);branch(0,store);io(1);jump(inc);
    mark(store);power(H);crazy(INV);crazy(INV);io(0);crazy(INV);flag(29);
    mark(route);
    for(int i=0;i<4;i++)branch(24+i,value[i]);
    jump(value[4]);
    mark(again);w(STOP-1);
    begin(pcell(INV));w(P-1);w(H);w(P);end();
    mark(inc);
    /* Restore two period-two jumps and a period-nine jump. */
    w(ASW);for(int j=0;j<11;j++)w(EMPTY);
    for(int i=0;i<7;i++){w(ASW+8);w(EMPTY);w(EMPTY);w(EMPTY);}
    power(F);crazy(PCREG);power(H);
    for(int i=0,p=1;i<10;i++,p*=3){
        int next=fresh(),second=fresh(),here=fresh();
        if(i<9){
            branch(COUNT+2*i,next);branch(COUNT+2*i+1,second);
            flag(COUNT+2*i+1);jump(here);mark(second);flag(COUNT+2*i);
        }
        mark(here);if(i)fixedWord(2*p);fixedWord(F-2*p-(p-1)/2);if(i<9)jump(mask);
        mark(next);
    }
    mark(mask);crazy(PCREG);
    mark(read);
    int choose=fresh(),fetch=fresh();
    branch(0,choose);power(F);jump(fetch);
    mark(choose);flag(0);power(H);
    mark(fetch);w(ASW-5);w(EMPTY);w(EMPTY);
    pinned[pcell(PCREG)]=1;begin(pcell(PCREG));w(P-1);w(init[PCREG]);w(P);end();
    linkMB();
    if(tooLarge||pos>gates[31]-5||peak>32||nb!=6)full("stream decoder overflow");
    cell(ASW-5,code(ASW-5,'o'));cell(ASW,code(ASW,'j'));
    cell(ASW+4,code(ASW+4,'j'));cell(ASW+8,code(ASW+8,'j'));cell(ASW+12,code(ASW+12,'i'));
    pad(ASW-4,ASW+12);block(ASW-8,ASW+13);
    for(int i=0;i<7;i++)choiceAddr[i]=addr[label[i]];
    for(int i=0;i<nb;i++){
        int x=blocks[i].first,k=alphabet[returns7[i]-37]-'0';
        mem[x]=J;mem[x+1]=J-1;mem[x+2]=choiceAddr[k]-1;
    }
    for(int i=0;i<32;i++)if(!i||(i>=5&&i<=27)||i>=29)gate(gates[i],'j');
    gate(J,'j');gate(CJ,'j');gate(P,'p');gate(R,'*');gate(INPUT,'/');gate(OUTPUT,'<');
    cell(STOP-1,code(STOP-1,'o'));cell(STOP,code(STOP,'v'));
    if(!start())full("register stream loader full");
}
