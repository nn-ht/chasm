/* Copyright (C) 2026 Nunziante Immediata. GNU GPL version 3 only. */
/* Independent instruction counter for the source images produced by chasm.
   Usage: machine dis|mb|spec|mu file  <input >output 2>steps */
#include <stdio.h>
#include <string.h>
#include <stdlib.h>

enum { N = 59049 };
/* Count a permanent sign trit in both precision settings. */
#ifdef LARGE
#ifndef __SIZEOF_INT128__
#error "make scale needs a compiler with 128-bit integers"
#endif
typedef __uint128_t Word;
#else
typedef unsigned long long Word;
#endif
enum { DIGITS=sizeof(Word)>8?78:38 };
static Word *m,pow3[DIGITS+1];
static const char decode[94] = {
    [4]='^', [5]='{', [23]='}', [39]='>', [40]='*', [62]='|', [68]='_', [81]='!'
};
#include "../cipher.h"

static int compute(int mb, int a, int b) {
    static const int table[3][3] = {{1,0,0},{1,0,2},{2,2,1}};
    int result = 0;
    for (int p = 1; p < N; p *= 3) {
        result += p * (mb ? table[b%3][a%3] : (a%3 + 3 - b%3) % 3);
        a /= 3;
        b /= 3;
    }
    return result;
}

static int graphic(int value) {
    return value >= 33 && value <= 126;
}

static void fail(const char *message, long long pos) {
    fprintf(stderr, "%s at %lld\n", message, pos);
    exit(2);
}

/* The six-cell fill is implicit. Only a write materializes a cell. */
#ifdef LARGE
enum { HASH = 1<<23 };
#else
enum { HASH = 1<<20 };
#endif
static Word key[HASH],value[HASH],fill[6];
static int cells;
static Word *remote(Word address,int write){
    /* Mix the high page trits before probing contiguous runs. */
    unsigned long long x=address^(address>>32);
    unsigned int h=(x*11400714819323198485ULL>>32)%HASH;
    while(key[h]&&key[h]!=address)h=(h+1)%HASH;
    if(!key[h]){
        if(!write)return &fill[address%6];
        if(++cells>=HASH)fail("test memory exhausted",cells);
        key[h]=address;value[h]=fill[address%6];
    }
    return value+h;
}
static Word wideOp(Word a,Word b){
    Word result=compute(1,a%N,b%N),place=N;
    a/=N;b/=N;
    if(!b||b==pow3[DIGITS-10]/2){
        if(!a)
            return result+N*(pow3[DIGITS-10]/2);
        if(a==pow3[DIGITS-10]/2)return result;
    }
    for(int k=10;k<DIGITS;k++,place*=3,a/=3,b/=3)
        result+=place*(compute(1,a%3,b%3)%3);
    return result;
}
int main(int argc, char **argv) {
    if (argc != 3) return 1;
    int mb = strcmp(argv[1], "dis") != 0;
    int spec = !strcmp(argv[1], "spec");
    int mu = !strcmp(argv[1],"mu");
    int width = getenv("MU_WIDTH")?atoi(getenv("MU_WIDTH")):10;
    if(mu&&(width<10||width>37))return 1;
    pow3[0]=1;for(int k=1;k<=DIGITS;k++)pow3[k]=pow3[k-1]*3;
    if (mb && !spec && !mu && strcmp(argv[1], "mb")) return 1;
    FILE *f = fopen(argv[2], "rb");
    if (!f) { perror(argv[2]); return 1; }
    if(fseek(f,0,SEEK_END))return 1;
    long size=ftell(f);
    if(size<0||size>1073741824)return 1;
    rewind(f);
    int limit=mu&&size>N?size:N;
    unsigned char *stream=calloc(limit,1);
    m=calloc(N,sizeof *m);
    if(!m||!stream)return 1;
    int i = 0, x;
    while ((x = fgetc(f)) != EOF) {
        if (x == ' ' || (x >= '\t' && x <= '\r')) continue;
        if (i == limit || !graphic(x) ||
            (mb ? !decode[(x+i)%94] : !strchr("!{}|^>_*", x)))
            fail("illegal source byte", i);
        if(i<N)m[i]=x;
        stream[i++] = x;
    }
    if (ferror(f) || fclose(f)) return 1;
    if (mu) limit = i > N ? i : N;
    if (mb && i < 2) fail("short source", i);
    if (mb&&!mu) for (; i < N; i++) m[i] = compute(1, m[i-1], m[i-2]);

    if(mu){
        Word last=stream[i-1],prev=stream[i-2];
        for(int j=i;j<i+18;j++){
            Word x=wideOp(last,prev);fill[j%6]=x;prev=last;last=x;
            if(j<N)m[j]=x;
        }
        /* Local and remote addresses have the same repeating tail. */
        for(int j=i+18;j<N;j++)m[j]=fill[j%6];
    }
    Word a=0,c=0,d=0;
    int maximum=0,jumpOnly=getenv("MU_JUMP_ONLY")!=NULL;
    long long budget = getenv("CHASM_LONG") ? 10000000000LL : 1000000000;
    for (long long steps = 1; steps <= budget; steps++) {
        if(c>=(Word)limit||(!mu&&d>=(Word)limit))fail("outside test memory",steps);
        Word glyph=c<N?m[c]:stream[c]?stream[c]:*remote(c,0);
        if (mb && (glyph>126||!graphic((int)glyph))) fail("invalid fetch", c);
        int op = mb ? decode[(glyph+(unsigned)c)%94] : (int)m[c];
        if (spec && (op == '{' || op == '}')) op = op == '{' ? '}' : '{';
        Word temp=0,*data;
        if(d<N)data=m+d;
        else if(d<(Word)limit&&stream[d]){
            /* A write promotes the source glyph to a full word. A zero
               in the byte stream redirects later accesses to that word. */
            if(op=='>'||op=='|'){
                data=remote(d,1);*data=stream[d];stream[d]=0;
            }else {temp=stream[d];data=&temp;}
        }else data=remote(d,op=='>'||op=='|');
        switch (op) {
        case '^': c = (*data); break;
        case '*': d = (*data); break;
        case '>':
            if(mu){
                if(width>DIGITS-1&&(*data)%3!=(*data)/pow3[DIGITS-1])
                    fail("rotation beyond test precision",steps);
                Word w=pow3[width>DIGITS-1?DIGITS-1:width];
                (*data)=a=(*data)/w*w+(*data)%w/3+(*data)%3*(w/3);
                break;
            }
            (*data) = a = (*data) / 3 + ((*data) % 3) * (N/3); break;
        case '|': (*data) = a = mu?wideOp(a,(*data)):(Word)compute(mb, a, (*data)); break;
        case '}': x=getchar();
            if(mu)a=x==EOF?pow3[DIGITS]-1:x==10?pow3[DIGITS]-2:(Word)x;
            else a=x==EOF?N-1:x;
            break;
        case '{':
            if(mu&&a==pow3[DIGITS]-2){putchar(10);break;}
            if ((mu||spec) && a > 255) fail("tree output exceeds a byte", c);
            if (mb || a != N-1) { putchar(a & 255); break; }
            /* fall through */
        case '!':
            if(mu&&getenv("MU_STATS"))fprintf(stderr,"%d remote cells, W=%d, ",cells,width);
            fprintf(stderr, "%lld\n", steps);
            free(stream);free(m);return 0;
        }
        if (mb) {
            if(c>=(Word)limit)fail("invalid encryption",steps);
            Word *cell=c<N?m+c:stream[c]?NULL:remote(c,0);
            Word b=cell?*cell:stream[c];
            if(b>126||!graphic((int)b))fail("invalid encryption",c);
            if(cell)*cell=Y[b-33];else stream[c]=Y[b-33];
        }
        if(mu){
            c++;d++;
            if((!jumpOnly||op=='*')&&d>=pow3[maximum]){
                Word prefix=d/pow3[DIGITS-1];
                while(maximum<DIGITS-1&&d/pow3[maximum]!=prefix*(pow3[DIGITS-maximum]/2))
                    maximum++;
                if(width<2*maximum)width=2*maximum;
            }
            continue;
        }
        c = (c+1) % N;
        d = (d+1) % N;
    }
    fail("instruction budget exceeded", c);
    return 2;
}
