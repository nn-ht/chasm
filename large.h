/* Copyright (C) 2026 Nunziante Immediata. GNU GPL version 3 only. */
/* Extended Unshackled link. The prologue and machine gates stay low.
   The rest of the thread lives on sparse pages reached through D.
   A page boundary is crossed by a normal absolute jump. */
/* Share repeated native instruction sequences. Leave the first
   occurrence inline. At the second, emit the procedure in place.
   Branch targets and one-shot literal rotations stay at the caller. */
static void share(int lo){
    int len=ni-lo;
    if(len<3||(len==3&&more[lo].kind!=CALL))return;
    unsigned h=0;
    for(int j=lo;j<ni;j++){
        Item t=more[j];
        if(t.kind!=CALL&&t.kind!=DATA&&t.kind!=WORD)return;
        h=31*h+8u*t.x+t.kind;
    }
    h=(h^(h>>16))%MAX;
    if(!head[h]){head[h]=lo;lengths[h]=len;return;}
    if(len!=lengths[h]||memcmp(more+lo,more+head[h],len*sizeof *more))return;
    if(!alias[h]){
        if(id>=MAX/2)return; /* Reserve room for runtime routines. */
        int skip=local();
        ni=lo;jump(skip);begin(proc(alias+h));
        for(int j=head[h];j<head[h]+len;j++)add(more[j].kind,more[j].x);
        end();mark(skip);
    }else{
        while(ni>lo)if(more[--ni].kind==CALL)fn[more[ni].x].calls--;
    }
    call(alias[h]);
}
static void farWord(int x){
    assert(pos%MEM||x==EMPTY);
    if(pos-FAR>=farCap){
        if(farCap>=512*MEM)error("Unshackled page index overflow");
        farCap=farCap?2*farCap:MEM;
        thread=realloc(thread,(size_t)farCap*sizeof *thread);
        if(!thread)error("out of memory");
    }
    thread[pos++-FAR]=x;
}
/* Call k sets the corresponding binary digits. Its landing site
   hosts the tests below its lowest set bit. A taken branch clears
   that bit, so a return consumes exactly one test per digit. */
static void linkLarge(void){
    int *where=allocate((size_t)farID+ni+1,sizeof *where);
    int end=farID;
    for(int i=1;i<=id;i++)if(fn[i].calls){
        level(i);fn[i].leaf=where+end+1;end+=fn[i].calls;
    }
    pos=BASE;
    for(int j=0;j<prologue;j++)emit(more[j].x);
    emit(J);emit(J-1);emit(FAR);
    block(BASE,pos);
    pos=FAR+1;
    for(int j=prologue;j<ni;j++){
        int x=more[j].x;
        switch(more[j].kind){
        case CUT:
            if(pos%MEM>MEM-2048){
                int next=(pos/MEM+1)*MEM+1;
                farWord(J);farWord(J-1);farWord(next-1);
                while(pos<next)farWord(EMPTY);
            }
            break;
        case LAB:
            where[x]=pos;
            if(x<MAX&&fn[x].begin)farWord(CJ);
            break;
        case WORD:
            farWord(x);
            if(x==ALEFT||x==ARIGHT)
                for(int k=0;k<spanMB(x);k++,j++)farWord(EMPTY);
            break;
        case DATA:farWord(x);break;
        case REF:farWord(-x);break;
        case BACK:case CALL:{
            Func *f=fn+x;
            if(!f->calls){farWord(STOP-1);break;}
            int back=more[j].kind==BACK,k=back?0:refs[x]++;
            if(!back){
                for(int bit=0;k>>bit;bit++)if((k>>bit)&1)farWord(gates[f->bit+bit]);
                farWord(CJ-1);farWord(-x);
                f->leaf[k]=pos;
                if(!k)break;
            }
            int root=(int)(f->leaf-where);
            binaryTests(f,k,root,farWord);
            if(back){farWord(J);farWord(J-1);farWord(-root);}
            break;
        }
        }
    }
    for(int j=1;j<pos-FAR;j++)if(thread[j]<0){
        assert(where[-thread[j]]);thread[j]=where[-thread[j]]-1;
    }
    memcpy(addr,where,(id+1)*sizeof *addr);
    free(where);
}
