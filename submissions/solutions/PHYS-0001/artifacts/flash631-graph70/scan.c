// Binary row operations and an exact bounded search, one thread.
typedef unsigned long long U;
typedef unsigned __int128 W;
static int first(W v) {
    return (U)v ? __builtin_ctzll((U)v) : 64 + __builtin_ctzll((U)(v>>64));
}
static W roll(W v) {
    const W high = ((W)64)*((((W)1<<70)-1)/127);
    return ((v&high)>>6) | ((v&~high)<<1);
}
static int push(W *basis, W v) {
    while(v) {
        int i=first(v);
        if(!basis[i]) {basis[i]=v; return 1;}
        v ^= basis[i];
    }
    return 0;
}
static U col[70];
static W rows[32], hx[70];
static int outside(W v) {
    while(v) {
        int i=first(v);
        if(!hx[i]) return 1;
        v ^= hx[i];
    }
    return 0;
}
// A minimum nontrivial circuit has no proper nonempty zero-syndrome subset.
// Branch on a violated row, excluding previously tried siblings.
static int bad(W v, W skip, U s, int left) {
    if (!s) return outside(v);
    if (!left) return 0;
    W avail = rows[__builtin_ctzll(s)] & ~skip;
    while(avail) {
        int j=first(avail);
        W b=(W)1<<j;
        skip |= b;
        if (bad(v|b,skip,s^col[j],left-1)) return 1;
        avail ^= b;
    }
    return 0;
}
static int distance_test(int rank, W *x) {
    for(int i=0;i<70;i++) { col[i]=0; hx[i]=0; }
    for(int i=0;i<rank;i++)
        for(W w=rows[i];w;w&=w-1) col[first(w)] |= (U)1<<i;
    for(int i=0;i<28;i++) {
        W w=x[i];
        push(hx,w);
    }
    // Translate any bad support so one of its points is at sheet 0.
    W skip=0;
    for(int i=0;i<70;i+=7) {
        W b=(W)1<<i;
        if(bad(b,skip|b,col[i],5)) return 0;
        skip |= (W)127<<i;
    }
    return 1;
}

typedef unsigned int V;
#ifdef _WIN32
#define EXPORT __declspec(dllexport)
#else
#define EXPORT
#endif
_Static_assert(sizeof(V)==4 && sizeof(U)==8 && sizeof(W)==16, "integer widths");
#define HT (1<<18)
static V base[42], trans[468][7];
static int bound[21], shifts[128];
static W diagonal[70], covered;
static int r;
// On first dependence the accumulated span is closed under rotation.
static int add_orbit(W w){
    for(int i=0;i<7;i++){
        if(!push(diagonal,w))break;
        if(r>=32)return 0;  // k = 42-r must be at least 10
        rows[r++]=w;
        covered|=w;
        w=roll(w);
    }
    return 1;
}
// edge syndromes for pairs of triples, including all words of weight through four
static V heads[HT], entry[130000], link[130000], nel;
static U evals[130000];
static V short_syn[8192];
static U short_val[8192];
static void insert(int p, int left, V x, U word){
    int i=++nel;
    V a=(x*2654435769u)>>14;
    entry[i]=x;evals[i]=word;link[i]=heads[a];heads[a]=i;
    if(left>=2){
        unsigned y=(x*2654435769u)>>19;
        while(short_syn[y])y=(y+1)&8191;
        short_syn[y]=x+1;short_val[y]=word;
    }
    if(left)for(int j=p;j<42;j++)insert(j+1,left-1,x^base[j],word|(1ull<<j));
}
static int num[5], ix[5][3000][4];
static V codes[5][3000];
static void supports(int p,int k,int w,V mask){
    if(!k){
        V u=mask;
        for(int j=1;j<7;j++){
            u=((u&0x08102040)>>6)|((u&~0x08102040)<<1);
            if(u<mask)return;
        }
        int i=num[w]++;
        codes[w][i]=mask;
        for(int j=0;j<w;j++){
            ix[w][i][j]=__builtin_ctz(mask);
            mask&=mask-1;
        }
        return;
    }
    for(int i=p;i<28;i++)supports(i+1,k-1,w,mask|(1u<<i));
}
static V rot(V v,int s){
    V high=(((1u<<s)-1)*0x0204081)<<(7-s);
    return ((v&high)>>(7-s))|((v&~high)<<s);
}
static V key[2048],stamp3[2048],supp[2048],generation;
// Extend the forced Z span. Stop once its rank rules out k >= 10.
static int process(V *T){
    // two triple columns with up to four edges
    for(int i=0;i<num[2];i++){
        int *a=ix[2][i];
        V s=T[a[0]]^T[a[1]];
        for(V e=heads[(s*2654435769u)>>14];e;e=link[e])
            if(entry[e]==s && !add_orbit(((W)codes[2][i]<<42)|evals[e]))return 0;
    }
    // four triples with up to two edges
    for(int i=0;i<num[4];i++){
        int *a=ix[4][i];
        V s=T[a[0]]^T[a[1]]^T[a[2]]^T[a[3]];
        if(__builtin_popcount(s)>4)continue;
        V j=(s*2654435769u)>>19;
        while(short_syn[j]){
            if(short_syn[j]==s+1){
                if(!add_orbit(((W)codes[4][i]<<42)|short_val[j]))return 0;
                break;
            }
            j=(j+1)&8191;
        }
    }
    // pairs of triple subsets with the same syndrome, up to a common rotation
    generation++;
    for(int i=0;i<num[3];i++){
        int *a=ix[3][i];
        V s=T[a[0]]^T[a[1]]^T[a[2]];
        V w=codes[3][i];
        int h=-1;
        for(int b=0;b<=21 && h<0;b+=7)h=shifts[(s>>b)&127];
        if(h<0){
            if(!add_orbit((W)(w^rot(w,1))<<42))return 0;
        }
        else {s=rot(s,h);w=rot(w,h);}
        V j=(s*2654435769u)>>21;
        while(stamp3[j]==generation && key[j]!=s)j=(j+1)&2047;
        if(stamp3[j]==generation){
            if(!add_orbit((W)(w^supp[j])<<42))return 0;
        }else{key[j]=s;stamp3[j]=generation;supp[j]=w;}
    }
    return 1;
}


// Reset the edge data for one of the three graphs.
EXPORT int init(const V *edges, const V *triples, const int *sep){
    nel=0;
    for(int i=0;i<HT;i++)heads[i]=0;
    for(int i=0;i<8192;i++)short_syn[i]=0;
    for(int i=0;i<42;i++)base[i]=edges[i];
    insert(0,4,0,0);
    if(!num[2])for(int w=2;w<5;w++)supports(0,w,w,0);
    for(int j=0;j<21;j++)bound[j]=sep[j];
    for(int j=0;j<468;j++)
        for(int i=0;i<7;i++)trans[j][i]=triples[7*j+i];
    for(int i=0;i<128;i++){
        int k=0;
        for(int j=1;j<7;j++)if(rot(i,j)<rot(i,k))k=j;
        shifts[i]=(i==0||i==127)?-1:k;
    }
    return nel==124314 && num[2]==54 && num[3]==468 && num[4]==2925;
}

// No symmetry reduction here. Try every multiset in this profile.
EXPORT int scan(const int *pat, int *hist, int *results){
    int nfound=0;
    int a=pat[0],b=pat[1],c=pat[2],d=pat[3];
    V T[28];
    for(int i=bound[a];i<bound[a+1];i++)
    for(int j=(a==b?i:bound[b]);j<bound[b+1];j++)
    for(int k=(b==c?j:bound[c]);k<bound[c+1];k++)
    for(int m=(c==d?k:bound[d]);m<bound[d+1];m++){
        int p[]={i,j,k,m};
        hist[0]++;
        for(int t=0;t<4;t++)for(int z=0;z<7;z++)T[7*t+z]=trans[p[t]][z];
        for(int t=0;t<70;t++)diagonal[t]=0;
        r=0;
        covered=0;
        if(!process(T))continue;
        hist[1]++;
        if(covered!=(((W)1<<70)-1))continue;
        hist[2]++;
        W x[28]={0};
        for(int t=0;t<70;t++){
            V v=t<42?base[t]:T[t-42];
            for(;v;v&=v-1)x[__builtin_ctz(v)]|=(W)1<<t;
        }
        if(!distance_test(r,x))continue;
        if(nfound==32)return -1;
        for(int z=0;z<4;z++)results[nfound*5+z]=p[z];
        results[nfound*5+4]=42-r;
        nfound++;
    }
    return nfound;
}
