/* Exhaustive joint sieve for W, indexing the first 13 as phase zero.
   Default: necessary conditions through 85. RETURN_EIGHT: exact G_8. */
extern int putchar(int);
typedef unsigned long long U;
typedef unsigned __int128 W;
_Static_assert(sizeof(U)==8 && sizeof(W)==16, "need 64 and 128 bits");
/* main and both tree builders return zero on success. */
#define CHECK(c) do {if (!(c)) return 1;} while (0)
static void digits(W v) {
    if (v>=10) digits(v/10);
    putchar('0'+(int)(v%10));
}
static void line(W v) {digits(v); putchar('\n');}
static const U a[8]={13,16,11,8,13,8,11,16};
static W power(W x,int k) {
    W t=1;
    while (k-->0) t*=x;
    return t;
}
static W inverse2(W x) {
    W y=1;
    for (int i=0;i<7;i++) y*=2-x*y;
    return y;
}
static W oddInv[17];
static int two(W z,int pairs) {
    W d=205+286*z;  /* low 128 bits, intentional unsigned wrap */
    for (int i=0;i<pairs;i++) {
        U j=2*i%8, e=a[j+1];
        W y=d*(d+e)*oddInv[a[j]];
        W t=y*(y+a[(j+2)%8]);
        if ((t&(2*e-1))!=e) return 0;
        d=t/e;
    }
#ifdef RETURN_EIGHT
    if (pairs==32) return d%8==1 || d%8==7;
#endif
    return 1;
}
/* At 11 all arguments through the 8th period fit in 64 bits.
   Test the input required at the next 13 as well. */
static int eleven(W z,int n) {
    U m=(U)power(11,2*n+1);
    U d=(205+286*(z%m))%m;
    for (int i=0;i<8*n;i++) {
        U b=a[i%8], c=a[(i+1)%8];
        U t=(W)d*(d+c)%m;
        if (b==11) {
            if (t%11) return 0;
            m/=11;
        } else while (t%b) t+=m;
        d=t/b;
        if (!(d%11)) return 0;
    }
    return d==7;
}

/* The low 13^11 limb suffices for the square of the high limb to
   vanish in every modulus used in the lift. */
static W half;
static W quadratic(W x,U b,W m) {
    if (m<=((W)1<<63)) return x*(x+b)%m;
    W lo=x%half, hi=x/half;
    return (lo*(lo+b)+hi*(lo+lo+b)*half)%m;
}
#ifdef RETURN_EIGHT
#define DEPTH 16
#define PAIRS 24
#define BITS 60
#define H 214358881ULL
#define ROWS 4096
#else
#define DEPTH 21
#define PAIRS 22
#define BITS 55
#define H 14641ULL
#define ROWS 64
#endif
#define LEAVES (1u<<DEPTH)
static W leaves[LEAVES];
static int tree13(void) {
    const U roots[2][2]={{10,11},{6,10}};
    U inverse[17]={0};
    for (U i=1;i<17;i++) for (U j=1;j<13;j++)
        if (i*j%13==1) inverse[i]=j;
    inverse[13]=1;  /* derivative scaled by 13 at this division */
    W place=1;
    for (int k=0;k<DEPTH;k++,place*=13) {
        unsigned len=1u<<k;
        for (unsigned r=0;r<len;r++) {
            W z=leaves[r], m=place*169, d=(205+286*z)%m;
            U slope=22%13;
            for (int i=0;i<4*k;i++) {
                U b=a[i%8], c=a[(i+1)%8];
                slope=slope*((2*d+c)%13)*inverse[b]%13;
                W t=quadratic(d,c,m);
                if (b==13) {
                    CHECK(t%13==0);
                    m/=13;
                } else while (t%b) t+=m;
                d=t/b;
            }
            U e=a[(4*k+1)%8];
            CHECK(m==169 && (d+e)%13==0 && slope);
            U x=(U)(d+e)/13;
            for (unsigned j=0;j<2;j++) {
                U digit=((roots[k%2][j]+13-x%13)*inverse[slope])%13;
                leaves[r+len*j]=z+place*digit;
            }
        }
    }
    return 0;
}
#define N (1u<<PAIRS)
#define P (1ULL<<BITS)
#define BINS (1u<<20)
#define WIDTH (P/BINS)
#define K 14641ULL
static U even[2][N], low[ROWS];
static unsigned counts[BINS+1], cursor[BINS];
static unsigned char high[ROWS][K];
static int tree2(U inv) {
    U m=1;
    for (int i=0;i<PAIRS;i++) {
        U end=m*(a[(2*i+1)%8]/2);
        unsigned len=1u<<i, size=0;
        for (unsigned j=0;j<len;j++) {
            for (U z=even[i%2][j];z<end;z+=m) {
                if (!two(z,i+1)) continue;
                CHECK(size<2*len);
                even[1-i%2][size++]=z;
            }
        }
        CHECK(size==2*len);
        m=end;
    }
    CHECK(m==P);
    for (unsigned i=0;i<N;i++) {
        U x=(even[PAIRS%2][i]*inv)&(P-1);
        even[PAIRS%2][i]=x;
        counts[x/WIDTH+1]++;
    }
    for (unsigned j=0;j<BINS;j++) {
        counts[j+1]+=counts[j];
        cursor[j]=counts[j];
    }
    for (unsigned i=0;i<N;i++) {
        U x=even[PAIRS%2][i];
        even[1-PAIRS%2][cursor[x/WIDTH]++]=x;
    }
    return 0;
}
int main(void) {
    W X=power(10,38), Q=power(13,DEPTH), L=H*Q;
    half=power(13,11);
    oddInv[11]=inverse2(11);
    oddInv[13]=inverse2(13);
    U invL=(U)inverse2(L)&(P-1), invQ=1;
    while (invQ<H && invQ*(Q%H)%H!=1) invQ++;
    CHECK(invQ<H && (((U)L*invL)&(P-1))==1);
    CHECK(X/L<WIDTH && X+L>X && X/L*K+K*K<((W)1<<64));
    CHECK(tree2(invL)==0);
    CHECK(tree13()==0);
    unsigned rows=0,total=0;
#ifdef RETURN_EIGHT
    for (U r=0;r<K;r++) if (eleven(r,2))
    for (U u=r;u<H;u+=K) if (eleven(u,4)) {
        CHECK(rows<ROWS);
        low[rows]=u;
        for (U t=0;t<121;t++) if (eleven(u+H*t,5))
        for (U j=t;j<K;j+=121) if (eleven(u+H*j,6)) {
            high[rows][j]=1;
            total++;
        }
        rows++;
    }
#else
    for (U u=0;u<H;u++) if (eleven(u,2)) {
        CHECK(rows<ROWS);
        low[rows]=u;
        for (U j=0;j<K;j++) if (eleven(u+H*j,4)) {
            high[rows][j]=1;
            total++;
        }
        rows++;
    }
#endif
    CHECK(rows==ROWS && total==ROWS*64);
    line(N);line(LEAVES);line(rows);line(total);
    U joined=0, filtered=0, deep=0, hits=0;
    U jump=Q%K;
    for (unsigned i=0;i<rows;i++) {
        for (unsigned j=0;j<LEAVES;j++) {
            W v=leaves[j];
            U r=v%H;
            U u=low[i], t=((u+H-r)*invQ)%H;
            W base=v+Q*t;
            U start=((U)base*invL)&(P-1);
            U upper=(base/H)%K, limit=(X-base)/L;
            for (unsigned b=0;b<2;b++) {
                unsigned bin=(start/WIDTH+b)%BINS;
                for (unsigned k=counts[bin];k<counts[bin+1];k++) {
                    U s=(even[1-PAIRS%2][k]-start)&(P-1);
                    if (s>limit) continue;
                    joined++;
                    if (!high[i][(upper+jump*s)%K]) continue;
                    filtered++;
                    W z=base+L*s;
                    if (!two(z,32)) continue;
                    deep++;
#ifdef PRINT_FINALISTS
                    line(z);
#endif
                    if (!eleven(z,8)) continue;
                    hits++;
                    line(z);
                }
            }
        }
    }
    line(joined);line(filtered);line(deep);line(hits);
    return 0;
}
