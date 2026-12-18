/* Independent search for integral seventh iterates on [0, 5*10^32].
   C with unsigned __int128. No floating point, sorting, or external libraries.
   See Polynomial.md. */
extern int putchar(int);
typedef unsigned long long U;
typedef unsigned __int128 Wide;
_Static_assert(sizeof(U) == 8 && sizeof(Wide) == 16, "64- and 128-bit required");
#define CHECK(test) do {if (!(test)) return 1;} while (0)
static void print(Wide x) {
    if (x >= 10) print(x / 10);
    putchar('0' + (int)(x % 10));
}
static void line(Wide x) {print(x); putchar('\n');}
static const U w[] = {13,16,11,8,13,8,11,16};  /* phase 3 first */
static Wide inv2(Wide a) {
    Wide x = 1;
    for (int k=0; k<7; k++) x *= 2-a*x;
    return x;
}
static Wide inverses[17];

/* Iterate the numerator d(d+b) before dividing. No use of the root lists.
   In the last period, 2-adic integrality can survive an even denominator. */
static int binary(Wide z, int pairs, int endpoint) {
    Wide d = 205+286*z;
    for (int j=0; j<pairs; j++) {
        U b=w[2*j%8], e=w[(2*j+1)%8], c=w[(2*j+2)%8];
        Wide y=d*(d+e)*inverses[b];
        Wide r=y*(y+c);
        if (r & (e-1)) return 0;
        d=r/e;
        if (!(d&1) && (!endpoint || j%4==3)) return 0;
    }
    return 1;
}
static U power(U b,int e) {
    U x=1;
    for (int i=0;i<e;i++) x*=b;
    return x;
}
static int odd(Wide z, U p, int n) {
    U m=power(p,2*n+1);
    U d=(205+286*z)%m;
    for (int j=0; j<8*n; j++) {
        U a=w[j%8], b=w[(j+1)%8];
        U r=((Wide)d*(d+b))%m;
        if (a==p) {
            if (r%p) return 0;
            m/=p;
        } else {
            while (r%a) r+=m;
        }
        d=r/a;
    }
    return d==205%p;
}

#define BITS 55
#define N (1u<<22)
#define P (1ULL<<BITS)
#define BINS (1u<<18)
#define WIDTH (P/BINS)
#define H 1771561ULL
#define K 14641ULL
static U even[2][N], fixed13[16384];
static unsigned counts[BINS+1], cursor[BINS];
static unsigned char extra[512][K];
static U low[512];

static unsigned binaryList(void) {
    U m=1;
    unsigned len=1;
    for (int i=0; i<22; i++) {
        U stop=m*w[(2*i+1)%8]/2;
        unsigned count=0;
        for (unsigned j=0; j<len; j++) {
            for (U z=even[i%2][j]; z<stop; z+=m) {
                if (!binary(z,i+1,0)) continue;
                if (count==N) return 0;
                even[1-i%2][count++]=z;
            }
        }
        if (count!=len*2) return 0;
        len=count;
        m=stop;
    }
    return m==P?len:0;
}

/* Lift two odd-prime digits at a time. */
static int list13(void) {
    U m=1, buf[16384];
    unsigned len=1;
    for (int n=1; n<=7; n++) {
        unsigned count=0;
        for (unsigned j=0; j<len; j++) {
            for (U z=fixed13[j]; z<m*169; z+=m) {
                if (!odd(z,13,n)) continue;
                if (count==16384) return 0;
                buf[count++]=z;
            }
        }
        if (count!=4*len) return 0;
        for (unsigned j=0; j<count; j++) fixed13[j]=buf[j];
        m*=169;
        len=count;
    }
    return len==16384;
}

int main(void) {
    Wide X=5;
    for (int i=0; i<32; i++) X*=10;
    U Q=power(13,14);
    Wide L=(Wide)H*Q;
    U limit=X/L;
    CHECK(X/L<WIDTH && (Wide)limit*(Q%K)+K < ((Wide)1<<64));
    inverses[11]=inv2(11);
    inverses[13]=inv2(13);
    CHECK(binaryList()==N && list13());
    U lowCount=0, highCount=0;
    for (U u=0; u<H; u++) if (odd(u,11,3)) {
        CHECK(lowCount<512);
        low[lowCount]=u;
        for (U j=0;j<K;j++) if (odd(u+H*j,11,5)) {
            extra[lowCount][j]=1;
            highCount++;
        }
        lowCount++;
    }
    CHECK(lowCount==512 && highCount==32768);
    U invL=(U)inv2(L)&(P-1);
    U invH=1, b=H;
    for (U e=Q-Q/13-1;e;e>>=1) {
        if (e&1) invH=(Wide)invH*b%Q;
        b=(Wide)b*b%Q;
    }
    CHECK((Wide)invH*H%Q==1);
    CHECK(((L*invL)&(P-1))==1);
    for (unsigned j=0;j<N;j++) {
        U r=(even[0][j]*invL)&(P-1);
        even[0][j]=r;
        counts[r/WIDTH+1]++;
    }
    for (unsigned j=0;j<BINS;j++) {
        counts[j+1]+=counts[j];
        cursor[j]=counts[j];
    }
    for (unsigned j=0;j<N;j++) {
        U r=even[0][j];
        even[1][cursor[r/WIDTH]++]=r;
    }
    U joint=0, kept=0, hits=0;
    for (unsigned i=0;i<512;i++) for (unsigned j=0;j<16384;j++) {
        U u=low[i],v=fixed13[j];
        U t=((Wide)(v+Q-u)*invH)%Q;
        Wide base=u+(Wide)H*t;
        U start=((U)base*invL)&(P-1);
        for (unsigned offset=0;offset<2;offset++) {
            unsigned bin=(start/WIDTH+offset)%BINS;
            for (unsigned k=counts[bin]; k<counts[bin+1]; k++) {
                U step=(even[1][k]-start)&(P-1);
                if (step>limit) continue;
                joint++;
                if (!extra[i][(t%K+step*(Q%K))%K]) continue;
                Wide z=base+L*step;
                if (z>X) continue;
                kept++;
                if (binary(z,28,1) && odd(z,11,7) && odd(z,13,7)) {
                    line(z);
                    hits++;
                }
            }
        }
    }
    line(joint); line(kept); line(hits);
    return 0;
}
