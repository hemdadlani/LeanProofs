/* Independent audit for the three-prime bound. Generate the binary and
   13-adic lists backwards, then use sorted cyclic intervals for the CRT. */
extern int putchar(int);
typedef unsigned long long U;
typedef unsigned __int128 W;
_Static_assert(sizeof(U)==8 && sizeof(W)==16,"word sizes");
/* main and both backward builders return zero on success. */
#define VERIFY(b) do { if (!(b)) return 1; } while (0)
static void digits(W x) {
    if (x>=10) digits(x/10);
    putchar('0'+(int)(x%10));
}
static void line(W x) { digits(x); putchar('\n'); }
static W powi(W x,int n) {
    W y=1;
    while (n-->0) y*=x;
    return y;
}
static const U a[8]={13,16,11,8,13,8,11,16};

#ifdef RETURN_EIGHT
#define B 60
#define PAIRS 24
#define DEPTH 16
#define H 214358881ULL
#else
#define B 55
#define PAIRS 22
#define DEPTH 21
#define H 14641ULL
#endif
#define K 14641ULL
#define P (1ULL<<B)
#define N (1u<<PAIRS)
#define M (1u<<DEPTH)
static U bins[2][N];
static W roots[M];
static U keys[2][M], ids[2][M];
static U inv2(U u) {
    U x=1;
    for (U bit=2;bit<=P;bit*=2) if ((u*x)&bit) x+=bit;
    return x;
}

/* For a pair b,e,c and a specified odd output, solve back through
   y(y+c)=e*out on the odd branch, then (x+e/2)^2=b*y+(e/2)^2. */
static int back2(void) {
    U m=2;
    bins[0][0]=1;
    for (int j=PAIRS-1;j>=0;j--) {
        U b=a[2*j%8], e=a[(2*j+1)%8], c=a[(2*j+2)%8];
        unsigned size=1u<<(PAIRS-1-j);
        for (unsigned i=0;i<size;i++) {
            U out=bins[1-j%2][i], y=1;
            for (U bit=2;bit<m*e;bit*=2)
                if ((y*(y+c)-e*out)&bit) y+=bit;
            U rhs=b*y+(e/2)*(e/2), r=1;
            VERIFY(rhs%8==1);
            for (U bit=8;bit<m*e;bit*=2)
                if ((r*r-rhs)&bit) r+=bit/2;
            U mask=m*e/2-1;
            bins[j%2][i]=(r-e/2)&mask;
            bins[j%2][i+size]=(0-r-e/2)&mask;
        }
        m=m*e/2;
    }
    VERIFY(m==2*P);
    U t=inv2(143);
    for (unsigned j=0;j<N;j++) bins[0][j]=(((bins[0][j]-205)/2)*t)&(P-1);
    return 0;
}

/* Solve H_j(x)=13*y as in Fourier13.md. Precompute through six digits,
   then use Newton lifting. For the last multiplication use three base
   13^7 limbs, dropping all terms of degree at least three in that base. */
#define RAD 62748517ULL
#define SIX 4826809ULL
#define FIVE 371293ULL
static unsigned seed[2][FIVE][2];
static W times(W a0,W b0,W m) {
    if (m<=((W)1<<63)) return a0*b0%m;
    U x=a0%RAD, y=b0%RAD;
    a0/=RAD; b0/=RAD;
    U u=a0%RAD, v=b0%RAD;
    W top=u*v+x*(b0/RAD)+y*(a0/RAD);
    return ((top*RAD+u*y+v*x)*RAD+x*y)%m;
}
static U reciprocal(U x,U m) {
    U u=x%m, v=m;
    long long b=1,c=0;
    while (v) {
        long long q=(long long)(u/v), t=b-q*c;
        U r=u%v; u=v; v=r; b=c; c=t;
    }
    return b<0 ? (U)(b+(long long)m) : (U)b;
}
static W eval(int j,W z,W m,U r,U *deriv) {
    U e=a[4*j+1];
    W d=times(z,(13*z+m-e)%m,m);
    U g=(26*z+m-e)%r;
    for (int i=1;i<=3;i++) {
        U b=a[4*j+i], c=a[(4*j+i+1)%8];
        g=(W)g*((2*d+c)%r)%r;
        d=times(d,d+c,m);
        while (d%b) d+=m;
        d/=b;
    }
    *deriv=g; /* derivative multiplied by 16*11*8 */
    return (d+a[(4*j+5)%8])%m;
}
static int back13(void) {
    for (int j=0;j<2;j++) {
        for (U z=0;z<SIX;z++) {
            U g, h=(U)eval(j,z,SIX,1,&g);
            if (h%13) continue;
            unsigned *slot=seed[j][h/13];
            VERIFY(!slot[1] && z);
            slot[slot[0]!=0]=(unsigned)z;
        }
        for (unsigned i=0;i<FIVE;i++) VERIFY(seed[j][i][1]);
    }
    W q=1;
    for (int k=DEPTH-1;k>=0;k--) {
        unsigned len=1u<<(DEPTH-1-k);
        q*=13;
        for (unsigned i=0;i<len;i++) {
            W y=roots[i];
            for (unsigned b=0;b<2;b++) {
                W z=seed[k%2][y%FIVE][b];
                for (W old=SIX;old<q;) {
                    U r=(U)(q/old>old ? old : q/old), g;
                    W m=old*r, h=eval(k%2,z,m,r,&g);
                    W diff=(13*(y%m)+m-h)%m;
                    VERIFY(diff%old==0 && g%13);
                    W delta=((diff/old)*1408*reciprocal(g,r))%r;
                    z+=old*delta;
                    old=m;
                }
                roots[i+len*b]=z%q;
            }
        }
    }
    /* Undo x_0=17+22z. */
    for (unsigned i=0;i<M;i++) {
        W x=(roots[i]+q-17)%q;
        while (x%22) x+=q;
        roots[i]=x/22;
    }
    return 0;
}
/* Compute the 11-adic choices before multiplying by the current
   denominator. All moduli are at most 11^17. */
static U units[18][17];
static int check11(W z,int n) {
    int k=2*n+1;
    U m=(U)powi(11,k), d=(205+286*(z%m))%m;
    for (int i=0;i<8*n;i++) {
        U b=a[i%8], q=d+a[(i+1)%8];
        if (b==11) {
            if (q%11) return 0;
            q/=11;
            m/=11; --k;
        } else q=(W)q*units[k][b]%m;
        if (!(q%11)) return 0;
        d=(W)d*q%m;
    }
    return d==7;
}
static W unit2[17];
static int check2(W z) {
    W d=205+286*z;
    for (int i=0;i<32;i++) {
        U j=2*i%8, e=a[j+1];
        if ((d*d+143)%(2*e)) return 0;
        W y=d*(d+e)*unit2[a[j]];
        d=y*((y+a[(j+2)%8])/e);
    }
#ifdef RETURN_EIGHT
    return (d*d+143)%16==0;
#else
    return 1;
#endif
}

static unsigned counts[65536];
static void sortKeys(U *x0,U *x1,U *i0,U *i1,unsigned n) {
    U *x[]={x0,x1}, *index[]={i0,i1};
    for (unsigned j=0;j<4;j++) {
        unsigned shift=16*j, i=j%2;
        for (unsigned k=0;k<65536;k++) counts[k]=0;
        for (unsigned k=0;k<n;k++) counts[(x[i][k]>>shift)&65535]++;
        unsigned pos=0;
        for (unsigned k=0;k<65536;k++) {
            unsigned t=counts[k]; counts[k]=pos; pos+=t;
        }
        for (unsigned k=0;k<n;k++) {
            U value=x[i][k];
            unsigned dst=counts[(value>>shift)&65535]++;
            x[1-i][dst]=value;
            if (i0) index[1-i][dst]=index[i][k];
        }
    }
}
static unsigned char high[K];
int main(void) {
    W Q=powi(13,DEPTH), L=Q*H, X=powi(10,38);
    U invQ=inv2((U)Q), invH=inv2(H), invL=invQ*invH, mask=P-1;
    U inv11=reciprocal(Q%H,H);
    VERIFY(back2()==0);
    VERIFY(back13()==0);
    for (int k=1;k<=17;k++) for (U b=8;b<=16;b++)
        if (b!=11) units[k][b]=reciprocal(b,(U)powi(11,k));
    for (U b=11;b<=13;b+=2) {
        W x=1;
        for (int j=0;j<7;j++) x*=2-b*x;
        unit2[b]=x;
    }
    for (unsigned i=0;i<N;i++) bins[0][i]=(bins[0][i]*invL)&mask;
    sortKeys(bins[0],bins[1],0,0,N);
    for (unsigned j=1;j<N;j++) VERIFY(bins[0][j]>bins[0][j-1]);
    for (unsigned i=0;i<M;i++) {
        W z=roots[i];
        U k=((H-z%H)*inv11)%H;
        W v=(z+k*Q)/H;
        roots[i]=v;
        keys[0][i]=((U)v*invQ)&mask;
        ids[0][i]=i;
    }
    sortKeys(keys[0],keys[1],ids[0],ids[1],M);
    U first=0, second=0, third=0, last=0;
    unsigned rows=0, entries=0;
    U limit=X/L+1;
    VERIFY(limit<P && X+2*L>X);
#ifdef RETURN_EIGHT
    for (U r=0;r<K;r++) if (check11(r,2))
    for (U u=r;u<H;u+=K) if (check11(u,4)) {
        rows++;
        for (U i=0;i<K;i++) {
            high[i]=check11(u+H*i,6);
            entries+=high[i];
        }
#else
    for (U u=0;u<H;u++) if (check11(u,2)) {
        rows++;
        for (U i=0;i<H;i++) {
            high[i]=check11(u+H*i,4);
            entries+=high[i];
        }
#endif
        U w=u*inv11%H, off=(w*invH-1)&mask;
        U prev=0;
        unsigned pos=0;
        for (unsigned i=0;i<M;i++) {
            U start=(keys[0][i]+off)&mask;
            if (start<prev) pos=0;
            prev=start;
#ifdef RETURN_EIGHT
            /* Sorted order permits skipping entire runs below start. */
            while (pos+255<N && bins[0][pos+255]<start) pos+=256;
            while (pos+15<N && bins[0][pos+15]<start) pos+=16;
#endif
            while (pos<N && bins[0][pos]<start) pos++;
            W base=H*roots[ids[0][i]]+Q*w;
            for (unsigned j=pos;j<pos+N;j++) {
                U t=(bins[0][j%N]-start)&mask;
                if (t>limit) break;
                W y=base+L*t;
                if (y<L || y>X+L) continue;
                W z=y-L;
                first++;
                if (!high[(z/H)%K]) continue;
                second++;
                if (!check2(z)) continue;
                third++;
#ifdef PRINT_FINALISTS
                line(z);
#endif
                if (check11(z,8)) {
                    last++;
                    line(z);
                }
            }
        }
    }
    line(N);line(M);line(rows);line(entries);
    line(first);line(second);line(third);line(last);
    return 0;
}
