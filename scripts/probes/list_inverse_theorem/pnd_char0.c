/* P_nd(n): the largest number of 2-cycles inside mu_n (n = 2^nu) of a Moebius involution of P^1(C)
   that is neither x -> c/x (c in mu_n) nor x -> -x.  EXACT characteristic-0 computation.

   An involution with two 2-cycles {a,b},{c,d} in mu_n is unique; {x,y} is a further 2-cycle iff
     D = ab(x+y-c-d) + (a+b)(cd-xy) + xy(c+d) - cd(x+y) = 0           (det of (uv, -(u+v), 1) rows)
   D is a signed sum of 12 roots of unity zeta^e; it vanishes in Q(zeta_n) iff its coefficient vector,
   reduced modulo X^{n/2}+1, is zero (1, zeta, ..., zeta^{n/2-1} is a Q-basis).
   By rotation x -> zeta x we may take a = 0 (exponent).  Dihedral: a+b == c+d (mod n);
   antipodal: b == a+n/2 and d == c+n/2.
   Two modes: exact pair test (O(n^2) pairs per involution, used for n <= 128), and
   float-guided candidates + exact verification (used for n = 256, cross-checked with exact mode at n<=64).
   Usage: pnd_char0 n mode(0=exact pairs,1=float+verify) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <complex.h>
#include <errno.h>

static int n, h;
static int coef[1024];

static inline void addterm(int e, int s){ e %= n; if(e<0) e+=n; if(e>=h){ e-=h; s=-s; } coef[e]+=s; }

/* exact test of D(a,b,c,d,x,y) == 0 */
static int dzero(int a,int b,int c,int d,int x,int y){
  int ab=a+b, cd=c+d, xy=x+y;
  /* collect touched indices only */
  int idx[12]; int sg[12];
  int e[12] = { ab+x, ab+y, ab+c, ab+d, a+cd, b+cd, a+xy, b+xy, c+xy, d+xy, x+cd, y+cd };
  int s[12] = { 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1 };
  for(int i=0;i<12;i++){ int ee=e[i]%n; int ss=s[i]; if(ee>=h){ ee-=h; ss=-ss; } idx[i]=ee; sg[i]=ss; coef[ee]+=ss; }
  int zero=1; for(int i=0;i<12;i++) if(coef[idx[i]]!=0){ zero=0; }
  for(int i=0;i<12;i++) coef[idx[i]]=0;
  return zero;
}

static int parse_int(const char *arg, long *value){
  if(!arg || !*arg) return 0;
  for(const char *q=arg;*q;q++) if(*q<'0'||*q>'9') return 0;
  char *end=NULL; errno=0;
  long v=strtol(arg,&end,10);
  if(errno || end==arg || *end!='\0') return 0;
  *value=v; return 1;
}

int main(int argc,char**argv){
  long n_in, mode_in=0;
  if(argc<2 || argc>3 || !parse_int(argv[1],&n_in) ||
     (argc>2 && !parse_int(argv[2],&mode_in))){
    fprintf(stderr,"usage: pnd_char0 n [mode] (n a power of two, 4<=n<=2048; mode 0 or 1)\n");
    return 1;
  }
  /* The reduction modulo X^{n/2}+1 and the Q-basis claim need n=2^nu;
     coef[1024]/hist[1024] cap n/2<=1024.  Two disjoint 2-cycles need n>=4. */
  if(n_in<4 || n_in>2048 || (n_in & (n_in-1))!=0 || mode_in<0 || mode_in>1){
    fprintf(stderr,"need n a power of two with 4<=n<=2048 and mode 0 or 1\n");
    return 1;
  }
  n=(int)n_in; h=n/2; int mode=(int)mode_in;
  memset(coef,0,sizeof(coef));
  int best=0; long long hist[1024]; memset(hist,0,sizeof(hist));
  long long ninv=0;
  int bestcfg[4]={0};
  int a=0;
  double complex *Z = malloc(sizeof(double complex)*n);
  if(!Z){ fprintf(stderr,"out of memory\n"); return 1; }
  for(int j=0;j<n;j++) Z[j]=cexp(2*M_PI*I*j/(double)n);
  for(int b=1;b<n;b++) for(int c=1;c<n;c++) if(c!=b) for(int d=c+1;d<n;d++) if(d!=b){
    if(((a+b)-(c+d))%n==0) continue;               /* dihedral */
    if(b==a+h && d==c+h) continue;                 /* antipodal */
    ninv++;
    int cnt=2; /* {a,b},{c,d} */
    if(mode==0){
      for(int x=0;x<n;x++){ if(x==a||x==b||x==c||x==d) continue;
        for(int y=x+1;y<n;y++){ if(y==a||y==b||y==c||y==d) continue;
          if(dzero(a,b,c,d,x,y)) cnt++; } }
    } else {
      /* bilinear form coefficients alpha xy - beta (x+y) + gamma = 0 via cross product */
      double complex A=Z[a],B=Z[b],C=Z[c],Dd=Z[d];
      double complex u1[3]={A*B, -(A+B), 1}, u2[3]={C*Dd, -(C+Dd), 1};
      double complex al = u1[1]*u2[2]-u1[2]*u2[1];
      double complex mb = u1[2]*u2[0]-u1[0]*u2[2]; /* coefficient of -(x+y) */
      double complex ga = u1[0]*u2[1]-u1[1]*u2[0];
      /* form: al*xy + mb*(-(x+y)) + ga = 0  -> y = (mb x - ga)/(al x - mb) */
      for(int x=0;x<n;x++){ if(x==a||x==b||x==c||x==d) continue;
        double complex X=Z[x]; double complex den=al*X-mb; if(cabs(den)<1e-9) continue;
        double complex Y=(mb*X-ga)/den; double ang=carg(Y); int j=(int)lround(ang*n/(2*M_PI)); j%=n; if(j<0) j+=n;
        for(int dj=-1;dj<=1;dj++){ int y=((j+dj)%n+n)%n; if(y<=x) continue; if(y==a||y==b||y==c||y==d) continue;
          if(dzero(a,b,c,d,x,y)) cnt++; } }
    }
    hist[cnt]++;
    if(cnt>best){ best=cnt; bestcfg[0]=a; bestcfg[1]=b; bestcfg[2]=c; bestcfg[3]=d; }
  }
  printf("n=%d mode=%d: non-D_n involutions through 2 cycles (a=0 normalised): %lld; P_nd = %d\n", n, mode, ninv, best);
  printf("  histogram of cycle counts:"); for(int i=0;i<=best;i++) if(hist[i]) printf(" %d:%lld", i, hist[i]); printf("\n");
  printf("  example attaining P_nd: cycles {%d,%d},{%d,%d} (exponents of zeta_%d)\n", bestcfg[0],bestcfg[1],bestcfg[2],bestcfg[3], n);
  return 0;
}
