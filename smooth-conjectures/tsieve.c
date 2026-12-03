// For given r and T: list every t in [1,T] such that 4*t*P+1 could be a perfect square, P = product of the
// first r primes.  Necessary condition used: 4tP+1 is a square modulo each of NQ primes q > 300 (q does not
// divide P for r <= 62).  Survivors are printed as "C r t" and are tested exactly elsewhere.
// 4tP+1 = z^2  <=>  m(m+1) = tP with m = (z-1)/2.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#define NQ 44
#define SEG 16384   /* words per segment */
static int isprime(int n){ if(n<2) return 0; for(int d=2; d*d<=n; d++) if(n%d==0) return 0; return 1; }
int main(int argc,char**argv){
  int r=atoi(argv[1]); uint64_t T=strtoull(argv[2],0,10);
  int pr[100], np=0; for(int c=2; np<r; c++) if(isprime(c)) pr[np++]=c;
  int q[NQ]; uint64_t *pat[NQ]; int nq=0;
  for(int c=307; nq<NQ; c++) if(isprime(c)){
    uint64_t Pm=1; for(int i=0;i<r;i++) Pm=Pm*pr[i]%c;
    uint64_t cc=4*Pm%c;
    char *sq=calloc(c,1); for(int x=0;x<c;x++) sq[(x*x)%c]=1;
    uint64_t *p=calloc(c,8);
    for(int b=0;b<64*c;b++){ int t=b%c; if(sq[(cc*t+1)%c]) p[b>>6]|=1ULL<<(b&63); }
    q[nq]=c; pat[nq]=p; nq++; free(sq);
  }
  static uint64_t seg[SEG]; uint64_t nw=T/64+1, found=0;
  for(uint64_t w0=0; w0<nw; w0+=SEG){
    uint64_t n=nw-w0<SEG?nw-w0:SEG;
    memset(seg,0xff,n*8);
    for(int j=0;j<nq;j++){ uint64_t *p=pat[j]; uint64_t k=w0%q[j]; int qq=q[j];
      for(uint64_t i=0;i<n;i++){ seg[i]&=p[k]; if(++k==(uint64_t)qq) k=0; } }
    for(uint64_t i=0;i<n;i++) while(seg[i]){ int b=__builtin_ctzll(seg[i]); seg[i]&=seg[i]-1;
      uint64_t t=(w0+i)*64+b; if(t>=1 && t<=T){ printf("C %d %llu\n",r,(unsigned long long)t); found++; } }
  }
  printf("D %d %llu %llu\n",r,(unsigned long long)T,(unsigned long long)found);
  return 0; }
