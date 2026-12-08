#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static u64 M;
static inline u64 mul(u64 a,u64 b){ return (u128)a*b%M; }
u64 pw(u64 a,u64 e){u64 r=1%M; while(e){ if(e&1) r=mul(r,a); a=mul(a,a); e>>=1;} return r;}
u64 inv(u64 a){ // M=p^3, phi = p^2(p-1)
  return 0; }
int main(int argc,char**argv){ long B=atol(argv[1]);
  char*comp=calloc(B+1,1); for(long i=2;i*i<=B;i++) if(!comp[i]) for(long j=i*i;j<=B;j+=i) comp[j]=1;
  u64 *pre=malloc(sizeof(u64)*(B+2)); long bad=0, wol=0, checked=0;
  for(long p=5;p<=B;p++){ if(comp[p]) continue; u64 p2=(u64)p*p; M=p2*p;
    // inverses of 1..p-1 mod M via prefix products
    pre[0]=1; for(long k=1;k<p;k++) pre[k]=mul(pre[k-1],k);
    u64 phi=p2*(p-1); u64 iv=pw(pre[p-1],phi-1); // inverse of (p-1)!
    // compute inv(k) backward
    u64 *ik=malloc(sizeof(u64)*p);
    for(long k=p-1;k>=1;k--){ ik[k]=mul(iv,pre[k-1]); iv=mul(iv,k); }
    u64 H=0; int okp=1; for(long k=1;k<=p-2;k++){ H+=ik[k]; if(H>=M) H-=M; if(H%p2==0){ okp=0; printf("p=%ld k=%ld: p^2 | H_k\n",p,k);} }
    H+=ik[p-1]; if(H>=M) H-=M;
    if(H%p2!=0){ printf("p=%ld: Wolstenholme fails?!\n",p); okp=0;}
    if(H==0){ wol++; printf("p=%ld Wolstenholme prime (p^3 | H_{p-1})\n",p);} 
    if(!okp) bad++; checked++; free(ik);
  }
  printf("primes 5..%ld checked=%ld bad=%ld wolstenholme=%ld\n",B,checked,bad,wol); }
