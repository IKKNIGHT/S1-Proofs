// Searches for counterexamples to OEIS A281976, A303656, A308734 (Z.-W. Sun) up to N.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned long long u64;
uint8_t *S2; u64 N;
static inline int s2(u64 v){return S2[v>>3]>>(v&7)&1;}
int main(int argc,char**argv){ N=strtoull(argv[1],0,10); int which=atoi(argv[2]);
  S2=calloc(N/8+1,1);
  for(u64 i=0;i*i<=N;i++)for(u64 j=i;i*i+j*j<=N;j++){u64 v=i*i+j*j;S2[v>>3]|=1<<(v&7);}
  u64 bad=0;
  if(which==281976){ // n = a^4 + y^2 + z^2 + w^2 with a^2+24y square
    for(u64 n=0;n<=N;n++){int ok=0;
      for(u64 a=0;a*a*a*a<=n && !ok;a++){u64 r=n-a*a*a*a;
        for(u64 b=a;;b++){u64 t=b*b-a*a; if(t%24)continue; u64 y=t/24; if(y*y>r)break; if(s2(r-y*y)){ok=1;break;}}}
      if(!ok){printf("A281976 COUNTEREXAMPLE n=%llu\n",n);if(++bad>10)break;}}
  } else if(which==303656){
    for(u64 n=2;n<=N;n++){int ok=0;
      for(u64 p3=1;p3<n && !ok;p3*=3)for(u64 p5=1;p3+p5<=n;p5*=5)if(s2(n-p3-p5)){ok=1;break;}
      if(!ok){printf("A303656 COUNTEREXAMPLE n=%llu\n",n);if(++bad>10)break;}}
  } else if(which==308734){
    u64 A[2000];int na=0,nb=0; u64 B[2000];
    for(u64 p2=1;p2*p2<=N;p2*=2){for(u64 p3=p2;p3*p3<=N;p3*=3)A[na++]=p3*p3; for(u64 p5=p2;p5*p5<=N;p5*=5)B[nb++]=p5*p5;}
    for(u64 n=2;n<=N;n++){int ok=0;
      for(int i=0;i<na&&!ok;i++)for(int j=0;j<nb;j++){if(A[i]+B[j]>n)continue; if(s2(n-A[i]-B[j])){ok=1;break;}}
      if(!ok){printf("A308734 COUNTEREXAMPLE n=%llu\n",n);if(++bad>10)break;}}
  }
  fprintf(stderr,"%d done N=%llu bad=%llu\n",which,N,bad);
}
