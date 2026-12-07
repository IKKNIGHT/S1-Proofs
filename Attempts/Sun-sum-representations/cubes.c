// Search counterexamples to Sun's conjectures (A262824, A262880):
// n = Q(w) + a*x^3 + b*y^3 + c*z^k ; Q(w) = s*w^2 or triangular.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned long long u64;
int main(int argc,char**argv){
  u64 N=strtoull(argv[1],0,10); int qtype=atoi(argv[2]); // 0: s*w^2, 1: triangular w>=1 (start), 2: triangular w>=0
  int s=atoi(argv[3]); int a=atoi(argv[4]),b=atoi(argv[5]),c=atoi(argv[6]),k=atoi(argv[7]); // terms a x^3 + b y^3 + c z^k
  uint8_t *T=calloc(N/8+1,1);
  for(u64 x=0;a*x*x*x<=N;x++)for(u64 y=0;a*x*x*x+b*y*y*y<=N;y++){u64 base=a*x*x*x+b*y*y*y;
    for(u64 z=0;;z++){u64 zk=1;for(int i=0;i<k;i++)zk*=z; u64 v=base+c*zk; if(v>N)break; T[v>>3]|=1<<(v&7); if(z>0 && c*zk==0)break;}}
  u64 bad=0;
  for(u64 n=(qtype==1?1:0);n<=N;n++){ int ok=0;
    for(u64 w=(qtype==1?1:0);;w++){u64 q=(qtype==0)?s*w*w:w*(w+1)/2; if(q>n)break; u64 r=n-q; if(T[r>>3]>>(r&7)&1){ok=1;break;}}
    if(!ok){printf("COUNTEREXAMPLE n=%llu\n",n);fflush(stdout); if(++bad>20)break;}
  }
  fprintf(stderr,"done N=%llu bad=%llu\n",N,bad);
}
