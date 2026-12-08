#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64;
int G, R; u64 all[20000]; int nall=0;
int gcd(int a,int b){ if(a<0)a=-a; if(b<0)b=-b; while(b){int t=a%b;a=b;b=t;} return a;}
u64 E[64]; int m;
int best;
void nu_rec(int i,u64 used,int c){ if(c+(m-i)<=best) return; if(i==m){ if(c>best)best=c; return;} if(!(E[i]&used)) nu_rec(i+1,used|E[i],c+1); nu_rec(i+1,used,c); }
int nu(){best=0; nu_rec(0,0,0); return best;}
int tbest;
void tau_rec(u64 hit,int c){ if(c>=tbest) return; int i; for(i=0;i<m;i++) if(!(E[i]&hit)) break; if(i==m){tbest=c;return;}
  u64 e=E[i]; while(e){ int b=__builtin_ctzll(e); e&=e-1; tau_rec(hit|(1ULL<<b),c+1);} }
int tau(){ tbest=1000; tau_rec(0,0); return tbest; }
int main(int argc,char**argv){ G=atoi(argv[1]); R=atoi(argv[2]); srand(atoi(argv[3]));
  // all segments of R consecutive lattice points with primitive direction
  for(int x=0;x<G;x++)for(int y=0;y<G;y++) for(int dx=-G;dx<=G;dx++)for(int dy=0;dy<=G;dy++){ if(dy==0&&dx<=0) continue; if(gcd(dx,dy)!=1) continue;
     int ex=x+(R-1)*dx, ey=y+(R-1)*dy; if(ex<0||ex>=G||ey<0||ey>=G) continue; u64 s=0; for(int k=0;k<R;k++) s|=1ULL<<((x+k*dx)*G+(y+k*dy)); all[nall++]=s; }
  fprintf(stderr,"segments=%d\n",nall);
  int record=-100;
  for(long it=0;;it++){ m=2+rand()%10; for(int i=0;i<m;i++) E[i]=all[rand()%nall];
    int t=tau(), n=nu(); int sc=t-(R-1)*n;
    for(int step=0;step<300;step++){ int i=rand()%m; u64 old=E[i]; int om=m;
      int mv=rand()%3; if(mv==0) E[i]=all[rand()%nall]; else if(mv==1 && m<40){E[m++]=all[rand()%nall];} else if(m>2){E[i]=E[m-1];m--;}
      int t2=tau(), n2=nu(); int sc2=t2-(R-1)*n2;
      if(sc2>=sc || rand()%50==0){sc=sc2;t=t2;n=n2;} else { if(mv==0) E[i]=old; else if(mv==1) m--; else { E[m]=E[i]; E[i]=old; m=om; } }
    }
    if(sc>record){record=sc; printf("score=%d tau=%d nu=%d m=%d :",sc,t,n,m); for(int i=0;i<m;i++) printf(" %llx",E[i]); printf("\n"); fflush(stdout);}
    if(it%2000==0) fprintf(stderr,"it %ld record %d\n",it,record);
  }
}
