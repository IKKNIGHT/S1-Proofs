#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define V 6
#define E 15
int eu[E],ev[E]; int trees[2000],nt=0; int dec[200000][3]; int nd=0;
int istree(int m){ int p[V]; for(int i=0;i<V;i++)p[i]=i; int c=0;
  for(int e=0;e<E;e++) if(m>>e&1){ int a=eu[e],b=ev[e]; while(p[a]!=a)a=p[a]; while(p[b]!=b)b=p[b]; if(a==b) return 0; p[a]=b; c++;}
  return c==V-1; }
int col[E], ncol, cnt[E];
int ok(){ // exists balanced decomposition
  for(int c=0;c<ncol;c++){cnt[c]=0;} for(int e=0;e<E;e++)cnt[col[e]]++;
  int lo[E],hi[E]; for(int c=0;c<ncol;c++){lo[c]=cnt[c]/3; hi[c]=(cnt[c]+2)/3;}
  for(int d=0;d<nd;d++){ int good=1;
    for(int t=0;t<3&&good;t++){ int cc[E]={0}; for(int e=0;e<E;e++) if(dec[d][t]>>e&1) cc[col[e]]++;
      for(int c=0;c<ncol;c++) if(cc[c]<lo[c]||cc[c]>hi[c]){good=0;break;} }
    if(good) return 1; }
  return 0; }
int main(int argc,char**argv){ int k=0; for(int i=0;i<V;i++)for(int j=i+1;j<V;j++){eu[k]=i;ev[k]=j;k++;}
  for(int m=0;m<(1<<E);m++) if(__builtin_popcount(m)==5 && istree(m)) trees[nt++]=m;
  int full=(1<<E)-1;
  for(int a=0;a<nt;a++)for(int b=a+1;b<nt;b++) if(!(trees[a]&trees[b])){ int r=full^trees[a]^trees[b]; if(istree(r) && r>trees[b]){dec[nd][0]=trees[a];dec[nd][1]=trees[b];dec[nd][2]=r;nd++;}}
  fprintf(stderr,"trees=%d decs=%d\n",nt,nd);
  srand(atoi(argv[1])); long tested=0;
  for(;;){ ncol=2+rand()%14; for(int e=0;e<E;e++) col[e]=rand()%ncol;
    // compress colors
    int map[E]; for(int c=0;c<E;c++)map[c]=-1; int nc=0; for(int e=0;e<E;e++){ if(map[col[e]]<0) map[col[e]]=nc++; col[e]=map[col[e]];} ncol=nc;
    tested++;
    if(!ok()){ printf("COUNTEREXAMPLE ncol=%d:",ncol); for(int e=0;e<E;e++) printf(" %d",col[e]); printf("\n"); fflush(stdout); }
    if(tested%100000==0){fprintf(stderr,"tested %ld\n",tested);} if(tested>=2000000) break;
  }
}
