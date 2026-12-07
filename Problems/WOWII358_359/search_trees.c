// Exhaustive search over trees (nauty gentreeg | copyg -g) for Graffiti.pc total-domination
// conjectures 348-365. Only the 358/359 checks are used in the write-up; the other readings are
// reconstructed from a garbled copy of the list and were not relied on.
// Usage: for k in $(seq 3 20); do nauty-gentreeg -q $k | nauty-copyg -gq | ./search_trees; done
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#define MAXN 32
int n; unsigned adj[MAXN];
static int pc(unsigned x){return __builtin_popcount(x);}
void parse(char*s){ n=s[0]-63; memset(adj,0,sizeof adj); char*p=s+1; int bit=0,val=0;
 for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){val=*p++-63;bit=6;} bit--; if((val>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} } }
unsigned comp1(unsigned S,int v){unsigned seen=1u<<v,fr=seen;while(fr){unsigned nf=0;for(unsigned f=fr;f;f&=f-1)nf|=adj[__builtin_ctz(f)]&S;nf&=~seen;seen|=nf;fr=nf;}return seen;}
int ncomp(unsigned S){int c=0;while(S){S&=~comp1(S,__builtin_ctz(S));c++;}return c;}
int maxcomp(unsigned S){int m=0;while(S){unsigned C=comp1(S,__builtin_ctz(S));if(pc(C)>m)m=pc(C);S&=~C;}return m;}
int isol(unsigned S){int c=0;for(unsigned f=S;f;f&=f-1)if(!(adj[__builtin_ctz(f)]&S))c++;return c;}
int edges(unsigned S){int e=0;for(unsigned f=S;f;f&=f-1)e+=pc(adj[__builtin_ctz(f)]&S);return e/2;}
int dist[MAXN][MAXN];
#define INF 1000
int dp[MAXN][2][2]; int par[MAXN];
void dfs(int v,int p){ par[v]=p;
 // init: not in D / in D, not dominated
 int best[2][2]; best[0][0]=0;best[0][1]=INF;best[1][0]=1;best[1][1]=INF;
 for(unsigned f=adj[v];f;f&=f-1){int c=__builtin_ctz(f); if(c==p)continue; dfs(c,v);
  int nb[2][2]; for(int a=0;a<2;a++)for(int b=0;b<2;b++)nb[a][b]=INF;
  for(int a=0;a<2;a++)for(int b=0;b<2;b++){ if(best[a][b]>=INF)continue;
   for(int ci=0;ci<2;ci++)for(int cd=0;cd<2;cd++){ int val=dp[c][ci][cd]; if(val>=INF)continue;
     if(!cd && !a) continue; // child must be dominated by its children or by v
     int nbb=b|ci; int t=best[a][b]+val; if(t<nb[a][nbb])nb[a][nbb]=t; } }
  memcpy(best,nb,sizeof best);}
 memcpy(dp[v],best,sizeof best);}
int gammat(){ dfs(0,-1); int a=dp[0][0][1],b=dp[0][1][1]; return a<b?a:b;}
int main(){ char line[256]; long cnt=0;
 while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\n")]=0; parse(line); cnt++; if(n<3)continue; unsigned F=(n==32)?~0u:((1u<<n)-1);
  for(int s=0;s<n;s++){for(int t=0;t<n;t++)dist[s][t]=-1;dist[s][s]=0;unsigned seen=1u<<s,fr=seen;int d=0;while(fr){d++;unsigned nf=0;for(unsigned f=fr;f;f&=f-1)nf|=adj[__builtin_ctz(f)];nf&=~seen;for(unsigned f=nf;f;f&=f-1)dist[s][__builtin_ctz(f)]=d;seen|=nf;fr=nf;}}
  unsigned L=0,S=0,D2=0,M=0,C=0; int maxd=0,rad=99,ecc[MAXN];
  for(int v=0;v<n;v++){int d=pc(adj[v]);if(d==1)L|=1u<<v;if(d==2)D2|=1u<<v;if(d>maxd)maxd=d;ecc[v]=0;for(int t=0;t<n;t++)if(dist[v][t]>ecc[v])ecc[v]=dist[v][t];if(ecc[v]<rad)rad=ecc[v];}
  for(int v=0;v<n;v++){if(pc(adj[v])==maxd)M|=1u<<v;if(adj[v]&L)S|=1u<<v;if(ecc[v]==rad)C|=1u<<v;}
  int eccC=0; for(int v=0;v<n;v++){int m=99;for(int c=0;c<n;c++)if((C>>c&1)&&dist[v][c]<m)m=dist[v][c];if(m>eccC)eccC=m;}
  unsigned ND2=0; for(unsigned f=D2;f;f&=f-1)ND2|=adj[__builtin_ctz(f)];
  int gt=gammat();
  double r348=2.0/3*pc(ND2&~D2);
  double r351=ncomp(S|L)+ncomp(ND2|D2);
  double r353=ncomp(D2)+0.5*maxcomp(M);
  double r354=0.5*pc(C)*ncomp(ND2);
  double r358=0.5*eccC+isol(S);
  double r359=0.5*eccC+ncomp(S|L);
  double r361=isol(S)+pc(C);
  double r362=ncomp(S|L)+(1.0+rad)/3;
  double r364=0;
  double r365=isol(S)+edges(D2)/3.0;
  double r[]={r348,r351,r353,r354,r358,r359,r361,r362,r364,r365}; int id[]={348,351,353,354,358,359,361,362,364,365};
  for(int i=0;i<10;i++) if(gt < r[i]-1e-9) printf("C%d %s n=%d gt=%d rhs=%.3f\n",id[i],line,n,gt,r[i]);
 }
 fprintf(stderr,"checked %ld\n",cnt);}
