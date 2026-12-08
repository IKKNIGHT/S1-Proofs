#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MV 16
#define ME 128
// multigraph as edge classes (u,v,mult), u!=v
typedef struct { int n, ne; int u[ME],v[ME],k[ME]; } MG;
static int net[MV], rem[MV]; // rem = number of edge classes still unassigned incident
static int has_flow_rec(MG*g,int i){
  if(i==g->ne){ for(int x=0;x<g->n;x++) if(((net[x]%3)+3)%3) return 0; return 1; }
  int u=g->u[i],v=g->v[i],k=g->k[i];
  rem[u]--; rem[v]--;
  for(int j=0;j<=k;j++){ int d=2*j-k; net[u]+=d; net[v]-=d;
    int ok=1; if(rem[u]==0 && ((net[u]%3)+3)%3) ok=0; if(rem[v]==0 && ((net[v]%3)+3)%3) ok=0;
    if(ok && has_flow_rec(g,i+1)){ net[u]-=d; net[v]+=d; rem[u]++; rem[v]++; return 1; }
    net[u]-=d; net[v]+=d; }
  rem[u]++; rem[v]++; return 0;
}
// Note: any vertex with zero edges: net 0 fine. Nowhere-zero Z3 flow <-> mod-3 orientation (each edge gets value +-1).
int has_flow(MG*g){ memset(net,0,sizeof net); memset(rem,0,sizeof rem);
  for(int i=0;i<g->ne;i++){rem[g->u[i]]++;rem[g->v[i]]++;}
  return has_flow_rec(g,0); }
void contract(MG*g,int i,MG*h){ // contract one edge of class i: merge v into u, remaining parallel edges become loops (deleted; loops don't affect Z3 flow existence)
  int a=g->u[i], b=g->v[i]; int map[MV]; int c=0; for(int x=0;x<g->n;x++){ if(x==b) continue; map[x]=c++; } map[b]=map[a];
  h->n=g->n-1; h->ne=0; int K[MV][MV]; memset(K,0,sizeof K);
  for(int j=0;j<g->ne;j++){ int x=map[g->u[j]],y=map[g->v[j]]; if(x==y) continue; if(x>y){int t=x;x=y;y=t;} K[x][y]+=g->k[j]; }
  for(int x=0;x<h->n;x++)for(int y=x+1;y<h->n;y++) if(K[x][y]){h->u[h->ne]=x;h->v[h->ne]=y;h->k[h->ne]=K[x][y];h->ne++;}
}
int main(int argc,char**argv){
  int n,m; long cnt=0,crit=0; 
  while(scanf("%d %d",&n,&m)==2){ MG g; g.n=n; g.ne=m; int tot=0;
    for(int i=0;i<m;i++){ scanf("%d %d %d",&g.u[i],&g.v[i],&g.k[i]); tot+=g.k[i]; }
    cnt++;
    if(has_flow(&g)) continue;
    int critical=1;
    for(int i=0;i<m && critical;i++){ MG h; contract(&g,i,&h); if(!has_flow(&h)) critical=0; }
    if(critical){ crit++; int bound=3*n-8;
      printf("%s n=%d edges=%d 3n-8=%d :", tot>bound&&n>=7?"VIOLATION":"crit", n, tot, bound);
      for(int i=0;i<m;i++) printf(" %d-%d^%d",g.u[i],g.v[i],g.k[i]); printf("\n"); fflush(stdout);}
  }
  fprintf(stderr,"graphs=%ld critical=%ld\n",cnt,crit);
}
