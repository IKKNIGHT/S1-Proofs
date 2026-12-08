#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MX 24
int n, adj[MX][MX], D[MX][MX], diam;
void parse(char*s){ n=s[0]-63; memset(adj,0,sizeof adj); char*p=s+1; int bits=0,val=0;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bits==0){val=*p++-63;bits=6;} bits--; if((val>>bits)&1){adj[i][j]=adj[j][i]=1;} } }
void dist(){ for(int i=0;i<n;i++){ for(int j=0;j<n;j++)D[i][j]=-1; D[i][i]=0; int q[MX],h=0,t=0;q[t++]=i;
  while(h<t){int u=q[h++]; for(int v=0;v<n;v++) if(adj[u][v]&&D[i][v]<0){D[i][v]=D[i][u]+1;q[t++]=v;}}}}
int resolving(unsigned m){ unsigned long long sig[MX];
  for(int v=0;v<n;v++){ unsigned long long s=0; int cnt[MX]={0};
    for(int w=0;w<n;w++) if(m>>w&1) cnt[D[v][w]]++;
    for(int d=0;d<=diam;d++) s=s*(n+1)+cnt[d];
    sig[v]=s; for(int u=0;u<v;u++) if(sig[u]==s) return 0; }
  return 1; }
int main(){ char line[256]; long cnt=0,fin=0,viol=0;
  while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; parse(line); dist(); diam=0;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++) if(D[i][j]>diam)diam=D[i][j];
    cnt++; unsigned full=(1u<<n)-1; if(!resolving(full)) { // V not resolving; md might still be finite via smaller W
    }
    int best=-1;
    for(int k=1;k<=n && best<0;k++){ unsigned m=(1u<<k)-1; while(m<=full){ if(resolving(m)){best=k;break;} unsigned c=m&-m,r=m+c; m=(((r^m)>>2)/c)|r; } }
    if(best>0) fin++;
    if(best==n){ viol++; printf("md=n: %s n=%d\n",line,n); fflush(stdout);} }
  fprintf(stderr,"graphs=%ld finite=%ld md=n:%ld\n",cnt,fin,viol); }
