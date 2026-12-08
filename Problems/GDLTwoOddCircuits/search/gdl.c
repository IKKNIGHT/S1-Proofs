#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n, nc, len[64], start[64], lab[64], used[64], dused[128];
long nodes;
// vertices numbered consecutively; circuit c has vertices start[c]..start[c]+len[c]-1, arcs i->i+1 and last->first
int circ_of[64];
int rec(int v){
  if(v==n) return 1;
  if(++nodes > 2000000000L) return -1;
  int c=circ_of[v];
  for(int x=1;x<=n;x++){ if(used[x]) continue;
    int d1=0,d2=0,ok=1;
    if(v>start[c]){ d1=x-lab[v-1]+n; if(dused[d1]) ok=0; }
    if(ok && v==start[c]+len[c]-1){ d2=lab[start[c]]-x+n; if(dused[d2]|| d2==d1) ok=0; }
    if(!ok) continue;
    used[x]=1; if(d1) dused[d1]=1; if(d2) dused[d2]=1; lab[v]=x;
    int r=rec(v+1);
    if(r) return r;
    used[x]=0; if(d1) dused[d1]=0; if(d2) dused[d2]=0;
  }
  return 0;
}
int main(int argc,char**argv){
  nc=argc-1; n=0;
  for(int i=0;i<nc;i++){len[i]=atoi(argv[i+1]); start[i]=n; for(int j=0;j<len[i];j++) circ_of[n+j]=i; n+=len[i];}
  int r=rec(0);
  printf("%s", r==1?"YES":(r==0?"NO":"TIMEOUT"));
  for(int i=0;i<nc;i++) printf(" %d",len[i]);
  if(r==1){printf(" :"); for(int i=0;i<n;i++) printf(" %d",lab[i]);}
  printf("\n");
}
