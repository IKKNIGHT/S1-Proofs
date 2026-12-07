// Exhaustive checker for WOWII conjectures 40, 84, 133, 189, 199 on graph6 input (n<=12)
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#define MAXN 12
int n; unsigned adj[MAXN];
static int pc(unsigned x){return __builtin_popcount(x);}
int parse(char*s){ n=s[0]-63; memset(adj,0,sizeof adj); int k=0; char*p=s+1; int bit=0; int val=0;
 for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){val=*p++-63;bit=6;} bit--; if((val>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} } return n;}
unsigned comp(unsigned S,int v){unsigned seen=1u<<v,fr=seen;while(fr){unsigned nf=0;for(unsigned f=fr;f;f&=f-1){int u=__builtin_ctz(f);nf|=adj[u]&S;}nf&=~seen;seen|=nf;fr=nf;}return seen;}
int ncomp(unsigned S){int c=0;while(S){int v=__builtin_ctz(S);S&=~comp(S,v);c++;}return c;}
int edges(unsigned S){int e=0;for(unsigned f=S;f;f&=f-1){int u=__builtin_ctz(f);e+=pc(adj[u]&S);}return e/2;}
int bip(unsigned S){ // 2-colour
 unsigned rem=S; while(rem){int v=__builtin_ctz(rem);unsigned A=1u<<v,B=0,fr=A,seen=A;int side=0;
  while(fr){unsigned nf=0;for(unsigned f=fr;f;f&=f-1){int u=__builtin_ctz(f);nf|=adj[u]&S;}
   if(side==0){ if(nf&A) return 0; } else { if(nf&B) return 0; }
   nf&=~seen; if(side==0)B|=nf; else A|=nf; seen|=nf; fr=nf; side^=1; }
  // check no edges within A or B
  for(unsigned f=A;f;f&=f-1){if(adj[__builtin_ctz(f)]&A)return 0;}
  for(unsigned f=B;f;f&=f-1){if(adj[__builtin_ctz(f)]&B)return 0;}
  rem&=~seen;} return 1;}
int dist[MAXN][MAXN];
unsigned char hpend[1<<MAXN][MAXN]; // hamiltonian path in G[S] ending at v
int hp[1<<MAXN]; int pcov[1<<MAXN];
int alpha(unsigned S){ if(!S) return 0; int v=__builtin_ctz(S); int a=alpha(S&~(1u<<v)); int b=1+alpha(S&~(1u<<v)&~adj[v]); return a>b?a:b;}
int main(int argc,char**argv){ char line[256]; long cnt=0; int which=argc>1?atoi(argv[1]):0;
 while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\n")]=0; parse(line); cnt++; unsigned F=(1u<<n)-1;
  // distances
  for(int s=0;s<n;s++){for(int t=0;t<n;t++)dist[s][t]=-1;dist[s][s]=0;unsigned seen=1u<<s,fr=seen;int d=0;while(fr){d++;unsigned nf=0;for(unsigned f=fr;f;f&=f-1)nf|=adj[__builtin_ctz(f)];nf&=~seen;for(unsigned f=nf;f;f&=f-1)dist[s][__builtin_ctz(f)]=d;seen|=nf;fr=nf;}}
  int rad=99,mindeg=99; int degs[MAXN]; for(int v=0;v<n;v++){int e=0;for(int t=0;t<n;t++)if(dist[v][t]>e)e=dist[v][t];if(e<rad)rad=e;degs[v]=pc(adj[v]);if(degs[v]<mindeg)mindeg=degs[v];}
  int tree=0,forest=0,bmax=0,path=0;
  for(unsigned S=1;S<=F;S++){int k=pc(S),e=edges(S),c=ncomp(S);
   if(e==k-c){ if(k>forest)forest=k; if(c==1){ if(k>tree)tree=k; int ok=1; for(unsigned f=S;f;f&=f-1) if(pc(adj[__builtin_ctz(f)]&S)>2){ok=0;break;} if(ok&&k>path)path=k; } if(k>bmax)bmax=k; }
   else if(k>bmax && bip(S)) bmax=k; }
  // hamiltonian path DP
  for(unsigned S=1;S<=F;S++){hp[S]=0;for(int v=0;v<n;v++){hpend[S][v]=0;if(!(S>>v&1))continue;unsigned R=S&~(1u<<v);if(!R){hpend[S][v]=1;}else{for(unsigned f=adj[v]&R;f;f&=f-1)if(hpend[R][__builtin_ctz(f)]){hpend[S][v]=1;break;}} if(hpend[S][v])hp[S]=1;}}
  int hamp=hp[F];
  // path cover
  int p=0; if(which==0||which==40){pcov[0]=0; for(unsigned S=1;S<=F;S++){int low=__builtin_ctz(S);unsigned R=S&~(1u<<low);int best=99; for(unsigned T=R;;T=(T-1)&R){unsigned P=T|(1u<<low); if(hp[P]&&pcov[S&~P]+1<best)best=pcov[S&~P]+1; if(T==0)break;} pcov[S]=best;} p=pcov[F];}
  // vertex connectivity
  int kappa=n-1; if(which<=1||which==199) for(unsigned S=0;S<F;S++){int k=pc(S);if(k>=kappa)continue;unsigned C=F&~S; if(ncomp(C)>1)kappa=k;}
  // distEven, second smallest degree
  int de=0; for(int v=0;v<n;v++){int c=0;for(int t=0;t<n;t++)if(dist[v][t]%2==0)c++;if(c>de)de=c;}
  int sd[MAXN];memcpy(sd,degs,sizeof sd);for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(sd[j]<sd[i]){int t=sd[i];sd[i]=sd[j];sd[j]=t;} int sigma=sd[1];
  // l
  double lsum=0; for(int v=0;v<n;v++)lsum+=alpha(adj[v]); double l=lsum/n;
  int c4=0; for(int a=0;a<n&&!c4;a++)for(int c=a+1;c<n&&!c4;c++)if(pc(adj[a]&adj[c])>=2)c4=1;
  // checks
  if(which==0||which==1||which==84){ if(mindeg>0 && 2.0*rad/mindeg > tree+1e-9) printf("C84 %s rad=%d d=%d tree=%d\n",line,rad,mindeg,tree);}
  if(which==0||which==1||which==133){ double rhs=rad+(c4?1.0:l); if(rhs>path+1e-9) printf("C133 %s rad=%d l=%.3f c4=%d path=%d\n",line,rad,l,c4,path);}
  if(which==0||which==1||which==189){ if(de<=1+sigma && !hamp) printf("C189 %s de=%d sigma=%d\n",line,de,sigma);}
  if(which==0||which==1||which==199){ if(tree-2<=kappa && !hamp) printf("C199 %s tree=%d kappa=%d\n",line,tree,kappa);}
  if(which==0||which==40){ int r=(p+bmax+1+1)/2; if(r>forest) printf("C40 %s p=%d b=%d f=%d\n",line,p,bmax,forest);}
 }
 fprintf(stderr,"checked %ld\n",cnt);}
