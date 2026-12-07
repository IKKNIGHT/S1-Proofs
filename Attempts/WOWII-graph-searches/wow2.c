// WOWII conjectures 162,169,174,177,180 (Ls-based)
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#define MAXN 12
int n; unsigned adj[MAXN];
static int pc(unsigned x){return __builtin_popcount(x);}
void parse(char*s){ n=s[0]-63; memset(adj,0,sizeof adj); char*p=s+1; int bit=0,val=0;
 for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){val=*p++-63;bit=6;} bit--; if((val>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} } }
unsigned comp(unsigned S,int v){unsigned seen=1u<<v,fr=seen;while(fr){unsigned nf=0;for(unsigned f=fr;f;f&=f-1)nf|=adj[__builtin_ctz(f)]&S;nf&=~seen;seen|=nf;fr=nf;}return seen;}
int conn(unsigned S){ if(!S) return 0; return comp(S,__builtin_ctz(S))==S;}
int bip(unsigned S){unsigned rem=S;while(rem){int v=__builtin_ctz(rem);unsigned A=1u<<v,B=0,fr=A,seen=A;int side=0;
 while(fr){unsigned nf=0;for(unsigned f=fr;f;f&=f-1)nf|=adj[__builtin_ctz(f)]&S;nf&=~seen;if(side==0)B|=nf;else A|=nf;seen|=nf;fr=nf;side^=1;}
 for(unsigned f=A;f;f&=f-1)if(adj[__builtin_ctz(f)]&A)return 0;for(unsigned f=B;f;f&=f-1)if(adj[__builtin_ctz(f)]&B)return 0;rem&=~seen;}return 1;}
int alpha(unsigned S){ if(!S) return 0; int v=__builtin_ctz(S); int a=alpha(S&~(1u<<v)); int b=1+alpha(S&~(1u<<v)&~adj[v]); return a>b?a:b;}
int dist[MAXN][MAXN];
int main(){ char line[256]; long cnt=0;
 while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\n")]=0; parse(line); cnt++; unsigned F=(1u<<n)-1;
  for(int s=0;s<n;s++){for(int t=0;t<n;t++)dist[s][t]=-1;dist[s][s]=0;unsigned seen=1u<<s,fr=seen;int d=0;while(fr){d++;unsigned nf=0;for(unsigned f=fr;f;f&=f-1)nf|=adj[__builtin_ctz(f)];nf&=~seen;for(unsigned f=nf;f;f&=f-1)dist[s][__builtin_ctz(f)]=d;seen|=nf;fr=nf;}}
  int degs[MAXN],mind=99; for(int v=0;v<n;v++){degs[v]=pc(adj[v]);if(degs[v]<mind)mind=degs[v];}
  int sd[MAXN];memcpy(sd,degs,sizeof sd);for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(sd[j]<sd[i]){int t=sd[i];sd[i]=sd[j];sd[j]=t;} int sigma=sd[1];
  // Ls
  int gc=n; for(unsigned S=1;S<=F;S++){int k=pc(S); if(k>=gc)continue; unsigned dom=S; for(unsigned f=S;f;f&=f-1)dom|=adj[__builtin_ctz(f)]; if(dom==F && conn(S)) gc=k;}
  int Ls = (n==2)?2:n-gc;
  int b=0,a=0; for(unsigned S=1;S<=F;S++){int k=pc(S); if(k>b && bip(S)) b=k; if(k>a){int ind=1;for(unsigned f=S;f;f&=f-1)if(adj[__builtin_ctz(f)]&S){ind=0;break;} if(ind)a=k;}}
  int l[MAXN],maxl=0,minl=99; for(int v=0;v<n;v++){l[v]=alpha(adj[v]);if(l[v]>maxl)maxl=l[v];if(l[v]<minl)minl=l[v];}
  int freqminl=0; for(int v=0;v<n;v++) if(l[v]==minl) freqminl++;
  int demax=0,demin=99; for(int v=0;v<n;v++){int c=0;for(int t=0;t<n;t++)if(dist[v][t]%2==0)c++;if(c>demax)demax=c;if(c<demin)demin=c;}
  if(Ls < freqminl*(mind==1?1:0)) printf("C162 %s Ls=%d freq=%d\n",line,Ls,freqminl);
  if(Ls < 1+demax-demin) printf("C169 %s Ls=%d demax=%d demin=%d\n",line,Ls,demax,demin);
  if(Ls+b < n+maxl-1) printf("C174 %s Ls=%d b=%d maxl=%d\n",line,Ls,b,maxl);
  if(Ls+b < 2*a+sigma) printf("C177 %s Ls=%d b=%d a=%d sigma=%d\n",line,Ls,b,a,sigma);
  if(Ls+b < 1+a+demax) printf("C180 %s Ls=%d b=%d a=%d demax=%d\n",line,Ls,b,a,demax);
 }
 fprintf(stderr,"checked %ld\n",cnt);}
