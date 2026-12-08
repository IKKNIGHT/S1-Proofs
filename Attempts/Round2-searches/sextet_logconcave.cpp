// enumerate hexagonal systems (simply connected polyhexes) up to H hexagons; compute sextet polynomial; test log-concavity & unimodality
#include <bits/stdc++.h>
using namespace std;
typedef pair<int,int> P; typedef vector<P> Poly;
int DQ[6]={1,-1,0,0,1,-1}, DR[6]={0,0,1,-1,-1,1};
P rot(P a){ // 60 deg rotation in axial: (q,r)->(-r, q+r)
  return P(-a.second, a.first+a.second);}
P refl(P a){ return P(a.second,a.first);} // reflection
Poly norm(Poly p){ int mq=INT_MAX,mr=INT_MAX; for(auto&x:p){mq=min(mq,x.first);mr=min(mr,x.second);} for(auto&x:p){x.first-=mq;x.second-=mr;} sort(p.begin(),p.end()); return p;}
Poly canon(const Poly&p){ Poly best; bool f=true; Poly a=p;
  for(int s=0;s<2;s++){ for(int r=0;r<6;r++){ Poly n=norm(a); if(f||n<best){best=n;f=false;} for(auto&x:a)x=rot(x);} for(auto&x:a)x=refl(x);} return best;}
bool simplyConnected(const Poly&p){ // complement flood fill within bounding box +2 margin
  set<P> s(p.begin(),p.end()); int q0=INT_MAX,q1=INT_MIN,r0=INT_MAX,r1=INT_MIN;
  for(auto&x:p){q0=min(q0,x.first);q1=max(q1,x.first);r0=min(r0,x.second);r1=max(r1,x.second);}
  q0-=2;q1+=2;r0-=2;r1+=2; set<P> vis; deque<P> dq; dq.push_back(P(q0,r0)); vis.insert(P(q0,r0));
  while(!dq.empty()){P c=dq.front();dq.pop_front(); for(int d=0;d<6;d++){P n(c.first+DQ[d],c.second+DR[d]); if(n.first<q0||n.first>q1||n.second<r0||n.second>r1) continue; if(s.count(n)||vis.count(n)) continue; vis.insert(n); dq.push_back(n);}}
  long tot=(long)(q1-q0+1)*(r1-r0+1); return (long)vis.size()+ (long)p.size()==tot; }
int CX[6]={1,0,-1,-1,0,1}, CY[6]={1,2,1,-1,-2,-1};
// graph
int nv; vector<vector<int>> adj; vector<array<int,6>> hv; vector<int> color;
bool pm(const vector<char>&removed){ // perfect matching on remaining vertices (bipartite)
  vector<int> L; for(int v=0;v<nv;v++) if(!removed[v] && color[v]==0) L.push_back(v);
  int cntR=0; for(int v=0;v<nv;v++) if(!removed[v]&&color[v]==1) cntR++;
  if((int)L.size()!=cntR) return false;
  vector<int> mt(nv,-1);
  function<bool(int,vector<char>&)> aug=[&](int u,vector<char>&seen)->bool{ for(int w:adj[u]){ if(removed[w]||seen[w]) continue; seen[w]=1; if(mt[w]<0||aug(mt[w],seen)){mt[w]=u;return true;} } return false; };
  for(int u:L){ vector<char> seen(nv,0); if(!aug(u,seen)) return false; } return true; }
vector<long> sextet(const Poly&p){
  map<P,int> id; nv=0; hv.assign(p.size(),{}); 
  for(size_t i=0;i<p.size();i++){ int cx=2*p[i].first+p[i].second, cy=3*p[i].second; for(int c=0;c<6;c++){P v(cx+CX[c],cy+CY[c]); if(!id.count(v)) id[v]=nv++; hv[i][c]=id[v];}}
  adj.assign(nv,{}); set<P> es; for(auto&h:hv) for(int c=0;c<6;c++){int a=h[c],b=h[(c+1)%6]; if(a>b)swap(a,b); if(es.insert(P(a,b)).second){adj[a].push_back(b);adj[b].push_back(a);}}
  color.assign(nv,-1); color[0]=0; deque<int> dq{0}; while(!dq.empty()){int u=dq.front();dq.pop_front(); for(int w:adj[u]) if(color[w]<0){color[w]=1-color[u];dq.push_back(w);}}
  int H=p.size(); vector<long> s(H+1,0);
  // enumerate sets of pairwise disjoint hexagons via DFS
  vector<char> removed(nv,0); vector<int> chosen;
  function<void(int)> dfs=[&](int i){ if(i==H){ if(pm(removed)) s[chosen.size()]++; return; }
    dfs(i+1); bool ok=true; for(int c=0;c<6;c++) if(removed[hv[i][c]]) ok=false; if(!ok) return;
    for(int c=0;c<6;c++) removed[hv[i][c]]=1; chosen.push_back(i); dfs(i+1); chosen.pop_back(); for(int c=0;c<6;c++) removed[hv[i][c]]=0; };
  dfs(0); while(s.size()>1 && s.back()==0) s.pop_back(); return s; }
int main(int argc,char**argv){ int HMAX=atoi(argv[1]);
  set<Poly> cur; cur.insert(Poly{P(0,0)});
  for(int h=1;h<=HMAX;h++){
    long nsys=0, nlc=0, nuni=0;
    for(auto&p:cur){ if(!simplyConnected(p)) continue; nsys++;
      vector<long> s=sextet(p); bool lc=true, uni=true; 
      for(size_t k=1;k+1<s.size();k++) if(s[k]*s[k] < s[k-1]*s[k+1]) lc=false;
      // unimodal
      size_t k=0; while(k+1<s.size() && s[k+1]>=s[k]) k++; while(k+1<s.size() && s[k+1]<=s[k]) k++; if(k+1<s.size()) uni=false;
      // internal zeros
      if(!lc||!uni){ if(!lc) nlc++; if(!uni) nuni++; printf("h=%d %s%s poly:",h,lc?"":"NOT-LC ",uni?"":"NOT-UNIMODAL "); for(long x:s) printf(" %ld",x); printf(" hexes:"); for(auto&x:p) printf(" (%d,%d)",x.first,x.second); printf("\n"); fflush(stdout);} }
    fprintf(stderr,"h=%d systems=%ld notLC=%ld notUni=%ld\n",h,nsys,nlc,nuni);
    if(h==HMAX) break;
    set<Poly> nxt; for(auto&p:cur){ set<P> s(p.begin(),p.end()); for(auto&x:p) for(int d=0;d<6;d++){P n(x.first+DQ[d],x.second+DR[d]); if(s.count(n)) continue; Poly q=p; q.push_back(n); nxt.insert(canon(q)); } }
    cur.swap(nxt);
  }
}
