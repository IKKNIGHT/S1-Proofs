import networkx as nx, itertools, sys
g6=sys.argv[1].encode()
G=nx.from_graph6_bytes(g6)
n=G.number_of_nodes(); assert nx.is_tree(G)
print("n",n,"edges",sorted(G.edges()))
deg=dict(G.degree())
L={v for v in G if deg[v]==1}
S={v for v in G if any(u in L for u in G[v])}
ecc=nx.eccentricity(G); rad=min(ecc.values()); C={v for v in G if ecc[v]==rad}
eccC=max(min(nx.shortest_path_length(G,v,c) for c in C) for v in G)
isoS=sum(1 for v in S if not any(u in S for u in G[v]))
compSL=nx.number_connected_components(G.subgraph(S|L))
print("L",sorted(L),"S",sorted(S),"C",sorted(C),"rad",rad,"eccC",eccC,"isolates<S>",isoS,"comp<S∪L>",compSL)
# brute-force total domination number
nbr=[0]*n
for u,v in G.edges(): nbr[u]|=1<<v; nbr[v]|=1<<u
full=(1<<n)-1
best=None
for k in range(1,n+1):
    for D in itertools.combinations(range(n),k):
        m=0
        for d in D: m|=nbr[d]
        if m==full: best=D;break
    if best: break
print("gamma_t",len(best),"witness",best)
print("358 rhs (eccC):",eccC/2+isoS," (rad):",rad/2+isoS)
print("359 rhs (eccC):",eccC/2+compSL," (rad):",rad/2+compSL)
