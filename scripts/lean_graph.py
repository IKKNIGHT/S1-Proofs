"""Emit Lean definitions (edge list + BFS distance matrix) for a graph given in graph6."""
import sys, networkx as nx

def emit(g6: str, name: str) -> str:
    G = nx.from_graph6_bytes(g6.encode())
    n = G.number_of_nodes()
    E = sorted((min(u, v), max(u, v)) for u, v in G.edges())
    D = dict(nx.all_pairs_shortest_path_length(G))
    rows = ",\n    ".join("![" + ", ".join(str(D[s][t]) for t in range(n)) + "]" for s in range(n))
    edges = ", ".join(f"({u}, {v})" for u, v in E)
    return f"""/-- Edge list of `{name}` (graph6 `{g6}`). -/
def {name}Edges : List (ℕ × ℕ) := [{edges}]

/-- The graph `{name}` on `Fin {n}`. -/
def {name} : SimpleGraph (Fin {n}) where
  Adj i j := (i.val, j.val) ∈ {name}Edges ∨ (j.val, i.val) ∈ {name}Edges
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel {name}.Adj := fun i j =>
  inferInstanceAs (Decidable ((i.val, j.val) ∈ {name}Edges ∨ (j.val, i.val) ∈ {name}Edges))

/-- BFS distance matrix of `{name}` (certified by `DistCert`). -/
def {name}Dist : Fin {n} → Fin {n} → ℕ := ![
    {rows}]
"""

if __name__ == "__main__":
    print(emit(sys.argv[1], sys.argv[2]))
