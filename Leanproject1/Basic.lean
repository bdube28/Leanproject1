import Mathlib

/-  Dijkstra's shortest path Algorithm: The project aims to prove
the correctness of the algorithm by showng that the invariant conditions hold at each step.
-/

-- We start by defining the definitions


namespace Dijkstra

/-- A finite directed graph with natural-number (No negative weights) edge weights. -/
structure WeightedGraph (Vertex : Type) where
  vertices : Finset Vertex
  outgoing : Vertex → List (Vertex × Nat)
  edge_endpoints_mem :
    ∀ {source target weight},
      (target, weight) ∈ outgoing source →
      source ∈ vertices ∧ target ∈ vertices

/- Vertices: The finite set of all the vertices in the Weightedgraph.
   Outgoing: A function that maps each sources vertex to a list of its outgoing edges
   and returns a tuple of (target vertex, weight)
   Edge_endpoints_mem: A property or proof ensuring that the endpoints of each edge
   are in the vertex set (It shows that both the source and the target are in the vertex set) -/

/- Labelling the vertices as visited nodes or unvisited nodes -/

structure DijkstraState (Vertex : Type) where
 graph: WeightedGraph Vertex
 source: Vertex
 visited  : Finset Vertex
 distances : Vertex → ℕ∞

def InitialState {Vertex : Type} [DecidableEq Vertex] (g : WeightedGraph Vertex) (s : Vertex)
: DijkstraState Vertex :=
  { graph := g,
    source := s,
    visited := ∅,
    distances := fun v => if v = s then 0 else ⊤}
/- InitialState definition:
   graph: The weighted graph is initialied to the input graph g
   source: The source vertex is initialized to the input vertex s
   visited : The visited nodes are set to an empty set
   unvisited : All the unvisited nodes in graph g
   distances: The distance from source s to itself is 0, and
   the distance to all the other nodes from s is set to a top value T which represents infinity.
    -/

def Neighbors {Vertex : Type} (g : WeightedGraph Vertex) (v : Vertex)
: List Vertex :=
 (g.outgoing v).map (fun edge => edge.1)
/-(This function takes a (vertex, edge) pair for each outgoing edge of a vertex
and returns the target vertex as its neighbor )-/

/- Calculate the distance from the source to each unvisited vertex -/


end Dijkstra
