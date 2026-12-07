import Mathlib

/-  Dijkstra's shortest path Algorithm: The project aims to prove
the correctness of the algorithm by showng that the invariant conditions hold at each step.
-/

-- We start by defining the definitions


namespace Dijkstra

variable {Vertex : Type} [DecidableEq Vertex]

/-- A finite directed graph with natural-number (No negative weights) edge weights. -/
structure WeightedGraph (Vertex) where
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

structure DijkstraState (Vertex) where
 graph : WeightedGraph Vertex
 source : Vertex
 visited  : Finset Vertex
 distances : Vertex → ℕ∞

def InitialState (g : WeightedGraph Vertex) (s : Vertex)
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

def Neighbors (g : WeightedGraph Vertex) (v : Vertex)
: List Vertex :=
 (g.outgoing v).map (fun edge => edge.1)
/-(This function takes a (vertex, edge) pair for each outgoing edge of a vertex
and returns the target vertex as its neighbor )-/

/- Calculate the distance from one vertix to another  -/

inductive Walk (g : WeightedGraph Vertex) : Vertex → Vertex → ℕ → Prop
    | base {v : Vertex} : Walk g v v 0
    | step {a b c : Vertex} {x y: ℕ} :
  Walk g a b x → (c, y) ∈ g.outgoing b → Walk g a c (x + y)

/-Calculate the shortest distance from the source to each univisited vertex-/

def ShortestDistance (g : WeightedGraph Vertex) (s v : Vertex)
 (n : ℕ) : Prop :=
 Walk g s v n ∧  ∀ m, Walk g s v m → n ≤ m

/-n is the minumum distance from s to v-/

/-A theroem that shows that if a to b exists and
 b to c also exists then a to c also exists -/

theorem Walk.append_edge {g : WeightedGraph Vertex} {a b c : Vertex} {x y : ℕ}
  (h1 : Walk g a b x) (h2 : (c, y) ∈ g.outgoing b) :
  Walk g a c (x + y) :=
  Walk.step h1 h2














end Dijkstra
