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

/- A theorem that shows that when moving from a vertex that is
Settled to one that is Unsettled, you need to first
get out of the set S for settled vertices to reach the unsettled vertex. -/

theorem Walk.exit {g : WeightedGraph Vertex} (S : Finset Vertex)
{a u : Vertex} {n : ℕ} (h : Walk g a u n) : a ∈ S → u ∉ S →
∃ x y : Vertex, ∃ w m : ℕ, x ∈ S ∧ y ∉ S ∧ (y, w) ∈ g.outgoing x ∧
 Walk g a x m ∧ m + w ≤ n := by
    sorry

/- The algorithm maintains a state consisting of the graph, the source vertex,
   the set of visited vertices, and the current distances from the source to each vertex.
   At each step, it selects an unvisited vertex with the smallest distance and updates
   the distances to its neighbors. -/

structure StepSpec (st : DijkstraState Vertex) (u : Vertex)
(d' : Vertex → ℕ∞) : Prop where
  u_mem : u ∈ st.graph.vertices
  u_new : u ∉ st.visited
  u_fin : st.distances u ≠ ⊤
  u_least : ∀ v ∈ st.graph.vertices,
  v ∉ st.visited → st.distances u ≤ st.distances v
  d_le : ∀ v, d' v ≤ st.distances v
  d_relax : ∀ v (w : ℕ), (v, w) ∈ st.graph.outgoing u →
  d' v ≤ st.distances u + (w : ℕ∞)
  d_origin : ∀ v, d' v = st.distances v ∨
    ∃ w : ℕ, (v, w) ∈ st.graph.outgoing u ∧ d' v = st.distances u + (w : ℕ∞)

/- The StepSpec -/
/- u_mem : u is a vertex in the graph
   u_new : u is an unvisited vertex
   u_fin : u has a finite distance
   u_least : u has the least finite distance among unvisited vertices
   d_le : the new distances are at most the old distances
   d_relax : the new distances are obtained by relaxing the old
   distances along edges leaving u
   d_origin : the new distances are either the old distances or obtained
   by relaxing along edges leaving u -/

/- The Next function updates the state by marking a vertex as visited
and updating its distance -/
def Next [DecidableEq Vertex] (st : DijkstraState Vertex) (u : Vertex)
    (d' : Vertex → ℕ∞) : DijkstraState Vertex :=
  { st with visited := insert u st.visited, distances := d' }

/- The Step inductive defines the valid transitions in the algorithm
   It uses the StepSpec to ensure each transition is valid
   It also uses the Next function to update the state at  each step-/
inductive Step [DecidableEq Vertex] : DijkstraState Vertex → DijkstraState Vertex → Prop
  | mk (st : DijkstraState Vertex) (u : Vertex) (d' : Vertex → ℕ∞) :
      StepSpec st u d' → Step st (Next st u d')

/-- The definition Done shows that the algorithm is complete.
Used to terminate the loop  -/
def Done (st : DijkstraState Vertex) : Prop :=
  ∀ v ∈ st.graph.vertices, v ∉ st.visited → st.distances v = ⊤

/- Theorem enat_zero_ne_top shows that zero is not equal to top -/

theorem enat_zero_ne_top : (0 : ℕ∞) ≠ ⊤ := by
  first
  | simp
  | exact_mod_cast ENat.coe_ne_top 0

/- Theorem enat_coe_ne_top shows that any finite number n is not equal to the top element -/

theorem enat_coe_ne_top (n : ℕ) : (n : ℕ∞) ≠ ⊤ := by
  first
  | simp
  | exact ENat.coe_ne_top n

/- Theorem enat_top_not_le_coe shows that the top element is not less than or equal to any finite number -/
theorem enat_top_not_le_coe (n : ℕ) : ¬ ((⊤ : ℕ∞) ≤ (n : ℕ∞)) := by
  first
  | simp
  | exact not_le_of_lt (ENat.coe_lt_top n)


/- The Structure Invariant defines the properties
that are maintained throughout the algorithm --/

/- The Invariant structure defines the properties that are maintained throughout the algorithm.
   It ensures that the source vertex is in the graph, the visited vertices are a subset of the graph,
   every finite distance corresponds to a real walk, visited vertices have optimal distances,
   edges out of visited vertices are relaxed, the source has distance zero, and
   vertices with finite distances are either the source or connected to visited vertices. -/

structure Invariant (st : DijkstraState Vertex) : Prop where
  source_mem : st.source ∈ st.graph.vertices
  visited_sub : st.visited ⊆ st.graph.vertices
  /-- every finite distance is the weight of a real walk -/
  sound : ∀ v, st.distances v ≠ ⊤ →
    ∃ n : ℕ, st.distances v = n ∧ Walk st.graph st.source v n
  /-- visited vertices have a distance no larger than any walk: it is optimal -/
  visited_opt : ∀ v ∈ st.visited, ∀ n : ℕ, Walk st.graph st.source v n →
    st.distances v ≤ (n : ℕ∞)
  /-- edges out of visited vertices are already relaxed -/
  closed : ∀ x ∈ st.visited, ∀ y (w : ℕ), (y, w) ∈ st.graph.outgoing x →
    st.distances y ≤ st.distances x + (w : ℕ∞)
  source_zero : st.distances st.source = 0
  source_seen : st.visited.Nonempty → st.source ∈ st.visited
  /-- a vertex with a finite distance is the source or hangs off a visited vertex -/
  frontier : ∀ v, v ∉ st.visited → st.distances v ≠ ⊤ →
    v = st.source ∨ ∃ x ∈ st.visited, ∃ w : ℕ, (v, w) ∈ st.graph.outgoing x

/-! ## Part 1: small arithmetic helper -/

/- The theorem enat_cast_add_le shows that the sum of
two finite numbers is less than or equal to the sum of their casts -/

theorem enat_cast_add_le {m w n : ℕ} (h : m + w ≤ n) :
    (m : ℕ∞) + (w : ℕ∞) ≤ (n : ℕ∞) := by
  first
  | exact_mod_cast h
  | (rw [← Nat.cast_add]; exact_mod_cast h)


/- The theorem invariant_initial shows that the invariant
 holds at the start of the algorithm -/

theorem invariant_initial (g : WeightedGraph Vertex) (s : Vertex) (hs : s ∈ g.vertices) :
    Invariant (InitialState g s) := by
  refine
    { source_mem := ?_
      visited_sub := ?_
      sound := ?_
      visited_opt := ?_
      closed := ?_
      source_zero := ?_
      source_seen := ?_
      frontier := ?_ }
  · -- source_mem
    exact hs
  · -- visited_sub
    show (∅ : Finset Vertex) ⊆ g.vertices
    exact Finset.empty_subset _
  · -- sound
    intro v hv
    by_cases h : v = s
    · refine ⟨0, ?_, ?_⟩
      · show (if v = s then (0 : ℕ∞) else ⊤) = ((0 : ℕ) : ℕ∞)
        simp [h]
      · show Walk g s v 0
        rw [h]
        exact Walk.base
    · exfalso
      apply hv
      show (if v = s then (0 : ℕ∞) else ⊤) = ⊤
      simp [h]
  · -- visited_opt (nothing is visited yet)
    intro v hv
    simp [InitialState] at hv
  · -- closed (nothing is visited yet)
    intro x hx
    simp [InitialState] at hx
  · -- source_zero
    show (if s = s then (0 : ℕ∞) else ⊤) = 0
    simp
  · -- source_seen
    intro h
    simp [InitialState] at h
  · -- frontier
    intro v _ hv
    left
    by_contra h
    apply hv
    have h' : v ≠ s := h
    show (if v = s then (0 : ℕ∞) else ⊤) = ⊤
    simp [h']



/-! ## Part 3: helper lemmas about one step -/


/-- If nothing is visited yet, the vertex chosen is the source. -/
theorem first_is_source {st : DijkstraState Vertex} {u : Vertex} {d' : Vertex → ℕ∞}
    (inv : Invariant st) (hs : StepSpec st u d') (hemp : st.visited = ∅) :
    u = st.source := by
  rcases inv.frontier u hs.u_new hs.u_fin with h | ⟨x, hx, _⟩
  · exact h
  · rw [hemp] at hx
    exact absurd hx (by simp)



/- The theorem least_le_walk shows that the distance to the chosen vertex
 is no larger than the weight of any walk to it. -/
theorem least_le_walk {st : DijkstraState Vertex} {u : Vertex} {d' : Vertex → ℕ∞}
    (inv : Invariant st) (hs : StepSpec st u d') {n : ℕ}
    (hw : Walk st.graph st.source u n) : st.distances u ≤ (n : ℕ∞) := by
  rcases st.visited.eq_empty_or_nonempty with hemp | hne
  · rw [first_is_source inv hs hemp, inv.source_zero]
    exact zero_le
  · have hsrc : st.source ∈ st.visited := inv.source_seen hne
    obtain ⟨x, y, w, m, hx, hy, he, hwx, hle⟩ :=
      Walk.exit st.visited hw hsrc hs.u_new
    have hyV : y ∈ st.graph.vertices := (st.graph.edge_endpoints_mem he).2
    calc st.distances u ≤ st.distances y := hs.u_least y hyV hy
      _ ≤ st.distances x + (w : ℕ∞) := inv.closed x hx y w he
      _ ≤ (m : ℕ∞) + (w : ℕ∞) := add_le_add (inv.visited_opt x hx m hwx) le_rfl
      _ ≤ (n : ℕ∞) := enat_cast_add_le hle


/-- The new distance of the chosen vertex does not change. -/
theorem new_dist_self {st : DijkstraState Vertex} {u : Vertex} {d' : Vertex → ℕ∞}
    (hs : StepSpec st u d') : d' u = st.distances u := by
  apply le_antisymm (hs.d_le u)
  rcases hs.d_origin u with h | ⟨w, _, h⟩
  · exact h.ge
  · rw [h]
    exact le_self_add


/-- Distances of already visited vertices never change. -/
theorem visited_stable {st : DijkstraState Vertex} {u : Vertex} {d' : Vertex → ℕ∞}
    (inv : Invariant st) (hs : StepSpec st u d') {x : Vertex} (hx : x ∈ st.visited) :
    d' x = st.distances x := by
  apply le_antisymm (hs.d_le x)
  rcases hs.d_origin x with h | ⟨w, he, h⟩
  · exact h.ge
  · obtain ⟨n, hn, hwn⟩ := inv.sound u hs.u_fin
    have h1 := inv.visited_opt x hx (n + w) (Walk.step hwn he)
    rw [h, hn]
    first
    | exact_mod_cast h1
    | (rw [← Nat.cast_add]; exact h1)



end Dijkstra
