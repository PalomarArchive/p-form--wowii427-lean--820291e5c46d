/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Daniel Huang.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Challenge: WOWII Conjecture 427 (corrected form) is false

Conjecture 427 of E. DeLaViña's *Written on the Wall II* (announced Dec. 8, 2010; `C` and `P`
fixed on Nov. 2, 2026) states: let `G` be a connected graph on `n > 3` vertices, `C` the set of cut
vertices and `P` the set of pendant vertices. Then
`i(G) ≤ |E(C, V - C)| + FLOOR[(2/3)|E(G[V - N(P)])|]`, where `i(G)` is the independent
domination number and `N(P)` is the set of vertices adjacent to a pendant vertex.

The challenge is the negation of that statement. It is copied verbatim from
`FormalConjectures/WrittenOnTheWallII/GraphConjecture427.lean` as proposed in
google-deepmind/formal-conjectures PR #8700, and `IsDominating` and `pendantVertices` are copied
verbatim from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/{Domination,
WellTotallyDominated}.lean` (The Formal Conjectures Authors, Apache-2.0). Only the import,
attributes and test examples are left out. The `sorry` marks the statement to be proved; it is not
a proof.
-/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

/-- A set `D` is a dominating set for `G` if every vertex of `G` is either in
`D` or adjacent to a vertex of `D`. -/
def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

end SimpleGraph

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The set of pendant vertices (leaves) of `G`: vertices of degree 1. -/
noncomputable def pendantVertices (G : SimpleGraph α) [DecidableRel G.Adj] : Finset α :=
  Finset.univ.filter (fun v => G.degree v = 1)

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture427

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `v` is a cut vertex of `G`: some two vertices other than `v` are joined only by walks
through `v`. For a connected graph, this says that deleting `v` disconnects `G`. -/
def IsCutVertex (G : SimpleGraph α) (v : α) : Prop :=
  ∃ x y : α, x ≠ v ∧ y ≠ v ∧ ∀ p : G.Walk x y, v ∈ p.support

/-- The set `C` of cut vertices of `G`. -/
noncomputable def cutVertices (G : SimpleGraph α) : Finset α :=
  open scoped Classical in
  Finset.univ.filter (IsCutVertex G)

/-- `N(P)`: the vertices adjacent to a pendant vertex. -/
noncomputable def pendantNeighbors (G : SimpleGraph α) [DecidableRel G.Adj] : Finset α :=
  Finset.univ.filter fun v => ∃ p ∈ pendantVertices G, G.Adj p v

/-- `|E(C, V - C)|`: the number of edges with exactly one end in `C`. Each such edge is counted
once, as the ordered pair that starts in `C`. -/
def crossEdgeCount (G : SimpleGraph α) [DecidableRel G.Adj] (C : Finset α) : ℕ :=
  (Finset.univ.filter fun q : α × α => q.1 ∈ C ∧ q.2 ∉ C ∧ G.Adj q.1 q.2).card

/-- `|E(G[W])|`: the number of edges with both ends in `W`. Each such edge gives two ordered
pairs. -/
def inducedEdgeCount (G : SimpleGraph α) [DecidableRel G.Adj] (W : Finset α) : ℕ :=
  (Finset.univ.filter fun q : α × α => q.1 ∈ W ∧ q.2 ∈ W ∧ G.Adj q.1 q.2).card / 2

/--
WOWII [Conjecture 427](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)
(corrected form) is false.

The bound `i(G) ≤ R` is stated as the existence of an independent dominating set with at most
`R` vertices. Natural-number division by `3` is the floor. The solution refutes this statement
with the `24`-vertex graph `G_4`.
-/
theorem conjecture427 :
    ¬ ∀ (β : Type) [Fintype β] [DecidableEq β] (G : SimpleGraph β) [DecidableRel G.Adj],
      G.Connected → 3 < Fintype.card β →
      ∃ D : Finset β, G.IsIndepSet (D : Set β) ∧ G.IsDominating (D : Set β) ∧
        D.card ≤ crossEdgeCount G (cutVertices G) +
          2 * inducedEdgeCount G (Finset.univ \ pendantNeighbors G) / 3 := by
  sorry

end WrittenOnTheWallII.GraphConjecture427
