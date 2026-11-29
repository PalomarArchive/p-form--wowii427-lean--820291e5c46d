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
# Solution: WOWII Conjecture 427 (corrected form) is false

The statement and the definitions it uses are copied verbatim from `Challenge.lean`.

The witness is the 24-vertex graph `G_4`: a clique on `a_0, ..., a_3`, a pendant vertex `x_i` at
each `a_i`, and a path `a_i - u_i - v_i - c_i - y_i` hanging from each `a_i`. Its cut vertices are
the 16 vertices of degree at least two, the edges leaving them are the 8 pendant edges, and the
graph `G_4[V - N(P)]` has 4 edges, so the right-hand side is `8 + ⌊8/3⌋ = 10`. Every independent
dominating set contains at least 11 vertices (`lower_bound`), by a count over each block
`{a_i, x_i, u_i, v_i, c_i, y_i}`. Only `decide` is used for the finite checks (no
`native_decide`).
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

end WrittenOnTheWallII.GraphConjecture427

namespace WOWII427

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
open SimpleGraph Finset

/-! ## The invariants, for an arbitrary finite graph -/

section Defs
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `v` is a cut vertex: some two vertices other than `v` are joined only by walks through `v`. -/
def IsCut (v : V) : Prop :=
  ∃ x y : V, x ≠ v ∧ y ≠ v ∧ ∀ p : G.Walk x y, v ∈ p.support

/-- A pendant vertex is a vertex of degree one. -/
def IsPendant (v : V) : Prop := (univ.filter (G.Adj v)).card = 1

instance (v : V) : Decidable (IsPendant G v) := by unfold IsPendant; infer_instance

/-- `N(P)`: the vertices adjacent to some pendant vertex. -/
def supports : Finset V := univ.filter fun v => ∃ p, IsPendant G p ∧ G.Adj p v

/-- `|E(C, V - C)|`: each edge with exactly one end in `C`, counted once (oriented out of `C`). -/
def crossEdges (C : Finset V) : ℕ :=
  ((univ ×ˢ univ).filter fun q : V × V => q.1 ∈ C ∧ q.2 ∉ C ∧ G.Adj q.1 q.2).card

/-- `|E(G[W])|`: ordered adjacent pairs inside `W`, halved (each edge appears twice). -/
def inducedEdges (W : Finset V) : ℕ :=
  ((univ ×ˢ univ).filter fun q : V × V => q.1 ∈ W ∧ q.2 ∈ W ∧ G.Adj q.1 q.2).card / 2

/-- The right-hand side of Conjecture 427, given the set `C` of cut vertices. -/
def rhs (C : Finset V) : ℕ :=
  crossEdges G C + (2 * inducedEdges G (univ \ supports G)) / 3

/-- `I` is an independent dominating set (a maximal independent set). -/
def IsIndepDom (I : Finset V) : Prop :=
  (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) ∧ ∀ v, v ∈ I ∨ ∃ u ∈ I, G.Adj v u

end Defs

/-- Conjecture 427: `i(G) ≤ rhs`, i.e. some independent dominating set has size at most `rhs`. -/
def Conjecture427 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → 3 < Fintype.card V →
    ∀ C : Finset V, (∀ v, v ∈ C ↔ IsCut G v) →
      ∃ I : Finset V, IsIndepDom G I ∧ I.card ≤ rhs G C

/-! ## The graph G_4

Vertex `(i, k)` is the `k`-th vertex of block `i`:
`k = 0, 1, 2, 3, 4, 5` stands for `a_i, x_i, u_i, v_i, c_i, y_i`. -/

abbrev V := Fin 4 × Fin 6

/-- Edges inside one block: a-x, a-u, u-v, v-c, c-y. -/
def ladj (k l : Fin 6) : Prop :=
  (k = 0 ∧ l = 1) ∨ (k = 1 ∧ l = 0) ∨ (k = 0 ∧ l = 2) ∨ (k = 2 ∧ l = 0) ∨
  (k = 2 ∧ l = 3) ∨ (k = 3 ∧ l = 2) ∨ (k = 3 ∧ l = 4) ∨ (k = 4 ∧ l = 3) ∨
  (k = 4 ∧ l = 5) ∨ (k = 5 ∧ l = 4)

instance : DecidableRel ladj := fun k l => by unfold ladj; infer_instance

/-- The a-vertices form a clique; all other edges lie inside a block. -/
def adj (u v : V) : Prop := (u.2 = 0 ∧ v.2 = 0 ∧ u.1 ≠ v.1) ∨ (u.1 = v.1 ∧ ladj u.2 v.2)

instance : DecidableRel adj := fun u v => by unfold adj; infer_instance

def G4 : SimpleGraph V where
  Adj := adj
  symm := ⟨fun {u v} => (show ∀ u v : V, adj u v → adj v u by decide) u v⟩
  loopless := ⟨(show ∀ u : V, ¬ adj u u by decide)⟩

instance : DecidableRel G4.Adj := inferInstanceAs (DecidableRel adj)

/-! ## Walk lemmas -/

/-- A walk leaving a set that is closed under adjacency except through `v` must visit `v`. -/
theorem mem_support_of_closed {W : Type} {G : SimpleGraph W} {v : W} {S : Finset W}
    (hS : ∀ a ∈ S, ∀ b, G.Adj a b → b ≠ v → b ∈ S) :
    ∀ {x y : W} (p : G.Walk x y), x ∈ S → y ∉ S → v ∈ p.support := by
  intro x y p
  induction p with
  | nil => intro hx hy; exact absurd hx hy
  | @cons a b c h q ih =>
    intro ha hc
    by_cases hb : b = v
    · subst hb; simp
    · have := ih (hS a ha b h hb) hc
      simp [this]

/-- Descending along a parent map gives a walk to the root that meets no "bad" vertex
except possibly its start. -/
theorem walk_to_root {W : Type} {G : SimpleGraph W} (root : W) (par : W → W) (rank : W → ℕ)
    (Bad : W → Prop)
    (h : ∀ w, w ≠ root → G.Adj w (par w) ∧ rank (par w) < rank w ∧ ¬ Bad (par w))
    (hroot : ¬ Bad root) :
    ∀ w, ∃ p : G.Walk w root, ∀ z ∈ p.support, z = w ∨ ¬ Bad z := by
  intro w
  induction hw : rank w using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases hr : w = root
    · subst hr; exact ⟨Walk.nil, by simp⟩
    · obtain ⟨hadj, hlt, hgood⟩ := h w hr
      obtain ⟨q, hq⟩ := ih (rank (par w)) (hw ▸ hlt) (par w) rfl
      refine ⟨Walk.cons hadj q, ?_⟩
      intro z hz
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact Or.inl rfl
      · rcases hq z hz with rfl | hb
        · exact Or.inr hgood
        · exact Or.inr hb

/-! ## Structure of G_4 -/

def root : V := (0, 0)

def par (v : V) : V :=
  if v.2 = 0 then (0, 0)
  else if v.2 = 1 ∨ v.2 = 2 then (v.1, 0)
  else (v.1, v.2 - 1)

def rank (v : V) : ℕ := if v.2 = 0 then (if v.1 = 0 then 0 else 1) else v.2.val + 1

theorem pendant_iff : ∀ v : V, IsPendant G4 v ↔ (v.2 = 1 ∨ v.2 = 5) := by decide

theorem descend : ∀ w : V, w ≠ root →
    G4.Adj w (par w) ∧ rank (par w) < rank w ∧ ¬ IsPendant G4 (par w) := by decide

theorem root_not_pendant : ¬ IsPendant G4 root := by decide

theorem walks : ∀ w : V, ∃ p : G4.Walk w root, ∀ z ∈ p.support, z = w ∨ ¬ IsPendant G4 z :=
  walk_to_root root par rank (IsPendant G4) descend root_not_pendant

theorem connected : G4.Connected := by
  have : Nonempty V := ⟨root⟩
  refine Connected.mk fun u v => ?_
  obtain ⟨p, -⟩ := walks u
  obtain ⟨q, -⟩ := walks v
  exact ⟨p.append q.reverse⟩

/-- The claimed set of cut vertices: everything except the pendant vertices. -/
def cutSet : Finset V := univ.filter fun v => ¬ (v.2 = 1 ∨ v.2 = 5)

/-- Separation certificates: start, target, and a set closed under adjacency except through `v`. -/
def sepX (v : V) : V :=
  if v.2 = 0 then (v.1, 1) else if v.2 = 2 then (v.1, 3) else if v.2 = 3 then (v.1, 4) else (v.1, 5)

def sepY (v : V) : V :=
  if v.2 = 0 then (v.1, 2) else if v.2 = 2 then (v.1, 0) else if v.2 = 3 then (v.1, 2) else (v.1, 3)

def sepS (v : V) : Finset V :=
  if v.2 = 0 then {(v.1, 1)}
  else if v.2 = 2 then {(v.1, 3), (v.1, 4), (v.1, 5)}
  else if v.2 = 3 then {(v.1, 4), (v.1, 5)}
  else {(v.1, 5)}

theorem sep_ok : ∀ v : V, v ∈ cutSet →
    sepX v ≠ v ∧ sepY v ≠ v ∧ sepX v ∈ sepS v ∧ sepY v ∉ sepS v ∧
    ∀ a ∈ sepS v, ∀ b, G4.Adj a b → b ≠ v → b ∈ sepS v := by decide

theorem cut_iff : ∀ v : V, v ∈ cutSet ↔ IsCut G4 v := by
  intro v
  constructor
  · intro hv
    obtain ⟨h1, h2, h3, h4, h5⟩ := sep_ok v hv
    exact ⟨sepX v, sepY v, h1, h2, fun p => mem_support_of_closed h5 p h3 h4⟩
  · intro ⟨x, y, hx, hy, hall⟩
    by_contra hv
    have hpend : IsPendant G4 v := by
      rw [pendant_iff]; by_contra h; exact hv (by simp only [cutSet, mem_filter, mem_univ, true_and]; exact h)
    obtain ⟨p, hp⟩ := walks x
    obtain ⟨q, hq⟩ := walks y
    have hmem := hall (p.append q.reverse)
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hmem
    rcases hmem with h | h
    · rcases hp v h with rfl | h'
      · exact hx rfl
      · exact h' hpend
    · rcases hq v h with rfl | h'
      · exact hy rfl
      · exact h' hpend

theorem rhs_eq : rhs G4 cutSet = 10 := by decide

/-! ## Every independent dominating set of G_4 has at least 11 vertices -/

/-- Local count inside one block: a block meets an independent dominating set in at least
two vertices, and in at least three if its clique vertex is not used. -/
theorem block_bound : ∀ T : Finset (Fin 6),
    (∀ k ∈ T, ∀ l ∈ T, ¬ ladj k l) →
    (∀ k : Fin 6, k ≠ 0 → k ∈ T ∨ ∃ l ∈ T, ladj k l) →
    2 ≤ T.card ∧ ((0 : Fin 6) ∉ T → 3 ≤ T.card) := by decide

def blockOf (I : Finset V) (i : Fin 4) : Finset (Fin 6) := univ.filter fun k => (i, k) ∈ I

theorem card_fiber (I : Finset V) (i : Fin 4) :
    (I.filter fun v => v.1 = i).card = (blockOf I i).card := by
  have : (I.filter fun v => v.1 = i) =
      (blockOf I i).map ⟨Prod.mk i, fun a b h => by simpa using h⟩ := by
    ext ⟨j, k⟩
    simp only [mem_filter, mem_map, blockOf, mem_univ, true_and]
    constructor
    · rintro ⟨hI, rfl⟩; exact ⟨k, hI, rfl⟩
    · rintro ⟨k', hI, h⟩; cases h; exact ⟨hI, rfl⟩
  rw [this, card_map]

theorem lower_bound (I : Finset V) (hI : IsIndepDom G4 I) : 11 ≤ I.card := by
  obtain ⟨hind, hdom⟩ := hI
  have local_ok : ∀ i : Fin 4,
      2 ≤ (blockOf I i).card ∧ ((i, 0) ∉ I → 3 ≤ (blockOf I i).card) := by
    intro i
    have h := block_bound (blockOf I i)
      (by
        intro k hk l hl hkl
        simp only [blockOf, mem_filter, mem_univ, true_and] at hk hl
        exact hind _ hk _ hl (Or.inr ⟨rfl, hkl⟩))
      (by
        intro k hk
        rcases hdom (i, k) with h | ⟨⟨j, l⟩, hu, hadj⟩
        · left; simpa [blockOf] using h
        · right
          rcases hadj with ⟨h0, -, -⟩ | ⟨hij, hkl⟩
          · exact absurd h0 hk
          · simp only at hij hkl
            subst hij
            exact ⟨l, by simpa [blockOf] using hu, hkl⟩)
    exact ⟨h.1, fun hnot => h.2 (by simpa [blockOf] using hnot)⟩
  have atMostOne : ∀ i j : Fin 4, (i, 0) ∈ I → (j, 0) ∈ I → i = j := by
    intro i j hi hj
    by_contra hne
    exact hind _ hi _ hj (Or.inl ⟨rfl, rfl, hne⟩)
  have hsum : I.card = ∑ i : Fin 4, (blockOf I i).card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
    exact sum_congr rfl fun i _ => card_fiber I i
  rw [hsum, Fin.sum_univ_four]
  obtain ⟨b0, c0⟩ := local_ok 0
  obtain ⟨b1, c1⟩ := local_ok 1
  obtain ⟨b2, c2⟩ := local_ok 2
  obtain ⟨b3, c3⟩ := local_ok 3
  by_cases h0 : ((0 : Fin 4), (0 : Fin 6)) ∈ I
  · have n1 : ((1 : Fin 4), (0 : Fin 6)) ∉ I := fun h => absurd (atMostOne _ _ h0 h) (by decide)
    have n2 : ((2 : Fin 4), (0 : Fin 6)) ∉ I := fun h => absurd (atMostOne _ _ h0 h) (by decide)
    have n3 : ((3 : Fin 4), (0 : Fin 6)) ∉ I := fun h => absurd (atMostOne _ _ h0 h) (by decide)
    have := c1 n1; have := c2 n2; have := c3 n3; omega
  · have := c0 h0
    by_cases h1 : ((1 : Fin 4), (0 : Fin 6)) ∈ I
    · have n2 : ((2 : Fin 4), (0 : Fin 6)) ∉ I := fun h => absurd (atMostOne _ _ h1 h) (by decide)
      have n3 : ((3 : Fin 4), (0 : Fin 6)) ∉ I := fun h => absurd (atMostOne _ _ h1 h) (by decide)
      have := c2 n2; have := c3 n3; omega
    · have := c1 h1
      by_cases h2 : ((2 : Fin 4), (0 : Fin 6)) ∈ I
      · have n3 : ((3 : Fin 4), (0 : Fin 6)) ∉ I :=
          fun h => absurd (atMostOne _ _ h2 h) (by decide)
        have := c3 n3; omega
      · have := c2 h2; omega

/-- An independent dominating set of size 11, so `i(G_4) = 11` exactly. -/
def witness : Finset V :=
  {(0, 0), (0, 4), (1, 1), (1, 2), (1, 4), (2, 1), (2, 2), (2, 4), (3, 1), (3, 2), (3, 4)}

theorem witness_ok : IsIndepDom G4 witness ∧ witness.card = 11 := by
  refine ⟨⟨?_, ?_⟩, by decide⟩
  · exact (show ∀ a ∈ witness, ∀ b ∈ witness, ¬ G4.Adj a b by decide)
  · exact (show ∀ v : V, v ∈ witness ∨ ∃ u ∈ witness, G4.Adj v u by decide)

/-! ## The disproof -/

theorem card_V : 3 < Fintype.card V := by decide

/-- Conjecture 427 is false: `G_4` is connected, has 24 vertices, and `i(G_4) = 11 > 10 = rhs`. -/
theorem not_conjecture427 : ¬ Conjecture427 := by
  intro h
  obtain ⟨I, hI, hle⟩ := h V G4 connected card_V cutSet cut_iff
  have := lower_bound I hI
  rw [rhs_eq] at hle
  omega


end WOWII427

namespace WrittenOnTheWallII.GraphConjecture427

open SimpleGraph Finset WOWII427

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
  intro h
  obtain ⟨D, hind, hdom, hle⟩ := h V G4 connected card_V
  have hcut : cutVertices G4 = cutSet := by
    ext v
    rw [cut_iff v]
    simp only [cutVertices, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hpn : pendantNeighbors G4 = supports G4 := by
    ext v
    simp only [pendantNeighbors, supports, pendantVertices, mem_filter, mem_univ, true_and,
      IsPendant, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    simp
  have hR : crossEdgeCount G4 (cutVertices G4) +
      2 * inducedEdgeCount G4 (Finset.univ \ pendantNeighbors G4) / 3 = 10 := by
    rw [hcut, hpn]
    have := rhs_eq
    simpa only [rhs, crossEdges, inducedEdges, crossEdgeCount, inducedEdgeCount,
      Finset.univ_product_univ] using this
  have hI : IsIndepDom G4 D := by
    refine ⟨fun a ha b hb hab => ?_, fun v => ?_⟩
    · by_cases e : a = b
      · subst e; exact G4.irrefl hab
      · exact hind (mem_coe.mpr ha) (mem_coe.mpr hb) e hab
    · simpa only [mem_coe] using hdom v
  have := lower_bound D hI
  omega


end WrittenOnTheWallII.GraphConjecture427
