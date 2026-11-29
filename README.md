# Written on the Wall II, Conjecture 427 (corrected form) is false

A Lean 4 refutation of the corrected form of Graffiti.pc Conjecture 427 from Written on the Wall II
(https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/).

Let `G` be a connected graph on `n > 3` vertices, `C` the set of cut vertices and `P` the set of
pendant vertices. The conjecture states that
`i(G) ≤ |E(C, V - C)| + FLOOR[(2/3)|E(G[V - N(P)])|]`.

The 24-vertex graph `G_4` (a clique on four vertices, each with a pendant vertex and a hanging
path of length four) has `i(G_4) = 11`, while the right-hand side is `10`.

The package `WOWII427/` is laid out for the [Palomar](https://palomar-registry.org) registry:

- `WOWII427/Challenge.lean` states the result, with `sorry`, exactly as in the
  [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) file
  `FormalConjectures/WrittenOnTheWallII/GraphConjecture427.lean`. The definitions `IsDominating` and
  `pendantVertices` are copied from that repository, so the package depends only on Mathlib.
- `WOWII427/Solution.lean` repeats those declarations and refutes the statement. Finite checks use
  `decide` only (no `native_decide`).
- `WOWII427/comparator.json` and `WOWII427/formalization.yaml` are the Palomar comparator
  configuration and metadata.

Build (Lean 4.35.0, Mathlib `ccbef15`):

    lake exe cache get
    lake build

The main theorem is `WrittenOnTheWallII.GraphConjecture427.conjecture427`. It uses only the axioms
`propext`, `Classical.choice` and `Quot.sound`. The earlier Lean 4.33.1 file `WOWII427.lean` is
kept in the history at commit 4aed1c6.

The paper is [`wowii427.pdf`](wowii427.pdf): D. Huang, *Cliques with hanging paths refute
Graffiti.pc Conjecture 427*, 2026. `verify427.py` recomputes both sides of the bound for `G_4`
by brute force.

Author: Daniel Huang.
