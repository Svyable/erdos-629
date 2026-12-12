/-
  Erdős Problem 629 — Challenge (Palomar-style package).

  Definitions and theorem statement copied from
  `FormalConjectures/ErdosProblems/629.lean` and
  `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/List.lean`
  (google-deepmind/formal-conjectures, `main` 9c07ad10, fetched live
  2026-12-11; Apache License 2.0), where `erdos_629.variants.n_two`
  is still `sorry` with no `formal_proof` link. A Palomar registry scan
  on 2026-12-11 found no entry for problem 629.

  Classical result (Erdős–Rubin–Taylor 1980), formalized from first
  principles in `Solution.lean` — not new mathematics. `Solution.lean`
  does not import this file (Palomar convention: the comparator checks
  the two agree).
-/
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace SimpleGraph

/-- A graph `G` is `k`-choosable if for any assignment of a list of `k`
colours to each vertex of `G` (perhaps different lists for different
vertices) a colouring of each vertex by a colour on its list can be
chosen such that adjacent vertices receive distinct colours.
(Verbatim from FormalConjecturesForMathlib, Apache-2.0.) -/
def IsKChoosable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, (L v).card = k) → ∃ C : G.Coloring ℕ, ∀ v, C v ∈ L v

/-- The list chromatic number `χ_L(G)`, defined to be the minimal `k`
such that `G` is `k`-choosable. It is `0` if `G` is not `k`-choosable
for any `k`, which can only happen for an infinite graph.
(Verbatim from FormalConjecturesForMathlib, Apache-2.0.) -/
noncomputable def listChromaticNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | IsKChoosable G k}

end SimpleGraph

open SimpleGraph

namespace Erdos629

/-- `n(k)`: the least number of vertices of a bipartite graph `G` with
`χ_L(G) > k`. Bipartite means `Colorable 2`, as in [ERT80], which asks
for the least number of nodes of a `2`-colorable graph that is not
`k`-choosable. (Verbatim from formal-conjectures, Apache-2.0.) -/
noncomputable def n (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ G : SimpleGraph (Fin m), G.Colorable 2 ∧ k < G.listChromaticNumber}

/-- Erdős, Rubin, and Taylor [ERT80] proved `n(2)=6`. -/
theorem erdos_629.variants.n_two : n 2 = 6 := by
  sorry

end Erdos629
