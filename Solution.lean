/-
  Erdős Problem 629, variant `n_two`: `n 2 = 6`
  (Erdős–Rubin–Taylor, *Choosability in graphs*, 1980).

  Label: unconditional classical formalization, proved from first
  principles in this file — not new mathematics, not a novel
  resolution, not conditional, not a reduction. No proof was ported:
  formal-conjectures `main` 9c07ad10 (fetched live 2026-12-11) states
  `erdos_629.variants.n_two` as a `sorry` with no `formal_proof` link.
  The definitions below are copied verbatim from formal-conjectures /
  FormalConjecturesForMathlib (Apache License 2.0); everything else is
  original to this package. No `native_decide`, no extra axioms.

  Proof outline.
  * Upper bound `n 2 ≤ 6`: the complete bipartite graph `K_{2,4}` on
    `Fin 6` is 2-colourable but not 2-choosable (lists
    `{0,1}, {2,3}` on the part of size 2 and `{0,2}, {0,3}, {1,2},
    {1,3}` on the part of size 4), so its list chromatic number
    exceeds 2. (Nonemptiness of the choosable set, needed to read
    `sInf`, is the greedy bound: a finite graph is `|V|`-choosable.)
  * Lower bound `6 ≤ n 2`: a bipartite graph on at most 5 vertices is
    2-choosable. One part `A` has `|A| ≤ 2`. If `|A| ≤ 1` this is
    immediate. If `|A| = 2`, say `A = {a₁, a₂}`, then `|B| ≤ 3`: if
    the lists of `a₁, a₂` share a colour, colour both with it; if
    they are disjoint, each vertex of `B` adjacent to both forbids at
    most one of the four colour pairs from the two lists, so a good
    pair exists (four bad pairs would need four distinct vertices of
    `B`), and every vertex of `B` then keeps an available colour.
-/
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Order.Lattice.Nat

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

open SimpleGraph Finset

namespace Erdos629

/-- `n(k)`: the least number of vertices of a bipartite graph `G` with
`χ_L(G) > k`. Bipartite means `Colorable 2`, as in [ERT80], which asks
for the least number of nodes of a `2`-colorable graph that is not
`k`-choosable. (Verbatim from formal-conjectures, Apache-2.0.) -/
noncomputable def n (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ G : SimpleGraph (Fin m), G.Colorable 2 ∧ k < G.listChromaticNumber}

/-! ### Elementary list-colouring lemmas -/

/-- A 2-element list always contains a colour different from a given one. -/
private theorem exists_mem_ne_of_card_two {s : Finset ℕ} (hs : s.card = 2) (c : ℕ) :
    ∃ x ∈ s, x ≠ c := by
  by_contra h
  push Not at h
  have hsub : s ⊆ {c} := fun x hx => by simp [h x hx]
  have := Finset.card_le_card hsub
  simp [hs] at this

/-- Greedy bound: a finite graph is `|V|`-choosable. In particular the
set in `listChromaticNumber` is nonempty for finite `V`, so `sInf`
there is a genuine minimum. -/
private theorem isKChoosable_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : G.IsKChoosable (Fintype.card V) := by
  classical
  have key : ∀ s : Finset V, ∀ L : V → Finset ℕ,
      (∀ v ∈ s, s.card ≤ (L v).card) →
      ∃ c : V → ℕ, (∀ v ∈ s, c v ∈ L v) ∧
        ∀ v ∈ s, ∀ w ∈ s, G.Adj v w → c v ≠ c w := by
    intro s
    induction s using Finset.induction with
    | empty => exact fun _ _ => ⟨fun _ => 0, by simp, by simp⟩
    | insert a s ha ih =>
      intro L hL
      obtain ⟨c, hc, hadj⟩ := ih L (fun v hv =>
        le_trans (by rw [Finset.card_insert_of_notMem ha]; omega)
          (hL v (Finset.mem_insert_of_mem hv)))
      -- Colours blocked at `a` by its already-coloured neighbours.
      set blocked := (s.filter (G.Adj a)).image c with hblocked
      have hcard : blocked.card < (L a).card := by
        calc blocked.card ≤ s.card :=
              le_trans Finset.card_image_le (Finset.card_le_card (Finset.filter_subset _ _))
          _ < (insert a s).card := by
              rw [Finset.card_insert_of_notMem ha]; omega
          _ ≤ (L a).card := hL a (Finset.mem_insert_self a s)
      obtain ⟨x, hxL, hxblocked⟩ :=
        Finset.exists_mem_notMem_of_card_lt_card hcard
      refine ⟨Function.update c a x, ?_, ?_⟩
      · intro v hv
        rcases Finset.mem_insert.1 hv with rfl | hv
        · simpa using hxL
        · have hne : v ≠ a := fun h => ha (h ▸ hv)
          simpa [Function.update_of_ne hne] using hc v hv
      · intro v hv w hw hadjvw
        rcases Finset.mem_insert.1 hv with rfl | hvs
        · rcases Finset.mem_insert.1 hw with rfl | hws
          · exact absurd hadjvw G.irrefl
          · have hne : w ≠ v := fun h => ha (h ▸ hws)
            simp only [Function.update_self, Function.update_of_ne hne]
            intro hEq
            exact hxblocked (Finset.mem_image.2
              ⟨w, Finset.mem_filter.2 ⟨hws, hadjvw⟩, hEq.symm⟩)
        · rcases Finset.mem_insert.1 hw with rfl | hws
          · have hne : v ≠ w := by rintro rfl; exact ha hvs
            simp only [Function.update_self, Function.update_of_ne hne]
            intro hEq
            exact hxblocked (Finset.mem_image.2
              ⟨v, Finset.mem_filter.2 ⟨hvs, hadjvw.symm⟩, hEq⟩)
          · have hnev : v ≠ a := fun h => ha (h ▸ hvs)
            have hnew : w ≠ a := fun h => ha (h ▸ hws)
            simpa [Function.update_of_ne hnev, Function.update_of_ne hnew]
              using hadj v hvs w hws hadjvw
  intro L hL
  obtain ⟨c, hc, hadj⟩ := key Finset.univ L (fun v _ => by
    rw [Finset.card_univ]; exact le_of_eq (hL v).symm)
  exact ⟨Coloring.mk c (fun {v w} h => hadj v (Finset.mem_univ v) w
    (Finset.mem_univ w) h), fun v => hc v (Finset.mem_univ v)⟩

/-- Choosability is monotone downward: a `k`-choosable graph with
`k ≤ 2` is 2-choosable (shrink each 2-list to a `k`-list). -/
private theorem isKChoosable_two_of_le {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : k ≤ 2) (h : G.IsKChoosable k) : G.IsKChoosable 2 := by
  intro L hL
  have hsub : ∀ v, ∃ t : Finset ℕ, t ⊆ L v ∧ t.card = k := fun v =>
    Finset.exists_subset_card_eq (by rw [hL v]; exact hk)
  choose L' hL'sub hL'card using hsub
  obtain ⟨C, hC⟩ := h L' hL'card
  exact ⟨C, fun v => hL'sub v (hC v)⟩

/-- If a finite graph is not 2-choosable, its list chromatic number
exceeds 2. -/
private theorem two_lt_listChromaticNumber {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (h : ¬ G.IsKChoosable 2) : 2 < G.listChromaticNumber := by
  have hne : {k : ℕ | G.IsKChoosable k}.Nonempty :=
    ⟨Fintype.card V, isKChoosable_card G⟩
  have hmem : G.IsKChoosable G.listChromaticNumber := Nat.sInf_mem hne
  by_contra hle
  push Not at hle
  exact h (isKChoosable_two_of_le hle hmem)

/-- A 2-choosable graph has list chromatic number at most 2. -/
private theorem listChromaticNumber_le_two {V : Type*} {G : SimpleGraph V}
    (h : G.IsKChoosable 2) : G.listChromaticNumber ≤ 2 :=
  Nat.sInf_le h

/-! ### Bipartite graphs on at most five vertices are 2-choosable -/

/-- Core step. Let `A, B` be a bipartition of `V` (every edge joins
`A` to `B`) with `|A| ≤ 2`, and `|B| ≤ 3` if `|A| = 2`. Then `G` is
2-choosable. -/
private theorem isKChoosable_two_of_bipartition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B : Finset V}
    (hAB : A ∪ B = Finset.univ) (hdisj : Disjoint A B)
    (hedge : ∀ v w, G.Adj v w → (v ∈ A ∧ w ∈ B) ∨ (v ∈ B ∧ w ∈ A))
    (hA : A.card ≤ 2) (hB : A.card = 2 → B.card ≤ 3) :
    G.IsKChoosable 2 := by
  intro L hL
  have hmem : ∀ v, v ∈ A ∨ v ∈ B := fun v => by
    have : v ∈ A ∪ B := hAB.symm ▸ Finset.mem_univ v
    exact Finset.mem_union.1 this
  have hnotboth : ∀ v, v ∈ A → v ∉ B := fun v hvA hvB =>
    Finset.disjoint_left.1 hdisj hvA hvB
  -- A vertex adjacent to a vertex of `A` lies in `B`.
  have hadjB : ∀ {v a}, a ∈ A → G.Adj v a → v ∈ B := by
    intro v a ha hadj
    rcases hedge v a hadj with ⟨-, haB⟩ | ⟨hvB, -⟩
    · exact absurd haB (hnotboth a ha)
    · exact hvB
  have hAcard : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
  rcases hAcard with h0 | h1 | h2
  · -- `A` empty: no edges at all.
    have hAempty : A = ∅ := Finset.card_eq_zero.1 h0
    have hchoice : ∀ v, ∃ x ∈ L v, True := fun v => by
      obtain ⟨x, hx, -⟩ := exists_mem_ne_of_card_two (hL v) 0
      exact ⟨x, hx, trivial⟩
    choose f hf _ using hchoice
    refine ⟨Coloring.mk f ?_, hf⟩
    intro v w hadj
    rcases hedge v w hadj with ⟨hvA, -⟩ | ⟨-, hwA⟩
    · simp [hAempty] at hvA
    · simp [hAempty] at hwA
  · -- `A = {a}`: colour `a` arbitrarily, avoid its colour elsewhere.
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
    have haA : a ∈ A := ha.symm ▸ Finset.mem_singleton_self a
    obtain ⟨c, hc, -⟩ := exists_mem_ne_of_card_two (hL a) 0
    have hchoice : ∀ v, ∃ x ∈ L v, x ≠ c :=
      fun v => exists_mem_ne_of_card_two (hL v) c
    choose f hf hfne using hchoice
    refine ⟨Coloring.mk (Function.update f a c) ?_, ?_⟩
    · intro v w hadj
      by_cases hv : v = a
      · subst hv
        have hw : w ≠ v := fun h => G.irrefl (h ▸ hadj)
        simp [Function.update_of_ne hw, Ne.symm (hfne w)]
      · by_cases hw : w = a
        · subst hw
          simp [Function.update_of_ne hv, hfne v]
        · -- Both endpoints outside `A`, contradicting bipartiteness.
          exfalso
          have hvA : v ∉ A := by
            rw [ha]; exact fun h => hv (Finset.mem_singleton.1 h)
          have hwA : w ∉ A := by
            rw [ha]; exact fun h => hw (Finset.mem_singleton.1 h)
          rcases hedge v w hadj with ⟨h1, -⟩ | ⟨-, h2⟩
          · exact hvA h1
          · exact hwA h2
    · intro v
      show Function.update f a c v ∈ L v
      by_cases hv : v = a
      · subst hv; simpa using hc
      · simpa [Function.update_of_ne hv] using hf v
  · -- `A = {a₁, a₂}` and `|B| ≤ 3`: the substantive case.
    obtain ⟨a₁, a₂, ha₁₂, ha⟩ := Finset.card_eq_two.1 h2
    have ha₁A : a₁ ∈ A := ha.symm ▸ Finset.mem_insert_self a₁ {a₂}
    have ha₂A : a₂ ∈ A :=
      ha.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)
    have hBcard : B.card ≤ 3 := hB h2
    by_cases hcommon : ∃ c, c ∈ L a₁ ∧ c ∈ L a₂
    · -- Shared colour: give it to both `a₁, a₂`, avoid it elsewhere.
      obtain ⟨c, hc₁, hc₂⟩ := hcommon
      have hchoice : ∀ v, ∃ x ∈ L v, x ≠ c :=
        fun v => exists_mem_ne_of_card_two (hL v) c
      choose f hf hfne using hchoice
      set col : V → ℕ := fun v => if v = a₁ ∨ v = a₂ then c else f v with hcol
      have hcolA : ∀ v ∈ A, col v = c := by
        intro v hv
        rw [ha] at hv
        rcases Finset.mem_insert.1 hv with rfl | hv
        · simp [hcol]
        · rw [Finset.mem_singleton.1 hv]; simp [hcol]
      have hcolB : ∀ v ∈ B, col v ≠ c := by
        intro v hvB
        have hv₁ : v ≠ a₁ := fun h => hnotboth a₁ ha₁A (h ▸ hvB)
        have hv₂ : v ≠ a₂ := fun h => hnotboth a₂ ha₂A (h ▸ hvB)
        simp [hcol, hv₁, hv₂, hfne v]
      refine ⟨Coloring.mk col ?_, ?_⟩
      · intro v w hadj
        rcases hedge v w hadj with ⟨hvA, hwB⟩ | ⟨hvB, hwA⟩
        · rw [hcolA v hvA]; exact Ne.symm (hcolB w hwB)
        · rw [hcolA w hwA]; exact hcolB v hvB
      · intro v
        show col v ∈ L v
        by_cases hv : v = a₁ ∨ v = a₂
        · rcases hv with rfl | rfl <;> simp [hcol, hc₁, hc₂]
        · push Not at hv
          simp [hcol, hv.1, hv.2, hf v]
    · -- Disjoint lists: some colour pair is good for every vertex of `B`.
      push Not at hcommon
      have hgood : ∃ c₁ ∈ L a₁, ∃ c₂ ∈ L a₂, ∀ v ∈ B,
          G.Adj v a₁ → G.Adj v a₂ → ¬ (c₁ ∈ L v ∧ c₂ ∈ L v) := by
        by_contra hbad
        push Not at hbad
        obtain ⟨x₁, x₂, hx₁₂, hx⟩ := Finset.card_eq_two.1 (hL a₁)
        obtain ⟨y₁, y₂, hy₁₂, hy⟩ := Finset.card_eq_two.1 (hL a₂)
        have hx₁ : x₁ ∈ L a₁ := hx.symm ▸ Finset.mem_insert_self x₁ {x₂}
        have hx₂ : x₂ ∈ L a₁ :=
          hx.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂)
        have hy₁ : y₁ ∈ L a₂ := hy.symm ▸ Finset.mem_insert_self y₁ {y₂}
        have hy₂ : y₂ ∈ L a₂ :=
          hy.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₂)
        -- Each of the four pairs is blocked by a vertex of `B` whose
        -- list is exactly that pair; the four vertices are distinct,
        -- contradicting `|B| ≤ 3`.
        obtain ⟨v₁₁, hv₁₁B, -, -, hv₁₁x, hv₁₁y⟩ := hbad x₁ hx₁ y₁ hy₁
        obtain ⟨v₁₂, hv₁₂B, -, -, hv₁₂x, hv₁₂y⟩ := hbad x₁ hx₁ y₂ hy₂
        obtain ⟨v₂₁, hv₂₁B, -, -, hv₂₁x, hv₂₁y⟩ := hbad x₂ hx₂ y₁ hy₁
        obtain ⟨v₂₂, hv₂₂B, -, -, hv₂₂x, hv₂₂y⟩ := hbad x₂ hx₂ y₂ hy₂
        have hlist : ∀ {v : V} {x y : ℕ}, x ∈ L a₁ → y ∈ L a₂ →
            x ∈ L v → y ∈ L v → L v = {x, y} := by
          intro v x y hxL hyL hxv hyv
          have hxy : x ≠ y := fun h => hcommon x hxL (h ▸ hyL)
          apply Eq.symm
          apply Finset.eq_of_subset_of_card_le
          · intro z hz
            rcases Finset.mem_insert.1 hz with rfl | hz
            · exact hxv
            · rw [Finset.mem_singleton.1 hz]; exact hyv
          · rw [hL v, Finset.card_pair hxy]
        have hl₁₁ := hlist hx₁ hy₁ hv₁₁x hv₁₁y
        have hl₁₂ := hlist hx₁ hy₂ hv₁₂x hv₁₂y
        have hl₂₁ := hlist hx₂ hy₁ hv₂₁x hv₂₁y
        have hl₂₂ := hlist hx₂ hy₂ hv₂₂x hv₂₂y
        -- Equal lists `{x, y} = {x', y'}` with `x, x'` from `L a₁` and
        -- `y, y'` from the disjoint `L a₂` force `x = x'` and `y = y'`.
        have hpair : ∀ {x x' y y' : ℕ}, x ∈ L a₁ → x' ∈ L a₁ →
            y ∈ L a₂ → y' ∈ L a₂ → ({x, y} : Finset ℕ) = {x', y'} →
            x = x' ∧ y = y' := by
          intro x x' y y' hxL hx'L hyL hy'L hEq
          constructor
          · have hxmem : x ∈ ({x', y'} : Finset ℕ) :=
              hEq ▸ Finset.mem_insert_self x {y}
            rcases Finset.mem_insert.1 hxmem with h | h
            · exact h
            · exfalso
              exact hcommon x hxL (by
                rw [Finset.mem_singleton.1 h]; exact hy'L)
          · have hymem : y ∈ ({x', y'} : Finset ℕ) :=
              hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
            rcases Finset.mem_insert.1 hymem with h | h
            · exfalso
              exact hcommon x' hx'L (by rw [← h]; exact hyL)
            · exact Finset.mem_singleton.1 h
        have hne : ∀ {v v' : V} {x x' y y' : ℕ},
            x ∈ L a₁ → x' ∈ L a₁ → y ∈ L a₂ → y' ∈ L a₂ →
            L v = {x, y} → L v' = {x', y'} → (x ≠ x' ∨ y ≠ y') → v ≠ v' := by
          intro v v' x x' y y' hxL hx'L hyL hy'L hl hl' hcoord hvv
          have hEq : ({x, y} : Finset ℕ) = {x', y'} := by rw [← hl, ← hl', hvv]
          obtain ⟨hxx, hyy⟩ := hpair hxL hx'L hyL hy'L hEq
          rcases hcoord with h | h
          · exact h hxx
          · exact h hyy
        have d₁ : v₁₁ ≠ v₁₂ :=
          hne hx₁ hx₁ hy₁ hy₂ hl₁₁ hl₁₂ (Or.inr hy₁₂)
        have d₂ : v₁₁ ≠ v₂₁ :=
          hne hx₁ hx₂ hy₁ hy₁ hl₁₁ hl₂₁ (Or.inl hx₁₂)
        have d₃ : v₁₁ ≠ v₂₂ :=
          hne hx₁ hx₂ hy₁ hy₂ hl₁₁ hl₂₂ (Or.inl hx₁₂)
        have d₄ : v₁₂ ≠ v₂₁ :=
          hne hx₁ hx₂ hy₂ hy₁ hl₁₂ hl₂₁ (Or.inl hx₁₂)
        have d₅ : v₁₂ ≠ v₂₂ :=
          hne hx₁ hx₂ hy₂ hy₂ hl₁₂ hl₂₂ (Or.inl hx₁₂)
        have d₆ : v₂₁ ≠ v₂₂ :=
          hne hx₂ hx₂ hy₁ hy₂ hl₂₁ hl₂₂ (Or.inr hy₁₂)
        have hsub : ({v₁₁, v₁₂, v₂₁, v₂₂} : Finset V) ⊆ B := by
          intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact hv₁₁B
          · exact hv₁₂B
          · exact hv₂₁B
          · exact hv₂₂B
        have hcard4 : ({v₁₁, v₁₂, v₂₁, v₂₂} : Finset V).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [d₆]
          · simp [d₅, d₄]
          · simp [d₃, d₂, d₁]
        have := Finset.card_le_card hsub
        omega
      obtain ⟨c₁, hc₁, c₂, hc₂, hgood⟩ := hgood
      -- Every vertex keeps a colour avoiding its neighbours in `A`.
      have hchoice : ∀ v, ∃ x ∈ L v,
          (G.Adj v a₁ → x ≠ c₁) ∧ (G.Adj v a₂ → x ≠ c₂) := by
        intro v
        by_cases h1 : G.Adj v a₁
        · by_cases h2 : G.Adj v a₂
          · have hvB : v ∈ B := hadjB ha₁A h1
            have hnot := hgood v hvB h1 h2
            by_cases hc₁v : c₁ ∈ L v
            · have hc₂v : c₂ ∉ L v := fun h => hnot ⟨hc₁v, h⟩
              obtain ⟨x, hx, hxne⟩ := exists_mem_ne_of_card_two (hL v) c₁
              exact ⟨x, hx, fun _ => hxne,
                fun _ h => hc₂v (h ▸ hx)⟩
            · obtain ⟨x, hx, hxne⟩ := exists_mem_ne_of_card_two (hL v) c₂
              exact ⟨x, hx, fun _ h => hc₁v (h ▸ hx), fun _ => hxne⟩
          · obtain ⟨x, hx, hxne⟩ := exists_mem_ne_of_card_two (hL v) c₁
            exact ⟨x, hx, fun _ => hxne, fun h => absurd h h2⟩
        · obtain ⟨x, hx, hxne⟩ := exists_mem_ne_of_card_two (hL v) c₂
          exact ⟨x, hx, fun h => absurd h h1, fun _ => hxne⟩
      choose f hf hf₁ hf₂ using hchoice
      set col : V → ℕ :=
        fun v => if v = a₁ then c₁ else if v = a₂ then c₂ else f v with hcol
      have hcol₁ : col a₁ = c₁ := by simp [hcol]
      have hcol₂ : col a₂ = c₂ := by simp [hcol, Ne.symm ha₁₂]
      have hcolB : ∀ v ∈ B, col v = f v := by
        intro v hvB
        have hv₁ : v ≠ a₁ := fun h => hnotboth a₁ ha₁A (h ▸ hvB)
        have hv₂ : v ≠ a₂ := fun h => hnotboth a₂ ha₂A (h ▸ hvB)
        simp [hcol, hv₁, hv₂]
      refine ⟨Coloring.mk col ?_, ?_⟩
      · intro v w hadj
        rcases hedge v w hadj with ⟨hvA, hwB⟩ | ⟨hvB, hwA⟩
        · -- `v ∈ A = {a₁, a₂}`, `w ∈ B`: `f w` avoids `col v`.
          rw [hcolB w hwB]
          rw [ha] at hvA
          rcases Finset.mem_insert.1 hvA with rfl | hvA
          · rw [hcol₁]; exact Ne.symm (hf₁ w hadj.symm)
          · obtain rfl : v = a₂ := Finset.mem_singleton.1 hvA
            rw [hcol₂]
            exact Ne.symm (hf₂ w hadj.symm)
        · rw [hcolB v hvB]
          rw [ha] at hwA
          rcases Finset.mem_insert.1 hwA with rfl | hwA
          · rw [hcol₁]; exact hf₁ v hadj
          · obtain rfl : w = a₂ := Finset.mem_singleton.1 hwA
            rw [hcol₂]
            exact hf₂ v hadj
      · intro v
        show col v ∈ L v
        by_cases hv₁ : v = a₁
        · subst hv₁; rw [hcol₁]; exact hc₁
        · by_cases hv₂ : v = a₂
          · subst hv₂; rw [hcol₂]; exact hc₂
          · have : col v = f v := by simp [hcol, hv₁, hv₂]
            rw [this]; exact hf v

/-- A bipartite (`Colorable 2`) graph on at most five vertices is
2-choosable. -/
private theorem isKChoosable_two_of_colorable_two {m : ℕ}
    {G : SimpleGraph (Fin m)} (hG : G.Colorable 2) (hm : m ≤ 5) :
    G.IsKChoosable 2 := by
  obtain ⟨φ⟩ := hG
  have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  set A := Finset.univ.filter (fun v => φ v = 0) with hAdef
  set B := Finset.univ.filter (fun v => φ v = 1) with hBdef
  have hAB : A ∪ B = Finset.univ := by
    ext v
    simp only [hAdef, hBdef, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    exact h01 (φ v)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    simp only [hAdef, hBdef, Finset.mem_filter, Finset.mem_univ, true_and] at hvA hvB
    rw [hvA] at hvB
    exact absurd hvB (by decide)
  have hedge : ∀ v w, G.Adj v w → (v ∈ A ∧ w ∈ B) ∨ (v ∈ B ∧ w ∈ A) := by
    intro v w hadj
    have hne : φ v ≠ φ w := φ.valid hadj
    rcases h01 (φ v) with hv | hv <;> rcases h01 (φ w) with hw | hw
    · exact absurd (hv.trans hw.symm) hne
    · exact Or.inl ⟨by simp [hAdef, hv], by simp [hBdef, hw]⟩
    · exact Or.inr ⟨by simp [hBdef, hv], by simp [hAdef, hw]⟩
    · exact absurd (hv.trans hw.symm) hne
  have hsum : A.card + B.card = m := by
    have h := Finset.card_union_of_disjoint hdisj
    rw [hAB, Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  by_cases hA : A.card ≤ 2
  · exact isKChoosable_two_of_bipartition hAB hdisj hedge hA
      (fun h => by omega)
  · -- Swap the parts: now `|B| ≤ 2`.
    have hB : B.card ≤ 2 := by omega
    have hedge' : ∀ v w, G.Adj v w → (v ∈ B ∧ w ∈ A) ∨ (v ∈ A ∧ w ∈ B) :=
      fun v w hadj => (hedge v w hadj).symm
    exact isKChoosable_two_of_bipartition (by rw [Finset.union_comm]; exact hAB)
      hdisj.symm hedge' hB (fun h => by omega)

/-! ### The extremal example `K_{2,4}` -/

/-- The complete bipartite graph `K_{2,4}` on `Fin 6`: parts
`{0, 1}` and `{2, 3, 4, 5}`. -/
private def K24 : SimpleGraph (Fin 6) where
  Adj v w := (v.val < 2) ≠ (w.val < 2)
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

private theorem K24_colorable_two : K24.Colorable 2 :=
  ⟨Coloring.mk (fun v => if v.val < 2 then 0 else 1) (by
    intro v w hadj
    by_cases hv : v.val < 2 <;> by_cases hw : w.val < 2
    · exact absurd (propext ⟨fun _ => hw, fun _ => hv⟩) hadj
    · simp [hv, hw]
    · simp [hv, hw]
    · exact absurd (propext ⟨fun h => absurd h hv, fun h => absurd h hw⟩) hadj)⟩

/-- `K_{2,4}` is not 2-choosable: lists `{0,1}, {2,3}` on the part of
size 2 and the four mixed pairs on the part of size 4. -/
private theorem K24_not_isKChoosable_two : ¬ K24.IsKChoosable 2 := by
  intro h
  obtain ⟨C, hC⟩ := h
    ![{0, 1}, {2, 3}, {0, 2}, {0, 3}, {1, 2}, {1, 3}]
    (by intro v; fin_cases v <;> decide)
  have h0 : C 0 = 0 ∨ C 0 = 1 := by
    have := hC 0; simpa using this
  have h1 : C 1 = 2 ∨ C 1 = 3 := by
    have := hC 1; simpa using this
  -- In each case the vertex of the size-4 part whose list is
  -- `{C 0, C 1}` is adjacent to both `0` and `1`: contradiction.
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · have hv := hC 2
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hv
    have hadj0 : C 2 ≠ C 0 := C.valid (by simp [K24] : K24.Adj 2 0)
    have hadj1 : C 2 ≠ C 1 := C.valid (by simp [K24] : K24.Adj 2 1)
    rw [h0] at hadj0; rw [h1] at hadj1
    simp at hv
    rcases hv with h | h
    · exact hadj0 h
    · exact hadj1 h
  · have hv := hC 3
    simp only [Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons] at hv
    have hadj0 : C 3 ≠ C 0 := C.valid (by simp [K24] : K24.Adj 3 0)
    have hadj1 : C 3 ≠ C 1 := C.valid (by simp [K24] : K24.Adj 3 1)
    rw [h0] at hadj0; rw [h1] at hadj1
    simp at hv
    rcases hv with h | h
    · exact hadj0 h
    · exact hadj1 h
  · have hv := hC 4
    simp only [Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons] at hv
    have hadj0 : C 4 ≠ C 0 := C.valid (by simp [K24] : K24.Adj 4 0)
    have hadj1 : C 4 ≠ C 1 := C.valid (by simp [K24] : K24.Adj 4 1)
    rw [h0] at hadj0; rw [h1] at hadj1
    simp at hv
    rcases hv with h | h
    · exact hadj0 h
    · exact hadj1 h
  · have hv := hC 5
    simp only [Matrix.cons_val] at hv
    have hadj0 : C 5 ≠ C 0 := C.valid (by simp [K24] : K24.Adj 5 0)
    have hadj1 : C 5 ≠ C 1 := C.valid (by simp [K24] : K24.Adj 5 1)
    rw [h0] at hadj0; rw [h1] at hadj1
    simp at hv
    rcases hv with h | h
    · exact hadj0 h
    · exact hadj1 h

/-! ### `n(2) = 6` -/

/-- Erdős, Rubin, and Taylor [ERT80] proved `n(2)=6`. -/
theorem erdos_629.variants.n_two : n 2 = 6 := by
  have hwitness : ∃ G : SimpleGraph (Fin 6), G.Colorable 2 ∧
      2 < G.listChromaticNumber :=
    ⟨K24, K24_colorable_two,
      two_lt_listChromaticNumber K24_not_isKChoosable_two⟩
  apply le_antisymm (Nat.sInf_le hwitness)
  by_contra hlt
  push Not at hlt
  obtain ⟨G, hG, hk⟩ := Nat.sInf_mem (s := {m : ℕ | ∃ G : SimpleGraph (Fin m),
    G.Colorable 2 ∧ 2 < G.listChromaticNumber}) ⟨6, hwitness⟩
  have hchoosable : G.IsKChoosable 2 :=
    isKChoosable_two_of_colorable_two hG (by omega)
  have := listChromaticNumber_le_two hchoosable
  omega


/-! ### Threshold correction: `n 0 = 1`, `n 1 = 2`, ERT bounds sharp at `k ≥ 1` -/

private theorem isKChoosable_of_le {V : Type*} {G : SimpleGraph V} {k l : ℕ}
    (hkl : k ≤ l) (h : G.IsKChoosable k) : G.IsKChoosable l := by
  intro L hL
  have hsub : ∀ v, ∃ t : Finset ℕ, t ⊆ L v ∧ t.card = k := fun v =>
    Finset.exists_subset_card_eq (by rw [hL v]; exact hkl)
  choose L' hL'sub hL'card using hsub
  obtain ⟨C, hC⟩ := h L' hL'card
  exact ⟨C, fun v => hL'sub v (hC v)⟩

private theorem lt_listChromaticNumber_of_not_isKChoosable
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (h : ¬ G.IsKChoosable k) : k < G.listChromaticNumber := by
  have hne : {j : ℕ | G.IsKChoosable j}.Nonempty :=
    ⟨Fintype.card V, isKChoosable_card G⟩
  have hmem : G.IsKChoosable G.listChromaticNumber := Nat.sInf_mem hne
  by_contra hle
  push Not at hle
  exact h (isKChoosable_of_le hle hmem)

private theorem listChromaticNumber_le_of_isKChoosable
    {V : Type*} {G : SimpleGraph V} {k : ℕ} (h : G.IsKChoosable k) :
    G.listChromaticNumber ≤ k :=
  Nat.sInf_le h

/-- Degenerate threshold: `n 0 = 1` (one isolated vertex is not
0-choosable; the empty graph is). -/
theorem n_zero : n 0 = 1 := by
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨⊥, ⟨Coloring.mk (fun _ => 0) (by simp)⟩, ?_⟩
    apply lt_listChromaticNumber_of_not_isKChoosable
    intro h
    obtain ⟨C, hC⟩ := h (fun _ => ∅) (by simp)
    exact absurd (hC 0) (by simp)
  · by_contra hlt
    push Not at hlt
    interval_cases hn : n 0
    · obtain ⟨G, -, hk⟩ := Nat.sInf_mem
        (s := {m : ℕ | ∃ G : SimpleGraph (Fin m), G.Colorable 2 ∧
          0 < G.listChromaticNumber})
        ⟨1, ⊥, ⟨Coloring.mk (fun _ => 0) (by simp)⟩,
          lt_listChromaticNumber_of_not_isKChoosable (G := (⊥ : SimpleGraph (Fin 1)))
            (by intro h; obtain ⟨C, hC⟩ := h (fun _ => ∅) (by simp);
                exact absurd (hC 0) (by simp))⟩
      rw [hn] at hk
      have hle : G.listChromaticNumber ≤ 0 :=
        listChromaticNumber_le_of_isKChoosable (by
          intro L hL; exact ⟨Coloring.mk (fun v => v.elim0) (fun {v} => v.elim0),
            fun v => v.elim0⟩)
      omega

/-- Threshold case: `n 1 = 2` (an edge is not 1-choosable with both lists
`{0}`; every graph on at most one vertex is 1-choosable). -/
theorem n_one : n 1 = 2 := by
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨⊤, ⟨Coloring.mk (fun v => v.val) (by
      intro v w hadj; simp [SimpleGraph.top_adj] at hadj ⊢; exact hadj)⟩, ?_⟩
    apply lt_listChromaticNumber_of_not_isKChoosable
    intro h
    obtain ⟨C, hC⟩ := h (fun _ => {0}) (by simp)
    have h0 : C 0 = 0 := by simpa using hC 0
    have h1 : C 1 = 0 := by simpa using hC 1
    exact C.valid (by simp [SimpleGraph.top_adj]) (h0.trans h1.symm)
  · by_contra hlt
    push Not at hlt
    have hwit : ∃ G : SimpleGraph (Fin 2), G.Colorable 2 ∧
        1 < G.listChromaticNumber :=
      ⟨⊤, ⟨Coloring.mk (fun v => v.val) (by
        intro v w hadj; simp [SimpleGraph.top_adj] at hadj ⊢; exact hadj)⟩,
       lt_listChromaticNumber_of_not_isKChoosable (by
        intro h
        obtain ⟨C, hC⟩ := h (fun _ => {0}) (by simp)
        have h0 : C 0 = 0 := by simpa using hC 0
        have h1 : C 1 = 0 := by simpa using hC 1
        exact C.valid (by simp [SimpleGraph.top_adj]) (h0.trans h1.symm))⟩
    obtain ⟨G, -, hk⟩ := Nat.sInf_mem
      (s := {m : ℕ | ∃ G : SimpleGraph (Fin m), G.Colorable 2 ∧
        1 < G.listChromaticNumber}) ⟨2, hwit⟩
    have hm : n 1 ≤ 1 := by omega
    -- The sInf witness lives on `Fin (n 1)` with `n 1 ≤ 1`, hence is
    -- 1-choosable: any two vertices coincide, so no edge constraint bites.
    have hchoosable : G.IsKChoosable 1 := by
      intro L hL
      by_cases hne : Nonempty (Fin (n 1))
      · obtain ⟨v₀⟩ := hne
        obtain ⟨c, hc⟩ : ∃ c, c ∈ L v₀ := by
          have := hL v₀
          exact Finset.card_pos.mp (by omega)
        refine ⟨Coloring.mk (fun _ => c) ?_, fun v => ?_⟩
        · intro v w hadj
          have hv : v = v₀ := by
            apply Fin.ext; have := v.isLt; have := v₀.isLt; omega
          have hw : w = v₀ := by
            apply Fin.ext; have := w.isLt; have := v₀.isLt; omega
          subst hv; subst hw; exact absurd hadj G.irrefl
        · have hv : v = v₀ := by
            apply Fin.ext; have := v.isLt; have := v₀.isLt; omega
          subst hv; exact hc
      · exact ⟨Coloring.mk (fun v => absurd ⟨v⟩ hne) (fun {v} => absurd ⟨v⟩ hne),
          fun v => absurd ⟨v⟩ hne⟩
    have hle := listChromaticNumber_le_of_isKChoosable hchoosable
    omega

/-- The ERT bound statement holds at the threshold `k = 1`:
`2^0 < n 1 ∧ n 1 < 1^2 * 2^3`. -/
theorem ert_bounds_one : 2 ^ (1 - 1) < n 1 ∧ n 1 < 1 ^ 2 * 2 ^ (1 + 2) := by
  rw [n_one]; norm_num

/-- The ERT bound statement fails at `k = 0` (upper bound is `0`), so the
fc hypothesis `1 ≤ k` in `ert_bounds` is sharp. -/
theorem ert_bounds_zero_false :
    ¬ (2 ^ (0 - 1) < n 0 ∧ n 0 < 0 ^ 2 * 2 ^ (0 + 2)) := by
  rw [n_zero]; norm_num

end Erdos629

#print axioms Erdos629.erdos_629.variants.n_two
#print axioms Erdos629.n_zero
#print axioms Erdos629.n_one
#print axioms Erdos629.ert_bounds_one
#print axioms Erdos629.ert_bounds_zero_false
