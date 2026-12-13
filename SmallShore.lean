import Solution
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! A small-shore transversal rigidity theorem for Erdős #629.
The relation between shores is arbitrary, not assumed complete.
The palette compression inequality also applies to larger shores. -/

set_option autoImplicit false
set_option warningAsError true

open Finset
open scoped BigOperators

namespace Erdos629.SmallShore

variable {I J : Type*} [Fintype I]

/-- A proper list colouring of the bipartite graph with cross relation E. -/
def CrossColorable (E : I → J → Prop) (L : I → Finset ℕ)
    (R : J → Finset ℕ) : Prop :=
  ∃ (f : I → ℕ) (g : J → ℕ), (∀ i, f i ∈ L i) ∧
    (∀ j, g j ∈ R j) ∧ ∀ i j, E i j → f i ≠ g j

noncomputable def used (E : I → J → Prop) (f : I → ℕ) (j : J) : Finset ℕ := by
  classical
  exact (Finset.univ.filter (fun i => E i j)).image f

def colors (f : I → ℕ) : Finset ℕ := Finset.univ.image f

theorem mem_used {E : I → J → Prop} {f : I → ℕ} {j : J} {c : ℕ} :
    c ∈ used E f j ↔ ∃ i, E i j ∧ f i = c := by
  classical
  simp [used]

theorem mem_colors {f : I → ℕ} {c : ℕ} :
    c ∈ colors f ↔ ∃ i, f i = c := by
  simp [colors]

theorem used_subset_colors (E : I → J → Prop) (f : I → ℕ) (j : J) :
    used E f j ⊆ colors f := by
  intro c hc
  obtain ⟨i,_,hi⟩ := mem_used.mp hc
  exact mem_colors.mpr ⟨i,hi⟩

theorem colors_card_le (f : I → ℕ) : (colors f).card ≤ Fintype.card I := by
  unfold colors
  exact Finset.card_image_le.trans_eq Finset.card_univ

/-- Exactly the obstruction seen by a fixed colouring of the left shore. -/
theorem no_coloring_iff_blocked (E : I → J → Prop) (L : I → Finset ℕ)
    (R : J → Finset ℕ) :
    ¬ CrossColorable E L R ↔
      ∀ f : I → ℕ, (∀ i, f i ∈ L i) → ∃ j, R j ⊆ used E f j := by
  classical
  constructor
  · intro h f hf
    by_contra hn
    have ex : ∀ j, ∃ c ∈ R j, c ∉ used E f j := by
      intro j
      by_contra hh
      apply hn
      refine ⟨j,?_⟩
      intro c hc
      by_contra hnc
      exact hh ⟨c,hc,hnc⟩
    choose g hg hgu using ex
    apply h
    refine ⟨f,g,hf,hg,?_⟩
    intro i j he hfgi
    exact hgu j (mem_used.mpr ⟨i,he,hfgi⟩)
  · intro h hc
    obtain ⟨f,g,hf,hg,hsep⟩ := hc
    obtain ⟨j,hsub⟩ := h f hf
    obtain ⟨i,hi,he⟩ := mem_used.mp (hsub (hg j))
    exact hsep i j hi he

omit [Fintype I] in
theorem left_choice {k : ℕ} (hk : 0<k) (L : I → Finset ℕ)
    (hL : ∀ i, (L i).card=k) : ∃ f : I → ℕ, ∀ i, f i ∈ L i := by
  classical
  have h : ∀ i, ∃ c, c ∈ L i := fun i =>
    Finset.card_pos.mp (by rw [hL i]; exact hk)
  choose f hf using h
  exact ⟨f,hf⟩

/-- A seed palette that hits all left lists and has fewer than k colours
always extends, even when every possible cross edge is present. -/
omit [Fintype I] in
theorem coloring_of_palette {k : ℕ} (E : I → J → Prop)
    (L : I → Finset ℕ) (R : J → Finset ℕ) (hR : ∀ j, (R j).card=k)
    (P : Finset ℕ) (hP : P.card<k)
    (hhit : ∀ i, ∃ c∈P, c∈L i) : CrossColorable E L R := by
  classical
  choose f hfP hfL using hhit
  have hex : ∀ j, ∃ c∈R j, c∉P := fun j =>
    Finset.exists_mem_notMem_of_card_lt_card (by rw [hR j]; exact hP)
  choose g hg hgn using hex
  exact ⟨f,g,hfL,hg,fun i j _ he => hgn j (he ▸ hfP i)⟩

noncomputable def hits (L : I → Finset ℕ) (P : Finset ℕ) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => ∃ c∈P, c∈L i)

/-- Seed expansion: a non-colourable assignment cannot have a palette
covering too many lists relative to its own size. This works for any
left-shore size and any cross-edge relation. -/
theorem palette_budget_of_bad {k : ℕ} (hk : 0<k) (E : I → J → Prop)
    (L : I → Finset ℕ) (R : J → Finset ℕ)
    (hL : ∀ i, (L i).card=k) (hR : ∀ j, (R j).card=k)
    (hbad : ¬ CrossColorable E L R) (P : Finset ℕ) :
    k + (hits L P).card ≤ Fintype.card I + P.card := by
  classical
  obtain ⟨f,hf⟩ := left_choice hk L hL
  let M : Finset I := Finset.univ.filter (fun i => ¬ ∃ c∈P, c∈L i)
  let Q := P ∪ M.image f
  have hc := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset I)) (fun i => ∃ c∈P, c∈L i)
  change (hits L P).card+M.card=Finset.univ.card at hc
  rw [Finset.card_univ] at hc
  have hq : Q.card ≤ P.card+M.card := (Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_image_le _)
  have hhit : ∀ i, ∃ c∈Q, c∈L i := by
    intro i
    by_cases h : ∃ c∈P,c∈L i
    · obtain ⟨c,hc,hl⟩ := h
      exact ⟨c,Finset.mem_union_left _ hc,hl⟩
    · have hi : i∈M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      exact ⟨f i,Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi),hf i⟩
  by_contra! hn
  exact hbad (coloring_of_palette E L R hR Q (by omega) hhit)

/-- Every obstruction at the exact small-shore threshold must block
every colour selection using a vertex adjacent to the entire shore. -/
theorem full_blocker {k : ℕ} (E : I → J → Prop) (L : I → Finset ℕ)
    (R : J → Finset ℕ) (hI : Fintype.card I=k)
    (hR : ∀ j, (R j).card=k) (hbad : ¬ CrossColorable E L R)
    (f : I → ℕ) (hf : ∀ i, f i ∈ L i) :
    Function.Injective f ∧ ∃ j, (∀ i, E i j) ∧ R j=colors f := by
  classical
  obtain ⟨j,hj⟩ := (no_coloring_iff_blocked E L R).mp hbad f hf
  have hsub := hj.trans (used_subset_colors E f j)
  have hle := Finset.card_le_card hsub
  have hge := colors_card_le f
  have hc : (colors f).card=Fintype.card I := by rw [hR j] at hle; omega
  have he : R j=colors f :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hc,hI,hR j])
  have hi : Function.Injective f := by
    have hh : (Finset.univ.image f).card=(Finset.univ : Finset I).card := by
      simpa [colors] using hc
    have hinj := Finset.card_image_iff.mp hh
    intro a b hab
    exact hinj (Finset.mem_univ a) (Finset.mem_univ b) hab
  refine ⟨hi,j,?_,he⟩
  intro i
  have hm : f i∈colors f := mem_colors.mpr ⟨i,rfl⟩
  rw [← he] at hm
  obtain ⟨i',hi',hii⟩ := mem_used.mp (hj hm)
  have hEq := hi hii
  simpa [hEq] using hi'

/-- No two left lists may intersect in a bad assignment with exactly k
vertices on the left. The proof chooses their shared colour simultaneously. -/
theorem pairwise_disjoint_of_bad {k : ℕ} (hk : 0<k)
    (E : I → J → Prop) (L : I → Finset ℕ) (R : J → Finset ℕ)
    (hI : Fintype.card I=k) (hL : ∀ i, (L i).card=k)
    (hR : ∀ j, (R j).card=k) (hbad : ¬ CrossColorable E L R) :
    ∀ i i', i≠i' → Disjoint (L i) (L i') := by
  classical
  intro i i' hne
  apply Finset.disjoint_left.mpr
  intro c hc hc'
  obtain ⟨f,hf⟩ := left_choice hk L hL
  let g : I → ℕ := fun u => if u=i then c else if u=i' then c else f u
  have hg : ∀ u, g u∈L u := by
    intro u
    by_cases h : u=i
    · subst u
      simp [g,hc]
    · by_cases h' : u=i'
      · subst u
        simp [g,h,hc']
      · simp [g,h,h',hf u]
  have hinj := (full_blocker E L R hI hR hbad g hg).1
  have he : g i=g i' := by simp [g,Ne.symm hne]
  exact hne (hinj he)

/-- Disjoint lists recover the entire tuple from its unordered set of colours. -/
theorem colors_injective_of_disjoint (L : I → Finset ℕ)
    (hd : ∀ i i', i≠i' → Disjoint (L i) (L i'))
    {f g : I → ℕ} (hf : ∀ i,f i∈L i) (hg : ∀ i,g i∈L i)
    (he : colors f=colors g) : f=g := by
  funext i
  have hm : f i∈colors f := mem_colors.mpr ⟨i,rfl⟩
  rw [he] at hm
  obtain ⟨j,hj⟩ := mem_colors.mp hm
  have hij : i=j := by
    by_contra hn
    have hi' : f i∈L j := hj ▸ hg j
    exact Finset.disjoint_left.mp (hd i j hn) (hf i) hi'
  subst j
  exact hj.symm

/-- Exact structural equivalence for any cross relation and any list law.
The converse only needs the full-blocker condition. -/
theorem bad_iff_transversal_blockers {k : ℕ} (hk : 0<k)
    (E : I → J → Prop) (L : I → Finset ℕ) (R : J → Finset ℕ)
    (hI : Fintype.card I=k) (hL : ∀ i, (L i).card=k)
    (hR : ∀ j, (R j).card=k) :
    ¬ CrossColorable E L R ↔
      (∀ i i', i≠i' → Disjoint (L i) (L i')) ∧
      ∀ f : I → ℕ, (∀ i,f i∈L i) →
        ∃ j, (∀ i,E i j) ∧ R j=colors f := by
  constructor
  · intro hb
    exact ⟨pairwise_disjoint_of_bad hk E L R hI hL hR hb,
      fun f hf => (full_blocker E L R hI hR hb f hf).2⟩
  · intro hb
    apply (no_coloring_iff_blocked E L R).mpr
    intro f hf
    obtain ⟨j,hE,hEq⟩ := hb.2 f hf
    refine ⟨j,?_⟩
    intro c hc
    rw [hEq] at hc
    obtain ⟨i,hi⟩ := mem_colors.mp hc
    exact mem_used.mpr ⟨i,hE i,hi⟩

/-- There are k^k distinct transversals, so distinct right-hand blocking
vertices are required; in fact they must all be universal across the cut. -/
theorem universal_blocker_count [Fintype J] {k : ℕ} (hk : 0<k)
    (E : I → J → Prop) (L : I → Finset ℕ) (R : J → Finset ℕ)
    (hI : Fintype.card I=k) (hL : ∀ i, (L i).card=k)
    (hR : ∀ j, (R j).card=k) (hb : ¬ CrossColorable E L R) :
    ∃ U : Finset J, (∀ j∈U, ∀ i,E i j) ∧ k^k ≤ U.card := by
  classical
  let U : Finset J := Finset.univ.filter (fun j => ∀ i,E i j)
  let T := (i : I) → ↥(L i)
  have h : ∀ f : T, ∃ j : ↥U, R j.val=colors (fun i => (f i).val) := by
    intro f
    obtain ⟨j,he,heq⟩ := (full_blocker E L R hI hR hb
      (fun i => (f i).val) (fun i => (f i).property)).2
    exact ⟨⟨j,by simp [U,he]⟩,heq⟩
  choose b hb' using h
  have hinj : Function.Injective b := by
    intro f g he
    have hc : colors (fun i => (f i).val)=colors (fun i => (g i).val) := by
      rw [← hb' f,← hb' g,he]
    have hf := colors_injective_of_disjoint L
      (pairwise_disjoint_of_bad hk E L R hI hL hR hb)
      (fun i => (f i).property) (fun i => (g i).property) hc
    funext i
    exact Subtype.ext (congrFun hf i)
  have hc := Fintype.card_le_of_injective b hinj
  have hT : Fintype.card T=k^k := by
    simp [T,Fintype.card_pi,Fintype.card_coe,hL,hI]
  rw [hT,Fintype.card_coe] at hc
  exact ⟨U,fun j hj => (Finset.mem_filter.mp hj).2,hc⟩

/-- If the opposite shore has too few universal vertices, every assignment
of k-element lists is colourable, even with arbitrary missing cross edges. -/
theorem coloring_of_few_universal [Fintype J] {k : ℕ} (hk : 0<k)
    (E : I → J → Prop) (L : I → Finset ℕ) (R : J → Finset ℕ)
    (hI : Fintype.card I=k) (hL : ∀ i, (L i).card=k)
    (hR : ∀ j, (R j).card=k) (hB : Fintype.card J<k^k) :
    CrossColorable E L R := by
  classical
  by_contra hb
  obtain ⟨U,_,hU⟩ := universal_blocker_count hk E L R hI hL hR hb
  have hc := Finset.card_le_univ U
  omega

/-- The same statement on actual SimpleGraph list colourings. -/
def crossGraph (E : I → J → Prop) : SimpleGraph (I ⊕ J) where
  Adj v w := match v,w with
    | Sum.inl i, Sum.inr j => E i j
    | Sum.inr j, Sum.inl i => E i j
    | _,_ => False
  symm := ⟨by
    intro v w h
    cases v <;> cases w <;> exact h⟩
  loopless := ⟨by intro v h; cases v <;> exact h⟩

omit [Fintype I] in
theorem cross_graph_coloring_iff (E : I → J → Prop) (L : I → Finset ℕ)
    (R : J → Finset ℕ) :
    CrossColorable E L R ↔
      ∃ C : (crossGraph E).Coloring ℕ, ∀ v, C v∈Sum.elim L R v := by
  constructor
  · rintro ⟨f,g,hf,hg,hsep⟩
    refine ⟨SimpleGraph.Coloring.mk (Sum.elim f g) ?_,?_⟩
    · intro v w he
      cases v with
      | inl i =>
        cases w with
        | inl i' => exact False.elim he
        | inr j => exact hsep i j he
      | inr j =>
        cases w with
        | inl i => exact (hsep i j he).symm
        | inr j' => exact False.elim he
    · intro v
      cases v with
      | inl i => exact hf i
      | inr j => exact hg j
  · rintro ⟨C,hC⟩
    exact ⟨fun i => C (Sum.inl i),fun j => C (Sum.inr j),
      fun i => hC (Sum.inl i),fun j => hC (Sum.inr j),
      fun i j h => C.valid (show (crossGraph E).Adj (Sum.inl i) (Sum.inr j) from h)⟩

theorem small_shore_choosable [Fintype J] {k : ℕ} (hk : 0<k)
    (E : I → J → Prop) (hI : Fintype.card I=k)
    (hJ : Fintype.card J<k^k) : (crossGraph E).IsKChoosable k := by
  intro L hL
  let A : I → Finset ℕ := fun i => L (Sum.inl i)
  let B : J → Finset ℕ := fun j => L (Sum.inr j)
  have he := coloring_of_few_universal hk E A B hI
    (fun i => hL (Sum.inl i)) (fun j => hL (Sum.inr j)) hJ
  obtain ⟨C,hC⟩ := (cross_graph_coloring_iff E A B).mp he
  refine ⟨C,?_⟩
  intro v
  cases v <;> exact hC _

/-- Sharpness witness: one right vertex for every function Fin k → Fin k.
The coding uses an equivalence to a finite ordinal, not arithmetic bounds
on the colour labels. -/
noncomputable def code (k : ℕ) (p : Fin k × Fin k) : ℕ :=
  ((Fintype.equivFin (Fin k × Fin k)) p).val

theorem code_injective (k : ℕ) : Function.Injective (code k) := by
  intro p q h
  apply (Fintype.equivFin (Fin k × Fin k)).injective
  exact Fin.ext h

noncomputable def leftList (k : ℕ) (i : Fin k) : Finset ℕ :=
  Finset.univ.image (fun j : Fin k => code k (i,j))

noncomputable def rightList (k : ℕ) (f : Fin k → Fin k) : Finset ℕ :=
  colors (fun i => code k (i,f i))

theorem leftList_card (k : ℕ) (i : Fin k) : (leftList k i).card=k := by
  unfold leftList
  rw [Finset.card_image_of_injective _ (by
    intro a b h
    exact congrArg Prod.snd (code_injective k h)),Finset.card_univ,Fintype.card_fin]

theorem rightList_card (k : ℕ) (f : Fin k → Fin k) : (rightList k f).card=k := by
  unfold rightList colors
  rw [Finset.card_image_of_injective _ (by
    intro a b h
    exact congrArg Prod.fst (code_injective k h)),Finset.card_univ,Fintype.card_fin]

theorem sharp_bad_assignment (k : ℕ) :
    ¬ CrossColorable (fun (_ : Fin k) (_ : Fin k → Fin k) => True)
      (leftList k) (rightList k) := by
  classical
  apply (no_coloring_iff_blocked _ _ _).mpr
  intro f hf
  have h : ∀ i, ∃ j : Fin k, code k (i,j)=f i := by
    intro i
    have hh := hf i
    unfold leftList at hh
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hh
    exact ⟨j,hj⟩
  choose g hg using h
  refine ⟨g,?_⟩
  intro c hc
  obtain ⟨i,hi⟩ := mem_colors.mp hc
  exact mem_used.mpr ⟨i,trivial,(hg i).symm.trans hi⟩

theorem sharp_graph_not_choosable (k : ℕ) :
    ¬ (crossGraph (fun (_ : Fin k) (_ : Fin k → Fin k) => True)).IsKChoosable k := by
  intro h
  let L := Sum.elim (leftList k) (rightList k)
  have hL : ∀ v,(L v).card=k := by
    intro v
    cases v with
    | inl i => exact leftList_card k i
    | inr f => exact rightList_card k f
  obtain ⟨C,hC⟩ := h L hL
  exact sharp_bad_assignment k ((cross_graph_coloring_iff _ _ _).mpr ⟨C,hC⟩)

/-- The constructed right shore has precisely the optimal number of vertices. -/
theorem sharp_right_card (k : ℕ) : Fintype.card (Fin k → Fin k)=k^k := by
  simp


/-- Universal right vertices; a missing edge prevents the vertex from
blocking any full transversal of a k-vertex left shore. -/
noncomputable def universalRight [Fintype J] (E : I → J → Prop) : Finset J := by
  classical
  exact Finset.univ.filter (fun j => ∀ i, E i j)

omit [Fintype I] in
theorem mem_universalRight [Fintype J] {E : I → J → Prop} {j : J} :
    j∈universalRight E ↔ ∀ i, E i j := by
  classical
  simp [universalRight]

/-- Exact graph classification: total right-shore size alone is not the
invariant. Only the number of vertices adjacent to the entire small shore
matters. This also proves necessity at every larger opposite-shore size. -/
theorem small_shore_choosable_iff [Fintype J] {k : ℕ} (hk : 0<k)
    (E : I → J → Prop) (hI : Fintype.card I=k) :
    (crossGraph E).IsKChoosable k ↔ (universalRight E).card<k^k := by
  classical
  constructor
  · intro hchoosable
    by_contra! hn
    let e : I ≃ Fin k := Fintype.equivFinOfCardEq hI
    let U := universalRight E
    let T := Fin k → Fin k
    have hcard : Fintype.card T ≤ Fintype.card ↥U := by
      change Fintype.card (Fin k → Fin k) ≤ Fintype.card ↥U
      rw [sharp_right_card,Fintype.card_coe]
      exact hn
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
    let b : T → J := fun f => (emb f).val
    have hb : Function.Injective b := by
      intro f g he
      exact emb.injective (Subtype.ext he)
    let L : I → Finset ℕ := fun i => leftList k (e i)
    let R : J → Finset ℕ := fun j =>
      if h : ∃ f : T, b f=j then rightList k (Classical.choose h) else Finset.range k
    have hR : ∀ j, (R j).card=k := by
      intro j
      unfold R
      split
      · exact rightList_card _ _
      · exact Finset.card_range _
    have hRb (f : T) : R (b f)=rightList k f := by
      let hex : ∃ g : T, b g=b f := ⟨f,rfl⟩
      show (if h : ∃ g : T, b g=b f then rightList k (Classical.choose h) else Finset.range k)=_
      rw [dif_pos hex]
      exact congrArg (rightList k) (hb (Classical.choose_spec hex))
    have hLists : ∀ v, (Sum.elim L R v).card=k := by
      intro v
      cases v with
      | inl i => exact leftList_card k (e i)
      | inr j => exact hR j
    obtain ⟨C,hC⟩ := hchoosable (Sum.elim L R) hLists
    obtain ⟨f,g,hf,hg,hsep⟩ := (cross_graph_coloring_iff E L R).mpr ⟨C,hC⟩
    have hex : ∀ i : Fin k, ∃ j : Fin k, code k (i,j)=f (e.symm i) := by
      intro i
      have hm : f (e.symm i)∈leftList k i := by
        simpa [L] using hf (e.symm i)
      unfold leftList at hm
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hm
      exact ⟨j,hj⟩
    choose v hv using hex
    have hblocked := hg (b v)
    rw [hRb v] at hblocked
    obtain ⟨i,hi⟩ := mem_colors.mp hblocked
    have hE : E (e.symm i) (b v) :=
      mem_universalRight.mp (emb v).property (e.symm i)
    exact hsep (e.symm i) (b v) hE ((hv i).symm.trans hi)
  · intro hcap L hL
    let A : I → Finset ℕ := fun i => L (Sum.inl i)
    let B : J → Finset ℕ := fun j => L (Sum.inr j)
    have hgood : CrossColorable E A B := by
      by_contra hb
      obtain ⟨U,hU,hcard⟩ := universal_blocker_count hk E A B hI
        (fun i => hL (Sum.inl i)) (fun j => hL (Sum.inr j)) hb
      have hsub : U⊆universalRight E := fun j hj =>
        mem_universalRight.mpr (hU j hj)
      exact (not_le_of_gt hcap) (hcard.trans (Finset.card_le_card hsub))
    obtain ⟨C,hC⟩ := (cross_graph_coloring_iff E A B).mp hgood
    refine ⟨C,?_⟩
    intro v
    cases v <;> exact hC _

#print axioms small_shore_choosable_iff
#print axioms palette_budget_of_bad
#print axioms bad_iff_transversal_blockers
#print axioms universal_blocker_count
#print axioms small_shore_choosable
#print axioms sharp_graph_not_choosable
#print axioms sharp_right_card

end Erdos629.SmallShore
