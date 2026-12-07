module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susumu Nishimura, "Schlegel Diagram and
   Optimizable Immediate Snapshot Protocol", arXiv:1711.07135, https://arxiv.org/abs/1711.07135.
   Original paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1711_07135.IteratedProtocol
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Three-Process Five-Name Renaming Protocol, Specialization, and Joint Witnesses

This module formalizes the concrete 3-process 5-name renaming protocol of Section 4.1 of
Nishimura's *"Schlegel Diagram and Optimizable Immediate Snapshot Protocol"* (`arXiv:1711.07135`,
`main.tex`, lines 1396--1677), together with concrete 3-process joint non-vacuity witnesses for
all main protocol theorems:

1. **Task and decision map (`main.tex`, lines 1396--1466)**: `renamingTask` formalizes the
   colored 3-process 5-name renaming task `(I, O, Φ)`, and `renamingDecision` formalizes `δ`
   verbatim from `main.tex`, lines 1420--1452. `renamingDecision_isDecisionMap` proves
   unconditionally that `δ` is a color-preserving decision map solving `renamingTask`.
2. **Process-2 execution trace example (`main.tex`, lines 1499--1560)**:
   `renaming_proc2_desc_0_2`, `renaming_proc2_desc_0_1`, `renaming_proc2_desc_1_2`, and
   `renaming_proc2_trace_value` verify the exact descendant output sets `{0, 1, 3}`, `{0, 1}`,
   and `{1}` along Nishimura's trace for process 2.
3. **Corrected Algorithm 5 specialization**: `specializedRenamingGuard` gives the exact explicit
   early-decision guards obtained by specializing Algorithm 4 to `renamingDecision`, proved both
   sound and complete (`specializedRenamingGuard_iff_descendants`) with respect to
   `renamingDecision '' descendants = {u}`, hence solving `renamingTask` via
   `optIIS_solves_coloredTask`.
4. **Formalization-note counterexamples to the literal off-by-one guards in Algorithm 5
   (`algo:IISrenam`, `main.tex`, lines 1592--1643)**: `literalAlgo5_collision_round1` and
   `literalAlgo5_collision_iter2` exhibit genuine asynchronous executions in which the literal
   `d = 1` guards cause two processes to return identical names (`0 = 0` and `3 = 3`), and
   `literalAlgo5_post_increment_k_mismatch` documents the pre-increment `k` guard mismatch after
   `IIS(k + 1, n)`.
5. **Joint non-vacuity witnesses**: concrete 3-process executions witnessing `lem_WOScanSchlegel`,
   `th_ISprotocol`, `isPrimeOutputs_isImmediateSnapshot`, `th_IIS`, `iis_solves_coloredTask`,
   `optIIS_sound`, and `optIIS_solves_coloredTask`.

## References

* Susumu Nishimura, *"Schlegel Diagram and Optimizable Immediate Snapshot Protocol"*,
  `arXiv:1711.07135`, Section 4.1.
-/

namespace Papers.arxiv_1711_07135

open Finset PreAbstractSimplicialComplex
open Cslib.Distributed.SetAgreement

public section

/-! ### 3-Process 5-Name Renaming Task `(I, O, Φ)` -/

section RenamingTask

local instance instNonemptyStepViewLocal {P V : Type*} [Nonempty P] :
    Nonempty (StepView P V) :=
  ⟨⟨Classical.arbitrary P, ∅⟩⟩

private theorem fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

/-- Input complex `I = cl({0, 1, 2})` for the 3-process renaming task (`main.tex`, line 1407). -/
@[expose] def renamingInput : PreAbstractSimplicialComplex (Fin 3) :=
  simplex (Finset.univ : Finset (Fin 3))

/-- Characterization of `renamingInput` as the full 2-simplex on `Fin 3`. -/
theorem renamingInput_eq :
    renamingInput = simplex (Finset.univ : Finset (Fin 3)) := by rfl

/-- Output complex `O` for the 3-process 5-name renaming task (`main.tex`, lines 1410--1412,
1459--1465): nonempty sets of `(process, name) : Fin 3 × Fin 5` with distinct process colors
and distinct assigned names. -/
def renamingOutput : PreAbstractSimplicialComplex (Fin 3 × Fin 5) where
  faces := {τ | τ.Nonempty ∧
    IsChromaticSimplex (Prod.fst : Fin 3 × Fin 5 → Fin 3) τ ∧
    IsChromaticSimplex (Prod.snd : Fin 3 × Fin 5 → Fin 5) τ}
  isRelLowerSet_faces := by
    rintro τ ⟨hne, hproc, hname⟩
    exact ⟨hne, fun {τ'} hsub hne' => ⟨hne', hproc.mono hsub, hname.mono hsub⟩⟩

/-- Membership characterization for `renamingOutput`. -/
theorem mem_renamingOutput_iff {τ : Finset (Fin 3 × Fin 5)} :
    τ ∈ renamingOutput ↔
      τ.Nonempty ∧
      IsChromaticSimplex (Prod.fst : Fin 3 × Fin 5 → Fin 3) τ ∧
      IsChromaticSimplex (Prod.snd : Fin 3 × Fin 5 → Fin 5) τ :=
  Iff.rfl

/-- Carrier map `Φ(σ)` for 3-process 5-name renaming: faces of `renamingOutput` whose process
colors lie in `σ`. -/
def renamingCarrierMap (σ : Finset (Fin 3)) : PreAbstractSimplicialComplex (Fin 3 × Fin 5) where
  faces := {τ | τ ∈ renamingOutput ∧ τ.image Prod.fst ⊆ σ}
  isRelLowerSet_faces := by
    rintro τ ⟨hτ, hsub⟩
    refine ⟨(renamingOutput.isRelLowerSet_faces hτ).1, fun {τ'} hτ'τ hne' => ?_⟩
    exact ⟨(renamingOutput.isRelLowerSet_faces hτ).2 hτ'τ hne',
      (Finset.image_subset_image hτ'τ).trans hsub⟩

/-- Membership characterization for `renamingCarrierMap`. -/
theorem mem_renamingCarrierMap_iff {σ : Finset (Fin 3)} {τ : Finset (Fin 3 × Fin 5)} :
    τ ∈ renamingCarrierMap σ ↔ τ ∈ renamingOutput ∧ τ.image Prod.fst ⊆ σ :=
  Iff.rfl

/-- Helper: every simplex `τ ∈ renamingOutput` extends to a 3-vertex facet in `renamingOutput`. -/
private theorem renamingOutput_isPure : IsPure renamingOutput 2 := by
  rw [isPure_iff]
  intro τ hτ
  have hstep : ∀ (k : ℕ) (ρ : Finset (Fin 3 × Fin 5)),
      ρ ∈ renamingOutput → 3 - ρ.card = k →
      ∃ ρ' ∈ renamingOutput, ρ ⊆ ρ' ∧ ρ'.card = 3 := by
    intro k
    induction k with
    | zero =>
      intro ρ hρ hk
      obtain ⟨-, hproc, -⟩ := mem_renamingOutput_iff.mp hρ
      have hle : ρ.card ≤ 3 := by
        rw [← hproc.card_image_color]
        exact (Finset.card_le_univ _).trans (by simp)
      exact ⟨ρ, hρ, Subset.rfl, by omega⟩
    | succ m ih =>
      intro ρ hρ hm
      obtain ⟨hne, hproc, hname⟩ := mem_renamingOutput_iff.mp hρ
      have hcard_lt : ρ.card < 3 := by omega
      have hproc_card : (ρ.image Prod.fst).card < (Finset.univ : Finset (Fin 3)).card := by
        rw [hproc.card_image_color]
        simpa using hcard_lt
      obtain ⟨p, -, hp_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hproc_card
      have hname_card : (ρ.image Prod.snd).card < (Finset.univ : Finset (Fin 5)).card := by
        rw [hname.card_image_color]
        simp only [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨a, -, ha_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hname_card
      have hpa_not : (p, a) ∉ ρ := fun h => hp_not (Finset.mem_image_of_mem Prod.fst h)
      have hins_mem : insert (p, a) ρ ∈ renamingOutput := by
        rw [mem_renamingOutput_iff]
        refine ⟨Finset.insert_nonempty _ _, isChromaticSimplex_iff.mpr ?_,
          isChromaticSimplex_iff.mpr ?_⟩
        · intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hx <;>
            rcases Finset.mem_insert.mp hy with rfl | hy
          · rfl
          · exfalso
            have h1 : p = y.1 := hxy
            exact hp_not (h1 ▸ Finset.mem_image_of_mem Prod.fst hy)
          · exfalso
            have h1 : p = x.1 := hxy.symm
            exact hp_not (h1 ▸ Finset.mem_image_of_mem Prod.fst hx)
          · exact hproc.eq_of_color_eq hx hy hxy
        · intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hx <;>
            rcases Finset.mem_insert.mp hy with rfl | hy
          · rfl
          · exfalso
            have h1 : a = y.2 := hxy
            exact ha_not (h1 ▸ Finset.mem_image_of_mem Prod.snd hy)
          · exfalso
            have h1 : a = x.2 := hxy.symm
            exact ha_not (h1 ▸ Finset.mem_image_of_mem Prod.snd hx)
          · exact hname.eq_of_color_eq hx hy hxy
      have hcard_ins : (insert (p, a) ρ).card = ρ.card + 1 := Finset.card_insert_of_notMem hpa_not
      obtain ⟨ρ', hρ', hsub', hcard'⟩ := ih (insert (p, a) ρ) hins_mem (by omega)
      exact ⟨ρ', hρ', (Finset.subset_insert _ _).trans hsub', hcard'⟩
  exact hstep (3 - τ.card) τ hτ rfl

/-- The bundled 3-process 5-name renaming task (`main.tex`, lines 1396--1466). -/
def renamingTask : ColoredTask (Fin 3) (Fin 3 × Fin 5) (Fin 3) 2 where
  colorIn := id
  colorOut := Prod.fst
  input := renamingInput
  output := renamingOutput
  input_pure := isPure_simplex (by simp)
  output_pure := renamingOutput_isPure
  input_chromatic := isChromaticComplex_simplex_iff.mpr
    (isChromaticSimplex_iff.mpr fun _ _ _ _ h => h)
  output_chromatic := isChromaticComplex_iff.mpr fun _ hτ => (mem_renamingOutput_iff.mp hτ).2.1
  carrierMap := renamingCarrierMap
  carrierMap_le := fun _ _ _ hτ => (mem_renamingCarrierMap_iff.mp hτ).1
  carrierMap_mono := fun _ _ _ _ hsub _ hτ =>
    mem_renamingCarrierMap_iff.mpr
      ⟨(mem_renamingCarrierMap_iff.mp hτ).1, (mem_renamingCarrierMap_iff.mp hτ).2.trans hsub⟩
  carrierMap_colors := fun σ _ => by
    refine ⟨fun τ hτ => ?_, fun c hc => ?_⟩
    · simpa using (mem_renamingCarrierMap_iff.mp hτ).2
    · have hcσ : c ∈ σ := by simpa using hc
      refine ⟨{(c, 0)}, mem_renamingCarrierMap_iff.mpr ⟨mem_renamingOutput_iff.mpr
        ⟨Finset.singleton_nonempty _, isChromaticSimplex_singleton _ _,
         isChromaticSimplex_singleton _ _⟩, by simp [hcσ]⟩, by simp⟩

/-- The input complex of `renamingTask` is `renamingInput`. -/
theorem renamingTask_input : renamingTask.input = renamingInput := by rfl

/-- The input coloring of `renamingTask` is `id`. -/
theorem renamingTask_colorIn : renamingTask.colorIn = id := by rfl

/-- The carrier map of `renamingTask` is `renamingCarrierMap`. -/
theorem renamingTask_carrierMap : renamingTask.carrierMap = renamingCarrierMap := by rfl

/-! ### Decision Map `δ` (`main.tex`, lines 1420--1452) and Validity Proof -/

/-- Level-1 vertex `(0, {0, 1, 2}) ∈ V(Ch¹ I)`. -/
@[expose] def v0all : IterChVertex (Fin 3) (Fin 3) 1 := ⟨0, Finset.univ⟩

/-- Unfolding lemma for `v0all`. -/
theorem v0all_eq : v0all = ⟨0, Finset.univ⟩ := by rfl

/-- Level-1 vertex `(1, {0, 1, 2}) ∈ V(Ch¹ I)`. -/
@[expose] def v1all : IterChVertex (Fin 3) (Fin 3) 1 := ⟨1, Finset.univ⟩

/-- Unfolding lemma for `v1all`. -/
theorem v1all_eq : v1all = ⟨1, Finset.univ⟩ := by rfl

/-- Level-1 vertex `(2, {0, 1, 2}) ∈ V(Ch¹ I)`. -/
@[expose] def v2all : IterChVertex (Fin 3) (Fin 3) 1 := ⟨2, Finset.univ⟩

/-- Unfolding lemma for `v2all`. -/
theorem v2all_eq : v2all = ⟨2, Finset.univ⟩ := by rfl

/-- The name in `Fin 5` assigned by Nishimura's renaming decision map `δ`
(`main.tex`, lines 1420--1452) to a vertex `w : IterChVertex (Fin 3) (Fin 3) 2`:
* `4` if `π_{2,1}(w) = (0, {0, 1, 2})`;
* `3` if `π_{2,1}(w) ∈ {(1, {0, 1, 2}), (2, {0, 1, 2})}` and
  `{(1, {0, 1, 2}), (2, {0, 1, 2})} ⊈ w.seen`;
* `2` if either `w.proc = 1` and `{(1, {0, 1, 2}), (2, {0, 1, 2})} ⊆ w.seen`,
  or `π_{2,1}(w) = (i, {i, j})` with `i < j`;
* `1` if either `w.proc = 2` and `{(1, {0, 1, 2}), (2, {0, 1, 2})} ⊆ w.seen`,
  or `π_{2,1}(w) = (i, {i, j})` with `i > j`;
* `0` otherwise (in particular whenever `π_{2,1}(w) = (i, {i})`). -/
noncomputable def renamingName (w : IterChVertex (Fin 3) (Fin 3) 2) : Fin 5 :=
  let u : IterChVertex (Fin 3) (Fin 3) 1 := chromaticParent (iterChColor id) w
  if u = v0all then
    4
  else if u.seen = Finset.univ then
    if v1all ∈ w.seen ∧ v2all ∈ w.seen then
      if w.proc = 1 then 2 else 1
    else
      3
  else if u.seen.card = 2 then
    if ∃ j ∈ u.seen, u.proc < j then 2 else 1
  else
    0

/-- The color-preserving renaming decision map `δ : IterChVertex (Fin 3) (Fin 3) 2 → Fin 3 × Fin 5`
(`main.tex`, lines 1415--1465). -/
@[expose] noncomputable def renamingDecision (w : IterChVertex (Fin 3) (Fin 3) 2) : Fin 3 × Fin 5 :=
  (w.proc, renamingName w)

/-- Explicit value equations for `renamingName` on every branch of `main.tex`, lines 1420--1452. -/
theorem renamingName_of_parent_v0all {w : IterChVertex (Fin 3) (Fin 3) 2}
    (h : chromaticParent (iterChColor id) w = v0all) :
    renamingName w = 4 := by
  simp [renamingName, h]

theorem renamingName_of_parent_univ_not_both {w : IterChVertex (Fin 3) (Fin 3) 2}
    (hp : chromaticParent (iterChColor id) w = v1all ∨
      chromaticParent (iterChColor id) w = v2all)
    (hnb : ¬ (v1all ∈ w.seen ∧ v2all ∈ w.seen)) :
    renamingName w = 3 := by
  have hv10 : v1all ≠ v0all := by decide
  have hv20 : v2all ≠ v0all := by decide
  have hv1u : v1all.seen = Finset.univ := rfl
  have hv2u : v2all.seen = Finset.univ := rfl
  rcases hp with h | h
  · simp [renamingName, h, hv10, hv1u, hnb]
  · simp [renamingName, h, hv20, hv2u, hnb]

theorem renamingName_of_both_proc1 {w : IterChVertex (Fin 3) (Fin 3) 2}
    (hp : chromaticParent (iterChColor id) w = v1all)
    (hb : v1all ∈ w.seen ∧ v2all ∈ w.seen) (hcol : w.proc = 1) :
    renamingName w = 2 := by
  have hv10 : v1all ≠ v0all := by decide
  have hv1u : v1all.seen = Finset.univ := rfl
  simp [renamingName, hp, hv10, hv1u, hb, hcol]

theorem renamingName_of_both_proc2 {w : IterChVertex (Fin 3) (Fin 3) 2}
    (hp : chromaticParent (iterChColor id) w = v2all)
    (hb : v1all ∈ w.seen ∧ v2all ∈ w.seen) (hcol : w.proc = 2) :
    renamingName w = 1 := by
  have hv20 : v2all ≠ v0all := by decide
  have hv2u : v2all.seen = Finset.univ := rfl
  simp [renamingName, hp, hv20, hv2u, hb, hcol]

theorem renamingName_of_pair_lt {w : IterChVertex (Fin 3) (Fin 3) 2} {i j : Fin 3}
    (hij : i < j) (hp : chromaticParent (iterChColor id) w = ⟨i, {i, j}⟩) :
    renamingName w = 2 := by
  have hne : i ≠ j := ne_of_lt hij
  have hcard : ({i, j} : Finset (Fin 3)).card = 2 := Finset.card_pair hne
  have hnotuniv : ({i, j} : Finset (Fin 3)) ≠ Finset.univ := by
    intro h
    have := congrArg Finset.card h
    simp [hcard] at this
  have hnot0 : (⟨i, {i, j}⟩ : StepView (Fin 3) (Fin 3)) ≠ v0all := fun h =>
    hnotuniv (congrArg StepView.seen h)
  simp [renamingName, hp, hnot0, hnotuniv, hcard, hij]

theorem renamingName_of_pair_gt {w : IterChVertex (Fin 3) (Fin 3) 2} {i j : Fin 3}
    (hij : j < i) (hp : chromaticParent (iterChColor id) w = ⟨i, {i, j}⟩) :
    renamingName w = 1 := by
  have hne : i ≠ j := ne_of_gt hij
  have hcard : ({i, j} : Finset (Fin 3)).card = 2 := Finset.card_pair hne
  have hnotuniv : ({i, j} : Finset (Fin 3)) ≠ Finset.univ := by
    intro h
    have := congrArg Finset.card h
    simp [hcard] at this
  have hnot0 : (⟨i, {i, j}⟩ : StepView (Fin 3) (Fin 3)) ≠ v0all := fun h =>
    hnotuniv (congrArg StepView.seen h)
  simp [renamingName, hp, hnot0, hnotuniv, hcard, le_of_lt hij]

theorem renamingName_of_singleton {w : IterChVertex (Fin 3) (Fin 3) 2} {i : Fin 3}
    (hp : chromaticParent (iterChColor id) w = ⟨i, {i}⟩) :
    renamingName w = 0 := by
  have hnotuniv : ({i} : Finset (Fin 3)) ≠ Finset.univ := by
    intro h
    have := congrArg Finset.card h
    simp at this
  have hnot0 : (⟨i, {i}⟩ : StepView (Fin 3) (Fin 3)) ≠ v0all := fun h =>
    hnotuniv (congrArg StepView.seen h)
  simp [renamingName, hp, hnot0, hnotuniv]

/-- Helper: on `Fin 3`, any subset `s` of cardinality `2` containing `i` equals `{i, j}` for
some `j ≠ i`. -/
private theorem fin3_card_two_eq_pair {s : Finset (Fin 3)} {i : Fin 3}
    (hi : i ∈ s) (hcard : s.card = 2) :
    ∃ j : Fin 3, j ≠ i ∧ s = {i, j} := by
  have hgt : 1 < s.card := by omega
  obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne hgt i
  refine ⟨j, hji, ?_⟩
  have hsub : ({i, j} : Finset (Fin 3)) ⊆ s := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hi
    · rwa [Finset.mem_singleton.mp hx]
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hji.symm, hcard])).symm

/-- Helper: on `Fin 3`, a nonempty subset `s` has `s = univ` iff `s.card = 3`, and otherwise
either `s.card = 2` or `s = {i}` for any `i ∈ s`. -/
private theorem fin3_card_cases {s : Finset (Fin 3)} {i : Fin 3} (hi : i ∈ s) :
    s = Finset.univ ∨ (∃ j : Fin 3, j ≠ i ∧ s = {i, j}) ∨ s = {i} := by
  have hle : s.card ≤ 3 := (Finset.card_le_univ s).trans (by simp)
  have hpos : 1 ≤ s.card := Finset.one_le_card.mpr ⟨i, hi⟩
  by_cases h3 : s.card = 3
  · left
    exact Finset.eq_univ_of_card s (by simpa using h3)
  · by_cases h2 : s.card = 2
    · exact Or.inr (Or.inl (fin3_card_two_eq_pair hi h2))
    · right; right
      have h1 : s.card = 1 := by omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
      rw [hx] at hi ⊢
      rw [Finset.mem_singleton.mp hi]

/-- **Validity of `renamingDecision`** (`main.tex`, lines 1404--1465):
`renamingDecision` is a color-preserving decision map solving `renamingTask` in `K = 2`
iterations (every simplex `τ ∈ Ch² I` is mapped to a simplex of `O` with pairwise distinct
process colors and pairwise distinct names in `{0, 1, 2, 3, 4}`). -/
theorem renamingDecision_isDecisionMap :
    IsDecisionMap renamingTask 2 renamingDecision where
  colorPreserving := isColorPreservingOn_iff.mpr fun _ _ => rfl
  map_mem_carrier := by
    intro τ hτ
    have hτ' : τ ∈ chromaticSubdiv (iterChColor id) (iterChromaticSubdiv id 1 renamingInput) := by
      simpa only [renamingTask, iterChromaticSubdiv_succ] using hτ
    obtain ⟨hne, hτ_chr, hτ_mem, hτ_lin, -⟩ := mem_chromaticSubdiv_iff.mp hτ'
    have hcarr1 : chromaticCarrier τ ∈ chromaticSubdiv id renamingInput := by
      have h := chromaticCarrier_mem hτ'
      simpa only [iterChromaticSubdiv_succ, iterChromaticSubdiv_zero, iterChColor_zero] using h
    obtain ⟨-, hc1_chr, hc1_mem, hc1_lin, hc1_imm⟩ := mem_chromaticSubdiv_iff.mp hcarr1
    have hpar_spec : ∀ w ∈ τ,
        chromaticParent (iterChColor id) w ∈ w.seen ∧
        (chromaticParent (iterChColor id) w).proc = w.proc ∧
        chromaticParent (iterChColor id) w ∈ chromaticCarrier τ ∧
        w.proc ∈ (chromaticParent (iterChColor id) w).seen := by
      intro w hw
      have hsp := chromaticParent_spec (hτ_mem w hw).2
      have hmemC : chromaticParent (iterChColor id) w ∈ chromaticCarrier τ :=
        mem_chromaticCarrier_iff.mpr ⟨w, hw, hsp.1⟩
      have hproc_eq : (chromaticParent (iterChColor id) w).proc = w.proc := hsp.2
      have hself : w.proc ∈ (chromaticParent (iterChColor id) w).seen := by
        have hp := (hc1_mem _ hmemC).2
        rw [hproc_eq] at hp
        simpa using hp
      exact ⟨hsp.1, hproc_eq, hmemC, hself⟩
    -- Prove name injectivity on `τ`
    have hname_inj : ∀ w₁ ∈ τ, ∀ w₂ ∈ τ, renamingName w₁ = renamingName w₂ → w₁ = w₂ := by
      intro w₁ hw₁ w₂ hw₂ hneq
      by_contra hne12
      have hcol_ne : w₁.proc ≠ w₂.proc := fun h => hne12 (hτ_chr.eq_of_color_eq hw₁ hw₂ h)
      -- WLOG `w₁.seen ⊆ w₂.seen` by symmetry
      suffices hordered : ∀ a ∈ τ, ∀ b ∈ τ, a.proc ≠ b.proc → a.seen ⊆ b.seen →
          renamingName a ≠ renamingName b by
        rcases hτ_lin w₁ hw₁ w₂ hw₂ with hsub | hsub
        · exact hordered w₁ hw₁ w₂ hw₂ hcol_ne hsub hneq
        · exact hordered w₂ hw₂ w₁ hw₁ hcol_ne.symm hsub hneq.symm
      intro a ha b hb hab hsub heq
      set ua := chromaticParent (iterChColor id) a
      set ub := chromaticParent (iterChColor id) b
      obtain ⟨hua_in, hua_proc, hua_c, hua_self⟩ := hpar_spec a ha
      obtain ⟨hub_in, hub_proc, hub_c, hub_self⟩ := hpar_spec b hb
      have hua_in_b : ua ∈ b.seen := hsub hua_in
      have hua_self' : ua.proc ∈ ua.seen := hua_proc ▸ hua_self
      have hub_self' : ub.proc ∈ ub.seen := hub_proc ▸ hub_self
      have hproc_ne : ua.proc ≠ ub.proc := by rw [hua_proc, hub_proc]; exact hab
      -- Check every possible value `renamingName a = renamingName b ∈ Fin 5`
      rcases fin3_card_cases hua_self' with hua_univ | ⟨ja, hja_ne, hua_pair⟩ | hua_sing <;>
        rcases fin3_card_cases hub_self' with hub_univ | ⟨jb, hjb_ne, hub_pair⟩ | hub_sing
      · -- Both `ua.seen = univ` and `ub.seen = univ`
        have hua_eq : ua = ⟨a.proc, Finset.univ⟩ := StepView.ext hua_proc hua_univ
        have hub_eq : ub = ⟨b.proc, Finset.univ⟩ := StepView.ext hub_proc hub_univ
        -- Analyze all 6 ordered distinct pairs `(a.proc, b.proc) : Fin 3 × Fin 3`
        rcases fin3_cases a.proc with hpa | hpa | hpa <;>
          rcases fin3_cases b.proc with hpb | hpb | hpb
        · exact hab (hpa.trans hpb.symm)
        · -- a.proc = 0, b.proc = 1: name a = 4, name b ∈ {2, 3}
          rw [hpa] at hua_eq; rw [hpb] at hub_eq
          have ha4 : renamingName a = 4 := renamingName_of_parent_v0all hua_eq
          by_cases hboth : v1all ∈ b.seen ∧ v2all ∈ b.seen
          · have hb2 : renamingName b = 2 := renamingName_of_both_proc1 hub_eq hboth hpb
            rw [ha4, hb2] at heq; exact absurd heq (by decide)
          · have hb3 : renamingName b = 3 :=
              renamingName_of_parent_univ_not_both (Or.inl hub_eq) hboth
            rw [ha4, hb3] at heq; exact absurd heq (by decide)
        · -- a.proc = 0, b.proc = 2: name a = 4, name b ∈ {1, 3}
          rw [hpa] at hua_eq; rw [hpb] at hub_eq
          have ha4 : renamingName a = 4 := renamingName_of_parent_v0all hua_eq
          by_cases hboth : v1all ∈ b.seen ∧ v2all ∈ b.seen
          · have hb1 : renamingName b = 1 := renamingName_of_both_proc2 hub_eq hboth hpb
            rw [ha4, hb1] at heq; exact absurd heq (by decide)
          · have hb3 : renamingName b = 3 :=
              renamingName_of_parent_univ_not_both (Or.inr hub_eq) hboth
            rw [ha4, hb3] at heq; exact absurd heq (by decide)
        · -- a.proc = 1, b.proc = 0: name a ∈ {2, 3}, name b = 4
          rw [hpa] at hua_eq; rw [hpb] at hub_eq
          have hb4 : renamingName b = 4 := renamingName_of_parent_v0all hub_eq
          by_cases hboth : v1all ∈ a.seen ∧ v2all ∈ a.seen
          · have ha2 : renamingName a = 2 := renamingName_of_both_proc1 hua_eq hboth hpa
            rw [ha2, hb4] at heq; exact absurd heq (by decide)
          · have ha3 : renamingName a = 3 :=
              renamingName_of_parent_univ_not_both (Or.inl hua_eq) hboth
            rw [ha3, hb4] at heq; exact absurd heq (by decide)
        · exact hab (hpa.trans hpb.symm)
        · -- a.proc = 1, b.proc = 2: both `v1all` and `v2all` lie in `b.seen`!
          rw [hpa] at hua_eq; rw [hpb] at hub_eq
          have hv1b : v1all ∈ b.seen := by unfold v1all; rw [← hua_eq]; exact hua_in_b
          have hv2b : v2all ∈ b.seen := by unfold v2all; rw [← hub_eq]; exact hub_in
          have hb1 : renamingName b = 1 := renamingName_of_both_proc2 hub_eq ⟨hv1b, hv2b⟩ hpb
          by_cases hboth : v1all ∈ a.seen ∧ v2all ∈ a.seen
          · have ha2 : renamingName a = 2 := renamingName_of_both_proc1 hua_eq hboth hpa
            rw [ha2, hb1] at heq; exact absurd heq (by decide)
          · have ha3 : renamingName a = 3 :=
              renamingName_of_parent_univ_not_both (Or.inl hua_eq) hboth
            rw [ha3, hb1] at heq; exact absurd heq (by decide)
        · -- a.proc = 2, b.proc = 0: name a ∈ {1, 3}, name b = 4
          rw [hpa] at hua_eq; rw [hpb] at hub_eq
          have hb4 : renamingName b = 4 := renamingName_of_parent_v0all hub_eq
          by_cases hboth : v1all ∈ a.seen ∧ v2all ∈ a.seen
          · have ha1 : renamingName a = 1 := renamingName_of_both_proc2 hua_eq hboth hpa
            rw [ha1, hb4] at heq; exact absurd heq (by decide)
          · have ha3 : renamingName a = 3 :=
              renamingName_of_parent_univ_not_both (Or.inr hua_eq) hboth
            rw [ha3, hb4] at heq; exact absurd heq (by decide)
        · -- a.proc = 2, b.proc = 1: both `v1all` and `v2all` lie in `b.seen`!
          rw [hpa] at hua_eq; rw [hpb] at hub_eq
          have hv2b : v2all ∈ b.seen := by unfold v2all; rw [← hua_eq]; exact hua_in_b
          have hv1b : v1all ∈ b.seen := by unfold v1all; rw [← hub_eq]; exact hub_in
          have hb2 : renamingName b = 2 := renamingName_of_both_proc1 hub_eq ⟨hv1b, hv2b⟩ hpb
          by_cases hboth : v1all ∈ a.seen ∧ v2all ∈ a.seen
          · have ha1 : renamingName a = 1 := renamingName_of_both_proc2 hua_eq hboth hpa
            rw [ha1, hb2] at heq; exact absurd heq (by decide)
          · have ha3 : renamingName a = 3 :=
              renamingName_of_parent_univ_not_both (Or.inr hua_eq) hboth
            rw [ha3, hb2] at heq; exact absurd heq (by decide)
        · exact hab (hpa.trans hpb.symm)
      · -- `ua.seen = univ`, `ub.seen = {b.proc, jb}`
        have hua_eq : ua = ⟨a.proc, Finset.univ⟩ := StepView.ext hua_proc hua_univ
        have hub_eq : ub = ⟨b.proc, {b.proc, jb}⟩ :=
          StepView.ext hub_proc (by rw [hub_pair, hub_proc])
        -- Immediacy: `a.proc ∉ ub.seen` (otherwise `ua.seen = univ ⊆ ub.seen`, impossible!)
        have ha_not_ub : a.proc ∉ ub.seen := by
          intro hmem
          have hsub_u := hc1_imm ua hua_c ub hub_c (by
            rw [hua_proc]
            exact Finset.mem_image.mpr ⟨a.proc, hmem, rfl⟩)
          have hcard := Finset.card_le_card hsub_u
          rw [hua_univ, hub_pair, Finset.card_pair hjb_ne.symm] at hcard
          simp at hcard
        have ha_ne_jb : a.proc ≠ jb := fun h =>
          ha_not_ub (by
            rw [hub_pair, h]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        -- Also if `{v1all, v2all} ⊆ a.seen`, then BOTH `v1all, v2all ∈ chromaticCarrier τ`,
        -- so neither `1` nor `2` can lie in `ub.seen`!
        have hnot_both_a : ¬ (v1all ∈ a.seen ∧ v2all ∈ a.seen) := by
          rintro ⟨hv1, hv2⟩
          have hv1c : v1all ∈ chromaticCarrier τ := mem_chromaticCarrier_iff.mpr ⟨a, ha, hv1⟩
          have hv2c : v2all ∈ chromaticCarrier τ := mem_chromaticCarrier_iff.mpr ⟨a, ha, hv2⟩
          have h1not : (1 : Fin 3) ∉ ub.seen := by
            intro h1
            have hsub1 := hc1_imm v1all hv1c ub hub_c (Finset.mem_image.mpr ⟨1, h1, rfl⟩)
            have hcard := Finset.card_le_card hsub1
            rw [hub_pair, Finset.card_pair hjb_ne.symm] at hcard
            simp [v1all] at hcard
          have h2not : (2 : Fin 3) ∉ ub.seen := by
            intro h2
            have hsub2 := hc1_imm v2all hv2c ub hub_c (Finset.mem_image.mpr ⟨2, h2, rfl⟩)
            have hcard := Finset.card_le_card hsub2
            rw [hub_pair, Finset.card_pair hjb_ne.symm] at hcard
            simp [v2all] at hcard
          have hsub0 : ub.seen ⊆ {0} := by
            intro x hx
            fin_cases x
            · simp
            · exact absurd hx h1not
            · exact absurd hx h2not
          have hcard := Finset.card_le_card hsub0
          rw [hub_pair, Finset.card_pair hjb_ne.symm] at hcard
          simp at hcard
        have ha_name : renamingName a = 4 ∨ renamingName a = 3 := by
          rcases fin3_cases a.proc with hpa | hpa | hpa
          · rw [hpa] at hua_eq; exact Or.inl (renamingName_of_parent_v0all hua_eq)
          · rw [hpa] at hua_eq
            exact Or.inr (renamingName_of_parent_univ_not_both (Or.inl hua_eq) hnot_both_a)
          · rw [hpa] at hua_eq
            exact Or.inr (renamingName_of_parent_univ_not_both (Or.inr hua_eq) hnot_both_a)
        have hb_name : renamingName b = 2 ∨ renamingName b = 1 := by
          rcases lt_or_gt_of_ne (Ne.symm (hub_proc ▸ hjb_ne)) with hlt | hgt
          · exact Or.inl (renamingName_of_pair_lt hlt hub_eq)
          · exact Or.inr (renamingName_of_pair_gt hgt hub_eq)
        rcases ha_name with ha' | ha' <;> rcases hb_name with hb' | hb' <;>
          (rw [ha', hb'] at heq; exact absurd heq (by decide))
      · -- `ua.seen = univ`, `ub.seen = {b.proc}`: `name b = 0`, `name a ∈ {1, 2, 3, 4}`
        have hua_eq : ua = ⟨a.proc, Finset.univ⟩ := StepView.ext hua_proc hua_univ
        have hub_eq : ub = ⟨b.proc, {b.proc}⟩ := StepView.ext hub_proc (by rw [hub_sing, hub_proc])
        have hb0 : renamingName b = 0 := renamingName_of_singleton hub_eq
        have ha_ne0 : renamingName a ≠ 0 := by
          rcases fin3_cases a.proc with hpa | hpa | hpa
          · rw [hpa] at hua_eq; rw [renamingName_of_parent_v0all hua_eq]; decide
          · rw [hpa] at hua_eq
            by_cases hboth : v1all ∈ a.seen ∧ v2all ∈ a.seen
            · rw [renamingName_of_both_proc1 hua_eq hboth hpa]; decide
            · rw [renamingName_of_parent_univ_not_both (Or.inl hua_eq) hboth]; decide
          · rw [hpa] at hua_eq
            by_cases hboth : v1all ∈ a.seen ∧ v2all ∈ a.seen
            · rw [renamingName_of_both_proc2 hua_eq hboth hpa]; decide
            · rw [renamingName_of_parent_univ_not_both (Or.inr hua_eq) hboth]; decide
        exact ha_ne0 (heq.trans hb0)
      · -- `ua.seen = {a.proc, ja}`, `ub.seen = univ`: symmetric to case 2!
        have hua_eq : ua = ⟨a.proc, {a.proc, ja}⟩ :=
          StepView.ext hua_proc (by rw [hua_pair, hua_proc])
        have hub_eq : ub = ⟨b.proc, Finset.univ⟩ := StepView.ext hub_proc hub_univ
        have hnot_both_b : ¬ (v1all ∈ b.seen ∧ v2all ∈ b.seen) := by
          rintro ⟨hv1, hv2⟩
          have hv1c : v1all ∈ chromaticCarrier τ := mem_chromaticCarrier_iff.mpr ⟨b, hb, hv1⟩
          have hv2c : v2all ∈ chromaticCarrier τ := mem_chromaticCarrier_iff.mpr ⟨b, hb, hv2⟩
          have h1not : (1 : Fin 3) ∉ ua.seen := by
            intro h1
            have hsub1 := hc1_imm v1all hv1c ua hua_c (Finset.mem_image.mpr ⟨1, h1, rfl⟩)
            have hcard := Finset.card_le_card hsub1
            rw [hua_pair, Finset.card_pair hja_ne.symm] at hcard
            simp [v1all] at hcard
          have h2not : (2 : Fin 3) ∉ ua.seen := by
            intro h2
            have hsub2 := hc1_imm v2all hv2c ua hua_c (Finset.mem_image.mpr ⟨2, h2, rfl⟩)
            have hcard := Finset.card_le_card hsub2
            rw [hua_pair, Finset.card_pair hja_ne.symm] at hcard
            simp [v2all] at hcard
          have hsub0 : ua.seen ⊆ {0} := by
            intro x hx
            fin_cases x
            · simp
            · exact absurd hx h1not
            · exact absurd hx h2not
          have hcard := Finset.card_le_card hsub0
          rw [hua_pair, Finset.card_pair hja_ne.symm] at hcard
          simp at hcard
        have hb_name : renamingName b = 4 ∨ renamingName b = 3 := by
          rcases fin3_cases b.proc with hpb | hpb | hpb
          · rw [hpb] at hub_eq; exact Or.inl (renamingName_of_parent_v0all hub_eq)
          · rw [hpb] at hub_eq
            exact Or.inr (renamingName_of_parent_univ_not_both (Or.inl hub_eq) hnot_both_b)
          · rw [hpb] at hub_eq
            exact Or.inr (renamingName_of_parent_univ_not_both (Or.inr hub_eq) hnot_both_b)
        have ha_name : renamingName a = 2 ∨ renamingName a = 1 := by
          rcases lt_or_gt_of_ne (Ne.symm (hua_proc ▸ hja_ne)) with hlt | hgt
          · exact Or.inl (renamingName_of_pair_lt hlt hua_eq)
          · exact Or.inr (renamingName_of_pair_gt hgt hua_eq)
        rcases ha_name with ha' | ha' <;> rcases hb_name with hb' | hb' <;>
          (rw [ha', hb'] at heq; exact absurd heq (by decide))
      · -- Both card 2: linear order forces `ua.seen = ub.seen`, so `ja = b.proc`, `jb = a.proc`
        have hua_eq : ua = ⟨a.proc, {a.proc, ja}⟩ :=
          StepView.ext hua_proc (by rw [hua_pair, hua_proc])
        have hub_eq : ub = ⟨b.proc, {b.proc, jb}⟩ :=
          StepView.ext hub_proc (by rw [hub_pair, hub_proc])
        have hseen_eq : ua.seen = ub.seen := by
          have hca : ua.seen.card = 2 := by
            rw [hua_pair, Finset.card_pair hja_ne.symm]
          have hcb : ub.seen.card = 2 := by
            rw [hub_pair, Finset.card_pair hjb_ne.symm]
          rcases hc1_lin ua hua_c ub hub_c with h | h
          · exact Finset.eq_of_subset_of_card_le h (by omega)
          · exact (Finset.eq_of_subset_of_card_le h (by omega)).symm
        have hja_eq : ja = b.proc := by
          have hmem : b.proc ∈ ({a.proc, ja} : Finset (Fin 3)) := by
            rw [← hua_proc, ← hua_pair, hseen_eq, hub_pair, hub_proc]
            exact Finset.mem_insert_self _ _
          rcases Finset.mem_insert.mp hmem with h | h
          · exact absurd h.symm hab
          · exact (Finset.mem_singleton.mp h).symm
        have hjb_eq : jb = a.proc := by
          have hmem : a.proc ∈ ({b.proc, jb} : Finset (Fin 3)) := by
            rw [← hub_proc, ← hub_pair, ← hseen_eq, hua_pair, hua_proc]
            exact Finset.mem_insert_self _ _
          rcases Finset.mem_insert.mp hmem with h | h
          · exact absurd h hab
          · exact (Finset.mem_singleton.mp h).symm
        rw [hja_eq] at hua_eq; rw [hjb_eq] at hub_eq
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · rw [renamingName_of_pair_lt hlt hua_eq, renamingName_of_pair_gt hlt hub_eq] at heq
          exact absurd heq (by decide)
        · rw [renamingName_of_pair_gt hgt hua_eq, renamingName_of_pair_lt hgt hub_eq] at heq
          exact absurd heq (by decide)
      · -- `ua.seen` card 2, `ub.seen = {b.proc}`: `name a ∈ {1, 2}`, `name b = 0`
        have hua_eq : ua = ⟨a.proc, {a.proc, ja}⟩ :=
          StepView.ext hua_proc (by rw [hua_pair, hua_proc])
        have hub_eq : ub = ⟨b.proc, {b.proc}⟩ := StepView.ext hub_proc (by rw [hub_sing, hub_proc])
        have hb0 : renamingName b = 0 := renamingName_of_singleton hub_eq
        rcases lt_or_gt_of_ne (Ne.symm (hua_proc ▸ hja_ne)) with hlt | hgt
        · rw [renamingName_of_pair_lt hlt hua_eq, hb0] at heq; exact absurd heq (by decide)
        · rw [renamingName_of_pair_gt hgt hua_eq, hb0] at heq; exact absurd heq (by decide)
      · -- `ua.seen = {a.proc}`, `ub.seen = univ`: `name a = 0`, `name b ∈ {1, 2, 3, 4}`
        have hua_eq : ua = ⟨a.proc, {a.proc}⟩ := StepView.ext hua_proc (by rw [hua_sing, hua_proc])
        have hub_eq : ub = ⟨b.proc, Finset.univ⟩ := StepView.ext hub_proc hub_univ
        have ha0 : renamingName a = 0 := renamingName_of_singleton hua_eq
        have hb_ne0 : renamingName b ≠ 0 := by
          rcases fin3_cases b.proc with hpb | hpb | hpb
          · rw [hpb] at hub_eq; rw [renamingName_of_parent_v0all hub_eq]; decide
          · rw [hpb] at hub_eq
            by_cases hboth : v1all ∈ b.seen ∧ v2all ∈ b.seen
            · rw [renamingName_of_both_proc1 hub_eq hboth hpb]; decide
            · rw [renamingName_of_parent_univ_not_both (Or.inl hub_eq) hboth]; decide
          · rw [hpb] at hub_eq
            by_cases hboth : v1all ∈ b.seen ∧ v2all ∈ b.seen
            · rw [renamingName_of_both_proc2 hub_eq hboth hpb]; decide
            · rw [renamingName_of_parent_univ_not_both (Or.inr hub_eq) hboth]; decide
        exact hb_ne0 (heq.symm.trans ha0)
      · -- `ua.seen = {a.proc}`, `ub.seen` card 2: `name a = 0`, `name b ∈ {1, 2}`
        have hua_eq : ua = ⟨a.proc, {a.proc}⟩ := StepView.ext hua_proc (by rw [hua_sing, hua_proc])
        have hub_eq : ub = ⟨b.proc, {b.proc, jb}⟩ :=
          StepView.ext hub_proc (by rw [hub_pair, hub_proc])
        have ha0 : renamingName a = 0 := renamingName_of_singleton hua_eq
        rcases lt_or_gt_of_ne (Ne.symm (hub_proc ▸ hjb_ne)) with hlt | hgt
        · rw [ha0, renamingName_of_pair_lt hlt hub_eq] at heq; exact absurd heq (by decide)
        · rw [ha0, renamingName_of_pair_gt hgt hub_eq] at heq; exact absurd heq (by decide)
      · -- Both singletons: linear order contradicts `hab`
        rcases hc1_lin ua hua_c ub hub_c with h | h
        · have hmem : a.proc ∈ ub.seen := h hua_self
          rw [hub_sing, hub_proc, Finset.mem_singleton] at hmem
          exact hab hmem
        · have hmem : b.proc ∈ ua.seen := h hub_self
          rw [hua_sing, hua_proc, Finset.mem_singleton] at hmem
          exact hab hmem.symm
    -- Assemble membership in `renamingCarrierMap (iterChromaticCarrier τ)`
    change Finset.image renamingDecision τ ∈ renamingCarrierMap (iterChromaticCarrier τ)
    rw [mem_renamingCarrierMap_iff, mem_renamingOutput_iff]
    refine ⟨⟨hne.image _, isChromaticSimplex_iff.mpr ?_, isChromaticSimplex_iff.mpr ?_⟩, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_image.mp hy
      rw [hτ_chr.eq_of_color_eq hw₁ hw₂ hxy]
    · intro x hx y hy hxy
      obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_image.mp hy
      rw [hname_inj w₁ hw₁ w₂ hw₂ hxy]
    · intro c hc
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hu_seen, -, -, hua_self⟩ := hpar_spec w hw
      change w.proc ∈ iterChromaticCarrier τ
      rw [iterChromaticCarrier_succ, iterChromaticCarrier_succ, iterChromaticCarrier_zero,
        mem_chromaticCarrier_iff]
      exact ⟨_, mem_chromaticCarrier_iff.mpr ⟨w, hw, hu_seen⟩, hua_self⟩

/-! ### Helper Constructors for Vertices of `Ch¹ I` and `Ch² I` -/

/-- Any level-1 vertex `u = ⟨i, s⟩` with `i ∈ s` belongs to `V(Ch¹ renamingInput)`. -/
theorem singleton_mem_ch1 {u : IterChVertex (Fin 3) (Fin 3) 1} (hi : u.proc ∈ u.seen) :
    ({u} : Finset (IterChVertex (Fin 3) (Fin 3) 1)) ∈ iterChromaticSubdiv id 1 renamingInput := by
  rw [iterChromaticSubdiv_succ, iterChromaticSubdiv_zero]
  exact singleton_mem_chromaticSubdiv_iff.mpr
    ⟨mem_simplex.mpr ⟨⟨u.proc, hi⟩, Finset.subset_univ _⟩,
      Finset.mem_image.mpr ⟨u.proc, hi, rfl⟩⟩

/-- Lifting any level-1 vertex `u` with `u.proc ∈ u.seen` to the singleton level-2 vertex
`⟨u.proc, {u}⟩ ∈ V(Ch² renamingInput)`. -/
private def liftV1 (u : IterChVertex (Fin 3) (Fin 3) 1) : IterChVertex (Fin 3) (Fin 3) 2 :=
  ⟨u.proc, {u}⟩

private theorem singleton_liftV1_mem_ch2 {u : IterChVertex (Fin 3) (Fin 3) 1}
    (hi : u.proc ∈ u.seen) :
    ({liftV1 u} : Finset (IterChVertex (Fin 3) (Fin 3) 2)) ∈
      iterChromaticSubdiv id 2 renamingInput := by
  rw [iterChromaticSubdiv_succ]
  exact singleton_mem_chromaticSubdiv_iff.mpr
    ⟨singleton_mem_ch1 hi, Finset.mem_image.mpr ⟨u, Finset.mem_singleton_self u, rfl⟩⟩

private theorem parent_liftV1 (u : IterChVertex (Fin 3) (Fin 3) 1) :
    chromaticParent (iterChColor id) (liftV1 u) = u :=
  chromaticParent_eq_of_mem (isChromaticSimplex_singleton _ u) (Finset.mem_singleton_self u) rfl

/-- The level-2 vertex `⟨p, {v1all, v2all}⟩` for `p ∈ {1, 2}` belongs to `V(Ch² renamingInput)`. -/
private def pairAllV2 (p : Fin 3) : IterChVertex (Fin 3) (Fin 3) 2 :=
  ⟨p, {v1all, v2all}⟩

private theorem pairAll_mem_ch1 :
    ({v1all, v2all} : Finset (IterChVertex (Fin 3) (Fin 3) 1)) ∈
      iterChromaticSubdiv id 1 renamingInput := by
  rw [iterChromaticSubdiv_succ, iterChromaticSubdiv_zero]
  rw [mem_chromaticSubdiv_iff]
  refine ⟨⟨v1all, Finset.mem_insert_self _ _⟩, isChromaticSimplex_iff.mpr ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hx <;>
      rcases Finset.mem_insert.mp hy with rfl | hy
    · rfl
    · rw [Finset.mem_singleton.mp hy] at hxy; exact absurd hxy (by decide)
    · rw [Finset.mem_singleton.mp hx] at hxy; exact absurd hxy (by decide)
    · rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨mem_simplex.mpr ⟨⟨1, Finset.mem_univ _⟩, Subset.rfl⟩,
        Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩⟩
    · rw [Finset.mem_singleton.mp hx]
      exact ⟨mem_simplex.mpr ⟨⟨2, Finset.mem_univ _⟩, Subset.rfl⟩,
        Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩⟩
  · intro x hx y hy
    rcases Finset.mem_insert.mp hx with rfl | hx <;>
      rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Or.inl Subset.rfl
    · rw [Finset.mem_singleton.mp hy]; exact Or.inl Subset.rfl
    · rw [Finset.mem_singleton.mp hx]; exact Or.inl Subset.rfl
    · rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]; exact Or.inl Subset.rfl
  · intro x hx y hy _
    rcases Finset.mem_insert.mp hx with rfl | hx <;>
      rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Subset.rfl
    · rw [Finset.mem_singleton.mp hy]; exact Subset.rfl
    · rw [Finset.mem_singleton.mp hx]; exact Subset.rfl
    · rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]

private theorem singleton_pairAllV2_mem_ch2 {p : Fin 3} (hp : p = 1 ∨ p = 2) :
    ({pairAllV2 p} : Finset (IterChVertex (Fin 3) (Fin 3) 2)) ∈
      iterChromaticSubdiv id 2 renamingInput := by
  rw [iterChromaticSubdiv_succ]
  refine singleton_mem_chromaticSubdiv_iff.mpr ⟨pairAll_mem_ch1, ?_⟩
  rcases hp with rfl | rfl
  · exact Finset.mem_image.mpr ⟨v1all, Finset.mem_insert_self _ _, rfl⟩
  · exact Finset.mem_image.mpr ⟨v2all, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl⟩

private theorem parent_pairAllV2_1 : chromaticParent (iterChColor id) (pairAllV2 1) = v1all := by
  refine chromaticParent_eq_of_mem ?_ (Finset.mem_insert_self _ _) rfl
  exact isChromaticComplex_iff.mp (iterChromaticSubdiv_isChromatic renamingTask.input_chromatic 1)
    _ pairAll_mem_ch1

private theorem parent_pairAllV2_2 : chromaticParent (iterChColor id) (pairAllV2 2) = v2all := by
  refine chromaticParent_eq_of_mem ?_ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) rfl
  exact isChromaticComplex_iff.mp (iterChromaticSubdiv_isChromatic renamingTask.input_chromatic 1)
    _ pairAll_mem_ch1

/-- Helper: `iterChromaticParentTo id 1 (by omega) w = chromaticParent (iterChColor id) w`
for `w : IterChVertex (Fin 3) (Fin 3) 2`. -/
private theorem parentTo_2_1 (w : IterChVertex (Fin 3) (Fin 3) 2) :
    iterChromaticParentTo id 1 (by omega : 1 ≤ 2) w = chromaticParent (iterChColor id) w := by
  rw [iterChromaticParentTo_succ_of_lt id (by omega : 1 < 2), iterChromaticParentTo_self]

/-- Helper characterizing `w ∈ descendants id renamingInput 2 0 d _ i` cleanly. -/
private theorem mem_descendants_renaming_0 {d : ℕ} {i : Fin 3}
    {w : IterChVertex (Fin 3) (Fin 3) 2} :
    w ∈ descendants id renamingInput 2 0 d (Nat.zero_le 2) (i : IterChVertex (Fin 3) (Fin 3) 0) ↔
      ({w} : Finset (IterChVertex (Fin 3) (Fin 3) 2)) ∈ iterChromaticSubdiv id 2 renamingInput ∧
      (chromaticParent (iterChColor id) w).seen.card ≤ d + 1 ∧
      (chromaticParent (iterChColor id) w).proc = i := by
  rw [mem_descendants_of_lt (by omega : 0 < 2), parentTo_2_1]
  constructor
  · rintro ⟨hw, hcard, hpar⟩
    have hu_mem := singleton_iterChromaticParentTo_mem (by omega : 1 ≤ 2) hw
    rw [parentTo_2_1, iterChromaticSubdiv_succ, iterChromaticSubdiv_zero] at hu_mem
    have hsp := chromaticParent_spec (singleton_mem_chromaticSubdiv_iff.mp hu_mem).2
    rw [hpar] at hsp
    exact ⟨hw, hcard, hsp.2.symm⟩
  · rintro ⟨hw, hcard, hproc⟩
    have hu_mem := singleton_iterChromaticParentTo_mem (by omega : 1 ≤ 2) hw
    rw [parentTo_2_1, iterChromaticSubdiv_succ, iterChromaticSubdiv_zero] at hu_mem
    have hsp := chromaticParent_spec (singleton_mem_chromaticSubdiv_iff.mp hu_mem).2
    exact ⟨hw, hcard, hsp.2.trans hproc⟩

/-- Helper characterizing `w ∈ descendants id renamingInput 2 1 d _ u` cleanly. -/
private theorem mem_descendants_renaming_1 {d : ℕ} {u : IterChVertex (Fin 3) (Fin 3) 1}
    {w : IterChVertex (Fin 3) (Fin 3) 2} :
    w ∈ descendants id renamingInput 2 1 d (by omega) u ↔
      ({w} : Finset (IterChVertex (Fin 3) (Fin 3) 2)) ∈ iterChromaticSubdiv id 2 renamingInput ∧
      w.seen.card ≤ d + 1 ∧
      chromaticParent (iterChColor id) w = u := by
  rw [mem_descendants_of_lt (by omega : 1 < 2)]
  have hself : iterChromaticParentTo id 2 (by omega : 2 ≤ 2) w = w :=
    iterChromaticParentTo_self id 2 w
  rw [hself]

/-! ### Process-2 Execution Trace Example (`main.tex`, lines 1499--1560) -/

/-- At `(k = 0, d = 2)` (`IIS(1, 2)`), process 2's descendants yield output names `{0, 1, 3}`
(`main.tex`, lines 1545--1546). -/
theorem renaming_proc2_desc_0_2 :
    renamingName '' descendants id renamingInput 2 0 2 (Nat.zero_le 2)
      ((2 : Fin 3) : IterChVertex (Fin 3) (Fin 3) 0) = {0, 1, 3} := by
  ext a
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨hwC, -, hproc⟩ := mem_descendants_renaming_0.mp hw
    have hu_mem := singleton_iterChromaticParentTo_mem (by omega : 1 ≤ 2) hwC
    rw [parentTo_2_1, iterChromaticSubdiv_succ, iterChromaticSubdiv_zero] at hu_mem
    have hu_self : (2 : Fin 3) ∈ (chromaticParent (iterChColor id) w).seen := by
      have hp := (singleton_mem_chromaticSubdiv_iff.mp hu_mem).2
      rw [hproc] at hp
      simpa only [Finset.mem_image, iterChColor_zero_apply, id_eq, exists_eq_right] using hp
    set u := chromaticParent (iterChColor id) w
    have hu_self' : u.proc ∈ u.seen := hproc.symm ▸ hu_self
    rcases fin3_card_cases hu_self' with hu_univ | ⟨j, hjne, hu_pair⟩ | hu_sing
    · have hu_eq : u = v2all := StepView.ext hproc hu_univ
      by_cases hb : v1all ∈ w.seen ∧ v2all ∈ w.seen
      · have hw_proc : w.proc = 2 := by
          have h1 := iterChromaticParentTo_color (by omega : 1 ≤ 2) hwC
          rw [parentTo_2_1] at h1
          exact h1.symm.trans hproc
        rw [renamingName_of_both_proc2 hu_eq hb hw_proc]; simp
      · rw [renamingName_of_parent_univ_not_both (Or.inr hu_eq) hb]; simp
    · have hlt : j < 2 := by
        rw [hproc] at hjne
        fin_cases j
        · decide
        · decide
        · exact absurd rfl hjne
      have hu_eq : u = ⟨2, {2, j}⟩ := StepView.ext hproc (by rw [hu_pair, hproc])
      rw [renamingName_of_pair_gt hlt hu_eq]; simp
    · have hu_eq : u = ⟨2, {2}⟩ := StepView.ext hproc (by rw [hu_sing, hproc])
      rw [renamingName_of_singleton hu_eq]; simp
  · intro ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl
    · let u : IterChVertex (Fin 3) (Fin 3) 1 := ⟨2, {2}⟩
      refine ⟨liftV1 u, mem_descendants_renaming_0.mpr
        ⟨singleton_liftV1_mem_ch2 (Finset.mem_singleton_self _),
         by rw [parent_liftV1]; simp [u],
         by rw [parent_liftV1]⟩, renamingName_of_singleton (parent_liftV1 u)⟩
    · let u : IterChVertex (Fin 3) (Fin 3) 1 := ⟨2, {2, 1}⟩
      refine ⟨liftV1 u, mem_descendants_renaming_0.mpr
        ⟨singleton_liftV1_mem_ch2 (Finset.mem_insert_self _ _),
         by rw [parent_liftV1]; change ({2, 1} : Finset (Fin 3)).card ≤ 3; decide,
         by rw [parent_liftV1]⟩, renamingName_of_pair_gt (by decide : (1 : Fin 3) < 2)
          (parent_liftV1 u)⟩
    · refine ⟨liftV1 v2all, mem_descendants_renaming_0.mpr
        ⟨singleton_liftV1_mem_ch2 (Finset.mem_univ _),
         by rw [parent_liftV1]; simp [v2all],
         by rw [parent_liftV1]; rfl⟩,
        renamingName_of_parent_univ_not_both (Or.inr (parent_liftV1 v2all)) (by
          rintro ⟨h1, -⟩
          simp [liftV1, v1all, v2all] at h1)⟩

/-- After `WOScan(1, 2)` returns `2`, at `(k = 0, d = 1)` (`IIS(1, 1)`), process 2's
descendants yield output names `{0, 1}` (`main.tex`, lines 1547--1552). -/
theorem renaming_proc2_desc_0_1 :
    renamingName '' descendants id renamingInput 2 0 1 (Nat.zero_le 2)
      ((2 : Fin 3) : IterChVertex (Fin 3) (Fin 3) 0) = {0, 1} := by
  ext a
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨hwC, hcard, hproc⟩ := mem_descendants_renaming_0.mp hw
    have hu_mem := singleton_iterChromaticParentTo_mem (by omega : 1 ≤ 2) hwC
    rw [parentTo_2_1, iterChromaticSubdiv_succ, iterChromaticSubdiv_zero] at hu_mem
    have hu_self : (2 : Fin 3) ∈ (chromaticParent (iterChColor id) w).seen := by
      have hp := (singleton_mem_chromaticSubdiv_iff.mp hu_mem).2
      rw [hproc] at hp
      simpa only [Finset.mem_image, iterChColor_zero_apply, id_eq, exists_eq_right] using hp
    set u := chromaticParent (iterChColor id) w
    have hu_self' : u.proc ∈ u.seen := hproc.symm ▸ hu_self
    rcases fin3_card_cases hu_self' with hu_univ | ⟨j, hjne, hu_pair⟩ | hu_sing
    · exfalso
      rw [hu_univ] at hcard
      simp at hcard
    · have hlt : j < 2 := by
        rw [hproc] at hjne
        fin_cases j
        · decide
        · decide
        · exact absurd rfl hjne
      have hu_eq : u = ⟨2, {2, j}⟩ := StepView.ext hproc (by rw [hu_pair, hproc])
      rw [renamingName_of_pair_gt hlt hu_eq]; simp
    · have hu_eq : u = ⟨2, {2}⟩ := StepView.ext hproc (by rw [hu_sing, hproc])
      rw [renamingName_of_singleton hu_eq]; simp
  · intro ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · let u : IterChVertex (Fin 3) (Fin 3) 1 := ⟨2, {2}⟩
      refine ⟨liftV1 u, mem_descendants_renaming_0.mpr
        ⟨singleton_liftV1_mem_ch2 (Finset.mem_singleton_self _),
         by rw [parent_liftV1]; simp [u],
         by rw [parent_liftV1]⟩, renamingName_of_singleton (parent_liftV1 u)⟩
    · let u : IterChVertex (Fin 3) (Fin 3) 1 := ⟨2, {2, 1}⟩
      refine ⟨liftV1 u, mem_descendants_renaming_0.mpr
        ⟨singleton_liftV1_mem_ch2 (Finset.mem_insert_self _ _), by
          rw [parent_liftV1]; change ({2, 1} : Finset (Fin 3)).card ≤ 2; decide,
         by rw [parent_liftV1]⟩, renamingName_of_pair_gt (by decide : (1 : Fin 3) < 2)
          (parent_liftV1 u)⟩

/-- After `WOScan(1, 1)` updates `v_2` to `(2, {1, 2})`, at `(k = 1, d = 2)` (`IIS(2, 2)`),
every descendant is mapped to `1` (`main.tex`, lines 1553--1560), so process 2 decides `1`
early and skips iteration 2! -/
theorem renaming_proc2_desc_1_2 :
    renamingDecision '' descendants id renamingInput 2 1 2 (by omega)
      (⟨2, ({1, 2} : Finset (Fin 3))⟩ : IterChVertex (Fin 3) (Fin 3) 1) = {(2, 1)} := by
  have hpair : ({1, 2} : Finset (Fin 3)) = {2, 1} := by decide
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨hwC, -, hpar⟩ := mem_descendants_renaming_1.mp hw
    have hproc : w.proc = 2 := by
      have h1 := iterChromaticParentTo_color (by omega : 1 ≤ 2) hwC
      rw [parentTo_2_1, hpar] at h1
      exact h1.symm
    have hpar' : chromaticParent (iterChColor id) w = ⟨2, {2, 1}⟩ := by rw [hpar, hpair]
    exact Set.mem_singleton_iff.mpr
      (Prod.ext hproc (renamingName_of_pair_gt (by decide : (1 : Fin 3) < 2) hpar'))
  · intro hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    let u : IterChVertex (Fin 3) (Fin 3) 1 := ⟨2, {1, 2}⟩
    refine ⟨liftV1 u, mem_descendants_renaming_1.mpr
      ⟨singleton_liftV1_mem_ch2 (by decide), by simp [liftV1], parent_liftV1 u⟩, ?_⟩
    exact Prod.ext rfl (renamingName_of_pair_gt (by decide : (1 : Fin 3) < 2)
      (by rw [parent_liftV1]; exact StepView.ext rfl hpair))

/-- Final value on the explicit vertex of Nishimura's process-2 trace (`main.tex`, line 1515):
`δ((2, {(0, {0, 1, 2}), (2, {1, 2})})) = (2, 1)`. -/
theorem renaming_proc2_trace_value :
    renamingDecision ⟨2, {v0all, ⟨2, ({1, 2} : Finset (Fin 3))⟩}⟩ = (2, 1) := by
  let u2 : IterChVertex (Fin 3) (Fin 3) 1 := ⟨2, {1, 2}⟩
  have hchr : IsChromaticSimplex (iterChColor id)
      ({v0all, u2} : Finset (IterChVertex (Fin 3) (Fin 3) 1)) := by
    refine isChromaticSimplex_iff.mpr fun x hx y hy hxy => ?_
    rcases Finset.mem_insert.mp hx with rfl | hx <;>
      rcases Finset.mem_insert.mp hy with rfl | hy
    · rfl
    · rw [Finset.mem_singleton.mp hy] at hxy; exact absurd hxy (by decide)
    · rw [Finset.mem_singleton.mp hx] at hxy; exact absurd hxy (by decide)
    · rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
  have hpar : chromaticParent (iterChColor id)
      (⟨2, {v0all, u2}⟩ : IterChVertex (Fin 3) (Fin 3) 2) = ⟨2, {2, 1}⟩ := by
    have h := chromaticParent_eq_of_mem
      (w := (⟨2, {v0all, u2}⟩ : IterChVertex (Fin 3) (Fin 3) 2)) hchr
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self u2)) rfl
    exact h.trans (StepView.ext rfl (by decide))
  exact Prod.ext rfl (renamingName_of_pair_gt (by decide : (1 : Fin 3) < 2) hpar)

/-! ### Exact Specialized Guards (Corrected Algorithm 5) and Equivalence with Algorithm 4 -/

/-- Exact specialized early-decision guard for the 3-process 5-name renaming task, derived from
Algorithm 4 (`algo:IISgenopt`) at every call `(k, d)` (`0 ≤ k ≤ 2`, `0 ≤ d ≤ 2`) with local
vertex `v : IterChVertex (Fin 3) (Fin 3) k`.

Unlike the literal guards printed in `algo:IISrenam` (`main.tex`, lines 1592--1643), this guard:
* checks `d = 0` (the 0-dimensional simplex round) rather than `d = 1`;
* matches the post-increment iteration index `k = 1` (`k_paper = 2`) for level-1 vertices and
  `k = 2` (`k_paper = 3`) for level-2 vertices. -/
@[expose] noncomputable def specializedRenamingGuard :
    (k : ℕ) → (d : ℕ) → IterChVertex (Fin 3) (Fin 3) k → Option (Fin 3 × Fin 5)
  | 0, d, v =>
    if d = 0 then some (v, 0) else none
  | 1, d, v =>
    if v = v0all then
      some (0, 4)
    else if v = v1all then
      if d = 0 then some (1, 3) else none
    else if v = v2all then
      if d = 0 then some (2, 3) else none
    else if v.seen.card = 2 then
      if ∃ j ∈ v.seen, v.proc < j then some (v.proc, 2) else some (v.proc, 1)
    else
      some (v.proc, 0)
  | 2, _, w => some (renamingDecision w)
  | _ + 3, _, _ => none

/-- Semantic evaluation of `specializedRenamingGuard` on `v0all` at iteration `k = 1`. -/
theorem specializedRenamingGuard_v0all (d : ℕ) :
    specializedRenamingGuard 1 d v0all = some (0, 4) := by
  simp [specializedRenamingGuard]

/-- Semantic evaluation of `specializedRenamingGuard` on a 2-element level-1 view `{i, j}` with
`j < i`. -/
theorem specializedRenamingGuard_pair_gt (d : ℕ) {i j : Fin 3} (hji : j < i) :
    specializedRenamingGuard 1 d ⟨i, {j, i}⟩ = some (i, 1) := by
  have hne : j ≠ i := ne_of_lt hji
  have hcard : ({j, i} : Finset (Fin 3)).card = 2 := Finset.card_pair hne
  have hnotuniv : ({j, i} : Finset (Fin 3)) ≠ Finset.univ := fun h => by
    have := congrArg Finset.card h; simp [hcard] at this
  have hne0 : (⟨i, {j, i}⟩ : IterChVertex (Fin 3) (Fin 3) 1) ≠ v0all := fun h =>
    hnotuniv (congrArg StepView.seen h)
  have hne1 : (⟨i, {j, i}⟩ : IterChVertex (Fin 3) (Fin 3) 1) ≠ v1all := fun h =>
    hnotuniv (congrArg StepView.seen h)
  have hne2 : (⟨i, {j, i}⟩ : IterChVertex (Fin 3) (Fin 3) 1) ≠ v2all := fun h =>
    hnotuniv (congrArg StepView.seen h)
  simp [specializedRenamingGuard, hne0, hne1, hne2, hcard, le_of_lt hji]

/-- **Exact equivalence of `specializedRenamingGuard` with Algorithm 4's descendant guard**:
for every valid vertex `v ∈ V(Ch^k I)` (`0 ≤ k ≤ 2`) and round `d`,
`specializedRenamingGuard k d v = some y` if and only if
`renamingDecision '' descendants id renamingInput 2 k d hk v = {y}`. -/
theorem specializedRenamingGuard_iff_descendants :
    ∀ (k : ℕ) (hk : k ≤ 2) (d : ℕ) (v : IterChVertex (Fin 3) (Fin 3) k)
      (y : Fin 3 × Fin 5),
      ({v} : Finset (IterChVertex (Fin 3) (Fin 3) k)) ∈ iterChromaticSubdiv id k renamingInput →
      (specializedRenamingGuard k d v = some y ↔
        renamingDecision '' descendants id renamingInput 2 k d hk v = {y}) := by
  intro k hk d v y hv
  match k with
  | 0 =>
    change (if d = 0 then some (v, 0) else none) = some y ↔ _
    by_cases hd0 : d = 0
    · subst hd0
      simp only [↓reduceIte, Option.some.injEq]
      have hdesc : renamingDecision '' descendants id renamingInput 2 0 0 (Nat.zero_le 2) v =
          {(v, 0)} := by
        ext x
        constructor
        · rintro ⟨w, hw, rfl⟩
          obtain ⟨hwC, hcard, hproc⟩ := mem_descendants_renaming_0.mp hw
          have hu_mem := singleton_iterChromaticParentTo_mem (by omega : 1 ≤ 2) hwC
          rw [parentTo_2_1, iterChromaticSubdiv_succ, iterChromaticSubdiv_zero] at hu_mem
          have hself : v ∈ (chromaticParent (iterChColor id) w).seen := by
            have hp := (singleton_mem_chromaticSubdiv_iff.mp hu_mem).2
            rw [hproc] at hp
            simpa only [Finset.mem_image, iterChColor_zero_apply, id_eq, exists_eq_right] using hp
          have hseen1 : (chromaticParent (iterChColor id) w).seen = {v} := by
            have h1 : (chromaticParent (iterChColor id) w).seen.card = 1 :=
              le_antisymm hcard (Finset.one_le_card.mpr ⟨v, hself⟩)
            obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
            rw [hz] at hself ⊢
            rw [Finset.mem_singleton.mp hself]
          have hpar : chromaticParent (iterChColor id) w = ⟨v, {v}⟩ :=
            StepView.ext hproc hseen1
          have hw_proc : w.proc = v := by
            have h1 := iterChromaticParentTo_color (by omega : 1 ≤ 2) hwC
            rw [parentTo_2_1] at h1
            exact h1.symm.trans hproc
          exact Set.mem_singleton_iff.mpr (Prod.ext hw_proc (renamingName_of_singleton hpar))
        · intro hx
          rcases Set.mem_singleton_iff.mp hx with rfl
          let u : IterChVertex (Fin 3) (Fin 3) 1 := ⟨v, {v}⟩
          refine ⟨liftV1 u, mem_descendants_renaming_0.mpr
            ⟨singleton_liftV1_mem_ch2 (Finset.mem_singleton_self _),
             by rw [parent_liftV1]; simp [u],
             by rw [parent_liftV1]⟩,
            Prod.ext rfl (renamingName_of_singleton (parent_liftV1 u))⟩
      rw [hdesc, Set.singleton_eq_singleton_iff]
    · simp only [hd0, ↓reduceIte, reduceCtorEq, false_iff]
      intro hsing
      have hd1 : 1 ≤ d := by omega
      -- Both `u₀ = (v, {v})` (name 0) and `u₁ = (v, {v, j})` (name ∈ {1, 2}) are descendants!
      have hexj : ∃ j : Fin 3, j ≠ v := by
        fin_cases v
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
      obtain ⟨j, hjne⟩ := hexj
      let u0 : IterChVertex (Fin 3) (Fin 3) 1 := ⟨v, {v}⟩
      let u1 : IterChVertex (Fin 3) (Fin 3) 1 := ⟨v, {v, j}⟩
      have hm0 : liftV1 u0 ∈ descendants id renamingInput 2 0 d (Nat.zero_le 2) v :=
        mem_descendants_renaming_0.mpr
          ⟨singleton_liftV1_mem_ch2 (Finset.mem_singleton_self _), by rw [parent_liftV1]; simp [u0],
           by rw [parent_liftV1]⟩
      have hm1 : liftV1 u1 ∈ descendants id renamingInput 2 0 d (Nat.zero_le 2) v :=
        mem_descendants_renaming_0.mpr
          ⟨singleton_liftV1_mem_ch2 (Finset.mem_insert_self _ _), by
            rw [parent_liftV1]; change ({v, j} : Finset (Fin 3)).card ≤ d + 1
            rw [Finset.card_pair hjne.symm]; omega,
           by rw [parent_liftV1]⟩
      have hy0 : renamingDecision (liftV1 u0) = y := by
        have : renamingDecision (liftV1 u0) ∈ ({y} : Set (Fin 3 × Fin 5)) :=
          hsing ▸ ⟨liftV1 u0, hm0, rfl⟩
        exact Set.mem_singleton_iff.mp this
      have hy1 : renamingDecision (liftV1 u1) = y := by
        have : renamingDecision (liftV1 u1) ∈ ({y} : Set (Fin 3 × Fin 5)) :=
          hsing ▸ ⟨liftV1 u1, hm1, rfl⟩
        exact Set.mem_singleton_iff.mp this
      have hnameEq : renamingName (liftV1 u0) = renamingName (liftV1 u1) :=
        congrArg Prod.snd (hy0.trans hy1.symm)
      rw [renamingName_of_singleton (parent_liftV1 u0)] at hnameEq
      rcases lt_or_gt_of_ne hjne.symm with hlt | hgt
      · rw [renamingName_of_pair_lt hlt (parent_liftV1 u1)] at hnameEq
        exact absurd hnameEq (by decide)
      · rw [renamingName_of_pair_gt hgt (parent_liftV1 u1)] at hnameEq
        exact absurd hnameEq (by decide)
  | 1 =>
    have hv_ch1 : v.seen ∈ renamingInput ∧ v.proc ∈ v.seen.image id := by
      rw [iterChromaticSubdiv_succ, iterChromaticSubdiv_zero] at hv
      exact singleton_mem_chromaticSubdiv_iff.mp hv
    have hv_self : v.proc ∈ v.seen := by simpa using hv_ch1.2
    rcases fin3_card_cases hv_self with hv_univ | ⟨j, hjne, hv_pair⟩ | hv_sing
    · rcases fin3_cases v.proc with hp | hp | hp
      · -- `v = v0all`
        have hv_eq : v = v0all := StepView.ext hp hv_univ
        subst hv_eq
        simp only [specializedRenamingGuard, ↓reduceIte, Option.some.injEq]
        have hdesc : renamingDecision '' descendants id renamingInput 2 1 d hk v0all =
            {(0, 4)} := by
          ext x
          constructor
          · rintro ⟨w, hw, rfl⟩
            obtain ⟨hwC, -, hpar⟩ := mem_descendants_renaming_1.mp hw
            have hw_proc : w.proc = 0 := by
              have h1 := iterChromaticParentTo_color (by omega : 1 ≤ 2) hwC
              rw [parentTo_2_1, hpar] at h1
              exact h1.symm
            exact Set.mem_singleton_iff.mpr (Prod.ext hw_proc (renamingName_of_parent_v0all hpar))
          · intro hx
            rcases Set.mem_singleton_iff.mp hx with rfl
            refine ⟨liftV1 v0all, mem_descendants_renaming_1.mpr
              ⟨singleton_liftV1_mem_ch2 (Finset.mem_univ _), by simp [liftV1],
               parent_liftV1 v0all⟩,
              Prod.ext rfl (renamingName_of_parent_v0all (parent_liftV1 v0all))⟩
        rw [hdesc, Set.singleton_eq_singleton_iff]
      · -- `v = v1all`
        have hv_eq : v = v1all := StepView.ext hp hv_univ
        subst hv_eq
        have hne0 : v1all ≠ v0all := by decide
        simp only [specializedRenamingGuard, hne0, ↓reduceIte]
        by_cases hd0 : d = 0
        · subst hd0
          simp only [↓reduceIte, Option.some.injEq]
          have hdesc : renamingDecision '' descendants id renamingInput 2 1 0 hk v1all =
              {(1, 3)} := by
            ext x
            constructor
            · rintro ⟨w, hw, rfl⟩
              obtain ⟨hwC, hcard, hpar⟩ := mem_descendants_renaming_1.mp hw
              have hw_proc : w.proc = 1 := by
                have h1 := iterChromaticParentTo_color (by omega : 1 ≤ 2) hwC
                rw [parentTo_2_1, hpar] at h1
                exact h1.symm
              have hnb : ¬ (v1all ∈ w.seen ∧ v2all ∈ w.seen) := by
                rintro ⟨h1, h2⟩
                have h2card : ({v1all, v2all} : Finset _).card ≤ w.seen.card :=
                  Finset.card_le_card (by
                    intro z hz
                    rcases Finset.mem_insert.mp hz with rfl | hz
                    · exact h1
                    · rwa [Finset.mem_singleton.mp hz])
                have hpair2 : ({v1all, v2all} : Finset _).card = 2 :=
                  Finset.card_pair (by decide)
                omega
              exact Set.mem_singleton_iff.mpr
                (Prod.ext hw_proc (renamingName_of_parent_univ_not_both (Or.inl hpar) hnb))
            · intro hx
              rcases Set.mem_singleton_iff.mp hx with rfl
              refine ⟨liftV1 v1all, mem_descendants_renaming_1.mpr
                ⟨singleton_liftV1_mem_ch2 (Finset.mem_univ _), by simp [liftV1],
                 parent_liftV1 v1all⟩,
                Prod.ext rfl (renamingName_of_parent_univ_not_both (Or.inl (parent_liftV1 v1all))
                  (by rintro ⟨-, h2⟩; simp [liftV1, v1all, v2all] at h2))⟩
          rw [hdesc, Set.singleton_eq_singleton_iff]
        · simp only [hd0, ↓reduceIte, reduceCtorEq, false_iff]
          intro hsing
          have hd1 : 1 ≤ d := by omega
          have hm1 : liftV1 v1all ∈ descendants id renamingInput 2 1 d hk v1all :=
            mem_descendants_renaming_1.mpr
              ⟨singleton_liftV1_mem_ch2 (Finset.mem_univ _), by simp [liftV1], parent_liftV1 v1all⟩
          have hm2 : pairAllV2 1 ∈ descendants id renamingInput 2 1 d hk v1all :=
            mem_descendants_renaming_1.mpr
              ⟨singleton_pairAllV2_mem_ch2 (Or.inl rfl), by
                change ({v1all, v2all} : Finset _).card ≤ d + 1
                rw [Finset.card_pair (by decide)]; omega,
               parent_pairAllV2_1⟩
          have hy1 : renamingDecision (liftV1 v1all) = y :=
            Set.mem_singleton_iff.mp (hsing ▸ ⟨liftV1 v1all, hm1, rfl⟩)
          have hy2 : renamingDecision (pairAllV2 1) = y :=
            Set.mem_singleton_iff.mp (hsing ▸ ⟨pairAllV2 1, hm2, rfl⟩)
          have hnameEq : renamingName (liftV1 v1all) = renamingName (pairAllV2 1) :=
            congrArg Prod.snd (hy1.trans hy2.symm)
          rw [renamingName_of_parent_univ_not_both (Or.inl (parent_liftV1 v1all))
              (by rintro ⟨-, h2⟩; simp [liftV1, v1all, v2all] at h2),
            renamingName_of_both_proc1 parent_pairAllV2_1
              ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
              rfl] at hnameEq
          exact absurd hnameEq (by decide)
      · -- `v = v2all`
        have hv_eq : v = v2all := StepView.ext hp hv_univ
        subst hv_eq
        have hne0 : v2all ≠ v0all := by decide
        have hne1 : v2all ≠ v1all := by decide
        simp only [specializedRenamingGuard, hne0, hne1, ↓reduceIte]
        by_cases hd0 : d = 0
        · subst hd0
          simp only [↓reduceIte, Option.some.injEq]
          have hdesc : renamingDecision '' descendants id renamingInput 2 1 0 hk v2all =
              {(2, 3)} := by
            ext x
            constructor
            · rintro ⟨w, hw, rfl⟩
              obtain ⟨hwC, hcard, hpar⟩ := mem_descendants_renaming_1.mp hw
              have hw_proc : w.proc = 2 := by
                have h1 := iterChromaticParentTo_color (by omega : 1 ≤ 2) hwC
                rw [parentTo_2_1, hpar] at h1
                exact h1.symm
              have hnb : ¬ (v1all ∈ w.seen ∧ v2all ∈ w.seen) := by
                rintro ⟨h1, h2⟩
                have h2card : ({v1all, v2all} : Finset _).card ≤ w.seen.card :=
                  Finset.card_le_card (by
                    intro z hz
                    rcases Finset.mem_insert.mp hz with rfl | hz
                    · exact h1
                    · rwa [Finset.mem_singleton.mp hz])
                have hpair2 : ({v1all, v2all} : Finset _).card = 2 :=
                  Finset.card_pair (by decide)
                omega
              exact Set.mem_singleton_iff.mpr
                (Prod.ext hw_proc (renamingName_of_parent_univ_not_both (Or.inr hpar) hnb))
            · intro hx
              rcases Set.mem_singleton_iff.mp hx with rfl
              refine ⟨liftV1 v2all, mem_descendants_renaming_1.mpr
                ⟨singleton_liftV1_mem_ch2 (Finset.mem_univ _), by simp [liftV1],
                 parent_liftV1 v2all⟩,
                Prod.ext rfl (renamingName_of_parent_univ_not_both (Or.inr (parent_liftV1 v2all))
                  (by rintro ⟨h1, -⟩; simp [liftV1, v1all, v2all] at h1))⟩
          rw [hdesc, Set.singleton_eq_singleton_iff]
        · simp only [hd0, ↓reduceIte, reduceCtorEq, false_iff]
          intro hsing
          have hd1 : 1 ≤ d := by omega
          have hm1 : liftV1 v2all ∈ descendants id renamingInput 2 1 d hk v2all :=
            mem_descendants_renaming_1.mpr
              ⟨singleton_liftV1_mem_ch2 (Finset.mem_univ _), by simp [liftV1], parent_liftV1 v2all⟩
          have hm2 : pairAllV2 2 ∈ descendants id renamingInput 2 1 d hk v2all :=
            mem_descendants_renaming_1.mpr
              ⟨singleton_pairAllV2_mem_ch2 (Or.inr rfl), by
                change ({v1all, v2all} : Finset _).card ≤ d + 1
                rw [Finset.card_pair (by decide)]; omega,
               parent_pairAllV2_2⟩
          have hy1 : renamingDecision (liftV1 v2all) = y :=
            Set.mem_singleton_iff.mp (hsing ▸ ⟨liftV1 v2all, hm1, rfl⟩)
          have hy2 : renamingDecision (pairAllV2 2) = y :=
            Set.mem_singleton_iff.mp (hsing ▸ ⟨pairAllV2 2, hm2, rfl⟩)
          have hnameEq : renamingName (liftV1 v2all) = renamingName (pairAllV2 2) :=
            congrArg Prod.snd (hy1.trans hy2.symm)
          rw [renamingName_of_parent_univ_not_both (Or.inr (parent_liftV1 v2all))
              (by rintro ⟨h1, -⟩; simp [liftV1, v1all, v2all] at h1),
            renamingName_of_both_proc2 parent_pairAllV2_2
              ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
              rfl] at hnameEq
          exact absurd hnameEq (by decide)
    · -- `v.seen = {v.proc, j}` (cardinality 2)
      have hcard2 : v.seen.card = 2 := by rw [hv_pair, Finset.card_pair hjne.symm]
      have hne0 : v ≠ v0all := fun h => by
        have := congrArg (fun x : StepView (Fin 3) (Fin 3) => x.seen.card) h
        simp [v0all, hcard2] at this
      have hne1 : v ≠ v1all := fun h => by
        have := congrArg (fun x : StepView (Fin 3) (Fin 3) => x.seen.card) h
        simp [v1all, hcard2] at this
      have hne2 : v ≠ v2all := fun h => by
        have := congrArg (fun x : StepView (Fin 3) (Fin 3) => x.seen.card) h
        simp [v2all, hcard2] at this
      have hv_eq : v = ⟨v.proc, {v.proc, j}⟩ := StepView.ext rfl hv_pair
      rcases lt_or_gt_of_ne hjne.symm with hlt | hgt
      · have hex : ∃ k ∈ v.seen, v.proc < k :=
          ⟨j, hv_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j), hlt⟩
        simp only [specializedRenamingGuard, hne0, hne1, hne2, hcard2, hex, ↓reduceIte,
          Option.some.injEq]
        have hdesc : renamingDecision '' descendants id renamingInput 2 1 d hk v =
            {(v.proc, 2)} := by
          ext x
          constructor
          · rintro ⟨w, hw, rfl⟩
            obtain ⟨hwC, -, hpar⟩ := mem_descendants_renaming_1.mp hw
            have hw_proc : w.proc = v.proc := by
              have h1 := iterChromaticParentTo_color (by omega : 1 ≤ 2) hwC
              rw [parentTo_2_1, hpar] at h1
              exact h1.symm
            exact Set.mem_singleton_iff.mpr
              (Prod.ext hw_proc (renamingName_of_pair_lt hlt (hpar.trans hv_eq)))
          · intro hx
            rcases Set.mem_singleton_iff.mp hx with rfl
            refine ⟨liftV1 v, mem_descendants_renaming_1.mpr
              ⟨singleton_liftV1_mem_ch2 hv_self, by simp [liftV1], parent_liftV1 v⟩,
              Prod.ext rfl (renamingName_of_pair_lt hlt ((parent_liftV1 v).trans hv_eq))⟩
        rw [hdesc, Set.singleton_eq_singleton_iff]
      · have hno : ¬ ∃ k ∈ v.seen, v.proc < k := by
          rintro ⟨k, hk, hlt'⟩
          rw [hv_pair] at hk
          rcases Finset.mem_insert.mp hk with rfl | hk
          · exact lt_irrefl _ hlt'
          · rw [Finset.mem_singleton.mp hk] at hlt'
            exact lt_asymm hgt hlt'
        simp only [specializedRenamingGuard, hne0, hne1, hne2, hcard2, hno, ↓reduceIte,
          Option.some.injEq]
        have hdesc : renamingDecision '' descendants id renamingInput 2 1 d hk v =
            {(v.proc, 1)} := by
          ext x
          constructor
          · rintro ⟨w, hw, rfl⟩
            obtain ⟨hwC, -, hpar⟩ := mem_descendants_renaming_1.mp hw
            have hw_proc : w.proc = v.proc := by
              have h1 := iterChromaticParentTo_color (by omega : 1 ≤ 2) hwC
              rw [parentTo_2_1, hpar] at h1
              exact h1.symm
            exact Set.mem_singleton_iff.mpr
              (Prod.ext hw_proc (renamingName_of_pair_gt hgt (hpar.trans hv_eq)))
          · intro hx
            rcases Set.mem_singleton_iff.mp hx with rfl
            refine ⟨liftV1 v, mem_descendants_renaming_1.mpr
              ⟨singleton_liftV1_mem_ch2 hv_self, by simp [liftV1], parent_liftV1 v⟩,
              Prod.ext rfl (renamingName_of_pair_gt hgt ((parent_liftV1 v).trans hv_eq))⟩
        rw [hdesc, Set.singleton_eq_singleton_iff]
    · -- `v.seen = {v.proc}` (singleton)
      have hcard1 : v.seen.card = 1 := by rw [hv_sing]; simp
      have hne0 : v ≠ v0all := fun h => by
        have := congrArg (fun x : StepView (Fin 3) (Fin 3) => x.seen.card) h
        simp [v0all, hcard1] at this
      have hne1 : v ≠ v1all := fun h => by
        have := congrArg (fun x : StepView (Fin 3) (Fin 3) => x.seen.card) h
        simp [v1all, hcard1] at this
      have hne2 : v ≠ v2all := fun h => by
        have := congrArg (fun x : StepView (Fin 3) (Fin 3) => x.seen.card) h
        simp [v2all, hcard1] at this
      have hv_eq : v = ⟨v.proc, {v.proc}⟩ := StepView.ext rfl hv_sing
      simp only [specializedRenamingGuard, hne0, hne1, hne2, hcard1, OfNat.one_ne_ofNat,
        ↓reduceIte, Option.some.injEq]
      have hdesc : renamingDecision '' descendants id renamingInput 2 1 d hk v =
          {(v.proc, 0)} := by
        ext x
        constructor
        · rintro ⟨w, hw, rfl⟩
          obtain ⟨hwC, -, hpar⟩ := mem_descendants_renaming_1.mp hw
          have hw_proc : w.proc = v.proc := by
            have h1 := iterChromaticParentTo_color (by omega : 1 ≤ 2) hwC
            rw [parentTo_2_1, hpar] at h1
            exact h1.symm
          exact Set.mem_singleton_iff.mpr
            (Prod.ext hw_proc (renamingName_of_singleton (hpar.trans hv_eq)))
        · intro hx
          rcases Set.mem_singleton_iff.mp hx with rfl
          refine ⟨liftV1 v, mem_descendants_renaming_1.mpr
            ⟨singleton_liftV1_mem_ch2 hv_self, by simp [liftV1], parent_liftV1 v⟩,
            Prod.ext rfl (renamingName_of_singleton ((parent_liftV1 v).trans hv_eq))⟩
      rw [hdesc, Set.singleton_eq_singleton_iff]
  | 2 =>
    simp only [specializedRenamingGuard, Option.some.injEq]
    have hdesc : descendants id renamingInput 2 2 d le_rfl v = {v} := by
      ext w
      rw [mem_descendants_of_eq, Set.mem_singleton_iff]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hv, h⟩⟩
    rw [hdesc, Set.image_singleton, Set.singleton_eq_singleton_iff]

/-- Soundness of the corrected specialized renaming protocol: any execution whose early decisions
fire under `specializedRenamingGuard` solves `renamingTask` (outputs pairwise distinct names in
`Fin 5`). -/
theorem specializedRenaming_solves_task
    (E : IISExec (Fin 3) (Fin 3) 2 2 id)
    (decided : Finset (Fin 3))
    (decision : Fin 3 → Fin 3 × Fin 5)
    (stopIter stopRound : Fin 3 → ℕ)
    (hIter : ∀ p ∈ decided, stopIter p ≤ 2)
    (hRound : ∀ p ∈ decided, stopRound p ≤ 2)
    (hPrev : ∀ p (hp : p ∈ decided) (j : ℕ) (hj : stopIter p = j + 1),
      ((E.stage ⟨j, by have := hIter p hp; omega⟩).outputOf? p).isSome)
    (hElig : ∀ p (hp : p ∈ decided) (hlt : stopIter p < 2),
      p ∈ (E.stage ⟨stopIter p, hlt⟩).roundParticipants
        ⟨stopRound p, by have := hRound p hp; omega⟩)
    (hCur : ∀ p ∈ decided, ∀ (hlt : stopIter p < 2) (d' : Fin 3),
      d'.1 ≤ stopRound p → ∀ e ∈ (E.stage ⟨stopIter p, hlt⟩).projEvents d', e.actor ≠ p)
    (hLater : ∀ p ∈ decided, ∀ k' : Fin 2, stopIter p < k'.1 →
      ∀ d' : Fin 3, ∀ e : RWEvent (Fin 3), (d', e) ∈ (E.stage k').events → e.actor ≠ p)
    (hGuard : ∀ p (hp : p ∈ decided),
      specializedRenamingGuard (stopIter p) (stopRound p)
        (E.vertexAt (stopIter p) (hIter p hp) p) = some (decision p))
    (hne : (decided.image decision).Nonempty) :
    decided.image decision ∈ renamingTask.carrierMap (Finset.univ : Finset (Fin 3)) := by
  have hsing_v : ∀ p (hp : p ∈ decided),
      ({E.vertexAt (stopIter p) (hIter p hp) p} :
        Finset (IterChVertex (Fin 3) (Fin 3) (stopIter p))) ∈
        iterChromaticSubdiv id (stopIter p) renamingInput := by
    intro p hp
    have hst : ∀ (k : ℕ) (hk : k ≤ 2),
        (∀ j (hj : k = j + 1), ((E.stage ⟨j, by omega⟩).outputOf? p).isSome) →
        ({E.vertexAt k hk p} : Finset (IterChVertex (Fin 3) (Fin 3) k)) ∈
          iterChromaticSubdiv id k renamingInput := by
      intro k hk hreach
      cases k with
      | zero =>
        rw [iterChromaticSubdiv_zero]
        exact mem_simplex.mpr ⟨Finset.singleton_nonempty _, Finset.subset_univ _⟩
      | succ j =>
        have hsome := hreach j rfl
        cases hw : (E.stage ⟨j, by omega⟩).outputOf? p with
        | none => simp [hw] at hsome
        | some w =>
          rw [E.vertexAt_succ_of_outputOf? hk hw]
          obtain ⟨d, -, hwDef⟩ := (E.stage ⟨j, by omega⟩).outputOf?_eq_some_iff.mp hw
          have hproc : w.proc = p := by rw [hwDef]
          have hw_mem : w ∈ E.stageOutputs (j + 1) hk := by
            rw [E.stageOutputs_succ j hk, mem_isPrimeOutputs_iff_outputOf?, hproc]
            exact hw
          have hmem := E.stageOutputs_mem (color := id) (by simp) (fun _ => rfl) (j + 1) hk
            ⟨w, hw_mem⟩
          have himg : (Finset.univ.image (id : Fin 3 → Fin 3)) = Finset.univ := by simp
          change E.stageOutputs (j + 1) hk ∈
            iterChromaticSubdiv id (j + 1) (simplex (Finset.univ.image (id : Fin 3 → Fin 3)))
            at hmem
          rw [himg] at hmem
          exact ((iterChromaticSubdiv id (j + 1) renamingInput).isRelLowerSet_faces hmem).2
            (Finset.singleton_subset_iff.mpr hw_mem) (Finset.singleton_nonempty w)
    exact hst (stopIter p) (hIter p hp) (hPrev p hp)
  let O : OptIISExec (Fin 3) (Fin 3) (Fin 3 × Fin 5) 2 2 id renamingTask.colorIn
      renamingTask.input renamingDecision :=
    { exec := E
      decided := decided
      decision := decision
      stopIter := stopIter
      stopRound := stopRound
      stopIter_le := hIter
      stopRound_le := hRound
      reached_prev := hPrev
      reached_round := hElig
      stopped_cur := hCur
      stopped_later := hLater
      early_guard := fun p hp =>
        (specializedRenamingGuard_iff_descendants (stopIter p) (hIter p hp) (stopRound p)
          (E.vertexAt (stopIter p) (hIter p hp) p) (decision p)
          (hsing_v p hp)).mp (hGuard p hp) }
  have hσ : (Finset.univ.image (id : Fin 3 → Fin 3)) ∈ renamingTask.input := by
    change Finset.univ.image id ∈ simplex (Finset.univ : Finset (Fin 3))
    exact mem_simplex.mpr ⟨by simp, by simp⟩
  have hneO : O.outputs.Nonempty := by rwa [O.outputs_eq]
  have hsol := optIIS_solves_coloredTask renamingDecision_isDecisionMap (by simp)
    (fun _ => rfl) hσ O hneO
  rw [O.outputs_eq] at hsol
  simpa using hsol

end RenamingTask

end

end Papers.arxiv_1711_07135
