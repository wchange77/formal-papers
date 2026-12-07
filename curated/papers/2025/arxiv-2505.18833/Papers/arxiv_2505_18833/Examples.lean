module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Henzinger, Kaushik Mallik, Pouya
   Sadeghi, Đorđe Žikelić, "Supermartingale Certificates for Quantitative Omega-regular
   Verification and Control", arXiv:2505.18833, https://arxiv.org/abs/2505.18833. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_18833.Synthesis
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Running Examples and Concrete Instantiations (Examples 1–3 and Section 5)

This module formalizes the concrete systems, LDBA, certificates, counterexample, and synthesis
witnesses from Henzinger, Mallik, Sadeghi, and Žikelić (`arXiv:2505.18833`):

- `uniformIccMeasure`: uniform probability measure on a closed real interval `Set.Icc a b`, built
  on `TauCeti.Probability.uniformMeasure`.
- **Example 1** (`ex:random walk:1`): the 1D random walk SDS `randomWalkSDS` (`𝒮^rw`) with
  uniform disturbance on `[-2, 1]`, initial set `[2, 3]`, absorbing sink `x > 100`, and target
  specification `G F (x ≤ 0)` (`randomWalkTargetSpec`).
- **Example 2** (`ex:random walk:2`, Figure 1): the two-state deterministic LDBA `gfTargetLDBA`
  and atomic labeling `targetLabeling`, proved to have `rejectStates = ∅` and to accept
  `randomWalkTargetSpec` (`gfTargetLDBA_acceptsSpec`).
- **Example 3** (`main.tex`, Section 3.2):
  - `example3_unbounded_q1_counterexample`: refutes Condition (d) (`L1`) for the paper's literal
    constant-`0` invariant in `q₁` at `(9495, q₁)` where `V^live(9495, q₁) = -1/256 < 0`.
  - `example3Certificate`, `example3_probBound_ge`, and `example3_soundness_guarantee`: repairs the
    invariant in `q₁` to the inductive half-line `{x | 1 - x ≥ 0}` while retaining Example 3's exact
    `V^safe`, `V^live`, and all six constants (`η^S = -8`, `ε^S = 5/32`, `M^S = 1`, `β^S = -11/32`,
    `ε^L = 3/8`, `M^L = 260`), instantiating Theorem 1 (`ldbsm_soundness`) to certify
    `ℙ^{𝒮^rw}[G F (x ≤ 0)] ≥ 1 - exp(-10) ≥ 0.9999`.
- **Section 5 (`𝒮^rw_c`) & Theorem 2 Witnesses**: the controlled random walk `controlledRWPolySDS`
  with uniform disturbance on `[0, 1]`, polynomial template `controlledRWTemplate`, memoryless
  controller `π(x) = -1 ∈ [-2, 2]`, and explicit Farkas/Putinar `PolyQEntSolution`
  `controlledRWSolution`, instantiating both `verification_algorithm_soundness` and
  `control_algorithm_soundness` with certified bound `≥ 0.9999`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2505_18833

/-! ## Uniform Probability Measure on a Closed Interval `[a, b]` -/

section UniformIcc

/-- Uniform probability measure on `Set.Icc a b`, pulled back along `Subtype.val` from
`TauCeti.Probability.uniformMeasure a b`. -/
def uniformIccMeasure (a b : ℝ) : Measure (Set.Icc a b) :=
  (TauCeti.Probability.uniformMeasure a b).comap Subtype.val

theorem map_val_uniformIccMeasure (a b : ℝ) :
    (uniformIccMeasure a b).map Subtype.val = TauCeti.Probability.uniformMeasure a b := by
  ext s hs
  have hemb : MeasurableEmbedding (Subtype.val : Set.Icc a b → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  rw [Measure.map_apply measurable_subtype_coe hs, uniformIccMeasure,
    hemb.comap_apply, Subtype.image_preimage_coe]
  rw [TauCeti.Probability.uniformMeasure_apply, TauCeti.Probability.uniformMeasure_apply]
  congr 2
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioc]
  exact ⟨fun ⟨⟨_, hx⟩, h⟩ ↦ ⟨hx, h⟩, fun ⟨hx, h1, h2⟩ ↦ ⟨⟨⟨h1.le, h2⟩, hx⟩, h1, h2⟩⟩

theorem isProbabilityMeasure_uniformIccMeasure {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (uniformIccMeasure a b) := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  refine ⟨?_⟩
  have h1 : (uniformIccMeasure a b) Set.univ =
      ((uniformIccMeasure a b).map Subtype.val) Set.univ := by
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ]
  rw [h1, map_val_uniformIccMeasure, measure_univ]

theorem integrable_val_uniformIccMeasure {a b : ℝ} :
    Integrable (fun w : Set.Icc a b ↦ (w : ℝ)) (uniformIccMeasure a b) := by
  have hemb : MeasurableEmbedding (Subtype.val : Set.Icc a b → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  change Integrable (id ∘ (Subtype.val : Set.Icc a b → ℝ)) (uniformIccMeasure a b)
  rw [← hemb.integrable_map_iff, map_val_uniformIccMeasure]
  exact TauCeti.Probability.integrable_uniformMeasure
    (continuousOn_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)

theorem integral_val_uniformIccMeasure {a b : ℝ} (hab : a < b) :
    ∫ w : Set.Icc a b, (w : ℝ) ∂uniformIccMeasure a b = (a + b) / 2 := by
  have hmap : ∫ x : ℝ, x ∂((uniformIccMeasure a b).map Subtype.val) =
      ∫ w : Set.Icc a b, (w : ℝ) ∂uniformIccMeasure a b :=
    integral_map measurable_subtype_coe.aemeasurable measurable_id.aestronglyMeasurable
  rw [← hmap, map_val_uniformIccMeasure]
  exact TauCeti.Probability.integral_id_uniformMeasure hab

private theorem integrable_affine_val_uniformIccMeasure {a b : ℝ} (hab : a < b) (c k : ℝ) :
    Integrable (fun w : Set.Icc a b ↦ c + k * (w : ℝ)) (uniformIccMeasure a b) := by
  have _ : IsProbabilityMeasure (uniformIccMeasure a b) :=
    isProbabilityMeasure_uniformIccMeasure hab
  exact (integrable_const c).add (integrable_val_uniformIccMeasure.const_mul k)

private theorem integral_affine_val_uniformIccMeasure {a b : ℝ} (hab : a < b) (c k : ℝ) :
    ∫ w : Set.Icc a b, (c + k * (w : ℝ)) ∂uniformIccMeasure a b = c + k * ((a + b) / 2) := by
  have _ : IsProbabilityMeasure (uniformIccMeasure a b) :=
    isProbabilityMeasure_uniformIccMeasure hab
  rw [integral_add (integrable_const c) (integrable_val_uniformIccMeasure.const_mul k),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_val_uniformIccMeasure hab]

private theorem exp_neg_ten_le : Real.exp (-10 : ℝ) ≤ (1 / 10000 : ℝ) := by
  have h1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 4
    have hval : ∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / (i.factorial : ℝ) = 8 / 3 := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    linarith
  have h10 : (10000 : ℝ) ≤ Real.exp 10 := by
    have hpow : (8 / 3 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 :=
      pow_le_pow_left₀ (by norm_num) h1 10
    have hexp : (Real.exp 1) ^ 10 = Real.exp 10 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hnum : (10000 : ℝ) ≤ (8 / 3 : ℝ) ^ 10 := by norm_num
    linarith
  rw [Real.exp_neg]
  have hpos : (0 : ℝ) < 10000 := by norm_num
  simpa [one_div] using inv_anti₀ hpos h10

end UniformIcc

/-! ## Examples 1 and 2: 1D Random Walk `𝒮^rw` and LDBA for `G F (x ≤ 0)` -/

section RandomWalkExamples

/-- **Example 1 (`ex:random walk:1`)**: The uncontrolled 1D random walk SDS `𝒮^rw` with state
space `ℝ`, dummy control input space `Unit`, disturbance space `[-2, 1]` with uniform law,
dynamics `f(x, ⊥, w) = x` if `x > 100` else `x + w`, and initial set `[2, 3]`. -/
def randomWalkSDS : SDS ℝ Unit (Set.Icc (-2 : ℝ) 1) where
  d := uniformIccMeasure (-2) 1
  isProb := isProbabilityMeasure_uniformIccMeasure (by norm_num)
  f x _ w := if 100 < x then x else x + (w : ℝ)
  measurable_f := by
    refine Measurable.ite ?_ measurable_fst (measurable_fst.add
      (measurable_subtype_coe.comp measurable_snd.snd))
    exact measurableSet_lt measurable_const measurable_fst
  init := Set.Icc 2 3
  measurableSet_init := measurableSet_Icc

/-- The target specification `G F (x ≤ 0)` from Example 1 (`ex:random walk:1`). -/
def randomWalkTargetSpec : Spec ℝ :=
  buchi {x : ℝ | x ≤ 0}

/-- Atomic labeling for the single atomic predicate `a := (x ≤ 0)` via `exp_a(x) = -x`. -/
def targetLabeling : AtomicLabeling ℝ Unit where
  expr _ x := -x
  measurable_expr _ := measurable_neg

/-- **Example 2 (`ex:random walk:2`, Figure 1 `fig:random walk: specs`)**: Two-state deterministic
LDBA for `G F a` (`q₀ = 0` initial, `q₁ = 1` accepting, transitions `(q, a) ↦ q₁` and
`(q, ¬a) ↦ q₀`). -/
def gfTargetLDBA : LDBA (Fin 2) (Set Unit) where
  Tr _ a q' := (Unit.unit ∈ a ∧ q' = 1) ∨ (Unit.unit ∉ a ∧ q' = 0)
  start := {0}
  accept := {1}
  qInit := 0
  start_eq := rfl
  nondetStates := ∅
  detStates := Set.univ
  partition_union := Set.empty_union _
  partition_disjoint := disjoint_bot_left
  det_existsUnique _ _ a := by
    by_cases h : Unit.unit ∈ a
    · refine ⟨1, Or.inl ⟨h, rfl⟩, fun q' hq' ↦ ?_⟩
      rcases hq' with ⟨_, rfl⟩ | ⟨hnot, _⟩
      · rfl
      · exact absurd h hnot
    · refine ⟨0, Or.inr ⟨h, rfl⟩, fun q' hq' ↦ ?_⟩
      rcases hq' with ⟨hmem, _⟩ | ⟨_, rfl⟩
      · exact absurd hmem h
      · rfl
  det_closed _ _ _ _ _ := Set.mem_univ _
  total _ a := by
    by_cases h : Unit.unit ∈ a
    · exact ⟨1, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨0, Or.inr ⟨h, rfl⟩⟩

theorem gfTargetLDBA_rejectStates_empty : gfTargetLDBA.rejectStates = ∅ := by
  ext q
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hrej
  rw [LDBA.mem_rejectStates_iff] at hrej
  apply hrej 1 _ (Set.mem_singleton 1)
  exact Relation.ReflTransGen.single ⟨Set.univ, Or.inl ⟨Set.mem_univ (), rfl⟩⟩

theorem gfTargetLDBA_acceptsSpec :
    gfTargetLDBA.AcceptsSpec targetLabeling randomWalkTargetSpec := by
  rw [LDBA.acceptsSpec_iff]
  intro xs
  have hmem : ∀ i : ℕ, Unit.unit ∈ targetLabeling.label (xs i) ↔ xs i ≤ 0 := by
    intro i
    rw [AtomicLabeling.mem_label_iff]
    change 0 ≤ -xs i ↔ xs i ≤ 0
    constructor <;> intro h <;> linarith
  constructor
  · intro hbuchi
    rw [randomWalkTargetSpec, mem_buchi_iff, Filter.frequently_atTop] at hbuchi
    let ss : Cslib.ωSequence (Fin 2) := ⟨fun k ↦
      match k with
      | 0 => 0
      | m + 1 => if xs m ≤ 0 then 1 else 0⟩
    refine ⟨ss, ⟨?_, ?_⟩, ?_⟩
    · change ss 0 ∈ ({0} : Set (Fin 2))
      simp [ss]
    · intro i
      simp only [AtomicLabeling.word_apply]
      change (Unit.unit ∈ targetLabeling.label (xs i) ∧ ss (i + 1) = 1) ∨
        (Unit.unit ∉ targetLabeling.label (xs i) ∧ ss (i + 1) = 0)
      by_cases hx : xs i ≤ 0
      · exact Or.inl ⟨(hmem i).2 hx, by simp [ss, hx]⟩
      · exact Or.inr ⟨fun hm ↦ hx ((hmem i).1 hm), by simp [ss, hx]⟩
    · rw [Filter.frequently_atTop]
      intro N
      obtain ⟨m, hm, hxm⟩ := hbuchi N
      have hxm' : xs m ≤ 0 := hxm
      refine ⟨m + 1, by omega, ?_⟩
      change ss (m + 1) ∈ ({1} : Set (Fin 2))
      simp [ss, hxm']
  · rintro ⟨ss, hrun, hfreq⟩
    rw [randomWalkTargetSpec, mem_buchi_iff, Filter.frequently_atTop]
    intro N
    obtain ⟨k, hk, hqk⟩ := Filter.frequently_atTop.1 hfreq (N + 1)
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have htr := hrun.trans m
    simp only [AtomicLabeling.word_apply] at htr
    change (Unit.unit ∈ targetLabeling.label (xs m) ∧ ss (m + 1) = 1) ∨
      (Unit.unit ∉ targetLabeling.label (xs m) ∧ ss (m + 1) = 0) at htr
    have hq1 : ss (m + 1) = 1 := hqk
    rcases htr with ⟨hm, _⟩ | ⟨_, h0'⟩
    · exact ⟨m, by omega, (hmem m).1 hm⟩
    · exfalso
      rw [hq1] at h0'
      exact one_ne_zero h0'

end RandomWalkExamples

/-! ## Example 3: Counterexample for Unbounded `I_{q₁}` and Repaired LDBSM Certificate -/

section Example3

/-- Safety component `V^safe(x, q) = -9 + (5/16) x` from Example 3 (`main.tex`, Section 3.2). -/
def example3Vsafe (p : ℝ × Fin 2) : ℝ :=
  -9 + (5 / 16 : ℝ) * p.1

/-- Liveness component `V^live` from Example 3 (`main.tex`, Section 3.2):
`V^live(x, q₀) = 367/2 + (3/4) x` and `V^live(x, q₁) = 4747/128 - (1/256) x`. -/
def example3Vlive (p : ℝ × Fin 2) : ℝ :=
  if p.2 = 0 then 367 / 2 + (3 / 4 : ℝ) * p.1 else 4747 / 128 - (1 / 256 : ℝ) * p.1

/-- **Formalization Note counterexample for Example 3 (`main.tex`, Section 3.2)**:
With the literal invariant stated in Example 3 — `73 + (1/2) x ≥ 0` in `q₀` and the constant `0 ≥ 0`
(all `x ∈ ℝ`) in `q₁` — Condition (d) (`L1`: `∀ (x, q) ∈ I, V^live(x, q) ≥ 0`) fails at
`(9495, q₁) ∈ I`, where `V^live(9495, q₁) = -1/256 < 0`. -/
theorem example3_unbounded_q1_counterexample :
    let invPaper : Set (ℝ × Fin 2) :=
      {p | (p.2 = 0 → 0 ≤ 73 + (1 / 2 : ℝ) * p.1) ∧ (p.2 = 1 → (0 : ℝ) ≤ 0)}
    ¬ ∀ p ∈ invPaper, 0 ≤ example3Vlive p := by
  intro invPaper hAll
  have hmem : ((9495 : ℝ), (1 : Fin 2)) ∈ invPaper := by
    simp [invPaper]
  have hge := hAll ((9495 : ℝ), (1 : Fin 2)) hmem
  simp only [example3Vlive, one_ne_zero, ↓reduceIte] at hge
  linarith

/-- Repaired inductive invariant for Example 3: keeps the paper's `73 + (1/2) x ≥ 0` in `q₀` and
tightens `q₁` from `0 ≥ 0` to `1 - x ≥ 0` (inductive since every transition into `q₁` fires at
`x ≤ 0` with `w ∈ [-2, 1]`, yielding `x + w ≤ 1`). -/
def example3Inv : Set (ℝ × Fin 2) :=
  {p | (p.2 = 0 → 0 ≤ 73 + (1 / 2 : ℝ) * p.1) ∧ (p.2 = 1 → 0 ≤ 1 - p.1)}

/-- **Example 3 (`main.tex`, Section 3.2, repaired)**: Valid `LDBSMCertificate` for `randomWalkSDS`
and `gfTargetLDBA` using the exact `V^safe`, `V^live`, and constants
`η^S = -8, ε^S = 5/32, M^S = 1, β^S = -11/32, ε^L = 3/8, M^L = 260` from Example 3 on the repaired
inductive invariant `example3Inv`. -/
def example3Certificate :
    LDBSMCertificate randomWalkSDS (fun _ ↦ ()) gfTargetLDBA targetLabeling where
  Vsafe := example3Vsafe
  Vlive := example3Vlive
  inv := example3Inv
  measurable_Vsafe :=
    measurable_const.add (measurable_const.mul measurable_fst)
  measurable_Vlive :=
    Measurable.ite ((MeasurableSet.singleton (0 : Fin 2)).preimage measurable_snd)
      (measurable_const.add (measurable_const.mul measurable_fst))
      (measurable_const.sub (measurable_const.mul measurable_fst))
  measurableSet_inv := by
    have h0 : MeasurableSet {p : ℝ × Fin 2 | p.2 = 0 → 0 ≤ 73 + (1 / 2 : ℝ) * p.1} := by
      have : {p : ℝ × Fin 2 | p.2 = 0 → 0 ≤ 73 + (1 / 2 : ℝ) * p.1} =
          {p : ℝ × Fin 2 | p.2 ≠ 0} ∪ {p : ℝ × Fin 2 | 0 ≤ 73 + (1 / 2 : ℝ) * p.1} := by
        ext p; simp [imp_iff_not_or]
      rw [this]
      exact ((MeasurableSet.singleton (0 : Fin 2)).preimage measurable_snd).compl.union
        (measurableSet_le measurable_const
          (measurable_const.add (measurable_const.mul measurable_fst)))
    have h1 : MeasurableSet {p : ℝ × Fin 2 | p.2 = 1 → 0 ≤ 1 - p.1} := by
      have : {p : ℝ × Fin 2 | p.2 = 1 → 0 ≤ 1 - p.1} =
          {p : ℝ × Fin 2 | p.2 ≠ 1} ∪ {p : ℝ × Fin 2 | 0 ≤ 1 - p.1} := by
        ext p; simp [imp_iff_not_or]
      rw [this]
      exact ((MeasurableSet.singleton (1 : Fin 2)).preimage measurable_snd).compl.union
        (measurableSet_le measurable_const (measurable_const.sub measurable_fst))
    exact h0.inter h1
  ηS := -8
  εS := 5 / 32
  MS := 1
  βS := -11 / 32
  εL := 3 / 8
  ML := 260
  ηS_nonpos := by norm_num
  εS_pos := by norm_num
  MS_pos := by norm_num
  εL_pos := by norm_num
  ML_pos := by norm_num
  init_inv := by
    intro x hx
    refine ⟨fun _ ↦ by linarith [hx.1], fun h ↦ absurd h zero_ne_one⟩
  init_safe := by
    intro x hx
    change -9 + (5 / 16 : ℝ) * x ≤ -8
    linarith [hx.2]
  reject_safe := by
    intro x q _ hq
    rw [gfTargetLDBA_rejectStates_empty] at hq
    exact False.elim hq
  live_nonneg := by
    rintro ⟨x, q⟩ ⟨h0, h1⟩
    fin_cases q
    · have hx : 0 ≤ 73 + (1 / 2 : ℝ) * x := h0 rfl
      simp only [example3Vlive]
      norm_num
      linarith
    · have hx : 0 ≤ 1 - x := h1 rfl
      simp only [example3Vlive]
      norm_num
      linarith
  cond_nonacc := by
    intro x q hxI hna _ hVs
    have hq0 : q = 0 := by
      fin_cases q
      · rfl
      · exact absurd (Set.mem_singleton (1 : Fin 2)) hna
    subst hq0
    have hx_lo : 0 ≤ 73 + (1 / 2 : ℝ) * x := hxI.1 rfl
    have hx_hi : x ≤ 100 := by
      change -9 + (5 / 16 : ℝ) * x ≤ 0 at hVs
      linarith
    have hnotgt : ¬ (100 < x) := not_lt.2 hx_hi
    have hf : ∀ w : Set.Icc (-2 : ℝ) 1, randomWalkSDS.f x () w = x + (w : ℝ) := fun w ↦ by
      simp [randomWalkSDS, hnotgt]
    have hVsInt : ∀ q' : Fin 2,
        ∫ w : Set.Icc (-2 : ℝ) 1, example3Vsafe (randomWalkSDS.f x () w, q')
          ∂randomWalkSDS.d = -9 + (5 / 16 : ℝ) * (x - 1 / 2) := by
      intro q'
      have heq : (fun w : Set.Icc (-2 : ℝ) 1 ↦ example3Vsafe (randomWalkSDS.f x () w, q')) =
          (fun w : Set.Icc (-2 : ℝ) 1 ↦ (-9 + (5 / 16 : ℝ) * x) + (5 / 16 : ℝ) * (w : ℝ)) := by
        funext w; rw [hf w]; simp only [example3Vsafe]; ring
      rw [heq]
      change ∫ w : Set.Icc (-2 : ℝ) 1,
          ((-9 + (5 / 16 : ℝ) * x) + (5 / 16 : ℝ) * (w : ℝ)) ∂uniformIccMeasure (-2) 1 = _
      rw [integral_affine_val_uniformIccMeasure (by norm_num)]
      ring
    have hVsDiff : ∀ (q' : Fin 2) (w : Set.Icc (-2 : ℝ) 1),
        (-11 / 32 : ℝ) ≤ example3Vsafe (x, 0) - example3Vsafe (randomWalkSDS.f x () w, q') ∧
        example3Vsafe (x, 0) - example3Vsafe (randomWalkSDS.f x () w, q') ≤ -11 / 32 + 1 := by
      intro q' w
      rw [hf w]
      simp only [example3Vsafe]
      constructor <;> linarith [w.2.1, w.2.2]
    by_cases hx0 : x ≤ 0
    · refine ⟨{()}, 1, Or.inl ⟨Set.mem_singleton (), rfl⟩,
        safetyCond_iff.2 ⟨?_, ?_, ?_, hVsDiff 1⟩, ?_, ?_⟩
      · ext u; cases u
        rw [AtomicLabeling.mem_label_iff]
        simp only [targetLabeling, Set.mem_singleton_iff, iff_true]
        linarith
      · intro w
        rw [hf w]
        refine ⟨fun h ↦ absurd h one_ne_zero, fun _ ↦ by linarith [w.2.2]⟩
      · rw [hVsInt 1]
        simp only [example3Vsafe]
        linarith
      · have heq : (fun w : Set.Icc (-2 : ℝ) 1 ↦ example3Vlive (randomWalkSDS.f x () w, 1)) =
            (fun w : Set.Icc (-2 : ℝ) 1 ↦
              (4747 / 128 - (1 / 256 : ℝ) * x) + (-1 / 256 : ℝ) * (w : ℝ)) := by
          funext w; rw [hf w]; simp only [example3Vlive, one_ne_zero, ↓reduceIte]; ring
        rw [heq]
        exact integrable_affine_val_uniformIccMeasure (by norm_num) _ _
      · have heq : (fun w : Set.Icc (-2 : ℝ) 1 ↦ example3Vlive (randomWalkSDS.f x () w, 1)) =
            (fun w : Set.Icc (-2 : ℝ) 1 ↦
              (4747 / 128 - (1 / 256 : ℝ) * x) + (-1 / 256 : ℝ) * (w : ℝ)) := by
          funext w; rw [hf w]; simp only [example3Vlive, one_ne_zero, ↓reduceIte]; ring
        rw [heq]
        change (∫ w : Set.Icc (-2 : ℝ) 1,
          ((4747 / 128 - (1 / 256 : ℝ) * x) + (-1 / 256 : ℝ) * (w : ℝ))
          ∂uniformIccMeasure (-2) 1) + 3 / 8 ≤ example3Vlive (x, 0)
        rw [integral_affine_val_uniformIccMeasure (by norm_num)]
        simp only [example3Vlive, ↓reduceIte]
        linarith
    · refine ⟨∅, 0, Or.inr ⟨Set.notMem_empty (), rfl⟩,
        safetyCond_iff.2 ⟨?_, ?_, ?_, hVsDiff 0⟩, ?_, ?_⟩
      · ext u; cases u
        rw [AtomicLabeling.mem_label_iff]
        simp only [targetLabeling, Set.mem_empty_iff_false, iff_false]
        linarith
      · intro w
        rw [hf w]
        refine ⟨fun _ ↦ by linarith [w.2.1], fun h ↦ absurd h zero_ne_one⟩
      · rw [hVsInt 0]
        simp only [example3Vsafe]
        linarith
      · have heq : (fun w : Set.Icc (-2 : ℝ) 1 ↦ example3Vlive (randomWalkSDS.f x () w, 0)) =
            (fun w : Set.Icc (-2 : ℝ) 1 ↦
              (367 / 2 + (3 / 4 : ℝ) * x) + (3 / 4 : ℝ) * (w : ℝ)) := by
          funext w; rw [hf w]; simp only [example3Vlive, ↓reduceIte]; ring
        rw [heq]
        exact integrable_affine_val_uniformIccMeasure (by norm_num) _ _
      · have heq : (fun w : Set.Icc (-2 : ℝ) 1 ↦ example3Vlive (randomWalkSDS.f x () w, 0)) =
            (fun w : Set.Icc (-2 : ℝ) 1 ↦
              (367 / 2 + (3 / 4 : ℝ) * x) + (3 / 4 : ℝ) * (w : ℝ)) := by
          funext w; rw [hf w]; simp only [example3Vlive, ↓reduceIte]; ring
        rw [heq]
        change (∫ w : Set.Icc (-2 : ℝ) 1,
          ((367 / 2 + (3 / 4 : ℝ) * x) + (3 / 4 : ℝ) * (w : ℝ))
          ∂uniformIccMeasure (-2) 1) + 3 / 8 ≤ example3Vlive (x, 0)
        rw [integral_affine_val_uniformIccMeasure (by norm_num)]
        simp only [example3Vlive, ↓reduceIte]
        linarith
  cond_acc := by
    intro x q hxI ha hVs
    have hq1 : q = 1 := ha
    subst hq1
    have hx_le1 : x ≤ 1 := by linarith [hxI.2 rfl]
    have hnotgt : ¬ (100 < x) := by linarith
    have hf : ∀ w : Set.Icc (-2 : ℝ) 1, randomWalkSDS.f x () w = x + (w : ℝ) := fun w ↦ by
      simp [randomWalkSDS, hnotgt]
    have hVsInt : ∀ q' : Fin 2,
        ∫ w : Set.Icc (-2 : ℝ) 1, example3Vsafe (randomWalkSDS.f x () w, q')
          ∂randomWalkSDS.d = -9 + (5 / 16 : ℝ) * (x - 1 / 2) := by
      intro q'
      have heq : (fun w : Set.Icc (-2 : ℝ) 1 ↦ example3Vsafe (randomWalkSDS.f x () w, q')) =
          (fun w : Set.Icc (-2 : ℝ) 1 ↦ (-9 + (5 / 16 : ℝ) * x) + (5 / 16 : ℝ) * (w : ℝ)) := by
        funext w; rw [hf w]; simp only [example3Vsafe]; ring
      rw [heq]
      change ∫ w : Set.Icc (-2 : ℝ) 1,
          ((-9 + (5 / 16 : ℝ) * x) + (5 / 16 : ℝ) * (w : ℝ)) ∂uniformIccMeasure (-2) 1 = _
      rw [integral_affine_val_uniformIccMeasure (by norm_num)]
      ring
    have hVsDiff : ∀ (q' : Fin 2) (w : Set.Icc (-2 : ℝ) 1),
        (-11 / 32 : ℝ) ≤ example3Vsafe (x, 1) - example3Vsafe (randomWalkSDS.f x () w, q') ∧
        example3Vsafe (x, 1) - example3Vsafe (randomWalkSDS.f x () w, q') ≤ -11 / 32 + 1 := by
      intro q' w
      rw [hf w]
      simp only [example3Vsafe]
      constructor <;> linarith [w.2.1, w.2.2]
    by_cases hx0 : x ≤ 0
    · refine ⟨{()}, 1, Or.inl ⟨Set.mem_singleton (), rfl⟩,
        safetyCond_iff.2 ⟨?_, ?_, ?_, hVsDiff 1⟩, ?_, ?_⟩
      · ext u; cases u
        rw [AtomicLabeling.mem_label_iff]
        simp only [targetLabeling, Set.mem_singleton_iff, iff_true]
        linarith
      · intro w
        rw [hf w]
        refine ⟨fun h ↦ absurd h one_ne_zero, fun _ ↦ by linarith [w.2.2]⟩
      · rw [hVsInt 1]
        simp only [example3Vsafe]
        linarith
      · have heq : (fun w : Set.Icc (-2 : ℝ) 1 ↦ example3Vlive (randomWalkSDS.f x () w, 1)) =
            (fun w : Set.Icc (-2 : ℝ) 1 ↦
              (4747 / 128 - (1 / 256 : ℝ) * x) + (-1 / 256 : ℝ) * (w : ℝ)) := by
          funext w; rw [hf w]; simp only [example3Vlive, one_ne_zero, ↓reduceIte]; ring
        rw [heq]
        exact integrable_affine_val_uniformIccMeasure (by norm_num) _ _
      · have heq : (fun w : Set.Icc (-2 : ℝ) 1 ↦ example3Vlive (randomWalkSDS.f x () w, 1)) =
            (fun w : Set.Icc (-2 : ℝ) 1 ↦
              (4747 / 128 - (1 / 256 : ℝ) * x) + (-1 / 256 : ℝ) * (w : ℝ)) := by
          funext w; rw [hf w]; simp only [example3Vlive, one_ne_zero, ↓reduceIte]; ring
        rw [heq]
        change ∫ w : Set.Icc (-2 : ℝ) 1,
          ((4747 / 128 - (1 / 256 : ℝ) * x) + (-1 / 256 : ℝ) * (w : ℝ))
          ∂uniformIccMeasure (-2) 1 ≤ example3Vlive (x, 1) + 260
        rw [integral_affine_val_uniformIccMeasure (by norm_num)]
        simp only [example3Vlive, one_ne_zero, ↓reduceIte]
        linarith
    · refine ⟨∅, 0, Or.inr ⟨Set.notMem_empty (), rfl⟩,
        safetyCond_iff.2 ⟨?_, ?_, ?_, hVsDiff 0⟩, ?_, ?_⟩
      · ext u; cases u
        rw [AtomicLabeling.mem_label_iff]
        simp only [targetLabeling, Set.mem_empty_iff_false, iff_false]
        linarith
      · intro w
        rw [hf w]
        refine ⟨fun _ ↦ by linarith [w.2.1], fun h ↦ absurd h zero_ne_one⟩
      · rw [hVsInt 0]
        simp only [example3Vsafe]
        linarith
      · have heq : (fun w : Set.Icc (-2 : ℝ) 1 ↦ example3Vlive (randomWalkSDS.f x () w, 0)) =
            (fun w : Set.Icc (-2 : ℝ) 1 ↦
              (367 / 2 + (3 / 4 : ℝ) * x) + (3 / 4 : ℝ) * (w : ℝ)) := by
          funext w; rw [hf w]; simp only [example3Vlive, ↓reduceIte]; ring
        rw [heq]
        exact integrable_affine_val_uniformIccMeasure (by norm_num) _ _
      · have heq : (fun w : Set.Icc (-2 : ℝ) 1 ↦ example3Vlive (randomWalkSDS.f x () w, 0)) =
            (fun w : Set.Icc (-2 : ℝ) 1 ↦
              (367 / 2 + (3 / 4 : ℝ) * x) + (3 / 4 : ℝ) * (w : ℝ)) := by
          funext w; rw [hf w]; simp only [example3Vlive, ↓reduceIte]; ring
        rw [heq]
        change ∫ w : Set.Icc (-2 : ℝ) 1,
          ((367 / 2 + (3 / 4 : ℝ) * x) + (3 / 4 : ℝ) * (w : ℝ))
          ∂uniformIccMeasure (-2) 1 ≤ example3Vlive (x, 1) + 260
        rw [integral_affine_val_uniformIccMeasure (by norm_num)]
        simp only [example3Vlive, one_ne_zero, ↓reduceIte]
        linarith

/-- Quantitative probability lower bound certified by Example 3:
`1 - exp(8 * (-8) * (5/32) / 1²) = 1 - exp(-10) ≥ 0.9999`. -/
theorem example3_probBound_ge : (0.9999 : ℝ) ≤ example3Certificate.probBound := by
  rw [FiniteMemoryLDBSMCertificate.probBound_eq]
  have hexp : 8 * example3Certificate.ηS * example3Certificate.εS / example3Certificate.MS ^ 2 =
      (-10 : ℝ) := by
    simp only [example3Certificate]
    norm_num
  rw [hexp]
  linarith [exp_neg_ten_le]

/-- End-to-end instantiation of Theorem 1 (`ldbsm_soundness`) on Example 1–3: for every initial
state `x₀ ∈ [2, 3]`, the 1D random walk `𝒮^rw` satisfies `G F (x ≤ 0)` with probability at least
`0.9999`. -/
theorem example3_soundness_guarantee :
    ∀ x₀ ∈ randomWalkSDS.init,
      ENNReal.ofReal 0.9999 ≤ randomWalkSDS.pathMeasure (fun _ ↦ ()) x₀ randomWalkTargetSpec := by
  have hp : (0.9999 : ℝ) ≤
      1 - Real.exp (8 * example3Certificate.ηS * example3Certificate.εS /
        example3Certificate.MS ^ 2) := by
    simpa [FiniteMemoryLDBSMCertificate.probBound_eq] using example3_probBound_ge
  obtain ⟨_, _, hbound⟩ := ldbsm_soundness randomWalkSDS measurable_const gfTargetLDBA
    targetLabeling randomWalkTargetSpec gfTargetLDBA_acceptsSpec example3Certificate hp
  exact fun x₀ hx₀ ↦ (hbound x₀ hx₀).1.trans (hbound x₀ hx₀).2

end Example3

/-! ## Section 5 (`𝒮^rw_c`) and Concrete Instantiation of Theorem 2 (`thm:alg:soundness`) -/

section ControlledRandomWalk

private theorem totalDegree_affine_le_one (a b : ℝ) :
    (MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X (0 : Fin 1)).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · simp
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp

/-- Active dynamics branch `x ≤ 100 ↦ x + u + w` of the controlled random walk `𝒮^rw_c`. -/
def controlledRWActiveBranch : PolyBranch 1 1 1 where
  guards := [MvPolynomial.C 100 - MvPolynomial.X 0]
  dyn _ := MvPolynomial.X (Sum.inl 0) + MvPolynomial.X (Sum.inr (Sum.inl 0)) +
    MvPolynomial.X (Sum.inr (Sum.inr 0))

/-- Sink dynamics branch `x ≥ 100 ↦ x` of the controlled random walk `𝒮^rw_c`. -/
def controlledRWSinkBranch : PolyBranch 1 1 1 where
  guards := [MvPolynomial.X 0 - MvPolynomial.C 100]
  dyn _ := MvPolynomial.X (Sum.inl 0)

/-- **Section 5 (`sec:experiments`)**: Piecewise-polynomial representation of the controlled 1D
random walk `𝒮^rw_c` with disturbance space `[0, 1]` (uniform law), dynamics
`f_c(x, u, w) = x` if `x > 100` else `x + u + w`, and initial set `[2, 3]`. -/
def controlledRWPolySDS : PolySDS 1 1 1 (Set.Icc (0 : ℝ) 1) where
  sds := {
    d := uniformIccMeasure 0 1
    isProb := isProbabilityMeasure_uniformIccMeasure (by norm_num)
    f x u w := if 100 < x 0 then x else fun _ ↦ x 0 + u 0 + (w : ℝ)
    measurable_f := by
      have hx0 : Measurable (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × Set.Icc (0 : ℝ) 1 ↦ p.1 0) :=
        (measurable_pi_apply 0).comp measurable_fst
      have hu0 : Measurable (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × Set.Icc (0 : ℝ) 1 ↦ p.2.1 0) :=
        (measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)
      have hw : Measurable (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × Set.Icc (0 : ℝ) 1 ↦ (p.2.2 : ℝ)) :=
        measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)
      refine Measurable.ite (measurableSet_lt measurable_const hx0) measurable_fst ?_
      exact measurable_pi_iff.2 fun _ ↦ (hx0.add hu0).add hw
    init := {x : Fin 1 → ℝ | 2 ≤ x 0 ∧ x 0 ≤ 3}
    measurableSet_init :=
      (measurableSet_le measurable_const (measurable_pi_apply 0)).inter
        (measurableSet_le (measurable_pi_apply 0) measurable_const)
  }
  wVal w _ := (w : ℝ)
  measurable_wVal := measurable_pi_iff.2 fun _ ↦ measurable_subtype_coe
  distPolys := [MvPolynomial.X 0, 1 - MvPolynomial.X 0]
  distPolys_sound := by
    intro w g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · simpa using w.2.1
    · simp only [map_sub, map_one, MvPolynomial.eval_X]
      linarith [w.2.2]
  initPolys := [MvPolynomial.X 0 - MvPolynomial.C 2, MvPolynomial.C 3 - MvPolynomial.X 0]
  initPolys_sound := by
    intro x hx g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
      linarith [hx.1]
    · simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
      linarith [hx.2]
  branches := [controlledRWActiveBranch, controlledRWSinkBranch]
  branches_cover := by
    intro x
    by_cases hx : 100 < x 0
    · refine ⟨controlledRWSinkBranch, by simp, ?_, ?_⟩
      · intro g hg
        simp only [controlledRWSinkBranch, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl
        simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
        linarith
      · intro u w
        ext i
        fin_cases i
        simp [controlledRWSinkBranch, PolyBranch.evalDyn_apply, hx]
    · refine ⟨controlledRWActiveBranch, by simp, ?_, ?_⟩
      · intro g hg
        simp only [controlledRWActiveBranch, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl
        simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
        linarith
      · intro u w
        ext i
        fin_cases i
        simp [controlledRWActiveBranch, PolyBranch.evalDyn_apply, hx]

/-- Polynomial atomic labeling for `a := (x₀ ≤ 0)` on `Fin 1 → ℝ`. -/
def targetPolyLabeling : PolyAtomicLabeling 1 Unit where
  poly _ := -MvPolynomial.X 0

/-- Specification `G F (x₀ ≤ 0)` for the controlled random walk `𝒮^rw_c`. -/
def controlledRWSpec : Spec (Fin 1 → ℝ) :=
  buchi {x : Fin 1 → ℝ | x 0 ≤ 0}

theorem gfTargetLDBA_acceptsSpec_controlledRW :
    gfTargetLDBA.AcceptsSpec targetPolyLabeling.toAtomicLabeling controlledRWSpec := by
  rw [LDBA.acceptsSpec_iff]
  intro xs
  have hmem : ∀ i : ℕ, Unit.unit ∈ targetPolyLabeling.toAtomicLabeling.label (xs i) ↔
      xs i 0 ≤ 0 := by
    intro i
    rw [AtomicLabeling.mem_label_iff, PolyAtomicLabeling.toAtomicLabeling_expr]
    simp only [targetPolyLabeling, map_neg, MvPolynomial.eval_X]
    constructor <;> intro h <;> linarith
  constructor
  · intro hbuchi
    rw [controlledRWSpec, mem_buchi_iff, Filter.frequently_atTop] at hbuchi
    let ss : Cslib.ωSequence (Fin 2) := ⟨fun k ↦
      match k with
      | 0 => 0
      | m + 1 => if xs m 0 ≤ 0 then 1 else 0⟩
    refine ⟨ss, ⟨?_, ?_⟩, ?_⟩
    · change ss 0 ∈ ({0} : Set (Fin 2))
      simp [ss]
    · intro i
      simp only [AtomicLabeling.word_apply]
      change (Unit.unit ∈ targetPolyLabeling.toAtomicLabeling.label (xs i) ∧ ss (i + 1) = 1) ∨
        (Unit.unit ∉ targetPolyLabeling.toAtomicLabeling.label (xs i) ∧ ss (i + 1) = 0)
      by_cases hx : xs i 0 ≤ 0
      · exact Or.inl ⟨(hmem i).2 hx, by simp [ss, hx]⟩
      · exact Or.inr ⟨fun hm ↦ hx ((hmem i).1 hm), by simp [ss, hx]⟩
    · rw [Filter.frequently_atTop]
      intro N
      obtain ⟨m, hm, hxm⟩ := hbuchi N
      have hxm' : xs m 0 ≤ 0 := hxm
      refine ⟨m + 1, by omega, ?_⟩
      change ss (m + 1) ∈ ({1} : Set (Fin 2))
      simp [ss, hxm']
  · rintro ⟨ss, hrun, hfreq⟩
    rw [controlledRWSpec, mem_buchi_iff, Filter.frequently_atTop]
    intro N
    obtain ⟨k, hk, hqk⟩ := Filter.frequently_atTop.1 hfreq (N + 1)
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have htr := hrun.trans m
    simp only [AtomicLabeling.word_apply] at htr
    change (Unit.unit ∈ targetPolyLabeling.toAtomicLabeling.label (xs m) ∧ ss (m + 1) = 1) ∨
      (Unit.unit ∉ targetPolyLabeling.toAtomicLabeling.label (xs m) ∧ ss (m + 1) = 0) at htr
    have hq1 : ss (m + 1) = 1 := hqk
    rcases htr with ⟨hm, _⟩ | ⟨_, h0'⟩
    · exact ⟨m, by omega, (hmem m).1 hm⟩
    · exfalso; rw [hq1] at h0'; exact one_ne_zero h0'

/-- Degree-1 polynomial certificate template for `𝒮^rw_c` (`d = 1`, `nI = 1`):
`V^safe = -9 + (5/16) x`, `V^live(·, q₀) = 150 + x`, `V^live(·, q₁) = 50 - (1/100) x`,
`I_{q₀} = {50 + x ≥ 0}`, `I_{q₁} = {1 - x ≥ 0}`, and constants
`η^S = -8, ε^S = 5/32, M^S = 1, β^S = 0, ε^L = 1/2, M^L = 200`. -/
def controlledRWTemplate : PolyTemplate 1 1 1 (Fin 2) where
  VsafePoly _ := MvPolynomial.C (-9 : ℝ) + MvPolynomial.C (5 / 16 : ℝ) * MvPolynomial.X 0
  VsafePoly_deg _ := totalDegree_affine_le_one (-9) (5 / 16)
  VlivePoly q :=
    if q = 0 then MvPolynomial.C (150 : ℝ) + MvPolynomial.C 1 * MvPolynomial.X 0
    else MvPolynomial.C (50 : ℝ) + MvPolynomial.C (-1 / 100 : ℝ) * MvPolynomial.X 0
  VlivePoly_deg q := by
    split_ifs <;> exact totalDegree_affine_le_one _ _
  invPolys q _ :=
    if q = 0 then MvPolynomial.C (50 : ℝ) + MvPolynomial.C 1 * MvPolynomial.X 0
    else MvPolynomial.C (1 : ℝ) + MvPolynomial.C (-1 : ℝ) * MvPolynomial.X 0
  invPolys_deg q _ := by
    split_ifs <;> exact totalDegree_affine_le_one _ _
  ηS := -8
  εS := 5 / 32
  MS := 1
  βS := 0
  εL := 1 / 2
  ML := 200
  ηS_nonpos := by norm_num
  εS_pos := by norm_num
  MS_pos := by norm_num
  εL_pos := by norm_num
  ML_pos := by norm_num

/-- Memoryless polynomial controller `π(x) = -1` (lying inside Section 5's input box `[-2, 2]`). -/
def controlledRWCtrlPoly : Fin 1 → MvPolynomial (Fin 1) ℝ :=
  fun _ ↦ MvPolynomial.C (-1 : ℝ)

theorem controlledRWCtrlPoly_deg (j : Fin 1) : (controlledRWCtrlPoly j).totalDegree ≤ 1 := by
  simp only [controlledRWCtrlPoly, MvPolynomial.totalDegree_C]
  omega

theorem controlledRWCtrlPoly_mem_inputBox (x : Fin 1 → ℝ) :
    MvPolynomial.eval x (controlledRWCtrlPoly 0) ∈ Set.Icc (-2 : ℝ) 2 := by
  simp only [controlledRWCtrlPoly, MvPolynomial.eval_C, Set.mem_Icc]
  norm_num

private theorem controlledRW_moments (D : ℕ) :
    HasFiniteMoments controlledRWPolySDS.sds.d controlledRWPolySDS.wVal D := by
  have _ : IsProbabilityMeasure controlledRWPolySDS.sds.d := controlledRWPolySDS.sds.isProb
  refine hasFiniteMoments_of_bounded controlledRWPolySDS.measurable_wVal (R := 1) ?_ D
  intro w _
  change |(w : ℝ)| ≤ 1
  rw [abs_le]
  exact ⟨by linarith [w.2.1], w.2.2⟩

private theorem eval_controlledRW_projectExpected (a b : ℝ) (x : Fin 1 → ℝ) :
    MvPolynomial.eval x (projectExpectedPoly controlledRWPolySDS.sds.d controlledRWPolySDS.wVal
      (composeNextPoly (MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X 0)
        controlledRWActiveBranch controlledRWCtrlPoly)) = a + b * (x 0 - 1 / 2) := by
  have _ : IsProbabilityMeasure controlledRWPolySDS.sds.d := controlledRWPolySDS.sds.isProb
  rw [← integral_mvPolynomial_eval_elim (controlledRW_moments _) x]
  have heq :
      (fun w : Set.Icc (0 : ℝ) 1 ↦ MvPolynomial.eval (Sum.elim x (controlledRWPolySDS.wVal w))
        (composeNextPoly (MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X 0)
          controlledRWActiveBranch controlledRWCtrlPoly)) =
      (fun w : Set.Icc (0 : ℝ) 1 ↦ (a + b * (x 0 - 1)) + b * (w : ℝ)) := by
    funext w
    rw [eval_composeNextPoly]
    simp only [controlledRWActiveBranch, controlledRWCtrlPoly, controlledRWPolySDS,
      PolyBranch.evalDyn_apply, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Sum.elim_inl, Sum.elim_inr]
    ring
  rw [heq]
  change ∫ w : Set.Icc (0 : ℝ) 1, ((a + b * (x 0 - 1)) + b * (w : ℝ)) ∂uniformIccMeasure 0 1 = _
  rw [integral_affine_val_uniformIccMeasure (by norm_num)]
  ring

private theorem eval_controlledRW_composeNext (a b : ℝ) (v : Fin 1 ⊕ Fin 1 → ℝ) :
    MvPolynomial.eval v (composeNextPoly (MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X 0)
      controlledRWActiveBranch controlledRWCtrlPoly) =
      a + b * (v (Sum.inl 0) - 1 + v (Sum.inr 0)) := by
  have hv : v = Sum.elim (fun i ↦ v (Sum.inl i)) (fun j ↦ v (Sum.inr j)) := by
    funext k; cases k <;> rfl
  rw [hv, eval_composeNextPoly]
  simp only [controlledRWActiveBranch, controlledRWCtrlPoly, PolyBranch.evalDyn_apply,
    map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr]
  ring

private def mkFarkas {σ : Type*} (hyps : List (MvPolynomial σ ℝ)) (concl : MvPolynomial σ ℝ)
    (c0 : ℝ) (hc0 : 0 ≤ c0) (coeffs : List ℝ) (hlen : coeffs.length = hyps.length)
    (hnn : ∀ c ∈ coeffs, 0 ≤ c)
    (hid : ∀ v : σ → ℝ, MvPolynomial.eval v concl =
      MvPolynomial.eval v (MvPolynomial.C c0 + (List.zipWith (fun c g ↦ MvPolynomial.C c * g)
        coeffs hyps).sum)) :
    PutinarEntailmentCert hyps concl :=
  FarkasEntailmentCert.toPutinar {
    c0 := c0
    c0_nonneg := hc0
    coeffs := coeffs
    coeffs_length := hlen
    coeffs_nonneg := hnn
    identity := MvPolynomial.funext hid
  }

private def controlledRWCellPos (q : Fin 2) :
    CertifiedTransitionCell controlledRWPolySDS gfTargetLDBA targetPolyLabeling
      controlledRWTemplate
      (PolyControllerTemplate.ofMemoryless controlledRWCtrlPoly controlledRWCtrlPoly_deg) q where
  branch := controlledRWActiveBranch
  branch_mem := by simp [controlledRWPolySDS]
  letter := ∅
  nextState := 0
  valid_tr := Or.inr ⟨Set.notMem_empty (), rfl⟩
  cellGuards := []
  strictGuards := [MvPolynomial.X 0]
  cellGuards_label := by
    intro x _ hs
    have hx : 0 < x 0 := by simpa using hs (MvPolynomial.X 0) (by simp)
    ext u; cases u
    rw [AtomicLabeling.mem_label_iff, PolyAtomicLabeling.toAtomicLabeling_expr]
    simp only [targetPolyLabeling, map_neg, MvPolynomial.eval_X, Set.mem_empty_iff_false, iff_false]
    linarith
  moments_safe := controlledRW_moments _
  moments_live := controlledRW_moments _
  cert_inv := fun _ ↦
    mkFarkas _ _ 49 (by norm_num) [0, 0, 0, 1, 1, 0]
      (by simp [PolyTemplate.invPolyList_eq, controlledRWActiveBranch, controlledRWPolySDS])
      (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc;
          rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (fun v ↦ by
        rw [PolyTemplate.invPolyList_eq, PolyControllerTemplate.ofMemoryless_ctrlPoly]
        dsimp only [controlledRWTemplate]
        simp only [↓reduceIte]
        rw [eval_controlledRW_composeNext]
        simp only [controlledRWActiveBranch, controlledRWPolySDS, List.ofFn_succ, List.ofFn_zero,
          List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.zipWith_cons_cons,
          List.zipWith_nil_left, List.sum_cons, List.sum_nil, eval_liftStatePoly, eval_liftDistPoly,
          map_add, map_mul, map_zero, MvPolynomial.eval_C, MvPolynomial.eval_X, Function.comp_def]
        ring)
  cert_safe_dec :=
    mkFarkas _ _ 0 (by norm_num) [0, 0, 0, 0]
      (by simp [PolyTemplate.invPolyList_eq, controlledRWActiveBranch])
      (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc;
          rcases hc with rfl | rfl | rfl | rfl <;> norm_num)
      (fun x ↦ by
        rw [PolyTemplate.invPolyList_eq, PolyControllerTemplate.ofMemoryless_ctrlPoly]
        dsimp only [controlledRWTemplate]
        rw [map_sub, map_sub, eval_controlledRW_projectExpected]
        simp only [controlledRWActiveBranch, List.ofFn_succ, List.ofFn_zero, List.cons_append,
          List.nil_append, List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons,
          List.sum_nil, map_add, map_mul, map_zero, MvPolynomial.eval_C, MvPolynomial.eval_X]
        ring)
  cert_safe_diff_lo :=
    mkFarkas _ _ 0 (by norm_num) [0, 0, 0, 0, 0, 5 / 16]
      (by simp [PolyTemplate.invPolyList_eq, controlledRWActiveBranch, controlledRWPolySDS])
      (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc;
          rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (fun v ↦ by
        rw [PolyTemplate.invPolyList_eq, PolyControllerTemplate.ofMemoryless_ctrlPoly]
        dsimp only [controlledRWTemplate]
        rw [map_sub, map_sub, eval_controlledRW_composeNext]
        simp only [controlledRWActiveBranch, controlledRWPolySDS, List.ofFn_succ, List.ofFn_zero,
          List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.zipWith_cons_cons,
          List.zipWith_nil_left, List.sum_cons, List.sum_nil, eval_liftStatePoly, eval_liftDistPoly,
          map_add, map_mul, map_sub, map_one, map_zero, MvPolynomial.eval_C, MvPolynomial.eval_X,
          Function.comp_def]
        ring)
  cert_safe_diff_hi :=
    mkFarkas _ _ (11 / 16) (by norm_num) [0, 0, 0, 0, 5 / 16, 0]
      (by simp [PolyTemplate.invPolyList_eq, controlledRWActiveBranch, controlledRWPolySDS])
      (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc;
          rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (fun v ↦ by
        rw [PolyTemplate.invPolyList_eq, PolyControllerTemplate.ofMemoryless_ctrlPoly]
        dsimp only [controlledRWTemplate]
        rw [map_sub, map_sub, eval_controlledRW_composeNext]
        simp only [controlledRWActiveBranch, controlledRWPolySDS, List.ofFn_succ, List.ofFn_zero,
          List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.zipWith_cons_cons,
          List.zipWith_nil_left, List.sum_cons, List.sum_nil, eval_liftStatePoly, eval_liftDistPoly,
          map_add, map_mul, map_zero, MvPolynomial.eval_C, MvPolynomial.eval_X, Function.comp_def]
        ring)
  cert_live_nonacc := fun hna ↦ by
    have hq0 : q = 0 := by
      fin_cases q
      · rfl
      · exact absurd (Set.mem_singleton (1 : Fin 2)) hna
    subst hq0
    exact mkFarkas _ _ 0 (by norm_num) [0, 0, 0, 0]
      (by simp [PolyTemplate.invPolyList_eq, controlledRWActiveBranch])
      (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc;
          rcases hc with rfl | rfl | rfl | rfl <;> norm_num)
      (fun x ↦ by
        rw [PolyTemplate.invPolyList_eq, PolyControllerTemplate.ofMemoryless_ctrlPoly]
        dsimp only [controlledRWTemplate]
        simp only [↓reduceIte]
        rw [map_sub, map_sub, eval_controlledRW_projectExpected]
        simp only [controlledRWActiveBranch, List.ofFn_succ, List.ofFn_zero, List.cons_append,
          List.nil_append, List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons,
          List.sum_nil, map_add, map_mul, map_zero, MvPolynomial.eval_C, MvPolynomial.eval_X]
        ring)
  cert_live_acc := fun ha ↦ by
    have hq1 : q = 1 := ha
    subst hq1
    exact mkFarkas _ _ (9949 / 100) (by norm_num) [101 / 100, 0, 0, 0]
      (by simp [PolyTemplate.invPolyList_eq, controlledRWActiveBranch])
      (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc;
          rcases hc with rfl | rfl | rfl | rfl <;> norm_num)
      (fun x ↦ by
        rw [PolyTemplate.invPolyList_eq, PolyControllerTemplate.ofMemoryless_ctrlPoly]
        dsimp only [controlledRWTemplate]
        simp only [one_ne_zero, ↓reduceIte]
        rw [map_sub, map_add, eval_controlledRW_projectExpected]
        simp only [controlledRWActiveBranch, List.ofFn_succ,
          List.ofFn_zero, List.cons_append, List.nil_append, List.zipWith_cons_cons,
          List.zipWith_nil_left, List.sum_cons, List.sum_nil, map_add, map_mul, map_zero,
          MvPolynomial.eval_C, MvPolynomial.eval_X]
        ring)

private def controlledRWCellNonpos (q : Fin 2) :
    CertifiedTransitionCell controlledRWPolySDS gfTargetLDBA targetPolyLabeling
      controlledRWTemplate
      (PolyControllerTemplate.ofMemoryless controlledRWCtrlPoly controlledRWCtrlPoly_deg) q where
  branch := controlledRWActiveBranch
  branch_mem := by simp [controlledRWPolySDS]
  letter := {()}
  nextState := 1
  valid_tr := Or.inl ⟨Set.mem_singleton (), rfl⟩
  cellGuards := [-MvPolynomial.X 0]
  strictGuards := []
  cellGuards_label := by
    intro x hc _
    have hx : x 0 ≤ 0 := by
      have h := hc (-MvPolynomial.X 0) (by simp)
      simp only [map_neg, MvPolynomial.eval_X] at h
      linarith
    ext u; cases u
    rw [AtomicLabeling.mem_label_iff, PolyAtomicLabeling.toAtomicLabeling_expr]
    simp only [targetPolyLabeling, map_neg, MvPolynomial.eval_X, Set.mem_singleton_iff, iff_true]
    linarith
  moments_safe := controlledRW_moments _
  moments_live := controlledRW_moments _
  cert_inv := fun _ ↦
    mkFarkas _ _ 1 (by norm_num) [0, 0, 0, 1, 0, 1]
      (by simp [PolyTemplate.invPolyList_eq, controlledRWActiveBranch, controlledRWPolySDS])
      (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc;
          rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (fun v ↦ by
        rw [PolyTemplate.invPolyList_eq, PolyControllerTemplate.ofMemoryless_ctrlPoly]
        dsimp only [controlledRWTemplate]
        simp only [one_ne_zero, ↓reduceIte]
        rw [eval_controlledRW_composeNext]
        simp only [controlledRWActiveBranch, controlledRWPolySDS, List.ofFn_succ, List.ofFn_zero,
          List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.zipWith_cons_cons,
          List.zipWith_nil_left, List.sum_cons, List.sum_nil, eval_liftStatePoly, eval_liftDistPoly,
          map_add, map_mul, map_sub, map_neg, map_one, map_zero, MvPolynomial.eval_C,
          MvPolynomial.eval_X, Function.comp_def]
        ring)
  cert_safe_dec :=
    mkFarkas _ _ 0 (by norm_num) [0, 0, 0, 0]
      (by simp [PolyTemplate.invPolyList_eq, controlledRWActiveBranch])
      (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc;
          rcases hc with rfl | rfl | rfl | rfl <;> norm_num)
      (fun x ↦ by
        rw [PolyTemplate.invPolyList_eq, PolyControllerTemplate.ofMemoryless_ctrlPoly]
        dsimp only [controlledRWTemplate]
        rw [map_sub, map_sub, eval_controlledRW_projectExpected]
        simp only [controlledRWActiveBranch, List.ofFn_succ, List.ofFn_zero, List.cons_append,
          List.nil_append, List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons,
          List.sum_nil, map_add, map_mul, map_zero, MvPolynomial.eval_C, MvPolynomial.eval_X]
        ring)
  cert_safe_diff_lo :=
    mkFarkas _ _ 0 (by norm_num) [0, 0, 0, 0, 0, 5 / 16]
      (by simp [PolyTemplate.invPolyList_eq, controlledRWActiveBranch, controlledRWPolySDS])
      (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc;
          rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (fun v ↦ by
        rw [PolyTemplate.invPolyList_eq, PolyControllerTemplate.ofMemoryless_ctrlPoly]
        dsimp only [controlledRWTemplate]
        rw [map_sub, map_sub, eval_controlledRW_composeNext]
        simp only [controlledRWActiveBranch, controlledRWPolySDS, List.ofFn_succ, List.ofFn_zero,
          List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.zipWith_cons_cons,
          List.zipWith_nil_left, List.sum_cons, List.sum_nil, eval_liftStatePoly, eval_liftDistPoly,
          map_add, map_mul, map_sub, map_one, map_zero, MvPolynomial.eval_C, MvPolynomial.eval_X,
          Function.comp_def]
        ring)
  cert_safe_diff_hi :=
    mkFarkas _ _ (11 / 16) (by norm_num) [0, 0, 0, 0, 5 / 16, 0]
      (by simp [PolyTemplate.invPolyList_eq, controlledRWActiveBranch, controlledRWPolySDS])
      (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc;
          rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (fun v ↦ by
        rw [PolyTemplate.invPolyList_eq, PolyControllerTemplate.ofMemoryless_ctrlPoly]
        dsimp only [controlledRWTemplate]
        rw [map_sub, map_sub, eval_controlledRW_composeNext]
        simp only [controlledRWActiveBranch, controlledRWPolySDS, List.ofFn_succ, List.ofFn_zero,
          List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.zipWith_cons_cons,
          List.zipWith_nil_left, List.sum_cons, List.sum_nil, eval_liftStatePoly, eval_liftDistPoly,
          map_add, map_mul, map_zero, MvPolynomial.eval_C, MvPolynomial.eval_X, Function.comp_def]
        ring)
  cert_live_nonacc := fun hna ↦ by
    have hq0 : q = 0 := by
      fin_cases q
      · rfl
      · exact absurd (Set.mem_singleton (1 : Fin 2)) hna
    subst hq0
    exact mkFarkas _ _ (9799 / 200) (by norm_num) [101 / 100, 0, 0, 0]
      (by simp [PolyTemplate.invPolyList_eq, controlledRWActiveBranch])
      (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc;
          rcases hc with rfl | rfl | rfl | rfl <;> norm_num)
      (fun x ↦ by
        rw [PolyTemplate.invPolyList_eq, PolyControllerTemplate.ofMemoryless_ctrlPoly]
        dsimp only [controlledRWTemplate]
        simp only [one_ne_zero, ↓reduceIte]
        rw [map_sub, map_sub, eval_controlledRW_projectExpected]
        simp only [controlledRWActiveBranch, List.ofFn_succ, List.ofFn_zero,
          List.cons_append, List.nil_append, List.zipWith_cons_cons, List.zipWith_nil_left,
          List.sum_cons, List.sum_nil, map_add, map_mul, map_zero, MvPolynomial.eval_C,
          MvPolynomial.eval_X]
        ring)
  cert_live_acc := fun ha ↦ by
    have hq1 : q = 1 := ha
    subst hq1
    exact mkFarkas _ _ (39999 / 200) (by norm_num) [0, 0, 0, 0]
      (by simp [PolyTemplate.invPolyList_eq, controlledRWActiveBranch])
      (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc;
          rcases hc with rfl | rfl | rfl | rfl <;> norm_num)
      (fun x ↦ by
        rw [PolyTemplate.invPolyList_eq, PolyControllerTemplate.ofMemoryless_ctrlPoly]
        dsimp only [controlledRWTemplate]
        simp only [one_ne_zero, ↓reduceIte]
        rw [map_sub, map_add, eval_controlledRW_projectExpected]
        simp only [controlledRWActiveBranch, List.ofFn_succ, List.ofFn_zero, List.cons_append,
          List.nil_append, List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons,
          List.sum_nil, map_add, map_mul, map_zero, MvPolynomial.eval_C, MvPolynomial.eval_X]
        ring)

/-- Complete Putinar/Farkas-certified `PolyQEntSolution` for the controlled random walk `𝒮^rw_c`
and specification `G F (x ≤ 0)`. -/
def controlledRWSolution :
    PolyQEntSolution controlledRWPolySDS gfTargetLDBA targetPolyLabeling controlledRWTemplate
      (PolyControllerTemplate.ofMemoryless controlledRWCtrlPoly controlledRWCtrlPoly_deg) where
  cert_init_inv := fun _ ↦
    mkFarkas _ _ 52 (by norm_num) [1, 0]
      (by simp [controlledRWPolySDS])
      (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc;
          rcases hc with rfl | rfl <;> norm_num)
      (fun x ↦ by
        simp only [controlledRWPolySDS, controlledRWTemplate, gfTargetLDBA, ↓reduceIte,
          List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil,
          map_add, map_mul, map_sub, map_zero, MvPolynomial.eval_C, MvPolynomial.eval_X]
        ring)
  cert_init_safe :=
    mkFarkas _ _ (1 / 16) (by norm_num) [0, 5 / 16]
      (by simp [controlledRWPolySDS])
      (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc;
          rcases hc with rfl | rfl <;> norm_num)
      (fun x ↦ by
        simp only [controlledRWPolySDS, controlledRWTemplate, gfTargetLDBA,
          List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil,
          map_add, map_mul, map_sub, map_zero, MvPolynomial.eval_C, MvPolynomial.eval_X]
        ring)
  cert_reject_safe := fun q hq ↦ by
    rw [gfTargetLDBA_rejectStates_empty] at hq
    exact False.elim hq
  cert_live_nonneg := fun q ↦
    match q with
    | ⟨0, _⟩ =>
      mkFarkas _ _ 100 (by norm_num) [1]
        (by simp [PolyTemplate.invPolyList_eq])
        (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc;
            subst hc; norm_num)
        (fun x ↦ by
          rw [PolyTemplate.invPolyList_eq]
          have h0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
          simp only [controlledRWTemplate, h0, ↓reduceIte, List.ofFn_succ, List.ofFn_zero,
            List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil,
            map_add, map_mul, map_zero, MvPolynomial.eval_C, MvPolynomial.eval_X]
          ring)
    | ⟨1, _⟩ =>
      mkFarkas _ _ (4999 / 100) (by norm_num) [1 / 100]
        (by simp [PolyTemplate.invPolyList_eq])
        (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc;
            subst hc; norm_num)
        (fun x ↦ by
          rw [PolyTemplate.invPolyList_eq]
          have h1 : (⟨1, by decide⟩ : Fin 2) ≠ 0 := by decide
          simp only [controlledRWTemplate, h1, ↓reduceIte, List.ofFn_succ, List.ofFn_zero,
            List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil,
            map_add, map_mul, map_zero, MvPolynomial.eval_C, MvPolynomial.eval_X]
          ring)
  cells q := [controlledRWCellPos q, controlledRWCellNonpos q]
  cells_cover := by
    intro q _ x _ hVs
    have hx_le100 : x 0 ≤ 100 := by
      rw [PolyTemplate.evalVsafe_apply] at hVs
      simp only [controlledRWTemplate, map_add, map_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_X] at hVs
      linarith
    have hnotgt : ¬ (100 < x 0) := not_lt.2 hx_le100
    have hdyn : ∀ w : Set.Icc (0 : ℝ) 1,
        controlledRWPolySDS.sds.f x
          ((PolyControllerTemplate.ofMemoryless controlledRWCtrlPoly controlledRWCtrlPoly_deg).eval
            (x, q)) w =
        controlledRWActiveBranch.evalDyn x
          ((PolyControllerTemplate.ofMemoryless controlledRWCtrlPoly controlledRWCtrlPoly_deg).eval
            (x, q)) (controlledRWPolySDS.wVal w) := by
      intro w
      ext i; fin_cases i
      simp [controlledRWPolySDS, controlledRWActiveBranch, PolyBranch.evalDyn_apply, hnotgt]
    by_cases hx0 : 0 < x 0
    · refine ⟨controlledRWCellPos q, by simp, ?_, ?_, ?_, hdyn⟩
      · intro g hg
        simp only [controlledRWCellPos, controlledRWActiveBranch, List.mem_cons,
          List.not_mem_nil, or_false] at hg
        rcases hg with rfl
        simp only [map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
        linarith
      · intro h hh; simp [controlledRWCellPos] at hh
      · intro s hs
        simp only [controlledRWCellPos, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl
        simpa using hx0
    · refine ⟨controlledRWCellNonpos q, by simp, ?_, ?_, ?_, hdyn⟩
      · intro g hg
        simp only [controlledRWCellNonpos, controlledRWActiveBranch, List.mem_cons,
          List.not_mem_nil, or_false] at hg
        rcases hg with rfl
        simp only [map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
        linarith
      · intro h hh
        simp only [controlledRWCellNonpos, List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl
        simp only [map_neg, MvPolynomial.eval_X]
        linarith
      · intro s hs; simp [controlledRWCellNonpos] at hs

theorem controlledRWTemplate_probBound_ge : (0.9999 : ℝ) ≤ controlledRWTemplate.probBound := by
  rw [PolyTemplate.probBound_eq]
  have hexp : 8 * controlledRWTemplate.ηS * controlledRWTemplate.εS /
      controlledRWTemplate.MS ^ 2 = (-10 : ℝ) := by
    simp only [controlledRWTemplate]
    norm_num
  rw [hexp]
  linarith [exp_neg_ten_le]

/-- Joint non-vacuity witness for **Theorem 2, Part 1 (`verification_algorithm_soundness`)**:
instantiates the Putinar-certified verification soundness theorem on `𝒮^rw_c` with controller
`π(x) = -1` and specification `G F (x ≤ 0)`, certifying probability `≥ 0.9999`. -/
theorem controlledRW_verification_witness :
    let π : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x j ↦ MvPolynomial.eval x (controlledRWCtrlPoly j)
    Nonempty (LDBSMCertificate controlledRWPolySDS.sds π gfTargetLDBA
      targetPolyLabeling.toAtomicLabeling) ∧
    ∀ x₀ ∈ controlledRWPolySDS.sds.init,
      ENNReal.ofReal 0.9999 ≤ controlledRWPolySDS.sds.pathMeasure π x₀ controlledRWSpec :=
  verification_algorithm_soundness controlledRWPolySDS gfTargetLDBA targetPolyLabeling
    controlledRWSpec gfTargetLDBA_acceptsSpec_controlledRW controlledRWCtrlPoly
    controlledRWCtrlPoly_deg controlledRWTemplate controlledRWSolution
    controlledRWTemplate_probBound_ge

/-- Joint non-vacuity witness for **Theorem 2, Part 2 (`control_algorithm_soundness`)**:
instantiates the Putinar-certified control synthesis soundness theorem on `𝒮^rw_c` and
specification `G F (x ≤ 0)`, certifying probability `≥ 0.9999`. -/
theorem controlledRW_control_witness :
    let C := PolyControllerTemplate.ofMemoryless (Q := Fin 2) controlledRWCtrlPoly
      controlledRWCtrlPoly_deg
    Nonempty (FiniteMemoryLDBSMCertificate controlledRWPolySDS.sds C.eval gfTargetLDBA
      targetPolyLabeling.toAtomicLabeling) ∧
    ∃ πProd : ProductController controlledRWPolySDS.sds gfTargetLDBA
        targetPolyLabeling.toAtomicLabeling,
      πProd.sysCtrl = C.eval ∧
      ∀ x₀ ∈ controlledRWPolySDS.sds.init,
        ENNReal.ofReal 0.9999 ≤
          finiteMemoryPathMeasure controlledRWPolySDS.sds gfTargetLDBA
            targetPolyLabeling.toAtomicLabeling πProd x₀ controlledRWSpec :=
  control_algorithm_soundness controlledRWPolySDS gfTargetLDBA targetPolyLabeling
    controlledRWSpec gfTargetLDBA_acceptsSpec_controlledRW controlledRWTemplate
    (PolyControllerTemplate.ofMemoryless controlledRWCtrlPoly controlledRWCtrlPoly_deg)
    controlledRWSolution controlledRWTemplate_probBound_ge

end ControlledRandomWalk

end Papers.arxiv_2505_18833

end
