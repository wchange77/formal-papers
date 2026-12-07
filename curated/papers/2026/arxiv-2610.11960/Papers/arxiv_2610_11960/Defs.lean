module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathis Wetterwald, Ofer Shayevitz, Michèle
   Wigger, "Estimation with Quantized Parameter Side-Information", arXiv:2610.11960 (v1),
   https://arxiv.org/abs/2610.11960, DOI: https://doi.org/10.1109/ISIT62367.2026.11653704.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.ArbitrarilyVaryingChannel.CodingTools
public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Core Definitions: Parametric Families, Minimax Risk, Assumptions, and Type Regions

This module defines the two-terminal quantized parameter estimation problem, regularity assumptions,
empirical type classes, `ℓ₁`-type balls, type regions, and converse constants from
Mathis Wetterwald, Ofer Shayevitz, and Michèle Wigger,
"Estimation with Quantized Parameter Side-Information" (`arXiv:2610.11960v1`),
on canonical `Mathlib` and `PaperLib` carriers (`PMF`, `PMF.pi`, `InformationTheory.pmfL1Dist`,
`InformationTheory.empiricalCount`, `InformationTheory.empiricalType`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.11960».typeClass`, `Papers.«arxiv-2610.11960».typeProb`: type class `T(π)`
  and type probability `P_θ^⊗n(T(π))` for `n`-types `π : PMF (Fin m)`.
* `Papers.«arxiv-2610.11960».quadraticRisk`, `Papers.«arxiv-2610.11960».worstCaseRisk`,
  `Papers.«arxiv-2610.11960».minimaxRisk`: pointwise quadratic risk `E_{P_θ}[(θ - θ̂)²]`, worst-case
  risk over a bounded interval `J ⊆ ℝ`, and minimax risk `R_{n,k}^⋆`.
* `Papers.«arxiv-2610.11960».minProbOn`, `Papers.«arxiv-2610.11960».HasAssumption1`,
  `Papers.«arxiv-2610.11960».HasAssumption2`: interior minimum probability `p_{0,I}` and local
  upper and lower `ℓ₁`-Lipschitz regularity assumptions on `P : ℝ → PMF (Fin m)`.
* `Papers.«arxiv-2610.11960».nTypes`, `Papers.«arxiv-2610.11960».typeBall`,
  `Papers.«arxiv-2610.11960».typeRegion`: empirical `n`-type set `P_n`, `ℓ₁`-type ball `B_p(r)`,
  and union type region `R_I`.
* `Papers.«arxiv-2610.11960».cLemma1`, `Papers.«arxiv-2610.11960».pMin`,
  `Papers.«arxiv-2610.11960».cLower`: converse constants `C`, `P_min`, and `C_lower`.

## Source correspondence

* Section II, Eqs. (1)–(6) (`final_version.tex:124-178`): two-terminal helper/estimator setup,
  minimax quadratic risk `R_{n,k}^⋆`, and Assumptions 1 and 2.
* Section II, Eq. (8) (`final_version.tex:185-188`): converse constant `C_lower`.
* Section IV, Eqs. (37)–(41) (`final_version.tex:373-408`): `ℓ₁`-type balls `B_p(r)`, type region
  `R_I`, and converse probability constants `C`, `P_min`.
-/

public section

namespace Papers.arxiv_2610_11960

open InformationTheory PaperLib.InformationTheory

/-! ### Product PMF Helpers and Binary `ℓ₁` Identities -/

/-- Entrywise real probability of the i.i.d. product distribution `PMF.pi (fun _ : Fin n ↦ p)`. -/
theorem toReal_pmfPi_apply {m n : ℕ} (p : PMF (Fin m)) (x : Fin n → Fin m) :
    (PMF.pi (fun _ : Fin n ↦ p) x).toReal = ∏ t : Fin n, (p (x t)).toReal := by
  rw [PMF.pi_apply, ENNReal.toReal_prod]

/-- The i.i.d. product probability depends on `x` only through its empirical symbol counts:
`P^⊗n(x^n) = ∏_s P(s)^{N(s | x^n)}`. -/
theorem toReal_pmfPi_eq_prod_pow_empiricalCount {m n : ℕ} (p : PMF (Fin m)) (x : Fin n → Fin m) :
    (PMF.pi (fun _ : Fin n ↦ p) x).toReal = ∏ s : Fin m, (p s).toReal ^ empiricalCount x s := by
  rw [toReal_pmfPi_apply]
  have h := Finset.prod_fiberwise_of_maps_to
    (g := x) (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin m)))
    (fun t _ ↦ Finset.mem_univ (x t)) (fun t ↦ (p (x t)).toReal)
  rw [← h]
  refine Finset.prod_congr rfl (fun s _ ↦ ?_)
  have hcongr :
      ∏ t ∈ Finset.univ.filter (fun t : Fin n ↦ x t = s), (p (x t)).toReal =
      ∏ _t ∈ Finset.univ.filter (fun t : Fin n ↦ x t = s), (p s).toReal :=
    Finset.prod_congr rfl (fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2])
  rw [hcongr, Finset.prod_const, empiricalCount_def]

/-- The i.i.d. product distribution sums to `1` over all length-`n` sequences. -/
theorem sum_toReal_pmfPi_eq_one {m n : ℕ} (p : PMF (Fin m)) :
    ∑ x : Fin n → Fin m, (PMF.pi (fun _ : Fin n ↦ p) x).toReal = 1 :=
  PMF.sum_toReal_eq_one (PMF.pi (fun _ : Fin n ↦ p))

/-- Each entrywise coordinate difference is bounded above by `pmfL1Dist`. -/
theorem abs_sub_toReal_le_pmfL1Dist {m : ℕ} (p q : PMF (Fin m)) (x : Fin m) :
    |(p x).toReal - (q x).toReal| ≤ pmfL1Dist p q := by
  rw [pmfL1Dist_def]
  exact Finset.single_le_sum (fun y _ ↦ abs_nonneg ((p y).toReal - (q y).toReal))
    (Finset.mem_univ x)

/-- For binary PMFs `p, q : PMF (Fin 2)`, the coordinate differences have equal absolute value:
`|p(0) - q(0)| = |p(1) - q(1)|`. -/
theorem abs_sub_toReal_fin_two_zero_eq_one (p q : PMF (Fin 2)) :
    |(p 0).toReal - (q 0).toReal| = |(p 1).toReal - (q 1).toReal| := by
  have hp := PMF.sum_toReal_eq_one p
  have hq := PMF.sum_toReal_eq_one q
  rw [Fin.sum_univ_two] at hp hq
  have hneg : (p 0).toReal - (q 0).toReal = -((p 1).toReal - (q 1).toReal) := by linarith
  rw [hneg, abs_neg]

/-- For binary PMFs `p, q : PMF (Fin 2)`, `pmfL1Dist p q = 2 * |p(1) - q(1)|`. -/
theorem pmfL1Dist_fin_two_eq_two_mul_abs (p q : PMF (Fin 2)) :
    pmfL1Dist p q = 2 * |(p 1).toReal - (q 1).toReal| := by
  rw [pmfL1Dist_def, Fin.sum_univ_two, abs_sub_toReal_fin_two_zero_eq_one p q]
  ring

/-- Scaled empirical type equals the empirical count: `n * π_{x^n}(s) = N(s | x^n)`. -/
theorem mul_toReal_empiricalType_eq {m n : ℕ} [NeZero n] (x : Fin n → Fin m) (s : Fin m) :
    (n : ℝ) * (empiricalType x s).toReal = (empiricalCount x s : ℝ) := by
  rw [toReal_empiricalType_apply]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  exact mul_div_cancel₀ (empiricalCount x s : ℝ) hn

/-! ### Type Classes and Type Probabilities -/

/-- The type class `T(π)` consisting of all sequences `x : Fin n → Fin m` whose canonical
empirical type `InformationTheory.empiricalType x` equals `π`. -/
noncomputable def typeClass {m n : ℕ} [NeZero n] (π : PMF (Fin m)) : Finset (Fin n → Fin m) := by
  classical exact Finset.univ.filter (fun x : Fin n → Fin m ↦ empiricalType x = π)

@[simp, grind =]
theorem mem_typeClass_iff {m n : ℕ} [NeZero n] (π : PMF (Fin m)) (x : Fin n → Fin m) :
    x ∈ typeClass (n := n) π ↔ empiricalType x = π := by
  classical simp [typeClass]

/-- The probability `P_θ^⊗n(T(π))` assigned to the type class `T(π)` under `P_θ^⊗n`. -/
noncomputable def typeProb {m n : ℕ} [NeZero n] (P : ℝ → PMF (Fin m)) (θ : ℝ)
    (π : PMF (Fin m)) : ℝ :=
  ∑ x ∈ typeClass (n := n) π, (PMF.pi (fun _ : Fin n ↦ P θ) x).toReal

theorem typeProb_def {m n : ℕ} [NeZero n] (P : ℝ → PMF (Fin m)) (θ : ℝ) (π : PMF (Fin m)) :
    typeProb (n := n) P θ π =
      ∑ x ∈ typeClass (n := n) π, (PMF.pi (fun _ : Fin n ↦ P θ) x).toReal := by
  rfl

theorem typeProb_nonneg {m n : ℕ} [NeZero n] (P : ℝ → PMF (Fin m)) (θ : ℝ) (π : PMF (Fin m)) :
    0 ≤ typeProb (n := n) P θ π :=
  Finset.sum_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)

/-! ### Two-Terminal Quantized Helper and Estimator Minimax Risk -/

/-- The pointwise quadratic risk `E_{P_θ}[(θ - φ(g(θ), X^n))²]` of a `k`-level helper quantizer
`g : ℝ → Fin k` and estimator `φ : Fin k → (Fin n → Fin m) → ℝ` at parameter `θ`. -/
noncomputable def quadraticRisk {m n k : ℕ} (P : ℝ → PMF (Fin m)) (g : ℝ → Fin k)
    (φ : Fin k → (Fin n → Fin m) → ℝ) (θ : ℝ) : ℝ :=
  ∑ x : Fin n → Fin m, (PMF.pi (fun _ : Fin n ↦ P θ) x).toReal * (θ - φ (g θ) x) ^ 2

theorem quadraticRisk_def {m n k : ℕ} (P : ℝ → PMF (Fin m)) (g : ℝ → Fin k)
    (φ : Fin k → (Fin n → Fin m) → ℝ) (θ : ℝ) :
    quadraticRisk P g φ θ =
      ∑ x : Fin n → Fin m, (PMF.pi (fun _ : Fin n ↦ P θ) x).toReal * (θ - φ (g θ) x) ^ 2 := by
  rfl

theorem quadraticRisk_nonneg {m n k : ℕ} (P : ℝ → PMF (Fin m)) (g : ℝ → Fin k)
    (φ : Fin k → (Fin n → Fin m) → ℝ) (θ : ℝ) :
    0 ≤ quadraticRisk P g φ θ := by
  rw [quadraticRisk_def]
  exact Finset.sum_nonneg (fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))

/-- On any bounded parameter subset `J ⊆ [a, b]`, the quadratic risk of every helper-estimator
scheme `(g, φ)` is uniformly bounded above because `Fin k × (Fin n → Fin m)` is finite. -/
theorem bddAbove_quadraticRisk_image {m n k : ℕ} {J : Set ℝ} {a b : ℝ} (hJ : J ⊆ Set.Icc a b)
    (P : ℝ → PMF (Fin m)) (g : ℝ → Fin k) (φ : Fin k → (Fin n → Fin m) → ℝ) :
    BddAbove ((quadraticRisk P g φ) '' J) := by
  let M : ℝ := ∑ j : Fin k, ∑ x : Fin n → Fin m, |φ j x|
  have hM_nonneg : 0 ≤ M :=
    Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _))
  let C : ℝ := max |a| |b| + M
  refine ⟨C ^ 2, ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  have hθ_ab := hJ hθ
  have hθ_abs : |θ| ≤ max |a| |b| := by
    have h1 : -max |a| |b| ≤ θ := by
      have ha : -|a| ≤ a := neg_abs_le a
      have hm : |a| ≤ max |a| |b| := le_max_left _ _
      linarith [hθ_ab.1]
    have h2 : θ ≤ max |a| |b| := by
      have hb : b ≤ |b| := le_abs_self b
      have hm : |b| ≤ max |a| |b| := le_max_right _ _
      linarith [hθ_ab.2]
    exact abs_le.mpr ⟨h1, h2⟩
  have hφ_abs : ∀ x : Fin n → Fin m, |φ (g θ) x| ≤ M := fun x ↦ by
    have hinner : |φ (g θ) x| ≤ ∑ y : Fin n → Fin m, |φ (g θ) y| :=
      Finset.single_le_sum (f := fun y ↦ |φ (g θ) y|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x)
    have houter : ∑ y : Fin n → Fin m, |φ (g θ) y| ≤ M :=
      Finset.single_le_sum (f := fun j ↦ ∑ y : Fin n → Fin m, |φ j y|)
        (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)) (Finset.mem_univ (g θ))
    exact hinner.trans houter
  rw [quadraticRisk_def]
  calc
    ∑ x : Fin n → Fin m, (PMF.pi (fun _ : Fin n ↦ P θ) x).toReal * (θ - φ (g θ) x) ^ 2
        ≤ ∑ x : Fin n → Fin m, (PMF.pi (fun _ : Fin n ↦ P θ) x).toReal * C ^ 2 := by
      refine Finset.sum_le_sum (fun x _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
      have habs : |θ - φ (g θ) x| ≤ C := by
        calc
          |θ - φ (g θ) x| ≤ |θ| + |φ (g θ) x| := abs_sub θ (φ (g θ) x)
          _ ≤ max |a| |b| + M := add_le_add hθ_abs (hφ_abs x)
      have hC_nonneg : 0 ≤ C := by
        dsimp [C]; exact add_nonneg (le_trans (abs_nonneg a) (le_max_left _ _)) hM_nonneg
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg hC_nonneg])
    _ = (∑ x : Fin n → Fin m, (PMF.pi (fun _ : Fin n ↦ P θ) x).toReal) * C ^ 2 := by
      rw [← Finset.sum_mul]
    _ = C ^ 2 := by rw [sum_toReal_pmfPi_eq_one, one_mul]

/-- The worst-case quadratic risk `sup_{θ ∈ J} E_{P_θ}[(θ - φ(g(θ), X^n))²]` of a scheme
`(g, φ)` over a parameter interval `J ⊆ ℝ`. -/
noncomputable def worstCaseRisk {m n k : ℕ} (J : Set ℝ) (P : ℝ → PMF (Fin m)) (g : ℝ → Fin k)
    (φ : Fin k → (Fin n → Fin m) → ℝ) : ℝ :=
  sSup ((quadraticRisk P g φ) '' J)

theorem worstCaseRisk_def {m n k : ℕ} (J : Set ℝ) (P : ℝ → PMF (Fin m)) (g : ℝ → Fin k)
    (φ : Fin k → (Fin n → Fin m) → ℝ) :
    worstCaseRisk J P g φ = sSup ((quadraticRisk P g φ) '' J) := by
  rfl

theorem quadraticRisk_le_worstCaseRisk {m n k : ℕ} {J : Set ℝ} {a b : ℝ} (hJ : J ⊆ Set.Icc a b)
    (P : ℝ → PMF (Fin m)) (g : ℝ → Fin k) (φ : Fin k → (Fin n → Fin m) → ℝ)
    {θ : ℝ} (hθ : θ ∈ J) :
    quadraticRisk P g φ θ ≤ worstCaseRisk J P g φ :=
  le_csSup (bddAbove_quadraticRisk_image hJ P g φ) (Set.mem_image_of_mem _ hθ)

theorem worstCaseRisk_le_of_forall_le {m n k : ℕ} {J : Set ℝ} (hJ : J.Nonempty)
    {P : ℝ → PMF (Fin m)} {g : ℝ → Fin k} {φ : Fin k → (Fin n → Fin m) → ℝ}
    {B : ℝ} (hB : ∀ θ ∈ J, quadraticRisk P g φ θ ≤ B) :
    worstCaseRisk J P g φ ≤ B := by
  rw [worstCaseRisk_def]
  refine csSup_le (hJ.image (quadraticRisk P g φ)) ?_
  rintro _ ⟨θ, hθ, rfl⟩
  exact hB θ hθ

/-- The minimax quadratic risk `R_{n,k}^⋆ = inf_{g, φ} sup_{θ ∈ J} E_{P_θ}[(θ - φ(g(θ), X^n))²]`
over all `k`-level helper quantizers `g : ℝ → Fin k` and estimators
`φ : Fin k → (Fin n → Fin m) → ℝ`. -/
noncomputable def minimaxRisk {m : ℕ} (J : Set ℝ) (P : ℝ → PMF (Fin m)) (n k : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ (g : ℝ → Fin k) (φ : Fin k → (Fin n → Fin m) → ℝ), worstCaseRisk J P g φ = r}

theorem minimaxRisk_def {m : ℕ} (J : Set ℝ) (P : ℝ → PMF (Fin m)) (n k : ℕ) :
    minimaxRisk J P n k =
      sInf {r : ℝ | ∃ (g : ℝ → Fin k) (φ : Fin k → (Fin n → Fin m) → ℝ),
        worstCaseRisk J P g φ = r} := by
  rfl

theorem minimaxRisk_nonneg {m : ℕ} {J : Set ℝ} {a b : ℝ} (hJ_ne : J.Nonempty)
    (hJ_cc : J ⊆ Set.Icc a b) (P : ℝ → PMF (Fin m)) (n k : ℕ) :
    0 ≤ minimaxRisk J P n k := by
  rw [minimaxRisk_def]
  refine Real.sInf_nonneg ?_
  rintro r ⟨g, φ, rfl⟩
  rcases hJ_ne with ⟨θ, hθ⟩
  exact (quadraticRisk_nonneg P g φ θ).trans (quadraticRisk_le_worstCaseRisk hJ_cc P g φ hθ)

/-- Any helper-estimator scheme `(g, φ)` whose pointwise quadratic risk on `J` is uniformly bounded
by `B` witnesses `R_{n,k}^⋆ ≤ B`. -/
theorem minimaxRisk_le_of_scheme {m n k : ℕ} {J : Set ℝ} {a b : ℝ} (hJ_ne : J.Nonempty)
    (hJ_cc : J ⊆ Set.Icc a b) (P : ℝ → PMF (Fin m))
    (g : ℝ → Fin k) (φ : Fin k → (Fin n → Fin m) → ℝ)
    {B : ℝ} (hB : ∀ θ ∈ J, quadraticRisk P g φ θ ≤ B) :
    minimaxRisk J P n k ≤ B := by
  rw [minimaxRisk_def]
  have hwc : worstCaseRisk J P g φ ≤ B := worstCaseRisk_le_of_forall_le hJ_ne hB
  have hmem : worstCaseRisk J P g φ ∈
      {r : ℝ | ∃ (g' : ℝ → Fin k) (φ' : Fin k → (Fin n → Fin m) → ℝ),
        worstCaseRisk J P g' φ' = r} :=
    ⟨g, φ, rfl⟩
  have hlow : BddBelow
      {r : ℝ | ∃ (g' : ℝ → Fin k) (φ' : Fin k → (Fin n → Fin m) → ℝ),
        worstCaseRisk J P g' φ' = r} := by
    refine ⟨0, ?_⟩
    rintro r ⟨g', φ', rfl⟩
    rcases hJ_ne with ⟨θ, hθ⟩
    exact (quadraticRisk_nonneg P g' φ' θ).trans (quadraticRisk_le_worstCaseRisk hJ_cc P g' φ' hθ)
  exact (csInf_le hlow hmem).trans hwc

/-- Pointwise converse principle: if for every helper-estimator scheme `(g, φ)` there exists a
parameter `θ ∈ J` with quadratic risk at least `B`, then `B ≤ R_{n,k}^⋆`. -/
theorem le_minimaxRisk_of_forall_scheme {m n k : ℕ} {J : Set ℝ} {a b : ℝ} (hJ_cc : J ⊆ Set.Icc a b)
    (hk : 0 < k) (P : ℝ → PMF (Fin m)) {B : ℝ}
    (hB : ∀ (g : ℝ → Fin k) (φ : Fin k → (Fin n → Fin m) → ℝ),
      ∃ θ ∈ J, B ≤ quadraticRisk P g φ θ) :
    B ≤ minimaxRisk J P n k := by
  rw [minimaxRisk_def]
  have hne : {r : ℝ | ∃ (g : ℝ → Fin k) (φ : Fin k → (Fin n → Fin m) → ℝ),
      worstCaseRisk J P g φ = r}.Nonempty :=
    ⟨worstCaseRisk J P (fun _ ↦ ⟨0, hk⟩) (fun _ _ ↦ a), fun _ ↦ ⟨0, hk⟩, fun _ _ ↦ a, rfl⟩
  refine le_csInf hne ?_
  rintro r ⟨g, φ, rfl⟩
  rcases hB g φ with ⟨θ, hθ, hle⟩
  exact hle.trans (quadraticRisk_le_worstCaseRisk hJ_cc P g φ hθ)

/-! ### Regularity Assumptions (Assumptions 1 and 2) -/

/-- The minimum entry probability `p_{0,I} = inf_{θ ∈ I} min_{x ∈ Fin m} P_θ(x)` of a parametric
PMF family `P : ℝ → PMF (Fin m)` over a parameter subset `I ⊆ ℝ`. -/
noncomputable def minProbOn {m : ℕ} (P : ℝ → PMF (Fin m)) (I : Set ℝ) : ℝ :=
  sInf {q : ℝ | ∃ θ ∈ I, ∃ x : Fin m, (P θ x).toReal = q}

theorem minProbOn_def {m : ℕ} (P : ℝ → PMF (Fin m)) (I : Set ℝ) :
    minProbOn P I = sInf {q : ℝ | ∃ θ ∈ I, ∃ x : Fin m, (P θ x).toReal = q} := by
  rfl

/-- For any parameter `θ ∈ I` and symbol `x : Fin m`, `minProbOn P I ≤ (P θ x).toReal`. -/
theorem minProbOn_le_apply {m : ℕ} (P : ℝ → PMF (Fin m)) {I : Set ℝ} {θ : ℝ} (hθ : θ ∈ I)
    (x : Fin m) :
    minProbOn P I ≤ (P θ x).toReal := by
  rw [minProbOn_def]
  have hmem : (P θ x).toReal ∈ {q : ℝ | ∃ θ' ∈ I, ∃ x' : Fin m, (P θ' x').toReal = q} :=
    ⟨θ, hθ, x, rfl⟩
  have hlow : BddBelow {q : ℝ | ∃ θ' ∈ I, ∃ x' : Fin m, (P θ' x').toReal = q} := by
    refine ⟨0, ?_⟩
    rintro q ⟨_, _, _, rfl⟩
    exact ENNReal.toReal_nonneg
  exact csInf_le hlow hmem

/-- **Assumption 1** (Section II, Eqs. (4)–(5)): `J ⊆ ℝ` is a bounded interval with endpoints
`a, b` (`Set.Ioo a b ⊆ J ⊆ Set.Icc a b`), `m > 0`, `P : ℝ → PMF (Fin m)` satisfies the local upper
`ℓ₁`-Lipschitz bound `‖P_θ - P_{θ'}‖₁ ≤ D |θ - θ'|` (`D > 0`) for sufficiently close `θ, θ' ∈ J`,
and there exists a nonempty open subinterval `(a_I, b_I) ⊆ J` with
`p_{0,I} = inf_{θ ∈ (a_I, b_I)} min_x P_θ(x) > 0`. -/
structure HasAssumption1 (m : ℕ) (J : Set ℝ) (a b : ℝ) (P : ℝ → PMF (Fin m))
    (D aI bI : ℝ) : Prop where
  hJ_oo : Set.Ioo a b ⊆ J
  hJ_cc : J ⊆ Set.Icc a b
  hm : 0 < m
  hD_pos : 0 < D
  exists_lipschitz :
    ∃ δ₁ > 0, ∀ θ ∈ J, ∀ θ' ∈ J,
      |θ - θ'| ≤ δ₁ → pmfL1Dist (P θ) (P θ') ≤ D * |θ - θ'|
  hI_lt : aI < bI
  hI_sub : Set.Ioo aI bI ⊆ J
  hp0_pos : 0 < minProbOn P (Set.Ioo aI bI)

theorem HasAssumption1.hab_lt {m : ℕ} {J : Set ℝ} {a b D aI bI : ℝ} {P : ℝ → PMF (Fin m)}
    (hA : HasAssumption1 m J a b P D aI bI) : a < b := by
  have hmid : (aI + bI) / 2 ∈ Set.Ioo aI bI := ⟨by linarith [hA.hI_lt], by linarith [hA.hI_lt]⟩
  have hcc := hA.hJ_cc (hA.hI_sub hmid)
  have hq : (aI + (aI + bI) / 2) / 2 ∈ Set.Ioo aI bI :=
    ⟨by linarith [hA.hI_lt], by linarith [hA.hI_lt]⟩
  have hcc2 := hA.hJ_cc (hA.hI_sub hq)
  linarith [hcc.1, hcc.2, hcc2.1, hcc2.2, hA.hI_lt]

theorem HasAssumption1.nonempty {m : ℕ} {J : Set ℝ} {a b D aI bI : ℝ} {P : ℝ → PMF (Fin m)}
    (hA : HasAssumption1 m J a b P D aI bI) : J.Nonempty :=
  ⟨(aI + bI) / 2, hA.hI_sub ⟨by linarith [hA.hI_lt], by linarith [hA.hI_lt]⟩⟩

/-- **Assumption 2** (Section II, Eq. (6)): there exist `F > 0` and `ε₂ > 0` such that
`F |θ - θ'| ≤ ‖P_θ - P_{θ'}‖₁` for all `θ, θ' ∈ J` with `‖P_θ - P_{θ'}‖₁ < ε₂`. -/
structure HasAssumption2 (m : ℕ) (J : Set ℝ) (P : ℝ → PMF (Fin m)) (F : ℝ) : Prop where
  hF_pos : 0 < F
  exists_lower_lipschitz :
    ∃ ε₂ > 0, ∀ θ ∈ J, ∀ θ' ∈ J,
      pmfL1Dist (P θ) (P θ') < ε₂ → F * |θ - θ'| ≤ pmfL1Dist (P θ) (P θ')

/-- Under Assumptions 1 and 2 on a nontrivial interval `J`, the lower Lipschitz constant `F` cannot
exceed the upper Lipschitz constant `D`. -/
theorem HasAssumption1.le_D_of_assumption2 {m : ℕ} {J : Set ℝ} {a b D F aI bI : ℝ}
    {P : ℝ → PMF (Fin m)} (hA1 : HasAssumption1 m J a b P D aI bI)
    (hA2 : HasAssumption2 m J P F) : F ≤ D := by
  rcases hA1.exists_lipschitz with ⟨δ₁, hδ₁_pos, hlip⟩
  rcases hA2.exists_lower_lipschitz with ⟨ε₂, hε₂_pos, hlow⟩
  have hlen : 0 < bI - aI := sub_pos.mpr hA1.hI_lt
  set h : ℝ := min ((bI - aI) / 4) (min δ₁ (ε₂ / (2 * D)))
  have hh_pos : 0 < h :=
    lt_min (by positivity) (lt_min hδ₁_pos (div_pos hε₂_pos (by linarith [hA1.hD_pos])))
  set θ₁ : ℝ := (aI + bI) / 2
  set θ₂ : ℝ := θ₁ + h
  have h1_mem : θ₁ ∈ J :=
    hA1.hI_sub ⟨by dsimp [θ₁]; linarith [hA1.hI_lt], by dsimp [θ₁]; linarith [hA1.hI_lt]⟩
  have h2_mem : θ₂ ∈ J := by
    have hh_le : h ≤ (bI - aI) / 4 := min_le_left _ _
    exact hA1.hI_sub
      ⟨by dsimp [θ₁, θ₂]; linarith [hA1.hI_lt], by dsimp [θ₁, θ₂]; linarith [hA1.hI_lt]⟩
  have hdiff : |θ₁ - θ₂| = h := by
    dsimp [θ₂]; rw [sub_add_cancel_left, abs_neg, abs_of_pos hh_pos]
  have hh_le_δ : h ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hh_le_ε : h ≤ ε₂ / (2 * D) := (min_le_right _ _).trans (min_le_right _ _)
  have hup : pmfL1Dist (P θ₁) (P θ₂) ≤ D * h := by
    have := hlip θ₁ h1_mem θ₂ h2_mem (by rw [hdiff]; exact hh_le_δ)
    rwa [hdiff] at this
  have hlt_ε : pmfL1Dist (P θ₁) (P θ₂) < ε₂ := by
    have hD2 : D * h ≤ ε₂ / 2 := by
      have := (le_div_iff₀ (by linarith [hA1.hD_pos] : 0 < 2 * D)).mp hh_le_ε
      linarith
    linarith
  have hlo : F * h ≤ pmfL1Dist (P θ₁) (P θ₂) := by
    have := hlow θ₁ h1_mem θ₂ h2_mem hlt_ε
    rwa [hdiff] at this
  nlinarith

/-- Under Assumptions 1 and 2, the Theorem 2 threshold `(D + F) / (2 F) < k` automatically entails
`2 ≤ k`. -/
theorem HasAssumption1.two_le_of_lt_k {m k : ℕ} {J : Set ℝ} {a b D F aI bI : ℝ}
    {P : ℝ → PMF (Fin m)} (hA1 : HasAssumption1 m J a b P D aI bI)
    (hA2 : HasAssumption2 m J P F) (hk : (D + F) / (2 * F) < (k : ℝ)) : 2 ≤ k := by
  have hFD : F ≤ D := hA1.le_D_of_assumption2 hA2
  have h1 : (1 : ℝ) ≤ (D + F) / (2 * F) := by
    rw [le_div_iff₀ (by linarith [hA2.hF_pos] : 0 < 2 * F)]; linarith
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := lt_of_le_of_lt h1 hk
  have hk_nat : 1 < k := by exact_mod_cast hk_gt1
  omega

/-! ### Empirical `n`-Types, `ℓ₁`-Type Balls, Type Region `R_I`, and Converse Constants -/

/-- The finite set `P_n` of all empirical `n`-types on `Fin m` as canonical `PMF (Fin m)` values. -/
noncomputable def nTypes (m n : ℕ) [NeZero n] : Finset (PMF (Fin m)) := by
  classical exact Finset.univ.image (empiricalType (n := n) (α := Fin m))

@[simp, grind =]
theorem mem_nTypes_iff (m n : ℕ) [NeZero n] (π : PMF (Fin m)) :
    π ∈ nTypes m n ↔ ∃ x : Fin n → Fin m, empiricalType x = π := by
  classical simp [nTypes]

theorem empiricalType_mem_nTypes {m n : ℕ} [NeZero n] (x : Fin n → Fin m) :
    empiricalType x ∈ nTypes m n :=
  (mem_nTypes_iff m n (empiricalType x)).mpr ⟨x, rfl⟩

theorem nonempty_typeClass_of_mem_nTypes {m n : ℕ} [NeZero n] {π : PMF (Fin m)}
    (hπ : π ∈ nTypes m n) : (typeClass (n := n) π).Nonempty := by
  rcases (mem_nTypes_iff m n π).mp hπ with ⟨x, hx⟩
  exact ⟨x, (mem_typeClass_iff π x).mpr hx⟩

/-- The `ℓ₁`-ball `B_p(r) = {π ∈ P_n : ‖p - π‖₁ ≤ r}` of `n`-types around `p : PMF (Fin m)`. -/
noncomputable def typeBall (m n : ℕ) [NeZero n] (p : PMF (Fin m)) (r : ℝ) :
    Finset (PMF (Fin m)) := by
  classical exact (nTypes m n).filter (fun π ↦ pmfL1Dist p π ≤ r)

@[simp, grind =]
theorem mem_typeBall_iff (m n : ℕ) [NeZero n] (p : PMF (Fin m)) (r : ℝ) (π : PMF (Fin m)) :
    π ∈ typeBall m n p r ↔ π ∈ nTypes m n ∧ pmfL1Dist p π ≤ r := by
  classical simp [typeBall]

theorem typeBall_subset_nTypes (m n : ℕ) [NeZero n] (p : PMF (Fin m)) (r : ℝ) :
    typeBall m n p r ⊆ nTypes m n :=
  fun π hπ ↦ ((mem_typeBall_iff m n p r π).mp hπ).1

/-- The type region `R_I = ⋃_{θ' ∈ I} B_{P_{θ'}}(1 / √n)` associated with a parameter subset
`I ⊆ ℝ`. -/
noncomputable def typeRegion (m n : ℕ) [NeZero n] (P : ℝ → PMF (Fin m)) (I : Set ℝ) :
    Finset (PMF (Fin m)) := by
  classical
  exact (nTypes m n).filter (fun π ↦ ∃ θ' ∈ I, pmfL1Dist (P θ') π ≤ 1 / Real.sqrt (n : ℝ))

@[simp, grind =]
theorem mem_typeRegion_iff (m n : ℕ) [NeZero n] (P : ℝ → PMF (Fin m)) (I : Set ℝ)
    (π : PMF (Fin m)) :
    π ∈ typeRegion m n P I ↔
      π ∈ nTypes m n ∧ ∃ θ' ∈ I, pmfL1Dist (P θ') π ≤ 1 / Real.sqrt (n : ℝ) := by
  classical simp [typeRegion]

theorem typeRegion_subset_nTypes (m n : ℕ) [NeZero n] (P : ℝ → PMF (Fin m)) (I : Set ℝ) :
    typeRegion m n P I ⊆ nTypes m n :=
  fun π hπ ↦ ((mem_typeRegion_iff m n P I π).mp hπ).1

/-- For every `θ' ∈ I`, the `ℓ₁`-type ball `B_{P_{θ'}}(1 / √n)` is contained in `R_I`. -/
theorem typeBall_subset_typeRegion {m n : ℕ} [NeZero n] {P : ℝ → PMF (Fin m)} {I : Set ℝ}
    {θ' : ℝ} (hθ' : θ' ∈ I) :
    typeBall m n (P θ') (1 / Real.sqrt (n : ℝ)) ⊆ typeRegion m n P I := by
  intro π hπ
  rcases (mem_typeBall_iff m n (P θ') (1 / Real.sqrt (n : ℝ)) π).mp hπ with ⟨h1, h2⟩
  exact (mem_typeRegion_iff m n P I π).mpr ⟨h1, θ', hθ', h2⟩

theorem card_typeBall_le_card_typeRegion {m n : ℕ} [NeZero n] {P : ℝ → PMF (Fin m)} {I : Set ℝ}
    {θ' : ℝ} (hθ' : θ' ∈ I) :
    (typeBall m n (P θ') (1 / Real.sqrt (n : ℝ))).card ≤ (typeRegion m n P I).card :=
  Finset.card_le_card (typeBall_subset_typeRegion hθ')

/-- The constant `C = e^{-(1+D)²/p₀ - 1} m^{m/2} (2π)^{-(m-1)/2}` in Lemma 1, Part 2. -/
noncomputable def cLemma1 (m : ℕ) (D p0 : ℝ) : ℝ :=
  Real.exp (-(1 + D) ^ 2 / p0 - 1) * (m : ℝ) ^ ((m : ℝ) / 2) *
    (1 / (2 * Real.pi) ^ (((m : ℝ) - 1) / 2))

theorem cLemma1_def (m : ℕ) (D p0 : ℝ) :
    cLemma1 m D p0 = Real.exp (-(1 + D) ^ 2 / p0 - 1) * (m : ℝ) ^ ((m : ℝ) / 2) *
      (1 / (2 * Real.pi) ^ (((m : ℝ) - 1) / 2)) := by
  rfl

/-- The minimum type probability bound `P_min = C / √n^{m-1}` over `R_I` in Lemma 1, Part 2. -/
noncomputable def pMin (m n : ℕ) (D p0 : ℝ) : ℝ :=
  cLemma1 m D p0 / (Real.sqrt (n : ℝ)) ^ (m - 1)

theorem pMin_def (m n : ℕ) (D p0 : ℝ) :
    pMin m n D p0 = cLemma1 m D p0 / (Real.sqrt (n : ℝ)) ^ (m - 1) := by
  rfl

/-- The constant `C_lower = (1/4) (m-1)^{1-m} e^{-(1+D)²/p₀ - 1} m^{m/2} (2π)^{-(m-1)/2}` in
Theorem 1 (Eq. (8)). -/
noncomputable def cLower (m : ℕ) (D p0 : ℝ) : ℝ :=
  (1 / 4 : ℝ) * ((m : ℝ) - 1) ^ ((1 : ℝ) - (m : ℝ)) *
    Real.exp (-(1 + D) ^ 2 / p0 - 1) * (m : ℝ) ^ ((m : ℝ) / 2) *
    (1 / (2 * Real.pi) ^ (((m : ℝ) - 1) / 2))

theorem cLower_def (m : ℕ) (D p0 : ℝ) :
    cLower m D p0 = (1 / 4 : ℝ) * ((m : ℝ) - 1) ^ ((1 : ℝ) - (m : ℝ)) *
      Real.exp (-(1 + D) ^ 2 / p0 - 1) * (m : ℝ) ^ ((m : ℝ) / 2) *
      (1 / (2 * Real.pi) ^ (((m : ℝ) - 1) / 2)) := by
  rfl

theorem cLower_eq_quarter_mul_cLemma1 (m : ℕ) (D p0 : ℝ) :
    cLower m D p0 = (1 / 4 : ℝ) * ((m : ℝ) - 1) ^ ((1 : ℝ) - (m : ℝ)) * cLemma1 m D p0 := by
  rw [cLower_def, cLemma1_def]; ring

theorem cLemma1_pos {m : ℕ} (hm : 0 < m) (D p0 : ℝ) : 0 < cLemma1 m D p0 := by
  rw [cLemma1_def]; have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm; positivity

theorem pMin_pos {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (D p0 : ℝ) : 0 < pMin m n D p0 := by
  rw [pMin_def]
  have := cLemma1_pos hm D p0; have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; positivity

theorem cLower_pos {m : ℕ} (hm : 0 < m) (D p0 : ℝ) : 0 < cLower m D p0 := by
  rw [cLower_eq_quarter_mul_cLemma1]
  have hc : 0 < cLemma1 m D p0 := cLemma1_pos hm D p0
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm2
  · simp [hc]
  · have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm2
      linarith
    have := Real.rpow_pos_of_pos hm1 ((1 : ℝ) - (m : ℝ))
    positivity

end Papers.arxiv_2610_11960
