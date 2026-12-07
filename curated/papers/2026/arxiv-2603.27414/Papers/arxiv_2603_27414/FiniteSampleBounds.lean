module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlie Cowen-Breen, Alekh Agarwal,
   Stephen Bates, William W. Cohen, Jacob Eisenstein, Amir Globerson, and Adam Fisch,
   "Multiple-Prediction-Powered Inference", arXiv:2603.27414 (v1),
   https://arxiv.org/abs/2603.27414v1. Original paper copyright (c) 2026 Charlie Cowen-Breen,
   Alekh Agarwal, Stephen Bates, William W. Cohen, Jacob Eisenstein, Amir Globerson, and
   Adam Fisch, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.EmpiricalCovarianceConcentration
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2603_27414.ContinuousObjective
public import Papers.arxiv_2603_27414.Defs
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Analysis.Matrix.RayleighBound
import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Finite-Sample Excess Risk Bounds for MultiPPI

Classical baseline variance comparison, Weyl lower eigenvalue bounds under operator-norm
perturbations, deterministic excess-risk stability (`\label{thm:finite-sample-v2-1}` and
`\label{thm:stab}`), Borel-measurable `MultiAllocate` selection, high-probability and
good-event expectation bounds for bounded `[0, 1]^k` and sub-Gaussian observations, and errata
counterexamples for `arXiv:2603.27414v1`.

## Source correspondence & errata
* `sections/draft_charlie_method.tex`: `\label{thm:stab}` (149–155).
* `sections/appendix/additional_theory.tex`: 9–13, `\label{cor:subg}` (28–52); `proofs.tex`:
  144–206.
* Erratum 3 (`additional_theory.tex:9`): `max` vs `min` over multi-budget ratios.
* Erratum 4 (`additional_theory.tex:42, 50`): good-event conditioning vs unconditional
  expectation on `E = {‖S_hat - S‖ ≤ γ_min / 2}`, retention of `Real.log (2 * k + 2)` from
  Matrix Bernstein / Rudelson covariance concentration
  (`integral_empiricalCovMatrix_opNorm_le_of_mem_Icc_zero_one`) in the general dependent
  `[0, 1]^k` expectation bound (matching `log k` in `\label{cor:bounded}` line 38 rather than
  dropping `log k` as printed on line 42), and omitted `γ_min⁻¹` scale factor in
  `\label{cor:subg}`.
-/

public section

namespace Papers.arxiv_2603_27414

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

/-! ### 1. Classical baseline variance and Erratum 3 -/
section ClassicalBaseline
variable {k m : ℕ}
/-- Maximal single-subset integer allocation on `I₀` satisfying all `m` budget constraints. -/
noncomputable def classicalBaselineAlloc (c : Finset (Fin k) → Fin m → ℝ)
    (B : Fin m → ℝ) (I₀ : Finset (Fin k)) : Finset (Fin k) → ℕ :=
  fun I ↦ if I = I₀ then Nat.floor (⨅ ℓ : Fin m, B ℓ / c I₀ ℓ) else 0
theorem classicalBaselineAlloc_def (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ)
    (I₀ : Finset (Fin k)) : classicalBaselineAlloc c B I₀ =
      fun I ↦ if I = I₀ then Nat.floor (⨅ ℓ : Fin m, B ℓ / c I₀ ℓ) else 0 := by rfl
@[simp, grind =]
theorem classicalBaselineAlloc_apply (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ)
    (I₀ I : Finset (Fin k)) : classicalBaselineAlloc c B I₀ I =
      if I = I₀ then Nat.floor (⨅ ℓ : Fin m, B ℓ / c I₀ ℓ) else 0 := by rfl
theorem classicalBaselineAlloc_self (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ)
    (I₀ : Finset (Fin k)) :
    classicalBaselineAlloc c B I₀ I₀ = Nat.floor (⨅ ℓ : Fin m, B ℓ / c I₀ ℓ) := by simp
theorem classicalBaselineAlloc_of_ne (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ)
    {I₀ I : Finset (Fin k)} (hI : I ≠ I₀) : classicalBaselineAlloc c B I₀ I = 0 := by simp [hI]
/-- Classical single-subset variance `(a ⬝ᵥ S *ᵥ a) / n₀` for sample size `n₀`. -/
noncomputable def classicalBaselineVar (S : Matrix (Fin k) (Fin k) ℝ)
    (a : Fin k → ℝ) (n₀ : ℕ) : ℝ := (a ⬝ᵥ S *ᵥ a) / (n₀ : ℝ)
theorem classicalBaselineVar_def (S : Matrix (Fin k) (Fin k) ℝ) (a : Fin k → ℝ) (n₀ : ℕ) :
    classicalBaselineVar S a n₀ = (a ⬝ᵥ S *ᵥ a) / (n₀ : ℝ) := by rfl
@[simp]
theorem classicalBaselineVar_single_zero [NeZero k] (S : Matrix (Fin k) (Fin k) ℝ) (n₀ : ℕ) :
    classicalBaselineVar S (Pi.single 0 1) n₀ = S 0 0 / (n₀ : ℝ) := by
  simp [classicalBaselineVar_def, dotProduct, mulVec, Pi.single_apply]
/-- `classicalBaselineAlloc` satisfies all `m` budget constraints when `I₀ ∈ ℐ`,
`0 < c I₀ ℓ`, and `0 ≤ B ℓ`. -/
theorem satisfiesBudget_classicalBaselineAlloc {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} {B : Fin m → ℝ} {I₀ : Finset (Fin k)}
    (hI₀ : I₀ ∈ ℐ) (hcB : ∀ ℓ : Fin m, 0 < c I₀ ℓ ∧ 0 ≤ B ℓ) :
    SatisfiesBudget ℐ c B (classicalBaselineAlloc c B I₀) := by
  rw [satisfiesBudget_iff]; intro ℓ
  rcases Nat.eq_zero_or_pos m with rfl | hm; · exact Fin.elim0 ℓ
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [Finset.sum_eq_single I₀ (fun _ _ h ↦ by simp [h]) (absurd hI₀), classicalBaselineAlloc_self]
  exact (le_div_iff₀ (hcB ℓ).1).mp ((Nat.floor_le (le_ciInf fun ℓ' ↦ div_nonneg (hcB ℓ').2
    (hcB ℓ').1.le)).trans (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) ℓ))
/-- Single-subset allocation on `I₀ ∈ ℐ` covers `supp(a)` when `0 < n₀` and `supp(a) ⊆ I₀`. -/
theorem coversSupport_single_subset {ℐ : Finset (Finset (Fin k))} {a : Fin k → ℝ}
    {I₀ : Finset (Fin k)} (hI₀ : I₀ ∈ ℐ) {n₀ : ℕ} (hn₀ : 0 < n₀)
    (ha : ∀ i : Fin k, a i ≠ 0 → i ∈ I₀) : CoversSupport ℐ a (fun I ↦ if I = I₀ then n₀ else 0) :=
  coversSupport_iff.mpr fun i hai ↦ ⟨I₀, hI₀, by simpa using hn₀, ha i hai⟩
theorem coversSupport_classicalBaselineAlloc {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} {B : Fin m → ℝ} {a : Fin k → ℝ} {I₀ : Finset (Fin k)}
    (hI₀ : I₀ ∈ ℐ) (hn₀ : 0 < classicalBaselineAlloc c B I₀ I₀)
    (ha : ∀ i : Fin k, a i ≠ 0 → i ∈ I₀) : CoversSupport ℐ a (classicalBaselineAlloc c B I₀) := by
  rw [classicalBaselineAlloc_def]; exact coversSupport_single_subset hI₀ (by simpa using hn₀) ha
private lemma coordEmbed_coordProjVec_eq_self {I₀ : Finset (Fin k)} {a : Fin k → ℝ}
    (ha : ∀ i : Fin k, a i ≠ 0 → i ∈ I₀) : coordEmbed I₀ (coordProjVec I₀ a) = a := by
  ext i; by_cases hi : i ∈ I₀
  · rw [coordEmbed_apply_of_mem _ hi, coordProjVec_apply]
  · rw [coordEmbed_apply_of_notMem _ hi]; exact (by_contra fun hai ↦ hi (ha i hai)).symm
/-- Restricted weight `coordProjVec I₀ a` is algebraically unbiased with baseline risk. -/
theorem isAlgUnbiased_and_multiPPIRisk_classicalBaseline {ℐ : Finset (Finset (Fin k))}
    (S : Matrix (Fin k) (Fin k) ℝ) {a : Fin k → ℝ} {I₀ : Finset (Fin k)} (hI₀ : I₀ ∈ ℐ)
    {n₀ : ℕ} (hn₀ : 0 < n₀) (ha : ∀ i : Fin k, a i ≠ 0 → i ∈ I₀) :
    let n : Finset (Fin k) → ℕ := fun I ↦ if I = I₀ then n₀ else 0
    let lam : ∀ I : Finset (Fin k), I → ℝ :=
      fun I ↦ if h : I = I₀ then h ▸ coordProjVec I₀ a else 0
    IsAlgUnbiased ℐ a n lam ∧ multiPPIRisk ℐ S n lam = classicalBaselineVar S a n₀ := by
  intro n lam
  have hfilt : ℐ.filter (fun I ↦ 0 < n I) = {I₀} := by
    ext I; simp only [Finset.mem_filter, Finset.mem_singleton, n]
    exact ⟨fun ⟨_, hp⟩ ↦ by_contra fun h ↦ by simp [h] at hp,
      by rintro rfl; exact ⟨hI₀, by simpa⟩⟩
  refine ⟨by rw [isAlgUnbiased_def, hfilt, Finset.sum_singleton]
             simpa [lam] using coordEmbed_coordProjVec_eq_self ha, ?_⟩
  rw [multiPPIRisk_def, hfilt, Finset.sum_singleton, classicalBaselineVar_def]
  simp only [n, lam, ↓reduceIte, ↓reduceDIte]
  rw [← dotProduct_coordEmbed_mulVec, coordEmbed_coordProjVec_eq_self ha, div_eq_inv_mul]
private lemma isHermitian_coordZeroPad {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.IsHermitian)
    (I : Finset (Fin k)) : (coordZeroPad S I).IsHermitian := by
  ext i j; simp only [conjTranspose_apply, star_trivial, coordZeroPad_apply]
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;> simp [hi, hj]
  simpa only [conjTranspose_apply, star_trivial] using hS.apply i j
/-- Single-subset `allocMinVar` on `I₀ ∈ ℐ` equals `classicalBaselineVar S a n₀`. -/
theorem allocMinVar_classicalBaseline_eq {ℐ : Finset (Finset (Fin k))}
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.IsHermitian) {a : Fin k → ℝ}
    {I₀ : Finset (Fin k)} (hI₀ : I₀ ∈ ℐ) {n₀ : ℕ} (hn₀ : 0 < n₀)
    (ha : ∀ i : Fin k, a i ≠ 0 → i ∈ I₀) :
    allocMinVar ℐ S a (fun I ↦ if I = I₀ then (n₀ : ℝ) else 0) =
      classicalBaselineVar S a n₀ := by
  have hinfo : infoMatrix ℐ S (fun I ↦ if I = I₀ then (n₀ : ℝ) else 0) =
      (n₀ : ℝ) • (coordZeroPad S I₀).hermitianPseudoInverse := by
    rw [infoMatrix_def, Finset.sum_eq_single I₀ (fun _ _ h ↦ by simp [h]) (absurd hI₀)]; simp
  rw [allocMinVar_def, hinfo, hermitianPseudoInverse_smul_of_ne_zero
      (isHermitian_hermitianPseudoInverse _) (Nat.cast_ne_zero.mpr hn₀.ne'),
    hermitianPseudoInverse_hermitianPseudoInverse (isHermitian_coordZeroPad hS I₀), smul_mulVec,
    dotProduct_smul, smul_eq_mul, classicalBaselineVar_def, div_eq_inv_mul]
  congr 1; simp only [dotProduct, mulVec]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ I₀
  · refine congrArg (a i * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    by_cases hj : j ∈ I₀
    · rw [coordZeroPad_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hi, hj⟩ h]
    · rw [coordZeroPad_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.2 hj, zero_mul,
        by_contra fun h ↦ hj (ha j h), mul_zero]
  · simp [by_contra fun h ↦ hi (ha i h)]
/-- `optimalVariance ℐ c B S a` is at most any feasible single-subset classical baseline. -/
theorem optimalVariance_le_classicalBaselineVar {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} {B : Fin m → ℝ} {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosSemidef) {a : Fin k → ℝ} {I₀ : Finset (Fin k)} (hI₀ : I₀ ∈ ℐ) {n₀ : ℕ}
    (hn₀ : 0 < n₀) (hB : SatisfiesBudget ℐ c B (fun I ↦ if I = I₀ then n₀ else 0))
    (ha : ∀ i : Fin k, a i ≠ 0 → i ∈ I₀) :
    optimalVariance ℐ c B S a ≤ classicalBaselineVar S a n₀ := by
  refine (optimalVariance_le_allocMinVar hS hB
    (coversSupport_single_subset hI₀ hn₀ ha)).trans_eq ?_
  rw [show (fun I ↦ ((if I = I₀ then n₀ else 0 : ℕ) : ℝ)) =
    fun I ↦ if I = I₀ then (n₀ : ℝ) else 0 from by ext I; split_ifs <;> simp]
  exact allocMinVar_classicalBaseline_eq hS.isHermitian hI₀ hn₀ ha
/-- Specialization of `optimalVariance_le_classicalBaselineVar` to `classicalBaselineAlloc`. -/
theorem optimalVariance_le_classicalBaselineAlloc {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} {B : Fin m → ℝ} {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosSemidef) {a : Fin k → ℝ} {I₀ : Finset (Fin k)} (hI₀ : I₀ ∈ ℐ)
    (hcB : ∀ ℓ : Fin m, 0 < c I₀ ℓ ∧ 0 ≤ B ℓ)
    (hn₀ : 0 < classicalBaselineAlloc c B I₀ I₀) (ha : ∀ i : Fin k, a i ≠ 0 → i ∈ I₀) :
    optimalVariance ℐ c B S a ≤ classicalBaselineVar S a (classicalBaselineAlloc c B I₀ I₀) :=
  optimalVariance_le_classicalBaselineVar hS hI₀ hn₀ (satisfiesBudget_iff.mpr fun ℓ ↦ by
    simpa [classicalBaselineAlloc_apply] using
      (satisfiesBudget_iff.mp (satisfiesBudget_classicalBaselineAlloc hI₀ hcB)) ℓ) ha
/-- **Erratum 3 counterexample (`additional_theory.tex:9`)**: for `m = 2`, replacing `min` (`⨅`)
by `max` in the classical baseline violates the tighter budget (`10 > 1`), whereas
`classicalBaselineAlloc` (`n₀ = 1`) satisfies all budget constraints and support coverage. -/
theorem exists_classical_baseline_max_vs_min_counterexample :
    let ℐ : Finset (Finset (Fin 1)) := {Finset.univ}
    let c : Finset (Fin 1) → Fin 2 → ℝ := fun _ _ ↦ 1
    let B : Fin 2 → ℝ := ![10, 1]
    let a : Fin 1 → ℝ := ![1]
    let nMax : Finset (Fin 1) → ℕ :=
      fun I ↦ if I = Finset.univ then Nat.floor (max (B 0 / c I 0) (B 1 / c I 1)) else 0
    (∀ I ∈ ℐ, ∀ ℓ : Fin 2, 0 < c I ℓ) ∧ (∀ ℓ : Fin 2, 0 ≤ B ℓ) ∧
      (∀ i : Fin 1, a i ≠ 0 → i ∈ (Finset.univ : Finset (Fin 1))) ∧ nMax Finset.univ = 10 ∧
      ¬ SatisfiesBudget ℐ c B nMax ∧ classicalBaselineAlloc c B Finset.univ Finset.univ = 1 ∧
      SatisfiesBudget ℐ c B (classicalBaselineAlloc c B Finset.univ) ∧
      CoversSupport ℐ a (classicalBaselineAlloc c B Finset.univ) := by
  intro ℐ c B a nMax; have hmax : nMax Finset.univ = 10 := by simp [nMax, B, c]
  have hnotB : ¬ SatisfiesBudget ℐ c B nMax := fun hB ↦ by
    have h1 := (satisfiesBudget_iff.mp hB) 1
    simp only [ℐ, Finset.sum_singleton, c, B, mul_one, Matrix.cons_val_one, hmax] at h1
    norm_num at h1
  have hmin : classicalBaselineAlloc c B Finset.univ Finset.univ = 1 := by
    rw [classicalBaselineAlloc_self, show (⨅ ℓ : Fin 2, B ℓ / c Finset.univ ℓ) = 1 from
      le_antisymm ((ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) 1).trans (by simp [B, c]))
        (le_ciInf fun ℓ ↦ by fin_cases ℓ <;> simp [B, c])]; norm_num
  have hcB : ∀ ℓ : Fin 2, 0 < c Finset.univ ℓ ∧ 0 ≤ B ℓ := fun ℓ ↦ by fin_cases ℓ <;> simp [c, B]
  exact ⟨fun _ _ _ ↦ by simp [c], fun ℓ ↦ (hcB ℓ).2, fun i _ ↦ Finset.mem_univ i, hmax, hnotB,
    hmin, satisfiesBudget_classicalBaselineAlloc (Finset.mem_singleton_self _) hcB,
    coversSupport_classicalBaselineAlloc (Finset.mem_singleton_self _) (by omega)
      fun i _ ↦ Finset.mem_univ i⟩
end ClassicalBaseline

/-! ### 2. Weyl lower eigenvalue bound and deterministic stability -/

section OpNormStability
open scoped Matrix.Norms.L2Operator
private lemma eigenvalues₀_last_pos_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) : 0 < hS.isHermitian.eigenvalues₀
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rw [← hS.isHermitian.eigenvalues_apply_equivOfCardEq _]; exact hS.eigenvalues_pos _
/-- **Weyl lower eigenvalue bound**: for symmetric `S, S_hat`,
`λ_min(S) - ‖S_hat - S‖ ≤ λ_min(S_hat)`. -/
theorem eigenvalues₀_last_ge_of_opNorm_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {S S_hat : Matrix ι ι ℝ} (hS : S.IsHermitian) (hS_hat : S_hat.IsHermitian) :
    hS.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ - ‖S_hat - S‖ ≤
      hS_hat.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  have h := hS.abs_eigenvalues₀_sub_le_norm hS_hat
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  rw [norm_sub_rev] at h; linarith [(abs_le.mp h).2]
/-- If `S.PosDef`, `S_hat.IsHermitian`, and `‖S_hat - S‖ ≤ λ_min(S) / 2`, then
`λ_min(S) / 2 ≤ λ_min(S_hat)` and `S_hat.PosDef`. -/
theorem posDef_of_opNorm_sub_le_half {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {S S_hat : Matrix ι ι ℝ} (hS : S.PosDef) (hS_hat : S_hat.IsHermitian)
    (hδ : ‖S_hat - S‖ ≤ hS.isHermitian.eigenvalues₀
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ / 2) :
    hS.isHermitian.eigenvalues₀
        ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ / 2 ≤
      hS_hat.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ∧
    S_hat.PosDef := by
  have hmin : hS.isHermitian.eigenvalues₀
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ / 2 ≤
      hS_hat.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
    linarith [eigenvalues₀_last_ge_of_opNorm_sub_le hS.isHermitian hS_hat]
  exact ⟨hmin, hS_hat.posDef_of_eigenvalues₀_last_pos
    (lt_of_lt_of_le (half_pos (eigenvalues₀_last_pos_of_posDef hS)) hmin)⟩
private lemma abs_dotProduct_mulVec_sub_le_opNorm {k : ℕ} (D : Matrix (Fin k) (Fin k) ℝ)
    (u : Fin k → ℝ) : |u ⬝ᵥ D *ᵥ u| ≤ ‖D‖ * (u ⬝ᵥ u) := by
  let uE : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 u
  have hsq : ‖uE‖ ^ 2 = u ⬝ᵥ u := by rw [EuclideanSpace.norm_sq_eq]; simp [uE, dotProduct, sq]
  rw [← hsq, ← Matrix.inner_toEuclideanCLM D uE uE]
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
    (ContinuousLinearMap.le_opNorm _ uE) (norm_nonneg uE)).trans_eq
    (by rw [l2_opNorm_toEuclideanCLM]; ring))
private lemma eigenvalues₀_last_mul_dotProduct_le {k : ℕ} [NeZero k]
    {B : Matrix (Fin k) (Fin k) ℝ} (hB : B.IsHermitian) (u : Fin k → ℝ) :
    hB.eigenvalues₀ ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
        (u ⬝ᵥ u) ≤ u ⬝ᵥ B *ᵥ u := by
  let uE : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 u
  have hsq : ‖uE‖ ^ 2 = u ⬝ᵥ u := by rw [EuclideanSpace.norm_sq_eq]; simp [uE, dotProduct, sq]
  have hin : ⟪uE, B.toEuclideanLin uE⟫_ℝ = u ⬝ᵥ B *ᵥ u := by
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]; exact Matrix.inner_toEuclideanCLM B uE uE
  simpa only [hsq, hin] using hB.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin uE
/-- Risk perturbation bound in operator norm. -/
theorem abs_multiPPIRisk_sub_le_opNorm_mul_sum_sq {k : ℕ} (ℐ : Finset (Finset (Fin k)))
    (S S_hat : Matrix (Fin k) (Fin k) ℝ) (n : Finset (Fin k) → ℕ)
    (lam : ∀ I : Finset (Fin k), I → ℝ) :
    |multiPPIRisk ℐ S n lam - multiPPIRisk ℐ S_hat n lam| ≤
      ‖S_hat - S‖ * ∑ I ∈ ℐ.filter (fun I ↦ 0 < n I), (n I : ℝ)⁻¹ * (lam I ⬝ᵥ lam I) := by
  rw [multiPPIRisk_def, multiPPIRisk_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I _ ↦ ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
    show lam I ⬝ᵥ principalSubmatrix S I *ᵥ lam I - lam I ⬝ᵥ principalSubmatrix S_hat I *ᵥ lam I =
      coordEmbed I (lam I) ⬝ᵥ (S - S_hat) *ᵥ coordEmbed I (lam I) by
      simp only [← dotProduct_coordEmbed_mulVec, sub_mulVec, dotProduct_sub],
    ← show coordEmbed I (lam I) ⬝ᵥ coordEmbed I (lam I) = lam I ⬝ᵥ lam I by
      rw [dotProduct_coordEmbed, coordProjVec_coordEmbed], mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by simpa only [norm_sub_rev] using
    abs_dotProduct_mulVec_sub_le_opNorm (S - S_hat) (coordEmbed I (lam I)))
    (inv_nonneg.mpr (Nat.cast_nonneg _))
/-- Lower bound on `multiPPIRisk ℐ B n lam` in terms of `λ_min(B)` and `∑ n_I⁻¹ ‖λ_I‖₂²`. -/
theorem eigenvalues₀_last_mul_sum_sq_le_multiPPIRisk {k : ℕ} [NeZero k]
    (ℐ : Finset (Finset (Fin k))) {B : Matrix (Fin k) (Fin k) ℝ} (hB : B.IsHermitian)
    (n : Finset (Fin k) → ℕ) (lam : ∀ I : Finset (Fin k), I → ℝ) :
    hB.eigenvalues₀ ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
        (∑ I ∈ ℐ.filter (fun I ↦ 0 < n I), (n I : ℝ)⁻¹ * (lam I ⬝ᵥ lam I)) ≤
      multiPPIRisk ℐ B n lam := by
  rw [Finset.mul_sum, multiPPIRisk_def]; refine Finset.sum_le_sum fun I _ ↦ ?_
  rw [mul_left_comm]; refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [← show coordEmbed I (lam I) ⬝ᵥ coordEmbed I (lam I) = lam I ⬝ᵥ lam I by
    rw [dotProduct_coordEmbed, coordProjVec_coordEmbed], ← dotProduct_coordEmbed_mulVec]
  exact eigenvalues₀_last_mul_dotProduct_le hB (coordEmbed I (lam I))
/-- Pointwise multiplicative finite-sample stability (`\label{thm:finite-sample-v2-1}` core). -/
theorem multiPPIRisk_sub_le_mul_of_opNorm_le {k m : ℕ} [NeZero k]
    (ℐ : Finset (Finset (Fin k))) (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ)
    (a : Fin k → ℝ) {S S_hat : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef)
    (hS_hat : S_hat.IsHermitian)
    (hδ : ‖S_hat - S‖ ≤ hS.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ / 2)
    {n_hat : Finset (Fin k) → ℕ} {lam_hat : ∀ I : Finset (Fin k), I → ℝ}
    (hmin : ∀ n lam, SatisfiesBudget ℐ c B n → IsAlgUnbiased ℐ a n lam →
      multiPPIRisk ℐ S_hat n_hat lam_hat ≤ multiPPIRisk ℐ S_hat n lam)
    {n' : Finset (Fin k) → ℕ} {lam' : ∀ I : Finset (Fin k), I → ℝ}
    (hn' : SatisfiesBudget ℐ c B n') (hlam' : IsAlgUnbiased ℐ a n' lam') :
    let γ_min := hS.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    multiPPIRisk ℐ S n_hat lam_hat ≤
      (1 + 4 * ‖S_hat - S‖ / γ_min) * multiPPIRisk ℐ S n' lam' := by
  intro γ_min; have hγ_pos := eigenvalues₀_last_pos_of_posDef hS
  have hγ_ne : γ_min ≠ 0 := hγ_pos.ne'; set δ := ‖S_hat - S‖
  obtain ⟨hmin_hat, _⟩ := posDef_of_opNorm_sub_le_half hS hS_hat hδ
  set Q_hat := ∑ I ∈ ℐ.filter (fun I ↦ 0 < n_hat I), (n_hat I : ℝ)⁻¹ * (lam_hat I ⬝ᵥ lam_hat I)
  set Q' := ∑ I ∈ ℐ.filter (fun I ↦ 0 < n' I), (n' I : ℝ)⁻¹ * (lam' I ⬝ᵥ lam' I)
  have hQ_nn : 0 ≤ Q_hat := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (inv_nonneg.mpr
    (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  have hdiff_hat : multiPPIRisk ℐ S n_hat lam_hat - multiPPIRisk ℐ S_hat n_hat lam_hat ≤
      (2 * δ / γ_min) * multiPPIRisk ℐ S_hat n_hat lam_hat :=
    (abs_le.mp (abs_multiPPIRisk_sub_le_opNorm_mul_sum_sq ℐ S S_hat n_hat lam_hat)).2.trans
      ((by field_simp [hγ_ne] : δ * Q_hat = 2 * δ / γ_min * (γ_min / 2 * Q_hat)).le.trans
      (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hmin_hat hQ_nn).trans
        (eigenvalues₀_last_mul_sum_sq_le_multiPPIRisk ℐ hS_hat n_hat lam_hat)) (by positivity)))
  have hdiff' : multiPPIRisk ℐ S_hat n' lam' - multiPPIRisk ℐ S n' lam' ≤
      (δ / γ_min) * multiPPIRisk ℐ S n' lam' := by
    have heq : δ / γ_min * (γ_min * Q') = δ * Q' := by field_simp [hγ_ne]
    linarith [(abs_le.mp (abs_multiPPIRisk_sub_le_opNorm_mul_sum_sq ℐ S S_hat n' lam')).1,
      heq.symm.le.trans (mul_le_mul_of_nonneg_left
        (eigenvalues₀_last_mul_sum_sq_le_multiPPIRisk ℐ hS.isHermitian n' lam') (by positivity))]
  have hopt := hmin n' lam' hn' hlam'; have hR_nn := multiPPIRisk_nonneg ℐ hS.posSemidef n' lam'
  have hδ2 : δ / γ_min ≤ 1 / 2 := (div_le_iff₀ hγ_pos).mpr (by linarith)
  have hhat_le : multiPPIRisk ℐ S_hat n_hat lam_hat ≤ (3 / 2 : ℝ) * multiPPIRisk ℐ S n' lam' := by
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hhat_le (by positivity : 0 ≤ 2 * δ / γ_min)
  linarith [show (1 + δ / γ_min) * multiPPIRisk ℐ S n' lam' +
    (2 * δ / γ_min) * ((3 / 2 : ℝ) * multiPPIRisk ℐ S n' lam') =
    (1 + 4 * δ / γ_min) * multiPPIRisk ℐ S n' lam' by ring]
/-- **Deterministic finite-sample excess risk bound**:
for `‖S_hat - S‖ ≤ γ_min / 2`, `multiPPIRisk ℐ S n_hat lam_hat ≤ (1 + 4δ/γ_min) * OPT`. -/
theorem multiPPIRisk_sub_le_of_opNorm_le {k m : ℕ} [NeZero k]
    (ℐ : Finset (Finset (Fin k))) (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ)
    (a : Fin k → ℝ) {S S_hat : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef)
    (hS_hat : S_hat.IsHermitian)
    (hδ : ‖S_hat - S‖ ≤ hS.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ / 2)
    {n_hat : Finset (Fin k) → ℕ} {lam_hat : ∀ I : Finset (Fin k), I → ℝ}
    (hmin : ∀ n lam, SatisfiesBudget ℐ c B n → IsAlgUnbiased ℐ a n lam →
      multiPPIRisk ℐ S_hat n_hat lam_hat ≤ multiPPIRisk ℐ S_hat n lam)
    (hne : ∃ n, SatisfiesBudget ℐ c B n ∧ CoversSupport ℐ a n) :
    let γ_min := hS.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    multiPPIRisk ℐ S n_hat lam_hat ≤
      (1 + 4 * ‖S_hat - S‖ / γ_min) * optimalVariance ℐ c B S a := by
  intro γ_min; have hγ_pos := eigenvalues₀_last_pos_of_posDef hS
  have hfac_pos : 0 < 1 + 4 * ‖S_hat - S‖ / γ_min := by positivity
  rw [← div_le_iff₀' hfac_pos]; refine le_optimalVariance hne fun n hBn hcovn ↦ ?_
  rw [div_le_iff₀' hfac_pos, ← multiPPIRisk_optWeights hS hcovn]
  exact multiPPIRisk_sub_le_mul_of_opNorm_le ℐ c B a hS hS_hat hδ hmin hBn
    (isAlgUnbiased_optWeights hS hcovn)
/-- Classical-baseline form of `\label{thm:finite-sample-v2-1}`. -/
theorem multiPPIRisk_sub_le_classicalBaseline_of_opNorm_le {k m : ℕ} [NeZero k]
    (ℐ : Finset (Finset (Fin k))) (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ)
    (a : Fin k → ℝ) {S S_hat : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef)
    (hS_hat : S_hat.IsHermitian)
    (hδ : ‖S_hat - S‖ ≤ hS.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ / 2)
    {n_hat : Finset (Fin k) → ℕ} {lam_hat : ∀ I : Finset (Fin k), I → ℝ}
    (hmin : ∀ n lam, SatisfiesBudget ℐ c B n → IsAlgUnbiased ℐ a n lam →
      multiPPIRisk ℐ S_hat n_hat lam_hat ≤ multiPPIRisk ℐ S_hat n lam)
    {I₀ : Finset (Fin k)} (hI₀ : I₀ ∈ ℐ) {n₀ : ℕ} (hn₀ : 0 < n₀)
    (hB₀ : SatisfiesBudget ℐ c B (fun I ↦ if I = I₀ then n₀ else 0))
    (ha : ∀ i : Fin k, a i ≠ 0 → i ∈ I₀) :
    let γ_min := hS.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    multiPPIRisk ℐ S n_hat lam_hat ≤
      optimalVariance ℐ c B S a + 4 * ‖S_hat - S‖ / γ_min * classicalBaselineVar S a n₀ := by
  intro γ_min; have hγ_pos := eigenvalues₀_last_pos_of_posDef hS
  have hmain := multiPPIRisk_sub_le_of_opNorm_le ℐ c B a hS hS_hat hδ hmin
    ⟨fun I ↦ if I = I₀ then n₀ else 0, hB₀, coversSupport_single_subset hI₀ hn₀ ha⟩
  have hmul : 4 * ‖S_hat - S‖ / γ_min * optimalVariance ℐ c B S a ≤
      4 * ‖S_hat - S‖ / γ_min * classicalBaselineVar S a n₀ := mul_le_mul_of_nonneg_left
    (optimalVariance_le_classicalBaselineVar hS.posSemidef hI₀ hn₀ hB₀ ha) (by positivity)
  linarith
/-- Evaluation-MSE form of `\label{thm:finite-sample-v2-1}` for any `P ∈ covDistSet S`. -/
theorem mse_multiPPIFun_sub_le_of_opNorm_le {k m : ℕ} [NeZero k]
    (ℐ : Finset (Finset (Fin k))) (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ)
    (a : Fin k → ℝ) {S S_hat : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef)
    (hS_hat : S_hat.IsHermitian)
    (hδ : ‖S_hat - S‖ ≤ hS.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ / 2)
    {n_hat : Finset (Fin k) → ℕ} {lam_hat : ∀ I : Finset (Fin k), I → ℝ}
    (hlam_hat : IsAlgUnbiased ℐ a n_hat lam_hat)
    (hmin : ∀ n lam, SatisfiesBudget ℐ c B n → IsAlgUnbiased ℐ a n lam →
      multiPPIRisk ℐ S_hat n_hat lam_hat ≤ multiPPIRisk ℐ S_hat n lam)
    {I₀ : Finset (Fin k)} (hI₀ : I₀ ∈ ℐ) {n₀ : ℕ} (hn₀ : 0 < n₀)
    (hB₀ : SatisfiesBudget ℐ c B (fun I ↦ if I = I₀ then n₀ else 0))
    (ha : ∀ i : Fin k, a i ≠ 0 → i ∈ I₀)
    {P : Measure (EuclideanSpace ℝ (Fin k))} (hP : P ∈ covDistSet S) :
    let γ_min := hS.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    ∫ z, (multiPPIFun ℐ n_hat lam_hat z - targetParam a P) ^ 2 ∂sampleMeasure ℐ n_hat P ≤
      optimalVariance ℐ c B S a + 4 * ‖S_hat - S‖ / γ_min * classicalBaselineVar S a n₀ := by
  rw [integral_sub_targetParam_sq_multiPPIFun ℐ hP hlam_hat]
  exact multiPPIRisk_sub_le_classicalBaseline_of_opNorm_le ℐ c B a hS hS_hat hδ hmin hI₀ hn₀
    hB₀ ha
end OpNormStability

section FrobeniusStability
open scoped Matrix.Norms.Frobenius
/-- The Euclidean operator norm of a real matrix is bounded above by its Frobenius norm. -/
theorem l2_opNorm_le_frobeniusNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    @Norm.norm (Matrix ι ι ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A ≤ ‖A‖ := by
  have hsum : 0 ≤ ∑ i : ι, ∑ j : ι, (A i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : ‖A‖ ^ 2 = ∑ i : ι, ∑ j : ι, (A i j) ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℝ), Matrix.frobenius_real_inner_eq_sum_mul, RCLike.re_to_real]
    simp_rw [sq]
  rw [← Real.sqrt_sq (norm_nonneg A), hsq, Matrix.l2_opNorm_def, LinearEquiv.trans_apply]
  refine (LinearMap.toContinuousLinearMap _).opNorm_le_bound (Real.sqrt_nonneg _) fun x ↦
    le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))
  rw [mul_pow, Real.sq_sqrt hsum, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have hv : ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (𝕜 := ℝ) A)) x).ofLp i =
      ∑ j : ι, A i j * x.ofLp j := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hv, Real.norm_eq_abs, sq_abs]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j)
    (fun j ↦ x.ofLp j)).trans_eq (by simp [Real.norm_eq_abs, sq_abs])
/-- **Stability of MultiPPI in Frobenius norm**. -/
theorem multiPPIRisk_sub_le_of_frobenius_le {k m : ℕ} [NeZero k]
    (ℐ : Finset (Finset (Fin k))) (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ)
    (a : Fin k → ℝ) {S S_hat : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef)
    (hS_hat : S_hat.IsHermitian)
    (hδ : ‖S_hat - S‖ ≤ hS.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ / 2)
    {n_hat : Finset (Fin k) → ℕ} {lam_hat : ∀ I : Finset (Fin k), I → ℝ}
    (hmin : ∀ n lam, SatisfiesBudget ℐ c B n → IsAlgUnbiased ℐ a n lam →
      multiPPIRisk ℐ S_hat n_hat lam_hat ≤ multiPPIRisk ℐ S_hat n lam)
    {I₀ : Finset (Fin k)} (hI₀ : I₀ ∈ ℐ) {n₀ : ℕ} (hn₀ : 0 < n₀)
    (hB₀ : SatisfiesBudget ℐ c B (fun I ↦ if I = I₀ then n₀ else 0))
    (ha : ∀ i : Fin k, a i ≠ 0 → i ∈ I₀) :
    let γ_min := hS.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    multiPPIRisk ℐ S n_hat lam_hat ≤
      optimalVariance ℐ c B S a + 4 * ‖S_hat - S‖ / γ_min * classicalBaselineVar S a n₀ := by
  intro γ_min; have hγ_pos := eigenvalues₀_last_pos_of_posDef hS
  have hcls_nn : 0 ≤ classicalBaselineVar S a n₀ :=
    div_nonneg (hS.posSemidef.dotProduct_mulVec_nonneg a) (Nat.cast_nonneg _)
  exact (multiPPIRisk_sub_le_classicalBaseline_of_opNorm_le ℐ c B a hS hS_hat
    ((l2_opNorm_le_frobeniusNorm (S_hat - S)).trans hδ) hmin hI₀ hn₀ hB₀ ha).trans
    (add_le_add le_rfl (by gcongr; exact l2_opNorm_le_frobeniusNorm _))
/-- Evaluation-MSE form of `\label{thm:stab}` for any `P ∈ covDistSet S`. -/
theorem mse_multiPPIFun_sub_le_of_frobenius_le {k m : ℕ} [NeZero k]
    (ℐ : Finset (Finset (Fin k))) (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ)
    (a : Fin k → ℝ) {S S_hat : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef)
    (hS_hat : S_hat.IsHermitian)
    (hδ : ‖S_hat - S‖ ≤ hS.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ / 2)
    {n_hat : Finset (Fin k) → ℕ} {lam_hat : ∀ I : Finset (Fin k), I → ℝ}
    (hlam_hat : IsAlgUnbiased ℐ a n_hat lam_hat)
    (hmin : ∀ n lam, SatisfiesBudget ℐ c B n → IsAlgUnbiased ℐ a n lam →
      multiPPIRisk ℐ S_hat n_hat lam_hat ≤ multiPPIRisk ℐ S_hat n lam)
    {I₀ : Finset (Fin k)} (hI₀ : I₀ ∈ ℐ) {n₀ : ℕ} (hn₀ : 0 < n₀)
    (hB₀ : SatisfiesBudget ℐ c B (fun I ↦ if I = I₀ then n₀ else 0))
    (ha : ∀ i : Fin k, a i ≠ 0 → i ∈ I₀)
    {P : Measure (EuclideanSpace ℝ (Fin k))} (hP : P ∈ covDistSet S) :
    let γ_min := hS.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    ∫ z, (multiPPIFun ℐ n_hat lam_hat z - targetParam a P) ^ 2 ∂sampleMeasure ℐ n_hat P ≤
      optimalVariance ℐ c B S a + 4 * ‖S_hat - S‖ / γ_min * classicalBaselineVar S a n₀ := by
  rw [integral_sub_targetParam_sq_multiPPIFun ℐ hP hlam_hat]
  exact multiPPIRisk_sub_le_of_frobenius_le ℐ c B a hS hS_hat hδ hmin hI₀ hn₀ hB₀ ha
end FrobeniusStability

/-! ### 3. Measurable `MultiAllocate` selection, `\label{cor:subg}` -/
section MeasurableSelection
variable {k m : ℕ}
private lemma continuous_coordZeroPad (I : Finset (Fin k)) :
    Continuous (fun S : Matrix (Fin k) (Fin k) ℝ ↦ coordZeroPad S I) :=
  continuous_matrix fun i j ↦ by
    simp only [coordZeroPad_apply]; split_ifs
    exacts [(continuous_apply j).comp (continuous_apply i), continuous_const]
private lemma continuous_principalSubmatrix (I : Finset (Fin k)) :
    Continuous (fun S : Matrix (Fin k) (Fin k) ℝ ↦ principalSubmatrix S I) :=
  continuous_matrix fun i j ↦ by
    simp_rw [principalSubmatrix_apply]; exact (continuous_apply j.1).comp (continuous_apply i.1)
/-- `S ↦ infoMatrix ℐ S ν` is Borel measurable on `Matrix (Fin k) (Fin k) ℝ`. -/
theorem measurable_infoMatrix (ℐ : Finset (Finset (Fin k))) (ν : Finset (Fin k) → ℝ) :
    Measurable (fun S : Matrix (Fin k) (Fin k) ℝ ↦ infoMatrix ℐ S ν) := by
  simp_rw [infoMatrix_def]
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.measurable_sum ℐ fun I _ ↦ ((measurable_pi_apply j).comp
    ((measurable_pi_apply i).comp (Matrix.measurable_hermitianPseudoInverse.comp
      (continuous_coordZeroPad I).measurable))).const_mul (ν I)
/-- `S ↦ allocMinVar ℐ S a ν` is Borel measurable on `Matrix (Fin k) (Fin k) ℝ`. -/
theorem measurable_allocMinVar (ℐ : Finset (Finset (Fin k))) (a : Fin k → ℝ)
    (ν : Finset (Fin k) → ℝ) :
    Measurable (fun S : Matrix (Fin k) (Fin k) ℝ ↦ allocMinVar ℐ S a ν) := by
  simp_rw [allocMinVar_def]
  have hcont : Continuous (fun M : Matrix (Fin k) (Fin k) ℝ ↦ a ⬝ᵥ M *ᵥ a) := by
    simp only [dotProduct, mulVec]
    exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul
      (continuous_finsetSum Finset.univ fun j _ ↦
        (show Continuous fun M : Matrix (Fin k) (Fin k) ℝ ↦ M i j from
          (continuous_apply j).comp (continuous_apply i)).mul continuous_const)
  exact hcont.measurable.comp
    (Matrix.measurable_hermitianPseudoInverse.comp (measurable_infoMatrix ℐ ν))
/-- `S ↦ optWeights ℐ S a ν I` is Borel measurable on `Matrix (Fin k) (Fin k) ℝ`. -/
theorem measurable_optWeights (ℐ : Finset (Finset (Fin k))) (a : Fin k → ℝ)
    (ν : Finset (Fin k) → ℝ) (I : Finset (Fin k)) :
    Measurable (fun S : Matrix (Fin k) (Fin k) ℝ ↦ optWeights ℐ S a ν I) := by
  simp_rw [optWeights_def]
  have hinv := TauCeti.measurable_matrix_inv.comp (continuous_principalSubmatrix I).measurable
  have hpinv := Matrix.measurable_hermitianPseudoInverse.comp (measurable_infoMatrix ℐ ν)
  refine Measurable.const_smul (measurable_pi_iff.mpr fun i ↦ ?_) (ν I)
  simp only [mulVec, dotProduct, coordProjVec_apply]
  exact Finset.measurable_sum Finset.univ fun j _ ↦ ((measurable_pi_apply j).comp
    ((measurable_pi_apply i).comp hinv)).mul (Finset.measurable_sum Finset.univ fun r _ ↦
      ((measurable_pi_apply r).comp ((measurable_pi_apply j.1).comp hpinv)).mul measurable_const)
private lemma finite_discreteFeasibleSetCover {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    (hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin m, 0 < c I ℓ) (B : Fin m → ℝ) (a : Fin k → ℝ) :
    (discreteFeasibleSetCover ℐ c B a).Finite := by
  classical
  let ub : Finset (Fin k) → ℕ :=
    fun I ↦ if hI : I ∈ ℐ then ⌊B (hc_pos I hI).choose / c I (hc_pos I hI).choose⌋₊ else 0
  refine (Set.Finite.pi fun I ↦ Set.finite_Iic (ub I)).subset fun n hn I _ ↦ ?_
  rw [mem_discreteFeasibleSetCover_iff, satisfiesBudget_iff] at hn
  by_cases hI : I ∈ ℐ
  · simp only [Set.mem_Iic, ub, hI, ↓reduceDIte]
    exact Nat.le_floor ((le_div_iff₀ (hc_pos I hI).choose_spec).mpr ((Finset.single_le_sum
      (fun J hJ ↦ mul_nonneg (Nat.cast_nonneg _) (hc_nonneg J hJ _)) hI).trans (hn.2.1 _)))
  · simp [ub, hI, hn.1 I hI]
private noncomputable def discreteFeasibleFinset (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ) (a : Fin k → ℝ) :
    Finset (Finset (Fin k) → ℕ) := by
  classical exact if h : (discreteFeasibleSetCover ℐ c B a).Finite then h.toFinset else ∅
private noncomputable def argminRiskAlloc (ℐ : Finset (Finset (Fin k))) (a : Fin k → ℝ)
    (S : Matrix (Fin k) (Fin k) ℝ) : List (Finset (Fin k) → ℕ) → (Finset (Fin k) → ℕ)
  | [] => fun _ ↦ 0
  | [n] => n
  | n :: ns => let n' := argminRiskAlloc ℐ a S ns
      if allocMinVar ℐ S a (fun I ↦ (n I : ℝ)) ≤ allocMinVar ℐ S a (fun I ↦ (n' I : ℝ))
      then n else n'
private lemma argminRiskAlloc_mem (ℐ : Finset (Finset (Fin k))) (a : Fin k → ℝ)
    (S : Matrix (Fin k) (Fin k) ℝ) :
    ∀ {L : List (Finset (Fin k) → ℕ)}, L ≠ [] → argminRiskAlloc ℐ a S L ∈ L
  | [], h => absurd rfl h
  | [_], _ => by simp [argminRiskAlloc]
  | n :: _ :: _, _ => by
      dsimp only [argminRiskAlloc]; split_ifs
      exacts [by simp, List.mem_cons_of_mem n (argminRiskAlloc_mem ℐ a S (by simp))]
private lemma argminRiskAlloc_le (ℐ : Finset (Finset (Fin k))) (a : Fin k → ℝ)
    (S : Matrix (Fin k) (Fin k) ℝ) :
    ∀ {L : List (Finset (Fin k) → ℕ)} {n : Finset (Fin k) → ℕ}, n ∈ L →
      allocMinVar ℐ S a (fun I ↦ (argminRiskAlloc ℐ a S L I : ℝ)) ≤
        allocMinVar ℐ S a (fun I ↦ (n I : ℝ))
  | [], _, hn => absurd hn List.not_mem_nil
  | [_], _, hn => by simp only [List.mem_singleton] at hn; subst hn; simp [argminRiskAlloc]
  | _ :: m₁ :: ms, _, hn => by
      dsimp only [argminRiskAlloc]
      have ih {x} (hx : x ∈ m₁ :: ms) := argminRiskAlloc_le ℐ a S hx
      rcases List.mem_cons.mp hn with rfl | hx <;> split_ifs with hle
      exacts [le_rfl, (not_le.mp hle).le, hle.trans (ih hx), ih hx]
private lemma measurable_argminRiskAlloc_and_val (ℐ : Finset (Finset (Fin k))) (a : Fin k → ℝ) :
    ∀ L : List (Finset (Fin k) → ℕ),
      Measurable (fun S : Matrix (Fin k) (Fin k) ℝ ↦ argminRiskAlloc ℐ a S L) ∧
        Measurable (fun S : Matrix (Fin k) (Fin k) ℝ ↦
          allocMinVar ℐ S a (fun I ↦ (argminRiskAlloc ℐ a S L I : ℝ)))
  | [] => ⟨measurable_const, by simpa [argminRiskAlloc] using measurable_allocMinVar ℐ a _⟩
  | [n] => ⟨measurable_const, by simpa [argminRiskAlloc] using measurable_allocMinVar ℐ a _⟩
  | n :: n' :: ns => by
      classical
      obtain ⟨iha, ihr⟩ := measurable_argminRiskAlloc_and_val ℐ a (n' :: ns)
      have hrn := measurable_allocMinVar ℐ a (fun I ↦ (n I : ℝ))
      let A : Set (Matrix (Fin k) (Fin k) ℝ) := {S | allocMinVar ℐ S a (fun I ↦ (n I : ℝ)) ≤
        allocMinVar ℐ S a (fun I ↦ (argminRiskAlloc ℐ a S (n' :: ns) I : ℝ))}
      have hset : MeasurableSet A := measurableSet_le hrn ihr
      have hite : (fun S ↦ argminRiskAlloc ℐ a S (n :: n' :: ns)) =
          fun S ↦ if S ∈ A then n else argminRiskAlloc ℐ a S (n' :: ns) := by
        ext S; simp only [argminRiskAlloc, A, Set.mem_ofPred_eq]
      have hfn : (fun S ↦ allocMinVar ℐ S a (fun I ↦ (argminRiskAlloc ℐ a S (n :: n' :: ns) I :
          ℝ))) = fun S ↦ if S ∈ A then allocMinVar ℐ S a (fun I ↦ (n I : ℝ))
            else allocMinVar ℐ S a (fun I ↦ (argminRiskAlloc ℐ a S (n' :: ns) I : ℝ)) := by
        ext S; simp only [argminRiskAlloc, A, Set.mem_ofPred_eq]; split_ifs <;> rfl
      exact ⟨hite ▸ Measurable.ite hset measurable_const iha, hfn ▸ Measurable.ite hset hrn ihr⟩
/-- Canonical Borel-measurable `MultiAllocate(S)` integer allocation selector. -/
noncomputable def multiAllocateAlloc (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ) (a : Fin k → ℝ)
    (S : Matrix (Fin k) (Fin k) ℝ) : Finset (Fin k) → ℕ :=
  argminRiskAlloc ℐ a S (discreteFeasibleFinset ℐ c B a).toList
/-- Canonical `MultiAllocate(S)` optimal weights associated with `multiAllocateAlloc`. -/
noncomputable def multiAllocateWeights (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ) (a : Fin k → ℝ)
    (S : Matrix (Fin k) (Fin k) ℝ) : ∀ I : Finset (Fin k), I → ℝ :=
  optWeights ℐ S a (fun I ↦ (multiAllocateAlloc ℐ c B a S I : ℝ))
theorem multiAllocateWeights_def (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ) (a : Fin k → ℝ)
    (S : Matrix (Fin k) (Fin k) ℝ) : multiAllocateWeights ℐ c B a S =
      optWeights ℐ S a (fun I ↦ (multiAllocateAlloc ℐ c B a S I : ℝ)) := by rfl
/-- Excess risk `R(MultiAllocate(S_hat)) - OPT(S)` of the empirical `MultiAllocate` selector. -/
noncomputable def multiAllocateExcessRisk (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ) (a : Fin k → ℝ)
    (S S_hat : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  multiPPIRisk ℐ S (multiAllocateAlloc ℐ c B a S_hat) (multiAllocateWeights ℐ c B a S_hat) -
    optimalVariance ℐ c B S a
theorem multiAllocateExcessRisk_def (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ) (a : Fin k → ℝ)
    (S S_hat : Matrix (Fin k) (Fin k) ℝ) : multiAllocateExcessRisk ℐ c B a S S_hat =
      multiPPIRisk ℐ S (multiAllocateAlloc ℐ c B a S_hat) (multiAllocateWeights ℐ c B a S_hat) -
        optimalVariance ℐ c B S a := by rfl
/-- Feasibility and optimality of `(multiAllocateAlloc, multiAllocateWeights)` for `S.PosDef`. -/
theorem multiAllocate_feasible_and_min {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    (hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin m, 0 < c I ℓ) (B : Fin m → ℝ) (a : Fin k → ℝ)
    (hne : ∃ n, SatisfiesBudget ℐ c B n ∧ CoversSupport ℐ a n)
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) :
    SatisfiesBudget ℐ c B (multiAllocateAlloc ℐ c B a S) ∧
      CoversSupport ℐ a (multiAllocateAlloc ℐ c B a S) ∧
      IsAlgUnbiased ℐ a (multiAllocateAlloc ℐ c B a S) (multiAllocateWeights ℐ c B a S) ∧
      ∀ n lam, SatisfiesBudget ℐ c B n → IsAlgUnbiased ℐ a n lam →
        multiPPIRisk ℐ S (multiAllocateAlloc ℐ c B a S) (multiAllocateWeights ℐ c B a S) ≤
          multiPPIRisk ℐ S n lam := by
  classical
  have hfin := finite_discreteFeasibleSetCover hc_nonneg hc_pos B a
  have hmem_iff (n : Finset (Fin k) → ℕ) :
      n ∈ (discreteFeasibleFinset ℐ c B a).toList ↔ n ∈ discreteFeasibleSetCover ℐ c B a := by
    rw [Finset.mem_toList, discreteFeasibleFinset]; split_ifs; exact Set.Finite.mem_toFinset _
  have hrestrict {n : Finset (Fin k) → ℕ} (hBn : SatisfiesBudget ℐ c B n)
      (hcov : CoversSupport ℐ a n) :
      (fun I ↦ if I ∈ ℐ then n I else 0) ∈ (discreteFeasibleFinset ℐ c B a).toList := by
    rw [hmem_iff, mem_discreteFeasibleSetCover_iff, satisfiesBudget_iff, coversSupport_iff]
    refine ⟨fun I hI ↦ by simp [hI], fun ℓ ↦ (Finset.sum_congr rfl fun I hI ↦ by
      simp [hI]).le.trans ((satisfiesBudget_iff.mp hBn) ℓ), fun i hai ↦ ?_⟩
    obtain ⟨I, hI, hp, hiI⟩ := (coversSupport_iff.mp hcov) i hai
    exact ⟨I, hI, by simpa [hI] using hp, hiI⟩
  obtain ⟨n₀, hBn₀, hcovn₀⟩ := hne
  have hmem := (hmem_iff _).mp
    (argminRiskAlloc_mem ℐ a S (List.ne_nil_of_mem (hrestrict hBn₀ hcovn₀)))
  rw [mem_discreteFeasibleSetCover_iff] at hmem
  refine ⟨hmem.2.1, hmem.2.2, isAlgUnbiased_optWeights hS hmem.2.2, fun n lam hBn hlam ↦ ?_⟩
  rw [multiAllocateWeights_def, multiAllocateAlloc, multiPPIRisk_optWeights hS hmem.2.2]
  have hinfo : infoMatrix ℐ S (fun I ↦ ((if I ∈ ℐ then n I else 0 : ℕ) : ℝ)) =
      infoMatrix ℐ S (fun I ↦ (n I : ℝ)) := by
    simp only [infoMatrix_def]; exact Finset.sum_congr rfl fun I hI ↦ by simp [hI]
  exact ((argminRiskAlloc_le ℐ a S (hrestrict hBn ((exists_isAlgUnbiased_iff ℐ a n).mp
    ⟨lam, hlam⟩))).trans_eq (by simp only [allocMinVar_def, hinfo])).trans
    (allocMinVar_le_multiPPIRisk hS hlam)
/-- Borel measurability of `multiPPIRisk` composed with `MultiAllocate`. -/
theorem measurable_multiPPIRisk_multiAllocate (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ) (a : Fin k → ℝ)
    (S_true : Matrix (Fin k) (Fin k) ℝ) :
    Measurable (fun S : Matrix (Fin k) (Fin k) ℝ ↦
      multiPPIRisk ℐ S_true (multiAllocateAlloc ℐ c B a S) (multiAllocateWeights ℐ c B a S)) := by
  classical
  have hmeas_alloc := (measurable_argminRiskAlloc_and_val ℐ a
    (discreteFeasibleFinset ℐ c B a).toList).1
  by_cases hne : (discreteFeasibleFinset ℐ c B a).Nonempty
  · have hmem (S : Matrix (Fin k) (Fin k) ℝ) :
        multiAllocateAlloc ℐ c B a S ∈ discreteFeasibleFinset ℐ c B a := by
      rw [multiAllocateAlloc, ← Finset.mem_toList]
      exact argminRiskAlloc_mem ℐ a S (List.ne_nil_of_mem (Finset.mem_toList.mpr hne.choose_spec))
    rw [show (fun S : Matrix (Fin k) (Fin k) ℝ ↦ multiPPIRisk ℐ S_true
        (multiAllocateAlloc ℐ c B a S) (multiAllocateWeights ℐ c B a S)) =
        fun S ↦ ∑ n ∈ discreteFeasibleFinset ℐ c B a, if multiAllocateAlloc ℐ c B a S = n then
          multiPPIRisk ℐ S_true n (optWeights ℐ S a (fun I ↦ (n I : ℝ))) else 0 by
      ext S; rw [Finset.sum_eq_single (multiAllocateAlloc ℐ c B a S) (fun n _ hne' ↦
        ite_eq_right_iff.mpr fun h ↦ (hne' h.symm).elim) (fun hnot ↦ (hnot (hmem S)).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), multiAllocateWeights_def]]
    refine Finset.measurable_sum _ fun n _ ↦
      Measurable.ite (measurableSet_eq_fun hmeas_alloc measurable_const) ?_ measurable_const
    simp_rw [multiPPIRisk_def]
    refine Finset.measurable_sum _ fun I _ ↦ Measurable.const_mul ?_ (n I : ℝ)⁻¹
    have hlam := measurable_optWeights ℐ a (fun J ↦ (n J : ℝ)) I; simp only [dotProduct, mulVec]
    exact Finset.measurable_sum _ fun i _ ↦ ((measurable_pi_apply i).comp hlam).mul
      (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul ((measurable_pi_apply j).comp hlam))
  · rw [show (fun S : Matrix (Fin k) (Fin k) ℝ ↦ multiPPIRisk ℐ S_true
        (multiAllocateAlloc ℐ c B a S) (multiAllocateWeights ℐ c B a S)) = fun _ ↦ 0 by
      ext S; simp [multiPPIRisk_def, multiAllocateAlloc, Finset.not_nonempty_iff_eq_empty.mp hne,
        argminRiskAlloc]]; exact measurable_const
/-- Borel measurability of `empiricalCovMatrix` on sample tuples. -/
theorem aemeasurable_empiricalCovMatrix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {X : Fin N → Ω → EuclideanSpace ℝ (Fin k)} {X₀ : Ω → EuclideanSpace ℝ (Fin k)}
    (hd : ∀ j : Fin N, IdentDistrib (X j) X₀ P P) :
    AEMeasurable (fun ω ↦ empiricalCovMatrix (fun j ↦ X j ω)) P := by
  have hc (j : Fin N) (i : Fin k) :
      Continuous (fun x : Fin N → EuclideanSpace ℝ (Fin k) ↦ (x j).ofLp i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) i).comp (continuous_apply j)
  have hcont : Continuous (empiricalCovMatrix : (Fin N → EuclideanSpace ℝ (Fin k)) →
      Matrix (Fin k) (Fin k) ℝ) := continuous_matrix fun a b ↦ by
    simp_rw [empiricalCovMatrix_apply, sampleMeanVec_apply]
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦
      ((hc j a).sub (continuous_const.mul (continuous_finsetSum _ fun r _ ↦ hc r a))).mul
        ((hc j b).sub (continuous_const.mul (continuous_finsetSum _ fun r _ ↦ hc r b))))
  exact hcont.measurable.comp_aemeasurable (AEMeasurable.of_eval fun j ↦ (hd j).aemeasurable_fst)
end MeasurableSelection

section EmpiricalBounds
open scoped Matrix.Norms.L2Operator
/-- Good-event expectation bound for any random Hermitian covariance estimator `S_hat`. -/
theorem setIntegral_excessRisk_le_of_norm_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k m : ℕ} [NeZero k]
    (ℐ : Finset (Finset (Fin k))) (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ)
    (a : Fin k → ℝ) {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef)
    {S_hat : Ω → Matrix (Fin k) (Fin k) ℝ} (hS_hat_herm : ∀ ω, (S_hat ω).IsHermitian)
    (hnorm_int : Integrable (fun ω ↦ ‖S_hat ω - S‖) P)
    {n_hat : Ω → Finset (Fin k) → ℕ} {lam_hat : Ω → ∀ I : Finset (Fin k), I → ℝ}
    (hfeas : ∀ ω, ‖S_hat ω - S‖ ≤ hS.isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ / 2 →
      SatisfiesBudget ℐ c B (n_hat ω) ∧ IsAlgUnbiased ℐ a (n_hat ω) (lam_hat ω))
    (hmin : ∀ ω, ‖S_hat ω - S‖ ≤ hS.isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ / 2 →
      ∀ n lam, SatisfiesBudget ℐ c B n → IsAlgUnbiased ℐ a n lam →
        multiPPIRisk ℐ (S_hat ω) (n_hat ω) (lam_hat ω) ≤ multiPPIRisk ℐ (S_hat ω) n lam)
    {I₀ : Finset (Fin k)} (hI₀ : I₀ ∈ ℐ) {n₀ : ℕ} (hn₀ : 0 < n₀)
    (hB₀ : SatisfiesBudget ℐ c B (fun I ↦ if I = I₀ then n₀ else 0))
    (ha : ∀ i : Fin k, a i ≠ 0 → i ∈ I₀)
    (hmeas : AEStronglyMeasurable (fun ω ↦ multiPPIRisk ℐ S (n_hat ω) (lam_hat ω))
      (P.restrict {ω | ‖S_hat ω - S‖ ≤ hS.isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ / 2})) :
    let γ_min := hS.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let E := {ω | ‖S_hat ω - S‖ ≤ γ_min / 2}
    IntegrableOn (fun ω ↦ multiPPIRisk ℐ S (n_hat ω) (lam_hat ω) - optimalVariance ℐ c B S a)
      E P ∧
    ∫ ω in E, (multiPPIRisk ℐ S (n_hat ω) (lam_hat ω) - optimalVariance ℐ c B S a) ∂P ≤
      4 * classicalBaselineVar S a n₀ / γ_min * ∫ ω, ‖S_hat ω - S‖ ∂P := by
  intro γ_min E; have hγ_pos := eigenvalues₀_last_pos_of_posDef hS
  have hcls_nn : 0 ≤ classicalBaselineVar S a n₀ :=
    div_nonneg (hS.posSemidef.dotProduct_mulVec_nonneg a) (Nat.cast_nonneg _)
  set C := 4 * classicalBaselineVar S a n₀ / γ_min
  have hmaj : Integrable (fun ω ↦ C * ‖S_hat ω - S‖) (P.restrict E) :=
    (hnorm_int.const_mul C).restrict
  have hE_ae : ∀ᵐ ω ∂(P.restrict E), ω ∈ E := ae_restrict_mem₀
    (hnorm_int.aestronglyMeasurable.nullMeasurableSet_le aestronglyMeasurable_const)
  let f : Ω → ℝ := fun ω ↦ multiPPIRisk ℐ S (n_hat ω) (lam_hat ω) - optimalVariance ℐ c B S a
  have hpt : ∀ᵐ ω ∂(P.restrict E), f ω ≤ C * ‖S_hat ω - S‖ := hE_ae.mono fun ω hω ↦ by
    have hbd := multiPPIRisk_sub_le_classicalBaseline_of_opNorm_le ℐ c B a hS (hS_hat_herm ω)
      hω (hmin ω hω) hI₀ hn₀ hB₀ ha
    dsimp only at hbd; linarith [show 4 * ‖S_hat ω - S‖ / γ_min * classicalBaselineVar S a n₀ =
      C * ‖S_hat ω - S‖ by dsimp [C]; ring]
  have hnn : ∀ᵐ ω ∂(P.restrict E), 0 ≤ f ω := hE_ae.mono fun ω hω ↦ sub_nonneg.mpr
    ((optimalVariance_le_allocMinVar hS.posSemidef (hfeas ω hω).1 ((exists_isAlgUnbiased_iff ℐ a
      (n_hat ω)).mp ⟨lam_hat ω, (hfeas ω hω).2⟩)).trans (allocMinVar_le_multiPPIRisk hS
      (hfeas ω hω).2))
  have hint_on : IntegrableOn f E P := hmaj.mono' (hmeas.sub aestronglyMeasurable_const)
    (by filter_upwards [hnn, hpt] with ω h0 h1; rwa [Real.norm_of_nonneg h0])
  exact ⟨hint_on, (integral_mono_ae hint_on hmaj hpt).trans ((setIntegral_le_integral
    (hnorm_int.const_mul C) (ae_of_all _ fun _ ↦ by positivity)).trans_eq
    (integral_const_mul C _))⟩
/-- Good-event expectation bound specialized to `MultiAllocate(S_hat)`. -/
theorem setIntegral_multiAllocate_excessRisk_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k m : ℕ} [NeZero k]
    (ℐ : Finset (Finset (Fin k))) {c : Finset (Fin k) → Fin m → ℝ}
    (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    (hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin m, 0 < c I ℓ) (B : Fin m → ℝ) (a : Fin k → ℝ)
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef)
    {S_hat : Ω → Matrix (Fin k) (Fin k) ℝ} (hS_hat_herm : ∀ ω, (S_hat ω).IsHermitian)
    (hS_hat_meas : AEMeasurable S_hat P) (hnorm_int : Integrable (fun ω ↦ ‖S_hat ω - S‖) P)
    {I₀ : Finset (Fin k)} (hI₀ : I₀ ∈ ℐ) {n₀ : ℕ} (hn₀ : 0 < n₀)
    (hB₀ : SatisfiesBudget ℐ c B (fun I ↦ if I = I₀ then n₀ else 0))
    (ha : ∀ i : Fin k, a i ≠ 0 → i ∈ I₀) :
    let γ_min := hS.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let E := {ω | ‖S_hat ω - S‖ ≤ γ_min / 2}
    IntegrableOn (fun ω ↦ multiAllocateExcessRisk ℐ c B a S (S_hat ω)) E P ∧
    ∫ ω in E, multiAllocateExcessRisk ℐ c B a S (S_hat ω) ∂P ≤
      4 * classicalBaselineVar S a n₀ / γ_min * ∫ ω, ‖S_hat ω - S‖ ∂P := by
  intro γ_min E
  have hgood (ω : Ω) (hω : ‖S_hat ω - S‖ ≤ γ_min / 2) := multiAllocate_feasible_and_min
    hc_nonneg hc_pos B a ⟨fun I ↦ if I = I₀ then n₀ else 0, hB₀, coversSupport_single_subset
    hI₀ hn₀ ha⟩ (posDef_of_opNorm_sub_le_half hS (hS_hat_herm ω) hω).2
  simpa only [multiAllocateExcessRisk_def] using setIntegral_excessRisk_le_of_norm_integrable
    ℐ c B a hS hS_hat_herm hnorm_int (fun ω hω ↦ ⟨(hgood ω hω).1, (hgood ω hω).2.2.1⟩)
    (fun ω hω ↦ (hgood ω hω).2.2.2) hI₀ hn₀ hB₀ ha (((measurable_multiPPIRisk_multiAllocate
      ℐ c B a S).comp_aemeasurable hS_hat_meas).aestronglyMeasurable.restrict)
private lemma l2_opNorm_vecMulVec_le {k : ℕ} (u : EuclideanSpace ℝ (Fin k)) :
    ‖Matrix.vecMulVec u.ofLp u.ofLp‖ ≤ ‖u‖ ^ 2 := by
  rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply]
  refine (LinearMap.toContinuousLinearMap _).opNorm_le_bound (sq_nonneg ‖u‖) fun w ↦ ?_
  have hlin : (Matrix.vecMulVec u.ofLp u.ofLp).toEuclideanLin w = ⟪u, w⟫_ℝ • u := by
    ext i; simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.vecMulVec_apply, mulVec,
      dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    change ∑ j : Fin k, u.ofLp i * u.ofLp j * w.ofLp j =
      (∑ x : Fin k, w.ofLp x * u.ofLp x) * u.ofLp i
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  change ‖(Matrix.vecMulVec u.ofLp u.ofLp).toEuclideanLin w‖ ≤ _
  rw [hlin, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm u w)
    (norm_nonneg u)).trans_eq (by ring)
private lemma integrable_opNorm_empiricalCovMatrix_sub_of_memLp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {k N : ℕ} {X : Fin N → Ω → EuclideanSpace ℝ (Fin k)}
    (μ : EuclideanSpace ℝ (Fin k)) (S : Matrix (Fin k) (Fin k) ℝ)
    (hL2 : ∀ j : Fin N, MemLp (fun ω ↦ X j ω - μ) 2 P) :
    Integrable (fun ω ↦ ‖empiricalCovMatrix (fun j ↦ X j ω) - S‖) P := by
  have hm := (memLp_finsetSum Finset.univ fun j _ ↦ hL2 j).const_smul (N : ℝ)⁻¹
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin k) ↦ Matrix.vecMulVec z.ofLp z.ofLp) :=
    continuous_matrix fun a b ↦ by
      simp_rw [Matrix.vecMulVec_apply]
      exact (PiLp.continuous_apply 2 _ a).mul (PiLp.continuous_apply 2 _ b)
  simp_rw [show ∀ ω, empiricalCovMatrix (fun j ↦ X j ω) = (N : ℝ)⁻¹ • ∑ j : Fin N,
      Matrix.vecMulVec ((X j ω - μ) - (N : ℝ)⁻¹ • ∑ r : Fin N, (X r ω - μ)).ofLp
        ((X j ω - μ) - (N : ℝ)⁻¹ • ∑ r : Fin N, (X r ω - μ)).ofLp from fun ω ↦ by
    rw [show empiricalCovMatrix (fun j ↦ X j ω) = empiricalCovMatrix (fun j ↦ X j ω - μ) by
      simp [sub_eq_add_neg], empiricalCovMatrix_def, sampleMeanVec_def]]
  refine (((integrable_finsetSum Finset.univ fun j _ ↦ ?_).smul (N : ℝ)⁻¹).sub
    (integrable_const S)).norm
  have hZ := (hL2 j).sub hm
  exact ((memLp_two_iff_integrable_sq_norm hZ.aestronglyMeasurable).mp hZ).mono'
    (hcont.measurable.comp_aemeasurable hZ.aemeasurable).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ l2_opNorm_vecMulVec_le _)
private lemma memLp_two_sub_zero_of_mem_Icc_zero_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {k N : ℕ} {X : Fin N → Ω → EuclideanSpace ℝ (Fin k)}
    {X₀ : Ω → EuclideanSpace ℝ (Fin k)} (hd : ∀ j : Fin N, IdentDistrib (X j) X₀ P P)
    (hb : ∀ᵐ ω ∂P, ∀ i : Fin k, (X₀ ω).ofLp i ∈ Set.Icc (0 : ℝ) 1) (j : Fin N) :
    MemLp (fun ω ↦ X j ω - (0 : EuclideanSpace ℝ (Fin k))) 2 P := by
  have hmeas : MeasurableSet
      {z : EuclideanSpace ℝ (Fin k) | ∀ i : Fin k, z.ofLp i ∈ Set.Icc (0 : ℝ) 1} := by
    rw [show {z : EuclideanSpace ℝ (Fin k) | ∀ i : Fin k, z.ofLp i ∈ Set.Icc (0 : ℝ) 1} =
        ⋂ i : Fin k, (fun z : EuclideanSpace ℝ (Fin k) ↦ z.ofLp i) ⁻¹' Set.Icc 0 1 by ext; simp]
    exact MeasurableSet.iInter fun i ↦ (PiLp.continuous_apply 2 _ i).measurable measurableSet_Icc
  refine MemLp.of_bound ((hd j).aemeasurable_fst.sub_const 0).aestronglyMeasurable
    (Real.sqrt k) ?_
  filter_upwards [(hd j).symm.ae_mem_snd hmeas hb] with ω hω
  rw [sub_zero, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
  exact Real.sqrt_le_sqrt ((Finset.sum_le_sum fun i _ ↦ (by
    nlinarith [(hω i).1, (hω i).2] : (X j ω).ofLp i ^ 2 ≤ 1)).trans_eq (by simp))
private lemma memLp_two_sub_of_isSubgaussianVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k N : ℕ} {X : Fin N → Ω → EuclideanSpace ℝ (Fin k)} {X₀ : Ω → EuclideanSpace ℝ (Fin k)}
    {c : ℝ≥0} (hd : ∀ j : Fin N, IdentDistrib (X j) X₀ P P)
    (hg : IsSubgaussianVec (fun ω ↦ X₀ ω - ∫ ω', X₀ ω' ∂P) c P) (j : Fin N) :
    MemLp (fun ω ↦ X j ω - ∫ ω', X₀ ω' ∂P) 2 P := by
  set μ := ∫ ω', X₀ ω' ∂P
  have hsg : IsSubgaussianVec (fun ω ↦ X j ω - μ) c P := fun u ↦
    (hg u).congr_identDistrib ((hd j).symm.comp (by fun_prop : Measurable fun z ↦ ⟪u, z - μ⟫_ℝ))
  refine (memLp_two_iff_integrable_sq_norm
    ((hd j).aemeasurable_fst.sub_const μ).aestronglyMeasurable).2 ?_
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    ((hsg.hasSubgaussianMGF_coord_euclideanSpace i).memLp 2).integrable_sq
private lemma setIntegral_multiAllocate_empirical_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k m N : ℕ} [NeZero k]
    (ℐ : Finset (Finset (Fin k))) {c : Finset (Fin k) → Fin m → ℝ}
    (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    (hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin m, 0 < c I ℓ) (B : Fin m → ℝ) (a : Fin k → ℝ)
    {X : Fin N → Ω → EuclideanSpace ℝ (Fin k)} {X₀ : Ω → EuclideanSpace ℝ (Fin k)}
    (hd : ∀ j : Fin N, IdentDistrib (X j) X₀ P P) (μ : EuclideanSpace ℝ (Fin k))
    (hL2 : ∀ j : Fin N, MemLp (fun ω ↦ X j ω - μ) 2 P)
    (hS : (TauCeti.covMatrix (P.map X₀)).PosDef) {I₀ : Finset (Fin k)} (hI₀ : I₀ ∈ ℐ)
    {n₀ : ℕ} (hn₀ : 0 < n₀) (hB₀ : SatisfiesBudget ℐ c B (fun I ↦ if I = I₀ then n₀ else 0))
    (ha : ∀ i : Fin k, a i ≠ 0 → i ∈ I₀) :
    let S := TauCeti.covMatrix (P.map X₀)
    let S_hat := fun ω ↦ empiricalCovMatrix (fun j ↦ X j ω)
    let γ_min := hS.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let E := {ω | ‖S_hat ω - S‖ ≤ γ_min / 2}
    IntegrableOn (fun ω ↦ multiAllocateExcessRisk ℐ c B a S (S_hat ω)) E P ∧
    ∫ ω in E, multiAllocateExcessRisk ℐ c B a S (S_hat ω) ∂P ≤
      4 * classicalBaselineVar S a n₀ / γ_min * ∫ ω, ‖S_hat ω - S‖ ∂P :=
  setIntegral_multiAllocate_excessRisk_le ℐ hc_nonneg hc_pos B a hS
    (fun _ ↦ isHermitian_empiricalCovMatrix _) (aemeasurable_empiricalCovMatrix hd)
    (integrable_opNorm_empiricalCovMatrix_sub_of_memLp μ _ hL2) hI₀ hn₀ hB₀ ha
private lemma probReal_excessRisk_le_of_opNorm_prob {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k m : ℕ} [NeZero k]
    (ℐ : Finset (Finset (Fin k))) (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ)
    (a : Fin k → ℝ) {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef)
    {S_hat : Ω → Matrix (Fin k) (Fin k) ℝ} (hS_hat : ∀ ω, (S_hat ω).IsHermitian)
    {n_hat : Ω → Finset (Fin k) → ℕ} {lam_hat : Ω → ∀ I : Finset (Fin k), I → ℝ}
    {δ τ : ℝ} (hprob : 1 - δ ≤ P.real {ω | ‖S_hat ω - S‖ ≤ τ})
    (hτ : τ ≤ hS.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ / 2)
    (hmin : ∀ ω, ‖S_hat ω - S‖ ≤ hS.isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ / 2 →
      ∀ n lam, SatisfiesBudget ℐ c B n → IsAlgUnbiased ℐ a n lam →
        multiPPIRisk ℐ (S_hat ω) (n_hat ω) (lam_hat ω) ≤ multiPPIRisk ℐ (S_hat ω) n lam)
    {I₀ : Finset (Fin k)} (hI₀ : I₀ ∈ ℐ) {n₀ : ℕ} (hn₀ : 0 < n₀)
    (hB₀ : SatisfiesBudget ℐ c B (fun I ↦ if I = I₀ then n₀ else 0))
    (ha : ∀ i : Fin k, a i ≠ 0 → i ∈ I₀) :
    let γ_min := hS.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    1 - δ ≤ P.real {ω | multiPPIRisk ℐ S (n_hat ω) (lam_hat ω) ≤
      optimalVariance ℐ c B S a + 4 * τ / γ_min * classicalBaselineVar S a n₀} := by
  intro γ_min; have hγ_pos := eigenvalues₀_last_pos_of_posDef hS
  have hcls_nn : 0 ≤ classicalBaselineVar S a n₀ :=
    div_nonneg (hS.posSemidef.dotProduct_mulVec_nonneg a) (Nat.cast_nonneg _)
  refine hprob.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _))
  exact (multiPPIRisk_sub_le_classicalBaseline_of_opNorm_le ℐ c B a hS (hS_hat ω)
    (hω.trans hτ) (hmin ω (hω.trans hτ)) hI₀ hn₀ hB₀ ha).trans
    (add_le_add le_rfl (by gcongr; exact hω))
/-- **Bounded `[0, 1]^k` high-probability excess risk bound**:
with probability at least `1 - δ`, excess risk is bounded by
`12 * (√γ_max / γ_min * √(k log(8k/δ)/N) + k log(8k/δ)/(γ_min * N)) * σ²_cls`. -/
theorem probReal_multiPPIRisk_sub_le_of_mem_Icc_zero_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k m N : ℕ} [NeZero k] (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ) (a : Fin k → ℝ)
    {X : Fin N → Ω → EuclideanSpace ℝ (Fin k)} {X₀ : Ω → EuclideanSpace ℝ (Fin k)} (hN : 0 < N)
    (hi : iIndepFun X P) (hd : ∀ j : Fin N, IdentDistrib (X j) X₀ P P)
    (hb : ∀ᵐ ω ∂P, ∀ i : Fin k, (X₀ ω).ofLp i ∈ Set.Icc (0 : ℝ) 1)
    (hS : (TauCeti.covMatrix (P.map X₀)).PosDef)
    {n_hat : Ω → Finset (Fin k) → ℕ} {lam_hat : Ω → ∀ I : Finset (Fin k), I → ℝ}
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hτ : 3 * (Real.sqrt (hS.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * k *
        Real.log (8 * k / δ) / N) + k * Real.log (8 * k / δ) / N) ≤
      hS.isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ / 2)
    (hmin : ∀ ω, ‖empiricalCovMatrix (fun j ↦ X j ω) - TauCeti.covMatrix (P.map X₀)‖ ≤
        hS.isHermitian.eigenvalues₀
          ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ / 2 →
      ∀ n lam, SatisfiesBudget ℐ c B n → IsAlgUnbiased ℐ a n lam →
        multiPPIRisk ℐ (empiricalCovMatrix (fun j ↦ X j ω)) (n_hat ω) (lam_hat ω) ≤
          multiPPIRisk ℐ (empiricalCovMatrix (fun j ↦ X j ω)) n lam)
    {I₀ : Finset (Fin k)} (hI₀ : I₀ ∈ ℐ) {n₀ : ℕ} (hn₀ : 0 < n₀)
    (hB₀ : SatisfiesBudget ℐ c B (fun I ↦ if I = I₀ then n₀ else 0))
    (ha : ∀ i : Fin k, a i ≠ 0 → i ∈ I₀) :
    let S := TauCeti.covMatrix (P.map X₀)
    let γ_min := hS.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let γ_max := hS.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    1 - δ ≤ P.real {ω | multiPPIRisk ℐ S (n_hat ω) (lam_hat ω) ≤ optimalVariance ℐ c B S a +
      12 * (Real.sqrt γ_max / γ_min * Real.sqrt (k * Real.log (8 * k / δ) / N) +
        k * Real.log (8 * k / δ) / (γ_min * N)) * classicalBaselineVar S a n₀} := by
  intro S γ_min γ_max
  have hprob := probReal_empiricalCovMatrix_opNorm_le_of_mem_Icc_zero_one hN hi hd hb hδ0 hδ1
  simp only [Fintype.card_fin, hS.posSemidef.l2_opNorm_eq_eigenvalues₀_zero] at hprob
  have hγ_ne := (eigenvalues₀_last_pos_of_posDef hS).ne'
  have hsqrt := Real.sqrt_mul (y := (k : ℝ) * Real.log (8 * k / δ) / N)
    (hS.posSemidef.eigenvalues₀_nonneg ⟨0, Fintype.card_pos⟩)
  refine (probReal_excessRisk_le_of_opNorm_prob ℐ c B a hS
    (fun _ ↦ isHermitian_empiricalCovMatrix _) hprob hτ hmin hI₀ hn₀ hB₀ ha).trans_eq
    (congrArg P.real (Set.ext fun ω ↦ by
      dsimp only [Set.mem_ofPred_eq]
      rw [show 4 * (3 * (Real.sqrt (γ_max * k * Real.log (8 * k / δ) / N) +
            k * Real.log (8 * k / δ) / N)) / γ_min * classicalBaselineVar S a n₀ =
          12 * (Real.sqrt γ_max / γ_min * Real.sqrt (k * Real.log (8 * k / δ) / N) +
            k * Real.log (8 * k / δ) / (γ_min * N)) * classicalBaselineVar S a n₀ by
        rw [show γ_max * k * Real.log (8 * k / δ) / N = γ_max * (k * Real.log (8 * k / δ) / N) by
          ring, hsqrt]; field_simp [hγ_ne]; ring]))
/-- Logarithmic `δ = 1 / k` specialization of `\label{cor:bounded}` for `2 ≤ k`. -/
theorem probReal_multiPPIRisk_sub_le_of_mem_Icc_zero_one_log {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k m N : ℕ} (hk2 : 2 ≤ k)
    (ℐ : Finset (Finset (Fin k))) (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ)
    (a : Fin k → ℝ) {X : Fin N → Ω → EuclideanSpace ℝ (Fin k)}
    {X₀ : Ω → EuclideanSpace ℝ (Fin k)} (hN : 0 < N) (hi : iIndepFun X P)
    (hd : ∀ j : Fin N, IdentDistrib (X j) X₀ P P)
    (hb : ∀ᵐ ω ∂P, ∀ i : Fin k, (X₀ ω).ofLp i ∈ Set.Icc (0 : ℝ) 1)
    (hS : (TauCeti.covMatrix (P.map X₀)).PosDef)
    {n_hat : Ω → Finset (Fin k) → ℕ} {lam_hat : Ω → ∀ I : Finset (Fin k), I → ℝ}
    (hτ : 3 * (Real.sqrt (hS.isHermitian.eigenvalues₀ ⟨0, by simp; omega⟩ * k *
        Real.log (8 * k / (k : ℝ)⁻¹) / N) + k * Real.log (8 * k / (k : ℝ)⁻¹) / N) ≤
      hS.isHermitian.eigenvalues₀ ⟨Fintype.card (Fin k) - 1, by simp; omega⟩ / 2)
    (hmin : ∀ ω, ‖empiricalCovMatrix (fun j ↦ X j ω) - TauCeti.covMatrix (P.map X₀)‖ ≤
        hS.isHermitian.eigenvalues₀ ⟨Fintype.card (Fin k) - 1, by simp; omega⟩ / 2 →
      ∀ n lam, SatisfiesBudget ℐ c B n → IsAlgUnbiased ℐ a n lam →
        multiPPIRisk ℐ (empiricalCovMatrix (fun j ↦ X j ω)) (n_hat ω) (lam_hat ω) ≤
          multiPPIRisk ℐ (empiricalCovMatrix (fun j ↦ X j ω)) n lam)
    {I₀ : Finset (Fin k)} (hI₀ : I₀ ∈ ℐ) {n₀ : ℕ} (hn₀ : 0 < n₀)
    (hB₀ : SatisfiesBudget ℐ c B (fun I ↦ if I = I₀ then n₀ else 0))
    (ha : ∀ i : Fin k, a i ≠ 0 → i ∈ I₀) :
    let : NeZero k := ⟨by omega⟩
    let S := TauCeti.covMatrix (P.map X₀)
    let γ_min := hS.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let γ_max := hS.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    1 - (k : ℝ)⁻¹ ≤ P.real {ω | multiPPIRisk ℐ S (n_hat ω) (lam_hat ω) ≤
      optimalVariance ℐ c B S a +
        60 * (Real.sqrt γ_max / γ_min * Real.sqrt (k * Real.log k / N) +
          k * Real.log k / (γ_min * N)) * classicalBaselineVar S a n₀} := by
  let : NeZero k := ⟨by omega⟩; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk2r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hlog : Real.log (8 * k / (k : ℝ)⁻¹) ≤ 5 * Real.log k :=
    (Real.log_le_log (y := (k : ℝ) ^ 5) (by positivity) (by
      have h8 : (8 : ℝ) ≤ (k : ℝ) ^ 3 :=
        (show (8 : ℝ) = 2 ^ 3 by norm_num).trans_le (pow_le_pow_left₀ (by norm_num) hk2r 3)
      rw [div_inv_eq_mul]; nlinarith [sq_nonneg (k : ℝ)])).trans_eq
        (by rw [Real.log_pow]; norm_num)
  refine (probReal_multiPPIRisk_sub_le_of_mem_Icc_zero_one ℐ c B a hN hi hd hb hS
    (inv_pos.mpr hk_pos) (inv_lt_one_of_one_lt₀ (by linarith)) hτ hmin hI₀ hn₀ hB₀ ha).trans
    (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _))
  dsimp only [Set.mem_ofPred_eq] at hω ⊢; have hγ_pos := eigenvalues₀_last_pos_of_posDef hS
  have hcls_nn : 0 ≤ classicalBaselineVar (TauCeti.covMatrix (P.map X₀)) a n₀ :=
    div_nonneg (hS.posSemidef.dotProduct_mulVec_nonneg a) (Nat.cast_nonneg _)
  set γ_max := hS.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  set γ_min := hS.isHermitian.eigenvalues₀
    ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hsq5 : Real.sqrt (k * Real.log (8 * k / (k : ℝ)⁻¹) / N) ≤
      5 * Real.sqrt (k * Real.log k / N) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5), ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by
      rw [show (5 : ℝ) ^ 2 * (k * Real.log k / N) = k * (25 * Real.log k) / N by ring]
      gcongr; linarith [Real.log_pos (by linarith : (1 : ℝ) < k)])
  have ht1 : Real.sqrt γ_max / γ_min * Real.sqrt (k * Real.log (8 * k / (k : ℝ)⁻¹) / N) ≤
      Real.sqrt γ_max / γ_min * (5 * Real.sqrt (k * Real.log k / N)) := by gcongr
  have ht2 : (k : ℝ) * Real.log (8 * k / (k : ℝ)⁻¹) / (γ_min * N) ≤
      5 * ((k : ℝ) * Real.log k / (γ_min * N)) := by
    rw [show 5 * ((k : ℝ) * Real.log k / (γ_min * N)) =
      (k : ℝ) * (5 * Real.log k) / (γ_min * N) by ring]; gcongr
  exact hω.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) hcls_nn))
/-- **Good-event expectation bound for bounded `[0, 1]^k` observations**:
with the canonical `MultiAllocate(S_hat)` selector on the stability event
`E = {‖S_hat - S‖ ≤ γ_min / 2}`. For general dependent coordinates in `[0, 1]^k`, the bound
retains `Real.log (2 * k + 2)` from Matrix Bernstein / Rudelson covariance concentration
(`integral_empiricalCovMatrix_opNorm_le_of_mem_Icc_zero_one`), matching the `log k` factor in
`\label{cor:bounded}` line 38 rather than dropping `log k` as printed on line 42. -/
theorem setIntegral_multiPPIRisk_sub_le_of_mem_Icc_zero_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k m N : ℕ} [NeZero k] (ℐ : Finset (Finset (Fin k)))
    {c : Finset (Fin k) → Fin m → ℝ} (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    (hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin m, 0 < c I ℓ) (B : Fin m → ℝ) (a : Fin k → ℝ)
    {X : Fin N → Ω → EuclideanSpace ℝ (Fin k)} {X₀ : Ω → EuclideanSpace ℝ (Fin k)} (hN : 0 < N)
    (hi : iIndepFun X P) (hd : ∀ j : Fin N, IdentDistrib (X j) X₀ P P)
    (hb : ∀ᵐ ω ∂P, ∀ i : Fin k, (X₀ ω).ofLp i ∈ Set.Icc (0 : ℝ) 1)
    (hS : (TauCeti.covMatrix (P.map X₀)).PosDef) {I₀ : Finset (Fin k)} (hI₀ : I₀ ∈ ℐ)
    {n₀ : ℕ} (hn₀ : 0 < n₀) (hB₀ : SatisfiesBudget ℐ c B (fun I ↦ if I = I₀ then n₀ else 0))
    (ha : ∀ i : Fin k, a i ≠ 0 → i ∈ I₀) :
    let S := TauCeti.covMatrix (P.map X₀)
    let γ_max := hS.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    let γ_min := hS.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let E := {ω | ‖empiricalCovMatrix (fun j ↦ X j ω) - S‖ ≤ γ_min / 2}
    IntegrableOn (fun ω ↦ multiAllocateExcessRisk ℐ c B a S
        (empiricalCovMatrix (fun j ↦ X j ω))) E P ∧
    ∫ ω in E, multiAllocateExcessRisk ℐ c B a S (empiricalCovMatrix (fun j ↦ X j ω)) ∂P ≤
      120 * (Real.sqrt γ_max / γ_min * Real.sqrt (k * Real.log (2 * k + 2) / N) +
        k * Real.log (2 * k + 2) / (γ_min * N)) * classicalBaselineVar S a n₀ := by
  intro S γ_max γ_min E
  obtain ⟨hint_on, hint_le⟩ := setIntegral_multiAllocate_empirical_le ℐ hc_nonneg hc_pos B a hd 0
    (memLp_two_sub_zero_of_mem_Icc_zero_one hd hb) hS hI₀ hn₀ hB₀ ha
  have hγ_pos := eigenvalues₀_last_pos_of_posDef hS; have hγ_ne := hγ_pos.ne'
  have hcls_nn : 0 ≤ classicalBaselineVar S a n₀ :=
    div_nonneg (hS.posSemidef.dotProduct_mulVec_nonneg a) (Nat.cast_nonneg _)
  have hop_int := integral_empiricalCovMatrix_opNorm_le_of_mem_Icc_zero_one hN hi hd hb
  simp only [Fintype.card_fin, hS.posSemidef.l2_opNorm_eq_eigenvalues₀_zero] at hop_int
  have hsqrt := Real.sqrt_mul (y := (k : ℝ) * Real.log (2 * k + 2) / N)
    (hS.posSemidef.eigenvalues₀_nonneg ⟨0, Fintype.card_pos⟩)
  refine ⟨hint_on, hint_le.trans ((mul_le_mul_of_nonneg_left hop_int
    (div_nonneg (mul_nonneg (by norm_num) hcls_nn) hγ_pos.le)).trans_eq ?_)⟩
  dsimp only [S, γ_max, γ_min] at *
  rw [show hS.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * k * Real.log (2 * k + 2) / N =
    hS.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * (k * Real.log (2 * k + 2) / N) by ring,
    hsqrt]; field_simp [hγ_ne]; ring
/-- **Sub-Gaussian high-probability excess risk bound**: with explicit
`γ_min⁻¹` factor (correcting Erratum 4). -/
theorem probReal_multiPPIRisk_sub_le_of_isSubgaussianVec {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k m N : ℕ} [NeZero k] (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ) (a : Fin k → ℝ)
    {X : Fin N → Ω → EuclideanSpace ℝ (Fin k)} {X₀ : Ω → EuclideanSpace ℝ (Fin k)} {Ksq : ℝ≥0}
    (hN : 0 < N) (hi : iIndepFun X P) (hd : ∀ j : Fin N, IdentDistrib (X j) X₀ P P)
    (hg : IsSubgaussianVec (fun ω ↦ X₀ ω - ∫ ω', X₀ ω' ∂P) Ksq P)
    (hS : (TauCeti.covMatrix (P.map X₀)).PosDef)
    {n_hat : Ω → Finset (Fin k) → ℕ} {lam_hat : Ω → ∀ I : Finset (Fin k), I → ℝ}
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hτ : 1168 * (Ksq : ℝ) * (Real.sqrt ((k + Real.log (2 / δ)) / N) +
        (k + Real.log (2 / δ)) / N) ≤
      hS.isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ / 2)
    (hmin : ∀ ω, ‖empiricalCovMatrix (fun j ↦ X j ω) - TauCeti.covMatrix (P.map X₀)‖ ≤
        hS.isHermitian.eigenvalues₀
          ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ / 2 →
      ∀ n lam, SatisfiesBudget ℐ c B n → IsAlgUnbiased ℐ a n lam →
        multiPPIRisk ℐ (empiricalCovMatrix (fun j ↦ X j ω)) (n_hat ω) (lam_hat ω) ≤
          multiPPIRisk ℐ (empiricalCovMatrix (fun j ↦ X j ω)) n lam)
    {I₀ : Finset (Fin k)} (hI₀ : I₀ ∈ ℐ) {n₀ : ℕ} (hn₀ : 0 < n₀)
    (hB₀ : SatisfiesBudget ℐ c B (fun I ↦ if I = I₀ then n₀ else 0))
    (ha : ∀ i : Fin k, a i ≠ 0 → i ∈ I₀) :
    let S := TauCeti.covMatrix (P.map X₀)
    let γ_min := hS.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    1 - δ ≤ P.real {ω | multiPPIRisk ℐ S (n_hat ω) (lam_hat ω) ≤ optimalVariance ℐ c B S a +
      4672 * (Ksq : ℝ) / γ_min * (Real.sqrt ((k + Real.log (2 / δ)) / N) +
        (k + Real.log (2 / δ)) / N) * classicalBaselineVar S a n₀} := by
  have hprob := probReal_empiricalCovMatrix_opNorm_le_of_isSubgaussianVec hN hi hd hg hδ0 hδ1
  simp only [Fintype.card_fin] at hprob
  refine (probReal_excessRisk_le_of_opNorm_prob ℐ c B a hS
    (fun _ ↦ isHermitian_empiricalCovMatrix _) hprob hτ hmin hI₀ hn₀ hB₀ ha).trans_eq
    (congrArg P.real (Set.ext fun ω ↦ by dsimp only [Set.mem_ofPred_eq]; ring_nf))
/-- **Good-event expectation bound for sub-Gaussian observations** with the
canonical `MultiAllocate(S_hat)` selector and the corrected `γ_min⁻¹` scale factor. -/
theorem setIntegral_multiPPIRisk_sub_le_of_isSubgaussianVec {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k m N : ℕ} [NeZero k] (ℐ : Finset (Finset (Fin k)))
    {c : Finset (Fin k) → Fin m → ℝ} (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    (hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin m, 0 < c I ℓ) (B : Fin m → ℝ) (a : Fin k → ℝ)
    {X : Fin N → Ω → EuclideanSpace ℝ (Fin k)} {X₀ : Ω → EuclideanSpace ℝ (Fin k)} {Ksq : ℝ≥0}
    (hN : 0 < N) (hi : iIndepFun X P) (hd : ∀ j : Fin N, IdentDistrib (X j) X₀ P P)
    (hg : IsSubgaussianVec (fun ω ↦ X₀ ω - ∫ ω', X₀ ω' ∂P) Ksq P)
    (hS : (TauCeti.covMatrix (P.map X₀)).PosDef) {I₀ : Finset (Fin k)} (hI₀ : I₀ ∈ ℐ)
    {n₀ : ℕ} (hn₀ : 0 < n₀) (hB₀ : SatisfiesBudget ℐ c B (fun I ↦ if I = I₀ then n₀ else 0))
    (ha : ∀ i : Fin k, a i ≠ 0 → i ∈ I₀) :
    let S := TauCeti.covMatrix (P.map X₀)
    let γ_min := hS.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let E := {ω | ‖empiricalCovMatrix (fun j ↦ X j ω) - S‖ ≤ γ_min / 2}
    IntegrableOn (fun ω ↦ multiAllocateExcessRisk ℐ c B a S
        (empiricalCovMatrix (fun j ↦ X j ω))) E P ∧
    ∫ ω in E, multiAllocateExcessRisk ℐ c B a S (empiricalCovMatrix (fun j ↦ X j ω)) ∂P ≤
      64000 * (Ksq : ℝ) / γ_min * (Real.sqrt (k / N) + k / N) * classicalBaselineVar S a n₀ := by
  intro S γ_min E
  obtain ⟨hint_on, hint_le⟩ := setIntegral_multiAllocate_empirical_le ℐ hc_nonneg hc_pos B a hd
    (∫ ω', X₀ ω' ∂P) (memLp_two_sub_of_isSubgaussianVec hd hg) hS hI₀ hn₀ hB₀ ha
  have hγ_pos := eigenvalues₀_last_pos_of_posDef hS
  have hcls_nn : 0 ≤ classicalBaselineVar S a n₀ :=
    div_nonneg (hS.posSemidef.dotProduct_mulVec_nonneg a) (Nat.cast_nonneg _)
  have hop_int := integral_empiricalCovMatrix_opNorm_le_of_isSubgaussianVec hN hi hd hg
  simp only [Fintype.card_fin] at hop_int; dsimp only [S, γ_min] at *
  exact ⟨hint_on, hint_le.trans ((mul_le_mul_of_nonneg_left hop_int
    (div_nonneg (mul_nonneg (by norm_num) hcls_nn) hγ_pos.le)).trans_eq (by ring))⟩
end EmpiricalBounds

section Erratum4
open scoped Matrix.Norms.L2Operator
private lemma posDef_smul_one_fin {k : ℕ} {r : ℝ} (hr : 0 < r) :
    (r • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨by simp [Matrix.IsHermitian], fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos hr ((mul_self_pos.mpr hi).trans_le
    (Finset.single_le_sum (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ i)))
private lemma probReal_pi_rademacher_singleton {N : ℕ} (ω₀ : Fin N → Fin 2 → Bool) :
    (Measure.pi fun _ : Fin N ↦ rademacherProductMeasure (Fin 2)).real {ω₀} = (1 / 4 : ℝ) ^ N := by
  have hbern (c : Bool) : bernoulliMeasure true false ⟨1 / 2, by norm_num⟩ {c} = 2⁻¹ := by
    cases c
    · rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) rfl,
        ← ENNReal.coe_ofNat, ← ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0)]
      congr 1; ext; simp [unitInterval.symm]; norm_num
    · rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp),
        ← ENNReal.coe_ofNat, ← ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0)]
      congr 1; ext; simp
  have hrad (b : Fin 2 → Bool) : rademacherProductMeasure (Fin 2) {b} = (1 / 4 : ℝ≥0∞) := by
    rw [rademacherProductMeasure_def, show ({b} : Set (Fin 2 → Bool)) = Set.univ.pi fun i ↦ {b i}
      from by ext; simp [funext_iff], Measure.pi_pi, Fin.prod_univ_two, hbern, hbern,
      ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_div]; norm_num
  rw [Measure.real, show ({ω₀} : Set (Fin N → Fin 2 → Bool)) = Set.univ.pi fun j ↦ {ω₀ j}
    from by ext; simp [funext_iff], Measure.pi_pi]; simp [hrad]
private lemma rademacher_identDistrib_eval {N : ℕ} (j : Fin N) :
    IdentDistrib (fun ω : Fin N → Fin 2 → Bool ↦ ω j) id
      (Measure.pi fun _ ↦ rademacherProductMeasure (Fin 2)) (rademacherProductMeasure (Fin 2)) :=
  ⟨(measurable_pi_apply j).aemeasurable, aemeasurable_id, by simpa only [Measure.map_id] using
    (measurePreserving_eval (fun _ : Fin N ↦ rademacherProductMeasure (Fin 2)) j).map_eq⟩
private lemma fin2_cover_univ {n : Finset (Fin 2) → ℕ}
    (hcov : CoversSupport ({Finset.univ, {1}} : Finset (Finset (Fin 2))) (Pi.single 0 1) n) :
    0 < n Finset.univ := by
  obtain ⟨I, hI, hp, hiI⟩ := (coversSupport_iff.mp hcov) 0 (by simp)
  rcases Finset.mem_insert.mp hI with rfl | hI1
  exacts [hp, by rw [Finset.mem_singleton] at hI1; subst hI1; simp at hiI]
private lemma fin2_filter_eq_pair {n : Finset (Fin 2) → ℕ} (h0 : 0 < n Finset.univ)
    (h1 : 0 < n {1}) : ({Finset.univ, {1}} : Finset (Finset (Fin 2))).filter (fun I ↦ 0 < n I) =
      {Finset.univ, {1}} := by
  ext J; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨hJ, _⟩ ↦ hJ, fun hJ ↦ ⟨hJ, hJ.elim (fun h ↦ h ▸ h0) (fun h ↦ h ▸ h1)⟩⟩
/-- **Erratum 4a counterexample (`additional_theory.tex:42, 50`)**: for `N = 1` fair Bernoulli
observation in `[0, 1]^2`, `empiricalCovMatrix` vanishes identically (`= 0`), on which
`MultiAllocate(0)` admits feasible unbiased minimizers with arbitrarily large true excess risk. -/
theorem exists_unconditional_expectation_erratum_counterexample :
    let P₀ : Measure (Fin 1 → Fin 2 → Bool) := Measure.pi fun _ ↦ rademacherProductMeasure (Fin 2)
    let X : Fin 1 → (Fin 1 → Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) :=
      fun j ω ↦ bernoulliCubeSample (Fin 2) ω j
    let S := TauCeti.covMatrix (P₀.map (X 0))
    let ℐ : Finset (Finset (Fin 2)) := {Finset.univ, {1}}
    let c : Finset (Fin 2) → Fin 1 → ℝ := fun _ _ ↦ 1
    let B : Fin 1 → ℝ := ![2]; let a : Fin 2 → ℝ := Pi.single 0 1
    iIndepFun X P₀ ∧ (∀ j : Fin 1, IdentDistrib (X j) (X 0) P₀ P₀) ∧
      (∀ᵐ ω ∂P₀, ∀ i : Fin 2, (X 0 ω).ofLp i ∈ Set.Icc (0 : ℝ) 1) ∧ S.PosDef ∧
      ∀ M : ℝ, ∃ (n_hat : (Fin 1 → Fin 2 → Bool) → Finset (Fin 2) → ℕ)
        (lam_hat : (Fin 1 → Fin 2 → Bool) → ∀ I : Finset (Fin 2), I → ℝ),
        (∀ ω, SatisfiesBudget ℐ c B (n_hat ω) ∧ IsAlgUnbiased ℐ a (n_hat ω) (lam_hat ω)) ∧
        (∀ ω n lam, SatisfiesBudget ℐ c B n → IsAlgUnbiased ℐ a n lam →
          multiPPIRisk ℐ (empiricalCovMatrix (fun j ↦ X j ω)) (n_hat ω) (lam_hat ω) ≤
            multiPPIRisk ℐ (empiricalCovMatrix (fun j ↦ X j ω)) n lam) ∧
        Integrable (fun ω ↦ multiPPIRisk ℐ S (n_hat ω) (lam_hat ω) -
          optimalVariance ℐ c B S a) P₀ ∧
        M < ∫ ω, (multiPPIRisk ℐ S (n_hat ω) (lam_hat ω) - optimalVariance ℐ c B S a) ∂P₀ := by
  intro P₀ X S ℐ c B a
  let fcube : (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) :=
    fun b ↦ WithLp.toLp 2 fun i ↦ if b i then 1 else 0
  have hXeq (j : Fin 1) : X j = fun ω ↦ fcube (ω j) := by
    ext ω i; simp [X, bernoulliCubeSample_apply, fcube]
  have hS_eq : S = (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hmap : P₀.map (X 0) = (Measure.pi fun _ : Fin 2 ↦ rademacherProductMeasure (Fin 2)).map
        (fun ω ↦ bernoulliCubeSample (Fin 2) ω 0) := by
      rw [show X 0 = fcube ∘ fun ω : Fin 1 → Fin 2 → Bool ↦ ω 0 from hXeq 0,
        show (fun ω : Fin 2 → Fin 2 → Bool ↦ bernoulliCubeSample (Fin 2) ω 0) = fcube ∘
          fun ω ↦ ω 0 from by ext ω i; simp [bernoulliCubeSample_apply, fcube],
        ← Measure.map_map (Measurable.of_discrete (f := fcube)) (measurable_pi_apply 0),
        ← Measure.map_map (Measurable.of_discrete (f := fcube)) (measurable_pi_apply 0),
        (measurePreserving_eval _ 0).map_eq, (measurePreserving_eval _ 0).map_eq]
    exact (congrArg TauCeti.covMatrix hmap).trans covMatrix_bernoulliCubeSample_fin_two
  have hS : S.PosDef := hS_eq.symm ▸ posDef_smul_one_fin (by norm_num)
  refine ⟨by rw [funext hXeq]; exact iIndepFun_pi fun _ ↦
      (Measurable.of_discrete (f := fcube)).aemeasurable, fun j ↦ by
    fin_cases j; exact IdentDistrib.refl (Measurable.of_discrete (f := X 0)).aemeasurable,
    Filter.Eventually.of_forall fun ω i ↦ by
      simp [X, bernoulliCubeSample_apply]; cases ω 0 i <;> norm_num, hS, fun M ↦ ?_⟩
  set γ : ℝ := max 1 (4 * |M| + 1); have hne : (Finset.univ : Finset (Fin 2)) ≠ {1} := by decide
  let n_bad : Finset (Fin 2) → ℕ := fun I ↦ if I = Finset.univ ∨ I = {1} then 1 else 0
  let lam_bad : ∀ I : Finset (Fin 2), I → ℝ :=
    fun I i ↦ if I = Finset.univ then (if i.1 = 0 then 1 else γ) else -γ
  have hflt := fin2_filter_eq_pair (n := n_bad) (by simp [n_bad]) (by simp [n_bad])
  have hopt_le : optimalVariance ℐ c B S a ≤ 1 / 8 :=
    (optimalVariance_le_classicalBaselineVar hS.posSemidef (Finset.mem_insert_self _ _) (n₀ := 2)
      (by norm_num) (satisfiesBudget_iff.mpr fun ℓ ↦ by fin_cases ℓ; simp [c, B, Finset.sum_pair
        hne]) (fun i _ ↦ Finset.mem_univ i)).trans_eq (by
      rw [show a = Pi.single 0 1 from rfl, classicalBaselineVar_single_zero, hS_eq]
      norm_num [Matrix.smul_apply])
  have hbad : multiPPIRisk ℐ S n_bad lam_bad = (1 + 2 * γ ^ 2) / 4 := by
    rw [multiPPIRisk_def, hflt, Finset.sum_pair hne, ← dotProduct_coordEmbed_mulVec,
      ← dotProduct_coordEmbed_mulVec]
    simp [n_bad, lam_bad, dotProduct, mulVec, hS_eq, Fin.sum_univ_two, coordEmbed_apply_of_notMem]
    ring
  refine ⟨fun _ ↦ n_bad, fun _ ↦ lam_bad, fun _ ↦ ⟨satisfiesBudget_iff.mpr fun ℓ ↦ by
      fin_cases ℓ; simp [ℐ, c, B, n_bad, Finset.sum_pair hne]; norm_num,
    (isAlgUnbiased_def _ _ _ _).mpr (by rw [hflt, Finset.sum_pair hne]; ext i; fin_cases i <;>
      simp [lam_bad, a, coordEmbed_apply_of_notMem])⟩, fun ω n lam _ _ ↦ by
      rw [show empiricalCovMatrix (fun j ↦ X j ω) = 0 by
        ext p q; simp [empiricalCovMatrix_apply, sampleMeanVec_apply], show multiPPIRisk ℐ
        (0 : Matrix (Fin 2) (Fin 2) ℝ) n_bad lam_bad = 0 by simp [multiPPIRisk_def,
        principalSubmatrix_def]]; exact multiPPIRisk_nonneg ℐ Matrix.PosSemidef.zero n lam,
    Integrable.of_finite, by
      rw [integral_const, smul_eq_mul, show P₀.real Set.univ = 1 by simp [Measure.real], one_mul,
        hbad]; nlinarith [abs_nonneg M, le_abs_self M, le_max_right 1 (4 * |M| + 1)]⟩
private lemma rademacher_fin5_covMatrix (σ : ℝ) :
    let P : Measure (Fin 5 → Fin 2 → Bool) := Measure.pi fun _ ↦ rademacherProductMeasure (Fin 2)
    let X : Fin 5 → (Fin 5 → Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) :=
      fun j ω ↦ σ • rademacherEuclideanVec (Fin 2) (ω j)
    ∫ ω, X 0 ω ∂P = 0 ∧
      TauCeti.covMatrix (P.map (X 0)) = (σ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro P X; let Q₂ := rademacherProductMeasure (Fin 2)
  let g : (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) :=
    fun b ↦ σ • rademacherEuclideanVec (Fin 2) b
  have hmP : P.map (X 0) = Q₂.map g := ((rademacher_identDistrib_eval (N := 5) 0).comp
    (Measurable.of_discrete (f := g))).map_eq
  let φ : Bool → ℝ := fun c ↦ σ * if c then 1 else -1
  have hmQ (i : Fin 2) : ∫ b : Fin 2 → Bool, (g b).ofLp i ∂Q₂ = 0 := by
    dsimp only [Q₂]; rw [show (fun b : Fin 2 → Bool ↦ (g b).ofLp i) = fun b ↦ φ (b i) by
        ext b; simp [g, rademacherEuclideanVec_apply, φ], (integral_map
      (measurable_pi_apply i).aemeasurable (Measurable.of_discrete (f := φ)).aestronglyMeasurable
      ).symm, rademacherProductMeasure_def, (measurePreserving_eval _ i).map_eq,
      integral_bernoulliMeasure]; simp [φ]; ring
  refine ⟨by
    apply WithLp.ofLp_injective 2; ext i
    have hpi := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable
    rw [eval_integral_piLp (q := 2) (fun _ ↦ Integrable.of_finite) i, ← integral_map
      (Measurable.of_discrete (f := X 0)).aemeasurable hpi.aestronglyMeasurable, hmP,
      integral_map (Measurable.of_discrete (f := g)).aemeasurable hpi.aestronglyMeasurable,
      hmQ i]; rfl, ?_⟩
  rw [hmP]; ext p q
  have hL2 (i : Fin 2) : MemLp (fun b : Fin 2 → Bool ↦ (g b).ofLp i) 2 Q₂ :=
    MemLp.of_bound (Measurable.of_discrete (f := fun b ↦ (g b).ofLp i)).aestronglyMeasurable |σ|
      (Filter.Eventually.of_forall fun b ↦ by
        simp [g, rademacherEuclideanVec_apply]; cases b i <;> simp)
  rw [TauCeti.covMatrix_apply, covariance_map_fun
    (PiLp.continuous_apply 2 _ p).measurable.aestronglyMeasurable
    (PiLp.continuous_apply 2 _ q).measurable.aestronglyMeasurable
    (Measurable.of_discrete (f := g)).aemeasurable]
  by_cases hpq : p = q
  · subst hpq; rw [covariance_self (Measurable.of_discrete
      (f := fun b ↦ (g b).ofLp p)).aemeasurable, variance_eq_sub (hL2 p), hmQ p]
    simp [g, rademacherEuclideanVec_apply]
  · have hindep : iIndepFun (fun (i : Fin 2) (b : Fin 2 → Bool) ↦ (g b).ofLp i) Q₂ := by
      dsimp only [Q₂]; rw [show (fun i (b : Fin 2 → Bool) ↦ (g b).ofLp i) = fun i b ↦ φ (b i) by
        ext i b; simp [g, rademacherEuclideanVec_apply, φ], rademacherProductMeasure_def]
      exact iIndepFun_pi fun _ ↦ (Measurable.of_discrete (f := φ)).aemeasurable
    rw [(hindep.indepFun hpq).covariance_eq_zero (hL2 p) (hL2 q), Matrix.smul_apply,
      Matrix.one_apply_ne hpq, smul_zero]
private lemma subgaussian_scale_algebra (C : ℝ) :
    let R := Real.sqrt ((2 : ℝ) / 5) + 2 / 5; let σ : ℝ := 1 / (2 + 80000 * max C 1 * R)
    0 < σ ∧ C * (σ ^ 2) * R * σ ^ 2 < σ ^ 2 / 73728 ∧
      C * (σ ^ 2) ^ 2 * R * σ ^ 2 < σ ^ 2 / 73728 := by
  intro R σ; have hR : 0 < R := by positivity
  have hσ : 0 < σ := by positivity
  have hσ1 : σ < 1 := (div_lt_one (by positivity)).mpr
    (by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 80000 * max C 1) hR.le])
  have h1 : C * σ ≤ 1 / (80000 * R) := (mul_le_mul_of_nonneg_right (le_max_left C 1) hσ.le).trans
    (by rw [show σ = 1 / (2 + 80000 * max C 1 * R) from rfl, mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
  have hK : C * σ ^ 2 * R * σ ^ 2 < σ ^ 2 / 73728 := by
    have h3 : (C * σ) * R * σ ^ 3 ≤ σ ^ 3 / 80000 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hR.le)
        (pow_nonneg hσ.le 3)).trans_eq (by field_simp [hR.ne'])
    exact (by ring : C * σ ^ 2 * R * σ ^ 2 = (C * σ) * R * σ ^ 3) ▸
      lt_of_le_of_lt h3 (by nlinarith [sq_pos_of_pos hσ, hσ1])
  refine ⟨hσ, hK, ?_⟩
  rcases le_or_gt C 0 with hC | hC
  · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hC (sq_nonneg _)) hR.le) (sq_nonneg _)) (by positivity)
  · have hσ2 : σ ^ 2 ≤ 1 := by nlinarith [hσ.le, hσ1]
    have hσsq : (σ ^ 2) ^ 2 ≤ σ ^ 2 := by nlinarith [sq_nonneg σ]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      hσsq hC.le) hR.le) (sq_nonneg _)).trans_lt hK
private lemma fin5_rademacher_base_subgaussian :
    let P : Measure (Fin 5 → Fin 2 → Bool) := Measure.pi fun _ ↦ rademacherProductMeasure (Fin 2)
    IsSubgaussianVec (fun ω : Fin 5 → Fin 2 → Bool ↦ rademacherEuclideanVec (Fin 2) (ω 0)) 1 P :=
  fun u ↦ ((isSubgaussianVec_rademacherEuclideanVec (Fin 2)).hasSubgaussianMGF_inner
    u).congr_identDistrib ((rademacher_identDistrib_eval (N := 5) 0).symm.comp
      (Measurable.of_discrete (f := fun b ↦ ⟪u, rademacherEuclideanVec (Fin 2) b⟫_ℝ)))
/-- **Erratum 4b counterexample (`additional_theory.tex:50`)**: for `k = 2`, `N = 5` i.i.d.
scaled Rademacher vectors, `γ_min = σ^2` and `Ksq = σ^2`, while on `{‖S_hat - S‖ ≤ γ_min / 2}`
the excess risk integral is at least `σ^2 / 73728`, violating any bound lacking `γ_min⁻¹`. -/
theorem exists_subgaussian_scale_erratum_counterexample (C : ℝ) :
    let P : Measure (Fin 5 → Fin 2 → Bool) := Measure.pi fun _ ↦ rademacherProductMeasure (Fin 2)
    let ℐ : Finset (Finset (Fin 2)) := {Finset.univ, {1}}
    let c : Finset (Fin 2) → Fin 1 → ℝ := fun I _ ↦ if I = Finset.univ then 2 else 1
    let B : Fin 1 → ℝ := ![3]; let a : Fin 2 → ℝ := Pi.single 0 1
    let X : ℝ → Fin 5 → (Fin 5 → Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) :=
      fun σ j ω ↦ σ • rademacherEuclideanVec (Fin 2) (ω j)
    let S : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun σ ↦ TauCeti.covMatrix (P.map (X σ 0))
    let S_hat : ℝ → (Fin 5 → Fin 2 → Bool) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun σ ω ↦ empiricalCovMatrix (fun j ↦ X σ j ω)
    let n_hat : ℝ → (Fin 5 → Fin 2 → Bool) → Finset (Fin 2) → ℕ :=
      fun σ ω ↦ multiAllocateAlloc ℐ c B a (S_hat σ ω)
    let lam_hat : ℝ → (Fin 5 → Fin 2 → Bool) → ∀ I : Finset (Fin 2), I → ℝ :=
      fun σ ω ↦ multiAllocateWeights ℐ c B a (S_hat σ ω)
    ∃ (σ : ℝ) (Ksq : ℝ≥0), 0 < σ ∧ (Ksq : ℝ) = σ ^ 2 ∧ ∃ hS : (S σ).PosDef,
      iIndepFun (X σ) P ∧ (∀ j : Fin 5, IdentDistrib (X σ j) (X σ 0) P P) ∧
      IsSubgaussianVec (fun ω ↦ X σ 0 ω - ∫ ω', X σ 0 ω' ∂P) Ksq P ∧
      hS.isHermitian.eigenvalues₀
          ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = σ ^ 2 ∧
      classicalBaselineVar (S σ) a 1 = σ ^ 2 ∧
      σ ^ 2 / 73728 ≤ ∫ ω in {ω | ‖S_hat σ ω - S σ‖ ≤ hS.isHermitian.eigenvalues₀
          ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ / 2},
        (multiPPIRisk ℐ (S σ) (n_hat σ ω) (lam_hat σ ω) - optimalVariance ℐ c B (S σ) a) ∂P ∧
      C * (Ksq : ℝ) * (Real.sqrt ((2 : ℝ) / 5) + 2 / 5) * classicalBaselineVar (S σ) a 1 <
        ∫ ω in {ω | ‖S_hat σ ω - S σ‖ ≤ hS.isHermitian.eigenvalues₀
            ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ / 2},
          (multiPPIRisk ℐ (S σ) (n_hat σ ω) (lam_hat σ ω) - optimalVariance ℐ c B (S σ) a) ∂P ∧
      C * (Ksq : ℝ) ^ 2 * (Real.sqrt ((2 : ℝ) / 5) + 2 / 5) * classicalBaselineVar (S σ) a 1 <
        ∫ ω in {ω | ‖S_hat σ ω - S σ‖ ≤ hS.isHermitian.eigenvalues₀
            ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ / 2},
          (multiPPIRisk ℐ (S σ) (n_hat σ ω) (lam_hat σ ω) -
            optimalVariance ℐ c B (S σ) a) ∂P := by
  intro P ℐ c B a X S S_hat n_hat lam_hat
  let σ₀ : ℝ := 1 / (2 + 80000 * max C 1 * (Real.sqrt ((2 : ℝ) / 5) + 2 / 5))
  obtain ⟨hσ_pos, hK1, hK2⟩ := subgaussian_scale_algebra C
  obtain ⟨hmean0, hS_eq⟩ := rademacher_fin5_covMatrix σ₀
  have hS_eq' : S σ₀ = σ₀ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := hS_eq
  have hS : (S σ₀).PosDef := hS_eq'.symm ▸ posDef_smul_one_fin (sq_pos_of_pos hσ_pos)
  have hsg0 : IsSubgaussianVec (fun ω ↦ X σ₀ 0 ω - ∫ ω', X σ₀ 0 ω' ∂P)
      ⟨σ₀ ^ 2, sq_nonneg σ₀⟩ P := by
    rw [show ∫ ω, X σ₀ 0 ω ∂P = 0 from hmean0]; simp_rw [sub_zero]
    refine (fin5_rademacher_base_subgaussian.const_smul σ₀).mono (le_of_eq (Subtype.ext ?_))
    simp [Real.norm_eq_abs, sq_abs]
  set γ_min := hS.isHermitian.eigenvalues₀
    ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hγ_eq : γ_min = σ₀ ^ 2 := by
    have hdiag : S σ₀ = Matrix.diagonal (fun _ : Fin 2 ↦ σ₀ ^ 2) := by
      rw [hS_eq']; ext i j; by_cases h : i = j <;> simp [h]
    have hev := hS.isHermitian.abs_eigenvalues₀_sub_le_norm
      (Matrix.isHermitian_diagonal (fun _ : Fin 2 ↦ σ₀ ^ 2))
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    rw [sub_eq_zero.mpr hdiag, norm_zero, abs_nonpos_iff, sub_eq_zero] at hev
    dsimp only [γ_min]; rw [hev]
    exact le_antisymm (((Matrix.isHermitian_diagonal _).eigenvalues₀_antitone (by decide)).trans
      (Matrix.eigenvalues₀_zero_diagonal_le fun _ ↦ le_rfl))
      (Matrix.le_eigenvalues₀_last_diagonal fun _ ↦ le_rfl)
  have hcls_eq : classicalBaselineVar (S σ₀) a 1 = σ₀ ^ 2 := by
    rw [show a = Pi.single 0 1 from rfl, classicalBaselineVar_single_zero, hS_eq']; simp
  have hne_set : (Finset.univ : Finset (Fin 2)) ≠ {1} := by decide
  have hc_nn : ∀ I ∈ ℐ, ∀ ℓ : Fin 1, 0 ≤ c I ℓ := fun _ _ _ ↦ by dsimp [c]; split_ifs <;> norm_num
  have hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin 1, 0 < c I ℓ :=
    fun _ _ ↦ ⟨0, by dsimp [c]; split_ifs <;> norm_num⟩
  have hB_base : SatisfiesBudget ℐ c B (fun I ↦ if I = Finset.univ then 1 else 0) :=
    satisfiesBudget_iff.mpr fun ℓ ↦ by
      fin_cases ℓ; simp [ℐ, c, B, Finset.sum_pair hne_set]; norm_num
  have hne_feas : ∃ n, SatisfiesBudget ℐ c B n ∧ CoversSupport ℐ a n :=
    ⟨_, hB_base, coversSupport_single_subset (Finset.mem_insert_self _ _) (by norm_num)
      fun i _ ↦ Finset.mem_univ i⟩
  have hopt_le : optimalVariance ℐ c B (S σ₀) a ≤ σ₀ ^ 2 :=
    (optimalVariance_le_classicalBaselineVar hS.posSemidef (Finset.mem_insert_self _ _) (n₀ := 1)
      (by norm_num) hB_base fun i _ ↦ Finset.mem_univ i).trans_eq hcls_eq
  let ω₀ : Fin 5 → Fin 2 → Bool :=
    ![fun _ ↦ true, fun i ↦ decide (i = 0), fun i ↦ decide (i = 1), fun _ ↦ false, fun _ ↦ true]
  have hS_hat0 : S_hat σ₀ ω₀ = (σ₀ ^ 2) • !![(24 : ℝ) / 25, 4 / 25; 4 / 25, 24 / 25] := by
    ext p q; fin_cases p <;> fin_cases q <;> simp [S_hat, empiricalCovMatrix_apply,
      sampleMeanVec_apply, X, rademacherEuclideanVec_apply, ω₀, Fin.sum_univ_five] <;> ring
  have hquad0 (v : Fin 2 → ℝ) : v ⬝ᵥ S_hat σ₀ ω₀ *ᵥ v =
      σ₀ ^ 2 * (24 / 25 * (v 0 ^ 2 + v 1 ^ 2) + 8 / 25 * v 0 * v 1) := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, hS_hat0, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]; ring
  have hnorm0 : ‖S_hat σ₀ ω₀ - S σ₀‖ ≤ γ_min / 2 := by
    rw [hγ_eq]; refine (l2_opNorm_le_frobeniusNorm _).trans (le_of_sq_le_sq ?_ (by positivity))
    open scoped Matrix.Norms.Frobenius in
    have hsq : @Norm.norm (Matrix (Fin 2) (Fin 2) ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm
        (S_hat σ₀ ω₀ - S σ₀) ^ 2 = 34 / 625 * (σ₀ ^ 2) ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℝ), Matrix.frobenius_real_inner_eq_sum_mul, RCLike.re_to_real]
      simp_rw [sq]; simp [Fin.sum_univ_two, hS_hat0, hS_eq']; ring
    rw [hsq, div_pow]; nlinarith [sq_nonneg (σ₀ ^ 2)]
  obtain ⟨hB0, hcov0, hlam0, hmin0_opt⟩ := multiAllocate_feasible_and_min hc_nn hc_pos B a
    hne_feas (posDef_of_opNorm_sub_le_half hS (isHermitian_empiricalCovMatrix _) hnorm0).2
  have hB_n0 : 2 * n_hat σ₀ ω₀ Finset.univ + n_hat σ₀ ω₀ {1} ≤ 3 := by
    have h := (satisfiesBudget_iff.mp hB0) 0
    simp only [ℐ, Finset.sum_pair hne_set, c, B, ↓reduceIte, hne_set.symm,
      Matrix.cons_val_zero] at h
    exact (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith)
  have hp0 : 0 < n_hat σ₀ ω₀ Finset.univ := fin2_cover_univ hcov0
  have hn_u0 : n_hat σ₀ ω₀ Finset.univ = 1 := by omega
  let n₁ : Finset (Fin 2) → ℕ := fun I ↦ if I = Finset.univ ∨ I = {1} then 1 else 0
  let lam₁ : ∀ I : Finset (Fin 2), I → ℝ :=
    fun I i ↦ if I = Finset.univ then (if i.1 = 0 then 1 else -(1 / 12)) else 1 / 12
  have hflt1 := fin2_filter_eq_pair (n := n₁) (by simp [n₁]) (by simp [n₁])
  have hle1 : multiPPIRisk ℐ (S_hat σ₀ ω₀) (n_hat σ₀ ω₀) (lam_hat σ₀ ω₀) ≤ 71 / 75 * σ₀ ^ 2 := by
    refine (hmin0_opt n₁ lam₁ (satisfiesBudget_iff.mpr fun ℓ ↦ by
      fin_cases ℓ; simp [ℐ, c, B, n₁, Finset.sum_pair hne_set]; norm_num)
      ((isAlgUnbiased_def _ _ _ _).mpr <| by
        rw [hflt1, Finset.sum_pair hne_set]
        ext i; fin_cases i <;> simp [lam₁, a, coordEmbed_apply_of_notMem])).trans_eq ?_
    rw [multiPPIRisk_def, hflt1, Finset.sum_pair hne_set, ← dotProduct_coordEmbed_mulVec,
      ← dotProduct_coordEmbed_mulVec, hquad0, hquad0]
    simp [n₁, lam₁, coordEmbed_apply_of_notMem]; ring
  have hn_one0 : n_hat σ₀ ω₀ {1} = 1 := by
    by_contra hne1
    have hflt : ℐ.filter (fun I ↦ 0 < n_hat σ₀ ω₀ I) = {Finset.univ} := by
      ext J; simp only [ℐ, Finset.mem_filter, Finset.mem_singleton, Finset.mem_insert]
      exact ⟨fun ⟨hJ, _⟩ ↦ hJ.elim id fun h ↦ by subst h; omega,
        by rintro rfl; exact ⟨Or.inl rfl, hp0⟩⟩
    have hlam_eq := (isAlgUnbiased_def _ _ _ _).mp hlam0
    rw [hflt, Finset.sum_singleton] at hlam_eq
    rw [multiPPIRisk_def, hflt, Finset.sum_singleton, hn_u0, ← dotProduct_coordEmbed_mulVec,
      hlam_eq, hquad0] at hle1; simp [a] at hle1; nlinarith [sq_pos_of_pos hσ_pos]
  have hflt0 := fin2_filter_eq_pair (hn_u0.symm ▸ zero_lt_one) (hn_one0.symm ▸ zero_lt_one)
  have hlam0_eq := (isAlgUnbiased_def _ _ _ _).mp hlam0
  rw [hflt0, Finset.sum_pair hne_set] at hlam0_eq
  have hv10 : lam_hat σ₀ ω₀ Finset.univ ⟨0, by decide⟩ = 1 := by
    simpa [a, coordEmbed_apply_of_notMem] using congrFun hlam0_eq 0
  have hv21 : lam_hat σ₀ ω₀ {1} ⟨1, by decide⟩ = -lam_hat σ₀ ω₀ Finset.univ ⟨1, by decide⟩ := by
    have h := congrFun hlam0_eq 1
    simp only [Pi.add_apply, a, Pi.single_apply, Fin.isValue, one_ne_zero, ↓reduceIte,
      Finset.mem_univ, coordEmbed_apply_of_mem, Finset.mem_singleton_self] at h; linarith
  rw [multiPPIRisk_def, hflt0, Finset.sum_pair hne_set, hn_u0, hn_one0,
    ← dotProduct_coordEmbed_mulVec, ← dotProduct_coordEmbed_mulVec, hquad0, hquad0] at hle1
  simp only [Nat.cast_one, inv_one, one_mul, Finset.mem_univ, coordEmbed_apply_of_mem,
    Finset.mem_singleton, Fin.isValue, zero_ne_one, not_false_eq_true, coordEmbed_apply_of_notMem,
    hv10, hv21] at hle1
  have hv11 : lam_hat σ₀ ω₀ Finset.univ ⟨1, by decide⟩ = -(1 / 12 : ℝ) := by
    have hnonpos : (σ₀ ^ 2 * 48 / 25) *
        (lam_hat σ₀ ω₀ Finset.univ ⟨1, by decide⟩ + 1 / 12) ^ 2 ≤ 0 := by linarith
    linarith [sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hnonpos (by positivity))
      (sq_nonneg _))]
  have hrisk0 : multiPPIRisk ℐ (S σ₀) (n_hat σ₀ ω₀) (lam_hat σ₀ ω₀) = 73 / 72 * σ₀ ^ 2 := by
    rw [multiPPIRisk_def, hflt0, Finset.sum_pair hne_set, hn_u0, hn_one0,
      ← dotProduct_coordEmbed_mulVec, ← dotProduct_coordEmbed_mulVec]
    simp [dotProduct, mulVec, hS_eq', Fin.sum_univ_two, hv10, hv11, show lam_hat σ₀ ω₀ {1}
      ⟨1, by decide⟩ = 1 / 12 by rw [hv21, hv11]; norm_num]; ring
  have hsing_le : ∫ ω in ({ω₀} : Set (Fin 5 → Fin 2 → Bool)), (multiPPIRisk ℐ (S σ₀) (n_hat σ₀ ω)
      (lam_hat σ₀ ω) - optimalVariance ℐ c B (S σ₀) a) ∂P ≤
      ∫ ω in {ω | ‖S_hat σ₀ ω - S σ₀‖ ≤ γ_min / 2}, (multiPPIRisk ℐ (S σ₀) (n_hat σ₀ ω)
        (lam_hat σ₀ ω) - optimalVariance ℐ c B (S σ₀) a) ∂P :=
    setIntegral_mono_set Integrable.of_finite.integrableOn ((ae_restrict_mem₀
      ((AEStronglyMeasurable.of_discrete).nullMeasurableSet_le aestronglyMeasurable_const)).mono
      fun ω hω ↦ by
        have hf := multiAllocate_feasible_and_min hc_nn hc_pos B a hne_feas
          (posDef_of_opNorm_sub_le_half hS (isHermitian_empiricalCovMatrix _) hω).2
        exact sub_nonneg.mpr ((optimalVariance_le_allocMinVar hS.posSemidef hf.1
          ((exists_isAlgUnbiased_iff ℐ a (n_hat σ₀ ω)).mp ⟨lam_hat σ₀ ω, hf.2.2.1⟩)).trans
          (allocMinVar_le_multiPPIRisk hS hf.2.2.1)))
      (Filter.Eventually.of_forall fun ω hω ↦ (Set.mem_singleton_iff.mp hω) ▸ hnorm0)
  rw [integral_singleton, smul_eq_mul, show P.real {ω₀} = 1 / 1024 from
    (probReal_pi_rademacher_singleton ω₀).trans (by norm_num)] at hsing_le
  have hlow : σ₀ ^ 2 / 73728 ≤ ∫ ω in {ω | ‖S_hat σ₀ ω - S σ₀‖ ≤ γ_min / 2},
      (multiPPIRisk ℐ (S σ₀) (n_hat σ₀ ω) (lam_hat σ₀ ω) - optimalVariance ℐ c B (S σ₀) a) ∂P :=
    by linarith
  refine ⟨σ₀, ⟨σ₀ ^ 2, sq_nonneg σ₀⟩, hσ_pos, rfl, hS, iIndepFun_pi fun _ ↦
    (Measurable.of_discrete (f := fun b ↦ σ₀ • rademacherEuclideanVec (Fin 2) b)).aemeasurable,
    fun j ↦ ((rademacher_identDistrib_eval (N := 5) j).trans (rademacher_identDistrib_eval
      (N := 5) 0).symm).comp (Measurable.of_discrete (f := fun b ↦
      σ₀ • rademacherEuclideanVec (Fin 2) b)), hsg0, hγ_eq, hcls_eq, hlow, ?_, ?_⟩ <;>
    rw [hcls_eq]
  exacts [hK1.trans_le hlow, hK2.trans_le hlow]
end Erratum4
end Papers.arxiv_2603_27414
