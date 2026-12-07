module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clauson Carvalho da Silva, Christian
   Lessig, "Variational symplectic diagonally implicit Runge-Kutta methods for isospectral
   systems", arXiv:2112.13721v1, https://arxiv.org/abs/2112.13721v1, DOI:
   https://doi.org/10.1007/s10543-022-00932-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.SymplecticDIRK
public import PaperLib.NumericalAnalysis.TimeIntegration.VariationalIntegrator
public import Papers.arxiv_2112_13721.Preliminaries
public import Papers.arxiv_2112_13721.LiePoisson

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-!
# Right-Invariant Isospectral SDIRK Integrators and Variational Principle (`arXiv:2112.13721`)

Complete formalization under standard Lean axioms of Appendix A
(`right_invariance.tex`): right-invariant cotangent SDIRK steps,
staggered reduced Cayley equations, $\mathfrak{so}(3)$ time-direction distinction, `stageProdRev`
factorizations, quadratic-subgroup and isospectral preservation, and the right-invariant variational
discrete Euler--Poincar\'e theorem.

## Main declarations

* `rightInvariance_typo_mismatch`, `IsRightStaggeredCayleyStep`, `isRightStaggeredCayleyStep_def`,
  `isRightStaggeredCayleyStep_iff`, `rightSDIRK_interm_eq`, `rightSDIRK_halfStep_linear_eq`,
  `rightSDIRK_isRightStaggeredCayleyStep`, `rightSDIRK_interm_succ_eq_scaledCayley`,
  `rightSDIRK_stageOut_eq_stageProdRev`, `rightSDIRK_mem_quadraticSubgroup`,
  `isRightStaggeredCayleyStep_neg_step_iff`, `dScaledCayleyInv_sub_neg_eq_neg_lie`,
  `IsRightStaggeredCayleyStep.succ_eq_conj`, `IsRightStaggeredCayleyStep.last_eq_conj`,
  `IsRightStaggeredCayleyStep.isSimilarTo_last`, `IsRightStaggeredCayleyStep.invariants_last_eq`,
  `right_vs_left_time_direction_so3`, `rightSDIRK_isSimilarTo_last_of_skewHermitian`,
  `rightDiscreteSDIRKAction`, `rightDiscreteSDIRKAction_def`,
  `twoStep_right_scaledCayley_variation`, `right_summation_by_parts_of_isFixedEndpointVariation`,
  `right_variational_withinStep_eulerPoincare`, `right_variational_crossStep_eulerPoincare`,
  `isRightStaggeredCayleyStep_iff_eulerPoincare`, `right_variational_coadjoint_similarity`.

## Source correspondence & formalization notes

* `right_invariance.tex`: lines 5--22.
* `right_invariance.tex:5`: writes $h \cdot (g, p) = (hg, (h^\dagger)^{-1})$, omitting $p$; the
  cotangent lift is $h \cdot (g, p) = (hg, (h^\dagger)^{-1} p)$.
* `right_invariance.tex:9-10`: evaluates $\nabla H$ and $B$ at $g^\dagger p$ rather than
  $p g^\dagger$ (`rightInvariance_typo_mismatch`); `hamRightVecField` uses $p g^\dagger$.
-/

public section
namespace Papers.arxiv_2112_13721
open Filter Matrix Topology
open scoped Matrix Matrix.Norms.Frobenius
attribute [local instance 100] LieRing.ofAssociativeRing

private lemma conjTranspose_real_smul_ri {n 𝕜 : Type*} [RCLike 𝕜] (r : ℝ) (A : Matrix n n 𝕜) :
    (r • A)ᴴ = r • Aᴴ := by
  ext i j; simp only [Matrix.conjTranspose_apply, Matrix.smul_apply]; exact star_smul r (A j i)

/-- Witness on `SO(2)` showing `gᴴ * p ≠ p * gᴴ` and non-closure of `-⁅B (gᴴ * p), p * gᴴ⁆`. -/
theorem rightInvariance_typo_mismatch :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (g₁ p₁ g₂ p₂ : Matrix (Fin 2) (Fin 2) ℝ),
      g₁ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ ∧ g₂ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ ∧
      g₂ᴴ * p₂ ≠ p₂ * g₂ᴴ ∧ rightMomentumMap g₁ p₁ = rightMomentumMap g₂ p₂ ∧
      -⁅B (g₁ᴴ * p₁), rightMomentumMap g₁ p₁⁆ ≠ -⁅B (g₂ᴴ * p₂), rightMomentumMap g₂ p₂⁆ ∧
      ¬ ∃ F : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ, ∀ g p,
        -⁅B (gᴴ * p), rightMomentumMap g p⁆ = F (rightMomentumMap g p) := by
  set p₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 0]
  set g₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
  set p₂ : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 0, 0]
  have hmom : rightMomentumMap (1 : Matrix (Fin 2) (Fin 2) ℝ) p₁ = rightMomentumMap g₂ p₂ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [p₁, g₂, p₂, rightMomentumMap_def, Matrix.mul_apply, Fin.sum_univ_two]
  have hneq : -⁅((1 : Matrix (Fin 2) (Fin 2) ℝ)ᴴ * p₁)ᴴ,
        rightMomentumMap (1 : Matrix (Fin 2) (Fin 2) ℝ) p₁⁆ ≠
      -⁅(g₂ᴴ * p₂)ᴴ, rightMomentumMap g₂ p₂⁆ := fun heq ↦ by
    have hbr : ∀ X Y : Matrix (Fin 2) (Fin 2) ℝ, ⁅X, Y⁆ = X * Y - Y * X := fun _ _ ↦ rfl
    have h00 := congrFun (congrFun heq 0) 0
    rw [Matrix.conjTranspose_one, Matrix.one_mul, rightMomentumMap_one_left, hbr, hbr] at h00
    simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, star_trivial, p₁, g₂, p₂, rightMomentumMap_def] at h00
    norm_num at h00
  refine ⟨fun X ↦ Xᴴ, 1, p₁, g₂, p₂, Submonoid.one_mem _, ?_, ?_, hmom, hneq,
    fun ⟨F, hF⟩ ↦ hneq (by rw [hF, hF, hmom])⟩
  · rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    exact ⟨by ext i j; fin_cases i <;> fin_cases j <;>
      simp [g₂, Matrix.mul_apply, Fin.sum_univ_two], by simp [g₂, Matrix.det_fin_two]⟩
  · intro hcomm; have h00 := congrFun (congrFun hcomm 0) 0
    simp [g₂, p₂, Matrix.mul_apply, Fin.sum_univ_two] at h00

section RightSDIRK
variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
private lemma one_sub_mul_one_add_comm (r : ℝ) (A : Matrix n n 𝕜) :
    (1 - r • A) * (1 + r • A) = (1 + r • A) * (1 - r • A) := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_one]; abel
private lemma isUnit_conjTranspose_ri {M : Matrix n n 𝕜} (hM : IsUnit M) : IsUnit Mᴴ :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (by rw [det_conjTranspose]; exact ((Matrix.isUnit_iff_isUnit_det _).mp hM).star)
private lemma left_rec_last {s : ℕ} {A : Fin s → Matrix n n 𝕜} {z : Fin (s + 1) → Matrix n n 𝕜}
    {g₀ : Matrix n n 𝕜} (hz0 : z 0 = g₀) (hrec : ∀ i : Fin s, z i.succ = A i * z i.castSucc) :
    z (Fin.last s) = stageProdRev A * g₀ := by
  induction s with
  | zero => rw [Fin.last_zero, hz0, stageProdRev_zero, Matrix.one_mul]
  | succ s ih =>
      rw [← Fin.succ_last, hrec (Fin.last s), stageProdRev_castSucc, Matrix.mul_assoc]
      exact congrArg (A (Fin.last s) * ·) (ih (A := A ∘ Fin.castSucc) (z := z ∘ Fin.castSucc) hz0
        fun i ↦ hrec i.castSucc)
/-- Right-invariant staggered Cayley reduced-momentum equations across an `s`-stage step. -/
def IsRightStaggeredCayleyStep {s : ℕ} (b : Fin s → ℝ) (B : Matrix n n 𝕜 → Matrix n n 𝕜) (h : ℝ)
    (μ_r : Fin (s + 1) → Matrix n n 𝕜) (μ_c : Fin s → Matrix n n 𝕜) : Prop :=
  ∀ i : Fin s, μ_r i.castSucc = dScaledCayleyInv (-(h * b i) • B (μ_c i)) (μ_c i) ∧
    μ_r i.succ = dScaledCayleyInv ((h * b i) • B (μ_c i)) (μ_c i)
/-- Definitional unfolding of `IsRightStaggeredCayleyStep`. -/
theorem isRightStaggeredCayleyStep_def {s : ℕ} (b : Fin s → ℝ) (B : Matrix n n 𝕜 → Matrix n n 𝕜)
    (h : ℝ) (μ_r : Fin (s + 1) → Matrix n n 𝕜) (μ_c : Fin s → Matrix n n 𝕜) :
    IsRightStaggeredCayleyStep b B h μ_r μ_c = ∀ i : Fin s,
      μ_r i.castSucc = dScaledCayleyInv (-(h * b i) • B (μ_c i)) (μ_c i) ∧
      μ_r i.succ = dScaledCayleyInv ((h * b i) • B (μ_c i)) (μ_c i) := by rfl
/-- Characterization of `IsRightStaggeredCayleyStep`. -/
@[grind =] theorem isRightStaggeredCayleyStep_iff {s : ℕ} {b : Fin s → ℝ}
    {B : Matrix n n 𝕜 → Matrix n n 𝕜} {h : ℝ} {μ_r : Fin (s + 1) → Matrix n n 𝕜}
    {μ_c : Fin s → Matrix n n 𝕜} : IsRightStaggeredCayleyStep b B h μ_r μ_c ↔ ∀ i : Fin s,
      μ_r i.castSucc = dScaledCayleyInv (-(h * b i) • B (μ_c i)) (μ_c i) ∧
      μ_r i.succ = dScaledCayleyInv ((h * b i) • B (μ_c i)) (μ_c i) := by rfl
section CotangentStep
variable {s : ℕ} {b : Fin s → ℝ} {B : Matrix n n 𝕜 → Matrix n n 𝕜} {h : ℝ}
  {g₀ p₀ : Matrix n n 𝕜} {Y : Fin s → Matrix n n 𝕜 × Matrix n n 𝕜}
/-- Unconditional half-step formulas for `(g_r, p_r)` in a right-invariant SDIRK step. -/
theorem rightSDIRK_interm_eq
    (hY : (ButcherTableau.symplecticDIRK b).IsStageSolution (hamRightVecField B) h (g₀, p₀) Y)
    (i : Fin s) : let Z := ButcherTableau.symplecticDIRKInterm b (hamRightVecField B) h (g₀, p₀) Y
    let μc := rightMomentumMap (Y i).1 (Y i).2
    (Z i.castSucc).1 = (1 - ((h * b i) / 2) • (B μc)ᴴ) * (Y i).1 ∧
    (Z i.succ).1 = (1 + ((h * b i) / 2) • (B μc)ᴴ) * (Y i).1 ∧
    (Z i.castSucc).2 = (1 + ((h * b i) / 2) • B μc) * (Y i).2 ∧
    (Z i.succ).2 = (1 - ((h * b i) / 2) • B μc) * (Y i).2 := by
  intro Z μc; have hm := (ButcherTableau.isStageSolution_symplecticDIRK_iff_interm_half
    b (hamRightVecField B) h (g₀, p₀) Y).mp hY i
  have h1 := congrArg Prod.fst hm; have h2 := congrArg Prod.snd hm
  simp only [Prod.fst_add, Prod.smul_fst, hamRightVecField_fst] at h1
  simp only [Prod.snd_add, Prod.smul_snd, hamRightVecField_snd, smul_neg] at h2
  have hc1 : (Z i.castSucc).1 = (1 - ((h * b i) / 2) • (B μc)ᴴ) * (Y i).1 := by
    rw [eq_sub_of_add_eq h1.symm, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  have hc2 : (Z i.castSucc).2 = (1 + ((h * b i) / 2) • B μc) * (Y i).2 := by
    rw [eq_sub_of_add_eq h2.symm, sub_neg_eq_add, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  refine ⟨hc1, ?_, hc2, ?_⟩
  · dsimp only [Z]; rw [ButcherTableau.symplecticDIRKInterm_succ, Prod.fst_add, Prod.smul_fst, hc1,
      hamRightVecField_fst, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]; module
  · dsimp only [Z]; rw [ButcherTableau.symplecticDIRKInterm_succ, Prod.snd_add, Prod.smul_snd, hc2,
      hamRightVecField_snd, smul_neg, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul,
      Matrix.smul_mul]; module
/-- Unconditional half-step linear Cayley relation between `g_{r,i}` and `g_{r,i+1}` on the left. -/
theorem rightSDIRK_halfStep_linear_eq
    (hY : (ButcherTableau.symplecticDIRK b).IsStageSolution (hamRightVecField B) h (g₀, p₀) Y)
    (i : Fin s) : (1 - ((h * b i) / 2) • (B (rightMomentumMap (Y i).1 (Y i).2))ᴴ) *
        (ButcherTableau.symplecticDIRKInterm b (hamRightVecField B) h (g₀, p₀) Y i.succ).1 =
      (1 + ((h * b i) / 2) • (B (rightMomentumMap (Y i).1 (Y i).2))ᴴ) *
        (ButcherTableau.symplecticDIRKInterm b (hamRightVecField B) h (g₀, p₀) Y i.castSucc).1 := by
  obtain ⟨hc1, hs1, _, _⟩ := rightSDIRK_interm_eq hY i
  rw [hs1, hc1, ← Matrix.mul_assoc, one_sub_mul_one_add_comm, Matrix.mul_assoc]
private lemma rightMom_half_mul (r : ℝ) (X g p : Matrix n n 𝕜) :
    rightMomentumMap ((1 - (r / 2) • Xᴴ) * g) ((1 + (r / 2) • X) * p) =
      dScaledCayleyInv (-(r • X)) (rightMomentumMap g p) := by
  have hr : (1 / 2 : ℝ) * r = r / 2 := by ring
  simp only [rightMomentumMap_def, dScaledCayleyInv_def, conjTranspose_mul, conjTranspose_sub,
    conjTranspose_one, conjTranspose_real_smul_ri, conjTranspose_conjTranspose, smul_neg,
    smul_smul, hr, sub_neg_eq_add, ← sub_eq_add_neg, Matrix.mul_assoc]
/-- Every stage solution of `symplecticDIRK b` on `hamRightVecField B` satisfies
`IsRightStaggeredCayleyStep` unconditionally. -/
theorem rightSDIRK_isRightStaggeredCayleyStep
    (hY : (ButcherTableau.symplecticDIRK b).IsStageSolution (hamRightVecField B) h (g₀, p₀) Y) :
    IsRightStaggeredCayleyStep b B h (fun k ↦ rightMomentumMap
        (ButcherTableau.symplecticDIRKInterm b (hamRightVecField B) h (g₀, p₀) Y k).1
        (ButcherTableau.symplecticDIRKInterm b (hamRightVecField B) h (g₀, p₀) Y k).2)
      (fun i ↦ rightMomentumMap (Y i).1 (Y i).2) := fun i ↦ by
  obtain ⟨hg_c, hg_s, hp_c, hp_s⟩ := rightSDIRK_interm_eq hY i; dsimp only
  refine ⟨by rw [hg_c, hp_c, rightMom_half_mul, neg_smul], ?_⟩
  have h1 := rightMom_half_mul (-(h * b i)) (B (rightMomentumMap (Y i).1 (Y i).2)) (Y i).1 (Y i).2
  simpa [hg_s, hp_s, neg_div, neg_smul, sub_neg_eq_add, ← sub_eq_add_neg] using h1
/-- Left-Cayley stage updates for `(g_{r,i+1}, p_{r,i+1})` under stage Cayley invertibility. -/
theorem rightSDIRK_interm_succ_eq_scaledCayley
    (hY : (ButcherTableau.symplecticDIRK b).IsStageSolution (hamRightVecField B) h (g₀, p₀) Y)
    {i : Fin s}
    (hsub : IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) • B (rightMomentumMap (Y i).1 (Y i).2))))
    (hadd : IsUnit (1 + (1 / 2 : ℝ) • ((h * b i) • B (rightMomentumMap (Y i).1 (Y i).2)))) :
    let Z := ButcherTableau.symplecticDIRKInterm b (hamRightVecField B) h (g₀, p₀) Y
    let μc := rightMomentumMap (Y i).1 (Y i).2
    (Z i.succ).1 = scaledCayley ((h * b i) • (B μc)ᴴ) * (Z i.castSucc).1 ∧
    (Z i.succ).2 = (scaledCayley ((h * b i) • B μc))⁻¹ * (Z i.castSucc).2 := by
  intro Z μc; have hsubH : IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) • (B μc)ᴴ)) := by
    simpa [conjTranspose_sub, conjTranspose_real_smul_ri] using isUnit_conjTranspose_ri hsub
  have hlin := rightSDIRK_halfStep_linear_eq hY i
  rw [show ((h * b i) / 2 : ℝ) = (1 / 2 : ℝ) * (h * b i) by ring, ← smul_smul] at hlin
  refine ⟨?_, ?_⟩
  · calc (Z i.succ).1
        = (1 - (1 / 2 : ℝ) • ((h * b i) • (B μc)ᴴ))⁻¹ *
            ((1 - (1 / 2 : ℝ) • ((h * b i) • (B μc)ᴴ)) * (Z i.succ).1) := by
          rw [← Matrix.mul_assoc, nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hsubH),
            Matrix.one_mul]
      _ = _ := by rw [hlin, scaledCayley_def, Matrix.mul_assoc]
  · set X := (h * b i) • B μc; obtain ⟨_, _, hp_c, hp_s⟩ := rightSDIRK_interm_eq hY i
    have hhalf : ((h * b i) / 2 : ℝ) • B μc = (1 / 2 : ℝ) • X := by
      simp only [X, smul_smul]; ring_nf
    rw [← scaledCayley_neg hsub hadd, scaledCayley_eq_mul_inv (-X), smul_neg, sub_neg_eq_add,
      ← sub_eq_add_neg, hp_s, hp_c, hhalf]
    calc (1 - (1 / 2 : ℝ) • X) * (Y i).2
        = (1 - (1 / 2 : ℝ) • X) * ((1 + (1 / 2 : ℝ) • X)⁻¹ * (1 + (1 / 2 : ℝ) • X)) * (Y i).2 := by
          rw [nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hadd), Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
/-- Reversed stage-product formulas for `(g₁, p₁)` of a right-invariant SDIRK step. -/
theorem rightSDIRK_stageOut_eq_stageProdRev
    (hY : (ButcherTableau.symplecticDIRK b).IsStageSolution (hamRightVecField B) h (g₀, p₀) Y)
    (hsub : ∀ i, IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) • B (rightMomentumMap (Y i).1 (Y i).2))))
    (hadd : ∀ i, IsUnit (1 + (1 / 2 : ℝ) • ((h * b i) • B (rightMomentumMap (Y i).1 (Y i).2)))) :
    let out := (ButcherTableau.symplecticDIRK b).stageOut (hamRightVecField B) h (g₀, p₀) Y
    out.1 = stageProdRev
      (fun i ↦ scaledCayley ((h * b i) • (B (rightMomentumMap (Y i).1 (Y i).2))ᴴ)) * g₀ ∧
    out.2 = stageProdRev
      (fun i ↦ (scaledCayley ((h * b i) • B (rightMomentumMap (Y i).1 (Y i).2)))⁻¹) * p₀ := by
  intro out; dsimp only [out]; rw [← ButcherTableau.symplecticDIRKInterm_last]
  exact ⟨left_rec_last (z := fun k ↦
      (ButcherTableau.symplecticDIRKInterm b (hamRightVecField B) h (g₀, p₀) Y k).1) (by simp)
      fun i ↦ (rightSDIRK_interm_succ_eq_scaledCayley hY (hsub i) (hadd i)).1,
    left_rec_last (z := fun k ↦
      (ButcherTableau.symplecticDIRKInterm b (hamRightVecField B) h (g₀, p₀) Y k).2) (by simp)
      fun i ↦ (rightSDIRK_interm_succ_eq_scaledCayley hY (hsub i) (hadd i)).2⟩
/-- Intermediate and full-step preservation of `Matrix.quadraticSubgroup J`. -/
theorem rightSDIRK_mem_quadraticSubgroup {J : Matrix n n 𝕜}
    (hY : (ButcherTableau.symplecticDIRK b).IsStageSolution (hamRightVecField B) h (g₀, p₀) Y)
    (hu₀ : IsUnit g₀) (hg₀ : hu₀.unit ∈ quadraticSubgroup J)
    (hB_alg : ∀ i, (B (rightMomentumMap (Y i).1 (Y i).2))ᴴ ∈ quadraticLieSubalgebra J)
    (hsub : ∀ i, IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) • B (rightMomentumMap (Y i).1 (Y i).2))))
    (hadd : ∀ i, IsUnit (1 + (1 / 2 : ℝ) • ((h * b i) • B (rightMomentumMap (Y i).1 (Y i).2)))) :
    (∀ k : Fin (s + 1),
      ∃ hk : IsUnit (ButcherTableau.symplecticDIRKInterm b (hamRightVecField B) h (g₀, p₀) Y k).1,
        hk.unit ∈ quadraticSubgroup J) ∧
    (∃ h₁ : IsUnit ((ButcherTableau.symplecticDIRK b).stageOut (hamRightVecField B) h (g₀, p₀) Y).1,
      h₁.unit ∈ quadraticSubgroup J) := by
  have hint : ∀ k : Fin (s + 1),
      ∃ hk : IsUnit (ButcherTableau.symplecticDIRKInterm b (hamRightVecField B) h (g₀, p₀) Y k).1,
        hk.unit ∈ quadraticSubgroup J := fun k ↦ by
    refine Fin.induction ⟨by simpa using hu₀, ?_⟩ (fun i ⟨hi_u, hi_mem⟩ ↦ ?_) k
    · rw [mem_quadraticSubgroup]; simpa [IsUnit.unit_spec] using mem_quadraticSubgroup.mp hg₀
    · set μc := rightMomentumMap (Y i).1 (Y i).2
      have hsubH : IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) • (B μc)ᴴ)) := by
        simpa [conjTranspose_sub, conjTranspose_real_smul_ri] using isUnit_conjTranspose_ri (hsub i)
      have haddH : IsUnit (1 + (1 / 2 : ℝ) • ((h * b i) • (B μc)ᴴ)) := by
        simpa [conjTranspose_add, conjTranspose_real_smul_ri] using isUnit_conjTranspose_ri (hadd i)
      have hstep := (rightSDIRK_interm_succ_eq_scaledCayley hY (hsub i) (hadd i)).1
      refine ⟨hstep ▸ (isUnit_scaledCayley hsubH haddH).mul hi_u, ?_⟩
      have hmul_mem := (quadraticSubgroup J).mul_mem (scaledCayley_mem_quadraticSubgroup
        ((quadraticLieSubalgebra J).smul_mem (h * b i) (hB_alg i)) hsubH haddH) hi_mem
      rw [mem_quadraticSubgroup] at hmul_mem ⊢; simpa [IsUnit.unit_spec, hstep] using hmul_mem
  exact ⟨hint, by rw [← ButcherTableau.symplecticDIRKInterm_last]; exact hint (Fin.last s)⟩
end CotangentStep
/-- Negating `h ↦ -h` in `IsRightStaggeredCayleyStep` flips to the left-invariant signs. -/
theorem isRightStaggeredCayleyStep_neg_step_iff {s : ℕ} {b : Fin s → ℝ}
    {B : Matrix n n 𝕜 → Matrix n n 𝕜} {h : ℝ} {μ_r : Fin (s + 1) → Matrix n n 𝕜}
    {μ_c : Fin s → Matrix n n 𝕜} : IsRightStaggeredCayleyStep b B (-h) μ_r μ_c ↔ ∀ i : Fin s,
      μ_r i.castSucc = dScaledCayleyInv ((h * b i) • B (μ_c i)) (μ_c i) ∧
      μ_r i.succ = dScaledCayleyInv (-(h * b i) • B (μ_c i)) (μ_c i) := by
  rw [isRightStaggeredCayleyStep_iff]; exact forall_congr' fun _ ↦ by rw [neg_mul, neg_neg]
/-- Exact linear-commutator difference between right- and left-invariant forward half-steps. -/
theorem dScaledCayleyInv_sub_neg_eq_neg_lie (h : ℝ) (B μ : Matrix n n 𝕜) :
    dScaledCayleyInv (h • B) μ - dScaledCayleyInv (-(h • B)) μ = -(h • ⁅B, μ⁆) := by
  have hbr : ⁅B, μ⁆ = B * μ - μ * B := rfl
  rw [dScaledCayleyInv_def, dScaledCayleyInv_def, hbr, smul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; module
section StaggeredSimilarity
variable {s : ℕ} {b : Fin s → ℝ} {B : Matrix n n 𝕜 → Matrix n n 𝕜} {h : ℝ}
  {μ_r : Fin (s + 1) → Matrix n n 𝕜} {μ_c : Fin s → Matrix n n 𝕜}
/-- Stage similarity transformation for any solution of `IsRightStaggeredCayleyStep`. -/
theorem IsRightStaggeredCayleyStep.succ_eq_conj (hst : IsRightStaggeredCayleyStep b B h μ_r μ_c)
    {i : Fin s} (hsub : IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) • B (μ_c i))))
    (hadd : IsUnit (1 + (1 / 2 : ℝ) • ((h * b i) • B (μ_c i)))) :
    μ_r i.succ = (scaledCayley ((h * b i) • B (μ_c i)))⁻¹ * μ_r i.castSucc *
      scaledCayley ((h * b i) • B (μ_c i)) := by
  obtain ⟨hcast, hsucc⟩ := hst i; set X := (h * b i) • B (μ_c i)
  rw [hsucc, hcast, neg_smul, ← scaledCayley_neg hsub hadd, scaledCayley_eq_mul_inv (-X),
    scaledCayley_def X, dScaledCayleyInv_def (-X), dScaledCayleyInv_def X, smul_neg,
    sub_neg_eq_add, ← sub_eq_add_neg]
  calc (1 - (1 / 2 : ℝ) • X) * μ_c i * (1 + (1 / 2 : ℝ) • X)
      = (1 - (1 / 2 : ℝ) • X) * ((1 + (1 / 2 : ℝ) • X)⁻¹ * (1 + (1 / 2 : ℝ) • X)) * μ_c i *
          ((1 - (1 / 2 : ℝ) • X) * (1 - (1 / 2 : ℝ) • X)⁻¹) * (1 + (1 / 2 : ℝ) • X) := by
        rw [nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hadd),
          mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hsub)]; simp only [Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]
private lemma staggered_last_eq_rev_mul_prod (hst : IsRightStaggeredCayleyStep b B h μ_r μ_c)
    (hsub : ∀ i, IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) • B (μ_c i))))
    (hadd : ∀ i, IsUnit (1 + (1 / 2 : ℝ) • ((h * b i) • B (μ_c i)))) :
    μ_r (Fin.last s) = stageProdRev (fun i ↦ (scaledCayley ((h * b i) • B (μ_c i)))⁻¹) * μ_r 0 *
      stageProd (fun i ↦ scaledCayley ((h * b i) • B (μ_c i))) := by
  induction s with
  | zero => rw [Fin.last_zero, stageProdRev_zero, stageProd_zero, Matrix.one_mul, Matrix.mul_one]
  | succ s ih =>
      have hih := ih (b := b ∘ Fin.castSucc) (μ_r := μ_r ∘ Fin.castSucc) (μ_c := μ_c ∘ Fin.castSucc)
        (fun i ↦ by simp only [Function.comp_apply, ← Fin.succ_castSucc]; exact hst i.castSucc)
        (fun i ↦ hsub i.castSucc) (fun i ↦ hadd i.castSucc)
      simp only [Function.comp_apply, Fin.castSucc_zero] at hih
      rw [← Fin.succ_last, hst.succ_eq_conj (hsub (Fin.last s)) (hadd (Fin.last s)), hih,
        stageProdRev_castSucc, stageProd_castSucc]; simp only [Function.comp_def, Matrix.mul_assoc]
/-- Full-step conjugation identity for any solution of `IsRightStaggeredCayleyStep`. -/
theorem IsRightStaggeredCayleyStep.last_eq_conj (hst : IsRightStaggeredCayleyStep b B h μ_r μ_c)
    (hsub : ∀ i, IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) • B (μ_c i))))
    (hadd : ∀ i, IsUnit (1 + (1 / 2 : ℝ) • ((h * b i) • B (μ_c i)))) :
    let P := stageProd (fun i ↦ scaledCayley ((h * b i) • B (μ_c i)))
    μ_r (Fin.last s) = P⁻¹ * μ_r 0 * P ∧ μ_r (Fin.last s) =
      stageProdRev (fun i ↦ (scaledCayley ((h * b i) • B (μ_c i)))⁻¹) * μ_r 0 * P := by
  intro P; have hmain := staggered_last_eq_rev_mul_prod hst hsub hadd
  have hrev := stageProdRev_inv_eq_stageProd_inv
    (A := fun i ↦ scaledCayley ((h * b i) • B (μ_c i)))
    fun i ↦ isUnit_scaledCayley (hsub i) (hadd i); exact ⟨hrev ▸ hmain, hmain⟩
/-- Full-step matrix similarity across `IsRightStaggeredCayleyStep`. -/
theorem IsRightStaggeredCayleyStep.isSimilarTo_last (hst : IsRightStaggeredCayleyStep b B h μ_r μ_c)
    (hsub : ∀ i, IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) • B (μ_c i))))
    (hadd : ∀ i, IsUnit (1 + (1 / 2 : ℝ) • ((h * b i) • B (μ_c i)))) :
    IsSimilarTo (μ_r (Fin.last s)) (μ_r 0) := by
  rw [isSimilarTo_iff]
  have hP : IsUnit (stageProd (fun i ↦ scaledCayley ((h * b i) • B (μ_c i)))) :=
    isUnit_stageProd fun i ↦ isUnit_scaledCayley (hsub i) (hadd i)
  have hdP := (Matrix.isUnit_iff_isUnit_det _).mp hP
  refine ⟨(stageProd (fun i ↦ scaledCayley ((h * b i) • B (μ_c i))))⁻¹,
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [det_nonsing_inv]; exact hdP.ringInverse), ?_⟩
  rw [nonsing_inv_nonsing_inv _ hdP]; exact (hst.last_eq_conj hsub hadd).1
/-- Preservation of `charpoly`, `det`, `trace`, trace powers, `spectrum`, and eigenvalues. -/
theorem IsRightStaggeredCayleyStep.invariants_last_eq
    (hst : IsRightStaggeredCayleyStep b B h μ_r μ_c)
    (hsub : ∀ i, IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) • B (μ_c i))))
    (hadd : ∀ i, IsUnit (1 + (1 / 2 : ℝ) • ((h * b i) • B (μ_c i)))) :
    (μ_r (Fin.last s)).charpoly = (μ_r 0).charpoly ∧
    (μ_r (Fin.last s)).det = (μ_r 0).det ∧ (μ_r (Fin.last s)).trace = (μ_r 0).trace ∧
    (∀ k : ℕ, ((μ_r (Fin.last s)) ^ k).trace = ((μ_r 0) ^ k).trace) ∧
    spectrum 𝕜 (μ_r (Fin.last s)) = spectrum 𝕜 (μ_r 0) ∧
    (∀ c : 𝕜, Module.End.HasEigenvalue (μ_r (Fin.last s)).toLin' c ↔
      Module.End.HasEigenvalue (μ_r 0).toLin' c) := by
  have hsim := hst.isSimilarTo_last hsub hadd
  exact ⟨hsim.charpoly_eq, hsim.det_eq, hsim.trace_eq, hsim.trace_pow_eq, hsim.spectrum_eq,
    hsim.hasEigenvalue_toLin'_iff⟩
end StaggeredSimilarity
/-- Concrete `so(3)` witness distinguishing the right-invariant step from the `-h` left step. -/
theorem right_vs_left_time_direction_so3 : ∃ Ω μ₀ : Matrix (Fin 3) (Fin 3) ℝ,
      Ω ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ ∧ μ₀ ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ ∧
      ∀ h : ℝ, h ≠ 0 →
        let μcR := dScaledCayley (-(h • Ω)) μ₀; let μcL := dScaledCayley (h • Ω) μ₀
        let μrR : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := ![μ₀, dScaledCayleyInv (h • Ω) μcR]
        let μrL : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := ![μ₀, dScaledCayleyInv (-(h • Ω)) μcL]
        IsRightStaggeredCayleyStep (fun _ : Fin 1 ↦ 1) (fun _ ↦ Ω) h μrR (fun _ ↦ μcR) ∧
        IsRightStaggeredCayleyStep (fun _ : Fin 1 ↦ 1) (fun _ ↦ Ω) (-h) μrL (fun _ ↦ μcL) ∧
        μrR 1 ≠ μrL 1 := by
  set Ω : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 0]
  set μ₀ : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, -1; 0, 1, 0]
  have hΩ : Ω ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ := by
    rw [LieAlgebra.Orthogonal.mem_so]; ext i j; fin_cases i <;> fin_cases j <;> simp [Ω]
  have hμ₀ : μ₀ ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ := by
    rw [LieAlgebra.Orthogonal.mem_so]; ext i j; fin_cases i <;> fin_cases j <;> simp [μ₀]
  refine ⟨Ω, μ₀, hΩ, hμ₀, ?_⟩; intro h hh μcR μcL μrR μrL
  set A := 1 - (1 / 2 : ℝ) • (h • Ω); set B := 1 + (1 / 2 : ℝ) • (h • Ω)
  have hsub : IsUnit A := by
    dsimp only [A]; rw [smul_smul]; exact isUnit_one_sub_real_smul_of_mem_so hΩ ((1 / 2) * h)
  have hadd : IsUnit B := by
    dsimp only [B]; rw [smul_smul]; exact isUnit_one_add_real_smul_of_mem_so hΩ ((1 / 2) * h)
  have hsub_n : IsUnit (1 - (1 / 2 : ℝ) • (-(h • Ω))) := by
    simpa [B, smul_neg, sub_neg_eq_add] using hadd
  have hadd_n : IsUnit (1 + (1 / 2 : ℝ) • (-(h • Ω))) := by
    simpa [A, smul_neg, sub_eq_add_neg] using hsub
  have hstR : IsRightStaggeredCayleyStep (fun _ : Fin 1 ↦ 1) (fun _ ↦ Ω) h μrR (fun _ ↦ μcR) :=
    fun i ↦ by fin_cases i; exact ⟨by simpa [μrR, μcR, neg_smul] using
      (dScaledCayleyInv_dScaledCayley hsub_n hadd_n μ₀).symm, by simp [μrR, μcR]⟩
  have hstL : IsRightStaggeredCayleyStep (fun _ : Fin 1 ↦ 1) (fun _ ↦ Ω) (-h) μrL (fun _ ↦ μcL) :=
    fun i ↦ by fin_cases i; exact ⟨by simpa [μrL, μcL] using
      (dScaledCayleyInv_dScaledCayley hsub hadd μ₀).symm, by simp [μrL, μcL, neg_smul]⟩
  refine ⟨hstR, hstL, fun heq ↦ ?_⟩
  have hR1 := hstR.succ_eq_conj (i := 0) (by simpa [A] using hsub) (by simpa [B] using hadd)
  have hL1 := hstL.succ_eq_conj (i := 0) (by simpa [neg_smul] using hsub_n)
    (by simpa [neg_smul] using hadd_n)
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, mul_one, neg_smul, scaledCayley_neg hsub hadd,
    nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_scaledCayley hsub hadd)),
    μrR, μrL, Matrix.cons_val_zero] at hR1 hL1; set C := scaledCayley (h • Ω)
  have hA := (Matrix.isUnit_iff_isUnit_det _).mp hsub
  have hB := (Matrix.isUnit_iff_isUnit_det _).mp hadd
  have hAB : A * B = B * A := by
    dsimp only [A, B]; rw [smul_smul]; exact one_sub_mul_one_add_comm _ Ω
  have hCi1 : C⁻¹ = B⁻¹ * A := by
    rw [← scaledCayley_neg hsub hadd, scaledCayley_def]; simp [A, B, smul_neg, sub_eq_add_neg]
  have hCi2 : C⁻¹ = A * B⁻¹ := by
    rw [← scaledCayley_neg hsub hadd, scaledCayley_eq_mul_inv]
    simp [A, B, smul_neg, sub_eq_add_neg]
  have hpoly : A * A * μ₀ * (B * B) = B * B * μ₀ * (A * A) := by
    calc A * A * μ₀ * (B * B) = (A * B) * (C⁻¹ * μ₀ * C) * (A * B) := by
          rw [hCi1, show C = B * A⁻¹ from scaledCayley_eq_mul_inv _]; simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc B B⁻¹, mul_nonsing_inv _ hB, Matrix.one_mul,
            ← Matrix.mul_assoc A⁻¹ A, nonsing_inv_mul _ hA, Matrix.one_mul]
      _ = (B * A) * (C * μ₀ * C⁻¹) * (B * A) := by rw [hR1.symm.trans (heq.trans hL1), hAB]
      _ = B * B * μ₀ * (A * A) := by
          rw [hCi2, show C = A⁻¹ * B from scaledCayley_def _]; simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc A A⁻¹, mul_nonsing_inv _ hA, Matrix.one_mul,
            ← Matrix.mul_assoc B⁻¹ B, nonsing_inv_mul _ hB, Matrix.one_mul]
  have h02 := congrFun (congrFun hpoly 0) 2
  simp [A, B, Ω, μ₀, Matrix.mul_apply, Fin.sum_univ_three] at h02; exact hh (by linarith)

/-- Unconditional full-step isospectrality and `quadraticSubgroup 1` preservation for skew-Hermitian
generators `(B (μ_{c,i}))ᴴ = -B (μ_{c,i})`. -/
theorem rightSDIRK_isSimilarTo_last_of_skewHermitian {s : ℕ} {b : Fin s → ℝ}
    {B : Matrix n n 𝕜 → Matrix n n 𝕜} {h : ℝ} {g₀ p₀ : Matrix n n 𝕜}
    {Y : Fin s → Matrix n n 𝕜 × Matrix n n 𝕜}
    (hY : (ButcherTableau.symplecticDIRK b).IsStageSolution (hamRightVecField B) h (g₀, p₀) Y)
    (hskew : ∀ i, (B (rightMomentumMap (Y i).1 (Y i).2))ᴴ = -B (rightMomentumMap (Y i).1 (Y i).2)) :
    let out := (ButcherTableau.symplecticDIRK b).stageOut (hamRightVecField B) h (g₀, p₀) Y
    IsSimilarTo (rightMomentumMap out.1 out.2) (rightMomentumMap g₀ p₀) ∧
    (∀ (hu₀ : IsUnit g₀), hu₀.unit ∈ quadraticSubgroup (1 : Matrix n n 𝕜) →
      ∃ h₁ : IsUnit out.1, h₁.unit ∈ quadraticSubgroup (1 : Matrix n n 𝕜)) := by
  intro out; have hsub : ∀ i, IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) •
      B (rightMomentumMap (Y i).1 (Y i).2))) := fun i ↦ by
    rw [smul_smul]; exact isUnit_one_sub_real_smul_of_skewHermitian (hskew i) ((1 / 2) * (h * b i))
  have hadd : ∀ i, IsUnit (1 + (1 / 2 : ℝ) • ((h * b i) •
      B (rightMomentumMap (Y i).1 (Y i).2))) := fun i ↦ by
    rw [smul_smul]; exact isUnit_one_add_real_smul_of_skewHermitian (hskew i) ((1 / 2) * (h * b i))
  have hsim := (rightSDIRK_isRightStaggeredCayleyStep hY).isSimilarTo_last hsub hadd
  simp only [ButcherTableau.symplecticDIRKInterm_last, ButcherTableau.symplecticDIRKInterm_zero]
    at hsim
  refine ⟨hsim, fun hu₀ hg₀ ↦ (rightSDIRK_mem_quadraticSubgroup hY hu₀ hg₀ (fun i ↦ ?_)
    hsub hadd).2⟩
  rw [mem_quadraticLieSubalgebra, Matrix.one_mul, Matrix.mul_one, conjTranspose_conjTranspose,
    hskew i, neg_add_cancel]
end RightSDIRK

section RightVariational
attribute [local instance 1050] Matrix.frobeniusTopologicalSpace

/-- Discrete right-invariant SDIRK action for a Frobenius self-adjoint operator `M`. -/
noncomputable def rightDiscreteSDIRKAction {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜] {N s : ℕ}
    (b : Fin s → ℝ) (M : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜) (h : ℝ)
    (ξ : Fin N → Fin s → Matrix n n 𝕜) : ℝ :=
  ∑ m : Fin N, ∑ i : Fin s, (h * b i) * ((1 / 2 : ℝ) * inner ℝ (M (ξ m i)) (ξ m i))

/-- Definitional unfolding of `rightDiscreteSDIRKAction`. -/
theorem rightDiscreteSDIRKAction_def {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜] {N s : ℕ}
    (b : Fin s → ℝ) (M : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜) (h : ℝ)
    (ξ : Fin N → Fin s → Matrix n n 𝕜) : rightDiscreteSDIRKAction b M h ξ =
      ∑ m : Fin N, ∑ i : Fin s, (h * b i) * ((1 / 2 : ℝ) * inner ℝ (M (ξ m i)) (ξ m i)) := by rfl
variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- Derivative of induced algebra steps across a single-node right-invariant Cayley perturbation. -/
theorem twoStep_right_scaledCayley_variation
    {g₀ g₁ g₂ ξ₀ ξ₁ : Matrix n n 𝕜} {h₀ h₁ : ℝ} (hh₀ : h₀ ≠ 0) (hh₁ : h₁ ≠ 0) (hu₀ : IsUnit g₀)
    (hsub₀ : IsUnit (1 - (1 / 2 : ℝ) • (h₀ • ξ₀))) (hadd₀ : IsUnit (1 + (1 / 2 : ℝ) • (h₀ • ξ₀)))
    (hsub₁ : IsUnit (1 - (1 / 2 : ℝ) • (h₁ • ξ₁))) (hadd₁ : IsUnit (1 + (1 / 2 : ℝ) • (h₁ • ξ₁)))
    (hg₁ : g₁ = scaledCayley (h₀ • ξ₀) * g₀) (hg₂ : g₂ = scaledCayley (h₁ • ξ₁) * g₁)
    {g₁_var : ℝ → Matrix n n 𝕜} {δg₁ : Matrix n n 𝕜}
    (hg₁_0 : g₁_var 0 = g₁) (hg₁_deriv : HasDerivAt g₁_var δg₁ 0) :
    let ξ₀_var : ℝ → Matrix n n 𝕜 := fun ε ↦ h₀⁻¹ • scaledCayleyInv (g₁_var ε * g₀⁻¹)
    let ξ₁_var : ℝ → Matrix n n 𝕜 := fun ε ↦ h₁⁻¹ • scaledCayleyInv (g₂ * (g₁_var ε)⁻¹)
    (∀ᶠ ε in 𝓝 (0 : ℝ),
      g₁_var ε = scaledCayley (h₀ • ξ₀_var ε) * g₀ ∧ g₂ = scaledCayley (h₁ • ξ₁_var ε) * g₁_var ε) ∧
    ξ₀_var 0 = ξ₀ ∧ ξ₁_var 0 = ξ₁ ∧
    HasDerivAt ξ₀_var (h₀⁻¹ • dScaledCayleyInv (h₀ • ξ₀) (δg₁ * g₁⁻¹)) 0 ∧
    HasDerivAt ξ₁_var (h₁⁻¹ • (-dScaledCayleyInv (-h₁ • ξ₁) (δg₁ * g₁⁻¹))) 0 := by
  intro ξ₀_var ξ₁_var; have hd₀ := (Matrix.isUnit_iff_isUnit_det _).mp hu₀
  have hu₁ : IsUnit g₁ := hg₁ ▸ (isUnit_scaledCayley hsub₀ hadd₀).mul hu₀
  have hq₀ : g₁_var 0 * g₀⁻¹ = scaledCayley (h₀ • ξ₀) := by
    rw [hg₁_0, hg₁, Matrix.mul_assoc, mul_nonsing_inv _ hd₀, Matrix.mul_one]
  have hq₁ : g₂ * (g₁_var 0)⁻¹ = scaledCayley (h₁ • ξ₁) := by
    rw [hg₁_0, hg₂, Matrix.mul_assoc, mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu₁),
      Matrix.mul_one]
  have hq₀_u : IsUnit (1 + g₁_var 0 * g₀⁻¹) := hq₀.symm ▸ isUnit_one_add_scaledCayley hsub₀
  have hq₁_u : IsUnit (1 + g₂ * (g₁_var 0)⁻¹) := hq₁.symm ▸ isUnit_one_add_scaledCayley hsub₁
  have det_ev : ∀ {f : ℝ → Matrix n n 𝕜}, ContinuousAt f 0 → IsUnit (f 0) →
      ∀ᶠ ε in 𝓝 (0 : ℝ), IsUnit (f ε) := fun hf hu ↦
    ((continuous_id.matrix_det.continuousAt.comp hf).eventually_ne
      ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero).mono fun _ h ↦
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  have hev_g1 : ∀ᶠ ε in 𝓝 (0 : ℝ), IsUnit (g₁_var ε) := det_ev hg₁_deriv.continuousAt (hg₁_0 ▸ hu₁)
  have hev_q0 : ∀ᶠ ε in 𝓝 (0 : ℝ), IsUnit (1 + g₁_var ε * g₀⁻¹) :=
    det_ev (continuousAt_const.add (hg₁_deriv.continuousAt.mul continuousAt_const)) hq₀_u
  have hev_q1 : ∀ᶠ ε in 𝓝 (0 : ℝ), IsUnit (1 + g₂ * (g₁_var ε)⁻¹) :=
    det_ev (continuousAt_const.add (continuousAt_const.mul
      (hasDerivAt_inv_apply hg₁_deriv (hg₁_0 ▸ hu₁)).continuousAt)) hq₁_u
  have hev_rel : ∀ᶠ ε in 𝓝 (0 : ℝ), g₁_var ε = scaledCayley (h₀ • ξ₀_var ε) * g₀ ∧
      g₂ = scaledCayley (h₁ • ξ₁_var ε) * g₁_var ε := by
    filter_upwards [hev_g1, hev_q0, hev_q1] with ε hε_u hε_q0 hε_q1
    exact ⟨by dsimp only [ξ₀_var]; rw [smul_smul, mul_inv_cancel₀ hh₀, one_smul,
        scaledCayley_scaledCayleyInv hε_q0, Matrix.mul_assoc, nonsing_inv_mul _ hd₀,
        Matrix.mul_one], by dsimp only [ξ₁_var]; rw [smul_smul, mul_inv_cancel₀ hh₁, one_smul,
        scaledCayley_scaledCayleyInv hε_q1, Matrix.mul_assoc,
        nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hε_u), Matrix.mul_one]⟩
  have hξ₀_0 : ξ₀_var 0 = ξ₀ := by
    dsimp only [ξ₀_var]; rw [hq₀, scaledCayleyInv_scaledCayley hsub₀, smul_smul,
      inv_mul_cancel₀ hh₀, one_smul]
  have hξ₁_0 : ξ₁_var 0 = ξ₁ := by
    dsimp only [ξ₁_var]; rw [hq₁, scaledCayleyInv_scaledCayley hsub₁, smul_smul,
      inv_mul_cancel₀ hh₁, one_smul]
  have hξ₀_diff : DifferentiableAt ℝ ξ₀_var 0 :=
    ((differentiableAt_scaledCayleyInv hq₀_u).comp (g := scaledCayleyInv)
      (f := fun ε ↦ g₁_var ε * g₀⁻¹) (0 : ℝ)
      (hg₁_deriv.differentiableAt.mul_const g₀⁻¹)).const_smul h₀⁻¹
  have hξ₁_diff : DifferentiableAt ℝ ξ₁_var 0 :=
    ((differentiableAt_scaledCayleyInv hq₁_u).comp (g := scaledCayleyInv)
      (f := fun ε ↦ g₂ * (g₁_var ε)⁻¹) (0 : ℝ)
      ((hasDerivAt_inv_apply hg₁_deriv (hg₁_0 ▸ hu₁)).differentiableAt.const_mul
        g₂)).const_smul h₁⁻¹
  have hvar0 := right_retraction_variation_eq (dτInv_pos := dScaledCayleyInvCLM (h₀ • ξ₀_var 0))
    (dτInv_neg := dScaledCayleyInvCLM (-(h₀ • ξ₀_var 0))) hh₀ (hasDerivAt_const 0 g₀) hg₁_deriv
    hξ₀_diff.hasDerivAt hu₀ (by simpa [hξ₀_0] using isUnit_scaledCayley hsub₀ hadd₀)
    (hev_rel.mono fun _ h ↦ h.1)
    (by rw [hξ₀_0]; exact hasFDerivAt_scaledCayley_rightTriv hsub₀ hadd₀)
    (fun v ↦ by simpa [hξ₀_0] using dScaledCayleyInv_dScaledCayley hsub₀ hadd₀ v)
    (fun w ↦ by simpa [hξ₀_0] using dScaledCayleyInv_conj_scaledCayley hsub₀ hadd₀ w)
  have hvar1 := right_retraction_variation_eq (dτInv_pos := dScaledCayleyInvCLM (h₁ • ξ₁_var 0))
    (dτInv_neg := dScaledCayleyInvCLM (-(h₁ • ξ₁_var 0))) hh₁ hg₁_deriv (hasDerivAt_const 0 g₂)
    hξ₁_diff.hasDerivAt (hg₁_0 ▸ hu₁) (by simpa [hξ₁_0] using isUnit_scaledCayley hsub₁ hadd₁)
    (hev_rel.mono fun _ h ↦ h.2)
    (by rw [hξ₁_0]; exact hasFDerivAt_scaledCayley_rightTriv hsub₁ hadd₁)
    (fun v ↦ by simpa [hξ₁_0] using dScaledCayleyInv_dScaledCayley hsub₁ hadd₁ v)
    (fun w ↦ by simpa [hξ₁_0] using dScaledCayleyInv_conj_scaledCayley hsub₁ hadd₁ w)
  rw [hg₁_0, hξ₀_0, Matrix.zero_mul, map_zero, sub_zero, dScaledCayleyInvCLM_apply] at hvar0
  rw [hg₁_0, hξ₁_0, Matrix.zero_mul, map_zero, zero_sub, dScaledCayleyInvCLM_apply,
    ← neg_smul] at hvar1
  exact ⟨hev_rel, hξ₀_0, hξ₁_0, hvar0 ▸ hξ₀_diff.hasDerivAt, hvar1 ▸ hξ₁_diff.hasDerivAt⟩
private lemma frobeniusProj_eq_of_forall_inner_sub_eq_zero
    (g_alg : LieSubalgebra ℝ (Matrix n n 𝕜)) {A C : Matrix n n 𝕜}
    (horth : ∀ η ∈ g_alg, inner ℝ η (C - A) = 0) :
    frobeniusProj g_alg A = frobeniusProj g_alg C := by
  have hproj0 : frobeniusProj g_alg (C - A) = 0 := (frobeniusProj_eq_iff g_alg).mpr
    ⟨g_alg.zero_mem, fun η hη ↦ by rw [zero_sub, inner_neg_right, horth η hη, neg_zero]⟩
  rw [sub_eq_add_neg, frobeniusProj_add, ← neg_one_smul ℝ A, frobeniusProj_smul, neg_one_smul,
    ← sub_eq_add_neg] at hproj0; exact (sub_eq_zero.mp hproj0).symm
private lemma hasDerivAt_scaledCayley_smul_mul (η g_mid : Matrix n n 𝕜) :
    HasDerivAt (fun ε : ℝ ↦ scaledCayley (ε • η) * g_mid) (η * g_mid) 0 := by
  have hsmul : HasDerivAt (fun ε : ℝ ↦ ε • η) η 0 := by
    simpa [one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const η
  have h0 : HasFDerivAt (scaledCayley : Matrix n n 𝕜 → Matrix n n 𝕜)
      (ContinuousLinearMap.id ℝ (Matrix n n 𝕜)) ((0 : ℝ) • η) := by
    rw [zero_smul]; exact hasFDerivAt_scaledCayley_zero
  simpa [scaledCayley_zero] using (h0.comp_hasDerivAt (0 : ℝ) hsmul).mul_const g_mid
private lemma twoStage_stationarity_implies_proj_eq (g_alg : LieSubalgebra ℝ (Matrix n n 𝕜))
    (M : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜) (hM : ∀ X Y, inner ℝ (M X) Y = inner ℝ X (M Y))
    {g₀ g₁ g₂ ξ₀ ξ₁ : Matrix n n 𝕜} {h₀ h₁ : ℝ} (hh₀ : h₀ ≠ 0) (hh₁ : h₁ ≠ 0) (hu₀ : IsUnit g₀)
    (hsub₀ : IsUnit (1 - (1 / 2 : ℝ) • (h₀ • ξ₀))) (hadd₀ : IsUnit (1 + (1 / 2 : ℝ) • (h₀ • ξ₀)))
    (hsub₁ : IsUnit (1 - (1 / 2 : ℝ) • (h₁ • ξ₁))) (hadd₁ : IsUnit (1 + (1 / 2 : ℝ) • (h₁ • ξ₁)))
    (hg₁ : g₁ = scaledCayley (h₀ • ξ₀) * g₀) (hg₂ : g₂ = scaledCayley (h₁ • ξ₁) * g₁)
    (hstat : ∀ η ∈ g_alg, HasDerivAt (fun ε : ℝ ↦
      h₀ * ((1 / 2 : ℝ) * inner ℝ (M (h₀⁻¹ • scaledCayleyInv ((scaledCayley (ε • η) * g₁) * g₀⁻¹)))
        (h₀⁻¹ • scaledCayleyInv ((scaledCayley (ε • η) * g₁) * g₀⁻¹))) +
      h₁ * ((1 / 2 : ℝ) * inner ℝ (M (h₁⁻¹ • scaledCayleyInv (g₂ * (scaledCayley (ε • η) * g₁)⁻¹)))
        (h₁⁻¹ • scaledCayleyInv (g₂ * (scaledCayley (ε • η) * g₁)⁻¹)))) 0 0) :
    frobeniusProj g_alg (dScaledCayleyInv (-h₁ • ξ₁ᴴ) (M ξ₁)) =
      frobeniusProj g_alg (dScaledCayleyInv (h₀ • ξ₀ᴴ) (M ξ₀)) := by
  have hu₁ : IsUnit g₁ := hg₁ ▸ (isUnit_scaledCayley hsub₀ hadd₀).mul hu₀
  refine frobeniusProj_eq_of_forall_inner_sub_eq_zero g_alg fun η hη ↦ ?_
  obtain ⟨_, hξ₀_0, hξ₁_0, hξ₀_d, hξ₁_d⟩ := twoStep_right_scaledCayley_variation
    hh₀ hh₁ hu₀ hsub₀ hadd₀ hsub₁ hadd₁ hg₁ hg₂
    (by rw [zero_smul, scaledCayley_zero, Matrix.one_mul]) (hasDerivAt_scaledCayley_smul_mul η g₁)
  dsimp only at hξ₀_0 hξ₁_0
  rw [Matrix.mul_assoc, mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu₁),
    Matrix.mul_one] at hξ₀_d hξ₁_d
  have hd_quad₀ := (((hasFDerivAt_quadraticForm M hM _).comp_hasDerivAt (0 : ℝ) hξ₀_d).const_mul
    h₀).congr_deriv (show h₀ * _ = inner ℝ η (dScaledCayleyInv (h₀ • ξ₀ᴴ) (M ξ₀)) by
      rw [hξ₀_0, frobeniusRealDualCLM_apply, frobInnerSmulRight, ← mul_assoc, mul_inv_cancel₀ hh₀,
        one_mul, real_inner_comm, frobeniusRealInner_dScaledCayleyInv_left,
        conjTranspose_real_smul_ri])
  have hd_quad₁ := (((hasFDerivAt_quadraticForm M hM _).comp_hasDerivAt (0 : ℝ) hξ₁_d).const_mul
    h₁).congr_deriv (show h₁ * _ = -inner ℝ η (dScaledCayleyInv (-h₁ • ξ₁ᴴ) (M ξ₁)) by
      rw [hξ₁_0, frobeniusRealDualCLM_apply, frobInnerSmulRight, ← mul_assoc, mul_inv_cancel₀ hh₁,
        one_mul, inner_neg_right, real_inner_comm, frobeniusRealInner_dScaledCayleyInv_left,
        neg_smul, conjTranspose_neg, conjTranspose_real_smul_ri, neg_smul])
  have hzero := (hstat η hη).unique (hd_quad₀.add hd_quad₁); rw [inner_sub_right]; linarith
private lemma hasDerivAt_two_active_of_doubleSum {N s : ℕ}
    {term : ℝ → Fin N → Fin s → ℝ} {p₁ p₂ : Fin N × Fin s} (hp : p₁ ≠ p₂)
    (hconst : ∀ x : Fin N × Fin s, x ≠ p₁ → x ≠ p₂ → ∀ ε : ℝ, term ε x.1 x.2 = term 0 x.1 x.2)
    (htot : HasDerivAt (fun ε : ℝ ↦ ∑ m : Fin N, ∑ j : Fin s, term ε m j) 0 0) :
    HasDerivAt (fun ε : ℝ ↦ term ε p₁.1 p₁.2 + term ε p₂.1 p₂.2) 0 0 := by
  let S : Finset (Fin N × Fin s) := (Finset.univ.erase p₁).erase p₂
  have hsplit : (fun ε : ℝ ↦ ∑ m : Fin N, ∑ j : Fin s, term ε m j) =
      fun ε : ℝ ↦ (term ε p₁.1 p₁.2 + term ε p₂.1 p₂.2) + ∑ x ∈ S, term 0 x.1 x.2 := by
    ext ε; rw [← Fintype.sum_prod_type (fun x : Fin N × Fin s ↦ term ε x.1 x.2),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ p₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hp.symm, Finset.mem_univ p₂⟩), ← add_assoc]
    exact congrArg _ (Finset.sum_congr rfl fun x hx ↦ by
      simp only [S, Finset.mem_erase] at hx; exact hconst x hx.2.1 hx.1 ε)
  rw [hsplit] at htot
  exact ((htot.sub (hasDerivAt_const (0 : ℝ) (∑ x ∈ S, term 0 x.1 x.2))).congr_deriv
    (sub_zero 0)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ by
      simp only [Pi.sub_apply, add_sub_cancel_right])
/-- Discrete summation-by-parts identity for `(K + 1)`-step right-invariant Cayley variations. -/
theorem right_summation_by_parts_of_isFixedEndpointVariation {K : ℕ}
    (M : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜) (h_step : Fin (K + 1) → ℝ)
    (ξ : Fin (K + 1) → Matrix n n 𝕜) {η : Fin (K + 2) → Matrix n n 𝕜}
    (hfix : VariationalIntegrator.IsFixedEndpointVariation η) :
    (∑ j : Fin (K + 1), inner ℝ (M (ξ j)) (dScaledCayleyInv (h_step j • ξ j) (η j.succ) -
        dScaledCayleyInv (-(h_step j) • ξ j) (η j.castSucc))) =
    ∑ i : Fin K, inner ℝ (η i.castSucc.succ)
      (dScaledCayleyInv (h_step i.castSucc • (ξ i.castSucc)ᴴ) (M (ξ i.castSucc)) -
        dScaledCayleyInv (-(h_step i.succ) • (ξ i.succ)ᴴ) (M (ξ i.succ))) := by
  obtain ⟨h0, hlast⟩ := VariationalIntegrator.isFixedEndpointVariation_iff.mp hfix
  have hterm : ∀ j : Fin (K + 1), inner ℝ (M (ξ j)) (dScaledCayleyInv (h_step j • ξ j) (η j.succ) -
        dScaledCayleyInv (-(h_step j) • ξ j) (η j.castSucc)) =
      inner ℝ (η j.succ) (dScaledCayleyInv (h_step j • (ξ j)ᴴ) (M (ξ j))) -
      inner ℝ (η j.castSucc) (dScaledCayleyInv (-(h_step j) • (ξ j)ᴴ) (M (ξ j))) := fun j ↦ by
    rw [inner_sub_right]; congr 1
    · rw [real_inner_comm, frobeniusRealInner_dScaledCayleyInv_left, conjTranspose_real_smul_ri]
    · rw [real_inner_comm, frobeniusRealInner_dScaledCayleyInv_left, neg_smul,
        conjTranspose_neg, conjTranspose_real_smul_ri, neg_smul]
  simp_rw [hterm, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.succ_last, hlast, Fin.castSucc_zero, h0,
    inner_zero_left, inner_zero_left, add_zero, zero_add, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc, inner_sub_right]
section SDIRKTrajectory
variable {N s : ℕ} (g_alg : LieSubalgebra ℝ (Matrix n n 𝕜))
  (M : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜) {b : Fin s → ℝ} {h : ℝ}
  {g : Fin N → Fin (s + 1) → Matrix n n 𝕜} {ξ : Fin N → Fin s → Matrix n n 𝕜}
private lemma isUnit_right_traj (hu : ∀ m, IsUnit (g m 0))
    (hsub : ∀ m i, IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) • ξ m i)))
    (hadd : ∀ m i, IsUnit (1 + (1 / 2 : ℝ) • ((h * b i) • ξ m i)))
    (hg_upd : ∀ m i, g m i.succ = scaledCayley ((h * b i) • ξ m i) * g m i.castSucc)
    (m : Fin N) (k : Fin (s + 1)) : IsUnit (g m k) := Fin.induction (hu m)
  (fun i hi ↦ hg_upd m i ▸ (isUnit_scaledCayley (hsub m i) (hadd m i)).mul hi) k
/-- Within-step right-invariant discrete Euler--Poincar\'e equation. -/
theorem right_variational_withinStep_eulerPoincare
    (hM : ∀ X Y, inner ℝ (M X) Y = inner ℝ X (M Y)) (hh : h ≠ 0) (hb : ∀ j, b j ≠ 0)
    (hu : ∀ m, IsUnit (g m 0)) (hsub : ∀ m j, IsUnit (1 - (1 / 2 : ℝ) • ((h * b j) • ξ m j)))
    (hadd : ∀ m j, IsUnit (1 + (1 / 2 : ℝ) • ((h * b j) • ξ m j)))
    (hg_upd : ∀ m j, g m j.succ = scaledCayley ((h * b j) • ξ m j) * g m j.castSucc)
    (m : Fin N) (i : Fin s) (hi : i.1 + 1 < s) (hstat : ∀ η ∈ g_alg,
      let g_var : ℝ → Fin N → Fin (s + 1) → Matrix n n 𝕜 := fun ε m' k ↦
        if m' = m ∧ k = i.succ then scaledCayley (ε • η) * g m i.succ else g m' k
      HasDerivAt (fun ε ↦ rightDiscreteSDIRKAction b M h
        (fun m' j ↦ (h * b j)⁻¹ • scaledCayleyInv (g_var ε m' j.succ * (g_var ε m' j.castSucc)⁻¹)))
        0 0) :
    frobeniusProj g_alg (dScaledCayleyInv (-(h * b ⟨i.1 + 1, hi⟩) • (ξ m ⟨i.1 + 1, hi⟩)ᴴ)
      (M (ξ m ⟨i.1 + 1, hi⟩))) =
    frobeniusProj g_alg (dScaledCayleyInv ((h * b i) • (ξ m i)ᴴ) (M (ξ m i))) := by
  set i_next : Fin s := ⟨i.1 + 1, hi⟩; have hcast_next : i_next.castSucc = i.succ := by ext; rfl
  have hp_ne : (m, i) ≠ (m, i_next) := fun hEq ↦
    absurd (congrArg (Fin.val ∘ Prod.snd) hEq) (by simp [i_next])
  have h_not_s : ∀ m' (j : Fin s), (m', j) ≠ (m, i) → ¬ (m' = m ∧ j.succ = i.succ) :=
    fun _ j hj ⟨rfl, hjs⟩ ↦ hj (Prod.ext rfl (Fin.succ_injective _ hjs))
  have h_not_c : ∀ m' (j : Fin s), (m', j) ≠ (m, i_next) → ¬ (m' = m ∧ j.castSucc = i.succ) :=
    fun _ _ hj ⟨rfl, hjc⟩ ↦ hj (Prod.ext rfl
      (by ext; simpa [i_next, Fin.val_succ] using congrArg Fin.val hjc))
  refine twoStage_stationarity_implies_proj_eq g_alg M hM
    (g₀ := g m i.castSucc) (g₁ := g m i.succ) (g₂ := g m i_next.succ)
    (mul_ne_zero hh (hb i)) (mul_ne_zero hh (hb i_next))
    (isUnit_right_traj hu hsub hadd hg_upd m i.castSucc) (hsub m i) (hadd m i) (hsub m i_next)
    (hadd m i_next) (hg_upd m i) (by rw [← hcast_next]; exact hg_upd m i_next) fun η hη ↦ ?_
  set g_var : ℝ → Fin N → Fin (s + 1) → Matrix n n 𝕜 := fun ε m' k ↦
    if m' = m ∧ k = i.succ then scaledCayley (ε • η) * g m i.succ else g m' k
  have htot : HasDerivAt (fun ε : ℝ ↦ ∑ m' : Fin N, ∑ j : Fin s, (h * b j) * ((1 / 2 : ℝ) * inner ℝ
      (M ((h * b j)⁻¹ • scaledCayleyInv (g_var ε m' j.succ * (g_var ε m' j.castSucc)⁻¹)))
      ((h * b j)⁻¹ • scaledCayleyInv (g_var ε m' j.succ * (g_var ε m' j.castSucc)⁻¹)))) 0 0 :=
    hstat η hη
  have htwo := hasDerivAt_two_active_of_doubleSum hp_ne (fun ⟨m', j⟩ h1 h2 ε ↦ by
    simp only [g_var, ite_eq_right_iff.mpr fun h ↦ (h_not_s m' j h1 h).elim,
      ite_eq_right_iff.mpr fun h ↦ (h_not_c m' j h2 h).elim]) htot
  exact htwo.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ by
    simp only [g_var, hcast_next, and_self, ite_true,
      ite_eq_right_iff.mpr fun h ↦ (h_not_c m i hp_ne h).elim,
      ite_eq_right_iff.mpr fun h ↦ (h_not_s m i_next hp_ne.symm h).elim])
/-- Cross-step right-invariant discrete Euler--Poincar\'e equation across macro-steps. -/
theorem right_variational_crossStep_eulerPoincare
    (hM : ∀ X Y, inner ℝ (M X) Y = inner ℝ X (M Y)) (hh : h ≠ 0) (hb : ∀ j, b j ≠ 0) (hs : 0 < s)
    (hu : ∀ m', IsUnit (g m' 0))
    (hg_cont : ∀ (m' : Fin N) (hm' : m'.1 + 1 < N), g ⟨m'.1 + 1, hm'⟩ 0 = g m' (Fin.last s))
    (hsub : ∀ m' j, IsUnit (1 - (1 / 2 : ℝ) • ((h * b j) • ξ m' j)))
    (hadd : ∀ m' j, IsUnit (1 + (1 / 2 : ℝ) • ((h * b j) • ξ m' j)))
    (hg_upd : ∀ m' j, g m' j.succ = scaledCayley ((h * b j) • ξ m' j) * g m' j.castSucc)
    (m : Fin N) (hm : m.1 + 1 < N) (hstat : ∀ η ∈ g_alg,
      let g_var : ℝ → Fin N → Fin (s + 1) → Matrix n n 𝕜 := fun ε m' k ↦
        if (m' = m ∧ k = Fin.last s) ∨ (m' = ⟨m.1 + 1, hm⟩ ∧ k = 0) then
          scaledCayley (ε • η) * g m (Fin.last s) else g m' k
      HasDerivAt (fun ε ↦ rightDiscreteSDIRKAction b M h
        (fun m' j ↦ (h * b j)⁻¹ • scaledCayleyInv (g_var ε m' j.succ * (g_var ε m' j.castSucc)⁻¹)))
        0 0) :
    frobeniusProj g_alg (dScaledCayleyInv (-(h * b ⟨0, hs⟩) • (ξ ⟨m.1 + 1, hm⟩ ⟨0, hs⟩)ᴴ)
      (M (ξ ⟨m.1 + 1, hm⟩ ⟨0, hs⟩))) =
    frobeniusProj g_alg (dScaledCayleyInv ((h * b ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩) •
      (ξ m ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩)ᴴ)
      (M (ξ m ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩))) := by
  set m_next : Fin N := ⟨m.1 + 1, hm⟩
  set i_last : Fin s := ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩; set i_zero : Fin s := ⟨0, hs⟩
  have hm_ne : m ≠ m_next := fun heq ↦ absurd (congrArg Fin.val heq) (by simp [m_next])
  have hp_ne : (m, i_last) ≠ (m_next, i_zero) := fun hEq ↦ hm_ne (congrArg Prod.fst hEq)
  have hsucc_last : i_last.succ = Fin.last s := by ext; simp [i_last]; omega
  have hcast_zero : i_zero.castSucc = 0 := by ext; rfl
  have h_not_s : ∀ m' (j : Fin s), (m', j) ≠ (m, i_last) →
      ¬ ((m' = m ∧ j.succ = Fin.last s) ∨ (m' = m_next ∧ j.succ = 0)) := by
    rintro _ j hj (⟨rfl, hjs⟩ | ⟨_, hjs⟩)
    · exact hj (Prod.ext rfl (by ext; have := congrArg Fin.val hjs; simp [i_last] at this ⊢; omega))
    · exact Fin.succ_ne_zero j hjs
  have h_not_c : ∀ m' (j : Fin s), (m', j) ≠ (m_next, i_zero) →
      ¬ ((m' = m ∧ j.castSucc = Fin.last s) ∨ (m' = m_next ∧ j.castSucc = 0)) := by
    rintro _ j hj (⟨_, hjc⟩ | ⟨rfl, hjc⟩)
    · exact absurd (congrArg Fin.val hjc) (ne_of_lt j.isLt)
    · exact hj (Prod.ext rfl (by ext; simpa [i_zero] using congrArg Fin.val hjc))
  refine twoStage_stationarity_implies_proj_eq g_alg M hM
    (g₀ := g m i_last.castSucc) (g₁ := g m (Fin.last s)) (g₂ := g m_next i_zero.succ)
    (mul_ne_zero hh (hb i_last)) (mul_ne_zero hh (hb i_zero))
    (isUnit_right_traj hu hsub hadd hg_upd m i_last.castSucc) (hsub m i_last) (hadd m i_last)
    (hsub m_next i_zero) (hadd m_next i_zero) (by rw [← hsucc_last]; exact hg_upd m i_last)
    (by rw [← hg_cont m hm, ← hcast_zero]; exact hg_upd m_next i_zero) fun η hη ↦ ?_
  set g_var : ℝ → Fin N → Fin (s + 1) → Matrix n n 𝕜 := fun ε m' k ↦
    if (m' = m ∧ k = Fin.last s) ∨ (m' = m_next ∧ k = 0) then
      scaledCayley (ε • η) * g m (Fin.last s) else g m' k
  have htot : HasDerivAt (fun ε : ℝ ↦ ∑ m' : Fin N, ∑ j : Fin s, (h * b j) * ((1 / 2 : ℝ) * inner ℝ
      (M ((h * b j)⁻¹ • scaledCayleyInv (g_var ε m' j.succ * (g_var ε m' j.castSucc)⁻¹)))
      ((h * b j)⁻¹ • scaledCayleyInv (g_var ε m' j.succ * (g_var ε m' j.castSucc)⁻¹)))) 0 0 :=
    hstat η hη
  have htwo := hasDerivAt_two_active_of_doubleSum hp_ne (fun ⟨m', j⟩ h1 h2 ε ↦ by
    simp only [g_var, ite_eq_right_iff.mpr fun h ↦ (h_not_s m' j h1 h).elim,
      ite_eq_right_iff.mpr fun h ↦ (h_not_c m' j h2 h).elim]) htot
  exact htwo.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ by
    simp only [g_var, hsucc_last, hcast_zero, and_self, true_or, or_true, ite_true,
      ite_eq_right_iff.mpr fun h ↦ (h_not_c m i_last hp_ne h).elim,
      ite_eq_right_iff.mpr fun h ↦ (h_not_s m_next i_zero hp_ne.symm h).elim])
end SDIRKTrajectory
/-- Equivalence between `IsRightStaggeredCayleyStep` and discrete Euler--Poincar\'e equations. -/
theorem isRightStaggeredCayleyStep_iff_eulerPoincare {s : ℕ} (hs : 0 < s)
    (b : Fin s → ℝ) (B : Matrix n n 𝕜 → Matrix n n 𝕜) (h : ℝ)
    (μ_r : Fin (s + 1) → Matrix n n 𝕜) (μ_c : Fin s → Matrix n n 𝕜) :
    IsRightStaggeredCayleyStep b B h μ_r μ_c ↔
      μ_r 0 = dScaledCayleyInv (-(h * b ⟨0, hs⟩) • B (μ_c ⟨0, hs⟩)) (μ_c ⟨0, hs⟩) ∧
      μ_r (Fin.last s) = dScaledCayleyInv ((h * b ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩) •
        B (μ_c ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩)) (μ_c ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩) ∧
      (∀ (i : Fin s) (hi : i.1 + 1 < s),
        dScaledCayleyInv (-(h * b ⟨i.1 + 1, hi⟩) • B (μ_c ⟨i.1 + 1, hi⟩)) (μ_c ⟨i.1 + 1, hi⟩) =
          dScaledCayleyInv ((h * b i) • B (μ_c i)) (μ_c i)) ∧
      (∀ (i : Fin s), μ_r i.succ = dScaledCayleyInv ((h * b i) • B (μ_c i)) (μ_c i)) := by
  refine ⟨fun hst ↦ ⟨by simpa using (hst ⟨0, hs⟩).1, ?_, ?_, fun i ↦ (hst i).2⟩,
    fun ⟨h0, _, hep, hsucc⟩ i ↦ ⟨?_, hsucc i⟩⟩
  · rw [← show (⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ : Fin s).succ = Fin.last s by ext; simp; omega]
    exact (hst _).2
  · intro i hi; rw [← (hst ⟨i.1 + 1, hi⟩).1,
      show (⟨i.1 + 1, hi⟩ : Fin s).castSucc = i.succ by ext; rfl, (hst i).2]
  · obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    refine Fin.cases (by simpa using h0) (fun k ↦ ?_) i
    rw [Fin.castSucc_succ, hsucc k.castSucc]; exact (hep k.castSucc k.succ.isLt).symm
/-- Full-step right-invariant coadjoint similarity on `Matrix.quadraticLieSubalgebra J`. -/
theorem right_variational_coadjoint_similarity {J : Matrix n n 𝕜} {s : ℕ} (hs : 0 < s)
    {b : Fin s → ℝ} {B : Matrix n n 𝕜 → Matrix n n 𝕜} {h : ℝ}
    {g_step : Fin (s + 1) → Matrix n n 𝕜} {ξ_step μ_c : Fin s → Matrix n n 𝕜}
    (hg_upd : ∀ i, g_step i.succ = scaledCayley ((h * b i) • ξ_step i) * g_step i.castSucc)
    (hB_rel : ∀ i, (ξ_step i)ᴴ = B (μ_c i)) (hB_mem : ∀ i, B (μ_c i) ∈ quadraticLieSubalgebra J)
    (hμ_mem : ∀ i, μ_c i ∈ quadraticLieSubalgebra J)
    (hsub : ∀ i, IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) • B (μ_c i))))
    (hadd : ∀ i, IsUnit (1 + (1 / 2 : ℝ) • ((h * b i) • B (μ_c i))))
    (hep : ∀ (i : Fin s) (hi : i.1 + 1 < s), frobeniusProj (quadraticLieSubalgebra J)
        (dScaledCayleyInv (-(h * b ⟨i.1 + 1, hi⟩) • (ξ_step ⟨i.1 + 1, hi⟩)ᴴ) (μ_c ⟨i.1 + 1, hi⟩)) =
      frobeniusProj (quadraticLieSubalgebra J)
        (dScaledCayleyInv ((h * b i) • (ξ_step i)ᴴ) (μ_c i))) :
    let Q := stageProdRev (fun i ↦ scaledCayley ((h * b i) • ξ_step i))
    let μ_r : Fin (s + 1) → Matrix n n 𝕜 := Fin.cases
      (dScaledCayleyInv (-(h * b ⟨0, hs⟩) • B (μ_c ⟨0, hs⟩)) (μ_c ⟨0, hs⟩))
      (fun i ↦ dScaledCayleyInv ((h * b i) • B (μ_c i)) (μ_c i))
    g_step (Fin.last s) = Q * g_step 0 ∧ IsRightStaggeredCayleyStep b B h μ_r μ_c ∧
    μ_r (Fin.last s) = (Qᴴ)⁻¹ * μ_r 0 * Qᴴ ∧ IsSimilarTo (μ_r (Fin.last s)) (μ_r 0) := by
  intro Q μ_r; have hep_unproj : ∀ (i : Fin s) (hi : i.1 + 1 < s),
      dScaledCayleyInv (-(h * b ⟨i.1 + 1, hi⟩) • B (μ_c ⟨i.1 + 1, hi⟩)) (μ_c ⟨i.1 + 1, hi⟩) =
        dScaledCayleyInv ((h * b i) • B (μ_c i)) (μ_c i) := fun i hi ↦ by
    have hp := hep i hi; rwa [hB_rel ⟨i.1 + 1, hi⟩, hB_rel i,
      (frobeniusProj_eq_self_iff _).mpr (dScaledCayleyInv_mem_quadraticLieSubalgebra
        ((quadraticLieSubalgebra J).smul_mem (-(h * b ⟨i.1 + 1, hi⟩)) (hB_mem ⟨i.1 + 1, hi⟩))
        (hμ_mem ⟨i.1 + 1, hi⟩)),
      (frobeniusProj_eq_self_iff _).mpr (dScaledCayleyInv_mem_quadraticLieSubalgebra
        ((quadraticLieSubalgebra J).smul_mem (h * b i) (hB_mem i)) (hμ_mem i))] at hp
  have hst : IsRightStaggeredCayleyStep b B h μ_r μ_c := by
    rw [isRightStaggeredCayleyStep_iff_eulerPoincare hs]
    refine ⟨Fin.cases_zero, ?_, hep_unproj, fun i ↦ Fin.cases_succ i⟩
    rw [← show (⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ : Fin s).succ = Fin.last s by ext; simp; omega]
    exact Fin.cases_succ _
  have hQ_conj : Qᴴ = stageProd (fun i ↦ scaledCayley ((h * b i) • B (μ_c i))) := by
    dsimp only [Q]; rw [stageProdRev_conjTranspose]; exact congrArg stageProd (funext fun i ↦ by
      rw [scaledCayley_conjTranspose, conjTranspose_real_smul_ri, hB_rel i])
  exact ⟨left_rec_last rfl hg_upd, hst, hQ_conj.symm ▸ (hst.last_eq_conj hsub hadd).1,
    hst.isSimilarTo_last hsub hadd⟩
end RightVariational

end Papers.arxiv_2112_13721
end
