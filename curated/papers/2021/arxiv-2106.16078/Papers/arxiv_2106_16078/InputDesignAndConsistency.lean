module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Xing, Benjamin Gravell, Xingkang He,
   Karl Henrik Johansson, Tyler Summers, "Identification of Linear Systems with Multiplicative
   Noise from Multiple Trajectory Data", arXiv:2106.16078 (v1),
   https://arxiv.org/abs/2106.16078. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.StrongLaw
public import Papers.arxiv_2106_16078.PolynomialExcitation
public import Papers.arxiv_2106_16078.RolloutAssumptions

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.Instances.Matrix

/-!
# Input Design Full-Rank Excitation, Asymptotic Consistency, and Joint Non-Vacuity Witness

This module formalizes Section 3.2.1 input-design generic full-row-rank theorems (Proposition 3
`\label{thm:as_Z_fullrank}`, Proposition 4 `\label{thm:as_D_fullrank}`, and Corollary 1
`\label{cor_fullrank}` together with Appendices A–B), Section 3.2.2 and Appendix C strong
consistency of the two-stage MALS estimators as `n_r → ∞` (Theorem 1 `\label{thm:consistency}`),
and a non-degenerate joint stochastic realization certifying `Assumption1` and `Assumption2`
simultaneously (`SigmaA' ≠ 0`, `SigmaB' ≠ 0`) for Yu Xing, Benjamin Gravell, Xingkang He, Karl
Henrik Johansson, and Tyler Summers, *Identification of Linear Systems with Multiplicative Noise
from Multiple Trajectory Data* (`arXiv:2106.16078v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_16078.extendSeq`,
  `Papers.arxiv_2106_16078.nominalDesignZ_extendSeq_eq_stateInputMatrix`,
  `Papers.arxiv_2106_16078.prop3_as_Z_fullrank`: Proposition 3 (`thm:as_Z_fullrank`).
* `Papers.arxiv_2106_16078.designDFromInputMoments`,
  `Papers.arxiv_2106_16078.designDFromInputMoments_eq_nominalDesignD`,
  `Papers.arxiv_2106_16078.prop4_as_D_fullrank`: Proposition 4 (`thm:as_D_fullrank`).
* `Papers.arxiv_2106_16078.cor1_fullrank_tildeX₀`,
  `Papers.arxiv_2106_16078.cor1_fullrank`: Corollary 1 (`cor_fullrank`).
* `Papers.arxiv_2106_16078.rolloutPrefix`,
  `Papers.arxiv_2106_16078.tendsto_pinv_of_isUnit`,
  `Papers.arxiv_2106_16078.thm1_consistency`: Theorem 1 (`thm:consistency`).
* `Papers.arxiv_2106_16078.exists_joint_witness_assumptions12`: joint non-vacuity witness for
  `Assumption1` and `Assumption2` with `SigmaA' ≠ 0` and `SigmaB' ≠ 0`.

## Source correspondence

* Section 3.2.1 & Appendices A–B (`arxiv.tex`, lines 553–585,
  1217–1276): Proposition 3, Proposition 4, and Corollary 1.
* Section 3.2.2 & Appendix C (`arxiv.tex`, lines 633–644,
  1460–1469): Theorem 1.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory
open scoped ENNReal Kronecker Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2106_16078

/-! ### 1. Proposition 3: Generic Full Row Rank of Stage-1 Design Matrix `Z` -/

/-- Zero-extension of a finite-horizon sequence `v : Fin ℓ → α` to `ℕ → α`. -/
def extendSeq {α : Type*} [Zero α] {ℓ : ℕ} (v : Fin ℓ → α) (t : ℕ) : α :=
  if h : t < ℓ then v ⟨t, h⟩ else 0

theorem extendSeq_def {α : Type*} [Zero α] {ℓ : ℕ} (v : Fin ℓ → α) (t : ℕ) :
    extendSeq v t = if h : t < ℓ then v ⟨t, h⟩ else 0 := by rfl

@[simp] theorem extendSeq_of_lt {α : Type*} [Zero α] {ℓ : ℕ} (v : Fin ℓ → α) {t : ℕ} (ht : t < ℓ) :
    extendSeq v t = v ⟨t, ht⟩ := by simp [extendSeq, ht]

@[simp] theorem extendSeq_of_ge {α : Type*} [Zero α] {ℓ : ℕ} (v : Fin ℓ → α) {t : ℕ} (ht : ℓ ≤ t) :
    extendSeq v t = 0 := by simp [extendSeq, not_lt.mpr ht]

@[simp] theorem extendSeq_zero {α : Type*} [Zero α] (ℓ : ℕ) :
    extendSeq (0 : Fin ℓ → α) = 0 := by funext t; by_cases ht : t < ℓ <;> simp [extendSeq_def, ht]

/-- Under zero-extended input means `extendSeq ν`, `nominalDesignZ` equals `stateInputMatrix`. -/
theorem nominalDesignZ_extendSeq_eq_stateInputMatrix {n m ℓ : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (μ₀ : Fin n → ℝ) (ν : Fin ℓ → Fin m → ℝ) :
    nominalDesignZ A B μ₀ (extendSeq ν) ℓ = stateInputMatrix A B μ₀ ℓ ν := by
  ext (i | k) j <;> rw [nominalDesignZ_def]
  · rw [designZ_inl_apply, stateInputMatrix_apply_inl_firstMoment]; rfl
  · rw [designZ_inr_apply, stateInputMatrix_apply_inr, extendSeq_of_lt ν j.rev.isLt]

/-- **Proposition 3 (`\label{thm:as_Z_fullrank}`, `arxiv.tex`, lines 553–558 & Appendix A)**:
if `n + m ≤ ℓ` and `(A, B)` is controllable, then for any fixed `μ₀ : Fin n → ℝ`, `Z` has full row
rank `n + m` and `Z * Zᵀ` is invertible for Lebesgue-almost all `ν : Fin ℓ → Fin m → ℝ`. -/
theorem prop3_as_Z_fullrank {n m ℓ : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (μ₀ : Fin n → ℝ) (hℓ : n + m ≤ ℓ) (hAB : Matrix.IsControllable A B) :
    ∀ᵐ ν : Fin ℓ → Fin m → ℝ ∂volume,
      (nominalDesignZ A B μ₀ (extendSeq ν) ℓ).rank = n + m ∧
        IsUnit (nominalDesignZ A B μ₀ (extendSeq ν) ℓ *
          (nominalDesignZ A B μ₀ (extendSeq ν) ℓ)ᵀ) := by
  have hℓ' : Fintype.card (Fin n) + Fintype.card (Fin m) ≤ ℓ := by simpa using hℓ
  filter_upwards [ae_isUnit_stateInputMatrix_mul_transpose hAB μ₀ hℓ'] with ν ⟨hu, hr⟩
  rw [nominalDesignZ_extendSeq_eq_stateInputMatrix]
  exact ⟨by simpa [Fintype.card_sum] using hr, hu⟩

/-! ### 2. Proposition 4: Generic Full Row Rank of Stage-2 Design Matrix `D` -/

/-- Stage-2 design matrix `D` parameterized by finite-horizon input means `ν : Fin ℓ → Fin m → ℝ`
and vectorized symmetric input-covariance parameters `uCov : Fin ℓ → LowerTriIdx m → ℝ`
(`\bar{U}_t = smat (uCov t)` as in Algorithm 1, line 2 and Proposition 4, line 566). -/
def designDFromInputMoments {n m ℓ : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (tildeSA : Matrix (LowerTriIdx n) (LowerTriIdx n) ℝ)
    (tildeSB : Matrix (LowerTriIdx n) (LowerTriIdx m) ℝ)
    (μ₀ : Fin n → ℝ) (tildeX₀ : LowerTriIdx n → ℝ)
    (ν : Fin ℓ → Fin m → ℝ) (uCov : Fin ℓ → LowerTriIdx m → ℝ) :
    Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ :=
  designD (ℓ := ℓ)
    (reducedSecondMomentTrajectory A B tildeSA tildeSB tildeX₀
      (inputReducedSecondMoment (extendSeq ν) (extendSeq fun t ↦ smat (uCov t)))
      (nominalCrossW A B μ₀ (extendSeq ν)) (nominalCrossW' A B μ₀ (extendSeq ν)))
    (inputReducedSecondMoment (extendSeq ν) (extendSeq fun t ↦ smat (uCov t)))

theorem designDFromInputMoments_def {n m ℓ : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (tildeSA : Matrix (LowerTriIdx n) (LowerTriIdx n) ℝ)
    (tildeSB : Matrix (LowerTriIdx n) (LowerTriIdx m) ℝ)
    (μ₀ : Fin n → ℝ) (tildeX₀ : LowerTriIdx n → ℝ)
    (ν : Fin ℓ → Fin m → ℝ) (uCov : Fin ℓ → LowerTriIdx m → ℝ) :
    designDFromInputMoments A B tildeSA tildeSB μ₀ tildeX₀ ν uCov =
      designD (ℓ := ℓ)
        (reducedSecondMomentTrajectory A B tildeSA tildeSB tildeX₀
          (inputReducedSecondMoment (extendSeq ν) (extendSeq fun t ↦ smat (uCov t)))
          (nominalCrossW A B μ₀ (extendSeq ν)) (nominalCrossW' A B μ₀ (extendSeq ν)))
        (inputReducedSecondMoment (extendSeq ν) (extendSeq fun t ↦ smat (uCov t))) := by rfl

/-- Specialization of `designDFromInputMoments` to `nominalDesignD`. -/
theorem designDFromInputMoments_eq_nominalDesignD {n m ℓ : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ)
    (μ₀ : Fin n → ℝ) (X₀ : Matrix (Fin n) (Fin n) ℝ)
    (ν : Fin ℓ → Fin m → ℝ) (uCov : Fin ℓ → LowerTriIdx m → ℝ) :
    designDFromInputMoments A B (tildeSigmaA' SigmaA') (tildeSigmaB' SigmaB')
      μ₀ (P1 n *ᵥ vect X₀) ν uCov =
      nominalDesignD A B SigmaA' SigmaB' μ₀ X₀
        (extendSeq ν) (extendSeq fun t ↦ smat (uCov t)) ℓ := by
  rw [designDFromInputMoments_def, nominalDesignD_def, nominalRedSecTraj_def]

private theorem firstMomentStep_eq {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (μ : Fin n → ℝ) (ν : Fin m → ℝ) :
    firstMomentStep A B μ ν = A *ᵥ μ + B *ᵥ ν := rfl

private theorem firstMomentTrajectory_zero {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (μ₀ : Fin n → ℝ) (ν : ℕ → Fin m → ℝ) :
    firstMomentTrajectory A B μ₀ ν 0 = μ₀ := rfl

private theorem firstMomentTrajectory_succ {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (μ₀ : Fin n → ℝ) (ν : ℕ → Fin m → ℝ) (t : ℕ) :
    firstMomentTrajectory A B μ₀ ν (t + 1) =
      firstMomentStep A B (firstMomentTrajectory A B μ₀ ν t) (ν t) := rfl

private theorem reducedSecondMomentStep_eq {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (tildeSA : Matrix (LowerTriIdx n) (LowerTriIdx n) ℝ)
    (tildeSB : Matrix (LowerTriIdx n) (LowerTriIdx m) ℝ) (tildeX : LowerTriIdx n → ℝ)
    (tildeU : LowerTriIdx m → ℝ) (W : Fin m × Fin n → ℝ) (W' : Fin n × Fin m → ℝ) :
    reducedSecondMomentStep A B tildeSA tildeSB tildeX tildeU W W' =
      (tildeA A + tildeSA) *ᵥ tildeX + (tildeB B + tildeSB) *ᵥ tildeU +
        K_BA A B *ᵥ W + K_AB A B *ᵥ W' := rfl

private theorem reducedSecondMomentTrajectory_zero {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (tildeSA : Matrix (LowerTriIdx n) (LowerTriIdx n) ℝ)
    (tildeSB : Matrix (LowerTriIdx n) (LowerTriIdx m) ℝ) (tildeX₀ : LowerTriIdx n → ℝ)
    (tildeU : ℕ → LowerTriIdx m → ℝ) (W : ℕ → Fin m × Fin n → ℝ)
    (W' : ℕ → Fin n × Fin m → ℝ) :
    reducedSecondMomentTrajectory A B tildeSA tildeSB tildeX₀ tildeU W W' 0 = tildeX₀ := rfl

private theorem reducedSecondMomentTrajectory_succ {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (tildeSA : Matrix (LowerTriIdx n) (LowerTriIdx n) ℝ)
    (tildeSB : Matrix (LowerTriIdx n) (LowerTriIdx m) ℝ) (tildeX₀ : LowerTriIdx n → ℝ)
    (tildeU : ℕ → LowerTriIdx m → ℝ) (W : ℕ → Fin m × Fin n → ℝ)
    (W' : ℕ → Fin n × Fin m → ℝ) (t : ℕ) :
    reducedSecondMomentTrajectory A B tildeSA tildeSB tildeX₀ tildeU W W' (t + 1) =
      reducedSecondMomentStep A B tildeSA tildeSB
        (reducedSecondMomentTrajectory A B tildeSA tildeSB tildeX₀ tildeU W W' t)
        (tildeU t) (W t) (W' t) := rfl

private lemma exists_two_mul_mul_succ (k : ℕ) : ∃ r : ℕ, k * (k + 1) = 2 * r := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨r + k + 1, by calc (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
      _ = 2 * (r + k + 1) := by omega⟩

private lemma card_lowerTriIdx_sum (n m : ℕ) :
    Fintype.card (LowerTriIdx n ⊕ LowerTriIdx m) = (n * (n + 1) + m * (m + 1)) / 2 := by
  rw [Fintype.card_sum, card_lowerTriIdx, card_lowerTriIdx]
  obtain ⟨r₁, hr₁⟩ := exists_two_mul_mul_succ n
  obtain ⟨r₂, hr₂⟩ := exists_two_mul_mul_succ m
  omega

private lemma add_le_secondMoment_horizon (n m : ℕ) :
    n + m ≤ (n * (n + 1) + m * (m + 1)) / 2 := by
  have hn : 2 * n ≤ n * (n + 1) := by rcases n with _ | n <;> nlinarith
  have hm : 2 * m ≤ m * (m + 1) := by rcases m with _ | m <;> nlinarith
  omega

private abbrev InputMomentIdx (ℓ m : ℕ) : Type := (Fin ℓ × Fin m) ⊕ (Fin ℓ × LowerTriIdx m)

private def inputMomentFlattenEquiv (ℓ m : ℕ) :
    (InputMomentIdx ℓ m → ℝ) ≃ᵐ ((Fin ℓ → Fin m → ℝ) × (Fin ℓ → LowerTriIdx m → ℝ)) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : InputMomentIdx ℓ m ↦ ℝ)).trans
    ((MeasurableEquiv.curry (Fin ℓ) (Fin m) ℝ).prodCongr
      (MeasurableEquiv.curry (Fin ℓ) (LowerTriIdx m) ℝ))

private lemma volume_preserving_inputMomentFlattenEquiv_symm (ℓ m : ℕ) :
    MeasurePreserving (inputMomentFlattenEquiv ℓ m).symm volume volume := by
  change MeasurePreserving
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : InputMomentIdx ℓ m ↦ ℝ)).symm ∘
      ((MeasurableEquiv.curry (Fin ℓ) (Fin m) ℝ).symm.prodCongr
        (MeasurableEquiv.curry (Fin ℓ) (LowerTriIdx m) ℝ).symm)) volume volume
  exact (volume_measurePreserving_sumPiEquivProdPi_symm
    (fun _ : InputMomentIdx ℓ m ↦ ℝ)).comp
    ((volume_preserving_curry_symm (Fin ℓ) (Fin m)).prod
      (volume_preserving_curry_symm (Fin ℓ) (LowerTriIdx m)))

private lemma inputReducedSecondMoment_extendSeq_smat {m ℓ : ℕ}
    (ν : Fin ℓ → Fin m → ℝ) (uCov : Fin ℓ → LowerTriIdx m → ℝ) (t : ℕ) (q : LowerTriIdx m) :
    inputReducedSecondMoment (extendSeq ν) (extendSeq fun s ↦ smat (uCov s)) t q =
      if h : t < ℓ then uCov ⟨t, h⟩ q + ν ⟨t, h⟩ q.1.2 * ν ⟨t, h⟩ q.1.1 else 0 := by
  rw [inputReducedSecondMoment_def, P2_def, P1_mulVec_vec, svect_apply]
  by_cases h : t < ℓ
  · simp [h, Matrix.add_apply, outerMat_apply, smat_apply, q.2]
  · simp [h, extendSeq_of_ge _ (not_lt.mp h), outerMat_apply]

private lemma designDFromInputMoments_zero_eq_stateInputMatrix {n m ℓ : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (tildeSA : Matrix (LowerTriIdx n) (LowerTriIdx n) ℝ)
    (tildeSB : Matrix (LowerTriIdx n) (LowerTriIdx m) ℝ)
    (μ₀ : Fin n → ℝ) (tildeX₀ : LowerTriIdx n → ℝ) (uCov : Fin ℓ → LowerTriIdx m → ℝ) :
    designDFromInputMoments A B tildeSA tildeSB μ₀ tildeX₀ 0 uCov =
      stateInputMatrix (tildeA A + tildeSA) (tildeB B + tildeSB) tildeX₀ ℓ uCov := by
  have hW : nominalCrossW A B μ₀ (extendSeq (0 : Fin ℓ → Fin m → ℝ)) = 0 := by
    funext t r; rw [nominalCrossW_def, extendSeq_zero]; simp [Matrix.vec, outerMat_apply]
  have hW' : nominalCrossW' A B μ₀ (extendSeq (0 : Fin ℓ → Fin m → ℝ)) = 0 := by
    funext t r; rw [nominalCrossW'_def, extendSeq_zero]; simp [Matrix.vec, outerMat_apply]
  have hU : inputReducedSecondMoment (extendSeq (0 : Fin ℓ → Fin m → ℝ))
      (extendSeq fun s ↦ smat (uCov s)) = extendSeq uCov := by
    funext t q; rw [inputReducedSecondMoment_extendSeq_smat, extendSeq_def]; split_ifs <;> simp
  have htraj : ∀ t : ℕ,
      reducedSecondMomentTrajectory A B tildeSA tildeSB tildeX₀ (extendSeq uCov) 0 0 t =
        Matrix.controlTrajectory (tildeA A + tildeSA) (tildeB B + tildeSB)
          tildeX₀ (extendSeq uCov) t := fun t ↦ by
    induction t with
    | zero => rfl
    | succ t ih => simp [reducedSecondMomentTrajectory_succ, reducedSecondMomentStep_eq, ih]
  ext (p | q) j <;> rw [designDFromInputMoments_def, hW, hW', hU]
  · rw [designD_inl_apply, htraj, stateInputMatrix_apply_inl]; rfl
  · rw [designD_inr_apply, stateInputMatrix_apply_inr, extendSeq_of_lt uCov j.rev.isLt]

private lemma exists_mvPolynomial_designDFromInputMoments {n m ℓ : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (tildeSA : Matrix (LowerTriIdx n) (LowerTriIdx n) ℝ)
    (tildeSB : Matrix (LowerTriIdx n) (LowerTriIdx m) ℝ)
    (μ₀ : Fin n → ℝ) (tildeX₀ : LowerTriIdx n → ℝ) :
    ∀ (r : LowerTriIdx n ⊕ LowerTriIdx m) (j : Fin ℓ),
      ∃ P : MvPolynomial (InputMomentIdx ℓ m) ℝ, ∀ v : InputMomentIdx ℓ m → ℝ,
        designDFromInputMoments A B tildeSA tildeSB μ₀ tildeX₀
          (inputMomentFlattenEquiv ℓ m v).1 (inputMomentFlattenEquiv ℓ m v).2 r j =
          MvPolynomial.eval v P := by
  have he1 : ∀ (v : InputMomentIdx ℓ m → ℝ) s k,
      (inputMomentFlattenEquiv ℓ m v).1 s k = v (Sum.inl (s, k)) := fun _ _ _ ↦ rfl
  have he2 : ∀ (v : InputMomentIdx ℓ m → ℝ) s q,
      (inputMomentFlattenEquiv ℓ m v).2 s q = v (Sum.inr (s, q)) := fun _ _ _ ↦ rfl
  have hμ : ∀ (t : ℕ) (i : Fin n), ∃ P : MvPolynomial (InputMomentIdx ℓ m) ℝ,
      ∀ v, firstMomentTrajectory A B μ₀
        (extendSeq (inputMomentFlattenEquiv ℓ m v).1) t i = MvPolynomial.eval v P := by
    intro t; induction t with
    | zero => exact fun i ↦ ⟨MvPolynomial.C (μ₀ i), fun _ ↦ by simp [firstMomentTrajectory_zero]⟩
    | succ t ih =>
      choose pμ hpμ using ih; intro i
      refine ⟨(∑ j : Fin n, MvPolynomial.C (A i j) * pμ j) +
        (∑ k : Fin m, MvPolynomial.C (B i k) *
          if h : t < ℓ then MvPolynomial.X (Sum.inl (⟨t, h⟩, k)) else 0), fun v ↦ ?_⟩
      simp only [firstMomentTrajectory_succ, firstMomentStep_eq, Pi.add_apply, mulVec, dotProduct,
        map_add, map_sum, map_mul, MvPolynomial.eval_C]
      congr 1
      · exact Finset.sum_congr rfl fun j _ ↦ by rw [hpμ j v]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases h : t < ℓ
        · simp [h, he1]
        · simp [h, extendSeq_of_ge _ (not_lt.mp h)]
  choose pμ hpμ using hμ
  have hU : ∀ (t : ℕ) (q : LowerTriIdx m), ∃ P : MvPolynomial (InputMomentIdx ℓ m) ℝ,
      ∀ v, inputReducedSecondMoment (extendSeq (inputMomentFlattenEquiv ℓ m v).1)
        (extendSeq fun s ↦ smat ((inputMomentFlattenEquiv ℓ m v).2 s)) t q =
          MvPolynomial.eval v P := fun t q ↦ by
    by_cases h : t < ℓ
    · refine ⟨MvPolynomial.X (Sum.inr (⟨t, h⟩, q)) +
        MvPolynomial.X (Sum.inl (⟨t, h⟩, q.1.2)) * MvPolynomial.X (Sum.inl (⟨t, h⟩, q.1.1)),
        fun v ↦ ?_⟩
      rw [inputReducedSecondMoment_extendSeq_smat]; simp [h, he1, he2]
    · exact ⟨0, fun v ↦ by rw [inputReducedSecondMoment_extendSeq_smat]; simp [h]⟩
  choose pU hpU using hU
  have hX : ∀ (t : ℕ) (p : LowerTriIdx n), ∃ P : MvPolynomial (InputMomentIdx ℓ m) ℝ,
      ∀ v, reducedSecondMomentTrajectory A B tildeSA tildeSB tildeX₀
        (inputReducedSecondMoment (extendSeq (inputMomentFlattenEquiv ℓ m v).1)
          (extendSeq fun s ↦ smat ((inputMomentFlattenEquiv ℓ m v).2 s)))
        (nominalCrossW A B μ₀ (extendSeq (inputMomentFlattenEquiv ℓ m v).1))
        (nominalCrossW' A B μ₀ (extendSeq (inputMomentFlattenEquiv ℓ m v).1)) t p =
          MvPolynomial.eval v P := by
    intro t; induction t with
    | zero =>
      exact fun p ↦
        ⟨MvPolynomial.C (tildeX₀ p), fun _ ↦ by simp [reducedSecondMomentTrajectory_zero]⟩
    | succ t ih =>
      choose pX hpX using ih; intro p
      let pν : Fin m → MvPolynomial (InputMomentIdx ℓ m) ℝ :=
        fun k ↦ if h : t < ℓ then MvPolynomial.X (Sum.inl (⟨t, h⟩, k)) else 0
      have hpν : ∀ v k, extendSeq (inputMomentFlattenEquiv ℓ m v).1 t k =
          MvPolynomial.eval v (pν k) := fun v k ↦ by
        by_cases h : t < ℓ
        · simp [pν, h, he1]
        · simp [pν, h, extendSeq_of_ge _ (not_lt.mp h)]
      refine ⟨(∑ p' : LowerTriIdx n, MvPolynomial.C ((tildeA A + tildeSA) p p') * pX p') +
        (∑ q : LowerTriIdx m, MvPolynomial.C ((tildeB B + tildeSB) p q) * pU t q) +
        (∑ ki : Fin m × Fin n, MvPolynomial.C (K_BA A B p ki) * (pμ t ki.2 * pν ki.1)) +
        (∑ ik : Fin n × Fin m, MvPolynomial.C (K_AB A B p ik) * (pν ik.2 * pμ t ik.1)),
        fun v ↦ ?_⟩
      simp only [reducedSecondMomentTrajectory_succ, reducedSecondMomentStep_eq, Pi.add_apply,
        mulVec, dotProduct, nominalCrossW_def, nominalCrossW'_def, Matrix.vec, outerMat_apply,
        map_add, map_sum, map_mul, MvPolynomial.eval_C]
      congr 1
      · congr 1
        · congr 1
          · exact Finset.sum_congr rfl fun p' _ ↦ by rw [hpX p' v]
          · exact Finset.sum_congr rfl fun q _ ↦ by rw [hpU t q v]
        · exact Finset.sum_congr rfl fun ki _ ↦ by rw [hpμ t ki.2 v, hpν v ki.1]
      · exact Finset.sum_congr rfl fun ik _ ↦ by rw [hpν v ik.2, hpμ t ik.1 v]
  choose pX hpX using hX
  rintro (p | q) j
  · exact ⟨pX j.rev.1 p, fun v ↦ by rw [designDFromInputMoments_def, designD_inl_apply, hpX]⟩
  · exact ⟨pU j.rev.1 q, fun v ↦ by rw [designDFromInputMoments_def, designD_inr_apply, hpU]⟩

/-- **Proposition 4 (`\label{thm:as_D_fullrank}`, `arxiv.tex`, lines 564–571 & Appendix B,
lines 1264–1276)**: if `(n * (n + 1) + m * (m + 1)) / 2 ≤ ℓ` and
`(tildeA A + tildeSA, tildeB B + tildeSB)` is controllable, then for any fixed `μ₀ : Fin n → ℝ`
and `tildeX₀ : LowerTriIdx n → ℝ`, `D` has full row rank `(n * (n + 1) + m * (m + 1)) / 2` and
`D * Dᵀ` is invertible for Lebesgue-almost all `(ν, uCov)`. -/
theorem prop4_as_D_fullrank {n m ℓ : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (tildeSA : Matrix (LowerTriIdx n) (LowerTriIdx n) ℝ)
    (tildeSB : Matrix (LowerTriIdx n) (LowerTriIdx m) ℝ)
    (μ₀ : Fin n → ℝ) (tildeX₀ : LowerTriIdx n → ℝ)
    (hℓ : (n * (n + 1) + m * (m + 1)) / 2 ≤ ℓ)
    (hCtrl : Matrix.IsControllable (tildeA A + tildeSA) (tildeB B + tildeSB)) :
    ∀ᵐ p : (Fin ℓ → Fin m → ℝ) × (Fin ℓ → LowerTriIdx m → ℝ) ∂volume,
      (designDFromInputMoments A B tildeSA tildeSB μ₀ tildeX₀ p.1 p.2).rank =
          (n * (n + 1) + m * (m + 1)) / 2 ∧
        IsUnit (designDFromInputMoments A B tildeSA tildeSB μ₀ tildeX₀ p.1 p.2 *
          (designDFromInputMoments A B tildeSA tildeSB μ₀ tildeX₀ p.1 p.2)ᵀ) := by
  let e := inputMomentFlattenEquiv ℓ m
  let M : (InputMomentIdx ℓ m → ℝ) → Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ :=
    fun v ↦ designDFromInputMoments A B tildeSA tildeSB μ₀ tildeX₀ (e v).1 (e v).2
  have hℓ_card : Fintype.card (LowerTriIdx n) + Fintype.card (LowerTriIdx m) ≤ ℓ := by
    rwa [← Fintype.card_sum, card_lowerTriIdx_sum]
  obtain ⟨uCov₀, huCov₀⟩ := exists_isUnit_stateInputMatrix_mul_transpose hCtrl tildeX₀ hℓ_card
  have hex : ∃ v₀ : InputMomentIdx ℓ m → ℝ, IsUnit (M v₀ * (M v₀)ᵀ) :=
    ⟨e.symm (0, uCov₀), by simpa only [M, MeasurableEquiv.apply_symm_apply,
      designDFromInputMoments_zero_eq_stateInputMatrix] using huCov₀⟩
  have hae_flat := ae_isUnit_mul_transpose_of_mvPolynomial M
    (exists_mvPolynomial_designDFromInputMoments A B tildeSA tildeSB μ₀ tildeX₀) hex
  filter_upwards [(volume_preserving_inputMomentFlattenEquiv_symm ℓ m).quasiMeasurePreserving.ae
    hae_flat] with p ⟨hu, hr⟩
  simp only [M, e, MeasurableEquiv.apply_symm_apply, card_lowerTriIdx_sum] at hu hr
  exact ⟨hr, hu⟩

/-! ### 3. Corollary 1: Simultaneous Generic Invertibility of `Z * Zᵀ` and `D * Dᵀ` -/

/-- **Corollary 1 in reduced initial second-moment coordinates (`\label{cor_fullrank}`,
`arxiv.tex`, lines 579–581)**. -/
theorem cor1_fullrank_tildeX₀ {n m ℓ : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ)
    (μ₀ : Fin n → ℝ) (tildeX₀ : LowerTriIdx n → ℝ)
    (hℓ : (n * (n + 1) + m * (m + 1)) / 2 ≤ ℓ)
    (hAB : Matrix.IsControllable A B)
    (hCtrlSigma : Matrix.IsControllable
      (tildeA A + tildeSigmaA' SigmaA') (tildeB B + tildeSigmaB' SigmaB')) :
    ∀ᵐ p : (Fin ℓ → Fin m → ℝ) × (Fin ℓ → LowerTriIdx m → ℝ) ∂volume,
      IsUnit (nominalDesignZ A B μ₀ (extendSeq p.1) ℓ *
          (nominalDesignZ A B μ₀ (extendSeq p.1) ℓ)ᵀ) ∧
        IsUnit (designDFromInputMoments A B (tildeSigmaA' SigmaA') (tildeSigmaB' SigmaB')
            μ₀ tildeX₀ p.1 p.2 *
          (designDFromInputMoments A B (tildeSigmaA' SigmaA') (tildeSigmaB' SigmaB')
            μ₀ tildeX₀ p.1 p.2)ᵀ) := by
  have haeZ : ∀ᵐ p : (Fin ℓ → Fin m → ℝ) × (Fin ℓ → LowerTriIdx m → ℝ) ∂volume,
      (nominalDesignZ A B μ₀ (extendSeq p.1) ℓ).rank = n + m ∧
        IsUnit (nominalDesignZ A B μ₀ (extendSeq p.1) ℓ *
          (nominalDesignZ A B μ₀ (extendSeq p.1) ℓ)ᵀ) :=
    Measure.quasiMeasurePreserving_fst.ae
      (prop3_as_Z_fullrank A B μ₀ ((add_le_secondMoment_horizon n m).trans hℓ) hAB)
  have haeD := prop4_as_D_fullrank A B (tildeSigmaA' SigmaA') (tildeSigmaB' SigmaB')
    μ₀ tildeX₀ hℓ hCtrlSigma
  filter_upwards [haeZ, haeD] with p ⟨_, hZ⟩ ⟨_, hD⟩
  exact ⟨hZ, hD⟩

/-- **Corollary 1 (`\label{cor_fullrank}`, `arxiv.tex`, lines 579–581)**: simultaneous generic
invertibility of `nominalDesignZ * nominalDesignZᵀ` and `nominalDesignD * nominalDesignDᵀ`. -/
theorem cor1_fullrank {n m ℓ : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ)
    (μ₀ : Fin n → ℝ) (X₀ : Matrix (Fin n) (Fin n) ℝ)
    (hℓ : (n * (n + 1) + m * (m + 1)) / 2 ≤ ℓ)
    (hAB : Matrix.IsControllable A B)
    (hCtrlSigma : Matrix.IsControllable
      (tildeA A + tildeSigmaA' SigmaA') (tildeB B + tildeSigmaB' SigmaB')) :
    ∀ᵐ p : (Fin ℓ → Fin m → ℝ) × (Fin ℓ → LowerTriIdx m → ℝ) ∂volume,
      IsUnit (nominalDesignZ A B μ₀ (extendSeq p.1) ℓ *
          (nominalDesignZ A B μ₀ (extendSeq p.1) ℓ)ᵀ) ∧
        IsUnit (nominalDesignD A B SigmaA' SigmaB' μ₀ X₀
            (extendSeq p.1) (extendSeq fun t ↦ smat (p.2 t)) ℓ *
          (nominalDesignD A B SigmaA' SigmaB' μ₀ X₀
            (extendSeq p.1) (extendSeq fun t ↦ smat (p.2 t)) ℓ)ᵀ) := by
  filter_upwards [cor1_fullrank_tildeX₀ A B SigmaA' SigmaB' μ₀ (P1 n *ᵥ vect X₀)
    hℓ hAB hCtrlSigma] with p ⟨hZ, hD⟩
  rw [designDFromInputMoments_eq_nominalDesignD] at hD
  exact ⟨hZ, hD⟩

/-! ### 4. Theorem 1: Strong Consistency of Two-Stage MALS Estimators (`thm:consistency`) -/

/-- Empirical prefix of the first `nr` rollouts `k ∈ Fin nr` from a countable rollout family. -/
def rolloutPrefix {Ω : Type*} {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Abar : ℕ → ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (Bbar : ℕ → ℕ → Ω → Matrix (Fin n) (Fin m) ℝ)
    (x₀ : ℕ → Ω → Fin n → ℝ) (u : ℕ → ℕ → Ω → Fin m → ℝ)
    (nr : ℕ) (ω : Ω) : Fin nr → ℕ → Fin n → ℝ :=
  fun k t ↦ multiRolloutState A B Abar Bbar x₀ u k.1 t ω

theorem rolloutPrefix_def {Ω : Type*} {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Abar : ℕ → ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (Bbar : ℕ → ℕ → Ω → Matrix (Fin n) (Fin m) ℝ)
    (x₀ : ℕ → Ω → Fin n → ℝ) (u : ℕ → ℕ → Ω → Fin m → ℝ) (nr : ℕ) (ω : Ω) :
    rolloutPrefix A B Abar Bbar x₀ u nr ω =
      fun k t ↦ multiRolloutState A B Abar Bbar x₀ u k.1 t ω := by rfl

@[simp] theorem rolloutPrefix_apply {Ω : Type*} {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Abar : ℕ → ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (Bbar : ℕ → ℕ → Ω → Matrix (Fin n) (Fin m) ℝ)
    (x₀ : ℕ → Ω → Fin n → ℝ) (u : ℕ → ℕ → Ω → Fin m → ℝ)
    (nr : ℕ) (ω : Ω) (k : Fin nr) (t : ℕ) :
    rolloutPrefix A B Abar Bbar x₀ u nr ω k t =
      multiRolloutState A B Abar Bbar x₀ u k.1 t ω := by rfl

/-- Continuity of the Moore–Penrose pseudoinverse at any invertible square matrix `M`: if
`F a → M` and `IsUnit M`, then eventually `IsUnit (F a)` and `(F a).pinv → M⁻¹`. -/
theorem tendsto_pinv_of_isUnit {α d : Type*} [Fintype d] [DecidableEq d]
    {l : Filter α} {F : α → Matrix d d ℝ} {M : Matrix d d ℝ}
    (hM : IsUnit M) (hF : Tendsto F l (𝓝 M)) :
    (∀ᶠ a in l, IsUnit (F a)) ∧ Tendsto (fun a ↦ (F a).pinv) l (𝓝 M⁻¹) := by
  have hdet_ne : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).mp hM).ne_zero
  have hdet_tend : Tendsto (fun a ↦ (F a).det) l (𝓝 M.det) :=
    continuous_id.matrix_det.continuousAt.tendsto.comp hF
  have hev_unit : ∀ᶠ a in l, IsUnit (F a) :=
    (hdet_tend.eventually (isOpen_ne.mem_nhds hdet_ne)).mono fun a ha ↦
      (Matrix.isUnit_iff_isUnit_det (F a)).mpr (Ne.isUnit ha)
  have hinv_cont : ContinuousAt Inv.inv M :=
    continuousAt_matrix_inv M (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet_ne)
  exact ⟨hev_unit, (hinv_cont.tendsto.comp hF).congr'
    (hev_unit.mono fun _ ha ↦ (Matrix.IsUnit.pinv_eq_inv ha).symm)⟩

private lemma tendsto_mul_transpose_mul_pinv {α p d T : Type*}
    [Fintype d] [DecidableEq d] [Fintype T]
    {l : Filter α} {Yhat : α → Matrix p T ℝ} {Zhat : α → Matrix d T ℝ}
    {Y : Matrix p T ℝ} {Z : Matrix d T ℝ} {Θ : Matrix p d ℝ}
    (hY : Tendsto Yhat l (𝓝 Y)) (hZ : Tendsto Zhat l (𝓝 Z))
    (hrel : Y = Θ * Z) (hZZ : IsUnit (Z * Zᵀ)) :
    Tendsto (fun a ↦ Yhat a * (Zhat a)ᵀ * (Zhat a * (Zhat a)ᵀ).pinv) l (𝓝 Θ) := by
  have hZT : Tendsto (fun a ↦ (Zhat a)ᵀ) l (𝓝 Zᵀ) :=
    (continuous_id.matrix_transpose.tendsto Z).comp hZ
  have hZZhat : Tendsto (fun a ↦ Zhat a * (Zhat a)ᵀ) l (𝓝 (Z * Zᵀ)) :=
    ((continuous_fst.matrix_mul continuous_snd).tendsto (Z, Zᵀ)).comp (hZ.prodMk_nhds hZT)
  have hYZhat : Tendsto (fun a ↦ Yhat a * (Zhat a)ᵀ) l (𝓝 (Y * Zᵀ)) :=
    ((continuous_fst.matrix_mul continuous_snd).tendsto (Y, Zᵀ)).comp (hY.prodMk_nhds hZT)
  have hprod :=
    ((continuous_fst.matrix_mul continuous_snd).tendsto (Y * Zᵀ, (Z * Zᵀ)⁻¹)).comp
      (hYZhat.prodMk_nhds (tendsto_pinv_of_isUnit hZZ hZZhat).2)
  have hrec : Y * Zᵀ * (Z * Zᵀ)⁻¹ = Θ := by
    rw [hrel, Matrix.mul_assoc Θ Z Zᵀ, Matrix.mul_assoc Θ (Z * Zᵀ),
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hZZ), Matrix.mul_one]
  rwa [hrec] at hprod

private lemma tendsto_mulVec {α r c : Type*} [Fintype c] {l : Filter α}
    {M : α → Matrix r c ℝ} {v : α → c → ℝ} {M₀ : Matrix r c ℝ} {v₀ : c → ℝ}
    (hM : Tendsto M l (𝓝 M₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun a ↦ M a *ᵥ v a) l (𝓝 (M₀ *ᵥ v₀)) :=
  ((continuous_fst.matrix_mulVec continuous_snd).tendsto (M₀, v₀)).comp (hM.prodMk_nhds hv)

private lemma tendsto_matrix_mul {α r m c : Type*} [Fintype m] {l : Filter α}
    {M : α → Matrix r m ℝ} {N : α → Matrix m c ℝ}
    {M₀ : Matrix r m ℝ} {N₀ : Matrix m c ℝ}
    (hM : Tendsto M l (𝓝 M₀)) (hN : Tendsto N l (𝓝 N₀)) :
    Tendsto (fun a ↦ M a * N a) l (𝓝 (M₀ * N₀)) :=
  ((continuous_fst.matrix_mul continuous_snd).tendsto (M₀, N₀)).comp (hM.prodMk_nhds hN)

private lemma tendsto_kronecker {α r₁ c₁ r₂ c₂ : Type*} {l : Filter α}
    {M : α → Matrix r₁ c₁ ℝ} {N : α → Matrix r₂ c₂ ℝ}
    {M₀ : Matrix r₁ c₁ ℝ} {N₀ : Matrix r₂ c₂ ℝ}
    (hM : Tendsto M l (𝓝 M₀)) (hN : Tendsto N l (𝓝 N₀)) :
    Tendsto (fun a ↦ M a ⊗ₖ N a) l (𝓝 (M₀ ⊗ₖ N₀)) :=
  tendsto_pi_nhds.mpr fun ik ↦ tendsto_pi_nhds.mpr fun jl ↦ by
    simp only [Matrix.kroneckerMap_apply]
    exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hM ik.1) jl.1).mul
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hN ik.2) jl.2)

section Consistency

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n m ℓ : ℕ}
  {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
  {SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ}
  {SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ}
  {μ₀ : Fin n → ℝ} {X₀ : Matrix (Fin n) (Fin n) ℝ}
  {ν : ℕ → Fin m → ℝ} {Ubar : ℕ → Matrix (Fin m) (Fin m) ℝ}
  {x₀ : ℕ → Ω → Fin n → ℝ} {u : ℕ → ℕ → Ω → Fin m → ℝ}
  {Abar : ℕ → ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
  {Bbar : ℕ → ℕ → Ω → Matrix (Fin n) (Fin m) ℝ}

private lemma slln_of_state_input_real
    (h1 : Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar)
    (g : ((Fin (ℓ + 1) → Fin n → ℝ) × (Fin ℓ → Fin m → ℝ)) → ℝ) (hg : Measurable g)
    (hint : Integrable (fun ω ↦ g (fun t : Fin (ℓ + 1) ↦
      multiRolloutState A B Abar Bbar x₀ u 0 t.1 ω, fun s : Fin ℓ ↦ u 0 s.1 ω)) μ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun nr : ℕ ↦ (nr : ℝ)⁻¹ * ∑ k : Fin nr,
        g (fun t : Fin (ℓ + 1) ↦ multiRolloutState A B Abar Bbar x₀ u k.1 t.1 ω,
           fun s : Fin ℓ ↦ u k.1 s.1 ω))
      atTop (𝓝 (∫ ω, g (fun t : Fin (ℓ + 1) ↦ multiRolloutState A B Abar Bbar x₀ u 0 t.1 ω,
        fun s : Fin ℓ ↦ u 0 s.1 ω) ∂μ)) := by
  let X : ℕ → Ω → ℝ := fun k ω ↦
    g (fun t : Fin (ℓ + 1) ↦ multiRolloutState A B Abar Bbar x₀ u k t.1 ω,
       fun s : Fin ℓ ↦ u k s.1 ω)
  have hind : ProbabilityTheory.iIndepFun X μ :=
    h1.iIndepFun_of_state_input (fun _ ↦ g) (fun _ ↦ hg)
  filter_upwards [ProbabilityTheory.strong_law_ae_real X hint (fun _ _ hij ↦ hind.indepFun hij)
    (fun k ↦ h1.identDistrib_of_state_input g hg k 0)] with ω hω
  exact hω.congr fun nr ↦ by rw [Fin.sum_univ_eq_sum_range (fun k ↦ X k ω) nr, div_eq_inv_mul]

private lemma integrable_state_outer
    (h1 : Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar)
    (k : ℕ) {t : ℕ} (ht : t ≤ ℓ) :
    Integrable (fun ω ↦ vect (outerMat (multiRolloutState A B Abar Bbar x₀ u k t ω)
      (multiRolloutState A B Abar Bbar x₀ u k t ω))) μ := by
  induction t with
  | zero => exact h1.init_outer_integrable k
  | succ t ih =>
    have ht_lt : t < ℓ := Nat.lt_of_succ_le ht
    exact (expected_vec_outerMat_rollout_step A B SigmaA' SigmaB'
      (h1.integrable_state k ht_lt.le) (ih ht_lt.le)
      (h1.input_integrable k t ht_lt) (h1.input_outer_integrable k t ht_lt)
      (h1.noiseA_integrable k t ht_lt.le) (h1.noiseB_integrable k t ht_lt.le)
      (h1.noiseA_kron_integrable k t ht_lt.le) (h1.noiseB_kron_integrable k t ht_lt.le)
      (h1.indepFun_noise_step k ht_lt) (h1.indepFun_noiseAB k ht_lt.le)
      (h1.indepFun_state_input k ht_lt)
      (h1.noiseA_mean_zero k t ht_lt.le) (h1.noiseB_mean_zero k t ht_lt.le)
      (h1.noiseA_secondMoment k t ht_lt.le) (h1.noiseB_secondMoment k t ht_lt.le)).1

private lemma ae_tendsto_empMean_and_empReducedSecondMoment
    (h1 : Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar) :
    ∀ᵐ ω ∂μ,
      (∀ t ≤ ℓ, Tendsto (fun nr ↦ empMean (rolloutPrefix A B Abar Bbar x₀ u nr ω) t)
        atTop (𝓝 (nominalMeanTraj A B μ₀ ν t))) ∧
      (∀ t ≤ ℓ, Tendsto
        (fun nr ↦ empReducedSecondMoment (rolloutPrefix A B Abar Bbar x₀ u nr ω) t)
        atTop (𝓝 (nominalRedSecTraj A B SigmaA' SigmaB' μ₀ X₀ ν Ubar t))) := by
  have hae_mean : ∀ (t : Fin (ℓ + 1)) (i : Fin n), ∀ᵐ ω ∂μ,
      Tendsto (fun nr ↦ empMean (rolloutPrefix A B Abar Bbar x₀ u nr ω) t.1 i)
        atTop (𝓝 (nominalMeanTraj A B μ₀ ν t.1 i)) := fun t i ↦ by
    have ht : t.1 ≤ ℓ := Nat.le_of_lt_succ t.isLt
    let proj_i : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
    have hint : Integrable (fun ω ↦ multiRolloutState A B Abar Bbar x₀ u 0 t.1 ω i) μ :=
      proj_i.integrable_comp (h1.integrable_state 0 ht)
    have hexp : (∫ ω, multiRolloutState A B Abar Bbar x₀ u 0 t.1 ω i ∂μ) =
        nominalMeanTraj A B μ₀ ν t.1 i := by
      change (∫ ω, proj_i (multiRolloutState A B Abar Bbar x₀ u 0 t.1 ω) ∂μ) = _
      rw [proj_i.integral_comp_comm (h1.integrable_state 0 ht), h1.expected_state 0 ht]; rfl
    have hg : Measurable fun xu : (Fin (ℓ + 1) → Fin n → ℝ) × (Fin ℓ → Fin m → ℝ) ↦ xu.1 t i :=
      (measurable_pi_apply i).comp ((measurable_pi_apply t).comp measurable_fst)
    filter_upwards [slln_of_state_input_real h1 _ hg hint] with ω hω
    rw [← hexp]; exact hω.congr fun nr ↦ by simp [empMean_apply]
  have hae_sec : ∀ (t : Fin (ℓ + 1)) (p : LowerTriIdx n), ∀ᵐ ω ∂μ,
      Tendsto (fun nr ↦ empReducedSecondMoment (rolloutPrefix A B Abar Bbar x₀ u nr ω) t.1 p)
        atTop (𝓝 (nominalRedSecTraj A B SigmaA' SigmaB' μ₀ X₀ ν Ubar t.1 p)) := fun t p ↦ by
    have ht : t.1 ≤ ℓ := Nat.le_of_lt_succ t.isLt
    let L1 : (Fin n × Fin n → ℝ) →L[ℝ] (LowerTriIdx n → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ P1 n *ᵥ v, map_add' := mulVec_add (P1 n),
          map_smul' := mulVec_smul (P1 n) }
    let proj_p : (LowerTriIdx n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) p
    have hout := integrable_state_outer h1 0 ht
    have hint : Integrable (fun ω ↦ (P1 n *ᵥ vect (outerMat
        (multiRolloutState A B Abar Bbar x₀ u 0 t.1 ω)
        (multiRolloutState A B Abar Bbar x₀ u 0 t.1 ω))) p) μ :=
      (proj_p.comp L1).integrable_comp hout
    have hexp : (∫ ω, (P1 n *ᵥ vect (outerMat
        (multiRolloutState A B Abar Bbar x₀ u 0 t.1 ω)
        (multiRolloutState A B Abar Bbar x₀ u 0 t.1 ω))) p ∂μ) =
        nominalRedSecTraj A B SigmaA' SigmaB' μ₀ X₀ ν Ubar t.1 p := by
      change (∫ ω, proj_p (L1 (vect (outerMat _ _))) ∂μ) = _
      rw [proj_p.integral_comp_comm (L1.integrable_comp hout)]
      change (∫ ω, P1 n *ᵥ vect (outerMat _ _) ∂μ) p = _
      rw [h1.expected_reducedSecondMoment 0 ht]
    let g : ((Fin (ℓ + 1) → Fin n → ℝ) × (Fin ℓ → Fin m → ℝ)) → ℝ :=
      fun xu ↦ (P1 n *ᵥ vect (outerMat (xu.1 t) (xu.1 t))) p
    have hg : Measurable g := by
      have hxt : Measurable fun xu : (Fin (ℓ + 1) → Fin n → ℝ) × (Fin ℓ → Fin m → ℝ) ↦ xu.1 t :=
        (measurable_pi_apply t).comp measurable_fst
      simp only [g, P1_mulVec_apply, Matrix.vec, outerMat_apply]
      exact ((measurable_pi_apply p.1.2).comp hxt).mul ((measurable_pi_apply p.1.1).comp hxt)
    filter_upwards [slln_of_state_input_real h1 g hg hint] with ω hω
    rw [← hexp]
    refine hω.congr fun nr ↦ ?_
    have havg := congrFun (empReducedSecondMoment_eq_avg
      (rolloutPrefix A B Abar Bbar x₀ u nr ω) t.1) p
    simpa [g, Finset.sum_apply] using havg.symm
  filter_upwards [ae_all_iff.mpr fun t ↦ ae_all_iff.mpr (hae_mean t),
    ae_all_iff.mpr fun t ↦ ae_all_iff.mpr (hae_sec t)] with ω hmean hsec
  exact ⟨fun t ht ↦ tendsto_pi_nhds.mpr fun i ↦ hmean ⟨t, Nat.lt_succ_of_le ht⟩ i,
    fun t ht ↦ tendsto_pi_nhds.mpr fun p ↦ hsec ⟨t, Nat.lt_succ_of_le ht⟩ p⟩

/-- **Theorem 1: Asymptotic Consistency (`\label{thm:consistency}`, `arxiv.tex`, lines 633–644 &
Appendix C, lines 1460–1469)**: under `Assumption1`, the Stage-1 and Stage-2 MALS estimators
converge `μ`-almost everywhere (hence almost surely on any probability space) to `[A B]` and
`[tildeSigmaA' SigmaA'  tildeSigmaB' SigmaB']` as `nr → ∞`. -/
theorem thm1_consistency
    (h1 : Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar) :
    ∀ᵐ ω ∂μ,
      Tendsto
        (fun nr ↦ malsEstAB
          (empDesignY (ℓ := ℓ) (rolloutPrefix A B Abar Bbar x₀ u nr ω))
          (empDesignZ (ℓ := ℓ) (rolloutPrefix A B Abar Bbar x₀ u nr ω) ν))
        atTop (𝓝 (Matrix.fromCols A B)) ∧
      Tendsto
        (fun nr ↦
          let Yhat := empDesignY (ℓ := ℓ) (rolloutPrefix A B Abar Bbar x₀ u nr ω)
          let Zhat := empDesignZ (ℓ := ℓ) (rolloutPrefix A B Abar Bbar x₀ u nr ω) ν
          malsEstSigma
            (empDesignC (ℓ := ℓ) (malsEstA Yhat Zhat) (malsEstB Yhat Zhat)
              (rolloutPrefix A B Abar Bbar x₀ u nr ω) ν Ubar)
            (empDesignD (ℓ := ℓ) (rolloutPrefix A B Abar Bbar x₀ u nr ω) ν Ubar))
        atTop (𝓝 (Matrix.fromCols (tildeSigmaA' SigmaA') (tildeSigmaB' SigmaB'))) := by
  filter_upwards [ae_tendsto_empMean_and_empReducedSecondMoment h1] with ω ⟨hμ, hX⟩
  let P : (nr : ℕ) → Fin nr → ℕ → Fin n → ℝ := fun nr ↦ rolloutPrefix A B Abar Bbar x₀ u nr ω
  have hYhat : Tendsto (fun nr ↦ empDesignY (ℓ := ℓ) (P nr)) atTop
      (𝓝 (nominalDesignY A B μ₀ ν ℓ)) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
      simpa only [empDesignY_def, nominalDesignY_def, designY_apply] using
        tendsto_pi_nhds.mp (hμ (j.rev.1 + 1) j.rev.isLt) i
  have hZhat : Tendsto (fun nr ↦ empDesignZ (ℓ := ℓ) (P nr) ν) atTop
      (𝓝 (nominalDesignZ A B μ₀ ν ℓ)) :=
    tendsto_pi_nhds.mpr fun r ↦ tendsto_pi_nhds.mpr fun j ↦ by
      rcases r with i | k
      · simpa only [empDesignZ_def, nominalDesignZ_def, designZ_inl_apply] using
          tendsto_pi_nhds.mp (hμ j.rev.1 (le_of_lt j.rev.isLt)) i
      · simp only [empDesignZ_def, nominalDesignZ_def, designZ_inr_apply]; exact tendsto_const_nhds
  have hAB_tend : Tendsto
      (fun nr ↦ malsEstAB (empDesignY (ℓ := ℓ) (P nr)) (empDesignZ (ℓ := ℓ) (P nr) ν))
      atTop (𝓝 (Matrix.fromCols A B)) := by
    simp only [malsEstAB_def]
    exact tendsto_mul_transpose_mul_pinv hYhat hZhat
      (nominalDesignY_eq_fromCols_mul_nominalDesignZ A B μ₀ ν ℓ) h1.isUnit_ZZT
  let Ahat := fun nr ↦ malsEstA (empDesignY (ℓ := ℓ) (P nr)) (empDesignZ (ℓ := ℓ) (P nr) ν)
  let Bhat := fun nr ↦ malsEstB (empDesignY (ℓ := ℓ) (P nr)) (empDesignZ (ℓ := ℓ) (P nr) ν)
  have hAhat : Tendsto Ahat atTop (𝓝 A) := by
    have hs : Tendsto (fun nr ↦ (malsEstAB (empDesignY (ℓ := ℓ) (P nr))
        (empDesignZ (ℓ := ℓ) (P nr) ν)).submatrix id Sum.inl) atTop
        (𝓝 ((Matrix.fromCols A B).submatrix id Sum.inl)) :=
      ((continuous_id.matrix_submatrix id Sum.inl).tendsto (Matrix.fromCols A B)).comp hAB_tend
    rw [show (Matrix.fromCols A B).submatrix id Sum.inl = A by ext; rfl] at hs
    exact hs.congr fun _ ↦ (malsEstA_def _ _).symm
  have hBhat : Tendsto Bhat atTop (𝓝 B) := by
    have hs : Tendsto (fun nr ↦ (malsEstAB (empDesignY (ℓ := ℓ) (P nr))
        (empDesignZ (ℓ := ℓ) (P nr) ν)).submatrix id Sum.inr) atTop
        (𝓝 ((Matrix.fromCols A B).submatrix id Sum.inr)) :=
      ((continuous_id.matrix_submatrix id Sum.inr).tendsto (Matrix.fromCols A B)).comp hAB_tend
    rw [show (Matrix.fromCols A B).submatrix id Sum.inr = B by ext; rfl] at hs
    exact hs.congr fun _ ↦ (malsEstB_def _ _).symm
  have htA : Tendsto (fun nr ↦ tildeA (Ahat nr)) atTop (𝓝 (tildeA A)) := by
    simp only [tildeA_def]
    exact tendsto_matrix_mul
      (tendsto_matrix_mul tendsto_const_nhds (tendsto_kronecker hAhat hAhat)) tendsto_const_nhds
  have htB : Tendsto (fun nr ↦ tildeB (Bhat nr)) atTop (𝓝 (tildeB B)) := by
    simp only [tildeB_def]
    exact tendsto_matrix_mul
      (tendsto_matrix_mul tendsto_const_nhds (tendsto_kronecker hBhat hBhat)) tendsto_const_nhds
  have hKBA : Tendsto (fun nr ↦ K_BA (Ahat nr) (Bhat nr)) atTop (𝓝 (K_BA A B)) := by
    simp only [K_BA_def]
    exact tendsto_matrix_mul tendsto_const_nhds (tendsto_kronecker hBhat hAhat)
  have hKAB : Tendsto (fun nr ↦ K_AB (Ahat nr) (Bhat nr)) atTop (𝓝 (K_AB A B)) := by
    simp only [K_AB_def]
    exact tendsto_matrix_mul tendsto_const_nhds (tendsto_kronecker hAhat hBhat)
  have hWhat : ∀ t ≤ ℓ, Tendsto (fun nr ↦ empCrossW (P nr) ν t) atTop
      (𝓝 (nominalCrossW A B μ₀ ν t)) := fun t ht ↦ tendsto_pi_nhds.mpr fun ki ↦ by
    simp only [empCrossW_eq_vect_outerMat, nominalCrossW_def, Matrix.vec, outerMat_apply]
    exact (tendsto_pi_nhds.mp (hμ t ht) ki.2).mul_const (ν t ki.1)
  have hW'hat : ∀ t ≤ ℓ, Tendsto (fun nr ↦ empCrossW' (P nr) ν t) atTop
      (𝓝 (nominalCrossW' A B μ₀ ν t)) := fun t ht ↦ tendsto_pi_nhds.mpr fun ik ↦ by
    simp only [empCrossW'_eq_vect_outerMat, nominalCrossW'_def, Matrix.vec, outerMat_apply]
    exact tendsto_const_nhds.mul (tendsto_pi_nhds.mp (hμ t ht) ik.1)
  have hChat : Tendsto (fun nr ↦ empDesignC (ℓ := ℓ) (Ahat nr) (Bhat nr) (P nr) ν Ubar)
      atTop (𝓝 (nominalDesignC A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)) :=
    tendsto_pi_nhds.mpr fun p ↦ tendsto_pi_nhds.mpr fun j ↦ by
      have hj_le : j.rev.1 ≤ ℓ := le_of_lt j.rev.isLt
      have hcol : Tendsto (fun nr ↦ designC_col (Ahat nr) (Bhat nr)
          (empReducedSecondMoment (P nr)) (inputReducedSecondMoment ν Ubar)
          (empCrossW (P nr) ν) (empCrossW' (P nr) ν) j.rev.1)
          atTop (𝓝 (designC_col A B (nominalRedSecTraj A B SigmaA' SigmaB' μ₀ X₀ ν Ubar)
            (inputReducedSecondMoment ν Ubar) (nominalCrossW A B μ₀ ν)
            (nominalCrossW' A B μ₀ ν) j.rev.1)) := by
        simp only [designC_col_def]
        exact (hX (j.rev.1 + 1) j.rev.isLt).sub
          ((((tendsto_mulVec htA (hX j.rev.1 hj_le)).add
              (tendsto_mulVec hKBA (hWhat j.rev.1 hj_le))).add
            (tendsto_mulVec hKAB (hW'hat j.rev.1 hj_le))).add
            (tendsto_mulVec htB tendsto_const_nhds))
      simpa only [empDesignC_def, nominalDesignC_def, designC_apply] using
        tendsto_pi_nhds.mp hcol p
  have hDhat : Tendsto (fun nr ↦ empDesignD (ℓ := ℓ) (P nr) ν Ubar) atTop
      (𝓝 (nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)) :=
    tendsto_pi_nhds.mpr fun r ↦ tendsto_pi_nhds.mpr fun j ↦ by
      rcases r with p | q
      · simpa only [empDesignD_def, nominalDesignD_def, designD_inl_apply] using
          tendsto_pi_nhds.mp (hX j.rev.1 (le_of_lt j.rev.isLt)) p
      · simp only [empDesignD_def, nominalDesignD_def, designD_inr_apply]; exact tendsto_const_nhds
  refine ⟨hAB_tend, ?_⟩
  dsimp only; simp only [malsEstSigma_def]
  exact tendsto_mul_transpose_mul_pinv hChat hDhat
    (nominalDesignC_eq_fromCols_mul_nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)
    h1.isUnit_DDT

end Consistency

/-! ### 5. Joint Non-Vacuity Witness for `Assumption1` and `Assumption2` -/

private def witnessCoinMeas : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private instance instIsProbabilityMeasureWitnessCoinMeas :
    IsProbabilityMeasure witnessCoinMeas := by
  refine ⟨?_⟩
  simp only [witnessCoinMeas, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1

private def witnessRad (b : Bool) : ℝ := if b then 1 else -1

private lemma abs_witnessRad (b : Bool) : |witnessRad b| = 1 := by cases b <;> norm_num [witnessRad]

private lemma integral_witnessCoinMeas {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    (∫ b, f b ∂witnessCoinMeas) = (1 / 2 : ℝ) • f true + (1 / 2 : ℝ) • f false := by
  have ht : Integrable f (Measure.dirac true) := integrable_dirac (by simp)
  have hf : Integrable f (Measure.dirac false) := integrable_dirac (by simp)
  have hne : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  rw [witnessCoinMeas, integral_add_measure (ht.smul_measure hne) (hf.smul_measure hne),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num

private abbrev WitnessOmega : Type := ℕ → RolloutPrimIdx 4 → Bool
private def witnessRollMeas : Measure (RolloutPrimIdx 4 → Bool) :=
  Measure.pi fun _ : RolloutPrimIdx 4 ↦ witnessCoinMeas
private def witnessMeas : Measure WitnessOmega := Measure.infinitePi fun _ : ℕ ↦ witnessRollMeas

private instance instIsProbabilityMeasureWitnessRollMeas :
    IsProbabilityMeasure witnessRollMeas := by dsimp [witnessRollMeas]; infer_instance
private instance instIsProbabilityMeasureWitnessMeas :
    IsProbabilityMeasure witnessMeas := by dsimp [witnessMeas]; infer_instance

private lemma witnessMeas_map_roll (k : ℕ) :
    witnessMeas.map (fun ω : WitnessOmega ↦ ω k) = witnessRollMeas :=
  Measure.infinitePi_map_eval (fun _ : ℕ ↦ witnessRollMeas) k

private lemma witnessMeas_map_coord (k : ℕ) (j : RolloutPrimIdx 4) :
    witnessMeas.map (fun ω : WitnessOmega ↦ ω k j) = witnessCoinMeas := by
  have hcomp : (fun ω : WitnessOmega ↦ ω k j) =
      Function.eval j ∘ (fun ω : WitnessOmega ↦ ω k) := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply j) (measurable_pi_apply k),
    witnessMeas_map_roll, show witnessRollMeas = Measure.pi (fun _ ↦ witnessCoinMeas) from rfl,
    (measurePreserving_eval (fun _ : RolloutPrimIdx 4 ↦ witnessCoinMeas) j).map_eq]

private lemma measurable_comp_witnessCoord {E : Type*} [MeasurableSpace E]
    (f : Bool → E) (k : ℕ) (j : RolloutPrimIdx 4) :
    Measurable (fun ω : WitnessOmega ↦ f (ω k j)) :=
  (measurable_of_countable f).comp ((measurable_pi_apply j).comp (measurable_pi_apply k))

private lemma identDistrib_comp_witnessCoord {E : Type*} [MeasurableSpace E]
    (f : Bool → E) (k₁ k₂ : ℕ) (j₁ j₂ : RolloutPrimIdx 4) :
    ProbabilityTheory.IdentDistrib (fun ω : WitnessOmega ↦ f (ω k₁ j₁))
      (fun ω : WitnessOmega ↦ f (ω k₂ j₂)) witnessMeas witnessMeas where
  aemeasurable_fst := (measurable_comp_witnessCoord f k₁ j₁).aemeasurable
  aemeasurable_snd := (measurable_comp_witnessCoord f k₂ j₂).aemeasurable
  map_eq := by
    rw [show (fun ω : WitnessOmega ↦ f (ω k₁ j₁)) = f ∘ (fun ω ↦ ω k₁ j₁) from rfl,
      show (fun ω : WitnessOmega ↦ f (ω k₂ j₂)) = f ∘ (fun ω ↦ ω k₂ j₂) from rfl,
      ← Measure.map_map (measurable_of_countable f)
        ((measurable_pi_apply j₁).comp (measurable_pi_apply k₁)),
      ← Measure.map_map (measurable_of_countable f)
        ((measurable_pi_apply j₂).comp (measurable_pi_apply k₂)),
      witnessMeas_map_coord, witnessMeas_map_coord]

private lemma integrable_comp_witnessCoord {E : Type*} [NormedAddCommGroup E]
    (f : Bool → E) (k : ℕ) (j : RolloutPrimIdx 4) :
    Integrable (fun ω : WitnessOmega ↦ f (ω k j)) witnessMeas :=
  Integrable.of_bound
    ((Continuous.aestronglyMeasurable (continuous_of_discreteTopology (f := f))).comp_measurable
      ((measurable_pi_apply j).comp (measurable_pi_apply k)))
    (max ‖f true‖ ‖f false‖) (Eventually.of_forall fun ω ↦ by cases ω k j <;> simp)

private lemma integral_comp_witnessCoord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) (k : ℕ) (j : RolloutPrimIdx 4) :
    (∫ ω : WitnessOmega, f (ω k j) ∂witnessMeas) =
      (1 / 2 : ℝ) • f true + (1 / 2 : ℝ) • f false := by
  have hm : AEMeasurable (fun ω : WitnessOmega ↦ ω k j) witnessMeas :=
    ((measurable_pi_apply j).comp (measurable_pi_apply k)).aemeasurable
  have hf : AEStronglyMeasurable f (witnessMeas.map (fun ω : WitnessOmega ↦ ω k j)) :=
    (continuous_of_discreteTopology (f := f)).aestronglyMeasurable
  rw [show (∫ ω : WitnessOmega, f (ω k j) ∂witnessMeas) =
      ∫ b, f b ∂(witnessMeas.map (fun ω ↦ ω k j)) from (integral_map hm hf).symm,
    witnessMeas_map_coord, integral_witnessCoinMeas]

private lemma isUnit_mul_transpose_of_mul_right_inv {r c : Type*}
    [Fintype r] [DecidableEq r] [Fintype c]
    {Z : Matrix r c ℝ} {R : Matrix c r ℝ} (hZR : Z * R = 1) :
    IsUnit (Z * Zᵀ) := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial Z,
    Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective]
  intro v w hvw; dsimp only at hvw
  calc v = v ᵥ* (1 : Matrix r r ℝ) := (Matrix.vecMul_one v).symm
    _ = v ᵥ* (Z * R) := by rw [hZR]
    _ = (v ᵥ* Z) ᵥ* R := (Matrix.vecMul_vecMul v Z R).symm
    _ = (w ᵥ* Z) ᵥ* R := by rw [hvw]
    _ = w ᵥ* (Z * R) := Matrix.vecMul_vecMul w Z R
    _ = w ᵥ* 1 := by rw [hZR]
    _ = w := Matrix.vecMul_one w

private def witA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
private def witB : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
private def witMA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i ≤ j then 1 else 0
private def witMB : Matrix (Fin 2) (Fin 1) ℝ := witB

/-- **Joint Non-Vacuity Witness**: there exist a probability space `(Ω, μ)` and a concrete
`n = 2, m = 1, ℓ = 4` stochastic linear system with genuinely nonzero state and input
multiplicative-noise second-moment matrices (`SigmaA' ≠ 0`, `SigmaB' ≠ 0`) satisfying both
`Assumption1` and `Assumption2` simultaneously. -/
theorem exists_joint_witness_assumptions12 :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (SigmaA' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
      (SigmaB' : Matrix (Fin 2 × Fin 2) (Fin 1 × Fin 1) ℝ)
      (μ₀ : Fin 2 → ℝ) (X₀ : Matrix (Fin 2) (Fin 2) ℝ)
      (ν : ℕ → Fin 1 → ℝ) (Ubar : ℕ → Matrix (Fin 1) (Fin 1) ℝ)
      (x₀ : ℕ → Ω → Fin 2 → ℝ) (u : ℕ → ℕ → Ω → Fin 1 → ℝ)
      (Abar : ℕ → ℕ → Ω → Matrix (Fin 2) (Fin 2) ℝ)
      (Bbar : ℕ → ℕ → Ω → Matrix (Fin 2) (Fin 1) ℝ)
      (cX cU cAbar cBbar : ℝ),
      SigmaA' ≠ 0 ∧ SigmaB' ≠ 0 ∧
        @Assumption1 Ω ℕ mΩ μ 2 1 4 A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar ∧
        @Assumption2 Ω ℕ mΩ μ 2 1 4 x₀ u Abar Bbar cX cU cAbar cBbar := by
  let SigmaA' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := witMA ⊗ₖ witMA
  let SigmaB' : Matrix (Fin 2 × Fin 2) (Fin 1 × Fin 1) ℝ := witMB ⊗ₖ witMB
  let v₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 1 → ℝ := fun _ ↦ 1
  let μ₀ : Fin 2 → ℝ := 0
  let X₀ : Matrix (Fin 2) (Fin 2) ℝ := outerMat v₀ v₀
  let ν : ℕ → Fin 1 → ℝ := fun t ↦ if t = 0 then e₁ else 0
  let Ubar : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ if t < 4 then Matrix.of fun _ _ ↦ 1 else 0
  let x₀ : ℕ → WitnessOmega → Fin 2 → ℝ := fun k ω ↦ witnessRad (ω k (Sum.inl ())) • v₀
  let u : ℕ → ℕ → WitnessOmega → Fin 1 → ℝ := fun k t ω ↦
    if ht : t < 4 then ν t + witnessRad (ω k (Sum.inr (Sum.inl ⟨t, ht⟩))) • e₁ else 0
  let Abar : ℕ → ℕ → WitnessOmega → Matrix (Fin 2) (Fin 2) ℝ := fun k t ω ↦
    if ht : t ≤ 4 then
      witnessRad (ω k (Sum.inr (Sum.inr (Sum.inl ⟨t, Nat.lt_succ_of_le ht⟩)))) • witMA
    else 0
  let Bbar : ℕ → ℕ → WitnessOmega → Matrix (Fin 2) (Fin 1) ℝ := fun k t ω ↦
    if ht : t ≤ 4 then
      witnessRad (ω k (Sum.inr (Sum.inr (Sum.inr ⟨t, Nat.lt_succ_of_le ht⟩)))) • witMB
    else 0
  have hSigA_ne : SigmaA' ≠ 0 := fun h0 ↦ by
    have h11 : SigmaA' (0, 0) (0, 0) = 0 := by rw [h0]; rfl
    norm_num [SigmaA', witMA, Matrix.kronecker_apply] at h11
  have hSigB_ne : SigmaB' ≠ 0 := fun h0 ↦ by
    have h11 : SigmaB' (1, 1) (0, 0) = 0 := by rw [h0]; rfl
    norm_num [SigmaB', witMB, witB, Matrix.kronecker_apply] at h11
  let ψ : (j : RolloutPrimIdx 4) → Bool → RolloutPrimSpace 2 1 j := fun j b ↦ match j with
    | Sum.inl () => witnessRad b • v₀
    | Sum.inr (Sum.inl s) => ν s.1 + witnessRad b • e₁
    | Sum.inr (Sum.inr (Sum.inl _)) => witnessRad b • witMA
    | Sum.inr (Sum.inr (Sum.inr _)) => witnessRad b • witMB
  have hprim_eq : ∀ (k : ℕ) (j : RolloutPrimIdx 4) (ω : WitnessOmega),
      rolloutPrimFamily x₀ u Abar Bbar 4 k j ω = ψ j (ω k j) := fun k j ω ↦ by
    rcases j with u0 | s | s | s
    · cases u0; rw [rolloutPrimFamily_inl]
    · exact (rolloutPrimFamily_input x₀ u Abar Bbar 4 k s ω).trans
        (by dsimp only [u, ψ]; simp [s.isLt]; rfl)
    · exact (rolloutPrimFamily_noiseA x₀ u Abar Bbar 4 k s ω).trans
        (by dsimp only [Abar, ψ]; simp [Nat.le_of_lt_succ s.isLt]; rfl)
    · exact (rolloutPrimFamily_noiseB x₀ u Abar Bbar 4 k s ω).trans
        (by dsimp only [Bbar, ψ]; simp [Nat.le_of_lt_succ s.isLt]; rfl)
  have hZZ : IsUnit (nominalDesignZ witA witB μ₀ ν 4 * (nominalDesignZ witA witB μ₀ ν 4)ᵀ) := by
    let RZ : Matrix (Fin 4) (Fin 2 ⊕ Fin 1) ℝ := Matrix.of fun j c ↦
      match j, c with | 1, Sum.inl 0 | 2, Sum.inl 1 | 3, Sum.inr 0 => 1 | _, _ => 0
    have hμ0 : firstMomentTrajectory witA witB μ₀ ν 0 = 0 := rfl
    have hμ1 : firstMomentTrajectory witA witB μ₀ ν 1 = fun i ↦ if i = 1 then 1 else 0 := by
      ext i; rw [firstMomentTrajectory_succ, firstMomentStep_eq, hμ0, mulVec_zero, zero_add]
      fin_cases i <;> simp [witB, ν, e₁, mulVec, dotProduct]
    have hν1 : ν 1 = 0 := by simp [ν]
    have hμ2 : firstMomentTrajectory witA witB μ₀ ν 2 = fun i ↦ if i = 0 then 1 else 0 := by
      ext i; rw [firstMomentTrajectory_succ, firstMomentStep_eq, hμ1, hν1, mulVec_zero, add_zero]
      fin_cases i <;> simp [witA, mulVec, dotProduct]
    have hν2 : ν 2 = 0 := by simp [ν]
    have hμ3 : firstMomentTrajectory witA witB μ₀ ν 3 = 0 := by
      ext i; rw [firstMomentTrajectory_succ, firstMomentStep_eq, hμ2, hν2, mulVec_zero, add_zero]
      fin_cases i <;> simp [witA, mulVec, dotProduct]
    refine isUnit_mul_transpose_of_mul_right_inv (R := RZ) ?_
    ext (i | k) (i' | k') <;> rw [Matrix.mul_apply, Fin.sum_univ_four]
    · fin_cases i <;> fin_cases i' <;>
        simp [RZ, nominalDesignZ_def, designZ_inl_apply, Fin.rev, hμ0, hμ1, hμ2, hμ3]
    · fin_cases i <;> fin_cases k' <;>
        simp [RZ, nominalDesignZ_def, designZ_inl_apply, Fin.rev, hμ0, hμ1, hμ2, hμ3]
    · fin_cases k; fin_cases i' <;> simp [RZ, nominalDesignZ_def, designZ_inr_apply, Fin.rev, ν]
    · fin_cases k; fin_cases k'; simp [RZ, nominalDesignZ_def, designZ_inr_apply, Fin.rev, ν, e₁]
  have hDD : IsUnit (nominalDesignD witA witB SigmaA' SigmaB' μ₀ X₀ ν Ubar 4 *
      (nominalDesignD witA witB SigmaA' SigmaB' μ₀ X₀ ν Ubar 4)ᵀ) := by
    let p00 : LowerTriIdx 2 := ⟨(0, 0), by decide⟩
    let p01 : LowerTriIdx 2 := ⟨(0, 1), by decide⟩
    let p11 : LowerTriIdx 2 := ⟨(1, 1), by decide⟩
    let q00 : LowerTriIdx 1 := ⟨(0, 0), by decide⟩
    have huniv2 : (Finset.univ : Finset (LowerTriIdx 2)) = {p00, p01, p11} := by decide
    have huniv1 : (Finset.univ : Finset (LowerTriIdx 1)) = {q00} := by decide
    have hq_eq : ∀ q : LowerTriIdx 1, q = q00 := by
      rintro ⟨⟨i, j⟩, _⟩; fin_cases i; fin_cases j; rfl
    let rowIdx : LowerTriIdx 2 ⊕ LowerTriIdx 1 → Fin 4
      | Sum.inl p => if p = p00 then 0 else if p = p01 then 1 else 2
      | Sum.inr _ => 3
    let Ab := tildeA witA + tildeSigmaA' SigmaA'
    let Bb := tildeB witB + tildeSigmaB' SigmaB'
    have hAb : ∀ p p' : LowerTriIdx 2, Ab p p' =
        (if p = p00 then (if p' = p00 then 1 else 2)
         else if p = p01 then (if p' = p00 then 0 else 1)
         else (if p' = p11 then 1 else 0)) := by
      rintro ⟨⟨i₁, i₂⟩, h1⟩ ⟨⟨j₁, j₂⟩, h2⟩
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂
      all_goals try exact absurd h1 (by decide)
      all_goals try exact absurd h2 (by decide)
      all_goals
        simp only [Ab, Matrix.add_apply, tildeA_def, tildeSigmaA'_def, Matrix.mul_apply, Q1_apply,
          Matrix.kronecker_apply, SigmaA', witA, witMA, Fintype.sum_prod_type, Fin.sum_univ_two,
          symmPair_eq_iff, Prod.swap_prod_mk, p00, p01, p11, Subtype.mk.injEq, Prod.mk.injEq]
        norm_num
    have hBb : ∀ p : LowerTriIdx 2, Bb p q00 = if p = p11 then 2 else 0 := by
      rintro ⟨⟨i₁, i₂⟩, h1⟩; fin_cases i₁ <;> fin_cases i₂
      all_goals try exact absurd h1 (by decide)
      all_goals
        simp only [Bb, Matrix.add_apply, tildeB_def, tildeSigmaB'_def, Q2_def, Matrix.mul_apply,
          Q1_apply, Matrix.kronecker_apply, SigmaB', witB, witMB, Fintype.sum_prod_type,
          Fin.sum_univ_one, symmPair_eq_iff, Prod.swap_prod_mk, p11, q00, Subtype.mk.injEq,
          Prod.mk.injEq]
        norm_num
    have hW0 : nominalCrossW witA witB μ₀ ν = 0 := by
      funext t r; rw [nominalCrossW_def]; rcases eq_or_ne t 0 with rfl | ht0
      · simp [firstMomentTrajectory_zero, μ₀, Matrix.vec, outerMat_apply]
      · simp [ν, ht0, Matrix.vec, outerMat_apply]
    have hW'0 : nominalCrossW' witA witB μ₀ ν = 0 := by
      funext t r; rw [nominalCrossW'_def]; rcases eq_or_ne t 0 with rfl | ht0
      · simp [firstMomentTrajectory_zero, μ₀, Matrix.vec, outerMat_apply]
      · simp [ν, ht0, Matrix.vec, outerMat_apply]
    have htU : ∀ t < 4, inputReducedSecondMoment ν Ubar t q00 = if t = 0 then 2 else 1 := by
      intro t ht; rw [inputReducedSecondMoment_def, P2_def, P1_mulVec_vec, svect_apply]
      rcases eq_or_ne t 0 with rfl | ht0
      · simp [Ubar, ht, ν, e₁, q00, outerMat_apply]; norm_num
      · simp [Ubar, ht, ν, ht0, q00, outerMat_apply]
    let tX := nominalRedSecTraj witA witB SigmaA' SigmaB' μ₀ X₀ ν Ubar
    have hstep : ∀ t < 4, ∀ p : LowerTriIdx 2,
        tX (t + 1) p = Ab p p00 * tX t p00 + Ab p p01 * tX t p01 + Ab p p11 * tX t p11 +
          Bb p q00 * (if t = 0 then 2 else 1) := fun t ht p ↦ by
      have heq : tX (t + 1) p = (Ab *ᵥ tX t) p + (Bb *ᵥ inputReducedSecondMoment ν Ubar t) p := by
        simp [tX, nominalRedSecTraj_def, reducedSecondMomentTrajectory_succ,
          reducedSecondMomentStep_eq, hW0, hW'0, Ab, Bb]
      rw [heq, mulVec, dotProduct, mulVec, dotProduct, huniv2, huniv1]
      simp [p00, p01, p11, q00, htU t ht]; ring
    have htX0 : tX 0 p00 = 1 ∧ tX 0 p01 = 0 ∧ tX 0 p11 = 0 := by
      simp [tX, nominalRedSecTraj_def, reducedSecondMomentTrajectory_zero, X₀, v₀, outerMat_apply,
        p00, p01, p11]
    have htX1 : tX 1 p00 = 1 ∧ tX 1 p01 = 0 ∧ tX 1 p11 = 4 := by
      simp only [hstep 0 (by decide), htX0, hAb, hBb, p00, p01, p11, Subtype.mk.injEq,
        Prod.mk.injEq]; norm_num
    have htX2 : tX 2 p00 = 9 ∧ tX 2 p01 = 4 ∧ tX 2 p11 = 6 := by
      simp only [hstep 1 (by decide), htX1, hAb, hBb, p00, p01, p11, Subtype.mk.injEq,
        Prod.mk.injEq]; norm_num
    have htX3 : tX 3 p00 = 29 ∧ tX 3 p01 = 10 ∧ tX 3 p11 = 8 := by
      simp only [hstep 2 (by decide), htX2, hAb, hBb, p00, p01, p11, Subtype.mk.injEq,
        Prod.mk.injEq]; norm_num
    let Dmat : Fin 4 → Fin 4 → ℝ
      | 0, 0 => 29 | 0, 1 => 9 | 0, 2 => 1 | 0, 3 => 1
      | 1, 0 => 10 | 1, 1 => 4 | 1, 2 => 0 | 1, 3 => 0
      | 2, 0 => 8  | 2, 1 => 6 | 2, 2 => 4 | 2, 3 => 0
      | 3, 0 => 1  | 3, 1 => 1 | 3, 2 => 1 | 3, 3 => 2
    let Rmat : Fin 4 → Fin 4 → ℝ
      | 0, 0 => 16  | 0, 1 => -31  | 0, 2 => -2  | 0, 3 => -8
      | 1, 0 => -40 | 1, 1 => 110  | 1, 2 => 5   | 1, 3 => 20
      | 2, 0 => 28  | 2, 1 => -103 | 2, 2 => 29  | 2, 3 => -14
      | 3, 0 => -2  | 3, 1 => 12   | 3, 2 => -16 | 3, 3 => 66
    have hD_val : ∀ r j,
        nominalDesignD witA witB SigmaA' SigmaB' μ₀ X₀ ν Ubar 4 r j = Dmat (rowIdx r) j := by
      rintro (p | q) j
      · rw [nominalDesignD_def, designD_inl_apply]
        change tX j.rev.1 p = Dmat (rowIdx (Sum.inl p)) j
        have hp : p ∈ ({p00, p01, p11} : Finset (LowerTriIdx 2)) := huniv2 ▸ Finset.mem_univ p
        rcases Finset.mem_insert.mp hp with rfl | hp
        · fin_cases j <;> simp [Fin.rev, htX0, htX1, htX2, htX3, rowIdx, Dmat]
        · rcases Finset.mem_insert.mp hp with rfl | hp
          · fin_cases j <;> simp [Fin.rev, htX0, htX1, htX2, htX3, rowIdx, Dmat, p00, p01]
          · rw [Finset.mem_singleton.mp hp]
            fin_cases j <;> simp [Fin.rev, htX0, htX1, htX2, htX3, rowIdx, Dmat, p00, p01, p11]
      · rw [nominalDesignD_def, designD_inr_apply, hq_eq q]
        have hU0 : inputReducedSecondMoment ν Ubar 0 q00 = 2 := by simpa using htU 0 (by decide)
        have hU1 : inputReducedSecondMoment ν Ubar 1 q00 = 1 := by simpa using htU 1 (by decide)
        have hU2 : inputReducedSecondMoment ν Ubar 2 q00 = 1 := by simpa using htU 2 (by decide)
        have hU3 : inputReducedSecondMoment ν Ubar 3 q00 = 1 := by simpa using htU 3 (by decide)
        fin_cases j <;> simp [Fin.rev, hU0, hU1, hU2, hU3, rowIdx, Dmat]
    let RD : Matrix (Fin 4) (LowerTriIdx 2 ⊕ LowerTriIdx 1) ℝ :=
      Matrix.of fun j c ↦ (1 / 130 : ℝ) * Rmat j (rowIdx c)
    refine isUnit_mul_transpose_of_mul_right_inv (R := RD) ?_
    have hrow_inj : Function.Injective rowIdx := by
      rintro (p₁ | q₁) (p₂ | q₂) heq
      · have m1 : p₁ ∈ ({p00, p01, p11} : Finset (LowerTriIdx 2)) := huniv2 ▸ Finset.mem_univ p₁
        have m2 : p₂ ∈ ({p00, p01, p11} : Finset (LowerTriIdx 2)) := huniv2 ▸ Finset.mem_univ p₂
        simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2
        rcases m1 with rfl | rfl | rfl <;> rcases m2 with rfl | rfl | rfl <;>
          simp [rowIdx, p00, p01, p11] at heq ⊢
      · have m1 : p₁ ∈ ({p00, p01, p11} : Finset (LowerTriIdx 2)) := huniv2 ▸ Finset.mem_univ p₁
        simp only [Finset.mem_insert, Finset.mem_singleton] at m1
        rcases m1 with rfl | rfl | rfl <;> simp [rowIdx, p00, p01, p11] at heq
      · have m2 : p₂ ∈ ({p00, p01, p11} : Finset (LowerTriIdx 2)) := huniv2 ▸ Finset.mem_univ p₂
        simp only [Finset.mem_insert, Finset.mem_singleton] at m2
        rcases m2 with rfl | rfl | rfl <;> simp [rowIdx, p00, p01, p11] at heq
      · rw [hq_eq q₁, hq_eq q₂]
    have hDR : ∀ a b : Fin 4,
        ∑ j : Fin 4, Dmat a j * ((1 / 130 : ℝ) * Rmat j b) = if a = b then 1 else 0 := by
      intro a b; rw [Fin.sum_univ_four]; fin_cases a <;> fin_cases b <;> norm_num [Dmat, Rmat]
    ext r c
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [hD_val r, show ∀ j, RD j c = (1 / 130 : ℝ) * Rmat j (rowIdx c) from fun _ ↦ rfl]
    rw [hDR (rowIdx r) (rowIdx c)]
    by_cases hrc : r = c
    · subst hrc; simp
    · simp [hrc, hrow_inj.ne hrc]
  refine ⟨WitnessOmega, inferInstance, witnessMeas, inferInstance,
    witA, witB, SigmaA', SigmaB', μ₀, X₀, ν, Ubar, x₀, u, Abar, Bbar,
    1, 2, ‖witMA‖, ‖witMB‖, hSigA_ne, hSigB_ne, ?_, ?_⟩
  · refine
      { horizon_le := by decide
        init_ident := fun k₁ k₂ ↦ identDistrib_comp_witnessCoord (fun b ↦ witnessRad b • v₀)
          k₁ k₂ (Sum.inl ()) (Sum.inl ())
        init_integrable := fun k ↦ integrable_comp_witnessCoord (fun b ↦ witnessRad b • v₀)
          k (Sum.inl ())
        init_outer_integrable := fun k ↦ integrable_comp_witnessCoord
          (fun b ↦ vect (outerMat (witnessRad b • v₀) (witnessRad b • v₀))) k (Sum.inl ())
        init_mean := fun k ↦ by
          rw [integral_comp_witnessCoord (fun b ↦ witnessRad b • v₀) k (Sum.inl ())]
          ext i; fin_cases i <;> norm_num [witnessRad, v₀, μ₀]
        init_secondMoment := fun k ↦ by
          rw [integral_comp_witnessCoord
            (fun b ↦ outerMat (witnessRad b • v₀) (witnessRad b • v₀)) k (Sum.inl ())]
          ext i j; fin_cases i <;> fin_cases j <;> norm_num [witnessRad, v₀, X₀, outerMat_apply]
        noiseA_ident := fun k₁ k₂ t₁ ht₁ t₂ ht₂ ↦ by
          simp only [Abar, ht₁, ht₂, ↓reduceDIte]
          exact identDistrib_comp_witnessCoord (fun b ↦ witnessRad b • witMA) k₁ k₂ _ _
        noiseB_ident := fun k₁ k₂ t₁ ht₁ t₂ ht₂ ↦ by
          simp only [Bbar, ht₁, ht₂, ↓reduceDIte]
          exact identDistrib_comp_witnessCoord (fun b ↦ witnessRad b • witMB) k₁ k₂ _ _
        noiseA_integrable := fun k t ht ↦ by
          simp only [Abar, ht, ↓reduceDIte]
          exact integrable_comp_witnessCoord (fun b ↦ witnessRad b • witMA) k _
        noiseB_integrable := fun k t ht ↦ by
          simp only [Bbar, ht, ↓reduceDIte]
          exact integrable_comp_witnessCoord (fun b ↦ witnessRad b • witMB) k _
        noiseA_kron_integrable := fun k t ht ↦ by
          simp only [Abar, ht, ↓reduceDIte]
          exact integrable_comp_witnessCoord
            (fun b ↦ (witnessRad b • witMA) ⊗ₖ (witnessRad b • witMA)) k _
        noiseB_kron_integrable := fun k t ht ↦ by
          simp only [Bbar, ht, ↓reduceDIte]
          exact integrable_comp_witnessCoord
            (fun b ↦ (witnessRad b • witMB) ⊗ₖ (witnessRad b • witMB)) k _
        noiseA_mean_zero := fun k t ht ↦ by
          simp only [Abar, ht, ↓reduceDIte]
          rw [integral_comp_witnessCoord (fun b ↦ witnessRad b • witMA) k _]
          ext i j; fin_cases i <;> fin_cases j <;> norm_num [witnessRad, witMA]
        noiseB_mean_zero := fun k t ht ↦ by
          simp only [Bbar, ht, ↓reduceDIte]
          rw [integral_comp_witnessCoord (fun b ↦ witnessRad b • witMB) k _]
          ext i j; fin_cases i <;> fin_cases j <;> norm_num [witnessRad, witMB, witB]
        noiseA_secondMoment := fun k t ht ↦ by
          simp only [Abar, ht, ↓reduceDIte]
          rw [integral_comp_witnessCoord
            (fun b ↦ (witnessRad b • witMA) ⊗ₖ (witnessRad b • witMA)) k _]
          ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
          fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
            norm_num [witnessRad, witMA, SigmaA', Matrix.kronecker_apply]
        noiseB_secondMoment := fun k t ht ↦ by
          simp only [Bbar, ht, ↓reduceDIte]
          rw [integral_comp_witnessCoord
            (fun b ↦ (witnessRad b • witMB) ⊗ₖ (witnessRad b • witMB)) k _]
          ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
          fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
            norm_num [witnessRad, witMB, witB, SigmaB', Matrix.kronecker_apply]
        input_ident := fun t ht k₁ k₂ ↦ by
          simp only [u, ht, ↓reduceDIte]
          exact identDistrib_comp_witnessCoord (fun b ↦ ν t + witnessRad b • e₁) k₁ k₂ _ _
        input_integrable := fun k t ht ↦ by
          simp only [u, ht, ↓reduceDIte]
          exact integrable_comp_witnessCoord (fun b ↦ ν t + witnessRad b • e₁) k _
        input_outer_integrable := fun k t ht ↦ by
          simp only [u, ht, ↓reduceDIte]
          exact integrable_comp_witnessCoord
            (fun b ↦ vect (outerMat (ν t + witnessRad b • e₁) (ν t + witnessRad b • e₁))) k _
        input_mean := fun k t ht ↦ by
          simp only [u, ht, ↓reduceDIte]
          rw [integral_comp_witnessCoord (fun b ↦ ν t + witnessRad b • e₁) k _]
          ext i; fin_cases i; simp [witnessRad, e₁]; ring
        input_secondMoment := fun k t ht ↦ by
          simp only [u, Ubar, ht, ↓reduceDIte, ↓reduceIte]
          rw [integral_comp_witnessCoord
            (fun b ↦ outerMat (ν t + witnessRad b • e₁) (ν t + witnessRad b • e₁)) k _]
          ext i j; fin_cases i; fin_cases j; simp [witnessRad, e₁, outerMat_apply]; ring
        rollouts_indep := by
          let Φ : (RolloutPrimIdx 4 → Bool) → (j : RolloutPrimIdx 4) → RolloutPrimSpace 2 1 j :=
            fun b j ↦ ψ j (b j)
          have hΦ : Measurable Φ :=
            Measurable.of_eval fun j ↦ (measurable_of_countable (ψ j)).comp (measurable_pi_apply j)
          have hEq : rolloutBundle x₀ u Abar Bbar 4 = fun k (ω : WitnessOmega) ↦ Φ (ω k) := by
            ext k ω j; rw [rolloutBundle_apply]; exact hprim_eq k j ω
          rw [hEq]
          exact ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ witnessRollMeas)
            (X := fun _ ↦ Φ) (fun _ ↦ hΦ)
        within_rollout_indep := fun k ↦ by
          let Φ : (RolloutPrimIdx 4 → Bool) → (j : RolloutPrimIdx 4) → RolloutPrimSpace 2 1 j :=
            fun b j ↦ ψ j (b j)
          have hΦ : Measurable Φ :=
            Measurable.of_eval fun j ↦ (measurable_of_countable (ψ j)).comp (measurable_pi_apply j)
          have hEq : rolloutPrimFamily x₀ u Abar Bbar 4 k =
              fun j (ω : WitnessOmega) ↦ ψ j (ω k j) := by ext j ω; exact hprim_eq k j ω
          rw [hEq]
          have hm : ∀ j, AEMeasurable (fun ω : WitnessOmega ↦ ψ j (ω k j)) witnessMeas :=
            fun j ↦ (measurable_comp_witnessCoord (ψ j) k j).aemeasurable
          rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map hm]
          have heval_k : Measurable (fun ω : WitnessOmega ↦ ω k) := measurable_pi_apply k
          have h1_map : witnessMeas.map (fun (ω : WitnessOmega) j ↦ ψ j (ω k j)) =
              witnessRollMeas.map Φ := by
            rw [show (fun (ω : WitnessOmega) j ↦ ψ j (ω k j)) = Φ ∘ (fun ω ↦ ω k) from rfl,
              ← Measure.map_map hΦ heval_k, witnessMeas_map_roll]
          rw [h1_map, show witnessRollMeas = Measure.pi (fun _ ↦ witnessCoinMeas) from rfl,
            Measure.pi_map_pi (fun j ↦ (measurable_of_countable (ψ j)).aemeasurable)]
          congr 1; funext j
          have hcoord : Measurable (fun ω : WitnessOmega ↦ ω k j) :=
            (measurable_pi_apply j).comp heval_k
          rw [← witnessMeas_map_coord k j, Measure.map_map (measurable_of_countable (ψ j)) hcoord]
          rfl
        isUnit_ZZT := hZZ
        isUnit_DDT := hDD }
  · refine
      { init_bdd := fun k ↦ Eventually.of_forall fun ω ↦ by
          have hv0 : eucNorm v₀ ≤ 1 := by
            refine (sq_le_sq₀ (eucNorm_nonneg v₀) zero_le_one).mp ?_
            rw [eucNorm_sq, Fin.sum_univ_two]; norm_num [v₀]
          simpa [x₀, eucNorm_smul, abs_witnessRad] using hv0
        input_bdd := fun k t ht ↦ Eventually.of_forall fun ω ↦ by
          simp only [u, ht, ↓reduceDIte]
          refine (sq_le_sq₀ (eucNorm_nonneg _) (by norm_num)).mp ?_
          rw [eucNorm_sq, Fin.sum_univ_one]
          rcases eq_or_ne t 0 with rfl | ht0
          · cases ω k (Sum.inr (Sum.inl ⟨0, ht⟩)) <;>
              norm_num [ν, e₁, witnessRad, Pi.add_apply, Pi.smul_apply]
          · cases ω k (Sum.inr (Sum.inl ⟨t, ht⟩)) <;>
              norm_num [ν, ht0, e₁, witnessRad, Pi.add_apply, Pi.smul_apply]
        noiseA_bdd := fun k t ht ↦ Eventually.of_forall fun ω ↦ by
          simp only [Abar, ht.le, ↓reduceDIte, norm_smul, Real.norm_eq_abs, abs_witnessRad,
            one_mul, le_rfl]
        noiseB_bdd := fun k t ht ↦ Eventually.of_forall fun ω ↦ by
          simp only [Bbar, ht.le, ↓reduceDIte, norm_smul, Real.norm_eq_abs, abs_witnessRad,
            one_mul, le_rfl] }

end Papers.arxiv_2106_16078
