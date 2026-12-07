module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Tsuzuki, Kentaro Ohki, "Low-rank
   approximated Kalman filter using Oja's principal component flow for discrete-time linear
   systems", arXiv:2407.05675, https://arxiv.org/abs/2407.05675v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Analysis.ODE.ControlBarrier
public import Papers.arxiv_2407_05675.OjaEigenvalues

import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Topology.Instances.Matrix

/-!
# Spectral Gap Block Decomposition and Local Coordinate Bounds for Oja's Flow

This module provides the spectral-gap block decomposition, Sylvester intertwiner, Stiefel
perturbation/polar-factor bounds, and exponential quotient decay estimates on the Stiefel manifold
used in Proposition 2 (Section 2.2) of Daiki Tsuzuki and Kentaro Ohki, *Low-rank approximated
Kalman filter using Oja's principal component flow for discrete-time linear systems*
(`arXiv:2407.05675v1`), proved under standard Lean axioms.

## Main declarations

- `OjaSpectralDecomp`, `exists_ojaSpectralDecomp`: spectral-gap block decomposition
  $I_n = U_* U_*^\top + U_\perp U_\perp^\top$ with strict spectral separator $\theta'$ and
  Sylvester intertwiner $X$.
- `oja_quot_exp_decay_on_Ico`: exponential decay of $(U_\perp^\top U(t))(U_*^\top U(t) +
  X U_\perp^\top U(t))^{-1}$ along Oja trajectories.
- `inv_coord₁_of_small_coord₂`, `norm_coord₁_le`, `infDist_ojaPrincipalSet_le_of_compl_small`,
  `mat_mul_inv`, `mat_inv_mul`: uniform invertibility and Frobenius-distance bounds near
  $\mathcal{U}(A, r)$.

## Source correspondence

Corresponds to `SICE24.tex`:
- Helper estimates for Proposition 2 (`prop:Ojaflow_stability`, Section 2.2, lines 154–158).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_05675

open Filter Matrix Polynomial Set Topology
open scoped Matrix.Norms.Frobenius

section OjaSpectralDecompHelpers

lemma frobenius_norm_sq_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    ‖Matrix.diagonal d‖ ^ 2 = ∑ i : ι, (d i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [sq]
  · intro j _ hji; rw [Matrix.diagonal_apply_ne d hji.symm, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma frobenius_norm_sq_eq_trace_transpose_mul {p r : Type*} [Fintype p] [Fintype r]
    (N : Matrix p r ℝ) : ‖N‖ ^ 2 = (Nᵀ * N).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

lemma tendsto_matrix_mul {a b c : Type*} [Fintype b] {α : Type*} {l : Filter α}
    {f : α → Matrix a b ℝ} {g : α → Matrix b c ℝ} {M : Matrix a b ℝ} {N : Matrix b c ℝ}
    (hf : Tendsto f l (𝓝 M)) (hg : Tendsto g l (𝓝 N)) :
    Tendsto (fun x ↦ f x * g x) l (𝓝 (M * N)) :=
  (continuous_fst.matrix_mul continuous_snd).continuousAt.tendsto.comp (hf.prodMk_nhds hg)

lemma hasDerivWithinAt_matrix_mul {a b c : Type*} [Finite a] [Fintype b] [Finite c]
    {U : ℝ → Matrix a b ℝ} {V : ℝ → Matrix b c ℝ} {U' : Matrix a b ℝ} {V' : Matrix b c ℝ}
    {S : Set ℝ} {t : ℝ} (hU : HasDerivWithinAt U U' S t) (hV : HasDerivWithinAt V V' S t) :
    HasDerivWithinAt (fun s ↦ U s * V s) (U' * V t + U t * V') S t := by
  let : Fintype a := Fintype.ofFinite a
  let : Fintype c := Fintype.ofFinite c
  have hUij : ∀ i k, HasDerivWithinAt (fun s ↦ U s i k) (U' i k) S t := fun i k ↦
    ((Matrix.entryLinearMap ℝ ℝ i k).toContinuousLinearMap).hasFDerivAt.comp_hasDerivWithinAt t hU
  have hVij : ∀ k j, HasDerivWithinAt (fun s ↦ V s k j) (V' k j) S t := fun k j ↦
    ((Matrix.entryLinearMap ℝ ℝ k j).toContinuousLinearMap).hasFDerivAt.comp_hasDerivWithinAt t hV
  have hpi : HasDerivWithinAt (fun s (i : a) (j : c) ↦ (U s * V s) i j)
      (fun (i : a) (j : c) ↦ (U' * V t + U t * V') i j) S t := by
    have hd : ∀ (i : a) (j : c), HasDerivWithinAt (fun s ↦ (U s * V s) i j)
        ((U' * V t + U t * V') i j) S t := fun i j ↦ by
      simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using
        HasDerivWithinAt.fun_sum (u := Finset.univ) fun k _ ↦ (hUij i k).fun_mul (hVij k j)
    refine (hasFDerivWithinAt_pi.mpr fun i ↦ hasFDerivWithinAt_pi.mpr fun j ↦
      (hd i j).hasFDerivWithinAt).hasDerivWithinAt.congr_deriv ?_
    ext i j
    simp [ContinuousLinearMap.toSpanSingleton_apply]
  let toMat : (a → c → ℝ) →L[ℝ] Matrix a c ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact toMat.hasFDerivAt.comp_hasDerivWithinAt t hpi

lemma hasDerivAt_matrix_mul {a b c : Type*} [Finite a] [Fintype b] [Finite c]
    {U : ℝ → Matrix a b ℝ} {V : ℝ → Matrix b c ℝ} {U' : Matrix a b ℝ} {V' : Matrix b c ℝ}
    {t : ℝ} (hU : HasDerivAt U U' t) (hV : HasDerivAt V V' t) :
    HasDerivAt (fun s ↦ U s * V s) (U' * V t + U t * V') t := by
  let : Fintype a := Fintype.ofFinite a
  let : Fintype c := Fintype.ofFinite c
  exact hasDerivWithinAt_univ.mp
    (hasDerivWithinAt_matrix_mul hU.hasDerivWithinAt hV.hasDerivWithinAt)

lemma hasDerivAt_exp_smul_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • M)) (M * NormedSpace.exp (t • M)) t :=
  let : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  hasDerivAt_exp_smul_const' M t

lemma hasDerivAt_exp_smul_matrix_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • M)) (NormedSpace.exp (t • M) * M) t :=
  let : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  hasDerivAt_exp_smul_const M t

lemma exp_smul_mul_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (t : ℝ) : NormedSpace.exp (t • M) * M = M * NormedSpace.exp (t • M) :=
  (hasDerivAt_exp_smul_matrix_right M t).unique (hasDerivAt_exp_smul_matrix M t)

lemma exp_smul_mul_exp_neg_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (a : ℝ) : NormedSpace.exp (a • M) * NormedSpace.exp ((-a) • M) = 1 :=
  let : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  (NormedSpace.exp_add_of_commute (((Commute.refl M).smul_left a).smul_right (-a))).symm.trans
    (by rw [← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero])

lemma exp_smul_one_eq_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ℝ) :
    NormedSpace.exp (a • (1 : Matrix ι ι ℝ)) = Real.exp a • (1 : Matrix ι ι ℝ) := by
  let g : ℝ → Matrix ι ι ℝ := fun s ↦
    NormedSpace.exp ((-s * a) • (1 : Matrix ι ι ℝ)) * (Real.exp (s * a) • (1 : Matrix ι ι ℝ))
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ -x * a) (-a) s := by
      simpa using (hasDerivAt_id s).neg.mul_const a
    have hre : HasDerivAt (fun x : ℝ ↦ Real.exp (x * a)) (a * Real.exp (s * a)) s :=
      (((hasDerivAt_id s).mul_const a).exp).congr_deriv (by dsimp only [id_eq]; ring)
    have hd1 := (hasDerivAt_exp_smul_matrix (1 : Matrix ι ι ℝ) (-s * a)).scomp s hlin
    have hd2 := hre.smul_const (1 : Matrix ι ι ℝ)
    refine (hasDerivAt_matrix_mul hd1 hd2).congr_deriv ?_
    simp only [Function.comp_apply, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul, ← add_smul]
    rw [show Real.exp (s * a) * -a + a * Real.exp (s * a) = 0 by ring, zero_smul]
  have hg1 := is_const_of_deriv_eq_zero (fun u ↦ (hg_deriv u).differentiableAt)
    (fun u ↦ (hg_deriv u).deriv) 1 0
  dsimp [g] at hg1
  simp only [neg_zero, zero_mul, zero_smul, NormedSpace.exp_zero, Real.exp_zero, one_smul, neg_mul,
    one_mul] at hg1
  have hcancel := congrArg (NormedSpace.exp (a • (1 : Matrix ι ι ℝ)) * ·) hg1
  rwa [← Matrix.mul_assoc, exp_smul_mul_exp_neg_smul, Matrix.one_mul, Matrix.mul_one,
    eq_comm] at hcancel

lemma exp_smul_sub_scalar_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (c t : ℝ) :
    NormedSpace.exp (t • (M - c • 1)) = Real.exp (-t * c) • NormedSpace.exp (t • M) := by
  have hcomm : Commute (t • M) ((-t * c) • (1 : Matrix ι ι ℝ)) :=
    ((Commute.one_right M).smul_left t).smul_right (-t * c)
  have hexp_add : NormedSpace.exp (t • M + (-t * c) • (1 : Matrix ι ι ℝ)) =
      NormedSpace.exp (t • M) * NormedSpace.exp ((-t * c) • (1 : Matrix ι ι ℝ)) := by
    convert NormedSpace.exp_add_of_commute hcomm <;> rfl
  rw [show t • (M - c • (1 : Matrix ι ι ℝ)) = t • M + (-t * c) • (1 : Matrix ι ι ℝ) by
      ext i j; by_cases hij : i = j <;> simp [hij]; ring,
    hexp_add, exp_smul_one_eq_smul_one (-t * c), Matrix.mul_smul, Matrix.mul_one]

lemma exists_frobenius_norm_exp_smul_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHurwitzStable) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • M)‖ ≤ K * Real.exp (-α * t) := by
  obtain ⟨K₀, α, hK₀, hα, hdecay⟩ :=
    open scoped Matrix.Norms.L2Operator in hM.exists_l2_opNorm_exp_smul_le
  refine ⟨((Fintype.card ι : ℝ) + 1) * K₀, α, by positivity, hα, fun t ht ↦ ?_⟩
  have hsq :
      ‖NormedSpace.exp (t • M)‖ ^ 2 ≤ ((Fintype.card ι : ℝ) * K₀ * Real.exp (-α * t)) ^ 2 := by
    calc ‖NormedSpace.exp (t • M)‖ ^ 2
        = ∑ i : ι, ∑ j : ι,
            (NormedSpace.exp (t • M) i j) * (NormedSpace.exp (t • M) i j) := by
          rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      _ ≤ ∑ _i : ι, ∑ _j : ι, (K₀ * Real.exp (-α * t)) * (K₀ * Real.exp (-α * t)) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have h :=
            (Matrix.norm_apply_le_l2_opNorm (NormedSpace.exp (t • M)) i j).trans (hdecay t ht)
          have habs : NormedSpace.exp (t • M) i j * NormedSpace.exp (t • M) i j ≤
              ‖NormedSpace.exp (t • M) i j‖ * ‖NormedSpace.exp (t • M) i j‖ := by
            rw [Real.norm_eq_abs, ← sq, ← sq, sq_abs]
          nlinarith [norm_nonneg (NormedSpace.exp (t • M) i j)]
      _ = ((Fintype.card ι : ℝ) * K₀ * Real.exp (-α * t)) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hle1 : ‖NormedSpace.exp (t • M)‖ ≤ (Fintype.card ι : ℝ) * K₀ * Real.exp (-α * t) := by
    nlinarith [norm_nonneg (NormedSpace.exp (t • M)),
      mul_nonneg (mul_nonneg (Nat.cast_nonneg (Fintype.card ι)) hK₀.le) (Real.exp_pos (-α * t)).le]
  have hcard_le : (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) + 1 := by linarith
  exact hle1.trans (by gcongr)

private lemma root_charpoly_of_eig {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℝ) (w : ℂ) (v : m → ℂ) (hv : v ≠ 0)
    (heig : (B.map (algebraMap ℝ ℂ)) *ᵥ v = w • v) : aeval w B.charpoly = 0 := by
  rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly,
    ← Matrix.exists_mulVec_eq_zero_iff]
  exact ⟨v, hv, by rw [show Matrix.scalar m w = w • (1 : Matrix m m ℂ) by
      ext i j; by_cases hij : i = j <;> simp [hij],
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_self]⟩

lemma exists_strict_spectral_separator {r s : Type*} [Fintype r] [DecidableEq r]
    [Fintype s] [DecidableEq s] {A₁ : Matrix r r ℝ} {A₂ : Matrix s s ℝ} {θ : ℝ}
    (hA₁ : ∀ z : ℂ, aeval z A₁.charpoly = 0 → θ < z.re)
    (hA₂ : ∀ z : ℂ, aeval z A₂.charpoly = 0 → z.re ≤ θ) :
    ∃ θ' : ℝ, Matrix.IsHurwitzStable (-(A₁ - θ' • 1)) ∧ Matrix.IsHurwitzStable (A₂ - θ' • 1) := by
  let S₁ : Finset ℂ := (A₁.charpoly.map (algebraMap ℝ ℂ)).roots.toFinset
  have hmem_S₁ : ∀ z : ℂ, aeval z A₁.charpoly = 0 ↔ z ∈ S₁ := fun z ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic A₁ |>.map _).ne_zero,
      IsRoot.def, ← eval₂_eq_eval_map, ← aeval_def]
  obtain ⟨θ', _, hθ'_lt⟩ : ∃ θ' : ℝ, θ < θ' ∧ ∀ z : ℂ, aeval z A₁.charpoly = 0 → θ' < z.re := by
    by_cases hne : S₁.Nonempty
    · have hm : θ < S₁.inf' hne (fun z ↦ z.re) :=
        (Finset.lt_inf'_iff hne).mpr fun z hz ↦ hA₁ z ((hmem_S₁ z).mpr hz)
      exact ⟨(θ + S₁.inf' hne (fun z ↦ z.re)) / 2, by linarith, fun z hz ↦
        by have := Finset.inf'_le (fun w : ℂ ↦ w.re) ((hmem_S₁ z).mp hz); linarith⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨θ + 1, by linarith, fun z hz ↦ by have := (hmem_S₁ z).mp hz; simp [hne] at this⟩
  refine ⟨θ', ?_, ?_⟩
  · rw [Matrix.isHurwitzStable_iff_forall_eigenvector]; intro z v hv hmv
    rw [show (-(A₁ - θ' • 1)).map (algebraMap ℝ ℂ) =
        -(A₁.map (algebraMap ℝ ℂ) - (θ' : ℂ) • 1) by ext i j; by_cases hij : i = j <;> simp [hij],
      Matrix.neg_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hmv
    have hgt := hθ'_lt ((θ' : ℂ) - z) (root_charpoly_of_eig A₁ _ v hv (by
      ext i; have hi := congrFun hmv i
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hi ⊢
      linear_combination -hi))
    simp only [Complex.sub_re, Complex.ofReal_re] at hgt; linarith
  · rw [Matrix.isHurwitzStable_iff_forall_eigenvector]; intro z v hv hmv
    rw [show (A₂ - θ' • 1).map (algebraMap ℝ ℂ) = A₂.map (algebraMap ℝ ℂ) - (θ' : ℂ) • 1 by
        ext i j; by_cases hij : i = j <;> simp [hij],
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hmv
    have hle := hA₂ (z + (θ' : ℂ)) (root_charpoly_of_eig A₂ _ v hv (by
      ext i; have hi := congrFun hmv i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linear_combination hi))
    simp only [Complex.add_re, Complex.ofReal_re] at hle; linarith

lemma sylvester_eq_zero_of_hurwitz {r s : Type*} [Fintype r] [DecidableEq r]
    [Fintype s] [DecidableEq s] {M₁ : Matrix r r ℝ} {M₂ : Matrix s s ℝ}
    (hM₁ : Matrix.IsHurwitzStable M₁) (hM₂ : Matrix.IsHurwitzStable M₂) {Y : Matrix r s ℝ}
    (hY : M₁ * Y + Y * M₂ = 0) : Y = 0 := by
  let f : ℝ → Matrix r s ℝ := fun t ↦ NormedSpace.exp (t • M₁) * Y * NormedSpace.exp (t • M₂)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f 0 t := fun t ↦ by
    have hd1 := hasDerivAt_matrix_mul (hasDerivAt_exp_smul_matrix M₁ t) (hasDerivAt_const t Y)
    rw [Matrix.mul_zero, add_zero] at hd1
    refine (hasDerivAt_matrix_mul hd1 (hasDerivAt_exp_smul_matrix_right M₂ t)).congr_deriv ?_
    rw [show (M₁ * NormedSpace.exp (t • M₁) * Y) * NormedSpace.exp (t • M₂) +
        (NormedSpace.exp (t • M₁) * Y) * (NormedSpace.exp (t • M₂) * M₂) =
        NormedSpace.exp (t • M₁) * (M₁ * Y + Y * M₂) * NormedSpace.exp (t • M₂) by
      rw [← exp_smul_mul_comm M₁ t, exp_smul_mul_comm M₂ t]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc], hY, Matrix.mul_zero,
      Matrix.zero_mul]
  have hlim : Tendsto f atTop (𝓝 0) := by
    obtain ⟨K₁, α₁, _, hα₁, hd₁⟩ := exists_frobenius_norm_exp_smul_le hM₁
    obtain ⟨K₂, α₂, _, hα₂, hd₂⟩ := exists_frobenius_norm_exp_smul_le hM₂
    have hneg : -(α₁ + α₂) < 0 := by linarith
    have hlim0 : Tendsto (fun t : ℝ ↦ (K₁ * ‖Y‖ * K₂) * Real.exp (-(α₁ + α₂) * t))
        atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)).const_mul
        (K₁ * ‖Y‖ * K₂)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (g := fun t : ℝ ↦ (K₁ * ‖Y‖ * K₂) * Real.exp (-(α₁ + α₂) * t))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim0)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    calc ‖f t‖
        ≤ ‖NormedSpace.exp (t • M₁)‖ * ‖Y‖ * ‖NormedSpace.exp (t • M₂)‖ :=
          (Matrix.frobenius_norm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
      _ ≤ (K₁ * Real.exp (-α₁ * t)) * ‖Y‖ * (K₂ * Real.exp (-α₂ * t)) := by
          have := hd₁ t ht; have := hd₂ t ht; gcongr
      _ = (K₁ * ‖Y‖ * K₂) * Real.exp (-(α₁ + α₂) * t) := by
          rw [show -(α₁ + α₂) * t = -α₁ * t + -α₂ * t by ring, Real.exp_add]; ring
  exact tendsto_const_nhds_iff.mp (hlim.congr fun t ↦
    (is_const_of_deriv_eq_zero (fun u ↦ (hf_deriv u).differentiableAt)
      (fun u ↦ (hf_deriv u).deriv) t 0).trans (by simp [f]))

lemma exists_unique_sylvester_of_hurwitz {r s : Type*} [Fintype r] [DecidableEq r]
    [Fintype s] [DecidableEq s] {M₁ : Matrix r r ℝ} {M₂ : Matrix s s ℝ}
    (hM₁ : Matrix.IsHurwitzStable M₁) (hM₂ : Matrix.IsHurwitzStable M₂) (B : Matrix r s ℝ) :
    ∃! X : Matrix r s ℝ, M₁ * X + X * M₂ = B := by
  let L : Module.End ℝ (Matrix r s ℝ) :=
    { toFun := fun X ↦ M₁ * X + X * M₂,
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]; abel,
      map_smul' := fun c X ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, smul_add]; rfl }
  have hinj : Function.Injective L := fun X Y hXY ↦
    sub_eq_zero.mp (sylvester_eq_zero_of_hurwitz hM₁ hM₂
      (by simpa [L, Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_comm] using sub_eq_zero.mpr hXY))
  obtain ⟨X, hX⟩ := LinearMap.injective_iff_surjective.mp hinj B
  exact ⟨X, hX, fun Y hY ↦ hinj (hY.trans hX.symm)⟩

lemma frobenius_norm_le_of_transpose_mul_eq_one {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq r] {M : Matrix m r ℝ} (hM : Mᵀ * M = 1) : ‖M‖ ≤ ‖(1 : Matrix r r ℝ)‖ + 1 := by
  have h1 : ‖M‖ ^ 2 = (Fintype.card r : ℝ) := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul M, hM, Matrix.trace_one]
  have h2 : ‖(1 : Matrix r r ℝ)‖ ^ 2 = (Fintype.card r : ℝ) := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul (1 : Matrix r r ℝ), Matrix.transpose_one,
      Matrix.one_mul, Matrix.trace_one]
  nlinarith [norm_nonneg M, norm_nonneg (1 : Matrix r r ℝ)]

lemma isUnit_right_of_mul_eq_one {r : Type*} [Fintype r] [DecidableEq r]
    {M N : Matrix r r ℝ} (h : M * N = 1) : IsUnit N := by
  have hdet : M.det * N.det = 1 := by simpa [Matrix.det_mul] using congrArg Matrix.det h
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h0
  simp [h0] at hdet

lemma inv_eq_of_mul_eq_one {r : Type*} [Fintype r] [DecidableEq r]
    {M N : Matrix r r ℝ} (h : M * N = 1) : N⁻¹ = M := by
  have h1 := congrArg (· * N⁻¹) h
  rwa [Matrix.mul_assoc, Matrix.mul_nonsing_inv N
    ((Matrix.isUnit_iff_isUnit_det N).mp (isUnit_right_of_mul_eq_one h)),
    Matrix.mul_one, Matrix.one_mul, eq_comm] at h1

lemma mat_mul_inv {r : Type*} [Fintype r] [DecidableEq r] {M : Matrix r r ℝ}
    (hM : IsUnit M) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)

lemma mat_inv_mul {r : Type*} [Fintype r] [DecidableEq r] {M : Matrix r r ℝ}
    (hM : IsUnit M) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM)

lemma continuousOn_matrix_inv {r : Type*} [Fintype r] [DecidableEq r]
    {f : ℝ → Matrix r r ℝ} {s : Set ℝ} (hf : ContinuousOn f s) (hu : ∀ t ∈ s, IsUnit (f t)) :
    ContinuousOn (fun t ↦ (f t)⁻¹) s :=
  ContinuousOn.congr
    (((continuous_id.matrix_det.comp_continuousOn hf).inv₀ fun t ht ↦
        isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hu t ht))).smul
      (continuous_id.matrix_adjugate.comp_continuousOn hf))
    (fun _ _ ↦ by rw [Matrix.inv_def, Ring.inverse_eq_inv]; rfl)

lemma isUnit_of_ker_toEuclideanLin_eq_bot {r : Type*} [Fintype r] [DecidableEq r]
    {M : Matrix r r ℝ} (hker : LinearMap.ker M.toEuclideanLin = ⊥) : IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hv_mem : WithLp.toLp 2 v ∈ LinearMap.ker M.toEuclideanLin := by
    rw [LinearMap.mem_ker]; ext i; exact congrFun hv_ker i
  rw [hker, Submodule.mem_bot] at hv_mem
  apply hv_ne; ext i; exact congrArg (fun z : EuclideanSpace ℝ r ↦ z.ofLp i) hv_mem

lemma rank_eq_card_of_isUnit {r : Type*} [Fintype r] [DecidableEq r]
    {M : Matrix r r ℝ} (hM : IsUnit M) : M.rank = Fintype.card r := by
  refine (Matrix.rank_eq_card_iff_ker_toEuclideanLin_eq_bot M).mpr
    ((Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_)
  have hx0 : M *ᵥ x.ofLp = 0 := by
    ext i; exact congrArg (fun z : EuclideanSpace ℝ r ↦ z.ofLp i) (LinearMap.mem_ker.mp hx)
  have h0 := congrArg (fun v ↦ M⁻¹ *ᵥ v) hx0
  rw [Matrix.mulVec_mulVec, mat_inv_mul hM, Matrix.one_mulVec, Matrix.mulVec_zero] at h0
  ext i; exact congrFun h0 i

lemma norm_sub_stiefelPolarFactor_le_of_rank_eq {r : Type*} [Fintype r]
    [DecidableEq r] {Z : Matrix r r ℝ} (hrank : Z.rank = Fintype.card r) :
    ‖Z - Matrix.stiefelPolarFactor Z‖ ≤ ‖1 - Zᵀ * Z‖ := by
  obtain ⟨U_Z, V_Z, hUZ, hVZ, hVVt, hSVD, _⟩ :=
    Matrix.exists_thinSVD_of_card_le (le_refl (Fintype.card r)) Z
  let σ : Fin (Fintype.card r) → ℝ := fun k ↦ Z.toEuclideanLin.singularValues k
  have hUV_mem : U_Z * V_Zᵀ = Matrix.stiefelPolarFactor Z := by
    have h1 := Matrix.mul_transpose_mem_metricProjSet_stiefelMatrixSet hUZ hVZ hVVt
      (fun k ↦ Z.toEuclideanLin.singularValues_nonneg k) hSVD
    rwa [Matrix.metricProjSet_stiefelMatrixSet_eq_singleton_polarFactor hrank,
      Set.mem_singleton_iff] at h1
  have hdiff : Z - Matrix.stiefelPolarFactor Z =
      U_Z * (Matrix.diagonal (fun k ↦ σ k - 1) * V_Zᵀ) := by
    rw [← hUV_mem, hSVD]
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, mul_ite,
      zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_ite_eq']; simp [σ]; ring
  have h1mZtZ : 1 - Zᵀ * Z = V_Z * (Matrix.diagonal (fun k ↦ 1 - (σ k) ^ 2) * V_Zᵀ) := by
    have hZtZ : Zᵀ * Z =
        V_Z * (Matrix.diagonal (fun k : Fin (Fintype.card r) ↦ (σ k) ^ 2) * V_Zᵀ) := by
      have hUZtU : U_Zᵀ * U_Z = 1 := (Matrix.isOrthonormalCols_iff).mp hUZ
      calc Zᵀ * Z
          = ((U_Z * Matrix.diagonal σ) * V_Zᵀ)ᵀ * ((U_Z * Matrix.diagonal σ) * V_Zᵀ) := by
            rw [hSVD]
        _ = V_Z * (Matrix.diagonal σ * ((U_Zᵀ * U_Z) * (Matrix.diagonal σ * V_Zᵀ))) := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
              Matrix.mul_assoc]
        _ = V_Z * ((Matrix.diagonal σ * Matrix.diagonal σ) * V_Zᵀ) := by
            rw [hUZtU]; simp only [Matrix.one_mul, ← Matrix.mul_assoc]
        _ = V_Z * (Matrix.diagonal (fun k : Fin (Fintype.card r) ↦ (σ k) ^ 2) * V_Zᵀ) := by
            rw [Matrix.diagonal_mul_diagonal,
              show (fun i : Fin (Fintype.card r) ↦ σ i * σ i) =
                (fun k : Fin (Fintype.card r) ↦ (σ k) ^ 2) from funext fun k ↦ (sq (σ k)).symm]
    rw [hZtZ, ← hVVt]
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hsq : ‖Z - Matrix.stiefelPolarFactor Z‖ ^ 2 ≤ ‖1 - Zᵀ * Z‖ ^ 2 := by
    rw [hdiff, hUZ.frobenius_norm_mul_left_eq, hVZ.frobenius_norm_mul_transpose_right,
      h1mZtZ, hVZ.frobenius_norm_mul_left_eq, hVZ.frobenius_norm_mul_transpose_right,
      frobenius_norm_sq_diagonal, frobenius_norm_sq_diagonal]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hσk : 0 ≤ σ k := Z.toEuclideanLin.singularValues_nonneg k
    have hge1 : 1 ≤ |1 + σ k| := by rw [abs_of_nonneg (by linarith)]; linarith
    have h1 : |σ k - 1| ≤ |1 - (σ k) ^ 2| := by
      rw [show 1 - (σ k) ^ 2 = (1 - σ k) * (1 + σ k) by ring, abs_mul, abs_sub_comm]
      nlinarith [abs_nonneg (1 - σ k)]
    nlinarith [abs_nonneg (σ k - 1), abs_nonneg (1 - (σ k) ^ 2),
      sq_abs (σ k - 1), sq_abs (1 - (σ k) ^ 2)]
  nlinarith [norm_nonneg (Z - Matrix.stiefelPolarFactor Z), norm_nonneg (1 - Zᵀ * Z)]

lemma polarFactor_right_fac {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    {M : Matrix m r ℝ} (hcard : Fintype.card r ≤ Fintype.card m)
    (hrank : M.rank = Fintype.card r) :
    ∃ P : Matrix r r ℝ, M = Matrix.stiefelPolarFactor M * P := by
  classical
  obtain ⟨U_M, V_M, hUM, hVM, hVVt, hSVD, _⟩ := Matrix.exists_thinSVD_of_card_le hcard M
  have hUV : U_M * V_Mᵀ = Matrix.stiefelPolarFactor M := by
    have h1 := Matrix.mul_transpose_mem_metricProjSet_stiefelMatrixSet hUM hVM hVVt
      (fun k ↦ M.toEuclideanLin.singularValues_nonneg k) hSVD
    rwa [Matrix.metricProjSet_stiefelMatrixSet_eq_singleton_polarFactor hrank,
      Set.mem_singleton_iff] at h1
  let D : Matrix (Fin (Fintype.card r)) (Fin (Fintype.card r)) ℝ :=
    Matrix.diagonal fun k : Fin (Fintype.card r) ↦ M.toEuclideanLin.singularValues k
  refine ⟨V_M * D * V_Mᵀ, ?_⟩
  rw [← hUV, Matrix.mul_assoc, ← Matrix.mul_assoc V_Mᵀ (V_M * D), ← Matrix.mul_assoc V_Mᵀ V_M D,
    (Matrix.isOrthonormalCols_iff).mp hVM, Matrix.one_mul, hSVD, Matrix.mul_assoc]

lemma isUnit_and_norm_inv_of_norm_one_sub_le_half {r : Type*} [Fintype r] [DecidableEq r]
    {M : Matrix r r ℝ} (hM : ‖1 - M‖ ≤ 1 / 2) :
    IsUnit M ∧ ‖M⁻¹‖ ≤ 2 * (‖(1 : Matrix r r ℝ)‖ + 1) := by
  have hlower : ∀ x : EuclideanSpace ℝ r, (1 / 2 : ℝ) * ‖x‖ ≤ ‖M.toEuclideanLin x‖ := fun x ↦ by
    have h1 := ((Matrix.norm_toEuclideanLin_le_spectralNorm (1 - M) x).trans
      (mul_le_mul_of_nonneg_right (Matrix.spectralNorm_le_frobenius_norm (1 - M))
        (norm_nonneg x))).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg x))
    have h2 := norm_add_le (M.toEuclideanLin x) (x - M.toEuclideanLin x)
    rw [add_sub_cancel, show x - M.toEuclideanLin x = (1 - M).toEuclideanLin x by
      ext i; change x.ofLp i - (M *ᵥ x.ofLp) i = ((1 - M) *ᵥ x.ofLp) i
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]] at h2; linarith
  have hunit : IsUnit M := isUnit_of_ker_toEuclideanLin_eq_bot
    ((Submodule.eq_bot_iff _).mpr fun x hx ↦ norm_eq_zero.mp (by
      have := hlower x; rw [LinearMap.mem_ker.mp hx, norm_zero] at this
      linarith [norm_nonneg x]))
  have hspec : Matrix.spectralNorm M⁻¹ ≤ 2 := by
    rw [Matrix.spectralNorm_le_iff (by positivity)]; intro y
    have hlow := hlower (M⁻¹.toEuclideanLin y)
    rw [show M.toEuclideanLin (M⁻¹.toEuclideanLin y) = y by
      ext i; change (M *ᵥ (M⁻¹ *ᵥ y.ofLp)) i = y.ofLp i
      rw [Matrix.mulVec_mulVec, mat_mul_inv hunit, Matrix.one_mulVec]] at hlow
    linarith
  refine ⟨hunit, ?_⟩
  rw [← Matrix.mul_one M⁻¹]
  exact (Matrix.frobenius_norm_mul_le_spectralNorm_mul M⁻¹ 1).trans
    (by nlinarith [norm_nonneg (1 : Matrix r r ℝ), hspec])

lemma stiefel_transpose_mul {m r : Type*} [Fintype m] [DecidableEq r]
    {M : Matrix m r ℝ} (hM : M ∈ Matrix.stiefelMatrixSet m r) : Mᵀ * M = 1 :=
  (Matrix.isOrthonormalCols_iff).mp (Matrix.mem_stiefelMatrixSet_iff.mp hM)

lemma frobenius_norm_transpose_mul_le {m r k : Type*} [Fintype m] [Fintype r] [Fintype k]
    (A : Matrix m r ℝ) (B : Matrix m k ℝ) : ‖Aᵀ * B‖ ≤ ‖A‖ * ‖B‖ :=
  (Matrix.frobenius_norm_mul Aᵀ B).trans_eq (by rw [Matrix.frobenius_norm_transpose])

lemma transpose_mul_gram_eq {n r s : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    [DecidableEq r] [Fintype s] {U₁ : Matrix n r ℝ} {U₂ : Matrix n s ℝ}
    (hsum : U₁ * U₁ᵀ + U₂ * U₂ᵀ = 1) {M : Matrix n r ℝ} (hM : Mᵀ * M = 1) :
    (U₁ᵀ * M)ᵀ * (U₁ᵀ * M) = 1 - (U₂ᵀ * M)ᵀ * (U₂ᵀ * M) := by
  calc (U₁ᵀ * M)ᵀ * (U₁ᵀ * M)
      = Mᵀ * (U₁ * U₁ᵀ) * M := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = Mᵀ * (1 - U₂ * U₂ᵀ) * M := by rw [← eq_sub_of_add_eq hsum]
    _ = 1 - (U₂ᵀ * M)ᵀ * (U₂ᵀ * M) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hM,
          Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

lemma isUnit_of_norm_one_sub_transpose_mul_le_half {r : Type*} [Fintype r] [DecidableEq r]
    {Z : Matrix r r ℝ} (hZ : ‖1 - Zᵀ * Z‖ ≤ 1 / 2) : IsUnit Z := by
  obtain ⟨hZtZ, _⟩ := isUnit_and_norm_inv_of_norm_one_sub_le_half hZ
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, IsUnit.mul_iff] at hZtZ
  exact (Matrix.isUnit_iff_isUnit_det Z).mpr hZtZ.2

lemma hasDerivWithinAt_quot_of_isUnit_bounded {r s : Type*} [Fintype r] [DecidableEq r]
    [Finite s] {X₁ : ℝ → Matrix r r ℝ} {X₂ : ℝ → Matrix s r ℝ}
    {X₁' : ℝ → Matrix r r ℝ} {X₂' : ℝ → Matrix s r ℝ} {S : Set ℝ} {C_inv : ℝ}
    (hX₁ : ∀ t ∈ S, HasDerivWithinAt X₁ (X₁' t) S t)
    (hX₂ : ∀ t ∈ S, HasDerivWithinAt X₂ (X₂' t) S t)
    (hunit : ∀ t ∈ S, IsUnit (X₁ t)) (hinv_bound : ∀ t ∈ S, ‖(X₁ t)⁻¹‖ ≤ C_inv) :
    ∀ t ∈ S, HasDerivWithinAt (fun u ↦ X₂ u * (X₁ u)⁻¹)
      (X₂' t * (X₁ t)⁻¹ - (X₂ t * (X₁ t)⁻¹) * X₁' t * (X₁ t)⁻¹) S t := by
  let : Fintype s := Fintype.ofFinite s
  intro t ht
  have hC : 0 ≤ C_inv := (norm_nonneg _).trans (hinv_bound t ht)
  have hinv_diff : ∀ u ∈ S,
      (X₁ u)⁻¹ - (X₁ t)⁻¹ = -(X₁ u)⁻¹ * (X₁ u - X₁ t) * (X₁ t)⁻¹ := fun u hu ↦ by
    have h0 : (X₁ u)⁻¹ * (X₁ t * (X₁ t)⁻¹) - ((X₁ u)⁻¹ * X₁ u) * (X₁ t)⁻¹ =
        -(X₁ u)⁻¹ * (X₁ u - X₁ t) * (X₁ t)⁻¹ := by
      simp only [Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    rwa [mat_mul_inv (hunit t ht), mat_inv_mul (hunit u hu), Matrix.mul_one, Matrix.one_mul] at h0
  have hinv_cont : ContinuousWithinAt (fun u ↦ (X₁ u)⁻¹) S t := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (g := fun u : ℝ ↦ C_inv ^ 2 * ‖X₁ u - X₁ t‖) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using
        (tendsto_iff_norm_sub_tendsto_zero.mp (hX₁ t ht).continuousWithinAt).const_mul (C_inv ^ 2)))
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [hinv_diff u hu, show C_inv ^ 2 * ‖X₁ u - X₁ t‖ = (C_inv * ‖X₁ u - X₁ t‖) * C_inv by ring]
    exact ((Matrix.frobenius_norm_mul _ _).trans
      (mul_le_mul_of_nonneg_right
        ((Matrix.frobenius_norm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (by rw [norm_neg]; exact hinv_bound u hu) (norm_nonneg _)))
        (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (hinv_bound t ht) (by positivity))
  let Y : ℝ → Matrix s r ℝ := fun u ↦ X₂ u * (X₁ u)⁻¹
  have hYc := (tendsto_matrix_mul (hX₂ t ht).continuousWithinAt hinv_cont).mono_left
    (nhdsWithin_mono t (Set.sdiff_subset : S \ {t} ⊆ S))
  have ht_slope : Tendsto (slope Y t) (𝓝[S \ {t}] t)
      (𝓝 (X₂' t * (X₁ t)⁻¹ - Y t * X₁' t * (X₁ t)⁻¹)) :=
    ((tendsto_matrix_mul (hasDerivWithinAt_iff_tendsto_slope.mp (hX₂ t ht)) tendsto_const_nhds).sub
      (tendsto_matrix_mul (tendsto_matrix_mul hYc
        (hasDerivWithinAt_iff_tendsto_slope.mp (hX₁ t ht))) tendsto_const_nhds)).congr'
        (eventuallyEq_nhdsWithin_of_eqOn fun u hu ↦ by
          simp only [slope_def_module, Y]
          rw [show X₂ u * (X₁ u)⁻¹ - X₂ t * (X₁ t)⁻¹ =
              (X₂ u - X₂ t) * (X₁ t)⁻¹ + X₂ u * ((X₁ u)⁻¹ - (X₁ t)⁻¹) by
            rw [Matrix.sub_mul, Matrix.mul_sub]; abel, hinv_diff u hu.1]
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul,
            Matrix.mul_assoc, sub_eq_add_neg, smul_add, Matrix.add_mul, Matrix.mul_add]
          module)
  exact hasDerivWithinAt_iff_tendsto_slope.mpr (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr
    fun j ↦ (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht_slope i) j))

/-- Bundled spectral-gap block decomposition and Sylvester intertwiner for `A`. -/
structure OjaSpectralDecomp {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] (A : Matrix n n ℝ) where
  /-- Principal Stiefel equilibrium basis `U_* ∈ U(A, r)`. -/
  Ustar : Matrix n r ℝ
  hUstar : Ustar ∈ ojaPrincipalSet A
  /-- Orthonormal complement basis `U_⊥` spanning the orthogonal complement of `U_*`. -/
  Up : Matrix n (Fin (Fintype.card n - Fintype.card r)) ℝ
  hUp : Up.IsOrthonormalCols
  horth : Ustarᵀ * Up = 0
  hsum : Ustar * Ustarᵀ + Up * Upᵀ = 1
  /-- Strict real spectral separator `θ'` between dominant and complementary eigenvalues. -/
  θ' : ℝ
  hH₁ : Matrix.IsHurwitzStable (-(Ustarᵀ * A * Ustar - θ' • 1))
  hH₂ : Matrix.IsHurwitzStable (Upᵀ * A * Up - θ' • 1)
  /-- Unique Sylvester intertwiner `X` coupling the off-diagonal block `U_*ᵀ A U_⊥`. -/
  X : Matrix r (Fin (Fintype.card n - Fintype.card r)) ℝ
  hSylv : Ustarᵀ * A * Up + X * (Upᵀ * A * Up) = (Ustarᵀ * A * Ustar) * X
  /-- Exponential prefactor for the shifted dominant block `-(U_*ᵀ A U_* - θ' I)`. -/
  K₁ : ℝ
  /-- Exponential decay rate for the shifted dominant block. -/
  α₁ : ℝ
  hK₁ : 0 < K₁
  hα₁ : 0 < α₁
  hdecay₁ : ∀ t : ℝ, 0 ≤ t →
    ‖NormedSpace.exp (t • -(Ustarᵀ * A * Ustar - θ' • 1))‖ ≤ K₁ * Real.exp (-α₁ * t)
  /-- Exponential prefactor for the shifted complementary block `U_⊥ᵀ A U_⊥ - θ' I`. -/
  K₂ : ℝ
  /-- Exponential decay rate for the shifted complementary block. -/
  α₂ : ℝ
  hK₂ : 0 < K₂
  hα₂ : 0 < α₂
  hdecay₂ : ∀ t : ℝ, 0 ≤ t →
    ‖NormedSpace.exp (t • (Upᵀ * A * Up - θ' • 1))‖ ≤ K₂ * Real.exp (-α₂ * t)

lemma exists_ojaSpectralDecomp {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {A : Matrix n n ℝ}
    (hgap : ojaSpectralGap A (Fintype.card r)) : Nonempty (OjaSpectralDecomp (r := r) A) := by
  obtain ⟨Ustar, hUstar⟩ := ojaPrincipalSet_nonempty_of_spectralGap hgap
  obtain ⟨Up, hUp, horth, hsum⟩ := Matrix.exists_isOrthonormalCols_compl_of_fintype
    (Matrix.mem_stiefelMatrixSet_iff.mp hUstar.1.1)
  obtain ⟨_, θ, _, hdom, htail⟩ :=
    (mem_ojaPrincipalSet_iff_compl_charpoly hUp horth hsum).mp hUstar
  obtain ⟨θ', hH₁, hH₂⟩ := exists_strict_spectral_separator hdom htail
  obtain ⟨X, hSylv0, _⟩ := exists_unique_sylvester_of_hurwitz hH₁ hH₂ (-(Ustarᵀ * A * Up))
  obtain ⟨K₁, α₁, hK₁, hα₁, hdecay₁⟩ := exists_frobenius_norm_exp_smul_le hH₁
  obtain ⟨K₂, α₂, hK₂, hα₂, hdecay₂⟩ := exists_frobenius_norm_exp_smul_le hH₂
  have hSylv : Ustarᵀ * A * Up + X * (Upᵀ * A * Up) = (Ustarᵀ * A * Ustar) * X := by
    have hcancel : (-(Ustarᵀ * A * Ustar - θ' • 1)) * X + X * (Upᵀ * A * Up - θ' • 1) =
        (-(Ustarᵀ * A * Ustar)) * X + X * (Upᵀ * A * Up) := by
      simp only [neg_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul]
      abel
    rw [hcancel] at hSylv0
    have hneg := congrArg Neg.neg hSylv0
    simp only [neg_add, Matrix.neg_mul, neg_neg] at hneg
    calc Ustarᵀ * A * Up + X * (Upᵀ * A * Up)
        = (Ustarᵀ * A * Ustar) * X + -(X * (Upᵀ * A * Up)) + X * (Upᵀ * A * Up) := by
          rw [← hneg, add_comm]
      _ = (Ustarᵀ * A * Ustar) * X := by rw [← sub_eq_add_neg, sub_add_cancel]
  exact ⟨⟨Ustar, hUstar, Up, hUp, horth, hsum, θ', hH₁, hH₂, X, hSylv,
    K₁, α₁, hK₁, hα₁, hdecay₁, K₂, α₂, hK₂, hα₂, hdecay₂⟩⟩

/-- Sylvester-decoupled dominant coordinate `X₁(M) = U_*ᵀ M + X (U_⊥ᵀ M)`. -/
def OjaSpectralDecomp.coord₁ {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {A : Matrix n n ℝ} (d : OjaSpectralDecomp (r := r) A)
    (M : Matrix n r ℝ) : Matrix r r ℝ := d.Ustarᵀ * M + d.X * (d.Upᵀ * M)

@[simp]
lemma OjaSpectralDecomp.coord₁_apply {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {A : Matrix n n ℝ} (d : OjaSpectralDecomp (r := r) A)
    (M : Matrix n r ℝ) : d.coord₁ M = d.Ustarᵀ * M + d.X * (d.Upᵀ * M) := by rfl

lemma OjaSpectralDecomp.coord₁_right_mul {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {A : Matrix n n ℝ}
    (d : OjaSpectralDecomp (r := r) A) (M : Matrix n r ℝ) (P : Matrix r r ℝ) :
    d.coord₁ (M * P) = d.coord₁ M * P := by
  dsimp [OjaSpectralDecomp.coord₁]; simp only [Matrix.add_mul, Matrix.mul_assoc]

lemma OjaSpectralDecomp.Up_mul_Ustar {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {A : Matrix n n ℝ}
    (d : OjaSpectralDecomp (r := r) A) : d.Upᵀ * d.Ustar = 0 := by
  simpa [Matrix.transpose_mul] using congrArg Matrix.transpose d.horth

lemma OjaSpectralDecomp.coord₂_mul_A {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {A : Matrix n n ℝ}
    (d : OjaSpectralDecomp (r := r) A) (M : Matrix n r ℝ) :
    d.Upᵀ * (A * M) = (d.Upᵀ * A * d.Up) * (d.Upᵀ * M) := by
  have hUpAU : d.Upᵀ * A * d.Ustar = 0 := by
    rw [Matrix.mul_assoc, mul_eq_mul_transpose_mul_of_mem_ojaEquilibriumSet d.hUstar.1,
      ← Matrix.mul_assoc d.Upᵀ d.Ustar, d.Up_mul_Ustar, Matrix.zero_mul]
  calc d.Upᵀ * (A * M)
      = d.Upᵀ * (A * ((d.Ustar * d.Ustarᵀ + d.Up * d.Upᵀ) * M)) := by rw [d.hsum, Matrix.one_mul]
    _ = (d.Upᵀ * A * d.Ustar) * (d.Ustarᵀ * M) + (d.Upᵀ * A * d.Up) * (d.Upᵀ * M) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = (d.Upᵀ * A * d.Up) * (d.Upᵀ * M) := by rw [hUpAU, Matrix.zero_mul, zero_add]

lemma OjaSpectralDecomp.coord₁_mul_A {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {A : Matrix n n ℝ}
    (d : OjaSpectralDecomp (r := r) A) (M : Matrix n r ℝ) :
    d.coord₁ (A * M) = (d.Ustarᵀ * A * d.Ustar) * d.coord₁ M := by
  have h1 : d.Ustarᵀ * (A * M) =
      (d.Ustarᵀ * A * d.Ustar) * (d.Ustarᵀ * M) + (d.Ustarᵀ * A * d.Up) * (d.Upᵀ * M) := by
    calc d.Ustarᵀ * (A * M)
        = d.Ustarᵀ * (A * ((d.Ustar * d.Ustarᵀ + d.Up * d.Upᵀ) * M)) := by
          rw [d.hsum, Matrix.one_mul]
      _ = (d.Ustarᵀ * A * d.Ustar) * (d.Ustarᵀ * M) + (d.Ustarᵀ * A * d.Up) * (d.Upᵀ * M) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  dsimp [OjaSpectralDecomp.coord₁]
  rw [h1, d.coord₂_mul_A, ← Matrix.mul_assoc d.X (d.Upᵀ * A * d.Up) (d.Upᵀ * M),
    add_assoc (d.Ustarᵀ * A * d.Ustar * (d.Ustarᵀ * M)),
    ← Matrix.add_mul, d.hSylv, Matrix.mul_add,
    ← Matrix.mul_assoc (d.Ustarᵀ * A * d.Ustar) d.X]

/-- Continuous linear map realizing `OjaSpectralDecomp.coord₁`. -/
noncomputable def OjaSpectralDecomp.coord₁CLM {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {A : Matrix n n ℝ}
    (d : OjaSpectralDecomp (r := r) A) : Matrix n r ℝ →L[ℝ] Matrix r r ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := d.coord₁,
      map_add' := fun M N ↦ by dsimp [OjaSpectralDecomp.coord₁]; simp only [Matrix.mul_add]; abel,
      map_smul' := fun c M ↦ by
        dsimp [OjaSpectralDecomp.coord₁]; simp only [Matrix.mul_smul, smul_add] }

@[simp]
lemma OjaSpectralDecomp.coord₁CLM_apply {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {A : Matrix n n ℝ}
    (d : OjaSpectralDecomp (r := r) A) (M : Matrix n r ℝ) :
    d.coord₁CLM M = d.coord₁ M := by rfl

lemma OjaSpectralDecomp.norm_compl_le_mul_infDist {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {A : Matrix n n ℝ}
    (d : OjaSpectralDecomp (r := r) A) (M : Matrix n r ℝ) :
    ‖d.Upᵀ * M‖ ≤ (‖d.Up‖ + 1) * Metric.infDist M (ojaPrincipalSet A) := by
  have : Nonempty (ojaPrincipalSet (r := r) A) := ⟨⟨d.Ustar, d.hUstar⟩⟩
  rw [Metric.infDist_eq_iInf, Real.mul_iInf_of_nonneg (by positivity)]
  refine le_ciInf fun ⟨V, hV⟩ ↦ ?_
  obtain ⟨W, _, rfl⟩ := exists_orthogonal_mul_eq_of_mem_ojaPrincipalSet d.hUstar hV
  rw [show d.Upᵀ * M = d.Upᵀ * (M - d.Ustar * W) by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, d.Up_mul_Ustar, Matrix.zero_mul, sub_zero]]
  exact (frobenius_norm_transpose_mul_le _ _).trans (by rw [dist_eq_norm]; gcongr; linarith)

lemma oja_quot_exp_decay_on_Ico {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {A : Matrix n n ℝ} {ε : ℝ} (hε : 0 < ε)
    (d : OjaSpectralDecomp (r := r) A) {U : ℝ → Matrix n r ℝ}
    (hU_deriv : ∀ u ≥ 0, HasDerivWithinAt U (ojaVecField A ε (U u)) (Set.Ici 0) u)
    {T C_inv : ℝ} (hunit_Ico : ∀ u ∈ Set.Ico 0 T, IsUnit (d.coord₁ (U u)))
    (hinv_Ico : ∀ u ∈ Set.Ico 0 T, ‖(d.coord₁ (U u))⁻¹‖ ≤ C_inv) :
    ∀ u ∈ Set.Ico 0 T, ‖(d.Upᵀ * U u) * (d.coord₁ (U u))⁻¹‖ ≤
      (d.K₂ * d.K₁) * Real.exp (-((d.α₁ + d.α₂) / ε) * u) *
        ‖(d.Upᵀ * U 0) * (d.coord₁ (U 0))⁻¹‖ := by
  let s := Fin (Fintype.card n - Fintype.card r)
  let A₁ : Matrix r r ℝ := d.Ustarᵀ * A * d.Ustar
  let A₂ : Matrix s s ℝ := d.Upᵀ * A * d.Up
  intro u hu
  let X₁ : ℝ → Matrix r r ℝ := fun v ↦ d.coord₁ (U v)
  let X₂ : ℝ → Matrix s r ℝ := fun v ↦ d.Upᵀ * U v
  let C_mat : ℝ → Matrix r r ℝ := fun v ↦ (U v)ᵀ * A * U v
  have hX₁_deriv : ∀ v ∈ Set.Ico 0 T,
      HasDerivWithinAt X₁ (ε⁻¹ • (A₁ * X₁ v - X₁ v * C_mat v)) (Set.Ico 0 T) v := fun v hv ↦ by
    refine (d.coord₁CLM.hasFDerivAt.comp_hasDerivWithinAt v
      ((hU_deriv v hv.1).mono fun _ (h : _ ∈ Set.Ico 0 T) ↦ h.1)).congr_deriv ?_
    change d.coord₁CLM (ojaVecField A ε (U v)) = ε⁻¹ • (A₁ * X₁ v - X₁ v * C_mat v)
    rw [ojaVecField_eq_sub, d.coord₁CLM.map_smul]; congr 1
    change d.coord₁ (A * U v - U v * C_mat v) = _
    rw [show d.coord₁ (A * U v - U v * C_mat v) = d.coord₁ (A * U v) - d.coord₁ (U v * C_mat v) by
      dsimp [OjaSpectralDecomp.coord₁]; simp only [Matrix.mul_sub, sub_add_sub_comm],
      d.coord₁_mul_A, d.coord₁_right_mul]
  let L₂ : Matrix n r ℝ →L[ℝ] Matrix s r ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ d.Upᵀ * M, map_add' := fun M N ↦ Matrix.mul_add d.Upᵀ M N,
        map_smul' := fun c M ↦ Matrix.mul_smul d.Upᵀ c M }
  have hX₂_deriv : ∀ v ∈ Set.Ico 0 T,
      HasDerivWithinAt X₂ (ε⁻¹ • (A₂ * X₂ v - X₂ v * C_mat v)) (Set.Ico 0 T) v := fun v hv ↦ by
    refine (L₂.hasFDerivAt.comp_hasDerivWithinAt v
      ((hU_deriv v hv.1).mono fun _ (h : _ ∈ Set.Ico 0 T) ↦ h.1)).congr_deriv ?_
    change L₂ (ojaVecField A ε (U v)) = ε⁻¹ • (A₂ * X₂ v - X₂ v * C_mat v)
    rw [ojaVecField_eq_sub, L₂.map_smul]; congr 1
    change d.Upᵀ * (A * U v - U v * C_mat v) = _
    rw [Matrix.mul_sub, d.coord₂_mul_A]
    dsimp [A₂, X₂]; rw [Matrix.mul_assoc d.Upᵀ A d.Up, Matrix.mul_assoc d.Upᵀ,
      Matrix.mul_assoc d.Upᵀ (U v) (C_mat v)]
  let Y : ℝ → Matrix s r ℝ := fun v ↦ X₂ v * (X₁ v)⁻¹
  have hY_deriv := hasDerivWithinAt_quot_of_isUnit_bounded hX₁_deriv hX₂_deriv hunit_Ico hinv_Ico
  let Z_lin : ℝ → Matrix s r ℝ := fun v ↦
    NormedSpace.exp ((-v / ε) • A₂) * Y v * NormedSpace.exp ((v / ε) • A₁)
  have hZ_deriv : ∀ v ∈ Set.Ico 0 T, HasDerivWithinAt Z_lin 0 (Set.Ico 0 T) v := fun v hv ↦ by
    have hexp₂ : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s / ε) • A₂))
        (-(ε⁻¹ • (A₂ * NormedSpace.exp ((-v / ε) • A₂)))) v := by
      convert ((hasDerivAt_exp_smul_matrix A₂ (-(v * ε⁻¹))).scomp v (by simpa [neg_div,
        div_eq_mul_inv] using ((hasDerivAt_id v).neg.mul_const ε⁻¹))).congr_deriv
        (show (-1 * ε⁻¹) • (A₂ * NormedSpace.exp (-(v * ε⁻¹) • A₂)) =
          -(ε⁻¹ • (A₂ * NormedSpace.exp ((-v / ε) • A₂))) by
          simp only [neg_mul, one_mul, neg_smul, div_eq_mul_inv]) using 1
      · rfl
      · ext s_1; simp only [Function.comp_apply, div_eq_mul_inv, ← neg_mul]
    have hexp₁ := ((hasDerivAt_exp_smul_matrix_right A₁ (v / ε)).scomp v (by simpa [div_eq_mul_inv]
      using ((hasDerivAt_id v).mul_const ε⁻¹))).congr_deriv
      (show (1 * ε⁻¹) • (NormedSpace.exp ((v / ε) • A₁) * A₁) =
        ε⁻¹ • (NormedSpace.exp ((v / ε) • A₁) * A₁) by rw [one_mul])
    refine (hasDerivWithinAt_matrix_mul
      (hasDerivWithinAt_matrix_mul (hexp₂.hasDerivWithinAt (s := Set.Ico 0 T)) (hY_deriv v hv))
      (hexp₁.hasDerivWithinAt (s := Set.Ico 0 T))).congr_deriv ?_
    rw [show ε⁻¹ • (A₂ * X₂ v - X₂ v * C_mat v) * (X₁ v)⁻¹ -
        Y v * (ε⁻¹ • (A₁ * X₁ v - X₁ v * C_mat v)) * (X₁ v)⁻¹ =
        ε⁻¹ • (A₂ * Y v - Y v * A₁) by
      dsimp [Y]; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
        ← smul_sub, Matrix.mul_assoc]
      rw [mat_mul_inv (hunit_Ico v hv), Matrix.mul_one, ← Matrix.mul_assoc (X₁ v)⁻¹ (X₁ v),
        mat_inv_mul (hunit_Ico v hv), Matrix.one_mul]; congr 1; abel]
    dsimp [Y]
    simp only [div_eq_mul_inv, neg_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul,
      Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [exp_smul_mul_comm A₁ (v * ε⁻¹), smul_sub,
      ← Matrix.mul_assoc (NormedSpace.exp (-(v * ε⁻¹) • A₂)) A₂,
      exp_smul_mul_comm A₂ _]
    simp only [Matrix.mul_assoc]; abel
  have hZ_const : Z_lin u = Y 0 := by
    simpa [Z_lin] using (convex_Ico 0 T).is_const_of_fderivWithin_eq_zero
      (fun v hv ↦ (hZ_deriv v hv).differentiableWithinAt)
      (fun v hv ↦ ((hZ_deriv v hv).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ico 0 T v hv)).trans
        (@ContinuousLinearMap.toSpanSingleton_zero ℝ _ (Matrix s r ℝ) _ _ _ _ _))
      hu ⟨le_rfl, hu.1.trans_lt hu.2⟩
  have hY_shift : Y u = NormedSpace.exp ((u / ε) • (A₂ - d.θ' • 1)) * Y 0 *
      NormedSpace.exp ((u / ε) • -(A₁ - d.θ' • 1)) := by
    have hY_eq : Y u = NormedSpace.exp ((u / ε) • A₂) * Y 0 * NormedSpace.exp ((-u / ε) • A₁) := by
      have h1 := congrArg (fun M ↦ NormedSpace.exp ((u / ε) • A₂) * M *
        NormedSpace.exp ((-u / ε) • A₁)) hZ_const
      dsimp [Z_lin] at h1
      rw [show (-u / ε) = -(u / ε) by ring,
        show NormedSpace.exp ((u / ε) • A₂) * (NormedSpace.exp (-(u / ε) • A₂) * Y u *
            NormedSpace.exp ((u / ε) • A₁)) * NormedSpace.exp (-(u / ε) • A₁) =
            (NormedSpace.exp ((u / ε) • A₂) * NormedSpace.exp (-(u / ε) • A₂)) * Y u *
            (NormedSpace.exp ((u / ε) • A₁) * NormedSpace.exp (-(u / ε) • A₁)) by
          simp only [Matrix.mul_assoc],
        exp_smul_mul_exp_neg_smul, exp_smul_mul_exp_neg_smul, Matrix.one_mul,
        Matrix.mul_one, ← show (-u / ε) = -(u / ε) by ring] at h1
      exact h1
    have hA₂_eq : NormedSpace.exp ((u / ε) • (A₂ - d.θ' • 1)) =
        Real.exp (-(u / ε) * d.θ') • NormedSpace.exp ((u / ε) • A₂) :=
      exp_smul_sub_scalar_one A₂ d.θ' (u / ε)
    have hA₁_eq : NormedSpace.exp ((u / ε) • -(A₁ - d.θ' • 1)) =
        Real.exp ((u / ε) * d.θ') • NormedSpace.exp ((-u / ε) • A₁) := by
      rw [show (u / ε) • -(A₁ - d.θ' • (1 : Matrix r r ℝ)) = (-u / ε) • (A₁ - d.θ' • 1) by
          rw [neg_div, neg_smul, smul_neg],
        exp_smul_sub_scalar_one]
      congr 2; ring
    rw [hA₂_eq, hA₁_eq, hY_eq]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Real.exp_add]
    rw [show (u / ε) * d.θ' + -(u / ε) * d.θ' = 0 by ring, Real.exp_zero, one_smul]
  change ‖Y u‖ ≤ (d.K₂ * d.K₁) * Real.exp (-((d.α₁ + d.α₂) / ε) * u) * ‖Y 0‖
  rw [hY_shift]
  have hdec2 := d.hdecay₂ (u / ε) (div_nonneg hu.1 hε.le)
  have hdec1 := d.hdecay₁ (u / ε) (div_nonneg hu.1 hε.le)
  have hrhs_nn : 0 ≤ d.K₂ * Real.exp (-d.α₂ * (u / ε)) * ‖Y 0‖ :=
    mul_nonneg (mul_nonneg d.hK₂.le (Real.exp_pos _).le) (norm_nonneg _)
  calc ‖NormedSpace.exp ((u / ε) • (A₂ - d.θ' • 1)) * Y 0 *
        NormedSpace.exp ((u / ε) • -(A₁ - d.θ' • 1))‖
      ≤ ‖NormedSpace.exp ((u / ε) • (A₂ - d.θ' • 1))‖ * ‖Y 0‖ *
          ‖NormedSpace.exp ((u / ε) • -(A₁ - d.θ' • 1))‖ :=
        (Matrix.frobenius_norm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
    _ ≤ (d.K₂ * Real.exp (-d.α₂ * (u / ε))) * ‖Y 0‖ *
          (d.K₁ * Real.exp (-d.α₁ * (u / ε))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hdec2 (norm_nonneg _)) hdec1
          (norm_nonneg _) hrhs_nn
    _ = (d.K₂ * d.K₁) * Real.exp (-((d.α₁ + d.α₂) / ε) * u) * ‖Y 0‖ := by
        rw [show -((d.α₁ + d.α₂) / ε) * u = -d.α₂ * (u / ε) + -d.α₁ * (u / ε) by ring,
          Real.exp_add]; ring

lemma inv_coord₁_of_small_coord₂ {n r s : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] [Fintype s] {Ustar : Matrix n r ℝ}
    {Up : Matrix n s ℝ} (hUstar : Ustar.IsOrthonormalCols)
    (hsum : Ustar * Ustarᵀ + Up * Upᵀ = 1) (X : Matrix r s ℝ) :
    ∃ η₀ C_inv : ℝ, 0 < η₀ ∧ η₀ ≤ 1 / 2 ∧ 0 < C_inv ∧
      ∀ M ∈ Matrix.stiefelMatrixSet n r, ‖Upᵀ * M‖ ≤ η₀ →
        IsUnit (Ustarᵀ * M + X * (Upᵀ * M)) ∧ ‖(Ustarᵀ * M + X * (Upᵀ * M))⁻¹‖ ≤ C_inv := by
  let C_id : ℝ := ‖(1 : Matrix r r ℝ)‖ + 1
  let η₀ : ℝ := min (1 / 2) (1 / (4 * C_id ^ 3 * (‖X‖ + 1)))
  refine ⟨η₀, 4 * C_id ^ 4, by positivity, min_le_left _ _, by positivity, fun M hM hM2 ↦ ?_⟩
  let Z := Ustarᵀ * M
  have h1Z : ‖1 - Zᵀ * Z‖ ≤ 1 / 2 := by
    have h2_le : ‖Upᵀ * M‖ ≤ 1 / 2 := hM2.trans (min_le_left _ _)
    rw [transpose_mul_gram_eq hsum (stiefel_transpose_mul hM), sub_sub_cancel]
    exact ((frobenius_norm_transpose_mul_le _ _).trans_eq (sq _).symm).trans
      (by nlinarith [norm_nonneg (Upᵀ * M)])
  obtain ⟨hZtZ_unit, hZtZ_inv⟩ := isUnit_and_norm_inv_of_norm_one_sub_le_half h1Z
  have hZ_unit : IsUnit Z := isUnit_of_norm_one_sub_transpose_mul_le_half h1Z
  have hZ_inv_norm : ‖Z⁻¹‖ ≤ 2 * C_id ^ 3 := by
    have hUst_le :=
      frobenius_norm_le_of_transpose_mul_eq_one ((Matrix.isOrthonormalCols_iff).mp hUstar)
    have hM_le := frobenius_norm_le_of_transpose_mul_eq_one (stiefel_transpose_mul hM)
    have hZ_le : ‖Zᵀ‖ ≤ C_id ^ 2 := by
      rw [Matrix.frobenius_norm_transpose]
      exact (frobenius_norm_transpose_mul_le Ustar M).trans
        (by rw [sq]; exact mul_le_mul hUst_le hM_le (norm_nonneg _) (by positivity))
    have h2_pos : 0 ≤ 2 * C_id := by dsimp [C_id]; positivity
    have hZ_inv_eq : Z⁻¹ = (Zᵀ * Z)⁻¹ * Zᵀ :=
      inv_eq_of_mul_eq_one (M := (Zᵀ * Z)⁻¹ * Zᵀ) (N := Z)
        (by rw [Matrix.mul_assoc ((Zᵀ * Z)⁻¹) Zᵀ Z, mat_inv_mul hZtZ_unit])
    rw [hZ_inv_eq]
    calc ‖(Zᵀ * Z)⁻¹ * Zᵀ‖
        ≤ ‖(Zᵀ * Z)⁻¹‖ * ‖Zᵀ‖ := Matrix.frobenius_norm_mul (Zᵀ * Z)⁻¹ Zᵀ
      _ ≤ (2 * C_id) * C_id ^ 2 := mul_le_mul hZtZ_inv hZ_le (norm_nonneg _) h2_pos
      _ = 2 * C_id ^ 3 := by ring
  let W_pert := 1 + Z⁻¹ * X * (Upᵀ * M)
  have hW_sub : ‖1 - W_pert‖ ≤ 1 / 2 := by
    have h2_le : ‖Upᵀ * M‖ ≤ 1 / (4 * C_id ^ 3 * (‖X‖ + 1)) := hM2.trans (min_le_right _ _)
    rw [show 1 - W_pert = -(Z⁻¹ * X * (Upᵀ * M)) by dsimp [W_pert]; abel, norm_neg]
    exact (((Matrix.frobenius_norm_mul _ _).trans
      (mul_le_mul_of_nonneg_right
        ((Matrix.frobenius_norm_mul _ _).trans
          (mul_le_mul_of_nonneg_left (by linarith : ‖X‖ ≤ ‖X‖ + 1) (norm_nonneg _)))
        (norm_nonneg _))).trans
      (by
        have hX1_pos : 0 < ‖X‖ + 1 := by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_right hZ_inv_norm hX1_pos.le) h2_le
          (norm_nonneg _) (by positivity))).trans_eq
      (by dsimp [C_id]; field_simp; ring)
  obtain ⟨hW_unit, hW_inv⟩ := isUnit_and_norm_inv_of_norm_one_sub_le_half hW_sub
  have hcoord_fac : Ustarᵀ * M + X * (Upᵀ * M) = Z * W_pert := by
    dsimp [W_pert, Z]; rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc Z (Z⁻¹ * X),
      ← Matrix.mul_assoc Z Z⁻¹, mat_mul_inv hZ_unit, Matrix.one_mul]
  refine ⟨hcoord_fac ▸ hZ_unit.mul hW_unit, ?_⟩
  rw [inv_eq_of_mul_eq_one (by rw [hcoord_fac, Matrix.mul_assoc W_pert⁻¹ Z⁻¹ (Z * W_pert),
    ← Matrix.mul_assoc Z⁻¹ Z W_pert, mat_inv_mul hZ_unit, Matrix.one_mul, mat_inv_mul hW_unit])]
  exact (Matrix.frobenius_norm_mul _ _).trans
    ((mul_le_mul hW_inv hZ_inv_norm (norm_nonneg _) (by positivity)).trans_eq (by ring))

lemma norm_coord₁_le {n r s : Type*} [Fintype n] [Fintype r] [DecidableEq r] [Fintype s]
    {Ustar : Matrix n r ℝ} {Up : Matrix n s ℝ} (X : Matrix r s ℝ) {M : Matrix n r ℝ}
    (hM : M ∈ Matrix.stiefelMatrixSet n r) :
    ‖Ustarᵀ * M + X * (Upᵀ * M)‖ ≤ ‖Ustar‖ * (‖(1 : Matrix r r ℝ)‖ + 1) + ‖X‖ * ‖Upᵀ * M‖ := by
  have hM_norm := frobenius_norm_le_of_transpose_mul_eq_one (stiefel_transpose_mul hM)
  exact (norm_add_le _ _).trans (by
    gcongr; exacts [(frobenius_norm_transpose_mul_le _ _).trans (by gcongr),
      Matrix.frobenius_norm_mul _ _])

lemma infDist_ojaPrincipalSet_le_of_compl_small {n r s : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]
    {A : Matrix n n ℝ} {Ustar : Matrix n r ℝ} (hUstar : Ustar ∈ ojaPrincipalSet A)
    {Up : Matrix n s ℝ} (hUp : Up.IsOrthonormalCols) (hsum : Ustar * Ustarᵀ + Up * Upᵀ = 1)
    {M : Matrix n r ℝ} (hM : M ∈ Matrix.stiefelMatrixSet n r) (hM2 : ‖Upᵀ * M‖ < 1 / 2) :
    Metric.infDist M (ojaPrincipalSet A) ≤ (1 + ‖Ustar‖) * ‖Upᵀ * M‖ := by
  let Z_t := Ustarᵀ * M
  have h1ZtZ_t : ‖1 - Z_tᵀ * Z_t‖ ≤ ‖Upᵀ * M‖ ^ 2 := by
    rw [transpose_mul_gram_eq hsum (stiefel_transpose_mul hM), sub_sub_cancel]
    exact (frobenius_norm_transpose_mul_le _ _).trans_eq (sq _).symm
  have hZ_rank_t : Z_t.rank = Fintype.card r := rank_eq_card_of_isUnit
    (isUnit_of_norm_one_sub_transpose_mul_le_half
      (h1ZtZ_t.trans (by nlinarith [norm_nonneg (Upᵀ * M), hM2])))
  let W_t := Matrix.stiefelPolarFactor Z_t
  have hW_mem : W_t ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet r r) Z_t := by
    rw [Matrix.metricProjSet_stiefelMatrixSet_eq_singleton_polarFactor hZ_rank_t]
    exact Set.mem_singleton _
  have hW_st : W_t ∈ Matrix.stiefelMatrixSet r r :=
    NormedSpace.metricProjSet_subset (Matrix.stiefelMatrixSet r r) Z_t hW_mem
  have hW_orth : W_t ∈ Matrix.orthogonalGroup r ℝ :=
    (Matrix.mem_orthogonalGroup_iff' r ℝ).mpr (stiefel_transpose_mul hW_st)
  have h1 : ‖M - Ustar * Z_t‖ ≤ ‖Upᵀ * M‖ := by
    rw [show M - Ustar * Z_t = Up * (Upᵀ * M) by
      have h0 : (Ustar * Ustarᵀ + Up * Upᵀ) * M - Ustar * (Ustarᵀ * M) = Up * (Upᵀ * M) := by
        simp only [Matrix.add_mul, Matrix.mul_assoc]; abel
      rwa [hsum, Matrix.one_mul] at h0]
    exact (Matrix.frobenius_norm_mul_le_spectralNorm_mul Up _).trans
      ((mul_le_mul_of_nonneg_right hUp.spectralNorm_le_one (norm_nonneg _)).trans_eq (one_mul _))
  have h2 : ‖Z_t - W_t‖ ≤ ‖Upᵀ * M‖ :=
    (norm_sub_stiefelPolarFactor_le_of_rank_eq hZ_rank_t).trans
      (h1ZtZ_t.trans (by nlinarith [norm_nonneg (Upᵀ * M), hM2]))
  refine (Metric.infDist_le_dist_of_mem (mul_mem_ojaPrincipalSet hUstar hW_orth)).trans ?_
  rw [dist_eq_norm, show M - Ustar * W_t = (M - Ustar * Z_t) + Ustar * (Z_t - W_t) by
    rw [Matrix.mul_sub]; abel]
  have h3 := (Matrix.frobenius_norm_mul Ustar (Z_t - W_t)).trans
    (mul_le_mul_of_nonneg_left h2 (norm_nonneg Ustar))
  exact (norm_add_le _ _).trans (by linarith)

end OjaSpectralDecompHelpers

end Papers.arxiv_2407_05675
