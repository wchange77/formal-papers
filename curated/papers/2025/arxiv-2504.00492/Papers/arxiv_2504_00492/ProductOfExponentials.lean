module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Muca Cirone, Cristopher Salvi,
   "ParallelFlow: Parallelizing Linear Transformers via Flow Discretization", arXiv:2504.00492
   (v1), https://arxiv.org/abs/2504.00492v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Data.List.Intervals
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2504_00492.FlowCDE
public import Papers.arxiv_2504_00492.LinearAttention
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-!
# Product-of-Exponentials Flow Representation and Low-Rank Matrix Exponentials

This module formalizes Section 3.3 (*An alternative representation of the flow as product of
exponentials*, equations (492)–(519)) of Nicola Muca Cirone and Cristopher Salvi, *"ParallelFlow:
Parallelizing Linear Transformers via Flow Discretization"* (`arXiv:2504.00492v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `orderedMatProd`: ordered matrix product $\prod_{i=k}^{m-1} M_i$ over discrete grid steps
  $k \le m$, with identity, right-extension, concatenation, and congruence lemmas.
* `cdePropagator_const`, `orderedPropagator_eq_cdePropagator`, and
  `orderedPropagator_eq_prod_exp`: identification of the two-parameter CDE propagator
  $\mathbb{P}_{s,t}$ for a constant driver $C$ with $\exp((t - s)C)$, and the piecewise-constant
  product-of-exponentials representation
  $\mathbb{P}_{t_k, t_m} = \prod_{i=k}^{m-1} \exp(\Delta\omega_i)$.
* `norm_exp_sub_one_sub_le`: quadratic tail bound $\|\exp(X) - (I + X)\| \le \|X\|^2 e^{\|X\|}$
  justifying $I + \Delta\omega$ as the first-order Euler approximation of $\exp(\Delta\omega)$.
* `mul_transpose_pow_succ`, `exp_mul_transpose_eq_tsum`, and `exp_mul_transpose_eq_inv`:
  low-rank matrix exponential identities $\exp(A B^\top) = I + A (\sum_{k=0}^\infty \frac{1}{(k+1)!}
  (B^\top A)^k) B^\top$ and $\exp(A B^\top) = I + A (B^\top A)^{-1}(\exp(B^\top A) - I) B^\top$
  for invertible $B^\top A \in \mathbb{R}^{R \times R}$.
* `vecMulVec_pow_succ`, `exp_vecMulVec_eq_of_ne_zero`, `exp_vecMulVec_eq_of_trace_ne_zero`,
  `exp_vecMulVec_eq_of_eq_zero`, and `ordered_prod_exp_rankOne`: closed-form rank-one matrix
  exponentials $\exp(a b^\top) = I + \frac{e^{\mathrm{tr}(a b^\top)} - 1}
  {\mathrm{tr}(a b^\top)} a b^\top$ (and $I + a b^\top$ in the nilpotent case
  $b^\top a = 0$) and the exact rank-one product-of-exponentials flow formula.
* `counterexample_eq507_untransposed_and_singular`, `counterexample_eq511_exponent_minus_one`, and
  `counterexample_eq518_level_and_sign`: concrete $2 \times 2$ counterexamples documenting the
  three typographical discrepancies in Section 3.3 of `arXiv:2504.00492v1`.

## Source correspondence

* Section 3.3, equation (492): `orderedMatProd`, `cdePropagator_const`,
  `orderedPropagator_eq_cdePropagator`, `orderedPropagator_eq_prod_exp`.
* Section 3.3, equation (499): `norm_exp_sub_one_sub_le`.
* Section 3.3, equations (503)–(508): `mul_transpose_pow_succ`, `exp_mul_transpose_eq_tsum`,
  `exp_mul_transpose_eq_inv`, `counterexample_eq507_untransposed_and_singular`.
* Section 3.3, equations (511)–(512) and (517)–(519): `vecMulVec_pow_succ`,
  `exp_vecMulVec_eq_of_ne_zero`, `exp_vecMulVec_eq_of_trace_ne_zero`,
  `exp_vecMulVec_eq_of_eq_zero`, `ordered_prod_exp_rankOne`,
  `counterexample_eq511_exponent_minus_one`, `counterexample_eq518_level_and_sign`.

## Formalization Notes

See `README.md#formalization-notes` (Section 3.3 items):
1. Equation (507) omits the transpose on the trailing factor `B` (which is $d \times R$, so the
   product is not $d \times d$ for $R \ne d$ and fails even for $d = R = 2$ when $B^\top \ne B$)
   and implicitly assumes $B^\top A \in \mathbb{R}^{R \times R}$ is invertible.
2. Equation (511)–(512) places $-1$ inside the exponent ($e^{b^\top a - 1}$ instead of
   $e^{b^\top a} - 1$).
3. Equation (518) writes $I - \frac{e^{\mathrm{tr}(\omega_{t_i}) - 1}}
   {\mathrm{tr}(\omega_{t_i})} \omega_{t_i}$ instead of
   $I + \frac{e^{\mathrm{tr}(\Delta\omega_{t_i})} - 1}{\mathrm{tr}(\Delta\omega_{t_i})}
   \Delta\omega_{t_i}$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2504_00492

open Matrix
open scoped Matrix.Norms.Operator Nat

attribute [local instance] Matrix.linftyOpTopologicalSpace

private lemma exp_eq_tsum_apply {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (x : 𝔸) :
    NormedSpace.exp x = ∑' n : ℕ, (n !⁻¹ : ℝ) • x ^ n :=
  congrFun (NormedSpace.exp_eq_tsum ℝ) x

private lemma factorial_inv_le_of_le {a b : ℕ} (h : a ≤ b) :
    ((b ! : ℝ)⁻¹) ≤ ((a ! : ℝ)⁻¹) := by
  have hpos : (0 : ℝ) < a ! := Nat.cast_pos.mpr (Nat.factorial_pos a)
  exact inv_anti₀ hpos (Nat.cast_le.mpr (Nat.factorial_le h))

/-! ### Section 1: Ordered Matrix Products and Piecewise-Constant CDE Propagators -/

section OrderedProduct

variable {d : ℕ}

/-- Ordered matrix product `M k * M (k + 1) * ⋯ * M (m - 1)` over `k ≤ m`, equal to `1` when
`m ≤ k`. -/
def orderedMatProd (M : ℕ → Matrix (Fin d) (Fin d) ℝ) (k m : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (List.Ico k m).foldl (fun acc i ↦ acc * M i) 1

/-- Definitional unfolding of `orderedMatProd`. -/
theorem orderedMatProd_def (M : ℕ → Matrix (Fin d) (Fin d) ℝ) (k m : ℕ) :
    orderedMatProd M k m = (List.Ico k m).foldl (fun acc i ↦ acc * M i) 1 := rfl

/-- Empty-range identity `orderedMatProd M k m = 1` whenever `m ≤ k`. -/
theorem orderedMatProd_of_le (M : ℕ → Matrix (Fin d) (Fin d) ℝ) {k m : ℕ} (h : m ≤ k) :
    orderedMatProd M k m = 1 := by
  rw [orderedMatProd_def, List.Ico.eq_nil_of_le h, List.foldl_nil]

/-- Base case `m = 0` of `orderedMatProd`. -/
@[simp] theorem orderedMatProd_zero (M : ℕ → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    orderedMatProd M k 0 = 1 :=
  orderedMatProd_of_le M (Nat.zero_le k)

/-- Diagonal identity `orderedMatProd M k k = 1`. -/
@[simp] theorem orderedMatProd_self (M : ℕ → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    orderedMatProd M k k = 1 :=
  orderedMatProd_of_le M le_rfl

/-- Single-step identity `orderedMatProd M k (k + 1) = M k`. -/
@[simp] theorem orderedMatProd_singleton (M : ℕ → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    orderedMatProd M k (k + 1) = M k := by
  simp [orderedMatProd_def, List.Ico.succ_singleton]

/-- Right-extension formula `orderedMatProd M k (m + 1) = orderedMatProd M k m * M m`
for `k ≤ m`. -/
theorem orderedMatProd_succ (M : ℕ → Matrix (Fin d) (Fin d) ℝ) {k m : ℕ} (h : k ≤ m) :
    orderedMatProd M k (m + 1) = orderedMatProd M k m * M m := by
  rw [orderedMatProd_def, List.Ico.succ_top h, List.foldl_append, List.foldl_cons,
    List.foldl_nil, orderedMatProd_def]

/-- Concatenation law `orderedMatProd M k l = orderedMatProd M k m * orderedMatProd M m l`
for `k ≤ m ≤ l`. -/
theorem orderedMatProd_append (M : ℕ → Matrix (Fin d) (Fin d) ℝ) {k m l : ℕ}
    (hkm : k ≤ m) (hml : m ≤ l) :
    orderedMatProd M k l = orderedMatProd M k m * orderedMatProd M m l := by
  induction l, hml using Nat.le_induction with
  | base => simp
  | succ l hml ih =>
    rw [orderedMatProd_succ _ (Nat.le_trans hkm hml), ih, orderedMatProd_succ _ hml, mul_assoc]

/-- Congruence of `orderedMatProd` when two matrix sequences agree on `[k, m)`. -/
theorem orderedMatProd_congr {M₁ M₂ : ℕ → Matrix (Fin d) (Fin d) ℝ} {k m : ℕ}
    (h : ∀ i, k ≤ i → i < m → M₁ i = M₂ i) :
    orderedMatProd M₁ k m = orderedMatProd M₂ k m := by
  by_cases hkm : k ≤ m
  · induction m, hkm using Nat.le_induction with
    | base => simp
    | succ m hkm ih =>
      rw [orderedMatProd_succ _ hkm, orderedMatProd_succ _ hkm,
        ih fun i h1 h2 ↦ h i h1 (Nat.lt_succ_of_lt h2), h m hkm (Nat.lt_succ_self m)]
  · have hmk : m ≤ k := Nat.le_of_not_ge hkm
    rw [orderedMatProd_of_le _ hmk, orderedMatProd_of_le _ hmk]

/-- For a constant derivative matrix `C`, the CDE propagator `cdePropagator (fun _ ↦ C) s t`
equals the matrix exponential `NormedSpace.exp ((t - s) • C)`. -/
theorem cdePropagator_const (C : Matrix (Fin d) (Fin d) ℝ) (s t : ℝ) :
    cdePropagator (fun _ ↦ C) s t = NormedSpace.exp ((t - s) • C) := by
  have hderiv : ∀ r : ℝ, HasDerivAt (fun u ↦ NormedSpace.exp ((u - s) • C))
      (NormedSpace.exp ((r - s) • C) * C + 0) r := fun r ↦ by
    have hfn : (fun u ↦ NormedSpace.exp ((u - s) • C)) =
        (fun u ↦ NormedSpace.exp (u • C)) ∘ (fun u : ℝ ↦ u - s) := rfl
    rw [hfn]
    simpa [mul_one, add_zero] using HasDerivAt.scomp_of_eq r
      (hasDerivAt_exp_smul_const C (r - s)) ((hasDerivAt_id' r).sub_const s) rfl
  have huniq := eq_cdeFlowSolution_of_hasDerivAt
    (hω := (continuous_const : Continuous fun _ : ℝ ↦ C))
    (hξ := (continuous_const : Continuous fun _ : ℝ ↦ (0 : Matrix (Fin d) (Fin d) ℝ)))
    (s := s) (S_s := 1)
    (S := fun u ↦ NormedSpace.exp ((u - s) • C)) (by simp) hderiv
  have heval := congrFun huniq t
  simpa [cdeFlowSolution_def] using heval.symm

/-- Along any grid `t : ℕ → ℝ` and continuous driver `ω'`, the ordered product of single-step
propagators equals `cdePropagator ω' (t k) (t m)` for `k ≤ m`. -/
theorem orderedPropagator_eq_cdePropagator {ω' : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hω : Continuous ω') (t : ℕ → ℝ) {k m : ℕ} (hkm : k ≤ m) :
    orderedMatProd (fun i ↦ cdePropagator ω' (t i) (t (i + 1))) k m =
      cdePropagator ω' (t k) (t m) := by
  induction m, hkm using Nat.le_induction with
  | base => simp
  | succ m hkm ih =>
    rw [orderedMatProd_succ _ hkm, ih, cdePropagator_mul_propagator hω (t k) (t m) (t (m + 1))]

/-- **Product-of-exponentials representation:** on any grid `t : ℕ → ℝ` with piecewise-constant
derivatives `C : ℕ → Matrix (Fin d) (Fin d) ℝ` and increments `Δω i := (t (i + 1) - t i) • C i`,
the ordered product of step propagators equals
`orderedMatProd (fun i ↦ NormedSpace.exp (Δω i)) k m`. -/
theorem orderedPropagator_eq_prod_exp (t : ℕ → ℝ) (C : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (k m : ℕ) :
    orderedMatProd (fun i ↦ cdePropagator (fun _ ↦ C i) (t i) (t (i + 1))) k m =
      orderedMatProd (fun i ↦ NormedSpace.exp ((t (i + 1) - t i) • C i)) k m :=
  orderedMatProd_congr fun i _ _ ↦ cdePropagator_const (C i) (t i) (t (i + 1))

end OrderedProduct

/-! ### Section 2: First-Order Euler Approximation Error Bound -/

section EulerApproximation

variable {d : ℕ}

/-- **First-order Euler approximation bound:** for any matrix `X : Matrix (Fin d) (Fin d) ℝ`,
`‖NormedSpace.exp X - (1 + X)‖ ≤ ‖X‖ ^ 2 * Real.exp ‖X‖`. -/
theorem norm_exp_sub_one_sub_le (X : Matrix (Fin d) (Fin d) ℝ) :
    ‖NormedSpace.exp X - (1 + X)‖ ≤ ‖X‖ ^ 2 * Real.exp ‖X‖ := by
  have hsum : Summable fun n : ℕ ↦ (n !⁻¹ : ℝ) • X ^ n :=
    NormedSpace.expSeries_summable' (𝕂 := ℝ) X
  have hsplit := hsum.sum_add_tsum_nat_add 2
  rw [← exp_eq_tsum_apply] at hsplit
  have hhead : (∑ i ∈ Finset.range 2, (i !⁻¹ : ℝ) • X ^ i) = 1 + X := by
    simp [Finset.sum_range_succ]
  rw [hhead] at hsplit
  have hdiff : NormedSpace.exp X - (1 + X) =
      ∑' n : ℕ, (((n + 2)! : ℝ)⁻¹ • X ^ (n + 2)) :=
    (eq_sub_of_add_eq' hsplit).symm
  rw [hdiff]
  have hnorm_sum : Summable fun n : ℕ ↦ ‖(((n + 2)! : ℝ)⁻¹ • X ^ (n + 2))‖ :=
    (hsum.comp_injective (add_left_injective 2)).norm
  have hmaj_sum : Summable fun n : ℕ ↦ ‖X‖ ^ 2 * ((n ! : ℝ)⁻¹ * ‖X‖ ^ n) := by
    refine ((NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) ‖X‖).mul_left (‖X‖ ^ 2)).congr
      fun n ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
      Real.norm_eq_abs, abs_pow, abs_of_nonneg (norm_nonneg X)]
  have hterm : ∀ n : ℕ, ‖(((n + 2)! : ℝ)⁻¹ • X ^ (n + 2))‖ ≤
      ‖X‖ ^ 2 * ((n ! : ℝ)⁻¹ * ‖X‖ ^ n) := fun n ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    calc (((n + 2)! : ℝ)⁻¹) * ‖X ^ (n + 2)‖
        ≤ (((n + 2)! : ℝ)⁻¹) * ‖X‖ ^ (n + 2) :=
          mul_le_mul_of_nonneg_left (norm_pow_le' X (Nat.succ_pos (n + 1)))
            (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ ((n ! : ℝ)⁻¹) * ‖X‖ ^ (n + 2) :=
          mul_le_mul_of_nonneg_right (factorial_inv_le_of_le (Nat.le_add_right n 2))
            (pow_nonneg (norm_nonneg X) _)
      _ = ‖X‖ ^ 2 * ((n ! : ℝ)⁻¹ * ‖X‖ ^ n) := by
          rw [pow_add]; ring
  calc ‖∑' n : ℕ, (((n + 2)! : ℝ)⁻¹ • X ^ (n + 2))‖
      ≤ ∑' n : ℕ, ‖(((n + 2)! : ℝ)⁻¹ • X ^ (n + 2))‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, ‖X‖ ^ 2 * ((n ! : ℝ)⁻¹ * ‖X‖ ^ n) :=
        hnorm_sum.tsum_le_tsum hterm hmaj_sum
    _ = ‖X‖ ^ 2 * Real.exp ‖X‖ := by
        have hbase : Summable fun n : ℕ ↦ (n ! : ℝ)⁻¹ * ‖X‖ ^ n := by
          simpa [smul_eq_mul] using NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖X‖
        rw [hbase.tsum_mul_left (‖X‖ ^ 2), Real.exp_eq_exp_ℝ, exp_eq_tsum_apply]
        simp [smul_eq_mul]

end EulerApproximation

/-! ### Section 3: Low-Rank Matrix Exponential `exp(A * Bᵀ)` -/

section LowRankExponential

variable {d R : ℕ}

/-- Power identity `(A * Bᵀ) ^ (k + 1) = A * (Bᵀ * A) ^ k * Bᵀ` for rectangular matrices
`A B : Matrix (Fin d) (Fin R) ℝ`. -/
theorem mul_transpose_pow_succ (A B : Matrix (Fin d) (Fin R) ℝ) (k : ℕ) :
    (A * Bᵀ) ^ (k + 1) = A * (Bᵀ * A) ^ k * Bᵀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc]

private lemma summable_shifted_expSeries (M : Matrix (Fin R) (Fin R) ℝ) :
    Summable fun k : ℕ ↦ ((k + 1)! : ℝ)⁻¹ • M ^ k := by
  have hmaj : Summable fun k : ℕ ↦ ‖(k !⁻¹ : ℝ) • M ^ k‖ :=
    NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) M
  refine Summable.of_norm_bounded hmaj fun k ↦ ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_right (factorial_inv_le_of_le (Nat.le_succ k)) (norm_nonneg _)

/-- **Unconditional low-rank matrix exponential series:** for any `A B : Matrix (Fin d) (Fin R) ℝ`,
`NormedSpace.exp (A * Bᵀ) = 1 + A * (∑' k : ℕ, ((k + 1)! : ℝ)⁻¹ • (Bᵀ * A) ^ k) * Bᵀ`. -/
theorem exp_mul_transpose_eq_tsum (A B : Matrix (Fin d) (Fin R) ℝ) :
    NormedSpace.exp (A * Bᵀ) =
      1 + A * (∑' k : ℕ, ((k + 1)! : ℝ)⁻¹ • (Bᵀ * A) ^ k) * Bᵀ := by
  rw [exp_eq_tsum_apply,
    (NormedSpace.expSeries_summable' (𝕂 := ℝ) (A * Bᵀ)).tsum_eq_zero_add]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
  refine congrArg (1 + ·) ?_
  have hs := summable_shifted_expSeries (Bᵀ * A)
  let fLin : Matrix (Fin R) (Fin R) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    { toFun := fun M ↦ A * M * Bᵀ
      map_add' := fun M₁ M₂ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c M ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  let f : Matrix (Fin R) (Fin R) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    { toLinearMap := fLin
      cont := fLin.continuous_of_finiteDimensional }
  have hmap := f.map_tsum hs
  have hterm : ∀ k : ℕ, (((k + 1)! : ℝ)⁻¹ • (A * Bᵀ) ^ (k + 1)) =
      f (((k + 1)! : ℝ)⁻¹ • (Bᵀ * A) ^ k) := fun k ↦ by
    change (((k + 1)! : ℝ)⁻¹ • (A * Bᵀ) ^ (k + 1)) = A * (((k + 1)! : ℝ)⁻¹ • (Bᵀ * A) ^ k) * Bᵀ
    rw [mul_transpose_pow_succ, Matrix.mul_smul, Matrix.smul_mul]
  simp_rw [hterm]
  exact hmap.symm

private lemma mul_tsum_shifted_expSeries (M : Matrix (Fin R) (Fin R) ℝ) :
    M * (∑' k : ℕ, ((k + 1)! : ℝ)⁻¹ • M ^ k) = NormedSpace.exp M - 1 := by
  have hs := summable_shifted_expSeries M
  rw [← hs.tsum_mul_left M]
  have hterm : ∀ k : ℕ, M * (((k + 1)! : ℝ)⁻¹ • M ^ k) =
      ((k + 1)! : ℝ)⁻¹ • M ^ (k + 1) := fun k ↦ by
    rw [Matrix.mul_smul, ← pow_succ']
  simp_rw [hterm]
  have hexp := (NormedSpace.expSeries_summable' (𝕂 := ℝ) M).tsum_eq_zero_add
  rw [← exp_eq_tsum_apply] at hexp
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul] at hexp
  exact eq_sub_of_add_eq' hexp.symm

/-- **Closed-form low-rank matrix exponential:** when `Bᵀ * A` is invertible (`IsUnit (Bᵀ * A)`),
`NormedSpace.exp (A * Bᵀ) = 1 + A * (Bᵀ * A)⁻¹ * (NormedSpace.exp (Bᵀ * A) - 1) * Bᵀ`. -/
theorem exp_mul_transpose_eq_inv {A B : Matrix (Fin d) (Fin R) ℝ} (hBA : IsUnit (Bᵀ * A)) :
    NormedSpace.exp (A * Bᵀ) =
      1 + A * (Bᵀ * A)⁻¹ * (NormedSpace.exp (Bᵀ * A) - 1) * Bᵀ := by
  have hdet : IsUnit (Bᵀ * A).det := (Matrix.isUnit_iff_isUnit_det (Bᵀ * A)).mp hBA
  have hcancel := Matrix.nonsing_inv_mul_cancel_left (Bᵀ * A)
    (∑' k : ℕ, ((k + 1)! : ℝ)⁻¹ • (Bᵀ * A) ^ k) hdet
  rw [mul_tsum_shifted_expSeries] at hcancel
  rw [exp_mul_transpose_eq_tsum, ← hcancel]
  simp only [Matrix.mul_assoc]

end LowRankExponential

/-! ### Section 4: Rank-One Matrix Exponentials and Exact Rank-One Flow Products -/

section RankOneExponential

variable {d : ℕ}

private lemma vecMulVec_mul_self (a b : Fin d → ℝ) :
    Matrix.vecMulVec a b * Matrix.vecMulVec a b = dotProduct b a • Matrix.vecMulVec a b := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Power identity `(Matrix.vecMulVec a b) ^ (k + 1) = (dotProduct b a) ^ k • Matrix.vecMulVec a b`
for rank-one outer products. -/
theorem vecMulVec_pow_succ (a b : Fin d → ℝ) (k : ℕ) :
    (Matrix.vecMulVec a b) ^ (k + 1) = (dotProduct b a) ^ k • Matrix.vecMulVec a b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Matrix.smul_mul, vecMulVec_mul_self, smul_smul, pow_succ]

/-- **Rank-one matrix exponential (nonzero inner product):** when `dotProduct b a ≠ 0`,
`NormedSpace.exp (Matrix.vecMulVec a b) = 1 + ((Real.exp (dotProduct b a) - 1) / dotProduct b a) •
Matrix.vecMulVec a b`. -/
theorem exp_vecMulVec_eq_of_ne_zero {a b : Fin d → ℝ} (h : dotProduct b a ≠ 0) :
    NormedSpace.exp (Matrix.vecMulVec a b) =
      1 + ((Real.exp (dotProduct b a) - 1) / dotProduct b a) • Matrix.vecMulVec a b := by
  set s : ℝ := dotProduct b a
  rw [exp_eq_tsum_apply,
    (NormedSpace.expSeries_summable' (𝕂 := ℝ) (Matrix.vecMulVec a b)).tsum_eq_zero_add]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
  refine congrArg (1 + ·) ?_
  have hs : Summable fun k : ℕ ↦ ((k + 1)! : ℝ)⁻¹ * s ^ k := by
    have hmaj : Summable fun k : ℕ ↦ ‖(k !⁻¹ : ℝ) • s ^ k‖ :=
      NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) s
    refine Summable.of_norm_bounded hmaj fun k ↦ ?_
    have h1 : |((k + 1)! : ℝ)⁻¹| = ((k + 1)! : ℝ)⁻¹ :=
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    have h2 : |(k ! : ℝ)⁻¹| = (k ! : ℝ)⁻¹ :=
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    rw [Real.norm_eq_abs, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, h1, h2]
    exact mul_le_mul_of_nonneg_right (factorial_inv_le_of_le (Nat.le_succ k)) (abs_nonneg _)
  have hterm : ∀ k : ℕ, (((k + 1)! : ℝ)⁻¹ • (Matrix.vecMulVec a b) ^ (k + 1)) =
      (((k + 1)! : ℝ)⁻¹ * s ^ k) • Matrix.vecMulVec a b := fun k ↦ by
    rw [vecMulVec_pow_succ, smul_smul]
  simp_rw [hterm, hs.tsum_smul_const]
  refine congrArg (· • Matrix.vecMulVec a b) ?_
  have hmul : s * (∑' k : ℕ, ((k + 1)! : ℝ)⁻¹ * s ^ k) = Real.exp s - 1 := by
    rw [← hs.tsum_mul_left s]
    have hpow : ∀ k : ℕ, s * (((k + 1)! : ℝ)⁻¹ * s ^ k) = ((k + 1)! : ℝ)⁻¹ * s ^ (k + 1) :=
      fun k ↦ by rw [pow_succ']; ring
    simp_rw [hpow]
    have hexp := (NormedSpace.expSeries_summable' (𝕂 := ℝ) s).tsum_eq_zero_add
    rw [← exp_eq_tsum_apply, ← Real.exp_eq_exp_ℝ] at hexp
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, smul_eq_mul, one_mul] at hexp
    exact eq_sub_of_add_eq' hexp.symm
  rw [← hmul, mul_div_cancel_left₀ _ h]

/-- **Rank-one matrix exponential (trace form):** when `Matrix.trace (Matrix.vecMulVec a b) ≠ 0`,
`NormedSpace.exp (Matrix.vecMulVec a b)` equals
`1 + ((Real.exp (Matrix.trace (Matrix.vecMulVec a b)) - 1) / Matrix.trace (Matrix.vecMulVec a b))
• Matrix.vecMulVec a b`. -/
theorem exp_vecMulVec_eq_of_trace_ne_zero {a b : Fin d → ℝ}
    (h : Matrix.trace (Matrix.vecMulVec a b) ≠ 0) :
    NormedSpace.exp (Matrix.vecMulVec a b) =
      1 + ((Real.exp (Matrix.trace (Matrix.vecMulVec a b)) - 1) /
        Matrix.trace (Matrix.vecMulVec a b)) • Matrix.vecMulVec a b := by
  rw [Matrix.trace_vecMulVec, dotProduct_comm] at h ⊢
  exact exp_vecMulVec_eq_of_ne_zero h

/-- **Nilpotent rank-one matrix exponential:** when `dotProduct b a = 0`, the outer product squares
to zero and `NormedSpace.exp (Matrix.vecMulVec a b) = 1 + Matrix.vecMulVec a b`. -/
theorem exp_vecMulVec_eq_of_eq_zero {a b : Fin d → ℝ} (h : dotProduct b a = 0) :
    NormedSpace.exp (Matrix.vecMulVec a b) = 1 + Matrix.vecMulVec a b := by
  have hsum : Summable fun n : ℕ ↦ (n !⁻¹ : ℝ) • (Matrix.vecMulVec a b) ^ n :=
    NormedSpace.expSeries_summable' (𝕂 := ℝ) (Matrix.vecMulVec a b)
  have hsplit := hsum.sum_add_tsum_nat_add 2
  rw [← exp_eq_tsum_apply] at hsplit
  have hhead : (∑ i ∈ Finset.range 2, (i !⁻¹ : ℝ) • (Matrix.vecMulVec a b) ^ i) =
      1 + Matrix.vecMulVec a b := by
    simp [Finset.sum_range_succ]
  have htail : (∑' n : ℕ, (((n + 2)! : ℝ)⁻¹ • (Matrix.vecMulVec a b) ^ (n + 2))) = 0 := by
    have hzero : (fun n : ℕ ↦ (((n + 2)! : ℝ)⁻¹ • (Matrix.vecMulVec a b) ^ (n + 2))) =
        fun _ ↦ 0 := funext fun n ↦ by
      rw [vecMulVec_pow_succ, h, zero_pow (Nat.succ_ne_zero n), zero_smul, smul_zero]
    rw [hzero, tsum_zero]
  rw [hhead, htail, add_zero] at hsplit
  exact hsplit.symm

/-- **Exact rank-one product-of-exponentials formula:** for rank-one increments
`Δω i = Matrix.vecMulVec (a i) (b i)` with `Matrix.trace (Δω i) ≠ 0`, the ordered product of
matrix exponentials equals the ordered product of closed-form rank-one updates. -/
theorem ordered_prod_exp_rankOne (a b : ℕ → Fin d → ℝ)
    (htr : ∀ i, Matrix.trace (Matrix.vecMulVec (a i) (b i)) ≠ 0) (k m : ℕ) :
    orderedMatProd (fun i ↦ NormedSpace.exp (Matrix.vecMulVec (a i) (b i))) k m =
      orderedMatProd (fun i ↦
        1 + ((Real.exp (Matrix.trace (Matrix.vecMulVec (a i) (b i))) - 1) /
          Matrix.trace (Matrix.vecMulVec (a i) (b i))) • Matrix.vecMulVec (a i) (b i)) k m :=
  orderedMatProd_congr fun i _ _ ↦ exp_vecMulVec_eq_of_trace_ne_zero (htr i)

end RankOneExponential

/-! ### Section 5: Counterexamples to Typographical Discrepancies in Section 3.3 -/

section Counterexamples

private lemma exp_upper_triangular_two :
    NormedSpace.exp (Matrix.of ![![(1 : ℝ), 0], ![1, 1]]) =
      Matrix.of ![![Real.exp 1, 0], ![Real.exp 1, Real.exp 1]] := by
  let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0]]
  have hsplit : Matrix.of ![![(1 : ℝ), 0], ![1, 1]] = (1 : Matrix (Fin 2) (Fin 2) ℝ) + N := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N]
  have hN2 : N ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [N, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hexpN : NormedSpace.exp N = 1 + N := by
    have hsum := NormedSpace.expSeries_summable' (𝕂 := ℝ) N
    have hs := hsum.sum_add_tsum_nat_add 2
    rw [← exp_eq_tsum_apply] at hs
    have hhead : (∑ i ∈ Finset.range 2, (i !⁻¹ : ℝ) • N ^ i) = 1 + N := by
      simp [Finset.sum_range_succ]
    have htail : (∑' n : ℕ, (((n + 2)! : ℝ)⁻¹ • N ^ (n + 2))) = 0 := by
      have hzero : (fun n : ℕ ↦ (((n + 2)! : ℝ)⁻¹ • N ^ (n + 2))) = fun _ ↦ 0 :=
        funext fun n ↦ by rw [add_comm n 2, pow_add, hN2, zero_mul, smul_zero]
      rw [hzero, tsum_zero]
    rw [hhead, htail, add_zero] at hs
    exact hs.symm
  have hexp1 : NormedSpace.exp (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      Real.exp 1 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hmap := NormedSpace.map_exp (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ))
      (continuous_algebraMap _ _) (1 : ℝ)
    simpa [Algebra.algebraMap_eq_smul_one, Real.exp_eq_exp_ℝ] using hmap.symm
  rw [hsplit, NormedSpace.exp_add_of_commute (Commute.one_left N), hexp1, hexpN]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [N, Matrix.mul_apply, Fin.sum_univ_two]

private lemma inv_lower_triangular_two :
    (Matrix.of ![![(1 : ℝ), 0], ![1, 1]])⁻¹ = Matrix.of ![![1, 0], ![-1, 1]] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Counterexample showing that the untransposed formula
`1 + A * (Bᵀ * A)⁻¹ * (NormedSpace.exp (Bᵀ * A) - 1) * B` fails even for `d = R = 2` with
invertible `Bᵀ * A` (and is not even `d × d` when `R ≠ d`), and also fails when `Bᵀ * A` is
singular (`d = 2, R = 1`). -/
theorem counterexample_eq507_untransposed_and_singular :
    (∃ A B : Matrix (Fin 2) (Fin 2) ℝ, IsUnit (Bᵀ * A) ∧
      1 + A * (Bᵀ * A)⁻¹ * (NormedSpace.exp (Bᵀ * A) - 1) * B ≠
        NormedSpace.exp (A * Bᵀ)) ∧
    (∃ A B : Matrix (Fin 2) (Fin 1) ℝ, ¬ IsUnit (Bᵀ * A) ∧
      1 + A * (Bᵀ * A)⁻¹ * (NormedSpace.exp (Bᵀ * A) - 1) * Bᵀ ≠
        NormedSpace.exp (A * Bᵀ)) := by
  refine ⟨?_, ?_⟩
  · let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    have hBA : Bᵀ * A = Matrix.of ![![(1 : ℝ), 0], ![1, 1]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
    have hABT : A * Bᵀ = Matrix.of ![![(1 : ℝ), 0], ![1, 1]] := by
      simpa [A] using hBA
    have hunit : IsUnit (Bᵀ * A) := by
      rw [hBA]
      exact ⟨⟨Matrix.of ![![1, 0], ![1, 1]], Matrix.of ![![1, 0], ![-1, 1]],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩,
        rfl⟩
    refine ⟨A, B, hunit, ?_⟩
    intro heq
    have h01 := congrFun (congrFun heq 0) 1
    rw [hABT, exp_upper_triangular_two] at h01
    rw [hBA, inv_lower_triangular_two, exp_upper_triangular_two] at h01
    simp [A, B, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h01
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
    linarith [Real.one_lt_exp_iff.mpr zero_lt_one]
  · let A : Matrix (Fin 2) (Fin 1) ℝ := rankOneFactor (![1, 0] : Fin 2 → ℝ)
    let B : Matrix (Fin 2) (Fin 1) ℝ := rankOneFactor (![0, 1] : Fin 2 → ℝ)
    have hBA : Bᵀ * A = 0 := by
      ext i j; fin_cases i; fin_cases j
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
    have hABT : A * Bᵀ = Matrix.vecMulVec ![1, 0] ![0, 1] :=
      rankOneFactor_mul_transpose ![1, 0] ![0, 1]
    have hdot : dotProduct (![0, 1] : Fin 2 → ℝ) ![1, 0] = 0 := by
      simp [dotProduct, Fin.sum_univ_two]
    refine ⟨A, B, by rw [hBA]; exact not_isUnit_zero, ?_⟩
    intro heq
    have h01 := congrFun (congrFun heq 0) 1
    rw [hBA, NormedSpace.exp_zero, sub_self, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      hABT, exp_vecMulVec_eq_of_eq_zero hdot] at h01
    simp at h01

/-- Counterexample showing that placing `- 1` inside the exponent in the rank-one formula
(`Real.exp (dotProduct b a - 1)`) fails for `a = b = ![1, 0]` (`2 ≠ Real.exp 1`). -/
theorem counterexample_eq511_exponent_minus_one :
    let a : Fin 2 → ℝ := ![1, 0]
    let b : Fin 2 → ℝ := ![1, 0]
    1 + ((Real.exp (dotProduct b a - 1)) / dotProduct b a) • Matrix.vecMulVec a b ≠
      NormedSpace.exp (Matrix.vecMulVec a b) := by
  intro a b heq
  have hdot : dotProduct b a = 1 := by simp [a, b, dotProduct, Fin.sum_univ_two]
  have h00 := congrFun (congrFun heq 0) 0
  rw [exp_vecMulVec_eq_of_ne_zero (by rw [hdot]; exact one_ne_zero), hdot] at h00
  simp [a, b] at h00
  linarith [Real.add_one_lt_exp one_ne_zero]

/-- Counterexample showing that using `1 - ((Real.exp (Matrix.trace ω_0 - 1)) / Matrix.trace ω_0)
• ω_0` fails for a single step `k = 0, m = 1` with `ω_0 = Δω_0 = Matrix.vecMulVec ![1, 0] ![1, 0]`
(`0 ≠ Real.exp 1`). -/
theorem counterexample_eq518_level_and_sign :
    let ω : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.vecMulVec ![1, 0] ![1, 0]
    let Δω : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.vecMulVec ![1, 0] ![1, 0]
    orderedMatProd
        (fun i ↦ 1 - ((Real.exp (Matrix.trace (ω i) - 1)) / Matrix.trace (ω i)) • ω i) 0 1 ≠
      orderedMatProd (fun i ↦ NormedSpace.exp (Δω i)) 0 1 := by
  intro ω Δω heq
  simp only [orderedMatProd_singleton] at heq
  have hdot : dotProduct (![1, 0] : Fin 2 → ℝ) ![1, 0] = 1 := by
    simp [dotProduct, Fin.sum_univ_two]
  have htr : Matrix.trace (ω 0) = 1 := by
    simp only [ω, Matrix.trace_vecMulVec, hdot]
  have h00 := congrFun (congrFun heq 0) 0
  rw [htr, exp_vecMulVec_eq_of_ne_zero (by rw [hdot]; exact one_ne_zero), hdot] at h00
  simp [ω] at h00
  linarith [Real.exp_pos 1]

end Counterexamples

end Papers.arxiv_2504_00492
