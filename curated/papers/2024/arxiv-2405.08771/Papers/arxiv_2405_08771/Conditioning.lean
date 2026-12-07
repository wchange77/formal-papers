module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Javier A. Lemus, Benjamin Herrmann,
"Multi-objective SINDy for parameterized model discovery from single transient trajectory data",
arXiv:2405.08771 (v1), https://arxiv.org/abs/2405.08771v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Hessenberg
public import Papers.arxiv_2405_08771.Benchmarks
public import Papers.arxiv_2405_08771.MultiObjective

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Topology.Instances.Matrix

/-!
# Stacked Library Conditioning Limits, Rank-Deficient Divergence, and Transient Noise Suppression

Formalization under standard Lean axioms of the conditioning analysis and transient-noise
robustness of row-weighted multi-objective SINDy from Sections 5.1 and 5.2 of Lemus and Herrmann,
*Multi-objective SINDy for parameterized model discovery from single transient trajectory data*
(`arXiv:2405.08771v1`, `manuscript_arxiv.tex`):

1. **Gram-matrix decomposition and full-column-rank conditioning**: normal-matrix identity
   `(stackedLibrary Θtr Θatt α)ᵀ * stackedLibrary Θtr Θatt α = Θtrᵀ * Θtr + α • (Θattᵀ * Θatt)`
   for `0 ≤ α`, column-injectivity criteria, and
   `A.pinvCondNumber = Real.sqrt (Aᵀ * A).l2CondNumber` on `Matrix.pinvCondNumber` and
   `Matrix.l2CondNumber`.
2. **Asymptotic conditioning limits** (Section 5.1, line 408): convergence of
   `(stackedLibrary Θtr Θatt α).pinvCondNumber` to `Θtr.pinvCondNumber` as $\alpha \to 0^+$ and
   along $\alpha = e^s$ as $s \to -\infty$, and to `Θatt.pinvCondNumber` as $\alpha \to +\infty$
   under full column rank.
3. **Rank-deficient divergence, `Fin 2` counterexamples, and Hopf syzygy** (Section 5.1, line 408):
   divergence `(stackedLibrary Θtr Θatt α).pinvCondNumber → +∞` when the limiting block is nonzero
   and column-rank-deficient, `Fin 2` counterexamples refuting unguarded convergence, and the cubic
   syzygy $\mu x_0 - x_0^3 - x_0 x_1^2 = 0$ on Hopf equilibria and `hopfLimitCycle` samples.
4. **Interior conditioning minimum away from $\alpha = 1$** (Section 5.1, line 408): explicit
   full-column-rank libraries and $\alpha_* = 100 \ne 1$ attaining global minimum `1` strictly
   below both endpoint condition numbers and the unweighted value at $\alpha = 1$.
5. **Transient-only noise perturbation and $O(1/\alpha)$ high-$\alpha$ suppression** (Section 5.2,
   lines 399, 410–432): `noisyStackedLSEstimator`, exact error decomposition, spectral conditioning
   perturbation bound, $O(1/\alpha)$ scaling identity, and convergence to `Ξtrue` and zero
   `modelCoeffError` as $\alpha \to +\infty$.

## Main declarations

- `stackedLibrary_transpose_mul_self`, `injective_mulVec_stackedLibrary_of_tr`,
  `injective_mulVec_stackedLibrary_of_att`, `injective_mulVec_stackedLibrary_iff_fromRows`,
  `posDef_transpose_mul_self_of_injective`, `isUnit_transpose_mul_self_of_injective`,
  `pinv_eq_inv_transpose_mul_self`, `pinvCondNumber_eq_sqrt_l2CondNumber_transpose_mul_self`,
  `pinvCondNumber_stackedLibrary_eq_sqrt`.
- `tendsto_pinvCondNumber_stackedLibrary_nhdsWithin_zero`,
  `tendsto_pinvCondNumber_stackedLibrary_exp_atBot`, `tendsto_pinvCondNumber_stackedLibrary_atTop`.
- `tendsto_pinvCondNumber_stackedLibrary_atTop_of_not_injective`,
  `pinvCondNumber_stackedLibrary_inv`,
  `tendsto_pinvCondNumber_stackedLibrary_nhdsWithin_zero_of_not_injective`,
  `exists_rank_deficient_att_not_tendsto_pinvCondNumber`,
  `exists_rank_deficient_tr_not_tendsto_pinvCondNumber`,
  `hopf_attractor_cubic_syzygy_eval`, `hopf_attractor_cubic_monomial_syzygy`.
- `exists_alpha_pinvCondNumber_lt_endpoints_and_one`, `noisyStackedLSEstimator`,
  `noisyStackedLSEstimator_sub_eq`, `l2_opNorm_noisyStackedLSEstimator_sub_le`,
  `noisyStackedLSEstimator_sub_eq_inv_smul`, `tendsto_noisyStackedLSEstimator_atTop`,
  `tendsto_modelCoeffError_noisyStackedLSEstimator_atTop`.

## Source correspondence

Formalizes `manuscript_arxiv.tex` (`arXiv:2405.08771v1`):
- Section 5.1 (`\label{sec:results}`, lines 387–391 & line 408):
  `stackedLibrary_transpose_mul_self`, `pinvCondNumber_eq_sqrt_l2CondNumber_transpose_mul_self`,
  `tendsto_pinvCondNumber_stackedLibrary_nhdsWithin_zero`,
  `tendsto_pinvCondNumber_stackedLibrary_exp_atBot`, `tendsto_pinvCondNumber_stackedLibrary_atTop`,
  `tendsto_pinvCondNumber_stackedLibrary_atTop_of_not_injective`,
  `exists_rank_deficient_att_not_tendsto_pinvCondNumber`,
  `exists_rank_deficient_tr_not_tendsto_pinvCondNumber`, `hopf_attractor_cubic_monomial_syzygy`,
  `exists_alpha_pinvCondNumber_lt_endpoints_and_one`.
- Section 5.1 (line 399) and Section 5.2 (lines 410–432): `noisyStackedLSEstimator`,
  `noisyStackedLSEstimator_sub_eq`, `l2_opNorm_noisyStackedLSEstimator_sub_le`,
  `noisyStackedLSEstimator_sub_eq_inv_smul`, `tendsto_noisyStackedLSEstimator_atTop`,
  `tendsto_modelCoeffError_noisyStackedLSEstimator_atTop`.

## Formalization Notes

Records the Section 5.1 line 408 log-scale limit notation and full-column-rank requirement for
finite condition-number limits; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2405_08771

open Filter Matrix
open scoped Matrix Topology

/-! ### 1. Gram-matrix decomposition and full-column-rank pseudoinverse conditioning -/

section GramAndPinvCond

/-- Weighted Gram-matrix decomposition of `stackedLibrary Θtr Θatt α`: for `0 ≤ α`,
`(stackedLibrary Θtr Θatt α)ᵀ * stackedLibrary Θtr Θatt α = Θtrᵀ * Θtr + α • (Θattᵀ * Θatt)`. -/
theorem stackedLibrary_transpose_mul_self {mtr ratt d : Type*} [Fintype mtr] [Fintype ratt]
    (Θtr : Matrix mtr d ℝ) (Θatt : Matrix ratt d ℝ) {α : ℝ} (hα : 0 ≤ α) :
    (stackedLibrary Θtr Θatt α)ᵀ * stackedLibrary Θtr Θatt α =
      Θtrᵀ * Θtr + α • (Θattᵀ * Θatt) := by
  rw [stackedLibrary_def]; ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
    Fintype.sum_sum_type, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, smul_eq_mul,
    Finset.mul_sum]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun r _ ↦ ?_)
  calc (Real.sqrt α * Θatt r i) * (Real.sqrt α * Θatt r j)
      = Real.sqrt α ^ 2 * (Θatt r i * Θatt r j) := by ring
    _ = α * (Θatt r i * Θatt r j) := by rw [Real.sq_sqrt hα]

/-- If `Θtr` has full column rank, then `stackedLibrary Θtr Θatt α` has full column rank for every
weight `α : ℝ`. -/
theorem injective_mulVec_stackedLibrary_of_tr {mtr ratt d : Type*} [Fintype d]
    {Θtr : Matrix mtr d ℝ} (Θatt : Matrix ratt d ℝ) (α : ℝ)
    (hΘtr : Function.Injective Θtr.mulVec) :
    Function.Injective (stackedLibrary Θtr Θatt α).mulVec := fun _ _ huv ↦ hΘtr <| by
  ext r; simpa [stackedLibrary_def, Matrix.fromRows_mulVec] using congrFun huv (Sum.inl r)

/-- If `Θatt` has full column rank, then `stackedLibrary Θtr Θatt α` has full column rank for every
strictly positive weight `0 < α`. -/
theorem injective_mulVec_stackedLibrary_of_att {mtr ratt d : Type*} [Fintype d]
    (Θtr : Matrix mtr d ℝ) {Θatt : Matrix ratt d ℝ} {α : ℝ} (hα : 0 < α)
    (hΘatt : Function.Injective Θatt.mulVec) :
    Function.Injective (stackedLibrary Θtr Θatt α).mulVec := fun _ _ huv ↦ hΘatt <| by
  ext r; have hr := congrFun huv (Sum.inr r)
  simp only [stackedLibrary_def, Matrix.fromRows_mulVec, Sum.elim_inr, Matrix.smul_mulVec,
    Pi.smul_apply, smul_eq_mul] at hr
  exact mul_left_cancel₀ (Real.sqrt_pos.mpr hα).ne' hr

/-- For `0 < α`, `stackedLibrary Θtr Θatt α` has full column rank if and only if the unweighted
stacked library `Matrix.fromRows Θtr Θatt` has full column rank. -/
theorem injective_mulVec_stackedLibrary_iff_fromRows {mtr ratt d : Type*} [Fintype d]
    (Θtr : Matrix mtr d ℝ) (Θatt : Matrix ratt d ℝ) {α : ℝ} (hα : 0 < α) :
    Function.Injective (stackedLibrary Θtr Θatt α).mulVec ↔
      Function.Injective (Matrix.fromRows Θtr Θatt).mulVec := by
  have hs : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  refine ⟨fun hinj u v huv ↦ hinj ?_, fun hinj u v huv ↦ hinj ?_⟩
  · have h1 : Θtr *ᵥ u = Θtr *ᵥ v := by
      ext r; simpa [Matrix.fromRows_mulVec] using congrFun huv (Sum.inl r)
    have h2 : Θatt *ᵥ u = Θatt *ᵥ v := by
      ext r; simpa [Matrix.fromRows_mulVec] using congrFun huv (Sum.inr r)
    rw [stackedLibrary_def, Matrix.fromRows_mulVec, Matrix.fromRows_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, h1, h2]
  · have h1 : Θtr *ᵥ u = Θtr *ᵥ v := by
      ext r; simpa [stackedLibrary_def, Matrix.fromRows_mulVec] using congrFun huv (Sum.inl r)
    have h2 : Θatt *ᵥ u = Θatt *ᵥ v := by
      ext r; have hr := congrFun huv (Sum.inr r)
      simp only [stackedLibrary_def, Matrix.fromRows_mulVec, Sum.elim_inr, Matrix.smul_mulVec,
        Pi.smul_apply, smul_eq_mul] at hr
      exact mul_left_cancel₀ hs hr
    rw [Matrix.fromRows_mulVec, Matrix.fromRows_mulVec, h1, h2]

/-- Over `ℝ`, full column rank (`Function.Injective A.mulVec`) implies `(Aᵀ * A).PosDef`. -/
theorem posDef_transpose_mul_self_of_injective {m d : Type*} [Fintype m] [Fintype d]
    {A : Matrix m d ℝ} (hA : Function.Injective A.mulVec) : (Aᵀ * A).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.conjTranspose_mul_self A hA

/-- Over `ℝ`, full column rank (`Function.Injective A.mulVec`) implies `IsUnit (Aᵀ * A)`. -/
theorem isUnit_transpose_mul_self_of_injective {m d : Type*} [Fintype m] [Fintype d]
    [DecidableEq d] {A : Matrix m d ℝ} (hA : Function.Injective A.mulVec) : IsUnit (Aᵀ * A) := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective A).mpr hA

/-- Over `ℝ`, if `A` has full column rank, `A.pinv = (Aᵀ * A)⁻¹ * Aᵀ`. -/
theorem pinv_eq_inv_transpose_mul_self {m d : Type*} [Fintype m] [Fintype d] [DecidableEq d]
    {A : Matrix m d ℝ} (hA : Function.Injective A.mulVec) : A.pinv = (Aᵀ * A)⁻¹ * Aᵀ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.pinv_eq_of_mulVec_injective hA

/-- Full-column-rank Gram formula for `Matrix.pinvCondNumber`: for any real matrix `A` with
injective `A.mulVec`, `A.pinvCondNumber = Real.sqrt (Aᵀ * A).l2CondNumber`. -/
theorem pinvCondNumber_eq_sqrt_l2CondNumber_transpose_mul_self {m d : Type*}
    [Fintype m] [DecidableEq m] [Fintype d] [DecidableEq d] {A : Matrix m d ℝ}
    (hA : Function.Injective A.mulVec) :
    A.pinvCondNumber = Real.sqrt (Aᵀ * A).l2CondNumber := by
  open scoped Matrix.Norms.L2Operator in
  let G : Matrix d d ℝ := Aᵀ * A
  have hdet : IsUnit G.det := G.isUnit_iff_isUnit_det.mp (isUnit_transpose_mul_self_of_injective hA)
  have hG_symm : Gᵀ = G := by simp [G, Matrix.transpose_mul]
  have hGinv_symm : (G⁻¹)ᵀ = G⁻¹ :=
    (Matrix.transpose_nonsing_inv G).trans (congrArg Inv.inv hG_symm)
  have hnormG : ‖G‖ = ‖A‖ ^ 2 := by
    change ‖Aᵀ * A‖ = ‖A‖ ^ 2
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose_mul_self, sq]
  have hpinv_prod : A.pinv * (A.pinv)ᵀ = G⁻¹ := by
    rw [pinv_eq_inv_transpose_mul_self hA, Matrix.transpose_mul, Matrix.transpose_transpose,
      hGinv_symm]
    calc G⁻¹ * Aᵀ * (A * G⁻¹) = (G⁻¹ * G) * G⁻¹ := by simp only [G, Matrix.mul_assoc]
      _ = G⁻¹ := by rw [G.nonsing_inv_mul hdet, Matrix.one_mul]
  have hnormGinv : ‖G⁻¹‖ = ‖A.pinv‖ ^ 2 := by
    rw [← hpinv_prod]
    calc ‖A.pinv * (A.pinv)ᵀ‖
        = ‖((A.pinv)ᴴ)ᴴ * (A.pinv)ᴴ‖ := by simp [Matrix.conjTranspose_eq_transpose_of_trivial]
      _ = ‖(A.pinv)ᴴ‖ * ‖(A.pinv)ᴴ‖ := Matrix.l2_opNorm_conjTranspose_mul_self (A.pinv)ᴴ
      _ = ‖A.pinv‖ ^ 2 := by rw [Matrix.l2_opNorm_conjTranspose, sq]
  rw [G.l2CondNumber_def, A.pinvCondNumber_def, hnormG, hnormGinv, ← mul_pow,
    Real.sqrt_sq (mul_nonneg (norm_nonneg A) (norm_nonneg A.pinv))]

/-- For `0 ≤ α` and full-column-rank `stackedLibrary Θtr Θatt α`, the Moore–Penrose condition
number equals `Real.sqrt (Θtrᵀ * Θtr + α • (Θattᵀ * Θatt)).l2CondNumber`. -/
theorem pinvCondNumber_stackedLibrary_eq_sqrt {mtr ratt d : Type*}
    [Fintype mtr] [DecidableEq mtr] [Fintype ratt] [DecidableEq ratt]
    [Fintype d] [DecidableEq d] {Θtr : Matrix mtr d ℝ} {Θatt : Matrix ratt d ℝ} {α : ℝ}
    (hα : 0 ≤ α) (hinj : Function.Injective (stackedLibrary Θtr Θatt α).mulVec) :
    (stackedLibrary Θtr Θatt α).pinvCondNumber =
      Real.sqrt (Θtrᵀ * Θtr + α • (Θattᵀ * Θatt)).l2CondNumber := by
  rw [pinvCondNumber_eq_sqrt_l2CondNumber_transpose_mul_self hinj,
    stackedLibrary_transpose_mul_self Θtr Θatt hα]

end GramAndPinvCond

/-! ### 2. Asymptotic conditioning limits under full column rank -/

section ConditioningLimits

private lemma tendsto_matrix_inv_of_isUnit {X d : Type*} [Fintype d]
    [DecidableEq d] {l : Filter X} {G : X → Matrix d d ℝ} {G₀ : Matrix d d ℝ}
    (hG : Filter.Tendsto G l (nhds G₀)) (hunit : IsUnit G₀) :
    Filter.Tendsto (fun x ↦ (G x)⁻¹) l (nhds G₀⁻¹) :=
  (continuousAt_id.matrix_inv (G₀.isUnit_iff_isUnit_det.mp hunit).ne_zero).tendsto.comp hG

private lemma tendsto_l2CondNumber_of_isUnit {X d : Type*} [Fintype d]
    [DecidableEq d] {l : Filter X} {G : X → Matrix d d ℝ} {G₀ : Matrix d d ℝ}
    (hG : Filter.Tendsto G l (nhds G₀)) (hunit : IsUnit G₀) :
    Filter.Tendsto (fun x ↦ (G x).l2CondNumber) l (nhds G₀.l2CondNumber) := by
  open scoped Matrix.Norms.L2Operator in
  have hinv := tendsto_matrix_inv_of_isUnit hG hunit
  simpa only [Matrix.l2CondNumber_def, Function.comp_def] using
    ((continuous_norm.tendsto G₀).comp hG).mul ((continuous_norm.tendsto G₀⁻¹).comp hinv)

/-- Right-hand small-weight limit ($\alpha \to 0^+$) of
`(stackedLibrary Θtr Θatt α).pinvCondNumber` under full column rank of `Θtr`. -/
theorem tendsto_pinvCondNumber_stackedLibrary_nhdsWithin_zero {mtr ratt d : Type*}
    [Fintype mtr] [DecidableEq mtr] [Fintype ratt] [DecidableEq ratt]
    [Fintype d] [DecidableEq d] {Θtr : Matrix mtr d ℝ} (Θatt : Matrix ratt d ℝ)
    (hΘtr : Function.Injective Θtr.mulVec) :
    Filter.Tendsto (fun α : ℝ ↦ (stackedLibrary Θtr Θatt α).pinvCondNumber)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds Θtr.pinvCondNumber) := by
  let G : ℝ → Matrix d d ℝ := fun α ↦ Θtrᵀ * Θtr + α • (Θattᵀ * Θatt)
  have hG_cont : Continuous G := continuous_const.add (continuous_id.smul continuous_const)
  have hG_tend : Filter.Tendsto G (nhdsWithin 0 (Set.Ioi 0)) (nhds (Θtrᵀ * Θtr)) := by
    simpa [G] using (hG_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcond_tend := (Real.continuous_sqrt.tendsto (Θtrᵀ * Θtr).l2CondNumber).comp
    (tendsto_l2CondNumber_of_isUnit hG_tend (isUnit_transpose_mul_self_of_injective hΘtr))
  rw [← pinvCondNumber_eq_sqrt_l2CondNumber_transpose_mul_self hΘtr] at hcond_tend
  refine hcond_tend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  exact (pinvCondNumber_stackedLibrary_eq_sqrt hα.le
    (injective_mulVec_stackedLibrary_of_tr Θatt α hΘtr)).symm

/-- Logarithmic-sweep limit ($\alpha = e^s$, $s \to -\infty$) of
`(stackedLibrary Θtr Θatt (Real.exp s)).pinvCondNumber`: when `Θtr` has full column rank, the
condition number converges to `Θtr.pinvCondNumber` along `Filter.atBot`. -/
theorem tendsto_pinvCondNumber_stackedLibrary_exp_atBot {mtr ratt d : Type*}
    [Fintype mtr] [DecidableEq mtr] [Fintype ratt] [DecidableEq ratt]
    [Fintype d] [DecidableEq d] {Θtr : Matrix mtr d ℝ} (Θatt : Matrix ratt d ℝ)
    (hΘtr : Function.Injective Θtr.mulVec) :
    Filter.Tendsto (fun s : ℝ ↦ (stackedLibrary Θtr Θatt (Real.exp s)).pinvCondNumber)
      Filter.atBot (nhds Θtr.pinvCondNumber) :=
  (tendsto_pinvCondNumber_stackedLibrary_nhdsWithin_zero Θatt hΘtr).comp <|
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Real.exp Real.tendsto_exp_atBot
      (Filter.Eventually.of_forall Real.exp_pos)

/-- Large-weight limit ($\alpha \to +\infty$) of `(stackedLibrary Θtr Θatt α).pinvCondNumber`:
when `Θatt` has full column rank, `(stackedLibrary Θtr Θatt α).pinvCondNumber` converges to
`Θatt.pinvCondNumber` along `Filter.atTop`. -/
theorem tendsto_pinvCondNumber_stackedLibrary_atTop {mtr ratt d : Type*}
    [Fintype mtr] [DecidableEq mtr] [Fintype ratt] [DecidableEq ratt]
    [Fintype d] [DecidableEq d] (Θtr : Matrix mtr d ℝ) {Θatt : Matrix ratt d ℝ}
    (hΘatt : Function.Injective Θatt.mulVec) :
    Filter.Tendsto (fun α : ℝ ↦ (stackedLibrary Θtr Θatt α).pinvCondNumber)
      Filter.atTop (nhds Θatt.pinvCondNumber) := by
  let H : ℝ → Matrix d d ℝ := fun α ↦ α⁻¹ • (Θtrᵀ * Θtr) + Θattᵀ * Θatt
  have hinv0 : Filter.Tendsto (fun α : ℝ ↦ α⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_zero
  have hH_tend : Filter.Tendsto H Filter.atTop (nhds (Θattᵀ * Θatt)) := by
    have hsmul : Filter.Tendsto (fun α : ℝ ↦ α⁻¹ • (Θtrᵀ * Θtr)) Filter.atTop (nhds 0) := by
      simpa using hinv0.smul_const (Θtrᵀ * Θtr)
    simpa [H] using hsmul.add_const (Θattᵀ * Θatt)
  have hcond_tend := (Real.continuous_sqrt.tendsto (Θattᵀ * Θatt).l2CondNumber).comp
    (tendsto_l2CondNumber_of_isUnit hH_tend (isUnit_transpose_mul_self_of_injective hΘatt))
  rw [← pinvCondNumber_eq_sqrt_l2CondNumber_transpose_mul_self hΘatt] at hcond_tend
  refine hcond_tend.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with α hα
  change Real.sqrt (α⁻¹ • (Θtrᵀ * Θtr) + Θattᵀ * Θatt).l2CondNumber =
    (stackedLibrary Θtr Θatt α).pinvCondNumber
  rw [pinvCondNumber_stackedLibrary_eq_sqrt hα.le
    (injective_mulVec_stackedLibrary_of_att Θtr hα hΘatt)]
  have hscale : α⁻¹ • (Θtrᵀ * Θtr + α • (Θattᵀ * Θatt)) =
      α⁻¹ • (Θtrᵀ * Θtr) + Θattᵀ * Θatt := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
  rw [← hscale, Matrix.l2CondNumber_smul_of_ne_zero _ (inv_ne_zero hα.ne')]

end ConditioningLimits

/-! ### 3. Rank-deficient divergence, `Fin 2` counterexamples, and Hopf attractor syzygy -/

section RankDeficientDivergence

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_le_fromRows_right {m₁ m₂ d : Type*} [Fintype m₁] [Fintype m₂]
    [Fintype d] [DecidableEq d] (A : Matrix m₁ d ℝ) (B : Matrix m₂ d ℝ) :
    ‖B‖ ≤ ‖Matrix.fromRows A B‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  have hsq : ‖B.toEuclideanLin x‖ ^ 2 ≤ ‖(Matrix.fromRows A B).toEuclideanLin x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    have hact : ((Matrix.fromRows A B).toEuclideanLin x).ofLp =
        Sum.elim (A *ᵥ x.ofLp) (B *ᵥ x.ofLp) := Matrix.fromRows_mulVec A B x.ofLp
    rw [hact]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).trans
    ((Matrix.fromRows A B).l2_opNorm_mulVec x)

private lemma injective_fromRows_swap {mtr ratt d : Type*} [Fintype d]
    {Θtr : Matrix mtr d ℝ} {Θatt : Matrix ratt d ℝ}
    (hstack : Function.Injective (Matrix.fromRows Θtr Θatt).mulVec) :
    Function.Injective (Matrix.fromRows Θatt Θtr).mulVec := fun u v huv ↦ hstack <| by
  have h1 : Θatt *ᵥ u = Θatt *ᵥ v := by
    ext r; simpa [Matrix.fromRows_mulVec] using congrFun huv (Sum.inl r)
  have h2 : Θtr *ᵥ u = Θtr *ᵥ v := by
    ext r; simpa [Matrix.fromRows_mulVec] using congrFun huv (Sum.inr r)
  rw [Matrix.fromRows_mulVec, Matrix.fromRows_mulVec, h1, h2]

/-- Rank-deficient large-weight divergence: if `Matrix.fromRows Θtr Θatt` has full column rank,
`Θatt ≠ 0`, and `¬ Function.Injective Θatt.mulVec`, then
`(stackedLibrary Θtr Θatt α).pinvCondNumber` diverges to `+∞` as $\alpha \to +\infty$. -/
theorem tendsto_pinvCondNumber_stackedLibrary_atTop_of_not_injective {mtr ratt d : Type*}
    [Fintype mtr] [DecidableEq mtr] [Fintype ratt] [DecidableEq ratt]
    [Fintype d] [DecidableEq d] {Θtr : Matrix mtr d ℝ} {Θatt : Matrix ratt d ℝ}
    (hstack : Function.Injective (Matrix.fromRows Θtr Θatt).mulVec)
    (hΘatt_ne : Θatt ≠ 0) (hdep : ¬ Function.Injective Θatt.mulVec) :
    Filter.Tendsto (fun α : ℝ ↦ (stackedLibrary Θtr Θatt α).pinvCondNumber)
      Filter.atTop Filter.atTop := by
  open scoped Matrix.Norms.L2Operator in
  simp only [Function.Injective, not_forall] at hdep
  obtain ⟨u₁, u₂, huv, hne_u⟩ := hdep
  let v : d → ℝ := u₁ - u₂
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne_u
  have hΘatt_v : Θatt *ᵥ v = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  have hΘtr_v_ne : Θtr *ᵥ v ≠ 0 := fun h0 ↦ hv_ne <| hstack <| by
    rw [Matrix.mulVec_zero, Matrix.fromRows_mulVec, h0, hΘatt_v]; ext (_ | _) <;> rfl
  let vE : EuclideanSpace ℝ d := WithLp.toLp 2 v
  let wE : EuclideanSpace ℝ mtr := WithLp.toLp 2 (Θtr *ᵥ v)
  have hvE_pos : 0 < ‖vE‖ := norm_pos_iff.mpr fun h ↦ hv_ne (congrArg WithLp.ofLp h)
  have hwE_pos : 0 < ‖wE‖ := norm_pos_iff.mpr fun h ↦ hΘtr_v_ne (congrArg WithLp.ofLp h)
  let c : ℝ := ‖Θatt‖ * (‖vE‖ / ‖wE‖)
  have hc_pos : 0 < c := mul_pos (norm_pos_iff.mpr hΘatt_ne) (div_pos hvE_pos hwE_pos)
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ (Real.tendsto_sqrt_atTop.atTop_mul_const hc_pos)
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with α hα
  let S := stackedLibrary Θtr Θatt α
  have hinj := (injective_mulVec_stackedLibrary_iff_fromRows Θtr Θatt hα).mpr hstack
  have hleft := Matrix.pinv_toEuclideanLin_toEuclideanLin_of_mulVec_injective hinj vE
  have hSv_norm : ‖S.toEuclideanLin vE‖ = ‖wE‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hSv : (S.toEuclideanLin vE).ofLp = Sum.elim (Θtr *ᵥ v) 0 := by
      change stackedLibrary Θtr Θatt α *ᵥ v = _
      rw [stackedLibrary_def, Matrix.fromRows_mulVec, Matrix.smul_mulVec, hΘatt_v, smul_zero]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, hSv]; simp [wE]
  have hpinv_lb : ‖vE‖ / ‖wE‖ ≤ ‖S.pinv‖ := by
    rw [div_le_iff₀ hwE_pos, ← hleft, ← hSv_norm]
    exact S.pinv.l2_opNorm_mulVec (S.toEuclideanLin vE)
  have hS_lb : Real.sqrt α * ‖Θatt‖ ≤ ‖S‖ := by
    dsimp only [S]; rw [stackedLibrary_def]
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg α)] using
      l2_opNorm_le_fromRows_right Θtr (Real.sqrt α • Θatt)
  calc Real.sqrt α * c = (Real.sqrt α * ‖Θatt‖) * (‖vE‖ / ‖wE‖) := by dsimp only [c]; ring
    _ ≤ ‖S‖ * ‖S.pinv‖ :=
        mul_le_mul hS_lb hpinv_lb (div_nonneg hvE_pos.le hwE_pos.le) (norm_nonneg S)
    _ = S.pinvCondNumber := S.pinvCondNumber_def.symm

/-- Reciprocal-weight duality: when `Matrix.fromRows Θtr Θatt` has full column rank and `0 < α`,
`(stackedLibrary Θtr Θatt α).pinvCondNumber = (stackedLibrary Θatt Θtr α⁻¹).pinvCondNumber`. -/
theorem pinvCondNumber_stackedLibrary_inv {mtr ratt d : Type*}
    [Fintype mtr] [DecidableEq mtr] [Fintype ratt] [DecidableEq ratt]
    [Fintype d] [DecidableEq d] {Θtr : Matrix mtr d ℝ} {Θatt : Matrix ratt d ℝ}
    (hstack : Function.Injective (Matrix.fromRows Θtr Θatt).mulVec) {α : ℝ} (hα : 0 < α) :
    (stackedLibrary Θtr Θatt α).pinvCondNumber =
      (stackedLibrary Θatt Θtr α⁻¹).pinvCondNumber := by
  have hinj1 := (injective_mulVec_stackedLibrary_iff_fromRows Θtr Θatt hα).mpr hstack
  have hinj2 := (injective_mulVec_stackedLibrary_iff_fromRows Θatt Θtr (inv_pos.mpr hα)).mpr
    (injective_fromRows_swap hstack)
  rw [pinvCondNumber_stackedLibrary_eq_sqrt hα.le hinj1,
    pinvCondNumber_stackedLibrary_eq_sqrt (inv_pos.mpr hα).le hinj2]
  have hscale : α⁻¹ • (Θtrᵀ * Θtr + α • (Θattᵀ * Θatt)) = Θattᵀ * Θatt + α⁻¹ • (Θtrᵀ * Θtr) := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hα.ne', one_smul, add_comm]
  rw [← hscale, Matrix.l2CondNumber_smul_of_ne_zero _ (inv_ne_zero hα.ne')]

/-- Rank-deficient small-weight divergence: if `Matrix.fromRows Θtr Θatt` has full column rank,
`Θtr ≠ 0`, and `¬ Function.Injective Θtr.mulVec`, then `(stackedLibrary Θtr Θatt α).pinvCondNumber`
diverges to `+∞` along `nhdsWithin 0 (Set.Ioi 0)`. -/
theorem tendsto_pinvCondNumber_stackedLibrary_nhdsWithin_zero_of_not_injective
    {mtr ratt d : Type*} [Fintype mtr] [DecidableEq mtr] [Fintype ratt] [DecidableEq ratt]
    [Fintype d] [DecidableEq d] {Θtr : Matrix mtr d ℝ} {Θatt : Matrix ratt d ℝ}
    (hstack : Function.Injective (Matrix.fromRows Θtr Θatt).mulVec)
    (hΘtr_ne : Θtr ≠ 0) (hdep : ¬ Function.Injective Θtr.mulVec) :
    Filter.Tendsto (fun α : ℝ ↦ (stackedLibrary Θtr Θatt α).pinvCondNumber)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  refine ((tendsto_pinvCondNumber_stackedLibrary_atTop_of_not_injective
    (injective_fromRows_swap hstack) hΘtr_ne hdep).comp tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  exact (pinvCondNumber_stackedLibrary_inv hstack hα).symm

private lemma pinvCondNumber_diagonal_one_zero :
    (Matrix.diagonal ![(1 : ℝ), 0]).pinvCondNumber = 1 := by
  open scoped Matrix.Norms.L2Operator in
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 0]
  have hDD : D * D = D := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; fin_cases i <;> norm_num
  have hDh : Dᴴ = D := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
  have hpinv : D.pinv = D := Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr
    ⟨by rw [hDD, hDD], by rw [hDD, hDD], by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul,
      hDh, hDD], by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hDh, hDD]⟩
  have hnorm : ‖D‖ = 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> simp)
      (by simpa using norm_le_pi_norm ![(1 : ℝ), 0] 0)
  change D.pinvCondNumber = 1; rw [D.pinvCondNumber_def, hpinv, hnorm, mul_one]

private lemma not_tendsto_nhds_of_tendsto_atTop {l : Filter ℝ} [l.NeBot] {f : ℝ → ℝ}
    (hdiv : Filter.Tendsto f l Filter.atTop) (c : ℝ) : ¬ Filter.Tendsto f l (nhds c) := fun hc ↦ by
  obtain ⟨x, hx1, hx2⟩ := ((hdiv.eventually_ge_atTop (c + 1)).and
    (Metric.tendsto_nhds.mp hc 1 zero_lt_one)).exists
  rw [Real.dist_eq, abs_lt] at hx2; linarith

/-- Concrete `Fin 2` counterexample at $\alpha \to +\infty$: `Θtr = 1` and rank-deficient
`Θatt = Matrix.diagonal ![1, 0]` satisfy `Θatt.pinvCondNumber = 1`, yet
`(stackedLibrary Θtr Θatt α).pinvCondNumber` diverges to `+∞`. -/
theorem exists_rank_deficient_att_not_tendsto_pinvCondNumber :
    ∃ Θtr Θatt : Matrix (Fin 2) (Fin 2) ℝ,
      Function.Injective (Matrix.fromRows Θtr Θatt).mulVec ∧ Θatt ≠ 0 ∧ Θatt.pinvCondNumber = 1 ∧
      Filter.Tendsto (fun α : ℝ ↦ (stackedLibrary Θtr Θatt α).pinvCondNumber)
        Filter.atTop Filter.atTop ∧
      ¬ Filter.Tendsto (fun α : ℝ ↦ (stackedLibrary Θtr Θatt α).pinvCondNumber)
        Filter.atTop (nhds Θatt.pinvCondNumber) := by
  let Θtr : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Θatt : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 0]
  have hstack : Function.Injective (Matrix.fromRows Θtr Θatt).mulVec := fun _ _ huv ↦ by
    ext i; simpa [Θtr, Matrix.fromRows_mulVec] using congrFun huv (Sum.inl i)
  have hΘatt_ne : Θatt ≠ 0 := fun h0 ↦ by simpa [Θatt] using congrFun (congrFun h0 0) 0
  have hdep : ¬ Function.Injective Θatt.mulVec := fun hinj ↦ by
    have h01 : Θatt *ᵥ ![0, 1] = Θatt *ᵥ ![0, 0] := by
      ext i; fin_cases i <;> simp [Θatt, Matrix.mulVec_diagonal]
    have heq := congrFun (hinj h01) 1; norm_num at heq
  have hdiv := tendsto_pinvCondNumber_stackedLibrary_atTop_of_not_injective hstack hΘatt_ne hdep
  exact ⟨Θtr, Θatt, hstack, hΘatt_ne, pinvCondNumber_diagonal_one_zero, hdiv,
    not_tendsto_nhds_of_tendsto_atTop hdiv Θatt.pinvCondNumber⟩

/-- Concrete `Fin 2` counterexample at $\alpha \to 0^+$: rank-deficient
`Θtr = Matrix.diagonal ![1, 0]` and `Θatt = 1` satisfy `Θtr.pinvCondNumber = 1`, yet
`(stackedLibrary Θtr Θatt α).pinvCondNumber` diverges to `+∞` on `nhdsWithin 0 (Set.Ioi 0)`. -/
theorem exists_rank_deficient_tr_not_tendsto_pinvCondNumber :
    ∃ Θtr Θatt : Matrix (Fin 2) (Fin 2) ℝ,
      Function.Injective (Matrix.fromRows Θtr Θatt).mulVec ∧ Θtr ≠ 0 ∧ Θtr.pinvCondNumber = 1 ∧
      Filter.Tendsto (fun α : ℝ ↦ (stackedLibrary Θtr Θatt α).pinvCondNumber)
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
      ¬ Filter.Tendsto (fun α : ℝ ↦ (stackedLibrary Θtr Θatt α).pinvCondNumber)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds Θtr.pinvCondNumber) := by
  let Θtr : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 0]
  let Θatt : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hstack : Function.Injective (Matrix.fromRows Θtr Θatt).mulVec := fun _ _ huv ↦ by
    ext i; simpa [Θatt, Matrix.fromRows_mulVec] using congrFun huv (Sum.inr i)
  have hΘtr_ne : Θtr ≠ 0 := fun h0 ↦ by simpa [Θtr] using congrFun (congrFun h0 0) 0
  have hdep : ¬ Function.Injective Θtr.mulVec := fun hinj ↦ by
    have h01 : Θtr *ᵥ ![0, 1] = Θtr *ᵥ ![0, 0] := by
      ext i; fin_cases i <;> simp [Θtr, Matrix.mulVec_diagonal]
    have heq := congrFun (hinj h01) 1; norm_num at heq
  have hdiv := tendsto_pinvCondNumber_stackedLibrary_nhdsWithin_zero_of_not_injective
    hstack hΘtr_ne hdep
  exact ⟨Θtr, Θatt, hstack, hΘtr_ne, pinvCondNumber_diagonal_one_zero, hdiv,
    not_tendsto_nhds_of_tendsto_atTop hdiv Θtr.pinvCondNumber⟩

/-- Pointwise cubic polynomial syzygy on supercritical Hopf normal-form attractors (`x = 0` or
`x = hopfLimitCycle μ φ t` with `0 ≤ μ`). -/
theorem hopf_attractor_cubic_syzygy_eval {x : Fin 2 → ℝ} {μ : ℝ}
    (hx : x = 0 ∨ (0 ≤ μ ∧ ∃ φ t : ℝ, x = hopfLimitCycle μ φ t)) :
    μ * x 0 - x 0 ^ 3 - x 0 * x 1 ^ 2 = 0 ∧ μ * x 1 - x 0 ^ 2 * x 1 - x 1 ^ 3 = 0 := by
  rcases hx with rfl | ⟨hμ, φ, t, rfl⟩
  · simp
  · have hrad := hopfLimitCycle_radiusSq hμ φ t
    exact ⟨by linear_combination -hopfLimitCycle μ φ t 0 * hrad,
      by linear_combination -hopfLimitCycle μ φ t 1 * hrad⟩

/-- Column-rank deficiency of any candidate library `libraryMatrix θ x μ` containing $\mu x_0$,
$x_0^3$, and $x_0 x_1^2$ when evaluated solely on supercritical Hopf attractor samples. -/
theorem hopf_attractor_cubic_monomial_syzygy {r d : Type*} [Fintype d]
    {θ : d → (Fin 2 → ℝ) → ℝ → ℝ} {k₁ k₂ k₃ : d}
    (hθ₁ : ∀ (z : Fin 2 → ℝ) (m : ℝ), θ k₁ z m = z 0 * m)
    (hθ₂ : ∀ (z : Fin 2 → ℝ) (m : ℝ), θ k₂ z m = z 0 ^ 3)
    (hθ₃ : ∀ (z : Fin 2 → ℝ) (m : ℝ), θ k₃ z m = z 0 * z 1 ^ 2)
    (x : r → Fin 2 → ℝ) (μ : r → ℝ)
    (hatt : ∀ j : r, x j = 0 ∨ (0 ≤ μ j ∧ ∃ φ t : ℝ, x j = hopfLimitCycle (μ j) φ t)) :
    (∀ j : r, μ j * x j 0 - x j 0 ^ 3 - x j 0 * x j 1 ^ 2 = 0) ∧
    (∃ v : d → ℝ, v ≠ 0 ∧ libraryMatrix θ x μ *ᵥ v = 0) ∧
    ¬ Function.Injective (libraryMatrix θ x μ).mulVec := by
  classical
  have hk₁₂ : k₁ ≠ k₂ := fun h ↦ by
    have heq := (hθ₁ ![1, 0] 0).symm.trans (h ▸ hθ₂ ![1, 0] 0); simp at heq
  have hk₁₃ : k₁ ≠ k₃ := fun h ↦ by
    have heq := (hθ₁ ![1, 0] 1).symm.trans (h ▸ hθ₃ ![1, 0] 1); simp at heq
  have hrow : ∀ j : r, μ j * x j 0 - x j 0 ^ 3 - x j 0 * x j 1 ^ 2 = 0 :=
    fun j ↦ (hopf_attractor_cubic_syzygy_eval (hatt j)).1
  let v : d → ℝ := Pi.single k₁ 1 - Pi.single k₂ 1 - Pi.single k₃ 1
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have hk := congrFun hv0 k₁
    simp only [v, Pi.sub_apply, Pi.zero_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hk₁₂, Pi.single_eq_of_ne hk₁₃] at hk; norm_num at hk
  have hmul0 : libraryMatrix θ x μ *ᵥ v = 0 := by
    ext j; simp only [v, Matrix.mulVec_sub, Matrix.mulVec_single_one, Pi.sub_apply, Pi.zero_apply,
      Matrix.col_apply, libraryMatrix_apply, hθ₁, hθ₂, hθ₃]
    linarith [hrow j]
  exact ⟨hrow, ⟨v, hv_ne, hmul0⟩, fun hinj ↦ hv_ne (hinj (hmul0.trans (Matrix.mulVec_zero _).symm))⟩

end RankDeficientDivergence

/-! ### 4. Interior conditioning minimum away from $\alpha = 1$ -/

section InteriorMinimum

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_diagonal_fin_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖(Matrix.diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ)‖ = max a b := by
  rw [Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (le_max_of_le_left ha)).mpr fun i ↦ ?_)
    (max_le (by simpa [Real.norm_eq_abs, abs_of_nonneg ha] using norm_le_pi_norm ![a, b] 0)
      (by simpa [Real.norm_eq_abs, abs_of_nonneg hb] using norm_le_pi_norm ![a, b] 1))
  fin_cases i <;> simp [Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]

private lemma l2CondNumber_diagonal_fin_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Matrix.diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ).l2CondNumber =
      max a b * max a⁻¹ b⁻¹ := by
  open scoped Matrix.Norms.L2Operator in
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, b]
  have hinv : D⁻¹ = Matrix.diagonal ![a⁻¹, b⁻¹] := Matrix.inv_eq_right_inv <| by
    rw [Matrix.diagonal_mul_diagonal]
    have hmul : (fun i : Fin 2 ↦ (![a, b] i) * (![a⁻¹, b⁻¹] i)) = 1 := by
      funext i; fin_cases i <;> simp [mul_inv_cancel₀ ha.ne', mul_inv_cancel₀ hb.ne']
    rw [hmul]; rfl
  change D.l2CondNumber = max a b * max a⁻¹ b⁻¹
  rw [D.l2CondNumber_def, hinv, l2_opNorm_diagonal_fin_two ha.le hb.le,
    l2_opNorm_diagonal_fin_two (inv_nonneg.mpr ha.le) (inv_nonneg.mpr hb.le)]

/-- Explicit full-column-rank witness demonstrating that the minimum of
`(stackedLibrary Θtr Θatt α).pinvCondNumber` over `α ≥ 0` can occur at an interior trade-off
weight `αstar ≠ 1`, strictly below both endpoint limits `Θtr.pinvCondNumber` and
`Θatt.pinvCondNumber` as well as the unweighted standard-SINDy value at `α = 1`. -/
theorem exists_alpha_pinvCondNumber_lt_endpoints_and_one :
    ∃ (Θtr Θatt : Matrix (Fin 2) (Fin 2) ℝ) (αstar : ℝ),
      0 < αstar ∧ αstar ≠ 1 ∧
      Function.Injective Θtr.mulVec ∧ Function.Injective Θatt.mulVec ∧
      (stackedLibrary Θtr Θatt αstar).pinvCondNumber = 1 ∧
      (∀ α : ℝ, 0 ≤ α →
        (stackedLibrary Θtr Θatt αstar).pinvCondNumber ≤
          (stackedLibrary Θtr Θatt α).pinvCondNumber) ∧
      (stackedLibrary Θtr Θatt αstar).pinvCondNumber < Θtr.pinvCondNumber ∧
      (stackedLibrary Θtr Θatt αstar).pinvCondNumber < Θatt.pinvCondNumber ∧
      (stackedLibrary Θtr Θatt αstar).pinvCondNumber <
        (stackedLibrary Θtr Θatt 1).pinvCondNumber := by
  let Θtr : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(10 : ℝ), 1]
  let Θatt : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 / 10 : ℝ), 1]
  have hΘtr_unit : IsUnit Θtr := by
    rw [Θtr.isUnit_iff_isUnit_det]; simp [Θtr, Matrix.det_diagonal, Fin.prod_univ_two]
  have hΘatt_unit : IsUnit Θatt := by
    rw [Θatt.isUnit_iff_isUnit_det]; simp [Θatt, Matrix.det_diagonal, Fin.prod_univ_two]
  have hΘtr_inj : Function.Injective Θtr.mulVec :=
    Θtr.mulVec_injective_iff_isUnit.mpr hΘtr_unit
  have hΘatt_inj : Function.Injective Θatt.mulVec :=
    Θatt.mulVec_injective_iff_isUnit.mpr hΘatt_unit
  have hcond_tr : Θtr.pinvCondNumber = 10 := by
    rw [Matrix.pinvCondNumber_eq_l2CondNumber hΘtr_unit,
      l2CondNumber_diagonal_fin_two (by norm_num) (by norm_num)]; norm_num
  have hcond_att : Θatt.pinvCondNumber = 10 := by
    rw [Matrix.pinvCondNumber_eq_l2CondNumber hΘatt_unit,
      l2CondNumber_diagonal_fin_two (by norm_num) (by norm_num)]; norm_num
  have hgram_100 : Θtrᵀ * Θtr + (100 : ℝ) • (Θattᵀ * Θatt) =
      (101 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Θtr, Θatt, Matrix.diagonal_mul_diagonal] <;>
      norm_num
  have hcond_100 : (stackedLibrary Θtr Θatt 100).pinvCondNumber = 1 := by
    rw [pinvCondNumber_stackedLibrary_eq_sqrt (by norm_num)
      (injective_mulVec_stackedLibrary_of_tr Θatt 100 hΘtr_inj), hgram_100,
      Matrix.l2CondNumber_smul_of_ne_zero _ (by norm_num), Matrix.l2CondNumber_one, Real.sqrt_one]
  have hgram_1 : Θtrᵀ * Θtr + (1 : ℝ) • (Θattᵀ * Θatt) =
      Matrix.diagonal ![(10001 / 100 : ℝ), 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Θtr, Θatt, Matrix.diagonal_mul_diagonal] <;>
      norm_num
  have hcond_1 : 1 < (stackedLibrary Θtr Θatt 1).pinvCondNumber := by
    rw [pinvCondNumber_stackedLibrary_eq_sqrt zero_le_one
      (injective_mulVec_stackedLibrary_of_tr Θatt 1 hΘtr_inj), hgram_1,
      l2CondNumber_diagonal_fin_two (by norm_num) (by norm_num)]
    have hval : max (10001 / 100 : ℝ) 2 * max (10001 / 100 : ℝ)⁻¹ (2 : ℝ)⁻¹ = 10001 / 200 := by
      norm_num
    rw [hval, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hmin : ∀ α : ℝ, 0 ≤ α → 1 ≤ (stackedLibrary Θtr Θatt α).pinvCondNumber := fun α _ ↦
    Matrix.one_le_pinvCondNumber fun h0 ↦ by
      simpa [stackedLibrary_def, Θtr] using congrFun (congrFun h0 (Sum.inl 0)) 0
  refine ⟨Θtr, Θatt, 100, by norm_num, by norm_num, hΘtr_inj, hΘatt_inj, hcond_100,
    fun α hα ↦ hcond_100.symm ▸ hmin α hα, by rw [hcond_100, hcond_tr]; norm_num,
    by rw [hcond_100, hcond_att]; norm_num, by rwa [hcond_100]⟩

end InteriorMinimum

/-! ### 5. Transient-only noise perturbation and $O(1/\alpha)$ high-$\alpha$ suppression -/

section TransientNoiseSuppression

/-- Stacked least-squares coefficient estimator
$\Theta_\alpha^+ [\dot{X}_{\mathrm{tr}} + E_{\mathrm{tr}}; \sqrt{\alpha}\,\dot{X}_{\mathrm{att}}]$
under additive transient derivative measurement noise $E_{\mathrm{tr}}$. -/
noncomputable def noisyStackedLSEstimator {mtr ratt d n : Type*}
    [Fintype mtr] [Fintype ratt] [Fintype d]
    (Xtrdot Etr : Matrix mtr n ℝ) (Θtr : Matrix mtr d ℝ)
    (Xattdot : Matrix ratt n ℝ) (Θatt : Matrix ratt d ℝ) (α : ℝ) : Matrix d n ℝ :=
  (stackedLibrary Θtr Θatt α).pinv * stackedDeriv (Xtrdot + Etr) Xattdot α
lemma noisyStackedLSEstimator_def {mtr ratt d n : Type*} [Fintype mtr] [Fintype ratt] [Fintype d]
    (Xtrdot Etr : Matrix mtr n ℝ) (Θtr : Matrix mtr d ℝ)
    (Xattdot : Matrix ratt n ℝ) (Θatt : Matrix ratt d ℝ) (α : ℝ) :
    noisyStackedLSEstimator Xtrdot Etr Θtr Xattdot Θatt α =
      (stackedLibrary Θtr Θatt α).pinv * stackedDeriv (Xtrdot + Etr) Xattdot α := rfl
@[simp, grind =] lemma noisyStackedLSEstimator_zero_noise {mtr ratt d n : Type*}
    [Fintype mtr] [Fintype ratt] [Fintype d] (Xtrdot : Matrix mtr n ℝ) (Θtr : Matrix mtr d ℝ)
    (Xattdot : Matrix ratt n ℝ) (Θatt : Matrix ratt d ℝ) (α : ℝ) :
    noisyStackedLSEstimator Xtrdot 0 Θtr Xattdot Θatt α =
      (stackedLibrary Θtr Θatt α).pinv * stackedDeriv Xtrdot Xattdot α := by
  rw [noisyStackedLSEstimator_def, add_zero]

/-- Exact estimation-error decomposition under noiseless consistency (`Θtr * Ξtrue = Xtrdot` and
`Θatt * Ξtrue = Xattdot`) when `stackedLibrary Θtr Θatt α` has full column rank. -/
theorem noisyStackedLSEstimator_sub_eq {mtr ratt d n : Type*} [Fintype mtr] [Fintype ratt]
    [Fintype d] {Xtrdot : Matrix mtr n ℝ} (Etr : Matrix mtr n ℝ) {Θtr : Matrix mtr d ℝ}
    {Xattdot : Matrix ratt n ℝ} {Θatt : Matrix ratt d ℝ} {Ξtrue : Matrix d n ℝ} {α : ℝ}
    (hXtr : Θtr * Ξtrue = Xtrdot) (hXatt : Θatt * Ξtrue = Xattdot)
    (hinj : Function.Injective (stackedLibrary Θtr Θatt α).mulVec) :
    noisyStackedLSEstimator Xtrdot Etr Θtr Xattdot Θatt α - Ξtrue =
      (stackedLibrary Θtr Θatt α).pinv * Matrix.fromRows Etr (0 : Matrix ratt n ℝ) := by
  classical
  have hsplit : stackedDeriv (Xtrdot + Etr) Xattdot α =
      stackedLibrary Θtr Θatt α * Ξtrue + Matrix.fromRows Etr (0 : Matrix ratt n ℝ) := by
    rw [stackedDeriv_def, stackedLibrary_def, Matrix.fromRows_mul, Matrix.smul_mul, hXtr, hXatt]
    ext (_ | _) _ <;> simp
  rw [noisyStackedLSEstimator_def, hsplit, Matrix.mul_add, ← Matrix.mul_assoc,
    Matrix.pinv_mul_self_of_mulVec_injective hinj, Matrix.one_mul, add_sub_cancel_left]

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_fromRows_zero {mtr ratt n : Type*} [Fintype mtr] [Fintype ratt]
    [Fintype n] [DecidableEq n] (Etr : Matrix mtr n ℝ) :
    ‖Matrix.fromRows Etr (0 : Matrix ratt n ℝ)‖ = ‖Etr‖ := by
  let F := Matrix.fromRows Etr (0 : Matrix ratt n ℝ)
  have heq : ∀ x : EuclideanSpace ℝ n, ‖F.toEuclideanLin x‖ = ‖Etr.toEuclideanLin x‖ := fun x ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hact : (F.toEuclideanLin x).ofLp = Sum.elim (Etr *ᵥ x.ofLp) 0 := by
      change F *ᵥ x.ofLp = _; rw [Matrix.fromRows_mulVec, Matrix.zero_mulVec]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, hact]; simp
  refine le_antisymm ?_ ?_ <;> rw [Matrix.l2_opNorm_def] <;>
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  · exact (heq x).le.trans (Etr.l2_opNorm_mulVec x)
  · exact (heq x).symm.le.trans (F.l2_opNorm_mulVec x)

open scoped Matrix.Norms.L2Operator in
/-- Spectral conditioning perturbation bound for `noisyStackedLSEstimator` under noiseless
consistency, full column rank, and `stackedLibrary Θtr Θatt α ≠ 0`. -/
theorem l2_opNorm_noisyStackedLSEstimator_sub_le {mtr ratt d n : Type*}
    [Fintype mtr] [DecidableEq mtr] [Fintype ratt] [DecidableEq ratt]
    [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
    {Xtrdot : Matrix mtr n ℝ} (Etr : Matrix mtr n ℝ) {Θtr : Matrix mtr d ℝ}
    {Xattdot : Matrix ratt n ℝ} {Θatt : Matrix ratt d ℝ} {Ξtrue : Matrix d n ℝ} {α : ℝ}
    (hXtr : Θtr * Ξtrue = Xtrdot) (hXatt : Θatt * Ξtrue = Xattdot)
    (hinj : Function.Injective (stackedLibrary Θtr Θatt α).mulVec)
    (hne : stackedLibrary Θtr Θatt α ≠ 0) :
    ‖noisyStackedLSEstimator Xtrdot Etr Θtr Xattdot Θatt α - Ξtrue‖ ≤
      ((stackedLibrary Θtr Θatt α).pinvCondNumber / ‖stackedLibrary Θtr Θatt α‖) * ‖Etr‖ := by
  let S := stackedLibrary Θtr Θatt α
  have hpinv_eq : ‖S.pinv‖ = S.pinvCondNumber / ‖S‖ := by
    rw [S.pinvCondNumber_def, mul_div_cancel_left₀ _ (norm_pos_iff.mpr hne).ne']
  rw [noisyStackedLSEstimator_sub_eq Etr hXtr hXatt hinj]
  calc ‖S.pinv * Matrix.fromRows Etr (0 : Matrix ratt n ℝ)‖
      ≤ ‖S.pinv‖ * ‖Matrix.fromRows Etr (0 : Matrix ratt n ℝ)‖ := Matrix.l2_opNorm_mul _ _
    _ = (S.pinvCondNumber / ‖S‖) * ‖Etr‖ := by rw [hpinv_eq, l2_opNorm_fromRows_zero]

/-- Exact $O(1 / \alpha)$ algebraic scaling of transient-noise estimation error when `Θatt` has
full column rank, `Θtr * Ξtrue = Xtrdot`, `Θatt * Ξtrue = Xattdot`, and `0 < α`. -/
theorem noisyStackedLSEstimator_sub_eq_inv_smul {mtr ratt d n : Type*}
    [Fintype mtr] [Fintype ratt] [Fintype d] [DecidableEq d]
    {Xtrdot : Matrix mtr n ℝ} (Etr : Matrix mtr n ℝ) {Θtr : Matrix mtr d ℝ}
    {Xattdot : Matrix ratt n ℝ} {Θatt : Matrix ratt d ℝ} {Ξtrue : Matrix d n ℝ} {α : ℝ}
    (hΘatt : Function.Injective Θatt.mulVec) (hXtr : Θtr * Ξtrue = Xtrdot)
    (hXatt : Θatt * Ξtrue = Xattdot) (hα : 0 < α) :
    noisyStackedLSEstimator Xtrdot Etr Θtr Xattdot Θatt α - Ξtrue =
      α⁻¹ • ((α⁻¹ • (Θtrᵀ * Θtr) + Θattᵀ * Θatt)⁻¹ * Θtrᵀ * Etr) := by
  have hinj := injective_mulVec_stackedLibrary_of_att Θtr hα hΘatt
  rw [noisyStackedLSEstimator_sub_eq Etr hXtr hXatt hinj, pinv_eq_inv_transpose_mul_self hinj,
    stackedLibrary_transpose_mul_self Θtr Θatt hα.le, Matrix.mul_assoc]
  have htr_noise : (stackedLibrary Θtr Θatt α)ᵀ * Matrix.fromRows Etr (0 : Matrix ratt n ℝ) =
      Θtrᵀ * Etr := by
    rw [stackedLibrary_def]; ext k i; simp [Matrix.mul_apply, Fintype.sum_sum_type]
  let M : Matrix d d ℝ := α⁻¹ • (Θtrᵀ * Θtr) + Θattᵀ * Θatt
  have hgram_scale : Θtrᵀ * Θtr + α • (Θattᵀ * Θatt) = α • M := by
    dsimp only [M]; rw [smul_add, smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
  have hunitG : IsUnit (Θtrᵀ * Θtr + α • (Θattᵀ * Θatt)) := by
    rw [← stackedLibrary_transpose_mul_self Θtr Θatt hα.le]
    exact isUnit_transpose_mul_self_of_injective hinj
  have hdetM : IsUnit M.det := by
    have hdetG : IsUnit (α • M).det :=
      hgram_scale ▸ (Θtrᵀ * Θtr + α • (Θattᵀ * Θatt)).isUnit_iff_isUnit_det.mp hunitG
    rw [Matrix.det_smul] at hdetG; exact isUnit_of_mul_isUnit_right hdetG
  have hinv_scale : (α • M)⁻¹ = α⁻¹ • M⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hα.ne', M.mul_nonsing_inv hdetM, one_smul]
  rw [htr_noise, hgram_scale, hinv_scale, Matrix.smul_mul, ← Matrix.mul_assoc]

/-- High-$\alpha$ transient-noise suppression: when `Θatt` has full column rank and the noiseless
model is consistent, `noisyStackedLSEstimator Xtrdot Etr Θtr Xattdot Θatt α` converges entrywise to
`Ξtrue` as $\alpha \to +\infty$ for any transient derivative noise `Etr`. -/
theorem tendsto_noisyStackedLSEstimator_atTop {mtr ratt d n : Type*} [Fintype mtr] [Fintype ratt]
    [Fintype d] {Xtrdot : Matrix mtr n ℝ} (Etr : Matrix mtr n ℝ) {Θtr : Matrix mtr d ℝ}
    {Xattdot : Matrix ratt n ℝ} {Θatt : Matrix ratt d ℝ} {Ξtrue : Matrix d n ℝ}
    (hΘatt : Function.Injective Θatt.mulVec) (hXtr : Θtr * Ξtrue = Xtrdot)
    (hXatt : Θatt * Ξtrue = Xattdot) :
    Filter.Tendsto (fun α : ℝ ↦ noisyStackedLSEstimator Xtrdot Etr Θtr Xattdot Θatt α)
      Filter.atTop (nhds Ξtrue) := by
  classical
  let M : ℝ → Matrix d d ℝ := fun α ↦ α⁻¹ • (Θtrᵀ * Θtr) + Θattᵀ * Θatt
  have hinv0 : Filter.Tendsto (fun α : ℝ ↦ α⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero
  have hM_tend : Filter.Tendsto M Filter.atTop (nhds (Θattᵀ * Θatt)) := by
    have hsmul : Filter.Tendsto (fun α : ℝ ↦ α⁻¹ • (Θtrᵀ * Θtr)) Filter.atTop (nhds 0) := by
      simpa using hinv0.smul_const (Θtrᵀ * Θtr)
    simpa [M] using hsmul.add_const (Θattᵀ * Θatt)
  have hMinv_tend := tendsto_matrix_inv_of_isUnit hM_tend
    (isUnit_transpose_mul_self_of_injective hΘatt)
  let L : Matrix d d ℝ → Matrix d n ℝ := fun X ↦ X * (Θtrᵀ * Etr)
  have hL_cont : Continuous L := by
    apply continuous_matrix; intro k i; simp only [L, Matrix.mul_apply]; fun_prop
  have hprod_tend : Filter.Tendsto (fun α : ℝ ↦ α⁻¹ • ((M α)⁻¹ * Θtrᵀ * Etr))
      Filter.atTop (nhds 0) := by
    simpa [L, Matrix.mul_assoc] using
      hinv0.smul ((hL_cont.tendsto (Θattᵀ * Θatt)⁻¹).comp hMinv_tend)
  have hsub_tend : Filter.Tendsto
      (fun α : ℝ ↦ noisyStackedLSEstimator Xtrdot Etr Θtr Xattdot Θatt α - Ξtrue)
      Filter.atTop (nhds 0) := hprod_tend.congr' <| by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with α hα
    exact (noisyStackedLSEstimator_sub_eq_inv_smul Etr hΘatt hXtr hXatt hα).symm
  simpa using hsub_tend.add_const Ξtrue

/-- High-$\alpha$ decay of `modelCoeffError`: when `Θatt` has full column rank and the noiseless
model is consistent, `modelCoeffError (noisyStackedLSEstimator Xtrdot Etr Θtr Xattdot Θatt α) Ξtrue`
converges to `0` as $\alpha \to +\infty$. -/
theorem tendsto_modelCoeffError_noisyStackedLSEstimator_atTop {mtr ratt d n : Type*}
    [Fintype mtr] [Fintype ratt] [Fintype d] [Fintype n]
    {Xtrdot : Matrix mtr n ℝ} (Etr : Matrix mtr n ℝ) {Θtr : Matrix mtr d ℝ}
    {Xattdot : Matrix ratt n ℝ} {Θatt : Matrix ratt d ℝ} {Ξtrue : Matrix d n ℝ}
    (hΘatt : Function.Injective Θatt.mulVec) (hXtr : Θtr * Ξtrue = Xtrdot)
    (hXatt : Θatt * Ξtrue = Xattdot) :
    Filter.Tendsto
      (fun α : ℝ ↦ modelCoeffError (noisyStackedLSEstimator Xtrdot Etr Θtr Xattdot Θatt α) Ξtrue)
      Filter.atTop (nhds 0) := by
  open scoped Matrix.Norms.Frobenius in
  have hcont_frob : Continuous fun M : Matrix d n ℝ ↦ ‖M‖ := by
    have heq : (fun M : Matrix d n ℝ ↦ ‖M‖) =
        fun M ↦ Real.sqrt (∑ r : d, ∑ i : n, (M r i) ^ 2) := by
      ext M; rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]; congr 1
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rw [heq]; fun_prop
  have hcont_rel : Continuous fun Ξ : Matrix d n ℝ ↦ modelCoeffError Ξ Ξtrue := by
    have heq : (fun Ξ : Matrix d n ℝ ↦ modelCoeffError Ξ Ξtrue) =
        fun Ξ ↦ ‖Ξ - Ξtrue‖ * (‖Ξtrue‖)⁻¹ := by ext Ξ; rw [modelCoeffError_def, div_eq_mul_inv]
    rw [heq]; exact (hcont_frob.comp (continuous_id.sub continuous_const)).mul continuous_const
  simpa only [Function.comp_def, modelCoeffError_self] using
    (hcont_rel.tendsto Ξtrue).comp (tendsto_noisyStackedLSEstimator_atTop Etr hΘatt hXtr hXatt)

end TransientNoiseSuppression

end Papers.arxiv_2405_08771
