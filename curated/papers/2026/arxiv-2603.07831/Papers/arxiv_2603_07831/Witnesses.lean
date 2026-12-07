module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunmei Chen, Chi Ding, Xiaojing Ye,
   "Transferable Optimization Network for Cross-Domain Image Reconstruction", arXiv:2603.07831
   (v1), https://arxiv.org/abs/2603.07831. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_07831.Complexity
public import Mathlib.Analysis.Fourier.ZMod
public import TauCeti.Analysis.Complex.Euclidean.Space

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Concrete MRI Data Fidelity, U-LDA Unrolling, and Non-Vacuity Witnesses (`arXiv:2603.07831v1`)

Concrete instantiations and joint non-vacuity witnesses on canonical complex and real Euclidean
Hilbert spaces for `arXiv:2603.07831v1`:

* **Data-fidelity smoothness (Section `3`, Eq. `(3.1)`)**:
  `hasLipschitzGrad_dataFidelity` for arbitrary bounded linear forward operators between real
  Hilbert spaces, plus coercivity criteria `isCoercive_dataFidelity_of_antilipschitz` and
  `isCoercive_lowerObj_of_dataFidelity`.
* **Complex MRI specialization (`EuclideanSpace ℂ (ZMod N)`)**: `complexEuclideanEquivReal`
  (real linear isometry onto `TauCeti.complexToRealEuclidean`), `dftCLE` (continuous DFT),
  `maskProj` (binary sampling mask), `mriForwardOp`, `hasLipschitzGrad_mriDataFidelity`,
  `partialMask_mriForwardOp_not_injective`, and `isCoercive_dataFidelity_dft`.
* **U-LDA unrolling (Section `4.3`)**: `unrolledNetwork_eldaStep_eq_eldaSeq`.
* **Joint non-vacuity & bi-level witnesses (Eqs. `(3.2)`–`(3.3)`, Theorem `4.6(1)`–`(3)`)**:
  `witness_joint_nonvacuity` (simultaneously satisfying `(A1)`–`(A3)`, nonlinearity of `witnessQ`,
  nonzero measurement `y`, and all three parts of Theorem `4.6`) and `bilevel_steps_nonvacuity`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2603_07831

/-! ### 1. Smoothness and Coercivity of Quadratic Data Fidelity (Eq. `(3.1)`) -/

section DataFidelitySmoothness

variable {H H₁ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]

/-- Exact Lipschitz gradient certificate for the quadratic data-fidelity term
`dataFidelity A y x = (1 / 2) * ‖A x - y‖ ^ 2` (Eq. `(3.1)`): its gradient is
`x ↦ A^* (A x - y)` with Lipschitz constant `‖A‖ ^ 2`. -/
theorem hasLipschitzGrad_dataFidelity [CompleteSpace H] [CompleteSpace H₁]
    (A : H →L[ℝ] H₁) (y : H₁) :
    TauCeti.HasLipschitzGrad (‖A‖ ^ 2) (dataFidelity A y)
      (fun x ↦ ContinuousLinearMap.adjoint A (A x - y)) := by
  refine TauCeti.hasLipschitzGrad_iff.2 ⟨sq_nonneg _, fun x ↦ ?_, fun x z ↦ ?_⟩
  · have hf : (fun u : H₁ ↦ ‖u‖ ^ 2 / 2) ∘ (fun w : H ↦ A w - y) = dataFidelity A y := by
      ext w
      simp only [Function.comp_apply, dataFidelity_apply]
      ring
    have hcomp :=
      ((TauCeti.hasLipschitzGrad_half_norm_sq (E := H₁)).hasFDerivAt (A x - y)).comp x
        (A.hasFDerivAt.sub_const y)
    rw [hf] at hcomp
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ContinuousLinearMap.adjoint_inner_left, id_eq]
  · have hsub : ContinuousLinearMap.adjoint A (A x - y) -
        ContinuousLinearMap.adjoint A (A z - y) = ContinuousLinearMap.adjoint A (A (x - z)) := by
      rw [← map_sub, sub_sub_sub_cancel_right, ← map_sub]
    rw [hsub]
    calc ‖ContinuousLinearMap.adjoint A (A (x - z))‖
        ≤ ‖ContinuousLinearMap.adjoint A‖ * ‖A (x - z)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖A‖ * ‖A (x - z)‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ ‖A‖ * (‖A‖ * ‖x - z‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖A‖ ^ 2 * ‖x - z‖ := by ring

/-- Any bounded linear operator bounded below on norms (`c * ‖x‖ ≤ ‖A x‖`, `c > 0`) induces a
coercive quadratic data-fidelity objective `dataFidelity A y`. -/
theorem isCoercive_dataFidelity_of_antilipschitz (A : H →L[ℝ] H₁) (y : H₁)
    {c : ℝ} (hc : 0 < c) (hbd : ∀ x : H, c * ‖x‖ ≤ ‖A x‖) :
    VariationalAnalysis.IsCoercive (fun x ↦ (dataFidelity A y x : EReal)) := by
  rw [VariationalAnalysis.isCoercive_iff_forall_exists]
  intro M
  refine ⟨(‖y‖ + 2 * max M 0 + 2) / c, fun x hx ↦ ?_⟩
  have hcx : ‖y‖ + 2 * max M 0 + 2 ≤ c * ‖x‖ := (div_le_iff₀' hc).1 hx
  have hnorm : 2 * max M 0 + 2 ≤ ‖A x - y‖ := by
    have htri := norm_le_norm_sub_add (A x) y
    linarith [hbd x]
  have hK : 0 ≤ max M 0 := le_max_right M 0
  have hsq : (2 * max M 0 + 2) ^ 2 ≤ ‖A x - y‖ ^ 2 :=
    pow_le_pow_left₀ (by linarith) hnorm 2
  have hval : M ≤ dataFidelity A y x := by
    rw [dataFidelity_apply]
    have hquad : max M 0 ≤ (1 / 2 : ℝ) * (2 * max M 0 + 2) ^ 2 := by nlinarith
    exact (le_max_left M 0).trans (hquad.trans (by linarith))
  exact EReal.coe_le_coe_iff.2 hval

/-- Adding a nonnegative group `(2,1)`-norm regularizer preserves coercivity of `lowerObj`. -/
theorem isCoercive_lowerObj_of_dataFidelity {H₂ : Type*} [NormedAddCommGroup H₂]
    {d₁ : ℕ} {A : H →L[ℝ] H₁} {y : H₁} {q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)}
    (hcoer : VariationalAnalysis.IsCoercive (fun x ↦ (dataFidelity A y x : EReal))) :
    VariationalAnalysis.IsCoercive (fun x ↦ (lowerObj (dataFidelity A y) q x : EReal)) := by
  rw [VariationalAnalysis.isCoercive_iff_forall_exists] at hcoer ⊢
  intro M
  obtain ⟨R, hR⟩ := hcoer M
  refine ⟨R, fun x hx ↦ (hR x hx).trans (EReal.coe_le_coe_iff.2 ?_)⟩
  rw [lowerObj_def]
  linarith [groupL21Norm_nonneg q x]

end DataFidelitySmoothness

/-! ### 2. Complex MRI Data Fidelity on `EuclideanSpace ℂ (ZMod N)` -/

section ComplexMRISpecialization

/-- Canonical `ℝ`-linear isometry equivalence identifying `EuclideanSpace ℂ ι` (with its standard
real inner product structure) with `EuclideanSpace ℝ (ι ⊕ ι)` via `TauCeti.complexToRealEuclidean`.
-/
def complexEuclideanEquivReal (ι : Type*) [Fintype ι] :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι ⊕ ι) where
  toLinearEquiv :=
    ((EuclideanSpace.equiv ι ℂ).toLinearEquiv.restrictScalars ℝ).trans
      (TauCeti.complexToRealEuclidean ι).toLinearEquiv
  norm_map' x := by
    have hsq : ‖TauCeti.complexToRealEuclidean ι (EuclideanSpace.equiv ι ℂ x)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, TauCeti.inner_complexToRealEuclidean,
        ← real_inner_self_eq_norm_sq, PiLp.inner_apply, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (star (x i) * x i).re = ⟪x i, x i⟫
      rw [real_inner_self_eq_norm_sq, Complex.sq_norm, Complex.normSq_apply, Complex.star_def,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- Evaluation formula for `complexEuclideanEquivReal`. -/
@[simp]
theorem complexEuclideanEquivReal_apply (ι : Type*) [Fintype ι] (x : EuclideanSpace ℂ ι) :
    complexEuclideanEquivReal ι x =
      TauCeti.complexToRealEuclidean ι (EuclideanSpace.equiv ι ℂ x) := by
  unfold complexEuclideanEquivReal; rfl

/-- Discrete Fourier transform operator on `EuclideanSpace ℂ (ZMod N)` bundled as a `ℂ`-linear
continuous equivalence. -/
def dftCLE (N : ℕ) [NeZero N] :
    EuclideanSpace ℂ (ZMod N) ≃L[ℂ] EuclideanSpace ℂ (ZMod N) :=
  LinearEquiv.toContinuousLinearEquiv
    (((EuclideanSpace.equiv (ZMod N) ℂ).toLinearEquiv.trans
      (ZMod.dft (N := N) (E := ℂ))).trans
      (EuclideanSpace.equiv (ZMod N) ℂ).symm.toLinearEquiv)

/-- Coordinate evaluation of `dftCLE`. -/
@[simp]
theorem dftCLE_apply (N : ℕ) [NeZero N] (x : EuclideanSpace ℂ (ZMod N)) (k : ZMod N) :
    dftCLE N x k = ZMod.dft (EuclideanSpace.equiv (ZMod N) ℂ x) k := by
  unfold dftCLE; rfl

/-- Binary $k$-space sampling mask projection operator on `EuclideanSpace ℂ ι`. -/
def maskProj {ι : Type*} [Fintype ι] (mask : ι → Bool) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun k ↦ if mask k then x k else 0)
      map_add' := fun x y ↦ by ext k; by_cases hk : mask k <;> simp [hk]
      map_smul' := fun c x ↦ by ext k; by_cases hk : mask k <;> simp [hk] }
    1 fun x ↦ by
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 (fun k : ι ↦ if mask k then x k else 0)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          PiLp.inner_apply, PiLp.inner_apply]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        by_cases hk : mask k
        · simp [hk]
        · simp only [hk, Bool.false_eq_true, ↓reduceIte, inner_zero_right]
          exact real_inner_self_nonneg
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- Coordinate evaluation of `maskProj`. -/
@[simp]
theorem maskProj_apply {ι : Type*} [Fintype ι] (mask : ι → Bool)
    (x : EuclideanSpace ℂ ι) (k : ι) :
    maskProj mask x k = if mask k then x k else 0 := by
  unfold maskProj; rfl

/-- Operator norm bound `‖maskProj mask‖ ≤ 1` for every binary sampling mask. -/
theorem norm_maskProj_le {ι : Type*} [Fintype ι] (mask : ι → Bool) :
    ‖maskProj mask‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Complex MRI undersampled Fourier forward operator `P ∘ F` viewed as an `ℝ`-continuous linear
map on `EuclideanSpace ℂ (ZMod N)` (matching Eq. `(3.1)`). -/
def mriForwardOp (N : ℕ) [NeZero N] (mask : ZMod N → Bool) :
    EuclideanSpace ℂ (ZMod N) →L[ℝ] EuclideanSpace ℂ (ZMod N) :=
  ((maskProj mask).comp ((dftCLE N : _ ≃L[ℂ] _) :
    EuclideanSpace ℂ (ZMod N) →L[ℂ] EuclideanSpace ℂ (ZMod N))).restrictScalars ℝ

/-- Evaluation formula for `mriForwardOp`. -/
@[simp]
theorem mriForwardOp_apply (N : ℕ) [NeZero N] (mask : ZMod N → Bool)
    (x : EuclideanSpace ℂ (ZMod N)) :
    mriForwardOp N mask x = maskProj mask (dftCLE N x) := by
  unfold mriForwardOp; rfl

/-- Smoothness (`(A1)`) of the complex MRI data-fidelity term
`dataFidelity (mriForwardOp N mask) y`. -/
theorem hasLipschitzGrad_mriDataFidelity (N : ℕ) [NeZero N] (mask : ZMod N → Bool)
    (y : EuclideanSpace ℂ (ZMod N)) :
    TauCeti.HasLipschitzGrad (‖mriForwardOp N mask‖ ^ 2)
      (dataFidelity (mriForwardOp N mask) y)
      (fun x ↦ ContinuousLinearMap.adjoint (mriForwardOp N mask) (mriForwardOp N mask x - y)) :=
  hasLipschitzGrad_dataFidelity (mriForwardOp N mask) y

/-- Complex MRI data fidelity equals the squared Euclidean norm in split real coordinates via
`TauCeti.complexToRealEuclidean`. -/
theorem dataFidelity_mri_eq_complexToReal (N : ℕ) [NeZero N] (mask : ZMod N → Bool)
    (y x : EuclideanSpace ℂ (ZMod N)) :
    dataFidelity (mriForwardOp N mask) y x =
      (1 / 2 : ℝ) * ‖TauCeti.complexToRealEuclidean (ZMod N)
        (EuclideanSpace.equiv (ZMod N) ℂ (mriForwardOp N mask x - y))‖ ^ 2 := by
  rw [dataFidelity_apply, ← complexEuclideanEquivReal_apply (ZMod N),
    (complexEuclideanEquivReal (ZMod N)).norm_map]

/-- A strictly partial binary sampling mask (`mask k := decide (k = 0)` on `ZMod 2`) produces a
nonzero yet non-injective undersampled MRI operator `mriForwardOp 2 mask`. -/
theorem partialMask_mriForwardOp_not_injective :
    let mask : ZMod 2 → Bool := fun k ↦ decide (k = 0)
    mriForwardOp 2 mask ≠ 0 ∧ ¬ Function.Injective (mriForwardOp 2 mask) := by
  dsimp only
  let mask : ZMod 2 → Bool := fun k ↦ decide (k = 0)
  have hnz : mriForwardOp 2 mask ≠ 0 := by
    intro h0
    let x : EuclideanSpace ℂ (ZMod 2) := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
    have hx := DFunLike.congr_fun h0 x
    have hx0 := congrArg (fun v : EuclideanSpace ℂ (ZMod 2) ↦ v 0) hx
    have hval : ZMod.dft (EuclideanSpace.equiv (ZMod 2) ℂ x) 0 = 2 := by
      rw [ZMod.dft_apply_zero]
      have hx1 : ∀ j : ZMod 2, (EuclideanSpace.equiv (ZMod 2) ℂ x) j = 1 := fun _ ↦ rfl
      simp_rw [hx1]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
      norm_num
    have hlhs : mriForwardOp 2 mask x 0 = 2 := by
      simp [mriForwardOp_apply, maskProj_apply, dftCLE_apply, mask, hval]
    rw [hlhs] at hx0
    simp only [zero_apply, PiLp.zero_apply] at hx0
    norm_num at hx0
  have hninj : ¬ Function.Injective (mriForwardOp 2 mask) := by
    intro hinj
    let z : EuclideanSpace ℂ (ZMod 2) :=
      (dftCLE 2).symm (WithLp.toLp 2 (fun k : ZMod 2 ↦ if k = 0 then (0 : ℂ) else 1))
    have hz_ne : z ≠ 0 := by
      intro h0
      have h1 := congrArg (fun w ↦ (dftCLE 2 w) 1) h0
      have h1' : (dftCLE 2 z) 1 = 1 := by simp [z]
      rw [h1'] at h1
      simp only [map_zero, PiLp.zero_apply] at h1
      norm_num at h1
    have hz_ker : mriForwardOp 2 mask z = mriForwardOp 2 mask 0 := by
      ext k
      simp only [mriForwardOp_apply, maskProj_apply, map_zero, PiLp.zero_apply]
      rw [show dftCLE 2 z = WithLp.toLp 2 (fun k : ZMod 2 ↦ if k = 0 then (0 : ℂ) else 1) from
        (dftCLE 2).apply_symm_apply _]
      dsimp only [mask]
      by_cases hk : k = 0 <;> simp [hk]
    exact hz_ne (hinj hz_ker)
  exact ⟨hnz, hninj⟩

/-- Full Fourier data fidelity with `dftCLE N` is coercive on `EuclideanSpace ℂ (ZMod N)` for every
`N ≥ 1`. -/
theorem isCoercive_dataFidelity_dft (N : ℕ) [NeZero N] (y : EuclideanSpace ℂ (ZMod N)) :
    VariationalAnalysis.IsCoercive
      (fun x ↦ (dataFidelity ((dftCLE N : _ ≃L[ℂ] _).toContinuousLinearMap.restrictScalars ℝ)
        y x : EReal)) := by
  let A : EuclideanSpace ℂ (ZMod N) →L[ℝ] EuclideanSpace ℂ (ZMod N) :=
    (dftCLE N : _ ≃L[ℂ] _).toContinuousLinearMap.restrictScalars ℝ
  let B : EuclideanSpace ℂ (ZMod N) →L[ℂ] EuclideanSpace ℂ (ZMod N) :=
    (dftCLE N).symm.toContinuousLinearMap
  let c : ℝ := (‖B‖ + 1)⁻¹
  have hc : 0 < c := inv_pos.2 (add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one)
  refine isCoercive_dataFidelity_of_antilipschitz A y hc fun x ↦ ?_
  have h1 : ‖x‖ = ‖B (A x)‖ := by
    change ‖x‖ = ‖(dftCLE N).symm (dftCLE N x)‖
    rw [(dftCLE N).symm_apply_apply]
  have h2 : ‖x‖ ≤ ‖A x‖ * (‖B‖ + 1) := by
    calc ‖x‖ = ‖B (A x)‖ := h1
      _ ≤ ‖B‖ * ‖A x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖B‖ + 1) * ‖A x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ = ‖A x‖ * (‖B‖ + 1) := mul_comm _ _
  exact (inv_mul_le_iff₀' (add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one)).2 h2

end ComplexMRISpecialization

/-! ### 3. U-LDA Unrolling Correspondence (Section 4.3) -/

section UnrollingCorrespondence

variable {H H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H₂]
  {d₁ : ℕ} (f : H → ℝ) (grad_f : H → H) (q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂))
  (grad_r : ℝ → H → H) (α γStep : ℕ → ℝ) (αbar η₁ η₂ η₃ γ ρ σ : ℝ)

/-- Every `T`-phase U-LDA unrolling (`unrolledNetwork`, Section `4.3`) whose phase operator executes
one `eldaStep` equals the `T`th iterate of `eldaSeq`. -/
theorem unrolledNetwork_eldaStep_eq_eldaSeq (T : ℕ) (x₀ : H) (ε₀ : ℝ) :
    unrolledNetwork
        (fun t s ↦ eldaStep f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ t s.1 s.2)
        T (x₀, ε₀) =
      eldaSeq f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [unrolledNetwork_succ, eldaSeq_succ, ih]

/-- Image output of a `T`-phase U-LDA unrolling equals `(eldaSeq ... T).1`. -/
theorem unrolledNetwork_eldaStep_fst_eq (T : ℕ) (x₀ : H) (ε₀ : ℝ) :
    (unrolledNetwork
        (fun t s ↦ eldaStep f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ t s.1 s.2)
        T (x₀, ε₀)).1 =
      (eldaSeq f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ T).1 :=
  congrArg Prod.fst (unrolledNetwork_eldaStep_eq_eldaSeq
    f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ T x₀ ε₀)

end UnrollingCorrespondence

/-! ### 4. Joint Non-Vacuity and Bi-Level Optimality Witnesses -/

section NonVacuityWitnesses

/-- Complex 2D ambient image space `EuclideanSpace ℂ (ZMod 2)` for the joint witness. -/
abbrev witnessSpace : Type := EuclideanSpace ℂ (ZMod 2)

/-- Complex 2-channel feature space `PiLp 2 (fun _ : Fin 2 ↦ ℂ)`. -/
abbrev witnessFeatureSpace : Type := PiLp 2 (fun _ : Fin 2 ↦ ℂ)

private def witnessProjRe (i : ZMod 2) : witnessSpace →L[ℝ] ℝ :=
  Complex.reCLM.comp ((EuclideanSpace.proj i).restrictScalars ℝ)

private lemma witnessProjRe_norm_le (x : witnessSpace) (i : ZMod 2) :
    |witnessProjRe i x| ≤ ‖x‖ := by
  change |(x i).re| ≤ ‖x‖
  exact (Complex.abs_re_le_norm (x i)).trans (PiLp.norm_apply_le x i)

/-- Nonlinear smooth 2-channel feature map
`x ↦ (sin(Re x_0), sin(Re x_1))` on `EuclideanSpace ℂ (ZMod 2)`. -/
def witnessQ (x : witnessSpace) : witnessFeatureSpace :=
  WithLp.toLp 2 (fun k : Fin 2 ↦ ((Real.sin (x (k.val : ZMod 2)).re : ℝ) : ℂ))

/-- Coordinate formula for `witnessQ`. -/
@[simp]
theorem witnessQ_apply (x : witnessSpace) (k : Fin 2) :
    witnessQ x k = ((Real.sin (x (k.val : ZMod 2)).re : ℝ) : ℂ) := by
  unfold witnessQ; rfl

/-- Non-constancy and nonlinearity of `witnessQ`: `witnessQ` vanishes at `0`, is nonzero at
`((π/2 : ℝ) : ℂ) • e₀`, and fails additivity. -/
theorem witnessQ_nonlinear :
    let x₁ : witnessSpace := WithLp.toLp 2 (fun i : ZMod 2 ↦
      if i = 0 then ((Real.pi / 2 : ℝ) : ℂ) else 0)
    witnessQ 0 = 0 ∧ witnessQ x₁ ≠ 0 ∧ witnessQ (x₁ + x₁) ≠ witnessQ x₁ + witnessQ x₁ := by
  dsimp only
  let x₁ : witnessSpace := WithLp.toLp 2 (fun i : ZMod 2 ↦
    if i = 0 then ((Real.pi / 2 : ℝ) : ℂ) else 0)
  have h0 : witnessQ 0 = 0 := by
    ext k
    rw [witnessQ_apply, PiLp.zero_apply, PiLp.zero_apply, Complex.zero_re, Real.sin_zero,
      Complex.ofReal_zero]
  have h1 : witnessQ x₁ ≠ 0 := by
    intro heq
    have hc := congrArg (fun z : witnessFeatureSpace ↦ (z 0).re) heq
    rw [witnessQ_apply, Complex.ofReal_re, PiLp.zero_apply, Complex.zero_re, Fin.val_zero,
      Nat.cast_zero] at hc
    have hx0 : (x₁ (0 : ZMod 2)).re = Real.pi / 2 := by simp [x₁]
    rw [hx0, Real.sin_pi_div_two] at hc
    norm_num at hc
  have hna : witnessQ (x₁ + x₁) ≠ witnessQ x₁ + witnessQ x₁ := by
    intro heq
    have hc := congrArg (fun z : witnessFeatureSpace ↦ (z 0).re) heq
    have hlhs : (witnessQ (x₁ + x₁) 0).re = 0 := by
      have hre : ((x₁ + x₁ : witnessSpace) (0 : ZMod 2)).re = Real.pi := by simp [x₁]
      rw [witnessQ_apply, Complex.ofReal_re, Fin.val_zero, Nat.cast_zero, hre, Real.sin_pi]
    have hrhs : ((witnessQ x₁ + witnessQ x₁) 0).re = 2 := by
      have hx0 : (x₁ (0 : ZMod 2)).re = Real.pi / 2 := by simp [x₁]
      change (witnessQ x₁ 0 + witnessQ x₁ 0).re = 2
      rw [witnessQ_apply, Complex.add_re, Complex.ofReal_re,
        Fin.val_zero, Nat.cast_zero, hx0, Real.sin_pi_div_two]
      norm_num
    rw [hlhs, hrhs] at hc
    norm_num at hc
  exact ⟨h0, h1, hna⟩

/-- `witnessQ` satisfies stacked Assumption `(A2)` (`HasStackedLipschitzJac 2 2 witnessQ`) on
`EuclideanSpace ℂ (ZMod 2)`. -/
theorem witnessQ_hasStackedLipschitzJac :
    HasStackedLipschitzJac 2 2 witnessQ := by
  let toL := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℂ)).symm.toContinuousLinearMap
  let df : witnessSpace → witnessSpace →L[ℝ] witnessFeatureSpace := fun x ↦
    toL.comp (ContinuousLinearMap.pi fun k : Fin 2 ↦
      Complex.ofRealCLM.comp ((Real.cos (witnessProjRe (k.val : ZMod 2) x)) •
        witnessProjRe (k.val : ZMod 2)))
  have hderiv : ∀ x : witnessSpace, HasFDerivAt witnessQ (df x) x := fun x ↦ by
    have hpi : HasFDerivAt
        (fun z : witnessSpace ↦ fun k : Fin 2 ↦
          ((Real.sin (witnessProjRe (k.val : ZMod 2) z) : ℝ) : ℂ))
        (ContinuousLinearMap.pi fun k : Fin 2 ↦
          Complex.ofRealCLM.comp ((Real.cos (witnessProjRe (k.val : ZMod 2) x)) •
            witnessProjRe (k.val : ZMod 2))) x := by
      refine hasFDerivAt_pi.2 fun k ↦ ?_
      have hs := (Real.hasDerivAt_sin (witnessProjRe (k.val : ZMod 2) x)).comp_hasFDerivAt x
        (witnessProjRe (k.val : ZMod 2)).hasFDerivAt
      exact Complex.ofRealCLM.hasFDerivAt.comp x hs
    exact (PiLp.hasFDerivAt_toLp 2 _).comp x hpi
  have norm_toLp_le : ∀ {C : ℝ} {u : Fin 2 → ℂ}, 0 ≤ C → (∀ k : Fin 2, ‖u k‖ ≤ C) →
      ‖WithLp.toLp 2 u‖ ≤ 2 * C := fun {C u} hC hu ↦ by
    have hsq : ‖WithLp.toLp 2 u‖ ^ 2 ≤ (2 * C) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      have h0 : ⟪u 0, u 0⟫ ≤ C ^ 2 := by
        rw [real_inner_self_eq_norm_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) (hu 0) 2
      have h1 : ⟪u 1, u 1⟫ ≤ C ^ 2 := by
        rw [real_inner_self_eq_norm_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) (hu 1) 2
      nlinarith [sq_nonneg C]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
  rw [hasStackedLipschitzJac_iff]
  refine ⟨by norm_num, by norm_num, fun x ↦ (hderiv x).differentiableAt, fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [(hderiv x).fderiv, (hderiv y).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
    have hsub : (df x - df y) h = WithLp.toLp 2 (fun k : Fin 2 ↦
        (((Real.cos (witnessProjRe (k.val : ZMod 2) x) -
            Real.cos (witnessProjRe (k.val : ZMod 2) y)) *
          witnessProjRe (k.val : ZMod 2) h : ℝ) : ℂ)) := by
      ext k
      simp [df, toL]
      ring
    rw [hsub, mul_assoc]
    refine norm_toLp_le (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun k ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have hcos : |Real.cos (witnessProjRe (k.val : ZMod 2) x) -
        Real.cos (witnessProjRe (k.val : ZMod 2) y)| ≤ ‖x - y‖ := by
      have h1 : |Real.cos (witnessProjRe (k.val : ZMod 2) x) -
          Real.cos (witnessProjRe (k.val : ZMod 2) y)| ≤
          |witnessProjRe (k.val : ZMod 2) x - witnessProjRe (k.val : ZMod 2) y| := by
        simpa [Real.dist_eq, one_mul] using
          Real.lipschitzWith_cos.dist_le_mul (witnessProjRe (k.val : ZMod 2) x)
            (witnessProjRe (k.val : ZMod 2) y)
      rw [← map_sub] at h1
      exact h1.trans (witnessProjRe_norm_le (x - y) (k.val : ZMod 2))
    exact mul_le_mul hcos (witnessProjRe_norm_le h (k.val : ZMod 2)) (abs_nonneg _) (norm_nonneg _)
  · rw [(hderiv x).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun h ↦ ?_
    have hx_eq : df x h = WithLp.toLp 2 (fun k : Fin 2 ↦
        ((Real.cos (witnessProjRe (k.val : ZMod 2) x) *
          witnessProjRe (k.val : ZMod 2) h : ℝ) : ℂ)) := by
      ext k
      simp [df, toL]
    rw [hx_eq]
    refine norm_toLp_le (norm_nonneg _) fun k ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    calc |Real.cos (witnessProjRe (k.val : ZMod 2) x)| * |witnessProjRe (k.val : ZMod 2) h|
        ≤ 1 * ‖h‖ := mul_le_mul (Real.abs_cos_le_one _) (witnessProjRe_norm_le h (k.val : ZMod 2))
            (abs_nonneg _) zero_le_one
      _ = ‖h‖ := one_mul _

/-- Joint non-vacuity witness on `EuclideanSpace ℂ (ZMod 2)` with nonzero measurement `y`,
full DFT forward operator, and nonlinear `witnessQ`: all standing assumptions `(A1)`–`(A3)` and
algorithmic parameter requirements hold simultaneously, and Theorem 4.6 parts `(1)`, `(2)`, and
`(3)`
all apply. -/
theorem witness_joint_nonvacuity :
    let A : witnessSpace →L[ℝ] witnessSpace :=
      (dftCLE 2 : _ ≃L[ℂ] _).toContinuousLinearMap.restrictScalars ℝ
    let y : witnessSpace := WithLp.toLp 2 (fun _ : ZMod 2 ↦ (1 : ℂ))
    let f : witnessSpace → ℝ := dataFidelity A y
    let gradF : witnessSpace → witnessSpace := fun x ↦ ContinuousLinearMap.adjoint A (A x - y)
    let α : ℕ → ℝ := fun _ ↦ 1
    let γStep : ℕ → ℝ := fun _ ↦ 1
    let x₀ : witnessSpace := 0
    y ≠ 0 ∧
      TauCeti.HasLipschitzGrad (‖A‖ ^ 2) f gradF ∧
      HasStackedLipschitzJac 2 2 witnessQ ∧
      VariationalAnalysis.IsCoercive (fun x ↦ (lowerObj f witnessQ x : EReal)) ∧
      ((∃ xBar : witnessSpace, MapClusterPt xBar atTop (fun l ↦
          (eldaSeq f gradF witnessQ (gradSmoothedReg witnessQ)
            α γStep 1 1 1 1 (1 / 2) (1 / 2) (1 / 2) x₀ 1
            (reductionTime f gradF witnessQ
              α γStep 1 1 1 1 (1 / 2) (1 / 2) (1 / 2) x₀ 1 l + 1)).1)) ∧
        ∀ xBar : witnessSpace, MapClusterPt xBar atTop (fun l ↦
          (eldaSeq f gradF witnessQ (gradSmoothedReg witnessQ)
            α γStep 1 1 1 1 (1 / 2) (1 / 2) (1 / 2) x₀ 1
            (reductionTime f gradF witnessQ
              α γStep 1 1 1 1 (1 / 2) (1 / 2) (1 / 2) x₀ 1 l + 1)).1) →
          IsClarkeStationary (lowerObj f witnessQ) xBar) ∧
      (0 < thm1Const1Stacked (‖A‖ ^ 2) 2 2 2 1 (1 / 2) (1 / 2) 1
          (lowerObj f witnessQ x₀ - 0 + ((2 : ℕ) : ℝ) * 1 / 2) ∧
        0 < thm1Const2 1 1 1 1 (1 / 2) 1
          (lowerObj f witnessQ x₀ - 0 + ((2 : ℕ) : ℝ) * 1 / 2) ∧
        ∀ l : ℕ,
          (segmentLength f gradF witnessQ α γStep 1 1 1 1 (1 / 2) (1 / 2) (1 / 2) x₀ 1 l : ℝ) ≤
            thm1Const1Stacked (‖A‖ ^ 2) 2 2 2 1 (1 / 2) (1 / 2) 1
              (lowerObj f witnessQ x₀ - 0 + ((2 : ℕ) : ℝ) * 1 / 2) *
              (1 / 2 : ℝ) ^ (-3 * (l : ℤ) - 2) +
            thm1Const2 1 1 1 1 (1 / 2) 1
              (lowerObj f witnessQ x₀ - 0 + ((2 : ℕ) : ℝ) * 1 / 2) *
              (1 / 2 : ℝ) ^ (-2 * (l : ℤ) - 2)) ∧
      (1 ≤ postUpdateStopReductionCount 1 (1 / 2) (1 / 2) (1 / 4) ∧
        (1 / 2 : ℝ) * (eldaSeq f gradF witnessQ (gradSmoothedReg witnessQ)
            α γStep 1 1 1 1 (1 / 2) (1 / 2) (1 / 2) x₀ 1
            (reductionTime f gradF witnessQ α γStep 1 1 1 1 (1 / 2) (1 / 2) (1 / 2) x₀ 1
              (postUpdateStopReductionCount 1 (1 / 2) (1 / 2) (1 / 4) - 1) + 1)).2 <
          (1 / 4 : ℝ)) := by
  dsimp only
  let A : witnessSpace →L[ℝ] witnessSpace :=
    (dftCLE 2 : _ ≃L[ℂ] _).toContinuousLinearMap.restrictScalars ℝ
  let y : witnessSpace := WithLp.toLp 2 (fun _ : ZMod 2 ↦ (1 : ℂ))
  let f : witnessSpace → ℝ := dataFidelity A y
  let gradF : witnessSpace → witnessSpace := fun x ↦ ContinuousLinearMap.adjoint A (A x - y)
  have hy_ne : y ≠ 0 := by
    intro h0
    have := congrArg (fun z : witnessSpace ↦ z 0) h0
    simp [y] at this
  have hf : TauCeti.HasLipschitzGrad (‖A‖ ^ 2) f gradF := hasLipschitzGrad_dataFidelity A y
  have hq : HasStackedLipschitzJac 2 2 witnessQ := witnessQ_hasStackedLipschitzJac
  have hcoer : VariationalAnalysis.IsCoercive (fun x ↦ (lowerObj f witnessQ x : EReal)) :=
    isCoercive_lowerObj_of_dataFidelity (isCoercive_dataFidelity_dft 2 y)
  have hbound : ∀ x : witnessSpace, (0 : ℝ) ≤ lowerObj f witnessQ x := fun x ↦ by
    rw [lowerObj_def]
    exact add_nonneg (dataFidelity_nonneg A y x) (groupL21Norm_nonneg witnessQ x)
  have ht1 := thm1_clarke_accumulation (αbar := 1) (η₁ := 1) (η₂ := 1) (η₃ := 1)
    (ρ := 1 / 2) (σ := 1 / 2) (ε₀ := 1) (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2) (0 : witnessSpace)
    hf hq.hasRowwiseLipschitzJac hcoer zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_lt_one
  have ht2 := thm1_segment_bound_stacked (αbar := 1) (η₁ := 1) (η₂ := 1) (η₃ := 1)
    (ρ := 1 / 2) (σ := 1 / 2) (ε₀ := 1) (phiStar := 0) (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2)
    (0 : witnessSpace) hf hq hbound zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_lt_one
  have ht3 := thm1_total_iterations_postUpdate (αbar := 1) (η₁ := 1) (η₂ := 1) (η₃ := 1)
    (ρ := 1 / 2) (σ := 1 / 2) (ε₀ := 1) (εtol := 1 / 4) (phiStar := 0) (fun _ ↦ 1) (fun _ ↦ 1)
    (1 / 2) (0 : witnessSpace) hf hq.hasRowwiseLipschitzJac hbound zero_lt_one zero_lt_one
    zero_lt_one zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    zero_lt_one (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2 * 1)
  exact ⟨hy_ne, hf, hq, hcoer, ht1, ht2, ⟨ht3.1, ht3.2.1⟩⟩

/-- Non-degenerate joint witness for Step 1 (`IsBilevelStep1Feasible`, `IsBilevelStep1Optimal`,
Eq. `(3.2)`) and Step 2 (`IsBilevelStep2Feasible`, `IsBilevelStep2Optimal`, Eq. `(3.3)`) with `I
= 2`,
`M = 1`, `N = 2`, real parameter spaces `ℝ`, nonzero targets, nonlinear `witnessQ`, and
non-constant similarity measure `S x y = (1 + ‖x - y‖ ^ 2)⁻¹`. -/
theorem bilevel_steps_nonvacuity :
    let A : witnessSpace →L[ℝ] witnessSpace :=
      (dftCLE 2 : _ ≃L[ℂ] _).toContinuousLinearMap.restrictScalars ℝ
    let S : witnessSpace → witnessSpace → ℝ := fun x y ↦ (1 + ‖x - y‖ ^ 2)⁻¹
    let evalG : ℝ → witnessSpace → witnessSpace := fun θ x ↦ (1 + θ ^ 2) • x
    let evalH : ℝ → witnessSpace → witnessFeatureSpace := fun η z ↦ η • witnessQ z
    let xhat₁ : Fin 2 → Fin 1 → witnessSpace := fun i _ ↦
      if i = 0 then WithLp.toLp 2 (fun k : ZMod 2 ↦ if k = 0 then (Real.pi : ℂ) else 0)
      else WithLp.toLp 2 (fun _ : ZMod 2 ↦ (Real.pi : ℂ))
    let f₁ : Fin 2 → Fin 1 → witnessSpace → ℝ := fun i m x ↦
      dataFidelity A (A (xhat₁ i m)) x
    let xhat₂ : Fin 2 → witnessSpace := fun n ↦
      if n = 0 then WithLp.toLp 2 (fun _ : ZMod 2 ↦ ((2 * Real.pi : ℝ) : ℂ))
      else WithLp.toLp 2 (fun _ : ZMod 2 ↦ ((-Real.pi : ℝ) : ℂ))
    let f₂ : Fin 2 → witnessSpace → ℝ := fun n x ↦
      dataFidelity A (A (xhat₂ n)) x
    IsBilevelStep1Feasible f₁ (evalG 0) (fun _ ↦ evalH 1) xhat₁ ∧
      IsBilevelStep1Optimal evalG evalH f₁ xhat₁ S 1 0 (fun _ ↦ 1) xhat₁ ∧
      IsBilevelStep2Feasible f₂ (evalG 0) (evalH 1) xhat₂ ∧
      IsBilevelStep2Optimal evalH f₂ (evalG 0) xhat₂ S 1 1 xhat₂ := by
  dsimp only
  let A : witnessSpace →L[ℝ] witnessSpace :=
    (dftCLE 2 : _ ≃L[ℂ] _).toContinuousLinearMap.restrictScalars ℝ
  let S : witnessSpace → witnessSpace → ℝ := fun x y ↦ (1 + ‖x - y‖ ^ 2)⁻¹
  let evalG : ℝ → witnessSpace → witnessSpace := fun θ x ↦ (1 + θ ^ 2) • x
  let evalH : ℝ → witnessSpace → witnessFeatureSpace := fun η z ↦ η • witnessQ z
  let xhat₁ : Fin 2 → Fin 1 → witnessSpace := fun i _ ↦
    if i = 0 then WithLp.toLp 2 (fun k : ZMod 2 ↦ if k = 0 then (Real.pi : ℂ) else 0)
    else WithLp.toLp 2 (fun _ : ZMod 2 ↦ (Real.pi : ℂ))
  let f₁ : Fin 2 → Fin 1 → witnessSpace → ℝ := fun i m x ↦ dataFidelity A (A (xhat₁ i m)) x
  let xhat₂ : Fin 2 → witnessSpace := fun n ↦
    if n = 0 then WithLp.toLp 2 (fun _ : ZMod 2 ↦ ((2 * Real.pi : ℝ) : ℂ))
    else WithLp.toLp 2 (fun _ : ZMod 2 ↦ ((-Real.pi : ℝ) : ℂ))
  let f₂ : Fin 2 → witnessSpace → ℝ := fun n x ↦ dataFidelity A (A (xhat₂ n)) x
  have hloss_ge : ∀ x xhat : witnessSpace, (-1 : ℝ) ≤ bilevelUpperLoss S 1 x xhat := fun x xhat ↦ by
    rw [bilevelUpperLoss_apply, one_mul]
    have hinv : (1 + ‖x - xhat‖ ^ 2)⁻¹ ≤ (1 : ℝ) :=
      inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖x - xhat‖])
    linarith [sq_nonneg ‖x - xhat‖]
  have hloss_self : ∀ xhat : witnessSpace, bilevelUpperLoss S 1 xhat xhat = -1 := fun xhat ↦ by
    simp [bilevelUpperLoss_apply, S]
  have hzero_min : ∀ {φ : witnessSpace → ℝ} {xStar : witnessSpace},
      φ xStar = 0 → (∀ x, 0 ≤ φ x) → IsMinOn φ Set.univ xStar := fun hx0 hnn x _ ↦
    hx0.symm ▸ hnn x
  have hfeas1 : IsBilevelStep1Feasible f₁ (evalG 0) (fun _ ↦ evalH 1) xhat₁ := by
    rw [isBilevelStep1Feasible_iff]
    intro i m
    refine hzero_min ?_ fun x ↦ by
      rw [lowerObj_def]
      exact add_nonneg (dataFidelity_nonneg _ _ _) (groupL21Norm_nonneg _ _)
    have hq_zero : witnessQ (evalG 0 (xhat₁ i m)) = 0 := by
      ext k
      have hre : (evalG 0 (xhat₁ i m) (k.val : ZMod 2)).re = Real.pi ∨
          (evalG 0 (xhat₁ i m) (k.val : ZMod 2)).re = 0 := by
        fin_cases i <;> fin_cases k <;> simp [evalG, xhat₁]
      rw [witnessQ_apply]
      rcases hre with hr | hr <;> simp [hr]
    simp [f₁, evalH, hq_zero]
  have hopt1 : IsBilevelStep1Optimal evalG evalH f₁ xhat₁ S 1 0 (fun _ ↦ 1) xhat₁ := by
    rw [isBilevelStep1Optimal_iff]
    refine ⟨hfeas1, fun g h x _ ↦ div_le_div_of_nonneg_right ?_ (by norm_num)⟩
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun m _ ↦ ?_
    rw [hloss_self (xhat₁ i m)]
    exact hloss_ge (x i m) (xhat₁ i m)
  have hfeas2 : IsBilevelStep2Feasible f₂ (evalG 0) (evalH 1) xhat₂ := by
    rw [isBilevelStep2Feasible_iff]
    intro n
    refine hzero_min ?_ fun x ↦ by
      rw [lowerObj_def]
      exact add_nonneg (dataFidelity_nonneg _ _ _) (groupL21Norm_nonneg _ _)
    have hq_zero : witnessQ (evalG 0 (xhat₂ n)) = 0 := by
      ext k
      have hre : (evalG 0 (xhat₂ n) (k.val : ZMod 2)).re = 2 * Real.pi ∨
          (evalG 0 (xhat₂ n) (k.val : ZMod 2)).re = -Real.pi := by
        fin_cases n <;> simp [evalG, xhat₂]
      rw [witnessQ_apply]
      rcases hre with hr | hr
      · simp [hr, Real.sin_two_mul]
      · simp [hr]
    simp [f₂, evalH, hq_zero]
  have hopt2 : IsBilevelStep2Optimal evalH f₂ (evalG 0) xhat₂ S 1 1 xhat₂ := by
    rw [isBilevelStep2Optimal_iff]
    refine ⟨hfeas2, fun hhat x _ ↦ div_le_div_of_nonneg_right ?_ (by norm_num)⟩
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [hloss_self (xhat₂ n)]
    exact hloss_ge (x n) (xhat₂ n)
  exact ⟨hfeas1, hopt1, hfeas2, hopt2⟩

end NonVacuityWitnesses

end Papers.arxiv_2603_07831
