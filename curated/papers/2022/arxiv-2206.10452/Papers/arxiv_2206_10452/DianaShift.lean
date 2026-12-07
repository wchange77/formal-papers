module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Egor Shulgin, Peter Richtárik, "Shifted
   Compression Framework: Generalizations and Improvements", arXiv:2206.10452 (v1),
   https://arxiv.org/abs/2206.10452. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2206_10452.MetaAlgorithm

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Probability.Independence.Integration

/-!
# Generalized DIANA-like Shifted Compression (`arXiv:2206.10452v1`)

Generalized DIANA shift update, master-side aggregation, concave tracking view, DIANA trajectory
and Lyapunov potentials, Lemma 4, and Theorem 3 in weighted and unweighted sound forms, under
standard Lean axioms.

## Main declarations

- Shift update (`\label{eq:diana_shift}`, `arxiv.tex:398-432`):
  `Papers.arxiv_2206_10452.dianaTrackObj`, `gradient_neg_dianaTrackObj`,
  `isLSmooth_neg_dianaTrackObj`, `strongConvexOn_neg_dianaTrackObj`, `dianaMasterShiftAvg`,
  `dianaShiftUpdate`, `dianaMasterShift_eq`, `dianaShiftUpdate_zero_compressor`.
- Trajectory and potentials: `dianaStep`, `dianaTraj`, `dianaWeightedSigma`,
  `dianaWeightedLyapunov`, `dianaUnweightedSigma`, `dianaUnweightedLyapunov`,
  `measurable_dianaStep`.
- Lemma 4 (`\label{lemma:DIANA_sigmak}`, `arxiv.tex:950-1015`): `lemma_diana_sigma_unbiased`,
  `lemma_diana_sigma_expected_smoothness`, `lemma_diana_sigma_recursion`, `lemma_diana_sigma`.
- Theorem 3 (`\label{thm:diana_shift}`, `arxiv.tex:436-456, 1017`): `strongConvex_le_maxParam_L`,
  `dianaWeighted_convergence`, `dianaUnweighted_convergence`,
  `dianaUnweighted_convergence_homogeneous`.

## Formalization Notes

In `arXiv:2206.10452v1`, Theorem 3 (`\label{thm:diana_shift}`, `arxiv.tex:437, 443-454`) writes
$\mathcal{C}_i \in \mathbb{U}(\delta_i)$ for contractive $\mathcal{C}_i \in \mathbb{B}(\delta_i)$
(`arxiv.tex:315, 951`), and mixes the weighted $V^k$ ($M > 2/(n\alpha)$, rate $1-\alpha+2/(nM)$,
$\gamma$ bound with $\alpha M \max_i(L_i\omega_i)$) with the unweighted $\gamma$ bound
$(1+\alpha M)L_{\max}$ and rate $1-\alpha+2\omega/(nM)$. Both sound forms are proved below; see
`README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory Optimization Set
open PaperLib.Optimization.FirstOrder (hasGradientAt_iff_hasFDerivAt_innerSL)
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2206_10452

/-! ### Generalized DIANA Shift Update and Concave Tracking Interpretation -/

section ShiftUpdate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Concave quadratic tracking objective $\phi_i^k(h_i) = -\frac{1}{2}\|h_i - g\|^2$
(`arxiv.tex:429-432`). -/
noncomputable def dianaTrackObj {E : Type*} [NormedAddCommGroup E] (g h : E) : ℝ :=
  -(1 / 2 : ℝ) * ‖h - g‖ ^ 2

theorem dianaTrackObj_def {E : Type*} [NormedAddCommGroup E] (g : E) :
    dianaTrackObj g = fun h ↦ -(1 / 2 : ℝ) * ‖h - g‖ ^ 2 := by rfl

@[simp, grind =]
theorem dianaTrackObj_apply {E : Type*} [NormedAddCommGroup E] (g h : E) :
    dianaTrackObj g h = -(1 / 2 : ℝ) * ‖h - g‖ ^ 2 := by rfl

omit [CompleteSpace H] in
private theorem hasFDerivAt_neg_dianaTrackObj (g h : H) :
    HasFDerivAt (fun u : H ↦ -dianaTrackObj g u) (innerSL ℝ (h - g)) h := by
  rw [show (fun u : H ↦ -dianaTrackObj g u) = fun u ↦ (1 / 2 : ℝ) * ‖u - g‖ ^ 2 from
    funext fun u ↦ by simp only [dianaTrackObj_apply, neg_mul, neg_neg]]
  refine (((hasStrictFDerivAt_norm_sq (h - g)).hasFDerivAt.comp h
    ((hasFDerivAt_id h).sub_const g)).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul]; ring

/-- Fréchet gradient of $-\phi_i^k(h) = \frac{1}{2}\|h - g\|^2$ at $h$ is $h - g$. -/
theorem gradient_neg_dianaTrackObj (g h : H) :
    gradient (fun u ↦ -dianaTrackObj g u) h = h - g :=
  (hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hasFDerivAt_neg_dianaTrackObj g h)).gradient

/-- $-\phi_i^k$ is $1$-smooth (`arxiv.tex:432`). -/
theorem isLSmooth_neg_dianaTrackObj (g : H) : IsLSmooth 1 (fun u ↦ -dianaTrackObj g u) := by
  rw [isLSmooth_iff]
  refine ⟨zero_le_one, fun u ↦ (hasFDerivAt_neg_dianaTrackObj g u).differentiableAt, fun x y ↦ ?_⟩
  rw [gradient_neg_dianaTrackObj g y, dianaTrackObj_apply, dianaTrackObj_apply]
  linarith [real_inner_comm (x - y) (y - g),
    show ‖x - g‖ ^ 2 = ‖x - y‖ ^ 2 + 2 * ⟪x - y, y - g⟫_ℝ + ‖y - g‖ ^ 2 by
      rw [show x - g = (x - y) + (y - g) by abel, norm_add_sq_real]]

/-- $-\phi_i^k$ is $1$-strongly convex (`arxiv.tex:432`). -/
theorem strongConvexOn_neg_dianaTrackObj (g : H) :
    StrongConvexOn univ 1 (fun u ↦ -dianaTrackObj g u) := by
  rw [isStronglyConvex_iff_tangent_le (isLSmooth_neg_dianaTrackObj g).differentiable]
  intro x y; rw [gradient_neg_dianaTrackObj g y, dianaTrackObj_apply, dianaTrackObj_apply]
  linarith [real_inner_comm (x - y) (y - g),
    show ‖x - g‖ ^ 2 = ‖x - y‖ ^ 2 + 2 * ⟪x - y, y - g⟫_ℝ + ‖y - g‖ ^ 2 by
      rw [show x - g = (x - y) + (y - g) by abel, norm_add_sq_real]]

/-- Master-side average shift $h^k = \frac{1}{n} \sum_{i=1}^n h_i^k$. -/
noncomputable def dianaMasterShiftAvg {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (h : Fin n → E) : E := (n : ℝ)⁻¹ • ∑ i : Fin n, h i

theorem dianaMasterShiftAvg_def {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E] :
    (dianaMasterShiftAvg : (Fin n → E) → E) = fun h ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, h i := by rfl

@[simp, grind =]
theorem dianaMasterShiftAvg_apply {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (h : Fin n → E) : dianaMasterShiftAvg h = (n : ℝ)⁻¹ • ∑ i : Fin n, h i := by rfl

variable {n : ℕ} {ΞC ΞQ : Fin n → Type*}

/-- Generalized DIANA-like shift update (`\label{eq:diana_shift}`, `arxiv.tex:400-406, 938-946`):
$h_i^{k+1} = h_i^k + \alpha \mathcal{C}_{i,\mathrm{ind}}(\nabla f_i(x^k) - h_i^k)$. -/
noncomputable def dianaShiftUpdate (C : ∀ i, ΞC i → H → H) (Q : ∀ i, ΞQ i → H → H)
    (f : Fin n → H → ℝ) (α : ℝ) (h : Fin n → H) (ξ : ∀ i, ΞC i × ΞQ i) (x : H) : Fin n → H :=
  fun i ↦ h i + α • inducedCompressor (C i) (Q i) (ξ i) (gradient (f i) x - h i)

theorem dianaShiftUpdate_def (C : ∀ i, ΞC i → H → H) (Q : ∀ i, ΞQ i → H → H)
    (f : Fin n → H → ℝ) (α : ℝ) (h : Fin n → H) (ξ : ∀ i, ΞC i × ΞQ i) (x : H) :
    dianaShiftUpdate C Q f α h ξ x =
      fun i ↦ h i + α • inducedCompressor (C i) (Q i) (ξ i) (gradient (f i) x - h i) := by rfl

@[simp, grind =]
theorem dianaShiftUpdate_apply (C : ∀ i, ΞC i → H → H) (Q : ∀ i, ΞQ i → H → H)
    (f : Fin n → H → ℝ) (α : ℝ) (h : Fin n → H) (ξ : ∀ i, ΞC i × ΞQ i) (x : H) (i : Fin n) :
    dianaShiftUpdate C Q f α h ξ x i =
      h i + α • inducedCompressor (C i) (Q i) (ξ i) (gradient (f i) x - h i) := by rfl

/-- Master-side shift identity (`arxiv.tex:417-424`): $h^{k+1} = h^k + \alpha (c^k + m^k)$. -/
theorem dianaMasterShift_eq (C : ∀ i, ΞC i → H → H) (Q : ∀ i, ΞQ i → H → H)
    (f : Fin n → H → ℝ) (α : ℝ) (h : Fin n → H) (ξ : ∀ i, ΞC i × ΞQ i) (x : H) :
    (n : ℝ)⁻¹ • ∑ i : Fin n, dianaShiftUpdate C Q f α h ξ x i = dianaMasterShiftAvg h +
      α • ((n : ℝ)⁻¹ • ∑ i : Fin n, C i (ξ i).1 (gradient (f i) x - h i) + (n : ℝ)⁻¹ •
        ∑ i : Fin n,
          Q i (ξ i).2 (gradient (f i) x - h i - C i (ξ i).1 (gradient (f i) x - h i))) := by
  simp only [dianaShiftUpdate_apply, inducedCompressor_apply, dianaMasterShiftAvg_apply,
    Finset.sum_add_distrib, smul_add, ← Finset.smul_sum, smul_comm (n : ℝ)⁻¹ α]

/-- Specialization of `dianaShiftUpdate` to $\mathcal{C}_i \equiv 0$ (`\label{eq:diana_shift_2}`,
`arxiv.tex:407-411`). -/
theorem dianaShiftUpdate_zero_compressor {C : ∀ i, ΞC i → H → H} (Q : ∀ i, ΞQ i → H → H)
    (f : Fin n → H → ℝ) (α : ℝ) (h : Fin n → H) (ξ : ∀ i, ΞC i × ΞQ i) (x : H)
    (hC : ∀ i, C i = fun _ _ ↦ 0) :
    dianaShiftUpdate C Q f α h ξ x = fun i ↦ h i + α • Q i (ξ i).2 (gradient (f i) x - h i) := by
  ext i; simp [dianaShiftUpdate_apply, inducedCompressor_apply, hC i]

end ShiftUpdate

/-! ### Full DIANA Step, Trajectory, and Coupled Lyapunov Potentials -/

section StepAndLyapunov

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {n : ℕ}

/-- One joint step of `DCGD-SHIFT` with generalized DIANA shift updates on `H × (Fin n → H)`. -/
noncomputable def dianaStep {ΞC ΞQ : Fin n → Type*} (Q : ∀ i, ΞQ i → H → H)
    (C : ∀ i, ΞC i → H → H) (f : Fin n → H → ℝ) (γ α : ℝ)
    (s : H × (Fin n → H)) (ξ : ∀ i, ΞC i × ΞQ i) : H × (Fin n → H) :=
  (dcgdShiftStep (fun i p ↦ Q i p.2) f γ s.2 ξ s.1, dianaShiftUpdate C Q f α s.2 ξ s.1)

theorem dianaStep_def {ΞC ΞQ : Fin n → Type*} (Q : ∀ i, ΞQ i → H → H)
    (C : ∀ i, ΞC i → H → H) (f : Fin n → H → ℝ) (γ α : ℝ) :
    dianaStep Q C f γ α = fun s ξ ↦ (dcgdShiftStep (fun i p ↦ Q i p.2) f γ s.2 ξ s.1,
      dianaShiftUpdate C Q f α s.2 ξ s.1) := by rfl

@[simp, grind =]
theorem dianaStep_apply {ΞC ΞQ : Fin n → Type*} (Q : ∀ i, ΞQ i → H → H)
    (C : ∀ i, ΞC i → H → H) (f : Fin n → H → ℝ) (γ α : ℝ)
    (s : H × (Fin n → H)) (ξ : ∀ i, ΞC i × ΞQ i) :
    dianaStep Q C f γ α s ξ = (dcgdShiftStep (fun i p ↦ Q i p.2) f γ s.2 ξ s.1,
      dianaShiftUpdate C Q f α s.2 ξ s.1) := by rfl

/-- Stochastic trajectory `(x^k, h^k)` of generalized DIANA on `ℕ → ∀ i, ΞC i × ΞQ i`. -/
noncomputable def dianaTraj {ΞC ΞQ : Fin n → Type*} (Q : ∀ i, ΞQ i → H → H)
    (C : ∀ i, ΞC i → H → H) (f : Fin n → H → ℝ) (γ α : ℝ)
    (s₀ : H × (Fin n → H)) (k : ℕ) (ω : ℕ → ∀ i, ΞC i × ΞQ i) : H × (Fin n → H) :=
  iidTraj (dianaStep Q C f γ α) s₀ k ω

theorem dianaTraj_def {ΞC ΞQ : Fin n → Type*} (Q : ∀ i, ΞQ i → H → H)
    (C : ∀ i, ΞC i → H → H) (f : Fin n → H → ℝ) (γ α : ℝ) (s₀ : H × (Fin n → H)) :
    dianaTraj Q C f γ α s₀ = iidTraj (dianaStep Q C f γ α) s₀ := by rfl

@[simp, grind =]
theorem dianaTraj_apply {ΞC ΞQ : Fin n → Type*} (Q : ∀ i, ΞQ i → H → H)
    (C : ∀ i, ΞC i → H → H) (f : Fin n → H → ℝ) (γ α : ℝ)
    (s₀ : H × (Fin n → H)) (k : ℕ) (ω : ℕ → ∀ i, ΞC i × ΞQ i) :
    dianaTraj Q C f γ α s₀ k ω = iidTraj (dianaStep Q C f γ α) s₀ k ω := by rfl

/-- Weighted shift potential (`\label{lemma:DIANA_sigmak}`, `arxiv.tex:953`):
$\sigma(h) = \frac{1}{n} \sum_{i=1}^n \omega_i \|h_i - \nabla f_i(x^\star)\|^2$. -/
noncomputable def dianaWeightedSigma (ω : Fin n → ℝ) (f : Fin n → H → ℝ)
    (xStar : H) (h : Fin n → H) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ω i * ‖h i - gradient (f i) xStar‖ ^ 2

theorem dianaWeightedSigma_def (ω : Fin n → ℝ) (f : Fin n → H → ℝ) (xStar : H) :
    dianaWeightedSigma ω f xStar = fun h ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, ω i * ‖h i - gradient (f i) xStar‖ ^ 2 := by rfl

@[simp, grind =]
theorem dianaWeightedSigma_apply (ω : Fin n → ℝ) (f : Fin n → H → ℝ) (xStar : H) (h : Fin n → H) :
    dianaWeightedSigma ω f xStar h =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ω i * ‖h i - gradient (f i) xStar‖ ^ 2 := by rfl

theorem dianaWeightedSigma_nonneg {ω : Fin n → ℝ} (hω : ∀ i, 0 ≤ ω i)
    (f : Fin n → H → ℝ) (xStar : H) (h : Fin n → H) : 0 ≤ dianaWeightedSigma ω f xStar h :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hω i) (sq_nonneg _))

/-- Weighted DIANA Lyapunov potential (`arxiv.tex:454`). -/
noncomputable def dianaWeightedLyapunov (ω : Fin n → ℝ) (f : Fin n → H → ℝ)
    (xStar : H) (M γ : ℝ) (s : H × (Fin n → H)) : ℝ :=
  ‖s.1 - xStar‖ ^ 2 + M * γ ^ 2 * dianaWeightedSigma ω f xStar s.2

theorem dianaWeightedLyapunov_def (ω : Fin n → ℝ) (f : Fin n → H → ℝ) (xStar : H) (M γ : ℝ) :
    dianaWeightedLyapunov ω f xStar M γ =
      fun s ↦ ‖s.1 - xStar‖ ^ 2 + M * γ ^ 2 * dianaWeightedSigma ω f xStar s.2 := by rfl

@[simp, grind =]
theorem dianaWeightedLyapunov_apply (ω : Fin n → ℝ) (f : Fin n → H → ℝ)
    (xStar : H) (M γ : ℝ) (s : H × (Fin n → H)) :
    dianaWeightedLyapunov ω f xStar M γ s =
      ‖s.1 - xStar‖ ^ 2 + M * γ ^ 2 * dianaWeightedSigma ω f xStar s.2 := by rfl

theorem dianaWeightedLyapunov_nonneg {ω : Fin n → ℝ} (hω : ∀ i, 0 ≤ ω i)
    (f : Fin n → H → ℝ) (xStar : H) {M : ℝ} (hM : 0 ≤ M) (γ : ℝ) (s : H × (Fin n → H)) :
    0 ≤ dianaWeightedLyapunov ω f xStar M γ s :=
  add_nonneg (sq_nonneg _)
    (mul_nonneg (mul_nonneg hM (sq_nonneg γ)) (dianaWeightedSigma_nonneg hω f xStar s.2))

/-- Unweighted shift error potential:
$\sigma_{\mathrm{unw}}(h) = \frac{1}{n} \sum_{i=1}^n \|h_i - \nabla f_i(x^\star)\|^2$. -/
noncomputable def dianaUnweightedSigma (f : Fin n → H → ℝ) (xStar : H) (h : Fin n → H) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ‖h i - gradient (f i) xStar‖ ^ 2

theorem dianaUnweightedSigma_def (f : Fin n → H → ℝ) (xStar : H) :
    dianaUnweightedSigma f xStar =
      fun h ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖h i - gradient (f i) xStar‖ ^ 2 := by rfl

@[simp, grind =]
theorem dianaUnweightedSigma_apply (f : Fin n → H → ℝ) (xStar : H) (h : Fin n → H) :
    dianaUnweightedSigma f xStar h =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖h i - gradient (f i) xStar‖ ^ 2 := by rfl

theorem dianaUnweightedSigma_nonneg (f : Fin n → H → ℝ) (xStar : H) (h : Fin n → H) :
    0 ≤ dianaUnweightedSigma f xStar h :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Unweighted DIANA Lyapunov potential (`arxiv.tex:443, 449`). -/
noncomputable def dianaUnweightedLyapunov (f : Fin n → H → ℝ)
    (xStar : H) (M γ : ℝ) (s : H × (Fin n → H)) : ℝ :=
  ‖s.1 - xStar‖ ^ 2 + M * γ ^ 2 * dianaUnweightedSigma f xStar s.2

theorem dianaUnweightedLyapunov_def (f : Fin n → H → ℝ) (xStar : H) (M γ : ℝ) :
    dianaUnweightedLyapunov f xStar M γ =
      fun s ↦ ‖s.1 - xStar‖ ^ 2 + M * γ ^ 2 * dianaUnweightedSigma f xStar s.2 := by rfl

@[simp, grind =]
theorem dianaUnweightedLyapunov_apply (f : Fin n → H → ℝ)
    (xStar : H) (M γ : ℝ) (s : H × (Fin n → H)) :
    dianaUnweightedLyapunov f xStar M γ s =
      ‖s.1 - xStar‖ ^ 2 + M * γ ^ 2 * dianaUnweightedSigma f xStar s.2 := by rfl

theorem dianaUnweightedLyapunov_nonneg (f : Fin n → H → ℝ) (xStar : H)
    {M : ℝ} (hM : 0 ≤ M) (γ : ℝ) (s : H × (Fin n → H)) :
    0 ≤ dianaUnweightedLyapunov f xStar M γ s :=
  add_nonneg (sq_nonneg _)
    (mul_nonneg (mul_nonneg hM (sq_nonneg γ)) (dianaUnweightedSigma_nonneg f xStar s.2))

end StepAndLyapunov

/-! ### Measurability, Product-Space Marginals, and Lemma 4 -/

section LemmaFour

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem isUnbiasedCompressor_prod_snd {ΞC ΞQ : Type*}
    [MeasurableSpace ΞC] [MeasurableSpace ΞQ] {Q : ΞQ → H → H} {νC : Measure ΞC}
    {νQ : Measure ΞQ} [IsProbabilityMeasure νC] [IsProbabilityMeasure νQ] {ω : ℝ}
    (hQ : IsUnbiasedCompressor Q νQ ω) :
    IsUnbiasedCompressor (fun p : ΞC × ΞQ ↦ Q p.2) (νC.prod νQ) ω := by
  rw [isUnbiasedCompressor_iff]
  refine ⟨fun u ↦ (hQ.memLp_apply u).comp_measurePreserving measurePreserving_snd,
    fun u ↦ ?_, fun u ↦ ?_⟩
  · change ∫ p : ΞC × ΞQ, Q p.2 u ∂(νC.prod νQ) = u
    rw [integral_fun_snd (fun q ↦ Q q u), probReal_univ, one_smul, hQ.integral_eq u]
  · change ∫ p : ΞC × ΞQ, ‖Q p.2 u - u‖ ^ 2 ∂(νC.prod νQ) ≤ ω * ‖u‖ ^ 2
    rw [integral_fun_snd (fun q ↦ ‖Q q u - u‖ ^ 2), probReal_univ, smul_eq_mul, one_mul]
    exact hQ.integral_norm_sub_sq_le u

private theorem maxParam_div_nat_eq {n : ℕ} [NeZero n] (a b : Fin n → ℝ) :
    maxParam (fun i ↦ a i * b i / (n : ℝ)) = (n : ℝ)⁻¹ * maxParam (fun i ↦ b i * a i) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  refine le_antisymm (maxParam_le_iff.mpr fun i ↦ ?_) ?_
  · rw [show a i * b i / (n : ℝ) = (n : ℝ)⁻¹ * (b i * a i) by ring]
    exact mul_le_mul_of_nonneg_left (le_maxParam (fun j ↦ b j * a j) i) (inv_nonneg.mpr hn.le)
  · rw [← mul_le_mul_iff_right₀ hn, show (n : ℝ) * ((n : ℝ)⁻¹ * maxParam (fun i ↦ b i * a i)) =
        maxParam (fun i ↦ b i * a i) by field_simp [hn.ne'], maxParam_le_iff]
    intro i
    have hmul := mul_le_mul_of_nonneg_left (le_maxParam (fun j ↦ a j * b j / (n : ℝ)) i) hn.le
    have hid : (n : ℝ) * (a i * b i / (n : ℝ)) = b i * a i := by field_simp [hn.ne']
    linarith

private theorem integrable_and_integral_worker_diana_sub_sq_le [Nontrivial H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {ΞC ΞQ : Type*} [MeasurableSpace ΞC] [MeasurableSpace ΞQ]
    {νC : Measure ΞC} {νQ : Measure ΞQ} [IsProbabilityMeasure νC] [IsProbabilityMeasure νQ]
    {C : ΞC → H → H} {Q : ΞQ → H → H} {δ ω L : ℝ} {f : H → ℝ}
    (hC : IsContractiveCompressor C νC δ) (hQ : IsUnbiasedCompressor Q νQ ω)
    (hQ_meas : Measurable (Function.uncurry Q)) (hconv : ConvexOn ℝ univ f)
    (hsmooth : IsLSmooth L f) {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ (1 + ω * (1 - δ))⁻¹)
    (h₀ x xStar : H) :
    Integrable (fun p : ΞC × ΞQ ↦
        ‖h₀ + α • inducedCompressor C Q p (gradient f x - h₀) - gradient f xStar‖ ^ 2)
        (νC.prod νQ) ∧
      ∫ p : ΞC × ΞQ, ‖h₀ + α • inducedCompressor C Q p (gradient f x - h₀) - gradient f xStar‖ ^ 2
          ∂(νC.prod νQ) ≤
        (1 - α) * ‖h₀ - gradient f xStar‖ ^ 2 + 2 * α * L * bregmanDivergence f x xStar := by
  let μ := νC.prod νQ; let g := gradient f x; let hStar := gradient f xStar; let u := g - h₀
  have hInd := isUnbiasedCompressor_inducedCompressor hC hQ hQ_meas.stronglyMeasurable hQ.nonneg
  have hm_mem := hInd.memLp_apply u; have hm_int := hInd.integrable u
  have hm_sq : Integrable (fun p : ΞC × ΞQ ↦ ‖inducedCompressor C Q p u‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hm_mem.aestronglyMeasurable).mp hm_mem
  have herr_mem : MemLp (fun p : ΞC × ΞQ ↦ (h₀ - hStar) + α • inducedCompressor C Q p u) 2 μ :=
    (memLp_const (h₀ - hStar)).add (hm_mem.const_smul α)
  have herr_sq : Integrable (fun p : ΞC × ΞQ ↦
      ‖h₀ + α • inducedCompressor C Q p u - hStar‖ ^ 2) μ := by
    rw [show (fun p : ΞC × ΞQ ↦ ‖h₀ + α • inducedCompressor C Q p u - hStar‖ ^ 2) =
        fun p ↦ ‖(h₀ - hStar) + α • inducedCompressor C Q p u‖ ^ 2 by ext p; congr 2; abel]
    exact (memLp_two_iff_integrable_sq_norm herr_mem.aestronglyMeasurable).mp herr_mem
  refine ⟨herr_sq, ?_⟩
  have hint1 : Integrable (fun _ : ΞC × ΞQ ↦ ‖h₀ - hStar‖ ^ 2) μ := integrable_const _
  have hint2 : Integrable (fun p : ΞC × ΞQ ↦
      2 * α * ⟪inducedCompressor C Q p u, h₀ - hStar⟫_ℝ) μ :=
    (hm_int.inner_const (h₀ - hStar)).const_mul (2 * α)
  have hexp : ∀ p : ΞC × ΞQ, ‖h₀ + α • inducedCompressor C Q p u - hStar‖ ^ 2 =
      (‖h₀ - hStar‖ ^ 2 + 2 * α * ⟪inducedCompressor C Q p u, h₀ - hStar⟫_ℝ) +
        α ^ 2 * ‖inducedCompressor C Q p u‖ ^ 2 := fun p ↦ by
    rw [show h₀ + α • inducedCompressor C Q p u - hStar =
        (h₀ - hStar) + α • inducedCompressor C Q p u by abel, norm_add_sq_real,
      real_inner_smul_right, real_inner_comm, norm_smul, Real.norm_of_nonneg hα0, mul_pow]; ring
  have hcross : ∫ p : ΞC × ΞQ, 2 * α * ⟪inducedCompressor C Q p u, h₀ - hStar⟫_ℝ ∂μ =
      2 * α * ⟪u, h₀ - hStar⟫_ℝ := by
    rw [show (fun p : ΞC × ΞQ ↦ 2 * α * ⟪inducedCompressor C Q p u, h₀ - hStar⟫_ℝ) =
        fun p ↦ 2 * α * ⟪h₀ - hStar, inducedCompressor C Q p u⟫_ℝ from
      funext fun p ↦ by rw [real_inner_comm]]
    rw [integral_const_mul, integral_inner hm_int (h₀ - hStar), hInd.integral_eq u,
      real_inner_comm]
  change ∫ p, ‖h₀ + α • inducedCompressor C Q p u - hStar‖ ^ 2 ∂μ ≤ _
  simp_rw [hexp]
  rw [integral_add
      (f := fun p ↦ ‖h₀ - hStar‖ ^ 2 + 2 * α * ⟪inducedCompressor C Q p u, h₀ - hStar⟫_ℝ)
      (g := fun p ↦ α ^ 2 * ‖inducedCompressor C Q p u‖ ^ 2)
      (hint1.add hint2) (hm_sq.const_mul (α ^ 2)),
    integral_add hint1 hint2, integral_const, probReal_univ, smul_eq_mul, one_mul, hcross,
    integral_const_mul]
  have h2nd := mul_le_mul_of_nonneg_left (hInd.integral_norm_sq_le u) (sq_nonneg α)
  have hden_pos : 0 < 1 + ω * (1 - δ) :=
    by linarith [mul_nonneg hQ.nonneg (sub_nonneg.mpr hC.le_one)]
  have hα_mul := (mul_le_mul_of_nonneg_right hα hden_pos.le).trans_eq (inv_mul_cancel₀ hden_pos.ne')
  have hmul := mul_le_mul_of_nonneg_left hα_mul hα0
  have hα_sq : α ^ 2 * ((1 + ω * (1 - δ)) * ‖u‖ ^ 2) ≤ α * ‖u‖ ^ 2 := by
    nlinarith [sq_nonneg ‖u‖]
  have hdot : 2 * ⟪u, h₀ - hStar⟫_ℝ + ‖u‖ ^ 2 = ‖g - hStar‖ ^ 2 - ‖h₀ - hStar‖ ^ 2 := by
    have hns := norm_add_sq_real u (h₀ - hStar)
    rw [show u + (h₀ - hStar) = g - hStar by dsimp only [u]; abel] at hns; linarith
  have hα_sm := mul_le_mul_of_nonneg_left (bregman_smooth_ineq hconv hsmooth x xStar) hα0
  nlinarith [hdot]

section Indexed

variable {n : ℕ} {ΞC ΞQ : Fin n → Type*}
  [∀ i, MeasurableSpace (ΞC i)] [∀ i, MeasurableSpace (ΞQ i)]
  {νC : ∀ i, Measure (ΞC i)} {νQ : ∀ i, Measure (ΞQ i)}
  {C : ∀ i, ΞC i → H → H} {Q : ∀ i, ΞQ i → H → H}
  {δ ω L : Fin n → ℝ} {f : Fin n → H → ℝ}

/-- Joint measurability of `dianaStep` when local gradients are continuous and compressors are
jointly measurable on a second-countable Borel Hilbert space. -/
theorem measurable_dianaStep [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (hconv : ∀ i, ConvexOn ℝ univ (f i)) (hsmooth : ∀ i, IsLSmooth (L i) (f i))
    (hQ_meas : ∀ i, Measurable (Function.uncurry (Q i)))
    (hC_meas : ∀ i, Measurable (Function.uncurry (C i))) (γ α : ℝ) :
    Measurable (Function.uncurry (dianaStep Q C f γ α)) := by
  let P := (H × (Fin n → H)) × (∀ i, ΞC i × ΞQ i)
  have hh : ∀ i, Measurable (fun p : P ↦ p.1.2 i) := fun i ↦
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
  have hξQ : ∀ i, Measurable (fun p : P ↦ (p.2 i).2) := fun i ↦
    measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd)
  have hdiff : ∀ i, Measurable (fun p : P ↦ gradient (f i) p.1.1 - p.1.2 i) := fun i ↦
    (((hsmooth i).continuous_gradient (hconv i)).measurable.comp
      (measurable_fst.comp measurable_fst)).sub (hh i)
  have hQ_t : ∀ i, Measurable (fun p : P ↦ Q i (p.2 i).2 (gradient (f i) p.1.1 - p.1.2 i)) :=
    fun i ↦ (hQ_meas i).comp ((hξQ i).prodMk (hdiff i))
  have hC_t : ∀ i, Measurable (fun p : P ↦ C i (p.2 i).1 (gradient (f i) p.1.1 - p.1.2 i)) :=
    fun i ↦ (hC_meas i).comp
      ((measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)).prodMk (hdiff i))
  have hfst : Measurable (fun p : P ↦
      dcgdShiftStep (fun i q ↦ Q i q.2) f γ p.1.2 p.2 p.1.1) := by
    simp only [dcgdShiftStep_apply, dcgdShiftEstimator_apply]
    exact (measurable_fst.comp measurable_fst).sub (Measurable.const_smul (Measurable.const_smul
      (Finset.measurable_sum Finset.univ fun i _ ↦ (hh i).add (hQ_t i)) (n : ℝ)⁻¹) γ)
  have hsnd : Measurable (fun p : P ↦ dianaShiftUpdate C Q f α p.1.2 p.2 p.1.1) := by
    simp only [dianaShiftUpdate_def, inducedCompressor_def]
    exact measurable_pi_iff.mpr fun i ↦ (hh i).add (Measurable.const_smul
      ((hC_t i).add ((hQ_meas i).comp ((hξQ i).prodMk ((hdiff i).sub (hC_t i))))) α)
  exact hfst.prodMk hsnd

/-- **Lemma 4, part 1 (`\label{lemma:DIANA_sigmak}`, `arxiv.tex:957`)**: unbiasedness of $g^k$. -/
theorem lemma_diana_sigma_unbiased [∀ i, IsProbabilityMeasure (νC i)]
    [∀ i, IsProbabilityMeasure (νQ i)]
    (hQ : ∀ i, IsUnbiasedCompressor (Q i) (νQ i) (ω i))
    (hf : ∀ i, Differentiable ℝ (f i)) (h : Fin n → H) (x : H) :
    ∫ ξ, dcgdShiftEstimator (fun i (p : ΞC i × ΞQ i) ↦ Q i p.2) f h ξ x
        ∂(Measure.pi fun i ↦ (νC i).prod (νQ i)) =
      gradient (TauCeti.finiteSumObj f) x :=
  integral_dcgdShiftEstimator (μ := fun i ↦ (νC i).prod (νQ i))
    (fun i ↦ isUnbiasedCompressor_prod_snd (hQ i)) hf h x

/-- **Lemma 4, part 2 (`\label{lemma:DIANA_sigmak}`, `arxiv.tex:959`)**: expected smoothness bound
for $g^k$ around $\nabla f(x^\star)$. -/
theorem lemma_diana_sigma_expected_smoothness [Nontrivial H] [NeZero n]
    [∀ i, IsProbabilityMeasure (νC i)] [∀ i, IsProbabilityMeasure (νQ i)]
    (hQ : ∀ i, IsUnbiasedCompressor (Q i) (νQ i) (ω i))
    (hconv : ∀ i, ConvexOn ℝ univ (f i)) (hsmooth : ∀ i, IsLSmooth (L i) (f i))
    (h : Fin n → H) (x xStar : H) :
    ∫ ξ, ‖dcgdShiftEstimator (fun i (p : ΞC i × ΞQ i) ↦ Q i p.2) f h ξ x -
        gradient (TauCeti.finiteSumObj f) xStar‖ ^ 2
        ∂(Measure.pi fun i ↦ (νC i).prod (νQ i)) ≤
      2 * (2 * maxParam (fun i ↦ L i * ω i / (n : ℝ)) + maxParam L) *
          bregmanDivergence (TauCeti.finiteSumObj f) x xStar +
        2 / (n : ℝ) * dianaWeightedSigma ω f xStar h := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hbound := integral_norm_dcgdShiftEstimator_sub_opt_sq_le
    (μ := fun i ↦ (νC i).prod (νQ i)) (fun i ↦ isUnbiasedCompressor_prod_snd (hQ i))
    (fun i ↦ (hQ i).nonneg) hconv hsmooth (isLSmooth_finiteSumObj_maxParam hsmooth) h x xStar
  rw [show 2 * (2 / (n : ℝ) * maxParam (fun i ↦ ω i * L i) + maxParam L) =
      2 * (2 * maxParam (fun i ↦ L i * ω i / (n : ℝ)) + maxParam L) by
      rw [maxParam_div_nat_eq L ω]; ring,
    show 2 / (n : ℝ) ^ 2 * ∑ i : Fin n, ω i * ‖h i - gradient (f i) xStar‖ ^ 2 =
      2 / (n : ℝ) * dianaWeightedSigma ω f xStar h by
      rw [dianaWeightedSigma_apply]; field_simp [hn.ne']] at hbound
  exact hbound

private theorem integrable_and_integral_weighted_update [Nontrivial H] [NeZero n]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    [∀ i, IsProbabilityMeasure (νC i)] [∀ i, IsProbabilityMeasure (νQ i)]
    (hC : ∀ i, IsContractiveCompressor (C i) (νC i) (δ i))
    (hQ : ∀ i, IsUnbiasedCompressor (Q i) (νQ i) (ω i))
    (hQ_meas : ∀ i, Measurable (Function.uncurry (Q i)))
    (hconv : ∀ i, ConvexOn ℝ univ (f i)) (hsmooth : ∀ i, IsLSmooth (L i) (f i))
    {w : Fin n → ℝ} {W : ℝ} (hw_nn : ∀ i, 0 ≤ w i) (hW : ∀ i, w i * L i ≤ W)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : ∀ i, α ≤ (1 + ω i * (1 - δ i))⁻¹)
    (h : Fin n → H) (x xStar : H) :
    Integrable (fun ξ : ∀ i, ΞC i × ΞQ i ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        w i * ‖dianaShiftUpdate C Q f α h ξ x i - gradient (f i) xStar‖ ^ 2)
        (Measure.pi fun i ↦ (νC i).prod (νQ i)) ∧
      ∫ ξ : ∀ i, ΞC i × ΞQ i, (n : ℝ)⁻¹ * ∑ i : Fin n,
          w i * ‖dianaShiftUpdate C Q f α h ξ x i - gradient (f i) xStar‖ ^ 2
          ∂(Measure.pi fun i ↦ (νC i).prod (νQ i)) ≤
        (1 - α) * ((n : ℝ)⁻¹ * ∑ i : Fin n, w i * ‖h i - gradient (f i) xStar‖ ^ 2) +
          2 * α * W * bregmanDivergence (TauCeti.finiteSumObj f) x xStar := by
  let P_step := Measure.pi fun i : Fin n ↦ (νC i).prod (νQ i)
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hw_step : ∀ i, Integrable (fun p : ΞC i × ΞQ i ↦
      ‖h i + α • inducedCompressor (C i) (Q i) p (gradient (f i) x - h i) -
        gradient (f i) xStar‖ ^ 2) ((νC i).prod (νQ i)) ∧ _ := fun i ↦
    integrable_and_integral_worker_diana_sub_sq_le (hC i) (hQ i) (hQ_meas i)
      (hconv i) (hsmooth i) hα0 (hα i) (h i) x xStar
  have hint_term : ∀ i : Fin n, Integrable (fun ξ : ∀ j, ΞC j × ΞQ j ↦
      w i * ‖dianaShiftUpdate C Q f α h ξ x i - gradient (f i) xStar‖ ^ 2) P_step := fun i ↦
    ((measurePreserving_eval (fun j ↦ (νC j).prod (νQ j)) i).integrable_comp_of_integrable
      (hw_step i).1).const_mul (w i)
  refine ⟨(integrable_finsetSum Finset.univ fun i _ ↦ hint_term i).const_mul (n : ℝ)⁻¹, ?_⟩
  have hworker : ∀ i : Fin n,
      ∫ ξ, w i * ‖dianaShiftUpdate C Q f α h ξ x i - gradient (f i) xStar‖ ^ 2 ∂P_step ≤
        (1 - α) * (w i * ‖h i - gradient (f i) xStar‖ ^ 2) +
          2 * α * W * bregmanDivergence (f i) x xStar := fun i ↦ by
    have heval := integral_comp_eval (X := fun j ↦ ΞC j × ΞQ j)
      (μ := fun j ↦ (νC j).prod (νQ j)) (hw_step i).1.aestronglyMeasurable
    rw [integral_const_mul, show ∫ ξ : ∀ j, ΞC j × ΞQ j,
        ‖dianaShiftUpdate C Q f α h ξ x i - gradient (f i) xStar‖ ^ 2 ∂P_step = _ from heval]
    have hmul := mul_le_mul_of_nonneg_left (hw_step i).2 (hw_nn i)
    have hbreg_nn :=
      bregmanDivergence_nonneg_of_convexOn (hconv i) (hsmooth i).differentiable x xStar
    have h1 := mul_le_mul_of_nonneg_left (hW i)
      (by positivity : 0 ≤ 2 * α * bregmanDivergence (f i) x xStar)
    linarith
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_term i]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hworker i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn.le)
  rw [bregmanDivergence_finiteSumObj (fun i ↦ (hsmooth i).differentiable) x xStar]
  linarith

/-- **Lemma 4, part 3 (`\label{lemma:DIANA_sigmak}`, `arxiv.tex:960`)**: weighted shift-error
recursion $\mathbb{E}[\sigma^{k+1} \mid x^k, h^k] \le (1 - \alpha)\sigma^k +
2\alpha\max_i(L_i \omega_i) D_f(x^k, x^\star)$. -/
theorem lemma_diana_sigma_recursion [Nontrivial H] [NeZero n]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    [∀ i, IsProbabilityMeasure (νC i)] [∀ i, IsProbabilityMeasure (νQ i)]
    (hC : ∀ i, IsContractiveCompressor (C i) (νC i) (δ i))
    (hQ : ∀ i, IsUnbiasedCompressor (Q i) (νQ i) (ω i))
    (hQ_meas : ∀ i, Measurable (Function.uncurry (Q i)))
    (hconv : ∀ i, ConvexOn ℝ univ (f i)) (hsmooth : ∀ i, IsLSmooth (L i) (f i))
    {α : ℝ} (hα0 : 0 ≤ α) (hα : ∀ i, α ≤ (1 + ω i * (1 - δ i))⁻¹)
    (h : Fin n → H) (x xStar : H) :
    ∫ ξ, dianaWeightedSigma ω f xStar (dianaShiftUpdate C Q f α h ξ x)
        ∂(Measure.pi fun i ↦ (νC i).prod (νQ i)) ≤
      (1 - α) * dianaWeightedSigma ω f xStar h +
        2 * α * maxParam (fun i ↦ L i * ω i) *
          bregmanDivergence (TauCeti.finiteSumObj f) x xStar := by
  simpa only [dianaWeightedSigma_apply] using (integrable_and_integral_weighted_update hC hQ
    hQ_meas hconv hsmooth (fun i ↦ (hQ i).nonneg)
    (fun i ↦ by rw [mul_comm]; exact le_maxParam (fun j ↦ L j * ω j) i) hα0 hα h x xStar).2

/-- **Lemma 4 (`\label{lemma:DIANA_sigmak}`, `arxiv.tex:950-1015`)**: combined three-part
conditional characterization for generalized DIANA. -/
theorem lemma_diana_sigma [Nontrivial H] [NeZero n]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    [∀ i, IsProbabilityMeasure (νC i)] [∀ i, IsProbabilityMeasure (νQ i)]
    (hC : ∀ i, IsContractiveCompressor (C i) (νC i) (δ i))
    (hQ : ∀ i, IsUnbiasedCompressor (Q i) (νQ i) (ω i))
    (hQ_meas : ∀ i, Measurable (Function.uncurry (Q i)))
    (hconv : ∀ i, ConvexOn ℝ univ (f i)) (hsmooth : ∀ i, IsLSmooth (L i) (f i))
    {α : ℝ} (hα0 : 0 ≤ α) (hα : ∀ i, α ≤ (1 + ω i * (1 - δ i))⁻¹)
    (h : Fin n → H) (x xStar : H) :
    (∫ ξ, dcgdShiftEstimator (fun i p ↦ Q i p.2) f h ξ x
        ∂(Measure.pi fun i ↦ (νC i).prod (νQ i)) = gradient (TauCeti.finiteSumObj f) x) ∧
    (∫ ξ, ‖dcgdShiftEstimator (fun i p ↦ Q i p.2) f h ξ x -
        gradient (TauCeti.finiteSumObj f) xStar‖ ^ 2
        ∂(Measure.pi fun i ↦ (νC i).prod (νQ i)) ≤
      2 * (2 * maxParam (fun i ↦ L i * ω i / (n : ℝ)) + maxParam L) *
          bregmanDivergence (TauCeti.finiteSumObj f) x xStar +
        2 / (n : ℝ) * dianaWeightedSigma ω f xStar h) ∧
    (∫ ξ, dianaWeightedSigma ω f xStar (dianaShiftUpdate C Q f α h ξ x)
        ∂(Measure.pi fun i ↦ (νC i).prod (νQ i)) ≤
      (1 - α) * dianaWeightedSigma ω f xStar h +
        2 * α * maxParam (fun i ↦ L i * ω i) *
          bregmanDivergence (TauCeti.finiteSumObj f) x xStar) :=
  ⟨lemma_diana_sigma_unbiased hQ (fun i ↦ (hsmooth i).differentiable) h x,
    lemma_diana_sigma_expected_smoothness hQ hconv hsmooth h x xStar,
    lemma_diana_sigma_recursion hC hQ hQ_meas hconv hsmooth hα0 hα h x xStar⟩

end Indexed

end LemmaFour

/-! ### Theorem 3: Weighted and Unweighted Convergence -/

section TheoremThree

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Strong convexity parameter $\mu$ of the finite-sum objective cannot exceed $L_{\max}$. -/
theorem strongConvex_le_maxParam_L [Nontrivial H] {n : ℕ} [NeZero n] {L : Fin n → ℝ} {μ : ℝ}
    {f : Fin n → H → ℝ} (hsmooth : ∀ i, IsLSmooth (L i) (f i))
    (hf_sc : StrongConvexOn univ μ (TauCeti.finiteSumObj f)) : μ ≤ maxParam L := by
  have hf_sm := isLSmooth_finiteSumObj_maxParam hsmooth
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hlow := hf_sc.add_inner_add_half_le_of_hasFDerivAt (hf_sm.hasFDerivAt 0) v
  have hupp := hf_sm.quad_upper v 0
  simp only [sub_zero] at hlow hupp
  nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hv)]

private theorem mul_inv_le_one_of_nonneg {γ d : ℝ} (hd : 0 ≤ d) (hγ : γ ≤ d⁻¹) : γ * d ≤ 1 := by
  rcases hd.eq_or_lt with rfl | hd_pos
  · simp
  · exact (mul_le_mul_of_nonneg_right hγ hd_pos.le).trans_eq (inv_mul_cancel₀ hd_pos.ne')

private theorem integrable_dcgdShiftStep_sub_sq {n : ℕ} {ΞC ΞQ : Fin n → Type*}
    [∀ i, MeasurableSpace (ΞC i)] [∀ i, MeasurableSpace (ΞQ i)]
    (νC : ∀ i, Measure (ΞC i)) {νQ : ∀ i, Measure (ΞQ i)}
    [∀ i, IsProbabilityMeasure (νC i)] [∀ i, IsProbabilityMeasure (νQ i)]
    {Q : ∀ i, ΞQ i → H → H} {ω : Fin n → ℝ} (hQ : ∀ i, IsUnbiasedCompressor (Q i) (νQ i) (ω i))
    (f : Fin n → H → ℝ) (γ : ℝ) (h : Fin n → H) (x xStar : H) :
    Integrable (fun ξ : ∀ i, ΞC i × ΞQ i ↦
        ‖dcgdShiftStep (fun i (p : ΞC i × ΞQ i) ↦ Q i p.2) f γ h ξ x - xStar‖ ^ 2)
      (Measure.pi fun i ↦ (νC i).prod (νQ i)) := by
  have hmem_est := memLp_dcgdShiftEstimator (μ := fun i ↦ (νC i).prod (νQ i))
    (fun i ↦ isUnbiasedCompressor_prod_snd (hQ i)) f h x
  have hmem_step : MemLp (fun ξ : ∀ i, ΞC i × ΞQ i ↦
      dcgdShiftStep (fun i (p : ΞC i × ΞQ i) ↦ Q i p.2) f γ h ξ x - xStar) 2
      (Measure.pi fun i ↦ (νC i).prod (νQ i)) := by
    rw [show (fun ξ : ∀ i, ΞC i × ΞQ i ↦
          dcgdShiftStep (fun i (p : ΞC i × ΞQ i) ↦ Q i p.2) f γ h ξ x - xStar) =
        fun ξ ↦ (x - xStar) -
          γ • dcgdShiftEstimator (fun i (p : ΞC i × ΞQ i) ↦ Q i p.2) f h ξ x from
      funext fun ξ ↦ by simp only [dcgdShiftStep_apply]; abel]
    exact (memLp_const (x - xStar)).sub (hmem_est.const_smul γ)
  exact (memLp_two_iff_integrable_sq_norm hmem_step.aestronglyMeasurable).mp hmem_step

section Convergence

variable {n : ℕ} [NeZero n] [Nontrivial H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {ΞC ΞQ : Fin n → Type*} [∀ i, MeasurableSpace (ΞC i)] [∀ i, MeasurableSpace (ΞQ i)]
  {νC : ∀ i, Measure (ΞC i)} {νQ : ∀ i, Measure (ΞQ i)}
  [∀ i, IsProbabilityMeasure (νC i)] [∀ i, IsProbabilityMeasure (νQ i)]
  {C : ∀ i, ΞC i → H → H} {Q : ∀ i, ΞQ i → H → H}
  {δ ω L : Fin n → ℝ} {μ : ℝ} {f : Fin n → H → ℝ}

private theorem diana_lyapunov_convergence
    (hQ : ∀ i, IsUnbiasedCompressor (Q i) (νQ i) (ω i))
    (hC_meas : ∀ i, Measurable (Function.uncurry (C i)))
    (hQ_meas : ∀ i, Measurable (Function.uncurry (Q i)))
    (hconv : ∀ i, ConvexOn ℝ univ (f i)) (hsmooth : ∀ i, IsLSmooth (L i) (f i))
    (hf_sc : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    {xStar : H} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    {α γ M B_σ C_σ : ℝ} (hM : 0 < M) (hγ0 : 0 ≤ γ) (hC_nn : 0 ≤ C_σ)
    (hγ_bound : γ * (2 / (n : ℝ) * maxParam (fun i ↦ ω i * L i) + maxParam L + M * C_σ) ≤ 1)
    {σ : (Fin n → H) → ℝ} (hσ_meas : Measurable σ) (hσ_nn : ∀ h, 0 ≤ σ h)
    (hσ_dom : ∀ h, 2 / (n : ℝ) * dianaWeightedSigma ω f xStar h ≤ B_σ * σ h)
    (hσ_step : ∀ x h,
      Integrable (fun ξ ↦ σ (dianaShiftUpdate C Q f α h ξ x))
          (Measure.pi fun i ↦ (νC i).prod (νQ i)) ∧
        ∫ ξ, σ (dianaShiftUpdate C Q f α h ξ x) ∂(Measure.pi fun i ↦ (νC i).prod (νQ i)) ≤
          (1 - α) * σ h + 2 * C_σ * bregmanDivergence (TauCeti.finiteSumObj f) x xStar)
    (s₀ : H × (Fin n → H)) (k : ℕ) :
    (∀ m : ℕ, Integrable (fun ω' ↦ ‖(dianaTraj Q C f γ α s₀ m ω').1 - xStar‖ ^ 2 +
          M * γ ^ 2 * σ (dianaTraj Q C f γ α s₀ m ω').2)
        (Measure.infinitePi fun _ ↦ Measure.pi fun i ↦ (νC i).prod (νQ i))) ∧
      ∫ ω', (‖(dianaTraj Q C f γ α s₀ k ω').1 - xStar‖ ^ 2 +
            M * γ ^ 2 * σ (dianaTraj Q C f γ α s₀ k ω').2)
          ∂(Measure.infinitePi fun _ ↦ Measure.pi fun i ↦ (νC i).prod (νQ i)) ≤
        (max (1 - γ * μ) (1 - α + B_σ / M)) ^ k *
          (‖s₀.1 - xStar‖ ^ 2 + M * γ ^ 2 * σ s₀.2) := by
  let P_step := Measure.pi fun i : Fin n ↦ (νC i).prod (νQ i)
  let Φ : H × (Fin n → H) → ℝ := fun s ↦ ‖s.1 - xStar‖ ^ 2 + M * γ ^ 2 * σ s.2
  let ρ := max (1 - γ * μ) (1 - α + B_σ / M)
  have hγL : γ * maxParam L ≤ 1 := by
    have ht : 0 ≤ 2 / (n : ℝ) * maxParam (fun i ↦ ω i * L i) := mul_nonneg (by positivity)
      (maxParam_nonneg fun i ↦ mul_nonneg (hQ i).nonneg (hsmooth i).nonneg)
    exact (mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hM.le hC_nn]) hγ0).trans hγ_bound
  have hρ_nn : 0 ≤ ρ := le_max_of_le_left (sub_nonneg.mpr
    ((mul_le_mul_of_nonneg_left (strongConvex_le_maxParam_L hsmooth hf_sc) hγ0).trans hγL))
  have hΦ_meas : Measurable Φ := ((measurable_fst.sub measurable_const).norm.pow_const 2).add
    ((hσ_meas.comp measurable_snd).const_mul (M * γ ^ 2))
  have hstep_int : ∀ s : H × (Fin n → H), Integrable (fun ξ ↦ Φ (dianaStep Q C f γ α s ξ))
      P_step := fun s ↦
    (integrable_dcgdShiftStep_sub_sq νC hQ f γ s.2 s.1 xStar).add
      ((hσ_step s.1 s.2).1.const_mul (M * γ ^ 2))
  have hstep_le : ∀ s : H × (Fin n → H),
      ∫ ξ, Φ (dianaStep Q C f γ α s ξ) ∂P_step ≤ ρ * Φ s + 0 := fun ⟨x, h⟩ ↦ by
    have hS_rec := hσ_step x h
    have hsplit : ∫ ξ, Φ (dianaStep Q C f γ α (x, h) ξ) ∂P_step =
        (∫ ξ, ‖dcgdShiftStep (fun i (p : ΞC i × ΞQ i) ↦ Q i p.2) f γ h ξ x - xStar‖ ^ 2 ∂P_step) +
          M * γ ^ 2 * ∫ ξ, σ (dianaShiftUpdate C Q f α h ξ x) ∂P_step := by
      simp only [Φ, dianaStep_apply]
      rw [integral_add (integrable_dcgdShiftStep_sub_sq νC hQ f γ h x xStar)
        (hS_rec.1.const_mul (M * γ ^ 2)), integral_const_mul]
    have hR_step := integral_norm_dcgdShiftStep_sub_sq_le
      (Ξ := fun i ↦ ΞC i × ΞQ i) (μP := fun i ↦ (νC i).prod (νQ i))
      (fun i ↦ isUnbiasedCompressor_prod_snd (hQ i)) (fun i ↦ (hsmooth i).differentiable)
      hf_sc hγ0 hxStar h x
    have h_est := lemma_diana_sigma_expected_smoothness (νC := νC) (νQ := νQ)
      hQ hconv hsmooth h x xStar
    rw [maxParam_div_nat_eq L ω] at h_est
    have hest_alg :
        2 * (2 * ((n : ℝ)⁻¹ * maxParam (fun i ↦ ω i * L i)) + maxParam L) *
            bregmanDivergence (TauCeti.finiteSumObj f) x xStar =
          2 * (2 / (n : ℝ) * maxParam (fun i ↦ ω i * L i) + maxParam L) *
            bregmanDivergence (TauCeti.finiteSumObj f) x xStar := by ring
    have h_comb : ∫ ξ, ‖dcgdShiftStep (fun i (p : ΞC i × ΞQ i) ↦ Q i p.2) f γ h ξ x -
        xStar‖ ^ 2 ∂P_step ≤ (1 - γ * μ) * ‖x - xStar‖ ^ 2 -
          2 * γ * bregmanDivergence (TauCeti.finiteSumObj f) x xStar +
          γ ^ 2 * (2 * (2 / (n : ℝ) * maxParam (fun i ↦ ω i * L i) + maxParam L) *
            bregmanDivergence (TauCeti.finiteSumObj f) x xStar + B_σ * σ h) := by
      nlinarith [sq_nonneg γ, hσ_dom h, hest_alg]
    have hD_nn := bregmanDivergence_nonneg_of_convexOn (TauCeti.convexOn_finiteSumObj hconv)
      (differentiable_finiteSumObj fun i ↦ (hsmooth i).differentiable) x xStar
    rw [hsplit, add_zero]
    exact gorbunov_unified_sgd_one_step (sq_nonneg ‖x - xStar‖) (hσ_nn h) hD_nn
      hγ0 hM h_comb hS_rec.2 hγ_bound
  have htraj := integrable_and_integral_iidTraj_le
    (measurable_dianaStep hconv hsmooth hQ_meas hC_meas γ α) s₀ hΦ_meas
    (fun s ↦ add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hM.le (sq_nonneg γ)) (hσ_nn s.2)))
    hstep_int hstep_le
  refine ⟨fun m ↦ by simpa only [Φ, dianaTraj_def] using htraj.1 m, ?_⟩
  have hunroll := hom_linear_recursion_unroll
    (a := fun m ↦ ∫ ω', Φ (iidTraj (dianaStep Q C f γ α) s₀ m ω')
      ∂(Measure.infinitePi fun _ ↦ P_step))
    hρ_nn (fun m ↦ by simpa only [add_zero] using htraj.2 m) k
  simpa only [Φ, dianaTraj_def, iidTraj_zero, integral_const, probReal_univ, smul_eq_mul,
    one_mul] using hunroll

/-- **Theorem 3 (`\label{thm:diana_shift}`, weighted form)**: convergence of generalized DIANA with
the weighted Lyapunov potential $V^k = \|x^k - x^\star\|^2 + M \gamma^2 \sigma(h^k)$, step size
$\gamma \le (\frac{2}{n}\max_i(\omega_i L_i) + L_{\max} + \alpha M \max_i(L_i\omega_i))^{-1}$,
$M > 2 / (n\alpha)$, and sharp rate $\max(1 - \gamma\mu, 1 - \alpha + 2/(nM))$. -/
theorem dianaWeighted_convergence
    (hC : ∀ i, IsContractiveCompressor (C i) (νC i) (δ i))
    (hQ : ∀ i, IsUnbiasedCompressor (Q i) (νQ i) (ω i))
    (hC_meas : ∀ i, Measurable (Function.uncurry (C i)))
    (hQ_meas : ∀ i, Measurable (Function.uncurry (Q i)))
    (hconv : ∀ i, ConvexOn ℝ univ (f i)) (hsmooth : ∀ i, IsLSmooth (L i) (f i))
    (hf_sc : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    {xStar : H} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    {α γ M : ℝ} (hα0 : 0 < α) (hα : ∀ i, α ≤ (1 + ω i * (1 - δ i))⁻¹)
    (hM : 2 / ((n : ℝ) * α) < M) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ (2 / (n : ℝ) * maxParam (fun i ↦ ω i * L i) + maxParam L +
      α * M * maxParam (fun i ↦ L i * ω i))⁻¹)
    (s₀ : H × (Fin n → H)) (k : ℕ) :
    (∀ m : ℕ, Integrable
        (fun ω' ↦ dianaWeightedLyapunov ω f xStar M γ (dianaTraj Q C f γ α s₀ m ω'))
        (Measure.infinitePi fun _ ↦ Measure.pi fun i ↦ (νC i).prod (νQ i))) ∧
      ∫ ω', dianaWeightedLyapunov ω f xStar M γ (dianaTraj Q C f γ α s₀ k ω')
          ∂(Measure.infinitePi fun _ ↦ Measure.pi fun i ↦ (νC i).prod (νQ i)) ≤
        (max (1 - γ * μ) (1 - α + 2 / ((n : ℝ) * M))) ^ k *
          dianaWeightedLyapunov ω f xStar M γ s₀ := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hM_pos : 0 < M := lt_of_le_of_lt (by positivity) hM
  have hω_nn : ∀ i, 0 ≤ ω i := fun i ↦ (hQ i).nonneg
  have hL_nn : ∀ i, 0 ≤ L i := fun i ↦ (hsmooth i).nonneg
  have hden_nn : 0 ≤ 2 / (n : ℝ) * maxParam (fun i ↦ ω i * L i) + maxParam L +
      α * M * maxParam (fun i ↦ L i * ω i) :=
    add_nonneg (add_nonneg (mul_nonneg (by positivity)
      (maxParam_nonneg fun i ↦ mul_nonneg (hω_nn i) (hL_nn i))) (maxParam_nonneg hL_nn))
      (mul_nonneg (by positivity) (maxParam_nonneg fun i ↦ mul_nonneg (hL_nn i) (hω_nn i)))
  have hσ_meas : Measurable (dianaWeightedSigma ω f xStar) := by
    rw [dianaWeightedSigma_def]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦
      (((measurable_pi_apply i).sub measurable_const).norm.pow_const 2).const_mul (ω i)).const_mul
      (n : ℝ)⁻¹
  have hconv' := diana_lyapunov_convergence hQ hC_meas hQ_meas hconv hsmooth hf_sc hxStar
    hM_pos hγ0 (mul_nonneg hα0.le (maxParam_nonneg fun i ↦ mul_nonneg (hL_nn i) (hω_nn i)))
    (by linarith [mul_inv_le_one_of_nonneg hden_nn hγ])
    hσ_meas (dianaWeightedSigma_nonneg hω_nn f xStar) (fun _ ↦ le_rfl) (fun x h ↦ by
      simpa only [dianaWeightedSigma_apply, mul_assoc] using
        integrable_and_integral_weighted_update hC hQ hQ_meas hconv hsmooth hω_nn
          (fun i ↦ by rw [mul_comm]; exact le_maxParam (fun j ↦ L j * ω j) i) hα0.le hα h x xStar)
    s₀ k
  refine ⟨fun m ↦ by simpa only [dianaWeightedLyapunov_apply] using hconv'.1 m, ?_⟩
  have hbd := hconv'.2
  rw [show (2 / (n : ℝ)) / M = 2 / ((n : ℝ) * M) by field_simp [hn.ne', hM_pos.ne']] at hbd
  simpa only [dianaWeightedLyapunov_apply] using hbd

/-- **Theorem 3 (`\label{thm:diana_shift}`, unweighted form)**: convergence of generalized DIANA
with $V_{\mathrm{unw}}^k = \|x^k - x^\star\|^2 + M \gamma^2 \frac{1}{n}\sum_i
\|h_i^k - \nabla f_i(x^\star)\|^2$, matching the printed $\gamma$ bound
$(\frac{2}{n}\max_i(\omega_i L_i) + (1 + \alpha M) L_{\max})^{-1}$ and rate
$\max(1 - \gamma\mu, 1 - \alpha + 2\max_i\omega_i / (n M))$. -/
theorem dianaUnweighted_convergence
    (hC : ∀ i, IsContractiveCompressor (C i) (νC i) (δ i))
    (hQ : ∀ i, IsUnbiasedCompressor (Q i) (νQ i) (ω i))
    (hC_meas : ∀ i, Measurable (Function.uncurry (C i)))
    (hQ_meas : ∀ i, Measurable (Function.uncurry (Q i)))
    (hconv : ∀ i, ConvexOn ℝ univ (f i)) (hsmooth : ∀ i, IsLSmooth (L i) (f i))
    (hf_sc : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    {xStar : H} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    {α γ M : ℝ} (hα0 : 0 < α) (hα : ∀ i, α ≤ (1 + ω i * (1 - δ i))⁻¹)
    (hM : 2 * maxParam ω / ((n : ℝ) * α) < M) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ (2 / (n : ℝ) * maxParam (fun i ↦ ω i * L i) + (1 + α * M) * maxParam L)⁻¹)
    (s₀ : H × (Fin n → H)) (k : ℕ) :
    (∀ m : ℕ, Integrable
        (fun ω' ↦ dianaUnweightedLyapunov f xStar M γ (dianaTraj Q C f γ α s₀ m ω'))
        (Measure.infinitePi fun _ ↦ Measure.pi fun i ↦ (νC i).prod (νQ i))) ∧
      ∫ ω', dianaUnweightedLyapunov f xStar M γ (dianaTraj Q C f γ α s₀ k ω')
          ∂(Measure.infinitePi fun _ ↦ Measure.pi fun i ↦ (νC i).prod (νQ i)) ≤
        (max (1 - γ * μ) (1 - α + 2 * maxParam ω / ((n : ℝ) * M))) ^ k *
          dianaUnweightedLyapunov f xStar M γ s₀ := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hω_nn : ∀ i, 0 ≤ ω i := fun i ↦ (hQ i).nonneg
  have hL_nn : ∀ i, 0 ≤ L i := fun i ↦ (hsmooth i).nonneg
  have hM_pos : 0 < M := lt_of_le_of_lt (div_nonneg (mul_nonneg (by norm_num)
    (maxParam_nonneg hω_nn)) (by positivity)) hM
  have hden_nn : 0 ≤ 2 / (n : ℝ) * maxParam (fun i ↦ ω i * L i) + (1 + α * M) * maxParam L :=
    add_nonneg (mul_nonneg (by positivity) (maxParam_nonneg fun i ↦ mul_nonneg (hω_nn i) (hL_nn i)))
      (mul_nonneg (by positivity) (maxParam_nonneg hL_nn))
  have hσ_meas : Measurable (dianaUnweightedSigma f xStar) := by
    rw [dianaUnweightedSigma_def]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦
      ((measurable_pi_apply i).sub measurable_const).norm.pow_const 2).const_mul (n : ℝ)⁻¹
  have hσ_dom : ∀ h, 2 / (n : ℝ) * dianaWeightedSigma ω f xStar h ≤
      (2 * maxParam ω / (n : ℝ)) * dianaUnweightedSigma f xStar h := fun h ↦ by
    simp only [dianaWeightedSigma_apply, dianaUnweightedSigma_apply]
    have hsum_le : ∑ i : Fin n, ω i * ‖h i - gradient (f i) xStar‖ ^ 2 ≤
        maxParam ω * ∑ i : Fin n, ‖h i - gradient (f i) xStar‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (le_maxParam ω i) (sq_nonneg _)
    calc 2 / (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ω i * ‖h i - gradient (f i) xStar‖ ^ 2)
        ≤ 2 / (n : ℝ) * ((n : ℝ)⁻¹ *
            (maxParam ω * ∑ i : Fin n, ‖h i - gradient (f i) xStar‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn.le))
            (by positivity)
      _ = 2 * maxParam ω / (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖h i - gradient (f i) xStar‖ ^ 2) :=
          by ring
  have hconv' := diana_lyapunov_convergence hQ hC_meas hQ_meas hconv hsmooth hf_sc hxStar
    hM_pos hγ0 (mul_nonneg hα0.le (maxParam_nonneg hL_nn))
    (by linarith [mul_inv_le_one_of_nonneg hden_nn hγ])
    hσ_meas (dianaUnweightedSigma_nonneg f xStar) hσ_dom (fun x h ↦ by
      simpa only [dianaUnweightedSigma_apply, one_mul, mul_assoc] using
        integrable_and_integral_weighted_update hC hQ hQ_meas hconv hsmooth (fun _ ↦ zero_le_one)
          (fun i ↦ by simpa only [one_mul] using le_maxParam L i) hα0.le hα h x xStar) s₀ k
  refine ⟨fun m ↦ by simpa only [dianaUnweightedLyapunov_apply] using hconv'.1 m, ?_⟩
  have hbd := hconv'.2
  rw [show (2 * maxParam ω / (n : ℝ)) / M = 2 * maxParam ω / ((n : ℝ) * M) by
    field_simp [hn.ne', hM_pos.ne']] at hbd
  simpa only [dianaUnweightedLyapunov_apply] using hbd

/-- Homogeneous-variance specialization (`ω_i ≡ ω₀`) of `dianaUnweighted_convergence`, giving the
printed rate $\max(1 - \gamma\mu, 1 - \alpha + 2\omega_0 / (nM))$ (`arxiv.tex:449`). -/
theorem dianaUnweighted_convergence_homogeneous {ω₀ : ℝ}
    (hC : ∀ i, IsContractiveCompressor (C i) (νC i) (δ i))
    (hQ : ∀ i, IsUnbiasedCompressor (Q i) (νQ i) ω₀)
    (hC_meas : ∀ i, Measurable (Function.uncurry (C i)))
    (hQ_meas : ∀ i, Measurable (Function.uncurry (Q i)))
    (hconv : ∀ i, ConvexOn ℝ univ (f i)) (hsmooth : ∀ i, IsLSmooth (L i) (f i))
    (hf_sc : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    {xStar : H} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    {α γ M : ℝ} (hα0 : 0 < α) (hα : ∀ i, α ≤ (1 + ω₀ * (1 - δ i))⁻¹)
    (hM : 2 * ω₀ / ((n : ℝ) * α) < M) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ (2 / (n : ℝ) * maxParam (fun i ↦ ω₀ * L i) + (1 + α * M) * maxParam L)⁻¹)
    (s₀ : H × (Fin n → H)) (k : ℕ) :
    (∀ m : ℕ, Integrable
        (fun ω' ↦ dianaUnweightedLyapunov f xStar M γ (dianaTraj Q C f γ α s₀ m ω'))
        (Measure.infinitePi fun _ ↦ Measure.pi fun i ↦ (νC i).prod (νQ i))) ∧
      ∫ ω', dianaUnweightedLyapunov f xStar M γ (dianaTraj Q C f γ α s₀ k ω')
          ∂(Measure.infinitePi fun _ ↦ Measure.pi fun i ↦ (νC i).prod (νQ i)) ≤
        (max (1 - γ * μ) (1 - α + 2 * ω₀ / ((n : ℝ) * M))) ^ k *
          dianaUnweightedLyapunov f xStar M γ s₀ := by
  have hmax : maxParam (fun _ : Fin n ↦ ω₀) = ω₀ :=
    le_antisymm (maxParam_le_iff.mpr fun _ ↦ le_rfl) (le_maxParam (fun _ : Fin n ↦ ω₀) 0)
  have hconv' := dianaUnweighted_convergence hC hQ hC_meas hQ_meas hconv hsmooth hf_sc hxStar
    hα0 hα (by rwa [hmax]) hγ0 hγ s₀ k
  rwa [hmax] at hconv'

end Convergence

end TheoremThree

end Papers.arxiv_2206_10452
