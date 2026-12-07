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

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Optimization.Compression.Contractive
public import PaperLib.Optimization.Compression.TopK
public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Calculus.Gradient

/-!
# Shifted Compression Framework: Operators and Basic Facts

Core compression operator definitions and properties (`IsShiftedCompressor`, `shiftOperator`,
`scaledCompressor`, `iterateShiftedCompressor`, `inducedCompressor`) together
with strong convexity, $L$-smoothness (`IsLSmooth`), Bregman divergence calculus, and Appendix A
basic inequalities from Shulgin and Richtárik, *Shifted Compression Framework: Generalizations and
Improvements* (`arXiv:2206.10452v1`), proved under standard Lean axioms.

## Main declarations

- **Shifted, scaled, iterate, induced, and Bernoulli compressors**:
  `Papers.arxiv_2206_10452.isDetContractiveCompressor_topK`,
  `Papers.arxiv_2206_10452.isContractiveCompressor_bernoulliCompressor`,
  `Papers.arxiv_2206_10452.IsShiftedCompressor`,
  `Papers.arxiv_2206_10452.isShiftedCompressor_zero_iff`,
  `Papers.arxiv_2206_10452.shiftOperator`,
  `Papers.arxiv_2206_10452.IsShiftedCompressor.shift`,
  `Papers.arxiv_2206_10452.exists_unbiased_eq_shiftOperator_iff`,
  `Papers.arxiv_2206_10452.shiftedGradEst`,
  `Papers.arxiv_2206_10452.structuredShift`,
  `Papers.arxiv_2206_10452.scaledCompressor`,
  `Papers.arxiv_2206_10452.isUnbiasedCompressor_scaledCompressor`,
  `Papers.arxiv_2206_10452.iterateShiftedCompressor`,
  `Papers.arxiv_2206_10452.isShiftedCompressor_iterateShiftedCompressor`,
  `Papers.arxiv_2206_10452.inducedCompressor`,
  `Papers.arxiv_2206_10452.isUnbiasedCompressor_inducedCompressor`.
- **Smoothness, strong convexity, and Bregman divergence inequalities**:
  `Papers.arxiv_2206_10452.IsLSmooth`,
  `Papers.arxiv_2206_10452.isLSmooth_iff_hasLipschitzGrad_of_convexOn`,
  `Papers.arxiv_2206_10452.isStronglyConvex_iff_tangent_le`,
  `Papers.arxiv_2206_10452.bregman_strongConvex_ineq`,
  `Papers.arxiv_2206_10452.bregman_smooth_ineq`,
  `Papers.arxiv_2206_10452.norm_add_sq_le_two_mul`,
  `Papers.arxiv_2206_10452.two_mul_inner_eq_norm_sq`,
  `Papers.arxiv_2206_10452.integral_norm_sub_sq_eq_variance_add`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2206.10452v1`):
- Definition 1 & Top-K (`arxiv.tex:173-178`):
  `Optimization.IsContractiveCompressor`, `isDetContractiveCompressor_topK`.
- Definition 2 & Rand-K: `Optimization.IsUnbiasedCompressor`,
  `Optimization.IsUnbiasedCompressor.integral_norm_sq_le`,
  `Optimization.isUnbiasedCompressor_randK`.
- Definition 3: `IsShiftedCompressor`,
  `isShiftedCompressor_zero_iff`.
- Lemma 1: `shiftOperator`, `IsShiftedCompressor.shift`,
  `exists_unbiased_eq_shiftOperator_iff`.
- Equations `\label{eq:shifted_gradient}` & `\label{eq:structured_shift}`:
  `shiftedGradEst`, `structuredShift`.
- Table 2 footnote (`arxiv.tex:388`): `Optimization.bernoulliSparsifier`,
  `isContractiveCompressor_bernoulliCompressor`.
- Assumptions 1 & 2 (`arxiv.tex:328-341`): `StrongConvexOn`, `IsLSmooth`,
  `isLSmooth_iff_hasLipschitzGrad_of_convexOn`, `isStronglyConvex_iff_tangent_le`.
- Appendix A Basic Facts (`\label{eq:conv_bregman}`–`\label{eq:variance_decomposition}`):
  `bregman_strongConvex_ineq`, `bregman_smooth_ineq`, `norm_add_sq_le_two_mul`,
  `two_mul_inner_eq_norm_sq`, `integral_norm_sub_sq_eq_variance_add`.
- Lemma 2 & `arxiv.tex:730-756`:
  `scaledCompressor`, `isUnbiasedCompressor_scaledCompressor`, `iterateShiftedCompressor`,
  `isShiftedCompressor_iterateShiftedCompressor`.
- Definition 4 & Lemma 3:
  `inducedCompressor`, `isUnbiasedCompressor_inducedCompressor`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for downstream theorem notes.
-/

public section

open MeasureTheory ProbabilityTheory Optimization Set
open PaperLib.Optimization.FirstOrder (hasGradientAt_iff_hasFDerivAt_innerSL
  strongConvexOn_iff_tangent_le_of_hasGradientAt)
open scoped BigOperators ENNReal InnerProductSpace NNReal unitInterval

namespace Papers.arxiv_2206_10452

/-! ### Standard, Top-K, Bernoulli, and Shifted Compression Operators -/

section Compressors

variable {Ξ H : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Top-$K$ greedy coordinate sparsification (`arxiv.tex:173-178`) belongs to the deterministic
contractive compressor class with parameter $\delta = K / d$ for $1 \le K \le d$. -/
theorem isDetContractiveCompressor_topK {d K : ℕ} (hK_pos : 1 ≤ K) (hK : K ≤ d) :
    IsDetContractiveCompressor (topKApply (Fin d) K) ((K : ℝ) / (d : ℝ)) := by
  rw [isDetContractiveCompressor_iff]
  intro u
  have hd : 1 ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_fin]
    exact hK_pos.trans hK
  have hKd : K ≤ Fintype.card (Fin d) := by rwa [Fintype.card_fin]
  simpa [Fintype.card_fin] using norm_topKApply_sub_sq_le_div hd hKd u

/-- Under `bernoulliMeasure true false p` for $p \in [0, 1]$, `Optimization.bernoulliSparsifier`
is a contractive compressor with parameter $p$:
$\mathbb{E}[\|\mathcal{B}_p(x) - x\|^2] = (1 - p)\|x\|^2$. -/
theorem isContractiveCompressor_bernoulliCompressor {E : Type*} [NormedAddCommGroup E] (p : I) :
    IsContractiveCompressor (bernoulliSparsifier (H := E)) (bernoulliMeasure true false p)
      (p : ℝ) := by
  rw [isContractiveCompressor_iff]
  refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
  · refine MemLp.of_bound (stronglyMeasurable_bernoulliSparsifier u).aestronglyMeasurable ‖u‖
      (Filter.Eventually.of_forall fun b ↦ ?_)
    cases b <;> simp [bernoulliSparsifier_def, norm_nonneg]
  · rw [integral_bernoulliMeasure]
    simp [bernoulliSparsifier_def, smul_eq_mul]

/-- Shifted unbiased compression operator $\mathcal{Q}_h \in \mathbb{U}(\omega; h)$
(Definition 3): $\mathcal{Q}_h(\cdot, x) \in L^2(\mu)$,
$\mathbb{E}[\mathcal{Q}_h(x)] = x$, and $\mathbb{E}[\|\mathcal{Q}_h(x) - x\|^2] \le
\omega \|x - h\|^2$ for all $x \in H$. -/
def IsShiftedCompressor (Q : Ξ → H → H) (μ : Measure Ξ) (ω : ℝ) (h : H) : Prop :=
  (∀ x : H, MemLp (fun ξ ↦ Q ξ x) 2 μ) ∧
    (∀ x : H, ∫ ξ, Q ξ x ∂μ = x) ∧
    (∀ x : H, ∫ ξ, ‖Q ξ x - x‖ ^ 2 ∂μ ≤ ω * ‖x - h‖ ^ 2)

theorem isShiftedCompressor_def (Q : Ξ → H → H) (μ : Measure Ξ) (ω : ℝ) (h : H) :
    IsShiftedCompressor Q μ ω h =
      ((∀ x : H, MemLp (fun ξ ↦ Q ξ x) 2 μ) ∧
        (∀ x : H, ∫ ξ, Q ξ x ∂μ = x) ∧
        (∀ x : H, ∫ ξ, ‖Q ξ x - x‖ ^ 2 ∂μ ≤ ω * ‖x - h‖ ^ 2)) := by rfl

@[simp, grind =]
theorem isShiftedCompressor_iff {Q : Ξ → H → H} {μ : Measure Ξ} {ω : ℝ} {h : H} :
    IsShiftedCompressor Q μ ω h ↔
      (∀ x : H, MemLp (fun ξ ↦ Q ξ x) 2 μ) ∧
        (∀ x : H, ∫ ξ, Q ξ x ∂μ = x) ∧
        (∀ x : H, ∫ ξ, ‖Q ξ x - x‖ ^ 2 ∂μ ≤ ω * ‖x - h‖ ^ 2) := by rfl

theorem IsShiftedCompressor.memLp_apply {Q : Ξ → H → H} {μ : Measure Ξ} {ω : ℝ} {h : H}
    (hQ : IsShiftedCompressor Q μ ω h) (x : H) : MemLp (fun ξ ↦ Q ξ x) 2 μ := hQ.1 x

theorem IsShiftedCompressor.integrable {Q : Ξ → H → H} {μ : Measure Ξ} [IsFiniteMeasure μ]
    {ω : ℝ} {h : H} (hQ : IsShiftedCompressor Q μ ω h) (x : H) :
    Integrable (fun ξ ↦ Q ξ x) μ :=
  (hQ.memLp_apply x).integrable one_le_two

theorem IsShiftedCompressor.integral_eq {Q : Ξ → H → H} {μ : Measure Ξ} {ω : ℝ} {h : H}
    (hQ : IsShiftedCompressor Q μ ω h) (x : H) : ∫ ξ, Q ξ x ∂μ = x := hQ.2.1 x

theorem IsShiftedCompressor.integral_norm_sub_sq_le {Q : Ξ → H → H} {μ : Measure Ξ}
    {ω : ℝ} {h : H} (hQ : IsShiftedCompressor Q μ ω h) (x : H) :
    ∫ ξ, ‖Q ξ x - x‖ ^ 2 ∂μ ≤ ω * ‖x - h‖ ^ 2 := hQ.2.2 x

theorem IsShiftedCompressor.nonneg [Nontrivial H] {Q : Ξ → H → H} {μ : Measure Ξ}
    {ω : ℝ} {h : H} (hQ : IsShiftedCompressor Q μ ω h) : 0 ≤ ω := by
  obtain ⟨u, hu⟩ := exists_ne h
  have hpos : 0 < ‖u - h‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hu))
  have h0 : 0 ≤ ω * ‖u - h‖ ^ 2 :=
    (integral_nonneg fun _ ↦ sq_nonneg _).trans (hQ.integral_norm_sub_sq_le u)
  exact nonneg_of_mul_nonneg_left h0 hpos

/-- Equivalence $\mathbb{U}(\omega; 0) \leftrightarrow \mathbb{U}(\omega)$ noted in Definition 3. -/
@[grind =]
theorem isShiftedCompressor_zero_iff {Q : Ξ → H → H} {μ : Measure Ξ} {ω : ℝ} :
    IsShiftedCompressor Q μ ω 0 ↔ IsUnbiasedCompressor Q μ ω := by
  simp [isShiftedCompressor_iff, isUnbiasedCompressor_iff]

/-- Shifting a randomized operator $Q_h$ by a vector $v$: $\mathcal{Q}(x) = v + Q_h(x - v)$. -/
def shiftOperator {Ξ₀ E : Type*} [AddGroup E] (Q : Ξ₀ → E → E) (v : E) (ξ : Ξ₀) (x : E) : E :=
  v + Q ξ (x - v)

theorem shiftOperator_def {Ξ₀ E : Type*} [AddGroup E] (Q : Ξ₀ → E → E) (v : E) (ξ : Ξ₀) (x : E) :
    shiftOperator Q v ξ x = v + Q ξ (x - v) := by rfl

@[simp, grind =]
theorem shiftOperator_apply {Ξ₀ E : Type*} [AddGroup E] (Q : Ξ₀ → E → E) (v : E) (ξ : Ξ₀)
    (x : E) :
    shiftOperator Q v ξ x = v + Q ξ (x - v) := by rfl

/-- **Lemma 1**: if $\mathcal{Q}_h \in \mathbb{U}(\omega; h)$ and
$v \in H$, then $\mathcal{Q}(x) = v + \mathcal{Q}_h(x - v)$ satisfies
$\mathcal{Q} \in \mathbb{U}(\omega; h + v)$. -/
theorem IsShiftedCompressor.shift [CompleteSpace H] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {Q : Ξ → H → H} {ω : ℝ} {h : H} (hQ : IsShiftedCompressor Q μ ω h) (v : H) :
    IsShiftedCompressor (shiftOperator Q v) μ ω (h + v) := by
  rw [isShiftedCompressor_iff]
  refine ⟨fun x ↦ (memLp_const v).add (hQ.memLp_apply (x - v)), fun x ↦ ?_, fun x ↦ ?_⟩
  · change ∫ ξ, (v + Q ξ (x - v)) ∂μ = x
    rw [integral_add (integrable_const v) (hQ.integrable (x - v)), integral_const,
      probReal_univ, one_smul, hQ.integral_eq (x - v), add_sub_cancel]
  · have hsub : ∀ ξ, shiftOperator Q v ξ x - x = Q ξ (x - v) - (x - v) := fun ξ ↦ by
      simp only [shiftOperator_apply]
      abel
    have hrhs : x - (h + v) = (x - v) - h := by abel
    simp_rw [hsub, hrhs]
    exact hQ.integral_norm_sub_sq_le (x - v)

/-- Converse characterization (`arxiv.tex:220`): every shifted compressor in
$\mathbb{U}(\omega; h)$ arises as `shiftOperator Q₀ h` for some unbiased compressor
$Q_0 \in \mathbb{U}(\omega)$. -/
theorem exists_unbiased_eq_shiftOperator_iff [CompleteSpace H] {μ : Measure Ξ}
    [IsProbabilityMeasure μ] {Q : Ξ → H → H} {ω : ℝ} {h : H} :
    IsShiftedCompressor Q μ ω h ↔
      ∃ Q₀ : Ξ → H → H, IsUnbiasedCompressor Q₀ μ ω ∧ Q = shiftOperator Q₀ h := by
  constructor
  · intro hQ
    refine ⟨shiftOperator Q (-h), ?_, ?_⟩
    · have hsh := hQ.shift (-h)
      rwa [add_neg_cancel, isShiftedCompressor_zero_iff] at hsh
    · ext ξ x
      simp only [shiftOperator_apply, sub_neg_eq_add, sub_add_cancel]
      abel
  · rintro ⟨Q₀, hQ₀, rfl⟩
    have h0 : IsShiftedCompressor Q₀ μ ω 0 := isShiftedCompressor_zero_iff.mpr hQ₀
    simpa only [zero_add] using h0.shift h

/-- Shifted compressed gradient estimator $g_h(x) = h + \mathcal{Q}(\nabla f(x) - h)$. -/
def shiftedGradEst {Ξ₀ E : Type*} [AddGroup E] (Q : Ξ₀ → E → E) (gradF : E → E) (h : E)
    (ξ : Ξ₀) (x : E) : E :=
  h + Q ξ (gradF x - h)

theorem shiftedGradEst_def {Ξ₀ E : Type*} [AddGroup E] (Q : Ξ₀ → E → E) (gradF : E → E) (h : E)
    (ξ : Ξ₀) (x : E) :
    shiftedGradEst Q gradF h ξ x = h + Q ξ (gradF x - h) := by rfl

@[simp, grind =]
theorem shiftedGradEst_apply {Ξ₀ E : Type*} [AddGroup E] (Q : Ξ₀ → E → E) (gradF : E → E) (h : E)
    (ξ : Ξ₀) (x : E) :
    shiftedGradEst Q gradF h ξ x = h + Q ξ (gradF x - h) := by rfl

/-- Structured shift $h = s + \mathcal{C}(\nabla f(x) - s)$ incorporating a possibly biased
compressor $\mathcal{C}$. -/
def structuredShift {Ξ₀ E : Type*} [AddGroup E] (C : Ξ₀ → E → E) (gradF : E → E) (s : E)
    (ξ : Ξ₀) (x : E) : E :=
  s + C ξ (gradF x - s)

theorem structuredShift_def {Ξ₀ E : Type*} [AddGroup E] (C : Ξ₀ → E → E) (gradF : E → E) (s : E)
    (ξ : Ξ₀) (x : E) :
    structuredShift C gradF s ξ x = s + C ξ (gradF x - s) := by rfl

@[simp, grind =]
theorem structuredShift_apply {Ξ₀ E : Type*} [AddGroup E] (C : Ξ₀ → E → E) (gradF : E → E)
    (s : E) (ξ : Ξ₀) (x : E) :
    structuredShift C gradF s ξ x = s + C ξ (gradF x - s) := by rfl

/-- Scaled compression operator $\hat{\mathcal{Q}}(z) = -t \cdot \mathcal{Q}(-t^{-1} z)$. -/
noncomputable def scaledCompressor {Ξ₀ E : Type*} [AddCommGroup E] [Module ℝ E]
    (Q : Ξ₀ → E → E) (t : ℝ) (ξ : Ξ₀) (z : E) : E :=
  (-t) • Q ξ ((-t⁻¹) • z)

theorem scaledCompressor_def {Ξ₀ E : Type*} [AddCommGroup E] [Module ℝ E]
    (Q : Ξ₀ → E → E) (t : ℝ) (ξ : Ξ₀) (z : E) :
    scaledCompressor Q t ξ z = (-t) • Q ξ ((-t⁻¹) • z) := by rfl

@[simp, grind =]
theorem scaledCompressor_apply {Ξ₀ E : Type*} [AddCommGroup E] [Module ℝ E]
    (Q : Ξ₀ → E → E) (t : ℝ) (ξ : Ξ₀) (z : E) :
    scaledCompressor Q t ξ z = (-t) • Q ξ ((-t⁻¹) • z) := by rfl

/-- **Lemma 2**: if $\mathcal{Q} \in \mathbb{U}(\omega)$ and
$t \neq 0$, then $\hat{\mathcal{Q}}(z) = -t \cdot \mathcal{Q}(-z / t)$ satisfies
$\hat{\mathcal{Q}} \in \mathbb{U}(\omega)$. -/
theorem isUnbiasedCompressor_scaledCompressor {μ : Measure Ξ}
    {Q : Ξ → H → H} {ω t : ℝ} (hQ : IsUnbiasedCompressor Q μ ω) (ht : t ≠ 0) :
    IsUnbiasedCompressor (scaledCompressor Q t) μ ω := by
  rw [isUnbiasedCompressor_iff]
  refine ⟨fun z ↦ (hQ.memLp_apply ((-t⁻¹) • z)).const_smul (-t), fun z ↦ ?_, fun z ↦ ?_⟩
  · change ∫ ξ, (-t) • Q ξ ((-t⁻¹) • z) ∂μ = z
    rw [integral_smul, hQ.integral_eq ((-t⁻¹) • z), smul_smul]
    have hmul : (-t) * (-t⁻¹) = 1 := by field_simp [ht]
    rw [hmul, one_smul]
  · have hsub : ∀ ξ, ‖scaledCompressor Q t ξ z - z‖ ^ 2 =
        t ^ 2 * ‖Q ξ ((-t⁻¹) • z) - (-t⁻¹) • z‖ ^ 2 := fun ξ ↦ by
      have hz : z = (-t) • ((-t⁻¹) • z) := by
        rw [smul_smul]
        have hmul : (-t) * (-t⁻¹) = 1 := by field_simp [ht]
        rw [hmul, one_smul]
      have herr : scaledCompressor Q t ξ z - z =
          (-t) • (Q ξ ((-t⁻¹) • z) - (-t⁻¹) • z) := by
        calc scaledCompressor Q t ξ z - z
            = (-t) • Q ξ ((-t⁻¹) • z) - (-t) • ((-t⁻¹) • z) := by
                rw [scaledCompressor_apply]; nth_rw 2 [hz]
          _ = (-t) • (Q ξ ((-t⁻¹) • z) - (-t⁻¹) • z) := (smul_sub (-t) _ _).symm
      rw [herr, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
    simp_rw [hsub]
    rw [integral_const_mul]
    calc t ^ 2 * ∫ ξ, ‖Q ξ ((-t⁻¹) • z) - (-t⁻¹) • z‖ ^ 2 ∂μ
        ≤ t ^ 2 * (ω * ‖(-t⁻¹) • z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hQ.integral_norm_sub_sq_le ((-t⁻¹) • z)) (sq_nonneg t)
      _ = ω * ‖z‖ ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq, inv_pow]
          field_simp [ht]

/-- Iterate-compressing shifted operator $\tilde{\mathcal{Q}}(z) = \gamma^{-1}(x - \mathcal{Q}(x -
\gamma z))$ from Section 3.4 (`arxiv.tex:511-516` and `arxiv.tex:730-756`). -/
noncomputable def iterateShiftedCompressor {Ξ₀ E : Type*} [AddCommGroup E] [Module ℝ E]
    (Q : Ξ₀ → E → E) (x : E) (γ : ℝ) (ξ : Ξ₀) (z : E) : E :=
  γ⁻¹ • (x - Q ξ (x - γ • z))

theorem iterateShiftedCompressor_def {Ξ₀ E : Type*} [AddCommGroup E] [Module ℝ E]
    (Q : Ξ₀ → E → E) (x : E) (γ : ℝ) (ξ : Ξ₀) (z : E) :
    iterateShiftedCompressor Q x γ ξ z = γ⁻¹ • (x - Q ξ (x - γ • z)) := by rfl

@[simp, grind =]
theorem iterateShiftedCompressor_apply {Ξ₀ E : Type*} [AddCommGroup E] [Module ℝ E]
    (Q : Ξ₀ → E → E) (x : E) (γ : ℝ) (ξ : Ξ₀) (z : E) :
    iterateShiftedCompressor Q x γ ξ z = γ⁻¹ • (x - Q ξ (x - γ • z)) := by rfl

/-- `iterateShiftedCompressor` coincides with shifting `scaledCompressor Q γ⁻¹` by $\gamma^{-1} x$
whenever $\gamma \neq 0$ (`arxiv.tex:511-515`). -/
theorem iterateShiftedCompressor_eq_shiftOperator {Ξ₀ E : Type*} [AddCommGroup E] [Module ℝ E]
    (Q : Ξ₀ → E → E) (x : E) {γ : ℝ} (hγ : γ ≠ 0) (ξ : Ξ₀) (z : E) :
    iterateShiftedCompressor Q x γ ξ z = shiftOperator (scaledCompressor Q γ⁻¹) (γ⁻¹ • x) ξ z := by
  simp only [iterateShiftedCompressor_apply, shiftOperator_apply, scaledCompressor_apply]
  have harg : (-γ⁻¹⁻¹) • (z - γ⁻¹ • x) = x - γ • z := by
    rw [inv_inv, smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hγ, neg_one_smul, neg_smul]
    abel
  rw [harg, neg_smul, smul_sub]
  abel

/-- If $\mathcal{Q} \in \mathbb{U}(\omega)$ and $\gamma \neq 0$, then
$\tilde{\mathcal{Q}}(z) = \gamma^{-1}(x - \mathcal{Q}(x - \gamma z))$ belongs to
$\mathbb{U}(\omega; \gamma^{-1} x)$ (`arxiv.tex:730-756`). -/
theorem isShiftedCompressor_iterateShiftedCompressor [CompleteSpace H] {μ : Measure Ξ}
    [IsProbabilityMeasure μ] {Q : Ξ → H → H} {ω γ : ℝ} (hQ : IsUnbiasedCompressor Q μ ω) (x : H)
    (hγ : γ ≠ 0) :
    IsShiftedCompressor (iterateShiftedCompressor Q x γ) μ ω (γ⁻¹ • x) := by
  have hscaled : IsUnbiasedCompressor (scaledCompressor Q γ⁻¹) μ ω :=
    isUnbiasedCompressor_scaledCompressor hQ (inv_ne_zero hγ)
  have h0 : IsShiftedCompressor (scaledCompressor Q γ⁻¹) μ ω 0 :=
    isShiftedCompressor_zero_iff.mpr hscaled
  have hsh := h0.shift (γ⁻¹ • x)
  rw [zero_add] at hsh
  have heq : iterateShiftedCompressor Q x γ =
      shiftOperator (scaledCompressor Q γ⁻¹) (γ⁻¹ • x) := by
    ext ξ z
    exact iterateShiftedCompressor_eq_shiftOperator Q x hγ ξ z
  rwa [heq]

/-- **Definition 4**: induced compression operator
$\mathcal{C}_{\mathrm{ind}}(x) = \mathcal{C}(x) + \mathcal{Q}(x - \mathcal{C}(x))$ on the
independent product space $\Xi_C \times \Xi_Q$. -/
def inducedCompressor {ΞC ΞQ E : Type*} [AddGroup E]
    (C : ΞC → E → E) (Q : ΞQ → E → E) (p : ΞC × ΞQ) (x : E) : E :=
  C p.1 x + Q p.2 (x - C p.1 x)

theorem inducedCompressor_def {ΞC ΞQ E : Type*} [AddGroup E]
    (C : ΞC → E → E) (Q : ΞQ → E → E) (p : ΞC × ΞQ) (x : E) :
    inducedCompressor C Q p x = C p.1 x + Q p.2 (x - C p.1 x) := by rfl

@[simp, grind =]
theorem inducedCompressor_apply {ΞC ΞQ E : Type*} [AddGroup E]
    (C : ΞC → E → E) (Q : ΞQ → E → E) (p : ΞC × ΞQ) (x : E) :
    inducedCompressor C Q p x = C p.1 x + Q p.2 (x - C p.1 x) := by rfl

/-- **Lemma 3**: for $\mathcal{C} \in \mathbb{B}(\delta)$ and
independent $\mathcal{Q} \in \mathbb{U}(\omega)$ (jointly strongly measurable on a Borel Hilbert
space), the induced operator $\mathcal{C}_{\mathrm{ind}}$ belongs to
$\mathbb{U}(\omega(1 - \delta))$ on $\mu_C \otimes \mu_Q$. -/
theorem isUnbiasedCompressor_inducedCompressor {ΞC ΞQ : Type*}
    [MeasurableSpace ΞC] [MeasurableSpace ΞQ] [MeasurableSpace H] [BorelSpace H] [CompleteSpace H]
    {C : ΞC → H → H} {Q : ΞQ → H → H} {μC : Measure ΞC} {μQ : Measure ΞQ}
    [IsProbabilityMeasure μC] [IsProbabilityMeasure μQ] {δ ω : ℝ}
    (hC : IsContractiveCompressor C μC δ) (hQ : IsUnbiasedCompressor Q μQ ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q)) (hω : 0 ≤ ω) :
    IsUnbiasedCompressor (inducedCompressor C Q) (μC.prod μQ) (ω * (1 - δ)) := by
  rw [isUnbiasedCompressor_iff]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hc : MemLp (fun p : ΞC × ΞQ ↦ C p.1 x) 2 (μC.prod μQ) :=
      (hC.memLp_apply x).comp_fst μQ
    have hsub : MemLp (fun ξ : ΞC ↦ x - C ξ x) 2 μC := by
      have heq : (fun ξ : ΞC ↦ x - C ξ x) = fun ξ ↦ -(C ξ x - x) := by ext ξ; abel
      rw [heq]
      exact (hC.memLp_sub x).neg
    exact hc.add (hQ.memLp_prod_comp hQ_meas hsub)
  · have hsub : MemLp (fun ξ : ΞC ↦ x - C ξ x) 2 μC := by
      have heq : (fun ξ : ΞC ↦ x - C ξ x) = fun ξ ↦ -(C ξ x - x) := by ext ξ; abel
      rw [heq]
      exact (hC.memLp_sub x).neg
    have hintC : Integrable (fun p : ΞC × ΞQ ↦ C p.1 x) (μC.prod μQ) :=
      ((hC.memLp_apply x).comp_fst μQ).integrable one_le_two
    have hintQ : Integrable (fun p : ΞC × ΞQ ↦ Q p.2 (x - C p.1 x)) (μC.prod μQ) :=
      (hQ.memLp_prod_comp hQ_meas hsub).integrable one_le_two
    change ∫ p : ΞC × ΞQ, (C p.1 x + Q p.2 (x - C p.1 x)) ∂(μC.prod μQ) = x
    rw [integral_add hintC hintQ, integral_fun_fst (fun ξ ↦ C ξ x), probReal_univ, one_smul,
      hQ.integral_prod_comp_eq hQ_meas hsub,
      integral_sub (integrable_const x) (hC.integrable x),
      integral_const, probReal_univ, one_smul, add_sub_cancel]
  · have hsub : MemLp (fun ξ : ΞC ↦ x - C ξ x) 2 μC := by
      have heq : (fun ξ : ΞC ↦ x - C ξ x) = fun ξ ↦ -(C ξ x - x) := by ext ξ; abel
      rw [heq]
      exact (hC.memLp_sub x).neg
    have herr : ∀ p : ΞC × ΞQ,
        inducedCompressor C Q p x - x = Q p.2 (x - C p.1 x) - (x - C p.1 x) := fun p ↦ by
      simp only [inducedCompressor_apply]
      abel
    simp_rw [herr]
    calc ∫ p : ΞC × ΞQ, ‖Q p.2 (x - C p.1 x) - (x - C p.1 x)‖ ^ 2 ∂(μC.prod μQ)
        ≤ ω * ∫ ξ : ΞC, ‖x - C ξ x‖ ^ 2 ∂μC :=
          hQ.integral_prod_norm_comp_sub_sq_le hQ_meas hsub
      _ = ω * ∫ ξ : ΞC, ‖C ξ x - x‖ ^ 2 ∂μC := by
          simp_rw [norm_sub_rev x]
      _ ≤ ω * ((1 - δ) * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hC.integral_norm_sub_sq_le x) hω
      _ = ω * (1 - δ) * ‖x‖ ^ 2 := by ring

end Compressors

/-! ### Assumptions (Strong Convexity & Smoothness) and Appendix A Basic Facts -/

section BasicFacts

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Assumption 2 (`arxiv.tex:336-341`)**: $L$-smoothness of a differentiable function
$f : H \to \mathbb{R}$ on a real Hilbert space, defined via its Riesz gradient `gradient f` by
$f(x) \le f(y) + \langle \nabla f(y), x - y\rangle + \frac{L}{2}\|x - y\|^2$ for all $x, y$. -/
def IsLSmooth (L : ℝ) (f : H → ℝ) : Prop :=
  0 ≤ L ∧ Differentiable ℝ f ∧
    ∀ x y : H, f x ≤ f y + ⟪gradient f y, x - y⟫_ℝ + L / 2 * ‖x - y‖ ^ 2

theorem isLSmooth_def (L : ℝ) (f : H → ℝ) :
    IsLSmooth L f =
      (0 ≤ L ∧ Differentiable ℝ f ∧
        ∀ x y : H, f x ≤ f y + ⟪gradient f y, x - y⟫_ℝ + L / 2 * ‖x - y‖ ^ 2) := by rfl

@[simp, grind =]
theorem isLSmooth_iff {L : ℝ} {f : H → ℝ} :
    IsLSmooth L f ↔
      0 ≤ L ∧ Differentiable ℝ f ∧
        ∀ x y : H, f x ≤ f y + ⟪gradient f y, x - y⟫_ℝ + L / 2 * ‖x - y‖ ^ 2 := by rfl

theorem IsLSmooth.nonneg {L : ℝ} {f : H → ℝ} (hf : IsLSmooth L f) : 0 ≤ L := hf.1

theorem IsLSmooth.differentiable {L : ℝ} {f : H → ℝ} (hf : IsLSmooth L f) :
    Differentiable ℝ f := hf.2.1

theorem IsLSmooth.hasFDerivAt {L : ℝ} {f : H → ℝ} (hf : IsLSmooth L f) (x : H) :
    HasFDerivAt f (innerSL ℝ (gradient f x)) x :=
  hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf.differentiable x).hasGradientAt

theorem IsLSmooth.quad_upper {L : ℝ} {f : H → ℝ} (hf : IsLSmooth L f) (x y : H) :
    f x ≤ f y + ⟪gradient f y, x - y⟫_ℝ + L / 2 * ‖x - y‖ ^ 2 := hf.2.2 x y

theorem IsLSmooth.mono {L L' : ℝ} {f : H → ℝ} (hf : IsLSmooth L f) (hL : L ≤ L') :
    IsLSmooth L' f := by
  refine ⟨hf.nonneg.trans hL, hf.differentiable, fun x y ↦ ?_⟩
  have hmul : L / 2 * ‖x - y‖ ^ 2 ≤ L' / 2 * ‖x - y‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith [hf.quad_upper x y]

/-- Any function satisfying `TauCeti.HasLipschitzGrad L f (gradient f)` satisfies
`IsLSmooth L f`. -/
theorem isLSmooth_of_hasLipschitzGrad {L : ℝ} {f : H → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) : IsLSmooth L f :=
  ⟨hf.nonneg, fun x ↦ (hf.hasFDerivAt x).differentiableAt,
    fun x y ↦ hf.apply_le_add_inner_add_div_norm_sq y x⟩

/-- For convex functions, Assumption 2 (`IsLSmooth L f`) is equivalent to
`TauCeti.HasLipschitzGrad L f (gradient f)` (`L`-Lipschitz gradient). -/
theorem isLSmooth_iff_hasLipschitzGrad_of_convexOn {L : ℝ} {f : H → ℝ}
    (hconv : ConvexOn ℝ univ f) :
    IsLSmooth L f ↔ TauCeti.HasLipschitzGrad L f (gradient f) := by
  refine ⟨fun hf ↦ ?_, isLSmooth_of_hasLipschitzGrad⟩
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨hf.nonneg, hf.hasFDerivAt, fun x y ↦ ?_⟩
  rcases hf.nonneg.eq_or_lt with hL0 | hLpos
  · subst hL0
    have hub : ∀ u v : H, f v ≤ f u + ⟪gradient f u, v - u⟫_ℝ := fun u v ↦ by
      simpa using hf.quad_upper v u
    have hbh := fun (ε : ℝ) (hε : 0 < ε) ↦
      TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound hε hconv hf.hasFDerivAt
        (fun u v ↦ (hub u v).trans (le_add_of_nonneg_right (by positivity))) x y
    have hcs : ∀ ε > 0, ‖gradient f x - gradient f y‖ ^ 2 ≤
        ε * (‖gradient f x - gradient f y‖ * ‖x - y‖) := fun ε hε ↦
      (hbh ε hε).trans (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hε.le)
    by_contra! hne
    simp only [zero_mul] at hne
    by_cases hxy : ‖x - y‖ = 0
    · have hspec := hcs 1 one_pos
      rw [hxy, mul_zero, mul_zero] at hspec
      nlinarith
    · have hxy_pos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy)
      set ε := ‖gradient f x - gradient f y‖ / (2 * ‖x - y‖)
      have hε_pos : 0 < ε := by positivity
      have hspec := hcs ε hε_pos
      have halg : ε * (‖gradient f x - gradient f y‖ * ‖x - y‖) =
          (1 / 2 : ℝ) * ‖gradient f x - gradient f y‖ ^ 2 := by
        dsimp only [ε]
        field_simp [hxy_pos.ne']
      rw [halg] at hspec
      nlinarith
  · have hbh := TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound hLpos hconv hf.hasFDerivAt
      (fun u v ↦ hf.quad_upper v u) x y
    by_cases h0 : ‖gradient f x - gradient f y‖ = 0
    · rw [h0]
      positivity
    · have hpos : 0 < ‖gradient f x - gradient f y‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hcs : ‖gradient f x - gradient f y‖ ^ 2 ≤
          L * (‖gradient f x - gradient f y‖ * ‖x - y‖) :=
        hbh.trans (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hLpos.le)
      nlinarith

/-- Continuity of `gradient f` for a convex $L$-smooth function. -/
theorem IsLSmooth.continuous_gradient {L : ℝ} {f : H → ℝ} (hconv : ConvexOn ℝ univ f)
    (hf : IsLSmooth L f) : Continuous (gradient f) := by
  have hlip := (isLSmooth_iff_hasLipschitzGrad_of_convexOn hconv).mp hf
  have hlw : LipschitzWith (Real.toNNReal L) (gradient f) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.coe_toNNReal L hlip.nonneg, dist_eq_norm, dist_eq_norm]
    exact hlip.lipschitz x y
  exact hlw.continuous

/-- **Assumption 1 (`arxiv.tex:328-334`)**: for a differentiable function $f : H \to \mathbb{R}$,
`StrongConvexOn Set.univ μ f` is equivalent to the first-order paraboloid inequality
$f(x) \ge f(y) + \langle \nabla f(y), x - y\rangle + \frac{\mu}{2}\|x - y\|^2$, and at $\mu = 0$
reduces to `ConvexOn ℝ Set.univ f`. -/
theorem isStronglyConvex_iff_tangent_le {μ : ℝ} {f : H → ℝ} (hf : Differentiable ℝ f) :
    StrongConvexOn univ μ f ↔
      ∀ x y : H, f y + ⟪gradient f y, x - y⟫_ℝ + μ / 2 * ‖x - y‖ ^ 2 ≤ f x := by
  rw [strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun x _ ↦ (hf x).hasGradientAt)]
  simp only [mem_univ, forall_const]
  exact ⟨fun h x y ↦ h y x, fun h x y ↦ h y x⟩

/-- Explicit gradient formula for `bregmanDivergence` of a differentiable function on a Hilbert
space (`arxiv.tex:653-656`): $D_f(x, y) = f(x) - f(y) - \langle \nabla f(y), x - y\rangle$. -/
theorem bregmanDivergence_eq_sub_inner_grad {f : H → ℝ} (hf : Differentiable ℝ f) (x y : H) :
    bregmanDivergence f x y = f x - f y - ⟪gradient f y, x - y⟫_ℝ := by
  have hfd : HasFDerivAt f (innerSL ℝ (gradient f y)) y :=
    hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf y).hasGradientAt
  simpa using hfd.bregmanDivergence_eq x

omit [CompleteSpace H] in
/-- Nonnegativity of the Bregman divergence of a differentiable convex function. -/
theorem bregmanDivergence_nonneg_of_convexOn {f : H → ℝ} (hconv : ConvexOn ℝ univ f)
    (hf : Differentiable ℝ f) (x y : H) :
    0 ≤ bregmanDivergence f x y :=
  (convexOn_univ_iff_bregmanDivergence_nonneg hf).mp hconv x y

/-- **Bregman Divergence and Strong Convexity Inequality**:
if $f$ is differentiable and $\mu$-strongly convex, then
$\langle \nabla f(x) - \nabla f(y), x - y\rangle \ge D_f(x, y) + \frac{\mu}{2}\|x - y\|^2$. -/
theorem bregman_strongConvex_ineq {μ : ℝ} {f : H → ℝ}
    (hf_sc : StrongConvexOn univ μ f) (hf_diff : Differentiable ℝ f) (x y : H) :
    bregmanDivergence f x y + μ / 2 * ‖x - y‖ ^ 2 ≤
      ⟪gradient f x - gradient f y, x - y⟫_ℝ := by
  have htan : f x + ⟪gradient f x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y :=
    hf_sc.add_inner_add_half_le_of_hasFDerivAt
      (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf_diff x).hasGradientAt) y
  rw [norm_sub_rev y x] at htan
  rw [bregmanDivergence_eq_sub_inner_grad hf_diff x y]
  have hin : ⟪gradient f x - gradient f y, x - y⟫_ℝ =
      -⟪gradient f x, y - x⟫_ℝ - ⟪gradient f y, x - y⟫_ℝ := by
    rw [inner_sub_left, show y - x = -(x - y) by abel, inner_neg_right]
    ring
  linarith

/-- **Bregman Divergence and $L$-Smoothness Inequality**:
if $f$ is convex and $L$-smooth, then $\|\nabla f(x) - \nabla f(y)\|^2 \le 2 L D_f(x, y)$. -/
theorem bregman_smooth_ineq {L : ℝ} {f : H → ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : IsLSmooth L f) (x y : H) :
    ‖gradient f x - gradient f y‖ ^ 2 ≤ 2 * L * bregmanDivergence f x y := by
  rcases hsmooth.nonneg.eq_or_lt with hL0 | hLpos
  · have hlip := ((isLSmooth_iff_hasLipschitzGrad_of_convexOn hconv).mp hsmooth).lipschitz x y
    rw [← hL0, zero_mul, norm_le_zero_iff] at hlip
    rw [hlip, norm_zero, ← hL0]
    simp
  · have hle := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hLpos hconv hsmooth.hasFDerivAt
      (fun u v ↦ hsmooth.quad_upper v u) y x
    rw [← bregmanDivergence_eq_sub_inner_grad hsmooth.differentiable x y] at hle
    have h2L : 0 < 2 * L := by positivity
    have hmul := mul_le_mul_of_nonneg_left hle h2L.le
    have halg : (2 * L) * (1 / (2 * L) * ‖gradient f x - gradient f y‖ ^ 2) =
        ‖gradient f x - gradient f y‖ ^ 2 := by
      field_simp [h2L.ne']
    linarith

/-- **Basic Inequality (18)**: $\|a + b\|^2 \le 2\|a\|^2 + 2\|b\|^2$. -/
theorem norm_add_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have htri := norm_add_le a b
  have hsq : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- Subtraction form of Basic Inequality (18): $\|a - b\|^2 \le 2\|a\|^2 + 2\|b\|^2$. -/
theorem norm_sub_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  rw [sub_eq_add_neg]
  simpa only [norm_neg] using norm_add_sq_le_two_mul a (-b)

/-- **Basic Inequality (19)**:
$2\langle a, b\rangle = \|a\|^2 + \|b\|^2 - \|a - b\|^2$. -/
theorem two_mul_inner_eq_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) :
    2 * ⟪a, b⟫_ℝ = ‖a‖ ^ 2 + ‖b‖ ^ 2 - ‖a - b‖ ^ 2 := by
  linarith [norm_sub_sq_real a b]

/-- **Basic Inequality (20)**:
for an $L^2(\mu)$ random vector $X$ on a probability space over a real Hilbert space,
$\mathbb{E}[\|X - a\|^2] = \mathbb{E}[\|X - \mathbb{E} X\|^2] + \|\mathbb{E} X - a\|^2$. -/
theorem integral_norm_sub_sq_eq_variance_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → H} (hX : MemLp X 2 μ) (a : H) :
    ∫ ω, ‖X ω - a‖ ^ 2 ∂μ =
      (∫ ω, ‖X ω - ∫ ω', X ω' ∂μ‖ ^ 2 ∂μ) + ‖(∫ ω, X ω ∂μ) - a‖ ^ 2 := by
  set m : H := ∫ ω, X ω ∂μ
  have hm_sub : MemLp (fun ω ↦ X ω - m) 2 μ := hX.sub (memLp_const m)
  have hint_sub : Integrable (fun ω ↦ X ω - m) μ := hm_sub.integrable one_le_two
  have hint1 : Integrable (fun ω ↦ ‖X ω - m‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hm_sub.aestronglyMeasurable).mp hm_sub
  have hint2 : Integrable (fun ω ↦ 2 * ⟪X ω - m, m - a⟫_ℝ) μ :=
    (hint_sub.inner_const (m - a)).const_mul 2
  have hint3 : Integrable (fun _ : Ω ↦ ‖m - a‖ ^ 2) μ := integrable_const _
  have hexp : ∀ ω, ‖X ω - a‖ ^ 2 =
      (‖X ω - m‖ ^ 2 + 2 * ⟪X ω - m, m - a⟫_ℝ) + ‖m - a‖ ^ 2 := fun ω ↦ by
    have hsplit : X ω - a = (X ω - m) + (m - a) := by abel
    rw [hsplit, norm_add_sq_real]
  have hzero : ∫ ω, (X ω - m) ∂μ = 0 := by
    rw [integral_sub (hX.integrable one_le_two) (integrable_const m),
      integral_const, probReal_univ, one_smul, sub_self]
  have hcross : ∫ ω, 2 * ⟪X ω - m, m - a⟫_ℝ ∂μ = 0 := by
    have hcomm : ∀ ω, ⟪X ω - m, m - a⟫_ℝ = ⟪m - a, X ω - m⟫_ℝ := fun ω ↦ real_inner_comm _ _
    simp_rw [hcomm]
    rw [integral_const_mul, integral_inner hint_sub (m - a), hzero, inner_zero_right, mul_zero]
  simp_rw [hexp]
  have hint12 : Integrable (fun ω ↦ ‖X ω - m‖ ^ 2 + 2 * ⟪X ω - m, m - a⟫_ℝ) μ :=
    hint1.add hint2
  rw [integral_add hint12 hint3, integral_add hint1 hint2,
    hcross, add_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]

end BasicFacts

end Papers.arxiv_2206_10452
