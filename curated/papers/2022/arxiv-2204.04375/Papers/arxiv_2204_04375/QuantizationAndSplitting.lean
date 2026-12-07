module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhijian Li, Jack Xin, "Channel Pruning In
   Quantization-aware Training: An Adaptive Projection-gradient Descent-shrinkage-splitting
   Method", arXiv:2204.04375 (v1), https://arxiv.org/abs/2204.04375. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.GroupSparse
public import PaperLib.Optimization.QuantizedSplitting.Basic
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Quantization Subspaces, Shrinkage, RVSM Splitting, and Group Lasso

This module formalizes Sections 1 and 2 of Zhijian Li and Jack Xin, *"Channel Pruning In
Quantization-aware Training: An Adaptive Projection-gradient Descent-shrinkage-splitting Method"*
(`arXiv:2204.04375v1`), under standard Lean axioms on top of `Mathlib` and `PaperLib`:

- **Signed $m$-bit quantization subspace $\mathcal{Q}$ and BinaryConnect QAT**:
  `Papers.arxiv_2204_04375.quantizedSubspace`,
  `Papers.arxiv_2204_04375.mem_quantizedSubspace_iff`,
  `Papers.arxiv_2204_04375.zero_mem_quantizedSubspace`,
  `Papers.arxiv_2204_04375.smul_mem_quantizedSubspace`,
  `Papers.arxiv_2204_04375.isClosed_quantizedSubspace`,
  `Papers.arxiv_2204_04375.non_subspace_quantizedSubspace`,
  `Papers.arxiv_2204_04375.projQ`,
  `Papers.arxiv_2204_04375.projQ_mem`,
  `Papers.arxiv_2204_04375.norm_sub_projQ_le`,
  `Papers.arxiv_2204_04375.projQ_eq_self`,
  `Papers.arxiv_2204_04375.projQ_idempotent`,
  `Papers.arxiv_2204_04375.norm_projQ_le`,
  `Papers.arxiv_2204_04375.qatObjective`,
  `Papers.arxiv_2204_04375.IsQatMinimizer`,
  `Papers.arxiv_2204_04375.binaryConnectStep`,
  `Papers.arxiv_2204_04375.binaryConnectStep_snd_mem`.
- **Lasso objective, proximal operator, shrinkage, and ISTA**:
  `Papers.arxiv_2204_04375.lassoObjective`,
  `Papers.arxiv_2204_04375.proximalMinSet`,
  `Papers.arxiv_2204_04375.shrinkage`,
  `Papers.arxiv_2204_04375.shrinkage_eq_softThreshold`,
  `Papers.arxiv_2204_04375.mem_proximalMinSet_abs_iff`,
  `Papers.arxiv_2204_04375.vecShrinkage`,
  `Papers.arxiv_2204_04375.vecShrinkage_eq_softThreshold`,
  `Papers.arxiv_2204_04375.mem_proximalMinSet_l1_iff`,
  `Papers.arxiv_2204_04375.vecShrinkage_apply_eq_zero_iff`,
  `Papers.arxiv_2204_04375.norm_vecShrinkage_le`,
  `Papers.arxiv_2204_04375.istaStep`,
  `Papers.arxiv_2204_04375.istaStep_mem_proximalMinSet`.
- **ADMM and Relaxed Variable Splitting Method (RVSM)**:
  `Papers.arxiv_2204_04375.admmAugLagrangian`,
  `Papers.arxiv_2204_04375.rvsmLagrangian`,
  `Papers.arxiv_2204_04375.rvsmStep`,
  `Papers.arxiv_2204_04375.hasGradientAt_rvsmLagrangian_fst`,
  `Papers.arxiv_2204_04375.isMinOn_rvsmLagrangian_snd_iff`.
- **Channel-wise Group Lasso penalty and closed-form proximal operator**:
  `Papers.arxiv_2204_04375.groupLassoPenalty`,
  `Papers.arxiv_2204_04375.groupLassoPenalty_eq_sum`,
  `Papers.arxiv_2204_04375.groupLassoPenalty_nonneg`,
  `Papers.arxiv_2204_04375.groupLassoPenalty_triangle`,
  `Papers.arxiv_2204_04375.groupLassoPenalty_eq_zero_iff`,
  `Papers.arxiv_2204_04375.groupLassoProx`,
  `Papers.arxiv_2204_04375.mem_proximalMinSet_groupLasso_iff`,
  `Papers.arxiv_2204_04375.groupLassoProx_channel_eq_zero_iff`.

## Main declarations

- `Papers.arxiv_2204_04375.quantizedSubspace`, `Papers.arxiv_2204_04375.projQ`,
  `Papers.arxiv_2204_04375.IsQatMinimizer`, `Papers.arxiv_2204_04375.binaryConnectStep`:
  signed $m$-bit quantization cone, Euclidean nearest-point projection, and BinaryConnect QAT.
- `Papers.arxiv_2204_04375.lassoObjective`, `Papers.arxiv_2204_04375.proximalMinSet`,
  `Papers.arxiv_2204_04375.shrinkage`, `Papers.arxiv_2204_04375.vecShrinkage`,
  `Papers.arxiv_2204_04375.istaStep`: Lasso objective, proximal operator, element-wise
  shrinkage, and ISTA iteration.
- `Papers.arxiv_2204_04375.admmAugLagrangian`, `Papers.arxiv_2204_04375.rvsmLagrangian`,
  `Papers.arxiv_2204_04375.rvsmStep`: ADMM augmented Lagrangian, RVSM simplified Lagrangian,
  and RVSM splitting update.
- `Papers.arxiv_2204_04375.groupLassoPenalty`, `Papers.arxiv_2204_04375.groupLassoProx`:
  multi-layer channel-wise Group Lasso regularizer and closed-form block soft-thresholding map.

## Source correspondence

Corresponds to `Template.tex` (`arXiv:2204.04375v1`):
- Section 1 (Introduction, quantization subspace $\mathcal{Q}$ and BinaryConnect QAT):
  `quantizedSubspace`, `mem_quantizedSubspace_iff`, `zero_mem_quantizedSubspace`,
  `smul_mem_quantizedSubspace`, `isClosed_quantizedSubspace`,
  `non_subspace_quantizedSubspace`, `projQ`, `projQ_mem`, `norm_sub_projQ_le`, `projQ_eq_self`,
  `projQ_idempotent`, `norm_projQ_le`, `qatObjective`, `IsQatMinimizer`, `binaryConnectStep`,
  `binaryConnectStep_snd_mem`.
- Section 2 (Related Work, Lasso, ISTA, ADMM, RVSM, and Group Lasso):
  `lassoObjective`, `proximalMinSet`, `shrinkage`, `shrinkage_eq_softThreshold`,
  `mem_proximalMinSet_abs_iff`, `vecShrinkage`, `vecShrinkage_eq_softThreshold`,
  `mem_proximalMinSet_l1_iff`, `vecShrinkage_apply_eq_zero_iff`, `norm_vecShrinkage_le`,
  `istaStep`, `istaStep_mem_proximalMinSet`, `admmAugLagrangian`, `rvsmLagrangian`, `rvsmStep`,
  `hasGradientAt_rvsmLagrangian_fst`, `isMinOn_rvsmLagrangian_snd_iff`, `groupLassoPenalty`,
  `groupLassoPenalty_eq_sum`, `groupLassoPenalty_nonneg`, `groupLassoPenalty_triangle`,
  `groupLassoPenalty_eq_zero_iff`, `groupLassoProx`, `mem_proximalMinSet_groupLasso_iff`,
  `groupLassoProx_channel_eq_zero_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace Papers.arxiv_2204_04375

/-! ### 1. Signed $m$-bit quantization subspace $\mathcal{Q}$ and BinaryConnect QAT -/

section QuantizationSubspace

/-- The $m$-bit scaled quantization subspace $\mathcal{Q} = \mathbb{R} \times
\{0, \pm 1, \dots, \pm 2^{m-1}\}^\iota$ in `EuclideanSpace ℝ ι`. -/
noncomputable def quantizedSubspace (m : ℕ) (ι : Type*) [Fintype ι] :
    Set (EuclideanSpace ℝ ι) :=
  Optimization.quantizedSubspace m ι

/-- Definitional equality for `quantizedSubspace`. -/
lemma quantizedSubspace_def (m : ℕ) (ι : Type*) [Fintype ι] :
    quantizedSubspace m ι = Optimization.quantizedSubspace m ι := rfl

/-- Membership characterization of `quantizedSubspace m ι`: a vector $u \in \mathbb{R}^\iota$
belongs to `quantizedSubspace m ι` if and only if $u = \alpha q$ for some $\alpha \in \mathbb{R}$
and signed $m$-bit integer codeword $q$. -/
@[simp, grind =]
lemma mem_quantizedSubspace_iff {m : ℕ} {ι : Type*} [Fintype ι]
    (u : EuclideanSpace ℝ ι) :
    u ∈ quantizedSubspace m ι ↔
      ∃ (α : ℝ) (q : EuclideanSpace ℝ ι),
        q ∈ Optimization.signedBitCodewords m ι ∧ u = α • q :=
  Optimization.mem_quantizedSubspace_iff u

/-- The origin $0$ belongs to `quantizedSubspace m ι` for every $m \in \mathbb{N}$ and finite
index type $\iota$. -/
theorem zero_mem_quantizedSubspace (m : ℕ) (ι : Type*) [Fintype ι] :
    (0 : EuclideanSpace ℝ ι) ∈ quantizedSubspace m ι :=
  (mem_quantizedSubspace_iff (0 : EuclideanSpace ℝ ι)).mpr
    ⟨0, 0, Optimization.zero_mem_signedBitCodewords m ι, (zero_smul ℝ _).symm⟩

/-- `quantizedSubspace m ι` is closed under real scalar multiplication. -/
theorem smul_mem_quantizedSubspace {m : ℕ} {ι : Type*} [Fintype ι]
    (c : ℝ) {u : EuclideanSpace ℝ ι} (hu : u ∈ quantizedSubspace m ι) :
    c • u ∈ quantizedSubspace m ι := by
  rw [mem_quantizedSubspace_iff] at hu ⊢
  obtain ⟨α, q, hq, rfl⟩ := hu
  exact ⟨c * α, q, hq, (mul_smul c α q).symm⟩

/-- `quantizedSubspace m ι` is topologically closed in `EuclideanSpace ℝ ι`. -/
theorem isClosed_quantizedSubspace (m : ℕ) (ι : Type*) [Fintype ι] :
    IsClosed (quantizedSubspace m ι) :=
  Optimization.isClosed_quantizedSubspace m ι

/-- Non-subspace sharpness: for $m \ge 2$ and $|\iota| \ge 2$, `quantizedSubspace m ι` is not
closed under vector addition. -/
theorem non_subspace_quantizedSubspace {m : ℕ} (hm : 2 ≤ m) {ι : Type*} [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) :
    ∃ u v : EuclideanSpace ℝ ι,
      u ∈ quantizedSubspace m ι ∧ v ∈ quantizedSubspace m ι ∧ u + v ∉ quantizedSubspace m ι :=
  Optimization.exists_add_notMem_quantizedSubspace hm hι

/-- Euclidean nearest-point projection onto `quantizedSubspace m ι`. -/
noncomputable def projQ (m : ℕ) (ι : Type*) [Fintype ι] (w : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  Optimization.projQuantizedSubspace (ι := ι) m w

/-- Definitional equality for `projQ`. -/
lemma projQ_def (m : ℕ) (ι : Type*) [Fintype ι] (w : EuclideanSpace ℝ ι) :
    projQ m ι w = Optimization.projQuantizedSubspace (ι := ι) m w := rfl

/-- The projection `projQ m ι w` always lies in `quantizedSubspace m ι`. -/
theorem projQ_mem (m : ℕ) {ι : Type*} [Fintype ι] (w : EuclideanSpace ℝ ι) :
    projQ m ι w ∈ quantizedSubspace m ι :=
  Optimization.projQuantizedSubspace_mem m w

/-- Nearest-point optimality of `projQ m ι w` over `quantizedSubspace m ι`. -/
theorem norm_sub_projQ_le (m : ℕ) {ι : Type*} [Fintype ι] (w : EuclideanSpace ℝ ι)
    {v : EuclideanSpace ℝ ι} (hv : v ∈ quantizedSubspace m ι) :
    ‖w - projQ m ι w‖ ≤ ‖w - v‖ :=
  Optimization.norm_sub_projQuantizedSubspace_le m w hv

/-- Fixed-point property: `projQ m ι` acts as the identity on `quantizedSubspace m ι`. -/
theorem projQ_eq_self (m : ℕ) {ι : Type*} [Fintype ι] {u : EuclideanSpace ℝ ι}
    (hu : u ∈ quantizedSubspace m ι) :
    projQ m ι u = u :=
  Optimization.projQuantizedSubspace_eq_self m hu

/-- Idempotence of `projQ m ι`. -/
@[simp, grind =]
theorem projQ_idempotent (m : ℕ) {ι : Type*} [Fintype ι] (w : EuclideanSpace ℝ ι) :
    projQ m ι (projQ m ι w) = projQ m ι w :=
  projQ_eq_self m (projQ_mem m w)

/-- Ray-orthogonality of `projQ m ι`:
$\langle w - \mathrm{Proj}_Q(w), \mathrm{Proj}_Q(w) \rangle = 0$. -/
theorem inner_sub_projQ_self (m : ℕ) {ι : Type*} [Fintype ι] (w : EuclideanSpace ℝ ι) :
    ⟪w - projQ m ι w, projQ m ι w⟫_ℝ = 0 := by
  set u := projQ m ι w
  by_cases hu : u = 0
  · simp [hu]
  · have hu_mem : u ∈ quantizedSubspace m ι := projQ_mem m w
    set t : ℝ := ⟪w - u, u⟫_ℝ / ‖u‖ ^ 2
    have ht_mem : (1 + t) • u ∈ quantizedSubspace m ι :=
      smul_mem_quantizedSubspace (1 + t) hu_mem
    have hle : ‖w - u‖ ^ 2 ≤ ‖w - (1 + t) • u‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_sub_projQ_le m w ht_mem)
    have hrew : w - (1 + t) • u = (w - u) - t • u := by
      rw [add_smul, one_smul]
      abel
    rw [hrew, norm_sub_sq_real (w - u) (t • u), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right] at hle
    have hu_norm : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    have hcalc : 2 * (t * ⟪w - u, u⟫_ℝ) - t ^ 2 * ‖u‖ ^ 2 = ⟪w - u, u⟫_ℝ ^ 2 / ‖u‖ ^ 2 := by
      dsimp only [t]
      field_simp
      ring
    have hdiv_le : ⟪w - u, u⟫_ℝ ^ 2 / ‖u‖ ^ 2 ≤ 0 := by linarith
    have hdiv_eq : ⟪w - u, u⟫_ℝ ^ 2 / ‖u‖ ^ 2 = 0 :=
      le_antisymm hdiv_le (div_nonneg (sq_nonneg _) (sq_nonneg _))
    have hsq_eq : ⟪w - u, u⟫_ℝ ^ 2 = 0 := by
      rwa [div_eq_zero_iff, or_iff_left hu_norm] at hdiv_eq
    exact sq_eq_zero_iff.mp hsq_eq

/-- Euclidean norm contraction from the origin: $\|\mathrm{Proj}_Q(w)\|_2 \le \|w\|_2$. -/
theorem norm_projQ_le (m : ℕ) {ι : Type*} [Fintype ι] (w : EuclideanSpace ℝ ι) :
    ‖projQ m ι w‖ ≤ ‖w‖ := by
  set u := projQ m ι w
  rw [← sq_le_sq₀ (norm_nonneg u) (norm_nonneg w)]
  have horth : ⟪w - u, u⟫_ℝ = 0 := inner_sub_projQ_self m w
  have hdecomp : ‖w‖ ^ 2 = ‖w - u‖ ^ 2 + ‖u‖ ^ 2 := by
    conv_lhs => rw [show w = (w - u) + u by abel]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  have hnonneg : 0 ≤ ‖w - u‖ ^ 2 := sq_nonneg _
  linarith

/-- BinaryConnect QAT objective function on `EuclideanSpace ℝ ι`. -/
def qatObjective {ι : Type*} (L : EuclideanSpace ℝ ι → ℝ) : EuclideanSpace ℝ ι → ℝ :=
  L

/-- Definitional equality for `qatObjective`. -/
lemma qatObjective_def {ι : Type*} (L : EuclideanSpace ℝ ι → ℝ) :
    qatObjective L = L := rfl

/-- Constrained QAT optimality predicate: $u$ belongs to `quantizedSubspace m ι` and minimizes $L$
over `quantizedSubspace m ι`. -/
def IsQatMinimizer (m : ℕ) {ι : Type*} [Fintype ι]
    (L : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι) : Prop :=
  u ∈ quantizedSubspace m ι ∧ IsMinOn L (quantizedSubspace m ι) u

/-- Equivalence characterization for `IsQatMinimizer`. -/
lemma isQatMinimizer_iff (m : ℕ) {ι : Type*} [Fintype ι]
    (L : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι) :
    IsQatMinimizer m L u ↔ u ∈ quantizedSubspace m ι ∧ IsMinOn L (quantizedSubspace m ι) u :=
  Iff.rfl

/-- One BinaryConnect QAT update step on $(w, u) \in \mathbb{R}^\iota \times \mathbb{R}^\iota$:
$w' = w - \gamma \nabla L(u)$, $u' = \mathrm{Proj}_Q(w')$. -/
noncomputable def binaryConnectStep (m : ℕ) {ι : Type*} [Fintype ι]
    (gradL : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (γ : ℝ)
    (state : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  let w' := state.1 - γ • gradL state.2
  (w', projQ m ι w')

/-- The quantized iterate produced by `binaryConnectStep` always lies in `quantizedSubspace m ι`. -/
theorem binaryConnectStep_snd_mem (m : ℕ) {ι : Type*} [Fintype ι]
    (gradL : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (γ : ℝ)
    (state : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (binaryConnectStep m gradL γ state).2 ∈ quantizedSubspace m ι :=
  projQ_mem m _

end QuantizationSubspace

/-! ### 2. Lasso objective, proximal operator, shrinkage, and ISTA -/

section LassoAndShrinkage

/-- The $\ell_1$-regularized Lasso objective $\mathcal{L}(w) = l(w) + \lambda \|w\|_1$ on
`EuclideanSpace ℝ ι`. -/
def lassoObjective {ι : Type*} [Fintype ι] (l : EuclideanSpace ℝ ι → ℝ) (lam : ℝ)
    (w : EuclideanSpace ℝ ι) : ℝ :=
  l w + lam * (∑ j : ι, |w j|)

/-- Definitional equality for `lassoObjective`. -/
lemma lassoObjective_def {ι : Type*} [Fintype ι] (l : EuclideanSpace ℝ ι → ℝ) (lam : ℝ)
    (w : EuclideanSpace ℝ ι) :
    lassoObjective l lam w = l w + lam * (∑ j : ι, |w j|) := rfl

/-- The set of global minimizers of the proximal subproblem
$u' \mapsto g(u') + \frac{1}{2} \|u' - x\|^2$ on `Set.univ`. -/
def proximalMinSet {H : Type*} [NormedAddCommGroup H] (g : H → ℝ) (x : H) : Set H :=
  { u | IsMinOn (fun u' ↦ g u' + (1 / 2) * ‖u' - x‖ ^ 2) Set.univ u }

/-- Membership characterization of `proximalMinSet`. -/
@[simp, grind =]
lemma mem_proximalMinSet_iff {H : Type*} [NormedAddCommGroup H] (g : H → ℝ) (x u : H) :
    u ∈ proximalMinSet g x ↔ IsMinOn (fun u' ↦ g u' + (1 / 2) * ‖u' - x‖ ^ 2) Set.univ u :=
  Iff.rfl

/-- Scalar shrinkage operator
$\mathrm{Prox}_\lambda(x) = \mathrm{sgn}(x) \cdot \max(|x| - \lambda, 0)$. -/
noncomputable def shrinkage (lam x : ℝ) : ℝ :=
  Real.sign x * max (|x| - lam) 0

/-- Definitional equality for `shrinkage`. -/
lemma shrinkage_def (lam x : ℝ) :
    shrinkage lam x = Real.sign x * max (|x| - lam) 0 := rfl

/-- For $\lambda \ge 0$, `shrinkage lam x` agrees identically with `Real.softThreshold lam x`. -/
theorem shrinkage_eq_softThreshold {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    shrinkage lam x = Real.softThreshold lam x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hmax : max (x - lam) 0 = 0 := max_eq_right (by linarith)
    rw [shrinkage_def, Real.softThreshold_def, Real.sign_of_neg hx, abs_of_neg hx, hmax]
    ring
  · rw [shrinkage_def, Real.sign_zero, zero_mul, Real.softThreshold_zero_right_of_nonneg hlam]
  · have hmax : max (-x - lam) 0 = 0 := max_eq_right (by linarith)
    rw [shrinkage_def, Real.softThreshold_def, Real.sign_of_pos hx, abs_of_pos hx, hmax,
      sub_zero, one_mul]

/-- Unique proximal minimizer characterization for the scalar $\ell_1$ penalty
$z \mapsto \lambda |z|$ when $\lambda \ge 0$. -/
theorem mem_proximalMinSet_abs_iff {lam : ℝ} (hlam : 0 ≤ lam) (x u : ℝ) :
    u ∈ proximalMinSet (fun z : ℝ ↦ lam * |z|) x ↔ u = shrinkage lam x := by
  rw [mem_proximalMinSet_iff, isMinOn_univ_iff, shrinkage_eq_softThreshold hlam,
    ← Real.proximal_le_forall_iff_eq_softThreshold hlam x u]
  refine forall_congr' fun u' ↦ ?_
  have hsq : ∀ z : ℝ, ‖z - x‖ ^ 2 = (x - z) ^ 2 := fun z ↦ by
    rw [Real.norm_eq_abs, sq_abs, sub_sq_comm]
  simp only [hsq]
  constructor <;> intro h <;> linarith

/-- Element-wise vector shrinkage operator on `EuclideanSpace ℝ ι`. -/
noncomputable def vecShrinkage {ι : Type*} (lam : ℝ) (w : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun j ↦ shrinkage lam (w j))

/-- Definitional equality for `vecShrinkage`. -/
lemma vecShrinkage_def {ι : Type*} (lam : ℝ) (w : EuclideanSpace ℝ ι) :
    vecShrinkage lam w = WithLp.toLp 2 (fun j ↦ shrinkage lam (w j)) := rfl

/-- Coordinate evaluation of `vecShrinkage`. -/
@[simp, grind =]
lemma vecShrinkage_apply {ι : Type*} (lam : ℝ) (w : EuclideanSpace ℝ ι) (j : ι) :
    (vecShrinkage lam w) j = shrinkage lam (w j) := rfl

/-- For $\lambda \ge 0$, `vecShrinkage lam w` agrees with `EuclideanSpace.softThreshold lam w`. -/
theorem vecShrinkage_eq_softThreshold {ι : Type*} {lam : ℝ} (hlam : 0 ≤ lam)
    (w : EuclideanSpace ℝ ι) :
    vecShrinkage lam w = EuclideanSpace.softThreshold lam w := by
  ext j
  simp [vecShrinkage_apply, EuclideanSpace.softThreshold_apply, shrinkage_eq_softThreshold hlam]

/-- Unique proximal minimizer characterization for the $\ell_1$ penalty
$z \mapsto \lambda \sum_{j \in \iota} |z_j|$ on `EuclideanSpace ℝ ι` when $\lambda \ge 0$. -/
theorem mem_proximalMinSet_l1_iff {ι : Type*} [Fintype ι] {lam : ℝ} (hlam : 0 ≤ lam)
    (w u : EuclideanSpace ℝ ι) :
    u ∈ proximalMinSet (fun z : EuclideanSpace ℝ ι ↦ lam * ∑ j : ι, |z j|) w ↔
      u = vecShrinkage lam w := by
  rw [mem_proximalMinSet_iff, isMinOn_univ_iff, vecShrinkage_eq_softThreshold hlam,
    ← EuclideanSpace.proximal_le_forall_iff_eq_softThreshold hlam w u]
  refine forall_congr' fun u' ↦ ?_
  rw [norm_sub_rev u w, norm_sub_rev u' w]
  constructor <;> intro h <;> linarith

/-- Coordinatewise deadzone sparsity of `vecShrinkage`: for $\lambda \ge 0$,
$(S_\lambda(w))_j = 0$ if and only if $|w_j| \le \lambda$. -/
theorem vecShrinkage_apply_eq_zero_iff {ι : Type*} {lam : ℝ} (hlam : 0 ≤ lam)
    (w : EuclideanSpace ℝ ι) (j : ι) :
    (vecShrinkage lam w) j = 0 ↔ |w j| ≤ lam := by
  rw [vecShrinkage_eq_softThreshold hlam]
  exact EuclideanSpace.softThreshold_apply_eq_zero_iff hlam w j

/-- Euclidean norm shrinkage bound: $\|S_\lambda(w)\|_2 \le \|w\|_2$ for $\lambda \ge 0$. -/
theorem norm_vecShrinkage_le {ι : Type*} [Fintype ι] {lam : ℝ} (hlam : 0 ≤ lam)
    (w : EuclideanSpace ℝ ι) :
    ‖vecShrinkage lam w‖ ≤ ‖w‖ := by
  rw [vecShrinkage_eq_softThreshold hlam]
  have h := EuclideanSpace.norm_softThreshold_sub_le hlam w 0
  rwa [EuclideanSpace.softThreshold_zero_right_of_nonneg hlam, sub_zero, sub_zero] at h

/-- One ISTA iteration step $w^{t+1} = \mathrm{Prox}_\lambda(w^t - \gamma \nabla f(w^t))$. -/
noncomputable def istaStep {ι : Type*} (gradf : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (γ lam : ℝ) (w : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  vecShrinkage lam (w - γ • gradf w)

/-- Optimality of `istaStep`: for $\lambda \ge 0$, `istaStep gradf γ lam w` belongs to the
$\ell_1$ proximal minimizer set at $w - \gamma \nabla f(w)$. -/
theorem istaStep_mem_proximalMinSet {ι : Type*} [Fintype ι]
    (gradf : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (γ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (w : EuclideanSpace ℝ ι) :
    istaStep gradf γ lam w ∈
      proximalMinSet (fun z : EuclideanSpace ℝ ι ↦ lam * ∑ j : ι, |z j|)
        (w - γ • gradf w) :=
  (mem_proximalMinSet_l1_iff hlam (w - γ • gradf w) _).mpr rfl

end LassoAndShrinkage

/-! ### 3. ADMM and Relaxed Variable Splitting Method (RVSM) -/

section AdmmAndRvsm

/-- ADMM augmented Lagrangian functional
$\mathcal{L}(w, u, z) = f(w) + \lambda \|u\|_1 + \langle z, w - u \rangle +
\frac{\beta}{2}\|w - u\|^2$. -/
noncomputable def admmAugLagrangian {ι : Type*} [Fintype ι] (f : EuclideanSpace ℝ ι → ℝ)
    (lam β : ℝ) (w u z : EuclideanSpace ℝ ι) : ℝ :=
  f w + lam * (∑ j : ι, |u j|) + ⟪z, w - u⟫_ℝ + (β / 2) * ‖w - u‖ ^ 2

/-- Definitional equality for `admmAugLagrangian`. -/
lemma admmAugLagrangian_def {ι : Type*} [Fintype ι] (f : EuclideanSpace ℝ ι → ℝ)
    (lam β : ℝ) (w u z : EuclideanSpace ℝ ι) :
    admmAugLagrangian f lam β w u z =
      f w + lam * (∑ j : ι, |u j|) + ⟪z, w - u⟫_ℝ + (β / 2) * ‖w - u‖ ^ 2 := rfl

/-- RVSM simplified augmented Lagrangian functional
$l_{\lambda/\beta}(w, u) = f(w) + \lambda \|u\|_1 + \frac{\beta}{2} \|u - w\|^2$. -/
noncomputable def rvsmLagrangian {ι : Type*} [Fintype ι] (f : EuclideanSpace ℝ ι → ℝ)
    (lam β : ℝ) (w u : EuclideanSpace ℝ ι) : ℝ :=
  Optimization.rvsmLagrangian f (fun z ↦ ∑ j : ι, |z j|) lam β w u

/-- Definitional expansion of `rvsmLagrangian`. -/
lemma rvsmLagrangian_def {ι : Type*} [Fintype ι] (f : EuclideanSpace ℝ ι → ℝ)
    (lam β : ℝ) (w u : EuclideanSpace ℝ ι) :
    rvsmLagrangian f lam β w u =
      f w + lam * (∑ j : ι, |u j|) + (β / 2) * ‖u - w‖ ^ 2 :=
  Optimization.rvsmLagrangian_def f (fun z ↦ ∑ j : ι, |z j|) lam β w u

/-- At dual multiplier $z = 0$, the ADMM augmented Lagrangian reduces to `rvsmLagrangian`. -/
lemma admmAugLagrangian_zero_dual {ι : Type*} [Fintype ι] (f : EuclideanSpace ℝ ι → ℝ)
    (lam β : ℝ) (w u : EuclideanSpace ℝ ι) :
    admmAugLagrangian f lam β w u 0 = rvsmLagrangian f lam β w u := by
  rw [admmAugLagrangian_def, rvsmLagrangian_def, inner_zero_left, add_zero, norm_sub_rev w u]

/-- One RVSM update step on $(w, u)$:
$w' = w - \gamma \nabla f(w) - \gamma \beta (w - u)$ and
$u' = \mathrm{Prox}_{\lambda / \beta}(w)$. -/
noncomputable def rvsmStep {ι : Type*} (gradf : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (γ lam β : ℝ) (state : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  (state.1 - γ • gradf state.1 - (γ * β) • (state.1 - state.2),
    vecShrinkage (lam / β) state.1)

/-- Exact Fréchet gradient of $w' \mapsto l_{\lambda/\beta}(w', u)$ at $w$ is
$g + \beta (w - u)$ whenever $\nabla f(w) = g$. -/
theorem hasGradientAt_rvsmLagrangian_fst {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} {g w : EuclideanSpace ℝ ι}
    (hf : HasGradientAt f g w) (lam β : ℝ) (u : EuclideanSpace ℝ ι) :
    HasGradientAt (fun w' ↦ rvsmLagrangian f lam β w' u) (g + β • (w - u)) w :=
  Optimization.hasGradientAt_rvsmLagrangian_fst hf lam β u

/-- Algebraic identity showing the RVSM $w$-update is a gradient descent step of step size $\gamma$
along $\nabla_w l_{\lambda/\beta}(w, u) = g + \beta (w - u)$. -/
lemma rvsmStep_fst_eq_grad_descent {ι : Type*} (γ β : ℝ) (w u g : EuclideanSpace ℝ ι) :
    w - γ • g - (γ * β) • (w - u) = w - γ • (g + β • (w - u)) := by
  rw [smul_add, mul_smul]
  abel

/-- Unique global minimizer characterization of the RVSM $u$-subproblem: for $\lambda \ge 0$ and
$\beta > 0$, $u$ minimizes $u' \mapsto l_{\lambda/\beta}(w, u')$ on `Set.univ` if and only if
$u = \mathrm{Prox}_{\lambda / \beta}(w)$. -/
theorem isMinOn_rvsmLagrangian_snd_iff {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) {lam β : ℝ} (hlam : 0 ≤ lam) (hβ : 0 < β)
    (w u : EuclideanSpace ℝ ι) :
    IsMinOn (fun u' ↦ rvsmLagrangian f lam β w u') Set.univ u ↔
      u = vecShrinkage (lam / β) w := by
  rw [vecShrinkage_eq_softThreshold (div_nonneg hlam hβ.le)]
  exact Optimization.isMinOn_rvsmLagrangian_l1_snd_iff f hlam hβ w u

end AdmmAndRvsm

/-! ### 4. Channel-wise Group Lasso penalty and closed-form proximal operator -/

section ChannelGroupLasso

/-- Channel-wise Group Lasso penalty across $L$ convolutional layers:
$\|w\|_{GL} = \sum_{l=1}^L \sum_{i \in I_l} \|w_{l, i}\|_2$. -/
noncomputable def groupLassoPenalty {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : PiLp 2 (fun l : Fin L ↦ PiLp 2 (fun i : I l ↦ EuclideanSpace ℝ (κ l i)))) : ℝ :=
  ∑ l : Fin L, Optimization.weightedGroupL21 1 (w l)

/-- Explicit double-sum formula $\|w\|_{GL} = \sum_{l} \sum_{i \in I_l} \|w_{l, i}\|_2$. -/
theorem groupLassoPenalty_eq_sum {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : PiLp 2 (fun l : Fin L ↦ PiLp 2 (fun i : I l ↦ EuclideanSpace ℝ (κ l i)))) :
    groupLassoPenalty w = ∑ l : Fin L, ∑ i : I l, ‖w l i‖ := by
  simp [groupLassoPenalty, Optimization.weightedGroupL21_def]

/-- Nonnegativity of `groupLassoPenalty`. -/
theorem groupLassoPenalty_nonneg {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : PiLp 2 (fun l : Fin L ↦ PiLp 2 (fun i : I l ↦ EuclideanSpace ℝ (κ l i)))) :
    0 ≤ groupLassoPenalty w := by
  rw [groupLassoPenalty_eq_sum]
  exact Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun i _ ↦ norm_nonneg _

/-- Subadditivity (triangle inequality) of `groupLassoPenalty`. -/
theorem groupLassoPenalty_triangle {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (u v : PiLp 2 (fun l : Fin L ↦ PiLp 2 (fun i : I l ↦ EuclideanSpace ℝ (κ l i)))) :
    groupLassoPenalty (u + v) ≤ groupLassoPenalty u + groupLassoPenalty v := by
  rw [groupLassoPenalty_eq_sum, groupLassoPenalty_eq_sum, groupLassoPenalty_eq_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact norm_add_le (u l i) (v l i)

/-- Point-separation of `groupLassoPenalty`: $\|w\|_{GL} = 0$ if and only if $w = 0$. -/
theorem groupLassoPenalty_eq_zero_iff {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : PiLp 2 (fun l : Fin L ↦ PiLp 2 (fun i : I l ↦ EuclideanSpace ℝ (κ l i)))) :
    groupLassoPenalty w = 0 ↔ w = 0 := by
  rw [groupLassoPenalty_eq_sum,
    Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦ Finset.sum_nonneg fun i _ ↦ norm_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left]
  have hinner :
      (∀ l : Fin L, ∑ i : I l, ‖w l i‖ = 0) ↔ ∀ (l : Fin L) (i : I l), w l i = 0 := by
    refine forall_congr' fun l ↦ ?_
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ norm_nonneg _)]
    simp
  rw [hinner, PiLp.ext_iff]
  refine forall_congr' fun l ↦ ?_
  rw [PiLp.ext_iff]
  simp

/-- Closed-form channel-wise proximal operator for `groupLassoPenalty` with parameter $\lambda$,
applying block soft thresholding channel-by-channel in each layer. -/
noncomputable def groupLassoProx {L : ℕ} {I : Fin L → Type*}
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)] (lam : ℝ)
    (w : PiLp 2 (fun l : Fin L ↦ PiLp 2 (fun i : I l ↦ EuclideanSpace ℝ (κ l i)))) :
    PiLp 2 (fun l : Fin L ↦ PiLp 2 (fun i : I l ↦ EuclideanSpace ℝ (κ l i))) :=
  WithLp.toLp 2 (fun l ↦ Optimization.blockSoftThreshold lam (w l))

/-- Definitional equality for `groupLassoProx`. -/
lemma groupLassoProx_def {L : ℕ} {I : Fin L → Type*}
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)] (lam : ℝ)
    (w : PiLp 2 (fun l : Fin L ↦ PiLp 2 (fun i : I l ↦ EuclideanSpace ℝ (κ l i)))) :
    groupLassoProx lam w = WithLp.toLp 2 (fun l ↦ Optimization.blockSoftThreshold lam (w l)) :=
  rfl

/-- Layer evaluation of `groupLassoProx`. -/
@[simp, grind =]
lemma groupLassoProx_apply {L : ℕ} {I : Fin L → Type*}
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)] (lam : ℝ)
    (w : PiLp 2 (fun l : Fin L ↦ PiLp 2 (fun i : I l ↦ EuclideanSpace ℝ (κ l i))))
    (l : Fin L) :
    (groupLassoProx lam w) l = Optimization.blockSoftThreshold lam (w l) := rfl

/-- Channel evaluation formula for `groupLassoProx`:
$(\mathrm{Prox}_{\lambda \|\cdot\|_{GL}}(w))_{l, i} =
\max(1 - \lambda / \|w_{l, i}\|_2, 0) \, w_{l, i}$. -/
lemma groupLassoProx_channel {L : ℕ} {I : Fin L → Type*}
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)] (lam : ℝ)
    (w : PiLp 2 (fun l : Fin L ↦ PiLp 2 (fun i : I l ↦ EuclideanSpace ℝ (κ l i))))
    (l : Fin L) (i : I l) :
    (groupLassoProx lam w) l i = max (1 - lam / ‖w l i‖) 0 • w l i := by
  rw [groupLassoProx_apply, Optimization.blockSoftThreshold_apply]

private lemma prox_gap_groupLasso {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)] {lam : ℝ} (hlam : 0 ≤ lam)
    (w z : PiLp 2 (fun l : Fin L ↦ PiLp 2 (fun i : I l ↦ EuclideanSpace ℝ (κ l i)))) :
    lam * groupLassoPenalty (groupLassoProx lam w) + (1 / 2) * ‖groupLassoProx lam w - w‖ ^ 2 +
        (1 / 2) * ‖z - groupLassoProx lam w‖ ^ 2 ≤
      lam * groupLassoPenalty z + (1 / 2) * ‖z - w‖ ^ 2 := by
  set p := groupLassoProx lam w
  have hlayer : ∀ l : Fin L,
      (1 / 2) * ‖w l - p l‖ ^ 2 + lam * Optimization.weightedGroupL21 1 (p l) +
          (1 / 2) * ‖z l - p l‖ ^ 2 ≤
        (1 / 2) * ‖w l - z l‖ ^ 2 + lam * Optimization.weightedGroupL21 1 (z l) := by
    intro l
    have hgap := Optimization.prox_gap_blockSoftThreshold hlam (w l) (z l)
    have hscale : ∀ y : PiLp 2 (fun i : I l ↦ EuclideanSpace ℝ (κ l i)),
        Optimization.weightedGroupL21 lam y = lam * Optimization.weightedGroupL21 1 y := by
      intro y
      simp [Optimization.weightedGroupL21_def]
    have hp : p l = Optimization.blockSoftThreshold lam (w l) := groupLassoProx_apply lam w l
    rw [hp, ← hscale (Optimization.blockSoftThreshold lam (w l)), ← hscale (z l)]
    exact hgap
  have hsum := Finset.sum_le_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin L))) ↦ hlayer l
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hnorm_pw : ∑ l : Fin L, ‖w l - p l‖ ^ 2 = ‖p - w‖ ^ 2 := by
    rw [norm_sub_rev p w, PiLp.norm_sq_eq_of_L2]
    rfl
  have hnorm_zp : ∑ l : Fin L, ‖z l - p l‖ ^ 2 = ‖z - p‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    rfl
  have hnorm_zw : ∑ l : Fin L, ‖w l - z l‖ ^ 2 = ‖z - w‖ ^ 2 := by
    rw [norm_sub_rev z w, PiLp.norm_sq_eq_of_L2]
    rfl
  have hpen_p : ∑ l : Fin L, Optimization.weightedGroupL21 1 (p l) = groupLassoPenalty p := rfl
  have hpen_z : ∑ l : Fin L, Optimization.weightedGroupL21 1 (z l) = groupLassoPenalty z := rfl
  rw [hnorm_pw, hnorm_zp, hnorm_zw, hpen_p, hpen_z] at hsum
  linarith

/-- Unique proximal minimizer characterization for the channel-wise Group Lasso penalty
$z \mapsto \lambda \|z\|_{GL}$ when $\lambda \ge 0$. -/
theorem mem_proximalMinSet_groupLasso_iff {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)] {lam : ℝ} (hlam : 0 ≤ lam)
    (w u : PiLp 2 (fun l : Fin L ↦ PiLp 2 (fun i : I l ↦ EuclideanSpace ℝ (κ l i)))) :
    u ∈ proximalMinSet (fun z ↦ lam * groupLassoPenalty z) w ↔ u = groupLassoProx lam w := by
  set p := groupLassoProx lam w
  rw [mem_proximalMinSet_iff, isMinOn_univ_iff]
  constructor
  · intro hmin
    have hle : lam * groupLassoPenalty u + (1 / 2) * ‖u - w‖ ^ 2 ≤
        lam * groupLassoPenalty p + (1 / 2) * ‖p - w‖ ^ 2 := hmin p
    have hgap := prox_gap_groupLasso hlam w u
    have hsq : ‖u - p‖ ^ 2 ≤ 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))
  · rintro rfl z
    have hgap := prox_gap_groupLasso hlam w z
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖z - p‖ ^ 2 := by positivity
    linarith

/-- Channel-wise deadzone sparsity for `groupLassoProx`: for $\lambda \ge 0$, channel $(l, i)$ is
pruned to $0$ if and only if $\|w_{l, i}\|_2 \le \lambda$. -/
theorem groupLassoProx_channel_eq_zero_iff {L : ℕ} {I : Fin L → Type*}
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)] {lam : ℝ} (hlam : 0 ≤ lam)
    (w : PiLp 2 (fun l : Fin L ↦ PiLp 2 (fun i : I l ↦ EuclideanSpace ℝ (κ l i))))
    (l : Fin L) (i : I l) :
    (groupLassoProx lam w) l i = 0 ↔ ‖w l i‖ ≤ lam := by
  rw [groupLassoProx_apply]
  constructor
  · intro hzero
    by_contra hgt
    push Not at hgt
    have hpos : 0 < ‖w l i‖ := hlam.trans_lt hgt
    rw [Optimization.blockSoftThreshold_apply_of_lt_norm (w l) hgt hpos, smul_eq_zero] at hzero
    rcases hzero with hscale | hw0
    · have hdiv : lam / ‖w l i‖ = 1 := by linarith
      have heq : lam = ‖w l i‖ := (div_eq_one_iff_eq hpos.ne').mp hdiv
      linarith
    · rw [hw0, norm_zero] at hpos
      exact lt_irrefl 0 hpos
  · intro hle
    exact Optimization.blockSoftThreshold_apply_of_norm_le (w l) hle

end ChannelGroupLasso

end Papers.arxiv_2204_04375
