module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long Li, Liang Ding, "SVD method for sparse
   recovery", arXiv:2506.11379, https://arxiv.org/abs/2506.11379. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.SingularSystem
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Sparsity Regularization Objectives, SVD Preliminaries, and Stationary Points

This module formalizes Section 2 and the shared operator-theoretic and variational foundations of
Section 3 of Long Li and Liang Ding, *"SVD method for sparse recovery"* (`arXiv:2506.11379v1`) on
general real Hilbert spaces under standard Lean axioms.

Because the series $\sum_i |\langle x, v_i \rangle|^p$ ($0 < p \le 1$) need not converge for
arbitrary $x$ in an infinite-dimensional Hilbert space and real `tsum` maps divergent series to
$0$, the global sparsity objective is defined primarily in `ℝ≥0∞` (`sparsityObjectiveENNReal`) and
bridged to the real-valued functional `sparsityObjective` on the summable domain. Any global
minimizer automatically has a summable penalty by comparison with $0 \in X$.

## Main declarations

- `Papers.arxiv_2506_11379.sparsityPenaltyENNReal`,
  `Papers.arxiv_2506_11379.sparsityObjectiveENNReal`,
  `Papers.arxiv_2506_11379.sparsityPenalty`, `Papers.arxiv_2506_11379.sparsityObjective`,
  `Papers.arxiv_2506_11379.IsSparsityMinimizer`: extended and finite $\ell^p$ sparsity objectives
  and global minimizer predicate (Definition 2.1, Eqs. 1.5, 3.2, 3.21).
- `Papers.arxiv_2506_11379.basisSupport`, `Papers.arxiv_2506_11379.IsBasisSparse`,
  `Papers.arxiv_2506_11379.l0Count`, `Papers.arxiv_2506_11379.IsSSparse`: basis support,
  sparsity, $\ell_0$ support size, and $s$-sparsity (Definition 2.2).
- `Papers.arxiv_2506_11379.existsUnique_compact_adjoint`,
  `Papers.arxiv_2506_11379.isSelfAdjoint_iff_adjoint_eq`,
  `Papers.arxiv_2506_11379.gram_eigenvalue_pos`: compact Hilbert adjoint, self-adjointness, and
  positivity of nonzero eigenvalues of $K^* K$ (Definitions 2.3 and 2.4).
- `Papers.arxiv_2506_11379.exists_antitone_singularSystem_of_compact`,
  `Papers.arxiv_2506_11379.singularSystem_expansions_real`,
  `Papers.arxiv_2506_11379.singular_coeff_eq_of_apply_eq`,
  `Papers.arxiv_2506_11379.solvable_iff_picard_real`: real SVD expansions, spectral relation, and
  Picard criterion (Lemmas 2.5 and 2.6, Theorem 2.7).
- `Papers.arxiv_2506_11379.IsLinearRegularizationStrategy`,
  `Papers.arxiv_2506_11379.IsNonlinearRegularizationStrategy`,
  `Papers.arxiv_2506_11379.IsNonlinearRegularizationOnKerOrth`,
  `Papers.arxiv_2506_11379.spectralFilter_regularization_real`,
  `Papers.arxiv_2506_11379.spectralFilter_isLinearRegularizationStrategy_of_injective`: linear and
  nonlinear regularization strategies and Kirsch spectral filter theorems (Theorem 3.1,
  Definition 3.5).
- `Papers.arxiv_2506_11379.realSign`, `Papers.arxiv_2506_11379.IsLHalfStationaryPoint`,
  `Papers.arxiv_2506_11379.isLHalfStationaryPoint_of_isLocalMin`: active-coordinate stationary
  point of the $\ell^{1/2}$ objective and Fermat necessity (Definition 3.11, Eqs. 3.23, 3.25).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2506.11379v1`):
- `\label{def2.1}`, `\label{equ1.5}`: `sparsityObjectiveENNReal`, `sparsityObjective`,
  `IsSparsityMinimizer`, `isSparsityMinimizer_iff_forall_summable`.
- `\label{def2.2}`: `basisSupport`, `IsBasisSparse`, `l0Count`, `IsSSparse`.
- `\label{def2.3}`, `\label{def2.4}`: `existsUnique_compact_adjoint`,
  `isSelfAdjoint_iff_adjoint_eq`, `gram_eigenvalue_pos`, `singularValue_eq_sqrt_gram_eigenvalue`.
- `\label{lem2.5}`, `\label{equ2.2}`:
  `exists_antitone_singularSystem_of_compact`, `singularSystem_expansions_real`.
- `\label{lem2.6}`: `singular_coeff_eq_of_apply_eq`.
- `\label{the2.7}`, `\label{equ2.4}`: `solvable_iff_picard_real`,
  `hasSum_picardSolution_real`.
- `\label{the3.1}`, `\label{def3.5}`: `IsLinearRegularizationStrategy`,
  `isLinearRegularizationStrategy_iff`, `IsNonlinearRegularizationOnKerOrth`,
  `isNonlinearRegularizationOnKerOrth_iff`, `IsNonlinearRegularizationStrategy`,
  `isNonlinearRegularizationStrategy_iff`, `spectralFilter_regularization_real`,
  `spectralFilter_isLinearRegularizationStrategy_of_injective`.
- `\label{def3.11}`, `\label{equ3.25}`: `IsLHalfStationaryPoint`,
  `isLHalfStationaryPoint_iff_coord`, `isLHalfStationaryPoint_of_isLocalMin`.
-/

public noncomputable section

namespace Papers.arxiv_2506_11379

open scoped ENNReal InnerProductSpace

section SparsityAndObjective

variable {X Y ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Extended-nonnegative-real $\ell^p$ penalty $\sum_i |\langle x, v_i \rangle|^p$ with respect to
a family $v : \iota \to X$, avoiding silent truncation to $0$ on divergent series. -/
def sparsityPenaltyENNReal (v : ι → X) (p : ℝ) (x : X) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (|⟪x, v i⟫_ℝ| ^ p)

/-- Unapplied definitional equality for `sparsityPenaltyENNReal`. -/
theorem sparsityPenaltyENNReal_def (v : ι → X) (p : ℝ) (x : X) :
    sparsityPenaltyENNReal v p x = ∑' i, ENNReal.ofReal (|⟪x, v i⟫_ℝ| ^ p) := by rfl

/-- Extended-nonnegative-real sparsity regularization functional
$\mathcal{J}_\alpha(x) = \|K x - y^\delta\|^2 + \alpha \sum_i |\langle x, v_i \rangle|^p$
(Definition 2.1, Eqs. 1.5, 3.2, 3.21). -/
def sparsityObjectiveENNReal (K : X →L[ℝ] Y) (v : ι → X) (p α : ℝ) (yδ : Y) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (‖K x - yδ‖ ^ 2) + ENNReal.ofReal α * sparsityPenaltyENNReal v p x

/-- Unapplied definitional equality for `sparsityObjectiveENNReal`. -/
theorem sparsityObjectiveENNReal_def (K : X →L[ℝ] Y) (v : ι → X) (p α : ℝ) (yδ : Y) (x : X) :
    sparsityObjectiveENNReal K v p α yδ x =
      ENNReal.ofReal (‖K x - yδ‖ ^ 2) + ENNReal.ofReal α * sparsityPenaltyENNReal v p x := by rfl

/-- Real-valued $\ell^p$ coefficient penalty $\sum_i |\langle x, v_i \rangle|^p$, meaningful when
`Summable (fun i ↦ |⟪x, v i⟫_ℝ| ^ p)`. -/
def sparsityPenalty (v : ι → X) (p : ℝ) (x : X) : ℝ :=
  ∑' i, |⟪x, v i⟫_ℝ| ^ p

/-- Unapplied definitional equality for `sparsityPenalty`. -/
theorem sparsityPenalty_def (v : ι → X) (p : ℝ) (x : X) :
    sparsityPenalty v p x = ∑' i, |⟪x, v i⟫_ℝ| ^ p := by rfl

/-- Real-valued sparsity regularization functional
$\Phi_\alpha(x) = \|K x - y^\delta\|^2 + \alpha \sum_i |\langle x, v_i \rangle|^p$ on the summable
domain. -/
def sparsityObjective (K : X →L[ℝ] Y) (v : ι → X) (p α : ℝ) (yδ : Y) (x : X) : ℝ :=
  ‖K x - yδ‖ ^ 2 + α * sparsityPenalty v p x

/-- Unapplied definitional equality for `sparsityObjective`. -/
theorem sparsityObjective_def (K : X →L[ℝ] Y) (v : ι → X) (p α : ℝ) (yδ : Y) (x : X) :
    sparsityObjective K v p α yδ x = ‖K x - yδ‖ ^ 2 + α * sparsityPenalty v p x := by rfl

/-- Global minimizer predicate $x_\alpha^\delta \in \arg\min_{x \in X} \mathcal{J}_\alpha(x)$ for
the extended-real sparsity objective (Definition 2.1). -/
def IsSparsityMinimizer (K : X →L[ℝ] Y) (v : ι → X) (p α : ℝ) (yδ : Y) (xStar : X) : Prop :=
  ∀ x : X, sparsityObjectiveENNReal K v p α yδ xStar ≤ sparsityObjectiveENNReal K v p α yδ x

/-- Unapplied definitional equality for `IsSparsityMinimizer`. -/
theorem isSparsityMinimizer_iff (K : X →L[ℝ] Y) (v : ι → X) (p α : ℝ) (yδ : Y) (xStar : X) :
    IsSparsityMinimizer K v p α yδ xStar ↔
      ∀ x : X, sparsityObjectiveENNReal K v p α yδ xStar ≤ sparsityObjectiveENNReal K v p α yδ x :=
  by rfl

/-- Support $\{i \in \iota \mid \langle x, v_i \rangle \ne 0\}$ of $x \in X$ with respect to
$v : \iota \to X$ (Definition 2.2). -/
def basisSupport (v : ι → X) (x : X) : Set ι :=
  {i : ι | ⟪x, v i⟫_ℝ ≠ 0}

/-- Membership characterization for `basisSupport`. -/
@[simp] theorem mem_basisSupport_iff (v : ι → X) (x : X) (i : ι) :
    i ∈ basisSupport v x ↔ ⟪x, v i⟫_ℝ ≠ 0 := by rfl

/-- An element $x \in X$ is sparse with respect to $v$ if `basisSupport v x` is finite
(Definition 2.2). -/
def IsBasisSparse (v : ι → X) (x : X) : Prop :=
  (basisSupport v x).Finite

/-- Unapplied definitional equality for `IsBasisSparse`. -/
theorem isBasisSparse_iff (v : ι → X) (x : X) :
    IsBasisSparse v x ↔ (basisSupport v x).Finite := by rfl

/-- Support cardinality $\|x\|_{\ell_0} = \mathrm{card}(\mathrm{supp}(x))$ with respect to $v$
(Definition 2.2). -/
def l0Count (v : ι → X) (x : X) : ℕ :=
  (basisSupport v x).ncard

/-- Unapplied definitional equality for `l0Count`. -/
theorem l0Count_def (v : ι → X) (x : X) : l0Count v x = (basisSupport v x).ncard := by rfl

/-- An element $x \in X$ is $s$-sparse with respect to $v$ if its support is finite of cardinality
$s$ (Definition 2.2). -/
def IsSSparse (v : ι → X) (s : ℕ) (x : X) : Prop :=
  IsBasisSparse v x ∧ l0Count v x = s

/-- Unapplied definitional equality for `IsSSparse`. -/
theorem isSSparse_iff (v : ι → X) (s : ℕ) (x : X) :
    IsSSparse v s x ↔ IsBasisSparse v x ∧ l0Count v x = s := by rfl

/-- The zero vector has empty basis support. -/
@[simp] theorem basisSupport_zero (v : ι → X) : basisSupport v (0 : X) = ∅ := by
  ext i; simp

/-- The zero vector is sparse with respect to any family $v$. -/
@[simp] theorem isBasisSparse_zero (v : ι → X) : IsBasisSparse v (0 : X) := by
  rw [isBasisSparse_iff, basisSupport_zero]; exact Set.finite_empty

/-- The zero vector has $\ell_0$ support size $0$. -/
@[simp] theorem l0Count_zero (v : ι → X) : l0Count v (0 : X) = 0 := by
  rw [l0Count_def, basisSupport_zero, Set.ncard_empty]

/-- Every sparse vector has a summable $\ell^p$ penalty for $p > 0$. -/
theorem summable_rpow_of_isBasisSparse {v : ι → X} {x : X} (hs : IsBasisSparse v x) {p : ℝ}
    (hp : 0 < p) : Summable (fun i ↦ |⟪x, v i⟫_ℝ| ^ p) := by
  rw [isBasisSparse_iff] at hs
  refine summable_of_ne_finset_zero (s := hs.toFinset) fun i hi ↦ ?_
  have h0 : ⟪x, v i⟫_ℝ = 0 := by
    by_contra hne
    exact hi (hs.mem_toFinset.mpr hne)
  rw [h0, abs_zero, Real.zero_rpow hp.ne']

/-- For $p > 0$, the extended $\ell^p$ penalty at $0 \in X$ is $0$. -/
@[simp] theorem sparsityPenaltyENNReal_zero {p : ℝ} (hp : 0 < p) (v : ι → X) :
    sparsityPenaltyENNReal v p (0 : X) = 0 := by
  rw [sparsityPenaltyENNReal_def]
  simp [Real.zero_rpow hp.ne']

/-- For $p > 0$, the extended sparsity objective at $0 \in X$ equals
`ENNReal.ofReal (‖yδ‖ ^ 2)`. -/
@[simp] theorem sparsityObjectiveENNReal_zero {p : ℝ} (hp : 0 < p) (K : X →L[ℝ] Y) (v : ι → X)
    (α : ℝ) (yδ : Y) :
    sparsityObjectiveENNReal K v p α yδ (0 : X) = ENNReal.ofReal (‖yδ‖ ^ 2) := by
  rw [sparsityObjectiveENNReal_def, sparsityPenaltyENNReal_zero hp, mul_zero, add_zero, map_zero,
    zero_sub, norm_neg]

/-- Finiteness of `sparsityPenaltyENNReal` is equivalent to summability of
`i ↦ |⟪x, v i⟫_ℝ| ^ p`. -/
theorem sparsityPenaltyENNReal_ne_top_iff_summable {v : ι → X} {p : ℝ} {x : X} :
    sparsityPenaltyENNReal v p x ≠ ⊤ ↔ Summable (fun i ↦ |⟪x, v i⟫_ℝ| ^ p) := by
  rw [sparsityPenaltyENNReal_def]
  constructor
  · intro hne
    have hto := ENNReal.summable_toReal hne
    refine hto.congr fun i ↦ ?_
    exact ENNReal.toReal_ofReal (Real.rpow_nonneg (abs_nonneg _) p)
  · exact Summable.tsum_ofReal_ne_top

/-- When `i ↦ |⟪x, v i⟫_ℝ| ^ p` is summable, `sparsityPenaltyENNReal` equals
`ENNReal.ofReal (sparsityPenalty v p x)`. -/
theorem sparsityPenaltyENNReal_eq_ofReal {v : ι → X} {p : ℝ} {x : X}
    (hsum : Summable (fun i ↦ |⟪x, v i⟫_ℝ| ^ p)) :
    sparsityPenaltyENNReal v p x = ENNReal.ofReal (sparsityPenalty v p x) := by
  rw [sparsityPenaltyENNReal_def, sparsityPenalty_def,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hsum]

/-- For $0 \le \alpha$ and summable penalty, `sparsityObjectiveENNReal` coincides with
`ENNReal.ofReal (sparsityObjective ...)`. -/
theorem sparsityObjectiveENNReal_eq_ofReal {K : X →L[ℝ] Y} {v : ι → X} {p α : ℝ} (hα : 0 ≤ α)
    (yδ : Y) {x : X} (hsum : Summable (fun i ↦ |⟪x, v i⟫_ℝ| ^ p)) :
    sparsityObjectiveENNReal K v p α yδ x =
      ENNReal.ofReal (sparsityObjective K v p α yδ x) := by
  have hp_nn : 0 ≤ sparsityPenalty v p x :=
    tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  rw [sparsityObjectiveENNReal_def, sparsityPenaltyENNReal_eq_ofReal hsum, sparsityObjective_def,
    ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg hα hp_nn), ENNReal.ofReal_mul hα]

/-- Every global minimizer of `sparsityObjectiveENNReal` for $p > 0$ and $\alpha > 0$ has a
summable $\ell^p$ penalty. -/
theorem summable_of_isSparsityMinimizer {K : X →L[ℝ] Y} {v : ι → X} {p α : ℝ} (hp : 0 < p)
    (hα : 0 < α) {yδ : Y} {xStar : X} (hmin : IsSparsityMinimizer K v p α yδ xStar) :
    Summable (fun i ↦ |⟪xStar, v i⟫_ℝ| ^ p) := by
  rw [← sparsityPenaltyENNReal_ne_top_iff_summable]
  intro htop
  have hle := hmin 0
  rw [sparsityObjectiveENNReal_zero hp, sparsityObjectiveENNReal_def, htop,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr hα).ne', add_top, top_le_iff] at hle
  exact ENNReal.ofReal_ne_top hle

/-- Bridge between extended-real and finite-real global optimality for $p > 0$ and $\alpha > 0$. -/
theorem isSparsityMinimizer_iff_forall_summable {K : X →L[ℝ] Y} {v : ι → X} {p α : ℝ}
    (hp : 0 < p) (hα : 0 < α) {yδ : Y} {xStar : X} :
    IsSparsityMinimizer K v p α yδ xStar ↔
      Summable (fun i ↦ |⟪xStar, v i⟫_ℝ| ^ p) ∧
        ∀ x : X, Summable (fun i ↦ |⟪x, v i⟫_ℝ| ^ p) →
          sparsityObjective K v p α yδ xStar ≤ sparsityObjective K v p α yδ x := by
  constructor
  · intro hmin
    have hsumStar := summable_of_isSparsityMinimizer hp hα hmin
    refine ⟨hsumStar, fun x hsumx ↦ ?_⟩
    have hle := hmin x
    rw [sparsityObjectiveENNReal_eq_ofReal hα.le yδ hsumStar,
      sparsityObjectiveENNReal_eq_ofReal hα.le yδ hsumx] at hle
    have hnn : 0 ≤ sparsityObjective K v p α yδ x := by
      rw [sparsityObjective_def]
      exact add_nonneg (sq_nonneg _)
        (mul_nonneg hα.le (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p))
    exact (ENNReal.ofReal_le_ofReal_iff hnn).mp hle
  · rintro ⟨hsumStar, hforall⟩ x
    by_cases hsumx : Summable (fun i ↦ |⟪x, v i⟫_ℝ| ^ p)
    · rw [sparsityObjectiveENNReal_eq_ofReal hα.le yδ hsumStar,
        sparsityObjectiveENNReal_eq_ofReal hα.le yδ hsumx]
      exact ENNReal.ofReal_le_ofReal (hforall x hsumx)
    · have htop : sparsityPenaltyENNReal v p x = ⊤ :=
        not_ne_iff.mp (mt sparsityPenaltyENNReal_ne_top_iff_summable.mp hsumx)
      rw [sparsityObjectiveENNReal_def (x := x), htop,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hα).ne', add_top]
      exact le_top

/-- Singular-system coordinate decomposition of `sparsityObjective` (Eqs. 3.5 and 3.21):
$\Phi_\alpha(x) = \sum_i [(\sigma_i \langle x, v_i \rangle - \langle y^\delta, u_i \rangle)^2 +
\alpha |\langle x, v_i \rangle|^p] + \|P_{\ker K^*} y^\delta\|^2$. -/
theorem sparsityObjective_eq_tsum_coord [CompleteSpace X] [CompleteSpace Y]
    {K : X →L[ℝ] Y} {σ : ι → ℝ} {v : ι → X} {u : ι → Y}
    (hS : K.IsSingularSystem σ v u) {p α : ℝ} {yδ : Y} {x : X}
    (hsum : Summable (fun i ↦ |⟪x, v i⟫_ℝ| ^ p)) :
    Summable (fun i ↦ (σ i * ⟪x, v i⟫_ℝ - ⟪yδ, u i⟫_ℝ) ^ 2 + α * |⟪x, v i⟫_ℝ| ^ p) ∧
      sparsityObjective K v p α yδ x =
        (∑' i, ((σ i * ⟪x, v i⟫_ℝ - ⟪yδ, u i⟫_ℝ) ^ 2 + α * |⟪x, v i⟫_ℝ| ^ p)) +
          ‖((LinearMap.ker (K.adjoint : Y →ₗ[ℝ] X)).starProjection yδ : Y)‖ ^ 2 := by
  have hres0 := hS.summable_norm_sq_residual x yδ
  have hres_eq : ∀ i, ‖(RCLike.ofReal (σ i) : ℝ) * ⟪v i, x⟫_ℝ - ⟪u i, yδ⟫_ℝ‖ ^ 2 =
      (σ i * ⟪x, v i⟫_ℝ - ⟪yδ, u i⟫_ℝ) ^ 2 := fun i ↦ by
    simp only [RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs,
      real_inner_comm (v i) x, real_inner_comm (u i) yδ]
  have hres : Summable (fun i ↦ (σ i * ⟪x, v i⟫_ℝ - ⟪yδ, u i⟫_ℝ) ^ 2) :=
    hres0.congr hres_eq
  have hpen : Summable (fun i ↦ α * |⟪x, v i⟫_ℝ| ^ p) := hsum.mul_left α
  refine ⟨hres.add hpen, ?_⟩
  rw [sparsityObjective_def, sparsityPenalty_def, hS.norm_apply_sub_sq_eq x yδ, ← tsum_mul_left,
    tsum_congr hres_eq, hres.tsum_add hpen]
  ring

end SparsityAndObjective

section SVDPreliminaries

variable {X Y ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Existence and uniqueness of the compact Hilbert adjoint $K^* : Y \to X$ of a compact linear
operator $K : X \to Y$ (Definition 2.3). -/
theorem existsUnique_compact_adjoint (K : X →L[ℝ] Y) (hK : IsCompactOperator K) :
    ∃! Ks : Y →L[ℝ] X, IsCompactOperator Ks ∧ ∀ (x : X) (y : Y), ⟪K x, y⟫_ℝ = ⟪x, Ks y⟫_ℝ := by
  refine ⟨K.adjoint,
    ⟨hK.adjoint, fun x y ↦ (ContinuousLinearMap.adjoint_inner_right K x y).symm⟩, ?_⟩
  rintro Ks ⟨_, hinner⟩
  ext y
  refine ext_inner_left ℝ fun x ↦ ?_
  rw [← hinner x y, ContinuousLinearMap.adjoint_inner_right]

/-- Self-adjointness of $K : X \to X$ is equivalent to $K^* = K$ (Definition 2.3). -/
theorem isSelfAdjoint_iff_adjoint_eq (K : X →L[ℝ] X) :
    IsSelfAdjoint K ↔ K.adjoint = K :=
  ContinuousLinearMap.isSelfAdjoint_iff'

/-- The Gram operator $K^* K : X \to X$ is self-adjoint (Definition 2.4). -/
theorem isSelfAdjoint_adjoint_comp_self (K : X →L[ℝ] Y) :
    IsSelfAdjoint (K.adjoint.comp K) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]

/-- Every eigenvalue $\lambda$ of $K^* K$ on an eigenvector $x$ with $K x \ne 0$ satisfies
$\lambda \|x\|^2 = \|K x\|^2$ and $\lambda > 0$ (Definition 2.4, positivity note). -/
theorem gram_eigenvalue_pos {K : X →L[ℝ] Y} {x : X} {lam : ℝ} (hKx : K x ≠ 0)
    (heig : (K.adjoint.comp K) x = lam • x) :
    0 < lam ∧ lam * ‖x‖ ^ 2 = ‖K x‖ ^ 2 := by
  have hx : x ≠ 0 := fun hx0 ↦ hKx (by rw [hx0, map_zero])
  have hrel : lam * ‖x‖ ^ 2 = ‖K x‖ ^ 2 := by
    calc
      lam * ‖x‖ ^ 2 = lam * ⟪x, x⟫_ℝ := by rw [real_inner_self_eq_norm_sq]
      _ = ⟪lam • x, x⟫_ℝ := (real_inner_smul_left x x lam).symm
      _ = ⟪K.adjoint (K x), x⟫_ℝ := by rw [← ContinuousLinearMap.comp_apply, heig]
      _ = ⟪K x, K x⟫_ℝ := ContinuousLinearMap.adjoint_inner_left K x (K x)
      _ = ‖K x‖ ^ 2 := real_inner_self_eq_norm_sq (K x)
  have hpos_rhs : 0 < ‖K x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hKx)
  have hpos_x : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  refine ⟨?_, hrel⟩
  by_contra hle
  push Not at hle
  linarith [mul_nonpos_of_nonpos_of_nonneg hle hpos_x.le]

/-- Singular values $\sigma_i = \sqrt{\lambda_i}$ are the positive square roots of the Gram
eigenvalues $\lambda_i = \sigma_i^2$ of $K^* K$ (Definition 2.4). -/
theorem singularValue_eq_sqrt_gram_eigenvalue {K : X →L[ℝ] Y} {σ : ι → ℝ} {v : ι → X} {u : ι → Y}
    (hS : K.IsSingularSystem σ v u) (i : ι) :
    (K.adjoint.comp K) (v i) = ((σ i) ^ 2) • v i ∧ σ i = Real.sqrt ((σ i) ^ 2) :=
  ⟨hS.gram_right i, (Real.sqrt_sq (hS.sigma_nonneg i)).symm⟩

/-- Every infinite-rank compact linear operator between real Hilbert spaces admits an antitone
$\mathbb{N}$-indexed singular system $(\sigma_n, v_n, u_n)$ with $\sigma_n \to 0$ (Lemma 2.5). -/
theorem exists_antitone_singularSystem_of_compact {K : X →L[ℝ] Y} (hK : IsCompactOperator K)
    (hinf : ¬ (K : X →ₗ[ℝ] Y).HasFiniteRange) :
    ∃ (σ : ℕ → ℝ) (v : ℕ → X) (u : ℕ → Y),
      Antitone σ ∧ Filter.Tendsto σ Filter.atTop (nhds 0) ∧ K.IsSingularSystem σ v u :=
  hK.exists_nat_antitone_isSingularSystem hinf

/-- Real singular-value expansions of $K x$, $K^* y$, $P_{(\ker K)^\perp} x$, and
$P_{(\ker K^*)^\perp} y$ (Lemma 2.5, Eqs. 2.1 and 2.2). -/
theorem singularSystem_expansions_real {K : X →L[ℝ] Y} {σ : ι → ℝ} {v : ι → X} {u : ι → Y}
    (hS : K.IsSingularSystem σ v u) (x : X) (y : Y) :
    HasSum (fun i ↦ ⟪x, v i⟫_ℝ • v i) ((LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ.starProjection x : X) ∧
      HasSum (fun i ↦ ⟪y, u i⟫_ℝ • u i)
        ((LinearMap.ker (K.adjoint : Y →ₗ[ℝ] X))ᗮ.starProjection y : Y) ∧
      HasSum (fun i ↦ (σ i * ⟪x, v i⟫_ℝ) • u i) (K x) ∧
      HasSum (fun i ↦ (σ i * ⟪y, u i⟫_ℝ) • v i) (K.adjoint y) := by
  have hx := (hS.hasSum_starProjection_ker_orthogonal x).congr_fun fun i ↦ by
    rw [real_inner_comm]
  have hy := (hS.adjoint.hasSum_starProjection_ker_orthogonal y).congr_fun fun i ↦ by
    rw [real_inner_comm]
  have hKx : HasSum (fun i ↦ (σ i * ⟪x, v i⟫_ℝ) • u i) (K x) :=
    (hS.hasSum_apply x).congr_fun fun i ↦ by
      simp [RCLike.ofReal_real_eq_id, real_inner_comm]
  have hKy : HasSum (fun i ↦ (σ i * ⟪y, u i⟫_ℝ) • v i) (K.adjoint y) :=
    (hS.hasSum_adjoint_apply y).congr_fun fun i ↦ by
      simp [RCLike.ofReal_real_eq_id, real_inner_comm]
  exact ⟨hx, hy, hKx, hKy⟩

/-- Spectral relation $\langle y, u_i \rangle = \sigma_i \langle x, v_i \rangle$ for solutions of
$K x = y$ (Lemma 2.6). -/
theorem singular_coeff_eq_of_apply_eq {K : X →L[ℝ] Y} {σ : ι → ℝ} {v : ι → X} {u : ι → Y}
    (hS : K.IsSingularSystem σ v u) {x : X} {y : Y} (hxy : K x = y) (i : ι) :
    ⟪y, u i⟫_ℝ = σ i * ⟪x, v i⟫_ℝ := by
  rw [← hxy, hS.inner_apply_left_real x i]

/-- Real Picard solvability criterion for $K x = y$ (Theorem 2.7, Eq. 2.3). -/
theorem solvable_iff_picard_real {K : X →L[ℝ] Y} {σ : ι → ℝ} {v : ι → X} {u : ι → Y}
    (hS : K.IsSingularSystem σ v u) (y : Y) :
    (∃ x : X, K x = y) ↔
      y ∈ (LinearMap.ker (K.adjoint : Y →ₗ[ℝ] X))ᗮ ∧
        Summable (fun i ↦ |⟪y, u i⟫_ℝ| ^ 2 / (σ i) ^ 2) := by
  rw [hS.solvable_iff_picard y]
  refine and_congr_right' (summable_congr fun i ↦ ?_)
  rw [Real.norm_eq_abs, real_inner_comm]

/-- Series representation and minimum-norm solvability of the Picard solution
$x = \sum_i \frac{\langle y, u_i \rangle}{\sigma_i} v_i$ (Theorem 2.7, Eq. 2.4). -/
theorem hasSum_picardSolution_real {K : X →L[ℝ] Y} {σ : ι → ℝ} {v : ι → X} {u : ι → Y}
    (hS : K.IsSingularSystem σ v u) {y : Y}
    (hy : y ∈ (LinearMap.ker (K.adjoint : Y →ₗ[ℝ] X))ᗮ)
    (hsum : Summable (fun i ↦ |⟪y, u i⟫_ℝ| ^ 2 / (σ i) ^ 2)) :
    HasSum (fun i ↦ (⟪y, u i⟫_ℝ / σ i) • v i) (hS.picardSolution y) ∧
      K (hS.picardSolution y) = y := by
  have hsum' : Summable (fun i ↦ ‖⟪u i, y⟫_ℝ‖ ^ 2 / (σ i) ^ 2) :=
    hsum.congr fun i ↦ by rw [Real.norm_eq_abs, real_inner_comm]
  have hhs := (hS.hasSum_picardSolution hsum').congr_fun fun i ↦ by rw [real_inner_comm]
  exact ⟨hhs, hS.apply_picardSolution hy hsum'⟩

end SVDPreliminaries

section RegularizationAndStationary

variable {X Y ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Classical linear regularization strategy on $X$: a family of bounded linear operators
$R_\alpha : Y \to X$ ($\alpha > 0$) converging strongly on exact data $R_\alpha K x \to x$ as
$\alpha \to 0^+$ (Definition 3.5). -/
def IsLinearRegularizationStrategy (K : X →L[ℝ] Y) (R : ℝ → Y →L[ℝ] X) : Prop :=
  ∀ x : X, Filter.Tendsto (fun α ↦ R α (K x)) (nhdsWithin 0 (Set.Ioi 0)) (nhds x)

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Unapplied characterization of `IsLinearRegularizationStrategy`. -/
theorem isLinearRegularizationStrategy_iff (K : X →L[ℝ] Y) (R : ℝ → Y →L[ℝ] X) :
    IsLinearRegularizationStrategy K R ↔
      ∀ x : X, Filter.Tendsto (fun α ↦ R α (K x)) (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by rfl

/-- Nonlinear regularization strategy on $(\ker K)^\perp$: pointwise convergence
$R_\alpha(K x) \to P_{(\ker K)^\perp} x$ as $\alpha \to 0^+$. -/
def IsNonlinearRegularizationOnKerOrth (K : X →L[ℝ] Y) (R : ℝ → Y → X) : Prop :=
  ∀ x : X, Filter.Tendsto (fun α ↦ R α (K x)) (nhdsWithin 0 (Set.Ioi 0))
    (nhds ((LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ.starProjection x : X))

omit [CompleteSpace Y] in
/-- Unapplied characterization of `IsNonlinearRegularizationOnKerOrth`. -/
theorem isNonlinearRegularizationOnKerOrth_iff (K : X →L[ℝ] Y) (R : ℝ → Y → X) :
    IsNonlinearRegularizationOnKerOrth K R ↔
      ∀ x : X, Filter.Tendsto (fun α ↦ R α (K x)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ.starProjection x : X)) := by rfl

/-- Nonlinear regularization strategy on $X$: pointwise convergence $R_\alpha(K x) \to x$ as
$\alpha \to 0^+$ for all $x \in X$ (Definition 3.5 adapted to nonlinear maps). -/
def IsNonlinearRegularizationStrategy (K : X →L[ℝ] Y) (R : ℝ → Y → X) : Prop :=
  ∀ x : X, Filter.Tendsto (fun α ↦ R α (K x)) (nhdsWithin 0 (Set.Ioi 0)) (nhds x)

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Unapplied characterization of `IsNonlinearRegularizationStrategy`. -/
theorem isNonlinearRegularizationStrategy_iff (K : X →L[ℝ] Y) (R : ℝ → Y → X) :
    IsNonlinearRegularizationStrategy K R ↔
      ∀ x : X, Filter.Tendsto (fun α ↦ R α (K x)) (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by rfl

omit [CompleteSpace Y] in
/-- When $K$ is injective ($\ker K = \{0\}$), convergence to $P_{(\ker K)^\perp} x$ is equivalent
to convergence to $x$ on all of $X$. -/
theorem IsNonlinearRegularizationOnKerOrth.toStrategy_of_injective {K : X →L[ℝ] Y}
    {R : ℝ → Y → X} (hR : IsNonlinearRegularizationOnKerOrth K R) (hK : Function.Injective K) :
    IsNonlinearRegularizationStrategy K R := by
  intro x
  have hx : x ∈ (LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ := by
    rw [LinearMap.ker_eq_bot.mpr hK, Submodule.bot_orthogonal_eq_top]; trivial
  simpa [Submodule.starProjection_eq_self_iff.mpr hx] using hR x

/-- Kirsch spectral filter regularization theorem on real Hilbert spaces (Theorem 3.1, Eq. 3.1):
under $|q(\alpha, \sigma_i)| \le 1$, $|q(\alpha, \sigma_i)| \le c(\alpha) \sigma_i$, and
$\lim_{\alpha \to 0^+} q(\alpha, \sigma_i) = 1$, the spectral filter operators satisfy
$\|R_\alpha\| \le c(\alpha)$ and $R_\alpha(K x) \to P_{(\ker K)^\perp} x$ (hence $\to x$ when $K$
is injective). -/
theorem spectralFilter_regularization_real {K : X →L[ℝ] Y} {σ : ι → ℝ} {v : ι → X} {u : ι → Y}
    (hS : K.IsSingularSystem σ v u) (q : ℝ → ℝ → ℝ) (c : ℝ → ℝ)
    (hc₀ : ∀ α > 0, 0 ≤ c α)
    (hbdd : ∀ α > 0, ∀ i, |q α (σ i)| ≤ 1)
    (hc : ∀ α > 0, ∀ i, |q α (σ i)| ≤ c α * σ i)
    (hlim : ∀ i, Filter.Tendsto (fun α ↦ q α (σ i)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)) :
    (∀ α (hα : 0 < α), ‖hS.spectralFilterOp (q α) (c α) (hc₀ α hα) (hc α hα)‖ ≤ c α) ∧
      IsNonlinearRegularizationOnKerOrth K
        (fun α y ↦ if hα : 0 < α then hS.spectralFilterOp (q α) (c α) (hc₀ α hα) (hc α hα) y
          else 0) :=
  ⟨fun α hα ↦ hS.norm_spectralFilterOp_le (q α) (c α) (hc₀ α hα) (hc α hα),
    fun x ↦ hS.tendsto_spectralFilterOp_apply_starProjection q c hc₀ hc hbdd hlim x⟩

/-- When $K$ is injective ($\ker K = \{0\}$), the Kirsch spectral filter family defines a genuine
`IsLinearRegularizationStrategy` of bounded linear operators $R_\alpha : Y \to_{\mathrm{cont}} X$
with $\|R_\alpha\| \le c(\alpha)$ (Theorem 3.1, Definition 3.5). -/
theorem spectralFilter_isLinearRegularizationStrategy_of_injective {K : X →L[ℝ] Y} {σ : ι → ℝ}
    {v : ι → X} {u : ι → Y} (hS : K.IsSingularSystem σ v u) (hK : Function.Injective K)
    (q : ℝ → ℝ → ℝ) (c : ℝ → ℝ) (hc₀ : ∀ α > 0, 0 ≤ c α)
    (hbdd : ∀ α > 0, ∀ i, |q α (σ i)| ≤ 1)
    (hc : ∀ α > 0, ∀ i, |q α (σ i)| ≤ c α * σ i)
    (hlim : ∀ i, Filter.Tendsto (fun α ↦ q α (σ i)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)) :
    (∀ α (hα : 0 < α), ‖hS.spectralFilterOp (q α) (c α) (hc₀ α hα) (hc α hα)‖ ≤ c α) ∧
      IsLinearRegularizationStrategy K
        (fun α ↦ if hα : 0 < α then
          hS.spectralFilterOp (q α) (c α) (hc₀ α hα) (hc α hα) else 0) := by
  refine ⟨fun α hα ↦ hS.norm_spectralFilterOp_le (q α) (c α) (hc₀ α hα) (hc α hα), fun x ↦ ?_⟩
  have hfun :
      (fun α ↦ (if hα : 0 < α then hS.spectralFilterOp (q α) (c α) (hc₀ α hα) (hc α hα)
          else 0) (K x)) =
        fun α ↦ if hα : 0 < α then
          hS.spectralFilterOp (q α) (c α) (hc₀ α hα) (hc α hα) (K x) else 0 := by
    ext α; split_ifs <;> simp
  rw [hfun]
  exact hS.tendsto_spectralFilterOp_apply_of_injective hK q c hc₀ hc hbdd hlim x

/-- Real sign function $\mathrm{sign}(t) \in \{-1, 0, 1\}$. -/
def realSign (t : ℝ) : ℝ :=
  if 0 < t then 1 else if t < 0 then -1 else 0

/-- `realSign` at $0$ is $0$. -/
@[simp] theorem realSign_zero : realSign 0 = 0 := by simp [realSign]

/-- `realSign` on positive arguments is $1$. -/
theorem realSign_of_pos {t : ℝ} (ht : 0 < t) : realSign t = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- `realSign` on negative arguments is $-1$. -/
theorem realSign_of_neg {t : ℝ} (ht : t < 0) : realSign t = -1 := by
  rw [realSign, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht.le),
    ite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-- On nonzero arguments, `realSign t` agrees with `if 0 < t then 1 else -1`. -/
theorem realSign_eq_ite_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    realSign t = if 0 < t then 1 else -1 := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · rw [realSign_of_neg hneg, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hneg.le)]
  · rw [realSign_of_pos hpos, ite_eq_left_iff.mpr fun h ↦ absurd hpos h]

/-- Stationary point predicate for the $\ell^{1/2}$ objective $\Phi_\alpha$ (Definition 3.11,
Eq. 3.23): on every active coordinate $i \in \mathrm{supp}(x)$, the directional derivative along
$v_i$ vanishes. -/
def IsLHalfStationaryPoint (K : X →L[ℝ] Y) (v : ι → X) (α : ℝ) (yδ : Y) (x : X) : Prop :=
  ∀ i ∈ basisSupport v x,
    2 * ⟪K.adjoint (K x - yδ), v i⟫_ℝ +
      α * realSign ⟪x, v i⟫_ℝ / (2 * Real.sqrt |⟪x, v i⟫_ℝ|) = 0

/-- Coordinate variational characterization of `IsLHalfStationaryPoint` on a singular system
$(\sigma_i, v_i, u_i)$ (Eq. 3.25). -/
theorem isLHalfStationaryPoint_iff_coord {K : X →L[ℝ] Y} {σ : ι → ℝ} {v : ι → X} {u : ι → Y}
    (hS : K.IsSingularSystem σ v u) (α : ℝ) (yδ : Y) (x : X) :
    IsLHalfStationaryPoint K v α yδ x ↔
      ∀ i, ⟪x, v i⟫_ℝ ≠ 0 →
        2 * σ i * (σ i * ⟪x, v i⟫_ℝ - ⟪yδ, u i⟫_ℝ) +
          α * realSign ⟪x, v i⟫_ℝ / (2 * Real.sqrt |⟪x, v i⟫_ℝ|) = 0 := by
  refine forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
  have hadj : ⟪K.adjoint (K x - yδ), v i⟫_ℝ = σ i * (σ i * ⟪x, v i⟫_ℝ - ⟪yδ, u i⟫_ℝ) := by
    rw [ContinuousLinearMap.adjoint_inner_left, hS.map_right i, inner_smul_right,
      inner_sub_left, hS.inner_apply_left_real x i]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [hadj]
  ring_nf

private lemma hasDerivAt_sqrt_abs_add {u₀ : ℝ} (hu₀ : u₀ ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt |u₀ + t|) (realSign u₀ / (2 * Real.sqrt |u₀|)) 0 := by
  rcases lt_or_gt_of_ne hu₀ with hneg | hpos
  · rw [realSign_of_neg hneg, abs_of_neg hneg]
    have hcont : ContinuousAt (fun t : ℝ ↦ u₀ + t) 0 :=
      (continuous_const.add continuous_id).continuousAt
    have hopen : ∀ᶠ t : ℝ in nhds 0, u₀ + t < 0 :=
      hcont.eventually (Iio_mem_nhds (by linarith : u₀ + (0 : ℝ) < 0))
    have hev : (fun t : ℝ ↦ Real.sqrt (-(u₀ + t))) =ᶠ[nhds 0] fun t ↦ Real.sqrt |u₀ + t| :=
      hopen.mono fun t ht ↦ congrArg Real.sqrt (abs_of_neg ht).symm
    have hlin : HasDerivAt (fun t : ℝ ↦ -(u₀ + t)) (-1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add u₀).neg
    have hd := hlin.sqrt (by linarith)
    rw [add_zero] at hd
    exact hd.congr_of_eventuallyEq hev.symm
  · rw [realSign_of_pos hpos, abs_of_pos hpos]
    have hcont : ContinuousAt (fun t : ℝ ↦ u₀ + t) 0 :=
      (continuous_const.add continuous_id).continuousAt
    have hopen : ∀ᶠ t : ℝ in nhds 0, 0 < u₀ + t :=
      hcont.eventually (Ioi_mem_nhds (by linarith : (0 : ℝ) < u₀ + 0))
    have hev : (fun t : ℝ ↦ Real.sqrt (u₀ + t)) =ᶠ[nhds 0] fun t ↦ Real.sqrt |u₀ + t| :=
      hopen.mono fun t ht ↦ congrArg Real.sqrt (abs_of_pos ht).symm
    have hlin : HasDerivAt (fun t : ℝ ↦ u₀ + t) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add u₀
    have hd := hlin.sqrt (by linarith)
    rw [add_zero] at hd
    exact hd.congr_of_eventuallyEq hev.symm

/-- Directional derivative of `sparsityObjective K v (1 / 2) α yδ` along an active basis vector
$v_i$ ($\langle x, v_i \rangle \ne 0$). -/
theorem hasDerivAt_sparsityObjective_lHalf_ray {K : X →L[ℝ] Y} {v : ι → X}
    (hv : Orthonormal ℝ v) {α : ℝ} {yδ : Y} {x : X}
    (hsum : Summable (fun j ↦ |⟪x, v j⟫_ℝ| ^ (1 / 2 : ℝ))) {i : ι} (hi : ⟪x, v i⟫_ℝ ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ sparsityObjective K v (1 / 2) α yδ (x + t • v i))
      (2 * ⟪K.adjoint (K x - yδ), v i⟫_ℝ +
        α * realSign ⟪x, v i⟫_ℝ / (2 * Real.sqrt |⟪x, v i⟫_ℝ|)) 0 := by
  have hpen_diff : ∀ t : ℝ,
      sparsityPenalty v (1 / 2) (x + t • v i) =
        sparsityPenalty v (1 / 2) x +
          (Real.sqrt |⟪x, v i⟫_ℝ + t| - Real.sqrt |⟪x, v i⟫_ℝ|) := by
    intro t
    let _ : DecidableEq ι := Classical.decEq ι
    have hterm : ∀ j, |⟪x + t • v i, v j⟫_ℝ| ^ (1 / 2 : ℝ) =
        |⟪x, v j⟫_ℝ| ^ (1 / 2 : ℝ) +
          if j = i then Real.sqrt |⟪x, v i⟫_ℝ + t| - Real.sqrt |⟪x, v i⟫_ℝ| else 0 := by
      intro j
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, inner_add_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hv.1 j, one_pow, mul_one, ← Real.sqrt_eq_rpow]
        ring
      · simp only [hji, ↓reduceIte, add_zero, inner_add_left, real_inner_smul_left,
          hv.2 (Ne.symm hji), mul_zero]
    have hfin : Summable (fun j ↦
        if j = i then Real.sqrt |⟪x, v i⟫_ℝ + t| - Real.sqrt |⟪x, v i⟫_ℝ| else 0) :=
      summable_of_ne_finset_zero (s := {i}) fun j hj ↦
        ite_eq_right_iff.mpr fun hji ↦ absurd (Finset.mem_singleton.mpr hji) hj
    rw [sparsityPenalty_def, sparsityPenalty_def, tsum_congr hterm, hsum.tsum_add hfin,
      tsum_ite_eq]
  have hfid : ∀ t : ℝ, ‖K (x + t • v i) - yδ‖ ^ 2 =
      ‖K x - yδ‖ ^ 2 + 2 * ⟪K.adjoint (K x - yδ), v i⟫_ℝ * t + ‖K (v i)‖ ^ 2 * t ^ 2 := by
    intro t
    have hmap : K (x + t • v i) - yδ = (K x - yδ) + t • K (v i) := by
      rw [map_add, map_smul]; abel
    rw [hmap, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      ContinuousLinearMap.adjoint_inner_left]
    ring
  have hg_eq : (fun t : ℝ ↦ sparsityObjective K v (1 / 2) α yδ (x + t • v i)) =
      fun t ↦
        (‖K x - yδ‖ ^ 2 + α * sparsityPenalty v (1 / 2) x - α * Real.sqrt |⟪x, v i⟫_ℝ|) +
          2 * ⟪K.adjoint (K x - yδ), v i⟫_ℝ * t + ‖K (v i)‖ ^ 2 * t ^ 2 +
          α * Real.sqrt |⟪x, v i⟫_ℝ + t| := funext fun t ↦ by
    rw [sparsityObjective_def, hfid t, hpen_diff t]; ring
  have hd_quad : HasDerivAt
      (fun t : ℝ ↦
        (‖K x - yδ‖ ^ 2 + α * sparsityPenalty v (1 / 2) x - α * Real.sqrt |⟪x, v i⟫_ℝ|) +
          2 * ⟪K.adjoint (K x - yδ), v i⟫_ℝ * t + ‖K (v i)‖ ^ 2 * t ^ 2)
      (2 * ⟪K.adjoint (K x - yδ), v i⟫_ℝ) 0 := by
    have hd1 : HasDerivAt
        (fun t : ℝ ↦
          (‖K x - yδ‖ ^ 2 + α * sparsityPenalty v (1 / 2) x - α * Real.sqrt |⟪x, v i⟫_ℝ|) +
            2 * ⟪K.adjoint (K x - yδ), v i⟫_ℝ * t)
        (2 * ⟪K.adjoint (K x - yδ), v i⟫_ℝ * 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul (2 * ⟪K.adjoint (K x - yδ), v i⟫_ℝ)).const_add _
    have hd2 : HasDerivAt (fun t : ℝ ↦ ‖K (v i)‖ ^ 2 * t ^ 2)
        (‖K (v i)‖ ^ 2 * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1))) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).const_mul (‖K (v i)‖ ^ 2)
    have hd12 := (hd1.add hd2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hsum_d :
        2 * ⟪K.adjoint (K x - yδ), v i⟫_ℝ * 1 +
          ‖K (v i)‖ ^ 2 * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) =
        2 * ⟪K.adjoint (K x - yδ), v i⟫_ℝ := by ring
    rwa [hsum_d] at hd12
  have hd_pen : HasDerivAt (fun t : ℝ ↦ α * Real.sqrt |⟪x, v i⟫_ℝ + t|)
      (α * realSign ⟪x, v i⟫_ℝ / (2 * Real.sqrt |⟪x, v i⟫_ℝ|)) 0 := by
    simpa [mul_div_assoc] using (hasDerivAt_sqrt_abs_add hi).const_mul α
  rw [hg_eq]
  exact (hd_quad.add hd_pen).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Fermat first-order optimality for $\Phi_\alpha$ ($p = 1/2$): every local minimizer $x$ of
`sparsityObjective K v (1 / 2) α yδ` with summable $\ell^{1/2}$ penalty satisfies
`IsLHalfStationaryPoint K v α yδ x` (Definition 3.11, Eq. 3.23). -/
theorem isLHalfStationaryPoint_of_isLocalMin {K : X →L[ℝ] Y} {v : ι → X}
    (hv : Orthonormal ℝ v) {α : ℝ} {yδ : Y} {x : X}
    (hsum : Summable (fun j ↦ |⟪x, v j⟫_ℝ| ^ (1 / 2 : ℝ)))
    (hloc : IsLocalMin (sparsityObjective K v (1 / 2) α yδ) x) :
    IsLHalfStationaryPoint K v α yδ x := by
  intro i hi
  rw [mem_basisSupport_iff] at hi
  set f : ℝ → X := fun t ↦ x + t • v i
  have hcont : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have hloc_g : IsLocalMin (sparsityObjective K v (1 / 2) α yδ ∘ f) 0 := by
    have h0 : f 0 = x := by simp [f]
    have hloc' : IsLocalMin (sparsityObjective K v (1 / 2) α yδ) (f 0) := by rwa [h0]
    exact hloc'.comp_continuous hcont.continuousAt
  exact hloc_g.hasDerivAt_eq_zero (hasDerivAt_sparsityObjective_lHalf_ray hv hsum hi)

/-- Every global minimizer of `sparsityObjectiveENNReal K v (1 / 2) α yδ` ($\alpha > 0$) satisfies
`IsLHalfStationaryPoint K v α yδ xStar`. -/
theorem isLHalfStationaryPoint_of_isSparsityMinimizer {K : X →L[ℝ] Y} {v : ι → X}
    (hv : Orthonormal ℝ v) {α : ℝ} (hα : 0 < α) {yδ : Y} {xStar : X}
    (hmin : IsSparsityMinimizer K v (1 / 2) α yδ xStar) :
    IsLHalfStationaryPoint K v α yδ xStar := by
  obtain ⟨hsumStar, hforall⟩ :=
    (isSparsityMinimizer_iff_forall_summable (by norm_num : (0 : ℝ) < 1 / 2) hα).mp hmin
  intro i hi
  rw [mem_basisSupport_iff] at hi
  have hloc_g : IsLocalMin
      (fun t : ℝ ↦ sparsityObjective K v (1 / 2) α yδ (xStar + t • v i)) 0 := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have hsum_t : Summable (fun j ↦ |⟪xStar + t • v i, v j⟫_ℝ| ^ (1 / 2 : ℝ)) := by
      let _ : DecidableEq ι := Classical.decEq ι
      have hfin : Summable (fun j ↦
          if j = i then |⟪xStar, v i⟫_ℝ + t| ^ (1 / 2 : ℝ) - |⟪xStar, v i⟫_ℝ| ^ (1 / 2 : ℝ)
          else 0) :=
        summable_of_ne_finset_zero (s := {i}) fun j hj ↦
          ite_eq_right_iff.mpr fun hji ↦ absurd (Finset.mem_singleton.mpr hji) hj
      refine (hsumStar.add hfin).congr fun j ↦ ?_
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, inner_add_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hv.1 j, one_pow, mul_one]
        ring
      · simp only [hji, ↓reduceIte, add_zero, inner_add_left, real_inner_smul_left,
          hv.2 (Ne.symm hji), mul_zero]
    simpa using hforall (xStar + t • v i) hsum_t
  exact hloc_g.hasDerivAt_eq_zero (hasDerivAt_sparsityObjective_lHalf_ray hv hsumStar hi)

end RegularizationAndStationary

section OrthonormalSynthesis

variable {X Y ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Bessel summability of squared inner products against a real orthonormal family. -/
theorem summable_inner_sq_real {v : ι → X} (hv : Orthonormal ℝ v) (x : X) :
    Summable (fun i ↦ (⟪x, v i⟫_ℝ) ^ 2) := by
  refine (hv.summable_norm_apply_sq (innerSL ℝ x)).congr fun i ↦ ?_
  rw [innerSL_apply_apply, Real.norm_eq_abs, sq_abs]

/-- Bessel's inequality $\sum_i \langle y, u_i \rangle^2 \le \|y\|^2$ on the left singular vectors
of a singular system. -/
theorem tsum_inner_left_sq_le [CompleteSpace X] [CompleteSpace Y]
    {K : X →L[ℝ] Y} {σ : ι → ℝ} {v : ι → X} {u : ι → Y}
    (hS : K.IsSingularSystem σ v u) (y : Y) :
    (∑' i, (⟪y, u i⟫_ℝ) ^ 2) ≤ ‖y‖ ^ 2 := by
  have hproj := hS.adjoint.hasSum_starProjection_ker_orthogonal y
  have hpair : Pairwise (fun i j ↦ ⟪⟪u i, y⟫_ℝ • u i, ⟪u j, y⟫_ℝ • u j⟫_ℝ = 0) := by
    intro i j hij
    rw [real_inner_smul_left, real_inner_smul_right, hS.orthonormal_left.2 hij, mul_zero, mul_zero]
  have hp := TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero hpair hproj
  have hp' : HasSum (fun i ↦ (⟪y, u i⟫_ℝ) ^ 2)
      (‖((LinearMap.ker (K.adjoint : Y →ₗ[ℝ] X))ᗮ.starProjection y : Y)‖ ^ 2) := by
    refine hp.congr_fun fun i ↦ ?_
    rw [norm_smul, hS.orthonormal_left.norm_eq_one i, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_comm]
  rw [hp'.tsum_eq]
  exact pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ y) 2

/-- Unconditional convergence of $\sum_i c_i v_i$ in a complete real Hilbert space for
square-summable real coefficients. -/
theorem summable_smul_of_summable_sq [CompleteSpace X] {v : ι → X} (hv : Orthonormal ℝ v)
    {c : ι → ℝ} (hc : Summable (fun i ↦ (c i) ^ 2)) :
    Summable (fun i ↦ c i • v i) := by
  have hmem : Memℓp c 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    refine hc.congr fun i ↦ ?_
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  let f : lp (fun _ : ι ↦ ℝ) 2 := ⟨c, hmem⟩
  simpa [LinearIsometry.toSpanSingleton_apply] using hv.orthogonalFamily.summable_of_lp f

/-- Coordinate extraction $\langle \sum_i c_i v_i, v_j \rangle = c_j$ for a square-summable real
orthonormal expansion. -/
theorem inner_tsum_smul_eq [CompleteSpace X] {v : ι → X} (hv : Orthonormal ℝ v)
    {c : ι → ℝ} (hc : Summable (fun i ↦ (c i) ^ 2)) (j : ι) :
    ⟪∑' i, c i • v i, v j⟫_ℝ = c j := by
  let _ : DecidableEq ι := Classical.decEq ι
  have hsum := (summable_smul_of_summable_sq hv hc).hasSum
  have hinner : HasSum (fun i ↦ ⟪v j, c i • v i⟫_ℝ) ⟪v j, ∑' i, c i • v i⟫_ℝ :=
    hsum.map (innerSL ℝ (v j)).toAddMonoidHom (innerSL ℝ (v j)).continuous
  have hite : HasSum (fun i ↦ if i = j then c j else 0) (c j) := hasSum_ite_eq j (c j)
  have hite' : HasSum (fun i ↦ ⟪v j, c i • v i⟫_ℝ) (c j) := by
    refine hite.congr_fun fun i ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp [real_inner_smul_right, hv.1 i]
    · simp [hij, real_inner_smul_right, hv.2 (Ne.symm hij)]
  rw [real_inner_comm]
  exact hinner.unique hite'

/-- Parseval identity $\|\sum_i c_i v_i\|^2 = \sum_i c_i^2$ for a square-summable real orthonormal
expansion. -/
theorem norm_sq_tsum_smul_eq [CompleteSpace X] {v : ι → X} (hv : Orthonormal ℝ v)
    {c : ι → ℝ} (hc : Summable (fun i ↦ (c i) ^ 2)) :
    ‖∑' i, c i • v i‖ ^ 2 = ∑' i, (c i) ^ 2 := by
  have hsum := (summable_smul_of_summable_sq hv hc).hasSum
  have hpair : Pairwise (fun i j ↦ ⟪c i • v i, c j • v j⟫_ℝ = 0) := by
    intro i j hij
    rw [real_inner_smul_left, real_inner_smul_right, hv.2 hij, mul_zero, mul_zero]
  have hp := TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero hpair hsum
  have hp' : HasSum (fun i ↦ (c i) ^ 2) (‖∑' i, c i • v i‖ ^ 2) := by
    refine hp.congr_fun fun i ↦ ?_
    rw [norm_smul, hv.norm_eq_one i, mul_one, Real.norm_eq_abs, sq_abs]
  exact hp'.tsum_eq.symm

/-- Every series $\sum_i c_i v_i$ in the right singular vectors belongs to $(\ker K)^\perp$. -/
theorem tsum_smul_mem_ker_orthogonal [CompleteSpace X] [CompleteSpace Y]
    {K : X →L[ℝ] Y} {σ : ι → ℝ} {v : ι → X} {u : ι → Y}
    (hS : K.IsSingularSystem σ v u) (c : ι → ℝ) :
    (∑' i, c i • v i) ∈ (LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ := by
  by_cases hs : Summable (fun i ↦ c i • v i)
  · rw [← hS.topologicalClosure_span_right]
    refine mem_closure_of_tendsto hs.hasSum (Filter.Eventually.of_forall fun s ↦ ?_)
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [tsum_eq_zero_of_not_summable hs]
    exact Submodule.zero_mem _

end OrthonormalSynthesis

end Papers.arxiv_2506_11379
