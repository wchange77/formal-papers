module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix G. Jones, Gideon Simpson, "Iterate
   Averaging, the Kalman Filter, and 3DVAR for Linear Inverse Problem", arXiv:2110.03045,
   https://arxiv.org/abs/2110.03045. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.DiagonalFredholm
public import PaperLib.Analysis.Spectral.HilbertScale
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2110_03045.SpectralCalculus
public import TauCeti.Analysis.InnerProductSpace.Spectrum

import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Spectral Functional Calculus, Trace-Class Bounds, and Cylindrical White Noise

Infinite-dimensional operator calculus for compact self-adjoint positive operators on real Hilbert
spaces, functional calculus for $r_{n,\alpha}$, $q_{n,\alpha}$, and fractional powers,
trace-class quadratic bounds, and cylindrical Gaussian white noise in separable Hilbert spaces.

## Main declarations

* `Papers.arxiv_2110_03045.eq_diagonalCLM_of_apply_eq_smul`,
  `Papers.arxiv_2110_03045.exists_hilbertBasis_diagonalCLM`: spectral diagonalization of
  compact self-adjoint positive operators on complete real Hilbert spaces via
  `HilbertBasis.diagonalCLM`.
* `Papers.arxiv_2110_03045.rFilterOp`, `Papers.arxiv_2110_03045.qFilterOp`,
  `Papers.arxiv_2110_03045.rpowOp`: functional calculus of $r_{n,\alpha}$, $q_{n,\alpha}$, and
  fractional powers on positive self-adjoint diagonal operators, with norm estimate
  `Papers.arxiv_2110_03045.opNorm_rpowOp_comp_qFilterOp_le`.
* `Papers.arxiv_2110_03045.tsum_mul_norm_sq_le_opNorm_sq_mul_tsum`: trace-class operator
  bound $\mathrm{Tr}(C T^* T) \le \|T\|^2 \mathrm{Tr}(C)$ used in Proposition 4.2.
* `Papers.arxiv_2110_03045.IsCylindricalWhiteNoise`,
  `Papers.arxiv_2110_03045.cylindricalGaussianMeasure`,
  `Papers.arxiv_2110_03045.isCylindricalWhiteNoise_cylindricalGaussianMeasure`: cylindrical
  white noise $\xi_{j,k} \stackrel{\mathrm{i.i.d.}}{\sim} \mathcal{N}(0, \gamma^2)$ and its
  concrete infinite-product Gaussian realization.
* `Papers.arxiv_2110_03045.whiteNoiseApply`,
  `Papers.arxiv_2110_03045.integral_norm_sq_sum_whiteNoiseApply`: $L^2(P; H)$-convergent
  action of Hilbert--Schmidt operators on cylindrical white noise and trace-norm variance identity.

## Source correspondence

Corresponds to Section 2 (`\label{s:prelim}`, lines 478--607) and Section 4 (`\label{s:infinite}`,
lines 808--825) of `main.tex` (`arXiv:2110.03045`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2110_03045

/-! ### Spectral Diagonalization of Compact Self-Adjoint Positive Operators -/

section SpectralDiagonalization

variable {H X Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Any bounded linear operator `T : H →L[ℝ] H` acting diagonally on a Hilbert basis `b` with
bounded multipliers `μ` coincides with `b.diagonalCLM μ hμ`. -/
theorem eq_diagonalCLM_of_apply_eq_smul {ι : Type*} (b : HilbertBasis ι ℝ H) (T : H →L[ℝ] H)
    (μ : ι → ℝ) (hμ : BddAbove (Set.range fun i ↦ |μ i|)) (hT : ∀ i, T (b i) = μ i • b i) :
    T = b.diagonalCLM μ hμ := by
  ext u
  have hsum : HasSum (fun j ↦ b.repr u j • T (b j)) (T u) := by
    simpa only [map_smul] using T.hasSum (b.hasSum_repr u)
  have hdiag : HasSum (fun j ↦ b.repr u j • (b.diagonalCLM μ hμ) (b j))
      (b.diagonalCLM μ hμ u) := by
    simpa only [map_smul] using (b.diagonalCLM μ hμ).hasSum (b.hasSum_repr u)
  have heq : (fun j ↦ b.repr u j • T (b j)) =
      fun j ↦ b.repr u j • (b.diagonalCLM μ hμ) (b j) := by
    ext j
    rw [hT j, b.diagonalCLM_basis]
  rw [heq] at hsum
  exact hsum.unique hdiag

/-- Every compact self-adjoint positive bounded operator `T : H →L[ℝ] H` on a complete real
Hilbert space admits an orthonormal eigenbasis `b : HilbertBasis s ℝ H` with nonnegative bounded
eigenvalues `0 ≤ μ i ≤ ‖T‖` such that `T = b.diagonalCLM μ hbdd`. -/
theorem exists_hilbertBasis_diagonalCLM [CompleteSpace H] (T : H →L[ℝ] H)
    (hT_comp : IsCompactOperator T) (hT_sa : IsSelfAdjoint T) (hT_pos : ∀ x, 0 ≤ ⟪T x, x⟫) :
    ∃ (s : Set H) (b : HilbertBasis s ℝ H) (μ : s → ℝ)
      (hbdd : BddAbove (Set.range fun i ↦ |μ i|)),
      (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i ≤ ‖T‖) ∧ T = b.diagonalCLM μ hbdd := by
  have hT_symm : (T : H →ₗ[ℝ] H).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT_sa
  obtain ⟨s, b, μ, hb_coe, hev⟩ := T.exists_hilbertBasis_forall_hasEigenvector hT_comp hT_symm
  have happly : ∀ i : s, T (b i) = μ i • b i := fun i ↦ by
    have hmem := Module.End.mem_eigenspace_iff.mp (hev i).1
    have hbi : b i = (i : H) := congrFun hb_coe i
    rw [hbi]
    exact hmem
  have hnonneg : ∀ i : s, 0 ≤ μ i := fun i ↦ by
    have h0 := hT_pos (b i)
    have h1 : ⟪b i, b i⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
    rw [happly i, inner_smul_left, h1, mul_one, starRingEnd_apply, star_trivial] at h0
    exact h0
  have hle : ∀ i : s, μ i ≤ ‖T‖ := fun i ↦ by
    have h1 := T.le_opNorm (b i)
    rw [happly i, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hnonneg i),
      b.orthonormal.1 i, mul_one, mul_one] at h1
    exact h1
  have hbdd : BddAbove (Set.range fun i : s ↦ |μ i|) :=
    HilbertBasis.bddAbove_abs_of_forall_le fun i ↦ by
      rw [abs_of_nonneg (hnonneg i)]
      exact hle i
  exact ⟨s, b, μ, hbdd, hnonneg, hle, eq_diagonalCLM_of_apply_eq_smul b T μ hbdd happly⟩

/-- For any bounded linear operator `B : X →L[ℝ] Y` between complete real Hilbert spaces,
`B.adjoint.comp B` is self-adjoint. -/
theorem isSelfAdjoint_adjoint_comp [CompleteSpace X] [CompleteSpace Y] (B : X →L[ℝ] Y) :
    IsSelfAdjoint (B.adjoint.comp B) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]

/-- Quadratic form of `B.adjoint.comp B`: `⟪(B.adjoint.comp B) x, x⟫ = ‖B x‖ ^ 2`. -/
theorem inner_adjoint_comp_self_eq_norm_sq [CompleteSpace X] [CompleteSpace Y]
    (B : X →L[ℝ] Y) (x : X) :
    ⟪(B.adjoint.comp B) x, x⟫ = ‖B x‖ ^ 2 := by
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq]

/-- `B.adjoint.comp B` is positive: `0 ≤ ⟪(B.adjoint.comp B) x, x⟫`. -/
theorem inner_adjoint_comp_self_nonneg [CompleteSpace X] [CompleteSpace Y]
    (B : X →L[ℝ] Y) (x : X) :
    0 ≤ ⟪(B.adjoint.comp B) x, x⟫ := by
  rw [inner_adjoint_comp_self_eq_norm_sq]
  exact sq_nonneg _

/-- If `B : X →L[ℝ] Y` is compact, then `B.adjoint.comp B` is compact. -/
theorem isCompactOperator_adjoint_comp [CompleteSpace X] [CompleteSpace Y]
    (B : X →L[ℝ] Y) (hB : IsCompactOperator B) :
    IsCompactOperator (B.adjoint.comp B) :=
  hB.clm_comp B.adjoint

end SpectralDiagonalization

/-! ### Diagonal Functional Calculus for `r_{n,α}`, `q_{n,α}`, and Fractional Powers -/

section FunctionalCalculus

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Boundedness of the multiplier `i ↦ rFilter n α (μ i)` for nonnegative `μ`. -/
theorem bddAbove_abs_rFilter (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (n : ℕ) {α : ℝ} (hα : 0 < α) :
    BddAbove (Set.range fun i ↦ |rFilter n α (μ i)|) :=
  HilbertBasis.bddAbove_abs_of_forall_le fun i ↦ by
    rw [abs_of_nonneg (rFilter_nonneg n hα.le (hμ i))]
    exact rFilter_le_one n hα (hμ i)

/-- Boundedness of the multiplier `i ↦ qFilter n α (μ i)` for nonnegative `μ` and `α > 0`. -/
theorem bddAbove_abs_qFilter (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (n : ℕ) {α : ℝ} (hα : 0 < α) :
    BddAbove (Set.range fun i ↦ |qFilter n α (μ i)|) :=
  HilbertBasis.bddAbove_abs_of_forall_le fun i ↦ by
    rw [abs_of_nonneg (qFilter_nonneg n hα (hμ i))]
    exact qFilter_le_div n hα (hμ i)

/-- Boundedness of the fractional power multiplier `i ↦ (μ i) ^ p` for `0 ≤ μ i ≤ M` and
`p ≥ 0`. -/
theorem bddAbove_abs_rpow (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hbdd : BddAbove (Set.range fun i ↦ |μ i|)) {p : ℝ} (hp : 0 ≤ p) :
    BddAbove (Set.range fun i ↦ |(μ i) ^ p|) := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨max M 1 ^ p, ?_⟩
  rintro _ ⟨i, rfl⟩
  change |(μ i) ^ p| ≤ max M 1 ^ p
  rw [abs_of_nonneg (Real.rpow_nonneg (hμ i) p)]
  have hi : μ i ≤ max M 1 := by
    have habs : |μ i| ≤ M := hM ⟨i, rfl⟩
    rw [abs_of_nonneg (hμ i)] at habs
    exact habs.trans (le_max_left _ _)
  exact Real.rpow_le_rpow (hμ i) hi hp

/-- Operator spectral filter $r_{n,\alpha}(T) = \alpha^n (\alpha I + T)^{-n}$ defined via
spectral diagonalization. -/
noncomputable def rFilterOp (b : HilbertBasis ι ℝ H) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (n : ℕ) (α : ℝ) (hα : 0 < α) : H →L[ℝ] H :=
  b.diagonalCLM (fun i ↦ rFilter n α (μ i)) (bddAbove_abs_rFilter μ hμ n hα)

/-- Operator cumulative filter $q_{n,\alpha}(T) = T^{-1}(I - r_{n,\alpha}(T))$ defined via
spectral diagonalization. -/
noncomputable def qFilterOp (b : HilbertBasis ι ℝ H) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (n : ℕ) (α : ℝ) (hα : 0 < α) : H →L[ℝ] H :=
  b.diagonalCLM (fun i ↦ qFilter n α (μ i)) (bddAbove_abs_qFilter μ hμ n hα)

/-- Nonnegative fractional power $T^p$ of a bounded positive diagonal operator. -/
noncomputable def rpowOp (b : HilbertBasis ι ℝ H) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hbdd : BddAbove (Set.range fun i ↦ |μ i|)) (p : ℝ) (hp : 0 ≤ p) : H →L[ℝ] H :=
  b.diagonalCLM (fun i ↦ (μ i) ^ p) (bddAbove_abs_rpow μ hμ hbdd (p := p) hp)

/-- Definitional unfolding of `rFilterOp`. -/
theorem rFilterOp_def (b : HilbertBasis ι ℝ H) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (n : ℕ) (α : ℝ) (hα : 0 < α) :
    rFilterOp b μ hμ n α hα =
      b.diagonalCLM (fun i ↦ rFilter n α (μ i)) (bddAbove_abs_rFilter μ hμ n hα) := rfl

/-- Definitional unfolding of `qFilterOp`. -/
theorem qFilterOp_def (b : HilbertBasis ι ℝ H) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (n : ℕ) (α : ℝ) (hα : 0 < α) :
    qFilterOp b μ hμ n α hα =
      b.diagonalCLM (fun i ↦ qFilter n α (μ i)) (bddAbove_abs_qFilter μ hμ n hα) := rfl

/-- Definitional unfolding of `rpowOp`. -/
theorem rpowOp_def (b : HilbertBasis ι ℝ H) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hbdd : BddAbove (Set.range fun i ↦ |μ i|)) (p : ℝ) (hp : 0 ≤ p) :
    rpowOp b μ hμ hbdd p hp =
      b.diagonalCLM (fun i ↦ (μ i) ^ p) (bddAbove_abs_rpow μ hμ hbdd (p := p) hp) := rfl

@[simp]
theorem rFilterOp_zero (b : HilbertBasis ι ℝ H) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (α : ℝ) (hα : 0 < α) :
    rFilterOp b μ hμ 0 α hα = ContinuousLinearMap.id ℝ H := by
  ext u
  apply b.repr.injective
  ext i
  simp [rFilterOp]

theorem rFilterOp_succ (b : HilbertBasis ι ℝ H) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (n : ℕ) (α : ℝ) (hα : 0 < α) :
    rFilterOp b μ hμ (n + 1) α hα =
      (rFilterOp b μ hμ 1 α hα).comp (rFilterOp b μ hμ n α hα) := by
  ext u
  apply b.repr.injective
  ext i
  simp [rFilterOp, rFilter_succ, mul_assoc]

/-- Fundamental resolvent identity:
$r_{1,\alpha}(T) (\alpha I + T) = \alpha I$ (`\eqref{e:rdef}`). -/
theorem rFilterOp_one_comp_add_eq_smul (b : HilbertBasis ι ℝ H) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hbdd : BddAbove (Set.range fun i ↦ |μ i|)) (α : ℝ) (hα : 0 < α) :
    (rFilterOp b μ hμ 1 α hα).comp (α • ContinuousLinearMap.id ℝ H + b.diagonalCLM μ hbdd) =
      α • ContinuousLinearMap.id ℝ H := by
  ext u
  apply b.repr.injective
  ext i
  have hpos : α + μ i ≠ 0 := by linarith [hμ i]
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul,
    lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, rFilterOp,
    HilbertBasis.repr_diagonalCLM_apply]
  rw [rFilter_def, pow_one]
  field_simp [hpos]

/-- Telescoping sum identity `\eqref{e:rqrelation}` at the operator level:
$\sum_{k=1}^m r_{k,\alpha}(T) = \alpha q_{m,\alpha}(T)$. -/
theorem sum_rFilterOp_eq_smul_qFilterOp (b : HilbertBasis ι ℝ H) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (m : ℕ) (α : ℝ) (hα : 0 < α) :
    ∑ k ∈ Finset.range m, rFilterOp b μ hμ (k + 1) α hα = α • qFilterOp b μ hμ m α hα := by
  ext u
  apply b.repr.injective
  ext i
  simp only [sum_apply, smul_apply, map_sum, map_smul,
    lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rFilterOp,
    qFilterOp, HilbertBasis.repr_diagonalCLM_apply]
  rw [← Finset.sum_mul, sum_rFilter_eq_mul_qFilter m hα.ne' (μ i), mul_assoc]

/-- Semigroup law for nonnegative fractional powers: $T^p T^q = T^{p+q}$. -/
theorem rpowOp_comp_rpowOp (b : HilbertBasis ι ℝ H) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hbdd : BddAbove (Set.range fun i ↦ |μ i|)) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (rpowOp b μ hμ hbdd p hp).comp (rpowOp b μ hμ hbdd q hq) =
      rpowOp b μ hμ hbdd (p + q) (add_nonneg hp hq) := by
  ext u
  apply b.repr.injective
  ext i
  simp only [ContinuousLinearMap.comp_apply, rpowOp, HilbertBasis.repr_diagonalCLM_apply]
  rw [← mul_assoc, ← Real.rpow_add_of_nonneg (hμ i) hp hq]

/-- First power identity: $T^1 = T$. -/
theorem rpowOp_one (b : HilbertBasis ι ℝ H) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hbdd : BddAbove (Set.range fun i ↦ |μ i|)) :
    rpowOp b μ hμ hbdd 1 zero_le_one = b.diagonalCLM μ hbdd := by
  ext u
  apply b.repr.injective
  ext i
  simp [rpowOp]

/-- Commutativity of `rpowOp` and `qFilterOp`. -/
theorem rpowOp_comm_qFilterOp (b : HilbertBasis ι ℝ H) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hbdd : BddAbove (Set.range fun i ↦ |μ i|)) {p : ℝ} (hp : 0 ≤ p) (n : ℕ) (α : ℝ) (hα : 0 < α) :
    (rpowOp b μ hμ hbdd p hp).comp (qFilterOp b μ hμ n α hα) =
      (qFilterOp b μ hμ n α hα).comp (rpowOp b μ hμ hbdd p hp) := by
  ext u
  apply b.repr.injective
  ext i
  simp only [ContinuousLinearMap.comp_apply, rpowOp, qFilterOp, HilbertBasis.repr_diagonalCLM_apply]
  ring

/-- Operator norm bound from Lemma 2.2: for $p \in [0, 1]$ and $n \ge 1$,
$\|T^p q_{n,\alpha}(T)\| \le (n / \alpha)^{1 - p}$. -/
theorem opNorm_rpowOp_comp_qFilterOp_le (b : HilbertBasis ι ℝ H) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hbdd : BddAbove (Set.range fun i ↦ |μ i|)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) :
    ‖(rpowOp b μ hμ hbdd p hp0).comp (qFilterOp b μ hμ n α hα)‖ ≤ ((n : ℝ) / α) ^ (1 - p) := by
  have heq :
      (rpowOp b μ hμ hbdd p hp0).comp (qFilterOp b μ hμ n α hα) =
        b.diagonalCLM (fun i ↦ (μ i) ^ p * qFilter n α (μ i))
          (HilbertBasis.bddAbove_abs_mul (bddAbove_abs_rpow μ hμ hbdd (p := p) hp0)
            (bddAbove_abs_qFilter μ hμ n hα)) := by
    ext u
    apply b.repr.injective
    ext i
    simp [rpowOp, qFilterOp, mul_assoc]
  rw [heq]
  have hnonneg_bound : 0 ≤ ((n : ℝ) / α) ^ (1 - p) := by positivity
  refine b.norm_diagonalCLM_le _ _ hnonneg_bound fun i ↦ ?_
  have hterm_nonneg : 0 ≤ (μ i) ^ p * qFilter n α (μ i) :=
    mul_nonneg (Real.rpow_nonneg (hμ i) p) (qFilter_nonneg n hα (hμ i))
  rw [abs_of_nonneg hterm_nonneg]
  exact rpow_mul_qFilter_le_of_le_one n hα (hμ i) hp0 hp1

/-- Action of `rpowOp` on fractional Hilbert scale norms:
$\|T^p x\|_{\mathbb{H}^r} = \|x\|_{\mathbb{H}^{r+p}}$ for $p \ge 0$. -/
theorem hilbertScaleNorm_rpowOp_apply (b : HilbertBasis ι ℝ H) (μ : ι → ℝ) (hμ_pos : ∀ i, 0 < μ i)
    (hbdd : BddAbove (Set.range fun i ↦ |μ i|)) {p : ℝ} (hp : 0 ≤ p) (r : ℝ) (x : H) :
    b.hilbertScaleNorm μ r (rpowOp b μ (fun i ↦ (hμ_pos i).le) hbdd p hp x) =
      b.hilbertScaleNorm μ (r + p) x := by
  rw [HilbertBasis.hilbertScaleNorm_def, HilbertBasis.hilbertScaleNorm_def]
  congr 1
  refine tsum_congr fun i ↦ ?_
  simp only [rpowOp, HilbertBasis.repr_diagonalCLM_apply]
  have hpos : 0 < μ i := hμ_pos i
  · have hμ : ∀ i, 0 ≤ μ i := fun i ↦ (hμ_pos i).le
    have hpow : (μ i) ^ (2 * r) * ((μ i) ^ p) ^ 2 = (μ i) ^ (2 * (r + p)) := by
      rw [← Real.rpow_natCast ((μ i) ^ p) 2, Nat.cast_ofNat, ← Real.rpow_mul (hμ i),
        ← Real.rpow_add hpos]
      congr 1
      ring
    calc
      (μ i) ^ (2 * r) * ((μ i) ^ p * b.repr x i) ^ 2
          = ((μ i) ^ (2 * r) * ((μ i) ^ p) ^ 2) * (b.repr x i) ^ 2 := by ring
      _ = (μ i) ^ (2 * (r + p)) * (b.repr x i) ^ 2 := by rw [hpow]

end FunctionalCalculus

/-! ### Trace-Class Quadratic Bound -/

section TraceClassBound

variable {ι X H : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `c : ι → ℝ` is nonnegative and summable and `T : X →L[ℝ] H` is bounded, then
`i ↦ c i * ‖T (b i)‖ ^ 2` is summable for any Hilbert basis `b` of `X`. -/
theorem summable_mul_norm_sq_of_summable (b : HilbertBasis ι ℝ X) {c : ι → ℝ}
    (hc_nonneg : ∀ i, 0 ≤ c i) (hc_sum : Summable c) (T : X →L[ℝ] H) :
    Summable fun i ↦ c i * ‖T (b i)‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hc_nonneg i) (sq_nonneg _))
    (fun i ↦ ?_) (hc_sum.mul_left (‖T‖ ^ 2))
  have hnorm : ‖T (b i)‖ ≤ ‖T‖ := by
    simpa [b.orthonormal.1 i] using T.le_opNorm (b i)
  have hsq : ‖T (b i)‖ ^ 2 ≤ ‖T‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  calc
    c i * ‖T (b i)‖ ^ 2 ≤ c i * ‖T‖ ^ 2 := mul_le_mul_of_nonneg_left hsq (hc_nonneg i)
    _ = ‖T‖ ^ 2 * c i := by ring

/-- Trace-class quadratic inequality used in Proposition 4.2:
$\sum_i c_i \|T b_i\|^2 \le \|T\|^2 \sum_i c_i$ for $c_i \ge 0$ summable. -/
theorem tsum_mul_norm_sq_le_opNorm_sq_mul_tsum (b : HilbertBasis ι ℝ X) {c : ι → ℝ}
    (hc_nonneg : ∀ i, 0 ≤ c i) (hc_sum : Summable c) (T : X →L[ℝ] H) :
    ∑' i, c i * ‖T (b i)‖ ^ 2 ≤ ‖T‖ ^ 2 * ∑' i, c i := by
  rw [← tsum_mul_left]
  refine (summable_mul_norm_sq_of_summable b hc_nonneg hc_sum T).tsum_le_tsum
    (fun i ↦ ?_) (hc_sum.mul_left (‖T‖ ^ 2))
  have hnorm : ‖T (b i)‖ ≤ ‖T‖ := by
    simpa [b.orthonormal.1 i] using T.le_opNorm (b i)
  have hsq : ‖T (b i)‖ ^ 2 ≤ ‖T‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  calc
    c i * ‖T (b i)‖ ^ 2 ≤ c i * ‖T‖ ^ 2 := mul_le_mul_of_nonneg_left hsq (hc_nonneg i)
    _ = ‖T‖ ^ 2 * c i := by ring

end TraceClassBound

/-! ### Cylindrical White Noise and Trace-Norm Variance Identity -/

section CylindricalWhiteNoise

/-- Cylindrical white noise $\xi_{j,k}$ ($j \in \mathbb{N}$, $k \in \iota_Y$) with innovation
variance $\gamma^2$ under probability measure $P$:
1. Every coordinate `ξ j k` belongs to $L^2(P)$ with mean $0$, and
2. Distinct `(j, k)` coordinates are uncorrelated with variance $\gamma^2$.

Unlike a $Y$-valued process, cylindrical white noise exists on separable Hilbert spaces of any
dimension (finite or infinite) and acts on Hilbert--Schmidt operators $L : Y \toL[\mathbb{R}] H$
as an $L^2(P; H)$-convergent series (`whiteNoiseApply`). -/
def IsCylindricalWhiteNoise {ιY Ω : Type*} [MeasurableSpace Ω]
    (ξ : ℕ → ιY → Ω → ℝ) (γ : ℝ) (P : Measure Ω) : Prop :=
  (∀ (j : ℕ) (k : ιY), MemLp (ξ j k) 2 P) ∧
    (∀ (j : ℕ) (k : ιY), ∫ ω, ξ j k ω ∂P = 0) ∧
    (∀ (j₁ j₂ : ℕ) (k₁ k₂ : ιY),
      ∫ ω, ξ j₁ k₁ ω * ξ j₂ k₂ ω ∂P = by
        classical
        exact if j₁ = j₂ ∧ k₁ = k₂ then γ ^ 2 else 0)

/-- Definitional unfolding of `IsCylindricalWhiteNoise`. -/
lemma isCylindricalWhiteNoise_def {ιY Ω : Type*} [MeasurableSpace Ω]
    (ξ : ℕ → ιY → Ω → ℝ) (γ : ℝ) (P : Measure Ω) :
    IsCylindricalWhiteNoise ξ γ P =
      ((∀ (j : ℕ) (k : ιY), MemLp (ξ j k) 2 P) ∧
        (∀ (j : ℕ) (k : ιY), ∫ ω, ξ j k ω ∂P = 0) ∧
        (∀ (j₁ j₂ : ℕ) (k₁ k₂ : ιY),
          ∫ ω, ξ j₁ k₁ ω * ξ j₂ k₂ ω ∂P = by
            classical
            exact if j₁ = j₂ ∧ k₁ = k₂ then γ ^ 2 else 0)) :=
  rfl

/-- Unfolding equivalence characterizing `IsCylindricalWhiteNoise`. -/
lemma isCylindricalWhiteNoise_iff {ιY Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → ιY → Ω → ℝ} {γ : ℝ} {P : Measure Ω} :
    IsCylindricalWhiteNoise ξ γ P ↔
      (∀ (j : ℕ) (k : ιY), MemLp (ξ j k) 2 P) ∧
        (∀ (j : ℕ) (k : ιY), ∫ ω, ξ j k ω ∂P = 0) ∧
        (∀ (j₁ j₂ : ℕ) (k₁ k₂ : ιY),
          ∫ ω, ξ j₁ k₁ ω * ξ j₂ k₂ ω ∂P = by
            classical
            exact if j₁ = j₂ ∧ k₁ = k₂ then γ ^ 2 else 0) :=
  Iff.rfl

/-- Variance parameter $\gamma^2 \in \mathbb{R}_{\ge 0}$ for cylindrical Gaussian white noise. -/
def cylindricalNoiseVar (γ : ℝ) : ℝ≥0 :=
  ⟨γ ^ 2, sq_nonneg γ⟩

/-- Canonical infinite-product Gaussian measure $\bigotimes_{(j, k) \in \mathbb{N} \times \iota_Y}
\mathcal{N}(0, \gamma^2)$ realizing cylindrical white noise for any index type $\iota_Y$ and
noise amplitude $\gamma \in \mathbb{R}$. -/
noncomputable def cylindricalGaussianMeasure (ιY : Type*) (γ : ℝ) : Measure (ℕ × ιY → ℝ) :=
  Measure.infinitePi (fun _ : ℕ × ιY ↦ gaussianReal 0 (cylindricalNoiseVar γ))

/-- `cylindricalGaussianMeasure ιY γ` is a probability measure. -/
instance instIsProbabilityMeasureCylindricalGaussianMeasure (ιY : Type*) (γ : ℝ) :
    IsProbabilityMeasure (cylindricalGaussianMeasure ιY γ) := by
  change IsProbabilityMeasure
    (Measure.infinitePi (fun _ : ℕ × ιY ↦ gaussianReal 0 (cylindricalNoiseVar γ)))
  infer_instance

/-- The coordinate process `(j, k, ω) ↦ ω (j, k)` under `cylindricalGaussianMeasure ιY γ`
satisfies `IsCylindricalWhiteNoise` for every index type `ιY` and every `γ : ℝ`. -/
theorem isCylindricalWhiteNoise_cylindricalGaussianMeasure (ιY : Type*) (γ : ℝ) :
    IsCylindricalWhiteNoise (fun (j : ℕ) (k : ιY) (ω : ℕ × ιY → ℝ) ↦ ω (j, k)) γ
      (cylindricalGaussianMeasure ιY γ) := by
  let μ : Measure (ℕ × ιY → ℝ) := cylindricalGaussianMeasure ιY γ
  have hmap : ∀ p : ℕ × ιY,
      μ.map (fun ω : ℕ × ιY → ℝ ↦ ω p) = gaussianReal 0 (cylindricalNoiseVar γ) := fun p ↦
    Measure.infinitePi_map_eval (fun _ : ℕ × ιY ↦ gaussianReal 0 (cylindricalNoiseVar γ)) p
  have hL2 : ∀ (j : ℕ) (k : ιY), MemLp (fun ω : ℕ × ιY → ℝ ↦ ω (j, k)) 2 μ := by
    intro j k
    have hmem : MemLp id (2 : ℝ≥0) (gaussianReal 0 (cylindricalNoiseVar γ)) :=
      memLp_id_gaussianReal 2
    rw [← hmap (j, k)] at hmem
    exact (memLp_map_measure_iff hmem.aestronglyMeasurable
      (measurable_pi_apply (j, k)).aemeasurable).mp hmem
  have hmean : ∀ (j : ℕ) (k : ιY), ∫ ω, ω (j, k) ∂μ = 0 := by
    intro j k
    have hint :
        ∫ ω, ω (j, k) ∂μ = ∫ x, x ∂(μ.map (fun ω : ℕ × ιY → ℝ ↦ ω (j, k))) :=
      (integral_map (φ := fun ω : ℕ × ιY → ℝ ↦ ω (j, k)) (f := fun x : ℝ ↦ x)
        (measurable_pi_apply (j, k)).aemeasurable measurable_id'.aestronglyMeasurable).symm
    rw [hint, hmap (j, k), integral_id_gaussianReal]
  have hind : iIndepFun (fun (p : ℕ × ιY) (ω : ℕ × ιY → ℝ) ↦ ω p) μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ × ιY ↦ gaussianReal 0 (cylindricalNoiseVar γ))
      (X := fun _ : ℕ × ιY ↦ id) (fun _ ↦ measurable_id)
  refine ⟨hL2, hmean, fun j₁ j₂ k₁ k₂ ↦ ?_⟩
  classical
  split_ifs with heq
  · rcases heq with ⟨rfl, rfl⟩
    have hv := variance_eq_sub (hL2 j₁ k₁)
    have hvar : Var[fun ω : ℕ × ιY → ℝ ↦ ω (j₁, k₁); μ] = γ ^ 2 := by
      rw [← variance_id_map (measurable_pi_apply (j₁, k₁)).aemeasurable,
        hmap (j₁, k₁), variance_id_gaussianReal]
      rfl
    rw [hvar, hmean j₁ k₁] at hv
    simp only [Pi.pow_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero] at hv
    simpa only [μ, sq] using hv.symm
  · have hp : (j₁, k₁) ≠ (j₂, k₂) := fun h ↦ heq ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    have hc := covariance_eq_sub (hL2 j₁ k₁) (hL2 j₂ k₂)
    have hcov0 : cov[fun ω : ℕ × ιY → ℝ ↦ ω (j₁, k₁), fun ω : ℕ × ιY → ℝ ↦ ω (j₂, k₂); μ] = 0 :=
      (hind.indepFun hp).covariance_eq_zero (hL2 j₁ k₁) (hL2 j₂ k₂)
    rw [hcov0, hmean j₁ k₁, hmean j₂ k₂, zero_mul, sub_zero] at hc
    simpa only [μ, Pi.mul_apply] using hc.symm

section WhiteNoiseApply

variable {ιY Y H Ω : Type*}
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Ω]

/-- Finite basis truncation $\sum_{k \in s} \xi_{j,k}(\omega) L(b_{Y,k})$ of a bounded operator
$L : Y \toL[\mathbb{R}] H$ acting on cylindrical white noise. -/
noncomputable def whiteNoiseFinSum (bY : HilbertBasis ιY ℝ Y) (L : Y →L[ℝ] H)
    (ξ : ℕ → ιY → Ω → ℝ) (j : ℕ) (s : Finset ιY) (ω : Ω) : H :=
  ∑ k ∈ s, ξ j k ω • L (bY k)

lemma memLp_whiteNoiseFinSum {P : Measure Ω} {ξ : ℕ → ιY → Ω → ℝ} {γ : ℝ}
    (hξ : IsCylindricalWhiteNoise ξ γ P) (bY : HilbertBasis ιY ℝ Y) (L : Y →L[ℝ] H)
    (j : ℕ) (s : Finset ιY) :
    MemLp (whiteNoiseFinSum bY L ξ j s) 2 P := by
  classical
  unfold whiteNoiseFinSum
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s' ha ih
    have heq : (fun ω ↦ ∑ k ∈ insert a s', ξ j k ω • L (bY k)) =
        fun ω ↦ ξ j a ω • L (bY a) + ∑ k ∈ s', ξ j k ω • L (bY k) :=
      funext fun ω ↦ Finset.sum_insert ha
    rw [heq]
    have ha_mem : MemLp (fun ω ↦ ξ j a ω • L (bY a)) 2 P :=
      (hξ.1 j a).of_le_mul ((hξ.1 j a).aestronglyMeasurable.smul_const (L (bY a)))
        (ae_of_all _ fun ω ↦ by rw [norm_smul, mul_comm])
    exact ha_mem.add ih

/-- $L^2(P; H)$ class of the finite basis truncation `whiteNoiseFinSum`. -/
noncomputable def whiteNoiseFinLp {P : Measure Ω} {ξ : ℕ → ιY → Ω → ℝ} {γ : ℝ}
    (hξ : IsCylindricalWhiteNoise ξ γ P) (bY : HilbertBasis ιY ℝ Y) (L : Y →L[ℝ] H)
    (j : ℕ) (s : Finset ιY) : Lp H 2 P :=
  (memLp_whiteNoiseFinSum hξ bY L j s).toLp (whiteNoiseFinSum bY L ξ j s)

lemma inner_whiteNoiseFinLp {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → ιY → Ω → ℝ} {γ : ℝ} (hξ : IsCylindricalWhiteNoise ξ γ P)
    (bY : HilbertBasis ιY ℝ Y) (L₁ L₂ : Y →L[ℝ] H)
    (j₁ j₂ : ℕ) (s₁ s₂ : Finset ιY) :
    ⟪whiteNoiseFinLp hξ bY L₁ j₁ s₁, whiteNoiseFinLp hξ bY L₂ j₂ s₂⟫ = by
      classical
      exact if j₁ = j₂ then γ ^ 2 * ∑ k ∈ s₁ ∩ s₂, ⟪L₁ (bY k), L₂ (bY k)⟫ else 0 := by
  classical
  rw [L2.inner_def]
  have hae :
      (fun ω ↦ ⟪(whiteNoiseFinLp hξ bY L₁ j₁ s₁ : Ω → H) ω,
        (whiteNoiseFinLp hξ bY L₂ j₂ s₂ : Ω → H) ω⟫) =ᵐ[P]
      (fun ω ↦ ⟪whiteNoiseFinSum bY L₁ ξ j₁ s₁ ω, whiteNoiseFinSum bY L₂ ξ j₂ s₂ ω⟫) := by
    filter_upwards [(memLp_whiteNoiseFinSum hξ bY L₁ j₁ s₁).coeFn_toLp,
      (memLp_whiteNoiseFinSum hξ bY L₂ j₂ s₂).coeFn_toLp] with ω h1 h2
    dsimp only [whiteNoiseFinLp]
    rw [h1, h2]
  rw [integral_congr_ae hae]
  have hexpand : ∀ ω : Ω,
      ⟪whiteNoiseFinSum bY L₁ ξ j₁ s₁ ω, whiteNoiseFinSum bY L₂ ξ j₂ s₂ ω⟫ =
        ∑ k₁ ∈ s₁, ∑ k₂ ∈ s₂, (ξ j₁ k₁ ω * ξ j₂ k₂ ω) * ⟪L₁ (bY k₁), L₂ (bY k₂)⟫ := by
    intro ω
    simp only [whiteNoiseFinSum, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
    ring
  simp_rw [hexpand]
  have hint_sum : ∀ (u : Finset ιY) (f : ιY → Ω → ℝ),
      (∀ k ∈ u, Integrable (f k) P) → Integrable (fun ω ↦ ∑ k ∈ u, f k ω) P := by
    intro u f
    refine Finset.induction_on u ?_ ?_
    · intro _; simp
    · intro a u' ha ih hf
      have heq : (fun ω ↦ ∑ k ∈ insert a u', f k ω) = fun ω ↦ f a ω + ∑ k ∈ u', f k ω :=
        funext fun ω ↦ Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a u')).add
        (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))
  have hint_sum_eq : ∀ (u : Finset ιY) (f : ιY → Ω → ℝ),
      (∀ k ∈ u, Integrable (f k) P) → ∫ ω, ∑ k ∈ u, f k ω ∂P = ∑ k ∈ u, ∫ ω, f k ω ∂P := by
    intro u f
    refine Finset.induction_on u ?_ ?_
    · intro _; simp
    · intro a u' ha ih hf
      have heq : (fun ω ↦ ∑ k ∈ insert a u', f k ω) = fun ω ↦ f a ω + ∑ k ∈ u', f k ω :=
        funext fun ω ↦ Finset.sum_insert ha
      rw [heq, Finset.sum_insert ha,
        integral_add (hf a (Finset.mem_insert_self a u'))
          (hint_sum u' f fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)),
        ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]
  have hint_prod : ∀ (k₁ k₂ : ιY),
      Integrable (fun ω ↦ (ξ j₁ k₁ ω * ξ j₂ k₂ ω) * ⟪L₁ (bY k₁), L₂ (bY k₂)⟫) P :=
    fun k₁ k₂ ↦ ((hξ.1 j₁ k₁).integrable_mul (hξ.1 j₂ k₂)).mul_const _
  rw [hint_sum_eq s₁ _ fun k₁ _ ↦ hint_sum s₂ _ fun k₂ _ ↦ hint_prod k₁ k₂]
  have hinner_eq : ∀ k₁ : ιY,
      ∫ ω, (∑ k₂ ∈ s₂, (ξ j₁ k₁ ω * ξ j₂ k₂ ω) * ⟪L₁ (bY k₁), L₂ (bY k₂)⟫) ∂P =
        ∑ k₂ ∈ s₂, (∫ ω, ξ j₁ k₁ ω * ξ j₂ k₂ ω ∂P) * ⟪L₁ (bY k₁), L₂ (bY k₂)⟫ := fun k₁ ↦ by
    rw [hint_sum_eq s₂ _ fun k₂ _ ↦ hint_prod k₁ k₂]
    refine Finset.sum_congr rfl fun k₂ _ ↦ integral_mul_const _ _
  simp_rw [hinner_eq]
  have hcov_eq := hξ.2.2 j₁ j₂
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [↓reduceIte, Finset.mul_sum]
    have hrow : ∀ k₁ ∈ s₁,
        (∑ k₂ ∈ s₂, (∫ ω, ξ j₁ k₁ ω * ξ j₁ k₂ ω ∂P) * ⟪L₁ (bY k₁), L₂ (bY k₂)⟫) =
          if k₁ ∈ s₂ then γ ^ 2 * ⟪L₁ (bY k₁), L₂ (bY k₁)⟫ else 0 := by
      intro k₁ _
      by_cases hk1 : k₁ ∈ s₂
      · simp only [hk1, ↓reduceIte]
        rw [Finset.sum_eq_single k₁]
        · rw [hcov_eq k₁ k₁]; simp
        · intro k₂ _ hk21
          rw [hcov_eq k₁ k₂]
          simp [Ne.symm hk21]
        · intro hk1_not
          exact absurd hk1 hk1_not
      · simp only [hk1, ↓reduceIte]
        refine Finset.sum_eq_zero fun k₂ hk2 ↦ ?_
        have hne : k₁ ≠ k₂ := fun h ↦ hk1 (h ▸ hk2)
        rw [hcov_eq k₁ k₂]
        simp [hne]
    rw [Finset.sum_congr rfl hrow, ← Finset.sum_filter]
    congr 1
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun k₁ _ ↦ Finset.sum_eq_zero fun k₂ _ ↦ ?_
    rw [hcov_eq k₁ k₂]
    simp [hj]

lemma norm_sq_whiteNoiseFinLp {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → ιY → Ω → ℝ} {γ : ℝ} (hξ : IsCylindricalWhiteNoise ξ γ P)
    (bY : HilbertBasis ιY ℝ Y) (L : Y →L[ℝ] H) (j : ℕ) (s : Finset ιY) :
    ‖whiteNoiseFinLp hξ bY L j s‖ ^ 2 = γ ^ 2 * ∑ k ∈ s, ‖L (bY k)‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, inner_whiteNoiseFinLp hξ bY L L j j s s]
  simp only [↓reduceIte, Finset.inter_self, real_inner_self_eq_norm_sq]

lemma norm_sq_whiteNoiseFinLp_sub {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → ιY → Ω → ℝ} {γ : ℝ} (hξ : IsCylindricalWhiteNoise ξ γ P)
    (bY : HilbertBasis ιY ℝ Y) (L : Y →L[ℝ] H) (j : ℕ) (s₁ s₂ : Finset ιY) :
    ‖whiteNoiseFinLp hξ bY L j s₁ - whiteNoiseFinLp hξ bY L j s₂‖ ^ 2 = by
      classical
      exact γ ^ 2 * (∑ k ∈ s₁ \ s₂, ‖L (bY k)‖ ^ 2 + ∑ k ∈ s₂ \ s₁, ‖L (bY k)‖ ^ 2) := by
  classical
  rw [norm_sub_sq_real, norm_sq_whiteNoiseFinLp, norm_sq_whiteNoiseFinLp,
    inner_whiteNoiseFinLp hξ bY L L j j s₁ s₂]
  simp only [↓reduceIte, real_inner_self_eq_norm_sq]
  have h1 : ∑ k ∈ s₁, ‖L (bY k)‖ ^ 2 =
      ∑ k ∈ s₁ \ s₂, ‖L (bY k)‖ ^ 2 + ∑ k ∈ s₁ ∩ s₂, ‖L (bY k)‖ ^ 2 := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter s₁ s₂), Finset.sdiff_union_inter]
  have h2 : ∑ k ∈ s₂, ‖L (bY k)‖ ^ 2 =
      ∑ k ∈ s₂ \ s₁, ‖L (bY k)‖ ^ 2 + ∑ k ∈ s₂ ∩ s₁, ‖L (bY k)‖ ^ 2 := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter s₂ s₁), Finset.sdiff_union_inter]
  rw [h1, h2, Finset.inter_comm s₂ s₁]
  ring

/-- $L^2(P; H)$-limit of the finite basis truncations of $L \xi_j$ for a Hilbert--Schmidt
operator $L : Y \toL[\mathbb{R}] H$. -/
noncomputable def whiteNoiseLp (P : Measure Ω) (bY : HilbertBasis ιY ℝ Y) (L : Y →L[ℝ] H)
    (ξ : ℕ → ιY → Ω → ℝ) (j : ℕ) : Lp H 2 P := by
  classical
  exact limUnder Filter.atTop (fun s : Finset ιY ↦
    if hmem : MemLp (whiteNoiseFinSum bY L ξ j s) 2 P then
      hmem.toLp (whiteNoiseFinSum bY L ξ j s)
    else 0)

/-- Pointwise representative $\Omega \to H$ of the $L^2(P; H)$-limit $L \xi_j$ for a
Hilbert--Schmidt operator $L : Y \toL[\mathbb{R}] H$ acting on cylindrical white noise $\xi$. -/
noncomputable def whiteNoiseApply (P : Measure Ω) (bY : HilbertBasis ιY ℝ Y) (L : Y →L[ℝ] H)
    (ξ : ℕ → ιY → Ω → ℝ) (j : ℕ) : Ω → H :=
  (whiteNoiseLp P bY L ξ j : Ω → H)

lemma memLp_whiteNoiseApply (P : Measure Ω) (bY : HilbertBasis ιY ℝ Y) (L : Y →L[ℝ] H)
    (ξ : ℕ → ιY → Ω → ℝ) (j : ℕ) :
    MemLp (whiteNoiseApply P bY L ξ j) 2 P :=
  Lp.memLp (whiteNoiseLp P bY L ξ j)

variable [CompleteSpace H]

lemma tendsto_whiteNoiseFinLp {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → ιY → Ω → ℝ} {γ : ℝ} (hξ : IsCylindricalWhiteNoise ξ γ P)
    (bY : HilbertBasis ιY ℝ Y) {L : Y →L[ℝ] H}
    (hL : Summable fun k : ιY ↦ ‖L (bY k)‖ ^ 2) (j : ℕ) :
    Tendsto (fun s : Finset ιY ↦ whiteNoiseFinLp hξ bY L j s)
      Filter.atTop (nhds (whiteNoiseLp P bY L ξ j)) := by
  classical
  have hfn :
      (fun s : Finset ιY ↦
        if hmem : MemLp (whiteNoiseFinSum bY L ξ j s) 2 P then
          hmem.toLp (whiteNoiseFinSum bY L ξ j s)
        else 0) =
      fun s : Finset ιY ↦ whiteNoiseFinLp hξ bY L j s := by
    ext s
    split_ifs with hmem
    · rfl
    · exact absurd (memLp_whiteNoiseFinSum hξ bY L j s) hmem
  have hcauchy :
      Cauchy (Filter.map (fun s : Finset ιY ↦ whiteNoiseFinLp hξ bY L j s) Filter.atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
    let δ : ℝ := (ε / 2) ^ 2 / (2 * γ ^ 2 + 1)
    have hδ : 0 < δ := div_pos (sq_pos_of_pos (half_pos hε)) (by positivity)
    obtain ⟨s₁, hs₁⟩ := (Metric.tendsto_atTop.mp hL.hasSum) δ hδ
    refine ⟨Metric.ball (whiteNoiseFinLp hξ bY L j s₁) (ε / 2), ?_, ?_⟩
    · rw [Filter.mem_map, Filter.mem_atTop_sets]
      refine ⟨s₁, fun s hs ↦ ?_⟩
      change whiteNoiseFinLp hξ bY L j s ∈ Metric.ball (whiteNoiseFinLp hξ bY L j s₁) (ε / 2)
      rw [Metric.mem_ball, dist_eq_norm]
      have hnorm_sq : ‖whiteNoiseFinLp hξ bY L j s - whiteNoiseFinLp hξ bY L j s₁‖ ^ 2 ≤
          γ ^ 2 * (2 * δ) := by
        rw [norm_sq_whiteNoiseFinLp_sub]
        have hs₁s : s₁ \ s = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hs
        rw [hs₁s, Finset.sum_empty, add_zero]
        have hdiff : ∑ k ∈ s \ s₁, ‖L (bY k)‖ ^ 2 =
            ∑ k ∈ s, ‖L (bY k)‖ ^ 2 - ∑ k ∈ s₁, ‖L (bY k)‖ ^ 2 := by
          have hsum := (Finset.sum_union (f := fun k ↦ ‖L (bY k)‖ ^ 2)
            (Finset.disjoint_sdiff_inter s s₁)).symm
          rw [Finset.sdiff_union_inter, Finset.inter_eq_right.mpr hs] at hsum
          linarith
        have hdist1 := hs₁ s hs
        have hdist2 := hs₁ s₁ Finset.Subset.rfl
        rw [Real.dist_eq, abs_sub_lt_iff] at hdist1 hdist2
        have hle : ∑ k ∈ s \ s₁, ‖L (bY k)‖ ^ 2 ≤ 2 * δ := by linarith
        exact mul_le_mul_of_nonneg_left hle (sq_nonneg γ)
      have hsq_lt :
          ‖whiteNoiseFinLp hξ bY L j s - whiteNoiseFinLp hξ bY L j s₁‖ ^ 2 < (ε / 2) ^ 2 := by
        have h2δ : γ ^ 2 * (2 * δ) < (ε / 2) ^ 2 := by
          dsimp only [δ]
          have hden : 0 < 2 * γ ^ 2 + 1 := by positivity
          have hnum : γ ^ 2 * (2 * (ε / 2) ^ 2) < (ε / 2) ^ 2 * (2 * γ ^ 2 + 1) := by
            nlinarith [sq_nonneg (ε / 2)]
          rw [← mul_assoc, mul_div_assoc', div_lt_iff₀ hden]
          linarith
        linarith
      nlinarith [norm_nonneg (whiteNoiseFinLp hξ bY L j s - whiteNoiseFinLp hξ bY L j s₁)]
    · intro x hx y hy
      exact (dist_triangle_right x y (whiteNoiseFinLp hξ bY L j s₁)).trans_lt
        (by linarith [Metric.mem_ball.mp hx, Metric.mem_ball.mp hy])
  rw [whiteNoiseLp, hfn]
  exact tendsto_nhds_limUnder (CompleteSpace.complete hcauchy)

theorem norm_sq_whiteNoiseLp {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → ιY → Ω → ℝ} {γ : ℝ} (hξ : IsCylindricalWhiteNoise ξ γ P)
    (bY : HilbertBasis ιY ℝ Y) {L : Y →L[ℝ] H}
    (hL : Summable fun k : ιY ↦ ‖L (bY k)‖ ^ 2) (j : ℕ) :
    ‖whiteNoiseLp P bY L ξ j‖ ^ 2 = γ ^ 2 * ∑' k : ιY, ‖L (bY k)‖ ^ 2 := by
  have ht1 : Tendsto (fun s : Finset ιY ↦ ‖whiteNoiseFinLp hξ bY L j s‖ ^ 2)
      Filter.atTop (nhds (‖whiteNoiseLp P bY L ξ j‖ ^ 2)) :=
    ((tendsto_whiteNoiseFinLp hξ bY hL j).norm).pow 2
  have ht2 : Tendsto (fun s : Finset ιY ↦ γ ^ 2 * ∑ k ∈ s, ‖L (bY k)‖ ^ 2)
      Filter.atTop (nhds (γ ^ 2 * ∑' k : ιY, ‖L (bY k)‖ ^ 2)) :=
    hL.hasSum.const_mul (γ ^ 2)
  have heq : (fun s : Finset ιY ↦ ‖whiteNoiseFinLp hξ bY L j s‖ ^ 2) =
      fun s : Finset ιY ↦ γ ^ 2 * ∑ k ∈ s, ‖L (bY k)‖ ^ 2 :=
    funext fun s ↦ norm_sq_whiteNoiseFinLp hξ bY L j s
  rw [heq] at ht1
  exact tendsto_nhds_unique ht1 ht2

/-- Trace-norm variance identity for a Hilbert--Schmidt operator acting on cylindrical white
noise: $\mathbb{E}[\|L \xi_j\|^2] = \gamma^2 \sum_k \|L b_{Y,k}\|^2$. -/
theorem integral_norm_sq_whiteNoiseApply {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → ιY → Ω → ℝ} {γ : ℝ} (hξ : IsCylindricalWhiteNoise ξ γ P)
    (bY : HilbertBasis ιY ℝ Y) {L : Y →L[ℝ] H}
    (hL : Summable fun k : ιY ↦ ‖L (bY k)‖ ^ 2) (j : ℕ) :
    ∫ ω, ‖whiteNoiseApply P bY L ξ j ω‖ ^ 2 ∂P = γ ^ 2 * ∑' k : ιY, ‖L (bY k)‖ ^ 2 := by
  have hinner : ‖whiteNoiseLp P bY L ξ j‖ ^ 2 = ∫ ω, ‖whiteNoiseApply P bY L ξ j ω‖ ^ 2 ∂P := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [whiteNoiseApply, real_inner_self_eq_norm_sq]
  rw [← hinner, norm_sq_whiteNoiseLp hξ bY hL j]

lemma inner_whiteNoiseLp_of_ne {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → ιY → Ω → ℝ} {γ : ℝ} (hξ : IsCylindricalWhiteNoise ξ γ P)
    (bY : HilbertBasis ιY ℝ Y) {L₁ L₂ : Y →L[ℝ] H}
    (hL₁ : Summable fun k : ιY ↦ ‖L₁ (bY k)‖ ^ 2)
    (hL₂ : Summable fun k : ιY ↦ ‖L₂ (bY k)‖ ^ 2)
    {j₁ j₂ : ℕ} (hjne : j₁ ≠ j₂) :
    ⟪whiteNoiseLp P bY L₁ ξ j₁, whiteNoiseLp P bY L₂ ξ j₂⟫ = 0 := by
  have ht1 : Tendsto (fun s : Finset ιY ↦
      ⟪whiteNoiseFinLp hξ bY L₁ j₁ s, whiteNoiseFinLp hξ bY L₂ j₂ s⟫)
      Filter.atTop (nhds ⟪whiteNoiseLp P bY L₁ ξ j₁, whiteNoiseLp P bY L₂ ξ j₂⟫) :=
    (tendsto_whiteNoiseFinLp hξ bY hL₁ j₁).inner (tendsto_whiteNoiseFinLp hξ bY hL₂ j₂)
  have heq : (fun s : Finset ιY ↦
      ⟪whiteNoiseFinLp hξ bY L₁ j₁ s, whiteNoiseFinLp hξ bY L₂ j₂ s⟫) = fun _ ↦ (0 : ℝ) := by
    ext s
    rw [inner_whiteNoiseFinLp hξ bY L₁ L₂ j₁ j₂ s s]
    simp [hjne]
  rw [heq] at ht1
  exact tendsto_nhds_unique ht1 tendsto_const_nhds

/-- Cross-time orthogonality for Hilbert--Schmidt operators applied to cylindrical white noise
at distinct time steps $j_1 \ne j_2$. -/
theorem integral_inner_whiteNoiseApply_of_ne {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → ιY → Ω → ℝ} {γ : ℝ} (hξ : IsCylindricalWhiteNoise ξ γ P)
    (bY : HilbertBasis ιY ℝ Y) {L₁ L₂ : Y →L[ℝ] H}
    (hL₁ : Summable fun k : ιY ↦ ‖L₁ (bY k)‖ ^ 2)
    (hL₂ : Summable fun k : ιY ↦ ‖L₂ (bY k)‖ ^ 2)
    {j₁ j₂ : ℕ} (hjne : j₁ ≠ j₂) :
    ∫ ω, ⟪whiteNoiseApply P bY L₁ ξ j₁ ω, whiteNoiseApply P bY L₂ ξ j₂ ω⟫ ∂P = 0 := by
  have hinner := inner_whiteNoiseLp_of_ne hξ bY hL₁ hL₂ hjne
  rwa [L2.inner_def] at hinner

/-- Orthogonal variance expansion for a finite sum of Hilbert--Schmidt operators applied to
i.i.d. cylindrical white noise:
$$\mathbb{E}\left[\left\|\sum_{j=1}^n L_j \xi_j\right\|^2\right] =
  \gamma^2 \sum_{j=1}^n \sum_k \|L_j b_{Y,k}\|^2.$$ -/
theorem integral_norm_sq_sum_whiteNoiseApply {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → ιY → Ω → ℝ} {γ : ℝ} (hξ : IsCylindricalWhiteNoise ξ γ P)
    (bY : HilbertBasis ιY ℝ Y) (L : ℕ → (Y →L[ℝ] H)) (n : ℕ)
    (hL : ∀ j ∈ Finset.Icc 1 n, Summable fun k : ιY ↦ ‖L j (bY k)‖ ^ 2) :
    ∫ ω, ‖∑ j ∈ Finset.Icc 1 n, whiteNoiseApply P bY (L j) ξ j ω‖ ^ 2 ∂P =
      γ ^ 2 * ∑ j ∈ Finset.Icc 1 n, ∑' k : ιY, ‖L j (bY k)‖ ^ 2 := by
  have hae_sum :
      (fun ω ↦
        ‖((∑ j ∈ Finset.Icc 1 n, whiteNoiseLp P bY (L j) ξ j : Lp H 2 P) : Ω → H) ω‖ ^ 2) =ᵐ[P]
      (fun ω ↦ ‖∑ j ∈ Finset.Icc 1 n, whiteNoiseApply P bY (L j) ξ j ω‖ ^ 2) := by
    have hsum_fn :
        ∀ (s : Finset ℕ),
          ((∑ j ∈ s, whiteNoiseLp P bY (L j) ξ j : Lp H 2 P) : Ω → H) =ᵐ[P]
            fun ω ↦ ∑ j ∈ s, whiteNoiseApply P bY (L j) ξ j ω := by
      intro s
      classical
      refine Finset.induction_on s ?_ ?_
      · filter_upwards [Lp.coeFn_zero H 2 P] with ω hω
        simp only [Finset.sum_empty, hω, Pi.zero_apply]
      · intro a s' ha ih
        filter_upwards [Lp.coeFn_add (whiteNoiseLp P bY (L a) ξ a)
          (∑ j ∈ s', whiteNoiseLp P bY (L j) ξ j), ih] with ω hadd hs'
        simp only [Finset.sum_insert ha, Pi.add_apply, hadd, hs', whiteNoiseApply]
    filter_upwards [hsum_fn (Finset.Icc 1 n)] with ω hω
    rw [hω]
  rw [← integral_congr_ae hae_sum]
  have hnorm_lp :
      ∫ ω, ‖((∑ j ∈ Finset.Icc 1 n, whiteNoiseLp P bY (L j) ξ j : Lp H 2 P) : Ω → H) ω‖ ^ 2 ∂P =
        ‖∑ j ∈ Finset.Icc 1 n, whiteNoiseLp P bY (L j) ξ j‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  rw [hnorm_lp]
  have horth : ∀ (s : Finset ℕ),
      (∀ j ∈ s, Summable fun k : ιY ↦ ‖L j (bY k)‖ ^ 2) →
        ‖∑ j ∈ s, whiteNoiseLp P bY (L j) ξ j‖ ^ 2 =
          γ ^ 2 * ∑ j ∈ s, ∑' k : ιY, ‖L j (bY k)‖ ^ 2 := by
    intro s
    classical
    refine Finset.induction_on s ?_ ?_
    · intro _; simp
    · intro a s' ha ih hs
      rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq_real, mul_add]
      have hcross : ⟪whiteNoiseLp P bY (L a) ξ a, ∑ j ∈ s', whiteNoiseLp P bY (L j) ξ j⟫ = 0 := by
        rw [inner_sum]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hne : a ≠ j := fun h ↦ ha (h ▸ hj)
        exact inner_whiteNoiseLp_of_ne hξ bY
          (hs a (Finset.mem_insert_self a s')) (hs j (Finset.mem_insert_of_mem hj)) hne
      rw [hcross, mul_zero, add_zero,
        norm_sq_whiteNoiseLp hξ bY (hs a (Finset.mem_insert_self a s')) a,
        ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)]
  exact horth (Finset.Icc 1 n) hL

/-- Almost-sure commutation of a bounded linear operator `M : H →L[ℝ] H'` with `whiteNoiseApply`. -/
theorem whiteNoiseApply_comp_ae {P : Measure Ω} [IsProbabilityMeasure P]
    {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    {ξ : ℕ → ιY → Ω → ℝ} {γ : ℝ} (hξ : IsCylindricalWhiteNoise ξ γ P)
    (bY : HilbertBasis ιY ℝ Y) {L : Y →L[ℝ] H}
    (hL : Summable fun k : ιY ↦ ‖L (bY k)‖ ^ 2) (M : H →L[ℝ] H') (j : ℕ) :
    ∀ᵐ ω ∂P, M (whiteNoiseApply P bY L ξ j ω) = whiteNoiseApply P bY (M.comp L) ξ j ω := by
  have hML : Summable fun k : ιY ↦ ‖(M.comp L) (bY k)‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (hL.mul_left (‖M‖ ^ 2))
    have h1 : ‖(M.comp L) (bY k)‖ ≤ ‖M‖ * ‖L (bY k)‖ := M.le_opNorm (L (bY k))
    have h2 : ‖(M.comp L) (bY k)‖ ^ 2 ≤ (‖M‖ * ‖L (bY k)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith [show (‖M‖ * ‖L (bY k)‖) ^ 2 = ‖M‖ ^ 2 * ‖L (bY k)‖ ^ 2 by ring]
  have hmem_M : MemLp (M ∘ whiteNoiseApply P bY L ξ j) 2 P :=
    ContinuousLinearMap.comp_memLp' M (memLp_whiteNoiseApply P bY L ξ j)
  let Φ : Lp H 2 P → Lp H' 2 P := fun f ↦
    (ContinuousLinearMap.comp_memLp' M (Lp.memLp f)).toLp (M ∘ (f : Ω → H))
  have hΦ_cont : Continuous Φ := by
    rw [Metric.continuous_iff]
    intro f ε hε
    refine ⟨ε / (‖M‖ + 1), div_pos hε (by positivity), fun g hfg ↦ ?_⟩
    have hae_diff :
        ((Φ g - Φ f : Lp H' 2 P) : Ω → H') =ᵐ[P]
          fun ω ↦ M (((g - f : Lp H 2 P) : Ω → H) ω) := by
      filter_upwards [Lp.coeFn_sub (Φ g) (Φ f),
        (ContinuousLinearMap.comp_memLp' M (Lp.memLp g)).coeFn_toLp,
        (ContinuousLinearMap.comp_memLp' M (Lp.memLp f)).coeFn_toLp,
        Lp.coeFn_sub g f] with ω hsub hg hf hgf
      simp only [Φ, Pi.sub_apply, Function.comp_apply] at hsub hg hf hgf ⊢
      rw [hsub, hg, hf, hgf, map_sub]
    have hnorm_le : ‖Φ g - Φ f‖ ≤ ‖M‖ * ‖g - f‖ := by
      have hsq1 : ‖Φ g - Φ f‖ ^ 2 = ∫ ω, ‖((Φ g - Φ f : Lp H' 2 P) : Ω → H') ω‖ ^ 2 ∂P := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        simp only [real_inner_self_eq_norm_sq]
      have hsq2 : ‖g - f‖ ^ 2 = ∫ ω, ‖((g - f : Lp H 2 P) : Ω → H) ω‖ ^ 2 ∂P := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        simp only [real_inner_self_eq_norm_sq]
      have h2r : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      have hint1 : Integrable (fun ω ↦ ‖((Φ g - Φ f : Lp H' 2 P) : Ω → H') ω‖ ^ 2) P := by
        have h := (Lp.memLp (Φ g - Φ f)).integrable_norm_rpow (by norm_num) (by norm_num)
        simpa only [h2r, Real.rpow_two] using h
      have hint2 : Integrable (fun ω ↦ ‖M‖ ^ 2 * ‖((g - f : Lp H 2 P) : Ω → H) ω‖ ^ 2) P := by
        have h := ((Lp.memLp (g - f)).integrable_norm_rpow (by norm_num) (by norm_num)).const_mul
          (‖M‖ ^ 2)
        simpa only [h2r, Real.rpow_two] using h
      have hae_le : (fun ω ↦ ‖((Φ g - Φ f : Lp H' 2 P) : Ω → H') ω‖ ^ 2) ≤ᵐ[P]
          fun ω ↦ ‖M‖ ^ 2 * ‖((g - f : Lp H 2 P) : Ω → H) ω‖ ^ 2 := by
        filter_upwards [hae_diff] with ω hω
        rw [hω]
        have h1 := M.le_opNorm (((g - f : Lp H 2 P) : Ω → H) ω)
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        linarith [show (‖M‖ * ‖((g - f : Lp H 2 P) : Ω → H) ω‖) ^ 2 =
          ‖M‖ ^ 2 * ‖((g - f : Lp H 2 P) : Ω → H) ω‖ ^ 2 by ring]
      have hsq_le : ‖Φ g - Φ f‖ ^ 2 ≤ (‖M‖ * ‖g - f‖) ^ 2 := by
        rw [hsq1, show (‖M‖ * ‖g - f‖) ^ 2 = ‖M‖ ^ 2 * ‖g - f‖ ^ 2 by ring, hsq2,
          ← integral_const_mul]
        exact integral_mono_ae hint1 hint2 hae_le
      nlinarith [norm_nonneg (Φ g - Φ f), mul_nonneg (norm_nonneg M) (norm_nonneg (g - f))]
    rw [dist_eq_norm] at hfg ⊢
    calc
      ‖Φ g - Φ f‖ ≤ ‖M‖ * ‖g - f‖ := hnorm_le
      _ ≤ ‖M‖ * (ε / (‖M‖ + 1)) := mul_le_mul_of_nonneg_left hfg.le (norm_nonneg M)
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg M]
  have ht1 : Tendsto (fun s : Finset ιY ↦ Φ (whiteNoiseFinLp hξ bY L j s))
      Filter.atTop (nhds (Φ (whiteNoiseLp P bY L ξ j))) :=
    (hΦ_cont.tendsto _).comp (tendsto_whiteNoiseFinLp hξ bY hL j)
  have ht2 : Tendsto (fun s : Finset ιY ↦ whiteNoiseFinLp hξ bY (M.comp L) j s)
      Filter.atTop (nhds (whiteNoiseLp P bY (M.comp L) ξ j)) :=
    tendsto_whiteNoiseFinLp hξ bY hML j
  have heq_fin : (fun s : Finset ιY ↦ Φ (whiteNoiseFinLp hξ bY L j s)) =
      fun s : Finset ιY ↦ whiteNoiseFinLp hξ bY (M.comp L) j s := by
    ext s
    filter_upwards [(ContinuousLinearMap.comp_memLp' M
        (Lp.memLp (whiteNoiseFinLp hξ bY L j s))).coeFn_toLp,
      (memLp_whiteNoiseFinSum hξ bY L j s).coeFn_toLp,
      (memLp_whiteNoiseFinSum hξ bY (M.comp L) j s).coeFn_toLp] with ω h1 h2 h3
    simp only [Φ, whiteNoiseFinLp, Function.comp_apply] at h1 ⊢
    rw [h1, h2, h3]
    simp [whiteNoiseFinSum, map_sum, map_smul]
  rw [heq_fin] at ht1
  have hlp_eq : Φ (whiteNoiseLp P bY L ξ j) = whiteNoiseLp P bY (M.comp L) ξ j :=
    tendsto_nhds_unique ht1 ht2
  filter_upwards [hmem_M.coeFn_toLp] with ω hω
  have hω' : ((Φ (whiteNoiseLp P bY L ξ j) : Lp H' 2 P) : Ω → H') ω =
      ((whiteNoiseLp P bY (M.comp L) ξ j : Lp H' 2 P) : Ω → H') ω :=
    congrArg (fun f : Lp H' 2 P ↦ (f : Ω → H') ω) hlp_eq
  simpa only [Φ, whiteNoiseApply, Function.comp_apply] using hω.symm.trans hω'

/-- Finite-dimensional specialization: when `ιY` is finite, `whiteNoiseApply P bY L ξ j` agrees
almost surely with applying `L` directly to the $Y$-valued sum $\sum_k \xi_{j,k} b_{Y,k}$. -/
theorem whiteNoiseApply_eq_apply_of_fintype {P : Measure Ω} [Fintype ιY] [IsProbabilityMeasure P]
    {ξ : ℕ → ιY → Ω → ℝ} {γ : ℝ} (hξ : IsCylindricalWhiteNoise ξ γ P)
    (bY : HilbertBasis ιY ℝ Y) (L : Y →L[ℝ] H) (j : ℕ) :
    whiteNoiseApply P bY L ξ j =ᵐ[P] fun ω ↦ L (∑ k : ιY, ξ j k ω • bY k) := by
  have ht := tendsto_whiteNoiseFinLp (H := H) hξ bY (L := L)
    (hasSum_fintype fun k : ιY ↦ ‖L (bY k)‖ ^ 2).summable j
  have ht_top : Tendsto (fun s : Finset ιY ↦ whiteNoiseFinLp hξ bY L j s)
      Filter.atTop (nhds (whiteNoiseFinLp hξ bY L j Finset.univ)) :=
    tendsto_atTop_of_eventually_const (i₀ := Finset.univ) fun s hs ↦ by
      rw [Finset.Subset.antisymm (Finset.subset_univ s) hs]
  have hlp_eq : whiteNoiseLp P bY L ξ j = whiteNoiseFinLp hξ bY L j Finset.univ :=
    tendsto_nhds_unique ht ht_top
  filter_upwards [(memLp_whiteNoiseFinSum hξ bY L j Finset.univ).coeFn_toLp] with ω hω
  have hω' : ((whiteNoiseLp P bY L ξ j : Lp H 2 P) : Ω → H) ω =
      ((whiteNoiseFinLp hξ bY L j Finset.univ : Lp H 2 P) : Ω → H) ω :=
    congrArg (fun f : Lp H 2 P ↦ (f : Ω → H) ω) hlp_eq
  rw [whiteNoiseApply, hω', whiteNoiseFinLp, hω, whiteNoiseFinSum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul]

end WhiteNoiseApply

end CylindricalWhiteNoise

end Papers.arxiv_2110_03045
