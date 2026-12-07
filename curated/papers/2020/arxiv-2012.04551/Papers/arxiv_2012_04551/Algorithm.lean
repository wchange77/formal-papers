module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Kadu, Tristan van Leeuwen, K Joost
   Batenburg, "CoShaRP: a convex program for single-shot tomographic shape sensing",
   arXiv:2012.04551, https://arxiv.org/abs/2012.04551, DOI:
   https://doi.org/10.1088/1361-6420/ac1776. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.PrimalDual.CompositeChambollePock
public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2012_04551.Model
public import Papers.arxiv_2012_04551.Proximal

import PaperLib.Analysis.Convex.FenchelRockafellar

/-!
# Primal–Dual Splitting, Greedy Image Formation, and End-to-End 2D Recovery for CoShaRP

Formalization of Section 4.1 (composite primal–dual splitting and Algorithm 1 ,
together with the operator-free adjoint remark) and Section 4.3 (sorting-based non-overlapping
image formation, Algorithm 2 ) of Kadu, van Leeuwen, and Batenburg,
"CoShaRP: a convex program for single-shot tomographic shape sensing" (`arXiv:2012.04551`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_04551.cosharpF`, `Papers.arxiv_2012_04551.cosharpG`,
  `Papers.arxiv_2012_04551.hasFenchelQualification_cosharp`,
  `Papers.arxiv_2012_04551.isCosharpSolution_of_isCompositePrimalDualSaddle`, and
  `Papers.arxiv_2012_04551.exists_isCompositePrimalDualSaddle_cosharp`: composite splitting
  decomposition $\min_z f(M z) + g(z)$, unconditional Fenchel–Rockafellar qualification on any
  nonempty $K$-simplex, and existence of composite primal–dual saddle points.
* `Papers.arxiv_2012_04551.cosharpPDStep`, `Papers.arxiv_2012_04551.cosharpPDIter`,
  `Papers.arxiv_2012_04551.cosharpPDStep_eq_compositeChambollePockStep`,
  `Papers.arxiv_2012_04551.tendsto_cosharpPDIter`, and
  `Papers.arxiv_2012_04551.exists_cosharpPDIter_not_convergent_of_step_eq_inv_opNorm`:
  closed-form Chambolle–Pock iteration for CoShaRP (`main.tex` lines 454–483), global primal–dual
  convergence under the corrected step bound $\gamma \tau \|M\|^2 < 1$, and a concrete period-$2$
  CoShaRP counterexample showing that $\gamma \tau \le \|M\|^{-1}$ fails to converge.
* `Papers.arxiv_2012_04551.cosharpAlg1`, `Papers.arxiv_2012_04551.cosharpAlg1_mem_kSimplex`,
  and `Papers.arxiv_2012_04551.cosharpAlg1_early_exit_residual`: bounded-horizon primal–dual
  loop with residual early stopping (, `main.tex` lines 461–479).
* `Papers.arxiv_2012_04551.sortDescIndices`, `Papers.arxiv_2012_04551.imageFormationStep`,
  `Papers.arxiv_2012_04551.imageFormation`, `Papers.arxiv_2012_04551.imageFormation_count_le`,
  `Papers.arxiv_2012_04551.imageFormation_residual_le_norm`,
  `Papers.arxiv_2012_04551.imageFormation_nonoverlap_of_nonneg`, and
  `Papers.arxiv_2012_04551.imageFormation_exact_recovery`: descending-score greedy image
  formation (, `main.tex` lines 573–597), cardinality and residual invariants,
  support disjointness for nonnegative atoms, and exact $K$-atom recovery.
* `Papers.arxiv_2012_04551.endToEnd_cosharp_2d_recovery`: end-to-end 2D tomographic witness
  unifying `ShapeDictionary 2 2 2`, `HasRayCoverage`, `IsCosharpDictSolution`,
  `tendsto_cosharpPDIter`, and `imageFormation_exact_recovery` along Algorithm 1 iterates.
-/

public section
noncomputable section

namespace Papers.arxiv_2012_04551

open Filter Set Topology
open scoped NNReal RealInnerProductSpace Matrix

/-! ### 1. Primal–dual splitting potentials and composite saddle-point existence -/

section CosharpSplitting

/-- Extended-real data-misfit functional $f(x) = \|x - y\|_2$ in the CoShaRP primal–dual
splitting. -/
def cosharpF {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) → EReal :=
  shiftedNorm y

/-- Unapplied definitional equation for `cosharpF`. -/
theorem cosharpF_def {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) : cosharpF y = shiftedNorm y := (rfl)

/-- Pointwise evaluation formula for `cosharpF`. -/
@[simp, grind =]
theorem cosharpF_apply {m : ℕ} (y x : EuclideanSpace ℝ (Fin m)) :
    cosharpF y x = ((‖x - y‖ : ℝ) : EReal) := by
  rw [cosharpF_def, shiftedNorm_apply]

/-- `cosharpF y` never takes the value `⊥`. -/
theorem cosharpF_ne_bot {m : ℕ} (y x : EuclideanSpace ℝ (Fin m)) : cosharpF y x ≠ ⊥ := by
  rw [cosharpF_apply]; exact EReal.coe_ne_bot _

/-- `cosharpF y` is proper. -/
theorem isProper_cosharpF {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    TauCeti.IsProper (cosharpF y) := by
  rw [cosharpF_def]; exact isProper_shiftedNorm y

/-- Convexity of the real epigraph of `cosharpF y`. -/
theorem convex_epigraph_cosharpF {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    Convex ℝ {q : EuclideanSpace ℝ (Fin m) × ℝ | cosharpF y q.1 ≤ q.2} := by
  rw [cosharpF_def]; exact convex_epigraph_shiftedNorm y

/-- Lower semicontinuity of `cosharpF y`. -/
theorem lowerSemicontinuous_cosharpF {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    LowerSemicontinuous (cosharpF y) := by
  rw [cosharpF_def]; exact lowerSemicontinuous_shiftedNorm y

/-- Indicator functional $g(z) = \delta_{\Delta_p^K}(z)$ of the $K$-simplex feasible set in the
CoShaRP primal–dual splitting. -/
def cosharpG (p : ℕ) (K : ℝ) : EuclideanSpace ℝ (Fin p) → EReal :=
  TauCeti.erealIndicator (kSimplex p K)

/-- Unapplied definitional equation for `cosharpG`. -/
theorem cosharpG_def (p : ℕ) (K : ℝ) : cosharpG p K = TauCeti.erealIndicator (kSimplex p K) :=
  (rfl)

/-- On the $K$-simplex, `cosharpG p K` evaluates to `0`. -/
@[simp, grind =]
theorem cosharpG_apply_of_mem {p : ℕ} {K : ℝ} {z : EuclideanSpace ℝ (Fin p)}
    (hz : z ∈ kSimplex p K) : cosharpG p K z = 0 := by
  rw [cosharpG_def, TauCeti.erealIndicator_of_mem hz]

/-- Outside the $K$-simplex, `cosharpG p K` evaluates to `⊤`. -/
@[simp, grind =]
theorem cosharpG_apply_of_notMem {p : ℕ} {K : ℝ} {z : EuclideanSpace ℝ (Fin p)}
    (hz : z ∉ kSimplex p K) : cosharpG p K z = ⊤ := by
  rw [cosharpG_def, TauCeti.erealIndicator_of_notMem hz]

/-- `cosharpG p K` never takes the value `⊥`. -/
theorem cosharpG_ne_bot (p : ℕ) (K : ℝ) (z : EuclideanSpace ℝ (Fin p)) :
    cosharpG p K z ≠ ⊥ := by
  rw [cosharpG_def]; exact TauCeti.erealIndicator_ne_bot (kSimplex p K) z

/-- `cosharpG p K` is proper whenever the $K$-simplex is nonempty. -/
theorem isProper_cosharpG {p : ℕ} {K : ℝ} (hne : (kSimplex p K).Nonempty) :
    TauCeti.IsProper (cosharpG p K) := by
  rw [cosharpG_def, TauCeti.isProper_erealIndicator_iff]; exact hne

/-- Convexity of the real epigraph of `cosharpG p K`. -/
theorem convex_epigraph_cosharpG (p : ℕ) (K : ℝ) :
    Convex ℝ {q : EuclideanSpace ℝ (Fin p) × ℝ | cosharpG p K q.1 ≤ q.2} := by
  rw [cosharpG_def, TauCeti.convex_epigraph_erealIndicator_iff]; exact convex_kSimplex p K

/-- Lower semicontinuity of `cosharpG p K`. -/
theorem lowerSemicontinuous_cosharpG (p : ℕ) (K : ℝ) :
    LowerSemicontinuous (cosharpG p K) := by
  rw [cosharpG_def, TauCeti.lowerSemicontinuous_erealIndicator_iff]; exact isClosed_kSimplex p K

/-- Unconstrained minimization of `z ↦ cosharpG p K z + cosharpF y (M z)` is equivalent to
`IsCosharpSolution M y K z` whenever `kSimplex p K` is nonempty. -/
theorem isMinOn_cosharpG_add_cosharpF_iff_isCosharpSolution {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) {K : ℝ} (hne : (kSimplex p K).Nonempty)
    (z : EuclideanSpace ℝ (Fin p)) :
    IsMinOn (fun w ↦ cosharpG p K w + cosharpF y (M w)) univ z ↔ IsCosharpSolution M y K z := by
  rw [isMinOn_univ_iff, isCosharpSolution_iff_forall]
  constructor
  · intro hmin
    obtain ⟨z₀, hz₀⟩ := hne
    have hz_mem : z ∈ kSimplex p K := by
      by_contra hnot
      have hle := hmin z₀
      rw [cosharpG_apply_of_notMem hnot, cosharpG_apply_of_mem hz₀, cosharpF_apply,
        cosharpF_apply, EReal.top_add_coe, zero_add] at hle
      exact EReal.coe_ne_top _ (top_le_iff.mp hle)
    refine ⟨hz_mem, fun w hw ↦ ?_⟩
    have hle := hmin w
    rw [cosharpG_apply_of_mem hz_mem, cosharpG_apply_of_mem hw, cosharpF_apply, cosharpF_apply,
      zero_add, zero_add, EReal.coe_le_coe_iff] at hle
    exact hle
  · rintro ⟨hz_mem, hmin⟩ w
    by_cases hw : w ∈ kSimplex p K
    · rw [cosharpG_apply_of_mem hz_mem, cosharpG_apply_of_mem hw, cosharpF_apply, cosharpF_apply,
        zero_add, zero_add, EReal.coe_le_coe_iff]
      exact hmin w hw
    · rw [cosharpG_apply_of_notMem hw, EReal.top_add_of_ne_bot (cosharpF_ne_bot y (M w))]
      exact le_top

/-- Fenchel–Rockafellar qualification holds unconditionally for the CoShaRP composite objective
whenever `kSimplex p K` is nonempty, since `cosharpF y` is finite and bounded on unit balls. -/
theorem hasFenchelQualification_cosharp {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) {K : ℝ} (hne : (kSimplex p K).Nonempty) :
    TauCeti.HasFenchelQualification (cosharpG p K) (cosharpF y) M := by
  obtain ⟨z₀, hz₀⟩ := hne
  rw [TauCeti.hasFenchelQualification_iff]
  refine ⟨cosharpG_ne_bot p K, cosharpF_ne_bot y, z₀, Metric.ball (M z₀) 1, ‖M z₀ - y‖ + 1,
    Metric.ball_mem_nhds (M z₀) zero_lt_one, ?_, fun w hw ↦ ?_⟩
  · rw [cosharpG_apply_of_mem hz₀]; exact EReal.coe_ne_top 0
  · rw [cosharpF_apply, EReal.coe_le_coe_iff]
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have htri := norm_add_le (w - M z₀) (M z₀ - y)
    rw [sub_add_sub_cancel] at htri; linarith

/-- The primal component of any composite primal–dual saddle point `(z, u)` for CoShaRP is a
global solution of the CoShaRP convex program. -/
theorem isCosharpSolution_of_isCompositePrimalDualSaddle {m p : ℕ}
    {M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {y : EuclideanSpace ℝ (Fin m)} {K : ℝ}
    {z : EuclideanSpace ℝ (Fin p)} {u : EuclideanSpace ℝ (Fin m)}
    (hsad : Optimization.IsCompositePrimalDualSaddle (cosharpF y) (cosharpG p K) M z u) :
    IsCosharpSolution M y K z := by
  obtain ⟨hsad1, _⟩ := Optimization.isCompositePrimalDualSaddle_iff.mp hsad
  have hz_top : cosharpG p K z ≠ ⊤ :=
    TauCeti.ne_top_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ (Fin p))) hsad1
  have hz_mem : z ∈ kSimplex p K := by
    by_contra hnot; exact hz_top (cosharpG_apply_of_notMem hnot)
  have hne : (kSimplex p K).Nonempty := ⟨z, hz_mem⟩
  exact (isMinOn_cosharpG_add_cosharpF_iff_isCosharpSolution M y hne z).mp
    (hsad.isMinOn_primal (isProper_cosharpF y) (convex_epigraph_cosharpF y)
      (lowerSemicontinuous_cosharpF y))

/-- Every primal CoShaRP minimizer `zStar` admits a dual vector `uStar` forming a composite
primal–dual saddle point. -/
theorem exists_dual_isCompositePrimalDualSaddle_of_isCosharpSolution {m p : ℕ}
    {M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {y : EuclideanSpace ℝ (Fin m)} {K : ℝ} {zStar : EuclideanSpace ℝ (Fin p)}
    (hsol : IsCosharpSolution M y K zStar) :
    ∃ uStar : EuclideanSpace ℝ (Fin m),
      Optimization.IsCompositePrimalDualSaddle (cosharpF y) (cosharpG p K) M zStar uStar := by
  have hz_mem : zStar ∈ kSimplex p K := (isCosharpSolution_iff M y K zStar).mp hsol |>.1
  have hmin : IsMinOn (fun w ↦ cosharpG p K w + cosharpF y (M w)) univ zStar :=
    (isMinOn_cosharpG_add_cosharpF_iff_isCosharpSolution M y ⟨zStar, hz_mem⟩ zStar).mpr hsol
  have hprop_sum : TauCeti.IsProper (fun w ↦ cosharpG p K w + cosharpF y (M w)) :=
    TauCeti.isProper_iff.mpr ⟨fun w ↦
      EReal.add_ne_bot_iff.mpr ⟨cosharpG_ne_bot p K w, cosharpF_ne_bot y (M w)⟩, zStar,
      by rw [cosharpG_apply_of_mem hz_mem, cosharpF_apply, zero_add]; exact EReal.coe_ne_top _⟩
  have hzero_sub : (0 : EuclideanSpace ℝ (Fin p)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin p)))
        (fun w ↦ cosharpG p K w + cosharpF y (M w)) zStar :=
    (TauCeti.zero_mem_subdifferential_iff_isMinOn
      (innerₗ (EuclideanSpace ℝ (Fin p))) hprop_sum zStar).mpr hmin
  have hqual : ∃ x₀ : EuclideanSpace ℝ (Fin p),
      cosharpG p K x₀ ≠ ⊤ ∧ cosharpF y (M x₀) ≠ ⊤ ∧
      ∃ B : ℝ, ∀ᶠ w in 𝓝 (M x₀), cosharpF y w ≤ B := by
    refine ⟨zStar, by simp [hz_mem], by simp, ‖M zStar - y‖ + 1, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (M zStar) zero_lt_one] with w hw
    rw [cosharpF_apply, EReal.coe_le_coe_iff]
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have htri := norm_add_le (w - M zStar) (M zStar - y)
    rw [sub_add_sub_cancel] at htri; linarith
  rw [TauCeti.subdifferential_innerₗ_add_comp_eq M (convex_epigraph_cosharpG p K)
    (convex_epigraph_cosharpF y) (cosharpG_ne_bot p K) (cosharpF_ne_bot y) hqual zStar,
    Set.mem_add] at hzero_sub
  rcases hzero_sub with ⟨ξ, hξ, _, ⟨uStar, huStar, rfl⟩, hsum_zero⟩
  have hξ_eq : ξ = -(M.adjoint uStar) := eq_neg_of_add_eq_zero_left hsum_zero
  exact ⟨uStar, (Optimization.isCompositePrimalDualSaddle_iff_mem_subdifferential
    (isProper_cosharpF y) (convex_epigraph_cosharpF y) (lowerSemicontinuous_cosharpF y)).mpr
    ⟨hξ_eq ▸ hξ, huStar⟩⟩

/-- Existence of a composite primal–dual saddle point `(zStar, uStar)` for CoShaRP whenever
`0 ≤ K ≤ p`. -/
theorem exists_isCompositePrimalDualSaddle_cosharp {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) {K : ℝ} (hK0 : 0 ≤ K) (hKp : K ≤ (p : ℝ)) :
    ∃ (zStar : EuclideanSpace ℝ (Fin p)) (uStar : EuclideanSpace ℝ (Fin m)),
      IsCosharpSolution M y K zStar ∧
        Optimization.IsCompositePrimalDualSaddle (cosharpF y) (cosharpG p K) M zStar uStar := by
  obtain ⟨zStar, hsol⟩ := exists_isCosharpSolution M y hK0 hKp
  obtain ⟨uStar, hsad⟩ := exists_dual_isCompositePrimalDualSaddle_of_isCosharpSolution hsol
  exact ⟨zStar, uStar, hsol, hsad⟩

end CosharpSplitting

/-! ### 2. Closed-form CoShaRP Chambolle–Pock iteration and Algorithm 1 -/

section PrimalDualAlgorithm

/-- Operator-free adjoint action of `dictionaryMeasurementMap A dict voxels`:
`(A Ψ)† u = Ψᵀ (Aᵀ u)` without forming the composite matrix `A * Ψ`. -/
theorem dictionaryMeasurementMap_adjoint_apply {d S J n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (dict : ShapeDictionary d S J)
    (voxels : Fin n → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin m)) :
    (dictionaryMeasurementMap A dict voxels).adjoint u =
      (dict.voxelMatrix voxels)ᵀ.toEuclideanLin.toContinuousLinearMap
        (Aᵀ.toEuclideanLin.toContinuousLinearMap u) := by
  have hadjΨ : (dict.voxelMatrix voxels).toEuclideanLin.toContinuousLinearMap.adjoint =
      (dict.voxelMatrix voxels)ᵀ.toEuclideanLin.toContinuousLinearMap := by
    rw [← LinearMap.adjoint_toContinuousLinearMap, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [dictionaryMeasurementMap_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.comp_apply, adjoint_toContinuousLinearMap_toEuclideanLin, hadjΨ]

/-- Single explicit primal–dual step of CoShaRP:
$z_{t+1} = \mathcal{P}_{\Delta_p^K}(z_t - \gamma M^\dagger u_t)$ via water-filling projection and
$u_{t+1} = \mathcal{P}_{\overline{B}_2(0, 1)}(u_t - \tau (M(z_t - 2 z_{t+1}) + y))$. -/
def cosharpPDStep {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (K : ℝ) (γ τ : ℝ≥0)
    (p_cur : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m) :=
  let zNext := BoxProjection.boxSimplexProj (fun _ ↦ 0) (fun _ ↦ 1) K
    (p_cur.1 - (γ : ℝ) • M.adjoint p_cur.2)
  (zNext, TauCeti.projClosedBall 0 1 (p_cur.2 - (τ : ℝ) • (M (p_cur.1 - (2 : ℝ) • zNext) + y)))

/-- Defining formula for `cosharpPDStep`. -/
theorem cosharpPDStep_def {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (K : ℝ) (γ τ : ℝ≥0)
    (p_cur : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) :
    cosharpPDStep M y K γ τ p_cur =
      let zNext := BoxProjection.boxSimplexProj (fun _ ↦ 0) (fun _ ↦ 1) K
        (p_cur.1 - (γ : ℝ) • M.adjoint p_cur.2)
      (zNext, TauCeti.projClosedBall 0 1
        (p_cur.2 - (τ : ℝ) • (M (p_cur.1 - (2 : ℝ) • zNext) + y))) := (rfl)

/-- Primal component of `cosharpPDStep`. -/
@[simp, grind =]
theorem cosharpPDStep_fst {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (K : ℝ) (γ τ : ℝ≥0)
    (p_cur : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) :
    (cosharpPDStep M y K γ τ p_cur).1 =
      BoxProjection.boxSimplexProj (fun _ ↦ 0) (fun _ ↦ 1) K
        (p_cur.1 - (γ : ℝ) • M.adjoint p_cur.2) := (rfl)

/-- Dual component of `cosharpPDStep`. -/
@[simp, grind =]
theorem cosharpPDStep_snd {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (K : ℝ) (γ τ : ℝ≥0)
    (p_cur : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) :
    (cosharpPDStep M y K γ τ p_cur).2 =
      TauCeti.projClosedBall 0 1
        (p_cur.2 - (τ : ℝ) • (M (p_cur.1 - (2 : ℝ) • (cosharpPDStep M y K γ τ p_cur).1) + y)) :=
  (rfl)

/-- Closed-form radial scaling formula for `(cosharpPDStep M y K γ τ p_cur).2` matching
`\eqref{eq:Prox:fstar}`. -/
theorem cosharpPDStep_snd_eq_div_max {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (K : ℝ) (γ τ : ℝ≥0)
    (p_cur : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) :
    let w := p_cur.2 - (τ : ℝ) •
      (M (p_cur.1 - (2 : ℝ) • (cosharpPDStep M y K γ τ p_cur).1) + y)
    (cosharpPDStep M y K γ τ p_cur).2 = (max 1 ‖w‖)⁻¹ • w := by
  intro w; rw [cosharpPDStep_snd]
  change TauCeti.projClosedBall 0 1 w = (max 1 ‖w‖)⁻¹ • w
  rw [TauCeti.projClosedBall_def]; simp only [sub_zero, zero_add, one_div]
  split_ifs with hw
  · rw [max_eq_left hw, inv_one, one_smul]
  · rw [max_eq_right (le_of_not_ge hw)]

/-- Whenever `kSimplex p K` is nonempty, the primal update of `cosharpPDStep` lies in
`kSimplex p K`. -/
theorem cosharpPDStep_fst_mem_kSimplex {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) {K : ℝ} (hne : (kSimplex p K).Nonempty) (γ τ : ℝ≥0)
    (p_cur : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) :
    (cosharpPDStep M y K γ τ p_cur).1 ∈ kSimplex p K := by
  rw [cosharpPDStep_fst, kSimplex_eq_boxSimplexSet]
  exact BoxProjection.boxSimplexProj_mem (kSimplex_eq_boxSimplexSet p K ▸ hne) _

/-- CoShaRP primal–dual iterate sequence starting at `(z₀, u₀)`. -/
def cosharpPDIter {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (K : ℝ) (γ τ : ℝ≥0)
    (z₀ : EuclideanSpace ℝ (Fin p)) (u₀ : EuclideanSpace ℝ (Fin m)) :
    ℕ → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)
  | 0 => (z₀, u₀)
  | t + 1 => cosharpPDStep M y K γ τ (cosharpPDIter M y K γ τ z₀ u₀ t)

/-- Defining recursion of `cosharpPDIter`. -/
theorem cosharpPDIter_def {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (K : ℝ) (γ τ : ℝ≥0)
    (z₀ : EuclideanSpace ℝ (Fin p)) (u₀ : EuclideanSpace ℝ (Fin m)) (t : ℕ) :
    cosharpPDIter M y K γ τ z₀ u₀ t =
      Nat.casesOn t (z₀, u₀)
        (fun s ↦ cosharpPDStep M y K γ τ (cosharpPDIter M y K γ τ z₀ u₀ s)) := by
  cases t <;> rfl

/-- Initial iterate of `cosharpPDIter`. -/
@[simp, grind =]
theorem cosharpPDIter_zero {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (K : ℝ) (γ τ : ℝ≥0)
    (z₀ : EuclideanSpace ℝ (Fin p)) (u₀ : EuclideanSpace ℝ (Fin m)) :
    cosharpPDIter M y K γ τ z₀ u₀ 0 = (z₀, u₀) := (rfl)

/-- One-step recursion of `cosharpPDIter`. -/
@[simp, grind =]
theorem cosharpPDIter_succ {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (K : ℝ) (γ τ : ℝ≥0)
    (z₀ : EuclideanSpace ℝ (Fin p)) (u₀ : EuclideanSpace ℝ (Fin m)) (t : ℕ) :
    cosharpPDIter M y K γ τ z₀ u₀ (t + 1) =
      cosharpPDStep M y K γ τ (cosharpPDIter M y K γ τ z₀ u₀ t) := (rfl)

/-- Every positive-index primal iterate `(cosharpPDIter M y K γ τ z₀ u₀ (t + 1)).1` belongs to
`kSimplex p K` whenever `kSimplex p K` is nonempty. -/
theorem cosharpPDIter_succ_fst_mem_kSimplex {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) {K : ℝ} (hne : (kSimplex p K).Nonempty) (γ τ : ℝ≥0)
    (z₀ : EuclideanSpace ℝ (Fin p)) (u₀ : EuclideanSpace ℝ (Fin m)) (t : ℕ) :
    (cosharpPDIter M y K γ τ z₀ u₀ (t + 1)).1 ∈ kSimplex p K := by
  rw [cosharpPDIter_succ]; exact cosharpPDStep_fst_mem_kSimplex M y hne γ τ _

/-- Identification of the explicit closed-form step `cosharpPDStep` with
`Optimization.chambollePockThetaStep (cosharpG p K) (fenchelConjugate (innerₗ _) (cosharpF y))
M γ τ 1`. -/
theorem cosharpPDStep_eq_compositeChambollePockStep {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) {K : ℝ} (hne : (kSimplex p K).Nonempty)
    {γ τ : ℝ≥0} (hγ : 0 < γ) (hτ : 0 < τ)
    (p_cur : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) :
    cosharpPDStep M y K γ τ p_cur =
      Optimization.chambollePockThetaStep (cosharpG p K)
        (TauCeti.fenchelConjugate (innerₗ _) (cosharpF y)) M γ τ 1 p_cur := by
  have hne_u : (BoxProjection.uniformBoxSimplexSet (ι := Fin p) 0 1 K).Nonempty :=
    kSimplex_def p K ▸ hne
  have hfst : (cosharpPDStep M y K γ τ p_cur).1 = (Optimization.chambollePockThetaStep
      (cosharpG p K) (TauCeti.fenchelConjugate (innerₗ _) (cosharpF y)) M γ τ 1 p_cur).1 := by
    rw [cosharpPDStep_fst, Optimization.chambollePockThetaStep_fst, cosharpG_def,
      kSimplex_def, proximalMap_erealIndicator_uniformBoxSimplexSet hne_u hγ]
  refine Prod.ext hfst ?_
  rw [cosharpPDStep_snd, Optimization.chambollePockThetaStep_snd,
    ← Optimization.chambollePockThetaStep_fst, ← hfst, cosharpF_def,
    proximalMap_fenchelConjugate_shiftedNorm hτ y]
  congr 1
  set zNext := (cosharpPDStep M y K γ τ p_cur).1
  have hextrap : zNext + (1 : ℝ) • (zNext - p_cur.1) = -(p_cur.1 - (2 : ℝ) • zNext) := by module
  rw [hextrap, map_neg, smul_neg, smul_add]; abel

/-- Identification of `cosharpPDIter` with `Optimization.chambollePockThetaIter` at unit
extrapolation `θ = 1`. -/
theorem cosharpPDIter_eq_compositeChambollePockIter {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) {K : ℝ} (hne : (kSimplex p K).Nonempty)
    {γ τ : ℝ≥0} (hγ : 0 < γ) (hτ : 0 < τ)
    (z₀ : EuclideanSpace ℝ (Fin p)) (u₀ : EuclideanSpace ℝ (Fin m)) (t : ℕ) :
    cosharpPDIter M y K γ τ z₀ u₀ t =
      Optimization.chambollePockThetaIter (cosharpG p K)
        (TauCeti.fenchelConjugate (innerₗ _) (cosharpF y)) M γ τ 1 z₀ u₀ t := by
  induction t with
  | zero => rw [cosharpPDIter_zero, Optimization.chambollePockThetaIter_zero]
  | succ s ih =>
    rw [cosharpPDIter_succ, Optimization.chambollePockThetaIter_succ, ih,
      cosharpPDStep_eq_compositeChambollePockStep M y hne hγ hτ]

/-- **Global convergence of the CoShaRP primal–dual iteration (Algorithm 1):** whenever
`0 ≤ K ≤ p`, `0 < γ`, `0 < τ`, and `γ * τ * ‖M‖ ^ 2 < 1`, the primal–dual sequence
`cosharpPDIter M y K γ τ z₀ u₀` converges from any initialization `(z₀, u₀)` to a composite
primal–dual saddle point `(zHat, uHat)` whose primal limit `zHat` solves CoShaRP. -/
theorem tendsto_cosharpPDIter {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) {K : ℝ} (hK0 : 0 ≤ K) (hKp : K ≤ (p : ℝ))
    {γ τ : ℝ≥0} (hγ : 0 < γ) (hτ : 0 < τ) (hγτM : (γ : ℝ) * (τ : ℝ) * ‖M‖ ^ 2 < 1)
    (z₀ : EuclideanSpace ℝ (Fin p)) (u₀ : EuclideanSpace ℝ (Fin m)) :
    ∃ (zHat : EuclideanSpace ℝ (Fin p)) (uHat : EuclideanSpace ℝ (Fin m)),
      IsCosharpSolution M y K zHat ∧
      Optimization.IsCompositePrimalDualSaddle (cosharpF y) (cosharpG p K) M zHat uHat ∧
      Tendsto (cosharpPDIter M y K γ τ z₀ u₀) atTop (𝓝 (zHat, uHat)) ∧
      Tendsto (fun t ↦ (cosharpPDIter M y K γ τ z₀ u₀ t).1) atTop (𝓝 zHat) := by
  have hne : (kSimplex p K).Nonempty := kSimplex_nonempty_iff.mpr ⟨hK0, hKp⟩
  obtain ⟨zStar, uStar, -, hsad⟩ := exists_isCompositePrimalDualSaddle_cosharp M y hK0 hKp
  obtain ⟨zHat, uHat, hsadHat, htend⟩ := Optimization.tendsto_compositeChambollePockIter
    (isProper_cosharpF y) (convex_epigraph_cosharpF y) (lowerSemicontinuous_cosharpF y)
    (isProper_cosharpG hne) (convex_epigraph_cosharpG p K) (lowerSemicontinuous_cosharpG p K)
    hγ hτ hγτM ⟨zStar, uStar, hsad⟩ z₀ u₀
  have hiter_eq : cosharpPDIter M y K γ τ z₀ u₀ = Optimization.chambollePockThetaIter
      (cosharpG p K) (TauCeti.fenchelConjugate (innerₗ _) (cosharpF y)) M γ τ 1 z₀ u₀ :=
    funext (cosharpPDIter_eq_compositeChambollePockIter M y hne hγ hτ z₀ u₀)
  rw [← hiter_eq] at htend
  exact ⟨zHat, uHat, isCosharpSolution_of_isCompositePrimalDualSaddle hsadHat, hsadHat, htend,
    continuous_fst.continuousAt.tendsto.comp htend⟩

/-- When CoShaRP admits a unique solution `zStar`, the primal iterates of `cosharpPDIter`
converge unconditionally to `zStar` from every initialization `(z₀, u₀)`. -/
theorem tendsto_cosharpPDIter_of_unique {m p : ℕ}
    {M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {y : EuclideanSpace ℝ (Fin m)} {K : ℝ} {zStar : EuclideanSpace ℝ (Fin p)}
    (hsol : IsCosharpSolution M y K zStar)
    (huniq : ∀ z, IsCosharpSolution M y K z → z = zStar)
    {γ τ : ℝ≥0} (hγ : 0 < γ) (hτ : 0 < τ) (hγτM : (γ : ℝ) * (τ : ℝ) * ‖M‖ ^ 2 < 1)
    (z₀ : EuclideanSpace ℝ (Fin p)) (u₀ : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun t ↦ (cosharpPDIter M y K γ τ z₀ u₀ t).1) atTop (𝓝 zStar) := by
  have hz_mem : zStar ∈ kSimplex p K := (isCosharpSolution_iff M y K zStar).mp hsol |>.1
  obtain ⟨hK0, hKp⟩ := kSimplex_nonempty_iff.mp ⟨zStar, hz_mem⟩
  obtain ⟨zHat, -, hHatSol, -, -, htend⟩ := tendsto_cosharpPDIter M y hK0 hKp hγ hτ hγτM z₀ u₀
  rwa [huniq zHat hHatSol] at htend

/-- Concrete period-$2$ CoShaRP counterexample on $\Delta_2^1$ justifying the step-size bound
$\gamma \tau \|M\|^2 < 1$ over the un-squared inequality $\gamma \tau \le \|M\|^{-1}$: for
$M = \begin{pmatrix} 4 & 0 \end{pmatrix}$ ($\|M\| = 4$), $y = (2)$, $K = 1$, and
$\gamma = \tau = 1/2$, we have $\gamma \tau = 1/4 = \|M\|^{-1}$, $(1/2, 1/2)$ is the unique
CoShaRP solution, yet `cosharpPDIter` starting at $((1, 0), (1))$ alternates forever between
$((1, 0), (1))$ and $((0, 1), (-1))$ without converging. -/
theorem exists_cosharpPDIter_not_convergent_of_step_eq_inv_opNorm :
    ∃ (M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (y : EuclideanSpace ℝ (Fin 1)) (γ τ : ℝ≥0)
      (z₀ : EuclideanSpace ℝ (Fin 2)) (u₀ : EuclideanSpace ℝ (Fin 1)),
      0 < γ ∧ 0 < τ ∧ ‖M‖ = 4 ∧ (γ : ℝ) * (τ : ℝ) = ‖M‖⁻¹ ∧
      1 < (γ : ℝ) * (τ : ℝ) * ‖M‖ ^ 2 ∧
      (∀ z, IsCosharpSolution M y 1 z ↔ z = !₂[(1 / 2 : ℝ), 1 / 2]) ∧
      (∀ k : ℕ, cosharpPDIter M y 1 γ τ z₀ u₀ (2 * k) = (z₀, u₀)) ∧
      ¬ ∃ zLim : EuclideanSpace ℝ (Fin 2),
        Tendsto (fun t ↦ (cosharpPDIter M y 1 γ τ z₀ u₀ t).1) atTop (𝓝 zLim) := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := !![(4 : ℝ), 0]
  let M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    A.toEuclideanLin.toContinuousLinearMap
  let y : EuclideanSpace ℝ (Fin 1) := !₂[(2 : ℝ)]
  let γ : ℝ≥0 := 1 / 2
  let z₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  let z₁ : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 1]
  let u₀ : EuclideanSpace ℝ (Fin 1) := !₂[(1 : ℝ)]
  let u₁ : EuclideanSpace ℝ (Fin 1) := !₂[(-1 : ℝ)]
  have hM_apply : ∀ z : EuclideanSpace ℝ (Fin 2), M z 0 = 4 * z 0 := fun z ↦ by
    simp [M, A, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
  have hnorm1 : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ = |v 0| := fun v ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
  have hM_norm : ‖M‖ = 4 := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound M (by norm_num) fun z ↦ ?_) ?_
    · rw [hnorm1 (M z), hM_apply z, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hsq : |z 0| ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sq_abs]; linarith [sq_nonneg (z 1)]
      exact Real.le_sqrt_of_sq_le hsq |>.trans_eq (Real.sqrt_sq (norm_nonneg z))
    · have hz₀_norm : ‖z₀‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [z₀]
      have hMz₀_norm : ‖M z₀‖ = 4 := by rw [hnorm1 (M z₀), hM_apply z₀]; simp [z₀]
      have hle := M.le_opNorm z₀; rwa [hz₀_norm, mul_one, hMz₀_norm] at hle
  have hMadj : ∀ u : EuclideanSpace ℝ (Fin 1), M.adjoint u = !₂[4 * u 0, 0] := fun u ↦ by
    apply ext_inner_right ℝ; intro z
    rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply,
      Fin.sum_univ_one, Fin.sum_univ_two, hM_apply z]
    simp; ring
  have hγ : (0 : ℝ≥0) < γ := by norm_num [γ]
  have hstep0 : cosharpPDStep M y 1 γ γ (z₀, u₀) = (z₁, u₁) := by
    have harg1 : z₀ - (γ : ℝ) • M.adjoint u₀ = !₂[(-1 : ℝ), 0] := by
      rw [hMadj u₀]; ext i; fin_cases i <;> simp [z₀, u₀, γ]; norm_num
    have hsum1 : BoxProjection.waterFillSum (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1)
        !₂[(-1 : ℝ), 0] (-1) = 1 := by
      simp [BoxProjection.waterFillSum_def, BoxProjection.waterFillVec_apply, Fin.sum_univ_two]
    have hfst : (cosharpPDStep M y 1 γ γ (z₀, u₀)).1 = z₁ := by
      rw [cosharpPDStep_fst, harg1,
        ← BoxProjection.waterFillVec_eq_boxSimplexProj (fun _ ↦ zero_le_one) hsum1]
      ext i; fin_cases i <;> simp [BoxProjection.waterFillVec_apply, z₁]
    refine Prod.ext hfst ?_
    have hsnd := cosharpPDStep_snd_eq_div_max M y 1 γ γ (z₀, u₀); dsimp only at hsnd
    rw [hsnd, hfst]
    have hw : u₀ - (γ : ℝ) • (M (z₀ - (2 : ℝ) • z₁) + y) = !₂[(-2 : ℝ)] := by
      ext i; rw [Subsingleton.elim i 0]
      simp [PiLp.sub_apply, hM_apply, z₀, z₁, u₀, y, γ]; norm_num
    rw [hw, hnorm1 !₂[(-2 : ℝ)]]
    ext i; rw [Subsingleton.elim i 0]; simp [u₁]
  have hstep1 : cosharpPDStep M y 1 γ γ (z₁, u₁) = (z₀, u₀) := by
    have harg1 : z₁ - (γ : ℝ) • M.adjoint u₁ = !₂[(2 : ℝ), 1] := by
      rw [hMadj u₁]; ext i; fin_cases i <;> simp [z₁, u₁, γ]; norm_num
    have hsum1 : BoxProjection.waterFillSum (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1)
        !₂[(2 : ℝ), 1] 1 = 1 := by
      simp [BoxProjection.waterFillSum_def, BoxProjection.waterFillVec_apply, Fin.sum_univ_two]
      norm_num
    have hfst : (cosharpPDStep M y 1 γ γ (z₁, u₁)).1 = z₀ := by
      rw [cosharpPDStep_fst, harg1,
        ← BoxProjection.waterFillVec_eq_boxSimplexProj (fun _ ↦ zero_le_one) hsum1]
      ext i; fin_cases i <;> simp [BoxProjection.waterFillVec_apply, z₀]; norm_num
    refine Prod.ext hfst ?_
    have hsnd := cosharpPDStep_snd_eq_div_max M y 1 γ γ (z₁, u₁); dsimp only at hsnd
    rw [hsnd, hfst]
    have hw : u₁ - (γ : ℝ) • (M (z₁ - (2 : ℝ) • z₀) + y) = !₂[(2 : ℝ)] := by
      ext i; rw [Subsingleton.elim i 0]
      simp [PiLp.sub_apply, hM_apply, z₀, z₁, u₁, y, γ]; norm_num
    rw [hw, hnorm1 !₂[(2 : ℝ)]]
    ext i; rw [Subsingleton.elim i 0]; simp [u₀]
  have hcycle : ∀ k : ℕ, cosharpPDIter M y 1 γ γ z₀ u₀ (2 * k) = (z₀, u₀) ∧
      cosharpPDIter M y 1 γ γ z₀ u₀ (2 * k + 1) = (z₁, u₁) := fun k ↦ by
    induction k with
    | zero => exact ⟨rfl, by rw [cosharpPDIter_succ, cosharpPDIter_zero, hstep0]⟩
    | succ s ih =>
      have heven : cosharpPDIter M y 1 γ γ z₀ u₀ (2 * (s + 1)) = (z₀, u₀) := by
        rw [show 2 * (s + 1) = (2 * s + 1) + 1 by omega, cosharpPDIter_succ, ih.2, hstep1]
      exact ⟨heven, by rw [cosharpPDIter_succ, heven, hstep0]⟩
  let zStar : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 2 : ℝ), 1 / 2]
  have hzStar_mem : zStar ∈ kSimplex 2 1 := mem_kSimplex_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> simp [zStar] <;> norm_num,
      by simp [zStar, Fin.sum_univ_two]; norm_num⟩
  have hMzStar : M zStar = y := by
    ext i; rw [Subsingleton.elim i 0, hM_apply]; simp [zStar, y]; norm_num
  have hinj : ∀ z ∈ kSimplex 2 1, M z = y → z = zStar := fun z hz hMz ↦ by
    rw [mem_kSimplex_iff, Fin.sum_univ_two] at hz
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hMz
    rw [hM_apply] at h0; simp only [y, Matrix.cons_val_zero] at h0
    ext i; fin_cases i <;> simp [zStar] <;> linarith [hz.2]
  have huniq := isCosharpSolution_of_eq_and_inj hzStar_mem hMzStar hinj
  refine ⟨M, y, γ, γ, z₀, u₀, hγ, hγ, hM_norm,
    by rw [hM_norm]; push_cast [γ]; norm_num,
    by rw [hM_norm]; push_cast [γ]; norm_num,
    fun z ↦ ⟨huniq.2 z, fun h ↦ h ▸ huniq.1⟩, fun k ↦ (hcycle k).1, ?_⟩
  rintro ⟨zLim, htend⟩
  have heven_tend : Tendsto (fun k : ℕ ↦ (cosharpPDIter M y 1 γ γ z₀ u₀ (2 * k)).1)
      atTop (𝓝 zLim) := htend.comp (StrictMono.tendsto_atTop fun a b hab ↦ by omega)
  have hodd_tend : Tendsto (fun k : ℕ ↦ (cosharpPDIter M y 1 γ γ z₀ u₀ (2 * k + 1)).1)
      atTop (𝓝 zLim) := htend.comp (StrictMono.tendsto_atTop fun a b hab ↦ by omega)
  rw [show (fun k : ℕ ↦ (cosharpPDIter M y 1 γ γ z₀ u₀ (2 * k)).1) = fun _ ↦ z₀ from
    funext fun k ↦ congrArg Prod.fst (hcycle k).1] at heven_tend
  rw [show (fun k : ℕ ↦ (cosharpPDIter M y 1 γ γ z₀ u₀ (2 * k + 1)).1) = fun _ ↦ z₁ from
    funext fun k ↦ congrArg Prod.fst (hcycle k).2] at hodd_tend
  have hz01 : z₀ = z₁ := (tendsto_nhds_unique tendsto_const_nhds heven_tend).trans
    (tendsto_nhds_unique hodd_tend tendsto_const_nhds)
  have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hz01; simp [z₀, z₁] at hc

/-- Bounded-horizon primal–dual solver with residual early stopping: runs `cosharpPDIter` for
`t = 0, …, T`, returning `z_{t+1}` at the earliest iteration `t ≤ T` satisfying
`‖M z_t - y‖ ≤ eps`, and returning `z_T` if no iterate up to `T` meets the tolerance. -/
def cosharpAlg1 {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (K : ℝ) (γ τ : ℝ≥0) (T : ℕ) (eps : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin p)) (u₀ : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin p) :=
  match (List.range (T + 1)).find?
      (fun t ↦ decide (‖M (cosharpPDIter M y K γ τ z₀ u₀ t).1 - y‖ ≤ eps)) with
  | some t => (cosharpPDIter M y K γ τ z₀ u₀ (t + 1)).1
  | none => (cosharpPDIter M y K γ τ z₀ u₀ T).1

/-- Defining equation for `cosharpAlg1`. -/
theorem cosharpAlg1_def {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (K : ℝ) (γ τ : ℝ≥0) (T : ℕ) (eps : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin p)) (u₀ : EuclideanSpace ℝ (Fin m)) :
    cosharpAlg1 M y K γ τ T eps z₀ u₀ =
      match (List.range (T + 1)).find?
          (fun t ↦ decide (‖M (cosharpPDIter M y K γ τ z₀ u₀ t).1 - y‖ ≤ eps)) with
      | some t => (cosharpPDIter M y K γ τ z₀ u₀ (t + 1)).1
      | none => (cosharpPDIter M y K γ τ z₀ u₀ T).1 := (rfl)

/-- Full-horizon branch of `cosharpAlg1` when no `t ≤ T` satisfies `‖M z_t - y‖ ≤ eps`. -/
@[simp, grind =]
theorem cosharpAlg1_of_forall_gt {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (K : ℝ) (γ τ : ℝ≥0) (T : ℕ) (eps : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin p)) (u₀ : EuclideanSpace ℝ (Fin m))
    (h : ∀ t ≤ T, eps < ‖M (cosharpPDIter M y K γ τ z₀ u₀ t).1 - y‖) :
    cosharpAlg1 M y K γ τ T eps z₀ u₀ = (cosharpPDIter M y K γ τ z₀ u₀ T).1 := by
  rw [cosharpAlg1_def]
  have hnone : (List.range (T + 1)).find?
      (fun t ↦ decide (‖M (cosharpPDIter M y K γ τ z₀ u₀ t).1 - y‖ ≤ eps)) = none := by
    rw [List.find?_eq_none]
    intro t ht
    rw [List.mem_range] at ht
    simp [not_le_of_gt (h t (Nat.lt_succ_iff.mp ht))]
  rw [hnone]

/-- Feasibility of the `cosharpAlg1` output on `kSimplex p K` whenever `kSimplex p K` is nonempty
and either `1 ≤ T` or `z₀ ∈ kSimplex p K`. -/
theorem cosharpAlg1_mem_kSimplex {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) {K : ℝ} (hne : (kSimplex p K).Nonempty)
    (γ τ : ℝ≥0) {T : ℕ} (eps : ℝ)
    {z₀ : EuclideanSpace ℝ (Fin p)} (u₀ : EuclideanSpace ℝ (Fin m))
    (hInit : 1 ≤ T ∨ z₀ ∈ kSimplex p K) :
    cosharpAlg1 M y K γ τ T eps z₀ u₀ ∈ kSimplex p K := by
  rw [cosharpAlg1_def]
  cases (List.range (T + 1)).find?
      (fun t ↦ decide (‖M (cosharpPDIter M y K γ τ z₀ u₀ t).1 - y‖ ≤ eps)) with
  | some t => exact cosharpPDIter_succ_fst_mem_kSimplex M y hne γ τ z₀ u₀ t
  | none =>
    cases T with
    | zero =>
      rcases hInit with h1 | hz₀
      · omega
      · simpa using hz₀
    | succ s => exact cosharpPDIter_succ_fst_mem_kSimplex M y hne γ τ z₀ u₀ s

/-- Early-exit residual certificate for `cosharpAlg1`: when an iterate `t ≤ T` achieves
`‖M z_t - y‖ ≤ eps`, `cosharpAlg1` stops at the earliest such `t`, returns `z_{t+1}`, and
satisfies `‖M z_{t+1} - y‖ ≤ eps + ‖M‖ * ‖z_{t+1} - z_t‖`. -/
theorem cosharpAlg1_early_exit_residual {m p : ℕ}
    (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (K : ℝ) (γ τ : ℝ≥0) (T : ℕ) (eps : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin p)) (u₀ : EuclideanSpace ℝ (Fin m))
    (hex : ∃ t ≤ T, ‖M (cosharpPDIter M y K γ τ z₀ u₀ t).1 - y‖ ≤ eps) :
    ∃ t ≤ T,
      cosharpAlg1 M y K γ τ T eps z₀ u₀ = (cosharpPDIter M y K γ τ z₀ u₀ (t + 1)).1 ∧
      ‖M (cosharpPDIter M y K γ τ z₀ u₀ t).1 - y‖ ≤ eps ∧
      (∀ s < t, eps < ‖M (cosharpPDIter M y K γ τ z₀ u₀ s).1 - y‖) ∧
      ‖M (cosharpAlg1 M y K γ τ T eps z₀ u₀) - y‖ ≤
        eps + ‖M‖ * ‖(cosharpPDIter M y K γ τ z₀ u₀ (t + 1)).1 -
          (cosharpPDIter M y K γ τ z₀ u₀ t).1‖ := by
  let pPred : ℕ → Bool := fun t ↦ decide (‖M (cosharpPDIter M y K γ τ z₀ u₀ t).1 - y‖ ≤ eps)
  have hnot_none : (List.range (T + 1)).find? pPred ≠ none := by
    intro hnone
    obtain ⟨t₀, ht₀_le, ht₀_res⟩ := hex
    have hfalse := List.find?_eq_none.mp hnone t₀ (List.mem_range.mpr (Nat.lt_succ_of_le ht₀_le))
    simp [pPred, ht₀_res] at hfalse
  obtain ⟨t, ht_find⟩ := Option.ne_none_iff_exists'.mp hnot_none
  have hout : cosharpAlg1 M y K γ τ T eps z₀ u₀ = (cosharpPDIter M y K γ τ z₀ u₀ (t + 1)).1 := by
    rw [cosharpAlg1_def]; change (match (List.range (T + 1)).find? pPred with
      | some s => (cosharpPDIter M y K γ τ z₀ u₀ (s + 1)).1
      | none => (cosharpPDIter M y K γ τ z₀ u₀ T).1) = _
    rw [ht_find]
  obtain ⟨ht_true, as, bs, hrange_eq, has_false⟩ := List.find?_eq_some_iff_append.mp ht_find
  have ht_mem : t ∈ List.range (T + 1) := by rw [hrange_eq]; simp
  have ht_le : t ≤ T := Nat.lt_succ_iff.mp (List.mem_range.mp ht_mem)
  have ht_res : ‖M (cosharpPDIter M y K γ τ z₀ u₀ t).1 - y‖ ≤ eps := by
    simpa [pPred] using ht_true
  have has_len : as.length = t := by
    have hget : (List.range (T + 1))[as.length]'(by rw [hrange_eq]; simp) = t := by
      simp [hrange_eq]
    simpa using hget
  refine ⟨t, ht_le, hout, ht_res, fun s hs ↦ ?_, ?_⟩
  · have hs_mem_as : s ∈ as := by
      have hs_lt_T1 : s < T + 1 := by omega
      have hget_range : (List.range (T + 1))[s]'(by simp [hs_lt_T1]) = s := by simp
      have hget_app : (as ++ t :: bs)[s]'(by simp [has_len]; omega) = as[s]'(by omega) :=
        List.getElem_append_left (by omega)
      have hs_eq : as[s]'(by omega) = s := by
        simpa [hrange_eq, hget_app] using hget_range
      exact hs_eq ▸ List.getElem_mem (by omega)
    have hf := has_false s hs_mem_as
    simpa [pPred] using hf
  · rw [hout]
    set z_t := (cosharpPDIter M y K γ τ z₀ u₀ t).1
    set z_next := (cosharpPDIter M y K γ τ z₀ u₀ (t + 1)).1
    have hsplit : M z_next - y = (M z_t - y) + M (z_next - z_t) := by rw [map_sub]; abel
    calc ‖M z_next - y‖
        = ‖(M z_t - y) + M (z_next - z_t)‖ := congrArg norm hsplit
      _ ≤ ‖M z_t - y‖ + ‖M (z_next - z_t)‖ := norm_add_le _ _
      _ ≤ eps + ‖M‖ * ‖z_next - z_t‖ := add_le_add ht_res (M.le_opNorm (z_next - z_t))

end PrimalDualAlgorithm

/-! ### 3. Descending-score non-overlapping image formation -/

section ImageFormation

/-- Descending-order index permutation $T \in S_p$ sorting the entries of $z \in \mathbb{R}^p$
from largest to smallest. -/
def sortDescIndices {p : ℕ} (z : EuclideanSpace ℝ (Fin p)) : Equiv.Perm (Fin p) :=
  Tuple.sort (fun i ↦ -z i)

/-- Unapplied definitional equation for `sortDescIndices`. -/
theorem sortDescIndices_def {p : ℕ} (z : EuclideanSpace ℝ (Fin p)) :
    sortDescIndices z = Tuple.sort (fun i ↦ -z i) := (rfl)

/-- Evaluation of `sortDescIndices z` at position `i`. -/
theorem sortDescIndices_apply {p : ℕ} (z : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    sortDescIndices z i = Tuple.sort (fun k ↦ -z k) i := (rfl)

/-- `i ↦ z (sortDescIndices z i)` is antitone (non-increasing): `i ≤ j → z (T j) ≤ z (T i)`. -/
theorem sortDescIndices_antitone {p : ℕ} (z : EuclideanSpace ℝ (Fin p)) :
    Antitone (fun i : Fin p ↦ z (sortDescIndices z i)) := fun i j hij ↦ by
  have hmono := Tuple.monotone_sort (fun k : Fin p ↦ -z k) hij
  simp only [Function.comp_apply, ← sortDescIndices_apply] at hmono
  exact neg_le_neg_iff.mp hmono

/-- Single greedy image-formation step: given current `(xBar, s)`, adds atom `Ψ idx` and
increments `s` if `s < K`, the data residual `‖A (xBar + Ψ idx) - y‖ ≤ ‖A xBar - y‖` does not
increase, and the non-overlap inner product `⟪xBar, Ψ idx⟫ ≤ 0` holds. -/
def imageFormationStep {m n p : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Ψ : Fin p → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (K : ℕ) (idx : Fin p) (st : EuclideanSpace ℝ (Fin n) × ℕ) :
    EuclideanSpace ℝ (Fin n) × ℕ :=
  if st.2 < K ∧ ‖A (st.1 + Ψ idx) - y‖ ≤ ‖A st.1 - y‖ ∧ ⟪st.1, Ψ idx⟫ ≤ 0 then
    (st.1 + Ψ idx, st.2 + 1)
  else st

/-- Unapplied definitional equation for `imageFormationStep`. -/
theorem imageFormationStep_def {m n p : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Ψ : Fin p → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) (K : ℕ) :
    imageFormationStep A Ψ y K = fun idx st ↦
      if st.2 < K ∧ ‖A (st.1 + Ψ idx) - y‖ ≤ ‖A st.1 - y‖ ∧ ⟪st.1, Ψ idx⟫ ≤ 0 then
        (st.1 + Ψ idx, st.2 + 1)
      else st := (rfl)

/-- Pointwise evaluation formula for `imageFormationStep`. -/
@[simp, grind =]
theorem imageFormationStep_apply {m n p : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Ψ : Fin p → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (K : ℕ) (idx : Fin p) (st : EuclideanSpace ℝ (Fin n) × ℕ) :
    imageFormationStep A Ψ y K idx st =
      if st.2 < K ∧ ‖A (st.1 + Ψ idx) - y‖ ≤ ‖A st.1 - y‖ ∧ ⟪st.1, Ψ idx⟫ ≤ 0 then
        (st.1 + Ψ idx, st.2 + 1)
      else st := (rfl)

/-- Prefix trace of greedy image formation after scanning the top `k` (`k ≤ p`) sorted atom
indices. -/
def imageFormationPrefix {m n p : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Ψ : Fin p → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (K : ℕ) (z : EuclideanSpace ℝ (Fin p)) (k : ℕ) (hk : k ≤ p) :
    EuclideanSpace ℝ (Fin n) × ℕ :=
  Fin.foldl k
    (fun st i ↦ imageFormationStep A Ψ y K (sortDescIndices z ⟨i.1, i.2.trans_le hk⟩) st) (0, 0)

/-- Definitional equation for `imageFormationPrefix`. -/
theorem imageFormationPrefix_def {m n p : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Ψ : Fin p → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (K : ℕ) (z : EuclideanSpace ℝ (Fin p)) (k : ℕ) (hk : k ≤ p) :
    imageFormationPrefix A Ψ y K z k hk = Fin.foldl k
      (fun st i ↦ imageFormationStep A Ψ y K (sortDescIndices z ⟨i.1, i.2.trans_le hk⟩) st)
      (0, 0) := (rfl)

/-- Initial prefix state at `k = 0`. -/
@[simp, grind =]
theorem imageFormationPrefix_zero {m n p : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Ψ : Fin p → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (K : ℕ) (z : EuclideanSpace ℝ (Fin p)) (h0 : 0 ≤ p) :
    imageFormationPrefix A Ψ y K z 0 h0 = (0, 0) := Fin.foldl_zero _ _

/-- One-step recursion of `imageFormationPrefix` from `k` to `k + 1`. -/
@[simp, grind =]
theorem imageFormationPrefix_succ {m n p : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Ψ : Fin p → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (K : ℕ) (z : EuclideanSpace ℝ (Fin p)) (k : ℕ) (hk : k + 1 ≤ p) :
    imageFormationPrefix A Ψ y K z (k + 1) hk =
      imageFormationStep A Ψ y K (sortDescIndices z ⟨k, hk⟩)
        (imageFormationPrefix A Ψ y K z k (Nat.le_of_succ_le hk)) := by
  rw [imageFormationPrefix_def, Fin.foldl_succ_last]; rfl

/-- Greedy non-overlapping image formation from shape coefficients: sorts `z` in descending order
and accumulates at most `K` non-overlapping atoms that do not increase `‖A x - y‖`. -/
def imageFormation {m n p : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Ψ : Fin p → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (K : ℕ) (z : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin n) × ℕ :=
  Fin.foldl p (fun st i ↦ imageFormationStep A Ψ y K (sortDescIndices z i) st) (0, 0)

/-- Unapplied definitional equation for `imageFormation`. -/
theorem imageFormation_def {m n p : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Ψ : Fin p → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) (K : ℕ) :
    imageFormation A Ψ y K = fun z ↦
      Fin.foldl p (fun st i ↦ imageFormationStep A Ψ y K (sortDescIndices z i) st) (0, 0) := (rfl)

/-- Pointwise evaluation formula for `imageFormation`. -/
@[simp, grind =]
theorem imageFormation_apply {m n p : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Ψ : Fin p → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (K : ℕ) (z : EuclideanSpace ℝ (Fin p)) :
    imageFormation A Ψ y K z =
      Fin.foldl p (fun st i ↦ imageFormationStep A Ψ y K (sortDescIndices z i) st) (0, 0) := (rfl)

/-- `imageFormation` equals `imageFormationPrefix` at full length `k = p`. -/
theorem imageFormation_eq_prefix {m n p : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Ψ : Fin p → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (K : ℕ) (z : EuclideanSpace ℝ (Fin p)) :
    imageFormation A Ψ y K z = imageFormationPrefix A Ψ y K z p le_rfl := (rfl)

/-- Set of accepted dictionary indices after the first `k` (`k ≤ p`) greedy steps. -/
def imageFormationAcceptedPrefix {m n p : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Ψ : Fin p → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (K : ℕ) (z : EuclideanSpace ℝ (Fin p)) : (k : ℕ) → k ≤ p → Finset (Fin p)
  | 0, _ => ∅
  | k + 1, hk =>
      if (imageFormationPrefix A Ψ y K z k (Nat.le_of_succ_le hk)).2 < K ∧
          ‖A ((imageFormationPrefix A Ψ y K z k (Nat.le_of_succ_le hk)).1 +
              Ψ (sortDescIndices z ⟨k, hk⟩)) - y‖ ≤
            ‖A (imageFormationPrefix A Ψ y K z k (Nat.le_of_succ_le hk)).1 - y‖ ∧
          ⟪(imageFormationPrefix A Ψ y K z k (Nat.le_of_succ_le hk)).1,
            Ψ (sortDescIndices z ⟨k, hk⟩)⟫ ≤ 0 then
        insert (sortDescIndices z ⟨k, hk⟩)
          (imageFormationAcceptedPrefix A Ψ y K z k (Nat.le_of_succ_le hk))
      else
        imageFormationAcceptedPrefix A Ψ y K z k (Nat.le_of_succ_le hk)

/-- Initial accepted index set at `k = 0`. -/
@[simp, grind =]
theorem imageFormationAcceptedPrefix_zero {m n p : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Ψ : Fin p → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (K : ℕ) (z : EuclideanSpace ℝ (Fin p)) (h0 : 0 ≤ p) :
    imageFormationAcceptedPrefix A Ψ y K z 0 h0 = ∅ := (rfl)

/-- One-step recursion for `imageFormationAcceptedPrefix`. -/
@[simp, grind =]
theorem imageFormationAcceptedPrefix_succ {m n p : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Ψ : Fin p → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (K : ℕ) (z : EuclideanSpace ℝ (Fin p)) (k : ℕ) (hk : k + 1 ≤ p) :
    imageFormationAcceptedPrefix A Ψ y K z (k + 1) hk =
      if (imageFormationPrefix A Ψ y K z k (Nat.le_of_succ_le hk)).2 < K ∧
          ‖A ((imageFormationPrefix A Ψ y K z k (Nat.le_of_succ_le hk)).1 +
              Ψ (sortDescIndices z ⟨k, hk⟩)) - y‖ ≤
            ‖A (imageFormationPrefix A Ψ y K z k (Nat.le_of_succ_le hk)).1 - y‖ ∧
          ⟪(imageFormationPrefix A Ψ y K z k (Nat.le_of_succ_le hk)).1,
            Ψ (sortDescIndices z ⟨k, hk⟩)⟫ ≤ 0 then
        insert (sortDescIndices z ⟨k, hk⟩)
          (imageFormationAcceptedPrefix A Ψ y K z k (Nat.le_of_succ_le hk))
      else
        imageFormationAcceptedPrefix A Ψ y K z k (Nat.le_of_succ_le hk) := (rfl)

/-- Final `Finset (Fin p)` of atom indices accepted by `imageFormation`. -/
def imageFormationAccepted {m n p : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Ψ : Fin p → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (K : ℕ) (z : EuclideanSpace ℝ (Fin p)) : Finset (Fin p) :=
  imageFormationAcceptedPrefix A Ψ y K z p le_rfl

/-- Unapplied definitional equation for `imageFormationAccepted`. -/
theorem imageFormationAccepted_def {m n p : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Ψ : Fin p → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) (K : ℕ) :
    imageFormationAccepted A Ψ y K = fun z ↦ imageFormationAcceptedPrefix A Ψ y K z p le_rfl :=
  (rfl)

/-- Evaluation of `imageFormationAccepted`. -/
@[simp, grind =]
theorem imageFormationAccepted_apply {m n p : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Ψ : Fin p → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (K : ℕ) (z : EuclideanSpace ℝ (Fin p)) :
    imageFormationAccepted A Ψ y K z = imageFormationAcceptedPrefix A Ψ y K z p le_rfl := (rfl)

private lemma finset_sum_euclidean_apply {n p : ℕ} (s : Finset (Fin p))
    (Ψ : Fin p → EuclideanSpace ℝ (Fin n)) (v : Fin n) :
    (∑ a ∈ s, Ψ a) v = ∑ a ∈ s, Ψ a v := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons c t hc iht => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, iht]

private lemma imageFormationPrefix_invariants {m n p : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Ψ : Fin p → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (K : ℕ) (z : EuclideanSpace ℝ (Fin p)) (k : ℕ) (hk : k ≤ p) :
    (∀ a ∈ imageFormationAcceptedPrefix A Ψ y K z k hk,
      ((sortDescIndices z).symm a : ℕ) < k) ∧
    (imageFormationPrefix A Ψ y K z k hk).1 =
      ∑ a ∈ imageFormationAcceptedPrefix A Ψ y K z k hk, Ψ a ∧
    (imageFormationPrefix A Ψ y K z k hk).2 =
      (imageFormationAcceptedPrefix A Ψ y K z k hk).card ∧
    (imageFormationPrefix A Ψ y K z k hk).2 ≤ K ∧
    ‖A (imageFormationPrefix A Ψ y K z k hk).1 - y‖ ≤ ‖y‖ := by
  induction k with
  | zero => simp [imageFormationPrefix_zero, imageFormationAcceptedPrefix_zero]
  | succ s ih =>
    have hs : s ≤ p := Nat.le_of_succ_le hk
    obtain ⟨hidx_lt, hsum, hcard, hleK, hres⟩ := ih hs
    rw [imageFormationPrefix_succ, imageFormationAcceptedPrefix_succ, imageFormationStep_apply]
    set st := imageFormationPrefix A Ψ y K z s hs
    set idx := sortDescIndices z ⟨s, hk⟩
    set prev := imageFormationAcceptedPrefix A Ψ y K z s hs
    split_ifs with hcond
    · have hnotMem : idx ∉ prev := fun hmem ↦ by
        have hlt := hidx_lt idx hmem; simp [idx] at hlt
      refine ⟨fun a ha ↦ ?_, ?_, ?_, by omega, hcond.2.1.trans hres⟩
      · rcases Finset.mem_insert.mp ha with rfl | ha_prev
        · simp [idx]
        · exact Nat.lt_succ_of_lt (hidx_lt a ha_prev)
      · rw [Finset.sum_insert hnotMem, ← hsum, add_comm]
      · rw [Finset.card_insert_of_notMem hnotMem, ← hcard]
    · exact ⟨fun a ha ↦ Nat.lt_succ_of_lt (hidx_lt a ha), hsum, hcard, hleK, hres⟩

/-- `imageFormation` selects at most `K` dictionary atoms: `(imageFormation A Ψ y K z).2 ≤ K`. -/
theorem imageFormation_count_le {m n p : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Ψ : Fin p → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (K : ℕ) (z : EuclideanSpace ℝ (Fin p)) :
    (imageFormation A Ψ y K z).2 ≤ K := by
  rw [imageFormation_eq_prefix]
  exact (imageFormationPrefix_invariants A Ψ y K z p le_rfl).2.2.2.1

/-- `imageFormation` never increases the measurement residual above its initial value `‖y‖`
at `0`: `‖A (imageFormation A Ψ y K z).1 - y‖ ≤ ‖y‖`. -/
theorem imageFormation_residual_le_norm {m n p : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Ψ : Fin p → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (K : ℕ) (z : EuclideanSpace ℝ (Fin p)) :
    ‖A (imageFormation A Ψ y K z).1 - y‖ ≤ ‖y‖ := by
  rw [imageFormation_eq_prefix]
  exact (imageFormationPrefix_invariants A Ψ y K z p le_rfl).2.2.2.2

/-- Non-overlapping support guarantee of `imageFormation`: when all dictionary atoms are voxelwise
nonnegative (`∀ idx v, 0 ≤ Ψ idx v`), every accepted atom has disjoint voxel support from the
running accumulator (`x_before v * Ψ idx v = 0`, hence `x_before v = 0 ∨ Ψ idx v = 0`), the output
image equals `∑ idx ∈ imageFormationAccepted ..., Ψ idx` with cardinality
`(imageFormation ...).2 ≤ K`, and accepted atoms have pairwise disjoint supports. -/
theorem imageFormation_nonoverlap_of_nonneg {m n p : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {Ψ : Fin p → EuclideanSpace ℝ (Fin n)} (hΨ : ∀ idx v, 0 ≤ Ψ idx v)
    (y : EuclideanSpace ℝ (Fin m)) (K : ℕ) (z : EuclideanSpace ℝ (Fin p)) :
    (imageFormation A Ψ y K z).1 = ∑ idx ∈ imageFormationAccepted A Ψ y K z, Ψ idx ∧
    (imageFormationAccepted A Ψ y K z).card = (imageFormation A Ψ y K z).2 ∧
    (imageFormationAccepted A Ψ y K z).card ≤ K ∧
    (∀ i : Fin p,
      let st := imageFormationPrefix A Ψ y K z i.1 i.2.le
      let idx := sortDescIndices z i
      ⟪st.1, Ψ idx⟫ ≤ 0 →
        ∀ v : Fin n, st.1 v * Ψ idx v = 0 ∧ (st.1 v = 0 ∨ Ψ idx v = 0)) ∧
    (∀ a ∈ imageFormationAccepted A Ψ y K z, ∀ b ∈ imageFormationAccepted A Ψ y K z,
      a ≠ b → ∀ v : Fin n, Ψ a v * Ψ b v = 0 ∧ (Ψ a v = 0 ∨ Ψ b v = 0)) := by
  have hinv_full := imageFormationPrefix_invariants A Ψ y K z p le_rfl
  have hstep_disj : ∀ (k : ℕ) (hk : k < p),
      let st := imageFormationPrefix A Ψ y K z k hk.le
      let idx := sortDescIndices z ⟨k, hk⟩
      ⟪st.1, Ψ idx⟫ ≤ 0 →
        ∀ v : Fin n, st.1 v * Ψ idx v = 0 ∧ (st.1 v = 0 ∨ Ψ idx v = 0) := by
    intro k hk st idx hinner v
    have hst_sum := (imageFormationPrefix_invariants A Ψ y K z k hk.le).2.1
    have hst_nonneg : ∀ w : Fin n, 0 ≤ st.1 w := fun w ↦ by
      rw [hst_sum, finset_sum_euclidean_apply]
      exact Finset.sum_nonneg fun a _ ↦ hΨ a w
    have hsum_nonneg : 0 ≤ ∑ w : Fin n, st.1 w * Ψ idx w :=
      Finset.sum_nonneg fun w _ ↦ mul_nonneg (hst_nonneg w) (hΨ idx w)
    have hinner_eq : ⟪st.1, Ψ idx⟫ = ∑ w : Fin n, st.1 w * Ψ idx w := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun w _ ↦ by simp [mul_comm]
    have hsum_zero : ∑ w : Fin n, st.1 w * Ψ idx w = 0 :=
      le_antisymm (hinner_eq ▸ hinner) hsum_nonneg
    have hv_zero : st.1 v * Ψ idx v = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
        mul_nonneg (hst_nonneg w) (hΨ idx w)).mp hsum_zero v (Finset.mem_univ v)
    exact ⟨hv_zero, mul_eq_zero.mp hv_zero⟩
  have hpair_prefix : ∀ (k : ℕ) (hk : k ≤ p),
      ∀ a ∈ imageFormationAcceptedPrefix A Ψ y K z k hk,
      ∀ b ∈ imageFormationAcceptedPrefix A Ψ y K z k hk,
        a ≠ b → ∀ v : Fin n, Ψ a v * Ψ b v = 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ s ih =>
      have hs : s ≤ p := Nat.le_of_succ_le hk
      rw [imageFormationAcceptedPrefix_succ]
      set st := imageFormationPrefix A Ψ y K z s hs
      set idx := sortDescIndices z ⟨s, hk⟩
      set prev := imageFormationAcceptedPrefix A Ψ y K z s hs
      split_ifs with hcond
      · have hdisj := hstep_disj s hk hcond.2.2
        have hst_sum := (imageFormationPrefix_invariants A Ψ y K z s hs).2.1
        have hle_st : ∀ c ∈ prev, ∀ v : Fin n, Ψ c v ≤ st.1 v := fun c hc v ↦ by
          rw [hst_sum, finset_sum_euclidean_apply]
          exact Finset.single_le_sum (fun d _ ↦ hΨ d v) hc
        intro a ha b hb hab v
        rcases Finset.mem_insert.mp ha with rfl | ha_prev
        · rcases Finset.mem_insert.mp hb with rfl | hb_prev
          · exact absurd rfl hab
          · have hle : Ψ idx v * Ψ b v ≤ st.1 v * Ψ idx v := by
              rw [mul_comm (Ψ idx v) (Ψ b v)]
              exact mul_le_mul_of_nonneg_right (hle_st b hb_prev v) (hΨ idx v)
            linarith [mul_nonneg (hΨ idx v) (hΨ b v), (hdisj v).1]
        · rcases Finset.mem_insert.mp hb with rfl | hb_prev
          · have hle : Ψ a v * Ψ idx v ≤ st.1 v * Ψ idx v :=
              mul_le_mul_of_nonneg_right (hle_st a ha_prev v) (hΨ idx v)
            linarith [mul_nonneg (hΨ a v) (hΨ idx v), (hdisj v).1]
          · exact ih hs a ha_prev b hb_prev hab v
      · exact ih hs
  refine ⟨by rw [imageFormation_eq_prefix, imageFormationAccepted_apply]; exact hinv_full.2.1,
    by rw [imageFormation_eq_prefix, imageFormationAccepted_apply]; exact hinv_full.2.2.1.symm,
    by rw [imageFormationAccepted_apply, ← hinv_full.2.2.1]; exact hinv_full.2.2.2.1,
    fun i ↦ hstep_disj i.1 i.2, fun a ha b hb hab v ↦ ?_⟩
  rw [imageFormationAccepted_apply] at ha hb
  have hm := hpair_prefix p le_rfl a ha b hb hab v
  exact ⟨hm, mul_eq_zero.mp hm⟩

private lemma sortDescIndices_mem_iff_lt_of_sep {p K : ℕ} {S_true : Finset (Fin p)}
    {z : EuclideanSpace ℝ (Fin p)} (hcard : S_true.card = K)
    (hsep : ∀ a ∈ S_true, ∀ b ∉ S_true, z b < z a) :
    (∀ i : Fin p, (i : ℕ) < K → sortDescIndices z i ∈ S_true) ∧
      (Finset.univ.filter fun i : Fin p ↦ (i : ℕ) < K).image (sortDescIndices z) = S_true := by
  have hmem_of_lt : ∀ i : Fin p, (i : ℕ) < K → sortDescIndices z i ∈ S_true := by
    intro i hi
    by_contra hnot
    let T_img : Finset (Fin p) := S_true.image (sortDescIndices z).symm
    have hT_card : T_img.card = K := by
      rw [Finset.card_image_of_injective _ (sortDescIndices z).symm.injective, hcard]
    let pre_i : Finset (Fin p) := Finset.univ.filter fun j : Fin p ↦ j < i
    have hpre_card : pre_i.card = (i : ℕ) := by
      rw [show pre_i = Finset.Iio i by ext j; simp [pre_i], Fin.card_Iio]
    have hnot_sub : ¬ (T_img ⊆ pre_i) := fun hsub ↦ by
      have hle := Finset.card_le_card hsub; omega
    obtain ⟨j, hjT, hj_not⟩ := Finset.not_subset.mp hnot_sub
    have hij : i ≤ j := le_of_not_gt (by simpa [pre_i] using hj_not)
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hjT
    have hant : z (sortDescIndices z ((sortDescIndices z).symm a)) ≤ z (sortDescIndices z i) :=
      sortDescIndices_antitone z hij
    rw [Equiv.apply_symm_apply] at hant
    exact not_lt_of_ge hant (hsep a haS (sortDescIndices z i) hnot)
  refine ⟨hmem_of_lt, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact hmem_of_lt i (by simpa using hi)
  · have hKp : K ≤ p := hcard ▸ S_true.card_le_univ.trans_eq (Fintype.card_fin p)
    rw [Finset.card_image_of_injective _ (sortDescIndices z).injective, hcard]
    have hcard_filt : (Finset.univ.filter fun i : Fin p ↦ (i : ℕ) < K).card = K := by
      rcases eq_or_lt_of_le hKp with hEq | hlt
      · subst hEq
        have hall : (Finset.univ.filter fun i : Fin K ↦ (i : ℕ) < K) = Finset.univ := by
          ext i; simp
        rw [hall, Finset.card_fin]
      · have hIio : (Finset.univ.filter fun i : Fin p ↦ (i : ℕ) < K) =
            Finset.Iio (⟨K, hlt⟩ : Fin p) := by ext i; simp [Fin.lt_def]
        rw [hIio, Fin.card_Iio]
    omega

/-- Exact $K$-shape image recovery theorem for `imageFormation`: if `S_true` has cardinality `K`,
the coefficient vector `z` strictly separates `S_true` above its complement
(`∀ a ∈ S_true, ∀ b ∉ S_true, z b < z a`), the true atoms are pairwise non-overlapping
(`⟪Ψ a, Ψ b⟫ ≤ 0`), `y = ∑ a ∈ S_true, A (Ψ a)`, and the forward projections of distinct true
atoms have nonnegative inner products (`0 ≤ ⟪A (Ψ a), A (Ψ b)⟫`), then `imageFormation` accepts
precisely `S_true`, outputting `∑ a ∈ S_true, Ψ a` with count `K`. -/
theorem imageFormation_exact_recovery {m n p : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Ψ : Fin p → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (K : ℕ) (z : EuclideanSpace ℝ (Fin p)) (S_true : Finset (Fin p))
    (hcard : S_true.card = K)
    (hsep : ∀ a ∈ S_true, ∀ b ∉ S_true, z b < z a)
    (hoverlap : ∀ a ∈ S_true, ∀ b ∈ S_true, a ≠ b → ⟪Ψ a, Ψ b⟫ ≤ 0)
    (hy : y = ∑ a ∈ S_true, A (Ψ a))
    (hAΨ : ∀ a ∈ S_true, ∀ b ∈ S_true, a ≠ b → 0 ≤ ⟪A (Ψ a), A (Ψ b)⟫) :
    imageFormationAccepted A Ψ y K z = S_true ∧
    (imageFormation A Ψ y K z).1 = ∑ a ∈ S_true, Ψ a ∧
    (imageFormation A Ψ y K z).2 = K := by
  have hKp : K ≤ p := hcard ▸ S_true.card_le_univ.trans_eq (Fintype.card_fin p)
  obtain ⟨hmem_lt, himg_eq⟩ := sortDescIndices_mem_iff_lt_of_sep hcard hsep
  have hprefix_le_K : ∀ (k : ℕ) (hkK : k ≤ K),
      imageFormationAcceptedPrefix A Ψ y K z k (hkK.trans hKp) =
        (Finset.univ.filter fun i : Fin p ↦ (i : ℕ) < k).image (sortDescIndices z) := by
    intro k hkK
    induction k with
    | zero => simp
    | succ s ih =>
      have hsK : s ≤ K := Nat.le_of_succ_le hkK
      have hsp : s ≤ p := hsK.trans hKp
      have hsp1 : s + 1 ≤ p := hkK.trans hKp
      have hprev_eq := ih hsK
      rw [imageFormationAcceptedPrefix_succ]
      set st := imageFormationPrefix A Ψ y K z s hsp
      set idx := sortDescIndices z ⟨s, hsp1⟩
      set prev := imageFormationAcceptedPrefix A Ψ y K z s hsp
      have hinv := imageFormationPrefix_invariants A Ψ y K z s hsp
      have hprev_sub : prev ⊆ S_true := by
        rw [hprev_eq]; intro a ha
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        exact hmem_lt i ((by simpa using hi : (i : ℕ) < s).trans_le hsK)
      have hprev_card : prev.card = s := by
        rw [hprev_eq, Finset.card_image_of_injective _ (sortDescIndices z).injective]
        rw [show (Finset.univ.filter fun i : Fin p ↦ (i : ℕ) < s) =
          Finset.Iio (⟨s, hsp1⟩ : Fin p) by ext i; simp [Fin.lt_def], Fin.card_Iio]
      have hst_count : st.2 < K := by rw [hinv.2.2.1, hprev_card]; exact hkK
      have hidx_mem : idx ∈ S_true := hmem_lt ⟨s, hsp1⟩ hkK
      have hidx_notMem : idx ∉ prev := fun hmem ↦ by
        have hlt := hinv.1 idx hmem; simp [idx] at hlt
      have hinner_le : ⟪st.1, Ψ idx⟫ ≤ 0 := by
        rw [hinv.2.1, sum_inner]
        exact Finset.sum_nonpos fun a ha ↦
          hoverlap a (hprev_sub ha) idx hidx_mem fun hEq ↦ hidx_notMem (hEq ▸ ha)
      have hres_le : ‖A (st.1 + Ψ idx) - y‖ ≤ ‖A st.1 - y‖ := by
        classical
        let R := S_true \ insert idx prev
        have hsub_ins : insert idx prev ⊆ S_true := Finset.insert_subset hidx_mem hprev_sub
        have hy_split : y = ∑ a ∈ prev, A (Ψ a) + A (Ψ idx) + ∑ b ∈ R, A (Ψ b) := by
          rw [hy, ← Finset.sum_sdiff hsub_ins, Finset.sum_insert hidx_notMem]; abel
        have hAst : A st.1 = ∑ a ∈ prev, A (Ψ a) := by rw [hinv.2.1, map_sum]
        rw [show A (st.1 + Ψ idx) - y = -(∑ b ∈ R, A (Ψ b)) by rw [map_add, hAst, hy_split]; abel,
          show A st.1 - y = -(A (Ψ idx) + ∑ b ∈ R, A (Ψ b)) by rw [hAst, hy_split]; abel,
          norm_neg, norm_neg]
        have hcross_nonneg : 0 ≤ ⟪A (Ψ idx), ∑ b ∈ R, A (Ψ b)⟫ := by
          rw [inner_sum]
          refine Finset.sum_nonneg fun b hb ↦ ?_
          obtain ⟨hbS, hb_not⟩ := Finset.mem_sdiff.mp hb
          exact hAΨ idx hidx_mem b hbS fun hEq ↦ hb_not (hEq ▸ Finset.mem_insert_self idx prev)
        have hsq : ‖∑ b ∈ R, A (Ψ b)‖ ^ 2 ≤ ‖A (Ψ idx) + ∑ b ∈ R, A (Ψ b)‖ ^ 2 := by
          rw [norm_add_sq_real]; linarith [sq_nonneg ‖A (Ψ idx)‖]
        exact Real.le_sqrt_of_sq_le hsq |>.trans_eq (Real.sqrt_sq (norm_nonneg _))
      have hcond : st.2 < K ∧ ‖A (st.1 + Ψ idx) - y‖ ≤ ‖A st.1 - y‖ ∧ ⟪st.1, Ψ idx⟫ ≤ 0 :=
        ⟨hst_count, hres_le, hinner_le⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, hprev_eq]
      ext a
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨⟨s, hsp1⟩, Nat.lt_succ_self s, rfl⟩
        · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact Or.inr ⟨i, hlt, rfl⟩
        · exact Or.inl (congrArg (sortDescIndices z) (Fin.ext heq))
  have hK_eq : imageFormationAcceptedPrefix A Ψ y K z K hKp = S_true :=
    (hprefix_le_K K le_rfl).trans himg_eq
  have htail : ∀ (k : ℕ) (hk : k ≤ p), K ≤ k →
      imageFormationAcceptedPrefix A Ψ y K z k hk = S_true := by
    intro k hk hKk
    induction k with
    | zero =>
      have hK0 : K = 0 := Nat.eq_zero_of_le_zero hKk
      subst hK0; exact hK_eq
    | succ s ih =>
      rcases eq_or_lt_of_le hKk with hEq | hlt
      · subst hEq; exact hK_eq
      · have hsK : K ≤ s := Nat.lt_succ_iff.mp hlt
        have hs : s ≤ p := Nat.le_of_succ_le hk
        have hprev := ih hs hsK
        rw [imageFormationAcceptedPrefix_succ]
        have hinv := imageFormationPrefix_invariants A Ψ y K z s hs
        have hcnt : (imageFormationPrefix A Ψ y K z s hs).2 = K := by
          rw [hinv.2.2.1, hprev, hcard]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by omega), hprev]
  have hacc_p : imageFormationAccepted A Ψ y K z = S_true := by
    rw [imageFormationAccepted_apply]; exact htail p le_rfl hKp
  have hinv_p := imageFormationPrefix_invariants A Ψ y K z p le_rfl
  exact ⟨hacc_p,
    by rw [imageFormation_eq_prefix, hinv_p.2.1, ← imageFormationAccepted_apply, hacc_p],
    by rw [imageFormation_eq_prefix, hinv_p.2.2.1, ← imageFormationAccepted_apply, hacc_p, hcard]⟩

end ImageFormation

/-! ### 4. End-to-end 2D non-overlapping CoShaRP recovery witness -/

section EndToEnd2DWitness

private noncomputable def witnessDict2D : ShapeDictionary 2 2 2 where
  shapes := ![radialHat2D (1 / 2), radialHat2D (3 / 4)]
  rotations := ![![rotMatrix2D 0, rotMatrix2D 0],
    ![rotMatrix2D (Real.pi / 2), rotMatrix2D (Real.pi / 2)]]
  shifts := ![![0, !₂[(-3 : ℝ), 0]], ![!₂[(3 : ℝ), 0], !₂[(3 : ℝ), -3]]]

private noncomputable def witnessVoxels2D : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[(0 : ℝ), 0], !₂[(3 : ℝ), 0], !₂[(0 : ℝ), 3], !₂[(3 : ℝ), 3]]

private def witnessRayMatrix2D : Matrix (Fin 3) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 1]

private lemma one_le_norm_div_of_sq {radius : ℝ} (hr0 : 0 < radius) (hr1 : radius ≤ 1)
    {v : EuclideanSpace ℝ (Fin 2)} (h : 1 ≤ (v 0) ^ 2 + (v 1) ^ 2) :
    1 ≤ ‖v‖ / radius := by
  have hsq : (1 : ℝ) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; linarith
  have hv : 1 ≤ ‖v‖ :=
    Real.le_sqrt_of_sq_le hsq |>.trans_eq (Real.sqrt_sq (norm_nonneg v))
  exact (one_le_div hr0).mpr (hr1.trans hv)

private lemma max_sub_div_eq_one {radius : ℝ} {v : EuclideanSpace ℝ (Fin 2)}
    (h0 : v 0 = 0) (h1 : v 1 = 0) :
    max (1 - ‖v‖ / radius) 0 = 1 := by
  have hv : v = 0 := by ext c; fin_cases c <;> assumption
  rw [hv, norm_zero, zero_div, sub_zero, max_eq_left zero_le_one]

private lemma witnessDict2D_voxelMatrix_entry (v : Fin 4) (idx : Fin 2 × Fin 2) :
    witnessDict2D.voxelMatrix witnessVoxels2D v idx =
      if v = finProdFinEquiv idx then 1 else 0 := by
  rw [ShapeDictionary.voxelMatrix_apply, ShapeDictionary.atom_apply, rotoTranslate_apply]
  rcases idx with ⟨i, j⟩
  dsimp only [witnessDict2D, witnessVoxels2D, finProdFinEquiv]
  fin_cases i <;> fin_cases j <;> fin_cases v
  all_goals
    norm_num [Fin.ext_iff]
    first
    | (refine max_sub_div_eq_one ?_ ?_ <;> norm_num)
    | (refine one_le_norm_div_of_sq ?_ ?_ ?_ <;> norm_num)

/-- End-to-end 2D CoShaRP recovery theorem: there exist a 2D two-shape dictionary
`dict : ShapeDictionary 2 2 2` (with compactly supported `radialHat2D` templates and a nontrivial
$90^\circ$ rotation in $SO(2)$), a $4$-voxel 2D grid `voxels`, an underdetermined $3 \times 4$
single-shot ray matrix `A` satisfying `HasRayCoverage A`, a $2$-shape target scene `xTrue`
($K = 2$) whose binary coefficient vector is the unique solution of both `IsCosharpDictSolution`
and `IsCosharpSolution`, and positive step sizes `γ, τ` with `γ * τ * ‖M‖ ^ 2 < 1` such that for
every initialization `(z₀, u₀)`:
1. primal–dual iterates `cosharpPDIter` converge to the unique binary CoShaRP solution `zStar`,
2. `imageFormation` applied to the primal–dual iterates `(cosharpPDIter ... t).1` recovers the
   exact discretized 2-shape image `xTrue` and exact shape count `2` in finite time (`∀ᶠ t in
   atTop`). -/
theorem endToEnd_cosharp_2d_recovery :
    ∃ (dict : ShapeDictionary 2 2 2)
      (voxels : Fin 4 → EuclideanSpace ℝ (Fin 2))
      (A : Matrix (Fin 3) (Fin 4) ℝ)
      (y : EuclideanSpace ℝ (Fin 3))
      (zDictStar : EuclideanSpace ℝ (Fin 2 × Fin 2))
      (zStar : EuclideanSpace ℝ (Fin 4))
      (xTrue : EuclideanSpace ℝ (Fin 4))
      (γ τ : ℝ≥0),
      let e : EuclideanSpace ℝ (Fin 2 × Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
        LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv
      let M : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        (dictionaryMeasurementMap A dict voxels).comp e.symm.toContinuousLinearMap
      let A_clm : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        A.toEuclideanLin.toContinuousLinearMap
      let Ψ : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun idx ↦
        (dict.voxelMatrix voxels).toEuclideanLin.toContinuousLinearMap
          (e.symm (EuclideanSpace.single idx 1))
      HasRayCoverage A ∧
      LinearMap.ker A.toEuclideanLin ≠ ⊥ ∧
      zStar = e zDictStar ∧
      zStar ∈ Set.extremePoints ℝ (kSimplex 4 2) ∧
      xTrue ≠ 0 ∧
      xTrue = (dict.voxelMatrix voxels).toEuclideanLin.toContinuousLinearMap zDictStar ∧
      y = dictionaryMeasurementMap A dict voxels zDictStar ∧
      (∀ zDict, IsCosharpDictSolution A dict voxels y 2 zDict ↔ zDict = zDictStar) ∧
      (∀ z, IsCosharpSolution M y 2 z ↔ z = zStar) ∧
      0 < γ ∧ 0 < τ ∧ (γ : ℝ) * (τ : ℝ) * ‖M‖ ^ 2 < 1 ∧
      (∀ (z₀ : EuclideanSpace ℝ (Fin 4)) (u₀ : EuclideanSpace ℝ (Fin 3)),
        Tendsto (fun t ↦ (cosharpPDIter M y 2 γ τ z₀ u₀ t).1) atTop (𝓝 zStar) ∧
        ∀ᶠ t in atTop,
          (imageFormation A_clm Ψ y 2 (cosharpPDIter M y 2 γ τ z₀ u₀ t).1).1 = xTrue ∧
          (imageFormation A_clm Ψ y 2 (cosharpPDIter M y 2 γ τ z₀ u₀ t).1).2 = 2) := by
  let dict := witnessDict2D
  let voxels := witnessVoxels2D
  let A := witnessRayMatrix2D
  let e : EuclideanSpace ℝ (Fin 2 × Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv
  let M : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (dictionaryMeasurementMap A dict voxels).comp e.symm.toContinuousLinearMap
  let A_clm : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    A.toEuclideanLin.toContinuousLinearMap
  let Ψ : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun idx ↦
    (dict.voxelMatrix voxels).toEuclideanLin.toContinuousLinearMap
      (e.symm (EuclideanSpace.single idx 1))
  let zStar : EuclideanSpace ℝ (Fin 4) := !₂[(1 : ℝ), 0, 1, 0]
  let zDictStar : EuclideanSpace ℝ (Fin 2 × Fin 2) := e.symm zStar
  let y : EuclideanSpace ℝ (Fin 3) := !₂[(1 : ℝ), 1, 0]
  let γ : ℝ≥0 := 1 / 2
  have hΨ_col : ∀ w : EuclideanSpace ℝ (Fin 4),
      (dict.voxelMatrix voxels).toEuclideanLin.toContinuousLinearMap (e.symm w) = w := fun w ↦ by
    ext v
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, PiLp.toLp_apply, dict, voxels, witnessDict2D_voxelMatrix_entry]
    let eqv : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
    have hsum : (∑ idx : Fin 2 × Fin 2,
        (if v = eqv idx then (1 : ℝ) else 0) * (e.symm w) idx) =
        (e.symm w) (eqv.symm v) := by
      rw [← eqv.symm.sum_comp]
      simp
    rw [hsum]
    change (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eqv).symm w (eqv.symm v) = w v
    simp [LinearIsometryEquiv.piLpCongrLeft_symm]
  have hΨ_single : ∀ idx : Fin 4, Ψ idx = EuclideanSpace.single idx 1 := fun idx ↦
    hΨ_col (EuclideanSpace.single idx 1)
  have hM_eq_A : M = A_clm := by
    ext w i
    have hMw : M w = A_clm w := by
      rw [show M w = dictionaryMeasurementMap A dict voxels (e.symm w) from rfl,
        dictionaryMeasurementMap_apply, hΨ_col w]
    exact congrArg (fun u ↦ u i) hMw
  have hA_apply : ∀ w : EuclideanSpace ℝ (Fin 4),
      A_clm w 0 = w 0 ∧ A_clm w 1 = w 2 ∧ A_clm w 2 = w 1 + w 3 := fun w ↦ by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [A_clm, A, witnessRayMatrix2D, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        dotProduct, Fin.sum_univ_four]
  have hcov : HasRayCoverage A := by
    rw [hasRayCoverage_iff]; intro j; fin_cases j
    · exact ⟨0, by norm_num [A, witnessRayMatrix2D]⟩
    · exact ⟨2, by norm_num [A, witnessRayMatrix2D]⟩
    · exact ⟨1, by norm_num [A, witnessRayMatrix2D]⟩
    · exact ⟨2, by norm_num [A, witnessRayMatrix2D]⟩
  have hker : LinearMap.ker A.toEuclideanLin ≠ ⊥ := by
    intro hbot
    let vNull : EuclideanSpace ℝ (Fin 4) := !₂[(0 : ℝ), 1, 0, -1]
    have hv_ker : vNull ∈ LinearMap.ker A.toEuclideanLin := by
      rw [LinearMap.mem_ker]; ext i
      fin_cases i <;>
        simp [A, witnessRayMatrix2D, vNull, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [hbot, Submodule.mem_bot] at hv_ker
    have hc := congrArg (fun u : EuclideanSpace ℝ (Fin 4) ↦ u 1) hv_ker; simp [vNull] at hc
  have hzStar_ext : zStar ∈ Set.extremePoints ℝ (kSimplex 4 2) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, mem_extremePoints_kSimplex_iff]
    exact ⟨fun i ↦ by fin_cases i <;> simp [zStar], by simp [zStar, Fin.sum_univ_four]; norm_num⟩
  have hxTrue_eq : zStar =
      (dict.voxelMatrix voxels).toEuclideanLin.toContinuousLinearMap zDictStar :=
    (hΨ_col zStar).symm
  have hy_eq : y = dictionaryMeasurementMap A dict voxels zDictStar := by
    have hMz : M zStar = y := by
      rw [hM_eq_A]; ext i; fin_cases i <;>
        simp [A_clm, A, witnessRayMatrix2D, y, zStar, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    exact hMz.symm
  have hinj : ∀ z ∈ kSimplex 4 2, M z = y → z = zStar := fun z hz hMz ↦ by
    rw [mem_kSimplex_iff, Fin.sum_univ_four] at hz
    rw [hM_eq_A] at hMz
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hMz
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hMz
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hMz
    rw [(hA_apply z).1] at h0; rw [(hA_apply z).2.1] at h1; rw [(hA_apply z).2.2] at h2
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    have hz1 : z 1 = 0 := by linarith [(hz.1 1).1, (hz.1 3).1]
    have hz3 : z 3 = 0 := by linarith [(hz.1 1).1, (hz.1 3).1]
    ext i; fin_cases i <;> simp [zStar, h0, h1, hz1, hz3]
  have huniq := isCosharpSolution_of_eq_and_inj hzStar_ext.1 hy_eq.symm hinj
  have hsol_iff : ∀ z, IsCosharpSolution M y 2 z ↔ z = zStar :=
    fun z ↦ ⟨huniq.2 z, fun h ↦ h ▸ huniq.1⟩
  have hdict_iff : ∀ zDict, IsCosharpDictSolution A dict voxels y 2 zDict ↔ zDict = zDictStar :=
    fun zDict ↦ by
      have hiff := isCosharpDictSolution_iff_isCosharpSolution A dict voxels y 2 zDict
      dsimp only at hiff
      rw [hiff,
        show (dictionaryMeasurementMap A dict voxels).comp e.symm.toContinuousLinearMap = M
          from rfl,
        hsol_iff]
      refine ⟨fun h ↦ e.injective (h.trans (e.apply_symm_apply zStar).symm), fun h ↦ ?_⟩
      subst h
      exact e.apply_symm_apply zStar
  have hM_sq_le : ‖M‖ ^ 2 ≤ 2 := by
    have hle : ‖M‖ ≤ Real.sqrt 2 :=
      ContinuousLinearMap.opNorm_le_bound M (Real.sqrt_nonneg 2) fun w ↦ by
        rw [hM_eq_A]
        have hsq : ‖A_clm w‖ ^ 2 ≤ (Real.sqrt 2 * ‖w‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), EuclideanSpace.real_norm_sq_eq,
            EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_four,
            (hA_apply w).1, (hA_apply w).2.1, (hA_apply w).2.2]
          nlinarith [sq_nonneg (w 1 - w 3), sq_nonneg (w 0), sq_nonneg (w 2)]
        exact Real.le_sqrt_of_sq_le hsq |>.trans_eq
          (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg w)))
    calc ‖M‖ ^ 2 ≤ (Real.sqrt 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg M) hle 2
      _ = 2 := Real.sq_sqrt (by norm_num)
  have hγ : (0 : ℝ≥0) < γ := by norm_num [γ]
  have hγτM : (γ : ℝ) * (γ : ℝ) * ‖M‖ ^ 2 < 1 := by
    have h14 : (γ : ℝ) * (γ : ℝ) = 1 / 4 := by push_cast [γ]; norm_num
    rw [h14]; linarith
  let S_true : Finset (Fin 4) := {0, 2}
  have hS_card : S_true.card = 2 := by decide
  have hoverlap : ∀ a ∈ S_true, ∀ b ∈ S_true, a ≠ b → ⟪Ψ a, Ψ b⟫ ≤ 0 := by
    intro a _ b _ hab
    rw [hΨ_single a, hΨ_single b, EuclideanSpace.inner_single_right, PiLp.single_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hab]
    simp
  have hS_sum : ∑ a ∈ S_true, Ψ a = zStar := by
    have hne02 : (0 : Fin 4) ≠ 2 := by decide
    simp only [S_true, Finset.sum_pair hne02, hΨ_single]
    ext i; fin_cases i <;> simp [zStar]
  have hy_S : y = ∑ a ∈ S_true, A_clm (Ψ a) := by
    rw [← map_sum, hS_sum, ← hM_eq_A, hy_eq]; rfl
  have hAΨ0 : A_clm (Ψ 0) = !₂[(1 : ℝ), 0, 0] := by
    rw [hΨ_single 0]; ext i; fin_cases i <;>
      simp [A_clm, A, witnessRayMatrix2D, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hAΨ2 : A_clm (Ψ 2) = !₂[(0 : ℝ), 1, 0] := by
    rw [hΨ_single 2]; ext i; fin_cases i <;>
      simp [A_clm, A, witnessRayMatrix2D, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hAΨ_orth : ∀ a ∈ S_true, ∀ b ∈ S_true, a ≠ b → 0 ≤ ⟪A_clm (Ψ a), A_clm (Ψ b)⟫ := by
    intro a ha b hb hab
    have ha_or : a = 0 ∨ a = 2 := by simpa [S_true] using ha
    have hb_or : b = 0 ∨ b = 2 := by simpa [S_true] using hb
    have hzero : ⟪A_clm (Ψ a), A_clm (Ψ b)⟫ = 0 := by
      rcases ha_or with rfl | rfl <;> rcases hb_or with rfl | rfl
      · exact absurd rfl hab
      · rw [hAΨ0, hAΨ2, PiLp.inner_apply, Fin.sum_univ_three]; simp
      · rw [hAΨ2, hAΨ0, PiLp.inner_apply, Fin.sum_univ_three]; simp
      · exact absurd rfl hab
    linarith
  have hxTrue_ne : zStar ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) h0
    simp [zStar] at hc
  refine ⟨dict, voxels, A, y, zDictStar, zStar, zStar, γ, γ, hcov, hker,
    (e.apply_symm_apply zStar).symm, hzStar_ext, hxTrue_ne,
    hxTrue_eq, hy_eq, hdict_iff, hsol_iff, hγ, hγ, hγτM, fun z₀ u₀ ↦ ?_⟩
  have htend := tendsto_cosharpPDIter_of_unique huniq.1 huniq.2 hγ hγ hγτM z₀ u₀
  refine ⟨htend, ?_⟩
  filter_upwards [htend (Metric.ball_mem_nhds zStar (by norm_num : (0 : ℝ) < 1 / 3))] with t ht
  change (cosharpPDIter M y 2 γ γ z₀ u₀ t).1 ∈ Metric.ball zStar (1 / 3) at ht
  rw [Metric.mem_ball, dist_eq_norm] at ht
  set z_t := (cosharpPDIter M y 2 γ γ z₀ u₀ t).1
  have hcoord : ∀ i : Fin 4, |z_t i - zStar i| < 1 / 3 := fun i ↦ by
    have hsq : |z_t i - zStar i| ^ 2 ≤ ‖z_t - zStar‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, sq_abs]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ((z_t - zStar) j)) (Finset.mem_univ i)
    exact lt_of_le_of_lt
      (Real.le_sqrt_of_sq_le hsq |>.trans_eq (Real.sqrt_sq (norm_nonneg _))) ht
  have hsep_t : ∀ a ∈ S_true, ∀ b ∉ S_true, z_t b < z_t a := by
    intro a ha b hb
    have ha_val : zStar a = 1 := by
      rcases Finset.mem_insert.mp ha with rfl | ha2
      · simp [zStar]
      · rw [Finset.mem_singleton.mp ha2]; simp [zStar]
    have hb_val : zStar b = 0 := by
      fin_cases b <;> first | (exfalso; exact hb (by decide)) | simp [zStar]
    have h1 := (abs_lt.mp (hcoord a)).1
    have h2 := (abs_lt.mp (hcoord b)).2
    rw [ha_val] at h1; rw [hb_val] at h2; linarith
  obtain ⟨-, himg, hcnt⟩ :=
    imageFormation_exact_recovery A_clm Ψ y 2 z_t S_true hS_card hsep_t hoverlap hy_S hAΨ_orth
  exact ⟨hS_sum ▸ himg, hcnt⟩

end EndToEnd2DWitness

end Papers.arxiv_2012_04551

end
end
