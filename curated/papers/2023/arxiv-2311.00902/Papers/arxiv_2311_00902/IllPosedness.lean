module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinchao Feng, Charles Kulick, Sui Tang,
   "Data-Driven Model Selections of Second-Order Particle Dynamics via Integrating Gaussian
   Processes with Low-Dimensional Interacting Structures", arXiv:2311.00902 (v1),
   https://arxiv.org/abs/2311.00902. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2311_00902.Coercivity
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Compactness, Ill-Posedness of the Forward Operator, and Measure-Equivalence Counterexample

This module formalizes two foundational analytic properties from Section 3.2 of
`arXiv:2311.00902v1` under standard Lean axioms:

1. Compactness of the forward interaction operator
   $A : \mathcal{H}_{K^E} \times \mathcal{H}_{K^A} \to L^2(\rho_{\mathbf{Y}}; \mathbb{R}^{dN})$
   under `MercerKernelAssump`, and the resulting impossibility of a bounded inverse (either a
   coercive lower bound $\|\boldsymbol{\varphi}\|_{\mathcal{H}} \le C \|A\boldsymbol{\varphi}\|$
   or a continuous linear left inverse) whenever $\mathcal{H}_{K^E} \times \mathcal{H}_{K^A}$ is
   infinite-dimensional (`ms.tex:1027`).
2. A genuine-carrier counterexample (`Papers/arxiv_2311_00902/README.md`,
   `## Formalization Notes` §2) showing that the remark at `ms.tex:1017` — that coercivity
   transfers from $(\tilde{\rho}_r^E, \tilde{\rho}_r^A)$ to any equivalent (mutually absolutely
   continuous) measure pair $(\rho_1, \rho_2)$ — fails without bounded Radon–Nikodym density
   (`coercivity_bound_of_measure_domination`), even for probability measures $(\rho_1, \rho_2)$
   equivalent to $(\tilde{\rho}_r^E, \tilde{\rho}_r^A)$ on a compactly supported i.i.d. uniform
   cube model satisfying both Assumption 3.1 and Assumption 3.5.

## Main declarations

* `Papers.arxiv_2311_00902.isCompactOperator_forwardOpRKHS`: compactness of `forwardOpRKHS`
  via Arzelà–Ascoli (`ms.tex:1027`).
* `Papers.arxiv_2311_00902.not_bounded_below_forwardOpRKHS`,
  `Papers.arxiv_2311_00902.not_exists_leftInv_forwardOpRKHS`: impossibility of a bounded lower
  bound or bounded linear left inverse when $\dim(\mathcal{H}_{K^E} \times \mathcal{H}_{K^A}) =
  \infty$ (`ms.tex:1027`).
* `Papers.arxiv_2311_00902.exists_equiv_measures_not_coercive`: counterexample refuting
  coercivity under bare measure equivalence (`ms.tex:607, 1017`;
  `Papers/arxiv_2311_00902/README.md`, `## Formalization Notes` §2).

## Source correspondence

* `ms.tex:607`, `ms.tex:1017`, and `ms.tex:1027`.
* `ms.tex:1017` remarks that coercivity holds on any pair $(\rho_1, \rho_2)$ equivalent to
  $(\tilde{\rho}_r^E, \tilde{\rho}_r^A)$ (`ms.tex:607`). `exists_equiv_measures_not_coercive`
  constructs an explicit counterexample; bounded Radon–Nikodym domination (`ρ₁ ≤ C₁ • tildeRhoE`,
  `ρ₂ ≤ C₂ • tildeRhoA`) is formalized in `coercivity_bound_of_measure_domination`. See
  `Papers/arxiv_2311_00902/README.md` (`## Formalization Notes` §2).
-/

public section

namespace Papers.arxiv_2311_00902

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

/-! ### Section 1: Compactness and non-invertibility on infinite-dimensional RKHSs -/

section Compactness

variable {R : ℝ}

private theorem continuous_of_isMercer {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (Set.Icc (0 : ℝ) R) ℝ]
    {K : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    (hK : IsMercerKernel R K) (hScalar : RKHS.IsScalarIdKernel H K) (φ : H) :
    Continuous φ := by
  refine RKHS.continuous_of_continuous_kernel ?_ φ
  have hEq : (fun p : Set.Icc (0 : ℝ) R × Set.Icc (0 : ℝ) R ↦ RKHS.kernel H p.1 p.2) =
      fun p ↦ Function.uncurry K p • ContinuousLinearMap.id ℝ ℝ := by
    ext ⟨r, r'⟩
    rw [(RKHS.isScalarIdKernel_iff H K).mp hScalar r r']
    rfl
  rw [hEq]
  exact (isMercerKernel_iff.mp hK).1.smul continuous_const

private noncomputable def rkhsContMapCLM {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Set.Icc (0 : ℝ) R) ℝ]
    {K : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    (hK : IsMercerKernel R K) (hScalar : RKHS.IsScalarIdKernel H K) :
    H →L[ℝ] C(Set.Icc (0 : ℝ) R, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ ⟨φ, continuous_of_isMercer hK hScalar φ⟩
      map_add' := fun φ ψ ↦ by ext r; simp
      map_smul' := fun c φ ↦ by ext r; simp }
    (Real.sqrt (mercerDiagSup R K))
    fun φ ↦ by
      refine (ContinuousMap.norm_le _
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mpr fun r ↦ ?_
      exact (hScalar.norm_apply_le φ r).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (le_mercerDiagSup hK r)) (norm_nonneg _))

private theorem isCompactOperator_rkhsContMapCLM {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Set.Icc (0 : ℝ) R) ℝ]
    {K : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    (hK : IsMercerKernel R K) (hScalar : RKHS.IsScalarIdKernel H K) :
    IsCompactOperator (rkhsContMapCLM hK hScalar) := by
  let T := rkhsContMapCLM hK hScalar
  change IsCompactOperator ⇑(T : H →ₗ[ℝ] C(Set.Icc (0 : ℝ) R, ℝ))
  rw [isCompactOperator_iff_image_closedBall_subset_compact (T : H →ₗ[ℝ] C(Set.Icc (0 : ℝ) R, ℝ))
    zero_lt_one]
  let B : Set H := Metric.closedBall 0 1
  let A : Set (BoundedContinuousFunction (Set.Icc (0 : ℝ) R) ℝ) :=
    BoundedContinuousFunction.mkOfCompact '' (T '' B)
  let M : ℝ := Real.sqrt (mercerDiagSup R K)
  have hInS : ∀ (f : BoundedContinuousFunction (Set.Icc (0 : ℝ) R) ℝ) (r : Set.Icc (0 : ℝ) R),
      f ∈ A → f r ∈ Set.Icc (-M) M := by
    intro f r ⟨g, ⟨φ, hφ, hg⟩, hf⟩
    have hφNorm : ‖φ‖ ≤ 1 := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hφ
    have hEval : f r = φ r := by
      rw [← hf, BoundedContinuousFunction.mkOfCompact_apply, ← hg]; rfl
    have hBound : |φ r| ≤ M := by
      have h1 := hScalar.norm_apply_le φ r
      rw [Real.norm_eq_abs] at h1
      calc |φ r| ≤ Real.sqrt (K r r) * ‖φ‖ := h1
        _ ≤ M * 1 := mul_le_mul (Real.sqrt_le_sqrt (le_mercerDiagSup hK r)) hφNorm
            (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = M := mul_one M
    rw [hEval]
    exact abs_le.mp hBound
  have hKerSubSq : ∀ r r' : Set.Icc (0 : ℝ) R,
      ‖RKHS.kerFun H r 1 - RKHS.kerFun H r' 1‖ ^ 2 = K r r - 2 * K r r' + K r' r' := by
    intro r r'
    have hInnerKer (a b : Set.Icc (0 : ℝ) R) :
        ⟪RKHS.kerFun H a 1, RKHS.kerFun H b 1⟫ = K b a := by
      rw [RKHS.inner_kerFun, RKHS.kerFun_apply, (RKHS.isScalarIdKernel_iff H K).mp hScalar b a]
      simp
    have hSymm : K r' r = K r r' := hK.symm r' r
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      hInnerKer r r, hInnerKer r r', hInnerKer r' r, hInnerKer r' r', hSymm]
    ring
  let Δ : Set.Icc (0 : ℝ) R × Set.Icc (0 : ℝ) R → ℝ :=
    fun p ↦ K p.1 p.1 - 2 * K p.1 p.2 + K p.2 p.2
  have hContK : Continuous (Function.uncurry K) := (isMercerKernel_iff.mp hK).1
  have hContΔ : Continuous Δ :=
    ((hContK.comp (continuous_fst.prodMk continuous_fst)).sub
      (continuous_const.mul (hContK.comp (continuous_fst.prodMk continuous_snd)))).add
      (hContK.comp (continuous_snd.prodMk continuous_snd))
  have hUnifΔ : UniformContinuous Δ := CompactSpace.uniformContinuous_of_continuous hContΔ
  have hEqui : Equicontinuous ((↑) : A → Set.Icc (0 : ℝ) R → ℝ) := by
    refine UniformEquicontinuous.equicontinuous ?_
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδSpec⟩ := Metric.uniformContinuous_iff.mp hUnifΔ (ε ^ 2 / 2) (by positivity)
    refine ⟨δ, hδ, fun r r' hDist ⟨f, hfA⟩ ↦ ?_⟩
    obtain ⟨g, ⟨φ, hφ, hg⟩, hf⟩ := hfA
    have hφNorm : ‖φ‖ ≤ 1 := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hφ
    have hEval (x : Set.Icc (0 : ℝ) R) : f x = φ x := by
      rw [← hf, BoundedContinuousFunction.mkOfCompact_apply, ← hg]; rfl
    have hDiffEq : φ r - φ r' = ⟪φ, RKHS.kerFun H r 1 - RKHS.kerFun H r' 1⟫ := by
      rw [inner_sub_right, RKHS.inner_kerFun, RKHS.inner_kerFun]
      simp
    have hΔPair : dist (r, r') (r, r) < δ := by
      simpa [Prod.dist_eq, dist_self, dist_comm] using hDist
    have hΔSmall := hδSpec hΔPair
    have hΔDiag : Δ (r, r) = 0 := by simp only [Δ]; ring
    rw [Real.dist_eq, hΔDiag, sub_zero] at hΔSmall
    have hNormKer : ‖RKHS.kerFun H r 1 - RKHS.kerFun H r' 1‖ < ε := by
      have hSqLt : ‖RKHS.kerFun H r 1 - RKHS.kerFun H r' 1‖ ^ 2 < ε ^ 2 := by
        rw [hKerSubSq r r']
        exact (le_abs_self (Δ (r, r'))).trans_lt (hΔSmall.trans (half_lt_self (sq_pos_of_pos hε)))
      exact lt_of_pow_lt_pow_left₀ 2 hε.le hSqLt
    change dist (f r) (f r') < ε
    rw [hEval r, hEval r', Real.dist_eq, hDiffEq]
    calc |⟪φ, RKHS.kerFun H r 1 - RKHS.kerFun H r' 1⟫|
      _ ≤ ‖φ‖ * ‖RKHS.kerFun H r 1 - RKHS.kerFun H r' 1‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * ‖RKHS.kerFun H r 1 - RKHS.kerFun H r' 1‖ :=
        mul_le_mul_of_nonneg_right hφNorm (norm_nonneg _)
      _ < 1 * ε := by linarith
      _ = ε := one_mul ε
  have hCompA : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Set.Icc (-M) M) isCompact_Icc A hInS hEqui
  refine ⟨BoundedContinuousFunction.toContinuousMap '' closure A,
    hCompA.image
      (ContinuousMap.isometryEquivBoundedOfCompact (Set.Icc (0 : ℝ) R) ℝ).symm.continuous,
    fun g hg ↦ ?_⟩
  refine ⟨BoundedContinuousFunction.mkOfCompact g,
    subset_closure ⟨g, hg, rfl⟩, rfl⟩

variable (R) (hR : 0 ≤ R) {d N : ℕ}
  {HE HA : Type*} [NormedAddCommGroup HE] [InnerProductSpace ℝ HE] [CompleteSpace HE]
  [RKHS ℝ HE (Set.Icc (0 : ℝ) R) ℝ]
  [NormedAddCommGroup HA] [InnerProductSpace ℝ HA] [CompleteSpace HA]
  [RKHS ℝ HA (Set.Icc (0 : ℝ) R) ℝ]
  {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}

/-- Compactness of the forward interaction operator
$A : \mathcal{H}_{K^E} \times \mathcal{H}_{K^A} \to L^2(\rho_{\mathbf{Y}}; \mathbb{R}^{dN})$
under `MercerKernelAssump` (`ms.tex:1027`). -/
theorem isCompactOperator_forwardOpRKHS (hMercer : MercerKernelAssump R HE HA KE KA)
    (ρY : Measure (StateConfig d N))
    [IsFiniteMeasure (tildeRhoE R hR (ρY.map Prod.fst))]
    [IsFiniteMeasure (tildeRhoA R hR ρY)] :
    IsCompactOperator (forwardOpRKHS R hR hMercer ρY) := by
  have hME : IsMercerKernel R KE := (mercerKernelAssump_iff.mp hMercer).2.1
  have hMA : IsMercerKernel R KA := (mercerKernelAssump_iff.mp hMercer).2.2.1
  have hSE : RKHS.IsScalarIdKernel HE KE := (mercerKernelAssump_iff.mp hMercer).2.2.2.1
  have hSA : RKHS.IsScalarIdKernel HA KA := (mercerKernelAssump_iff.mp hMercer).2.2.2.2
  let ρE := tildeRhoE R hR (ρY.map Prod.fst)
  let ρA := tildeRhoA R hR ρY
  let toLpE := ContinuousMap.toLp (E := ℝ) 2 ρE ℝ
  let toLpA := ContinuousMap.toLp (E := ℝ) 2 ρA ℝ
  let pEquiv := (WithLp.prodContinuousLinearEquiv 2 ℝ HE HA).toContinuousLinearMap
  let lEquiv := (WithLp.prodContinuousLinearEquiv 2 ℝ
    (MeasureTheory.Lp ℝ 2 ρE) (MeasureTheory.Lp ℝ 2 ρA)).symm.toContinuousLinearMap
  let compE : WithLp 2 (HE × HA) →L[ℝ] MeasureTheory.Lp ℝ 2 ρE :=
    toLpE.comp ((rkhsContMapCLM hME hSE).comp
      ((ContinuousLinearMap.fst ℝ HE HA).comp pEquiv))
  let compA : WithLp 2 (HE × HA) →L[ℝ] MeasureTheory.Lp ℝ 2 ρA :=
    toLpA.comp ((rkhsContMapCLM hMA hSA).comp
      ((ContinuousLinearMap.snd ℝ HE HA).comp pEquiv))
  have hCompE : IsCompactOperator (compE : WithLp 2 (HE × HA) → MeasureTheory.Lp ℝ 2 ρE) :=
    ((isCompactOperator_rkhsContMapCLM hME hSE).comp_clm
      ((ContinuousLinearMap.fst ℝ HE HA).comp pEquiv)).clm_comp toLpE
  have hCompA : IsCompactOperator (compA : WithLp 2 (HE × HA) → MeasureTheory.Lp ℝ 2 ρA) :=
    ((isCompactOperator_rkhsContMapCLM hMA hSA).comp_clm
      ((ContinuousLinearMap.snd ℝ HE HA).comp pEquiv)).clm_comp toLpA
  let embedE : WithLp 2 (HE × HA) →L[ℝ]
      WithLp 2 (MeasureTheory.Lp ℝ 2 ρE × MeasureTheory.Lp ℝ 2 ρA) :=
    lEquiv.comp ((ContinuousLinearMap.inl ℝ _ _).comp compE)
  let embedA : WithLp 2 (HE × HA) →L[ℝ]
      WithLp 2 (MeasureTheory.Lp ℝ 2 ρE × MeasureTheory.Lp ℝ 2 ρA) :=
    lEquiv.comp ((ContinuousLinearMap.inr ℝ _ _).comp compA)
  have hEmbCompact :
      IsCompactOperator (rkhsToExplorationL2CLM R hR hMercer ρY :
        WithLp 2 (HE × HA) → WithLp 2 (MeasureTheory.Lp ℝ 2 ρE × MeasureTheory.Lp ℝ 2 ρA)) := by
    have hFunEq : (rkhsToExplorationL2CLM R hR hMercer ρY :
          WithLp 2 (HE × HA) → WithLp 2 (MeasureTheory.Lp ℝ 2 ρE × MeasureTheory.Lp ℝ 2 ρA)) =
        (embedE : WithLp 2 (HE × HA) → _) + (embedA : WithLp 2 (HE × HA) → _) := by
      ext1 φ
      apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
      ext1
      · have hFst : ((WithLp.prodContinuousLinearEquiv 2 ℝ
            (MeasureTheory.Lp ℝ 2 (tildeRhoE R hR (ρY.map Prod.fst)))
            (MeasureTheory.Lp ℝ 2 (tildeRhoA R hR ρY))) ((⇑embedE + ⇑embedA) φ)).1 = compE φ := by
          change ((WithLp.prodContinuousLinearEquiv 2 ℝ (MeasureTheory.Lp ℝ 2 ρE)
            (MeasureTheory.Lp ℝ 2 ρA)) (embedE φ + embedA φ)).1 = compE φ
          rw [map_add, Prod.fst_add]
          have h1 : ((WithLp.prodContinuousLinearEquiv 2 ℝ (MeasureTheory.Lp ℝ 2 ρE)
              (MeasureTheory.Lp ℝ 2 ρA)) (embedE φ)).1 = compE φ := by
            simp [embedE, lEquiv]
          have h2 : ((WithLp.prodContinuousLinearEquiv 2 ℝ (MeasureTheory.Lp ℝ 2 ρE)
              (MeasureTheory.Lp ℝ 2 ρA)) (embedA φ)).1 = 0 := by
            simp [embedA, lEquiv]
          rw [h1, h2, add_zero]
        rw [hFst]
        have hCompEEq : compE φ = ContinuousMap.toLp (E := ℝ) 2
            (tildeRhoE R hR (ρY.map Prod.fst)) ℝ (rkhsContMapCLM hME hSE φ.fst) := rfl
        rw [hCompEEq]
        apply MeasureTheory.Lp.ext
        have hCoe : ⇑(rkhsContMapCLM hME hSE φ.fst) = ⇑φ.fst := rfl
        exact (rkhsToExplorationL2CLM_fst_ae_eq R hR hMercer ρY φ).trans
          (by simpa only [hCoe] using (ContinuousMap.coeFn_toLp (E := ℝ) (p := 2) (𝕜 := ℝ)
            (tildeRhoE R hR (ρY.map Prod.fst)) (rkhsContMapCLM hME hSE φ.fst)).symm)
      · have hSnd : ((WithLp.prodContinuousLinearEquiv 2 ℝ
            (MeasureTheory.Lp ℝ 2 (tildeRhoE R hR (ρY.map Prod.fst)))
            (MeasureTheory.Lp ℝ 2 (tildeRhoA R hR ρY))) ((⇑embedE + ⇑embedA) φ)).2 = compA φ := by
          change ((WithLp.prodContinuousLinearEquiv 2 ℝ (MeasureTheory.Lp ℝ 2 ρE)
            (MeasureTheory.Lp ℝ 2 ρA)) (embedE φ + embedA φ)).2 = compA φ
          rw [map_add, Prod.snd_add]
          have h1 : ((WithLp.prodContinuousLinearEquiv 2 ℝ (MeasureTheory.Lp ℝ 2 ρE)
              (MeasureTheory.Lp ℝ 2 ρA)) (embedE φ)).2 = 0 := by
            simp [embedE, lEquiv]
          have h2 : ((WithLp.prodContinuousLinearEquiv 2 ℝ (MeasureTheory.Lp ℝ 2 ρE)
              (MeasureTheory.Lp ℝ 2 ρA)) (embedA φ)).2 = compA φ := by
            simp [embedA, lEquiv]
          rw [h1, h2, zero_add]
        rw [hSnd]
        have hCompAEq : compA φ = ContinuousMap.toLp (E := ℝ) 2
            (tildeRhoA R hR ρY) ℝ (rkhsContMapCLM hMA hSA φ.snd) := rfl
        rw [hCompAEq]
        apply MeasureTheory.Lp.ext
        have hCoe : ⇑(rkhsContMapCLM hMA hSA φ.snd) = ⇑φ.snd := rfl
        exact (rkhsToExplorationL2CLM_snd_ae_eq R hR hMercer ρY φ).trans
          (by simpa only [hCoe] using (ContinuousMap.coeFn_toLp (E := ℝ) (p := 2) (𝕜 := ℝ)
            (tildeRhoA R hR ρY) (rkhsContMapCLM hMA hSA φ.snd)).symm)
    rw [hFunEq]
    exact (hCompE.clm_comp (lEquiv.comp (ContinuousLinearMap.inl ℝ _ _))).add
      (hCompA.clm_comp (lEquiv.comp (ContinuousLinearMap.inr ℝ _ _)))
  rw [forwardOpRKHS_def]
  exact hEmbCompact.clm_comp (forwardOpL2 R hR ρY)

/-- When $\mathcal{H}_{K^E} \times \mathcal{H}_{K^A}$ is infinite-dimensional, the compact forward
operator `forwardOpRKHS` cannot satisfy any coercive lower bound
$\|\boldsymbol{\varphi}\|_{\mathcal{H}} \le C \|A \boldsymbol{\varphi}\|_{L^2(\rho_{\mathbf{Y}})}$
(`ms.tex:1027`). -/
theorem not_bounded_below_forwardOpRKHS (hMercer : MercerKernelAssump R HE HA KE KA)
    (hInf : ¬ FiniteDimensional ℝ (WithLp 2 (HE × HA)))
    (ρY : Measure (StateConfig d N))
    [IsFiniteMeasure (tildeRhoE R hR (ρY.map Prod.fst))]
    [IsFiniteMeasure (tildeRhoA R hR ρY)] :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ φ : WithLp 2 (HE × HA),
      ‖φ‖ ≤ C * ‖forwardOpRKHS R hR hMercer ρY φ‖ := by
  rintro ⟨C, hC, hLow⟩
  let A := forwardOpRKHS R hR hMercer ρY
  let B : Set (WithLp 2 (HE × HA)) := Metric.closedBall 0 1
  have hCompK : IsCompact (closure (A '' B)) :=
    (isCompactOperator_forwardOpRKHS R hR hMercer ρY).isCompact_closure_image_closedBall 1
  have hSeqB : IsSeqCompact B := by
    intro x hx
    have hxK : ∀ n, A (x n) ∈ closure (A '' B) := fun n ↦
      subset_closure ⟨x n, hx n, rfl⟩
    obtain ⟨y, -, φ, hMono, hTend⟩ := hCompK.isSeqCompact hxK
    have hCauchyA : CauchySeq (fun n ↦ A (x (φ n))) := hTend.cauchySeq
    have hCauchyX : CauchySeq (fun n ↦ x (φ n)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hCauchyA (ε / C) (div_pos hε hC)
      refine ⟨N₀, fun m hm n hn ↦ ?_⟩
      have hDist := hN₀ m hm n hn
      rw [dist_eq_norm, ← map_sub] at hDist
      rw [dist_eq_norm]
      calc ‖x (φ m) - x (φ n)‖
        _ ≤ C * ‖A (x (φ m) - x (φ n))‖ := hLow (x (φ m) - x (φ n))
        _ < C * (ε / C) := mul_lt_mul_of_pos_left hDist hC
        _ = ε := mul_div_cancel₀ ε hC.ne'
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hCauchyX
    exact ⟨z,
      Metric.isClosed_closedBall.mem_of_tendsto hz (Filter.Eventually.of_forall fun n ↦ hx (φ n)),
      φ, hMono, hz⟩
  exact hInf (FiniteDimensional.of_isCompact_closedBall₀ ℝ zero_lt_one hSeqB.isCompact)

/-- When $\mathcal{H}_{K^E} \times \mathcal{H}_{K^A}$ is infinite-dimensional, `forwardOpRKHS`
admits no bounded linear left inverse (and hence no bounded inverse) (`ms.tex:1027`). -/
theorem not_exists_leftInv_forwardOpRKHS (hMercer : MercerKernelAssump R HE HA KE KA)
    (hInf : ¬ FiniteDimensional ℝ (WithLp 2 (HE × HA)))
    (ρY : Measure (StateConfig d N))
    [IsFiniteMeasure (tildeRhoE R hR (ρY.map Prod.fst))]
    [IsFiniteMeasure (tildeRhoA R hR ρY)] :
    ¬ ∃ T : MeasureTheory.Lp (EuclideanSpace ℝ (SnapIdx N d)) 2 ρY →L[ℝ] WithLp 2 (HE × HA),
      T.comp (forwardOpRKHS R hR hMercer ρY) = ContinuousLinearMap.id ℝ (WithLp 2 (HE × HA)) := by
  rintro ⟨T, hT⟩
  apply not_bounded_below_forwardOpRKHS R hR hMercer hInf ρY
  refine ⟨‖T‖ + 1, by positivity, fun φ ↦ ?_⟩
  have hId : φ = T (forwardOpRKHS R hR hMercer ρY φ) := by
    have h1 := congr_arg (fun L : WithLp 2 (HE × HA) →L[ℝ] WithLp 2 (HE × HA) ↦ L φ) hT
    simpa using h1.symm
  conv_lhs => rw [hId]
  exact (T.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

end Compactness

/-! ### Section 2: Counterexample to measure-equivalence coercivity (`ms.tex:1017`) -/

section MeasureEquivalenceCounterexample

private noncomputable def bumpHat (n : ℕ) (r : Set.Icc (0 : ℝ) 1) : ℝ :=
  max 0 (1 - |r.1 - 3 * (1 / 2 : ℝ) ^ (n + 3)| / (1 / 2 : ℝ) ^ (n + 3))

private theorem bumpHat_nonneg (n : ℕ) (r : Set.Icc (0 : ℝ) 1) : 0 ≤ bumpHat n r :=
  le_max_left _ _

private theorem bumpHat_le_one (n : ℕ) (r : Set.Icc (0 : ℝ) 1) : bumpHat n r ≤ 1 := by
  unfold bumpHat
  refine max_le zero_le_one ?_
  have hDiv : 0 ≤ |r.1 - 3 * (1 / 2 : ℝ) ^ (n + 3)| / (1 / 2 : ℝ) ^ (n + 3) := by positivity
  linarith

private theorem continuous_bumpHat (n : ℕ) : Continuous (bumpHat n) :=
  continuous_const.max
    (continuous_const.sub (((continuous_subtype_val.sub continuous_const).abs).div_const _))

private theorem bumpHat_support_Ioo (n : ℕ) {r : Set.Icc (0 : ℝ) 1} (hPos : bumpHat n r ≠ 0) :
    (1 / 2 : ℝ) ^ (n + 2) < r.1 ∧ r.1 < (1 / 2 : ℝ) ^ (n + 1) := by
  have hδ : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 3) := by positivity
  have hSub : 0 < 1 - |r.1 - 3 * (1 / 2 : ℝ) ^ (n + 3)| / (1 / 2 : ℝ) ^ (n + 3) := by
    by_contra hLe
    push Not at hLe
    exact hPos (max_eq_left hLe)
  have hAbs : |r.1 - 3 * (1 / 2 : ℝ) ^ (n + 3)| < (1 / 2 : ℝ) ^ (n + 3) :=
    (div_lt_one hδ).mp (by linarith)
  obtain ⟨hL, hR⟩ := abs_lt.mp hAbs
  have hPow2 : (1 / 2 : ℝ) ^ (n + 2) = 2 * (1 / 2 : ℝ) ^ (n + 3) := by
    rw [show n + 2 = n + 2 from rfl, show n + 3 = (n + 2) + 1 from rfl, pow_succ]; ring
  have hPow1 : (1 / 2 : ℝ) ^ (n + 1) = 4 * (1 / 2 : ℝ) ^ (n + 3) := by
    rw [show n + 3 = (n + 1) + 2 from rfl, pow_add]; ring
  exact ⟨by linarith, by linarith⟩

private theorem bumpHat_disjoint {m n : ℕ} (hmn : m ≠ n) (r : Set.Icc (0 : ℝ) 1) :
    bumpHat m r * bumpHat n r = 0 := by
  by_cases hm : bumpHat m r = 0
  · simp [hm]
  · by_cases hn : bumpHat n r = 0
    · simp [hn]
    · obtain ⟨hmL, hmR⟩ := bumpHat_support_Ioo m hm
      obtain ⟨hnL, hnR⟩ := bumpHat_support_Ioo n hn
      rcases lt_trichotomy m n with hlt | heq | hgt
      · have hPow : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ (m + 2) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        linarith
      · exact False.elim (hmn heq)
      · have hPow : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ (n + 2) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        linarith

private theorem bumpHat_mid_mem (n : ℕ) :
    3 * (1 / 2 : ℝ) ^ (n + 3) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, ?_⟩
  have h1 : (1 / 2 : ℝ) ^ (n + 3) ≤ (1 / 2 : ℝ) ^ 3 :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  linarith [show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num]

private theorem bumpHat_at_mid (n k : ℕ) :
    bumpHat k ⟨3 * (1 / 2 : ℝ) ^ (n + 3), bumpHat_mid_mem n⟩ = if k = n then 1 else 0 := by
  by_cases hk : k = n
  · subst hk
    simp [bumpHat]
  · simp only [hk, ↓reduceIte]
    have hmSelf : bumpHat n ⟨3 * (1 / 2 : ℝ) ^ (n + 3), bumpHat_mid_mem n⟩ = 1 := by
      simp [bumpHat]
    have hDisj := bumpHat_disjoint (Ne.symm hk)
      ⟨3 * (1 / 2 : ℝ) ^ (n + 3), bumpHat_mid_mem n⟩
    rw [hmSelf, one_mul] at hDisj
    exact hDisj

private noncomputable def bumpMercerKernel (r r' : Set.Icc (0 : ℝ) 1) : ℝ :=
  ∑' n : ℕ, (1 / 2 : ℝ) ^ n * (bumpHat n r * bumpHat n r')

private theorem continuous_bumpMercerKernel :
    Continuous (Function.uncurry bumpMercerKernel) := by
  refine continuous_tsum
    (f := fun n (p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) ↦
      (1 / 2 : ℝ) ^ n * (bumpHat n p.1 * bumpHat n p.2))
    (fun n ↦ continuous_const.mul
      ((continuous_bumpHat n).comp continuous_fst |>.mul
        ((continuous_bumpHat n).comp continuous_snd)))
    (summable_geometric_two)
    fun n ⟨r, r'⟩ ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity),
    abs_of_nonneg (bumpHat_nonneg n r), abs_of_nonneg (bumpHat_nonneg n r')]
  calc (1 / 2 : ℝ) ^ n * (bumpHat n r * bumpHat n r')
    _ ≤ (1 / 2 : ℝ) ^ n * (1 * 1) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (bumpHat_le_one n r) (bumpHat_le_one n r')
          (bumpHat_nonneg n r') zero_le_one) (by positivity)
    _ = (1 / 2 : ℝ) ^ n := by rw [mul_one, mul_one]

private theorem posSemidef_bumpMercerKernel : Matrix.PosSemidef bumpMercerKernel := by
  refine ⟨?_, fun v ↦ ?_⟩
  · ext r r'
    simp only [bumpMercerKernel]
    exact tsum_congr fun n ↦ by ring
  · have hSumm (r r' : Set.Icc (0 : ℝ) 1) :
        Summable (fun n ↦ (1 / 2 : ℝ) ^ n * (bumpHat n r * bumpHat n r')) := by
      refine Summable.of_nonneg_of_le (fun n ↦
          mul_nonneg (by positivity) (mul_nonneg (bumpHat_nonneg n r) (bumpHat_nonneg n r')))
        (fun n ↦ by
          calc (1 / 2 : ℝ) ^ n * (bumpHat n r * bumpHat n r')
            _ ≤ (1 / 2 : ℝ) ^ n * (1 * 1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (bumpHat_le_one n r) (bumpHat_le_one n r')
                  (bumpHat_nonneg n r') zero_le_one) (by positivity)
            _ = (1 / 2 : ℝ) ^ n := by rw [mul_one, mul_one])
        summable_geometric_two
    have hTerm : ∀ r ∈ v.support, ∀ r' ∈ v.support,
        Summable fun n : ℕ ↦ v r * ((1 / 2 : ℝ) ^ n * (bumpHat n r * bumpHat n r')) * v r' :=
      fun r _ r' _ ↦ by
        simpa only [mul_assoc] using ((hSumm r r').mul_left (v r)).mul_right (v r')
    have hEq : (v.sum fun x vx ↦ v.sum fun x_1 vx_1 ↦
          star vx * bumpMercerKernel x x_1 * vx_1) =
        ∑' n : ℕ, (1 / 2 : ℝ) ^ n * (∑ r ∈ v.support, v r * bumpHat n r) ^ 2 := by
      simp only [Finsupp.sum, star_trivial, bumpMercerKernel]
      have h1 : (∑ x ∈ v.support, ∑ x_1 ∈ v.support,
            v x * (∑' n : ℕ, (1 / 2 : ℝ) ^ n * (bumpHat n x * bumpHat n x_1)) * v x_1) =
          ∑ x ∈ v.support, ∑ x_1 ∈ v.support, ∑' n : ℕ,
            v x * ((1 / 2 : ℝ) ^ n * (bumpHat n x * bumpHat n x_1)) * v x_1 := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x_1 _ ↦ ?_
        rw [← tsum_mul_left, ← tsum_mul_right]
      rw [h1]
      have hSwap1 : (∑ x ∈ v.support, ∑ x_1 ∈ v.support, ∑' n : ℕ,
            v x * ((1 / 2 : ℝ) ^ n * (bumpHat n x * bumpHat n x_1)) * v x_1) =
          ∑' n : ℕ, ∑ x ∈ v.support, ∑ x_1 ∈ v.support,
            v x * ((1 / 2 : ℝ) ^ n * (bumpHat n x * bumpHat n x_1)) * v x_1 := by
        rw [Summable.tsum_finsetSum fun x hx ↦
          summable_sum fun x_1 hx_1 ↦ hTerm x hx x_1 hx_1]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        exact (Summable.tsum_finsetSum fun x_1 hx_1 ↦ hTerm x hx x_1 hx_1).symm
      rw [hSwap1]
      refine tsum_congr fun n ↦ ?_
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      exact Finset.sum_congr rfl fun x_1 _ ↦ by ring
    rw [hEq]
    exact tsum_nonneg fun n ↦ mul_nonneg (by positivity) (sq_nonneg _)

private theorem bumpMercerKernel_mid (n : ℕ) (r : Set.Icc (0 : ℝ) 1) :
    bumpMercerKernel r ⟨3 * (1 / 2 : ℝ) ^ (n + 3), bumpHat_mid_mem n⟩ =
      (1 / 2 : ℝ) ^ n * bumpHat n r := by
  unfold bumpMercerKernel
  rw [tsum_eq_single n]
  · rw [bumpHat_at_mid n n]; simp
  · intro k hk
    rw [bumpHat_at_mid n k]; simp [hk]

private theorem posSemidef_scalarIdOp {α : Type} {k : α → α → ℝ} (hk : Matrix.PosSemidef k) :
    (Matrix.of fun x y : α ↦ k x y • ContinuousLinearMap.id ℝ ℝ).PosSemidef := by
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  have hsym (a b : α) : k a b = k b a := by simpa using hk.isHermitian.apply b a
  refine ⟨?_, fun vv ↦ ?_⟩
  · ext x y
    rw [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply,
      ContinuousLinearMap.star_eq_adjoint]
    refine ext_inner_right ℝ fun (w : ℝ) ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, smul_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_left, real_inner_smul_right, hsym y x]
  · have hEq : (vv.sum fun x w ↦ vv.sum fun x' w' ↦
        ⟪(Matrix.of fun a b : α ↦ k a b • ContinuousLinearMap.id ℝ ℝ) x' x w, w'⟫) =
        vv.sum fun x w ↦ vv.sum fun x' w' ↦ star w * k x x' * w' :=
      Finsupp.sum_congr fun x _ ↦ Finsupp.sum_congr fun x' _ ↦ by
        simp only [Matrix.of_apply, smul_apply, ContinuousLinearMap.id_apply,
          RCLike.inner_apply, conj_trivial, star_trivial, hsym x' x]; ring
    simpa only [RCLike.re_to_real, hEq] using hk.2 vv

private theorem absolutelyContinuous_of_withDensity_pos {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {w : α → ℝ≥0∞} (hwMeas : Measurable w) (hwPos : ∀ x, w x ≠ 0) :
    μ ≪ μ.withDensity w := by
  intro s hsZero
  rw [withDensity_apply_eq_zero hwMeas] at hsZero
  simpa [show {x | w x ≠ 0} = Set.univ from Set.eq_univ_iff_forall.mpr hwPos] using hsZero

/-- Concrete counterexample to the equivalent-measure coercivity remark at `ms.tex:1017`
(`Papers/arxiv_2311_00902/README.md`, `## Formalization Notes` §2): for $R = 1, d = 1, N = 2$ and
$\mu_X = \mu_V = \mathrm{Unif}([0, 1])$, all standing assumptions (`MercerKernelAssump`,
`SatisfiesCoercivity`, `IsNonDegeneratePairMeasure`) hold, and there exist **probability measures**
$\rho_1, \rho_2$ on $[0, 1]$ equivalent to $\tilde{\rho}_r^E, \tilde{\rho}_r^A$
($\rho_1 \ll \tilde{\rho}_r^E \ll \rho_1$ and $\rho_2 \ll \tilde{\rho}_r^A \ll \rho_2$) for which
no coercivity constants $c_1, c_2 > 0$ exist. -/
theorem exists_equiv_measures_not_coercive :
    let μ := uniformCubeMeasure 1 1
    let ρY := iidStateMeasure 2 μ μ
    ∃ (HE HA : Type)
      (_ : NormedAddCommGroup HE) (_ : InnerProductSpace ℝ HE) (_ : CompleteSpace HE)
      (_ : RKHS ℝ HE (Set.Icc (0 : ℝ) 1) ℝ)
      (_ : NormedAddCommGroup HA) (_ : InnerProductSpace ℝ HA) (_ : CompleteSpace HA)
      (_ : RKHS ℝ HA (Set.Icc (0 : ℝ) 1) ℝ)
      (KE KA : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ)
      (_ : MercerKernelAssump 1 HE HA KE KA)
      (ρ1 ρ2 : Measure (Set.Icc (0 : ℝ) 1)),
      IsProbabilityMeasure ρ1 ∧
      IsProbabilityMeasure ρ2 ∧
      SatisfiesCoercivity 1 zero_le_one HE HA ρY ∧
      IsNonDegeneratePairMeasure 1 zero_le_one ρY ∧
      ρ1 ≪ tildeRhoE 1 zero_le_one (ρY.map Prod.fst) ∧
      tildeRhoE 1 zero_le_one (ρY.map Prod.fst) ≪ ρ1 ∧
      ρ2 ≪ tildeRhoA 1 zero_le_one ρY ∧
      tildeRhoA 1 zero_le_one ρY ≪ ρ2 ∧
      ¬ ∃ c1 > (0 : ℝ), ∃ c2 > (0 : ℝ), ∀ (φE : HE) (φA : HA),
        c1 * (∫ r, (φE r) ^ 2 ∂ρ1) + c2 * (∫ r, (φA r) ^ 2 ∂ρ2) ≤
          stateL2NormSq ρY (interactionForceIcc 1 zero_le_one φE φA) := by
  intro μ ρY
  let KE : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ := bumpMercerKernel
  let KA : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ := fun _ _ ↦ 1
  have hPsdE : Matrix.PosSemidef KE := posSemidef_bumpMercerKernel
  have hPsdA : Matrix.PosSemidef KA := ⟨by ext _ _; rfl, fun v ↦ by
    have hEq : (v.sum fun x vx ↦ v.sum fun y vy ↦ star vx * KA x y * vy) =
        (∑ x ∈ v.support, v x) ^ 2 := by
      simp only [Finsupp.sum, star_trivial, KA, mul_one, sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    rw [hEq]; exact sq_nonneg _⟩
  let KOpE := Matrix.of fun r r' ↦ KE r r' • ContinuousLinearMap.id ℝ ℝ
  let KOpA := Matrix.of fun r r' ↦ KA r r' • ContinuousLinearMap.id ℝ ℝ
  let : Fact KOpE.PosSemidef := ⟨posSemidef_scalarIdOp hPsdE⟩
  let : Fact KOpA.PosSemidef := ⟨posSemidef_scalarIdOp hPsdA⟩
  let HE := RKHS.OfKernel KOpE
  let HA := RKHS.OfKernel KOpA
  have hScalarE : RKHS.IsScalarIdKernel HE KE :=
    (RKHS.isScalarIdKernel_iff HE KE).mpr fun r r' ↦ by rw [RKHS.OfKernel.kernel_ofKernel]; rfl
  have hScalarA : RKHS.IsScalarIdKernel HA KA :=
    (RKHS.isScalarIdKernel_iff HA KA).mpr fun r r' ↦ by rw [RKHS.OfKernel.kernel_ofKernel]; rfl
  have hMercer : MercerKernelAssump 1 HE HA KE KA :=
    mercerKernelAssump_iff.mpr ⟨zero_lt_one,
      isMercerKernel_iff.mpr ⟨continuous_bumpMercerKernel, hPsdE⟩,
      isMercerKernel_iff.mpr ⟨continuous_const, hPsdA⟩, hScalarE, hScalarA⟩
  have hProbμ : IsProbabilityMeasure μ := isProbabilityMeasure_uniformCubeMeasure 1 zero_lt_one
  have hCompμ : IsCompact (Measure.support μ) := isCompact_support_uniformCubeMeasure 1 zero_lt_one
  obtain ⟨hFinE, hFinA⟩ :=
    isFiniteMeasure_tildeRho_iidStateMeasure (N := 2) 1 zero_le_one hCompμ hCompμ
  have hCoerc := satisfiesCoercivity_iidStateMeasure (d := 1) (N := 2) le_rfl 1 zero_le_one
    hMercer hCompμ hCompμ
  have hND : IsNonDegeneratePairMeasure 1 zero_le_one ρY :=
    isNonDegeneratePairMeasure_uniformCube (d := 1) (N := 2) le_rfl zero_le_one zero_lt_one
      (by simp)
  obtain ⟨hOpenE, hOpenA⟩ :=
    isOpenPosMeasure_factors_of_isNonDegeneratePairMeasure 1 zero_le_one hND
  let ρE0 := tildeRhoE 1 zero_le_one (ρY.map Prod.fst)
  let ρA0 := tildeRhoA 1 zero_le_one ρY
  let w : Set.Icc (0 : ℝ) 1 → ℝ≥0∞ :=
    fun r ↦ if r.1 = 0 then 1 else ENNReal.ofReal ((r.1 ^ 2)⁻¹)
  have hwMeas : Measurable w :=
    Measurable.ite ((isClosed_singleton.preimage continuous_subtype_val).measurableSet)
      measurable_const (((continuous_subtype_val.pow 2).measurable).inv.ennreal_ofReal)
  have hwPos : ∀ r : Set.Icc (0 : ℝ) 1, w r ≠ 0 := fun r ↦ by
    by_cases hr : r.1 = 0
    · simp only [w, hr, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
    · simp only [w, hr, ↓reduceIte, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      have hrPos : 0 < r.1 := lt_of_le_of_ne r.2.1 (Ne.symm hr)
      positivity
  have hwLtTop : ∀ r : Set.Icc (0 : ℝ) 1, w r < ∞ := fun r ↦ by
    by_cases hr : r.1 = 0
    · simp only [w, hr, ↓reduceIte, ENNReal.one_lt_top]
    · simp only [w, hr, ↓reduceIte, ENNReal.ofReal_lt_top]
  let ρX : Measure (PosConfig 1 2) := Measure.pi fun _ : Fin 2 ↦ μ
  have hProbρX : IsProbabilityMeasure ρX := inferInstance
  have hwLintLe : ∫⁻ r, w r ∂ρE0 ≤ 1 := by
    change ∫⁻ r, w r ∂tildeRhoE 1 zero_le_one (ρY.map Prod.fst) ≤ 1
    rw [map_fst_iidStateMeasure 2 μ μ, lintegral_tildeRhoE 1 zero_le_one ρX hwMeas]
    have hAeBdd : ∀ᵐ X ∂ρX, PairDistBounded 1 X := by
      have hSupp : ∀ᵐ X ∂ρX, ∀ i : Fin 2, X i ∈ Measure.support μ :=
        Filter.eventually_all.mpr fun i ↦
          (MeasureTheory.measurePreserving_eval _ i).quasiMeasurePreserving.ae
            Measure.support_mem_ae
      filter_upwards [hSupp] with X hX
      refine pairDistBounded_iff.mpr fun i j ↦ ?_
      have hi := (support_uniformCubeMeasure_subset 1 zero_lt_one (hX i)) 0
      have hj := (support_uniformCubeMeasure_subset 1 zero_lt_one (hX j)) 0
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]
      simp only [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, PiLp.sub_apply]
      exact abs_le.mpr ⟨by linarith [hi.2, hj.1], by linarith [hi.1, hj.2]⟩
    have hTermLe : ∀ p : Fin 2 × Fin 2,
        ∫⁻ X, w (pairDistIcc 1 zero_le_one X p.1 p.2) * ENNReal.ofReal (‖X p.2 - X p.1‖ ^ 2) ∂ρX ≤
          1 := by
      intro p
      calc ∫⁻ X, w (pairDistIcc 1 zero_le_one X p.1 p.2) *
            ENNReal.ofReal (‖X p.2 - X p.1‖ ^ 2) ∂ρX
        _ ≤ ∫⁻ _ : PosConfig 1 2, (1 : ℝ≥0∞) ∂ρX := by
          refine lintegral_mono_ae ?_
          filter_upwards [hAeBdd] with X hX
          have hDistLe := pairDistBounded_iff.mp hX p.1 p.2
          by_cases hZero : ‖X p.2 - X p.1‖ = 0
          · simp [hZero]
          · have hPos : 0 < ‖X p.2 - X p.1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hZero)
            have hIcc : pairDistIcc 1 zero_le_one X p.1 p.2 =
                ⟨‖X p.2 - X p.1‖, hPos.le, hDistLe⟩ := by
              ext; rw [pairDistIcc_apply, Set.projIcc_of_mem zero_le_one ⟨hPos.le, hDistLe⟩]
            rw [hIcc]
            have hNe : (⟨‖X p.2 - X p.1‖, hPos.le, hDistLe⟩ : Set.Icc (0 : ℝ) 1).1 ≠ 0 := hZero
            simp only [w, hNe, ↓reduceIte]
            rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (pow_ne_zero 2 hZero),
              ENNReal.ofReal_one]
        _ = 1 := by simp
    have hCoeff : (((2 : ℕ) : ℝ≥0∞) * ((2 - 1 : ℕ) : ℝ≥0∞))⁻¹ = (2 : ℝ≥0∞)⁻¹ := by norm_num
    have hCard : ((Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p ↦ p.1 ≠ p.2)).card = 2 := by
      decide
    rw [hCoeff]
    calc (2 : ℝ≥0∞)⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p ↦ p.1 ≠ p.2),
          ∫⁻ X, w (pairDistIcc 1 zero_le_one X p.1 p.2) *
            ENNReal.ofReal (‖X p.2 - X p.1‖ ^ 2) ∂ρX
      _ ≤ (2 : ℝ≥0∞)⁻¹ *
          ∑ _ ∈ (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p ↦ p.1 ≠ p.2), (1 : ℝ≥0∞) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hTermLe p) zero_le
      _ = (2 : ℝ≥0∞)⁻¹ * 2 := by rw [Finset.sum_const, hCard, nsmul_eq_mul, mul_one]; simp
      _ = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  let μ₁ : Measure (Set.Icc (0 : ℝ) 1) := ρE0.withDensity w
  have hμ₁UnivLe : μ₁ Set.univ ≤ 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]; exact hwLintLe
  have hμ₁UnivTop : μ₁ Set.univ ≠ ∞ := (hμ₁UnivLe.trans_lt ENNReal.one_lt_top).ne
  have hμ₁UnivPos : 0 < μ₁ Set.univ := by
    let U : Set (Set.Icc (0 : ℝ) 1) := {r | (1 / 2 : ℝ) < r.1}
    have hUOpen : IsOpen U := isOpen_lt continuous_const continuous_subtype_val
    have hUNe : U.Nonempty := ⟨⟨1, zero_le_one, le_rfl⟩, by norm_num [U]⟩
    have hρE0U : 0 < ρE0 U := (hOpenE.open_pos U hUOpen hUNe).bot_lt
    calc 0 < ρE0 U := hρE0U
      _ = ∫⁻ _ in U, (1 : ℝ≥0∞) ∂ρE0 := by rw [setLIntegral_const, one_mul]
      _ ≤ ∫⁻ r in U, w r ∂ρE0 := setLIntegral_mono' hUOpen.measurableSet fun r hr ↦ by
        have hrPos : (0 : ℝ) < r.1 := by linarith [show (1 / 2 : ℝ) < r.1 from hr]
        have hrSq : r.1 ^ 2 ≤ 1 := by nlinarith [r.2.1, r.2.2]
        have hInv : (1 : ℝ) ≤ (r.1 ^ 2)⁻¹ :=
          (one_le_inv₀ (sq_pos_of_pos hrPos)).mpr hrSq
        simp only [w, hrPos.ne', ↓reduceIte]
        exact ENNReal.one_le_ofReal.mpr hInv
      _ = μ₁ U := (withDensity_apply _ hUOpen.measurableSet).symm
      _ ≤ μ₁ Set.univ := measure_mono (Set.subset_univ U)
  let Z₁ : ℝ≥0∞ := (μ₁ Set.univ)⁻¹
  have hZ₁Pos : 0 < Z₁ := ENNReal.inv_pos.mpr hμ₁UnivTop
  have hZ₁Top : Z₁ ≠ ∞ := ENNReal.inv_ne_top.mpr hμ₁UnivPos.ne'
  let ρ₁ : Measure (Set.Icc (0 : ℝ) 1) := Z₁ • μ₁
  have hProbρ₁ : IsProbabilityMeasure ρ₁ := ⟨by
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hμ₁UnivPos.ne' hμ₁UnivTop]⟩
  have hρA0Pos : ρA0 Set.univ ≠ 0 :=
    hOpenA.open_pos Set.univ isOpen_univ ⟨⟨0, le_rfl, zero_le_one⟩, trivial⟩
  have hρA0Top : ρA0 Set.univ ≠ ∞ := measure_ne_top ρA0 Set.univ
  let Z₂ : ℝ≥0∞ := (ρA0 Set.univ)⁻¹
  have hZ₂Pos : 0 < Z₂ := ENNReal.inv_pos.mpr hρA0Top
  let ρ₂ : Measure (Set.Icc (0 : ℝ) 1) := Z₂ • ρA0
  have hProbρ₂ : IsProbabilityMeasure ρ₂ := ⟨by
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hρA0Pos hρA0Top]⟩
  have hAC1 : ρ₁ ≪ ρE0 :=
    (withDensity_absolutelyContinuous ρE0 w).smul_left Z₁
  have hAC1' : ρE0 ≪ ρ₁ :=
    (absolutelyContinuous_of_withDensity_pos ρE0 hwMeas hwPos).trans
      (Measure.AbsolutelyContinuous.rfl.smul_right hZ₁Pos.ne')
  have hAC2 : ρ₂ ≪ ρA0 := Measure.AbsolutelyContinuous.rfl.smul_left Z₂
  have hAC2' : ρA0 ≪ ρ₂ := Measure.AbsolutelyContinuous.rfl.smul_right hZ₂Pos.ne'
  refine ⟨HE, HA, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    KE, KA, hMercer, ρ₁, ρ₂, hProbρ₁, hProbρ₂, hCoerc, hND, hAC1, hAC1', hAC2, hAC2', ?_⟩
  rintro ⟨c1, hc1, c2, -, hFalse⟩
  have hZ₁Real : 1 ≤ Z₁.toReal := by
    rw [show Z₁.toReal = (μ₁ Set.univ).toReal⁻¹ from ENNReal.toReal_inv (μ₁ Set.univ)]
    exact (one_le_inv₀ (ENNReal.toReal_pos hμ₁UnivPos.ne' hμ₁UnivTop)).mpr
      (by simpa using ENNReal.toReal_mono ENNReal.one_lt_top.ne hμ₁UnivLe)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((2 : ℝ) / c1) (by norm_num : (1 : ℝ) < 4)
  have hc1Pow : (2 : ℝ) < c1 * (4 : ℝ) ^ (n + 1) := by
    have h1 : (2 : ℝ) < c1 * (4 : ℝ) ^ n := by linarith [(div_lt_iff₀ hc1).mp hn]
    have h2 : (4 : ℝ) ^ n ≤ (4 : ℝ) ^ (n + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
    linarith [mul_le_mul_of_nonneg_left h2 hc1.le]
  let mPt : Set.Icc (0 : ℝ) 1 := ⟨3 * (1 / 2 : ℝ) ^ (n + 3), bumpHat_mid_mem n⟩
  let φE : HE := RKHS.kerFun HE mPt 1
  have hφEEval (r : Set.Icc (0 : ℝ) 1) : φE r = (1 / 2 : ℝ) ^ n * bumpHat n r := by
    change (RKHS.kerFun HE mPt 1) r = _
    rw [RKHS.kerFun_apply, (RKHS.isScalarIdKernel_iff HE KE).mp hScalarE r mPt, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
    exact bumpMercerKernel_mid n r
  have hφECont : Continuous (fun r ↦ (φE r) ^ 2) :=
    ((continuous_of_mercerKernelAssump hMercer).1 φE).pow 2
  have hAbsLe1 (r : Set.Icc (0 : ℝ) 1) : |φE r| ≤ 1 := by
    rw [hφEEval r, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (bumpHat_nonneg n r)]
    exact (mul_le_mul (pow_le_one₀ (by positivity) (by norm_num)) (bumpHat_le_one n r)
      (bumpHat_nonneg n r) zero_le_one).trans_eq (mul_one _)
  have hIntE0 : Integrable (fun r ↦ (φE r) ^ 2) ρE0 :=
    Integrable.of_bound hφECont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun r ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hAbsLe1 r))
  have hPosE0 : 0 < ∫ r, (φE r) ^ 2 ∂ρE0 := by
    let V : Set (Set.Icc (0 : ℝ) 1) := {r | (1 / 2 : ℝ) < bumpHat n r}
    have hVOpen : IsOpen V := isOpen_lt continuous_const (continuous_bumpHat n)
    have hVNe : V.Nonempty := ⟨mPt, by
      change (1 / 2 : ℝ) < bumpHat n ⟨3 * (1 / 2 : ℝ) ^ (n + 3), bumpHat_mid_mem n⟩
      have hAt := bumpHat_at_mid n n
      simp only [↓reduceIte] at hAt
      linarith⟩
    have hρVPos : 0 < (ρE0 V).toReal := ENNReal.toReal_pos
      (hOpenE.open_pos V hVOpen hVNe) (measure_ne_top ρE0 V)
    let c₀ : ℝ := ((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ)) ^ 2
    have hc₀Pos : 0 < c₀ := by positivity
    have hIntInd : Integrable (V.indicator fun _ ↦ c₀) ρE0 :=
      (integrable_const c₀).indicator hVOpen.measurableSet
    have hLeInd : ∀ r, (V.indicator fun _ ↦ c₀) r ≤ (φE r) ^ 2 := fun r ↦ by
      by_cases hr : r ∈ V
      · rw [Set.indicator_of_mem hr, hφEEval r]
        have hBump : (1 / 2 : ℝ) < bumpHat n r := hr
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left hBump.le (by positivity)) 2
      · rw [Set.indicator_of_notMem hr]; exact sq_nonneg _
    have hIntVal : ∫ r, (V.indicator fun _ ↦ c₀) r ∂ρE0 = (ρE0 V).toReal * c₀ := by
      rw [integral_indicator hVOpen.measurableSet, setIntegral_const, smul_eq_mul,
        Measure.real_def, mul_comm]
    have hMono := integral_mono hIntInd hIntE0 hLeInd
    rw [hIntVal] at hMono
    exact lt_of_lt_of_le (mul_pos hρVPos hc₀Pos) hMono
  have hwToRealInt : Integrable (fun r ↦ (w r).toReal) ρE0 :=
    integrable_toReal_of_lintegral_ne_top hwMeas.aemeasurable
      (hwLintLe.trans_lt ENNReal.one_lt_top).ne
  have hwMulInt : Integrable (fun r ↦ (w r).toReal * (φE r) ^ 2) ρE0 := by
    refine hwToRealInt.mono'
      ((hwMeas.ennreal_toReal.mul hφECont.measurable).aestronglyMeasurable) ?_
    filter_upwards with r
    rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))]
    calc (w r).toReal * (φE r) ^ 2
      _ ≤ (w r).toReal * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (hAbsLe1 r)
      _ = (w r).toReal := mul_one _
  have hPwLe : ∀ r : Set.Icc (0 : ℝ) 1,
      (4 : ℝ) ^ (n + 1) * (φE r) ^ 2 ≤ (w r).toReal * (φE r) ^ 2 := fun r ↦ by
    by_cases hZero : bumpHat n r = 0
    · simp [hφEEval r, hZero]
    · obtain ⟨hL, hR⟩ := bumpHat_support_Ioo n hZero
      have hrPos : 0 < r.1 := lt_trans (by positivity) hL
      have hSqLt : r.1 ^ 2 < ((4 : ℝ) ^ (n + 1))⁻¹ := by
        have hPowEq : ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 = ((4 : ℝ) ^ (n + 1))⁻¹ := by
          rw [← pow_mul, mul_comm, pow_mul, show ((1 / 2 : ℝ) ^ 2) = 4⁻¹ by norm_num, inv_pow]
        rw [← hPowEq]
        exact pow_lt_pow_left₀ hR hrPos.le two_ne_zero
      have hInvGe : (4 : ℝ) ^ (n + 1) ≤ (r.1 ^ 2)⁻¹ := by
        rw [← inv_inv ((4 : ℝ) ^ (n + 1))]
        exact inv_anti₀ (sq_pos_of_pos hrPos) hSqLt.le
      have hwEq : (w r).toReal = (r.1 ^ 2)⁻¹ := by
        simp only [w, hrPos.ne', ↓reduceIte]
        exact ENNReal.toReal_ofReal (by positivity)
      rw [hwEq]
      exact mul_le_mul_of_nonneg_right hInvGe (sq_nonneg _)
  have hIntρ₁ : (4 : ℝ) ^ (n + 1) * (∫ r, (φE r) ^ 2 ∂ρE0) ≤ ∫ r, (φE r) ^ 2 ∂ρ₁ := by
    have hμ₁Eq : ∫ r, (φE r) ^ 2 ∂μ₁ = ∫ r, (w r).toReal * (φE r) ^ 2 ∂ρE0 := by
      simpa only [smul_eq_mul] using
        integral_withDensity_eq_integral_toReal_smul hwMeas (Filter.Eventually.of_forall hwLtTop)
          (fun r ↦ (φE r) ^ 2)
    have hρ₁Eq : ∫ r, (φE r) ^ 2 ∂ρ₁ = Z₁.toReal * ∫ r, (φE r) ^ 2 ∂μ₁ := by
      change ∫ r, (φE r) ^ 2 ∂(Z₁ • μ₁) = _
      rw [integral_smul_measure, smul_eq_mul]
    have hMono := integral_mono (hIntE0.const_mul ((4 : ℝ) ^ (n + 1))) hwMulInt hPwLe
    rw [integral_const_mul, ← hμ₁Eq] at hMono
    have hμ₁Nonneg : 0 ≤ ∫ r, (φE r) ^ 2 ∂μ₁ := integral_nonneg fun _ ↦ sq_nonneg _
    calc (4 : ℝ) ^ (n + 1) * (∫ r, (φE r) ^ 2 ∂ρE0)
      _ ≤ 1 * (∫ r, (φE r) ^ 2 ∂μ₁) := by simpa only [one_mul] using hMono
      _ ≤ Z₁.toReal * (∫ r, (φE r) ^ 2 ∂μ₁) := mul_le_mul_of_nonneg_right hZ₁Real hμ₁Nonneg
      _ = ∫ r, (φE r) ^ 2 ∂ρ₁ := hρ₁Eq.symm
  have hUpper : stateL2NormSq ρY (interactionForceIcc 1 zero_le_one φE (0 : HA)) ≤
      2 * (∫ r, (φE r) ^ 2 ∂ρE0) := by
    let φ : WithLp 2 (HE × HA) := WithLp.toLp 2 (φE, (0 : HA))
    rw [show interactionForceIcc 1 zero_le_one φE (0 : HA) =
        interactionForceIcc 1 zero_le_one φ.fst φ.snd from rfl,
      ← norm_forwardOpRKHS_sq 1 zero_le_one hMercer ρY φ, forwardOpRKHS_apply]
    have hOpLe := (forwardOpL2 1 zero_le_one ρY).le_opNorm
      (rkhsToExplorationL2CLM 1 zero_le_one hMercer ρY φ)
    have hNormSq : ‖forwardOpL2 1 zero_le_one ρY
          (rkhsToExplorationL2CLM 1 zero_le_one hMercer ρY φ)‖ ^ 2 ≤
        (Real.sqrt 2 * ‖rkhsToExplorationL2CLM 1 zero_le_one hMercer ρY φ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hOpLe.trans (mul_le_mul_of_nonneg_right
        (opNorm_forwardOpL2_le 1 zero_le_one ρY) (norm_nonneg _))) 2
    rw [mul_pow, Real.sq_sqrt zero_le_two, norm_rkhsToExplorationL2CLM_sq] at hNormSq
    simpa [φ, zero_pow two_ne_zero] using hNormSq
  have hTest : c1 * (∫ r, (φE r) ^ 2 ∂ρ₁) ≤
      stateL2NormSq ρY (interactionForceIcc 1 zero_le_one φE (0 : HA)) := by
    have h0 := hFalse φE (0 : HA)
    have hZeroInt : (∫ r, ((0 : HA) r) ^ 2 ∂ρ₂) = 0 := by
      simp [RKHS.coe_zero, zero_pow two_ne_zero]
    rw [hZeroInt, mul_zero, add_zero] at h0
    exact h0
  have hLowerStrict :
      2 * (∫ r, (φE r) ^ 2 ∂ρE0) < c1 * (∫ r, (φE r) ^ 2 ∂ρ₁) := by
    calc 2 * (∫ r, (φE r) ^ 2 ∂ρE0)
      _ < (c1 * (4 : ℝ) ^ (n + 1)) * (∫ r, (φE r) ^ 2 ∂ρE0) :=
        mul_lt_mul_of_pos_right hc1Pow hPosE0
      _ = c1 * ((4 : ℝ) ^ (n + 1) * (∫ r, (φE r) ^ 2 ∂ρE0)) := mul_assoc _ _ _
      _ ≤ c1 * (∫ r, (φE r) ^ 2 ∂ρ₁) := mul_le_mul_of_nonneg_left hIntρ₁ hc1.le
  linarith

end MeasureEquivalenceCounterexample

end Papers.arxiv_2311_00902
