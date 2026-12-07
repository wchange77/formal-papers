module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhong Mou, Yeyu Zhang, Xuewen Zhu, Qiao
   Zhuang, "PAS-Net: Physics-informed Adaptive Scale Deep Operator Network", arXiv:2511.14925
   (v1), https://arxiv.org/abs/2511.14925. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14925.Counterexamples

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# $L^2([0, 1])$ Integral-Operator Collapse (Proposition 2) and NTK Flow Non-Vacuity

This module complements `NTKSemigroup.lean`, `NTKConvergence.lean`, and `Counterexamples.lean` with:

1. **Bounded linear $L^2([0, 1])$ integral-operator collapse for Proposition 2
   (`unitIntervalKernelOp`, `prop2_gaussian_kernel_l2_operator_collapse`)**:
   Constructs the genuine bounded self-adjoint positive-semidefinite integral operators
   $\mathcal{T}_K, \mathcal{T}_{K_\varepsilon} : L^2([0, 1]) \to L^2([0, 1])$ associated with the
   Gaussian kernel $K(z, z') = \exp(-\|z - z'\|^2)$ and adaptive-scale kernel
   $K_\varepsilon(x, y) = K(\phi_\varepsilon(x), \phi_\varepsilon(y))$, proves that
   $\langle \mathcal{T}_K \mathbf{1}_{[0,1]}, \mathbf{1}_{[0,1]}\rangle_{L^2([0,1])} > \frac{1}{3}
   \|\mathbf{1}_{[0,1]}\|_{L^2([0,1])}^2$, and shows that for **every** $\lambda_0 > 0$ there
   exists $\varepsilon_0 > 0$ such that for **all** $\varepsilon \in (0, \varepsilon_0)$, every
   $\varphi \in L^2([0, 1])$ satisfies
   $\langle \mathcal{T}_{K_\varepsilon} \varphi, \varphi\rangle_{L^2([0,1])} \le \lambda_0
   \|\varphi\|_{L^2([0,1])}^2$ and every eigenvalue $\lambda$ of $\mathcal{T}_{K_\varepsilon}$
   satisfies $\lambda \le \lambda_0$.
2. **Joint non-vacuity witnesses for Proposition 1 (`exists_nontrivial_ntk_lp_gradient_flow`) and
   the finite-sample radial $\varepsilon \to 0^+$ strict improvement
   (`exists_nontrivial_empirical_radial_inverseScale_improvement`)**:
   Demonstrates that all hypotheses of `ntk_lp_gradient_flow_convergence` and
   `empirical_radial_inverseScale_minEigenvalue_lt` are simultaneously satisfied on explicit
   non-degenerate probability spaces and kernels with strictly positive spectral gaps and
   strictly decreasing error trajectories.
-/

public section

open scoped InnerProductSpace ENNReal Matrix

namespace Papers.arxiv_2511_14925

/-! ### Bounded Linear $L^2([0, 1])$ Integral Operators and Proposition 2 Collapse -/

section L2UnitIntervalCollapse

/-- Lebesgue measure restricted to the unit interval $[0, 1] \subset \mathbb{R}$. -/
noncomputable def unitIntervalMeasure : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)

instance : MeasureTheory.IsFiniteMeasure unitIntervalMeasure :=
  ⟨by
    simp [unitIntervalMeasure, Real.volume_Icc]⟩

private lemma unitIntervalMeasure_real_univ : unitIntervalMeasure.real Set.univ = 1 := by
  simp [unitIntervalMeasure, MeasureTheory.Measure.real, Real.volume_Icc]

private lemma integrable_unitInterval_of_memLp {φ : MeasureTheory.Lp ℝ 2 unitIntervalMeasure} :
    MeasureTheory.Integrable φ unitIntervalMeasure :=
  (MeasureTheory.Lp.memLp φ).integrable one_le_two

private lemma integral_abs_le_norm_unitInterval (φ : MeasureTheory.Lp ℝ 2 unitIntervalMeasure) :
    ∫ y, |φ y| ∂unitIntervalMeasure ≤ ‖φ‖ := by
  let oneL2 : MeasureTheory.Lp ℝ 2 unitIntervalMeasure :=
    (MeasureTheory.memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  let absPhi : MeasureTheory.Lp ℝ 2 unitIntervalMeasure :=
    (MeasureTheory.Lp.memLp φ).norm.toLp (fun y ↦ |φ y|)
  have h1_norm : ‖oneL2‖ = 1 := by
    have hsq : ‖oneL2‖ ^ 2 = 1 := by
      rw [MeasureTheory.MemLp.norm_toLp_sq]
      simp [unitIntervalMeasure_real_univ]
    nlinarith [norm_nonneg oneL2]
  have habs_norm : ‖absPhi‖ = ‖φ‖ := by
    have hsq : ‖absPhi‖ ^ 2 = ‖φ‖ ^ 2 := by
      rw [MeasureTheory.MemLp.norm_toLp_sq, ← real_inner_self_eq_norm_sq,
        MeasureTheory.L2.inner_def]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      simp [sq]
    nlinarith [norm_nonneg absPhi, norm_nonneg φ]
  have hinner : ∫ y, |φ y| ∂unitIntervalMeasure = ⟪oneL2, absPhi⟫_ℝ := by
    rw [MeasureTheory.L2.inner_def]
    have hae1 : (oneL2 : ℝ → ℝ) =ᵐ[unitIntervalMeasure] fun _ ↦ 1 :=
      MeasureTheory.MemLp.coeFn_toLp _
    have hae2 : (absPhi : ℝ → ℝ) =ᵐ[unitIntervalMeasure] fun y ↦ |φ y| :=
      MeasureTheory.MemLp.coeFn_toLp _
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hae1, hae2] with y hy1 hy2
    simp [RCLike.inner_apply, conj_trivial, hy1, hy2]
  rw [hinner]
  calc ⟪oneL2, absPhi⟫_ℝ ≤ ‖oneL2‖ * ‖absPhi‖ := real_inner_le_norm oneL2 absPhi
    _ = 1 * ‖φ‖ := by rw [h1_norm, habs_norm]
    _ = ‖φ‖ := one_mul _

private lemma integrable_kernel_mul_lp (G : ℝ → ℝ → ℝ)
    (hG_cont : Continuous (fun p : ℝ × ℝ ↦ G p.1 p.2))
    (hG_nonneg : ∀ x y : ℝ, 0 ≤ G x y)
    (hG_le_one : ∀ x y : ℝ, G x y ≤ 1)
    (φ : MeasureTheory.Lp ℝ 2 unitIntervalMeasure) (x : ℝ) :
    MeasureTheory.Integrable (fun y ↦ G x y * φ y) unitIntervalMeasure :=
  integrable_unitInterval_of_memLp.bdd_mul (c := 1)
    (hG_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (hG_nonneg x y)]
      exact hG_le_one x y)

private lemma kernel_integral_memLp {G : ℝ → ℝ → ℝ}
    (hG_cont : Continuous (fun p : ℝ × ℝ ↦ G p.1 p.2))
    (hG_nonneg : ∀ x y : ℝ, 0 ≤ G x y)
    (hG_le_one : ∀ x y : ℝ, G x y ≤ 1)
    (φ : MeasureTheory.Lp ℝ 2 unitIntervalMeasure) :
    MeasureTheory.MemLp (fun x ↦ ∫ y, G x y * φ y ∂unitIntervalMeasure) 2 unitIntervalMeasure := by
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun x ↦ ∫ y, G x y * φ y ∂unitIntervalMeasure) unitIntervalMeasure := by
    have hprod : MeasureTheory.AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ G p.1 p.2 * φ p.2)
        (unitIntervalMeasure.prod unitIntervalMeasure) :=
      hG_cont.aestronglyMeasurable.mul
        ((MeasureTheory.Lp.aestronglyMeasurable φ).comp_snd)
    exact hprod.integral_prod_right'
  refine (MeasureTheory.memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have hpt_bound : ∀ x : ℝ, ‖∫ y, G x y * φ y ∂unitIntervalMeasure‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
    intro x
    have hint_y := integrable_kernel_mul_lp G hG_cont hG_nonneg hG_le_one φ x
    have habs_le : |∫ y, G x y * φ y ∂unitIntervalMeasure| ≤ ‖φ‖ := by
      calc |∫ y, G x y * φ y ∂unitIntervalMeasure|
          ≤ ∫ y, |G x y * φ y| ∂unitIntervalMeasure :=
            MeasureTheory.abs_integral_le_integral_abs
        _ ≤ ∫ y, |φ y| ∂unitIntervalMeasure := by
            refine MeasureTheory.integral_mono hint_y.abs integrable_unitInterval_of_memLp.abs
              fun y ↦ ?_
            rw [abs_mul, abs_of_nonneg (hG_nonneg x y)]
            nlinarith [hG_le_one x y, abs_nonneg (φ y)]
        _ ≤ ‖φ‖ := integral_abs_le_norm_unitInterval φ
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
  refine (MeasureTheory.integrable_const (‖φ‖ ^ 2)).mono' (hmeas.norm.pow 2) ?_
  exact Filter.Eventually.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt_bound x

/-- Bounded linear integral operator $(\mathcal{T}_G \varphi)(x) = \int_0^1 G(x, y)\,\varphi(y)\,dy$
on $L^2([0, 1])$ for any continuous kernel $0 \le G(x, y) \le 1$. -/
noncomputable def unitIntervalKernelOp (G : ℝ → ℝ → ℝ)
    (hG_cont : Continuous (fun p : ℝ × ℝ ↦ G p.1 p.2))
    (hG_nonneg : ∀ x y : ℝ, 0 ≤ G x y)
    (hG_le_one : ∀ x y : ℝ, G x y ≤ 1) :
    MeasureTheory.Lp ℝ 2 unitIntervalMeasure →L[ℝ]
      MeasureTheory.Lp ℝ 2 unitIntervalMeasure :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ (kernel_integral_memLp hG_cont hG_nonneg hG_le_one φ).toLp
        (fun x ↦ ∫ y, G x y * φ y ∂unitIntervalMeasure)
      map_add' := fun φ ψ ↦ by
        have hcongr :
            (kernel_integral_memLp hG_cont hG_nonneg hG_le_one (φ + ψ)).toLp
              (fun x ↦ ∫ y, G x y * (φ + ψ) y ∂unitIntervalMeasure) =
            ((kernel_integral_memLp hG_cont hG_nonneg hG_le_one φ).add
              (kernel_integral_memLp hG_cont hG_nonneg hG_le_one ψ)).toLp
              ((fun x ↦ ∫ y, G x y * φ y ∂unitIntervalMeasure) +
                (fun x ↦ ∫ y, G x y * ψ y ∂unitIntervalMeasure)) := by
          refine MeasureTheory.MemLp.toLp_congr _ _ ?_
          filter_upwards with x
          have hφ_int := integrable_kernel_mul_lp G hG_cont hG_nonneg hG_le_one φ x
          have hψ_int := integrable_kernel_mul_lp G hG_cont hG_nonneg hG_le_one ψ x
          have hae : (fun y ↦ G x y * (φ + ψ) y) =ᵐ[unitIntervalMeasure]
              fun y ↦ G x y * φ y + G x y * ψ y := by
            filter_upwards [MeasureTheory.Lp.coeFn_add φ ψ] with y hy
            simp only [hy, Pi.add_apply, mul_add]
          rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_add hφ_int hψ_int]
          rfl
        rw [hcongr, MeasureTheory.MemLp.toLp_add]
      map_smul' := fun c φ ↦ by
        simp only [RingHom.id_apply]
        have hcongr :
            (kernel_integral_memLp hG_cont hG_nonneg hG_le_one (c • φ)).toLp
              (fun x ↦ ∫ y, G x y * (c • φ) y ∂unitIntervalMeasure) =
            ((kernel_integral_memLp hG_cont hG_nonneg hG_le_one φ).const_smul c).toLp
              (c • fun x ↦ ∫ y, G x y * φ y ∂unitIntervalMeasure) := by
          refine MeasureTheory.MemLp.toLp_congr _ _ ?_
          filter_upwards with x
          have hae : (fun y ↦ G x y * (c • φ) y) =ᵐ[unitIntervalMeasure]
              fun y ↦ c * (G x y * φ y) := by
            filter_upwards [MeasureTheory.Lp.coeFn_smul c φ] with y hy
            simp only [Pi.smul_apply, smul_eq_mul, hy]
            ring
          rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_const_mul]
          rfl
        rw [hcongr, MeasureTheory.MemLp.toLp_const_smul] }
    1
    (fun φ ↦ by
      rw [one_mul]
      have hsq_le : ‖(kernel_integral_memLp hG_cont hG_nonneg hG_le_one φ).toLp
          (fun x ↦ ∫ y, G x y * φ y ∂unitIntervalMeasure)‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
        rw [MeasureTheory.MemLp.norm_toLp_sq]
        have hpt_bound : ∀ x : ℝ, ‖∫ y, G x y * φ y ∂unitIntervalMeasure‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
          intro x
          have hint_y := integrable_kernel_mul_lp G hG_cont hG_nonneg hG_le_one φ x
          have habs_le : |∫ y, G x y * φ y ∂unitIntervalMeasure| ≤ ‖φ‖ := by
            calc |∫ y, G x y * φ y ∂unitIntervalMeasure|
                ≤ ∫ y, |G x y * φ y| ∂unitIntervalMeasure :=
                  MeasureTheory.abs_integral_le_integral_abs
              _ ≤ ∫ y, |φ y| ∂unitIntervalMeasure := by
                  refine MeasureTheory.integral_mono hint_y.abs integrable_unitInterval_of_memLp.abs
                    fun y ↦ ?_
                  rw [abs_mul, abs_of_nonneg (hG_nonneg x y)]
                  nlinarith [hG_le_one x y, abs_nonneg (φ y)]
              _ ≤ ‖φ‖ := integral_abs_le_norm_unitInterval φ
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
        calc ∫ x, ‖∫ y, G x y * φ y ∂unitIntervalMeasure‖ ^ 2 ∂unitIntervalMeasure
            ≤ ∫ _ : ℝ, ‖φ‖ ^ 2 ∂unitIntervalMeasure :=
              MeasureTheory.integral_mono
                ((MeasureTheory.memLp_two_iff_integrable_sq_norm
                  (kernel_integral_memLp hG_cont hG_nonneg hG_le_one φ).aestronglyMeasurable).mp
                  (kernel_integral_memLp hG_cont hG_nonneg hG_le_one φ))
                (MeasureTheory.integrable_const _) hpt_bound
          _ = ‖φ‖ ^ 2 := by simp [unitIntervalMeasure_real_univ]
      exact le_of_sq_le_sq hsq_le (norm_nonneg φ))

private lemma unitIntervalKernelOp_coeFn (G : ℝ → ℝ → ℝ)
    (hG_cont : Continuous (fun p : ℝ × ℝ ↦ G p.1 p.2))
    (hG_nonneg : ∀ x y : ℝ, 0 ≤ G x y)
    (hG_le_one : ∀ x y : ℝ, G x y ≤ 1)
    (φ : MeasureTheory.Lp ℝ 2 unitIntervalMeasure) :
    (unitIntervalKernelOp G hG_cont hG_nonneg hG_le_one φ : ℝ → ℝ) =ᵐ[unitIntervalMeasure]
      fun x ↦ ∫ y, G x y * φ y ∂unitIntervalMeasure :=
  MeasureTheory.MemLp.coeFn_toLp (kernel_integral_memLp hG_cont hG_nonneg hG_le_one φ)

private lemma setIntegral_Icc_eq_intervalIntegral (f : ℝ → ℝ) :
    ∫ x in Set.Icc (0 : ℝ) 1, f x = ∫ x in (0 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- Operator-level $L^2([0, 1])$ counterexample to Proposition 2 (`main.tex:390-424`):
for the Gaussian kernel $K(z, z') = \exp(-\|z - z'\|^2)$ and adaptive-scale feature map
$\phi_\varepsilon(x) = [x, \varepsilon^{-1}(x - x_c)]$, let $\mathcal{T}_K,
\mathcal{T}_{K_\varepsilon} :
L^2([0, 1]) \to L^2([0, 1])$ be the bounded linear integral operators on $L^2([0, 1])$.
Then:
1. the baseline operator satisfies $\langle \mathcal{T}_K \mathbf{1}, \mathbf{1}\rangle_{L^2([0,1])}
   > \frac{1}{3} \|\mathbf{1}\|_{L^2([0,1])}^2$, whereas
2. for **every** $\lambda_0 > 0$, there exists $\varepsilon_0 > 0$ such that for **all**
   $\varepsilon \in (0, \varepsilon_0)$, every $\varphi \in L^2([0, 1])$ satisfies
   $\langle \mathcal{T}_{K_\varepsilon} \varphi, \varphi\rangle_{L^2([0,1])} \le \lambda_0
   \|\varphi\|_{L^2([0,1])}^2$, and consequently **every** eigenvalue $\lambda \in \mathbb{R}$ of
   $\mathcal{T}_{K_\varepsilon}$ satisfies $\lambda \le \lambda_0$. -/
theorem prop2_gaussian_kernel_l2_operator_collapse (x_c : EuclideanSpace ℝ (Fin 1)) :
    let K0 : ℝ → ℝ → ℝ := fun x y ↦ Real.exp (-((x - y) ^ 2))
    have hK0_cont : Continuous (fun p : ℝ × ℝ ↦ K0 p.1 p.2) := by dsimp only [K0]; fun_prop
    have hK0_nonneg : ∀ x y : ℝ, 0 ≤ K0 x y := fun _ _ ↦ (Real.exp_pos _).le
    have hK0_le_one : ∀ x y : ℝ, K0 x y ≤ 1 := fun x y ↦
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x - y)])
    let T0 := unitIntervalKernelOp K0 hK0_cont hK0_nonneg hK0_le_one
    let oneL2 : MeasureTheory.Lp ℝ 2 unitIntervalMeasure :=
      (MeasureTheory.memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
    (1 / 3 : ℝ) * ‖oneL2‖ ^ 2 < ⟪T0 oneL2, oneL2⟫_ℝ ∧
    ∀ lam₀ : ℝ, 0 < lam₀ → ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀,
      let Kε : ℝ → ℝ → ℝ := fun x y ↦
        Real.exp (-‖inverseScaleFeatureMap x_c ε (WithLp.toLp 2 ![x]) -
          inverseScaleFeatureMap x_c ε (WithLp.toLp 2 ![y])‖ ^ 2)
      have hKε_cont : Continuous (fun p : ℝ × ℝ ↦ Kε p.1 p.2) := by
        have hfn : (fun p : ℝ × ℝ ↦ Kε p.1 p.2) =
            fun p ↦ Real.exp (-((1 + ε⁻¹ ^ 2) * (p.1 - p.2) ^ 2)) := by
          ext p
          dsimp only [Kε]
          rw [inverseScaleFeatureMap_norm_sq_sub, EuclideanSpace.real_norm_sq_eq]
          simp
        rw [hfn]; fun_prop
      have hKε_nonneg : ∀ x y : ℝ, 0 ≤ Kε x y := fun _ _ ↦ (Real.exp_pos _).le
      have hKε_le_one : ∀ x y : ℝ, Kε x y ≤ 1 := fun x y ↦ by
        let vx : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![x]
        let vy : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![y]
        exact Real.exp_le_one_iff.mpr
          (by nlinarith [sq_nonneg ‖inverseScaleFeatureMap x_c ε vx -
            inverseScaleFeatureMap x_c ε vy‖])
      let Tε := unitIntervalKernelOp Kε hKε_cont hKε_nonneg hKε_le_one
      (∀ φ : MeasureTheory.Lp ℝ 2 unitIntervalMeasure, ⟪Tε φ, φ⟫_ℝ ≤ lam₀ * ‖φ‖ ^ 2) ∧
      (∀ (lam : ℝ) (φ : MeasureTheory.Lp ℝ 2 unitIntervalMeasure),
        φ ≠ 0 → Tε φ = lam • φ → lam ≤ lam₀) := by
  dsimp only
  have hbase := prop2_gaussian_kernel_integral_collapse x_c
  refine ⟨?_, ?_⟩
  · have h1_norm :
        ‖(MeasureTheory.memLp_const (p := 2) (μ := unitIntervalMeasure) (1 : ℝ)).toLp
          (fun _ : ℝ ↦ (1 : ℝ))‖ ^ 2 = 1 := by
      rw [MeasureTheory.MemLp.norm_toLp_sq]
      simp [unitIntervalMeasure_real_univ]
    rw [h1_norm, mul_one, MeasureTheory.L2.inner_def]
    have hae_one :
        ((MeasureTheory.memLp_const (p := 2) (μ := unitIntervalMeasure) (1 : ℝ)).toLp
          (fun _ : ℝ ↦ (1 : ℝ)) : ℝ → ℝ) =ᵐ[unitIntervalMeasure] fun _ ↦ 1 :=
      MeasureTheory.MemLp.coeFn_toLp _
    have hae_top := unitIntervalKernelOp_coeFn
      (fun x y : ℝ ↦ Real.exp (-((x - y) ^ 2)))
      (by fun_prop)
      (fun _ _ ↦ (Real.exp_pos _).le)
      (fun x y ↦ Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x - y)]))
      ((MeasureTheory.memLp_const (p := 2) (μ := unitIntervalMeasure) (1 : ℝ)).toLp
        (fun _ : ℝ ↦ (1 : ℝ)))
    have hinner_eq :
        (∫ x, ⟪(unitIntervalKernelOp (fun x y : ℝ ↦ Real.exp (-((x - y) ^ 2)))
            (by fun_prop) (fun _ _ ↦ (Real.exp_pos _).le)
            (fun x y ↦ Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x - y)]))
            ((MeasureTheory.memLp_const (p := 2) (μ := unitIntervalMeasure) (1 : ℝ)).toLp
              (fun _ : ℝ ↦ (1 : ℝ)))) x,
          ((MeasureTheory.memLp_const (p := 2) (μ := unitIntervalMeasure) (1 : ℝ)).toLp
            (fun _ : ℝ ↦ (1 : ℝ))) x⟫_ℝ
          ∂unitIntervalMeasure) =
        ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
          Real.exp (-‖(WithLp.toLp 2 ![x] : EuclideanSpace ℝ (Fin 1)) -
            WithLp.toLp 2 ![y]‖ ^ 2) := by
      have hae_integrand :
          (fun x ↦ ⟪(unitIntervalKernelOp (fun x y : ℝ ↦ Real.exp (-((x - y) ^ 2)))
              (by fun_prop) (fun _ _ ↦ (Real.exp_pos _).le)
              (fun x y ↦ Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x - y)]))
              ((MeasureTheory.memLp_const (p := 2) (μ := unitIntervalMeasure) (1 : ℝ)).toLp
                (fun _ : ℝ ↦ (1 : ℝ)))) x,
            ((MeasureTheory.memLp_const (p := 2) (μ := unitIntervalMeasure) (1 : ℝ)).toLp
              (fun _ : ℝ ↦ (1 : ℝ))) x⟫_ℝ) =ᵐ[
              unitIntervalMeasure]
          fun x ↦ ∫ y in (0 : ℝ)..1,
            Real.exp (-‖(WithLp.toLp 2 ![x] : EuclideanSpace ℝ (Fin 1)) -
              WithLp.toLp 2 ![y]‖ ^ 2) := by
        filter_upwards [hae_top, hae_one] with x hx_top hx_one
        simp only [RCLike.inner_apply, conj_trivial, hx_top, hx_one, one_mul]
        have hy_congr :
            (fun y ↦ Real.exp (-((x - y) ^ 2)) *
              ((MeasureTheory.memLp_const (p := 2) (μ := unitIntervalMeasure) (1 : ℝ)).toLp
                (fun _ : ℝ ↦ (1 : ℝ))) y) =ᵐ[unitIntervalMeasure]
            fun y ↦ Real.exp (-((x - y) ^ 2)) := by
          filter_upwards [hae_one] with y hy
          rw [hy, mul_one]
        rw [MeasureTheory.integral_congr_ae hy_congr]
        change ∫ y in Set.Icc (0 : ℝ) 1, Real.exp (-((x - y) ^ 2)) = _
        rw [setIntegral_Icc_eq_intervalIntegral]
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        have hnorm : ‖(WithLp.toLp 2 ![x] : EuclideanSpace ℝ (Fin 1)) -
            WithLp.toLp 2 ![y]‖ ^ 2 = (x - y) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]; simp
        rw [hnorm]
      rw [MeasureTheory.integral_congr_ae hae_integrand]
      change ∫ x in Set.Icc (0 : ℝ) 1, _ = _
      exact setIntegral_Icc_eq_intervalIntegral _
    rw [hinner_eq]
    exact hbase.2.2.2.1
  · intro lam₀ hlam₀
    obtain ⟨ε₀, hε₀_pos, hε₀_prop⟩ := hbase.2.2.2.2 lam₀ hlam₀
    refine ⟨ε₀, hε₀_pos, fun ε hε ↦ ?_⟩
    obtain ⟨hrow_bound, _⟩ := hε₀_prop ε hε
    let Kε : ℝ → ℝ → ℝ := fun x y ↦
      Real.exp (-‖inverseScaleFeatureMap x_c ε (WithLp.toLp 2 ![x]) -
        inverseScaleFeatureMap x_c ε (WithLp.toLp 2 ![y])‖ ^ 2)
    have hKε_cont : Continuous (fun p : ℝ × ℝ ↦ Kε p.1 p.2) := by
      have hfn : (fun p : ℝ × ℝ ↦ Kε p.1 p.2) =
          fun p ↦ Real.exp (-((1 + ε⁻¹ ^ 2) * (p.1 - p.2) ^ 2)) := by
        ext p
        dsimp only [Kε]
        rw [inverseScaleFeatureMap_norm_sq_sub, EuclideanSpace.real_norm_sq_eq]
        simp
      rw [hfn]; fun_prop
    have hKε_symm : ∀ x y : ℝ, Kε x y = Kε y x := fun x y ↦ by
      dsimp only [Kε]; rw [norm_sub_rev]
    have hKε_nonneg : ∀ x y : ℝ, 0 ≤ Kε x y := fun _ _ ↦ (Real.exp_pos _).le
    have hKε_le_one : ∀ x y : ℝ, Kε x y ≤ 1 := fun x y ↦ by
      let vx : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![x]
      let vy : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![y]
      exact Real.exp_le_one_iff.mpr
        (by nlinarith [sq_nonneg ‖inverseScaleFeatureMap x_c ε vx -
          inverseScaleFeatureMap x_c ε vy‖])
    let Tε := unitIntervalKernelOp Kε hKε_cont hKε_nonneg hKε_le_one
    have hquad : ∀ φ : MeasureTheory.Lp ℝ 2 unitIntervalMeasure,
        ⟪Tε φ, φ⟫_ℝ ≤ lam₀ * ‖φ‖ ^ 2 := by
      intro φ
      rw [MeasureTheory.L2.inner_def]
      have hae_T := unitIntervalKernelOp_coeFn Kε hKε_cont hKε_nonneg hKε_le_one φ
      have hinner_rewrite :
          (∫ x, ⟪(Tε φ) x, φ x⟫_ℝ ∂unitIntervalMeasure) =
            ∫ x, (∫ y, Kε x y * φ y ∂unitIntervalMeasure) * φ x ∂unitIntervalMeasure := by
        refine MeasureTheory.integral_congr_ae (hae_T.mono fun x hx ↦ ?_)
        simp only [Tε, RCLike.inner_apply, conj_trivial, hx, mul_comm]
      rw [hinner_rewrite]
      have hφ_sq_int : MeasureTheory.Integrable (fun x : ℝ ↦ (φ x) ^ 2) unitIntervalMeasure := by
        have h2 := (MeasureTheory.memLp_two_iff_integrable_sq_norm
          (MeasureTheory.Lp.aestronglyMeasurable φ)).mp (MeasureTheory.Lp.memLp φ)
        simpa [Real.norm_eq_abs, sq_abs] using h2
      have hprod_left_int :
          MeasureTheory.Integrable (fun p : ℝ × ℝ ↦ Kε p.1 p.2 * (φ p.1) ^ 2)
            (unitIntervalMeasure.prod unitIntervalMeasure) := by
        have h1 : MeasureTheory.Integrable (fun p : ℝ × ℝ ↦ (φ p.1) ^ 2)
            (unitIntervalMeasure.prod unitIntervalMeasure) :=
          hφ_sq_int.comp_fst unitIntervalMeasure
        refine h1.bdd_mul (c := 1) hKε_cont.aestronglyMeasurable
          (Filter.Eventually.of_forall fun p ↦ ?_)
        rw [Real.norm_of_nonneg (hKε_nonneg p.1 p.2)]
        exact hKε_le_one p.1 p.2
      have hprod_right_int :
          MeasureTheory.Integrable (fun p : ℝ × ℝ ↦ Kε p.1 p.2 * (φ p.2) ^ 2)
            (unitIntervalMeasure.prod unitIntervalMeasure) := by
        have h2 : MeasureTheory.Integrable (fun p : ℝ × ℝ ↦ (φ p.2) ^ 2)
            (unitIntervalMeasure.prod unitIntervalMeasure) :=
          hφ_sq_int.comp_snd unitIntervalMeasure
        refine h2.bdd_mul (c := 1) hKε_cont.aestronglyMeasurable
          (Filter.Eventually.of_forall fun p ↦ ?_)
        rw [Real.norm_of_nonneg (hKε_nonneg p.1 p.2)]
        exact hKε_le_one p.1 p.2
      have houter_le :
          (∫ x, (∫ y, Kε x y * φ y ∂unitIntervalMeasure) * φ x ∂unitIntervalMeasure) ≤
            (1 / 2 : ℝ) * (∫ x, (φ x) ^ 2 * ∫ y, Kε x y ∂unitIntervalMeasure ∂unitIntervalMeasure) +
              (1 / 2 : ℝ) *
                (∫ x, ∫ y, Kε x y * (φ y) ^ 2 ∂unitIntervalMeasure ∂unitIntervalMeasure) := by
        have hpt_x : ∀ x : ℝ,
            (∫ y, Kε x y * φ y ∂unitIntervalMeasure) * φ x ≤
              (1 / 2 : ℝ) * ((φ x) ^ 2 * ∫ y, Kε x y ∂unitIntervalMeasure) +
                (1 / 2 : ℝ) * (∫ y, Kε x y * (φ y) ^ 2 ∂unitIntervalMeasure) := by
          intro x
          have hK_x_int : MeasureTheory.Integrable (fun y ↦ Kε x y) unitIntervalMeasure :=
            (MeasureTheory.integrable_const (1 : ℝ)).mono'
              (hKε_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
              (Filter.Eventually.of_forall fun y ↦ by
                change ‖Kε x y‖ ≤ 1
                rw [Real.norm_of_nonneg (hKε_nonneg x y)]
                exact hKε_le_one x y)
          have h1_int : MeasureTheory.Integrable (fun y ↦ Kε x y * φ y * φ x)
              unitIntervalMeasure :=
            (integrable_kernel_mul_lp Kε hKε_cont hKε_nonneg hKε_le_one φ x).mul_const (φ x)
          have h2_int : MeasureTheory.Integrable (fun y ↦ (1 / 2 : ℝ) * (Kε x y * (φ x) ^ 2))
              unitIntervalMeasure :=
            (hK_x_int.mul_const ((φ x) ^ 2)).const_mul (1 / 2)
          have h3_int : MeasureTheory.Integrable (fun y ↦ (1 / 2 : ℝ) * (Kε x y * (φ y) ^ 2))
              unitIntervalMeasure :=
            (hφ_sq_int.bdd_mul (c := 1)
              (hKε_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
              (Filter.Eventually.of_forall fun y ↦ by
                change ‖Kε x y‖ ≤ 1
                rw [Real.norm_of_nonneg (hKε_nonneg x y)]
                exact hKε_le_one x y)).const_mul (1 / 2)
          calc (∫ y, Kε x y * φ y ∂unitIntervalMeasure) * φ x
              = ∫ y, Kε x y * φ y * φ x ∂unitIntervalMeasure :=
                (MeasureTheory.integral_mul_const _ _).symm
            _ ≤ ∫ y, ((1 / 2 : ℝ) * (Kε x y * (φ x) ^ 2) +
                  (1 / 2 : ℝ) * (Kε x y * (φ y) ^ 2)) ∂unitIntervalMeasure := by
                refine MeasureTheory.integral_mono h1_int (h2_int.add h3_int) fun y ↦ ?_
                have hsq : 0 ≤ Kε x y * (φ x - φ y) ^ 2 :=
                  mul_nonneg (hKε_nonneg x y) (sq_nonneg _)
                dsimp only
                nlinarith
            _ = (∫ y, (1 / 2 : ℝ) * (Kε x y * (φ x) ^ 2) ∂unitIntervalMeasure) +
                  (∫ y, (1 / 2 : ℝ) * (Kε x y * (φ y) ^ 2) ∂unitIntervalMeasure) :=
                MeasureTheory.integral_add h2_int h3_int
            _ = (1 / 2 : ℝ) * ((φ x) ^ 2 * ∫ y, Kε x y ∂unitIntervalMeasure) +
                  (1 / 2 : ℝ) * (∫ y, Kε x y * (φ y) ^ 2 ∂unitIntervalMeasure) := by
                rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
                  MeasureTheory.integral_mul_const, mul_comm (∫ y, Kε x y ∂unitIntervalMeasure)]
        have hLHS_int : MeasureTheory.Integrable
            (fun x ↦ (∫ y, Kε x y * φ y ∂unitIntervalMeasure) * φ x) unitIntervalMeasure := by
          have hae_L : (fun x ↦ (Tε φ) x * φ x) =ᵐ[unitIntervalMeasure]
              fun x ↦ (∫ y, Kε x y * φ y ∂unitIntervalMeasure) * φ x :=
            hae_T.mono fun x hx ↦ by simp [Tε, hx]
          exact ((MeasureTheory.Lp.memLp (Tε φ)).integrable_mul
            (MeasureTheory.Lp.memLp φ)).congr hae_L
        have hR1_int : MeasureTheory.Integrable
            (fun x ↦ (1 / 2 : ℝ) * ((φ x) ^ 2 * ∫ y, Kε x y ∂unitIntervalMeasure))
            unitIntervalMeasure := by
          have hrow_cont : Continuous (fun x : ℝ ↦ ∫ y, Kε x y ∂unitIntervalMeasure) := by
            have hfn : (fun x : ℝ ↦ ∫ y, Kε x y ∂unitIntervalMeasure) =
                fun x ↦ ∫ y in (0 : ℝ)..1, Kε x y := by
              ext x
              change ∫ y in Set.Icc (0 : ℝ) 1, Kε x y = _
              exact setIntegral_Icc_eq_intervalIntegral _
            rw [hfn]
            exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
              hKε_cont 0 1
          have hrow_bdd : ∀ x : ℝ, ‖∫ y, Kε x y ∂unitIntervalMeasure‖ ≤ 1 := by
            intro x
            rw [Real.norm_of_nonneg (MeasureTheory.integral_nonneg fun y ↦ hKε_nonneg x y)]
            calc ∫ y, Kε x y ∂unitIntervalMeasure
                ≤ ∫ _ : ℝ, (1 : ℝ) ∂unitIntervalMeasure :=
                  MeasureTheory.integral_mono
                    ((MeasureTheory.integrable_const (1 : ℝ)).mono'
                      (hKε_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
                      (Filter.Eventually.of_forall fun y ↦ by
                        change ‖Kε x y‖ ≤ 1
                        rw [Real.norm_of_nonneg (hKε_nonneg x y)]
                        exact hKε_le_one x y))
                    (MeasureTheory.integrable_const 1)
                    (fun y ↦ hKε_le_one x y)
              _ = 1 := by simp [unitIntervalMeasure_real_univ]
          exact (hφ_sq_int.mul_bdd (c := 1) hrow_cont.aestronglyMeasurable
            (Filter.Eventually.of_forall hrow_bdd)).const_mul (1 / 2)
        have hR2_int : MeasureTheory.Integrable
            (fun x ↦ (1 / 2 : ℝ) * ∫ y, Kε x y * (φ y) ^ 2 ∂unitIntervalMeasure)
            unitIntervalMeasure :=
          hprod_right_int.integral_prod_left.const_mul (1 / 2)
        have hmono_out := MeasureTheory.integral_mono hLHS_int (hR1_int.add hR2_int) hpt_x
        simp only [Pi.add_apply] at hmono_out
        rw [MeasureTheory.integral_add hR1_int hR2_int, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_const_mul] at hmono_out
        exact hmono_out
      have hterm_bound :
          (∫ x, (φ x) ^ 2 * ∫ y, Kε x y ∂unitIntervalMeasure ∂unitIntervalMeasure) ≤
            lam₀ * ‖φ‖ ^ 2 := by
        have hae_row :
            (fun x ↦ (φ x) ^ 2 * ∫ y, Kε x y ∂unitIntervalMeasure) ≤ᵐ[unitIntervalMeasure]
              fun x ↦ lam₀ * (φ x) ^ 2 := by
          unfold unitIntervalMeasure
          rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Icc]
          refine Filter.Eventually.of_forall fun x hx ↦ ?_
          have hr : (∫ y, Kε x y ∂unitIntervalMeasure) ≤ lam₀ := by
            have hconv : (∫ y, Kε x y ∂unitIntervalMeasure) = ∫ y in (0 : ℝ)..1, Kε x y := by
              change ∫ y in Set.Icc (0 : ℝ) 1, Kε x y = _
              exact setIntegral_Icc_eq_intervalIntegral _
            rw [hconv]
            exact hrow_bound x hx
          change (φ x) ^ 2 * (∫ y, Kε x y ∂unitIntervalMeasure) ≤ lam₀ * (φ x) ^ 2
          nlinarith [sq_nonneg (φ x)]
        have hR1_int' : MeasureTheory.Integrable
            (fun x ↦ (φ x) ^ 2 * ∫ y, Kε x y ∂unitIntervalMeasure) unitIntervalMeasure := by
          have hrow_cont : Continuous (fun x : ℝ ↦ ∫ y, Kε x y ∂unitIntervalMeasure) := by
            have hfn : (fun x : ℝ ↦ ∫ y, Kε x y ∂unitIntervalMeasure) =
                fun x ↦ ∫ y in (0 : ℝ)..1, Kε x y := by
              ext x
              change ∫ y in Set.Icc (0 : ℝ) 1, Kε x y = _
              exact setIntegral_Icc_eq_intervalIntegral _
            rw [hfn]
            exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
              hKε_cont 0 1
          exact hφ_sq_int.mul_bdd (c := 1) hrow_cont.aestronglyMeasurable
            (Filter.Eventually.of_forall fun x ↦ by
              rw [Real.norm_of_nonneg (MeasureTheory.integral_nonneg fun y ↦ hKε_nonneg x y)]
              calc ∫ y, Kε x y ∂unitIntervalMeasure
                  ≤ ∫ _ : ℝ, (1 : ℝ) ∂unitIntervalMeasure :=
                    MeasureTheory.integral_mono
                      ((MeasureTheory.integrable_const (1 : ℝ)).mono'
                        (hKε_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
                        (Filter.Eventually.of_forall fun y ↦ by
                          change ‖Kε x y‖ ≤ 1
                          rw [Real.norm_of_nonneg (hKε_nonneg x y)]
                          exact hKε_le_one x y))
                      (MeasureTheory.integrable_const 1)
                      (fun y ↦ hKε_le_one x y)
                _ = 1 := by simp [unitIntervalMeasure_real_univ])
        have hle := MeasureTheory.integral_mono_ae hR1_int' (hφ_sq_int.const_mul lam₀) hae_row
        rw [MeasureTheory.integral_const_mul] at hle
        have hφ_norm_sq : (∫ x, (φ x) ^ 2 ∂unitIntervalMeasure) = ‖φ‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          simp [sq]
        rwa [hφ_norm_sq] at hle
      have hswap :
          (∫ x, ∫ y, Kε x y * (φ y) ^ 2 ∂unitIntervalMeasure ∂unitIntervalMeasure) =
            ∫ y, (φ y) ^ 2 * ∫ x, Kε y x ∂unitIntervalMeasure ∂unitIntervalMeasure := by
        rw [MeasureTheory.integral_integral_swap hprod_right_int]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only
        have hcongr : (∫ x, Kε x y * (φ y) ^ 2 ∂unitIntervalMeasure) =
            ∫ x, (φ y) ^ 2 * Kε y x ∂unitIntervalMeasure :=
          MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
            dsimp only
            rw [hKε_symm x y]
            ring)
        rw [hcongr, MeasureTheory.integral_const_mul]
      rw [hswap] at houter_le
      linarith
    refine ⟨hquad, fun lam φ hφ_ne heig ↦ ?_⟩
    have hnorm_pos : 0 < ‖φ‖ ^ 2 := pow_pos (norm_pos_iff.mpr hφ_ne) 2
    have hlam_eq : lam * ‖φ‖ ^ 2 = ⟪Tε φ, φ⟫_ℝ := by
      rw [heig, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    have hle := hquad φ
    rw [← hlam_eq] at hle
    exact (mul_le_mul_iff_left₀ hnorm_pos).mp hle

/-- Direct propositional refutation of Proposition 2 (`main.tex:390-424`): for the smooth,
strictly positive definite, radially decreasing
Gaussian kernel $K(z, z') = \exp(-\|z - z'\|^2)$, the baseline operator satisfies
$\langle \mathcal{T}_K \mathbf{1}, \mathbf{1}\rangle_{L^2([0,1])} >
\frac{1}{3}\|\mathbf{1}\|_{L^2([0,1])}^2$, yet it is **false** that for any center
$x_c \in \mathbb{R}^1$ there exists $\varepsilon_0 > 0$ such that for all
$\varepsilon \in (0, \varepsilon_0)$, the $L^2([0, 1])$ integral operator
$\mathcal{T}_{K_\varepsilon}$ maintains the Rayleigh-quotient spectral lower bound
$\frac{1}{3}\|\varphi\|_{L^2([0,1])}^2 \le \langle \mathcal{T}_{K_\varepsilon} \varphi,
\varphi\rangle_{L^2([0,1])}$ for all nonzero $\varphi \in L^2([0, 1])$. -/
theorem prop2_adaptive_eig_counterexample (x_c : EuclideanSpace ℝ (Fin 1)) :
    ¬ ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀,
      let Kε : ℝ → ℝ → ℝ := fun x y ↦
        Real.exp (-‖inverseScaleFeatureMap x_c ε (WithLp.toLp 2 ![x]) -
          inverseScaleFeatureMap x_c ε (WithLp.toLp 2 ![y])‖ ^ 2)
      ∀ (hKε_cont : Continuous (fun p : ℝ × ℝ ↦ Kε p.1 p.2))
        (hKε_nonneg : ∀ x y : ℝ, 0 ≤ Kε x y)
        (hKε_le_one : ∀ x y : ℝ, Kε x y ≤ 1)
        (φ : MeasureTheory.Lp ℝ 2 unitIntervalMeasure),
        φ ≠ 0 →
        (1 / 3 : ℝ) * ‖φ‖ ^ 2 ≤
          ⟪unitIntervalKernelOp Kε hKε_cont hKε_nonneg hKε_le_one φ, φ⟫_ℝ := by
  rintro ⟨ε₀, hε₀_pos, hε₀⟩
  have hcol := prop2_gaussian_kernel_l2_operator_collapse x_c
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := hcol.2 (1 / 6) (by norm_num)
  let ε : ℝ := min ε₀ ε₁ / 2
  have hε_pos : 0 < ε := by positivity
  have hε_lt₀ : ε < ε₀ := by
    have : min ε₀ ε₁ ≤ ε₀ := min_le_left _ _
    dsimp only [ε]
    linarith
  have hε_lt₁ : ε < ε₁ := by
    have : min ε₀ ε₁ ≤ ε₁ := min_le_right _ _
    dsimp only [ε]
    linarith
  let Kε : ℝ → ℝ → ℝ := fun x y ↦
    Real.exp (-‖inverseScaleFeatureMap x_c ε (WithLp.toLp 2 ![x]) -
      inverseScaleFeatureMap x_c ε (WithLp.toLp 2 ![y])‖ ^ 2)
  have hKε_cont : Continuous (fun p : ℝ × ℝ ↦ Kε p.1 p.2) := by
    have hfn : (fun p : ℝ × ℝ ↦ Kε p.1 p.2) =
        fun p ↦ Real.exp (-((1 + ε⁻¹ ^ 2) * (p.1 - p.2) ^ 2)) := by
      ext p
      dsimp only [Kε]
      rw [inverseScaleFeatureMap_norm_sq_sub, EuclideanSpace.real_norm_sq_eq]
      simp
    rw [hfn]; fun_prop
  have hKε_nonneg : ∀ x y : ℝ, 0 ≤ Kε x y := fun _ _ ↦ (Real.exp_pos _).le
  have hKε_le_one : ∀ x y : ℝ, Kε x y ≤ 1 := fun x y ↦ by
    let vx : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![x]
    let vy : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![y]
    exact Real.exp_le_one_iff.mpr
      (by nlinarith [sq_nonneg ‖inverseScaleFeatureMap x_c ε vx -
        inverseScaleFeatureMap x_c ε vy‖])
  let oneL2 : MeasureTheory.Lp ℝ 2 unitIntervalMeasure :=
    (MeasureTheory.memLp_const (p := 2) (μ := unitIntervalMeasure) (1 : ℝ)).toLp
      (fun _ : ℝ ↦ (1 : ℝ))
  have h1_norm : ‖oneL2‖ ^ 2 = 1 := by
    rw [MeasureTheory.MemLp.norm_toLp_sq]
    simp [unitIntervalMeasure_real_univ]
  have h1_ne : oneL2 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at h1_norm
    norm_num at h1_norm
  have hlow := hε₀ ε ⟨hε_pos, hε_lt₀⟩ hKε_cont hKε_nonneg hKε_le_one oneL2 h1_ne
  have hhigh := (hε₁ ε ⟨hε_pos, hε_lt₁⟩).1 oneL2
  rw [h1_norm] at hlow hhigh
  linarith

end L2UnitIntervalCollapse

/-! ### Joint Non-Vacuity Witnesses for Proposition 1 Flow and Finite-Sample Proposition 2 -/

section FlowAndRadialWitnesses

private noncomputable def twoPointProbMeasure : MeasureTheory.Measure (Fin 2) :=
  ((1 / 2 : ℝ≥0∞)) • MeasureTheory.Measure.count

private noncomputable def orthoFeatureMap2 : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![Real.sqrt 2, 0], WithLp.toLp 2 ![0, Real.sqrt 2]]

private lemma ae_apply_of_singleton_ne_zero {α β : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {f g : α → β} (hae : f =ᵐ[μ] g)
    (x : α) (hx : μ {x} ≠ 0) : f x = g x := by
  by_contra hne
  have hsub : ({x} : Set α) ⊆ {y | f y ≠ g y} := fun y hy ↦ by
    rw [Set.mem_singleton_iff] at hy
    rwa [hy]
  exact hx (le_antisymm ((MeasureTheory.measure_mono hsub).trans_eq (MeasureTheory.ae_iff.mp hae))
    (bot_le : 0 ≤ μ {x}))

/-- Joint non-vacuity witness for Proposition 1 (`ntk_lp_gradient_flow_convergence`):
on the two-point uniform probability space `Fin 2` with orthogonal feature map
$g : \mathrm{Fin}\ 2 \to \mathbb{R}^2$, learning rate $\eta = 1$, spectral gap $\lambda = 1 > 0$,
and explicit gradient-flow parameter trajectory
$\theta(t) = (1 - e^{-t})\bigl(\tfrac{1}{\sqrt{2}}, \tfrac{1}{\sqrt{2}}\bigr)$,
all hypotheses of `ntk_lp_gradient_flow_convergence` hold with nonzero initial error
$\|e_0\|_{L^2(\mu)}^2 = 1$ and strictly decreasing error $\|e_t\|_{L^2(\mu)}^2 <
\|e_0\|_{L^2(\mu)}^2$
for $t = 1$. -/
theorem exists_nontrivial_ntk_lp_gradient_flow :
    ∃ (μ : MeasureTheory.Measure (Fin 2)) (g : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (hg : MeasureTheory.MemLp g 2 μ) (h₀ f : Fin 2 → ℝ)
      (hh₀ : MeasureTheory.MemLp h₀ 2 μ) (hf : MeasureTheory.MemLp f 2 μ)
      (θ₀ : EuclideanSpace ℝ (Fin 2)) (θ : ℝ → EuclideanSpace ℝ (Fin 2))
      (η lam : ℝ),
      0 < η ∧ 0 < lam ∧
      (∀ v : MeasureTheory.Lp ℝ 2 μ, lam * ‖v‖ ^ 2 ≤ ⟪ntkIntegralOp hg v, v⟫_ℝ) ∧
      (∀ t : ℝ, 0 ≤ t →
        HasDerivAt θ ((-η) • gradient (ntkLinearizedLoss μ g h₀ f θ₀) (θ t)) t) ∧
      let e := fun s ↦ ntkLinearizedErrorLp hg hh₀ hf θ₀ (θ s)
      e 0 ≠ 0 ∧
      ‖e 1‖ ^ 2 ≤ Real.exp (-2 * η * lam * 1) * ‖e 0‖ ^ 2 ∧
      ‖e 1‖ ^ 2 < ‖e 0‖ ^ 2 := by
  let μ := twoPointProbMeasure
  have hfin : MeasureTheory.IsFiniteMeasure μ := ⟨by
    simp only [μ, twoPointProbMeasure, smul_apply,
      MeasureTheory.Measure.count_univ, smul_eq_mul]
    exact ENNReal.mul_lt_top (by norm_num) (by norm_num)⟩
  let _ := hfin
  let g := orthoFeatureMap2
  have hg : MeasureTheory.MemLp g 2 μ := MeasureTheory.MemLp.of_discrete
  let h₀ : Fin 2 → ℝ := fun _ ↦ 0
  let f : Fin 2 → ℝ := fun _ ↦ 1
  have hh₀ : MeasureTheory.MemLp h₀ 2 μ := MeasureTheory.MemLp.of_discrete
  have hf : MeasureTheory.MemLp f 2 μ := MeasureTheory.MemLp.of_discrete
  let θ₀ : EuclideanSpace ℝ (Fin 2) := 0
  let u_star : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
  let θ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (1 - Real.exp (-t)) • u_star
  have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hintegral_fin2 : ∀ ψ : Fin 2 → ℝ,
      (∫ x, ψ x ∂μ) = (1 / 2 : ℝ) * (ψ 0 + ψ 1) := by
    intro ψ
    simp only [μ, twoPointProbMeasure, MeasureTheory.integral_smul_measure,
      MeasureTheory.integral_count, Fin.sum_univ_two, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat, smul_eq_mul]
  have hintegral_fin2_vec : ∀ ψ : Fin 2 → EuclideanSpace ℝ (Fin 2),
      (∫ x, ψ x ∂μ) = (1 / 2 : ℝ) • (ψ 0 + ψ 1) := by
    intro ψ
    simp only [μ, twoPointProbMeasure, MeasureTheory.integral_smul_measure,
      MeasureTheory.integral_count, Fin.sum_univ_two, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat]
  have hnorm_sq_lp : ∀ v : MeasureTheory.Lp ℝ 2 μ,
      ‖v‖ ^ 2 = (1 / 2 : ℝ) * ((v 0) ^ 2 + (v 1) ^ 2) := by
    intro v
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def, hintegral_fin2]
    simp [sq]
  have hadj_coords : ∀ v : MeasureTheory.Lp ℝ 2 μ,
      (ContinuousLinearMap.adjoint (ntkFeatureOp hg) v).ofLp 0 =
        (Real.sqrt 2 / 2) * v 0 ∧
      (ContinuousLinearMap.adjoint (ntkFeatureOp hg) v).ofLp 1 =
        (Real.sqrt 2 / 2) * v 1 := by
    intro v
    rw [ntkFeatureOp_adjoint_apply hg v, hintegral_fin2_vec]
    simp only [g, orthoFeatureMap2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    constructor <;> ring
  have hspec : ∀ v : MeasureTheory.Lp ℝ 2 μ, 1 * ‖v‖ ^ 2 ≤ ⟪ntkIntegralOp hg v, v⟫_ℝ := by
    intro v
    rw [one_mul, ntkIntegralOp_inner_eq_norm_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      (hadj_coords v).1, (hadj_coords v).2, hnorm_sq_lp v]
    refine le_of_eq ?_
    calc (1 / 2 : ℝ) * ((v 0) ^ 2 + (v 1) ^ 2)
        = ((Real.sqrt 2 ^ 2) / 4) * ((v 0) ^ 2 + (v 1) ^ 2) := by rw [hsqrt2_sq]; ring
      _ = ((Real.sqrt 2 / 2) * v 0) ^ 2 + ((Real.sqrt 2 / 2) * v 1) ^ 2 := by ring
  have hgrad_formula : ∀ t : ℝ,
      gradient (ntkLinearizedLoss μ g h₀ f θ₀) (θ t) = (-Real.exp (-t)) • u_star := by
    intro t
    rw [gradient_ntkLinearizedLoss hg hh₀ hf θ₀ (θ t), hintegral_fin2_vec]
    ext i
    fin_cases i
    · simp only [h₀, f, θ₀, θ, u_star, g, orthoFeatureMap2, sub_zero, Fin.zero_eta, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        PiLp.inner_apply, Fin.sum_univ_two, PiLp.smul_apply,
        PiLp.add_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul]
      have h1 : (1 - Real.exp (-t)) * (1 / Real.sqrt 2) * Real.sqrt 2 = 1 - Real.exp (-t) := by
        field_simp [hsqrt2]
      calc (1 / 2 : ℝ) *
            ((0 + ((1 - Real.exp (-t)) * (1 / Real.sqrt 2) * Real.sqrt 2 +
              (1 - Real.exp (-t)) * (1 / Real.sqrt 2) * 0) - 1) * Real.sqrt 2 +
              (0 + ((1 - Real.exp (-t)) * (1 / Real.sqrt 2) * 0 +
              (1 - Real.exp (-t)) * (1 / Real.sqrt 2) * Real.sqrt 2) - 1) * 0)
          = (1 / 2 : ℝ) *
              (((1 - Real.exp (-t)) * (1 / Real.sqrt 2) * Real.sqrt 2 - 1) * Real.sqrt 2) := by
            ring
        _ = (1 / 2 : ℝ) * (((1 - Real.exp (-t)) - 1) * Real.sqrt 2) := by rw [h1]
        _ = -(Real.exp (-t) * (Real.sqrt 2 / 2)) := by ring
        _ = -Real.exp (-t) * (1 / Real.sqrt 2) := by
            have h2 : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
              field_simp [hsqrt2]; exact hsqrt2_sq
            rw [h2]; ring
    · simp only [h₀, f, θ₀, θ, u_star, g, orthoFeatureMap2, sub_zero, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        PiLp.inner_apply, Fin.sum_univ_two, PiLp.smul_apply,
        PiLp.add_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul]
      have h1 : (1 - Real.exp (-t)) * (1 / Real.sqrt 2) * Real.sqrt 2 = 1 - Real.exp (-t) := by
        field_simp [hsqrt2]
      calc (1 / 2 : ℝ) *
            ((0 + ((1 - Real.exp (-t)) * (1 / Real.sqrt 2) * Real.sqrt 2 +
              (1 - Real.exp (-t)) * (1 / Real.sqrt 2) * 0) - 1) * 0 +
              (0 + ((1 - Real.exp (-t)) * (1 / Real.sqrt 2) * 0 +
              (1 - Real.exp (-t)) * (1 / Real.sqrt 2) * Real.sqrt 2) - 1) * Real.sqrt 2)
          = (1 / 2 : ℝ) *
              (((1 - Real.exp (-t)) * (1 / Real.sqrt 2) * Real.sqrt 2 - 1) * Real.sqrt 2) := by
            ring
        _ = (1 / 2 : ℝ) * (((1 - Real.exp (-t)) - 1) * Real.sqrt 2) := by rw [h1]
        _ = -(Real.exp (-t) * (Real.sqrt 2 / 2)) := by ring
        _ = -Real.exp (-t) * (1 / Real.sqrt 2) := by
            have h2 : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
              field_simp [hsqrt2]; exact hsqrt2_sq
            rw [h2]; ring
  have hθ_flow : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt θ ((-1 : ℝ) • gradient (ntkLinearizedLoss μ g h₀ f θ₀) (θ t)) t := by
    intro t _
    rw [hgrad_formula t]
    simp only [neg_smul, smul_neg, neg_neg, one_smul]
    have hexp : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-t)) t := by
      have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      have hsub := (hasDerivAt_const t (1 : ℝ)).sub hd
      convert hsub using 1
      ring
    exact hexp.smul_const u_star
  refine ⟨μ, g, hg, h₀, f, hh₀, hf, θ₀, θ, 1, 1, zero_lt_one, zero_lt_one, hspec, hθ_flow, ?_⟩
  dsimp only
  have hconv := ntk_lp_gradient_flow_convergence hg hh₀ hf θ₀ θ zero_lt_one.le hspec hθ_flow
    (zero_le_one : (0 : ℝ) ≤ 1)
  have he0_norm : ‖ntkLinearizedErrorLp hg hh₀ hf θ₀ (θ 0)‖ ^ 2 = 1 := by
    rw [hnorm_sq_lp]
    have hae0 := ntkLinearizedErrorLp_coeFn hg hh₀ hf θ₀ (θ 0)
    have hμ_sing : ∀ x : Fin 2, μ {x} ≠ 0 := fun x ↦ by
      simp [μ, twoPointProbMeasure]
    have h0 : (ntkLinearizedErrorLp hg hh₀ hf θ₀ (θ 0) : Fin 2 → ℝ) 0 = -1 := by
      rw [ae_apply_of_singleton_ne_zero hae0 0 (hμ_sing 0)]
      simp [h₀, f, θ, θ₀]
    have h1 : (ntkLinearizedErrorLp hg hh₀ hf θ₀ (θ 0) : Fin 2 → ℝ) 1 = -1 := by
      rw [ae_apply_of_singleton_ne_zero hae0 1 (hμ_sing 1)]
      simp [h₀, f, θ, θ₀]
    rw [h0, h1]
    norm_num
  have he0_ne : ntkLinearizedErrorLp hg hh₀ hf θ₀ (θ 0) ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at he0_norm
    norm_num at he0_norm
  refine ⟨he0_ne, hconv.2.2, ?_⟩
  have hexp_lt : Real.exp (-2 * 1 * 1 * 1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hdec := hconv.2.2
  dsimp only at hdec
  rw [he0_norm, mul_one] at hdec
  linarith

/-- Joint non-vacuity witness for the finite-sample radial inverse-scale spectral theorem
(`empirical_radial_inverseScale_minEigenvalue_lt`): on two distinct points $x_0 = 0, x_1 = 1$ in
$\mathbb{R}^1$ with Gaussian kernel $\kappa(r) = e^{-r^2}$ and center $x_c = 0$, the baseline
NTK matrix $K_0$ is strictly positive definite ($0 < \lambda_{\min}(K_0)$) and there exists
$\varepsilon_0 > 0$ such that $\lambda_{\min}(K_0) < \lambda_{\min}(K_\varepsilon)$ for all
$\varepsilon \in (0, \varepsilon_0)$. -/
theorem exists_nontrivial_empirical_radial_inverseScale_improvement :
    let xs : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1]]
    let x_c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
    let κ : ℝ → ℝ := fun r ↦ Real.exp (-r ^ 2)
    0 < minEigenvaluePSD (Matrix.of fun i j ↦ κ ‖xs i - xs j‖) ∧
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀,
      minEigenvaluePSD (Matrix.of fun i j ↦ κ ‖xs i - xs j‖) <
        minEigenvaluePSD (Matrix.of fun i j ↦
          κ ‖inverseScaleFeatureMap x_c ε (xs i) - inverseScaleFeatureMap x_c ε (xs j)‖) := by
  dsimp only
  let xs : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1]]
  let x_c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
  let κ : ℝ → ℝ := fun r ↦ Real.exp (-r ^ 2)
  have hxs_inj : Function.Injective xs := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hij
      simp [xs] at h
    · exfalso
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hij
      simp [xs] at h
    · rfl
  have hκ_lim : Filter.Tendsto κ Filter.atTop (nhds 0) := by
    have hsq : Filter.Tendsto (fun r : ℝ ↦ -(r ^ 2)) Filter.atTop Filter.atBot := by
      have hmul : Filter.Tendsto (fun r : ℝ ↦ r * r) Filter.atTop Filter.atTop :=
        Filter.Tendsto.atTop_mul_atTop₀ Filter.tendsto_id Filter.tendsto_id
      have hpow2 : Filter.Tendsto (fun r : ℝ ↦ r ^ 2) Filter.atTop Filter.atTop := by
        simpa [sq] using hmul
      exact Filter.tendsto_neg_atTop_atBot.comp hpow2
    exact Real.tendsto_exp_atBot.comp hsq
  have hκ_off : κ ‖xs 0 - xs 1‖ ≠ 0 := (Real.exp_pos _).ne'
  have hlt := empirical_radial_inverseScale_minEigenvalue_lt xs hxs_inj x_c hκ_lim
    (by decide : (0 : Fin 2) ≠ 1) hκ_off
  refine ⟨?_, hlt⟩
  let K0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ κ ‖xs i - xs j‖
  have hK0_herm : K0.IsHermitian := by
    ext i j; simp [K0, norm_sub_rev]
  obtain ⟨v, hv1, hv_eig⟩ := exists_unit_eigenvector_minEigenvaluePSD hK0_herm
  rw [← hv_eig]
  have hquad : v ⬝ᵥ K0 *ᵥ v = (1 - Real.exp (-1)) * (v 0 ^ 2 + v 1 ^ 2) +
      Real.exp (-1) * (v 0 + v 1) ^ 2 := by
    have h01 : ‖xs 0 - xs 1‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [xs]
    have h10 : ‖xs 1 - xs 0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [xs]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, K0, Matrix.of_apply, κ,
      sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
      Real.exp_zero, h01, h10]
    ring
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_two, sq] using hv1
  have hexp_lt1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos _
  have hsq_nonneg : 0 ≤ (v 0 + v 1) ^ 2 := sq_nonneg _
  rw [hquad, hv_sq, mul_one]
  nlinarith

end FlowAndRadialWitnesses

end Papers.arxiv_2511_14925
