module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esten Nicolai Wøien, Markus Grasmair, "A
   PDE-based Method for Shape Registration", arXiv:2103.16537, https://arxiv.org/abs/2103.16537.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16537.Defs
public import Papers.arxiv_2103_16537.ValueFunctionPaths
public import Papers.arxiv_2103_16537.ValueFunctionProperties
public import Papers.arxiv_2103_16537.SchemeFrameworkCore
public import Papers.arxiv_2103_16537.SchemeFrameworkDu

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.DerivComp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousSubstitution.Basic

/-!
# Degenerate HJB Equations, Unbounded-Direction Counterexample, and Calder Equivalences

Formalisation of the first half of Section 3.2 (`The HJB equation`) of `arXiv:2103.16537` under
standard Lean axioms: degeneracy and non-uniqueness for `nonnegQuadrant`, admissibility and
non-compactness of hyperbolic and vertical direction sets, explicit refutation of `thm:hjb` when
only `IsAdmissibleDirectionSet` holds (Erratum 1), conic Hamiltonian sign equivalences, and
Calder Hamiltonians. Existence, comparison, and uniqueness are in `ViscosityHJB`.

## Main declarations

* `Papers.arxiv_2103_16537.hamiltonianEReal_nonnegQuadrant_cases`,
  `isHJBSubsolution_nonnegQuadrant_all`, `isHJBViscositySolution_two_smul_nonnegQuadrant`:
  degeneracy and non-uniqueness on `nonnegQuadrant`.
* `Papers.arxiv_2103_16537.hyperbolicDirectionSet`, `verticalDirectionSet`,
  `counterexample_thm_hjb_verticalDirectionSet`: unbounded admissible sets and Erratum 1 disproof.
* `Papers.arxiv_2103_16537.hamiltonianEReal_nonneg_iff_of_isCompactDirectionSet`,
  `hamiltonianEReal_hyperbolic_sign_equiv`, `calderSqrtH`, `calderSqH`,
  `calderSqrtH_sign_iff_calderSqH`: conic sign and Calder Hamiltonian equivalences.

## Source correspondence & formalization notes

* `chapters/value.tex`: Section 3.2 (lines 37–119), footnote 1.
* `Papers/arxiv_2103_16537/README.md#formalization-notes`: refutation and sharp repair of
  `\label{thm:hjb}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_16537

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal Gradient NNReal

private lemma am_gm_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * Real.sqrt (a * b) ≤ a + b := by
  nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b), Real.sq_sqrt ha, Real.sq_sqrt hb,
    Real.sqrt_mul ha b]

private lemma continuous_hamiltonianTerm (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x p : EuclideanSpace ℝ (Fin 2)) : Continuous (hamiltonianTerm f x p) := by
  rw [show hamiltonianTerm f x p = fun α ↦ -⟪p, α⟫_ℝ + f x * Real.sqrt (α 0 * α 1) from
    funext (hamiltonianTerm_def f x p)]
  exact ((continuous_const.inner continuous_id).neg).add (continuous_const.mul
    (Real.continuous_sqrt.comp ((continuous_apply_fin2 0).mul (continuous_apply_fin2 1))))

/-- Compactness attainment: on a compact direction set $A$, `hamiltonian A f x p` is attained at
some direction $\alpha \in A$. -/
theorem exists_max_hamiltonian {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x p : EuclideanSpace ℝ (Fin 2)) :
    ∃ α ∈ A, hamiltonian A f x p = hamiltonianTerm f x p α := by
  obtain ⟨α, hα, hmax⟩ := (isCompactDirectionSet_iff.mp hA).2.exists_isMaxOn
    hA.nonempty (continuous_hamiltonianTerm f x p).continuousOn
  refine ⟨α, hα, ?_⟩; rw [hamiltonian_def]
  exact le_antisymm (csSup_le (hA.nonempty.image _) (by rintro _ ⟨β, hβ, rfl⟩; exact hmax hβ))
    (le_csSup ⟨hamiltonianTerm f x p α, by rintro _ ⟨β, hβ, rfl⟩; exact hmax hβ⟩ ⟨α, hα, rfl⟩)

private lemma ray_sub_slope_tendsto {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x e : EuclideanSpace ℝ (Fin 2)} (hφ : ContDiffAt ℝ 1 φ x) :
    Tendsto (fun h : ℝ ↦ (φ x - φ (x - h • e)) / h) (𝓝[>] 0) (𝓝 ⟪∇ φ x, e⟫_ℝ) := by
  have hfderiv := hasGradientAt_iff_hasFDerivAt.mp (hφ.differentiableAt one_ne_zero).hasGradientAt
  have hline : HasDerivAt (fun h : ℝ ↦ x - h • e) (-e) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_sub x
  have hf0 : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (∇ φ x)) (x - (0 : ℝ) • e) := by
    simpa using hfderiv
  have hcomp : HasDerivAt (fun h : ℝ ↦ φ (x - h • e)) (-⟪∇ φ x, e⟫_ℝ) 0 := by
    have hc := hf0.comp_hasDerivAt 0 hline
    rw [InnerProductSpace.toDual_apply_apply, inner_neg_right] at hc; exact hc
  have hneg := ((hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left
    (nhdsGT_le_nhdsNE (0 : ℝ))).neg
  simp only [neg_neg] at hneg
  refine hneg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h _
  simp only [slope_def_field, sub_zero, zero_smul]; ring

private lemma tendsto_sub_smul (x e : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun h : ℝ ↦ x - h • e) (𝓝[>] 0) (𝓝 x) := by
  simpa using (tendsto_const_nhds (x := x)).sub
    (((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds).smul
      (tendsto_const_nhds (x := e)))

private lemma ray_sub_mem_hjbDomain {x e : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ hjbDomain) (he : e ∈ nonnegQuadrant) {h : ℝ} (hh0 : 0 ≤ h)
    (hh_lt : h < min (x 0 / (e 0 + 1)) (x 1 / (e 1 + 1))) :
    x - h • e ∈ hjbDomain := by
  have hx' := mem_hjbDomain_iff.mp hx; have he' := mem_nonnegQuadrant_iff.mp he
  have h0 := (lt_div_iff₀ (add_pos_of_nonneg_of_pos he'.1 zero_lt_one)).mp
    (hh_lt.trans_le (min_le_left _ _))
  have h1 := (lt_div_iff₀ (add_pos_of_nonneg_of_pos he'.2 zero_lt_one)).mp
    (hh_lt.trans_le (min_le_right _ _))
  rw [mem_hjbDomain_iff, PiLp.sub_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul]
  exact ⟨⟨by nlinarith, by linarith [mul_nonneg hh0 he'.1, hx'.1.2]⟩,
    ⟨by nlinarith, by linarith [mul_nonneg hh0 he'.2, hx'.2.2]⟩⟩

/-- Normalising a non-zero vector in $\mathbb{R}_{\ge 0}^2$ yields an element of the Euclidean
positive unit sphere `lpDirectionSphere 2 1`. -/
theorem unit_smul_mem_lpDirectionSphere {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ nonnegQuadrant) (hv0 : v ≠ 0) :
    ‖v‖⁻¹ • v ∈ lpDirectionSphere 2 1 := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hv' := mem_nonnegQuadrant_iff.mp hv
  rw [mem_lpDirectionSphere_iff, mem_nonnegQuadrant_iff]
  refine ⟨⟨by simp [mul_nonneg (inv_nonneg.mpr hv_pos.le) hv'.1],
    by simp [mul_nonneg (inv_nonneg.mpr hv_pos.le) hv'.2]⟩, ?_⟩
  have h2 : WithLp.toLp (2 : ℝ≥0∞) (WithLp.ofLp (‖v‖⁻¹ • v)) = ‖v‖⁻¹ • v := rfl
  rw [h2, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']

/-- Gradient of an affine inner-product function $z \mapsto \langle v, z \rangle + c$. -/
theorem gradient_inner_add_const (v : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ∇ (fun z ↦ ⟪v, z⟫_ℝ + c) x = v :=
  (hasGradientAt_iff_hasFDerivAt.mpr
    (((innerSL ℝ v).hasFDerivAt.add_const c).congr_fderiv
      (ContinuousLinearMap.ext fun y ↦ by simp [InnerProductSpace.toDual_apply_apply]))).gradient

/-! ### Section 1: Positive Homogeneity and Degenerate `nonnegQuadrant` Hamiltonian -/

/-- Positive homogeneity of `hamiltonianTerm` in the direction variable $\alpha$ for $t \ge 0$. -/
theorem hamiltonianTerm_smul (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x p α : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 ≤ t) :
    hamiltonianTerm f x p (t • α) = t * hamiltonianTerm f x p α := by
  simp only [hamiltonianTerm_def, real_inner_smul_right, PiLp.smul_apply, smul_eq_mul]
  rw [show (t * α 0) * (t * α 1) = t ^ 2 * (α 0 * α 1) by ring,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]; ring

/-- For the unrestricted quadrant $A = \mathbb{R}_{\ge 0}^2$, the Hamiltonian only takes the
values $0$ and $+\infty$. -/
theorem hamiltonianEReal_nonnegQuadrant_cases (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x p : EuclideanSpace ℝ (Fin 2)) :
    hamiltonianEReal nonnegQuadrant f x p = 0 ∨
      hamiltonianEReal nonnegQuadrant f x p = ⊤ := by
  have h0_le : (0 : EReal) ≤ hamiltonianEReal nonnegQuadrant f x p := by
    rw [hamiltonianEReal_def]
    exact le_iSup₂_of_le 0 (mem_nonnegQuadrant_iff.mpr ⟨le_rfl, le_rfl⟩)
      (by simp [hamiltonianTerm_def])
  by_cases hle : ∀ α ∈ nonnegQuadrant, hamiltonianTerm f x p α ≤ 0
  · refine Or.inl (le_antisymm ?_ h0_le); rw [hamiltonianEReal_def]
    exact iSup₂_le fun α hα ↦ EReal.coe_le_coe_iff.mpr (hle α hα)
  · right; push Not at hle; obtain ⟨α, hα, hα_pos⟩ := hle
    rw [EReal.eq_top_iff_forall_lt]; intro y
    set t : ℝ := max 0 ((y + 1) / hamiltonianTerm f x p α); have ht0 : 0 ≤ t := le_max_left 0 _
    have htα : t • α ∈ nonnegQuadrant := by
      rw [mem_nonnegQuadrant_iff] at hα ⊢; exact ⟨mul_nonneg ht0 hα.1, mul_nonneg ht0 hα.2⟩
    have hy_lt : y < hamiltonianTerm f x p (t • α) := by
      rw [hamiltonianTerm_smul f x p α ht0]
      have hdiv := ((div_mul_cancel₀ (y + 1) hα_pos.ne').symm).trans_le
        (mul_le_mul_of_nonneg_right (le_max_right 0 _) hα_pos.le)
      linarith
    rw [hamiltonianEReal_def]
    exact (EReal.coe_lt_coe_iff.mpr hy_lt).trans_le (le_iSup₂_of_le (t • α) htα le_rfl)

/-- Every function $w : \mathbb{R}^2 \to \mathbb{R}$ is trivially a viscosity subsolution for
$A = \mathbb{R}_{\ge 0}^2$. -/
theorem isHJBSubsolution_nonnegQuadrant_all (f w : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsHJBSubsolution nonnegQuadrant f w := by
  rw [isHJBSubsolution_iff]; intro x _ φ _ _; rw [hamiltonianEReal_def]
  exact le_iSup₂_of_le 0 (mem_nonnegQuadrant_iff.mpr ⟨le_rfl, le_rfl⟩)
    (by simp [hamiltonianTerm_def])

/-- Shared supersolution proof on any subset $A \subseteq \mathbb{R}_{\ge 0}^2$ for scalar
multiples $c \cdot u$ ($c \ge 1$) of the value function. -/
theorem isHJBSupersolution_of_subset_nonnegQuadrant {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : A ⊆ nonnegQuadrant) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) (hf_nonneg : ∀ z ∈ box01, 0 ≤ f z) {c : ℝ} (hc : 1 ≤ c) :
    IsHJBSupersolution A f (fun x ↦ c * valueFunction f x) := by
  rw [isHJBSupersolution_iff]; intro x hx φ hφ htouch
  rcases TauCeti.PDE.touchesFromBelowOn_iff.mp htouch with ⟨hx_hjb, hφ_eq, htouch_ev⟩
  have hx_box := hjbDomain_subset_box01 hx_hjb; have hx_dom := mem_hjbDomain_iff.mp hx_hjb
  rw [hamiltonianEReal_def]; refine iSup₂_le fun α hα ↦ EReal.coe_le_coe_iff.mpr ?_
  have hα_nn := mem_nonnegQuadrant_iff.mp (hA hα)
  rw [hamiltonianTerm_def]; suffices f x * Real.sqrt (α 0 * α 1) ≤ ⟪∇ φ x, α⟫_ℝ by linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set η : ℝ := ε / (Real.sqrt (α 0 * α 1) + 1); have hη : 0 < η := by positivity
  obtain ⟨r, hr, hball⟩ := Metric.continuousWithinAt_iff.mp (hf x hx_box) η hη
  set h_lim : ℝ := min (min (x 0 / (α 0 + 1)) (x 1 / (α 1 + 1))) (r / (‖α‖ + 1))
  have hh_lim : 0 < h_lim := lt_min (lt_min
    (div_pos hx_dom.1.1 (add_pos_of_nonneg_of_pos hα_nn.1 zero_lt_one))
    (div_pos hx_dom.2.1 (add_pos_of_nonneg_of_pos hα_nn.2 zero_lt_one)))
    (div_pos hr (by positivity))
  have h_mem : ∀ {h : ℝ}, 0 ≤ h → h < h_lim →
      x - h • α ∈ hjbDomain ∧ dist (x - h • α) x < r := fun {h} hh0 hhl ↦ by
    have h3 := (lt_div_iff₀ (by positivity : 0 < ‖α‖ + 1)).mp (hhl.trans_le (min_le_right _ _))
    refine ⟨ray_sub_mem_hjbDomain hx_hjb (hA hα) hh0 (hhl.trans_le (min_le_left _ _)), ?_⟩
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hh0]; nlinarith
  have htend_ray : Tendsto (fun h : ℝ ↦ x - h • α) (𝓝[>] 0) (𝓝[hjbDomain] x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_sub_smul x α)
      (by filter_upwards [eventually_mem_set.mpr (Ioo_mem_nhdsGT hh_lim)] with h hh
          exact (h_mem hh.1.le hh.2).1)
  have hle_ray : ∀ᶠ h in 𝓝[>] 0, (f x - η) * Real.sqrt (α 0 * α 1) ≤ (φ x - φ (x - h • α)) / h := by
    filter_upwards [htend_ray.eventually htouch_ev,
      eventually_mem_set.mpr (Ioo_mem_nhdsGT hh_lim)] with h htouch_h hh
    have hy_box := hjbDomain_subset_box01 (h_mem hh.1.le hh.2).1
    have hle_c : CoordLe (x - h • α) x := coordLe_iff.mpr
      ⟨sub_le_self _ (mul_nonneg hh.1.le hα_nn.1), sub_le_self _ (mul_nonneg hh.1.le hα_nn.2)⟩
    have hseg := valueFunction_ge_add_straightLine hf hx_box hy_box hle_c
    have hsqrt_eq : Real.sqrt ((x 0 - (x - h • α) 0) * (x 1 - (x - h • α) 1)) =
        h * Real.sqrt (α 0 * α 1) := by
      rw [show (x 0 - (x - h • α) 0) * (x 1 - (x - h • α) 1) = h ^ 2 * (α 0 * α 1) by
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring,
        Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hh.1.le]
    have hpt_eq : ∀ s : ℝ, (x - h • α) + s • (x - (x - h • α)) = x - ((1 - s) * h) • α := fun s ↦ by
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hmem_seg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        x - ((1 - s) * h) • α ∈ box01 ∧ dist (x - ((1 - s) * h) • α) x < r := fun s hs ↦
      let hm := h_mem (mul_nonneg (sub_nonneg.mpr hs.2) hh.1.le)
        ((mul_le_of_le_one_left hh.1.le (sub_le_self 1 hs.1)).trans_lt hh.2)
      ⟨hjbDomain_subset_box01 hm.1, hm.2⟩
    have hs_cont : ContinuousOn (fun s : ℝ ↦ f ((x - h • α) + s • (x - (x - h • α))) *
        (h * Real.sqrt (α 0 * α 1))) (uIcc 0 1) :=
      uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
        (hf.comp (by fun_prop : Continuous fun s : ℝ ↦ (x - h • α) +
          s • (x - (x - h • α))).continuousOn
          fun s hs ↦ hpt_eq s ▸ (hmem_seg s hs).1).mul continuousOn_const
    have hint_lb : (f x - η) * (h * Real.sqrt (α 0 * α 1)) ≤
        ∫ s in (0 : ℝ)..1, f ((x - h • α) + s • (x - (x - h • α))) *
          Real.sqrt ((x 0 - (x - h • α) 0) * (x 1 - (x - h • α) 1)) := by
      rw [hsqrt_eq, ← show ∫ _s in (0 : ℝ)..1, (f x - η) * (h * Real.sqrt (α 0 * α 1)) =
        (f x - η) * (h * Real.sqrt (α 0 * α 1)) by simp]
      refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        hs_cont.intervalIntegrable fun s hs ↦
          mul_le_mul_of_nonneg_right ?_ (mul_nonneg hh.1.le (Real.sqrt_nonneg _))
      have hclose := hball (hmem_seg s hs).1 (hmem_seg s hs).2
      rw [hpt_eq s]; rw [Real.dist_eq] at hclose; linarith [(abs_lt.mp hclose).1]
    have hmono_val := sub_nonneg.mpr (valueFunction_mono hf hf_nonneg hx_box hy_box hle_c)
    rw [le_div_iff₀ hh.1]; nlinarith [show ((f x - η) * Real.sqrt (α 0 * α 1)) * h =
      (f x - η) * (h * Real.sqrt (α 0 * α 1)) by ring]
  have hlim := ge_of_tendsto (ray_sub_slope_tendsto hφ) hle_ray
  have hη_mul : η * Real.sqrt (α 0 * α 1) ≤ ε :=
    (mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg (α 0 * α 1)]) hη.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  linarith

/-- Non-uniqueness for $A = \mathbb{R}_{\ge 0}^2$: both $u$ and $2u$ are viscosity solutions
whenever $f$ is continuous and non-negative on $[0, 1]^2$. -/
theorem isHJBViscositySolution_two_smul_nonnegQuadrant {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) (hf_nonneg : ∀ z ∈ box01, 0 ≤ f z) :
    IsHJBViscositySolution nonnegQuadrant f (valueFunction f) ∧
      IsHJBViscositySolution nonnegQuadrant f (fun x ↦ 2 * valueFunction f x) := by
  have hcont := continuousOn_valueFunction hf hf_nonneg
  have hsup1 : IsHJBSupersolution nonnegQuadrant f (valueFunction f) := by
    simpa [one_mul] using
      isHJBSupersolution_of_subset_nonnegQuadrant Subset.rfl hf hf_nonneg (c := 1) le_rfl
  exact ⟨isHJBViscositySolution_iff.mpr ⟨hcont, fun t ht ↦ valueFunction_vec2_zero_and_zero f ht,
      isHJBSubsolution_nonnegQuadrant_all f _, hsup1⟩,
    isHJBViscositySolution_iff.mpr ⟨continuousOn_const.mul hcont,
      fun t ht ↦ by simp [valueFunction_vec2_zero_and_zero f ht],
      isHJBSubsolution_nonnegQuadrant_all f _,
      isHJBSupersolution_of_subset_nonnegQuadrant Subset.rfl hf hf_nonneg (by norm_num)⟩⟩

/-- Explicit witness of distinct viscosity solutions ($u \ne 2u$) for $A = \mathbb{R}_{\ge 0}^2$
when $f \equiv 1$. -/
theorem exists_distinct_isHJBViscositySolution_nonnegQuadrant :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    ∃ u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsHJBViscositySolution nonnegQuadrant f u₁ ∧
        IsHJBViscositySolution nonnegQuadrant f u₂ ∧ ∃ x ∈ box01, u₁ x ≠ u₂ x := by
  intro f; have h := isHJBViscositySolution_two_smul_nonnegQuadrant continuousOn_const
    fun _ _ ↦ zero_le_one
  refine ⟨valueFunction f, fun x ↦ 2 * valueFunction f x, h.1, h.2, vec2 1 1,
    by simp [mem_box01_iff], ?_⟩
  have hpos : 0 < valueFunction f (vec2 1 1) := by
    simpa [valueFunction_zero] using valueFunction_strictMono_of_pos continuousOn_const
      (fun _ _ ↦ zero_le_one) (x := vec2 1 1) (y := 0) (by simp [mem_box01_iff])
      (by simp [mem_box01_iff]) (by simp [coordLt_iff]) (by simp)
  linarith

/-! ### Section 2: Unbounded Direction Sets and Erratum 1 Disproof (`thm:hjb`) -/

/-- Hyperbolic direction set $\{\alpha \in \mathbb{R}_{\ge 0}^2 \mid \alpha_1 \alpha_2 = c\}$. -/
def hyperbolicDirectionSet (c : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {α ∈ nonnegQuadrant | α 0 * α 1 = c}

/-- Definitional unfolding of `hyperbolicDirectionSet`. -/
theorem hyperbolicDirectionSet_def (c : ℝ) :
    hyperbolicDirectionSet c = {α ∈ nonnegQuadrant | α 0 * α 1 = c} := by rfl

@[simp]
theorem mem_hyperbolicDirectionSet_iff {c : ℝ} {α : EuclideanSpace ℝ (Fin 2)} :
    α ∈ hyperbolicDirectionSet c ↔ α ∈ nonnegQuadrant ∧ α 0 * α 1 = c := by rfl

/-- Vertical direction set $\{\alpha \in \mathbb{R}_{\ge 0}^2 \mid \alpha_1 = c\}$. -/
def verticalDirectionSet (c : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {α ∈ nonnegQuadrant | α 0 = c}

/-- Definitional unfolding of `verticalDirectionSet`. -/
theorem verticalDirectionSet_def (c : ℝ) :
    verticalDirectionSet c = {α ∈ nonnegQuadrant | α 0 = c} := by rfl

@[simp]
theorem mem_verticalDirectionSet_iff {c : ℝ} {α : EuclideanSpace ℝ (Fin 2)} :
    α ∈ verticalDirectionSet c ↔ α ∈ nonnegQuadrant ∧ α 0 = c := by rfl

private lemma isClosed_nonnegQuadrant : IsClosed nonnegQuadrant := by
  rw [nonnegQuadrant_def]
  exact (isClosed_le continuous_const (continuous_apply_fin2 0)).inter
    (isClosed_le continuous_const (continuous_apply_fin2 1))

private lemma tendsto_add_inv_vec2 (x e : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun n : ℕ ↦ x + (1 / ((n : ℝ) + 1)) • e) atTop (𝓝 x) := by
  simpa using (tendsto_const_nhds (x := x)).add
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul (tendsto_const_nhds (x := e)))

private lemma closedCone_eq_nonnegQuadrant_of {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hsub : A ⊆ nonnegQuadrant)
    (hseq : ∀ y ∈ nonnegQuadrant, ∃ seq : ℕ → EuclideanSpace ℝ (Fin 2),
      (∀ n, seq n ∈ coneSet A) ∧ Tendsto seq atTop (𝓝 y)) :
    closedCone A = nonnegQuadrant := by
  rw [closedCone_def]
  refine le_antisymm (closure_minimal ?_ isClosed_nonnegQuadrant) fun y hy ↦ ?_
  · rintro z hz; rcases mem_coneSet_iff.mp hz with ⟨t, α, ht, hα, rfl⟩
    have hnn := mem_nonnegQuadrant_iff.mp (hsub hα)
    exact mem_nonnegQuadrant_iff.mpr ⟨by simp [mul_nonneg ht hnn.1], by simp [mul_nonneg ht hnn.2]⟩
  · obtain ⟨seq, hmem, htend⟩ := hseq y hy
    exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall hmem)

/-- For every $c > 0$, `hyperbolicDirectionSet c` satisfies `IsAdmissibleDirectionSet`. -/
theorem isAdmissibleDirectionSet_hyperbolicDirectionSet {c : ℝ} (hc : 0 < c) :
    IsAdmissibleDirectionSet (hyperbolicDirectionSet c) := by
  rw [isAdmissibleDirectionSet_iff]
  refine ⟨fun _ h ↦ (mem_hyperbolicDirectionSet_iff.mp h).1, ?_, Real.sqrt (2 * c),
    Real.sqrt_pos.mpr (by positivity), fun α hα ↦ ?_⟩
  · refine closedCone_eq_nonnegQuadrant_of (fun _ h ↦ (mem_hyperbolicDirectionSet_iff.mp h).1)
      fun y hy ↦ ?_
    rw [mem_nonnegQuadrant_iff] at hy
    refine ⟨fun n : ℕ ↦ y + (1 / ((n : ℝ) + 1)) • vec2 1 1, fun n ↦ ?_,
      tendsto_add_inv_vec2 y (vec2 1 1)⟩
    set a : ℝ := y 0 + 1 / ((n : ℝ) + 1); set b : ℝ := y 1 + 1 / ((n : ℝ) + 1)
    have ha : 0 < a := add_pos_of_nonneg_of_pos hy.1 (by positivity)
    have hb : 0 < b := add_pos_of_nonneg_of_pos hy.2 (by positivity)
    set t : ℝ := Real.sqrt (a * b / c); have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    refine mem_coneSet_iff.mpr ⟨t, t⁻¹ • vec2 a b, ht.le, ?_, ?_⟩
    · rw [mem_hyperbolicDirectionSet_iff, mem_nonnegQuadrant_iff]
      refine ⟨⟨by simp [mul_nonneg (inv_nonneg.mpr ht.le) ha.le],
        by simp [mul_nonneg (inv_nonneg.mpr ht.le) hb.le]⟩, ?_⟩
      simp only [PiLp.smul_apply, vec2_zero_apply, vec2_one_apply, smul_eq_mul]
      rw [show (t⁻¹ * a) * (t⁻¹ * b) = a * b / t ^ 2 by ring, Real.sq_sqrt (by positivity)]
      field_simp [ha.ne', hb.ne', hc.ne']
    · have hy_eq : y + (1 / ((n : ℝ) + 1)) • vec2 1 1 = vec2 a b := by
        rw [← vec2_eta y, ← vec2_smul, ← vec2_add, mul_one]
      dsimp only; rw [hy_eq, ← smul_assoc, smul_eq_mul, mul_inv_cancel₀ ht.ne', one_smul]
  · rcases mem_hyperbolicDirectionSet_iff.mp hα with ⟨_, hmul⟩; rw [norm_eq_sqrt_fin2]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (α 0 - α 1)])

/-- For every $c > 0$, `hyperbolicDirectionSet c` is unbounded and hence not compact. -/
theorem not_isCompact_hyperbolicDirectionSet {c : ℝ} (hc : 0 < c) :
    ¬ IsCompact (hyperbolicDirectionSet c) := by
  intro hcomp; obtain ⟨R, _, hbd⟩ := hcomp.isBounded.exists_pos_norm_le
  have hα : vec2 (R + 1) (c / (R + 1)) ∈ hyperbolicDirectionSet c := by
    rw [mem_hyperbolicDirectionSet_iff, mem_nonnegQuadrant_iff]
    refine ⟨⟨by rw [vec2_zero_apply]; linarith, by rw [vec2_one_apply]; positivity⟩, ?_⟩
    rw [vec2_zero_apply, vec2_one_apply]; field_simp [show R + 1 ≠ 0 by linarith]
  have hnorm : R + 1 ≤ ‖vec2 (R + 1) (c / (R + 1))‖ := by
    simpa [abs_of_pos (by linarith : 0 < R + 1)] using
      abs_apply_le_norm_fin2 (vec2 (R + 1) (c / (R + 1))) 0
  linarith [hbd _ hα]

/-- For every $c > 0$, `verticalDirectionSet c` satisfies `IsAdmissibleDirectionSet`. -/
theorem isAdmissibleDirectionSet_verticalDirectionSet {c : ℝ} (hc : 0 < c) :
    IsAdmissibleDirectionSet (verticalDirectionSet c) := by
  rw [isAdmissibleDirectionSet_iff]
  refine ⟨fun _ h ↦ (mem_verticalDirectionSet_iff.mp h).1, ?_, c, hc, fun α hα ↦ ?_⟩
  · refine closedCone_eq_nonnegQuadrant_of (fun _ h ↦ (mem_verticalDirectionSet_iff.mp h).1)
      fun y hy ↦ ?_
    rw [mem_nonnegQuadrant_iff] at hy
    refine ⟨fun n : ℕ ↦ y + (1 / ((n : ℝ) + 1)) • vec2 1 0, fun n ↦ ?_,
      tendsto_add_inv_vec2 y (vec2 1 0)⟩
    set a : ℝ := y 0 + 1 / ((n : ℝ) + 1); set t : ℝ := a / c
    have ha : 0 < a := add_pos_of_nonneg_of_pos hy.1 (by positivity)
    refine mem_coneSet_iff.mpr ⟨t, vec2 c (c * y 1 / a), (div_pos ha hc).le, ?_, ?_⟩
    · rw [mem_verticalDirectionSet_iff, mem_nonnegQuadrant_iff]
      exact ⟨⟨by simp [hc.le], by simp [div_nonneg (mul_nonneg hc.le hy.2) ha.le]⟩, by simp⟩
    · rw [← vec2_smul, show t * c = a by dsimp [t]; field_simp [hc.ne'],
        show t * (c * y 1 / a) = y 1 by dsimp [t]; field_simp [hc.ne', ha.ne']]
      dsimp only
      conv_lhs => rw [← vec2_eta y, ← vec2_smul, ← vec2_add, mul_one, mul_zero, add_zero]
  · have := abs_apply_le_norm_fin2 α 0
    rwa [(mem_verticalDirectionSet_iff.mp hα).2, abs_of_pos hc] at this

/-- For every $c > 0$, `verticalDirectionSet c` is unbounded and hence not compact. -/
theorem not_isCompact_verticalDirectionSet {c : ℝ} (hc : 0 < c) :
    ¬ IsCompact (verticalDirectionSet c) := by
  intro hcomp; obtain ⟨R, _, hbd⟩ := hcomp.isBounded.exists_pos_norm_le
  have hα : vec2 c (R + 1) ∈ verticalDirectionSet c := by
    rw [mem_verticalDirectionSet_iff, mem_nonnegQuadrant_iff]
    exact ⟨⟨by simp [hc.le], by rw [vec2_one_apply]; linarith⟩, by simp⟩
  have hnorm : R + 1 ≤ ‖vec2 c (R + 1)‖ := by
    simpa [abs_of_pos (by linarith : 0 < R + 1)] using abs_apply_le_norm_fin2 (vec2 c (R + 1)) 1
  linarith [hbd _ hα]

private lemma hasDerivAt_neg_max_cube (y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ -(max 0 (1 / 2 - z)) ^ 3 / 3) ((max 0 (1 / 2 - y)) ^ 2) y := by
  rcases lt_trichotomy y (1 / 2) with hlt | rfl | hgt
  · have h1 : HasDerivAt (fun z : ℝ ↦ 1 / 2 - z) (0 - 1) y :=
      (hasDerivAt_const y (1 / 2 : ℝ)).sub (hasDerivAt_id y)
    have hpoly : HasDerivAt (fun z : ℝ ↦ -(1 / 2 - z) ^ 3 / 3) ((1 / 2 - y) ^ 2) y := by
      convert ((h1.pow 3).neg).div_const 3 using 1; ring
    rw [max_eq_right (sub_nonneg.mpr hlt.le)]
    exact hpoly.congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun z hz ↦ by
      dsimp only; rw [max_eq_right (sub_nonneg.mpr hz.le)])
  · rw [sub_self, max_self, zero_pow two_ne_zero, hasDerivAt_iff_tendsto,
      show -(max (0 : ℝ) (1 / 2 - 1 / 2)) ^ 3 / 3 = 0 by simp]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (by fun_prop : Continuous fun z : ℝ ↦ (z - 1 / 2) ^ 2 / 3).tendsto (1 / 2))
      (fun _ ↦ by positivity) fun z ↦ ?_
    simp only [sub_zero, smul_zero, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hcub : |max 0 (1 / 2 - z) ^ 3| ≤ |z - 1 / 2| ^ 3 := by
      rw [abs_of_nonneg (pow_nonneg (le_max_left 0 _) 3)]
      exact pow_le_pow_left₀ (le_max_left 0 _)
        (max_le (abs_nonneg _) (by rw [abs_sub_comm]; exact le_abs_self _)) 3
    by_cases hz : z = 1 / 2
    · subst hz; simp
    · have hpos : 0 < |z - 1 / 2| := abs_pos.mpr (sub_ne_zero.mpr hz)
      calc |z - 1 / 2|⁻¹ * (|max 0 (1 / 2 - z) ^ 3| / 3)
          ≤ |z - 1 / 2|⁻¹ * (|z - 1 / 2| ^ 3 / 3) := by gcongr
        _ = (z - 2⁻¹) ^ 2 / 3 := by
            rw [← one_div (2 : ℝ), ← sq_abs (z - 1 / 2)]; field_simp [hpos.ne']
  · rw [max_eq_left (sub_nonpos.mpr hgt.le), zero_pow two_ne_zero]
    exact (hasDerivAt_const y 0).congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hgt)
      fun z hz ↦ by dsimp only; rw [max_eq_left (sub_nonpos.mpr hz.le)]; simp)

/-- Refutation of the unbounded-direction HJB uniqueness claim when only
`IsAdmissibleDirectionSet` holds without compactness: for
$A = \{\alpha \in \mathbb{R}_{\ge 0}^2 \mid \alpha_1 = 1\}$ and $f(x) = \max(0, 1/2 - x_2)$,
`valueFunction f` is not a viscosity subsolution. -/
theorem counterexample_thm_hjb_verticalDirectionSet :
    let A := verticalDirectionSet 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ max 0 (1 / 2 - x 1)
    IsAdmissibleDirectionSet A ∧ ContinuousOn f box01 ∧ (∀ x ∈ box01, 0 ≤ f x) ∧
      ¬ IsHJBSubsolution A f (valueFunction f) ∧
      ¬ IsHJBViscositySolution A f (valueFunction f) := by
  intro A f
  have hf_cont : Continuous f :=
    continuous_const.max (continuous_const.sub (continuous_apply_fin2 1))
  have hf_nn : ∀ x ∈ box01, 0 ≤ f x := fun _ _ ↦ le_max_left 0 _
  have h_ub : ∀ x ∈ box01, valueFunction f x ≤ (x 0 + 1 / 2) / Real.sqrt 48 := by
    intro x hx; rw [valueFunction_def, timeValueFunction_def]
    refine csSup_le ((admissiblePathTo_nonempty ⟨zero_lt_one, le_rfl⟩ hx).image _) ?_
    rintro _ ⟨φ, hφ, rfl⟩; rcases isAdmissiblePathTo_iff.mp hφ with ⟨hac, hφ0, hφ1, hderiv⟩
    have hac0 := ac_coord_of_ac hac 0; have hac1 := ac_coord_of_ac hac 1
    have hf2_cont : Continuous fun y : ℝ ↦ (max 0 (1 / 2 - y)) ^ 2 := by fun_prop
    have hint1 : ∫ s in (0 : ℝ)..1, 12 * (f (φ s)) ^ 2 * deriv (fun τ ↦ φ τ 1) s ≤ 1 / 2 := by
      rw [show (fun s : ℝ ↦ 12 * (f (φ s)) ^ 2 * deriv (fun τ ↦ φ τ 1) s) =
          fun s ↦ 12 * (deriv (fun τ ↦ φ τ 1) s • (max 0 (1 / 2 - φ s 1)) ^ 2) from
          funext fun s ↦ by simp only [f, smul_eq_mul]; ring,
        intervalIntegral.integral_const_mul,
        hac1.integral_deriv_smul_comp_of_monotoneOn zero_le_one
          (unitInterval01_def ▸ hφ.monotoneOn_coord 1) (hf2_cont.intervalIntegrable _ _),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (a := φ 0 1) (b := φ 1 1)
          (fun y _ ↦ hasDerivAt_neg_max_cube y) (hf2_cont.intervalIntegrable _ _), hφ0, hφ1]
      have h1 : -(max 0 (1 / 2 - x 1)) ^ 3 / 3 ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (pow_nonneg (le_max_left 0 _) 3)) (by norm_num)
      have h2 : -(max 0 (1 / 2 - (0 : EuclideanSpace ℝ (Fin 2)) 1)) ^ 3 / 3 = -1 / 24 := by
        norm_num
      linarith
    have hint0 : ∫ s in (0 : ℝ)..1, deriv (fun τ ↦ φ τ 0) s = x 0 := by
      rw [hac0.integral_deriv_eq_sub, hφ0, hφ1]; simp
    have hf2_φ_int : IntervalIntegrable
        (fun s ↦ 12 * (f (φ s)) ^ 2 * deriv (fun τ ↦ φ τ 1) s) volume 0 1 :=
      hac1.intervalIntegrable_deriv.continuousOn_mul (ContinuousOn.mul continuousOn_const
        ((hf_cont.comp_continuousOn hac.continuousOn).pow 2))
    have hact_int := hφ.intervalIntegrable_action hf_cont.continuousOn
      ⟨zero_lt_one, le_rfl⟩ hx le_rfl zero_le_one le_rfl
    have hpt : Real.sqrt 48 * pathActionOn f 0 1 φ ≤ ∫ s in (0 : ℝ)..1,
        (deriv (fun τ ↦ φ τ 0) s + 12 * (f (φ s)) ^ 2 * deriv (fun τ ↦ φ τ 1) s) := by
      rw [pathActionOn_def, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_ae_restrict zero_le_one (hact_int.const_mul _)
        (hac0.intervalIntegrable_deriv.add hf2_φ_int) ?_
      filter_upwards [ae_mono (Measure.restrict_mono (unitInterval01_def ▸ Subset.rfl) le_rfl)
        hderiv] with s hs
      set a := deriv (fun τ ↦ φ τ 0) s; set b := 12 * (f (φ s)) ^ 2 * deriv (fun τ ↦ φ τ 1) s
      have hsq48 : Real.sqrt 48 = 2 * Real.sqrt 12 := by
        rw [show (48 : ℝ) = 2 ^ 2 * 12 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]
      have hprod : Real.sqrt (a * b) =
          Real.sqrt 12 * (f (φ s) * Real.sqrt (a * deriv (fun τ ↦ φ τ 1) s)) := by
        rw [show a * b = (12 * (f (φ s)) ^ 2) * (a * deriv (fun τ ↦ φ τ 1) s) by dsimp [b]; ring,
          Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (le_max_left 0 _)]; ring
      calc Real.sqrt 48 * (f (φ s) * Real.sqrt (a * deriv (fun τ ↦ φ τ 1) s))
          = 2 * Real.sqrt (a * b) := by rw [hsq48, hprod]; ring
        _ ≤ a + b := am_gm_sqrt hs.1 (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hs.2)
    rw [intervalIntegral.integral_add hac0.intervalIntegrable_deriv hf2_φ_int, hint0] at hpt
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
  set x₀ : EuclideanSpace ℝ (Fin 2) := vec2 (1 / 2) (1 / 2)
  have hx₀_hjb : x₀ ∈ hjbDomain := by simp [x₀, mem_hjbDomain_iff]; norm_num
  let φ₀ : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ vec2 (1 / 2 - 4 * (1 / 2 - s / 2) ^ 3) (s / 2)
  have hd0_val : ∀ s : ℝ, deriv (fun τ ↦ φ₀ τ 0) s = 6 * (1 / 2 - s / 2) ^ 2 := fun s ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ 1 / 2 - τ / 2) (0 - 1 / 2) s :=
      (hasDerivAt_const s (1 / 2 : ℝ)).sub ((hasDerivAt_id s).div_const 2)
    have hd : HasDerivAt (fun τ : ℝ ↦ 1 / 2 - 4 * (1 / 2 - τ / 2) ^ 3)
        (0 - 4 * (↑3 * (1 / 2 - s / 2) ^ (3 - 1) * (0 - 1 / 2))) s :=
      (hasDerivAt_const s (1 / 2 : ℝ)).sub ((h1.pow 3).const_mul 4)
    simp only [φ₀, vec2_zero_apply]; rw [hd.deriv]; ring
  have hd1_val : ∀ s : ℝ, deriv (fun τ ↦ φ₀ τ 1) s = 1 / 2 := fun s ↦ by
    have hd : HasDerivAt (fun τ : ℝ ↦ τ / 2) (1 / 2) s := by
      simpa using (hasDerivAt_id s).div_const 2
    simp [φ₀, hd.deriv]
  have hφ₀_adm : IsAdmissiblePathTo 1 x₀ φ₀ := by
    have hc0 : ContDiff ℝ ⊤ (fun s : ℝ ↦ φ₀ s 0) := by simp only [φ₀, vec2_zero_apply]; fun_prop
    have hc1 : ContDiff ℝ ⊤ (fun s : ℝ ↦ φ₀ s 1) := by simp only [φ₀, vec2_one_apply]; fun_prop
    refine isAdmissiblePathTo_iff.mpr ⟨ac_of_ac_coords
      ((hc0.of_le le_top).contDiffOn.absolutelyContinuousOnInterval)
      ((hc1.of_le le_top).contDiffOn.absolutelyContinuousOnInterval),
      by ext i; fin_cases i <;> simp [φ₀]; norm_num, by ext i; fin_cases i <;> simp [φ₀, x₀],
      Filter.Eventually.of_forall fun s ↦ by
        rw [hd0_val s, hd1_val s]; exact ⟨by positivity, by norm_num⟩⟩
  have hact_φ₀ : pathActionOn f 0 1 φ₀ = 1 / Real.sqrt 48 := by
    have hcongr : pathActionOn f 0 1 φ₀ =
        ∫ s in (0 : ℝ)..1, Real.sqrt 3 * (1 / 2 - s / 2) ^ 2 := by
      rw [pathActionOn_def]
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
      rw [uIoc_of_le zero_le_one] at hs; have hs1 : 0 ≤ 1 / 2 - s / 2 := by linarith [hs.2]
      rw [hd0_val s, hd1_val s]; simp only [f, φ₀, vec2_one_apply, max_eq_right hs1]
      rw [show 6 * (1 / 2 - s / 2) ^ 2 * (1 / 2) = 3 * (1 / 2 - s / 2) ^ 2 by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq hs1]; ring
    set F : ℝ → ℝ := fun s ↦ -(2 / 3) * Real.sqrt 3 * (1 / 2 - s / 2) ^ 3
    have hF : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt F (Real.sqrt 3 * (1 / 2 - s / 2) ^ 2) s :=
      fun s _ ↦ by
        have h1 : HasDerivAt (fun τ : ℝ ↦ 1 / 2 - τ / 2) (0 - 1 / 2) s :=
          (hasDerivAt_const s (1 / 2 : ℝ)).sub ((hasDerivAt_id s).div_const 2)
        convert (h1.pow 3).const_mul (-(2 / 3) * Real.sqrt 3) using 1; ring
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.sqrt 3 * (1 / 2 - s / 2) ^ 2).intervalIntegrable
        _ _)]
    have h48 : Real.sqrt 48 = 4 * Real.sqrt 3 := by
      rw [show (48 : ℝ) = 4 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [show F 1 = 0 by simp [F], show F 0 = -Real.sqrt 3 / 12 by dsimp [F]; ring, zero_sub,
      show -(-Real.sqrt 3 / 12) = Real.sqrt 3 / 12 by ring, h48,
      div_eq_div_iff (by norm_num) (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hu_x₀ : valueFunction f x₀ = 1 / Real.sqrt 48 := by
    refine le_antisymm
      (by convert h_ub x₀ (hjbDomain_subset_box01 hx₀_hjb) using 1; simp [x₀]; ring)
      ?_
    rw [← hact_φ₀, valueFunction_def, timeValueFunction_def]
    exact le_csSup (bddAbove_pathActionOn_admissiblePathTo hf_cont.continuousOn
      ⟨zero_lt_one, le_rfl⟩ (hjbDomain_subset_box01 hx₀_hjb)) ⟨φ₀, hφ₀_adm, rfl⟩
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0 + 1 / 2) / Real.sqrt 48
  have hψ_eq : ψ = fun x ↦ ⟪vec2 (1 / Real.sqrt 48) 0, x⟫_ℝ + (1 / 2) / Real.sqrt 48 := by
    ext x; rw [inner_eq_sum_fin2]; dsimp only [ψ]; simp only [vec2_zero_apply, vec2_one_apply]; ring
  have hψ_cd : ContDiff ℝ 1 ψ :=
    hψ_eq ▸ (innerSL ℝ (vec2 (1 / Real.sqrt 48) 0)).contDiff.add contDiff_const
  have hψ_touch : TauCeti.PDE.TouchesFromAboveOn hjbDomain (valueFunction f) ψ x₀ :=
    TauCeti.PDE.touchesFromAboveOn_iff.mpr ⟨hx₀_hjb,
      by rw [hu_x₀]; dsimp only [ψ]; simp only [x₀, vec2_zero_apply]; ring,
      eventually_nhdsWithin_of_forall fun z hz ↦ h_ub z (hjbDomain_subset_box01 hz)⟩
  have hψ_grad : ∇ ψ x₀ = vec2 (1 / Real.sqrt 48) 0 := hψ_eq ▸ gradient_inner_add_const _ _ _
  have hham_neg : hamiltonianEReal A f x₀ (∇ ψ x₀) ≤ ((-1 / Real.sqrt 48 : ℝ) : EReal) := by
    rw [hamiltonianEReal_def]; refine iSup₂_le fun α hα ↦ EReal.coe_le_coe_iff.mpr ?_
    rw [mem_verticalDirectionSet_iff] at hα
    rw [hamiltonianTerm_def, show f x₀ = 0 by simp [f, x₀], zero_mul, add_zero, hψ_grad,
      inner_eq_sum_fin2, vec2_zero_apply, vec2_one_apply, hα.2, zero_mul, add_zero, mul_one]
    ring_nf; rfl
  have hnot_sub : ¬ IsHJBSubsolution A f (valueFunction f) := fun hsub ↦ by
    have hle :=
      ((isHJBSubsolution_iff.mp hsub) x₀ hx₀_hjb ψ hψ_cd.contDiffAt hψ_touch).trans hham_neg
    have hreal : (0 : ℝ) ≤ -1 / Real.sqrt 48 := EReal.coe_le_coe_iff.mp hle
    have hpos : (0 : ℝ) < 1 / Real.sqrt 48 := by positivity
    rw [neg_div] at hreal; linarith
  exact ⟨isAdmissibleDirectionSet_verticalDirectionSet zero_lt_one, hf_cont.continuousOn, hf_nn,
    hnot_sub, fun hsol ↦ hnot_sub (isHJBViscositySolution_iff.mp hsol).2.2.1⟩

/-! ### Section 3: Conic Sign Equivalence and Calder Hamiltonians -/

/-- Whenever $p \notin \mathbb{R}_{\ge 0}^2$ and $A$ satisfies `IsAdmissibleDirectionSet`, there
exists $\alpha \in A$ with `0 < hamiltonianTerm f x p α`, so `0 < hamiltonianEReal A f x p`. -/
theorem hamiltonianEReal_pos_of_not_mem_nonnegQuadrant {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsAdmissibleDirectionSet A) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    {x p : EuclideanSpace ℝ (Fin 2)} (hp : p ∉ nonnegQuadrant) :
    (0 : EReal) < hamiltonianEReal A f x p := by
  rw [isAdmissibleDirectionSet_iff] at hA
  rw [mem_nonnegQuadrant_iff, not_and_or, not_le, not_le] at hp
  have he_pos : ∃ e ∈ nonnegQuadrant, 0 < hamiltonianTerm f x p e := by
    rcases hp with hp0 | hp1
    · exact ⟨vec2 1 0, by simp [mem_nonnegQuadrant_iff],
        by simp [hamiltonianTerm_def, inner_eq_sum_fin2, hp0]⟩
    · exact ⟨vec2 0 1, by simp [mem_nonnegQuadrant_iff],
        by simp [hamiltonianTerm_def, inner_eq_sum_fin2, hp1]⟩
  rcases he_pos with ⟨e, he_nn, he_pos⟩
  rw [← hA.2.1, closedCone_def] at he_nn
  obtain ⟨z, hz_pos, hz_cone⟩ := mem_closure_iff_nhds.mp he_nn {z | 0 < hamiltonianTerm f x p z}
    ((isOpen_lt continuous_const (continuous_hamiltonianTerm f x p)).mem_nhds he_pos)
  rcases mem_coneSet_iff.mp hz_cone with ⟨t, α, ht, hα, rfl⟩
  have ht_pos : 0 < t :=
    ht.eq_or_lt.elim (fun h0 ↦ by subst h0; simp [hamiltonianTerm_def] at hz_pos) id
  change 0 < hamiltonianTerm f x p (t • α) at hz_pos
  rw [hamiltonianTerm_smul f x p α ht_pos.le] at hz_pos; rw [hamiltonianEReal_def]
  exact (EReal.coe_lt_coe_iff.mpr ((mul_pos_iff_of_pos_left ht_pos).mp hz_pos)).trans_le
    (le_iSup₂_of_le α hα le_rfl)

/-- For every $A$ satisfying `IsAdmissibleDirectionSet`, $H_A(x, p) \le 0$ iff
`hamiltonianTerm f x p β ≤ 0` for every $\beta \in \mathbb{R}_{\ge 0}^2$. -/
theorem hamiltonianEReal_le_zero_iff_forall_nonnegQuadrant {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsAdmissibleDirectionSet A) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x p : EuclideanSpace ℝ (Fin 2)) :
    hamiltonianEReal A f x p ≤ 0 ↔ ∀ β ∈ nonnegQuadrant, hamiltonianTerm f x p β ≤ 0 := by
  have hA' := isAdmissibleDirectionSet_iff.mp hA
  refine ⟨fun hle β hβ ↦ ?_, fun hforall ↦ ?_⟩
  · have hcon : coneSet A ⊆ {z | hamiltonianTerm f x p z ≤ 0} := fun z hz ↦ by
      rcases mem_coneSet_iff.mp hz with ⟨t, α, ht, hα, rfl⟩
      change hamiltonianTerm f x p (t • α) ≤ 0; rw [hamiltonianTerm_smul f x p α ht,
        hamiltonianEReal_def] at *; exact mul_nonpos_of_nonneg_of_nonpos ht
        (EReal.coe_le_coe_iff.mp ((le_iSup₂_of_le α hα le_rfl).trans hle))
    have hcl : closedCone A ⊆ {z | hamiltonianTerm f x p z ≤ 0} := by
      rw [closedCone_def]
      exact closure_minimal hcon (isClosed_le (continuous_hamiltonianTerm f x p) continuous_const)
    rw [hA'.2.1] at hcl; exact hcl hβ
  · rw [hamiltonianEReal_def]
    exact iSup₂_le fun α hα ↦ EReal.coe_le_coe_iff.mpr (hforall α (hA'.1 hα))

/-- Compactness of $A$ upgrades dense conic hull to exact conic attainment on
$\mathbb{R}_{\ge 0}^2 \setminus \{0\}$. -/
theorem exists_pos_smul_mem_of_isCompactDirectionSet {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ nonnegQuadrant) (hy0 : y ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ α ∈ A, y = c • α := by
  rcases isCompactDirectionSet_iff.mp hA with ⟨hAdm, hcomp⟩
  rcases isAdmissibleDirectionSet_iff.mp hAdm with ⟨_, hcl, r₀, hr₀, hnorm_lb⟩
  rw [← hcl, closedCone_def] at hy
  obtain ⟨zSeq, hz_mem, hz_tend⟩ := mem_closure_iff_seq_limit.mp hy
  have hz_pick : ∀ k : ℕ, ∃ t : ℝ, ∃ α ∈ A, 0 ≤ t ∧ zSeq k = t • α := fun k ↦ by
    rcases mem_coneSet_iff.mp (hz_mem k) with ⟨t, α, ht, hα, heq⟩; exact ⟨t, α, hα, ht, heq⟩
  choose tSeq αSeq hαSeq htSeq hz_eq using hz_pick
  obtain ⟨αStar, hαStar, φ, hφ_mono, hα_tend⟩ := hcomp.tendsto_subseq hαSeq
  have hα_norm_pos : 0 < ‖αStar‖ := hr₀.trans_le
    (ge_of_tendsto hα_tend.norm (Filter.Eventually.of_forall fun j ↦ hnorm_lb _ (hαSeq (φ j))))
  have ht_tend : Tendsto (fun j ↦ tSeq (φ j)) atTop (𝓝 (‖y‖ / ‖αStar‖)) := by
    have heq_t : (fun j ↦ tSeq (φ j)) =ᶠ[atTop] fun j ↦ ‖zSeq (φ j)‖ / ‖αSeq (φ j)‖ := by
      filter_upwards with j
      rw [hz_eq (φ j), norm_smul, Real.norm_of_nonneg (htSeq (φ j))]
      have hpos : 0 < ‖αSeq (φ j)‖ := hr₀.trans_le (hnorm_lb _ (hαSeq (φ j)))
      field_simp [hpos.ne']
    exact ((hz_tend.comp hφ_mono.tendsto_atTop).norm.div hα_tend.norm hα_norm_pos.ne').congr'
      heq_t.symm
  exact ⟨‖y‖ / ‖αStar‖, div_pos (norm_pos_iff.mpr hy0) hα_norm_pos, αStar, hαStar,
    tendsto_nhds_unique ((hz_tend.comp hφ_mono.tendsto_atTop).congr fun j ↦ hz_eq (φ j))
      (ht_tend.smul hα_tend)⟩

/-- Sign equivalence of the extended-real Hamiltonians for any two compact admissible direction
sets $A$ and $B$. -/
theorem hamiltonianEReal_nonneg_iff_of_isCompactDirectionSet
    {A B : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) (hB : IsCompactDirectionSet B)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x p : EuclideanSpace ℝ (Fin 2)) :
    ((0 : EReal) ≤ hamiltonianEReal A f x p ↔ (0 : EReal) ≤ hamiltonianEReal B f x p) ∧
      (hamiltonianEReal A f x p ≤ 0 ↔ hamiltonianEReal B f x p ≤ 0) := by
  have h_imp : ∀ {X Y : Set (EuclideanSpace ℝ (Fin 2))},
      IsCompactDirectionSet X → IsCompactDirectionSet Y →
      (0 : EReal) ≤ hamiltonianEReal X f x p → (0 : EReal) ≤ hamiltonianEReal Y f x p := by
    intro X Y hX hY h0; have hX' := isCompactDirectionSet_iff.mp hX
    rw [hamiltonianEReal_eq_coe_hamiltonian hX, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h0
    obtain ⟨α, hα, hsup⟩ := exists_max_hamiltonian hX f x p; rw [hsup] at h0
    rcases (isAdmissibleDirectionSet_iff.mp hX'.1).2.2 with ⟨_, _, hnorm⟩
    have hα_ne : α ≠ 0 := fun heq ↦ by have := hnorm α hα; rw [heq, norm_zero] at this; linarith
    obtain ⟨t, ht, β, hβ, heq⟩ := exists_pos_smul_mem_of_isCompactDirectionSet hY
      ((isAdmissibleDirectionSet_iff.mp hX'.1).1 hα) hα_ne
    rw [heq, hamiltonianTerm_smul f x p β ht.le] at h0; rw [hamiltonianEReal_def]
    exact (EReal.coe_le_coe_iff.mpr (nonneg_of_mul_nonneg_right h0 ht)).trans
      (le_iSup₂_of_le β hβ le_rfl)
  exact ⟨⟨h_imp hA hB, h_imp hB hA⟩,
    (hamiltonianEReal_le_zero_iff_forall_nonnegQuadrant
      (isCompactDirectionSet_iff.mp hA).1 f x p).trans
      (hamiltonianEReal_le_zero_iff_forall_nonnegQuadrant
        (isCompactDirectionSet_iff.mp hB).1 f x p).symm⟩

/-- Sign equivalence between any compact admissible direction set $A$ and the Euclidean positive
unit sphere `lpDirectionSphere 2 1`. -/
theorem hamiltonianEReal_nonneg_iff_lpDirectionSphere {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x p : EuclideanSpace ℝ (Fin 2)) :
    ((0 : EReal) ≤ hamiltonianEReal A f x p ↔
        (0 : EReal) ≤ hamiltonianEReal (lpDirectionSphere 2 1) f x p) ∧
      (hamiltonianEReal A f x p ≤ 0 ↔
        hamiltonianEReal (lpDirectionSphere 2 1) f x p ≤ 0) :=
  hamiltonianEReal_nonneg_iff_of_isCompactDirectionSet hA
    (isCompactDirectionSet_lpDirectionSphere (r := 2) one_le_two) f x p

/-- Sign equivalence between `hamiltonian A f x p` and `hamiltonianEReal A f x p` for compact
admissible direction sets $A$. -/
theorem hamiltonian_sign_iff_hamiltonianEReal {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x p : EuclideanSpace ℝ (Fin 2)) :
    (0 ≤ hamiltonian A f x p ↔ (0 : EReal) ≤ hamiltonianEReal A f x p) ∧
      (hamiltonian A f x p ≤ 0 ↔ hamiltonianEReal A f x p ≤ 0) := by
  rw [hamiltonianEReal_eq_coe_hamiltonian hA, ← EReal.coe_zero]
  exact ⟨EReal.coe_le_coe_iff.symm, EReal.coe_le_coe_iff.symm⟩

/-- Calder's square-root Hamiltonian
$H_{\mathrm{sqrt}}(x, p) = -\sqrt{\max(p_1, 0)\max(p_2, 0)} + \frac{1}{2} f(x)$. -/
def calderSqrtH (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -Real.sqrt (max (p 0) 0 * max (p 1) 0) + f x / 2

/-- Definitional unfolding of `calderSqrtH`. -/
theorem calderSqrtH_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x p : EuclideanSpace ℝ (Fin 2)) :
    calderSqrtH f x p = -Real.sqrt (max (p 0) 0 * max (p 1) 0) + f x / 2 := by rfl

@[simp]
theorem calderSqrtH_apply (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x p : EuclideanSpace ℝ (Fin 2)) :
    calderSqrtH f x p = -Real.sqrt (max (p 0) 0 * max (p 1) 0) + f x / 2 := by rfl

/-- Calder's squared Hamiltonian
$H_{\mathrm{sq}}(x, p) = -\max(p_1, 0)\max(p_2, 0) + \frac{1}{4} f(x)^2$. -/
def calderSqH (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(max (p 0) 0 * max (p 1) 0) + (f x) ^ 2 / 4

/-- Definitional unfolding of `calderSqH`. -/
theorem calderSqH_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x p : EuclideanSpace ℝ (Fin 2)) :
    calderSqH f x p = -(max (p 0) 0 * max (p 1) 0) + (f x) ^ 2 / 4 := by rfl

@[simp]
theorem calderSqH_apply (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x p : EuclideanSpace ℝ (Fin 2)) :
    calderSqH f x p = -(max (p 0) 0 * max (p 1) 0) + (f x) ^ 2 / 4 := by rfl

private lemma calderSqrtH_of_not_mem_nonnegQuadrant (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∉ nonnegQuadrant) :
    calderSqrtH f x p = f x / 2 := by
  rw [mem_nonnegQuadrant_iff, not_and_or, not_le, not_le] at hp; rcases hp with h0 | h1
  · rw [calderSqrtH_apply, max_eq_right h0.le, zero_mul, Real.sqrt_zero, neg_zero, zero_add]
  · rw [calderSqrtH_apply, max_eq_right h1.le, mul_zero, Real.sqrt_zero, neg_zero, zero_add]

/-- Sign equivalence between `calderSqrtH` and `calderSqH` whenever $f(x) \ge 0$. -/
theorem calderSqrtH_sign_iff_calderSqH (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hf : 0 ≤ f x) (p : EuclideanSpace ℝ (Fin 2)) :
    (0 ≤ calderSqrtH f x p ↔ 0 ≤ calderSqH f x p) ∧
      (calderSqrtH f x p ≤ 0 ↔ calderSqH f x p ≤ 0) := by
  rw [calderSqrtH_apply, calderSqH_apply]
  set A : ℝ := f x / 2; set B : ℝ := Real.sqrt (max (p 0) 0 * max (p 1) 0)
  have hA : 0 ≤ A := by dsimp [A]; linarith
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hB2 : B ^ 2 = max (p 0) 0 * max (p 1) 0 :=
    Real.sq_sqrt (mul_nonneg (le_max_right _ 0) (le_max_right _ 0))
  rw [show -(max (p 0) 0 * max (p 1) 0) + (f x) ^ 2 / 4 = (A + B) * (A - B) by
    rw [← hB2]; dsimp [A]; ring, show -B + A = A - B by ring]
  refine ⟨⟨fun h ↦ mul_nonneg (by linarith) h, fun h ↦ ?_⟩,
    ⟨fun h ↦ mul_nonpos_of_nonneg_of_nonpos (by linarith) h, fun h ↦ ?_⟩⟩ <;>
  · by_cases hsum : A + B = 0 <;>
      [linarith; first
        | exact nonneg_of_mul_nonneg_right h (lt_of_le_of_ne (by linarith) (Ne.symm hsum))
        | exact nonpos_of_mul_nonpos_right h (lt_of_le_of_ne (by linarith) (Ne.symm hsum))]

/-- Exact identity between `hamiltonianEReal (hyperbolicDirectionSet c)` ($c > 0$) and
`2 * Real.sqrt c * calderSqrtH` for $p \in \mathbb{R}_{\ge 0}^2$. -/
theorem hamiltonianEReal_hyperbolic_eq_of_nonnegQuadrant {c : ℝ} (hc : 0 < c)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2))
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ nonnegQuadrant) :
    hamiltonianEReal (hyperbolicDirectionSet c) f x p =
      ((2 * Real.sqrt c * calderSqrtH f x p : ℝ) : EReal) := by
  have hp_nn := mem_nonnegQuadrant_iff.mp hp
  rw [show 2 * Real.sqrt c * calderSqrtH f x p =
    -2 * Real.sqrt c * Real.sqrt (p 0 * p 1) + f x * Real.sqrt c by
      rw [calderSqrtH_apply, max_eq_left hp_nn.1, max_eq_left hp_nn.2]; ring]
  refine le_antisymm ?_ ?_
  · rw [hamiltonianEReal_def]; refine iSup₂_le fun α hα ↦ EReal.coe_le_coe_iff.mpr ?_
    rcases mem_hyperbolicDirectionSet_iff.mp hα with ⟨hα_nn, hmul⟩
    have hα_nn' := mem_nonnegQuadrant_iff.mp hα_nn
    rw [hamiltonianTerm_def, inner_eq_sum_fin2, hmul]
    have ham := am_gm_sqrt (mul_nonneg hp_nn.1 hα_nn'.1) (mul_nonneg hp_nn.2 hα_nn'.2)
    have hprod : Real.sqrt ((p 0 * α 0) * (p 1 * α 1)) = Real.sqrt c * Real.sqrt (p 0 * p 1) := by
      rw [show (p 0 * α 0) * (p 1 * α 1) = (α 0 * α 1) * (p 0 * p 1) by ring,
        Real.sqrt_mul (mul_nonneg hα_nn'.1 hα_nn'.2), hmul]
    nlinarith
  · have hvec : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → u * v = c →
        vec2 u v ∈ hyperbolicDirectionSet c := fun hu hv huv ↦ by
      rw [mem_hyperbolicDirectionSet_iff, mem_nonnegQuadrant_iff]
      exact ⟨⟨by simp [hu], by simp [hv]⟩, by simp [huv]⟩
    have h_axis : p 0 = 0 ∨ p 1 = 0 → ((f x * Real.sqrt c : ℝ) : EReal) ≤
        hamiltonianEReal (hyperbolicDirectionSet c) f x p := fun hp01 ↦ by
      by_contra! hlt
      obtain ⟨r, hr_lt, hr_bd⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
      have hr_real : r < f x * Real.sqrt c := EReal.coe_lt_coe_iff.mp hr_bd
      have h_step : ∀ {b : ℝ} (hmk : ℕ → EuclideanSpace ℝ (Fin 2)),
          (∀ n, hmk n ∈ hyperbolicDirectionSet c) →
          (∀ n, ⟪p, hmk n⟫_ℝ = b * (c / ((n : ℝ) + 1))) → False := fun {b} hmk hmem hdot ↦ by
        obtain ⟨n, hn⟩ := exists_nat_gt (|b| * c / (f x * Real.sqrt c - r))
        have hlt2 := (div_lt_iff₀ (sub_pos.mpr hr_real)).mp (hn.trans (lt_add_one (n : ℝ)))
        have hmul' : |b| * (c / ((n : ℝ) + 1)) < f x * Real.sqrt c - r :=
          (show |b| * (c / ((n : ℝ) + 1)) = |b| * c / ((n : ℝ) + 1) by ring).trans_lt
            ((div_lt_iff₀ (Nat.cast_add_one_pos n)).mpr (by linarith))
        have hbc := (mul_le_mul_of_nonneg_right (le_abs_self b) (by positivity)).trans_lt hmul'
        have hterm : r < hamiltonianTerm f x p (hmk n) := by
          rw [hamiltonianTerm_def, hdot n, (mem_hyperbolicDirectionSet_iff.mp (hmem n)).2]; linarith
        rw [hamiltonianEReal_def] at hr_lt
        exact not_lt_of_ge ((le_iSup₂_of_le (hmk n) (hmem n) le_rfl).trans hr_lt.le)
          (EReal.coe_lt_coe_iff.mpr hterm)
      rcases hp01 with hp0 | hp1
      · refine h_step (b := p 1) (fun n ↦ vec2 ((n : ℝ) + 1) (c / ((n : ℝ) + 1)))
          (fun n ↦ hvec (by positivity) (by positivity) (by field_simp)) fun n ↦ by
            rw [inner_eq_sum_fin2, vec2_zero_apply, vec2_one_apply, hp0, zero_mul, zero_add]
      · refine h_step (b := p 0) (fun n ↦ vec2 (c / ((n : ℝ) + 1)) ((n : ℝ) + 1))
          (fun n ↦ hvec (by positivity) (by positivity) (by field_simp)) fun n ↦ by
            rw [inner_eq_sum_fin2, vec2_zero_apply, vec2_one_apply, hp1, zero_mul, add_zero]
    rcases hp_nn.1.eq_or_lt with hp0_eq | hp0_pos
    · rw [← hp0_eq, zero_mul, Real.sqrt_zero, mul_zero, zero_add]; exact h_axis (Or.inl hp0_eq.symm)
    · rcases hp_nn.2.eq_or_lt with hp1_eq | hp1_pos
      · rw [← hp1_eq, mul_zero, Real.sqrt_zero, mul_zero, zero_add]
        exact h_axis (Or.inr hp1_eq.symm)
      · set t : ℝ := Real.sqrt (c * p 1 / p 0); have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
        set α : EuclideanSpace ℝ (Fin 2) := vec2 t (c / t)
        have ht2 : t ^ 2 = c * p 1 / p 0 := Real.sq_sqrt (by positivity)
        have hsq1 : p 0 * t = Real.sqrt c * Real.sqrt (p 0 * p 1) := by
          rw [← Real.sqrt_sq (mul_nonneg hp0_pos.le ht.le), mul_pow, ht2,
            show p 0 ^ 2 * (c * p 1 / p 0) = c * (p 0 * p 1) by field_simp [hp0_pos.ne'],
            Real.sqrt_mul hc.le]
        have hsq2 : p 1 * (c / t) = Real.sqrt c * Real.sqrt (p 0 * p 1) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ p 1 * (c / t)), mul_pow, div_pow, ht2,
            show p 1 ^ 2 * (c ^ 2 / (c * p 1 / p 0)) = c * (p 0 * p 1) by
              field_simp [hp0_pos.ne', hp1_pos.ne', hc.ne'], Real.sqrt_mul hc.le]
        have hterm : hamiltonianTerm f x p α =
            -2 * Real.sqrt c * Real.sqrt (p 0 * p 1) + f x * Real.sqrt c := by
          rw [hamiltonianTerm_def, inner_eq_sum_fin2]
          simp only [α, vec2_zero_apply, vec2_one_apply]
          rw [mul_div_cancel₀ c ht.ne', hsq1, hsq2]; ring
        rw [hamiltonianEReal_def]
        exact hterm ▸ le_iSup₂_of_le α
          (hvec ht.le (by positivity) (mul_div_cancel₀ c ht.ne')) le_rfl

/-- Exact identity between `hamiltonianEReal (hyperbolicDirectionSet (1 / 4)) f x p` and
`calderSqrtH f x p` for $p \in \mathbb{R}_{\ge 0}^2$. -/
theorem hamiltonianEReal_hyperbolic_quarter_eq_calderSqrtH (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ nonnegQuadrant) :
    hamiltonianEReal (hyperbolicDirectionSet (1 / 4)) f x p = (calderSqrtH f x p : EReal) := by
  have h := hamiltonianEReal_hyperbolic_eq_of_nonnegQuadrant (c := 1 / 4) (by norm_num) f x hp
  have hsqrt4 : 2 * Real.sqrt (1 / 4) = (1 : ℝ) := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
  rw [h, hsqrt4, one_mul]

/-- Sign equivalence between `hyperbolicDirectionSet c` ($c > 0$) and `lpDirectionSphere 2 1`
when $f(x) \ge 0$. -/
theorem hamiltonianEReal_hyperbolic_sign_equiv {c : ℝ} (hc : 0 < c)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hf : 0 ≤ f x)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ((0 : EReal) ≤ hamiltonianEReal (hyperbolicDirectionSet c) f x p ↔
        (0 : EReal) ≤ hamiltonianEReal (lpDirectionSphere 2 1) f x p) ∧
      (hamiltonianEReal (hyperbolicDirectionSet c) f x p ≤ 0 ↔
        hamiltonianEReal (lpDirectionSphere 2 1) f x p ≤ 0) := by
  have hHyp := isAdmissibleDirectionSet_hyperbolicDirectionSet hc
  have hS2 := isCompactDirectionSet_lpDirectionSphere (r := 2) one_le_two
  refine ⟨?_, (hamiltonianEReal_le_zero_iff_forall_nonnegQuadrant hHyp f x p).trans
    (hamiltonianEReal_le_zero_iff_forall_nonnegQuadrant
      (isCompactDirectionSet_iff.mp hS2).1 f x p).symm⟩
  by_cases hp : p ∈ nonnegQuadrant
  · rw [hamiltonianEReal_hyperbolic_eq_of_nonnegQuadrant hc f x hp, ← EReal.coe_zero,
      EReal.coe_le_coe_iff, mul_nonneg_iff_of_pos_left (by positivity)]
    have hp_nn := mem_nonnegQuadrant_iff.mp hp
    rw [calderSqrtH_apply, max_eq_left hp_nn.1, max_eq_left hp_nn.2]
    constructor
    · intro hcal
      have h_basis : ∀ e ∈ lpDirectionSphere 2 1, 0 ≤ hamiltonianTerm f x p e →
          (0 : EReal) ≤ hamiltonianEReal (lpDirectionSphere 2 1) f x p := fun e he hterm ↦ by
        rw [hamiltonianEReal_def]
        exact (EReal.coe_le_coe_iff.mpr hterm).trans (le_iSup₂_of_le e he le_rfl)
      by_cases hp0 : p = 0
      · refine h_basis (vec2 1 0) ?_ (by simp [hp0, hamiltonianTerm_def])
        rw [mem_lpDirectionSphere_iff, mem_nonnegQuadrant_iff]
        exact ⟨⟨by simp, by simp⟩, by rw [vec2_def]; simp [EuclideanSpace.norm_eq]⟩
      · set v : EuclideanSpace ℝ (Fin 2) := vec2 (p 1) (p 0)
        have hv_ne : v ≠ 0 := fun h0 ↦ hp0 (by
          ext i; fin_cases i
          · have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h0; simpa [v] using this
          · have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0; simpa [v] using this)
        have hv_term : 0 ≤ hamiltonianTerm f x p v := by
          rw [hamiltonianTerm_def, inner_eq_sum_fin2]
          simp only [v, vec2_zero_apply, vec2_one_apply]
          have hsq : Real.sqrt (p 1 * p 0) ^ 2 = p 0 * p 1 := by
            rw [Real.sq_sqrt (mul_nonneg hp_nn.2 hp_nn.1)]; ring
          nlinarith [Real.sqrt_nonneg (p 1 * p 0),
            show Real.sqrt (p 1 * p 0) = Real.sqrt (p 0 * p 1) by rw [mul_comm]]
        refine h_basis (‖v‖⁻¹ • v) (unit_smul_mem_lpDirectionSphere
          (mem_nonnegQuadrant_iff.mpr ⟨by simp [v, hp_nn.2], by simp [v, hp_nn.1]⟩) hv_ne) ?_
        rw [hamiltonianTerm_smul f x p v (inv_nonneg.mpr (norm_nonneg v))]
        exact mul_nonneg (inv_nonneg.mpr (norm_nonneg v)) hv_term
    · intro h0
      rcases hp_nn.1.eq_or_lt with hp0_eq | hp0_pos
      · rw [← hp0_eq, zero_mul, Real.sqrt_zero, neg_zero, zero_add]; exact div_nonneg hf two_pos.le
      rcases hp_nn.2.eq_or_lt with hp1_eq | hp1_pos
      · rw [← hp1_eq, mul_zero, Real.sqrt_zero, neg_zero, zero_add]; exact div_nonneg hf two_pos.le
      rw [hamiltonianEReal_eq_coe_hamiltonian hS2, EReal.coe_le_coe_iff] at h0
      obtain ⟨β, hβ, hsup⟩ := exists_max_hamiltonian hS2 f x p
      rw [hsup, hamiltonianTerm_def, inner_eq_sum_fin2] at h0
      have hbd := lpDirectionSphere_bounds one_le_two hβ
      rcases hbd.1.eq_or_lt with hβ0 | hβ0_pos
      · have hβ1_pos : 0 < β 1 := by linarith [hbd.2.2.2.2]
        rw [← hβ0, mul_zero, zero_mul, Real.sqrt_zero] at h0; nlinarith
      · rcases hbd.2.2.1.eq_or_lt with hβ1 | hβ1_pos
        · rw [← hβ1, mul_zero, mul_zero, Real.sqrt_zero] at h0; nlinarith
        · have ham := am_gm_sqrt (mul_nonneg hp_nn.1 hβ0_pos.le) (mul_nonneg hp_nn.2 hβ1_pos.le)
          have hprod : Real.sqrt ((p 0 * β 0) * (p 1 * β 1)) =
              Real.sqrt (p 0 * p 1) * Real.sqrt (β 0 * β 1) := by
            rw [show (p 0 * β 0) * (p 1 * β 1) = (p 0 * p 1) * (β 0 * β 1) by ring,
              Real.sqrt_mul (mul_nonneg hp_nn.1 hp_nn.2)]
          have hmul_pos : 0 < Real.sqrt (β 0 * β 1) := Real.sqrt_pos.mpr (mul_pos hβ0_pos hβ1_pos)
          nlinarith
  · exact ⟨fun _ ↦ (hamiltonianEReal_pos_of_not_mem_nonnegQuadrant
        (isCompactDirectionSet_iff.mp hS2).1 f (x := x) hp).le,
      fun _ ↦ (hamiltonianEReal_pos_of_not_mem_nonnegQuadrant hHyp f (x := x) hp).le⟩

private lemma hamiltonianEReal_sign_iff_calderSqrtH_of_nonnegQuadrant
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsCompactDirectionSet A)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) {x p : EuclideanSpace ℝ (Fin 2)}
    (hf : 0 ≤ f x) (hp : p ∈ nonnegQuadrant) :
    ((0 : EReal) ≤ hamiltonianEReal A f x p ↔ 0 ≤ calderSqrtH f x p) ∧
      (hamiltonianEReal A f x p ≤ 0 ↔ calderSqrtH f x p ≤ 0) := by
  have h1 := hamiltonianEReal_nonneg_iff_lpDirectionSphere hA f x p
  have h2 := hamiltonianEReal_hyperbolic_sign_equiv (c := 1 / 4) (by norm_num) f hf p
  rw [hamiltonianEReal_hyperbolic_quarter_eq_calderSqrtH f x hp, ← EReal.coe_zero,
    EReal.coe_le_coe_iff, EReal.coe_le_coe_iff] at h2
  exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

/-- Viscosity subsolution equivalence between any compact admissible direction set $A$ and
`calderSqrtH` when $f \ge 0$ on $(0, 1]^2$. -/
theorem isHJBSubsolution_iff_calderSqrtH {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ∀ x ∈ hjbDomain, 0 ≤ f x) :
    IsHJBSubsolution A f u ↔
      ∀ x ∈ hjbDomain, ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiffAt ℝ 1 φ x → TauCeti.PDE.TouchesFromAboveOn hjbDomain u φ x →
          0 ≤ calderSqrtH f x (∇ φ x) := by
  rw [isHJBSubsolution_iff]; refine ⟨fun hsub x hx φ hφ ht ↦ ?_, fun hcal x hx φ hφ ht ↦ ?_⟩
  · by_cases hp : ∇ φ x ∈ nonnegQuadrant
    · exact (hamiltonianEReal_sign_iff_calderSqrtH_of_nonnegQuadrant hA f (hf x hx) hp).1.mp
        (hsub x hx φ hφ ht)
    · rw [calderSqrtH_of_not_mem_nonnegQuadrant f x hp]; exact div_nonneg (hf x hx) two_pos.le
  · by_cases hp : ∇ φ x ∈ nonnegQuadrant
    · exact (hamiltonianEReal_sign_iff_calderSqrtH_of_nonnegQuadrant hA f (hf x hx) hp).1.mpr
        (hcal x hx φ hφ ht)
    · exact (hamiltonianEReal_pos_of_not_mem_nonnegQuadrant
        (isCompactDirectionSet_iff.mp hA).1 f hp).le

/-- Viscosity subsolution equivalence between any compact admissible direction set $A$ and
`calderSqH` when $f \ge 0$ on $(0, 1]^2$. -/
theorem isHJBSubsolution_iff_calderSqH {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ∀ x ∈ hjbDomain, 0 ≤ f x) :
    IsHJBSubsolution A f u ↔
      ∀ x ∈ hjbDomain, ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiffAt ℝ 1 φ x → TauCeti.PDE.TouchesFromAboveOn hjbDomain u φ x →
          0 ≤ calderSqH f x (∇ φ x) := by
  rw [isHJBSubsolution_iff_calderSqrtH hA hf]
  exact forall₂_congr fun x hx ↦ forall₃_congr fun φ _ _ ↦
    (calderSqrtH_sign_iff_calderSqH f (hf x hx) (∇ φ x)).1

/-- Viscosity supersolution equivalence between any compact admissible direction set $A$ and
`calderSqrtH` when $f > 0$ on $(0, 1]^2$. -/
theorem isHJBSupersolution_iff_calderSqrtH_of_pos {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ∀ x ∈ hjbDomain, 0 < f x) :
    IsHJBSupersolution A f u ↔
      ∀ x ∈ hjbDomain, ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiffAt ℝ 1 φ x → TauCeti.PDE.TouchesFromBelowOn hjbDomain u φ x →
          calderSqrtH f x (∇ φ x) ≤ 0 := by
  rw [isHJBSupersolution_iff]; refine ⟨fun hsup x hx φ hφ ht ↦ ?_, fun hcal x hx φ hφ ht ↦ ?_⟩
  · have hle := hsup x hx φ hφ ht
    have hp : ∇ φ x ∈ nonnegQuadrant := by_contra fun hnot ↦ not_lt_of_ge hle
      (hamiltonianEReal_pos_of_not_mem_nonnegQuadrant (isCompactDirectionSet_iff.mp hA).1 f hnot)
    exact (hamiltonianEReal_sign_iff_calderSqrtH_of_nonnegQuadrant hA f (hf x hx).le hp).2.mp hle
  · have hle := hcal x hx φ hφ ht
    have hp : ∇ φ x ∈ nonnegQuadrant := by_contra fun hnot ↦ by
      rw [calderSqrtH_of_not_mem_nonnegQuadrant f x hnot] at hle; linarith [hf x hx]
    exact (hamiltonianEReal_sign_iff_calderSqrtH_of_nonnegQuadrant hA f (hf x hx).le hp).2.mpr hle

/-- Viscosity supersolution equivalence between any compact admissible direction set $A$ and
`calderSqH` when $f > 0$ on $(0, 1]^2$. -/
theorem isHJBSupersolution_iff_calderSqH_of_pos {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ∀ x ∈ hjbDomain, 0 < f x) :
    IsHJBSupersolution A f u ↔
      ∀ x ∈ hjbDomain, ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiffAt ℝ 1 φ x → TauCeti.PDE.TouchesFromBelowOn hjbDomain u φ x →
          calderSqH f x (∇ φ x) ≤ 0 := by
  rw [isHJBSupersolution_iff_calderSqrtH_of_pos hA hf]
  exact forall₂_congr fun x hx ↦ forall₃_congr fun φ _ _ ↦
    (calderSqrtH_sign_iff_calderSqH f (hf x hx).le (∇ φ x)).2

/-- For coordinatewise monotone functions $u$ on $(0, 1]^2$ and $f \ge 0$, supersolutions for
$A$ and `calderSqrtH` coincide without strict positivity of $f$. -/
theorem isHJBSupersolution_iff_calderSqrtH_of_monotone {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ∀ x ∈ hjbDomain, 0 ≤ f x)
    (hmono : ∀ y ∈ hjbDomain, ∀ x ∈ hjbDomain, CoordLe y x → u y ≤ u x) :
    IsHJBSupersolution A f u ↔
      ∀ x ∈ hjbDomain, ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiffAt ℝ 1 φ x → TauCeti.PDE.TouchesFromBelowOn hjbDomain u φ x →
          calderSqrtH f x (∇ φ x) ≤ 0 := by
  rw [isHJBSupersolution_iff]; refine ⟨fun hsup x hx φ hφ ht ↦ ?_, fun hcal x hx φ hφ ht ↦ ?_⟩
  · have hle := hsup x hx φ hφ ht
    have hp : ∇ φ x ∈ nonnegQuadrant := by_contra fun hnot ↦ not_lt_of_ge hle
      (hamiltonianEReal_pos_of_not_mem_nonnegQuadrant (isCompactDirectionSet_iff.mp hA).1 f hnot)
    exact (hamiltonianEReal_sign_iff_calderSqrtH_of_nonnegQuadrant hA f (hf x hx) hp).2.mp hle
  · have hle := hcal x hx φ hφ ht
    rcases TauCeti.PDE.touchesFromBelowOn_iff.mp ht with ⟨hx_hjb, hφ_eq, htouch_ev⟩
    have hx_dom := mem_hjbDomain_iff.mp hx_hjb
    have hgrad_nn : ∀ {e : EuclideanSpace ℝ (Fin 2)}, e ∈ nonnegQuadrant →
        0 ≤ ⟪∇ φ x, e⟫_ℝ := fun {e} he_nn ↦ by
      have he_nn' := mem_nonnegQuadrant_iff.mp he_nn
      set h_lim : ℝ := min (x 0 / (e 0 + 1)) (x 1 / (e 1 + 1))
      have hh_lim : 0 < h_lim := lt_min
        (div_pos hx_dom.1.1 (add_pos_of_nonneg_of_pos he_nn'.1 zero_lt_one))
        (div_pos hx_dom.2.1 (add_pos_of_nonneg_of_pos he_nn'.2 zero_lt_one))
      have htend_ray : Tendsto (fun h : ℝ ↦ x - h • e) (𝓝[>] 0) (𝓝[hjbDomain] x) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_sub_smul x e)
          (by filter_upwards [eventually_mem_set.mpr (Ioo_mem_nhdsGT hh_lim)] with h hh
              exact ray_sub_mem_hjbDomain hx_hjb he_nn hh.1.le hh.2)
      refine ge_of_tendsto (ray_sub_slope_tendsto hφ) ?_
      filter_upwards [htend_ray.eventually htouch_ev,
        eventually_mem_set.mpr (Ioo_mem_nhdsGT hh_lim)] with h htouch_h hh
      have hu_le := hmono _ (ray_sub_mem_hjbDomain hx_hjb he_nn hh.1.le hh.2) _ hx_hjb
        (coordLe_iff.mpr ⟨sub_le_self _ (mul_nonneg hh.1.le he_nn'.1),
          sub_le_self _ (mul_nonneg hh.1.le he_nn'.2)⟩)
      exact div_nonneg (by linarith) hh.1.le
    have hp : ∇ φ x ∈ nonnegQuadrant := by
      have h0 := hgrad_nn (e := vec2 1 0) (by simp [mem_nonnegQuadrant_iff])
      have h1 := hgrad_nn (e := vec2 0 1) (by simp [mem_nonnegQuadrant_iff])
      rw [inner_eq_sum_fin2, vec2_zero_apply, vec2_one_apply, mul_one, mul_zero, add_zero] at h0
      rw [inner_eq_sum_fin2, vec2_zero_apply, vec2_one_apply, mul_zero, mul_one, zero_add] at h1
      exact mem_nonnegQuadrant_iff.mpr ⟨h0, h1⟩
    exact (hamiltonianEReal_sign_iff_calderSqrtH_of_nonnegQuadrant hA f (hf x hx) hp).2.mpr hle

/-- Full viscosity solution equivalence between any compact admissible direction set $A$ and
`calderSqH` when $f > 0$ on $(0, 1]^2$. -/
theorem isHJBViscositySolution_iff_calder_of_pos {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {f w : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ∀ x ∈ hjbDomain, 0 < f x) :
    IsHJBViscositySolution A f w ↔
      ContinuousOn w box01 ∧
        (∀ t ∈ unitInterval01, w (vec2 0 t) = 0 ∧ w (vec2 t 0) = 0) ∧
        (∀ x ∈ hjbDomain, ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
          ContDiffAt ℝ 1 φ x → TauCeti.PDE.TouchesFromAboveOn hjbDomain w φ x →
            0 ≤ calderSqH f x (∇ φ x)) ∧
        (∀ x ∈ hjbDomain, ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
          ContDiffAt ℝ 1 φ x → TauCeti.PDE.TouchesFromBelowOn hjbDomain w φ x →
            calderSqH f x (∇ φ x) ≤ 0) := by
  rw [isHJBViscositySolution_iff, isHJBSubsolution_iff_calderSqH hA (fun x hx ↦ (hf x hx).le),
    isHJBSupersolution_iff_calderSqH_of_pos hA hf]

end Papers.arxiv_2103_16537
