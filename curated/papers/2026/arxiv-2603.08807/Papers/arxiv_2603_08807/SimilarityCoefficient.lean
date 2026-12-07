module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuly Billig, "Time warping with Hellinger
   elasticity", arXiv:2603.08807 (v1), https://arxiv.org/abs/2603.08807. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.MetricPreserving
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2603_08807.HellingerDiffeo
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Hellinger Similarity Coefficient on Function Spaces

This module formalizes the second half of Section 3 (`\label{distance}`, lines 198–231) of
Yuly Billig, *Time warping with Hellinger elasticity* (`arXiv:2603.08807v1`), under standard
Lean axioms.

## Main declarations

* `expMetricSpace`, `expMetricDist`, `expMetricSpaceReal`, `expMetricSpaceReal_of_lemma1`:
  exponential metrics $1 - \exp(-\rho(x, y))$ (via `Metric.expTransformMetricSpace` and
  `Real.oneSubExpNeg`) and $1 - \exp(-|x - y|)$ on $\mathbb{R}$.
* `FiniteDiscontFun01.{step01,exists_pos_dist_le,finite_discontinuities_dist,ae_eq_iff_finite_ne}`:
  step functions, distance bounds, and a.e. equality on $C([0, 1], X)$ (`FiniteDiscontFun01`).
* `hellingerFunSimIntegrand`, `hellingerFunSim`: similarity coefficient $K(f, g)$ and Lemma 7.
* `generalFunSimIntegrand`, `generalFunSim`, `generalFunSim_{comm,nonneg,le_one,self}`,
  `generalFunSim_eq_sup_one`, `TimeSeries.intervalIntegrable_generalFunSimIntegrand`: generalized
  similarity $K_C(f, g)$ and time-series integrand integrability.

## Source correspondence

* Section 3, L203–207: `FiniteDiscontFun01.*`, `hellingerFunSim*`, `expMetric*`
* Section 3, L212–216 (Lemma 7): `hellingerFunSim_{comm,pos,le_one,self}`,
  `hellingerFunSim_eq_one_iff_*`
* Section 3, L225–230: `*_eq_sup_one`, `generalFunSim*`,
  `TimeSeries.intervalIntegrable_generalFunSimIntegrand`
-/

public section

namespace Papers.arxiv_2603_08807

open Set Filter Topology MeasureTheory intervalIntegral

/-! ### Exponential metric $1 - \exp(-|x - y|)$ -/

/-- Metric space structure $(x, y) \mapsto 1 - \exp(-\rho(x, y))$ on any metric space $X$. -/
@[instance_reducible]
noncomputable def expMetricSpace (X : Type*) [MetricSpace X] : MetricSpace X :=
  Metric.expTransformMetricSpace X

/-- The exponential distance $1 - \exp(-|x - y|)$ on $\mathbb{R}$. -/
noncomputable def expMetricDist (x y : ℝ) : ℝ := 1 - Real.exp (-|x - y|)

/-- Unfolding lemma for `expMetricDist`. -/
theorem expMetricDist_def (x y : ℝ) : expMetricDist x y = 1 - Real.exp (-|x - y|) := by rfl

/-- `expMetricDist` equals `Real.oneSubExpNeg` composed with `dist`. -/
theorem expMetricDist_eq_oneSubExpNeg_dist (x y : ℝ) :
    expMetricDist x y = Real.oneSubExpNeg (dist x y) := by
  rw [expMetricDist_def, Real.oneSubExpNeg_def, Real.dist_eq]

/-- The exponential distance from a point to itself is $0$. -/
@[simp] theorem expMetricDist_self (x : ℝ) : expMetricDist x x = 0 := by
  rw [expMetricDist_eq_oneSubExpNeg_dist, dist_self, Real.oneSubExpNeg_zero]

/-- Symmetry of `expMetricDist`. -/
theorem expMetricDist_comm (x y : ℝ) : expMetricDist x y = expMetricDist y x := by
  rw [expMetricDist_eq_oneSubExpNeg_dist, expMetricDist_eq_oneSubExpNeg_dist, dist_comm]

/-- Non-negativity of `expMetricDist`. -/
theorem expMetricDist_nonneg (x y : ℝ) : 0 ≤ expMetricDist x y := by
  rw [expMetricDist_eq_oneSubExpNeg_dist]; exact Real.oneSubExpNeg_nonneg dist_nonneg

/-- Strict upper bound `expMetricDist x y < 1`. -/
theorem expMetricDist_lt_one (x y : ℝ) : expMetricDist x y < 1 := by
  rw [expMetricDist_eq_oneSubExpNeg_dist]; exact Real.oneSubExpNeg_lt_one (dist x y)

/-- `expMetricDist x y = 0` iff `x = y`. -/
theorem expMetricDist_eq_zero_iff (x y : ℝ) : expMetricDist x y = 0 ↔ x = y := by
  rw [expMetricDist_eq_oneSubExpNeg_dist, Real.oneSubExpNeg_eq_zero_iff, dist_eq_zero]

/-- Triangle inequality for `expMetricDist`. -/
theorem expMetricDist_triangle (x y z : ℝ) :
    expMetricDist x z ≤ expMetricDist x y + expMetricDist y z := by
  simp only [expMetricDist_eq_oneSubExpNeg_dist]
  exact le_trans (Real.oneSubExpNeg_monotoneOn dist_nonneg
      (add_nonneg dist_nonneg dist_nonneg) (dist_triangle x y z))
    (Real.oneSubExpNeg_subadditive dist_nonneg dist_nonneg)

/-- The metric space structure on $\mathbb{R}$ with distance $1 - \exp(-|x - y|)$. -/
@[instance_reducible]
noncomputable def expMetricSpaceReal : MetricSpace ℝ where
  dist := expMetricDist
  dist_self := expMetricDist_self
  dist_comm := expMetricDist_comm
  dist_triangle := expMetricDist_triangle
  edist x y := ENNReal.ofReal (expMetricDist x y)
  edist_dist _ _ := rfl
  eq_of_dist_eq_zero := (expMetricDist_eq_zero_iff _ _).mp

/-- The distance induced by `expMetricSpaceReal` is `expMetricDist`. -/
theorem expMetricSpaceReal_dist (x y : ℝ) :
    @dist ℝ expMetricSpaceReal.toDist x y = expMetricDist x y := by rfl

/-- The exponential metric space structure on $\mathbb{R}$ obtained from Lemma 1. -/
@[instance_reducible]
noncomputable def expMetricSpaceReal_of_lemma1 : MetricSpace ℝ :=
  metricSpaceOfSubadditiveMonotone Real.oneSubExpNeg (fun a _ => Real.oneSubExpNeg_eq_zero_iff a)
    Real.oneSubExpNeg_monotoneOn (fun _ ha _ hb => Real.oneSubExpNeg_subadditive ha hb)

/-! ### Extensions on $C([0, 1], X)$ -/

namespace FiniteDiscontFun01

variable {X : Type*} [MetricSpace X]

/-- A two-value step function on $[0, 1]$ taking value $x_0$ for $t < c$ and $x_1$ for $t \ge c$
(clamped outside $[0, 1]$), as an element of `FiniteDiscontFun01 X`. -/
noncomputable def step01 (x₀ x₁ : X) (c : ℝ) : FiniteDiscontFun01 X :=
  ofFunOn (fun t => if t < c then x₀ else x₁)
    (((finite_singleton x₀).insert x₁).isBounded.subset (by
      rintro _ ⟨t, _, rfl⟩; dsimp only; split_ifs <;> simp))
    ((finite_singleton c).subset fun t ht => by
      by_contra hne; rw [mem_singleton_iff] at hne; apply ht.2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ((continuousAt_const : ContinuousAt (fun _ : ℝ => x₀) t).congr ?_).continuousWithinAt
        filter_upwards [Iio_mem_nhds hlt] with s hs
        exact (ite_eq_left_iff.mpr fun h => (h hs).elim).symm
      · refine ((continuousAt_const : ContinuousAt (fun _ : ℝ => x₁) t).congr ?_).continuousWithinAt
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        exact (ite_eq_right_iff.mpr fun h => (not_lt_of_ge hs.le h).elim).symm)

/-- Evaluation of `step01` on $[0, 1]$. -/
@[simp] theorem step01_apply_of_mem (x₀ x₁ : X) (c : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    step01 x₀ x₁ c t = if t < c then x₀ else x₁ := ofFunOn_apply_of_mem _ _ _ ht

/-- Uniform positive upper bound on $\rho(f(\tau), g(\tau))$ for $f, g \in C([0, 1], X)$. -/
theorem exists_pos_dist_le (f g : FiniteDiscontFun01 X) :
    ∃ L > 0, ∀ τ ∈ Icc (0 : ℝ) 1, dist (f τ) (g τ) ≤ L := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (f.isBounded.union g.isBounded)
  exact ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left 1 C), fun τ hτ =>
    le_trans (hC (Or.inl ⟨τ, hτ, rfl⟩) (Or.inr ⟨τ, hτ, rfl⟩)) (le_max_right 1 C)⟩

/-- Finiteness of discontinuities of $\tau \mapsto \rho(f(\tau), g(\tau))$ on $[0, 1]$. -/
theorem finite_discontinuities_dist (f g : FiniteDiscontFun01 X) :
    {τ ∈ Icc (0 : ℝ) 1 | ¬ ContinuousWithinAt (fun t => dist (f t) (g t)) (Icc 0 1) τ}.Finite :=
  (f.finite_discontinuities.union g.finite_discontinuities).subset fun _ hτ => by
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_and, Classical.not_not] at hnot
    exact hτ.2 ((hnot.1 hτ.1).dist (hnot.2 hτ.1))

/-- For $f, g \in C([0, 1], X)$, $f = g$ a.e. on $[0, 1]$ iff they agree outside a finite set. -/
theorem ae_eq_iff_finite_ne (f g : FiniteDiscontFun01 X) :
    (∀ᵐ τ ∂(volume.restrict (Icc (0 : ℝ) 1)), f τ = g τ) ↔
      {τ ∈ Icc (0 : ℝ) 1 | f τ ≠ g τ}.Finite := by
  constructor
  · intro hae
    refine (((finite_singleton (1 : ℝ)).insert 0).union
      (f.finite_discontinuities.union g.finite_discontinuities)).subset fun τ₀ hτ₀ => ?_
    by_contra hnot
    simp only [mem_union, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq, not_or, not_and,
      Classical.not_not] at hnot
    have hIoo : τ₀ ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hτ₀.1.1 (Ne.symm hnot.1.1), lt_of_le_of_ne hτ₀.1.2 hnot.1.2⟩
    have hcdist := ((hnot.2.1 hτ₀.1).continuousAt (Icc_mem_nhds hIoo.1 hIoo.2)).dist
      ((hnot.2.2 hτ₀.1).continuousAt (Icc_mem_nhds hIoo.1 hIoo.2))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
      (hcdist.eventually (Ioi_mem_nhds (dist_pos.mpr hτ₀.2)))
    set r := min ε (min τ₀ (1 - τ₀))
    have hr : 0 < r := lt_min hε (lt_min hIoo.1 (sub_pos.mpr hIoo.2))
    have hsub : Ioo (τ₀ - r) (τ₀ + r) ⊆ {t ∈ Icc (0 : ℝ) 1 | f t ≠ g t} := fun t ht => by
      have h1 := min_le_left ε (min τ₀ (1 - τ₀))
      have h2 := le_trans (min_le_right ε (min τ₀ (1 - τ₀))) (min_le_left τ₀ (1 - τ₀))
      have h3 := le_trans (min_le_right ε (min τ₀ (1 - τ₀))) (min_le_right τ₀ (1 - τ₀))
      refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, dist_pos.mp (hball ?_)⟩
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [ae_restrict_iff' measurableSet_Icc, ae_iff] at hae
    have hzero : volume (Ioo (τ₀ - r) (τ₀ + r)) = 0 :=
      measure_mono_null (hsub.trans fun t ht => not_imp.mpr ⟨ht.1, ht.2⟩) hae
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hzero; linarith
  · intro hfin
    rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
    refine measure_mono_null (fun t ht => ?_) (hfin.measure_zero volume)
    simpa only [mem_ofPred_eq, not_imp] using ht

end FiniteDiscontFun01

private theorem intervalIntegrable_of_finite_discontinuities_of_bounded {F : ℝ → ℝ} {D : Set ℝ}
    (hD : D.Finite) (hcont : ∀ t ∈ Icc (0 : ℝ) 1 \ D, ContinuousWithinAt F (Icc 0 1) t)
    {M : ℝ} (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖F t‖ ≤ M) : IntervalIntegrable F volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have haesm : AEStronglyMeasurable F (volume.restrict (Icc (0 : ℝ) 1 \ D)) :=
    ContinuousOn.aestronglyMeasurable (fun t ht => (hcont t ht).mono sdiff_subset)
      (measurableSet_Icc.diff hD.measurableSet)
  have hset : (Icc (0 : ℝ) 1 \ D : Set ℝ) =ᵐ[volume] Icc (0 : ℝ) 1 :=
    MeasureTheory.sdiff_null_ae_eq_self (hD.measure_zero volume)
  rw [Measure.restrict_congr_set hset] at haesm
  refine (integrableOn_const (hs := by simp)).mono' (haesm.mono_set Ioc_subset_Icc_self) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact Eventually.of_forall fun t ht => hM t (Ioc_subset_Icc_self ht)

/-! ### Similarity coefficient $K(f, g)$ and its generalized and one-sided forms -/

variable {X : Type*} [MetricSpace X]

/-- For $f, g \in C([0, 1], X)$ and $\alpha, \beta \in \mathrm{Diff}([0, 1])$, the Hellinger
similarity integrand is interval-integrable on $[0, 1]$. -/
theorem intervalIntegrable_hellingerFunSim (f g : FiniteDiscontFun01 X) (α β : Diff01) :
    IntervalIntegrable (fun τ => Real.exp (-dist (f (α τ)) (g (β τ))) *
      Real.sqrt (α.deriv01 τ) * Real.sqrt (β.deriv01 τ)) volume 0 1 := by
  have hcsα := Real.continuous_sqrt.comp_continuousOn α.continuousOn_deriv01
  have hcsβ := Real.continuous_sqrt.comp_continuousOn β.continuousOn_deriv01
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcsα.mul hcsβ)
  refine intervalIntegrable_of_finite_discontinuities_of_bounded
    ((f.finite_discontinuities.preimage α.injective.injOn).union
      (g.finite_discontinuities.preimage β.injective.injOn))
    (fun τ hτ => ?_) (M := M) (fun τ hτ => ?_)
  · have hτ_not := hτ.2
    simp only [mem_union, mem_preimage, mem_ofPred_eq, not_or, not_and,
      Classical.not_not] at hτ_not
    have hcf := (hτ_not.1 (α.mapsTo_Icc hτ.1)).comp (α.continuousOn τ hτ.1) α.mapsTo_Icc
    have hcg := (hτ_not.2 (β.mapsTo_Icc hτ.1)).comp (β.continuousOn τ hτ.1) β.mapsTo_Icc
    exact ((Real.continuous_exp.continuousAt.comp_continuousWithinAt
      (hcf.dist hcg).neg).mul (hcsα τ hτ.1)).mul (hcsβ τ hτ.1)
  · have hsqrt_nn := mul_nonneg (Real.sqrt_nonneg (α.deriv01 τ)) (Real.sqrt_nonneg (β.deriv01 τ))
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)), mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr dist_nonneg)) hsqrt_nn)
      (by simpa [Real.norm_of_nonneg hsqrt_nn] using hM τ hτ)

/-- The Hellinger similarity integral of $f, g \in C([0, 1], X)$ at $\alpha, \beta$. -/
noncomputable def hellingerFunSimIntegrand (f g : FiniteDiscontFun01 X) (α β : Diff01) : ℝ :=
  ∫ τ in (0 : ℝ)..1,
    Real.exp (-dist (f (α τ)) (g (β τ))) * Real.sqrt (α.deriv01 τ) * Real.sqrt (β.deriv01 τ)

/-- Unfolding lemma for `hellingerFunSimIntegrand`. -/
theorem hellingerFunSimIntegrand_def (f g : FiniteDiscontFun01 X) (α β : Diff01) :
    hellingerFunSimIntegrand f g α β = ∫ τ in (0 : ℝ)..1,
      Real.exp (-dist (f (α τ)) (g (β τ))) * Real.sqrt (α.deriv01 τ) *
        Real.sqrt (β.deriv01 τ) := by rfl

/-- The Hellinger similarity coefficient $K(f, g)$ of $f, g \in C([0, 1], X)$. -/
noncomputable def hellingerFunSim (f g : FiniteDiscontFun01 X) : ℝ :=
  sSup (Set.range fun p : Diff01 × Diff01 => hellingerFunSimIntegrand f g p.1 p.2)

/-- Unfolding lemma for `hellingerFunSim`. -/
theorem hellingerFunSim_def (f g : FiniteDiscontFun01 X) : hellingerFunSim f g =
    sSup (Set.range fun p : Diff01 × Diff01 => hellingerFunSimIntegrand f g p.1 p.2) := by rfl

/-- The generalized similarity integral for a kernel $C : Y \to Y \to \mathbb{R}$ and
functions $f, g : \mathbb{R} \to Y$ at $\alpha, \beta \in \mathrm{Diff}([0, 1])$. -/
noncomputable def generalFunSimIntegrand {Y : Type*} (C : Y → Y → ℝ) (f g : ℝ → Y)
    (α β : Diff01) : ℝ :=
  ∫ τ in (0 : ℝ)..1, C (f (α τ)) (g (β τ)) * Real.sqrt (α.deriv01 τ) * Real.sqrt (β.deriv01 τ)

/-- Unfolding lemma for `generalFunSimIntegrand`. -/
theorem generalFunSimIntegrand_def {Y : Type*} (C : Y → Y → ℝ) (f g : ℝ → Y) (α β : Diff01) :
    generalFunSimIntegrand C f g α β = ∫ τ in (0 : ℝ)..1,
      C (f (α τ)) (g (β τ)) * Real.sqrt (α.deriv01 τ) * Real.sqrt (β.deriv01 τ) := by rfl

/-- The generalized similarity coefficient $K_C(f, g)$ for $C : Y \to Y \to \mathbb{R}$. -/
noncomputable def generalFunSim {Y : Type*} (C : Y → Y → ℝ) (f g : ℝ → Y) : ℝ :=
  sSup (Set.range fun p : Diff01 × Diff01 => generalFunSimIntegrand C f g p.1 p.2)

/-- Unfolding lemma for `generalFunSim`. -/
theorem generalFunSim_def {Y : Type*} (C : Y → Y → ℝ) (f g : ℝ → Y) : generalFunSim C f g =
    sSup (Set.range fun p : Diff01 × Diff01 => generalFunSimIntegrand C f g p.1 p.2) := by rfl

/-- Specialization of `generalFunSimIntegrand` to $C(x, y) = \exp(-\rho(x, y))$. -/
theorem generalFunSimIntegrand_exp_eq_hellingerFunSimIntegrand
    (f g : FiniteDiscontFun01 X) (α β : Diff01) :
    generalFunSimIntegrand (fun x y : X => Real.exp (-dist x y)) f g α β =
      hellingerFunSimIntegrand f g α β := by rfl

/-- Specialization of `generalFunSim` to $C(x, y) = \exp(-\rho(x, y))$. -/
theorem generalFunSim_exp_eq_hellingerFunSim (f g : FiniteDiscontFun01 X) :
    generalFunSim (fun x y : X => Real.exp (-dist x y)) f g = hellingerFunSim f g := by rfl

/-- Right-reparametrization invariance of `generalFunSimIntegrand`. -/
theorem generalFunSimIntegrand_comp_right {Y : Type*} (C : Y → Y → ℝ) (f g : ℝ → Y)
    (α β γ : Diff01) :
    generalFunSimIntegrand C f g (α * γ) (β * γ) = generalFunSimIntegrand C f g α β := by
  rw [generalFunSimIntegrand_def, generalFunSimIntegrand_def]
  set G : ℝ → ℝ :=
    fun s => C (f (α s)) (g (β s)) * Real.sqrt (α.deriv01 s) * Real.sqrt (β.deriv01 s)
  have hcongr : EqOn (fun τ => C (f ((α * γ) τ)) (g ((β * γ) τ)) *
      Real.sqrt ((α * γ).deriv01 τ) * Real.sqrt ((β * γ).deriv01 τ))
      (fun τ => (G ∘ γ) τ * γ.deriv01 τ) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]; intro τ hτ
    have hγτ := γ.mapsTo_Icc hτ; dsimp [G, Function.comp_def]
    rw [Diff01.deriv01_mul α γ hτ, Diff01.deriv01_mul β γ hτ,
        Real.sqrt_mul (α.deriv01_nonneg hγτ), Real.sqrt_mul (β.deriv01_nonneg hγτ)]
    have hsq := Real.mul_self_sqrt (γ.deriv01_nonneg hτ)
    linear_combination (C (f (α (γ τ))) (g (β (γ τ))) *
      Real.sqrt (α.deriv01 (γ τ)) * Real.sqrt (β.deriv01 (γ τ))) * hsq
  rw [integral_congr hcongr]
  have hsub := integral_comp_mul_deriv_of_deriv_nonneg (a := (0 : ℝ)) (b := 1) (g := G)
    γ.continuous.continuousOn
    (fun t ht => by
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at ht
      exact (γ.hasDerivWithinAt_deriv01 (Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2))
    (fun t ht => γ.deriv01_nonneg (Ioo_subset_Icc_self (by simpa using ht)))
  rw [hsub, γ.map_zero, γ.map_one]

/-- Right-reparametrization invariance of `hellingerFunSimIntegrand`. -/
theorem hellingerFunSimIntegrand_comp_right (f g : FiniteDiscontFun01 X) (α β γ : Diff01) :
    hellingerFunSimIntegrand f g (α * γ) (β * γ) = hellingerFunSimIntegrand f g α β :=
  generalFunSimIntegrand_comp_right (fun x y : X => Real.exp (-dist x y)) f g α β γ

/-- Reduction of `generalFunSimIntegrand` to $\beta = 1$. -/
theorem generalFunSimIntegrand_eq_mul_inv_one {Y : Type*} (C : Y → Y → ℝ) (f g : ℝ → Y)
    (α β : Diff01) :
    generalFunSimIntegrand C f g α β = generalFunSimIntegrand C f g (α * β⁻¹) 1 := by
  rw [← generalFunSimIntegrand_comp_right C f g (α * β⁻¹) 1 β, inv_mul_cancel_right, one_mul]

/-- Reduction of `hellingerFunSimIntegrand` to $\beta = 1$. -/
theorem hellingerFunSimIntegrand_eq_mul_inv_one (f g : FiniteDiscontFun01 X) (α β : Diff01) :
    hellingerFunSimIntegrand f g α β = hellingerFunSimIntegrand f g (α * β⁻¹) 1 :=
  generalFunSimIntegrand_eq_mul_inv_one (fun x y : X => Real.exp (-dist x y)) f g α β

/-- Evaluation of `generalFunSimIntegrand` when $\beta = 1$. -/
theorem generalFunSimIntegrand_one_right {Y : Type*} (C : Y → Y → ℝ) (f g : ℝ → Y)
    (α : Diff01) : generalFunSimIntegrand C f g α 1 =
      ∫ τ in (0 : ℝ)..1, C (f (α τ)) (g τ) * Real.sqrt (α.deriv01 τ) := by
  rw [generalFunSimIntegrand_def]; refine integral_congr fun τ hτ => ?_
  rw [uIcc_of_le zero_le_one] at hτ
  rw [Diff01.one_apply, Diff01.deriv01_one hτ, Real.sqrt_one, mul_one]

/-- Evaluation of `hellingerFunSimIntegrand` when $\beta = 1$. -/
theorem hellingerFunSimIntegrand_one_right (f g : FiniteDiscontFun01 X) (α : Diff01) :
    hellingerFunSimIntegrand f g α 1 =
      ∫ τ in (0 : ℝ)..1, Real.exp (-dist (f (α τ)) (g τ)) * Real.sqrt (α.deriv01 τ) :=
  generalFunSimIntegrand_one_right (fun x y : X => Real.exp (-dist x y)) f g α

/-- One-sided formula for $K_C(f, g)$. -/
theorem generalFunSim_eq_sup_one {Y : Type*} (C : Y → Y → ℝ) (f g : ℝ → Y) :
    generalFunSim C f g = sSup (Set.range fun α : Diff01 =>
      ∫ τ in (0 : ℝ)..1, C (f (α τ)) (g τ) * Real.sqrt (α.deriv01 τ)) := by
  rw [generalFunSim_def]; congr 1; ext y
  simp only [mem_range, Prod.exists, ← generalFunSimIntegrand_one_right]
  exact ⟨fun ⟨α, β, h⟩ => ⟨α * β⁻¹, by rw [← generalFunSimIntegrand_eq_mul_inv_one, h]⟩,
    fun ⟨α, h⟩ => ⟨α, 1, h⟩⟩

/-- One-sided formula for $K(f, g)$. -/
theorem hellingerFunSim_eq_sup_one (f g : FiniteDiscontFun01 X) :
    hellingerFunSim f g = sSup (Set.range fun α : Diff01 =>
      ∫ τ in (0 : ℝ)..1, Real.exp (-dist (f (α τ)) (g τ)) * Real.sqrt (α.deriv01 τ)) :=
  generalFunSim_eq_sup_one (fun x y : X => Real.exp (-dist x y)) f g

/-! ### Properties of the generalized similarity coefficient $K_C(f, g)$ -/

/-- Symmetry of `generalFunSimIntegrand` when $C$ is symmetric. -/
theorem generalFunSimIntegrand_comm {Y : Type*} (C : Y → Y → ℝ) (f g : ℝ → Y)
    (α β : Diff01) (hC : ∀ x y, C x y = C y x) :
    generalFunSimIntegrand C f g α β = generalFunSimIntegrand C g f β α := by
  rw [generalFunSimIntegrand_def, generalFunSimIntegrand_def]; congr 1; ext τ; rw [hC]; ring

/-- Symmetry of `generalFunSim` when $C$ is symmetric: $K_C(f, g) = K_C(g, f)$. -/
theorem generalFunSim_comm {Y : Type*} (C : Y → Y → ℝ) (f g : ℝ → Y)
    (hC : ∀ x y, C x y = C y x) : generalFunSim C f g = generalFunSim C g f := by
  rw [generalFunSim_def, generalFunSim_def]; congr 1; ext y; simp only [mem_range, Prod.exists]
  exact ⟨fun ⟨α, β, h⟩ => ⟨β, α, by rw [← generalFunSimIntegrand_comm C f g α β hC, h]⟩,
    fun ⟨β, α, h⟩ => ⟨α, β, by rw [generalFunSimIntegrand_comm C f g α β hC, h]⟩⟩

/-- Non-negativity of `generalFunSimIntegrand` when $0 \le C$. -/
theorem generalFunSimIntegrand_nonneg {Y : Type*} (C : Y → Y → ℝ) (f g : ℝ → Y)
    (α β : Diff01) (hC : ∀ x y, 0 ≤ C x y) : 0 ≤ generalFunSimIntegrand C f g α β := by
  rw [generalFunSimIntegrand_def]
  by_cases hint : IntervalIntegrable
      (fun τ => C (f (α τ)) (g (β τ)) * Real.sqrt (α.deriv01 τ) * Real.sqrt (β.deriv01 τ))
      volume 0 1
  · exact intervalIntegral.integral_nonneg zero_le_one fun _ _ =>
      mul_nonneg (mul_nonneg (hC _ _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  · rw [intervalIntegral.integral_undef hint]

/-- Non-negativity of `generalFunSim` when $0 \le C$: $0 \le K_C(f, g)$. -/
theorem generalFunSim_nonneg {Y : Type*} (C : Y → Y → ℝ) (f g : ℝ → Y)
    (hC : ∀ x y, 0 ≤ C x y) : 0 ≤ generalFunSim C f g := by
  rw [generalFunSim_def]
  exact Real.sSup_nonneg (by
    rintro _ ⟨⟨α, β⟩, rfl⟩; exact generalFunSimIntegrand_nonneg C f g α β hC)

/-- When $C \le 1$, `generalFunSimIntegrand C f g α β ≤ hellingerSim α β`. -/
theorem generalFunSimIntegrand_le_hellingerSim {Y : Type*} (C : Y → Y → ℝ) (f g : ℝ → Y)
    (α β : Diff01) (hC : ∀ x y, C x y ≤ 1) :
    generalFunSimIntegrand C f g α β ≤ hellingerSim α β := by
  rw [generalFunSimIntegrand_def, hellingerSim_def]
  by_cases hint : IntervalIntegrable
      (fun τ => C (f (α τ)) (g (β τ)) * Real.sqrt (α.deriv01 τ) * Real.sqrt (β.deriv01 τ))
      volume 0 1
  · refine integral_mono_on zero_le_one hint (ContinuousOn.intervalIntegrable ?_) fun τ _ => ?_
    · rw [uIcc_of_le zero_le_one]
      exact (Real.continuous_sqrt.comp_continuousOn α.continuousOn_deriv01).mul
        (Real.continuous_sqrt.comp_continuousOn β.continuousOn_deriv01)
    · rw [mul_assoc]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hC _ _)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · rw [intervalIntegral.integral_undef hint, ← hellingerSim_def]; exact hellingerSim_nonneg α β

/-- When $C \le 1$, `generalFunSimIntegrand C f g α β ≤ 1`. -/
theorem generalFunSimIntegrand_le_one {Y : Type*} (C : Y → Y → ℝ) (f g : ℝ → Y)
    (α β : Diff01) (hC : ∀ x y, C x y ≤ 1) : generalFunSimIntegrand C f g α β ≤ 1 :=
  le_trans (generalFunSimIntegrand_le_hellingerSim C f g α β hC) (hellingerSim_le_one α β)

/-- When $C \le 1$, the range of `generalFunSimIntegrand C f g` is bounded above by $1$. -/
theorem bddAbove_range_generalFunSimIntegrand {Y : Type*} (C : Y → Y → ℝ) (f g : ℝ → Y)
    (hC : ∀ x y, C x y ≤ 1) :
    BddAbove (Set.range fun p : Diff01 × Diff01 => generalFunSimIntegrand C f g p.1 p.2) :=
  ⟨1, by rintro _ ⟨⟨α, β⟩, rfl⟩; exact generalFunSimIntegrand_le_one C f g α β hC⟩

/-- When $C \le 1$, `generalFunSimIntegrand C f g α β ≤ generalFunSim C f g`. -/
theorem generalFunSimIntegrand_le_generalFunSim {Y : Type*} (C : Y → Y → ℝ) (f g : ℝ → Y)
    (α β : Diff01) (hC : ∀ x y, C x y ≤ 1) :
    generalFunSimIntegrand C f g α β ≤ generalFunSim C f g :=
  le_csSup (bddAbove_range_generalFunSimIntegrand C f g hC) ⟨(α, β), rfl⟩

/-- When $C \le 1$, $K_C(f, g) \le 1$. -/
theorem generalFunSim_le_one {Y : Type*} (C : Y → Y → ℝ) (f g : ℝ → Y)
    (hC : ∀ x y, C x y ≤ 1) : generalFunSim C f g ≤ 1 := by
  rw [generalFunSim_def]
  refine csSup_le ⟨generalFunSimIntegrand C f g 1 1, ⟨(1, 1), rfl⟩⟩ ?_
  rintro _ ⟨⟨α, β⟩, rfl⟩; exact generalFunSimIntegrand_le_one C f g α β hC

/-- When $C \le 1$ and $C(x, x) = 1$ for all $x$, $K_C(f, f) = 1$. -/
theorem generalFunSim_self {Y : Type*} (C : Y → Y → ℝ) (f : ℝ → Y)
    (hC_le : ∀ x y, C x y ≤ 1) (hC_self : ∀ x, C x x = 1) : generalFunSim C f f = 1 := by
  apply le_antisymm (generalFunSim_le_one C f f hC_le)
  have h1 : generalFunSimIntegrand C f f 1 1 = 1 := by
    rw [generalFunSimIntegrand_one_right]
    have hcongr : EqOn (fun τ => C (f ((1 : Diff01) τ)) (f τ) * Real.sqrt ((1 : Diff01).deriv01 τ))
        (fun _ => (1 : ℝ)) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]; intro τ hτ; dsimp only
      rw [Diff01.one_apply, hC_self, Diff01.deriv01_one hτ, Real.sqrt_one, mul_one]
    rw [integral_congr hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  rw [← h1]; exact generalFunSimIntegrand_le_generalFunSim C f f 1 1 hC_le

private lemma exists_mem_Ioo_grid {n : ℕ} (G : TimeGrid n) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hnot : t ∉ Set.range G.pts) :
    ∃ i : Fin n, t ∈ Ioo (G.pts i.castSucc) (G.pts i.succ) := by
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun k => G.pts k < t
  have hS : S.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simpa [G.pts_zero] using ht.1⟩⟩
  let k₀ := S.max' hS
  have hk₀ : G.pts k₀ < t := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hk₀_lt : k₀ < Fin.last n := by
    by_contra hge
    rw [le_antisymm k₀.le_last (not_lt.mp hge), G.pts_last] at hk₀; linarith [ht.2]
  let iFin : Fin n := ⟨k₀.val, hk₀_lt⟩
  have hsucc_not : ¬ G.pts iFin.succ < t := fun hmem =>
    not_le_of_gt (show k₀ < iFin.succ from Nat.lt_succ_self k₀.val)
      (Finset.le_max' S iFin.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩))
  exact ⟨iFin, hk₀, lt_of_le_of_ne (not_lt.mp hsucc_not) fun h => hnot ⟨iFin.succ, h.symm⟩⟩

/-- For any piecewise constant time series `tsF` and `tsG`, any kernel `C : Y → Y → ℝ`, and any
$\alpha, \beta \in \mathrm{Diff}([0, 1])$, the generalized similarity integrand is
interval-integrable on $[0, 1]$. -/
theorem TimeSeries.intervalIntegrable_generalFunSimIntegrand {Y : Type*} {n m : ℕ}
    (tsF : TimeSeries Y n) (tsG : TimeSeries Y m) (C : Y → Y → ℝ) (α β : Diff01) :
    IntervalIntegrable (fun τ => C (tsF.eval (α τ)) (tsG.eval (β τ)) *
      Real.sqrt (α.deriv01 τ) * Real.sqrt (β.deriv01 τ)) volume 0 1 := by
  classical
  set D : Set ℝ :=
    {(0 : ℝ), 1} ∪ (α ⁻¹' Set.range tsF.grid.pts) ∪ (β ⁻¹' Set.range tsG.grid.pts)
  have hD : D.Finite := (((finite_singleton (1 : ℝ)).insert 0).union
    ((Set.finite_range _).preimage α.injective.injOn)).union
    ((Set.finite_range _).preimage β.injective.injOn)
  have hcsα := Real.continuous_sqrt.comp_continuousOn α.continuousOn_deriv01
  have hcsβ := Real.continuous_sqrt.comp_continuousOn β.continuousOn_deriv01
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcsα.mul hcsβ)
  have hM₀_nn : 0 ≤ M₀ := le_trans (norm_nonneg _) (hM₀ 0 ⟨le_refl 0, zero_le_one⟩)
  let p₀ : Fin n × Fin m := (⟨0, tsF.grid.pos⟩, ⟨0, tsG.grid.pos⟩)
  let S := Finset.univ.image (fun p : Fin n × Fin m => |C (tsF.val p.1) (tsG.val p.2)|)
  set K := S.max' ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ p₀)⟩
  have hK_bound : ∀ i j, |C (tsF.val i) (tsG.val j)| ≤ K := fun i j =>
    Finset.le_max' S _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))
  have hK_nn : 0 ≤ K := le_trans (abs_nonneg _) (hK_bound p₀.1 p₀.2)
  have hsub : ∀ τ ∈ Icc (0 : ℝ) 1 \ D, ∃ (i : Fin n) (j : Fin m),
      α τ ∈ Ioo (tsF.grid.pts i.castSucc) (tsF.grid.pts i.succ) ∧
      β τ ∈ Ioo (tsG.grid.pts j.castSucc) (tsG.grid.pts j.succ) := fun τ hτ => by
    have hnot := hτ.2
    simp only [D, mem_union, mem_insert_iff, mem_singleton_iff, mem_preimage, not_or] at hnot
    have hIoo : ∀ γ : Diff01, γ τ ∈ Ioo (0 : ℝ) 1 := fun γ =>
      ⟨γ.map_zero ▸ γ.strictMono (lt_of_le_of_ne hτ.1.1 (Ne.symm hnot.1.1.1)),
       γ.map_one ▸ γ.strictMono (lt_of_le_of_ne hτ.1.2 hnot.1.1.2)⟩
    obtain ⟨i, hi⟩ := exists_mem_Ioo_grid tsF.grid (hIoo α) hnot.1.2
    obtain ⟨j, hj⟩ := exists_mem_Ioo_grid tsG.grid (hIoo β) hnot.2
    exact ⟨i, j, hi, hj⟩
  let F₀ : ℝ → ℝ := fun τ => if τ ∈ D then 0 else
    C (tsF.eval (α τ)) (tsG.eval (β τ)) * Real.sqrt (α.deriv01 τ) * Real.sqrt (β.deriv01 τ)
  have hF₀ : IntervalIntegrable F₀ volume 0 1 := by
    refine intervalIntegrable_of_finite_discontinuities_of_bounded hD (fun τ hτ => ?_)
      (M := K * M₀) (fun τ hτ => ?_)
    · obtain ⟨i, j, hi, hj⟩ := hsub τ hτ
      have hev : F₀ =ᶠ[𝓝[Icc 0 1] τ] fun s => C (tsF.val i) (tsG.val j) *
          Real.sqrt (α.deriv01 s) * Real.sqrt (β.deriv01 s) := by
        refine nhdsWithin_le_nhds ?_
        filter_upwards [hD.isClosed.isOpen_compl.mem_nhds hτ.2,
          α.continuous.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hi.1 hi.2),
          β.continuous.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hj.1 hj.2)]
          with s hsD hsα hsβ
        dsimp only [F₀]; rw [ite_eq_right_iff.mpr fun h => (hsD h).elim,
          tsF.eval_of_mem_Ioo i hsα, tsG.eval_of_mem_Ioo j hsβ]
      exact ((continuousWithinAt_const.mul (hcsα τ hτ.1)).mul
        (hcsβ τ hτ.1)).congr_of_eventuallyEq hev (by
          dsimp only [F₀]; rw [ite_eq_right_iff.mpr fun h => (hτ.2 h).elim,
            tsF.eval_of_mem_Ioo i hi, tsG.eval_of_mem_Ioo j hj]; rfl)
    · dsimp only [F₀]; split_ifs with hτD
      · rw [norm_zero]; exact mul_nonneg hK_nn hM₀_nn
      · obtain ⟨i, j, hi, hj⟩ := hsub τ ⟨hτ, hτD⟩
        rw [tsF.eval_of_mem_Ioo i hi, tsG.eval_of_mem_Ioo j hj]
        have hsqrt_nn : 0 ≤ Real.sqrt (α.deriv01 τ) * Real.sqrt (β.deriv01 τ) :=
          mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg hsqrt_nn]
        exact mul_le_mul (hK_bound i j)
          (by simpa [Real.norm_of_nonneg hsqrt_nn] using hM₀ τ hτ) hsqrt_nn hK_nn
  refine hF₀.congr_ae ?_
  rw [uIoc_of_le zero_le_one, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc, ae_iff]
  refine measure_mono_null (fun τ hτ => ?_) (hD.measure_zero volume)
  by_contra hnot; apply hτ; intro _; dsimp only [F₀]
  exact ite_eq_right_iff.mpr fun h => (hnot h).elim

/-! ### Properties of the similarity coefficient $K(f, g)$ (Lemma 7) -/

/-- Symmetry of `hellingerFunSimIntegrand` under swapping $(f, g)$ and $(\alpha, \beta)$. -/
theorem hellingerFunSimIntegrand_comm (f g : FiniteDiscontFun01 X) (α β : Diff01) :
    hellingerFunSimIntegrand f g α β = hellingerFunSimIntegrand g f β α :=
  generalFunSimIntegrand_comm (fun x y : X => Real.exp (-dist x y)) f g α β
    fun x y => by rw [dist_comm]

/-- Symmetry of `hellingerFunSim`: $K(f, g) = K(g, f)$. -/
theorem hellingerFunSim_comm (f g : FiniteDiscontFun01 X) :
    hellingerFunSim f g = hellingerFunSim g f :=
  generalFunSim_comm (fun x y : X => Real.exp (-dist x y)) f g fun x y => by rw [dist_comm]

/-- `hellingerFunSimIntegrand f g α β ≤ hellingerSim α β`. -/
theorem hellingerFunSimIntegrand_le_hellingerSim (f g : FiniteDiscontFun01 X) (α β : Diff01) :
    hellingerFunSimIntegrand f g α β ≤ hellingerSim α β :=
  generalFunSimIntegrand_le_hellingerSim (fun x y : X => Real.exp (-dist x y)) f g α β
    fun _ _ => Real.exp_le_one_iff.mpr (neg_nonpos.mpr dist_nonneg)

/-- `hellingerFunSimIntegrand f g α β ≤ 1`. -/
theorem hellingerFunSimIntegrand_le_one (f g : FiniteDiscontFun01 X) (α β : Diff01) :
    hellingerFunSimIntegrand f g α β ≤ 1 :=
  le_trans (hellingerFunSimIntegrand_le_hellingerSim f g α β) (hellingerSim_le_one α β)

/-- The range of `hellingerFunSimIntegrand f g` is bounded above by $1$. -/
theorem bddAbove_range_hellingerFunSimIntegrand (f g : FiniteDiscontFun01 X) :
    BddAbove (Set.range fun p : Diff01 × Diff01 => hellingerFunSimIntegrand f g p.1 p.2) :=
  ⟨1, by rintro _ ⟨⟨α, β⟩, rfl⟩; exact hellingerFunSimIntegrand_le_one f g α β⟩

/-- `hellingerFunSimIntegrand f g α β ≤ hellingerFunSim f g`. -/
theorem hellingerFunSimIntegrand_le_hellingerFunSim (f g : FiniteDiscontFun01 X)
    (α β : Diff01) : hellingerFunSimIntegrand f g α β ≤ hellingerFunSim f g :=
  le_csSup (bddAbove_range_hellingerFunSimIntegrand f g) ⟨(α, β), rfl⟩

/-- Upper bound $K(f, g) \le 1$. -/
theorem hellingerFunSim_le_one (f g : FiniteDiscontFun01 X) : hellingerFunSim f g ≤ 1 :=
  generalFunSim_le_one (fun x y : X => Real.exp (-dist x y)) f g fun _ _ =>
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr dist_nonneg)

/-- Strict positivity $0 < K(f, g)$. -/
theorem hellingerFunSim_pos (f g : FiniteDiscontFun01 X) : 0 < hellingerFunSim f g := by
  obtain ⟨L, _, hL⟩ := f.exists_pos_dist_le g
  have hconst : (∫ _ in (0 : ℝ)..1, Real.exp (-L)) = Real.exp (-L) := by simp
  have hle : Real.exp (-L) ≤ hellingerFunSimIntegrand f g 1 1 := by
    rw [← hconst, hellingerFunSimIntegrand_def]
    refine integral_mono_on zero_le_one intervalIntegrable_const
      (intervalIntegrable_hellingerFunSim f g 1 1) fun τ hτ => ?_
    rw [Diff01.one_apply, Diff01.deriv01_one hτ, Real.sqrt_one, mul_one, mul_one,
        Real.exp_le_exp, neg_le_neg_iff]
    exact hL τ hτ
  exact lt_of_lt_of_le (Real.exp_pos (-L))
    (le_trans hle (hellingerFunSimIntegrand_le_hellingerFunSim f g 1 1))

/-- Non-negativity $0 \le K(f, g)$. -/
theorem hellingerFunSim_nonneg (f g : FiniteDiscontFun01 X) : 0 ≤ hellingerFunSim f g :=
  le_of_lt (hellingerFunSim_pos f g)

/-- For any $f \in C([0, 1], X)$, $K(f, f) = 1$. -/
@[simp] theorem hellingerFunSim_self (f : FiniteDiscontFun01 X) : hellingerFunSim f f = 1 :=
  generalFunSim_self (fun x y : X => Real.exp (-dist x y)) f
    (fun _ _ => Real.exp_le_one_iff.mpr (neg_nonpos.mpr dist_nonneg)) (fun _ => by simp)

private theorem sub_apply_le_of_one_sub_hellingerSim_le (α : Diff01) {r : ℝ} (hr : 0 < r)
    (hC : 1 - hellingerSim α 1 ≤ r ^ 2 / 8) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) : a - α a ≤ r ∧ α b - b ≤ r := by
  have hne : r ≠ 0 := ne_of_gt hr
  have hsq_int : IntervalIntegrable (fun s => (Real.sqrt (α.deriv01 s) - 1) ^ 2) volume 0 1 :=
    (((Real.continuous_sqrt.comp_continuousOn α.continuousOn_deriv01).sub
      continuousOn_const).pow 2).intervalIntegrable_of_Icc zero_le_one
  have hsq_total :
      (∫ s in (0 : ℝ)..1, (Real.sqrt (α.deriv01 s) - 1) ^ 2) = 2 * (1 - hellingerSim α 1) := by
    rw [← integral_sub_sqrt_deriv01_sq α 1]; refine integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs; rw [Diff01.deriv01_one hs, Real.sqrt_one]
  have hderiv_int : IntervalIntegrable α.deriv01 volume 0 1 :=
    α.continuousOn_deriv01.intervalIntegrable_of_Icc zero_le_one
  have hbound : ∀ u v, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 → u ≤ v →
      (v - u) - (α v - α u) ≤ r := fun u v hu hv huv => by
    have huv_sub : uIcc u v ⊆ uIcc 0 1 := by
      rw [uIcc_of_le huv, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hu.1 hv.2
    have h0u_sub : uIcc (0 : ℝ) u ⊆ uIcc 0 1 := by
      rw [uIcc_of_le hu.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hu.2
    have hderiv_uv : (∫ s in u..v, α.deriv01 s) = α v - α u := by
      have hadd := integral_add_adjacent_intervals
        (hderiv_int.mono_set h0u_sub) (hderiv_int.mono_set huv_sub)
      rw [integral_deriv01_eq_apply α hu, integral_deriv01_eq_apply α hv] at hadd; linarith
    have hmono : (∫ s in u..v, (1 - α.deriv01 s)) ≤
        ∫ s in u..v, ((2 / r) * (Real.sqrt (α.deriv01 s) - 1) ^ 2 + r / 2) := by
      refine integral_mono_on huv
        ((intervalIntegrable_const (c := (1 : ℝ))).sub (hderiv_int.mono_set huv_sub))
        (((hsq_int.mono_set huv_sub).const_mul (2 / r)).add (intervalIntegrable_const (c := r / 2)))
        fun s hs => ?_
      set u₀ := Real.sqrt (α.deriv01 s)
      have hu2 := Real.sq_sqrt (α.deriv01_nonneg ⟨le_trans hu.1 hs.1, le_trans hs.2 hv.2⟩)
      have hid : (2 / r) * (u₀ - 1) ^ 2 + r / 2 - (1 - u₀ ^ 2) =
          (u₀ - 1) ^ 2 + (r / 2) * (1 - (2 / r) * (1 - u₀)) ^ 2 := by field_simp; ring
      have hnn := add_nonneg (sq_nonneg (u₀ - 1))
        (mul_nonneg (by linarith : 0 ≤ r / 2) (sq_nonneg (1 - (2 / r) * (1 - u₀))))
      linarith
    rw [integral_sub intervalIntegrable_const (hderiv_int.mono_set huv_sub),
        intervalIntegral.integral_const, smul_eq_mul, mul_one, hderiv_uv,
        integral_add ((hsq_int.mono_set huv_sub).const_mul (2 / r)) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hsq_le : (∫ s in u..v, (Real.sqrt (α.deriv01 s) - 1) ^ 2) ≤ 2 * (r ^ 2 / 8) := by
      have hm := integral_mono_interval hu.1 huv hv.2 (Eventually.of_forall fun _ => sq_nonneg _)
        hsq_int
      rw [hsq_total] at hm; linarith
    have h1 := mul_le_mul_of_nonneg_left hsq_le (div_nonneg zero_le_two hr.le)
    have h2 : (2 / r) * (2 * (r ^ 2 / 8)) = r / 2 := by field_simp; ring
    nlinarith [hu.1, hv.2, hr]
  refine ⟨by simpa [α.map_zero] using hbound 0 a ⟨le_refl 0, zero_le_one⟩ ha ha.1, ?_⟩
  have h := hbound b 1 hb ⟨zero_le_one, le_refl 1⟩ hb.2; rw [α.map_one] at h; linarith

private theorem hellingerFunSim_lt_one_of_ne_at_cont_pt (f g : FiniteDiscontFun01 X)
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Ioo (0 : ℝ) 1)
    (hcf : ContinuousWithinAt f (Icc 0 1) τ₀) (hcg : ContinuousWithinAt g (Icc 0 1) τ₀)
    (hne : f τ₀ ≠ g τ₀) : hellingerFunSim f g < 1 := by
  set δ₀ := dist (f τ₀) (g τ₀)
  have hδ₀ : 0 < δ₀ := dist_pos.mpr hne
  obtain ⟨ε₁, hε₁, hballf⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp (hcf.continuousAt (Icc_mem_nhds hτ₀.1 hτ₀.2)) (δ₀ / 3) (by linarith))
  obtain ⟨ε₂, hε₂, hballg⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp (hcg.continuousAt (Icc_mem_nhds hτ₀.1 hτ₀.2)) (δ₀ / 3) (by linarith))
  set r := min (min (ε₁ / 3) (ε₂ / 2)) (min (τ₀ / 2) ((1 - τ₀) / 2))
  have hr : 0 < r := lt_min (lt_min (by linarith) (by linarith))
    (lt_min (by linarith [hτ₀.1]) (by linarith [hτ₀.2]))
  have hr_ε₁ : r ≤ ε₁ / 3 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hr_ε₂ : r ≤ ε₂ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hr_τ₀ : r ≤ τ₀ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr_one : r ≤ (1 - τ₀) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  set a := τ₀ - r; set b := τ₀ + r
  have ha : a ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hb : b ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  set η := Real.oneSubExpNeg (δ₀ / 3)
  have hη_pos := Real.oneSubExpNeg_pos (show 0 < δ₀ / 3 by linarith)
  have hη_lt := Real.oneSubExpNeg_lt_one (δ₀ / 3)
  suffices hle : hellingerFunSim f g ≤ max (1 - r ^ 2 / 8) (1 - η * r) from
    lt_of_le_of_lt hle (max_lt_iff.mpr ⟨by nlinarith, by nlinarith⟩)
  rw [hellingerFunSim_eq_sup_one]; refine csSup_le ⟨_, ⟨1, rfl⟩⟩ ?_
  rintro _ ⟨α, rfl⟩; dsimp only; rw [← hellingerFunSimIntegrand_one_right]
  by_cases hC : 1 - hellingerSim α 1 ≤ r ^ 2 / 8
  · obtain ⟨ha_bound, hb_bound⟩ := sub_apply_le_of_one_sub_hellingerSim_le α hr hC ha hb
    set E : ℝ → ℝ := fun t => Real.exp (-dist (f (α t)) (g t)) * Real.sqrt (α.deriv01 t)
    set U : ℝ → ℝ := fun t => (1 + α.deriv01 t) / 2
    have hE_int : IntervalIntegrable E volume 0 1 := by
      refine (intervalIntegrable_hellingerFunSim f g α 1).congr ?_
      rw [uIoc_of_le zero_le_one]; intro t ht; dsimp [E]
      rw [Diff01.deriv01_one (Ioc_subset_Icc_self ht), Real.sqrt_one, mul_one]
    have hU_int : IntervalIntegrable U volume 0 1 :=
      ((continuousOn_const.add α.continuousOn_deriv01).div_const 2).intervalIntegrable_of_Icc
        zero_le_one
    have hU_total : (∫ t in (0 : ℝ)..1, U t) = 1 := by
      have h1 : (∫ t in (0 : ℝ)..1, (1 + α.deriv01 t)) = 2 := by
        rw [integral_add intervalIntegrable_const
            (α.continuousOn_deriv01.intervalIntegrable_of_Icc zero_le_one),
          intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
          integral_deriv01_eq_one α]; norm_num
      dsimp [U]; rw [intervalIntegral.integral_div, h1, div_self two_ne_zero]
    have hUE_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ U t - E t := fun t ht => by
      dsimp [U, E]; set u := Real.sqrt (α.deriv01 t)
      have hu2 := (Real.sq_sqrt (α.deriv01_nonneg ht)).symm
      have h1 : Real.exp (-dist (f (α t)) (g t)) * u ≤ u :=
        mul_le_of_le_one_left (Real.sqrt_nonneg _)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr dist_nonneg))
      have h2 : (1 + α.deriv01 t) / 2 - u = (1 - u) ^ 2 / 2 := by rw [hu2]; ring
      linarith [div_nonneg (sq_nonneg (1 - u)) zero_le_two]
    have hUE_ab : ∀ t ∈ Icc a b, η / 2 ≤ U t - E t := fun t ht => by
      have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨le_trans ha.1 ht.1, le_trans ht.2 hb.2⟩
      set u := Real.sqrt (α.deriv01 t)
      have hu2 := (Real.sq_sqrt (α.deriv01_nonneg ht01)).symm
      have hdist_f : dist (f (α t)) (f τ₀) < δ₀ / 3 := hballf (by
        have := α.strictMono.monotone ht.1; have := α.strictMono.monotone ht.2
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
      have hdist_g : dist (g t) (g τ₀) < δ₀ / 3 :=
        hballg (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      have hdist_fg : δ₀ / 3 ≤ dist (f (α t)) (g t) := by
        have := dist_triangle (f τ₀) (f (α t)) (g t); have := dist_triangle (f τ₀) (g t) (g τ₀)
        rw [dist_comm (f τ₀) (f (α t))] at *; linarith
      have hexp_le : Real.exp (-dist (f (α t)) (g t)) ≤ 1 - η := by
        dsimp [η]; rw [Real.oneSubExpNeg_def, sub_sub_cancel, Real.exp_le_exp, neg_le_neg_iff]
        exact hdist_fg
      have hE_le := mul_le_mul_of_nonneg_right hexp_le (Real.sqrt_nonneg (α.deriv01 t))
      have hid : U t - η / 2 - (1 - η) * u =
          ((1 - η) / 2) * (1 - u) ^ 2 + (η / 2) * α.deriv01 t := by dsimp [U]; rw [hu2]; ring
      have hnn := add_nonneg (mul_nonneg (by linarith : 0 ≤ (1 - η) / 2) (sq_nonneg (1 - u)))
        (mul_nonneg (by linarith : 0 ≤ η / 2) (α.deriv01_nonneg ht01))
      linarith
    have hUE_int := hU_int.sub hE_int
    have hmono := integral_mono_on (by linarith : a ≤ b) intervalIntegrable_const
      (hUE_int.mono_set (by
        rw [uIcc_of_le (by linarith : a ≤ b), uIcc_of_le zero_le_one]
        exact Icc_subset_Icc ha.1 hb.2)) hUE_ab
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hsub_int := integral_mono_interval ha.1 (by linarith : a ≤ b) hb.2
      (by rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
          exact Eventually.of_forall fun t ht => hUE_nn t (Ioc_subset_Icc_self ht)) hUE_int
    rw [integral_sub hU_int hE_int, hU_total] at hsub_int
    have hba : (b - a) * (η / 2) = η * r := by dsimp [a, b]; ring
    exact le_trans (by linarith [hellingerFunSimIntegrand_one_right f g α]) (le_max_right _ _)
  · push Not at hC
    exact le_trans (le_trans (hellingerFunSimIntegrand_le_hellingerSim f g α 1) (by linarith))
      (le_max_left _ _)

/-- For $f, g \in C([0, 1], X)$, $K(f, g) = 1$ iff $f = g$ outside a finite subset of $[0, 1]$. -/
theorem hellingerFunSim_eq_one_iff_finite_ne (f g : FiniteDiscontFun01 X) :
    hellingerFunSim f g = 1 ↔ {τ ∈ Icc (0 : ℝ) 1 | f τ ≠ g τ}.Finite := by
  constructor
  · intro hK
    refine (((finite_singleton (1 : ℝ)).insert 0).union
      (f.finite_discontinuities.union g.finite_discontinuities)).subset fun τ₀ hτ₀ => ?_
    by_contra hnot
    simp only [mem_union, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq, not_or, not_and,
      Classical.not_not] at hnot
    have hIoo : τ₀ ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hτ₀.1.1 (Ne.symm hnot.1.1), lt_of_le_of_ne hτ₀.1.2 hnot.1.2⟩
    linarith [hellingerFunSim_lt_one_of_ne_at_cont_pt f g hIoo
      (hnot.2.1 hτ₀.1) (hnot.2.2 hτ₀.1) hτ₀.2]
  · intro hfin
    apply le_antisymm (hellingerFunSim_le_one f g)
    have h1 : hellingerFunSimIntegrand f g 1 1 = 1 := by
      rw [hellingerFunSimIntegrand_one_right]
      have hae : (fun τ => Real.exp (-dist (f ((1 : Diff01) τ)) (g τ)) *
          Real.sqrt ((1 : Diff01).deriv01 τ)) =ᶠ[ae (volume.restrict (uIoc 0 1))]
          fun _ => (1 : ℝ) := by
        rw [uIoc_of_le zero_le_one, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc, ae_iff]
        refine measure_mono_null (fun τ hτ => ?_) (hfin.measure_zero volume)
        simp only [mem_ofPred_eq] at hτ ⊢; push Not at hτ
        refine ⟨Ioc_subset_Icc_self hτ.1, fun hfg => hτ.2 ?_⟩
        rw [Diff01.one_apply, hfg, dist_self, neg_zero, Real.exp_zero,
            Diff01.deriv01_one (Ioc_subset_Icc_self hτ.1), Real.sqrt_one, mul_one]
      rw [integral_congr_ae_restrict hae]; simp
    rw [← h1]; exact hellingerFunSimIntegrand_le_hellingerFunSim f g 1 1

/-- For $f, g \in C([0, 1], X)$, $K(f, g) = 1$ iff $f = g$ almost everywhere on $[0, 1]$. -/
theorem hellingerFunSim_eq_one_iff_ae_eq (f g : FiniteDiscontFun01 X) :
    hellingerFunSim f g = 1 ↔ ∀ᵐ τ ∂(volume.restrict (Icc (0 : ℝ) 1)), f τ = g τ := by
  rw [hellingerFunSim_eq_one_iff_finite_ne, f.ae_eq_iff_finite_ne g]

/-- For $f, g \in C([0, 1], X)$, $K(f, g) = 1$ iff $f = g$ almost everywhere on $(0, 1)$. -/
theorem hellingerFunSim_eq_one_iff_ae_eq_Ioo (f g : FiniteDiscontFun01 X) :
    hellingerFunSim f g = 1 ↔ ∀ᵐ τ ∂(volume.restrict (Ioo (0 : ℝ) 1)), f τ = g τ := by
  rw [hellingerFunSim_eq_one_iff_ae_eq, Measure.restrict_congr_set Ioo_ae_eq_Icc]

end Papers.arxiv_2603_08807
