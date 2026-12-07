module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, Maximilian Siebel, "Lower
   Bounds for Nonparametric Estimation of Ordinary Differential Equations", arXiv:2407.14993 (v1),
   https://arxiv.org/abs/2407.14993v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14993.Kernels
public import Papers.arxiv_2407_14993.MasterTheorem

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Directional-Derivative Bump Prototypes and Regression Master Setup

Auxiliary definitions, prototype positivity results, scaled ball-covering assumption
`\assuRef{CoverScaled}`, and localized regression bump perturbations on `[0, R]^d` supporting the
nonparametric regression minimax lower bounds in `NonparamRegression.lean` (`arXiv:2407.14993v1`,
Appendix B.3 `\label{sec:nonparamreg}`).

## Main declarations

- `HasCoverScaled`, `scaledGrid1D`, `hasCoverScaled_scaledGrid1D`: scaled design-point ball-count
  assumption `\assuRef{CoverScaled}` on `[0, R]^d` and 1D regular grid witness.
- `scalarToFin1`, `regObs`, `dirDerivVec`: 1D Euclidean lift of scalar observations and
  directional derivatives.
- `iteratedDirDeriv_scaledBump`, `supNorm_dirDerivVec_bumpProto_pos`,
  `lpNorm_dirDerivVec_bumpProto_pos`: chain-rule scaling law and positivity of prototype
  directional-derivative norms over `UnitDirections d s`.
- `reg_pt_master`, `reg_sup_master`, `reg_lp_master`: localized master-theorem instantiations for
  pointwise, supremum, and `L^p([0, R]^d)` regression losses.
-/

public section

namespace Papers.arxiv_2407_14993

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal NNReal BigOperators Topology

/-! ### 1. Scaled covering assumption and regular grid witness -/

/-- Scaled ball-covering assumption `\assuRef{CoverScaled}` on `[0, R]^d`: `0 < R`, `0 < Ccvrsc`,
and every open ball `B(z, r)` (`z ∈ [0, R]^d`, `0 < r`) contains at most a
`max (1 / n) (Ccvrsc * (r / R) ^ d)` fraction of the design points `x : Fin n → ℝ^d`. -/
def HasCoverScaled {d n : ℕ} (R : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (Ccvrsc : ℝ) : Prop :=
  0 < R ∧ 0 < Ccvrsc ∧ ∀ z ∈ scaledCube d R, ∀ r > 0,
    ((Finset.univ.filter fun i : Fin n ↦ dist (x i) z < r).card : ℝ) / (n : ℝ) ≤
      max (1 / (n : ℝ)) (Ccvrsc * (r / R) ^ d)

lemma hasCoverScaled_def {d n : ℕ} (R : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (Ccvrsc : ℝ) :
    HasCoverScaled R x Ccvrsc = (0 < R ∧ 0 < Ccvrsc ∧ ∀ z ∈ scaledCube d R, ∀ r > 0,
      ((Finset.univ.filter fun i : Fin n ↦ dist (x i) z < r).card : ℝ) / (n : ℝ) ≤
        max (1 / (n : ℝ)) (Ccvrsc * (r / R) ^ d)) := by rfl

@[simp, grind =]
lemma hasCoverScaled_iff {d n : ℕ} {R : ℝ} {x : Fin n → EuclideanSpace ℝ (Fin d)} {Ccvrsc : ℝ} :
    HasCoverScaled R x Ccvrsc ↔ 0 < R ∧ 0 < Ccvrsc ∧ ∀ z ∈ scaledCube d R, ∀ r > 0,
      ((Finset.univ.filter fun i : Fin n ↦ dist (x i) z < r).card : ℝ) / (n : ℝ) ≤
        max (1 / (n : ℝ)) (Ccvrsc * (r / R) ^ d) := by rfl

/-- Positivity of `R` under `HasCoverScaled R x Ccvrsc`. -/
lemma HasCoverScaled.R_pos {d n : ℕ} {R : ℝ} {x : Fin n → EuclideanSpace ℝ (Fin d)} {Ccvrsc : ℝ}
    (h : HasCoverScaled R x Ccvrsc) : 0 < R := h.1

/-- Positivity of `Ccvrsc` under `HasCoverScaled R x Ccvrsc`. -/
lemma HasCoverScaled.Ccvrsc_pos {d n : ℕ} {R : ℝ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {Ccvrsc : ℝ} (h : HasCoverScaled R x Ccvrsc) : 0 < Ccvrsc := h.2.1

/-- Equidistant 1D design grid `x_i = (i / n) * R` in `scaledCube 1 R`. -/
def scaledGrid1D (n : ℕ) (R : ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin 1) :=
  ((i.1 : ℝ) / (n : ℝ) * R) • basisVec 0

lemma scaledGrid1D_def (n : ℕ) (R : ℝ) (i : Fin n) :
    scaledGrid1D n R i = ((i.1 : ℝ) / (n : ℝ) * R) • basisVec 0 := by rfl

@[simp, grind =]
lemma scaledGrid1D_ofLp (n : ℕ) (R : ℝ) (i : Fin n) :
    (scaledGrid1D n R i).ofLp 0 = (i.1 : ℝ) / (n : ℝ) * R := by simp [scaledGrid1D_def]

/-- Every point of `scaledGrid1D n R` (`0 ≤ R`) lies in `scaledCube 1 R`. -/
lemma scaledGrid1D_mem_scaledCube {n : ℕ} {R : ℝ} (hR : 0 ≤ R) (i : Fin n) :
    scaledGrid1D n R i ∈ scaledCube 1 R := by
  rw [mem_scaledCube_iff]; intro l; rw [Subsingleton.elim l 0, scaledGrid1D_ofLp]
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h ↦ by subst h; exact i.elim0)
  have hi_le : (i.1 : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast i.2.le)
  exact ⟨by positivity, by nlinarith⟩

/-- For `0 < n` and `0 < R`, the 1D regular grid `scaledGrid1D n R` satisfies `HasCoverScaled` with
constant `Ccvrsc = 4`. -/
theorem hasCoverScaled_scaledGrid1D {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R) :
    HasCoverScaled R (scaledGrid1D n R) 4 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨hR, by norm_num, fun z _ r hr ↦ ?_⟩
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ dist (scaledGrid1D n R i) z < r
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp only [S] at hS; rw [hS, Finset.card_empty, Nat.cast_zero, zero_div]
    exact le_trans (by positivity) (le_max_left _ _)
  · let iMin := S.min' hS; let iMax := S.max' hS
    have hle_nat : iMin.1 ≤ iMax.1 := Fin.le_def.mp (S.min'_le iMax (S.max'_mem hS))
    have hcard_le : S.card ≤ iMax.1 - iMin.1 + 1 := by
      have h1 : S.card ≤ (Finset.Icc iMin.1 iMax.1).card :=
        Finset.card_le_card_of_injOn Fin.val (fun i hi ↦ Finset.mem_Icc.mpr
          ⟨Fin.le_def.mp (S.min'_le i hi), Fin.le_def.mp (S.le_max' i hi)⟩)
          fun _ _ _ _ h ↦ Fin.ext h
      exact h1.trans (by simp; omega)
    have hdist : dist (scaledGrid1D n R iMax) (scaledGrid1D n R iMin) < 2 * r :=
      (dist_triangle _ z _).trans_lt (by
        have h1 := (Finset.mem_filter.mp (S.max'_mem hS)).2
        have h2 := (Finset.mem_filter.mp (S.min'_mem hS)).2
        rw [dist_comm] at h2; linarith)
    have hcoord : dist (scaledGrid1D n R iMax) (scaledGrid1D n R iMin) =
        ((iMax.1 : ℝ) - (iMin.1 : ℝ)) / (n : ℝ) * R := by
      rw [dist_eq_norm, scaledGrid1D_def, scaledGrid1D_def, ← sub_smul, norm_smul, norm_basisVec,
        mul_one, Real.norm_eq_abs, ← sub_mul, ← sub_div]
      exact abs_of_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hle_nat))
        hn_pos.le) hR.le)
    rw [hcoord] at hdist
    have hgap : (iMax.1 : ℝ) - (iMin.1 : ℝ) < 2 * (n : ℝ) * (r / R) := by
      have h1 := (div_lt_iff₀ hn_pos).mp ((lt_div_iff₀ hR).mpr hdist)
      linarith [show 2 * r / R * (n : ℝ) = 2 * (n : ℝ) * (r / R) by ring]
    have hScard : (S.card : ℝ) ≤ ((iMax.1 : ℝ) - (iMin.1 : ℝ)) + 1 :=
      (show ((iMax.1 - iMin.1 + 1 : ℕ) : ℝ) = ((iMax.1 : ℝ) - (iMin.1 : ℝ)) + 1 by
        rw [Nat.cast_add, Nat.cast_sub hle_nat, Nat.cast_one]) ▸ (by exact_mod_cast hcard_le)
    by_cases hsmall : 2 * (n : ℝ) * (r / R) ≤ 1
    · have hlt2 : (S.card : ℝ) < (2 : ℕ) := by push_cast; linarith
      have h1 : (S.card : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ (Nat.cast_lt.mp hlt2)
      exact ((div_le_div_iff_of_pos_right hn_pos).mpr h1).trans (le_max_left _ _)
    · push Not at hsmall
      exact (show (S.card : ℝ) / (n : ℝ) ≤ 4 * (r / R) ^ (1 : ℕ) by
        rw [pow_one, div_le_iff₀ hn_pos]; linarith).trans (le_max_right _ _)

/-! ### 2. Scalar 1D lift and directional-derivative prototype properties -/

/-- Canonical isometric embedding `y ↦ y • e_0` of `ℝ` into `EuclideanSpace ℝ (Fin 1)`. -/
def scalarToFin1 (y : ℝ) : EuclideanSpace ℝ (Fin 1) := y • basisVec 0

lemma scalarToFin1_def (y : ℝ) : scalarToFin1 y = y • basisVec 0 := by rfl

@[simp, grind =] lemma scalarToFin1_ofLp (y : ℝ) : (scalarToFin1 y).ofLp 0 = y := by
  simp [scalarToFin1_def]

@[simp, grind =] lemma norm_scalarToFin1 (y : ℝ) : ‖scalarToFin1 y‖ = |y| := by
  rw [scalarToFin1_def, norm_smul, norm_basisVec, mul_one, Real.norm_eq_abs]

@[simp, grind =] lemma scalarToFin1_zero : scalarToFin1 0 = 0 := by simp [scalarToFin1_def]

lemma scalarToFin1_add (x y : ℝ) : scalarToFin1 (x + y) = scalarToFin1 x + scalarToFin1 y := by
  simp only [scalarToFin1_def, add_smul]
lemma scalarToFin1_sub (x y : ℝ) : scalarToFin1 (x - y) = scalarToFin1 x - scalarToFin1 y := by
  simp only [scalarToFin1_def, sub_smul]
lemma scalarToFin1_smul (c y : ℝ) : scalarToFin1 (c * y) = c • scalarToFin1 y := by
  simp only [scalarToFin1_def, mul_smul]
lemma scalarToFin1_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    scalarToFin1 (∑ i ∈ s, f i) = ∑ i ∈ s, scalarToFin1 (f i) := by
  simp [scalarToFin1_def, Finset.sum_smul]

/-- Regression noiseless observation vector `i ↦ f(x_i) • e_0` in `Fin n → ℝ^1`. -/
def regObs {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin 1) :=
  scalarToFin1 (f (x i))
lemma regObs_def {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin n) :
    regObs x f i = scalarToFin1 (f (x i)) := by rfl
@[simp, grind =] lemma regObs_apply {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin n) :
    regObs x f i = scalarToFin1 (f (x i)) := by rfl

/-- Target `s`-th iterated directional derivative `x ↦ D^s_v f(x) • e_0` valued in `ℝ^1`. -/
def dirDerivVec {d s : ℕ} (v : Fin s → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin 1) :=
  scalarToFin1 (iteratedDirDeriv v f x)
lemma dirDerivVec_def {d s : ℕ} (v : Fin s → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dirDerivVec v f x = scalarToFin1 (iteratedDirDeriv v f x) := by rfl
@[simp, grind =] lemma dirDerivVec_apply {d s : ℕ} (v : Fin s → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dirDerivVec v f x = scalarToFin1 (iteratedDirDeriv v f x) := by rfl
lemma norm_dirDerivVec {d s : ℕ} (v : Fin s → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖dirDerivVec v f x‖ = |iteratedDirDeriv v f x| := norm_scalarToFin1 _

private lemma iteratedFDeriv_affine_contDiff {d s : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ ∞ h)
    (c r : ℝ) (z x : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ s (fun y ↦ c * h (r⁻¹ • (y - z))) x =
      (c * r⁻¹ ^ s) • iteratedFDeriv ℝ s h (r⁻¹ • (x - z)) := by
  induction s generalizing x with
  | zero => ext v; simp
  | succ s ih =>
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, funext ih]
    have hg : Differentiable ℝ (iteratedFDeriv ℝ s h) :=
      (isTimesDifferentiable_succ_iff.mp (isTimesDifferentiable_of_contDiff_top hh (s + 1))).2
    have hsmul : fderiv ℝ (fun y ↦ (c * r⁻¹ ^ s) • iteratedFDeriv ℝ s h (r⁻¹ • (y - z))) x =
        (c * r⁻¹ ^ s) • fderiv ℝ (fun y ↦ iteratedFDeriv ℝ s h (r⁻¹ • (y - z))) x :=
      fderiv_const_smul ((hg (r⁻¹ • (x - z))).comp x
        ((differentiable_id.sub (differentiable_const z)).const_smul r⁻¹ x)) (c * r⁻¹ ^ s)
    have hfderiv : fderiv ℝ (fun y ↦ iteratedFDeriv ℝ s h (r⁻¹ • (y - z))) x =
        (fderiv ℝ (iteratedFDeriv ℝ s h) (r⁻¹ • (x - z))).comp
          (r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) :=
      ((hg (r⁻¹ • (x - z))).hasFDerivAt.comp x
        ((by simpa using (hasFDerivAt_id x).sub_const z :
          HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y - z)
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x).const_smul r⁻¹)).fderiv
    rw [hsmul, hfderiv]; ext v
    simp only [continuousMultilinearCurryLeftEquiv_symm_apply, smul_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, iteratedFDeriv_succ_apply_left, smul_eq_mul, map_smul]
    rw [pow_succ']; ring

/-- Chain-rule scaling identity for `s`-th iterated directional derivatives of scaled shifts:
`D^s_v (x ↦ Lβ * r ^ β * h((x - z) / r))(x) = r ^ (β - s) * (Lβ * D^s_v h((x - z) / r))`. -/
theorem iteratedDirDeriv_scaledBump {d s : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : ContDiff ℝ ∞ h) (β Lβ : ℝ) {r : ℝ} (hr : 0 < r)
    (v : Fin s → EuclideanSpace ℝ (Fin d)) (z x : EuclideanSpace ℝ (Fin d)) :
    iteratedDirDeriv v (fun y ↦ Lβ * r ^ β * h (r⁻¹ • (y - z))) x =
      r ^ (β - (s : ℝ)) * (Lβ * iteratedDirDeriv v h (r⁻¹ • (x - z))) := by
  rw [iteratedDirDeriv_def, iteratedFDeriv_affine_contDiff hh (Lβ * r ^ β) r z x,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, iteratedDirDeriv_def]
  have hpow : r ^ β * r⁻¹ ^ s = r ^ (β - (s : ℝ)) := by
    rw [inv_pow, Real.rpow_sub hr, Real.rpow_natCast, div_eq_mul_inv]
  linear_combination Lβ * iteratedFDeriv ℝ s h (r⁻¹ • (x - z)) v * hpow

private lemma isCompact_unitDirections (d s : ℕ) : IsCompact (UnitDirections d s) := by
  rw [show UnitDirections d s =
      Set.pi Set.univ fun _ : Fin s ↦ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 by
    ext v; simp [mem_unitDirections_iff]]
  exact isCompact_univ_pi fun _ ↦ isCompact_sphere 0 1

private lemma unitDirections_nonempty {d : ℕ} (hd : 0 < d) (s : ℕ) :
    (UnitDirections d s).Nonempty :=
  ⟨fun _ ↦ basisVec ⟨0, hd⟩, mem_unitDirections_iff.mpr fun _ ↦ norm_basisVec _⟩

private lemma exists_iteratedDirDeriv_ne_zero_of_support_ball {d s : ℕ} (hd : 0 < d)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ ∞ h)
    (hsupp : Function.support h ⊆ Metric.ball 0 1) (hne : ∃ x, h x ≠ 0)
    {v : Fin s → EuclideanSpace ℝ (Fin d)} (hv : v ∈ UnitDirections d s) :
    ∃ x, iteratedDirDeriv v h x ≠ 0 := by
  induction s with
  | zero => rcases hne with ⟨x, hx⟩; exact ⟨x, by simpa [iteratedDirDeriv_def] using hx⟩
  | succ s ih =>
    have hv0 : ‖v 0‖ = 1 := mem_unitDirections_iff.mp hv 0
    obtain ⟨x₀, hx₀⟩ := ih (mem_unitDirections_iff.mpr fun i ↦ mem_unitDirections_iff.mp hv i.succ)
    let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ iteratedFDeriv ℝ s h y (Fin.tail v)
    have hDs : Differentiable ℝ (iteratedFDeriv ℝ s h) :=
      (isTimesDifferentiable_succ_iff.mp (isTimesDifferentiable_of_contDiff_top hh (s + 1))).2
    have hφ : Differentiable ℝ φ := fun y ↦
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin s ↦ EuclideanSpace ℝ (Fin d)) ℝ
        (Fin.tail v)).hasFDerivAt.comp y (hDs y).hasFDerivAt).differentiableAt
    by_contra! hall
    have hconst : φ (x₀ + (‖x₀‖ + 2) • v 0) = φ (x₀ + (0 : ℝ) • v 0) :=
      is_const_of_deriv_eq_zero (f := φ ∘ fun τ : ℝ ↦ x₀ + τ • v 0)
        (fun τ ↦ (hφ _).comp τ ((differentiableAt_id.smul_const (v 0)).const_add x₀))
        (fun τ ↦ by
          have hlin : HasDerivAt (fun u : ℝ ↦ x₀ + u • v 0) (v 0) τ := by
            simpa using ((hasDerivAt_id τ).smul_const (v 0)).const_add x₀
          rw [((hφ _).hasFDerivAt.comp_hasDerivAt τ hlin).deriv,
            ← (hDs _).iteratedFDeriv_succ_apply_left' (m := v), ← iteratedDirDeriv_def]
          exact hall _) (‖x₀‖ + 2) 0
    have hout : x₀ + (‖x₀‖ + 2) • v 0 ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [Metric.mem_ball, dist_zero_right, not_lt]
      have htri := norm_sub_norm_le ((‖x₀‖ + 2) • v 0) (-x₀)
      rw [sub_neg_eq_add, add_comm _ x₀, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < ‖x₀‖ + 2), hv0, mul_one, norm_neg] at htri
      linarith
    rw [show φ (x₀ + (‖x₀‖ + 2) • v 0) = 0 by
      dsimp [φ]; rw [iteratedFDeriv_eq_zero_of_outside_ball hd (hh.of_le (by simp)) hsupp hout]
      simp, zero_smul, add_zero] at hconst
    exact (by simpa [φ, iteratedDirDeriv_def, Fin.tail_def] using hx₀ : φ x₀ ≠ 0) hconst.symm

private lemma continuous_dirDerivVec_of_contDiff {d s : ℕ}
    (v : Fin s → EuclideanSpace ℝ (Fin d)) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : ContDiff ℝ ∞ h) : Continuous (dirDerivVec v h) := by
  have hc : Continuous fun x ↦ iteratedFDeriv ℝ s h x v :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin s ↦ EuclideanSpace ℝ (Fin d)) ℝ
      v).continuous).comp (hh.continuous_iteratedFDeriv (by simp))
  rw [show dirDerivVec v h = fun x ↦ iteratedFDeriv ℝ s h x v • basisVec 0 by
    ext x i; simp [scalarToFin1_def]]
  exact hc.smul continuous_const

private lemma support_dirDerivVec_subset_ball {d s : ℕ} (hd : 0 < d)
    (v : Fin s → EuclideanSpace ℝ (Fin d)) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : ContDiff ℝ ∞ h) (hsupp : Function.support h ⊆ Metric.ball 0 1) :
    Function.support (dirDerivVec v h) ⊆ Metric.ball 0 1 := by
  intro x hx; by_contra hnot; apply hx
  rw [dirDerivVec_def, iteratedDirDeriv_def,
    iteratedFDeriv_eq_zero_of_outside_ball hd (hh.of_le (by simp)) hsupp hnot]; simp

/-- Positivity of `supNorm (dirDerivVec v (bumpProto d β))` for `0 < d` and
`v ∈ UnitDirections d s`. -/
theorem supNorm_dirDerivVec_bumpProto_pos {d s : ℕ} (hd : 0 < d) (β : ℝ)
    {v : Fin s → EuclideanSpace ℝ (Fin d)} (hv : v ∈ UnitDirections d s) :
    0 < supNorm (dirDerivVec v (bumpProto d β)) := by
  obtain ⟨_, _, hbound, _⟩ := exists_norm_eq_supNorm_of_support_ball
    (continuous_dirDerivVec_of_contDiff v (contDiff_bumpProto d β))
    (support_dirDerivVec_subset_ball hd v (contDiff_bumpProto d β) (by simp))
  obtain ⟨x₀, hx₀⟩ := exists_iteratedDirDeriv_ne_zero_of_support_ball hd
    (contDiff_bumpProto d β) (by simp) ⟨0, (bumpProto_zero_pos d β).ne'⟩ hv
  exact (show 0 < ‖dirDerivVec v (bumpProto d β) x₀‖ by
    rw [norm_dirDerivVec]; exact abs_pos.mpr hx₀).trans_le (norm_le_supNorm ⟨_, hbound⟩ x₀)

/-- Positivity of `lpNorm (dirDerivVec v (bumpProto d β)) (ENNReal.ofReal p) volume` for `0 < d`,
`v ∈ UnitDirections d s`, and `1 ≤ p`. -/
theorem lpNorm_dirDerivVec_bumpProto_pos {d s : ℕ} (hd : 0 < d) (β : ℝ)
    {v : Fin s → EuclideanSpace ℝ (Fin d)} (hv : v ∈ UnitDirections d s) {p : ℝ} (hp : 1 ≤ p) :
    0 < lpNorm (dirDerivVec v (bumpProto d β)) (ENNReal.ofReal p) volume := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  set g := dirDerivVec v (bumpProto d β)
  have hc : Continuous g := continuous_dirDerivVec_of_contDiff v (contDiff_bumpProto d β)
  have hmemLp : MemLp g (ENNReal.ofReal p) volume := hc.memLp_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
      ((support_dirDerivVec_subset_ball hd v (contDiff_bumpProto d β) (by simp)).trans
        Metric.ball_subset_closedBall))
  obtain ⟨x₀, hx₀⟩ := exists_iteratedDirDeriv_ne_zero_of_support_ball hd
    (contDiff_bumpProto d β) (by simp) ⟨0, (bumpProto_zero_pos d β).ne'⟩ hv
  set a : ℝ := |iteratedDirDeriv v (bumpProto d β) x₀| / 2
  have ha : 0 < a := half_pos (abs_pos.mpr hx₀)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hc.norm) x₀ (by
    change |iteratedDirDeriv v (bumpProto d β) x₀| / 2 < ‖g x₀‖
    simp only [g, norm_dirDerivVec]; exact half_lt_self (abs_pos.mpr hx₀))
  have hlint_pos : 0 < ∫⁻ w, ‖g w‖ₑ ^ p ∂volume := by
    refine (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ha p)).ne'
      (Metric.measure_ball_pos volume x₀ hδ).ne').trans_le
      (le_trans ?_ (setLIntegral_le_lintegral (Metric.ball x₀ δ) _))
    rw [← setLIntegral_const (Metric.ball x₀ δ)]
    exact setLIntegral_mono' Metric.isOpen_ball.measurableSet fun w hw ↦
      (ENNReal.ofReal_rpow_of_pos ha).symm.le.trans (ENNReal.rpow_le_rpow
        (ofReal_norm (g w) ▸ ENNReal.ofReal_le_ofReal (hball hw).le) hp_pos.le)
  have heLp_pos : 0 < eLpNorm g (ENNReal.ofReal p) volume := by
    rw [eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top hmemLp.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp_pos.le, eLpNorm'_eq_lintegral_eNorm]
    refine ENNReal.rpow_pos hlint_pos fun htop ↦ ?_
    have hlt := hmemLp.eLpNorm_lt_top
    rw [eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top hmemLp.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp_pos.le, eLpNorm'_eq_lintegral_eNorm, htop,
      ENNReal.top_rpow_of_pos (by positivity)] at hlt
    exact lt_irrefl _ hlt
  exact ENNReal.toReal_pos heLp_pos.ne' hmemLp.eLpNorm_lt_top.ne

private lemma abs_multilinear_sub_le_of_unit {d s : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin s ↦ EuclideanSpace ℝ (Fin d)) ℝ)
    {v₁ v₂ : Fin s → EuclideanSpace ℝ (Fin d)}
    (hv₁ : v₁ ∈ UnitDirections d s) (hv₂ : v₂ ∈ UnitDirections d s) :
    |A v₁ - A v₂| ≤ ‖A‖ * ∑ i : Fin s, ‖v₁ i - v₂ i‖ := by
  induction s with
  | zero => simp [Subsingleton.elim v₁ v₂]
  | succ s ih =>
    let e := continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (s + 1) ↦ EuclideanSpace ℝ (Fin d)) ℝ
    let L := e A
    have h1 : A v₁ = L (v₁ 0) (Fin.tail v₁) := by
      have := continuousMultilinearCurryLeftEquiv_symm_apply L v₁
      rwa [e.symm_apply_apply A] at this
    have h2 : A v₂ = L (v₂ 0) (Fin.tail v₂) := by
      have := continuousMultilinearCurryLeftEquiv_symm_apply L v₂
      rwa [e.symm_apply_apply A] at this
    have hv₁t : Fin.tail v₁ ∈ UnitDirections d s :=
      mem_unitDirections_iff.mpr fun j ↦ mem_unitDirections_iff.mp hv₁ j.succ
    have hv₂t : Fin.tail v₂ ∈ UnitDirections d s :=
      mem_unitDirections_iff.mpr fun j ↦ mem_unitDirections_iff.mp hv₂ j.succ
    have ht1a : |(L (v₁ 0 - v₂ 0)) (Fin.tail v₁)| ≤ ‖L (v₁ 0 - v₂ 0)‖ := by
      simpa [Real.norm_eq_abs, mem_unitDirections_iff.mp hv₁t] using
        (L (v₁ 0 - v₂ 0)).le_opNorm (Fin.tail v₁)
    have ht1b : ‖L (v₁ 0 - v₂ 0)‖ ≤ ‖A‖ * ‖v₁ 0 - v₂ 0‖ := by
      simpa [L, e.norm_map A] using L.le_opNorm (v₁ 0 - v₂ 0)
    have ht2 : |L (v₂ 0) (Fin.tail v₁) - L (v₂ 0) (Fin.tail v₂)| ≤
        ‖A‖ * ∑ j : Fin s, ‖Fin.tail v₁ j - Fin.tail v₂ j‖ :=
      (ih (L (v₂ 0)) hv₁t hv₂t).trans (mul_le_mul_of_nonneg_right
        ((L.le_opNorm _).trans_eq (by rw [e.norm_map A, mem_unitDirections_iff.mp hv₂ 0, mul_one]))
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    rw [show A v₁ - A v₂ = (L (v₁ 0 - v₂ 0)) (Fin.tail v₁) +
      (L (v₂ 0) (Fin.tail v₁) - L (v₂ 0) (Fin.tail v₂)) by rw [h1, h2, map_sub, sub_apply]; ring,
      Fin.sum_univ_succ, mul_add]
    exact (abs_add_le _ _).trans (add_le_add (ht1a.trans ht1b) ht2)

private lemma exists_uniform_pos_sup_and_lp_bumpProto {d s : ℕ} (hd : 0 < d) (β : ℝ)
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ c_sup c_lp : ℝ, 0 < c_sup ∧ 0 < c_lp ∧
      ∀ v ∈ UnitDirections d s,
        c_sup ≤ supNorm (dirDerivVec v (bumpProto d β)) ∧
        c_lp ≤ lpNorm (dirDerivVec v (bumpProto d β)) (ENNReal.ofReal p) volume := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  set h := bumpProto d β
  obtain ⟨M, hM_nn, hM_bound⟩ := (HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) ((support_bumpProto d β).subset.trans Metric.ball_subset_closedBall)
    ).exists_bound_iteratedFDeriv (contDiff_bumpProto d β) s
  have hpt_lip : ∀ v₁ ∈ UnitDirections d s, ∀ v₂ ∈ UnitDirections d s, ∀ w,
      ‖dirDerivVec v₁ h w - dirDerivVec v₂ h w‖ ≤ (s : ℝ) * M * dist v₁ v₂ := by
    intro v₁ hv₁ v₂ hv₂ w
    rw [dirDerivVec_def, dirDerivVec_def, ← scalarToFin1_sub, norm_scalarToFin1,
      iteratedDirDeriv_def, iteratedDirDeriv_def]
    calc |iteratedFDeriv ℝ s h w v₁ - iteratedFDeriv ℝ s h w v₂|
        ≤ ‖iteratedFDeriv ℝ s h w‖ * ∑ i : Fin s, ‖v₁ i - v₂ i‖ :=
          abs_multilinear_sub_le_of_unit _ hv₁ hv₂
      _ ≤ M * ∑ _i : Fin s, dist v₁ v₂ := mul_le_mul (hM_bound s le_rfl w)
          (Finset.sum_le_sum fun i _ ↦ by simpa [dist_eq_norm] using dist_le_pi_dist v₁ v₂ i)
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hM_nn
      _ = (s : ℝ) * M * dist v₁ v₂ := by simp; ring
  have hcont_sup : ContinuousOn (fun v ↦ supNorm (dirDerivVec v h)) (UnitDirections d s) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨(s : ℝ) * M, by positivity⟩)
      fun v₁ hv₁ v₂ hv₂ ↦ ?_).continuousOn
    have hstep : ∀ u₁ ∈ UnitDirections d s, ∀ u₂ ∈ UnitDirections d s,
        supNorm (dirDerivVec u₁ h) ≤ supNorm (dirDerivVec u₂ h) + (s : ℝ) * M * dist u₁ u₂ := by
      intro u₁ hu₁ u₂ hu₂
      obtain ⟨_, _, hb₂, _⟩ := exists_norm_eq_supNorm_of_support_ball
        (continuous_dirDerivVec_of_contDiff u₂ (contDiff_bumpProto d β))
        (support_dirDerivVec_subset_ball hd u₂ (contDiff_bumpProto d β) (by simp))
      refine supNorm_le_of_forall_le (add_nonneg (supNorm_nonneg _) (by positivity)) fun w ↦ ?_
      have htri : ‖dirDerivVec u₁ h w‖ ≤
          ‖dirDerivVec u₂ h w‖ + ‖dirDerivVec u₁ h w - dirDerivVec u₂ h w‖ := by
        simpa using norm_add_le (dirDerivVec u₂ h w) (dirDerivVec u₁ h w - dirDerivVec u₂ h w)
      exact htri.trans (add_le_add (norm_le_supNorm ⟨_, hb₂⟩ w) (hpt_lip u₁ hu₁ u₂ hu₂ w))
    have h12 := hstep v₁ hv₁ v₂ hv₂
    have h21 := hstep v₂ hv₂ v₁ hv₁; rw [dist_comm v₂ v₁] at h21
    change |supNorm (dirDerivVec v₁ h) - supNorm (dirDerivVec v₂ h)| ≤ (s : ℝ) * M * dist v₁ v₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcont_lp : ContinuousOn
      (fun v ↦ lpNorm (dirDerivVec v h) (ENNReal.ofReal p) volume) (UnitDirections d s) := by
    have hvol_lt : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) < ⊤ := measure_ball_lt_top
    set V : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal ^ (1 / p)
    have hmem : ∀ u : Fin s → EuclideanSpace ℝ (Fin d),
        MemLp (dirDerivVec u h) (ENNReal.ofReal p) volume := fun u ↦
      (continuous_dirDerivVec_of_contDiff u (contDiff_bumpProto d β)).memLp_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
          ((support_dirDerivVec_subset_ball hd u (contDiff_bumpProto d β) (by simp)).trans
            Metric.ball_subset_closedBall))
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨(s : ℝ) * M * V, by positivity⟩)
      fun v₁ hv₁ v₂ hv₂ ↦ ?_).continuousOn
    have hstep : ∀ u₁ ∈ UnitDirections d s, ∀ u₂ ∈ UnitDirections d s,
        lpNorm (dirDerivVec u₁ h) (ENNReal.ofReal p) volume ≤
          lpNorm (dirDerivVec u₂ h) (ENNReal.ofReal p) volume + (s : ℝ) * M * V * dist u₁ u₂ := by
      intro u₁ hu₁ u₂ hu₂
      have hsupp_sub :
          Function.support (dirDerivVec u₁ h - dirDerivVec u₂ h) ⊆ Metric.ball 0 1 := by
        intro w hw; by_contra hnot; apply hw
        have h0 : ∀ u : Fin s → EuclideanSpace ℝ (Fin d), dirDerivVec u h w = 0 := fun u ↦ by
          by_contra hne; exact hnot (support_dirDerivVec_subset_ball hd u
            (contDiff_bumpProto d β) (by simp) (Function.mem_support.mpr hne))
        change dirDerivVec u₁ h w - dirDerivVec u₂ h w = 0; rw [h0 u₁, h0 u₂, sub_zero]
      have hdiff_le : eLpNorm (dirDerivVec u₁ h - dirDerivVec u₂ h) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (((s : ℝ) * M * dist u₁ u₂) * V) := by
        rw [← eLpNorm_restrict_eq_of_support_subset ((hmem u₁).sub (hmem u₂)).aestronglyMeasurable
          hsupp_sub]
        refine (eLpNorm_le_of_ae_bound ((hmem u₁).sub (hmem u₂)).aestronglyMeasurable.restrict
          (Filter.Eventually.of_forall fun w ↦ hpt_lip u₁ hu₁ u₂ hu₂ w)).trans_eq ?_
        rw [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hp_pos.le,
          ← ENNReal.ofReal_toReal hvol_lt.ne,
          ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _), ← one_div, mul_comm]
      have htri : eLpNorm (dirDerivVec u₁ h) (ENNReal.ofReal p) volume ≤
          eLpNorm (dirDerivVec u₂ h) (ENNReal.ofReal p) volume +
            ENNReal.ofReal (((s : ℝ) * M * dist u₁ u₂) * V) := by
        conv_lhs =>
          rw [show dirDerivVec u₁ h = dirDerivVec u₂ h + (dirDerivVec u₁ h - dirDerivVec u₂ h)
            by ext w; simp]
        exact (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)).trans (by gcongr)
      have htr := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨(hmem u₂).eLpNorm_lt_top.ne, ENNReal.ofReal_ne_top⟩) htri
      rw [ENNReal.toReal_add (hmem u₂).eLpNorm_lt_top.ne ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by positivity)] at htr
      dsimp only [lpNorm]; linarith
    have h12 := hstep v₁ hv₁ v₂ hv₂
    have h21 := hstep v₂ hv₂ v₁ hv₁; rw [dist_comm v₂ v₁] at h21
    change |lpNorm (dirDerivVec v₁ h) (ENNReal.ofReal p) volume -
      lpNorm (dirDerivVec v₂ h) (ENNReal.ofReal p) volume| ≤ (s : ℝ) * M * V * dist v₁ v₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨v_s, hv_s, hmin_s⟩ := (isCompact_unitDirections d s).exists_isMinOn
    (unitDirections_nonempty hd s) hcont_sup
  obtain ⟨v_p, hv_p, hmin_p⟩ := (isCompact_unitDirections d s).exists_isMinOn
    (unitDirections_nonempty hd s) hcont_lp
  exact ⟨supNorm (dirDerivVec v_s h), lpNorm (dirDerivVec v_p h) (ENNReal.ofReal p) volume,
    supNorm_dirDerivVec_bumpProto_pos hd β hv_s, lpNorm_dirDerivVec_bumpProto_pos hd β hv_p hp,
    fun v hv ↦ ⟨isMinOn_iff.mp hmin_s v hv, isMinOn_iff.mp hmin_p v hv⟩⟩

lemma le_strictFloorNat_of_lt {β : ℝ} (hβ : 0 < β) {s : ℕ} (hs : (s : ℝ) < β) :
    s ≤ strictFloorNat β := by
  have h1 : (s : ℝ) ≤ (strictFloor β : ℝ) := by
    exact_mod_cast le_strictFloor_iff.mpr (by exact_mod_cast hs : ((s : ℤ) : ℝ) < β)
  rw [← strictFloorNat_coe_real hβ] at h1
  exact_mod_cast h1

lemma exists_uniform_supNorm_bumpProto_of_lt {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β) :
    ∃ c_sup : ℝ, 0 < c_sup ∧ ∀ {s : ℕ}, (s : ℝ) < β →
      ∀ v ∈ UnitDirections d s, c_sup ≤ supNorm (dirDerivVec v (bumpProto d β)) := by
  let c_fn (k : Fin (strictFloorNat β + 1)) : ℝ :=
    (exists_uniform_pos_sup_and_lp_bumpProto (s := k.1) hd β le_rfl).choose
  refine ⟨Finset.univ.inf' Finset.univ_nonempty c_fn,
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦
      (exists_uniform_pos_sup_and_lp_bumpProto (s := k.1) hd β le_rfl).choose_spec.choose_spec.1,
    fun {s} hs v hv ↦ ?_⟩
  let k : Fin (strictFloorNat β + 1) := ⟨s, Nat.lt_succ_of_le (le_strictFloorNat_of_lt hβ hs)⟩
  exact (Finset.inf'_le c_fn (Finset.mem_univ k)).trans
    (((exists_uniform_pos_sup_and_lp_bumpProto (s := k.1) hd β le_rfl
      ).choose_spec.choose_spec.2.2 v hv).1)

lemma exists_uniform_lpNorm_bumpProto_of_lt {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ c_lp : ℝ, 0 < c_lp ∧ ∀ {s : ℕ}, (s : ℝ) < β →
      ∀ v ∈ UnitDirections d s,
        c_lp ≤ lpNorm (dirDerivVec v (bumpProto d β)) (ENNReal.ofReal p) volume := by
  let c_fn (k : Fin (strictFloorNat β + 1)) : ℝ :=
    (exists_uniform_pos_sup_and_lp_bumpProto (s := k.1) hd β hp).choose_spec.choose
  refine ⟨Finset.univ.inf' Finset.univ_nonempty c_fn,
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦
      (exists_uniform_pos_sup_and_lp_bumpProto (s := k.1) hd β hp).choose_spec.choose_spec.2.1,
    fun {s} hs v hv ↦ ?_⟩
  let k : Fin (strictFloorNat β + 1) := ⟨s, Nat.lt_succ_of_le (le_strictFloorNat_of_lt hβ hs)⟩
  exact (Finset.inf'_le c_fn (Finset.mem_univ k)).trans
    (((exists_uniform_pos_sup_and_lp_bumpProto (s := k.1) hd β hp
      ).choose_spec.choose_spec.2.2 v hv).2)

/-! ### 3. Regression bump-family constants and localized master reductions -/

/-- Derivative-order scale constant `3 ^ (strictFloorNat β + 1)` for bump perturbations. -/
@[expose] def regM0 (β : ℝ) : ℝ := (3 : ℝ) ^ (strictFloorNat β + 1)
lemma one_le_regM0 (β : ℝ) : 1 ≤ regM0 β := one_le_pow₀ (by norm_num)
lemma regM0_pos (β : ℝ) : 0 < regM0 β := zero_lt_one.trans_le (one_le_regM0 β)
/-- Maximum-radius prefactor `(regM0 β) ^ (-(1 / (β - ⌊β⌋_<)))` for regression bumps. -/
@[expose] def regCrmax (β : ℝ) : ℝ := (regM0 β) ^ (-(1 / (β - (strictFloorNat β : ℝ))))
lemma regCrmax_pos (β : ℝ) : 0 < regCrmax β := Real.rpow_pos_of_pos (regM0_pos β) _
/-- Admissible maximum perturbation radius `r_max` for `holderClassScalar d β L Lβ`. -/
@[expose] noncomputable def regRmax (β : ℝ) (L : Fin (strictFloorNat β + 1) → ℝ) (Lβ : ℝ) : ℝ :=
  regCrmax β * Finset.univ.inf' Finset.univ_nonempty
    (fun k : Fin (strictFloorNat β + 1) ↦ (L k / Lβ) ^ (1 / (β - (k.1 : ℝ))))
/-- Minimum localizing radius `ρ_n^- = (1 / 2) * R * (Ccvrsc * n) ^ (-1 / d)`. -/
@[expose] noncomputable def regRhoMinus (d n : ℕ) (R Ccvrsc : ℝ) : ℝ :=
  (1 / 2 : ℝ) * R * (Ccvrsc * (n : ℝ)) ^ (-(1 / (d : ℝ)))
/-- Upper radius bound `ρ_n^+ = min (R / 2) (regRmax β L Lβ)` on `[0, R]^d`. -/
@[expose] noncomputable def regRhoPlus (β R : ℝ) (L : Fin (strictFloorNat β + 1) → ℝ)
    (Lβ : ℝ) : ℝ := min (R / 2) (regRmax β L Lβ)
/-- Effective sample-size constant `a_n` controlling KL divergence in Theorem B.9. -/
@[expose] noncomputable def regAn (d n : ℕ) (β Ccvrsc Lβ R : ℝ) : ℝ :=
  (2 : ℝ) ^ d * (regM0 β) ^ 2 * Ccvrsc * Lβ ^ 2 * R ^ (-(d : ℝ)) * (n : ℝ)
lemma regAn_def (d n : ℕ) (β Ccvrsc Lβ R : ℝ) :
    regAn d n β Ccvrsc Lβ R =
      (2 : ℝ) ^ d * (regM0 β) ^ 2 * Ccvrsc * Lβ ^ 2 * R ^ (-(d : ℝ)) * (n : ℝ) := by rfl
/-- Vectorized reference directional derivative `Lβ • dirDerivVec v (bumpProto d β)` in `ℝ^1`. -/
@[expose] noncomputable def regBumpG {d s : ℕ} (β Lβ : ℝ)
    (v : Fin s → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin 1) := Lβ • dirDerivVec v (bumpProto d β) w
/-- Localized regression bump hypothesis `scaledShift β Lβ r 0 z (bumpProto d β)`. -/
@[expose] noncomputable def regThetaAlt (β Lβ : ℝ) (d : ℕ)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  scaledShift β Lβ r 0 z (bumpProto d β)
lemma regRmax_pos {β : ℝ} {L : Fin (strictFloorNat β + 1) → ℝ} (hL : ∀ k, 0 < L k)
    {Lβ : ℝ} (hLβ : 0 < Lβ) : 0 < regRmax β L Lβ :=
  mul_pos (regCrmax_pos β) ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦
    Real.rpow_pos_of_pos (div_pos (hL k) hLβ) _)
lemma regRhoMinus_pos {d n : ℕ} (hn : 0 < n) {R Ccvrsc : ℝ} (hR : 0 < R)
    (hCcvrsc : 0 < Ccvrsc) : 0 < regRhoMinus d n R Ccvrsc := by
  have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; dsimp [regRhoMinus]; positivity
lemma regRhoPlus_pos {β R : ℝ} {L : Fin (strictFloorNat β + 1) → ℝ}
    (hL : ∀ k, 0 < L k) {Lβ : ℝ} (hLβ : 0 < Lβ) (hR : 0 < R) :
    0 < regRhoPlus β R L Lβ := lt_min (half_pos hR) (regRmax_pos hL hLβ)
lemma regAn_pos {d n : ℕ} (hn : 0 < n) {β Ccvrsc Lβ R : ℝ}
    (hCcvrsc : 0 < Ccvrsc) (hLβ : 0 < Lβ) (hR : 0 < R) : 0 < regAn d n β Ccvrsc Lβ R := by
  have := regM0_pos β; have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; dsimp [regAn]; positivity
lemma rpow_neg_two_mul_sq {a : ℝ} (ha : 0 < a) : a ^ (-2 : ℝ) * a ^ 2 = 1 := by
  rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg ha.le, Real.rpow_natCast,
    inv_mul_cancel₀ (pow_ne_zero 2 ha.ne')]
lemma inv_le_rpow_neg_ratio {K β : ℝ} {d s : ℕ} (hK : 1 ≤ K) (hβ : 0 < β) :
    K⁻¹ ≤ K ^ (-((β - (s : ℝ)) / (2 * β + (d : ℝ)))) := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hK (neg_le_neg ((div_le_one (by positivity)).mpr
    (by linarith [Nat.cast_nonneg (α := ℝ) s, Nat.cast_nonneg (α := ℝ) d])))

private lemma rmax_le_rmaxScale {β : ℝ} (hβ : 0 < β)
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ : ℝ} (hL : ∀ k, 0 < L k) (hLβ : 0 < Lβ) :
    regRmax β L Lβ ≤ rmaxScale β L Lβ 0 (fun _ ↦ regM0 β) := by
  rw [regRmax, rmaxScale_def]
  refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
  have hk_le : (k.1 : ℝ) ≤ (strictFloorNat β : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp k.2
  have hsub_top : 0 < β - (strictFloorNat β : ℝ) := sub_strictFloorNat_pos hβ
  have hle_diff : β - (strictFloorNat β : ℝ) ≤ β - (k.1 : ℝ) := by linarith
  have hc_le : regCrmax β ≤ ((regM0 β)⁻¹) ^ (1 / (β - (k.1 : ℝ))) :=
    (Real.rpow_le_rpow_of_exponent_le (one_le_regM0 β) (neg_le_neg
      (one_div_le_one_div_of_le hsub_top hle_diff))).trans_eq
      (by rw [Real.inv_rpow (regM0_pos β).le, Real.rpow_neg (regM0_pos β).le])
  have hM0_pos : 0 < regM0 β := regM0_pos β
  have hinf_nn : 0 ≤ Finset.univ.inf' Finset.univ_nonempty
      (fun j : Fin (strictFloorNat β + 1) ↦ (L j / Lβ) ^ (1 / (β - (j.1 : ℝ)))) :=
    Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦
      Real.rpow_nonneg (div_nonneg (hL j).le hLβ.le) _
  have hprod : regCrmax β * Finset.univ.inf' Finset.univ_nonempty
      (fun j : Fin (strictFloorNat β + 1) ↦ (L j / Lβ) ^ (1 / (β - (j.1 : ℝ)))) ≤
      (L k / (Lβ * regM0 β)) ^ (1 / (β - (k.1 : ℝ))) :=
    (mul_le_mul hc_le (Finset.inf'_le (fun j : Fin (strictFloorNat β + 1) ↦
        (L j / Lβ) ^ (1 / (β - (j.1 : ℝ)))) (Finset.mem_univ k))
      hinf_nn (Real.rpow_nonneg (inv_nonneg.mpr hM0_pos.le) _)).trans_eq (by
        rw [← Real.mul_rpow (inv_nonneg.mpr hM0_pos.le) (div_nonneg (hL k).le hLβ.le)]
        congr 1; field_simp [hLβ.ne', hM0_pos.ne'])
  by_cases hk0 : k = 0
  · subst hk0; simpa using hprod
  · simpa [hk0, one_div] using hprod

lemma rhoMinus_rpow_neg_gamma {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {β R Ccvrsc : ℝ} (hR : 0 < R) (hCcvrsc : 0 < Ccvrsc) :
    (regRhoMinus d n R Ccvrsc) ^ (-(2 * β + (d : ℝ))) =
      (2 : ℝ) ^ (2 * β) * (Ccvrsc * R ^ (-(d : ℝ)) * (n : ℝ)) ^ (2 * β / (d : ℝ)) *
        ((2 : ℝ) ^ d * Ccvrsc * R ^ (-(d : ℝ)) * (n : ℝ)) := by
  dsimp [regRhoMinus]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set γ : ℝ := 2 * β + (d : ℝ)
  have h1 : ((1 / 2 : ℝ) * R * (Ccvrsc * (n : ℝ)) ^ (-(1 / (d : ℝ)))) ^ (-γ) =
      (2 : ℝ) ^ γ * R ^ (-γ) * (Ccvrsc * (n : ℝ)) ^ (γ / (d : ℝ)) := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hR.le,
      ← Real.rpow_mul (by positivity),
      show (1 / 2 : ℝ) ^ (-γ) = (2 : ℝ) ^ γ by
        rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv],
      show -(1 / (d : ℝ)) * -γ = γ / (d : ℝ) by ring]
  have h2g : (2 : ℝ) ^ γ = (2 : ℝ) ^ (2 * β) * (2 : ℝ) ^ d := by
    dsimp [γ]; rw [Real.rpow_add two_pos, Real.rpow_natCast]
  have hRg : R ^ (-γ) = R ^ (-2 * β) * R ^ (-(d : ℝ)) := by
    dsimp [γ]; rw [show -(2 * β + (d : ℝ)) = -2 * β + -(d : ℝ) by ring, Real.rpow_add hR]
  have hCg : (Ccvrsc * (n : ℝ)) ^ (γ / (d : ℝ)) =
      (Ccvrsc * (n : ℝ)) ^ (2 * β / (d : ℝ)) * (Ccvrsc * (n : ℝ)) := by
    rw [show γ / (d : ℝ) = 2 * β / (d : ℝ) + 1 by dsimp [γ]; field_simp [hd_pos.ne'],
      Real.rpow_add (by positivity), Real.rpow_one]
  have hRpow : R ^ (-2 * β) * (Ccvrsc * (n : ℝ)) ^ (2 * β / (d : ℝ)) =
      (Ccvrsc * R ^ (-(d : ℝ)) * (n : ℝ)) ^ (2 * β / (d : ℝ)) := by
    rw [show R ^ (-2 * β) = (R ^ (-(d : ℝ))) ^ (2 * β / (d : ℝ)) by
      rw [← Real.rpow_mul hR.le, show -(d : ℝ) * (2 * β / (d : ℝ)) = -2 * β by
        field_simp [hd_pos.ne']], ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; ring
  rw [h1, h2g, hRg, hCg]
  linear_combination (2 : ℝ) ^ (2 * β) * ((2 : ℝ) ^ d * Ccvrsc * R ^ (-(d : ℝ)) * (n : ℝ)) * hRpow

lemma rhoPlus_rpow_neg_gamma_le {d : ℕ} {β R rmax : ℝ}
    (hβ : 0 < β) (hR : 0 < R) (hrmax : 0 < rmax) :
    (min (R / 2) rmax) ^ (-(2 * β + (d : ℝ))) ≤
      (2 : ℝ) ^ (2 * β + (d : ℝ)) * R ^ (-(d : ℝ)) *
        max (R ^ (-2 * β)) (R ^ (d : ℝ) * rmax ^ (-(2 * β + (d : ℝ)))) := by
  set γ : ℝ := 2 * β + (d : ℝ); have hγ : 0 < γ := by dsimp [γ]; positivity
  rcases le_total (R / 2) rmax with hle | hle
  · rw [min_eq_left hle, div_eq_mul_inv, Real.mul_rpow hR.le (by norm_num),
      Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv,
      show R ^ (-γ) = R ^ (-(d : ℝ)) * R ^ (-2 * β) by
        dsimp [γ]; rw [show -(2 * β + (d : ℝ)) = -(d : ℝ) + -2 * β by ring, Real.rpow_add hR]]
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
  · rw [min_eq_right hle]
    have hR_c : R ^ (-(d : ℝ)) * R ^ (d : ℝ) = 1 := by
      rw [← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero]
    calc rmax ^ (-γ) = 1 * R ^ (-(d : ℝ)) * (R ^ (d : ℝ) * rmax ^ (-γ)) := by
          linear_combination rmax ^ (-γ) * hR_c.symm
      _ ≤ (2 : ℝ) ^ γ * R ^ (-(d : ℝ)) * max (R ^ (-2 * β)) (R ^ (d : ℝ) * rmax ^ (-γ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (Real.one_le_rpow one_le_two hγ.le)
            (by positivity)) (le_max_right _ _) (by positivity) (by positivity)

lemma log_mul_mem_Icc {A₂ : ℝ} {n : ℕ} (hA₂ : 0 < A₂) (hn : 2 ≤ n)
    (hle1 : A₂ ≤ (n : ℝ)) (hle2 : A₂⁻¹ ^ 2 ≤ (n : ℝ)) :
    Real.log (n : ℝ) / 2 ≤ Real.log (A₂ * (n : ℝ)) ∧
      Real.log (A₂ * (n : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · have h1 : 1 ≤ A₂ ^ 2 * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hle2 (sq_nonneg A₂)
      rwa [inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hA₂.ne')] at this
    have hlog := Real.log_le_log hn_pos (show (n : ℝ) ≤ (A₂ * (n : ℝ)) ^ 2 by nlinarith)
    rw [Real.log_pow, Nat.cast_ofNat] at hlog; linarith
  · have hlog := Real.log_le_log (by positivity) (show A₂ * (n : ℝ) ≤ (n : ℝ) ^ 2 by nlinarith)
    rwa [Real.log_pow, Nat.cast_ofNat] at hlog

private lemma regBump_bounds {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β) :
    (∀ w, |bumpProto d β w| ≤ regM0 β) ∧
    (∀ k ≤ strictFloorNat β, ∀ w, ‖iteratedFDeriv ℝ k (bumpProto d β) w‖ ≤ regM0 β) := by
  have hh := norm_iteratedFDeriv_le_three_pow_of_support_ball hd hβ
    (bumpProto_mem_holderSeminormClass d β) ((contDiff_bumpProto d β).of_le (by simp))
    (support_bumpProto d β).subset
  exact ⟨fun w ↦ by simpa [Real.norm_eq_abs, regM0] using hh 0 (Nat.zero_le _) w, hh⟩

private lemma regBumpG_cont {d s : ℕ} (β Lβ : ℝ) (v : Fin s → EuclideanSpace ℝ (Fin d)) :
    Continuous (regBumpG β Lβ v) :=
  (continuous_dirDerivVec_of_contDiff v (contDiff_bumpProto d β)).const_smul Lβ

private lemma regBumpG_supp {d s : ℕ} (hd : 0 < d) (β Lβ : ℝ)
    (v : Fin s → EuclideanSpace ℝ (Fin d)) :
    Function.support (regBumpG β Lβ v) ⊆ Metric.ball 0 1 := fun w hw ↦
  support_dirDerivVec_subset_ball hd v (contDiff_bumpProto d β) (by simp)
    (Function.mem_support.mpr fun h0 ↦ hw (by simp only [regBumpG, h0, smul_zero]))

lemma regZero_mem {d : ℕ} {β Lβ : ℝ} (hβ : 0 < β) (hLβ : 0 < Lβ)
    {L : Fin (strictFloorNat β + 1) → ℝ} (hL : ∀ k, 0 < L k) :
    (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ holderClassScalar d β L Lβ :=
  const_mem_holderClassScalar (c := (0 : ℝ)) hβ (by rw [abs_zero]; exact (hL 0).le)
    (fun k ↦ (hL k).le) hLβ.le

private lemma regDirDeriv_zero {d s : ℕ} (v : Fin s → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    dirDerivVec v (0 : EuclideanSpace ℝ (Fin d) → ℝ) w = 0 := by
  rw [dirDerivVec_def, iteratedDirDeriv_def, iteratedFDeriv_zero]; simp

private lemma regBumpProto_out_zero {d : ℕ} {β r : ℝ} (hr : 0 < r)
    {z w : EuclideanSpace ℝ (Fin d)} (hw : w ∉ Metric.ball z r) :
    bumpProto d β (r⁻¹ • (w - z)) = 0 := by
  by_contra hne
  have hball := (support_bumpProto d β).subset (Function.mem_support.mpr hne)
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr)] at hball
  exact hw (by simpa [Metric.mem_ball, dist_eq_norm] using (inv_mul_lt_iff₀ hr).mp hball)

private lemma regThetaAlt_mem {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    {L : Fin (strictFloorNat β + 1) → ℝ} (hL : ∀ k, 0 < L k) {Lβ : ℝ} (hLβ : 0 < Lβ)
    {r ρMinus : ℝ} (hρMinus : 0 < ρMinus) (hr_le : r ≤ regRmax β L Lβ)
    (hr_lo : ρMinus ≤ r) (z : EuclideanSpace ℝ (Fin d)) :
    regThetaAlt β Lβ d z r ∈ holderClassScalar d β L Lβ := by
  have ⟨h0, hk⟩ := regBump_bounds hd hβ
  exact scaledShift_mem_holderClassScalar_of_le_rmaxScale hβ (bumpProto_mem_holderSeminormClass d β)
    (isTimesDifferentiable_of_contDiff_top (contDiff_bumpProto d β) _) hLβ
    (hρMinus.trans_le hr_lo) (by rw [abs_zero]; exact hL 0) (fun k _ ↦ (hL k).le)
    (fun _ ↦ regM0_pos β) h0 (fun k _ w ↦ hk k.1 (Nat.lt_succ_iff.mp k.2) w)
    (hr_le.trans (rmax_le_rmaxScale hβ hL hLβ))

private lemma regDirDeriv_thetaAlt {d s : ℕ} {β Lβ r : ℝ} (hr : 0 < r)
    (v : Fin s → EuclideanSpace ℝ (Fin d)) (z w : EuclideanSpace ℝ (Fin d)) :
    dirDerivVec v (regThetaAlt β Lβ d z r) w =
      r ^ (β - (s : ℝ)) • regBumpG β Lβ v (r⁻¹ • (w - z)) + 0 := by
  rw [add_zero, show regThetaAlt β Lβ d z r = fun y ↦ Lβ * r ^ β * bumpProto d β (r⁻¹ • (y - z))
      by ext y; simp [regThetaAlt],
    dirDerivVec_def, iteratedDirDeriv_scaledBump (contDiff_bumpProto d β) β Lβ hr v z w,
    scalarToFin1_smul, scalarToFin1_smul, ← dirDerivVec_def]; rfl

private lemma regObs_thetaAlt_loc {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    {β Lβ r : ℝ} (hr : 0 < r) {z : EuclideanSpace ℝ (Fin d)} {i : Fin n}
    (hi : x i ∉ Metric.ball z r) :
    regObs x (regThetaAlt β Lβ d z r) i = regObs x 0 i := by
  simp [regThetaAlt, regBumpProto_out_zero (β := β) hr hi]

private lemma regObs_psi_chi_le {d n : ℕ} (hn : 0 < n) (hd : 0 < d) {β Lβ R Ccvrsc : ℝ}
    (hβ : 0 < β) (hLβ : 0 < Lβ) {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hCover : HasCoverScaled R x Ccvrsc) {ρMinus ρPlus r : ℝ} (hρMinus : 0 < ρMinus)
    (hr : r ∈ Set.Icc ρMinus ρPlus) (hρ_lo : regRhoMinus d n R Ccvrsc ≤ ρMinus) :
    psiMaxOn (scaledCube d R) (regObs x) (0 : EuclideanSpace ℝ (Fin d) → ℝ)
        (regThetaAlt β Lβ d) r ^ 2 *
        chiCountOn (scaledCube d R)
          (fun (_ : EuclideanSpace ℝ (Fin d) → ℝ) i ↦ x i) 0 r ≤
      ENNReal.ofReal (regAn d n β Ccvrsc Lβ R * r ^ (2 * β + (d : ℝ))) := by
  have hR := hCover.R_pos; have hCcvrsc := hCover.Ccvrsc_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hr_pos := hρMinus.trans_le hr.1
  have hpsi : psiMaxOn (scaledCube d R) (regObs x) 0 (regThetaAlt β Lβ d) r ≤
      ENNReal.ofReal (Lβ * r ^ β * regM0 β) :=
    psiMaxOn_le_of_forall fun z _ i ↦ by
      simp only [regObs_apply, Pi.zero_apply, scalarToFin1_zero, sub_zero, norm_scalarToFin1,
        regThetaAlt, scaledShift_apply, add_zero, abs_mul, abs_of_pos hLβ,
        abs_of_pos (Real.rpow_pos_of_pos hr_pos β)]
      exact mul_le_mul_of_nonneg_left ((regBump_bounds hd hβ).1 _) (by positivity)
  have hchi : chiCountOn (scaledCube d R)
      (fun (_ : EuclideanSpace ℝ (Fin d) → ℝ) i ↦ x i) 0 r ≤
      ENNReal.ofReal ((2 : ℝ) ^ d * Ccvrsc * R ^ (-(d : ℝ)) * r ^ (d : ℝ) * (n : ℝ)) := by
    refine chiCountOn_le_of_ball_two_mul fun y hy ↦ ?_
    have hmul := (div_le_iff₀ hn_pos).mp (hCover.2.2 y hy (2 * r) (by positivity))
    rw [max_mul_of_nonneg _ _ hn_pos.le, one_div_mul_cancel hn_pos.ne'] at hmul
    have hrew : Ccvrsc * (2 * r / R) ^ d * (n : ℝ) =
        (2 : ℝ) ^ d * Ccvrsc * R ^ (-(d : ℝ)) * r ^ (d : ℝ) * (n : ℝ) := by
      rw [div_eq_mul_inv, mul_pow, mul_pow, inv_pow, ← Real.rpow_natCast R d,
        ← Real.rpow_neg hR.le, Real.rpow_natCast r d]; ring
    have hge1 : 1 ≤ (2 : ℝ) ^ d * Ccvrsc * R ^ (-(d : ℝ)) * r ^ (d : ℝ) * (n : ℝ) := by
      have hr1 : (1 / 2 : ℝ) * R * (Ccvrsc * (n : ℝ)) ^ (-(1 / (d : ℝ))) ≤ r := hρ_lo.trans hr.1
      have hd_pow := Real.rpow_le_rpow (by positivity)
        (show (Ccvrsc * (n : ℝ)) ^ (-(1 / (d : ℝ))) ≤ 2 * r / R by
          rw [le_div_iff₀ hR]; nlinarith) hd_pos.le
      rw [← Real.rpow_mul (by positivity),
        show -(1 / (d : ℝ)) * (d : ℝ) = -1 by field_simp [hd_pos.ne'],
        Real.rpow_neg_one, Real.rpow_natCast] at hd_pow
      have := mul_le_mul_of_nonneg_left hd_pow (by positivity : 0 ≤ Ccvrsc * (n : ℝ))
      rw [mul_inv_cancel₀ (by positivity)] at this; linarith
    exact hmul.trans (by rw [hrew]; exact (max_eq_right hge1).le)
  refine (mul_le_mul' (pow_le_pow_left' hpsi 2) hchi).trans_eq ?_
  have := regM0_pos β
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hr2 : (r ^ β) ^ 2 = r ^ (2 * β) := by
    rw [← Real.rpow_natCast (r ^ β) 2, ← Real.rpow_mul hr_pos.le]; ring_nf
  rw [Real.rpow_add hr_pos, mul_pow, mul_pow, hr2]; dsimp [regAn]; ring

private lemma regAdd_multi {d n s : ℕ} (hd : 0 < d) {β Lβ : ℝ} (hβ : 0 < β) (hLβ : 0 < Lβ)
    (v : Fin s → EuclideanSpace ℝ (Fin d)) {L : Fin (strictFloorNat β + 1) → ℝ} (hL : ∀ k, 0 < L k)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ regRmax β L Lβ)
    (J : ℕ) (z : Fin J → EuclideanSpace ℝ (Fin d)) (hsep : Pairwise fun i j ↦ 2 * r ≤ ‖z i - z j‖) :
    ∃ θ ∈ holderClassScalar d β L Lβ,
      (∀ w, dirDerivVec v θ w - dirDerivVec v 0 w =
        ∑ j : Fin J, (dirDerivVec v (regThetaAlt β Lβ d (z j) r) w - dirDerivVec v 0 w)) ∧
      (∀ i : Fin n, regObs x θ i - regObs x 0 i =
        ∑ j : Fin J, (regObs x (regThetaAlt β Lβ d (z j) r) i - regObs x 0 i)) := by
  set h := bumpProto d β
  obtain ⟨hh0_bound, hh_bound⟩ := regBump_bounds hd hβ
  let g_j : Fin J → EuclideanSpace ℝ (Fin d) → ℝ := fun j ↦ regThetaAlt β Lβ d (z j) r
  have hg_cd : ∀ j, ContDiff ℝ ∞ (g_j j) := fun j ↦ by
    rw [show g_j j = fun y ↦ Lβ * r ^ β * h (r⁻¹ • (y - z j)) + 0 by
      ext y; simp [g_j, regThetaAlt, h]]
    exact (contDiff_const.mul ((contDiff_bumpProto d β).comp
      ((contDiff_id.sub contDiff_const).const_smul r⁻¹))).add contDiff_const
  have h2h : (fun y ↦ 2 * h y) ∈ holderSeminormClass d β 1 := by
    have hhalf := bumpProto_mem_holderSeminormClass_half d β
    by_cases hβ1 : β ≤ 1
    · rw [mem_holderSeminormClass_of_mem_Ioc ⟨hβ, hβ1⟩] at hhalf ⊢
      intro x₁ x₂; rw [← mul_sub, abs_mul, abs_of_pos two_pos]; linarith [hhalf x₁ x₂]
    · rw [mem_holderSeminormClass_of_one_lt (not_le.mp hβ1)] at hhalf ⊢
      refine ⟨isTimesDifferentiable_of_contDiff_top
        (contDiff_const.mul (contDiff_bumpProto d β)) _, fun x₁ x₂ ↦ ?_⟩
      have hd2 : ∀ y, iteratedFDeriv ℝ (strictFloorNat β) ((2 : ℝ) • h) y =
          (2 : ℝ) • iteratedFDeriv ℝ (strictFloorNat β) h y := fun y ↦
        iteratedFDeriv_const_smul_apply ((contDiff_bumpProto d β).contDiffAt.of_le (by simp))
      change ‖iteratedFDeriv ℝ (strictFloorNat β) ((2 : ℝ) • h) x₁ -
        iteratedFDeriv ℝ (strictFloorNat β) ((2 : ℝ) • h) x₂‖ ≤ _
      rw [hd2 x₁, hd2 x₂, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
      linarith [hhalf.2 x₁ x₂]
  have hg_semi : ∀ j, g_j j ∈ holderSeminormClass d β (Lβ / 2) := fun j ↦ by
    rw [show g_j j = scaledShift β (Lβ / 2) r 0 (z j) (fun y ↦ 2 * h y) by
      ext y; simp [g_j, regThetaAlt, h]; ring]
    exact (mem_holderClassScalar_iff.mp (scaledShift_mem_holderClassScalar hβ h2h
      (isTimesDifferentiable_of_contDiff_top (contDiff_const.mul (contDiff_bumpProto d β)) _)
      (half_pos hLβ) hr_pos (z := z j) (b := 0)
      (Lbound := fun k ↦ Lβ * r ^ (β - (k.1 : ℝ)) * regM0 β) (Lβ := Lβ / 2)
      (M := fun _ ↦ 2 * regM0 β)
      (fun y ↦ by
        rw [abs_mul, abs_of_pos two_pos]
        exact mul_le_mul_of_nonneg_left (hh0_bound y) two_pos.le)
      (fun k _ y ↦ by
        change ‖iteratedFDeriv ℝ k.1 ((2 : ℝ) • h) y‖ ≤ 2 * regM0 β
        rw [iteratedFDeriv_const_smul_apply ((contDiff_bumpProto d β).contDiffAt.of_le (by simp)),
          norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
        exact mul_le_mul_of_nonneg_left (hh_bound k.1 (Nat.lt_succ_iff.mp k.2) y) two_pos.le)
      (by simp only [Fin.val_zero, CharP.cast_eq_zero, sub_zero, abs_zero, add_zero]
          have := mul_nonneg (mul_nonneg hLβ.le (Real.rpow_nonneg hr_pos.le β)) (regM0_pos β).le
          linarith)
      (fun k _ ↦ by ring_nf; exact le_rfl) le_rfl)).1
  have hcond1 := (scaledShift_cond_one_iff_three hβ hLβ hr_pos (fun _ ↦ regM0_pos β)
    (by rw [abs_zero]; exact hL 0) (fun k _ ↦ (hL k).le)).mpr (by
      have hr_sc := hr_le.trans (rmax_le_rmaxScale hβ hL hLβ)
      refine ⟨by rw [abs_zero]; exact hL 0, le_rfl, ?_, fun k hk ↦ ?_⟩
      · have h0_le := rmaxScale_le (Lbound := L) (Lβ := Lβ) (b := (0 : ℝ)) (M := fun _ ↦ regM0 β) 0
        simp only [↓reduceIte, abs_zero, sub_zero] at h0_le
        rw [abs_zero, sub_zero]; exact hr_sc.trans h0_le
      · have hk_le := rmaxScale_le (Lbound := L) (Lβ := Lβ) (b := (0 : ℝ)) (M := fun _ ↦ regM0 β) k
        simp only [hk, ↓reduceIte] at hk_le; exact hr_sc.trans hk_le)
  have hcond1_0 : Lβ * r ^ β * regM0 β ≤ L 0 := by
    have h0 := hcond1.1; rwa [abs_zero, add_zero] at h0
  have hg_bound : ∀ k : Fin (strictFloorNat β + 1), ∀ j w,
      ‖iteratedFDeriv ℝ k.1 (g_j j) w‖ ≤ (2 * L k) / 2 := fun k j w ↦ by
    rw [show g_j j = fun y ↦ (Lβ * r ^ β) * h (r⁻¹ • (y - z j)) by
        ext y; simp [g_j, regThetaAlt, h],
      iteratedFDeriv_affine_contDiff (contDiff_bumpProto d β) (Lβ * r ^ β) r (z j) w,
      norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (mul_pos hLβ (Real.rpow_pos_of_pos hr_pos β)),
      abs_pow, abs_of_pos (inv_pos.mpr hr_pos)]
    have hpow : r ^ β * r⁻¹ ^ k.1 = r ^ (β - (k.1 : ℝ)) := by
      rw [inv_pow, Real.rpow_sub hr_pos, Real.rpow_natCast, div_eq_mul_inv]
    have hbk := hh_bound k.1 (Nat.lt_succ_iff.mp k.2) (r⁻¹ • (w - z j))
    rw [show (2 * L k) / 2 = L k by ring]
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [Fin.val_zero, pow_zero, mul_one]
      exact (mul_le_mul_of_nonneg_left hbk (by positivity)).trans hcond1_0
    · calc Lβ * r ^ β * r⁻¹ ^ k.1 * ‖iteratedFDeriv ℝ k.1 h (r⁻¹ • (w - z j))‖
          = Lβ * r ^ (β - (k.1 : ℝ)) * ‖iteratedFDeriv ℝ k.1 h (r⁻¹ • (w - z j))‖ := by
            linear_combination Lβ * ‖iteratedFDeriv ℝ k.1 h (r⁻¹ • (w - z j))‖ * hpow
        _ ≤ Lβ * r ^ (β - (k.1 : ℝ)) * regM0 β := by gcongr
        _ ≤ L k := hcond1.2.1 k hk
  have hθ_mem := add_tsum_mem_holderClassScalar_of_disjoint_balls hd hβ
    (fun i j hij ↦ by simpa [dist_eq_norm] using hsep hij)
    (fun j w hw ↦ by
      by_contra hnot; exact hw (by simp [g_j, regThetaAlt, regBumpProto_out_zero hr_pos hnot]))
    hg_cd (fun _ ↦ ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩)
    (L_pert := fun k ↦ 2 * L k) (Lβ_pert := Lβ) hLβ.le hg_semi hg_bound
    (c := 0) (by rw [abs_zero, zero_add, show (2 * L 0) / 2 = L 0 by ring])
    (fun k _ ↦ by rw [show (2 * L k) / 2 = L k by ring]) le_rfl (fun k ↦ by linarith [hL k])
  rw [show (fun w ↦ (0 : ℝ) + ∑' j : Fin J, g_j j w) = fun w ↦ ∑ j : Fin J, g_j j w by
    ext w; simp [tsum_fintype]] at hθ_mem
  refine ⟨fun w ↦ ∑ j : Fin J, g_j j w, hθ_mem, fun w ↦ ?_, fun i ↦ by
    simp [regObs_apply, scalarToFin1_sum, g_j]⟩
  simp only [regDirDeriv_zero, sub_zero]
  simp only [dirDerivVec_def, iteratedDirDeriv_def]
  rw [← scalarToFin1_sum]; congr 1
  rw [show (fun y ↦ ∑ j : Fin J, g_j j y) = ∑ j : Fin J, g_j j by ext y; simp]
  have hiter : iteratedFDeriv ℝ s (∑ j : Fin J, g_j j) w =
      ∑ j : Fin J, iteratedFDeriv ℝ s (g_j j) w := by
    rw [Finset.sum_fn]
    exact iteratedFDeriv_fun_sum_apply fun j _ ↦ (hg_cd j).contDiffAt.of_le (by simp)
  rw [hiter, sum_apply]

lemma minimax_mono_threshold {Y Θ E : Type*} [MeasurableSpace Y] [Nonempty Θ]
    [Nonempty E] (μ : Θ → Measure Y) [∀ θ, IsProbabilityMeasure (μ θ)]
    (loss : (Y → E) → Y → Θ → ℝ≥0∞) {c t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (h : c ≤ ⨅ gHat : Y → E, ⨆ θ : Θ, (μ θ).real {y | ENNReal.ofReal t₂ ≤ loss gHat y θ}) :
    c ≤ ⨅ gHat : Y → E, ⨆ θ : Θ, (μ θ).real {y | ENNReal.ofReal t₁ ≤ loss gHat y θ} := by
  refine h.trans (le_ciInf fun gHat ↦ ?_)
  have hb1 : BddBelow (Set.range fun g' : Y → E ↦
      ⨆ θ : Θ, (μ θ).real {y | ENNReal.ofReal t₂ ≤ loss g' y θ}) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact Real.iSup_nonneg fun _ ↦ measureReal_nonneg⟩
  have hb2 : BddAbove (Set.range fun θ : Θ ↦
      (μ θ).real {y | ENNReal.ofReal t₁ ≤ loss gHat y θ}) :=
    ⟨1, by rintro _ ⟨_, rfl⟩; exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩
  exact (ciInf_le hb1 gHat).trans (ciSup_le fun θ ↦
    (measureReal_mono fun y hy ↦ (ENNReal.ofReal_le_ofReal ht).trans hy).trans (le_ciSup hb2 θ))

lemma reg_hr_lo_helper {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {K β R Cnoise Ccvrsc Lβ : ℝ} (_hK : 0 ≤ K)
    (hcond : K * (2 : ℝ) ^ (-(2 * β)) * (regM0 β) ^ 2 * Cnoise * Lβ ^ 2 ≤
      (Ccvrsc * R ^ (-(d : ℝ)) * (n : ℝ)) ^ (2 * β / (d : ℝ)))
    (_hCnoise : 0 < Cnoise) (hR : 0 < R) (hCcvrsc : 0 < Ccvrsc) (_hLβ : 0 < Lβ) :
    K * Cnoise * regAn d n β Ccvrsc Lβ R ≤
      (regRhoMinus d n R Ccvrsc) ^ (-(2 * β + (d : ℝ))) := by
  rw [rhoMinus_rpow_neg_gamma hd hn hR hCcvrsc]
  have h2c : (2 : ℝ) ^ (2 * β) * (2 : ℝ) ^ (-(2 * β)) = 1 := by
    rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcond (by positivity : 0 ≤ (2 : ℝ) ^ (2 * β)))
    (by positivity : 0 ≤ (2 : ℝ) ^ d * Ccvrsc * R ^ (-(d : ℝ)) * (n : ℝ))
  have hlhs : (2 : ℝ) ^ (2 * β) *
      (K * (2 : ℝ) ^ (-(2 * β)) * (regM0 β) ^ 2 * Cnoise * Lβ ^ 2) *
      ((2 : ℝ) ^ d * Ccvrsc * R ^ (-(d : ℝ)) * (n : ℝ)) =
      K * Cnoise * regAn d n β Ccvrsc Lβ R := by
    dsimp [regAn]
    linear_combination K * (regM0 β) ^ 2 * Cnoise * Lβ ^ 2 *
      ((2 : ℝ) ^ d * Ccvrsc * R ^ (-(d : ℝ)) * (n : ℝ)) * h2c
  exact hlhs ▸ hmul

lemma reg_hr_hi_helper {d n : ℕ} {c_hi K β R Cnoise Ccvrsc Lβ rmax : ℝ}
    (hK : 0 < K) (_hc_hi : 0 ≤ c_hi)
    (hcond : c_hi / K * Cnoise⁻¹ * Ccvrsc⁻¹ * Lβ ^ (-2 : ℝ) *
      max (R ^ (-2 * β)) (R ^ (d : ℝ) * rmax ^ (-(2 * β + (d : ℝ)))) ≤ (n : ℝ))
    (hCnoise : 0 < Cnoise) (hR : 0 < R) (hCcvrsc : 0 < Ccvrsc) (hLβ : 0 < Lβ) :
    c_hi * R ^ (-(d : ℝ)) * max (R ^ (-2 * β)) (R ^ (d : ℝ) * rmax ^ (-(2 * β + (d : ℝ)))) ≤
      K * Cnoise * Ccvrsc * Lβ ^ 2 * R ^ (-(d : ℝ)) * (n : ℝ) := by
  have hmul := mul_le_mul_of_nonneg_left hcond
    (by positivity : 0 ≤ K * Cnoise * Ccvrsc * Lβ ^ 2 * R ^ (-(d : ℝ)))
  have hsimp : (K * Cnoise * Ccvrsc * Lβ ^ 2 * R ^ (-(d : ℝ))) *
      (c_hi / K * Cnoise⁻¹ * Ccvrsc⁻¹ * Lβ ^ (-2 : ℝ) *
        max (R ^ (-2 * β)) (R ^ (d : ℝ) * rmax ^ (-(2 * β + (d : ℝ))))) =
      c_hi * R ^ (-(d : ℝ)) *
        max (R ^ (-2 * β)) (R ^ (d : ℝ) * rmax ^ (-(2 * β + (d : ℝ)))) := by
    calc _ = (K / K) * (Cnoise * Cnoise⁻¹) * (Ccvrsc * Ccvrsc⁻¹) * (Lβ ^ (-2 : ℝ) * Lβ ^ 2) *
          (c_hi * R ^ (-(d : ℝ)) *
            max (R ^ (-2 * β)) (R ^ (d : ℝ) * rmax ^ (-(2 * β + (d : ℝ))))) := by ring
      _ = _ := by rw [div_self hK.ne', mul_inv_cancel₀ hCnoise.ne',
          mul_inv_cancel₀ hCcvrsc.ne', rpow_neg_two_mul_sq hLβ]; ring
  exact hsimp ▸ hmul

lemma reg_minimax_scale_prob {Y Θ E : Type*} [MeasurableSpace Y] [Nonempty Θ]
    [Nonempty E] (μ : Θ → Measure Y) [∀ θ, IsProbabilityMeasure (μ θ)]
    (loss : (Y → E) → Y → Θ → ℝ≥0∞) {C : ℝ} (hC : 0 ≤ C) {t r₀ : ℝ} (ht : t ≤ C * r₀)
    (h : (1 / 4 : ℝ) ≤
      ⨅ gHat : Y → E, ⨆ θ : Θ, (μ θ).real {y | ENNReal.ofReal r₀ ≤ loss gHat y θ}) :
    (1 / 4 : ℝ) ≤
      ⨅ gHat : Y → E, ⨆ θ : Θ,
        (μ θ).real {y | ENNReal.ofReal t ≤ ENNReal.ofReal C * loss gHat y θ} := by
  refine h.trans (le_ciInf fun gHat ↦ ?_)
  have hb1 : BddBelow (Set.range fun g' : Y → E ↦
      ⨆ θ : Θ, (μ θ).real {y | ENNReal.ofReal r₀ ≤ loss g' y θ}) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact Real.iSup_nonneg fun _ ↦ measureReal_nonneg⟩
  have hb2 : BddAbove (Set.range fun θ : Θ ↦
      (μ θ).real {y | ENNReal.ofReal t ≤ ENNReal.ofReal C * loss gHat y θ}) :=
    ⟨1, by rintro _ ⟨_, rfl⟩; exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩
  exact (ciInf_le hb1 gHat).trans (ciSup_le fun θ ↦ (measureReal_mono fun y hy ↦
    (ENNReal.ofReal_le_ofReal ht).trans ((ENNReal.ofReal_mul hC).le.trans
      (mul_le_mul_of_nonneg_left hy zero_le))).trans (le_ciSup hb2 θ))

lemma reg_pt_master {d s n : ℕ} (hd : 0 < d) (hn : 0 < n) {β Lβ R Cnoise Ccvrsc : ℝ}
    (hβ : 0 < β) (hLβ : 0 < Lβ) {L : Fin (strictFloorNat β + 1) → ℝ} (hL : ∀ k, 0 < L k)
    (v : Fin s → EuclideanSpace ℝ (Fin d)) {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {P : Measure (EuclideanSpace ℝ (Fin 1))} [IsProbabilityMeasure P]
    (hNoise : HasNoiseKLBound P Cnoise) (hCover : HasCoverScaled R x Ccvrsc)
    (hr_lo : 2 * Cnoise * regAn d n β Ccvrsc Lβ R ≤
      (regRhoMinus d n R Ccvrsc) ^ (-(2 * β + (d : ℝ))))
    (hr_hi : (regRhoPlus β R L Lβ) ^ (-(2 * β + (d : ℝ))) ≤
      2 * Cnoise * regAn d n β Ccvrsc Lβ R)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ scaledCube d R) :
    (1 / 4 : ℝ) ≤
      ⨅ gHat : (Fin n → EuclideanSpace ℝ (Fin 1)) →
          (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 1)),
        ⨆ f : holderClassScalar d β L Lβ,
          (obsLaw (regObs x f.1) P).real
            {y | ENNReal.ofReal ((1 / 2 : ℝ) * supNorm (regBumpG β Lβ v) *
                (2 * Cnoise * regAn d n β Ccvrsc Lβ R) ^ (-((β - (s : ℝ)) / (2 * β + (d : ℝ))))) ≤
              pointwiseLoss x₀ (gHat y) (dirDerivVec v f.1)} := by
  have hR := hCover.R_pos; have hCcvrsc := hCover.Ccvrsc_pos; have hCnoise := hNoise.pos
  have hθ₀ := regZero_mem (d := d) hβ hLβ hL
  have : Nonempty (holderClassScalar d β L Lβ) := ⟨⟨0, hθ₀⟩⟩
  have hρ := regRhoMinus_pos (d := d) hn hR hCcvrsc
  exact master_pointwise_lower_bound (X := scaledCube d R) (Θ := holderClassScalar d β L Lβ)
    (q := fun _ ↦ x) (u := regObs x) (fTarget := dirDerivVec v) (θ₀ := 0) (v₀ := 0)
    (ζ := β - (s : ℝ)) (ρMinus := regRhoMinus d n R Ccvrsc) (ρPlus := regRhoPlus β R L Lβ)
    (θAlt := regThetaAlt β Lβ d) (a_n := regAn d n β Ccvrsc Lβ R) (γ := 2 * β + (d : ℝ))
    hNoise (regBumpG_cont β Lβ v) (regBumpG_supp hd β Lβ v) hθ₀
    (fun w _ ↦ regDirDeriv_zero v w) hρ (regRhoPlus_pos hL hLβ hR)
    (fun r hr z _ ↦ regThetaAlt_mem hd hβ hL hLβ hρ (hr.2.trans (min_le_right _ _)) hr.1 z)
    (fun r hr z _ w _ ↦ regDirDeriv_thetaAlt (hρ.trans_le hr.1) v z w)
    (fun r hr z _ i hi ↦ regObs_thetaAlt_loc x (hρ.trans_le hr.1) hi)
    (regAn_pos hn hCcvrsc hLβ hR) (by positivity)
    (fun r hr ↦ regObs_psi_chi_le hn hd hβ hLβ hCover hρ hr le_rfl) hr_lo hr_hi hx₀

lemma reg_sup_master {d s n : ℕ} {β : ℝ} (hd : 0 < d) (hn : 0 < n)
    {Lβ R Cnoise Ccvrsc : ℝ} (hβ : 0 < β) (hLβ : 0 < Lβ)
    {L : Fin (strictFloorNat β + 1) → ℝ} (hL : ∀ k, 0 < L k)
    (v : Fin s → EuclideanSpace ℝ (Fin d)) {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {P : Measure (EuclideanSpace ℝ (Fin 1))} [IsProbabilityMeasure P]
    (hNoise : HasNoiseKLBound P Cnoise) (hCover : HasCoverScaled R x Ccvrsc)
    (ha_max : max 2 (((d : ℝ) / (12 * (2 * β + (d : ℝ)) * Cnoise *
        ((R / 4) ^ d) ^ ((2 * β + (d : ℝ)) / (d : ℝ)))) ^ 4) ≤ regAn d n β Ccvrsc Lβ R)
    (hr_lo : (12 * (2 * β + (d : ℝ)) * Cnoise / (d : ℝ)) * regAn d n β Ccvrsc Lβ R *
        (Real.log (regAn d n β Ccvrsc Lβ R))⁻¹ ≤
      (regRhoMinus d n R Ccvrsc) ^ (-(2 * β + (d : ℝ))))
    (hr_hi : (regRhoPlus β R L Lβ) ^ (-(2 * β + (d : ℝ))) ≤
      (12 * (2 * β + (d : ℝ)) * Cnoise / (d : ℝ)) * regAn d n β Ccvrsc Lβ R *
        (Real.log (regAn d n β Ccvrsc Lβ R))⁻¹) :
    (1 / 4 : ℝ) ≤
      ⨅ gHat : (Fin n → EuclideanSpace ℝ (Fin 1)) →
          (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 1)),
        ⨆ f : holderClassScalar d β L Lβ,
          (obsLaw (regObs x f.1) P).real
            {y | ENNReal.ofReal ((1 / 2 : ℝ) * supNorm (regBumpG β Lβ v) *
                ((12 * (2 * β + (d : ℝ)) * Cnoise / (d : ℝ)) * regAn d n β Ccvrsc Lβ R *
                  (Real.log (regAn d n β Ccvrsc Lβ R))⁻¹) ^
                  (-((β - (s : ℝ)) / (2 * β + (d : ℝ))))) ≤
              supLoss (scaledCube d R) (gHat y) (dirDerivVec v f.1)} := by
  have hR := hCover.R_pos; have hCcvrsc := hCover.Ccvrsc_pos; have hCnoise := hNoise.pos
  have hθ₀ := regZero_mem (d := d) hβ hLβ hL
  have : Nonempty (holderClassScalar d β L Lβ) := ⟨⟨0, hθ₀⟩⟩
  have hρ := regRhoMinus_pos (d := d) hn hR hCcvrsc
  exact master_sup_lower_bound hd (X := scaledCube d R) (Θ := holderClassScalar d β L Lβ)
    (q := fun _ ↦ x) (u := regObs x) (fTarget := dirDerivVec v) (θ₀ := 0) (v₀ := 0)
    (ζ := β - (s : ℝ)) (ρMinus := regRhoMinus d n R Ccvrsc) (ρPlus := regRhoPlus β R L Lβ)
    (θAlt := regThetaAlt β Lβ d) (a_n := regAn d n β Ccvrsc Lβ R) (γ := 2 * β + (d : ℝ))
    hNoise (regBumpG_cont β Lβ v) (regBumpG_supp hd β Lβ v) hθ₀
    (fun w _ ↦ regDirDeriv_zero v w) hρ (regRhoPlus_pos hL hLβ hR)
    (fun r hr z _ ↦ regThetaAlt_mem hd hβ hL hLβ hρ (hr.2.trans (min_le_right _ _)) hr.1 z)
    (fun r hr z _ w _ ↦ regDirDeriv_thetaAlt (hρ.trans_le hr.1) v z w)
    (fun r hr z _ i hi ↦ regObs_thetaAlt_loc x (hρ.trans_le hr.1) hi) (by positivity)
    (fun r hr ↦ regObs_psi_chi_le hn hd hβ hLβ hCover hρ hr le_rfl)
    (hasInnerBallPacking_scaledCube d hR hρ (min_le_left _ _)) ha_max hr_lo hr_hi

lemma reg_lp_master {d s n : ℕ} (hd : 0 < d) (hn : 0 < n) {β p Lβ R Cnoise Ccvrsc : ℝ}
    (hβ : 0 < β) (hp : 1 ≤ p) (hLβ : 0 < Lβ)
    {L : Fin (strictFloorNat β + 1) → ℝ} (hL : ∀ k, 0 < L k)
    (v : Fin s → EuclideanSpace ℝ (Fin d)) {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {P : Measure (EuclideanSpace ℝ (Fin 1))} [IsProbabilityMeasure P]
    (hNoise : HasNoiseKLBound P Cnoise) (hCover : HasCoverScaled R x Ccvrsc)
    (hr_lo : 36 * Cnoise * regAn d n β Ccvrsc Lβ R ≤
      (regRhoMinus d n R Ccvrsc) ^ (-(2 * β + (d : ℝ))))
    (hr_hi : (regRhoPlus β R L Lβ) ^ (-(2 * β + (d : ℝ))) ≤
      36 * Cnoise * regAn d n β Ccvrsc Lβ R)
    (ha_pack : ((1 / 8 : ℝ) * (R / 4) ^ d) ^ (-((2 * β + (d : ℝ)) / (d : ℝ))) ≤
      36 * Cnoise * regAn d n β Ccvrsc Lβ R) :
    (1 / 4 : ℝ) ≤
      ⨅ gHat : (Fin n → EuclideanSpace ℝ (Fin 1)) →
          (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 1)),
        ⨆ f : holderClassScalar d β L Lβ,
          (obsLaw (regObs x f.1) P).real
            {y | ENNReal.ofReal ((2 : ℝ) ^ (-1 - 3 / p) * ((R / 4) ^ d) ^ (1 / p) *
                lpNorm (regBumpG β Lβ v) (ENNReal.ofReal p) volume *
                (36 * Cnoise * regAn d n β Ccvrsc Lβ R) ^
                  (-((β - (s : ℝ)) / (2 * β + (d : ℝ))))) ≤
              euclideanLpLoss (scaledCube d R) p (gHat y) (dirDerivVec v f.1)} := by
  have hR := hCover.R_pos; have hCcvrsc := hCover.Ccvrsc_pos; have hCnoise := hNoise.pos
  have hθ₀ := regZero_mem (d := d) hβ hLβ hL
  have : Nonempty (holderClassScalar d β L Lβ) := ⟨⟨0, hθ₀⟩⟩
  have hρ := regRhoMinus_pos (d := d) hn hR hCcvrsc
  exact master_lp_lower_bound hd (X := scaledCube d R) (Θ := holderClassScalar d β L Lβ)
    (q := fun _ ↦ x) (u := regObs x) (fTarget := dirDerivVec v) (θ₀ := 0) (v₀ := 0)
    (ζ := β - (s : ℝ)) (ρMinus := regRhoMinus d n R Ccvrsc) (ρPlus := regRhoPlus β R L Lβ)
    (θAlt := regThetaAlt β Lβ d) (a_n := regAn d n β Ccvrsc Lβ R) (γ := 2 * β + (d : ℝ))
    hNoise (regBumpG_cont β Lβ v) (regBumpG_supp hd β Lβ v) hθ₀
    (fun w _ ↦ regDirDeriv_zero v w) hp hρ (regRhoPlus_pos hL hLβ hR)
    (fun r hr z _ w _ ↦ regDirDeriv_thetaAlt (hρ.trans_le hr.1) v z w)
    (fun r hr z _ i hi ↦ regObs_thetaAlt_loc x (hρ.trans_le hr.1) hi)
    (regAn_pos hn hCcvrsc hLβ hR) (by positivity)
    (fun r hr ↦ regObs_psi_chi_le hn hd hβ hLβ hCover hρ hr le_rfl)
    (hasInnerBallPacking_scaledCube d hR hρ (min_le_left _ _))
    (fun r hr J z _ hsep ↦ by
      obtain ⟨θ, hθm, hf, hu⟩ := regAdd_multi hd hβ hLβ v hL x (hρ.trans_le hr.1)
        (hr.2.trans (min_le_right _ _)) J z hsep
      exact ⟨θ, hθm, fun w _ ↦ hf w, hu⟩)
    hr_lo hr_hi ha_pack

end

end Papers.arxiv_2407_14993
