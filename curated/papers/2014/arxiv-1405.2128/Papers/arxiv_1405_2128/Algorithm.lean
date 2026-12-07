module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaohao Cai, "Variational Image
   Segmentation Model Coupled with Image Restoration Achievements", arXiv:1405.2128 (v1),
   https://arxiv.org/abs/1405.2128. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_1405_2128.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Alternating Minimization Updates, ADMM Reformulation, and Segmentation

This module formalizes Section 3 of Xiaohao Cai, *Variational Image Segmentation Model Coupled
with Image Restoration Achievements* (`arXiv:1405.2128v1`):

1. Closed-form optimality and convexity of the discrete and continuous `c`-updates (Eq. `(14)`).
2. Normal-equation characterization of the discrete Gaussian `g`-update, positive definiteness
   and unique optimality of Eq. `(13)` under full observation (`ω ≡ 1`), and an explicit
   counterexample showing that Eq. `(13)` fails to minimize the inpainting energy under both
   operator groupings when missing pixels are coupled through the blur operator `A`.
3. Equivalence of the constrained ADMM reformulation (Eq. `(15)`), definition of the ADMM
   iteration (Eq. `(16)`), and full domain coverage of the segmentation extraction rule
   (Eq. `(17)`).

All results are proved under standard Lean axioms.
-/

public section

open Matrix MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_1405_2128

/-! ### Closed-Form `c`-Update -/

/-- Discrete closed-form `c`-update: weighted mean of `g` against `ω * u_i`. -/
noncomputable def discreteCUpdate {K N : ℕ} (ω : Fin N → ℝ) (u : Fin K → Fin N → ℝ)
    (g : Fin N → ℝ) (i : Fin K) : ℝ :=
  (∑ j : Fin N, g j * ω j * u i j) / (∑ j : Fin N, ω j * u i j)

/-- Unfolding lemma for `discreteCUpdate`. -/
theorem discreteCUpdate_def {K N : ℕ} (ω : Fin N → ℝ) (u : Fin K → Fin N → ℝ)
    (g : Fin N → ℝ) (i : Fin K) :
    discreteCUpdate ω u g i =
      (∑ j : Fin N, g j * ω j * u i j) / (∑ j : Fin N, ω j * u i j) := by rfl

/-- Exact quadratic decomposition of the `i`-th discrete segmentation fidelity term around
`discreteCUpdate ω u g i`. -/
theorem discreteSegFidelity_c_decomp {K N : ℕ} (ω : Fin N → ℝ) (u : Fin K → Fin N → ℝ)
    (c : Fin K → ℝ) (g : Fin N → ℝ) (i : Fin K)
    (hW : ∑ j : Fin N, ω j * u i j ≠ 0) :
    ∑ j : Fin N, (g j - c i) ^ 2 * ω j * u i j =
      ∑ j : Fin N, (g j - discreteCUpdate ω u g i) ^ 2 * ω j * u i j +
        (∑ j : Fin N, ω j * u i j) * (c i - discreteCUpdate ω u g i) ^ 2 := by
  set cStar : ℝ := discreteCUpdate ω u g i
  set W : ℝ := ∑ j : Fin N, ω j * u i j
  have hcStar : W * cStar = ∑ j : Fin N, g j * ω j * u i j := by
    dsimp [cStar, W]
    rw [discreteCUpdate_def, mul_div_cancel₀ _ hW]
  have hcross : ∑ j : Fin N, (g j - cStar) * ω j * u i j = 0 := by
    have h1 : ∑ j : Fin N, (g j - cStar) * ω j * u i j =
        (∑ j : Fin N, g j * ω j * u i j) - cStar * ∑ j : Fin N, ω j * u i j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [h1, ← hcStar]
    dsimp [W]
    ring
  have hexpand : ∑ j : Fin N, (g j - c i) ^ 2 * ω j * u i j =
      (∑ j : Fin N, (g j - cStar) ^ 2 * ω j * u i j) +
        2 * (cStar - c i) * (∑ j : Fin N, (g j - cStar) * ω j * u i j) +
        (∑ j : Fin N, ω j * u i j) * (c i - cStar) ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hexpand, hcross]
  ring

/-- The discrete `c`-update is the unique global minimizer of `c ↦ discreteEnergy D μ lam Φ ω u c g`
over `Set.univ` whenever `0 < lam` and each phase has strictly positive total weight. -/
theorem discreteCUpdate_isUniqueMin {K N M : ℕ} (D : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ))
    (μ lam : ℝ) (Φ : (Fin N → ℝ) → ℝ) (ω : Fin N → ℝ)
    (u : Fin K → Fin N → ℝ) (g : Fin N → ℝ)
    (hlam : 0 < lam) (hW : ∀ i : Fin K, 0 < ∑ j : Fin N, ω j * u i j) :
    IsMinOn (fun c ↦ discreteEnergy D μ lam Φ ω u c g) Set.univ (discreteCUpdate ω u g) ∧
      ∀ c : Fin K → ℝ,
        IsMinOn (fun c' ↦ discreteEnergy D μ lam Φ ω u c' g) Set.univ c →
          c = discreteCUpdate ω u g := by
  have hdiff : ∀ c : Fin K → ℝ,
      discreteEnergy D μ lam Φ ω u c g -
        discreteEnergy D μ lam Φ ω u (discreteCUpdate ω u g) g =
        lam * ∑ i : Fin K,
          (∑ j : Fin N, ω j * u i j) * (c i - discreteCUpdate ω u g i) ^ 2 := by
    intro c
    rw [discreteEnergy_def, discreteEnergy_def, discreteSegFidelity_def, discreteSegFidelity_def]
    have hsum :
        (∑ i : Fin K, ∑ j : Fin N, (g j - c i) ^ 2 * ω j * u i j) -
          (∑ i : Fin K, ∑ j : Fin N,
            (g j - discreteCUpdate ω u g i) ^ 2 * ω j * u i j) =
          ∑ i : Fin K,
            (∑ j : Fin N, ω j * u i j) * (c i - discreteCUpdate ω u g i) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [discreteSegFidelity_c_decomp ω u c g i (ne_of_gt (hW i))]
      ring
    calc
      μ * Φ g + lam * (∑ i : Fin K, ∑ j : Fin N, (g j - c i) ^ 2 * ω j * u i j) +
          discreteTV D u -
        (μ * Φ g + lam * (∑ i : Fin K, ∑ j : Fin N,
          (g j - discreteCUpdate ω u g i) ^ 2 * ω j * u i j) + discreteTV D u)
      _ = lam * ((∑ i : Fin K, ∑ j : Fin N, (g j - c i) ^ 2 * ω j * u i j) -
          (∑ i : Fin K, ∑ j : Fin N,
            (g j - discreteCUpdate ω u g i) ^ 2 * ω j * u i j)) := by ring
      _ = lam * ∑ i : Fin K,
          (∑ j : Fin N, ω j * u i j) * (c i - discreteCUpdate ω u g i) ^ 2 := by rw [hsum]
  have hmin : IsMinOn (fun c ↦ discreteEnergy D μ lam Φ ω u c g) Set.univ
      (discreteCUpdate ω u g) := by
    rw [isMinOn_iff]
    intro c _
    have hnonneg :
        0 ≤ lam * ∑ i : Fin K,
          (∑ j : Fin N, ω j * u i j) * (c i - discreteCUpdate ω u g i) ^ 2 := by
      refine mul_nonneg hlam.le (Finset.sum_nonneg fun i _ ↦ ?_)
      exact mul_nonneg (hW i).le (sq_nonneg _)
    linarith [hdiff c]
  refine ⟨hmin, fun c hc ↦ ?_⟩
  have hle : discreteEnergy D μ lam Φ ω u c g ≤
      discreteEnergy D μ lam Φ ω u (discreteCUpdate ω u g) g :=
    isMinOn_iff.mp hc _ (Set.mem_univ _)
  have hge : discreteEnergy D μ lam Φ ω u (discreteCUpdate ω u g) g ≤
      discreteEnergy D μ lam Φ ω u c g :=
    isMinOn_iff.mp hmin _ (Set.mem_univ _)
  have hzero :
      ∑ i : Fin K, (∑ j : Fin N, ω j * u i j) * (c i - discreteCUpdate ω u g i) ^ 2 = 0 := by
    have hprod : lam * ∑ i : Fin K,
        (∑ j : Fin N, ω j * u i j) * (c i - discreteCUpdate ω u g i) ^ 2 = 0 := by
      linarith [hdiff c]
    exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hlam)
  funext i
  have hterm :
      (∑ j : Fin N, ω j * u i j) * (c i - discreteCUpdate ω u g i) ^ 2 = 0 := by
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (hW k).le (sq_nonneg _)).mp hzero
    exact hall i (Finset.mem_univ i)
  have hsq : (c i - discreteCUpdate ω u g i) ^ 2 = 0 :=
    (mul_eq_zero.mp hterm).resolve_left (ne_of_gt (hW i))
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Convex combination bound for `discreteCUpdate`: if `g` lies in `[a, b]` pointwise and the
weights `ω_j u_{i,j}` are nonnegative with strictly positive sum, then `discreteCUpdate ω u g i`
lies in `[a, b]`. -/
theorem discreteCUpdate_mem_Icc {K N : ℕ} {a b : ℝ} (ω : Fin N → ℝ)
    (u : Fin K → Fin N → ℝ) (g : Fin N → ℝ) (i : Fin K)
    (hg : ∀ j : Fin N, g j ∈ Set.Icc a b)
    (hω : ∀ j : Fin N, 0 ≤ ω j) (hu : ∀ j : Fin N, 0 ≤ u i j)
    (hW : 0 < ∑ j : Fin N, ω j * u i j) :
    discreteCUpdate ω u g i ∈ Set.Icc a b := by
  rw [discreteCUpdate_def]
  constructor
  · rw [le_div_iff₀ hW, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hw : 0 ≤ ω j * u i j := mul_nonneg (hω j) (hu j)
    calc
      a * (ω j * u i j) ≤ g j * (ω j * u i j) :=
        mul_le_mul_of_nonneg_right (hg j).1 hw
      _ = g j * ω j * u i j := by ring
  · rw [div_le_iff₀ hW, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hw : 0 ≤ ω j * u i j := mul_nonneg (hω j) (hu j)
    calc
      g j * ω j * u i j = g j * (ω j * u i j) := by ring
      _ ≤ b * (ω j * u i j) :=
        mul_le_mul_of_nonneg_right (hg j).2 hw

/-- Continuous closed-form `c`-update: weighted integral mean of `g` against `ω * u_i`. -/
noncomputable def continuousCUpdate {K : ℕ} (Ω : TopologicalSpace.Opens ImagePlane)
    (ω : ImagePlane → ℝ) (u : Fin K → ImagePlane → ℝ) (g : L2Domain Ω) (i : Fin K) : ℝ :=
  (∫ x in (Ω : Set ImagePlane), g x * ω x * u i x) /
    (∫ x in (Ω : Set ImagePlane), ω x * u i x)

/-- Unfolding lemma for `continuousCUpdate`. -/
theorem continuousCUpdate_def {K : ℕ} (Ω : TopologicalSpace.Opens ImagePlane)
    (ω : ImagePlane → ℝ) (u : Fin K → ImagePlane → ℝ) (g : L2Domain Ω) (i : Fin K) :
    continuousCUpdate Ω ω u g i =
      (∫ x in (Ω : Set ImagePlane), g x * ω x * u i x) /
        (∫ x in (Ω : Set ImagePlane), ω x * u i x) := by rfl

/-- Helper expanding `∫_Ω (g - t)^2 ω u_i` into a quadratic polynomial in `t`. -/
private theorem continuous_quad_expand {K : ℕ} (Ω : TopologicalSpace.Opens ImagePlane)
    (ω : ImagePlane → ℝ) (u : Fin K → ImagePlane → ℝ) (g : L2Domain Ω) (i : Fin K) (t : ℝ)
    (hg2 : IntegrableOn (fun x ↦ (g x) ^ 2 * ω x * u i x) (Ω : Set ImagePlane))
    (hg1 : IntegrableOn (fun x ↦ g x * ω x * u i x) (Ω : Set ImagePlane))
    (h0 : IntegrableOn (fun x ↦ ω x * u i x) (Ω : Set ImagePlane)) :
    (∫ x in (Ω : Set ImagePlane), (g x - t) ^ 2 * ω x * u i x) =
      (∫ x in (Ω : Set ImagePlane), (g x) ^ 2 * ω x * u i x) -
        2 * t * (∫ x in (Ω : Set ImagePlane), g x * ω x * u i x) +
        t ^ 2 * (∫ x in (Ω : Set ImagePlane), ω x * u i x) := by
  have heq : (fun x ↦ (g x - t) ^ 2 * ω x * u i x) =
      fun x ↦ ((g x) ^ 2 * ω x * u i x - 2 * t * (g x * ω x * u i x)) +
        t ^ 2 * (ω x * u i x) := by
    funext x
    ring
  have h1 : IntegrableOn (fun x ↦ 2 * t * (g x * ω x * u i x)) (Ω : Set ImagePlane) :=
    hg1.const_mul (2 * t)
  have hsub : IntegrableOn
      (fun x ↦ (g x) ^ 2 * ω x * u i x - 2 * t * (g x * ω x * u i x)) (Ω : Set ImagePlane) :=
    hg2.sub h1
  have h2 : IntegrableOn (fun x ↦ t ^ 2 * (ω x * u i x)) (Ω : Set ImagePlane) :=
    h0.const_mul (t ^ 2)
  rw [heq, integral_add hsub h2, integral_sub hg2 h1, integral_const_mul, integral_const_mul]

/-- The continuous `c`-update is the unique global minimizer of
`c ↦ relaxedEnergy Ω ω μ lam Φ u c g` over `Set.univ` under integrability, finite total
variation, and positive phase weights. -/
theorem continuousCUpdate_isUniqueMin {K : ℕ} (Ω : TopologicalSpace.Opens ImagePlane)
    (ω : ImagePlane → ℝ) (μ lam : ℝ) (Φ : L2Domain Ω → ℝ)
    (u : Fin K → ImagePlane → ℝ) (g : L2Domain Ω)
    (hg2 : ∀ i : Fin K, IntegrableOn (fun x ↦ (g x) ^ 2 * ω x * u i x) (Ω : Set ImagePlane))
    (hg1 : ∀ i : Fin K, IntegrableOn (fun x ↦ g x * ω x * u i x) (Ω : Set ImagePlane))
    (h0 : ∀ i : Fin K, IntegrableOn (fun x ↦ ω x * u i x) (Ω : Set ImagePlane))
    (hu_bv : ∀ i : Fin K, TauCeti.totalVariationOn volume Ω (u i) ≠ ⊤)
    (hlam : 0 < lam)
    (hW : ∀ i : Fin K, 0 < ∫ x in (Ω : Set ImagePlane), ω x * u i x) :
    IsMinOn (fun c ↦ relaxedEnergy Ω ω μ lam Φ u c g) Set.univ (continuousCUpdate Ω ω u g) ∧
      ∀ c : Fin K → ℝ,
        IsMinOn (fun c' ↦ relaxedEnergy Ω ω μ lam Φ u c' g) Set.univ c →
          c = continuousCUpdate Ω ω u g := by
  obtain ⟨tv, _, htv_eq⟩ := totalVariationSum_eq_coe_of_ne_top hu_bv
  let E_real : (Fin K → ℝ) → ℝ := fun c ↦
    μ * Φ g + lam * (∑ i : Fin K, ∫ x in (Ω : Set ImagePlane), (g x - c i) ^ 2 * ω x * u i x) +
      tv
  have hE_eq : ∀ c : Fin K → ℝ, relaxedEnergy Ω ω μ lam Φ u c g = (E_real c : EReal) := by
    intro c
    rw [relaxedEnergy_def, htv_eq, ← EReal.coe_add]
  have hdiff : ∀ c : Fin K → ℝ,
      E_real c - E_real (continuousCUpdate Ω ω u g) =
        lam * ∑ i : Fin K,
          (∫ x in (Ω : Set ImagePlane), ω x * u i x) *
            (c i - continuousCUpdate Ω ω u g i) ^ 2 := by
    intro c
    dsimp only [E_real]
    have hsum :
        (∑ i : Fin K, ∫ x in (Ω : Set ImagePlane), (g x - c i) ^ 2 * ω x * u i x) -
          (∑ i : Fin K, ∫ x in (Ω : Set ImagePlane),
            (g x - continuousCUpdate Ω ω u g i) ^ 2 * ω x * u i x) =
          ∑ i : Fin K,
            (∫ x in (Ω : Set ImagePlane), ω x * u i x) *
              (c i - continuousCUpdate Ω ω u g i) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [continuous_quad_expand Ω ω u g i (c i) (hg2 i) (hg1 i) (h0 i),
        continuous_quad_expand Ω ω u g i (continuousCUpdate Ω ω u g i)
          (hg2 i) (hg1 i) (h0 i),
        continuousCUpdate_def]
      have hWi : (∫ x in (Ω : Set ImagePlane), ω x * u i x) ≠ 0 := ne_of_gt (hW i)
      field_simp [hWi]
      ring
    calc
      μ * Φ g + lam * (∑ i : Fin K, ∫ x in (Ω : Set ImagePlane),
          (g x - c i) ^ 2 * ω x * u i x) + tv -
        (μ * Φ g + lam * (∑ i : Fin K, ∫ x in (Ω : Set ImagePlane),
          (g x - continuousCUpdate Ω ω u g i) ^ 2 * ω x * u i x) + tv)
      _ = lam * ((∑ i : Fin K, ∫ x in (Ω : Set ImagePlane),
          (g x - c i) ^ 2 * ω x * u i x) -
          (∑ i : Fin K, ∫ x in (Ω : Set ImagePlane),
            (g x - continuousCUpdate Ω ω u g i) ^ 2 * ω x * u i x)) := by ring
      _ = lam * ∑ i : Fin K,
          (∫ x in (Ω : Set ImagePlane), ω x * u i x) *
            (c i - continuousCUpdate Ω ω u g i) ^ 2 := by rw [hsum]
  have hmin_real : IsMinOn E_real Set.univ (continuousCUpdate Ω ω u g) := by
    rw [isMinOn_iff]
    intro c _
    have hnonneg :
        0 ≤ lam * ∑ i : Fin K,
          (∫ x in (Ω : Set ImagePlane), ω x * u i x) *
            (c i - continuousCUpdate Ω ω u g i) ^ 2 := by
      refine mul_nonneg hlam.le (Finset.sum_nonneg fun i _ ↦ ?_)
      exact mul_nonneg (hW i).le (sq_nonneg _)
    linarith [hdiff c]
  have hmin : IsMinOn (fun c ↦ relaxedEnergy Ω ω μ lam Φ u c g) Set.univ
      (continuousCUpdate Ω ω u g) := by
    rw [isMinOn_iff]
    intro c _
    rw [hE_eq, hE_eq, EReal.coe_le_coe_iff]
    exact isMinOn_iff.mp hmin_real c (Set.mem_univ _)
  refine ⟨hmin, fun c hc ↦ ?_⟩
  have hle_ereal : relaxedEnergy Ω ω μ lam Φ u c g ≤
      relaxedEnergy Ω ω μ lam Φ u (continuousCUpdate Ω ω u g) g :=
    isMinOn_iff.mp hc _ (Set.mem_univ _)
  rw [hE_eq, hE_eq, EReal.coe_le_coe_iff] at hle_ereal
  have hge_real : E_real (continuousCUpdate Ω ω u g) ≤ E_real c :=
    isMinOn_iff.mp hmin_real _ (Set.mem_univ _)
  have hzero :
      ∑ i : Fin K,
        (∫ x in (Ω : Set ImagePlane), ω x * u i x) *
          (c i - continuousCUpdate Ω ω u g i) ^ 2 = 0 := by
    have hprod : lam * ∑ i : Fin K,
        (∫ x in (Ω : Set ImagePlane), ω x * u i x) *
          (c i - continuousCUpdate Ω ω u g i) ^ 2 = 0 := by
      linarith [hdiff c]
    exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hlam)
  funext i
  have hterm :
      (∫ x in (Ω : Set ImagePlane), ω x * u i x) *
        (c i - continuousCUpdate Ω ω u g i) ^ 2 = 0 := by
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (hW k).le (sq_nonneg _)).mp hzero
    exact hall i (Finset.mem_univ i)
  have hsq : (c i - continuousCUpdate Ω ω u g i) ^ 2 = 0 :=
    (mul_eq_zero.mp hterm).resolve_left (ne_of_gt (hW i))
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-! ### Closed-Form `g`-Update and Normal Equations -/

/-- Discrete masked Gaussian data fidelity `∑_j (f_j - (A g)_j)^2 ω_j`. -/
def discreteGaussianFidelity {N : ℕ} (f : Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (ω : Fin N → ℝ) (g : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, (f j - (A.mulVec g) j) ^ 2 * ω j

/-- Unfolding lemma for `discreteGaussianFidelity`. -/
theorem discreteGaussianFidelity_def {N : ℕ} (f : Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (ω : Fin N → ℝ) (g : Fin N → ℝ) :
    discreteGaussianFidelity f A ω g = ∑ j : Fin N, (f j - (A.mulVec g) j) ^ 2 * ω j := by rfl

/-- Normal-equation matrix `μ Aᵀ W A + λ W` where `W = diagonal ω`. -/
def discreteNormalMatrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (ω : Fin N → ℝ)
    (μ lam : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  μ • (Aᵀ * Matrix.diagonal ω * A) + lam • Matrix.diagonal ω

/-- Unfolding lemma for `discreteNormalMatrix`. -/
theorem discreteNormalMatrix_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (ω : Fin N → ℝ)
    (μ lam : ℝ) :
    discreteNormalMatrix A ω μ lam =
      μ • (Aᵀ * Matrix.diagonal ω * A) + lam • Matrix.diagonal ω := by rfl

/-- Normal-equation right-hand side `μ Aᵀ (W f) + λ W (∑_i c_i u_i)` where `W = diagonal ω`. -/
def discreteNormalRhs {K N : ℕ} (f : Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (ω : Fin N → ℝ) (μ lam : ℝ) (u : Fin K → Fin N → ℝ) (c : Fin K → ℝ) : Fin N → ℝ :=
  μ • Aᵀ.mulVec ((Matrix.diagonal ω).mulVec f) +
    lam • (Matrix.diagonal ω).mulVec (fun j ↦ ∑ i : Fin K, c i * u i j)

/-- Unfolding lemma for `discreteNormalRhs`. -/
theorem discreteNormalRhs_def {K N : ℕ} (f : Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (ω : Fin N → ℝ) (μ lam : ℝ) (u : Fin K → Fin N → ℝ) (c : Fin K → ℝ) :
    discreteNormalRhs f A ω μ lam u c =
      μ • Aᵀ.mulVec ((Matrix.diagonal ω).mulVec f) +
        lam • (Matrix.diagonal ω).mulVec (fun j ↦ ∑ i : Fin K, c i * u i j) := by rfl

/-- Helper: quadratic expansion of the discrete Gaussian energy around `gStar` along `h`. -/
private theorem discreteGaussian_quad_diff {K N M : ℕ}
    (D : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ))
    (f : Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (ω : Fin N → ℝ)
    (μ lam : ℝ) (u : Fin K → Fin N → ℝ) (c : Fin K → ℝ)
    (hu : u ∈ discreteSimplex K N) (gStar h : Fin N → ℝ) :
    discreteEnergy D μ lam (discreteGaussianFidelity f A ω) ω u c (gStar + h) -
        discreteEnergy D μ lam (discreteGaussianFidelity f A ω) ω u c gStar =
      2 * dotProduct h
          ((discreteNormalMatrix A ω μ lam).mulVec gStar -
            discreteNormalRhs f A ω μ lam u c) +
        (μ * ∑ j : Fin N, ((A.mulVec h) j) ^ 2 * ω j +
          lam * ∑ j : Fin N, (h j) ^ 2 * ω j) := by
  have hWmul : ∀ x y : Fin N → ℝ,
      dotProduct x ((Matrix.diagonal ω).mulVec y) = ∑ j : Fin N, x j * (ω j * y j) := by
    intro x y
    simp [dotProduct, Matrix.mulVec_diagonal]
  have hAT : ∀ x y : Fin N → ℝ,
      dotProduct x (Aᵀ.mulVec y) = dotProduct (A.mulVec x) y := by
    intro x y
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hquad1 :
      discreteGaussianFidelity f A ω (gStar + h) - discreteGaussianFidelity f A ω gStar =
        2 * dotProduct h
            ((Aᵀ * Matrix.diagonal ω * A).mulVec gStar -
              Aᵀ.mulVec ((Matrix.diagonal ω).mulVec f)) +
          ∑ j : Fin N, ((A.mulVec h) j) ^ 2 * ω j := by
    rw [discreteGaussianFidelity_def, discreteGaussianFidelity_def, ← Finset.sum_sub_distrib]
    rw [Matrix.mulVec_add]
    have hdot :
        dotProduct h
            ((Aᵀ * Matrix.diagonal ω * A).mulVec gStar -
              Aᵀ.mulVec ((Matrix.diagonal ω).mulVec f)) =
          ∑ j : Fin N, (A.mulVec h) j * (ω j * ((A.mulVec gStar) j - f j)) := by
      rw [dotProduct_sub, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hAT, hAT, hWmul, hWmul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hdot, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.add_apply]
    ring
  have hquad2 :
      discreteSegFidelity ω u c (gStar + h) - discreteSegFidelity ω u c gStar =
        2 * dotProduct h
            ((Matrix.diagonal ω).mulVec gStar -
              (Matrix.diagonal ω).mulVec (fun j ↦ ∑ i : Fin K, c i * u i j)) +
          ∑ j : Fin N, (h j) ^ 2 * ω j := by
    rw [discreteSegFidelity_def, discreteSegFidelity_def, ← Finset.sum_sub_distrib]
    have hswap :
        ∑ i : Fin K,
          ((∑ j : Fin N, ((gStar + h) j - c i) ^ 2 * ω j * u i j) -
            (∑ j : Fin N, (gStar j - c i) ^ 2 * ω j * u i j)) =
          ∑ j : Fin N,
            (2 * h j * ω j * (gStar j - ∑ i : Fin K, c i * u i j) + (h j) ^ 2 * ω j) := by
      trans ∑ i : Fin K, ∑ j : Fin N,
          (2 * (gStar j - c i) * h j + (h j) ^ 2) * ω j * u i j
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Pi.add_apply]
        ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsu : ∑ i : Fin K, u i j = 1 := (mem_discreteSimplex_iff.mp hu).2 j
        have hlin :
            ∑ i : Fin K, (2 * (gStar j - c i) * h j + (h j) ^ 2) * ω j * u i j =
              (2 * h j * ω j * gStar j + (h j) ^ 2 * ω j) * (∑ i : Fin K, u i j) -
                2 * h j * ω j * (∑ i : Fin K, c i * u i j) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [hlin, hsu]
        ring
    rw [hswap, dotProduct_sub, hWmul, hWmul, ← Finset.sum_sub_distrib,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hlinM :
      dotProduct h
          ((discreteNormalMatrix A ω μ lam).mulVec gStar -
            discreteNormalRhs f A ω μ lam u c) =
        μ * dotProduct h
            ((Aᵀ * Matrix.diagonal ω * A).mulVec gStar -
              Aᵀ.mulVec ((Matrix.diagonal ω).mulVec f)) +
          lam * dotProduct h
            ((Matrix.diagonal ω).mulVec gStar -
              (Matrix.diagonal ω).mulVec (fun j ↦ ∑ i : Fin K, c i * u i j)) := by
    rw [discreteNormalMatrix_def, discreteNormalRhs_def, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec]
    have hsplit :
        (μ • (Aᵀ * Matrix.diagonal ω * A).mulVec gStar +
          lam • (Matrix.diagonal ω).mulVec gStar) -
        (μ • Aᵀ.mulVec ((Matrix.diagonal ω).mulVec f) +
          lam • (Matrix.diagonal ω).mulVec (fun j ↦ ∑ i : Fin K, c i * u i j)) =
        μ • ((Aᵀ * Matrix.diagonal ω * A).mulVec gStar -
            Aᵀ.mulVec ((Matrix.diagonal ω).mulVec f)) +
          lam • ((Matrix.diagonal ω).mulVec gStar -
            (Matrix.diagonal ω).mulVec (fun j ↦ ∑ i : Fin K, c i * u i j)) := by
      ext j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsplit, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  rw [discreteEnergy_def, discreteEnergy_def, hlinM]
  calc
    μ * discreteGaussianFidelity f A ω (gStar + h) +
        lam * discreteSegFidelity ω u c (gStar + h) + discreteTV D u -
      (μ * discreteGaussianFidelity f A ω gStar +
        lam * discreteSegFidelity ω u c gStar + discreteTV D u)
    _ = μ * (discreteGaussianFidelity f A ω (gStar + h) -
          discreteGaussianFidelity f A ω gStar) +
        lam * (discreteSegFidelity ω u c (gStar + h) -
          discreteSegFidelity ω u c gStar) := by ring
    _ = 2 * (μ * dotProduct h
            ((Aᵀ * Matrix.diagonal ω * A).mulVec gStar -
              Aᵀ.mulVec ((Matrix.diagonal ω).mulVec f)) +
          lam * dotProduct h
            ((Matrix.diagonal ω).mulVec gStar -
              (Matrix.diagonal ω).mulVec (fun j ↦ ∑ i : Fin K, c i * u i j))) +
        (μ * ∑ j : Fin N, ((A.mulVec h) j) ^ 2 * ω j +
          lam * ∑ j : Fin N, (h j) ^ 2 * ω j) := by
      rw [hquad1, hquad2]
      ring

/-- First-order normal-equation characterization of global minimizers for the discrete masked
Gaussian `g`-subproblem. -/
theorem discreteGaussian_normalEq_iff_isMinOn {K N M : ℕ}
    (D : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ))
    (f : Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (ω : Fin N → ℝ)
    (μ lam : ℝ) (u : Fin K → Fin N → ℝ) (c : Fin K → ℝ)
    (hμ : 0 ≤ μ) (hlam : 0 < lam) (hu : u ∈ discreteSimplex K N)
    (hω : ∀ j : Fin N, 0 ≤ ω j) (gStar : Fin N → ℝ) :
    IsMinOn (fun g ↦ discreteEnergy D μ lam (discreteGaussianFidelity f A ω) ω u c g)
        Set.univ gStar ↔
      (discreteNormalMatrix A ω μ lam).mulVec gStar =
        discreteNormalRhs f A ω μ lam u c := by
  constructor
  · intro hmin
    set r : Fin N → ℝ :=
      (discreteNormalMatrix A ω μ lam).mulVec gStar - discreteNormalRhs f A ω μ lam u c
    have hquad_nonneg : ∀ t : ℝ,
        0 ≤ 2 * t * dotProduct r r +
          t ^ 2 * (μ * ∑ j : Fin N, ((A.mulVec r) j) ^ 2 * ω j +
            lam * ∑ j : Fin N, (r j) ^ 2 * ω j) := by
      intro t
      have hstep := discreteGaussian_quad_diff D f A ω μ lam u c hu gStar (t • r)
      have hge : 0 ≤ discreteEnergy D μ lam (discreteGaussianFidelity f A ω) ω u c
            (gStar + t • r) -
          discreteEnergy D μ lam (discreteGaussianFidelity f A ω) ω u c gStar :=
        sub_nonneg.mpr (isMinOn_iff.mp hmin _ (Set.mem_univ _))
      rw [hstep, smul_dotProduct, smul_eq_mul, Matrix.mulVec_smul] at hge
      have h1 : ∑ j : Fin N, ((t • A.mulVec r) j) ^ 2 * ω j =
          t ^ 2 * ∑ j : Fin N, ((A.mulVec r) j) ^ 2 * ω j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      have h2 : ∑ j : Fin N, ((t • r) j) ^ 2 * ω j =
          t ^ 2 * ∑ j : Fin N, (r j) ^ 2 * ω j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [h1, h2] at hge
      linarith
    set a : ℝ := dotProduct r r
    set b : ℝ := μ * ∑ j : Fin N, ((A.mulVec r) j) ^ 2 * ω j +
      lam * ∑ j : Fin N, (r j) ^ 2 * ω j
    have ha0 : a = 0 := by
      by_contra hane
      set den : ℝ := |b| + 1
      have hden_pos : 0 < den := by
        dsimp [den]
        positivity
      have hval := hquad_nonneg (-a / den)
      have hneg : 2 * (-a / den) * a + (-a / den) ^ 2 * b < 0 := by
        have hrew : 2 * (-a / den) * a + (-a / den) ^ 2 * b =
            a ^ 2 / den ^ 2 * (b - 2 * den) := by
          have hden_ne : den ≠ 0 := ne_of_gt hden_pos
          field_simp [hden_ne]
          ring
        rw [hrew]
        have ha2 : 0 < a ^ 2 / den ^ 2 := by
          have ha2' : 0 < a ^ 2 := sq_pos_of_ne_zero hane
          exact div_pos ha2' (sq_pos_of_pos hden_pos)
        have hbden : b - 2 * den < 0 := by
          have hble : b ≤ |b| := le_abs_self b
          dsimp [den]
          linarith [abs_nonneg b]
        exact mul_neg_of_pos_of_neg ha2 hbden
      linarith
    have hr0 : r = 0 := by
      funext j
      have hsum : ∑ k : Fin N, (r k) ^ 2 = 0 := by
        have hdot : dotProduct r r = ∑ k : Fin N, (r k) ^ 2 := by
          simp only [dotProduct]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
        rw [← hdot]
        exact ha0
      have hkj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (r k)).mp hsum
        j (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp hkj
    exact sub_eq_zero.mp hr0
  · intro heq
    rw [isMinOn_iff]
    intro g _
    have hdiff := discreteGaussian_quad_diff D f A ω μ lam u c hu gStar (g - gStar)
    have hadd : gStar + (g - gStar) = g := add_sub_cancel gStar g
    rw [hadd, heq, sub_self, dotProduct_zero, mul_zero, zero_add] at hdiff
    have h1 : 0 ≤ μ * ∑ j : Fin N, ((A.mulVec (g - gStar)) j) ^ 2 * ω j :=
      mul_nonneg hμ (Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (hω j))
    have h2 : 0 ≤ lam * ∑ j : Fin N, ((g - gStar) j) ^ 2 * ω j :=
      mul_nonneg hlam.le (Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (hω j))
    linarith

/-- Under full observation (`ω ≡ 1`), the normal matrix `μ Aᵀ A + λ I` is symmetric positive
definite whenever `0 ≤ μ` and `0 < lam`. -/
theorem posDef_normalMatrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {μ lam : ℝ} (hμ : 0 ≤ μ) (hlam : 0 < lam) :
    (μ • (Aᵀ * A) + lam • (1 : Matrix (Fin N) (Fin N) ℝ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial, star_trivial]
    congr 1
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  · intro x hx
    rw [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
    have h1 : 0 ≤ μ * dotProduct (A.mulVec x) (A.mulVec x) := by
      refine mul_nonneg hμ ?_
      simp only [dotProduct]
      exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
    have h2 : 0 < lam * dotProduct x x := by
      refine mul_pos hlam ?_
      have hne : ∃ j : Fin N, x j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hx (funext hall)
      rcases hne with ⟨j0, hj0⟩
      simp only [dotProduct]
      exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
        ⟨j0, Finset.mem_univ j0, mul_self_pos.mpr hj0⟩
    linarith

/-- Under `0 ≤ μ` and `0 < lam`, the normal matrix `μ Aᵀ A + λ I` has unit determinant and
two-sided nonsingular inverse. -/
theorem isUnit_det_normalMatrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {μ lam : ℝ} (hμ : 0 ≤ μ) (hlam : 0 < lam) :
    IsUnit (μ • (Aᵀ * A) + lam • (1 : Matrix (Fin N) (Fin N) ℝ)).det ∧
      (μ • (Aᵀ * A) + lam • (1 : Matrix (Fin N) (Fin N) ℝ)) *
        (μ • (Aᵀ * A) + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ = 1 ∧
      (μ • (Aᵀ * A) + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *
        (μ • (Aᵀ * A) + lam • (1 : Matrix (Fin N) (Fin N) ℝ)) = 1 := by
  have hpd := posDef_normalMatrix A hμ hlam
  have hunit : IsUnit (μ • (Aᵀ * A) + lam • (1 : Matrix (Fin N) (Fin N) ℝ)).det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt hpd.det_pos)
  exact ⟨hunit, Matrix.mul_nonsing_inv _ hunit, Matrix.nonsing_inv_mul _ hunit⟩

/-- The closed-form `g`-update expression from Eq. `(13)` (`VSM-IR.tex:360–363`) under the
Appendix line-1093 operator grouping:
`(μ Aᵀ A + λ I)⁻¹ ((μ Aᵀ f + λ ∑_i c_i u_i) ⊙ ω)`. -/
noncomputable def solGEq13 {K N : ℕ} (f : Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (ω : Fin N → ℝ) (μ lam : ℝ) (u : Fin K → Fin N → ℝ) (c : Fin K → ℝ) : Fin N → ℝ :=
  (μ • (Aᵀ * A) + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹.mulVec
    (fun k ↦ (μ • Aᵀ.mulVec f + lam • (fun j ↦ ∑ i : Fin K, c i * u i j)) k * ω k)

/-- Unfolding lemma for `solGEq13`. -/
theorem solGEq13_def {K N : ℕ} (f : Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (ω : Fin N → ℝ) (μ lam : ℝ) (u : Fin K → Fin N → ℝ) (c : Fin K → ℝ) :
    solGEq13 f A ω μ lam u c =
      (μ • (Aᵀ * A) + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹.mulVec
        (fun k ↦ (μ • Aᵀ.mulVec f + lam • (fun j ↦ ∑ i : Fin K, c i * u i j)) k * ω k) := by
  rfl

/-- When `ω ≡ 1`, `solGEq13` reduces to `(μ Aᵀ A + λ I)⁻¹ (μ Aᵀ f + λ ∑_i c_i u_i)`. -/
theorem solGEq13_mask_one {K N : ℕ} (f : Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (μ lam : ℝ) (u : Fin K → Fin N → ℝ) (c : Fin K → ℝ) :
    solGEq13 f A (fun _ ↦ 1) μ lam u c =
      (μ • (Aᵀ * A) + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹.mulVec
        (μ • Aᵀ.mulVec f + lam • (fun k ↦ ∑ i : Fin K, c i * u i k)) := by
  rw [solGEq13_def]
  congr 1
  ext k
  exact mul_one _

/-- Alternative post-multiplied reading of Eq. `(13)`:
`((μ Aᵀ A + λ I)⁻¹ (μ Aᵀ f + λ ∑_i c_i u_i)) ⊙ ω`. -/
noncomputable def solGEq13Post {K N : ℕ} (f : Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (ω : Fin N → ℝ) (μ lam : ℝ) (u : Fin K → Fin N → ℝ) (c : Fin K → ℝ) : Fin N → ℝ :=
  fun j ↦
    ((μ • (Aᵀ * A) + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹.mulVec
      (μ • Aᵀ.mulVec f + lam • (fun k ↦ ∑ i : Fin K, c i * u i k))) j * ω j

/-- Unfolding lemma for `solGEq13Post`. -/
theorem solGEq13Post_def {K N : ℕ} (f : Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (ω : Fin N → ℝ) (μ lam : ℝ) (u : Fin K → Fin N → ℝ) (c : Fin K → ℝ) (j : Fin N) :
    solGEq13Post f A ω μ lam u c j =
      ((μ • (Aᵀ * A) + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹.mulVec
        (μ • Aᵀ.mulVec f + lam • (fun k ↦ ∑ i : Fin K, c i * u i k))) j * ω j := by rfl

/-- When `ω ≡ 1`, `solGEq13Post` also reduces to
`(μ Aᵀ A + λ I)⁻¹ (μ Aᵀ f + λ ∑_i c_i u_i)`. -/
theorem solGEq13Post_mask_one {K N : ℕ} (f : Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (μ lam : ℝ) (u : Fin K → Fin N → ℝ) (c : Fin K → ℝ) :
    solGEq13Post f A (fun _ ↦ 1) μ lam u c =
      (μ • (Aᵀ * A) + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹.mulVec
        (μ • Aᵀ.mulVec f + lam • (fun k ↦ ∑ i : Fin K, c i * u i k)) := by
  ext j
  rw [solGEq13Post_def, mul_one]

/-- In the full-observation case `ω ≡ 1`, Eq. `(13)` gives the unique global minimizer of the
discrete Gaussian `g`-subproblem. -/
theorem sol_g_isUniqueMin_of_mask_one {K N M : ℕ} (D : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ))
    (f : Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (μ lam : ℝ) (u : Fin K → Fin N → ℝ) (c : Fin K → ℝ)
    (hμ : 0 ≤ μ) (hlam : 0 < lam) (hu : u ∈ discreteSimplex K N) :
    let M₁ : Matrix (Fin N) (Fin N) ℝ := μ • (Aᵀ * A) + lam • 1
    let gStar : Fin N → ℝ :=
      M₁⁻¹.mulVec (μ • Aᵀ.mulVec f + lam • (fun j ↦ ∑ i : Fin K, c i * u i j))
    IsMinOn
        (fun g ↦ discreteEnergy D μ lam
          (discreteGaussianFidelity f A (fun _ ↦ 1)) (fun _ ↦ 1) u c g)
        Set.univ gStar ∧
      ∀ g : Fin N → ℝ,
        IsMinOn
            (fun g' ↦ discreteEnergy D μ lam
              (discreteGaussianFidelity f A (fun _ ↦ 1)) (fun _ ↦ 1) u c g')
            Set.univ g →
          g = gStar := by
  intro M₁ gStar
  have hinv := isUnit_det_normalMatrix A hμ hlam
  have hdiag1 : Matrix.diagonal (fun _ : Fin N ↦ (1 : ℝ)) = 1 := Matrix.diagonal_one
  have hM : discreteNormalMatrix A (fun _ ↦ 1) μ lam = M₁ := by
    rw [discreteNormalMatrix_def, hdiag1, Matrix.mul_one]
  have hrhs : discreteNormalRhs f A (fun _ ↦ 1) μ lam u c =
      μ • Aᵀ.mulVec f + lam • (fun j ↦ ∑ i : Fin K, c i * u i j) := by
    rw [discreteNormalRhs_def, hdiag1, Matrix.one_mulVec, Matrix.one_mulVec]
  have hω : ∀ j : Fin N, (0 : ℝ) ≤ (fun _ ↦ (1 : ℝ)) j := fun _ ↦ zero_le_one
  have hsol : M₁.mulVec gStar =
      μ • Aᵀ.mulVec f + lam • (fun j ↦ ∑ i : Fin K, c i * u i j) := by
    dsimp [gStar]
    rw [Matrix.mulVec_mulVec, hinv.2.1, Matrix.one_mulVec]
  have hmin : IsMinOn
      (fun g ↦ discreteEnergy D μ lam
        (discreteGaussianFidelity f A (fun _ ↦ 1)) (fun _ ↦ 1) u c g)
      Set.univ gStar := by
    rw [discreteGaussian_normalEq_iff_isMinOn D f A (fun _ ↦ 1) μ lam u c hμ hlam hu hω,
      hM, hrhs]
    exact hsol
  refine ⟨hmin, fun g hg ↦ ?_⟩
  rw [discreteGaussian_normalEq_iff_isMinOn D f A (fun _ ↦ 1) μ lam u c hμ hlam hu hω,
    hM, hrhs] at hg
  calc
    g = (1 : Matrix (Fin N) (Fin N) ℝ).mulVec g := (Matrix.one_mulVec g).symm
    _ = (M₁⁻¹ * M₁).mulVec g := by rw [hinv.2.2]
    _ = M₁⁻¹.mulVec (M₁.mulVec g) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = gStar := by rw [hg]

/-- Explicit multiphase (`K = 2`) counterexample within the standing `[0, 1]` intensity range
showing that Eq. `(13)` fails to minimize the discrete inpainting energy
under **both** operator groupings when missing pixels (`ω = ![1, 0]`) are coupled to observed
pixels by `A = !![1, 1; 0, 0]`: the Appendix line-1093 inner-`ω` formula yields `![2/3, -1/3]`
(energy `8/9 + TV`) and the post-multiplied formula yields `![1/3, 0]` (energy `5/9 + TV`),
whereas `gBetter = ![0, 1] ∈ [0, 1]²` achieves `0 + TV`. -/
theorem counterexample_sol_g_inpainting {M : ℕ} (D : (Fin 2 → ℝ) →ₗ[ℝ] (Fin M → ℝ)) :
    let f : Fin 2 → ℝ := ![1, 0]
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 0]
    let ω : Fin 2 → ℝ := ![1, 0]
    let u : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![0, 0]]
    let c : Fin 2 → ℝ := ![0, 1]
    let gInner : Fin 2 → ℝ := solGEq13 f A ω 1 1 u c
    let gPost : Fin 2 → ℝ := solGEq13Post f A ω 1 1 u c
    let gBetter : Fin 2 → ℝ := ![0, 1]
    (∀ j : Fin 2, f j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i : Fin 2, c i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ j : Fin 2, gBetter j ∈ Set.Icc (0 : ℝ) 1) ∧
      u ∈ discreteSimplex 2 2 ∧
      (∀ j : Fin 2, ω j = 0 ∨ ω j = 1) ∧
      gInner = ![2 / 3, -1 / 3] ∧
      gPost = ![1 / 3, 0] ∧
      discreteEnergy D 1 1 (discreteGaussianFidelity f A ω) ω u c gBetter <
        discreteEnergy D 1 1 (discreteGaussianFidelity f A ω) ω u c gInner ∧
      discreteEnergy D 1 1 (discreteGaussianFidelity f A ω) ω u c gBetter <
        discreteEnergy D 1 1 (discreteGaussianFidelity f A ω) ω u c gPost ∧
      ¬ IsMinOn
          (fun g ↦ discreteEnergy D 1 1 (discreteGaussianFidelity f A ω) ω u c g)
          Set.univ gInner ∧
      ¬ IsMinOn
          (fun g ↦ discreteEnergy D 1 1 (discreteGaussianFidelity f A ω) ω u c g)
          Set.univ gPost := by
  intro f A ω u c gInner gPost gBetter
  have hf_rng : ∀ j : Fin 2, f j ∈ Set.Icc (0 : ℝ) 1 := by
    intro j; fin_cases j <;> simp [f]
  have hc_rng : ∀ i : Fin 2, c i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i; fin_cases i <;> simp [c]
  have hgB_rng : ∀ j : Fin 2, gBetter j ∈ Set.Icc (0 : ℝ) 1 := by
    intro j; fin_cases j <;> simp [gBetter]
  have hu : u ∈ discreteSimplex 2 2 := by
    rw [mem_discreteSimplex_iff]
    refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [u]
    · fin_cases j <;> simp [u, Fin.sum_univ_two]
  have hω : ∀ j : Fin 2, ω j = 0 ∨ ω j = 1 := by
    intro j
    fin_cases j <;> simp [ω]
  set M₁ : Matrix (Fin 2) (Fin 2) ℝ :=
    (1 : ℝ) • (Aᵀ * A) + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  set rhs₁ : Fin 2 → ℝ :=
    (1 : ℝ) • Aᵀ.mulVec f + (1 : ℝ) • (fun k ↦ ∑ i : Fin 2, c i * u i k)
  set rhsMask : Fin 2 → ℝ := fun k ↦ rhs₁ k * ω k
  have hATf : Aᵀ.mulVec f = ![1, 1] := by
    ext j
    fin_cases j <;> simp [A, f, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hrhs₁_eq : rhs₁ = ![1, 1] := by
    ext j
    fin_cases j <;> simp [rhs₁, hATf, c, u, Fin.sum_univ_two]
  have hrhsMask_eq : rhsMask = ![1, 0] := by
    ext j
    fin_cases j <;> simp [rhsMask, hrhs₁_eq, ω]
  have hM₁_mul_inner : M₁.mulVec ![(2 / 3 : ℝ), -1 / 3] = rhsMask := by
    rw [hrhsMask_eq]
    ext j
    fin_cases j <;>
      simp [M₁, A, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  have hM₁_mul_post : M₁.mulVec ![(1 / 3 : ℝ), 1 / 3] = rhs₁ := by
    rw [hrhs₁_eq]
    ext j
    fin_cases j <;>
      simp [M₁, A, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  have hinv := isUnit_det_normalMatrix A (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1)
  have hsolInner : M₁⁻¹.mulVec rhsMask = ![(2 / 3 : ℝ), -1 / 3] := by
    calc
      M₁⁻¹.mulVec rhsMask = M₁⁻¹.mulVec (M₁.mulVec ![(2 / 3 : ℝ), -1 / 3]) := by
        rw [hM₁_mul_inner]
      _ = (M₁⁻¹ * M₁).mulVec ![(2 / 3 : ℝ), -1 / 3] := Matrix.mulVec_mulVec _ _ _
      _ = (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![(2 / 3 : ℝ), -1 / 3] := by rw [hinv.2.2]
      _ = ![(2 / 3 : ℝ), -1 / 3] := Matrix.one_mulVec _
  have hsolPost : M₁⁻¹.mulVec rhs₁ = ![(1 / 3 : ℝ), 1 / 3] := by
    calc
      M₁⁻¹.mulVec rhs₁ = M₁⁻¹.mulVec (M₁.mulVec ![(1 / 3 : ℝ), 1 / 3]) := by rw [hM₁_mul_post]
      _ = (M₁⁻¹ * M₁).mulVec ![(1 / 3 : ℝ), 1 / 3] := Matrix.mulVec_mulVec _ _ _
      _ = (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![(1 / 3 : ℝ), 1 / 3] := by rw [hinv.2.2]
      _ = ![(1 / 3 : ℝ), 1 / 3] := Matrix.one_mulVec _
  have hgInner : gInner = ![2 / 3, -1 / 3] := by
    change solGEq13 f A ω 1 1 u c = _
    rw [solGEq13_def]
    exact hsolInner
  have hgPost : gPost = ![1 / 3, 0] := by
    ext j
    change solGEq13Post f A ω 1 1 u c j = _
    rw [solGEq13Post_def]
    have hsolj := congr_fun hsolPost j
    dsimp [M₁, rhs₁] at hsolj
    rw [hsolj]
    fin_cases j <;> simp [ω]
  have hEbetter :
      discreteEnergy D 1 1 (discreteGaussianFidelity f A ω) ω u c gBetter =
        discreteTV D u := by
    rw [discreteEnergy_def, discreteGaussianFidelity_def, discreteSegFidelity_def]
    simp [f, A, ω, u, c, gBetter, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hEinner :
      discreteEnergy D 1 1 (discreteGaussianFidelity f A ω) ω u c gInner =
        8 / 9 + discreteTV D u := by
    rw [hgInner, discreteEnergy_def, discreteGaussianFidelity_def, discreteSegFidelity_def]
    simp [f, A, ω, u, c, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hEpost :
      discreteEnergy D 1 1 (discreteGaussianFidelity f A ω) ω u c gPost =
        5 / 9 + discreteTV D u := by
    rw [hgPost, discreteEnergy_def, discreteGaussianFidelity_def, discreteSegFidelity_def]
    simp [f, A, ω, u, c, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hltInner :
      discreteEnergy D 1 1 (discreteGaussianFidelity f A ω) ω u c gBetter <
        discreteEnergy D 1 1 (discreteGaussianFidelity f A ω) ω u c gInner := by
    rw [hEbetter, hEinner]
    linarith
  have hltPost :
      discreteEnergy D 1 1 (discreteGaussianFidelity f A ω) ω u c gBetter <
        discreteEnergy D 1 1 (discreteGaussianFidelity f A ω) ω u c gPost := by
    rw [hEbetter, hEpost]
    linarith
  refine ⟨hf_rng, hc_rng, hgB_rng, hu, hω, hgInner, hgPost, hltInner, hltPost, ?_, ?_⟩
  · intro hmin
    have hle := isMinOn_iff.mp hmin gBetter (Set.mem_univ gBetter)
    linarith
  · intro hmin
    have hle := isMinOn_iff.mp hmin gBetter (Set.mem_univ gBetter)
    linarith

/-! ### ADMM Reformulation and Segmentation Extraction Rule -/

/-- Helper: a finite sum of `simplexIndicator` values is `⊤` as soon as one pixel fails the
simplex constraint. -/
private theorem sum_simplexIndicator_eq_top_of_exists {K N : ℕ}
    (u : Fin K → Fin N → ℝ) (j0 : Fin N) (hj0 : (fun i ↦ u i j0) ∉ simplexSet K) :
    (∑ j : Fin N, simplexIndicator K (fun i ↦ u i j)) = ⊤ := by
  have hsplit :
      (∑ j : Fin N, simplexIndicator K (fun i ↦ u i j)) =
        simplexIndicator K (fun i ↦ u i j0) +
          ∑ j ∈ Finset.univ.erase j0, simplexIndicator K (fun i ↦ u i j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
  rw [hsplit, simplexIndicator_of_not_mem hj0]
  have hrest_ne_bot :
      (∑ j ∈ Finset.univ.erase j0, simplexIndicator K (fun i ↦ u i j)) ≠ ⊥ := by
    have hnonneg : ∀ j ∈ Finset.univ.erase j0,
        (0 : EReal) ≤ simplexIndicator K (fun i ↦ u i j) := by
      intro j _
      by_cases hj : (fun i ↦ u i j) ∈ simplexSet K
      · rw [simplexIndicator_of_mem hj]
      · rw [simplexIndicator_of_not_mem hj]
        exact le_top
    have hsum_nonneg :
        (0 : EReal) ≤ ∑ j ∈ Finset.univ.erase j0, simplexIndicator K (fun i ↦ u i j) :=
      Finset.sum_nonneg hnonneg
    intro hbot
    rw [hbot] at hsum_nonneg
    exact absurd hsum_nonneg (by decide)
  exact EReal.top_add_of_ne_bot hrest_ne_bot

/-- Evaluation of `admmObjective` on the constrained manifold `v = u`, `d = D u` inside the
discrete simplex: it coincides with the `(u)`-dependent part of `discreteEnergy`. -/
theorem admmObjective_eq_discreteEnergy_sub {K N M : ℕ}
    (D : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ))
    (lam : ℝ) (ω : Fin N → ℝ) (u : Fin K → Fin N → ℝ) (c : Fin K → ℝ) (g : Fin N → ℝ)
    (hu : u ∈ discreteSimplex K N) :
    admmObjective lam (fun i j ↦ (g j - c i) ^ 2 * ω j) u (fun i ↦ D (u i)) u =
      ((lam * discreteSegFidelity ω u c g + discreteTV D u : ℝ) : EReal) := by
  rw [admmObjective_def, discreteSegFidelity_def, discreteTV_def]
  have hsum_ind : ∑ j : Fin N, simplexIndicator K (fun i ↦ u i j) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    apply simplexIndicator_of_mem
    rw [mem_simplexSet_iff]
    exact ⟨fun i ↦ (mem_discreteSimplex_iff.mp hu).1 i j,
      (mem_discreteSimplex_iff.mp hu).2 j⟩
  rw [hsum_ind, add_zero]
  congr 1
  have hfid :
      ∑ i : Fin K, ∑ j : Fin N, u i j * ((g j - c i) ^ 2 * ω j) =
        ∑ i : Fin K, ∑ j : Fin N, (g j - c i) ^ 2 * ω j * u i j := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hfid]

/-- Outside `discreteSimplex K N`, `admmObjective` takes the value `⊤`. -/
theorem admmObjective_eq_top_of_not_mem {K N M : ℕ}
    (D : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ))
    (lam : ℝ) (ω : Fin N → ℝ) (u : Fin K → Fin N → ℝ) (c : Fin K → ℝ) (g : Fin N → ℝ)
    (hu : u ∉ discreteSimplex K N) :
    admmObjective lam (fun i j ↦ (g j - c i) ^ 2 * ω j) u (fun i ↦ D (u i)) u = ⊤ := by
  rw [admmObjective_def]
  have hex : ∃ j0 : Fin N, (fun i ↦ u i j0) ∉ simplexSet K := by
    by_contra hall
    push Not at hall
    apply hu
    rw [mem_discreteSimplex_iff]
    exact ⟨fun i j ↦ (mem_simplexSet_iff.mp (hall j)).1 i,
      fun j ↦ (mem_simplexSet_iff.mp (hall j)).2⟩
  rcases hex with ⟨j0, hj0⟩
  rw [sum_simplexIndicator_eq_top_of_exists u j0 hj0,
    EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]

/-- Equivalence between minimizing `discreteEnergy` over `discreteSimplex K N` in `u` and
minimizing `admmObjective` over the ADMM constraint manifold `{(v, d, u) | v = u ∧ d = D v}`. -/
theorem isMinOn_discreteEnergy_iff_admmObjective {K N M : ℕ}
    (D : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ))
    (μ lam : ℝ) (Φ : (Fin N → ℝ) → ℝ) (ω : Fin N → ℝ)
    (c : Fin K → ℝ) (g : Fin N → ℝ) (uStar : Fin K → Fin N → ℝ)
    (huStar : uStar ∈ discreteSimplex K N) :
    IsMinOn (fun u ↦ discreteEnergy D μ lam Φ ω u c g) (discreteSimplex K N) uStar ↔
      IsMinOn
        (fun p : (Fin K → Fin N → ℝ) × (Fin K → Fin M → ℝ) × (Fin K → Fin N → ℝ) ↦
          admmObjective lam (fun i j ↦ (g j - c i) ^ 2 * ω j) p.1 p.2.1 p.2.2)
        {p | p.1 = p.2.2 ∧ ∀ i : Fin K, p.2.1 i = D (p.1 i)}
        (uStar, fun i ↦ D (uStar i), uStar) := by
  constructor
  · intro hmin
    rw [isMinOn_iff]
    intro p hp
    rcases p with ⟨v, d, u⟩
    rcases hp with ⟨hvu, hd⟩
    dsimp only at hvu hd ⊢
    subst hvu
    have hd_eq : d = fun i ↦ D (v i) := funext hd
    rw [hd_eq, admmObjective_eq_discreteEnergy_sub D lam ω uStar c g huStar]
    by_cases hv : v ∈ discreteSimplex K N
    · rw [admmObjective_eq_discreteEnergy_sub D lam ω v c g hv, EReal.coe_le_coe_iff]
      have hle := isMinOn_iff.mp hmin v hv
      rw [discreteEnergy_def, discreteEnergy_def] at hle
      linarith
    · rw [admmObjective_eq_top_of_not_mem D lam ω v c g hv]
      exact le_top
  · intro hmin
    rw [isMinOn_iff]
    intro u hu
    have hmem :
        (u, fun i ↦ D (u i), u) ∈
          {p : (Fin K → Fin N → ℝ) × (Fin K → Fin M → ℝ) × (Fin K → Fin N → ℝ) |
            p.1 = p.2.2 ∧ ∀ i : Fin K, p.2.1 i = D (p.1 i)} :=
      ⟨rfl, fun _ ↦ rfl⟩
    have hle := isMinOn_iff.mp hmin _ hmem
    dsimp only at hle
    rw [admmObjective_eq_discreteEnergy_sub D lam ω uStar c g huStar,
      admmObjective_eq_discreteEnergy_sub D lam ω u c g hu,
      EReal.coe_le_coe_iff] at hle
    rw [discreteEnergy_def, discreteEnergy_def]
    linarith

/-- One ADMM iteration step Eq. `(16)` for the discrete `u`-subproblem with penalty `σ`
(using the corrected `argmin_u` for the third update). -/
structure IsADMMStep {K N M : ℕ} (D : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ))
    (lam σ : ℝ) (s : Fin K → Fin N → ℝ)
    (v : Fin K → Fin N → ℝ) (d : Fin K → Fin M → ℝ) (u : Fin K → Fin N → ℝ)
    (bd : Fin K → Fin M → ℝ) (bu : Fin K → Fin N → ℝ)
    (v' : Fin K → Fin N → ℝ) (d' : Fin K → Fin M → ℝ) (u' : Fin K → Fin N → ℝ)
    (bd' : Fin K → Fin M → ℝ) (bu' : Fin K → Fin N → ℝ) : Prop where
  /-- Primal `v`-update minimizing the augmented quadratic objective. -/
  min_v :
    IsMinOn
      (fun w ↦
        lam * (∑ i : Fin K, ∑ j : Fin N, w i j * s i j) +
          σ * ((∑ i : Fin K, ∑ e : Fin M, (bd i e + D (w i) e - d i e) ^ 2) +
            (∑ i : Fin K, ∑ j : Fin N, (bu i j + w i j - u i j) ^ 2)))
      Set.univ v'
  /-- Splitting `d`-update minimizing the `ℓ¹` + quadratic objective. -/
  min_d :
    IsMinOn
      (fun w ↦
        (∑ i : Fin K, ∑ e : Fin M, |w i e|) +
          σ * (∑ i : Fin K, ∑ e : Fin M, (bd i e + D (v' i) e - w i e) ^ 2))
      Set.univ d'
  /-- Simplex-constrained `u`-update minimizing `ι_S(u) + σ ‖b_u + v' - u‖²`. -/
  min_u :
    IsMinOn
      (fun w ↦
        (∑ j : Fin N, simplexIndicator K (fun i ↦ w i j)) +
          ((σ * (∑ i : Fin K, ∑ j : Fin N, (bu i j + v' i j - w i j) ^ 2) : ℝ) : EReal))
      Set.univ u'
  /-- Dual update `b_d' = b_d + D v' - d'`. -/
  update_bd : ∀ i : Fin K, ∀ e : Fin M, bd' i e = bd i e + D (v' i) e - d' i e
  /-- Dual update `b_u' = b_u + v' - u'`. -/
  update_bu : ∀ i : Fin K, ∀ j : Fin N, bu' i j = bu i j + v' i j - u' i j

/-- Whenever `0 < K`, the `u`-iterate produced by `IsADMMStep` automatically lies in
`discreteSimplex K N`. -/
theorem IsADMMStep.u_mem_discreteSimplex {K N M : ℕ}
    {D : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ)} {lam σ : ℝ} {s : Fin K → Fin N → ℝ}
    {v u bu v' u' bu' : Fin K → Fin N → ℝ} {d bd d' bd' : Fin K → Fin M → ℝ}
    (hK : 0 < K) (hstep : IsADMMStep D lam σ s v d u bd bu v' d' u' bd' bu') :
    u' ∈ discreteSimplex K N := by
  by_contra hnot
  have hex : ∃ j0 : Fin N, (fun i ↦ u' i j0) ∉ simplexSet K := by
    by_contra hall
    push Not at hall
    apply hnot
    rw [mem_discreteSimplex_iff]
    exact ⟨fun i j ↦ (mem_simplexSet_iff.mp (hall j)).1 i,
      fun j ↦ (mem_simplexSet_iff.mp (hall j)).2⟩
  rcases hex with ⟨j0, hj0⟩
  let i0 : Fin K := ⟨0, hK⟩
  let u0 : Fin K → Fin N → ℝ := fun i _ ↦ if i = i0 then 1 else 0
  have hu0 : u0 ∈ discreteSimplex K N := by
    rw [mem_discreteSimplex_iff]
    refine ⟨fun i _ ↦ ?_, fun j ↦ ?_⟩
    · dsimp [u0]; split_ifs <;> norm_num
    · dsimp [u0]
      rw [Finset.sum_ite_eq' Finset.univ i0]
      simp
  have hle := isMinOn_iff.mp hstep.min_u u0 (Set.mem_univ u0)
  have hlhs :
      (∑ j : Fin N, simplexIndicator K (fun i ↦ u' i j)) +
        ((σ * (∑ i : Fin K, ∑ j : Fin N, (bu i j + v' i j - u' i j) ^ 2) : ℝ) : EReal) = ⊤ := by
    rw [sum_simplexIndicator_eq_top_of_exists u' j0 hj0,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  have hrhs_ind : ∑ j : Fin N, simplexIndicator K (fun i ↦ u0 i j) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    apply simplexIndicator_of_mem
    rw [mem_simplexSet_iff]
    exact ⟨fun i ↦ (mem_discreteSimplex_iff.mp hu0).1 i j,
      (mem_discreteSimplex_iff.mp hu0).2 j⟩
  rw [hlhs, hrhs_ind, zero_add] at hle
  exact EReal.coe_ne_top _ (top_le_iff.mp hle)

/-- Whenever `0 < K`, the `u`-iterate produced by `IsADMMStep` minimizes the quadratic
projection objective `w ↦ σ ‖b_u + v' - w‖²` over `discreteSimplex K N`. -/
theorem IsADMMStep.u_isMinOn_simplex {K N M : ℕ}
    {D : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ)} {lam σ : ℝ} {s : Fin K → Fin N → ℝ}
    {v u bu v' u' bu' : Fin K → Fin N → ℝ} {d bd d' bd' : Fin K → Fin M → ℝ}
    (hK : 0 < K) (hstep : IsADMMStep D lam σ s v d u bd bu v' d' u' bd' bu') :
    IsMinOn
      (fun w ↦ σ * (∑ i : Fin K, ∑ j : Fin N, (bu i j + v' i j - w i j) ^ 2))
      (discreteSimplex K N) u' := by
  have hu' : u' ∈ discreteSimplex K N := hstep.u_mem_discreteSimplex hK
  rw [isMinOn_iff]
  intro w hw
  have hle := isMinOn_iff.mp hstep.min_u w (Set.mem_univ w)
  have hzero : ∀ z : Fin K → Fin N → ℝ, z ∈ discreteSimplex K N →
      ∑ j : Fin N, simplexIndicator K (fun i ↦ z i j) = 0 := by
    intro z hz
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    apply simplexIndicator_of_mem
    rw [mem_simplexSet_iff]
    exact ⟨fun i ↦ (mem_discreteSimplex_iff.mp hz).1 i j,
      (mem_discreteSimplex_iff.mp hz).2 j⟩
  rw [hzero u' hu', hzero w hw, zero_add, zero_add, EReal.coe_le_coe_iff] at hle
  exact hle

/-- Full domain coverage of the segmentation extraction rule Eq. `(17)`: when `0 < K`,
every pixel `j` belongs to at least one extracted segment `extractSegment u i`. -/
theorem iUnion_extractSegment_eq_univ {K N : ℕ} (u : Fin K → Fin N → ℝ) (hK : 0 < K) :
    (⋃ i : Fin K, extractSegment u i) = Set.univ := by
  ext j
  simp only [Set.mem_iUnion, mem_extractSegment_iff, Set.mem_univ, iff_true]
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  rcases Finset.exists_max_image Finset.univ (fun l : Fin K ↦ u l j) hne with ⟨i, _, hi⟩
  exact ⟨i, fun l ↦ hi l (Finset.mem_univ l)⟩

end Papers.arxiv_1405_2128

end
