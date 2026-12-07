module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Flamant, Sebastian Miron, David
   Brie, "A general framework for constrained convex quaternion optimization", arXiv:2102.02763
   (v1), https://arxiv.org/abs/2102.02763, DOI: https://doi.org/10.1109/TSP.2021.3137746.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02763.WidelyAffineGHR
public import PaperLib.Optimization.NonlinearProgramming.ConvexSlater

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Convex Optimization with Quaternion Variables

Formalizes Section IV of Flamant, Miron, and Brie (`arXiv:2102.02763v1`) under standard Lean
axioms:

- Quaternion convex sets, cones (`IsQuatCone`), and convex cones (`IsQuatConvexCone`), their
  equivalences with the augmented real representation `augRealEquiv n` and the augmented
  quaternion image `augQuatSet` (`Section IV-A`, `Remark 1`).
- Convex and strictly convex real-valued quaternion functions (`convexOn_iff_augRealFun`,
  `strictConvexOn_iff_augRealFun`), the first-order convexity characterization across `ℍ^n`,
  `ℍ^{4n}`, and `ℝ^{4n}` (`Proposition 3`, `prop:firstOrderConvexCharacterization`), and the
  widely affine squared-norm convexity example (`eq:exampleConvexFunction`).
- General constrained quaternion convex programs `(P)`, `(P_H)`, and `(P_R)`
  (`IsQuatConvexFeasible`, `quatConvexFeasibleSet`, `isQuatConvexFeasible_tfae`, `Section IV-B`).
- Quaternion, augmented quaternion, and augmented real Lagrangians (`quatLagrangian`,
  `augQuatLagrangian`, `augRealLagrangian`), their exact equality (`Section IV-C`, `Remark`),
  the quaternion dual function `quatDualFun`, and weak duality
  (`quatDualFun_le_of_isQuatConvexFeasible`).
- First-order optimality over convex feasible sets
  (`isMinOn_quatConvexFeasibleSet_iff_inner_nonneg`), KKT sufficiency with zero duality gap
  (`Proposition 4`, `IsQuatKKT.isMinOn`, `IsQuatKKT.zero_duality_gap`), Slater KKT necessity
  (`exists_isQuatKKT_univ_of_isMinOn_of_hasSlater`), and the explicit quaternion Lagrangian
  stationarity formula (`Proposition 5`, `prop:StationaryLagrangian`, `eq:StationaryLagrangianH`).

## Main declarations

- `Papers.«arxiv-2102.02763».IsQuatCone`, `Papers.«arxiv-2102.02763».IsQuatConvexCone`,
  `Papers.«arxiv-2102.02763».augQuatSet`
- `Papers.«arxiv-2102.02763».convex_iff_augReal_convex`,
  `Papers.«arxiv-2102.02763».isQuatConvexCone_iff_augReal_convexCone`,
  `Papers.«arxiv-2102.02763».convex_iff_augQuatSet_convex`,
  `Papers.«arxiv-2102.02763».isQuatConvexCone_iff_augQuatSet_convexCone`
- `Papers.«arxiv-2102.02763».convexOn_iff_augRealFun`,
  `Papers.«arxiv-2102.02763».strictConvexOn_iff_augRealFun`,
  `Papers.«arxiv-2102.02763».firstOrderConvexCharacterization_tfae`,
  `Papers.«arxiv-2102.02763».convexOn_widelyAffine_norm_sq`
- `Papers.«arxiv-2102.02763».IsQuatConvexFeasible`,
  `Papers.«arxiv-2102.02763».quatConvexFeasibleSet`,
  `Papers.«arxiv-2102.02763».isQuatConvexFeasible_tfae`
- `Papers.«arxiv-2102.02763».quatLagrangian`, `Papers.«arxiv-2102.02763».augQuatLagrangian`,
  `Papers.«arxiv-2102.02763».augRealLagrangian`, `Papers.«arxiv-2102.02763».quatDualFun`,
  `Papers.«arxiv-2102.02763».quatDualFun_le_of_isQuatConvexFeasible`
- `Papers.«arxiv-2102.02763».isMinOn_quatConvexFeasibleSet_iff_inner_nonneg`,
  `Papers.«arxiv-2102.02763».IsQuatKKT`, `Papers.«arxiv-2102.02763».IsQuatKKT.isMinOn`,
  `Papers.«arxiv-2102.02763».IsQuatKKT.zero_duality_gap`,
  `Papers.«arxiv-2102.02763».IsQuatKKT.dual_optimal`,
  `Papers.«arxiv-2102.02763».exists_isQuatKKT_univ_of_isMinOn_of_hasSlater`,
  `Papers.«arxiv-2102.02763».quatConjGrad_quatLagrangian`

## Source correspondence

Anchored to `quaternionConvexOptimization.tex`
(`\label{sec:convexoptimH}`):

- Section IV-A (Definitions 2–3, Remark 1, Definition 4): `IsQuatCone`, `IsQuatConvexCone`,
  `isQuatConvexCone_iff`, `convex_iff_augReal_convex`, `isQuatCone_iff_augReal_cone`,
  `isQuatConvexCone_iff_augReal_convexCone`, `augQuatSet`, `convex_iff_augQuatSet_convex`,
  `isQuatConvexCone_iff_augQuatSet_convexCone`, `convexOn_iff_augRealFun`,
  `strictConvexOn_iff_augRealFun`.
- Proposition 3 (`\label{prop:firstOrderConvexCharacterization}`, eqs. (41)–(43)) and Example
  (`\label{eq:exampleConvexFunction}`): `firstOrderConvexCharacterization_tfae`,
  `widelyAffine_norm_sq_eq_realAug`, `convexOn_widelyAffine_norm_sq`.
- Section IV-B (`\label{sub:convexProblems}`, tagged `(P)`, `(P_H)`, `(P_R)`):
  `IsQuatConvexFeasible`, `quatConvexFeasibleSet`, `isQuatConvexFeasible_tfae`,
  `convex_quatConvexFeasibleSet`.
- Section IV-C (eqs. (45)–(49), Remark, weak duality): `quatLagrangian`, `augQuatLagrangian`,
  `augRealLagrangian`, `quatLagrangian_eq_augQuatLagrangian`,
  `quatLagrangian_eq_augRealLagrangian`, `quatDualFun`,
  `quatDualFun_le_of_isQuatConvexFeasible`.
- Section IV-D (eqs. (50)–(51), Proposition 4 `eq:KKT1`–`eq:KKTend`, Proposition 5
  `\label{prop:StationaryLagrangian}`, `eq:StationaryLagrangianH`):
  `isMinOn_quatConvexFeasibleSet_iff_inner_nonneg`, `IsQuatKKT`, `isQuatKKT_iff_isStdKKT`,
  `IsQuatKKT.isMinOn`, `IsQuatKKT.zero_duality_gap`, `IsQuatKKT.dual_optimal`,
  `exists_isQuatKKT_univ_of_isMinOn_of_hasSlater`, `quatConjGrad_quatLagrangian`,
  `IsQuatKKT.explicit_stationarity`.
-/

namespace Papers.arxiv_2102_02763

open Quaternion Matrix Set
open scoped RealInnerProductSpace InnerProductSpace BigOperators Gradient

public section

private lemma augRealFun_apply' {n : ℕ} (f : QVec n → ℝ) (x : RVec n) :
    augRealFun f x = f ((augRealEquiv n).symm x) :=
  augRealFun_apply f x

private lemma augRealGrad_def' {n : ℕ} (f : QVec n → ℝ) (q : QVec n) :
    augRealGrad f q = gradient (augRealFun f) (augRealEquiv n q) :=
  augRealGrad_def f q

/-! ### Section IV-A: Convex sets, cones, and convex cones -/

/-- A subset `C ⊆ ℍ^n` is a cone if `θ • q ∈ C` for every `q ∈ C` and `θ ≥ 0`
(Section IV-A, Definition of cone). -/
def IsQuatCone {n : ℕ} (C : Set (QVec n)) : Prop :=
  ∀ q ∈ C, ∀ θ : ℝ, 0 ≤ θ → θ • q ∈ C

/-- Definitional unfolding of `IsQuatCone`. -/
theorem isQuatCone_def {n : ℕ} (C : Set (QVec n)) :
    IsQuatCone C = (∀ q ∈ C, ∀ θ : ℝ, 0 ≤ θ → θ • q ∈ C) := by
  unfold IsQuatCone; rfl

@[simp]
theorem isQuatCone_iff {n : ℕ} {C : Set (QVec n)} :
    IsQuatCone C ↔ ∀ q ∈ C, ∀ θ : ℝ, 0 ≤ θ → θ • q ∈ C := by
  unfold IsQuatCone; exact Iff.rfl

/-- A subset `C ⊆ ℍ^n` is a convex cone if it is convex and a cone
(Section IV-A, Definition of convex cone). -/
def IsQuatConvexCone {n : ℕ} (C : Set (QVec n)) : Prop :=
  Convex ℝ C ∧ IsQuatCone C

/-- Definitional unfolding of `IsQuatConvexCone`. -/
theorem isQuatConvexCone_def {n : ℕ} (C : Set (QVec n)) :
    IsQuatConvexCone C = (Convex ℝ C ∧ IsQuatCone C) := by
  unfold IsQuatConvexCone; rfl

/-- Characterization of a quaternion convex cone by nonnegative real linear combinations
`θ₁ • p + θ₂ • q ∈ C` for `p, q ∈ C` and `θ₁, θ₂ ≥ 0`. -/
theorem isQuatConvexCone_iff {n : ℕ} {C : Set (QVec n)} :
    IsQuatConvexCone C ↔
      ∀ p ∈ C, ∀ q ∈ C, ∀ θ₁ θ₂ : ℝ, 0 ≤ θ₁ → 0 ≤ θ₂ → θ₁ • p + θ₂ • q ∈ C := by
  constructor
  · rintro ⟨hconv, hcone⟩ p hp q hq θ₁ θ₂ hθ₁ hθ₂
    by_cases hs : θ₁ + θ₂ = 0
    · have h1 : θ₁ = 0 := by linarith
      have h2 : θ₂ = 0 := by linarith
      simpa [h1, h2] using hcone p hp 0 le_rfl
    · have hs_pos : 0 < θ₁ + θ₂ := lt_of_le_of_ne (by linarith) (Ne.symm hs)
      have ha : 0 ≤ θ₁ / (θ₁ + θ₂) := div_nonneg hθ₁ hs_pos.le
      have hb : 0 ≤ θ₂ / (θ₁ + θ₂) := div_nonneg hθ₂ hs_pos.le
      have hab : θ₁ / (θ₁ + θ₂) + θ₂ / (θ₁ + θ₂) = 1 := by
        rw [← add_div, div_self hs_pos.ne']
      have hmem := hconv hp hq ha hb hab
      have hscaled := hcone _ hmem (θ₁ + θ₂) hs_pos.le
      have h1 : (θ₁ + θ₂) * (θ₁ / (θ₁ + θ₂)) = θ₁ := mul_div_cancel₀ θ₁ hs_pos.ne'
      have h2 : (θ₁ + θ₂) * (θ₂ / (θ₁ + θ₂)) = θ₂ := mul_div_cancel₀ θ₂ hs_pos.ne'
      rwa [smul_add, smul_smul, smul_smul, h1, h2] at hscaled
  · intro h
    refine ⟨fun p hp q hq a b ha hb _ ↦ h p hp q hq a b ha hb, fun q hq θ hθ ↦ ?_⟩
    simpa using h q hq q hq θ 0 hθ le_rfl

/-- `C ⊆ ℍ^n` is convex iff its augmented real image `(augRealEquiv n) '' C ⊆ ℝ^{4n}` is convex. -/
theorem convex_iff_augReal_convex {n : ℕ} (C : Set (QVec n)) :
    Convex ℝ C ↔ Convex ℝ ((augRealEquiv n) '' C) := by
  constructor
  · intro h
    exact h.linear_image (augRealEquiv n).toLinearEquiv.toLinearMap
  · intro h
    have himg :
        ((augRealEquiv n).symm.toLinearEquiv.toLinearMap) '' ((augRealEquiv n) '' C) = C := by
      ext q
      simp
    rw [← himg]
    exact h.linear_image (augRealEquiv n).symm.toLinearEquiv.toLinearMap

/-- `C ⊆ ℍ^n` is a cone iff `(augRealEquiv n) '' C ⊆ ℝ^{4n}` is closed under nonnegative scaling. -/
theorem isQuatCone_iff_augReal_cone {n : ℕ} (C : Set (QVec n)) :
    IsQuatCone C ↔
      ∀ x ∈ (augRealEquiv n) '' C, ∀ θ : ℝ, 0 ≤ θ → θ • x ∈ (augRealEquiv n) '' C := by
  constructor
  · rintro h _ ⟨q, hq, rfl⟩ θ hθ
    exact ⟨θ • q, h q hq θ hθ, map_smul (augRealEquiv n) θ q⟩
  · intro h q hq θ hθ
    obtain ⟨r, hr, hreq⟩ := h (augRealEquiv n q) ⟨q, hq, rfl⟩ θ hθ
    rw [← map_smul] at hreq
    rwa [(augRealEquiv n).injective hreq] at hr

/-- `C ⊆ ℍ^n` is a convex cone iff `(augRealEquiv n) '' C ⊆ ℝ^{4n}` is a convex cone. -/
theorem isQuatConvexCone_iff_augReal_convexCone {n : ℕ} (C : Set (QVec n)) :
    IsQuatConvexCone C ↔
      Convex ℝ ((augRealEquiv n) '' C) ∧
        ∀ x ∈ (augRealEquiv n) '' C, ∀ θ : ℝ, 0 ≤ θ → θ • x ∈ (augRealEquiv n) '' C :=
  and_congr (convex_iff_augReal_convex C) (isQuatCone_iff_augReal_cone C)

/-- Augmented quaternion image `C_H = {(q, q^i, q^j, q^k) | q ∈ C} ⊆ ℍ^{4n}`
(Section IV-A, Remark 1). -/
def augQuatSet {n : ℕ} (C : Set (QVec n)) : Set (Fin 4 × Fin n → ℍ) :=
  (augQuat n) '' C

/-- Definitional unfolding of `augQuatSet`. -/
theorem augQuatSet_def {n : ℕ} (C : Set (QVec n)) :
    augQuatSet C = (augQuat n) '' C := by
  unfold augQuatSet; rfl

/-- Injectivity of the augmented quaternion embedding `augQuat n`. -/
theorem augQuat_injective (n : ℕ) : Function.Injective (augQuat n) := by
  intro p q h
  ext i : 1
  have hi := congrFun h (0, i)
  simpa [augQuat_apply] using hi

/-- **Remark 1 (convex sets)**: `C ⊆ ℍ^n` is convex iff `augQuatSet C ⊆ ℍ^{4n}` is convex. -/
theorem convex_iff_augQuatSet_convex {n : ℕ} (C : Set (QVec n)) :
    Convex ℝ C ↔ Convex ℝ (augQuatSet C) := by
  constructor
  · intro h
    exact h.linear_image (augQuat n)
  · intro h p hp q hq a b ha hb hab
    have hmem := h ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ ha hb hab
    obtain ⟨r, hr, hreq⟩ := hmem
    rw [← map_smul, ← map_smul, ← map_add] at hreq
    rwa [augQuat_injective n hreq] at hr

/-- **Remark 1 (convex cones)**: `C ⊆ ℍ^n` is a convex cone iff `augQuatSet C ⊆ ℍ^{4n}` is a
convex cone. -/
theorem isQuatConvexCone_iff_augQuatSet_convexCone {n : ℕ} (C : Set (QVec n)) :
    IsQuatConvexCone C ↔
      Convex ℝ (augQuatSet C) ∧
        ∀ x ∈ augQuatSet C, ∀ θ : ℝ, 0 ≤ θ → θ • x ∈ augQuatSet C := by
  refine and_congr (convex_iff_augQuatSet_convex C) ⟨?_, ?_⟩
  · rintro h _ ⟨q, hq, rfl⟩ θ hθ
    exact ⟨θ • q, h q hq θ hθ, map_smul (augQuat n) θ q⟩
  · intro h q hq θ hθ
    obtain ⟨r, hr, hreq⟩ := h (augQuat n q) ⟨q, hq, rfl⟩ θ hθ
    rw [← map_smul] at hreq
    rwa [augQuat_injective n hreq] at hr

/-! ### Section IV-A: Convex functions, Proposition 3, and least-squares example -/

/-- `f : QVec n → ℝ` is convex on `D` iff `augRealFun f` is convex on `(augRealEquiv n) '' D`
(Section IV-A, Definition of convex function). -/
theorem convexOn_iff_augRealFun {n : ℕ} (D : Set (QVec n)) (f : QVec n → ℝ) :
    ConvexOn ℝ D f ↔ ConvexOn ℝ ((augRealEquiv n) '' D) (augRealFun f) := by
  constructor
  · rintro ⟨hD, hf⟩
    refine ⟨(convex_iff_augReal_convex D).1 hD, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a b ha hb hab
    simp only [augRealFun_apply', ← map_smul, ← map_add, LinearIsometryEquiv.symm_apply_apply]
    exact hf hp hq ha hb hab
  · rintro ⟨hD, hf⟩
    refine ⟨(convex_iff_augReal_convex D).2 hD, fun p hp q hq a b ha hb hab ↦ ?_⟩
    have hmem := hf ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ ha hb hab
    simp only [augRealFun_apply', ← map_smul, ← map_add,
      LinearIsometryEquiv.symm_apply_apply] at hmem
    exact hmem

/-- `f : QVec n → ℝ` is strictly convex on `D` iff `augRealFun f` is strictly convex on
`(augRealEquiv n) '' D`. -/
theorem strictConvexOn_iff_augRealFun {n : ℕ} (D : Set (QVec n)) (f : QVec n → ℝ) :
    StrictConvexOn ℝ D f ↔ StrictConvexOn ℝ ((augRealEquiv n) '' D) (augRealFun f) := by
  constructor
  · rintro ⟨hD, hf⟩
    refine ⟨(convex_iff_augReal_convex D).1 hD, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne a b ha hb hab
    have hpq : p ≠ q := fun h ↦ hne (congrArg (augRealEquiv n) h)
    simp only [augRealFun_apply', ← map_smul, ← map_add, LinearIsometryEquiv.symm_apply_apply]
    exact hf hp hq hpq ha hb hab
  · rintro ⟨hD, hf⟩
    refine ⟨(convex_iff_augReal_convex D).2 hD, fun p hp q hq hpq a b ha hb hab ↦ ?_⟩
    have hne : augRealEquiv n p ≠ augRealEquiv n q :=
      fun h ↦ hpq ((augRealEquiv n).injective h)
    have hmem := hf ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ hne ha hb hab
    simp only [augRealFun_apply', ← map_smul, ← map_add,
      LinearIsometryEquiv.symm_apply_apply] at hmem
    exact hmem

/-- The conjugated quaternion gradient `∇_{q*} f(q)` equals `(1/4)` times the quaternion vector
corresponding to `augRealGrad f q`. -/
theorem quatConjGrad_eq_quarter_augRealEquiv_symm {n : ℕ} (f : QVec n → ℝ) (q : QVec n) :
    quatConjGrad f q = (1 / 4 : ℝ) • (augRealEquiv n).symm (augRealGrad f q) := by
  apply augQuat_injective n
  rw [← augQuatConjGrad_eq_augQuat, augQuatConjGrad_eq_quarter_augJ_mulVec,
    map_smul, augQuat_eq_augJ_mul_augReal, LinearIsometryEquiv.apply_symm_apply]
  ext idx : 1
  simp [Algebra.smul_def, smul_eq_mul]

private lemma inner_quatVec_eq_re_sum {p : ℕ} (u v : QVec p) :
    ⟪u, v⟫_ℝ = (∑ j : Fin p, star (u j) * v j).re := by
  change ⟪u, v⟫_ℝ = (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)) (∑ j : Fin p, star (u j) * v j)
  rw [PiLp.inner_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Quaternion.inner_def]
  simp only [QuaternionAlgebra.reₗ_apply]
  have hcomm : (u j * star (v j)).re = (star (u j) * v j).re := by
    simp
  exact hcomm

/-- Equality of the first-order inner-product directional terms in `ℍ^n`, `ℍ^{4n}`, and
`ℝ^{4n}` (`Proposition 3`, eqs. (41)–(43)). -/
theorem firstOrder_directional_inner_eq {n : ℕ} (f : QVec n → ℝ) (p q : QVec n) :
    4 * (∑ i : Fin n, star (quatConjGrad f q i) * (p i - q i)).re =
      (∑ idx : Fin 4 × Fin n,
        star (augQuatConjGrad f q idx) * (augQuat n p idx - augQuat n q idx)).re ∧
    (∑ idx : Fin 4 × Fin n,
      star (augQuatConjGrad f q idx) * (augQuat n p idx - augQuat n q idx)).re =
      ⟪augRealGrad f q, augRealEquiv n p - augRealEquiv n q⟫_ℝ := by
  have hcons := conservation_inner_product (quatConjGrad f q) (p - q)
  have hre_q :
      (∑ i : Fin n, star (quatConjGrad f q i) * (p i - q i)).re =
        ⟪quatConjGrad f q, p - q⟫_ℝ :=
    (inner_quatVec_eq_re_sum (quatConjGrad f q) (p - q)).symm
  have hre_H :
      augQuatInner (augQuat n (quatConjGrad f q)) (augQuat n (p - q)) =
        (1 / 4 : ℝ) *
          (∑ idx : Fin 4 × Fin n,
            star (augQuatConjGrad f q idx) * (augQuat n p idx - augQuat n q idx)).re := by
    rw [augQuatInner_def, augQuatConjGrad_eq_augQuat, map_sub]
    rfl
  have h1 :
      4 * (∑ i : Fin n, star (quatConjGrad f q i) * (p i - q i)).re =
        (∑ idx : Fin 4 × Fin n,
          star (augQuatConjGrad f q idx) * (augQuat n p idx - augQuat n q idx)).re := by
    rw [hre_q, hcons.1, hcons.2, hre_H]
    ring
  refine ⟨h1, ?_⟩
  rw [← h1, hre_q, hcons.1, quatConjGrad_eq_quarter_augRealEquiv_symm, map_smul,
    LinearIsometryEquiv.apply_symm_apply, map_sub, real_inner_smul_left]
  ring

private lemma convexOn_of_inner_gradient_sub_le {n : ℕ} {D : Set (QVec n)} {f : QVec n → ℝ}
    (hD : Convex ℝ D)
    (hgrad : ∀ p ∈ D, ∀ q ∈ D,
      f q + ⟪augRealGrad f q, augRealEquiv n p - augRealEquiv n q⟫_ℝ ≤ f p) :
    ConvexOn ℝ D f := by
  refine ⟨hD, fun p hp q hq a b ha hb hab ↦ ?_⟩
  set r : QVec n := a • p + b • q
  have hr : r ∈ D := hD hp hq ha hb hab
  have hp_le := hgrad p hp r hr
  have hq_le := hgrad q hq r hr
  have hlin :
      a * ⟪augRealGrad f r, augRealEquiv n p - augRealEquiv n r⟫_ℝ +
        b * ⟪augRealGrad f r, augRealEquiv n q - augRealEquiv n r⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
    have hvec :
        a • (augRealEquiv n p - augRealEquiv n r) +
          b • (augRealEquiv n q - augRealEquiv n r) = 0 := by
      have hrR : augRealEquiv n r = a • augRealEquiv n p + b • augRealEquiv n q := by
        simp [r, map_add, map_smul]
      rw [hrR]
      have hcomb :
          a • (augRealEquiv n p - (a • augRealEquiv n p + b • augRealEquiv n q)) +
            b • (augRealEquiv n q - (a • augRealEquiv n p + b • augRealEquiv n q)) =
          (1 - (a + b)) • (a • augRealEquiv n p + b • augRealEquiv n q) := by
        module
      rw [hcomb, hab, sub_self, zero_smul]
    rw [hvec, inner_zero_right]
  have hsum :
      (a + b) * f r +
        (a * ⟪augRealGrad f r, augRealEquiv n p - augRealEquiv n r⟫_ℝ +
          b * ⟪augRealGrad f r, augRealEquiv n q - augRealEquiv n r⟫_ℝ) ≤
        a * f p + b * f q := by
    nlinarith [mul_le_mul_of_nonneg_left hp_le ha, mul_le_mul_of_nonneg_left hq_le hb]
  rw [hlin, hab, one_mul, add_zero] at hsum
  simpa [r] using hsum

/-- **Proposition 3 (`prop:firstOrderConvexCharacterization`, eqs. (41)–(43))**: For a
real-differentiable function `f : QVec n → ℝ` on a convex domain `D`, convexity of `f` on `D` is
equivalent to the first-order tangent-plane inequalities in `ℍ^n`, `ℍ^{4n}`, and `ℝ^{4n}`. -/
theorem firstOrderConvexCharacterization_tfae {n : ℕ} {D : Set (QVec n)} {f : QVec n → ℝ}
    (hD : Convex ℝ D) (hdiff : ∀ q ∈ D, DifferentiableAt ℝ (augRealFun f) (augRealEquiv n q)) :
    List.TFAE
      [ConvexOn ℝ D f,
       ∀ p ∈ D, ∀ q ∈ D,
         f p ≥ f q + 4 * (∑ i : Fin n, star (quatConjGrad f q i) * (p i - q i)).re,
       ∀ p ∈ D, ∀ q ∈ D,
         f p ≥ f q +
           (∑ idx : Fin 4 × Fin n,
             star (augQuatConjGrad f q idx) * (augQuat n p idx - augQuat n q idx)).re,
       ∀ p ∈ D, ∀ q ∈ D,
         f p ≥ f q + ⟪augRealGrad f q, augRealEquiv n p - augRealEquiv n q⟫_ℝ] := by
  tfae_have 1 → 4 := by
    intro hf p hp q hq
    have hfR := (convexOn_iff_augRealFun D f).1 hf
    have hsub := Optimization.inner_gradient_sub_le_of_convexOn hfR ⟨q, hq, rfl⟩ ⟨p, hp, rfl⟩
      (hdiff q hq)
    have hpR : augRealFun f (augRealEquiv n p) = f p := by simp
    have hqR : augRealFun f (augRealEquiv n q) = f q := by simp
    change f q + ⟪augRealGrad f q, augRealEquiv n p - augRealEquiv n q⟫_ℝ ≤ f p
    rw [augRealGrad_def']
    linarith
  tfae_have 4 → 1 := fun h ↦
    convexOn_of_inner_gradient_sub_le hD fun p hp q hq ↦ h p hp q hq
  tfae_have 2 ↔ 3 := by
    constructor <;> intro h p hp q hq <;>
      have heq := (firstOrder_directional_inner_eq f p q).1
    · rw [← heq]; exact h p hp q hq
    · rw [heq]; exact h p hp q hq
  tfae_have 3 ↔ 4 := by
    constructor <;> intro h p hp q hq <;>
      have heq := (firstOrder_directional_inner_eq f p q).2
    · rw [← heq]; exact h p hp q hq
    · rw [heq]; exact h p hp q hq
  tfae_finish

/-- **Section IV-A Example (`eq:exampleConvexFunction`)**: The widely affine residual squared
norm `‖P₁ q + P₂ q^i + P₃ q^j + P₄ q^k - b‖₂^2` equals the augmented real residual squared
norm `‖P_R q_R - b_R‖₂^2`. -/
theorem widelyAffine_norm_sq_eq_realAug {p n : ℕ}
    (P₁ P₂ P₃ P₄ : Matrix (Fin p) (Fin n) ℍ) (b : Fin p → ℍ) (q : QVec n) :
    ‖WithLp.toLp 2 (widelyAffineMap P₁ P₂ P₃ P₄ q - b)‖ ^ 2 =
      ‖realAugLinOfWidely P₁ P₂ P₃ P₄ (augRealEquiv n q) -
        augRealEquiv p (WithLp.toLp 2 b)‖ ^ 2 := by
  rw [← (augRealEquiv p).norm_map]
  congr 2
  have hsplit : WithLp.toLp 2 (widelyAffineMap P₁ P₂ P₃ P₄ q - b) =
      WithLp.toLp 2 (widelyAffineMap P₁ P₂ P₃ P₄ q) - WithLp.toLp 2 b := by
    ext i : 1; rfl
  rw [hsplit, map_sub, realAugLinOfWidely_augRealEquiv]

/-- **Section IV-A Example (`eq:exampleConvexFunction`)**: For arbitrary
`P₁, P₂, P₃, P₄ ∈ ℍ^{p × n}` and `b ∈ ℍ^p`, `q ↦ ‖P₁ q + P₂ q^i + P₃ q^j + P₄ q^k - b‖₂^2` is
convex on `ℍ^n`. -/
theorem convexOn_widelyAffine_norm_sq {p n : ℕ}
    (P₁ P₂ P₃ P₄ : Matrix (Fin p) (Fin n) ℍ) (b : Fin p → ℍ) :
    ConvexOn ℝ Set.univ
      (fun q : QVec n ↦ ‖WithLp.toLp 2 (widelyAffineMap P₁ P₂ P₃ P₄ q - b)‖ ^ 2) := by
  have hfun :
      (fun q : QVec n ↦ ‖WithLp.toLp 2 (widelyAffineMap P₁ P₂ P₃ P₄ q - b)‖ ^ 2) =
        fun q : QVec n ↦
          ‖realAugLinOfWidely P₁ P₂ P₃ P₄ (augRealEquiv n q) -
            augRealEquiv p (WithLp.toLp 2 b)‖ ^ 2 :=
    funext (widelyAffine_norm_sq_eq_realAug P₁ P₂ P₃ P₄ b)
  rw [hfun]
  have hnorm_sq : ConvexOn ℝ Set.univ (fun y : RVec p ↦ ‖y‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq1 : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
      sq_le_sq.2 (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
        exact htri)
    have hsq2 : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
          a * b * (‖x‖ - ‖y‖) ^ 2 := by
        have hb' : b = 1 - a := by linarith
        subst hb'; ring
      nlinarith [mul_nonneg ha hb, sq_nonneg (‖x‖ - ‖y‖)]
    simpa [smul_eq_mul] using hsq1.trans hsq2
  let A : QVec n →ᵃ[ℝ] RVec p :=
    ((realAugLinOfWidely P₁ P₂ P₃ P₄).toAffineMap.comp
        (augRealEquiv n).toAffineEquiv.toAffineMap) -
      AffineMap.const ℝ (QVec n) (augRealEquiv p (WithLp.toLp 2 b))
  simpa [A, Function.comp_def] using hnorm_sq.comp_affineMap A

/-! ### Section IV-B: General constrained quaternion convex programs `(P)`, `(P_H)`, `(P_R)` -/

/-- Feasibility predicate for the constrained quaternion convex program `(P)` (`eq:GenericOptimH`):
`q ∈ D`, `g i q ≤ 0` for all `i`, and `A₁ q + A₂ q^i + A₃ q^j + A₄ q^k = b`. -/
def IsQuatConvexFeasible {n m p : ℕ} (D : Set (QVec n)) (g : Fin m → QVec n → ℝ)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) (b : Fin p → ℍ) (q : QVec n) : Prop :=
  q ∈ D ∧ (∀ i, g i q ≤ 0) ∧ widelyAffineMap A₁ A₂ A₃ A₄ q = b

/-- Definitional unfolding of `IsQuatConvexFeasible`. -/
theorem isQuatConvexFeasible_def {n m p : ℕ} (D : Set (QVec n)) (g : Fin m → QVec n → ℝ)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) (b : Fin p → ℍ) (q : QVec n) :
    IsQuatConvexFeasible D g A₁ A₂ A₃ A₄ b q =
      (q ∈ D ∧ (∀ i, g i q ≤ 0) ∧ widelyAffineMap A₁ A₂ A₃ A₄ q = b) := by
  unfold IsQuatConvexFeasible; rfl

@[simp]
theorem isQuatConvexFeasible_iff {n m p : ℕ} {D : Set (QVec n)} {g : Fin m → QVec n → ℝ}
    {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ} {b : Fin p → ℍ} {q : QVec n} :
    IsQuatConvexFeasible D g A₁ A₂ A₃ A₄ b q ↔
      q ∈ D ∧ (∀ i, g i q ≤ 0) ∧ widelyAffineMap A₁ A₂ A₃ A₄ q = b := by
  unfold IsQuatConvexFeasible; exact Iff.rfl

/-- Feasible set `ℱ` of the constrained quaternion convex program `(P)` (`Section IV-D`,
eq. (50)). -/
def quatConvexFeasibleSet {n m p : ℕ} (D : Set (QVec n)) (g : Fin m → QVec n → ℝ)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) (b : Fin p → ℍ) : Set (QVec n) :=
  {q | IsQuatConvexFeasible D g A₁ A₂ A₃ A₄ b q}

/-- Definitional unfolding of `quatConvexFeasibleSet`. -/
theorem quatConvexFeasibleSet_def {n m p : ℕ} (D : Set (QVec n)) (g : Fin m → QVec n → ℝ)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) (b : Fin p → ℍ) :
    quatConvexFeasibleSet D g A₁ A₂ A₃ A₄ b = {q | IsQuatConvexFeasible D g A₁ A₂ A₃ A₄ b q} := by
  unfold quatConvexFeasibleSet; rfl

@[simp]
theorem mem_quatConvexFeasibleSet_iff {n m p : ℕ} {D : Set (QVec n)} {g : Fin m → QVec n → ℝ}
    {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ} {b : Fin p → ℍ} {q : QVec n} :
    q ∈ quatConvexFeasibleSet D g A₁ A₂ A₃ A₄ b ↔ IsQuatConvexFeasible D g A₁ A₂ A₃ A₄ b q :=
  Iff.rfl

/-- **Equivalence of feasibility across `(P)`, `(P_H)`, and `(P_R)` (Section IV-B, tagged `(P)`,
`(P_H)`, `(P_R)`)**:
`q ∈ ℍ^n` is feasible for `(P)` iff `q_H` is feasible for `(P_H)` iff `q_R` is feasible for
`(P_R)`. -/
theorem isQuatConvexFeasible_tfae {n m p : ℕ} (D : Set (QVec n)) (g : Fin m → QVec n → ℝ)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) (b : Fin p → ℍ) (q : QVec n) :
    List.TFAE
      [IsQuatConvexFeasible D g A₁ A₂ A₃ A₄ b q,
       q ∈ D ∧ (∀ i, g i q ≤ 0) ∧
         quatAugMatOfWidely A₁ A₂ A₃ A₄ *ᵥ augQuat n q = augQuat p (WithLp.toLp 2 b),
       Optimization.IsStdConvexFeasible ((augRealEquiv n) '' D) (fun i x ↦ augRealFun (g i) x)
         (realAugLinOfWidely A₁ A₂ A₃ A₄) (augRealEquiv p (WithLp.toLp 2 b))
         (augRealEquiv n q)] := by
  have haff := widelyAffine_constraint_tfae A₁ A₂ A₃ A₄ b q
  tfae_have 1 → 2 := fun ⟨hqD, hqg, hqA⟩ ↦ ⟨hqD, hqg, (haff.out 1 2).1 hqA⟩
  tfae_have 2 → 3 := by
    rintro ⟨hqD, hqg, hqH⟩
    refine ⟨⟨q, hqD, rfl⟩, fun i ↦ ?_, sub_eq_zero.2 ((haff.out 2 3).1 hqH)⟩
    simpa [augRealFun_apply'] using hqg i
  tfae_have 3 → 1 := by
    rintro ⟨⟨q', hq'D, hq'eq⟩, hqg, hqR⟩
    have hqq' : q' = q := (augRealEquiv n).injective hq'eq
    subst hqq'
    refine ⟨hq'D, fun i ↦ ?_, (haff.out 3 1).1 (sub_eq_zero.1 hqR)⟩
    simpa [augRealFun_apply'] using hqg i
  tfae_finish

/-- Convexity of the quaternion feasible set `quatConvexFeasibleSet D g A₁ A₂ A₃ A₄ b`. -/
theorem convex_quatConvexFeasibleSet {n m p : ℕ} {D : Set (QVec n)} {g : Fin m → QVec n → ℝ}
    {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ} {b : Fin p → ℍ}
    (hD : Convex ℝ D) (hg : ∀ i, ConvexOn ℝ D (g i)) :
    Convex ℝ (quatConvexFeasibleSet D g A₁ A₂ A₃ A₄ b) := by
  have hstd := Optimization.convex_stdConvexFeasibleSet
    (A := realAugLinOfWidely A₁ A₂ A₃ A₄) (b := augRealEquiv p (WithLp.toLp 2 b))
    ((convex_iff_augReal_convex D).1 hD)
    (fun i ↦ (convexOn_iff_augRealFun D (g i)).1 (hg i))
  have heq : quatConvexFeasibleSet D g A₁ A₂ A₃ A₄ b =
      (augRealEquiv n) ⁻¹'
        Optimization.stdConvexFeasibleSet ((augRealEquiv n) '' D) (fun i x ↦ augRealFun (g i) x)
          (realAugLinOfWidely A₁ A₂ A₃ A₄) (augRealEquiv p (WithLp.toLp 2 b)) := by
    ext q
    exact (isQuatConvexFeasible_tfae D g A₁ A₂ A₃ A₄ b q).out 1 3
  rw [heq]
  exact hstd.linear_preimage (augRealEquiv n).toLinearEquiv.toLinearMap

/-! ### Section IV-C: Lagrangians, dual function, and weak duality -/

/-- Quaternion Lagrangian `L(q, ν, λ)` associated with `(P)` (`eq:LagrangianH`). -/
noncomputable def quatLagrangian {n m p : ℕ} (f₀ : QVec n → ℝ) (g : Fin m → QVec n → ℝ)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) (b : Fin p → ℍ)
    (q : QVec n) (ν : Fin m → ℝ) (lam : Fin p → ℍ) : ℝ :=
  f₀ q + (∑ i : Fin m, ν i * g i q) +
    (∑ j : Fin p, star (lam j) * (widelyAffineMap A₁ A₂ A₃ A₄ q j - b j)).re

/-- Definitional unfolding of `quatLagrangian`. -/
theorem quatLagrangian_def {n m p : ℕ} (f₀ : QVec n → ℝ) (g : Fin m → QVec n → ℝ)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) (b : Fin p → ℍ)
    (q : QVec n) (ν : Fin m → ℝ) (lam : Fin p → ℍ) :
    quatLagrangian f₀ g A₁ A₂ A₃ A₄ b q ν lam =
      f₀ q + (∑ i : Fin m, ν i * g i q) +
        (∑ j : Fin p, star (lam j) * (widelyAffineMap A₁ A₂ A₃ A₄ q j - b j)).re := by
  unfold quatLagrangian; rfl

/-- Augmented quaternion Lagrangian `L(q_H, ν, λ_H)` associated with `(P_H)` (`eq:LagrangianaH`). -/
noncomputable def augQuatLagrangian {n m p : ℕ} (f₀ : QVec n → ℝ) (g : Fin m → QVec n → ℝ)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) (b : Fin p → ℍ)
    (q : QVec n) (ν : Fin m → ℝ) (lam : Fin p → ℍ) : ℝ :=
  f₀ q + (∑ i : Fin m, ν i * g i q) +
    (1 / 4 : ℝ) *
      (∑ idx : Fin 4 × Fin p,
        star (augQuat p (WithLp.toLp 2 lam) idx) *
          ((quatAugMatOfWidely A₁ A₂ A₃ A₄ *ᵥ augQuat n q) idx -
            augQuat p (WithLp.toLp 2 b) idx)).re

/-- Definitional unfolding of `augQuatLagrangian`. -/
theorem augQuatLagrangian_def {n m p : ℕ} (f₀ : QVec n → ℝ) (g : Fin m → QVec n → ℝ)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) (b : Fin p → ℍ)
    (q : QVec n) (ν : Fin m → ℝ) (lam : Fin p → ℍ) :
    augQuatLagrangian f₀ g A₁ A₂ A₃ A₄ b q ν lam =
      f₀ q + (∑ i : Fin m, ν i * g i q) +
        (1 / 4 : ℝ) *
          (∑ idx : Fin 4 × Fin p,
            star (augQuat p (WithLp.toLp 2 lam) idx) *
              ((quatAugMatOfWidely A₁ A₂ A₃ A₄ *ᵥ augQuat n q) idx -
                augQuat p (WithLp.toLp 2 b) idx)).re := by
  unfold augQuatLagrangian; rfl

/-- Augmented real Lagrangian `L(q_R, ν, λ_R)` associated with `(P_R)` (`eq:LagrangianaR`). -/
noncomputable def augRealLagrangian {n m p : ℕ} (f₀ : QVec n → ℝ) (g : Fin m → QVec n → ℝ)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) (b : Fin p → ℍ)
    (xR : RVec n) (ν : Fin m → ℝ) (lamR : RVec p) : ℝ :=
  augRealFun f₀ xR + (∑ i : Fin m, ν i * augRealFun (g i) xR) +
    ⟪lamR, realAugLinOfWidely A₁ A₂ A₃ A₄ xR - augRealEquiv p (WithLp.toLp 2 b)⟫_ℝ

/-- Definitional unfolding of `augRealLagrangian`. -/
theorem augRealLagrangian_def {n m p : ℕ} (f₀ : QVec n → ℝ) (g : Fin m → QVec n → ℝ)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) (b : Fin p → ℍ)
    (xR : RVec n) (ν : Fin m → ℝ) (lamR : RVec p) :
    augRealLagrangian f₀ g A₁ A₂ A₃ A₄ b xR ν lamR =
      augRealFun f₀ xR + (∑ i : Fin m, ν i * augRealFun (g i) xR) +
        ⟪lamR, realAugLinOfWidely A₁ A₂ A₃ A₄ xR - augRealEquiv p (WithLp.toLp 2 b)⟫_ℝ := by
  unfold augRealLagrangian; rfl

/-- **Section IV-C Remark (part 1)**: `L(q, ν, λ) = L(q_H, ν, λ_H)`. -/
theorem quatLagrangian_eq_augQuatLagrangian {n m p : ℕ} (f₀ : QVec n → ℝ)
    (g : Fin m → QVec n → ℝ) (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) (b : Fin p → ℍ)
    (q : QVec n) (ν : Fin m → ℝ) (lam : Fin p → ℍ) :
    quatLagrangian f₀ g A₁ A₂ A₃ A₄ b q ν lam =
      augQuatLagrangian f₀ g A₁ A₂ A₃ A₄ b q ν lam := by
  rw [quatLagrangian_def, augQuatLagrangian_def]
  congr 1
  let res : QVec p := WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ q - b)
  have hcons := (conservation_inner_product (WithLp.toLp 2 lam) res).1.trans
    (conservation_inner_product (WithLp.toLp 2 lam) res).2
  have hL : ⟪WithLp.toLp 2 lam, res⟫_ℝ =
      (∑ j : Fin p, star (lam j) * (widelyAffineMap A₁ A₂ A₃ A₄ q j - b j)).re :=
    inner_quatVec_eq_re_sum (WithLp.toLp 2 lam) res
  rw [← hL, hcons, augQuatInner_def]
  congr 2
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  congr 1
  have hsplit : res = WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ q) - WithLp.toLp 2 b := by
    ext j : 1; rfl
  rw [hsplit, map_sub, ← quatAugMatOfWidely_mulVec_augQuat]
  rfl

/-- **Section IV-C Remark (part 2)**: `L(q, ν, λ) = L(q_R, ν, λ_R)`. -/
theorem quatLagrangian_eq_augRealLagrangian {n m p : ℕ} (f₀ : QVec n → ℝ)
    (g : Fin m → QVec n → ℝ) (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) (b : Fin p → ℍ)
    (q : QVec n) (ν : Fin m → ℝ) (lam : Fin p → ℍ) :
    quatLagrangian f₀ g A₁ A₂ A₃ A₄ b q ν lam =
      augRealLagrangian f₀ g A₁ A₂ A₃ A₄ b (augRealEquiv n q) ν
        (augRealEquiv p (WithLp.toLp 2 lam)) := by
  rw [quatLagrangian_def, augRealLagrangian_def]
  simp only [augRealFun_apply', LinearIsometryEquiv.symm_apply_apply]
  congr 1
  let res : QVec p := WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ q - b)
  have hcons := (conservation_inner_product (WithLp.toLp 2 lam) res).1
  have hL : ⟪WithLp.toLp 2 lam, res⟫_ℝ =
      (∑ j : Fin p, star (lam j) * (widelyAffineMap A₁ A₂ A₃ A₄ q j - b j)).re :=
    inner_quatVec_eq_re_sum (WithLp.toLp 2 lam) res
  rw [← hL, hcons]
  congr 1
  have hsplit : res = WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ q) - WithLp.toLp 2 b := by
    ext j : 1; rfl
  rw [hsplit, map_sub, realAugLinOfWidely_augRealEquiv]

/-- Quaternion Lagrange dual function `g(ν, λ) = inf_{q ∈ D} L(q, ν, λ)`
(`Section IV-C`, eq. (47)). -/
noncomputable def quatDualFun {n m p : ℕ} (D : Set (QVec n)) (f₀ : QVec n → ℝ)
    (g : Fin m → QVec n → ℝ) (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) (b : Fin p → ℍ)
    (ν : Fin m → ℝ) (lam : Fin p → ℍ) : ℝ :=
  sInf ((fun q ↦ quatLagrangian f₀ g A₁ A₂ A₃ A₄ b q ν lam) '' D)

/-- Definitional unfolding of `quatDualFun`. -/
theorem quatDualFun_def {n m p : ℕ} (D : Set (QVec n)) (f₀ : QVec n → ℝ)
    (g : Fin m → QVec n → ℝ) (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) (b : Fin p → ℍ)
    (ν : Fin m → ℝ) (lam : Fin p → ℍ) :
    quatDualFun D f₀ g A₁ A₂ A₃ A₄ b ν lam =
      sInf ((fun q ↦ quatLagrangian f₀ g A₁ A₂ A₃ A₄ b q ν lam) '' D) := by
  unfold quatDualFun; rfl

/-- **Weak duality (`Section IV-C`, eqs. (48)–(49))**: for any feasible `q` and dual multipliers
`ν ≥ 0`, `g(ν, λ) ≤ f₀(q)`. -/
theorem quatDualFun_le_of_isQuatConvexFeasible {n m p : ℕ} {D : Set (QVec n)}
    {f₀ : QVec n → ℝ} {g : Fin m → QVec n → ℝ}
    {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ} {b : Fin p → ℍ}
    {q : QVec n} {ν : Fin m → ℝ} (lam : Fin p → ℍ)
    (hq : q ∈ quatConvexFeasibleSet D g A₁ A₂ A₃ A₄ b)
    (hν : ∀ i, 0 ≤ ν i)
    (hbdd : BddBelow ((fun q' ↦ quatLagrangian f₀ g A₁ A₂ A₃ A₄ b q' ν lam) '' D)) :
    quatDualFun D f₀ g A₁ A₂ A₃ A₄ b ν lam ≤ f₀ q := by
  have hle_lag : quatDualFun D f₀ g A₁ A₂ A₃ A₄ b ν lam ≤
      quatLagrangian f₀ g A₁ A₂ A₃ A₄ b q ν lam :=
    csInf_le hbdd ⟨q, hq.1, rfl⟩
  have hsum_np : (∑ i : Fin m, ν i * g i q) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hν i) (hq.2.1 i)
  have heq_zero :
      (∑ j : Fin p, star (lam j) * (widelyAffineMap A₁ A₂ A₃ A₄ q j - b j)).re = 0 := by
    have hsub : ∀ j : Fin p, widelyAffineMap A₁ A₂ A₃ A₄ q j - b j = 0 := fun j ↦
      sub_eq_zero.2 (congrFun hq.2.2 j)
    simp [hsub]
  rw [quatLagrangian_def, heq_zero, add_zero] at hle_lag
  linarith

/-! ### Section IV-D: Optimality conditions, KKT conditions, and Lagrangian stationarity -/

/-- **Simple optimality condition (`Section IV-D`, eqs. (50)–(51))**: a feasible point `qStar`
minimizes a convex real-differentiable objective `f₀` over `ℱ` iff
`Re(∇_{q*} f₀(qStar)^H (r - qStar)) ≥ 0` for all `r ∈ ℱ`. -/
theorem isMinOn_quatConvexFeasibleSet_iff_inner_nonneg {n m p : ℕ}
    {D : Set (QVec n)} {f₀ : QVec n → ℝ} {g : Fin m → QVec n → ℝ}
    {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ} {b : Fin p → ℍ} {qStar : QVec n}
    (hD : Convex ℝ D) (hf₀ : ConvexOn ℝ D f₀) (hg : ∀ i, ConvexOn ℝ D (g i))
    (hdiff : ∀ q ∈ D, DifferentiableAt ℝ (augRealFun f₀) (augRealEquiv n q))
    (hqStar : qStar ∈ quatConvexFeasibleSet D g A₁ A₂ A₃ A₄ b) :
    IsMinOn f₀ (quatConvexFeasibleSet D g A₁ A₂ A₃ A₄ b) qStar ↔
      ∀ r ∈ quatConvexFeasibleSet D g A₁ A₂ A₃ A₄ b,
        0 ≤ 4 * (∑ i : Fin n, star (quatConjGrad f₀ qStar i) * (r i - qStar i)).re := by
  constructor
  · intro hmin r hr
    rw [(firstOrder_directional_inner_eq f₀ r qStar).1,
      (firstOrder_directional_inner_eq f₀ r qStar).2]
    let xStar : RVec n := augRealEquiv n qStar
    let dR : RVec n := augRealEquiv n r - xStar
    let φ : ℝ → ℝ := fun t ↦ augRealFun f₀ (xStar + t • dR)
    have hgrad : HasGradientAt (augRealFun f₀) (augRealGrad f₀ qStar) xStar := by
      rw [augRealGrad_def']
      exact (hdiff qStar hqStar.1).hasGradientAt
    have hline : HasDerivAt (fun t : ℝ ↦ xStar + t • dR) dR 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dR).const_add xStar
    have hφ_deriv : HasDerivAt φ ⟪augRealGrad f₀ qStar, dR⟫_ℝ 0 := by
      have hf0 : HasFDerivAt (augRealFun f₀)
          (InnerProductSpace.toDual ℝ (RVec n) (augRealGrad f₀ qStar)) (xStar + (0 : ℝ) • dR) := by
        simpa using hasGradientAt_iff_hasFDerivAt.1 hgrad
      simpa [φ, Function.comp_def] using hf0.comp_hasDerivAt (0 : ℝ) hline
    have hF_conv := convex_quatConvexFeasibleSet (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) (A₄ := A₄)
      (b := b) hD hg
    have hφ_min : ∀ t ∈ Icc (0 : ℝ) 1, φ 0 ≤ φ t := by
      rintro t ⟨ht0, ht1⟩
      have hcomb : (1 - t) • qStar + t • r ∈ quatConvexFeasibleSet D g A₁ A₂ A₃ A₄ b :=
        hF_conv hqStar hr (by linarith) ht0 (by ring)
      have hpt : (augRealEquiv n).symm (xStar + t • dR) = (1 - t) • qStar + t • r := by
        simp only [xStar, dR, map_add, map_sub, map_smul, LinearIsometryEquiv.symm_apply_apply]
        module
      have hφ0 : φ 0 = f₀ qStar := by simp [φ, xStar]
      have hφt : φ t = f₀ ((1 - t) • qStar + t • r) := by simp only [φ, augRealFun_apply', hpt]
      rw [hφ0, hφt]
      exact hmin hcomb
    have hsl : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (φ (0 + t) - φ 0))
        (nhdsWithin 0 (Ioi 0)) (nhds ⟪augRealGrad f₀ qStar, dR⟫_ℝ) :=
      hφ_deriv.tendsto_slope_zero_right
    have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), (0 : ℝ) ≤ t⁻¹ • (φ (0 + t) - φ 0) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
      rw [zero_add, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 ht0.le) (sub_nonneg.2 (hφ_min t ⟨ht0.le, ht1.le⟩))
    exact ge_of_tendsto hsl hev
  · intro h r hr
    have hchar := (firstOrderConvexCharacterization_tfae hD hdiff).out 1 2
    have hle := hchar.1 hf₀ r hr.1 qStar hqStar.1
    have hnn := h r hr
    change f₀ qStar ≤ f₀ r
    linarith

private lemma augRealFun_quatLagrangian_eq {n m p : ℕ} (f₀ : QVec n → ℝ)
    (g : Fin m → QVec n → ℝ) (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) (b : Fin p → ℍ)
    (ν : Fin m → ℝ) (lam : Fin p → ℍ) :
    augRealFun (fun q ↦ quatLagrangian f₀ g A₁ A₂ A₃ A₄ b q ν lam) =
      fun x ↦ augRealLagrangian f₀ g A₁ A₂ A₃ A₄ b x ν
        (augRealEquiv p (WithLp.toLp 2 lam)) := by
  ext x : 1
  simp only [augRealFun_apply', quatLagrangian_eq_augRealLagrangian,
    LinearIsometryEquiv.apply_symm_apply]

private lemma augRealGrad_quatLagrangian {n m p : ℕ} {f₀ : QVec n → ℝ}
    {g : Fin m → QVec n → ℝ} {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ} {b : Fin p → ℍ}
    {qStar : QVec n} (ν : Fin m → ℝ) (lam : Fin p → ℍ)
    (hf₀_diff : DifferentiableAt ℝ (augRealFun f₀) (augRealEquiv n qStar))
    (hg_diff : ∀ i, DifferentiableAt ℝ (augRealFun (g i)) (augRealEquiv n qStar)) :
    augRealGrad (fun q ↦ quatLagrangian f₀ g A₁ A₂ A₃ A₄ b q ν lam) qStar =
      augRealGrad f₀ qStar + (∑ i : Fin m, ν i • augRealGrad (g i) qStar) +
        (realAugLinOfWidely A₁ A₂ A₃ A₄).adjoint (augRealEquiv p (WithLp.toLp 2 lam)) := by
  let xStar : RVec n := augRealEquiv n qStar
  let AR : RVec n →L[ℝ] RVec p := realAugLinOfWidely A₁ A₂ A₃ A₄
  let bR : RVec p := augRealEquiv p (WithLp.toLp 2 b)
  let lamR : RVec p := augRealEquiv p (WithLp.toLp 2 lam)
  have hf' : HasFDerivAt (augRealFun f₀)
      (InnerProductSpace.toDual ℝ (RVec n) (augRealGrad f₀ qStar)) xStar := by
    rw [augRealGrad_def']
    exact hasGradientAt_iff_hasFDerivAt.1 hf₀_diff.hasGradientAt
  have hg' : ∀ i : Fin m, HasFDerivAt (fun x ↦ ν i * augRealFun (g i) x)
      (InnerProductSpace.toDual ℝ (RVec n) (ν i • augRealGrad (g i) qStar)) xStar := by
    intro i
    rw [augRealGrad_def', map_smul]
    exact (hasGradientAt_iff_hasFDerivAt.1 (hg_diff i).hasGradientAt).const_mul (ν i)
  have hlin_eq : (fun x : RVec n ↦ ⟪lamR, AR x - bR⟫_ℝ) =
      fun x : RVec n ↦
        (InnerProductSpace.toDual ℝ (RVec n) (AR.adjoint lamR)) x - ⟪lamR, bR⟫_ℝ := by
    ext x : 1
    rw [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left,
      inner_sub_right]
  have hlin' : HasFDerivAt (fun x : RVec n ↦ ⟪lamR, AR x - bR⟫_ℝ)
      (InnerProductSpace.toDual ℝ (RVec n) (AR.adjoint lamR)) xStar := by
    rw [hlin_eq]
    exact (InnerProductSpace.toDual ℝ (RVec n) (AR.adjoint lamR)).hasFDerivAt.sub_const _
  have hsum' : HasFDerivAt
      (fun x : RVec n ↦ augRealFun f₀ x + (∑ i : Fin m, ν i * augRealFun (g i) x) +
        ⟪lamR, AR x - bR⟫_ℝ)
      (InnerProductSpace.toDual ℝ (RVec n)
        (augRealGrad f₀ qStar + (∑ i : Fin m, ν i • augRealGrad (g i) qStar) +
          AR.adjoint lamR)) xStar := by
    simp only [map_add, map_sum]
    exact (hf'.fun_add (HasFDerivAt.fun_sum fun i _ ↦ hg' i)).fun_add hlin'
  have hfun_eq : augRealFun (fun q ↦ quatLagrangian f₀ g A₁ A₂ A₃ A₄ b q ν lam) =
      fun x : RVec n ↦ augRealFun f₀ x + (∑ i : Fin m, ν i * augRealFun (g i) x) +
        ⟪lamR, AR x - bR⟫_ℝ :=
    augRealFun_quatLagrangian_eq f₀ g A₁ A₂ A₃ A₄ b ν lam
  rw [augRealGrad_def', hfun_eq]
  exact (hasGradientAt_iff_hasFDerivAt.2 hsum').gradient

/-- Karush–Kuhn–Tucker conditions for the constrained quaternion convex problem `(P)`
(`Proposition 4`, `eq:KKT1`–`eq:KKTend`). -/
def IsQuatKKT {n m p : ℕ} (D : Set (QVec n)) (f₀ : QVec n → ℝ) (g : Fin m → QVec n → ℝ)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) (b : Fin p → ℍ)
    (qStar : QVec n) (ν : Fin m → ℝ) (lam : Fin p → ℍ) : Prop :=
  qStar ∈ D ∧
    (∀ i, g i qStar ≤ 0) ∧
    widelyAffineMap A₁ A₂ A₃ A₄ qStar - b = 0 ∧
    (∀ i, 0 ≤ ν i) ∧
    (∀ i, ν i * g i qStar = 0) ∧
    quatConjGrad (fun q ↦ quatLagrangian f₀ g A₁ A₂ A₃ A₄ b q ν lam) qStar = 0

/-- Definitional unfolding of `IsQuatKKT`. -/
theorem isQuatKKT_def {n m p : ℕ} (D : Set (QVec n)) (f₀ : QVec n → ℝ) (g : Fin m → QVec n → ℝ)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) (b : Fin p → ℍ)
    (qStar : QVec n) (ν : Fin m → ℝ) (lam : Fin p → ℍ) :
    IsQuatKKT D f₀ g A₁ A₂ A₃ A₄ b qStar ν lam =
      (qStar ∈ D ∧ (∀ i, g i qStar ≤ 0) ∧
        widelyAffineMap A₁ A₂ A₃ A₄ qStar - b = 0 ∧ (∀ i, 0 ≤ ν i) ∧
        (∀ i, ν i * g i qStar = 0) ∧
        quatConjGrad (fun q ↦ quatLagrangian f₀ g A₁ A₂ A₃ A₄ b q ν lam) qStar = 0) := by
  unfold IsQuatKKT; rfl

@[simp]
theorem isQuatKKT_iff {n m p : ℕ} {D : Set (QVec n)} {f₀ : QVec n → ℝ}
    {g : Fin m → QVec n → ℝ} {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ} {b : Fin p → ℍ}
    {qStar : QVec n} {ν : Fin m → ℝ} {lam : Fin p → ℍ} :
    IsQuatKKT D f₀ g A₁ A₂ A₃ A₄ b qStar ν lam ↔
      qStar ∈ D ∧ (∀ i, g i qStar ≤ 0) ∧
        widelyAffineMap A₁ A₂ A₃ A₄ qStar - b = 0 ∧ (∀ i, 0 ≤ ν i) ∧
        (∀ i, ν i * g i qStar = 0) ∧
        quatConjGrad (fun q ↦ quatLagrangian f₀ g A₁ A₂ A₃ A₄ b q ν lam) qStar = 0 := by
  unfold IsQuatKKT; exact Iff.rfl

theorem IsQuatKKT.mem_domain {n m p : ℕ} {D : Set (QVec n)} {f₀ : QVec n → ℝ}
    {g : Fin m → QVec n → ℝ} {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ} {b : Fin p → ℍ}
    {qStar : QVec n} {ν : Fin m → ℝ} {lam : Fin p → ℍ}
    (h : IsQuatKKT D f₀ g A₁ A₂ A₃ A₄ b qStar ν lam) : qStar ∈ D := h.1

theorem IsQuatKKT.ineq_nonpos {n m p : ℕ} {D : Set (QVec n)} {f₀ : QVec n → ℝ}
    {g : Fin m → QVec n → ℝ} {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ} {b : Fin p → ℍ}
    {qStar : QVec n} {ν : Fin m → ℝ} {lam : Fin p → ℍ}
    (h : IsQuatKKT D f₀ g A₁ A₂ A₃ A₄ b qStar ν lam) (i : Fin m) : g i qStar ≤ 0 := h.2.1 i

theorem IsQuatKKT.eq_con {n m p : ℕ} {D : Set (QVec n)} {f₀ : QVec n → ℝ}
    {g : Fin m → QVec n → ℝ} {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ} {b : Fin p → ℍ}
    {qStar : QVec n} {ν : Fin m → ℝ} {lam : Fin p → ℍ}
    (h : IsQuatKKT D f₀ g A₁ A₂ A₃ A₄ b qStar ν lam) :
    widelyAffineMap A₁ A₂ A₃ A₄ qStar - b = 0 := h.2.2.1

theorem IsQuatKKT.nu_nonneg {n m p : ℕ} {D : Set (QVec n)} {f₀ : QVec n → ℝ}
    {g : Fin m → QVec n → ℝ} {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ} {b : Fin p → ℍ}
    {qStar : QVec n} {ν : Fin m → ℝ} {lam : Fin p → ℍ}
    (h : IsQuatKKT D f₀ g A₁ A₂ A₃ A₄ b qStar ν lam) (i : Fin m) : 0 ≤ ν i := h.2.2.2.1 i

theorem IsQuatKKT.compl_slackness {n m p : ℕ} {D : Set (QVec n)} {f₀ : QVec n → ℝ}
    {g : Fin m → QVec n → ℝ} {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ} {b : Fin p → ℍ}
    {qStar : QVec n} {ν : Fin m → ℝ} {lam : Fin p → ℍ}
    (h : IsQuatKKT D f₀ g A₁ A₂ A₃ A₄ b qStar ν lam) (i : Fin m) :
    ν i * g i qStar = 0 := h.2.2.2.2.1 i

theorem IsQuatKKT.stationarity {n m p : ℕ} {D : Set (QVec n)} {f₀ : QVec n → ℝ}
    {g : Fin m → QVec n → ℝ} {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ} {b : Fin p → ℍ}
    {qStar : QVec n} {ν : Fin m → ℝ} {lam : Fin p → ℍ}
    (h : IsQuatKKT D f₀ g A₁ A₂ A₃ A₄ b qStar ν lam) :
    quatConjGrad (fun q ↦ quatLagrangian f₀ g A₁ A₂ A₃ A₄ b q ν lam) qStar = 0 :=
  h.2.2.2.2.2

theorem IsQuatKKT.feasible {n m p : ℕ} {D : Set (QVec n)} {f₀ : QVec n → ℝ}
    {g : Fin m → QVec n → ℝ} {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ} {b : Fin p → ℍ}
    {qStar : QVec n} {ν : Fin m → ℝ} {lam : Fin p → ℍ}
    (h : IsQuatKKT D f₀ g A₁ A₂ A₃ A₄ b qStar ν lam) :
    IsQuatConvexFeasible D g A₁ A₂ A₃ A₄ b qStar :=
  ⟨h.mem_domain, h.ineq_nonpos, sub_eq_zero.1 h.eq_con⟩

/-- Equivalence between quaternion KKT conditions `IsQuatKKT` for `(P)` and real standard-form
KKT conditions `Optimization.IsStdKKT` for `(P_R)`. -/
theorem isQuatKKT_iff_isStdKKT {n m p : ℕ} {D : Set (QVec n)} {f₀ : QVec n → ℝ}
    {g : Fin m → QVec n → ℝ} {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ} {b : Fin p → ℍ}
    {qStar : QVec n} {ν : Fin m → ℝ} {lam : Fin p → ℍ}
    (hf₀_diff : DifferentiableAt ℝ (augRealFun f₀) (augRealEquiv n qStar))
    (hg_diff : ∀ i, DifferentiableAt ℝ (augRealFun (g i)) (augRealEquiv n qStar)) :
    IsQuatKKT D f₀ g A₁ A₂ A₃ A₄ b qStar ν lam ↔
      Optimization.IsStdKKT ((augRealEquiv n) '' D) (augRealFun f₀) (fun i x ↦ augRealFun (g i) x)
        (realAugLinOfWidely A₁ A₂ A₃ A₄) (augRealEquiv p (WithLp.toLp 2 b))
        (augRealEquiv n qStar) ν (augRealEquiv p (WithLp.toLp 2 lam)) := by
  have hfeas := (isQuatConvexFeasible_tfae D g A₁ A₂ A₃ A₄ b qStar).out 1 3
  have hstat_tfae :=
    stationary_point_tfae (fun q ↦ quatLagrangian f₀ g A₁ A₂ A₃ A₄ b q ν lam) qStar
  have hgrad := augRealGrad_quatLagrangian (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) (A₄ := A₄)
    (b := b) ν lam hf₀_diff hg_diff
  simp_rw [augRealGrad_def'] at hgrad
  rw [isQuatKKT_iff, Optimization.isStdKKT_iff]
  constructor
  · rintro ⟨hqD, hqg, hqA, hν, hcompl, hstat⟩
    obtain ⟨hxD, hxg, hxA⟩ := hfeas.1 ⟨hqD, hqg, sub_eq_zero.1 hqA⟩
    have hgrad0 : augRealGrad (fun q ↦ quatLagrangian f₀ g A₁ A₂ A₃ A₄ b q ν lam) qStar = 0 :=
      (hstat_tfae.out 2 3).1 hstat
    rw [augRealGrad_def', hgrad] at hgrad0
    exact ⟨hxD, hxA, hxg, hν, fun i ↦ by simpa [augRealFun_apply'] using hcompl i, hgrad0⟩
  · rintro ⟨hxD, hxA, hxg, hν, hcompl, hgrad0⟩
    obtain ⟨hqD, hqg, hqA⟩ := hfeas.2 ⟨hxD, hxg, hxA⟩
    have hgrad0' : augRealGrad (fun q ↦ quatLagrangian f₀ g A₁ A₂ A₃ A₄ b q ν lam) qStar = 0 := by
      rw [augRealGrad_def', hgrad]
      exact hgrad0
    exact ⟨hqD, hqg, sub_eq_zero.2 hqA, hν, fun i ↦ by simpa [augRealFun_apply'] using hcompl i,
      (hstat_tfae.out 3 2).1 hgrad0'⟩

/-- **Proposition 4 (KKT primal optimality, `eq:KKT1`–`eq:KKTend`)**: any KKT point `qStar` of
the convex quaternion program `(P)` globally minimizes `f₀` on `quatConvexFeasibleSet`. -/
theorem IsQuatKKT.isMinOn {n m p : ℕ} {D : Set (QVec n)} {f₀ : QVec n → ℝ}
    {g : Fin m → QVec n → ℝ} {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ} {b : Fin p → ℍ}
    {qStar : QVec n} {ν : Fin m → ℝ} {lam : Fin p → ℍ}
    (h : IsQuatKKT D f₀ g A₁ A₂ A₃ A₄ b qStar ν lam)
    (hf₀ : ConvexOn ℝ D f₀) (hg : ∀ i, ConvexOn ℝ D (g i))
    (hf₀_diff : DifferentiableAt ℝ (augRealFun f₀) (augRealEquiv n qStar))
    (hg_diff : ∀ i, DifferentiableAt ℝ (augRealFun (g i)) (augRealEquiv n qStar)) :
    IsMinOn f₀ (quatConvexFeasibleSet D g A₁ A₂ A₃ A₄ b) qStar := by
  have hstd := (isQuatKKT_iff_isStdKKT hf₀_diff hg_diff).1 h
  have hminR := hstd.isMinOn ((convexOn_iff_augRealFun D f₀).1 hf₀)
    (fun i ↦ (convexOn_iff_augRealFun D (g i)).1 (hg i)) hf₀_diff hg_diff
  intro q hq
  have hqR : augRealEquiv n q ∈
      Optimization.stdConvexFeasibleSet ((augRealEquiv n) '' D) (fun i x ↦ augRealFun (g i) x)
        (realAugLinOfWidely A₁ A₂ A₃ A₄) (augRealEquiv p (WithLp.toLp 2 b)) :=
    ((isQuatConvexFeasible_tfae D g A₁ A₂ A₃ A₄ b q).out 1 3).1 hq
  have hle := hminR hqR
  simpa [augRealFun_apply'] using hle

/-- **Proposition 4 (zero duality gap, `eq:KKT1`–`eq:KKTend`)**: at any KKT point
`(qStar, ν, lam)` of `(P)`, the quaternion dual value equals the primal objective value:
`quatDualFun D f₀ g A₁ A₂ A₃ A₄ b ν lam = f₀ qStar`. -/
theorem IsQuatKKT.zero_duality_gap {n m p : ℕ} {D : Set (QVec n)} {f₀ : QVec n → ℝ}
    {g : Fin m → QVec n → ℝ} {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ} {b : Fin p → ℍ}
    {qStar : QVec n} {ν : Fin m → ℝ} {lam : Fin p → ℍ}
    (h : IsQuatKKT D f₀ g A₁ A₂ A₃ A₄ b qStar ν lam)
    (hf₀ : ConvexOn ℝ D f₀) (hg : ∀ i, ConvexOn ℝ D (g i))
    (hf₀_diff : DifferentiableAt ℝ (augRealFun f₀) (augRealEquiv n qStar))
    (hg_diff : ∀ i, DifferentiableAt ℝ (augRealFun (g i)) (augRealEquiv n qStar)) :
    quatDualFun D f₀ g A₁ A₂ A₃ A₄ b ν lam = f₀ qStar := by
  let L : QVec n → ℝ := fun q ↦ quatLagrangian f₀ g A₁ A₂ A₃ A₄ b q ν lam
  have hL_qStar : L qStar = f₀ qStar := by
    have hsum : (∑ i : Fin m, ν i * g i qStar) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ h.compl_slackness i
    have heq :
        (∑ j : Fin p, star (lam j) * (widelyAffineMap A₁ A₂ A₃ A₄ qStar j - b j)).re = 0 := by
      have hsub : ∀ j : Fin p, widelyAffineMap A₁ A₂ A₃ A₄ qStar j - b j = 0 := fun j ↦
        congrFun h.eq_con j
      simp [hsub]
    simp [L, quatLagrangian_def, hsum, heq]
  have hL_conv : ConvexOn ℝ ((augRealEquiv n) '' D) (augRealFun L) := by
    rw [augRealFun_quatLagrangian_eq]
    have hf₀R := (convexOn_iff_augRealFun D f₀).1 hf₀
    have hgR : ConvexOn ℝ ((augRealEquiv n) '' D)
        (fun x ↦ ∑ i : Fin m, ν i * augRealFun (g i) x) := by
      suffices ∀ s : Finset (Fin m),
          ConvexOn ℝ ((augRealEquiv n) '' D) (fun x ↦ ∑ i ∈ s, ν i * augRealFun (g i) x) from
        this Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using convexOn_const (0 : ℝ) hf₀R.1
      | @insert a s ha ih =>
        have hterm : ConvexOn ℝ ((augRealEquiv n) '' D) (fun x ↦ ν a * augRealFun (g a) x) :=
          ((convexOn_iff_augRealFun D (g a)).1 (hg a)).smul (h.nu_nonneg a)
        convert hterm.add ih using 1
        ext x : 1
        simp [Finset.sum_insert ha]
    let AR := realAugLinOfWidely A₁ A₂ A₃ A₄
    let bR := augRealEquiv p (WithLp.toLp 2 b)
    let lamR := augRealEquiv p (WithLp.toLp 2 lam)
    have haffR : ConvexOn ℝ ((augRealEquiv n) '' D) (fun x : RVec n ↦ ⟪lamR, AR x - bR⟫_ℝ) := by
      have hlin : (fun x : RVec n ↦ ⟪lamR, AR x - bR⟫_ℝ) =
          fun x : RVec n ↦
            (InnerProductSpace.toDual ℝ (RVec n) (AR.adjoint lamR)) x - ⟪lamR, bR⟫_ℝ := by
        ext x : 1
        rw [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left,
          inner_sub_right]
      rw [hlin]
      exact ((InnerProductSpace.toDual ℝ (RVec n) (AR.adjoint lamR)).toLinearMap.convexOn
        hf₀R.1).sub (concaveOn_const _ hf₀R.1)
    exact (hf₀R.add hgR).add haffR
  have hL_diff : DifferentiableAt ℝ (augRealFun L) (augRealEquiv n qStar) := by
    rw [augRealFun_quatLagrangian_eq]
    let AR := realAugLinOfWidely A₁ A₂ A₃ A₄
    let bR := augRealEquiv p (WithLp.toLp 2 b)
    let lamR := augRealEquiv p (WithLp.toLp 2 lam)
    have hsum_diff : DifferentiableAt ℝ (fun x ↦ ∑ i : Fin m, ν i * augRealFun (g i) x)
        (augRealEquiv n qStar) :=
      DifferentiableAt.fun_sum fun i _ ↦ (hg_diff i).const_mul (ν i)
    have hlin_eq : (fun x : RVec n ↦ ⟪lamR, AR x - bR⟫_ℝ) =
        fun x : RVec n ↦
          (InnerProductSpace.toDual ℝ (RVec n) (AR.adjoint lamR)) x - ⟪lamR, bR⟫_ℝ := by
      ext x : 1
      rw [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left,
        inner_sub_right]
    have hlin_diff : DifferentiableAt ℝ (fun x : RVec n ↦ ⟪lamR, AR x - bR⟫_ℝ)
        (augRealEquiv n qStar) := by
      rw [hlin_eq]
      exact (InnerProductSpace.toDual ℝ (RVec n) (AR.adjoint lamR)).differentiableAt.sub_const _
    exact (hf₀_diff.add hsum_diff).add hlin_diff
  have hL_grad0 : augRealGrad L qStar = 0 :=
    ((stationary_point_tfae L qStar).out 2 3).1 h.stationarity
  have hL_min : ∀ q ∈ D, L qStar ≤ L q := by
    intro q hq
    have hsub := Optimization.inner_gradient_sub_le_of_convexOn hL_conv
      ⟨qStar, h.mem_domain, rfl⟩ ⟨q, hq, rfl⟩ hL_diff
    rw [← augRealGrad_def', hL_grad0, inner_zero_left] at hsub
    have hq_eq : augRealFun L (augRealEquiv n q) = L q := by simp
    have hqStar_eq : augRealFun L (augRealEquiv n qStar) = L qStar := by simp
    linarith
  have hbdd : BddBelow (L '' D) := ⟨L qStar, by rintro _ ⟨q, hq, rfl⟩; exact hL_min q hq⟩
  have hweak := quatDualFun_le_of_isQuatConvexFeasible lam h.feasible h.nu_nonneg hbdd
  have hstrong : L qStar ≤ quatDualFun D f₀ g A₁ A₂ A₃ A₄ b ν lam := by
    refine le_csInf ⟨L qStar, qStar, h.mem_domain, rfl⟩ ?_
    rintro _ ⟨q, hq, rfl⟩
    exact hL_min q hq
  linarith

/-- **Proposition 4 (KKT dual optimality, `Section IV-D`)**: at any KKT point `(qStar, ν, lam)`
of `(P)`, `(ν, lam)` maximizes the quaternion dual function `quatDualFun` over all dual-feasible
multipliers `(ν', lam')` with `0 ≤ ν' i` and bounded-below Lagrangian on `D`. -/
theorem IsQuatKKT.dual_optimal {n m p : ℕ} {D : Set (QVec n)} {f₀ : QVec n → ℝ}
    {g : Fin m → QVec n → ℝ} {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ} {b : Fin p → ℍ}
    {qStar : QVec n} {ν : Fin m → ℝ} {lam : Fin p → ℍ}
    (h : IsQuatKKT D f₀ g A₁ A₂ A₃ A₄ b qStar ν lam)
    (hf₀ : ConvexOn ℝ D f₀) (hg : ∀ i, ConvexOn ℝ D (g i))
    (hf₀_diff : DifferentiableAt ℝ (augRealFun f₀) (augRealEquiv n qStar))
    (hg_diff : ∀ i, DifferentiableAt ℝ (augRealFun (g i)) (augRealEquiv n qStar))
    {ν' : Fin m → ℝ} (hν' : ∀ i, 0 ≤ ν' i) (lam' : Fin p → ℍ)
    (hbdd : BddBelow ((fun q' ↦ quatLagrangian f₀ g A₁ A₂ A₃ A₄ b q' ν' lam') '' D)) :
    quatDualFun D f₀ g A₁ A₂ A₃ A₄ b ν' lam' ≤ quatDualFun D f₀ g A₁ A₂ A₃ A₄ b ν lam :=
  (quatDualFun_le_of_isQuatConvexFeasible lam' h.feasible hν' hbdd).trans_eq
    (h.zero_duality_gap hf₀ hg hf₀_diff hg_diff).symm

/-- **Proposition 4 (Slater KKT necessity, `Section IV-D`)**: on `D = Set.univ`, if `f₀` and
each `g i` are convex and real-differentiable at `qStar`, Slater's strict feasibility condition
holds, and `qStar` is a global minimizer on `quatConvexFeasibleSet`, then there exist KKT
multipliers `(ν, lam)` satisfying `IsQuatKKT`. -/
theorem exists_isQuatKKT_univ_of_isMinOn_of_hasSlater {n m p : ℕ} {f₀ : QVec n → ℝ}
    {g : Fin m → QVec n → ℝ} {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ} {b : Fin p → ℍ}
    {qStar : QVec n}
    (hf₀ : ConvexOn ℝ Set.univ f₀) (hg : ∀ i, ConvexOn ℝ Set.univ (g i))
    (hf₀_diff : DifferentiableAt ℝ (augRealFun f₀) (augRealEquiv n qStar))
    (hg_diff : ∀ i, DifferentiableAt ℝ (augRealFun (g i)) (augRealEquiv n qStar))
    (hSlater : ∃ q₀ : QVec n, (∀ i, g i q₀ < 0) ∧ widelyAffineMap A₁ A₂ A₃ A₄ q₀ = b)
    (hqStar : IsQuatConvexFeasible Set.univ g A₁ A₂ A₃ A₄ b qStar)
    (hmin : IsMinOn f₀ (quatConvexFeasibleSet Set.univ g A₁ A₂ A₃ A₄ b) qStar) :
    ∃ (ν : Fin m → ℝ) (lam : Fin p → ℍ), IsQuatKKT Set.univ f₀ g A₁ A₂ A₃ A₄ b qStar ν lam := by
  have huniv : (augRealEquiv n) '' (Set.univ : Set (QVec n)) = Set.univ :=
    Set.image_univ.trans (augRealEquiv n).surjective.range_eq
  have hf₀R : ConvexOn ℝ Set.univ (augRealFun f₀) := by
    simpa [huniv] using (convexOn_iff_augRealFun Set.univ f₀).1 hf₀
  have hgR : ∀ i, ConvexOn ℝ Set.univ (augRealFun (g i)) := fun i ↦ by
    simpa [huniv] using (convexOn_iff_augRealFun Set.univ (g i)).1 (hg i)
  have hSlaterR : Optimization.HasStdSlater Set.univ (fun i x ↦ augRealFun (g i) x)
      (realAugLinOfWidely A₁ A₂ A₃ A₄) (augRealEquiv p (WithLp.toLp 2 b)) := by
    obtain ⟨q₀, hq₀g, hq₀A⟩ := hSlater
    refine ⟨augRealEquiv n q₀, trivial, fun i ↦ ?_, sub_eq_zero.2 ?_⟩
    · simpa [augRealFun_apply'] using hq₀g i
    · exact ((widelyAffine_constraint_tfae A₁ A₂ A₃ A₄ b q₀).out 1 3).1 hq₀A
  have hfeas_iff : ∀ q : QVec n,
      IsQuatConvexFeasible Set.univ g A₁ A₂ A₃ A₄ b q ↔
        Optimization.IsStdConvexFeasible Set.univ (fun i x ↦ augRealFun (g i) x)
          (realAugLinOfWidely A₁ A₂ A₃ A₄) (augRealEquiv p (WithLp.toLp 2 b))
          (augRealEquiv n q) := by
    intro q
    have h := (isQuatConvexFeasible_tfae Set.univ g A₁ A₂ A₃ A₄ b q).out 1 3
    simpa [huniv] using h
  have hminR : IsMinOn (augRealFun f₀)
      (Optimization.stdConvexFeasibleSet Set.univ (fun i x ↦ augRealFun (g i) x)
        (realAugLinOfWidely A₁ A₂ A₃ A₄) (augRealEquiv p (WithLp.toLp 2 b)))
      (augRealEquiv n qStar) := by
    intro y hy
    have hq_feas : (augRealEquiv n).symm y ∈ quatConvexFeasibleSet Set.univ g A₁ A₂ A₃ A₄ b := by
      rw [mem_quatConvexFeasibleSet_iff, hfeas_iff, LinearIsometryEquiv.apply_symm_apply]
      exact hy
    simpa [augRealFun_apply'] using hmin hq_feas
  obtain ⟨ν, lamR, hstd⟩ := Optimization.exists_isStdKKT_univ_of_isMinOn_of_hasStdSlater
    hf₀R hgR hf₀_diff hg_diff hSlaterR ((hfeas_iff qStar).1 hqStar) hminR
  let lam : Fin p → ℍ := ((augRealEquiv p).symm lamR).ofLp
  have hlamR : augRealEquiv p (WithLp.toLp 2 lam) = lamR := by
    have hvec : WithLp.toLp 2 lam = (augRealEquiv p).symm lamR := by
      ext j : 1; rfl
    rw [hvec, LinearIsometryEquiv.apply_symm_apply]
  refine ⟨ν, lam, (isQuatKKT_iff_isStdKKT hf₀_diff hg_diff).2 ?_⟩
  simpa only [huniv, hlamR] using hstd

private lemma augRealEquiv_symm_adjoint_realAugLin {p n : ℕ}
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) (lam : Fin p → ℍ) :
    (augRealEquiv n).symm
        ((realAugLinOfWidely A₁ A₂ A₃ A₄).adjoint (augRealEquiv p (WithLp.toLp 2 lam))) =
      WithLp.toLp 2 (fun j : Fin n ↦
        ((A₁ᴴ *ᵥ lam) j + quatInvolI ((A₂ᴴ *ᵥ lam) j) +
          quatInvolJ ((A₃ᴴ *ᵥ lam) j) + quatInvolK ((A₄ᴴ *ᵥ lam) j))) := by
  let lamVec : QVec p := WithLp.toLp 2 lam
  let xR : RVec n := (realAugLinOfWidely A₁ A₂ A₃ A₄).adjoint (augRealEquiv p lamVec)
  have hxR_apply : ∀ idx : Fin 4 × Fin n,
      xR idx = ∑ c : Fin 4 × Fin p,
        realAugMatOfWidely A₁ A₂ A₃ A₄ c idx * augRealEquiv p lamVec c := by
    intro idx
    let eIdx : RVec n := WithLp.toLp 2 (Pi.single idx (1 : ℝ))
    have hinner1 : ⟪eIdx, xR⟫_ℝ = xR idx := by
      simp [eIdx, PiLp.inner_apply]
    have hinner2 : ⟪eIdx, xR⟫_ℝ =
        ∑ c : Fin 4 × Fin p,
          realAugMatOfWidely A₁ A₂ A₃ A₄ c idx * augRealEquiv p lamVec c := by
      change ⟪eIdx, (realAugLinOfWidely A₁ A₂ A₃ A₄).adjoint (augRealEquiv p lamVec)⟫_ℝ = _
      rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [realAugLinOfWidely_apply, Matrix.mulVec, dotProduct]
      have hsum_idx :
          (∑ b : Fin 4 × Fin n, realAugMatOfWidely A₁ A₂ A₃ A₄ c b * eIdx.ofLp b) =
            realAugMatOfWidely A₁ A₂ A₃ A₄ c idx := by
        rw [Finset.sum_eq_single idx]
        · simp [eIdx]
        · intro b _ hb
          simp [eIdx, hb]
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
      rw [hsum_idx]
      exact mul_comm _ _
    exact hinner1.symm.trans hinner2
  have hcoe : (fun idx : Fin 4 × Fin n ↦ (xR idx : ℍ)) =
      ((realAugMatOfWidely A₁ A₂ A₃ A₄).map (algebraMap ℝ ℍ))ᴴ *ᵥ
        fun c ↦ (augRealEquiv p lamVec c : ℍ) := by
    ext idx : 1
    rw [hxR_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.map_apply]
    change (algebraMap ℝ ℍ)
      (∑ c, realAugMatOfWidely A₁ A₂ A₃ A₄ c idx * augRealEquiv p lamVec c) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [map_mul]
    have hstar : star ((algebraMap ℝ ℍ) (realAugMatOfWidely A₁ A₂ A₃ A₄ c idx)) =
        (algebraMap ℝ ℍ) (realAugMatOfWidely A₁ A₂ A₃ A₄ c idx) :=
      Quaternion.star_coe _
    rw [hstar]
    rfl
  have hmul_central : ∀ {a b c : Type} [Fintype b] (s : ℝ)
      (M : Matrix a b ℍ) (N : Matrix b c ℍ),
      M * ((s : ℍ) • N) = (s : ℍ) • (M * N) := by
    intro a b c _ s M N
    ext i j : 1
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, ← Quaternion.coe_commutes s, mul_assoc]
  have hsmul_mv : ∀ {a b : Type} [Fintype b] (s : ℝ) (M : Matrix a b ℍ) (v : b → ℍ),
      M *ᵥ ((s : ℍ) • v) = (s : ℍ) • (M *ᵥ v) := by
    intro a b _ s M v
    ext i : 1
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, ← Quaternion.coe_commutes s, mul_assoc]
  have hsmul_mv_left : ∀ {a b : Type} [Fintype b] (s : ℝ) (M : Matrix a b ℍ) (v : b → ℍ),
      ((s : ℍ) • M) *ᵥ v = (s : ℍ) • (M *ᵥ v) := by
    intro a b _ s M v
    ext i : 1
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc]
  have hJ : augJ n *ᵥ (fun idx ↦ (xR idx : ℍ)) =
      (quatAugMatOfWidely A₁ A₂ A₃ A₄)ᴴ *ᵥ augQuat p lamVec := by
    rw [hcoe, realAugMatOfWidely_map_coe, augReal_eq_augJ_conjTranspose_mul lamVec]
    have hct :
        (((1 / 4 : ℝ) : ℍ) • ((augJ p)ᴴ * quatAugMatOfWidely A₁ A₂ A₃ A₄ * augJ n))ᴴ =
          ((1 / 4 : ℝ) : ℍ) • ((augJ n)ᴴ * (quatAugMatOfWidely A₁ A₂ A₃ A₄)ᴴ * augJ p) := by
      ext r c : 1
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
        star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
      rw [Quaternion.star_coe, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Quaternion.coe_commutes (1 / 4 : ℝ)]
      simp only [mul_assoc]
    rw [hct, hsmul_mv (1 / 4 : ℝ), hsmul_mv_left (1 / 4 : ℝ), hsmul_mv (1 / 4 : ℝ),
      hsmul_mv (1 / 4 : ℝ), smul_smul]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have h4coe : (4 : ℍ) = ((4 : ℝ) : ℍ) := rfl
    rw [← Matrix.mul_assoc (augJ n) (augJ n)ᴴ, augJ_mul_augJ_conjTranspose n, h4coe,
      Matrix.smul_mul, Matrix.one_mul,
      augJ_mul_augJ_conjTranspose p, h4coe, hmul_central (4 : ℝ), Matrix.mul_one,
      smul_smul, ← Quaternion.coe_mul, ← Quaternion.coe_mul,
      hsmul_mv_left, smul_smul, ← Quaternion.coe_mul]
    have h4 : ((1 / 4 : ℝ) * (1 / 4 : ℝ)) * ((4 : ℝ) * (4 : ℝ)) = 1 := by norm_num
    rw [h4, Quaternion.coe_one, one_smul]
  have haug : augQuat n ((augRealEquiv n).symm xR) =
      (quatAugMatOfWidely A₁ A₂ A₃ A₄)ᴴ *ᵥ augQuat p lamVec := by
    rw [augQuat_eq_augJ_mul_augReal, LinearIsometryEquiv.apply_symm_apply, hJ]
  refine ext_inner_right ℝ fun q ↦ ?_
  have h1 : ⟪(augRealEquiv n).symm xR, q⟫_ℝ =
      augQuatInner (augQuat p lamVec)
        (augQuat p (WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ q))) := by
    have hcons1 := (conservation_inner_product ((augRealEquiv n).symm xR) q).1.trans
      (conservation_inner_product ((augRealEquiv n).symm xR) q).2
    rw [hcons1, haug, augQuatInner_def, augQuatInner_def, ← quatAugMatOfWidely_mulVec_augQuat]
    congr 1
    let M := quatAugMatOfWidely A₁ A₂ A₃ A₄
    change (∑ d : Fin 4 × Fin n, star ((Mᴴ *ᵥ augQuat p lamVec) d) * augQuat n q d).re =
      (∑ c : Fin 4 × Fin p, star (augQuat p lamVec c) * (M *ᵥ augQuat n q) c).re
    have hre1 :
        (∑ d : Fin 4 × Fin n, star ((Mᴴ *ᵥ augQuat p lamVec) d) * augQuat n q d).re =
          ∑ d : Fin 4 × Fin n, (star ((Mᴴ *ᵥ augQuat p lamVec) d) * augQuat n q d).re :=
      map_sum (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)) _ _
    have hre2 :
        (∑ c : Fin 4 × Fin p, star (augQuat p lamVec c) * (M *ᵥ augQuat n q) c).re =
          ∑ c : Fin 4 × Fin p, (star (augQuat p lamVec c) * (M *ᵥ augQuat n q) c).re :=
      map_sum (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)) _ _
    rw [hre1, hre2]
    have hterm1 : ∀ d : Fin 4 × Fin n,
        (star ((Mᴴ *ᵥ augQuat p lamVec) d) * augQuat n q d).re =
          ∑ c : Fin 4 × Fin p,
            (star (augQuat p lamVec c) * M c d * augQuat n q d).re := by
      intro d
      change (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1))
        (star (∑ c : Fin 4 × Fin p, star (M c d) * augQuat p lamVec c) * augQuat n q d) = _
      rw [star_sum, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [star_mul, star_star]
      rfl
    have hterm2 : ∀ c : Fin 4 × Fin p,
        (star (augQuat p lamVec c) * (M *ᵥ augQuat n q) c).re =
          ∑ d : Fin 4 × Fin n,
            (star (augQuat p lamVec c) * M c d * augQuat n q d).re := by
      intro c
      change (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1))
        (star (augQuat p lamVec c) * ∑ d : Fin 4 × Fin n, M c d * augQuat n q d) = _
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← mul_assoc]
      rfl
    simp_rw [hterm1, hterm2]
    exact Finset.sum_comm
  have h2 :
      augQuatInner (augQuat p lamVec)
        (augQuat p (WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ q))) =
      ⟪WithLp.toLp 2 (fun j : Fin n ↦
          ((A₁ᴴ *ᵥ lam) j + quatInvolI ((A₂ᴴ *ᵥ lam) j) +
            quatInvolJ ((A₃ᴴ *ᵥ lam) j) + quatInvolK ((A₄ᴴ *ᵥ lam) j))), q⟫_ℝ := by
    have hcons2 := (conservation_inner_product lamVec
      (WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ q))).1.trans
      (conservation_inner_product lamVec
        (WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ q))).2
    rw [← hcons2, inner_quatVec_eq_re_sum, inner_quatVec_eq_re_sum]
    have hreL :
        (∑ i : Fin p,
          star (lamVec i) * (WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ q)) i).re =
        ∑ i : Fin p, ∑ j : Fin n,
          ((star (lam i) * A₁ i j * q j).re +
            (star (lam i) * A₂ i j * quatInvolI (q j)).re +
            (star (lam i) * A₃ i j * quatInvolJ (q j)).re +
            (star (lam i) * A₄ i j * quatInvolK (q j)).re) := by
      change (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1))
        (∑ i : Fin p, star (lam i) * widelyAffineMap A₁ A₂ A₃ A₄ q i) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [widelyAffineMap_apply, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [mul_add, ← mul_assoc, QuaternionAlgebra.reₗ_apply, QuaternionAlgebra.re_add]
    have hreI : ∀ x y : ℍ, (quatInvolI x * y).re = (x * quatInvolI y).re := fun x y ↦ by
      simp [quatInvolI_apply]
    have hreJ : ∀ x y : ℍ, (quatInvolJ x * y).re = (x * quatInvolJ y).re := fun x y ↦ by
      simp [quatInvolJ_apply]
    have hreK : ∀ x y : ℍ, (quatInvolK x * y).re = (x * quatInvolK y).re := fun x y ↦ by
      simp [quatInvolK_apply]
    have hsumI_fn : ∀ (s : Finset (Fin p)) (f : Fin p → ℍ),
        quatInvolI (∑ i ∈ s, f i) = ∑ i ∈ s, quatInvolI (f i) := by
      classical
      intro s f
      induction s using Finset.induction_on with
      | empty => ext <;> simp [quatInvolI_apply]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, quatInvolI_add, ih, Finset.sum_insert ha]
    have hsumJ_fn : ∀ (s : Finset (Fin p)) (f : Fin p → ℍ),
        quatInvolJ (∑ i ∈ s, f i) = ∑ i ∈ s, quatInvolJ (f i) := by
      classical
      intro s f
      induction s using Finset.induction_on with
      | empty => ext <;> simp [quatInvolJ_apply]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, quatInvolJ_add, ih, Finset.sum_insert ha]
    have hsumK_fn : ∀ (s : Finset (Fin p)) (f : Fin p → ℍ),
        quatInvolK (∑ i ∈ s, f i) = ∑ i ∈ s, quatInvolK (f i) := by
      classical
      intro s f
      induction s using Finset.induction_on with
      | empty => ext <;> simp [quatInvolK_apply]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, quatInvolK_add, ih, Finset.sum_insert ha]
    have hreR :
        (∑ j : Fin n,
          star ((WithLp.toLp 2 (fun j : Fin n ↦
            ((A₁ᴴ *ᵥ lam) j + quatInvolI ((A₂ᴴ *ᵥ lam) j) +
              quatInvolJ ((A₃ᴴ *ᵥ lam) j) + quatInvolK ((A₄ᴴ *ᵥ lam) j)))) j) * q j).re =
        ∑ j : Fin n, ∑ i : Fin p,
          ((star (lam i) * A₁ i j * q j).re +
            (star (lam i) * A₂ i j * quatInvolI (q j)).re +
            (star (lam i) * A₃ i j * quatInvolJ (q j)).re +
            (star (lam i) * A₄ i j * quatInvolK (q j)).re) := by
      change (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1))
        (∑ j : Fin n,
          star ((A₁ᴴ *ᵥ lam) j + quatInvolI ((A₂ᴴ *ᵥ lam) j) +
            quatInvolJ ((A₃ᴴ *ᵥ lam) j) + quatInvolK ((A₄ᴴ *ᵥ lam) j)) * q j) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hterm :
          star ((A₁ᴴ *ᵥ lam) j + quatInvolI ((A₂ᴴ *ᵥ lam) j) +
            quatInvolJ ((A₃ᴴ *ᵥ lam) j) + quatInvolK ((A₄ᴴ *ᵥ lam) j)) * q j =
          ∑ i : Fin p,
            (star (lam i) * A₁ i j * q j +
              quatInvolI (star (lam i) * A₂ i j) * q j +
              quatInvolJ (star (lam i) * A₃ i j) * q j +
              quatInvolK (star (lam i) * A₄ i j) * q j) := by
        simp only [star_add, ← quatInvolI_star, ← quatInvolJ_star, ← quatInvolK_star,
          Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul, star_star,
          add_mul, Finset.sum_mul]
        rw [hsumI_fn, hsumJ_fn, hsumK_fn]
        simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
      rw [hterm, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [QuaternionAlgebra.reₗ_apply, QuaternionAlgebra.re_add]
      congr 1
      · congr 1
        · congr 1
          exact hreI _ _
        · exact hreJ _ _
      · exact hreK _ _
    rw [hreL, hreR, Finset.sum_comm]
  exact h1.trans h2

/-- **Proposition 5 (`prop:StationaryLagrangian`, `eq:StationaryLagrangianH`)**: Explicit formula
for the conjugated quaternion gradient of the Lagrangian `L(q, ν, λ)` with respect to `q`. -/
theorem quatConjGrad_quatLagrangian {n m p : ℕ} {f₀ : QVec n → ℝ}
    {g : Fin m → QVec n → ℝ} (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) (b : Fin p → ℍ)
    (qStar : QVec n) (ν : Fin m → ℝ) (lam : Fin p → ℍ)
    (hf₀_diff : DifferentiableAt ℝ (augRealFun f₀) (augRealEquiv n qStar))
    (hg_diff : ∀ i, DifferentiableAt ℝ (augRealFun (g i)) (augRealEquiv n qStar)) :
    quatConjGrad (fun q ↦ quatLagrangian f₀ g A₁ A₂ A₃ A₄ b q ν lam) qStar =
      quatConjGrad f₀ qStar + (∑ i : Fin m, ν i • quatConjGrad (g i) qStar) +
        ((1 / 4 : ℝ) : ℍ) • WithLp.toLp 2 (fun j : Fin n ↦
          ((A₁ᴴ *ᵥ lam) j + quatInvolI ((A₂ᴴ *ᵥ lam) j) +
            quatInvolJ ((A₃ᴴ *ᵥ lam) j) + quatInvolK ((A₄ᴴ *ᵥ lam) j))) := by
  rw [quatConjGrad_eq_quarter_augRealEquiv_symm,
    augRealGrad_quatLagrangian (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) (A₄ := A₄) (b := b)
      ν lam hf₀_diff hg_diff,
    map_add, map_add, map_sum, smul_add, smul_add, Finset.smul_sum]
  congr 1
  · congr 1
    · exact (quatConjGrad_eq_quarter_augRealEquiv_symm f₀ qStar).symm
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_comm, ← quatConjGrad_eq_quarter_augRealEquiv_symm]
  · rw [augRealEquiv_symm_adjoint_realAugLin]
    ext j : 1
    simp [Algebra.smul_def, smul_eq_mul]

/-- **Proposition 5 (Explicit KKT stationarity, `eq:StationaryLagrangianH`)**: Under real
differentiability of `f₀` and `g i` at `qStar`, the KKT stationarity condition
`∇_{q*} L(qStar, ν, λ) = 0` holds iff `eq:StationaryLagrangianH` holds. -/
theorem quatLagrangian_stationarity_iff {n m p : ℕ} {f₀ : QVec n → ℝ}
    {g : Fin m → QVec n → ℝ} {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ} {b : Fin p → ℍ}
    {qStar : QVec n} {ν : Fin m → ℝ} {lam : Fin p → ℍ}
    (hf₀_diff : DifferentiableAt ℝ (augRealFun f₀) (augRealEquiv n qStar))
    (hg_diff : ∀ i, DifferentiableAt ℝ (augRealFun (g i)) (augRealEquiv n qStar)) :
    quatConjGrad (fun q ↦ quatLagrangian f₀ g A₁ A₂ A₃ A₄ b q ν lam) qStar = 0 ↔
      quatConjGrad f₀ qStar + (∑ i : Fin m, ν i • quatConjGrad (g i) qStar) +
        ((1 / 4 : ℝ) : ℍ) • WithLp.toLp 2 (fun j : Fin n ↦
          ((A₁ᴴ *ᵥ lam) j + quatInvolI ((A₂ᴴ *ᵥ lam) j) +
            quatInvolJ ((A₃ᴴ *ᵥ lam) j) + quatInvolK ((A₄ᴴ *ᵥ lam) j))) = 0 := by
  rw [quatConjGrad_quatLagrangian A₁ A₂ A₃ A₄ b qStar ν lam hf₀_diff hg_diff]

/-- Any KKT point `(qStar, ν, lam)` satisfies the explicit stationarity equation
`eq:StationaryLagrangianH`. -/
theorem IsQuatKKT.explicit_stationarity {n m p : ℕ} {D : Set (QVec n)} {f₀ : QVec n → ℝ}
    {g : Fin m → QVec n → ℝ} {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ} {b : Fin p → ℍ}
    {qStar : QVec n} {ν : Fin m → ℝ} {lam : Fin p → ℍ}
    (h : IsQuatKKT D f₀ g A₁ A₂ A₃ A₄ b qStar ν lam)
    (hf₀_diff : DifferentiableAt ℝ (augRealFun f₀) (augRealEquiv n qStar))
    (hg_diff : ∀ i, DifferentiableAt ℝ (augRealFun (g i)) (augRealEquiv n qStar)) :
    quatConjGrad f₀ qStar + (∑ i : Fin m, ν i • quatConjGrad (g i) qStar) +
      ((1 / 4 : ℝ) : ℍ) • WithLp.toLp 2 (fun j : Fin n ↦
        ((A₁ᴴ *ᵥ lam) j + quatInvolI ((A₂ᴴ *ᵥ lam) j) +
          quatInvolJ ((A₃ᴴ *ᵥ lam) j) + quatInvolK ((A₄ᴴ *ᵥ lam) j))) = 0 :=
  (quatLagrangian_stationarity_iff hf₀_diff hg_diff).1 h.stationarity

end

end Papers.arxiv_2102_02763
