module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shingyu Leung, Wai Ming Chau, Young Kyu
   Lee, "SLERP-TVDRK (STVDRK) Methods for Ordinary Differential Equations on Spheres",
   arXiv:2410.10420, https://arxiv.org/abs/2410.10420, DOI:
   https://doi.org/10.1007/s10915-024-02702-2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2410_10420.SphereExpAndSlerp

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# `p`-Harmonic Flows on the Unit Sphere

Formalization of the `p`-harmonic flow identities, double-cross-product sign erratum, discrete
`p`-energy dissipation, and discontinuous initial curves from Section 4.4 of Leung, Chau, and
Lee (using only standard Lean axioms):

* Vector triple product identities for unit vectors on `S²`.
* Smooth 1D and multi-dimensional derivations of `⟪m, Δ_p m⟫ = -‖∇m‖^p` and
  `Δ_p m + ‖∇m‖^p m = -m × (m × Δ_p m)` for unit-sphere maps.
* Explicit sign-erratum disproof showing `m × (m × Δ_2 m) ≠ Δ_2 m + ‖m'‖^2 m` along a
  non-geodesic latitude circle on `S²`.
* Exact discrete `p`-energy (`p ≥ 2`) variational identity on a periodic finite-difference ring,
  establishing dissipation `dE_p/dt ≤ 0` for the repaired flow vs ascent `dE_p/dt ≥ 0` for the
  paper's unsigned flow.
* Discontinuous initial curves on `x = ±1` projected to `S²` and proof of discontinuity at `s = 0`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2410_10420`:

* `cross_cross_unit`, `neg_cross_cross_unit`, `inner_self_cross_cross`,
  `inner_self_neg_cross_cross`: unit-sphere double cross product identities.
* `pHarmonicRhs`, `pHarmonicDoubleCrossRepaired`, `pHarmonicDoubleCrossPaper`,
  `pHarmonicRhs_eq_neg_cross_cross`, `inner_self_pLaplacian_oneD`,
  `inner_self_pLaplacian_multiD`, `pHarmonicFlow_doubleCross_sign_erratum`: `p`-harmonic flow
  identities and sign-erratum disproof.
* `fwdDiff`, `discretePEnergy`, `discretePLap`, `hasDerivAt_discretePEnergy`,
  `hasDerivAt_discretePEnergy_repaired`, `hasDerivAt_discretePEnergy_paper`: discrete `p`-energy
  dissipation vs energy growth.
* `pHarmonicInitCurvePos`, `pHarmonicInitCurveNeg`, `pHarmonicInitCurve`,
  `not_continuousAt_pHarmonicInitCurve_zero`: discontinuous initial curves on `S²`.

## Source correspondence

* `leuchalee24_NoFormat.tex`:
  - Section 4.4: `p`-harmonic flows,
    double-cross-product reformulation, finite-difference discretization, and discontinuous initial
    curves.

## Formalization Notes

* Section 4.4 (`leuchalee24_NoFormat.tex`, line 988): the double-cross-product rewrite of the
  `p`-harmonic flow is missing a minus sign (`m × (m × Δ_p m) = -(Δ_p m + ‖∇m‖^p m)`); proved via
  `pHarmonicFlow_doubleCross_sign_erratum` and discrete energy monotonicity
  (`hasDerivAt_discretePEnergy_repaired` vs `hasDerivAt_discretePEnergy_paper`).
-/

public section

namespace Papers.arxiv_2410_10420

open scoped RealInnerProductSpace
open Metric

private lemma e3_norm_sq (a b c : ℝ) :
    ‖(WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma e3_norm_eq_one_of_sq (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    ‖(WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [e3_norm_sq, h]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))]

private lemma e3_inner_eq (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    ⟪(WithLp.toLp 2 ![a₁, b₁, c₁] : EuclideanSpace ℝ (Fin 3)),
      WithLp.toLp 2 ![a₂, b₂, c₂]⟫ = a₁ * a₂ + b₁ * b₂ + c₁ * c₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma hasDerivAt_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ → E} {v : E} {t : ℝ} (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun τ ↦ ‖γ τ‖ ^ 2) (2 * ⟪γ t, v⟫) t := by
  have h := (hγ.inner ℝ hγ).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ (real_inner_self_eq_norm_sq (γ τ)).symm)
  convert h using 1
  rw [real_inner_comm (γ t) v]
  ring

private lemma inner_eq_zero_of_norm_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {γ : ℝ → E} {v : E} {t : ℝ}
    (hnorm : ∀ τ : ℝ, ‖γ τ‖ = 1) (hγ : HasDerivAt γ v t) : ⟪γ t, v⟫ = 0 := by
  have h1 : HasDerivAt (fun τ ↦ ‖γ τ‖ ^ 2) (2 * ⟪γ t, v⟫) t := hasDerivAt_norm_sq hγ
  have h2 : HasDerivAt (fun τ ↦ ‖γ τ‖ ^ 2) 0 t :=
    (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ by dsimp; rw [hnorm τ, one_pow])
  linarith [h1.unique h2]

/-! ### Section 4.4: `p`-Harmonic Flows -/

section PHarmonicFlows

/-- Vector triple product identity for unit vectors on `S²`:
`m × (m × w) = ⟪m, w⟫ • m - w`. -/
theorem cross_cross_unit {m : EuclideanSpace ℝ (Fin 3)} (hm : ‖m‖ = 1)
    (w : EuclideanSpace ℝ (Fin 3)) :
    m.cross (m.cross w) = ⟪m, w⟫ • m - w := by
  rw [EuclideanSpace.cross_cross_right, real_inner_self_eq_norm_sq, hm, one_pow, one_smul]

/-- Negated double cross product on `S²` is the tangent-plane projection
`-(m × (m × w)) = w - ⟪m, w⟫ • m`. -/
theorem neg_cross_cross_unit {m : EuclideanSpace ℝ (Fin 3)} (hm : ‖m‖ = 1)
    (w : EuclideanSpace ℝ (Fin 3)) :
    -(m.cross (m.cross w)) = w - ⟪m, w⟫ • m := by
  rw [cross_cross_unit hm w, neg_sub]

/-- Orthogonality `⟪m, m × (m × w)⟫ = 0` for all `m, w ∈ ℝ³`. -/
theorem inner_self_cross_cross (m w : EuclideanSpace ℝ (Fin 3)) :
    ⟪m, m.cross (m.cross w)⟫ = 0 :=
  EuclideanSpace.inner_self_cross m (m.cross w)

/-- Orthogonality `⟪m, -(m × (m × w))⟫ = 0` for all `m, w ∈ ℝ³`. -/
theorem inner_self_neg_cross_cross (m w : EuclideanSpace ℝ (Fin 3)) :
    ⟪m, -(m.cross (m.cross w))⟫ = 0 := by
  rw [inner_neg_right, inner_self_cross_cross, neg_zero]

/-- Pointwise `p`-harmonic flow right-hand side `Δ_p m + ‖∇m‖^p • m`. -/
noncomputable def pHarmonicRhs {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℝ) (m : E) (gradNorm : ℝ) (lapP : E) : E :=
  lapP + gradNorm ^ p • m

/-- Definitional unfolding of `pHarmonicRhs`. -/
theorem pHarmonicRhs_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℝ) (m : E) (gradNorm : ℝ) (lapP : E) :
    pHarmonicRhs p m gradNorm lapP = lapP + gradNorm ^ p • m := by rfl

/-- Repaired double-cross-product `p`-harmonic flow right-hand side `-(m × (m × Δ_p m))`. -/
noncomputable def pHarmonicDoubleCrossRepaired (m lapP : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  -(m.cross (m.cross lapP))

/-- Definitional unfolding of `pHarmonicDoubleCrossRepaired`. -/
theorem pHarmonicDoubleCrossRepaired_def (m lapP : EuclideanSpace ℝ (Fin 3)) :
    pHarmonicDoubleCrossRepaired m lapP = -(m.cross (m.cross lapP)) := by rfl

/-- Paper's printed double-cross-product RHS `m × (m × Δ_p m)` (Section 4.4, line 988; opposite
sign to the gradient descent flow). -/
noncomputable def pHarmonicDoubleCrossPaper (m lapP : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  m.cross (m.cross lapP)

/-- Definitional unfolding of `pHarmonicDoubleCrossPaper`. -/
theorem pHarmonicDoubleCrossPaper_def (m lapP : EuclideanSpace ℝ (Fin 3)) :
    pHarmonicDoubleCrossPaper m lapP = m.cross (m.cross lapP) := by rfl

/-- Pointwise identity: whenever `‖m‖ = 1` and `⟪m, Δ_p m⟫ = -(gradNorm ^ p)`, the `p`-harmonic
flow RHS equals `-(m × (m × Δ_p m))`, while the paper's unsigned formula equals its negation. -/
theorem pHarmonicRhs_eq_neg_cross_cross {p gradNorm : ℝ} {m lapP : EuclideanSpace ℝ (Fin 3)}
    (hm : ‖m‖ = 1) (hinner : ⟪m, lapP⟫ = -(gradNorm ^ p)) :
    pHarmonicRhs p m gradNorm lapP = pHarmonicDoubleCrossRepaired m lapP ∧
      pHarmonicDoubleCrossPaper m lapP = -pHarmonicRhs p m gradNorm lapP := by
  have h1 : pHarmonicRhs p m gradNorm lapP = pHarmonicDoubleCrossRepaired m lapP := by
    rw [pHarmonicRhs_def, pHarmonicDoubleCrossRepaired_def, neg_cross_cross_unit hm lapP, hinner,
      neg_smul, sub_neg_eq_add]
  refine ⟨h1, ?_⟩
  rw [h1, pHarmonicDoubleCrossPaper_def, pHarmonicDoubleCrossRepaired_def, neg_neg]

private lemma rpow_sub_two_mul_sq {r p : ℝ} (hr : 0 ≤ r) (hp : 0 < p) :
    r ^ (p - 2) * r ^ 2 = r ^ p := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp [Real.zero_rpow hp.ne']
  · rw [← Real.rpow_natCast r 2, ← Real.rpow_add hpos]
    congr 1; norm_num

/-- 1D smooth derivation of `⟪m(s), Δ_p m(s)⟫ = -‖m'(s)‖^p` for any unit-sphere curve `m : ℝ → E`
with `p > 0`, where `q(s) = d/ds (‖m'(s)‖^(p - 2) • m'(s))`. -/
theorem inner_self_pLaplacian_oneD {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m m' q : ℝ → E} {p : ℝ} (hp : 0 < p)
    (hnorm : ∀ τ : ℝ, ‖m τ‖ = 1)
    (hm' : ∀ τ : ℝ, HasDerivAt m (m' τ) τ)
    {s : ℝ} (hq : HasDerivAt (fun τ ↦ (‖m' τ‖ ^ (p - 2)) • m' τ) (q s) s) :
    ⟪m s, q s⟫ = -(‖m' s‖ ^ p) := by
  have horth : ∀ τ : ℝ, ⟪m τ, (‖m' τ‖ ^ (p - 2)) • m' τ⟫ = 0 := fun τ ↦ by
    rw [real_inner_smul_right, inner_eq_zero_of_norm_const hnorm (hm' τ), mul_zero]
  have hder1 := (hm' s).inner ℝ hq
  have hder0 : HasDerivAt (fun τ ↦ ⟪m τ, (‖m' τ‖ ^ (p - 2)) • m' τ⟫) 0 s :=
    (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall horth)
  have hsum : ⟪m s, q s⟫ + ⟪m' s, (‖m' s‖ ^ (p - 2)) • m' s⟫ = 0 := hder1.unique hder0
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
    rpow_sub_two_mul_sq (norm_nonneg (m' s)) hp] at hsum
  linarith

/-- Multi-dimensional (`Fin d`) smooth derivation of `⟪m(x), Δ_p m(x)⟫ = -‖∇m(x)‖^p` for a
unit-sphere map `m : EuclideanSpace ℝ (Fin d) → E` with `p > 0`. -/
theorem inner_self_pLaplacian_multiD {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : EuclideanSpace ℝ (Fin d) → E}
    {dm divTerm : Fin d → EuclideanSpace ℝ (Fin d) → E} {p : ℝ} (hp : 0 < p)
    (hnorm : ∀ y : EuclideanSpace ℝ (Fin d), ‖m y‖ = 1)
    (hdm : ∀ (j : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun t : ℝ ↦ m (y + t • EuclideanSpace.single j (1 : ℝ))) (dm j y) 0)
    {x : EuclideanSpace ℝ (Fin d)}
    (hdiv : ∀ j : Fin d,
      HasDerivAt
        (fun t : ℝ ↦
          let y := x + t • EuclideanSpace.single j (1 : ℝ)
          ((Real.sqrt (∑ k : Fin d, ‖dm k y‖ ^ 2)) ^ (p - 2)) • dm j y)
        (divTerm j x) 0) :
    ⟪m x, ∑ j : Fin d, divTerm j x⟫ =
      -((Real.sqrt (∑ k : Fin d, ‖dm k x‖ ^ 2)) ^ p) := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ (Real.sqrt (∑ k : Fin d, ‖dm k y‖ ^ 2)) ^ (p - 2)
  have hterm : ∀ j : Fin d, ⟪m x, divTerm j x⟫ = -(g x * ‖dm j x‖ ^ 2) := by
    intro j
    have horth : ∀ t : ℝ,
        ⟪m (x + t • EuclideanSpace.single j (1 : ℝ)),
          g (x + t • EuclideanSpace.single j (1 : ℝ)) •
            dm j (x + t • EuclideanSpace.single j (1 : ℝ))⟫ = 0 := by
      intro t
      set y := x + t • EuclideanSpace.single j (1 : ℝ)
      have h0 : ⟪m y, dm j y⟫ = 0 := by
        simpa using inner_eq_zero_of_norm_const
          (fun τ ↦ hnorm (y + τ • EuclideanSpace.single j (1 : ℝ))) (hdm j y)
      rw [real_inner_smul_right, h0, mul_zero]
    have hder1 := (hdm j x).inner ℝ (hdiv j)
    have hder0 : HasDerivAt
        (fun t : ℝ ↦
          ⟪m (x + t • EuclideanSpace.single j (1 : ℝ)),
            g (x + t • EuclideanSpace.single j (1 : ℝ)) •
              dm j (x + t • EuclideanSpace.single j (1 : ℝ))⟫) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall horth)
    have hsum := hder1.unique hder0
    simp only [zero_smul, add_zero, real_inner_smul_right, real_inner_self_eq_norm_sq] at hsum
    linarith
  rw [inner_sum]
  have hsum_eq : ∑ j : Fin d, ⟪m x, divTerm j x⟫ = -(g x * ∑ j : Fin d, ‖dm j x‖ ^ 2) := by
    simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [hsum_eq]
  have hnn : 0 ≤ ∑ k : Fin d, ‖dm k x‖ ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hrt : ∑ j : Fin d, ‖dm j x‖ ^ 2 = (Real.sqrt (∑ k : Fin d, ‖dm k x‖ ^ 2)) ^ 2 :=
    (Real.sq_sqrt hnn).symm
  dsimp only [g]
  rw [← rpow_sub_two_mul_sq (Real.sqrt_nonneg _) hp, ← hrt]

/-- Non-geodesic latitude circle `m(s) = ((3/5) cos s, (3/5) sin s, 4/5)` on `S²`. -/
noncomputable def latitudeCurve (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(3 / 5 : ℝ) * Real.cos s, (3 / 5 : ℝ) * Real.sin s, 4 / 5]

/-- Definitional unfolding of `latitudeCurve`. -/
theorem latitudeCurve_def (s : ℝ) :
    latitudeCurve s =
      WithLp.toLp 2 ![(3 / 5 : ℝ) * Real.cos s, (3 / 5 : ℝ) * Real.sin s, 4 / 5] := by rfl

/-- First derivative `m'(s) = (-(3/5) sin s, (3/5) cos s, 0)` of `latitudeCurve`. -/
noncomputable def latitudeCurveDeriv (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-(3 / 5 : ℝ) * Real.sin s, (3 / 5 : ℝ) * Real.cos s, 0]

/-- Definitional unfolding of `latitudeCurveDeriv`. -/
theorem latitudeCurveDeriv_def (s : ℝ) :
    latitudeCurveDeriv s =
      WithLp.toLp 2 ![-(3 / 5 : ℝ) * Real.sin s, (3 / 5 : ℝ) * Real.cos s, 0] := by rfl

/-- Second derivative `m''(s) = (-(3/5) cos s, -(3/5) sin s, 0)` of `latitudeCurve`. -/
noncomputable def latitudeCurveLap (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-(3 / 5 : ℝ) * Real.cos s, -(3 / 5 : ℝ) * Real.sin s, 0]

/-- Definitional unfolding of `latitudeCurveLap`. -/
theorem latitudeCurveLap_def (s : ℝ) :
    latitudeCurveLap s =
      WithLp.toLp 2 ![-(3 / 5 : ℝ) * Real.cos s, -(3 / 5 : ℝ) * Real.sin s, 0] := by rfl

private lemma hasDerivAt_e3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ s : ℝ}
    (h0 : HasDerivAt f₀ d₀ s) (h1 : HasDerivAt f₁ d₁ s) (h2 : HasDerivAt f₂ d₂ s) :
    HasDerivAt
      (fun τ ↦ (WithLp.toLp 2 ![f₀ τ, f₁ τ, f₂ τ] : EuclideanSpace ℝ (Fin 3)))
      (WithLp.toLp 2 ![d₀, d₁, d₂]) s := by
  have heq : (fun τ ↦ (WithLp.toLp 2 ![f₀ τ, f₁ τ, f₂ τ] : EuclideanSpace ℝ (Fin 3))) =
      fun τ ↦ f₀ τ • (WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
        f₁ τ • WithLp.toLp 2 ![0, 1, 0] + f₂ τ • WithLp.toLp 2 ![0, 0, 1] := by
    ext τ i; fin_cases i <;> simp
  have hd : (WithLp.toLp 2 ![d₀, d₁, d₂] : EuclideanSpace ℝ (Fin 3)) =
      d₀ • WithLp.toLp 2 ![1, 0, 0] + d₁ • WithLp.toLp 2 ![0, 1, 0] +
        d₂ • WithLp.toLp 2 ![0, 0, 1] := by
    ext i; fin_cases i <;> simp
  rw [heq, hd]
  exact ((h0.smul_const _).add (h1.smul_const _)).add (h2.smul_const _)

/-- Sign-erratum disproof for Section 4.4 (line 988): along the non-geodesic unit-sphere latitude
circle `latitudeCurve`, the exact `2`-harmonic flow RHS `m'' + ‖m'‖^2 m` equals
`-(m × (m × m''))` (with positive `z`-component `36/125 > 0`), whereas the paper's printed formula
`m × (m × m'')` has opposite `z`-component `-36/125 < 0` and therefore disagrees with
`m'' + ‖m'‖^2 m` at every `s : ℝ`. -/
theorem pHarmonicFlow_doubleCross_sign_erratum (s : ℝ) :
    ‖latitudeCurve s‖ = 1 ∧
      HasDerivAt latitudeCurve (latitudeCurveDeriv s) s ∧
      HasDerivAt latitudeCurveDeriv (latitudeCurveLap s) s ∧
      pHarmonicRhs 2 (latitudeCurve s) ‖latitudeCurveDeriv s‖ (latitudeCurveLap s) =
        pHarmonicDoubleCrossRepaired (latitudeCurve s) (latitudeCurveLap s) ∧
      (pHarmonicRhs 2 (latitudeCurve s) ‖latitudeCurveDeriv s‖ (latitudeCurveLap s)) 2 =
        36 / 125 ∧
      (pHarmonicDoubleCrossPaper (latitudeCurve s) (latitudeCurveLap s)) 2 = -(36 / 125) ∧
      pHarmonicDoubleCrossPaper (latitudeCurve s) (latitudeCurveLap s) ≠
        pHarmonicRhs 2 (latitudeCurve s) ‖latitudeCurveDeriv s‖ (latitudeCurveLap s) := by
  have hm : ‖latitudeCurve s‖ = 1 :=
    e3_norm_eq_one_of_sq _ _ _ (by linear_combination (9 / 25 : ℝ) * Real.cos_sq_add_sin_sq s)
  have hm' : HasDerivAt latitudeCurve (latitudeCurveDeriv s) s := by
    refine hasDerivAt_e3 ?_ ?_ (hasDerivAt_const s (4 / 5 : ℝ))
    · convert (Real.hasDerivAt_cos s).const_mul (3 / 5 : ℝ) using 1; ring
    · convert (Real.hasDerivAt_sin s).const_mul (3 / 5 : ℝ) using 1
  have hm'' : HasDerivAt latitudeCurveDeriv (latitudeCurveLap s) s := by
    refine hasDerivAt_e3 ?_ ?_ (hasDerivAt_const s (0 : ℝ))
    · convert (Real.hasDerivAt_sin s).const_mul (-(3 / 5 : ℝ)) using 1
    · convert (Real.hasDerivAt_cos s).const_mul (3 / 5 : ℝ) using 1; ring
  have hnd : ‖latitudeCurveDeriv s‖ = 3 / 5 := by
    have hsq : ‖latitudeCurveDeriv s‖ ^ 2 = (3 / 5 : ℝ) ^ 2 := by
      rw [latitudeCurveDeriv_def, e3_norm_sq]
      linear_combination (9 / 25 : ℝ) * Real.cos_sq_add_sin_sq s
    nlinarith [norm_nonneg (latitudeCurveDeriv s)]
  have hinner :
      ⟪latitudeCurve s, latitudeCurveLap s⟫ = -(‖latitudeCurveDeriv s‖ ^ (2 : ℝ)) := by
    rw [latitudeCurve_def, latitudeCurveLap_def, e3_inner_eq, hnd]
    norm_num
    linear_combination -(9 / 25 : ℝ) * Real.cos_sq_add_sin_sq s
  have hid := pHarmonicRhs_eq_neg_cross_cross hm hinner
  have hz_rhs :
      (pHarmonicRhs 2 (latitudeCurve s) ‖latitudeCurveDeriv s‖ (latitudeCurveLap s)) 2 =
        36 / 125 := by
    rw [pHarmonicRhs_def, hnd]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, latitudeCurveLap_def,
      latitudeCurve_def, Matrix.cons_val_two]
    norm_num
  have hz_paper :
      (pHarmonicDoubleCrossPaper (latitudeCurve s) (latitudeCurveLap s)) 2 = -(36 / 125) := by
    rw [hid.2, PiLp.neg_apply, hz_rhs]
  have hne : pHarmonicDoubleCrossPaper (latitudeCurve s) (latitudeCurveLap s) ≠
      pHarmonicRhs 2 (latitudeCurve s) ‖latitudeCurveDeriv s‖ (latitudeCurveLap s) := by
    intro hEq
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hEq
    rw [hz_paper, hz_rhs] at h2
    norm_num at h2
  exact ⟨hm, hm', hm'', hid.1, hz_rhs, hz_paper, hne⟩

/-- Forward finite difference on a periodic `(n + 1)`-node ring with spacing `dx`. -/
noncomputable def fwdDiff {n : ℕ} (dx : ℝ) (u : Fin (n + 1) → EuclideanSpace ℝ (Fin 3))
    (i : Fin (n + 1)) : EuclideanSpace ℝ (Fin 3) :=
  dx⁻¹ • (u (i + 1) - u i)

/-- Definitional unfolding of `fwdDiff`. -/
theorem fwdDiff_def {n : ℕ} (dx : ℝ) (u : Fin (n + 1) → EuclideanSpace ℝ (Fin 3))
    (i : Fin (n + 1)) : fwdDiff dx u i = dx⁻¹ • (u (i + 1) - u i) := by rfl

/-- Discrete `p`-energy `(dx / p) * ∑ i, ‖D⁺ u_i‖^p` on a periodic `(n + 1)`-node ring. -/
noncomputable def discretePEnergy {n : ℕ} (p dx : ℝ)
    (u : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (dx / p) * ∑ i : Fin (n + 1), ‖fwdDiff dx u i‖ ^ p

/-- Definitional unfolding of `discretePEnergy`. -/
theorem discretePEnergy_def {n : ℕ} (p dx : ℝ) (u : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) :
    discretePEnergy p dx u = (dx / p) * ∑ i : Fin (n + 1), ‖fwdDiff dx u i‖ ^ p := by rfl

/-- Standard finite-difference discrete `p`-Laplacian
`(Δ_p u)_i = dx⁻¹ • (‖D⁺ u_i‖^(p - 2) D⁺ u_i - ‖D⁺ u_{i - 1}‖^(p - 2) D⁺ u_{i - 1})`
on a periodic `(n + 1)`-node ring. -/
noncomputable def discretePLap {n : ℕ} (p dx : ℝ)
    (u : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) (i : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin 3) :=
  dx⁻¹ • ((‖fwdDiff dx u i‖ ^ (p - 2)) • fwdDiff dx u i -
    (‖fwdDiff dx u (i - 1)‖ ^ (p - 2)) • fwdDiff dx u (i - 1))

/-- Definitional unfolding of `discretePLap`. -/
theorem discretePLap_def {n : ℕ} (p dx : ℝ) (u : Fin (n + 1) → EuclideanSpace ℝ (Fin 3))
    (i : Fin (n + 1)) :
    discretePLap p dx u i =
      dx⁻¹ • ((‖fwdDiff dx u i‖ ^ (p - 2)) • fwdDiff dx u i -
        (‖fwdDiff dx u (i - 1)‖ ^ (p - 2)) • fwdDiff dx u (i - 1)) := by rfl

private lemma hasDerivAt_norm_rpow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : ℝ → E} {v' : E} {t p : ℝ} (hp : 2 ≤ p) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun τ ↦ ‖v τ‖ ^ p) (p * ‖v t‖ ^ (p - 2) * ⟪v t, v'⟫) t := by
  have heq : (fun τ ↦ ‖v τ‖ ^ p) = fun τ ↦ (‖v τ‖ ^ 2) ^ (p / 2) := by
    ext τ
    rw [← Real.rpow_natCast ‖v τ‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; ring
  rw [heq]
  have hsq : HasDerivAt (fun τ ↦ ‖v τ‖ ^ 2) (2 * ⟪v t, v'⟫) t := hasDerivAt_norm_sq hv
  have hpow := hsq.rpow_const (p := p / 2) (Or.inr (by linarith))
  refine hpow.congr_deriv ?_
  by_cases hvt : v t = 0
  · simp [hvt]
  · have hpos : 0 < ‖v t‖ := norm_pos_iff.2 hvt
    rw [← Real.rpow_natCast ‖v t‖ 2, ← Real.rpow_mul hpos.le]
    rw [show ((2 : ℕ) : ℝ) * (p / 2 - 1) = p - 2 by norm_num; ring]
    ring

/-- General discrete variational identity for `p ≥ 2` and `dx > 0` on a periodic `(n + 1)`-node
ring: `d/dt [discretePEnergy p dx (u t)] = -dx * ∑ i, ⟪discretePLap p dx (u t) i, u'(t, i)⟫`. -/
theorem hasDerivAt_discretePEnergy {n : ℕ} {p dx : ℝ} (hp : 2 ≤ p) (hdx : 0 < dx)
    {u u' : ℝ → Fin (n + 1) → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hu : ∀ i : Fin (n + 1), HasDerivAt (fun τ ↦ u τ i) (u' t i) t) :
    HasDerivAt (fun τ ↦ discretePEnergy p dx (u τ))
      (-dx * ∑ i : Fin (n + 1), ⟪discretePLap p dx (u t) i, u' t i⟫) t := by
  have hterm : ∀ i : Fin (n + 1),
      HasDerivAt (fun τ ↦ ‖fwdDiff dx (u τ) i‖ ^ p)
        (p * ‖fwdDiff dx (u t) i‖ ^ (p - 2) *
          ⟪fwdDiff dx (u t) i, fwdDiff dx (u' t) i⟫) t := by
    intro i
    have hd : HasDerivAt (fun τ ↦ fwdDiff dx (u τ) i) (fwdDiff dx (u' t) i) t := by
      have hsub : HasDerivAt (fun τ ↦ u τ (i + 1) - u τ i) (u' t (i + 1) - u' t i) t :=
        (hu (i + 1)).fun_sub (hu i)
      exact (hsub.const_smul dx⁻¹).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun τ ↦ fwdDiff_def dx (u τ) i)
    exact hasDerivAt_norm_rpow hp hd
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hterm i)
  have htot := hsum.const_mul (dx / p)
  have hp0 : p ≠ 0 := by linarith
  have hcongr : (fun τ ↦ discretePEnergy p dx (u τ)) =
      fun τ ↦ (dx / p) * ∑ i : Fin (n + 1), ‖fwdDiff dx (u τ) i‖ ^ p :=
    funext fun τ ↦ discretePEnergy_def p dx (u τ)
  rw [hcongr]
  refine htot.congr_deriv ?_
  let flux : Fin (n + 1) → EuclideanSpace ℝ (Fin 3) :=
    fun i ↦ (‖fwdDiff dx (u t) i‖ ^ (p - 2)) • fwdDiff dx (u t) i
  have hstep1 :
      (dx / p) * ∑ i : Fin (n + 1),
          p * ‖fwdDiff dx (u t) i‖ ^ (p - 2) * ⟪fwdDiff dx (u t) i, fwdDiff dx (u' t) i⟫ =
        ∑ i : Fin (n + 1), (⟪flux i, u' t (i + 1)⟫ - ⟪flux i, u' t i⟫) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [flux]
    rw [show fwdDiff dx (u' t) i = dx⁻¹ • (u' t (i + 1) - u' t i) from fwdDiff_def _ _ _,
      real_inner_smul_right, inner_sub_right, real_inner_smul_left, real_inner_smul_left]
    field_simp [hp0, hdx.ne']
  have hshift :
      ∑ i : Fin (n + 1), ⟪flux i, u' t (i + 1)⟫ =
        ∑ i : Fin (n + 1), ⟪flux (i - 1), u' t i⟫ := by
    refine Fintype.sum_equiv (Equiv.addRight (1 : Fin (n + 1))) _ _ fun i ↦ ?_
    simp
  rw [hstep1, Finset.sum_sub_distrib, hshift, ← Finset.sum_sub_distrib]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [discretePLap_def]
  conv_rhs => rw [real_inner_smul_left, inner_sub_left]
  dsimp only [flux]
  field_simp [hdx.ne']
  ring

/-- Discrete `p`-energy dissipation for the repaired flow
`u'(t, i) = -(u(t, i) × (u(t, i) × (Δ_p u)(t, i)))` (`p ≥ 2`, `dx > 0`):
`dE_p/dt = -dx * ∑ i, ‖u'(t, i)‖^2 ≤ 0`. -/
theorem hasDerivAt_discretePEnergy_repaired {n : ℕ} {p dx : ℝ} (hp : 2 ≤ p) (hdx : 0 < dx)
    {u u' : ℝ → Fin (n + 1) → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hnorm : ∀ i : Fin (n + 1), ‖u t i‖ = 1)
    (hu : ∀ i : Fin (n + 1), HasDerivAt (fun τ ↦ u τ i) (u' t i) t)
    (hflow : ∀ i : Fin (n + 1),
      u' t i = pHarmonicDoubleCrossRepaired (u t i) (discretePLap p dx (u t) i)) :
    HasDerivAt (fun τ ↦ discretePEnergy p dx (u τ))
      (-dx * ∑ i : Fin (n + 1), ‖u' t i‖ ^ 2) t ∧
      -dx * ∑ i : Fin (n + 1), ‖u' t i‖ ^ 2 ≤ 0 := by
  have hder := hasDerivAt_discretePEnergy hp hdx hu
  have heq : ∑ i : Fin (n + 1), ⟪discretePLap p dx (u t) i, u' t i⟫ =
      ∑ i : Fin (n + 1), ‖u' t i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have horth : ⟪u t i, u' t i⟫ = 0 := by
      rw [hflow i, pHarmonicDoubleCrossRepaired_def]
      exact inner_self_neg_cross_cross _ _
    have hproj : u' t i =
        discretePLap p dx (u t) i - ⟪u t i, discretePLap p dx (u t) i⟫ • u t i := by
      rw [hflow i, pHarmonicDoubleCrossRepaired_def, neg_cross_cross_unit (hnorm i)]
    rw [← real_inner_self_eq_norm_sq, hproj, inner_sub_left, real_inner_smul_left,
      show ⟪u t i, discretePLap p dx (u t) i - ⟪u t i, discretePLap p dx (u t) i⟫ • u t i⟫ = 0 by
        rw [← hproj]; exact horth, mul_zero, sub_zero, ← hproj]
  rw [heq] at hder
  refine ⟨hder, ?_⟩
  have hsum_nn : 0 ≤ ∑ i : Fin (n + 1), ‖u' t i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  nlinarith

/-- Discrete `p`-energy increase (gradient ascent) for the paper's unsigned flow
`u'(t, i) = +(u(t, i) × (u(t, i) × (Δ_p u)(t, i)))` (`p ≥ 2`, `dx > 0`):
`dE_p/dt = +dx * ∑ i, ‖u'(t, i)‖^2 ≥ 0`. -/
theorem hasDerivAt_discretePEnergy_paper {n : ℕ} {p dx : ℝ} (hp : 2 ≤ p) (hdx : 0 < dx)
    {u u' : ℝ → Fin (n + 1) → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hnorm : ∀ i : Fin (n + 1), ‖u t i‖ = 1)
    (hu : ∀ i : Fin (n + 1), HasDerivAt (fun τ ↦ u τ i) (u' t i) t)
    (hflow : ∀ i : Fin (n + 1),
      u' t i = pHarmonicDoubleCrossPaper (u t i) (discretePLap p dx (u t) i)) :
    HasDerivAt (fun τ ↦ discretePEnergy p dx (u τ))
      (dx * ∑ i : Fin (n + 1), ‖u' t i‖ ^ 2) t ∧
      0 ≤ dx * ∑ i : Fin (n + 1), ‖u' t i‖ ^ 2 := by
  have hder := hasDerivAt_discretePEnergy hp hdx hu
  have heq : ∑ i : Fin (n + 1), ⟪discretePLap p dx (u t) i, u' t i⟫ =
      -∑ i : Fin (n + 1), ‖u' t i‖ ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have horth : ⟪u t i, u' t i⟫ = 0 := by
      rw [hflow i, pHarmonicDoubleCrossPaper_def]
      exact inner_self_cross_cross _ _
    have hproj : u' t i =
        ⟪u t i, discretePLap p dx (u t) i⟫ • u t i - discretePLap p dx (u t) i := by
      rw [hflow i, pHarmonicDoubleCrossPaper_def, cross_cross_unit (hnorm i)]
    have h1 : ‖u' t i‖ ^ 2 = -⟪discretePLap p dx (u t) i, u' t i⟫ := by
      rw [← real_inner_self_eq_norm_sq,
        show ⟪u' t i, u' t i⟫ =
          ⟪⟪u t i, discretePLap p dx (u t) i⟫ • u t i - discretePLap p dx (u t) i, u' t i⟫ by
            rw [← hproj],
        inner_sub_left, real_inner_smul_left, horth, mul_zero, zero_sub]
    linarith
  rw [heq, mul_neg, neg_mul, neg_neg] at hder
  refine ⟨hder, ?_⟩
  have hsum_nn : 0 ≤ ∑ i : Fin (n + 1), ‖u' t i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  exact mul_nonneg hdx.le hsum_nn

/-- Positive-hemisphere initial curve `sphereProj (1, y, 2 sin(π y))` on `S²` (Section 4.4). -/
noncomputable def pHarmonicInitCurvePos (y : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  sphereProj (WithLp.toLp 2 ![1, y, 2 * Real.sin (Real.pi * y)])

/-- Definitional unfolding of `pHarmonicInitCurvePos`. -/
theorem pHarmonicInitCurvePos_def (y : ℝ) :
    pHarmonicInitCurvePos y =
      sphereProj (WithLp.toLp 2 ![1, y, 2 * Real.sin (Real.pi * y)]) := by rfl

/-- Negative-hemisphere initial curve `sphereProj (-1, y, -2 sin(π y))` on `S²` (Section 4.4). -/
noncomputable def pHarmonicInitCurveNeg (y : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  sphereProj (WithLp.toLp 2 ![-1, y, -2 * Real.sin (Real.pi * y)])

/-- Definitional unfolding of `pHarmonicInitCurveNeg`. -/
theorem pHarmonicInitCurveNeg_def (y : ℝ) :
    pHarmonicInitCurveNeg y =
      sphereProj (WithLp.toLp 2 ![-1, y, -2 * Real.sin (Real.pi * y)]) := by rfl

private lemma e3_ne_zero_of_fst_ne_zero {a b c : ℝ} (ha : a ≠ 0) :
    (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h0 ↦
  ha (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0)

/-- `pHarmonicInitCurvePos y` lies on `S²` for all `y : ℝ`. -/
theorem pHarmonicInitCurvePos_mem_sphere (y : ℝ) :
    pHarmonicInitCurvePos y ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [pHarmonicInitCurvePos_def]
  exact sphereProj_mem_sphere (e3_ne_zero_of_fst_ne_zero one_ne_zero)

/-- `pHarmonicInitCurveNeg y` lies on `S²` for all `y : ℝ`. -/
theorem pHarmonicInitCurveNeg_mem_sphere (y : ℝ) :
    pHarmonicInitCurveNeg y ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [pHarmonicInitCurveNeg_def]
  exact sphereProj_mem_sphere (e3_ne_zero_of_fst_ne_zero (by norm_num))

/-- `pHarmonicInitCurvePos y` lies strictly in the `x > 0` open hemisphere. -/
theorem pHarmonicInitCurvePos_zero_pos (y : ℝ) : 0 < pHarmonicInitCurvePos y 0 := by
  rw [pHarmonicInitCurvePos_def, sphereProj_def, PiLp.smul_apply, smul_eq_mul]
  have hpos : 0 < ‖(WithLp.toLp 2 ![1, y, 2 * Real.sin (Real.pi * y)] :
      EuclideanSpace ℝ (Fin 3))‖ :=
    norm_pos_iff.2 (e3_ne_zero_of_fst_ne_zero one_ne_zero)
  simp [hpos]

/-- `pHarmonicInitCurveNeg y` lies strictly in the `x < 0` open hemisphere. -/
theorem pHarmonicInitCurveNeg_zero_neg (y : ℝ) : pHarmonicInitCurveNeg y 0 < 0 := by
  rw [pHarmonicInitCurveNeg_def, sphereProj_def, PiLp.smul_apply, smul_eq_mul]
  have hpos : 0 < ‖(WithLp.toLp 2 ![-1, y, -2 * Real.sin (Real.pi * y)] :
      EuclideanSpace ℝ (Fin 3))‖ :=
    norm_pos_iff.2 (e3_ne_zero_of_fst_ne_zero (by norm_num))
  have hinv : 0 < ‖(WithLp.toLp 2 ![-1, y, -2 * Real.sin (Real.pi * y)] :
      EuclideanSpace ℝ (Fin 3))‖⁻¹ := inv_pos.2 hpos
  simp only [Matrix.cons_val_zero]
  linarith

/-- The two branches of the discontinuous initial condition are disjoint across all
`y₁, y₂ : ℝ`. -/
theorem pHarmonicInitCurvePos_ne_neg (y₁ y₂ : ℝ) :
    pHarmonicInitCurvePos y₁ ≠ pHarmonicInitCurveNeg y₂ := by
  intro hEq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hEq
  linarith [pHarmonicInitCurvePos_zero_pos y₁, pHarmonicInitCurveNeg_zero_neg y₂]

/-- Combined discontinuous initial curve on `S²`, switching from the `x < 0` branch to the `x > 0`
branch across `s = 0`. -/
noncomputable def pHarmonicInitCurve (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if s < 0 then pHarmonicInitCurveNeg (2 * s + 1) else pHarmonicInitCurvePos (2 * s - 1)

/-- Definitional unfolding of `pHarmonicInitCurve`. -/
theorem pHarmonicInitCurve_def (s : ℝ) :
    pHarmonicInitCurve s =
      if s < 0 then pHarmonicInitCurveNeg (2 * s + 1) else pHarmonicInitCurvePos (2 * s - 1) := by
  rfl

/-- `pHarmonicInitCurve s` lies on `S²` for every `s : ℝ`. -/
theorem pHarmonicInitCurve_mem_sphere (s : ℝ) :
    pHarmonicInitCurve s ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [pHarmonicInitCurve_def]
  split_ifs
  · exact pHarmonicInitCurveNeg_mem_sphere _
  · exact pHarmonicInitCurvePos_mem_sphere _

/-- `pHarmonicInitCurve` has a jump discontinuity at `s = 0`. -/
theorem not_continuousAt_pHarmonicInitCurve_zero : ¬ ContinuousAt pHarmonicInitCurve 0 := by
  intro hcont
  have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 3) | 0 < v 0} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 3)).continuous
  have hmem : pHarmonicInitCurve 0 ∈ {v : EuclideanSpace ℝ (Fin 3) | 0 < v 0} := by
    change 0 < pHarmonicInitCurve 0 0
    rw [pHarmonicInitCurve_def, ite_eq_right_iff.mpr (fun h ↦ (lt_irrefl (0 : ℝ) h).elim)]
    exact pHarmonicInitCurvePos_zero_pos _
  have hev := hcont.eventually (hopen.mem_nhds hmem)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hneg_dist : dist (-(δ / 2)) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ)]
    linarith
  have hpos : 0 < pHarmonicInitCurve (-(δ / 2)) 0 := hball hneg_dist
  rw [pHarmonicInitCurve_def, ite_eq_left_iff.mpr (fun h ↦ (h (by linarith)).elim)] at hpos
  linarith [pHarmonicInitCurveNeg_zero_neg (2 * -(δ / 2) + 1)]

end PHarmonicFlows

end Papers.arxiv_2410_10420
