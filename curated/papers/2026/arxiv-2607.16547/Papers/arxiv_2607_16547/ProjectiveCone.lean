module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hideitsu Hino, "Projective Maximum Entropy:
   Universality and Acceptance-Region Calibration", arXiv:2607.16547v1,
   https://arxiv.org/abs/2607.16547. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Projective Positive Cone, Normalization Section, and Maximum-Entropy Universality

This file formalizes the projective maximum-entropy framework and universality theory on an
arbitrary measurable space `(X, μ₀)` (`arXiv:2607.16547v1`) under standard Lean axioms.

We define the positive density cone `positiveCone μ₀ γ` (`\mathcal{M}_{+,γ}`), the projective
quotient `ProjectivePositiveCone μ₀ γ` (`\mathbb{P}\mathcal{M}_{+,γ}`), the canonical unit-mass
representative `normalizedRep`, the projective power functional `projectivePower` (`\mathcal{J}_γ`),
and the projective Shannon functional `projectiveShannon` (`\mathcal{S}_0`). Under linear moment
constraints `T : X → (Fin m → ℝ)` with target `τ`, we establish the normalization-section bijection
between the projective feasible set and the unit-mass feasible section, together with unconditional
equality of objective suprema and a one-to-one correspondence of global maximizers.

We then formalize `γ`-admissible projective entropies, verify admissibility for all seven standard
transforms (Tsallis, Rényi, logarithmic gamma, Hölder composite score, reverse-Hölder score,
Bregman–Hölder potential, and dual homogeneous potential), prove the normalized Hölder affinity
bounds `0 ≤ ρ_γ(p, q) ≤ 1` and rigidity `ρ_γ(p, q) = 1 ↔ p =ᵐ[μ₀] q` alongside the associated
logarithmic, pseudo-spherical, and dual homogeneous divergences, prove diagonal independence and
properness of Hölder composite scores, and prove projective maximum-entropy universality and
`μ₀`-almost-everywhere uniqueness of optimizers over convex feasible sets.

## Main declarations

* `Papers.arxiv_2607_16547.positiveCone`: Cone `\mathcal{M}_{+,γ}` of nonnegative integrable
  functions with positive finite integral and integrable `(1 + γ)`-th power.
* `Papers.arxiv_2607_16547.ProjectivePositiveCone`: Quotient `\mathbb{P}\mathcal{M}_{+,γ}` modulo
  positive scalar rays.
* `Papers.arxiv_2607_16547.ProjectivePositiveCone.toNormalized`: Canonical unit-mass
  representative `\bar{r} = r / ∫ r dμ₀` lifted to the projective cone.
* `Papers.arxiv_2607_16547.projectivePower`: Projective power functional `\mathcal{J}_γ([r])`.
* `Papers.arxiv_2607_16547.projectiveFeasibleSet`, `Papers.arxiv_2607_16547.feasibleSection`:
  Projective and normalized moment-constrained feasible sets `\widetilde{\mathcal{C}}_{τ,γ}` and
  `\mathcal{C}_{τ,γ}`.
* `Papers.arxiv_2607_16547.normalizationSectionEquiv`: Normalization-section bijection between
  `\widetilde{\mathcal{C}}_{τ,γ}` and `\mathcal{C}_{τ,γ}`.
* `Papers.arxiv_2607_16547.IsAdmissibleTransform`: Strict monotonicity condition defining
  `γ`-admissible projective entropies on `(0, ∞)`.
* `Papers.arxiv_2607_16547.holderAffinity`, `Papers.arxiv_2607_16547.holderCompositeScore`:
  Normalized Hölder affinity `ρ_γ(p, q)` and Hölder composite score `S_{γ,φ}(f, g)`.
* `Papers.arxiv_2607_16547.argmaxSet_sectionEntropy_eq_tsallis`,
  `Papers.arxiv_2607_16547.ae_eq_of_mem_argmaxSet_sectionEntropy`: Universality of maximizers
  across all `γ`-admissible entropies and `μ₀`-a.e. uniqueness.
* `Papers.arxiv_2607_16547.holder_class_argmaxSet_universality`: Equality of maximizer sets across
  the Tsallis, Rényi, logarithmic gamma, Bregman–Hölder, dual homogeneous, and Hölder score classes.

## Source correspondence

* Section 2.1, Definition 1, Eq. (1) (`projective_MaxEnt_arXiv.tex:128-170`) —
  `positiveCone`, `ProjectivePositiveCone`, `projectivePower`, `projectivePower_mk_eq_ratio`,
  `projectiveShannon`.
* Section 2.2, Eq. (2), Proposition 1, Eqs. (3)–(4) (`projective_MaxEnt_arXiv.tex:172-244`) —
  `projectiveFeasibleSet`, `feasibleSection`, `normalizationSectionEquiv`,
  `projectivePower_eq_integral_normalizationSection`, `sSup_image_projectiveFeasibleSet_eq`,
  `normalizationSectionEquiv_image_argmaxSet`.
* Section 2.3, Definition 2, Eq. (5), Table 1 (`projective_MaxEnt_arXiv.tex:250-305`) —
  `IsAdmissibleTransform`, `projectiveEntropy`, `sectionEntropy`, `tsallisTransform`,
  `renyiTransform`, `logGammaTransform`, `holderScoreTransform`, `reverseHolderTransform`,
  `bregmanHolderTransform`, `dualHomogeneousTransform`.
* Section 3.1–3.2, Eqs. (6)–(11) (`projective_MaxEnt_arXiv.tex:310-356`) — `holderAffinity`,
  `holderAffinity_le_one`, `holderAffinity_eq_one_iff`, `logHolderDiv`, `pseudoSphericalDiv`,
  `dualHomogeneousDiv`, `holderCompositeScore`, `holderCompositeScore_diag`,
  `holderCompositeScore_self_le`.
* Section 3.2, Theorem 1, Eq. (12), Corollary 1 (`projective_MaxEnt_arXiv.tex:361-382`) —
  `argmaxSet_sectionEntropy_eq_tsallis`, `argmaxSet_projectiveEntropy_eq_tsallis`,
  `ae_eq_of_mem_argmaxSet_sectionEntropy`, `holder_class_argmaxSet_universality`.
-/

public section

namespace Papers.arxiv_2607_16547

open MeasureTheory

/-! ### Positive scalar rays and maximization sets -/

section RayAndArgmax

/-- Positive scalar ray equivalence relation on real-valued functions: `r` and `s` lie on the same
open ray if `s = c • r` for some positive real scalar `c > 0`. -/
@[expose] def projectiveRayRel {X : Type*} (r s : X → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ s = c • r

theorem projectiveRayRel_def {X : Type*} (r s : X → ℝ) :
    projectiveRayRel r s = (∃ c : ℝ, 0 < c ∧ s = c • r) :=
  rfl

@[grind =]
theorem projectiveRayRel_iff {X : Type*} {r s : X → ℝ} :
    projectiveRayRel r s ↔ ∃ c : ℝ, 0 < c ∧ s = c • r :=
  Iff.rfl

/-- Positive scalar ray relation `projectiveRayRel` is an equivalence relation on `X → ℝ`. -/
theorem equivalence_projectiveRayRel {X : Type*} :
    Equivalence (@projectiveRayRel X) where
  refl r := ⟨1, one_pos, (one_smul ℝ r).symm⟩
  symm := by
    rintro r s ⟨c, hc, rfl⟩
    exact ⟨c⁻¹, inv_pos.mpr hc, (inv_smul_smul₀ hc.ne' r).symm⟩
  trans := by
    rintro r s t ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
    exact ⟨c₂ * c₁, mul_pos hc₂ hc₁, (mul_smul c₂ c₁ r).symm⟩

/-- Set of global maximizers of a real-valued objective `J : α → ℝ` over a constraint set
`C : Set α`. -/
@[expose] def argmaxSet {α : Type*} (C : Set α) (J : α → ℝ) : Set α :=
  { x ∈ C | ∀ y ∈ C, J y ≤ J x }

theorem argmaxSet_def {α : Type*} (C : Set α) (J : α → ℝ) :
    argmaxSet C J = { x ∈ C | ∀ y ∈ C, J y ≤ J x } :=
  rfl

@[grind =]
theorem mem_argmaxSet_iff {α : Type*} {C : Set α} {J : α → ℝ} {x : α} :
    x ∈ argmaxSet C J ↔ x ∈ C ∧ ∀ y ∈ C, J y ≤ J x :=
  Iff.rfl

/-- Every maximizer of `J` over `C` belongs to `C`. -/
theorem argmaxSet_subset {α : Type*} {C : Set α} {J : α → ℝ} :
    argmaxSet C J ⊆ C :=
  fun _ hx ↦ hx.1

end RayAndArgmax

/-! ### The projective positive cone and canonical unit-mass normalization -/

section ProjectiveCone

variable {X : Type*} [MeasurableSpace X]

/-- Positive cone `\mathcal{M}_{+,γ}` of nonnegative integrable functions `r : X → ℝ` with strictly
positive integral `0 < ∫ r dμ₀` and integrable `(1 + γ)`-th power `x ↦ (r x) ^ (1 + γ)`. -/
@[expose] def positiveCone (μ₀ : Measure X) (γ : ℝ) : Set (X → ℝ) :=
  { r : X → ℝ | (∀ x, 0 ≤ r x) ∧ Integrable r μ₀ ∧ 0 < (∫ x, r x ∂μ₀) ∧
      Integrable (fun x ↦ (r x) ^ (1 + γ)) μ₀ }

theorem positiveCone_def (μ₀ : Measure X) (γ : ℝ) :
    positiveCone μ₀ γ =
      { r : X → ℝ | (∀ x, 0 ≤ r x) ∧ Integrable r μ₀ ∧ 0 < (∫ x, r x ∂μ₀) ∧
          Integrable (fun x ↦ (r x) ^ (1 + γ)) μ₀ } :=
  rfl

@[grind =]
theorem mem_positiveCone_iff {μ₀ : Measure X} {γ : ℝ} {r : X → ℝ} :
    r ∈ positiveCone μ₀ γ ↔
      (∀ x, 0 ≤ r x) ∧ Integrable r μ₀ ∧ 0 < (∫ x, r x ∂μ₀) ∧
        Integrable (fun x ↦ (r x) ^ (1 + γ)) μ₀ :=
  Iff.rfl

/-- Positive scalar multiples preserve membership in `positiveCone μ₀ γ`. -/
theorem smul_mem_positiveCone {μ₀ : Measure X} {γ c : ℝ} {r : X → ℝ}
    (hc : 0 < c) (hr : r ∈ positiveCone μ₀ γ) :
    c • r ∈ positiveCone μ₀ γ := by
  rcases hr with ⟨hnn, hint, hpos, hrpow⟩
  refine ⟨fun x ↦ mul_nonneg hc.le (hnn x), hint.smul c, ?_, ?_⟩
  · change 0 < ∫ x, c * r x ∂μ₀
    rw [integral_const_mul]
    exact mul_pos hc hpos
  · have hfun : (fun x ↦ ((c • r) x) ^ (1 + γ)) = fun x ↦ c ^ (1 + γ) * (r x) ^ (1 + γ) := by
      ext x
      exact Real.mul_rpow hc.le (hnn x)
    rw [hfun]
    exact hrpow.const_mul (c ^ (1 + γ))

/-- For `-1 < γ` and `r ∈ positiveCone μ₀ γ`, the `(1 + γ)`-th power integral `∫ r^(1 + γ) dμ₀` is
strictly positive. -/
theorem integral_rpow_pos_of_mem_positiveCone {μ₀ : Measure X} {γ : ℝ} {r : X → ℝ}
    (hγ : -1 < γ) (hr : r ∈ positiveCone μ₀ γ) :
    0 < ∫ x, (r x) ^ (1 + γ) ∂μ₀ := by
  rcases hr with ⟨hnn, hint, hpos, hrpow⟩
  have h1γ : 0 < 1 + γ := by linarith
  have hnn_pow : 0 ≤ fun x ↦ (r x) ^ (1 + γ) := fun x ↦ Real.rpow_nonneg (hnn x) (1 + γ)
  have hle : 0 ≤ ∫ x, (r x) ^ (1 + γ) ∂μ₀ := integral_nonneg hnn_pow
  refine lt_of_le_of_ne hle fun hzero ↦ ?_
  have hae_pow : (fun x ↦ (r x) ^ (1 + γ)) =ᵐ[μ₀] 0 :=
    (integral_eq_zero_iff_of_nonneg hnn_pow hrpow).mp hzero.symm
  have hae_r : r =ᵐ[μ₀] 0 := by
    filter_upwards [hae_pow] with x hx
    change (r x) ^ (1 + γ) = 0 at hx
    by_contra hrx
    have hrx_pos : 0 < r x := lt_of_le_of_ne (hnn x) (Ne.symm hrx)
    exact (Real.rpow_pos_of_pos hrx_pos (1 + γ)).ne' hx
  have hint0 : ∫ x, r x ∂μ₀ = 0 := (integral_eq_zero_iff_of_nonneg hnn hint).mpr hae_r
  exact hpos.ne' hint0

/-- Setoid on `positiveCone μ₀ γ` identifying functions that differ by a positive scalar factor. -/
@[expose, instance_reducible]
def projectiveConeSetoid (μ₀ : Measure X) (γ : ℝ) : Setoid (positiveCone μ₀ γ) where
  r a b := projectiveRayRel a.1 b.1
  iseqv := by exact equivalence_projectiveRayRel.comap Subtype.val

attribute [instance] projectiveConeSetoid

@[simp]
theorem projectiveConeSetoid_equiv_iff {μ₀ : Measure X} {γ : ℝ}
    {a b : positiveCone μ₀ γ} :
    a ≈ b ↔ projectiveRayRel a.1 b.1 :=
  Iff.rfl

/-- Projective positive cone `\mathbb{P}\mathcal{M}_{+,γ}`, defined as the quotient of
`positiveCone μ₀ γ` by positive scalar multiplication. -/
@[expose] def ProjectivePositiveCone (μ₀ : Measure X) (γ : ℝ) : Type _ :=
  Quotient (projectiveConeSetoid μ₀ γ)

/-- Quotient projection onto `ProjectivePositiveCone μ₀ γ`. -/
@[expose] def ProjectivePositiveCone.mk {μ₀ : Measure X} {γ : ℝ} (a : positiveCone μ₀ γ) :
    ProjectivePositiveCone μ₀ γ :=
  Quotient.mk (projectiveConeSetoid μ₀ γ) a

/-- Canonical unit-mass normalization `\bar{r} = (∫ r dμ₀)⁻¹ • r` of a function `r : X → ℝ`. -/
@[expose] noncomputable def normalizedRep (μ₀ : Measure X) (r : X → ℝ) : X → ℝ :=
  (∫ x, r x ∂μ₀)⁻¹ • r

theorem normalizedRep_def (μ₀ : Measure X) (r : X → ℝ) :
    normalizedRep μ₀ r = (∫ x, r x ∂μ₀)⁻¹ • r :=
  rfl

@[simp, grind =]
theorem normalizedRep_apply (μ₀ : Measure X) (r : X → ℝ) (x : X) :
    normalizedRep μ₀ r x = (∫ y, r y ∂μ₀)⁻¹ * r x :=
  rfl

/-- Positive scalar rescaling leaves `normalizedRep` unchanged whenever `0 < c`. -/
theorem normalizedRep_smul_of_pos {μ₀ : Measure X} {c : ℝ} {r : X → ℝ}
    (hc : 0 < c) :
    normalizedRep μ₀ (c • r) = normalizedRep μ₀ r := by
  ext x
  simp only [normalizedRep_apply, Pi.smul_apply, smul_eq_mul, integral_const_mul, mul_inv_rev]
  rw [mul_assoc, inv_mul_cancel_left₀ hc.ne']

/-- If `0 < ∫ r dμ₀`, then `normalizedRep μ₀ r` integrates to `1`. -/
theorem integral_normalizedRep_eq_one {μ₀ : Measure X} {r : X → ℝ}
    (hpos : 0 < ∫ x, r x ∂μ₀) :
    ∫ x, normalizedRep μ₀ r x ∂μ₀ = 1 := by
  simp only [normalizedRep_apply, integral_const_mul]
  exact inv_mul_cancel₀ hpos.ne'

/-- Normalizing a member of `positiveCone μ₀ γ` yields a member of `positiveCone μ₀ γ`. -/
theorem normalizedRep_mem_positiveCone {μ₀ : Measure X} {γ : ℝ} {r : X → ℝ}
    (hr : r ∈ positiveCone μ₀ γ) :
    normalizedRep μ₀ r ∈ positiveCone μ₀ γ :=
  smul_mem_positiveCone (inv_pos.mpr hr.2.2.1) hr

private theorem normalizedRep_congr_cone {μ₀ : Measure X} {γ : ℝ}
    (a b : positiveCone μ₀ γ) (hab : a ≈ b) :
    normalizedRep μ₀ a.1 = normalizedRep μ₀ b.1 := by
  rcases hab with ⟨c, hc, hEq⟩
  rw [hEq, normalizedRep_smul_of_pos hc]

/-- Canonical unit-mass representative `\bar{r} : X → ℝ` associated with a projective ray
`q ∈ ProjectivePositiveCone μ₀ γ`. -/
@[expose] noncomputable def ProjectivePositiveCone.toNormalized {μ₀ : Measure X} {γ : ℝ}
    (q : ProjectivePositiveCone μ₀ γ) : X → ℝ :=
  Quotient.liftOn q (fun a ↦ normalizedRep μ₀ a.1) (by exact normalizedRep_congr_cone)

@[simp]
theorem ProjectivePositiveCone.toNormalized_mk {μ₀ : Measure X} {γ : ℝ}
    (a : positiveCone μ₀ γ) :
    ProjectivePositiveCone.toNormalized
        (Quotient.mk (projectiveConeSetoid μ₀ γ) a : ProjectivePositiveCone μ₀ γ) =
      normalizedRep μ₀ a.1 :=
  rfl

/-- Every projective class representative `q.toNormalized` belongs to `positiveCone μ₀ γ`. -/
theorem ProjectivePositiveCone.toNormalized_mem_positiveCone {μ₀ : Measure X} {γ : ℝ}
    (q : ProjectivePositiveCone μ₀ γ) :
    q.toNormalized ∈ positiveCone μ₀ γ :=
  Quotient.inductionOn q fun a ↦ normalizedRep_mem_positiveCone a.2

/-- Every projective class representative `q.toNormalized` integrates to `1`. -/
theorem ProjectivePositiveCone.integral_toNormalized_eq_one {μ₀ : Measure X} {γ : ℝ}
    (q : ProjectivePositiveCone μ₀ γ) :
    ∫ x, q.toNormalized x ∂μ₀ = 1 :=
  Quotient.inductionOn q fun a ↦ integral_normalizedRep_eq_one (mem_positiveCone_iff.mp a.2).2.2.1

/-- Passing to the canonical unit-mass representative is injective on `ProjectivePositiveCone`. -/
theorem ProjectivePositiveCone.toNormalized_injective {μ₀ : Measure X} {γ : ℝ} :
    Function.Injective (@ProjectivePositiveCone.toNormalized X _ μ₀ γ) := by
  intro q₁ q₂
  refine Quotient.inductionOn₂ q₁ q₂ fun a b hEq ↦ Quotient.sound ?_
  have ha_pos : 0 < ∫ x, a.1 x ∂μ₀ := (mem_positiveCone_iff.mp a.2).2.2.1
  have hb_pos : 0 < ∫ x, b.1 x ∂μ₀ := (mem_positiveCone_iff.mp b.2).2.2.1
  refine ⟨(∫ x, b.1 x ∂μ₀) / ∫ x, a.1 x ∂μ₀, div_pos hb_pos ha_pos, ?_⟩
  ext x
  have hx := congr_fun hEq x
  simp only [toNormalized_mk, normalizedRep_apply] at hx
  calc
    b.1 x = (∫ y, b.1 y ∂μ₀) * ((∫ y, b.1 y ∂μ₀)⁻¹ * b.1 x) :=
      (mul_inv_cancel_left₀ hb_pos.ne' (b.1 x)).symm
    _ = (∫ y, b.1 y ∂μ₀) * ((∫ y, a.1 y ∂μ₀)⁻¹ * a.1 x) := by rw [hx]
    _ = ((∫ y, b.1 y ∂μ₀) / ∫ y, a.1 y ∂μ₀) * a.1 x := by rw [div_eq_mul_inv, mul_assoc]

/-- Projective power functional `\mathcal{J}_γ([r]) = ∫ (\bar{r})^(1 + γ) dμ₀` on
`ProjectivePositiveCone μ₀ γ`. -/
@[expose] noncomputable def projectivePower (μ₀ : Measure X) (γ : ℝ)
    (q : ProjectivePositiveCone μ₀ γ) : ℝ :=
  ∫ x, (q.toNormalized x) ^ (1 + γ) ∂μ₀

theorem projectivePower_def (μ₀ : Measure X) (γ : ℝ) (q : ProjectivePositiveCone μ₀ γ) :
    projectivePower μ₀ γ q = ∫ x, (q.toNormalized x) ^ (1 + γ) ∂μ₀ :=
  rfl

/-- Ratio formula `\mathcal{J}_γ([r]) = (∫ r^(1 + γ) dμ₀) / (∫ r dμ₀)^(1 + γ)` for the projective
power functional evaluated on a cone representative `r`. -/
@[simp]
theorem projectivePower_mk_eq_ratio {μ₀ : Measure X} {γ : ℝ}
    (a : positiveCone μ₀ γ) :
    projectivePower μ₀ γ
        (Quotient.mk (projectiveConeSetoid μ₀ γ) a : ProjectivePositiveCone μ₀ γ) =
      (∫ x, (a.1 x) ^ (1 + γ) ∂μ₀) / (∫ x, a.1 x ∂μ₀) ^ (1 + γ) := by
  have ha_mem := mem_positiveCone_iff.mp a.2
  have ha_pos : 0 < ∫ x, a.1 x ∂μ₀ := ha_mem.2.2.1
  have hfun : (fun x ↦ (normalizedRep μ₀ a.1 x) ^ (1 + γ)) =
      fun x ↦ ((∫ y, a.1 y ∂μ₀) ^ (1 + γ))⁻¹ * (a.1 x) ^ (1 + γ) := by
    ext x
    rw [normalizedRep_apply, Real.mul_rpow (inv_nonneg.mpr ha_pos.le) (ha_mem.1 x),
      Real.inv_rpow ha_pos.le]
  change ∫ x, (normalizedRep μ₀ a.1 x) ^ (1 + γ) ∂μ₀ = _
  rw [hfun, integral_const_mul, inv_mul_eq_div]

/-- For `-1 < γ`, the projective power functional is strictly positive everywhere on
`ProjectivePositiveCone μ₀ γ`. -/
theorem projectivePower_pos {μ₀ : Measure X} {γ : ℝ} (hγ : -1 < γ)
    (q : ProjectivePositiveCone μ₀ γ) :
    0 < projectivePower μ₀ γ q :=
  integral_rpow_pos_of_mem_positiveCone hγ q.toNormalized_mem_positiveCone

/-- Projective Shannon functional `\mathcal{S}_0([r]) = -∫ \bar{r} \log \bar{r} dμ₀` on
`ProjectivePositiveCone μ₀ γ`. -/
@[expose] noncomputable def projectiveShannon (μ₀ : Measure X) {γ : ℝ}
    (q : ProjectivePositiveCone μ₀ γ) : ℝ :=
  -∫ x, q.toNormalized x * Real.log (q.toNormalized x) ∂μ₀

theorem projectiveShannon_def (μ₀ : Measure X) {γ : ℝ}
    (q : ProjectivePositiveCone μ₀ γ) :
    projectiveShannon μ₀ q = -∫ x, q.toNormalized x * Real.log (q.toNormalized x) ∂μ₀ :=
  rfl

@[simp]
theorem projectiveShannon_mk {μ₀ : Measure X} {γ : ℝ} (a : positiveCone μ₀ γ) :
    projectiveShannon μ₀
        (Quotient.mk (projectiveConeSetoid μ₀ γ) a : ProjectivePositiveCone μ₀ γ) =
      -∫ x, normalizedRep μ₀ a.1 x * Real.log (normalizedRep μ₀ a.1 x) ∂μ₀ :=
  rfl

/-! ### Moment constraints and normalization-section equivalence -/

/-- Projective expectation `\mathbb{E}_{[r]}[T]_j = ∫ T_j \bar{r} dμ₀` of a vector of moment
statistics `T : X → (Fin m → ℝ)` with respect to a projective class `q`. -/
@[expose] noncomputable def projectiveExpectation (μ₀ : Measure X) {γ : ℝ} {m : ℕ}
    (T : X → (Fin m → ℝ)) (q : ProjectivePositiveCone μ₀ γ) (j : Fin m) : ℝ :=
  ∫ x, T x j * q.toNormalized x ∂μ₀

theorem projectiveExpectation_def (μ₀ : Measure X) {γ : ℝ} {m : ℕ}
    (T : X → (Fin m → ℝ)) (q : ProjectivePositiveCone μ₀ γ) (j : Fin m) :
    projectiveExpectation μ₀ T q j = ∫ x, T x j * q.toNormalized x ∂μ₀ :=
  rfl

/-- Ratio formula `\mathbb{E}_{[r]}[T]_j = (∫ T_j r dμ₀) / (∫ r dμ₀)` for projective
expectations. -/
@[simp]
theorem projectiveExpectation_mk_eq_ratio {μ₀ : Measure X} {γ : ℝ} {m : ℕ}
    (T : X → (Fin m → ℝ)) (a : positiveCone μ₀ γ) (j : Fin m) :
    projectiveExpectation μ₀ T
        (Quotient.mk (projectiveConeSetoid μ₀ γ) a : ProjectivePositiveCone μ₀ γ) j =
      (∫ x, T x j * a.1 x ∂μ₀) / ∫ x, a.1 x ∂μ₀ := by
  have hfun : (fun x ↦ T x j * normalizedRep μ₀ a.1 x) =
      fun x ↦ (∫ y, a.1 y ∂μ₀)⁻¹ * (T x j * a.1 x) := by
    ext x
    simp only [normalizedRep_apply]
    ring
  change ∫ x, T x j * normalizedRep μ₀ a.1 x ∂μ₀ = _
  rw [hfun, integral_const_mul, inv_mul_eq_div]

/-- Projective moment-constrained feasible set `\widetilde{\mathcal{C}}_{τ,γ}` consisting of
projective rays whose normalized representative has integrable `|T_j|`-moments and expectation
`τ`. -/
@[expose] def projectiveFeasibleSet (μ₀ : Measure X) (γ : ℝ) {m : ℕ}
    (T : X → (Fin m → ℝ)) (τ : Fin m → ℝ) : Set (ProjectivePositiveCone μ₀ γ) :=
  { q | (∀ j, Integrable (fun x ↦ |T x j| * q.toNormalized x) μ₀) ∧
      projectiveExpectation μ₀ T q = τ }

theorem projectiveFeasibleSet_def (μ₀ : Measure X) (γ : ℝ) {m : ℕ}
    (T : X → (Fin m → ℝ)) (τ : Fin m → ℝ) :
    projectiveFeasibleSet μ₀ γ T τ =
      { q | (∀ j, Integrable (fun x ↦ |T x j| * q.toNormalized x) μ₀) ∧
          projectiveExpectation μ₀ T q = τ } :=
  rfl

@[grind =]
theorem mem_projectiveFeasibleSet_iff {μ₀ : Measure X} {γ : ℝ} {m : ℕ}
    {T : X → (Fin m → ℝ)} {τ : Fin m → ℝ} {q : ProjectivePositiveCone μ₀ γ} :
    q ∈ projectiveFeasibleSet μ₀ γ T τ ↔
      (∀ j, Integrable (fun x ↦ |T x j| * q.toNormalized x) μ₀) ∧
        projectiveExpectation μ₀ T q = τ :=
  Iff.rfl

/-- Normalized moment-constrained feasible section `\mathcal{C}_{τ,γ}` of unit-mass densities in
`positiveCone μ₀ γ` with integrable `|T_j|`-moments and moment vector `τ`. -/
@[expose] def feasibleSection (μ₀ : Measure X) (γ : ℝ) {m : ℕ}
    (T : X → (Fin m → ℝ)) (τ : Fin m → ℝ) : Set (X → ℝ) :=
  { p | p ∈ positiveCone μ₀ γ ∧ (∫ x, p x ∂μ₀ = 1) ∧
      (∀ j, Integrable (fun x ↦ |T x j| * p x) μ₀) ∧
      (fun j ↦ ∫ x, T x j * p x ∂μ₀) = τ }

theorem feasibleSection_def (μ₀ : Measure X) (γ : ℝ) {m : ℕ}
    (T : X → (Fin m → ℝ)) (τ : Fin m → ℝ) :
    feasibleSection μ₀ γ T τ =
      { p | p ∈ positiveCone μ₀ γ ∧ (∫ x, p x ∂μ₀ = 1) ∧
          (∀ j, Integrable (fun x ↦ |T x j| * p x) μ₀) ∧
          (fun j ↦ ∫ x, T x j * p x ∂μ₀) = τ } :=
  rfl

@[grind =]
theorem mem_feasibleSection_iff {μ₀ : Measure X} {γ : ℝ} {m : ℕ}
    {T : X → (Fin m → ℝ)} {τ : Fin m → ℝ} {p : X → ℝ} :
    p ∈ feasibleSection μ₀ γ T τ ↔
      p ∈ positiveCone μ₀ γ ∧ (∫ x, p x ∂μ₀ = 1) ∧
        (∀ j, Integrable (fun x ↦ |T x j| * p x) μ₀) ∧
        (fun j ↦ ∫ x, T x j * p x ∂μ₀) = τ :=
  Iff.rfl

/-- Every density in `feasibleSection μ₀ γ T τ` belongs to `positiveCone μ₀ γ`. -/
theorem feasibleSection_subset_positiveCone {μ₀ : Measure X} {γ : ℝ} {m : ℕ}
    {T : X → (Fin m → ℝ)} {τ : Fin m → ℝ} :
    feasibleSection μ₀ γ T τ ⊆ positiveCone μ₀ γ :=
  fun _ hp ↦ hp.1

/-- Convex combinations of integrable nonnegative functions preserve integrability of `(1 + γ)`-th
powers for every `-1 < γ`. -/
theorem convex_positiveCone_unitMass {μ₀ : Measure X} {γ : ℝ} (hγ : -1 < γ) :
    Convex ℝ { p : X → ℝ | p ∈ positiveCone μ₀ γ ∧ ∫ x, p x ∂μ₀ = 1 } := by
  rintro p₁ ⟨hp₁, hp₁_int1⟩ p₂ ⟨hp₂, hp₂_int1⟩ a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab
    subst hab
    simpa only [zero_smul, one_smul, zero_add] using ⟨hp₂, hp₂_int1⟩
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp only [add_zero] at hab
    subst hab
    simpa only [one_smul, zero_smul, add_zero] using ⟨hp₁, hp₁_int1⟩
  have h1γ : 0 < 1 + γ := by linarith
  have hp_nn : ∀ x, 0 ≤ (a • p₁ + b • p₂) x :=
    fun x ↦ add_nonneg (mul_nonneg ha (hp₁.1 x)) (mul_nonneg hb (hp₂.1 x))
  have hp_int : Integrable (a • p₁ + b • p₂) μ₀ := (hp₁.2.1.smul a).add (hp₂.2.1.smul b)
  have hp_mass : ∫ x, (a • p₁ + b • p₂) x ∂μ₀ = 1 := by
    change ∫ x, (a * p₁ x + b * p₂ x) ∂μ₀ = 1
    rw [integral_add (hp₁.2.1.const_mul a) (hp₂.2.1.const_mul b),
      integral_const_mul, integral_const_mul, hp₁_int1, hp₂_int1, mul_one, mul_one, hab]
  have hp_rpow : Integrable (fun x ↦ ((a • p₁ + b • p₂) x) ^ (1 + γ)) μ₀ := by
    have hcont : Continuous (fun t : ℝ ↦ t ^ (1 + γ)) :=
      continuous_id.rpow_const fun _ ↦ Or.inr h1γ.le
    have hmeas : AEStronglyMeasurable (fun x ↦ ((a • p₁ + b • p₂) x) ^ (1 + γ)) μ₀ :=
      hcont.comp_aestronglyMeasurable hp_int.aestronglyMeasurable
    refine (hp₁.2.2.2.add hp₂.2.2.2).mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
    have hle_max : (a • p₁ + b • p₂) x ≤ max (p₁ x) (p₂ x) := by
      calc
        a * p₁ x + b * p₂ x ≤ a * max (p₁ x) (p₂ x) + b * max (p₁ x) (p₂ x) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
        _ = (a + b) * max (p₁ x) (p₂ x) := (add_mul a b _).symm
        _ = max (p₁ x) (p₂ x) := by rw [hab, one_mul]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hp_nn x) (1 + γ))]
    calc
      ((a • p₁ + b • p₂) x) ^ (1 + γ) ≤ (max (p₁ x) (p₂ x)) ^ (1 + γ) :=
        Real.rpow_le_rpow (hp_nn x) hle_max h1γ.le
      _ ≤ (p₁ x) ^ (1 + γ) + (p₂ x) ^ (1 + γ) := by
        rcases le_total (p₁ x) (p₂ x) with h12 | h21
        · rw [max_eq_right h12]
          exact le_add_of_nonneg_left (Real.rpow_nonneg (hp₁.1 x) (1 + γ))
        · rw [max_eq_left h21]
          exact le_add_of_nonneg_right (Real.rpow_nonneg (hp₂.1 x) (1 + γ))
  exact ⟨⟨hp_nn, hp_int, hp_mass ▸ one_pos, hp_rpow⟩, hp_mass⟩

/-- For `-1 < γ`, the moment-constrained feasible section `feasibleSection μ₀ γ T τ` is convex. -/
theorem convex_feasibleSection {μ₀ : Measure X} {γ : ℝ} {m : ℕ}
    {T : X → (Fin m → ℝ)} {τ : Fin m → ℝ} (hγ : -1 < γ) :
    Convex ℝ (feasibleSection μ₀ γ T τ) := by
  rintro p₁ ⟨hp₁, hp₁_int1, hp₁_abs, hp₁_mom⟩ p₂ ⟨hp₂, hp₂_int1, hp₂_abs, hp₂_mom⟩ a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab
    subst hab
    simpa only [zero_smul, one_smul, zero_add] using ⟨hp₂, hp₂_int1, hp₂_abs, hp₂_mom⟩
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp only [add_zero] at hab
    subst hab
    simpa only [one_smul, zero_smul, add_zero] using ⟨hp₁, hp₁_int1, hp₁_abs, hp₁_mom⟩
  obtain ⟨hp_cone, hp_mass⟩ :=
    convex_positiveCone_unitMass hγ ⟨hp₁, hp₁_int1⟩ ⟨hp₂, hp₂_int1⟩ ha hb hab
  refine ⟨hp_cone, hp_mass, ?_, ?_⟩
  · intro j
    have hfun : (fun x ↦ |T x j| * (a • p₁ + b • p₂) x) =
        fun x ↦ a * (|T x j| * p₁ x) + b * (|T x j| * p₂ x) := by
      ext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hfun]
    exact ((hp₁_abs j).const_mul a).add ((hp₂_abs j).const_mul b)
  · ext j
    have hτ₁ : ∫ x, T x j * p₁ x ∂μ₀ = τ j := congr_fun hp₁_mom j
    have hτ₂ : ∫ x, T x j * p₂ x ∂μ₀ = τ j := congr_fun hp₂_mom j
    rcases Classical.em (Integrable (fun x ↦ T x j * p₁ x) μ₀) with h1 | h1
    · rcases Classical.em (Integrable (fun x ↦ T x j * p₂ x) μ₀) with h2 | h2
      · have hfun : (fun x ↦ T x j * (a • p₁ + b • p₂) x) =
            fun x ↦ a * (T x j * p₁ x) + b * (T x j * p₂ x) := by
          ext x
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [hfun, integral_add (h1.const_mul a) (h2.const_mul b),
          integral_const_mul, integral_const_mul, hτ₁, hτ₂, ← add_mul, hab, one_mul]
      · have hτ0 : τ j = 0 := by rw [← hτ₂, integral_undef h2]
        have hnot : ¬ Integrable (fun x ↦ T x j * (a • p₁ + b • p₂) x) μ₀ := fun hsum ↦ by
          have hsub : Integrable
              (fun x ↦ b⁻¹ * (T x j * (a • p₁ + b • p₂) x - a * (T x j * p₁ x))) μ₀ :=
            (hsum.sub (h1.const_mul a)).const_mul b⁻¹
          refine h2 (hsub.congr (Filter.Eventually.of_forall fun x ↦ ?_))
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          calc
            b⁻¹ * (T x j * (a * p₁ x + b * p₂ x) - a * (T x j * p₁ x))
                = b⁻¹ * (b * (T x j * p₂ x)) := by ring
            _ = T x j * p₂ x := inv_mul_cancel_left₀ hb_pos.ne' _
        rw [integral_undef hnot, hτ0]
    · have hτ0 : τ j = 0 := by rw [← hτ₁, integral_undef h1]
      have hnot : ¬ Integrable (fun x ↦ T x j * (a • p₁ + b • p₂) x) μ₀ := fun hsum ↦ by
        have hratio : AEStronglyMeasurable
            (fun x ↦ p₁ x / (a * p₁ x + b * p₂ x)) μ₀ :=
          (hp₁.2.1.aemeasurable.div hp_cone.2.1.aemeasurable).aestronglyMeasurable
        have hprod : AEStronglyMeasurable
            (fun x ↦ T x j * (a • p₁ + b • p₂) x * (p₁ x / (a * p₁ x + b * p₂ x))) μ₀ :=
          hsum.aestronglyMeasurable.mul hratio
        have hmeas1 : AEStronglyMeasurable (fun x ↦ T x j * p₁ x) μ₀ := by
          refine hprod.congr (Filter.Eventually.of_forall fun x ↦ ?_)
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rcases (hp₁.1 x).eq_or_lt' with hp10 | hp1_pos
          · simp [hp10]
          · have hden_pos : 0 < a * p₁ x + b * p₂ x :=
              add_pos_of_pos_of_nonneg (mul_pos ha_pos hp1_pos) (mul_nonneg hb (hp₂.1 x))
            calc
              T x j * (a * p₁ x + b * p₂ x) * (p₁ x / (a * p₁ x + b * p₂ x))
                  = T x j * ((a * p₁ x + b * p₂ x) * (p₁ x / (a * p₁ x + b * p₂ x))) := by ring
              _ = T x j * p₁ x := by rw [mul_div_cancel₀ _ hden_pos.ne']
        refine h1 ((hp₁_abs j).mono' hmeas1 (Filter.Eventually.of_forall fun x ↦ ?_))
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp₁.1 x)]
      rw [integral_undef hnot, hτ0]

private theorem toNormalized_mem_feasibleSection {μ₀ : Measure X} {γ : ℝ} {m : ℕ}
    {T : X → (Fin m → ℝ)} {τ : Fin m → ℝ} {q : ProjectivePositiveCone μ₀ γ}
    (hq : q ∈ projectiveFeasibleSet μ₀ γ T τ) :
    q.toNormalized ∈ feasibleSection μ₀ γ T τ :=
  ⟨q.toNormalized_mem_positiveCone, q.integral_toNormalized_eq_one, hq.1, hq.2⟩

private theorem mk_mem_projectiveFeasibleSet_of_feasibleSection {μ₀ : Measure X} {γ : ℝ} {m : ℕ}
    {T : X → (Fin m → ℝ)} {τ : Fin m → ℝ} {p : X → ℝ}
    (hp : p ∈ feasibleSection μ₀ γ T τ) :
    ProjectivePositiveCone.mk ⟨p, (mem_feasibleSection_iff.mp hp).1⟩ ∈
      projectiveFeasibleSet μ₀ γ T τ := by
  have hp_mem := mem_feasibleSection_iff.mp hp
  have hnorm : normalizedRep μ₀ p = p := by
    ext x
    simp [normalizedRep_apply, hp_mem.2.1]
  refine ⟨fun j ↦ ?_, ?_⟩
  · change Integrable (fun x ↦ |T x j| * normalizedRep μ₀ p x) μ₀
    rw [hnorm]
    exact hp_mem.2.2.1 j
  · ext j
    change ∫ x, T x j * normalizedRep μ₀ p x ∂μ₀ = τ j
    rw [hnorm]
    exact congr_fun hp_mem.2.2.2 j

private theorem normalizationSection_left_inv {μ₀ : Measure X} {γ : ℝ} {m : ℕ}
    {T : X → (Fin m → ℝ)} {τ : Fin m → ℝ}
    (q : projectiveFeasibleSet μ₀ γ T τ) :
    (⟨ProjectivePositiveCone.mk ⟨q.1.toNormalized, q.1.toNormalized_mem_positiveCone⟩,
      mk_mem_projectiveFeasibleSet_of_feasibleSection (toNormalized_mem_feasibleSection q.2)⟩ :
        projectiveFeasibleSet μ₀ γ T τ) = q := by
  apply Subtype.ext
  apply ProjectivePositiveCone.toNormalized_injective
  ext x
  change normalizedRep μ₀ q.1.toNormalized x = q.1.toNormalized x
  simp [normalizedRep_apply, q.1.integral_toNormalized_eq_one]

private theorem normalizationSection_right_inv {μ₀ : Measure X} {γ : ℝ} {m : ℕ}
    {T : X → (Fin m → ℝ)} {τ : Fin m → ℝ}
    (p : feasibleSection μ₀ γ T τ) :
    (⟨(ProjectivePositiveCone.mk ⟨p.1, (mem_feasibleSection_iff.mp p.2).1⟩).toNormalized,
      toNormalized_mem_feasibleSection (mk_mem_projectiveFeasibleSet_of_feasibleSection p.2)⟩ :
        feasibleSection μ₀ γ T τ) = p := by
  apply Subtype.ext
  ext x
  change normalizedRep μ₀ p.1 x = p.1 x
  simp [normalizedRep_apply, (mem_feasibleSection_iff.mp p.2).2.1]

/-- Normalization-section equivalence `N : \widetilde{\mathcal{C}}_{τ,γ} ≃ \mathcal{C}_{τ,γ}`
sending each projective feasible ray `[r]` to its unique unit-mass representative `\bar{r}`. -/
@[expose] noncomputable def normalizationSectionEquiv (μ₀ : Measure X) (γ : ℝ) {m : ℕ}
    (T : X → (Fin m → ℝ)) (τ : Fin m → ℝ) :
    projectiveFeasibleSet μ₀ γ T τ ≃ feasibleSection μ₀ γ T τ where
  toFun q := ⟨q.1.toNormalized, by exact toNormalized_mem_feasibleSection q.2⟩
  invFun p :=
    ⟨ProjectivePositiveCone.mk ⟨p.1, (mem_feasibleSection_iff.mp p.2).1⟩,
      by exact mk_mem_projectiveFeasibleSet_of_feasibleSection p.2⟩
  left_inv := by exact normalizationSection_left_inv
  right_inv := by exact normalizationSection_right_inv

@[simp]
theorem normalizationSectionEquiv_apply_coe {μ₀ : Measure X} {γ : ℝ} {m : ℕ}
    {T : X → (Fin m → ℝ)} {τ : Fin m → ℝ} (q : projectiveFeasibleSet μ₀ γ T τ) :
    (normalizationSectionEquiv μ₀ γ T τ q : X → ℝ) = q.1.toNormalized :=
  rfl

@[simp]
theorem normalizationSectionEquiv_symm_apply_coe {μ₀ : Measure X} {γ : ℝ} {m : ℕ}
    {T : X → (Fin m → ℝ)} {τ : Fin m → ℝ} (p : feasibleSection μ₀ γ T τ) :
    ((normalizationSectionEquiv μ₀ γ T τ).symm p : ProjectivePositiveCone μ₀ γ) =
      ProjectivePositiveCone.mk ⟨p.1, (mem_feasibleSection_iff.mp p.2).1⟩ :=
  rfl

/-- Bijectivity of the normalization-section map `N : \widetilde{\mathcal{C}}_{τ,γ} →
\mathcal{C}_{τ,γ}`. -/
theorem bijective_normalizationSectionEquiv (μ₀ : Measure X) (γ : ℝ) {m : ℕ}
    (T : X → (Fin m → ℝ)) (τ : Fin m → ℝ) :
    Function.Bijective (normalizationSectionEquiv μ₀ γ T τ) :=
  (normalizationSectionEquiv μ₀ γ T τ).bijective

/-- Evaluating `projectivePower` on `q ∈ \widetilde{\mathcal{C}}_{τ,γ}` coincides with the
`(1 + γ)`-th power integral of its image `N(q) ∈ \mathcal{C}_{τ,γ}`. -/
theorem projectivePower_eq_integral_normalizationSection {μ₀ : Measure X} {γ : ℝ} {m : ℕ}
    {T : X → (Fin m → ℝ)} {τ : Fin m → ℝ} (q : projectiveFeasibleSet μ₀ γ T τ) :
    projectivePower μ₀ γ q.1 =
      ∫ x, ((normalizationSectionEquiv μ₀ γ T τ q : X → ℝ) x) ^ (1 + γ) ∂μ₀ :=
  rfl

/-- For every real-valued transform `F : ℝ → ℝ`, the set of objective values `F(\mathcal{J}_γ([r]))`
over `\widetilde{\mathcal{C}}_{τ,γ}` equals the set of values `F(∫ p^(1 + γ) dμ₀)` over
`\mathcal{C}_{τ,γ}`. -/
theorem image_projectiveFeasibleSet_eq_image_feasibleSection (μ₀ : Measure X) (γ : ℝ) {m : ℕ}
    (T : X → (Fin m → ℝ)) (τ : Fin m → ℝ) (F : ℝ → ℝ) :
    (fun q : ProjectivePositiveCone μ₀ γ ↦ F (projectivePower μ₀ γ q)) ''
        projectiveFeasibleSet μ₀ γ T τ =
      (fun p : X → ℝ ↦ F (∫ x, (p x) ^ (1 + γ) ∂μ₀)) '' feasibleSection μ₀ γ T τ := by
  ext y
  simp only [Set.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨(normalizationSectionEquiv μ₀ γ T τ ⟨q, hq⟩).1,
      (normalizationSectionEquiv μ₀ γ T τ ⟨q, hq⟩).2, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    let q := (normalizationSectionEquiv μ₀ γ T τ).symm ⟨p, hp⟩
    refine ⟨q.1, q.2, ?_⟩
    have hEq : (normalizationSectionEquiv μ₀ γ T τ q : X → ℝ) = p :=
      congrArg Subtype.val ((normalizationSectionEquiv μ₀ γ T τ).apply_symm_apply ⟨p, hp⟩)
    rw [projectivePower_eq_integral_normalizationSection q, hEq]

/-- Unconditional supremum equivalence between projective optimization over
`\widetilde{\mathcal{C}}_{τ,γ}` and normalized optimization over `\mathcal{C}_{τ,γ}` for every
function `F : ℝ → ℝ`. -/
theorem sSup_image_projectiveFeasibleSet_eq (μ₀ : Measure X) (γ : ℝ) {m : ℕ}
    (T : X → (Fin m → ℝ)) (τ : Fin m → ℝ) (F : ℝ → ℝ) :
    sSup ((fun q : ProjectivePositiveCone μ₀ γ ↦ F (projectivePower μ₀ γ q)) ''
        projectiveFeasibleSet μ₀ γ T τ) =
      sSup ((fun p : X → ℝ ↦ F (∫ x, (p x) ^ (1 + γ) ∂μ₀)) ''
        feasibleSection μ₀ γ T τ) :=
  congrArg sSup (image_projectiveFeasibleSet_eq_image_feasibleSection μ₀ γ T τ F)

/-- A projective ray `q` maximizes `F(\mathcal{J}_γ(q))` over `\widetilde{\mathcal{C}}_{τ,γ}` if and
only if its unit-mass representative `q.toNormalized` maximizes `F(∫ p^(1 + γ) dμ₀)` over
`\mathcal{C}_{τ,γ}`. -/
theorem mem_argmaxSet_projectiveFeasibleSet_iff {μ₀ : Measure X} {γ : ℝ} {m : ℕ}
    {T : X → (Fin m → ℝ)} {τ : Fin m → ℝ} {F : ℝ → ℝ} {q : ProjectivePositiveCone μ₀ γ} :
    q ∈ argmaxSet (projectiveFeasibleSet μ₀ γ T τ) (fun r ↦ F (projectivePower μ₀ γ r)) ↔
      q.toNormalized ∈ argmaxSet (feasibleSection μ₀ γ T τ)
        (fun p ↦ F (∫ x, (p x) ^ (1 + γ) ∂μ₀)) := by
  simp only [mem_argmaxSet_iff]
  constructor
  · rintro ⟨hq, hmax⟩
    refine ⟨toNormalized_mem_feasibleSection hq, fun p hp ↦ ?_⟩
    let q' := (normalizationSectionEquiv μ₀ γ T τ).symm ⟨p, hp⟩
    have hEq : (normalizationSectionEquiv μ₀ γ T τ q' : X → ℝ) = p :=
      congrArg Subtype.val ((normalizationSectionEquiv μ₀ γ T τ).apply_symm_apply ⟨p, hp⟩)
    simpa only [projectivePower_eq_integral_normalizationSection q', hEq, projectivePower_def]
      using hmax q'.1 q'.2
  · rintro ⟨hp, hmax⟩
    have hq : q ∈ projectiveFeasibleSet μ₀ γ T τ := ⟨hp.2.2.1, hp.2.2.2⟩
    refine ⟨hq, fun r hr ↦ ?_⟩
    exact hmax r.toNormalized (toNormalized_mem_feasibleSection hr)

/-- One-to-one correspondence of global maximizers under `normalizationSectionEquiv`: the subtype
maximizer set on `\widetilde{\mathcal{C}}_{τ,γ}` maps onto the subtype maximizer set on
`\mathcal{C}_{τ,γ}`, and `toNormalized` maps the projective maximizer set onto the section maximizer
set. -/
theorem normalizationSectionEquiv_image_argmaxSet (μ₀ : Measure X) (γ : ℝ) {m : ℕ}
    (T : X → (Fin m → ℝ)) (τ : Fin m → ℝ) (F : ℝ → ℝ) :
    ProjectivePositiveCone.toNormalized ''
        argmaxSet (projectiveFeasibleSet μ₀ γ T τ) (fun r ↦ F (projectivePower μ₀ γ r)) =
      argmaxSet (feasibleSection μ₀ γ T τ) (fun p ↦ F (∫ x, (p x) ^ (1 + γ) ∂μ₀)) := by
  ext p
  simp only [Set.mem_image, mem_argmaxSet_projectiveFeasibleSet_iff]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact hq
  · intro hp
    let q := (normalizationSectionEquiv μ₀ γ T τ).symm ⟨p, hp.1⟩
    have hEq : q.1.toNormalized = p :=
      congrArg Subtype.val ((normalizationSectionEquiv μ₀ γ T τ).apply_symm_apply ⟨p, hp.1⟩)
    exact ⟨q.1, hEq.symm ▸ hp, hEq⟩

end ProjectiveCone

/-! ### Admissible projective entropies and standard entropy transforms -/

section AdmissibleTransforms

/-- Strict monotonicity condition defining a `γ`-admissible entropy transform `F : ℝ → ℝ` on
`(0, ∞)`: strictly decreasing when `γ > 0` and strictly increasing when `-1 < γ < 0`. -/
@[expose] def IsAdmissibleTransform (γ : ℝ) (F : ℝ → ℝ) : Prop :=
  (0 < γ → StrictAntiOn F (Set.Ioi 0)) ∧ (-1 < γ ∧ γ < 0 → StrictMonoOn F (Set.Ioi 0))

theorem isAdmissibleTransform_def (γ : ℝ) (F : ℝ → ℝ) :
    IsAdmissibleTransform γ F =
      ((0 < γ → StrictAntiOn F (Set.Ioi 0)) ∧ (-1 < γ ∧ γ < 0 → StrictMonoOn F (Set.Ioi 0))) :=
  rfl

@[grind =]
theorem isAdmissibleTransform_iff {γ : ℝ} {F : ℝ → ℝ} :
    IsAdmissibleTransform γ F ↔
      (0 < γ → StrictAntiOn F (Set.Ioi 0)) ∧ (-1 < γ ∧ γ < 0 → StrictMonoOn F (Set.Ioi 0)) :=
  Iff.rfl

/-- Tsallis entropy transform `F_γ(u) = (1 - u) / γ`. -/
@[expose] noncomputable def tsallisTransform (γ u : ℝ) : ℝ := (1 - u) / γ

theorem tsallisTransform_def (γ u : ℝ) : tsallisTransform γ u = (1 - u) / γ := rfl

@[simp, grind =]
theorem tsallisTransform_apply (γ u : ℝ) : tsallisTransform γ u = (1 - u) / γ := rfl

/-- Rényi entropy transform `F_γ(u) = -(1 / γ) * log u`. -/
@[expose] noncomputable def renyiTransform (γ u : ℝ) : ℝ := -(1 / γ) * Real.log u

theorem renyiTransform_def (γ u : ℝ) : renyiTransform γ u = -(1 / γ) * Real.log u := rfl

@[simp, grind =]
theorem renyiTransform_apply (γ u : ℝ) : renyiTransform γ u = -(1 / γ) * Real.log u := rfl

/-- Logarithmic gamma score transform `F_γ(u) = -(1 / (γ * (1 + γ))) * log u`. -/
@[expose] noncomputable def logGammaTransform (γ u : ℝ) : ℝ := -(1 / (γ * (1 + γ))) * Real.log u

theorem logGammaTransform_def (γ u : ℝ) :
    logGammaTransform γ u = -(1 / (γ * (1 + γ))) * Real.log u := rfl

@[simp, grind =]
theorem logGammaTransform_apply (γ u : ℝ) :
    logGammaTransform γ u = -(1 / (γ * (1 + γ))) * Real.log u := rfl

/-- Diagonal Hölder composite score transform `F(u) = -u` for `γ > 0`. -/
@[expose] def holderScoreTransform (u : ℝ) : ℝ := -u

theorem holderScoreTransform_def (u : ℝ) : holderScoreTransform u = -u := rfl

@[simp, grind =]
theorem holderScoreTransform_apply (u : ℝ) : holderScoreTransform u = -u := rfl

/-- Reverse-Hölder generalized score transform `F(u) = -u⁻¹` for `-1 < γ < 0`. -/
@[expose] noncomputable def reverseHolderTransform (u : ℝ) : ℝ := -u⁻¹

theorem reverseHolderTransform_def (u : ℝ) : reverseHolderTransform u = -u⁻¹ := rfl

@[simp, grind =]
theorem reverseHolderTransform_apply (u : ℝ) : reverseHolderTransform u = -u⁻¹ := rfl

/-- Bregman–Hölder potential transform `F_{γ,κ}(u) = -u ^ (κ / (1 + γ))`. -/
@[expose] noncomputable def bregmanHolderTransform (γ κ u : ℝ) : ℝ := -u ^ (κ / (1 + γ))

theorem bregmanHolderTransform_def (γ κ u : ℝ) :
    bregmanHolderTransform γ κ u = -u ^ (κ / (1 + γ)) := rfl

@[simp, grind =]
theorem bregmanHolderTransform_apply (γ κ u : ℝ) :
    bregmanHolderTransform γ κ u = -u ^ (κ / (1 + γ)) := rfl

/-- Dual homogeneous potential transform `F_γ(u) = -u ^ (γ / (1 + γ))`. -/
@[expose] noncomputable def dualHomogeneousTransform (γ u : ℝ) : ℝ := -u ^ (γ / (1 + γ))

theorem dualHomogeneousTransform_def (γ u : ℝ) :
    dualHomogeneousTransform γ u = -u ^ (γ / (1 + γ)) := rfl

@[simp, grind =]
theorem dualHomogeneousTransform_apply (γ u : ℝ) :
    dualHomogeneousTransform γ u = -u ^ (γ / (1 + γ)) := rfl

/-- Tsallis transform `(1 - u) / γ` is `γ`-admissible. -/
theorem isAdmissibleTransform_tsallisTransform (γ : ℝ) :
    IsAdmissibleTransform γ (tsallisTransform γ) := by
  refine ⟨fun hγ u _ v _ huv ↦ ?_, fun hγ u _ v _ huv ↦ ?_⟩
  · exact div_lt_div_of_pos_right (sub_lt_sub_left huv 1) hγ
  · simp only [tsallisTransform_apply, div_eq_mul_inv]
    exact mul_lt_mul_of_neg_right (sub_lt_sub_left huv 1) (inv_lt_zero.mpr hγ.2)

/-- Rényi transform `-(1 / γ) * log u` is `γ`-admissible. -/
theorem isAdmissibleTransform_renyiTransform (γ : ℝ) :
    IsAdmissibleTransform γ (renyiTransform γ) := by
  refine ⟨fun hγ u hu v _ huv ↦ ?_, fun hγ u hu v _ huv ↦ ?_⟩
  · exact mul_lt_mul_of_neg_left (Real.log_lt_log hu huv) (neg_neg_of_pos (one_div_pos.mpr hγ))
  · exact mul_lt_mul_of_pos_left (Real.log_lt_log hu huv) (neg_pos.mpr (one_div_neg.mpr hγ.2))

/-- Logarithmic gamma score transform `-(1 / (γ * (1 + γ))) * log u` is `γ`-admissible. -/
theorem isAdmissibleTransform_logGammaTransform (γ : ℝ) :
    IsAdmissibleTransform γ (logGammaTransform γ) := by
  refine ⟨fun hγ u hu v _ huv ↦ ?_, fun hγ u hu v _ huv ↦ ?_⟩
  · exact mul_lt_mul_of_neg_left (Real.log_lt_log hu huv)
      (neg_neg_of_pos (one_div_pos.mpr (mul_pos hγ (by linarith))))
  · exact mul_lt_mul_of_pos_left (Real.log_lt_log hu huv)
      (neg_pos.mpr (one_div_neg.mpr (mul_neg_of_neg_of_pos hγ.2 (by linarith [hγ.1]))))

/-- Diagonal Hölder composite score transform `-u` is `γ`-admissible whenever `0 < γ`. -/
theorem isAdmissibleTransform_holderScoreTransform {γ : ℝ} (hγ : 0 < γ) :
    IsAdmissibleTransform γ holderScoreTransform :=
  ⟨fun _ _ _ _ _ huv ↦ neg_lt_neg huv, fun hneg ↦ by linarith [hneg.2]⟩

/-- Reverse-Hölder transform `-u⁻¹` is `γ`-admissible whenever `γ < 0`. -/
theorem isAdmissibleTransform_reverseHolderTransform {γ : ℝ} (hγ : γ < 0) :
    IsAdmissibleTransform γ reverseHolderTransform :=
  ⟨fun hpos ↦ by linarith, fun _ _ hu _ _ huv ↦ neg_lt_neg (inv_strictAnti₀ hu huv)⟩

/-- Bregman–Hölder transform `-u ^ (κ / (1 + γ))` is `γ`-admissible whenever `0 < κ * γ`. -/
theorem isAdmissibleTransform_bregmanHolderTransform {γ κ : ℝ} (hκγ : 0 < κ * γ) :
    IsAdmissibleTransform γ (bregmanHolderTransform γ κ) := by
  refine ⟨fun hγ u hu v _ huv ↦ ?_, fun hγ u hu v _ huv ↦ ?_⟩
  · exact neg_lt_neg (Real.rpow_lt_rpow hu.le huv
      (div_pos (pos_of_mul_pos_left hκγ hγ.le) (by linarith)))
  · exact neg_lt_neg (Real.rpow_lt_rpow_of_neg hu huv
      (div_neg_of_neg_of_pos (neg_of_mul_pos_left hκγ hγ.2.le) (by linarith [hγ.1])))

/-- Dual homogeneous transform `-u ^ (γ / (1 + γ))` is `γ`-admissible. -/
theorem isAdmissibleTransform_dualHomogeneousTransform (γ : ℝ) :
    IsAdmissibleTransform γ (dualHomogeneousTransform γ) :=
  ⟨fun hγ _ hu _ _ huv ↦ neg_lt_neg (Real.rpow_lt_rpow hu.le huv (div_pos hγ (by linarith))),
    fun hγ _ hu _ _ huv ↦ neg_lt_neg (Real.rpow_lt_rpow_of_neg hu huv
      (div_neg_of_neg_of_pos hγ.2 (by linarith [hγ.1])))⟩

end AdmissibleTransforms

section Entropies

variable {X : Type*} [MeasurableSpace X]

/-- Projective entropy functional `\mathcal{H}_{γ,F}([r]) = F(\mathcal{J}_γ([r]))` on
`ProjectivePositiveCone μ₀ γ`. -/
@[expose] noncomputable def projectiveEntropy (μ₀ : Measure X) (γ : ℝ) (F : ℝ → ℝ)
    (q : ProjectivePositiveCone μ₀ γ) : ℝ := F (projectivePower μ₀ γ q)

theorem projectiveEntropy_def (μ₀ : Measure X) (γ : ℝ) (F : ℝ → ℝ)
    (q : ProjectivePositiveCone μ₀ γ) :
    projectiveEntropy μ₀ γ F q = F (projectivePower μ₀ γ q) := rfl

/-- Normalized-section entropy functional `\mathcal{H}_{γ,F}(p) = F(∫ p^(1 + γ) dμ₀)`. -/
@[expose] noncomputable def sectionEntropy (μ₀ : Measure X) (γ : ℝ) (F : ℝ → ℝ) (p : X → ℝ) : ℝ :=
  F (∫ x, (p x) ^ (1 + γ) ∂μ₀)

theorem sectionEntropy_def (μ₀ : Measure X) (γ : ℝ) (F : ℝ → ℝ) (p : X → ℝ) :
    sectionEntropy μ₀ γ F p = F (∫ x, (p x) ^ (1 + γ) ∂μ₀) := rfl

/-- Tsallis section entropy `\mathcal{S}_γ(p) = (1 - ∫ p^(1 + γ) dμ₀) / γ`. -/
@[expose] noncomputable def tsallisSectionEntropy (μ₀ : Measure X) (γ : ℝ) (p : X → ℝ) : ℝ :=
  (1 - ∫ x, (p x) ^ (1 + γ) ∂μ₀) / γ

theorem tsallisSectionEntropy_def (μ₀ : Measure X) (γ : ℝ) (p : X → ℝ) :
    tsallisSectionEntropy μ₀ γ p = (1 - ∫ x, (p x) ^ (1 + γ) ∂μ₀) / γ := rfl

@[simp]
theorem sectionEntropy_tsallisTransform (μ₀ : Measure X) (γ : ℝ) (p : X → ℝ) :
    sectionEntropy μ₀ γ (tsallisTransform γ) p = tsallisSectionEntropy μ₀ γ p := rfl

end Entropies

/-! ### Normalized Hölder affinity, composite scores, and maximum-entropy universality -/

section HolderAndUniversality

variable {X : Type*} [MeasurableSpace X]

private theorem rpow_mul_rpow_conj {γ a b : ℝ} (hγ : 0 < γ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a ^ (1 + γ)) ^ (1 / (1 + γ)) * (b ^ (1 + γ)) ^ (γ / (1 + γ)) = a * b ^ γ := by
  have h1γ : (1 + γ) ≠ 0 := by linarith
  rw [← Real.rpow_mul ha, mul_one_div_cancel h1γ, Real.rpow_one,
    ← Real.rpow_mul hb, mul_div_cancel₀ γ h1γ]

/-- For `0 < γ` and `p, q ∈ positiveCone μ₀ γ`, the cross-power product `x ↦ p x * (q x) ^ γ` is
`μ₀`-integrable. -/
theorem integrable_mul_rpow_of_mem_positiveCone {μ₀ : Measure X} {γ : ℝ} {p q : X → ℝ}
    (hγ : 0 < γ) (hp : p ∈ positiveCone μ₀ γ) (hq : q ∈ positiveCone μ₀ γ) :
    Integrable (fun x ↦ p x * (q x) ^ γ) μ₀ := by
  have hp_mem := mem_positiveCone_iff.mp hp
  have hq_mem := mem_positiveCone_iff.mp hq
  have hcont : Continuous (fun t : ℝ ↦ t ^ γ) := continuous_id.rpow_const fun _ ↦ Or.inr hγ.le
  have hmeas : AEStronglyMeasurable (fun x ↦ p x * (q x) ^ γ) μ₀ :=
    hp_mem.2.1.aestronglyMeasurable.mul
      (hcont.comp_aestronglyMeasurable hq_mem.2.1.aestronglyMeasurable)
  have h1γ : 0 < 1 + γ := by linarith
  have hw : 1 / (1 + γ) + γ / (1 + γ) = 1 := by rw [← add_div, div_self h1γ.ne']
  refine ((hp_mem.2.2.2.const_mul (1 / (1 + γ))).add
      (hq_mem.2.2.2.const_mul (γ / (1 + γ)))).mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hp_mem.1 x) (Real.rpow_nonneg (hq_mem.1 x) γ)),
    ← rpow_mul_rpow_conj hγ (hp_mem.1 x) (hq_mem.1 x)]
  exact Real.geom_mean_le_arith_mean2_weighted (div_nonneg zero_le_one h1γ.le)
    (div_nonneg hγ.le h1γ.le) (Real.rpow_nonneg (hp_mem.1 x) _)
    (Real.rpow_nonneg (hq_mem.1 x) _) hw

/-- Normalized Hölder affinity
`ρ_γ(p, q) = (∫ p q^γ dμ₀) / ((∫ p^(1 + γ) dμ₀)^(1 / (1 + γ)) * (∫ q^(1 + γ) dμ₀)^(γ / (1 + γ)))`.
-/
@[expose] noncomputable def holderAffinity (μ₀ : Measure X) (γ : ℝ) (p q : X → ℝ) : ℝ :=
  (∫ x, p x * (q x) ^ γ ∂μ₀) /
    ((∫ x, (p x) ^ (1 + γ) ∂μ₀) ^ (1 / (1 + γ)) *
      (∫ x, (q x) ^ (1 + γ) ∂μ₀) ^ (γ / (1 + γ)))

theorem holderAffinity_def (μ₀ : Measure X) (γ : ℝ) (p q : X → ℝ) :
    holderAffinity μ₀ γ p q =
      (∫ x, p x * (q x) ^ γ ∂μ₀) /
        ((∫ x, (p x) ^ (1 + γ) ∂μ₀) ^ (1 / (1 + γ)) *
          (∫ x, (q x) ^ (1 + γ) ∂μ₀) ^ (γ / (1 + γ))) := rfl

/-- For `0 < γ` and `p, q ∈ positiveCone μ₀ γ`, `0 ≤ holderAffinity μ₀ γ p q`. -/
theorem holderAffinity_nonneg {μ₀ : Measure X} {γ : ℝ} {p q : X → ℝ}
    (hγ : 0 < γ) (hp : p ∈ positiveCone μ₀ γ) (hq : q ∈ positiveCone μ₀ γ) :
    0 ≤ holderAffinity μ₀ γ p q := by
  have hp_mem := mem_positiveCone_iff.mp hp
  have hq_mem := mem_positiveCone_iff.mp hq
  have hP := integral_rpow_pos_of_mem_positiveCone (by linarith) hp
  have hQ := integral_rpow_pos_of_mem_positiveCone (by linarith) hq
  exact div_nonneg (integral_nonneg fun x ↦ mul_nonneg (hp_mem.1 x)
    (Real.rpow_nonneg (hq_mem.1 x) γ))
    (mul_nonneg (Real.rpow_nonneg hP.le _) (Real.rpow_nonneg hQ.le _))

private noncomputable def youngMajorant (μ₀ : Measure X) (γ : ℝ) (p q : X → ℝ) (x : X) : ℝ :=
  (1 / (1 + γ)) * ((p x) ^ (1 + γ) / ∫ y, (p y) ^ (1 + γ) ∂μ₀) +
    (γ / (1 + γ)) * ((q x) ^ (1 + γ) / ∫ y, (q y) ^ (1 + γ) ∂μ₀)

private theorem rpow_young_lhs {μ₀ : Measure X} {γ : ℝ} {p q : X → ℝ}
    (hγ : 0 < γ) (hp : p ∈ positiveCone μ₀ γ) (hq : q ∈ positiveCone μ₀ γ) (x : X) :
    ((p x) ^ (1 + γ) / ∫ y, (p y) ^ (1 + γ) ∂μ₀) ^ (1 / (1 + γ)) *
        ((q x) ^ (1 + γ) / ∫ y, (q y) ^ (1 + γ) ∂μ₀) ^ (γ / (1 + γ)) =
      (p x * (q x) ^ γ) /
        ((∫ y, (p y) ^ (1 + γ) ∂μ₀) ^ (1 / (1 + γ)) *
          (∫ y, (q y) ^ (1 + γ) ∂μ₀) ^ (γ / (1 + γ))) := by
  have hp_mem := mem_positiveCone_iff.mp hp
  have hq_mem := mem_positiveCone_iff.mp hq
  have hP := integral_rpow_pos_of_mem_positiveCone (by linarith) hp
  have hQ := integral_rpow_pos_of_mem_positiveCone (by linarith) hq
  rw [Real.div_rpow (Real.rpow_nonneg (hp_mem.1 x) _) hP.le,
    Real.div_rpow (Real.rpow_nonneg (hq_mem.1 x) _) hQ.le,
    div_mul_div_comm, rpow_mul_rpow_conj hγ (hp_mem.1 x) (hq_mem.1 x)]

private theorem holderAffinity_pointwise_le {μ₀ : Measure X} {γ : ℝ} {p q : X → ℝ}
    (hγ : 0 < γ) (hp : p ∈ positiveCone μ₀ γ) (hq : q ∈ positiveCone μ₀ γ) (x : X) :
    (p x * (q x) ^ γ) /
        ((∫ y, (p y) ^ (1 + γ) ∂μ₀) ^ (1 / (1 + γ)) *
          (∫ y, (q y) ^ (1 + γ) ∂μ₀) ^ (γ / (1 + γ))) ≤
      youngMajorant μ₀ γ p q x := by
  have h1γ : 0 < 1 + γ := by linarith
  have hw : 1 / (1 + γ) + γ / (1 + γ) = 1 := by rw [← add_div, div_self h1γ.ne']
  rw [← rpow_young_lhs hγ hp hq x]
  exact Real.geom_mean_le_arith_mean2_weighted (div_nonneg zero_le_one h1γ.le)
    (div_nonneg hγ.le h1γ.le)
    (div_nonneg (Real.rpow_nonneg ((mem_positiveCone_iff.mp hp).1 x) _)
      (integral_rpow_pos_of_mem_positiveCone (by linarith) hp).le)
    (div_nonneg (Real.rpow_nonneg ((mem_positiveCone_iff.mp hq).1 x) _)
      (integral_rpow_pos_of_mem_positiveCone (by linarith) hq).le) hw

private theorem integrable_youngMajorant {μ₀ : Measure X} {γ : ℝ} {p q : X → ℝ}
    (hp : p ∈ positiveCone μ₀ γ) (hq : q ∈ positiveCone μ₀ γ) :
    Integrable (youngMajorant μ₀ γ p q) μ₀ :=
  (((mem_positiveCone_iff.mp hp).2.2.2.div_const _).const_mul _).add
    (((mem_positiveCone_iff.mp hq).2.2.2.div_const _).const_mul _)

private theorem integral_youngMajorant_eq_one {μ₀ : Measure X} {γ : ℝ} {p q : X → ℝ}
    (hγ : 0 < γ) (hp : p ∈ positiveCone μ₀ γ) (hq : q ∈ positiveCone μ₀ γ) :
    ∫ x, youngMajorant μ₀ γ p q x ∂μ₀ = 1 := by
  have h1γ : 0 < 1 + γ := by linarith
  have hP := integral_rpow_pos_of_mem_positiveCone (by linarith) hp
  have hQ := integral_rpow_pos_of_mem_positiveCone (by linarith) hq
  have hint_p : Integrable
      (fun x ↦ (1 / (1 + γ)) * ((p x) ^ (1 + γ) / ∫ y, (p y) ^ (1 + γ) ∂μ₀)) μ₀ :=
    ((mem_positiveCone_iff.mp hp).2.2.2.div_const _).const_mul _
  have hint_q : Integrable
      (fun x ↦ (γ / (1 + γ)) * ((q x) ^ (1 + γ) / ∫ y, (q y) ^ (1 + γ) ∂μ₀)) μ₀ :=
    ((mem_positiveCone_iff.mp hq).2.2.2.div_const _).const_mul _
  change ∫ x, ((1 / (1 + γ)) * ((p x) ^ (1 + γ) / ∫ y, (p y) ^ (1 + γ) ∂μ₀) +
    (γ / (1 + γ)) * ((q x) ^ (1 + γ) / ∫ y, (q y) ^ (1 + γ) ∂μ₀)) ∂μ₀ = 1
  rw [integral_add hint_p hint_q, integral_const_mul, integral_const_mul,
    integral_div, integral_div, div_self hP.ne', div_self hQ.ne',
    mul_one, mul_one, ← add_div, div_self h1γ.ne']

/-- Hölder upper bound `holderAffinity μ₀ γ p q ≤ 1` for `0 < γ` and `p, q ∈ positiveCone μ₀ γ`. -/
theorem holderAffinity_le_one {μ₀ : Measure X} {γ : ℝ} {p q : X → ℝ}
    (hγ : 0 < γ) (hp : p ∈ positiveCone μ₀ γ) (hq : q ∈ positiveCone μ₀ γ) :
    holderAffinity μ₀ γ p q ≤ 1 := by
  let D : ℝ := (∫ y, (p y) ^ (1 + γ) ∂μ₀) ^ (1 / (1 + γ)) *
    (∫ y, (q y) ^ (1 + γ) ∂μ₀) ^ (γ / (1 + γ))
  have hle := integral_mono ((integrable_mul_rpow_of_mem_positiveCone hγ hp hq).div_const D)
    (integrable_youngMajorant hp hq) (holderAffinity_pointwise_le hγ hp hq)
  rw [holderAffinity_def, ← integral_div]
  exact le_trans hle (le_of_eq (integral_youngMajorant_eq_one hγ hp hq))

/-- Equality characterization for normalized Hölder affinity on unit-mass densities: for `0 < γ` and
`p, q ∈ positiveCone μ₀ γ` with `∫ p = 1` and `∫ q = 1`, `holderAffinity μ₀ γ p q = 1` if and only
if `p =ᵐ[μ₀] q`. -/
theorem holderAffinity_eq_one_iff {μ₀ : Measure X} {γ : ℝ} {p q : X → ℝ}
    (hγ : 0 < γ) (hp : p ∈ positiveCone μ₀ γ) (hq : q ∈ positiveCone μ₀ γ)
    (hp₁ : ∫ x, p x ∂μ₀ = 1) (hq₁ : ∫ x, q x ∂μ₀ = 1) :
    holderAffinity μ₀ γ p q = 1 ↔ p =ᵐ[μ₀] q := by
  have hp_mem := mem_positiveCone_iff.mp hp
  have hq_mem := mem_positiveCone_iff.mp hq
  have h1γ : 0 < 1 + γ := by linarith
  have hP := integral_rpow_pos_of_mem_positiveCone (by linarith) hp
  have hQ := integral_rpow_pos_of_mem_positiveCone (by linarith) hq
  constructor
  · intro hEq
    let D : ℝ := (∫ y, (p y) ^ (1 + γ) ∂μ₀) ^ (1 / (1 + γ)) *
      (∫ y, (q y) ^ (1 + γ) ∂μ₀) ^ (γ / (1 + γ))
    let f : X → ℝ := fun x ↦ (p x * (q x) ^ γ) / D
    have hf_val : ∫ x, f x ∂μ₀ = 1 := by
      change ∫ x, (p x * (q x) ^ γ) / D ∂μ₀ = 1
      rw [integral_div, ← holderAffinity_def, hEq]
    have hfg_ae : f =ᵐ[μ₀] youngMajorant μ₀ γ p q :=
      (integral_eq_iff_of_ae_le ((integrable_mul_rpow_of_mem_positiveCone hγ hp hq).div_const D)
        (integrable_youngMajorant hp hq)
        (Filter.Eventually.of_forall (holderAffinity_pointwise_le hγ hp hq))).mp
        (hf_val.trans (integral_youngMajorant_eq_one hγ hp hq).symm)
    let c : ℝ := ((∫ y, (p y) ^ (1 + γ) ∂μ₀) / ∫ y, (q y) ^ (1 + γ) ∂μ₀) ^ (1 / (1 + γ))
    have hprop : p =ᵐ[μ₀] fun x ↦ c * q x := by
      have hw : 1 / (1 + γ) + γ / (1 + γ) = 1 := by rw [← add_div, div_self h1γ.ne']
      filter_upwards [hfg_ae] with x hx
      have hratio_eq : (p x) ^ (1 + γ) / ∫ y, (p y) ^ (1 + γ) ∂μ₀ =
          (q x) ^ (1 + γ) / ∫ y, (q y) ^ (1 + γ) ∂μ₀ := by
        dsimp only [f, D, youngMajorant] at hx
        rw [← rpow_young_lhs hγ hp hq x] at hx
        exact (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos
          (div_pos one_pos h1γ) (div_pos hγ h1γ)
          (div_nonneg (Real.rpow_nonneg (hp_mem.1 x) _) hP.le)
          (div_nonneg (Real.rpow_nonneg (hq_mem.1 x) _) hQ.le) hw).mp hx
      have hp_pow : (p x) ^ (1 + γ) =
          ((∫ y, (p y) ^ (1 + γ) ∂μ₀) / ∫ y, (q y) ^ (1 + γ) ∂μ₀) * (q x) ^ (1 + γ) := by
        rw [(div_eq_iff hP.ne').mp hratio_eq]
        ring
      have hinv : ((p x) ^ (1 + γ)) ^ (1 / (1 + γ)) =
          (((∫ y, (p y) ^ (1 + γ) ∂μ₀) / ∫ y, (q y) ^ (1 + γ) ∂μ₀) *
            (q x) ^ (1 + γ)) ^ (1 / (1 + γ)) :=
        congrArg (fun t : ℝ ↦ t ^ (1 / (1 + γ))) hp_pow
      rw [← Real.rpow_mul (hp_mem.1 x), mul_one_div_cancel h1γ.ne', Real.rpow_one,
        Real.mul_rpow (div_nonneg hP.le hQ.le) (Real.rpow_nonneg (hq_mem.1 x) _),
        ← Real.rpow_mul (hq_mem.1 x), mul_one_div_cancel h1γ.ne', Real.rpow_one] at hinv
      exact hinv
    have hc1 : c = 1 := by
      have hint_eq := integral_congr_ae hprop
      rw [hp₁, integral_const_mul, hq₁, mul_one] at hint_eq
      exact hint_eq.symm
    filter_upwards [hprop] with x hx
    rw [hx, hc1, one_mul]
  · intro hpq
    have hnum : ∫ x, p x * (q x) ^ γ ∂μ₀ = ∫ x, (q x) ^ (1 + γ) ∂μ₀ := by
      refine integral_congr_ae ?_
      filter_upwards [hpq] with x hx
      rw [hx, add_comm (1 : ℝ) γ, Real.rpow_add' (hq_mem.1 x) (by linarith),
        Real.rpow_one, mul_comm]
    have hP_eq : ∫ x, (p x) ^ (1 + γ) ∂μ₀ = ∫ x, (q x) ^ (1 + γ) ∂μ₀ :=
      integral_congr_ae (hpq.mono fun _ hx ↦ congrArg (fun t : ℝ ↦ t ^ (1 + γ)) hx)
    rw [holderAffinity_def, hnum, hP_eq, ← Real.rpow_add hQ,
      ← add_div, div_self h1γ.ne', Real.rpow_one, div_self hQ.ne']

/-- Logarithmic Hölder discrepancy `D_γ^{\log}(p, q) = -(1 / γ) * log ρ_γ(p, q)`. -/
@[expose] noncomputable def logHolderDiv (μ₀ : Measure X) (γ : ℝ) (p q : X → ℝ) : ℝ :=
  -(1 / γ) * Real.log (holderAffinity μ₀ γ p q)

theorem logHolderDiv_def (μ₀ : Measure X) (γ : ℝ) (p q : X → ℝ) :
    logHolderDiv μ₀ γ p q = -(1 / γ) * Real.log (holderAffinity μ₀ γ p q) := rfl

/-- Nonnegativity `0 ≤ logHolderDiv μ₀ γ p q` for `0 < γ` and `p, q ∈ positiveCone μ₀ γ`. -/
theorem logHolderDiv_nonneg {μ₀ : Measure X} {γ : ℝ} {p q : X → ℝ}
    (hγ : 0 < γ) (hp : p ∈ positiveCone μ₀ γ) (hq : q ∈ positiveCone μ₀ γ) :
    0 ≤ logHolderDiv μ₀ γ p q :=
  mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (one_div_nonneg.mpr hγ.le))
    (Real.log_nonpos (holderAffinity_nonneg hγ hp hq) (holderAffinity_le_one hγ hp hq))

/-- For `0 < γ` and unit-mass `p, q ∈ positiveCone μ₀ γ` with `0 < ∫ p q^γ dμ₀`,
`logHolderDiv μ₀ γ p q = 0` holds if and only if `p =ᵐ[μ₀] q`. -/
theorem logHolderDiv_eq_zero_iff {μ₀ : Measure X} {γ : ℝ} {p q : X → ℝ}
    (hγ : 0 < γ) (hp : p ∈ positiveCone μ₀ γ) (hq : q ∈ positiveCone μ₀ γ)
    (hp₁ : ∫ x, p x ∂μ₀ = 1) (hq₁ : ∫ x, q x ∂μ₀ = 1)
    (hcross : 0 < ∫ x, p x * (q x) ^ γ ∂μ₀) :
    logHolderDiv μ₀ γ p q = 0 ↔ p =ᵐ[μ₀] q := by
  have hP := integral_rpow_pos_of_mem_positiveCone (by linarith) hp
  have hQ := integral_rpow_pos_of_mem_positiveCone (by linarith) hq
  have hρ_pos : 0 < holderAffinity μ₀ γ p q :=
    div_pos hcross (mul_pos (Real.rpow_pos_of_pos hP _) (Real.rpow_pos_of_pos hQ _))
  rw [logHolderDiv_def, mul_eq_zero, or_iff_right (neg_ne_zero.mpr (one_div_ne_zero hγ.ne')),
    Real.log_eq_zero]
  refine ⟨fun h ↦ ?_, fun hpq ↦ Or.inr (Or.inl ((holderAffinity_eq_one_iff hγ hp hq hp₁ hq₁).mpr
    hpq))⟩
  rcases h with h0 | h1 | hneg1
  · linarith
  · exact (holderAffinity_eq_one_iff hγ hp hq hp₁ hq₁).mp h1
  · linarith

/-- Pseudo-spherical discrepancy `D_γ^{\mathrm{ps}}(p, q) = (∫ p^(1 + γ) dμ₀)^(1 / (1 + γ)) *
(1 - ρ_γ(p, q))`. -/
@[expose] noncomputable def pseudoSphericalDiv (μ₀ : Measure X) (γ : ℝ) (p q : X → ℝ) : ℝ :=
  (∫ x, (p x) ^ (1 + γ) ∂μ₀) ^ (1 / (1 + γ)) * (1 - holderAffinity μ₀ γ p q)

theorem pseudoSphericalDiv_def (μ₀ : Measure X) (γ : ℝ) (p q : X → ℝ) :
    pseudoSphericalDiv μ₀ γ p q =
      (∫ x, (p x) ^ (1 + γ) ∂μ₀) ^ (1 / (1 + γ)) * (1 - holderAffinity μ₀ γ p q) := rfl

/-- Nonnegativity `0 ≤ pseudoSphericalDiv μ₀ γ p q` for `0 < γ` and `p, q ∈ positiveCone μ₀ γ`. -/
theorem pseudoSphericalDiv_nonneg {μ₀ : Measure X} {γ : ℝ} {p q : X → ℝ}
    (hγ : 0 < γ) (hp : p ∈ positiveCone μ₀ γ) (hq : q ∈ positiveCone μ₀ γ) :
    0 ≤ pseudoSphericalDiv μ₀ γ p q :=
  mul_nonneg (Real.rpow_nonneg (integral_rpow_pos_of_mem_positiveCone (by linarith) hp).le _)
    (sub_nonneg.mpr (holderAffinity_le_one hγ hp hq))

/-- For `0 < γ` and unit-mass `p, q ∈ positiveCone μ₀ γ`, `pseudoSphericalDiv μ₀ γ p q = 0` holds if
and only if `p =ᵐ[μ₀] q`. -/
theorem pseudoSphericalDiv_eq_zero_iff {μ₀ : Measure X} {γ : ℝ} {p q : X → ℝ}
    (hγ : 0 < γ) (hp : p ∈ positiveCone μ₀ γ) (hq : q ∈ positiveCone μ₀ γ)
    (hp₁ : ∫ x, p x ∂μ₀ = 1) (hq₁ : ∫ x, q x ∂μ₀ = 1) :
    pseudoSphericalDiv μ₀ γ p q = 0 ↔ p =ᵐ[μ₀] q := by
  have hP := integral_rpow_pos_of_mem_positiveCone (by linarith) hp
  rw [pseudoSphericalDiv_def, mul_eq_zero,
    or_iff_right (Real.rpow_pos_of_pos hP _).ne', sub_eq_zero, eq_comm]
  exact holderAffinity_eq_one_iff hγ hp hq hp₁ hq₁

/-- Dual homogeneous discrepancy `D_γ^{\mathrm{dh}}(p, q) = (∫ q^(1 + γ) dμ₀)^(γ / (1 + γ)) *
(1 - ρ_γ(p, q))`. -/
@[expose] noncomputable def dualHomogeneousDiv (μ₀ : Measure X) (γ : ℝ) (p q : X → ℝ) : ℝ :=
  (∫ x, (q x) ^ (1 + γ) ∂μ₀) ^ (γ / (1 + γ)) * (1 - holderAffinity μ₀ γ p q)

theorem dualHomogeneousDiv_def (μ₀ : Measure X) (γ : ℝ) (p q : X → ℝ) :
    dualHomogeneousDiv μ₀ γ p q =
      (∫ x, (q x) ^ (1 + γ) ∂μ₀) ^ (γ / (1 + γ)) * (1 - holderAffinity μ₀ γ p q) := rfl

/-- Nonnegativity `0 ≤ dualHomogeneousDiv μ₀ γ p q` for `0 < γ` and `p, q ∈ positiveCone μ₀ γ`. -/
theorem dualHomogeneousDiv_nonneg {μ₀ : Measure X} {γ : ℝ} {p q : X → ℝ}
    (hγ : 0 < γ) (hp : p ∈ positiveCone μ₀ γ) (hq : q ∈ positiveCone μ₀ γ) :
    0 ≤ dualHomogeneousDiv μ₀ γ p q :=
  mul_nonneg (Real.rpow_nonneg (integral_rpow_pos_of_mem_positiveCone (by linarith) hq).le _)
    (sub_nonneg.mpr (holderAffinity_le_one hγ hp hq))

/-- For `0 < γ` and unit-mass `p, q ∈ positiveCone μ₀ γ`, `dualHomogeneousDiv μ₀ γ p q = 0` holds if
and only if `p =ᵐ[μ₀] q`. -/
theorem dualHomogeneousDiv_eq_zero_iff {μ₀ : Measure X} {γ : ℝ} {p q : X → ℝ}
    (hγ : 0 < γ) (hp : p ∈ positiveCone μ₀ γ) (hq : q ∈ positiveCone μ₀ γ)
    (hp₁ : ∫ x, p x ∂μ₀ = 1) (hq₁ : ∫ x, q x ∂μ₀ = 1) :
    dualHomogeneousDiv μ₀ γ p q = 0 ↔ p =ᵐ[μ₀] q := by
  have hQ := integral_rpow_pos_of_mem_positiveCone (by linarith) hq
  rw [dualHomogeneousDiv_def, mul_eq_zero,
    or_iff_right (Real.rpow_pos_of_pos hQ _).ne', sub_eq_zero, eq_comm]
  exact holderAffinity_eq_one_iff hγ hp hq hp₁ hq₁

/-- Hölder composite score `S_{γ,φ}(f, g) = φ((∫ f g^γ dμ₀) / ∫ g^(1 + γ) dμ₀) * ∫ g^(1 + γ) dμ₀`.
-/
@[expose] noncomputable def holderCompositeScore (μ₀ : Measure X) (γ : ℝ) (φ : ℝ → ℝ)
    (f g : X → ℝ) : ℝ :=
  φ ((∫ x, f x * (g x) ^ γ ∂μ₀) / ∫ x, (g x) ^ (1 + γ) ∂μ₀) * ∫ x, (g x) ^ (1 + γ) ∂μ₀

theorem holderCompositeScore_def (μ₀ : Measure X) (γ : ℝ) (φ : ℝ → ℝ) (f g : X → ℝ) :
    holderCompositeScore μ₀ γ φ f g =
      φ ((∫ x, f x * (g x) ^ γ ∂μ₀) / ∫ x, (g x) ^ (1 + γ) ∂μ₀) * ∫ x, (g x) ^ (1 + γ) ∂μ₀ := rfl

/-- Diagonal evaluation `S_{γ,φ}(p, p) = -∫ p^(1 + γ) dμ₀` of any Hölder composite score with
`φ 1 = -1`, independent of the off-diagonal shape of `φ`. -/
theorem holderCompositeScore_diag {μ₀ : Measure X} {γ : ℝ} {φ : ℝ → ℝ} {p : X → ℝ}
    (hγ : 0 < γ) (hp : p ∈ positiveCone μ₀ γ) (hφ1 : φ 1 = -1) :
    holderCompositeScore μ₀ γ φ p p = -∫ x, (p x) ^ (1 + γ) ∂μ₀ := by
  have hp_mem := mem_positiveCone_iff.mp hp
  have hP := integral_rpow_pos_of_mem_positiveCone (by linarith) hp
  have hfun : (fun x ↦ p x * (p x) ^ γ) = fun x ↦ (p x) ^ (1 + γ) := by
    ext x
    rw [add_comm (1 : ℝ) γ, Real.rpow_add' (hp_mem.1 x) (by linarith), Real.rpow_one, mul_comm]
  rw [holderCompositeScore_def, hfun, div_self hP.ne', hφ1, neg_one_mul]

/-- Properness inequality `S_{γ,φ}(f, f) ≤ S_{γ,φ}(f, g)` for Hölder composite scores satisfying
`φ 1 = -1` and `∀ z ≥ 0, -z ^ (1 + γ) ≤ φ z`. -/
theorem holderCompositeScore_self_le {μ₀ : Measure X} {γ : ℝ} {φ : ℝ → ℝ} {f g : X → ℝ}
    (hγ : 0 < γ) (hf : f ∈ positiveCone μ₀ γ) (hg : g ∈ positiveCone μ₀ γ)
    (hφ1 : φ 1 = -1) (hφ_bound : ∀ z, 0 ≤ z → -z ^ (1 + γ) ≤ φ z) :
    holderCompositeScore μ₀ γ φ f f ≤ holderCompositeScore μ₀ γ φ f g := by
  have hf_mem := mem_positiveCone_iff.mp hf
  have hg_mem := mem_positiveCone_iff.mp hg
  have h1γ : 0 < 1 + γ := by linarith
  have hF := integral_rpow_pos_of_mem_positiveCone (by linarith) hf
  have hG := integral_rpow_pos_of_mem_positiveCone (by linarith) hg
  let I : ℝ := ∫ x, f x * (g x) ^ γ ∂μ₀
  have hI_nn : 0 ≤ I :=
    integral_nonneg fun x ↦ mul_nonneg (hf_mem.1 x) (Real.rpow_nonneg (hg_mem.1 x) γ)
  let z : ℝ := I / ∫ x, (g x) ^ (1 + γ) ∂μ₀
  have hρ_pow : (holderAffinity μ₀ γ f g) ^ (1 + γ) ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow (holderAffinity_nonneg hγ hf hg)
      (holderAffinity_le_one hγ hf hg) h1γ.le
  have hId : z ^ (1 + γ) * ∫ x, (g x) ^ (1 + γ) ∂μ₀ =
      (holderAffinity μ₀ γ f g) ^ (1 + γ) * ∫ x, (f x) ^ (1 + γ) ∂μ₀ := by
    dsimp [z, holderAffinity]
    rw [Real.div_rpow hI_nn hG.le,
      Real.div_rpow hI_nn (mul_nonneg (Real.rpow_nonneg hF.le _) (Real.rpow_nonneg hG.le _)),
      Real.mul_rpow (Real.rpow_nonneg hF.le _) (Real.rpow_nonneg hG.le _),
      ← Real.rpow_mul hF.le, one_div_mul_cancel h1γ.ne', Real.rpow_one,
      ← Real.rpow_mul hG.le, div_mul_cancel₀ γ h1γ.ne']
    have hFG_ne := mul_ne_zero hF.ne' (Real.rpow_pos_of_pos hG γ).ne'
    have hG1_ne := (Real.rpow_pos_of_pos hG (1 + γ)).ne'
    have hG_split : (∫ x, (g x) ^ (1 + γ) ∂μ₀) ^ (1 + γ) =
        (∫ x, (g x) ^ (1 + γ) ∂μ₀) * (∫ x, (g x) ^ (1 + γ) ∂μ₀) ^ γ := by
      rw [Real.rpow_add hG, Real.rpow_one]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hG1_ne hFG_ne, hG_split]
    ring
  rw [holderCompositeScore_diag hγ hf hφ1, holderCompositeScore_def]
  calc
    -∫ x, (f x) ^ (1 + γ) ∂μ₀
        ≤ -(holderAffinity μ₀ γ f g) ^ (1 + γ) * ∫ x, (f x) ^ (1 + γ) ∂μ₀ := by
          linarith [mul_le_mul_of_nonneg_right hρ_pow hF.le]
    _ = -z ^ (1 + γ) * ∫ x, (g x) ^ (1 + γ) ∂μ₀ := by linarith [hId]
    _ ≤ φ z * ∫ x, (g x) ^ (1 + γ) ∂μ₀ :=
          mul_le_mul_of_nonneg_right (hφ_bound z (div_nonneg hI_nn hG.le)) hG.le

/-- Pseudo-spherical scoring functional
`S_γ^{\mathrm{ps}}(f, g) = -(∫ f g^γ dμ₀) / (∫ g^(1 + γ) dμ₀)^(γ / (1 + γ))`. -/
@[expose] noncomputable def pseudoSphericalScore (μ₀ : Measure X) (γ : ℝ) (f g : X → ℝ) : ℝ :=
  -(∫ x, f x * (g x) ^ γ ∂μ₀) / (∫ x, (g x) ^ (1 + γ) ∂μ₀) ^ (γ / (1 + γ))

theorem pseudoSphericalScore_def (μ₀ : Measure X) (γ : ℝ) (f g : X → ℝ) :
    pseudoSphericalScore μ₀ γ f g =
      -(∫ x, f x * (g x) ^ γ ∂μ₀) / (∫ x, (g x) ^ (1 + γ) ∂μ₀) ^ (γ / (1 + γ)) := rfl

/-- Diagonal evaluation `S_γ^{\mathrm{ps}}(p, p) = -(∫ p^(1 + γ) dμ₀)^(1 / (1 + γ))` of the
pseudo-spherical score, coinciding with `bregmanHolderTransform γ 1`. -/
theorem pseudoSphericalScore_diag {μ₀ : Measure X} {γ : ℝ} {p : X → ℝ}
    (hγ : 0 < γ) (hp : p ∈ positiveCone μ₀ γ) :
    pseudoSphericalScore μ₀ γ p p = sectionEntropy μ₀ γ (bregmanHolderTransform γ 1) p := by
  have hp_mem := mem_positiveCone_iff.mp hp
  have h1γ : 0 < 1 + γ := by linarith
  have hP := integral_rpow_pos_of_mem_positiveCone (by linarith) hp
  have hfun : (fun x ↦ p x * (p x) ^ γ) = fun x ↦ (p x) ^ (1 + γ) := by
    ext x
    rw [add_comm (1 : ℝ) γ, Real.rpow_add' (hp_mem.1 x) (by linarith), Real.rpow_one, mul_comm]
  rw [pseudoSphericalScore_def, sectionEntropy_def, bregmanHolderTransform_apply, hfun, neg_div]
  congr 1
  refine (div_eq_iff (Real.rpow_pos_of_pos hP _).ne').mpr ?_
  rw [← Real.rpow_add hP, ← add_div, div_self h1γ.ne', Real.rpow_one]

/-- Pointwise order equivalence on `(0, ∞)` between any two `γ`-admissible transforms for
`-1 < γ` and `γ ≠ 0`. -/
theorem admissibleTransform_le_iff {γ : ℝ} {F G : ℝ → ℝ}
    (hγ_gt : -1 < γ) (hγ_ne : γ ≠ 0)
    (hF : IsAdmissibleTransform γ F) (hG : IsAdmissibleTransform γ G)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    F u ≤ F v ↔ G u ≤ G v := by
  rcases lt_or_gt_of_ne hγ_ne with hneg | hpos
  · rw [(hF.2 ⟨hγ_gt, hneg⟩).le_iff_le hu hv, (hG.2 ⟨hγ_gt, hneg⟩).le_iff_le hu hv]
  · rw [(hF.1 hpos).le_iff_ge hu hv, (hG.1 hpos).le_iff_ge hu hv]

/-- General maximum-entropy universality on any subset `C ⊆ positiveCone μ₀ γ`: for `-1 < γ` and
`γ ≠ 0`, any two `γ`-admissible transforms induce the exact same set of global maximizers over `C`.
-/
theorem argmaxSet_sectionEntropy_eq_of_subset_positiveCone {μ₀ : Measure X} {γ : ℝ}
    {C : Set (X → ℝ)} {F G : ℝ → ℝ}
    (hC : C ⊆ positiveCone μ₀ γ) (hγ_gt : -1 < γ) (hγ_ne : γ ≠ 0)
    (hF : IsAdmissibleTransform γ F) (hG : IsAdmissibleTransform γ G) :
    argmaxSet C (sectionEntropy μ₀ γ F) = argmaxSet C (sectionEntropy μ₀ γ G) := by
  ext p
  simp only [mem_argmaxSet_iff, sectionEntropy_def]
  exact and_congr_right fun hp ↦ forall₂_congr fun q hq ↦ admissibleTransform_le_iff hγ_gt hγ_ne
    hF hG (integral_rpow_pos_of_mem_positiveCone hγ_gt (hC hq))
    (integral_rpow_pos_of_mem_positiveCone hγ_gt (hC hp))

/-- Projective maximum-entropy universality over `\mathcal{C}_{τ,γ}`: for `-1 < γ`, `γ ≠ 0`, and
every `γ`-admissible transform `F`, maximizing `sectionEntropy μ₀ γ F` over `feasibleSection` has
the exact same maximizer set as maximizing `tsallisSectionEntropy μ₀ γ`. -/
theorem argmaxSet_sectionEntropy_eq_tsallis {μ₀ : Measure X} {γ : ℝ} {m : ℕ}
    {T : X → (Fin m → ℝ)} {τ : Fin m → ℝ} {F : ℝ → ℝ}
    (hγ_gt : -1 < γ) (hγ_ne : γ ≠ 0) (hF : IsAdmissibleTransform γ F) :
    argmaxSet (feasibleSection μ₀ γ T τ) (sectionEntropy μ₀ γ F) =
      argmaxSet (feasibleSection μ₀ γ T τ) (tsallisSectionEntropy μ₀ γ) :=
  argmaxSet_sectionEntropy_eq_of_subset_positiveCone feasibleSection_subset_positiveCone
    hγ_gt hγ_ne hF (isAdmissibleTransform_tsallisTransform γ)

/-- Projective maximum-entropy universality directly on `\widetilde{\mathcal{C}}_{τ,γ}`: for
`-1 < γ`, `γ ≠ 0`, and every `γ`-admissible transform `F`, maximizing `projectiveEntropy μ₀ γ F`
over `projectiveFeasibleSet` has the exact same maximizer set as maximizing the projective Tsallis
entropy. -/
theorem argmaxSet_projectiveEntropy_eq_tsallis {μ₀ : Measure X} {γ : ℝ} {m : ℕ}
    {T : X → (Fin m → ℝ)} {τ : Fin m → ℝ} {F : ℝ → ℝ}
    (hγ_gt : -1 < γ) (hγ_ne : γ ≠ 0) (hF : IsAdmissibleTransform γ F) :
    argmaxSet (projectiveFeasibleSet μ₀ γ T τ) (projectiveEntropy μ₀ γ F) =
      argmaxSet (projectiveFeasibleSet μ₀ γ T τ) (projectiveEntropy μ₀ γ (tsallisTransform γ)) := by
  ext q
  simp only [mem_argmaxSet_iff, projectiveEntropy_def]
  exact and_congr_right fun _ ↦ forall₂_congr fun r _ ↦ admissibleTransform_le_iff hγ_gt hγ_ne
    hF (isAdmissibleTransform_tsallisTransform γ) (projectivePower_pos hγ_gt r)
    (projectivePower_pos hγ_gt q)

/-- Global `μ₀`-almost-everywhere uniqueness of maximum-entropy optimizers on any convex subset
`C ⊆ positiveCone μ₀ γ` for `-1 < γ`, `γ ≠ 0`, and any `γ`-admissible transform `F`. -/
theorem ae_eq_of_mem_argmaxSet_sectionEntropy_of_convex {μ₀ : Measure X} {γ : ℝ}
    {C : Set (X → ℝ)} {F : ℝ → ℝ} {p₁ p₂ : X → ℝ}
    (hC_sub : C ⊆ positiveCone μ₀ γ) (hC_conv : Convex ℝ C)
    (hγ_gt : -1 < γ) (hγ_ne : γ ≠ 0) (hF : IsAdmissibleTransform γ F)
    (hp₁ : p₁ ∈ argmaxSet C (sectionEntropy μ₀ γ F))
    (hp₂ : p₂ ∈ argmaxSet C (sectionEntropy μ₀ γ F)) :
    p₁ =ᵐ[μ₀] p₂ := by
  have hp₁_cone := mem_positiveCone_iff.mp (hC_sub hp₁.1)
  have hp₂_cone := mem_positiveCone_iff.mp (hC_sub hp₂.1)
  let p_mid : X → ℝ := (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂
  have hmid_C : p_mid ∈ C := hC_conv hp₁.1 hp₂.1 (by positivity) (by positivity) (by norm_num)
  have hmid_cone := mem_positiveCone_iff.mp (hC_sub hmid_C)
  have hF_eq := le_antisymm (hp₂.2 p₁ hp₁.1) (hp₁.2 p₂ hp₂.1)
  have hI₁_pos := integral_rpow_pos_of_mem_positiveCone hγ_gt (hC_sub hp₁.1)
  have hI₂_pos := integral_rpow_pos_of_mem_positiveCone hγ_gt (hC_sub hp₂.1)
  have hIm_pos := integral_rpow_pos_of_mem_positiveCone hγ_gt (hC_sub hmid_C)
  have havg_int : Integrable
      (fun x ↦ (1 / 2 : ℝ) * (p₁ x) ^ (1 + γ) + (1 / 2 : ℝ) * (p₂ x) ^ (1 + γ)) μ₀ :=
    (hp₁_cone.2.2.2.const_mul _).add (hp₂_cone.2.2.2.const_mul _)
  rcases lt_or_gt_of_ne hγ_ne with hneg | hpos
  · have hmono := hF.2 ⟨hγ_gt, hneg⟩
    have hI_eq : ∫ x, (p₁ x) ^ (1 + γ) ∂μ₀ = ∫ x, (p₂ x) ^ (1 + γ) ∂μ₀ :=
      hmono.injOn hI₁_pos hI₂_pos hF_eq
    have hIm_le := (hmono.le_iff_le hIm_pos hI₁_pos).mp (hp₁.2 p_mid hmid_C)
    have hsconc := Real.strictConcaveOn_rpow (p := 1 + γ) (by linarith) (by linarith)
    have hpt_le : ∀ x, (1 / 2 : ℝ) * (p₁ x) ^ (1 + γ) + (1 / 2 : ℝ) * (p₂ x) ^ (1 + γ) ≤
        (p_mid x) ^ (1 + γ) := fun x ↦ hsconc.concaveOn.2 (hp₁_cone.1 x) (hp₂_cone.1 x)
      (by positivity) (by positivity) (by norm_num)
    have havg_val : ∫ x, ((1 / 2 : ℝ) * (p₁ x) ^ (1 + γ) + (1 / 2 : ℝ) * (p₂ x) ^ (1 + γ)) ∂μ₀ =
        ∫ x, (p₁ x) ^ (1 + γ) ∂μ₀ := by
      rw [integral_add (hp₁_cone.2.2.2.const_mul _) (hp₂_cone.2.2.2.const_mul _),
        integral_const_mul, integral_const_mul, ← hI_eq]; ring
    have hae_eq := (integral_eq_iff_of_ae_le havg_int hmid_cone.2.2.2
      (Filter.Eventually.of_forall hpt_le)).mp
      (havg_val.trans (le_antisymm (havg_val ▸ integral_mono havg_int hmid_cone.2.2.2 hpt_le)
        hIm_le))
    filter_upwards [hae_eq] with x hx
    by_contra hne
    exact (hsconc.2 (hp₁_cone.1 x) (hp₂_cone.1 x) hne
      (by positivity : (0 : ℝ) < 1 / 2) (by positivity : (0 : ℝ) < 1 / 2) (by norm_num)).ne hx
  · have hanti := hF.1 hpos
    have hI_eq : ∫ x, (p₁ x) ^ (1 + γ) ∂μ₀ = ∫ x, (p₂ x) ^ (1 + γ) ∂μ₀ :=
      hanti.injOn hI₁_pos hI₂_pos hF_eq
    have hI₁_le := (hanti.le_iff_ge hIm_pos hI₁_pos).mp (hp₁.2 p_mid hmid_C)
    have hsconv := strictConvexOn_rpow (p := 1 + γ) (by linarith)
    have hpt_le : ∀ x, (p_mid x) ^ (1 + γ) ≤
        (1 / 2 : ℝ) * (p₁ x) ^ (1 + γ) + (1 / 2 : ℝ) * (p₂ x) ^ (1 + γ) :=
      fun x ↦ hsconv.convexOn.2 (hp₁_cone.1 x) (hp₂_cone.1 x)
        (by positivity) (by positivity) (by norm_num)
    have havg_val : ∫ x, ((1 / 2 : ℝ) * (p₁ x) ^ (1 + γ) + (1 / 2 : ℝ) * (p₂ x) ^ (1 + γ)) ∂μ₀ =
        ∫ x, (p₁ x) ^ (1 + γ) ∂μ₀ := by
      rw [integral_add (hp₁_cone.2.2.2.const_mul _) (hp₂_cone.2.2.2.const_mul _),
        integral_const_mul, integral_const_mul, ← hI_eq]; ring
    have hae_eq := (integral_eq_iff_of_ae_le hmid_cone.2.2.2 havg_int
      (Filter.Eventually.of_forall hpt_le)).mp
      ((le_antisymm (havg_val ▸ integral_mono hmid_cone.2.2.2 havg_int hpt_le) hI₁_le).trans
        havg_val.symm)
    filter_upwards [hae_eq] with x hx
    by_contra hne
    exact (hsconv.2 (hp₁_cone.1 x) (hp₂_cone.1 x) hne
      (by positivity : (0 : ℝ) < 1 / 2) (by positivity : (0 : ℝ) < 1 / 2) (by norm_num)).ne hx

/-- Unconditional `μ₀`-almost-everywhere uniqueness of maximum-entropy optimizers on the
moment-constrained feasible section `feasibleSection μ₀ γ T τ`. -/
theorem ae_eq_of_mem_argmaxSet_sectionEntropy {μ₀ : Measure X} {γ : ℝ} {m : ℕ}
    {T : X → (Fin m → ℝ)} {τ : Fin m → ℝ} {F : ℝ → ℝ} {p₁ p₂ : X → ℝ}
    (hγ_gt : -1 < γ) (hγ_ne : γ ≠ 0) (hF : IsAdmissibleTransform γ F)
    (hp₁ : p₁ ∈ argmaxSet (feasibleSection μ₀ γ T τ) (sectionEntropy μ₀ γ F))
    (hp₂ : p₂ ∈ argmaxSet (feasibleSection μ₀ γ T τ) (sectionEntropy μ₀ γ F)) :
    p₁ =ᵐ[μ₀] p₂ :=
  ae_eq_of_mem_argmaxSet_sectionEntropy_of_convex feasibleSection_subset_positiveCone
    (convex_feasibleSection hγ_gt) hγ_gt hγ_ne hF hp₁ hp₂

/-- Universality across the Hölder entropy and score class over `feasibleSection μ₀ γ T τ`:
Tsallis entropy, Rényi entropy, logarithmic gamma score, Bregman–Hölder potential (`0 < κ * γ`),
dual homogeneous potential, diagonal Hölder composite score (`0 < γ`, `φ 1 = -1`), diagonal
pseudo-spherical score (`0 < γ`), and reverse-Hölder generalized score (`-1 < γ < 0`) all share the
exact same set of global maximizers. -/
theorem holder_class_argmaxSet_universality {μ₀ : Measure X} {γ : ℝ} {m : ℕ}
    (T : X → (Fin m → ℝ)) (τ : Fin m → ℝ) (hγ_gt : -1 < γ) (hγ_ne : γ ≠ 0) :
    let C := feasibleSection μ₀ γ T τ
    let M := argmaxSet C (tsallisSectionEntropy μ₀ γ)
    argmaxSet C (sectionEntropy μ₀ γ (renyiTransform γ)) = M ∧
      argmaxSet C (sectionEntropy μ₀ γ (logGammaTransform γ)) = M ∧
      (∀ κ : ℝ, 0 < κ * γ →
        argmaxSet C (sectionEntropy μ₀ γ (bregmanHolderTransform γ κ)) = M) ∧
      argmaxSet C (sectionEntropy μ₀ γ (dualHomogeneousTransform γ)) = M ∧
      (0 < γ → ∀ φ : ℝ → ℝ, φ 1 = -1 →
        argmaxSet C (fun p ↦ holderCompositeScore μ₀ γ φ p p) = M) ∧
      (0 < γ → argmaxSet C (fun p ↦ pseudoSphericalScore μ₀ γ p p) = M) ∧
      (γ < 0 → argmaxSet C (sectionEntropy μ₀ γ reverseHolderTransform) = M) := by
  refine ⟨argmaxSet_sectionEntropy_eq_tsallis hγ_gt hγ_ne (isAdmissibleTransform_renyiTransform γ),
    argmaxSet_sectionEntropy_eq_tsallis hγ_gt hγ_ne (isAdmissibleTransform_logGammaTransform γ),
    fun κ hκγ ↦ argmaxSet_sectionEntropy_eq_tsallis hγ_gt hγ_ne
      (isAdmissibleTransform_bregmanHolderTransform hκγ),
    argmaxSet_sectionEntropy_eq_tsallis hγ_gt hγ_ne
      (isAdmissibleTransform_dualHomogeneousTransform γ),
    fun hγ_pos φ hφ1 ↦ ?_, fun hγ_pos ↦ ?_,
    fun hγ_neg ↦ argmaxSet_sectionEntropy_eq_tsallis hγ_gt hγ_ne
      (isAdmissibleTransform_reverseHolderTransform hγ_neg)⟩
  · refine (?_ : _ = argmaxSet (feasibleSection μ₀ γ T τ)
        (sectionEntropy μ₀ γ holderScoreTransform)).trans
      (argmaxSet_sectionEntropy_eq_tsallis hγ_gt hγ_ne
        (isAdmissibleTransform_holderScoreTransform hγ_pos))
    ext p
    simp only [mem_argmaxSet_iff]
    refine and_congr_right fun hp ↦ forall₂_congr fun q hq ↦ ?_
    rw [holderCompositeScore_diag hγ_pos hq.1 hφ1, holderCompositeScore_diag hγ_pos hp.1 hφ1,
      sectionEntropy_def, sectionEntropy_def, holderScoreTransform_apply,
      holderScoreTransform_apply]
  · refine (?_ : _ = argmaxSet (feasibleSection μ₀ γ T τ)
        (sectionEntropy μ₀ γ (bregmanHolderTransform γ 1))).trans
      (argmaxSet_sectionEntropy_eq_tsallis hγ_gt hγ_ne
        (isAdmissibleTransform_bregmanHolderTransform (by simpa using hγ_pos)))
    ext p
    simp only [mem_argmaxSet_iff]
    refine and_congr_right fun hp ↦ forall₂_congr fun q hq ↦ ?_
    rw [pseudoSphericalScore_diag hγ_pos hq.1, pseudoSphericalScore_diag hγ_pos hp.1]

/-- On any probability space `(X, μ₀)` and for every `γ : ℝ`, the constant unit density `x ↦ 1`
belongs to `feasibleSection μ₀ γ T (fun j ↦ ∫ x, T x j ∂μ₀)` whenever each `T · j` has integrable
norm, witnessing joint satisfiability of the projective and normalized feasible sets. -/
theorem const_one_mem_feasibleSection (μ₀ : Measure X) [IsProbabilityMeasure μ₀] (γ : ℝ) {m : ℕ}
    (T : X → (Fin m → ℝ)) (hT : ∀ j, Integrable (fun x ↦ |T x j|) μ₀) :
    (fun _ : X ↦ (1 : ℝ)) ∈ feasibleSection μ₀ γ T (fun j ↦ ∫ x, T x j ∂μ₀) := by
  have hone_int : Integrable (fun _ : X ↦ (1 : ℝ)) μ₀ := integrable_const (1 : ℝ)
  have hone_val : ∫ _ : X, (1 : ℝ) ∂μ₀ = 1 := by simp
  have hone_pos : 0 < ∫ _ : X, (1 : ℝ) ∂μ₀ := by rw [hone_val]; exact one_pos
  refine ⟨⟨fun _ ↦ zero_le_one, hone_int, hone_pos, ?_⟩, hone_val, ?_, ?_⟩
  · simpa only [Real.one_rpow] using hone_int
  · intro j
    simpa only [mul_one] using hT j
  · ext j
    simp only [mul_one]

end HolderAndUniversality

end Papers.arxiv_2607_16547
