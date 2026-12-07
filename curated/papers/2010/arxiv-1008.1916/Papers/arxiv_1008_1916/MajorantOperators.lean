module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. P. Ferreira, M. L. N. Goncalves, P. R.
   Oliveira, "Local convergence analysis of inexact Gauss-Newton like methods under majorant
   condition", arXiv:1008.1916v1, https://arxiv.org/abs/1008.1916. Public domain dedication under
   CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1008_1916.MoorePenrosePerturbation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_1008_1916.ScalarMajorant

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.RCLike.Extend
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Operator Perturbation Lemmas and Operator–Majorant Relationships

Formalization of the Hilbert-space operator perturbation lemmas (Section 1.1), domain radius
threshold `κ` (Section 2), linearization error `E_F`, Gauss–Newton step `S_F`, and
operator–majorant relationships (Section 2.2) from Ferreira, Goncalves, and Oliveira,
*Local convergence analysis of inexact Gauss-Newton like methods under majorant condition*
(`arXiv:1008.1916v1`).

## Main declarations

* `Papers.«arxiv-1008.1916».banachLemma`,
  `Papers.«arxiv-1008.1916».injective_of_norm_sub_comp_moorePenrose_lt`, and
  `Papers.«arxiv-1008.1916».moorePenrose_perturbation_bounds`: Section 1.1 Banach and
  Wedin–Stewart Moore–Penrose perturbation lemmas delegated to
  `Papers.«arxiv-1008.1916».MoorePenrosePerturbation`.
* `Papers.«arxiv-1008.1916».domainKappa`, `Papers.«arxiv-1008.1916».domainKappa_def`,
  `Papers.«arxiv-1008.1916».domainKappa_nonneg`, `Papers.«arxiv-1008.1916».domainKappa_le`,
  `Papers.«arxiv-1008.1916».domainKappa_pos`,
  `Papers.«arxiv-1008.1916».ball_subset_of_lt_domainKappa`,
  `Papers.«arxiv-1008.1916».ball_domainKappa_subset`,
  `Papers.«arxiv-1008.1916».domainKappa_min_eq`, and
  `Papers.«arxiv-1008.1916».domainKappa_kappa_eq`: domain radius threshold `κ` and ball inclusion
  properties.
* `Papers.«arxiv-1008.1916».linError`, `Papers.«arxiv-1008.1916».linError_def`,
  `Papers.«arxiv-1008.1916».linError_self`, `Papers.«arxiv-1008.1916».gaussNewtonStep`, and
  `Papers.«arxiv-1008.1916».gaussNewtonStep_def`: operator linearization error `E_F` and
  Gauss–Newton step `S_F`.
* `Papers.«arxiv-1008.1916».wdns_bounds`,
  `Papers.«arxiv-1008.1916».normal_isInvertible_on_ball_min_domainKappa_majorantRho`,
  `Papers.«arxiv-1008.1916».not_strict_lt_wdns_at_xStar`,
  `Papers.«arxiv-1008.1916».norm_linError_le_majorantError`, and
  `Papers.«arxiv-1008.1916».norm_gaussNewtonStep_le`: Section 2.2 operator–majorant estimates and
  boundary counterexample at `xStar`.

## Source correspondence

* Section 1.1, Lemma 1: `banachLemma`.
* Section 1.1, Lemma 2: `injective_of_norm_sub_comp_moorePenrose_lt`.
* Section 1.1, Lemma 3: `moorePenrose_perturbation_bounds`.
* Section 2, Theorem 7 (definition of `κ`): `domainKappa`, `domainKappa_def`,
  `domainKappa_nonneg`, `domainKappa_le`, `domainKappa_pos`, `ball_subset_of_lt_domainKappa`,
  `ball_domainKappa_subset`, `domainKappa_min_eq`, `domainKappa_kappa_eq`.
* Section 2.2, Lemma 12: `wdns_bounds`,
  `normal_isInvertible_on_ball_min_domainKappa_majorantRho`, `not_strict_lt_wdns_at_xStar`.
* Section 2.2, Eq. (7) and Lemma 13: `linError`, `linError_def`,
  `linError_self`, `norm_linError_le_majorantError`.
* Section 2.2, Eq. (9) and Lemma 14: `gaussNewtonStep`,
  `gaussNewtonStep_def`, `norm_gaussNewtonStep_le`.

## Formalization notes

* In Section 2.2, Lemma 12, the second bound is written with a strict inequality `<` on
  `‖F'(x)† - F'(x_*)†‖` for all `x ∈ Ω` with `‖x - x_*‖ < min {ν, κ}`. At `x = x_*`, both sides
  of that inequality equal `0`, so strict `<` fails there, as witnessed by
  `not_strict_lt_wdns_at_xStar` on an explicit overdetermined nonlinear least-squares map
  satisfying every standing hypothesis. We formalize the repaired non-strict bound `≤` in
  `wdns_bounds`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProduct InnerProductSpace Interval

namespace Papers.arxiv_1008_1916

/-! ### Section 1.1 Operator Perturbation Lemmas (Lemmas 1–3) -/

section OperatorPerturbation

/-- Banach perturbation lemma around the identity on a Banach space: if `‖B - 1‖ < 1`, then `B` is
invertible and `‖B.inverse‖ ≤ 1 / (1 - ‖B - 1‖)`. -/
theorem banachLemma {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {B : E →L[𝕜] E} (hB : ‖B - 1‖ < 1) :
    B.IsInvertible ∧ ‖B.inverse‖ ≤ 1 / (1 - ‖B - 1‖) :=
  ⟨isInvertible_of_norm_sub_one_lt hB,
    norm_inverse_le_of_norm_sub_one_lt hB⟩

/-- Closed-range injectivity persistence under Moore–Penrose smallness: if `A : H₁ →L[𝕜] H₂` is
injective with closed range `hA` and `‖(B - A) ∘L moorePenrose A hA‖ < 1`, then `B` is injective
and has closed range. -/
theorem injective_of_norm_sub_comp_moorePenrose_lt {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    (A B : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂))
    (hinj : Function.Injective A) (hE : ‖(B - A) ∘L moorePenrose A hA‖ < 1) :
    Function.Injective B ∧ IsClosed (B.range : Set H₂) :=
  injective_and_isClosed_range_of_norm_comp_moorePenrose_lt
    A B hA hinj hE

/-- Wedin–Stewart Moore–Penrose perturbation bounds for injective closed-range operators
`A, B : H₁ →L[𝕜] H₂` satisfying `‖moorePenrose A hA‖ * ‖B - A‖ < 1`. -/
theorem moorePenrose_perturbation_bounds {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    (A B : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂)) (hB : IsClosed (B.range : Set H₂))
    (hinjA : Function.Injective A) (hE : ‖moorePenrose A hA‖ * ‖B - A‖ < 1) :
    ‖moorePenrose B hB‖ ≤ ‖moorePenrose A hA‖ / (1 - ‖moorePenrose A hA‖ * ‖B - A‖) ∧
      ‖moorePenrose B hB - moorePenrose A hA‖ ≤
        Real.sqrt 2 * ‖moorePenrose A hA‖ ^ 2 * ‖B - A‖ /
          (1 - ‖moorePenrose A hA‖ * ‖B - A‖) :=
  ⟨norm_moorePenrose_le_of_norm_mul_lt A B hA hB hinjA hE,
    norm_moorePenrose_sub_le_of_norm_mul_lt A B hA hB hinjA hE⟩

end OperatorPerturbation

/-! ### Domain radius threshold `κ` (Theorem 7) -/

section DomainKappa

/-- Domain radius threshold `κ := sup {t ∈ [0, R) | B(xStar, t) ⊆ Ω}`. -/
noncomputable def domainKappa {X : Type*} [PseudoMetricSpace X]
    (Ω : Set X) (xStar : X) (R : ℝ) : ℝ :=
  sSup {t ∈ Set.Ico 0 R | Metric.ball xStar t ⊆ Ω}

/-- Definitional unfolding lemma for `domainKappa`. -/
theorem domainKappa_def {X : Type*} [PseudoMetricSpace X] (Ω : Set X) (xStar : X) (R : ℝ) :
    domainKappa Ω xStar R = sSup {t ∈ Set.Ico 0 R | Metric.ball xStar t ⊆ Ω} :=
  rfl

private lemma bddAbove_kappaSet {X : Type*} [PseudoMetricSpace X]
    (Ω : Set X) (xStar : X) (R : ℝ) :
    BddAbove {t ∈ Set.Ico 0 R | Metric.ball xStar t ⊆ Ω} :=
  ⟨R, fun _ ht ↦ ht.1.2.le⟩

/-- Nonnegativity of `domainKappa Ω xStar R`. -/
theorem domainKappa_nonneg {X : Type*} [PseudoMetricSpace X]
    (Ω : Set X) (xStar : X) (R : ℝ) :
    0 ≤ domainKappa Ω xStar R := by
  rw [domainKappa_def]
  exact Real.sSup_nonneg fun _ ht ↦ ht.1.1

/-- Upper bound `domainKappa Ω xStar R ≤ R` whenever `0 ≤ R`. -/
theorem domainKappa_le {X : Type*} [PseudoMetricSpace X] (Ω : Set X) (xStar : X)
    {R : ℝ} (hR : 0 ≤ R) :
    domainKappa Ω xStar R ≤ R := by
  rw [domainKappa_def]
  by_cases hne : {t ∈ Set.Ico 0 R | Metric.ball xStar t ⊆ Ω}.Nonempty
  · exact csSup_le hne fun _ ht ↦ ht.1.2.le
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
    exact hR

/-- Positivity of `domainKappa Ω xStar R` when `Ω` is open, `xStar ∈ Ω`, and `0 < R`. -/
theorem domainKappa_pos {X : Type*} [PseudoMetricSpace X] {Ω : Set X} {xStar : X} {R : ℝ}
    (hΩ : IsOpen Ω) (hxStar : xStar ∈ Ω) (hR : 0 < R) :
    0 < domainKappa Ω xStar R := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ xStar hxStar
  set δ := min (ε / 2) (R / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hR)
  have hδ_lt_R : δ < R := (min_le_right _ _).trans_lt (half_lt_self hR)
  have hδ_ball : Metric.ball xStar δ ⊆ Ω :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (half_le_self hε.le))).trans hball
  have hδ_mem : δ ∈ {t ∈ Set.Ico 0 R | Metric.ball xStar t ⊆ Ω} :=
    ⟨⟨hδ_pos.le, hδ_lt_R⟩, hδ_ball⟩
  rw [domainKappa_def]
  exact hδ_pos.trans_le (le_csSup (bddAbove_kappaSet Ω xStar R) hδ_mem)

/-- Every open ball around `xStar` of radius `t < domainKappa Ω xStar R` is contained in `Ω`. -/
theorem ball_subset_of_lt_domainKappa {X : Type*} [PseudoMetricSpace X]
    {Ω : Set X} {xStar : X} {R t : ℝ} (ht : t < domainKappa Ω xStar R) :
    Metric.ball xStar t ⊆ Ω := by
  rcases le_or_gt t 0 with ht0 | ht0
  · intro x hx
    exfalso
    linarith [Metric.mem_ball.mp hx, dist_nonneg (x := x) (y := xStar)]
  · have hne : {s ∈ Set.Ico 0 R | Metric.ball xStar s ⊆ Ω}.Nonempty := by
      by_contra hemp
      have hk0 : domainKappa Ω xStar R = 0 := by
        rw [domainKappa_def, Set.not_nonempty_iff_eq_empty.1 hemp, Real.sSup_empty]
      linarith
    obtain ⟨s, hs_mem, hts⟩ :=
      exists_lt_of_lt_csSup hne (by simpa only [domainKappa_def] using ht)
    exact (Metric.ball_subset_ball hts.le).trans hs_mem.2

/-- The open ball `Metric.ball xStar (domainKappa Ω xStar R)` is contained in `Ω`. -/
theorem ball_domainKappa_subset {X : Type*} [PseudoMetricSpace X]
    (Ω : Set X) (xStar : X) (R : ℝ) :
    Metric.ball xStar (domainKappa Ω xStar R) ⊆ Ω := by
  intro x hx
  have hdist : dist x xStar < domainKappa Ω xStar R := Metric.mem_ball.mp hx
  have ht_lt : (dist x xStar + domainKappa Ω xStar R) / 2 < domainKappa Ω xStar R := by linarith
  have hx_ball : x ∈ Metric.ball xStar ((dist x xStar + domainKappa Ω xStar R) / 2) :=
    Metric.mem_ball.mpr (by linarith)
  exact ball_subset_of_lt_domainKappa ht_lt hx_ball

/-- Truncating the search bound `R` to any positive `R' ≤ domainKappa Ω xStar R` gives
`domainKappa Ω xStar R' = R'`. -/
theorem domainKappa_min_eq {X : Type*} [PseudoMetricSpace X] {Ω : Set X} {xStar : X} {R R' : ℝ}
    (hR' : 0 < R') (hle : R' ≤ domainKappa Ω xStar R) :
    domainKappa Ω xStar R' = R' := by
  refine le_antisymm (domainKappa_le Ω xStar hR'.le) ?_
  refine le_of_forall_lt fun r hr ↦ ?_
  have hmax_lt : max r 0 < R' := max_lt hr hR'
  have ht_lt_R' : (max r 0 + R') / 2 < R' := by linarith
  have ht_nonneg : 0 ≤ (max r 0 + R') / 2 := by
    have : 0 ≤ max r 0 := le_max_right r 0
    linarith
  have ht_ball : Metric.ball xStar ((max r 0 + R') / 2) ⊆ Ω :=
    ball_subset_of_lt_domainKappa (ht_lt_R'.trans_le hle)
  have ht_mem : (max r 0 + R') / 2 ∈ {s ∈ Set.Ico 0 R' | Metric.ball xStar s ⊆ Ω} :=
    ⟨⟨ht_nonneg, ht_lt_R'⟩, ht_ball⟩
  have hle_sup : (max r 0 + R') / 2 ≤ domainKappa Ω xStar R' := by
    rw [domainKappa_def]
    exact le_csSup (bddAbove_kappaSet Ω xStar R') ht_mem
  have hr_lt_t : r < (max r 0 + R') / 2 := by
    have : r ≤ max r 0 := le_max_left r 0
    linarith
  exact hr_lt_t.trans_le hle_sup

/-- Idempotence of `domainKappa` on its own output when `Ω` is open, `xStar ∈ Ω`, and `0 < R`. -/
theorem domainKappa_kappa_eq {X : Type*} [PseudoMetricSpace X] {Ω : Set X} {xStar : X} {R : ℝ}
    (hΩ : IsOpen Ω) (hxStar : xStar ∈ Ω) (hR : 0 < R) :
    domainKappa Ω xStar (domainKappa Ω xStar R) = domainKappa Ω xStar R :=
  domainKappa_min_eq (domainKappa_pos hΩ hxStar hR) le_rfl

end DomainKappa

/-! ### Linearization error `E_F` (Eq. (7)) and Gauss–Newton step `S_F` -/

section Definitions

/-- Linearization error `E_F(x, y) := F y - (F x + fderiv 𝕜 F x (y - x))` of `F` at `x`. -/
noncomputable def linError (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (F : X → Y) (x y : X) : Y :=
  F y - (F x + fderiv 𝕜 F x (y - x))

/-- Definitional unfolding lemma for `linError`. -/
theorem linError_def (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (F : X → Y) (x y : X) :
    linError 𝕜 F x y = F y - (F x + fderiv 𝕜 F x (y - x)) :=
  rfl

/-- The linearization error at the base point vanishes: `linError 𝕜 F x x = 0`. -/
@[simp, grind =]
theorem linError_self (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (F : X → Y) (x : X) :
    linError 𝕜 F x x = 0 := by
  simp [linError_def]

/-- Exact Gauss–Newton step `S_F(x) := -(moorePenrose (fderiv 𝕜 F x) hx (F x))`. -/
noncomputable def gaussNewtonStep (𝕜 : Type*) [RCLike 𝕜]
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
    (F : X → Y) (x : X) (hx : IsClosed ((fderiv 𝕜 F x).range : Set Y)) : X :=
  -(moorePenrose (fderiv 𝕜 F x) hx (F x))

/-- Definitional unfolding lemma for `gaussNewtonStep`. -/
theorem gaussNewtonStep_def (𝕜 : Type*) [RCLike 𝕜]
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
    (F : X → Y) (x : X) (hx : IsClosed ((fderiv 𝕜 F x).range : Set Y)) :
    gaussNewtonStep 𝕜 F x hx = -(moorePenrose (fderiv 𝕜 F x) hx (F x)) :=
  rfl

end Definitions

/-! ### Section 2.2 Operator–Majorant Relationships (Lemmas 12–14) -/

section MajorantOperators

/-- Operator–majorant well-definedness and Moore–Penrose perturbation estimates on the ball
`‖x - xStar‖ < min (majorantNu β f' R) (domainKappa Ω xStar R)`. -/
theorem wdns_bounds {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
    {Ω : Set X} {F : X → Y} {xStar x : X} {R : ℝ} {f' : ℝ → ℝ}
    (hR : 0 < R)
    (hClosed : IsClosed ((fderiv 𝕜 F xStar).range : Set Y))
    (hinj : Function.Injective (fderiv 𝕜 F xStar))
    (hf'0 : f' 0 = -1)
    (hf'_mono : StrictMonoOn f' (Set.Ico 0 R))
    (hmaj : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Metric.ball xStar (domainKappa Ω xStar R),
      ‖fderiv 𝕜 F y - fderiv 𝕜 F (xStar + (τ : 𝕜) • (y - xStar))‖ ≤
        f' ‖y - xStar‖ - f' (τ * ‖y - xStar‖))
    (hx : ‖x - xStar‖ < min (majorantNu ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖ f' R)
      (domainKappa Ω xStar R)) :
    Function.Injective (fderiv 𝕜 F x) ∧
      IsClosed ((fderiv 𝕜 F x).range : Set Y) ∧
      ((fderiv 𝕜 F x).adjoint ∘L fderiv 𝕜 F x).IsInvertible ∧
      ∀ hx_closed : IsClosed ((fderiv 𝕜 F x).range : Set Y),
        ‖moorePenrose (fderiv 𝕜 F x) hx_closed‖ ≤
            ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖ /
              (1 - ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖ * (f' ‖x - xStar‖ + 1)) ∧
          ‖moorePenrose (fderiv 𝕜 F x) hx_closed - moorePenrose (fderiv 𝕜 F xStar) hClosed‖ ≤
            Real.sqrt 2 * ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖ ^ 2 * (f' ‖x - xStar‖ + 1) /
              (1 - ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖ * (f' ‖x - xStar‖ + 1)) := by
  let A : X →L[𝕜] Y := fderiv 𝕜 F xStar
  let B : X →L[𝕜] Y := fderiv 𝕜 F x
  let β : ℝ := ‖moorePenrose A hClosed‖
  have hx_nu : ‖x - xStar‖ < majorantNu β f' R := lt_of_lt_of_le hx (min_le_left _ _)
  have hx_kappa : x ∈ Metric.ball xStar (domainKappa Ω xStar R) :=
    Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact lt_of_lt_of_le hx (min_le_right _ _))
  have hdiff_le : ‖B - A‖ ≤ f' ‖x - xStar‖ + 1 := by
    have h0 := hmaj 0 ⟨le_rfl, zero_le_one⟩ x hx_kappa
    simpa [A, B, hf'0, sub_neg_eq_add] using h0
  have hadd1_nn : 0 ≤ f' ‖x - xStar‖ + 1 := (norm_nonneg _).trans hdiff_le
  have hprod_f'_lt : β * (f' ‖x - xStar‖ + 1) < 1 :=
    mul_add_one_lt_one_of_lt_majorantNu hR.le (norm_nonneg _) hf'_mono.monotoneOn
      ⟨norm_nonneg _, hx_nu⟩
  have hprod_lt : ‖moorePenrose A hClosed‖ * ‖B - A‖ < 1 :=
    (mul_le_mul_of_nonneg_left hdiff_le (norm_nonneg _)).trans_lt hprod_f'_lt
  obtain ⟨hinjB, hClosedB⟩ :=
    injective_and_isClosed_range_of_norm_moorePenrose_mul_lt
      A B hClosed hinj hprod_lt
  have hnorm_inv : (B.adjoint ∘L B).IsInvertible :=
    isInvertible_adjoint_comp_of_injective B hClosedB hinjB
  refine ⟨hinjB, hClosedB, hnorm_inv, fun hx_closed ↦ ?_⟩
  have hden_pos : 0 < 1 - β * (f' ‖x - xStar‖ + 1) := sub_pos.2 hprod_f'_lt
  have hden_le : 1 - β * (f' ‖x - xStar‖ + 1) ≤ 1 - β * ‖B - A‖ := by
    gcongr
  have hmp_le :=
    norm_moorePenrose_le_of_norm_mul_lt A B hClosed hx_closed hinj hprod_lt
  have hmp_sub_le :=
    norm_moorePenrose_sub_le_of_norm_mul_lt
      A B hClosed hx_closed hinj hprod_lt
  refine ⟨?_, ?_⟩
  · exact hmp_le.trans (div_le_div_of_nonneg_left (norm_nonneg _) hden_pos hden_le)
  · refine hmp_sub_le.trans ?_
    have hnum_nn : 0 ≤ Real.sqrt 2 * β ^ 2 * (f' ‖x - xStar‖ + 1) :=
      mul_nonneg (by positivity) hadd1_nn
    exact div_le_div₀ hnum_nn (by gcongr) hden_pos hden_le

/-- Normal operator invertibility on the convergence ball
`Metric.ball xStar (min (domainKappa Ω xStar R) (majorantRho c β ϑ ω₁ ω₂ f f' R))`. -/
theorem normal_isInvertible_on_ball_min_domainKappa_majorantRho
    {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
    {Ω : Set X} {F : X → Y} {xStar x : X} {R c ϑ ω₁ ω₂ : ℝ} {f f' : ℝ → ℝ}
    (hR : 0 < R)
    (hClosed : IsClosed ((fderiv 𝕜 F xStar).range : Set Y))
    (hinj : Function.Injective (fderiv 𝕜 F xStar))
    (hf'0 : f' 0 = -1) (hf'_cont : ContinuousOn f' (Set.Ico 0 R))
    (hf'_mono : StrictMonoOn f' (Set.Ico 0 R))
    (hmaj : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Metric.ball xStar (domainKappa Ω xStar R),
      ‖fderiv 𝕜 F y - fderiv 𝕜 F (xStar + (τ : 𝕜) • (y - xStar))‖ ≤
        f' ‖y - xStar‖ - f' (τ * ‖y - xStar‖))
    (hx : x ∈ Metric.ball xStar (min (domainKappa Ω xStar R)
      (majorantRho c ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖ ϑ ω₁ ω₂ f f' R))) :
    ((fderiv 𝕜 F x).adjoint ∘L fderiv 𝕜 F x).IsInvertible := by
  have hx_dist : ‖x - xStar‖ < min (domainKappa Ω xStar R)
      (majorantRho c ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖ ϑ ω₁ ω₂ f f' R) := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hx
  have hrho_le :
      majorantRho c ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖ ϑ ω₁ ω₂ f f' R ≤
        majorantNu ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖ f' R :=
    majorantRho_le_majorantNu hR.le hf'0 hf'_cont
  have hx_min : ‖x - xStar‖ <
      min (majorantNu ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖ f' R)
        (domainKappa Ω xStar R) :=
    lt_min ((lt_of_lt_of_le hx_dist (min_le_right _ _)).trans_le hrho_le)
      (lt_of_lt_of_le hx_dist (min_le_left _ _))
  exact (wdns_bounds hR hClosed hinj hf'0 hf'_mono hmaj hx_min).2.2.1

private lemma integral_sub_deriv_eq_of_Ioo {f f' : ℝ → ℝ} {R t : ℝ} (hf0 : f 0 = 0)
    (hderiv : ∀ s ∈ Set.Ico 0 R, HasDerivWithinAt f (f' s) (Set.Ico 0 R) s)
    (hf'_cont : ContinuousOn f' (Set.Ico 0 R)) (ht : t ∈ Set.Ioo 0 R) :
    t * f' t - f t = ∫ τ in (0 : ℝ)..1, (f' t - f' (τ * t)) * t := by
  have hsub_Icc : Set.Icc 0 t ⊆ Set.Ico 0 R := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hf_cont_Icc : ContinuousOn f (Set.Icc 0 t) := fun s hs ↦
    (hderiv s (hsub_Icc hs)).continuousWithinAt.mono hsub_Icc
  have hf_deriv_Ioi : ∀ s ∈ Set.Ioo 0 t, HasDerivWithinAt f (f' s) (Set.Ioi s) s := by
    intro s hs
    have hIoo_sub : Set.Ioo 0 R ∈ 𝓝 s := Ioo_mem_nhds hs.1 (hs.2.trans ht.2)
    have hIco_sub : Set.Ico 0 R ∈ 𝓝 s := mem_of_superset hIoo_sub Set.Ioo_subset_Ico_self
    exact ((hderiv s (hsub_Icc ⟨hs.1.le, hs.2.le⟩)).hasDerivAt hIco_sub).hasDerivWithinAt
  have hf'_int : IntervalIntegrable f' MeasureTheory.volume 0 t :=
    (hf'_cont.mono hsub_Icc).intervalIntegrable_of_Icc ht.1.le
  have hftc : ∫ s in (0 : ℝ)..t, f' s = f t - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1.le hf_cont_Icc hf_deriv_Ioi
      hf'_int
  rw [hf0, sub_zero] at hftc
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ f' t) MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  have hτ_cont : ContinuousOn (fun τ : ℝ ↦ f' (τ * t)) (Set.Icc 0 1) := by
    refine hf'_cont.comp (by fun_prop) fun τ hτ ↦ ?_
    exact ⟨mul_nonneg hτ.1 ht.1.le, (mul_le_of_le_one_left ht.1.le hτ.2).trans_lt ht.2⟩
  have hint_comp : IntervalIntegrable (fun τ : ℝ ↦ f' (τ * t)) MeasureTheory.volume 0 1 :=
    hτ_cont.intervalIntegrable_of_Icc zero_le_one
  have hscale : (∫ τ in (0 : ℝ)..1, f' (τ * t)) * t = ∫ s in (0 : ℝ)..t, f' s := by
    have hsm := intervalIntegral.smul_integral_comp_mul_right f' t (a := 0) (b := 1)
    rw [zero_mul, one_mul, smul_eq_mul, mul_comm] at hsm
    exact hsm
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub hint_const hint_comp,
    intervalIntegral.integral_const, sub_zero, one_smul, sub_mul, hscale, hftc]
  ring

/-- Operator linearization error bound `‖E_F(x, xStar)‖ ≤ e_f(‖x - xStar‖, 0)` on the ball
`‖x - xStar‖ < domainKappa Ω xStar R`. -/
theorem norm_linError_le_majorantError {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {Ω : Set X} {F : X → Y} {xStar x : X} {R : ℝ} {f f' : ℝ → ℝ}
    (hΩ : IsOpen Ω) (hF : ContDiffOn 𝕜 1 F Ω) (hR : 0 < R)
    (hf0 : f 0 = 0)
    (hderiv : ∀ t ∈ Set.Ico 0 R, HasDerivWithinAt f (f' t) (Set.Ico 0 R) t)
    (hf'_cont : ContinuousOn f' (Set.Ico 0 R))
    (hmaj : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Metric.ball xStar (domainKappa Ω xStar R),
      ‖fderiv 𝕜 F y - fderiv 𝕜 F (xStar + (τ : 𝕜) • (y - xStar))‖ ≤
        f' ‖y - xStar‖ - f' (τ * ‖y - xStar‖))
    (hx : ‖x - xStar‖ < domainKappa Ω xStar R) :
    ‖linError 𝕜 F x xStar‖ ≤ majorantError f f' ‖x - xStar‖ 0 := by
  by_cases hxeq : x = xStar
  · subst hxeq
    simp [majorantError_def]
  let : NormedSpace ℝ X := .restrictScalars ℝ 𝕜 X
  let : NormedSpace ℝ Y := .restrictScalars ℝ 𝕜 Y
  have ht_pos : 0 < ‖x - xStar‖ := norm_pos_iff.2 (sub_ne_zero.2 hxeq)
  have ht_R : ‖x - xStar‖ < R := hx.trans_le (domainKappa_le Ω xStar hR.le)
  have ht_Ioo : ‖x - xStar‖ ∈ Set.Ioo 0 R := ⟨ht_pos, ht_R⟩
  have hx_ball : x ∈ Metric.ball xStar (domainKappa Ω xStar R) := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hx
  let γ : ℝ → X := fun τ ↦ xStar + (τ : 𝕜) • (x - xStar)
  have hγ_ball : ∀ τ ∈ Set.Icc (0 : ℝ) 1, γ τ ∈ Metric.ball xStar (domainKappa Ω xStar R) := by
    intro τ hτ
    rw [Metric.mem_ball, dist_eq_norm]
    have hnorm : ‖γ τ - xStar‖ = |τ| * ‖x - xStar‖ := by
      simp only [γ, add_sub_cancel_left, norm_smul, RCLike.norm_ofReal]
    rw [hnorm, abs_of_nonneg hτ.1]
    exact (mul_le_of_le_one_left ht_pos.le hτ.2).trans_lt hx
  have hγ_mem : ∀ τ ∈ Set.Icc (0 : ℝ) 1, γ τ ∈ Ω := fun τ hτ ↦
    ball_domainKappa_subset Ω xStar R (hγ_ball τ hτ)
  have hγ_deriv : ∀ τ : ℝ, HasDerivAt γ (x - xStar) τ := by
    intro τ
    let L : ℝ →L[ℝ] X := (RCLike.ofRealCLM (K := 𝕜)).smulRight (x - xStar)
    have hL : HasDerivAt L (L 1) τ := L.hasFDerivAt.hasDerivAt
    have hL1 : L 1 = x - xStar := by
      simp [L]
    rw [hL1] at hL
    have hL_eq : (fun s : ℝ ↦ xStar + L s) = γ := by
      funext s
      simp [γ, L]
    rw [← hL_eq]
    exact hL.const_add xStar
  have hF_deriv_γ : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ F (γ s)) (fderiv 𝕜 F (γ τ) (x - xStar)) τ := by
    intro τ hτ
    have hdiff_at : DifferentiableAt 𝕜 F (γ τ) :=
      (hF.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds (hγ_mem τ hτ))
    have hfderiv_real : HasFDerivAt F ((fderiv 𝕜 F (γ τ)).restrictScalars ℝ) (γ τ) :=
      hdiff_at.hasFDerivAt.restrictScalars ℝ
    exact hfderiv_real.comp_hasDerivAt τ (hγ_deriv τ)
  have hγ_cont : ContinuousOn γ (Set.Icc 0 1) :=
    fun τ _ ↦ (hγ_deriv τ).continuousAt.continuousWithinAt
  have hfderiv_cont_Ω : ContinuousOn (fderiv 𝕜 F) Ω :=
    hF.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hfderiv_γ_cont : ContinuousOn (fun τ : ℝ ↦ fderiv 𝕜 F (γ τ) (x - xStar)) (Set.Icc 0 1) :=
    (hfderiv_cont_Ω.comp hγ_cont hγ_mem).clm_apply continuousOn_const
  have hint_γ : IntervalIntegrable (fun τ : ℝ ↦ fderiv 𝕜 F (γ τ) (x - xStar))
      MeasureTheory.volume 0 1 :=
    hfderiv_γ_cont.intervalIntegrable_of_Icc zero_le_one
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ fderiv 𝕜 F x (x - xStar))
      MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  have hftc_F : ∫ τ in (0 : ℝ)..1, fderiv 𝕜 F (γ τ) (x - xStar) = F x - F xStar := by
    have h01 : F (γ 1) - F (γ 0) = F x - F xStar := by
      simp [γ]
    rw [← h01]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ hτ ↦ hF_deriv_γ τ (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hτ)) hint_γ
  have hlin_int :
      linError 𝕜 F x xStar =
        ∫ τ in (0 : ℝ)..1, (fderiv 𝕜 F x - fderiv 𝕜 F (γ τ)) (x - xStar) := by
    have hsub :
        ∫ τ in (0 : ℝ)..1, (fderiv 𝕜 F x - fderiv 𝕜 F (γ τ)) (x - xStar) =
          (∫ _ in (0 : ℝ)..1, fderiv 𝕜 F x (x - xStar)) -
            ∫ τ in (0 : ℝ)..1, fderiv 𝕜 F (γ τ) (x - xStar) := by
      simpa only [sub_apply] using
        intervalIntegral.integral_sub hint_const hint_γ
    rw [hsub, intervalIntegral.integral_const, sub_zero, one_smul, hftc_F]
    rw [linError_def, show xStar - x = -(x - xStar) by abel, map_neg]
    abel
  have hnorm_le_int :
      ‖linError 𝕜 F x xStar‖ ≤
        ∫ τ in (0 : ℝ)..1, ‖(fderiv 𝕜 F x - fderiv 𝕜 F (γ τ)) (x - xStar)‖ := by
    rw [hlin_int]
    exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
  have hint_lhs :
      IntervalIntegrable (fun τ : ℝ ↦ ‖(fderiv 𝕜 F x - fderiv 𝕜 F (γ τ)) (x - xStar)‖)
        MeasureTheory.volume 0 1 := by
    have hcont_diff :
        ContinuousOn (fun τ : ℝ ↦ (fderiv 𝕜 F x - fderiv 𝕜 F (γ τ)) (x - xStar))
          (Set.Icc 0 1) :=
      continuousOn_const.sub hfderiv_γ_cont
    exact hcont_diff.norm.intervalIntegrable_of_Icc zero_le_one
  have hint_rhs :
      IntervalIntegrable (fun τ : ℝ ↦ (f' ‖x - xStar‖ - f' (τ * ‖x - xStar‖)) * ‖x - xStar‖)
        MeasureTheory.volume 0 1 := by
    have hτ_cont : ContinuousOn (fun τ : ℝ ↦ f' (τ * ‖x - xStar‖)) (Set.Icc 0 1) := by
      refine hf'_cont.comp (by fun_prop) fun τ hτ ↦ ?_
      exact ⟨mul_nonneg hτ.1 ht_pos.le, (mul_le_of_le_one_left ht_pos.le hτ.2).trans_lt ht_R⟩
    exact ((continuousOn_const.sub hτ_cont).mul_const _).intervalIntegrable_of_Icc zero_le_one
  have hmono_int :
      (∫ τ in (0 : ℝ)..1, ‖(fderiv 𝕜 F x - fderiv 𝕜 F (γ τ)) (x - xStar)‖) ≤
        ∫ τ in (0 : ℝ)..1, (f' ‖x - xStar‖ - f' (τ * ‖x - xStar‖)) * ‖x - xStar‖ := by
    refine intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs fun τ hτ ↦ ?_
    calc
      ‖(fderiv 𝕜 F x - fderiv 𝕜 F (γ τ)) (x - xStar)‖
          ≤ ‖fderiv 𝕜 F x - fderiv 𝕜 F (γ τ)‖ * ‖x - xStar‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ (f' ‖x - xStar‖ - f' (τ * ‖x - xStar‖)) * ‖x - xStar‖ :=
        mul_le_mul_of_nonneg_right (hmaj τ hτ x hx_ball) ht_pos.le
  have hrhs_eq :
      ∫ τ in (0 : ℝ)..1, (f' ‖x - xStar‖ - f' (τ * ‖x - xStar‖)) * ‖x - xStar‖ =
        majorantError f f' ‖x - xStar‖ 0 := by
    rw [← integral_sub_deriv_eq_of_Ioo hf0 hderiv hf'_cont ht_Ioo,
      majorantError_zero_right_of_zero hf0]
  exact hnorm_le_int.trans (hmono_int.trans_eq hrhs_eq)

/-- Gauss–Newton step norm estimate on the ball
`‖x - xStar‖ < min (majorantNu β f' R) (domainKappa Ω xStar R)`. -/
theorem norm_gaussNewtonStep_le {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
    {Ω : Set X} {F : X → Y} {xStar x : X} {R : ℝ} {f f' : ℝ → ℝ}
    (hΩ : IsOpen Ω) (hF : ContDiffOn 𝕜 1 F Ω) (hR : 0 < R)
    (hClosed : IsClosed ((fderiv 𝕜 F xStar).range : Set Y))
    (hinj : Function.Injective (fderiv 𝕜 F xStar))
    (hstat : (fderiv 𝕜 F xStar).adjoint (F xStar) = 0)
    (hf0 : f 0 = 0) (hf'0 : f' 0 = -1)
    (hderiv : ∀ t ∈ Set.Ico 0 R, HasDerivWithinAt f (f' t) (Set.Ico 0 R) t)
    (hf'_cont : ContinuousOn f' (Set.Ico 0 R)) (hf'_mono : StrictMonoOn f' (Set.Ico 0 R))
    (hmaj : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Metric.ball xStar (domainKappa Ω xStar R),
      ‖fderiv 𝕜 F y - fderiv 𝕜 F (xStar + (τ : 𝕜) • (y - xStar))‖ ≤
        f' ‖y - xStar‖ - f' (τ * ‖y - xStar‖))
    (hx_lt : ‖x - xStar‖ <
      min (majorantNu ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖ f' R)
        (domainKappa Ω xStar R))
    (hx_closed : IsClosed ((fderiv 𝕜 F x).range : Set Y)) :
    ‖gaussNewtonStep 𝕜 F x hx_closed‖ ≤
      (‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖ * majorantError f f' ‖x - xStar‖ 0 +
        Real.sqrt 2 * ‖F xStar‖ * ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖ ^ 2 *
          (f' ‖x - xStar‖ + 1)) /
        (1 - ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖ * (f' ‖x - xStar‖ + 1)) +
        ‖x - xStar‖ := by
  let A : X →L[𝕜] Y := fderiv 𝕜 F xStar
  let B : X →L[𝕜] Y := fderiv 𝕜 F x
  let β : ℝ := ‖moorePenrose A hClosed‖
  obtain ⟨hinjB, _, _, hbounds⟩ :=
    wdns_bounds hR hClosed hinj hf'0 hf'_mono hmaj hx_lt
  obtain ⟨hmpB_le, hmp_diff_le⟩ := hbounds hx_closed
  have herr_le : ‖linError 𝕜 F x xStar‖ ≤ majorantError f f' ‖x - xStar‖ 0 :=
    norm_linError_le_majorantError hΩ hF hR hf0 hderiv hf'_cont hmaj
      (lt_of_lt_of_le hx_lt (min_le_right _ _))
  have hmpA_zero : moorePenrose A hClosed (F xStar) = 0 := by
    have hfac :=
      DFunLike.congr_fun
        (inverse_adjoint_comp_comp_adjoint_eq_moorePenrose A hClosed hinj)
        (F xStar)
    rw [← hfac, ContinuousLinearMap.comp_apply, hstat, map_zero]
  have hstep_id :
      gaussNewtonStep 𝕜 F x hx_closed =
        moorePenrose B hx_closed (linError 𝕜 F x xStar) -
          (moorePenrose B hx_closed - moorePenrose A hClosed) (F xStar) + (xStar - x) := by
    rw [gaussNewtonStep_def, linError_def, map_sub, map_add,
      moorePenrose_apply_self B hx_closed hinjB (xStar - x),
      sub_apply, hmpA_zero, sub_zero]
    abel
  have htri :
      ‖gaussNewtonStep 𝕜 F x hx_closed‖ ≤
        ‖moorePenrose B hx_closed‖ * ‖linError 𝕜 F x xStar‖ +
          ‖moorePenrose B hx_closed - moorePenrose A hClosed‖ * ‖F xStar‖ + ‖x - xStar‖ := by
    calc
      ‖gaussNewtonStep 𝕜 F x hx_closed‖
          = ‖moorePenrose B hx_closed (linError 𝕜 F x xStar) -
              (moorePenrose B hx_closed - moorePenrose A hClosed) (F xStar) + (xStar - x)‖ :=
        congrArg norm hstep_id
      _ ≤ ‖moorePenrose B hx_closed (linError 𝕜 F x xStar) -
            (moorePenrose B hx_closed - moorePenrose A hClosed) (F xStar)‖ + ‖xStar - x‖ :=
        norm_add_le _ _
      _ ≤ ‖moorePenrose B hx_closed (linError 𝕜 F x xStar)‖ +
            ‖(moorePenrose B hx_closed - moorePenrose A hClosed) (F xStar)‖ + ‖x - xStar‖ := by
        rw [norm_sub_rev xStar x]
        gcongr
        exact norm_sub_le _ _
      _ ≤ ‖moorePenrose B hx_closed‖ * ‖linError 𝕜 F x xStar‖ +
            ‖moorePenrose B hx_closed - moorePenrose A hClosed‖ * ‖F xStar‖ + ‖x - xStar‖ := by
        gcongr
        · exact ContinuousLinearMap.le_opNorm _ _
        · exact ContinuousLinearMap.le_opNorm _ _
  have hcomb :
      ‖moorePenrose B hx_closed‖ * ‖linError 𝕜 F x xStar‖ +
          ‖moorePenrose B hx_closed - moorePenrose A hClosed‖ * ‖F xStar‖ + ‖x - xStar‖ ≤
        (β / (1 - β * (f' ‖x - xStar‖ + 1))) * majorantError f f' ‖x - xStar‖ 0 +
          (Real.sqrt 2 * β ^ 2 * (f' ‖x - xStar‖ + 1) /
            (1 - β * (f' ‖x - xStar‖ + 1))) * ‖F xStar‖ + ‖x - xStar‖ := by
    have herr_nn : 0 ≤ majorantError f f' ‖x - xStar‖ 0 := (norm_nonneg _).trans herr_le
    have hprod1 :
        ‖moorePenrose B hx_closed‖ * ‖linError 𝕜 F x xStar‖ ≤
          (β / (1 - β * (f' ‖x - xStar‖ + 1))) * majorantError f f' ‖x - xStar‖ 0 :=
      mul_le_mul hmpB_le herr_le (norm_nonneg _) ((norm_nonneg _).trans hmpB_le)
    have hprod2 :
        ‖moorePenrose B hx_closed - moorePenrose A hClosed‖ * ‖F xStar‖ ≤
          (Real.sqrt 2 * β ^ 2 * (f' ‖x - xStar‖ + 1) /
            (1 - β * (f' ‖x - xStar‖ + 1))) * ‖F xStar‖ :=
      mul_le_mul_of_nonneg_right hmp_diff_le (norm_nonneg _)
    linarith
  have hrhs_eq :
      (β / (1 - β * (f' ‖x - xStar‖ + 1))) * majorantError f f' ‖x - xStar‖ 0 +
          (Real.sqrt 2 * β ^ 2 * (f' ‖x - xStar‖ + 1) /
            (1 - β * (f' ‖x - xStar‖ + 1))) * ‖F xStar‖ + ‖x - xStar‖ =
        (β * majorantError f f' ‖x - xStar‖ 0 +
          Real.sqrt 2 * ‖F xStar‖ * β ^ 2 * (f' ‖x - xStar‖ + 1)) /
          (1 - β * (f' ‖x - xStar‖ + 1)) + ‖x - xStar‖ := by
    ring
  exact htri.trans (hcomb.trans_eq hrhs_eq)

/-! ### Counterexample to strict `<` in Lemma 12 at `xStar` -/

private noncomputable def wdnsCounterexampleF
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x 0 + x 0 ^ 2 / 2, 2 * x 1, (1 / 4 : ℝ)]

private noncomputable def wdnsCounterexampleDF (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![(1 + x 0) * v 0, 2 * v 1, 0]
      map_add' := fun u v ↦ by
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' := fun c v ↦ by
        ext i
        fin_cases i <;> simp <;> ring }

private lemma wdnsCounterexampleDF_apply (x v : EuclideanSpace ℝ (Fin 2)) :
    wdnsCounterexampleDF x v = WithLp.toLp 2 ![(1 + x 0) * v 0, 2 * v 1, 0] :=
  rfl

private lemma hasFDerivAt_wdnsCounterexampleF (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt wdnsCounterexampleF (wdnsCounterexampleDF x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) (by positivity : 0 < 2 * c)]
    with h hh
  have hh_lt : ‖h‖ < 2 * c := by simpa only [Metric.mem_ball, dist_zero_right] using hh
  have hh0_le : |h 0| ≤ ‖h‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le h 0
  have hh0_sq : h 0 ^ 2 ≤ ‖h‖ ^ 2 := by
    simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (h 0)]) hh0_le
  have hrem_norm :
      ‖wdnsCounterexampleF (x + h) - wdnsCounterexampleF x - wdnsCounterexampleDF x h‖ =
        h 0 ^ 2 / 2 := by
    have hrem :
        wdnsCounterexampleF (x + h) - wdnsCounterexampleF x - wdnsCounterexampleDF x h =
          WithLp.toLp 2 ![h 0 ^ 2 / 2, 0, 0] := by
      ext i
      fin_cases i
      · simp [wdnsCounterexampleF, wdnsCounterexampleDF_apply]
        ring
      · simp [wdnsCounterexampleF, wdnsCounterexampleDF_apply]
        ring
      · simp [wdnsCounterexampleF, wdnsCounterexampleDF_apply]
    rw [hrem]
    have hsq :
        ‖(WithLp.toLp 2 ![h 0 ^ 2 / 2, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
          (h 0 ^ 2 / 2) ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      change (h 0 ^ 2 / 2) ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = (h 0 ^ 2 / 2) ^ 2
      ring
    have hsqrt := congrArg Real.sqrt hsq
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ h 0 ^ 2 / 2)]
      using hsqrt
  rw [hrem_norm]
  calc
    h 0 ^ 2 / 2 ≤ ‖h‖ ^ 2 / 2 := by linarith
    _ = (‖h‖ / 2) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)

private lemma norm_sub_wdnsCounterexampleDF_le (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖wdnsCounterexampleDF x - wdnsCounterexampleDF y‖ ≤ ‖x - y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  have hxy : |x 0 - y 0| ≤ ‖x - y‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
  have hv0 : |v 0| ≤ ‖v‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
  have hsq :
      ‖(wdnsCounterexampleDF x - wdnsCounterexampleDF y) v‖ ^ 2 ≤ (‖x - y‖ * ‖v‖) ^ 2 := by
    have h0 : ((wdnsCounterexampleDF x - wdnsCounterexampleDF y) v) 0 = (x 0 - y 0) * v 0 := by
      rw [sub_apply, PiLp.sub_apply, wdnsCounterexampleDF_apply,
        wdnsCounterexampleDF_apply]
      change (1 + x 0) * v 0 - (1 + y 0) * v 0 = (x 0 - y 0) * v 0
      ring
    have h1 : ((wdnsCounterexampleDF x - wdnsCounterexampleDF y) v) 1 = 0 := by
      rw [sub_apply, PiLp.sub_apply, wdnsCounterexampleDF_apply,
        wdnsCounterexampleDF_apply]
      change 2 * v 1 - 2 * v 1 = 0
      ring
    have h2 : ((wdnsCounterexampleDF x - wdnsCounterexampleDF y) v) 2 = 0 := by
      rw [sub_apply, PiLp.sub_apply, wdnsCounterexampleDF_apply,
        wdnsCounterexampleDF_apply]
      change (0 : ℝ) - 0 = 0
      ring
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change ((wdnsCounterexampleDF x - wdnsCounterexampleDF y) v 0) ^ 2 +
        ((wdnsCounterexampleDF x - wdnsCounterexampleDF y) v 1) ^ 2 +
        ((wdnsCounterexampleDF x - wdnsCounterexampleDF y) v 2) ^ 2 ≤ (‖x - y‖ * ‖v‖) ^ 2
    rw [h0, h1, h2]
    have hmul : |x 0 - y 0| * |v 0| ≤ ‖x - y‖ * ‖v‖ :=
      mul_le_mul hxy hv0 (abs_nonneg _) (norm_nonneg _)
    have hsq' : (|x 0 - y 0| * |v 0|) ^ 2 ≤ (‖x - y‖ * ‖v‖) ^ 2 :=
      sq_le_sq' (by linarith [mul_nonneg (abs_nonneg (x 0 - y 0)) (abs_nonneg (v 0))]) hmul
    nlinarith [sq_abs (x 0 - y 0), sq_abs (v 0)]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

/-- Counterexample showing that the strict `<` bound on `‖F'(x)† - F'(xStar)†‖` in the
operator–majorant perturbation lemma fails at `x = xStar` on an overdetermined nonlinear
least-squares map `F(x₀, x₁) = (x₀ + x₀ ^ 2 / 2, 2 * x₁, 1 / 4)` satisfying every standing
hypothesis. -/
theorem not_strict_lt_wdns_at_xStar :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
      fun x ↦ WithLp.toLp 2 ![x 0 + x 0 ^ 2 / 2, 2 * x 1, (1 / 4 : ℝ)]
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let xStar : EuclideanSpace ℝ (Fin 2) := 0
    let R : ℝ := 2
    let f : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - t
    let f' : ℝ → ℝ := fun t ↦ t - 1
    let ϑ : ℝ := 0
    let ω₁ : ℝ := 1
    let ω₂ : ℝ := 0
    ∃ hClosed : IsClosed ((fderiv ℝ F xStar).range : Set (EuclideanSpace ℝ (Fin 3))),
      IsOpen Ω ∧ xStar ∈ Ω ∧ 0 < R ∧
        ContDiffOn ℝ 1 F Ω ∧
        (fderiv ℝ F xStar).adjoint (F xStar) = 0 ∧
        Function.Injective (fderiv ℝ F xStar) ∧
        f 0 = 0 ∧ f' 0 = -1 ∧
        (∀ t ∈ Set.Ico 0 R, HasDerivWithinAt f (f' t) (Set.Ico 0 R) t) ∧
        ContinuousOn f' (Set.Ico 0 R) ∧
        ConvexOn ℝ (Set.Ico 0 R) f' ∧
        StrictMonoOn f' (Set.Ico 0 R) ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Metric.ball xStar (domainKappa Ω xStar R),
          ‖fderiv ℝ F x - fderiv ℝ F (xStar + τ • (x - xStar))‖ ≤
            f' ‖x - xStar‖ - f' (τ * ‖x - xStar‖)) ∧
        0 ≤ ϑ ∧ ϑ < 1 ∧ 0 ≤ ω₂ ∧ ω₂ < ω₁ ∧
        let β := ‖moorePenrose (fderiv ℝ F xStar) hClosed‖
        ‖F xStar‖ = 1 / 4 ∧ β = 1 ∧
          majorantAlpha ‖F xStar‖ β f' R = Real.sqrt 2 / 4 ∧
          majorantAlpha ‖F xStar‖ β f' R < 1 ∧
          ω₁ * (majorantAlpha ‖F xStar‖ β f' R +
            majorantAlpha ‖F xStar‖ β f' R * ϑ + ϑ) + ω₂ < 1 ∧
          ‖xStar - xStar‖ < min (majorantNu β f' R) (domainKappa Ω xStar R) ∧
          ¬ (‖moorePenrose (fderiv ℝ F xStar) hClosed -
                moorePenrose (fderiv ℝ F xStar) hClosed‖ <
              Real.sqrt 2 * β ^ 2 * (f' ‖xStar - xStar‖ + 1) /
                (1 - β * (f' ‖xStar - xStar‖ + 1))) := by
  dsimp only
  change ∃ hClosed :
      IsClosed ((fderiv ℝ wdnsCounterexampleF 0).range : Set (EuclideanSpace ℝ (Fin 3))),
      IsOpen Set.univ ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ Set.univ ∧ 0 < (2 : ℝ) ∧
        ContDiffOn ℝ 1 wdnsCounterexampleF Set.univ ∧
        (fderiv ℝ wdnsCounterexampleF 0).adjoint (wdnsCounterexampleF 0) = 0 ∧
        Function.Injective (fderiv ℝ wdnsCounterexampleF 0) ∧
        (0 : ℝ) ^ 2 / 2 - 0 = 0 ∧ (0 : ℝ) - 1 = -1 ∧
        (∀ t ∈ Set.Ico (0 : ℝ) 2,
          HasDerivWithinAt (fun t : ℝ ↦ t ^ 2 / 2 - t) (t - 1) (Set.Ico 0 2) t) ∧
        ContinuousOn (fun t : ℝ ↦ t - 1) (Set.Ico 0 2) ∧
        ConvexOn ℝ (Set.Ico (0 : ℝ) 2) (fun t : ℝ ↦ t - 1) ∧
        StrictMonoOn (fun t : ℝ ↦ t - 1) (Set.Ico 0 2) ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1,
          ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2))
            (domainKappa (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) 0 2),
          ‖fderiv ℝ wdnsCounterexampleF x -
              fderiv ℝ wdnsCounterexampleF (0 + τ • (x - 0))‖ ≤
            (‖x - 0‖ - 1) - (τ * ‖x - 0‖ - 1)) ∧
        (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 ∧
        ‖wdnsCounterexampleF 0‖ = 1 / 4 ∧
          ‖moorePenrose (fderiv ℝ wdnsCounterexampleF 0) hClosed‖ = 1 ∧
          majorantAlpha ‖wdnsCounterexampleF 0‖
            ‖moorePenrose (fderiv ℝ wdnsCounterexampleF 0) hClosed‖ (fun t : ℝ ↦ t - 1) 2 =
              Real.sqrt 2 / 4 ∧
          majorantAlpha ‖wdnsCounterexampleF 0‖
            ‖moorePenrose (fderiv ℝ wdnsCounterexampleF 0) hClosed‖ (fun t : ℝ ↦ t - 1) 2 < 1 ∧
          1 * (majorantAlpha ‖wdnsCounterexampleF 0‖
            ‖moorePenrose (fderiv ℝ wdnsCounterexampleF 0) hClosed‖ (fun t : ℝ ↦ t - 1) 2 +
            majorantAlpha ‖wdnsCounterexampleF 0‖
              ‖moorePenrose (fderiv ℝ wdnsCounterexampleF 0) hClosed‖ (fun t : ℝ ↦ t - 1) 2 * 0 +
            0) + 0 < 1 ∧
          ‖(0 : EuclideanSpace ℝ (Fin 2)) - 0‖ <
            min (majorantNu ‖moorePenrose (fderiv ℝ wdnsCounterexampleF 0) hClosed‖
              (fun t : ℝ ↦ t - 1) 2)
              (domainKappa (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) 0 2) ∧
          ¬ (‖moorePenrose (fderiv ℝ wdnsCounterexampleF 0) hClosed -
                moorePenrose (fderiv ℝ wdnsCounterexampleF 0) hClosed‖ <
              Real.sqrt 2 * ‖moorePenrose (fderiv ℝ wdnsCounterexampleF 0) hClosed‖ ^ 2 *
                ((‖(0 : EuclideanSpace ℝ (Fin 2)) - 0‖ - 1) + 1) /
                (1 - ‖moorePenrose (fderiv ℝ wdnsCounterexampleF 0) hClosed‖ *
                  ((‖(0 : EuclideanSpace ℝ (Fin 2)) - 0‖ - 1) + 1)))
  have hfderiv_eq : ∀ x, fderiv ℝ wdnsCounterexampleF x = wdnsCounterexampleDF x :=
    fun x ↦ (hasFDerivAt_wdnsCounterexampleF x).fderiv
  have hClosed :
      IsClosed ((fderiv ℝ wdnsCounterexampleF 0).range : Set (EuclideanSpace ℝ (Fin 3))) :=
    Submodule.isClosed_of_finiteDimensional _
  have hF_cd : ContDiffOn ℝ 1 wdnsCounterexampleF Set.univ := by
    refine ContDiff.contDiffOn ?_
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x ↦ (hasFDerivAt_wdnsCounterexampleF x).differentiableAt, ?_⟩
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    rw [dist_eq_norm, hfderiv_eq y, hfderiv_eq x]
    exact (norm_sub_wdnsCounterexampleDF_le y x).trans_lt (by simpa only [dist_eq_norm] using hy)
  have hF0_norm : ‖wdnsCounterexampleF 0‖ = 1 / 4 := by
    have hsq : ‖wdnsCounterexampleF 0‖ ^ 2 = (1 / 4 : ℝ) ^ 2 := by
      have h0 : wdnsCounterexampleF 0 0 = 0 := by simp [wdnsCounterexampleF]
      have h1 : wdnsCounterexampleF 0 1 = 0 := by simp [wdnsCounterexampleF]
      have h2 : wdnsCounterexampleF 0 2 = 1 / 4 := by simp [wdnsCounterexampleF]
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      change (wdnsCounterexampleF 0 0) ^ 2 + (wdnsCounterexampleF 0 1) ^ 2 +
          (wdnsCounterexampleF 0 2) ^ 2 = (1 / 4 : ℝ) ^ 2
      rw [h0, h1, h2]
      ring
    have hsqrt := congrArg Real.sqrt hsq
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      using hsqrt
  have hstat : (fderiv ℝ wdnsCounterexampleF 0).adjoint (wdnsCounterexampleF 0) = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    have hadj :
        ⟪(fderiv ℝ wdnsCounterexampleF 0).adjoint (wdnsCounterexampleF 0),
          (fderiv ℝ wdnsCounterexampleF 0).adjoint (wdnsCounterexampleF 0)⟫_ℝ =
          ⟪wdnsCounterexampleF 0,
            (fderiv ℝ wdnsCounterexampleF 0)
              ((fderiv ℝ wdnsCounterexampleF 0).adjoint (wdnsCounterexampleF 0))⟫_ℝ :=
      ContinuousLinearMap.adjoint_inner_left _ _ _
    rw [hadj, hfderiv_eq 0]
    set w := (wdnsCounterexampleDF 0).adjoint (wdnsCounterexampleF 0)
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
    have hw0 : wdnsCounterexampleDF 0 w 0 = w 0 := by simp [wdnsCounterexampleDF_apply]
    have hw1 : wdnsCounterexampleDF 0 w 1 = 2 * w 1 := by simp [wdnsCounterexampleDF_apply]
    have hw2 : wdnsCounterexampleDF 0 w 2 = 0 := by simp [wdnsCounterexampleDF_apply]
    have hf0 : wdnsCounterexampleF 0 0 = 0 := by simp [wdnsCounterexampleF]
    have hf1 : wdnsCounterexampleF 0 1 = 0 := by simp [wdnsCounterexampleF]
    change wdnsCounterexampleDF 0 w 0 * wdnsCounterexampleF 0 0 +
      wdnsCounterexampleDF 0 w 1 * wdnsCounterexampleF 0 1 +
      wdnsCounterexampleDF 0 w 2 * wdnsCounterexampleF 0 2 = 0
    rw [hw0, hw1, hw2, hf0, hf1]
    ring
  have hnorm_lower : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ≤ ‖fderiv ℝ wdnsCounterexampleF 0 v‖ := by
    intro v
    rw [hfderiv_eq 0]
    have hsq : ‖v‖ ^ 2 ≤ ‖wdnsCounterexampleDF 0 v‖ ^ 2 := by
      have hv0 : wdnsCounterexampleDF 0 v 0 = v 0 := by simp [wdnsCounterexampleDF_apply]
      have hv1 : wdnsCounterexampleDF 0 v 1 = 2 * v 1 := by simp [wdnsCounterexampleDF_apply]
      have hv2 : wdnsCounterexampleDF 0 v 2 = 0 := by simp [wdnsCounterexampleDF_apply]
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three,
        Real.norm_eq_abs, sq_abs]
      change v 0 ^ 2 + v 1 ^ 2 ≤ (wdnsCounterexampleDF 0 v 0) ^ 2 +
        (wdnsCounterexampleDF 0 v 1) ^ 2 + (wdnsCounterexampleDF 0 v 2) ^ 2
      rw [hv0, hv1, hv2]
      nlinarith [sq_nonneg (v 1)]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hinj : Function.Injective (fderiv ℝ wdnsCounterexampleF 0) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hle := hnorm_lower v
    rw [hv, norm_zero] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg v))
  have hβ_eq : ‖moorePenrose (fderiv ℝ wdnsCounterexampleF 0) hClosed‖ = 1 := by
    refine le_antisymm ?_ ?_
    · have : CompleteSpace (fderiv ℝ wdnsCounterexampleF 0).range := hClosed.completeSpace_coe
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
      rw [one_mul]
      calc
        ‖moorePenrose (fderiv ℝ wdnsCounterexampleF 0) hClosed y‖
            ≤ ‖fderiv ℝ wdnsCounterexampleF 0
                (moorePenrose (fderiv ℝ wdnsCounterexampleF 0) hClosed y)‖ := hnorm_lower _
        _ = ‖(fderiv ℝ wdnsCounterexampleF 0).range.starProjection y‖ := by
          rw [apply_moorePenrose_eq_starProjection (fderiv ℝ wdnsCounterexampleF 0) hClosed y]
        _ ≤ ‖y‖ := (fderiv ℝ wdnsCounterexampleF 0).range.norm_starProjection_apply_le y
    · let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
      have he₀_norm : ‖e₀‖ = 1 := by
        have hsq : ‖e₀‖ ^ 2 = 1 := by
          simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
          change e₀ 0 ^ 2 + e₀ 1 ^ 2 = 1
          have h0 : e₀ 0 = 1 := rfl
          have h1 : e₀ 1 = 0 := rfl
          rw [h0, h1]
          ring
        have hsqrt := congrArg Real.sqrt hsq
        simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] using hsqrt
      have hFe₀_norm : ‖fderiv ℝ wdnsCounterexampleF 0 e₀‖ = 1 := by
        rw [hfderiv_eq 0]
        have hsq : ‖wdnsCounterexampleDF 0 e₀‖ ^ 2 = 1 := by
          simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
          change (wdnsCounterexampleDF 0 e₀ 0) ^ 2 + (wdnsCounterexampleDF 0 e₀ 1) ^ 2 +
            (wdnsCounterexampleDF 0 e₀ 2) ^ 2 = 1
          have h0 : wdnsCounterexampleDF 0 e₀ 0 = 1 := by
            simp [wdnsCounterexampleDF_apply, e₀]
          have h1 : wdnsCounterexampleDF 0 e₀ 1 = 0 := by
            simp [wdnsCounterexampleDF_apply, e₀]
          have h2 : wdnsCounterexampleDF 0 e₀ 2 = 0 := by
            simp [wdnsCounterexampleDF_apply]
          rw [h0, h1, h2]
          ring
        have hsqrt := congrArg Real.sqrt hsq
        simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] using hsqrt
      have hle :=
        norm_le_norm_moorePenrose_mul_norm_apply
          (fderiv ℝ wdnsCounterexampleF 0) hClosed hinj e₀
      rwa [he₀_norm, hFe₀_norm, mul_one] at hle
  have hfderiv_diff : ∀ t ∈ Set.Ico (0 : ℝ) 2,
      HasDerivWithinAt (fun t : ℝ ↦ t ^ 2 / 2 - t) (t - 1) (Set.Ico 0 2) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - t) (2 * t ^ (2 - 1) / 2 - 1) t :=
      ((hasDerivAt_pow 2 t).div_const 2).sub (hasDerivAt_id t)
    have h2 : 2 * t ^ (2 - 1) / 2 - 1 = t - 1 := by ring
    exact (h2 ▸ h1).hasDerivWithinAt
  have hf'_cont : ContinuousOn (fun t : ℝ ↦ t - 1) (Set.Ico 0 2) := by fun_prop
  have hf'_conv : ConvexOn ℝ (Set.Ico (0 : ℝ) 2) (fun t : ℝ ↦ t - 1) :=
    (convexOn_id (convex_Ico 0 2)).sub (concaveOn_const 1 (convex_Ico 0 2))
  have hf'_smono : StrictMonoOn (fun t : ℝ ↦ t - 1) (Set.Ico 0 2) :=
    fun _ _ _ _ h ↦ sub_lt_sub_right h 1
  have hmaj : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2))
        (domainKappa (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) 0 2),
      ‖fderiv ℝ wdnsCounterexampleF x -
          fderiv ℝ wdnsCounterexampleF (0 + τ • (x - 0))‖ ≤
        (‖x - 0‖ - 1) - (τ * ‖x - 0‖ - 1) := by
    intro τ hτ x _
    rw [hfderiv_eq x, hfderiv_eq (0 + τ • (x - 0)), zero_add, sub_zero]
    have hle := norm_sub_wdnsCounterexampleDF_le x (τ • x)
    have hnorm_smul : ‖x - τ • x‖ = (1 - τ) * ‖x‖ := by
      have hsub : x - τ • x = (1 - τ) • x := by
        rw [sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hτ.2)]
    rw [hnorm_smul] at hle
    linarith
  have hrderiv : rightDerivZero (fun t : ℝ ↦ t - 1) 2 = 1 := by
    rw [rightDerivZero_def]
    have himg : ((fun u : ℝ ↦ ((u - 1) - ((0 : ℝ) - 1)) / u) '' Set.Ioo 0 2) = {1} := by
      ext y
      simp only [Set.mem_image, Set.mem_Ioo, Set.mem_singleton_iff]
      constructor
      · rintro ⟨u, hu, rfl⟩
        field_simp [hu.1.ne']
        ring
      · rintro rfl
        refine ⟨1, by norm_num, by norm_num⟩
    rw [himg, csInf_singleton]
  have halpha_eq : majorantAlpha ‖wdnsCounterexampleF 0‖
      ‖moorePenrose (fderiv ℝ wdnsCounterexampleF 0) hClosed‖ (fun t : ℝ ↦ t - 1) 2 =
      Real.sqrt 2 / 4 := by
    rw [majorantAlpha_def, hF0_norm, hβ_eq, hrderiv]
    ring
  have halpha_lt : Real.sqrt 2 / 4 < 1 := by
    have hsqrt_lt : Real.sqrt 2 < 4 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hnu_pos : 0 < majorantNu ‖moorePenrose (fderiv ℝ wdnsCounterexampleF 0) hClosed‖
      (fun t : ℝ ↦ t - 1) 2 :=
    majorantNu_pos zero_lt_two (by norm_num) hf'_cont
  have hkappa_pos : 0 < domainKappa (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) 0 2 :=
    domainKappa_pos isOpen_univ (Set.mem_univ 0) zero_lt_two
  refine ⟨hClosed, isOpen_univ, Set.mem_univ 0, zero_lt_two, hF_cd, hstat, hinj,
    by norm_num, by norm_num, hfderiv_diff, hf'_cont, hf'_conv, hf'_smono, hmaj,
    le_rfl, zero_lt_one, le_rfl, zero_lt_one, hF0_norm, hβ_eq, halpha_eq,
    by rwa [halpha_eq], ?_, ?_, ?_⟩
  · simpa only [halpha_eq, mul_zero, add_zero, one_mul] using halpha_lt
  · simpa only [sub_self, norm_zero] using lt_min hnu_pos hkappa_pos
  · simp [hβ_eq]

end MajorantOperators

end Papers.arxiv_1008_1916
