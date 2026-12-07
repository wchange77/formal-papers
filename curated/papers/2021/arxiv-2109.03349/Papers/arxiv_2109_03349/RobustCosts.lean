module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heng Yang, Luca Carlone, "Certifiably
   Optimal Outlier-Robust Geometric Perception: Semidefinite Relaxations and Scalable Global
   Optimization", arXiv:2109.03349 (v1), https://arxiv.org/abs/2109.03349. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Finite.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2109_03349.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Outlier-Robust Cost Functions and Polynomial Optimization Reformulations

Formalizes the seven outlier-robust M-estimation cost functions, their Black-Rangarajan and
slack variational identities, their exact `SemialgebraicPOP` reformulations, and the comparison
between truncated least squares and alternative losses from Heng Yang and Luca Carlone,
*Certifiably Optimal Outlier-Robust Geometric Perception: Semidefinite Relaxations and Scalable
Global Optimization* (`arXiv:2109.03349v1`), verified under standard Lean axioms.

## Source correspondence

Corresponds to `arXiv:2109.03349v1`:
- `\label{prop:robustaspop}` (`sections/robust-pop.tex`) and `\label{sec:app-proof-robust-pop}`,
  `\eqref{eq:mcidentity}`, `\eqref{eq:dualMC}`, `\eqref{eq:GMidentity}`, `\eqref{eq:dualGM}`,
  `\eqref{eq:dualTB}`, `\eqref{eq:huberafterabs}` (`sections/app-proof-robust-pop.tex`):
  `mcCost`, `gmCost`, `tbCost`, `l1Cost`, `huberCost`, `adaptiveCost`, `adaptiveConstraint`,
  `tlsCost_eq_sInf`, `mcCost_eq_sInf`, `isMinOn_gmDual_Icc`, `gmCost_eq_sInf_sqrt`,
  `isMinOn_tbDual_Icc`, `tbCost_eq_sInf_rpow`, `l1SlackSet_eq_singleton`, `l1Cost_eq_sInf`,
  `huberCost_eq_sInf`, `adaptiveSlackSet_eq_singleton`, `adaptiveCost_eq_sInf`,
  `mcPolyOptProblem`, `gmPolyOptProblem`, `tbPolyOptProblem`, `l1PolyOptProblem`,
  `huberPolyOptProblem`, `adaptivePolyOptProblem`, `tls_robust_as_pop`, `mc_robust_as_pop`,
  `gm_robust_as_pop`, `tb_robust_as_pop`, `l1_robust_as_pop`, `huber_robust_as_pop`,
  `adaptive_robust_as_pop`.
- `\label{remark:TLSvsothers}` (`sections/robust-pop.tex`): `tlsCost_eq_one_of_lt_abs`,
  `mcCost_eq_one_of_lt_abs`, `tbCost_eq_one_third_of_lt_abs`, `strictMonoOn_l1Cost_Ici`,
  `tendsto_l1Cost_atTop`, `strictMonoOn_huberCost_Ici`, `tendsto_huberCost_atTop`,
  `strictMonoOn_gmCost_Ici`, `mcInlierAmbiguityProblem`,
  `mcInlierAmbiguity_infinite_mc_unique_tls`, `two_mul_den_le_totalDegree_adaptiveConstraintPoly`,
  `two_mul_den_le_totalDegree_adaptivePolyOptProblem`.

## Formalization notes

In `sections/app-proof-robust-pop.tex` (`arXiv:2109.03349v1`), displayed equation `\tag{ADT}`
omits `γ_i ≥ 0` (unlike `\tag{L1}` and `\tag{HB}`), and `\tag{L1}`, `\tag{HB}`, `\tag{ADT}` omit
`+ ψ(x)` (`\tag{HB}` also writes `r^2(x, z_i^2)` for `r^2(x, z_i)`). Because `γ_i` enters
`h(γ_i, r^2)` only via `γ_i^{2q}`, negative roots `-((r^2 / β_i^2) / |s - 2| + 1)^{s / 2}` satisfy
`h(γ_i, r^2) = 0`; when `0 < s` (`s ≠ 2`), `|s - 2| / s > 0` selects the negative root, giving
optimal value `-4 ≠ 0` on `SO(3)` single rotation averaging (`optVal_unguardedAdaptiveSO3POP`).
Adding `γ_i ≥ 0` (and `+ ψ(x)`) in `adaptivePolyOptProblem` restores exact equivalence.
-/

public section
namespace Papers.arxiv_2109_03349

open scoped Topology
open MvPolynomial Optimization.SumOfSquares

/-! ### Seven Outlier-Robust Cost Functions -/

/-- Maximum consensus (MC) robust cost: `0` on `|r| ≤ β` and `1` otherwise. -/
noncomputable def mcCost (r β : ℝ) : ℝ := if |r| ≤ β then 0 else 1
/-- Unapplied definitional equality for `mcCost`. -/
theorem mcCost_def : mcCost = fun r β ↦ if |r| ≤ β then 0 else 1 := by rfl
/-- Pointwise evaluation of `mcCost`. -/
@[simp, grind =] theorem mcCost_apply (r β : ℝ) : mcCost r β = if |r| ≤ β then 0 else 1 := by rfl

/-- Geman-McClure (GM) robust cost `(r ^ 2 / β ^ 2) / (1 + r ^ 2 / β ^ 2)`. -/
noncomputable def gmCost (r β : ℝ) : ℝ := (r ^ 2 / β ^ 2) / (1 + r ^ 2 / β ^ 2)
/-- Unapplied definitional equality for `gmCost`. -/
theorem gmCost_def : gmCost = fun r β ↦ (r ^ 2 / β ^ 2) / (1 + r ^ 2 / β ^ 2) := by rfl
/-- Pointwise evaluation of `gmCost`. -/
@[simp, grind =] theorem gmCost_apply (r β : ℝ) :
    gmCost r β = (r ^ 2 / β ^ 2) / (1 + r ^ 2 / β ^ 2) := by rfl

/-- Tukey's biweight (TB) robust cost: `r^2/β^2 - r^4/β^4 + r^6/(3 β^6)` on `|r| ≤ β`, else `1/3`.
-/
noncomputable def tbCost (r β : ℝ) : ℝ :=
  if |r| ≤ β then r ^ 2 / β ^ 2 - r ^ 4 / β ^ 4 + r ^ 6 / (3 * β ^ 6) else 1 / 3
/-- Unapplied definitional equality for `tbCost`. -/
theorem tbCost_def : tbCost = fun r β ↦
    if |r| ≤ β then r ^ 2 / β ^ 2 - r ^ 4 / β ^ 4 + r ^ 6 / (3 * β ^ 6) else 1 / 3 := by rfl
/-- Pointwise evaluation of `tbCost`. -/
@[simp, grind =] theorem tbCost_apply (r β : ℝ) : tbCost r β =
    if |r| ≤ β then r ^ 2 / β ^ 2 - r ^ 4 / β ^ 4 + r ^ 6 / (3 * β ^ 6) else 1 / 3 := by rfl

/-- L1 robust cost `|r| / β`. -/
noncomputable def l1Cost (r β : ℝ) : ℝ := |r| / β
/-- Unapplied definitional equality for `l1Cost`. -/
theorem l1Cost_def : l1Cost = fun r β ↦ |r| / β := by rfl
/-- Pointwise evaluation of `l1Cost`. -/
@[simp, grind =] theorem l1Cost_apply (r β : ℝ) : l1Cost r β = |r| / β := by rfl

/-- Huber robust cost (`r^2 / (2 β^2)` on `|r| ≤ β` and `|r| / β - 1 / 2` otherwise). -/
noncomputable def huberCost (r β : ℝ) : ℝ :=
  if |r| ≤ β then r ^ 2 / (2 * β ^ 2) else |r| / β - 1 / 2
/-- Unapplied definitional equality for `huberCost`. -/
theorem huberCost_def : huberCost = fun r β ↦
    if |r| ≤ β then r ^ 2 / (2 * β ^ 2) else |r| / β - 1 / 2 := by rfl
/-- Pointwise evaluation of `huberCost`. -/
@[simp, grind =] theorem huberCost_apply (r β : ℝ) :
    huberCost r β = if |r| ≤ β then r ^ 2 / (2 * β ^ 2) else |r| / β - 1 / 2 := by rfl

/-- Barron's adaptive robust kernel for rational shape parameter `s : ℚ`. -/
noncomputable def adaptiveCost (s : ℚ) (r β : ℝ) : ℝ :=
  |(s : ℝ) - 2| / (s : ℝ) * (((r ^ 2 / β ^ 2) / |(s : ℝ) - 2| + 1) ^ ((s : ℝ) / 2) - 1)
/-- Unapplied definitional equality for `adaptiveCost`. -/
theorem adaptiveCost_def (s : ℚ) : adaptiveCost s = fun r β ↦
    |(s : ℝ) - 2| / (s : ℝ) * (((r ^ 2 / β ^ 2) / |(s : ℝ) - 2| + 1) ^ ((s : ℝ) / 2) - 1) := by rfl
/-- Pointwise evaluation of `adaptiveCost`. -/
@[simp, grind =] theorem adaptiveCost_apply (s : ℚ) (r β : ℝ) : adaptiveCost s r β =
    |(s : ℝ) - 2| / (s : ℝ) * (((r ^ 2 / β ^ 2) / |(s : ℝ) - 2| + 1) ^ ((s : ℝ) / 2) - 1) := by rfl

/-- Polynomial residual `h(γ, sqRes)` clearing rational exponent `s = p / q` in `adaptiveCost`. -/
noncomputable def adaptiveConstraint (s : ℚ) (γ sqRes β : ℝ) : ℝ :=
  if 0 < s.num then γ ^ (2 * s.den) - ((sqRes / β ^ 2) / |(s : ℝ) - 2| + 1) ^ s.num.natAbs
  else γ ^ (2 * s.den) * ((sqRes / β ^ 2) / |(s : ℝ) - 2| + 1) ^ s.num.natAbs - 1
/-- Unapplied definitional equality for `adaptiveConstraint`. -/
theorem adaptiveConstraint_def (s : ℚ) : adaptiveConstraint s = fun γ sqRes β ↦
    if 0 < s.num then γ ^ (2 * s.den) - ((sqRes / β ^ 2) / |(s : ℝ) - 2| + 1) ^ s.num.natAbs
    else γ ^ (2 * s.den) * ((sqRes / β ^ 2) / |(s : ℝ) - 2| + 1) ^ s.num.natAbs - 1 := by rfl
/-- Pointwise evaluation of `adaptiveConstraint`. -/
@[simp, grind =] theorem adaptiveConstraint_apply (s : ℚ) (γ sqRes β : ℝ) :
    adaptiveConstraint s γ sqRes β =
      if 0 < s.num then γ ^ (2 * s.den) - ((sqRes / β ^ 2) / |(s : ℝ) - 2| + 1) ^ s.num.natAbs
      else γ ^ (2 * s.den) * ((sqRes / β ^ 2) / |(s : ℝ) - 2| + 1) ^ s.num.natAbs - 1 := by rfl

/-- Nonnegativity of `tlsCost` for `0 < β`. -/
theorem tlsCost_nonneg (r : ℝ) {β : ℝ} (hβ : 0 < β) : 0 ≤ tlsCost r β := by
  rw [tlsCost_apply]; exact le_min (div_nonneg (sq_nonneg r) (sq_pos_of_pos hβ).le) zero_le_one

/-- Nonnegativity of `mcCost`. -/
theorem mcCost_nonneg (r β : ℝ) : 0 ≤ mcCost r β := by rw [mcCost_apply]; split_ifs <;> norm_num

/-- Nonnegativity of Barron's adaptive cost for `s ∈ ℚ \ {0, 2}` and `0 < β`. -/
theorem adaptiveCost_nonneg {s : ℚ} (hs0 : s ≠ 0) (hs2 : s ≠ 2) (r : ℝ) {β : ℝ} (hβ : 0 < β) :
    0 ≤ adaptiveCost s r β := by
  rw [adaptiveCost_apply]
  have hs2R : 0 < |(s : ℝ) - 2| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hs2))
  have hA : 1 ≤ (r ^ 2 / β ^ 2) / |(s : ℝ) - 2| + 1 :=
    le_add_of_nonneg_left (div_nonneg (div_nonneg (sq_nonneg r) (sq_pos_of_pos hβ).le) hs2R.le)
  rcases lt_or_gt_of_ne (Rat.cast_ne_zero.mpr hs0 : (s : ℝ) ≠ 0) with hs | hs
  · exact mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonneg_of_nonpos hs2R.le hs.le)
      (sub_nonpos.mpr (Real.rpow_le_one_of_one_le_of_nonpos hA (by linarith)))
  · exact mul_nonneg (div_nonneg hs2R.le hs.le)
      (sub_nonneg.mpr (Real.one_le_rpow hA (by linarith)))

/-! ### Pointwise Variational and Slack Reformulation Identities -/

private lemma csInf_image_eq_of_min {α : Type*} {S : Set α} {f : α → ℝ} {x₀ : α}
    (hx₀ : x₀ ∈ S) (hmin : ∀ x ∈ S, f x₀ ≤ f x) : sInf (f '' S) = f x₀ :=
  le_antisymm (csInf_le ⟨f x₀, Set.forall_mem_image.mpr hmin⟩ ⟨x₀, hx₀, rfl⟩)
    (le_csInf ⟨f x₀, x₀, hx₀, rfl⟩ (Set.forall_mem_image.mpr hmin))

private lemma abs_le_iff_sq_le {r β : ℝ} (hβ : 0 < β) : |r| ≤ β ↔ r ^ 2 ≤ β ^ 2 :=
  (sq_abs r) ▸ ⟨fun h ↦ pow_le_pow_left₀ (abs_nonneg r) h 2,
    fun h ↦ le_of_pow_le_pow_left₀ two_ne_zero hβ.le h⟩

private lemma image_Icc_zero_one_sq : (fun θ : ℝ ↦ θ ^ 2) '' Set.Icc 0 1 = Set.Icc 0 1 := by
  ext w; simp only [Set.mem_image, Set.mem_Icc]
  exact ⟨fun ⟨θ, ⟨h0, h1⟩, hw⟩ ↦ ⟨hw ▸ sq_nonneg θ, hw ▸ by nlinarith⟩,
    fun ⟨h0, h1⟩ ↦ ⟨√w, ⟨Real.sqrt_nonneg w, Real.sqrt_le_one.mpr h1⟩, Real.sq_sqrt h0⟩⟩

/-- Binary variational representation of `tlsCost r β` over `θ ∈ {1, -1}` for `0 < β`. -/
theorem tlsCost_eq_sInf (r : ℝ) {β : ℝ} (hβ : 0 < β) :
    sInf ((fun θ : ℝ ↦ (1 + θ) / 2 * (r ^ 2 / β ^ 2) + (1 - θ) / 2) ''
      {θ : ℝ | θ = 1 ∨ θ = -1}) = tlsCost r β := by
  let θ₀ : ℝ := if |r| ≤ β then 1 else -1
  have hval : (1 + θ₀) / 2 * (r ^ 2 / β ^ 2) + (1 - θ₀) / 2 = tlsCost r β := by
    rw [tlsCost_eq_ite hβ]; dsimp [θ₀]; split_ifs <;> ring
  rw [← hval]; refine csInf_image_eq_of_min (by dsimp [θ₀]; split_ifs <;> simp) fun θ hθ ↦ ?_
  rw [hval, tlsCost_apply]; rcases hθ with rfl | rfl <;>
    [linarith [min_le_left (r ^ 2 / β ^ 2) 1]; linarith [min_le_right (r ^ 2 / β ^ 2) 1]]

private lemma mc_fiber_spec {r β : ℝ} (hβ : 0 < β) :
    (∀ θ : ℝ, (θ = 1 ∨ θ = -1) ∧ 0 ≤ -θ * (r ^ 2 - β ^ 2) → mcCost r β ≤ (1 - θ) / 2) ∧
      ∃ θ : ℝ, ((θ = 1 ∨ θ = -1) ∧ 0 ≤ -θ * (r ^ 2 - β ^ 2)) ∧ (1 - θ) / 2 = mcCost r β := by
  refine ⟨fun θ ⟨hθ, _⟩ ↦ ?_, ?_⟩
  · rw [mcCost_apply]; split_ifs with hr
    · rcases hθ with rfl | rfl <;> norm_num
    · have := (abs_le_iff_sq_le hβ).not.mp hr; rcases hθ with rfl | rfl <;> linarith
  · by_cases hr : |r| ≤ β
    · exact ⟨1, ⟨Or.inl rfl, by linarith [(abs_le_iff_sq_le hβ).mp hr]⟩, by simp [mcCost_apply, hr]⟩
    · have := (abs_le_iff_sq_le hβ).not.mp hr
      exact ⟨-1, ⟨Or.inr rfl, by linarith⟩, by simp [mcCost_apply, hr]⟩

/-- Binary slack representation of `mcCost r β` over `θ ∈ {1, -1}` for `0 < β`. -/
theorem mcCost_eq_sInf {r β : ℝ} (hβ : 0 < β) :
    sInf ((fun θ : ℝ ↦ (1 - θ) / 2) ''
      {θ : ℝ | (θ = 1 ∨ θ = -1) ∧ 0 ≤ -θ * (r ^ 2 - β ^ 2)}) = mcCost r β := by
  obtain ⟨hlow, θ₀, hθ₀, hval⟩ := mc_fiber_spec hβ
  rw [← hval]; exact csInf_image_eq_of_min hθ₀ fun θ hθ ↦ hval.trans_le (hlow θ hθ)

/-- The polynomial dual objective `θ ↦ θ^2 (r^2 / β^2) + (θ - 1)^2` on `[0, 1]` attains its
global minimum at `1 / (1 + r^2 / β^2)` with value `gmCost r β` for `0 < β`. -/
theorem isMinOn_gmDual_Icc (r : ℝ) {β : ℝ} (hβ : 0 < β) :
    IsMinOn (fun θ : ℝ ↦ θ ^ 2 * (r ^ 2 / β ^ 2) + (θ - 1) ^ 2) (Set.Icc 0 1)
      (1 / (1 + r ^ 2 / β ^ 2)) ∧
      ((1 / (1 + r ^ 2 / β ^ 2)) ^ 2 * (r ^ 2 / β ^ 2) + (1 / (1 + r ^ 2 / β ^ 2) - 1) ^ 2 =
        gmCost r β) := by
  set a : ℝ := r ^ 2 / β ^ 2
  have ha : 0 ≤ a := div_nonneg (sq_nonneg r) (sq_pos_of_pos hβ).le
  have hid (θ : ℝ) : θ ^ 2 * a + (θ - 1) ^ 2 - a / (1 + a) = (1 + a) * (θ - 1 / (1 + a)) ^ 2 := by
    field_simp [show 1 + a ≠ 0 by linarith]; ring
  have h0 := hid (1 / (1 + a)); simp only [sub_self, sq, mul_zero] at h0
  refine ⟨fun θ _ ↦ ?_, by rw [gmCost_apply]; linarith⟩
  change (1 / (1 + a)) ^ 2 * a + (1 / (1 + a) - 1) ^ 2 ≤ θ ^ 2 * a + (θ - 1) ^ 2
  linarith [hid θ, mul_nonneg (show 0 ≤ 1 + a by linarith) (sq_nonneg (θ - 1 / (1 + a)))]

/-- Polynomial Black-Rangarajan representation of `gmCost r β` over `θ ∈ [0, 1]` for `0 < β`. -/
theorem gmCost_eq_sInf_dual (r : ℝ) {β : ℝ} (hβ : 0 < β) :
    sInf ((fun θ : ℝ ↦ θ ^ 2 * (r ^ 2 / β ^ 2) + (θ - 1) ^ 2) '' Set.Icc 0 1) = gmCost r β := by
  have ha : 0 ≤ r ^ 2 / β ^ 2 := div_nonneg (sq_nonneg r) (sq_pos_of_pos hβ).le
  obtain ⟨hmin, hval⟩ := isMinOn_gmDual_Icc r hβ
  rw [← hval]; exact csInf_image_eq_of_min
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩ hmin

/-- Square-root Black-Rangarajan representation of `gmCost r β` over `w ∈ [0, 1]` for `0 < β`. -/
theorem gmCost_eq_sInf_sqrt (r : ℝ) {β : ℝ} (hβ : 0 < β) :
    sInf ((fun w : ℝ ↦ w * (r ^ 2 / β ^ 2) + (Real.sqrt w - 1) ^ 2) '' Set.Icc 0 1) =
      gmCost r β := by
  rw [← image_Icc_zero_one_sq, ← Set.image_comp, ← gmCost_eq_sInf_dual r hβ]
  exact congrArg sInf (Set.image_congr fun θ hθ ↦ by dsimp; rw [Real.sqrt_sq hθ.1])

/-- Polynomial Black-Rangarajan dual minimizer for Tukey's biweight cost on `[0, 1]` for `0 < β`. -/
theorem isMinOn_tbDual_Icc {r β : ℝ} (hβ : 0 < β) :
    let θStar : ℝ := if |r| ≤ β then 1 - r ^ 2 / β ^ 2 else 0
    θStar ∈ Set.Icc (0 : ℝ) 1 ∧
      IsMinOn (fun θ : ℝ ↦ θ ^ 2 * (r ^ 2 / β ^ 2) + 1 / 3 - θ ^ 2 + 2 / 3 * θ ^ 3)
        (Set.Icc 0 1) θStar ∧
      (θStar ^ 2 * (r ^ 2 / β ^ 2) + 1 / 3 - θStar ^ 2 + 2 / 3 * θStar ^ 3 = tbCost r β) := by
  intro θStar; set a : ℝ := r ^ 2 / β ^ 2
  have ha0 : 0 ≤ a := div_nonneg (sq_nonneg r) (sq_pos_of_pos hβ).le
  by_cases hr : |r| ≤ β
  · have ha1 : a ≤ 1 := (div_le_one (sq_pos_of_pos hβ)).mpr ((abs_le_iff_sq_le hβ).mp hr)
    have hθ : θStar = 1 - a := ite_eq_left_iff.mpr fun h ↦ absurd hr h
    have htb : tbCost r β = a - a ^ 2 + a ^ 3 / 3 := by
      rw [tbCost_apply, ite_eq_left_iff.mpr fun h ↦ absurd hr h]; dsimp [a]; field_simp [hβ.ne']
    have hval : θStar ^ 2 * a + 1 / 3 - θStar ^ 2 + 2 / 3 * θStar ^ 3 = tbCost r β := by
      rw [hθ, htb]; ring
    refine ⟨by rw [hθ]; constructor <;> linarith, fun θ hθI ↦ ?_, hval⟩
    change θStar ^ 2 * a + 1 / 3 - θStar ^ 2 + 2 / 3 * θStar ^ 3 ≤
      θ ^ 2 * a + 1 / 3 - θ ^ 2 + 2 / 3 * θ ^ 3
    rw [hval, htb]; linarith [show (θ ^ 2 * a + 1 / 3 - θ ^ 2 + 2 / 3 * θ ^ 3) -
        (a - a ^ 2 + a ^ 3 / 3) = 1 / 3 * (θ - (1 - a)) ^ 2 * (2 * θ + (1 - a)) by ring,
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) (sq_nonneg (θ - (1 - a))))
        (show 0 ≤ 2 * θ + (1 - a) by linarith [hθI.1])]
  · have ha1 : 1 < a := (one_lt_div (sq_pos_of_pos hβ)).mpr <| by
      have := (abs_le_iff_sq_le hβ).not.mp hr; linarith
    have hθ : θStar = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hr
    have htb : tbCost r β = 1 / 3 := by rw [tbCost_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hr]
    have hval : θStar ^ 2 * a + 1 / 3 - θStar ^ 2 + 2 / 3 * θStar ^ 3 = tbCost r β := by
      rw [hθ, htb]; ring
    refine ⟨by rw [hθ]; exact ⟨le_rfl, zero_le_one⟩, fun θ hθI ↦ ?_, hval⟩
    change θStar ^ 2 * a + 1 / 3 - θStar ^ 2 + 2 / 3 * θStar ^ 3 ≤
      θ ^ 2 * a + 1 / 3 - θ ^ 2 + 2 / 3 * θ ^ 3
    rw [hval, htb]; linarith [mul_nonneg (sq_nonneg θ) (show 0 ≤ a - 1 by linarith),
      mul_nonneg (show (0 : ℝ) ≤ 2 / 3 by norm_num) (pow_nonneg hθI.1 3)]

/-- Polynomial Black-Rangarajan representation of `tbCost r β` over `θ ∈ [0, 1]` for `0 < β`. -/
theorem tbCost_eq_sInf_dual {r β : ℝ} (hβ : 0 < β) :
    sInf ((fun θ : ℝ ↦ θ ^ 2 * (r ^ 2 / β ^ 2) + 1 / 3 - θ ^ 2 + 2 / 3 * θ ^ 3) ''
      Set.Icc 0 1) = tbCost r β := by
  obtain ⟨hmem, hmin, hval⟩ := isMinOn_tbDual_Icc hβ
  rw [← hval]; exact csInf_image_eq_of_min hmem hmin

/-- Fractional-power Black-Rangarajan representation of `tbCost r β` over `w ∈ [0, 1]` for `0 < β`.
-/
theorem tbCost_eq_sInf_rpow {r β : ℝ} (hβ : 0 < β) :
    sInf ((fun w : ℝ ↦ w * (r ^ 2 / β ^ 2) + 1 / 3 - w + 2 / 3 * w ^ ((3 : ℝ) / 2)) ''
      Set.Icc 0 1) = tbCost r β := by
  rw [← image_Icc_zero_one_sq, ← Set.image_comp, ← tbCost_eq_sInf_dual hβ]
  exact congrArg sInf (Set.image_congr fun θ hθ ↦ by
    dsimp; rw [show (θ ^ 2) ^ ((3 : ℝ) / 2) = θ ^ 3 by
      rw [← Real.rpow_natCast θ 2, ← Real.rpow_mul hθ.1]; norm_num])

/-- The nonnegative square-root slack set `{γ | 0 ≤ γ ∧ γ^2 = r^2}` equals `{|r|}`. -/
theorem l1SlackSet_eq_singleton (r : ℝ) : {γ : ℝ | 0 ≤ γ ∧ γ ^ 2 = r ^ 2} = {|r|} := by
  ext γ; simp only [Set.mem_ofPred, Set.mem_singleton_iff]
  exact ⟨fun ⟨hγ, hsq⟩ ↦ (sq_eq_sq₀ hγ (abs_nonneg r)).mp (by rwa [sq_abs]),
    fun h ↦ ⟨h ▸ abs_nonneg r, h ▸ sq_abs r⟩⟩

/-- Slack representation of `l1Cost r β` over `0 ≤ γ` and `γ^2 = r^2` for `0 < β`. -/
theorem l1Cost_eq_sInf (r : ℝ) {β : ℝ} (hβ : 0 < β) :
    sInf ((fun γ : ℝ ↦ γ / β) '' {γ : ℝ | 0 ≤ γ ∧ γ ^ 2 = r ^ 2}) = l1Cost r β := by
  rw [l1Cost_apply]; refine csInf_image_eq_of_min ⟨abs_nonneg r, sq_abs r⟩ fun γ ⟨hγ, hsq⟩ ↦ ?_
  exact div_le_div_of_nonneg_right
    ((sq_eq_sq₀ hγ (abs_nonneg r)).mp (hsq.trans (sq_abs r).symm)).symm.le hβ.le

private lemma huber_fiber_spec {r β : ℝ} (hβ : 0 < β) :
    (∀ γ θ : ℝ, 0 ≤ γ ∧ γ ^ 2 = r ^ 2 ∧ (θ = 1 ∨ θ = -1) ∧ 0 ≤ -θ * (γ - β) →
        (1 + θ) / 2 * (γ ^ 2 / (2 * β ^ 2)) + (1 - θ) / 2 * (γ / β - 1 / 2) = huberCost r β) ∧
      ∃ γ θ : ℝ, 0 ≤ γ ∧ γ ^ 2 = r ^ 2 ∧ (θ = 1 ∨ θ = -1) ∧ 0 ≤ -θ * (γ - β) := by
  refine ⟨fun γ θ ⟨hγ, hsq, hθ, _⟩ ↦ ?_, ?_⟩
  · obtain rfl : γ = |r| := (sq_eq_sq₀ hγ (abs_nonneg r)).mp (by rwa [sq_abs])
    rw [huberCost_apply, ← sq_abs r]; split_ifs with hr
    · rcases hθ with rfl | rfl; · ring
      rw [show |r| = β by linarith]; field_simp [hβ.ne']; ring
    · rcases hθ with rfl | rfl <;> [linarith [not_le.mp hr]; ring]
  · by_cases hr : |r| ≤ β
    · exact ⟨|r|, 1, abs_nonneg r, sq_abs r, Or.inl rfl, by linarith⟩
    · exact ⟨|r|, -1, abs_nonneg r, sq_abs r, Or.inr rfl, by linarith⟩

/-- Slack-and-binary representation of `huberCost r β` for `0 < β`. -/
theorem huberCost_eq_sInf {r β : ℝ} (hβ : 0 < β) :
    sInf ((fun p : ℝ × ℝ ↦
      (1 + p.2) / 2 * (p.1 ^ 2 / (2 * β ^ 2)) + (1 - p.2) / 2 * (p.1 / β - 1 / 2)) ''
        {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ^ 2 = r ^ 2 ∧ (p.2 = 1 ∨ p.2 = -1) ∧
          0 ≤ -p.2 * (p.1 - β)}) = huberCost r β := by
  obtain ⟨hval, γ₀, θ₀, hfeas⟩ := huber_fiber_spec hβ
  let f : ℝ × ℝ → ℝ := fun p ↦
    (1 + p.2) / 2 * (p.1 ^ 2 / (2 * β ^ 2)) + (1 - p.2) / 2 * (p.1 / β - 1 / 2)
  have h0 : f (γ₀, θ₀) = huberCost r β := hval γ₀ θ₀ hfeas
  change sInf (f '' _) = huberCost r β; rw [← h0]
  exact csInf_image_eq_of_min (x₀ := (γ₀, θ₀)) hfeas fun p hp ↦ by
    rw [h0, show f p = huberCost r β from hval p.1 p.2 hp]

private lemma adaptiveConstraint_eq_zero_iff_abs {s : ℚ} {γ sqRes β : ℝ}
    (hs0 : s ≠ 0) (hs2 : s ≠ 2) (hβ : 0 < β) (hsq : 0 ≤ sqRes) :
    adaptiveConstraint s γ sqRes β = 0 ↔
      |γ| = ((sqRes / β ^ 2) / |(s : ℝ) - 2| + 1) ^ ((s : ℝ) / 2) := by
  have hs2R : 0 < |(s : ℝ) - 2| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hs2))
  set A : ℝ := (sqRes / β ^ 2) / |(s : ℝ) - 2| + 1
  have hA : 0 < A := by linarith [div_nonneg (div_nonneg hsq (sq_pos_of_pos hβ).le) hs2R.le]
  set γStar : ℝ := A ^ ((s : ℝ) / 2)
  have hγStar : 0 < γStar := Real.rpow_pos_of_pos hA _
  have h2den : 2 * s.den ≠ 0 := by have := s.pos; omega
  have hpow : γStar ^ (2 * s.den) = A ^ s.num := by
    dsimp [γStar]; rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le]
    have hdenR : (s.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr s.pos.ne'
    rw [show (s : ℝ) / 2 * ((2 * s.den : ℕ) : ℝ) = (s.num : ℝ) by
      rw [Rat.cast_def, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hdenR], Real.rpow_intCast]
  rw [adaptiveConstraint_apply, show γ ^ (2 * s.den) = |γ| ^ (2 * s.den) by
    rw [pow_mul, pow_mul, sq_abs]]
  split_ifs with hp
  · have hnat : A ^ s.num = A ^ s.num.natAbs := by
      conv_lhs => rw [show s.num = (s.num.natAbs : ℤ) from (Int.natAbs_of_nonneg hp.le).symm]
      exact zpow_natCast A s.num.natAbs
    rw [sub_eq_zero, ← hnat, ← hpow]; exact pow_left_inj₀ (abs_nonneg γ) hγStar.le h2den
  · have hnum_ne : s.num ≠ 0 := Rat.num_ne_zero.mpr hs0
    have hnat : A ^ s.num = (A ^ s.num.natAbs)⁻¹ := by
      conv_lhs => rw [show s.num = -(s.num.natAbs : ℤ) by omega]
      rw [zpow_neg, zpow_natCast]
    rw [sub_eq_zero]
    exact ⟨fun h ↦ (pow_left_inj₀ (abs_nonneg γ) hγStar.le h2den).mp
      (by rw [hpow, hnat]; exact eq_inv_of_mul_eq_one_left h),
      fun h ↦ by rw [h, hpow, hnat, inv_mul_cancel₀ (pow_ne_zero _ hA.ne')]⟩

/-- With `0 ≤ γ`, `adaptiveConstraint` uniquely selects `((sqRes / β^2) / |s - 2| + 1)^(s / 2)`. -/
theorem adaptiveSlackSet_eq_singleton {s : ℚ} {sqRes β : ℝ}
    (hs0 : s ≠ 0) (hs2 : s ≠ 2) (hβ : 0 < β) (hsq : 0 ≤ sqRes) :
    {γ : ℝ | 0 ≤ γ ∧ adaptiveConstraint s γ sqRes β = 0} =
      {((sqRes / β ^ 2) / |(s : ℝ) - 2| + 1) ^ ((s : ℝ) / 2)} := by
  have hA : 0 ≤ (sqRes / β ^ 2) / |(s : ℝ) - 2| + 1 := by
    linarith [div_nonneg (div_nonneg hsq (sq_pos_of_pos hβ).le) (abs_nonneg ((s : ℝ) - 2))]
  have hStar : 0 ≤ ((sqRes / β ^ 2) / |(s : ℝ) - 2| + 1) ^ ((s : ℝ) / 2) := Real.rpow_nonneg hA _
  ext γ
  simp only [Set.mem_ofPred, Set.mem_singleton_iff,
    adaptiveConstraint_eq_zero_iff_abs hs0 hs2 hβ hsq]
  exact ⟨fun ⟨hγ, habs⟩ ↦ by rwa [abs_of_nonneg hγ] at habs,
    fun h ↦ ⟨h ▸ hStar, by rw [h, abs_of_nonneg hStar]⟩⟩

/-- Guarded slack representation of `adaptiveCost s r β` for `0 < β` and `s ∈ ℚ \ {0, 2}`. -/
theorem adaptiveCost_eq_sInf {s : ℚ} {r β : ℝ} (hs0 : s ≠ 0) (hs2 : s ≠ 2) (hβ : 0 < β) :
    sInf ((fun γ : ℝ ↦ |(s : ℝ) - 2| / (s : ℝ) * (γ - 1)) ''
      {γ : ℝ | 0 ≤ γ ∧ adaptiveConstraint s γ (r ^ 2) β = 0}) = adaptiveCost s r β := by
  rw [adaptiveSlackSet_eq_singleton hs0 hs2 hβ (sq_nonneg r), Set.image_singleton, csInf_singleton,
    adaptiveCost_apply]

/-! ### Explicit POP Constructors and Proposition `prop:robustaspop` -/

private lemma pop_reformulation_of_fiber_min {d N : ℕ} {Z τ ι_h ι_g : Type*}
    {R : RobustEstProblem d N Z} {ρ : ℝ → ℝ → ℝ} {P : SemialgebraicPOP (Fin d ⊕ τ) ι_h ι_g}
    (hproj : ∀ (x : Fin d → ℝ) (y : τ → ℝ), Sum.elim x y ∈ P.popFeasibleSet →
      x ∈ R.domain ∧ R.objective ρ x ≤ eval (Sum.elim x y) P.obj)
    (hlift : ∀ x ∈ R.domain, ∃ y : τ → ℝ,
      Sum.elim x y ∈ P.popFeasibleSet ∧ eval (Sum.elim x y) P.obj = R.objective ρ x) :
    P.popInf = R.optVal ρ ∧ ∀ x : Fin d → ℝ, R.IsGlobalMinimizer ρ x ↔
      ∃ y : τ → ℝ, P.IsGlobalMinimizer (Sum.elim x y) := by
  have hsplit (z : Fin d ⊕ τ → ℝ) : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by
    ext (_ | _) <;> rfl
  refine ⟨le_antisymm ?_ ?_, fun x ↦ ?_⟩
  · rw [RobustEstProblem.optVal_def]; refine le_sInf_iff.mpr <| Set.forall_mem_image.mpr fun x hx ↦
      let ⟨y, hy, heval⟩ := hlift x hx; (P.popInf_le_of_mem hy).trans_eq (by rw [heval])
  · rw [SemialgebraicPOP.popInf_def]
    refine le_sInf_iff.mpr <| Set.forall_mem_image.mpr fun z hz ↦ ?_
    rw [← hsplit z] at hz ⊢
    exact (R.optVal_le_objective ρ (hproj _ _ hz).1).trans
      (EReal.coe_le_coe_iff.mpr (hproj _ _ hz).2)
  · rw [RobustEstProblem.isGlobalMinimizer_iff]; refine ⟨fun ⟨hx, hmin⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · obtain ⟨y, hy, heval⟩ := hlift x hx
      refine ⟨y, SemialgebraicPOP.isGlobalMinimizer_iff.mpr ⟨hy, fun z hz ↦ ?_⟩⟩
      rw [← hsplit z] at hz ⊢; linarith [(hproj _ _ hz).2, hmin _ (hproj _ _ hz).1]
    · obtain ⟨hfeas, hmin⟩ := SemialgebraicPOP.isGlobalMinimizer_iff.mp hy
      refine ⟨(hproj x y hfeas).1, fun x' hx' ↦ ?_⟩
      obtain ⟨y', hy', heval'⟩ := hlift x' hx'; linarith [(hproj x y hfeas).2, hmin _ hy']

private lemma exists_fin_polyOptProblem {σ ι_h ι_g : Type*} [Finite ι_h] [Finite ι_g]
    (P : SemialgebraicPOP σ ι_h ι_g) :
    ∃ (lh' lg' : ℕ) (P' : SemialgebraicPOP σ (Fin lh') (Fin lg')),
      P'.popInf = P.popInf ∧ ∀ z : σ → ℝ, P'.IsGlobalMinimizer z ↔ P.IsGlobalMinimizer z := by
  cases nonempty_fintype ι_h; cases nonempty_fintype ι_g
  let eh := (Fintype.equivFin ι_h).symm; let eg := (Fintype.equivFin ι_g).symm
  let P' : SemialgebraicPOP σ (Fin (Fintype.card ι_h)) (Fin (Fintype.card ι_g)) :=
    ⟨P.obj, P.eqCon ∘ eh, P.ineqCon ∘ eg⟩
  have hfeas : P'.popFeasibleSet = P.popFeasibleSet := by
    ext z; simp only [SemialgebraicPOP.mem_popFeasibleSet_iff, P', Function.comp_apply]
    exact and_congr (eh.forall_congr fun _ ↦ Iff.rfl) (eg.forall_congr fun _ ↦ Iff.rfl)
  refine ⟨_, _, P', by rw [SemialgebraicPOP.popInf_def, SemialgebraicPOP.popInf_def, hfeas],
    fun z ↦ ?_⟩
  rw [SemialgebraicPOP.isGlobalMinimizer_iff, SemialgebraicPOP.isGlobalMinimizer_iff, hfeas]

private lemma finish_single_pop {d N : ℕ} {Z ι_h ι_g : Type*} [Finite ι_h] [Finite ι_g]
    {R : RobustEstProblem d N Z} {ρ : ℝ → ℝ → ℝ} {P0 : SemialgebraicPOP (Fin d ⊕ Fin N) ι_h ι_g}
    (C : (Fin d → ℝ) → Fin N → ℝ → Prop) (F : (Fin d → ℝ) → Fin N → ℝ → ℝ)
    (hfeas : ∀ x y, Sum.elim x y ∈ P0.popFeasibleSet ↔ x ∈ R.domain ∧ ∀ i, C x i (y i))
    (heval : ∀ x y, eval (Sum.elim x y) P0.obj = (∑ i, F x i (y i)) + R.regularizer x)
    (hlow : ∀ x ∈ R.domain, ∀ i t, C x i t → ρ (R.residual x (R.meas i)) (R.beta i) ≤ F x i t)
    (hlift : ∀ x ∈ R.domain, ∀ i, ∃ t, C x i t ∧ F x i t = ρ (R.residual x (R.meas i)) (R.beta i)) :
    ∃ (lh' lg' : ℕ) (P : SemialgebraicPOP (Fin d ⊕ Fin N) (Fin lh') (Fin lg')),
      P.popInf = R.optVal ρ ∧ ∀ x : Fin d → ℝ, R.IsGlobalMinimizer ρ x ↔
        ∃ y : Fin N → ℝ, P.IsGlobalMinimizer (Sum.elim x y) := by
  classical
  have href := pop_reformulation_of_fiber_min (R := R) (ρ := ρ) (P := P0)
    (fun x y hf ↦ ⟨((hfeas x y).mp hf).1, by
      rw [heval, R.objective_apply]; exact add_le_add_left (Finset.sum_le_sum fun i _ ↦
        hlow x ((hfeas x y).mp hf).1 i (y i) (((hfeas x y).mp hf).2 i)) _⟩)
    (fun x hx ↦ by
      choose y hy_c hy_v using hlift x hx
      exact ⟨y, (hfeas x y).mpr ⟨hx, hy_c⟩, by rw [heval, R.objective_apply]; simp [hy_v]⟩)
  obtain ⟨lh', lg', P', hopt, hmin⟩ := exists_fin_polyOptProblem P0
  exact ⟨lh', lg', P', hopt.trans href.1,
    fun x ↦ (href.2 x).trans (exists_congr fun _ ↦ (hmin _).symm)⟩

section PolyConstructors
variable {d N lh lg : ℕ} (s : ℚ) (resSq : Fin N → MvPolynomial (Fin d) ℝ) (beta : Fin N → ℝ)
  (reg : MvPolynomial (Fin d) ℝ) (eqConstraint : Fin lh → MvPolynomial (Fin d) ℝ)
  (ineqConstraint : Fin lg → MvPolynomial (Fin d) ℝ)

/-- Canonical POP on `Fin d ⊕ Fin N` for maximum consensus (`mcCost`). -/
noncomputable def mcPolyOptProblem :
    SemialgebraicPOP (Fin d ⊕ Fin N) (Fin lh ⊕ Fin N) (Fin lg ⊕ Fin N) :=
  ⟨(∑ i : Fin N, C (1 / 2 : ℝ) * (1 - X (Sum.inr i))) + rename Sum.inl reg,
    Sum.elim (fun k ↦ rename Sum.inl (eqConstraint k)) (fun i ↦ X (Sum.inr i) ^ 2 - 1),
    Sum.elim (fun j ↦ rename Sum.inl (ineqConstraint j))
      (fun i ↦ -X (Sum.inr i) * (rename Sum.inl (resSq i) - C ((beta i) ^ 2)))⟩
/-- Definitional formula for `mcPolyOptProblem`. -/
theorem mcPolyOptProblem_def : mcPolyOptProblem resSq beta reg eqConstraint ineqConstraint =
    ⟨(∑ i : Fin N, C (1 / 2 : ℝ) * (1 - X (Sum.inr i))) + rename Sum.inl reg,
      Sum.elim (fun k ↦ rename Sum.inl (eqConstraint k)) (fun i ↦ X (Sum.inr i) ^ 2 - 1),
      Sum.elim (fun j ↦ rename Sum.inl (ineqConstraint j))
        (fun i ↦ -X (Sum.inr i) * (rename Sum.inl (resSq i) - C ((beta i) ^ 2)))⟩ := by rfl

/-- Canonical POP on `Fin d ⊕ Fin N` for Geman-McClure (`gmCost`). -/
noncomputable def gmPolyOptProblem :
    SemialgebraicPOP (Fin d ⊕ Fin N) (Fin lh) (Fin lg ⊕ (Fin N ⊕ Fin N)) :=
  ⟨(∑ i : Fin N, (X (Sum.inr i) ^ 2 * (C (((beta i) ^ 2)⁻¹) * rename Sum.inl (resSq i)) +
      (X (Sum.inr i) - 1) ^ 2)) + rename Sum.inl reg,
    fun k ↦ rename Sum.inl (eqConstraint k),
    Sum.elim (fun j ↦ rename Sum.inl (ineqConstraint j))
      (Sum.elim (fun i ↦ X (Sum.inr i)) (fun i ↦ 1 - X (Sum.inr i)))⟩
/-- Definitional formula for `gmPolyOptProblem`. -/
theorem gmPolyOptProblem_def : gmPolyOptProblem resSq beta reg eqConstraint ineqConstraint =
    ⟨(∑ i : Fin N, (X (Sum.inr i) ^ 2 * (C (((beta i) ^ 2)⁻¹) * rename Sum.inl (resSq i)) +
        (X (Sum.inr i) - 1) ^ 2)) + rename Sum.inl reg,
      fun k ↦ rename Sum.inl (eqConstraint k),
      Sum.elim (fun j ↦ rename Sum.inl (ineqConstraint j))
        (Sum.elim (fun i ↦ X (Sum.inr i)) (fun i ↦ 1 - X (Sum.inr i)))⟩ := by rfl

/-- Canonical POP on `Fin d ⊕ Fin N` for Tukey's biweight (`tbCost`). -/
noncomputable def tbPolyOptProblem :
    SemialgebraicPOP (Fin d ⊕ Fin N) (Fin lh) (Fin lg ⊕ (Fin N ⊕ Fin N)) :=
  ⟨(∑ i : Fin N, (X (Sum.inr i) ^ 2 * (C (((beta i) ^ 2)⁻¹) * rename Sum.inl (resSq i)) +
      C (1 / 3 : ℝ) - X (Sum.inr i) ^ 2 + C (2 / 3 : ℝ) * X (Sum.inr i) ^ 3)) + rename Sum.inl reg,
    fun k ↦ rename Sum.inl (eqConstraint k),
    Sum.elim (fun j ↦ rename Sum.inl (ineqConstraint j))
      (Sum.elim (fun i ↦ X (Sum.inr i)) (fun i ↦ 1 - X (Sum.inr i)))⟩
/-- Definitional formula for `tbPolyOptProblem`. -/
theorem tbPolyOptProblem_def : tbPolyOptProblem resSq beta reg eqConstraint ineqConstraint =
    ⟨(∑ i : Fin N, (X (Sum.inr i) ^ 2 * (C (((beta i) ^ 2)⁻¹) * rename Sum.inl (resSq i)) +
        C (1 / 3 : ℝ) - X (Sum.inr i) ^ 2 + C (2 / 3 : ℝ) * X (Sum.inr i) ^ 3)) +
        rename Sum.inl reg,
      fun k ↦ rename Sum.inl (eqConstraint k),
      Sum.elim (fun j ↦ rename Sum.inl (ineqConstraint j))
        (Sum.elim (fun i ↦ X (Sum.inr i)) (fun i ↦ 1 - X (Sum.inr i)))⟩ := by rfl

/-- Canonical POP on `Fin d ⊕ Fin N` for L1 estimation (`l1Cost`). -/
noncomputable def l1PolyOptProblem :
    SemialgebraicPOP (Fin d ⊕ Fin N) (Fin lh ⊕ Fin N) (Fin lg ⊕ Fin N) :=
  ⟨(∑ i : Fin N, C ((beta i)⁻¹) * X (Sum.inr i)) + rename Sum.inl reg,
    Sum.elim (fun k ↦ rename Sum.inl (eqConstraint k))
      (fun i ↦ X (Sum.inr i) ^ 2 - rename Sum.inl (resSq i)),
    Sum.elim (fun j ↦ rename Sum.inl (ineqConstraint j)) (fun i ↦ X (Sum.inr i))⟩
/-- Definitional formula for `l1PolyOptProblem`. -/
theorem l1PolyOptProblem_def : l1PolyOptProblem resSq beta reg eqConstraint ineqConstraint =
    ⟨(∑ i : Fin N, C ((beta i)⁻¹) * X (Sum.inr i)) + rename Sum.inl reg,
      Sum.elim (fun k ↦ rename Sum.inl (eqConstraint k))
        (fun i ↦ X (Sum.inr i) ^ 2 - rename Sum.inl (resSq i)),
      Sum.elim (fun j ↦ rename Sum.inl (ineqConstraint j)) (fun i ↦ X (Sum.inr i))⟩ := by rfl

/-- Canonical POP on `Fin d ⊕ (Fin N ⊕ Fin N)` for Huber estimation (`huberCost`). -/
noncomputable def huberPolyOptProblem :
    SemialgebraicPOP (Fin d ⊕ (Fin N ⊕ Fin N))
      (Fin lh ⊕ (Fin N ⊕ Fin N)) (Fin lg ⊕ (Fin N ⊕ Fin N)) :=
  ⟨(∑ i : Fin N, (C (1 / 2 : ℝ) * (1 + X (Sum.inr (Sum.inr i))) *
      (C ((2 * (beta i) ^ 2)⁻¹) * X (Sum.inr (Sum.inl i)) ^ 2) +
      C (1 / 2 : ℝ) * (1 - X (Sum.inr (Sum.inr i))) *
        (C ((beta i)⁻¹) * X (Sum.inr (Sum.inl i)) - C (1 / 2 : ℝ)))) + rename Sum.inl reg,
    Sum.elim (fun k ↦ rename Sum.inl (eqConstraint k))
      (Sum.elim (fun i ↦ X (Sum.inr (Sum.inl i)) ^ 2 - rename Sum.inl (resSq i))
        (fun i ↦ X (Sum.inr (Sum.inr i)) ^ 2 - 1)),
    Sum.elim (fun j ↦ rename Sum.inl (ineqConstraint j))
      (Sum.elim (fun i ↦ X (Sum.inr (Sum.inl i)))
        (fun i ↦ -X (Sum.inr (Sum.inr i)) * (X (Sum.inr (Sum.inl i)) - C (beta i))))⟩
/-- Definitional formula for `huberPolyOptProblem`. -/
theorem huberPolyOptProblem_def : huberPolyOptProblem resSq beta reg eqConstraint ineqConstraint =
    ⟨(∑ i : Fin N, (C (1 / 2 : ℝ) * (1 + X (Sum.inr (Sum.inr i))) *
        (C ((2 * (beta i) ^ 2)⁻¹) * X (Sum.inr (Sum.inl i)) ^ 2) +
        C (1 / 2 : ℝ) * (1 - X (Sum.inr (Sum.inr i))) *
          (C ((beta i)⁻¹) * X (Sum.inr (Sum.inl i)) - C (1 / 2 : ℝ)))) + rename Sum.inl reg,
      Sum.elim (fun k ↦ rename Sum.inl (eqConstraint k))
        (Sum.elim (fun i ↦ X (Sum.inr (Sum.inl i)) ^ 2 - rename Sum.inl (resSq i))
          (fun i ↦ X (Sum.inr (Sum.inr i)) ^ 2 - 1)),
      Sum.elim (fun j ↦ rename Sum.inl (ineqConstraint j))
        (Sum.elim (fun i ↦ X (Sum.inr (Sum.inl i)))
          (fun i ↦ -X (Sum.inr (Sum.inr i)) * (X (Sum.inr (Sum.inl i)) - C (beta i))))⟩ := by rfl

/-- Multivariate polynomial encoding `adaptiveConstraint s γ_i q_i(x) β_i` on `Fin d ⊕ Fin N`. -/
noncomputable def adaptiveConstraintPoly (i : Fin N) : MvPolynomial (Fin d ⊕ Fin N) ℝ :=
  let base : MvPolynomial (Fin d) ℝ := C (((beta i) ^ 2 * |(s : ℝ) - 2|)⁻¹) * resSq i + 1
  if 0 < s.num then X (Sum.inr i) ^ (2 * s.den) - rename Sum.inl (base ^ s.num.natAbs)
  else X (Sum.inr i) ^ (2 * s.den) * rename Sum.inl (base ^ s.num.natAbs) - 1
/-- Definitional formula for `adaptiveConstraintPoly`. -/
theorem adaptiveConstraintPoly_def (i : Fin N) : adaptiveConstraintPoly s resSq beta i =
    let base : MvPolynomial (Fin d) ℝ := C (((beta i) ^ 2 * |(s : ℝ) - 2|)⁻¹) * resSq i + 1
    if 0 < s.num then X (Sum.inr i) ^ (2 * s.den) - rename Sum.inl (base ^ s.num.natAbs)
    else X (Sum.inr i) ^ (2 * s.den) * rename Sum.inl (base ^ s.num.natAbs) - 1 := by rfl
/-- Evaluating `adaptiveConstraintPoly` at `Sum.elim x γ` yields `adaptiveConstraint`. -/
@[simp, grind =] theorem eval_adaptiveConstraintPoly (i : Fin N) (x : Fin d → ℝ) (γ : Fin N → ℝ) :
    eval (Sum.elim x γ) (adaptiveConstraintPoly s resSq beta i) =
      adaptiveConstraint s (γ i) (eval x (resSq i)) (beta i) := by
  rw [adaptiveConstraintPoly_def, adaptiveConstraint_apply]
  have hbase : (((beta i) ^ 2 * |(s : ℝ) - 2|)⁻¹) * eval x (resSq i) + 1 =
      (eval x (resSq i) / (beta i) ^ 2) / |(s : ℝ) - 2| + 1 := by ring
  split_ifs <;> simp only [map_sub, map_mul, map_pow, map_add, map_one, eval_X, eval_C,
    Sum.elim_inr, eval_rename, Sum.elim_comp_inl, hbase]

/-- Canonical guarded POP on `Fin d ⊕ Fin N` for Barron's adaptive cost (`adaptiveCost s`). -/
noncomputable def adaptivePolyOptProblem :
    SemialgebraicPOP (Fin d ⊕ Fin N) (Fin lh ⊕ Fin N) (Fin lg ⊕ Fin N) :=
  ⟨(∑ i : Fin N, C (|(s : ℝ) - 2| / (s : ℝ)) * (X (Sum.inr i) - 1)) + rename Sum.inl reg,
    Sum.elim (fun k ↦ rename Sum.inl (eqConstraint k)) (adaptiveConstraintPoly s resSq beta),
    Sum.elim (fun j ↦ rename Sum.inl (ineqConstraint j)) (fun i ↦ X (Sum.inr i))⟩
/-- Definitional formula for `adaptivePolyOptProblem`. -/
theorem adaptivePolyOptProblem_def :
    adaptivePolyOptProblem s resSq beta reg eqConstraint ineqConstraint =
      ⟨(∑ i : Fin N, C (|(s : ℝ) - 2| / (s : ℝ)) * (X (Sum.inr i) - 1)) + rename Sum.inl reg,
        Sum.elim (fun k ↦ rename Sum.inl (eqConstraint k)) (adaptiveConstraintPoly s resSq beta),
        Sum.elim (fun j ↦ rename Sum.inl (ineqConstraint j)) (fun i ↦ X (Sum.inr i))⟩ := by rfl

/-- Literal unguarded adaptive POP without `γ_i ≥ 0` and with `ψ = 0`, matching displayed equation
`(ADT)` in `sections/app-proof-robust-pop.tex`. -/
noncomputable def unguardedAdaptivePolyOptProblem :
    SemialgebraicPOP (Fin d ⊕ Fin N) (Fin lh ⊕ Fin N) (Fin lg) :=
  ⟨∑ i : Fin N, C (|(s : ℝ) - 2| / (s : ℝ)) * (X (Sum.inr i) - 1),
    Sum.elim (fun k ↦ rename Sum.inl (eqConstraint k)) (adaptiveConstraintPoly s resSq beta),
    fun j ↦ rename Sum.inl (ineqConstraint j)⟩
/-- Definitional formula for `unguardedAdaptivePolyOptProblem`. -/
theorem unguardedAdaptivePolyOptProblem_def :
    unguardedAdaptivePolyOptProblem s resSq beta eqConstraint ineqConstraint =
      ⟨∑ i : Fin N, C (|(s : ℝ) - 2| / (s : ℝ)) * (X (Sum.inr i) - 1),
        Sum.elim (fun k ↦ rename Sum.inl (eqConstraint k)) (adaptiveConstraintPoly s resSq beta),
        fun j ↦ rename Sum.inl (ineqConstraint j)⟩ := by rfl
end PolyConstructors

/-- Exact POP reformulation of outlier-robust TLS estimation (`tlsCost`) on `Fin d ⊕ Fin N`. -/
theorem tls_robust_as_pop {d N : ℕ} {Z : Type*} {R : RobustEstProblem d N Z}
    (hPoly : IsPolyExpressibleRobust R) (hβ : R.HasPosBeta) :
    ∃ (lh' lg' : ℕ) (P : SemialgebraicPOP (Fin d ⊕ Fin N) (Fin lh') (Fin lg')),
      P.popInf = R.optVal tlsCost ∧ ∀ x : Fin d → ℝ, R.IsGlobalMinimizer tlsCost x ↔
        ∃ θ : Fin N → ℝ, P.IsGlobalMinimizer (Sum.elim x θ) := by
  classical
  obtain ⟨hq_ex, ⟨ψp, hψ⟩, lh, lg, eqC, ineqC, hdom⟩ := isPolyExpressibleRobust_iff.mp hPoly
  choose resSq hresSq using hq_ex; have hβi := R.hasPosBeta_iff.mp hβ
  let T : PolyTLSProblem d N lh lg := ⟨resSq, R.beta, ψp, eqC, ineqC⟩
  refine finish_single_pop (P0 := T.toSemialgebraicPOP) (fun _ _ t ↦ t = 1 ∨ t = -1)
    (fun x i t ↦ (1 + t) / 2 * ((R.residual x (R.meas i)) ^ 2 / (R.beta i) ^ 2) + (1 - t) / 2)
    (fun x θ ↦ by
      rw [T.mem_popFeasibleSet_toSemialgebraicPOP_iff, T.mem_binaryFeasibleSet_iff,
        T.mem_domain_iff, hdom]; rfl)
    (fun x θ ↦ by
      rw [T.eval_toSemialgebraicPOP_obj, T.binaryObjective_apply, hψ x]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by dsimp [T]; rw [← hresSq i x])
    (fun x _ i t ht ↦ by
      rw [tlsCost_apply]; rcases ht with rfl | rfl <;>
        [linarith [min_le_left ((R.residual x (R.meas i)) ^ 2 / (R.beta i) ^ 2) 1];
         linarith [min_le_right ((R.residual x (R.meas i)) ^ 2 / (R.beta i) ^ 2) 1]])
    (fun x _ i ↦ by
      by_cases h : |R.residual x (R.meas i)| ≤ R.beta i
      · exact ⟨1, Or.inl rfl, by rw [tlsCost_eq_ite (hβi i)]; simp only [h, ↓reduceIte]; ring⟩
      · exact ⟨-1, Or.inr rfl,
          by rw [tlsCost_eq_ite (hβi i)]; simp only [h, ↓reduceIte]; ring⟩)

/-- Exact POP reformulation of outlier-robust maximum consensus (`mcCost`) on `Fin d ⊕ Fin N`. -/
theorem mc_robust_as_pop {d N : ℕ} {Z : Type*} {R : RobustEstProblem d N Z}
    (hPoly : IsPolyExpressibleRobust R) (hβ : R.HasPosBeta) :
    ∃ (lh' lg' : ℕ) (P : SemialgebraicPOP (Fin d ⊕ Fin N) (Fin lh') (Fin lg')),
      P.popInf = R.optVal mcCost ∧ ∀ x : Fin d → ℝ, R.IsGlobalMinimizer mcCost x ↔
        ∃ θ : Fin N → ℝ, P.IsGlobalMinimizer (Sum.elim x θ) := by
  classical
  obtain ⟨hq_ex, ⟨ψp, hψ⟩, lh, lg, eqC, ineqC, hdom⟩ := isPolyExpressibleRobust_iff.mp hPoly
  choose resSq hresSq using hq_ex; have hβi := R.hasPosBeta_iff.mp hβ
  refine finish_single_pop (P0 := mcPolyOptProblem resSq R.beta ψp eqC ineqC)
    (fun x i t ↦ (t = 1 ∨ t = -1) ∧ 0 ≤ -t * ((R.residual x (R.meas i)) ^ 2 - (R.beta i) ^ 2))
    (fun _ _ t ↦ (1 - t) / 2)
    (fun x θ ↦ by
      rw [SemialgebraicPOP.mem_popFeasibleSet_iff, hdom]; dsimp only [mcPolyOptProblem]
      simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, eval_rename, Sum.elim_comp_inl, map_sub,
        map_pow, map_one, map_mul, map_neg, eval_X, eval_C, sub_eq_zero, sq_eq_one_iff, ← hresSq,
        Set.mem_ofPred, forall_and]; tauto)
    (fun x θ ↦ by
      dsimp only [mcPolyOptProblem]; rw [hψ x]
      simp only [map_add, map_sum, map_mul, map_sub, map_one, eval_C, eval_X, eval_rename,
        Sum.elim_inr, Sum.elim_comp_inl]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ i t ht ↦ (mc_fiber_spec (hβi i)).1 t ht)
    (fun x _ i ↦ (mc_fiber_spec (r := R.residual x (R.meas i)) (hβi i)).2)

/-- Exact POP reformulation of outlier-robust Geman-McClure (`gmCost`) on `Fin d ⊕ Fin N`. -/
theorem gm_robust_as_pop {d N : ℕ} {Z : Type*} {R : RobustEstProblem d N Z}
    (hPoly : IsPolyExpressibleRobust R) (hβ : R.HasPosBeta) :
    ∃ (lh' lg' : ℕ) (P : SemialgebraicPOP (Fin d ⊕ Fin N) (Fin lh') (Fin lg')),
      P.popInf = R.optVal gmCost ∧ ∀ x : Fin d → ℝ, R.IsGlobalMinimizer gmCost x ↔
        ∃ θ : Fin N → ℝ, P.IsGlobalMinimizer (Sum.elim x θ) := by
  classical
  obtain ⟨hq_ex, ⟨ψp, hψ⟩, lh, lg, eqC, ineqC, hdom⟩ := isPolyExpressibleRobust_iff.mp hPoly
  choose resSq hresSq using hq_ex; have hβi := R.hasPosBeta_iff.mp hβ
  refine finish_single_pop (P0 := gmPolyOptProblem resSq R.beta ψp eqC ineqC)
    (fun _ _ t ↦ t ∈ Set.Icc (0 : ℝ) 1)
    (fun x i t ↦ t ^ 2 * ((R.residual x (R.meas i)) ^ 2 / (R.beta i) ^ 2) + (t - 1) ^ 2)
    (fun x θ ↦ by
      rw [SemialgebraicPOP.mem_popFeasibleSet_iff, hdom]; dsimp only [gmPolyOptProblem]
      simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, eval_rename, Sum.elim_comp_inl, map_sub,
        map_one, eval_X, sub_nonneg, Set.mem_Icc, Set.mem_ofPred, forall_and]; tauto)
    (fun x θ ↦ by
      dsimp only [gmPolyOptProblem]; rw [hψ x]
      simp only [map_add, map_sum, map_mul, map_sub, map_pow, map_one, eval_C, eval_X, eval_rename,
        Sum.elim_inr, Sum.elim_comp_inl, ← hresSq]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun x _ i _ ht ↦ (isMinOn_gmDual_Icc (R.residual x (R.meas i)) (hβi i)).2 ▸
      (isMinOn_gmDual_Icc _ (hβi i)).1 ht)
    (fun x _ i ↦ by
      have ha : 0 ≤ (R.residual x (R.meas i)) ^ 2 / (R.beta i) ^ 2 :=
        div_nonneg (sq_nonneg _) (sq_pos_of_pos (hβi i)).le
      exact ⟨1 / (1 + (R.residual x (R.meas i)) ^ 2 / (R.beta i) ^ 2),
        ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩,
        (isMinOn_gmDual_Icc _ (hβi i)).2⟩)

/-- Exact POP reformulation of outlier-robust Tukey's biweight (`tbCost`) on `Fin d ⊕ Fin N`. -/
theorem tb_robust_as_pop {d N : ℕ} {Z : Type*} {R : RobustEstProblem d N Z}
    (hPoly : IsPolyExpressibleRobust R) (hβ : R.HasPosBeta) :
    ∃ (lh' lg' : ℕ) (P : SemialgebraicPOP (Fin d ⊕ Fin N) (Fin lh') (Fin lg')),
      P.popInf = R.optVal tbCost ∧ ∀ x : Fin d → ℝ, R.IsGlobalMinimizer tbCost x ↔
        ∃ θ : Fin N → ℝ, P.IsGlobalMinimizer (Sum.elim x θ) := by
  classical
  obtain ⟨hq_ex, ⟨ψp, hψ⟩, lh, lg, eqC, ineqC, hdom⟩ := isPolyExpressibleRobust_iff.mp hPoly
  choose resSq hresSq using hq_ex; have hβi := R.hasPosBeta_iff.mp hβ
  refine finish_single_pop (P0 := tbPolyOptProblem resSq R.beta ψp eqC ineqC)
    (fun _ _ t ↦ t ∈ Set.Icc (0 : ℝ) 1)
    (fun x i t ↦ t ^ 2 * ((R.residual x (R.meas i)) ^ 2 / (R.beta i) ^ 2) + 1 / 3 - t ^ 2 +
      2 / 3 * t ^ 3)
    (fun x θ ↦ by
      rw [SemialgebraicPOP.mem_popFeasibleSet_iff, hdom]; dsimp only [tbPolyOptProblem]
      simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, eval_rename, Sum.elim_comp_inl, map_sub,
        map_one, eval_X, sub_nonneg, Set.mem_Icc, Set.mem_ofPred, forall_and]; tauto)
    (fun x θ ↦ by
      dsimp only [tbPolyOptProblem]; rw [hψ x]
      simp only [map_add, map_sum, map_mul, map_sub, map_pow, eval_C, eval_X, eval_rename,
        Sum.elim_inr, Sum.elim_comp_inl, ← hresSq]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun x _ i _ ht ↦ (isMinOn_tbDual_Icc (r := R.residual x (R.meas i)) (hβi i)).2.2 ▸
      (isMinOn_tbDual_Icc (r := R.residual x (R.meas i)) (hβi i)).2.1 ht)
    (fun x _ i ↦ ⟨_, (isMinOn_tbDual_Icc (r := R.residual x (R.meas i)) (hβi i)).1,
      (isMinOn_tbDual_Icc (r := R.residual x (R.meas i)) (hβi i)).2.2⟩)

/-- Exact POP reformulation of outlier-robust L1 estimation (`l1Cost`) on `Fin d ⊕ Fin N`. -/
theorem l1_robust_as_pop {d N : ℕ} {Z : Type*} {R : RobustEstProblem d N Z}
    (hPoly : IsPolyExpressibleRobust R) (hβ : R.HasPosBeta) :
    ∃ (lh' lg' : ℕ) (P : SemialgebraicPOP (Fin d ⊕ Fin N) (Fin lh') (Fin lg')),
      P.popInf = R.optVal l1Cost ∧ ∀ x : Fin d → ℝ, R.IsGlobalMinimizer l1Cost x ↔
        ∃ γ : Fin N → ℝ, P.IsGlobalMinimizer (Sum.elim x γ) := by
  classical
  obtain ⟨hq_ex, ⟨ψp, hψ⟩, lh, lg, eqC, ineqC, hdom⟩ := isPolyExpressibleRobust_iff.mp hPoly
  choose resSq hresSq using hq_ex; have hβi := R.hasPosBeta_iff.mp hβ
  refine finish_single_pop (P0 := l1PolyOptProblem resSq R.beta ψp eqC ineqC)
    (fun x i t ↦ 0 ≤ t ∧ t ^ 2 = (R.residual x (R.meas i)) ^ 2) (fun _ i t ↦ t / R.beta i)
    (fun x γ ↦ by
      rw [SemialgebraicPOP.mem_popFeasibleSet_iff, hdom]; dsimp only [l1PolyOptProblem]
      simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, eval_rename, Sum.elim_comp_inl, map_sub,
        map_pow, eval_X, sub_eq_zero, ← hresSq, Set.mem_ofPred, forall_and]; tauto)
    (fun x γ ↦ by
      dsimp only [l1PolyOptProblem]; rw [hψ x]
      simp only [map_add, map_sum, map_mul, eval_C, eval_X, eval_rename, Sum.elim_inr,
        Sum.elim_comp_inl, div_eq_inv_mul])
    (fun x _ i t ⟨ht0, htsq⟩ ↦ by
      rw [l1Cost_apply]; exact div_le_div_of_nonneg_right
        ((sq_eq_sq₀ ht0 (abs_nonneg _)).mp (htsq.trans (sq_abs _).symm)).symm.le (hβi i).le)
    (fun x _ i ↦ ⟨|R.residual x (R.meas i)|, ⟨abs_nonneg _, sq_abs _⟩, by simp [l1Cost_apply]⟩)

/-- Exact POP reformulation of outlier-robust Huber estimation (`huberCost`) on
`Fin d ⊕ (Fin N ⊕ Fin N)`. -/
theorem huber_robust_as_pop {d N : ℕ} {Z : Type*} {R : RobustEstProblem d N Z}
    (hPoly : IsPolyExpressibleRobust R) (hβ : R.HasPosBeta) :
    ∃ (lh' lg' : ℕ) (P : SemialgebraicPOP (Fin d ⊕ (Fin N ⊕ Fin N)) (Fin lh') (Fin lg')),
      P.popInf = R.optVal huberCost ∧ ∀ x : Fin d → ℝ, R.IsGlobalMinimizer huberCost x ↔
        ∃ γ θ : Fin N → ℝ, P.IsGlobalMinimizer (Sum.elim x (Sum.elim γ θ)) := by
  classical
  obtain ⟨hq_ex, ⟨ψp, hψ⟩, lh, lg, eqC, ineqC, hdom⟩ := isPolyExpressibleRobust_iff.mp hPoly
  choose resSq hresSq using hq_ex; have hβi := R.hasPosBeta_iff.mp hβ
  let P0 := huberPolyOptProblem resSq R.beta ψp eqC ineqC
  have hfeas_iff (x : Fin d → ℝ) (y : Fin N ⊕ Fin N → ℝ) : Sum.elim x y ∈ P0.popFeasibleSet ↔
      x ∈ R.domain ∧ ∀ i : Fin N, 0 ≤ y (Sum.inl i) ∧
        (y (Sum.inl i)) ^ 2 = (R.residual x (R.meas i)) ^ 2 ∧
        (y (Sum.inr i) = 1 ∨ y (Sum.inr i) = -1) ∧
        0 ≤ -y (Sum.inr i) * (y (Sum.inl i) - R.beta i) := by
    rw [SemialgebraicPOP.mem_popFeasibleSet_iff, hdom]; dsimp only [P0, huberPolyOptProblem]
    simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, eval_rename, Sum.elim_comp_inl, map_sub,
      map_pow, map_one, map_mul, map_neg, eval_X, eval_C, sub_eq_zero, sq_eq_one_iff, ← hresSq,
      Set.mem_ofPred, forall_and]; tauto
  have heval (x : Fin d → ℝ) (y : Fin N ⊕ Fin N → ℝ) : eval (Sum.elim x y) P0.obj =
      (∑ i : Fin N, ((1 + y (Sum.inr i)) / 2 * ((y (Sum.inl i)) ^ 2 / (2 * (R.beta i) ^ 2)) +
        (1 - y (Sum.inr i)) / 2 * (y (Sum.inl i) / R.beta i - 1 / 2))) + R.regularizer x := by
    dsimp only [P0, huberPolyOptProblem]; rw [hψ x]
    simp only [map_add, map_sum, map_mul, map_sub, map_pow, map_one, eval_C, eval_X, eval_rename,
      Sum.elim_inr, Sum.elim_comp_inl]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have href := pop_reformulation_of_fiber_min (R := R) (ρ := huberCost) (P := P0)
    (fun x y hf ↦ ⟨((hfeas_iff x y).mp hf).1, by
      rw [heval, R.objective_apply]; exact le_of_eq (congrArg (· + R.regularizer x)
        (Finset.sum_congr rfl fun i _ ↦
          ((huber_fiber_spec (hβi i)).1 _ _ (((hfeas_iff x y).mp hf).2 i)).symm))⟩)
    (fun x hx ↦ by
      choose γ θ hγθ using fun i : Fin N ↦
        (huber_fiber_spec (r := R.residual x (R.meas i)) (hβi i)).2
      refine ⟨Sum.elim γ θ, (hfeas_iff x _).mpr ⟨hx, fun i ↦ by simpa using hγθ i⟩, ?_⟩
      rw [heval, R.objective_apply]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by simpa using (huber_fiber_spec (hβi i)).1 _ _ (hγθ i))
  obtain ⟨lh', lg', P', hopt, hmin⟩ := exists_fin_polyOptProblem P0
  refine ⟨lh', lg', P', hopt.trans href.1, fun x ↦ (href.2 x).trans
    ⟨fun ⟨y, hy⟩ ↦ ⟨y ∘ Sum.inl, y ∘ Sum.inr, (hmin _).mpr ((show Sum.elim (y ∘ Sum.inl)
      (y ∘ Sum.inr) = y by ext (_ | _) <;> rfl) ▸ hy)⟩,
     fun ⟨γ, θ, hγθ⟩ ↦ ⟨Sum.elim γ θ, (hmin _).mp hγθ⟩⟩⟩

/-- Exact POP reformulation of outlier-robust adaptive estimation (`adaptiveCost s` for
`s ∈ ℚ \ {0, 2}`) on `Fin d ⊕ Fin N` with nonnegativity slacks `γ_i ≥ 0`. -/
theorem adaptive_robust_as_pop {d N : ℕ} {Z : Type*} {R : RobustEstProblem d N Z}
    {s : ℚ} (hs0 : s ≠ 0) (hs2 : s ≠ 2)
    (hPoly : IsPolyExpressibleRobust R) (hβ : R.HasPosBeta) :
    ∃ (lh' lg' : ℕ) (P : SemialgebraicPOP (Fin d ⊕ Fin N) (Fin lh') (Fin lg')),
      P.popInf = R.optVal (adaptiveCost s) ∧
        ∀ x : Fin d → ℝ, R.IsGlobalMinimizer (adaptiveCost s) x ↔
          ∃ γ : Fin N → ℝ, P.IsGlobalMinimizer (Sum.elim x γ) := by
  classical
  obtain ⟨hq_ex, ⟨ψp, hψ⟩, lh, lg, eqC, ineqC, hdom⟩ := isPolyExpressibleRobust_iff.mp hPoly
  choose resSq hresSq using hq_ex; have hβi := R.hasPosBeta_iff.mp hβ
  refine finish_single_pop (P0 := adaptivePolyOptProblem s resSq R.beta ψp eqC ineqC)
    (fun x i t ↦
      t = (((R.residual x (R.meas i)) ^ 2 / (R.beta i) ^ 2) / |(s : ℝ) - 2| + 1) ^ ((s : ℝ) / 2))
    (fun _ _ t ↦ |(s : ℝ) - 2| / (s : ℝ) * (t - 1))
    (fun x γ ↦ by
      have hset (i : Fin N) : 0 ≤ γ i ∧
          adaptiveConstraint s (γ i) ((R.residual x (R.meas i)) ^ 2) (R.beta i) = 0 ↔
            γ i = (((R.residual x (R.meas i)) ^ 2 / (R.beta i) ^ 2) / |(s : ℝ) - 2| + 1) ^
              ((s : ℝ) / 2) := by
        simpa using Set.ext_iff.mp
          (adaptiveSlackSet_eq_singleton hs0 hs2 (hβi i) (sq_nonneg _)) (γ i)
      rw [SemialgebraicPOP.mem_popFeasibleSet_iff, hdom]; dsimp only [adaptivePolyOptProblem]
      simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, eval_rename, Sum.elim_comp_inl,
        eval_adaptiveConstraintPoly, eval_X, ← hresSq, Set.mem_ofPred]; grind)
    (fun x γ ↦ by
      dsimp only [adaptivePolyOptProblem]; rw [hψ x]
      simp only [map_add, map_sum, map_mul, map_sub, map_one, eval_C, eval_X, eval_rename,
        Sum.elim_inr, Sum.elim_comp_inl])
    (fun _ _ _ _ ht ↦ by simp [ht, adaptiveCost_apply])
    (fun _ _ _ ↦ ⟨_, rfl, by simp [adaptiveCost_apply]⟩)

/-! ### Unguarded Adaptive POP Discrepancy and `SO(3)` Counterexample -/

private lemma mem_unguardedAdaptive_iff {d N lh lg : ℕ} {Z : Type*} {R : RobustEstProblem d N Z}
    {s : ℚ} (hs0 : s ≠ 0) (hs2 : s ≠ 2) (hβ : R.HasPosBeta)
    {resSq : Fin N → MvPolynomial (Fin d) ℝ}
    (hresSq : ∀ i x, (R.residual x (R.meas i)) ^ 2 = eval x (resSq i))
    {eqC : Fin lh → MvPolynomial (Fin d) ℝ} {ineqC : Fin lg → MvPolynomial (Fin d) ℝ}
    (hdom : R.domain = {x | (∀ k, eval x (eqC k) = 0) ∧ (∀ j, 0 ≤ eval x (ineqC j))})
    (x : Fin d → ℝ) (γ : Fin N → ℝ) :
    Sum.elim x γ ∈ (unguardedAdaptivePolyOptProblem s resSq R.beta eqC ineqC).popFeasibleSet ↔
      x ∈ R.domain ∧ ∀ i,
        |γ i| = (((R.residual x (R.meas i)) ^ 2 / (R.beta i) ^ 2) / |(s : ℝ) - 2| + 1) ^
          ((s : ℝ) / 2) := by
  have hβi := R.hasPosBeta_iff.mp hβ
  have hcon (i : Fin N) :
      adaptiveConstraint s (γ i) ((R.residual x (R.meas i)) ^ 2) (R.beta i) = 0 ↔
        |γ i| = (((R.residual x (R.meas i)) ^ 2 / (R.beta i) ^ 2) / |(s : ℝ) - 2| + 1) ^
          ((s : ℝ) / 2) := adaptiveConstraint_eq_zero_iff_abs hs0 hs2 (hβi i) (sq_nonneg _)
  rw [SemialgebraicPOP.mem_popFeasibleSet_iff, hdom]; dsimp only [unguardedAdaptivePolyOptProblem]
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, eval_rename, Sum.elim_comp_inl,
    eval_adaptiveConstraintPoly, ← hresSq, hcon, Set.mem_ofPred]; tauto

/-- When `s < 0` and `R.regularizer = 0`, `|s - 2| / s < 0` favors the positive root, so
`unguardedAdaptivePolyOptProblem` agrees with `R.optVal (adaptiveCost s)`. -/
theorem unguardedAdaptive_optVal_eq_of_neg {d N lh lg : ℕ} {Z : Type*}
    {R : RobustEstProblem d N Z} {s : ℚ} (hs : s < 0) (hβ : R.HasPosBeta)
    (hreg : R.regularizer = 0) (resSq : Fin N → MvPolynomial (Fin d) ℝ)
    (hresSq : ∀ i x, (R.residual x (R.meas i)) ^ 2 = eval x (resSq i))
    (eqC : Fin lh → MvPolynomial (Fin d) ℝ) (ineqC : Fin lg → MvPolynomial (Fin d) ℝ)
    (hdom : R.domain = {x | (∀ k, eval x (eqC k) = 0) ∧ (∀ j, 0 ≤ eval x (ineqC j))}) :
    (unguardedAdaptivePolyOptProblem s resSq R.beta eqC ineqC).popInf =
      R.optVal (adaptiveCost s) := by
  have hsR : (s : ℝ) < 0 := by exact_mod_cast hs
  have hs2 : s ≠ 2 := by linarith
  refine (pop_reformulation_of_fiber_min (R := R) (ρ := adaptiveCost s)
    (P := unguardedAdaptivePolyOptProblem s resSq R.beta eqC ineqC)
    (fun x γ hf ↦ ?_) (fun x hx ↦ ?_)).1
  · obtain ⟨hx, habs⟩ := (mem_unguardedAdaptive_iff hs.ne hs2 hβ hresSq hdom x γ).mp hf
    refine ⟨hx, ?_⟩; dsimp only [unguardedAdaptivePolyOptProblem]; rw [R.objective_apply, hreg]
    simp only [Pi.zero_apply, add_zero, map_sum, map_mul, map_sub, map_one, eval_C, eval_X,
      Sum.elim_inr]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [adaptiveCost_apply, ← habs i]
    exact mul_le_mul_of_nonpos_left (by linarith [le_abs_self (γ i)])
      (div_nonpos_of_nonneg_of_nonpos (abs_nonneg _) hsR.le)
  · refine ⟨fun i ↦
      (((R.residual x (R.meas i)) ^ 2 / (R.beta i) ^ 2) / |(s : ℝ) - 2| + 1) ^ ((s : ℝ) / 2),
      (mem_unguardedAdaptive_iff hs.ne hs2 hβ hresSq hdom x _).mpr ⟨hx, fun i ↦
        abs_of_nonneg (Real.rpow_nonneg (by positivity) _)⟩, ?_⟩
    dsimp only [unguardedAdaptivePolyOptProblem]; rw [R.objective_apply, hreg]
    simp [adaptiveCost_apply]

/-- Whenever `0 < s` (`s ≠ 2`), `0 < N`, `R.regularizer = 0`, and `R.domain` is nonempty,
`unguardedAdaptivePolyOptProblem` has a strictly negative optimal value whereas
`0 ≤ R.optVal (adaptiveCost s)`. -/
theorem unguardedAdaptive_optVal_lt_zero_of_pos {d N lh lg : ℕ} {Z : Type*}
    {R : RobustEstProblem d N Z} {s : ℚ} (hs : 0 < s) (hs2 : s ≠ 2)
    (hN : 0 < N) (hβ : R.HasPosBeta) (hreg : R.regularizer = 0) (hne : R.domain.Nonempty)
    (resSq : Fin N → MvPolynomial (Fin d) ℝ)
    (hresSq : ∀ i x, (R.residual x (R.meas i)) ^ 2 = eval x (resSq i))
    (eqC : Fin lh → MvPolynomial (Fin d) ℝ) (ineqC : Fin lg → MvPolynomial (Fin d) ℝ)
    (hdom : R.domain = {x | (∀ k, eval x (eqC k) = 0) ∧ (∀ j, 0 ≤ eval x (ineqC j))}) :
    (unguardedAdaptivePolyOptProblem s resSq R.beta eqC ineqC).popInf < (0 : EReal) ∧
      (0 : EReal) ≤ R.optVal (adaptiveCost s) ∧
      (unguardedAdaptivePolyOptProblem s resSq R.beta eqC ineqC).popInf ≠
        R.optVal (adaptiveCost s) := by
  classical
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hc_pos : 0 < |(s : ℝ) - 2| / (s : ℝ) :=
    div_pos (abs_pos.mpr fun h ↦ hs2 (by exact_mod_cast sub_eq_zero.mp h)) hsR
  obtain ⟨x₀, hx₀⟩ := hne
  let γ₀ : Fin N → ℝ := fun i ↦
    -((((R.residual x₀ (R.meas i)) ^ 2 / (R.beta i) ^ 2) / |(s : ℝ) - 2| + 1) ^ ((s : ℝ) / 2))
  let P0 := unguardedAdaptivePolyOptProblem s resSq R.beta eqC ineqC
  have hfeas : Sum.elim x₀ γ₀ ∈ P0.popFeasibleSet :=
    (mem_unguardedAdaptive_iff hs.ne' hs2 hβ hresSq hdom x₀ γ₀).mpr ⟨hx₀, fun i ↦ by
      dsimp [γ₀]; rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]⟩
  have hterm_neg (i : Fin N) : |(s : ℝ) - 2| / (s : ℝ) * (γ₀ i - 1) < 0 :=
    mul_neg_of_pos_of_neg hc_pos (by
      have := Real.one_le_rpow (le_add_of_nonneg_left (div_nonneg (div_nonneg
        (sq_nonneg (R.residual x₀ (R.meas i))) (sq_nonneg (R.beta i)))
        (abs_nonneg ((s : ℝ) - 2)))) (show 0 ≤ (s : ℝ) / 2 by linarith)
      dsimp [γ₀]; linarith)
  have heval_neg : eval (Sum.elim x₀ γ₀) P0.obj < 0 := by
    dsimp only [P0, unguardedAdaptivePolyOptProblem]
    simp only [map_sum, map_mul, map_sub, map_one, eval_C, eval_X, Sum.elim_inr]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hN⟩ : Fin N))]
    exact add_neg_of_neg_of_nonpos (hterm_neg ⟨0, hN⟩)
      (Finset.sum_nonpos fun i _ ↦ (hterm_neg i).le)
  have hlt : P0.popInf < (0 : EReal) :=
    (P0.popInf_le_of_mem hfeas).trans_lt (EReal.coe_lt_coe_iff.mpr heval_neg)
  have hge : (0 : EReal) ≤ R.optVal (adaptiveCost s) := by
    rw [RobustEstProblem.optVal_def]
    refine le_sInf_iff.mpr <| Set.forall_mem_image.mpr fun x _ ↦ ?_
    rw [R.objective_apply, hreg, Pi.zero_apply, add_zero]
    exact EReal.coe_nonneg.mpr (Finset.sum_nonneg fun i _ ↦
      adaptiveCost_nonneg hs.ne' hs2 _ (R.hasPosBeta_iff.mp hβ i))
  exact ⟨hlt, hge, (hlt.trans_le hge).ne⟩

/-- Unflattening a vector in `Fin 9 → ℝ` into a `3 × 3` real matrix via `finProdFinEquiv`. -/
def matOfVec3 (x : Fin 9 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := fun i j ↦ x (finProdFinEquiv (i, j))
/-- Definitional formula for `matOfVec3`. -/
theorem matOfVec3_def (x : Fin 9 → ℝ) : matOfVec3 x = fun i j ↦ x (finProdFinEquiv (i, j)) := by rfl
/-- Entrywise evaluation of `matOfVec3`. -/
@[simp, grind =] theorem matOfVec3_apply (x : Fin 9 → ℝ) (i j : Fin 3) :
    matOfVec3 x i j = x (finProdFinEquiv (i, j)) := by rfl

/-- Vectorizing a `3 × 3` real matrix into `Fin 9 → ℝ` via `finProdFinEquiv.symm`. -/
def vecOfMat3 (M : Matrix (Fin 3) (Fin 3) ℝ) : Fin 9 → ℝ :=
  fun k ↦ M ((finProdFinEquiv (m := 3) (n := 3)).symm k).1
    ((finProdFinEquiv (m := 3) (n := 3)).symm k).2
/-- Definitional formula for `vecOfMat3`. -/
theorem vecOfMat3_def (M : Matrix (Fin 3) (Fin 3) ℝ) : vecOfMat3 M = fun k ↦
    M ((finProdFinEquiv (m := 3) (n := 3)).symm k).1
      ((finProdFinEquiv (m := 3) (n := 3)).symm k).2 := by rfl
/-- `matOfVec3` is a left inverse to `vecOfMat3`. -/
@[simp, grind =] theorem matOfVec3_vecOfMat3 (M : Matrix (Fin 3) (Fin 3) ℝ) :
    matOfVec3 (vecOfMat3 M) = M := by ext i j; simp [vecOfMat3_def]

private noncomputable def matPoly3 : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 9) ℝ) :=
  fun i j ↦ X (finProdFinEquiv (i, j))

private noncomputable def so3EqSum : Fin 9 ⊕ Fin 1 → MvPolynomial (Fin 9) ℝ :=
  Sum.elim (fun k ↦ (matPoly3 * matPoly3.transpose - 1)
      ((finProdFinEquiv (m := 3) (n := 3)).symm k).1
      ((finProdFinEquiv (m := 3) (n := 3)).symm k).2)
    (fun _ ↦ matPoly3.det - 1)

/-- Ten polynomial equality constraints in `Fin 9` cutting out `SO(3)`. -/
noncomputable def so3EqConstraint : Fin 10 → MvPolynomial (Fin 9) ℝ :=
  so3EqSum ∘ (finSumFinEquiv (m := 9) (n := 1)).symm

/-- Squared Frobenius chordal residual polynomial `‖M - I_3‖_F^2` on `Fin 9`. -/
noncomputable def so3IdResSq : Fin 1 → MvPolynomial (Fin 9) ℝ :=
  fun _ ↦ ∑ i : Fin 3, ∑ j : Fin 3, (matPoly3 i j - C ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)) ^ 2

/-- Single rotation averaging problem on `SO(3)` (`d = 9`, `N = 1`, `z_0 = I_3`, `β_0 = 1`). -/
noncomputable def singleRotSO3Problem : RobustEstProblem 9 1 (Matrix (Fin 3) (Fin 3) ℝ) :=
  ⟨{x : Fin 9 → ℝ | matOfVec3 x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ}, fun _ ↦ 1,
    fun x Z ↦ Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3, (matOfVec3 x i j - Z i j) ^ 2), fun _ ↦ 1, 0⟩

/-- Literal unguarded `(ADT)` POP for `singleRotSO3Problem` at `s = 1`. -/
noncomputable def unguardedAdaptiveSO3POP :
    SemialgebraicPOP (Fin 9 ⊕ Fin 1) (Fin 10 ⊕ Fin 1) (Fin 0) :=
  unguardedAdaptivePolyOptProblem 1 so3IdResSq (fun _ ↦ 1) so3EqConstraint Fin.elim0

private lemma eval_so3EqConstraint_iff (x : Fin 9 → ℝ) :
    (∀ k : Fin 10, eval x (so3EqConstraint k) = 0) ↔
      matOfVec3 x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hinl (i j : Fin 3) : eval x ((matPoly3 * matPoly3.transpose - 1) i j) =
      (matOfVec3 x * (matOfVec3 x).transpose - 1) i j := by
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      matPoly3, matOfVec3_apply, map_sub, map_sum, map_mul, eval_X]; split_ifs <;> simp
  have hdet_ev : eval x (matPoly3.det - 1) = (matOfVec3 x).det - 1 := by
    have hmap : (eval x).mapMatrix matPoly3 = matOfVec3 x := by ext i j; simp [matPoly3]
    rw [map_sub, map_one, RingHom.map_det, hmap]
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff,
    ← sub_eq_zero (b := (1 : Matrix (Fin 3) (Fin 3) ℝ)), ← Matrix.ext_iff]
  refine ⟨fun h ↦ ⟨fun i j ↦ ?_, sub_eq_zero.mp ?_⟩, fun ⟨hO, hd⟩ k ↦ ?_⟩
  · have hk := h ((finSumFinEquiv (m := 9) (n := 1)) (Sum.inl (finProdFinEquiv (i, j))))
    dsimp only [so3EqConstraint, Function.comp_apply, so3EqSum] at hk
    rwa [Equiv.symm_apply_apply, Sum.elim_inl, Equiv.symm_apply_apply, hinl] at hk
  · have hk := h ((finSumFinEquiv (m := 9) (n := 1)) (Sum.inr 0))
    dsimp only [so3EqConstraint, Function.comp_apply, so3EqSum] at hk
    rwa [Equiv.symm_apply_apply, Sum.elim_inr, hdet_ev] at hk
  · dsimp only [so3EqConstraint, Function.comp_apply]
    rcases (finSumFinEquiv (m := 9) (n := 1)).symm k with idx | _
    · dsimp only [so3EqSum, Sum.elim_inl]; rw [hinl]; exact hO _ _
    · dsimp only [so3EqSum, Sum.elim_inr]; rw [hdet_ev, hd, sub_self]

private lemma so3_frobenius_sq_le_eight {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∑ i : Fin 3, ∑ j : Fin 3, (A i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) ^ 2 ≤ 8 := by
  obtain ⟨hO, hdet⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp hA
  have hO' : A.transpose * A = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hO
  have hO1 : A * A.transpose = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hO
  let cof : Matrix (Fin 3) (Fin 3) ℝ :=
    !![A 1 1 * A 2 2 - A 1 2 * A 2 1, A 0 2 * A 2 1 - A 0 1 * A 2 2, A 0 1 * A 1 2 - A 0 2 * A 1 1;
       A 1 2 * A 2 0 - A 1 0 * A 2 2, A 0 0 * A 2 2 - A 0 2 * A 2 0, A 0 2 * A 1 0 - A 0 0 * A 1 2;
       A 1 0 * A 2 1 - A 1 1 * A 2 0, A 0 1 * A 2 0 - A 0 0 * A 2 1, A 0 0 * A 1 1 - A 0 1 * A 1 0]
  have hmul_cof : A * cof = 1 := by
    rw [Matrix.det_fin_three] at hdet; rw [← Matrix.ext_iff]
    simp only [Fin.forall_fin_succ, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      IsEmpty.forall_iff, and_true, Matrix.mul_apply, Fin.sum_univ_three, cof, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.one_apply, Fin.reduceEq,
      ↓reduceIte]
    exact ⟨⟨by rw [← hdet]; ring, by ring, by ring⟩,
      ⟨by ring, by rw [← hdet]; ring, by ring⟩, ⟨by ring, by ring, by rw [← hdet]; ring⟩⟩
  have hcof_eq : cof = A.transpose := by
    rw [← one_mul cof, ← hO', Matrix.mul_assoc, hmul_cof, mul_one]
  have hc00 : A 0 0 = A 1 1 * A 2 2 - A 1 2 * A 2 1 := by
    simpa [cof] using (congr_fun (congr_fun hcof_eq 0) 0).symm
  have hc11 : A 1 1 = A 0 0 * A 2 2 - A 0 2 * A 2 0 := by
    simpa [cof] using (congr_fun (congr_fun hcof_eq 1) 1).symm
  have hc22 : A 2 2 = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
    simpa [cof] using (congr_fun (congr_fun hcof_eq 2) 2).symm
  have hr0 : A 0 0 ^ 2 + A 0 1 ^ 2 + A 0 2 ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using congr_fun (congr_fun hO1 0) 0
  have hr1 : A 1 0 ^ 2 + A 1 1 ^ 2 + A 1 2 ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using congr_fun (congr_fun hO1 1) 1
  have hr2 : A 2 0 ^ 2 + A 2 1 ^ 2 + A 2 2 ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using congr_fun (congr_fun hO1 2) 2
  have hsos : (3 - (A 0 0 + A 1 1 + A 2 2)) * (1 + (A 0 0 + A 1 1 + A 2 2)) =
      (A 1 2 - A 2 1) ^ 2 + (A 2 0 - A 0 2) ^ 2 + (A 0 1 - A 1 0) ^ 2 := by
    have hid : (3 - (A 0 0 + A 1 1 + A 2 2)) * (1 + (A 0 0 + A 1 1 + A 2 2)) -
        ((A 1 2 - A 2 1) ^ 2 + (A 2 0 - A 0 2) ^ 2 + (A 0 1 - A 1 0) ^ 2) =
        3 - (A 0 0 ^ 2 + A 0 1 ^ 2 + A 0 2 ^ 2) - (A 1 0 ^ 2 + A 1 1 ^ 2 + A 1 2 ^ 2) -
          (A 2 0 ^ 2 + A 2 1 ^ 2 + A 2 2 ^ 2) + 2 * (A 0 0 - (A 1 1 * A 2 2 - A 1 2 * A 2 1)) +
          2 * (A 1 1 - (A 0 0 * A 2 2 - A 0 2 * A 2 0)) +
          2 * (A 2 2 - (A 0 0 * A 1 1 - A 0 1 * A 1 0)) := by ring
    rw [hr0, hr1, hr2, ← hc00, ← hc11, ← hc22] at hid; linarith
  have htr_le : A 0 0 + A 1 1 + A 2 2 ≤ 3 := by
    linarith [show A 0 0 ≤ 1 by nlinarith [hr0, sq_nonneg (A 0 1), sq_nonneg (A 0 2)],
      show A 1 1 ≤ 1 by nlinarith [hr1, sq_nonneg (A 1 0), sq_nonneg (A 1 2)],
      show A 2 2 ≤ 1 by nlinarith [hr2, sq_nonneg (A 2 0), sq_nonneg (A 2 1)]]
  have htr : -1 ≤ A 0 0 + A 1 1 + A 2 2 := by
    have hnn : 0 ≤ (3 - (A 0 0 + A 1 1 + A 2 2)) * (1 + (A 0 0 + A 1 1 + A 2 2)) := by
      rw [hsos]; positivity
    rcases eq_or_lt_of_le htr_le with heq | hlt <;> [linarith; nlinarith [hnn, hlt]]
  simp only [Fin.sum_univ_three, Matrix.one_apply, Fin.reduceEq, ↓reduceIte]
  linarith [show (A 0 0 - 1) ^ 2 + (A 0 1 - 0) ^ 2 + (A 0 2 - 0) ^ 2 +
      ((A 1 0 - 0) ^ 2 + (A 1 1 - 1) ^ 2 + (A 1 2 - 0) ^ 2) +
      ((A 2 0 - 0) ^ 2 + (A 2 1 - 0) ^ 2 + (A 2 2 - 1) ^ 2) =
      (A 0 0 ^ 2 + A 0 1 ^ 2 + A 0 2 ^ 2) + (A 1 0 ^ 2 + A 1 1 ^ 2 + A 1 2 ^ 2) +
        (A 2 0 ^ 2 + A 2 1 ^ 2 + A 2 2 ^ 2) + 3 - 2 * (A 0 0 + A 1 1 + A 2 2) by ring,
    hr0, hr1, hr2, htr]

/-- On single rotation averaging over `SO(3)`, `singleRotSO3Problem` satisfies
`IsPolyExpressibleRobust`, `HasPosBeta`, and `domain.Nonempty`, with true adaptive optimal value
`0` at `s = 1`, whereas the unguarded POP `unguardedAdaptiveSO3POP` has exact optimal value `-4`.
-/
theorem optVal_unguardedAdaptiveSO3POP :
    IsPolyExpressibleRobust singleRotSO3Problem ∧ singleRotSO3Problem.HasPosBeta ∧
      singleRotSO3Problem.domain.Nonempty ∧
      singleRotSO3Problem.optVal (adaptiveCost 1) = (0 : EReal) ∧
      unguardedAdaptiveSO3POP.popInf = ((-4 : ℝ) : EReal) ∧
      unguardedAdaptiveSO3POP.popInf ≠ singleRotSO3Problem.optVal (adaptiveCost 1) := by
  have hresSq (i : Fin 1) (x : Fin 9 → ℝ) :
      (singleRotSO3Problem.residual x (singleRotSO3Problem.meas i)) ^ 2 =
        eval x (so3IdResSq i) := by
    dsimp [singleRotSO3Problem, so3IdResSq]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [matPoly3]
  have hdom : singleRotSO3Problem.domain = {x : Fin 9 → ℝ |
      (∀ k, eval x (so3EqConstraint k) = 0) ∧ (∀ j : Fin 0, 0 ≤ eval x (Fin.elim0 j))} := by
    ext x; simp [singleRotSO3Problem, eval_so3EqConstraint_iff]
  have hPoly : IsPolyExpressibleRobust singleRotSO3Problem :=
    isPolyExpressibleRobust_iff.mpr ⟨fun i ↦ ⟨so3IdResSq i, hresSq i⟩,
      ⟨0, fun _ ↦ by simp [singleRotSO3Problem]⟩, 10, 0, so3EqConstraint, Fin.elim0, hdom⟩
  have hβ : singleRotSO3Problem.HasPosBeta :=
    singleRotSO3Problem.hasPosBeta_iff.mpr fun _ ↦ zero_lt_one
  have hx1_mem : vecOfMat3 1 ∈ singleRotSO3Problem.domain := by simp [singleRotSO3Problem]
  have hs12 : (1 : ℚ) ≠ 2 := by decide
  have hopt_true : singleRotSO3Problem.optVal (adaptiveCost 1) = (0 : EReal) := by
    refine le_antisymm ((singleRotSO3Problem.optVal_le_objective (adaptiveCost 1)
        hx1_mem).trans_eq ?_) ?_
    · have h0 : singleRotSO3Problem.residual (vecOfMat3 1) (singleRotSO3Problem.meas 0) = 0 := by
        dsimp [singleRotSO3Problem]; rw [matOfVec3_vecOfMat3]; simp
      rw [RobustEstProblem.objective_apply, Fin.sum_univ_one, h0]
      simp only [singleRotSO3Problem, Pi.zero_apply, add_zero, adaptiveCost_apply]
      exact congrArg (fun v : ℝ ↦ (v : EReal)) (by norm_num)
    · rw [RobustEstProblem.optVal_def]
      refine le_sInf_iff.mpr <| Set.forall_mem_image.mpr fun x _ ↦ ?_
      rw [RobustEstProblem.objective_apply]
      simp only [singleRotSO3Problem, Pi.zero_apply, add_zero, Fin.sum_univ_one]
      exact EReal.coe_nonneg.mpr (adaptiveCost_nonneg one_ne_zero hs12 _ zero_lt_one)
  let Rpi : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, -1]
  have hRpi_mem : Rpi ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    refine ⟨?_, by simp [Rpi, Matrix.det_diagonal, Fin.prod_univ_three]⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Rpi, Matrix.mul_apply, Fin.sum_univ_three]
  have hfeas_pi : Sum.elim (vecOfMat3 Rpi) (fun _ ↦ (-3 : ℝ)) ∈
      unguardedAdaptiveSO3POP.popFeasibleSet := by
    refine (mem_unguardedAdaptive_iff (R := singleRotSO3Problem) one_ne_zero hs12 hβ hresSq hdom
      _ _).mpr ⟨by simp [singleRotSO3Problem, hRpi_mem], fun b ↦ ?_⟩
    rw [Subsingleton.elim b 0, show (singleRotSO3Problem.residual (vecOfMat3 Rpi)
        (singleRotSO3Problem.meas 0)) ^ 2 = 8 by
      dsimp [singleRotSO3Problem]
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp only [matOfVec3_vecOfMat3, Fin.sum_univ_three, Rpi, Matrix.diagonal_apply,
        Matrix.one_apply, Fin.reduceEq, ↓reduceIte]; norm_num]
    simp [singleRotSO3Problem]; norm_num
  have hopt_unguarded : unguardedAdaptiveSO3POP.popInf = ((-4 : ℝ) : EReal) := by
    refine le_antisymm ((unguardedAdaptiveSO3POP.popInf_le_of_mem hfeas_pi).trans_eq ?_) ?_
    · dsimp only [unguardedAdaptiveSO3POP, unguardedAdaptivePolyOptProblem]
      simp only [Fin.sum_univ_one, map_mul, map_sub, map_one, eval_C, eval_X, Sum.elim_inr]
      exact congrArg (fun v : ℝ ↦ (v : EReal)) (by norm_num)
    · rw [SemialgebraicPOP.popInf_def]
      refine le_sInf_iff.mpr <| Set.forall_mem_image.mpr fun z hz ↦ ?_
      have hz_eq : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by ext (_ | _) <;> rfl
      rw [← hz_eq] at hz ⊢
      obtain ⟨hx_so3, habs⟩ := (mem_unguardedAdaptive_iff (R := singleRotSO3Problem) one_ne_zero
        hs12 hβ hresSq hdom (z ∘ Sum.inl) (z ∘ Sum.inr)).mp hz
      have hsq_le : (singleRotSO3Problem.residual (z ∘ Sum.inl)
          (singleRotSO3Problem.meas 0)) ^ 2 ≤ 8 := by
        dsimp [singleRotSO3Problem]
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        exact so3_frobenius_sq_le_eight hx_so3
      have hbase_le : ((singleRotSO3Problem.residual (z ∘ Sum.inl)
          (singleRotSO3Problem.meas 0)) ^ 2 / (singleRotSO3Problem.beta 0) ^ 2) /
          |((1 : ℚ) : ℝ) - 2| + 1 ≤ 9 := by
        change _ / (1 : ℝ) ^ 2 / _ + 1 ≤ 9; norm_num; linarith
      have hγ_ge : -3 ≤ z (Sum.inr 0) := neg_le_of_abs_le <| by
        calc |z (Sum.inr 0)| = _ := habs 0
          _ ≤ (9 : ℝ) ^ (((1 : ℚ) : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) hbase_le (by norm_num)
          _ = 3 := by norm_num
      dsimp only [unguardedAdaptiveSO3POP, unguardedAdaptivePolyOptProblem]
      simp only [Fin.sum_univ_one, map_mul, map_sub, map_one, eval_C, eval_X, Sum.elim_inr,
        Function.comp_apply]
      exact EReal.coe_le_coe_iff.mpr (by norm_num; linarith)
  refine ⟨hPoly, hβ, ⟨vecOfMat3 1, hx1_mem⟩, hopt_true, hopt_unguarded, ?_⟩
  rw [hopt_unguarded, hopt_true]; exact fun h ↦ absurd (EReal.coe_eq_coe_iff.mp h) (by norm_num)

/-! ### Analytical Comparison of TLS with Other Robust Costs (`remark:TLSvsothers`) -/

/-- Outlier tail constancy of `tlsCost`: for `0 < β` and `β < |r|`, `tlsCost r β = 1`. -/
theorem tlsCost_eq_one_of_lt_abs {r β : ℝ} (hβ : 0 < β) (hr : β < |r|) : tlsCost r β = 1 := by
  rw [tlsCost_eq_ite hβ]; split_ifs <;> [linarith; rfl]

/-- Outlier tail constancy of `mcCost`: for `β < |r|`, `mcCost r β = 1`. -/
theorem mcCost_eq_one_of_lt_abs {r β : ℝ} (hr : β < |r|) : mcCost r β = 1 := by
  rw [mcCost_apply]; split_ifs <;> [linarith; rfl]

/-- Outlier tail constancy of `tbCost`: for `β < |r|`, `tbCost r β = 1 / 3`. -/
theorem tbCost_eq_one_third_of_lt_abs {r β : ℝ} (hr : β < |r|) : tbCost r β = 1 / 3 := by
  rw [tbCost_apply]; split_ifs <;> [linarith; rfl]

/-- `l1Cost` is strictly increasing on `[0, ∞)` for `0 < β`. -/
theorem strictMonoOn_l1Cost_Ici {β : ℝ} (hβ : 0 < β) :
    StrictMonoOn (fun r ↦ l1Cost r β) (Set.Ici 0) := fun r₁ hr₁ r₂ hr₂ hlt ↦ by
  dsimp only; rw [l1Cost_apply, l1Cost_apply, abs_of_nonneg hr₁, abs_of_nonneg hr₂]
  exact div_lt_div_of_pos_right hlt hβ

/-- `l1Cost r β → ∞` as `r → ∞` for `0 < β`. -/
theorem tendsto_l1Cost_atTop {β : ℝ} (hβ : 0 < β) :
    Filter.Tendsto (fun r ↦ l1Cost r β) Filter.atTop Filter.atTop := by
  refine (Filter.Tendsto.const_mul_atTop (inv_pos.mpr hβ) Filter.tendsto_id).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with r hr
  dsimp only [id]; rw [l1Cost_apply, abs_of_nonneg hr, div_eq_inv_mul]

private lemma huberCost_of_le {r β : ℝ} (hβ : 0 < β) (hr : β ≤ r) :
    huberCost r β = r / β - 1 / 2 := by
  rw [huberCost_apply, abs_of_nonneg (hβ.le.trans hr)]; split_ifs with hle
  · obtain rfl := le_antisymm hle hr; field_simp [hβ.ne']; ring
  · rfl

/-- `huberCost` is strictly increasing on `[β, ∞)` for `0 < β`. -/
theorem strictMonoOn_huberCost_Ici {β : ℝ} (hβ : 0 < β) :
    StrictMonoOn (fun r ↦ huberCost r β) (Set.Ici β) := fun r₁ hr₁ r₂ hr₂ hlt ↦ by
  dsimp only; rw [huberCost_of_le hβ hr₁, huberCost_of_le hβ hr₂]
  linarith [div_lt_div_of_pos_right hlt hβ]

/-- `huberCost r β → ∞` as `r → ∞` for `0 < β`. -/
theorem tendsto_huberCost_atTop {β : ℝ} (hβ : 0 < β) :
    Filter.Tendsto (fun r ↦ huberCost r β) Filter.atTop Filter.atTop := by
  refine ((Filter.Tendsto.const_mul_atTop (inv_pos.mpr hβ) Filter.tendsto_id).atTop_add
    (tendsto_const_nhds (x := (-1 / 2 : ℝ)))).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop β] with r hr
  dsimp only [id]; rw [huberCost_of_le hβ hr]; ring

/-- `gmCost` is strictly increasing on `[0, ∞)` for `0 < β`. -/
theorem strictMonoOn_gmCost_Ici {β : ℝ} (hβ : 0 < β) :
    StrictMonoOn (fun r ↦ gmCost r β) (Set.Ici 0) := by
  have hgm_id (r : ℝ) : gmCost r β = 1 - 1 / (1 + r ^ 2 / β ^ 2) := by
    rw [gmCost_apply]; have hpos : 0 < 1 + r ^ 2 / β ^ 2 := by positivity
    field_simp [hpos.ne']; ring
  intro r₁ hr₁ r₂ _ hlt; dsimp only; rw [hgm_id r₁, hgm_id r₂]
  have hdiv : r₁ ^ 2 / β ^ 2 < r₂ ^ 2 / β ^ 2 :=
    div_lt_div_of_pos_right (pow_lt_pow_left₀ hlt hr₁ two_ne_zero) (sq_pos_of_pos hβ)
  linarith [one_div_lt_one_div_of_lt (by positivity : 0 < 1 + r₁ ^ 2 / β ^ 2)
    (by linarith : 1 + r₁ ^ 2 / β ^ 2 < 1 + r₂ ^ 2 / β ^ 2)]

/-- Continuous 1D scalar estimation family with two consistent inliers at `z₀` and one outlier at
`z₀ + 4 β`, where `mcCost` has infinitely many global minimizers while `tlsCost` has a unique one.
-/
def mcInlierAmbiguityProblem (z₀ β : ℝ) : RobustEstProblem 1 3 ℝ :=
  ⟨Set.univ, ![z₀, z₀, z₀ + 4 * β], fun x z ↦ x 0 - z, fun _ ↦ β, 0⟩

/-- For every `z₀ : ℝ` and `0 < β`, `mcInlierAmbiguityProblem z₀ β` is polynomial-expressible, has
optimal value `1` under both `mcCost` and `tlsCost`, admits infinitely many global minimizers
under `mcCost`, and has the unique global minimizer `fun _ ↦ z₀` under `tlsCost`. -/
theorem mcInlierAmbiguity_infinite_mc_unique_tls (z₀ : ℝ) {β : ℝ} (hβ : 0 < β) :
    let R := mcInlierAmbiguityProblem z₀ β
    IsPolyExpressibleRobust R ∧ R.HasPosBeta ∧
      R.optVal mcCost = (1 : EReal) ∧ R.optVal tlsCost = (1 : EReal) ∧
      {x : Fin 1 → ℝ | R.IsGlobalMinimizer mcCost x}.Infinite ∧
      ∃! x : Fin 1 → ℝ, R.IsGlobalMinimizer tlsCost x := by
  intro R
  have hPoly : IsPolyExpressibleRobust R :=
    isPolyExpressibleRobust_iff.mpr ⟨fun i ↦ ⟨(X 0 - C (R.meas i)) ^ 2,
        fun x ↦ by simp [R, mcInlierAmbiguityProblem]⟩,
      ⟨0, fun _ ↦ by simp [R, mcInlierAmbiguityProblem]⟩,
      0, 0, Fin.elim0, Fin.elim0, by ext x; simp [R, mcInlierAmbiguityProblem]⟩
  have hobj (ρ : ℝ → ℝ → ℝ) (x : Fin 1 → ℝ) :
      R.objective ρ x = 2 * ρ (x 0 - z₀) β + ρ (x 0 - (z₀ + 4 * β)) β := by
    rw [RobustEstProblem.objective_apply]
    simp only [R, mcInlierAmbiguityProblem, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply, add_zero]; ring
  have hout (x : Fin 1 → ℝ) (hx : |x 0 - z₀| ≤ β) : β < |x 0 - (z₀ + 4 * β)| := by
    have htri := abs_sub_le (z₀ + 4 * β) (x 0) z₀
    rw [show z₀ + 4 * β - z₀ = 4 * β by ring, abs_of_pos (by linarith),
      abs_sub_comm (z₀ + 4 * β) (x 0)] at htri; linarith
  have hmc_in (x : Fin 1 → ℝ) (hx : |x 0 - z₀| ≤ β) : R.objective mcCost x = 1 := by
    rw [hobj, mcCost_eq_one_of_lt_abs (hout x hx), mcCost_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd hx h]; norm_num
  have hmc_ge (x : Fin 1 → ℝ) : 1 ≤ R.objective mcCost x := by
    by_cases hx : |x 0 - z₀| ≤ β
    · linarith [hmc_in x hx]
    · rw [hobj, mcCost_eq_one_of_lt_abs (not_le.mp hx)]
      linarith [mcCost_nonneg (x 0 - (z₀ + 4 * β)) β]
  let xStar : Fin 1 → ℝ := fun _ ↦ z₀
  have hxStar_in : |xStar 0 - z₀| ≤ β := by simp [xStar, hβ.le]
  have hmc_min : R.IsGlobalMinimizer mcCost xStar :=
    R.isGlobalMinimizer_iff.mpr ⟨by simp [R, mcInlierAmbiguityProblem],
      fun x' _ ↦ by rw [hmc_in xStar hxStar_in]; exact hmc_ge x'⟩
  have hmc_inf : {x : Fin 1 → ℝ | R.IsGlobalMinimizer mcCost x}.Infinite := by
    let seq : ℕ → (Fin 1 → ℝ) := fun n _ ↦ z₀ + β / ((n : ℝ) + 1)
    refine Set.infinite_of_injective_forall_mem (f := seq) (fun m n hmn ↦ ?_) fun n ↦ ?_
    · have hdiv : β / ((m : ℝ) + 1) = β / ((n : ℝ) + 1) := by linarith [congr_fun hmn 0]
      rw [div_eq_div_iff (by positivity) (by positivity)] at hdiv
      exact Nat.cast_injective (by linarith [mul_left_cancel₀ hβ.ne' hdiv.symm] : (m : ℝ) = n)
    · have hn_le : |seq n 0 - z₀| ≤ β := by
        dsimp [seq]; rw [add_sub_cancel_left, abs_of_pos (by positivity)]
        exact div_le_self hβ.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact R.isGlobalMinimizer_iff.mpr ⟨by simp [R, mcInlierAmbiguityProblem],
        fun x' _ ↦ by rw [hmc_in _ hn_le]; exact hmc_ge x'⟩
  have htls_in (x : Fin 1 → ℝ) (hx : |x 0 - z₀| ≤ β) :
      R.objective tlsCost x = 2 * ((x 0 - z₀) ^ 2 / β ^ 2) + 1 := by
    rw [hobj, tlsCost_eq_one_of_lt_abs hβ (hout x hx), tlsCost_eq_ite hβ,
      ite_eq_left_iff.mpr fun h ↦ absurd hx h]
  have htls_out (x : Fin 1 → ℝ) (hx : ¬(|x 0 - z₀| ≤ β)) : 2 ≤ R.objective tlsCost x := by
    rw [hobj, tlsCost_eq_one_of_lt_abs hβ (not_le.mp hx)]
    linarith [tlsCost_nonneg (x 0 - (z₀ + 4 * β)) hβ]
  have htls_xStar : R.objective tlsCost xStar = 1 := by rw [htls_in xStar hxStar_in]; simp [xStar]
  have htls_min : R.IsGlobalMinimizer tlsCost xStar :=
    R.isGlobalMinimizer_iff.mpr ⟨by simp [R, mcInlierAmbiguityProblem], fun x' _ ↦ by
      rw [htls_xStar]; by_cases hx : |x' 0 - z₀| ≤ β
      · rw [htls_in x' hx]; linarith [div_nonneg (sq_nonneg (x' 0 - z₀)) (sq_nonneg β)]
      · linarith [htls_out x' hx]⟩
  refine ⟨hPoly, R.hasPosBeta_iff.mpr fun _ ↦ hβ,
    by
      have := (R.isGlobalMinimizer_iff_optVal_eq.mp hmc_min).2
      rwa [hmc_in xStar hxStar_in] at this,
    by have := (R.isGlobalMinimizer_iff_optVal_eq.mp htls_min).2; rwa [htls_xStar] at this,
    hmc_inf, xStar, htls_min, fun x hx ↦ ?_⟩
  have hle : R.objective tlsCost x ≤ 1 := by
    have := (R.isGlobalMinimizer_iff.mp hx).2 xStar (by simp [R, mcInlierAmbiguityProblem])
    rwa [htls_xStar] at this
  have hx_in : |x 0 - z₀| ≤ β := by by_contra hnot; linarith [htls_out x hnot]
  rw [htls_in x hx_in] at hle
  have hdiv0 : (x 0 - z₀) ^ 2 / β ^ 2 = 0 :=
    le_antisymm (by linarith) (div_nonneg (sq_nonneg _) (sq_nonneg _))
  ext i; rw [Subsingleton.elim i 0]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hdiv0).resolve_right
    (sq_pos_of_pos hβ).ne'))

/-- Every adaptive polynomial equality constraint `adaptiveConstraintPoly s resSq beta i` has total
degree at least `2 * s.den` whenever `s ≠ 2`, `0 < beta i`, and `resSq i` is nonnegative at `x₀`. -/
theorem two_mul_den_le_totalDegree_adaptiveConstraintPoly {d N : ℕ} {s : ℚ} (hs2 : s ≠ 2)
    (resSq : Fin N → MvPolynomial (Fin d) ℝ) (beta : Fin N → ℝ) (i : Fin N) (hβ : 0 < beta i)
    (hnn : ∃ x₀ : Fin d → ℝ, 0 ≤ eval x₀ (resSq i)) :
    2 * s.den ≤ (adaptiveConstraintPoly s resSq beta i).totalDegree := by
  classical
  obtain ⟨x₀, hx₀⟩ := hnn
  let base : MvPolynomial (Fin d) ℝ := C (((beta i) ^ 2 * |(s : ℝ) - 2|)⁻¹) * resSq i + 1
  rw [adaptiveConstraintPoly_def]
  change 2 * s.den ≤ (if 0 < s.num then
      X (Sum.inr i) ^ (2 * s.den) - rename Sum.inl (base ^ s.num.natAbs)
    else X (Sum.inr i) ^ (2 * s.den) * rename Sum.inl (base ^ s.num.natAbs) - 1).totalDegree
  split_ifs with hp
  · let m : Fin d ⊕ Fin N →₀ ℕ := Finsupp.single (Sum.inr i) (2 * s.den)
    have hcoeff_ren : (rename Sum.inl (base ^ s.num.natAbs)).coeff m = 0 :=
      coeff_rename_eq_zero Sum.inl _ m fun u hu ↦ by
        have h1 := Finsupp.ext_iff.mp hu (Sum.inr i)
        rw [Finsupp.mapDomain_of_notMem_range u (Sum.inr i) (by rintro ⟨_, ⟨⟩⟩)] at h1
        simp [m] at h1
    have hne :
        (X (Sum.inr i) ^ (2 * s.den) - rename Sum.inl (base ^ s.num.natAbs)).coeff m ≠ 0 := by
      rw [coeff_sub, X_pow_eq_monomial, coeff_monomial, hcoeff_ren, sub_zero]; simp [m]
    simpa [m] using le_totalDegree (mem_support_iff.mpr hne)
  · have hden_pos : 0 < (beta i) ^ 2 * |(s : ℝ) - 2| :=
      mul_pos (sq_pos_of_pos hβ) (abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hs2)))
    have hbase_eval : 1 ≤ eval x₀ base := by
      dsimp [base]; simp only [map_add, map_mul, map_one, eval_C]
      exact le_add_of_nonneg_left (mul_nonneg (inv_pos.mpr hden_pos).le hx₀)
    have hpow_ne : base ^ s.num.natAbs ≠ 0 :=
      pow_ne_zero _ fun h0 ↦ by rw [h0, map_zero] at hbase_eval; linarith
    obtain ⟨u, hu⟩ : ∃ u, (base ^ s.num.natAbs).coeff u ≠ 0 := by
      by_contra! hall; exact hpow_ne (MvPolynomial.ext _ _ fun u ↦ by simp [hall u])
    let m : Fin d ⊕ Fin N →₀ ℕ := Finsupp.single (Sum.inr i) (2 * s.den) + u.mapDomain Sum.inl
    have hm_ne : m ≠ 0 := fun h0 ↦ by
      have h1 := Finsupp.ext_iff.mp h0 (Sum.inr i); simp only [m, Finsupp.add_apply,
        Finsupp.single_eq_same, Finsupp.zero_apply] at h1
      rw [Finsupp.mapDomain_of_notMem_range u (Sum.inr i) (by rintro ⟨_, ⟨⟩⟩), add_zero] at h1
      exact absurd h1 (by have := s.pos; omega)
    have hne :
        (X (Sum.inr i) ^ (2 * s.den) * rename Sum.inl (base ^ s.num.natAbs) - 1).coeff m ≠ 0 := by
      rw [coeff_sub, coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hm_ne, sub_zero,
        X_pow_eq_monomial, coeff_monomial_mul, one_mul,
        coeff_rename_mapDomain Sum.inl Sum.inl_injective]; exact hu
    have hsum_ge : 2 * s.den ≤ m.sum fun _ e ↦ e := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
      exact Nat.le_add_right _ _
    exact hsum_ge.trans (le_totalDegree (mem_support_iff.mpr hne))

/-- For `N ≥ 1`, `s ≠ 2`, and `0 < beta 0`, the equality constraint of `adaptivePolyOptProblem`
has total degree at least `2 * s.den` and forces minimum Lasserre order `s.den ≤ P.minOrder`. -/
theorem two_mul_den_le_totalDegree_adaptivePolyOptProblem {d N lh lg : ℕ} {s : ℚ} (hs2 : s ≠ 2)
    (resSq : Fin N → MvPolynomial (Fin d) ℝ) (beta : Fin N → ℝ)
    (reg : MvPolynomial (Fin d) ℝ) (eqConstraint : Fin lh → MvPolynomial (Fin d) ℝ)
    (ineqConstraint : Fin lg → MvPolynomial (Fin d) ℝ)
    (hN : 0 < N) (hβ : 0 < beta ⟨0, hN⟩) (hnn : ∃ x₀ : Fin d → ℝ, 0 ≤ eval x₀ (resSq ⟨0, hN⟩)) :
    let P := adaptivePolyOptProblem s resSq beta reg eqConstraint ineqConstraint
    2 * s.den ≤ (P.eqCon (Sum.inr ⟨0, hN⟩)).totalDegree ∧ s.den ≤ P.minOrder := by
  intro P
  have hdeg : 2 * s.den ≤ (P.eqCon (Sum.inr ⟨0, hN⟩)).totalDegree :=
    two_mul_den_le_totalDegree_adaptiveConstraintPoly hs2 resSq beta ⟨0, hN⟩ hβ hnn
  have hle := P.eqCon_totalDegree_le_two_mul (le_refl P.minOrder) (Sum.inr ⟨0, hN⟩)
  exact ⟨hdeg, by omega⟩

end Papers.arxiv_2109_03349
