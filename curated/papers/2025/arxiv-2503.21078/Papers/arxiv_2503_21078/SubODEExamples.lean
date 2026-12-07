module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nedialko S. Nedialkov, John D. Pryce,
   "Sub-ODEs Simplify Taylor Series Algorithms for Ordinary Differential Equations",
   arXiv:2503.21078, https://arxiv.org/abs/2503.21078, DOI: https://doi.org/10.1137/24m1716161.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.JetDAE
public import Papers.arxiv_2503_21078.SubODE

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Canonical Sub-ODE Families and DAE vs. Implicit-ODE Examples

Formalization of the concrete elementary sub-ODE families (`exp`, real power, coupled `(cos, sin)`)
and the `x' = exp(-x)` versus `x' = exp x` DAE comparison in Section 2 of Nedialkov and Pryce
(`arXiv:2503.21078v1`).

## Main declarations

* Standard sub-ODE families: `Papers.arxiv_2503_21078.expSubODEField`,
  `Papers.arxiv_2503_21078.expSubODEFamily`, `Papers.arxiv_2503_21078.isDefiniteSubODE_exp_iff`,
  `Papers.arxiv_2503_21078.rpowSubODEField`, `Papers.arxiv_2503_21078.rpowSubODEFamily`,
  `Papers.arxiv_2503_21078.isDefiniteSubODE_rpow_iff`, `Papers.arxiv_2503_21078.csSubODEField`,
  `Papers.arxiv_2503_21078.csSubODEFamily`, `Papers.arxiv_2503_21078.csBase`,
  `Papers.arxiv_2503_21078.isSubODEGenerator_csSubODEFamily`,
  `Papers.arxiv_2503_21078.not_isSubODEGenerator_printed_csFamily`,
  `Papers.arxiv_2503_21078.isDefiniteSubODE_csBase_iff`.
* Concrete `x' = exp(-x)` DAE vs `x' = exp x` implicit ODE & Taylor table:
  `Papers.arxiv_2503_21078.expNegSubODEDAE`, `Papers.arxiv_2503_21078.expNegSubODESig`,
  `Papers.arxiv_2503_21078.expNegSubODETraj`,
  `Papers.arxiv_2503_21078.not_exists_isTightOffsets_zero_expNegSubODESig`,
  `Papers.arxiv_2503_21078.isSAmenableAt_expNegSubODEDAE`,
  `Papers.arxiv_2503_21078.expPosSubODEDAE`,
  `Papers.arxiv_2503_21078.isImplicitODE_expPosSubODEDAE`,
  `Papers.arxiv_2503_21078.expNegSubODE_taylorCoeff_up_to_two`.

## Source correspondence

From `TaylorSeries.tex` (`arXiv:2503.21078v1`) and `cl_example2.tex`:

* `\label{ex:subodes}` and lines 798–823: `expSubODEFamily`, `rpowSubODEFamily`, `csSubODEFamily`,
  `isSubODEGenerator_expSubODEFamily`, `isSubODEGenerator_rpowSubODEFamily`,
  `isSubODEGenerator_csSubODEFamily`, `not_isSubODEGenerator_printed_csFamily`,
  `isDefiniteSubODE_exp_iff`, `isDefiniteSubODE_rpow_iff`, `isDefiniteSubODE_csBase_iff`,
  `isDefiniteSubODE_neg_sin_cos_iff`.
* `\label{ex:simple}`, `\label{eq:huvconcr2}`–`\label{eq:huvconcr4}`, lines 662–665, and
  `cl_example2.tex`: `hasDerivAt_log_sub_exp_neg`, `expNegSubODEDAE`, `expNegSubODESig`,
  `expNegSubODETraj`, `isCanonicalOffsets_expNegSubODESig`,
  `not_exists_isTightOffsets_zero_expNegSubODESig`, `isSAmenableAt_expNegSubODEDAE`,
  `isJetDAESolutionOn_expNegSubODETraj`, `expPosSubODEDAE`, `isImplicitODE_expPosSubODEDAE`,
  `expNegSubODE_taylorCoeff_up_to_two`.

## Formalization Notes

* `TaylorSeries.tex` line 817 (`arXiv:2503.21078v1`, Example 2.7(iii)): for
  `h(u, (v_1, v_2)) = (-v_2, v_1)`, the printed formula
  `[A \cos u + B \sin u, -A \sin u + B \cos u]^T` solves `v_1' = v_2, v_2' = -v_1` and evaluates at
  `(A, B) = (1, 0)` to `[\cos u, -\sin u]^T` rather than `\mathrm{cs}(u)`. Refuted in
  `not_isSubODEGenerator_printed_csFamily` and repaired to
  `[A \cos u - B \sin u, A \sin u + B \cos u]^T` in `csSubODEFamily`.
-/

@[expose] public section

open scoped Topology NNReal ContDiff

namespace Papers.arxiv_2503_21078

open NumericalAnalysis

section Helper
variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
private lemma contDiffAt_succ_of_eventually_hasDerivAt {n : ℕ} {f g : 𝕜 → E} {t₀ : 𝕜}
    (hf : ∀ᶠ t in 𝓝 t₀, HasDerivAt f (g t) t) (hg : ContDiffAt 𝕜 n g t₀) :
    ContDiffAt 𝕜 (n + 1 : ℕ) f t₀ := by
  rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by norm_cast, contDiffAt_succ_iff_hasFDerivAt]
  obtain ⟨U, hU, hUf⟩ := Filter.eventually_iff_exists_mem.mp hf
  exact ⟨fun t ↦ ContinuousLinearMap.smulRight (1 : 𝕜 →L[𝕜] 𝕜) (g t),
    ⟨U, hU, fun t ht ↦ (hUf t ht).hasFDerivAt⟩,
    (ContinuousLinearMap.smulRightL 𝕜 𝕜 E (1 : 𝕜 →L[𝕜] 𝕜)).contDiff.contDiffAt.comp t₀ hg⟩

end Helper

/-! ### Standard sub-ODE families: exponential, real power, and coupled `(cos, sin)` -/

section StandardSubODEs

/-- Vector field `h(u, v) = v` for the scalar exponential sub-ODE `v' = u' * v`. -/
def expSubODEField : ℝ → ℝ → ℝ := fun _ v ↦ v
theorem expSubODEField_def (u v : ℝ) : expSubODEField u v = v := rfl
@[simp, grind =] theorem expSubODEField_apply (u v : ℝ) : expSubODEField u v = v := rfl

/-- General 1-parameter solution family `γ_A(u) = A * exp u` of `dv/du = v`. -/
noncomputable def expSubODEFamily (A u : ℝ) : ℝ := A * Real.exp u
theorem expSubODEFamily_def (A u : ℝ) : expSubODEFamily A u = A * Real.exp u := rfl
@[simp, grind =] theorem expSubODEFamily_apply (A u : ℝ) :
    expSubODEFamily A u = A * Real.exp u := rfl
@[simp] theorem expSubODEFamily_one : expSubODEFamily 1 = Real.exp := by ext u; simp

/-- Every member `expSubODEFamily A` generates `expSubODEField` on `Set.univ`. -/
theorem isSubODEGenerator_expSubODEFamily (A : ℝ) :
    IsSubODEGenerator (expSubODEFamily A) expSubODEField Set.univ :=
  fun u _ ↦ (Real.hasDerivAt_exp u).const_mul A

/-- `Real.exp` generates `expSubODEField` on `Set.univ`. -/
theorem isSubODEGenerator_exp : IsSubODEGenerator Real.exp expSubODEField Set.univ := by
  simpa using isSubODEGenerator_expSubODEFamily 1

/-- Exact germ characterization of `IsDefiniteSubODE` for `expSubODEField` with built-in initial
value `expSubODEFamily A` when `u` is `C^1` at `t₀`. -/
theorem isDefiniteSubODE_expSubODEFamily_iff {A : ℝ} {u v : ℝ → ℝ} {t₀ : ℝ}
    (hu : ContDiffAt ℝ 1 u t₀) :
    IsDefiniteSubODE expSubODEField (expSubODEFamily A) u v t₀ ↔
      (v =ᶠ[𝓝 t₀] fun t ↦ A * Real.exp (u t)) := by
  have hγ : ∀ᶠ t in 𝓝 t₀,
      HasDerivAt (expSubODEFamily A) (expSubODEField (u t) (expSubODEFamily A (u t))) (u t) :=
    Filter.Eventually.of_forall fun t ↦ isSubODEGenerator_expSubODEFamily A (u t) (Set.mem_univ _)
  refine ⟨fun hv ↦ hv.eventuallyEq_comp_of_lipschitzWith (K := 1) hγ hu
    (Filter.Eventually.of_forall fun _ ↦ LipschitzWith.id), fun hv ↦ ?_⟩
  exact isDefiniteSubODE_of_eventuallyEq_comp hγ
    ((hu.eventually (by simp)).mono fun _ ht ↦ ht.differentiableAt one_ne_zero) hv

/-- Choosing `γ = Real.exp` (`A = 1`) in `IsDefiniteSubODE` uniquely selects `exp ∘ u` near `t₀`. -/
theorem isDefiniteSubODE_exp_iff {u v : ℝ → ℝ} {t₀ : ℝ} (hu : ContDiffAt ℝ 1 u t₀) :
    IsDefiniteSubODE expSubODEField Real.exp u v t₀ ↔
      (v =ᶠ[𝓝 t₀] fun t ↦ Real.exp (u t)) := by
  simpa using isDefiniteSubODE_expSubODEFamily_iff (A := 1) hu

/-- Vector field `h(u, v) = c * v / u` for the real-power sub-ODE `v' = u' * (c * v / u)`. -/
noncomputable def rpowSubODEField (c u v : ℝ) : ℝ := c * v / u
theorem rpowSubODEField_def (c u v : ℝ) : rpowSubODEField c u v = c * v / u := rfl
@[simp, grind =] theorem rpowSubODEField_apply (c u v : ℝ) :
    rpowSubODEField c u v = c * v / u := rfl

/-- General 1-parameter solution family `γ_{c, A}(u) = A * u ^ c` of `dv/du = c * v / u` on
`Set.Ioi 0`. -/
noncomputable def rpowSubODEFamily (c A u : ℝ) : ℝ := A * u ^ c
theorem rpowSubODEFamily_def (c A u : ℝ) : rpowSubODEFamily c A u = A * u ^ c := rfl
@[simp, grind =] theorem rpowSubODEFamily_apply (c A u : ℝ) :
    rpowSubODEFamily c A u = A * u ^ c := rfl
@[simp] theorem rpowSubODEFamily_one (c : ℝ) : rpowSubODEFamily c 1 = fun u ↦ u ^ c := by
  ext u; simp

/-- Every member `rpowSubODEFamily c A` generates `rpowSubODEField c` on `Set.Ioi 0`. -/
theorem isSubODEGenerator_rpowSubODEFamily (c A : ℝ) :
    IsSubODEGenerator (rpowSubODEFamily c A) (rpowSubODEField c) (Set.Ioi 0) := by
  intro u hu
  have hne : u ≠ 0 := (Set.mem_Ioi.mp hu).ne'
  refine ((Real.hasDerivAt_rpow_const (p := c) (Or.inl hne)).const_mul A).congr_deriv ?_
  rw [rpowSubODEField_apply, rpowSubODEFamily_apply, Real.rpow_sub_one hne c]; ring

/-- `u ↦ u ^ c` generates `rpowSubODEField c` on `Set.Ioi 0`. -/
theorem isSubODEGenerator_rpow (c : ℝ) :
    IsSubODEGenerator (fun u : ℝ ↦ u ^ c) (rpowSubODEField c) (Set.Ioi 0) := by
  simpa using isSubODEGenerator_rpowSubODEFamily c 1

/-- Exact germ characterization of `IsDefiniteSubODE` for `rpowSubODEField c` with built-in initial
value `rpowSubODEFamily c A` when `u` is `C^1` at `t₀` and `0 < u t₀`. -/
theorem isDefiniteSubODE_rpowSubODEFamily_iff {c A : ℝ} {u v : ℝ → ℝ} {t₀ : ℝ}
    (hu : ContDiffAt ℝ 1 u t₀) (hu₀ : 0 < u t₀) :
    IsDefiniteSubODE (rpowSubODEField c) (rpowSubODEFamily c A) u v t₀ ↔
      (v =ᶠ[𝓝 t₀] fun t ↦ A * u t ^ c) := by
  have hu_half : ∀ᶠ t in 𝓝 t₀, u t₀ / 2 < u t :=
    hu.continuousAt.eventually (lt_mem_nhds (half_lt_self hu₀))
  have hγ : ∀ᶠ t in 𝓝 t₀, HasDerivAt (rpowSubODEFamily c A)
      (rpowSubODEField c (u t) (rpowSubODEFamily c A (u t))) (u t) :=
    hu_half.mono fun t ht ↦
      isSubODEGenerator_rpowSubODEFamily c A (u t) (lt_trans (half_pos hu₀) ht)
  refine ⟨fun hv ↦ ?_, fun hv ↦ isDefiniteSubODE_of_eventuallyEq_comp hγ
    ((hu.eventually (by simp)).mono fun _ ht ↦ ht.differentiableAt one_ne_zero) hv⟩
  let K : ℝ≥0 := ‖c / (u t₀ / 2)‖₊
  refine hv.eventuallyEq_comp_of_lipschitzWith (K := K) hγ hu (hu_half.mono fun t ht ↦ ?_)
  have hpos_half : 0 < u t₀ / 2 := half_pos hu₀
  have hpos_t : 0 < u t := lt_trans hpos_half ht
  have hle : |c / u t| ≤ (K : ℝ) := by
    change |c / u t| ≤ |c / (u t₀ / 2)|
    rw [abs_div, abs_div, abs_of_pos hpos_t, abs_of_pos hpos_half]
    exact div_le_div_of_nonneg_left (abs_nonneg c) hpos_half ht.le
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  change |c * x / u t - c * y / u t| ≤ (K : ℝ) * |x - y|
  rw [show c * x / u t - c * y / u t = (c / u t) * (x - y) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

/-- Choosing `γ(u) = u ^ c` (`A = 1`) when `0 < u t₀` uniquely selects `t ↦ u t ^ c` near `t₀`. -/
theorem isDefiniteSubODE_rpow_iff {c : ℝ} {u v : ℝ → ℝ} {t₀ : ℝ}
    (hu : ContDiffAt ℝ 1 u t₀) (hu₀ : 0 < u t₀) :
    IsDefiniteSubODE (rpowSubODEField c) (fun w ↦ w ^ c) u v t₀ ↔
      (v =ᶠ[𝓝 t₀] fun t ↦ u t ^ c) := by
  simpa using isDefiniteSubODE_rpowSubODEFamily_iff (c := c) (A := 1) hu hu₀

/-- Coupled 2-component vector field `h(u, (v₀, v₁)) = (-v₁, v₀)` for `(cos, sin)`. -/
def csSubODEField (_ : ℝ) (v : Fin 2 → ℝ) : Fin 2 → ℝ := ![-v 1, v 0]
theorem csSubODEField_def (u : ℝ) (v : Fin 2 → ℝ) : csSubODEField u v = ![-v 1, v 0] := rfl
@[simp, grind =] theorem csSubODEField_apply_zero (u : ℝ) (v : Fin 2 → ℝ) :
    csSubODEField u v 0 = -v 1 := rfl
@[simp, grind =] theorem csSubODEField_apply_one (u : ℝ) (v : Fin 2 → ℝ) :
    csSubODEField u v 1 = v 0 := rfl

/-- General 2-parameter solution family
`γ_{A, B}(u) = ![A * cos u - B * sin u, A * sin u + B * cos u]` of `dv/du = csSubODEField u v`. -/
noncomputable def csSubODEFamily (A B u : ℝ) : Fin 2 → ℝ :=
  ![A * Real.cos u - B * Real.sin u, A * Real.sin u + B * Real.cos u]
theorem csSubODEFamily_def (A B u : ℝ) : csSubODEFamily A B u =
    ![A * Real.cos u - B * Real.sin u, A * Real.sin u + B * Real.cos u] := rfl
@[simp, grind =] theorem csSubODEFamily_apply_zero (A B u : ℝ) :
    csSubODEFamily A B u 0 = A * Real.cos u - B * Real.sin u := rfl
@[simp, grind =] theorem csSubODEFamily_apply_one (A B u : ℝ) :
    csSubODEFamily A B u 1 = A * Real.sin u + B * Real.cos u := rfl

/-- Standard `(cos, sin)` base function `cs(u) = ![cos u, sin u]`. -/
noncomputable def csBase (u : ℝ) : Fin 2 → ℝ := ![Real.cos u, Real.sin u]
theorem csBase_def (u : ℝ) : csBase u = ![Real.cos u, Real.sin u] := rfl
@[simp, grind =] theorem csBase_apply_zero (u : ℝ) : csBase u 0 = Real.cos u := rfl
@[simp, grind =] theorem csBase_apply_one (u : ℝ) : csBase u 1 = Real.sin u := rfl

/-- Parameters `(A, B) = (1, 0)` recover `csBase = ![cos, sin]`. -/
@[simp] theorem csSubODEFamily_one_zero : csSubODEFamily 1 0 = csBase := by
  ext u i; fin_cases i <;> simp

/-- Parameters `(A, B) = (0, 1)` recover `u ↦ ![-sin u, cos u]` using the exact same field. -/
@[simp] theorem csSubODEFamily_zero_one (u : ℝ) :
    csSubODEFamily 0 1 u = ![-Real.sin u, Real.cos u] := by ext i; fin_cases i <;> simp

/-- Every 2-parameter member `csSubODEFamily A B` generates `csSubODEField` on `Set.univ`. -/
theorem isSubODEGenerator_csSubODEFamily (A B : ℝ) :
    IsSubODEGenerator (csSubODEFamily A B) csSubODEField Set.univ := by
  intro u _; refine hasDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
  · exact (((Real.hasDerivAt_cos u).const_mul A).sub
      ((Real.hasDerivAt_sin u).const_mul B)).congr_deriv (by simp; ring)
  · exact (((Real.hasDerivAt_sin u).const_mul A).add
      ((Real.hasDerivAt_cos u).const_mul B)).congr_deriv (by simp; ring)

/-- `csBase` (`u ↦ ![cos u, sin u]`) generates `csSubODEField` on `Set.univ`. -/
theorem isSubODEGenerator_csBase : IsSubODEGenerator csBase csSubODEField Set.univ := by
  simpa using isSubODEGenerator_csSubODEFamily 1 0

/-- **Sign-erratum witness for `[A cos u + B sin u, -A sin u + B cos u]`.** For any `(A, B)` with
`A ≠ 0 ∨ B ≠ 0`, the sign-flipped family printed in the source fails `IsSubODEGenerator` for
`csSubODEField` on `Set.univ`. -/
theorem not_isSubODEGenerator_printed_csFamily {A B : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0) :
    ¬ IsSubODEGenerator
      (fun u ↦ ![A * Real.cos u + B * Real.sin u, -A * Real.sin u + B * Real.cos u])
      csSubODEField Set.univ := by
  intro hgen; rcases hAB with hA | hB
  · have h1 := (hasDerivAt_pi.mp (hgen 0 (Set.mem_univ 0)) 1).unique
      ((((Real.hasDerivAt_sin 0).const_mul (-A)).add ((Real.hasDerivAt_cos 0).const_mul B)))
    simp only [csSubODEField_apply_one, Matrix.cons_val_zero, Real.cos_zero, Real.sin_zero,
      mul_one, mul_zero, add_zero, zero_add] at h1; exact hA (by linarith)
  · have h0 := (hasDerivAt_pi.mp (hgen 0 (Set.mem_univ 0)) 0).unique
      ((((Real.hasDerivAt_cos 0).const_mul A).add ((Real.hasDerivAt_sin 0).const_mul B)))
    simp only [csSubODEField_apply_zero, Matrix.cons_val_one, Matrix.cons_val_zero, Real.cos_zero,
      Real.sin_zero, mul_one, mul_zero, zero_add, neg_zero] at h0; exact hB (by linarith)

private lemma lipschitzWith_csSubODEField (w : ℝ) : LipschitzWith 1 (csSubODEField w) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg (x - y))).mpr fun i ↦ ?_
  fin_cases i
  · change |-x 1 - -y 1| ≤ ‖x - y‖
    rw [show -x 1 - -y 1 = -((x - y) 1) by simp [Pi.sub_apply]; ring, abs_neg]
    exact norm_le_pi_norm (x - y) 1
  · simpa using norm_le_pi_norm (x - y) 0

/-- Exact germ characterization of `IsDefiniteSubODE` for `csSubODEField` with built-in initial
value `csSubODEFamily A B` when `u` is `C^1` at `t₀`. -/
theorem isDefiniteSubODE_csSubODEFamily_iff {A B : ℝ} {u : ℝ → ℝ} {v : ℝ → Fin 2 → ℝ} {t₀ : ℝ}
    (hu : ContDiffAt ℝ 1 u t₀) :
    IsDefiniteSubODE csSubODEField (csSubODEFamily A B) u v t₀ ↔
      (v =ᶠ[𝓝 t₀] fun t ↦ csSubODEFamily A B (u t)) := by
  have hγ : ∀ᶠ t in 𝓝 t₀,
      HasDerivAt (csSubODEFamily A B) (csSubODEField (u t) (csSubODEFamily A B (u t))) (u t) :=
    Filter.Eventually.of_forall fun t ↦ isSubODEGenerator_csSubODEFamily A B (u t) (Set.mem_univ _)
  refine ⟨fun hv ↦ hv.eventuallyEq_comp_of_lipschitzWith (K := 1) hγ hu
    (Filter.Eventually.of_forall fun t ↦ lipschitzWith_csSubODEField (u t)), fun hv ↦ ?_⟩
  exact isDefiniteSubODE_of_eventuallyEq_comp hγ
    ((hu.eventually (by simp)).mono fun _ ht ↦ ht.differentiableAt one_ne_zero) hv

/-- Choosing `γ = csBase` (`(A, B) = (1, 0)`) uniquely selects `t ↦ ![cos (u t), sin (u t)]`. -/
theorem isDefiniteSubODE_csBase_iff {u : ℝ → ℝ} {v : ℝ → Fin 2 → ℝ} {t₀ : ℝ}
    (hu : ContDiffAt ℝ 1 u t₀) :
    IsDefiniteSubODE csSubODEField csBase u v t₀ ↔
      (v =ᶠ[𝓝 t₀] fun t ↦ ![Real.cos (u t), Real.sin (u t)]) := by
  simpa [csBase_def] using isDefiniteSubODE_csSubODEFamily_iff (A := 1) (B := 0) hu

/-- Choosing `γ(w) = ![-sin w, cos w]` (`(A, B) = (0, 1)`) with the exact same `csSubODEField`
uniquely selects `t ↦ ![-sin (u t), cos (u t)]`. -/
theorem isDefiniteSubODE_neg_sin_cos_iff {u : ℝ → ℝ} {v : ℝ → Fin 2 → ℝ} {t₀ : ℝ}
    (hu : ContDiffAt ℝ 1 u t₀) :
    IsDefiniteSubODE csSubODEField (fun w ↦ ![-Real.sin w, Real.cos w]) u v t₀ ↔
      (v =ᶠ[𝓝 t₀] fun t ↦ ![-Real.sin (u t), Real.cos (u t)]) := by
  have hfam : (fun w ↦ ![-Real.sin w, Real.cos w]) = csSubODEFamily 0 1 :=
    funext fun w ↦ (csSubODEFamily_zero_one w).symm
  rw [hfam, isDefiniteSubODE_csSubODEFamily_iff hu]; simp_rw [csSubODEFamily_zero_one]

end StandardSubODEs

/-! ### Sub-ODE DAE vs implicit ODE (`x' = exp(-x)` vs `x' = exp x`) and Taylor table -/

section ConcreteDAEExample

/-- For any constant `C : ℝ`, `t ↦ Real.log (t - C)` solves `x' = exp(-x)` on `Set.Ioi C`. -/
theorem hasDerivAt_log_sub_exp_neg (C : ℝ) {t : ℝ} (ht : t ∈ Set.Ioi C) :
    HasDerivAt (fun s ↦ Real.log (s - C)) (Real.exp (-Real.log (t - C))) t := by
  have hpos : 0 < t - C := sub_pos.mpr ht
  refine (((hasDerivAt_id' t).sub_const C).log hpos.ne').congr_deriv ?_
  rw [Real.exp_neg, Real.exp_log hpos, one_div]

/-- The 3-variable jet DAE produced by applying the exponential sub-ODE to `x' = exp(-x)` with
variables `(x, u, xHat)` indexed by `0, 1, 2 : Fin 3`:
`x' - xHat = 0`, `u + x = 0`, and `xHat' - xHat * u' = 0`. -/
def expNegSubODEDAE : Fin 3 → ℝ → (Fin 3 → ℕ → ℝ) → ℝ
  | 0, _, X => X 0 1 - X 2 0
  | 1, _, X => X 1 0 + X 0 0
  | 2, _, X => X 2 1 - X 2 0 * X 1 1
theorem expNegSubODEDAE_def (i : Fin 3) (t : ℝ) (X : Fin 3 → ℕ → ℝ) :
    expNegSubODEDAE i t X = match i with
      | 0 => X 0 1 - X 2 0 | 1 => X 1 0 + X 0 0 | 2 => X 2 1 - X 2 0 * X 1 1 := by
  fin_cases i <;> rfl
@[simp, grind =] theorem expNegSubODEDAE_zero (t : ℝ) (X : Fin 3 → ℕ → ℝ) :
    expNegSubODEDAE 0 t X = X 0 1 - X 2 0 := rfl
@[simp, grind =] theorem expNegSubODEDAE_one (t : ℝ) (X : Fin 3 → ℕ → ℝ) :
    expNegSubODEDAE 1 t X = X 1 0 + X 0 0 := rfl
@[simp, grind =] theorem expNegSubODEDAE_two (t : ℝ) (X : Fin 3 → ℕ → ℝ) :
    expNegSubODEDAE 2 t X = X 2 1 - X 2 0 * X 1 1 := rfl

/-- Signature matrix of `expNegSubODEDAE`: rows `[1, ⊥, 0]`, `[0, 0, ⊥]`, `[⊥, 1, 1]`. -/
def expNegSubODESig : Matrix (Fin 3) (Fin 3) (WithBot ℤ) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => ⊥ | 0, 2 => 0
    | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => ⊥
    | 2, 0 => ⊥ | 2, 1 => 1 | 2, 2 => 1
theorem expNegSubODESig_def : expNegSubODESig = Matrix.of fun (i j : Fin 3) ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => ⊥ | 0, 2 => 0
    | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => ⊥
    | 2, 0 => ⊥ | 2, 1 => 1 | 2, 2 => 1 := rfl
@[simp, grind =] theorem expNegSubODESig_apply (i j : Fin 3) : expNegSubODESig i j = match i, j with
    | 0, 0 => 1 | 0, 1 => ⊥ | 0, 2 => 0
    | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => ⊥
    | 2, 0 => ⊥ | 2, 1 => 1 | 2, 2 => 1 := rfl

/-- Exact trajectory `(log(t - C), -log(t - C), (t - C)⁻¹)` of `expNegSubODEDAE` on `Set.Ioi C`. -/
noncomputable def expNegSubODETraj (C t : ℝ) : Fin 3 → ℝ :=
  ![Real.log (t - C), -Real.log (t - C), (t - C)⁻¹]
theorem expNegSubODETraj_def (C t : ℝ) :
    expNegSubODETraj C t = ![Real.log (t - C), -Real.log (t - C), (t - C)⁻¹] := rfl
@[simp, grind =] theorem expNegSubODETraj_zero (C t : ℝ) :
    expNegSubODETraj C t 0 = Real.log (t - C) := rfl
@[simp, grind =] theorem expNegSubODETraj_one (C t : ℝ) :
    expNegSubODETraj C t 1 = -Real.log (t - C) := rfl
@[simp, grind =] theorem expNegSubODETraj_two (C t : ℝ) :
    expNegSubODETraj C t 2 = (t - C)⁻¹ := rfl

/-- `expNegSubODEDAE` satisfies `HasSignatureBound` with respect to `expNegSubODESig`. -/
theorem hasSignatureBound_expNegSubODEDAE :
    HasSignatureBound expNegSubODEDAE expNegSubODESig := by
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp, fun i j d hlt _ X w ↦ ?_⟩
  rcases d with _ | _ | d <;> fin_cases i <;> fin_cases j <;>
    first | exact absurd hlt (by decide) | simp

/-- `expNegSubODESig` has diagonal HVT `Equiv.refl (Fin 3)`, structural value `2`, canonical offsets
`c = ![0, 1, 0]` and `d = ![1, 1, 1]`, and structural index `1`. -/
theorem isCanonicalOffsets_expNegSubODESig :
    IsHighestValTransversal expNegSubODESig (Equiv.refl (Fin 3)) ∧
      sigVal expNegSubODESig = 2 ∧
      IsCanonicalOffsets expNegSubODESig ![0, 1, 0] ![1, 1, 1] ∧
      structuralIndex (![0, 1, 0] : Fin 3 → ℤ) = 1 := by
  let c₀ : Fin 3 → ℤ := ![0, 1, 0]
  let d₀ : Fin 3 → ℤ := ![1, 1, 1]
  have hfeas : IsFeasibleOffsets expNegSubODESig c₀ d₀ :=
    ⟨fun i ↦ by fin_cases i <;> simp [c₀],
      fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [c₀, d₀]⟩
  obtain ⟨hhvt, htight⟩ := isHighestValTransversal_and_isTightOffsets_of_forall_eq hfeas
    (σ := Equiv.refl (Fin 3)) fun i ↦ by fin_cases i <;> simp [c₀, d₀]
  have hsig : sigVal expNegSubODESig = 2 := by rw [htight.2]; simp [c₀, d₀, Fin.sum_univ_three]
  have hcan : IsCanonicalOffsets expNegSubODESig c₀ d₀ := by
    refine ⟨htight, fun c' d' ht' ↦ ?_⟩
    have heq := (isTightOffsets_and_isHighestValTransversal_iff ht'.1 hhvt).mp ht'
    have h00 : d' 0 - c' 0 = 1 := by simpa using heq 0
    have h11 : d' 1 - c' 1 = 0 := by simpa using heq 1
    have h22 : d' 2 - c' 2 = 1 := by simpa using heq 2
    have h21 : 1 ≤ d' 1 - c' 2 := by simpa using ht'.1.entry_le 2 1
    have hc0 : 0 ≤ c' 0 := ht'.1.nonneg_c 0
    have hc2 : 0 ≤ c' 2 := ht'.1.nonneg_c 2
    exact ⟨fun i ↦ by fin_cases i <;> simp [c₀] <;> omega,
      fun j ↦ by fin_cases j <;> simp [d₀] <;> omega⟩
  exact ⟨hhvt, hsig, hcan, by rw [structuralIndex_def]; decide⟩

/-- `expNegSubODESig` admits no tight offsets with `c = 0`: the algebraic equation `u = -x`
must be differentiated (`1 ≤ c 1`), proving `expNegSubODEDAE` is genuinely an index-1 DAE rather
than an implicit ODE. -/
theorem not_exists_isTightOffsets_zero_expNegSubODESig :
    ¬ ∃ d : Fin 3 → ℤ, IsTightOffsets expNegSubODESig 0 d := by
  rintro ⟨d, ht⟩
  have hle := (isCanonicalOffsets_expNegSubODESig.2.2.1.2 0 d ht).1 1; simp at hle

/-- The system Jacobian of `expNegSubODEDAE` at canonical offsets `c = ![0, 1, 0]`, `d = ![1, 1, 1]`
is unit lower-triangular and has determinant identically `1` at every jet point `(t, X)`. -/
theorem det_systemJacobian_expNegSubODEDAE (t : ℝ) (X : Fin 3 → ℕ → ℝ) :
    (systemJacobian expNegSubODEDAE ![0, 1, 0] ![1, 1, 1] t X).det = 1 := by
  rw [Matrix.det_fin_three]
  have hp := fun i j d ↦ partialJet_def (expNegSubODEDAE i) j d t X
  simp [systemJacobian_apply, hp, expNegSubODEDAE]

/-- `expNegSubODEDAE` is structurally amenable at every point `(t, X)` with canonical offsets
`c = ![0, 1, 0]` and `d = ![1, 1, 1]`. -/
theorem isSAmenableAt_expNegSubODEDAE (t : ℝ) (X : Fin 3 → ℕ → ℝ) :
    IsSAmenableWith expNegSubODEDAE expNegSubODESig ![0, 1, 0] ![1, 1, 1] t X ∧
      IsSAmenableAt expNegSubODEDAE expNegSubODESig t X := by
  have ham : IsSAmenableWith expNegSubODEDAE expNegSubODESig ![0, 1, 0] ![1, 1, 1] t X :=
    ⟨hasSignatureBound_expNegSubODEDAE, isCanonicalOffsets_expNegSubODESig.2.2.1.1,
      by rw [det_systemJacobian_expNegSubODEDAE]; exact one_ne_zero⟩
  exact ⟨ham, ⟨![0, 1, 0], ![1, 1, 1], ham⟩⟩

/-- For every `C : ℝ`, `expNegSubODETraj C` solves `expNegSubODEDAE` on `Set.Ioi C`. -/
theorem isJetDAESolutionOn_expNegSubODETraj (C : ℝ) :
    IsJetDAESolutionOn expNegSubODEDAE (expNegSubODETraj C) (Set.Ioi C) := by
  intro t ht i
  have hne : t - C ≠ 0 := (sub_pos.mpr ht).ne'
  have hd_log : HasDerivAt (fun s ↦ Real.log (s - C)) (t - C)⁻¹ t := by
    simpa only [one_div] using ((hasDerivAt_id' t).sub_const C).log hne
  have hd_nlog : HasDerivAt (fun s ↦ -Real.log (s - C)) (-(t - C)⁻¹) t := hd_log.neg
  have hd_inv : HasDerivAt (fun s ↦ (s - C)⁻¹) (-1 / (t - C) ^ 2) t := by
    simpa using ((hasDerivAt_id' t).sub_const C).fun_inv hne
  fin_cases i
  · simp [expNegSubODEDAE, jetProlong_succ, jetProlong_zero, expNegSubODETraj, hd_log.deriv]
  · simp [expNegSubODEDAE, jetProlong_zero, expNegSubODETraj]
  · simp only [Fin.reduceFinMk, expNegSubODEDAE_two, jetProlong_succ, jetProlong_zero,
      expNegSubODETraj_two, expNegSubODETraj_one, hd_inv.deriv, hd_nlog.deriv]
    field_simp; ring

/-- The 2-variable jet system for `x' = exp x` (`x' - xHat = 0`, `xHat' - xHat * x' = 0`), needing
no intermediate algebraic variable `u`. -/
def expPosSubODEDAE : Fin 2 → ℝ → (Fin 2 → ℕ → ℝ) → ℝ
  | 0, _, X => X 0 1 - X 1 0
  | 1, _, X => X 1 1 - X 1 0 * X 0 1
theorem expPosSubODEDAE_def (i : Fin 2) (t : ℝ) (X : Fin 2 → ℕ → ℝ) :
    expPosSubODEDAE i t X = if i = 0 then X 0 1 - X 1 0 else X 1 1 - X 1 0 * X 0 1 := by
  fin_cases i <;> rfl
@[simp, grind =] theorem expPosSubODEDAE_zero (t : ℝ) (X : Fin 2 → ℕ → ℝ) :
    expPosSubODEDAE 0 t X = X 0 1 - X 1 0 := rfl
@[simp, grind =] theorem expPosSubODEDAE_one (t : ℝ) (X : Fin 2 → ℕ → ℝ) :
    expPosSubODEDAE 1 t X = X 1 1 - X 1 0 * X 0 1 := rfl

/-- Signature matrix of `expPosSubODEDAE`: rows `[1, 0]` and `[1, 1]`. -/
def expPosSubODESig : Matrix (Fin 2) (Fin 2) (WithBot ℤ) :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 0 else 1
theorem expPosSubODESig_def :
    expPosSubODESig = Matrix.of fun (i j : Fin 2) ↦ if i = 0 ∧ j = 1 then 0 else 1 := rfl
@[simp, grind =] theorem expPosSubODESig_apply (i j : Fin 2) :
    expPosSubODESig i j = if i = 0 ∧ j = 1 then 0 else 1 := rfl

/-- Contrast with `x' = exp(-x)`: for `x' = exp x`, `expPosSubODEDAE` has canonical offsets
`c = 0`, `d = ![1, 1]`, structural index `0` (zero equation differentiations — an implicit ODE),
unit determinant `(systemJacobian expPosSubODEDAE 0 ![1, 1] t X).det = 1`, and global structural
amenability. -/
theorem isImplicitODE_expPosSubODEDAE (t : ℝ) (X : Fin 2 → ℕ → ℝ) :
    HasSignatureBound expPosSubODEDAE expPosSubODESig ∧
      IsCanonicalOffsets expPosSubODESig 0 ![1, 1] ∧
      structuralIndex (0 : Fin 2 → ℤ) = 0 ∧
      (systemJacobian expPosSubODEDAE 0 ![1, 1] t X).det = 1 ∧
      IsSAmenableAt expPosSubODEDAE expPosSubODESig t X := by
  have hsig : HasSignatureBound expPosSubODEDAE expPosSubODESig := by
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp, fun i j d hlt _ Y w ↦ ?_⟩
    rcases d with _ | _ | d <;> fin_cases i <;> fin_cases j <;>
      first | exact absurd hlt (by decide) | simp
  have hfeas : IsFeasibleOffsets expPosSubODESig 0 ![1, 1] :=
    ⟨fun _ ↦ le_rfl, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩
  obtain ⟨hhvt, htight⟩ := isHighestValTransversal_and_isTightOffsets_of_forall_eq hfeas
    (σ := Equiv.refl (Fin 2)) fun i ↦ by fin_cases i <;> simp
  have hcan : IsCanonicalOffsets expPosSubODESig 0 ![1, 1] := by
    refine ⟨htight, fun c' d' ht' ↦ ⟨ht'.1.nonneg_c, ?_⟩⟩
    have heq := (isTightOffsets_and_isHighestValTransversal_iff ht'.1 hhvt).mp ht'
    have h00 : d' 0 - c' 0 = 1 := by simpa using heq 0
    have h11 : d' 1 - c' 1 = 1 := by simpa using heq 1
    have hc0 : 0 ≤ c' 0 := ht'.1.nonneg_c 0
    have hc1 : 0 ≤ c' 1 := ht'.1.nonneg_c 1
    exact fun j ↦ by fin_cases j <;> simp <;> omega
  have hdet : (systemJacobian expPosSubODEDAE 0 ![1, 1] t X).det = 1 := by
    rw [Matrix.det_fin_two]
    have hp := fun i j d ↦ partialJet_def (expPosSubODEDAE i) j d t X
    simp [systemJacobian_apply, hp, expPosSubODEDAE]
  exact ⟨hsig, hcan, structuralIndex_zero, hdet, ⟨0, ![1, 1], hsig, htight, hdet ▸ one_ne_zero⟩⟩

/-- **Explicit `k = 0, 1, 2` Taylor coefficient recurrences for `x' = exp(-x)`.** Whenever
`x, u, xHat : ℝ → ℝ` satisfy `x' = xHat`, `u = -x`, and `xHat = expSubODEField ⊙_{exp} u` near `t₀`,
their normalized Taylor coefficients at `t₀` automatically satisfy all stage `k = 0, 1, 2`
assignments without any extra smoothness hypotheses. -/
theorem expNegSubODE_taylorCoeff_up_to_two {x u xHat : ℝ → ℝ} {t₀ : ℝ}
    (hx : ∀ᶠ t in 𝓝 t₀, HasDerivAt x (xHat t) t) (hu : u =ᶠ[𝓝 t₀] -x)
    (hxh : IsDefiniteSubODE expSubODEField Real.exp u xHat t₀) :
    taylorCoeff 0 u t₀ = -taylorCoeff 0 x t₀ ∧
      taylorCoeff 0 xHat t₀ = Real.exp (taylorCoeff 0 u t₀) ∧
      taylorCoeff 1 x t₀ = taylorCoeff 0 xHat t₀ ∧
      taylorCoeff 1 u t₀ = -taylorCoeff 1 x t₀ ∧
      taylorCoeff 1 xHat t₀ = taylorCoeff 0 xHat t₀ * taylorCoeff 1 u t₀ ∧
      taylorCoeff 2 x t₀ = taylorCoeff 1 xHat t₀ / 2 ∧
      taylorCoeff 2 u t₀ = -taylorCoeff 2 x t₀ ∧
      taylorCoeff 2 xHat t₀ =
        (taylorCoeff 1 xHat t₀ * taylorCoeff 1 u t₀ +
          2 * taylorCoeff 0 xHat t₀ * taylorCoeff 2 u t₀) / 2 := by
  obtain ⟨V, hV, hVd⟩ := Filter.eventually_iff_exists_mem.mp hxh.1
  obtain ⟨W, hWV, hWopen, ht₀W⟩ := mem_nhds_iff.mp hV
  have hxh_c0 : ContDiffAt ℝ (0 : ℕ) xHat t₀ := contDiffAt_zero.mpr ⟨W, hWopen.mem_nhds ht₀W,
    fun s hs ↦ (hVd s (hWV hs)).continuousAt.continuousWithinAt⟩
  have hx_c1 : ContDiffAt ℝ (0 + 1 : ℕ) x t₀ := contDiffAt_succ_of_eventually_hasDerivAt hx hxh_c0
  have hu_c1 : ContDiffAt ℝ (0 + 1 : ℕ) u t₀ := (hx_c1.neg).congr_of_eventuallyEq hu
  have hu_c1' : ContDiffAt ℝ 1 u t₀ := by simpa using hu_c1
  have hxh_eq : xHat =ᶠ[𝓝 t₀] fun s ↦ Real.exp (u s) := (isDefiniteSubODE_exp_iff hu_c1').mp hxh
  have hxh_c1 : ContDiffAt ℝ (1 : ℕ) xHat t₀ := (hu_c1.exp).congr_of_eventuallyEq hxh_eq
  have hx_c2 : ContDiffAt ℝ (1 + 1 : ℕ) x t₀ := contDiffAt_succ_of_eventually_hasDerivAt hx hxh_c1
  have hu_c2 : ContDiffAt ℝ (1 + 1 : ℕ) u t₀ := (hx_c2.neg).congr_of_eventuallyEq hu
  have hdx : deriv x =ᶠ[𝓝 t₀] xHat := hx.mono fun _ ht ↦ ht.deriv
  have hu_neg : ∀ k, taylorCoeff k u t₀ = -taylorCoeff k x t₀ := fun k ↦ by
    rw [taylorCoeff_congr_nhds hu, taylorCoeff_neg]
  have hx1 : taylorCoeff 1 x t₀ = taylorCoeff 0 xHat t₀ := by
    rw [taylorCoeff_succ_eq_inv_mul_deriv 0, taylorCoeff_congr_nhds hdx]; simp
  have hx2 : taylorCoeff 2 x t₀ = taylorCoeff 1 xHat t₀ / 2 := by
    rw [taylorCoeff_succ_eq_inv_mul_deriv 1, taylorCoeff_congr_nhds hdx]; norm_num; ring
  have hxh1 : taylorCoeff 1 xHat t₀ = taylorCoeff 0 xHat t₀ * taylorCoeff 1 u t₀ := by
    rw [taylorCoeff_congr_nhds hxh_eq, taylorCoeff_exp_comp_succ (k := 0) hu_c1',
      taylorDdotStep_zero, ← taylorCoeff_congr_nhds hxh_eq, smul_eq_mul, mul_comm]
  have hxh2 : taylorCoeff 2 xHat t₀ = (taylorCoeff 1 xHat t₀ * taylorCoeff 1 u t₀ +
        2 * taylorCoeff 0 xHat t₀ * taylorCoeff 2 u t₀) / 2 := by
    have hu2' : ContDiffAt ℝ (1 + 1) u t₀ := by
      simpa only [Nat.cast_add, Nat.cast_one] using hu_c2
    rw [taylorCoeff_congr_nhds hxh_eq, taylorCoeff_exp_comp_succ (k := 1) hu2',
      taylorDdotStep_field, Finset.sum_range_succ, Finset.sum_range_one]
    simp_rw [← taylorCoeff_congr_nhds hxh_eq]
    simp only [Nat.cast_zero, zero_add, one_mul, Nat.sub_zero, Nat.cast_one, Nat.sub_self]; ring
  exact ⟨hu_neg 0, hxh.taylorCoeff_zero_eq, hx1, hu_neg 1, hxh1, hx2, hu_neg 2, hxh2⟩

/-- Non-vacuity and non-tautology witnesses on nontrivial carriers (`ℝ` and `Fin 2 → ℝ`) for
`IsSubODEGenerator`, `IsIndefiniteSubODE`, `IsDefiniteSubODE`, and the index-1 vs index-0 separation
between `expNegSubODEDAE` and `expPosSubODEDAE`. -/
theorem exists_subODE_witnesses :
    (∃ g : ℝ → Fin 2 → ℝ, IsSubODEGenerator g csSubODEField Set.univ) ∧
      (∃ g : ℝ → Fin 2 → ℝ, ¬ IsSubODEGenerator g csSubODEField Set.univ) ∧
      (∃ v : ℝ → ℝ, IsIndefiniteSubODE expSubODEField id v 0 ∧
        ¬ IsDefiniteSubODE expSubODEField Real.exp id v 0) ∧
      (∃ v : ℝ → ℝ, ¬ IsIndefiniteSubODE expSubODEField id v 0) ∧
      (IsDefiniteSubODE expSubODEField Real.exp id Real.exp 0) ∧
      (structuralIndex (![0, 1, 0] : Fin 3 → ℤ) = 1 ∧
        ¬ ∃ d : Fin 3 → ℤ, IsTightOffsets expNegSubODESig 0 d) ∧
      (IsCanonicalOffsets expPosSubODESig 0 ![1, 1] ∧
        structuralIndex (0 : Fin 2 → ℤ) = 0) := by
  refine ⟨⟨csBase, isSubODEGenerator_csBase⟩, ⟨fun _ ↦ ![1, 0], fun h ↦ ?_⟩,
    ⟨fun t ↦ 2 * Real.exp t, ?_, fun hdef ↦ ?_⟩, ⟨fun _ ↦ 1, fun hind ↦ ?_⟩,
    (isDefiniteSubODE_exp_iff contDiffAt_id).mpr Filter.EventuallyEq.rfl,
    ⟨isCanonicalOffsets_expNegSubODESig.2.2.2, not_exists_isTightOffsets_zero_expNegSubODESig⟩,
    ⟨(isImplicitODE_expPosSubODEDAE 0 0).2.1, structuralIndex_zero⟩⟩
  · have h1 := (hasDerivAt_pi.mp (h 0 (Set.mem_univ 0)) 1).deriv
    rw [deriv_const] at h1; simp at h1
  · exact Filter.Eventually.of_forall fun t ↦ by
      simpa [expSubODEField, deriv_id''] using (Real.hasDerivAt_exp t).const_mul 2
  · have h0 := hdef.2; simp at h0
  · have h0 := hind.self_of_nhds.deriv; rw [deriv_const] at h0; simp [expSubODEField] at h0

end ConcreteDAEExample

end Papers.arxiv_2503_21078
