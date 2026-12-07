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
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Logic.Equiv.Option

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Subexpression Extraction Preserves Structural Amenability

Formalization of Section 3.2 of Nedialkov and Pryce, *Sub-ODEs Simplify
Taylor Series Algorithms for Ordinary Differential Equations* (`arXiv:2503.21078v1`), under
standard Lean axioms.

## Main declarations

* Subexpression extraction & solution equivalence: `Papers.arxiv_2503_21078.restrictJet`,
  `Papers.arxiv_2503_21078.extendTraj`, `Papers.arxiv_2503_21078.extractIntermDAE`,
  `Papers.arxiv_2503_21078.extractIntermSig`, `Papers.arxiv_2503_21078.extractSubexprDAE`,
  `Papers.arxiv_2503_21078.isJetDAESolutionOn_extractIntermDAE_iff`,
  `Papers.arxiv_2503_21078.isJetDAESolutionOn_extractSubexprDAE_iff`,
  `Papers.arxiv_2503_21078.extendTraj_isJetDAESolutionOn`,
  `Papers.arxiv_2503_21078.isJetDAESolutionNear_extractIntermDAE_iff`,
  `Papers.arxiv_2503_21078.isJetDAESolutionNear_extractSubexprDAE_iff`.
* Block structure & `S`-amenability preservation:
  `Papers.arxiv_2503_21078.sigVal_extractIntermSig`,
  `Papers.arxiv_2503_21078.isHighestValTransversal_extractIntermSig_iff`,
  `Papers.arxiv_2503_21078.det_systemJacobian_extractIntermDAE`,
  `Papers.arxiv_2503_21078.isSAmenableAt_extractIntermDAE_iff`,
  `Papers.arxiv_2503_21078.IsSubexprSigCompat`, `Papers.arxiv_2503_21078.extractTrialOffsets`,
  `Papers.arxiv_2503_21078.extractElimMatrix`,
  `Papers.arxiv_2503_21078.systemJacobian_extractIntermDAE_eq_mul`,
  `Papers.arxiv_2503_21078.isSAmenableWith_extractSubexprDAE_nonempty`,
  `Papers.arxiv_2503_21078.isSAmenableAt_extractSubexprDAE`,
  `Papers.arxiv_2503_21078.exists_unamenable_made_amenable_by_extraction`.

## Source correspondence

From `TaylorSeries.tex` (`arXiv:2503.21078v1`):

* `\label{ss:extract}`, `\label{eq:xtr4}` (lines 859–914,
  Lemma 3.1): `restrictJet`, `extendTraj`, `extractIntermDAE`, `extractIntermSig`,
  `extractSubexprDAE`, `isJetDAESolutionOn_extractIntermDAE_iff`,
  `isJetDAESolutionOn_extractSubexprDAE_iff`, `extendTraj_isJetDAESolutionOn`,
  `isJetDAESolutionNear_extractIntermDAE_iff`, `isJetDAESolutionNear_extractSubexprDAE_iff`,
  `sigVal_extractIntermSig`, `isHighestValTransversal_extractIntermSig_iff`,
  `det_systemJacobian_extractIntermDAE`, `isSAmenableAt_extractIntermDAE_iff`.
* `\label{th:extract}`, `\label{eq:xtr5}`–`\label{eq:xtr10}` (lines 921–1040, Theorem 3.2 and
  Remark 3.3): `IsSubexprSigCompat`, `extractTrialOffsets`, `extractElimMatrix`,
  `systemJacobian_extractIntermDAE_eq_mul`, `isSAmenableWith_extractSubexprDAE_nonempty`,
  `isSAmenableAt_extractSubexprDAE`, `exists_unamenable_made_amenable_by_extraction`.

## Formalization Notes

None (in `\label{eq:xtr5b}` at line 971, `\max_{r \in R} c_r` tacitly assumes `R` is nonempty;
when `R = \emptyset`, `extractSubexprDAE` coincides with `extractIntermDAE`, so Theorem 3.2 holds
unconditionally for all `R : Finset ι` via `isSAmenableAt_extractSubexprDAE`).
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2503_21078

open NumericalAnalysis

/-! ### Section 3.2: Subexpression extraction carriers and solution-set equivalence -/

section SubexprDefs

variable {𝕜 ι : Type*}

/-- Restrict an `Option ι`-indexed infinite jet `Y` to its original `ι` components `some j`. -/
def restrictJet (Y : Option ι → ℕ → 𝕜) : ι → ℕ → 𝕜 := fun j d ↦ Y (some j) d
theorem restrictJet_def (Y : Option ι → ℕ → 𝕜) : restrictJet Y = fun j d ↦ Y (some j) d := rfl
@[simp, grind =] theorem restrictJet_apply (Y : Option ι → ℕ → 𝕜) (j : ι) (d : ℕ) :
    restrictJet Y j d = Y (some j) d := rfl

@[simp] theorem restrictJet_updateJet_some [DecidableEq ι] (Y : Option ι → ℕ → 𝕜) (j : ι) (d : ℕ)
    (w : 𝕜) : restrictJet (updateJet Y (some j) d w) = updateJet (restrictJet Y) j d w := by
  ext j' d'; by_cases hj : j' = j <;> [subst hj; simp [hj]]; by_cases hd : d' = d <;> simp [hd]

@[simp] theorem restrictJet_updateJet_none [DecidableEq ι] (Y : Option ι → ℕ → 𝕜) (d : ℕ) (w : 𝕜) :
    restrictJet (updateJet Y none d w) = restrictJet Y := by ext; simp

/-- Intermediate `(n + 1)`-dimensional jet DAE appending `Y none 0 - ψ t (restrictJet Y) = 0`. -/
def extractIntermDAE [Sub 𝕜] (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (ψ : 𝕜 → (ι → ℕ → 𝕜) → 𝕜) :
    Option ι → 𝕜 → (Option ι → ℕ → 𝕜) → 𝕜 :=
  fun o t Y ↦ Option.casesOn o (Y none 0 - ψ t (restrictJet Y)) fun i ↦ F i t (restrictJet Y)
theorem extractIntermDAE_def [Sub 𝕜] (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (ψ : 𝕜 → (ι → ℕ → 𝕜) → 𝕜) :
    extractIntermDAE F ψ = fun o t Y ↦
      Option.casesOn o (Y none 0 - ψ t (restrictJet Y)) fun i ↦ F i t (restrictJet Y) := rfl
@[simp, grind =] theorem extractIntermDAE_some [Sub 𝕜] (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜)
    (ψ : 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (i : ι) (t : 𝕜) (Y : Option ι → ℕ → 𝕜) :
    extractIntermDAE F ψ (some i) t Y = F i t (restrictJet Y) := rfl
@[simp, grind =] theorem extractIntermDAE_none [Sub 𝕜] (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜)
    (ψ : 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (t : 𝕜) (Y : Option ι → ℕ → 𝕜) :
    extractIntermDAE F ψ none t Y = Y none 0 - ψ t (restrictJet Y) := rfl

/-- Extracted `(n + 1)`-dimensional jet DAE replacing `some r` (`r ∈ R`) by
`Fbar r t (restrictJet Y) (Y none 0)` (forbidding derivatives of `u`) and appending `u - ψ = 0`. -/
def extractSubexprDAE [Sub 𝕜] [DecidableEq ι] (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (R : Finset ι)
    (Fbar : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜 → 𝕜) (ψ : 𝕜 → (ι → ℕ → 𝕜) → 𝕜) :
    Option ι → 𝕜 → (Option ι → ℕ → 𝕜) → 𝕜 :=
  fun o t Y ↦ Option.casesOn o (Y none 0 - ψ t (restrictJet Y)) fun i ↦
    if i ∈ R then Fbar i t (restrictJet Y) (Y none 0) else F i t (restrictJet Y)
theorem extractSubexprDAE_def [Sub 𝕜] [DecidableEq ι] (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (R : Finset ι)
    (Fbar : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜 → 𝕜) (ψ : 𝕜 → (ι → ℕ → 𝕜) → 𝕜) :
    extractSubexprDAE F R Fbar ψ = fun o t Y ↦
      Option.casesOn o (Y none 0 - ψ t (restrictJet Y)) fun i ↦
        if i ∈ R then Fbar i t (restrictJet Y) (Y none 0) else F i t (restrictJet Y) := rfl
@[simp, grind =] theorem extractSubexprDAE_some [Sub 𝕜] [DecidableEq ι]
    (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (R : Finset ι) (Fbar : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜 → 𝕜)
    (ψ : 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (i : ι) (t : 𝕜) (Y : Option ι → ℕ → 𝕜) :
    extractSubexprDAE F R Fbar ψ (some i) t Y =
      if i ∈ R then Fbar i t (restrictJet Y) (Y none 0) else F i t (restrictJet Y) := rfl
@[simp, grind =] theorem extractSubexprDAE_none [Sub 𝕜] [DecidableEq ι]
    (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (R : Finset ι) (Fbar : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜 → 𝕜)
    (ψ : 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (t : 𝕜) (Y : Option ι → ℕ → 𝕜) :
    extractSubexprDAE F R Fbar ψ none t Y = Y none 0 - ψ t (restrictJet Y) := rfl
@[simp] theorem extractSubexprDAE_empty [Sub 𝕜] [DecidableEq ι]
    (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (Fbar : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜 → 𝕜)
    (ψ : 𝕜 → (ι → ℕ → 𝕜) → 𝕜) :
    extractSubexprDAE F ∅ Fbar ψ = extractIntermDAE F ψ := by ext (_ | i) t Y <;> simp

end SubexprDefs

section SubexprSolutions

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜]

/-- Extend `x : 𝕜 → ι → 𝕜` to `Option ι` by setting `none` to `ψ t (jetProlong x t)`. -/
noncomputable def extendTraj (ψ : 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (x : 𝕜 → ι → 𝕜) : 𝕜 → Option ι → 𝕜 :=
  fun t o ↦ Option.casesOn o (ψ t (jetProlong x t)) (x t)
theorem extendTraj_def (ψ : 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (x : 𝕜 → ι → 𝕜) :
    extendTraj ψ x = fun t o ↦ Option.casesOn o (ψ t (jetProlong x t)) (x t) := rfl
@[simp, grind =] theorem extendTraj_some (ψ : 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (x : 𝕜 → ι → 𝕜) (t : 𝕜) (j : ι) :
    extendTraj ψ x t (some j) = x t j := rfl
@[simp, grind =] theorem extendTraj_none (ψ : 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (x : 𝕜 → ι → 𝕜) (t : 𝕜) :
    extendTraj ψ x t none = ψ t (jetProlong x t) := rfl
@[simp] theorem restrictJet_jetProlong (y : 𝕜 → Option ι → 𝕜) (t : 𝕜) :
    restrictJet (jetProlong y t) = jetProlong (fun s j ↦ y s (some j)) t := rfl
@[simp] theorem restrictJet_jetProlong_extendTraj (ψ : 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (x : 𝕜 → ι → 𝕜)
    (t : 𝕜) : restrictJet (jetProlong (extendTraj ψ x) t) = jetProlong x t := rfl

/-- Solution-set characterization for `extractIntermDAE F ψ` on `U`. -/
theorem isJetDAESolutionOn_extractIntermDAE_iff {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜}
    {ψ : 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {y : 𝕜 → Option ι → 𝕜} {U : Set 𝕜} :
    IsJetDAESolutionOn (extractIntermDAE F ψ) y U ↔
      IsJetDAESolutionOn F (fun s j ↦ y s (some j)) U ∧
        ∀ t ∈ U, y t none = ψ t (jetProlong (fun s j ↦ y s (some j)) t) := by
  simp only [isJetDAESolutionOn_iff, Option.forall, extractIntermDAE_none, extractIntermDAE_some,
    jetProlong_zero, restrictJet_jetProlong, sub_eq_zero]
  exact ⟨fun h ↦ ⟨fun t ht i ↦ (h t ht).2 i, fun t ht ↦ (h t ht).1⟩,
    fun ⟨hF, hu⟩ t ht ↦ ⟨hu t ht, hF t ht⟩⟩

/-- Solution-set equivalence on `U` between `extractSubexprDAE` and `extractIntermDAE`. -/
theorem isJetDAESolutionOn_extractSubexprDAE_iff [DecidableEq ι] {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜}
    {R : Finset ι} {Fbar : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜 → 𝕜} {ψ : 𝕜 → (ι → ℕ → 𝕜) → 𝕜}
    (hFbar : ∀ r ∈ R, ∀ t X, F r t X = Fbar r t X (ψ t X)) {y : 𝕜 → Option ι → 𝕜} {U : Set 𝕜} :
    IsJetDAESolutionOn (extractSubexprDAE F R Fbar ψ) y U ↔
      IsJetDAESolutionOn (extractIntermDAE F ψ) y U := by
  simp only [isJetDAESolutionOn_iff, Option.forall, extractSubexprDAE_none, extractIntermDAE_none,
    extractSubexprDAE_some, extractIntermDAE_some, jetProlong_zero, restrictJet_jetProlong,
    sub_eq_zero]
  refine forall₂_congr fun t _ ↦ and_congr_right fun hu ↦ forall_congr' fun i ↦ ?_
  by_cases hi : i ∈ R <;> simp [hi, hu, ← hFbar i]

/-- Appending `u(t) = ψ(t, j^∞ x(t))` lifts any solution of `F` on `U` to both extended DAEs. -/
theorem extendTraj_isJetDAESolutionOn [DecidableEq ι] {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜}
    {R : Finset ι} {Fbar : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜 → 𝕜} {ψ : 𝕜 → (ι → ℕ → 𝕜) → 𝕜}
    (hFbar : ∀ r ∈ R, ∀ t X, F r t X = Fbar r t X (ψ t X)) {x : 𝕜 → ι → 𝕜} {U : Set 𝕜}
    (hx : IsJetDAESolutionOn F x U) :
    IsJetDAESolutionOn (extractIntermDAE F ψ) (extendTraj ψ x) U ∧
      IsJetDAESolutionOn (extractSubexprDAE F R Fbar ψ) (extendTraj ψ x) U := by
  have hint := isJetDAESolutionOn_extractIntermDAE_iff (y := extendTraj ψ x).mpr
    ⟨hx, fun _ _ ↦ rfl⟩
  exact ⟨hint, (isJetDAESolutionOn_extractSubexprDAE_iff hFbar).mpr hint⟩

/-- Germwise solution-set characterization for `extractIntermDAE F ψ` at `t₀`. -/
theorem isJetDAESolutionNear_extractIntermDAE_iff {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜}
    {ψ : 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {y : 𝕜 → Option ι → 𝕜} {t₀ : 𝕜} :
    IsJetDAESolutionNear (extractIntermDAE F ψ) y t₀ ↔
      IsJetDAESolutionNear F (fun s j ↦ y s (some j)) t₀ ∧
        ∀ᶠ t in 𝓝 t₀, y t none = ψ t (jetProlong (fun s j ↦ y s (some j)) t) := by
  simp only [isJetDAESolutionNear_iff, Option.forall, extractIntermDAE_none, extractIntermDAE_some,
    jetProlong_zero, restrictJet_jetProlong, sub_eq_zero, ← Filter.eventually_and]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun _ ↦ and_comm)

/-- Germwise solution-set equivalence at `t₀` between `extractSubexprDAE` and `extractIntermDAE`. -/
theorem isJetDAESolutionNear_extractSubexprDAE_iff [DecidableEq ι] {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜}
    {R : Finset ι} {Fbar : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜 → 𝕜} {ψ : 𝕜 → (ι → ℕ → 𝕜) → 𝕜}
    (hFbar : ∀ r ∈ R, ∀ t X, F r t X = Fbar r t X (ψ t X)) {y : 𝕜 → Option ι → 𝕜} {t₀ : 𝕜} :
    IsJetDAESolutionNear (extractSubexprDAE F R Fbar ψ) y t₀ ↔
      IsJetDAESolutionNear (extractIntermDAE F ψ) y t₀ := by
  simp only [isJetDAESolutionNear_iff, Option.forall, extractSubexprDAE_none, extractIntermDAE_none,
    extractSubexprDAE_some, extractIntermDAE_some, jetProlong_zero, restrictJet_jetProlong,
    sub_eq_zero]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun t ↦
    and_congr_right fun hu ↦ forall_congr' fun i ↦ ?_)
  by_cases hi : i ∈ R <;> simp [hi, hu, ← hFbar i]

end SubexprSolutions

/-! ### Intermediate signature matrix, HVTs, and block-triangular Jacobian -/

section IntermSigDefs

variable {ι : Type*}

/-- Block signature matrix of `extractIntermDAE F ψ`. -/
def extractIntermSig (S : Matrix ι ι (WithBot ℤ)) (σψ : ι → WithBot ℤ) :
    Matrix (Option ι) (Option ι) (WithBot ℤ) :=
  Matrix.of fun o₁ o₂ ↦ match o₁, o₂ with
    | some i, some j => S i j | some _, none => ⊥ | none, some j => σψ j | none, none => 0
theorem extractIntermSig_def (S : Matrix ι ι (WithBot ℤ)) (σψ : ι → WithBot ℤ) :
    extractIntermSig S σψ = Matrix.of fun o₁ o₂ ↦ match o₁, o₂ with
      | some i, some j => S i j | some _, none => ⊥ | none, some j => σψ j | none, none => 0 := rfl
@[simp, grind =] theorem extractIntermSig_some_some (S : Matrix ι ι (WithBot ℤ))
    (σψ : ι → WithBot ℤ) (i j : ι) : extractIntermSig S σψ (some i) (some j) = S i j := rfl
@[simp, grind =] theorem extractIntermSig_some_none (S : Matrix ι ι (WithBot ℤ))
    (σψ : ι → WithBot ℤ) (i : ι) : extractIntermSig S σψ (some i) none = ⊥ := rfl
@[simp, grind =] theorem extractIntermSig_none_some (S : Matrix ι ι (WithBot ℤ))
    (σψ : ι → WithBot ℤ) (j : ι) : extractIntermSig S σψ none (some j) = σψ j := rfl
@[simp, grind =] theorem extractIntermSig_none_none (S : Matrix ι ι (WithBot ℤ))
    (σψ : ι → WithBot ℤ) : extractIntermSig S σψ none none = 0 := rfl

private lemma eq_optionCongr_removeNone_of_apply_none {τ : Equiv.Perm (Option ι)}
    (hnone : τ none = none) : τ = (Equiv.removeNone τ).optionCongr := by
  ext (_ | i); · simp [hnone]
  have hsome : ∃ j, τ (some i) = some j := by
    cases h : τ (some i) with
    | none => exact absurd (τ.injective (h.trans hnone.symm)) (Option.some_ne_none i)
    | some j => exact ⟨j, rfl⟩
  simp [(Equiv.removeNone_some τ hsome).symm]

end IntermSigDefs

section IntermSigFintype

variable {ι : Type*} [Fintype ι]

@[simp] theorem transversalVal_extractIntermSig_optionCongr (S : Matrix ι ι (WithBot ℤ))
    (σψ : ι → WithBot ℤ) (σ : Equiv.Perm ι) :
    transversalVal (extractIntermSig S σψ) σ.optionCongr = transversalVal S σ := by
  simp [transversalVal_def]

private lemma transversalVal_extractIntermSig_eq_bot_of_none_ne {S : Matrix ι ι (WithBot ℤ)}
    {σψ : ι → WithBot ℤ} {τ : Equiv.Perm (Option ι)} (hnone : τ none ≠ none) :
    transversalVal (extractIntermSig S σψ) τ = ⊥ := by
  have hex : ∃ i : ι, τ (some i) = none := by
    cases h : τ.symm none with
    | none => exact absurd (τ.apply_symm_apply none ▸ congrArg τ h).symm hnone
    | some i => exact ⟨i, by rw [← h, τ.apply_symm_apply]⟩
  rcases hex with ⟨i, hi⟩; by_contra hne
  exact (isFiniteTransversal_iff_transversalVal_ne_bot.mpr hne) (some i) (by simp [hi])

end IntermSigFintype

section IntermSigVal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The structural value of `extractIntermSig S σψ` equals `sigVal S`. -/
@[simp] theorem sigVal_extractIntermSig (S : Matrix ι ι (WithBot ℤ)) (σψ : ι → WithBot ℤ) :
    sigVal (extractIntermSig S σψ) = sigVal S := by
  refine le_antisymm (Finset.sup_le fun τ _ ↦ ?_) (Finset.sup_le fun σ _ ↦ ?_)
  · by_cases hnone : τ none = none
    · rw [eq_optionCongr_removeNone_of_apply_none hnone,
        transversalVal_extractIntermSig_optionCongr]; exact transversalVal_le_sigVal S _
    · rw [transversalVal_extractIntermSig_eq_bot_of_none_ne hnone]; exact bot_le
  · rw [← transversalVal_extractIntermSig_optionCongr S σψ σ]
    exact transversalVal_le_sigVal (extractIntermSig S σψ) σ.optionCongr

/-- HVTs of `extractIntermSig S σψ` are `σ.optionCongr` for HVTs `σ` of `S`. -/
theorem isHighestValTransversal_extractIntermSig_iff {S : Matrix ι ι (WithBot ℤ)}
    {σψ : ι → WithBot ℤ} {τ : Equiv.Perm (Option ι)} :
    IsHighestValTransversal (extractIntermSig S σψ) τ ↔
      ∃ σ : Equiv.Perm ι, τ = σ.optionCongr ∧ IsHighestValTransversal S σ := by
  refine ⟨fun hτ ↦ ?_, fun ⟨σ, heq, hσ⟩ ↦ ?_⟩
  · have hnone : τ none = none := by
      by_contra hne; exact hτ.1 (transversalVal_extractIntermSig_eq_bot_of_none_ne hne)
    refine ⟨Equiv.removeNone τ, eq_optionCongr_removeNone_of_apply_none hnone, ?_⟩
    have hval : transversalVal (extractIntermSig S σψ) τ = transversalVal S (Equiv.removeNone τ) :=
      by conv_lhs => rw [eq_optionCongr_removeNone_of_apply_none hnone,
        transversalVal_extractIntermSig_optionCongr]
    exact ⟨hval ▸ hτ.1, hval ▸ sigVal_extractIntermSig S σψ ▸ hτ.2⟩
  · subst heq; rw [isHighestValTransversal_def, transversalVal_extractIntermSig_optionCongr,
      sigVal_extractIntermSig]; exact hσ

end IntermSigVal

section IntermSigBound

variable {𝕜 ι : Type*} [DecidableEq ι] [Sub 𝕜]

/-- `HasSignatureBound` lifts from `(F, S)` and `(ψ, σψ)` to `extractIntermDAE F ψ`. -/
theorem hasSignatureBound_extractIntermDAE {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜}
    {S : Matrix ι ι (WithBot ℤ)} (hF : HasSignatureBound F S) {ψ : 𝕜 → (ι → ℕ → 𝕜) → 𝕜}
    {σψ : ι → WithBot ℤ} (hσψ_nn : ∀ j, σψ j = ⊥ ∨ 0 ≤ σψ j)
    (hψ : ∀ j (d : ℕ), σψ j < ((d : ℤ) : WithBot ℤ) → ∀ t X w, ψ t (updateJet X j d w) = ψ t X) :
    HasSignatureBound (extractIntermDAE F ψ) (extractIntermSig S σψ) := by
  refine ⟨fun o₁ o₂ ↦ match o₁, o₂ with
      | none, none => Or.inr le_rfl | none, some j => hσψ_nn j
      | some _, none => Or.inl rfl | some i, some j => hF.1 i j,
    fun o₁ o₂ d hlt t Y w ↦ ?_⟩
  rcases o₁ with _ | i <;> rcases o₂ with _ | j
  · have hd : (0 : ℕ) ≠ d := by rintro rfl; exact lt_irrefl (0 : WithBot ℤ) hlt
    simp [updateJet_ne_ord hd]
  · simp only [extractIntermDAE_none, restrictJet_updateJet_some,
      updateJet_ne_var (Option.some_ne_none j).symm, hψ j d hlt t (restrictJet Y) w]
  · simp
  · simp only [extractIntermDAE_some, restrictJet_updateJet_some]
    exact hF.2 i j d hlt t (restrictJet Y) w

end IntermSigBound

section IntermBlock

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Block-triangular determinant identity for `extractIntermDAE F ψ` when `c' none = d' none`. -/
theorem det_systemJacobian_extractIntermDAE (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜)
    (ψ : 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (c d : ι → ℤ) (c' d' : Option ι → ℤ)
    (hc : ∀ i, c' (some i) = c i) (hd : ∀ j, d' (some j) = d j) (hnone : c' none = d' none)
    (t : 𝕜) (Y : Option ι → ℕ → 𝕜) :
    (systemJacobian (extractIntermDAE F ψ) c' d' t Y).det =
      (systemJacobian F c d t (restrictJet Y)).det := by
  let e := Equiv.optionEquivSumPUnit.{0} ι
  rw [← Matrix.det_reindex_self e (systemJacobian (extractIntermDAE F ψ) c' d' t Y)]
  let B : Matrix PUnit ι 𝕜 :=
    Matrix.of fun _ j ↦ systemJacobian (extractIntermDAE F ψ) c' d' t Y none (some j)
  have hblk : Matrix.reindex e e (systemJacobian (extractIntermDAE F ψ) c' d' t Y) =
      Matrix.fromBlocks (systemJacobian F c d t (restrictJet Y)) 0 B 1 := by
    ext (i | ⟨⟩) (j | ⟨⟩) <;> dsimp only [e]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.optionEquivSumPUnit_symm_inl,
        Matrix.fromBlocks_apply₁₁, systemJacobian_apply, hc, hd]
      split_ifs <;> [simp [partialJet_def]; rfl]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.optionEquivSumPUnit_symm_inl,
        Equiv.optionEquivSumPUnit_symm_inr, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        systemJacobian_apply]
      split_ifs with hnn; · exact partialJet_eq_zero_of_indep fun w ↦ by simp
      rfl
    · rfl
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.optionEquivSumPUnit_symm_inr,
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq, systemJacobian_apply, hnone, sub_self,
        le_rfl, ↓reduceIte, Int.toNat_zero]
      rw [partialJet_def, show (fun w ↦ extractIntermDAE F ψ none t (updateJet Y none 0 w)) =
        fun w ↦ w - ψ t (restrictJet Y) by ext w; simp]
      exact ((hasDerivAt_id (Y none 0)).sub_const (ψ t (restrictJet Y))).deriv
  rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

/-- `extractIntermDAE F ψ` is `S`-amenable at `(t₀, Y₀)` iff `F` is `S`-amenable at
`(t₀, restrictJet Y₀)`. -/
theorem isSAmenableAt_extractIntermDAE_iff {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜}
    {S : Matrix ι ι (WithBot ℤ)} (hF : HasSignatureBound F S) {ψ : 𝕜 → (ι → ℕ → 𝕜) → 𝕜}
    {σψ : ι → WithBot ℤ} (hσψ_nn : ∀ j, σψ j = ⊥ ∨ 0 ≤ σψ j)
    (hψ : ∀ j (d : ℕ), σψ j < ((d : ℤ) : WithBot ℤ) → ∀ t X w, ψ t (updateJet X j d w) = ψ t X)
    (t₀ : 𝕜) (Y₀ : Option ι → ℕ → 𝕜) :
    IsSAmenableAt (extractIntermDAE F ψ) (extractIntermSig S σψ) t₀ Y₀ ↔
      IsSAmenableAt F S t₀ (restrictJet Y₀) := by
  have hFhat := hasSignatureBound_extractIntermDAE hF hσψ_nn hψ
  constructor
  · rintro ⟨c', d', _, ht', hdet'⟩
    obtain ⟨τ, hτ⟩ := exists_isHighestValTransversal_of_sigVal_ne_bot ht'.sigVal_ne_bot
    obtain ⟨σ, rfl, _⟩ := isHighestValTransversal_extractIntermSig_iff.mp hτ
    have heq_none := (isTightOffsets_and_isHighestValTransversal_iff ht'.1 hτ).mp ht' none
    simp only [Equiv.optionCongr_apply, Option.map_none, extractIntermSig_none_none] at heq_none
    have hc_eq_d : c' none = d' none := by have := WithBot.coe_inj.mp heq_none.symm; omega
    refine ⟨fun i ↦ c' (some i), fun j ↦ d' (some j), isSAmenableWith_iff_isFeasibleOffsets.mpr
      ⟨hF, ⟨fun i ↦ ht'.1.1 (some i), fun i j ↦ ht'.1.2 (some i) (some j)⟩, ?_⟩⟩
    rwa [← det_systemJacobian_extractIntermDAE F ψ _ _ c' d' (fun _ ↦ rfl) (fun _ ↦ rfl)
      hc_eq_d t₀ Y₀]
  · rintro ⟨c, d, _, ht, hdet⟩
    let sh : ι → ℕ := fun j ↦ match σψ j with | ⊥ => 0 | (z : ℤ) => (z - d j).toNat
    let M : ℤ := (Finset.univ.sup sh : ℕ)
    let c' : Option ι → ℤ := fun o ↦ Option.casesOn o 0 fun i ↦ c i + M
    let d' : Option ι → ℤ := fun o ↦ Option.casesOn o 0 fun j ↦ d j + M
    have hv' : IsFeasibleOffsets (extractIntermSig S σψ) c' d' := by
      refine ⟨fun o ↦ by rcases o with _ | i <;>
          [exact le_rfl; exact add_nonneg (ht.1.1 i) (Nat.cast_nonneg _)], fun o₁ o₂ ↦ ?_⟩
      rcases o₁ with _ | i <;> rcases o₂ with _ | j
      · simp [c', d']
      · simp only [extractIntermSig_none_some, c', d', sub_zero]
        by_cases hbot : σψ j = ⊥
        · rw [hbot]; exact bot_le
        · rcases WithBot.ne_bot_iff_exists.mp hbot with ⟨z, hz⟩
          rw [← hz]; refine WithBot.coe_le_coe.mpr ?_
          have hle : ((z - d j).toNat : ℤ) ≤ M :=
            Nat.cast_le.mpr ((by simp [sh, ← hz] : (z - d j).toNat = sh j).trans_le
              (Finset.le_sup (f := sh) (Finset.mem_univ j)))
          have := Int.self_le_toNat (z - d j); omega
      · exact bot_le
      · simp only [extractIntermSig_some_some, c', d']
        rw [show d j + M - (c i + M) = d j - c i by ring]; exact ht.1.2 i j
    refine ⟨c', d', isSAmenableWith_iff_isFeasibleOffsets.mpr ⟨hFhat, hv', ?_⟩⟩
    rw [det_systemJacobian_extractIntermDAE F ψ (fun i ↦ c i + M) (fun j ↦ d j + M) c' d'
        (fun _ ↦ rfl) (fun _ ↦ rfl) rfl, systemJacobian_add_const]; exact hdet

end IntermBlock

/-! ### Preservation of `S`-amenability under subexpression extraction -/

section SubexprTrialDefs

variable {ι : Type*}

/-- Trial offsets for `extractSubexprDAE` when `R` is nonempty (`c_none = d_none = max_R c`). -/
def extractTrialOffsets (R : Finset ι) (hR : R.Nonempty) (c d : ι → ℤ) :
    (Option ι → ℤ) × (Option ι → ℤ) :=
  (fun o ↦ Option.casesOn o (R.sup' hR c) c, fun o ↦ Option.casesOn o (R.sup' hR c) d)
theorem extractTrialOffsets_def (R : Finset ι) (hR : R.Nonempty) (c d : ι → ℤ) :
    extractTrialOffsets R hR c d =
      (fun o ↦ Option.casesOn o (R.sup' hR c) c, fun o ↦ Option.casesOn o (R.sup' hR c) d) := rfl
@[simp, grind =] theorem extractTrialOffsets_fst_some (R : Finset ι) (hR : R.Nonempty)
    (c d : ι → ℤ) (i : ι) : (extractTrialOffsets R hR c d).1 (some i) = c i := rfl
@[simp, grind =] theorem extractTrialOffsets_fst_none (R : Finset ι) (hR : R.Nonempty)
    (c d : ι → ℤ) : (extractTrialOffsets R hR c d).1 none = R.sup' hR c := rfl
@[simp, grind =] theorem extractTrialOffsets_snd_some (R : Finset ι) (hR : R.Nonempty)
    (c d : ι → ℤ) (j : ι) : (extractTrialOffsets R hR c d).2 (some j) = d j := rfl
@[simp, grind =] theorem extractTrialOffsets_snd_none (R : Finset ι) (hR : R.Nonempty)
    (c d : ι → ℤ) : (extractTrialOffsets R hR c d).2 none = R.sup' hR c := rfl

end SubexprTrialDefs

section SubexprCompatDefs

variable {𝕜 ι : Type*} [DecidableEq ι]

/-- Structural compatibility between original signature `S` and extracted signature `Sbar`. -/
def IsSubexprSigCompat (R : Finset ι) (S : Matrix ι ι (WithBot ℤ))
    (Sbar : Matrix (Option ι) (Option ι) (WithBot ℤ)) : Prop :=
  (∀ i j, S i j = if i ∈ R then max (Sbar (some i) (some j)) (Sbar none (some j))
    else Sbar (some i) (some j)) ∧
  (∀ i, i ∈ R → Sbar (some i) none ≤ 0) ∧
  (∀ i, i ∉ R → Sbar (some i) none = ⊥) ∧ Sbar none none = 0
theorem isSubexprSigCompat_def (R : Finset ι) (S : Matrix ι ι (WithBot ℤ))
    (Sbar : Matrix (Option ι) (Option ι) (WithBot ℤ)) : IsSubexprSigCompat R S Sbar =
      ((∀ i j, S i j = if i ∈ R then max (Sbar (some i) (some j)) (Sbar none (some j))
          else Sbar (some i) (some j)) ∧
        (∀ i, i ∈ R → Sbar (some i) none ≤ 0) ∧
        (∀ i, i ∉ R → Sbar (some i) none = ⊥) ∧ Sbar none none = 0) := rfl
@[simp, grind =] theorem isSubexprSigCompat_iff {R : Finset ι} {S : Matrix ι ι (WithBot ℤ)}
    {Sbar : Matrix (Option ι) (Option ι) (WithBot ℤ)} : IsSubexprSigCompat R S Sbar ↔
      (∀ i j, S i j = if i ∈ R then max (Sbar (some i) (some j)) (Sbar none (some j))
        else Sbar (some i) (some j)) ∧
      (∀ i, i ∈ R → Sbar (some i) none ≤ 0) ∧
      (∀ i, i ∉ R → Sbar (some i) none = ⊥) ∧ Sbar none none = 0 := Iff.rfl

/-- Upper-unitriangular row-elimination matrix relating `J_{\widehat{F}}` and `J_{\bar{F}}`. -/
def extractElimMatrix [Zero 𝕜] [One 𝕜] [Neg 𝕜] (e : ι → 𝕜) : Matrix (Option ι) (Option ι) 𝕜 :=
  Matrix.of fun o₁ o₂ ↦ match o₁, o₂ with
    | some i, some j => if i = j then 1 else 0 | some i, none => -e i
    | none, some _ => 0 | none, none => 1
theorem extractElimMatrix_def [Zero 𝕜] [One 𝕜] [Neg 𝕜] (e : ι → 𝕜) :
    extractElimMatrix e = Matrix.of fun o₁ o₂ ↦ match o₁, o₂ with
      | some i, some j => if i = j then 1 else 0 | some i, none => -e i
      | none, some _ => 0 | none, none => 1 := rfl
@[simp, grind =] theorem extractElimMatrix_some_some [Zero 𝕜] [One 𝕜] [Neg 𝕜] (e : ι → 𝕜)
    (i j : ι) : extractElimMatrix e (some i) (some j) = if i = j then 1 else 0 := rfl
@[simp, grind =] theorem extractElimMatrix_some_none [Zero 𝕜] [One 𝕜] [Neg 𝕜] (e : ι → 𝕜)
    (i : ι) : extractElimMatrix e (some i) none = -e i := rfl
@[simp, grind =] theorem extractElimMatrix_none_some [Zero 𝕜] [One 𝕜] [Neg 𝕜] (e : ι → 𝕜)
    (j : ι) : extractElimMatrix e none (some j) = 0 := rfl
@[simp, grind =] theorem extractElimMatrix_none_none [Zero 𝕜] [One 𝕜] [Neg 𝕜] (e : ι → 𝕜) :
    extractElimMatrix e none none = 1 := rfl

/-- `extractTrialOffsets R hR c d` is feasible for `Sbar` when `(c, d)` is feasible for `S`. -/
theorem isFeasibleOffsets_extractTrialOffsets {R : Finset ι} (hR : R.Nonempty)
    {S : Matrix ι ι (WithBot ℤ)} {Sbar : Matrix (Option ι) (Option ι) (WithBot ℤ)}
    (hcompat : IsSubexprSigCompat R S Sbar) {c d : ι → ℤ} (hv : IsFeasibleOffsets S c d) :
    IsFeasibleOffsets Sbar (extractTrialOffsets R hR c d).1 (extractTrialOffsets R hR c d).2 := by
  rcases hcompat with ⟨hbody, hRle, hRbot, hnn⟩
  refine ⟨fun o ↦ by rcases o with _ | i <;>
      [exact let ⟨r₀, hr₀⟩ := hR; (hv.1 r₀).trans (Finset.le_sup' c hr₀); exact hv.1 i],
    fun o₁ o₂ ↦ ?_⟩
  rcases o₁ with _ | i <;> rcases o₂ with _ | j
  · simp [hnn]
  · simp only [extractTrialOffsets_snd_some, extractTrialOffsets_fst_none]
    by_cases hbot : Sbar none (some j) = ⊥
    · rw [hbot]; exact bot_le
    · rcases WithBot.ne_bot_iff_exists.mp hbot with ⟨z, hz⟩
      rw [← hz]; refine WithBot.coe_le_coe.mpr ?_
      have hc_le : R.sup' hR c ≤ d j - z := Finset.sup'_le hR c fun r hr ↦ by
        have hs : S r j = max (Sbar (some r) (some j)) (Sbar none (some j)) := by simp [hbody, hr]
        have := WithBot.coe_le_coe.mp
          (hz.trans_le ((le_max_right _ _).trans (hs ▸ hv.2 r j)))
        omega
      omega
  · simp only [extractTrialOffsets_snd_none, extractTrialOffsets_fst_some]
    by_cases hi : i ∈ R
    · exact (hRle i hi).trans (WithBot.coe_le_coe.mpr (sub_nonneg.mpr (Finset.le_sup' c hi)))
    · rw [hRbot i hi]; exact bot_le
  · simp only [extractTrialOffsets_snd_some, extractTrialOffsets_fst_some]
    refine le_trans ?_ (hv.2 i j); rw [hbody i j]
    split_ifs <;> [exact le_max_left _ _; exact le_rfl]

private lemma partialJet_extractIntermDAE_some_eq_sub [NontriviallyNormedField 𝕜]
    {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {R : Finset ι} {Fbar : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜 → 𝕜}
    {ψ : 𝕜 → (ι → ℕ → 𝕜) → 𝕜} (hFbar : ∀ r ∈ R, ∀ t X, F r t X = Fbar r t X (ψ t X))
    {t₀ : 𝕜} {Y₀ : Option ι → ℕ → 𝕜} (hY₀ : Y₀ none 0 = ψ t₀ (restrictJet Y₀))
    {r : ι} (hr : r ∈ R) {j : ι} {k : ℕ}
    (hdiffFbar : DifferentiableAt 𝕜
      (fun p : 𝕜 × 𝕜 ↦ Fbar r t₀ (updateJet (restrictJet Y₀) j k p.1) p.2)
      (Y₀ (some j) k, Y₀ none 0))
    (hdiffψ : DifferentiableAt 𝕜 (fun w ↦ ψ t₀ (updateJet (restrictJet Y₀) j k w))
      (Y₀ (some j) k)) :
    partialJet (extractIntermDAE F ψ (some r)) (some j) k t₀ Y₀ =
      partialJet (extractSubexprDAE F R Fbar ψ (some r)) (some j) k t₀ Y₀ -
        partialJet (extractSubexprDAE F R Fbar ψ (some r)) none 0 t₀ Y₀ *
          partialJet (extractSubexprDAE F R Fbar ψ none) (some j) k t₀ Y₀ := by
  let X₀ := restrictJet Y₀
  let Φ : 𝕜 × 𝕜 → 𝕜 := fun p ↦ Fbar r t₀ (updateJet X₀ j k p.1) p.2
  let L := fderiv 𝕜 Φ (X₀ j k, Y₀ none 0)
  have hΦ : HasFDerivAt Φ L (X₀ j k, Y₀ none 0) := hdiffFbar.hasFDerivAt
  let dψ := deriv (fun w ↦ ψ t₀ (updateJet X₀ j k w)) (X₀ j k)
  have hψ_at : ψ t₀ (updateJet X₀ j k (X₀ j k)) = Y₀ none 0 := by rw [updateJet_self, hY₀]
  have hfull : HasDerivAt (fun w ↦ extractIntermDAE F ψ (some r) t₀ (updateJet Y₀ (some j) k w))
      (L (1, dψ)) (Y₀ (some j) k) := by
    have h1 := (hψ_at ▸ hΦ).comp_hasDerivAt (X₀ j k)
      ((hasDerivAt_id (X₀ j k)).prodMk hdiffψ.hasDerivAt)
    rwa [show (fun w ↦ extractIntermDAE F ψ (some r) t₀ (updateJet Y₀ (some j) k w)) =
      fun w ↦ Φ (w, ψ t₀ (updateJet X₀ j k w)) by ext w; simp [Φ, X₀, hFbar r hr]]
  have hx : HasDerivAt (fun w ↦ extractSubexprDAE F R Fbar ψ (some r) t₀
      (updateJet Y₀ (some j) k w)) (L (1, 0)) (Y₀ (some j) k) := by
    have h1 := hΦ.comp_hasDerivAt (X₀ j k)
      ((hasDerivAt_id (X₀ j k)).prodMk (hasDerivAt_const (X₀ j k) (Y₀ none 0)))
    rwa [show (fun w ↦ extractSubexprDAE F R Fbar ψ (some r) t₀ (updateJet Y₀ (some j) k w)) =
      fun w ↦ Φ (w, Y₀ none 0) by ext w; simp [Φ, X₀, hr]]
  have hu : HasDerivAt (fun u ↦ extractSubexprDAE F R Fbar ψ (some r) t₀ (updateJet Y₀ none 0 u))
      (L (0, 1)) (Y₀ none 0) := by
    have h1 := hΦ.comp_hasDerivAt (Y₀ none 0)
      ((hasDerivAt_const (Y₀ none 0) (X₀ j k)).prodMk (hasDerivAt_id (Y₀ none 0)))
    rwa [show (fun u ↦ extractSubexprDAE F R Fbar ψ (some r) t₀ (updateJet Y₀ none 0 u)) =
      fun u ↦ Φ (X₀ j k, u) by
        ext u; dsimp only [Φ, X₀]
        simp only [extractSubexprDAE_some, hr, ↓reduceIte, restrictJet_updateJet_none,
          updateJet_apply_self, updateJet_self]]
  have hphi : HasDerivAt (fun w ↦ extractSubexprDAE F R Fbar ψ none t₀ (updateJet Y₀ (some j) k w))
      (-dψ) (Y₀ (some j) k) := by
    have h1 := (hasDerivAt_const (X₀ j k) (Y₀ none 0)).sub hdiffψ.hasDerivAt; rw [zero_sub] at h1
    rwa [show (fun w ↦ extractSubexprDAE F R Fbar ψ none t₀ (updateJet Y₀ (some j) k w)) =
      fun w ↦ Y₀ none 0 - ψ t₀ (updateJet X₀ j k w) by ext w; simp [X₀]]
  have hlin : L (1, dψ) = L (1, 0) - L (0, 1) * (-dψ) := by
    rw [show ((1 : 𝕜), dψ) = (1, 0) + dψ • ((0 : 𝕜), (1 : 𝕜)) by ext <;> simp,
      map_add, map_smul, smul_eq_mul]; ring
  rw [partialJet_def, hfull.deriv, partialJet_def, hx.deriv, partialJet_def, hu.deriv,
    partialJet_def, hphi.deriv, hlin]

end SubexprCompatDefs

section ElimAndExtract

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The elimination matrix `extractElimMatrix e` has determinant `1`. -/
@[simp] theorem det_extractElimMatrix (e : ι → 𝕜) : (extractElimMatrix e).det = 1 := by
  let eqv := Equiv.optionEquivSumPUnit.{0} ι
  rw [← Matrix.det_reindex_self eqv (extractElimMatrix e)]
  let B : Matrix ι PUnit 𝕜 := Matrix.of fun i _ ↦ -e i
  have hblk : Matrix.reindex eqv eqv (extractElimMatrix e) = Matrix.fromBlocks 1 B 0 1 := by
    ext (i | ⟨⟩) (j | ⟨⟩) <;> dsimp only [eqv] <;>
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply, B]
  rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]

/-- Matrix factorization `J_{\widehat{F}} = E * J_{\bar{F}}` at `extractTrialOffsets R hR c d`. -/
theorem systemJacobian_extractIntermDAE_eq_mul
    {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {S : Matrix ι ι (WithBot ℤ)} {R : Finset ι} (hR : R.Nonempty)
    {Fbar : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜 → 𝕜} {ψ : 𝕜 → (ι → ℕ → 𝕜) → 𝕜}
    (hFbar : ∀ r ∈ R, ∀ t X, F r t X = Fbar r t X (ψ t X))
    {Sbar : Matrix (Option ι) (Option ι) (WithBot ℤ)}
    (hSbar : HasSignatureBound (extractSubexprDAE F R Fbar ψ) Sbar)
    (hcompat : IsSubexprSigCompat R S Sbar) {c d : ι → ℤ} (hv : IsFeasibleOffsets S c d)
    {t₀ : 𝕜} {Y₀ : Option ι → ℕ → 𝕜} (hY₀ : Y₀ none 0 = ψ t₀ (restrictJet Y₀))
    (hdiffFbar : ∀ r ∈ R, ∀ j k, DifferentiableAt 𝕜
      (fun p : 𝕜 × 𝕜 ↦ Fbar r t₀ (updateJet (restrictJet Y₀) j k p.1) p.2)
      (Y₀ (some j) k, Y₀ none 0))
    (hdiffψ : ∀ j k, DifferentiableAt 𝕜 (fun w ↦ ψ t₀ (updateJet (restrictJet Y₀) j k w))
      (Y₀ (some j) k)) :
    systemJacobian (extractIntermDAE F ψ)
        (extractTrialOffsets R hR c d).1 (extractTrialOffsets R hR c d).2 t₀ Y₀ =
      extractElimMatrix (fun i ↦ if i ∈ R ∧ c i = R.sup' hR c then
        partialJet (extractSubexprDAE F R Fbar ψ (some i)) none 0 t₀ Y₀ else 0) *
        systemJacobian (extractSubexprDAE F R Fbar ψ)
          (extractTrialOffsets R hR c d).1 (extractTrialOffsets R hR c d).2 t₀ Y₀ := by
  let cd := extractTrialOffsets R hR c d
  let e : ι → 𝕜 := fun i ↦ if i ∈ R ∧ c i = R.sup' hR c then
    partialJet (extractSubexprDAE F R Fbar ψ (some i)) none 0 t₀ Y₀ else 0
  change systemJacobian (extractIntermDAE F ψ) cd.1 cd.2 t₀ Y₀ =
    extractElimMatrix e * systemJacobian (extractSubexprDAE F R Fbar ψ) cd.1 cd.2 t₀ Y₀
  have hv_bar := isFeasibleOffsets_extractTrialOffsets hR hcompat hv
  ext o₁ o₂; rw [Matrix.mul_apply, Fintype.sum_option]
  cases o₁ with
  | none =>
    simp only [extractElimMatrix_none_none, one_mul, extractElimMatrix_none_some, zero_mul,
      Finset.sum_const_zero, add_zero, systemJacobian_apply]
    split_ifs <;> [simp [partialJet_def]; rfl]
  | some i =>
    simp only [extractElimMatrix_some_none, neg_mul, extractElimMatrix_some_some, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_add_eq_sub]
    by_cases hi : i ∈ R
    · by_cases hci : c i = R.sup' hR c
      · rw [show e i = partialJet (extractSubexprDAE F R Fbar ψ (some i)) none 0 t₀ Y₀ by
          simp [e, hi, hci]]
        cases o₂ with
        | none =>
          have hz : cd.2 none - cd.1 (some i) = 0 := by simp [cd, hci]
          have h1 : systemJacobian (extractIntermDAE F ψ) cd.1 cd.2 t₀ Y₀ (some i) none = 0 := by
            rw [systemJacobian_apply, hz]; simp only [le_rfl, ↓reduceIte, Int.toNat_zero]
            exact partialJet_eq_zero_of_indep fun w ↦ by simp
          have h2 : systemJacobian (extractSubexprDAE F R Fbar ψ) cd.1 cd.2 t₀ Y₀
              (some i) none = partialJet (extractSubexprDAE F R Fbar ψ (some i)) none 0 t₀ Y₀ := by
            rw [systemJacobian_apply, hz]; simp
          have h3 : systemJacobian (extractSubexprDAE F R Fbar ψ) cd.1 cd.2 t₀ Y₀
              none none = 1 := by
            rw [systemJacobian_apply]; simp only [cd, extractTrialOffsets_snd_none,
              extractTrialOffsets_fst_none, sub_self, le_rfl, ↓reduceIte, Int.toNat_zero]
            rw [partialJet_def, show (fun w ↦ extractSubexprDAE F R Fbar ψ none t₀
                (updateJet Y₀ none 0 w)) = fun w ↦ w - ψ t₀ (restrictJet Y₀) by ext w; simp]
            exact ((hasDerivAt_id (Y₀ none 0)).sub_const (ψ t₀ (restrictJet Y₀))).deriv
          rw [h1, h2, h3, mul_one, sub_self]
        | some j =>
          have heq_sub : cd.2 (some j) - cd.1 none = cd.2 (some j) - cd.1 (some i) := by
            simp [cd, hci]
          simp only [systemJacobian_apply, heq_sub]
          split_ifs
          · exact partialJet_extractIntermDAE_some_eq_sub hFbar hY₀ hi
              (hdiffFbar i hi j _) (hdiffψ j _)
          · ring
      · rw [show e i = 0 by simp [e, hci], zero_mul, sub_zero]
        have hlt_c : c i < R.sup' hR c := lt_of_le_of_ne (Finset.le_sup' c hi) hci
        cases o₂ with
        | none =>
          have hpos : 0 < cd.2 none - cd.1 (some i) := by change 0 < R.sup' hR c - c i; omega
          have hne0 : (0 : ℕ) ≠ (cd.2 none - cd.1 (some i)).toNat := by omega
          rw [systemJacobian_apply, systemJacobian_apply]; simp only [le_of_lt hpos, ↓reduceIte]
          rw [partialJet_eq_zero_of_indep fun w ↦ by simp,
            partialJet_eq_zero_of_indep fun w ↦ by simp [hi, updateJet_ne_ord hne0]]
        | some j =>
          rw [systemJacobian_apply, systemJacobian_apply]; split_ifs with hnn
          · let k := (cd.2 (some j) - cd.1 (some i)).toNat
            have hk_gt : Sbar none (some j) < ((k : ℤ) : WithBot ℤ) := by
              refine lt_of_le_of_lt (hv_bar.2 none (some j)) (WithBot.coe_lt_coe.mpr ?_)
              have hk_eq : (k : ℤ) = cd.2 (some j) - cd.1 (some i) := Int.toNat_of_nonneg hnn
              simp only [cd, extractTrialOffsets_snd_some, extractTrialOffsets_fst_some,
                extractTrialOffsets_fst_none] at hk_eq ⊢; omega
            rw [partialJet_extractIntermDAE_some_eq_sub hFbar hY₀ hi (hdiffFbar i hi j k)
              (hdiffψ j k), hSbar.partialJet_eq_zero_of_lt hk_gt t₀ Y₀, mul_zero, sub_zero]
          · rfl
    · rw [show e i = 0 by simp [e, hi], zero_mul, sub_zero, systemJacobian_apply,
        systemJacobian_apply]
      split_ifs <;> [cases o₂ <;> simp [partialJet_def, hi]; rfl]

/-- Explicit `IsSAmenableWith` preservation at `extractTrialOffsets R hR c d` for nonempty `R`. -/
theorem isSAmenableWith_extractSubexprDAE_nonempty
    {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {S : Matrix ι ι (WithBot ℤ)}
    {c d : ι → ℤ} {t₀ : 𝕜} {Y₀ : Option ι → ℕ → 𝕜}
    (ham : IsSAmenableWith F S c d t₀ (restrictJet Y₀)) {R : Finset ι} (hR : R.Nonempty)
    {Fbar : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜 → 𝕜} {ψ : 𝕜 → (ι → ℕ → 𝕜) → 𝕜}
    (hFbar : ∀ r ∈ R, ∀ t X, F r t X = Fbar r t X (ψ t X))
    {Sbar : Matrix (Option ι) (Option ι) (WithBot ℤ)}
    (hSbar : HasSignatureBound (extractSubexprDAE F R Fbar ψ) Sbar)
    (hcompat : IsSubexprSigCompat R S Sbar) (hY₀ : Y₀ none 0 = ψ t₀ (restrictJet Y₀))
    (hdiffFbar : ∀ r ∈ R, ∀ j k, DifferentiableAt 𝕜
      (fun p : 𝕜 × 𝕜 ↦ Fbar r t₀ (updateJet (restrictJet Y₀) j k p.1) p.2)
      (Y₀ (some j) k, Y₀ none 0))
    (hdiffψ : ∀ j k, DifferentiableAt 𝕜 (fun w ↦ ψ t₀ (updateJet (restrictJet Y₀) j k w))
      (Y₀ (some j) k)) :
    IsSAmenableWith (extractSubexprDAE F R Fbar ψ) Sbar
      (extractTrialOffsets R hR c d).1 (extractTrialOffsets R hR c d).2 t₀ Y₀ := by
  rcases ham with ⟨_, ht, hdet⟩
  have hv_bar := isFeasibleOffsets_extractTrialOffsets hR hcompat ht.1
  have hfac := systemJacobian_extractIntermDAE_eq_mul hR hFbar hSbar hcompat ht.1 hY₀
    hdiffFbar hdiffψ
  have hdet_hat := det_systemJacobian_extractIntermDAE F ψ c d
    (extractTrialOffsets R hR c d).1 (extractTrialOffsets R hR c d).2
    (fun _ ↦ rfl) (fun _ ↦ rfl) rfl t₀ Y₀
  have hmul_det := congrArg Matrix.det hfac
  rw [hdet_hat, Matrix.det_mul, det_extractElimMatrix, one_mul] at hmul_det
  exact isSAmenableWith_iff_isFeasibleOffsets.mpr ⟨hSbar, hv_bar, hmul_det ▸ hdet⟩

/-- Unconditional preservation of `S`-amenability under subexpression extraction for all `R`. -/
theorem isSAmenableAt_extractSubexprDAE
    {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {S : Matrix ι ι (WithBot ℤ)} {t₀ : 𝕜} {Y₀ : Option ι → ℕ → 𝕜}
    (ham : IsSAmenableAt F S t₀ (restrictJet Y₀)) (R : Finset ι)
    {Fbar : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜 → 𝕜} {ψ : 𝕜 → (ι → ℕ → 𝕜) → 𝕜}
    (hFbar : ∀ r ∈ R, ∀ t X, F r t X = Fbar r t X (ψ t X))
    {Sbar : Matrix (Option ι) (Option ι) (WithBot ℤ)}
    (hSbar : HasSignatureBound (extractSubexprDAE F R Fbar ψ) Sbar)
    (hcompat : IsSubexprSigCompat R S Sbar) (hY₀ : Y₀ none 0 = ψ t₀ (restrictJet Y₀))
    (hdiffFbar : ∀ r ∈ R, ∀ j k, DifferentiableAt 𝕜
      (fun p : 𝕜 × 𝕜 ↦ Fbar r t₀ (updateJet (restrictJet Y₀) j k p.1) p.2)
      (Y₀ (some j) k, Y₀ none 0))
    (hdiffψ : ∀ j k, DifferentiableAt 𝕜 (fun w ↦ ψ t₀ (updateJet (restrictJet Y₀) j k w))
      (Y₀ (some j) k)) :
    IsSAmenableAt (extractSubexprDAE F R Fbar ψ) Sbar t₀ Y₀ := by
  by_cases hR : R.Nonempty
  · rcases ham with ⟨c, d, ham_cd⟩
    exact ⟨_, _, isSAmenableWith_extractSubexprDAE_nonempty ham_cd hR hFbar hSbar hcompat hY₀
      hdiffFbar hdiffψ⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hR; subst hR
    rcases ham with ⟨c, d, hF, ht, hdet⟩
    have hSbar_eq : Sbar = extractIntermSig S (fun j ↦ Sbar none (some j)) := by
      rcases hcompat with ⟨hbody, _, hRbot, hnn⟩
      ext (_ | i) (_ | j) <;>
        [exact hnn; rfl; exact hRbot i (Finset.notMem_empty i); simpa using (hbody i j).symm]
    have hψ_bound : ∀ j (k : ℕ), Sbar none (some j) < ((k : ℤ) : WithBot ℤ) →
        ∀ t X w, ψ t (updateJet X j k w) = ψ t X := fun j k hlt t X w ↦ by
      let Y : Option ι → ℕ → 𝕜 := fun o m ↦ Option.casesOn o 0 (X · m)
      have hY_rest : restrictJet Y = X := rfl
      have heq := hSbar.2 none (some j) k hlt t Y w
      simp only [extractSubexprDAE_none, restrictJet_updateJet_some, hY_rest,
        updateJet_ne_var (Option.some_ne_none j).symm] at heq
      have hY0 : Y none 0 = 0 := rfl; rw [hY0, zero_sub, zero_sub, neg_inj] at heq; exact heq
    rw [extractSubexprDAE_empty, hSbar_eq]
    exact (isSAmenableAt_extractIntermDAE_iff hF (fun j ↦ hSbar.1 none (some j)) hψ_bound t₀ Y₀).mpr
      ⟨c, d, hF, ht, hdet⟩

end ElimAndExtract

/-- Concrete `Fin 2` DAE over `ℝ` that is NOT `S`-amenable (`det J = 0`), while extracting
`ψ = x₀' + x₁'` across `R = {0, 1}` yields an `Option (Fin 2)` DAE that IS `S`-amenable. -/
theorem exists_unamenable_made_amenable_by_extraction :
    ∃ (F : Fin 2 → ℝ → (Fin 2 → ℕ → ℝ) → ℝ) (S : Matrix (Fin 2) (Fin 2) (WithBot ℤ))
      (Fbar : Fin 2 → ℝ → (Fin 2 → ℕ → ℝ) → ℝ → ℝ) (ψ : ℝ → (Fin 2 → ℕ → ℝ) → ℝ)
      (Sbar : Matrix (Option (Fin 2)) (Option (Fin 2)) (WithBot ℤ)),
      HasSignatureBound F S ∧ sigVal S ≠ ⊥ ∧ ¬ IsSAmenableAt F S 0 0 ∧
      (∀ r ∈ (Finset.univ : Finset (Fin 2)), ∀ t X, F r t X = Fbar r t X (ψ t X)) ∧
      IsSubexprSigCompat Finset.univ S Sbar ∧
      IsSAmenableAt (extractSubexprDAE F Finset.univ Fbar ψ) Sbar 0 0 := by
  let F : Fin 2 → ℝ → (Fin 2 → ℕ → ℝ) → ℝ :=
    fun i _ X ↦ if i = 0 then X 0 1 + X 1 1 else X 0 1 + X 1 1 + X 1 0
  let S : Matrix (Fin 2) (Fin 2) (WithBot ℤ) := Matrix.of fun _ _ ↦ 1
  let Fbar : Fin 2 → ℝ → (Fin 2 → ℕ → ℝ) → ℝ → ℝ := fun i _ X u ↦ if i = 0 then u else u + X 1 0
  let ψ : ℝ → (Fin 2 → ℕ → ℝ) → ℝ := fun _ X ↦ X 0 1 + X 1 1
  let Sbar : Matrix (Option (Fin 2)) (Option (Fin 2)) (WithBot ℤ) :=
    Matrix.of fun o₁ o₂ ↦ match o₁, o₂ with
      | some i, some j => if i = 1 ∧ j = 1 then 0 else ⊥
      | some _, none => 0 | none, some _ => 1 | none, none => 0
  have hF_sig : HasSignatureBound F S := by
    refine ⟨fun _ _ ↦ Or.inr zero_le_one, fun i j d hlt _ X w ↦ ?_⟩
    have hd1 : (1 : ℕ) ≠ d := by have := WithBot.coe_lt_coe.mp (by simpa [S] using hlt); omega
    have hd0 : (0 : ℕ) ≠ d := by have := WithBot.coe_lt_coe.mp (by simpa [S] using hlt); omega
    fin_cases i <;> fin_cases j <;> simp [F, updateJet_ne_ord hd1, updateJet_ne_ord hd0]
  have htS : IsTightOffsets S 0 (fun _ ↦ 1) :=
    isTightOffsets_of_diag_eq ⟨fun _ ↦ le_rfl, fun _ _ ↦ by simp [S]⟩ (fun _ ↦ by simp [S])
  have hdetS : (systemJacobian F 0 (fun _ ↦ 1) 0 0).det = 0 := by
    rw [Matrix.det_fin_two]; simp [systemJacobian_apply, partialJet_def, F]
  have hnot_am : ¬ IsSAmenableAt F S 0 0 := fun ⟨_, _, _, ht', hdet'⟩ ↦
    hdet' ((det_systemJacobian_eq_of_isTightOffsets hF_sig ht' htS 0 0).trans hdetS)
  have hcompat : IsSubexprSigCompat Finset.univ S Sbar :=
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [S, Sbar],
      fun _ _ ↦ by simp [Sbar], fun i hi ↦ absurd (Finset.mem_univ i) hi, rfl⟩
  have hSbar_sig : HasSignatureBound (extractSubexprDAE F Finset.univ Fbar ψ) Sbar := by
    refine ⟨fun o₁ o₂ ↦ match o₁, o₂ with
        | none, none => Or.inr le_rfl | none, some _ => Or.inr zero_le_one
        | some _, none => Or.inr le_rfl
        | some i, some j => by fin_cases i <;> fin_cases j <;> simp [Sbar],
      fun o₁ o₂ d hlt _ Y w ↦ ?_⟩
    rcases o₁ with _ | i <;> rcases o₂ with _ | j
    · have hd0 : (0 : ℕ) ≠ d := by have := WithBot.coe_lt_coe.mp (by simpa [Sbar] using hlt); omega
      simp [updateJet_ne_ord hd0]
    · have hd1 : (1 : ℕ) ≠ d := by have := WithBot.coe_lt_coe.mp (by simpa [Sbar] using hlt); omega
      fin_cases j <;> simp [ψ, updateJet_ne_ord hd1]
    · have hd0 : (0 : ℕ) ≠ d := by have := WithBot.coe_lt_coe.mp (by simpa [Sbar] using hlt); omega
      fin_cases i <;> simp [Fbar, updateJet_ne_ord hd0]
    · fin_cases i <;> fin_cases j
      · simp [Fbar]
      · simp [Fbar]
      · simp [Fbar]
      · have hd0 : (0 : ℕ) ≠ d := by
          have := WithBot.coe_lt_coe.mp (by simpa [Sbar] using hlt); omega
        simp [Fbar, updateJet_ne_ord hd0]
  let cBar : Option (Fin 2) → ℤ := fun o ↦ Option.casesOn o 0 fun _ ↦ 1
  let dBar : Option (Fin 2) → ℤ := fun _ ↦ 1
  have hvBar : IsFeasibleOffsets Sbar cBar dBar :=
    ⟨fun o ↦ by cases o <;> simp [cBar], fun o₁ o₂ ↦ match o₁, o₂ with
      | none, none => by simp [Sbar, cBar, dBar]
      | none, some _ => by simp [Sbar, cBar, dBar]
      | some _, none => by simp [Sbar, cBar, dBar]
      | some i, some j => by fin_cases i <;> fin_cases j <;> simp [Sbar, cBar, dBar]⟩
  have hdetBar :
      (systemJacobian (extractSubexprDAE F Finset.univ Fbar ψ) cBar dBar 0 0).det ≠ 0 := by
    let eqv : Option (Fin 2) ≃ Fin 3 :=
      { toFun := fun o ↦ match o with | none => 2 | some 0 => 0 | some 1 => 1
        invFun := fun k ↦ match k with | 0 => some 0 | 1 => some 1 | 2 => none
        left_inv := fun o ↦ by cases o with | none => rfl | some i => fin_cases i <;> rfl
        right_inv := fun k ↦ by fin_cases k <;> rfl }
    rw [← Matrix.det_reindex_self eqv, Matrix.det_fin_three]
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, eqv, systemJacobian_apply, cBar, dBar,
      partialJet_def, Fbar, ψ]
  exact ⟨F, S, Fbar, ψ, Sbar, hF_sig, htS.sigVal_ne_bot, hnot_am,
    fun r _ _ _ ↦ by fin_cases r <;> rfl, hcompat,
    cBar, dBar, isSAmenableWith_iff_isFeasibleOffsets.mpr ⟨hSbar_sig, hvBar, hdetBar⟩⟩

end Papers.arxiv_2503_21078
