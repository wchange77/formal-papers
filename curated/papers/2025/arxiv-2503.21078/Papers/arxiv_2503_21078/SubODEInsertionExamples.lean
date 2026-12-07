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

public import Papers.arxiv_2503_21078.SubODEInsertion
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Counterexample to Unadjusted `m ≥ 2` Offsets and Non-Lipschitz Sub-ODE Branching

Concrete examples and counterexamples for Section 3.4 of Nedialkov and
Pryce, *Sub-ODEs Simplify Taylor Series Algorithms for Ordinary Differential Equations*
(`arXiv:2503.21078v1`), under standard Lean axioms:

1. **Counterexample to unadjusted `m ≥ 2` offset validity** (proof of Theorem 3.6(ii), line 1309):
   a `Fin 3` `(cos, sin)` DAE (`m = 2`) where normalized tight offsets `(c*, d*)` of `Σ*` (and, on
   a companion `Fin 3` signature matrix, even the unique canonical offsets of `Σ*`) violate
   `IsFeasibleOffsets` on `Σ̄` (`not_isFeasibleOffsets_insertSubODESig_of_diffMultiSig`).
2. **Non-Lipschitz sub-ODE branching** (`\label{eq:insertex1}`, lines 1323–1369): inserting
   `v' = (v^2)^{1/3}` for `g(u) = u^3 / 27` into `y' = t^3 / 27, y(0) = 0` introduces the spurious
   zero solution and a continuum of delayed branching solutions `delayedCubeTraj t*` (`t* > 0`) all
   satisfying the built-in initial value `v(0) = g(0) = 0`
   (`cubeInsertDAE_multiple_global_solutions`).

## Main declarations

* `m = 2` `(cos, sin)` offset counterexample:
  `Papers.arxiv_2503_21078.cosSinInsertDAE`, `Papers.arxiv_2503_21078.cosSinInsertSig`,
  `Papers.arxiv_2503_21078.cosSinCanonicalCounterexampleSig`,
  `Papers.arxiv_2503_21078.not_isFeasibleOffsets_insertSubODESig_of_diffMultiSig`.
* Non-Lipschitz sub-ODE branching:
  `Papers.arxiv_2503_21078.cubeInsertBase`, `Papers.arxiv_2503_21078.cubeInsertField`,
  `Papers.arxiv_2503_21078.isSubODEGenerator_cubeInsertBase`,
  `Papers.arxiv_2503_21078.not_exists_lipschitz_cubeInsertField`,
  `Papers.arxiv_2503_21078.cubicIVP_iff_quartic`,
  `Papers.arxiv_2503_21078.cubeInsertDAE`, `Papers.arxiv_2503_21078.delayedCubeTraj`,
  `Papers.arxiv_2503_21078.cubeInsertDAE_multiple_global_solutions`.

## Source correspondence

From `TaylorSeries.tex` (`arXiv:2503.21078v1`):

* Proof of Theorem 3.6(ii), line 1309: `cosSinInsertDAE`, `cosSinInsertSig`,
  `cosSinCanonicalCounterexampleSig`, `not_isFeasibleOffsets_insertSubODESig_of_diffMultiSig`.
* Example `\label{eq:insertex1}` (lines 1323–1369): `cubeInsertBase`, `cubeInsertField`,
  `isSubODEGenerator_cubeInsertBase`, `not_exists_lipschitz_cubeInsertField`,
  `cubicIVP_iff_quartic`, `cubeInsertDAE`, `delayedCubeTraj`,
  `cubeInsertDAE_multiple_global_solutions`.

## Formalization Notes

* Proof of Theorem 3.6(ii) (`TaylorSeries.tex`, line 1309, `arXiv:2503.21078v1`): disproved for
  unadjusted `m ≥ 2` tight and canonical offsets of `Σ*` in
  `not_isFeasibleOffsets_insertSubODESig_of_diffMultiSig` (repaired via
  `SubODEInsertionAmenability.adjustSubODEOffsets`).
-/

public section

open scoped Topology NNReal

namespace Papers.arxiv_2503_21078

open NumericalAnalysis

/-! ### Part 1: Counterexample to unadjusted `m ≥ 2` offsets -/

section CosSinOffsetCounterexample

/-- Concrete `Fin 3` `(cos, sin)` jet DAE (`F 0 = v₁ - cos u`, `F 1 = v₂ - sin u`,
`F 2 = v₁'' + v₂ - t`) illustrating vector sub-ODE insertion for `m = 2`. -/
noncomputable def cosSinInsertDAE (i : Fin 3) (t : ℝ) (X : Fin 3 → ℕ → ℝ) : ℝ :=
  match i with
  | 0 => X 1 0 - Real.cos (X 0 0)
  | 1 => X 2 0 - Real.sin (X 0 0)
  | 2 => X 1 2 + X 2 0 - t
theorem cosSinInsertDAE_def (i : Fin 3) (t : ℝ) (X : Fin 3 → ℕ → ℝ) :
    cosSinInsertDAE i t X =
      match i with
      | 0 => X 1 0 - Real.cos (X 0 0)
      | 1 => X 2 0 - Real.sin (X 0 0)
      | 2 => X 1 2 + X 2 0 - t := by rfl

/-- Signature matrix `S` of `cosSinInsertDAE`: row `0` is `[0, 0, ⊥]`, row `1` is `[0, ⊥, 0]`, and
row `2` is `[⊥, 2, 0]`. -/
def cosSinInsertSig : Matrix (Fin 3) (Fin 3) (WithBot ℤ) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0 | 0, 1 => 0
    | 1, 0 => 0 | 1, 2 => 0
    | 2, 1 => 2 | 2, 2 => 0
    | _, _ => ⊥
theorem cosSinInsertSig_def : cosSinInsertSig = Matrix.of fun (i j : Fin 3) ↦
    match i, j with
    | 0, 0 => 0 | 0, 1 => 0
    | 1, 0 => 0 | 1, 2 => 0
    | 2, 1 => 2 | 2, 2 => 0
    | _, _ => ⊥ := by rfl

/-- Variant `Fin 3` signature matrix whose row `2` is `[3, 4, ⊥]` (`u''' + v₁'''' - t = 0`), for
which even the unique canonical offsets of `Σ*` fail feasibility for `Σ̄`. -/
def cosSinCanonicalCounterexampleSig : Matrix (Fin 3) (Fin 3) (WithBot ℤ) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0 | 0, 1 => 0
    | 1, 0 => 0 | 1, 2 => 0
    | 2, 0 => 3 | 2, 1 => 4
    | _, _ => ⊥
theorem cosSinCanonicalCounterexampleSig_def :
    cosSinCanonicalCounterexampleSig = Matrix.of fun (i j : Fin 3) ↦
      match i, j with
      | 0, 0 => 0 | 0, 1 => 0
      | 1, 0 => 0 | 1, 2 => 0
      | 2, 0 => 3 | 2, 1 => 4
      | _, _ => ⊥ := by rfl

/-- **Disproof of unadjusted `m ≥ 2` offset validity.** For the `Fin 3` `(cos, sin)` DAE
`cosSinInsertDAE` (`m = 2`), `c = ![2, 0, 0], d = ![2, 2, 0]` are normalized tight offsets with
`IsSAmenableWith` at `u = π / 2` (`t = 1`), and differentiating rows `0, 1` yields normalized tight
offsets `c* = ![2, 0, 1], d* = ![3, 3, 1]` of `Σ*` that fail `IsFeasibleOffsets` for `Σ̄`
(`d* 2 - c* 0 = -1 < 0 = Σ̄ 0 2`); moreover, for `cosSinCanonicalCounterexampleSig`, even the unique
canonical offset pair `(![2, 0, 0], ![3, 4, 1])` of `Σ*` fails `IsFeasibleOffsets` for `Σ̄`. -/
theorem not_isFeasibleOffsets_insertSubODESig_of_diffMultiSig :
    let subEq : Fin 2 → Fin 3 := Fin.castSucc
    let vIdx : Fin 2 → Fin 3 := Fin.succ
    let c : Fin 3 → ℤ := ![2, 0, 0]
    let d : Fin 3 → ℤ := ![2, 2, 0]
    let cStar : Fin 3 → ℤ := ![2, 0, 1]
    let dStar : Fin 3 → ℤ := ![3, 3, 1]
    let X₀ : Fin 3 → ℕ → ℝ := jetProlong (fun _ ↦ ![Real.pi / 2, 0, 1]) 1
    IsNormalizedOffsets c ∧ IsTightOffsets cosSinInsertSig c d ∧
      (∀ i, cosSinInsertDAE i 1 X₀ = 0) ∧
      IsSAmenableWith cosSinInsertDAE cosSinInsertSig c d 1 X₀ ∧
      normalizeOffsets (fun i ↦ c i - (subODEIndicator subEq i : ℤ)) d = (cStar, dStar) ∧
      IsNormalizedOffsets cStar ∧
      IsTightOffsets (diffMultiSig (subODEIndicator subEq) cosSinInsertSig) cStar dStar ∧
      ¬ IsFeasibleOffsets (insertSubODESig cosSinInsertSig subEq 0 vIdx) cStar dStar ∧
      IsCanonicalOffsets
        (diffMultiSig (subODEIndicator subEq) cosSinCanonicalCounterexampleSig)
        (![2, 0, 0]) (![3, 4, 1]) ∧
      ¬ IsFeasibleOffsets
        (insertSubODESig cosSinCanonicalCounterexampleSig subEq 0 vIdx)
        (![2, 0, 0]) (![3, 4, 1]) := by
  intro subEq vIdx c d cStar dStar X₀
  have hnorm_c : IsNormalizedOffsets c :=
    ⟨fun i ↦ by fin_cases i <;> simp [c], fun _ ↦ ⟨1, rfl⟩⟩
  have hfeas_c : IsFeasibleOffsets cosSinInsertSig c d :=
    ⟨hnorm_c.1, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [cosSinInsertSig, c, d]⟩
  let σ₀ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hσ0 : σ₀ 0 = 0 := by decide
  have hσ1 : σ₀ 1 = 2 := by decide
  have hσ2 : σ₀ 2 = 1 := by decide
  have ht_c : IsTightOffsets cosSinInsertSig c d :=
    (isHighestValTransversal_and_isTightOffsets_of_forall_eq hfeas_c (σ := σ₀) fun i ↦ by
      fin_cases i <;> simp [cosSinInsertSig, c, d, hσ0, hσ1, hσ2]).2
  have hsol_X₀ : ∀ i, cosSinInsertDAE i 1 X₀ = 0 := by
    intro i; fin_cases i
    · simp [cosSinInsertDAE, X₀, jetProlong_zero]
    · simp [cosSinInsertDAE, X₀, jetProlong_zero]
    · have hd2 : jetProlong (fun _ : ℝ ↦ ![Real.pi / 2, 0, 1]) 1 1 2 = 0 := by
        simp [jetProlong_succ, jetProlong_zero]
      simp [cosSinInsertDAE, X₀, hd2, jetProlong_zero]
  have hsig_F : HasSignatureBound cosSinInsertDAE cosSinInsertSig := by
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [cosSinInsertSig],
      fun i j ord hlt s Y w ↦ ?_⟩
    fin_cases i <;> fin_cases j
    · have h0 : (0 : ℕ) ≠ ord := by
        have := WithBot.coe_lt_coe.mp (by simpa [cosSinInsertSig] using hlt); omega
      simp [cosSinInsertDAE, updateJet_ne_ord h0]
    · have h0 : (0 : ℕ) ≠ ord := by
        have := WithBot.coe_lt_coe.mp (by simpa [cosSinInsertSig] using hlt); omega
      simp [cosSinInsertDAE, updateJet_ne_ord h0]
    · simp [cosSinInsertDAE]
    · have h0 : (0 : ℕ) ≠ ord := by
        have := WithBot.coe_lt_coe.mp (by simpa [cosSinInsertSig] using hlt); omega
      simp [cosSinInsertDAE, updateJet_ne_ord h0]
    · simp [cosSinInsertDAE]
    · have h0 : (0 : ℕ) ≠ ord := by
        have := WithBot.coe_lt_coe.mp (by simpa [cosSinInsertSig] using hlt); omega
      simp [cosSinInsertDAE, updateJet_ne_ord h0]
    · simp [cosSinInsertDAE]
    · have h2 : (2 : ℕ) ≠ ord := by
        have hlt2 : ((2 : ℤ) : WithBot ℤ) < ((ord : ℤ) : WithBot ℤ) := by
          simpa [cosSinInsertSig] using hlt
        have := WithBot.coe_lt_coe.mp hlt2; omega
      simp [cosSinInsertDAE, updateJet_ne_ord h2]
    · have h0 : (0 : ℕ) ≠ ord := by
        have := WithBot.coe_lt_coe.mp (by simpa [cosSinInsertSig] using hlt); omega
      simp [cosSinInsertDAE, updateJet_ne_ord h0]
  have hdet_F : (systemJacobian cosSinInsertDAE c d 1 X₀).det ≠ 0 := by
    rw [Matrix.det_fin_three]
    have h00 : systemJacobian cosSinInsertDAE c d 1 X₀ 0 0 = 1 := by
      have hdc : d 0 - c 0 = 0 := rfl
      rw [systemJacobian_apply, hdc]
      simp only [le_refl, ↓reduceIte, Int.toNat_zero, partialJet_def]
      have hd : HasDerivAt (fun w ↦ cosSinInsertDAE 0 1 (updateJet X₀ 0 0 w))
          (0 - -Real.sin (X₀ 0 0)) (X₀ 0 0) :=
        ((hasDerivAt_const (X₀ 0 0) (X₀ 1 0)).sub
          (Real.hasDerivAt_cos (X₀ 0 0))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun w ↦ by simp [cosSinInsertDAE])
      rw [hd.deriv]; simp [X₀, jetProlong_zero]
    have h02 : systemJacobian cosSinInsertDAE c d 1 X₀ 0 2 = 0 := by
      simp [systemJacobian_apply, c, d]
    have h12 : systemJacobian cosSinInsertDAE c d 1 X₀ 1 2 = 1 := by
      have hdc : d 2 - c 1 = 0 := rfl
      rw [systemJacobian_apply, hdc]
      simp only [le_refl, ↓reduceIte, Int.toNat_zero, partialJet_def]
      have hfun : (fun w ↦ cosSinInsertDAE 1 1 (updateJet X₀ 2 0 w)) =
          fun w ↦ w - Real.sin (X₀ 0 0) := by
        ext w; simp [cosSinInsertDAE]
      rw [hfun, ((hasDerivAt_id' _).sub_const _).deriv]
    have h21 : systemJacobian cosSinInsertDAE c d 1 X₀ 2 1 = 1 := by
      have hdc : d 1 - c 2 = 2 := rfl
      rw [systemJacobian_apply, hdc]
      change deriv (fun w ↦ cosSinInsertDAE 2 1 (updateJet X₀ 1 2 w)) (X₀ 1 2) = 1
      have hfun : (fun w ↦ cosSinInsertDAE 2 1 (updateJet X₀ 1 2 w)) =
          fun w ↦ w + X₀ 2 0 - 1 := by
        ext w; simp [cosSinInsertDAE]
      rw [hfun]
      have hd := ((hasDerivAt_id' (X₀ 1 2)).add_const (X₀ 2 0)).sub_const (1 : ℝ)
      rw [hd.deriv]
    have h10 : systemJacobian cosSinInsertDAE c d 1 X₀ 1 0 = 0 :=
      systemJacobian_eq_zero_of_lt hsig_F (by dsimp [cosSinInsertSig, c, d]; decide) 1 X₀
    have h11 : systemJacobian cosSinInsertDAE c d 1 X₀ 1 1 = 0 :=
      systemJacobian_eq_zero_of_lt hsig_F (by dsimp [cosSinInsertSig, c, d]; decide) 1 X₀
    have h20 : systemJacobian cosSinInsertDAE c d 1 X₀ 2 0 = 0 :=
      systemJacobian_eq_zero_of_lt hsig_F (by dsimp [cosSinInsertSig, c, d]; decide) 1 X₀
    rw [h00, h02, h12, h21, h10, h11, h20]; norm_num
  have hnorm_eq :
      normalizeOffsets (fun i ↦ c i - (subODEIndicator subEq i : ℤ)) d = (cStar, dStar) := by
    have hle1 : Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin 3 ↦ c i - (subODEIndicator subEq i : ℤ)) ≤ -1 := by
      have hmem := Finset.inf'_le (fun i : Fin 3 ↦ c i - (subODEIndicator subEq i : ℤ))
        (Finset.mem_univ (1 : Fin 3))
      have hval : c 1 - (subODEIndicator subEq 1 : ℤ) = -1 := by
        simp [c, subEq, subODEIndicator_def]
      exact hval ▸ hmem
    have hge1 : -1 ≤ Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin 3 ↦ c i - (subODEIndicator subEq i : ℤ)) :=
      Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ by
        fin_cases i <;> simp [c, subEq, subODEIndicator_def]
    have hinf := le_antisymm hle1 hge1
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · rw [normalizeOffsets_fst_apply, hinf]
      fin_cases i <;> simp [c, cStar, subEq, subODEIndicator_def]
    · rw [normalizeOffsets_snd_apply, hinf]
      fin_cases i <;> simp [d, dStar]
  have hnorm_cStar : IsNormalizedOffsets cStar :=
    ⟨fun i ↦ by fin_cases i <;> simp [cStar], fun _ ↦ ⟨1, rfl⟩⟩
  have hfeas_star :
      IsFeasibleOffsets (diffMultiSig (subODEIndicator subEq) cosSinInsertSig) cStar dStar :=
    ⟨hnorm_cStar.1, fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [diffMultiSig_apply, cosSinInsertSig, cStar, dStar, subEq, subODEIndicator_def]⟩
  have ht_star :
      IsTightOffsets (diffMultiSig (subODEIndicator subEq) cosSinInsertSig) cStar dStar :=
    (isHighestValTransversal_and_isTightOffsets_of_forall_eq hfeas_star (σ := σ₀) fun i ↦ by
      fin_cases i <;>
        simp [diffMultiSig_apply, cosSinInsertSig, cStar, dStar, hσ0, hσ1, hσ2, subEq,
          subODEIndicator_def]).2
  have hnot_bar : ¬ IsFeasibleOffsets (insertSubODESig cosSinInsertSig subEq 0 vIdx)
      cStar dStar := by
    intro hfeas
    have h02 := hfeas.entry_le 0 2
    have hent : insertSubODESig cosSinInsertSig subEq 0 vIdx 0 2 = 0 := by
      change insertSubODESig cosSinInsertSig subEq 0 vIdx (subEq 0) (vIdx 1) = 0
      rw [insertSubODESig_subEq _ (Fin.castSucc_injective 2)]; simp [vIdx]
    rw [hent] at h02
    have hz : (0 : ℤ) ≤ dStar 2 - cStar 0 := WithBot.coe_le_coe.mp h02
    simp [cStar, dStar] at hz
  let S2Star := diffMultiSig (subODEIndicator subEq) cosSinCanonicalCounterexampleSig
  have hfeas_can : IsFeasibleOffsets S2Star (![2, 0, 0]) (![3, 4, 1]) :=
    ⟨fun i ↦ by fin_cases i <;> simp,
      fun i j ↦ by
        fin_cases i <;> fin_cases j <;>
          simp [S2Star, diffMultiSig_apply, cosSinCanonicalCounterexampleSig, subEq,
            subODEIndicator_def]⟩
  obtain ⟨hhvt_can, ht_can⟩ :=
    isHighestValTransversal_and_isTightOffsets_of_forall_eq hfeas_can (σ := σ₀) fun i ↦ by
      fin_cases i <;>
        simp [S2Star, diffMultiSig_apply, cosSinCanonicalCounterexampleSig, hσ0, hσ1, hσ2, subEq,
          subODEIndicator_def]
  have hcan_S2 : IsCanonicalOffsets S2Star (![2, 0, 0]) (![3, 4, 1]) := by
    refine ⟨ht_can, fun c' d' ht' ↦ ?_⟩
    have hsl := (isTightOffsets_and_isHighestValTransversal_iff ht'.1 hhvt_can).mp ht'
    have hs0 : d' 0 - c' 0 = 1 := by
      have h := hsl 0; rw [hσ0] at h
      exact WithBot.coe_inj.mp (by
        simpa [S2Star, diffMultiSig_apply, cosSinCanonicalCounterexampleSig, subEq,
          subODEIndicator_def] using h.symm)
    have hs1 : d' 2 - c' 1 = 1 := by
      have h := hsl 1; rw [hσ1] at h
      exact WithBot.coe_inj.mp (by
        simpa [S2Star, diffMultiSig_apply, cosSinCanonicalCounterexampleSig, subEq,
          subODEIndicator_def] using h.symm)
    have hs2 : d' 1 - c' 2 = 4 := by
      have h := hsl 2; rw [hσ2] at h
      exact WithBot.coe_inj.mp (by
        simpa [S2Star, diffMultiSig_apply, cosSinCanonicalCounterexampleSig, subEq,
          subODEIndicator_def] using h.symm)
    have he20 : 3 ≤ d' 0 - c' 2 :=
      WithBot.coe_le_coe.mp (by simpa [S2Star, diffMultiSig_apply,
        cosSinCanonicalCounterexampleSig, subEq, subODEIndicator_def] using ht'.1.entry_le 2 0)
    have hc1_0 := ht'.1.nonneg_c 1
    have hc2_0 := ht'.1.nonneg_c 2
    exact ⟨fun i ↦ by fin_cases i <;> simp <;> omega,
      fun j ↦ by fin_cases j <;> simp <;> omega⟩
  have hnot_can_bar :
      ¬ IsFeasibleOffsets (insertSubODESig cosSinCanonicalCounterexampleSig subEq 0 vIdx)
        (![2, 0, 0]) (![3, 4, 1]) := by
    intro hfeas
    have h02 := hfeas.entry_le 0 2
    have hent : insertSubODESig cosSinCanonicalCounterexampleSig subEq 0 vIdx 0 2 = 0 := by
      change insertSubODESig cosSinCanonicalCounterexampleSig subEq 0 vIdx (subEq 0) (vIdx 1) = 0
      rw [insertSubODESig_subEq _ (Fin.castSucc_injective 2)]; simp [vIdx]
    rw [hent] at h02
    have hz : (0 : ℤ) ≤ (![3, 4, 1] : Fin 3 → ℤ) 2 - (![2, 0, 0] : Fin 3 → ℤ) 0 :=
      WithBot.coe_le_coe.mp h02
    simp at hz
  exact ⟨hnorm_c, ht_c, hsol_X₀, ⟨hsig_F, ht_c, hdet_F⟩, hnorm_eq, hnorm_cStar, ht_star,
    hnot_bar, hcan_S2, hnot_can_bar⟩

end CosSinOffsetCounterexample

/-! ### Part 2: Non-Lipschitz sub-ODE branching -/

section NonLipschitzExample

/-- Smooth cubic base function `g(u) = u ^ 3 / 27`. -/
noncomputable def cubeInsertBase (u : ℝ) : ℝ := u ^ 3 / 27
theorem cubeInsertBase_def (u : ℝ) : cubeInsertBase u = u ^ 3 / 27 := by rfl
@[simp, grind =] theorem cubeInsertBase_apply (u : ℝ) : cubeInsertBase u = u ^ 3 / 27 := by rfl

/-- Non-Lipschitz fractional-power sub-ODE field `h(u, v) = (v ^ 2) ^ (1 / 3 : ℝ)`. -/
noncomputable def cubeInsertField (_u v : ℝ) : ℝ := (v ^ 2) ^ (1 / 3 : ℝ)
theorem cubeInsertField_def (u v : ℝ) : cubeInsertField u v = (v ^ 2) ^ (1 / 3 : ℝ) := by rfl
@[simp, grind =] theorem cubeInsertField_apply (u v : ℝ) :
    cubeInsertField u v = (v ^ 2) ^ (1 / 3 : ℝ) := by rfl

/-- `cubeInsertBase` (`u ↦ u ^ 3 / 27`) is a global sub-ODE generator for `cubeInsertField`
(`(u, v) ↦ (v ^ 2) ^ (1 / 3 : ℝ)`) across all `u ∈ Set.univ` (including `u ≤ 0`). -/
theorem isSubODEGenerator_cubeInsertBase :
    IsSubODEGenerator cubeInsertBase cubeInsertField Set.univ := by
  intro u _
  have hpow : ((u ^ 3 / 27 : ℝ) ^ 2) ^ (1 / 3 : ℝ) = u ^ 2 / 9 := by
    rw [show (u ^ 3 / 27 : ℝ) ^ 2 = (u ^ 2 / 9) ^ (3 : ℕ) by ring,
      ← Real.rpow_natCast_mul (by positivity : 0 ≤ u ^ 2 / 9) 3 (1 / 3 : ℝ)]
    norm_num
  refine (((hasDerivAt_pow 3 u).div_const 27).congr_deriv ?_)
  rw [cubeInsertField_apply, cubeInsertBase_apply, hpow]; ring

/-- `v ↦ (v ^ 2) ^ (1 / 3 : ℝ)` fails to be Lipschitz on `Set.Ioo (-δ) δ` for every `δ > 0`. -/
theorem not_exists_lipschitz_cubeInsertField {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ K : ℝ≥0, ∀ v ∈ Set.Ioo (-δ) δ,
      |(v ^ 2) ^ (1 / 3 : ℝ) - ((0 : ℝ) ^ 2) ^ (1 / 3 : ℝ)| ≤ (K : ℝ) * |v - 0| := by
  rintro ⟨K, hK⟩
  let c : ℝ := min (min δ 1 / 2) (1 / ((K : ℝ) + 2))
  have hc_pos : 0 < c := lt_min (half_pos (lt_min hδ zero_lt_one))
    (one_div_pos.mpr (by positivity))
  have hc_lt_one : c < 1 :=
    (min_le_left _ _).trans_lt ((half_lt_self (lt_min hδ zero_lt_one)).trans_le (min_le_right _ _))
  have hc_lt_δ : c < δ :=
    (min_le_left _ _).trans_lt ((half_lt_self (lt_min hδ zero_lt_one)).trans_le (min_le_left _ _))
  have hv_pos : 0 < c ^ 3 := pow_pos hc_pos 3
  have hv_lt_c : c ^ 3 ≤ c := by nlinarith [sq_nonneg c]
  have hv_mem : c ^ 3 ∈ Set.Ioo (-δ) δ := ⟨by linarith, hv_lt_c.trans_lt hc_lt_δ⟩
  have hval : (((c ^ 3) ^ 2 : ℝ) ^ (1 / 3 : ℝ)) = c ^ 2 := by
    rw [show ((c ^ 3 : ℝ) ^ 2) = (c ^ 2) ^ (3 : ℕ) by ring,
      ← Real.rpow_natCast_mul (sq_nonneg c) 3 (1 / 3 : ℝ)]
    norm_num
  have h0 : (((0 : ℝ) ^ 2) ^ (1 / 3 : ℝ)) = 0 := by norm_num
  have hineq := hK (c ^ 3) hv_mem
  rw [hval, h0, sub_zero, sub_zero, abs_of_nonneg (sq_nonneg c), abs_of_pos hv_pos] at hineq
  have h1 : 1 ≤ (K : ℝ) * c := by nlinarith [pow_pos hc_pos 2]
  have h2 : c ≤ 1 / ((K : ℝ) + 2) := min_le_right _ _
  have hK_nn : 0 ≤ (K : ℝ) := K.2
  have h3 : (K : ℝ) * c < 1 := by
    have hmul : (K : ℝ) * c ≤ (K : ℝ) * (1 / ((K : ℝ) + 2)) :=
      mul_le_mul_of_nonneg_left h2 hK_nn
    have hlt : (K : ℝ) * (1 / ((K : ℝ) + 2)) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]; linarith
    exact hmul.trans_lt hlt
  linarith

/-- The original scalar IVP `y' = t ^ 3 / 27, y 0 = 0` on `ℝ` has the unique global solution
`y(t) = t ^ 4 / 108`. -/
theorem cubicIVP_iff_quartic (y : ℝ → ℝ) :
    ((∀ t, HasDerivAt y (t ^ 3 / 27) t) ∧ y 0 = 0) ↔ y = fun t ↦ t ^ 4 / 108 := by
  constructor
  · rintro ⟨hder, hy0⟩
    have hdiff_zero : ∀ t, HasDerivAt (fun s ↦ y s - s ^ 4 / 108) 0 t := fun t ↦ by
      have hq : HasDerivAt (fun s : ℝ ↦ s ^ 4 / 108) (t ^ 3 / 27) t :=
        ((hasDerivAt_pow 4 t).div_const 108).congr_deriv (by ring)
      exact (((hder t).sub hq).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (sub_self _)
    have hconst := is_const_of_deriv_eq_zero
      (fun t ↦ (hdiff_zero t).differentiableAt) (fun t ↦ (hdiff_zero t).deriv)
    ext t
    have ht0 := hconst t 0
    simp only [hy0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      sub_zero] at ht0
    linarith
  · rintro rfl
    exact ⟨fun t ↦ ((hasDerivAt_pow 4 t).div_const 108).congr_deriv (by ring), by norm_num⟩

/-- Inserted 2-variable DAE `v' - (v ^ 2) ^ (1 / 3) = 0`, `y' - v = 0` in state `(v, y)`. -/
noncomputable def cubeInsertDAE (i : Fin 2) (_t : ℝ) (X : Fin 2 → ℕ → ℝ) : ℝ :=
  if i = 0 then X 0 1 - (X 0 0 ^ 2) ^ (1 / 3 : ℝ) else X 1 1 - X 0 0
theorem cubeInsertDAE_def (i : Fin 2) (t : ℝ) (X : Fin 2 → ℕ → ℝ) :
    cubeInsertDAE i t X =
      if i = 0 then X 0 1 - (X 0 0 ^ 2) ^ (1 / 3 : ℝ) else X 1 1 - X 0 0 := by rfl

/-- Delayed branching trajectory `(v_{t*}, y_{t*})` remaining `0` up to `t*` and following
`((t - t*) ^ 3 / 27, (t - t*) ^ 4 / 108)` for `t > t*`. -/
noncomputable def delayedCubeTraj (tStar t : ℝ) (j : Fin 2) : ℝ :=
  if j = 0 then
    if t ≤ tStar then 0 else (t - tStar) ^ 3 / 27
  else
    if t ≤ tStar then 0 else (t - tStar) ^ 4 / 108
theorem delayedCubeTraj_def (tStar t : ℝ) (j : Fin 2) :
    delayedCubeTraj tStar t j =
      if j = 0 then (if t ≤ tStar then 0 else (t - tStar) ^ 3 / 27)
      else (if t ≤ tStar then 0 else (t - tStar) ^ 4 / 108) := by rfl

/-- **Spurious global solutions of the inserted non-Lipschitz sub-ODE DAE.** Both the true
trajectory `(t ↦ t ^ 3 / 27, t ↦ t ^ 4 / 108)`, the identically zero trajectory `(0, 0)`, and for
every `t* > 0` the delayed branch `delayedCubeTraj t*` are global differentiable solutions of
`cubeInsertDAE = 0` on `Set.univ` satisfying the built-in initial value `v 0 = cubeInsertBase 0 = 0`
and `y 0 = 0`. -/
theorem cubeInsertDAE_multiple_global_solutions :
    let xTrue : ℝ → Fin 2 → ℝ := fun t j ↦ if j = 0 then t ^ 3 / 27 else t ^ 4 / 108
    let xZero : ℝ → Fin 2 → ℝ := 0
    ((∀ t j, DifferentiableAt ℝ (fun s ↦ xTrue s j) t) ∧
      IsJetDAESolutionOn cubeInsertDAE xTrue Set.univ ∧
      xTrue 0 0 = cubeInsertBase 0 ∧ xTrue 0 1 = 0) ∧
    ((∀ t j, DifferentiableAt ℝ (fun s ↦ xZero s j) t) ∧
      IsJetDAESolutionOn cubeInsertDAE xZero Set.univ ∧
      xZero 0 0 = cubeInsertBase 0 ∧ xZero 0 1 = 0 ∧ xTrue ≠ xZero) ∧
    ∀ tStar > (0 : ℝ),
      (∀ t j, DifferentiableAt ℝ (fun s ↦ delayedCubeTraj tStar s j) t) ∧
      IsJetDAESolutionOn cubeInsertDAE (delayedCubeTraj tStar) Set.univ ∧
      delayedCubeTraj tStar 0 0 = cubeInsertBase 0 ∧ delayedCubeTraj tStar 0 1 = 0 := by
  intro xTrue xZero
  have hgen := isSubODEGenerator_cubeInsertBase
  have htrue_v : ∀ t, HasDerivAt (fun s ↦ xTrue s 0) (((xTrue t 0) ^ 2) ^ (1 / 3 : ℝ)) t :=
    fun t ↦ hgen t (Set.mem_univ t)
  have htrue_y : ∀ t, HasDerivAt (fun s ↦ xTrue s 1) (xTrue t 0) t :=
    fun t ↦ ((hasDerivAt_pow 4 t).div_const 108).congr_deriv (by simp [xTrue]; ring)
  have htrue_all : (∀ t j, DifferentiableAt ℝ (fun s ↦ xTrue s j) t) ∧
      IsJetDAESolutionOn cubeInsertDAE xTrue Set.univ ∧
      xTrue 0 0 = cubeInsertBase 0 ∧ xTrue 0 1 = 0 := by
    refine ⟨fun t j ↦ by
        fin_cases j <;> [exact (htrue_v t).differentiableAt; exact (htrue_y t).differentiableAt],
      fun t _ i ↦ ?_, by simp [xTrue, cubeInsertBase], by simp [xTrue]⟩
    fin_cases i
    · simpa [cubeInsertDAE, jetProlong_succ, jetProlong_zero, sub_eq_zero] using (htrue_v t).deriv
    · simpa [cubeInsertDAE, jetProlong_succ, jetProlong_zero, sub_eq_zero] using (htrue_y t).deriv
  have hzero_all : (∀ t j, DifferentiableAt ℝ (fun s ↦ xZero s j) t) ∧
      IsJetDAESolutionOn cubeInsertDAE xZero Set.univ ∧
      xZero 0 0 = cubeInsertBase 0 ∧ xZero 0 1 = 0 ∧ xTrue ≠ xZero := by
    refine ⟨fun _ _ ↦ differentiableAt_const 0, fun t _ i ↦ ?_,
      by simp [xZero, cubeInsertBase], rfl, fun heq ↦ ?_⟩
    · fin_cases i <;> simp [cubeInsertDAE, xZero, jetProlong_succ, jetProlong_zero]
    · have h1 := congrFun (congrFun heq 3) 0
      simp [xTrue, xZero] at h1
  refine ⟨htrue_all, hzero_all, fun tStar htStar ↦ ?_⟩
  have hdel_v : ∀ t, HasDerivAt (fun s ↦ delayedCubeTraj tStar s 0)
      (((delayedCubeTraj tStar t 0) ^ 2) ^ (1 / 3 : ℝ)) t := by
    intro t
    rcases lt_trichotomy t tStar with hlt | heq | hgt
    · have hev : (fun s ↦ delayedCubeTraj tStar s 0) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
        (gt_mem_nhds hlt).mono fun s hs ↦ by simp [delayedCubeTraj, hs.le]
      have h0 : (((delayedCubeTraj tStar t 0) ^ 2) ^ (1 / 3 : ℝ)) = 0 := by
        simp [delayedCubeTraj, hlt.le]
      rw [h0]; exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    · subst t
      have h0 : (((delayedCubeTraj tStar tStar 0) ^ 2) ^ (1 / 3 : ℝ)) = 0 := by
        simp [delayedCubeTraj]
      rw [h0, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := tStar)]
      refine HasDerivWithinAt.union ?_ ?_
      · exact (hasDerivWithinAt_const tStar (Set.Iic tStar) (0 : ℝ)).congr
          (fun s hs ↦ by simp [delayedCubeTraj, Set.mem_Iic.mp hs]) (by simp [delayedCubeTraj])
      · have hcub : HasDerivAt (fun s : ℝ ↦ (s - tStar) ^ 3 / 27) 0 tStar :=
          ((((hasDerivAt_id' tStar).sub_const tStar).pow 3).div_const 27).congr_deriv (by ring)
        exact hcub.hasDerivWithinAt.congr (fun s hs ↦ by
          rcases lt_or_eq_of_le (Set.mem_Ici.mp hs) with hgt | rfl
          · simp [delayedCubeTraj, not_le.mpr hgt]
          · simp [delayedCubeTraj]) (by simp [delayedCubeTraj])
    · have hev : (fun s ↦ delayedCubeTraj tStar s 0) =ᶠ[𝓝 t]
          (cubeInsertBase ∘ fun s ↦ s - tStar) :=
        (lt_mem_nhds hgt).mono fun s hs ↦ by simp [delayedCubeTraj, not_le.mpr hs, cubeInsertBase]
      have hcomp : HasDerivAt (cubeInsertBase ∘ fun s ↦ s - tStar)
          (((delayedCubeTraj tStar t 0) ^ 2) ^ (1 / 3 : ℝ)) t :=
        ((hgen (t - tStar) (Set.mem_univ _)).scomp t
          ((hasDerivAt_id' t).sub_const tStar)).congr_deriv (by
            rw [one_smul, cubeInsertField_apply, delayedCubeTraj_def]
            simp [not_le.mpr hgt, cubeInsertBase])
      exact hcomp.congr_of_eventuallyEq hev
  have hdel_y : ∀ t, HasDerivAt (fun s ↦ delayedCubeTraj tStar s 1)
      (delayedCubeTraj tStar t 0) t := by
    intro t
    rcases lt_trichotomy t tStar with hlt | heq | hgt
    · have hev : (fun s ↦ delayedCubeTraj tStar s 1) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
        (gt_mem_nhds hlt).mono fun s hs ↦ by simp [delayedCubeTraj, hs.le]
      have h0 : delayedCubeTraj tStar t 0 = 0 := by simp [delayedCubeTraj, hlt.le]
      rw [h0]; exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    · subst t
      have h0 : delayedCubeTraj tStar tStar 0 = 0 := by simp [delayedCubeTraj]
      rw [h0, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := tStar)]
      refine HasDerivWithinAt.union ?_ ?_
      · exact (hasDerivWithinAt_const tStar (Set.Iic tStar) (0 : ℝ)).congr
          (fun s hs ↦ by simp [delayedCubeTraj, Set.mem_Iic.mp hs]) (by simp [delayedCubeTraj])
      · have hq : HasDerivAt (fun s : ℝ ↦ (s - tStar) ^ 4 / 108) 0 tStar :=
          ((((hasDerivAt_id' tStar).sub_const tStar).pow 4).div_const 108).congr_deriv (by ring)
        exact hq.hasDerivWithinAt.congr (fun s hs ↦ by
          rcases lt_or_eq_of_le (Set.mem_Ici.mp hs) with hgt | rfl
          · simp [delayedCubeTraj, not_le.mpr hgt]
          · simp [delayedCubeTraj]) (by simp [delayedCubeTraj])
    · have hev : (fun s ↦ delayedCubeTraj tStar s 1) =ᶠ[𝓝 t]
          fun s ↦ (s - tStar) ^ 4 / 108 :=
        (lt_mem_nhds hgt).mono fun s hs ↦ by simp [delayedCubeTraj, not_le.mpr hs]
      have hq : HasDerivAt (fun s : ℝ ↦ (s - tStar) ^ 4 / 108)
          (delayedCubeTraj tStar t 0) t :=
        ((((hasDerivAt_id' t).sub_const tStar).pow 4).div_const 108).congr_deriv
          (by simp [delayedCubeTraj, not_le.mpr hgt]; ring)
      exact hq.congr_of_eventuallyEq hev
  refine ⟨fun t j ↦ by
      fin_cases j <;> [exact (hdel_v t).differentiableAt; exact (hdel_y t).differentiableAt],
    fun t _ i ↦ ?_, by simp [delayedCubeTraj, htStar.le, cubeInsertBase],
    by simp [delayedCubeTraj, htStar.le]⟩
  fin_cases i
  · simpa [cubeInsertDAE, jetProlong_succ, jetProlong_zero, sub_eq_zero] using (hdel_v t).deriv
  · simpa [cubeInsertDAE, jetProlong_succ, jetProlong_zero, sub_eq_zero] using (hdel_y t).deriv

end NonLipschitzExample

end Papers.arxiv_2503_21078
