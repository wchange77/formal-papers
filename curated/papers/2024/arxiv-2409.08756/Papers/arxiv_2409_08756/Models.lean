module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Bubel, Jochen Schmid, Maximilian
   Carmesin, Volodymyr Kozachynskyi, Erik Esche, Michael Bortz, "Cubature-based uncertainty
   estimation for nonlinear regression models", arXiv:2409.08756 (v1),
   https://arxiv.org/abs/2409.08756. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Benchmark Regression Models, Experimental Designs, and Error Metrics

Formalization of the regression models, experimental designs, reference parameter values, and
benchmark error metrics from Bubel et al., "Cubature-based uncertainty estimation for nonlinear
regression models" (`arXiv:2409.08756v1`).

## Main declarations
- `Papers.arxiv_2409_08756.quadInputSpace`, `quadCorners`, `quadModel`,
  `IsOrthogonalCornerDesign`: generic quadratic model, corner domain, and orthogonal corner
  design condition (`Even n`, `2 ≤ n` for `0 < dx`).
- `fullFactorialDesign`, `replicateDesign`, `fractionalFactorialThreeFour`,
  `validationFactorialDesign`, `isOrthogonalCornerDesign_dim_two_counts`: explicit corner
  designs and the 2-dimensional classification showing equal corner counts (`4 ∣ n`).
- `univariateFactorialDesign`, `univariateEquidistantDesign`, `univariateThetaStar`,
  `multivariateBenchFactorial`, `multivariateBenchEquidistant`: univariate and bivariate
  benchmark designs and parameter values.
- `expGrowthModel`, `expThetaStar`: exponential growth benchmark model and parameter value.
- `nrtlTau`, `nrtlAlpha`, `nrtlG`, `nrtlDenom`, `nrtlActivityCoeff`, `nrtlModel`,
  `nrtlThetaStar`, `nrtlT1`, `nrtlT2`, `nrtlT3`, `nrtlFactorialDesign`,
  `nrtlEquidistantDesign`: binary NRTL activity-coefficient model, positivity, pure-component
  boundary identity, and benchmark designs.
- `localUncertaintyError`, `gridRmseUncertaintyError`, `paramEstimationError`: pointwise,
  grid-RMSE, and Euclidean parameter-estimation error metrics.

## Source correspondence
- `text.tex`, Sections 3.1 and 3.2 (`arXiv:2409.08756v1`).

## Formalization Notes
None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2409_08756

/-! ### Generic Quadratic Model and Orthogonal Corner Designs -/

/-- Input hypercube `[-1, 1]^{dx}` for the generic quadratic model. -/
def quadInputSpace (dx : ℕ) : Set (Fin dx → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1

/-- Set of corner points `{-1, 1}^{dx}` of the quadratic model input space. -/
def quadCorners (dx : ℕ) : Set (Fin dx → ℝ) :=
  Set.pi Set.univ fun _ ↦ ({-1, 1} : Set ℝ)

/-- Every corner point of the `dx`-cube lies in the input hypercube `[-1, 1]^{dx}`. -/
theorem quadCorners_subset_quadInputSpace (dx : ℕ) :
    quadCorners dx ⊆ quadInputSpace dx := by
  intro x hx k hk
  rcases hx k hk with h | h
  · rw [h]
    constructor <;> norm_num
  · rw [h]
    constructor <;> norm_num

/-- Separable generic quadratic regression model
`f(x, θ) = θ₀ + ∑ k, αₖ θₖ₊₁ xₖ + ∑ k, βₖ (θₖ₊₁² / 2) xₖ²`. -/
def quadModel {dx : ℕ} (α β : Fin dx → ℝ) (x : Fin dx → ℝ) (θ : Fin (dx + 1) → ℝ) : ℝ :=
  θ 0 + ∑ k : Fin dx, α k * θ k.succ * x k + ∑ k : Fin dx, β k * (θ k.succ ^ 2 / 2) * x k ^ 2

/-- Definitional equation for `quadModel` as a function of `(x, θ)`. -/
theorem quadModel_def {dx : ℕ} (α β : Fin dx → ℝ) :
    quadModel α β = fun x θ ↦
      θ 0 + ∑ k : Fin dx, α k * θ k.succ * x k +
        ∑ k : Fin dx, β k * (θ k.succ ^ 2 / 2) * x k ^ 2 :=
  rfl

/-- Evaluation rule for `quadModel`. -/
@[simp, grind =]
theorem quadModel_apply {dx : ℕ} (α β : Fin dx → ℝ) (x : Fin dx → ℝ)
    (θ : Fin (dx + 1) → ℝ) :
    quadModel α β x θ =
      θ 0 + ∑ k : Fin dx, α k * θ k.succ * x k +
        ∑ k : Fin dx, β k * (θ k.succ ^ 2 / 2) * x k ^ 2 :=
  rfl

/-- Joint `C^∞` smoothness of `quadModel α β` in `(x, θ)`. -/
theorem contDiff_quadModel {dx : ℕ} (α β : Fin dx → ℝ) :
    ContDiff ℝ ⊤ (fun p : (Fin dx → ℝ) × (Fin (dx + 1) → ℝ) ↦ quadModel α β p.1 p.2) := by
  have hx : ∀ k : Fin dx, ContDiff ℝ ⊤
      (fun p : (Fin dx → ℝ) × (Fin (dx + 1) → ℝ) ↦ p.1 k) :=
    fun k ↦ contDiff_pi.mp contDiff_fst k
  have hθ : ∀ j : Fin (dx + 1), ContDiff ℝ ⊤
      (fun p : (Fin dx → ℝ) × (Fin (dx + 1) → ℝ) ↦ p.2 j) :=
    fun j ↦ contDiff_pi.mp contDiff_snd j
  refine (((hθ 0).add (ContDiff.sum fun k _ ↦
    ((contDiff_const.mul (hθ k.succ)).mul (hx k)))).add ?_)
  exact ContDiff.sum fun k _ ↦
    (contDiff_const.mul (((hθ k.succ).pow 2).div_const 2)).mul ((hx k).pow 2)

/-- Smoothness of `quadModel α β x` in the parameter vector `θ`. -/
theorem contDiff_quadModel_param {dx : ℕ} (α β x : Fin dx → ℝ) :
    ContDiff ℝ ⊤ (quadModel α β x) :=
  (contDiff_quadModel α β).comp (contDiff_const.prodMk contDiff_id)

/-- Smoothness of `quadModel α β · θ` in the input vector `x`. -/
theorem contDiff_quadModel_input {dx : ℕ} (α β : Fin dx → ℝ) (θ : Fin (dx + 1) → ℝ) :
    ContDiff ℝ ⊤ (fun x ↦ quadModel α β x θ) :=
  (contDiff_quadModel α β).comp (contDiff_id.prodMk contDiff_const)

/-- Orthogonal corner design condition: every point lies in `{-1, 1}^{dx}`, has zero mean,
and has covariance matrix `n · I_{dx}`. -/
def IsOrthogonalCornerDesign {n dx : ℕ} (xDesign : Fin n → Fin dx → ℝ) : Prop :=
  (∀ i k, xDesign i k = -1 ∨ xDesign i k = 1) ∧
  (∀ k, ∑ i : Fin n, xDesign i k = 0) ∧
  (∀ k l : Fin dx, ∑ i : Fin n, xDesign i k * xDesign i l = if k = l then (n : ℝ) else 0)

/-- Characterization of `IsOrthogonalCornerDesign`. -/
theorem isOrthogonalCornerDesign_iff {n dx : ℕ} (xDesign : Fin n → Fin dx → ℝ) :
    IsOrthogonalCornerDesign xDesign ↔
      (∀ i k, xDesign i k = -1 ∨ xDesign i k = 1) ∧
      (∀ k, ∑ i : Fin n, xDesign i k = 0) ∧
      (∀ k l : Fin dx,
        ∑ i : Fin n, xDesign i k * xDesign i l = if k = l then (n : ℝ) else 0) :=
  Iff.rfl

/-- Every coordinate entry of an orthogonal corner design squares to `1`. -/
theorem IsOrthogonalCornerDesign.sq_eq_one {n dx : ℕ} {xDesign : Fin n → Fin dx → ℝ}
    (h : IsOrthogonalCornerDesign xDesign) (i : Fin n) (k : Fin dx) :
    xDesign i k ^ 2 = 1 := by
  rcases h.1 i k with hk | hk <;> rw [hk] <;> norm_num

/-- Any orthogonal corner design in positive input dimension has an even number of runs. -/
theorem IsOrthogonalCornerDesign.even_of_pos {n dx : ℕ} {xDesign : Fin n → Fin dx → ℝ}
    (h : IsOrthogonalCornerDesign xDesign) (hdx : 0 < dx) : Even n := by
  let k : Fin dx := ⟨0, hdx⟩
  let cPos : ℕ := (Finset.univ.filter fun i : Fin n ↦ xDesign i k = 1).card
  let cNeg : ℕ := (Finset.univ.filter fun i : Fin n ↦ xDesign i k = -1).card
  have hSumOne : ∑ i : Fin n, (1 : ℝ) =
      ∑ i : Fin n, ((if xDesign i k = 1 then (1 : ℝ) else 0) +
        (if xDesign i k = -1 then (1 : ℝ) else 0)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases h.1 i k with hi | hi <;> rw [hi] <;> norm_num
  have hSumZero : ∑ i : Fin n, xDesign i k =
      ∑ i : Fin n, ((if xDesign i k = 1 then (1 : ℝ) else 0) -
        (if xDesign i k = -1 then (1 : ℝ) else 0)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases h.1 i k with hi | hi <;> rw [hi] <;> norm_num
  have h1 : (n : ℝ) = (cPos : ℝ) + (cNeg : ℝ) := by
    simpa [cPos, cNeg, Finset.sum_add_distrib, Finset.sum_boole] using hSumOne
  have h2 : (cPos : ℝ) - (cNeg : ℝ) = 0 := by
    have hz := h.2.1 k
    rw [hSumZero, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole] at hz
    simpa [cPos, cNeg] using hz
  have hEq : cPos = cNeg := by
    have : (cPos : ℝ) = (cNeg : ℝ) := by linarith
    exact_mod_cast this
  have hn : n = cPos + cNeg := by
    have : (n : ℝ) = ((cPos + cNeg : ℕ) : ℝ) := by push_cast; exact h1
    exact_mod_cast this
  exact ⟨cPos, by omega⟩

/-- Any nonempty orthogonal corner design in positive input dimension has at least two runs. -/
theorem IsOrthogonalCornerDesign.two_le_of_pos {n dx : ℕ} {xDesign : Fin n → Fin dx → ℝ}
    (h : IsOrthogonalCornerDesign xDesign) (hdx : 0 < dx) (hn : 0 < n) : 2 ≤ n := by
  rcases h.even_of_pos hdx with ⟨m, hm⟩
  omega

/-! ### Explicit Design Constructions and Structural Classification -/

private def boolTupleToNat : ∀ {dx : ℕ}, (Fin dx → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, b => (if b 0 then 1 else 0) + 2 * boolTupleToNat fun k ↦ b k.succ

private theorem boolTupleToNat_lt : ∀ {dx : ℕ} (b : Fin dx → Bool), boolTupleToNat b < 2 ^ dx
  | 0, _ => by simp [boolTupleToNat]
  | dx + 1, b => by
      have ih := boolTupleToNat_lt (fun k : Fin dx ↦ b k.succ)
      rw [boolTupleToNat, pow_succ']
      cases b 0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem testBit_boolTupleToNat :
    ∀ {dx : ℕ} (b : Fin dx → Bool) (k : Fin dx), Nat.testBit (boolTupleToNat b) k.1 = b k
  | 0, _, k => Fin.elim0 k
  | dx + 1, b, k => by
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · simp only [boolTupleToNat, Fin.val_zero, Nat.testBit_zero]
        cases b 0 <;> simp
      · have ih := testBit_boolTupleToNat (fun m : Fin dx ↦ b m.succ) j
        have hdiv : ((if b 0 then 1 else 0) +
            2 * boolTupleToNat fun m : Fin dx ↦ b m.succ) / 2 =
            boolTupleToNat fun m : Fin dx ↦ b m.succ := by
          cases b 0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
        simpa [boolTupleToNat, Fin.val_succ, Nat.testBit_succ, hdiv] using ih

private theorem boolTupleToNat_testBit :
    ∀ (dx n : ℕ), n < 2 ^ dx → boolTupleToNat (fun k : Fin dx ↦ Nat.testBit n k.1) = n
  | 0, n, hn => by
      have : n = 0 := by simp only [pow_zero, Nat.lt_one_iff] at hn; exact hn
      subst this
      rfl
  | dx + 1, n, hn => by
      have hdiv_lt : n / 2 < 2 ^ dx := by
        rw [pow_succ'] at hn
        omega
      have ih := boolTupleToNat_testBit dx (n / 2) hdiv_lt
      have hsucc : (fun k : Fin dx ↦ Nat.testBit n k.succ.1) =
          (fun k : Fin dx ↦ Nat.testBit (n / 2) k.1) := by
        funext k
        simp [Fin.val_succ, Nat.testBit_succ]
      rw [boolTupleToNat]
      simp only [Fin.val_zero, Nat.testBit_zero, hsucc, ih]
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1 <;> simp [*] <;> omega

private def finTwoPowEquivBoolTuple (dx : ℕ) : Fin (2 ^ dx) ≃ (Fin dx → Bool) where
  toFun i k := Nat.testBit i.1 k.1
  invFun b := ⟨boolTupleToNat b, boolTupleToNat_lt b⟩
  left_inv i := Fin.ext (boolTupleToNat_testBit dx i.1 i.2)
  right_inv b := funext fun k ↦ testBit_boolTupleToNat b k

private def flipBoolTuple {dx : ℕ} (k : Fin dx) : (Fin dx → Bool) ≃ (Fin dx → Bool) where
  toFun b := Function.update b k (!b k)
  invFun b := Function.update b k (!b k)
  left_inv b := by
    ext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [Function.update, hj]
  right_inv b := by
    ext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [Function.update, hj]

/-- Full `2^{dx}` factorial corner design constructed via binary bit patterns. -/
def fullFactorialDesign (dx : ℕ) : Fin (2 ^ dx) → Fin dx → ℝ :=
  fun i k ↦ if Nat.testBit i.1 k.1 then 1 else -1

/-- The full `2^{dx}` factorial design is an orthogonal corner design. -/
theorem isOrthogonalCornerDesign_fullFactorialDesign (dx : ℕ) :
    IsOrthogonalCornerDesign (fullFactorialDesign dx) := by
  refine ⟨fun i k ↦ ?_, fun k ↦ ?_, fun k l ↦ ?_⟩
  · unfold fullFactorialDesign
    split_ifs <;> simp
  · let sign : Bool → ℝ := fun b ↦ if b then 1 else -1
    have hEq : ∑ i : Fin (2 ^ dx), fullFactorialDesign dx i k =
        ∑ b : Fin dx → Bool, sign (b k) := by
      refine Fintype.sum_equiv (finTwoPowEquivBoolTuple dx) _ _ fun i ↦ ?_
      simp [fullFactorialDesign, finTwoPowEquivBoolTuple, sign]
    have hFlip : ∑ b : Fin dx → Bool, sign (b k) =
        ∑ b : Fin dx → Bool, sign (flipBoolTuple k b k) :=
      (Fintype.sum_equiv (flipBoolTuple k) _ _ fun _ ↦ rfl).symm
    have hNeg : ∑ b : Fin dx → Bool, sign (flipBoolTuple k b k) =
        - ∑ b : Fin dx → Bool, sign (b k) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      cases hbk : b k <;> simp [flipBoolTuple, sign, hbk]
    rw [hEq]
    linarith
  · by_cases hkl : k = l
    · subst hkl
      have hSq : ∀ i : Fin (2 ^ dx), fullFactorialDesign dx i k * fullFactorialDesign dx i k = 1 :=
        fun i ↦ by unfold fullFactorialDesign; split_ifs <;> norm_num
      simp [hSq]
    · let sign : Bool → ℝ := fun b ↦ if b then 1 else -1
      have hEq : ∑ i : Fin (2 ^ dx), fullFactorialDesign dx i k * fullFactorialDesign dx i l =
          ∑ b : Fin dx → Bool, sign (b k) * sign (b l) := by
        refine Fintype.sum_equiv (finTwoPowEquivBoolTuple dx) _ _ fun i ↦ ?_
        simp [fullFactorialDesign, finTwoPowEquivBoolTuple, sign]
      have hFlip : ∑ b : Fin dx → Bool, sign (b k) * sign (b l) =
          ∑ b : Fin dx → Bool, sign (flipBoolTuple k b k) * sign (flipBoolTuple k b l) :=
        (Fintype.sum_equiv (flipBoolTuple k) _ _ fun _ ↦ rfl).symm
      have hNeg : ∑ b : Fin dx → Bool, sign (flipBoolTuple k b k) * sign (flipBoolTuple k b l) =
          - ∑ b : Fin dx → Bool, sign (b k) * sign (b l) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hne : l ≠ k := Ne.symm hkl
        cases hbk : b k <;> cases hbl : b l <;>
          simp [flipBoolTuple, sign, hbk, hbl, Function.update, hne]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hkl h).elim), hEq]
      linarith

/-- Replicated experimental design repeating `xDesign` `r` times. -/
def replicateDesign {n dx : ℕ} (r : ℕ) (xDesign : Fin n → Fin dx → ℝ) :
    Fin (r * n) → Fin dx → ℝ :=
  fun i ↦ xDesign (finProdFinEquiv.symm i).2

/-- Replicating an orthogonal corner design preserves the orthogonal corner property. -/
theorem isOrthogonalCornerDesign_replicateDesign {n dx : ℕ} (r : ℕ)
    {xDesign : Fin n → Fin dx → ℝ} (h : IsOrthogonalCornerDesign xDesign) :
    IsOrthogonalCornerDesign (replicateDesign r xDesign) := by
  refine ⟨fun i k ↦ h.1 (finProdFinEquiv.symm i).2 k, fun k ↦ ?_, fun k l ↦ ?_⟩
  · have hSum : ∑ i : Fin (r * n), replicateDesign r xDesign i k =
        ∑ p : Fin r × Fin n, xDesign p.2 k :=
      Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ ↦ rfl
    rw [hSum, Fintype.sum_prod_type]
    simp [h.2.1 k]
  · have hSum : ∑ i : Fin (r * n),
          replicateDesign r xDesign i k * replicateDesign r xDesign i l =
        ∑ p : Fin r × Fin n, xDesign p.2 k * xDesign p.2 l :=
      Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ ↦ rfl
    rw [hSum, Fintype.sum_prod_type]
    simp only [h.2.2 k l, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    split_ifs with hkl
    · push_cast; ring
    · ring

/-- Fractional factorial 4-run design in 3 input dimensions. -/
def fractionalFactorialThreeFour : Fin 4 → Fin 3 → ℝ :=
  ![![-1, -1, -1], ![1, -1, 1], ![-1, 1, 1], ![1, 1, -1]]

/-- `fractionalFactorialThreeFour` satisfies the orthogonal corner design conditions. -/
theorem isOrthogonalCornerDesign_fractionalFactorialThreeFour :
    IsOrthogonalCornerDesign fractionalFactorialThreeFour := by
  refine ⟨fun i k ↦ ?_, fun k ↦ ?_, fun k l ↦ ?_⟩
  · fin_cases i <;> fin_cases k <;> norm_num [fractionalFactorialThreeFour]
  · fin_cases k <;>
      norm_num [fractionalFactorialThreeFour, Fin.sum_univ_succ, Fin.sum_univ_zero]
  · fin_cases k <;> fin_cases l <;>
      norm_num [fractionalFactorialThreeFour, Fin.sum_univ_succ, Fin.sum_univ_zero]

/-- Replicated `8`-point `2`-dimensional factorial design used in the validation experiment. -/
def validationFactorialDesign : Fin 8 → Fin 2 → ℝ :=
  ![![-1, -1], ![-1, 1], ![1, -1], ![1, 1], ![-1, -1], ![-1, 1], ![1, -1], ![1, 1]]

/-- `validationFactorialDesign` satisfies the orthogonal corner design conditions. -/
theorem isOrthogonalCornerDesign_validationFactorialDesign :
    IsOrthogonalCornerDesign validationFactorialDesign := by
  refine ⟨fun i k ↦ ?_, fun k ↦ ?_, fun k l ↦ ?_⟩
  · fin_cases i <;> fin_cases k <;> norm_num [validationFactorialDesign]
  · fin_cases k <;>
      norm_num [validationFactorialDesign, Fin.sum_univ_succ, Fin.sum_univ_zero]
  · fin_cases k <;> fin_cases l <;>
      norm_num [validationFactorialDesign, Fin.sum_univ_succ, Fin.sum_univ_zero]

/-- In input dimension `dx = 2`, every orthogonal corner design contains each of the four
corners `(±1, ±1)` with equal multiplicity `n / 4` (in particular, `4 ∣ n`). -/
theorem isOrthogonalCornerDesign_dim_two_counts {n : ℕ} {xDesign : Fin n → Fin 2 → ℝ}
    (h : IsOrthogonalCornerDesign xDesign) :
    4 ∣ n ∧ ∀ c ∈ quadCorners 2, (Finset.univ.filter fun i ↦ xDesign i = c).card = n / 4 := by
  let p00 : Fin n → ℝ := fun i ↦ if xDesign i 0 = -1 ∧ xDesign i 1 = -1 then 1 else 0
  let p01 : Fin n → ℝ := fun i ↦ if xDesign i 0 = -1 ∧ xDesign i 1 = 1 then 1 else 0
  let p10 : Fin n → ℝ := fun i ↦ if xDesign i 0 = 1 ∧ xDesign i 1 = -1 then 1 else 0
  let p11 : Fin n → ℝ := fun i ↦ if xDesign i 0 = 1 ∧ xDesign i 1 = 1 then 1 else 0
  let c00 : ℕ := (Finset.univ.filter fun i : Fin n ↦ xDesign i 0 = -1 ∧ xDesign i 1 = -1).card
  let c01 : ℕ := (Finset.univ.filter fun i : Fin n ↦ xDesign i 0 = -1 ∧ xDesign i 1 = 1).card
  let c10 : ℕ := (Finset.univ.filter fun i : Fin n ↦ xDesign i 0 = 1 ∧ xDesign i 1 = -1).card
  let c11 : ℕ := (Finset.univ.filter fun i : Fin n ↦ xDesign i 0 = 1 ∧ xDesign i 1 = 1).card
  have hc00 : ∑ i : Fin n, p00 i = (c00 : ℝ) := by simp [p00, c00, Finset.sum_boole]
  have hc01 : ∑ i : Fin n, p01 i = (c01 : ℝ) := by simp [p01, c01, Finset.sum_boole]
  have hc10 : ∑ i : Fin n, p10 i = (c10 : ℝ) := by simp [p10, c10, Finset.sum_boole]
  have hc11 : ∑ i : Fin n, p11 i = (c11 : ℝ) := by simp [p11, c11, Finset.sum_boole]
  have hp1 : ∀ i : Fin n, 1 = p00 i + p01 i + p10 i + p11 i := fun i ↦ by
    rcases h.1 i 0 with h0 | h0 <;> rcases h.1 i 1 with h1 | h1 <;>
      simp [p00, p01, p10, p11, h0, h1] <;> norm_num
  have hpx0 : ∀ i : Fin n, xDesign i 0 = -p00 i - p01 i + p10 i + p11 i := fun i ↦ by
    rcases h.1 i 0 with h0 | h0 <;> rcases h.1 i 1 with h1 | h1 <;>
      simp [p00, p01, p10, p11, h0, h1] <;> norm_num
  have hpx1 : ∀ i : Fin n, xDesign i 1 = -p00 i + p01 i - p10 i + p11 i := fun i ↦ by
    rcases h.1 i 0 with h0 | h0 <;> rcases h.1 i 1 with h1 | h1 <;>
      simp [p00, p01, p10, p11, h0, h1] <;> norm_num
  have hpx01 : ∀ i : Fin n, xDesign i 0 * xDesign i 1 = p00 i - p01 i - p10 i + p11 i :=
    fun i ↦ by
      rcases h.1 i 0 with h0 | h0 <;> rcases h.1 i 1 with h1 | h1 <;>
        simp [p00, p01, p10, p11, h0, h1] <;> norm_num
  have hs1 : (n : ℝ) = c00 + c01 + c10 + c11 := by
    have := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) ↦ hp1 i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Finset.sum_add_distrib, hc00, hc01, hc10, hc11] at this
    exact this
  have hs2 : (0 : ℝ) = -c00 - c01 + c10 + c11 := by
    have h0 := h.2.1 0
    have := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) ↦ hpx0 i)
    rw [h0] at this
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      hc00, hc01, hc10, hc11] at this
    exact this
  have hs3 : (0 : ℝ) = -c00 + c01 - c10 + c11 := by
    have h1 := h.2.1 1
    have := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) ↦ hpx1 i)
    rw [h1] at this
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      hc00, hc01, hc10, hc11] at this
    exact this
  have hs4 : (0 : ℝ) = c00 - c01 - c10 + c11 := by
    have h01 := h.2.2 0 1
    have hne : (0 : Fin 2) ≠ 1 := by decide
    rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)] at h01
    have := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) ↦ hpx01 i)
    rw [h01] at this
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hc00, hc01, hc10, hc11] at this
    exact this
  have h4 : 4 * c00 = n := by
    have : ((4 * c00 : ℕ) : ℝ) = (n : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have heq01 : c00 = c01 := by
    have : (c00 : ℝ) = (c01 : ℝ) := by linarith
    exact_mod_cast this
  have heq10 : c00 = c10 := by
    have : (c00 : ℝ) = (c10 : ℝ) := by linarith
    exact_mod_cast this
  have heq11 : c00 = c11 := by
    have : (c00 : ℝ) = (c11 : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨⟨c00, by omega⟩, fun c hc ↦ ?_⟩
  have hmem : ∀ i : Fin n, (xDesign i = c) ↔ (xDesign i 0 = c 0 ∧ xDesign i 1 = c 1) :=
    fun i ↦ ⟨fun hEq ↦ ⟨congrFun hEq 0, congrFun hEq 1⟩,
      fun ⟨h0, h1⟩ ↦ funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)⟩
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ xDesign i = c) =
      (Finset.univ.filter fun i : Fin n ↦ xDesign i 0 = c 0 ∧ xDesign i 1 = c 1) := by
    ext i
    simp [hmem i]
  rw [hfilt]
  have hc0' : c 0 = -1 ∨ c 0 = 1 := by
    simpa [quadCorners] using hc 0 (Set.mem_univ _)
  have hc1' : c 1 = -1 ∨ c 1 = 1 := by
    simpa [quadCorners] using hc 1 (Set.mem_univ _)
  rcases hc0' with hc0 | hc0 <;> rcases hc1' with hc1 | hc1 <;> rw [hc0, hc1]
  · change c00 = n / 4; omega
  · change c01 = n / 4; omega
  · change c10 = n / 4; omega
  · change c11 = n / 4; omega

/-- True parameter vector used for the 2-dimensional quadratic validation experiment. -/
def validationThetaStar : Fin 3 → ℝ := ![27.39, -46.04, -91.81]

/-- Observation noise standard deviation used across the benchmark experiments. -/
def validationSigma : ℝ := 0.1

/-- Definitional equation for `validationSigma`. -/
theorem validationSigma_def : validationSigma = 0.1 := rfl

/-! ### Univariate and Multivariate Benchmark Designs -/

/-- Four-point factorial design `(-1, -1, 1, 1)` for the 1-dimensional benchmark models. -/
def univariateFactorialDesign : Fin 4 → Fin 1 → ℝ :=
  ![![-1], ![-1], ![1], ![1]]

/-- Definitional equation for `univariateFactorialDesign`. -/
theorem univariateFactorialDesign_def :
    univariateFactorialDesign = ![![-1], ![-1], ![1], ![1]] :=
  rfl

/-- Four-point equidistant design `(-1, -0.33, 0.33, 1)` for the 1-dimensional benchmarks. -/
def univariateEquidistantDesign : Fin 4 → Fin 1 → ℝ :=
  ![![-1], ![-0.33], ![0.33], ![1]]

/-- True parameter vector `(2.74, -4.6)` for the univariate quadratic benchmark. -/
def univariateThetaStar : Fin 2 → ℝ := ![2.74, -4.6]

/-- `univariateFactorialDesign` is an orthogonal corner design. -/
theorem isOrthogonalCornerDesign_univariateFactorialDesign :
    IsOrthogonalCornerDesign univariateFactorialDesign := by
  refine ⟨fun i k ↦ ?_, fun k ↦ ?_, fun k l ↦ ?_⟩
  · fin_cases i <;> fin_cases k <;> norm_num [univariateFactorialDesign]
  · fin_cases k
    norm_num [univariateFactorialDesign, Fin.sum_univ_succ, Fin.sum_univ_zero]
  · fin_cases k; fin_cases l
    norm_num [univariateFactorialDesign, Fin.sum_univ_succ, Fin.sum_univ_zero]

/-- `univariateEquidistantDesign` is not an orthogonal corner design. -/
theorem not_isOrthogonalCornerDesign_univariateEquidistantDesign :
    ¬ IsOrthogonalCornerDesign univariateEquidistantDesign := by
  intro h
  have h1 := h.1 1 0
  norm_num [univariateEquidistantDesign] at h1

/-- Nine-point factorial-based design for the 2-dimensional quadratic benchmark. -/
def multivariateBenchFactorial : Fin 9 → Fin 2 → ℝ :=
  ![![-1, -1], ![-1, 1], ![1, -1], ![1, 1], ![-1, -1], ![-1, 1], ![1, -1], ![1, 1], ![-1, -1]]

/-- Nine-point equidistant design on `{-1, 0, 1}^2` for the 2-dimensional quadratic benchmark. -/
def multivariateBenchEquidistant : Fin 9 → Fin 2 → ℝ :=
  ![![-1, -1], ![0, -1], ![1, -1], ![-1, 0], ![0, 0], ![1, 0], ![-1, 1], ![0, 1], ![1, 1]]

/-- `multivariateBenchFactorial` is not an orthogonal corner design. -/
theorem not_isOrthogonalCornerDesign_multivariateBenchFactorial :
    ¬ IsOrthogonalCornerDesign multivariateBenchFactorial := by
  intro h
  have h0 := h.2.1 0
  norm_num [multivariateBenchFactorial, Fin.sum_univ_succ, Fin.sum_univ_zero] at h0

/-- `multivariateBenchEquidistant` is not an orthogonal corner design. -/
theorem not_isOrthogonalCornerDesign_multivariateBenchEquidistant :
    ¬ IsOrthogonalCornerDesign multivariateBenchEquidistant := by
  intro h
  have h1 := h.1 1 0
  norm_num [multivariateBenchEquidistant] at h1

/-! ### Exponential Growth Model -/

/-- Exponential growth regression model `f(x, θ) = θ₀ · exp(θ₁ · x₀)`. -/
def expGrowthModel (x : Fin 1 → ℝ) (θ : Fin 2 → ℝ) : ℝ :=
  θ 0 * Real.exp (θ 1 * x 0)

/-- Definitional equation for `expGrowthModel`. -/
theorem expGrowthModel_def :
    expGrowthModel = fun x θ ↦ θ 0 * Real.exp (θ 1 * x 0) :=
  rfl

/-- Evaluation rule for `expGrowthModel`. -/
@[simp, grind =]
theorem expGrowthModel_apply (x : Fin 1 → ℝ) (θ : Fin 2 → ℝ) :
    expGrowthModel x θ = θ 0 * Real.exp (θ 1 * x 0) :=
  rfl

/-- Joint `C^∞` smoothness of `expGrowthModel` in `(x, θ)`. -/
theorem contDiff_expGrowthModel :
    ContDiff ℝ ⊤ (fun p : (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦ expGrowthModel p.1 p.2) := by
  have hx0 : ContDiff ℝ ⊤ (fun p : (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦ p.1 0) :=
    contDiff_pi.mp contDiff_fst 0
  have hθ0 : ContDiff ℝ ⊤ (fun p : (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦ p.2 0) :=
    contDiff_pi.mp contDiff_snd 0
  have hθ1 : ContDiff ℝ ⊤ (fun p : (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦ p.2 1) :=
    contDiff_pi.mp contDiff_snd 1
  exact hθ0.mul ((hθ1.mul hx0).exp)

/-- Smoothness of `expGrowthModel x` in the parameter vector `θ`. -/
theorem contDiff_expGrowthModel_param (x : Fin 1 → ℝ) :
    ContDiff ℝ ⊤ (expGrowthModel x) :=
  contDiff_expGrowthModel.comp (contDiff_const.prodMk contDiff_id)

/-- Smoothness of `expGrowthModel · θ` in the input vector `x`. -/
theorem contDiff_expGrowthModel_input (θ : Fin 2 → ℝ) :
    ContDiff ℝ ⊤ (fun x ↦ expGrowthModel x θ) :=
  contDiff_expGrowthModel.comp (contDiff_id.prodMk contDiff_const)

/-- For positive leading parameter `0 < θ 0`, `expGrowthModel x θ` is strictly positive. -/
theorem expGrowthModel_pos_of_pos {x : Fin 1 → ℝ} {θ : Fin 2 → ℝ} (hθ : 0 < θ 0) :
    0 < expGrowthModel x θ :=
  mul_pos hθ (Real.exp_pos _)

/-- True parameter vector `(0.2, 1.2)` for the exponential growth benchmark. -/
def expThetaStar : Fin 2 → ℝ := ![0.2, 1.2]

/-! ### Binary NRTL Activity-Coefficient Model -/

/-- Binary NRTL energy interaction term `τ_{ij}(T) = a_{ij} + b_{ij} / T` for `i ≠ j` and
`0` on the diagonal `i = j`. -/
def nrtlTau (a b : Fin 2 → Fin 2 → ℝ) (T : ℝ) (i j : Fin 2) : ℝ :=
  if i = j then 0 else a i j + b i j / T

/-- Binary NRTL non-randomness term `α_{ij}(T) = c_{ij} + d_{ij} · T` for `i ≠ j` and `0` on
the diagonal `i = j`. -/
def nrtlAlpha (c d : Fin 2 → Fin 2 → ℝ) (T : ℝ) (i j : Fin 2) : ℝ :=
  if i = j then 0 else c i j + d i j * T

/-- Binary NRTL Boltzmann factor `G_{ij}(T) = exp(-α_{ij}(T) · τ_{ij}(T))`. -/
def nrtlG (a b c d : Fin 2 → Fin 2 → ℝ) (T : ℝ) (i j : Fin 2) : ℝ :=
  Real.exp (-nrtlAlpha c d T i j * nrtlTau a b T i j)

/-- Denominator `l · G_{0 j} + (1 - l) · G_{1 j}` appearing in the binary NRTL equation. -/
def nrtlDenom (a b c d : Fin 2 → Fin 2 → ℝ) (lVal T : ℝ) (j : Fin 2) : ℝ :=
  ∑ k : Fin 2, ![lVal, 1 - lVal] k * nrtlG a b c d T k j

/-- Expanded two-term form of `nrtlDenom`. -/
theorem nrtlDenom_eq (a b c d : Fin 2 → Fin 2 → ℝ) (lVal T : ℝ) (j : Fin 2) :
    nrtlDenom a b c d lVal T j =
      lVal * nrtlG a b c d T 0 j + (1 - lVal) * nrtlG a b c d T 1 j := by
  simp [nrtlDenom, Fin.sum_univ_two]

/-- Activity coefficient `γᵢ(l, T)` of component `i : Fin 2` in the binary NRTL model with
liquid-phase mole fractions `(l, 1 - l)`. -/
def nrtlActivityCoeff (a b c d : Fin 2 → Fin 2 → ℝ) (lVal T : ℝ) (i : Fin 2) : ℝ :=
  let l : Fin 2 → ℝ := ![lVal, 1 - lVal]
  let τ := nrtlTau a b T
  let G := nrtlG a b c d T
  let denom := nrtlDenom a b c d lVal T
  Real.exp
    ((∑ k : Fin 2, l k * τ k i * G k i) / denom i +
      ∑ j : Fin 2, (l j * G i j / denom j) *
        (τ i j - (∑ k : Fin 2, l k * τ k j * G k j) / denom j))

/-- Diagonal NRTL Boltzmann factors equal `1`. -/
@[simp]
theorem nrtlG_self (a b c d : Fin 2 → Fin 2 → ℝ) (T : ℝ) (i : Fin 2) :
    nrtlG a b c d T i i = 1 := by
  simp [nrtlG, nrtlAlpha, nrtlTau]

/-- Every NRTL Boltzmann factor `G_{ij}(T)` is strictly positive. -/
theorem nrtlG_pos (a b c d : Fin 2 → Fin 2 → ℝ) (T : ℝ) (i j : Fin 2) :
    0 < nrtlG a b c d T i j :=
  Real.exp_pos _

/-- For any mole fraction `l ∈ [0, 1]` and nonzero temperature `T ≠ 0`, the NRTL denominator
`l · G_{0 j} + (1 - l) · G_{1 j}` is strictly positive. -/
theorem nrtlDenom_pos (a b c d : Fin 2 → Fin 2 → ℝ) {lVal T : ℝ}
    (hl : lVal ∈ Set.Icc (0 : ℝ) 1) (_hT : T ≠ 0) (j : Fin 2) :
    0 < nrtlDenom a b c d lVal T j := by
  rw [nrtlDenom_eq]
  have hG0 : 0 < nrtlG a b c d T 0 j := nrtlG_pos a b c d T 0 j
  have hG1 : 0 < nrtlG a b c d T 1 j := nrtlG_pos a b c d T 1 j
  rcases eq_or_lt_of_le hl.1 with rfl | hlpos
  · linarith
  · have h1l : 0 ≤ 1 - lVal := sub_nonneg.mpr hl.2
    have hterm0 : 0 < lVal * nrtlG a b c d T 0 j := mul_pos hlpos hG0
    have hterm1 : 0 ≤ (1 - lVal) * nrtlG a b c d T 1 j := mul_nonneg h1l hG1.le
    linarith

/-- Every NRTL activity coefficient is strictly positive. -/
theorem nrtlActivityCoeff_pos (a b c d : Fin 2 → Fin 2 → ℝ) (lVal T : ℝ) (i : Fin 2) :
    0 < nrtlActivityCoeff a b c d lVal T i :=
  Real.exp_pos _

/-- Pure-component boundary identity: at `l = 1` and `T ≠ 0`, `γ₀(1, T) = 1`. -/
theorem nrtlActivityCoeff_zero_at_one (a b c d : Fin 2 → Fin 2 → ℝ) {T : ℝ}
    (_hT : T ≠ 0) :
    nrtlActivityCoeff a b c d 1 T 0 = 1 := by
  have hd0 : nrtlDenom a b c d 1 T 0 = 1 := by
    simp [nrtlDenom_eq]
  simp [nrtlActivityCoeff, Fin.sum_univ_two, nrtlTau, hd0]

/-- Fixed interaction parameter matrix `(b₁₂, b₂₁)` constructed from `θ : Fin 2 → ℝ`. -/
def nrtlParamMatrix (θ : Fin 2 → ℝ) : Fin 2 → Fin 2 → ℝ :=
  fun i j ↦ if i = j then 0 else if i = 0 then θ 0 else θ 1

/-- Fixed symmetric non-randomness matrix with `c₁₂ = c₂₁ = 0.3` and diagonal `0`. -/
def nrtlFixedC : Fin 2 → Fin 2 → ℝ :=
  fun i j ↦ if i = j then 0 else 0.3

/-- Binary NRTL benchmark model `f(x, θ) = γ₁(x₀, x₁, θ)` with `x₀ = l`, `x₁ = T`,
`θ₀ = b₁₂`, `θ₁ = b₂₁`, `a₁₂ = a₂₁ = 0`, `c₁₂ = c₂₁ = 0.3`, and `d = 0`. -/
def nrtlModel (x : Fin 2 → ℝ) (θ : Fin 2 → ℝ) : ℝ :=
  nrtlActivityCoeff 0 (nrtlParamMatrix θ) nrtlFixedC 0 (x 0) (x 1) 0

/-- Definitional equation for `nrtlModel`. -/
theorem nrtlModel_def :
    nrtlModel = fun x θ ↦ nrtlActivityCoeff 0 (nrtlParamMatrix θ) nrtlFixedC 0 (x 0) (x 1) 0 :=
  rfl

/-- Evaluation rule for `nrtlModel`. -/
@[simp, grind =]
theorem nrtlModel_apply (x : Fin 2 → ℝ) (θ : Fin 2 → ℝ) :
    nrtlModel x θ = nrtlActivityCoeff 0 (nrtlParamMatrix θ) nrtlFixedC 0 (x 0) (x 1) 0 :=
  rfl

/-- The NRTL benchmark model is strictly positive everywhere. -/
theorem nrtlModel_pos (x : Fin 2 → ℝ) (θ : Fin 2 → ℝ) : 0 < nrtlModel x θ :=
  nrtlActivityCoeff_pos _ _ _ _ _ _ _

/-- Pure-component boundary identity for `nrtlModel` when `x 0 = 1` and `x 1 ≠ 0`. -/
theorem nrtlModel_at_one {x : Fin 2 → ℝ} (hx0 : x 0 = 1) (hx1 : x 1 ≠ 0) (θ : Fin 2 → ℝ) :
    nrtlModel x θ = 1 := by
  rw [nrtlModel_apply, hx0]
  exact nrtlActivityCoeff_zero_at_one 0 (nrtlParamMatrix θ) nrtlFixedC 0 hx1

/-- True parameter vector `(-173.4982, -61.8175)` for the NRTL benchmark. -/
def nrtlThetaStar : Fin 2 → ℝ := ![-173.4982, -61.8175]

/-- Low temperature level `T₁ = 298.15` for the NRTL designs. -/
def nrtlT1 : ℝ := 298.15

/-- Middle temperature level `T₂ = 335.15` for the equidistant NRTL design. -/
def nrtlT2 : ℝ := 335.15

/-- High temperature level `T₃ = 373.15` for the NRTL designs. -/
def nrtlT3 : ℝ := 373.15

/-- Nine-point factorial-based experimental design for the NRTL benchmark. -/
def nrtlFactorialDesign : Fin 9 → Fin 2 → ℝ :=
  ![![0.01, nrtlT1], ![0.01, nrtlT3], ![0.99, nrtlT1], ![0.99, nrtlT3],
    ![0.01, nrtlT1], ![0.01, nrtlT3], ![0.99, nrtlT1], ![0.99, nrtlT3],
    ![0.01, nrtlT1]]

/-- Nine-point equidistant experimental design for the NRTL benchmark. -/
def nrtlEquidistantDesign : Fin 9 → Fin 2 → ℝ :=
  ![![0.01, nrtlT1], ![0.5, nrtlT1], ![0.99, nrtlT1],
    ![0.01, nrtlT2], ![0.5, nrtlT2], ![0.99, nrtlT2],
    ![0.01, nrtlT3], ![0.5, nrtlT3], ![0.99, nrtlT3]]

/-! ### Benchmark Error Metrics -/

/-- Pointwise absolute uncertainty approximation error `|Vapprox x - Vexact x|`. -/
def localUncertaintyError {dx : ℕ} (Vapprox Vexact : (Fin dx → ℝ) → ℝ)
    (x : Fin dx → ℝ) : ℝ :=
  |Vapprox x - Vexact x|

/-- Definitional equation for `localUncertaintyError`. -/
theorem localUncertaintyError_def {dx : ℕ} (Vapprox Vexact : (Fin dx → ℝ) → ℝ) :
    localUncertaintyError Vapprox Vexact = fun x ↦ |Vapprox x - Vexact x| :=
  rfl

/-- `localUncertaintyError` is nonnegative. -/
theorem localUncertaintyError_nonneg {dx : ℕ} (Vapprox Vexact : (Fin dx → ℝ) → ℝ)
    (x : Fin dx → ℝ) : 0 ≤ localUncertaintyError Vapprox Vexact x :=
  abs_nonneg _

/-- Grid root-mean-squared uncertainty approximation error over `xGrid : Fin Nx → Fin dx → ℝ`. -/
def gridRmseUncertaintyError {dx Nx : ℕ} (Vapprox Vmc : (Fin dx → ℝ) → ℝ)
    (xGrid : Fin Nx → Fin dx → ℝ) : ℝ :=
  √(((Nx : ℝ))⁻¹ * ∑ j : Fin Nx, (Vapprox (xGrid j) - Vmc (xGrid j)) ^ 2)

/-- Definitional equation for `gridRmseUncertaintyError`. -/
theorem gridRmseUncertaintyError_def {dx Nx : ℕ} (Vapprox Vmc : (Fin dx → ℝ) → ℝ)
    (xGrid : Fin Nx → Fin dx → ℝ) :
    gridRmseUncertaintyError Vapprox Vmc xGrid =
      √(((Nx : ℝ))⁻¹ * ∑ j : Fin Nx, (Vapprox (xGrid j) - Vmc (xGrid j)) ^ 2) :=
  rfl

/-- `gridRmseUncertaintyError` is nonnegative. -/
theorem gridRmseUncertaintyError_nonneg {dx Nx : ℕ} (Vapprox Vmc : (Fin dx → ℝ) → ℝ)
    (xGrid : Fin Nx → Fin dx → ℝ) : 0 ≤ gridRmseUncertaintyError Vapprox Vmc xGrid :=
  Real.sqrt_nonneg _

/-- Euclidean parameter estimation error `‖θhat - θStar‖₂`. -/
def paramEstimationError {dp : ℕ} (θhat θStar : Fin dp → ℝ) : ℝ :=
  ‖(WithLp.equiv 2 (Fin dp → ℝ)).symm (θhat - θStar)‖

/-- Definitional equation for `paramEstimationError`. -/
theorem paramEstimationError_def {dp : ℕ} (θhat θStar : Fin dp → ℝ) :
    paramEstimationError θhat θStar =
      ‖(WithLp.equiv 2 (Fin dp → ℝ)).symm (θhat - θStar)‖ :=
  rfl

/-- `paramEstimationError` is nonnegative. -/
theorem paramEstimationError_nonneg {dp : ℕ} (θhat θStar : Fin dp → ℝ) :
    0 ≤ paramEstimationError θhat θStar :=
  norm_nonneg _

/-- `paramEstimationError` equals the Euclidean square root of squared coordinate differences. -/
theorem paramEstimationError_eq_sqrt_sum_sq {dp : ℕ} (θhat θStar : Fin dp → ℝ) :
    paramEstimationError θhat θStar = √(∑ k : Fin dp, (θhat k - θStar k) ^ 2) := by
  rw [paramEstimationError, PiLp.norm_eq_of_L2]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change ‖θhat k - θStar k‖ ^ 2 = (θhat k - θStar k) ^ 2
  rw [Real.norm_eq_abs, sq_abs]

end Papers.arxiv_2409_08756

end
