module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerry Liu, Jessica Grogan, Owen Dugan,
   Ashish Rao, Simran Arora, Atri Rudra, Christopher Ré, "Towards Learning High-Precision Least
   Squares Algorithms with Sequence Models", arXiv:2503.12295 (v1),
   https://arxiv.org/abs/2503.12295. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.Jackson.Favard
public import Papers.arxiv_2503_12295.CircuitEquivalence
public import Papers.arxiv_2503_12295.Defs
public import Papers.arxiv_2503_12295.PolynomialCircuits
public import Papers.arxiv_2503_12295.PrimitivesAndAttention

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Univariate Jackson Approximation and BaseConv Realizations

This module formalizes the univariate Jackson approximation theorem (`thm:jacksonsTheorem`), the
`(k, L)`-smooth polynomial degree bound (`cor:kl-smooth-error`), pointwise matrix approximation
(`lem:pointwise-error`), the `O(d)`-depth arithmetic circuit (`lem:AC-construction-univar-poly`),
logarithmic-depth and constant-width `BaseConv` implementations of univariate polynomials
(`cor:BC-univar-polys-log-layers`, `thm:BC-polys-const-layers`), and `BaseConv` universal
approximation of univariate `(k, L)`-smooth functions (`prop:BC-approx-univar-func`) for
`arXiv:2503.12295v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2503.12295».univar_jacksons_theorem`,
  `Papers.«arxiv-2503.12295».univar_jacksons_theorem_sup`,
  `Papers.«arxiv-2503.12295».univar_jacksons_theorem_exists`: algebraic Favard-Jackson uniform
  polynomial approximation bounds on `[-1, 1]` (`thm:jacksonsTheorem`).
* `Papers.«arxiv-2503.12295».univarSmoothDegBound`,
  `Papers.«arxiv-2503.12295».univar_kl_smooth_error`: `(k, L)`-smooth univariate approximation
  with explicit degree `⌈(π / 2) * (L / ε) ^ (1 / k)⌉ + k` (`cor:kl-smooth-error`).
* `Papers.«arxiv-2503.12295».pointwise_error_univar`: entrywise uniform approximation on
  `matUnitCube N D` (`lem:pointwise-error`).
* `Papers.«arxiv-2503.12295».univarPolyCircuit`,
  `Papers.«arxiv-2503.12295».univarPolyCircuit_spec`,
  `Papers.«arxiv-2503.12295».bc_univar_polys_log_layers`: layered arithmetic circuit and
  logarithmic-depth `BaseConv` realization of entrywise univariate polynomials
  (`lem:AC-construction-univar-poly`, `cor:BC-univar-polys-log-layers`).
* `Papers.«arxiv-2503.12295».univarPolyBaseConvNet`,
  `Papers.«arxiv-2503.12295».bc_univar_polys_const_layers`,
  `Papers.«arxiv-2503.12295».bc_approx_univar_func`: exact `(1 + 2 * d)`-layer, `2 * N`-row
  strictly causal `BaseConv` realization via Horner's rule and universal approximation of
  pointwise `(k, L)`-smooth matrix maps (`thm:BC-polys-const-layers`, `prop:BC-approx-univar-func`).

## Source correspondence

* `sections/convs_theory.tex` (`sec:convs_theory`, informal theorem for
  `prop:BC-approx-univar-func`).
* `appendix/theorems/definitions.tex` (`thm:jacksonsTheorem`, `eq:univar_jacksons_theorem`,
  `cor:kl-smooth-error`).
* `appendix/theorems/jackson.tex` (`lem:pointwise-error`, `lem:AC-construction-univar-poly`,
  `algo:generate_AC_arb_polys`, `algo:compute_z`, `cor:BC-univar-polys-log-layers`,
  `thm:BC-polys-const-layers`, `prop:BC-approx-univar-func`).
-/

public section

namespace Papers.arxiv_2503_12295

open Matrix Polynomial
open scoped Matrix

/-! ### 1. Univariate Jackson Theorem and `(k, L)`-Smooth Degree Bound -/

/-- **Univariate Jackson's Theorem (`thm:jacksonsTheorem`)**: for `k ≤ d + 1` and
`f ∈ C^k[-1, 1]` satisfying `|f^{(k)}(x)| ≤ M` on `[-1, 1]` (`0 ≤ M`), the degree-`d` best
uniform approximation error on `[-1, 1]` is at most
`(π / 2)^k / favardFallingProd d k * M`. -/
theorem univar_jacksons_theorem {d k : ℕ} (hk : k ≤ d + 1) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (Set.Icc (-1) 1)) {M : ℝ} (hM : 0 ≤ M)
    (hderiv : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |iteratedDerivWithin k f (Set.Icc (-1) 1) x| ≤ M) :
    Polynomial.bestUniformError (-1) 1 d
        ⟨fun x ↦ f x.1, hf.continuousOn.comp_continuous continuous_subtype_val fun x ↦ x.2⟩ ≤
      (Real.pi / 2) ^ k / Polynomial.favardFallingProd d k * M :=
  Polynomial.bestUniformError_le_iteratedDeriv_favard hk hf hM hderiv

/-- **Univariate Jackson's Theorem (`thm:jacksonsTheorem`, sup-norm form)**: states the bound
directly in terms of `‖f^{(k)}‖_∞ = sSup {|f^{(k)}(x)| : x ∈ [-1, 1]}`. -/
theorem univar_jacksons_theorem_sup {d k : ℕ} (hk : k ≤ d + 1) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (Set.Icc (-1) 1)) :
    let M : ℝ := sSup ((fun x ↦ |iteratedDerivWithin k f (Set.Icc (-1) 1) x|) '' Set.Icc (-1) 1)
    Polynomial.bestUniformError (-1) 1 d
        ⟨fun x ↦ f x.1, hf.continuousOn.comp_continuous continuous_subtype_val fun x ↦ x.2⟩ ≤
      (Real.pi / 2) ^ k / Polynomial.favardFallingProd d k * M := by
  intro M
  have hu : UniqueDiffOn ℝ (Set.Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hcont : ContinuousOn (fun x ↦ |iteratedDerivWithin k f (Set.Icc (-1) 1) x|)
      (Set.Icc (-1 : ℝ) 1) :=
    (hf.continuousOn_iteratedDerivWithin le_rfl hu).abs
  have hne : ((fun x ↦ |iteratedDerivWithin k f (Set.Icc (-1) 1) x|) ''
      Set.Icc (-1 : ℝ) 1).Nonempty := ⟨_, ⟨0, by norm_num, rfl⟩⟩
  have hbdd : BddAbove ((fun x ↦ |iteratedDerivWithin k f (Set.Icc (-1) 1) x|) ''
      Set.Icc (-1 : ℝ) 1) := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  have hderiv : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |iteratedDerivWithin k f (Set.Icc (-1) 1) x| ≤ M :=
    fun x hx ↦ le_csSup hbdd ⟨x, hx, rfl⟩
  have hM : 0 ≤ M := (abs_nonneg _).trans (hderiv 0 (by norm_num))
  exact univar_jacksons_theorem hk hf hM hderiv

/-- Attained polynomial form of `univar_jacksons_theorem`: there exists `P ∈ univarPolySpace d`
achieving the Jackson-Favard error bound pointwise on `Set.Icc (-1 : ℝ) 1`. -/
theorem univar_jacksons_theorem_exists {d k : ℕ} (hk : k ≤ d + 1) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (Set.Icc (-1) 1)) {M : ℝ} (hM : 0 ≤ M)
    (hderiv : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |iteratedDerivWithin k f (Set.Icc (-1) 1) x| ≤ M) :
    ∃ P ∈ univarPolySpace d, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |f x - P.eval x| ≤ (Real.pi / 2) ^ k / Polynomial.favardFallingProd d k * M :=
  Polynomial.exists_degreeLE_sup_sub_le_iteratedDeriv_favard hk hf hM hderiv

/-- Explicit polynomial degree bound `⌈(π / 2) * (L / ε) ^ (1 / k)⌉ + k` for approximating a
univariate `(k, L)`-smooth function within tolerance `ε > 0`. -/
noncomputable def univarSmoothDegBound (k : ℕ) (L ε : ℝ) : ℕ :=
  Nat.ceil ((Real.pi / 2) * (L / ε) ^ ((1 : ℝ) / (k : ℝ))) + k

theorem univarSmoothDegBound_def (k : ℕ) (L ε : ℝ) :
    univarSmoothDegBound k L ε =
      Nat.ceil ((Real.pi / 2) * (L / ε) ^ ((1 : ℝ) / (k : ℝ))) + k := by rfl

private theorem le_favardFallingProd_of_le {m k : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hm : c ≤ (m : ℝ)) : c ^ k ≤ Polynomial.favardFallingProd (m + k) k := by
  have hprod : ∀ r ≤ k, c ^ r ≤ ∏ j ∈ Finset.range r, (((m + k : ℕ) : ℝ) + 1 - (j : ℝ)) := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
        rw [pow_succ, Finset.prod_range_succ]
        have hr_le : r ≤ k := Nat.le_of_succ_le hr
        have hfac : c ≤ (((m + k : ℕ) : ℝ) + 1 - (r : ℝ)) := by
          have hr_cast : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hr_le
          push_cast; exact hm.trans (by linarith)
        have hih := ih hr_le
        exact mul_le_mul hih hfac hc ((pow_nonneg hc r).trans hih)
  simpa [Polynomial.favardFallingProd_def] using hprod k le_rfl

/-- **Univariate `(k, L)`-smooth Polynomial Approximation (`cor:kl-smooth-error`)**: for any
`1 ≤ k`, `ε > 0`, and `(k, L)`-smooth function `f` on `[-1, 1]`, there exists
`P ∈ univarPolySpace (univarSmoothDegBound k L ε)` such that `|f x - P.eval x| ≤ ε` for every
`x ∈ [-1, 1]`. -/
theorem univar_kl_smooth_error {k : ℕ} (hk : 1 ≤ k) {L ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf : IsUnivarSmooth k L f) :
    ∃ P ∈ univarPolySpace (univarSmoothDegBound k L ε),
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x - P.eval x| ≤ ε := by
  rw [isUnivarSmooth_iff] at hf
  set m : ℕ := Nat.ceil ((Real.pi / 2) * (L / ε) ^ ((1 : ℝ) / (k : ℝ)))
  set d : ℕ := m + k
  have hk_le : k ≤ d + 1 := by dsimp [d]; omega
  have hL_nonneg : 0 ≤ L := (abs_nonneg _).trans (hf.2 0 (by norm_num))
  obtain ⟨P, hP_mem, hP_err⟩ :=
    univar_jacksons_theorem_exists hk_le hf.1 hL_nonneg hf.2
  refine ⟨P, hP_mem, fun x hx ↦ (hP_err x hx).trans ?_⟩
  rcases hL_nonneg.eq_or_lt with rfl | hL_pos
  · simp [hε.le]
  · set R : ℝ := (Real.pi / 2) * (L / ε) ^ ((1 : ℝ) / (k : ℝ))
    have hR_pos : 0 < R := by positivity
    have hR_le_m : R ≤ (m : ℝ) := Nat.le_ceil R
    have hfav_ge : R ^ k ≤ Polynomial.favardFallingProd d k :=
      le_favardFallingProd_of_le hR_pos.le hR_le_m
    have hfav_pos : 0 < Polynomial.favardFallingProd d k :=
      Polynomial.favardFallingProd_pos hk_le
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hRk : R ^ k = (Real.pi / 2) ^ k * (L / ε) := by
      dsimp [R]
      rw [mul_pow, ← Real.rpow_natCast ((L / ε) ^ ((1 : ℝ) / (k : ℝ))) k,
        ← Real.rpow_mul (div_nonneg hL_pos.le hε.le), one_div_mul_cancel hk_ne, Real.rpow_one]
    have hdiv : (Real.pi / 2) ^ k / Polynomial.favardFallingProd d k * L ≤
        (Real.pi / 2) ^ k / R ^ k * L := by
      refine mul_le_mul_of_nonneg_right ?_ hL_pos.le
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos hR_pos k) hfav_ge
    refine hdiv.trans_eq ?_
    rw [hRk]
    have hpi_ne : (Real.pi / 2) ^ k ≠ 0 := pow_ne_zero _ (by positivity)
    field_simp [hpi_ne, hL_pos.ne', hε.ne']

/-- Helper lifting a scalar uniform bound on `[-1, 1]` to a `matSupNorm` bound on `matUnitCube`. -/
theorem matSupNorm_sub_pointwiseLift_le {N D : ℕ} {g h : ℝ → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hpt : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |g x - h x| ≤ ε) :
    ∀ u ∈ matUnitCube N D, matSupNorm (pointwiseLift g u - pointwiseLift h u) ≤ ε := fun u hu ↦ by
  rw [matSupNorm_le_iff _ hε]
  intro i j
  rw [Matrix.sub_apply, pointwiseLift_apply, pointwiseLift_apply]
  exact hpt (u i j) (mem_matUnitCube_iff.mp hu i j)

/-- **Pointwise Matrix Approximation Error (`lem:pointwise-error`)**: for any `1 ≤ k`, `ε > 0`,
and univariate `(k, L)`-smooth `fBar`, there exists
`P ∈ univarPolySpace (univarSmoothDegBound k L ε)` whose entrywise lift approximates
`pointwiseLift fBar` within `ε` in `matSupNorm` on `matUnitCube N D`. -/
theorem pointwise_error_univar {N D k : ℕ} (hk : 1 ≤ k) {L ε : ℝ} (hε : 0 < ε) (fBar : ℝ → ℝ)
    (hf : IsUnivarSmooth k L fBar) :
    ∃ P ∈ univarPolySpace (univarSmoothDegBound k L ε),
      ∀ u ∈ matUnitCube N D,
        matSupNorm (pointwiseLift (fun x ↦ P.eval x) u - pointwiseLift fBar u) ≤ ε := by
  obtain ⟨P, hP_mem, hP_err⟩ := univar_kl_smooth_error hk hε hf
  refine ⟨P, hP_mem, matSupNorm_sub_pointwiseLift_le hε.le fun x hx ↦ ?_⟩
  rw [abs_sub_comm]
  exact hP_err x hx

/-! ### 2. Arithmetic Circuit and `BaseConv` Realizations of Univariate Polynomials -/

private def univarGateStep (P : Polynomial ℝ) (N D : ℕ) (t : ℕ) (idx : Fin (4 * (N * D))) :
    StepGate (4 * (N * D)) :=
  let p := idx.1 / 4
  let s := idx.1 % 4
  let j := t / 3
  let r := t % 3
  have hp0 : 4 * p + 0 < 4 * (N * D) := by have := idx.isLt; omega
  have hp1 : 4 * p + 1 < 4 * (N * D) := by have := idx.isLt; omega
  have hp2 : 4 * p + 2 < 4 * (N * D) := by have := idx.isLt; omega
  have hp3 : 4 * p + 3 < 4 * (N * D) := by have := idx.isLt; omega
  let w0 : Fin (4 * (N * D)) := ⟨4 * p + 0, hp0⟩
  let w1 : Fin (4 * (N * D)) := ⟨4 * p + 1, hp1⟩
  let w2 : Fin (4 * (N * D)) := ⟨4 * p + 2, hp2⟩
  let w3 : Fin (4 * (N * D)) := ⟨4 * p + 3, hp3⟩
  if r = 0 then
    if s = 0 then .copy w0
    else if s = 1 then .mul w1 w0
    else if s = 2 then .const (P.coeff (j + 1))
    else .copy w3
  else if r = 1 then
    if s = 0 then .copy w0
    else if s = 1 then .copy w1
    else if s = 2 then .mul w2 w1
    else .copy w3
  else
    if s = 0 then .copy w0
    else if s = 1 then .copy w1
    else if s = 2 then .copy w2
    else .add w3 w2

/-- Explicit `O(N * D)`-width, `3 * d`-depth layered arithmetic circuit computing the entrywise
degree-`d` polynomial evaluation `u ↦ pointwiseLift (fun x ↦ P.eval x) u`
(`lem:AC-construction-univar-poly`). -/
def univarPolyCircuit (N D d : ℕ) (P : Polynomial ℝ) : LayeredCircuit (N * D) (N * D) where
  depth := 3 * d
  width := 4 * (N * D)
  init idx :=
    if idx.1 % 4 = 0 then Sum.inr ⟨idx.1 / 4, by have := idx.isLt; omega⟩
    else if idx.1 % 4 = 1 then Sum.inl 1
    else if idx.1 % 4 = 2 then Sum.inl 0
    else Sum.inl (P.coeff 0)
  steps t idx := univarGateStep P N D t.1 idx
  outputs p := ⟨4 * p.1 + 3, by have := p.isLt; omega⟩

private theorem univarGateStep_wireCount_three_layers (P : Polynomial ℝ) (N D j : ℕ) :
    (∑ idx : Fin (4 * (N * D)), (univarGateStep P N D (3 * j) idx).wireCount) +
      (∑ idx : Fin (4 * (N * D)), (univarGateStep P N D (3 * j + 1) idx).wireCount) +
      (∑ idx : Fin (4 * (N * D)), (univarGateStep P N D (3 * j + 2) idx).wireCount) =
      14 * (N * D) := by
  let e : Fin (N * D) × Fin 4 ≃ Fin (4 * (N * D)) :=
    (finProdFinEquiv (m := N * D) (n := 4)).trans (Fin.castOrderIso (mul_comm (N * D) 4)).toEquiv
  have hcast (ps : Fin (N * D) × Fin 4) : (e ps).1 = 4 * ps.1.1 + ps.2.1 := by
    simp [e, finProdFinEquiv]; ring
  have hsum_e (t : ℕ) :
      (∑ idx : Fin (4 * (N * D)), (univarGateStep P N D t idx).wireCount) =
        ∑ p : Fin (N * D), ∑ s : Fin 4,
          (univarGateStep P N D t (e (p, s))).wireCount := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  rw [hsum_e (3 * j), hsum_e (3 * j + 1), hsum_e (3 * j + 2),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc ∑ p : Fin (N * D), ((∑ s : Fin 4, (univarGateStep P N D (3 * j) (e (p, s))).wireCount) +
        (∑ s : Fin 4, (univarGateStep P N D (3 * j + 1) (e (p, s))).wireCount) +
        (∑ s : Fin 4, (univarGateStep P N D (3 * j + 2) (e (p, s))).wireCount))
      = ∑ _p : Fin (N * D), 14 := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hs0 (s : Fin 4) : (e (p, s)).1 % 4 = s.1 := by
          rw [hcast, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.isLt]
        have ht0 : (3 * j) % 3 = 0 := by omega
        have ht1 : (3 * j + 1) % 3 = 1 := by omega
        have ht2 : (3 * j + 2) % 3 = 2 := by omega
        simp only [Fin.sum_univ_four, univarGateStep, hs0, ht0, ht1, ht2]
        norm_num
    _ = 14 * (N * D) := by simp [mul_comm]

/-- Wire-count, depth, width, and exact entrywise evaluation specification of `univarPolyCircuit`
(`lem:AC-construction-univar-poly`). -/
theorem univarPolyCircuit_spec {N D d : ℕ} {P : Polynomial ℝ} (hP : P ∈ univarPolySpace d) :
    IsCircuitOfType (N * D) (14 * d * (N * D)) (3 * d) (4 * (N * D)) (univarPolyCircuit N D d P) ∧
      ∀ u : Matrix (Fin N) (Fin D) ℝ,
        unflattenVec ((univarPolyCircuit N D d P).eval (flattenMat u)) =
          pointwiseLift (fun x ↦ P.eval x) u := by
  let C := univarPolyCircuit N D d P
  have hwire : C.wireCount ≤ 14 * d * (N * D) := by
    rw [LayeredCircuit.wireCount_def]
    let stepSum (t : ℕ) : ℕ := ∑ idx : Fin (4 * (N * D)), (univarGateStep P N D t idx).wireCount
    have hsplit : ∀ k : ℕ, (∑ t ∈ Finset.range (3 * k), stepSum t) = 14 * k * (N * D) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by ring,
            Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
          have h3 := univarGateStep_wireCount_three_layers P N D k
          dsimp [stepSum] at h3 ⊢
          linarith
    have hfin : (∑ t : Fin C.depth, ∑ idx : Fin C.width, (C.steps t idx).wireCount) =
        ∑ t ∈ Finset.range (3 * d), stepSum t := by
      rw [← Fin.sum_univ_eq_sum_range]; rfl
    rw [hfin, hsplit d]
  rw [isCircuitOfType_iff]
  refine ⟨⟨hwire, le_rfl, le_rfl⟩, fun u ↦ ?_⟩
  set x : Fin (N * D) → ℝ := flattenMat u
  have hInv : ∀ (j : ℕ), j ≤ d → ∀ (p : Fin (N * D)),
      C.layerVals x (3 * j) ⟨4 * p.1 + 0, by have := p.isLt; dsimp [C, univarPolyCircuit]; omega⟩ =
        x p ∧
      C.layerVals x (3 * j) ⟨4 * p.1 + 1, by have := p.isLt; dsimp [C, univarPolyCircuit]; omega⟩ =
        x p ^ j ∧
      C.layerVals x (3 * j) ⟨4 * p.1 + 3, by have := p.isLt; dsimp [C, univarPolyCircuit]; omega⟩ =
        ∑ m ∈ Finset.range (j + 1), P.coeff m * x p ^ m := by
    intro j
    induction j with
    | zero =>
        intro _ p
        have hm1 : (4 * p.1 + 1) % 4 = 1 := by omega
        have hm3 : (4 * p.1 + 3) % 4 = 3 := by omega
        refine ⟨?_, ?_, ?_⟩
        · simp [C, univarPolyCircuit]
        · simp [C, univarPolyCircuit, hm1]
        · simp [C, univarPolyCircuit, hm3]
    | succ j ih =>
        intro hj p
        obtain ⟨ih0, ih1, ih3⟩ := ih (Nat.le_of_succ_le hj) p
        have hlt0 : 4 * p.1 + 0 < 4 * (N * D) := by have := p.isLt; omega
        have hlt1 : 4 * p.1 + 1 < 4 * (N * D) := by have := p.isLt; omega
        have hlt2 : 4 * p.1 + 2 < 4 * (N * D) := by have := p.isLt; omega
        have hlt3 : 4 * p.1 + 3 < 4 * (N * D) := by have := p.isLt; omega
        have ht0 : 3 * j < C.depth := by dsimp [C, univarPolyCircuit]; omega
        have ht1 : 3 * j + 1 < C.depth := by dsimp [C, univarPolyCircuit]; omega
        have ht2 : 3 * j + 2 < C.depth := by dsimp [C, univarPolyCircuit]; omega
        have hd0 : (4 * p.1 + 0) / 4 = p.1 := by omega
        have hd1 : (4 * p.1 + 1) / 4 = p.1 := by omega
        have hd2 : (4 * p.1 + 2) / 4 = p.1 := by omega
        have hd3 : (4 * p.1 + 3) / 4 = p.1 := by omega
        have hm0 : (4 * p.1 + 0) % 4 = 0 := by omega
        have hm1 : (4 * p.1 + 1) % 4 = 1 := by omega
        have hm2 : (4 * p.1 + 2) % 4 = 2 := by omega
        have hm3 : (4 * p.1 + 3) % 4 = 3 := by omega
        have hr0_mod : (3 * j) % 3 = 0 := by omega
        have hr1_mod : (3 * j + 1) % 3 = 1 := by omega
        have hr2_mod : (3 * j + 2) % 3 = 2 := by omega
        have hdiv_j : (3 * j) / 3 = j := by omega
        have hs0 : C.layerVals x (3 * j + 1) ⟨4 * p.1 + 0, hlt0⟩ = x p := by
          rw [C.layerVals_succ_of_lt x ht0]
          simpa [C, univarPolyCircuit, univarGateStep, hd0, hm0, hr0_mod] using ih0
        have hs1 : C.layerVals x (3 * j + 1) ⟨4 * p.1 + 1, hlt1⟩ = x p ^ (j + 1) := by
          rw [C.layerVals_succ_of_lt x ht0]
          simpa [C, univarPolyCircuit, univarGateStep, hd1, hm1, hr0_mod, pow_succ] using
            congrArg₂ (· * ·) ih1 ih0
        have hs2 : C.layerVals x (3 * j + 1) ⟨4 * p.1 + 2, hlt2⟩ = P.coeff (j + 1) := by
          rw [C.layerVals_succ_of_lt x ht0]
          simp [C, univarPolyCircuit, univarGateStep, hm2, hr0_mod, hdiv_j]
        have hs3 : C.layerVals x (3 * j + 1) ⟨4 * p.1 + 3, hlt3⟩ =
            ∑ m ∈ Finset.range (j + 1), P.coeff m * x p ^ m := by
          rw [C.layerVals_succ_of_lt x ht0]
          simpa [C, univarPolyCircuit, univarGateStep, hd3, hm3, hr0_mod] using ih3
        have hr0 : C.layerVals x (3 * j + 2) ⟨4 * p.1 + 0, hlt0⟩ = x p := by
          rw [C.layerVals_succ_of_lt x ht1]
          simpa [C, univarPolyCircuit, univarGateStep, hd0, hm0, hr1_mod] using hs0
        have hr1 : C.layerVals x (3 * j + 2) ⟨4 * p.1 + 1, hlt1⟩ = x p ^ (j + 1) := by
          rw [C.layerVals_succ_of_lt x ht1]
          simpa [C, univarPolyCircuit, univarGateStep, hd1, hm1, hr1_mod] using hs1
        have hr2 : C.layerVals x (3 * j + 2) ⟨4 * p.1 + 2, hlt2⟩ =
            P.coeff (j + 1) * x p ^ (j + 1) := by
          rw [C.layerVals_succ_of_lt x ht1]
          simpa [C, univarPolyCircuit, univarGateStep, hd2, hm2, hr1_mod] using
            congrArg₂ (· * ·) hs2 hs1
        have hr3 : C.layerVals x (3 * j + 2) ⟨4 * p.1 + 3, hlt3⟩ =
            ∑ m ∈ Finset.range (j + 1), P.coeff m * x p ^ m := by
          rw [C.layerVals_succ_of_lt x ht1]
          simpa [C, univarPolyCircuit, univarGateStep, hd3, hm3, hr1_mod] using hs3
        refine ⟨?_, ?_, ?_⟩
        · rw [show 3 * (j + 1) = (3 * j + 2) + 1 by ring, C.layerVals_succ_of_lt x ht2]
          simpa [C, univarPolyCircuit, univarGateStep, hd0, hm0, hr2_mod] using hr0
        · rw [show 3 * (j + 1) = (3 * j + 2) + 1 by ring, C.layerVals_succ_of_lt x ht2]
          simpa [C, univarPolyCircuit, univarGateStep, hd1, hm1, hr2_mod] using hr1
        · rw [show 3 * (j + 1) = (3 * j + 2) + 1 by ring, C.layerVals_succ_of_lt x ht2,
            Finset.sum_range_succ]
          simpa [C, univarPolyCircuit, univarGateStep, hd3, hm3, hr2_mod] using
            congrArg₂ (· + ·) hr3 hr2
  have hdeg : P.natDegree < d + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hP))
  ext i j
  simp only [unflattenVec_apply, LayeredCircuit.eval_apply, pointwiseLift_apply]
  have hp := (hInv d le_rfl (finProdFinEquiv (i, j))).2.2
  rw [show C.depth = 3 * d from rfl]
  simpa [C, univarPolyCircuit, x, flattenMat_apply, Polynomial.eval_eq_sum_range' hdeg] using hp

/-- **Logarithmic-Layer Cyclic `BaseConv` Implementation of Univariate Polynomials**
(`cor:BC-univar-polys-log-layers`, cyclic form): simulates `univarPolyCircuit` via
`circuit_to_cyclicBaseConv`. -/
theorem bc_univar_polys_log_layers_cyclic {N D d : ℕ} (hD : 1 ≤ D) {P : Polynomial ℝ}
    (hP : P ∈ univarPolySpace d) :
    ∃ (ℓ N' : ℕ) (M : CyclicBaseConvNetwork N ℓ D N' D),
      ℓ ≤ 50 * (3 * d + 1) * (Nat.log 2 (max 2 (5 * (N * D))) + 1) ∧
      N' ≤ 64 * (5 * (N * D)) ∧
      (∀ t, InKaleidoscope 1 2 (M.layers t).W) ∧
      ∀ u : Matrix (Fin N) (Fin D) ℝ, M.eval u = pointwiseLift (fun x ↦ P.eval x) u := by
  obtain ⟨hC, hEval⟩ := univarPolyCircuit_spec (N := N) (D := D) (d := d) hP
  obtain ⟨ℓ, N', M, hℓ, hN', hK, hMEval⟩ :=
    circuit_to_cyclicBaseConv hD (univarPolyCircuit N D d P) hC
  have h5 : 4 * (N * D) + N * D = 5 * (N * D) := by ring
  rw [h5] at hℓ hN'
  exact ⟨ℓ, N', M, hℓ, hN', hK, fun u ↦ (hMEval u).trans (hEval u)⟩

/-- **Logarithmic-Layer Strictly Causal `BaseConv` Implementation of Univariate Polynomials**
(`cor:BC-univar-polys-log-layers`): simulates `univarPolyCircuit` via `circuit_to_baseConv`. -/
theorem bc_univar_polys_log_layers {N D d : ℕ} (hD : 1 ≤ D) {P : Polynomial ℝ}
    (hP : P ∈ univarPolySpace d) :
    ∃ (Δ' N' : ℕ) (M : BaseConvNetwork N Δ' D N' D),
      Δ' ≤ 150 * (3 * d + 1) * (Nat.log 2 (max 2 (5 * (N * D))) + 1) ∧
      N' ≤ 64 * (100 * (3 * d + 1) * (Nat.log 2 (max 2 (5 * (N * D))) + 1) + 1) *
        (5 * (N * D)) ∧
      (∀ t, InKaleidoscope 1 2 (M.layers t).W) ∧
      ∀ u : Matrix (Fin N) (Fin D) ℝ, M.eval u = pointwiseLift (fun x ↦ P.eval x) u := by
  obtain ⟨hC, hEval⟩ := univarPolyCircuit_spec (N := N) (D := D) (d := d) hP
  obtain ⟨Δ', N', M, hΔ', hN', hK, hMEval⟩ :=
    circuit_to_baseConv hD (univarPolyCircuit N D d P) hC
  have h5 : 4 * (N * D) + N * D = 5 * (N * D) := by ring
  rw [h5] at hΔ' hN'
  exact ⟨Δ', N', M, hΔ', hN', hK, fun u ↦ (hMEval u).trans (hEval u)⟩

/-! ### 3. `O(d)`-Layer `BaseConv` Polynomial Realization (`thm:BC-polys-const-layers`) -/

private def hornerVal (P : Polynomial ℝ) (d : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => P.coeff d
  | j + 1, x => hornerVal P d j x * x + P.coeff (d - 1 - j)

private theorem hornerVal_eq_sum (P : Polynomial ℝ) (d : ℕ) :
    ∀ j : ℕ, j ≤ d → ∀ x : ℝ,
      hornerVal P d j x = ∑ m ∈ Finset.range (j + 1), P.coeff (d - j + m) * x ^ m
  | 0, _, x => by simp [hornerVal]
  | j + 1, hj, x => by
      have ih := hornerVal_eq_sum P d j (Nat.le_of_succ_le hj) x
      rw [hornerVal, ih, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_range_succ']
      have hterm : ∀ m ∈ Finset.range (j + 1),
          P.coeff (d - j + m) * x ^ m * x =
            P.coeff (d - (j + 1) + (m + 1)) * x ^ (m + 1) := fun m _ ↦ by
        rw [show d - j + m = d - (j + 1) + (m + 1) by omega, pow_succ]; ring
      rw [Finset.sum_congr rfl hterm, pow_zero, mul_one,
        show d - 1 - j = d - (j + 1) + 0 by omega]

private def constBlockMat (N D : ℕ) (c : ℝ) : Matrix (Fin N) (Fin D) ℝ :=
  Matrix.of fun _ _ ↦ c

@[simp] private theorem constBlockMat_apply (N D : ℕ) (c : ℝ) (i : Fin N) (j : Fin D) :
    constBlockMat N D c i j = c := rfl

private theorem hadamard_stackEqual {N D : ℕ} (a₁ a₂ b₁ b₂ : Matrix (Fin N) (Fin D) ℝ) :
    Matrix.hadamard (stackEqual a₁ a₂) (stackEqual b₁ b₂) =
      stackEqual (Matrix.hadamard a₁ b₁) (Matrix.hadamard a₂ b₂) := by
  ext i j; simp only [Matrix.hadamard_apply, stackEqual_apply]; split_ifs <;> rfl

private theorem add_stackEqual {N D : ℕ} (a₁ a₂ b₁ b₂ : Matrix (Fin N) (Fin D) ℝ) :
    stackEqual a₁ a₂ + stackEqual b₁ b₂ = stackEqual (a₁ + b₁) (a₂ + b₂) := by
  ext i j; simp only [Matrix.add_apply, stackEqual_apply]; split_ifs <;> rfl

private theorem mul_one_stackEqual {N D : ℕ} (a₁ a₂ : Matrix (Fin N) (Fin D) ℝ) :
    stackEqual a₁ a₂ * (1 : Matrix (Fin D) (Fin D) ℝ) = stackEqual a₁ a₂ := Matrix.mul_one _

private def hornerInitLayer (N D d : ℕ) (P : Polynomial ℝ) : BaseConvLayer (2 * N) D where
  W := 1
  B₁ := stackEqual 0 (constBlockMat N D (P.coeff d))
  H := 0
  B₂ := stackEqual (constBlockMat N D 1) (constBlockMat N D 1)

private def hornerMulLayer (N D : ℕ) : BaseConvLayer (2 * N) D where
  W := 1
  B₁ := 0
  H := shiftDownKernel N D
  B₂ := stackEqual (constBlockMat N D 1) 0

private def hornerAddLayer (N D : ℕ) (c : ℝ) : BaseConvLayer (2 * N) D where
  W := 1
  B₁ := stackEqual 0 (constBlockMat N D c)
  H := 0
  B₂ := stackEqual (constBlockMat N D 1) (constBlockMat N D 1)

private def hornerLayerAt (N D d : ℕ) (P : Polynomial ℝ) (t : ℕ) : BaseConvLayer (2 * N) D :=
  if t = 0 then hornerInitLayer N D d P
  else if (t - 1) % 2 = 0 then hornerMulLayer N D
  else hornerAddLayer N D (P.coeff (d - 1 - (t - 1) / 2))

/-- Strictly causal `(1 + 2 * d)`-layer `BaseConvNetwork` with inner dimension `(2 * N, D)`
realizing entrywise polynomial evaluation of `P` via Horner's scheme
(`thm:BC-polys-const-layers`). -/
def univarPolyBaseConvNet (N D d : ℕ) (P : Polynomial ℝ) :
    BaseConvNetwork N (1 + 2 * d) D (2 * N) D where
  hN := by omega
  hD := le_rfl
  rowOff := N
  colOff := 0
  hRow := by omega
  hCol := (Nat.zero_add D).le
  layers t := hornerLayerAt N D d P t.1

/-- **Constant-Factor `O(d)`-Layer `BaseConv` Implementation of Univariate Polynomials**
(`thm:BC-polys-const-layers`): every `P ∈ univarPolySpace d` is realized exactly on
`Matrix (Fin N) (Fin D) ℝ` by `univarPolyBaseConvNet N D d P` with `1 + 2 * d` strictly causal
layers, inner length `2 * N`, and identity Kaleidoscope weights `InKaleidoscope 1 2`. -/
theorem bc_univar_polys_const_layers {N D d : ℕ} {P : Polynomial ℝ}
    (hP : P ∈ univarPolySpace d) :
    (∀ t, InKaleidoscope 1 2 ((univarPolyBaseConvNet N D d P).layers t).W) ∧
      ∀ u : Matrix (Fin N) (Fin D) ℝ,
        (univarPolyBaseConvNet N D d P).eval u = pointwiseLift (fun x ↦ P.eval x) u := by
  refine ⟨fun t ↦ ?_, fun u ↦ ?_⟩
  · change InKaleidoscope 1 2 (hornerLayerAt N D d P t.1).W
    dsimp [hornerLayerAt]
    split_ifs <;> simp [hornerInitLayer, hornerMulLayer, hornerAddLayer, one_inKaleidoscope]
  · have hzero : (zeroPadMat u : Matrix (Fin (2 * N)) (Fin D) ℝ) = stackEqual u 0 := by
      ext i j; simp only [zeroPadMat_apply, stackEqual_apply, Matrix.zero_apply]
      by_cases hi : i.1 < N <;> simp [hi, j.isLt]
    have hInit : (hornerInitLayer N D d P).eval (stackEqual u 0) =
        stackEqual u (pointwiseLift (hornerVal P d 0) u) := by
      ext i j
      simp only [hornerInitLayer, BaseConvLayer.eval_apply, mul_one_stackEqual,
        acyclicConv_zero_left, Matrix.zero_apply, zero_add, stackEqual_apply,
        constBlockMat_apply, pointwiseLift_apply, hornerVal]
      by_cases hi : i.1 < N <;> simp [hi]
    have hStep (j : ℕ) (acc : Matrix (Fin N) (Fin D) ℝ) :
        (hornerAddLayer N D (P.coeff (d - 1 - j))).eval ((hornerMulLayer N D).eval
          (stackEqual u acc)) =
          stackEqual u (Matrix.of fun r c ↦ acc r c * u r c + P.coeff (d - 1 - j)) := by
      have hM : (hornerMulLayer N D).eval (stackEqual u acc) =
          stackEqual u (Matrix.hadamard acc u) := by
        rw [BaseConvLayer.eval_def]
        dsimp only [hornerMulLayer]
        rw [Matrix.mul_one, add_zero, acyclicConv_shiftDownKernel_stackEqual, add_stackEqual,
          zero_add, add_zero, hadamard_stackEqual]
        congr 1
        ext r c
        simp
      have hA : (hornerAddLayer N D (P.coeff (d - 1 - j))).eval
          (stackEqual u (Matrix.hadamard acc u)) =
          stackEqual u (Matrix.of fun r c ↦ acc r c * u r c + P.coeff (d - 1 - j)) := by
        rw [BaseConvLayer.eval_def]
        dsimp only [hornerAddLayer]
        rw [Matrix.mul_one, acyclicConv_zero_left, zero_add, add_stackEqual, add_zero,
          hadamard_stackEqual]
        congr 1 <;> ext r c <;> simp
      rw [hM, hA]
    have hSeq : ∀ j : ℕ,
        evalLayerSeq (fun t : Fin (1 + 2 * j) ↦ hornerLayerAt N D d P t.1) (zeroPadMat u) =
          stackEqual u (pointwiseLift (hornerVal P d j) u) := by
      intro j
      induction j with
      | zero =>
          rw [evalLayerSeq_succ, evalLayerSeq_zero]
          dsimp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod]
          rw [show hornerLayerAt N D d P 0 = hornerInitLayer N D d P from ite_eq_left rfl, hzero]
          exact hInit
      | succ j ih =>
          change evalLayerSeq (fun t : Fin ((1 + 2 * j) + 2) ↦ hornerLayerAt N D d P t.1)
            (zeroPadMat u) = _
          rw [evalLayerSeq_succ_last, evalLayerSeq_succ_last]
          have hih : evalLayerSeq (fun i : Fin (1 + 2 * j) ↦
              hornerLayerAt N D d P i.castSucc.castSucc.1) (zeroPadMat u) =
              stackEqual u (pointwiseLift (hornerVal P d j) u) := ih
          have hL1 : hornerLayerAt N D d P (Fin.last (1 + 2 * j)).castSucc.1 =
              hornerMulLayer N D := by
            rw [hornerLayerAt, ite_eq_right (by simp), ite_eq_left (by simp)]
          have hL2 : hornerLayerAt N D d P (Fin.last (1 + 2 * j + 1)).1 =
              hornerAddLayer N D (P.coeff (d - 1 - j)) := by
            rw [hornerLayerAt, ite_eq_right (by simp), ite_eq_right (by simp)]
            congr 3; simp; omega
          rw [hih, hL1, hL2, hStep j (pointwiseLift (hornerVal P d j) u)]
          congr 1; ext r c; simp [hornerVal]
    have hdeg : P.natDegree < d + 1 :=
      Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hP))
    ext i c
    rw [BaseConvNetwork.eval_apply, sliceMat_apply]
    dsimp only [univarPolyBaseConvNet]
    rw [hSeq d, stackEqual_apply, dite_eq_right (show ¬ N + i.1 < N by omega)]
    simp_rw [pointwiseLift_apply]
    simp only [show N + i.1 - N = i.1 by omega, Fin.eta,
      hornerVal_eq_sum P d d le_rfl (u i c), Nat.sub_self, zero_add]
    exact (Polynomial.eval_eq_sum_range' hdeg (u i c)).symm

/-- **Univariate Universal Approximation by `BaseConv` (`prop:BC-approx-univar-func`)**:
for any `1 ≤ k`, `ε > 0`, and univariate `(k, L)`-smooth `fBar`, with
`d = univarSmoothDegBound k L ε`, there exists a `(N, 1 + 2 * d, D, 2 * N, D)` strictly causal
`BaseConv` network with `(BB^*)^1_2` weights approximating `pointwiseLift fBar` within `ε` in
`matSupNorm` on `matUnitCube N D`. -/
theorem bc_approx_univar_func {N D k : ℕ} (hk : 1 ≤ k) {L ε : ℝ} (hε : 0 < ε) (fBar : ℝ → ℝ)
    (hf : IsUnivarSmooth k L fBar) :
    let d : ℕ := univarSmoothDegBound k L ε
    ∃ M : BaseConvNetwork N (1 + 2 * d) D (2 * N) D,
      (∀ t, InKaleidoscope 1 2 (M.layers t).W) ∧
      ∀ u ∈ matUnitCube N D, matSupNorm (M.eval u - pointwiseLift fBar u) ≤ ε := by
  intro d
  obtain ⟨P, hP_mem, hP_err⟩ := pointwise_error_univar (N := N) (D := D) hk hε fBar hf
  obtain ⟨hK, hEval⟩ := bc_univar_polys_const_layers (N := N) (D := D) hP_mem
  exact ⟨univarPolyBaseConvNet N D d P, hK,
    fun u hu ↦ by rw [hEval u]; exact hP_err u hu⟩

end Papers.arxiv_2503_12295
