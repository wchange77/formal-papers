module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clauson Carvalho da Silva, Christian
   Lessig, "Variational symplectic diagonally implicit Runge-Kutta methods for isospectral
   systems", arXiv:2112.13721v1, https://arxiv.org/abs/2112.13721v1, DOI:
   https://doi.org/10.1007/s10543-022-00932-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.SymplecticDIRK

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete Symplectic DIRK Tableaux and Palindromic Order-4 Theory (`arXiv:2112.13721`)

Formalization of the general palindromic 4th-order reduction for symplectic diagonally implicit
Runge--Kutta (SDIRK) schemes and the concrete SDIRK Butcher tableaux used in the numerical
experiments of `arXiv:2112.13721` under **standard Lean axioms**:

1. **Palindromic 4th-order SDIRK reduction**: telescoping node-cube identity
   $3\sum_i b_i c_i^2 + \frac{1}{4}\sum_i b_i^3 = (\sum_i b_i)^3$, column-sum identity
   $\sum_i b_i a_{ij} = b_j(1 - c_j)$, equivalence between order 3 and $\sum_i b_i^3 = 0$ for
   order-1 symplectic DIRK weights, and sufficiency of $\sum_i b_i = 1$, $\sum_i b_i^3 = 0$, and
   palindromic symmetry $b_{\mathrm{rev}(i)} = b_i$ for all classical order-4 Butcher conditions.
2. **1-stage 2nd-order implicit midpoint summary**: properties of `implicitMidpointTableau`.
3. **2-stage 2nd-order SDIRK family**: `twoStageWeights α = ![α, 1 - α]` and
   `twoStageSymplecticDIRK α` (Kalogiratou--Monovasilis--Simos 2012), establishing node
   consistency, diagonal implicitness, symplecticity, special symplecticity (`α ≠ 0`, `α ≠ 1`),
   algebraic stability (`0 ≤ α ≤ 1`), universal order 2, and the order-3 barrier.
4. **Yoshida 3-stage 4th-order SDIRK summary**: packaging `yoshidaSymplecticDIRK` order-4 and
   non-algebraic-stability properties.
5. **Symmetric 7-stage 4th-order SDIRK**: `sevenStageGamma`, `sevenStageWeights`, and
   `sevenStageSymplecticDIRK` (Kalogiratou--Monovasilis--Simos 2012), proving order 4 via the
   palindromic reduction theorem and failure of algebraic stability via the negative middle weight.

## Main declarations

* **Palindromic reduction**: `three_mul_sum_weights_mul_nodes_sq_symplecticDIRK`,
  `sum_weights_mul_matrix_symplecticDIRK`, `symplecticDIRK_isOrderThree_iff_sum_cubes_eq_zero`,
  `symplecticDIRK_nodes_rev`, `palindromic_symplecticDIRK_orderFour`.
* **1-stage implicit midpoint**: `implicitMidpoint_sdirk_summary`.
* **2-stage family**: `twoStageWeights`, `twoStageWeights_def`, `twoStageWeights_zero`,
  `twoStageWeights_one`, `sum_twoStageWeights`, `twoStageSymplecticDIRK`,
  `twoStageSymplecticDIRK_def`, `twoStageSymplecticDIRK_weights`,
  `twoStageSymplecticDIRK_isNodeConsistent`, `twoStageSymplecticDIRK_isDiagonallyImplicit`,
  `twoStageSymplecticDIRK_isSymplecticTableau`,
  `twoStageSymplecticDIRK_isSpecialSymplecticTableau`,
  `twoStageSymplecticDIRK_isAlgebraicallyStable`, `twoStageSymplecticDIRK_isOrderTwo`,
  `not_twoStageSymplecticDIRK_isOrderThree`.
* **Yoshida 3-stage scheme**: `yoshidaSymplecticDIRK_summary`.
* **7-stage 4th-order scheme**: `sevenStageGamma`, `sevenStageGamma_def`,
  `sevenStageGamma_gt_one_sixth`, `sevenStageGamma_pos`, `one_sub_six_mul_sevenStageGamma_neg`,
  `sevenStageGamma_poly`, `sevenStageWeights`, `sevenStageWeights_def`, `sevenStageWeights_apply`,
  `sevenStageWeights_zero`, `sevenStageWeights_one`, `sevenStageWeights_two`,
  `sevenStageWeights_three`, `sevenStageWeights_four`, `sevenStageWeights_five`,
  `sevenStageWeights_six`, `sevenStageWeights_of_ne`, `sevenStageWeights_rev`,
  `sum_sevenStageWeights`, `sum_cubes_sevenStageWeights`, `sevenStageSymplecticDIRK`,
  `sevenStageSymplecticDIRK_def`, `sevenStageSymplecticDIRK_weights`,
  `sevenStageSymplecticDIRK_isNodeConsistent`, `sevenStageSymplecticDIRK_isDiagonallyImplicit`,
  `sevenStageSymplecticDIRK_isSymplecticTableau`,
  `sevenStageSymplecticDIRK_isSpecialSymplecticTableau`, `sevenStageSymplecticDIRK_isOrderThree`,
  `sevenStageSymplecticDIRK_orderFour`, `not_sevenStageSymplecticDIRK_isAlgebraicallyStable`.

## Source correspondence

* `intro.tex`: line 44 (7-stage 4th-order SDIRK).
* `numerics.tex`: line 29 (implicit midpoint, 2-stage 2nd-order
  SDIRK, and 7-stage 4th-order SDIRK of Kalogiratou--Monovasilis--Simos 2012).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2112_13721

open ButcherTableau

/-! ### 1. General Palindromic Symplectic DIRK Order-4 Reduction -/

section PalindromicOrderFour

private def partialSum {s : ℕ} (b : Fin s → ℝ) (k : Fin (s + 1)) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < k.1), b j

private lemma partialSum_zero {s : ℕ} (b : Fin s → ℝ) : partialSum b 0 = 0 := by
  have hfilt : Finset.univ.filter (fun j : Fin s ↦ j.1 < (0 : Fin (s + 1)).1) = ∅ := by
    ext j
    simp
  rw [partialSum, hfilt, Finset.sum_empty]

private lemma partialSum_last {s : ℕ} (b : Fin s → ℝ) :
    partialSum b (Fin.last s) = ∑ j : Fin s, b j := by
  have hfilt : Finset.univ.filter (fun j : Fin s ↦ j.1 < (Fin.last s).1) = Finset.univ := by
    ext j
    simp [Fin.val_last]
  rw [partialSum, hfilt]

private lemma partialSum_castSucc {s : ℕ} (b : Fin s → ℝ) (i : Fin s) :
    partialSum b i.castSucc = ∑ j ∈ Finset.Iio i, b j := by
  have hfilt : Finset.univ.filter (fun j : Fin s ↦ j.1 < i.castSucc.1) = Finset.Iio i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.val_castSucc]
    exact Fin.lt_def.symm
  rw [partialSum, hfilt]

private lemma partialSum_succ {s : ℕ} (b : Fin s → ℝ) (i : Fin s) :
    partialSum b i.succ = partialSum b i.castSucc + b i := by
  have hfilt : Finset.univ.filter (fun j : Fin s ↦ j.1 < i.succ.1) =
      insert i (Finset.univ.filter (fun j : Fin s ↦ j.1 < i.castSucc.1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff, le_iff_eq_or_lt, Fin.ext_iff, eq_comm]
  have hi_not : i ∉ Finset.univ.filter (fun j : Fin s ↦ j.1 < i.castSucc.1) := by
    simp [Fin.val_castSucc]
  rw [partialSum, hfilt, Finset.sum_insert hi_not, partialSum, add_comm]

private lemma nodes_eq_partialSum_add {s : ℕ} (b : Fin s → ℝ) (i : Fin s) :
    (symplecticDIRK b).nodes i = partialSum b i.castSucc + b i / 2 := by
  rw [symplecticDIRK_nodes, partialSum_castSucc]

private lemma sum_cube_prefix_eq {s : ℕ} (b : Fin s → ℝ) (k : Fin (s + 1)) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < k.1),
      (3 * b j * (symplecticDIRK b).nodes j ^ 2 + (1 / 4 : ℝ) * b j ^ 3)) =
      partialSum b k ^ 3 := by
  induction k using Fin.induction with
  | zero =>
      have hfilt : Finset.univ.filter (fun j : Fin s ↦ j.1 < (0 : Fin (s + 1)).1) = ∅ := by
        ext j
        simp
      rw [hfilt, Finset.sum_empty, partialSum_zero, zero_pow (by decide)]
  | succ i ih =>
      have hfilt : Finset.univ.filter (fun j : Fin s ↦ j.1 < i.succ.1) =
          insert i (Finset.univ.filter (fun j : Fin s ↦ j.1 < i.castSucc.1)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff, le_iff_eq_or_lt, Fin.ext_iff, eq_comm]
      have hi_not : i ∉ Finset.univ.filter (fun j : Fin s ↦ j.1 < i.castSucc.1) := by
        simp [Fin.val_castSucc]
      rw [hfilt, Finset.sum_insert hi_not, ih, partialSum_succ, nodes_eq_partialSum_add]
      ring

/-- Telescoping node-cube identity for any symplectic DIRK weight vector `b`:
`3 * ∑_i b_i c_i^2 + (1 / 4) * ∑_i b_i^3 = (∑_i b_i)^3`. -/
theorem three_mul_sum_weights_mul_nodes_sq_symplecticDIRK {s : ℕ} (b : Fin s → ℝ) :
    3 * (∑ i : Fin s, b i * (symplecticDIRK b).nodes i ^ 2) +
      (1 / 4 : ℝ) * (∑ i : Fin s, b i ^ 3) = (∑ i : Fin s, b i) ^ 3 := by
  have hlast := sum_cube_prefix_eq b (Fin.last s)
  have hfilt : Finset.univ.filter (fun j : Fin s ↦ j.1 < (Fin.last s).1) = Finset.univ := by
    ext j
    simp [Fin.val_last]
  rw [hfilt, partialSum_last] at hlast
  simp_rw [Finset.sum_add_distrib, mul_assoc (3 : ℝ), ← Finset.mul_sum] at hlast
  exact hlast

/-- Column-sum identity for `symplecticDIRK b` with unit weight sum:
`∑_i b_i a_{ij} = b_j (1 - c_j)` for every stage `j`. -/
theorem sum_weights_mul_matrix_symplecticDIRK {s : ℕ} {b : Fin s → ℝ}
    (hb : (∑ i : Fin s, b i) = 1) (j : Fin s) :
    (∑ i : Fin s, b i * (symplecticDIRK b).matrix i j) =
      b j * (1 - (symplecticDIRK b).nodes j) := by
  have hsymp := isSymplecticTableau_iff_forall.mp (symplecticDIRK_isSymplecticTableau b)
  have hnc := isNodeConsistent_iff.mp (symplecticDIRK_isNodeConsistent b) j
  have hterm : ∀ i : Fin s,
      b i * (symplecticDIRK b).matrix i j = b j * b i - b j * (symplecticDIRK b).matrix j i := by
    intro i
    have hij := hsymp i j
    simp only [symplecticDIRK_weights] at hij
    linarith
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hb, ← hnc]
  ring

/-- For an order-1 weight vector (`∑_i b_i = 1`), `symplecticDIRK b` satisfies the classical
order-3 Butcher conditions if and only if `∑_i b_i^3 = 0`. -/
theorem symplecticDIRK_isOrderThree_iff_sum_cubes_eq_zero {s : ℕ} {b : Fin s → ℝ}
    (hb : (∑ i : Fin s, b i) = 1) :
    (symplecticDIRK b).IsOrderThree ↔ (∑ i : Fin s, b i ^ 3) = 0 := by
  have h1 : (symplecticDIRK b).IsOrderOne := by
    rw [isOrderOne_iff, symplecticDIRK_weights]
    exact hb
  have h2 : (symplecticDIRK b).IsOrderTwo := (symplecticDIRK_isOrderTwo_iff_isOrderOne b).mpr h1
  have hsum2 : (∑ i : Fin s, b i * (symplecticDIRK b).nodes i) = 1 / 2 := by
    simpa only [symplecticDIRK_weights] using (isOrderTwo_iff.mp h2).2
  have hcube := three_mul_sum_weights_mul_nodes_sq_symplecticDIRK b
  rw [hb, one_pow] at hcube
  constructor
  · intro h3
    have hquad := (isOrderThree_iff.mp h3).2.1
    simp only [symplecticDIRK_weights] at hquad
    linarith
  · intro hb3
    have hquad_b : (∑ i : Fin s, b i * (symplecticDIRK b).nodes i ^ 2) = 1 / 3 := by linarith
    have hquad : (∑ i : Fin s, (symplecticDIRK b).weights i *
        (symplecticDIRK b).nodes i ^ 2) = 1 / 3 := by
      simpa only [symplecticDIRK_weights] using hquad_b
    have htree : (∑ i : Fin s, ∑ j : Fin s,
        (symplecticDIRK b).weights i * (symplecticDIRK b).matrix i j *
          (symplecticDIRK b).nodes j) = 1 / 6 := by
      simp only [symplecticDIRK_weights]
      rw [Finset.sum_comm]
      have hcol : ∀ j : Fin s,
          (∑ i : Fin s, b i * (symplecticDIRK b).matrix i j * (symplecticDIRK b).nodes j) =
            b j * (symplecticDIRK b).nodes j - b j * (symplecticDIRK b).nodes j ^ 2 := by
        intro j
        rw [← Finset.sum_mul, sum_weights_mul_matrix_symplecticDIRK hb j]
        ring
      simp_rw [hcol, Finset.sum_sub_distrib]
      linarith [hsum2, hquad_b]
    exact ⟨h2, hquad, htree⟩

/-- Palindromic reflection of nodes: if `∑_i b_i = 1` and `b (Fin.rev i) = b i` for all `i`,
then `(symplecticDIRK b).nodes (Fin.rev i) = 1 - (symplecticDIRK b).nodes i`. -/
theorem symplecticDIRK_nodes_rev {s : ℕ} {b : Fin s → ℝ} (hb : (∑ i : Fin s, b i) = 1)
    (hpal : ∀ i : Fin s, b (Fin.rev i) = b i) (i : Fin s) :
    (symplecticDIRK b).nodes (Fin.rev i) = 1 - (symplecticDIRK b).nodes i := by
  have hrev_sum : (∑ j ∈ Finset.Iio (Fin.rev i), b j) = ∑ k ∈ Finset.Ioi i, b k := by
    refine Finset.sum_bij (fun j _ ↦ Fin.rev j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Iio, Fin.lt_def, Fin.val_rev] at hj
      simp only [Finset.mem_Ioi, Fin.lt_def, Fin.val_rev]
      omega
    · intro _ _ _ _ h
      exact Fin.rev_injective h
    · intro k hk
      refine ⟨Fin.rev k, ?_, Fin.rev_rev k⟩
      simp only [Finset.mem_Ioi, Fin.lt_def] at hk
      simp only [Finset.mem_Iio, Fin.lt_def, Fin.val_rev]
      omega
    · intro j _
      exact (hpal j).symm
  have hpart : (∑ j : Fin s, b j) =
      (∑ j ∈ Finset.Iio i, b j) + b i + (∑ j ∈ Finset.Ioi i, b j) := by
    have hsplit : ∀ j : Fin s,
        b j = (if j < i then b j else 0) + (if i = j then b j else 0) +
          (if i < j then b j else 0) := by
      intro j
      rcases lt_trichotomy j i with hji | rfl | hij
      · rw [ite_eq_left hji, ite_eq_right hji.ne', ite_eq_right (not_lt_of_gt hji)]
        ring
      · rw [ite_eq_right (lt_irrefl j), ite_eq_left rfl]
        ring
      · rw [ite_eq_right (not_lt_of_gt hij), ite_eq_right hij.ne, ite_eq_left hij]
        ring
    have hIio : Finset.univ.filter (fun j : Fin s ↦ j < i) = Finset.Iio i := by
      ext j
      simp
    have hIoi : Finset.univ.filter (fun j : Fin s ↦ i < j) = Finset.Ioi i := by
      ext j
      simp
    calc (∑ j : Fin s, b j)
        = ∑ j : Fin s, ((if j < i then b j else 0) + (if i = j then b j else 0) +
            (if i < j then b j else 0)) := Finset.sum_congr rfl fun j _ ↦ hsplit j
      _ = (∑ j : Fin s, if j < i then b j else 0) +
            (∑ j : Fin s, if i = j then b j else 0) +
            (∑ j : Fin s, if i < j then b j else 0) := by
          simp_rw [Finset.sum_add_distrib]
      _ = (∑ j ∈ Finset.Iio i, b j) + b i + (∑ j ∈ Finset.Ioi i, b j) := by
          rw [← Finset.sum_filter, hIio, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i),
            ← Finset.sum_filter, hIoi]
  rw [symplecticDIRK_nodes, symplecticDIRK_nodes, hrev_sum, hpal i]
  linarith [hb, hpart]

/-- **Palindromic 4th-Order Symplectic DIRK Reduction**: if `∑_i b_i = 1`, `∑_i b_i^3 = 0`, and
`b (Fin.rev i) = b i` for all `i`, then `symplecticDIRK b` satisfies `IsOrderThree` and all four
classical 4th-order Butcher tree conditions. -/
theorem palindromic_symplecticDIRK_orderFour {s : ℕ} {b : Fin s → ℝ}
    (hb1 : (∑ i : Fin s, b i) = 1) (hb3 : (∑ i : Fin s, b i ^ 3) = 0)
    (hpal : ∀ i : Fin s, b (Fin.rev i) = b i) :
    (symplecticDIRK b).IsOrderThree ∧
      (∑ i : Fin s, (symplecticDIRK b).weights i * (symplecticDIRK b).nodes i ^ 3) = 1 / 4 ∧
      (∑ i : Fin s, ∑ j : Fin s, (symplecticDIRK b).weights i * (symplecticDIRK b).nodes i *
        (symplecticDIRK b).matrix i j * (symplecticDIRK b).nodes j) = 1 / 8 ∧
      (∑ i : Fin s, ∑ j : Fin s, (symplecticDIRK b).weights i *
        (symplecticDIRK b).matrix i j * (symplecticDIRK b).nodes j ^ 2) = 1 / 12 ∧
      (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s, (symplecticDIRK b).weights i *
        (symplecticDIRK b).matrix i j * (symplecticDIRK b).matrix j k *
        (symplecticDIRK b).nodes k) = 1 / 24 := by
  let c : Fin s → ℝ := (symplecticDIRK b).nodes
  let a : Fin s → Fin s → ℝ := (symplecticDIRK b).matrix
  have h3 : (symplecticDIRK b).IsOrderThree :=
    (symplecticDIRK_isOrderThree_iff_sum_cubes_eq_zero hb1).mpr hb3
  have hsum2 : (∑ i : Fin s, b i * c i) = 1 / 2 := by
    simpa only [c, symplecticDIRK_weights] using (isOrderTwo_iff.mp h3.isOrderTwo).2
  have hsum3 : (∑ i : Fin s, b i * c i ^ 2) = 1 / 3 := by
    simpa only [c, symplecticDIRK_weights] using (isOrderThree_iff.mp h3).2.1
  have htree3 : (∑ i : Fin s, ∑ j : Fin s, b i * a i j * c j) = 1 / 6 := by
    simpa only [a, c, symplecticDIRK_weights] using (isOrderThree_iff.mp h3).2.2
  have hbushy : (∑ i : Fin s, b i * c i ^ 3) = 1 / 4 := by
    have hrev : (∑ i : Fin s, b i * c i ^ 3) =
        ∑ i : Fin s, b (Fin.rev i) * c (Fin.rev i) ^ 3 := by
      refine Finset.sum_bij (fun i _ ↦ Fin.rev i) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.rev_injective h)
        (fun j _ ↦ ⟨Fin.rev j, Finset.mem_univ _, Fin.rev_rev j⟩) ?_
      intro i _
      rw [Fin.rev_rev]
    have hpal_c : ∀ i : Fin s,
        b (Fin.rev i) * c (Fin.rev i) ^ 3 =
          b i - 3 * (b i * c i) + 3 * (b i * c i ^ 2) - b i * c i ^ 3 := by
      intro i
      rw [hpal i, show c (Fin.rev i) = 1 - c i from symplecticDIRK_nodes_rev hb1 hpal i]
      ring
    simp_rw [hpal_c, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum] at hrev
    linarith [hb1, hsum2, hsum3]
  have hmixed : (∑ i : Fin s, ∑ j : Fin s, b i * c i * a i j * c j) = 1 / 8 := by
    have hsymp := isSymplecticTableau_iff_forall.mp (symplecticDIRK_isSymplecticTableau b)
    have hdouble : 2 * (∑ i : Fin s, ∑ j : Fin s, b i * c i * a i j * c j) =
        ∑ i : Fin s, ∑ j : Fin s,
          (b i * c i * a i j * c j + b j * c j * a j i * c i) := by
      simp_rw [Finset.sum_add_distrib]
      rw [two_mul]
      conv_lhs =>
        rhs
        rw [Finset.sum_comm]
    have hpair : ∀ i j : Fin s,
        b i * c i * a i j * c j + b j * c j * a j i * c i = (b i * c i) * (b j * c j) := by
      intro i j
      have hij := hsymp i j
      simp only [symplecticDIRK_weights] at hij
      change b i * a i j + b j * a j i - b i * b j = 0 at hij
      linear_combination (c i * c j) * hij
    simp_rw [hpair, ← Finset.mul_sum, ← Finset.sum_mul, hsum2] at hdouble
    linarith
  have htall : (∑ i : Fin s, ∑ j : Fin s, b i * a i j * c j ^ 2) = 1 / 12 := by
    rw [Finset.sum_comm]
    have hcol : ∀ j : Fin s,
        (∑ i : Fin s, b i * a i j * c j ^ 2) = b j * c j ^ 2 - b j * c j ^ 3 := by
      intro j
      rw [← Finset.sum_mul, sum_weights_mul_matrix_symplecticDIRK hb1 j]
      ring
    simp_rw [hcol, Finset.sum_sub_distrib]
    linarith [hsum3, hbushy]
  have hchain : (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s, b i * a i j * a j k * c k) = 1 / 24 := by
    have hswap : (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s, b i * a i j * a j k * c k) =
        ∑ j : Fin s, (∑ i : Fin s, b i * a i j) * ∑ k : Fin s, a j k * c k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hterm : ∀ i : Fin s,
          (∑ k : Fin s, b i * a i j * a j k * c k) =
            (b i * a i j) * ∑ k : Fin s, a j k * c k := fun i ↦ by
        simp_rw [mul_assoc, ← Finset.mul_sum]
      simp_rw [hterm, ← Finset.sum_mul]
    have hcol : ∀ j : Fin s,
        (∑ i : Fin s, b i * a i j) * (∑ k : Fin s, a j k * c k) =
          (∑ k : Fin s, b j * a j k * c k) - ∑ k : Fin s, b j * c j * a j k * c k := by
      intro j
      rw [sum_weights_mul_matrix_symplecticDIRK hb1 j, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change b j * (1 - c j) * (a j k * c k) = b j * a j k * c k - b j * c j * a j k * c k
      ring
    rw [hswap]
    simp_rw [hcol, Finset.sum_sub_distrib]
    linarith [htree3, hmixed]
  refine ⟨h3, ?_, ?_, ?_, ?_⟩
  · simpa only [c, symplecticDIRK_weights] using hbushy
  · simpa only [a, c, symplecticDIRK_weights] using hmixed
  · simpa only [a, c, symplecticDIRK_weights] using htall
  · simpa only [a, c, symplecticDIRK_weights] using hchain

end PalindromicOrderFour

/-! ### 2. 1-Stage 2nd-Order Implicit Midpoint Summary -/

section ImplicitMidpoint

/-- Complete SDIRK summary for `implicitMidpointTableau`: coincidence with
`symplecticDIRK (fun _ : Fin 1 ↦ 1)`, node consistency, diagonal implicitness, special
symplecticity, algebraic stability, order 2, and unit weight sum. -/
theorem implicitMidpoint_sdirk_summary :
    symplecticDIRK (fun _ : Fin 1 ↦ (1 : ℝ)) = implicitMidpointTableau ∧
      implicitMidpointTableau.IsNodeConsistent ∧
      implicitMidpointTableau.IsDiagonallyImplicit ∧
      implicitMidpointTableau.IsSpecialSymplecticTableau ∧
      implicitMidpointTableau.IsAlgebraicallyStable ∧
      implicitMidpointTableau.IsOrderTwo ∧
      (∑ i : Fin 1, implicitMidpointTableau.weights i) = 1 :=
  ⟨symplecticDIRK_one_eq_implicitMidpoint,
    implicitMidpointTableau_isNodeConsistent,
    implicitMidpointTableau_isDiagonallyImplicit,
    implicitMidpointTableau_isSpecialSymplecticTableau,
    implicitMidpointTableau_isAlgebraicallyStable,
    implicitMidpointTableau_isOrderTwo,
    isOrderOne_iff.mp implicitMidpointTableau_isOrderTwo.isOrderOne⟩

end ImplicitMidpoint

/-! ### 3. 2-Stage 2nd-Order SDIRK Family -/

section TwoStageSDIRK

/-- Weight vector `![α, 1 - α]` for the 2-stage 2nd-order symplectic DIRK family. -/
noncomputable def twoStageWeights (α : ℝ) : Fin 2 → ℝ := ![α, 1 - α]

/-- Definitional unfolding of `twoStageWeights`. -/
lemma twoStageWeights_def (α : ℝ) : twoStageWeights α = ![α, 1 - α] := by rfl

/-- First weight `(twoStageWeights α) 0 = α`. -/
@[simp, grind =] lemma twoStageWeights_zero (α : ℝ) : twoStageWeights α 0 = α := by rfl

/-- Second weight `(twoStageWeights α) 1 = 1 - α`. -/
@[simp, grind =] lemma twoStageWeights_one (α : ℝ) : twoStageWeights α 1 = 1 - α := by rfl

/-- Unit weight sum `∑ i, twoStageWeights α i = 1` for every `α : ℝ`. -/
theorem sum_twoStageWeights (α : ℝ) : (∑ i : Fin 2, twoStageWeights α i) = 1 := by
  rw [Fin.sum_univ_two, twoStageWeights_zero, twoStageWeights_one]
  ring

/-- 2-stage 2nd-order symplectic DIRK Butcher tableau `symplecticDIRK (twoStageWeights α)`
(Kalogiratou--Monovasilis--Simos 2012). -/
noncomputable def twoStageSymplecticDIRK (α : ℝ) : ButcherTableau 2 :=
  symplecticDIRK (twoStageWeights α)

/-- Definitional unfolding of `twoStageSymplecticDIRK`. -/
lemma twoStageSymplecticDIRK_def (α : ℝ) :
    twoStageSymplecticDIRK α = symplecticDIRK (twoStageWeights α) := by rfl

/-- Weight vector of `twoStageSymplecticDIRK α`. -/
@[simp, grind =] lemma twoStageSymplecticDIRK_weights (α : ℝ) :
    (twoStageSymplecticDIRK α).weights = twoStageWeights α := by rfl

/-- `twoStageSymplecticDIRK α` is node-consistent for every `α : ℝ`. -/
theorem twoStageSymplecticDIRK_isNodeConsistent (α : ℝ) :
    (twoStageSymplecticDIRK α).IsNodeConsistent :=
  symplecticDIRK_isNodeConsistent (twoStageWeights α)

/-- `twoStageSymplecticDIRK α` is diagonally implicit for every `α : ℝ`. -/
theorem twoStageSymplecticDIRK_isDiagonallyImplicit (α : ℝ) :
    (twoStageSymplecticDIRK α).IsDiagonallyImplicit :=
  symplecticDIRK_isDiagonallyImplicit (twoStageWeights α)

/-- `twoStageSymplecticDIRK α` is a symplectic Butcher tableau for every `α : ℝ`. -/
theorem twoStageSymplecticDIRK_isSymplecticTableau (α : ℝ) :
    (twoStageSymplecticDIRK α).IsSymplecticTableau :=
  symplecticDIRK_isSymplecticTableau (twoStageWeights α)

/-- `twoStageSymplecticDIRK α` is a special symplectic Butcher tableau whenever `α ≠ 0` and
`α ≠ 1`. -/
theorem twoStageSymplecticDIRK_isSpecialSymplecticTableau {α : ℝ} (h0 : α ≠ 0) (h1 : α ≠ 1) :
    (twoStageSymplecticDIRK α).IsSpecialSymplecticTableau := by
  refine symplecticDIRK_isSpecialSymplecticTableau fun i ↦ ?_
  fin_cases i
  · exact h0
  · exact sub_ne_zero.mpr h1.symm

/-- `twoStageSymplecticDIRK α` is algebraically stable whenever `0 ≤ α` and `α ≤ 1`. -/
theorem twoStageSymplecticDIRK_isAlgebraicallyStable {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    (twoStageSymplecticDIRK α).IsAlgebraicallyStable := by
  refine symplecticDIRK_isAlgebraicallyStable fun i ↦ ?_
  fin_cases i
  · exact h0
  · exact sub_nonneg.mpr h1

/-- `twoStageSymplecticDIRK α` satisfies the classical order-2 Butcher conditions for every
`α : ℝ`. -/
theorem twoStageSymplecticDIRK_isOrderTwo (α : ℝ) :
    (twoStageSymplecticDIRK α).IsOrderTwo := by
  rw [twoStageSymplecticDIRK_def, symplecticDIRK_isOrderTwo_iff_isOrderOne, isOrderOne_iff,
    symplecticDIRK_weights]
  exact sum_twoStageWeights α

/-- **2-Stage Order-3 Barrier**: no parameter `α : ℝ` makes `twoStageSymplecticDIRK α` satisfy
the classical order-3 Butcher conditions. -/
theorem not_twoStageSymplecticDIRK_isOrderThree (α : ℝ) :
    ¬ (twoStageSymplecticDIRK α).IsOrderThree :=
  not_isOrderThree_symplecticDIRK_two (twoStageWeights α)

end TwoStageSDIRK

/-! ### 4. Yoshida 3-Stage 4th-Order SDIRK Summary -/

section YoshidaSummary

/-- Summary of `yoshidaSymplecticDIRK`: node consistency, diagonal implicitness, special
symplecticity, classical order-3 and all four order-4 tree conditions, failure of algebraic
stability, and unit weight sum. -/
theorem yoshidaSymplecticDIRK_summary :
    yoshidaSymplecticDIRK.IsNodeConsistent ∧
      yoshidaSymplecticDIRK.IsDiagonallyImplicit ∧
      yoshidaSymplecticDIRK.IsSpecialSymplecticTableau ∧
      yoshidaSymplecticDIRK.IsOrderThree ∧
      (∑ i : Fin 3, yoshidaSymplecticDIRK.weights i * yoshidaSymplecticDIRK.nodes i ^ 3) =
        1 / 4 ∧
      (∑ i : Fin 3, ∑ j : Fin 3,
        yoshidaSymplecticDIRK.weights i * yoshidaSymplecticDIRK.nodes i *
          yoshidaSymplecticDIRK.matrix i j * yoshidaSymplecticDIRK.nodes j) = 1 / 8 ∧
      (∑ i : Fin 3, ∑ j : Fin 3,
        yoshidaSymplecticDIRK.weights i * yoshidaSymplecticDIRK.matrix i j *
          yoshidaSymplecticDIRK.nodes j ^ 2) = 1 / 12 ∧
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        yoshidaSymplecticDIRK.weights i * yoshidaSymplecticDIRK.matrix i j *
          yoshidaSymplecticDIRK.matrix j k * yoshidaSymplecticDIRK.nodes k) = 1 / 24 ∧
      ¬ yoshidaSymplecticDIRK.IsAlgebraicallyStable ∧
      (∑ i : Fin 3, yoshidaWeights i) = 1 :=
  ⟨yoshidaSymplecticDIRK_isNodeConsistent,
    yoshidaSymplecticDIRK_isDiagonallyImplicit,
    yoshidaSymplecticDIRK_isSpecialSymplecticTableau,
    yoshidaSymplecticDIRK_isOrderThree,
    yoshidaSymplecticDIRK_orderFour_bushy,
    yoshidaSymplecticDIRK_orderFour_mixed,
    yoshidaSymplecticDIRK_orderFour_tall,
    yoshidaSymplecticDIRK_orderFour_chain,
    not_yoshidaSymplecticDIRK_isAlgebraicallyStable,
    by simpa only [yoshidaSymplecticDIRK_def, symplecticDIRK_weights] using
      isOrderOne_iff.mp yoshidaSymplecticDIRK_isOrderThree.isOrderOne⟩

end YoshidaSummary

/-! ### 5. Symmetric 7-Stage 4th-Order SDIRK -/

section SevenStageSDIRK

/-- Stage weight parameter `γ = (6 - 6^{1/3})⁻¹` for the symmetric 7-stage 4th-order SDIRK
scheme. -/
noncomputable def sevenStageGamma : ℝ := 1 / (6 - (6 : ℝ) ^ (1 / 3 : ℝ))

/-- Definitional unfolding of `sevenStageGamma`. -/
lemma sevenStageGamma_def : sevenStageGamma = 1 / (6 - (6 : ℝ) ^ (1 / 3 : ℝ)) := by rfl

private lemma cbrt_six_gt_one : (1 : ℝ) < (6 : ℝ) ^ (1 / 3 : ℝ) :=
  Real.one_lt_rpow (by norm_num) (by norm_num)

private lemma cbrt_six_lt_six : (6 : ℝ) ^ (1 / 3 : ℝ) < 6 := by
  simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 6)
    (by norm_num : (1 / 3 : ℝ) < 1)

private lemma cbrt_six_pow_three : ((6 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 6 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
  norm_num

/-- Strict lower bound `1 / 6 < sevenStageGamma`. -/
theorem sevenStageGamma_gt_one_sixth : 1 / 6 < sevenStageGamma := by
  rw [sevenStageGamma_def]
  exact one_div_lt_one_div_of_lt (by linarith [cbrt_six_lt_six]) (by linarith [cbrt_six_gt_one])

/-- Positivity `0 < sevenStageGamma`. -/
theorem sevenStageGamma_pos : 0 < sevenStageGamma := by
  linarith [sevenStageGamma_gt_one_sixth]

/-- Strict negativity `1 - 6 * sevenStageGamma < 0` of the central 7-stage weight. -/
theorem one_sub_six_mul_sevenStageGamma_neg : 1 - 6 * sevenStageGamma < 0 := by
  linarith [sevenStageGamma_gt_one_sixth]

/-- Defining cubic identity `210 γ^3 - 108 γ^2 + 18 γ - 1 = 0` satisfied by
`sevenStageGamma`. -/
theorem sevenStageGamma_poly :
    210 * sevenStageGamma ^ 3 - 108 * sevenStageGamma ^ 2 + 18 * sevenStageGamma - 1 = 0 := by
  have hd : 6 - (6 : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := by linarith [cbrt_six_lt_six]
  have hmul : sevenStageGamma * (6 - (6 : ℝ) ^ (1 / 3 : ℝ)) = 1 := by
    rw [sevenStageGamma_def, one_div_mul_cancel hd]
  have hrel : (6 : ℝ) ^ (1 / 3 : ℝ) * sevenStageGamma = 6 * sevenStageGamma - 1 := by linarith
  have hpow : ((6 : ℝ) ^ (1 / 3 : ℝ) * sevenStageGamma) ^ 3 = (6 * sevenStageGamma - 1) ^ 3 :=
    congrArg (· ^ 3) hrel
  rw [mul_pow, cbrt_six_pow_three] at hpow
  linarith

/-- Palindromic 7-stage weight vector `(γ, γ, γ, 1 - 6γ, γ, γ, γ)` of the 4th-order SDIRK
scheme. -/
noncomputable def sevenStageWeights : Fin 7 → ℝ :=
  fun i ↦ if i.1 = 3 then 1 - 6 * sevenStageGamma else sevenStageGamma

/-- Definitional unfolding of `sevenStageWeights`. -/
lemma sevenStageWeights_def :
    sevenStageWeights =
      fun i : Fin 7 ↦ if i.1 = 3 then 1 - 6 * sevenStageGamma else sevenStageGamma := by rfl

/-- Componentwise formula for `sevenStageWeights`. -/
lemma sevenStageWeights_apply (i : Fin 7) :
    sevenStageWeights i = if i.1 = 3 then 1 - 6 * sevenStageGamma else sevenStageGamma := by rfl

/-- Weight `sevenStageWeights 0 = sevenStageGamma`. -/
@[simp, grind =] lemma sevenStageWeights_zero : sevenStageWeights 0 = sevenStageGamma := by
  simp [sevenStageWeights_apply]

/-- Weight `sevenStageWeights 1 = sevenStageGamma`. -/
@[simp, grind =] lemma sevenStageWeights_one : sevenStageWeights 1 = sevenStageGamma := by
  simp [sevenStageWeights_apply]

/-- Weight `sevenStageWeights 2 = sevenStageGamma`. -/
@[simp, grind =] lemma sevenStageWeights_two : sevenStageWeights 2 = sevenStageGamma := by
  simp [sevenStageWeights_apply]

/-- Central weight `sevenStageWeights 3 = 1 - 6 * sevenStageGamma`. -/
@[simp, grind =] lemma sevenStageWeights_three :
    sevenStageWeights 3 = 1 - 6 * sevenStageGamma := by
  simp [sevenStageWeights_apply]

/-- Weight `sevenStageWeights 4 = sevenStageGamma`. -/
@[simp, grind =] lemma sevenStageWeights_four : sevenStageWeights 4 = sevenStageGamma := by
  simp [sevenStageWeights_apply]

/-- Weight `sevenStageWeights 5 = sevenStageGamma`. -/
@[simp, grind =] lemma sevenStageWeights_five : sevenStageWeights 5 = sevenStageGamma := by
  simp [sevenStageWeights_apply]

/-- Weight `sevenStageWeights 6 = sevenStageGamma`. -/
@[simp, grind =] lemma sevenStageWeights_six : sevenStageWeights 6 = sevenStageGamma := by
  simp [sevenStageWeights_apply]

/-- Off-center evaluation `sevenStageWeights i = sevenStageGamma` for `i ≠ 3`. -/
lemma sevenStageWeights_of_ne {i : Fin 7} (hi : i ≠ 3) :
    sevenStageWeights i = sevenStageGamma := by
  rw [sevenStageWeights_apply, ite_eq_right]
  intro h
  exact absurd (Fin.ext h) hi

/-- Palindromic symmetry `sevenStageWeights (Fin.rev i) = sevenStageWeights i`. -/
theorem sevenStageWeights_rev (i : Fin 7) :
    sevenStageWeights (Fin.rev i) = sevenStageWeights i := by
  fin_cases i <;> simp

private lemma sum_fin_seven (f : Fin 7 → ℝ) :
    (∑ i : Fin 7, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + f 6))))) = _
  ring

/-- Unit weight sum `∑ i, sevenStageWeights i = 1`. -/
theorem sum_sevenStageWeights : (∑ i : Fin 7, sevenStageWeights i) = 1 := by
  rw [sum_fin_seven]
  simp only [sevenStageWeights_zero, sevenStageWeights_one, sevenStageWeights_two,
    sevenStageWeights_three, sevenStageWeights_four, sevenStageWeights_five,
    sevenStageWeights_six]
  ring

/-- Vanishing cube sum `∑ i, sevenStageWeights i ^ 3 = 0`. -/
theorem sum_cubes_sevenStageWeights : (∑ i : Fin 7, sevenStageWeights i ^ 3) = 0 := by
  rw [sum_fin_seven]
  simp only [sevenStageWeights_zero, sevenStageWeights_one, sevenStageWeights_two,
    sevenStageWeights_three, sevenStageWeights_four, sevenStageWeights_five,
    sevenStageWeights_six]
  linarith [sevenStageGamma_poly]

/-- Symmetric 7-stage 4th-order symplectic DIRK Butcher tableau
`symplecticDIRK sevenStageWeights` (Kalogiratou--Monovasilis--Simos 2012). -/
noncomputable def sevenStageSymplecticDIRK : ButcherTableau 7 :=
  symplecticDIRK sevenStageWeights

/-- Definitional unfolding of `sevenStageSymplecticDIRK`. -/
lemma sevenStageSymplecticDIRK_def :
    sevenStageSymplecticDIRK = symplecticDIRK sevenStageWeights := by rfl

/-- Weight vector of `sevenStageSymplecticDIRK`. -/
@[simp, grind =] lemma sevenStageSymplecticDIRK_weights :
    sevenStageSymplecticDIRK.weights = sevenStageWeights := by rfl

/-- `sevenStageSymplecticDIRK` is node-consistent. -/
theorem sevenStageSymplecticDIRK_isNodeConsistent : sevenStageSymplecticDIRK.IsNodeConsistent :=
  symplecticDIRK_isNodeConsistent sevenStageWeights

/-- `sevenStageSymplecticDIRK` is diagonally implicit. -/
theorem sevenStageSymplecticDIRK_isDiagonallyImplicit :
    sevenStageSymplecticDIRK.IsDiagonallyImplicit :=
  symplecticDIRK_isDiagonallyImplicit sevenStageWeights

/-- `sevenStageSymplecticDIRK` is a symplectic Butcher tableau. -/
theorem sevenStageSymplecticDIRK_isSymplecticTableau :
    sevenStageSymplecticDIRK.IsSymplecticTableau :=
  symplecticDIRK_isSymplecticTableau sevenStageWeights

/-- `sevenStageSymplecticDIRK` is a special symplectic Butcher tableau (all weights nonzero). -/
theorem sevenStageSymplecticDIRK_isSpecialSymplecticTableau :
    sevenStageSymplecticDIRK.IsSpecialSymplecticTableau := by
  refine symplecticDIRK_isSpecialSymplecticTableau fun i ↦ ?_
  fin_cases i <;>
    simp [sevenStageGamma_pos.ne', one_sub_six_mul_sevenStageGamma_neg.ne]

/-- `sevenStageSymplecticDIRK` satisfies all classical Butcher order conditions up to order 3. -/
theorem sevenStageSymplecticDIRK_isOrderThree : sevenStageSymplecticDIRK.IsOrderThree := by
  rw [sevenStageSymplecticDIRK_def,
    symplecticDIRK_isOrderThree_iff_sum_cubes_eq_zero sum_sevenStageWeights]
  exact sum_cubes_sevenStageWeights

/-- `sevenStageSymplecticDIRK` satisfies `IsOrderThree` and all four classical 4th-order Butcher
tree conditions by `palindromic_symplecticDIRK_orderFour`. -/
theorem sevenStageSymplecticDIRK_orderFour :
    sevenStageSymplecticDIRK.IsOrderThree ∧
      (∑ i : Fin 7, sevenStageSymplecticDIRK.weights i *
        sevenStageSymplecticDIRK.nodes i ^ 3) = 1 / 4 ∧
      (∑ i : Fin 7, ∑ j : Fin 7,
        sevenStageSymplecticDIRK.weights i * sevenStageSymplecticDIRK.nodes i *
          sevenStageSymplecticDIRK.matrix i j * sevenStageSymplecticDIRK.nodes j) = 1 / 8 ∧
      (∑ i : Fin 7, ∑ j : Fin 7,
        sevenStageSymplecticDIRK.weights i * sevenStageSymplecticDIRK.matrix i j *
          sevenStageSymplecticDIRK.nodes j ^ 2) = 1 / 12 ∧
      (∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7,
        sevenStageSymplecticDIRK.weights i * sevenStageSymplecticDIRK.matrix i j *
          sevenStageSymplecticDIRK.matrix j k * sevenStageSymplecticDIRK.nodes k) = 1 / 24 :=
  palindromic_symplecticDIRK_orderFour sum_sevenStageWeights sum_cubes_sevenStageWeights
    sevenStageWeights_rev

/-- `sevenStageSymplecticDIRK` is NOT algebraically stable because its central weight
`b₃ = 1 - 6 * sevenStageGamma` is strictly negative. -/
theorem not_sevenStageSymplecticDIRK_isAlgebraicallyStable :
    ¬ sevenStageSymplecticDIRK.IsAlgebraicallyStable := by
  intro h
  have h3 := (isAlgebraicallyStable_iff.mp h).1 3
  simp only [sevenStageSymplecticDIRK_def, symplecticDIRK_weights,
    sevenStageWeights_three] at h3
  linarith [one_sub_six_mul_sevenStageGamma_neg]

end SevenStageSDIRK

end Papers.arxiv_2112_13721
