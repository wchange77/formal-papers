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

public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2503_12295.CircuitEquivalence
public import Papers.arxiv_2503_12295.Defs
public import Papers.arxiv_2503_12295.MultivarJackson
public import Papers.arxiv_2503_12295.PolynomialCircuits
public import Papers.arxiv_2503_12295.PrimitivesAndAttention

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Balanced-Tree Multivariate Polynomial Circuits and `BaseConv` Realizations

This module formalizes balanced binary-tree arithmetic circuits for scalar and matrix-valued
multivariate polynomials (`lem:AC-construction-multivar-poly`,
`algo:generate_AC_arb_multivar_polys`) and their cyclic and strictly causal logarithmic-depth
multivariate smooth function approximation theorems (`cor:multivar-circuitpoly-to-BC`,
`app:thm_baseconv_multivariate_jacksons`) for `arXiv:2503.12295v1`, proved under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2503.12295».multivarCircuitDepth`,
  `Papers.«arxiv-2503.12295».multivarCircuitWidth`,
  `Papers.«arxiv-2503.12295».multivarPolyCircuit`,
  `Papers.«arxiv-2503.12295».multivarPolyCircuit_spec`,
  `Papers.«arxiv-2503.12295».multivarPolyMatCircuit`,
  `Papers.«arxiv-2503.12295».multivarPolyMatCircuit_spec`: balanced binary-tree arithmetic
  circuits for scalar and matrix-valued degree-`d` multivariate polynomials
  (`lem:AC-construction-multivar-poly`).
* `Papers.«arxiv-2503.12295».bc_multivar_polys_log_layers_cyclic`,
  `Papers.«arxiv-2503.12295».bc_multivar_polys_log_layers`: cyclic and strictly causal `BaseConv`
  implementations of matrix-valued multivariate polynomials (`cor:multivar-circuitpoly-to-BC`).
* `Papers.«arxiv-2503.12295».bc_approx_multivar_func`,
  `Papers.«arxiv-2503.12295».bc_approx_multivar_func_mixed`: strictly causal `BaseConv` universal
  approximation of unmixed and Fréchet `(k, L)`-smooth multivariate matrix functions on
  `matUnitCube N D` (`app:thm_baseconv_multivariate_jacksons`).

## Source correspondence

* `appendix/theorems/jackson.tex` (`lem:AC-construction-multivar-poly`,
  `algo:generate_AC_arb_multivar_polys`, `cor:multivar-circuitpoly-to-BC`,
  `app:thm_baseconv_multivariate_jacksons`).

## Formalization notes

* `cor:multivar-circuitpoly-to-BC` (`jackson.tex:590-596`) claims depth `O(d * log(N * D))` from
  `thm:AC-BC-equiv-zoology` (`Δ' = O(Δ * log w)`), omitting the `log w = O(d * log(N * D))` factor
  when `w = O((N * D + 1)^d)` (plus causal unrolling width `O(Δ' * (w + N * D))`); the exact
  provable circuit and `BaseConv` bounds from `circuit_to_cyclicBaseConv` and
  `circuit_to_baseConv` are formalized here.
-/

public section

namespace Papers.arxiv_2503_12295

open MvPolynomial
open scoped Matrix

private noncomputable def decodeExp (n d : ℕ) (t : Fin d → Fin (n + 1)) : Fin n →₀ ℕ :=
  ∑ r : Fin d, if h : (t r).1 < n then Finsupp.single ⟨(t r).1, h⟩ 1 else 0

private theorem exists_decodeExp_eq {n d : ℕ} (α : Fin n →₀ ℕ)
    (hα : α.sum (fun _ e ↦ e) ≤ d) : ∃ t : Fin d → Fin (n + 1), decodeExp n d t = α := by
  induction d generalizing α with
  | zero =>
      refine ⟨Fin.elim0, ?_⟩
      ext i
      have h0 : α.sum (fun _ e ↦ e) = 0 := Nat.le_zero.mp hα
      have hsum : (∑ j : Fin n, α j) = 0 := by
        rwa [Finsupp.sum_fintype α (fun _ e ↦ e) (fun _ ↦ rfl)] at h0
      have hi0 : α i = 0 := Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i)
      simp [decodeExp, hi0]
  | succ d ih =>
      by_cases hall : ∀ i : Fin n, α i = 0
      · refine ⟨fun _ ↦ ⟨n, Nat.lt_succ_self n⟩, ?_⟩
        ext i; simp [decodeExp, hall i]
      · push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        let α' : Fin n →₀ ℕ := α - Finsupp.single i₀ 1
        have hsum' : α'.sum (fun _ e ↦ e) ≤ d := by
          have hsum_α : α.sum (fun _ e ↦ e) = ∑ j : Fin n, α j :=
            Finsupp.sum_fintype _ _ (fun _ ↦ rfl)
          have hsum_α' : α'.sum (fun _ e ↦ e) = ∑ j : Fin n, α' j :=
            Finsupp.sum_fintype _ _ (fun _ ↦ rfl)
          rw [hsum_α']
          rw [hsum_α] at hα
          have hsplit : (∑ j : Fin n, α' j) + 1 = ∑ j : Fin n, α j := by
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀),
              ← Finset.sum_erase_add _ (fun j ↦ α j) (Finset.mem_univ i₀), add_assoc]
            congr 1
            · refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
              simp [α', hne]
            · simp only [α', Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
              omega
          omega
        obtain ⟨t', ht'⟩ := ih α' hsum'
        refine ⟨Fin.cons ⟨i₀.1, Nat.lt_succ_of_lt i₀.isLt⟩ t', ?_⟩
        rw [decodeExp, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, i₀.isLt, ↓reduceDIte, Fin.eta]
        rw [show (∑ r : Fin d, if h : (t' r).1 < n then Finsupp.single ⟨(t' r).1, h⟩ 1 else 0) =
            decodeExp n d t' from rfl, ht']
        ext j
        rcases eq_or_ne j i₀ with rfl | hji
        · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, α',
            Finsupp.coe_tsub, Pi.sub_apply]
          omega
        · simp [α', hji]

private theorem support_card_restrictTotalDegree_le {n d : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hP : P ∈ multivarPolySpace n d) : P.support.card ≤ (n + 1) ^ d := by
  have hdeg : P.totalDegree ≤ d := (MvPolynomial.mem_restrictTotalDegree (Fin n) d P).mp hP
  have hsub : P.support ⊆
      Finset.image (decodeExp n d) (Finset.univ : Finset (Fin d → Fin (n + 1))) := by
    intro α hα
    rw [Finset.mem_image]
    have hsum : α.sum (fun _ e ↦ e) ≤ d := (MvPolynomial.le_totalDegree hα).trans hdeg
    obtain ⟨t, ht⟩ := exists_decodeExp_eq α hsum
    exact ⟨t, Finset.mem_univ t, ht⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  simp [Fintype.card_fin]

private theorem prod_factor_decodeExp_eq {n d : ℕ} (t : Fin d → Fin (n + 1)) (x : Fin n → ℝ) :
    (∏ r : Fin d, if h : (t r).1 < n then x ⟨(t r).1, h⟩ else 1) =
      ∏ i ∈ (decodeExp n d t).support, x i ^ (decodeExp n d t i) := by
  induction d with
  | zero => simp [decodeExp]
  | succ d ih =>
      rw [Fin.prod_univ_succ, decodeExp, Fin.sum_univ_succ]
      have hsub_ih := ih (fun r ↦ t r.succ)
      rw [show (∑ r : Fin d, if h : (t r.succ).1 < n then Finsupp.single ⟨(t r.succ).1, h⟩ 1
          else 0) = decodeExp n d (fun r ↦ t r.succ) from rfl]
      set α' := decodeExp n d (fun r ↦ t r.succ)
      by_cases h0 : (t 0).1 < n
      · simp only [h0, ↓reduceDIte]
        let i₀ : Fin n := ⟨(t 0).1, h0⟩
        have hprod_eq (β : Fin n →₀ ℕ) :
            (∏ i ∈ β.support, x i ^ β i) = ∏ i : Fin n, x i ^ β i :=
          Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
            rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
        rw [hsub_ih, hprod_eq α', hprod_eq (Finsupp.single i₀ (1 : ℕ) + α')]
        have hmul : (∏ i : Fin n, x i ^ (Finsupp.single i₀ (1 : ℕ) + α' : Fin n →₀ ℕ) i) =
            x i₀ * ∏ i : Fin n, x i ^ α' i := by
          rw [← Finset.mul_prod_erase Finset.univ
              (fun i ↦ x i ^ (Finsupp.single i₀ (1 : ℕ) + α' : Fin n →₀ ℕ) i)
              (Finset.mem_univ i₀),
            ← Finset.mul_prod_erase Finset.univ (fun i ↦ x i ^ α' i) (Finset.mem_univ i₀),
            ← mul_assoc]
          congr 1
          · simp [pow_add, pow_one]
          · refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
            simp [hne]
        exact hmul.symm
      · simp only [h0, ↓reduceDIte, one_mul, zero_add]
        exact hsub_ih

private def treeDepth : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | k + 2 => treeDepth ((k + 3) / 2) + 1

private theorem treeDepth_zero : treeDepth 0 = 0 := by unfold treeDepth; rfl
private theorem treeDepth_one : treeDepth 1 = 0 := by unfold treeDepth; rfl
private theorem treeDepth_ge_two (k : ℕ) :
    treeDepth (k + 2) = treeDepth ((k + 3) / 2) + 1 := by
  conv_lhs => unfold treeDepth

private theorem treeDepth_pow_lt (m : ℕ) (hm : 2 ≤ m) : 2 ^ (treeDepth m - 1) < m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      rcases m with _ | _ | k
      · omega
      · omega
      · rw [treeDepth_ge_two, Nat.add_sub_cancel]
        rcases lt_or_ge ((k + 3) / 2) 2 with hlt | hge
        · have hk3 : (k + 3) / 2 = 1 := by omega
          rw [hk3, treeDepth_one]; simp
        · have ih' := ih ((k + 3) / 2) (by omega) hge
          have htd_pos : 1 ≤ treeDepth ((k + 3) / 2) := by
            obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hge
            rw [hr, treeDepth_ge_two]; omega
          calc 2 ^ treeDepth ((k + 3) / 2)
              = 2 * 2 ^ (treeDepth ((k + 3) / 2) - 1) := by
                rw [← pow_succ', Nat.sub_add_cancel htd_pos]
            _ ≤ 2 * ((k + 3) / 2 - 1) := by omega
            _ < k + 2 := by omega

private theorem treeDepth_le_log_add_one (k : ℕ) : treeDepth k ≤ Nat.log 2 k + 1 := by
  rcases lt_or_ge k 2 with hk2 | hk2
  · interval_cases k <;> simp [treeDepth_zero, treeDepth_one]
  · have hlt := treeDepth_pow_lt k hk2
    have hlog : treeDepth k - 1 ≤ Nat.log 2 k :=
      (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hlt.le
    omega

private def treeLen : ℕ → ℕ → ℕ
  | k, 0 => k
  | k, t + 1 => (treeLen k t + 1) / 2

private theorem treeLen_ge_one {k : ℕ} (hk : 1 ≤ k) (t : ℕ) : 1 ≤ treeLen k t := by
  induction t with
  | zero => exact hk
  | succ t ih => rw [treeLen]; omega

private theorem treeLen_le {k : ℕ} (hk : 1 ≤ k) (t : ℕ) : treeLen k t ≤ k := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => rw [treeLen]; omega

private theorem treeLen_treeDepth {k : ℕ} (hk : 1 ≤ k) : treeLen k (treeDepth k) = 1 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      rcases k with _ | _ | k
      · omega
      · simp [treeDepth_one, treeLen]
      · rw [treeDepth_ge_two]
        have hshift : ∀ t : ℕ, treeLen (k + 2) (t + 1) = treeLen ((k + 3) / 2) t := by
          intro t
          induction t with
          | zero => simp [treeLen]
          | succ t iht => rw [treeLen, iht]; rfl
        rw [hshift]
        exact ih ((k + 3) / 2) (by omega) (by omega)

private theorem treeWireSum_le {K : ℕ} (L : ℕ) :
    (∑ t ∈ Finset.range L, 2 * treeLen K (t + 1)) ≤ 2 * K + 2 * L := by
  induction L generalizing K with
  | zero => simp
  | succ L ih =>
      rw [Finset.sum_range_succ']
      have hshift : ∀ t : ℕ, treeLen K (t + 1 + 1) = treeLen ((K + 1) / 2) (t + 1) := by
        intro t
        induction t with
        | zero => simp [treeLen]
        | succ t iht => rw [treeLen, iht]; rfl
      simp_rw [hshift]
      have ih' := ih (K := (K + 1) / 2)
      have hlen1 : treeLen K (0 + 1) = (K + 1) / 2 := rfl
      omega

private theorem treeDepth_le_self (k : ℕ) : treeDepth k ≤ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      rcases k with _ | _ | k
      · simp [treeDepth_zero]
      · simp [treeDepth_one]
      · rw [treeDepth_ge_two]
        have := ih ((k + 3) / 2) (by omega)
        omega

private theorem prod_pair_eq (q : ℕ) (f : ℕ → ℝ) :
    (∏ r ∈ Finset.range q, f (2 * r) * f (2 * r + 1)) = ∏ i ∈ Finset.range (2 * q), f i := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [Finset.prod_range_succ, ih, show 2 * (q + 1) = 2 * q + 1 + 1 by omega,
        Finset.prod_range_succ, Finset.prod_range_succ]
      ring

private theorem prod_pairFold (K : ℕ) (f : ℕ → ℝ) :
    (∏ r ∈ Finset.range ((K + 1) / 2),
      if 2 * r + 1 < K then f (2 * r) * f (2 * r + 1) else f (2 * r)) =
      ∏ i ∈ Finset.range K, f i := by
  rcases Nat.even_or_odd' K with ⟨q, rfl | rfl⟩
  · rw [show (2 * q + 1) / 2 = q by omega]
    have heq : (∏ r ∈ Finset.range q,
        if 2 * r + 1 < 2 * q then f (2 * r) * f (2 * r + 1) else f (2 * r)) =
        ∏ r ∈ Finset.range q, (f (2 * r) * f (2 * r + 1)) :=
      Finset.prod_congr rfl fun r hr ↦
        ite_eq_left (by have := Finset.mem_range.mp hr; omega)
    rw [heq, prod_pair_eq]
  · rw [show (2 * q + 1 + 1) / 2 = q + 1 by omega, Finset.prod_range_succ,
      ite_eq_right (lt_irrefl (2 * q + 1))]
    have heq : (∏ r ∈ Finset.range q,
        if 2 * r + 1 < 2 * q + 1 then f (2 * r) * f (2 * r + 1) else f (2 * r)) =
        ∏ r ∈ Finset.range q, (f (2 * r) * f (2 * r + 1)) :=
      Finset.prod_congr rfl fun r hr ↦
        ite_eq_left (by have := Finset.mem_range.mp hr; omega)
    rw [heq, prod_pair_eq, Finset.prod_range_succ]

private theorem sum_pair_eq (q : ℕ) (f : ℕ → ℝ) :
    (∑ r ∈ Finset.range q, (f (2 * r) + f (2 * r + 1))) = ∑ i ∈ Finset.range (2 * q), f i := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (q + 1) = 2 * q + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
      ring

private theorem sum_pairFold (K : ℕ) (f : ℕ → ℝ) :
    (∑ r ∈ Finset.range ((K + 1) / 2),
      if 2 * r + 1 < K then f (2 * r) + f (2 * r + 1) else f (2 * r)) =
      ∑ i ∈ Finset.range K, f i := by
  rcases Nat.even_or_odd' K with ⟨q, rfl | rfl⟩
  · rw [show (2 * q + 1) / 2 = q by omega]
    have heq : (∑ r ∈ Finset.range q,
        if 2 * r + 1 < 2 * q then f (2 * r) + f (2 * r + 1) else f (2 * r)) =
        ∑ r ∈ Finset.range q, (f (2 * r) + f (2 * r + 1)) :=
      Finset.sum_congr rfl fun r hr ↦
        ite_eq_left (by have := Finset.mem_range.mp hr; omega)
    rw [heq, sum_pair_eq]
  · rw [show (2 * q + 1 + 1) / 2 = q + 1 by omega, Finset.sum_range_succ,
      ite_eq_right (lt_irrefl (2 * q + 1))]
    have heq : (∑ r ∈ Finset.range q,
        if 2 * r + 1 < 2 * q + 1 then f (2 * r) + f (2 * r + 1) else f (2 * r)) =
        ∑ r ∈ Finset.range q, (f (2 * r) + f (2 * r + 1)) :=
      Finset.sum_congr rfl fun r hr ↦
        ite_eq_left (by have := Finset.mem_range.mp hr; omega)
    rw [heq, sum_pair_eq, Finset.sum_range_succ]

private theorem list_map_sum_eq_sum_range {α : Type*} (L : List α) (f : α → ℝ) :
    (L.map f).sum =
      ∑ m ∈ Finset.range L.length, if hm : m < L.length then f L[m] else 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
      rw [List.map_cons, List.sum_cons, ih]
      change f a + ∑ m ∈ Finset.range L.length, (if hm : m < L.length then f L[m] else 0) =
        ∑ m ∈ Finset.range (L.length + 1),
          (if hm : m < L.length + 1 then f (a :: L)[m] else 0)
      rw [Finset.sum_range_succ', dite_eq_left (Nat.zero_lt_succ L.length),
        List.getElem_cons_zero, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm' := Finset.mem_range.mp hm
      simp [Nat.succ_lt_succ hm', hm']

private noncomputable def polyTermsList {n d : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (hP : P ∈ multivarPolySpace n d) : List (ℝ × (Fin d → Fin (n + 1))) :=
  P.support.toList.map fun α ↦
    if hα : α ∈ P.support then
      (P.coeff α, Classical.choose (exists_decodeExp_eq α
        ((MvPolynomial.le_totalDegree hα).trans
          ((MvPolynomial.mem_restrictTotalDegree (Fin n) d P).mp hP))))
    else (0, fun _ ↦ ⟨n, Nat.lt_succ_self n⟩)

private theorem polyTermsList_length {n d : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hP : P ∈ multivarPolySpace n d) :
    (polyTermsList P hP).length = P.support.card := by
  simp [polyTermsList]

private theorem polyTermsList_eval_sum {n d : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hP : P ∈ multivarPolySpace n d) (x : Fin n → ℝ) :
    ((polyTermsList P hP).map (fun p ↦ p.1 * ∏ r : Fin d,
        if h : (p.2 r).1 < n then x ⟨(p.2 r).1, h⟩ else 1)).sum =
      MvPolynomial.eval x P := by
  rw [polyTermsList, List.map_map]
  dsimp only [Function.comp_def]
  have heq : P.support.toList.map (fun α ↦ (fun p : ℝ × (Fin d → Fin (n + 1)) ↦
      p.1 * ∏ r : Fin d, if h : (p.2 r).1 < n then x ⟨(p.2 r).1, h⟩ else 1)
      (if hα : α ∈ P.support then (P.coeff α, Classical.choose (exists_decodeExp_eq α
        ((MvPolynomial.le_totalDegree hα).trans
          ((MvPolynomial.mem_restrictTotalDegree (Fin n) d P).mp hP))))
      else (0, fun _ ↦ ⟨n, Nat.lt_succ_self n⟩))) =
      P.support.toList.map (fun α ↦ P.coeff α * ∏ i ∈ α.support, x i ^ α i) := by
    refine List.map_congr_left fun α hα ↦ ?_
    have hα_mem : α ∈ P.support := Finset.mem_toList.mp hα
    simp only [hα_mem, ↓reduceDIte]
    have hchoose := Classical.choose_spec (exists_decodeExp_eq α
      ((MvPolynomial.le_totalDegree hα_mem).trans
        ((MvPolynomial.mem_restrictTotalDegree (Fin n) d P).mp hP)))
    rw [prod_factor_decodeExp_eq, hchoose]
  rw [heq, Finset.sum_map_toList]
  exact (MvPolynomial.eval_eq x P).symm

private def encodeVar (n v : ℕ) : Sum ℝ (Fin n) :=
  if hv : v < n then Sum.inr ⟨v, hv⟩ else Sum.inl 1

private noncomputable def multivarFamilyInitSlot {n nOut d : ℕ}
    (P : Fin nOut → MvPolynomial (Fin n) ℝ) (hP : ∀ q, P q ∈ multivarPolySpace n d)
    (q m r : ℕ) : Sum ℝ (Fin n) :=
  if hq : q < nOut then
    let L := polyTermsList (P ⟨q, hq⟩) (hP ⟨q, hq⟩)
    if hm : m < L.length then
      let term := L[m]
      if r = 0 then Sum.inl term.1
      else if hr1 : r - 1 < d then encodeVar n (term.2 ⟨r - 1, hr1⟩).1
      else Sum.inl 0
    else Sum.inl 0
  else Sum.inl 0

private theorem multivarFamilyInitSlot_zero {n nOut d : ℕ}
    (P : Fin nOut → MvPolynomial (Fin n) ℝ) (hP : ∀ q, P q ∈ multivarPolySpace n d)
    (q : Fin nOut) (m : ℕ) :
    multivarFamilyInitSlot P hP q.1 m 0 =
      let L := polyTermsList (P q) (hP q)
      if hm : m < L.length then Sum.inl (L[m]).1 else Sum.inl 0 := by
  rcases q with ⟨q₀, hq_lt⟩
  dsimp only [multivarFamilyInitSlot]
  rw [dite_eq_left hq_lt]
  by_cases hm : m < (polyTermsList (P ⟨q₀, hq_lt⟩) (hP ⟨q₀, hq_lt⟩)).length
  · rw [dite_eq_left hm, dite_eq_left hm, ite_eq_left rfl]
  · rw [dite_eq_right hm, dite_eq_right hm]

private theorem multivarFamilyInitSlot_succ {n nOut d : ℕ}
    (P : Fin nOut → MvPolynomial (Fin n) ℝ) (hP : ∀ q, P q ∈ multivarPolySpace n d)
    (q : Fin nOut) (m : ℕ) (r' : Fin d) :
    multivarFamilyInitSlot P hP q.1 m (r'.1 + 1) =
      let L := polyTermsList (P q) (hP q)
      if hm : m < L.length then encodeVar n ((L[m]).2 r').1 else Sum.inl 0 := by
  rcases q with ⟨q₀, hq_lt⟩
  rcases r' with ⟨r₀, hr_lt⟩
  have hsub : r₀ + 1 - 1 < d := by omega
  dsimp only [multivarFamilyInitSlot]
  rw [dite_eq_left hq_lt]
  by_cases hm : m < (polyTermsList (P ⟨q₀, hq_lt⟩) (hP ⟨q₀, hq_lt⟩)).length
  · rw [dite_eq_left hm, dite_eq_left hm, ite_eq_right (Nat.succ_ne_zero r₀), dite_eq_left hsub]
    have hfin : (⟨r₀ + 1 - 1, hsub⟩ : Fin d) = ⟨r₀, hr_lt⟩ :=
      Fin.ext (Nat.add_sub_cancel r₀ 1)
    rw [hfin]
  · rw [dite_eq_right hm, dite_eq_right hm]

private noncomputable def multivarFamilyGate {n nOut d M : ℕ} (_hM : 1 ≤ M)
    (_P : Fin nOut → MvPolynomial (Fin n) ℝ) (_hP : ∀ q, _P q ∈ multivarPolySpace n d)
    (t : ℕ) (slot : Fin (nOut * (M * (d + 1)))) :
    StepGate (nOut * (M * (d + 1))) :=
  let B := M * (d + 1)
  let q := slot.1 / B
  let rem := slot.1 % B
  let m := rem / (d + 1)
  let r := rem % (d + 1)
  let d₁ := treeDepth (d + 1)
  let mkIdx : ℕ → ℕ → ℕ → Fin (nOut * B) := fun q' m' r' ↦
    if h : q' * B + m' * (d + 1) + r' < nOut * B then ⟨q' * B + m' * (d + 1) + r', h⟩
    else slot
  if t < d₁ then
    let kCur := treeLen (d + 1) t
    let kNext := treeLen (d + 1) (t + 1)
    if r < kNext then
      if 2 * r + 1 < kCur then .mul (mkIdx q m (2 * r)) (mkIdx q m (2 * r + 1))
      else .copy (mkIdx q m (2 * r))
    else .const 0
  else
    let s := t - d₁
    let kCur := treeLen M s
    let kNext := treeLen M (s + 1)
    if r = 0 ∧ m < kNext then
      if 2 * m + 1 < kCur then .add (mkIdx q (2 * m) 0) (mkIdx q (2 * m + 1) 0)
      else .copy (mkIdx q (2 * m) 0)
    else .const 0

private noncomputable def multivarFamilyCircuit (n nOut d : ℕ)
    (P : Fin nOut → MvPolynomial (Fin n) ℝ) (hP : ∀ q, P q ∈ multivarPolySpace n d) :
    LayeredCircuit n nOut :=
  let M : ℕ := max 1 (Finset.univ.sup fun q : Fin nOut ↦ (P q).support.card)
  let hM : 1 ≤ M := le_max_left 1 _
  let B : ℕ := M * (d + 1)
  { depth := treeDepth (d + 1) + treeDepth M
    width := nOut * B
    init := fun slot ↦
      multivarFamilyInitSlot P hP (slot.1 / B) (slot.1 % B / (d + 1)) (slot.1 % B % (d + 1))
    steps := fun t slot ↦ multivarFamilyGate hM P hP t.1 slot
    outputs := fun q ↦ ⟨q.1 * B, by
      have hB : 0 < B := Nat.mul_pos hM (Nat.succ_pos d)
      nlinarith [q.isLt]⟩ }

private theorem multivarFamilyCircuit_spec (n nOut d : ℕ)
    (P : Fin nOut → MvPolynomial (Fin n) ℝ) (hP : ∀ q, P q ∈ multivarPolySpace n d) :
    let M : ℕ := max 1 (Finset.univ.sup fun q : Fin nOut ↦ (P q).support.card)
    IsCircuitOfType n (8 * nOut * (d + 1) * M)
      ((Nat.log 2 (d + 1) + 1) + (d * (Nat.log 2 (n + 1) + 1) + 1)) (nOut * (M * (d + 1)))
      (multivarFamilyCircuit n nOut d P hP) ∧
    ∀ x : Fin n → ℝ, ∀ q : Fin nOut,
      (multivarFamilyCircuit n nOut d P hP).eval x q = MvPolynomial.eval x (P q) := by
  intro M
  let C := multivarFamilyCircuit n nOut d P hP
  let hM : 1 ≤ M := le_max_left 1 _
  let B : ℕ := M * (d + 1)
  let d₁ : ℕ := treeDepth (d + 1)
  let d₂ : ℕ := treeDepth M
  have hB_pos : 0 < B := Nat.mul_pos hM (Nat.succ_pos d)
  have hM_le : M ≤ (n + 1) ^ d := by
    refine max_le (Nat.one_le_pow d (n + 1) (Nat.succ_pos n)) (Finset.sup_le fun q _ ↦ ?_)
    exact support_card_restrictTotalDegree_le (hP q)
  have hdepth_le : C.depth ≤ (Nat.log 2 (d + 1) + 1) + (d * (Nat.log 2 (n + 1) + 1) + 1) := by
    change d₁ + d₂ ≤ _
    have h1 : d₁ ≤ Nat.log 2 (d + 1) + 1 := treeDepth_le_log_add_one (d + 1)
    have h2 : d₂ ≤ d * (Nat.log 2 (n + 1) + 1) + 1 := by
      have hlogM : Nat.log 2 M ≤ d * (Nat.log 2 (n + 1) + 1) := by
        rcases eq_or_ne (Nat.log 2 M) 0 with h0 | h0
        · rw [h0]; exact Nat.zero_le _
        · have hpow : 2 ^ Nat.log 2 M ≤ M := Nat.pow_log_le_self 2 (by omega)
          have hlt : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) :=
            Nat.lt_pow_succ_log_self one_lt_two _
          have hpow_lt : M < 2 ^ (d * (Nat.log 2 (n + 1) + 1)) ∨ d = 0 := by
            rcases Nat.eq_zero_or_pos d with rfl | hd_pos
            · right; rfl
            · left
              calc M ≤ (n + 1) ^ d := hM_le
                _ < (2 ^ (Nat.log 2 (n + 1) + 1)) ^ d := Nat.pow_lt_pow_left hlt hd_pos.ne'
                _ = 2 ^ (d * (Nat.log 2 (n + 1) + 1)) := by rw [← pow_mul, mul_comm]
          rcases hpow_lt with hlt2 | rfl
          · have : 2 ^ Nat.log 2 M < 2 ^ (d * (Nat.log 2 (n + 1) + 1)) :=
              lt_of_le_of_lt hpow hlt2
            exact Nat.le_of_lt ((Nat.pow_lt_pow_iff_right one_lt_two).mp this)
          · have hM1 : M = 1 := by
              have := hM_le; simp only [pow_zero] at this; omega
            simp [hM1] at h0
      exact (treeDepth_le_log_add_one M).trans (Nat.add_le_add_right hlogM 1)
    exact Nat.add_le_add h1 h2
  let idxEquiv : (Fin nOut × Fin M × Fin (d + 1)) ≃ Fin (nOut * B) :=
    ((Equiv.refl (Fin nOut)).prodCongr (finProdFinEquiv (m := M) (n := d + 1))).trans
      (finProdFinEquiv (m := nOut) (n := B))
  have hidx_val (q : Fin nOut) (m : Fin M) (r : Fin (d + 1)) :
      (idxEquiv (q, m, r)).1 = q.1 * B + m.1 * (d + 1) + r.1 := by
    simp only [idxEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
      Prod.map_apply, finProdFinEquiv_apply_val]
    ring
  have hwire : C.wireCount ≤ 8 * nOut * (d + 1) * M := by
    rw [LayeredCircuit.wireCount_def]
    have hsplit : (∑ t : Fin (d₁ + d₂), ∑ slot : Fin (nOut * B),
        (multivarFamilyGate hM P hP t.1 slot).wireCount) =
        (∑ t ∈ Finset.range d₁, ∑ slot : Fin (nOut * B),
          (multivarFamilyGate hM P hP t slot).wireCount) +
        (∑ s ∈ Finset.range d₂, ∑ slot : Fin (nOut * B),
          (multivarFamilyGate hM P hP (d₁ + s) slot).wireCount) := by
      rw [Fin.sum_univ_add]
      simp_rw [Fin.val_castAdd, Fin.val_natAdd]
      rw [Fin.sum_univ_eq_sum_range (fun t ↦
          ∑ slot : Fin (nOut * B), (multivarFamilyGate hM P hP t slot).wireCount),
        Fin.sum_univ_eq_sum_range (fun s ↦
          ∑ slot : Fin (nOut * B), (multivarFamilyGate hM P hP (d₁ + s) slot).wireCount)]
    have hgate1 (t : ℕ) (ht : t < d₁) :
        (∑ slot : Fin (nOut * B), (multivarFamilyGate hM P hP t slot).wireCount) ≤
          nOut * M * (2 * treeLen (d + 1) (t + 1)) := by
      rw [← Equiv.sum_comp idxEquiv]
      simp only [Fintype.sum_prod_type]
      calc ∑ q : Fin nOut, ∑ m : Fin M, ∑ r : Fin (d + 1),
            (multivarFamilyGate hM P hP t (idxEquiv (q, m, r))).wireCount
          ≤ ∑ _q : Fin nOut, ∑ _m : Fin M, (2 * treeLen (d + 1) (t + 1)) := by
            refine Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun m _ ↦ ?_
            have hrem (r : Fin (d + 1)) : (idxEquiv (q, m, r)).1 % B % (d + 1) = r.1 := by
              rw [hidx_val, add_assoc, add_comm (q.1 * B), Nat.add_mul_mod_self_right,
                Nat.mod_eq_of_lt (by dsimp only [B]; nlinarith [m.isLt, r.isLt] :
                  m.1 * (d + 1) + r.1 < B),
                add_comm (m.1 * (d + 1)), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
            have hstep (r : Fin (d + 1)) :
                (multivarFamilyGate hM P hP t (idxEquiv (q, m, r))).wireCount ≤
                  if r.1 < treeLen (d + 1) (t + 1) then 2 else 0 := by
              dsimp only [multivarFamilyGate]
              rw [ite_eq_left ht, hrem]
              by_cases hr_lt : r.1 < treeLen (d + 1) (t + 1)
              · rw [ite_eq_left hr_lt, ite_eq_left hr_lt]
                by_cases h2 : 2 * r.1 + 1 < treeLen (d + 1) t <;> simp [h2]
              · rw [ite_eq_right hr_lt, ite_eq_right hr_lt]; simp
            refine (Finset.sum_le_sum fun r _ ↦ hstep r).trans ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
            calc (Finset.univ.filter (fun r : Fin (d + 1) ↦
                  r.1 < treeLen (d + 1) (t + 1))).card * 2
                ≤ treeLen (d + 1) (t + 1) * 2 := by
                  refine Nat.mul_le_mul_right 2 ?_
                  have hsub : (Finset.univ.filter (fun r : Fin (d + 1) ↦
                      r.1 < treeLen (d + 1) (t + 1))).image Fin.val ⊆
                      Finset.range (treeLen (d + 1) (t + 1)) := by
                    intro a ha; rw [Finset.mem_image] at ha
                    rcases ha with ⟨r, hr, rfl⟩
                    exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
                  rw [← Finset.card_image_of_injective _ Fin.val_injective]
                  exact (Finset.card_le_card hsub).trans (by simp)
              _ = 2 * treeLen (d + 1) (t + 1) := mul_comm _ _
        _ = nOut * M * (2 * treeLen (d + 1) (t + 1)) := by
            simp [Finset.sum_const]; ring
    have hgate2 (s : ℕ) :
        (∑ slot : Fin (nOut * B), (multivarFamilyGate hM P hP (d₁ + s) slot).wireCount) ≤
          nOut * (2 * treeLen M (s + 1)) := by
      rw [← Equiv.sum_comp idxEquiv]
      simp only [Fintype.sum_prod_type]
      calc ∑ q : Fin nOut, ∑ m : Fin M, ∑ r : Fin (d + 1),
            (multivarFamilyGate hM P hP (d₁ + s) (idxEquiv (q, m, r))).wireCount
          ≤ ∑ _q : Fin nOut, (2 * treeLen M (s + 1)) := by
            refine Finset.sum_le_sum fun q _ ↦ ?_
            have hrem (m : Fin M) (r : Fin (d + 1)) :
                (idxEquiv (q, m, r)).1 % B = m.1 * (d + 1) + r.1 := by
              rw [hidx_val, add_assoc, add_comm (q.1 * B), Nat.add_mul_mod_self_right,
                Nat.mod_eq_of_lt (by dsimp only [B]; nlinarith [m.isLt, r.isLt])]
            have hstep (m : Fin M) (r : Fin (d + 1)) :
                (multivarFamilyGate hM P hP (d₁ + s) (idxEquiv (q, m, r))).wireCount ≤
                  if r.1 = 0 ∧ m.1 < treeLen M (s + 1) then 2 else 0 := by
              dsimp only [multivarFamilyGate]
              rw [ite_eq_right (by omega : ¬ d₁ + s < d₁)]
              have hm' : (idxEquiv (q, m, r)).1 % B / (d + 1) = m.1 := by
                rw [hrem, add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos d),
                  Nat.div_eq_of_lt r.isLt, zero_add]
              have hr' : (idxEquiv (q, m, r)).1 % B % (d + 1) = r.1 := by
                rw [hrem, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
              rw [hm', hr', show d₁ + s - treeDepth (d + 1) = s from by dsimp only [d₁]; omega]
              by_cases hcond : r.1 = 0 ∧ m.1 < treeLen M (s + 1)
              · rw [ite_eq_left hcond, ite_eq_left hcond]
                by_cases h2 : 2 * m.1 + 1 < treeLen M s <;> simp [h2]
              · rw [ite_eq_right hcond, ite_eq_right hcond]; simp
            refine (Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun r _ ↦ hstep m r).trans ?_
            have hr0 (m : Fin M) : (∑ r : Fin (d + 1),
                (if r.1 = 0 ∧ m.1 < treeLen M (s + 1) then 2 else 0)) =
                if m.1 < treeLen M (s + 1) then 2 else 0 := by
              rw [Fin.sum_univ_succ]
              simp
            simp_rw [hr0]
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
            have hsub : (Finset.univ.filter (fun m : Fin M ↦
                m.1 < treeLen M (s + 1))).image Fin.val ⊆ Finset.range (treeLen M (s + 1)) := by
              intro a ha; rw [Finset.mem_image] at ha
              rcases ha with ⟨m, hm, rfl⟩
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
            calc (Finset.univ.filter (fun m : Fin M ↦ m.1 < treeLen M (s + 1))).card * 2
                ≤ treeLen M (s + 1) * 2 := by
                  refine Nat.mul_le_mul_right 2 ?_
                  rw [← Finset.card_image_of_injective _ Fin.val_injective]
                  exact (Finset.card_le_card hsub).trans (by simp)
              _ = 2 * treeLen M (s + 1) := mul_comm _ _
        _ = nOut * (2 * treeLen M (s + 1)) := by
            simp [Finset.sum_const]
    have hsum1 : (∑ t ∈ Finset.range d₁, ∑ slot : Fin (nOut * B),
        (multivarFamilyGate hM P hP t slot).wireCount) ≤ 4 * nOut * (d + 1) * M := by
      have h1 := Finset.sum_le_sum fun t ht ↦ hgate1 t (Finset.mem_range.mp ht)
      rw [← Finset.mul_sum] at h1
      have h2 := treeWireSum_le (K := d + 1) d₁
      have hd1 : d₁ ≤ d + 1 := treeDepth_le_self (d + 1)
      have h3 : ∑ i ∈ Finset.range d₁, 2 * treeLen (d + 1) (i + 1) ≤ 4 * (d + 1) := by omega
      calc ∑ t ∈ Finset.range d₁, ∑ slot : Fin (nOut * B),
            (multivarFamilyGate hM P hP t slot).wireCount
          ≤ nOut * M * ∑ i ∈ Finset.range d₁, 2 * treeLen (d + 1) (i + 1) := h1
        _ ≤ nOut * M * (4 * (d + 1)) := Nat.mul_le_mul_left _ h3
        _ = 4 * nOut * (d + 1) * M := by ring
    have hsum2 : (∑ s ∈ Finset.range d₂, ∑ slot : Fin (nOut * B),
        (multivarFamilyGate hM P hP (d₁ + s) slot).wireCount) ≤ 4 * nOut * M := by
      have h1 := Finset.sum_le_sum (s := Finset.range d₂) fun s _ ↦ hgate2 s
      rw [← Finset.mul_sum] at h1
      have h2 := treeWireSum_le (K := M) d₂
      have hd2 : d₂ ≤ M := treeDepth_le_self M
      have h3 : ∑ i ∈ Finset.range d₂, 2 * treeLen M (i + 1) ≤ 4 * M := by omega
      calc ∑ s ∈ Finset.range d₂, ∑ slot : Fin (nOut * B),
            (multivarFamilyGate hM P hP (d₁ + s) slot).wireCount
          ≤ nOut * ∑ i ∈ Finset.range d₂, 2 * treeLen M (i + 1) := h1
        _ ≤ nOut * (4 * M) := Nat.mul_le_mul_left _ h3
        _ = 4 * nOut * M := by ring
    have hsum2' : 4 * nOut * M ≤ 4 * nOut * (d + 1) * M := by
      calc 4 * nOut * M = (4 * nOut) * 1 * M := by ring
        _ ≤ (4 * nOut) * (d + 1) * M :=
          Nat.mul_le_mul_right M (Nat.mul_le_mul_left (4 * nOut) (Nat.succ_pos d))
    change (∑ t : Fin (d₁ + d₂), ∑ slot : Fin (nOut * B),
      (multivarFamilyGate hM P hP t.1 slot).wireCount) ≤ _
    rw [hsplit]
    calc (∑ t ∈ Finset.range d₁, ∑ slot : Fin (nOut * B),
            (multivarFamilyGate hM P hP t slot).wireCount) +
          (∑ s ∈ Finset.range d₂, ∑ slot : Fin (nOut * B),
            (multivarFamilyGate hM P hP (d₁ + s) slot).wireCount)
        ≤ 4 * nOut * (d + 1) * M + 4 * nOut * M := add_le_add hsum1 hsum2
      _ ≤ 4 * nOut * (d + 1) * M + 4 * nOut * (d + 1) * M := add_le_add le_rfl hsum2'
      _ = 8 * nOut * (d + 1) * M := by ring
  rw [isCircuitOfType_iff]
  refine ⟨⟨hwire, hdepth_le, le_rfl⟩, fun x q ↦ ?_⟩
  have hslot_props (q0 : Fin nOut) (m0 : Fin M) (r0 : Fin (d + 1)) :
      (idxEquiv (q0, m0, r0)).1 / B = q0.1 ∧
      (idxEquiv (q0, m0, r0)).1 % B / (d + 1) = m0.1 ∧
      (idxEquiv (q0, m0, r0)).1 % B % (d + 1) = r0.1 := by
    have hlt_rem : m0.1 * (d + 1) + r0.1 < B := by
      dsimp only [B]; nlinarith [m0.isLt, r0.isLt]
    refine ⟨?_, ?_, ?_⟩
    · rw [hidx_val, add_assoc, add_comm (q0.1 * B), Nat.add_mul_div_right _ _ hB_pos,
        Nat.div_eq_of_lt hlt_rem, zero_add]
    · rw [hidx_val, add_assoc, add_comm (q0.1 * B), Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hlt_rem, add_comm (m0.1 * (d + 1)),
        Nat.add_mul_div_right _ _ (Nat.succ_pos d), Nat.div_eq_of_lt r0.isLt, zero_add]
    · rw [hidx_val, add_assoc, add_comm (q0.1 * B), Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hlt_rem, add_comm (m0.1 * (d + 1)),
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r0.isLt]
  have hmkIdx (q0 : Fin nOut) (m0 r0 : ℕ) (hm0 : m0 < M) (hr0 : r0 < d + 1) :
      ∀ slot : Fin (nOut * B),
        (if h : q0.1 * B + m0 * (d + 1) + r0 < nOut * B then
          ⟨q0.1 * B + m0 * (d + 1) + r0, h⟩ else slot) =
          idxEquiv (q0, ⟨m0, hm0⟩, ⟨r0, hr0⟩) := fun _ ↦ by
    have hlt_rem : m0 * (d + 1) + r0 < B := by dsimp only [B]; nlinarith
    have hlt : q0.1 * B + m0 * (d + 1) + r0 < nOut * B := by
      have hq0 := q0.isLt
      nlinarith
    rw [dite_eq_left hlt]
    exact Fin.ext (by rw [hidx_val])
  let lv (t : ℕ) (j : Fin (nOut * B)) : ℝ := C.layerVals x t j
  have hlayer0 (j : Fin (nOut * B)) : lv 0 j = Sum.elim id x (C.init j) := by
    dsimp only [lv]
    exact (congrFun (C.layerVals_zero x) j).trans (C.initVals_apply x j)
  have hstep_val (t : ℕ) (ht : t < C.depth) (j : Fin (nOut * B)) :
      lv (t + 1) j = (multivarFamilyGate hM P hP t j).eval (lv t) := by
    dsimp only [lv]
    exact C.layerVals_succ_of_lt x ht j
  let val1 (t : ℕ) (m0 : Fin M) (r : ℕ) : ℝ :=
    if hr : r < d + 1 then lv t (idxEquiv (q, m0, ⟨r, hr⟩)) else 0
  have hPhase1 : ∀ t ≤ d₁, ∀ (m0 : Fin M),
      (∏ r ∈ Finset.range (treeLen (d + 1) t), val1 t m0 r) =
        ∏ r ∈ Finset.range (d + 1), val1 0 m0 r := by
    intro t ht m0
    induction t with
    | zero => simp [treeLen]
    | succ t ih =>
        have ht_lt : t < d₁ := ht
        have ht_le : t ≤ d₁ := Nat.le_of_lt ht_lt
        have ht_depth : t < C.depth := Nat.lt_of_lt_of_le ht_lt (Nat.le_add_right d₁ d₂)
        let kCur := treeLen (d + 1) t
        let kNext := treeLen (d + 1) (t + 1)
        have hkCur_le : kCur ≤ d + 1 := treeLen_le (Nat.succ_pos d) t
        have hkNext_le : kNext ≤ d + 1 := treeLen_le (Nat.succ_pos d) (t + 1)
        have hstep : (∏ r ∈ Finset.range kNext, val1 (t + 1) m0 r) =
            ∏ r ∈ Finset.range kNext,
              if 2 * r + 1 < kCur then val1 t m0 (2 * r) * val1 t m0 (2 * r + 1)
              else val1 t m0 (2 * r) := by
          refine Finset.prod_congr rfl fun r hr ↦ ?_
          have hr_k : r < kNext := Finset.mem_range.mp hr
          have hr_d : r < d + 1 := lt_of_lt_of_le hr_k hkNext_le
          have h2r_k : 2 * r < kCur := by
            have : kNext = (kCur + 1) / 2 := rfl
            omega
          have h2r_d : 2 * r < d + 1 := lt_of_lt_of_le h2r_k hkCur_le
          dsimp only [val1]
          rw [dite_eq_left hr_d, hstep_val t ht_depth]
          obtain ⟨hq_p, hm_p, hr_p⟩ := hslot_props q m0 ⟨r, hr_d⟩
          dsimp only at hq_p hm_p hr_p
          dsimp only [multivarFamilyGate]
          rw [ite_eq_left ht_lt, hq_p, hm_p, hr_p, ite_eq_left hr_k]
          have hm0_eta : (⟨m0.1, m0.isLt⟩ : Fin M) = m0 := Fin.eta m0 m0.isLt
          by_cases h2 : 2 * r + 1 < kCur
          · have h21_d : 2 * r + 1 < d + 1 := lt_of_lt_of_le h2 hkCur_le
            rw [ite_eq_left h2, StepGate.eval_mul, hmkIdx q m0.1 (2 * r) m0.isLt h2r_d,
              hmkIdx q m0.1 (2 * r + 1) m0.isLt h21_d, hm0_eta,
              dite_eq_left h2r_d, dite_eq_left h21_d, ite_eq_left h2]
          · rw [ite_eq_right h2, StepGate.eval_copy, hmkIdx q m0.1 (2 * r) m0.isLt h2r_d,
              hm0_eta, dite_eq_left h2r_d, ite_eq_right h2]
        rw [hstep, show kNext = (kCur + 1) / 2 from rfl, prod_pairFold, ← ih ht_le]
  have hInitProd (m0 : Fin M) : (∏ r ∈ Finset.range (d + 1), val1 0 m0 r) =
      let L := polyTermsList (P q) (hP q)
      if hmL : m0.1 < L.length then
        (L[m0.1]).1 * ∏ r' : Fin d,
          if hv : ((L[m0.1]).2 r').1 < n then x ⟨((L[m0.1]).2 r').1, hv⟩ else 1
      else 0 := by
    let L := polyTermsList (P q) (hP q)
    rw [Finset.prod_range_succ']
    have hr0 : val1 0 m0 0 =
        if hmL : m0.1 < L.length then (L[m0.1]).1 else 0 := by
      dsimp only [val1]
      rw [dite_eq_left (Nat.zero_lt_succ d), hlayer0]
      obtain ⟨hq_p, hm_p, hr_p⟩ := hslot_props q m0 ⟨0, Nat.zero_lt_succ d⟩
      dsimp only at hq_p hm_p hr_p
      change Sum.elim id x
        (multivarFamilyInitSlot P hP ((idxEquiv (q, m0, ⟨0, Nat.zero_lt_succ d⟩)).1 / B)
          ((idxEquiv (q, m0, ⟨0, Nat.zero_lt_succ d⟩)).1 % B / (d + 1))
          ((idxEquiv (q, m0, ⟨0, Nat.zero_lt_succ d⟩)).1 % B % (d + 1))) = _
      rw [hq_p, hm_p, hr_p, multivarFamilyInitSlot_zero]
      by_cases hmL : m0.1 < L.length
      · rw [dite_eq_left hmL, dite_eq_left hmL]; rfl
      · rw [dite_eq_right hmL, dite_eq_right hmL]; rfl
    rw [hr0]
    by_cases hmL : m0.1 < L.length
    · rw [dite_eq_left hmL, dite_eq_left hmL, mul_comm]
      congr 1
      rw [← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl fun r' _ ↦ ?_
      have hr'_d : r'.1 + 1 < d + 1 := Nat.succ_lt_succ r'.isLt
      dsimp only [val1]
      rw [dite_eq_left hr'_d, hlayer0]
      obtain ⟨hq_p, hm_p, hr_p⟩ := hslot_props q m0 ⟨r'.1 + 1, hr'_d⟩
      dsimp only at hq_p hm_p hr_p
      change Sum.elim id x
        (multivarFamilyInitSlot P hP ((idxEquiv (q, m0, ⟨r'.1 + 1, hr'_d⟩)).1 / B)
          ((idxEquiv (q, m0, ⟨r'.1 + 1, hr'_d⟩)).1 % B / (d + 1))
          ((idxEquiv (q, m0, ⟨r'.1 + 1, hr'_d⟩)).1 % B % (d + 1))) = _
      rw [hq_p, hm_p, hr_p, multivarFamilyInitSlot_succ, dite_eq_left hmL]
      dsimp only [encodeVar]
      by_cases hv : ((L[m0.1]).2 r').1 < n
      · rw [dite_eq_left hv, dite_eq_left hv]; rfl
      · rw [dite_eq_right hv, dite_eq_right hv]; rfl
    · rw [dite_eq_right hmL, dite_eq_right hmL, mul_zero]
  let val2 (s : ℕ) (m : ℕ) : ℝ :=
    if hm : m < M then lv (d₁ + s) (idxEquiv (q, ⟨m, hm⟩, ⟨0, Nat.succ_pos d⟩)) else 0
  have hPhase2 : ∀ s ≤ d₂,
      (∑ m ∈ Finset.range (treeLen M s), val2 s m) = ∑ m ∈ Finset.range M, val2 0 m := by
    intro s hs
    induction s with
    | zero => simp [treeLen]
    | succ s ih =>
        have hs_lt : s < d₂ := hs
        have hs_le : s ≤ d₂ := Nat.le_of_lt hs_lt
        have hs_depth : d₁ + s < C.depth := Nat.add_lt_add_left hs_lt d₁
        let kCur := treeLen M s
        let kNext := treeLen M (s + 1)
        have hkCur_le : kCur ≤ M := treeLen_le hM s
        have hkNext_le : kNext ≤ M := treeLen_le hM (s + 1)
        have hstep : (∑ m ∈ Finset.range kNext, val2 (s + 1) m) =
            ∑ m ∈ Finset.range kNext,
              if 2 * m + 1 < kCur then val2 s (2 * m) + val2 s (2 * m + 1) else val2 s (2 * m) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hm_k : m < kNext := Finset.mem_range.mp hm
          have hm_M : m < M := lt_of_lt_of_le hm_k hkNext_le
          have h2m_k : 2 * m < kCur := by
            have : kNext = (kCur + 1) / 2 := rfl
            omega
          have h2m_M : 2 * m < M := lt_of_lt_of_le h2m_k hkCur_le
          dsimp only [val2]
          rw [dite_eq_left hm_M, show d₁ + (s + 1) = (d₁ + s) + 1 by ring,
            hstep_val (d₁ + s) hs_depth]
          obtain ⟨hq_p, hm_p, hr_p⟩ := hslot_props q ⟨m, hm_M⟩ ⟨0, Nat.succ_pos d⟩
          dsimp only at hq_p hm_p hr_p
          dsimp only [multivarFamilyGate]
          rw [ite_eq_right (by omega : ¬ d₁ + s < d₁), hq_p, hm_p, hr_p,
            show d₁ + s - treeDepth (d + 1) = s from by dsimp only [d₁]; omega,
            ite_eq_left ⟨rfl, hm_k⟩]
          by_cases h2 : 2 * m + 1 < kCur
          · have h21_M : 2 * m + 1 < M := lt_of_lt_of_le h2 hkCur_le
            rw [ite_eq_left h2, StepGate.eval_add,
              hmkIdx q (2 * m) 0 h2m_M (Nat.succ_pos d),
              hmkIdx q (2 * m + 1) 0 h21_M (Nat.succ_pos d),
              dite_eq_left h2m_M, dite_eq_left h21_M, ite_eq_left h2]
          · rw [ite_eq_right h2, StepGate.eval_copy,
              hmkIdx q (2 * m) 0 h2m_M (Nat.succ_pos d), dite_eq_left h2m_M, ite_eq_right h2]
        rw [hstep, show kNext = (kCur + 1) / 2 from rfl, sum_pairFold, ← ih hs_le]
  have heval_sum : C.eval x q = ∑ m ∈ Finset.range M, val2 0 m := by
    rw [LayeredCircuit.eval_apply]
    have hidx0 : C.outputs q = idxEquiv (q, ⟨0, hM⟩, ⟨0, Nat.succ_pos d⟩) :=
      Fin.ext (by dsimp [C, multivarFamilyCircuit]; rw [hidx_val]; dsimp [B, M]; ring)
    have hlv_eq : C.layerVals x C.depth (C.outputs q) =
        lv (d₁ + d₂) (idxEquiv (q, ⟨0, hM⟩, ⟨0, Nat.succ_pos d⟩)) := by
      dsimp only [lv]
      change C.layerVals x (d₁ + d₂) (C.outputs q) = C.layerVals x (d₁ + d₂) _
      exact congrArg (C.layerVals x (d₁ + d₂)) hidx0
    have hv : lv (d₁ + d₂) (idxEquiv (q, ⟨0, hM⟩, ⟨0, Nat.succ_pos d⟩)) = val2 d₂ 0 := by
      dsimp only [val2]
      rw [dite_eq_left (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)]
    have hsum1_eq : val2 d₂ 0 = ∑ m ∈ Finset.range (treeLen M d₂), val2 d₂ m := by
      rw [treeLen_treeDepth hM, Finset.sum_range_one]
    rw [hlv_eq, hv, hsum1_eq]
    exact hPhase2 d₂ le_rfl
  rw [heval_sum]
  let L := polyTermsList (P q) (hP q)
  have hL_le : L.length ≤ M := by
    rw [polyTermsList_length]
    exact (Finset.le_sup (f := fun q ↦ (P q).support.card) (Finset.mem_univ q)).trans
      (le_max_right 1 _)
  have hterm_eq : ∀ m ∈ Finset.range M, val2 0 m =
      if hmL : m < L.length then
        (L[m]).1 * ∏ r' : Fin d,
          if hv : ((L[m]).2 r').1 < n then x ⟨((L[m]).2 r').1, hv⟩ else 1
      else 0 := fun m hm ↦ by
    have hm_M : m < M := Finset.mem_range.mp hm
    dsimp only [val2]
    rw [dite_eq_left hm_M, Nat.add_zero]
    have hv1 : lv d₁ (idxEquiv (q, ⟨m, hm_M⟩, ⟨0, Nat.succ_pos d⟩)) =
        val1 d₁ ⟨m, hm_M⟩ 0 := by
      dsimp only [val1]; rw [dite_eq_left (Nat.succ_pos d)]
    have hprod1_eq : val1 d₁ ⟨m, hm_M⟩ 0 =
        ∏ k ∈ Finset.range (treeLen (d + 1) d₁), val1 d₁ ⟨m, hm_M⟩ k := by
      rw [treeLen_treeDepth (Nat.succ_pos d), Finset.prod_range_one]
    rw [hv1, hprod1_eq, hPhase1 d₁ le_rfl ⟨m, hm_M⟩, hInitProd ⟨m, hm_M⟩]
  rw [Finset.sum_congr rfl hterm_eq]
  have hsub_sum : (∑ m ∈ Finset.range M, if hmL : m < L.length then
      (L[m]).1 * ∏ r' : Fin d,
        if hv : ((L[m]).2 r').1 < n then x ⟨((L[m]).2 r').1, hv⟩ else 1
      else 0) =
      ∑ m ∈ Finset.range L.length, if hmL : m < L.length then
        (L[m]).1 * ∏ r' : Fin d,
          if hv : ((L[m]).2 r').1 < n then x ⟨((L[m]).2 r').1, hv⟩ else 1
      else 0 := by
    symm
    refine Finset.sum_subset (Finset.range_mono hL_le) fun m _ hm_not ↦ ?_
    rw [Finset.mem_range] at hm_not
    exact dite_eq_right hm_not
  rw [hsub_sum, ← list_map_sum_eq_sum_range L
    (fun p ↦ p.1 * ∏ r' : Fin d, if hv : (p.2 r').1 < n then x ⟨(p.2 r').1, hv⟩ else 1),
    polyTermsList_eval_sum]

/-- Explicit balanced binary-tree arithmetic circuit evaluating a scalar degree-`d` multivariate
polynomial `P ∈ multivarPolySpace n d` (`lem:AC-construction-multivar-poly`). -/
noncomputable def multivarPolyCircuit (n d : ℕ) (P : MvPolynomial (Fin n) ℝ)
    (hP : P ∈ multivarPolySpace n d) : LayeredCircuit n 1 :=
  multivarFamilyCircuit n 1 d (fun _ ↦ P) (fun _ ↦ hP)

/-- Explicit depth bound `(log₂(d + 1) + 1) + (d * (log₂(n + 1) + 1) + 1)` for `multivarPolyCircuit`
and `multivarPolyMatCircuit`. -/
def multivarCircuitDepth (n d : ℕ) : ℕ :=
  (Nat.log 2 (d + 1) + 1) + (d * (Nat.log 2 (n + 1) + 1) + 1)

theorem multivarCircuitDepth_def (n d : ℕ) :
    multivarCircuitDepth n d =
      (Nat.log 2 (d + 1) + 1) + (d * (Nat.log 2 (n + 1) + 1) + 1) := by rfl

/-- Explicit monomial-count upper bound `(n + 1) ^ d` multiplied by `(d + 1)` for the width of a
degree-`d` balanced-tree polynomial evaluator. -/
def multivarCircuitWidth (n d : ℕ) : ℕ := (d + 1) * (n + 1) ^ d

theorem multivarCircuitWidth_def (n d : ℕ) :
    multivarCircuitWidth n d = (d + 1) * (n + 1) ^ d := by rfl

/-- Wire-count, depth, width, and exact evaluation specification of `multivarPolyCircuit`
(`lem:AC-construction-multivar-poly`). -/
theorem multivarPolyCircuit_spec {n d : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hP : P ∈ multivarPolySpace n d) :
    IsCircuitOfType n (8 * multivarCircuitWidth n d) (multivarCircuitDepth n d)
      (multivarCircuitWidth n d) (multivarPolyCircuit n d P hP) ∧
    ∀ x : Fin n → ℝ, (multivarPolyCircuit n d P hP).eval x 0 = MvPolynomial.eval x P := by
  obtain ⟨hC, hEval⟩ := multivarFamilyCircuit_spec n 1 d (fun _ ↦ P) (fun _ ↦ hP)
  have hM_le : max 1 (Finset.univ.sup fun _ : Fin 1 ↦ P.support.card) ≤ (n + 1) ^ d :=
    max_le (Nat.one_le_pow d (n + 1) (Nat.succ_pos n))
      (Finset.sup_le fun _ _ ↦ support_card_restrictTotalDegree_le hP)
  rw [isCircuitOfType_iff] at hC ⊢
  refine ⟨⟨hC.1.trans ?_, hC.2.1, hC.2.2.trans ?_⟩, fun x ↦ hEval x 0⟩
  · calc 8 * 1 * (d + 1) * max 1 (Finset.univ.sup fun _ : Fin 1 ↦ P.support.card)
        = 8 * ((d + 1) * max 1 (Finset.univ.sup fun _ : Fin 1 ↦ P.support.card)) := by ring
      _ ≤ 8 * multivarCircuitWidth n d := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left _ hM_le)
  · calc 1 * (max 1 (Finset.univ.sup fun _ : Fin 1 ↦ P.support.card) * (d + 1))
        = (d + 1) * max 1 (Finset.univ.sup fun _ : Fin 1 ↦ P.support.card) := by ring
      _ ≤ multivarCircuitWidth n d := Nat.mul_le_mul_left _ hM_le

/-- Parallel balanced-tree arithmetic circuit evaluating a matrix family
`P : Fin N → Fin D → MvPolynomial (Fin (N * D)) ℝ` on flattened matrix inputs `flattenMat u`
(`lem:AC-construction-multivar-poly`). -/
noncomputable def multivarPolyMatCircuit (N D d : ℕ)
    (P : Fin N → Fin D → MvPolynomial (Fin (N * D)) ℝ)
    (hP : ∀ i j, P i j ∈ multivarPolySpace (N * D) d) :
    LayeredCircuit (N * D) (N * D) :=
  multivarFamilyCircuit (N * D) (N * D) d
    (fun q ↦ P (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2) (fun _ ↦ hP _ _)

/-- Wire-count, depth, width, and exact matrix evaluation specification of
`multivarPolyMatCircuit` (`lem:AC-construction-multivar-poly`). -/
theorem multivarPolyMatCircuit_spec {N D d : ℕ}
    {P : Fin N → Fin D → MvPolynomial (Fin (N * D)) ℝ}
    (hP : ∀ i j, P i j ∈ multivarPolySpace (N * D) d) :
    IsCircuitOfType (N * D) (8 * (N * D) * multivarCircuitWidth (N * D) d)
      (multivarCircuitDepth (N * D) d) ((N * D) * multivarCircuitWidth (N * D) d)
      (multivarPolyMatCircuit N D d P hP) ∧
    ∀ u : Matrix (Fin N) (Fin D) ℝ,
      unflattenVec ((multivarPolyMatCircuit N D d P hP).eval (flattenMat u)) =
        Matrix.of fun i j ↦ MvPolynomial.eval (flattenMat u) (P i j) := by
  let Pf : Fin (N * D) → MvPolynomial (Fin (N * D)) ℝ :=
    fun q ↦ P (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2
  have hPf : ∀ q, Pf q ∈ multivarPolySpace (N * D) d := fun q ↦ hP _ _
  obtain ⟨hC, hEval⟩ := multivarFamilyCircuit_spec (N * D) (N * D) d Pf hPf
  have hM_le : max 1 (Finset.univ.sup fun q : Fin (N * D) ↦ (Pf q).support.card) ≤
      (N * D + 1) ^ d :=
    max_le (Nat.one_le_pow d (N * D + 1) (Nat.succ_pos _))
      (Finset.sup_le fun q _ ↦ support_card_restrictTotalDegree_le (hPf q))
  rw [isCircuitOfType_iff] at hC ⊢
  refine ⟨⟨hC.1.trans ?_, hC.2.1, hC.2.2.trans ?_⟩, fun u ↦ ?_⟩
  · calc 8 * (N * D) * (d + 1) *
          max 1 (Finset.univ.sup fun q : Fin (N * D) ↦ (Pf q).support.card)
        ≤ 8 * (N * D) * ((d + 1) * (N * D + 1) ^ d) := by
          rw [mul_assoc (8 * (N * D))]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hM_le)
      _ = 8 * (N * D) * multivarCircuitWidth (N * D) d := rfl
  · calc (N * D) * (max 1 (Finset.univ.sup fun q : Fin (N * D) ↦ (Pf q).support.card) * (d + 1))
        = (N * D) * ((d + 1) * max 1 (Finset.univ.sup fun q : Fin (N * D) ↦ (Pf q).support.card)) :=
          by ring
      _ ≤ (N * D) * multivarCircuitWidth (N * D) d :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hM_le)
  · ext i j
    simp only [unflattenVec_apply, Matrix.of_apply, multivarPolyMatCircuit]
    change (multivarFamilyCircuit (N * D) (N * D) d Pf hPf).eval (flattenMat u)
      (finProdFinEquiv (i, j)) = _
    rw [hEval]
    dsimp only [Pf]
    rw [Equiv.symm_apply_apply]

/-- **Logarithmic-Layer Cyclic `BaseConv` Implementation of Multivariate Polynomials**
(`cor:multivar-circuitpoly-to-BC`, cyclic form): simulates `multivarPolyMatCircuit` via
`circuit_to_cyclicBaseConv`. -/
theorem bc_multivar_polys_log_layers_cyclic {N D d : ℕ} (hD : 1 ≤ D)
    {P : Fin N → Fin D → MvPolynomial (Fin (N * D)) ℝ}
    (hP : ∀ i j, P i j ∈ multivarPolySpace (N * D) d) :
    let Δ := multivarCircuitDepth (N * D) d
    let w := (N * D) * multivarCircuitWidth (N * D) d
    ∃ (ℓ N' : ℕ) (M : CyclicBaseConvNetwork N ℓ D N' D),
      ℓ ≤ 50 * (Δ + 1) * (Nat.log 2 (max 2 (w + N * D)) + 1) ∧
      N' ≤ 64 * (w + N * D) ∧
      (∀ t, InKaleidoscope 1 2 (M.layers t).W) ∧
      ∀ u : Matrix (Fin N) (Fin D) ℝ,
        M.eval u = Matrix.of fun i j ↦ MvPolynomial.eval (flattenMat u) (P i j) := by
  obtain ⟨hC, hEval⟩ := multivarPolyMatCircuit_spec hP
  obtain ⟨ℓ, N', M, hℓ, hN', hK, hMEval⟩ :=
    circuit_to_cyclicBaseConv hD (multivarPolyMatCircuit N D d P hP) hC
  exact ⟨ℓ, N', M, hℓ, hN', hK, fun u ↦ (hMEval u).trans (hEval u)⟩

/-- **Logarithmic-Layer Strictly Causal `BaseConv` Implementation of Multivariate Polynomials**
(`cor:multivar-circuitpoly-to-BC`): simulates `multivarPolyMatCircuit` via `circuit_to_baseConv`. -/
theorem bc_multivar_polys_log_layers {N D d : ℕ} (hD : 1 ≤ D)
    {P : Fin N → Fin D → MvPolynomial (Fin (N * D)) ℝ}
    (hP : ∀ i j, P i j ∈ multivarPolySpace (N * D) d) :
    let Δ := multivarCircuitDepth (N * D) d
    let w := (N * D) * multivarCircuitWidth (N * D) d
    ∃ (Δ' N' : ℕ) (M : BaseConvNetwork N Δ' D N' D),
      Δ' ≤ 150 * (Δ + 1) * (Nat.log 2 (max 2 (w + N * D)) + 1) ∧
      N' ≤ 64 * (100 * (Δ + 1) * (Nat.log 2 (max 2 (w + N * D)) + 1) + 1) * (w + N * D) ∧
      (∀ t, InKaleidoscope 1 2 (M.layers t).W) ∧
      ∀ u : Matrix (Fin N) (Fin D) ℝ,
        M.eval u = Matrix.of fun i j ↦ MvPolynomial.eval (flattenMat u) (P i j) := by
  obtain ⟨hC, hEval⟩ := multivarPolyMatCircuit_spec hP
  obtain ⟨Δ', N', M, hΔ', hN', hK, hMEval⟩ :=
    circuit_to_baseConv hD (multivarPolyMatCircuit N D d P hP) hC
  exact ⟨Δ', N', M, hΔ', hN', hK, fun u ↦ (hMEval u).trans (hEval u)⟩

/-- **Multivariate Universal Approximation by `BaseConv` (`app:thm_baseconv_multivariate_jacksons`,
unmixed smoothness)**: for `1 ≤ D`, `1 ≤ k`, `0 < ε`, and coordinatewise `(k, L)`-smooth matrix
entries `fBar`, with `d = multivarSmoothDegBound (N * D) k L ε`, there exists a strictly causal
`BaseConv` network with `(BB^*)^1_2` weights approximating `multivarLift fBar` within `ε` in
`matSupNorm` on `matUnitCube N D`. -/
theorem bc_approx_multivar_func {N D k : ℕ} (hD : 1 ≤ D) (hk : 1 ≤ k) {L ε : ℝ} (hε : 0 < ε)
    (fBar : Fin N → Fin D → (Fin (N * D) → ℝ) → ℝ)
    (hf : ∀ i j, IsMultivarUnmixedSmooth k L (fBar i j)) :
    let d := multivarSmoothDegBound (N * D) k L ε
    let Δ := multivarCircuitDepth (N * D) d
    let w := (N * D) * multivarCircuitWidth (N * D) d
    ∃ (Δ' N' : ℕ) (M : BaseConvNetwork N Δ' D N' D),
      Δ' ≤ 150 * (Δ + 1) * (Nat.log 2 (max 2 (w + N * D)) + 1) ∧
      (N' ≤ 64 * (100 * (Δ + 1) * (Nat.log 2 (max 2 (w + N * D)) + 1) + 1) * (w + N * D) ∧
      ∀ t, InKaleidoscope 1 2 (M.layers t).W) ∧
      ∀ u ∈ matUnitCube N D, matSupNorm (M.eval u - multivarLift fBar u) ≤ ε := by
  intro d Δ w
  obtain ⟨P, hP_mem, hP_err⟩ := pointwise_error_multivar (N := N) (D := D) hk hε fBar hf
  obtain ⟨Δ', N', M, hΔ', hN', hK, hEval⟩ := bc_multivar_polys_log_layers hD hP_mem
  exact ⟨Δ', N', M, hΔ', ⟨hN', hK⟩, fun u hu ↦ by rw [hEval u]; exact hP_err u hu⟩

/-- **Multivariate Universal Approximation by `BaseConv` (`app:thm_baseconv_multivariate_jacksons`,
Fréchet smoothness)**: variant for `IsMultivarMixedSmooth k L (fBar i j)`. -/
theorem bc_approx_multivar_func_mixed {N D k : ℕ} (hD : 1 ≤ D) (hk : 1 ≤ k) {L ε : ℝ}
    (hε : 0 < ε) (fBar : Fin N → Fin D → (Fin (N * D) → ℝ) → ℝ)
    (hf : ∀ i j, IsMultivarMixedSmooth k L (fBar i j)) :
    let d := multivarSmoothDegBound (N * D) k L ε
    let Δ := multivarCircuitDepth (N * D) d
    let w := (N * D) * multivarCircuitWidth (N * D) d
    ∃ (Δ' N' : ℕ) (M : BaseConvNetwork N Δ' D N' D),
      (Δ' ≤ 150 * (Δ + 1) * (Nat.log 2 (max 2 (w + N * D)) + 1) ∧
      N' ≤ 64 * (100 * (Δ + 1) * (Nat.log 2 (max 2 (w + N * D)) + 1) + 1) * (w + N * D)) ∧
      (∀ t, InKaleidoscope 1 2 (M.layers t).W) ∧
      ∀ u ∈ matUnitCube N D, matSupNorm (M.eval u - multivarLift fBar u) ≤ ε := by
  obtain ⟨Δ', N', M, hΔ', ⟨hN', hK⟩, herr⟩ :=
    bc_approx_multivar_func hD hk hε fBar fun i j ↦ isMultivarMixedSmooth_to_unmixed (hf i j)
  exact ⟨Δ', N', M, ⟨hΔ', hN'⟩, hK, herr⟩

end Papers.arxiv_2503_12295
