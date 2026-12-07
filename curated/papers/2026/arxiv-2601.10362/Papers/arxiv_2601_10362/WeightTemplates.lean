module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, Vlad-Florin Dragoi,
   "Generalized Weight Structure of Polar Codes: Selected Template Polynomials",
   arXiv:2601.10362 (v1), https://arxiv.org/abs/2601.10362. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10362.GeneralWeight

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Selected Template Polynomials and Nesting Weight Formulas

This module formalizes the remaining polynomial weight templates of Section IV and their proofs
from Appendices D, E, F, and G (plus the unnumbered proof section at line 1997) of
`arXiv:2601.10362v1`:
1. Rank-$\ell$ and a degree drop (Lemma 3);
2. Complementary flip weight (Lemma 4);
3. Shared $3$-term cubic kernels $P_B$ and $P_C$ (Lemma 5);
4. Nesting / weight-scaling (Lemma 6) and nesting of $2d$ kernels
   (Corollary 1).

## Main declarations

* `rankLDegreeDropEval`, `rankLDegreeDropEval_def`,
  `rankLDegreeDropEval_apply`, `rankLDegreeDropNormalizedWeight`,
  `rankLDegreeDropNormalizedWeight_def`,
  `rankLDegreeDropNormalizedWeight_zero`,
  `rankLDegreeDropNormalizedWeight_deg_two`,
  `normalizedWeight_rankLDegreeDropEval`,
  `hammingNorm_rankLDegreeDropEval`,
  `normalizedWeight_rankLDegreeDropEval_zero`,
  `hammingNorm_rankLDegreeDropEval_zero`,
  `normalizedWeight_rankLDegreeDropEval_deg_two`,
  `hammingNorm_rankLDegreeDropEval_deg_two`: rank-$\ell$ degree-drop polynomial template
  $P(X) = \sum_{j=1}^{\ell} f_j(X) + g(X)$ and its exact Hamming and normalized weights.
* `complFlipEval`, `complFlipEval_def`, `complFlipEval_apply`,
  `hammingNorm_complFlipEval_of_mem`,
  `hammingNorm_complFlipEval_rat_of_mem`,
  `normalizedWeight_complFlipEval_of_mem`,
  `normalizedWeight_complFlipEval_same_deg`,
  `normalizedWeight_complFlipEval_deg_sub_one`,
  `hammingNorm_complFlipEval_deg_sub_one`,
  `hammingNorm_complFlipEval_of_notMem`,
  `complFlipEval_notMem_counterexample`: complementary-flip polynomial template
  $P(X) = f(X) + (X_j + 1) g(X)$, its exact weight for $j \in \mathrm{ind}(f)$ and for
  $j \notin \mathrm{ind}(f)$, and a concrete $m = 4$ counterexample when $j \notin \mathrm{ind}(f)$.
* `sharedThreeTermKernelB`, `sharedThreeTermKernelB_def`,
  `sharedThreeTermKernelC`, `sharedThreeTermKernelC_def`,
  `sigmaKernel_sharedThreeTermKernelB`,
  `sigmaKernel_sharedThreeTermKernelC`,
  `normalizedWeight_sharedThreeTermB`,
  `hammingNorm_sharedThreeTermB`,
  `normalizedWeight_sharedThreeTermC`,
  `hammingNorm_sharedThreeTermC`: shared $3$-term cubic kernels $Q_B, Q_C$ and their
  nested extensions $P_B, P_C$ with $\Sigma(P_B) = \Sigma(P_C) = 2$.
* `nestedPolyEval`, `nestedPolyEval_def`, `nestedPolyEval_apply`,
  `factoredPolyEval_eq_nestedPolyEval`,
  `IsDisjointFromMonomial`, `isDisjointFromMonomial_def`,
  `isDisjointFromMonomial_factoredPolyEval_empty`,
  `isDisjointFromMonomial_rankLDegreeDropEval`,
  `isDisjointFromMonomial_complFlipEval`,
  `two_pow_mul_hammingNorm_nestedPolyEval`,
  `normalizedWeight_nestedPolyEval`,
  `normalizedWeight_nestedPolyEval_add`,
  `normalizedWeight_nestedPolyEval_eq_two`,
  `hammingNorm_nestedPolyEval_rat_of_normalizedWeight_eq_two`,
  `hammingNorm_nestedPolyEval_of_normalizedWeight_eq_two`,
  `normalizedWeight_nested_rankLDegreeDropEval_zero`,
  `hammingNorm_nested_rankLDegreeDropEval_zero`,
  `normalizedWeight_nested_rankLDegreeDropEval_deg_two`,
  `hammingNorm_nested_rankLDegreeDropEval_deg_two`,
  `normalizedWeight_nested_complFlipEval_deg_sub_one`,
  `hammingNorm_nested_complFlipEval_deg_sub_one`: variable-disjoint monomial nesting
  $P(X) = h(X) Q(X)$, weight-scaling formula $\Sigma(P) = 2^{r - (s + t)} \Sigma(Q)$, and
  nesting of $2d$ kernels.

## Source correspondence

* Section IV, Lemma 3 (`\label{lem:affine-deg-r}`, Equation (10)
  `\label{eq:rank-l-deg-drop}`) and unnumbered proof section (lines 1997–2091) ->
  `rankLDegreeDropEval`, `rankLDegreeDropNormalizedWeight`,
  `normalizedWeight_rankLDegreeDropEval`, `hammingNorm_rankLDegreeDropEval`,
  `normalizedWeight_rankLDegreeDropEval_zero`,
  `hammingNorm_rankLDegreeDropEval_zero`,
  `normalizedWeight_rankLDegreeDropEval_deg_two`,
  `hammingNorm_rankLDegreeDropEval_deg_two`.
* Section IV, Lemma 4 (`\label{lem:compl-flip}`, Equation (11) `\label{eq:compl-flip-weight}`)
  and Appendices D and E ->
  `complFlipEval`, `hammingNorm_complFlipEval_of_mem`,
  `hammingNorm_complFlipEval_rat_of_mem`,
  `normalizedWeight_complFlipEval_of_mem`,
  `normalizedWeight_complFlipEval_same_deg`,
  `normalizedWeight_complFlipEval_deg_sub_one`,
  `hammingNorm_complFlipEval_deg_sub_one`,
  `hammingNorm_complFlipEval_of_notMem`,
  `complFlipEval_notMem_counterexample`.
* Section IV, Lemma 5 and Appendix F ->
  `sharedThreeTermKernelB`, `sharedThreeTermKernelC`,
  `sigmaKernel_sharedThreeTermKernelB`, `sigmaKernel_sharedThreeTermKernelC`,
  `normalizedWeight_sharedThreeTermB`, `hammingNorm_sharedThreeTermB`,
  `normalizedWeight_sharedThreeTermC`, `hammingNorm_sharedThreeTermC`.
* Section IV.A, Lemma 6 (`\label{lem:nesting}`, Equation (12) `\label{eq:nesting}`),
  Corollary 1, and Appendix G ->
  `nestedPolyEval`, `IsDisjointFromMonomial`,
  `two_pow_mul_hammingNorm_nestedPolyEval`, `normalizedWeight_nestedPolyEval`,
  `normalizedWeight_nestedPolyEval_add`,
  `normalizedWeight_nestedPolyEval_eq_two`,
  `hammingNorm_nestedPolyEval_rat_of_normalizedWeight_eq_two`,
  `hammingNorm_nestedPolyEval_of_normalizedWeight_eq_two`,
  `normalizedWeight_nested_rankLDegreeDropEval_zero`,
  `hammingNorm_nested_rankLDegreeDropEval_zero`,
  `normalizedWeight_nested_rankLDegreeDropEval_deg_two`,
  `hammingNorm_nested_rankLDegreeDropEval_deg_two`,
  `normalizedWeight_nested_complFlipEval_deg_sub_one`,
  `hammingNorm_nested_complFlipEval_deg_sub_one`.

## Formalization notes

* In Lemma 4, the statement requires only
  $\mathrm{ind}(g) \cap (\mathrm{ind}(f) \cup \{j\}) = \varnothing$, omitting the condition
  $j \in \mathrm{ind}(f)$ that is used in the proofs in Appendices D and E (where $f(X) = 1$ is
  said to force $X_j = 1$ so that the supports of $f$ and $(X_j + 1) g$ are disjoint). We
  include `hj : j ∈ f` in `hammingNorm_complFlipEval_of_mem`,
  `hammingNorm_complFlipEval_rat_of_mem`, and
  `normalizedWeight_complFlipEval_of_mem`, provide the exact formula for $j \notin f$ in
  `hammingNorm_complFlipEval_of_notMem`, and record a concrete counterexample for
  $j \notin f$ in `complFlipEval_notMem_counterexample`.
-/

public section

namespace Papers.arxiv_2601_10362

open Finset Function
open scoped BigOperators

open TauCeti

/-! ### Auxiliary lemmas on Hamming weight of binary sums, products, and monomials -/

section Helpers

private lemma zmod_two_ne_zero_iff_eq_one' : ∀ x : ZMod 2, x ≠ 0 ↔ x = 1 := by
  decide

private lemma zmod_two_mul_eq_one_iff' : ∀ u v : ZMod 2, u * v = 1 ↔ u = 1 ∧ v = 1 := by
  decide

private lemma zmod_two_mul_ne_zero_iff : ∀ u v : ZMod 2, u * v ≠ 0 ↔ u = 1 ∧ v ≠ 0 := by
  decide

private lemma zmod_two_add_one_eq_one_iff : ∀ u : ZMod 2, u + 1 = 1 ↔ u = 0 := by
  decide

private lemma zmod_two_add_mul_indicator :
    ∀ a b : ZMod 2,
      (if a + b ≠ 0 then (1 : ℕ) else 0) + 2 * (if a * b ≠ 0 then 1 else 0) =
        (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) := by
  decide

private lemma hammingNorm_add_add_two_mul_hammingNorm_mul {α : Type*} [Fintype α]
    (A B : α → ZMod 2) :
    hammingNorm (fun x ↦ A x + B x) + 2 * hammingNorm (fun x ↦ A x * B x) =
      hammingNorm A + hammingNorm B := by
  simp only [hammingNorm, card_filter]
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  exact zmod_two_add_mul_indicator (A x) (B x)

private lemma zmod_two_prod_eq_one_iff' {m : ℕ} (A : Finset (Fin m)) (x : Fin m → ZMod 2) :
    ∏ j ∈ A, x j = 1 ↔ ∀ j ∈ A, x j = 1 := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    rw [prod_insert ha, zmod_two_mul_eq_one_iff', ih, forall_mem_insert]

private lemma card_filter_forall_eq_one' {m : ℕ} (A : Finset (Fin m)) :
    (Finset.univ.filter (fun x : Fin m → ZMod 2 ↦ ∀ j ∈ A, x j = 1)).card =
      2 ^ (m - A.card) := by
  have h_eq :
      Finset.univ.filter (fun x : Fin m → ZMod 2 ↦ ∀ j ∈ A, x j = 1) =
        Fintype.piFinset (fun j : Fin m ↦
          if j ∈ A then ({1} : Finset (ZMod 2)) else Finset.univ) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun j ↦ ?_
    by_cases hj : j ∈ A <;> simp [hj]
  rw [h_eq, Fintype.card_piFinset]
  have h_card :
      (∏ j : Fin m,
          (if j ∈ A then ({1} : Finset (ZMod 2)) else Finset.univ).card) =
        ∏ j : Fin m, if j ∈ A then 1 else 2 := by
    refine prod_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ A <;> simp [hj]
  rw [h_card, prod_ite, prod_const_one, one_mul, prod_const]
  have h_compl : (Finset.univ.filter (fun j : Fin m ↦ j ∉ A)) = Aᶜ := by
    ext j
    simp
  rw [h_compl, card_compl, Fintype.card_fin]

private lemma hammingNorm_monomial {m : ℕ} (A : Finset (Fin m)) :
    hammingNorm (fun x : Fin m → ZMod 2 ↦ ∏ j ∈ A, x j) = 2 ^ (m - A.card) := by
  rw [← card_filter_forall_eq_one' A]
  unfold hammingNorm
  congr 1
  ext x
  simp [zmod_two_ne_zero_iff_eq_one']

private lemma hammingNorm_flipped_monomial {m : ℕ} (A : Finset (Fin m)) (j : Fin m)
    (hj : j ∉ A) :
    hammingNorm (fun x : Fin m → ZMod 2 ↦ (x j + 1) * ∏ i ∈ A, x i) =
      2 ^ (m - (A.card + 1)) := by
  have h_eq :
      Finset.univ.filter (fun x : Fin m → ZMod 2 ↦ (x j + 1) * ∏ i ∈ A, x i ≠ 0) =
        Fintype.piFinset (fun i : Fin m ↦
          if i = j then ({0} : Finset (ZMod 2))
          else if i ∈ A then ({1} : Finset (ZMod 2))
          else Finset.univ) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset,
      zmod_two_ne_zero_iff_eq_one', zmod_two_mul_eq_one_iff',
      zmod_two_add_one_eq_one_iff, zmod_two_prod_eq_one_iff']
    constructor
    · rintro ⟨hxj, hxA⟩ i
      by_cases hij : i = j
      · subst hij
        simp [hxj]
      · by_cases hiA : i ∈ A
        · simp [hij, hiA, hxA i hiA]
        · simp [hij, hiA]
    · intro hx
      refine ⟨?_, fun i hiA ↦ ?_⟩
      · simpa using hx j
      · have hij : i ≠ j := fun h ↦ hj (h ▸ hiA)
        simpa [hij, hiA] using hx i
  unfold hammingNorm
  rw [h_eq, Fintype.card_piFinset]
  have h_card :
      (∏ i : Fin m,
          (if i = j then ({0} : Finset (ZMod 2))
          else if i ∈ A then ({1} : Finset (ZMod 2))
          else Finset.univ).card) =
        ∏ i : Fin m, if i ∈ insert j A then 1 else 2 := by
    refine prod_congr rfl fun i _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp
    · by_cases hiA : i ∈ A <;> simp [hij, hiA]
  rw [h_card, prod_ite, prod_const_one, one_mul, prod_const]
  have h_compl : (Finset.univ.filter (fun i : Fin m ↦ i ∉ insert j A)) = (insert j A)ᶜ := by
    ext i
    simp
  rw [h_compl, card_compl, Fintype.card_fin, card_insert_of_notMem hj]

private lemma two_pow_mul_hammingNorm_monomial_mul {m : ℕ} (h : Finset (Fin m))
    (Q : (Fin m → ZMod 2) → ZMod 2)
    (hQ : ∀ ⦃x y : Fin m → ZMod 2⦄, (∀ j ∉ h, x j = y j) → Q x = Q y) :
    2 ^ h.card * hammingNorm (fun x : Fin m → ZMod 2 ↦ (∏ j ∈ h, x j) * Q x) =
      hammingNorm Q := by
  let U : Finset (Fin m → ZMod 2) :=
    Finset.univ.filter (fun u : Fin m → ZMod 2 ↦ ∀ j ∈ hᶜ, u j = 1)
  let V : Finset (Fin m → ZMod 2) :=
    Finset.univ.filter (fun v : Fin m → ZMod 2 ↦ (∏ j ∈ h, v j) * Q v ≠ 0)
  let W : Finset (Fin m → ZMod 2) :=
    Finset.univ.filter (fun x : Fin m → ZMod 2 ↦ Q x ≠ 0)
  have hU_card : U.card = 2 ^ h.card := by
    have hc := card_filter_forall_eq_one' hᶜ
    have hle : h.card ≤ m := by simpa using card_le_univ h
    rw [card_compl, Fintype.card_fin, Nat.sub_sub_self hle] at hc
    exact hc
  have hbij : (U ×ˢ V).card = W.card := by
    refine Finset.card_nbij'
      (fun p : (Fin m → ZMod 2) × (Fin m → ZMod 2) ↦
        fun j : Fin m ↦ if j ∈ h then p.1 j else p.2 j)
      (fun x : Fin m → ZMod 2 ↦
        (fun j : Fin m ↦ if j ∈ h then x j else 1,
         fun j : Fin m ↦ if j ∈ h then 1 else x j))
      ?_ ?_ ?_ ?_
    · rintro ⟨u, v⟩ hp
      simp only [mem_coe, mem_product, U, V, mem_filter, mem_univ, true_and,
        zmod_two_mul_ne_zero_iff] at hp
      simp only [mem_coe, W, mem_filter, mem_univ, true_and]
      have hQv : Q (fun j ↦ if j ∈ h then u j else v j) = Q v := by
        apply hQ
        intro j hj
        simp [hj]
      rw [hQv]
      exact hp.2.2
    · intro x hx
      simp only [mem_coe, W, mem_filter, mem_univ, true_and] at hx
      simp only [mem_coe, mem_product, U, V, mem_filter, mem_univ, true_and,
        zmod_two_mul_ne_zero_iff, zmod_two_prod_eq_one_iff', mem_compl]
      refine ⟨fun j hj ↦ by simp [hj], ⟨fun j hj ↦ by simp [hj], ?_⟩⟩
      have hQx : Q (fun j ↦ if j ∈ h then 1 else x j) = Q x := by
        apply hQ
        intro j hj
        simp [hj]
      rw [hQx]
      exact hx
    · rintro ⟨u, v⟩ hp
      simp only [mem_coe, mem_product, U, V, mem_filter, mem_univ, true_and,
        zmod_two_mul_ne_zero_iff, zmod_two_prod_eq_one_iff', mem_compl] at hp
      ext j
      · by_cases hj : j ∈ h
        · simp [hj]
        · simp [hj, hp.1 j hj]
      · by_cases hj : j ∈ h
        · simp [hj, hp.2.1 j hj]
        · simp [hj]
    · intro x _
      ext j
      by_cases hj : j ∈ h <;> simp [hj]
  rw [card_product, hU_card] at hbij
  exact hbij

end Helpers

/-! ### 1. Rank-$\ell$ and a degree drop (Lemma 3) -/

section RankLDegreeDrop

/-- Evaluation of the rank-$\ell$ degree-drop template polynomial
$P(X) = \sum_{j=1}^{\ell} f_j(X) + g(X)$ on $x \in \mathbb{F}_2^m$. -/
def rankLDegreeDropEval {m ℓ : ℕ} (f : Fin ℓ → Finset (Fin m)) (g : Finset (Fin m))
    (x : Fin m → ZMod 2) : ZMod 2 :=
  (∑ j : Fin ℓ, ∏ i ∈ f j, x i) + ∏ i ∈ g, x i

/-- Definitional formula for `rankLDegreeDropEval`. -/
theorem rankLDegreeDropEval_def {m ℓ : ℕ} (f : Fin ℓ → Finset (Fin m)) (g : Finset (Fin m)) :
    rankLDegreeDropEval f g =
      fun x : Fin m → ZMod 2 ↦ (∑ j : Fin ℓ, ∏ i ∈ f j, x i) + ∏ i ∈ g, x i := by
  rfl

@[simp, grind =]
theorem rankLDegreeDropEval_apply {m ℓ : ℕ} (f : Fin ℓ → Finset (Fin m)) (g : Finset (Fin m))
    (x : Fin m → ZMod 2) :
    rankLDegreeDropEval f g x = (∑ j : Fin ℓ, ∏ i ∈ f j, x i) + ∏ i ∈ g, x i := by
  rfl

/-- Closed-form normalized weight
$\Sigma(P) = 2^{r - 1} \bigl(1 - (1 - 2^{1 - r})^{\ell} (1 - 2^{2 - r})\bigr)$ of a rank-$\ell$
degree-drop polynomial of ambient degree $r$. -/
def rankLDegreeDropNormalizedWeight (ℓ r : ℕ) : ℚ :=
  (2 : ℚ) ^ ((r : ℤ) - 1) *
    (1 - (1 - (2 : ℚ) ^ (1 - (r : ℤ))) ^ ℓ * (1 - (2 : ℚ) ^ (2 - (r : ℤ))))

/-- Definitional formula for `rankLDegreeDropNormalizedWeight`. -/
theorem rankLDegreeDropNormalizedWeight_def (ℓ r : ℕ) :
    rankLDegreeDropNormalizedWeight ℓ r =
      (2 : ℚ) ^ ((r : ℤ) - 1) *
        (1 - (1 - (2 : ℚ) ^ (1 - (r : ℤ))) ^ ℓ * (1 - (2 : ℚ) ^ (2 - (r : ℤ)))) := by
  rfl

/-- For $\ell = 0$, the rank-$\ell$ degree-drop normalized weight equals $2$. -/
@[simp]
theorem rankLDegreeDropNormalizedWeight_zero {r : ℕ} :
    rankLDegreeDropNormalizedWeight 0 r = 2 := by
  rw [rankLDegreeDropNormalizedWeight_def, pow_zero, one_mul, sub_sub_cancel,
    ← zpow_add₀ two_ne_zero]
  have h_exp : ((r : ℤ) - 1) + (2 - (r : ℤ)) = 1 := by ring
  rw [h_exp, zpow_one]

/-- For ambient degree $r = 2$, the rank-$\ell$ degree-drop normalized weight equals $2$ for all
$\ell \ge 0$. -/
@[simp]
theorem rankLDegreeDropNormalizedWeight_deg_two {ℓ : ℕ} :
    rankLDegreeDropNormalizedWeight ℓ 2 = 2 := by
  rw [rankLDegreeDropNormalizedWeight_def]
  norm_num

/-- Lemma 3 (`\label{lem:affine-deg-r}`, unnormalized Hamming weight): if $f_1, \dots, f_\ell$
are pairwise variable-disjoint monomials of degree $r \ge 1$ and $g$ is a monomial of degree
$r - 1$ disjoint from each $f_j$, then
$\mathrm{wt}(P) = 2^{m - 1} \bigl(1 - (1 - 2^{1 - r})^{\ell} (1 - 2^{2 - r})\bigr)$. -/
theorem hammingNorm_rankLDegreeDropEval {m ℓ r : ℕ} (hr : 1 ≤ r)
    (f : Fin ℓ → Finset (Fin m)) (g : Finset (Fin m))
    (hf : ∀ j : Fin ℓ, (f j).card = r) (hg : g.card = r - 1)
    (hdisj_f : Pairwise (fun j j' ↦ Disjoint (f j) (f j')))
    (hdisj_g : ∀ j : Fin ℓ, Disjoint g (f j)) :
    (hammingNorm (rankLDegreeDropEval f g) : ℚ) =
      (2 : ℚ) ^ ((m : ℤ) - 1) *
        (1 - (1 - (2 : ℚ) ^ (1 - (r : ℤ))) ^ ℓ * (1 - (2 : ℚ) ^ (2 - (r : ℤ)))) := by
  let A : (Fin m → ZMod 2) → ZMod 2 := factoredPolyEval ∅ f
  let B : (Fin m → ZMod 2) → ZMod 2 := fun x ↦ ∏ i ∈ g, x i
  have hP : rankLDegreeDropEval f g = fun x ↦ A x + B x := by
    ext x
    simp [rankLDegreeDropEval, A, B, factoredPolyEval_apply]
  have hA_disj : ∀ ⦃x y : Fin m → ZMod 2⦄, (∀ i ∉ g, x i = y i) → A x = A y := by
    intro x y hxy
    simp only [A, factoredPolyEval_apply, prod_empty, one_mul]
    refine sum_congr rfl fun j _ ↦ prod_congr rfl fun i hi ↦ ?_
    exact hxy i (disjoint_right.mp (hdisj_g j) hi)
  have h_add := hammingNorm_add_add_two_mul_hammingNorm_mul A B
  rw [← hP, mul_comm] at h_add
  have h_mul_comm : (fun x ↦ A x * B x) = (fun x ↦ B x * A x) := by
    ext x
    ring
  rw [h_mul_comm, mul_comm (hammingNorm _) 2] at h_add
  have h_nest := two_pow_mul_hammingNorm_monomial_mul g A hA_disj
  have hB : hammingNorm B = 2 ^ (m - (r - 1)) := by
    simpa [B, hg] using hammingNorm_monomial g
  have hg_le : r - 1 ≤ m := by
    rw [← hg]
    simpa using card_le_univ g
  have h_rat := congr_arg (Nat.cast : ℕ → ℚ) h_add
  push_cast at h_rat
  have h_nest_rat := congr_arg (Nat.cast : ℕ → ℚ) h_nest
  push_cast at h_nest_rat
  rw [hg] at h_nest_rat
  have h_mul_rat :
      (hammingNorm (fun x ↦ B x * A x) : ℚ) =
        (2 : ℚ) ^ (1 - (r : ℤ)) * (hammingNorm A : ℚ) := by
    rw [← h_nest_rat, ← zpow_natCast (2 : ℚ) (r - 1), ← mul_assoc, ← zpow_add₀ two_ne_zero]
    have h_exp : (1 - (r : ℤ)) + ((r - 1 : ℕ) : ℤ) = 0 := by omega
    rw [h_exp, zpow_zero, one_mul]
  have hA_rat :
      (hammingNorm A : ℚ) =
        (2 : ℚ) ^ ((m : ℤ) - 1) * (1 - (1 - (2 : ℚ) ^ (1 - (r : ℤ))) ^ ℓ) := by
    rw [hammingNorm_eq_mul_normalizedWeight r A,
      normalizedWeight_factoredPolyEval_empty_of_pairwise_disjoint f hf hdisj_f,
      disjointKSumNormalizedWeight_def, ← mul_assoc, ← zpow_add₀ two_ne_zero]
    have h_exp : ((m : ℤ) - (r : ℤ)) + ((r : ℤ) - 1) = (m : ℤ) - 1 := by ring
    rw [h_exp]
  have hB_rat :
      (hammingNorm B : ℚ) = (2 : ℚ) ^ ((m : ℤ) - 1) * (2 : ℚ) ^ (2 - (r : ℤ)) := by
    rw [hB, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℚ) (m - (r - 1)),
      ← zpow_add₀ two_ne_zero]
    congr 1
    omega
  have h_two_mul :
      (2 : ℚ) * ((2 : ℚ) ^ (1 - (r : ℤ)) * (hammingNorm A : ℚ)) =
        (2 : ℚ) ^ (2 - (r : ℤ)) * (hammingNorm A : ℚ) := by
    rw [← mul_assoc, ← zpow_one_add₀ two_ne_zero]
    have h_exp : (1 : ℤ) + (1 - (r : ℤ)) = 2 - (r : ℤ) := by ring
    rw [h_exp]
  rw [h_mul_rat, h_two_mul, hA_rat, hB_rat] at h_rat
  linarith

/-- Lemma 3 (`\label{lem:affine-deg-r}`, normalized weight): if $f_1, \dots, f_\ell$ are pairwise
variable-disjoint monomials of degree $r \ge 1$ and $g$ is a monomial of degree $r - 1$ disjoint
from each $f_j$, then
$\Sigma(P) = 2^{r - 1} \bigl(1 - (1 - 2^{1 - r})^{\ell} (1 - 2^{2 - r})\bigr)$. -/
theorem normalizedWeight_rankLDegreeDropEval {m ℓ r : ℕ} (hr : 1 ≤ r)
    (f : Fin ℓ → Finset (Fin m)) (g : Finset (Fin m))
    (hf : ∀ j : Fin ℓ, (f j).card = r) (hg : g.card = r - 1)
    (hdisj_f : Pairwise (fun j j' ↦ Disjoint (f j) (f j')))
    (hdisj_g : ∀ j : Fin ℓ, Disjoint g (f j)) :
    normalizedWeight r (rankLDegreeDropEval f g) = rankLDegreeDropNormalizedWeight ℓ r := by
  rw [normalizedWeight_def, hammingNorm_rankLDegreeDropEval hr f g hf hg hdisj_f hdisj_g,
    rankLDegreeDropNormalizedWeight_def, mul_div_right_comm, ← zpow_sub₀ two_ne_zero]
  have h_exp : ((m : ℤ) - 1) - ((m : ℤ) - (r : ℤ)) = (r : ℤ) - 1 := by ring
  rw [h_exp]

/-- Special case $\ell = 0$ of Lemma 3 (normalized weight): a single monomial $g$ of degree
$r - 1$ in ambient degree $r \ge 1$ has normalized weight $\Sigma(P) = 2$. -/
theorem normalizedWeight_rankLDegreeDropEval_zero {m r : ℕ} (hr : 1 ≤ r)
    (f : Fin 0 → Finset (Fin m)) (g : Finset (Fin m)) (hg : g.card = r - 1) :
    normalizedWeight r (rankLDegreeDropEval f g) = 2 := by
  rw [normalizedWeight_rankLDegreeDropEval hr f g (fun j ↦ Fin.elim0 j) hg
    (fun j ↦ Fin.elim0 j) (fun j ↦ Fin.elim0 j), rankLDegreeDropNormalizedWeight_zero]

/-- Special case $\ell = 0$ of Lemma 3 (Hamming weight): for $1 \le r \le m$, a single monomial
$g$ of degree $r - 1$ has Hamming weight $\mathrm{wt}(P) = 2^{m - r + 1} = 2d$. -/
theorem hammingNorm_rankLDegreeDropEval_zero {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m)
    (f : Fin 0 → Finset (Fin m)) (g : Finset (Fin m)) (hg : g.card = r - 1) :
    hammingNorm (rankLDegreeDropEval f g) = 2 ^ (m - r + 1) := by
  apply Nat.cast_injective (R := ℚ)
  rw [hammingNorm_eq_mul_normalizedWeight r (rankLDegreeDropEval f g),
    normalizedWeight_rankLDegreeDropEval_zero hr f g hg, Nat.cast_pow, Nat.cast_ofNat,
    ← zpow_natCast (2 : ℚ) (m - r + 1), ← zpow_add_one₀ two_ne_zero]
  congr 1
  omega

/-- Special case $r = 2$ of Lemma 3 (normalized weight): for any $\ell \ge 0$, the sum of $\ell$
pairwise disjoint quadratic monomials and one disjoint linear monomial has normalized weight
$\Sigma(P) = 2$. -/
theorem normalizedWeight_rankLDegreeDropEval_deg_two {m ℓ : ℕ}
    (f : Fin ℓ → Finset (Fin m)) (g : Finset (Fin m))
    (hf : ∀ j : Fin ℓ, (f j).card = 2) (hg : g.card = 1)
    (hdisj_f : Pairwise (fun j j' ↦ Disjoint (f j) (f j')))
    (hdisj_g : ∀ j : Fin ℓ, Disjoint g (f j)) :
    normalizedWeight 2 (rankLDegreeDropEval f g) = 2 := by
  rw [normalizedWeight_rankLDegreeDropEval (by norm_num) f g hf hg hdisj_f hdisj_g,
    rankLDegreeDropNormalizedWeight_deg_two]

/-- Special case $r = 2$ of Lemma 3 (Hamming weight): for any $\ell \ge 0$, the sum of $\ell$
pairwise disjoint quadratic monomials and one disjoint linear monomial has Hamming weight
$\mathrm{wt}(P) = 2^{m - 1} = 2d$. -/
theorem hammingNorm_rankLDegreeDropEval_deg_two {m ℓ : ℕ}
    (f : Fin ℓ → Finset (Fin m)) (g : Finset (Fin m))
    (hf : ∀ j : Fin ℓ, (f j).card = 2) (hg : g.card = 1)
    (hdisj_f : Pairwise (fun j j' ↦ Disjoint (f j) (f j')))
    (hdisj_g : ∀ j : Fin ℓ, Disjoint g (f j)) :
    hammingNorm (rankLDegreeDropEval f g) = 2 ^ (m - 1) := by
  have hm : 1 ≤ m := by
    rw [← hg]
    simpa using card_le_univ g
  apply Nat.cast_injective (R := ℚ)
  rw [hammingNorm_rankLDegreeDropEval (r := 2) (by norm_num) f g hf hg hdisj_f hdisj_g]
  have h_two : (1 : ℚ) - (2 : ℚ) ^ (2 - ((2 : ℕ) : ℤ)) = 0 := by norm_num
  rw [h_two, mul_zero, sub_zero, mul_one, Nat.cast_pow, Nat.cast_ofNat,
    ← zpow_natCast (2 : ℚ) (m - 1)]
  congr 1
  omega

end RankLDegreeDrop

/-! ### 2. Complementary flip weight (Lemma 4) -/

section ComplementaryFlip

/-- Evaluation of the complementary-flip polynomial
$P(X) = f(X) + (X_j + 1) g(X)$ on $x \in \mathbb{F}_2^m$. -/
def complFlipEval {m : ℕ} (f g : Finset (Fin m)) (j : Fin m)
    (x : Fin m → ZMod 2) : ZMod 2 :=
  (∏ i ∈ f, x i) + (x j + 1) * ∏ i ∈ g, x i

/-- Definitional formula for `complFlipEval`. -/
theorem complFlipEval_def {m : ℕ} (f g : Finset (Fin m)) (j : Fin m) :
    complFlipEval f g j =
      fun x : Fin m → ZMod 2 ↦ (∏ i ∈ f, x i) + (x j + 1) * ∏ i ∈ g, x i := by
  rfl

@[simp, grind =]
theorem complFlipEval_apply {m : ℕ} (f g : Finset (Fin m)) (j : Fin m)
    (x : Fin m → ZMod 2) :
    complFlipEval f g j x = (∏ i ∈ f, x i) + (x j + 1) * ∏ i ∈ g, x i := by
  rfl

/-- Natural-number Hamming weight formula for the complementary-flip polynomial
$P(X) = f(X) + (X_j + 1) g(X)$ when $j \in \mathrm{ind}(f)$ and
$\mathrm{ind}(g) \cap (\mathrm{ind}(f) \cup \{j\}) = \varnothing$:
$\mathrm{wt}(P) = 2^{m - \lvert f\rvert} + 2^{m - (\lvert g\rvert + 1)}$. -/
theorem hammingNorm_complFlipEval_of_mem {m : ℕ} (f g : Finset (Fin m)) (j : Fin m)
    (hj : j ∈ f) (hdisj : Disjoint g (f ∪ {j})) :
    hammingNorm (complFlipEval f g j) = 2 ^ (m - f.card) + 2 ^ (m - (g.card + 1)) := by
  let A : (Fin m → ZMod 2) → ZMod 2 := fun x ↦ ∏ i ∈ f, x i
  let B : (Fin m → ZMod 2) → ZMod 2 := fun x ↦ (x j + 1) * ∏ i ∈ g, x i
  have hjg : j ∉ g := fun hjg ↦
    disjoint_left.mp hdisj hjg (mem_union_right f (mem_singleton_self j))
  have h_add := hammingNorm_add_add_two_mul_hammingNorm_mul A B
  have h_mul_zero : (fun x ↦ A x * B x) = 0 := by
    ext x
    simp only [A, B, Pi.zero_apply]
    by_cases hA : ∏ i ∈ f, x i = 1
    · have hxj : x j = 1 := (zmod_two_prod_eq_one_iff' f x).mp hA j hj
      have hxj1 : x j + 1 = 0 := by
        rw [hxj]
        decide
      simp [hxj1]
    · have hA0 : ∏ i ∈ f, x i = 0 := by
        by_contra hne
        exact hA ((zmod_two_ne_zero_iff_eq_one' _).mp hne)
      simp [hA0]
  have h_wt_zero : hammingNorm (fun x ↦ A x * B x) = 0 := by
    rw [h_mul_zero, hammingNorm_zero]
  rw [h_wt_zero, mul_zero, add_zero, hammingNorm_monomial f,
    hammingNorm_flipped_monomial g j hjg] at h_add
  exact h_add

/-- Repaired Lemma 4 (`\label{lem:compl-flip}`, Equation (11) `\label{eq:compl-flip-weight}`):
for monomials $f, g$ with $\deg(f) = r$, $\deg(g) = s$, $j \in \mathrm{ind}(f)$, and
$\mathrm{ind}(g) \cap (\mathrm{ind}(f) \cup \{j\}) = \varnothing$,
$\mathrm{wt}(P) = 2^{m - r} \bigl(1 + 2^{r - s - 1}\bigr)$. -/
theorem hammingNorm_complFlipEval_rat_of_mem {m r s : ℕ} (f g : Finset (Fin m)) (j : Fin m)
    (hf : f.card = r) (hg : g.card = s) (hj : j ∈ f) (hdisj : Disjoint g (f ∪ {j})) :
    (hammingNorm (complFlipEval f g j) : ℚ) =
      (2 : ℚ) ^ ((m : ℤ) - (r : ℤ)) * (1 + (2 : ℚ) ^ ((r : ℤ) - (s : ℤ) - 1)) := by
  have hjg : j ∉ g := fun hjg ↦
    disjoint_left.mp hdisj hjg (mem_union_right f (mem_singleton_self j))
  have hr_le : r ≤ m := by
    rw [← hf]
    simpa using card_le_univ f
  have hs_le : s + 1 ≤ m := by
    have hcard : (insert j g).card = s + 1 := by
      rw [card_insert_of_notMem hjg, hg]
    rw [← hcard]
    simpa using card_le_univ (insert j g)
  rw [hammingNorm_complFlipEval_of_mem f g j hj hdisj, hf, hg]
  push_cast
  rw [← zpow_natCast (2 : ℚ) (m - r), ← zpow_natCast (2 : ℚ) (m - (s + 1)), mul_add, mul_one,
    ← zpow_add₀ two_ne_zero]
  congr 1
  · congr 1
    omega
  · congr 1
    omega

/-- Repaired Lemma 4 (`\label{lem:compl-flip}`, normalized weight): for $\deg(f) = r$,
$\deg(g) = s$, $j \in \mathrm{ind}(f)$, and
$\mathrm{ind}(g) \cap (\mathrm{ind}(f) \cup \{j\}) = \varnothing$,
$\Sigma(P) = 1 + 2^{r - s - 1}$. -/
theorem normalizedWeight_complFlipEval_of_mem {m r s : ℕ} (f g : Finset (Fin m)) (j : Fin m)
    (hf : f.card = r) (hg : g.card = s) (hj : j ∈ f) (hdisj : Disjoint g (f ∪ {j})) :
    normalizedWeight r (complFlipEval f g j) = 1 + (2 : ℚ) ^ ((r : ℤ) - (s : ℤ) - 1) := by
  rw [normalizedWeight_def, hammingNorm_complFlipEval_rat_of_mem f g j hf hg hj hdisj,
    mul_div_cancel_left₀ _ (zpow_ne_zero _ two_ne_zero)]

/-- Special case $s = r$ of Lemma 4: when $\deg(f) = \deg(g) = r$ and $j \in \mathrm{ind}(f)$,
the normalized weight is $\Sigma(P) = 3 / 2$. -/
theorem normalizedWeight_complFlipEval_same_deg {m r : ℕ} (f g : Finset (Fin m)) (j : Fin m)
    (hf : f.card = r) (hg : g.card = r) (hj : j ∈ f) (hdisj : Disjoint g (f ∪ {j})) :
    normalizedWeight r (complFlipEval f g j) = 3 / 2 := by
  rw [normalizedWeight_complFlipEval_of_mem f g j hf hg hj hdisj, sub_self, zero_sub]
  norm_num

/-- Special case $s = r - 1$ of Lemma 4 (normalized weight): when $\deg(f) = r$,
$\deg(g) = r - 1$, and $j \in \mathrm{ind}(f)$, the normalized weight is $\Sigma(P) = 2$. -/
theorem normalizedWeight_complFlipEval_deg_sub_one {m r : ℕ} (f g : Finset (Fin m)) (j : Fin m)
    (hf : f.card = r) (hg : g.card = r - 1) (hj : j ∈ f) (hdisj : Disjoint g (f ∪ {j})) :
    normalizedWeight r (complFlipEval f g j) = 2 := by
  have hr : 1 ≤ r := by
    rw [← hf]
    exact Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨j, hj⟩)
  rw [normalizedWeight_complFlipEval_of_mem f g j hf hg hj hdisj]
  have h_exp : (r : ℤ) - ((r - 1 : ℕ) : ℤ) - 1 = 0 := by omega
  rw [h_exp, zpow_zero]
  norm_num

/-- Special case $s = r - 1$ of Lemma 4 (Hamming weight): when $\deg(f) = r$,
$\deg(g) = r - 1$, and $j \in \mathrm{ind}(f)$, the Hamming weight is
$\mathrm{wt}(P) = 2^{m - r + 1} = 2d$. -/
theorem hammingNorm_complFlipEval_deg_sub_one {m r : ℕ} (f g : Finset (Fin m)) (j : Fin m)
    (hf : f.card = r) (hg : g.card = r - 1) (hj : j ∈ f) (hdisj : Disjoint g (f ∪ {j})) :
    hammingNorm (complFlipEval f g j) = 2 ^ (m - r + 1) := by
  have hr : 1 ≤ r := by
    rw [← hf]
    exact Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨j, hj⟩)
  rw [hammingNorm_complFlipEval_of_mem f g j hj hdisj, hf, hg, Nat.sub_add_cancel hr,
    ← two_mul, ← pow_succ']

/-- Exact Hamming weight relation for the complementary-flip polynomial
$P(X) = f(X) + (X_j + 1) g(X)$ when $j \notin \mathrm{ind}(f)$ and
$\mathrm{ind}(g) \cap (\mathrm{ind}(f) \cup \{j\}) = \varnothing$:
because the supports of $f$ and $(X_j + 1) g$ overlap on a subcube of size
$2^{m - (\lvert f\rvert + \lvert g\rvert + 1)}$, inclusion-exclusion subtracts
$2 \cdot 2^{m - (\lvert f\rvert + \lvert g\rvert + 1)} =
2^{m - (\lvert f\rvert + \lvert g\rvert)}$. -/
theorem hammingNorm_complFlipEval_of_notMem {m : ℕ} (f g : Finset (Fin m)) (j : Fin m)
    (hj : j ∉ f) (hdisj : Disjoint g (f ∪ {j})) :
    hammingNorm (complFlipEval f g j) + 2 ^ (m - (f.card + g.card)) =
      2 ^ (m - f.card) + 2 ^ (m - (g.card + 1)) := by
  let A : (Fin m → ZMod 2) → ZMod 2 := fun x ↦ ∏ i ∈ f, x i
  let B : (Fin m → ZMod 2) → ZMod 2 := fun x ↦ (x j + 1) * ∏ i ∈ g, x i
  have hjg : j ∉ g := fun hjg ↦
    disjoint_left.mp hdisj hjg (mem_union_right f (mem_singleton_self j))
  have hdisj_fg : Disjoint f g :=
    (disjoint_union_right.mp hdisj).1.symm
  have hj_fg : j ∉ f ∪ g := by
    simp [hj, hjg]
  have h_add := hammingNorm_add_add_two_mul_hammingNorm_mul A B
  have h_mul : (fun x ↦ A x * B x) = fun x ↦ (x j + 1) * ∏ i ∈ f ∪ g, x i := by
    ext x
    simp only [A, B, prod_union hdisj_fg]
    ring
  have h_card_le : f.card + g.card + 1 ≤ m := by
    have hcard : (insert j (f ∪ g)).card = f.card + g.card + 1 := by
      rw [card_insert_of_notMem hj_fg, card_union_of_disjoint hdisj_fg]
    rw [← hcard]
    simpa using card_le_univ (insert j (f ∪ g))
  rw [h_mul, hammingNorm_flipped_monomial (f ∪ g) j hj_fg,
    card_union_of_disjoint hdisj_fg, hammingNorm_monomial f,
    hammingNorm_flipped_monomial g j hjg, ← pow_succ'] at h_add
  have h_exp : m - (f.card + g.card + 1) + 1 = m - (f.card + g.card) := by omega
  rw [h_exp] at h_add
  exact h_add

/-- Concrete counterexample showing that when $j \notin \mathrm{ind}(f)$, Equation (11) in Lemma 4
does not hold: for $m = 4$, $f = X_0 X_1$ ($r = 2$), $g = X_2$ ($s = 1$), and
$j = 3 \notin \mathrm{ind}(f)$, we have
$\mathrm{ind}(g) \cap (\mathrm{ind}(f) \cup \{j\}) = \varnothing$ and
$\mathrm{wt}(P) = 6 \neq 8 = 2^{4 - 2}(1 + 2^{2 - 1 - 1})$. -/
theorem complFlipEval_notMem_counterexample :
    let f : Finset (Fin 4) := {0, 1}
    let g : Finset (Fin 4) := {2}
    let j : Fin 4 := 3
    f.card = 2 ∧ g.card = 1 ∧ Disjoint g (f ∪ {j}) ∧ j ∉ f ∧
      hammingNorm (complFlipEval f g j) = 6 ∧
      (hammingNorm (complFlipEval f g j) : ℚ) ≠
        (2 : ℚ) ^ ((4 : ℤ) - 2) * (1 + (2 : ℚ) ^ ((2 : ℤ) - 1 - 1)) := by
  intro f g j
  have hf : f.card = 2 := by decide
  have hg : g.card = 1 := by decide
  have hdisj : Disjoint g (f ∪ {j}) := by decide
  have hj : j ∉ f := by decide
  have hwt : hammingNorm (complFlipEval f g j) = 6 := by
    have h := hammingNorm_complFlipEval_of_notMem f g j hj hdisj
    rw [hf, hg] at h
    omega
  refine ⟨hf, hg, hdisj, hj, hwt, ?_⟩
  rw [hwt]
  norm_num

end ComplementaryFlip

/-! ### 3. Shared $3$-term cubic kernels $P_B$ and $P_C$ (Lemma 5) -/

section SharedThreeTermKernels

/-- The shared $3$-term cubic kernel family
$Q_B = X_{v_0} X_{v_1} X_{v_2} + X_{v_1} X_{v_3} X_{v_4} + X_{v_2} X_{v_3} X_{v_5}$ on $6$
distinct variables $v : \mathrm{Fin}\, 6 \hookrightarrow \mathrm{Fin}\, m$. -/
def sharedThreeTermKernelB {m : ℕ} (v : Fin 6 ↪ Fin m) : Fin 3 → Finset (Fin m) :=
  ![{v 0, v 1, v 2}, {v 1, v 3, v 4}, {v 2, v 3, v 5}]

/-- Definitional formula for `sharedThreeTermKernelB`. -/
theorem sharedThreeTermKernelB_def {m : ℕ} (v : Fin 6 ↪ Fin m) :
    sharedThreeTermKernelB v = ![{v 0, v 1, v 2}, {v 1, v 3, v 4}, {v 2, v 3, v 5}] := by
  rfl

/-- The shared $3$-term cubic kernel family
$Q_C = X_{v_0} X_{v_1} X_{v_2} + X_{v_2} X_{v_3} X_{v_4} + X_{v_3} X_{v_5} X_{v_6}$ on $7$
distinct variables $v : \mathrm{Fin}\, 7 \hookrightarrow \mathrm{Fin}\, m$. -/
def sharedThreeTermKernelC {m : ℕ} (v : Fin 7 ↪ Fin m) : Fin 3 → Finset (Fin m) :=
  ![{v 0, v 1, v 2}, {v 2, v 3, v 4}, {v 3, v 5, v 6}]

/-- Definitional formula for `sharedThreeTermKernelC`. -/
theorem sharedThreeTermKernelC_def {m : ℕ} (v : Fin 7 ↪ Fin m) :
    sharedThreeTermKernelC v = ![{v 0, v 1, v 2}, {v 2, v 3, v 4}, {v 3, v 5, v 6}] := by
  rfl

private def canonicalKernelB : Fin 3 → Finset (Fin 6) :=
  ![{0, 1, 2}, {1, 3, 4}, {2, 3, 5}]

private def canonicalKernelC : Fin 3 → Finset (Fin 7) :=
  ![{0, 1, 2}, {2, 3, 4}, {3, 5, 6}]

private lemma unionDeg_map_embedding {n m q : ℕ} (f₀ : Fin q → Finset (Fin n))
    (v : Fin n ↪ Fin m) (S : Finset (Fin q)) :
    unionDeg (fun i ↦ (f₀ i).map v) S = unionDeg f₀ S := by
  simp only [unionDeg_def]
  have h_map : S.biUnion (fun i ↦ (f₀ i).map v) = (S.biUnion f₀).map v := by
    ext x
    simp only [mem_biUnion, mem_map]
    constructor
    · rintro ⟨i, hiS, y, hy, rfl⟩
      exact ⟨y, ⟨i, hiS, hy⟩, rfl⟩
    · rintro ⟨y, ⟨i, hiS, hy⟩, rfl⟩
      exact ⟨i, hiS, y, hy, rfl⟩
  rw [h_map, card_map]

private lemma sigmaKernel_map_embedding {n m q : ℕ} (aMax : ℕ) (f₀ : Fin q → Finset (Fin n))
    (v : Fin n ↪ Fin m) :
    sigmaKernel aMax (fun i ↦ (f₀ i).map v) = sigmaKernel aMax f₀ := by
  simp only [sigmaKernel_def, unionDeg_map_embedding]

private lemma sigmaKernel_three_eq_two_of_scaled_sum {n q : ℕ} (hn : n ≤ 7)
    (f₀ : Fin q → Finset (Fin n))
    (hsum :
      ∑ S ∈ (Finset.univ : Finset (Fin q)).powerset.erase ∅,
          (-2 : ℤ) ^ (S.card - 1) * (2 : ℤ) ^ (7 - (S.biUnion f₀).card) = 32) :
    sigmaKernel 3 f₀ = 2 := by
  rw [sigmaKernel_def]
  have h_rat := congr_arg (Int.cast : ℤ → ℚ) hsum
  push_cast at h_rat
  have h_eq :
      ∑ S ∈ (Finset.univ : Finset (Fin q)).powerset.erase ∅,
          (-2 : ℚ) ^ (S.card - 1) * (2 : ℚ) ^ (((3 : ℕ) : ℤ) - (unionDeg f₀ S : ℤ)) =
        (∑ S ∈ (Finset.univ : Finset (Fin q)).powerset.erase ∅,
            (-2 : ℚ) ^ (S.card - 1) * (2 : ℚ) ^ (7 - (S.biUnion f₀).card)) * (1 / 16) := by
    rw [sum_mul]
    refine sum_congr rfl fun S _ ↦ ?_
    have hu_le : unionDeg f₀ S ≤ 7 := (unionDeg_le_card f₀ S).trans hn
    rw [unionDeg_def] at hu_le ⊢
    have h16 : (1 / 16 : ℚ) = (2 : ℚ) ^ (-4 : ℤ) := by norm_num
    rw [mul_assoc, h16, ← zpow_natCast (2 : ℚ) (7 - (S.biUnion f₀).card),
      ← zpow_add₀ two_ne_zero]
    congr 2
    omega
  rw [h_eq, h_rat]
  norm_num

private lemma sharedThreeTermKernelB_eq_map {m : ℕ} (v : Fin 6 ↪ Fin m) :
    sharedThreeTermKernelB v = fun i ↦ (canonicalKernelB i).map v := by
  ext i x
  fin_cases i <;> simp [sharedThreeTermKernelB, canonicalKernelB]

private lemma sharedThreeTermKernelC_eq_map {m : ℕ} (v : Fin 7 ↪ Fin m) :
    sharedThreeTermKernelC v = fun i ↦ (canonicalKernelC i).map v := by
  ext i x
  fin_cases i <;> simp [sharedThreeTermKernelC, canonicalKernelC]

/-- The inclusion-exclusion normalized weight of the shared $3$-term cubic kernel $Q_B$ is
$\Sigma(Q_B) = 2$. -/
@[simp]
theorem sigmaKernel_sharedThreeTermKernelB {m : ℕ} (v : Fin 6 ↪ Fin m) :
    sigmaKernel 3 (sharedThreeTermKernelB v) = 2 := by
  rw [sharedThreeTermKernelB_eq_map, sigmaKernel_map_embedding]
  exact sigmaKernel_three_eq_two_of_scaled_sum (by norm_num) canonicalKernelB (by decide)

/-- The inclusion-exclusion normalized weight of the shared $3$-term cubic kernel $Q_C$ is
$\Sigma(Q_C) = 2$. -/
@[simp]
theorem sigmaKernel_sharedThreeTermKernelC {m : ℕ} (v : Fin 7 ↪ Fin m) :
    sigmaKernel 3 (sharedThreeTermKernelC v) = 2 := by
  rw [sharedThreeTermKernelC_eq_map, sigmaKernel_map_embedding]
  exact sigmaKernel_three_eq_two_of_scaled_sum (by norm_num) canonicalKernelC (by decide)

private lemma disjoint_sharedThreeTermKernelB {m : ℕ} {h : Finset (Fin m)} (v : Fin 6 ↪ Fin m)
    (hdisj : ∀ i : Fin 6, v i ∉ h) :
    ∀ j : Fin 3, Disjoint h (sharedThreeTermKernelB v j) := by
  intro j
  rw [sharedThreeTermKernelB_eq_map, disjoint_right]
  intro x hx
  rcases mem_map.mp hx with ⟨i, _, rfl⟩
  exact hdisj i

private lemma disjoint_sharedThreeTermKernelC {m : ℕ} {h : Finset (Fin m)} (v : Fin 7 ↪ Fin m)
    (hdisj : ∀ i : Fin 7, v i ∉ h) :
    ∀ j : Fin 3, Disjoint h (sharedThreeTermKernelC v j) := by
  intro j
  rw [sharedThreeTermKernelC_eq_map, disjoint_right]
  intro x hx
  rcases mem_map.mp hx with ⟨i, _, rfl⟩
  exact hdisj i

/-- Lemma 5 (`\label{lem:shared-3term-weight}`, normalized weight of $P_B$): for any head
monomial $h$ of degree $\deg(h) = r - 3$ disjoint from $\{v_0, \dots, v_5\}$,
$\Sigma(P_B) = 2$. -/
theorem normalizedWeight_sharedThreeTermB {m r : ℕ} (h : Finset (Fin m)) (v : Fin 6 ↪ Fin m)
    (hdeg : h.card + 3 = r) (hdisj : ∀ i : Fin 6, v i ∉ h) :
    normalizedWeight r (factoredPolyEval h (sharedThreeTermKernelB v)) = 2 := by
  rw [normalizedWeight_factoredPolyEval h (sharedThreeTermKernelB v)
    (disjoint_sharedThreeTermKernelB v hdisj) hdeg, sigmaKernel_sharedThreeTermKernelB]

/-- Lemma 5 (`\label{lem:shared-3term-weight}`, Hamming weight of $P_B$): for any head monomial
$h$ of degree $\deg(h) = r - 3$ disjoint from $\{v_0, \dots, v_5\}$,
$\mathrm{wt}(P_B) = 2^{m - r + 1} = 2d$. -/
theorem hammingNorm_sharedThreeTermB {m r : ℕ} (h : Finset (Fin m)) (v : Fin 6 ↪ Fin m)
    (hdeg : h.card + 3 = r) (hdisj : ∀ i : Fin 6, v i ∉ h) :
    hammingNorm (factoredPolyEval h (sharedThreeTermKernelB v)) = 2 ^ (m - r + 1) := by
  have hdisj_map : Disjoint h (Finset.univ.map v) := by
    rw [disjoint_right]
    intro x hx
    rcases mem_map.mp hx with ⟨i, _, rfl⟩
    exact hdisj i
  have hrm : r ≤ m := by
    have hcard : (h ∪ Finset.univ.map v).card ≤ m := by
      simpa using card_le_univ (h ∪ Finset.univ.map v)
    rw [card_union_of_disjoint hdisj_map, card_map, card_univ, Fintype.card_fin] at hcard
    omega
  apply Nat.cast_injective (R := ℚ)
  rw [hammingNorm_eq_mul_normalizedWeight r (factoredPolyEval h (sharedThreeTermKernelB v)),
    normalizedWeight_sharedThreeTermB h v hdeg hdisj, Nat.cast_pow, Nat.cast_ofNat,
    ← zpow_natCast (2 : ℚ) (m - r + 1), ← zpow_add_one₀ two_ne_zero]
  congr 1
  omega

/-- Lemma 5 (`\label{lem:shared-3term-weight}`, normalized weight of $P_C$): for any head
monomial $h$ of degree $\deg(h) = r - 3$ disjoint from $\{v_0, \dots, v_6\}$,
$\Sigma(P_C) = 2$. -/
theorem normalizedWeight_sharedThreeTermC {m r : ℕ} (h : Finset (Fin m)) (v : Fin 7 ↪ Fin m)
    (hdeg : h.card + 3 = r) (hdisj : ∀ i : Fin 7, v i ∉ h) :
    normalizedWeight r (factoredPolyEval h (sharedThreeTermKernelC v)) = 2 := by
  rw [normalizedWeight_factoredPolyEval h (sharedThreeTermKernelC v)
    (disjoint_sharedThreeTermKernelC v hdisj) hdeg, sigmaKernel_sharedThreeTermKernelC]

/-- Lemma 5 (`\label{lem:shared-3term-weight}`, Hamming weight of $P_C$): for any head monomial
$h$ of degree $\deg(h) = r - 3$ disjoint from $\{v_0, \dots, v_6\}$,
$\mathrm{wt}(P_C) = 2^{m - r + 1} = 2d$. -/
theorem hammingNorm_sharedThreeTermC {m r : ℕ} (h : Finset (Fin m)) (v : Fin 7 ↪ Fin m)
    (hdeg : h.card + 3 = r) (hdisj : ∀ i : Fin 7, v i ∉ h) :
    hammingNorm (factoredPolyEval h (sharedThreeTermKernelC v)) = 2 ^ (m - r + 1) := by
  have hdisj_map : Disjoint h (Finset.univ.map v) := by
    rw [disjoint_right]
    intro x hx
    rcases mem_map.mp hx with ⟨i, _, rfl⟩
    exact hdisj i
  have hrm : r ≤ m := by
    have hcard : (h ∪ Finset.univ.map v).card ≤ m := by
      simpa using card_le_univ (h ∪ Finset.univ.map v)
    rw [card_union_of_disjoint hdisj_map, card_map, card_univ, Fintype.card_fin] at hcard
    omega
  apply Nat.cast_injective (R := ℚ)
  rw [hammingNorm_eq_mul_normalizedWeight r (factoredPolyEval h (sharedThreeTermKernelC v)),
    normalizedWeight_sharedThreeTermC h v hdeg hdisj, Nat.cast_pow, Nat.cast_ofNat,
    ← zpow_natCast (2 : ℚ) (m - r + 1), ← zpow_add_one₀ two_ne_zero]
  congr 1
  omega

end SharedThreeTermKernels

/-! ### 4. Nesting (weight scaling, Lemma 6) and nesting of $2d$ kernels (Corollary 1) -/

section Nesting

/-- Evaluation of the nested Boolean polynomial $P(X) = \bigl(\prod_{j \in h} X_j\bigr) Q(X)$ on
$x \in \mathbb{F}_2^m$. -/
def nestedPolyEval {m : ℕ} (h : Finset (Fin m)) (Q : (Fin m → ZMod 2) → ZMod 2)
    (x : Fin m → ZMod 2) : ZMod 2 :=
  (∏ j ∈ h, x j) * Q x

/-- Definitional formula for `nestedPolyEval`. -/
theorem nestedPolyEval_def {m : ℕ} (h : Finset (Fin m)) (Q : (Fin m → ZMod 2) → ZMod 2) :
    nestedPolyEval h Q = fun x : Fin m → ZMod 2 ↦ (∏ j ∈ h, x j) * Q x := by
  rfl

@[simp, grind =]
theorem nestedPolyEval_apply {m : ℕ} (h : Finset (Fin m)) (Q : (Fin m → ZMod 2) → ZMod 2)
    (x : Fin m → ZMod 2) :
    nestedPolyEval h Q x = (∏ j ∈ h, x j) * Q x := by
  rfl

/-- Every factored polynomial `factoredPolyEval h f` is the nesting of its unfactored kernel
`factoredPolyEval ∅ f` by the head monomial `h`. -/
theorem factoredPolyEval_eq_nestedPolyEval {m q : ℕ} (h : Finset (Fin m))
    (f : Fin q → Finset (Fin m)) :
    factoredPolyEval h f = nestedPolyEval h (factoredPolyEval ∅ f) := by
  ext x
  simp [factoredPolyEval_apply, nestedPolyEval]

/-- Predicate expressing that a Boolean function $Q : (\mathrm{Fin}\, m \to \mathbb{F}_2) \to
\mathbb{F}_2$ does not depend on the variables in the monomial index set $h$. -/
def IsDisjointFromMonomial {m : ℕ} (h : Finset (Fin m))
    (Q : (Fin m → ZMod 2) → ZMod 2) : Prop :=
  ∀ ⦃x y : Fin m → ZMod 2⦄, (∀ j ∉ h, x j = y j) → Q x = Q y

/-- Definitional formula for `IsDisjointFromMonomial`. -/
theorem isDisjointFromMonomial_def {m : ℕ} (h : Finset (Fin m))
    (Q : (Fin m → ZMod 2) → ZMod 2) :
    IsDisjointFromMonomial h Q ↔
      ∀ ⦃x y : Fin m → ZMod 2⦄, (∀ j ∉ h, x j = y j) → Q x = Q y := by
  rfl

/-- An unfactored sum of monomials `factoredPolyEval ∅ f` is variable-disjoint from `h` whenever
`h` is disjoint from each monomial `f i`. -/
theorem isDisjointFromMonomial_factoredPolyEval_empty {m q : ℕ} (h : Finset (Fin m))
    (f : Fin q → Finset (Fin m)) (hdisj : ∀ i : Fin q, Disjoint h (f i)) :
    IsDisjointFromMonomial h (factoredPolyEval ∅ f) := by
  intro x y hxy
  simp only [factoredPolyEval_apply, prod_empty, one_mul]
  refine sum_congr rfl fun i _ ↦ prod_congr rfl fun j hj ↦ ?_
  exact hxy j (disjoint_right.mp (hdisj i) hj)

/-- A rank-$\ell$ degree-drop kernel `rankLDegreeDropEval f g` is variable-disjoint from `h`
whenever `h` is disjoint from every `f j` and from `g`. -/
theorem isDisjointFromMonomial_rankLDegreeDropEval {m ℓ : ℕ} (h : Finset (Fin m))
    (f : Fin ℓ → Finset (Fin m)) (g : Finset (Fin m))
    (hdisj_f : ∀ j : Fin ℓ, Disjoint h (f j)) (hdisj_g : Disjoint h g) :
    IsDisjointFromMonomial h (rankLDegreeDropEval f g) := by
  intro x y hxy
  simp only [rankLDegreeDropEval_apply]
  congr 1
  · refine sum_congr rfl fun j _ ↦ prod_congr rfl fun i hi ↦ ?_
    exact hxy i (disjoint_right.mp (hdisj_f j) hi)
  · refine prod_congr rfl fun i hi ↦ ?_
    exact hxy i (disjoint_right.mp hdisj_g hi)

/-- A complementary-flip kernel `complFlipEval f g j` is variable-disjoint from `h` whenever `h`
is disjoint from `f` and `g` and $j \notin h$. -/
theorem isDisjointFromMonomial_complFlipEval {m : ℕ} (h f g : Finset (Fin m)) (j : Fin m)
    (hdisj_f : Disjoint h f) (hdisj_g : Disjoint h g) (hj : j ∉ h) :
    IsDisjointFromMonomial h (complFlipEval f g j) := by
  intro x y hxy
  simp only [complFlipEval_apply]
  congr 1
  · refine prod_congr rfl fun i hi ↦ ?_
    exact hxy i (disjoint_right.mp hdisj_f hi)
  · congr 1
    · rw [hxy j hj]
    · refine prod_congr rfl fun i hi ↦ ?_
      exact hxy i (disjoint_right.mp hdisj_g hi)

/-- Lemma 6 (`\label{lem:nesting}`, unnormalized weight scaling): if $Q$ is variable-disjoint from
the monomial $h$, then $2^{\lvert h\rvert} \mathrm{wt}(h \cdot Q) = \mathrm{wt}(Q)$. -/
theorem two_pow_mul_hammingNorm_nestedPolyEval {m : ℕ} {h : Finset (Fin m)}
    {Q : (Fin m → ZMod 2) → ZMod 2} (hQ : IsDisjointFromMonomial h Q) :
    2 ^ h.card * hammingNorm (nestedPolyEval h Q) = hammingNorm Q :=
  two_pow_mul_hammingNorm_monomial_mul h Q hQ

/-- Lemma 6 (`\label{lem:nesting}`, Equation (12) `\label{eq:nesting}`): if $h$ has degree $s$ and
is variable-disjoint from $Q$, then the normalized weight of $P = h \cdot Q$ in ambient degree $r$
is related to the normalized weight of $Q$ in ambient degree $t$ by
$\Sigma(P) = 2^{r - (s + t)} \Sigma(Q)$. -/
theorem normalizedWeight_nestedPolyEval {m : ℕ} (r s t : ℕ) {h : Finset (Fin m)}
    {Q : (Fin m → ZMod 2) → ZMod 2} (hs : h.card = s) (hQ : IsDisjointFromMonomial h Q) :
    normalizedWeight r (nestedPolyEval h Q) =
      (2 : ℚ) ^ ((r : ℤ) - ((s : ℤ) + (t : ℤ))) * normalizedWeight t Q := by
  have h_wt := congr_arg (Nat.cast : ℕ → ℚ) (two_pow_mul_hammingNorm_nestedPolyEval hQ)
  push_cast at h_wt
  rw [hs] at h_wt
  rw [normalizedWeight_def, normalizedWeight_def, ← h_wt,
    ← zpow_natCast (2 : ℚ) s]
  have h_pow :
      (2 : ℚ) ^ ((r : ℤ) - ((s : ℤ) + (t : ℤ))) *
          ((2 : ℚ) ^ (s : ℤ) * (hammingNorm (nestedPolyEval h Q) : ℚ) /
            (2 : ℚ) ^ ((m : ℤ) - (t : ℤ))) =
        ((2 : ℚ) ^ ((r : ℤ) - ((s : ℤ) + (t : ℤ))) * (2 : ℚ) ^ (s : ℤ) /
            (2 : ℚ) ^ ((m : ℤ) - (t : ℤ))) *
          (hammingNorm (nestedPolyEval h Q) : ℚ) := by
    ring
  rw [h_pow, ← zpow_add₀ two_ne_zero, ← zpow_sub₀ two_ne_zero, div_eq_inv_mul,
    ← zpow_neg]
  congr 2
  ring

/-- Special case $r = s + t$ of Lemma 6: when the ambient degree matches
$s + t$, nesting preserves the normalized weight: $\Sigma(h \cdot Q) = \Sigma(Q)$. -/
theorem normalizedWeight_nestedPolyEval_add {m : ℕ} (s t : ℕ) {h : Finset (Fin m)}
    {Q : (Fin m → ZMod 2) → ZMod 2} (hs : h.card = s) (hQ : IsDisjointFromMonomial h Q) :
    normalizedWeight (s + t) (nestedPolyEval h Q) = normalizedWeight t Q := by
  rw [normalizedWeight_nestedPolyEval (s + t) s t hs hQ]
  push_cast
  rw [sub_self, zpow_zero, one_mul]

/-- Corollary 1 (`\label{cor:nested-2d}`, normalized weight): if $Q$ is a $2d$ kernel of degree
$t$ ($\Sigma(Q) = 2$) and $h$ is a variable-disjoint monomial of degree $s$ with $r = s + t$, then
$P = h \cdot Q$ has normalized weight $\Sigma(P) = 2$. -/
theorem normalizedWeight_nestedPolyEval_eq_two {m r s t : ℕ} {h : Finset (Fin m)}
    {Q : (Fin m → ZMod 2) → ZMod 2} (hs : h.card = s) (hr : r = s + t)
    (hQ : IsDisjointFromMonomial h Q) (hSigma : normalizedWeight t Q = 2) :
    normalizedWeight r (nestedPolyEval h Q) = 2 := by
  subst hr
  rw [normalizedWeight_nestedPolyEval_add s t hs hQ, hSigma]

/-- Corollary 1 (`\label{cor:nested-2d}`, rational Hamming weight): if $Q$ is a $2d$ kernel of
degree $t$ ($\Sigma(Q) = 2$) and $h$ is a variable-disjoint monomial of degree $s$ with
$r = s + t$, then $\mathrm{wt}(h \cdot Q) = 2^{m - r + 1}$. -/
theorem hammingNorm_nestedPolyEval_rat_of_normalizedWeight_eq_two {m r s t : ℕ}
    {h : Finset (Fin m)} {Q : (Fin m → ZMod 2) → ZMod 2} (hs : h.card = s)
    (hr : r = s + t) (hQ : IsDisjointFromMonomial h Q)
    (hSigma : normalizedWeight t Q = 2) :
    (hammingNorm (nestedPolyEval h Q) : ℚ) = (2 : ℚ) ^ ((m : ℤ) - (r : ℤ) + 1) := by
  rw [hammingNorm_eq_mul_normalizedWeight r (nestedPolyEval h Q),
    normalizedWeight_nestedPolyEval_eq_two hs hr hQ hSigma, ← zpow_add_one₀ two_ne_zero]

/-- Corollary 1 (`\label{cor:nested-2d}`, natural-number Hamming weight): for $r \le m$, if
$Q$ is a $2d$ kernel of degree $t$ ($\Sigma(Q) = 2$) and $h$ is a variable-disjoint monomial of
degree $s$ with $r = s + t$, then $\mathrm{wt}(h \cdot Q) = 2^{m - r + 1} = 2d$. -/
theorem hammingNorm_nestedPolyEval_of_normalizedWeight_eq_two {m r s t : ℕ}
    (hrm : r ≤ m) {h : Finset (Fin m)}
    {Q : (Fin m → ZMod 2) → ZMod 2} (hs : h.card = s) (hr : r = s + t)
    (hQ : IsDisjointFromMonomial h Q) (hSigma : normalizedWeight t Q = 2) :
    hammingNorm (nestedPolyEval h Q) = 2 ^ (m - r + 1) := by
  apply Nat.cast_injective (R := ℚ)
  rw [hammingNorm_nestedPolyEval_rat_of_normalizedWeight_eq_two hs hr hQ hSigma,
    Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℚ) (m - r + 1)]
  congr 1
  omega

/-- Corollary 1, Case (1a) (normalized weight): nesting a rank-$0$ degree-drop kernel $g$ of
degree $t - 1$ ($t \ge 1$) with a disjoint head monomial $h$ of degree $s$ gives normalized weight
$\Sigma(P) = 2$ in ambient degree $r = s + t$. -/
theorem normalizedWeight_nested_rankLDegreeDropEval_zero {m r s t : ℕ} (ht : 1 ≤ t)
    (h : Finset (Fin m)) (f : Fin 0 → Finset (Fin m)) (g : Finset (Fin m))
    (hs : h.card = s) (hg : g.card = t - 1) (hr : r = s + t) (hdisj_g : Disjoint h g) :
    normalizedWeight r (nestedPolyEval h (rankLDegreeDropEval f g)) = 2 := by
  refine normalizedWeight_nestedPolyEval_eq_two hs hr
    (isDisjointFromMonomial_rankLDegreeDropEval h f g (fun j ↦ Fin.elim0 j) hdisj_g)
    (normalizedWeight_rankLDegreeDropEval_zero ht f g hg)

/-- Corollary 1, Case (1a) (Hamming weight): for $r = s + t \le m$ and $t \ge 1$, nesting a
rank-$0$ degree-drop kernel $g$ of degree $t - 1$ with a disjoint head monomial $h$ of degree $s$
gives Hamming weight $\mathrm{wt}(P) = 2^{m - r + 1} = 2d$. -/
theorem hammingNorm_nested_rankLDegreeDropEval_zero {m r s t : ℕ} (ht : 1 ≤ t) (hrm : r ≤ m)
    (h : Finset (Fin m)) (f : Fin 0 → Finset (Fin m)) (g : Finset (Fin m))
    (hs : h.card = s) (hg : g.card = t - 1) (hr : r = s + t) (hdisj_g : Disjoint h g) :
    hammingNorm (nestedPolyEval h (rankLDegreeDropEval f g)) = 2 ^ (m - r + 1) := by
  refine hammingNorm_nestedPolyEval_of_normalizedWeight_eq_two hrm hs hr
    (isDisjointFromMonomial_rankLDegreeDropEval h f g (fun j ↦ Fin.elim0 j) hdisj_g)
    (normalizedWeight_rankLDegreeDropEval_zero ht f g hg)

/-- Corollary 1, Case (1b) (normalized weight): nesting a degree-$2$ rank-$\ell$ degree-drop
kernel ($t = 2$) with a disjoint head monomial $h$ of degree $s$ gives normalized weight
$\Sigma(P) = 2$ in ambient degree $r = s + 2$. -/
theorem normalizedWeight_nested_rankLDegreeDropEval_deg_two {m ℓ r s : ℕ}
    (h : Finset (Fin m)) (f : Fin ℓ → Finset (Fin m)) (g : Finset (Fin m))
    (hs : h.card = s) (hf : ∀ j : Fin ℓ, (f j).card = 2) (hg : g.card = 1) (hr : r = s + 2)
    (hdisj_f : Pairwise (fun j j' ↦ Disjoint (f j) (f j')))
    (hdisj_gf : ∀ j : Fin ℓ, Disjoint g (f j))
    (hdisj_hf : ∀ j : Fin ℓ, Disjoint h (f j)) (hdisj_hg : Disjoint h g) :
    normalizedWeight r (nestedPolyEval h (rankLDegreeDropEval f g)) = 2 := by
  refine normalizedWeight_nestedPolyEval_eq_two hs hr
    (isDisjointFromMonomial_rankLDegreeDropEval h f g hdisj_hf hdisj_hg)
    (normalizedWeight_rankLDegreeDropEval_deg_two f g hf hg hdisj_f hdisj_gf)

/-- Corollary 1, Case (1b) (Hamming weight): for $r = s + 2 \le m$, nesting a degree-$2$
rank-$\ell$ degree-drop kernel ($t = 2$) with a disjoint head monomial $h$ of degree $s$ gives
Hamming weight $\mathrm{wt}(P) = 2^{m - r + 1} = 2d$. -/
theorem hammingNorm_nested_rankLDegreeDropEval_deg_two {m ℓ r s : ℕ} (hrm : r ≤ m)
    (h : Finset (Fin m)) (f : Fin ℓ → Finset (Fin m)) (g : Finset (Fin m))
    (hs : h.card = s) (hf : ∀ j : Fin ℓ, (f j).card = 2) (hg : g.card = 1) (hr : r = s + 2)
    (hdisj_f : Pairwise (fun j j' ↦ Disjoint (f j) (f j')))
    (hdisj_gf : ∀ j : Fin ℓ, Disjoint g (f j))
    (hdisj_hf : ∀ j : Fin ℓ, Disjoint h (f j)) (hdisj_hg : Disjoint h g) :
    hammingNorm (nestedPolyEval h (rankLDegreeDropEval f g)) = 2 ^ (m - r + 1) := by
  refine hammingNorm_nestedPolyEval_of_normalizedWeight_eq_two hrm hs hr
    (isDisjointFromMonomial_rankLDegreeDropEval h f g hdisj_hf hdisj_hg)
    (normalizedWeight_rankLDegreeDropEval_deg_two f g hf hg hdisj_f hdisj_gf)

/-- Corollary 1, Case (2) (normalized weight): nesting a complementary-flip kernel
$Q(X) = f(X) + (X_j + 1) g(X)$ with $\deg(f) = t$, $\deg(g) = t - 1$, $j \in \mathrm{ind}(f)$, and
$\mathrm{ind}(g) \cap (\mathrm{ind}(f) \cup \{j\}) = \varnothing$ by a variable-disjoint head
monomial $h$ of degree $s$ gives normalized weight $\Sigma(P) = 2$ in ambient degree
$r = s + t$. -/
theorem normalizedWeight_nested_complFlipEval_deg_sub_one {m r s t : ℕ}
    (h f g : Finset (Fin m)) (j : Fin m)
    (hs : h.card = s) (hf : f.card = t) (hg : g.card = t - 1) (hr : r = s + t)
    (hj : j ∈ f) (hdisj_gf : Disjoint g (f ∪ {j}))
    (hdisj_hf : Disjoint h f) (hdisj_hg : Disjoint h g) :
    normalizedWeight r (nestedPolyEval h (complFlipEval f g j)) = 2 := by
  have hj_not_h : j ∉ h := disjoint_right.mp hdisj_hf hj
  refine normalizedWeight_nestedPolyEval_eq_two hs hr
    (isDisjointFromMonomial_complFlipEval h f g j hdisj_hf hdisj_hg hj_not_h)
    (normalizedWeight_complFlipEval_deg_sub_one f g j hf hg hj hdisj_gf)

/-- Corollary 1, Case (2) (Hamming weight): nesting a complementary-flip kernel
$Q(X) = f(X) + (X_j + 1) g(X)$ with $\deg(f) = t$, $\deg(g) = t - 1$, $j \in \mathrm{ind}(f)$, and
$\mathrm{ind}(g) \cap (\mathrm{ind}(f) \cup \{j\}) = \varnothing$ by a variable-disjoint head
monomial $h$ of degree $s$ gives Hamming weight $\mathrm{wt}(P) = 2^{m - r + 1} = 2d$ in ambient
degree $r = s + t$. -/
theorem hammingNorm_nested_complFlipEval_deg_sub_one {m r s t : ℕ}
    (h f g : Finset (Fin m)) (j : Fin m)
    (hs : h.card = s) (hf : f.card = t) (hg : g.card = t - 1) (hr : r = s + t)
    (hj : j ∈ f) (hdisj_gf : Disjoint g (f ∪ {j}))
    (hdisj_hf : Disjoint h f) (hdisj_hg : Disjoint h g) :
    hammingNorm (nestedPolyEval h (complFlipEval f g j)) = 2 ^ (m - r + 1) := by
  have hj_not_h : j ∉ h := disjoint_right.mp hdisj_hf hj
  have hrm : r ≤ m := by
    have hcard : (h ∪ f).card ≤ m := by
      simpa using card_le_univ (h ∪ f)
    rw [card_union_of_disjoint hdisj_hf, hs, hf] at hcard
    omega
  refine hammingNorm_nestedPolyEval_of_normalizedWeight_eq_two hrm hs hr
    (isDisjointFromMonomial_complFlipEval h f g j hdisj_hf hdisj_hg hj_not_h)
    (normalizedWeight_complFlipEval_deg_sub_one f g j hf hg hj hdisj_gf)

end Nesting

end Papers.arxiv_2601_10362
