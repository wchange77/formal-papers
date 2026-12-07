module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, Vlad-Florin Dragoi,
   "Towards Weight Distribution-Aware Polar Codes", arXiv:2506.15467 (v1),
   https://arxiv.org/abs/2506.15467. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.InformationTheory.Coding.DecreasingMonomial.KasamiTokura
public import PaperLib.InformationTheory.Coding.DecreasingMonomial.MinimumWeight
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Sym.Sym2

import PaperLib.LinearAlgebra.Matrix.RowEchelon
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Intrinsic Subspaces, Monomial Coefficients, and LTA Orbits

This module builds the algebraic and geometric foundation for the weight-$1.5\,w_{\min}$
enumeration formula `\eqref{eq:formula_15w}` from Section 2.2 of Rowshan and Drăgoi, "Towards
Weight Distribution-Aware Polar Codes" (`arXiv:2506.15467v1`), under standard Lean axioms:

1. **Collision degree and pair exponents**: `monomialCollisionDegree`, `threeHalvesPairExponent`,
   `threeHalvesSymPairExponent`, `threeHalvesOrderedPairs`, `threeHalvesSymPairs`, and the
   exponent decomposition `threeHalvesPairExponent_eq_flag_plus_four`.
2. **Intrinsic subspaces and pivot invariance**: `transStabSubmodule`, `suppAffineSpan`,
   `smallDual`, `bigDual`, `coordSpan`, `trailingPivotFinset`, covariance under `aglFuncRep`,
   dual dimensions of flat pairs, trailing pivot invariance under unit upper-triangular maps,
   and canonical trailing reduced row-echelon bases (`exists_trailingBasis_of_submodule`).
3. **Binary Möbius coefficients and orbit disjointness**: `monomialCoeff`, biorthogonality against
   `monomialEval`, strict colex monotonicity `monomialToNat_lt_of_monomialRelLE_ne`, `ltaOrbit`,
   and pairwise disjointness `ltaOrbit_pair_disjoint`.

## Source correspondence

* M. Rowshan and V.-F. Dragoi, "Towards Weight Distribution-Aware Polar Codes",
  `arXiv:2506.15467v1` (2025), Section 2.2, `\eqref{eq:formula_15w}` (`CodeDesign-ISIT2025.tex`,
  lines 473–484), citing Drăgoi–Rowshan–Yuan (2024), Definition 8.

## Formalization Notes

* In Section 2.2, Eq. (2) (`\eqref{eq:formula_15w}`, `CodeDesign-ISIT2025.tex` lines 478–484)
  sums over ordered pairs $(f, g) \in \mathcal{I}_r \times \mathcal{I}_r$ with $h = \gcd(f, g) \in
  \mathcal{I}_{r-2}$, double-counting every unordered pair $\{f, g\}$ ($2\,|W_{1.5 w_{\min}}|$).
  Unordered `Sym2` pairs `threeHalvesSymPairs` and colex-ordered pairs `threeHalvesOrderedPairs`
  are linked to the ordered sum via `sum_threeHalvesSymPairs_eq_sum_threeHalvesOrderedPairs` and
  `two_mul_sum_threeHalvesOrderedPairs`; weight-$1.5\,w_{\min}$ codewords require $2 \le r$ and
  $r + 2 \le m$.
-/

@[expose] public section

namespace Papers.arxiv_2506_15467

open Finset InformationTheory Matrix Submodule TauCeti
open AffineSubspace (vadd_mem_iff_mem_direction vsub_mem_direction
  vsub_right_mem_direction_iff_mem direction_mk' mem_mk' self_mem_mk')
open scoped BigOperators

noncomputable section

private lemma zmod_two_eq (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]
private lemma zmod_two_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod_two_eq a with rfl | rfl <;> decide
private lemma zmod_two_add_zero_iff (a b : ZMod 2) : a + b = 0 ↔ b = a := by
  rcases zmod_two_eq a with rfl | rfl <;> rcases zmod_two_eq b with rfl | rfl <;> decide
private lemma dotProduct_vecMul_eq {m n : ℕ} (x : Fin m → ZMod 2)
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) (y : Fin n → ZMod 2) :
    (x ᵥ* M) ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := by
  simp only [dotProduct, vecMul, mulVec, sum_mul, mul_sum]; rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-! ### 1. Monomial collision degree, pair sets, and exponent identity -/

section CollisionAndPairs

/-- Degree of collision $\alpha_{p, q}$ between two degree-$2$ square-free monomials `p, q`
(Drăgoi–Rowshan–Yuan 2024, Def. 8). -/
def monomialCollisionDegree {m : ℕ} (p q : Finset (Fin m)) : ℕ :=
  if hp : p.Nonempty then if hq : q.Nonempty then
    if q.max' hq < p.max' hp then if hpe : (p.erase (p.max' hp)).Nonempty then
      (q.filter fun j ↦ (p.erase (p.max' hp)).min' hpe < j).card else 0
    else if p.max' hp < q.max' hq then if hqe : (q.erase (q.max' hq)).Nonempty then
      (p.filter fun i ↦ (q.erase (q.max' hq)).min' hqe < i).card else 0
    else 0
  else 0 else 0

/-- Definitional formula for `monomialCollisionDegree`. -/
theorem monomialCollisionDegree_def {m : ℕ} (p q : Finset (Fin m)) :
    monomialCollisionDegree p q =
      if hp : p.Nonempty then if hq : q.Nonempty then
        if q.max' hq < p.max' hp then if hpe : (p.erase (p.max' hp)).Nonempty then
          (q.filter fun j ↦ (p.erase (p.max' hp)).min' hpe < j).card else 0
        else if p.max' hp < q.max' hq then if hqe : (q.erase (q.max' hq)).Nonempty then
          (p.filter fun i ↦ (q.erase (q.max' hq)).min' hqe < i).card else 0
        else 0
      else 0 else 0 := (rfl)

/-- `monomialCollisionDegree` is symmetric in `p` and `q`. -/
theorem monomialCollisionDegree_comm {m : ℕ} (p q : Finset (Fin m)) :
    monomialCollisionDegree p q = monomialCollisionDegree q p := by
  simp only [monomialCollisionDegree]; split_ifs <;> first | rfl | omega

/-- Upper bound `monomialCollisionDegree p q ≤ 2` when `p.card ≤ 2` and `q.card ≤ 2`. -/
theorem monomialCollisionDegree_le_two {m : ℕ} {p q : Finset (Fin m)}
    (hp : p.card ≤ 2) (hq : q.card ≤ 2) : monomialCollisionDegree p q ≤ 2 := by
  simp only [monomialCollisionDegree]; split_ifs
  exacts [(card_filter_le _ _).trans hq, by omega, (card_filter_le _ _).trans hp,
    by omega, by omega, by omega, by omega]

/-- Exact 3-way characterization of `monomialCollisionDegree` on disjoint pairs `{i₁, i₂}`
(`i₁ < i₂`) and `{j₁, j₂}` (`j₁ < j₂`) with `j₂ < i₂`. -/
theorem monomialCollisionDegree_cases {m : ℕ} {i₁ i₂ j₁ j₂ : Fin m}
    (hi : i₁ < i₂) (hj : j₁ < j₂) (hdisj : Disjoint ({i₁, i₂} : Finset (Fin m)) {j₁, j₂})
    (hmax : j₂ < i₂) :
    monomialCollisionDegree ({i₁, i₂} : Finset (Fin m)) {j₁, j₂} =
      if j₂ < i₁ then 0 else if j₁ < i₁ then 1 else 2 := by
  let p : Finset (Fin m) := {i₁, i₂}; let q : Finset (Fin m) := {j₁, j₂}
  have hp : p.Nonempty := ⟨i₁, by simp [p]⟩; have hq : q.Nonempty := ⟨j₁, by simp [q]⟩
  have hmax_p {a b : Fin m} (h : a < b) (hne) : ({a, b} : Finset (Fin m)).max' hne = b :=
    le_antisymm (max'_le _ _ _ fun _ hx ↦ (mem_insert.mp hx).elim (· ▸ h.le)
      fun hx' ↦ (mem_singleton.mp hx').le) (le_max' _ _ (by simp))
  have her : p.erase i₂ = {i₁} := by
    ext x; simp only [p, mem_erase, mem_insert, mem_singleton]
    exact ⟨fun ⟨hn, hx⟩ ↦ hx.resolve_right hn, fun hx ↦ ⟨hx ▸ hi.ne, Or.inl hx⟩⟩
  have hp_max : p.max' hp = i₂ := hmax_p hi hp
  have hpe : (p.erase (p.max' hp)).Nonempty := ⟨i₁, by rw [hp_max, her]; simp⟩
  have hmin : (p.erase (p.max' hp)).min' hpe = i₁ := by convert min'_singleton i₁; rw [hp_max, her]
  rw [show monomialCollisionDegree ({i₁, i₂} : Finset (Fin m)) {j₁, j₂} =
      monomialCollisionDegree p q from rfl, monomialCollisionDegree, dite_eq_left hp,
    dite_eq_left hq, ite_eq_left (by rw [hp_max, hmax_p hj hq]; exact hmax),
    dite_eq_left hpe, hmin]
  have hne₁ : j₁ ≠ i₁ := fun h ↦ disjoint_left.mp hdisj (mem_insert_self i₁ _) (by simp [h])
  have hne₂ : j₂ ≠ i₁ := fun h ↦ disjoint_left.mp hdisj (mem_insert_self i₁ _) (by simp [h])
  rw [filter_insert, filter_singleton]; split_ifs <;> simp [card_pair hj.ne] <;> omega

/-- Order embeddings preserve `monomialCollisionDegree`. -/
theorem monomialCollisionDegree_image_orderEmb {k m : ℕ} (ι : Fin k ↪o Fin m)
    (p q : Finset (Fin k)) :
    monomialCollisionDegree (p.image ι) (q.image ι) = monomialCollisionDegree p q := by
  classical
  have hmax (s : Finset (Fin k)) (hs : s.Nonempty) :
      (s.image ι).max' (image_nonempty.mpr hs) = ι (s.max' hs) :=
    le_antisymm (max'_le _ _ _ fun _ hy ↦ let ⟨_, hx, h⟩ := mem_image.mp hy
      h ▸ ι.monotone (le_max' s _ hx)) (le_max' _ _ (mem_image_of_mem ι (max'_mem s hs)))
  have hmin (s : Finset (Fin k)) (hs : s.Nonempty) :
      (s.image ι).min' (image_nonempty.mpr hs) = ι (s.min' hs) :=
    le_antisymm (min'_le _ _ (mem_image_of_mem ι (min'_mem s hs))) (le_min' _ _ _ fun _ hy ↦
      let ⟨_, hx, h⟩ := mem_image.mp hy; h ▸ ι.monotone (min'_le s _ hx))
  have aux (a b : Finset (Fin k)) (ha : a.Nonempty) :
      (if hpe : ((a.image ι).erase (ι (a.max' ha))).Nonempty then
        ((b.image ι).filter fun j ↦ ((a.image ι).erase (ι (a.max' ha))).min' hpe < j).card
      else 0) = if hpe : (a.erase (a.max' ha)).Nonempty then
        (b.filter fun j ↦ (a.erase (a.max' ha)).min' hpe < j).card else 0 := by
    rw [← image_erase ι.injective]; by_cases hpe : (a.erase (a.max' ha)).Nonempty
    · have hfilt : (b.image ι).filter (ι ((a.erase (a.max' ha)).min' hpe) < ·) =
          (b.filter ((a.erase (a.max' ha)).min' hpe < ·)).image ι := by
        ext y; simp only [mem_filter, mem_image]
        exact ⟨fun ⟨⟨x, hx, h⟩, hl⟩ ↦ ⟨x, ⟨hx, ι.lt_iff_lt.mp (h ▸ hl)⟩, h⟩,
          fun ⟨x, ⟨hx, hl⟩, h⟩ ↦ ⟨⟨x, hx, h⟩, h ▸ ι.lt_iff_lt.mpr hl⟩⟩
      simp only [hpe, image_nonempty, ↓reduceDIte, hmin _ hpe, hfilt,
        card_image_of_injective _ ι.injective]
    · simp only [hpe, image_nonempty, ↓reduceDIte]
  by_cases hp : p.Nonempty <;> by_cases hq : q.Nonempty
  · simp only [monomialCollisionDegree, hp, hq, image_nonempty, ↓reduceDIte, hmax q hq,
      hmax p hp, ι.lt_iff_lt]
    by_cases h1 : q.max' hq < p.max' hp <;> by_cases h2 : p.max' hp < q.max' hq <;>
      simp [h1, h2, aux]
  all_goals simp only [monomialCollisionDegree, hp, hq, image_nonempty, ↓reduceDIte]

/-- Exponent of the $2$-power contribution in `\eqref{eq:formula_15w}` associated to `(f, g)`. -/
def threeHalvesPairExponent {m : ℕ} (f g : Finset (Fin m)) : ℕ :=
  max f.card g.card + 2 + monomialFreedom (f ∩ g) +
    monomialFreedomOn f (f \ (f ∩ g)) + monomialFreedomOn g (g \ (f ∩ g)) -
    monomialCollisionDegree (f \ (f ∩ g)) (g \ (f ∩ g))

/-- Definitional formula for `threeHalvesPairExponent`. -/
theorem threeHalvesPairExponent_def {m : ℕ} (f g : Finset (Fin m)) :
    threeHalvesPairExponent f g =
      max f.card g.card + 2 + monomialFreedom (f ∩ g) +
        monomialFreedomOn f (f \ (f ∩ g)) + monomialFreedomOn g (g \ (f ∩ g)) -
        monomialCollisionDegree (f \ (f ∩ g)) (g \ (f ∩ g)) := (rfl)

/-- `threeHalvesPairExponent` is symmetric in `f` and `g`. -/
theorem threeHalvesPairExponent_comm {m : ℕ} (f g : Finset (Fin m)) :
    threeHalvesPairExponent f g = threeHalvesPairExponent g f := by
  simp only [threeHalvesPairExponent, max_comm, inter_comm, monomialCollisionDegree_comm]
  congr 1; ring

/-- `threeHalvesPairExponent` when `f.card = r` and `g.card = r`. -/
theorem threeHalvesPairExponent_eq_of_card_eq {m r : ℕ} {f g : Finset (Fin m)}
    (hf : f.card = r) (hg : g.card = r) :
    threeHalvesPairExponent f g = r + 2 + monomialFreedom (f ∩ g) +
      monomialFreedomOn f (f \ (f ∩ g)) + monomialFreedomOn g (g \ (f ∩ g)) -
      monomialCollisionDegree (f \ (f ∩ g)) (g \ (f ∩ g)) := by
  simp [threeHalvesPairExponent, hf, hg]

/-- Unordered-pair exponent lifted to `Sym2 (Finset (Fin m))`. -/
def threeHalvesSymPairExponent {m : ℕ} : Sym2 (Finset (Fin m)) → ℕ :=
  Sym2.lift ⟨threeHalvesPairExponent, threeHalvesPairExponent_comm⟩

@[simp] theorem threeHalvesSymPairExponent_mk {m : ℕ} (f g : Finset (Fin m)) :
    threeHalvesSymPairExponent s(f, g) = threeHalvesPairExponent f g := rfl

/-- Ordered pairs `(f, g)` in `I_r × I_r` with `(monomialToNat f).1 < (monomialToNat g).1` and
`f ∩ g ∈ I_{r-2}`. -/
def threeHalvesOrderedPairs {m : ℕ} (I : Finset (Finset (Fin m))) (r : ℕ) :
    Finset (Finset (Fin m) × Finset (Fin m)) :=
  (I.filter (·.card = r) ×ˢ I.filter (·.card = r)).filter fun fg ↦
    (monomialToNat fg.1).1 < (monomialToNat fg.2).1 ∧ (fg.1 ∩ fg.2) ∈ I.filter (·.card = r - 2)

@[simp] theorem mem_threeHalvesOrderedPairs_iff {m : ℕ} {I : Finset (Finset (Fin m))} {r : ℕ}
    {fg : Finset (Fin m) × Finset (Fin m)} :
    fg ∈ threeHalvesOrderedPairs I r ↔ fg.1 ∈ I ∧ fg.1.card = r ∧ fg.2 ∈ I ∧ fg.2.card = r ∧
      (monomialToNat fg.1).1 < (monomialToNat fg.2).1 ∧
      fg.1 ∩ fg.2 ∈ I ∧ (fg.1 ∩ fg.2).card = r - 2 := by
  simp only [threeHalvesOrderedPairs, mem_filter, mem_product]; tauto

/-- Unordered pairs `s(f, g)` of distinct degree-`r` monomials in `I` with `f ∩ g ∈ I_{r-2}`. -/
def threeHalvesSymPairs {m : ℕ} (I : Finset (Finset (Fin m))) (r : ℕ) :
    Finset (Sym2 (Finset (Fin m))) := by
  classical exact (I.filter (·.card = r)).sym2.filter fun s ↦ ¬ s.IsDiag ∧
    Sym2.lift ⟨fun f g ↦ (f ∩ g) ∈ I.filter (·.card = r - 2),
      fun _ _ ↦ by simp only [inter_comm]⟩ s

@[simp] theorem mem_threeHalvesSymPairs_iff {m : ℕ} {I : Finset (Finset (Fin m))} {r : ℕ}
    {f g : Finset (Fin m)} :
    s(f, g) ∈ threeHalvesSymPairs I r ↔ f ∈ I ∧ f.card = r ∧ g ∈ I ∧ g.card = r ∧ f ≠ g ∧
      f ∩ g ∈ I ∧ (f ∩ g).card = r - 2 := by
  classical simp only [threeHalvesSymPairs, mem_filter, mk_mem_sym2_iff, Sym2.mk_isDiag_iff,
    Sym2.lift_mk]; tauto

/-- Unordered `Sym2` sum equals the colex-ordered sum over `threeHalvesOrderedPairs I r`. -/
theorem sum_threeHalvesSymPairs_eq_sum_threeHalvesOrderedPairs {m : ℕ}
    (I : Finset (Finset (Fin m))) (r : ℕ) :
    ∑ s ∈ threeHalvesSymPairs I r, 2 ^ threeHalvesSymPairExponent s =
      ∑ fg ∈ threeHalvesOrderedPairs I r, 2 ^ threeHalvesPairExponent fg.1 fg.2 := by
  symm; refine sum_nbij (fun fg : Finset (Fin m) × Finset (Fin m) ↦ s(fg.1, fg.2))
    (fun _ h ↦ by rcases mem_threeHalvesOrderedPairs_iff.mp h with ⟨a, b, c, d, e, x, y⟩
                  exact mem_threeHalvesSymPairs_iff.mpr ⟨a, b, c, d, fun h' ↦ by simp [h'] at e,
                    x, y⟩)
    (fun _ h₁ _ h₂ heq ↦ by
      have hlt₁ := (mem_threeHalvesOrderedPairs_iff.mp h₁).2.2.2.2.1
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · rw [h1, h2] at hlt₁; have := (mem_threeHalvesOrderedPairs_iff.mp h₂).2.2.2.2.1; omega)
    (fun s hs ↦ Sym2.inductionOn s (fun f g hs' ↦ by
      rcases mem_threeHalvesSymPairs_iff.mp hs' with ⟨hf, hfc, hg, hgc, hne, hi, hic⟩
      rcases lt_or_gt_of_ne (fun h ↦ hne ((monomialEquivFin m).injective (Fin.ext h)) :
          (monomialToNat f).1 ≠ (monomialToNat g).1) with hlt | hgt
      · exact ⟨(f, g), mem_threeHalvesOrderedPairs_iff.mpr ⟨hf, hfc, hg, hgc, hlt, hi, hic⟩, rfl⟩
      · exact ⟨(g, f), mem_threeHalvesOrderedPairs_iff.mpr ⟨hg, hgc, hf, hfc, hgt,
          by rwa [inter_comm], by rwa [inter_comm]⟩, Sym2.eq_swap⟩) hs) (fun _ _ ↦ rfl)

/-- Doubling the unordered sum gives the sum over all ordered pairs `(f, g) ∈ I_r × I_r` with
`(f ∩ g) ∈ I_{r-2}` when `2 ≤ r`. -/
theorem two_mul_sum_threeHalvesOrderedPairs {m r : ℕ} (hr : 2 ≤ r)
    (I : Finset (Finset (Fin m))) :
    2 * ∑ fg ∈ threeHalvesOrderedPairs I r, 2 ^ threeHalvesPairExponent fg.1 fg.2 =
      ∑ fg ∈ (I.filter (·.card = r) ×ˢ I.filter (·.card = r)).filter
          (fun fg ↦ (fg.1 ∩ fg.2) ∈ I.filter (·.card = r - 2)),
        2 ^ threeHalvesPairExponent fg.1 fg.2 := by
  let S := (I.filter (·.card = r) ×ˢ I.filter (·.card = r)).filter
    fun fg ↦ (fg.1 ∩ fg.2) ∈ I.filter (·.card = r - 2)
  let p : Finset (Fin m) × Finset (Fin m) → Prop :=
    fun fg ↦ (monomialToNat fg.1).1 < (monomialToNat fg.2).1
  have hS₁ : S.filter p = threeHalvesOrderedPairs I r := by
    ext fg; simp only [S, p, threeHalvesOrderedPairs, mem_filter, mem_product]; tauto
  have hS₂ : S.filter (¬ p ·) =
      S.filter fun fg ↦ (monomialToNat fg.2).1 < (monomialToNat fg.1).1 := by
    ext ⟨f, g⟩; simp only [S, p, mem_filter, mem_product]
    refine and_congr_right fun ⟨⟨h1, _⟩, hi⟩ ↦ ?_
    have hne : f ≠ g := fun h ↦ by have := h1.2; have := hi.2; rw [h, inter_self] at *; omega
    have hn : (monomialToNat f).1 ≠ (monomialToNat g).1 :=
      fun h ↦ hne ((monomialEquivFin m).injective (Fin.ext h))
    omega
  have hswap : ∑ fg ∈ S.filter (¬ p ·), 2 ^ threeHalvesPairExponent fg.1 fg.2 =
      ∑ fg ∈ S.filter p, 2 ^ threeHalvesPairExponent fg.1 fg.2 := by
    rw [hS₂]; refine sum_nbij Prod.swap (fun _ h ↦ by
      simp only [S, p, mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap, inter_comm] at h ⊢
      exact ⟨⟨⟨h.1.1.2, h.1.1.1⟩, h.1.2⟩, h.2⟩) (fun _ _ _ _ ↦ Prod.swap_inj.mp)
      (fun fg h ↦ ⟨fg.swap, by
        simp only [S, p, mem_coe, mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap,
          inter_comm] at h ⊢; exact ⟨⟨⟨h.1.1.2, h.1.1.1⟩, h.1.2⟩, h.2⟩, by simp⟩)
      fun fg _ ↦ congrArg (2 ^ ·) (threeHalvesPairExponent_comm fg.1 fg.2)
  change _ = ∑ fg ∈ S, 2 ^ threeHalvesPairExponent fg.1 fg.2
  rw [← sum_filter_add_sum_filter_not S p, hswap, ← two_mul, hS₁]

/-- Exact exponent decomposition equating `threeHalvesPairExponent f g` with the flag-counting
exponent plus the reduced $m = 4$ orbit exponent. -/
theorem threeHalvesPairExponent_eq_flag_plus_four {m r : ℕ} (hr : 2 ≤ r)
    {f g : Finset (Fin m)} (hf : f.card = r) (hg : g.card = r)
    (hint : (f ∩ g).card = r - 2) (hcard4 : ((f ∪ g) \ (f ∩ g)).card = 4) :
    let h := f ∩ g; let U := f ∪ g; let ι := (U \ h).orderEmbOfFin hcard4
    let p' : Finset (Fin 4) := Finset.univ.filter fun k ↦ ι k ∈ f
    let q' : Finset (Fin 4) := Finset.univ.filter fun k ↦ ι k ∈ g
    threeHalvesPairExponent f g = (r - 2) + monomialFreedom h +
      (∑ t ∈ U \ h, (Finset.Iio t \ U).card) + (8 - monomialCollisionDegree p' q') := by
  classical intro h U ι p' q'
  have hp_c : (f \ h).card = 2 := by rw [card_sdiff, inter_eq_left.mpr inter_subset_left]; omega
  have hq_c : (g \ h).card = 2 := by rw [card_sdiff, inter_eq_left.mpr inter_subset_right]; omega
  have hdisj : Disjoint (f \ h) (g \ h) := disjoint_left.mpr fun _ h1 h2 ↦
    (mem_sdiff.mp h1).2 (mem_inter.mpr ⟨(mem_sdiff.mp h1).1, (mem_sdiff.mp h2).1⟩)
  have hsplit (a b : Finset (Fin m)) : monomialFreedomOn a (a \ (a ∩ b)) =
      ∑ t ∈ a \ (a ∩ b), (Iio t \ (a ∪ b)).card +
        ∑ t ∈ a \ (a ∩ b), ((b \ (a ∩ b)).filter (· < t)).card := by
    rw [monomialFreedomOn_def, ← sum_add_distrib]; refine sum_congr rfl fun t _ ↦ ?_
    have hpart : Iio t \ a = (Iio t \ (a ∪ b)) ∪ ((b \ (a ∩ b)).filter (· < t)) := by
      ext j; simp only [mem_union, mem_sdiff, mem_Iio, mem_filter, mem_inter]; tauto
    rw [monomialFreedomAt_def, hpart, card_union_of_disjoint (disjoint_left.mpr fun j h1 h2 ↦
      (mem_sdiff.mp h1).2 (mem_union_right a (mem_sdiff.mp (mem_filter.mp h2).1).1))]
  have hmul : (∑ t ∈ f \ h, ((g \ h).filter (· < t)).card) +
      (∑ t ∈ g \ h, ((f \ h).filter (· < t)).card) = (f \ h).card * (g \ h).card := by
    simp_rw [card_filter]; rw [sum_comm (s := g \ h), ← sum_add_distrib]
    rw [sum_congr rfl (g := fun _ ↦ (g \ h).card) fun t ht ↦ by
      rw [← sum_add_distrib, sum_congr rfl (g := fun _ ↦ 1) fun s hs ↦ by
        rcases lt_trichotomy s t with hlt | rfl | hgt <;>
          [simp [hlt, not_lt_of_gt hlt]; exact absurd ht (disjoint_right.mp hdisj hs);
            simp [hgt, not_lt_of_gt hgt]], sum_const, smul_eq_mul, mul_one], sum_const, smul_eq_mul]
  have hfreedom_sum : monomialFreedomOn f (f \ h) + monomialFreedomOn g (g \ h) =
      (∑ t ∈ U \ h, (Iio t \ U).card) + 4 := by
    have h1 := hsplit f g; have h2 := hsplit g f
    rw [inter_comm g f, union_comm g f] at h2; dsimp only [h, U] at *
    rw [h1, h2, show (f ∪ g) \ (f ∩ g) = (f \ (f ∩ g)) ∪ (g \ (f ∩ g)) from by ext; simp; tauto,
      sum_union hdisj]; rw [hp_c, hq_c] at hmul; omega
  have himg (a : Finset (Fin m)) (ha : a ⊆ U) (s : Finset (Fin 4)) (hs : ∀ k, k ∈ s ↔ ι k ∈ a) :
      s.image ι = a \ h := by
    ext x; simp only [mem_image, mem_sdiff]
    refine ⟨fun ⟨k, hks, hkx⟩ ↦ ⟨hkx ▸ (hs k).mp hks, hkx ▸ (mem_sdiff.mp
        (orderEmbOfFin_mem (U \ h) hcard4 k)).2⟩, fun ⟨hxa, hnot⟩ ↦ ?_⟩
    obtain ⟨k, rfl⟩ : x ∈ Set.range ι := by
      rw [range_orderEmbOfFin]; exact mem_sdiff.mpr ⟨ha hxa, hnot⟩
    exact ⟨k, (hs k).mpr hxa, rfl⟩
  have hp_img := himg f subset_union_left p' fun _ ↦ by simp [p']
  have hq_img := himg g subset_union_right q' fun _ ↦ by simp [q']
  have hcol : monomialCollisionDegree (f \ h) (g \ h) = monomialCollisionDegree p' q' := by
    rw [← hp_img, ← hq_img, monomialCollisionDegree_image_orderEmb]
  have hcol_le := monomialCollisionDegree_le_two
    (by rw [← card_image_of_injective p' ι.injective, hp_img, hp_c])
    (by rw [← card_image_of_injective q' ι.injective, hq_img, hq_c])
  rw [threeHalvesPairExponent_eq_of_card_eq hf hg]; dsimp only [h, U] at *
  rw [add_assoc (r + 2 + monomialFreedom (f ∩ g)), hfreedom_sum, hcol]; omega

end CollisionAndPairs

/-! ### 2. Intrinsic subspaces, Euclidean duals, and trailing pivot invariance -/

section IntrinsicSubspaces

private abbrev F2Vec (m : ℕ) := Fin m → ZMod 2
private abbrev F2Word (m : ℕ) := F2Vec m → ZMod 2
private abbrev F2Sub (m : ℕ) := Submodule (ZMod 2) (F2Vec m)
private abbrev F2Aff (m : ℕ) := AffineSubspace (ZMod 2) (F2Vec m)
private abbrev indF {m : ℕ} (L : F2Aff m) : F2Word m := flatIndicator (ZMod 2) (L : Set (F2Vec m))

/-- Translation stabilizer subspace `{s | ∀ x, c (x + s) = c x}` of a binary word `c`. -/
def transStabSubmodule {m : ℕ} (c : (Fin m → ZMod 2) → ZMod 2) :
    Submodule (ZMod 2) (Fin m → ZMod 2) where
  carrier := {s | ∀ x, c (x + s) = c x}
  zero_mem' _ := by simp
  add_mem' {a b} ha hb x := by rw [← add_assoc, hb (x + a), ha x]
  smul_mem' k _ hs x := by rcases zmod_two_eq k with rfl | rfl <;> [simp; simpa using hs x]

@[simp] theorem mem_transStabSubmodule_iff {m : ℕ} {c : (Fin m → ZMod 2) → ZMod 2}
    {s : Fin m → ZMod 2} : s ∈ transStabSubmodule c ↔ ∀ x, c (x + s) = c x := Iff.rfl

/-- Affine hull of the support `{x | c x ≠ 0}` of a binary word `c`. -/
def suppAffineSpan {m : ℕ} (c : (Fin m → ZMod 2) → ZMod 2) :
    AffineSubspace (ZMod 2) (Fin m → ZMod 2) := affineSpan (ZMod 2) {x | c x ≠ 0}

/-- Definitional formula for `suppAffineSpan`. -/
theorem suppAffineSpan_def {m : ℕ} (c : (Fin m → ZMod 2) → ZMod 2) :
    suppAffineSpan c = affineSpan (ZMod 2) {x | c x ≠ 0} := (rfl)

/-- Any support point `c x ≠ 0` lies in `suppAffineSpan c`. -/
theorem subset_suppAffineSpan {m : ℕ} {c : (Fin m → ZMod 2) → ZMod 2} {x : Fin m → ZMod 2}
    (hx : c x ≠ 0) : x ∈ suppAffineSpan c :=
  subset_affineSpan (ZMod 2) _ hx

/-- Containment characterization for `suppAffineSpan c ≤ L`. -/
theorem suppAffineSpan_le_iff {m : ℕ} {c : (Fin m → ZMod 2) → ZMod 2}
    {L : AffineSubspace (ZMod 2) (Fin m → ZMod 2)} :
    suppAffineSpan c ≤ L ↔ {x | c x ≠ 0} ⊆ (L : Set (Fin m → ZMod 2)) :=
  affineSpan_le

/-- Euclidean dual `(suppAffineSpan c).direction^⊥`. -/
def smallDual {m : ℕ} (c : (Fin m → ZMod 2) → ZMod 2) : Submodule (ZMod 2) (Fin m → ZMod 2) :=
  Submodule.euclideanDual (suppAffineSpan c).direction

/-- Definitional formula for `smallDual`. -/
theorem smallDual_def {m : ℕ} (c : (Fin m → ZMod 2) → ZMod 2) :
    smallDual c = Submodule.euclideanDual (suppAffineSpan c).direction := (rfl)

/-- Euclidean dual `(transStabSubmodule c)^⊥`. -/
def bigDual {m : ℕ} (c : (Fin m → ZMod 2) → ZMod 2) : Submodule (ZMod 2) (Fin m → ZMod 2) :=
  Submodule.euclideanDual (transStabSubmodule c)

/-- Definitional formula for `bigDual`. -/
theorem bigDual_def {m : ℕ} (c : (Fin m → ZMod 2) → ZMod 2) :
    bigDual c = Submodule.euclideanDual (transStabSubmodule c) := (rfl)

/-- For every nonzero word `c`, `smallDual c ≤ bigDual c`. -/
theorem smallDual_le_bigDual {m : ℕ} {c : (Fin m → ZMod 2) → ZMod 2} (hc : c ≠ 0) :
    smallDual c ≤ bigDual c := by
  refine euclideanDual_antitone fun s hs ↦ ?_
  obtain ⟨x, hx⟩ : ∃ x, c x ≠ 0 :=
    by_contra fun h ↦ hc (funext fun y ↦ by_contra fun hy ↦ h ⟨y, hy⟩)
  have hxs : x + s ∈ {y : F2Vec m | c y ≠ 0} := by
    change c (x + s) ≠ 0; rwa [mem_transStabSubmodule_iff.mp hs]
  simpa [vsub_eq_sub, suppAffineSpan] using AffineSubspace.vsub_mem_direction
    (subset_affineSpan (ZMod 2) {y : F2Vec m | c y ≠ 0} hxs)
    (subset_affineSpan (ZMod 2) {y : F2Vec m | c y ≠ 0} (show x ∈ {y | c y ≠ 0} from hx))

private lemma aglActVec_add {m : ℕ} (σ : affineGeneralLinearGroup m (ZMod 2)) (x s : F2Vec m) :
    aglActVec σ (x + s) = aglActVec σ x + s ᵥ* (aglLinearPartHom σ).val := by
  simp only [aglActVec_def, add_vecMul]; ring
private lemma euclideanDual_comap_vecMulLinear {m : ℕ} (B : GL (Fin m) (ZMod 2)) (W : F2Sub m) :
    euclideanDual (W.comap B.val.vecMulLinear) = (euclideanDual W).map B.val.mulVecLin := by
  ext u; rw [mem_euclideanDual, Submodule.mem_map]; refine ⟨fun hu ↦ ?_, fun ⟨w, hw, hwu⟩ s hs ↦ ?_⟩
  · refine ⟨B⁻¹.val *ᵥ u, mem_euclideanDual.mpr fun t ht ↦ ?_, by simp⟩
    simpa [dotProduct_vecMul_eq] using hu (t ᵥ* B⁻¹.val) (by
      simpa [mem_comap, vecMulLinear_apply, vecMul_vecMul, ← Units.val_mul] using ht)
  · rw [← hwu, mulVecLin_apply, ← dotProduct_vecMul_eq]
    exact mem_euclideanDual.mp hw _ (by simpa [mem_comap] using hs)

/-- Membership equivalence for `suppAffineSpan (aglFuncRep σ c)`. -/
@[simp] theorem mem_suppAffineSpan_aglFuncRep {m : ℕ} (σ : affineGeneralLinearGroup m (ZMod 2))
    (c : (Fin m → ZMod 2) → ZMod 2) (x : Fin m → ZMod 2) :
    x ∈ suppAffineSpan (aglFuncRep (ZMod 2) m σ c) ↔ aglActVec σ x ∈ suppAffineSpan c := by
  let e : F2Vec m ≃ᵃ[ZMod 2] F2Vec m :=
    { toFun := aglActVec σ, invFun := aglActVec σ⁻¹
      left_inv := aglActVec_inv_apply σ, right_inv := aglActVec_apply_inv σ
      linear := toLinearEquivRight'OfInv (M := (aglLinearPartHom σ⁻¹).val)
        (M' := (aglLinearPartHom σ).val)
        (by rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one])
        (by rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one])
      map_vadd' := fun p v ↦ by
        change aglActVec σ (v + p) = v ᵥ* (aglLinearPartHom σ).val + aglActVec σ p
        rw [add_comm v p, aglActVec_add, add_comm] }
  have hsp : suppAffineSpan (aglFuncRep (ZMod 2) m σ c) =
      (suppAffineSpan c).map e.symm.toAffineMap := by
    rw [suppAffineSpan, suppAffineSpan, AffineSubspace.map_span]; congr 1; ext y
    simp only [Set.mem_ofPred_eq, aglFuncRep_apply, Set.mem_image, AffineEquiv.coe_toAffineMap]
    exact ⟨fun hy ↦ ⟨aglActVec σ y, hy, aglActVec_inv_apply σ y⟩, fun ⟨z, hz, hzy⟩ ↦ by
      change aglActVec σ⁻¹ z = y at hzy; rw [← hzy, aglActVec_apply_inv]; exact hz⟩
  rw [hsp, AffineSubspace.mem_map]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by change aglActVec σ⁻¹ y = x at hyx; rwa [← hyx, aglActVec_apply_inv],
    fun hx ↦ ⟨aglActVec σ x, hx, aglActVec_inv_apply σ x⟩⟩

/-- Covariance of `transStabSubmodule` under `aglFuncRep`. -/
theorem transStabSubmodule_aglFuncRep {m : ℕ} (σ : affineGeneralLinearGroup m (ZMod 2))
    (c : (Fin m → ZMod 2) → ZMod 2) :
    transStabSubmodule (aglFuncRep (ZMod 2) m σ c) =
      (transStabSubmodule c).comap (aglLinearPartHom σ).val.vecMulLinear := by
  ext s; simp_rw [mem_transStabSubmodule_iff, mem_comap, vecMulLinear_apply,
    mem_transStabSubmodule_iff, aglFuncRep_apply, aglActVec_add]
  exact ⟨fun h y ↦ by simpa using h (aglActVec σ⁻¹ y), fun h x ↦ h (aglActVec σ x)⟩

/-- Covariance of `(suppAffineSpan _).direction` under `aglFuncRep`. -/
theorem direction_suppAffineSpan_aglFuncRep {m : ℕ} (σ : affineGeneralLinearGroup m (ZMod 2))
    (c : (Fin m → ZMod 2) → ZMod 2) :
    (suppAffineSpan (aglFuncRep (ZMod 2) m σ c)).direction =
      (suppAffineSpan c).direction.comap (aglLinearPartHom σ).val.vecMulLinear := by
  ext s; by_cases hc : c = 0
  · subst hc; have hsupp : suppAffineSpan (0 : F2Word m) = ⊥ := by
      rw [suppAffineSpan, show {x | (0 : F2Word m) x ≠ 0} = ∅ from by ext; simp]; simp
    rw [map_zero, hsupp]; simp only [AffineSubspace.direction_bot, mem_bot, mem_comap,
      vecMulLinear_apply]
    exact ⟨fun h ↦ by simp [h], fun h ↦ by
      simpa [vecMul_vecMul, ← Units.val_mul, ← map_mul] using
        congrArg (· ᵥ* (aglLinearPartHom σ⁻¹).val) h⟩
  · obtain ⟨x₀, hx₀⟩ : ∃ x₀, c x₀ ≠ 0 :=
      by_contra fun h ↦ hc (funext fun y ↦ by_contra fun hy ↦ h ⟨y, hy⟩)
    have hx₀' : x₀ ∈ suppAffineSpan c := subset_suppAffineSpan hx₀
    have hm1 : aglActVec σ⁻¹ x₀ ∈ suppAffineSpan (aglFuncRep (ZMod 2) m σ c) :=
      subset_affineSpan (ZMod 2) _ (show aglActVec σ⁻¹ x₀ ∈ {y | aglFuncRep (ZMod 2) m σ c y ≠ 0}
        by simp [hx₀])
    rw [← AffineSubspace.vadd_mem_iff_mem_direction s hm1, vadd_eq_add,
      mem_suppAffineSpan_aglFuncRep, add_comm s, aglActVec_add, aglActVec_apply_inv, mem_comap,
      vecMulLinear_apply, ← AffineSubspace.vadd_mem_iff_mem_direction _ hx₀', vadd_eq_add, add_comm]

/-- Covariance of `smallDual` under `aglFuncRep`. -/
theorem smallDual_aglFuncRep {m : ℕ} (σ : affineGeneralLinearGroup m (ZMod 2))
    (c : (Fin m → ZMod 2) → ZMod 2) :
    smallDual (aglFuncRep (ZMod 2) m σ c) =
      (smallDual c).map (aglLinearPartHom σ).val.mulVecLin := by
  rw [smallDual, smallDual, direction_suppAffineSpan_aglFuncRep, euclideanDual_comap_vecMulLinear]

/-- Covariance of `bigDual` under `aglFuncRep`. -/
theorem bigDual_aglFuncRep {m : ℕ} (σ : affineGeneralLinearGroup m (ZMod 2))
    (c : (Fin m → ZMod 2) → ZMod 2) :
    bigDual (aglFuncRep (ZMod 2) m σ c) = (bigDual c).map (aglLinearPartHom σ).val.mulVecLin := by
  rw [bigDual, bigDual, transStabSubmodule_aglFuncRep, euclideanDual_comap_vecMulLinear]

/-- Direction of a nonempty intersection of affine subspaces equals the infimum of directions.
-/
theorem dir_inf_eq {m : ℕ} {L₁ L₂ : AffineSubspace (ZMod 2) (Fin m → ZMod 2)}
    {p₀ : Fin m → ZMod 2} (hp₀ : p₀ ∈ L₁ ⊓ L₂) :
    (L₁ ⊓ L₂).direction = L₁.direction ⊓ L₂.direction := by
  ext v; simp only [Submodule.mem_inf, ← AffineSubspace.vadd_mem_iff_mem_direction _ hp₀,
    ← AffineSubspace.vadd_mem_iff_mem_direction _ hp₀.1,
    ← AffineSubspace.vadd_mem_iff_mem_direction _ hp₀.2]; rfl
private lemma exists_mem_notMem_of_finrank_lt {m : ℕ} {U W : F2Sub m}
    (hlt : Module.finrank (ZMod 2) W < Module.finrank (ZMod 2) U) : ∃ v ∈ U, v ∉ W := by
  by_contra h; have hle : Module.finrank (ZMod 2) U ≤ Module.finrank (ZMod 2) W :=
    Submodule.finrank_mono fun v hv ↦ by_contra fun hn ↦ h ⟨v, hv, hn⟩; omega
private lemma flatIndicator_add_ne_zero_iff {m : ℕ} (L₁ L₂ : F2Aff m) (x : F2Vec m) :
    (indF L₁ + indF L₂) x ≠ 0 ↔ (x ∈ L₁ ∧ x ∉ L₂) ∨ (x ∈ L₂ ∧ x ∉ L₁) := by
  classical dsimp only [indF]; rw [Pi.add_apply, flatIndicator_apply, flatIndicator_apply]
  by_cases h1 : x ∈ L₁ <;> by_cases h2 : x ∈ L₂ <;> simp [h1, h2, zmod_two_add_self]
private lemma vadd_mem_flat_iff {m : ℕ} {L : F2Aff m} {p₀ u : F2Vec m} (hp₀ : p₀ ∈ L) :
    p₀ + u ∈ L ↔ u ∈ L.direction := by
  rw [add_comm]; exact AffineSubspace.vadd_mem_iff_mem_direction u hp₀
private lemma exists_pair_basis_step {m r : ℕ} {V₁ V₂ : F2Sub m}
    (hV₁ : Module.finrank (ZMod 2) V₁ = m - r)
    (hinf : Module.finrank (ZMod 2) ↥(V₁ ⊓ V₂) = m - r - 2) (hrm2 : r + 2 ≤ m)
    {v : F2Vec m} (hv1 : v ∈ V₁) (hv2 : v ∉ V₂) : ∃ w ∈ V₁, w ∉ V₂ ∧ v + w ∉ V₂ := by
  have h1 := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (le_sup_left :
    V₁ ⊓ V₂ ≤ (V₁ ⊓ V₂) ⊔ span (ZMod 2) {v}) fun h ↦ hv2 (Submodule.mem_inf.mp (h ▸
      mem_sup_right (mem_span_singleton_self v))).2)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (V₁ ⊓ V₂) (span (ZMod 2) {v})
  have h3 : Module.finrank (ZMod 2) (span (ZMod 2) {v}) ≤ 1 :=
    (finrank_span_le_card ({v} : Set (F2Vec m))).trans (by simp)
  obtain ⟨w, hw1, hwn⟩ := exists_mem_notMem_of_finrank_lt
    (W := (V₁ ⊓ V₂) ⊔ span (ZMod 2) {v}) (U := V₁) (by omega)
  exact ⟨w, hw1, fun h ↦ hwn (mem_sup_left ⟨hw1, h⟩), fun h ↦ hwn ((show w = (v + w) - v by abel) ▸
    sub_mem (mem_sup_left ⟨add_mem hv1 hw1, h⟩) (mem_sup_right (mem_span_singleton_self v)))⟩
private lemma transStab_flatPair_subset_left {m r : ℕ} {L₁ L₂ : F2Aff m}
    (hdim₁ : Module.finrank (ZMod 2) L₁.direction = m - r)
    (hK : ((L₁ ⊓ L₂ : F2Aff m) : Set (F2Vec m)).Nonempty)
    (hdimK : Module.finrank (ZMod 2) (L₁ ⊓ L₂).direction = m - r - 2) (hrm2 : r + 2 ≤ m) :
    transStabSubmodule (indF L₁ + indF L₂) ≤ L₁.direction := by
  rcases hK with ⟨p₀, hp₀⟩
  have hinf : Module.finrank (ZMod 2) ↥(L₁.direction ⊓ L₂.direction) = m - r - 2 :=
    (dir_inf_eq hp₀).symm ▸ hdimK
  obtain ⟨u₁, hu₁₁, hu₁₂⟩ := exists_mem_notMem_of_finrank_lt
    (W := L₁.direction ⊓ L₂.direction) (U := L₁.direction) (by rw [hdim₁, hinf]; omega)
  have hu₁_n : u₁ ∉ L₂.direction := fun h ↦ hu₁₂ ⟨hu₁₁, h⟩
  obtain ⟨u₂, hu₂₁, hu₂_n, hu₁₂_n⟩ := exists_pair_basis_step hdim₁ hinf hrm2 hu₁₁ hu₁_n
  have hnz {u} (h1 : u ∈ L₁.direction) (h2 : u ∉ L₂.direction) : (indF L₁ + indF L₂) (p₀ + u) ≠ 0 :=
    (flatIndicator_add_ne_zero_iff L₁ L₂ _).mpr <|
      Or.inl ⟨(vadd_mem_flat_iff hp₀.1).mpr h1, mt (vadd_mem_flat_iff hp₀.2).mp h2⟩
  intro s hs
  have hmem_sup : s ∈ L₁.direction ⊔ L₂.direction := by
    have hcs : (indF L₁ + indF L₂) (p₀ + (u₁ + s)) ≠ 0 := by
      rw [← add_assoc, mem_transStabSubmodule_iff.mp hs]; exact hnz hu₁₁ hu₁_n
    rcases (flatIndicator_add_ne_zero_iff L₁ L₂ _).mp hcs with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact mem_sup_left ((show s = (u₁ + s) - u₁ by abel) ▸
        sub_mem ((vadd_mem_flat_iff hp₀.1).mp h1) hu₁₁)
    · exact mem_sup.mpr ⟨-u₁, neg_mem hu₁₁, u₁ + s, (vadd_mem_flat_iff hp₀.2).mp h2, by abel⟩
  rcases mem_sup.mp hmem_sup with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
  by_cases hv₂₁ : v₂ ∈ L₁.direction; · exact add_mem hv₁ hv₂₁
  · have step {u} (hu1 : u ∈ L₁.direction) (hu2 : u ∉ L₂.direction) : u + v₁ ∈ L₂.direction := by
      have hcs : (indF L₁ + indF L₂) (p₀ + (u + (v₁ + v₂))) ≠ 0 := by
        rw [← add_assoc, mem_transStabSubmodule_iff.mp hs]; exact hnz hu1 hu2
      rcases (flatIndicator_add_ne_zero_iff L₁ L₂ _).mp hcs with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact absurd ((show v₂ = (u + (v₁ + v₂)) - (u + v₁) by abel) ▸
          sub_mem ((vadd_mem_flat_iff hp₀.1).mp h1) (add_mem hu1 hv₁)) hv₂₁
      · exact (show u + v₁ = (u + (v₁ + v₂)) - v₂ by abel) ▸
          sub_mem ((vadd_mem_flat_iff hp₀.2).mp h2) hv₂
    have ha := step hu₁₁ hu₁_n; have hb := step hu₂₁ hu₂_n
    have hc := step (add_mem hu₁₁ hu₂₁) hu₁₂_n
    exact absurd ((show u₁ = (u₁ + v₁) - ((u₁ + v₁) + (u₂ + v₁) - (u₁ + u₂ + v₁)) by abel) ▸
      sub_mem ha (sub_mem (add_mem ha hb) hc)) hu₁_n

/-- `transStabSubmodule (χ(L₁) + χ(L₂)) = L₁.direction ⊓ L₂.direction`. -/
theorem transStabSubmodule_flatPair {m r : ℕ} (hrm2 : r + 2 ≤ m)
    {L₁ L₂ : AffineSubspace (ZMod 2) (Fin m → ZMod 2)}
    (hdim₁ : Module.finrank (ZMod 2) L₁.direction = m - r)
    (hdim₂ : Module.finrank (ZMod 2) L₂.direction = m - r)
    (hK : ((L₁ ⊓ L₂ : AffineSubspace (ZMod 2) (Fin m → ZMod 2)) :
      Set (Fin m → ZMod 2)).Nonempty)
    (hdimK : Module.finrank (ZMod 2) (L₁ ⊓ L₂).direction = m - r - 2) :
    transStabSubmodule (flatIndicator (ZMod 2) (L₁ : Set (Fin m → ZMod 2)) +
        flatIndicator (ZMod 2) (L₂ : Set (Fin m → ZMod 2))) = L₁.direction ⊓ L₂.direction := by
  refine le_antisymm (le_inf (transStab_flatPair_subset_left hdim₁ hK hdimK hrm2) ?_) ?_
  · rw [add_comm]; exact transStab_flatPair_subset_left hdim₂
      (by rcases hK with ⟨p, hp⟩; exact ⟨p, hp.2, hp.1⟩) (by rw [inf_comm]; exact hdimK) hrm2
  · rintro s ⟨hs1, hs2⟩; rw [mem_transStabSubmodule_iff]; intro x
    have hinv (L : F2Aff m) (ht : s ∈ L.direction) :
        flatIndicator (ZMod 2) (L : Set (F2Vec m)) (x + s) =
          flatIndicator (ZMod 2) (L : Set (F2Vec m)) x := by
      classical simp [flatIndicator_apply, show x + s ∈ L ↔ x ∈ L from by
        rw [add_comm]; exact ⟨fun h ↦ by simpa [vsub_eq_sub, add_comm, add_assoc] using
          AffineSubspace.vadd_mem_of_mem_direction (neg_mem ht) h,
          fun h ↦ AffineSubspace.vadd_mem_of_mem_direction ht h⟩]
    rw [Pi.add_apply, Pi.add_apply, hinv L₁ hs1, hinv L₂ hs2]

private lemma dir_le_suppAffineSpan_left {m r : ℕ} {L₁ L₂ : F2Aff m}
    (hdim₁ : Module.finrank (ZMod 2) L₁.direction = m - r)
    (hK : ((L₁ ⊓ L₂ : F2Aff m) : Set (F2Vec m)).Nonempty)
    (hdimK : Module.finrank (ZMod 2) (L₁ ⊓ L₂).direction = m - r - 2) (hrm2 : r + 2 ≤ m) :
    L₁.direction ≤ (suppAffineSpan (indF L₁ + indF L₂)).direction := by
  rcases hK with ⟨p₀, hp₀⟩
  have hinf_dim : Module.finrank (ZMod 2) ↥(L₁.direction ⊓ L₂.direction) = m - r - 2 :=
    (dir_inf_eq hp₀).symm ▸ hdimK
  have hc_mem {u} (hu1 : u ∈ L₁.direction) (hu2 : u ∉ L₂.direction) :
      p₀ + u ∈ suppAffineSpan (indF L₁ + indF L₂) :=
    subset_affineSpan (ZMod 2) _ (show p₀ + u ∈ {x | (indF L₁ + indF L₂) x ≠ 0} from
      (flatIndicator_add_ne_zero_iff L₁ L₂ _).mpr <|
        Or.inl ⟨(vadd_mem_flat_iff hp₀.1).mpr hu1, mt (vadd_mem_flat_iff hp₀.2).mp hu2⟩)
  intro v hv; by_cases hv2 : v ∈ L₂.direction
  · obtain ⟨w, hw1, hw2⟩ := exists_mem_notMem_of_finrank_lt
      (W := L₁.direction ⊓ L₂.direction) (U := L₁.direction) (by rw [hdim₁, hinf_dim]; omega)
    have hw_n : w ∉ L₂.direction := fun h ↦ hw2 ⟨hw1, h⟩
    simpa [vsub_eq_sub, add_assoc] using AffineSubspace.vsub_mem_direction
      (hc_mem (add_mem hw1 hv) fun h ↦
        hw_n ((show w = (w + v) - v by abel) ▸ sub_mem h hv2)) (hc_mem hw1 hw_n)
  · obtain ⟨w, hw1, hw_n, hvw_n⟩ := exists_pair_basis_step hdim₁ hinf_dim hrm2 hv hv2
    simpa [vsub_eq_sub, add_assoc] using AffineSubspace.vsub_mem_direction
      (hc_mem (add_mem hv hw1) hvw_n) (hc_mem hw1 hw_n)

/-- `(suppAffineSpan (χ(L₁) + χ(L₂))).direction = L₁.direction ⊔ L₂.direction`. -/
theorem direction_suppAffineSpan_flatPair {m r : ℕ} (hrm2 : r + 2 ≤ m)
    {L₁ L₂ : AffineSubspace (ZMod 2) (Fin m → ZMod 2)}
    (hdim₁ : Module.finrank (ZMod 2) L₁.direction = m - r)
    (hdim₂ : Module.finrank (ZMod 2) L₂.direction = m - r)
    (hK : ((L₁ ⊓ L₂ : AffineSubspace (ZMod 2) (Fin m → ZMod 2)) :
      Set (Fin m → ZMod 2)).Nonempty)
    (hdimK : Module.finrank (ZMod 2) (L₁ ⊓ L₂).direction = m - r - 2) :
    (suppAffineSpan (flatIndicator (ZMod 2) (L₁ : Set (Fin m → ZMod 2)) +
        flatIndicator (ZMod 2) (L₂ : Set (Fin m → ZMod 2)))).direction =
      L₁.direction ⊔ L₂.direction := by
  rcases hK with ⟨p₀, hp₀⟩
  refine le_antisymm ?_ (sup_le (dir_le_suppAffineSpan_left hdim₁ ⟨p₀, hp₀⟩ hdimK hrm2) ?_)
  · have hsub : {x | (indF L₁ + indF L₂) x ≠ 0} ⊆
        AffineSubspace.mk' p₀ (L₁.direction ⊔ L₂.direction) := fun x hx ↦ by
      rw [Set.mem_ofPred_eq, flatIndicator_add_ne_zero_iff] at hx
      change x - p₀ ∈ L₁.direction ⊔ L₂.direction
      exact hx.elim (fun ⟨h1, _⟩ ↦ mem_sup_left (by
          simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction h1 hp₀.1))
        (fun ⟨h2, _⟩ ↦ mem_sup_right (by
          simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction h2 hp₀.2))
    simpa [suppAffineSpan, AffineSubspace.direction_mk'] using
      AffineSubspace.direction_le (affineSpan_le.mpr hsub)
  · rw [add_comm]; exact dir_le_suppAffineSpan_left hdim₂ ⟨p₀, hp₀.2, hp₀.1⟩
      (by rw [inf_comm]; exact hdimK) hrm2

/-- Dimension of `smallDual c` and `bigDual c` for a flat pair. -/
theorem finrank_duals_flatPair {m r : ℕ} (hrm2 : r + 2 ≤ m)
    {L₁ L₂ : AffineSubspace (ZMod 2) (Fin m → ZMod 2)}
    (hdim₁ : Module.finrank (ZMod 2) L₁.direction = m - r)
    (hdim₂ : Module.finrank (ZMod 2) L₂.direction = m - r)
    (hK : ((L₁ ⊓ L₂ : AffineSubspace (ZMod 2) (Fin m → ZMod 2)) :
      Set (Fin m → ZMod 2)).Nonempty)
    (hdimK : Module.finrank (ZMod 2) (L₁ ⊓ L₂).direction = m - r - 2) :
    Module.finrank (ZMod 2) (smallDual (flatIndicator (ZMod 2) (L₁ : Set (Fin m → ZMod 2)) +
        flatIndicator (ZMod 2) (L₂ : Set (Fin m → ZMod 2)))) = r - 2 ∧
      Module.finrank (ZMod 2) (bigDual (flatIndicator (ZMod 2) (L₁ : Set (Fin m → ZMod 2)) +
        flatIndicator (ZMod 2) (L₂ : Set (Fin m → ZMod 2)))) = r + 2 := by
  rcases hK with ⟨p₀, hp₀⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq L₁.direction L₂.direction
  rw [← dir_inf_eq hp₀, hdimK, hdim₁, hdim₂] at hsup
  have hd₁ := Submodule.finrank_add_finrank_euclideanDual (L₁.direction ⊔ L₂.direction)
  have hd₂ := Submodule.finrank_add_finrank_euclideanDual (L₁ ⊓ L₂).direction
  rw [Fintype.card_fin] at hd₁; rw [hdimK, Fintype.card_fin] at hd₂
  rw [smallDual, bigDual,
    direction_suppAffineSpan_flatPair hrm2 hdim₁ hdim₂ ⟨p₀, hp₀⟩ hdimK,
    transStabSubmodule_flatPair hrm2 hdim₁ hdim₂ ⟨p₀, hp₀⟩ hdimK, ← dir_inf_eq hp₀]
  exact ⟨by omega, by omega⟩

/-- Coordinate subspace `span {Pi.single j 1 | j ∈ S}` inside `Fin m → ZMod 2`. -/
def coordSpan {m : ℕ} (S : Finset (Fin m)) : Submodule (ZMod 2) (Fin m → ZMod 2) :=
  span (ZMod 2) ((fun j : Fin m ↦ (Pi.single j 1 : Fin m → ZMod 2)) '' (S : Set (Fin m)))

/-- Definitional formula for `coordSpan`. -/
theorem coordSpan_def {m : ℕ} (S : Finset (Fin m)) :
    coordSpan S = span (ZMod 2)
      ((fun j : Fin m ↦ (Pi.single j 1 : Fin m → ZMod 2)) '' (S : Set (Fin m))) := (rfl)

@[simp] theorem mem_coordSpan_iff {m : ℕ} {S : Finset (Fin m)} {v : Fin m → ZMod 2} :
    v ∈ coordSpan S ↔ ∀ j ∉ S, v j = 0 := by
  classical refine ⟨fun hv ↦ span_induction (fun _ ⟨i, hi, heq⟩ j hj ↦ heq ▸
    Pi.single_eq_of_ne (ne_of_mem_of_not_mem hi hj).symm 1) (by simp)
    (fun _ _ _ _ ha hb j hj ↦ by simp [ha j hj, hb j hj])
    (fun _ _ _ ha j hj ↦ by simp [ha j hj]) hv, fun hv ↦ ?_⟩
  rw [show v = ∑ j ∈ S, v j • (Pi.single j 1 : F2Vec m) from funext fun i ↦ by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; by_cases hi : i ∈ S
    · rw [sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji.symm]) (absurd hi ·)]; simp
    · rw [hv i hi, sum_eq_zero fun j hj ↦ by
        simp [Pi.single_eq_of_ne (ne_of_mem_of_not_mem hj hi).symm]]]
  exact Submodule.sum_mem _ fun j hj ↦ smul_mem _ _ (subset_span ⟨j, hj, rfl⟩)

@[simp] theorem finrank_coordSpan {m : ℕ} (S : Finset (Fin m)) :
    Module.finrank (ZMod 2) (coordSpan S) = S.card := by
  classical let e : coordSpan S ≃ₗ[ZMod 2] (S → ZMod 2) :=
    { toFun := fun v j ↦ v.1 j.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun g ↦ ⟨fun j ↦ if hj : j ∈ S then g ⟨j, hj⟩ else 0,
        mem_coordSpan_iff.mpr fun j hj ↦ by simp [hj]⟩
      left_inv := fun v ↦ Subtype.ext <| funext fun j ↦ by
        by_cases hj : j ∈ S <;> simp [hj, mem_coordSpan_iff.mp v.2 j]
      right_inv := fun g ↦ funext fun j ↦ by simp [j.2] }
  rw [LinearEquiv.finrank_eq e, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

@[simp] theorem euclideanDual_coordSpan {m : ℕ} (S : Finset (Fin m)) :
    Submodule.euclideanDual (coordSpan S) = (coordOneFlat S).direction := by
  classical rw [coordSpan]; ext v
  rw [mem_euclideanDual_span, ← AffineSubspace.vadd_mem_iff_mem_direction _
    (show (1 : F2Vec m) ∈ coordOneFlat S from fun _ _ ↦ rfl), mem_coordOneFlat_iff]
  refine ⟨fun hv j hj ↦ by simpa [dotProduct, Pi.single_apply] using hv ⟨j, hj, rfl⟩,
    fun hv _ ⟨j, hj, heq⟩ ↦ by
      have hvj : v j = 0 := by simpa [zmod_two_add_zero_iff] using hv j hj
      subst heq; simp [dotProduct, Pi.single_apply, hvj]⟩

private lemma coordOneFlat_pair_aux {m r : ℕ} (hr : 2 ≤ r) {f g : Finset (Fin m)}
    (hf : f.card = r) (hg : g.card = r) (hint : (f ∩ g).card = r - 2) :
    r + 2 ≤ m ∧ ((coordOneFlat f ⊓ coordOneFlat g : F2Aff m) : Set (F2Vec m)).Nonempty ∧
      Module.finrank (ZMod 2) (coordOneFlat f ⊓ coordOneFlat g).direction = m - r - 2 := by
  have hunion : (f ∪ g).card = r + 2 := by have := card_union_add_card_inter f g; omega
  have hinf : coordOneFlat f ⊓ coordOneFlat g = coordOneFlat (f ∪ g) := by
    ext x; simp only [AffineSubspace.mem_inf_iff, mem_coordOneFlat_iff, mem_union]
    exact ⟨fun ⟨h1, h2⟩ _ hj ↦ hj.elim (h1 _) (h2 _),
      fun h ↦ ⟨fun _ hj ↦ h _ (Or.inl hj), fun _ hj ↦ h _ (Or.inr hj)⟩⟩
  refine ⟨hunion ▸ (by simpa using card_le_univ (f ∪ g)), ⟨1, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
    by rw [hinf, finrank_direction_coordOneFlat, hunion]; omega⟩

/-- Sum of two `monomialEval` words with `|f| = |g| = r` and `|f ∩ g| = r - 2` lies in
`reedMullerCode (ZMod 2) (r : ℤ) m` and has double weight `3 * 2 ^ (m - r)`. -/
theorem pair_mem_and_two_mul_wt {m r : ℕ} (hr : 2 ≤ r) {f g : Finset (Fin m)}
    (hf : f.card = r) (hg : g.card = r) (hint : (f ∩ g).card = r - 2) :
    (monomialEval f + monomialEval g) ∈ reedMullerCode (ZMod 2) (r : ℤ) m ∧
      2 * hammingNorm (monomialEval f + monomialEval g) = 3 * 2 ^ (m - r) := by
  obtain ⟨hrm2, hK, hdimK⟩ := coordOneFlat_pair_aux hr hf hg hint
  exact (mem_reedMullerCode_and_two_mul_hammingNorm_eq_iff (r := r) (m := m) (by omega) (by omega)
    (monomialEval f + monomialEval g)).mpr ⟨hr, hrm2, coordOneFlat f, coordOneFlat g,
      coordAffineSubspace_nonempty _ _, by simp [hf], coordAffineSubspace_nonempty _ _,
      by simp [hg], hK, hdimK, by rw [monomialEval_eq_flatIndicator_coordOneFlat,
        monomialEval_eq_flatIndicator_coordOneFlat]⟩

/-- `smallDual (ev f + ev g) = coordSpan (f ∩ g)` and `bigDual (ev f + ev g) = coordSpan (f ∪ g)`.
-/
theorem duals_monomialEval_add {m r : ℕ} (hr : 2 ≤ r) {f g : Finset (Fin m)}
    (hf : f.card = r) (hg : g.card = r) (hint : (f ∩ g).card = r - 2) :
    smallDual (monomialEval f + monomialEval g) = coordSpan (f ∩ g) ∧
      bigDual (monomialEval f + monomialEval g) = coordSpan (f ∪ g) := by
  obtain ⟨hrm2, hK, hdimK⟩ := coordOneFlat_pair_aux hr hf hg hint
  have hinf_sp : coordSpan f ⊓ coordSpan g = coordSpan (f ∩ g) := by
    ext v; simp only [Submodule.mem_inf, mem_coordSpan_iff, mem_inter, not_and_or]
    exact ⟨fun ⟨h1, h2⟩ _ hj ↦ hj.elim (h1 _) (h2 _),
      fun h ↦ ⟨fun _ hj ↦ h _ (Or.inl hj), fun _ hj ↦ h _ (Or.inr hj)⟩⟩
  have hsup_sp : coordSpan f ⊔ coordSpan g = coordSpan (f ∪ g) := by
    apply euclideanDual_injective
    rw [euclideanDual_sup, euclideanDual_coordSpan, euclideanDual_coordSpan,
      euclideanDual_coordSpan]
    ext v; simp only [Submodule.mem_inf, ← AffineSubspace.vadd_mem_iff_mem_direction _
      (show (1 : F2Vec m) ∈ coordOneFlat _ from fun _ _ ↦ rfl), mem_coordOneFlat_iff, mem_union]
    exact ⟨fun ⟨h1, h2⟩ _ hj ↦ hj.elim (h1 _) (h2 _),
      fun h ↦ ⟨fun _ hj ↦ h _ (Or.inl hj), fun _ hj ↦ h _ (Or.inr hj)⟩⟩
  rw [monomialEval_eq_flatIndicator_coordOneFlat, monomialEval_eq_flatIndicator_coordOneFlat]
  exact ⟨by rw [smallDual, direction_suppAffineSpan_flatPair hrm2 (by simp [hf]) (by simp [hg])
      hK hdimK, ← euclideanDual_coordSpan f, ← euclideanDual_coordSpan g, ← euclideanDual_inf,
      euclideanDual_euclideanDual, hinf_sp],
    by rw [bigDual, transStabSubmodule_flatPair hrm2 (by simp [hf]) (by simp [hg]) hK hdimK,
      ← euclideanDual_coordSpan f, ← euclideanDual_coordSpan g, ← euclideanDual_sup,
      euclideanDual_euclideanDual, hsup_sp]⟩

/-- Trailing pivot column finset of `W ≤ (Fin m → ZMod 2)`. -/
def trailingPivotFinset {m : ℕ} (W : Submodule (ZMod 2) (Fin m → ZMod 2)) : Finset (Fin m) := by
  classical exact Finset.univ.filter fun c ↦ ∃ w ∈ W, (∀ j, c < j → w j = 0) ∧ w c ≠ 0

@[simp] theorem mem_trailingPivotFinset_iff {m : ℕ} {W : Submodule (ZMod 2) (Fin m → ZMod 2)}
    {c : Fin m} : c ∈ trailingPivotFinset W ↔ ∃ w ∈ W, (∀ j, c < j → w j = 0) ∧ w c ≠ 0 := by
  classical simp [trailingPivotFinset]

/-- `trailingPivotFinset` is monotone with respect to submodule inclusion. -/
theorem trailingPivotFinset_mono {m : ℕ} {W₁ W₂ : Submodule (ZMod 2) (Fin m → ZMod 2)}
    (h : W₁ ≤ W₂) : trailingPivotFinset W₁ ⊆ trailingPivotFinset W₂ := fun _ hc ↦
  let ⟨w, hw, htr⟩ := mem_trailingPivotFinset_iff.mp hc
  mem_trailingPivotFinset_iff.mpr ⟨w, h hw, htr⟩

@[simp] theorem trailingPivotFinset_coordSpan {m : ℕ} (S : Finset (Fin m)) :
    trailingPivotFinset (coordSpan S) = S := by
  classical ext c; rw [mem_trailingPivotFinset_iff]
  refine ⟨fun ⟨w, hw, _, hwc⟩ ↦ by_contra fun hnc ↦ hwc (mem_coordSpan_iff.mp hw c hnc),
    fun hc ↦ ⟨Pi.single c 1, mem_coordSpan_iff.mpr fun j hj ↦
      Pi.single_eq_of_ne (fun h ↦ by subst h; exact hj hc) 1,
      fun j hj ↦ Pi.single_eq_of_ne (ne_of_gt hj) 1, by simp⟩⟩

/-- Any vector in `W` vanishing on `trailingPivotFinset W` is zero. -/
theorem eq_zero_of_mem_eq_zero_on_pivots {m : ℕ}
    {W : Submodule (ZMod 2) (Fin m → ZMod 2)} {w : Fin m → ZMod 2} (hw : w ∈ W)
    (hz : ∀ c ∈ trailingPivotFinset W, w c = 0) : w = 0 := by
  classical by_contra hne
  have hne_s : (univ.filter fun j : Fin m ↦ w j ≠ 0).Nonempty :=
    let ⟨j, hj⟩ := Function.ne_iff.mp hne; ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
  let c := (univ.filter fun j : Fin m ↦ w j ≠ 0).max' hne_s
  have hc := (mem_filter.mp (max'_mem _ hne_s)).2
  exact hc (hz c (mem_trailingPivotFinset_iff.mpr ⟨w, hw, fun j hj ↦ by_contra fun hj0 ↦
    lt_irrefl c (hj.trans_le (le_max' _ j (mem_filter.mpr ⟨mem_univ j, hj0⟩))), hc⟩))
private lemma isTrailingEntry_mulVec_of_upperTriangular {m : ℕ}
    {B : Matrix (Fin m) (Fin m) (ZMod 2)}
    (hB0 : ∀ i j : Fin m, j < i → B i j = 0) (hB1 : ∀ i : Fin m, B i i = 1)
    {w : F2Vec m} {c : Fin m} (hc : (∀ j, c < j → w j = 0) ∧ w c ≠ 0) :
    (∀ j, c < j → (B *ᵥ w) j = 0) ∧ (B *ᵥ w) c ≠ 0 := by
  dsimp only [mulVec, dotProduct]
  refine ⟨fun j hj ↦ sum_eq_zero fun k _ ↦ (lt_or_ge k j).elim
    (fun h ↦ by rw [hB0 j k h, zero_mul]) (fun h ↦ by rw [hc.1 k (hj.trans_le h), mul_zero]), ?_⟩
  rw [sum_eq_single c (fun k _ hkc ↦ (lt_or_gt_of_ne hkc).elim
      (fun h ↦ by rw [hB0 c k h, zero_mul]) (fun h ↦ by rw [hc.1 k h, mul_zero]))
      (fun h ↦ absurd (mem_univ c) h), hB1 c, one_mul]
  exact hc.2

/-- Unit upper-triangular `Matrix.mulVecLin` preserves `trailingPivotFinset`. -/
theorem trailingPivotFinset_map_mulVecLin {m : ℕ}
    {σ : affineGeneralLinearGroup m (ZMod 2)} (hσ : σ ∈ lowerTriangularAffineSubgroup m)
    (W : Submodule (ZMod 2) (Fin m → ZMod 2)) :
    trailingPivotFinset (W.map (aglLinearPartHom σ).val.mulVecLin) = trailingPivotFinset W := by
  obtain ⟨hB0, hB1⟩ := mem_lowerTriangularAffineSubgroup_iff.mp hσ
  obtain ⟨hBi0, hBi1⟩ := mem_lowerTriangularAffineSubgroup_iff.mp (inv_mem hσ)
  ext c; simp only [mem_trailingPivotFinset_iff, Submodule.mem_map, mulVecLin_apply]
  refine ⟨fun ⟨v, ⟨w, hw, hvw⟩, hc⟩ ↦ ⟨w, hw, ?_⟩, fun ⟨w, hw, hc⟩ ↦ ⟨_, ⟨w, hw, rfl⟩,
    isTrailingEntry_mulVec_of_upperTriangular hB0 hB1 hc⟩⟩
  have hw_eq : w = (aglLinearPartHom σ⁻¹).val *ᵥ v := by
    rw [← hvw, mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
      Units.val_one, one_mulVec]
  exact hw_eq ▸ isTrailingEntry_mulVec_of_upperTriangular hBi0 hBi1 hc

private lemma exists_trailingMatrix_of_submodule {m : ℕ} (W : F2Sub m) :
    ∃ (B : Matrix (Fin (Module.finrank (ZMod 2) W)) (Fin m) (ZMod 2))
      (p : Fin (Module.finrank (ZMod 2) W) → Fin m),
      PaperLib.Matrix.IsTrailingReducedRowEchelon B ∧ StrictMono p ∧
        (∀ i, PaperLib.Matrix.IsTrailingEntry B i (p i)) ∧
        span (ZMod 2) (Set.range B) = W ∧ trailingPivotFinset W = univ.image p := by
  obtain ⟨B, ⟨⟨hB, hB0⟩, hspan⟩, -⟩ :=
    PaperLib.Submodule.existsUnique_isTrailingReducedRowEchelon_of_finrank_eq (W := W) rfl
  obtain ⟨p, ⟨hmono, hp⟩, -⟩ :=
    hB.isTrailingRowEchelon.existsUnique_strictMono_isTrailingEntry hB0
  have hBrev :=
    PaperLib.Matrix.isTrailingReducedRowEchelon_iff_isReducedRowEchelon_revRowCol.mp hB
  let e : F2Vec m ≃ₗ[ZMod 2] F2Vec m := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) Fin.revPerm
  have hspan_rev :
      span (ZMod 2) (Set.range (PaperLib.Matrix.revRowCol B)) = W.map e.toLinearMap := by
    conv_rhs => rw [← hspan]
    rw [Submodule.map_span]; congr 1; ext v
    simp only [Set.mem_image, LinearEquiv.coe_coe, e, LinearEquiv.funCongrLeft_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨B i.rev, ⟨i.rev, rfl⟩, hi ▸ funext fun j ↦ by simp⟩,
      fun ⟨_, ⟨i, rfl⟩, h⟩ ↦ ⟨i.rev, h ▸ funext fun j ↦ by simp⟩⟩
  have hlead : ∀ i, (PaperLib.Matrix.revRowCol B).IsLeadingEntry i (p i.rev).rev := fun i ↦ by
    simpa using PaperLib.Matrix.isTrailingEntry_iff_isLeadingEntry_revRowCol.mp (hp i.rev)
  refine ⟨B, p, hB, hmono, hp, hspan, ?_⟩
  ext c; rw [mem_trailingPivotFinset_iff, mem_image]
  refine ⟨fun ⟨w, hw, hlt, hwc⟩ ↦ ?_, fun ⟨i, _, hi⟩ ↦
    ⟨B i, hspan ▸ subset_span (Set.mem_range_self i),
      hi ▸ (PaperLib.Matrix.isTrailingEntry_def B i (p i) ▸ hp i)⟩⟩
  obtain ⟨i, hi⟩ := (PaperLib.Matrix.IsReducedRowEchelon.exists_mem_span_range_leading_iff
    hBrev hlead c.rev).mp ⟨e w, hspan_rev ▸ mem_map_of_mem hw, fun j hj ↦ by
      simpa [e] using hlt j.rev (by simpa using Fin.rev_lt_rev.mpr hj), by simpa [e] using hwc⟩
  exact ⟨i.rev, mem_univ _, by simpa using congrArg Fin.rev hi⟩

/-- `(trailingPivotFinset W).card = Module.finrank (ZMod 2) W`. -/
theorem card_trailingPivotFinset {m : ℕ} (W : Submodule (ZMod 2) (Fin m → ZMod 2)) :
    (trailingPivotFinset W).card = Module.finrank (ZMod 2) W := by
  obtain ⟨_, p, _, hmono, _, _, himg⟩ := exists_trailingMatrix_of_submodule W
  rw [himg, card_image_of_injective _ hmono.injective, card_univ, Fintype.card_fin]

/-- Canonical trailing reduced row-echelon basis vectors of `W` indexed by `trailingPivotFinset W`.
-/
theorem exists_trailingBasis_of_submodule {m : ℕ} (W : Submodule (ZMod 2) (Fin m → ZMod 2)) :
    ∃ u : trailingPivotFinset W → (Fin m → ZMod 2),
      (∀ c, u c ∈ W) ∧ (∀ c j, c.1 < j → u c j = 0) ∧ (∀ c, u c c.1 = 1) ∧
        (∀ c c', c' ≠ c → u c c'.1 = 0) ∧ Submodule.span (ZMod 2) (Set.range u) = W := by
  classical
  obtain ⟨B, p, hB, hmono, hp, hspan, himg⟩ := exists_trailingMatrix_of_submodule W
  let idx (c : trailingPivotFinset W) :=
    Classical.choose (mem_image.mp (by rw [← himg]; exact c.2))
  have hidx (c : trailingPivotFinset W) : p (idx c) = c.1 :=
    (Classical.choose_spec (mem_image.mp (by rw [← himg]; exact c.2))).2
  refine ⟨fun c ↦ B (idx c), fun c ↦ hspan.le (subset_span (Set.mem_range_self (idx c))),
    fun c j hj ↦ (PaperLib.Matrix.isTrailingEntry_def B (idx c) (p (idx c)) ▸ hp (idx c)).1 j
      (hidx c ▸ hj),
    fun c ↦ hidx c ▸ hB.eq_one (hp (idx c)), fun c c' hne ↦ by
      simpa [hidx c'] using hB.eq_zero_of_ne_of_isTrailingEntry
        (fun h ↦ hne (Subtype.ext ((hidx c').symm.trans ((congrArg p h).symm.trans (hidx c)))))
        (hp (idx c')), ?_⟩
  rw [show Set.range (fun c : trailingPivotFinset W ↦ B (idx c)) = Set.range B from by
    ext v; exact ⟨fun ⟨c, hc⟩ ↦ ⟨idx c, hc⟩, fun ⟨i, hi⟩ ↦
      let c : trailingPivotFinset W := ⟨p i, himg ▸ mem_image_of_mem p (mem_univ i)⟩
      ⟨c, by simpa [hmono.injective (hidx c)] using hi⟩⟩, hspan]

/-- Invertible unit in `GL (Fin m) (ZMod 2)` formed by a unit upper-triangular matrix. -/
def upperTriangularGL {m : ℕ} (B : Matrix (Fin m) (Fin m) (ZMod 2))
    (hB0 : ∀ i j : Fin m, j < i → B i j = 0) (hB1 : ∀ i : Fin m, B i i = 1) :
    GL (Fin m) (ZMod 2) :=
  nonsingInvUnit B (by
    rw [det_of_isUpperTriangular (fun i j hij ↦ hB0 i j hij), prod_eq_one fun i _ ↦ hB1 i]
    exact isUnit_one)

/-- Underlying matrix of `upperTriangularGL B hB0 hB1` equals `B`. -/
@[simp] theorem upperTriangularGL_val {m : ℕ} (B : Matrix (Fin m) (Fin m) (ZMod 2))
    (hB0 : ∀ i j : Fin m, j < i → B i j = 0) (hB1 : ∀ i : Fin m, B i i = 1) :
    (upperTriangularGL B hB0 hB1).val = B := rfl

/-- A unit upper-triangular matrix induces an element of `lowerTriangularAffineSubgroup m`. -/
theorem upperTriangularGL_mem_lta {m : ℕ} (B : Matrix (Fin m) (Fin m) (ZMod 2))
    (hB0 : ∀ i j : Fin m, j < i → B i j = 0) (hB1 : ∀ i : Fin m, B i i = 1) :
    glToAGLHom (upperTriangularGL B hB0 hB1) ∈ lowerTriangularAffineSubgroup m :=
  mem_lowerTriangularAffineSubgroup_iff.mpr
    ⟨fun i j hij ↦ by simp [upperTriangularGL_val, hB0 i j hij],
     fun i ↦ by simp [upperTriangularGL_val, hB1 i]⟩

end IntrinsicSubspaces

/-! ### 3. Monomial coefficients, colex maxima, and orbit disjointness -/

section ColexAndDisjointness

/-- Binary Möbius coefficient of square-free monomial `S` in a word `c`. -/
def monomialCoeff {m : ℕ} (c : (Fin m → ZMod 2) → ZMod 2) (S : Finset (Fin m)) : ZMod 2 :=
  c ⬝ᵥ flatIndicator (ZMod 2) (coordZeroFlat (Finset.univ \ S) : Set (Fin m → ZMod 2))

/-- Definitional formula for `monomialCoeff`. -/
theorem monomialCoeff_def {m : ℕ} (c : (Fin m → ZMod 2) → ZMod 2) (S : Finset (Fin m)) :
    monomialCoeff c S =
      c ⬝ᵥ flatIndicator (ZMod 2) (coordZeroFlat (Finset.univ \ S) : Set (Fin m → ZMod 2)) :=
  (rfl)

@[simp] theorem monomialCoeff_zero {m : ℕ} (S : Finset (Fin m)) :
    monomialCoeff (0 : (Fin m → ZMod 2) → ZMod 2) S = 0 := by simp [monomialCoeff]

@[simp] theorem monomialCoeff_add {m : ℕ} (c d : (Fin m → ZMod 2) → ZMod 2)
    (S : Finset (Fin m)) : monomialCoeff (c + d) S = monomialCoeff c S + monomialCoeff d S := by
  simp [monomialCoeff, add_dotProduct]

@[simp] theorem monomialCoeff_smul {m : ℕ} (a : ZMod 2) (c : (Fin m → ZMod 2) → ZMod 2)
    (S : Finset (Fin m)) : monomialCoeff (a • c) S = a * monomialCoeff c S := by
  simp [monomialCoeff, smul_dotProduct]

/-- Finite sum linearity of `monomialCoeff`. -/
@[simp] theorem monomialCoeff_sum {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin m → ZMod 2) → ZMod 2) (S : Finset (Fin m)) :
    monomialCoeff (∑ i ∈ s, f i) S = ∑ i ∈ s, monomialCoeff (f i) S := by
  simp [monomialCoeff, sum_dotProduct]

/-- Biorthogonality of `monomialCoeff` against `monomialEval`. -/
@[simp] theorem monomialCoeff_monomialEval {m : ℕ} (T S : Finset (Fin m)) :
    monomialCoeff (monomialEval T) S = if T = S then 1 else 0 := by
  rw [monomialCoeff, monomialEval_eq_monomialFun, dotProduct_monomialFun_coordZeroFlat]
  have hiff : (Disjoint T (univ \ S) ∧ T ∪ (univ \ S) = univ) ↔ T = S :=
    ⟨fun ⟨hd, hu⟩ ↦ Finset.ext fun j ↦ ⟨fun hj ↦ by_contra fun hjS ↦
      disjoint_left.mp hd hj (mem_sdiff.mpr ⟨mem_univ j, hjS⟩),
      fun hj ↦ (mem_union.mp ((Finset.ext_iff.mp hu j).mpr (mem_univ j))).elim id
        fun h ↦ absurd hj (mem_sdiff.mp h).2⟩,
      fun h ↦ h ▸ ⟨disjoint_sdiff_self_right, by ext; simp⟩⟩
  by_cases h : T = S <;> [rw [ite_eq_left (hiff.mpr h), ite_eq_left h];
    rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]]

private lemma linearComb_eq_univ_sum {m : ℕ} (a : Finset (Fin m) →₀ ZMod 2) :
    (Finsupp.linearCombination (ZMod 2) monomialEval) a = ∑ S, a S • monomialEval S :=
  Finset.sum_subset (Finset.subset_univ _) fun S _ hS ↦ by simp [Finsupp.notMem_support_iff.mp hS]
private lemma monomialCoeff_sum_smul {m : ℕ} (a : Finset (Fin m) → ZMod 2) (S : Finset (Fin m)) :
    monomialCoeff (∑ T : Finset (Fin m), a T • monomialEval T) S = a S := by
  rw [monomialCoeff, sum_dotProduct]; simp_rw [smul_dotProduct, smul_eq_mul]
  change ∑ T : Finset (Fin m), a T * monomialCoeff (monomialEval T) S = a S; simp

/-- Canonical expansion of every binary word `c` in the `monomialEval` basis. -/
theorem eq_sum_monomialCoeff_smul {m : ℕ} (c : (Fin m → ZMod 2) → ZMod 2) :
    c = ∑ S : Finset (Fin m), monomialCoeff c S • monomialEval S := by
  have htop : monomialCode (Finset.univ : Finset (Finset (Fin m))) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [finrank_monomialCode, card_univ, Fintype.card_finset, Fintype.card_fin,
        Module.finrank_fintype_fun_eq_card, Fintype.card_fun, ZMod.card, Fintype.card_fin])
  have hmem : c ∈ monomialCode (Finset.univ : Finset (Finset (Fin m))) := htop ▸ trivial
  rw [monomialCode_def, Finsupp.mem_span_image_iff_linearCombination] at hmem
  rcases hmem with ⟨a, _, rfl⟩; rw [linearComb_eq_univ_sum]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [monomialCoeff_sum_smul]

/-- Membership in `monomialCode I` via vanishing of `monomialCoeff` outside `I`. -/
theorem mem_monomialCode_iff_monomialCoeff {m : ℕ} {I : Finset (Finset (Fin m))}
    {c : (Fin m → ZMod 2) → ZMod 2} : c ∈ monomialCode I ↔ ∀ S, monomialCoeff c S ≠ 0 → S ∈ I := by
  refine ⟨fun hc S hS ↦ ?_, fun h ↦ ?_⟩
  · rw [monomialCode_def, Finsupp.mem_span_image_iff_linearCombination] at hc
    rcases hc with ⟨a, ha, rfl⟩; rw [linearComb_eq_univ_sum, monomialCoeff_sum_smul] at hS
    exact ha (Finsupp.mem_support_iff.mpr hS)
  · rw [eq_sum_monomialCoeff_smul c]; exact Submodule.sum_mem _ fun S _ ↦ by
      by_cases hS : monomialCoeff c S = 0 <;>
        [simp [hS]; exact Submodule.smul_mem _ _ (monomialEval_mem_monomialCode_iff.mpr (h S hS))]

/-- Membership in `reedMullerCode (ZMod 2) (r : ℤ) m` via `monomialCoeff`. -/
theorem mem_reedMullerCode_iff_monomialCoeff {m r : ℕ} {c : (Fin m → ZMod 2) → ZMod 2} :
    c ∈ reedMullerCode (ZMod 2) (r : ℤ) m ↔ ∀ S, monomialCoeff c S ≠ 0 → S.card ≤ r := by
  rw [← monomialCode_filter_card_le_eq_reedMullerCode m r, mem_monomialCode_iff_monomialCoeff]
  simp only [Finset.mem_filter, mem_univ, true_and]

private lemma sum_two_pow_Iio {m : ℕ} (t : Fin m) : ∑ j ∈ Iio t, 2 ^ (j : ℕ) < 2 ^ (t : ℕ) := by
  have himg : (Iio t).image Fin.val = range t.1 := by
    ext k; simp only [mem_image, mem_Iio, mem_range]
    exact ⟨fun ⟨j, hj, hk⟩ ↦ hk ▸ Fin.lt_def.mp hj, fun hk ↦ ⟨⟨k, lt_trans hk t.2⟩, hk, rfl⟩⟩
  have hsum : ∑ j ∈ Iio t, 2 ^ (j : ℕ) = ∑ k ∈ range t.1, 2 ^ k := by
    rw [← himg, sum_image (fun _ _ _ _ h ↦ Fin.ext h)]
  rw [hsum]; induction t.1 with | zero => simp | succ n ih => rw [sum_range_succ, pow_succ']; omega

/-- Strict colex monotonicity under `monomialShiftLE` and `monomialRelLE` for distinct sets. -/
theorem monomialToNat_lt_of_monomialRelLE_ne {m : ℕ} {S T : Finset (Fin m)}
    (hrel : monomialRelLE S T) (hne : S ≠ T) : (monomialToNat S).1 < (monomialToNat T).1 := by
  have hshift : ∀ {A B : Finset (Fin m)}, monomialShiftLE A B → A ≠ B →
      (monomialToNat A).1 < (monomialToNat B).1 := fun {A B} hsh hAB ↦ by
    obtain ⟨hcard, hkLE⟩ := monomialShiftLE_iff_orderEmb.mp hsh
    let a := A.orderEmbOfFin rfl; let b := B.orderEmbOfFin hcard.symm
    let D : Finset (Fin A.card) := univ.filter fun k ↦ a k < b k
    have hD : D.Nonempty := by_contra fun hemp ↦ hAB <| by
      rw [not_nonempty_iff_eq_empty] at hemp
      have heq (k) : a k = b k := le_antisymm (hkLE k) (le_of_not_gt fun h ↦ by
        have hkD : k ∈ D := mem_filter.mpr ⟨mem_univ _, h⟩; rw [hemp] at hkD; simp at hkD)
      ext x; rw [← mem_coe, ← range_orderEmbOfFin A rfl, ← mem_coe,
        ← range_orderEmbOfFin B hcard.symm]; exact exists_congr fun k ↦ by rw [heq k]
    let k₀ := D.max' hD; have hk₀ : a k₀ < b k₀ := (mem_filter.mp (D.max'_mem hD)).2
    have hsum_emb (X : Finset (Fin m)) (hx : X.card = A.card) :
        (monomialToNat X).1 = ∑ k : Fin A.card, 2 ^ ((X.orderEmbOfFin hx k : Fin m) : ℕ) := by
      rw [monomialToNat_val, ← sum_coe_sort X (fun j ↦ 2 ^ (j : ℕ))]
      exact (Fintype.sum_equiv (X.orderIsoOfFin hx).toEquiv _ _ fun _ ↦ rfl).symm
    let L := univ.filter (· ≤ k₀); let R := univ.filter (k₀ < ·)
    have hpart (f : Fin A.card → ℕ) : ∑ k, f k = (∑ k ∈ L, f k) + ∑ k ∈ R, f k := by
      rw [← sum_filter_add_sum_filter_not univ (· ≤ k₀)]
      congr 1; exact sum_congr (by ext k; simp [R]) fun _ _ ↦ rfl
    have hR : ∑ k ∈ R, 2 ^ (a k : ℕ) = ∑ k ∈ R, 2 ^ (b k : ℕ) := sum_congr rfl fun k hk ↦ by
      rw [le_antisymm (hkLE k) (le_of_not_gt fun h ↦ lt_irrefl k₀ ((mem_filter.mp hk).2.trans_le
        (D.le_max' k (mem_filter.mpr ⟨mem_univ _, h⟩))))]
    have hL1 : ∑ k ∈ L, 2 ^ (a k : ℕ) ≤ ∑ j ∈ Iio (b k₀), 2 ^ (j : ℕ) := by
      rw [← sum_image (f := fun j : Fin m ↦ 2 ^ (j : ℕ)) (fun _ _ _ _ h ↦ a.injective h)]
      exact sum_le_sum_of_subset fun j hj ↦ let ⟨k, hkL, hkj⟩ := mem_image.mp hj
        hkj ▸ mem_Iio.mpr (lt_of_le_of_lt (a.monotone (mem_filter.mp hkL).2) hk₀)
    have hL2 : 2 ^ (b k₀ : ℕ) ≤ ∑ k ∈ L, 2 ^ (b k : ℕ) := single_le_sum
      (f := fun k ↦ 2 ^ (b k : ℕ)) (fun _ _ ↦ Nat.zero_le _) (mem_filter.mpr ⟨mem_univ _, le_rfl⟩)
    have hL := (hL1.trans_lt (sum_two_pow_Iio (b k₀))).trans_le hL2
    rw [hsum_emb A rfl, hsum_emb B hcard.symm, hpart (fun k ↦ 2 ^ (a k : ℕ)),
      hpart (fun k ↦ 2 ^ (b k : ℕ))]; omega
  rcases hrel with ⟨Tstar, hsh, hsub⟩
  by_cases hST : S = Tstar
  · subst hST; obtain ⟨x, hxT, hxS⟩ :=
      exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    exact sum_lt_sum_of_subset hsub hxT hxS (by positivity) (fun _ _ _ ↦ Nat.zero_le _)
  · exact (hshift hsh hST).trans_le (sum_le_sum_of_subset hsub)

/-- Lower-triangular affine action on `monomialEval S` has zero coefficient on any monomial `T`
with `¬ monomialRelLE T S`. -/
theorem monomialCoeff_aglFuncRep_monomialEval_eq_zero {m : ℕ}
    {σ : affineGeneralLinearGroup m (ZMod 2)} (hσ : σ ∈ lowerTriangularAffineSubgroup m)
    {S T : Finset (Fin m)} (hnot : ¬ monomialRelLE T S) :
    monomialCoeff (aglFuncRep (ZMod 2) m σ (monomialEval S)) T = 0 := by
  classical
  let I₁ : Finset (Finset (Fin m)) := univ.filter (monomialRelLE · S)
  have hdec₁ : IsDecreasingMonomialSet I₁ := fun _ _ ha hba ↦
    mem_filter.mpr ⟨mem_univ _, monomialRelLE_trans hba (mem_filter.mp ha).2⟩
  have hmem := aglFuncRep_monomialEval_mem_monomialCode hdec₁
    (mem_filter.mpr ⟨mem_univ _, monomialRelLE_refl S⟩) hσ
  by_contra hnz; exact hnot (mem_filter.mp ((mem_monomialCode_iff_monomialCoeff.mp hmem) T hnz)).2

@[simp] theorem monomialCoeff_aglFuncRep_monomialEval_self {m : ℕ}
    {σ : affineGeneralLinearGroup m (ZMod 2)} (hσ : σ ∈ lowerTriangularAffineSubgroup m)
    (S : Finset (Fin m)) :
    monomialCoeff (aglFuncRep (ZMod 2) m σ (monomialEval S)) S = 1 := by
  classical
  let I₂ : Finset (Finset (Fin m)) := univ.filter fun g ↦ monomialRelLE g S ∧ g ≠ S
  have hdec₂ : IsDecreasingMonomialSet I₂ := fun _ _ ha hba ↦ by
    rcases mem_filter.mp ha with ⟨_, haS, hane⟩
    exact mem_filter.mpr ⟨mem_univ _, monomialRelLE_trans hba haS,
      fun heq ↦ hane (monomialRelLE_antisymm haS (heq ▸ hba))⟩
  by_contra hne1; have hzero := (zmod_two_eq _).resolve_right hne1
  have hmem₂ : aglFuncRep (ZMod 2) m σ (monomialEval S) ∈ monomialCode I₂ :=
    mem_monomialCode_iff_monomialCoeff.mpr fun T hT ↦ mem_filter.mpr ⟨mem_univ _,
      by_contra fun hnot ↦ hT (monomialCoeff_aglFuncRep_monomialEval_eq_zero hσ hnot),
      fun h ↦ hT (h ▸ hzero)⟩
  have hback : monomialEval S ∈ monomialCode I₂ := by
    simpa [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel] using
      aglFuncRep_mem_monomialCode hdec₂ (inv_mem hσ) hmem₂
  exact (mem_filter.mp (monomialEval_mem_monomialCode_iff.mp hback)).2.2 rfl

/-- Orbit `{aglFuncRep (ZMod 2) m σ.1 c | σ ∈ lowerTriangularAffineSubgroup m}` of `c`. -/
def ltaOrbit {m : ℕ} (c : (Fin m → ZMod 2) → ZMod 2) : Set ((Fin m → ZMod 2) → ZMod 2) :=
  Set.range fun σ : lowerTriangularAffineSubgroup m ↦ aglFuncRep (ZMod 2) m σ.1 c

@[simp] theorem mem_ltaOrbit_iff {m : ℕ} {c d : (Fin m → ZMod 2) → ZMod 2} :
    d ∈ ltaOrbit c ↔ ∃ σ ∈ lowerTriangularAffineSubgroup m, aglFuncRep (ZMod 2) m σ c = d := by
  simp [ltaOrbit, Subtype.exists]

/-- Hamming weight is invariant on every `ltaOrbit c`. -/
theorem hammingNorm_eq_of_mem_ltaOrbit {m : ℕ} {c d : (Fin m → ZMod 2) → ZMod 2}
    (hd : d ∈ ltaOrbit c) : hammingNorm d = hammingNorm c := by
  rcases mem_ltaOrbit_iff.mp hd with ⟨σ, _, rfl⟩
  let e : F2Vec m ≃ F2Vec m :=
    ⟨aglActVec σ, aglActVec σ⁻¹, aglActVec_inv_apply σ, aglActVec_apply_inv σ⟩
  simp only [hammingNorm, card_filter, aglFuncRep_apply]; exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- Trailing pivot finsets of `smallDual c` and `bigDual c` are constant on
`ltaOrbit (monomialEval f + monomialEval g)` and recover `f ∩ g` and `f ∪ g`. -/
theorem trailingPivotFinset_duals_mem_ltaOrbit {m r : ℕ} (hr : 2 ≤ r) {f g : Finset (Fin m)}
    (hf : f.card = r) (hg : g.card = r) (hint : (f ∩ g).card = r - 2)
    {c : (Fin m → ZMod 2) → ZMod 2} (hc : c ∈ ltaOrbit (monomialEval f + monomialEval g)) :
    trailingPivotFinset (smallDual c) = f ∩ g ∧ trailingPivotFinset (bigDual c) = f ∪ g := by
  rcases mem_ltaOrbit_iff.mp hc with ⟨σ, hσ, rfl⟩
  obtain ⟨hs, hb⟩ := duals_monomialEval_add hr hf hg hint
  exact ⟨by rw [smallDual_aglFuncRep, trailingPivotFinset_map_mulVecLin hσ, hs,
      trailingPivotFinset_coordSpan],
    by rw [bigDual_aglFuncRep, trailingPivotFinset_map_mulVecLin hσ, hb,
      trailingPivotFinset_coordSpan]⟩

/-- When `monomialToNat f < monomialToNat g`, `g` is the unique colex-maximum nonzero monomial
coefficient of every word in `ltaOrbit (monomialEval f + monomialEval g)`. -/
theorem monomialCoeff_mem_ltaOrbit_pair {m : ℕ} {f g : Finset (Fin m)}
    (hlt : (monomialToNat f).1 < (monomialToNat g).1)
    {c : (Fin m → ZMod 2) → ZMod 2} (hc : c ∈ ltaOrbit (monomialEval f + monomialEval g)) :
    monomialCoeff c g = 1 ∧
      ∀ S, monomialCoeff c S ≠ 0 → (monomialToNat S).1 ≤ (monomialToNat g).1 := by
  rcases mem_ltaOrbit_iff.mp hc with ⟨σ, hσ, rfl⟩
  have hf_g : monomialCoeff (aglFuncRep (ZMod 2) m σ (monomialEval f)) g = 0 :=
    monomialCoeff_aglFuncRep_monomialEval_eq_zero hσ fun hgf ↦ by
      by_cases heq : g = f; · rw [heq] at hlt; exact lt_irrefl _ hlt
      · have := monomialToNat_lt_of_monomialRelLE_ne hgf heq; omega
  refine ⟨by rw [map_add, monomialCoeff_add, hf_g,
      monomialCoeff_aglFuncRep_monomialEval_self hσ g, zero_add], fun S hS ↦ ?_⟩
  rw [map_add, monomialCoeff_add] at hS
  have hle_of {A : Finset (Fin m)}
      (hSA : monomialCoeff (aglFuncRep (ZMod 2) m σ (monomialEval A)) S ≠ 0) :
      (monomialToNat S).1 ≤ (monomialToNat A).1 := (eq_or_ne S A).elim (· ▸ le_rfl) fun hne ↦
    (monomialToNat_lt_of_monomialRelLE_ne (by_contra fun hnot ↦
      hSA (monomialCoeff_aglFuncRep_monomialEval_eq_zero hσ hnot)) hne).le
  by_cases hSf : monomialCoeff (aglFuncRep (ZMod 2) m σ (monomialEval f)) S ≠ 0
  · exact (hle_of hSf).trans hlt.le
  · exact hle_of fun h0 ↦ hS (by rw [not_not.mp hSf, h0, add_zero])

/-- Pairwise disjointness of `ltaOrbit (monomialEval f + monomialEval g)` over distinct pairs. -/
theorem ltaOrbit_pair_disjoint {m r : ℕ} (hr : 2 ≤ r) {f₁ g₁ f₂ g₂ : Finset (Fin m)}
    (hf₁ : f₁.card = r) (hg₁ : g₁.card = r) (hi₁ : (f₁ ∩ g₁).card = r - 2)
    (hlt₁ : (monomialToNat f₁).1 < (monomialToNat g₁).1)
    (hf₂ : f₂.card = r) (hg₂ : g₂.card = r) (hi₂ : (f₂ ∩ g₂).card = r - 2)
    (hlt₂ : (monomialToNat f₂).1 < (monomialToNat g₂).1)
    (hinter : (ltaOrbit (monomialEval f₁ + monomialEval g₁) ∩
      ltaOrbit (monomialEval f₂ + monomialEval g₂)).Nonempty) :
    f₁ = f₂ ∧ g₁ = g₂ := by
  rcases hinter with ⟨c, hc₁, hc₂⟩
  obtain ⟨hg1c, hmax1⟩ := monomialCoeff_mem_ltaOrbit_pair hlt₁ hc₁
  obtain ⟨hg2c, hmax2⟩ := monomialCoeff_mem_ltaOrbit_pair hlt₂ hc₂
  have hg_eq : g₁ = g₂ := (monomialEquivFin m).injective <| Fin.ext <| le_antisymm
    (hmax2 g₁ (by rw [hg1c]; decide)) (hmax1 g₂ (by rw [hg2c]; decide))
  obtain ⟨hs₁, hb₁⟩ := trailingPivotFinset_duals_mem_ltaOrbit hr hf₁ hg₁ hi₁ hc₁
  obtain ⟨hs₂, hb₂⟩ := trailingPivotFinset_duals_mem_ltaOrbit hr hf₂ hg₂ hi₂ hc₂
  have hf_rec (f g : Finset (Fin m)) : f = (f ∩ g) ∪ ((f ∪ g) \ g) := by
    ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  exact ⟨by rw [hf_rec f₁ g₁, hf_rec f₂ g₂, ← hs₁, ← hs₂, ← hb₁, ← hb₂, hg_eq], hg_eq⟩

end ColexAndDisjointness

end

end Papers.arxiv_2506_15467
