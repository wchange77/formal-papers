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

public import PaperLib.InformationTheory.Coding.DecreasingMonomial.Basic
public import PaperLib.InformationTheory.Coding.DecreasingMonomial.MinimumWeight
public import Mathlib.Data.Finset.Sort

/-!
# Weight Contribution of Monomials and Level Generation

This module formalizes the weight-contribution preorder, degree-stratified monomial partition,
freedom-partition bounds, multiplicative complement reflection symmetry, repaired reliability
monotonicity, and level-by-level generation algorithm from Rowshan and Drăgoi, "Towards Weight
Distribution-Aware Polar Codes" (`arXiv:2506.15467v1`, Section 4).

## Main declarations

* `weightContribLE`, `weightContribLT`, `weightContribLE_not_antisymm`: equal-degree
  weight-contribution preorder $f \le_{w_{\min}} g \iff |f| = |g| \wedge |\lambda_f| \le
  |\lambda_g|$ and failure of antisymmetry for $m \ge 4$.
* `degreeStratum`, `card_degreeStratum`, `pairwiseDisjoint_degreeStratum`, `biUnion_degreeStratum`:
  degree-stratified monomial subsets $\mathcal{Z}_s$ of size $\binom{m}{s}$.
* `contribLevel`, `card_contribLevel_two_eq_min`, `isMaximalAntichain_contribLevel_two`,
  `figTwoLevelCards`: contribution levels $S_d$, degree-2 level cardinality formula, maximal
  $\preceq$-antichains, and the $m = 6, s = 2$ contribution diagram.
* `monomialFreedom_bounds`, `eq_lowPrefixFinset_of_monomialFreedom_eq_zero`,
  `eq_highSuffixFinset_of_monomialFreedom_eq_max`: freedom bounds $0 \le |\lambda_f| \le s(m - s)$
  and unique extremal monomials.
* `monomialCompl`, `freedomPartitionList`, `monomialFreedom_add_monomialCompl`,
  `weightContribLE_monomialCompl_iff`: multiplicative complement $\check{f}$, freedom partition
  tuples $\lambda_f$, Young diagram example ($m = 7, s = 3$), complement duality, and reflection.
* `monomialFreedom_le_of_monomialRelLE_of_card_eq`,
  `monomialFreedom_lt_of_monomialRelLE_of_card_eq_ne`, `counterexample_lem2_refl`,
  `counterexample_lem2_unequal_degree_gt`, `converseCounterexample_spec`: repaired equal-degree
  reliability monotonicity and counterexamples to the unstratified claim and converse labels.
* `swapVar`, `monomialFreedom_swapVar`, `monomialFreedom_swapVar_succ`,
  `exists_adjacent_up_of_monomialFreedom_lt`: upward variable substitutions raising $|\lambda_f|$
  by $j_2 - j_1$ and adjacent steps raising $|\lambda_f|$ by $1$.
* `nextContributionLevel`, `genZStratum`, `genZAllLevels`, `genZAlgorithmLevels`,
  `mem_genZStratum_iff`, `nextContributionLevel_top_eq_empty`, `subchannelIndex_swapVar_succ`:
  computable level generation `genZ`, completeness on $0 \le d \le s(m - s)$, trailing empty
  level analysis, and binary bit-swap equivalence on sub-channel indices.

## Source correspondence

* M. Rowshan and V.-F. Dragoi, "Towards Weight Distribution-Aware Polar Codes",
  `arXiv:2506.15467v1` (2025), Section 4: Definition 4, Eq. (9)
  (`\eqref{eq:subsets}`), Figure 2, Lemma 1
  (`\label{lma:lambda_bounds}`, Eq. (10)), Example 2, Eq. (11) (`\eqref{eq:lambda-f-check}`) and
  Eq. (12) (line 995),
  Lemma 2, Lemma 3, and Algorithm 1.

## Formalization Notes

* Lemma 2 in `arXiv:2506.15467v1` states that $f \preceq g$ implies
  strict inequality $|\lambda_f| < |\lambda_g|$ for arbitrary $f, g \in \mathcal{M}_m$. This fails
  when $f = g$ ($|\lambda_f| = |\lambda_g|$) and when $\deg(f) < \deg(g)$ ($m = 2$:
  $\{1\} \preceq \{0, 1\}$ gives $1 > 0$, and $\emptyset \preceq \{0\}$ gives $0 = 0$).
  Restricting to $\deg(f) = \deg(g)$ yields $|\lambda_f| \le |\lambda_g|$ and
  $|\lambda_f| < |\lambda_g|$ for $f \neq g$.
* Following Lemma 2 (`arXiv:2506.15467v1`, line 1026), $g = x_9 x_2 x_1 x_0$ and
  $f = x_5 x_4 x_3 x_1$ have swapped labels relative to $|\lambda_f| < |\lambda_g|$
  ($|\lambda_{x_9 x_2 x_1 x_0}| = 6 < 7 = |\lambda_{x_5 x_4 x_3 x_1}|$).
* In Algorithm 1 (`\label{alg:groups}`, line 1081), `Z[s]` starts with level $0$ before
  `for d <- 0 to s * (m - s)`, which runs $s(m - s) + 1$ times and appends one trailing empty
  level `[]` after level $s(m - s)$ (and `{0, s \times (m - s)}` on line 904 denotes
  $[0, s(m - s)]$).
-/

@[expose] public section

open Finset InformationTheory
open scoped BigOperators

namespace Papers.arxiv_2506_15467

/-! ### 1. Weight-contribution preorder and degree-stratified subsets -/

section WeightContribOrderAndStrata

/-- Equal-degree weight-contribution preorder $f \le_{w_{\min}} g$. -/
def weightContribLE {m : ℕ} (f g : Finset (Fin m)) : Prop :=
  f.card = g.card ∧ monomialFreedom f ≤ monomialFreedom g

/-- Definitional formula for `weightContribLE`. -/
theorem weightContribLE_def {m : ℕ} (f g : Finset (Fin m)) :
    weightContribLE f g =
      (f.card = g.card ∧ monomialFreedom f ≤ monomialFreedom g) := (rfl)

/-- Equivalence characterizing `weightContribLE`. -/
@[simp, grind =]
theorem weightContribLE_iff {m : ℕ} {f g : Finset (Fin m)} :
    weightContribLE f g ↔
      f.card = g.card ∧ monomialFreedom f ≤ monomialFreedom g := (Iff.rfl)

/-- Reflexivity of `weightContribLE`. -/
theorem weightContribLE_refl {m : ℕ} (f : Finset (Fin m)) : weightContribLE f f := ⟨rfl, le_rfl⟩

/-- Transitivity of `weightContribLE`. -/
theorem weightContribLE_trans {m : ℕ} {f g h : Finset (Fin m)}
    (hfg : weightContribLE f g) (hgh : weightContribLE g h) : weightContribLE f h :=
  ⟨hfg.1.trans hgh.1, hfg.2.trans hgh.2⟩

/-- Strict equal-degree weight-contribution relation $f <_{w_{\min}} g$. -/
def weightContribLT {m : ℕ} (f g : Finset (Fin m)) : Prop :=
  f.card = g.card ∧ monomialFreedom f < monomialFreedom g

/-- Definitional formula for `weightContribLT`. -/
theorem weightContribLT_def {m : ℕ} (f g : Finset (Fin m)) :
    weightContribLT f g =
      (f.card = g.card ∧ monomialFreedom f < monomialFreedom g) := (rfl)

/-- Equivalence characterizing `weightContribLT`. -/
@[simp, grind =]
theorem weightContribLT_iff {m : ℕ} {f g : Finset (Fin m)} :
    weightContribLT f g ↔
      f.card = g.card ∧ monomialFreedom f < monomialFreedom g := (Iff.rfl)

/-- Irreflexivity of `weightContribLT`. -/
theorem weightContribLT_irrefl {m : ℕ} (f : Finset (Fin m)) : ¬ weightContribLT f f := by
  simp [weightContribLT]

/-- Transitivity of `weightContribLT`. -/
theorem weightContribLT_trans {m : ℕ} {f g h : Finset (Fin m)}
    (hfg : weightContribLT f g) (hgh : weightContribLT g h) : weightContribLT f h :=
  ⟨hfg.1.trans hgh.1, hfg.2.trans hgh.2⟩

/-- Strict weight-contribution order equals `weightContribLE f g ∧ ¬ weightContribLE g f`. -/
theorem weightContribLT_iff_le_not_le {m : ℕ} {f g : Finset (Fin m)} :
    weightContribLT f g ↔ weightContribLE f g ∧ ¬ weightContribLE g f := by
  simp only [weightContribLT, weightContribLE]; omega

/-- `weightContribLE` is not antisymmetric: for $m = 4$, `{0, 3}` and `{1, 2}` both have
degree $2$ and freedom $|\lambda| = 2$. -/
theorem weightContribLE_not_antisymm :
    ∃ f g : Finset (Fin 4), weightContribLE f g ∧ weightContribLE g f ∧ f ≠ g := by
  refine ⟨{0, 3}, {1, 2}, ?_, ?_, by decide⟩ <;> · simp only [weightContribLE_iff]; decide

/-- Degree-stratified subset $\mathcal{Z}_s = \{f \subseteq \mathrm{Fin}\, m \mid |f| = s\}$. -/
def degreeStratum (m s : ℕ) : Finset (Finset (Fin m)) := Finset.univ.filter fun f ↦ f.card = s

/-- Definitional formula for `degreeStratum`. -/
theorem degreeStratum_def (m s : ℕ) :
    degreeStratum m s = Finset.univ.filter fun f : Finset (Fin m) ↦ f.card = s := (rfl)

/-- Membership criterion for `degreeStratum`. -/
@[simp, grind =]
theorem mem_degreeStratum_iff {m s : ℕ} {f : Finset (Fin m)} :
    f ∈ degreeStratum m s ↔ f.card = s := by simp [degreeStratum]

/-- `degreeStratum m s` coincides with `(Finset.univ : Finset (Fin m)).powersetCard s`. -/
theorem degreeStratum_eq_powersetCard (m s : ℕ) :
    degreeStratum m s = (Finset.univ : Finset (Fin m)).powersetCard s := by ext f; simp

/-- Cardinality of `degreeStratum m s` equals `Nat.choose m s`. -/
@[simp]
theorem card_degreeStratum (m s : ℕ) : (degreeStratum m s).card = Nat.choose m s := by
  rw [degreeStratum_eq_powersetCard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- For `m < s`, `degreeStratum m s` is empty. -/
theorem degreeStratum_eq_empty_of_lt {m s : ℕ} (hms : m < s) : degreeStratum m s = ∅ := by
  ext f; simp only [mem_degreeStratum_iff, Finset.notMem_empty, iff_false]
  have hle : f.card ≤ m := by simpa using Finset.card_le_univ f
  omega

/-- Distinct degree strata `degreeStratum m s₁` and `degreeStratum m s₂` (`s₁ ≠ s₂`) are
disjoint. -/
theorem disjoint_degreeStratum {m s₁ s₂ : ℕ} (hne : s₁ ≠ s₂) :
    Disjoint (degreeStratum m s₁) (degreeStratum m s₂) := by
  rw [Finset.disjoint_left]; intro f hf₁ hf₂
  exact hne ((mem_degreeStratum_iff.mp hf₁).symm.trans (mem_degreeStratum_iff.mp hf₂))

/-- The family `degreeStratum m` is pairwise disjoint on `Finset.range (m + 1)`. -/
theorem pairwiseDisjoint_degreeStratum (m : ℕ) :
    (Finset.range (m + 1) : Set ℕ).PairwiseDisjoint (degreeStratum m) :=
  fun _ _ _ _ hne ↦ disjoint_degreeStratum hne

/-- The degree strata `degreeStratum m s` for `s ∈ Finset.range (m + 1)` cover `Finset.univ`. -/
theorem biUnion_degreeStratum (m : ℕ) :
    (Finset.range (m + 1)).biUnion (degreeStratum m) = Finset.univ := by
  ext f; simp only [Finset.mem_biUnion, Finset.mem_range, mem_degreeStratum_iff, Finset.mem_univ,
    iff_true]
  exact ⟨f.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ f), rfl⟩

/-- Disjoint union decomposition of `Finset.univ` into degree strata across `range (m + 1)`. -/
theorem disjiUnion_degreeStratum (m : ℕ) :
    (Finset.range (m + 1)).disjiUnion (degreeStratum m) (pairwiseDisjoint_degreeStratum m) =
      Finset.univ := by rw [Finset.disjiUnion_eq_biUnion, biUnion_degreeStratum]

/-- For `s ≤ m`, `f ∈ degreeStratum m s` iff `subchannelIndex f` has Hamming weight
`m - s`. -/
theorem card_natToMonomial_subchannelIndex_iff {m s : ℕ} (hs : s ≤ m) (f : Finset (Fin m)) :
    (natToMonomial (subchannelIndex f)).card = m - s ↔
      f ∈ degreeStratum m s := by
  rw [subchannelIndex_def, monomialEquivFin_apply,
    natToMonomial_monomialToNat, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, Fintype.card_fin, mem_degreeStratum_iff]
  have hle : f.card ≤ m := by simpa using Finset.card_le_univ f
  omega

end WeightContribOrderAndStrata

/-! ### 2. Weight-contribution levels, degree-2 formula, and m = 6 diagram -/

section ContributionLevelsAndFigureTwo

/-- Weight-contribution level $S_d = \{f \in \mathcal{Z}_s(m) \mid |\lambda_f| = d\}$. -/
def contribLevel (m s d : ℕ) : Finset (Finset (Fin m)) :=
  (degreeStratum m s).filter fun f ↦ monomialFreedom f = d

/-- Definitional formula for `contribLevel`. -/
theorem contribLevel_def (m s d : ℕ) :
    contribLevel m s d =
      (degreeStratum m s).filter fun f ↦ monomialFreedom f = d := (rfl)

/-- Membership criterion for `contribLevel`. -/
@[simp, grind =]
theorem mem_contribLevel_iff {m s d : ℕ} {f : Finset (Fin m)} :
    f ∈ contribLevel m s d ↔ f.card = s ∧ monomialFreedom f = d := by
  simp [contribLevel]

/-- Every contribution level `contribLevel m s d` is a subset of `degreeStratum m s`. -/
theorem contribLevel_subset_degreeStratum (m s d : ℕ) :
    contribLevel m s d ⊆ degreeStratum m s := Finset.filter_subset _ _

/-- Distinct contribution levels `contribLevel m s d₁` and `contribLevel m s d₂` (`d₁ ≠ d₂`)
are disjoint. -/
theorem disjoint_contribLevel {m s d₁ d₂ : ℕ} (hne : d₁ ≠ d₂) :
    Disjoint (contribLevel m s d₁) (contribLevel m s d₂) := by
  rw [Finset.disjoint_left]; intro f hf₁ hf₂
  exact hne ((mem_contribLevel_iff.mp hf₁).2.symm.trans (mem_contribLevel_iff.mp hf₂).2)

/-- Pairwise disjointness of `contribLevel m s` on `Finset.range (s * (m - s) + 1)`. -/
theorem pairwiseDisjoint_contribLevel (m s : ℕ) :
    (Finset.range (s * (m - s) + 1) : Set ℕ).PairwiseDisjoint (contribLevel m s) :=
  fun _ _ _ _ hne ↦ disjoint_contribLevel hne

/-- The contribution levels `contribLevel m s d` for `d ∈ Finset.range (s * (m - s) + 1)`
partition `degreeStratum m s`. -/
theorem biUnion_contribLevel (m s : ℕ) :
    (Finset.range (s * (m - s) + 1)).biUnion (contribLevel m s) = degreeStratum m s := by
  ext f; simp only [Finset.mem_biUnion, Finset.mem_range, mem_contribLevel_iff,
    mem_degreeStratum_iff]
  refine ⟨fun ⟨_, _, hcard, _⟩ ↦ hcard, fun hcard ↦ ?_⟩
  exact ⟨monomialFreedom f, hcard ▸ Nat.lt_succ_of_le (monomialFreedom_le f),
    hcard, rfl⟩

/-- Sum of contribution level sizes across `d ∈ Finset.range (s * (m - s) + 1)` equals
`Nat.choose m s`. -/
theorem sum_card_contribLevel (m s : ℕ) :
    ∑ d ∈ Finset.range (s * (m - s) + 1), (contribLevel m s d).card = Nat.choose m s := by
  rw [← Finset.card_biUnion (pairwiseDisjoint_contribLevel m s), biUnion_contribLevel,
    card_degreeStratum]

private lemma card_filter_pair_le {m : ℕ} {a b : Fin m} (hab : a < b) (t : Fin m) :
    (({a, b} : Finset (Fin m)).filter (· ≤ t)).card =
      (if a ≤ t then 1 else 0) + (if b ≤ t then 1 else 0) := by
  by_cases ha : a ≤ t <;> by_cases hb : b ≤ t <;>
    simp [Finset.filter_insert, Finset.filter_singleton, ha, hb, Fin.ne_of_lt hab]

private lemma relLE_pair_of_le {m : ℕ} {a₁ b₁ a₂ b₂ : Fin m}
    (h1 : a₁ < b₁) (h2 : a₂ < b₂) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    monomialRelLE ({a₁, b₁} : Finset (Fin m)) {a₂, b₂} := by
  refine monomialRelLE_of_monomialShiftLE
    ⟨by rw [Finset.card_pair (Fin.ne_of_lt h1), Finset.card_pair (Fin.ne_of_lt h2)], fun t ↦ ?_⟩
  rw [card_filter_pair_le h1, card_filter_pair_le h2]; split_ifs <;> omega

private lemma not_relLE_pair {m : ℕ} {a₁ b₁ a₂ b₂ : Fin m}
    (h1 : a₁ < b₁) (h2 : a₂ < b₂) (hnot : a₂ < a₁ ∨ b₂ < b₁) :
    ¬ monomialRelLE ({a₁, b₁} : Finset (Fin m)) {a₂, b₂} := by
  intro hrel
  have hsh := (monomialRelLE_iff_monomialShiftLE_of_card_eq
    (by rw [Finset.card_pair (Fin.ne_of_lt h1), Finset.card_pair (Fin.ne_of_lt h2)])).mp hrel
  rcases hnot with ha | hb
  · have ht := hsh.2 a₂; rw [card_filter_pair_le h1, card_filter_pair_le h2] at ht
    split_ifs at ht <;> omega
  · have ht := hsh.2 b₂; rw [card_filter_pair_le h1, card_filter_pair_le h2] at ht
    split_ifs at ht <;> omega

private lemma eq_pair_orderEmbOfFin {m : ℕ} {f : Finset (Fin m)} (hf : f.card = 2) :
    f = {f.orderEmbOfFin hf 0, f.orderEmbOfFin hf 1} := by
  have huv : f.orderEmbOfFin hf 0 < f.orderEmbOfFin hf 1 :=
    (f.orderEmbOfFin hf).strictMono (by decide)
  refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
    (by rw [Finset.card_pair (Fin.ne_of_lt huv), hf])).symm
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · exact Finset.orderEmbOfFin_mem f hf 0
  · rw [Finset.mem_singleton.mp hx']; exact Finset.orderEmbOfFin_mem f hf 1

private lemma card_contribLevel_two_eq_ico {m : ℕ} (hm : 2 ≤ m) (d : ℕ) :
    (contribLevel m 2 d).card = (Finset.Ico (d + 2 - m) (d / 2 + 1)).card := by
  symm
  refine Finset.card_bij
    (fun a ha ↦ ({⟨a, by rw [Finset.mem_Ico] at ha; omega⟩,
      ⟨d + 1 - a, by rw [Finset.mem_Ico] at ha; omega⟩} : Finset (Fin m)))
    (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_) (fun f hf ↦ ?_)
  · rw [Finset.mem_Ico] at ha
    set u : Fin m := ⟨a, by omega⟩; set v : Fin m := ⟨d + 1 - a, by omega⟩
    have huv : u ≠ v := Fin.ne_of_lt (by change a < d + 1 - a; omega)
    have hcard : ({u, v} : Finset (Fin m)).card = 2 := Finset.card_pair huv
    have htwo := two_mul_monomialFreedom_add ({u, v} : Finset (Fin m))
    have hsum : ∑ x ∈ ({u, v} : Finset (Fin m)), (x : ℕ) = d + 1 := by
      rw [Finset.sum_pair huv]; change a + (d + 1 - a) = d + 1; omega
    rw [hcard, hsum] at htwo; exact mem_contribLevel_iff.mpr ⟨hcard, by omega⟩
  · rw [Finset.mem_Ico] at ha₁ ha₂
    set u₁ : Fin m := ⟨a₁, by omega⟩; set v₁ : Fin m := ⟨d + 1 - a₁, by omega⟩
    set u₂ : Fin m := ⟨a₂, by omega⟩; set v₂ : Fin m := ⟨d + 1 - a₂, by omega⟩
    have hu₁ : u₁ ∈ ({u₂, v₂} : Finset (Fin m)) := heq ▸ Finset.mem_insert_self u₁ {v₁}
    have hu₂ : u₂ ∈ ({u₁, v₁} : Finset (Fin m)) := heq.symm ▸ Finset.mem_insert_self u₂ {v₂}
    rcases Finset.mem_insert.mp hu₁ with h | h
    · exact Fin.mk.inj h
    · have h12 : a₁ = d + 1 - a₂ := Fin.mk.inj (Finset.mem_singleton.mp h)
      rcases Finset.mem_insert.mp hu₂ with h' | h'
      · exact (Fin.mk.inj h').symm
      · have h21 : a₂ = d + 1 - a₁ := Fin.mk.inj (Finset.mem_singleton.mp h'); omega
  · rw [mem_contribLevel_iff] at hf; rcases hf with ⟨hcard, hfr⟩
    set u : Fin m := f.orderEmbOfFin hcard 0; set v : Fin m := f.orderEmbOfFin hcard 1
    have huv : u < v := (f.orderEmbOfFin hcard).strictMono (by decide)
    have hf_eq : f = {u, v} := eq_pair_orderEmbOfFin hcard
    have htwo := two_mul_monomialFreedom_add f
    rw [hcard, hfr, hf_eq, Finset.sum_pair (Fin.ne_of_lt huv)] at htwo
    have hu_mem : u.1 ∈ Finset.Ico (d + 2 - m) (d / 2 + 1) := by
      rw [Finset.mem_Ico]; have : u.1 < v.1 := huv; have : v.1 < m := v.2; omega
    refine ⟨u.1, hu_mem, ?_⟩
    rw [hf_eq, (by ext; dsimp; omega :
      (⟨d + 1 - u.1, by rw [Finset.mem_Ico] at hu_mem; omega⟩ : Fin m) = v)]

/-- Closed-form cardinality of degree-2 contribution levels for all `m ≥ 2` and `d : ℕ`. -/
theorem card_contribLevel_two_eq_min {m : ℕ} (hm : 2 ≤ m) (d : ℕ) :
    (contribLevel m 2 d).card = min (d + 2) (2 * m - 2 - d) / 2 := by
  rw [card_contribLevel_two_eq_ico hm d, Nat.card_Ico]
  by_cases h1 : d ≤ m - 2
  · rw [min_eq_left (by omega : d + 2 ≤ 2 * m - 2 - d)]; omega
  · rw [min_eq_right (by omega : 2 * m - 2 - d ≤ d + 2)]
    by_cases h2 : d ≤ 2 * m - 4
    · rcases Nat.even_or_odd (2 * m - 2 - d) with ⟨q, hq⟩ | ⟨q, hq⟩
      · have : d / 2 = m - 1 - q := by omega
        omega
      · have : d / 2 = m - 2 - q := by omega
        omega
    · omega

/-- Lower-half degree-2 level cardinality formula: `(contribLevel m 2 d).card = (d + 2) / 2`. -/
theorem card_contribLevel_two_lower {m d : ℕ} (hm : 2 ≤ m) (hd : d ≤ m - 2) :
    (contribLevel m 2 d).card = (d + 2) / 2 := by
  rw [card_contribLevel_two_eq_min hm d, min_eq_left (by omega)]

/-- Upper-half degree-2 level cardinality formula:
`(contribLevel m 2 d).card = (2 * m - 2 - d) / 2`. -/
theorem card_contribLevel_two_upper {m d : ℕ} (hm : 2 ≤ m) (hd : m - 2 ≤ d) :
    (contribLevel m 2 d).card = (2 * m - 2 - d) / 2 := by
  rw [card_contribLevel_two_eq_min hm d, min_eq_right (by omega)]

/-- Symmetry of degree-2 contribution level sizes around `m - 2`. -/
theorem card_contribLevel_two_symm {m d : ℕ} (hm : 2 ≤ m) (hd : d ≤ 2 * (m - 2)) :
    (contribLevel m 2 (2 * (m - 2) - d)).card = (contribLevel m 2 d).card := by
  rw [card_contribLevel_two_eq_min hm, card_contribLevel_two_eq_min hm]
  have h1 : 2 * (m - 2) - d + 2 = 2 * m - 2 - d := by omega
  have h2 : 2 * m - 2 - (2 * (m - 2) - d) = d + 2 := by omega
  rw [h1, h2, min_comm]

/-- Peak degree-2 contribution level size at `d = m - 2`: `(contribLevel m 2 (m - 2)).card = m / 2`.
-/
theorem card_contribLevel_two_peak {m : ℕ} (hm : 2 ≤ m) :
    (contribLevel m 2 (m - 2)).card = m / 2 := by
  rw [card_contribLevel_two_lower hm le_rfl, show m - 2 + 2 = m by omega]

/-- Every degree-2 contribution level `contribLevel m 2 d` (`0 ≤ d ≤ 2 * (m - 2)`) is a
maximal antichain in `(degreeStratum m 2, monomialRelLE)`. -/
theorem isMaximalAntichain_contribLevel_two {m d : ℕ} (hm : 2 ≤ m) (hd : d ≤ 2 * (m - 2)) :
    (∀ f ∈ contribLevel m 2 d, ∀ g ∈ contribLevel m 2 d,
      f ≠ g → ¬ monomialRelLE f g) ∧
    (∀ f ∈ degreeStratum m 2, f ∉ contribLevel m 2 d →
      ∃ g ∈ contribLevel m 2 d, monomialRelLE f g ∨ monomialRelLE g f) := by
  refine ⟨fun f hf g hg hne hrel ↦ ?_, fun f hf hnot ↦ ?_⟩
  · rw [mem_contribLevel_iff] at hf hg
    have hlt := monomialFreedom_lt_of_monomialShiftLE_ne
      ((monomialRelLE_iff_monomialShiftLE_of_card_eq (hf.1.trans hg.1.symm)).mp hrel) hne
    omega
  · rw [mem_degreeStratum_iff] at hf; rw [mem_contribLevel_iff, not_and] at hnot
    have hne_d : monomialFreedom f ≠ d := hnot hf
    set u : Fin m := f.orderEmbOfFin hf 0; set v : Fin m := f.orderEmbOfFin hf 1
    have huv : u < v := (f.orderEmbOfFin hf).strictMono (by decide)
    have hf_eq : f = {u, v} := eq_pair_orderEmbOfFin hf
    have hu_lt : u.1 < m := u.2
    have hv_lt : v.1 < m := v.2
    have huv_val : u.1 < v.1 := huv
    have hsum_uv : u.1 + v.1 = monomialFreedom f + 1 := by
      have htwo_f := two_mul_monomialFreedom_add f
      rw [hf] at htwo_f
      have hsum : ∑ i ∈ f, (i : ℕ) = u.1 + v.1 := by
        rw [hf_eq, Finset.sum_pair (Fin.ne_of_lt huv)]
      omega
    have hrel_pair : ∀ (a b : Fin m), a < b → a.1 + b.1 = d + 1 →
        ((u ≤ a ∧ v ≤ b) ∨ (a ≤ u ∧ b ≤ v)) →
        ∃ g ∈ contribLevel m 2 d, monomialRelLE f g ∨ monomialRelLE g f := by
      intro a b hab hsum_ab hcomp
      have hcard_ab : ({a, b} : Finset (Fin m)).card = 2 := Finset.card_pair (Fin.ne_of_lt hab)
      have htwo_ab := two_mul_monomialFreedom_add ({a, b} : Finset (Fin m))
      rw [hcard_ab, Finset.sum_pair (Fin.ne_of_lt hab), hsum_ab] at htwo_ab
      exact ⟨{a, b}, mem_contribLevel_iff.mpr ⟨hcard_ab, by omega⟩, hcomp.elim
        (fun ⟨h1, h2⟩ ↦ Or.inl (hf_eq ▸ relLE_pair_of_le huv hab h1 h2))
        (fun ⟨h1, h2⟩ ↦ Or.inr (hf_eq ▸ relLE_pair_of_le hab huv h1 h2))⟩
    rcases lt_or_gt_of_ne hne_d with hlt | hgt
    · by_cases hcase : d + 1 - u.1 ≤ m - 1
      · exact hrel_pair u ⟨d + 1 - u.1, by omega⟩ (by change u.1 < d + 1 - u.1; omega)
          (by dsimp; omega) (Or.inl ⟨le_rfl, by change v.1 ≤ d + 1 - u.1; omega⟩)
      · exact hrel_pair ⟨d + 2 - m, by omega⟩ ⟨m - 1, by omega⟩
          (by change d + 2 - m < m - 1; omega) (by dsimp; omega)
          (Or.inl ⟨by change u.1 ≤ d + 2 - m; omega, by change v.1 ≤ m - 1; omega⟩)
    · by_cases hcase : v.1 ≤ d + 1
      · exact hrel_pair ⟨d + 1 - v.1, by omega⟩ v (by change d + 1 - v.1 < v.1; omega)
          (by dsimp; omega) (Or.inr ⟨by change d + 1 - v.1 ≤ u.1; omega, le_rfl⟩)
      · exact hrel_pair ⟨0, by omega⟩ ⟨d + 1, by omega⟩ (by change 0 < d + 1; omega)
          (by dsimp; omega) (Or.inr ⟨by change 0 ≤ u.1; omega, by change d + 1 ≤ v.1; omega⟩)

/-- Total number of degree-2 monomials in $m = 6$ variables is $\binom{6}{2} = 15$. -/
theorem card_degreeStratum_six_two : (degreeStratum 6 2).card = 15 := by decide

/-- Level $S_0$ for $m = 6, s = 2$: $\{x_0 x_1\}$. -/
theorem contribLevel_six_two_zero : contribLevel 6 2 0 = {{0, 1}} := by decide

/-- Level $S_1$ for $m = 6, s = 2$: $\{x_0 x_2\}$. -/
theorem contribLevel_six_two_one : contribLevel 6 2 1 = {{0, 2}} := by decide

/-- Level $S_2$ for $m = 6, s = 2$: $\{x_0 x_3, x_1 x_2\}$. -/
theorem contribLevel_six_two_two : contribLevel 6 2 2 = {{0, 3}, {1, 2}} := by decide

/-- Level $S_3$ for $m = 6, s = 2$: $\{x_0 x_4, x_1 x_3\}$. -/
theorem contribLevel_six_two_three : contribLevel 6 2 3 = {{0, 4}, {1, 3}} := by decide

/-- Level $S_4$ for $m = 6, s = 2$: $\{x_0 x_5, x_1 x_4, x_2 x_3\}$. -/
theorem contribLevel_six_two_four : contribLevel 6 2 4 = {{0, 5}, {1, 4}, {2, 3}} := by decide

/-- Level $S_5$ for $m = 6, s = 2$: $\{x_1 x_5, x_2 x_4\}$. -/
theorem contribLevel_six_two_five : contribLevel 6 2 5 = {{1, 5}, {2, 4}} := by decide

/-- Level $S_6$ for $m = 6, s = 2$: $\{x_2 x_5, x_3 x_4\}$. -/
theorem contribLevel_six_two_six : contribLevel 6 2 6 = {{2, 5}, {3, 4}} := by decide

/-- Level $S_7$ for $m = 6, s = 2$: $\{x_3 x_5\}$. -/
theorem contribLevel_six_two_seven : contribLevel 6 2 7 = {{3, 5}} := by decide

/-- Level $S_8$ for $m = 6, s = 2$: $\{x_4 x_5\}$. -/
theorem contribLevel_six_two_eight : contribLevel 6 2 8 = {{4, 5}} := by decide

/-- Level-cardinality sequence for $m = 6, s = 2$: `(1, 1, 2, 2, 3, 2, 2, 1, 1)`. -/
theorem figTwoLevelCards :
    (List.range 9).map (fun d ↦ (contribLevel 6 2 d).card) = [1, 1, 2, 2, 3, 2, 2, 1, 1] := by
  decide

/-- Partition of all 15 degree-2 monomials in $m = 6$ variables across levels $0 \le d \le 8$. -/
theorem figTwo_biUnion :
    (Finset.range 9).biUnion (contribLevel 6 2) = degreeStratum 6 2 := by
  simpa using biUnion_contribLevel 6 2

/-- Every level $S_d$ (`d ≤ 8`) in the $m = 6, s = 2$ contribution diagram is a maximal
antichain under `monomialRelLE` (including $S_2, S_3, S_4, S_5, S_6$). -/
theorem figTwo_maximalAntichain {d : ℕ} (hd : d ≤ 8) :
    (∀ f ∈ contribLevel 6 2 d, ∀ g ∈ contribLevel 6 2 d,
      f ≠ g → ¬ monomialRelLE f g) ∧
    (∀ f ∈ degreeStratum 6 2, f ∉ contribLevel 6 2 d →
      ∃ g ∈ contribLevel 6 2 d, monomialRelLE f g ∨ monomialRelLE g f) :=
  isMaximalAntichain_contribLevel_two (by decide) hd

/-- The five reliability $\preceq$-chains in the $m = 6, s = 2$ contribution diagram. -/
theorem figTwo_relChains :
    (monomialRelLE ({0, 1} : Finset (Fin 6)) {0, 2} ∧
      monomialRelLE ({0, 2} : Finset (Fin 6)) {0, 3} ∧
      monomialRelLE ({0, 3} : Finset (Fin 6)) {0, 4} ∧
      monomialRelLE ({0, 4} : Finset (Fin 6)) {0, 5}) ∧
    (monomialRelLE ({0, 2} : Finset (Fin 6)) {1, 2} ∧
      monomialRelLE ({1, 2} : Finset (Fin 6)) {1, 3} ∧
      monomialRelLE ({1, 3} : Finset (Fin 6)) {1, 4} ∧
      monomialRelLE ({1, 4} : Finset (Fin 6)) {1, 5}) ∧
    (monomialRelLE ({0, 3} : Finset (Fin 6)) {1, 3} ∧
      monomialRelLE ({1, 3} : Finset (Fin 6)) {2, 3} ∧
      monomialRelLE ({2, 3} : Finset (Fin 6)) {2, 4} ∧
      monomialRelLE ({2, 4} : Finset (Fin 6)) {2, 5}) ∧
    (monomialRelLE ({0, 4} : Finset (Fin 6)) {1, 4} ∧
      monomialRelLE ({1, 4} : Finset (Fin 6)) {2, 4} ∧
      monomialRelLE ({2, 4} : Finset (Fin 6)) {3, 4} ∧
      monomialRelLE ({3, 4} : Finset (Fin 6)) {3, 5}) ∧
    (monomialRelLE ({0, 5} : Finset (Fin 6)) {1, 5} ∧
      monomialRelLE ({1, 5} : Finset (Fin 6)) {2, 5} ∧
      monomialRelLE ({2, 5} : Finset (Fin 6)) {3, 5} ∧
      monomialRelLE ({3, 5} : Finset (Fin 6)) {4, 5}) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩⟩ <;> exact relLE_pair_of_le (by decide) (by decide) (by decide) (by decide)

/-- The two strict weight-contribution chains between $\preceq$-incomparable monomials in the
$m = 6, s = 2$ contribution diagram. -/
theorem figTwo_weightContribChains :
    (weightContribLT ({1, 2} : Finset (Fin 6)) {0, 4} ∧
      weightContribLT ({0, 4} : Finset (Fin 6)) {2, 3} ∧
      weightContribLT ({2, 3} : Finset (Fin 6)) {1, 5} ∧
      weightContribLT ({1, 5} : Finset (Fin 6)) {3, 4} ∧
      ¬ monomialRelLE ({1, 2} : Finset (Fin 6)) {0, 4} ∧
      ¬ monomialRelLE ({0, 4} : Finset (Fin 6)) {2, 3} ∧
      ¬ monomialRelLE ({2, 3} : Finset (Fin 6)) {1, 5} ∧
      ¬ monomialRelLE ({1, 5} : Finset (Fin 6)) {3, 4}) ∧
    (weightContribLT ({1, 3} : Finset (Fin 6)) {0, 5} ∧
      weightContribLT ({0, 5} : Finset (Fin 6)) {2, 4} ∧
      ¬ monomialRelLE ({1, 3} : Finset (Fin 6)) {0, 5} ∧
      ¬ monomialRelLE ({0, 5} : Finset (Fin 6)) {2, 4}) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    first | (simp only [weightContribLT_iff]; decide) |
      exact not_relLE_pair (by decide) (by decide) (by decide)

end ContributionLevelsAndFigureTwo

/-! ### 3. Freedom bounds and extremal monomials -/

section FreedomBoundsAndExtremals

/-- Lower and upper bounds $0 \le |\lambda_f| \le s(m - s)$ for any $f \in \mathcal{Z}_s(m)$. -/
theorem monomialFreedom_bounds {m s : ℕ} {f : Finset (Fin m)} (hf : f ∈ degreeStratum m s) :
    0 ≤ monomialFreedom f ∧ monomialFreedom f ≤ s * (m - s) :=
  ⟨Nat.zero_le _, (mem_degreeStratum_iff.mp hf) ▸ monomialFreedom_le f⟩

/-- Cardinality version of the freedom bounds $0 \le |\lambda_f| \le s(m - s)$. -/
theorem monomialFreedom_bounds_of_card_eq {m s : ℕ} {f : Finset (Fin m)} (hf : f.card = s) :
    0 ≤ monomialFreedom f ∧ monomialFreedom f ≤ s * (m - s) :=
  ⟨Nat.zero_le _, hf ▸ monomialFreedom_le f⟩

/-- For `s ≤ m`, `(lowPrefixFinset m s).card = s`. -/
@[simp]
theorem card_lowPrefixFinset {m s : ℕ} (hs : s ≤ m) :
    (lowPrefixFinset m s).card = s := by
  have himg : lowPrefixFinset m s = Finset.univ.image (Fin.castLE hs) := by
    ext j; simp only [mem_lowPrefixFinset_iff, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ Fin.val_castLE hs k ▸ k.2⟩
  rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective hs), Finset.card_univ,
    Fintype.card_fin]

/-- For `s ≤ m`, `lowPrefixFinset m s` belongs to `degreeStratum m s`. -/
theorem lowPrefixFinset_mem_degreeStratum {m s : ℕ} (hs : s ≤ m) :
    lowPrefixFinset m s ∈ degreeStratum m s :=
  mem_degreeStratum_iff.mpr (card_lowPrefixFinset hs)

/-- For `s ≤ m`, `(highSuffixFinset m s).card = s`. -/
@[simp]
theorem card_highSuffixFinset {m s : ℕ} (hs : s ≤ m) :
    (highSuffixFinset m s).card = s := by
  have hcompl : Finset.univ \ highSuffixFinset m s = lowPrefixFinset m (m - s) := by
    ext j; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and,
      mem_highSuffixFinset_iff, mem_lowPrefixFinset_iff, not_le]
  have hdiff : (Finset.univ \ highSuffixFinset m s).card =
      m - (highSuffixFinset m s).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hle : (highSuffixFinset m s).card ≤ m := by
    simpa using Finset.card_le_univ (highSuffixFinset m s)
  rw [hcompl, card_lowPrefixFinset (Nat.sub_le m s)] at hdiff; omega

/-- For `s ≤ m`, `highSuffixFinset m s` belongs to `degreeStratum m s`. -/
theorem highSuffixFinset_mem_degreeStratum {m s : ℕ} (hs : s ≤ m) :
    highSuffixFinset m s ∈ degreeStratum m s :=
  mem_degreeStratum_iff.mpr (card_highSuffixFinset hs)

/-- Extremal weight-contribution inequalities in `degreeStratum m s`. -/
theorem weightContribLE_extremal {m s : ℕ} (hs : s ≤ m) {f : Finset (Fin m)}
    (hf : f ∈ degreeStratum m s) :
    weightContribLE (lowPrefixFinset m s) f ∧
      weightContribLE f (highSuffixFinset m s) := by
  rw [mem_degreeStratum_iff] at hf
  refine ⟨⟨(card_lowPrefixFinset hs).trans hf.symm, ?_⟩,
    ⟨hf.trans (card_highSuffixFinset hs).symm, ?_⟩⟩
  · rw [monomialFreedom_lowPrefixFinset]; exact Nat.zero_le _
  · rw [monomialFreedom_highSuffixFinset hs, ← hf]; exact monomialFreedom_le f

/-- Uniqueness of the minimum-freedom monomial in `degreeStratum m s`. -/
theorem eq_lowPrefixFinset_of_monomialFreedom_eq_zero {m s : ℕ} (hs : s ≤ m)
    {f : Finset (Fin m)} (hf : f.card = s) (h0 : monomialFreedom f = 0) :
    f = lowPrefixFinset m s := by
  rcases Nat.eq_zero_or_pos s with rfl | _
  · exact (Finset.card_eq_zero.mp hf).trans
      (Finset.card_eq_zero.mp (card_lowPrefixFinset hs)).symm
  · refine Finset.eq_of_subset_of_card_le (fun i hi ↦ ?_)
      (by rw [card_lowPrefixFinset hs, hf])
    rw [mem_lowPrefixFinset_iff]
    rw [monomialFreedom_apply, Finset.sum_eq_zero_iff] at h0
    have hi0 := h0 i hi; rw [monomialFreedomAt_eq_sub] at hi0
    have hsub : f.filter (· < i) ⊆ f.erase i := fun j hj ↦
      Finset.mem_erase.mpr ⟨ne_of_lt (Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hj).1⟩
    have hcard_le : (f.filter (· < i)).card ≤ s - 1 := by
      have h1 := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hi, hf] at h1; exact h1
    omega

/-- Uniqueness of the maximum-freedom monomial in `degreeStratum m s`. -/
theorem eq_highSuffixFinset_of_monomialFreedom_eq_max {m s : ℕ} (hs : s ≤ m)
    {f : Finset (Fin m)} (hf : f.card = s)
    (hmax : monomialFreedom f = s * (m - s)) :
    f = highSuffixFinset m s := by
  have hcompl_card : (Finset.univ \ f).card = m - s := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hf]
  have hduality := monomialFreedom_compl f; rw [hf, hmax] at hduality
  have hcompl_eq : Finset.univ \ f = lowPrefixFinset m (m - s) :=
    eq_lowPrefixFinset_of_monomialFreedom_eq_zero (Nat.sub_le m s) hcompl_card (by omega)
  ext j; have hj := Finset.ext_iff.mp hcompl_eq j
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_lowPrefixFinset_iff,
    mem_highSuffixFinset_iff] at hj ⊢
  by_cases hjm : j ∈ f <;> simp [hjm] at hj ⊢ <;> omega

end FreedomBoundsAndExtremals

/-! ### 4. Multiplicative complement, freedom partitions, and reflection symmetry -/

section ComplementarySymmetryAndPartitions

/-- Multiplicative complement $\check{f} = \mathrm{Fin}\, m \setminus f$. -/
def monomialCompl {m : ℕ} (f : Finset (Fin m)) : Finset (Fin m) := Finset.univ \ f

/-- Definitional formula for `monomialCompl`. -/
theorem monomialCompl_def {m : ℕ} (f : Finset (Fin m)) :
    monomialCompl f = Finset.univ \ f := (rfl)

/-- Membership criterion for `monomialCompl`. -/
@[simp, grind =]
theorem mem_monomialCompl_iff {m : ℕ} {f : Finset (Fin m)} {j : Fin m} :
    j ∈ monomialCompl f ↔ j ∉ f := by simp [monomialCompl]

/-- Multiplicative complementation `monomialCompl` is an involution. -/
theorem monomialCompl_involutive (m : ℕ) : Function.Involutive (monomialCompl (m := m)) := by
  intro f; ext j; simp

/-- Double application of `monomialCompl` recovers `f`. -/
@[simp]
theorem monomialCompl_monomialCompl {m : ℕ} (f : Finset (Fin m)) :
    monomialCompl (monomialCompl f) = f := monomialCompl_involutive m f

/-- Cardinality of `monomialCompl f` equals `m - f.card`. -/
@[simp]
theorem card_monomialCompl {m : ℕ} (f : Finset (Fin m)) :
    (monomialCompl f).card = m - f.card := by
  rw [monomialCompl_def, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

/-- Multiplicative complement maps `degreeStratum m s` into `degreeStratum m (m - s)`. -/
theorem monomialCompl_mem_degreeStratum {m s : ℕ} {f : Finset (Fin m)}
    (hf : f ∈ degreeStratum m s) : monomialCompl f ∈ degreeStratum m (m - s) := by
  rw [mem_degreeStratum_iff] at hf ⊢; rw [card_monomialCompl, hf]

/-- Complement of `lowPrefixFinset m (m - s)` is `highSuffixFinset m s`. -/
theorem monomialCompl_lowPrefixFinset_sub (m s : ℕ) :
    monomialCompl (lowPrefixFinset m (m - s)) = highSuffixFinset m s := by
  ext j; simp only [mem_monomialCompl_iff, mem_lowPrefixFinset_iff,
    mem_highSuffixFinset_iff, not_lt]

/-- Complement of `highSuffixFinset m s` is `lowPrefixFinset m (m - s)`. -/
theorem monomialCompl_highSuffixFinset (m s : ℕ) :
    monomialCompl (highSuffixFinset m s) = lowPrefixFinset m (m - s) := by
  ext j; simp only [mem_monomialCompl_iff, mem_highSuffixFinset_iff,
    mem_lowPrefixFinset_iff, not_le]

/-- Ordered freedom partition tuple $\lambda_f$ listed in descending variable index order. -/
def freedomPartitionList {m : ℕ} (f : Finset (Fin m)) : List ℕ :=
  (f.sort (· ≥ ·)).map (monomialFreedomAt f)

/-- Definitional formula for `freedomPartitionList`. -/
theorem freedomPartitionList_def {m : ℕ} (f : Finset (Fin m)) :
    freedomPartitionList f = (f.sort (· ≥ ·)).map (monomialFreedomAt f) := (rfl)

/-- The length of `freedomPartitionList f` equals `f.card`. -/
@[simp]
theorem length_freedomPartitionList {m : ℕ} (f : Finset (Fin m)) :
    (freedomPartitionList f).length = f.card := by
  rw [freedomPartitionList_def, List.length_map, Finset.length_sort]

/-- The sum of the entries of `freedomPartitionList f` equals `monomialFreedom f`. -/
theorem sum_freedomPartitionList {m : ℕ} (f : Finset (Fin m)) :
    (freedomPartitionList f).sum = monomialFreedom f := by
  rw [freedomPartitionList_def, monomialFreedom_apply, Finset.sum_eq_multiset_sum,
    ← Finset.sort_eq f (· ≥ ·), Multiset.map_coe, Multiset.sum_coe]

/-- Every entry of `freedomPartitionList f` is at most `m - f.card`. -/
theorem mem_freedomPartitionList_le {m : ℕ} {f : Finset (Fin m)} {p : ℕ}
    (hp : p ∈ freedomPartitionList f) : p ≤ m - f.card := by
  rw [freedomPartitionList_def, List.mem_map] at hp
  rcases hp with ⟨i, _, rfl⟩; rw [monomialFreedomAt_def]
  have hsub : Finset.Iio i \ f ⊆ Finset.univ \ f :=
    Finset.sdiff_subset_sdiff (Finset.subset_univ _) Subset.rfl
  have hdiff : (Finset.univ \ f).card = m - f.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  exact (Finset.card_le_card hsub).trans_eq hdiff

/-- `freedomPartitionList f` is monotone non-increasing (`List.Pairwise (· ≥ ·)`). -/
theorem pairwise_ge_freedomPartitionList {m : ℕ} (f : Finset (Fin m)) :
    (freedomPartitionList f).Pairwise (· ≥ ·) := by
  rw [freedomPartitionList_def, List.pairwise_map]
  refine (Finset.pairwise_sort f (· ≥ ·)).imp fun {a b} hab ↦ ?_
  rw [monomialFreedomAt_def, monomialFreedomAt_def]
  exact Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Iio_subset_Iio hab) Subset.rfl)

/-- Concrete degree-3 monomial $f = x_0 x_3 x_5$ in $m = 7$ variables. -/
def exampleYoungMonomial : Finset (Fin 7) := {0, 3, 5}

/-- `exampleYoungMonomial` lies in `degreeStratum 7 3`. -/
theorem exampleYoungMonomial_mem : exampleYoungMonomial ∈ degreeStratum 7 3 := by decide

/-- Multiplicative complement of $x_0 x_3 x_5$ in $m = 7$ variables is $x_1 x_2 x_4 x_6$. -/
theorem monomialCompl_exampleYoungMonomial :
    monomialCompl exampleYoungMonomial = {1, 2, 4, 6} := by decide

/-- Freedom partition tuple of $x_0 x_3 x_5$ in $m = 7$ variables is `[3, 2, 0]`. -/
theorem freedomPartitionList_exampleYoungMonomial :
    freedomPartitionList exampleYoungMonomial = [3, 2, 0] := by
  have heq : exampleYoungMonomial = ([5, 3, 0] : List (Fin 7)).toFinset := by decide
  rw [freedomPartitionList_def, heq, (List.toFinset_sort (· ≥ ·) (by decide)).mpr (by decide)]
  decide

/-- Freedom partition tuple of $\check{f} = x_1 x_2 x_4 x_6$ in $m = 7$ variables is `[3, 2, 1, 1]`.
-/
theorem freedomPartitionList_monomialCompl_exampleYoungMonomial :
    freedomPartitionList (monomialCompl exampleYoungMonomial) = [3, 2, 1, 1] := by
  have heq : monomialCompl exampleYoungMonomial =
      ([6, 4, 2, 1] : List (Fin 7)).toFinset := by decide
  rw [freedomPartitionList_def, heq, (List.toFinset_sort (· ≥ ·) (by decide)).mpr (by decide)]
  decide

/-- Total freedom of $x_0 x_3 x_5$ in $m = 7$ variables is `5`. -/
theorem monomialFreedom_exampleYoungMonomial : monomialFreedom exampleYoungMonomial = 5 := by
  decide

/-- Total freedom of $x_1 x_2 x_4 x_6$ in $m = 7$ variables is `7`. -/
theorem monomialFreedom_monomialCompl_exampleYoungMonomial :
    monomialFreedom (monomialCompl exampleYoungMonomial) = 7 := by decide

/-- Complementary freedom sum $5 + 7 = 3 \times 4 = 12$ for $f = x_0 x_3 x_5$ ($m = 7$). -/
theorem exampleYoungMonomial_sum_eq :
    monomialFreedom exampleYoungMonomial +
      monomialFreedom (monomialCompl exampleYoungMonomial) = 12 := by decide

/-- Complementary freedom identity $|\lambda_f| + |\lambda_{\check{f}}| = s(m - s)$ for any
$f \in \mathcal{Z}_s(m)$. -/
theorem monomialFreedom_add_monomialCompl {m s : ℕ} {f : Finset (Fin m)}
    (hf : f ∈ degreeStratum m s) :
    monomialFreedom f + monomialFreedom (monomialCompl f) = s * (m - s) := by
  rw [mem_degreeStratum_iff] at hf; rw [monomialCompl_def, ← hf]
  exact monomialFreedom_compl f

/-- Order-reversal symmetry for `weightContribLE` on equal-cardinality monomials. -/
theorem weightContribLE_monomialCompl_iff_of_card_eq {m : ℕ} {f g : Finset (Fin m)}
    (hcard : f.card = g.card) :
    weightContribLE f g ↔ weightContribLE (monomialCompl g) (monomialCompl f) := by
  have hcomp_card : (monomialCompl g).card = (monomialCompl f).card := by
    rw [card_monomialCompl, card_monomialCompl, hcard]
  have hf := monomialFreedom_compl f; have hg := monomialFreedom_compl g
  rw [← monomialCompl_def] at hf hg; rw [← hcard] at hg
  simp only [weightContribLE_iff, hcard, hcomp_card, true_and]; omega

/-- Order-reversal symmetry for `weightContribLE` on `degreeStratum m s`:
$f \le_{w_{\min}} g \iff \check{g} \le_{w_{\min}} \check{f}$. -/
theorem weightContribLE_monomialCompl_iff {m s : ℕ}
    {f g : Finset (Fin m)} (hf : f ∈ degreeStratum m s) (hg : g ∈ degreeStratum m s) :
    weightContribLE f g ↔ weightContribLE (monomialCompl g) (monomialCompl f) :=
  weightContribLE_monomialCompl_iff_of_card_eq
    ((mem_degreeStratum_iff.mp hf).trans (mem_degreeStratum_iff.mp hg).symm)

/-- When $m = 2k$ is even, `monomialCompl` maps `degreeStratum (2 * k) k` to itself. -/
theorem monomialCompl_even_middle_mem {k : ℕ} {f : Finset (Fin (2 * k))}
    (hf : f ∈ degreeStratum (2 * k) k) : monomialCompl f ∈ degreeStratum (2 * k) k := by
  have h := monomialCompl_mem_degreeStratum hf; rwa [(by omega : 2 * k - k = k)] at h

/-- When $m = 2k + 1$ is odd, `monomialCompl` maps `degreeStratum (2 * k + 1) k` to
`degreeStratum (2 * k + 1) (k + 1)`. -/
theorem monomialCompl_odd_middle_mem_left {k : ℕ} {f : Finset (Fin (2 * k + 1))}
    (hf : f ∈ degreeStratum (2 * k + 1) k) :
    monomialCompl f ∈ degreeStratum (2 * k + 1) (k + 1) := by
  have h := monomialCompl_mem_degreeStratum hf; rwa [(by omega : 2 * k + 1 - k = k + 1)] at h

/-- When $m = 2k + 1$ is odd, `monomialCompl` maps `degreeStratum (2 * k + 1) (k + 1)` to
`degreeStratum (2 * k + 1) k`. -/
theorem monomialCompl_odd_middle_mem_right {k : ℕ} {f : Finset (Fin (2 * k + 1))}
    (hf : f ∈ degreeStratum (2 * k + 1) (k + 1)) :
    monomialCompl f ∈ degreeStratum (2 * k + 1) k := by
  have h := monomialCompl_mem_degreeStratum hf; rwa [(by omega : 2 * k + 1 - (k + 1) = k)] at h

/-- Bijective reflection between `degreeStratum m s` and `degreeStratum m (m - s)` for `s ≤ m`.
-/
def equiv_degreeStratum_monomialCompl {m s : ℕ} (hs : s ≤ m) :
    {f : Finset (Fin m) // f ∈ degreeStratum m s} ≃
      {g : Finset (Fin m) // g ∈ degreeStratum m (m - s)} where
  toFun f := ⟨monomialCompl f.1, monomialCompl_mem_degreeStratum f.2⟩
  invFun g := ⟨monomialCompl g.1, by
    have h := monomialCompl_mem_degreeStratum g.2; rwa [Nat.sub_sub_self hs] at h⟩
  left_inv f := Subtype.ext (monomialCompl_monomialCompl f.1)
  right_inv g := Subtype.ext (monomialCompl_monomialCompl g.1)

end ComplementarySymmetryAndPartitions

/-! ### 5. Reliability order vs weight contribution and counterexamples -/

section ReliabilityVsWeightContribution

/-- Repaired equal-degree weak monotonicity: if `f.card = g.card` and `monomialRelLE f g`,
then `monomialFreedom f ≤ monomialFreedom g`. -/
theorem monomialFreedom_le_of_monomialRelLE_of_card_eq {m : ℕ} {f g : Finset (Fin m)}
    (hcard : f.card = g.card) (hrel : monomialRelLE f g) :
    monomialFreedom f ≤ monomialFreedom g :=
  monomialFreedom_le_of_monomialShiftLE
    ((monomialRelLE_iff_monomialShiftLE_of_card_eq hcard).mp hrel)

/-- Equal-degree reliability comparison implies `weightContribLE`. -/
theorem weightContribLE_of_monomialRelLE_of_card_eq {m : ℕ} {f g : Finset (Fin m)}
    (hcard : f.card = g.card) (hrel : monomialRelLE f g) : weightContribLE f g :=
  ⟨hcard, monomialFreedom_le_of_monomialRelLE_of_card_eq hcard hrel⟩

/-- Repaired equal-degree strict monotonicity: if `f.card = g.card`, `monomialRelLE f g`,
and `f ≠ g`, then `monomialFreedom f < monomialFreedom g`. -/
theorem monomialFreedom_lt_of_monomialRelLE_of_card_eq_ne {m : ℕ} {f g : Finset (Fin m)}
    (hcard : f.card = g.card) (hrel : monomialRelLE f g) (hne : f ≠ g) :
    monomialFreedom f < monomialFreedom g :=
  monomialFreedom_lt_of_monomialShiftLE_ne
    ((monomialRelLE_iff_monomialShiftLE_of_card_eq hcard).mp hrel) hne

/-- Distinct equal-degree monomials with `monomialRelLE f g` satisfy `weightContribLT f g`.
-/
theorem weightContribLT_of_monomialRelLE_of_card_eq_ne {m : ℕ} {f g : Finset (Fin m)}
    (hcard : f.card = g.card) (hrel : monomialRelLE f g) (hne : f ≠ g) :
    weightContribLT f g :=
  ⟨hcard, monomialFreedom_lt_of_monomialRelLE_of_card_eq_ne hcard hrel hne⟩

/-- Unequal-degree monotonicity holds when every newly adjoined variable in `g \ f` lies
strictly above every variable of `f`. -/
theorem monomialFreedom_le_of_subset_above {m : ℕ} {f g : Finset (Fin m)}
    (hsub : f ⊆ g) (habove : ∀ a ∈ f, ∀ b ∈ g \ f, a < b) :
    monomialFreedom f ≤ monomialFreedom g := by
  rw [monomialFreedom_apply, monomialFreedom_apply]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _).trans_eq' ?_
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [monomialFreedomAt_def, monomialFreedomAt_def]
  congr 1; ext j; simp only [Finset.mem_sdiff, Finset.mem_Iio]
  exact ⟨fun ⟨hji, hjg⟩ ↦ ⟨hji, fun hjf ↦ hjg (hsub hjf)⟩, fun ⟨hji, hjf⟩ ↦ ⟨hji, fun hjg ↦
    lt_asymm hji (habove i hi j (Finset.mem_sdiff.mpr ⟨hjg, hjf⟩))⟩⟩

/-- Reflexive counterexample to the literal unstratified strict inequality. -/
theorem counterexample_lem2_refl :
    let f : Finset (Fin 2) := {0}
    monomialRelLE f f ∧ ¬ (monomialFreedom f < monomialFreedom f) :=
  ⟨monomialRelLE_refl _, lt_irrefl _⟩

/-- Unequal-degree strict-reversal counterexample: in $m = 2$, $f = \{1\}$ and $g = \{0, 1\}$
satisfy $f \neq g$, $|f| < |g|$, and $f \preceq g$, yet $|\lambda_f| = 1 > 0 = |\lambda_g|$. -/
theorem counterexample_lem2_unequal_degree_gt :
    let f : Finset (Fin 2) := {1}
    let g : Finset (Fin 2) := {0, 1}
    f ≠ g ∧ f.card < g.card ∧ monomialRelLE f g ∧
      monomialFreedom f = 1 ∧ monomialFreedom g = 0 ∧
      ¬ (monomialFreedom f ≤ monomialFreedom g) :=
  ⟨by decide, by decide, monomialRelLE_of_subset (by decide), by decide, by decide,
    by decide⟩

/-- Unequal-degree equality counterexample: in $m = 2$, $f' = \emptyset$ and $g' = \{0\}$
satisfy $f' \neq g'$, $|f'| < |g'|$, and $f' \preceq g'$, yet $|\lambda_{f'}| = 0 = |\lambda_{g'}|$.
-/
theorem counterexample_lem2_unequal_degree_eq :
    let f' : Finset (Fin 2) := ∅
    let g' : Finset (Fin 2) := {0}
    f' ≠ g' ∧ f'.card < g'.card ∧ monomialRelLE f' g' ∧
      monomialFreedom f' = 0 ∧ monomialFreedom g' = 0 ∧
      ¬ (monomialFreedom f' < monomialFreedom g') :=
  ⟨by decide, by decide, monomialRelLE_of_subset (by decide), by decide, by decide,
    by decide⟩

/-- Refutation of the unstratified implication even under strict degree growth `f.card < g.card`
and non-strict conclusion `monomialFreedom f ≤ monomialFreedom g`. -/
theorem not_lem2_even_strict_degree :
    ¬ (∀ (m : ℕ) (f g : Finset (Fin m)),
      f.card < g.card → monomialRelLE f g →
        monomialFreedom f ≤ monomialFreedom g) := by
  intro h; have hce := counterexample_lem2_unequal_degree_gt
  exact hce.2.2.2.2.2 (h 2 {1} {0, 1} hce.2.1 hce.2.2.1)

/-- Monomial $u = x_9 x_2 x_1 x_0 = \{0, 1, 2, 9\}$ in $m = 10$ variables ($|\lambda_u| = 6$). -/
def converseCounterexampleLow : Finset (Fin 10) := {0, 1, 2, 9}

/-- Monomial $v = x_5 x_4 x_3 x_1 = \{1, 3, 4, 5\}$ in $m = 10$ variables ($|\lambda_v| = 7$). -/
def converseCounterexampleHigh : Finset (Fin 10) := {1, 3, 4, 5}

/-- Converse non-implication witness in $m = 10$: $u = x_9 x_2 x_1 x_0$ and $v = x_5 x_4 x_3 x_1$
both have degree $4$ with $|\lambda_u| = 6 < 7 = |\lambda_v|$, yet $u$ and $v$ are incomparable
under `monomialRelLE`. -/
theorem converseCounterexample_spec :
    converseCounterexampleLow ∈ degreeStratum 10 4 ∧
      converseCounterexampleHigh ∈ degreeStratum 10 4 ∧
      monomialFreedom converseCounterexampleLow = 6 ∧
      monomialFreedom converseCounterexampleHigh = 7 ∧
      monomialFreedom converseCounterexampleLow <
        monomialFreedom converseCounterexampleHigh ∧
      weightContribLT converseCounterexampleLow converseCounterexampleHigh ∧
      ¬ monomialRelLE converseCounterexampleLow converseCounterexampleHigh ∧
      ¬ monomialRelLE converseCounterexampleHigh converseCounterexampleLow := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by simp only [weightContribLT_iff]; decide, fun hrel ↦ ?_, fun hrel ↦ ?_⟩
  · have ht := ((monomialRelLE_iff_monomialShiftLE_of_card_eq (by decide)).mp hrel).2
      ⟨5, by omega⟩
    have hv : (converseCounterexampleHigh.filter (· ≤ ⟨5, by omega⟩)).card = 4 := by decide
    have hu : (converseCounterexampleLow.filter (· ≤ ⟨5, by omega⟩)).card = 3 := by decide
    omega
  · have ht := ((monomialRelLE_iff_monomialShiftLE_of_card_eq (by decide)).mp hrel).2
      ⟨0, by omega⟩
    have hu : (converseCounterexampleLow.filter (· ≤ ⟨0, by omega⟩)).card = 1 := by decide
    have hv : (converseCounterexampleHigh.filter (· ≤ ⟨0, by omega⟩)).card = 0 := by decide
    omega

end ReliabilityVsWeightContribution

/-! ### 6. Variable substitution and adjacent upward steps -/

section VariableSubstitution

/-- Single-variable substitution `insert j₂ (f.erase j₁)` replacing $x_{j_1}$ with $x_{j_2}$. -/
def swapVar {m : ℕ} (f : Finset (Fin m)) (j₁ j₂ : Fin m) : Finset (Fin m) :=
  insert j₂ (f.erase j₁)

/-- Definitional formula for `swapVar`. -/
theorem swapVar_def {m : ℕ} (f : Finset (Fin m)) (j₁ j₂ : Fin m) :
    swapVar f j₁ j₂ = insert j₂ (f.erase j₁) := (rfl)

/-- Membership criterion for `swapVar`. -/
@[simp, grind =]
theorem mem_swapVar_iff {m : ℕ} {f : Finset (Fin m)} {j₁ j₂ k : Fin m} :
    k ∈ swapVar f j₁ j₂ ↔ k = j₂ ∨ (k ∈ f ∧ k ≠ j₁) := by simp [swapVar, and_comm]

/-- Swapping `j₁ ∈ f` with `j₂ ∉ f` preserves cardinality. -/
theorem card_swapVar {m : ℕ} {f : Finset (Fin m)} {j₁ j₂ : Fin m}
    (hj₁ : j₁ ∈ f) (hj₂ : j₂ ∉ f) : (swapVar f j₁ j₂).card = f.card := by
  have hj₂_er : j₂ ∉ f.erase j₁ := fun h ↦ hj₂ (Finset.erase_subset j₁ f h)
  rw [swapVar_def, Finset.card_insert_of_notMem hj₂_er, Finset.card_erase_add_one hj₁]

/-- Coordinate sum under an upward swap `j₁ < j₂` (`j₁ ∈ f`, `j₂ ∉ f`). -/
theorem sum_swapVar {m : ℕ} {f : Finset (Fin m)} {j₁ j₂ : Fin m}
    (hj₁ : j₁ ∈ f) (hj₂ : j₂ ∉ f) (hlt : j₁ < j₂) :
    ∑ i ∈ swapVar f j₁ j₂, (i : ℕ) = (∑ i ∈ f, (i : ℕ)) + ((j₂ : ℕ) - (j₁ : ℕ)) := by
  have hj₂_er : j₂ ∉ f.erase j₁ := fun h ↦ hj₂ (Finset.erase_subset j₁ f h)
  rw [swapVar_def, Finset.sum_insert hj₂_er]
  have hf_sum : (j₁ : ℕ) + ∑ i ∈ f.erase j₁, (i : ℕ) = ∑ i ∈ f, (i : ℕ) :=
    Finset.add_sum_erase f (fun i : Fin m ↦ (i : ℕ)) hj₁
  have hlt_nat : (j₁ : ℕ) < (j₂ : ℕ) := hlt
  omega

/-- Exact freedom formula under an upward variable swap `j₁ < j₂` (`j₁ ∈ f`, `j₂ ∉ f`). -/
theorem monomialFreedom_swapVar {m : ℕ} {f : Finset (Fin m)} {j₁ j₂ : Fin m}
    (hj₁ : j₁ ∈ f) (hj₂ : j₂ ∉ f) (hlt : j₁ < j₂) :
    monomialFreedom (swapVar f j₁ j₂) =
      monomialFreedom f + ((j₂ : ℕ) - (j₁ : ℕ)) := by
  have hcard := card_swapVar hj₁ hj₂; have hsum := sum_swapVar hj₁ hj₂ hlt
  have htwo_f := two_mul_monomialFreedom_add f
  have htwo_g := two_mul_monomialFreedom_add (swapVar f j₁ j₂)
  rw [hcard, hsum] at htwo_g; omega

/-- Strict freedom increase under any upward variable swap `j₁ < j₂` (`j₁ ∈ f`, `j₂ ∉ f`). -/
theorem monomialFreedom_lt_swapVar {m : ℕ} {f : Finset (Fin m)} {j₁ j₂ : Fin m}
    (hj₁ : j₁ ∈ f) (hj₂ : j₂ ∉ f) (hlt : j₁ < j₂) :
    monomialFreedom f < monomialFreedom (swapVar f j₁ j₂) := by
  rw [monomialFreedom_swapVar hj₁ hj₂ hlt]; have hlt_nat : (j₁ : ℕ) < (j₂ : ℕ) := hlt; omega

private lemma card_filter_insert_le {m : ℕ} (s : Finset (Fin m)) (a : Fin m) (has : a ∉ s)
    (t : Fin m) :
    ((insert a s).filter (· ≤ t)).card =
      (s.filter (· ≤ t)).card + if a ≤ t then 1 else 0 := by
  by_cases hat : a ≤ t
  · simp [Finset.filter_insert, hat, Finset.card_insert_of_notMem, has]
  · simp [Finset.filter_insert, hat]

/-- Upward variable swap `j₁ < j₂` (`j₁ ∈ f`, `j₂ ∉ f`) yields `monomialShiftLE`. -/
theorem monomialShiftLE_swapVar {m : ℕ} {f : Finset (Fin m)} {j₁ j₂ : Fin m}
    (hj₁ : j₁ ∈ f) (hj₂ : j₂ ∉ f) (hlt : j₁ < j₂) :
    monomialShiftLE f (swapVar f j₁ j₂) := by
  refine ⟨(card_swapVar hj₁ hj₂).symm, fun t ↦ ?_⟩
  have hj₂_er : j₂ ∉ f.erase j₁ := fun h ↦ hj₂ (Finset.erase_subset j₁ f h)
  have h1 := card_filter_insert_le (f.erase j₁) j₁ (Finset.notMem_erase j₁ f) t
  have h2 := card_filter_insert_le (f.erase j₁) j₂ hj₂_er t
  rw [Finset.insert_erase hj₁] at h1; rw [swapVar_def, h2, h1]; split_ifs <;> omega

/-- Upward variable swap `j₁ < j₂` (`j₁ ∈ f`, `j₂ ∉ f`) yields `monomialRelLE`. -/
theorem monomialRelLE_swapVar {m : ℕ} {f : Finset (Fin m)} {j₁ j₂ : Fin m}
    (hj₁ : j₁ ∈ f) (hj₂ : j₂ ∉ f) (hlt : j₁ < j₂) :
    monomialRelLE f (swapVar f j₁ j₂) :=
  monomialRelLE_of_monomialShiftLE (monomialShiftLE_swapVar hj₁ hj₂ hlt)

/-- Adjacent upward step special case (`(j₂ : ℕ) = (j₁ : ℕ) + 1`):
`monomialFreedom (swapVar f j₁ j₂) = monomialFreedom f + 1`. -/
theorem monomialFreedom_swapVar_succ {m : ℕ} {f : Finset (Fin m)} {j₁ j₂ : Fin m}
    (hj₁ : j₁ ∈ f) (hj₂ : j₂ ∉ f) (hsucc : (j₂ : ℕ) = (j₁ : ℕ) + 1) :
    monomialFreedom (swapVar f j₁ j₂) = monomialFreedom f + 1 := by
  rw [monomialFreedom_swapVar hj₁ hj₂ (Fin.lt_def.mpr (by omega))]; omega

/-- Swapping `j₁ ∈ f` to `j₂ ∉ f` and then swapping `j₂` back to `j₁` recovers `f`. -/
theorem swapVar_swapVar_eq {m : ℕ} {f : Finset (Fin m)} {j₁ j₂ : Fin m}
    (hj₁ : j₁ ∈ f) (hj₂ : j₂ ∉ f) : swapVar (swapVar f j₁ j₂) j₂ j₁ = f := by
  have hne : j₂ ≠ j₁ := fun h ↦ hj₂ (h ▸ hj₁)
  ext k; simp only [mem_swapVar_iff]
  by_cases hk1 : k = j₁ <;> by_cases hk2 : k = j₂ <;> simp_all

/-- Adjacent downward step reduces `monomialFreedom` by `1`. -/
theorem monomialFreedom_swapVar_pred {m : ℕ} {f : Finset (Fin m)} {j₁ j₂ : Fin m}
    (hj₂ : j₂ ∈ f) (hj₁ : j₁ ∉ f) (hsucc : (j₂ : ℕ) = (j₁ : ℕ) + 1) :
    monomialFreedom (swapVar f j₂ j₁) + 1 = monomialFreedom f := by
  have hj₁_in : j₁ ∈ swapVar f j₂ j₁ := mem_swapVar_iff.mpr (Or.inl rfl)
  have hne : j₂ ≠ j₁ := Fin.ne_of_gt (Fin.lt_def.mpr (by omega))
  have hj₂_not : j₂ ∉ swapVar f j₂ j₁ := by
    rw [mem_swapVar_iff]; rintro (h | ⟨_, h⟩); exacts [hne h, h rfl]
  have h := monomialFreedom_swapVar_succ hj₁_in hj₂_not hsucc
  rw [swapVar_swapVar_eq hj₂ hj₁] at h; exact h.symm

/-- Every non-prefix monomial `f ≠ lowPrefixFinset m s` (`f.card = s ≤ m`) admits an
adjacent downward step `j₂ ∈ f`, `j₁ ∉ f` with `(j₂ : ℕ) = (j₁ : ℕ) + 1`. -/
theorem exists_adjacent_down_of_ne_lowPrefixFinset {m s : ℕ} (hs : s ≤ m)
    {f : Finset (Fin m)} (hf : f.card = s) (hne : f ≠ lowPrefixFinset m s) :
    ∃ j₁ j₂ : Fin m, j₂ ∈ f ∧ j₁ ∉ f ∧ (j₂ : ℕ) = (j₁ : ℕ) + 1 := by
  by_contra hall; push Not at hall
  have hdown : ∀ (d : ℕ) (j₂ : Fin m), j₂ ∈ f → ∀ j₁ : Fin m, (j₁ : ℕ) + d = (j₂ : ℕ) →
      j₁ ∈ f := by
    intro d; induction d with
    | zero => intro j₂ hj₂ j₁ heq; exact (Fin.ext (by omega) : j₁ = j₂) ▸ hj₂
    | succ d ih =>
      intro j₂ hj₂ j₁ heq
      let jmid : Fin m := ⟨(j₁ : ℕ) + 1, by omega⟩
      have hjmid : jmid ∈ f := ih j₂ hj₂ jmid (by dsimp [jmid]; omega)
      by_contra hj₁; exact hall j₁ jmid hjmid hj₁ (by dsimp [jmid])
  have hnotsub : ¬ (f ⊆ lowPrefixFinset m s) := fun hsub ↦
    hne (Finset.eq_of_subset_of_card_le hsub (by rw [card_lowPrefixFinset hs, hf]))
  rw [Finset.not_subset] at hnotsub
  rcases hnotsub with ⟨j₂, hj₂_mem, hj₂_not⟩
  rw [mem_lowPrefixFinset_iff, not_lt] at hj₂_not
  have hIic_sub : Finset.Iic j₂ ⊆ f := fun j₁ hj₁ ↦
    hdown ((j₂ : ℕ) - (j₁ : ℕ)) j₂ hj₂_mem j₁
      (Nat.add_sub_cancel' (Fin.le_def.mp (Finset.mem_Iic.mp hj₁)))
  have hcard_le : (Finset.Iic j₂).card ≤ f.card := Finset.card_le_card hIic_sub
  rw [Fin.card_Iic, hf] at hcard_le; omega

/-- Every non-suffix monomial `f ≠ highSuffixFinset m s` (`f.card = s`) admits an
adjacent upward step `j₁ ∈ f`, `j₂ ∉ f` with `(j₂ : ℕ) = (j₁ : ℕ) + 1`. -/
theorem exists_adjacent_up_of_ne_highSuffixFinset {m s : ℕ}
    {f : Finset (Fin m)} (hf : f.card = s) (hne : f ≠ highSuffixFinset m s) :
    ∃ j₁ j₂ : Fin m, j₁ ∈ f ∧ j₂ ∉ f ∧ (j₂ : ℕ) = (j₁ : ℕ) + 1 := by
  have hne_compl : monomialCompl f ≠ lowPrefixFinset m (m - s) := by
    intro heq; apply hne
    have h := congrArg monomialCompl heq
    rwa [monomialCompl_monomialCompl, monomialCompl_lowPrefixFinset_sub] at h
  obtain ⟨j₁, j₂, hj₂, hj₁, hsucc⟩ := exists_adjacent_down_of_ne_lowPrefixFinset
    (Nat.sub_le m s) (by rw [card_monomialCompl, hf]) hne_compl
  simp only [mem_monomialCompl_iff, not_not] at hj₂ hj₁
  exact ⟨j₁, j₂, hj₁, hj₂, hsucc⟩

/-- Existence of an adjacent upward step raising `monomialFreedom` by `1` whenever
`f.card = s` and `monomialFreedom f < s * (m - s)`. -/
theorem exists_adjacent_up_of_monomialFreedom_lt {m s : ℕ} {f : Finset (Fin m)}
    (hf : f.card = s) (hlt : monomialFreedom f < s * (m - s)) :
    ∃ j₁ j₂ : Fin m, j₁ ∈ f ∧ j₂ ∉ f ∧ (j₂ : ℕ) = (j₁ : ℕ) + 1 ∧
      (swapVar f j₁ j₂).card = s ∧
      monomialFreedom (swapVar f j₁ j₂) = monomialFreedom f + 1 := by
  have hs : s ≤ m := hf ▸ (by simpa using Finset.card_le_univ f)
  have hne : f ≠ highSuffixFinset m s := fun heq ↦ by
    rw [heq, monomialFreedom_highSuffixFinset hs] at hlt; exact lt_irrefl _ hlt
  obtain ⟨j₁, j₂, hj₁, hj₂, hsucc⟩ := exists_adjacent_up_of_ne_highSuffixFinset hf hne
  exact ⟨j₁, j₂, hj₁, hj₂, hsucc, hf ▸ card_swapVar hj₁ hj₂,
    monomialFreedom_swapVar_succ hj₁ hj₂ hsucc⟩

/-- Existence of an upward variable swap raising `monomialFreedom` whenever `f.card = s`
and `monomialFreedom f < s * (m - s)`. -/
theorem exists_swapVar_of_monomialFreedom_lt {m s : ℕ} {f : Finset (Fin m)}
    (hf : f.card = s) (hlt : monomialFreedom f < s * (m - s)) :
    ∃ j₁ j₂ : Fin m, j₁ ∈ f ∧ j₂ ∉ f ∧ j₁ < j₂ ∧
      (swapVar f j₁ j₂).card = s ∧
      monomialFreedom f < monomialFreedom (swapVar f j₁ j₂) := by
  obtain ⟨j₁, j₂, hj₁, hj₂, hsucc, hcard, hfr⟩ := exists_adjacent_up_of_monomialFreedom_lt hf hlt
  exact ⟨j₁, j₂, hj₁, hj₂, Fin.lt_def.mpr (by omega), hcard, by omega⟩

/-- Existence of an adjacent downward step decreasing `monomialFreedom` by `1` whenever
`f.card = s` and `0 < monomialFreedom f`. -/
theorem exists_adjacent_down_of_monomialFreedom_pos {m s : ℕ} {f : Finset (Fin m)}
    (hf : f.card = s) (hpos : 0 < monomialFreedom f) :
    ∃ j₁ j₂ : Fin m, j₂ ∈ f ∧ j₁ ∉ f ∧ (j₂ : ℕ) = (j₁ : ℕ) + 1 ∧
      (swapVar f j₂ j₁).card = s ∧
      monomialFreedom (swapVar f j₂ j₁) + 1 = monomialFreedom f := by
  have hs : s ≤ m := hf ▸ (by simpa using Finset.card_le_univ f)
  have hne : f ≠ lowPrefixFinset m s := fun heq ↦ by
    rw [heq, monomialFreedom_lowPrefixFinset] at hpos; exact lt_irrefl 0 hpos
  obtain ⟨j₁, j₂, hj₂, hj₁, hsucc⟩ := exists_adjacent_down_of_ne_lowPrefixFinset hs hf hne
  exact ⟨j₁, j₂, hj₂, hj₁, hsucc, hf ▸ card_swapVar hj₂ hj₁,
    monomialFreedom_swapVar_pred hj₂ hj₁ hsucc⟩

end VariableSubstitution

/-! ### 7. Algorithm 1 (genZ), level completeness, and sub-channel bit swaps -/

section AlgorithmGenZAndBinarySwap

/-- All monomials obtained from `f : Finset (Fin m)` by a single adjacent upward substitution. -/
def adjacentUpSteps {m : ℕ} (f : Finset (Fin m)) : Finset (Finset (Fin m)) :=
  (Finset.univ.filter fun p : Fin m × Fin m ↦
    p.1 ∈ f ∧ p.2 ∉ f ∧ (p.2 : ℕ) = (p.1 : ℕ) + 1).image fun p ↦ swapVar f p.1 p.2

/-- Definitional formula for `adjacentUpSteps`. -/
theorem adjacentUpSteps_def {m : ℕ} (f : Finset (Fin m)) :
    adjacentUpSteps f =
      (Finset.univ.filter fun p : Fin m × Fin m ↦
        p.1 ∈ f ∧ p.2 ∉ f ∧ (p.2 : ℕ) = (p.1 : ℕ) + 1).image
        fun p ↦ swapVar f p.1 p.2 := (rfl)

/-- Membership criterion for `adjacentUpSteps`. -/
@[simp, grind =]
theorem mem_adjacentUpSteps_iff {m : ℕ} {f g : Finset (Fin m)} :
    g ∈ adjacentUpSteps f ↔
      ∃ j₁ j₂ : Fin m, j₁ ∈ f ∧ j₂ ∉ f ∧ (j₂ : ℕ) = (j₁ : ℕ) + 1 ∧ g = swapVar f j₁ j₂ := by
  simp only [adjacentUpSteps, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists]
  exact ⟨fun ⟨j₁, j₂, h1, h2⟩ ↦ ⟨j₁, j₂, h1.1, h1.2.1, h1.2.2, h2.symm⟩,
    fun ⟨j₁, j₂, h1, h2, h3, h4⟩ ↦ ⟨j₁, j₂, ⟨h1, h2, h3⟩, h4.symm⟩⟩

/-- Computable single-step level transition operator producing level `d + 1` from level `d`. -/
def nextContributionLevel (m : ℕ) (L : Finset (Finset (Fin m))) : Finset (Finset (Fin m)) :=
  L.biUnion adjacentUpSteps

/-- Definitional formula for `nextContributionLevel`. -/
theorem nextContributionLevel_def (m : ℕ) (L : Finset (Finset (Fin m))) :
    nextContributionLevel m L = L.biUnion adjacentUpSteps := (rfl)

/-- Membership criterion for `nextContributionLevel`. -/
@[simp, grind =]
theorem mem_nextContributionLevel_iff {m : ℕ} {L : Finset (Finset (Fin m))}
    {g : Finset (Fin m)} :
    g ∈ nextContributionLevel m L ↔
      ∃ f ∈ L, ∃ j₁ j₂ : Fin m, j₁ ∈ f ∧ j₂ ∉ f ∧ (j₂ : ℕ) = (j₁ : ℕ) + 1 ∧
        g = swapVar f j₁ j₂ := by simp [nextContributionLevel]

/-- Iterated contribution level `genZStratum m s d` starting from `{lowPrefixFinset m s}`. -/
def genZStratum (m s : ℕ) : ℕ → Finset (Finset (Fin m))
  | 0 => {lowPrefixFinset m s}
  | d + 1 => nextContributionLevel m (genZStratum m s d)

/-- Base level `genZStratum m s 0 = {lowPrefixFinset m s}`. -/
@[simp] theorem genZStratum_zero (m s : ℕ) :
    genZStratum m s 0 = {lowPrefixFinset m s} := (rfl)

/-- Inductive step `genZStratum m s (d + 1) = nextContributionLevel m (genZStratum m s d)`. -/
@[simp] theorem genZStratum_succ (m s d : ℕ) :
    genZStratum m s (d + 1) = nextContributionLevel m (genZStratum m s d) := (rfl)

/-- Exact list of `s * (m - s) + 1` contribution levels `d = 0, ..., s * (m - s)`. -/
def genZAllLevels (m s : ℕ) : List (Finset (Finset (Fin m))) :=
  (List.range (s * (m - s) + 1)).map (genZStratum m s)

/-- Level list from Algorithm 1's `for d ← 0 to s * (m - s)` loop (`s * (m - s) + 2` levels). -/
def genZAlgorithmLevels (m s : ℕ) : List (Finset (Finset (Fin m))) :=
  (List.range (s * (m - s) + 2)).map (genZStratum m s)

/-- Full degree-stratified contribution structure `[genZAllLevels m 0, ..., genZAllLevels m m]`. -/
def genZ (m : ℕ) : List (List (Finset (Finset (Fin m)))) :=
  (List.range (m + 1)).map (genZAllLevels m)

/-- **Level Completeness & Exactness**: for all `s ≤ m` and `d : ℕ`,
`f ∈ genZStratum m s d ↔ f.card = s ∧ monomialFreedom f = d`. -/
theorem mem_genZStratum_iff {m s d : ℕ} (hs : s ≤ m) {f : Finset (Fin m)} :
    f ∈ genZStratum m s d ↔ f.card = s ∧ monomialFreedom f = d := by
  induction d generalizing f with
  | zero =>
    rw [genZStratum_zero, Finset.mem_singleton]
    exact ⟨fun hf ↦ hf ▸ ⟨card_lowPrefixFinset hs, monomialFreedom_lowPrefixFinset m s⟩,
      fun ⟨hcard, h0⟩ ↦ eq_lowPrefixFinset_of_monomialFreedom_eq_zero hs hcard h0⟩
  | succ d ih =>
    rw [genZStratum_succ, mem_nextContributionLevel_iff]
    constructor
    · rintro ⟨g, hg, j₁, j₂, hj₁, hj₂, hsucc, rfl⟩
      rcases ih.mp hg with ⟨hg_card, hg_fr⟩
      exact ⟨hg_card ▸ card_swapVar hj₁ hj₂,
        hg_fr ▸ monomialFreedom_swapVar_succ hj₁ hj₂ hsucc⟩
    · rintro ⟨hf_card, hf_fr⟩
      obtain ⟨j₁, j₂, hj₂, hj₁, hsucc, hg_card, hg_fr⟩ :=
        exists_adjacent_down_of_monomialFreedom_pos hf_card (by omega)
      refine ⟨swapVar f j₂ j₁, ih.mpr ⟨hg_card, by omega⟩, j₁, j₂,
        mem_swapVar_iff.mpr (Or.inl rfl), ?_, hsucc, (swapVar_swapVar_eq hj₂ hj₁).symm⟩
      rw [mem_swapVar_iff]; have hne : j₂ ≠ j₁ := Fin.ne_of_gt (Fin.lt_def.mpr (by omega))
      exact fun h ↦ h.elim (fun heq ↦ hne heq) (fun ⟨_, hne2⟩ ↦ hne2 rfl)

/-- For `s ≤ m`, `genZStratum m s d` coincides with `contribLevel m s d`. -/
theorem genZStratum_eq_contribLevel {m s d : ℕ} (hs : s ≤ m) :
    genZStratum m s d = contribLevel m s d := by
  ext f; rw [mem_genZStratum_iff hs, mem_contribLevel_iff]

/-- Every level `genZStratum m s d` with `s ≤ m` and `d ≤ s * (m - s)` is nonempty. -/
theorem genZStratum_nonempty {m s d : ℕ} (hs : s ≤ m) (hd : d ≤ s * (m - s)) :
    (genZStratum m s d).Nonempty := by
  induction d with
  | zero => exact ⟨lowPrefixFinset m s, Finset.mem_singleton_self _⟩
  | succ d ih =>
    obtain ⟨f, hf⟩ := ih (Nat.le_of_succ_le hd)
    rcases (mem_genZStratum_iff hs).mp hf with ⟨hf_card, hf_fr⟩
    obtain ⟨j₁, j₂, hj₁, hj₂, hsucc, _⟩ :=
      exists_adjacent_up_of_monomialFreedom_lt hf_card (by omega)
    exact ⟨swapVar f j₁ j₂,
      mem_nextContributionLevel_iff.mpr ⟨f, hf, j₁, j₂, hj₁, hj₂, hsucc, rfl⟩⟩

/-- Union of `genZStratum m s d` over `d ∈ Finset.range (s * (m - s) + 1)` equals
`degreeStratum m s`. -/
theorem biUnion_genZStratum {m s : ℕ} (hs : s ≤ m) :
    (Finset.range (s * (m - s) + 1)).biUnion (genZStratum m s) = degreeStratum m s := by
  rw [Finset.biUnion_congr rfl fun d _ ↦ genZStratum_eq_contribLevel hs, biUnion_contribLevel]

private lemma sum_map_list_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ d ∈ Finset.range n, f d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, ih, Finset.sum_range_succ]

/-- Sum of level cardinalities across `genZAllLevels m s` equals `Nat.choose m s` for `s ≤ m`. -/
theorem sum_card_genZAllLevels {m s : ℕ} (hs : s ≤ m) :
    ((genZAllLevels m s).map Finset.card).sum = Nat.choose m s := by
  rw [genZAllLevels, List.map_map]
  change ((List.range (s * (m - s) + 1)).map (fun d ↦ (genZStratum m s d).card)).sum =
    Nat.choose m s
  rw [sum_map_list_range,
    Finset.sum_congr rfl fun d _ ↦ congrArg Finset.card (genZStratum_eq_contribLevel hs),
    sum_card_contribLevel]

/-- Trailing empty level property: `nextContributionLevel m` at `d = s * (m - s)` is `∅`. -/
theorem nextContributionLevel_top_eq_empty (m s : ℕ) :
    nextContributionLevel m (genZStratum m s (s * (m - s))) = ∅ := by
  by_cases hs : s ≤ m
  · ext f; rw [← genZStratum_succ, mem_genZStratum_iff hs]
    simp only [Finset.notMem_empty, iff_false, not_and]
    intro hcard hfr; have hle := (monomialFreedom_bounds_of_card_eq hcard).2; omega
  · have hlt : m < s := Nat.lt_of_not_ge hs
    have hsub_zero : s * (m - s) = 0 := by rw [Nat.sub_eq_zero_of_le (le_of_lt hlt), mul_zero]
    rw [hsub_zero, genZStratum_zero]; ext f; rw [mem_nextContributionLevel_iff]
    simp only [Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨g, rfl, j₁, j₂, _, hj₂, _⟩
    exact hj₂ (mem_lowPrefixFinset_iff.mpr (lt_trans j₂.2 hlt))

/-- Algorithm 1's `d = 0..s(m-s)` loop appends one trailing empty level `∅` after
`genZAllLevels m s`. -/
theorem genZAlgorithmLevels_eq_append_empty (m s : ℕ) :
    genZAlgorithmLevels m s = genZAllLevels m s ++ [∅] := by
  rw [genZAlgorithmLevels, genZAllLevels, List.range_succ, List.map_append, List.map_singleton,
    genZStratum_succ, nextContributionLevel_top_eq_empty]

/-- Length of `genZAllLevels m s` is `s * (m - s) + 1`. -/
theorem length_genZAllLevels (m s : ℕ) : (genZAllLevels m s).length = s * (m - s) + 1 := by
  simp [genZAllLevels]

/-- Length of `genZAlgorithmLevels m s` is `s * (m - s) + 2`. -/
theorem length_genZAlgorithmLevels (m s : ℕ) :
    (genZAlgorithmLevels m s).length = s * (m - s) + 2 := by simp [genZAlgorithmLevels]

/-- Level cardinalities produced by `genZAllLevels 6 2` match `[1, 1, 2, 2, 3, 2, 2, 1, 1]`. -/
theorem genZAllLevels_six_two_cards :
    (genZAllLevels 6 2).map Finset.card = [1, 1, 2, 2, 3, 2, 2, 1, 1] := by decide

/-- Level cardinalities produced by `genZAlgorithmLevels 6 2` include the trailing `0`. -/
theorem genZAlgorithmLevels_six_two_cards :
    (genZAlgorithmLevels 6 2).map Finset.card = [1, 1, 2, 2, 3, 2, 2, 1, 1, 0] := by decide

/-- LSB-first bit `j : Fin m` of an index `i : Fin (2 ^ m)`. -/
def binLSB {m : ℕ} (i : Fin (2 ^ m)) (j : Fin m) : Bool := Nat.testBit i.1 j.1

/-- Definitional formula for `binLSB`. -/
theorem binLSB_def {m : ℕ} (i : Fin (2 ^ m)) (j : Fin m) :
    binLSB i j = Nat.testBit i.1 j.1 := (rfl)

/-- MSB-first bit `idx : Fin m` (`idx = 0` is bit `m - 1`, `idx = m - 1` is bit `0`) of `i`. -/
def binMSB {m : ℕ} (i : Fin (2 ^ m)) (idx : Fin m) : Bool :=
  Nat.testBit i.1 (m - 1 - idx.1)

/-- Definitional formula for `binMSB`. -/
theorem binMSB_def {m : ℕ} (i : Fin (2 ^ m)) (idx : Fin m) :
    binMSB i idx = Nat.testBit i.1 (m - 1 - idx.1) := (rfl)

/-- Bit `j` of $\overline{\mathrm{bin}}(i) = \mathrm{bin}(\mathrm{monomialToNat}\, f)$ is `true`
if and only if `j ∈ f`. -/
theorem binLSB_monomialToNat_eq_decide {m : ℕ} (f : Finset (Fin m)) (j : Fin m) :
    binLSB (monomialToNat f) j = decide (j ∈ f) := by
  rw [binLSB_def]
  by_cases hj : j ∈ f
  · rw [decide_eq_true hj]
    exact mem_natToMonomial_iff.mp (by rwa [natToMonomial_monomialToNat])
  · rw [decide_eq_false hj]
    have hj' : j ∉ natToMonomial (monomialToNat f) := by
      rwa [natToMonomial_monomialToNat]
    cases hbit : Nat.testBit (monomialToNat f).1 j.1
    · rfl
    · exact False.elim (hj' (mem_natToMonomial_iff.mpr hbit))

private def revFin {m : ℕ} (idx : Fin m) : Fin m :=
  ⟨m - 1 - idx.1, Nat.lt_of_le_of_lt (Nat.sub_le (m - 1) idx.1)
    (Nat.sub_lt (Nat.zero_lt_of_lt idx.2) Nat.zero_lt_one)⟩

private lemma revFin_val {m : ℕ} (idx : Fin m) : (revFin idx).1 = m - 1 - idx.1 := (rfl)

private lemma binMSB_subchannelIndex_revFin {m : ℕ} (f : Finset (Fin m)) (idx : Fin m) :
    binMSB (subchannelIndex f) idx = decide (revFin idx ∉ f) := by
  rw [binMSB_def, subchannelIndex_def, monomialEquivFin_apply]
  have h := binLSB_monomialToNat_eq_decide (Finset.univ \ f) (revFin idx)
  rw [binLSB_def, revFin_val] at h; rw [h]; simp

/-- MSB-first bit `idx` of `subchannelIndex f` equals `decide (k ∉ f)` for the complementary
position `k.1 = m - 1 - idx.1`. -/
theorem binMSB_subchannelIndex_eq_decide {m : ℕ} (f : Finset (Fin m)) (idx k : Fin m)
    (hk : k.1 = m - 1 - idx.1) :
    binMSB (subchannelIndex f) idx = decide (k ∉ f) := by
  have heq : revFin idx = k := Fin.ext hk.symm
  rw [binMSB_subchannelIndex_revFin, heq]

/-- Initial sub-channel index in Algorithm 1: `subchannelIndex (lowPrefixFinset m s)`
has MSB-first binary vector `[1] × (m - s) + [0] × s`. -/
theorem binMSB_subchannelIndex_lowPrefixFinset (m s : ℕ) (idx : Fin m) :
    binMSB (subchannelIndex (lowPrefixFinset m s)) idx =
      decide (idx.1 < m - s) := by
  rw [binMSB_subchannelIndex_revFin, decide_eq_decide, mem_lowPrefixFinset_iff, revFin_val]
  omega

/-- Decimal value of `subchannelIndex (lowPrefixFinset m s)` for `s ≤ m` equals
`2 ^ m - 2 ^ s`. -/
theorem subchannelIndex_lowPrefixFinset_val {m s : ℕ}
    (hs : s ≤ m) :
    (subchannelIndex (lowPrefixFinset m s)).1 = 2 ^ m - 2 ^ s := by
  rw [subchannelIndex_val, monomialToNat_val]
  have hsum_low : ∑ j ∈ lowPrefixFinset m s, 2 ^ (j : ℕ) = 2 ^ s - 1 := by
    have himg : (lowPrefixFinset m s).image Fin.val = Finset.range s := by
      ext x; simp only [Finset.mem_image, mem_lowPrefixFinset_iff, Finset.mem_range]
      exact ⟨fun ⟨j, hj, h⟩ ↦ h ▸ hj, fun hx ↦ ⟨⟨x, lt_of_lt_of_le hx hs⟩, hx, rfl⟩⟩
    rw [← Finset.sum_image (fun a _ b _ h ↦ Fin.ext h), himg, Nat.geomSum_eq (by omega) s]; simp
  have hpows : 2 ^ s ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hs
  have hpos : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  omega

/-- Adjacent upward variable swap `swapVar f j₁ j₂` (`j₁ ∈ f`, `j₂ ∉ f`, `(j₂ : ℕ) = (j₁ : ℕ) + 1`)
increases `(monomialToNat f).1` by `2 ^ (j₁ : ℕ)`. -/
theorem monomialToNat_swapVar_succ {m : ℕ} {f : Finset (Fin m)} {j₁ j₂ : Fin m}
    (hj₁ : j₁ ∈ f) (hj₂ : j₂ ∉ f) (hsucc : (j₂ : ℕ) = (j₁ : ℕ) + 1) :
    (monomialToNat (swapVar f j₁ j₂)).1 =
      (monomialToNat f).1 + 2 ^ (j₁ : ℕ) := by
  have hj₂_er : j₂ ∉ f.erase j₁ := fun h ↦ hj₂ (Finset.erase_subset j₁ f h)
  rw [monomialToNat_val, swapVar_def, Finset.sum_insert hj₂_er, monomialToNat_val]
  have hf_sum : 2 ^ (j₁ : ℕ) + ∑ j ∈ f.erase j₁, 2 ^ (j : ℕ) = ∑ j ∈ f, 2 ^ (j : ℕ) :=
    Finset.add_sum_erase f (fun j : Fin m ↦ 2 ^ (j : ℕ)) hj₁
  have hpow : 2 ^ (j₂ : ℕ) = 2 ^ (j₁ : ℕ) + 2 ^ (j₁ : ℕ) := by rw [hsucc, pow_succ]; omega
  omega

/-- On $\overline{\mathrm{bin}}(i) = \mathrm{bin}(\mathrm{monomialToNat}\, f)$, `swapVar f j₁ j₂`
(`j₁ ∈ f`, `j₂ ∉ f`, `j₂ = j₁ + 1`) sets bit `j₂` from `0` to `1` and bit `j₁` from `1` to `0`. -/
theorem binLSB_monomialToNat_swapVar_succ {m : ℕ} {f : Finset (Fin m)} {j₁ j₂ : Fin m}
    (hj₁ : j₁ ∈ f) (hj₂ : j₂ ∉ f) (hsucc : (j₂ : ℕ) = (j₁ : ℕ) + 1) :
    binLSB (monomialToNat f) j₁ = true ∧
      binLSB (monomialToNat f) j₂ = false ∧
      binLSB (monomialToNat (swapVar f j₁ j₂)) j₁ = false ∧
      binLSB (monomialToNat (swapVar f j₁ j₂)) j₂ = true ∧
      ∀ k : Fin m, k ≠ j₁ → k ≠ j₂ →
        binLSB (monomialToNat (swapVar f j₁ j₂)) k =
          binLSB (monomialToNat f) k := by
  have hne : j₁ ≠ j₂ := Fin.ne_of_lt (Fin.lt_def.mpr (by omega))
  simp only [binLSB_monomialToNat_eq_decide, mem_swapVar_iff]
  refine ⟨decide_eq_true hj₁, decide_eq_false hj₂, by simp [hne], by simp,
    fun k hk₁ hk₂ ↦ by simp [hk₁, hk₂]⟩

/-- Adjacent upward variable swap `swapVar f j₁ j₂` (`j₁ ∈ f`, `j₂ ∉ f`, `(j₂ : ℕ) = (j₁ : ℕ) + 1`)
decreases `(subchannelIndex f).1` by `2 ^ (j₁ : ℕ)`. -/
theorem subchannelIndex_swapVar_succ {m : ℕ} {f : Finset (Fin m)} {j₁ j₂ : Fin m}
    (hj₁ : j₁ ∈ f) (hj₂ : j₂ ∉ f) (hsucc : (j₂ : ℕ) = (j₁ : ℕ) + 1) :
    (subchannelIndex (swapVar f j₁ j₂)).1 =
      (subchannelIndex f).1 - 2 ^ (j₁ : ℕ) := by
  rw [subchannelIndex_val, subchannelIndex_val,
    monomialToNat_swapVar_succ hj₁ hj₂ hsucc]
  omega

/-- On the MSB-first binary array of `i = subchannelIndex f` (`idx = m - 1 - j₁`),
`swapVar f j₁ j₂` corresponds to `f[idx] = 0, f[idx - 1] = 1 ↦ g[idx] ← 1, g[idx - 1] ← 0`. -/
theorem binMSB_subchannelIndex_swapVar_succ {m : ℕ} {f : Finset (Fin m)} {j₁ j₂ : Fin m}
    (hj₁ : j₁ ∈ f) (hj₂ : j₂ ∉ f) (hsucc : (j₂ : ℕ) = (j₁ : ℕ) + 1) :
    let idx : Fin m := ⟨m - 1 - j₁.1, by omega⟩
    let idxPred : Fin m := ⟨idx.1 - 1, by omega⟩
    0 < idx.1 ∧
      binMSB (subchannelIndex f) idx = false ∧
      binMSB (subchannelIndex f) idxPred = true ∧
      binMSB (subchannelIndex (swapVar f j₁ j₂)) idx = true ∧
      binMSB (subchannelIndex (swapVar f j₁ j₂)) idxPred = false ∧
      ∀ idx' : Fin m, idx' ≠ idx → idx' ≠ idxPred →
        binMSB (subchannelIndex (swapVar f j₁ j₂)) idx' =
          binMSB (subchannelIndex f) idx' := by
  intro idx idxPred
  have h1 : revFin idx = j₁ := by ext; dsimp [revFin, idx]; omega
  have h2 : revFin idxPred = j₂ := by ext; dsimp [revFin, idxPred, idx]; omega
  have hnot : j₁ ∉ swapVar f j₁ j₂ := by
    rw [mem_swapVar_iff]; rintro (h | ⟨_, h⟩)
    · exact (Fin.ne_of_lt (Fin.lt_def.mpr (by omega))) h.symm
    · exact h rfl
  refine ⟨by dsimp [idx]; omega, ?_, ?_, ?_, ?_, fun idx' hne1 hne2 ↦ ?_⟩
  · rw [binMSB_subchannelIndex_revFin, h1]; exact decide_eq_false (not_not.mpr hj₁)
  · rw [binMSB_subchannelIndex_revFin, h2]; exact decide_eq_true hj₂
  · rw [binMSB_subchannelIndex_revFin, h1]; exact decide_eq_true hnot
  · rw [binMSB_subchannelIndex_revFin, h2]
    exact decide_eq_false (not_not.mpr (mem_swapVar_iff.mpr (Or.inl rfl)))
  · rw [binMSB_subchannelIndex_revFin, binMSB_subchannelIndex_revFin, decide_eq_decide,
      mem_swapVar_iff]
    have hkj₁ : revFin idx' ≠ j₁ := fun h ↦
      hne1 (by ext; have := congrArg Fin.val h; dsimp [revFin, idx] at *; omega)
    have hkj₂ : revFin idx' ≠ j₂ := fun h ↦
      hne2 (by ext; have := congrArg Fin.val h; dsimp [revFin, idxPred, idx] at *; omega)
    tauto

/-- Sub-channel index image of a monomial level `L` via `subchannelIndex`. -/
noncomputable def subchannelLevel {m : ℕ} (L : Finset (Finset (Fin m))) :
    Finset (Fin (2 ^ m)) := L.image subchannelIndex

/-- Sub-channel indices in `subchannelLevel (genZStratum m s d)` (`s ≤ m`) are precisely those
of binary Hamming weight `m - s` whose associated monomial has freedom `d`. -/
theorem mem_subchannelLevel_genZStratum_iff {m s d : ℕ} (hs : s ≤ m) {i : Fin (2 ^ m)} :
    i ∈ subchannelLevel (genZStratum m s d) ↔
      (natToMonomial i).card = m - s ∧
        monomialFreedom (Finset.univ \ natToMonomial i) = d := by
  rw [subchannelLevel, Finset.mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩
    rcases (mem_genZStratum_iff hs).mp hf with ⟨hcard, hfr⟩
    rw [subchannelIndex_def, monomialEquivFin_apply,
      natToMonomial_monomialToNat,
      (by ext j; simp : Finset.univ \ (Finset.univ \ f) = f),
      Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard]
    exact ⟨rfl, hfr⟩
  · rintro ⟨hcard, hfr⟩
    let f : Finset (Fin m) := Finset.univ \ natToMonomial i
    have hf_card : f.card = s := by
      have hle : (natToMonomial i).card ≤ m := by
        simpa using Finset.card_le_univ (natToMonomial i)
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard]; omega
    exact ⟨f, (mem_genZStratum_iff hs).mpr ⟨hf_card, hfr⟩,
      (subchannelIndexEquiv m).right_inv i⟩

/-- Computable adjacent bit-swap children of a sub-channel index `i : Fin (2 ^ m)` matching
Algorithm 1's `f[idx] = 0 ∧ idx > 0 ∧ f[idx - 1] = 1 ↦ g[idx] ← 1, g[idx - 1] ← 0` in MSB-first
indexing. -/
def subchannelAdjacentSwaps {m : ℕ} (i : Fin (2 ^ m)) : Finset (Fin (2 ^ m)) :=
  (Finset.univ.filter fun idx : Fin m ↦
    0 < idx.1 ∧ binMSB i idx = false ∧
      binMSB i ⟨idx.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le idx.1 1) idx.2⟩ = true).image
    fun idx ↦ ⟨i.1 - 2 ^ (m - 1 - idx.1), Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩

/-- Exact equivalence between `subchannelLevel (adjacentUpSteps f)` and
`subchannelAdjacentSwaps (subchannelIndex f)`. -/
theorem subchannelLevel_adjacentUpSteps_eq {m : ℕ} (f : Finset (Fin m)) :
    subchannelLevel (adjacentUpSteps f) =
      subchannelAdjacentSwaps (subchannelIndex f) := by
  ext i'
  simp only [subchannelLevel, Finset.mem_image, mem_adjacentUpSteps_iff, subchannelAdjacentSwaps,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨g, ⟨j₁, j₂, hj₁, hj₂, hsucc, rfl⟩, rfl⟩
    have hbit := binMSB_subchannelIndex_swapVar_succ hj₁ hj₂ hsucc
    let idx : Fin m := ⟨m - 1 - j₁.1, by omega⟩
    refine ⟨idx, ⟨hbit.1, hbit.2.1, hbit.2.2.1⟩, Fin.ext ?_⟩
    change (subchannelIndex f).1 - 2 ^ (m - 1 - idx.1) =
      (subchannelIndex (swapVar f j₁ j₂)).1
    rw [subchannelIndex_swapVar_succ hj₁ hj₂ hsucc,
      (by dsimp [idx]; omega : m - 1 - idx.1 = j₁.1)]
  · rintro ⟨idx, ⟨hpos, h0, h1⟩, rfl⟩
    let idxPred : Fin m := ⟨idx.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le idx.1 1) idx.2⟩
    have hsucc : (revFin idxPred : ℕ) = (revFin idx : ℕ) + 1 := by
      dsimp [revFin, idxPred]; omega
    have hj₁ : revFin idx ∈ f := by
      have h := binMSB_subchannelIndex_revFin f idx; rw [h0] at h
      by_contra hnot; rw [decide_eq_true hnot] at h; contradiction
    have hj₂ : revFin idxPred ∉ f := by
      have h := binMSB_subchannelIndex_revFin f idxPred; rw [h1] at h
      exact of_decide_eq_true h.symm
    refine ⟨swapVar f (revFin idx) (revFin idxPred),
      ⟨revFin idx, revFin idxPred, hj₁, hj₂, hsucc, rfl⟩, Fin.ext ?_⟩
    change (subchannelIndex (swapVar f (revFin idx) (revFin idxPred))).1 =
      (subchannelIndex f).1 - 2 ^ (m - 1 - idx.1)
    rw [subchannelIndex_swapVar_succ hj₁ hj₂ hsucc, revFin_val]

end AlgorithmGenZAndBinarySwap

end Papers.arxiv_2506_15467
