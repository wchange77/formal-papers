module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibin Xie, Minquan Cheng, Yongbing Zhang,
   "Freshness-Optimal Caching for Information Updating Systems with Limited Cache Storage
   Capacity", arXiv:2012.14323 (v1), https://arxiv.org/abs/2012.14323v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2012_14323.WaterFilling

import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Active-Set Water-Filling Algorithm (RUPA)

Formalizes the Relay-Optimal Request Update Rate Policy Under Total Update Rate Constraint
Algorithm (RUPA, Algorithm 1) via ratio sorting and iterative active-set pruning, proving exact
Karush–Kuhn–Tucker satisfaction, global optimality, budget saturation, invariance under positive
weight scaling, and reduction to the one-shot closed form in the interior regime.

## Main declarations

- `Papers.arxiv_2012_14323.rupaSortedList`, `rupaLoop`, `rupa`: ratio sorting and sequential
  active-set water-filling elimination algorithm.
- `Papers.arxiv_2012_14323.rupa_isWaterFillingKKT`, `rupa_isBudgetFeasible`,
  `rupa_isGlobalMax`, `rupa_sum_eq_of_exists_pos`: KKT satisfaction, primal feasibility, global
  optimality, and budget saturation of `rupa`.
- `Papers.arxiv_2012_14323.rupa_const_mul_eq`, `rupa_closed_form_of_interior`: positive scalar
  weight invariance and interior closed-form formula for `rupa`.

## Source correspondence

Source file: `Freshness-2020-12-25.tex` (`arXiv:2012.14323v1`):

- Section III.C Algorithm 1 (RUPA): `rupaSortedList`, `rupaLoop`, `rupa`,
  `rupa_isWaterFillingKKT`, `rupa_isBudgetFeasible`, `rupa_isGlobalMax`,
  `rupa_sum_eq_of_exists_pos`, `rupa_const_mul_eq`.
- Section III.C & Appendix A:
  `rupa_closed_form_of_interior`.

## Formalization Notes

Algorithm 1 (`rupa`) is exact for every nonnegative weight vector `c`, budget `G ≥ 0`, and positive
rate vector `s > 0`; see `README.md#formalization-notes` for why active-set pruning cannot be
omitted in general and why network-level optimality weights `c` by request probabilities.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2012_14323

section RUPA

variable {S : Type*}

/-- Sorts finite index type `S` in non-descending order of the ratio $c_j / s_j$. -/
def rupaSortedList [Fintype S] (c s : S → ℝ) : List S := by
  classical
  exact Finset.univ.toList.mergeSort (fun i j ↦ decide (c i / s i ≤ c j / s j))

/-- `rupaSortedList` is a permutation of `Finset.univ.toList` ordered pairwise by `c / s`. -/
lemma rupaSortedList_perm_and_pairwise [Fintype S] (c s : S → ℝ) :
    (rupaSortedList c s).Perm Finset.univ.toList ∧
      List.Pairwise (fun i j ↦ c i / s i ≤ c j / s j) (rupaSortedList c s) := by
  refine ⟨?_, ?_⟩
  · simpa [rupaSortedList] using
      (List.mergeSort_perm Finset.univ.toList (fun i j ↦ decide (c i / s i ≤ c j / s j)))
  · have hp := List.pairwise_mergeSort'
      (r := fun i j ↦ c i / s i ≤ c j / s j) Finset.univ.toList
    simpa [rupaSortedList] using hp

/-- Sequential water-filling elimination loop on a ratio-sorted list of items, pruning inactive
zero-rate items while updating `(α, β)` and assigning active rates
$(\beta / \alpha) \sqrt{c_j s_j} - s_j$. -/
def rupaLoop (c s : S → ℝ) : List S → ℝ → ℝ → List (S × ℝ)
  | [], _, _ => []
  | j :: rest, α, β =>
    if c j / s j ≤ (α / β) ^ 2 then
      (j, 0) :: rupaLoop c s rest (α - Real.sqrt (c j * s j)) (β - s j)
    else
      (j, (β / α) * Real.sqrt (c j * s j) - s j) :: rupaLoop c s rest α β

/-- When `(α / β) ^ 2 < c j / s j` on a sorted list, `rupaLoop` takes the active branch on every
item in `l` with constant `(α, β)`. -/
private lemma rupaLoop_all_active {c s : S → ℝ} {l : List S} {α β : ℝ}
    (hsort : List.Pairwise (fun i j ↦ c i / s i ≤ c j / s j) l)
    (hgt : ∀ j ∈ l, (α / β) ^ 2 < c j / s j) :
    rupaLoop c s l α β = l.map (fun j ↦ (j, (β / α) * Real.sqrt (c j * s j) - s j)) := by
  induction l with
  | nil => rfl
  | cons j rest ih =>
    have hj : ¬ c j / s j ≤ (α / β) ^ 2 :=
      not_le.mpr (hgt j (List.mem_cons.mpr (Or.inl rfl)))
    rw [rupaLoop, ite_eq_right (fun h ↦ absurd h hj), List.map_cons,
      ih (List.pairwise_cons.mp hsort).2 (fun m hm ↦ hgt m (List.mem_cons_of_mem j hm))]

/-- Inductive invariant for `rupaLoop` on a sorted list `l` with `α = ∑_{j ∈ l} √(c_j s_j)` and
`β = G + ∑_{j ∈ l} s_j`. -/
private lemma rupaLoop_spec {c s : S → ℝ} {l : List S} {G : ℝ}
    (hG : 0 ≤ G)
    (hc : ∀ j ∈ l, 0 ≤ c j)
    (hs : ∀ j ∈ l, 0 < s j)
    (hsort : List.Pairwise (fun i j ↦ c i / s i ≤ c j / s j) l) :
    let α := (l.map fun j ↦ Real.sqrt (c j * s j)).sum
    let β := G + (l.map s).sum
    let out := rupaLoop c s l α β
    out.map Prod.fst = l ∧
    (∀ p ∈ out, 0 ≤ p.2) ∧
    (out.map Prod.snd).sum ≤ G ∧
    ∃ δ : ℝ, 0 ≤ δ ∧
      δ * (G - (out.map Prod.snd).sum) = 0 ∧
      (∀ p ∈ out, c p.1 * s p.1 / (p.2 + s p.1) ^ 2 ≤ δ) ∧
      (∀ p ∈ out, 0 < p.2 → c p.1 * s p.1 / (p.2 + s p.1) ^ 2 = δ) ∧
      (l ≠ [] → (α / β) ^ 2 ≤ δ) := by
  induction l with
  | nil =>
    dsimp only
    simp only [List.map_nil, List.sum_nil, add_zero, rupaLoop, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, true_and, sub_zero, ne_eq, not_true_eq_false]
    exact ⟨hG, 0, le_rfl, zero_mul _, trivial⟩
  | cons j rest ih =>
    dsimp only at ih ⊢
    obtain ⟨hj_rest, hsort_rest⟩ := List.pairwise_cons.mp hsort
    have hcj : 0 ≤ c j := hc j (List.mem_cons.mpr (Or.inl rfl))
    have hsj : 0 < s j := hs j (List.mem_cons.mpr (Or.inl rfl))
    have hcrest : ∀ m ∈ rest, 0 ≤ c m := fun m hm ↦ hc m (List.mem_cons_of_mem j hm)
    have hsrest : ∀ m ∈ rest, 0 < s m := fun m hm ↦ hs m (List.mem_cons_of_mem j hm)
    have ih' := ih hcrest hsrest hsort_rest
    set aj := Real.sqrt (c j * s j)
    set bj := s j
    set α' := (rest.map fun m ↦ Real.sqrt (c m * s m)).sum
    set β' := G + (rest.map s).sum
    have haj : 0 ≤ aj := Real.sqrt_nonneg _
    have hα'_nn : 0 ≤ α' := List.sum_nonneg fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨m, _, rfl⟩
      exact Real.sqrt_nonneg _
    have hβ_pos : 0 < bj + β' := by
      have : 0 ≤ (rest.map s).sum := List.sum_nonneg fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨m, hm, rfl⟩
        exact (hsrest m hm).le
      linarith
    have ha_sq : aj ^ 2 = c j * s j := Real.sq_sqrt (mul_nonneg hcj hsj.le)
    have hα_eq : ((j :: rest).map fun m ↦ Real.sqrt (c m * s m)).sum - aj = α' := by
      simp [aj, α']
    have hβ_eq : G + ((j :: rest).map s).sum - bj = β' := by
      simp [bj, β']
      ring
    by_cases hcond : c j / s j ≤
        (((j :: rest).map fun m ↦ Real.sqrt (c m * s m)).sum / (G + ((j :: rest).map s).sum)) ^ 2
    · have hstep :
          rupaLoop c s (j :: rest) (((j :: rest).map fun m ↦ Real.sqrt (c m * s m)).sum)
            (G + ((j :: rest).map s).sum) = (j, 0) :: rupaLoop c s rest α' β' := by
        rw [rupaLoop]
        simp only [hcond, ↓reduceIte]
        rw [hα_eq, hβ_eq]
      rw [hstep]
      simp only [List.map_cons, List.sum_cons, zero_add]
      have hratio_le : aj / bj ≤ (aj + α') / (bj + β') := by
        have hsq_le : (aj / bj) ^ 2 ≤ ((aj + α') / (bj + β')) ^ 2 := by
          have h1 : (aj / bj) ^ 2 = c j / s j := by
            dsimp only [bj]
            rw [div_pow, ha_sq]
            field_simp [hsj.ne']
          rw [h1]
          have h2 :
              (((j :: rest).map fun m ↦ Real.sqrt (c m * s m)).sum /
                (G + ((j :: rest).map s).sum)) ^ 2 = ((aj + α') / (bj + β')) ^ 2 := by
            simp only [aj, bj, α', β', List.map_cons, List.sum_cons]
            ring
          linarith
        have hrhs_nn : 0 ≤ (aj + α') / (bj + β') := div_nonneg (by linarith) hβ_pos.le
        have hdiff : ((aj + α') / (bj + β') - aj / bj) *
            ((aj + α') / (bj + β') + aj / bj) ≥ 0 := by nlinarith
        have hsum_pos : 0 < (aj + α') / (bj + β') + aj / bj ∨
            ((aj + α') / (bj + β') = 0 ∧ aj / bj = 0) := by
          rcases eq_or_lt_of_le (div_nonneg haj hsj.le) with h0 | hpos
          · rcases eq_or_lt_of_le hrhs_nn with h0' | hpos'
            · exact Or.inr ⟨h0'.symm, h0.symm⟩
            · exact Or.inl (by linarith)
          · exact Or.inl (by linarith)
        rcases hsum_pos with hpos | ⟨h0', h0⟩ <;> nlinarith
      cases rest with
      | nil =>
        have hcond0 : c j / s j ≤ (aj / (G + bj)) ^ 2 := by simpa [aj, bj] using hcond
        simp only [rupaLoop, List.map_nil, List.sum_nil, add_zero, ne_eq, reduceCtorEq,
          not_false_eq_true]
        refine ⟨trivial, ?_, hG, c j / s j, div_nonneg hcj hsj.le, ?_, ?_, ?_, ?_⟩
        · simp
        · by_cases hG0 : G = 0
          · simp [hG0]
          · have hGpos : 0 < G := lt_of_le_of_ne hG (Ne.symm hG0)
            have haj0 : aj = 0 := by
              by_contra hne
              have haj_pos : 0 < aj := lt_of_le_of_ne haj (Ne.symm hne)
              have hlt : (aj / (G + bj)) ^ 2 < (aj / bj) ^ 2 := by
                have hlt1 : aj / (G + bj) < aj / bj := by
                  rw [div_lt_div_iff₀ (by linarith) hsj]
                  nlinarith
                have hnn1 : 0 ≤ aj / (G + bj) := div_nonneg haj (by linarith)
                nlinarith
              have h1 : (aj / bj) ^ 2 = c j / s j := by
                dsimp only [bj]
                rw [div_pow, ha_sq]
                field_simp [hsj.ne']
              linarith
            have hcj0 : c j = 0 := by
              have : c j * s j = 0 := by
                have := congr_arg (· ^ 2) haj0
                rw [ha_sq] at this
                simpa using this
              exact (mul_eq_zero.mp this).resolve_right hsj.ne'
            simp [hcj0]
        · intro p hp
          rcases List.mem_singleton.mp hp with rfl
          have : c j * s j / (0 + s j) ^ 2 = c j / s j := by
            rw [zero_add, sq, mul_div_mul_right _ _ hsj.ne']
          rw [this]
        · intro p hp hpos
          rcases List.mem_singleton.mp hp with rfl
          exact absurd hpos (lt_irrefl 0)
        · intro _
          have h1 : (aj / bj) ^ 2 = c j / s j := by
            dsimp only [bj]
            rw [div_pow, ha_sq]
            field_simp [hsj.ne']
          have hle1 : aj / (G + bj) ≤ aj / bj :=
            div_le_div_of_nonneg_left haj hsj (by linarith)
          have hnn1 : 0 ≤ aj / (G + bj) := div_nonneg haj (by linarith)
          change (aj / (G + bj)) ^ 2 ≤ c j / s j
          nlinarith
      | cons m rest' =>
        have hβ'_pos : 0 < β' := by
          have : 0 < ((m :: rest').map s).sum := by
            simp only [List.map_cons, List.sum_cons]
            have : 0 ≤ (rest'.map s).sum := List.sum_nonneg fun x hx ↦ by
              rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
              exact (hsrest r (List.mem_cons_of_mem m hr)).le
            linarith [hsrest m (List.mem_cons.mpr (Or.inl rfl))]
          linarith
        have hα_mono : (aj + α') / (bj + β') ≤ α' / β' := by
          rw [div_le_div_iff₀ hβ_pos hβ'_pos]
          rw [div_le_div_iff₀ hsj hβ_pos] at hratio_le
          nlinarith
        have hsq_mono : ((aj + α') / (bj + β')) ^ 2 ≤ (α' / β') ^ 2 := by
          have h1 : 0 ≤ (aj + α') / (bj + β') := div_nonneg (by linarith) hβ_pos.le
          nlinarith
        obtain ⟨ih_fst, ih_nn, ih_sum, δ, hδ_nn, hδ_comp, ih_le, ih_eq, ih_lb⟩ := ih'
        refine ⟨by simp [ih_fst], ?_, ih_sum, δ, hδ_nn, hδ_comp, ?_, ?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact le_rfl
          · exact ih_nn p hp'
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · have h1 : c j * s j / (0 + s j) ^ 2 = c j / s j := by
              rw [zero_add, sq, mul_div_mul_right _ _ hsj.ne']
            rw [h1]
            have hlb := ih_lb (List.cons_ne_nil m rest')
            have hc' : c j / s j ≤ ((aj + α') / (bj + β')) ^ 2 := by
              have h2 :
                  (((j :: m :: rest').map fun r ↦ Real.sqrt (c r * s r)).sum /
                    (G + ((j :: m :: rest').map s).sum)) ^ 2 = ((aj + α') / (bj + β')) ^ 2 := by
                simp only [aj, bj, α', β', List.map_cons, List.sum_cons]
                ring
              linarith
            linarith
          · exact ih_le p hp'
        · intro p hp hpos
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact absurd hpos (lt_irrefl 0)
          · exact ih_eq p hp' hpos
        · intro _
          have hlb := ih_lb (List.cons_ne_nil m rest')
          have h1 :
              ((Real.sqrt (c j * s j) + (List.map (fun j ↦ Real.sqrt (c j * s j))
                (m :: rest')).sum) / (G + (s j + (List.map s (m :: rest')).sum))) ^ 2 =
              ((aj + α') / (bj + β')) ^ 2 := by
            simp only [aj, bj, α', β']
            ring
          rw [h1]
          linarith
    · set α := ((j :: rest).map fun m ↦ Real.sqrt (c m * s m)).sum
      set β := G + ((j :: rest).map s).sum
      have hgt_j : (α / β) ^ 2 < c j / s j := not_le.mp hcond
      have hgt_all : ∀ m ∈ j :: rest, (α / β) ^ 2 < c m / s m := by
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact hgt_j
        · exact lt_of_lt_of_le hgt_j (hj_rest m hm')
      have hα_pos : 0 < α := by
        have hcj_pos : 0 < c j := by
          by_contra hle0
          have h0 : c j = 0 := le_antisymm (not_lt.mp hle0) hcj
          have : 0 ≤ (α / β) ^ 2 := sq_nonneg _
          rw [h0, zero_div] at hgt_j
          linarith
        have haj_pos : 0 < aj := Real.sqrt_pos.mpr (mul_pos hcj_pos hsj)
        have : α = aj + α' := by simp [α, aj, α']
        linarith
      have hβ_pos' : 0 < β := by
        simp only [β, List.map_cons, List.sum_cons]
        linarith
      have hout : rupaLoop c s (j :: rest) α β =
          (j :: rest).map (fun m ↦ (m, (β / α) * Real.sqrt (c m * s m) - s m)) :=
        rupaLoop_all_active hsort hgt_all
      change (rupaLoop c s (j :: rest) α β).map Prod.fst = j :: rest ∧
        (∀ p ∈ rupaLoop c s (j :: rest) α β, 0 ≤ p.2) ∧
        ((rupaLoop c s (j :: rest) α β).map Prod.snd).sum ≤ G ∧
        ∃ δ : ℝ, 0 ≤ δ ∧
          δ * (G - ((rupaLoop c s (j :: rest) α β).map Prod.snd).sum) = 0 ∧
          (∀ p ∈ rupaLoop c s (j :: rest) α β, c p.1 * s p.1 / (p.2 + s p.1) ^ 2 ≤ δ) ∧
          (∀ p ∈ rupaLoop c s (j :: rest) α β, 0 < p.2 → c p.1 * s p.1 / (p.2 + s p.1) ^ 2 = δ) ∧
          (j :: rest ≠ [] → (α / β) ^ 2 ≤ δ)
      rw [hout]
      have hpos_m : ∀ m ∈ j :: rest, 0 < (β / α) * Real.sqrt (c m * s m) - s m := by
        intro m hm
        have hcm : 0 ≤ c m := hc m hm
        have hsm : 0 < s m := hs m hm
        have hgm : (α / β) ^ 2 < c m / s m := hgt_all m hm
        have hcm_pos : 0 < c m := by
          by_contra hle0
          have h0 : c m = 0 := le_antisymm (not_lt.mp hle0) hcm
          have : 0 ≤ (α / β) ^ 2 := sq_nonneg _
          rw [h0, zero_div] at hgm
          linarith
        have ham_pos : 0 < Real.sqrt (c m * s m) := Real.sqrt_pos.mpr (mul_pos hcm_pos hsm)
        have hsq_rhs : (Real.sqrt (c m * s m) / s m) ^ 2 = c m / s m := by
          rw [div_pow, Real.sq_sqrt (mul_nonneg hcm hsm.le)]
          field_simp [hsm.ne']
        have hlin_lt : α / β < Real.sqrt (c m * s m) / s m := by
          have h1 : 0 ≤ α / β := div_nonneg hα_pos.le hβ_pos'.le
          have h2 : 0 ≤ Real.sqrt (c m * s m) / s m := div_nonneg ham_pos.le hsm.le
          nlinarith
        rw [div_lt_div_iff₀ hβ_pos' hsm] at hlin_lt
        have hdiv : s m < (β / α) * Real.sqrt (c m * s m) := by
          rw [div_mul_eq_mul_div, lt_div_iff₀ hα_pos]
          linarith
        linarith
      have hsum_eq :
          (((j :: rest).map (fun m ↦ (m, (β / α) * Real.sqrt (c m * s m) - s m))).map
            Prod.snd).sum = G := by
        rw [List.map_map]
        have hsplit : ∀ l₀ : List S,
            (l₀.map (fun m ↦ (β / α) * Real.sqrt (c m * s m) - s m)).sum =
              (β / α) * (l₀.map fun m ↦ Real.sqrt (c m * s m)).sum - (l₀.map s).sum := by
          intro l₀
          induction l₀ with
          | nil => simp
          | cons u us ihu =>
            simp only [List.map_cons, List.sum_cons, ihu]
            ring
        have hβ_sub : ((j :: rest).map s).sum = β - G := by simp only [β]; ring
        change ((j :: rest).map (fun m ↦ (β / α) * Real.sqrt (c m * s m) - s m)).sum = G
        rw [hsplit (j :: rest)]
        change (β / α) * α - ((j :: rest).map s).sum = G
        rw [hβ_sub]
        field_simp [hα_pos.ne']
        ring
      have hactive_eq : ∀ m ∈ j :: rest,
          c m * s m / (((β / α) * Real.sqrt (c m * s m) - s m) + s m) ^ 2 = (α / β) ^ 2 := by
        intro m hm
        have hcm : 0 ≤ c m := hc m hm
        have hsm : 0 < s m := hs m hm
        have hcm_pos : 0 < c m := by
          by_contra hle0
          have h0 : c m = 0 := le_antisymm (not_lt.mp hle0) hcm
          have hgm := hgt_all m hm
          have : 0 ≤ (α / β) ^ 2 := sq_nonneg _
          rw [h0, zero_div] at hgm
          linarith
        rw [sub_add_cancel, mul_pow, Real.sq_sqrt (mul_nonneg hcm hsm.le)]
        field_simp [hα_pos.ne', hβ_pos'.ne', hcm_pos.ne', hsm.ne']
      refine ⟨by simp [List.map_map, Function.comp_def], ?_, le_of_eq hsum_eq,
        (α / β) ^ 2, sq_nonneg _, ?_, ?_, ?_, fun _ ↦ le_rfl⟩
      · intro p hp
        rcases List.mem_map.mp hp with ⟨m, hm, rfl⟩
        exact (hpos_m m hm).le
      · rw [hsum_eq, sub_self, mul_zero]
      · intro p hp
        rcases List.mem_map.mp hp with ⟨m, hm, rfl⟩
        exact le_of_eq (hactive_eq m hm)
      · intro p hp _
        rcases List.mem_map.mp hp with ⟨m, hm, rfl⟩
        exact hactive_eq m hm

/-- Optimal water-filling allocation returned by sorting `S` in non-descending order of
`c j / s j` and executing `rupaLoop`. -/
def rupa [Fintype S] (c s : S → ℝ) (G : ℝ) : S → ℝ := by
  classical
  let l := rupaSortedList c s
  let α := (l.map fun j ↦ Real.sqrt (c j * s j)).sum
  let β := G + (l.map s).sum
  let out := rupaLoop c s l α β
  exact fun j ↦ (out.find? (fun p ↦ decide (p.1 = j))).elim 0 Prod.snd

private lemma eq_of_mem_of_nodup_fst {α β : Type*} :
    ∀ {l : List (α × β)}, (l.map Prod.fst).Nodup →
      ∀ {p q : α × β}, p ∈ l → q ∈ l → p.1 = q.1 → p = q
  | [], _, _, _, hp, _, _ => absurd hp (List.not_mem_nil)
  | x :: xs, hnodup, p, q, hp, hq, hpq => by
    rw [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hp with rfl | hp'
    · rcases List.mem_cons.mp hq with rfl | hq'
      · rfl
      · exact absurd (hpq ▸ List.mem_map_of_mem hq') hnodup.1
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact absurd (hpq.symm ▸ List.mem_map_of_mem hp') hnodup.1
      · exact eq_of_mem_of_nodup_fst hnodup.2 hp' hq' hpq

/-- `rupa` produces a water-filling KKT point for every `G ≥ 0`, `c ≥ 0`, and `s > 0`. -/
theorem rupa_isWaterFillingKKT [Fintype S] {c s : S → ℝ} {G : ℝ}
    (hG : 0 ≤ G) (hc : ∀ j : S, 0 ≤ c j) (hs : ∀ j : S, 0 < s j) :
    ∃ δ : ℝ, IsWaterFillingKKT c s G (rupa c s G) δ := by
  classical
  obtain ⟨hperm, hsort⟩ := rupaSortedList_perm_and_pairwise c s
  have hnodup : (rupaSortedList c s).Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hmem_l : ∀ j : S, j ∈ rupaSortedList c s := fun j ↦
    hperm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ j))
  obtain ⟨hfst, hnn, hsum_le, δ, hδ_nn, hδ_comp, hle_δ, heq_δ, _⟩ :=
    rupaLoop_spec hG (fun j _ ↦ hc j) (fun j _ ↦ hs j) hsort
  set l := rupaSortedList c s
  set out := rupaLoop c s l
    ((l.map fun j ↦ Real.sqrt (c j * s j)).sum)
    (G + (l.map s).sum)
  have hnodup_fst : (out.map Prod.fst).Nodup := hfst ▸ hnodup
  have hnodup_out : out.Nodup := hnodup_fst.of_map Prod.fst
  have hmem_out : ∀ j : S, (j, rupa c s G j) ∈ out := by
    intro j
    have hex : ∃ p ∈ out, p.1 = j := by
      have hm : j ∈ out.map Prod.fst := hfst ▸ hmem_l j
      rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩
      exact ⟨p, hp, rfl⟩
    have hfind : ∃ p, out.find? (fun p ↦ decide (p.1 = j)) = some p := by
      by_contra hnone
      have hnone' : out.find? (fun p ↦ decide (p.1 = j)) = none :=
        Option.eq_none_iff_forall_ne_some.mpr fun p hp ↦ hnone ⟨p, hp⟩
      rcases hex with ⟨p, hp, hp1⟩
      have := List.find?_eq_none.mp hnone' p hp
      simp [hp1] at this
    rcases hfind with ⟨p, hp⟩
    have hp_mem : p ∈ out := List.mem_of_find?_eq_some hp
    have hp1 : p.1 = j := of_decide_eq_true (by simpa using List.find?_some hp)
    have hval : rupa c s G j = p.2 := by
      change (out.find? (fun q ↦ decide (q.1 = j))).elim 0 Prod.snd = p.2
      rw [hp]
      rfl
    rw [hval]
    cases p with
    | mk a b =>
      dsimp only at hp1 ⊢
      subst hp1
      exact hp_mem
  have hsum_univ : ∑ j : S, rupa c s G j = (out.map Prod.snd).sum := by
    have hperm_out : out.Perm (Finset.univ.toList.map fun j ↦ (j, rupa c s G j)) := by
      refine (List.perm_ext_iff_of_nodup hnodup_out ?_).mpr ?_
      · refine (Finset.nodup_toList _).map ?_
        intro j₁ j₂ h
        exact (Prod.mk.inj h).1
      · intro p
        constructor
        · intro hp
          have heq_p : p = (p.1, rupa c s G p.1) :=
            eq_of_mem_of_nodup_fst hnodup_fst hp (hmem_out p.1) rfl
          rw [heq_p]
          exact List.mem_map.mpr ⟨p.1, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
        · intro hp
          rcases List.mem_map.mp hp with ⟨j, _, rfl⟩
          exact hmem_out j
    have hmap_snd := (hperm_out.map Prod.snd).sum_eq
    rw [hmap_snd, List.map_map]
    simp [Finset.sum_map_toList]
  refine ⟨δ, (isWaterFillingKKT_def c s G (rupa c s G) δ).symm ▸
    ⟨isBudgetFeasible_iff.mpr ⟨fun j ↦ hnn _ (hmem_out j), by linarith⟩, hδ_nn, ?_, ?_, ?_⟩⟩
  · rw [hsum_univ]
    exact hδ_comp
  · intro j
    exact hle_δ _ (hmem_out j)
  · intro j hpos
    exact heq_δ _ (hmem_out j) hpos

/-- `rupa` is budget-feasible for every `G ≥ 0`, `c ≥ 0`, and `s > 0`. -/
theorem rupa_isBudgetFeasible [Fintype S] {c s : S → ℝ} {G : ℝ}
    (hG : 0 ≤ G) (hc : ∀ j : S, 0 ≤ c j) (hs : ∀ j : S, 0 < s j) :
    IsBudgetFeasible G (rupa c s G) := by
  obtain ⟨δ, hkkt⟩ := rupa_isWaterFillingKKT hG hc hs
  rw [isWaterFillingKKT_def] at hkkt
  exact hkkt.1

/-- `rupa` achieves the global maximum of `allocObjective c s` over `IsBudgetFeasible G`. -/
theorem rupa_isGlobalMax [Fintype S] {c s : S → ℝ} {G : ℝ}
    (hG : 0 ≤ G) (hc : ∀ j : S, 0 ≤ c j) (hs : ∀ j : S, 0 < s j)
    {y : S → ℝ} (hy : IsBudgetFeasible G y) :
    allocObjective c s y ≤ allocObjective c s (rupa c s G) := by
  obtain ⟨δ, hkkt⟩ := rupa_isWaterFillingKKT hG hc hs
  exact allocObjective_le_of_isWaterFillingKKT hc hs hkkt hy

/-- When at least one weight `c j` is strictly positive, `rupa` saturates
`∑ j, rupa c s G j = G`. -/
theorem rupa_sum_eq_of_exists_pos [Fintype S] {c s : S → ℝ} {G : ℝ}
    (hG : 0 ≤ G) (hc : ∀ j : S, 0 ≤ c j) (hs : ∀ j : S, 0 < s j)
    (hpos : ∃ j : S, 0 < c j) :
    ∑ j : S, rupa c s G j = G := by
  obtain ⟨δ, hkkt⟩ := rupa_isWaterFillingKKT hG hc hs
  rw [isWaterFillingKKT_def] at hkkt
  obtain ⟨hx, _, hcomp, hle_δ, _⟩ := hkkt
  rw [isBudgetFeasible_iff] at hx
  rcases hpos with ⟨j₀, hcj₀⟩
  have hxs : 0 < rupa c s G j₀ + s j₀ := by linarith [hx.1 j₀, hs j₀]
  have hδ_pos : 0 < δ := by
    have h1 : 0 < c j₀ * s j₀ / (rupa c s G j₀ + s j₀) ^ 2 :=
      div_pos (mul_pos hcj₀ (hs j₀)) (sq_pos_of_pos hxs)
    linarith [hle_δ j₀]
  have hzero : G - ∑ j : S, rupa c s G j = 0 :=
    (mul_eq_zero.mp hcomp).resolve_left hδ_pos.ne'
  linarith

private lemma rupaLoop_const_mul {w₀ : ℝ} (hw₀ : 0 < w₀) (c s : S → ℝ) :
    ∀ (l : List S) (α β : ℝ),
      rupaLoop (fun j ↦ w₀ * c j) s l (Real.sqrt w₀ * α) β = rupaLoop c s l α β
  | [], _, _ => rfl
  | j :: rest, α, β => by
    have hsq_pos : 0 < Real.sqrt w₀ := Real.sqrt_pos.mpr hw₀
    have hsq_mul : (Real.sqrt w₀ * α / β) ^ 2 = w₀ * (α / β) ^ 2 := by
      have h1 : (Real.sqrt w₀ * α / β) ^ 2 = Real.sqrt w₀ ^ 2 * (α / β) ^ 2 := by ring
      rw [h1, Real.sq_sqrt hw₀.le]
    have hiff : w₀ * c j / s j ≤ (Real.sqrt w₀ * α / β) ^ 2 ↔ c j / s j ≤ (α / β) ^ 2 := by
      rw [hsq_mul, mul_div_assoc]
      exact mul_le_mul_iff_right₀ hw₀
    have hrt : Real.sqrt (w₀ * c j * s j) = Real.sqrt w₀ * Real.sqrt (c j * s j) := by
      rw [mul_assoc, Real.sqrt_mul hw₀.le]
    rw [rupaLoop, rupaLoop]
    by_cases h : c j / s j ≤ (α / β) ^ 2
    · have h' : w₀ * c j / s j ≤ (Real.sqrt w₀ * α / β) ^ 2 := hiff.mpr h
      simp only [h', h, ↓reduceIte, hrt]
      have hsub : Real.sqrt w₀ * α - Real.sqrt w₀ * Real.sqrt (c j * s j) =
          Real.sqrt w₀ * (α - Real.sqrt (c j * s j)) := by ring
      rw [hsub, rupaLoop_const_mul hw₀ c s rest]
    · have h' : ¬ w₀ * c j / s j ≤ (Real.sqrt w₀ * α / β) ^ 2 := mt hiff.mp h
      simp only [h', h, ↓reduceIte, hrt]
      have hdiv : β / (Real.sqrt w₀ * α) * (Real.sqrt w₀ * Real.sqrt (c j * s j)) =
          β / α * Real.sqrt (c j * s j) := by
        by_cases hα : α = 0
        · simp [hα]
        · field_simp [hsq_pos.ne', hα]
      rw [hdiv, rupaLoop_const_mul hw₀ c s rest]

/-- Scaling all weights by a positive constant `0 < w₀` leaves `rupa` invariant. -/
theorem rupa_const_mul_eq [Fintype S] {w₀ : ℝ} (hw₀ : 0 < w₀) (c s : S → ℝ) (G : ℝ) :
    rupa (fun j : S ↦ w₀ * c j) s G = rupa c s G := by
  classical
  have hsort_eq : rupaSortedList (fun j : S ↦ w₀ * c j) s = rupaSortedList c s := by
    simp only [rupaSortedList]
    congr 2
    ext i j
    simp only [mul_div_assoc, decide_eq_decide]
    exact mul_le_mul_iff_right₀ hw₀
  have hsum_eq : ∀ l : List S,
      (l.map fun j ↦ Real.sqrt (w₀ * c j * s j)).sum =
        Real.sqrt w₀ * (l.map fun j ↦ Real.sqrt (c j * s j)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons u us ih =>
      rw [List.map_cons, List.sum_cons, ih, mul_assoc, Real.sqrt_mul hw₀.le,
        List.map_cons, List.sum_cons]
      ring
  ext j
  simp only [rupa, hsort_eq, hsum_eq, rupaLoop_const_mul hw₀ c s]

/-- Positive constant weight `w₀ > 0` gives the same `rupa` allocation as unit weights `1`. -/
theorem rupa_const_weight_eq [Fintype S] {w₀ : ℝ} (hw₀ : 0 < w₀) (s : S → ℝ) (G : ℝ) :
    rupa (fun _ : S ↦ w₀) s G = rupa (fun _ : S ↦ (1 : ℝ)) s G := by
  simpa using rupa_const_mul_eq hw₀ (fun _ : S ↦ (1 : ℝ)) s G

/-- Closed-form interior water-filling solution: when every item satisfies the strict interior
positivity condition `(α / β) ^ 2 < c j / s j`, `rupa c s G` requires zero pruning and equals
$(\beta / \alpha) \sqrt{c_j s_j} - s_j$. -/
theorem rupa_closed_form_of_interior [Fintype S] [Nonempty S] {G : ℝ} (hG : 0 ≤ G)
    {c s : S → ℝ} (hc : ∀ j : S, 0 ≤ c j) (hs : ∀ j : S, 0 < s j)
    (hint : ∀ j : S,
      ((∑ i : S, Real.sqrt (c i * s i)) / (G + ∑ i : S, s i)) ^ 2 < c j / s j)
    (j : S) :
    rupa c s G j =
      ((G + ∑ i : S, s i) / (∑ i : S, Real.sqrt (c i * s i))) *
        Real.sqrt (c j * s j) - s j := by
  set α := ∑ i : S, Real.sqrt (c i * s i)
  set β := G + ∑ i : S, s i
  have hc_pos : ∀ i : S, 0 < c i := by
    intro i
    have hi := hint i
    by_contra hle0
    have h0 : c i = 0 := le_antisymm (not_lt.mp hle0) (hc i)
    have : 0 ≤ (α / β) ^ 2 := sq_nonneg _
    rw [h0, zero_div] at hi
    linarith
  have hα_pos : 0 < α :=
    Finset.sum_pos (fun i _ ↦ Real.sqrt_pos.mpr (mul_pos (hc_pos i) (hs i)))
      Finset.univ_nonempty
  have hβ_pos : 0 < β := by
    have : 0 < ∑ i : S, s i := Finset.sum_pos (fun i _ ↦ hs i) Finset.univ_nonempty
    linarith
  let y : S → ℝ := fun i ↦ (β / α) * Real.sqrt (c i * s i) - s i
  have hy_pos : ∀ i : S, 0 < y i := by
    intro i
    have hi := hint i
    have hsq_rhs : (Real.sqrt (c i * s i) / s i) ^ 2 = c i / s i := by
      rw [div_pow, Real.sq_sqrt (mul_nonneg (hc i) (hs i).le)]
      field_simp [(hs i).ne']
    have h1 : 0 ≤ α / β := div_nonneg hα_pos.le hβ_pos.le
    have h2 : 0 ≤ Real.sqrt (c i * s i) / s i := div_nonneg (Real.sqrt_nonneg _) (hs i).le
    have hlin : α / β < Real.sqrt (c i * s i) / s i := by nlinarith
    rw [div_lt_div_iff₀ hβ_pos (hs i)] at hlin
    have hdiv : s i < (β / α) * Real.sqrt (c i * s i) := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hα_pos]
      linarith
    dsimp only [y]
    linarith
  have hy_sum : ∑ i : S, y i = G := by
    dsimp only [y]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (β / α) * α - ∑ i : S, s i = G
    have hsub : ∑ i : S, s i = β - G := by dsimp only [β]; ring
    rw [hsub]
    field_simp [hα_pos.ne']
    ring
  have hkkt_y : IsWaterFillingKKT c s G y ((α / β) ^ 2) := by
    have hact : ∀ i : S, c i * s i / (y i + s i) ^ 2 = (α / β) ^ 2 := by
      intro i
      have hplus : y i + s i = (β / α) * Real.sqrt (c i * s i) := sub_add_cancel _ _
      rw [hplus, mul_pow, Real.sq_sqrt (mul_nonneg (hc i) (hs i).le)]
      field_simp [hα_pos.ne', hβ_pos.ne', (hc_pos i).ne', (hs i).ne']
    rw [isWaterFillingKKT_def, isBudgetFeasible_iff]
    refine ⟨⟨fun i ↦ (hy_pos i).le, le_of_eq hy_sum⟩, sq_nonneg _, ?_,
      fun i ↦ le_of_eq (hact i), fun i _ ↦ hact i⟩
    rw [hy_sum, sub_self, mul_zero]
  obtain ⟨δ, hkkt_r⟩ := rupa_isWaterFillingKKT hG hc hs
  exact congr_fun (eq_of_isWaterFillingKKT_of_pos hc_pos hs hkkt_r hkkt_y) j

end RUPA

end Papers.arxiv_2012_14323
