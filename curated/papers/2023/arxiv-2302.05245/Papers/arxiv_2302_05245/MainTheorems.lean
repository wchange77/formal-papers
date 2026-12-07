module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Éric Fusy, Gregory Kucherov, "Count-min
   sketch with variable number of hash functions: an experimental study", arXiv:2302.05245,
   https://arxiv.org/abs/2302.05245. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05245.EdgePeelability
public import Papers.arxiv_2302_05245.PeelingError
public import Mathlib.Algebra.Order.Floor.Semiring

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorems and Witnesses for Conservative Count-Min with Variable Hash Counts

This module proves the two headline probabilistic theorems of Fusy and Kucherov (`arXiv:2302.05245`)
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together
with concrete non-vacuity and sharpness witnesses:

## Main results

* `Papers.arxiv_2302_05245.theorem_peel_mixed_general`: subcritical `o(1)` relative error w.h.p.
  for conservative Count-Min under the mixed hash hypergraph model `k = (k₁, k₂; α)` for arbitrary
  asymptotic edge counts `(m₁, m₂)` approaching `(λ α n, λ (1 - α) n)` when
  `0 ≤ λ < peelabilityThreshold k₁ k₂ α`.
* `Papers.arxiv_2302_05245.theorem_peel_mixed` (Theorem 2, ,
  `main.tex:219-229`): canonical floor specialization `m = ⌊λ n⌋`, `m₁ = ⌊α m⌋`, `m₂ = m - m₁`.
* `Papers.arxiv_2302_05245.theorem_CIAC_subcritical` (Theorem 1, ,
  `main.tex:190-192`): `k`-uniform conservative Count-Min subcritical `o(1)` relative error w.h.p.
  when `0 < λ < uniformPeelabilityThreshold k`.
* `Papers.arxiv_2302_05245.witness_CIAC_subcritical_nonvacuous`,
  `Papers.arxiv_2302_05245.witness_peel_mixed_nonvacuous`,
  `Papers.arxiv_2302_05245.witness_conservative_strictly_better_than_basic`,
  `Papers.arxiv_2302_05245.witness_triangle_not_isPeelable`,
  `Papers.arxiv_2302_05245.witness_path_isPeelable`: non-degenerate non-vacuity and sharpness
  witnesses.

## References

* É. Fusy, G. Kucherov, *Count-min sketch with variable number of hash functions: an experimental
  study*, arXiv:2302.05245, 2023.
* É. Fusy, G. Kucherov, *Conservative Count-Min sketch and random hypergraph peeling*, CIAC 2023.
-/

open scoped BigOperators Finset
open Finset

public section

namespace Papers.arxiv_2302_05245

section MainTheorems

private lemma expect_le_const_of_nonempty' {ι : Type*} [Fintype ι] (hne : Nonempty ι)
    {f : ι → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) :
    (𝔼 x : ι, f x) ≤ c := by
  rw [Fintype.expect_eq_sum_div_card]
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hne)
  rw [div_le_iff₀ hpos]
  calc ∑ x : ι, f x ≤ ∑ _x : ι, c := Finset.sum_le_sum fun x _ => h x
    _ = (Fintype.card ι : ℝ) * c := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = c * (Fintype.card ι : ℝ) := mul_comm _ _

private lemma expect_const_of_nonempty' {ι : Type*} [Fintype ι] (hne : Nonempty ι) (c : ℝ) :
    (𝔼 _ : ι, c) = c := by
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hne).ne')]

private lemma list_count_beq_eq {α : Type*} (b₁ b₂ : BEq α)
    (hb₁ : @LawfulBEq α b₁) (hb₂ : @LawfulBEq α b₂) (a : α) (L : List α) :
    @List.count α b₁ a L = @List.count α b₂ a L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [@List.count_cons α b₁, @List.count_cons α b₂, ih]
    by_cases hx : x = a
    · subst hx
      rw [@beq_self_eq_true α b₁ hb₁.toReflBEq x, @beq_self_eq_true α b₂ hb₂.toReflBEq x]
    · rw [@beq_false_of_ne α b₁ hb₁ x a hx, @beq_false_of_ne α b₂ hb₂ x a hx]

/-- **General subcritical mixed-cardinality Count-Min theorem**: for `k₁, k₂ ≥ 2`, `α ∈ [0, 1]`,
and `0 ≤ lam < peelabilityThreshold k₁ k₂ α`, whenever `|V| ≥ n₀`, `0 < m₁ + m₂`, the densities
`m₁ / |V|` and `m₂ / |V|` are within `δ_m` of `lam * α` and `lam * (1 - α)`, and the stream
length satisfies `N ≥ R₀ * |V|`, a uniformly chosen key `e` occurs in the i.i.d. uniform stream `I`
and has conservative Count-Min relative error at most `ε` with probability at least `1 - δ`. -/
theorem theorem_peel_mixed_general.{u} (k₁ k₂ : ℕ) (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂)
    {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam0 : 0 ≤ lam)
    (hlam_lt : lam < peelabilityThreshold k₁ k₂ α) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (δ_m : ℝ) (n₀ : ℕ) (R₀ : ℝ), 0 < δ_m ∧ 0 < n₀ ∧ 0 < R₀ ∧
      ∀ (V : Type u) [Fintype V], n₀ ≤ Fintype.card V →
        ∀ (m₁ m₂ : ℕ), 0 < m₁ + m₂ →
          |(m₁ : ℝ) / (Fintype.card V : ℝ) - lam * α| ≤ δ_m →
          |(m₂ : ℝ) / (Fintype.card V : ℝ) - lam * (1 - α)| ≤ δ_m →
          ∀ (N : ℕ), R₀ * (Fintype.card V : ℝ) ≤ (N : ℝ) →
            1 - δ ≤ eventProb (fun p :
                MixedHashMap V m₁ m₂ k₁ k₂ × (Fin N → Fin m₁ ⊕ Fin m₂) ×
                  (Fin m₁ ⊕ Fin m₂) =>
              0 < (List.ofFn p.2.1).count p.2.2 ∧
                relativeError p.1.toMultiHypergraph (List.ofFn p.2.1) p.2.2 ≤ ε) := by
  have hδ2 : 0 < δ / 2 := half_pos hδ
  rcases exists_peel_round_and_ball_bound.{u} k₁ k₂ hk₁ hk₂ hα0 hα1 hlam0 hlam_lt hδ2 with
    ⟨r, M, δ₁, n₀, hM_pos, hδ₁_pos, hn₀_pos, hpeel_bound⟩
  let δ_m : ℝ := min δ₁ 1
  have hδm_pos : 0 < δ_m := lt_min hδ₁_pos one_pos
  let η : ℝ := min (1 / 2) (ε / (4 * (r : ℝ) + 2))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  let R₀ : ℝ := max 1 (2 * (M : ℝ) * (lam + 2) / (η ^ 2 * δ))
  have hR₀_ge1 : 1 ≤ R₀ := le_max_left _ _
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le one_pos hR₀_ge1
  refine ⟨δ_m, n₀, R₀, hδm_pos, hn₀_pos, hR₀_pos,
    fun V _ hn m₁ m₂ hm_pos hm₁ hm₂ N hN => ?_⟩
  classical
  let n := Fintype.card V
  let E := Fin m₁ ⊕ Fin m₂
  let H := MixedHashMap V m₁ m₂ k₁ k₂
  let S := Fin N → E
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hVne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hEcard : Fintype.card E = m₁ + m₂ := by simp [E]
  have hEne : Nonempty E := Fintype.card_pos_iff.mp (by omega)
  have hHne : Nonempty H :=
    ⟨(fun _ _ => Classical.arbitrary V, fun _ _ => Classical.arbitrary V)⟩
  have hSne : Nonempty S := ⟨fun _ => Classical.arbitrary E⟩
  have hN_pos : 0 < N := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have h2 : (1 : ℝ) ≤ (N : ℝ) := (by nlinarith : (1 : ℝ) ≤ R₀ * (n : ℝ)).trans hN
    exact Nat.cast_pos.mp (lt_of_lt_of_le one_pos h2)
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let Good (p : H × S × E) : Prop :=
    0 < (List.ofFn p.2.1).count p.2.2 ∧
      relativeError p.1.toMultiHypergraph (List.ofFn p.2.1) p.2.2 ≤ ε
  let Bad (p : H × S × E) : Prop :=
    (List.ofFn p.2.1).count p.2.2 = 0 ∨
      ε < relativeError p.1.toMultiHypergraph (List.ofFn p.2.1) p.2.2
  have hGood_not : eventProb Good = 1 - eventProb Bad := by
    have hiff : ∀ p : H × S × E, Good p ↔ ¬ Bad p := fun p => by
      dsimp only [Good, Bad]
      rw [not_or, not_lt, Nat.pos_iff_ne_zero]
    rw [eventProb_congr hiff, eventProb_not]
  rw [hGood_not]
  suffices hbad_le : eventProb Bad ≤ δ by linarith
  -- Reassociate `(H × S × E) ≃ (E × H × S)` and apply Fubini (`eventProb_prod_eq_expect`).
  let eSwap : (E × H × S) ≃ (H × S × E) :=
    { toFun := fun p => (p.2.1, p.2.2, p.1)
      invFun := fun p => (p.2.2, p.1, p.2.1)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [← eventProb_equiv eSwap, eventProb_prod_eq_expect]
  refine expect_le_const_of_nonempty' hEne fun e => ?_
  rw [eventProb_prod_eq_expect]
  -- For fixed `e`, split over `h : H` depending on whether `e` peels within `r` rounds with
  -- ball size `≤ M`.
  let BadH (h : H) : Prop :=
    e ∈ (peelIter h.toMultiHypergraph r).edges ∨ M < #(edgeBall h.toMultiHypergraph r e)
  have hm_sum : (Fintype.card E : ℝ) ≤ (lam + 2) * (n : ℝ) := by
    have hδm_le1 : δ_m ≤ 1 := min_le_right _ _
    have h1 : (m₁ : ℝ) / (n : ℝ) ≤ lam * α + 1 := by linarith [(abs_le.mp (hm₁.trans hδm_le1)).2]
    have h2 : (m₂ : ℝ) / (n : ℝ) ≤ lam * (1 - α) + 1 := by
      linarith [(abs_le.mp (hm₂.trans hδm_le1)).2]
    have h1' : (m₁ : ℝ) ≤ (lam * α + 1) * (n : ℝ) := (div_le_iff₀ hn_pos).mp h1
    have h2' : (m₂ : ℝ) ≤ (lam * (1 - α) + 1) * (n : ℝ) := (div_le_iff₀ hn_pos).mp h2
    rw [hEcard, Nat.cast_add]
    linarith
  have htail_bound : (M : ℝ) * (Fintype.card E : ℝ) / (η ^ 2 * (N : ℝ)) ≤ δ / 2 := by
    have hR₀_ge : 2 * (M : ℝ) * (lam + 2) / (η ^ 2 * δ) ≤ R₀ := le_max_right _ _
    have hden_pos : 0 < η ^ 2 * (N : ℝ) := by positivity
    have hmul : 2 * (M : ℝ) * (lam + 2) ≤ R₀ * (η ^ 2 * δ) :=
      (div_le_iff₀ (by positivity : 0 < η ^ 2 * δ)).mp hR₀_ge
    have hstep1 : (M : ℝ) * (Fintype.card E : ℝ) ≤ (M : ℝ) * ((lam + 2) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hm_sum (Nat.cast_nonneg M)
    have hstep2 : (M : ℝ) * ((lam + 2) * (n : ℝ)) ≤ (δ / 2) * (η ^ 2 * (R₀ * (n : ℝ))) := by
      have hmul_n := mul_le_mul_of_nonneg_right hmul hn_pos.le
      linarith
    have hstep3 : (δ / 2) * (η ^ 2 * (R₀ * (n : ℝ))) ≤ (δ / 2) * (η ^ 2 * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN (sq_nonneg η)) hδ2.le
    rw [div_le_iff₀ hden_pos]
    linarith
  have hpt : ∀ h : H,
      eventProb (fun I : S => Bad (eSwap (e, h, I))) ≤
        (if BadH h then (1 : ℝ) else 0) + δ / 2 := by
    intro h
    by_cases hbad : BadH h
    · simp only [hbad, ↓reduceIte]
      linarith [eventProb_le_one (fun I : S => Bad (eSwap (e, h, I))), hδ2]
    · simp only [hbad, ↓reduceIte, zero_add]
      dsimp only [BadH] at hbad
      push Not at hbad
      rcases hbad with ⟨hnot_peel, hball_le⟩
      have hdens := dens_badError_le_of_notMem_peelIter (V := V) (E := E) h.toMultiHypergraph
        (MixedHashMap.toMultiHypergraph_edges h) hnot_peel hN_pos hε
      have hrew : eventProb (fun I : S => Bad (eSwap (e, h, I))) =
          ((Finset.univ.filter fun I : Fin N → E =>
            @List.count E instBEqOfDecidableEq e (List.ofFn I) = 0 ∨
              ε < relativeError h.toMultiHypergraph (List.ofFn I) e).dens : ℝ) := by
        rw [eventProb_eq_dens]
        congr 2
        ext I
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bad, eSwap,
          Equiv.coe_fn_mk]
        rw [list_count_beq_eq Sum.instBEq instBEqOfDecidableEq
          inferInstance inferInstance e (List.ofFn I)]
      rw [hrew]
      have hM_le : (#(edgeBall h.toMultiHypergraph r e) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast hball_le
      have hnum_le : (#(edgeBall h.toMultiHypergraph r e) : ℝ) * (Fintype.card E : ℝ) /
          (η ^ 2 * (N : ℝ)) ≤ (M : ℝ) * (Fintype.card E : ℝ) / (η ^ 2 * (N : ℝ)) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hM_le (Nat.cast_nonneg _)) (by positivity)
      exact (hdens.trans hnum_le).trans htail_bound
  have havg : (𝔼 h : H, eventProb (fun I : S => Bad (eSwap (e, h, I)))) ≤
      𝔼 h : H, ((if BadH h then (1 : ℝ) else 0) + δ / 2) := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun h _ => hpt h) (Nat.cast_nonneg _)
  rw [Finset.expect_add_distrib, expect_const_of_nonempty' hHne,
    ← eventProb_eq_expect_boole] at havg
  have hpeel := hpeel_bound V hn m₁ m₂ (hm₁.trans (min_le_left _ _))
    (hm₂.trans (min_le_left _ _)) e
  linarith

/-- **Theorem 2** (, `main.tex:219-229`, Fusy–Kucherov):
Consider a conservative Count-Min sketch with `n` counters where `m = ⌊λ n⌋` elements are hashed
according to a mixed hypergraph model `k = (k₁, k₂; α)` (`m₁ = ⌊α m⌋` elements with `k₁` hash
functions and `m₂ = m - m₁` elements with `k₂` hash functions) and the input stream `I` of length
`N` is i.i.d. uniform on the elements. Whenever `0 < λ < peelabilityThreshold k₁ k₂ α`, the
relative error of a uniformly chosen key is at most `ε` with probability at least `1 - δ` for all
sufficiently large `n` and `N / n`. -/
theorem theorem_peel_mixed (k₁ k₂ : ℕ) (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂)
    {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam0 : 0 < lam)
    (hlam_lt : lam < peelabilityThreshold k₁ k₂ α) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (n₀ : ℕ) (R₀ : ℝ), 0 < n₀ ∧ 0 < R₀ ∧
      ∀ (n : ℕ), n₀ ≤ n → ∀ (N : ℕ), R₀ * (n : ℝ) ≤ (N : ℝ) →
        let m : ℕ := ⌊lam * (n : ℝ)⌋₊
        let m₁ : ℕ := ⌊α * (m : ℝ)⌋₊
        let m₂ : ℕ := m - m₁
        1 - δ ≤ eventProb (fun p :
            MixedHashMap (Fin n) m₁ m₂ k₁ k₂ × (Fin N → Fin m₁ ⊕ Fin m₂) ×
              (Fin m₁ ⊕ Fin m₂) =>
          0 < (List.ofFn p.2.1).count p.2.2 ∧
            relativeError p.1.toMultiHypergraph (List.ofFn p.2.1) p.2.2 ≤ ε) := by
  rcases theorem_peel_mixed_general.{0} k₁ k₂ hk₁ hk₂ hα0 hα1 hlam0.le hlam_lt hε hδ with
    ⟨δ_m, n₁, R₀, hδm, hn₁, hR₀, hgen⟩
  obtain ⟨n_m, hn_m⟩ := exists_nat_gt (1 / lam)
  obtain ⟨n_d, hn_d⟩ := exists_nat_gt (3 / δ_m)
  let n₀ : ℕ := max n₁ (max n_m n_d)
  refine ⟨n₀, R₀, by omega, hR₀, fun n hn N hN => ?_⟩
  intro m m₁ m₂
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : 0 < m := by
    have hgt : 1 / lam < (n : ℝ) := lt_of_lt_of_le hn_m (Nat.cast_le.mpr (by omega))
    have h1 : 1 < lam * (n : ℝ) := by
      have := (div_lt_iff₀ hlam0).mp hgt
      linarith
    exact Nat.floor_pos.mpr h1.le
  have hm1_le_m : m₁ ≤ m := by
    have h1 : (m₁ : ℝ) ≤ α * (m : ℝ) := Nat.floor_le (by positivity)
    have h2 : α * (m : ℝ) ≤ (m : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg m) hα1
    exact_mod_cast h1.trans h2
  have hm_sum_pos : 0 < m₁ + m₂ := by omega
  have hm_diff : |(m : ℝ) - lam * (n : ℝ)| ≤ 1 := by
    have hle : (m : ℝ) ≤ lam * (n : ℝ) := Nat.floor_le (by positivity)
    have hlt : lam * (n : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [abs_le]
    constructor <;> linarith
  have hm1_diff : |(m₁ : ℝ) - α * (m : ℝ)| ≤ 1 := by
    have hle : (m₁ : ℝ) ≤ α * (m : ℝ) := Nat.floor_le (by positivity)
    have hlt : α * (m : ℝ) < (m₁ : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [abs_le]
    constructor <;> linarith
  have hm1_abs : |(m₁ : ℝ) - lam * α * (n : ℝ)| ≤ 2 := by
    have hrew : (m₁ : ℝ) - lam * α * (n : ℝ) =
        ((m₁ : ℝ) - α * (m : ℝ)) + α * ((m : ℝ) - lam * (n : ℝ)) := by ring
    rw [hrew]
    have htri := abs_add_le ((m₁ : ℝ) - α * (m : ℝ)) (α * ((m : ℝ) - lam * (n : ℝ)))
    rw [abs_mul, abs_of_nonneg hα0] at htri
    have hα_mul : α * |(m : ℝ) - lam * (n : ℝ)| ≤ 1 := by nlinarith
    linarith
  have hm2_abs : |(m₂ : ℝ) - lam * (1 - α) * (n : ℝ)| ≤ 3 := by
    have hcast : (m₂ : ℝ) = (m : ℝ) - (m₁ : ℝ) := Nat.cast_sub hm1_le_m
    have hrew : (m₂ : ℝ) - lam * (1 - α) * (n : ℝ) =
        ((m : ℝ) - lam * (n : ℝ)) - ((m₁ : ℝ) - lam * α * (n : ℝ)) := by
      rw [hcast]; ring
    rw [hrew]
    have htri := abs_sub ((m : ℝ) - lam * (n : ℝ)) ((m₁ : ℝ) - lam * α * (n : ℝ))
    linarith
  have h3_div : (3 : ℝ) / (n : ℝ) ≤ δ_m := by
    have hgt : 3 / δ_m < (n : ℝ) := lt_of_lt_of_le hn_d (Nat.cast_le.mpr (by omega))
    rw [div_le_iff₀ hn_pos]
    have := (div_lt_iff₀ hδm).mp hgt
    linarith
  have hm1_close : |(m₁ : ℝ) / (Fintype.card (Fin n) : ℝ) - lam * α| ≤ δ_m := by
    rw [Fintype.card_fin]
    have hrew : (m₁ : ℝ) / (n : ℝ) - lam * α = ((m₁ : ℝ) - lam * α * (n : ℝ)) / (n : ℝ) := by
      field_simp [ne_of_gt hn_pos]
    rw [hrew, abs_div, abs_of_pos hn_pos]
    have h23 : |(m₁ : ℝ) - lam * α * (n : ℝ)| / (n : ℝ) ≤ 3 / (n : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hn_pos.le
    exact h23.trans h3_div
  have hm2_close : |(m₂ : ℝ) / (Fintype.card (Fin n) : ℝ) - lam * (1 - α)| ≤ δ_m := by
    rw [Fintype.card_fin]
    have hrew : (m₂ : ℝ) / (n : ℝ) - lam * (1 - α) =
        ((m₂ : ℝ) - lam * (1 - α) * (n : ℝ)) / (n : ℝ) := by
      field_simp [ne_of_gt hn_pos]
    rw [hrew, abs_div, abs_of_pos hn_pos]
    exact (div_le_div_of_nonneg_right hm2_abs hn_pos.le).trans h3_div
  exact hgen (Fin n) (by rw [Fintype.card_fin]; omega) m₁ m₂ hm_sum_pos hm1_close hm2_close N
    (by simpa using hN)

private lemma edgeEstimate_congr_inc {V E₁ E₂ : Type*} {H₁ : MultiHypergraph V E₁}
    {H₂ : MultiHypergraph V E₂} {e₁ : E₁} {e₂ : E₂} (hinc : H₁.inc e₁ = H₂.inc e₂)
    (A : V → ℕ) :
    edgeEstimate H₁ A e₁ = edgeEstimate H₂ A e₂ := by
  by_cases h : (H₁.inc e₁).Nonempty
  · have h2 : (H₂.inc e₂).Nonempty := hinc ▸ h
    rw [edgeEstimate_of_nonempty h, edgeEstimate_of_nonempty h2]
    congr 1
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [edgeEstimate_of_empty h, edgeEstimate_of_empty (hinc.symm.trans h)]

private lemma conservativeStep_congr_inc {V E₁ E₂ : Type*} {H₁ : MultiHypergraph V E₁}
    {H₂ : MultiHypergraph V E₂} {e₁ : E₁} {e₂ : E₂} (hinc : H₁.inc e₁ = H₂.inc e₂)
    (A : V → ℕ) (v : V) :
    conservativeStep H₁ A e₁ v = conservativeStep H₂ A e₂ v := by
  by_cases h : v ∈ H₁.inc e₁ ∧ A v = edgeEstimate H₁ A e₁
  · have h2 : v ∈ H₂.inc e₂ ∧ A v = edgeEstimate H₂ A e₂ := by
      rw [← hinc, ← edgeEstimate_congr_inc hinc]; exact h
    rw [conservativeStep_eq_add_one_iff.mpr h, conservativeStep_eq_add_one_iff.mpr h2]
  · have h2 : ¬ (v ∈ H₂.inc e₂ ∧ A v = edgeEstimate H₂ A e₂) := by
      rw [← hinc, ← edgeEstimate_congr_inc hinc]; exact h
    rw [conservativeStep_eq_self_iff.mpr h, conservativeStep_eq_self_iff.mpr h2]

private lemma inc_mixed_zero_eq_uniform {V : Type*} [Fintype V] {m k : ℕ}
    (h : Fin m → Fin k → V) (e : Fin m) :
    (MixedHashMap.toMultiHypergraph
        ((h, fun j : Fin 0 => j.elim0) : MixedHashMap V m 0 k k)).inc (Sum.inl e) =
      (uniformHashHypergraph h).inc e := by
  ext v
  rw [MixedHashMap.mem_inc_inl_iff, mem_uniformHashHypergraph_inc_iff]

private lemma conservativeCounters_mixed_zero_eq_uniform {V : Type*} [Fintype V] {m k : ℕ}
    (h : Fin m → Fin k → V) (L : List (Fin m)) :
    conservativeCounters
        (MixedHashMap.toMultiHypergraph
          ((h, fun j : Fin 0 => j.elim0) : MixedHashMap V m 0 k k))
        (L.map Sum.inl) =
      conservativeCounters (uniformHashHypergraph h) L := by
  induction L using List.reverseRecOn with
  | nil => simp [List.map_nil]
  | append_singleton xs x ih =>
    rw [List.map_append, List.map_singleton, conservativeCounters_concat,
      conservativeCounters_concat, ih]
    funext v
    exact conservativeStep_congr_inc (inc_mixed_zero_eq_uniform h x) _ v

/-- **Theorem 1** (, `main.tex:190-192`, Fusy–Kucherov CIAC 2023):
Consider a conservative Count-Min sketch with `n` counters where each of `m = ⌊λ n⌋` elements is
hashed using `k ≥ 2` independent uniform random hash functions and the input stream `I` of length
`N` is i.i.d. uniform on the elements. Whenever `0 < λ < uniformPeelabilityThreshold k`, the
relative error of a uniformly chosen key is at most `ε` with probability at least `1 - δ` for all
sufficiently large `n` and `N / n`. -/
theorem theorem_CIAC_subcritical (k : ℕ) (hk : 2 ≤ k)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam_lt : lam < uniformPeelabilityThreshold k)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (n₀ : ℕ) (R₀ : ℝ), 0 < n₀ ∧ 0 < R₀ ∧
      ∀ (n : ℕ), n₀ ≤ n → ∀ (N : ℕ), R₀ * (n : ℝ) ≤ (N : ℝ) →
        let m : ℕ := ⌊lam * (n : ℝ)⌋₊
        1 - δ ≤ eventProb (fun p :
            (Fin m → Fin k → Fin n) × (Fin N → Fin m) × Fin m =>
          0 < (List.ofFn p.2.1).count p.2.2 ∧
            relativeError (uniformHashHypergraph p.1) (List.ofFn p.2.1) p.2.2 ≤ ε) := by
  have hlam_lt' : lam < peelabilityThreshold k k 1 := by
    rwa [← uniformPeelabilityThreshold_eq k]
  rcases theorem_peel_mixed k k hk hk (α := 1) (by norm_num) (by norm_num) hlam0 hlam_lt' hε hδ
    with ⟨n₀, R₀, hn₀, hR₀, hmix⟩
  refine ⟨n₀, R₀, hn₀, hR₀, fun n hn N hN => ?_⟩
  intro m
  have hbase := hmix n hn N hN
  have hm1_eq : ⌊(1 : ℝ) * (m : ℝ)⌋₊ = m := by simp
  dsimp only at hbase
  rw [hm1_eq, Nat.sub_self] at hbase
  -- Equivalence between `k`-uniform configs and `(m, 0)` mixed configs.
  let eE : Fin m ≃ Fin m ⊕ Fin 0 :=
    { toFun := Sum.inl
      invFun := Sum.elim id Fin.elim0
      left_inv := fun _ => rfl
      right_inv := fun x => by cases x with | inl _ => rfl | inr j => exact j.elim0 }
  let eH : (Fin m → Fin k → Fin n) ≃ MixedHashMap (Fin n) m 0 k k :=
    { toFun := fun h => (h, fun j => j.elim0)
      invFun := fun h => h.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨h₁, h₂⟩ => Prod.ext rfl (funext fun j => j.elim0) }
  let eS : (Fin N → Fin m) ≃ (Fin N → Fin m ⊕ Fin 0) :=
    Equiv.arrowCongr (Equiv.refl (Fin N)) eE
  let eAll :
      ((Fin m → Fin k → Fin n) × (Fin N → Fin m) × Fin m) ≃
        (MixedHashMap (Fin n) m 0 k k × (Fin N → Fin m ⊕ Fin 0) × (Fin m ⊕ Fin 0)) :=
    Equiv.prodCongr eH (Equiv.prodCongr eS eE)
  have heq_prob :
      eventProb (fun p : (Fin m → Fin k → Fin n) × (Fin N → Fin m) × Fin m =>
        0 < (List.ofFn p.2.1).count p.2.2 ∧
          relativeError (uniformHashHypergraph p.1) (List.ofFn p.2.1) p.2.2 ≤ ε) =
      eventProb (fun q : MixedHashMap (Fin n) m 0 k k × (Fin N → Fin m ⊕ Fin 0) ×
          (Fin m ⊕ Fin 0) =>
        0 < (List.ofFn q.2.1).count q.2.2 ∧
          relativeError q.1.toMultiHypergraph (List.ofFn q.2.1) q.2.2 ≤ ε) := by
    rw [← eventProb_equiv eAll]
    refine eventProb_congr fun ⟨h, I, e⟩ => ?_
    have hlist : List.ofFn (eS I) = (List.ofFn I).map Sum.inl := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
      simp only [List.getElem_ofFn, List.getElem_map]
      rfl
    have hcount : (List.ofFn (eS I)).count (eE e) = (List.ofFn I).count e := by
      rw [hlist]
      exact List.count_map_of_injective (List.ofFn I) Sum.inl Sum.inl_injective e
    have hest :
        conservativeEstimate (eH h).toMultiHypergraph (List.ofFn (eS I)) (eE e) =
          conservativeEstimate (uniformHashHypergraph h) (List.ofFn I) e := by
      rw [conservativeEstimate_eq, conservativeEstimate_eq, hlist]
      have hcnts : conservativeCounters (eH h).toMultiHypergraph ((List.ofFn I).map Sum.inl) =
          conservativeCounters (uniformHashHypergraph h) (List.ofFn I) :=
        conservativeCounters_mixed_zero_eq_uniform h (List.ofFn I)
      rw [hcnts]
      exact edgeEstimate_congr_inc (inc_mixed_zero_eq_uniform h e) _
    have hrel :
        relativeError (eH h).toMultiHypergraph (List.ofFn (eS I)) (eE e) =
          relativeError (uniformHashHypergraph h) (List.ofFn I) e := by
      rw [relativeError_eq, relativeError_eq, hest]
      have hc' :
          @List.count (Fin m ⊕ Fin 0) instBEqOfDecidableEq (eE e) (List.ofFn (eS I)) =
            @List.count (Fin m) instBEqOfDecidableEq e (List.ofFn I) := by
        rw [list_count_beq_eq instBEqOfDecidableEq Sum.instBEq inferInstance inferInstance,
          hcount]
      rw [hc']
    have h1 : (eAll (h, I, e)).1 = eH h := rfl
    have h21 : (eAll (h, I, e)).2.1 = eS I := rfl
    have h22 : (eAll (h, I, e)).2.2 = eE e := rfl
    rw [h1, h21, h22, hcount, hrel]
  rwa [heq_prob]

end MainTheorems

section Witnesses

/-- Joint non-vacuity witness for Theorem 1 (`theorem_CIAC_subcritical`): at `k = 2`
(`λ₂ = 1 / 2`), `λ = 1 / 4`, `ε = 1 / 10`, and `δ = 1 / 10`, all hypotheses hold and yield
explicit asymptotic thresholds `n₀, R₀`. -/
theorem witness_CIAC_subcritical_nonvacuous :
    ∃ (n₀ : ℕ) (R₀ : ℝ), 0 < n₀ ∧ 0 < R₀ ∧
      ∀ (n : ℕ), n₀ ≤ n → ∀ (N : ℕ), R₀ * (n : ℝ) ≤ (N : ℝ) →
        let m : ℕ := ⌊((1 : ℝ) / 4) * (n : ℝ)⌋₊
        1 - (1 : ℝ) / 10 ≤ eventProb (fun p :
            (Fin m → Fin 2 → Fin n) × (Fin N → Fin m) × Fin m =>
          0 < (List.ofFn p.2.1).count p.2.2 ∧
            relativeError (uniformHashHypergraph p.1) (List.ofFn p.2.1) p.2.2 ≤ 1 / 10) := by
  have hlt : (1 : ℝ) / 4 < uniformPeelabilityThreshold 2 := by
    rw [uniformPeelabilityThreshold_two]
    norm_num
  exact theorem_CIAC_subcritical 2 le_rfl (by norm_num) hlt (by norm_num) (by norm_num)

/-- Joint non-vacuity witness for Theorem 2 (`theorem_peel_mixed`) on genuinely mixed arities
`k₁ = 2 ≠ 3 = k₂`, `α = 1 / 2`, `λ = 1 / 4 < 1 / 3 ≤ c_{(2, 3; 1/2)}`. -/
theorem witness_peel_mixed_nonvacuous :
    ∃ (n₀ : ℕ) (R₀ : ℝ), 0 < n₀ ∧ 0 < R₀ ∧
      ∀ (n : ℕ), n₀ ≤ n → ∀ (N : ℕ), R₀ * (n : ℝ) ≤ (N : ℝ) →
        let m : ℕ := ⌊((1 : ℝ) / 4) * (n : ℝ)⌋₊
        let m₁ : ℕ := ⌊((1 : ℝ) / 2) * (m : ℝ)⌋₊
        let m₂ : ℕ := m - m₁
        1 - (1 : ℝ) / 10 ≤ eventProb (fun p :
            MixedHashMap (Fin n) m₁ m₂ 2 3 × (Fin N → Fin m₁ ⊕ Fin m₂) ×
              (Fin m₁ ⊕ Fin m₂) =>
          0 < (List.ofFn p.2.1).count p.2.2 ∧
            relativeError p.1.toMultiHypergraph (List.ofFn p.2.1) p.2.2 ≤ 1 / 10) := by
  have hlt : (1 : ℝ) / 4 < peelabilityThreshold 2 3 (1 / 2) := by
    have hlb := inv_max_le_peelabilityThreshold (k₁ := 2) (k₂ := 3) (α := 1 / 2)
      le_rfl (by omega) (by norm_num) (by norm_num)
    have hmax : ((max 2 3 : ℕ) : ℝ) = 3 := by norm_num
    rw [hmax] at hlb
    linarith
  exact theorem_peel_mixed 2 3 le_rfl (by omega) (by norm_num) (by norm_num) (by norm_num) hlt
    (by norm_num) (by norm_num)

/-- Concrete 3-vertex triangle 2-uniform multi-hypergraph (`e₀ = {0, 1}`, `e₁ = {1, 2}`,
`e₂ = {0, 2}`). -/
def triangleHypergraph : MultiHypergraph (Fin 3) (Fin 3) where
  verts := Finset.univ
  edges := Finset.univ
  inc := fun e =>
    match e with
    | ⟨0, _⟩ => {0, 1}
    | ⟨1, _⟩ => {1, 2}
    | ⟨2, _⟩ => {0, 2}
  inc_subset_verts := fun _ _ _ _ => Finset.mem_univ _
  inc_eq_empty_of_notMem := fun _ h => absurd (Finset.mem_univ _) h

/-- Concrete 3-vertex path 2-uniform multi-hypergraph (`e₀ = {0, 1}`, `e₁ = {1, 2}`). -/
def pathHypergraph : MultiHypergraph (Fin 3) (Fin 2) where
  verts := Finset.univ
  edges := Finset.univ
  inc := fun e =>
    match e with
    | ⟨0, _⟩ => {0, 1}
    | ⟨1, _⟩ => {1, 2}
  inc_subset_verts := fun _ _ _ _ => Finset.mem_univ _
  inc_eq_empty_of_notMem := fun _ h => absurd (Finset.mem_univ _) h

private lemma edgeEstimate_pair {V E : Type*} [DecidableEq V] (H : MultiHypergraph V E)
    (A : V → ℕ) {e : E} {u v : V} (hinc : H.inc e = {u, v}) :
    edgeEstimate H A e = min (A u) (A v) := by
  have hne : (H.inc e).Nonempty := by rw [hinc]; exact ⟨u, by simp⟩
  rw [edgeEstimate_of_nonempty hne]
  simp [hinc]

private lemma conservativeStep_eval {V E : Type*} [DecidableEq V] (H : MultiHypergraph V E)
    (A : V → ℕ) (e : E) (v : V) :
    conservativeStep H A e v =
      if v ∈ H.inc e ∧ A v = edgeEstimate H A e then A v + 1 else A v := by
  split_ifs with h
  · exact conservativeStep_eq_add_one_iff.mpr h
  · exact conservativeStep_eq_self_iff.mpr h

private lemma basicStep_eval {V E : Type*} [DecidableEq V] (H : MultiHypergraph V E)
    (A : V → ℕ) (e : E) (v : V) :
    basicStep H A e v = if v ∈ H.inc e then A v + 1 else A v := by
  split_ifs with h
  · exact basicStep_eq_add_one_of_mem h
  · exact basicStep_eq_of_notMem h

/-- Sharpness witness (`main.tex:119, 138`): on `triangleHypergraph` and stream `[0, 0, 1, 2]`,
conservative Count-Min returns the exact count `2` for edge `0`, strictly outperforming basic
Count-Min which overestimates it as `3`. -/
theorem witness_conservative_strictly_better_than_basic :
    conservativeEstimate triangleHypergraph [0, 0, 1, 2] 0 = 2 ∧
      basicEstimate triangleHypergraph [0, 0, 1, 2] 0 = 3 ∧
      conservativeEstimate triangleHypergraph [0, 0, 1, 2] 0 <
        basicEstimate triangleHypergraph [0, 0, 1, 2] 0 := by
  have hinc0 : triangleHypergraph.inc 0 = {0, 1} := rfl
  have hinc1 : triangleHypergraph.inc 1 = {1, 2} := rfl
  have hinc2 : triangleHypergraph.inc 2 = {0, 2} := rfl
  -- Evaluate conservative counters step-by-step on `[0, 0, 1, 2]`.
  have hc1 : conservativeCounters triangleHypergraph [0] = ![1, 1, 0] := by
    have h0 : conservativeCounters triangleHypergraph [0] =
        conservativeStep triangleHypergraph (fun _ => 0) 0 := by
      simpa using conservativeCounters_concat triangleHypergraph [] 0
    rw [h0]
    have hest : edgeEstimate triangleHypergraph (fun _ => 0) 0 = 0 := edgeEstimate_zero _ _
    funext v
    rw [conservativeStep_eval, hest, hinc0]
    fin_cases v <;> simp
  have hc2 : conservativeCounters triangleHypergraph [0, 0] = ![2, 2, 0] := by
    have hcat : conservativeCounters triangleHypergraph [0, 0] =
        conservativeStep triangleHypergraph (conservativeCounters triangleHypergraph [0]) 0 :=
      conservativeCounters_concat triangleHypergraph [0] 0
    rw [hcat, hc1]
    have hest : edgeEstimate triangleHypergraph ![1, 1, 0] 0 = 1 := by
      rw [edgeEstimate_pair triangleHypergraph ![1, 1, 0] hinc0]; simp
    funext v
    rw [conservativeStep_eval, hest, hinc0]
    fin_cases v <;> simp
  have hc3 : conservativeCounters triangleHypergraph [0, 0, 1] = ![2, 2, 1] := by
    have hcat : conservativeCounters triangleHypergraph [0, 0, 1] =
        conservativeStep triangleHypergraph (conservativeCounters triangleHypergraph [0, 0]) 1 :=
      conservativeCounters_concat triangleHypergraph [0, 0] 1
    rw [hcat, hc2]
    have hest : edgeEstimate triangleHypergraph ![2, 2, 0] 1 = 0 := by
      rw [edgeEstimate_pair triangleHypergraph ![2, 2, 0] hinc1]; simp
    funext v
    rw [conservativeStep_eval, hest, hinc1]
    fin_cases v <;> simp
  have hc4 : conservativeCounters triangleHypergraph [0, 0, 1, 2] = ![2, 2, 2] := by
    have hcat : conservativeCounters triangleHypergraph [0, 0, 1, 2] =
        conservativeStep triangleHypergraph (conservativeCounters triangleHypergraph [0, 0, 1]) 2 :=
      conservativeCounters_concat triangleHypergraph [0, 0, 1] 2
    rw [hcat, hc3]
    have hest : edgeEstimate triangleHypergraph ![2, 2, 1] 2 = 1 := by
      rw [edgeEstimate_pair triangleHypergraph ![2, 2, 1] hinc2]; simp
    funext v
    rw [conservativeStep_eval, hest, hinc2]
    fin_cases v <;> simp
  have hce : conservativeEstimate triangleHypergraph [0, 0, 1, 2] 0 = 2 := by
    rw [conservativeEstimate_eq, hc4, edgeEstimate_pair triangleHypergraph ![2, 2, 2] hinc0]
    simp
  -- Evaluate basic counters step-by-step on `[0, 0, 1, 2]`.
  have hb1 : basicCounters triangleHypergraph [0] = ![1, 1, 0] := by
    have h0 : basicCounters triangleHypergraph [0] =
        basicStep triangleHypergraph (fun _ => 0) 0 := by
      simpa using basicCounters_concat triangleHypergraph [] 0
    rw [h0]
    funext v
    rw [basicStep_eval, hinc0]
    fin_cases v <;> simp
  have hb2 : basicCounters triangleHypergraph [0, 0] = ![2, 2, 0] := by
    have hcat : basicCounters triangleHypergraph [0, 0] =
        basicStep triangleHypergraph (basicCounters triangleHypergraph [0]) 0 :=
      basicCounters_concat triangleHypergraph [0] 0
    rw [hcat, hb1]
    funext v
    rw [basicStep_eval, hinc0]
    fin_cases v <;> simp
  have hb3 : basicCounters triangleHypergraph [0, 0, 1] = ![2, 3, 1] := by
    have hcat : basicCounters triangleHypergraph [0, 0, 1] =
        basicStep triangleHypergraph (basicCounters triangleHypergraph [0, 0]) 1 :=
      basicCounters_concat triangleHypergraph [0, 0] 1
    rw [hcat, hb2]
    funext v
    rw [basicStep_eval, hinc1]
    fin_cases v <;> simp
  have hb4 : basicCounters triangleHypergraph [0, 0, 1, 2] = ![3, 3, 2] := by
    have hcat : basicCounters triangleHypergraph [0, 0, 1, 2] =
        basicStep triangleHypergraph (basicCounters triangleHypergraph [0, 0, 1]) 2 :=
      basicCounters_concat triangleHypergraph [0, 0, 1] 2
    rw [hcat, hb3]
    funext v
    rw [basicStep_eval, hinc2]
    fin_cases v <;> simp
  have hbe : basicEstimate triangleHypergraph [0, 0, 1, 2] 0 = 3 := by
    rw [basicEstimate_eq, hb4, edgeEstimate_pair triangleHypergraph ![3, 3, 2] hinc0]
    simp
  exact ⟨hce, hbe, by omega⟩

/-- Non-peelability witness: `triangleHypergraph` is 2-regular and therefore not peelable. -/
theorem witness_triangle_not_isPeelable : ¬ IsPeelable triangleHypergraph := by
  have hdeg : triangleHypergraph.HasMinDegree 2 := by
    intro v _
    rw [MultiHypergraph.degree_def]
    fin_cases v
    · have hsub : ({0, 2} : Finset (Fin 3)) ⊆ triangleHypergraph.incEdges 0 := by
        intro e he
        rw [MultiHypergraph.mem_incEdges_iff]
        fin_cases e <;> simp [triangleHypergraph] at he ⊢
      exact (show #({0, 2} : Finset (Fin 3)) = 2 by decide) ▸ Finset.card_le_card hsub
    · have hsub : ({0, 1} : Finset (Fin 3)) ⊆ triangleHypergraph.incEdges 1 := by
        intro e he
        rw [MultiHypergraph.mem_incEdges_iff]
        fin_cases e <;> simp [triangleHypergraph] at he ⊢
      exact (show #({0, 1} : Finset (Fin 3)) = 2 by decide) ▸ Finset.card_le_card hsub
    · have hsub : ({1, 2} : Finset (Fin 3)) ⊆ triangleHypergraph.incEdges 2 := by
        intro e he
        rw [MultiHypergraph.mem_incEdges_iff]
        fin_cases e <;> simp [triangleHypergraph] at he ⊢
      exact (show #({1, 2} : Finset (Fin 3)) = 2 by decide) ▸ Finset.card_le_card hsub
  have hcore : triangleHypergraph.IsSubhypergraph (triangleHypergraph.kCore 2) :=
    triangleHypergraph.isSubhypergraph_kCore_of_hasMinDegree
      (MultiHypergraph.IsSubhypergraph.refl _) hdeg
  intro hpeel
  rw [isPeelable_iff] at hpeel
  have h0 : (0 : Fin 3) ∈ (triangleHypergraph.kCore 2).verts := hcore.1 (Finset.mem_univ 0)
  rw [hpeel] at h0
  exact Finset.notMem_empty 0 h0

/-- Peelability and zero-error witness: `pathHypergraph` is peelable and estimates edge `0`
(which contains the degree-1 vertex `0`) with exact zero relative error on `[0, 0, 1]`. -/
theorem witness_path_isPeelable :
    IsPeelable pathHypergraph ∧ relativeError pathHypergraph [0, 0, 1] 0 = 0 := by
  constructor
  · rw [isPeelable_iff]
    ext v
    simp only [Finset.notMem_empty, iff_false]
    intro hv
    have hcore_deg := pathHypergraph.hasMinDegree_kCore 2
    have hsub := pathHypergraph.isSubhypergraph_kCore 2
    have h0not : (0 : Fin 3) ∉ (pathHypergraph.kCore 2).verts := by
      intro h0
      have hd0 : 2 ≤ (pathHypergraph.kCore 2).degree 0 := hcore_deg 0 h0
      have hdle : (pathHypergraph.kCore 2).degree 0 ≤ pathHypergraph.degree 0 := hsub.degree_le 0
      have hp0 : pathHypergraph.incEdges 0 ⊆ {0} := by
        intro e he
        rw [MultiHypergraph.mem_incEdges_iff] at he
        fin_cases e <;> simp [pathHypergraph] at he ⊢
      have hcard : pathHypergraph.degree 0 ≤ 1 := by
        rw [MultiHypergraph.degree_def]
        exact (Finset.card_le_card hp0).trans (by simp)
      omega
    have h2not : (2 : Fin 3) ∉ (pathHypergraph.kCore 2).verts := by
      intro h2
      have hd2 : 2 ≤ (pathHypergraph.kCore 2).degree 2 := hcore_deg 2 h2
      have hdle : (pathHypergraph.kCore 2).degree 2 ≤ pathHypergraph.degree 2 := hsub.degree_le 2
      have hp2 : pathHypergraph.incEdges 2 ⊆ {1} := by
        intro e he
        rw [MultiHypergraph.mem_incEdges_iff] at he
        fin_cases e <;> simp [pathHypergraph] at he ⊢
      have hcard : pathHypergraph.degree 2 ≤ 1 := by
        rw [MultiHypergraph.degree_def]
        exact (Finset.card_le_card hp2).trans (by simp)
      omega
    have h1not : (1 : Fin 3) ∉ (pathHypergraph.kCore 2).verts := by
      intro h1
      have hd1 : 2 ≤ (pathHypergraph.kCore 2).degree 1 := hcore_deg 1 h1
      rw [MultiHypergraph.degree_def] at hd1
      have hemp : (pathHypergraph.kCore 2).incEdges 1 = ∅ := by
        ext e
        simp only [Finset.notMem_empty, iff_false]
        intro he
        have he_edges : e ∈ (pathHypergraph.kCore 2).edges :=
          (MultiHypergraph.mem_incEdges_iff.mp he).1
        have hinc_eq : (pathHypergraph.kCore 2).inc e = pathHypergraph.inc e := hsub.2.2 he_edges
        have he_cases : e = 0 ∨ e = 1 := by
          match e with
          | ⟨0, _⟩ => exact Or.inl rfl
          | ⟨1, _⟩ => exact Or.inr rfl
        rcases he_cases with rfl | rfl
        · have h0_in : (0 : Fin 3) ∈ (pathHypergraph.kCore 2).inc 0 := by
            rw [hinc_eq]; simp [pathHypergraph]
          exact h0not ((pathHypergraph.kCore 2).mem_verts_of_mem_inc h0_in)
        · have h2_in : (2 : Fin 3) ∈ (pathHypergraph.kCore 2).inc 1 := by
            rw [hinc_eq]; simp [pathHypergraph]
          exact h2not ((pathHypergraph.kCore 2).mem_verts_of_mem_inc h2_in)
      rw [hemp] at hd1
      simp at hd1
    fin_cases v
    · exact h0not hv
    · exact h1not hv
    · exact h2not hv
  · apply relativeError_eq_zero_of_estimate_eq
    have hdeg0 : pathHypergraph.incEdges 0 = {0} := by
      ext e
      rw [MultiHypergraph.mem_incEdges_iff, Finset.mem_singleton]
      fin_cases e <;> simp [pathHypergraph]
    exact conservativeEstimate_eq_count_of_incEdges_singleton
      (H := pathHypergraph) (e := 0) (v := 0)
      (by simp [pathHypergraph]) hdeg0 [0, 0, 1]

end Witnesses

end Papers.arxiv_2302_05245
