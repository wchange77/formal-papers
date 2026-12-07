module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen-Han Hsieh, Ya-Chun Liang,
   "Asymptotically Robust Learning-Augmented Algorithms for Preemptive FIFO Buffer Management",
   arXiv:2604.26349, https://arxiv.org/abs/2604.26349. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_26349.Algorithms

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2604_26349.BufferClearing

/-!
# Unconditional Competitiveness Bounds for `Greedy` and `PG(β)`

Proves unconditional strict competitive bounds under standard Lean axioms for the two concrete
baseline algorithms referenced in Table 1 and Sections 3–4 of `arXiv:2604.26349`:

- `Papers.arxiv_2604_26349.greedy_strictly_two_competitive`: `Greedy` is strictly
  `2`-competitive on all flushed arrival sequences (Kesselman et al. 2004, `main.tex:380`).
- `Papers.arxiv_2604_26349.pg_strictly_competitive`: `Preemptive Greedy` `PG(β)` is strictly
  `2β / (β - 1)`-competitive for every `β > 1` on all flushed arrival sequences.
- `Papers.arxiv_2604_26349.pg_sqrt3_param_strictly_competitive`: instantiating `β = 2 + √3`
  yields strict `(1 + √3)`-competitiveness for `PG(2 + √3)`, providing an unconditional verified
  concrete fallback algorithm for Corollary 1 refutations and bounded-value robustness bounds.
-/

public section

namespace Papers.arxiv_2604_26349

open scoped NNReal

/-! ### Heavy-Packet Counts, Prefix Lengths, and Discrete Layer-Cake Summation -/

/-- Number of packets in `l` with value at least `t`. -/
noncomputable def heavyCount (t : ℝ≥0) : List Packet → ℕ
  | [] => 0
  | p :: ps => by
      classical
      exact (if t ≤ p.val then 1 else 0) + heavyCount t ps

/-- Length of the maximal leading prefix of packets in `l` with value at least `t`. -/
noncomputable def heavyPrefix (t : ℝ≥0) : List Packet → ℕ
  | [] => 0
  | p :: ps => by
      classical
      exact if t ≤ p.val then 1 + heavyPrefix t ps else 0

private theorem heavyCount_nil (t : ℝ≥0) : heavyCount t [] = 0 := by rfl

private theorem heavyCount_cons_pos {t : ℝ≥0} {p : Packet} (hp : t ≤ p.val) (ps : List Packet) :
    heavyCount t (p :: ps) = 1 + heavyCount t ps := by
  classical
  simp [heavyCount, hp]

private theorem heavyCount_cons_neg {t : ℝ≥0} {p : Packet} (hp : ¬ t ≤ p.val) (ps : List Packet) :
    heavyCount t (p :: ps) = heavyCount t ps := by
  classical
  simp [heavyCount, hp]

private theorem heavyCount_append (t : ℝ≥0) (l₁ l₂ : List Packet) :
    heavyCount t (l₁ ++ l₂) = heavyCount t l₁ + heavyCount t l₂ := by
  classical
  induction l₁ with
  | nil => simp [heavyCount]
  | cons p ps ih =>
      simp only [List.cons_append, heavyCount, ih]
      omega

private theorem heavyCount_le_length (t : ℝ≥0) (l : List Packet) :
    heavyCount t l ≤ l.length := by
  classical
  induction l with
  | nil => simp [heavyCount]
  | cons p ps ih =>
      simp only [heavyCount, List.length_cons]
      split_ifs <;> omega

private theorem heavyCount_sublist {t : ℝ≥0} {l₁ l₂ : List Packet} (h : List.Sublist l₁ l₂) :
    heavyCount t l₁ ≤ heavyCount t l₂ := by
  classical
  induction h with
  | slnil => exact le_rfl
  | cons p _ ih =>
      simp only [heavyCount]
      split_ifs <;> omega
  | cons_cons p _ ih =>
      simp only [heavyCount]
      split_ifs <;> omega

private theorem heavyPrefix_nil (t : ℝ≥0) : heavyPrefix t [] = 0 := by rfl

private theorem heavyPrefix_cons_pos {t : ℝ≥0} {p : Packet} (hp : t ≤ p.val) (ps : List Packet) :
    heavyPrefix t (p :: ps) = 1 + heavyPrefix t ps := by
  classical
  simp [heavyPrefix, hp]

private theorem heavyPrefix_cons_neg {t : ℝ≥0} {p : Packet} (hp : ¬ t ≤ p.val) (ps : List Packet) :
    heavyPrefix t (p :: ps) = 0 := by
  classical
  simp [heavyPrefix, hp]

private theorem heavyPrefix_eq_length_of_heavyCount_eq {t : ℝ≥0} {l : List Packet}
    (h : heavyCount t l = l.length) : heavyPrefix t l = l.length := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
      by_cases hp : t ≤ p.val
      · rw [heavyCount_cons_pos hp, List.length_cons] at h
        rw [heavyPrefix_cons_pos hp, List.length_cons, ih (by omega)]
        omega
      · rw [heavyCount_cons_neg hp, List.length_cons] at h
        have hle := heavyCount_le_length t ps
        omega

private theorem heavyPrefix_append_ge (t : ℝ≥0) (l₁ l₂ : List Packet) :
    heavyPrefix t l₁ ≤ heavyPrefix t (l₁ ++ l₂) := by
  induction l₁ with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
      by_cases hp : t ≤ p.val
      · simp only [List.cons_append, heavyPrefix_cons_pos hp]
        omega
      · simp only [List.cons_append, heavyPrefix_cons_neg hp]
        exact le_rfl

private theorem heavyPrefix_erase_light {t : ℝ≥0} (pre suf : List Packet) {q : Packet}
    (hq : ¬ t ≤ q.val) :
    heavyPrefix t (pre ++ q :: suf) ≤ heavyPrefix t (pre ++ suf) := by
  induction pre with
  | nil =>
      simp only [List.nil_append, heavyPrefix_cons_neg hq]
      exact Nat.zero_le _
  | cons p ps ih =>
      by_cases hp : t ≤ p.val
      · simp only [List.cons_append, heavyPrefix_cons_pos hp]
        omega
      · simp only [List.cons_append, heavyPrefix_cons_neg hp]
        exact le_rfl

private theorem heavyPrefix_erase_any (t : ℝ≥0) (pre suf : List Packet) (q : Packet) :
    heavyPrefix t (pre ++ q :: suf) ≤ heavyPrefix t (pre ++ suf) + 1 := by
  induction pre with
  | nil =>
      simp only [List.nil_append]
      by_cases hq : t ≤ q.val
      · rw [heavyPrefix_cons_pos hq]
        omega
      · rw [heavyPrefix_cons_neg hq]
        omega
  | cons p ps ih =>
      by_cases hp : t ≤ p.val
      · simp only [List.cons_append, heavyPrefix_cons_pos hp]
        omega
      · simp only [List.cons_append, heavyPrefix_cons_neg hp]
        omega

private theorem exists_light_of_heavyCount_lt_length {t : ℝ≥0} {l : List Packet}
    (h : heavyCount t l < l.length) : ∃ q ∈ l, q.val < t := by
  induction l with
  | nil => simp [heavyCount] at h
  | cons p ps ih =>
      by_cases hp : t ≤ p.val
      · rw [heavyCount_cons_pos hp, List.length_cons] at h
        rcases ih (by omega) with ⟨q, hq, hlt⟩
        exact ⟨q, List.mem_cons_of_mem p hq, hlt⟩
      · exact ⟨p, List.mem_cons_self, lt_of_not_ge hp⟩

private theorem heavyCount_lt_length_of_light {t : ℝ≥0} {l : List Packet} {q : Packet}
    (hq : q ∈ l) (hlt : ¬ t ≤ q.val) : heavyCount t l < l.length := by
  induction l with
  | nil => cases hq
  | cons a as ih =>
      rcases List.mem_cons.mp hq with rfl | hmem
      · rw [heavyCount_cons_neg hlt, List.length_cons]
        have := heavyCount_le_length t as
        omega
      · by_cases ha : t ≤ a.val
        · rw [heavyCount_cons_pos ha, List.length_cons]
          have := ih hmem
          omega
        · rw [heavyCount_cons_neg ha, List.length_cons]
          have := heavyCount_le_length t as
          omega

/-- Discrete layer-cake summation over sorted threshold values `vs` starting from `prev`. -/
def layerCake : ℝ≥0 → List ℝ≥0 → (ℝ≥0 → ℝ) → ℝ
  | _, [], _ => 0
  | prev, v :: vs, f => ((v : ℝ) - (prev : ℝ)) * f v + layerCake v vs f

private theorem layerCake_add (prev : ℝ≥0) (vs : List ℝ≥0) (f g : ℝ≥0 → ℝ) :
    layerCake prev vs (fun t ↦ f t + g t) = layerCake prev vs f + layerCake prev vs g := by
  induction vs generalizing prev with
  | nil => simp [layerCake]
  | cons v vs ih =>
      simp only [layerCake, ih v]
      ring

private theorem layerCake_smul (prev : ℝ≥0) (vs : List ℝ≥0) (c : ℝ) (f : ℝ≥0 → ℝ) :
    layerCake prev vs (fun t ↦ c * f t) = c * layerCake prev vs f := by
  induction vs generalizing prev with
  | nil => simp [layerCake]
  | cons v vs ih =>
      simp only [layerCake, ih v]
      ring

private theorem layerCake_mono {prev : ℝ≥0} {vs : List ℝ≥0} {f g : ℝ≥0 → ℝ}
    (hsorted : List.Pairwise (· ≤ ·) (prev :: vs)) (hle : ∀ t, f t ≤ g t) :
    layerCake prev vs f ≤ layerCake prev vs g := by
  induction vs generalizing prev with
  | nil => exact le_rfl
  | cons v vs ih =>
      rw [List.pairwise_cons] at hsorted
      have hprev_le : (prev : ℝ) ≤ (v : ℝ) := hsorted.1 v List.mem_cons_self
      have hterm : ((v : ℝ) - (prev : ℝ)) * f v ≤ ((v : ℝ) - (prev : ℝ)) * g v :=
        mul_le_mul_of_nonneg_left (hle v) (sub_nonneg.mpr hprev_le)
      have hrest := ih hsorted.2
      simp only [layerCake]
      linarith

private noncomputable def indGe (x t : ℝ≥0) : ℝ := by
  classical
  exact if t ≤ x then 1 else 0

private theorem indGe_pos {x t : ℝ≥0} (h : t ≤ x) : indGe x t = 1 := by
  classical
  simp [indGe, h]

private theorem indGe_neg {x t : ℝ≥0} (h : ¬ t ≤ x) : indGe x t = 0 := by
  classical
  simp [indGe, h]

private theorem layerCake_indicator_zero {prev : ℝ≥0} {vs : List ℝ≥0} {x : ℝ≥0}
    (hsorted : List.Pairwise (· ≤ ·) (prev :: vs)) (hx : x ≤ prev) :
    layerCake prev vs (indGe x) = 0 := by
  induction vs generalizing prev with
  | nil => rfl
  | cons v vs ih =>
      rw [List.pairwise_cons] at hsorted
      have hpv : prev ≤ v := hsorted.1 v List.mem_cons_self
      have hrest := ih hsorted.2 (hx.trans hpv)
      simp only [layerCake, hrest, add_zero]
      by_cases hvx : v ≤ x
      · have heq : v = prev := le_antisymm (hvx.trans hx) hpv
        simp [heq]
      · simp [indGe_neg hvx]

private theorem layerCake_indicator {prev : ℝ≥0} {vs : List ℝ≥0} {x : ℝ≥0}
    (hsorted : List.Pairwise (· ≤ ·) (prev :: vs))
    (hge : prev ≤ x) (hmem : x ∈ prev :: vs) :
    layerCake prev vs (indGe x) = (x : ℝ) - (prev : ℝ) := by
  induction vs generalizing prev with
  | nil =>
      simp only [List.mem_singleton] at hmem
      subst hmem
      simp [layerCake]
  | cons v vs ih =>
      rw [List.pairwise_cons] at hsorted
      have hpv : prev ≤ v := hsorted.1 v List.mem_cons_self
      by_cases hxp : x = prev
      · subst hxp
        have hz := layerCake_indicator_zero (List.pairwise_cons.mpr hsorted) le_rfl
        simpa using hz
      · have hmem' : x ∈ v :: vs := by
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact absurd rfl hxp
          · exact hrest
        have hvx : v ≤ x := by
          rcases List.mem_cons.mp hmem' with rfl | htail
          · exact le_rfl
          · exact (List.pairwise_cons.mp hsorted.2).1 x htail
        have hrest := ih hsorted.2 hvx hmem'
        simp only [layerCake, indGe_pos hvx, mul_one, hrest]
        ring

private theorem layerCake_heavyCount {vs : List ℝ≥0} {l : List Packet}
    (hsorted : List.Pairwise (· ≤ ·) (0 :: vs))
    (hmem : ∀ p ∈ l, p.val ∈ 0 :: vs) :
    layerCake 0 vs (fun t ↦ (heavyCount t l : ℝ)) = bufVal l := by
  induction l with
  | nil =>
      have hzero : (fun t ↦ (heavyCount t [] : ℝ)) = fun _ ↦ 0 := by
        funext t
        simp [heavyCount_nil]
      have h0 : ∀ (prev : ℝ≥0) (us : List ℝ≥0), layerCake prev us (fun _ ↦ 0) = 0 := by
        intro prev us
        induction us generalizing prev with
        | nil => rfl
        | cons u us ihu => simp [layerCake, ihu u]
      rw [hzero, h0, bufVal_nil]
  | cons p ps ih =>
      have hfun : (fun t ↦ (heavyCount t (p :: ps) : ℝ)) =
          fun t ↦ indGe p.val t + (heavyCount t ps : ℝ) := by
        funext t
        by_cases ht : t ≤ p.val
        · simp [heavyCount_cons_pos ht, indGe_pos ht]
        · simp [heavyCount_cons_neg ht, indGe_neg ht]
      rw [hfun, layerCake_add]
      have hp_eq := layerCake_indicator hsorted zero_le (hmem p List.mem_cons_self)
      have hps_eq := ih (fun q hq ↦ hmem q (List.mem_cons_of_mem p hq))
      have hp_eq' : layerCake 0 vs (indGe p.val) = (p.val : ℝ) := by
        simpa using hp_eq
      rw [hp_eq', hps_eq, bufVal_cons]

private noncomputable def insertSorted (x : ℝ≥0) : List ℝ≥0 → List ℝ≥0
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

private noncomputable def sortVals : List ℝ≥0 → List ℝ≥0
  | [] => []
  | x :: xs => insertSorted x (sortVals xs)

private theorem mem_insertSorted {x y : ℝ≥0} {l : List ℝ≥0} :
    y ∈ insertSorted x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons z zs ih =>
      simp only [insertSorted]
      split_ifs
      · simp [List.mem_cons]
      · simp only [List.mem_cons, ih]
        tauto

private theorem pairwise_insertSorted {x : ℝ≥0} {l : List ℝ≥0}
    (h : List.Pairwise (· ≤ ·) l) : List.Pairwise (· ≤ ·) (insertSorted x l) := by
  induction l with
  | nil => simp [insertSorted]
  | cons z zs ih =>
      rw [List.pairwise_cons] at h
      simp only [insertSorted]
      split_ifs with hxz
      · rw [List.pairwise_cons]
        refine ⟨?_, List.pairwise_cons.mpr h⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hzs
        · exact hxz
        · exact hxz.trans (h.1 y hzs)
      · rw [List.pairwise_cons]
        refine ⟨?_, ih h.2⟩
        intro y hy
        rcases mem_insertSorted.mp hy with rfl | hzs
        · exact le_of_not_ge hxz
        · exact h.1 y hzs

private theorem pairwise_sortVals (l : List ℝ≥0) : List.Pairwise (· ≤ ·) (sortVals l) := by
  induction l with
  | nil => simp [sortVals]
  | cons x xs ih => exact pairwise_insertSorted ih

private theorem mem_sortVals {x : ℝ≥0} {l : List ℝ≥0} (h : x ∈ l) : x ∈ sortVals l := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
      rcases List.mem_cons.mp h with rfl | hy
      · exact mem_insertSorted.mpr (Or.inl rfl)
      · exact mem_insertSorted.mpr (Or.inr (ih hy))

/-- Layer-cake comparison lemma: if `heavyCount t l₁ ≤ c₁ * heavyCount t l₂ + c₂ * heavyCount t l₃`
holds for every threshold `t : ℝ≥0`, then `bufVal l₁ ≤ c₁ * bufVal l₂ + c₂ * bufVal l₃`. -/
theorem bufVal_le_of_heavyCount_linear {l₁ l₂ l₃ : List Packet} {c₁ c₂ : ℝ}
    (h : ∀ t : ℝ≥0, (heavyCount t l₁ : ℝ) ≤ c₁ * (heavyCount t l₂ : ℝ) +
      c₂ * (heavyCount t l₃ : ℝ)) :
    bufVal l₁ ≤ c₁ * bufVal l₂ + c₂ * bufVal l₃ := by
  set vs := sortVals ((l₁ ++ l₂ ++ l₃).map Packet.val)
  have hsorted : List.Pairwise (· ≤ ·) (0 :: vs) := by
    rw [List.pairwise_cons]
    exact ⟨fun _ _ ↦ zero_le, pairwise_sortVals _⟩
  have hmem₁ : ∀ p ∈ l₁, p.val ∈ 0 :: vs := fun p hp ↦
    List.mem_cons_of_mem 0 (mem_sortVals (List.mem_map.mpr ⟨p, by simp [hp], rfl⟩))
  have hmem₂ : ∀ p ∈ l₂, p.val ∈ 0 :: vs := fun p hp ↦
    List.mem_cons_of_mem 0 (mem_sortVals (List.mem_map.mpr ⟨p, by simp [hp], rfl⟩))
  have hmem₃ : ∀ p ∈ l₃, p.val ∈ 0 :: vs := fun p hp ↦
    List.mem_cons_of_mem 0 (mem_sortVals (List.mem_map.mpr ⟨p, by simp [hp], rfl⟩))
  have hmono := layerCake_mono hsorted h
  rw [layerCake_heavyCount hsorted hmem₁, layerCake_add, layerCake_smul, layerCake_smul,
    layerCake_heavyCount hsorted hmem₂, layerCake_heavyCount hsorted hmem₃] at hmono
  exact hmono

/-! ### Strict 2-Competitiveness of `Greedy` (Kesselman et al. 2004) -/

private theorem greedyInsert_heavy_step (cap : ℕ) (t : ℝ≥0) (buf : List Packet)
    (hbuf : buf.length ≤ cap) (p : Packet) :
    (¬ t ≤ p.val →
      heavyCount t (greedyInsert cap buf p) = heavyCount t buf ∧
      heavyPrefix t buf ≤ heavyPrefix t (greedyInsert cap buf p)) ∧
    (t ≤ p.val →
      (heavyCount t buf < cap →
        heavyCount t (greedyInsert cap buf p) = heavyCount t buf + 1 ∧
        heavyPrefix t buf ≤ heavyPrefix t (greedyInsert cap buf p)) ∧
      (heavyCount t buf = cap →
        heavyCount t (greedyInsert cap buf p) = cap ∧
        heavyPrefix t (greedyInsert cap buf p) = cap)) := by
  constructor
  · intro hp
    by_cases hcap : cap = 0
    · subst hcap
      have hnil : buf = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hbuf)
      subst hnil
      simp [greedyInsert_zero, heavyCount_nil, heavyPrefix_nil]
    · by_cases hlt : buf.length < cap
      · rw [greedyInsert_of_lt hlt]
        refine ⟨?_, heavyPrefix_append_ge t buf [p]⟩
        rw [heavyCount_append, heavyCount_cons_neg hp, heavyCount_nil, add_zero]
      · by_cases hmin : minPacketVal buf < p.val
        · rw [greedyInsert_of_full_lt hcap hlt hmin]
          have hne : buf ≠ [] := by
            intro hemp
            subst hemp
            simp at hlt
            omega
          rcases eraseFirstPred_split (P := fun q ↦ q.val = minPacketVal buf)
            (exists_minPacketVal hne) with ⟨pre, suf, q, hbuf_eq, herase, hq_eq, _⟩
          have hq_light : ¬ t ≤ q.val := by
            intro hge
            have hlt_t : p.val < t := lt_of_not_ge hp
            rw [hq_eq] at hge
            exact not_lt_of_ge hge (lt_trans hmin hlt_t)
          rw [herase]
          refine ⟨?_, ?_⟩
          · rw [hbuf_eq, heavyCount_append, heavyCount_append, heavyCount_cons_neg hp,
              heavyCount_nil, add_zero, heavyCount_append, heavyCount_cons_neg hq_light]
          · rw [hbuf_eq]
            exact (heavyPrefix_erase_light pre suf hq_light).trans
              (heavyPrefix_append_ge t (pre ++ suf) [p])
        · rw [greedyInsert_of_full_ge hcap hlt (le_of_not_gt hmin)]
          exact ⟨rfl, le_rfl⟩
  · intro hp
    constructor
    · intro hlt_cap
      have hcap : cap ≠ 0 := by omega
      by_cases hlt : buf.length < cap
      · rw [greedyInsert_of_lt hlt]
        refine ⟨?_, heavyPrefix_append_ge t buf [p]⟩
        rw [heavyCount_append, heavyCount_cons_pos hp, heavyCount_nil]
      · have hlen_eq : buf.length = cap := by omega
        have hlt_len : heavyCount t buf < buf.length := by omega
        rcases exists_light_of_heavyCount_lt_length hlt_len with ⟨r, hr, hr_lt⟩
        have hmin_lt : minPacketVal buf < p.val :=
          lt_of_le_of_lt (minPacketVal_le hr) (lt_of_lt_of_le hr_lt hp)
        rw [greedyInsert_of_full_lt hcap hlt hmin_lt]
        have hne : buf ≠ [] := List.ne_nil_of_mem hr
        rcases eraseFirstPred_split (P := fun q ↦ q.val = minPacketVal buf)
          (exists_minPacketVal hne) with ⟨pre, suf, q, hbuf_eq, herase, hq_eq, _⟩
        have hq_light : ¬ t ≤ q.val := by
          intro hge
          have h1 : q.val ≤ r.val := hq_eq.symm ▸ minPacketVal_le hr
          exact not_lt_of_ge (hge.trans h1) hr_lt
        rw [herase]
        refine ⟨?_, ?_⟩
        · rw [hbuf_eq, heavyCount_append, heavyCount_append, heavyCount_cons_pos hp,
            heavyCount_nil, heavyCount_append, heavyCount_cons_neg hq_light]
        · rw [hbuf_eq]
          exact (heavyPrefix_erase_light pre suf hq_light).trans
            (heavyPrefix_append_ge t (pre ++ suf) [p])
    · intro heq_cap
      by_cases hcap : cap = 0
      · subst hcap
        simp [greedyInsert_zero, heavyCount_nil, heavyPrefix_nil]
      · have hlen_eq : buf.length = cap := le_antisymm hbuf (heq_cap ▸ heavyCount_le_length t buf)
        have hnot_lt : ¬ buf.length < cap := by omega
        have hall_heavy : ∀ q ∈ buf, t ≤ q.val := by
          intro q hq
          by_contra hlt_q
          have hlt_c := heavyCount_lt_length_of_light hq hlt_q
          omega
        by_cases hmin : minPacketVal buf < p.val
        · rw [greedyInsert_of_full_lt hcap hnot_lt hmin]
          have hne : buf ≠ [] := by
            intro hemp
            subst hemp
            simp at hlen_eq
            omega
          rcases eraseFirstPred_split (P := fun q ↦ q.val = minPacketVal buf)
            (exists_minPacketVal hne) with ⟨pre, suf, q, hbuf_eq, herase, _, _⟩
          have hq_heavy : t ≤ q.val := hall_heavy q (by rw [hbuf_eq]; simp)
          rw [herase]
          have hhc : heavyCount t (pre ++ suf ++ [p]) = cap := by
            have h1 : heavyCount t (pre ++ q :: suf) = cap := hbuf_eq ▸ heq_cap
            rw [heavyCount_append, heavyCount_cons_pos hq_heavy] at h1
            rw [heavyCount_append, heavyCount_append, heavyCount_cons_pos hp, heavyCount_nil]
            omega
          have hlen_new : (pre ++ suf ++ [p]).length = cap := by
            have h1 : (pre ++ q :: suf).length = cap := hbuf_eq ▸ hlen_eq
            simp only [List.length_append, List.length_cons, List.length_nil] at h1 ⊢
            omega
          refine ⟨hhc, ?_⟩
          have hpfx := heavyPrefix_eq_length_of_heavyCount_eq (hhc.trans hlen_new.symm)
          omega
        · rw [greedyInsert_of_full_ge hcap hnot_lt (le_of_not_gt hmin)]
          refine ⟨heq_cap, ?_⟩
          have hpfx := heavyPrefix_eq_length_of_heavyCount_eq (heq_cap.trans hlen_eq.symm)
          omega

private theorem greedy_arrival_invariant (cap : ℕ) (t : ℝ≥0)
    (ao ag : ℕ) {bo bg arr bo' : List Packet}
    (hbo : bo.length ≤ cap) (hbg : bg.length ≤ cap)
    (hstep : ArrivalStep cap bo arr bo')
    (hI1 : ao ≤ 2 * ag + heavyCount t bg)
    (hI2 : ao + heavyCount t bo ≤ 2 * ag + heavyCount t bg + heavyPrefix t bg) :
    let bg' := arr.foldl (greedyInsert cap) bg
    ao ≤ 2 * ag + heavyCount t bg' ∧
      ao + heavyCount t bo' ≤ 2 * ag + heavyCount t bg' + heavyPrefix t bg' := by
  induction hstep generalizing bg with
  | nil hsub _ =>
      simp only [List.foldl_nil]
      have hhc := heavyCount_sublist (t := t) hsub
      exact ⟨hI1, by omega⟩
  | @drop B₁ B₁' B₂ p ps hsub _ ih =>
      simp only [List.foldl_cons]
      have hhc_drop := heavyCount_sublist (t := t) hsub
      have hB₁'_len : B₁'.length ≤ cap := hsub.length_le.trans hbo
      have hB₁'_hc : heavyCount t B₁' ≤ cap := (heavyCount_le_length t B₁').trans hB₁'_len
      have hbg1 : (greedyInsert cap bg p).length ≤ cap := greedyInsert_length_le cap hbg p
      have hgs := greedyInsert_heavy_step cap t bg hbg p
      by_cases hp : t ≤ p.val
      · have hhc_le := (heavyCount_le_length t bg).trans hbg
        by_cases hlt : heavyCount t bg < cap
        · rcases (hgs.2 hp).1 hlt with ⟨h1, h2⟩
          exact ih hB₁'_len hbg1 (by omega) (by omega)
        · have heq : heavyCount t bg = cap := by omega
          rcases (hgs.2 hp).2 heq with ⟨h1, h2⟩
          exact ih hB₁'_len hbg1 (by omega) (by omega)
      · rcases hgs.1 hp with ⟨h1, h2⟩
        exact ih hB₁'_len hbg1 (by omega) (by omega)
  | @accept B₁ B₁' B₂ p ps hsub hlen _ ih =>
      simp only [List.foldl_cons]
      have hhc_drop := heavyCount_sublist (t := t) hsub
      have hbg1 : (greedyInsert cap bg p).length ≤ cap := greedyInsert_length_le cap hbg p
      have hgs := greedyInsert_heavy_step cap t bg hbg p
      by_cases hp : t ≤ p.val
      · have hhc_le := (heavyCount_le_length t bg).trans hbg
        have hbo_new : heavyCount t (B₁' ++ [p]) = heavyCount t B₁' + 1 := by
          rw [heavyCount_append, heavyCount_cons_pos hp, heavyCount_nil]
        by_cases hlt : heavyCount t bg < cap
        · rcases (hgs.2 hp).1 hlt with ⟨h1, h2⟩
          exact ih hlen hbg1 (by omega) (by omega)
        · have heq : heavyCount t bg = cap := by omega
          rcases (hgs.2 hp).2 heq with ⟨h1, h2⟩
          have hbo_cap : heavyCount t (B₁' ++ [p]) ≤ cap :=
            (heavyCount_le_length t _).trans hlen
          exact ih hlen hbg1 (by omega) (by omega)
      · rcases hgs.1 hp with ⟨h1, h2⟩
        have hbo_new : heavyCount t (B₁' ++ [p]) = heavyCount t B₁' := by
          rw [heavyCount_append, heavyCount_cons_neg hp, heavyCount_nil, add_zero]
        exact ih hlen hbg1 (by omega) (by omega)

private noncomputable def optHeavy (t : ℝ≥0) : Option Packet → ℕ
  | none => 0
  | some p => by
      classical
      exact if t ≤ p.val then 1 else 0

private theorem optHeavy_none (t : ℝ≥0) : optHeavy t none = 0 := by rfl

private theorem optHeavy_some_pos {t : ℝ≥0} {p : Packet} (h : t ≤ p.val) :
    optHeavy t (some p) = 1 := by
  classical
  simp [optHeavy, h]

private theorem optHeavy_some_neg {t : ℝ≥0} {p : Packet} (h : ¬ t ≤ p.val) :
    optHeavy t (some p) = 0 := by
  classical
  simp [optHeavy, h]

private theorem optHeavy_le_one (t : ℝ≥0) (o : Option Packet) : optHeavy t o ≤ 1 := by
  classical
  cases o with
  | none => simp [optHeavy]
  | some p =>
      by_cases h : t ≤ p.val
      · simp [optHeavy_some_pos h]
      · simp [optHeavy_some_neg h]

private theorem optHeavy_add_heavyCount_transmit (t : ℝ≥0) (b : List Packet) :
    optHeavy t (transmit b).1 + heavyCount t (transmit b).2 = heavyCount t b := by
  cases b with
  | nil => simp [optHeavy_none, heavyCount_nil]
  | cons p ps =>
      by_cases hp : t ≤ p.val
      · simp [optHeavy_some_pos hp, heavyCount_cons_pos hp]
      · simp [optHeavy_some_neg hp, heavyCount_cons_neg hp]

private theorem heavyCount_scheduleTransmitted_cons (t : ℝ≥0) (p : List Packet)
    (ps : List (List Packet)) :
    heavyCount t (scheduleTransmitted (p :: ps)) =
      optHeavy t (transmit p).1 + heavyCount t (scheduleTransmitted ps) := by
  cases p with
  | nil => simp [optHeavy_none]
  | cons q qs =>
      by_cases hq : t ≤ q.val
      · simp [optHeavy_some_pos hq, heavyCount_cons_pos hq]
      · simp [optHeavy_some_neg hq, heavyCount_cons_neg hq]

private theorem greedy_transmit_invariant (t : ℝ≥0) (ao ag : ℕ) (bo bg : List Packet)
    (hI1 : ao ≤ 2 * ag + heavyCount t bg)
    (hI2 : ao + heavyCount t bo ≤ 2 * ag + heavyCount t bg + heavyPrefix t bg) :
    ao + optHeavy t (transmit bo).1 ≤
      2 * (ag + optHeavy t (transmit bg).1) + heavyCount t (transmit bg).2 ∧
    (ao + optHeavy t (transmit bo).1) + heavyCount t (transmit bo).2 ≤
      2 * (ag + optHeavy t (transmit bg).1) + heavyCount t (transmit bg).2 +
        heavyPrefix t (transmit bg).2 := by
  have hO_eq := optHeavy_add_heavyCount_transmit t bo
  have hO_le := optHeavy_le_one t (transmit bo).1
  cases bg with
  | nil =>
      rw [heavyCount_nil] at hI1 hI2
      rw [heavyPrefix_nil] at hI2
      simp only [transmit_nil, optHeavy_none, heavyCount_nil, heavyPrefix_nil]
      omega
  | cons g gs =>
      by_cases hg : t ≤ g.val
      · rw [heavyCount_cons_pos hg] at hI1 hI2
        rw [heavyPrefix_cons_pos hg] at hI2
        simp only [transmit_cons, optHeavy_some_pos hg]
        omega
      · rw [heavyCount_cons_neg hg] at hI1 hI2
        rw [heavyPrefix_cons_neg hg] at hI2
        simp only [transmit_cons, optHeavy_some_neg hg]
        omega

private theorem greedy_heavyCount_run (cap : ℕ) (t : ℝ≥0)
    (m : (greedyAlg cap).Mem) (σ : ArrivalSeq) (bo bg : List Packet) (posts : List (List Packet))
    (ao ag : ℕ) (hbo : bo.length ≤ cap) (hbg : bg.length ≤ cap)
    (hv : ValidSchedule cap bo σ posts)
    (hI1 : ao ≤ 2 * ag + heavyCount t bg)
    (hI2 : ao + heavyCount t bo ≤ 2 * ag + heavyCount t bg + heavyPrefix t bg) :
    ao + heavyCount t (scheduleTransmitted posts) ≤
      2 * (ag + heavyCount t (scheduleTransmitted ((greedyAlg cap).runFrom m bg σ))) +
        heavyCount t (scheduleBufAfter bg ((greedyAlg cap).runFrom m bg σ)) := by
  induction σ generalizing m bo bg posts ao ag with
  | nil =>
      cases posts with
      | nil =>
          simp only [OnlineAlg.runFrom_nil, scheduleTransmitted_nil, heavyCount_nil, add_zero,
            scheduleBufAfter_nil]
          exact hI1
      | cons _ _ => simp at hv
  | cons arr σs ih =>
      cases posts with
      | nil => simp at hv
      | cons post posts =>
          rw [validSchedule_cons_iff] at hv
          have harr_step : ArrivalStep cap bo arr post :=
            arrivalStep_iff_sublist.mpr ⟨hv.1, hv.2.1⟩
          have hpost_g_eq : ((greedyAlg cap).step m bg arr).2 =
              arr.foldl (greedyInsert cap) bg := greedyAlg_step_snd cap m bg arr
          have hinv_arr := greedy_arrival_invariant cap t ao ag hbo hbg harr_step hI1 hI2
          dsimp only at hinv_arr
          rw [← hpost_g_eq] at hinv_arr
          set postG := ((greedyAlg cap).step m bg arr).2
          have hpostG_len : postG.length ≤ cap := (greedyAlg cap).length_step m bg arr hbg
          have hinv_tx := greedy_transmit_invariant t ao ag post postG hinv_arr.1 hinv_arr.2
          have hrec := ih ((greedyAlg cap).step m bg arr).1 (transmit post).2 (transmit postG).2
            posts _ _ ((transmit_snd_length_le post).trans hv.2.1)
            ((transmit_snd_length_le postG).trans hpostG_len) hv.2.2 hinv_tx.1 hinv_tx.2
          have hrun_cons := (greedyAlg cap).runFrom_cons m bg arr σs
          dsimp only at hrun_cons
          rw [hrun_cons, scheduleBufAfter_cons, heavyCount_scheduleTransmitted_cons,
            heavyCount_scheduleTransmitted_cons]
          change ao + (optHeavy t (transmit post).1 + heavyCount t (scheduleTransmitted posts)) ≤
            2 * (ag + (optHeavy t (transmit postG).1 +
              heavyCount t (scheduleTransmitted ((greedyAlg cap).runFrom
                ((greedyAlg cap).step m bg arr).1 (transmit postG).2 σs)))) +
            heavyCount t (scheduleBufAfter (transmit postG).2 ((greedyAlg cap).runFrom
              ((greedyAlg cap).step m bg arr).1 (transmit postG).2 σs))
          omega

/-- **Strict `2`-competitiveness of `Greedy`** (Kesselman et al. 2004, `main.tex:380`):
on every flushed arrival sequence `σ`, `v(OPT(σ)) ≤ 2 * v(Greedy(σ))`. -/
theorem greedy_strictly_two_competitive (cap : ℕ) :
    IsStrictlyCompetitive cap (greedyAlg cap) 2 := by
  rw [isStrictlyCompetitive_iff]
  intro σ hfl
  have hopt_v := optSchedule_valid cap [] σ
  have hg_v := (greedyAlg cap).run_valid σ
  have hg_nil : scheduleBufAfter [] ((greedyAlg cap).run σ) = [] := hg_v.flushed_bufAfter_nil hfl
  rw [optVal_eq_scheduleVal, scheduleVal_eq_bufVal_transmitted, scheduleVal_eq_bufVal_transmitted]
  have hlin : bufVal (scheduleTransmitted (optSchedule cap [] σ)) ≤
      2 * bufVal (scheduleTransmitted ((greedyAlg cap).run σ)) + 0 * bufVal [] := by
    apply bufVal_le_of_heavyCount_linear
    intro t
    have hcnt := greedy_heavyCount_run cap t (greedyAlg cap).initMem σ [] []
      (optSchedule cap [] σ) 0 0 (Nat.zero_le cap) (Nat.zero_le cap) hopt_v
      (by simp [heavyCount_nil]) (by simp [heavyCount_nil, heavyPrefix_nil])
    have hrun_eq : (greedyAlg cap).runFrom (greedyAlg cap).initMem [] σ =
        (greedyAlg cap).run σ := ((greedyAlg cap).run_eq_runFrom σ).symm
    rw [hrun_eq, hg_nil, heavyCount_nil, zero_add, zero_add, add_zero] at hcnt
    have hcast : (heavyCount t (scheduleTransmitted (optSchedule cap [] σ)) : ℝ) ≤
        ((2 * heavyCount t (scheduleTransmitted ((greedyAlg cap).run σ)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hcnt
    push_cast at hcast
    linarith
  simpa using hlin

/-! ### Strict `2β / (β - 1)`-Competitiveness of `PG(β)` -/

private noncomputable def eraseFirstTracked (P : Packet → Prop) :
    List (Packet × ℝ) → List (Packet × ℝ) × Option (Packet × ℝ)
  | [] => ([], none)
  | x :: xs => by
      classical
      exact
        if P x.1 then (xs, some x)
        else
          let r := eraseFirstTracked P xs
          (x :: r.1, r.2)

private theorem eraseFirstTracked_fst_map (P : Packet → Prop) (l : List (Packet × ℝ)) :
    (eraseFirstTracked P l).1.map Prod.fst = eraseFirstPred P (l.map Prod.fst) := by
  classical
  induction l with
  | nil => simp [eraseFirstTracked, eraseFirstPred_nil]
  | cons x xs ih =>
      by_cases hx : P x.1
      · simp [eraseFirstTracked, eraseFirstPred_cons_pos hx, hx]
      · simp [eraseFirstTracked, eraseFirstPred_cons_neg hx, hx, ih]

private theorem eraseFirstTracked_some_of_exists {P : Packet → Prop} {l : List (Packet × ℝ)}
    (h : ∃ q ∈ l.map Prod.fst, P q) :
    ∃ x, (eraseFirstTracked P l).2 = some x ∧ P x.1 ∧
      (∀ y ∈ (eraseFirstTracked P l).1, y ∈ l) ∧ x ∈ l ∧
      ((eraseFirstTracked P l).1.map Prod.snd).sum + x.2 = (l.map Prod.snd).sum := by
  classical
  induction l with
  | nil =>
      rcases h with ⟨_, hmem, _⟩
      cases hmem
  | cons a as ih =>
      by_cases ha : P a.1
      · refine ⟨a, by simp [eraseFirstTracked, ha], ha, ?_, List.mem_cons_self, ?_⟩
        · intro y hy
          simp only [eraseFirstTracked, ha, ite_true] at hy
          exact List.mem_cons_of_mem a hy
        · simp only [eraseFirstTracked, ha, ite_true, List.map_cons, List.sum_cons]
          ring
      · have hex : ∃ q ∈ as.map Prod.fst, P q := by
          rcases h with ⟨q, hq, hPq⟩
          rcases List.mem_cons.mp hq with rfl | hmem
          · exact absurd hPq ha
          · exact ⟨q, hmem, hPq⟩
        rcases ih hex with ⟨x, hsome, hPx, hsub, hx_mem, hsum⟩
        refine ⟨x, by simp [eraseFirstTracked, ha, hsome], hPx, ?_,
          List.mem_cons_of_mem a hx_mem, ?_⟩
        · intro y hy
          simp only [eraseFirstTracked, ha, ite_false, List.mem_cons] at hy
          rcases hy with rfl | hmem
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (hsub y hmem)
        · simp only [eraseFirstTracked, ha, ite_false, List.map_cons, List.sum_cons]
          linarith

/-- Tracked single-packet insertion for `PG(β)` attaching proactive-preemption debt to each
resident packet and returning any proactively preempted packet. -/
noncomputable def pgStepDebt (cap : ℕ) (β : ℝ)
    (l : List (Packet × ℝ)) (p : Packet) : List (Packet × ℝ) × List Packet := by
  classical
  let buf := l.map Prod.fst
  exact
    if cap = 0 then ([], [])
    else if ∃ q ∈ buf, (q.val : ℝ) ≤ (p.val : ℝ) / β ∧ q.val < p.val then
      let r := eraseFirstTracked (fun q ↦ (q.val : ℝ) ≤ (p.val : ℝ) / β ∧ q.val < p.val) l
      match r.2 with
      | none => (r.1 ++ [(p, 0)], [])
      | some (q, dq) => (r.1 ++ [(p, (q.val : ℝ) + dq)], [q])
    else if buf.length < cap then (l ++ [(p, 0)], [])
    else if minPacketVal buf < p.val then
      let r := eraseFirstTracked (fun q ↦ q.val = minPacketVal buf) l
      match r.2 with
      | none => (r.1 ++ [(p, 0)], [])
      | some (_, dq) => (r.1 ++ [(p, dq)], [])
    else (l, [])

private theorem pgStepDebt_spec (cap : ℕ) {β : ℝ} (hβ : 1 < β)
    (l : List (Packet × ℝ)) (hbuf : (l.map Prod.fst).length ≤ cap)
    (hdebt : ∀ x ∈ l, 0 ≤ x.2 ∧ x.2 ≤ (1 / (β - 1)) * (x.1.val : ℝ)) (p : Packet) :
    let res := pgStepDebt cap β l p
    res.1.map Prod.fst = pgInsert cap β (l.map Prod.fst) p ∧
    (∀ x ∈ res.1, 0 ≤ x.2 ∧ x.2 ≤ (1 / (β - 1)) * (x.1.val : ℝ)) ∧
    (res.1.map Prod.snd).sum = (l.map Prod.snd).sum + bufVal res.2 ∧
    ((res.2 = [] ∧ ¬ ∃ q ∈ l.map Prod.fst, (q.val : ℝ) ≤ (p.val : ℝ) / β ∧ q.val < p.val) ∨
      (cap = 0 ∧ res.2 = []) ∨
      ∃ (pre suf : List Packet) (q : Packet),
        l.map Prod.fst = pre ++ q :: suf ∧
        res.1.map Prod.fst = pre ++ suf ++ [p] ∧
        res.2 = [q] ∧ (q.val : ℝ) ≤ (p.val : ℝ) / β ∧ q.val < p.val) := by
  classical
  have hβ_pos : 0 < β := by linarith
  have hβ1_pos : 0 < β - 1 := by linarith
  unfold pgStepDebt
  dsimp only
  split_ifs with hcap hpro hlt hmin
  · subst hcap
    have hnil : l = [] := by
      have h0 : (l.map Prod.fst).length = 0 := Nat.eq_zero_of_le_zero hbuf
      simp only [List.length_map] at h0
      exact List.eq_nil_of_length_eq_zero h0
    subst hnil
    simp [pgInsert_zero]
  · rcases eraseFirstTracked_some_of_exists hpro with ⟨⟨q, dq⟩, hsome, hPq, hsub, hq_mem, hsum⟩
    rw [hsome]
    have hmap : (eraseFirstTracked (fun q ↦ (q.val : ℝ) ≤ (p.val : ℝ) / β ∧ q.val < p.val)
        l).1.map Prod.fst =
        eraseFirstPred (fun q ↦ (q.val : ℝ) ≤ (p.val : ℝ) / β ∧ q.val < p.val)
          (l.map Prod.fst) :=
      eraseFirstTracked_fst_map _ l
    have hpg : pgInsert cap β (l.map Prod.fst) p =
        eraseFirstPred (fun q ↦ (q.val : ℝ) ≤ (p.val : ℝ) / β ∧ q.val < p.val)
          (l.map Prod.fst) ++ [p] := pgInsert_of_proactive hcap hpro
    have hq_debt := hdebt (q, dq) hq_mem
    have hnew_debt_nn : 0 ≤ (q.val : ℝ) + dq := by linarith [q.val.coe_nonneg, hq_debt.1]
    have hnew_debt_le : (q.val : ℝ) + dq ≤ (1 / (β - 1)) * (p.val : ℝ) := by
      have h1 : (q.val : ℝ) + dq ≤ (β / (β - 1)) * (q.val : ℝ) := by
        have hcoeff : (1 : ℝ) + 1 / (β - 1) = β / (β - 1) := by
          field_simp
          ring
        nlinarith [hq_debt.2, hcoeff]
      have h2 : (β / (β - 1)) * (q.val : ℝ) ≤ (1 / (β - 1)) * (p.val : ℝ) := by
        have hqle : (q.val : ℝ) * β ≤ (p.val : ℝ) := (le_div_iff₀ hβ_pos).mp hPq.1
        have hdiv : (β / (β - 1)) * (q.val : ℝ) = ((q.val : ℝ) * β) / (β - 1) := by ring
        have hdiv2 : (1 / (β - 1)) * (p.val : ℝ) = (p.val : ℝ) / (β - 1) := by ring
        rw [hdiv, hdiv2]
        exact div_le_div_of_nonneg_right hqle (le_of_lt hβ1_pos)
      linarith
    refine ⟨by simp [hmap, hpg], ?_, ?_, Or.inr (Or.inr ?_)⟩
    · intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hdebt x (hsub x h1)
      · simp only [List.mem_singleton] at h2
        subst h2
        exact ⟨hnew_debt_nn, hnew_debt_le⟩
    · simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
        bufVal_cons, bufVal_nil, add_zero]
      linarith
    · rcases eraseFirstPred_split hpro with ⟨pre, suf, q', hbuf_eq, herase, hPq', hpre⟩
      have hqq : q = q' := by
        have hmatch : ∀ (P : Packet → Prop) (xs : List (Packet × ℝ)) (a : Packet × ℝ),
            (eraseFirstTracked P xs).2 = some a →
            ∀ pre' suf' q₀, xs.map Prod.fst = pre' ++ q₀ :: suf' →
              P q₀ → (∀ r ∈ pre', ¬ P r) → a.1 = q₀ := by
          intro P xs a hsm pre' suf' q₀ hmp hPq₀ hpre'
          induction xs generalizing pre' with
          | nil => simp [eraseFirstTracked] at hsm
          | cons u us ihu =>
              cases pre' with
              | nil =>
                  simp only [List.map_cons, List.nil_append, List.cons.injEq] at hmp
                  rcases hmp with ⟨rfl, _⟩
                  simp only [eraseFirstTracked, hPq₀, ite_true, Option.some.injEq] at hsm
                  rw [← hsm]
              | cons r rs =>
                  simp only [List.map_cons, List.cons_append, List.cons.injEq] at hmp
                  rcases hmp with ⟨rfl, htail⟩
                  have hnr : ¬ P u.1 := hpre' u.1 List.mem_cons_self
                  simp only [eraseFirstTracked, hnr, ite_false] at hsm
                  exact ihu hsm rs htail (fun z hz ↦ hpre' z (List.mem_cons_of_mem _ hz))
        exact hmatch _ l (q, dq) hsome pre suf q' hbuf_eq hPq' hpre
      subst hqq
      exact ⟨pre, suf, q, hbuf_eq, by simp [hmap, herase], rfl, hPq'.1, hPq'.2⟩
  · refine ⟨by simp [pgInsert_of_no_proactive_lt hpro hlt], ?_, ?_, Or.inl ⟨rfl, hpro⟩⟩
    · intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hdebt x h1
      · simp only [List.mem_singleton] at h2
        subst h2
        exact ⟨le_rfl, mul_nonneg (div_nonneg zero_le_one (le_of_lt hβ1_pos)) p.val.coe_nonneg⟩
    · simp
  · have hne : (l.map Prod.fst) ≠ [] := by
      intro hemp
      rw [hemp] at hlt
      simp at hlt
      omega
    rcases eraseFirstTracked_some_of_exists (exists_minPacketVal hne) with
      ⟨⟨q, dq⟩, hsome, hq_eq, hsub, hq_mem, hsum⟩
    rw [hsome]
    have hmap := eraseFirstTracked_fst_map (fun q ↦ q.val = minPacketVal (l.map Prod.fst)) l
    have hpg := pgInsert_of_no_proactive_full_lt hcap hpro hlt hmin
    have hq_debt := hdebt (q, dq) hq_mem
    have hqp : (q.val : ℝ) ≤ (p.val : ℝ) := by
      rw [hq_eq]
      exact le_of_lt hmin
    have hdq_le : dq ≤ (1 / (β - 1)) * (p.val : ℝ) :=
      hq_debt.2.trans (mul_le_mul_of_nonneg_left hqp (div_nonneg zero_le_one (le_of_lt hβ1_pos)))
    refine ⟨by simp [hmap, hpg], ?_, ?_, Or.inl ⟨rfl, hpro⟩⟩
    · intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hdebt x (hsub x h1)
      · simp only [List.mem_singleton] at h2
        subst h2
        exact ⟨hq_debt.1, hdq_le⟩
    · simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
        bufVal_nil, add_zero]
      linarith
  · exact ⟨(pgInsert_of_no_proactive_full_ge hcap hpro hlt (le_of_not_gt hmin)).symm,
      hdebt, by simp, Or.inl ⟨rfl, hpro⟩⟩

/-- Single-packet fold step for `pgRunDebt`. -/
private noncomputable def pgFoldStep (cap : ℕ) (β : ℝ)
    (acc : List (Packet × ℝ) × List Packet) (p : Packet) : List (Packet × ℝ) × List Packet :=
  let r := pgStepDebt cap β acc.1 p
  (r.1, acc.2 ++ r.2)

/-- Execute `pgAlg cap β` over `σ` while tracking resident debts and collecting all proactively
preempted packets. -/
noncomputable def pgRunDebt (cap : ℕ) (β : ℝ) :
    List (Packet × ℝ) → ArrivalSeq → List (Packet × ℝ) × List (Packet × ℝ) × List Packet
  | l, [] => (l, [], [])
  | l, arr :: σs =>
      let arrRes := arr.foldl (pgFoldStep cap β) (l, [])
      match arrRes.1 with
      | [] =>
          let tail := pgRunDebt cap β [] σs
          (tail.1, tail.2.1, arrRes.2 ++ tail.2.2)
      | x :: xs =>
          let tail := pgRunDebt cap β xs σs
          (tail.1, x :: tail.2.1, arrRes.2 ++ tail.2.2)

private theorem pgInsert_heavy_step (cap : ℕ) {β : ℝ} (hβ : 1 < β) (t : ℝ≥0)
    (l : List (Packet × ℝ)) (hbuf : (l.map Prod.fst).length ≤ cap)
    (hdebt : ∀ x ∈ l, 0 ≤ x.2 ∧ x.2 ≤ (1 / (β - 1)) * (x.1.val : ℝ)) (p : Packet) :
    let buf := l.map Prod.fst
    let res := pgStepDebt cap β l p
    let buf' := res.1.map Prod.fst
    let dropH := heavyCount t res.2
    (¬ t ≤ p.val →
      heavyCount t buf' = heavyCount t buf ∧
      heavyPrefix t buf ≤ heavyPrefix t buf' ∧
      dropH = 0) ∧
    (t ≤ p.val →
      (dropH = 1 →
        heavyCount t buf' = heavyCount t buf ∧
        heavyPrefix t buf ≤ heavyPrefix t buf' + 1) ∧
      (dropH = 0 →
        (heavyCount t buf < cap →
          heavyCount t buf' = heavyCount t buf + 1 ∧
          heavyPrefix t buf ≤ heavyPrefix t buf') ∧
        (heavyCount t buf = cap →
          heavyCount t buf' = cap ∧
          heavyPrefix t buf' = cap))) := by
  have hspec := pgStepDebt_spec cap hβ l hbuf hdebt p
  set buf := l.map Prod.fst
  set res := pgStepDebt cap β l p
  have hbuf' : res.1.map Prod.fst = pgInsert cap β buf p := hspec.1
  constructor
  · intro hp
    rcases hspec.2.2.2 with ⟨hnil, hno⟩ | ⟨hcap0, hnil⟩ |
        ⟨pre, suf, q, hbuf_eq, hres_map, hres2, _, hq_lt⟩
    · have hpg : res.1.map Prod.fst = greedyInsert cap buf p :=
        hbuf'.trans (pgInsert_eq_greedyInsert_of_no_proactive hno)
      have hgs := (greedyInsert_heavy_step cap t buf hbuf p).1 hp
      rw [hpg, hnil, heavyCount_nil]
      exact ⟨hgs.1, hgs.2, rfl⟩
    · subst hcap0
      have h0 : buf = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hbuf)
      rw [hbuf', pgInsert_zero, h0, hnil, heavyCount_nil, heavyPrefix_nil]
      exact ⟨rfl, le_rfl, rfl⟩
    · have hq_light : ¬ t ≤ q.val := fun hge ↦
        not_lt_of_ge hge (lt_of_lt_of_le hq_lt (le_of_lt (lt_of_not_ge hp)))
      refine ⟨?_, ?_, ?_⟩
      · rw [hres_map, hbuf_eq, heavyCount_append, heavyCount_append, heavyCount_cons_neg hp,
          heavyCount_nil, add_zero, heavyCount_append, heavyCount_cons_neg hq_light]
      · rw [hres_map, hbuf_eq]
        exact (heavyPrefix_erase_light pre suf hq_light).trans
          (heavyPrefix_append_ge t (pre ++ suf) [p])
      · rw [hres2, heavyCount_cons_neg hq_light, heavyCount_nil]
  · intro hp
    constructor
    · intro hdrop1
      rcases hspec.2.2.2 with ⟨hnil, _⟩ | ⟨_, hnil⟩ |
          ⟨pre, suf, q, hbuf_eq, hres_map, hres2, _, _⟩
      · rw [hnil, heavyCount_nil] at hdrop1
        omega
      · rw [hnil, heavyCount_nil] at hdrop1
        omega
      · have hq_heavy : t ≤ q.val := by
          by_contra hlt_q
          rw [hres2, heavyCount_cons_neg hlt_q, heavyCount_nil] at hdrop1
          omega
        refine ⟨?_, ?_⟩
        · rw [hres_map, hbuf_eq, heavyCount_append, heavyCount_append, heavyCount_cons_pos hp,
            heavyCount_nil, heavyCount_append, heavyCount_cons_pos hq_heavy]
          omega
        · rw [hres_map, hbuf_eq]
          have h1 := heavyPrefix_erase_any t pre suf q
          have h2 := heavyPrefix_append_ge t (pre ++ suf) [p]
          omega
    · intro hdrop0
      rcases hspec.2.2.2 with ⟨_, hno⟩ | ⟨hcap0, _⟩ |
          ⟨pre, suf, q, hbuf_eq, hres_map, hres2, _, _⟩
      · have hpg : res.1.map Prod.fst = greedyInsert cap buf p :=
          hbuf'.trans (pgInsert_eq_greedyInsert_of_no_proactive hno)
        rw [hpg]
        exact (greedyInsert_heavy_step cap t buf hbuf p).2 hp
      · subst hcap0
        rw [hbuf', pgInsert_zero]
        exact ⟨fun h ↦ by omega, fun _ ↦ ⟨heavyCount_nil t, heavyPrefix_nil t⟩⟩
      · have hq_light : ¬ t ≤ q.val := by
          intro hge
          rw [hres2, heavyCount_cons_pos hge, heavyCount_nil] at hdrop0
          omega
        constructor
        · intro _
          refine ⟨?_, ?_⟩
          · rw [hres_map, hbuf_eq, heavyCount_append, heavyCount_append, heavyCount_cons_pos hp,
              heavyCount_nil, heavyCount_append, heavyCount_cons_neg hq_light]
          · rw [hres_map, hbuf_eq]
            exact (heavyPrefix_erase_light pre suf hq_light).trans
              (heavyPrefix_append_ge t (pre ++ suf) [p])
        · intro heq_cap
          have hlt_len : heavyCount t buf < buf.length := by
            rw [hbuf_eq, heavyCount_append, heavyCount_cons_neg hq_light, List.length_append,
              List.length_cons]
            have h1 := heavyCount_le_length t pre
            have h2 := heavyCount_le_length t suf
            omega
          omega

private theorem pg_arrival_invariant (cap : ℕ) {β : ℝ} (hβ : 1 < β) (t : ℝ≥0)
    (ao ag pr : ℕ) {bo : List Packet} {l : List (Packet × ℝ)} {arr bo' : List Packet}
    (hbo : bo.length ≤ cap) (hbg : (l.map Prod.fst).length ≤ cap)
    (hdebt : ∀ x ∈ l, 0 ≤ x.2 ∧ x.2 ≤ (1 / (β - 1)) * (x.1.val : ℝ))
    (hstep : ArrivalStep cap bo arr bo')
    (hI1 : ao ≤ 2 * ag + heavyCount t (l.map Prod.fst) + 2 * pr)
    (hI2 : ao + heavyCount t bo ≤
      2 * ag + heavyCount t (l.map Prod.fst) + heavyPrefix t (l.map Prod.fst) + 2 * pr) :
    let arrRes := arr.foldl (pgFoldStep cap β) (l, [])
    (arrRes.1.map Prod.fst).length ≤ cap ∧
    (∀ x ∈ arrRes.1, 0 ≤ x.2 ∧ x.2 ≤ (1 / (β - 1)) * (x.1.val : ℝ)) ∧
    arrRes.1.map Prod.fst = arr.foldl (pgInsert cap β) (l.map Prod.fst) ∧
    (arrRes.1.map Prod.snd).sum = (l.map Prod.snd).sum + bufVal arrRes.2 ∧
    ao ≤ 2 * ag + heavyCount t (arrRes.1.map Prod.fst) + 2 * (pr + heavyCount t arrRes.2) ∧
    ao + heavyCount t bo' ≤
      2 * ag + heavyCount t (arrRes.1.map Prod.fst) + heavyPrefix t (arrRes.1.map Prod.fst) +
        2 * (pr + heavyCount t arrRes.2) := by
  have hfold_shift : ∀ (ps : List Packet) (l₀ : List (Packet × ℝ)) (d₀ : List Packet),
      ps.foldl (pgFoldStep cap β) (l₀, d₀) =
      let r := ps.foldl (pgFoldStep cap β) (l₀, [])
      (r.1, d₀ ++ r.2) := by
    intro ps
    induction ps with
    | nil => intro l₀ d₀; simp
    | cons p ps ihp =>
        intro l₀ d₀
        simp only [List.foldl_cons, pgFoldStep, List.nil_append]
        rw [ihp _ (d₀ ++ (pgStepDebt cap β l₀ p).2), ihp _ (pgStepDebt cap β l₀ p).2]
        simp [List.append_assoc]
  induction hstep generalizing l pr with
  | nil hsub _ =>
      simp only [List.foldl_nil, bufVal_nil, add_zero, heavyCount_nil]
      have hhc := heavyCount_sublist (t := t) hsub
      exact ⟨hbg, hdebt, trivial, trivial, hI1, by omega⟩
  | @drop B₁ B₁' B₂ p ps hsub _ ih =>
      simp only [List.foldl_cons, pgFoldStep, List.nil_append]
      rw [hfold_shift ps (pgStepDebt cap β l p).1 (pgStepDebt cap β l p).2]
      have hspec := pgStepDebt_spec cap hβ l hbg hdebt p
      have hB₁'_len : B₁'.length ≤ cap := hsub.length_le.trans hbo
      have hB₁'_hc : heavyCount t B₁' ≤ cap := (heavyCount_le_length t B₁').trans hB₁'_len
      have hlen1 : ((pgStepDebt cap β l p).1.map Prod.fst).length ≤ cap := by
        rw [hspec.1]
        exact pgInsert_length_le cap β hbg p
      have hhs := pgInsert_heavy_step cap hβ t l hbg hdebt p
      have hhc_drop := heavyCount_sublist (t := t) hsub
      have hdrop_le : heavyCount t (pgStepDebt cap β l p).2 ≤ 1 := by
        rcases hspec.2.2.2 with ⟨h0, _⟩ | ⟨_, h0⟩ | ⟨_, _, q, _, _, h2, _, _⟩
        · rw [h0, heavyCount_nil]; omega
        · rw [h0, heavyCount_nil]; omega
        · rw [h2]; exact heavyCount_le_length t [q]
      have hstep_inv :
          ao ≤ 2 * ag + heavyCount t ((pgStepDebt cap β l p).1.map Prod.fst) +
            2 * (pr + heavyCount t (pgStepDebt cap β l p).2) ∧
          ao + heavyCount t B₁' ≤
            2 * ag + heavyCount t ((pgStepDebt cap β l p).1.map Prod.fst) +
            heavyPrefix t ((pgStepDebt cap β l p).1.map Prod.fst) +
            2 * (pr + heavyCount t (pgStepDebt cap β l p).2) := by
        by_cases hp : t ≤ p.val
        · by_cases hd : heavyCount t (pgStepDebt cap β l p).2 = 1
          · rcases (hhs.2 hp).1 hd with ⟨h1, h2⟩
            omega
          · have hd0 : heavyCount t (pgStepDebt cap β l p).2 = 0 := by omega
            have hhc_le := (heavyCount_le_length t (l.map Prod.fst)).trans hbg
            by_cases hlt : heavyCount t (l.map Prod.fst) < cap
            · rcases ((hhs.2 hp).2 hd0).1 hlt with ⟨h1, h2⟩
              omega
            · have heq : heavyCount t (l.map Prod.fst) = cap := by omega
              rcases ((hhs.2 hp).2 hd0).2 heq with ⟨h1, h2⟩
              omega
        · rcases hhs.1 hp with ⟨h1, h2, h3⟩
          omega
      rcases ih (pr := pr + heavyCount t (pgStepDebt cap β l p).2)
        (l := (pgStepDebt cap β l p).1) hB₁'_len hlen1 hspec.2.1 hstep_inv.1 hstep_inv.2 with
        ⟨rlen, rdebt, rmap, rsum, rI1, rI2⟩
      refine ⟨rlen, rdebt, by rw [rmap, hspec.1], ?_, ?_, ?_⟩
      · simp only [bufVal_append]
        linarith [hspec.2.2.1]
      · simp only [heavyCount_append]
        omega
      · simp only [heavyCount_append]
        omega
  | @accept B₁ B₁' B₂ p ps hsub hlen _ ih =>
      simp only [List.foldl_cons, pgFoldStep, List.nil_append]
      rw [hfold_shift ps (pgStepDebt cap β l p).1 (pgStepDebt cap β l p).2]
      have hspec := pgStepDebt_spec cap hβ l hbg hdebt p
      have hlen1 : ((pgStepDebt cap β l p).1.map Prod.fst).length ≤ cap := by
        rw [hspec.1]
        exact pgInsert_length_le cap β hbg p
      have hhs := pgInsert_heavy_step cap hβ t l hbg hdebt p
      have hhc_drop := heavyCount_sublist (t := t) hsub
      have hdrop_le : heavyCount t (pgStepDebt cap β l p).2 ≤ 1 := by
        rcases hspec.2.2.2 with ⟨h0, _⟩ | ⟨_, h0⟩ | ⟨_, _, q, _, _, h2, _, _⟩
        · rw [h0, heavyCount_nil]; omega
        · rw [h0, heavyCount_nil]; omega
        · rw [h2]; exact heavyCount_le_length t [q]
      have hstep_inv :
          ao ≤ 2 * ag + heavyCount t ((pgStepDebt cap β l p).1.map Prod.fst) +
            2 * (pr + heavyCount t (pgStepDebt cap β l p).2) ∧
          ao + heavyCount t (B₁' ++ [p]) ≤
            2 * ag + heavyCount t ((pgStepDebt cap β l p).1.map Prod.fst) +
            heavyPrefix t ((pgStepDebt cap β l p).1.map Prod.fst) +
            2 * (pr + heavyCount t (pgStepDebt cap β l p).2) := by
        by_cases hp : t ≤ p.val
        · have hbo_new : heavyCount t (B₁' ++ [p]) = heavyCount t B₁' + 1 := by
            rw [heavyCount_append, heavyCount_cons_pos hp, heavyCount_nil]
          by_cases hd : heavyCount t (pgStepDebt cap β l p).2 = 1
          · rcases (hhs.2 hp).1 hd with ⟨h1, h2⟩
            omega
          · have hd0 : heavyCount t (pgStepDebt cap β l p).2 = 0 := by omega
            have hhc_le := (heavyCount_le_length t (l.map Prod.fst)).trans hbg
            by_cases hlt : heavyCount t (l.map Prod.fst) < cap
            · rcases ((hhs.2 hp).2 hd0).1 hlt with ⟨h1, h2⟩
              omega
            · have heq : heavyCount t (l.map Prod.fst) = cap := by omega
              rcases ((hhs.2 hp).2 hd0).2 heq with ⟨h1, h2⟩
              have hbo_cap : heavyCount t (B₁' ++ [p]) ≤ cap :=
                (heavyCount_le_length t _).trans hlen
              omega
        · rcases hhs.1 hp with ⟨h1, h2, h3⟩
          have hbo_new : heavyCount t (B₁' ++ [p]) = heavyCount t B₁' := by
            rw [heavyCount_append, heavyCount_cons_neg hp, heavyCount_nil, add_zero]
          omega
      rcases ih (pr := pr + heavyCount t (pgStepDebt cap β l p).2)
        (l := (pgStepDebt cap β l p).1) hlen hlen1 hspec.2.1 hstep_inv.1 hstep_inv.2 with
        ⟨rlen, rdebt, rmap, rsum, rI1, rI2⟩
      refine ⟨rlen, rdebt, by rw [rmap, hspec.1], ?_, ?_, ?_⟩
      · simp only [bufVal_append]
        linarith [hspec.2.2.1]
      · simp only [heavyCount_append]
        omega
      · simp only [heavyCount_append]
        omega

private theorem pg_runDebt_properties (cap : ℕ) {β : ℝ} (hβ : 1 < β)
    (m : (pgAlg cap β).Mem) (σ : ArrivalSeq) (l : List (Packet × ℝ))
    (hbuf : (l.map Prod.fst).length ≤ cap)
    (hdebt : ∀ x ∈ l, 0 ≤ x.2 ∧ x.2 ≤ (1 / (β - 1)) * (x.1.val : ℝ)) :
    (pgRunDebt cap β l σ).1.map Prod.fst =
      scheduleBufAfter (l.map Prod.fst) ((pgAlg cap β).runFrom m (l.map Prod.fst) σ) ∧
    (pgRunDebt cap β l σ).2.1.map Prod.fst =
      scheduleTransmitted ((pgAlg cap β).runFrom m (l.map Prod.fst) σ) ∧
    (∀ x ∈ (pgRunDebt cap β l σ).2.1, 0 ≤ x.2 ∧ x.2 ≤ (1 / (β - 1)) * (x.1.val : ℝ)) ∧
    ((pgRunDebt cap β l σ).1.map Prod.snd).sum +
      ((pgRunDebt cap β l σ).2.1.map Prod.snd).sum =
      (l.map Prod.snd).sum + bufVal (pgRunDebt cap β l σ).2.2 := by
  induction σ generalizing m l with
  | nil =>
      simp only [pgRunDebt, OnlineAlg.runFrom_nil, scheduleBufAfter_nil, scheduleTransmitted_nil,
        List.map_nil, List.sum_nil, bufVal_nil, add_zero]
      exact ⟨trivial, trivial, (fun _ h ↦ by cases h), trivial⟩
  | cons arr σs ih =>
      have harr_dummy : ArrivalStep cap [] arr [] :=
        arrivalStep_iff_sublist.mpr ⟨List.nil_sublist _, Nat.zero_le cap⟩
      have hinv := pg_arrival_invariant cap hβ 0 0 0 0 (by simp : ([] : List Packet).length ≤ cap)
        hbuf hdebt harr_dummy (by omega) (by simp [heavyCount_nil])
      set arrRes := arr.foldl (pgFoldStep cap β) (l, [])
      have hstep_snd : ((pgAlg cap β).step m (l.map Prod.fst) arr).2 = arrRes.1.map Prod.fst := by
        rw [pgAlg_step_snd]
        exact hinv.2.2.1.symm
      set m' := ((pgAlg cap β).step m (l.map Prod.fst) arr).1
      have hrun_cons : (pgAlg cap β).runFrom m (l.map Prod.fst) (arr :: σs) =
          (arrRes.1.map Prod.fst) ::
            (pgAlg cap β).runFrom m' (transmit (arrRes.1.map Prod.fst)).2 σs := by
        simpa [hstep_snd, m'] using (pgAlg cap β).runFrom_cons m (l.map Prod.fst) arr σs
      simp only [pgRunDebt]
      cases hcase : arrRes.1 with
      | nil =>
          have hmap_nil : arrRes.1.map Prod.fst = [] := by simp [hcase]
          have hsum_nil : (arrRes.1.map Prod.snd).sum = 0 := by simp [hcase]
          have hih := ih m' [] (by simp) (fun _ h ↦ by cases h)
          rw [hrun_cons, hmap_nil, scheduleBufAfter_cons, transmit_nil,
            scheduleTransmitted_cons_nil]
          refine ⟨hih.1, hih.2.1, hih.2.2.1, ?_⟩
          have hsum_eq := hinv.2.2.2.1
          rw [hsum_nil] at hsum_eq
          simp only [List.map_nil, List.sum_nil, zero_add] at hih
          simp only [bufVal_append]
          linarith [hih.2.2.2]
      | cons x xs =>
          have hlen_xs : (xs.map Prod.fst).length ≤ cap := by
            have h1 := hinv.1
            rw [hcase] at h1
            simp only [List.map_cons, List.length_cons] at h1
            omega
          have hdebt_xs : ∀ y ∈ xs, 0 ≤ y.2 ∧ y.2 ≤ (1 / (β - 1)) * (y.1.val : ℝ) :=
            fun y hy ↦ hinv.2.1 y (by rw [hcase]; exact List.mem_cons_of_mem x hy)
          have hdebt_x := hinv.2.1 x (by rw [hcase]; exact List.mem_cons_self)
          have hih := ih m' xs hlen_xs hdebt_xs
          have hmap_cons : arrRes.1.map Prod.fst = x.1 :: xs.map Prod.fst := by simp [hcase]
          rw [hrun_cons, hmap_cons, scheduleBufAfter_cons, transmit_cons,
            scheduleTransmitted_cons_cons]
          refine ⟨hih.1, by simp [hih.2.1], ?_, ?_⟩
          · intro y hy
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact hdebt_x
            · exact hih.2.2.1 y hy'
          · have hsum_eq := hinv.2.2.2.1
            rw [hcase, List.map_cons, List.sum_cons] at hsum_eq
            simp only [List.map_cons, List.sum_cons, bufVal_append]
            linarith [hih.2.2.2]

private theorem pg_heavyCount_run (cap : ℕ) {β : ℝ} (hβ : 1 < β) (t : ℝ≥0)
    (m : (pgAlg cap β).Mem) (σ : ArrivalSeq) (bo : List Packet) (l : List (Packet × ℝ))
    (posts : List (List Packet)) (ao ag pr : ℕ)
    (hbo : bo.length ≤ cap) (hbuf : (l.map Prod.fst).length ≤ cap)
    (hdebt : ∀ x ∈ l, 0 ≤ x.2 ∧ x.2 ≤ (1 / (β - 1)) * (x.1.val : ℝ))
    (hv : ValidSchedule cap bo σ posts)
    (hI1 : ao ≤ 2 * ag + heavyCount t (l.map Prod.fst) + 2 * pr)
    (hI2 : ao + heavyCount t bo ≤
      2 * ag + heavyCount t (l.map Prod.fst) + heavyPrefix t (l.map Prod.fst) + 2 * pr) :
    ao + heavyCount t (scheduleTransmitted posts) ≤
      2 * (ag + heavyCount t (scheduleTransmitted ((pgAlg cap β).runFrom m (l.map Prod.fst) σ))) +
        heavyCount t (scheduleBufAfter (l.map Prod.fst)
          ((pgAlg cap β).runFrom m (l.map Prod.fst) σ)) +
        2 * (pr + heavyCount t (pgRunDebt cap β l σ).2.2) := by
  induction σ generalizing m bo l posts ao ag pr with
  | nil =>
      cases posts with
      | nil =>
          simp only [pgRunDebt, OnlineAlg.runFrom_nil, scheduleTransmitted_nil, heavyCount_nil,
            add_zero, scheduleBufAfter_nil]
          exact hI1
      | cons _ _ => simp at hv
  | cons arr σs ih =>
      cases posts with
      | nil => simp at hv
      | cons post posts =>
          rw [validSchedule_cons_iff] at hv
          have harr_step : ArrivalStep cap bo arr post :=
            arrivalStep_iff_sublist.mpr ⟨hv.1, hv.2.1⟩
          have hinv := pg_arrival_invariant cap hβ t ao ag pr hbo hbuf hdebt harr_step hI1 hI2
          dsimp only at hinv
          set arrRes := arr.foldl (pgFoldStep cap β) (l, [])
          have hstep_snd : ((pgAlg cap β).step m (l.map Prod.fst) arr).2 =
              arrRes.1.map Prod.fst := by
            rw [pgAlg_step_snd]
            exact hinv.2.2.1.symm
          set m' := ((pgAlg cap β).step m (l.map Prod.fst) arr).1
          have hrun_cons : (pgAlg cap β).runFrom m (l.map Prod.fst) (arr :: σs) =
              (arrRes.1.map Prod.fst) ::
                (pgAlg cap β).runFrom m' (transmit (arrRes.1.map Prod.fst)).2 σs := by
            simpa [hstep_snd, m'] using (pgAlg cap β).runFrom_cons m (l.map Prod.fst) arr σs
          have htx := greedy_transmit_invariant t ao (ag + (pr + heavyCount t arrRes.2))
            post (arrRes.1.map Prod.fst) (by omega) (by omega)
          simp only [pgRunDebt]
          cases hcase : arrRes.1 with
          | nil =>
              have hmap_nil : arrRes.1.map Prod.fst = [] := by simp [hcase]
              rw [hmap_nil, transmit_nil, optHeavy_none] at htx
              simp only [heavyCount_nil, heavyPrefix_nil] at htx
              have hrec := ih m' (transmit post).2 [] posts
                (ao + optHeavy t (transmit post).1)
                ag (pr + heavyCount t arrRes.2)
                ((transmit_snd_length_le post).trans hv.2.1)
                (by simp) (fun _ h ↦ by cases h) hv.2.2
                (by simp only [List.map_nil, heavyCount_nil]; omega)
                (by simp only [List.map_nil, heavyCount_nil, heavyPrefix_nil]; omega)
              rw [hrun_cons, hmap_nil, scheduleBufAfter_cons, transmit_nil,
                scheduleTransmitted_cons_nil, heavyCount_scheduleTransmitted_cons t post posts,
                heavyCount_append]
              simp only [List.map_nil] at hrec
              dsimp only
              have harr2 : arrRes.2 = (arr.foldl (pgFoldStep cap β) (l, [])).2 := rfl
              rw [← harr2]
              omega
          | cons x xs =>
              have hmap_cons : arrRes.1.map Prod.fst = x.1 :: xs.map Prod.fst := by simp [hcase]
              have hlen_xs : (xs.map Prod.fst).length ≤ cap := by
                have h1 := hinv.1
                rw [hcase] at h1
                simp only [List.map_cons, List.length_cons] at h1
                omega
              have hdebt_xs : ∀ y ∈ xs, 0 ≤ y.2 ∧ y.2 ≤ (1 / (β - 1)) * (y.1.val : ℝ) :=
                fun y hy ↦ hinv.2.1 y (by rw [hcase]; exact List.mem_cons_of_mem x hy)
              rw [hmap_cons, transmit_cons] at htx
              dsimp only at htx
              have hrec := ih m' (transmit post).2 xs posts
                (ao + optHeavy t (transmit post).1)
                (ag + optHeavy t (some x.1))
                (pr + heavyCount t arrRes.2)
                ((transmit_snd_length_le post).trans hv.2.1)
                hlen_xs hdebt_xs hv.2.2 (by omega) (by omega)
              rw [hrun_cons, hmap_cons, scheduleBufAfter_cons, transmit_cons,
                heavyCount_scheduleTransmitted_cons t post posts,
                heavyCount_scheduleTransmitted_cons t (x.1 :: xs.map Prod.fst) _, transmit_cons,
                heavyCount_append]
              dsimp only
              have harr2 : arrRes.2 = (arr.foldl (pgFoldStep cap β) (l, [])).2 := rfl
              rw [← harr2]
              omega

private theorem sum_snd_le_coeff_bufVal {c : ℝ} {l : List (Packet × ℝ)}
    (h : ∀ x ∈ l, x.2 ≤ c * (x.1.val : ℝ)) :
    (l.map Prod.snd).sum ≤ c * bufVal (l.map Prod.fst) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      have hx : x.2 ≤ c * (x.1.val : ℝ) := h x List.mem_cons_self
      have hxs := ih (fun y hy ↦ h y (List.mem_cons_of_mem x hy))
      simp only [List.map_cons, List.sum_cons, bufVal_cons]
      linarith

/-- **Strict `2β / (β - 1)`-competitiveness of `PG(β)`** for every `β > 1` on all flushed
arrival sequences `σ`. -/
theorem pg_strictly_competitive (cap : ℕ) {β : ℝ} (hβ : 1 < β) :
    IsStrictlyCompetitive cap (pgAlg cap β) (2 * β / (β - 1)) := by
  rw [isStrictlyCompetitive_iff]
  intro σ hfl
  have hopt_v := optSchedule_valid cap [] σ
  have hpg_v := (pgAlg cap β).run_valid σ
  have hpg_nil : scheduleBufAfter [] ((pgAlg cap β).run σ) = [] := hpg_v.flushed_bufAfter_nil hfl
  set res := pgRunDebt cap β [] σ
  have hprop := pg_runDebt_properties cap hβ (pgAlg cap β).initMem σ []
    (by simp) (fun _ h ↦ by cases h)
  have hrun_eq : (pgAlg cap β).runFrom (pgAlg cap β).initMem [] σ =
      (pgAlg cap β).run σ := ((pgAlg cap β).run_eq_runFrom σ).symm
  simp only [List.map_nil] at hprop
  rw [hrun_eq] at hprop
  have hres1_nil : res.1 = [] := by
    have hmp : res.1.map Prod.fst = [] := hprop.1.trans hpg_nil
    exact List.map_eq_nil_iff.mp hmp
  have hdrop_le : bufVal res.2.2 ≤ (1 / (β - 1)) * scheduleVal ((pgAlg cap β).run σ) := by
    have hsum := hprop.2.2.2
    rw [hres1_nil, List.map_nil, List.sum_nil, zero_add, zero_add] at hsum
    have hdebt_sum := sum_snd_le_coeff_bufVal (fun x hx ↦ (hprop.2.2.1 x hx).2)
    rw [hprop.2.1, ← scheduleVal_eq_bufVal_transmitted] at hdebt_sum
    linarith
  have hlin : bufVal (scheduleTransmitted (optSchedule cap [] σ)) ≤
      2 * bufVal (scheduleTransmitted ((pgAlg cap β).run σ)) + 2 * bufVal res.2.2 := by
    apply bufVal_le_of_heavyCount_linear
    intro t
    have hcnt := pg_heavyCount_run cap hβ t (pgAlg cap β).initMem σ [] [] (optSchedule cap [] σ)
      0 0 0 (Nat.zero_le cap) (by simp) (fun _ h ↦ by cases h) hopt_v
      (by simp [heavyCount_nil]) (by simp [heavyCount_nil, heavyPrefix_nil])
    simp only [List.map_nil] at hcnt
    rw [hrun_eq, hpg_nil, heavyCount_nil, zero_add, zero_add, zero_add, add_zero] at hcnt
    have hcast : (heavyCount t (scheduleTransmitted (optSchedule cap [] σ)) : ℝ) ≤
        ((2 * heavyCount t (scheduleTransmitted ((pgAlg cap β).run σ)) +
          2 * heavyCount t res.2.2 : ℕ) : ℝ) := Nat.cast_le.mpr hcnt
    push_cast at hcast
    linarith
  rw [optVal_eq_scheduleVal]
  rw [← scheduleVal_eq_bufVal_transmitted, ← scheduleVal_eq_bufVal_transmitted] at hlin
  have hβ1 : β - 1 ≠ 0 := by linarith
  have hcoeff : (2 : ℝ) + 2 * (1 / (β - 1)) = 2 * β / (β - 1) := by
    field_simp
    ring
  calc scheduleVal (optSchedule cap [] σ)
      ≤ 2 * scheduleVal ((pgAlg cap β).run σ) + 2 * bufVal res.2.2 := hlin
    _ ≤ 2 * scheduleVal ((pgAlg cap β).run σ) +
        2 * (1 / (β - 1) * scheduleVal ((pgAlg cap β).run σ)) := by linarith
    _ = (2 + 2 * (1 / (β - 1))) * scheduleVal ((pgAlg cap β).run σ) := by ring
    _ = 2 * β / (β - 1) * scheduleVal ((pgAlg cap β).run σ) := by rw [hcoeff]

/-- Instantiating `pg_strictly_competitive` at `β = pgBeta = 2 + √3` yields strict
`(1 + √3)`-competitiveness of `PG(2 + √3)` unconditionally under standard Lean axioms. -/
theorem pg_sqrt3_param_strictly_competitive (cap : ℕ) :
    IsStrictlyCompetitive cap (pgAlg cap pgBeta) (1 + Real.sqrt 3) := by
  have hβ : 1 < pgBeta := by linarith [pgBeta_bounds.1]
  have h := pg_strictly_competitive cap hβ
  have hval : 2 * pgBeta / (pgBeta - 1) = 1 + Real.sqrt 3 := by
    rw [pgBeta_eq]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hne : (2 + Real.sqrt 3 - 1 : ℝ) ≠ 0 := by linarith [Real.sqrt_nonneg 3]
    rw [div_eq_iff hne]
    nlinarith
  rwa [hval] at h

end Papers.arxiv_2604_26349

end
