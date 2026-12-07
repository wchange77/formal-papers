module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Solon P. Pissis, "Text Indexing and Pattern
   Matching with Ephemeral Edits", arXiv:2508.05124, https://arxiv.org/abs/2508.05124. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.KMP.Basic
public import CslibFrontier.Algorithms.Lean.ZFunction.Basic
public import Papers.arxiv_2508_05124.Defs
import CslibFrontier.Foundations.Data.List.CommonPrefix
import Mathlib.Data.Nat.GCD.Basic

/-!
# String Periodicity, Step-Counted Z-Algorithm, and Period-Break Tables

Combinatorial periodicity and linear-time preprocessing foundations for `O(1)`-time prefix-suffix
queries (Theorem 4 / `the:PSQ`, Section 2 of `arXiv:2508.05124`).

## Main definitions

* `zArrayCost`: step-counted Z-algorithm agreeing with `Cslib.Algorithms.Lean.ZFunction.zArray`.
* `buildPeriodBreak`: linear-time backward period-break table.
* `findHalfPeriodLoop`: linear-time scan locating the minimal half-pattern occurrence period.

## Main results

* `fine_wilf`: Fine–Wilf Periodicity Lemma on `Cslib.Algorithms.Lean.KMP.IsPeriod`.
* `occurrences_le_two_mul_isArithProg`: occurrences of a nonempty `P` in any string `W` of
  length `≤ 2 * P.length` form a single arithmetic progression.
* `zArrayCost_val`, `zArrayCost_cost_le`: exact Z-function computation in `≤ 7 * n + 2` steps.
* `buildPeriodBreak_spec`: exact period-break table in `≤ 4 * m + 2` steps.
* `isOccurrence_prefixSuffix_iff_z`, `half_occ_structure`: exact Z-array and half-pattern
  periodicity characterizations for prefix-suffix queries.
-/

public section

namespace Papers.arxiv_2508_05124

open Cslib.Algorithms.Lean.KMP
open Cslib.Algorithms.Lean.ZFunction

universe u

/-! ## Fine–Wilf Periodicity Lemma & Short-Text Arithmetic Progression -/

/-- A multiple of a period is a period. -/
theorem isPeriod_mul {α : Type u} {w : List α} {p : ℕ} (hp : IsPeriod w p) (k : ℕ) :
    IsPeriod w (k * p) := by
  induction k with
  | zero => intro i hi; simp
  | succ k ih =>
    intro i hi
    have h1 : i + k * p < w.length := by
      rw [Nat.succ_mul] at hi; omega
    have h2 : (i + k * p) + p < w.length := by
      rw [Nat.succ_mul] at hi; omega
    calc w[i]'(by omega) = w[i + k * p]'h1 := ih i h1
      _ = w[(i + k * p) + p]'h2 := hp (i + k * p) h2
      _ = w[i + (k + 1) * p]'hi := by congr 1; rw [Nat.succ_mul]; omega

/-- Dropping a prefix preserves periodicity. -/
theorem isPeriod_drop {α : Type u} {w : List α} {p : ℕ} (hp : IsPeriod w p) (k : ℕ) :
    IsPeriod (w.drop k) p := by
  intro i hi
  rw [List.length_drop] at hi
  simp only [List.getElem_drop]
  have h1 : (k + i) + p < w.length := by omega
  simpa only [Nat.add_assoc] using hp (k + i) h1

/-- Taking a prefix preserves periodicity. -/
theorem isPeriod_take {α : Type u} {w : List α} {p : ℕ} (hp : IsPeriod w p) (k : ℕ) :
    IsPeriod (w.take k) p := by
  intro i hi
  rw [List.length_take] at hi
  simp only [List.getElem_take]
  exact hp i (by omega)

/-- Helper for `fine_wilf` when `p ≤ q`, proved by strong induction on `p + q`. -/
private theorem fine_wilf_le {α : Type u} :
    ∀ {n : ℕ} {w : List α} {p q : ℕ},
      p + q = n → 0 < p → p ≤ q → IsPeriod w p → IsPeriod w q →
      p + q - Nat.gcd p q ≤ w.length → IsPeriod w (Nat.gcd p q) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w p q hsum hp hpq_le hperP hperQ hlen
    rcases eq_or_lt_of_le hpq_le with rfl | hpq
    · simpa [Nat.gcd_self] using hperP
    · set g := Nat.gcd p q
      set q' := q - p
      have hq' : 0 < q' := by omega
      have hgcd_eq : Nat.gcd p q' = g := by
        have h1 : q = p + q' := by omega
        have h2 : Nat.gcd p (p + q') = Nat.gcd p q' := by
          rw [Nat.add_comm, Nat.gcd_add_self_right]
        rw [← h2, ← h1]
      have hper_drop_p : IsPeriod (w.drop p) p := isPeriod_drop hperP p
      have hper_drop_q' : IsPeriod (w.drop p) q' := by
        intro i hi
        rw [List.length_drop] at hi
        simp only [List.getElem_drop]
        have hiq : i + q < w.length := by omega
        have hip : i + p < w.length := by omega
        have h1 := hperP i hip
        have h2 := hperQ i hiq
        have heq : p + (i + q') = i + q := by omega
        have heq2 : p + i = i + p := by omega
        calc w[p + i]'(by omega) = w[i + p]'hip := by congr 1
          _ = w[i]'(by omega) := h1.symm
          _ = w[i + q]'hiq := h2
          _ = w[p + (i + q')]'(by omega) := by congr 1; exact heq.symm
      have hlen_drop : p + q' - Nat.gcd p q' ≤ (w.drop p).length := by
        rw [List.length_drop, hgcd_eq]
        have hgle : g ≤ p := Nat.gcd_le_left q hp
        omega
      have hper_drop_g : IsPeriod (w.drop p) g := by
        rw [← hgcd_eq]
        rcases le_total p q' with hle | hle
        · exact ih (p + q') (by omega) rfl hp hle hper_drop_p hper_drop_q' hlen_drop
        · rw [Nat.gcd_comm]
          exact ih (q' + p) (by omega) rfl hq' hle hper_drop_q' hper_drop_p
            (by rw [Nat.gcd_comm, Nat.add_comm q' p]; exact hlen_drop)
      have hgdvd_p : g ∣ p := Nat.gcd_dvd_left p q
      have hgdvd_q : g ∣ q := Nat.gcd_dvd_right p q
      have hgle_p : g ≤ p := Nat.gcd_le_left q hp
      have hq_ge : p + g ≤ q := by
        obtain ⟨a, ha⟩ := hgdvd_p
        obtain ⟨b, hb⟩ := hgdvd_q
        have hab : a < b := Nat.lt_of_mul_lt_mul_left (by omega : g * a < g * b)
        have hgb : g * (a + 1) ≤ g * b := Nat.mul_le_mul_left g hab
        rw [Nat.mul_add, Nat.mul_one, ← ha, ← hb] at hgb
        exact hgb
      have h2p_le : 2 * p ≤ w.length := by omega
      intro i hi
      by_cases hip : p ≤ i
      · have hi' : (i - p) + g < (w.drop p).length := by rw [List.length_drop]; omega
        have h := hper_drop_g (i - p) hi'
        simp only [List.getElem_drop] at h
        have e1 : p + (i - p) = i := by omega
        have e2 : p + (i - p + g) = i + g := by omega
        simpa only [e1, e2] using h
      · have hi_lt : i < p := Nat.lt_of_not_le hip
        have hip_lt : i + p < w.length := by omega
        have h1 : w[i]'(by omega) = w[i + p]'hip_lt := hperP i hip_lt
        by_cases higp : i + g < p
        · have higp_lt : (i + g) + p < w.length := by omega
          have h2 : w[i + g]'hi = w[(i + g) + p]'higp_lt := hperP (i + g) higp_lt
          have hi' : i + g < (w.drop p).length := by rw [List.length_drop]; omega
          have h3 := hper_drop_g i hi'
          simp only [List.getElem_drop] at h3
          have e1 : p + i = i + p := by omega
          have e2 : p + (i + g) = (i + g) + p := by omega
          rw [h1, h2]
          simpa only [e1, e2] using h3
        · have hge : p ≤ i + g := Nat.le_of_not_lt higp
          obtain ⟨k, hk⟩ := hgdvd_p
          have hkpos : 1 ≤ k := by
            rcases k with _ | k
            · simp at hk; omega
            · omega
          have hpmg : (k - 1) * g = p - g := by
            have hk1 : (k - 1) * g + g = k * g := by
              have hadd := Nat.add_mul (k - 1) 1 g
              rw [Nat.sub_add_cancel hkpos, Nat.one_mul] at hadd
              exact hadd.symm
            have hkg : k * g = p := by rw [Nat.mul_comm]; exact hk.symm
            omega
          have hper_pmg : IsPeriod (w.drop p) (p - g) := by
            rw [← hpmg]
            exact isPeriod_mul hper_drop_g (k - 1)
          have hstep_lt : (i + g - p) + (p - g) < (w.drop p).length := by
            rw [List.length_drop]; omega
          have h3 := hper_pmg (i + g - p) hstep_lt
          simp only [List.getElem_drop] at h3
          have e1 : p + (i + g - p) = i + g := by omega
          have e2 : p + (i + g - p + (p - g)) = i + p := by omega
          rw [h1]
          simpa only [e1, e2] using h3.symm

/-- **Fine–Wilf Periodicity Lemma**: if `p, q > 0` are periods of `w` and
`p + q - Nat.gcd p q ≤ w.length`, then `Nat.gcd p q` is a period of `w`. -/
theorem fine_wilf {α : Type u} {n : ℕ} {w : List α} {p q : ℕ}
    (_hsum : p + q = n) (hp : 0 < p) (hq : 0 < q) (hperP : IsPeriod w p) (hperQ : IsPeriod w q)
    (hlen : p + q - Nat.gcd p q ≤ w.length) : IsPeriod w (Nat.gcd p q) := by
  rcases le_total p q with hle | hle
  · exact fine_wilf_le rfl hp hle hperP hperQ hlen
  · rw [Nat.gcd_comm]
    exact fine_wilf_le rfl hq hle hperQ hperP (by rw [Nat.gcd_comm, Nat.add_comm q p]; exact hlen)

/-- Two overlapping occurrences `k₁ < k₂` of `P` in `W` imply `k₂ - k₁` is a period of `P`. -/
theorem isPeriod_of_overlapping_occurrences {α : Type u} {P W : List α} {k₁ k₂ : ℕ}
    (h1 : IsOccurrence P W k₁) (h2 : IsOccurrence P W k₂) (hlt : k₁ < k₂) :
    IsPeriod P (k₂ - k₁) := by
  rw [isOccurrence_iff_extract] at h1 h2
  intro i hi
  have hget1 : P[i + (k₂ - k₁)]'hi = W[k₁ + (i + (k₂ - k₁))]'(by omega) := by
    have := congrArg (fun l => l[i + (k₂ - k₁)]?) h1.2
    simp only [List.getElem?_take_of_lt hi, List.getElem?_drop,
      List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (show k₁ + (i + (k₂ - k₁)) < W.length by omega)] at this
    exact (Option.some.inj this).symm
  have hget2 : P[i]'(by omega) = W[k₂ + i]'(by omega) := by
    have hiP : i < P.length := by omega
    have := congrArg (fun l => l[i]?) h2.2
    simp only [List.getElem?_take_of_lt hiP, List.getElem?_drop,
      List.getElem?_eq_getElem hiP,
      List.getElem?_eq_getElem (show k₂ + i < W.length by omega)] at this
    exact (Option.some.inj this).symm
  rw [hget2, hget1]
  congr 1
  omega

/-- If `P` has period `d`, occurs at `k₁` and `k₂` in `W` with `k₁ < k₂`, `k₂ - k₁ ≤ P.length`,
and `d ∣ (k₂ - k₁)`, then `P` also occurs at `k₁ + d`. -/
theorem isOccurrence_add_period {α : Type u} {P W : List α} {k₁ k₂ d : ℕ}
    (h1 : IsOccurrence P W k₁) (h2 : IsOccurrence P W k₂)
    (hper : IsPeriod P d) (hd : 0 < d) (hlt : k₁ < k₂) (hov : k₂ - k₁ ≤ P.length)
    (hdvd : d ∣ (k₂ - k₁)) :
    IsOccurrence P W (k₁ + d) := by
  rw [isOccurrence_iff_extract] at h1 h2 ⊢
  have hd_le : d ≤ k₂ - k₁ := Nat.le_of_dvd (by omega) hdvd
  refine ⟨by omega, ?_⟩
  apply List.ext_getElem
  · rw [List.length_take, List.length_drop]; omega
  · intro i hi1 hi2
    rw [List.getElem_take, List.getElem_drop]
    by_cases hleft : i + d < P.length
    · have hW1 : W[k₁ + (i + d)]'(by omega) = P[i + d]'hleft := by
        have := congrArg (fun l => l[i + d]?) h1.2
        simp only [List.getElem?_take_of_lt hleft, List.getElem?_drop,
          List.getElem?_eq_getElem hleft,
          List.getElem?_eq_getElem (show k₁ + (i + d) < W.length by omega)] at this
        exact Option.some.inj this
      have hP := hper i hleft
      have heq : k₁ + d + i = k₁ + (i + d) := by omega
      calc W[k₁ + d + i]'(by omega) = W[k₁ + (i + d)]'(by omega) := by congr 1
        _ = P[i + d]'hleft := hW1
        _ = P[i]'hi2 := hP.symm
    · have hge : P.length ≤ i + d := Nat.le_of_not_lt hleft
      have hj_lt : (k₁ + d + i) - k₂ < P.length := by omega
      have hW2 : W[k₂ + ((k₁ + d + i) - k₂)]'(by omega) = P[(k₁ + d + i) - k₂]'hj_lt := by
        have := congrArg (fun l => l[(k₁ + d + i) - k₂]?) h2.2
        simp only [List.getElem?_take_of_lt hj_lt, List.getElem?_drop,
          List.getElem?_eq_getElem hj_lt,
          List.getElem?_eq_getElem (show k₂ + ((k₁ + d + i) - k₂) < W.length by omega)] at this
        exact Option.some.inj this
      obtain ⟨q, hq⟩ := hdvd
      have hqpos : 1 ≤ q := by
        rcases q with _ | q
        · simp at hq; omega
        · omega
      have hper_mul : IsPeriod P ((q - 1) * d) := isPeriod_mul hper (q - 1)
      have hdiff : ((k₁ + d + i) - k₂) + (q - 1) * d = i := by
        have hqd : (q - 1) * d + d = q * d := by
          have hadd := Nat.add_mul (q - 1) 1 d
          rw [Nat.sub_add_cancel hqpos, Nat.one_mul] at hadd
          exact hadd.symm
        have hq' : k₂ - k₁ = q * d := by rw [Nat.mul_comm]; exact hq
        omega
      have hP := hper_mul ((k₁ + d + i) - k₂) (by omega)
      have heq : k₂ + ((k₁ + d + i) - k₂) = k₁ + d + i := by omega
      calc W[k₁ + d + i]'(by omega) = W[k₂ + ((k₁ + d + i) - k₂)]'(by omega) := by
            congr 1; exact heq.symm
        _ = P[(k₁ + d + i) - k₂]'hj_lt := hW2
        _ = P[((k₁ + d + i) - k₂) + (q - 1) * d]'(by omega) := hP
        _ = P[i]'hi2 := by congr 1

/-- Helper: if a sorted list `L` satisfies that every gap between consecutive elements equals `d`,
then `L` is an arithmetic progression with step `d`. -/
private theorem toList_eq_of_const_gap :
    ∀ (L : List ℕ) (d : ℕ),
      (∀ (i : ℕ) (hi : i + 1 < L.length), L[i + 1]'hi = L[i]'(by omega) + d) →
      L = (match L with
        | [] => []
        | a :: _ => (ArithProg.mk a d L.length).toList) := by
  intro L d hgap
  cases L with
  | nil => rfl
  | cons a rest =>
    apply List.ext_getElem
    · simp [ArithProg.length_toList]
    · intro i hi1 _
      simp only [ArithProg.toList_eq_map_range, List.getElem_map, List.getElem_range]
      have hmain : ∀ k (hk : k < (a :: rest).length), (a :: rest)[k]'hk = a + k * d := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have hstep := hgap k hk
          have hprev := ih (by omega)
          rw [hstep, hprev, Nat.succ_mul]
          omega
      exact hmain i hi1

/-- **Short-Text Arithmetic Progression Theorem**: for any nonempty pattern `P` and any string `W`
of length `W.length ≤ 2 * P.length`, the sorted list `occList P W` of all occurrences of `P` in
`W` is represented by a single compact `ArithProg` with `ap.count ≤ 1 ∨ 0 < ap.step`. -/
theorem occurrences_le_two_mul_isArithProg {α : Type u} [DecidableEq α]
    {P W : List α} (hP : 0 < P.length) (hW : W.length ≤ 2 * P.length) :
    ∃ ap : ArithProg, (ap.count ≤ 1 ∨ 0 < ap.step) ∧ occList P W = ap.toList := by
  set L := occList P W
  have hpw : L.Pairwise (· < ·) := pairwise_lt_occList P W
  have hmem : ∀ x, x ∈ L ↔ IsOccurrence P W x := mem_occList_iff P W
  have hlt_get : ∀ i j (hi : i < L.length) (hj : j < L.length), i < j → L[i]'hi < L[j]'hj :=
    fun i j hi hj hij => List.pairwise_iff_getElem.mp hpw i j hi hj hij
  have hle_get : ∀ i j (hi : i < L.length) (hj : j < L.length), i ≤ j → L[i]'hi ≤ L[j]'hj := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | h
    · exact le_rfl
    · exact Nat.le_of_lt (hlt_get i j hi hj h)
  have hocc_get : ∀ i (hi : i < L.length), IsOccurrence P W (L[i]'hi) :=
    fun i hi => (hmem _).mp (List.getElem_mem hi)
  have hbound_get : ∀ i (hi : i < L.length), L[i]'hi ≤ P.length := by
    intro i hi
    have h := (hocc_get i hi).1
    omega
  by_cases hlen2 : L.length ≤ 2
  · cases hL : L with
    | nil => exact ⟨ArithProg.empty, Or.inl (by simp), rfl⟩
    | cons a t =>
      cases t with
      | nil => exact ⟨ArithProg.singleton a, Or.inl (by simp), by simp⟩
      | cons b t' =>
        cases t' with
        | nil =>
          have hab : a < b := by
            rw [hL] at hpw
            exact (List.pairwise_cons.mp hpw).1 b (by simp)
          refine ⟨⟨a, b - a, 2⟩, Or.inr (Nat.sub_pos_of_lt hab), ?_⟩
          simp only [ArithProg.toList_eq_map_range, List.range_succ, List.range_zero,
            List.nil_append, List.map_cons, List.map_nil, List.cons_append, Nat.zero_mul,
            Nat.add_zero, Nat.one_mul]
          congr 2
          omega
        | cons c t'' =>
          simp [hL] at hlen2
  · have hlen3 : 3 ≤ L.length := by omega
    set p := minPeriod P
    have hp_pos : 0 < p := minPeriod_pos hP
    have hper_p : IsPeriod P p := isPeriod_minPeriod hP
    have hp_min : ∀ d, 0 < d → IsPeriod P d → p ≤ d :=
      fun d hd hperd => minPeriod_le_of_isPeriod hd hperd
    have hgap_ge_p : ∀ i (hi : i + 1 < L.length), p ≤ L[i + 1]'hi - L[i]'(by omega) := by
      intro i hi
      have hlt := hlt_get i (i + 1) (by omega) hi (by omega)
      exact hp_min _ (by omega)
        (isPeriod_of_overlapping_occurrences (hocc_get i (by omega)) (hocc_get (i + 1) hi) hlt)
    have hgap_eq_p : ∀ i (hi : i + 1 < L.length), L[i + 1]'hi = L[i]'(by omega) + p := by
      intro i hi
      have hlt_i := hlt_get i (i + 1) (by omega) hi (by omega)
      have hge_p := hgap_ge_p i hi
      have hdiff_lt_m : L[i + 1]'hi - L[i]'(by omega) < P.length := by
        by_cases hi0 : i = 0
        · subst hi0
          have h1 := hlt_get 1 (L.length - 1) (by omega) (by omega) (by omega)
          have h2 := hbound_get (L.length - 1) (by omega)
          change L[1]'(by omega) - L[0]'(by omega) < P.length
          omega
        · have h0 := hlt_get 0 i (by omega) (by omega) (by omega)
          have h2 := hbound_get (i + 1) hi
          omega
      have hper_d : IsPeriod P (L[i + 1]'hi - L[i]'(by omega)) :=
        isPeriod_of_overlapping_occurrences (hocc_get i (by omega)) (hocc_get (i + 1) hi) hlt_i
      have hd_plus_p_le : (L[i + 1]'hi - L[i]'(by omega)) + p ≤ P.length := by
        by_cases hi0 : i = 0
        · subst hi0
          have hnext := hgap_ge_p 1 (by omega)
          have hle_last := hle_get 2 (L.length - 1) (by omega) (by omega) (by omega)
          have h2 := hbound_get (L.length - 1) (by omega)
          change L[1]'(by omega) - L[0]'(by omega) + p ≤ P.length
          change p ≤ L[2]'(by omega) - L[1]'(by omega) at hnext
          omega
        · have hprev := hgap_ge_p 0 (by omega)
          have hle_i := hle_get 1 i (by omega) (by omega) (by omega)
          have h2 := hbound_get (i + 1) hi
          change p ≤ L[1]'(by omega) - L[0]'(by omega) at hprev
          omega
      have hgcd_per : IsPeriod P (Nat.gcd p (L[i + 1]'hi - L[i]'(by omega))) := by
        apply fine_wilf rfl hp_pos (by omega) hper_p hper_d
        have hpos : 0 < Nat.gcd p (L[i + 1]'hi - L[i]'(by omega)) :=
          Nat.gcd_pos_of_pos_left _ hp_pos
        omega
      have hp_le_gcd : p ≤ Nat.gcd p (L[i + 1]'hi - L[i]'(by omega)) :=
        hp_min _ (Nat.gcd_pos_of_pos_left _ hp_pos) hgcd_per
      have hp_dvd : p ∣ (L[i + 1]'hi - L[i]'(by omega)) := by
        have heq : Nat.gcd p (L[i + 1]'hi - L[i]'(by omega)) = p :=
          Nat.le_antisymm (Nat.gcd_le_left _ hp_pos) hp_le_gcd
        rw [← heq]
        exact Nat.gcd_dvd_right _ _
      have hocc_next : IsOccurrence P W (L[i]'(by omega) + p) :=
        isOccurrence_add_period (hocc_get i (by omega)) (hocc_get (i + 1) hi)
          hper_p hp_pos hlt_i (Nat.le_of_lt hdiff_lt_m) hp_dvd
      have hmem_next : L[i]'(by omega) + p ∈ L := (hmem _).mpr hocc_next
      obtain ⟨j, hj, hLj⟩ := List.mem_iff_getElem.mp hmem_next
      have hij : i < j := by
        by_contra hji
        have hjle : j ≤ i := Nat.le_of_not_lt hji
        rcases eq_or_lt_of_le hjle with rfl | hjlt
        · omega
        · have := hlt_get j i hj (by omega) hjlt
          omega
      have hj_ge : i + 1 ≤ j := hij
      rcases eq_or_lt_of_le hj_ge with hjeq | hjgt
      · subst hjeq; exact hLj
      · have := hlt_get (i + 1) j hi hj hjgt
        omega
    have hL_eq := toList_eq_of_const_gap L p hgap_eq_p
    cases hL : L with
    | nil => simp [hL] at hlen3
    | cons a rest =>
      refine ⟨⟨a, p, (a :: rest).length⟩, Or.inr hp_pos, ?_⟩
      simpa [hL] using hL_eq

/-! ## Step-Counted Z-Algorithm (`O(m)` Steps) -/

/-- Step-counted common-prefix extension matching `ZFunction.extend`. -/
private def extendCost {α : Type u} [DecidableEq α] (s : Array α) (j i h : ℕ) : CostM ℕ :=
  if hlt : j + h < s.size ∧ i + h < s.size then
    if s[j + h]'hlt.1 = s[i + h]'hlt.2 then
      (extendCost s j i (h + 1)).bind fun k => CostM.charge 2 k
    else
      CostM.charge 2 h
  else
    CostM.charge 1 h
termination_by s.size - (i + h)

private theorem extendCost_val {α : Type u} [DecidableEq α] (s : Array α) (j i h : ℕ) :
    (extendCost s j i h).val = h + List.lcpLen (s.toList.drop (j + h)) (s.toList.drop (i + h)) := by
  fun_induction extendCost s j i h with
  | case1 h hlt heq ih =>
    simp only [CostM.val_bind, CostM.val_charge]
    rw [ih, List.drop_eq_getElem_cons (i := j + h) (l := s.toList) (by simpa using hlt.1),
      List.drop_eq_getElem_cons (i := i + h) (l := s.toList) (by simpa using hlt.2),
      Array.getElem_toList, Array.getElem_toList, heq, List.lcpLen_cons_cons_self,
      show j + (h + 1) = j + h + 1 by omega, show i + (h + 1) = i + h + 1 by omega]
    omega
  | case2 h hlt hne =>
    simp only [CostM.val_charge]
    rw [List.drop_eq_getElem_cons (i := j + h) (l := s.toList) (by simpa using hlt.1),
      List.drop_eq_getElem_cons (i := i + h) (l := s.toList) (by simpa using hlt.2),
      Array.getElem_toList, Array.getElem_toList, List.lcpLen_cons_cons]
    simp only [hne, ↓reduceIte, Nat.add_zero]
  | case3 h hlt =>
    simp only [CostM.val_charge]
    have h1 := List.lcpLen_le_length_left (s.toList.drop (j + h)) (s.toList.drop (i + h))
    have h2 := List.lcpLen_le_length_right (s.toList.drop (j + h)) (s.toList.drop (i + h))
    simp only [List.length_drop, Array.length_toList] at h1 h2
    omega

private theorem extendCost_cost_le {α : Type u} [DecidableEq α] (s : Array α) (j i h : ℕ) :
    (extendCost s j i h).cost ≤ 2 * ((extendCost s j i h).val - h) + 2 := by
  fun_induction extendCost s j i h with
  | case1 h hlt heq ih =>
    simp only [CostM.cost_bind, CostM.cost_charge, CostM.val_bind, CostM.val_charge]
    have hge : h + 1 ≤ (extendCost s j i (h + 1)).val := by
      rw [extendCost_val]; omega
    omega
  | case2 h hlt hne => simp
  | case3 h hlt => simp

/-- Step-counted main loop of the Z-algorithm. -/
private def zLoopCost {α : Type u} [DecidableEq α]
    (s : Array α) (i l r : ℕ) (z : Array ℕ) : CostM (Array ℕ) :=
  if i < s.size then
    if z.getD (i - l) 0 < r - i then
      (zLoopCost s (i + 1) l r (z.push (z.getD (i - l) 0))).bind fun out => CostM.charge 3 out
    else
      (extendCost s 0 i (r - i)).bind fun k =>
        (zLoopCost s (i + 1) i (i + k) (z.push k)).bind fun out => CostM.charge 3 out
  else
    CostM.charge 1 z
termination_by s.size - i

/-- Step-counted Z-algorithm on arrays, computing `zFunction s.toList` in `O(|s|)` steps. -/
def zArrayCost {α : Type u} [DecidableEq α] (s : Array α) : CostM (Array ℕ) :=
  if s.size = 0 then CostM.charge 1 #[] else zLoopCost s 1 0 0 #[s.size]

private theorem zLoopCost_spec {α : Type u} [DecidableEq α] (s : Array α) :
    ∀ (i l r : ℕ) (z : Array ℕ),
      1 ≤ i →
      i ≤ s.size →
      l ≤ i →
      (l = 0 → r = 0) →
      r ≤ s.size →
      r ≤ l + List.lcpLen s.toList (s.toList.drop l) →
      z.size = i →
      (∀ (j : ℕ), j < i → z.getD j 0 = List.lcpLen s.toList (s.toList.drop j)) →
      (zLoopCost s i l r z).val.size = s.size ∧
      (∀ (j : ℕ), j < s.size →
        (zLoopCost s i l r z).val.getD j 0 = List.lcpLen s.toList (s.toList.drop j)) ∧
      (zLoopCost s i l r z).cost ≤ 5 * (s.size - i) + 2 * (s.size - max r i) + 1 := by
  intro i l r z
  fun_induction zLoopCost s i l r z with
  | case1 i l r z hilt hlt_box ih =>
    intro hi1 hi hli hl0 hr_le hr_box hzs hinv
    have hri : i < r := by omega
    have hlpos : 0 < l := by
      by_contra h0
      have := hl0 (by omega)
      omega
    have hil : i - l < i := by omega
    have hzget : z.getD (i - l) 0 = List.lcpLen s.toList (s.toList.drop (i - l)) :=
      hinv (i - l) hil
    have hlcp_eq : List.lcpLen s.toList (s.toList.drop i) = z.getD (i - l) 0 := by
      have hbox := min_lcpLen_zBox s.toList hli (by omega) hr_box
      rw [← hzget] at hbox
      omega
    have hinv' : ∀ (j : ℕ), j < i + 1 →
        (z.push (z.getD (i - l) 0)).getD j 0 = List.lcpLen s.toList (s.toList.drop j) := by
      intro j hj
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [Array.size_push]; omega),
        Option.getD_some]
      by_cases hji : j < i
      · rw [Array.getElem_push_lt (by omega)]
        have h1 := hinv j hji
        rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega),
          Option.getD_some] at h1
      · have hj_eq : j = z.size := by omega
        have hj_eq' : j = i := by omega
        subst hj_eq'; subst hzs
        rw [Array.getElem_push_eq, ← hlcp_eq]
    obtain ⟨hsz, hval, hcost⟩ := ih (by omega) (by omega) (by omega) hl0 hr_le hr_box
      (by rw [Array.size_push]; omega) hinv'
    simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
    exact ⟨hsz, hval, by omega⟩
  | case2 i l r z hilt hge_box ih =>
    intro hi1 hi hli hl0 hr_le hr_box hzs hinv
    set k := (extendCost s 0 i (r - i)).val
    have hk_val : k = (r - i) +
        List.lcpLen (s.toList.drop (r - i)) (s.toList.drop (i + (r - i))) := by
      simpa [k] using extendCost_val s 0 i (r - i)
    have hk_eq : k = List.lcpLen s.toList (s.toList.drop i) := by
      by_cases hir : i < r
      · have hlpos : 0 < l := by
          by_contra h0
          have := hl0 (by omega)
          omega
        have hil : i - l < i := by omega
        have hzget : z.getD (i - l) 0 = List.lcpLen s.toList (s.toList.drop (i - l)) :=
          hinv (i - l) hil
        have hbox := min_lcpLen_zBox s.toList hli (by omega) hr_box
        rw [← hzget] at hbox
        have hri_le : r - i ≤ List.lcpLen s.toList (s.toList.drop i) := by omega
        have hsplit := List.lcpLen_eq_add_lcpLen_drop hri_le
        rw [List.drop_drop] at hsplit
        omega
      · have hsub : r - i = 0 := by omega
        simp only [hsub, Nat.zero_add, Nat.add_zero, List.drop_zero] at hk_val
        exact hk_val
    have hik_le : i + k ≤ s.size := by
      have := List.lcpLen_le_length_right s.toList (s.toList.drop i)
      rw [List.length_drop, Array.length_toList] at this
      omega
    have hinv' : ∀ (j : ℕ), j < i + 1 →
        (z.push k).getD j 0 = List.lcpLen s.toList (s.toList.drop j) := by
      intro j hj
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [Array.size_push]; omega),
        Option.getD_some]
      by_cases hji : j < i
      · rw [Array.getElem_push_lt (by omega)]
        have h1 := hinv j hji
        rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega),
          Option.getD_some] at h1
      · have hj_eq' : j = i := by omega
        subst hj_eq'; subst hzs
        rw [Array.getElem_push_eq, hk_eq]
    obtain ⟨hsz, hval, hcost⟩ := ih k (by omega) (by omega) (by omega) (fun h0 => by omega)
      hik_le (by omega) (by rw [Array.size_push]; omega) hinv'
    have hext : (extendCost s 0 i (r - i)).cost ≤ 2 * (k - (r - i)) + 2 :=
      extendCost_cost_le s 0 i (r - i)
    simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
    change _ ∧ _ ∧ (extendCost s 0 i (r - i)).cost +
      ((zLoopCost s (i + 1) i (i + k) (z.push k)).cost + 3) ≤ _
    have hstep_cost : 2 * (k - (r - i)) + 2 +
        (5 * (s.size - (i + 1)) + 2 * (s.size - max (i + k) (i + 1)) + 1) + 3 ≤
        5 * (s.size - i) + 2 * (s.size - max r i) + 1 := by omega
    exact ⟨hsz, hval, by omega⟩
  | case3 i l r z hge =>
    intro _ hi _ _ _ _ hzs hinv
    have hi_eq : i = s.size := by omega
    subst hi_eq
    simp only [CostM.val_charge, CostM.cost_charge]
    exact ⟨hzs, hinv, by omega⟩

/-- `zArrayCost s` computes the exact Z-function of `s.toList`. -/
theorem zArrayCost_val {α : Type u} [DecidableEq α] (s : Array α) :
    (zArrayCost s).val.toList = zFunction s.toList := by
  unfold zArrayCost
  by_cases hs : s.size = 0
  · simp only [hs, ↓reduceIte, CostM.val_charge]
    have hnil : s.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hs)
    simp [hnil, zFunction]
  · simp only [hs, ↓reduceIte]
    have h0 : 0 < s.size := Nat.pos_of_ne_zero hs
    have hinv0 : ∀ (j : ℕ), j < 1 →
        (#[s.size]).getD j 0 = List.lcpLen s.toList (s.toList.drop j) := by
      intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simp [List.lcpLen_self]
    obtain ⟨hsz, hval, _⟩ := zLoopCost_spec s 1 0 0 #[s.size] le_rfl h0 (by omega) (fun _ => rfl)
      (by omega) (by omega) rfl hinv0
    apply List.ext_getElem
    · simp [hsz]
    · intro j hj1 hj2
      have hjs : j < s.size := by rw [← hsz]; simpa using hj1
      rw [Array.getElem_toList, getElem_zFunction]
      have hv := hval j hjs
      rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega),
        Option.getD_some] at hv

theorem zArrayCost_size {α : Type u} [DecidableEq α] (s : Array α) :
    (zArrayCost s).val.size = s.size := by
  have := congrArg List.length (zArrayCost_val s)
  simpa using this

theorem zArrayCost_getElem {α : Type u} [DecidableEq α] (s : Array α) (i : ℕ)
    (hi : i < (zArrayCost s).val.size) :
    (zArrayCost s).val[i]'hi = List.lcpLen s.toList (s.toList.drop i) := by
  have h := congrArg (fun l => l[i]?) (zArrayCost_val s)
  have hi2 : i < (zFunction s.toList).length := by
    rw [length_zFunction, Array.length_toList, ← zArrayCost_size s]; exact hi
  rw [Array.getElem?_toList, Array.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2,
    getElem_zFunction] at h
  exact Option.some.inj h

/-- `zArrayCost s` executes in linear time `≤ 7 * s.size + 2` steps. -/
theorem zArrayCost_cost_le {α : Type u} [DecidableEq α] (s : Array α) :
    (zArrayCost s).cost ≤ 7 * s.size + 2 := by
  unfold zArrayCost
  by_cases hs : s.size = 0
  · simp [hs]
  · simp only [hs, ↓reduceIte]
    have h0 : 0 < s.size := Nat.pos_of_ne_zero hs
    have hinv0 : ∀ (j : ℕ), j < 1 →
        (#[s.size]).getD j 0 = List.lcpLen s.toList (s.toList.drop j) := by
      intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simp [List.lcpLen_self]
    obtain ⟨_, _, hcost⟩ := zLoopCost_spec s 1 0 0 #[s.size] le_rfl h0 (by omega) (fun _ => rfl)
      (by omega) (by omega) rfl hinv0
    omega

/-! ## Backward Period-Break Table (`O(m)` Steps) -/

/-- Backward loop filling `B[j]` with the smallest `t` (`j + d ≤ t ≤ m`) such that `t = m` or
`P[t] ≠ P[t - d]`. -/
private def periodBreakLoop {α : Type u} [DecidableEq α]
    (P : Array α) (d : ℕ) : ℕ → Array ℕ → CostM (Array ℕ)
  | 0, B => CostM.charge 1 B
  | j + 1, B =>
    let v :=
      if h : j + d < P.size then
        if P[j + d]'h ≠ P[j]'(by omega) then j + d else B.getD (j + 1) P.size
      else
        P.size
    (periodBreakLoop P d j (B.setIfInBounds j v)).bind fun out => CostM.charge 3 out

/-- Build the `O(m)`-size backward period-break table `B` of length `P.size + 1` in `O(m)` steps. -/
def buildPeriodBreak {α : Type u} [DecidableEq α] (P : Array α) (d : ℕ) : CostM (Array ℕ) :=
  (CostM.replicate (P.size + 1) P.size).bind fun B =>
    periodBreakLoop P d P.size B

private def PeriodBreakEntry {α : Type u} (P : Array α) (d j b : ℕ) : Prop :=
  min (j + d) P.size ≤ b ∧ b ≤ P.size ∧
  (∀ (t : ℕ) (ht1 : j + d ≤ t) (ht2 : t < b) (htm : t < P.size),
    P[t]'htm = P[t - d]'(by omega)) ∧
  (∀ (hb : b < P.size), j + d ≤ b ∧ P[b]'hb ≠ P[b - d]'(by omega))

private def PeriodBreakInv {α : Type u} (P : Array α) (d k : ℕ) (B : Array ℕ) : Prop :=
  B.size = P.size + 1 ∧
  ∀ (j : ℕ), k ≤ j → j ≤ P.size → PeriodBreakEntry P d j (B.getD j P.size)

private theorem periodBreakLoop_spec {α : Type u} [DecidableEq α]
    (P : Array α) (d : ℕ) :
    ∀ (k : ℕ) (B : Array ℕ), k ≤ P.size → PeriodBreakInv P d k B →
      PeriodBreakInv P d 0 (periodBreakLoop P d k B).val ∧
      (periodBreakLoop P d k B).cost ≤ 3 * k + 1 := by
  intro k
  induction k with
  | zero =>
    intro B _ hinv
    simp only [periodBreakLoop, CostM.val_charge, CostM.cost_charge]
    exact ⟨hinv, by omega⟩
  | succ k ih =>
    intro B hk hinv
    obtain ⟨hBsz, hBprop⟩ := hinv
    set v :=
      if h : k + d < P.size then
        if P[k + d]'h ≠ P[k]'(by omega) then k + d else B.getD (k + 1) P.size
      else
        P.size
    set B' := B.setIfInBounds k v
    have hB'sz : B'.size = P.size + 1 := by simp [B', hBsz]
    have hinv' : PeriodBreakInv P d k B' := by
      refine ⟨hB'sz, fun j hj hjm => ?_⟩
      by_cases hjk : j = k
      · subst hjk
        have hget : B'.getD j P.size = v := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
          simp [B']
        rw [hget]
        unfold PeriodBreakEntry
        by_cases hjd : j + d < P.size
        · simp only [v, hjd, ↓reduceDIte]
          split_ifs with hne
          · refine ⟨by omega, by omega, fun t ht1 ht2 _ => by omega, fun _ => ⟨by omega, ?_⟩⟩
            simpa only [Nat.add_sub_cancel] using hne
          · push Not at hne
            obtain ⟨h1, h2, h3, h4⟩ := hBprop (j + 1) (by omega) (by omega)
            refine ⟨by omega, h2, fun t ht1 ht2 htm => ?_, fun hb => ?_⟩
            · by_cases ht0 : t = j + d
              · subst ht0
                simpa only [Nat.add_sub_cancel] using hne
              · exact h3 t (by omega) ht2 htm
            · obtain ⟨h4a, h4b⟩ := h4 hb
              exact ⟨by omega, h4b⟩
        · simp only [v, hjd, ↓reduceDIte]
          exact ⟨by omega, le_rfl, fun t ht1 ht2 _ => by omega, fun hb => by omega⟩
      · have hjgt : k + 1 ≤ j := by omega
        have hget : B'.getD j P.size = B.getD j P.size := by
          rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega),
            Option.getD_some, Option.getD_some]
          have hset : B' = B.set k v (by omega) := by
            simp [B', Array.setIfInBounds, show k < B.size by omega]
          simp only [hset, Array.getElem_set, show k ≠ j by omega, ↓reduceIte]
        rw [hget]
        exact hBprop j hjgt hjm
    obtain ⟨hres, hcost⟩ := ih B' (by omega) hinv'
    simp only [periodBreakLoop, CostM.val_bind, CostM.val_charge, CostM.cost_bind,
      CostM.cost_charge]
    change PeriodBreakInv P d 0 (periodBreakLoop P d k B').val ∧
      (periodBreakLoop P d k B').cost + 3 ≤ 3 * (k + 1) + 1
    exact ⟨hres, by omega⟩

theorem buildPeriodBreak_spec {α : Type u} [DecidableEq α] (P : Array α) (d : ℕ) :
    let res := buildPeriodBreak P d
    res.val.size = P.size + 1 ∧
    res.cost ≤ 4 * P.size + 3 ∧
    ∀ (j : ℕ), j ≤ P.size →
      let b := res.val.getD j P.size
      min (j + d) P.size ≤ b ∧ b ≤ P.size ∧
      (∀ (t : ℕ), j + d ≤ t → t < b → ∀ (htm : t < P.size),
        P[t]'htm = P[t - d]'(by omega)) ∧
      (∀ (hb : b < P.size), j + d ≤ b ∧ P[b]'hb ≠ P[b - d]'(by omega)) := by
  unfold buildPeriodBreak
  have hinit : PeriodBreakInv P d P.size (Array.replicate (P.size + 1) P.size) := by
    refine ⟨by simp, fun j hj hjm => ?_⟩
    have hjeq : j = P.size := by omega
    subst hjeq
    have hget : (Array.replicate (P.size + 1) P.size).getD P.size P.size = P.size := by
      simp [Array.getD_eq_getD_getElem?]
    rw [hget]
    exact ⟨by omega, le_rfl, fun t ht1 ht2 _ => by omega, fun hb => by omega⟩
  obtain ⟨⟨hsz, hprop⟩, hcost⟩ := periodBreakLoop_spec P d P.size _ le_rfl hinit
  simp only [CostM.val_bind, CostM.cost_bind, CostM.val_replicate, CostM.cost_replicate]
  exact ⟨hsz, by omega, fun j hjm => hprop j (Nat.zero_le j) hjm⟩

/-! ## Prefix-Suffix Occurrence Characterization via Z-Arrays -/

/-- Exact Z-function characterization of occurrences of `P` in `P.take a ++ P.drop (m - b)`. -/
theorem isOccurrence_prefixSuffix_iff_z {α : Type u} [DecidableEq α]
    {P : List α} {a b k : ℕ} (ha : a ≤ P.length) (hb : b ≤ P.length)
    (hab : P.length ≤ a + b) (hk : k ≤ a + b - P.length) :
    IsOccurrence P (P.take a ++ P.drop (P.length - b)) k ↔
      a ≤ k + List.lcpLen P (P.drop k) ∧
      b ≤ (a + b - P.length - k) +
        List.lcpLen P.reverse (P.reverse.drop (a + b - P.length - k)) := by
  set m := P.length
  set U := P.take a
  set V := P.drop (m - b)
  have hUlen : U.length = a := List.length_take_of_le ha
  have hVlen : V.length = b := by simp [V, m]; omega
  have hdrop : (U ++ V).drop k = U.drop k ++ V := List.drop_append_of_le_length (by omega)
  have htake_split : ((U ++ V).drop k).take m = U.drop k ++ V.take (m - (a - k)) := by
    rw [hdrop, List.take_append, List.take_of_length_le (by rw [List.length_drop, hUlen]; omega),
      List.length_drop, hUlen]
  have hmatch_iff : ((U ++ V).drop k).take m = P ↔
      U.drop k = P.take (a - k) ∧ V.take (m - (a - k)) = P.drop (a - k) := by
    rw [htake_split]
    constructor
    · intro h
      have h1 := congrArg (List.take (a - k)) h
      have h2 := congrArg (List.drop (a - k)) h
      rw [List.take_append_of_le_length (by rw [List.length_drop, hUlen]),
        List.take_of_length_le (by rw [List.length_drop, hUlen])] at h1
      rw [List.drop_append_of_le_length (by rw [List.length_drop, hUlen]),
        List.drop_of_length_le (by rw [List.length_drop, hUlen]), List.nil_append] at h2
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2, List.take_append_drop]
  have hleft_iff : U.drop k = P.take (a - k) ↔ a ≤ k + List.lcpLen P (P.drop k) := by
    have hle_iff := List.le_lcpLen_iff (u := P) (v := P.drop k) (k := a - k)
    have hdrop_take : U.drop k = (P.drop k).take (a - k) := by
      simp only [U, List.drop_take]
    rw [hdrop_take]
    constructor
    · intro h
      have : a - k ≤ List.lcpLen P (P.drop k) :=
        hle_iff.mpr ⟨by omega, by rw [List.length_drop]; omega, h.symm⟩
      omega
    · intro h
      exact (hle_iff.mp (by omega)).2.2.symm
  have hright_iff : V.take (m - (a - k)) = P.drop (a - k) ↔
      b ≤ (a + b - m - k) + List.lcpLen P.reverse (P.reverse.drop (a + b - m - k)) := by
    set y := m - (a - k)
    set s := a + b - m - k
    have hle_iff := List.le_lcpLen_iff (u := P.reverse) (v := P.reverse.drop s) (k := y)
    have hrev_eq : V.take y = P.drop (a - k) ↔ P.reverse.take y = (P.reverse.drop s).take y := by
      have h1 : (P.drop (a - k)).reverse = P.reverse.take y := by
        rw [List.reverse_drop]
      have h2 : (V.take y).reverse = (P.reverse.drop s).take y := by
        apply List.ext_getElem
        · simp [V, m]; omega
        · intro i hi1 hi2
          have hiy : i < y := by
            simp only [List.length_reverse, List.length_take, List.length_drop, V] at hi1
            omega
          rw [List.getElem_reverse, List.getElem_take, List.getElem_drop,
            List.getElem_take, List.getElem_drop, List.getElem_reverse]
          simp only [List.length_take, List.length_drop, V]
          congr 1; omega
      constructor
      · intro h
        rw [← h1, ← h2, h]
      · intro h
        have h' : (P.reverse.take y).reverse = ((P.reverse.drop s).take y).reverse :=
          congrArg List.reverse h
        rw [← h1, ← h2, List.reverse_reverse, List.reverse_reverse] at h'
        exact h'.symm
    rw [hrev_eq]
    constructor
    · intro h
      have : y ≤ List.lcpLen P.reverse (P.reverse.drop s) :=
        hle_iff.mpr ⟨by rw [List.length_reverse]; omega,
          by rw [List.length_drop, List.length_reverse]; omega, h⟩
      omega
    · intro h
      exact (hle_iff.mp (by omega)).2.2
  rw [isOccurrence_iff_extract, List.length_append, hUlen, hVlen, hmatch_iff, hleft_iff, hright_iff]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

/-! ## Half-Pattern Occurrence Period Structure -/

/-- Linear scan of `z[i..limit]` for the smallest `d ≥ i` with `z[d] ≥ h` (`0` if none). -/
def findHalfPeriodLoop (z : Array ℕ) (h limit i : ℕ) : CostM ℕ :=
  if i ≤ limit then
    if h ≤ z.getD i 0 then
      CostM.charge 2 i
    else
      (findHalfPeriodLoop z h limit (i + 1)).bind fun r => CostM.charge 2 r
  else
    CostM.charge 1 0
termination_by limit + 1 - i

theorem findHalfPeriodLoop_spec (z : Array ℕ) (h limit : ℕ) :
    ∀ (i : ℕ), i ≤ limit + 1 →
      let d := (findHalfPeriodLoop z h limit i).val
      (findHalfPeriodLoop z h limit i).cost ≤ 2 * (limit + 1 - i) + 1 ∧
      ((d = 0 ∧ ∀ j, i ≤ j → j ≤ limit → z.getD j 0 < h) ∨
       (i ≤ d ∧ d ≤ limit ∧ h ≤ z.getD d 0 ∧ ∀ j, i ≤ j → j < d → z.getD j 0 < h)) := by
  intro i
  fun_induction findHalfPeriodLoop z h limit i with
  | case1 i hle hmatch =>
    intro hi
    simp only [CostM.val_charge, CostM.cost_charge]
    exact ⟨by omega, Or.inr ⟨le_rfl, hle, hmatch, fun j h1 h2 => by omega⟩⟩
  | case2 i hle hnomatch ih =>
    intro hi
    obtain ⟨hcost, hres⟩ := ih (by omega)
    simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
    refine ⟨by omega, ?_⟩
    rcases hres with ⟨h0, hall⟩ | ⟨h1, h2, h3, h4⟩
    · refine Or.inl ⟨h0, fun j hj1 hj2 => ?_⟩
      by_cases hji : j = i
      · subst hji; omega
      · exact hall j (by omega) hj2
    · refine Or.inr ⟨by omega, h2, h3, fun j hj1 hj2 => ?_⟩
      by_cases hji : j = i
      · subst hji; omega
      · exact h4 j (by omega) hj2
  | case3 i hgt =>
    intro hi
    simp only [CostM.val_charge, CostM.cost_charge]
    exact ⟨by omega, Or.inl ⟨trivial, fun j hj1 hj2 => by omega⟩⟩

/-- Every occurrence `k` of `P.take h` in `P` (where `m ≤ 2 * h`) is a multiple of `dL`, and
for `0 < k` with `dL ∣ k` and `k + h ≤ runL`, `k + zFwd[k] = runL`. -/
theorem half_occ_structure {α : Type u} [DecidableEq α]
    {P : List α} (hP : 0 < P.length) :
    let m := P.length
    let h := (m + 1) / 2
    let z := (zArrayCost P.toArray).val
    let d := (findHalfPeriodLoop z h (m - h) 1).val
    let run := if d = 0 then m else d + z.getD d 0
    (∀ k, k ≤ m - h → h ≤ List.lcpLen P (P.drop k) →
      (d = 0 → k = 0) ∧
      (0 < d → d ∣ k ∧ k + h ≤ run)) ∧
    (0 < d →
      d ≤ m - h ∧ h ≤ List.lcpLen P (P.drop d) ∧
      run ≤ m ∧
      IsPeriod (P.take run) d ∧
      (∀ (hrun : run < m), P[run]'hrun ≠ P[run - d]'(by omega)) ∧
      (∀ k, 0 < k → d ∣ k → k + h ≤ run → k + List.lcpLen P (P.drop k) = run)) := by
  set m := P.length
  set h := (m + 1) / 2
  set z := (zArrayCost P.toArray).val
  set d := (findHalfPeriodLoop z h (m - h) 1).val
  set run := if d = 0 then m else d + z.getD d 0
  have hh_pos : 0 < h := by omega
  have hz_sz : z.size = m := by simpa [z, m] using zArrayCost_size P.toArray
  have hz_get : ∀ j, j < m → z.getD j 0 = List.lcpLen P (P.drop j) := by
    intro j hj
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
    simpa [z] using zArrayCost_getElem P.toArray j (by rw [zArrayCost_size]; simpa [m] using hj)
  have hocc_iff : ∀ k, IsOccurrence (P.take h) P k ↔ k ≤ m - h ∧ h ≤ List.lcpLen P (P.drop k) := by
    intro k
    rw [isOccurrence_iff_extract, List.length_take, Nat.min_eq_left (by omega)]
    rw [List.le_lcpLen_iff]
    constructor
    · rintro ⟨hk, htake⟩
      refine ⟨by omega, by omega, by rw [List.length_drop]; omega, htake.symm⟩
    · rintro ⟨hk, _, _, htake⟩
      exact ⟨by omega, htake.symm⟩
  obtain ⟨_, hfind⟩ := findHalfPeriodLoop_spec z h (m - h) 1 (by omega)
  have hap : ∃ ap : ArithProg, (ap.count ≤ 1 ∨ 0 < ap.step) ∧ occList (P.take h) P = ap.toList :=
    occurrences_le_two_mul_isArithProg (by rw [List.length_take]; omega)
      (by rw [List.length_take]; omega)
  obtain ⟨ap, hap_step, hap_eq⟩ := hap
  have h0_occ : IsOccurrence (P.take h) P 0 :=
    (hocc_iff 0).mpr ⟨by omega, by rw [List.drop_zero, List.lcpLen_self]; omega⟩
  have h0_mem : 0 ∈ ap.toList := by rw [← hap_eq, mem_occList_iff]; exact h0_occ
  have hap_pos : 0 < ap.count := by
    rw [ArithProg.mem_toList_iff] at h0_mem; obtain ⟨k, hk, _⟩ := h0_mem; omega
  have hap_start : ap.start = 0 := by
    rw [ArithProg.mem_toList_iff] at h0_mem; obtain ⟨k, _, h0⟩ := h0_mem; omega
  have hpart1 : ∀ k, k ≤ m - h → h ≤ List.lcpLen P (P.drop k) →
      (d = 0 → k = 0) ∧ (0 < d → d ∣ k ∧ k + h ≤ run) := by
    intro k hk hzk
    rcases hfind with ⟨hd0, hnone⟩ | ⟨hd1, hdm, hzd, hleast⟩
    · refine ⟨fun _ => ?_, fun hpos => by omega⟩
      by_contra hk0
      have hlt := hnone k (by omega) hk
      rw [hz_get k (by omega)] at hlt
      omega
    · refine ⟨fun hd0 => by omega, fun _ => ?_⟩
      have hzd' : h ≤ List.lcpLen P (P.drop d) := by rwa [hz_get d (by omega)] at hzd
      have hd_occ : IsOccurrence (P.take h) P d := (hocc_iff d).mpr ⟨hdm, hzd'⟩
      have hd_mem : d ∈ ap.toList := by rw [← hap_eq, mem_occList_iff]; exact hd_occ
      have hap_c2 : 2 ≤ ap.count := by
        rw [ArithProg.mem_toList_iff] at hd_mem
        obtain ⟨r, hr, hdr⟩ := hd_mem
        rw [hap_start, Nat.zero_add] at hdr
        have hrpos : 0 < r := by
          rcases r with _ | r
          · simp at hdr; omega
          · omega
        omega
      have hstep_pos : 0 < ap.step := hap_step.resolve_left (by omega)
      have hstep_mem : ap.step ∈ ap.toList := by
        rw [ArithProg.mem_toList_iff]
        exact ⟨1, by omega, by simp [hap_start]⟩
      have hstep_occ : IsOccurrence (P.take h) P ap.step := by
        rwa [← mem_occList_iff, hap_eq]
      obtain ⟨hs_le, hs_lcp⟩ := (hocc_iff ap.step).mp hstep_occ
      have hd_le_step : d ≤ ap.step := by
        by_contra hlt
        have h1 := hleast ap.step hstep_pos (by omega)
        rw [hz_get ap.step (by omega)] at h1
        omega
      have hstep_le_d : ap.step ≤ d := by
        rw [ArithProg.mem_toList_iff] at hd_mem
        obtain ⟨r, _, hdr⟩ := hd_mem
        rw [hap_start, Nat.zero_add] at hdr
        have hrpos : 1 ≤ r := by
          rcases r with _ | r
          · simp at hdr; omega
          · omega
        have : 1 * ap.step ≤ r * ap.step := Nat.mul_le_mul_right ap.step hrpos
        omega
      have hstep_eq_d : ap.step = d := Nat.le_antisymm hstep_le_d hd_le_step
      have hk_occ : IsOccurrence (P.take h) P k := (hocc_iff k).mpr ⟨hk, hzk⟩
      have hk_mem : k ∈ ap.toList := by
        rw [← hap_eq, mem_occList_iff]; exact hk_occ
      rw [ArithProg.mem_toList_iff] at hk_mem
      obtain ⟨rk, hrk, hkr⟩ := hk_mem
      rw [hap_start, Nat.zero_add, hstep_eq_d] at hkr
      refine ⟨⟨rk, by rw [Nat.mul_comm]; exact hkr⟩, ?_⟩
      have hrun_eq : run = d + List.lcpLen P (P.drop d) := by
        simp only [run, show d ≠ 0 by omega, ↓reduceIte, hz_get d (by omega)]
      rw [hrun_eq]
      by_cases hk0 : k = 0
      · subst hk0; omega
      · have hrk_pos : 1 ≤ rk := by
          rcases rk with _ | rk
          · simp at hkr; omega
          · omega
        have hper_h : IsPeriod (P.take h) d := by
          have := isPeriod_of_overlapping_occurrences h0_occ hd_occ (by omega)
          simpa using this
        have hper_kh : IsPeriod (P.take (k + h)) d := by
          intro i hi
          rw [List.length_take, Nat.min_eq_left (by omega)] at hi
          simp only [List.getElem_take]
          by_cases hilt : i < k
          · have hr_le : i / d < rk := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
            have hocc_j : IsOccurrence (P.take h) P ((i / d) * d) := by
              rw [← mem_occList_iff, hap_eq, ArithProg.mem_toList_iff]
              exact ⟨i / d, by omega, by simp [hap_start, hstep_eq_d]⟩
            have hocc_j1 : IsOccurrence (P.take h) P ((i / d + 1) * d) := by
              rw [← mem_occList_iff, hap_eq, ArithProg.mem_toList_iff]
              exact ⟨i / d + 1, by omega, by simp [hap_start, hstep_eq_d]⟩
            have hrem_lt_d : i % d < d := Nat.mod_lt i (by omega)
            have hrem : i % d < h := Nat.lt_of_lt_of_le hrem_lt_d (by omega)
            have hdmul : i / d * d + i % d = i := by
              rw [Nat.mul_comm]; exact Nat.div_add_mod i d
            have e2 : (i / d + 1) * d + i % d = i + d := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            have h1 : P[(i / d) * d + i % d]'(by omega) = P[i % d]'(by omega) := by
              rw [isOccurrence_iff_extract] at hocc_j
              have := congrArg (fun l => l[i % d]?) hocc_j.2
              rw [List.length_take, Nat.min_eq_left (by omega)] at this
              simp only [List.getElem?_take_of_lt hrem, List.getElem?_drop,
                List.getElem?_eq_getElem (show (i / d) * d + i % d < m by omega),
                List.getElem?_eq_getElem (show i % d < m by omega)] at this
              exact Option.some.inj this
            have h2 : P[(i / d + 1) * d + i % d]'(by omega) = P[i % d]'(by omega) := by
              rw [isOccurrence_iff_extract] at hocc_j1
              have := congrArg (fun l => l[i % d]?) hocc_j1.2
              rw [List.length_take, Nat.min_eq_left (by omega)] at this
              simp only [List.getElem?_take_of_lt hrem, List.getElem?_drop,
                List.getElem?_eq_getElem (show (i / d + 1) * d + i % d < m by omega),
                List.getElem?_eq_getElem (show i % d < m by omega)] at this
              exact Option.some.inj this
            calc P[i]'(by omega) = P[(i / d) * d + i % d]'(by omega) := by congr 1; exact hdmul.symm
              _ = P[i % d]'(by omega) := h1
              _ = P[(i / d + 1) * d + i % d]'(by omega) := h2.symm
              _ = P[i + d]'(by omega) := by congr 1
          · have hge : k ≤ i := Nat.le_of_not_lt hilt
            set t := i - k
            have htd : t + d < h := by omega
            have hkt : k + t = i := by omega
            have hktd : k + (t + d) = i + d := by omega
            have hk_ext := (isOccurrence_iff_extract).mp hk_occ
            have h1 : P[k + t]'(by omega) = P[t]'(by omega) := by
              have := congrArg (fun l => l[t]?) hk_ext.2
              rw [List.length_take, Nat.min_eq_left (by omega)] at this
              simp only [List.getElem?_take_of_lt (show t < h by omega), List.getElem?_drop,
                List.getElem?_eq_getElem (show k + t < m by omega),
                List.getElem?_eq_getElem (show t < m by omega)] at this
              exact Option.some.inj this
            have h2 : P[k + (t + d)]'(by omega) = P[t + d]'(by omega) := by
              have := congrArg (fun l => l[t + d]?) hk_ext.2
              rw [List.length_take, Nat.min_eq_left (by omega)] at this
              simp only [List.getElem?_take_of_lt htd, List.getElem?_drop,
                List.getElem?_eq_getElem (show k + (t + d) < m by omega),
                List.getElem?_eq_getElem (show t + d < m by omega)] at this
              exact Option.some.inj this
            have h3 := hper_h t (by rw [List.length_take, Nat.min_eq_left (by omega)]; exact htd)
            simp only [List.getElem_take] at h3
            calc P[i]'(by omega) = P[k + t]'(by omega) := by congr 1; exact hkt.symm
              _ = P[t]'(by omega) := h1
              _ = P[t + d]'(by omega) := h3
              _ = P[k + (t + d)]'(by omega) := h2.symm
              _ = P[i + d]'(by omega) := by congr 1
        have hkh_le : k + h - d ≤ List.lcpLen P (P.drop d) := by
          rw [List.le_lcpLen_iff]
          refine ⟨by omega, by rw [List.length_drop]; omega, ?_⟩
          apply List.ext_getElem
          · rw [List.length_take, List.length_take, List.length_drop]; omega
          · intro i hi1 hi2
            rw [List.length_take, Nat.min_eq_left (by omega)] at hi1
            rw [List.getElem_take, List.getElem_take, List.getElem_drop]
            have hstep := hper_kh i (by rw [List.length_take, Nat.min_eq_left (by omega)]; omega)
            simp only [List.getElem_take] at hstep
            simpa only [Nat.add_comm] using hstep
        have hd_le_k : d ≤ k := by
          have : 1 * d ≤ rk * d := Nat.mul_le_mul_right d hrk_pos
          omega
        omega
  refine ⟨hpart1, fun hdpos => ?_⟩
  change 0 < d at hdpos
  rcases hfind with ⟨hd0, _⟩ | ⟨hd1, hdm, hzd, _⟩
  · omega
  · have hzd' : h ≤ List.lcpLen P (P.drop d) := by rwa [hz_get d (by omega)] at hzd
    have hrun_eq : run = d + List.lcpLen P (P.drop d) := by
      simp only [run, show d ≠ 0 by omega, ↓reduceIte, hz_get d (by omega)]
    have hrun_le : run ≤ m := by
      have := List.lcpLen_le_length_right P (P.drop d)
      rw [List.length_drop] at this
      omega
    have hper_run : IsPeriod (P.take run) d := by
      intro i hi
      rw [List.length_take, Nat.min_eq_left hrun_le] at hi
      simp only [List.getElem_take]
      have htake_eq : P.take (List.lcpLen P (P.drop d)) =
          (P.drop d).take (List.lcpLen P (P.drop d)) :=
        (List.le_lcpLen_iff.mp le_rfl).2.2
      have hi_lt : i < List.lcpLen P (P.drop d) := by omega
      have := congrArg (fun l => l[i]?) htake_eq
      simp only [List.getElem?_take_of_lt hi_lt, List.getElem?_drop,
        List.getElem?_eq_getElem (show i < m by omega),
        List.getElem?_eq_getElem (show d + i < m by omega)] at this
      simpa only [Nat.add_comm] using Option.some.inj this
    have hbreak : ∀ (hrun : run < m), P[run]'hrun ≠ P[run - d]'(by omega) := by
      intro hrun heq
      have hle : run - d + 1 ≤ List.lcpLen P (P.drop d) := by
        rw [List.le_lcpLen_iff]
        refine ⟨by omega, by rw [List.length_drop]; omega, ?_⟩
        apply List.ext_getElem
        · rw [List.length_take, List.length_take, List.length_drop]; omega
        · intro i hi1 hi2
          rw [List.length_take, Nat.min_eq_left (by omega)] at hi1
          rw [List.getElem_take, List.getElem_take, List.getElem_drop]
          by_cases hlt : i < run - d
          · have hp := hper_run i (by rw [List.length_take, Nat.min_eq_left hrun_le]; omega)
            simp only [List.getElem_take] at hp
            simpa only [Nat.add_comm] using hp
          · have hieq : i = run - d := by omega
            subst hieq
            have hadd : d + (run - d) = run := by omega
            simpa only [hadd] using heq.symm
      omega
    refine ⟨hdm, hzd', hrun_le, hper_run, hbreak, ?_⟩
    intro k hkpos hdvd hkrun
    change d ∣ k at hdvd
    change k + h ≤ run at hkrun
    change k + List.lcpLen P (P.drop k) = run
    obtain ⟨r, hr⟩ := hdvd
    have hrpos : 1 ≤ r := by
      rcases r with _ | r
      · simp at hr; omega
      · omega
    have hkr : k = r * d := by rw [Nat.mul_comm]; exact hr
    have hd_le_k : d ≤ k := by
      have : 1 * d ≤ r * d := Nat.mul_le_mul_right d hrpos
      omega
    have hge : run - k ≤ List.lcpLen P (P.drop k) := by
      rw [List.le_lcpLen_iff]
      refine ⟨by omega, by rw [List.length_drop]; omega, ?_⟩
      apply List.ext_getElem
      · rw [List.length_take, List.length_take, List.length_drop]; omega
      · intro i hi1 hi2
        rw [List.getElem_take, List.getElem_take, List.getElem_drop]
        have hi_lt : i < run - k := by
          rw [List.length_take] at hi1; omega
        have hpm := isPeriod_mul hper_run r
        have hstep := hpm i (by rw [List.length_take, Nat.min_eq_left hrun_le]; omega)
        simp only [List.getElem_take] at hstep
        have heq : i + r * d = k + i := by omega
        simpa only [heq] using hstep
    by_cases hrun_m : run = m
    · have hle := List.lcpLen_le_length_right P (P.drop k)
      rw [List.length_drop] at hle
      omega
    · have hrun_lt : run < m := by omega
      have hne_end : P[run]'hrun_lt ≠ P[run - k]'(by omega) := by
        have hpm := isPeriod_mul hper_run (r - 1)
        have h1 : (run - k) + (r - 1) * d = run - d := by
          have hrd : (r - 1) * d + d = r * d := by
            have hadd := Nat.add_mul (r - 1) 1 d
            rw [Nat.sub_add_cancel hrpos, Nat.one_mul] at hadd
            exact hadd.symm
          omega
        have hstep := hpm (run - k) (by rw [List.length_take, Nat.min_eq_left hrun_le]; omega)
        simp only [List.getElem_take] at hstep
        have heq_p : P[run - k]'(by omega) = P[run - d]'(by omega) := by
          simpa only [h1] using hstep
        rw [heq_p]
        exact hbreak hrun_lt
      have hle_strict : List.lcpLen P (P.drop k) ≤ run - k := by
        by_contra hgt
        have htake_eq :=
          (List.le_lcpLen_iff.mp (show run - k + 1 ≤ List.lcpLen P (P.drop k) by omega)).2.2
        have hlt_len : run - k < run - k + 1 := by omega
        have hsum : k + (run - k) = run := by omega
        have hget := congrArg (fun l => l[run - k]?) htake_eq
        rw [List.getElem?_take_of_lt hlt_len, List.getElem?_take_of_lt hlt_len,
          List.getElem?_drop, List.getElem?_eq_getElem (show run - k < m by omega),
          List.getElem?_eq_getElem (show k + (run - k) < m by omega)] at hget
        have heq := Option.some.inj hget
        have h2 : P[k + (run - k)]'(by omega) = P[run]'hrun_lt := by congr 1
        exact hne_end (heq.trans h2).symm
      omega

end Papers.arxiv_2508_05124
