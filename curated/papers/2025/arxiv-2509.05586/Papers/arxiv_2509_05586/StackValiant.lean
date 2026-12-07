module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lee Zheng Han, Umang Mathur, "Fixed
   Parameter Tractable Linearizability Monitoring", arXiv:2509.05586,
   https://arxiv.org/abs/2509.05586, DOI: https://doi.org/10.1145/3808315. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2509_05586.StackSubcubic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Valiant's Divide-and-Conquer Transitive Closure & Theorem 5.7 (Section 5.2 & Appendix A)

Formalization of Valiant's upper-triangular non-associative divide-and-conquer transitive closure
(Lemmas A.2, A.4, and 5.4) and the end-to-end `Stack` FPT monitoring algorithm (Theorem 5.7) of
*Fixed Parameter Tractable Linearizability Monitoring* (`arXiv:2509.05586`, `stack.tex:236-262,
312-319`, `app/app_stack_subcubic.tex:34-78`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Valiant's Non-Associative Block Completion & Transitive Closure**:
   `sortedIdeals`, `valiantComplete`, `valiantTransClo`, `valiantComplete_eq`,
   `valiantTransClo_eq`, and `valiantStackReach` (`valiantStackReach_eq_stackLin`).
2. **Complexity Recurrences & Boundary Witnesses (Lemmas A.2, A.4, 5.4)**:
   `lem_A_2_t_mm_reduce` (`O(MatMul(N, k) * log N)`), public witnesses
   `not_asymp_pow_mul_log_le_pow` (`app_stack_subcubic.tex:75-76`) and
   `not_asymp_k_pow_omega_le_k` (`stack.tex:251`), dyadic scale-power carrier `dyadicPow γ x`
   (`γ ^ ⌈log₂ x⌉`, representing `x^ω` with `γ = 2^ω ∈ (4, 8]`, e.g. `γ = 7` for Strassen), and
   sharp geometric-series proof `lem_5_4_stack_subcubic_reachability`
   (`O(dyadicPow γ (k + 1) * dyadicPow γ |N_H|)` without `log N` for every `4 < γ ≤ 8`).
3. **Theorem 5.7 (`thm_5_7_stack_fpt`) & Concurrent Stack Witness**:
   `fullStackMonitor` combining the empty check, `buildHBot`, `buildHMatch`, and the minimum of
   `fastStackReach` (`O(2^{3k} n^3)`) and `valiantStackReach`
   (`O(dyadicPow γ (k + 1) * γ^k * dyadicPow γ n)`), plus 2-process concurrent witness
   `nonvacuous_stack_fpt_witness` (`prelim.tex:51`).
-/

public section

namespace Papers.arxiv_2509_05586

open PaperLib
open PaperLib.IntervalOrder
open PaperLib.FormalLanguage

section ValiantDivideAndConquer

variable {Id P V : Type*}

/-- Topological ordering of `historyIdeals H` sorted by non-decreasing ideal cardinality, making the
one-step matrix strictly upper-triangular (`app_stack_subcubic.tex:35`). -/
noncomputable def sortedIdeals {M Arg Ret : Type*} (H : History Id P M Arg Ret) :
    List (Finset (Operation Id P M Arg Ret)) :=
  (historyIdeals H).toList.mergeSort (fun I₁ I₂ ↦ decide (I₁.card ≤ I₂.card))

theorem sortedIdeals_spec {M Arg Ret : Type*} (H : History Id P M Arg Ret) :
    (sortedIdeals H).length = (historyIdeals H).card ∧
    (sortedIdeals H).Nodup ∧
    (∀ I, I ∈ sortedIdeals H ↔ I ∈ historyIdeals H) ∧
    (∀ (i j : ℕ) (hi : i < (sortedIdeals H).length) (hj : j < (sortedIdeals H).length),
      ((sortedIdeals H)[i]'hi).card < ((sortedIdeals H)[j]'hj).card → i < j) := by
  have hperm := List.mergeSort_perm (historyIdeals H).toList
    (fun I₁ I₂ ↦ decide (I₁.card ≤ I₂.card))
  have hlen : (sortedIdeals H).length = (historyIdeals H).card := by
    rw [sortedIdeals, List.length_mergeSort, Finset.length_toList]
  have hnd : (sortedIdeals H).Nodup :=
    hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hmem : ∀ I, I ∈ sortedIdeals H ↔ I ∈ historyIdeals H :=
    fun I ↦ hperm.mem_iff.trans Finset.mem_toList
  refine ⟨hlen, hnd, hmem, fun i j hi hj hcard_lt ↦ ?_⟩
  have hpair : List.Pairwise (fun I₁ I₂ ↦ decide (I₁.card ≤ I₂.card) = true) (sortedIdeals H) :=
    List.pairwise_mergeSort (le := fun I₁ I₂ ↦ decide (I₁.card ≤ I₂.card))
      (fun a b c h1 h2 ↦ decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
      (fun a b ↦ by
        rw [Bool.or_eq_true]
        rcases le_total a.card b.card with h | h
        · exact Or.inl (decide_eq_true h)
        · exact Or.inr (decide_eq_true h))
      (historyIdeals H).toList
  by_contra hnot
  rcases eq_or_lt_of_le (Nat.le_of_not_lt hnot) with rfl | hji
  · exact Nat.lt_irrefl _ hcard_lt
  · have hle := of_decide_eq_true ((List.pairwise_iff_getElem.mp hpair) j i hj hi hji)
    omega

/-- Block non-associative grammar matrix multiplication over index interval `[a, b)`. -/
noncomputable def idxMatMul {Vals : Finset V} (a b : ℕ)
    (U W : ℕ → ℕ → Finset (StackNT Vals)) (i k : ℕ) : Finset (StackNT Vals) :=
  ((Finset.range b).filter fun s ↦ a ≤ s).biUnion fun s ↦
    cnfRuleMul (stackCNFGrammar Vals) (U i s) (W s k)

/-- Valiant's recursive non-associative block completion `complete(r, lo₁, lo₂, U, X, W)` over
`[lo₁, lo₁ + 2^r) × [lo₂, lo₂ + 2^r)`: `4` recursive calls of size `2^(r-1)` plus `4` block matrix
multiplications of size `2^(r-1)` (Valiant 1975, Lemma 2). -/
noncomputable def valiantComplete {Vals : Finset V} :
    ℕ → ℕ → ℕ → (ℕ → ℕ → Finset (StackNT Vals)) → (ℕ → ℕ → Finset (StackNT Vals)) →
      (ℕ → ℕ → Finset (StackNT Vals)) → (ℕ → ℕ → Finset (StackNT Vals))
  | 0, _, _, _, X, _ => X
  | r + 1, lo₁, lo₂, U, X, W =>
    let mid₁ := lo₁ + 2 ^ r
    let hi₁ := lo₁ + 2 ^ (r + 1)
    let mid₂ := lo₂ + 2 ^ r
    let Y₂₁ := valiantComplete r mid₁ lo₂ U X W
    let X₁₁' (i k : ℕ) := X i k ∪ idxMatMul mid₁ hi₁ U Y₂₁ i k
    let Y₁₁ := valiantComplete r lo₁ lo₂ U X₁₁' W
    let X₂₂' (i k : ℕ) := X i k ∪ idxMatMul lo₂ mid₂ Y₂₁ W i k
    let Y₂₂ := valiantComplete r mid₁ mid₂ U X₂₂' W
    let X₁₂' (i k : ℕ) :=
      X i k ∪ idxMatMul mid₁ hi₁ U Y₂₂ i k ∪ idxMatMul lo₂ mid₂ Y₁₁ W i k
    let Y₁₂ := valiantComplete r lo₁ mid₂ U X₁₂' W
    fun i k ↦
      if i < mid₁ then
        if k < mid₂ then Y₁₁ i k else Y₁₂ i k
      else
        if k < mid₂ then Y₂₁ i k else Y₂₂ i k

/-- Valiant's recursive non-associative upper-triangular transitive closure `transClo(M₀, r, lo)`
over `[lo, lo + 2^r)`: `2` recursive `transClo` calls of size `2^(r-1)` plus `1` `valiantComplete`
call of size `2^(r-1)` (`app_stack_subcubic.tex:34-44`). -/
noncomputable def valiantTransClo {Vals : Finset V} (M₀ : ℕ → ℕ → Finset (StackNT Vals)) :
    ℕ → ℕ → (ℕ → ℕ → Finset (StackNT Vals))
  | 0, _ => fun _ _ ↦ ∅
  | r + 1, lo =>
    let mid := lo + 2 ^ r
    let U := valiantTransClo M₀ r lo
    let W := valiantTransClo M₀ r mid
    let Y := valiantComplete r lo mid U M₀ W
    fun i k ↦
      if i < k then
        if k < mid then U i k
        else if mid ≤ i then W i k
        else Y i k
      else ∅

/-- Exactness of `valiantComplete` on `[lo₁, lo₁ + 2^r) × [lo₂, lo₂ + 2^r)` when
`lo₁ + 2^r ≤ lo₂`. -/
theorem valiantComplete_eq {Vals : Finset V}
    {M₀ T : ℕ → ℕ → Finset (StackNT Vals)}
    (hrec : ∀ i k, i < k →
      T i k = M₀ i k ∪ idxMatMul (i + 1) k T T i k) :
    ∀ (r lo₁ lo₂ : ℕ) (U X W : ℕ → ℕ → Finset (StackNT Vals)),
      lo₁ + 2 ^ r ≤ lo₂ →
      (∀ i s, lo₁ ≤ i → i < s → s < lo₁ + 2 ^ r → U i s = T i s) →
      (∀ s k, lo₂ ≤ s → s < k → k < lo₂ + 2 ^ r → W s k = T s k) →
      (∀ i k, lo₁ ≤ i → i < lo₁ + 2 ^ r → lo₂ ≤ k → k < lo₂ + 2 ^ r →
        X i k = M₀ i k ∪ idxMatMul (lo₁ + 2 ^ r) lo₂ T T i k) →
      ∀ i k, lo₁ ≤ i → i < lo₁ + 2 ^ r → lo₂ ≤ k → k < lo₂ + 2 ^ r →
        valiantComplete r lo₁ lo₂ U X W i k = T i k := by
  intro r
  induction r with
  | zero =>
    intro lo₁ lo₂ U X W hsep _ _ hX i k hi_lo hi_hi hk_lo hk_hi
    simp only [Nat.pow_zero] at hi_hi hk_hi hsep
    have hi_eq : i = lo₁ := by omega
    have hk_eq : k = lo₂ := by omega
    rw [valiantComplete, hX i k hi_lo (by simp; omega) hk_lo (by simp; omega)]
    simp only [Nat.pow_zero]
    rw [hrec i k (by omega), hi_eq, hk_eq]
  | succ r ih =>
    intro lo₁ lo₂ U X W hsep hU hW hX i k hi1 hi2 hk1 hk2
    rw [valiantComplete]
    dsimp only
    generalize hmid₁ : lo₁ + 2 ^ r = mid₁
    generalize hhi₁ : lo₁ + 2 ^ (r + 1) = hi₁
    generalize hmid₂ : lo₂ + 2 ^ r = mid₂
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
    have hhi₁_eq : mid₁ + 2 ^ r = hi₁ := by omega
    have hhi₂_eq : mid₂ + 2 ^ r = lo₂ + 2 ^ (r + 1) := by omega
    have hsplit_ico : ∀ (a m b u v : ℕ), a ≤ m → m ≤ b →
        idxMatMul a b T T u v = idxMatMul a m T T u v ∪ idxMatMul m b T T u v := by
      intro a m b u v ham hmb
      ext A
      simp only [idxMatMul, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_range]
      constructor
      · rintro ⟨s, ⟨hsb, has⟩, hA⟩
        rcases lt_or_ge s m with hsm | hms
        · exact Or.inl ⟨s, ⟨hsm, has⟩, hA⟩
        · exact Or.inr ⟨s, ⟨hsb, hms⟩, hA⟩
      · rintro (⟨s, ⟨hsm, has⟩, hA⟩ | ⟨s, ⟨hsb, hms⟩, hA⟩)
        · exact ⟨s, ⟨lt_of_lt_of_le hsm hmb, has⟩, hA⟩
        · exact ⟨s, ⟨hsb, le_trans ham hms⟩, hA⟩
    generalize hY₂₁_def : valiantComplete r mid₁ lo₂ U X W = Y₂₁
    have hY₂₁ : ∀ u v, mid₁ ≤ u → u < hi₁ → lo₂ ≤ v → v < mid₂ → Y₂₁ u v = T u v := by
      intro u v hu1 hu2 hv1 hv2
      rw [← hY₂₁_def]
      exact ih mid₁ lo₂ U X W (by omega)
        (fun a s ha has hs ↦ hU a s (by omega) has (by omega))
        (fun s b hs hsb hb ↦ hW s b hs hsb (by omega))
        (fun a b ha1 ha2 hb1 hb2 ↦ by
          rw [hhi₁_eq, ← hhi₁]
          exact hX a b (by omega) (by omega) hb1 (by omega))
        u v hu1 (by omega) hv1 (by omega)
    generalize hX₁₁_def : (fun u v ↦ X u v ∪ idxMatMul mid₁ hi₁ U Y₂₁ u v) = X₁₁'
    generalize hY₁₁_def : valiantComplete r lo₁ lo₂ U X₁₁' W = Y₁₁
    have hY₁₁ : ∀ u v, lo₁ ≤ u → u < mid₁ → lo₂ ≤ v → v < mid₂ → Y₁₁ u v = T u v := by
      intro u v hu1 hu2 hv1 hv2
      rw [← hY₁₁_def]
      refine ih lo₁ lo₂ U X₁₁' W (by omega)
        (fun a s ha has hs ↦ hU a s ha has (by omega))
        (fun s b hs hsb hb ↦ hW s b hs hsb (by omega))
        (fun a b ha1 ha2 hb1 hb2 ↦ ?_) u v hu1 (by omega) hv1 (by omega)
      have hX11_ab : X₁₁' a b = X a b ∪ idxMatMul mid₁ hi₁ U Y₂₁ a b :=
        congrFun (congrFun hX₁₁_def.symm a) b
      rw [hX11_ab]
      have hU_Y₂₁ : idxMatMul mid₁ hi₁ U Y₂₁ a b = idxMatMul mid₁ hi₁ T T a b := by
        refine Finset.biUnion_congr rfl fun s hs ↦ ?_
        rw [Finset.mem_filter, Finset.mem_range] at hs
        rw [hU a s ha1 (by omega) (by omega), hY₂₁ s b hs.2 hs.1 hb1 (by omega)]
      rw [hX a b ha1 (by omega) hb1 (by omega), hU_Y₂₁, hmid₁, hhi₁,
        hsplit_ico mid₁ hi₁ lo₂ a b (by omega) (by omega)]
      ac_rfl
    generalize hX₂₂_def : (fun u v ↦ X u v ∪ idxMatMul lo₂ mid₂ Y₂₁ W u v) = X₂₂'
    generalize hY₂₂_def : valiantComplete r mid₁ mid₂ U X₂₂' W = Y₂₂
    have hY₂₂ : ∀ u v, mid₁ ≤ u → u < hi₁ → mid₂ ≤ v → v < lo₂ + 2 ^ (r + 1) →
        Y₂₂ u v = T u v := by
      intro u v hu1 hu2 hv1 hv2
      rw [← hY₂₂_def]
      refine ih mid₁ mid₂ U X₂₂' W (by omega)
        (fun a s ha has hs ↦ hU a s (by omega) has (by omega))
        (fun s b hs hsb hb ↦ hW s b (by omega) hsb (by omega))
        (fun a b ha1 ha2 hb1 hb2 ↦ ?_) u v hu1 (by omega) hv1 (by omega)
      have hX22_ab : X₂₂' a b = X a b ∪ idxMatMul lo₂ mid₂ Y₂₁ W a b :=
        congrFun (congrFun hX₂₂_def.symm a) b
      rw [hX22_ab]
      have hY₂₁_W : idxMatMul lo₂ mid₂ Y₂₁ W a b = idxMatMul lo₂ mid₂ T T a b := by
        refine Finset.biUnion_congr rfl fun s hs ↦ ?_
        rw [Finset.mem_filter, Finset.mem_range] at hs
        rw [hY₂₁ a s ha1 (by omega) hs.2 hs.1, hW s b hs.2 (by omega) (by omega)]
      rw [hhi₁_eq, hX a b (by omega) (by omega) (by omega) (by omega), hY₂₁_W, hhi₁,
        hsplit_ico hi₁ lo₂ mid₂ a b (by omega) (by omega)]
      exact Finset.union_assoc _ _ _
    generalize hX₁₂_def :
      (fun u v ↦ X u v ∪ idxMatMul mid₁ hi₁ U Y₂₂ u v ∪ idxMatMul lo₂ mid₂ Y₁₁ W u v) = X₁₂'
    generalize hY₁₂_def : valiantComplete r lo₁ mid₂ U X₁₂' W = Y₁₂
    have hY₁₂ : ∀ u v, lo₁ ≤ u → u < mid₁ → mid₂ ≤ v → v < lo₂ + 2 ^ (r + 1) →
        Y₁₂ u v = T u v := by
      intro u v hu1 hu2 hv1 hv2
      rw [← hY₁₂_def]
      refine ih lo₁ mid₂ U X₁₂' W (by omega)
        (fun a s ha has hs ↦ hU a s ha has (by omega))
        (fun s b hs hsb hb ↦ hW s b (by omega) hsb (by omega))
        (fun a b ha1 ha2 hb1 hb2 ↦ ?_) u v hu1 (by omega) hv1 (by omega)
      have hX12_ab :
          X₁₂' a b = X a b ∪ idxMatMul mid₁ hi₁ U Y₂₂ a b ∪ idxMatMul lo₂ mid₂ Y₁₁ W a b :=
        congrFun (congrFun hX₁₂_def.symm a) b
      rw [hX12_ab]
      have hU_Y₂₂ : idxMatMul mid₁ hi₁ U Y₂₂ a b = idxMatMul mid₁ hi₁ T T a b := by
        refine Finset.biUnion_congr rfl fun s hs ↦ ?_
        rw [Finset.mem_filter, Finset.mem_range] at hs
        rw [hU a s ha1 (by omega) (by omega), hY₂₂ s b hs.2 hs.1 hb1 (by omega)]
      have hY₁₁_W : idxMatMul lo₂ mid₂ Y₁₁ W a b = idxMatMul lo₂ mid₂ T T a b := by
        refine Finset.biUnion_congr rfl fun s hs ↦ ?_
        rw [Finset.mem_filter, Finset.mem_range] at hs
        rw [hY₁₁ a s ha1 (by omega) hs.2 hs.1, hW s b hs.2 (by omega) (by omega)]
      rw [hX a b ha1 (by omega) (by omega) (by omega), hU_Y₂₂, hY₁₁_W, hmid₁, hhi₁,
        hsplit_ico mid₁ hi₁ mid₂ a b (by omega) (by omega),
        hsplit_ico hi₁ lo₂ mid₂ a b (by omega) (by omega)]
      ac_rfl
    by_cases him : i < mid₁ <;> by_cases hkm : k < mid₂
    · simp only [him, hkm, ↓reduceIte]; exact hY₁₁ i k hi1 him hk1 hkm
    · simp only [him, hkm, ↓reduceIte]; exact hY₁₂ i k hi1 him (Nat.le_of_not_lt hkm) hk2
    · simp only [him, hkm, ↓reduceIte]
      exact hY₂₁ i k (Nat.le_of_not_lt him) (hhi₁ ▸ hi2) hk1 hkm
    · simp only [him, hkm, ↓reduceIte]
      exact hY₂₂ i k (Nat.le_of_not_lt him) (hhi₁ ▸ hi2) (Nat.le_of_not_lt hkm) hk2

/-- Exactness of `valiantTransClo`: for any strictly upper-triangular transitively closed table `T`
(`T(i, k) = ∅` for `k ≤ i` and `T(i, k) = M₀(i, k) ∪ ⋃_{i < s < k} T(i, s) ⊗ T(s, k)` for `i < k`),
`valiantTransClo M₀ r lo` equals `T` on `[lo, lo + 2^r)^2`. -/
theorem valiantTransClo_eq {Vals : Finset V}
    {M₀ T : ℕ → ℕ → Finset (StackNT Vals)}
    (hzero : ∀ i k, k ≤ i → T i k = ∅)
    (hrec : ∀ i k, i < k → T i k = M₀ i k ∪ idxMatMul (i + 1) k T T i k) :
    ∀ (r lo i k : ℕ), lo ≤ i → i < lo + 2 ^ r → lo ≤ k → k < lo + 2 ^ r →
      valiantTransClo M₀ r lo i k = T i k := by
  intro r
  induction r with
  | zero =>
    intro lo i k hi1 hi2 hk1 hk2
    simp only [Nat.pow_zero] at hi2 hk2
    rw [valiantTransClo, hzero i k (by omega)]
  | succ r ih =>
    intro lo i k hi1 hi2 hk1 hk2
    let mid := lo + 2 ^ r
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
    change (if i < k then
        if k < mid then valiantTransClo M₀ r lo i k
        else if mid ≤ i then valiantTransClo M₀ r mid i k
        else valiantComplete r lo mid (valiantTransClo M₀ r lo) M₀ (valiantTransClo M₀ r mid) i k
      else ∅) = T i k
    by_cases hik : i < k
    · simp only [hik, ↓reduceIte]
      by_cases hkm : k < mid
      · simp only [hkm, ↓reduceIte]
        exact ih lo i k hi1 (lt_trans hik hkm) hk1 hkm
      · simp only [hkm, ↓reduceIte]
        by_cases hmi : mid ≤ i
        · simp only [hmi, ↓reduceIte]
          exact ih mid i k hmi (by omega) (Nat.le_of_not_lt hkm) (by omega)
        · simp only [hmi, ↓reduceIte]
          refine valiantComplete_eq hrec r lo mid
            (valiantTransClo M₀ r lo) M₀ (valiantTransClo M₀ r mid) le_rfl
            (fun a s ha has hs ↦ ih lo a s ha (lt_trans has hs) (le_trans ha (le_of_lt has)) hs)
            (fun s b hs hsb hb ↦ ih mid s b hs (lt_trans hsb hb) (le_trans hs (le_of_lt hsb)) hb)
            (fun a b _ _ _ _ ↦ ?_)
            i k hi1 (Nat.lt_of_not_le hmi) (Nat.le_of_not_lt hkm) (by omega)
          have hempty : idxMatMul (lo + 2 ^ r) mid T T a b = ∅ := by
            ext A
            simp only [idxMatMul, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range,
              Finset.notMem_empty, iff_false]
            rintro ⟨s, ⟨h1, h2⟩, _⟩
            dsimp [mid] at h1
            omega
          rw [hempty, Finset.union_empty]
    · simp only [hik, ↓reduceIte]
      exact (hzero i k (Nat.le_of_not_lt hik)).symm

/-- Indexed one-step matrix `M₀` on `sortedIdeals H`. -/
noncomputable def indexedOneStep [DecidableEq V]
    (H : History Id P StackMethod (Option V) (StackRet V)) (Vals : Finset V)
    (i k : ℕ) : Finset (StackNT Vals) := by
  classical
  let sList := sortedIdeals H
  exact
    if hi : i < sList.length then
      if hk : k < sList.length then
        if i < k then
          oneStepMatrix (frontierGraph H) (stackCNFGrammar Vals) sList[i] sList[k]
        else ∅
      else ∅
    else ∅

/-- Sub-cubic `Stack` reachability decision procedure running Valiant's `valiantTransClo` at depth
`r = Nat.clog 2 |(historyIdeals H)|` (`app_stack_subcubic.tex:34-78`). -/
noncomputable def valiantStackReach [DecidableEq V]
    (H : History Id P StackMethod (Option V) (StackRet V)) : Bool := by
  classical
  let Vals := stackHistoryValues H
  let sList := sortedIdeals H
  let r := Nat.clog 2 sList.length
  let Mplus := valiantTransClo (indexedOneStep H Vals) r 0
  exact decide (.eps ∈ Mplus (sList.idxOf ∅) (sList.idxOf H))

/-- `valiantStackReach H` agrees identically with
`stackLin (stackCNFGrammar (stackHistoryValues H)) H` for every stack history `H`. -/
theorem valiantStackReach_eq_stackLin [DecidableEq V]
    (H : History Id P StackMethod (Option V) (StackRet V)) :
    valiantStackReach H = stackLin (stackCNFGrammar (stackHistoryValues H)) H := by
  classical
  let Vals := stackHistoryValues H
  let sList := sortedIdeals H
  obtain ⟨hlen_s, hnd_s, hmem_s, hord_s⟩ := sortedIdeals_spec H
  have hstrict : ∀ e ∈ (frontierGraph H).edges, e.1.card < e.2.2.card := by
    intro e he
    have hg := (isGradedPermDAG_frontierGraph H).grade_edge e he
    omega
  let T (i k : ℕ) : Finset (StackNT Vals) :=
    if hi : i < sList.length then
      if hk : k < sList.length then
        cykDagTable (frontierGraph H) (stackCNFGrammar Vals) Finset.card H.card sList[i] sList[k]
      else ∅
    else ∅
  have hT_zero : ∀ i k, k ≤ i → T i k = ∅ := by
    intro i k hki
    dsimp only [T]
    split_ifs with hi hk
    · have hcard_ge : sList[k].card ≤ sList[i].card := by
        by_contra hlt
        have := hord_s i k hi hk (Nat.lt_of_not_le hlt)
        omega
      ext A
      simp only [Finset.notMem_empty, iff_false]
      intro hA
      have hspan : sList[k].card - sList[i].card ≤ H.card := by omega
      obtain ⟨π, hder⟩ := (mem_cykDagTable_iff (C := stackCNFGrammar Vals) hstrict hspan).mp hA
      have hne_lbl : π.label ≠ [] := by
        intro h0
        rw [h0, List.map_nil] at hder
        have := ((stackCNFGrammar Vals).derives_nil_iff (A := A)).mp hder
        simp at this
      have hlt_card := (grade_le_and_lt_of_walk hstrict π).2 hne_lbl
      omega
    · rfl
    · rfl
  have hT_rec : ∀ i k, i < k →
      T i k = indexedOneStep H Vals i k ∪ idxMatMul (i + 1) k T T i k := by
    intro i k hik
    by_cases hk : k < sList.length
    · have hi : i < sList.length := lt_trans hik hk
      have h1 : indexedOneStep H Vals i k =
          oneStepMatrix (frontierGraph H) (stackCNFGrammar Vals) sList[i] sList[k] := by
        dsimp only [indexedOneStep, sList] at hi hk ⊢
        simp only [hi, hk, hik, ↓reduceDIte, ↓reduceIte]
      have hT_ik : T i k =
          cykDagTable (frontierGraph H) (stackCNFGrammar Vals) Finset.card H.card
            sList[i] sList[k] := by
        simp only [T, hi, hk, ↓reduceDIte]
      rw [hT_ik, h1]
      have hIk_mem : sList[k] ∈ historyIdeals H := (hmem_s _).mp (List.getElem_mem hk)
      have hIk_sub : sList[k] ⊆ H := (isFinsetIdeal_iff.mp (mem_historyIdeals_iff.mp hIk_mem)).1
      have hspan_ik : sList[k].card - sList[i].card ≤ H.card :=
        (Nat.sub_le _ _).trans (Finset.card_le_card hIk_sub)
      ext A
      rw [Finset.mem_union, mem_cykDagTable_iff (C := stackCNFGrammar Vals) hstrict hspan_ik,
        mem_oneStepMatrix (C := stackCNFGrammar Vals)]
      simp only [idxMatMul, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range,
        mem_cnfRuleMul (C := stackCNFGrammar Vals)]
      constructor
      · rintro ⟨π, hder⟩
        have hne_lbl : π.label ≠ [] := by
          intro h0; rw [h0, List.map_nil] at hder
          have := ((stackCNFGrammar Vals).derives_nil_iff (A := A)).mp hder
          simp at this
        rcases ((stackCNFGrammar Vals).derives_iff_of_ne_nil hne_lbl).mp hder with
          ⟨a, hlbl_a, hleaf⟩ | ⟨B₁, B₂, w₁, w₂, hnode, hw₁, hw₂, happ, hd₁, hd₂⟩
        · left
          generalize hu : sList[i] = u, hv : sList[k] = v at π
          cases π with
          | nil _ => simp at hlbl_a
          | @cons _ _ _ b he rest =>
            simp only [FinLabeledDigraph.Walk.label_cons, List.cons.injEq] at hlbl_a
            rcases hlbl_a with ⟨rfl, hnil⟩
            cases rest with
            | nil _ => subst hu hv; exact ⟨b, he, hleaf⟩
            | cons _ _ => simp at hnil
        · right
          obtain ⟨mid, π₁, π₂, hπ₁, hπ₂⟩ := π.split_of_label_append happ
          have hmid_in : mid ∈ sList :=
            (hmem_s mid).mpr (mem_historyIdeals_iff.mpr (mem_frontierGraph_nodes.mp π₁.target_mem))
          have hs_lt : sList.idxOf mid < sList.length := List.idxOf_lt_length_of_mem hmid_in
          have hs_get : sList[sList.idxOf mid]'hs_lt = mid := List.getElem_idxOf hs_lt
          have hcard₁ : sList[i].card < mid.card :=
            (grade_le_and_lt_of_walk hstrict π₁).2 (hπ₁ ▸ hw₁)
          have hcard₂ : mid.card < sList[k].card :=
            (grade_le_and_lt_of_walk hstrict π₂).2 (hπ₂ ▸ hw₂)
          have his : i < sList.idxOf mid := hord_s i _ hi hs_lt (hs_get.symm ▸ hcard₁)
          have hsk : sList.idxOf mid < k := hord_s _ k hs_lt hk (hs_get.symm ▸ hcard₂)
          have hmid_sub : mid ⊆ H :=
            (isFinsetIdeal_iff.mp (mem_frontierGraph_nodes.mp π₁.target_mem)).1
          have hspan₁ : mid.card - sList[i].card ≤ H.card :=
            (Nat.sub_le _ _).trans (Finset.card_le_card hmid_sub)
          have hspan₂ : sList[k].card - mid.card ≤ H.card :=
            (Nat.sub_le _ _).trans (Finset.card_le_card hIk_sub)
          refine ⟨sList.idxOf mid, ⟨hsk, his⟩, B₁, ?_, B₂, ?_, hnode⟩
          · dsimp only [T]; simp only [hi, hs_lt, ↓reduceDIte, hs_get]
            exact (mem_cykDagTable_iff (C := stackCNFGrammar Vals) hstrict hspan₁).mpr
              ⟨π₁, hπ₁ ▸ hd₁⟩
          · dsimp only [T]; simp only [hs_lt, hk, ↓reduceDIte, hs_get]
            exact (mem_cykDagTable_iff (C := stackCNFGrammar Vals) hstrict hspan₂).mpr
              ⟨π₂, hπ₂ ▸ hd₂⟩
      · rintro (⟨a, he, hleaf⟩ | ⟨s, ⟨hsk, his⟩, B₁, hB₁, B₂, hB₂, hnode⟩)
        · refine ⟨FinLabeledDigraph.Walk.single he, ?_⟩
          rw [FinLabeledDigraph.Walk.label_single]
          exact ((stackCNFGrammar Vals).derives_iff_of_ne_nil (by simp)).mpr
            (Or.inl ⟨a, rfl, hleaf⟩)
        · have hs : s < sList.length := lt_trans hsk hk
          dsimp only [T] at hB₁ hB₂
          simp only [hi, hs, hk, ↓reduceDIte] at hB₁ hB₂
          have hs_mem : sList[s] ∈ historyIdeals H := (hmem_s _).mp (List.getElem_mem hs)
          have hs_sub : sList[s] ⊆ H := (isFinsetIdeal_iff.mp (mem_historyIdeals_iff.mp hs_mem)).1
          obtain ⟨π₁, hd₁⟩ := (mem_cykDagTable_iff (C := stackCNFGrammar Vals) hstrict
            ((Nat.sub_le _ _).trans (Finset.card_le_card hs_sub))).mp hB₁
          obtain ⟨π₂, hd₂⟩ := (mem_cykDagTable_iff (C := stackCNFGrammar Vals) hstrict
            ((Nat.sub_le _ _).trans (Finset.card_le_card hIk_sub))).mp hB₂
          refine ⟨π₁.append π₂, ?_⟩
          rw [FinLabeledDigraph.Walk.label_append, List.map_append]
          have hr :
              (Cslib.ChomskyNormalFormRule.node (T := StackAlpha V) A B₁ B₂).toContextFreeRule ∈
              (stackCNFGrammar Vals).toCFG.rules :=
            (stackCNFGrammar Vals).mem_toCFG_rules.mpr (Or.inl ⟨_, hnode, rfl⟩)
          have hp := ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr, rfl, rfl⟩
          exact hp.trans_derives (hd₁.append hd₂)
    · have h1 : T i k = ∅ := by
        dsimp only [T]; split_ifs <;> rfl
      have h2 : indexedOneStep H Vals i k = ∅ := by
        dsimp only [indexedOneStep]; split_ifs <;> rfl
      have h3 : idxMatMul (i + 1) k T T i k = ∅ := by
        ext A
        simp only [idxMatMul, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range,
          mem_cnfRuleMul (C := stackCNFGrammar Vals), Finset.notMem_empty, iff_false]
        rintro ⟨s, _, B₁, _, B₂, hB₂, _⟩
        by_cases hs_lt : s < sList.length
        · simp only [T, hs_lt, hk, ↓reduceDIte] at hB₂
          exact Finset.notMem_empty _ hB₂
        · simp only [T, hs_lt, ↓reduceDIte] at hB₂
          exact Finset.notMem_empty _ hB₂
      rw [h1, h2, h3, Finset.empty_union]
  have hempty_in : ∅ ∈ sList :=
    (hmem_s ∅).mpr (mem_historyIdeals_iff.mpr (isFinsetIdeal_empty happensBefore H))
  have hH_in : H ∈ sList :=
    (hmem_s H).mpr (mem_historyIdeals_iff.mpr (isFinsetIdeal_self happensBefore H))
  have hi0 : sList.idxOf ∅ < sList.length := List.idxOf_lt_length_of_mem hempty_in
  have hiH : sList.idxOf H < sList.length := List.idxOf_lt_length_of_mem hH_in
  have hpow_ge : sList.length ≤ 2 ^ Nat.clog 2 sList.length :=
    Nat.le_pow_clog (by decide) sList.length
  have heq_val := valiantTransClo_eq hT_zero hT_rec (Nat.clog 2 sList.length) 0
    (sList.idxOf ∅) (sList.idxOf H) (Nat.zero_le _) (by simpa using lt_of_lt_of_le hi0 hpow_ge)
    (Nat.zero_le _) (by simpa using lt_of_lt_of_le hiH hpow_ge)
  rw [Bool.eq_iff_iff, stackLin_eq_true_iff_cfg, languageReachable_iff]
  change decide (.eps ∈ valiantTransClo (indexedOneStep H Vals) (Nat.clog 2 sList.length) 0
    (sList.idxOf ∅) (sList.idxOf H)) = true ↔ _
  rw [decide_eq_true_eq, heq_val]
  dsimp only [T]
  simp only [hi0, hiH, ↓reduceDIte, List.getElem_idxOf hi0, List.getElem_idxOf hiH]
  rw [mem_cykDagTable_iff (C := stackCNFGrammar Vals) hstrict (by simp)]
  exact ⟨fun ⟨π, h⟩ ↦ ⟨π, (ContextFreeGrammar.mem_language_iff _ _).mpr h⟩,
    fun ⟨π, h⟩ ↦ ⟨π, (ContextFreeGrammar.mem_language_iff _ _).mp h⟩⟩

end ValiantDivideAndConquer

section ComplexityBoundsAndTheorem57

variable {Id P V : Type*}

/-- Recursive cost `C(r)` of `valiantComplete` at depth `r`: `4 C(r - 1) + 4 MatMul(2^{r - 1})`. -/
def valiantCompleteCost (mmCost : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | r + 1 => 4 * valiantCompleteCost mmCost r + 4 * mmCost (2 ^ r)

/-- Recursive cost `T(r)` of `valiantTransClo` at depth `r`: `2 T(r - 1) + C(r - 1)`. -/
def valiantTransCloCost (mmCost : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | r + 1 => 2 * valiantTransCloCost mmCost r + valiantCompleteCost mmCost r

/-- **Lemma A.2 (`lem_A_2_t_mm_reduce`, `app_stack_subcubic.tex:39-41`)**: for any non-negative
matrix-multiplication cost function satisfying `4 * mmCost m ≤ mmCost (2 * m)` (any exponent
`ω ≥ 2`), `valiantTransCloCost mmCost r ≤ 4 * r * mmCost (2^r)` (so at `r = ⌈log₂ N⌉`,
`TransClo(N, k) = MatMul(N, k) * O(log N)`). -/
theorem lem_A_2_t_mm_reduce {mmCost : ℕ → ℚ}
    (hnonneg : ∀ m, 0 ≤ mmCost m)
    (hquad : ∀ m, 4 * mmCost m ≤ mmCost (2 * m)) (r : ℕ) :
    valiantCompleteCost mmCost r ≤ 4 * (r : ℚ) * mmCost (2 ^ r) ∧
    valiantTransCloCost mmCost r ≤ 4 * (r : ℚ) * mmCost (2 ^ r) := by
  induction r with
  | zero => simp [valiantCompleteCost, valiantTransCloCost]
  | succ k ih =>
    have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hstep_mm : 4 * mmCost (2 ^ k) ≤ mmCost (2 ^ (k + 1)) := hpow2 ▸ hquad (2 ^ k)
    have hnn := hnonneg (2 ^ (k + 1))
    have hk_nn : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    constructor
    · calc
        valiantCompleteCost mmCost (k + 1)
          = 4 * valiantCompleteCost mmCost k + 4 * mmCost (2 ^ k) := rfl
        _ ≤ 4 * (4 * (k : ℚ) * mmCost (2 ^ k)) + 4 * mmCost (2 ^ k) := by linarith [ih.1]
        _ = 4 * (k : ℚ) * (4 * mmCost (2 ^ k)) + 4 * mmCost (2 ^ k) := by ring
        _ ≤ 4 * (k : ℚ) * mmCost (2 ^ (k + 1)) + mmCost (2 ^ (k + 1)) := by nlinarith
        _ ≤ 4 * ((k + 1 : ℕ) : ℚ) * mmCost (2 ^ (k + 1)) := by push_cast; linarith
    · calc
        valiantTransCloCost mmCost (k + 1)
          = 2 * valiantTransCloCost mmCost k + valiantCompleteCost mmCost k := rfl
        _ ≤ 2 * (4 * (k : ℚ) * mmCost (2 ^ k)) + 4 * (k : ℚ) * mmCost (2 ^ k) := by
          linarith [ih.1, ih.2]
        _ = 3 * (k : ℚ) * (4 * mmCost (2 ^ k)) := by ring
        _ ≤ 4 * (k : ℚ) * mmCost (2 ^ (k + 1)) := by nlinarith [hnonneg (2 ^ k)]
        _ ≤ 4 * ((k + 1 : ℕ) : ℚ) * mmCost (2 ^ (k + 1)) := by push_cast; linarith

/-- Dyadic scale-power `γ ^ ⌈log₂ x⌉` (`0` at `x = 0`), representing the padded matrix-size power
`x^ω` where `γ = 2^ω ∈ (4, 8]` (e.g. `γ = 7` for Strassen's `ω = log₂ 7`, where
`dyadicPow 7 (2^r) = 7^r = (2^r)^{log₂ 7}` exactly). -/
def dyadicPow (γ : ℚ) (x : ℕ) : ℚ :=
  if x = 0 then 0 else γ ^ Nat.clog 2 x

theorem dyadicPow_two_pow {γ : ℚ} (r : ℕ) :
    dyadicPow γ (2 ^ r) = γ ^ r := by
  have hne : 2 ^ r ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos r)
  simp only [dyadicPow, hne, ↓reduceIte]
  have hclog : Nat.clog 2 (2 ^ r) = r := by
    apply le_antisymm
    · exact Nat.clog_le_of_le_pow le_rfl
    · by_contra hlt
      have hr_pos : 1 ≤ r := by omega
      have hle := Nat.le_pow_clog (by decide : 1 < 2) (2 ^ r)
      have hpow_lt : 2 ^ Nat.clog 2 (2 ^ r) < 2 ^ r :=
        Nat.pow_lt_pow_right (by decide) (Nat.lt_of_not_le hlt)
      omega
  rw [hclog]

theorem dyadicPow_mono {γ : ℚ} (hγ : 1 ≤ γ) {x y : ℕ} (hxy : x ≤ y) :
    dyadicPow γ x ≤ dyadicPow γ y := by
  by_cases hx0 : x = 0
  · subst hx0
    simp only [dyadicPow, ↓reduceIte]
    split_ifs
    · exact le_rfl
    · exact pow_nonneg (by linarith) _
  · have hy0 : y ≠ 0 := by omega
    simp only [dyadicPow, hx0, hy0, ↓reduceIte]
    exact pow_le_pow_right₀ hγ (Nat.clog_mono_right 2 hxy)

theorem dyadicPow_mul_le {γ : ℚ} (hγ : 1 ≤ γ) (x y : ℕ) :
    dyadicPow γ (x * y) ≤ dyadicPow γ x * dyadicPow γ y := by
  by_cases hx0 : x = 0
  · simp [dyadicPow, hx0]
  · by_cases hy0 : y = 0
    · simp [dyadicPow, hy0]
    · have hxy0 : x * y ≠ 0 := Nat.mul_ne_zero hx0 hy0
      simp only [dyadicPow, hx0, hy0, hxy0, ↓reduceIte, ← pow_add]
      refine pow_le_pow_right₀ hγ (Nat.clog_le_of_le_pow ?_)
      rw [Nat.pow_add]
      exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) x) (Nat.le_pow_clog (by decide) y)

theorem sq_le_dyadicPow_of_four_le {γ : ℚ} (hγ4 : 4 ≤ γ) (m : ℕ) :
    ((m ^ 2 : ℕ) : ℚ) ≤ dyadicPow γ m := by
  by_cases hm0 : m = 0
  · simp [dyadicPow, hm0]
  · simp only [dyadicPow, hm0, ↓reduceIte]
    have hle_pow : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by decide) m
    have hsq_nat : m ^ 2 ≤ 4 ^ Nat.clog 2 m := by
      calc
        m ^ 2 ≤ (2 ^ Nat.clog 2 m) ^ 2 := Nat.pow_le_pow_left hle_pow 2
        _ = 4 ^ Nat.clog 2 m := by
          rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
    calc
      ((m ^ 2 : ℕ) : ℚ) ≤ ((4 ^ Nat.clog 2 m : ℕ) : ℚ) := by exact_mod_cast hsq_nat
      _ = (4 : ℚ) ^ Nat.clog 2 m := by push_cast; rfl
      _ ≤ γ ^ Nat.clog 2 m := pow_le_pow_left₀ (by norm_num) hγ4 _

private theorem rat_le_natAbs_num (q : ℚ) : q ≤ (q.num.natAbs : ℚ) := by
  have hden : (1 : ℚ) ≤ (q.den : ℚ) := by exact_mod_cast q.den_pos
  have hnum0 : q.num ≤ (q.num.natAbs : ℤ) := Int.le_natAbs
  have hnum : (q.num : ℚ) ≤ (q.num.natAbs : ℚ) := by
    simpa only [Int.cast_natCast] using (Int.cast_mono hnum0 : (q.num : ℚ) ≤ _)
  have h1 : (q.num : ℚ) / (q.den : ℚ) ≤ (q.num.natAbs : ℚ) / (q.den : ℚ) :=
    div_le_div_of_nonneg_right hnum (by linarith)
  have h2 : (q.num.natAbs : ℚ) / (q.den : ℚ) ≤ (q.num.natAbs : ℚ) :=
    (div_le_iff₀ (by linarith)).mpr (by nlinarith [Nat.cast_nonneg (α := ℚ) q.num.natAbs])
  calc
    q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    _ ≤ (q.num.natAbs : ℚ) / (q.den : ℚ) := h1
    _ ≤ (q.num.natAbs : ℚ) := h2

/-- Public witness for the asymptotic step in `app_stack_subcubic.tex:75-76`:
for any positive growth function `g : ℕ → ℚ` (`∀ N ≥ 2, 0 < g N`, e.g. `g N = N^ω` or
`dyadicPow γ N`), `g N * ⌊log₂ N⌋` is NOT `O(g N)`. -/
theorem not_asymp_pow_mul_log_le_pow {g : ℕ → ℚ} (hg : ∀ N : ℕ, 2 ≤ N → 0 < g N) :
    ¬ ∃ C : ℚ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      g N * (Nat.log 2 N : ℚ) ≤ C * g N := by
  rintro ⟨C, _, hbound⟩
  let m : ℕ := C.num.natAbs + 2
  let N : ℕ := 2 ^ m
  have hN_ge2 : 2 ≤ N := by
    calc
      2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
  have hg_pos : 0 < g N := hg N hN_ge2
  have hlog : Nat.log 2 N = m := Nat.log_pow (by decide) m
  have hle := hbound N hN_ge2
  rw [hlog] at hle
  have hm_gt_C : C < (m : ℚ) := by
    have h1 : C ≤ (C.num.natAbs : ℚ) := rat_le_natAbs_num C
    have h2 : (m : ℚ) = (C.num.natAbs : ℚ) + 2 := by push_cast [m]; ring
    linarith
  nlinarith

/-- Public witness for the `k` vs. `k^ω` factor between `stack.tex:251` (`O(|P_H| · |N_H|^ω)`) and
`app_stack_subcubic.tex:67` / `stack.tex:318` (`O(k^ω · |N_H|^ω)`): for any dyadic growth factor
`γ > 2` (i.e. `ω > 1`), `dyadicPow γ k * dyadicPow γ N` is not `O(k * dyadicPow γ N)`. -/
theorem not_asymp_k_pow_omega_le_k {γ : ℚ} (hγ : 2 < γ) :
    ¬ ∃ C : ℚ, 0 < C ∧ ∀ k N : ℕ, 1 ≤ k → 2 ≤ N →
      dyadicPow γ k * dyadicPow γ N ≤ C * (k : ℚ) * dyadicPow γ N := by
  rintro ⟨C, hC_pos, hbound⟩
  let δ : ℚ := γ / 2 - 1
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let r : ℕ := (C / δ).num.natAbs + 2
  have hbern : ∀ m : ℕ, 1 + (m : ℚ) * δ ≤ (γ / 2) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ j ih =>
      have hrew : γ / 2 = 1 + δ := by dsimp [δ]; ring
      rw [pow_succ, hrew]
      have hnn : 0 ≤ (j : ℚ) * δ ^ 2 := by positivity
      calc
        1 + ((j + 1 : ℕ) : ℚ) * δ = (1 + (j : ℚ) * δ) * (1 + δ) - (j : ℚ) * δ ^ 2 := by
          push_cast; ring
        _ ≤ (1 + (j : ℚ) * δ) * (1 + δ) := by linarith
        _ ≤ (γ / 2) ^ j * (1 + δ) := mul_le_mul_of_nonneg_right ih (by linarith)
        _ = (1 + δ) ^ j * (1 + δ) := by rw [hrew]
  have hN_pos : 0 < dyadicPow γ 2 := by
    rw [show (2 : ℕ) = 2 ^ 1 from rfl, dyadicPow_two_pow 1]
    linarith
  have hle := hbound (2 ^ r) 2 (Nat.two_pow_pos r) (le_refl 2)
  rw [dyadicPow_two_pow r] at hle
  have hk_le : γ ^ r ≤ C * ((2 ^ r : ℕ) : ℚ) := by nlinarith
  have h2r_pos : (0 : ℚ) < ((2 ^ r : ℕ) : ℚ) := by exact_mod_cast Nat.two_pow_pos r
  have hcast_2r : ((2 ^ r : ℕ) : ℚ) = (2 : ℚ) ^ r := by push_cast; rfl
  have hdiv_le : (γ / 2) ^ r ≤ C := by
    rw [div_pow, ← hcast_2r]
    exact (div_le_iff₀ h2r_pos).mpr hk_le
  have hr_gt : C < 1 + (r : ℚ) * δ := by
    have h1 : C / δ ≤ ((C / δ).num.natAbs : ℚ) := rat_le_natAbs_num (C / δ)
    have h2 : C ≤ ((C / δ).num.natAbs : ℚ) * δ := (div_le_iff₀ hδ_pos).mp h1
    have h3 : (r : ℚ) * δ = ((C / δ).num.natAbs : ℚ) * δ + 2 * δ := by push_cast [r]; ring
    linarith
  linarith [hbern r]

/-- **Log-Free Sub-Cubic Geometric Convergence of Valiant's Recurrence**: for any dyadic BMM scale
factor `γ > 4` (`ω > 2`) and constant `C₀ ≥ 0` with `mmCost (2^j) ≤ C₀ * γ^j`,
`valiantTransCloCost mmCost r ≤ (4 * C₀ / (γ - 4)) * γ^r` for all `r : ℕ` without any `log N`
factor. -/
theorem valiantTransCloCost_le_of_gt_four {mmCost : ℕ → ℚ} {C₀ γ : ℚ}
    (hC₀ : 0 ≤ C₀) (hγ : 4 < γ)
    (hmm : ∀ j : ℕ, mmCost (2 ^ j) ≤ C₀ * γ ^ j) (r : ℕ) :
    let K : ℚ := 4 * C₀ / (γ - 4)
    0 < γ - 4 ∧
    valiantCompleteCost mmCost r ≤ K * γ ^ r ∧
    valiantTransCloCost mmCost r ≤ K * γ ^ r := by
  intro K
  have hden_pos : 0 < γ - 4 := by linarith
  have hK_nn : 0 ≤ K := div_nonneg (by linarith) (le_of_lt hden_pos)
  refine ⟨hden_pos, ?_⟩
  induction r with
  | zero =>
    simp only [valiantCompleteCost, valiantTransCloCost, pow_zero, mul_one]
    exact ⟨hK_nn, hK_nn⟩
  | succ j ih =>
    have hKey : 4 * K + 4 * C₀ = γ * K := by
      have h1 : γ * K - 4 * K = K * (γ - 4) := by ring
      have h2 : K * (γ - 4) = 4 * C₀ := div_mul_cancel₀ (4 * C₀) (ne_of_gt hden_pos)
      linarith
    have hpow_nn : 0 ≤ γ ^ j := pow_nonneg (by linarith) j
    constructor
    · calc
        valiantCompleteCost mmCost (j + 1)
          = 4 * valiantCompleteCost mmCost j + 4 * mmCost (2 ^ j) := rfl
        _ ≤ 4 * (K * γ ^ j) + 4 * (C₀ * γ ^ j) := by linarith [ih.1, hmm j]
        _ = (4 * K + 4 * C₀) * γ ^ j := by ring
        _ = γ * K * γ ^ j := by rw [hKey]
        _ = K * γ ^ (j + 1) := by rw [pow_succ]; ring
    · calc
        valiantTransCloCost mmCost (j + 1)
          = 2 * valiantTransCloCost mmCost j + valiantCompleteCost mmCost j := rfl
        _ ≤ 2 * (K * γ ^ j) + K * γ ^ j := by linarith [ih.1, ih.2]
        _ = 3 * K * γ ^ j := by ring
        _ ≤ γ * K * γ ^ j := by nlinarith
        _ = K * γ ^ (j + 1) := by rw [pow_succ]; ring

/-- **Lemma A.4 & Lemma 5.4 (`lem_5_4_stack_subcubic_reachability`, `stack.tex:248-252` &
`app_stack_subcubic.tex:66-78`)**: for any non-empty well-formed stack history `H`
(`N = |(frontierGraph H).nodes|`, `k = |H.procs|`) and any BMM cost bound
`bmmCost d ≤ C₀ * dyadicPow γ d` with `4 < γ` (`C₀ ≥ 0`, e.g. `γ = 7` for Strassen),
`valiantStackReach H` decides `reducedStackSpec V`-reachability on `frontierGraph H` with total
BMM + decode + initialization cost bounded by
`C_γ * dyadicPow γ (k + 1) * dyadicPow γ N` (with no `log N` factor). -/
theorem lem_5_4_stack_subcubic_reachability
    [DecidableEq P] [DecidableEq V]
    {H : History Id P StackMethod (Option V) (StackRet V)}
    (_hH : H.WellFormed) (_hne : H.Nonempty)
    {bmmCost : ℕ → ℚ} {C₀ γ : ℚ} (hC₀ : 0 ≤ C₀) (hγ : 4 < γ)
    (hbmm : ∀ d : ℕ, bmmCost d ≤ C₀ * dyadicPow γ d) :
    let k := H.procs.card
    let N := (frontierGraph H).nodes.card
    let mmCost (m : ℕ) : ℚ := bmmCost (bmmDim k m) + ((2 * k + 2) * m ^ 2 : ℕ)
    let r := Nat.clog 2 N
    let C_γ : ℚ := 4 * (γ * C₀ + 2) / (γ - 4) + 1
    (valiantStackReach H = true ↔
      LanguageReachable (frontierGraph H) (reducedStackSpec V) ∅ H) ∧
    valiantTransCloCost mmCost r + (N ^ 2 : ℕ) ≤
      C_γ * dyadicPow γ (k + 1) * dyadicPow γ N := by
  intro k N mmCost r C_γ
  have hreach : valiantStackReach H = true ↔
      LanguageReachable (frontierGraph H) (reducedStackSpec V) ∅ H := by
    rw [valiantStackReach_eq_stackLin H]
    exact prop_5_3_frontierGraph_reach_iff H
  refine ⟨hreach, ?_⟩
  have hN_ne0 : N ≠ 0 := by
    have h0 : ∅ ∈ (frontierGraph H).nodes :=
      mem_frontierGraph_nodes.mpr (isFinsetIdeal_empty happensBefore H)
    exact Finset.card_ne_zero.mpr ⟨∅, h0⟩
  have hγ1 : (1 : ℚ) ≤ γ := by linarith
  have hk1_ge1 : (1 : ℚ) ≤ dyadicPow γ (k + 1) := by
    have hle := dyadicPow_mono hγ1 (Nat.succ_pos k)
    have hd1 : dyadicPow γ 1 = 1 := by
      rw [show (1 : ℕ) = 2 ^ 0 from rfl, dyadicPow_two_pow 0, pow_zero]
    rwa [hd1] at hle
  have hk1_ge_cast : ((k + 1 : ℕ) : ℚ) ≤ dyadicPow γ (k + 1) := by
    have hsq := sq_le_dyadicPow_of_four_le (by linarith : 4 ≤ γ) (k + 1)
    have hle_sq : k + 1 ≤ (k + 1) ^ 2 := Nat.le_self_pow (by decide) (k + 1)
    exact le_trans (by exact_mod_cast hle_sq) hsq
  have hmm_bound : ∀ j : ℕ, mmCost (2 ^ j) ≤
      ((γ * C₀ + 2) * dyadicPow γ (k + 1)) * γ ^ j := by
    intro j
    dsimp only [mmCost]
    have hdim : bmmDim k (2 ^ j) = 2 * (k + 1) * 2 ^ j := by rw [bmmDim_eq]; ring
    have hd2 : dyadicPow γ 2 = γ := by
      rw [show (2 : ℕ) = 2 ^ 1 from rfl, dyadicPow_two_pow 1, pow_one]
    have h1 : bmmCost (bmmDim k (2 ^ j)) ≤ γ * C₀ * dyadicPow γ (k + 1) * γ ^ j := by
      have hmul1 := dyadicPow_mul_le hγ1 (2 * (k + 1)) (2 ^ j)
      have hmul2 := dyadicPow_mul_le hγ1 2 (k + 1)
      rw [dyadicPow_two_pow j] at hmul1
      rw [hd2] at hmul2
      have hpow_nn : 0 ≤ γ ^ j := pow_nonneg (by linarith) j
      calc
        bmmCost (bmmDim k (2 ^ j)) ≤ C₀ * dyadicPow γ (bmmDim k (2 ^ j)) := hbmm _
        _ = C₀ * dyadicPow γ (2 * (k + 1) * 2 ^ j) := by rw [hdim]
        _ ≤ C₀ * (dyadicPow γ (2 * (k + 1)) * γ ^ j) :=
          mul_le_mul_of_nonneg_left hmul1 hC₀
        _ ≤ C₀ * ((γ * dyadicPow γ (k + 1)) * γ ^ j) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmul2 hpow_nn) hC₀
        _ = γ * C₀ * dyadicPow γ (k + 1) * γ ^ j := by ring
    have h2 : (((2 * k + 2) * (2 ^ j) ^ 2 : ℕ) : ℚ) ≤
        2 * dyadicPow γ (k + 1) * γ ^ j := by
      have hsq_j := sq_le_dyadicPow_of_four_le (by linarith : 4 ≤ γ) (2 ^ j)
      rw [dyadicPow_two_pow j] at hsq_j
      have hcast : (((2 * k + 2) * (2 ^ j) ^ 2 : ℕ) : ℚ) =
          2 * ((k + 1 : ℕ) : ℚ) * (((2 ^ j) ^ 2 : ℕ) : ℚ) := by push_cast; ring
      rw [hcast]
      have hdk1_nn : 0 ≤ dyadicPow γ (k + 1) := le_trans (by norm_num) hk1_ge1
      have hmul := mul_le_mul hk1_ge_cast hsq_j (Nat.cast_nonneg _) hdk1_nn
      linarith
    linarith
  have hdk1_nn₀ : 0 ≤ dyadicPow γ (k + 1) := le_trans (by norm_num) hk1_ge1
  let C₁ : ℚ := (γ * C₀ + 2) * dyadicPow γ (k + 1)
  have hC₁_nn : 0 ≤ C₁ :=
    mul_nonneg (add_nonneg (mul_nonneg (by linarith) hC₀) (by norm_num)) hdk1_nn₀
  obtain ⟨_, _, htrans_le⟩ :=
    valiantTransCloCost_le_of_gt_four hC₁_nn hγ hmm_bound r
  have hdyad_N : dyadicPow γ N = γ ^ r := by simp [dyadicPow, hN_ne0, r]
  have hN2_le : ((N ^ 2 : ℕ) : ℚ) ≤ dyadicPow γ (k + 1) * dyadicPow γ N := by
    have hsqN := sq_le_dyadicPow_of_four_le (by linarith : 4 ≤ γ) N
    nlinarith [pow_nonneg (by linarith : (0 : ℚ) ≤ γ) r]
  calc
    valiantTransCloCost mmCost r + ((N ^ 2 : ℕ) : ℚ)
      ≤ (4 * C₁ / (γ - 4)) * γ ^ r + dyadicPow γ (k + 1) * dyadicPow γ N := by linarith
    _ = (4 * C₁ / (γ - 4)) * dyadicPow γ N + dyadicPow γ (k + 1) * dyadicPow γ N := by
      rw [hdyad_N]
    _ = C_γ * dyadicPow γ (k + 1) * dyadicPow γ N := by
      have hdiv : 4 * C₁ / (γ - 4) = (4 * (γ * C₀ + 2) / (γ - 4)) * dyadicPow γ (k + 1) := by
        dsimp only [C₁]
        rw [div_mul_eq_mul_div, mul_assoc]
      rw [hdiv]
      dsimp only [C_γ]
      ring

/-- Full end-to-end `Stack` linearizability monitoring algorithm (`stack.tex:263-319`). -/
noncomputable def fullStackMonitor [DecidableEq Id] [DecidableEq P] [DecidableEq V]
    (H : History Id P StackMethod (Option V) (StackRet V)) : Bool :=
  if hne : H.Nonempty then
    let o₀ := Classical.choose hne
    let H_bot := buildHBot o₀.proc H
    let H_match := buildHMatch H_bot
    fastStackReach H_match
  else
    true

/-- Equivalent sub-cubic variant of `fullStackMonitor` running `valiantStackReach H_match`. -/
noncomputable def fullStackMonitorSubcubic [DecidableEq Id] [DecidableEq P] [DecidableEq V]
    (H : History Id P StackMethod (Option V) (StackRet V)) : Bool :=
  if hne : H.Nonempty then
    let o₀ := Classical.choose hne
    let H_bot := buildHBot o₀.proc H
    let H_match := buildHMatch H_bot
    valiantStackReach H_match
  else
    true

theorem fullStackMonitorSubcubic_eq_fullStackMonitor
    [DecidableEq Id] [DecidableEq P] [DecidableEq V]
    (H : History Id P StackMethod (Option V) (StackRet V)) :
    fullStackMonitorSubcubic H = fullStackMonitor H := by
  dsimp only [fullStackMonitorSubcubic, fullStackMonitor]
  split_ifs with hne
  · let o₀ := Classical.choose hne
    let H_bot := buildHBot o₀.proc H
    let H_match := buildHMatch H_bot
    rw [valiantStackReach_eq_stackLin H_match, (lem_5_3_stack_cubic_reachability H_match).1]
  · rfl

/-- **Theorem 5.7 (FPT Linearizability Monitoring for `Stack`)** (`stack.tex:314-319`): for any
well-formed Figure 1 `Stack` history `H` (`n = H.card`, `k = H.procs.card`):
1. `fullStackMonitor H = true` (and `fullStackMonitorSubcubic H = true`) iff `H` is
   order-linearizable against `(stackSpec V).seqSpec` (and iff `H` is point-linearizable under
   `H.NoEndpointTie`);
2. When `H.Nonempty` and `bmmCost d ≤ C₀ * dyadicPow γ d` (`4 < γ ≤ 8`, `C₀ ≥ 0`, representing
   `γ = 2^ω` with `2 < ω ≤ 3`, e.g. `γ = 7` for Strassen), the minimum of the cubic
   (`fastStackReach`) and sub-cubic (`valiantStackReach`) step counts on `H_match` is bounded by
   `C_stack * min (2^{3k} * n^3) (dyadicPow γ (k + 1) * γ^k * dyadicPow γ n)`. -/
theorem thm_5_7_stack_fpt
    [DecidableEq Id] [DecidableEq P] [DecidableEq V]
    {H : History Id P StackMethod (Option V) (StackRet V)}
    (hH : H.WellFormed) (hStack : IsStackHistory H)
    {bmmCost : ℕ → ℚ} {C₀ γ : ℚ} (hC₀ : 0 ≤ C₀) (hγ : 4 < γ) (hγ8 : γ ≤ 8)
    (hbmm : ∀ d : ℕ, bmmCost d ≤ C₀ * dyadicPow γ d) :
    (fullStackMonitor H = true ↔ IsOrderLinearizable (stackSpec V).seqSpec H) ∧
    (fullStackMonitorSubcubic H = true ↔ IsOrderLinearizable (stackSpec V).seqSpec H) ∧
    (H.NoEndpointTie →
      (fullStackMonitor H = true ↔ IsPointLinearizable (stackSpec V).seqSpec H)) ∧
    (∀ hne : H.Nonempty,
      let n := H.card
      let k := H.procs.card
      let o₀ := Classical.choose hne
      let H_match := buildHMatch (buildHBot o₀.proc H)
      let N_m := (frontierGraph H_match).nodes.card
      let cubicCost : ℚ := (cubicStackReachSteps N_m : ℚ)
      let mmCost (m : ℕ) : ℚ := bmmCost (bmmDim H_match.procs.card m) +
        ((2 * H_match.procs.card + 2) * m ^ 2 : ℕ)
      let subcubicCost : ℚ := valiantTransCloCost mmCost (Nat.clog 2 N_m) + (N_m ^ 2 : ℕ)
      let C_γ : ℚ := 4 * (γ * C₀ + 2) / (γ - 4) + 1
      let C_stack : ℚ := max 512 (512 * C_γ)
      min cubicCost subcubicCost ≤
        C_stack * min ((2 ^ (3 * k) * n ^ 3 : ℕ) : ℚ)
          (dyadicPow γ (k + 1) * γ ^ k * dyadicPow γ n)) := by
  have horder : fullStackMonitor H = true ↔ IsOrderLinearizable (stackSpec V).seqSpec H := by
    dsimp only [fullStackMonitor]
    split_ifs with hne
    · let o₀ := Classical.choose hne
      let H_bot := buildHBot o₀.proc H
      let H_match := buildHMatch H_bot
      have hbot_ne : H_bot.Nonempty :=
        Finset.card_pos.mp (by rw [(buildHBot_properties o₀.proc H).2.2.2.1]; omega)
      have hbot_nf := buildHBot_no_fail o₀.proc H
      rw [(lem_5_3_stack_cubic_reachability H_match).2.1,
        ← cor_3_2_orderLinearizable_iff_languageReachable,
        ← (prop_5_6_well_matched_reduction hbot_ne hbot_nf).1,
        ← (prop_5_5_fail_elimination o₀.proc hStack).1]
    · simp only [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      simp [isOrderLinearizable_stackSpec_empty]
  have hsub_order :
      fullStackMonitorSubcubic H = true ↔ IsOrderLinearizable (stackSpec V).seqSpec H := by
    rw [fullStackMonitorSubcubic_eq_fullStackMonitor]
    exact horder
  have hpoint : H.NoEndpointTie →
      (fullStackMonitor H = true ↔ IsPointLinearizable (stackSpec V).seqSpec H) := by
    intro hnotie
    rw [isPointLinearizable_iff_isOrderLinearizable hnotie]
    exact horder
  refine ⟨horder, hsub_order, hpoint, fun hne ↦ ?_⟩
  intro n k o₀ H_match N_m cubicCost mmCost subcubicCost C_γ C_stack
  have ho₀H : o₀ ∈ H := Classical.choose_spec hne
  have hp₀ : o₀.proc ∈ H.procs := Finset.mem_image_of_mem Operation.proc ho₀H
  let H_bot := buildHBot o₀.proc H
  have hbot_props := buildHBot_properties o₀.proc H
  have hmatch_props := buildHMatch_properties H_bot
  have hwf_m : H_match.WellFormed := hmatch_props.1 (hbot_props.2.1 hH)
  have hcard_m : H_match.card = 2 * (n + 1) := by
    rw [hmatch_props.2.2.2.1, hbot_props.2.2.2.1]
  have hprocs_m : H_match.procs.card = k := by
    rw [hmatch_props.2.2.2.2, hbot_props.2.2.2.2 hp₀]
  have hne_m : H_match.Nonempty := Finset.card_pos.mp (by omega)
  have hn_pos : 1 ≤ n := Finset.card_pos.mpr hne
  have hNm_le : N_m ≤ 8 * n * 2 ^ k := by
    have hlem33 := (lem_3_3_frontierGraph_size hwf_m).1
    rw [hcard_m, hprocs_m] at hlem33
    have hpow_k : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    have hpos_pow : 1 ≤ 2 ^ k := Nat.two_pow_pos k
    have hmul : 2 * (n + 1) * 2 ^ (k - 1) ≤ 4 * n * 2 ^ k := by
      have : 2 * (n + 1) ≤ 4 * n := by omega
      calc
        2 * (n + 1) * 2 ^ (k - 1) ≤ (4 * n) * 2 ^ (k - 1) := Nat.mul_le_mul_right _ this
        _ ≤ (4 * n) * 2 ^ k := Nat.mul_le_mul_left _ hpow_k
        _ = 4 * n * 2 ^ k := by ring
    have h1_le : 1 ≤ 4 * n * 2 ^ k := by nlinarith
    calc
      N_m ≤ 1 + 2 * (n + 1) * 2 ^ (k - 1) := hlem33
      _ ≤ 4 * n * 2 ^ k + 4 * n * 2 ^ k := Nat.add_le_add h1_le hmul
      _ = 8 * n * 2 ^ k := by ring
  have hcubic_le : cubicCost ≤ C_stack * ((2 ^ (3 * k) * n ^ 3 : ℕ) : ℚ) := by
    have hcube_nat : N_m ^ 3 ≤ 512 * (2 ^ (3 * k) * n ^ 3) := by
      have hpow3 : (2 ^ k) ^ 3 = 2 ^ (3 * k) := by rw [← Nat.pow_mul, Nat.mul_comm]
      calc
        N_m ^ 3 ≤ (8 * n * 2 ^ k) ^ 3 := Nat.pow_le_pow_left hNm_le 3
        _ = 512 * ((2 ^ k) ^ 3 * n ^ 3) := by ring
        _ = 512 * (2 ^ (3 * k) * n ^ 3) := by rw [hpow3]
    have hcast : cubicCost ≤ 512 * ((2 ^ (3 * k) * n ^ 3 : ℕ) : ℚ) := by
      dsimp only [cubicCost]
      rw [(lem_5_3_stack_cubic_reachability H_match).2.2.2]
      exact_mod_cast hcube_nat
    have h512 : (512 : ℚ) ≤ C_stack := le_max_left 512 (512 * C_γ)
    nlinarith [Nat.cast_nonneg (α := ℚ) (2 ^ (3 * k) * n ^ 3)]
  have hsub_le : subcubicCost ≤
      C_stack * (dyadicPow γ (k + 1) * γ ^ k * dyadicPow γ n) := by
    have hlem54 := (lem_5_4_stack_subcubic_reachability hwf_m hne_m hC₀ hγ hbmm).2
    have hγ1 : (1 : ℚ) ≤ γ := by linarith
    have hCγ_nn : 0 ≤ C_γ := by
      have hden : 0 < γ - 4 := by linarith
      dsimp only [C_γ]
      exact add_nonneg (div_nonneg (by nlinarith) (le_of_lt hden)) (by norm_num)
    have hdyad_Nm : dyadicPow γ N_m ≤ 512 * γ ^ k * dyadicPow γ n := by
      have h1 := dyadicPow_mono hγ1 hNm_le
      have h2 := dyadicPow_mul_le hγ1 (8 * n) (2 ^ k)
      have h3 := dyadicPow_mul_le hγ1 8 n
      rw [dyadicPow_two_pow k] at h2
      have hd8 : dyadicPow γ 8 ≤ 512 := by
        rw [show (8 : ℕ) = 2 ^ 3 from rfl, dyadicPow_two_pow 3]
        calc
          γ ^ 3 ≤ (8 : ℚ) ^ 3 := pow_le_pow_left₀ (by linarith) hγ8 3
          _ = 512 := by norm_num
      have hdn_nn : 0 ≤ dyadicPow γ n := by
        dsimp only [dyadicPow]; split_ifs <;> positivity
      have hpowk_nn : 0 ≤ γ ^ k := pow_nonneg (by linarith) k
      have h3' : dyadicPow γ (8 * n) ≤ 512 * dyadicPow γ n := by nlinarith
      calc
        dyadicPow γ N_m ≤ dyadicPow γ (8 * n * 2 ^ k) := h1
        _ ≤ dyadicPow γ (8 * n) * γ ^ k := h2
        _ ≤ (512 * dyadicPow γ n) * γ ^ k := mul_le_mul_of_nonneg_right h3' hpowk_nn
        _ = 512 * γ ^ k * dyadicPow γ n := by ring
    have hdk1_nn : 0 ≤ dyadicPow γ (k + 1) := by
      dsimp only [dyadicPow]; split_ifs <;> positivity
    have hdn_nn : 0 ≤ dyadicPow γ n := by
      dsimp only [dyadicPow]; split_ifs <;> positivity
    have h512C : 512 * C_γ ≤ C_stack := le_max_right 512 (512 * C_γ)
    have hnn_rhs : 0 ≤ dyadicPow γ (k + 1) * γ ^ k * dyadicPow γ n := by
      have : 0 ≤ γ ^ k := pow_nonneg (by linarith) k
      positivity
    calc
      subcubicCost ≤ C_γ * dyadicPow γ (H_match.procs.card + 1) * dyadicPow γ N_m := hlem54
      _ = C_γ * dyadicPow γ (k + 1) * dyadicPow γ N_m := by rw [hprocs_m]
      _ ≤ C_γ * dyadicPow γ (k + 1) * (512 * γ ^ k * dyadicPow γ n) :=
        mul_le_mul_of_nonneg_left hdyad_Nm (mul_nonneg hCγ_nn hdk1_nn)
      _ = (512 * C_γ) * (dyadicPow γ (k + 1) * γ ^ k * dyadicPow γ n) := by ring
      _ ≤ C_stack * (dyadicPow γ (k + 1) * γ ^ k * dyadicPow γ n) :=
        mul_le_mul_of_nonneg_right h512C hnn_rhs
  rw [mul_min_of_nonneg _ _ (by
    have : (512 : ℚ) ≤ C_stack := le_max_left _ _; linarith)]
  exact min_le_min hcubic_le hsub_le

/-- Concrete non-vacuity witness for **Theorem 5.7** (`prelim.tex:51` `H_stack`): a 2-process
concurrent stack history of 4 overlapping operations (`push(1)_ok` over `[1, 5]` and `pop()_1` over
`[7, 10]` on process `0`, `push(2)_ok` over `[2, 4]` and `pop()_2` over `[6, 9]` on process `1`)
accepted by `fullStackMonitor` and `fullStackMonitorSubcubic` (instantiated with Strassen's BMM
factor `γ = 7 ∈ (4, 8]`). -/
theorem nonvacuous_stack_fpt_witness :
    ∃ H : History ℕ (Fin 2) StackMethod (Option ℕ) (StackRet ℕ),
      H.WellFormed ∧ H.HasPositiveTimes ∧ H.NoEndpointTie ∧ IsStackHistory H ∧
      H.card = 4 ∧ H.procs.card = 2 ∧ ¬ H.IsSequential ∧
      fullStackMonitor H = true ∧
      fullStackMonitorSubcubic H = true ∧
      IsPointLinearizable (stackSpec ℕ).seqSpec H := by
  let o₁ : Operation ℕ (Fin 2) StackMethod (Option ℕ) (StackRet ℕ) :=
    ⟨0, 0, .push, some 1, .ok, 1, 5, by norm_num⟩
  let o₂ : Operation ℕ (Fin 2) StackMethod (Option ℕ) (StackRet ℕ) :=
    ⟨1, 1, .push, some 2, .ok, 2, 4, by norm_num⟩
  let o₃ : Operation ℕ (Fin 2) StackMethod (Option ℕ) (StackRet ℕ) :=
    ⟨2, 1, .pop, none, .val 2, 6, 9, by norm_num⟩
  let o₄ : Operation ℕ (Fin 2) StackMethod (Option ℕ) (StackRet ℕ) :=
    ⟨3, 0, .pop, none, .val 1, 7, 10, by norm_num⟩
  let H : History ℕ (Fin 2) StackMethod (Option ℕ) (StackRet ℕ) := {o₁, o₂, o₃, o₄}
  have hne12 : o₁ ≠ o₂ := fun h ↦ by have := congrArg Operation.id h; simp [o₁, o₂] at this
  have hne13 : o₁ ≠ o₃ := fun h ↦ by have := congrArg Operation.id h; simp [o₁, o₃] at this
  have hne14 : o₁ ≠ o₄ := fun h ↦ by have := congrArg Operation.id h; simp [o₁, o₄] at this
  have hne23 : o₂ ≠ o₃ := fun h ↦ by have := congrArg Operation.id h; simp [o₂, o₃] at this
  have hne24 : o₂ ≠ o₄ := fun h ↦ by have := congrArg Operation.id h; simp [o₂, o₄] at this
  have hne34 : o₃ ≠ o₄ := fun h ↦ by have := congrArg Operation.id h; simp [o₃, o₄] at this
  have hwf : H.WellFormed := by
    refine ⟨fun a ha b hb hid ↦ ?_, fun a ha b hb hne hproc ↦ ?_⟩
    · simp only [H, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;>
        rcases hb with rfl | rfl | rfl | rfl <;>
        first | rfl | (exfalso; simp [o₁, o₂, o₃, o₄] at hid)
    · simp only [H, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;>
        rcases hb with rfl | rfl | rfl | rfl <;>
        first | exact False.elim (hne rfl) | (exfalso; simp [o₁, o₂, o₃, o₄] at hproc; done) |
          (norm_num [happensBefore_iff, o₁, o₂, o₃, o₄])
  have hpos : H.HasPositiveTimes := by
    intro o ho
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at ho
    rcases ho with rfl | rfl | rfl | rfl <;> norm_num [o₁, o₂, o₃, o₄]
  have hnotie : H.NoEndpointTie := by
    intro a ha b hb
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;> norm_num [o₁, o₂, o₃, o₄]
  have hst : IsStackHistory H := by
    rw [isStackHistory_iff]
    intro o ho
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at ho
    rcases ho with rfl | rfl | rfl | rfl <;> (rw [isStackAlpha_iff]; simp [o₁, o₂, o₃, o₄])
  have hlin_ord : IsOrderLinearizable (stackSpec ℕ).seqSpec H := by
    let L : OrderLinearization H :=
      { ops := [o₁, o₂, o₃, o₄]
        nodup := by simp [hne12, hne13, hne14, hne23, hne24, hne34]
        mem_iff := fun x ↦ by simp [H]
        pairwise_not_hb := by
          norm_num [List.pairwise_cons, happensBefore_iff, o₁, o₂, o₃, o₄] }
    refine ⟨L, [], ?_⟩
    change (stackSpec ℕ).lts.MTr [] [mkPush 1, mkPush 2, mkPop 2, mkPop 1] []
    exact .stepL rfl (.stepL rfl (.stepL rfl (.stepL rfl .refl)))
  have hlin_pt : IsPointLinearizable (stackSpec ℕ).seqSpec H :=
    (isPointLinearizable_iff_isOrderLinearizable hnotie).mpr hlin_ord
  have hthm := thm_5_7_stack_fpt hwf hst (bmmCost := fun d ↦ dyadicPow 7 d)
    (C₀ := 1) (γ := 7) (by norm_num) (by norm_num) (by norm_num)
    (fun d ↦ by simp)
  have hmon : fullStackMonitor H = true := hthm.1.mpr hlin_ord
  have hmon_sub : fullStackMonitorSubcubic H = true := hthm.2.1.mpr hlin_ord
  have hnot_seq : ¬ H.IsSequential := by
    rw [History.isSequential_iff_total_happensBefore]
    intro hseq
    rcases hseq o₁ (by simp [H]) o₂ (by simp [H]) with heq | h12 | h21
    · exact hne12 heq
    · norm_num [happensBefore_iff, o₁, o₂] at h12
    · norm_num [happensBefore_iff, o₁, o₂] at h21
  have hprocs_eq : H.procs = {0, 1} := by
    ext p
    rw [History.mem_procs_iff]
    simp only [H, Finset.mem_insert, Finset.mem_singleton]
    rcases p with ⟨_ | _ | n, hn⟩
    · exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨o₁, Or.inl rfl, rfl⟩⟩
    · exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨o₂, Or.inr (Or.inl rfl), rfl⟩⟩
    · omega
  have hcard_H : H.card = 4 := by simp [H, hne12, hne13, hne14, hne23, hne24, hne34]
  refine ⟨H, hwf, hpos, hnotie, hst, hcard_H, ?_, hnot_seq, hmon, hmon_sub, hlin_pt⟩
  rw [hprocs_eq]
  decide

end ComplexityBoundsAndTheorem57

end Papers.arxiv_2509_05586
