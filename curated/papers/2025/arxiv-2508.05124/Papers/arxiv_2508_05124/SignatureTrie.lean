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

public import Papers.arxiv_2508_05124.KirkpatrickReisch
public import Papers.arxiv_2508_05124.PackedBitonic
public import Papers.arxiv_2508_05124.SwarHash
import Mathlib.Tactic.Ring

/-!
# AHNR Signature-Trie Parameters, Chunk-LCP Algebra, and Compressed Trie

Building blocks for Andersson–Hagerup–Nilsson–Raman (1998) Regime 3 signature sorting
(`b > 128 * (sortLog m)^2 * (sortLogLog m)^2`):

* Parameter definitions (`sigD`, `sigP`, `sigS`, `sigW`, `sigTotalBits`, `ahnrThreshold`) and
  asymptotic bounds linking `sigW`, `sigS`, `sigTotalBits`, and `krMediumRounds`.
* MSB-first chunk indexing `chunkAt`, lexicographic comparison lemma `lt_of_chunkAt_lt`, and
  exact XOR-logarithm LCP lemma `chunkSum_xor_log_div_eq`.
* Monotonic-stack compressed signature trie construction (`buildSigTrie`) and `buildSigTrie_spec`.
-/

public section

namespace Papers.arxiv_2508_05124

open Cslib.BitonicSort

/-! ## Regime 3 Parameters and Arithmetic Bounds -/

/-- Threshold `128 * (sortLog m)^2 * (sortLogLog m)^2` separating Kirkpatrick–Reisch (Regime 2)
from AHNR signature sorting (Regime 3). -/
@[expose] def ahnrThreshold (m : ℕ) : ℕ :=
  128 * (sortLog m) ^ 2 * (sortLogLog m) ^ 2

/-- Packed bitonic block exponent `d = ⌊log₂(sortLog m * sortLogLog m)⌋ + 1` so
`B = 2 ^ d` satisfies `sortLog m * sortLogLog m < B ≤ 2 * sortLog m * sortLogLog m`. -/
@[expose] def sigD (m : ℕ) : ℕ :=
  Nat.log 2 (sortLog m * sortLogLog m) + 1

/-- Chunk-count exponent `p = sigD m + 2`, so `q = 2 ^ p = 4 * B` chunks per key. -/
@[expose] def sigP (m : ℕ) : ℕ :=
  sigD m + 2

/-- Chunk bit-width `s = ⌈b / 2 ^ sigP m⌉`. -/
@[expose] def sigS (m b : ℕ) : ℕ :=
  (b + 2 ^ sigP m - 1) / 2 ^ sigP m

/-- Hashed chunk width `w = 3 * (⌊log₂(max (2 ^ sigP m * m) 2)⌋ + 1) + 1` so
`2 * (q * m)^3 ≤ 2 ^ w`. -/
@[expose] def sigW (m : ℕ) : ℕ :=
  3 * (Nat.log 2 (max (2 ^ sigP m * m) 2) + 1) + 1

/-- Total bit-width `2 ^ sigP m * sigW m` of a packed SWAR signature. -/
@[expose] def sigTotalBits (m : ℕ) : ℕ :=
  2 ^ sigP m * sigW m

/-- `sortLogLog m ≤ sortLog m` for all `m`. -/
theorem sortLogLog_le_sortLog (m : ℕ) : sortLogLog m ≤ sortLog m := by
  rw [sortLogLog_eq_log_add_one]
  have hL : 2 ≤ sortLog m := one_le_sortLog m
  have hlt : Nat.log 2 (sortLog m) < sortLog m :=
    Nat.log_lt_of_lt_pow (by omega) Nat.lt_two_pow_self
  omega

/-- `sortLog m ≤ m` for all `m ≥ 2`. -/
theorem sortLog_le_self {m : ℕ} (hm : 2 ≤ m) : sortLog m ≤ m := by
  rw [sortLog_eq_log_add_one]
  have hmax : max m 2 = m := Nat.max_eq_left hm
  rw [hmax]
  have hlt : Nat.log 2 m < m := Nat.log_lt_of_lt_pow (by omega) Nat.lt_two_pow_self
  omega

/-- Bounds on the packed bitonic block exponent `sigD m`. -/
theorem sigD_bounds (m : ℕ) :
    sortLog m * sortLogLog m < 2 ^ sigD m ∧
    2 ^ sigD m ≤ 2 * sortLog m * sortLogLog m ∧
    sigD m ≤ 2 * sortLogLog m := by
  have hL := one_le_sortLog m
  have hLL := one_le_sortLogLog m
  have hgt : sortLog m * sortLogLog m < 2 ^ sigD m :=
    Nat.lt_pow_succ_log_self (by omega) _
  have hle : 2 ^ sigD m ≤ 2 * sortLog m * sortLogLog m := by
    unfold sigD
    rw [Nat.pow_succ, Nat.mul_comm _ 2]
    have hpow := Nat.pow_log_le_self 2 (show sortLog m * sortLogLog m ≠ 0 by nlinarith)
    nlinarith
  have hd : sigD m ≤ 2 * sortLogLog m := by
    unfold sigD
    have h1 : sortLog m < 2 ^ sortLogLog m := Nat.lt_pow_succ_log_self (by omega) _
    have h2 : sortLogLog m < 2 ^ sortLogLog m := Nat.lt_two_pow_self
    have hprod : sortLog m * sortLogLog m < 2 ^ (2 * sortLogLog m) := by
      have hmul := Nat.mul_lt_mul'' h1 h2
      rwa [← Nat.pow_add, ← Nat.two_mul] at hmul
    have hlog := Nat.log_lt_of_lt_pow (show sortLog m * sortLogLog m ≠ 0 by nlinarith) hprod
    omega
  exact ⟨hgt, hle, hd⟩

/-- Bounds on the chunk-count exponent `sigP m` and `q = 2 ^ sigP m`. -/
theorem sigP_bounds (m : ℕ) :
    1 ≤ sigP m ∧ sigP m ≤ 3 * sortLogLog m ∧
    4 * sortLog m * sortLogLog m < 2 ^ sigP m ∧
    2 ^ sigP m ≤ 8 * sortLog m * sortLogLog m := by
  obtain ⟨hgt, hle, hd⟩ := sigD_bounds m
  have hLL := one_le_sortLogLog m
  have hp : 2 ^ sigP m = 4 * 2 ^ sigD m := by
    unfold sigP; rw [Nat.pow_add]; ring
  refine ⟨by unfold sigP; omega, by unfold sigP; omega, ?_, ?_⟩
  · rw [hp]; nlinarith
  · rw [hp]; nlinarith

/-- Bounds on the hashed chunk width `sigW m`, including `2 * (q * m)^3 ≤ 2 ^ sigW m`. -/
theorem sigW_bounds (m : ℕ) :
    1 ≤ sigW m ∧ sigW m ≤ 13 * sortLog m ∧
    2 * (2 ^ sigP m * m) ^ 3 ≤ 2 ^ sigW m := by
  have hL := one_le_sortLog m
  have hLL := one_le_sortLogLog m
  have hLL_le := sortLogLog_le_sortLog m
  obtain ⟨_, hp_le, _, _⟩ := sigP_bounds m
  have hm_lt : max m 2 < 2 ^ sortLog m := Nat.lt_pow_succ_log_self (by omega) _
  have hqm_lt : max (2 ^ sigP m * m) 2 < 2 ^ (4 * sortLog m) := by
    have h1 : 2 ^ sigP m * m < 2 ^ (4 * sortLog m) := by
      calc 2 ^ sigP m * m
          ≤ 2 ^ (3 * sortLogLog m) * max m 2 :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hp_le) (le_max_left _ _)
        _ < 2 ^ (3 * sortLogLog m) * 2 ^ sortLog m :=
            Nat.mul_lt_mul_of_pos_left hm_lt (Nat.two_pow_pos _)
        _ = 2 ^ (3 * sortLogLog m + sortLog m) := (Nat.pow_add _ _ _).symm
        _ ≤ 2 ^ (4 * sortLog m) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 < 2 ^ (4 * sortLog m) := by
      have : 2 ^ 2 ≤ 2 ^ (4 * sortLog m) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact max_lt h1 h2
  have hlog_lt : Nat.log 2 (max (2 ^ sigP m * m) 2) < 4 * sortLog m :=
    Nat.log_lt_of_lt_pow (by omega) hqm_lt
  have hw_le : sigW m ≤ 13 * sortLog m := by
    unfold sigW; omega
  have hcube : 2 * (2 ^ sigP m * m) ^ 3 ≤ 2 ^ sigW m := by
    set e := Nat.log 2 (max (2 ^ sigP m * m) 2) + 1
    have hlt : 2 ^ sigP m * m < 2 ^ e :=
      lt_of_le_of_lt (le_max_left _ _) (Nat.lt_pow_succ_log_self (by omega) _)
    have h3 : (2 ^ sigP m * m) ^ 3 ≤ (2 ^ e) ^ 3 := Nat.pow_le_pow_left (le_of_lt hlt) 3
    have heq : 2 * (2 ^ e) ^ 3 = 2 ^ sigW m := by
      unfold sigW; rw [← Nat.pow_mul, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_comm e 3]
    calc 2 * (2 ^ sigP m * m) ^ 3 ≤ 2 * (2 ^ e) ^ 3 := Nat.mul_le_mul_left 2 h3
      _ = 2 ^ sigW m := heq
  exact ⟨by unfold sigW; omega, hw_le, hcube⟩

/-- Packed signature width `sigTotalBits m` fits inside Regime 2 (`≤ ahnrThreshold m`). -/
theorem sigTotalBits_le_threshold (m : ℕ) :
    sigTotalBits m ≤ ahnrThreshold m := by
  obtain ⟨_, _, _, hq_le⟩ := sigP_bounds m
  obtain ⟨_, hw_le, _⟩ := sigW_bounds m
  have hLL := one_le_sortLogLog m
  unfold sigTotalBits ahnrThreshold
  have h1 : 2 ^ sigP m * sigW m ≤ (8 * sortLog m * sortLogLog m) * (13 * sortLog m) :=
    Nat.mul_le_mul hq_le hw_le
  have h2 : (8 * sortLog m * sortLogLog m) * (13 * sortLog m) =
      104 * (sortLog m) ^ 2 * sortLogLog m := by ring
  have h3 : 104 * (sortLog m) ^ 2 * sortLogLog m ≤
      128 * (sortLog m) ^ 2 * (sortLogLog m) ^ 2 := by
    have : 104 * sortLogLog m ≤ 128 * (sortLogLog m) ^ 2 := by nlinarith
    calc 104 * (sortLog m) ^ 2 * sortLogLog m
        = (sortLog m) ^ 2 * (104 * sortLogLog m) := by ring
      _ ≤ (sortLog m) ^ 2 * (128 * (sortLogLog m) ^ 2) := Nat.mul_le_mul_left _ this
      _ = 128 * (sortLog m) ^ 2 * (sortLogLog m) ^ 2 := by ring
  omega

/-- In Regime 3 (`ahnrThreshold m < b`), `b ≤ q * s` and `1 ≤ sigW m ≤ sigS m b`. -/
theorem sigS_bounds {m b : ℕ} (hb : ahnrThreshold m < b) :
    b ≤ 2 ^ sigP m * sigS m b ∧ sigW m ≤ sigS m b ∧ 1 ≤ sigS m b := by
  have hq_pos : 0 < 2 ^ sigP m := Nat.two_pow_pos _
  have hcov : b ≤ 2 ^ sigP m * sigS m b := by
    unfold sigS
    have hdiv := Nat.div_add_mod (b + 2 ^ sigP m - 1) (2 ^ sigP m)
    have hmod := Nat.mod_lt (b + 2 ^ sigP m - 1) hq_pos
    omega
  have htot : sigTotalBits m ≤ ahnrThreshold m := sigTotalBits_le_threshold m
  have hws_mul : 2 ^ sigP m * sigW m ≤ 2 ^ sigP m * sigS m b := by
    unfold sigTotalBits at htot; omega
  have hws : sigW m ≤ sigS m b := Nat.le_of_mul_le_mul_left hws_mul hq_pos
  have hw1 := (sigW_bounds m).1
  exact ⟨hcov, hws, by omega⟩

/-! ## MSB-First Chunk Algebra and XOR-Logarithm LCP -/

/-- MSB-first `d`-th `s`-bit chunk of `x` among `q` chunks (`0 ≤ d < q`). -/
@[expose] def chunkAt (q s d x : ℕ) : ℕ :=
  (x / 2 ^ ((q - 1 - d) * s)) % 2 ^ s

theorem chunkAt_eq_div_mod (q s d x : ℕ) :
    chunkAt q s d x = (x / 2 ^ ((q - 1 - d) * s)) % 2 ^ s := rfl

/-- Every chunk extracted by `chunkAt` is `< 2 ^ s`. -/
theorem chunkAt_lt (q s d x : ℕ) : chunkAt q s d x < 2 ^ s :=
  Nat.mod_lt _ (Nat.two_pow_pos s)

private theorem chunkSum_lt_of_msb_lt (p step : ℕ) :
    ∀ (f g : ℕ → ℕ) (c0 : ℕ), c0 < 2 ^ p →
      (∀ c < 2 ^ p, f c < 2 ^ step ∧ g c < 2 ^ step) →
      f c0 < g c0 →
      (∀ c, c0 < c → c < 2 ^ p → f c = g c) →
      chunkSum p step f < chunkSum p step g := by
  induction p with
  | zero =>
    intro f g c0 hc0 _ hlt _
    have hc : c0 = 0 := by omega
    subst hc; exact hlt
  | succ p ih =>
    intro f g c0 hc0 hfg hlt heq
    rw [chunkSum_succ, chunkSum_succ]
    by_cases hlo : c0 < 2 ^ p
    · have hhi : chunkSum p step (fun i => f (i + 2 ^ p)) =
          chunkSum p step (fun i => g (i + 2 ^ p)) := by
        refine chunkSum_congr p step _ _ fun i hi => heq (i + 2 ^ p) (by omega) ?_
        rw [Nat.pow_succ]; omega
      have hlo_lt : chunkSum p step f < chunkSum p step g :=
        ih f g c0 hlo (fun c hc => hfg c (by rw [Nat.pow_succ]; omega)) hlt
          (fun c hc1 hc2 => heq c hc1 (by rw [Nat.pow_succ]; omega))
      rw [hhi]; omega
    · have hhi_lt : chunkSum p step (fun i => f (i + 2 ^ p)) <
          chunkSum p step (fun i => g (i + 2 ^ p)) := by
        refine ih (fun i => f (i + 2 ^ p)) (fun i => g (i + 2 ^ p)) (c0 - 2 ^ p)
          (by rw [Nat.pow_succ] at hc0; omega)
          (fun i hi => hfg (i + 2 ^ p) (by rw [Nat.pow_succ]; omega)) ?_ ?_
        · have he : c0 - 2 ^ p + 2 ^ p = c0 := by omega
          rw [he]; exact hlt
        · intro i hi1 hi2
          exact heq (i + 2 ^ p) (by omega) (by rw [Nat.pow_succ]; omega)
      have hlo_f : chunkSum p step f < 2 ^ (2 ^ p * step) :=
        chunkSum_lt p step f (fun c hc => (hfg c (by rw [Nat.pow_succ]; omega)).1)
      have hmul : (chunkSum p step (fun i => f (i + 2 ^ p)) + 1) * 2 ^ (2 ^ p * step) ≤
          chunkSum p step (fun i => g (i + 2 ^ p)) * 2 ^ (2 ^ p * step) :=
        Nat.mul_le_mul_right _ hhi_lt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega

/-- Lexicographic comparison of `< 2 ^ (2 ^ p * s)` keys via MSB-first `chunkAt`. -/
theorem lt_of_chunkAt_lt {p s x y d : ℕ} (hx : x < 2 ^ (2 ^ p * s)) (hy : y < 2 ^ (2 ^ p * s))
    (hd : d < 2 ^ p)
    (heq : ∀ j < d, chunkAt (2 ^ p) s j x = chunkAt (2 ^ p) s j y)
    (hlt : chunkAt (2 ^ p) s d x < chunkAt (2 ^ p) s d y) :
    x < y := by
  rw [eq_chunkSum_of_lt p s x hx, eq_chunkSum_of_lt p s y hy]
  refine chunkSum_lt_of_msb_lt p s _ _ (2 ^ p - 1 - d) (by omega)
    (fun _ _ => ⟨Nat.mod_lt _ (Nat.two_pow_pos s), Nat.mod_lt _ (Nat.two_pow_pos s)⟩) hlt ?_
  intro c hc1 hc2
  have hj : 2 ^ p - 1 - c < d := by omega
  have h := heq (2 ^ p - 1 - c) hj
  have hsub : 2 ^ p - 1 - (2 ^ p - 1 - c) = c := by omega
  simpa [chunkAt, hsub] using h

private theorem chunkSum_div_eq (p w : ℕ) :
    ∀ (f g : ℕ → ℕ) (k : ℕ),
      (∀ c < 2 ^ p, f c < 2 ^ w ∧ g c < 2 ^ w) →
      (∀ c, k ≤ c → c < 2 ^ p → f c = g c) →
      chunkSum p w f / 2 ^ (k * w) = chunkSum p w g / 2 ^ (k * w) := by
  induction p with
  | zero =>
    intro f g k hfg heq
    by_cases hk : k = 0
    · subst hk; simp [chunkSum_zero, heq 0 (Nat.zero_le _) (by omega)]
    · have h1 : f 0 < 2 ^ (k * w) :=
        lt_of_lt_of_le (hfg 0 (by omega)).1
          (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left w (by omega)))
      have h2 : g 0 < 2 ^ (k * w) :=
        lt_of_lt_of_le (hfg 0 (by omega)).2
          (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left w (by omega)))
      simp [chunkSum_zero, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2]
  | succ p ih =>
    intro f g k hfg heq
    rw [chunkSum_succ, chunkSum_succ]
    by_cases hk : k ≤ 2 ^ p
    · have hhi : chunkSum p w (fun i => f (i + 2 ^ p)) =
          chunkSum p w (fun i => g (i + 2 ^ p)) := by
        refine chunkSum_congr p w _ _ fun i hi => heq (i + 2 ^ p) (by omega) ?_
        rw [Nat.pow_succ]; omega
      have hpow : 2 ^ (2 ^ p * w) = 2 ^ ((2 ^ p - k) * w) * 2 ^ (k * w) := by
        rw [← Nat.pow_add, ← Nat.add_mul, Nat.sub_add_cancel hk]
      rw [hpow, ← Nat.mul_assoc, ← Nat.mul_assoc,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), hhi]
      congr 1
      exact ih f g k (fun c hc => hfg c (by rw [Nat.pow_succ]; omega))
        (fun c hc1 hc2 => heq c hc1 (by rw [Nat.pow_succ]; omega))
    · have hlt_f : chunkSum p w f < 2 ^ (2 ^ p * w) :=
        chunkSum_lt p w f (fun c hc => (hfg c (by rw [Nat.pow_succ]; omega)).1)
      have hlt_g : chunkSum p w g < 2 ^ (2 ^ p * w) :=
        chunkSum_lt p w g (fun c hc => (hfg c (by rw [Nat.pow_succ]; omega)).2)
      have hpow : 2 ^ (k * w) = 2 ^ (2 ^ p * w) * 2 ^ ((k - 2 ^ p) * w) := by
        rw [← Nat.pow_add, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt hlt_f, Nat.div_eq_of_lt hlt_g, Nat.zero_add, Nat.zero_add]
      exact ih (fun i => f (i + 2 ^ p)) (fun i => g (i + 2 ^ p)) (k - 2 ^ p)
        (fun i hi => hfg (i + 2 ^ p) (by rw [Nat.pow_succ]; omega))
        (fun i hi1 hi2 => heq (i + 2 ^ p) (by omega) (by rw [Nat.pow_succ]; omega))

private theorem xor_lt_two_pow_of_div_eq {a b K : ℕ} (h : a / 2 ^ K = b / 2 ^ K) :
    a ^^^ b < 2 ^ K := by
  have hmod : (a ^^^ b) % 2 ^ K = a ^^^ b := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < K
    · simp [hi]
    · simp only [decide_eq_false hi, Bool.false_and, Nat.testBit_xor]
      have h1 : a.testBit i = (a / 2 ^ K).testBit (i - K) := by
        rw [Nat.testBit_div_two_pow]; congr 1; omega
      have h2 : b.testBit i = (b / 2 ^ K).testBit (i - K) := by
        rw [Nat.testBit_div_two_pow]; congr 1; omega
      rw [h1, h2, h, Bool.xor_self]
  rw [← hmod]
  exact Nat.mod_lt _ (Nat.two_pow_pos K)

private theorem two_pow_le_xor_of_div_ne {a b K : ℕ} (h : a / 2 ^ K ≠ b / 2 ^ K) :
    2 ^ K ≤ a ^^^ b := by
  have hex : ∃ j, (a / 2 ^ K).testBit j ≠ (b / 2 ^ K).testBit j := by
    by_contra hall
    push Not at hall
    exact h (Nat.eq_of_testBit_eq hall)
  obtain ⟨j, hj⟩ := hex
  have hbit : (a ^^^ b).testBit (j + K) = true := by
    rw [Nat.testBit_xor]
    have h1 : a.testBit (j + K) = (a / 2 ^ K).testBit j := (Nat.testBit_div_two_pow ..).symm
    have h2 : b.testBit (j + K) = (b / 2 ^ K).testBit j := (Nat.testBit_div_two_pow ..).symm
    rw [h1, h2]
    cases ha : (a / 2 ^ K).testBit j <;> cases hb : (b / 2 ^ K).testBit j <;> simp_all
  have hdiv : ((a ^^^ b) / 2 ^ (j + K)) % 2 = 1 := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod] at hbit
    have hne : ((a ^^^ b) / 2 ^ (j + K)) % 2 ≠ 0 := by simpa using hbit
    omega
  have hpos : 1 ≤ (a ^^^ b) / 2 ^ (j + K) := by
    cases hq : (a ^^^ b) / 2 ^ (j + K) with
    | zero => rw [hq] at hdiv; simp at hdiv
    | succ _ => omega
  have hle1 : 2 ^ (j + K) ≤ a ^^^ b := by
    have := Nat.div_add_mod (a ^^^ b) (2 ^ (j + K))
    have : 2 ^ (j + K) * 1 ≤ 2 ^ (j + K) * ((a ^^^ b) / 2 ^ (j + K)) :=
      Nat.mul_le_mul_left _ hpos
    omega
  exact le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left K j)) hle1

/-- Exact XOR-logarithm LCP theorem for packed `w`-bit chunk signatures: if `c0` is the highest
chunk index where `f` and `g` differ, then `Nat.log 2 (chunkSum p w f ^^^ chunkSum p w g) / w = c0`.
-/
theorem chunkSum_xor_log_div_eq {p w c0 : ℕ} {f g : ℕ → ℕ} (hw : 1 ≤ w) (hc0 : c0 < 2 ^ p)
    (hfg : ∀ c < 2 ^ p, f c < 2 ^ w ∧ g c < 2 ^ w)
    (hne : f c0 ≠ g c0)
    (heq : ∀ c, c0 < c → c < 2 ^ p → f c = g c) :
    Nat.log 2 (chunkSum p w f ^^^ chunkSum p w g) / w = c0 := by
  set X := chunkSum p w f
  set Y := chunkSum p w g
  have hdiv_hi : X / 2 ^ ((c0 + 1) * w) = Y / 2 ^ ((c0 + 1) * w) :=
    chunkSum_div_eq p w f g (c0 + 1) hfg (fun c hc1 hc2 => heq c (by omega) hc2)
  have hdiv_lo : X / 2 ^ (c0 * w) ≠ Y / 2 ^ (c0 * w) := by
    intro h
    have h1 := chunkSum_extract p w f (fun c hc => (hfg c hc).1) hc0
    have h2 := chunkSum_extract p w g (fun c hc => (hfg c hc).2) hc0
    exact hne (by rw [← h1, ← h2, h])
  have hlt : X ^^^ Y < 2 ^ ((c0 + 1) * w) := xor_lt_two_pow_of_div_eq hdiv_hi
  have hge : 2 ^ (c0 * w) ≤ X ^^^ Y := two_pow_le_xor_of_div_ne hdiv_lo
  have hpos : X ^^^ Y ≠ 0 := by have := Nat.two_pow_pos (c0 * w); omega
  have hlog_ge : c0 * w ≤ Nat.log 2 (X ^^^ Y) := Nat.le_log_of_pow_le (by omega) hge
  have hlog_lt : Nat.log 2 (X ^^^ Y) < (c0 + 1) * w := Nat.log_lt_of_lt_pow hpos hlt
  have hsub : Nat.log 2 (X ^^^ Y) - c0 * w < w := by
    rw [Nat.add_mul, Nat.one_mul] at hlog_lt; omega
  have hdm : Nat.log 2 (X ^^^ Y) = (Nat.log 2 (X ^^^ Y) - c0 * w) + w * c0 := by
    rw [Nat.mul_comm w c0]; omega
  rw [hdm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hsub, Nat.zero_add]

/-- Existence of a first differing MSB chunk depth between distinct `< 2 ^ (2 ^ p * s)` keys. -/
theorem exists_first_diff_chunk {p s x y : ℕ} (hx : x < 2 ^ (2 ^ p * s))
    (hy : y < 2 ^ (2 ^ p * s)) (hne : x ≠ y) :
    ∃ d < 2 ^ p, (∀ j < d, chunkAt (2 ^ p) s j x = chunkAt (2 ^ p) s j y) ∧
      chunkAt (2 ^ p) s d x ≠ chunkAt (2 ^ p) s d y := by
  have hex : ∃ d < 2 ^ p, chunkAt (2 ^ p) s d x ≠ chunkAt (2 ^ p) s d y := by
    by_contra hall
    push Not at hall
    apply hne
    rw [eq_chunkSum_of_lt p s x hx, eq_chunkSum_of_lt p s y hy]
    refine chunkSum_congr p s _ _ fun c hc => ?_
    have h := hall (2 ^ p - 1 - c) (by omega)
    have hsub : 2 ^ p - 1 - (2 ^ p - 1 - c) = c := by omega
    simpa [chunkAt, hsub] using h
  classical
  let d := Nat.find hex
  have hd := Nat.find_spec hex
  refine ⟨d, hd.1, fun j hj => ?_, hd.2⟩
  by_contra hne_j
  exact Nat.find_min hex hj ⟨by omega, hne_j⟩

/-! ## Monotonic-Stack Compressed Signature Trie -/

private def popStackLoop (q s lcp : ℕ) (stack : List (ℕ × ℕ × ℕ))
    (nextId : ℕ) (leaves : Array (Option ℕ)) (edges : Array (ℕ × (ℕ × ℕ))) :
    CostM (List (ℕ × ℕ × ℕ) × ℕ × Array (Option ℕ) × Array (ℕ × (ℕ × ℕ))) :=
  match stack with
  | (u, du, repU) :: (p, dp, repP) :: rest =>
    if du > lcp then
      if dp ≥ lcp then
        let c := chunkAt q s dp repU
        (popStackLoop q s lcp ((p, dp, repP) :: rest) nextId leaves
          (edges.push (p * 2 ^ s + c, (p, u)))).bind fun out => CostM.charge 4 out
      else
        let w := nextId
        let c := chunkAt q s lcp repU
        CostM.charge 5 ((w, lcp, repU) :: (p, dp, repP) :: rest,
          nextId + 1, leaves.push none, edges.push (w * 2 ^ s + c, (w, u)))
    else
      CostM.charge 1 (stack, nextId, leaves, edges)
  | _ => CostM.charge 1 (stack, nextId, leaves, edges)
termination_by stack.length

private def flushStackLoop (q s : ℕ) (stack : List (ℕ × ℕ × ℕ))
    (edges : Array (ℕ × (ℕ × ℕ))) : CostM (Array (ℕ × (ℕ × ℕ))) :=
  match stack with
  | (u, _, repU) :: (p, dp, repP) :: rest =>
    let c := chunkAt q s dp repU
    (flushStackLoop q s ((p, dp, repP) :: rest)
      (edges.push (p * 2 ^ s + c, (p, u)))).bind fun out => CostM.charge 4 out
  | _ => CostM.charge 1 edges
termination_by stack.length

private def buildTrieLoop (q s w : ℕ) (keyOf : ℕ → ℕ) (ord : Array (ℕ × ℕ)) (t : ℕ)
    (stack : List (ℕ × ℕ × ℕ)) (nextId : ℕ)
    (leaves : Array (Option ℕ)) (edges : Array (ℕ × (ℕ × ℕ))) :
    CostM (List (ℕ × ℕ × ℕ) × ℕ × Array (Option ℕ) × Array (ℕ × (ℕ × ℕ))) :=
  if ht : t < ord.size then
    let prevSig := (ord.getD (t - 1) (0, 0)).1
    let curSig := (ord[t]'ht).1
    let curBid := (ord[t]'ht).2
    let curKey := keyOf curBid
    let lcp := q - 1 - Nat.log 2 (prevSig ^^^ curSig) / w
    (popStackLoop q s lcp stack nextId leaves edges).bind fun (st', nid', lvs', eds') =>
      let leafId := nid'
      (buildTrieLoop q s w keyOf ord (t + 1) ((leafId, q, curKey) :: st') (nid' + 1)
        (lvs'.push (some curBid)) eds').bind fun out => CostM.charge 7 out
  else
    CostM.charge 1 (stack, nextId, leaves, edges)
termination_by ord.size - t

/-- Builds the compressed signature trie of `ord` (pairs `(sig, bid)`) using a linear
monotonic-stack pass over adjacent XOR-logarithm LCP depths.
Returns `(nextId, leaves, edges)` with `nextId ≤ 2 * ord.size` and `edges.size = nextId - 1`. -/
def buildSigTrie (q s w : ℕ) (keyOf : ℕ → ℕ) (ord : Array (ℕ × ℕ)) :
    CostM (ℕ × Array (Option ℕ) × Array (ℕ × (ℕ × ℕ))) :=
  if h0 : ord.size = 0 then
    CostM.charge 1 (1, #[none], #[])
  else
    let b0 := (ord[0]'(Nat.pos_of_ne_zero h0)).2
    let k0 := keyOf b0
    let initStack : List (ℕ × ℕ × ℕ) := [(1, q, k0), (0, 0, k0)]
    let initLeaves : Array (Option ℕ) := #[none, some b0]
    (buildTrieLoop q s w keyOf ord 1 initStack 2 initLeaves #[]).bind fun (st, nid, lvs, eds) =>
      (flushStackLoop q s st eds).bind fun allEds =>
        CostM.charge 3 (nid, lvs, allEds)

private structure TrieInv (q s : ℕ) (keyOf hchunk : ℕ → ℕ) (useNoCol : Prop)
    (curKey : ℕ) (stack : List (ℕ × ℕ × ℕ)) (nextId : ℕ)
    (leaves : Array (Option ℕ)) (edges : Array (ℕ × (ℕ × ℕ)))
    (dep rep : ℕ → ℕ) : Prop where
  lvs_sz : leaves.size = nextId
  nid_ge : 2 ≤ nextId
  dep0 : dep 0 = 0
  st_ne : stack ≠ []
  st_bot : stack.getLast st_ne = (0, 0, rep 0)
  st_sorted : stack.Pairwise (fun a b => b.2.1 < a.2.1)
  st_mem : ∀ f ∈ stack, f.1 < nextId ∧ dep f.1 = f.2.1 ∧ rep f.1 = f.2.2 ∧ f.2.1 ≤ q
  perm : (stack.map Prod.fst ++ edges.toList.map (fun e => e.2.2)).Perm (List.range nextId)
  edge_ok : ∀ e ∈ edges.toList,
    e.2.1 < nextId ∧ e.2.2 < nextId ∧
    dep e.2.1 < dep e.2.2 ∧ dep e.2.2 ≤ q ∧
    e.1 = e.2.1 * 2 ^ s + chunkAt q s (dep e.2.1) (rep e.2.2)
  leaf_dep : ∀ u (hu : u < nextId) b, leaves[u]'(lvs_sz.symm ▸ hu) = some b →
    dep u = q ∧ rep u = keyOf b
  edge_pref : useNoCol → ∀ e ∈ edges.toList,
    ∀ j < dep e.2.1, chunkAt q s j (rep e.2.2) = chunkAt q s j (rep e.2.1)
  st_pref : useNoCol → ∀ f ∈ stack,
    ∀ j < f.2.1, chunkAt q s j f.2.2 = chunkAt q s j curKey
  edge_distinct : useNoCol → ∀ e1 ∈ edges.toList, ∀ e2 ∈ edges.toList,
    e1.2.1 = e2.2.1 → e1.2.2 ≠ e2.2.2 →
    chunkAt q s (dep e1.2.1) (rep e1.2.2) ≠ chunkAt q s (dep e2.2.1) (rep e2.2.2)
  tail_lt : useNoCol → ∀ f ∈ stack.tail, ∀ e ∈ edges.toList,
    e.2.1 = f.1 →
    hchunk (chunkAt q s f.2.1 (rep e.2.2)) < hchunk (chunkAt q s f.2.1 curKey)

private theorem perm_range_move_head {a : ℕ} {l1 l2 : List ℕ} {n : ℕ}
    (h : ((a :: l1) ++ l2).Perm (List.range n)) :
    (l1 ++ (l2 ++ [a])).Perm (List.range n) := by
  refine List.Perm.trans ?_ h
  rw [← List.append_assoc]
  exact List.perm_append_singleton a (l1 ++ l2)

private theorem perm_range_replace_head {a n : ℕ} {l1 l2 : List ℕ}
    (h : ((a :: l1) ++ l2).Perm (List.range n)) :
    ((n :: l1) ++ (l2 ++ [a])).Perm (List.range (n + 1)) := by
  rw [List.range_succ]
  have h1 : ((n :: l1) ++ (l2 ++ [a])).Perm ((l1 ++ (l2 ++ [a])) ++ [n]) :=
    (List.perm_append_singleton n (l1 ++ (l2 ++ [a]))).symm
  exact h1.trans ((perm_range_move_head h).append_right [n])

private theorem popStackLoop_spec (q s lcp : ℕ) (keyOf hchunk : ℕ → ℕ) (useNoCol : Prop)
    (curKey : ℕ) (hlcp : lcp < q) :
    ∀ stack nextId leaves edges dep rep,
      ∀ (inv : TrieInv q s keyOf hchunk useNoCol curKey stack nextId leaves edges dep rep),
      lcp < (stack.head inv.st_ne).2.1 →
      let res := popStackLoop q s lcp stack nextId leaves edges
      ∃ dep' rep', ∃ (inv' : TrieInv q s keyOf hchunk useNoCol curKey
          res.val.1 res.val.2.1 res.val.2.2.1 res.val.2.2.2 dep' rep'),
        res.val.2.1 ≤ nextId + 1 ∧
        res.cost + 4 * res.val.1.length ≤ 4 * stack.length + 5 ∧
        (res.val.1.head inv'.st_ne).2.1 = lcp ∧
        res.val.2.2.1.toList.filterMap id = leaves.toList.filterMap id ∧
        (useNoCol → ∀ e ∈ res.val.2.2.2.toList, e.2.1 = (res.val.1.head inv'.st_ne).1 →
          hchunk (chunkAt q s lcp (rep' e.2.2)) ≤ hchunk (chunkAt q s lcp curKey)) := by
  intro stack
  induction hlen : stack.length generalizing stack with
  | zero =>
    intro nextId leaves edges dep rep inv
    exact absurd (List.eq_nil_of_length_eq_zero hlen) inv.st_ne
  | succ k ih =>
    intro nextId leaves edges dep rep inv hhd_gt
    cases stack with
    | nil => exact absurd rfl inv.st_ne
    | cons top tail =>
      rcases top with ⟨u, du, repU⟩
      cases tail with
      | nil =>
        have hbot := inv.st_bot
        simp only [List.getLast_singleton] at hbot
        have hdu0 : du = 0 := congrArg (fun x => x.2.1) hbot
        simp only [List.head_cons] at hhd_gt
        omega
      | cons par rest =>
        rcases par with ⟨p, dp, repP⟩
        simp only [List.head_cons] at hhd_gt
        have hdu_gt : du > lcp := hhd_gt
        have hpw := List.pairwise_cons.mp inv.st_sorted
        have hdp_lt_du : dp < du := hpw.1 (p, dp, repP) (List.mem_cons_self ..)
        have hu_mem := inv.st_mem (u, du, repU) (List.mem_cons_self ..)
        have hp_mem := inv.st_mem (p, dp, repP)
          (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        by_cases hdp_ge : dp ≥ lcp
        · have hstep : popStackLoop q s lcp ((u, du, repU) :: (p, dp, repP) :: rest)
              nextId leaves edges =
              (popStackLoop q s lcp ((p, dp, repP) :: rest) nextId leaves
                (edges.push (p * 2 ^ s + chunkAt q s dp repU, (p, u)))).bind fun out =>
                  CostM.charge 4 out := by
            conv_lhs => unfold popStackLoop
            simp only [hdu_gt, hdp_ge, ↓reduceIte]
          set edges1 := edges.push (p * 2 ^ s + chunkAt q s dp repU, (p, u))
          have hinv1 : TrieInv q s keyOf hchunk useNoCol curKey
              ((p, dp, repP) :: rest) nextId leaves edges1 dep rep := by
            refine ⟨inv.lvs_sz, inv.nid_ge, inv.dep0, List.cons_ne_nil _ _, ?_, hpw.2,
              fun f hf => inv.st_mem f (List.mem_cons_of_mem _ hf), ?_, ?_, inv.leaf_dep,
              ?_, fun hnc f hf => inv.st_pref hnc f (List.mem_cons_of_mem _ hf), ?_, ?_⟩
            · have hlast := inv.st_bot
              rwa [List.getLast_cons (List.cons_ne_nil _ _)] at hlast
            · simp only [edges1, Array.toList_push, List.map_append, List.map_singleton]
              exact perm_range_move_head (by simpa using inv.perm)
            · intro e he
              rw [Array.toList_push, List.mem_append, List.mem_singleton] at he
              rcases he with he | rfl
              · exact inv.edge_ok e he
              · dsimp only at hu_mem hp_mem ⊢
                exact ⟨hp_mem.1, hu_mem.1, by omega, by omega, by rw [hp_mem.2.1, hu_mem.2.2.1]⟩
            · intro hnc e he j hj
              rw [Array.toList_push, List.mem_append, List.mem_singleton] at he
              rcases he with he | rfl
              · exact inv.edge_pref hnc e he j hj
              · dsimp only at hu_mem hp_mem hj ⊢
                rw [hp_mem.2.1] at hj
                rw [hu_mem.2.2.1, hp_mem.2.2.1,
                  inv.st_pref hnc (u, du, repU) (List.mem_cons_self ..) j (by dsimp only; omega),
                  inv.st_pref hnc (p, dp, repP)
                    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) j hj]
            · intro hnc e1 he1 e2 he2 hpar hne_ch
              rw [Array.toList_push, List.mem_append, List.mem_singleton] at he1 he2
              rcases he1 with he1 | rfl <;> rcases he2 with he2 | rfl
              · exact inv.edge_distinct hnc e1 he1 e2 he2 hpar hne_ch
              · dsimp only at hpar ⊢
                have hlt := inv.tail_lt hnc (p, dp, repP) (List.mem_cons_self ..) e1 he1 hpar
                have heq_c : chunkAt q s dp (rep u) = chunkAt q s dp curKey := by
                  rw [hu_mem.2.2.1]
                  exact inv.st_pref hnc (u, du, repU) (List.mem_cons_self ..) dp hdp_lt_du
                rw [hpar, hp_mem.2.1, heq_c]
                intro hceq; rw [hceq] at hlt; exact lt_irrefl _ hlt
              · dsimp only at hpar ⊢
                have hlt := inv.tail_lt hnc (p, dp, repP) (List.mem_cons_self ..) e2 he2 hpar.symm
                have heq_c : chunkAt q s dp (rep u) = chunkAt q s dp curKey := by
                  rw [hu_mem.2.2.1]
                  exact inv.st_pref hnc (u, du, repU) (List.mem_cons_self ..) dp hdp_lt_du
                rw [← hpar, hp_mem.2.1, heq_c]
                intro hceq; rw [← hceq] at hlt; exact lt_irrefl _ hlt
              · exact absurd rfl hne_ch
            · intro hnc f hf e he hpar
              rw [Array.toList_push, List.mem_append, List.mem_singleton] at he
              rcases he with he | rfl
              · exact inv.tail_lt hnc f (List.mem_cons_of_mem _ hf) e he hpar
              · exfalso
                have hnd : (((u, du, repU) :: (p, dp, repP) :: rest).map Prod.fst ++
                    edges.toList.map (fun e => e.2.2)).Nodup :=
                  inv.perm.nodup_iff.mpr List.nodup_range
                simp only [List.map_cons, List.cons_append, List.nodup_cons] at hnd
                exact hnd.2.1 (List.mem_append_left _ (List.mem_map.mpr ⟨f, hf, hpar.symm⟩))
          by_cases hdp_eq : dp = lcp
          · have hstop : popStackLoop q s lcp ((p, dp, repP) :: rest) nextId leaves edges1 =
                CostM.charge 1 (((p, dp, repP) :: rest), nextId, leaves, edges1) := by
              cases rest with
              | nil => unfold popStackLoop; rfl
              | cons _ _ =>
                conv_lhs => unfold popStackLoop
                simp only [show ¬ dp > lcp by omega, ↓reduceIte]
            dsimp only
            rw [hstep, hstop]
            simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge]
            refine ⟨dep, rep, hinv1, Nat.le_succ _,
              by simp only [List.length_cons] at hlen ⊢; omega, hdp_eq, trivial, ?_⟩
            intro hnc e he hpar
            simp only [List.head_cons] at hpar
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at he
            rcases he with he | rfl
            · have hlt := inv.tail_lt hnc (p, dp, repP) (List.mem_cons_self ..) e he hpar
              rw [← hdp_eq]; exact le_of_lt hlt
            · rw [← hdp_eq, hu_mem.2.2.1,
                inv.st_pref hnc (u, du, repU) (List.mem_cons_self ..) dp hdp_lt_du]
          · have hdp_gt : lcp < dp := by omega
            have hlen' : ((p, dp, repP) :: rest).length = k := by
              simp only [List.length_cons] at hlen ⊢; omega
            obtain ⟨dep', rep', inv', hnid', hcost', hhd', hfm', htop'⟩ :=
              ih ((p, dp, repP) :: rest) hlen' nextId leaves edges1 dep rep hinv1 hdp_gt
            dsimp only
            rw [hstep]
            simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge]
            exact ⟨dep', rep', inv', hnid', by simp only [List.length_cons] at hlen' ⊢; omega,
              hhd', hfm', htop'⟩
        · -- `dp < lcp`: create new internal node `w = nextId` at depth `lcp`.
          have hstep : popStackLoop q s lcp ((u, du, repU) :: (p, dp, repP) :: rest)
              nextId leaves edges =
              CostM.charge 5 (((nextId, lcp, repU) :: (p, dp, repP) :: rest), nextId + 1,
                leaves.push none, edges.push (nextId * 2 ^ s + chunkAt q s lcp repU, (nextId, u)))
              := by
            conv_lhs => unfold popStackLoop
            simp only [hdu_gt, hdp_ge, ↓reduceIte]
          dsimp only
          rw [hstep]
          simp only [CostM.val_charge, CostM.cost_charge]
          let dep' : ℕ → ℕ := fun x => if x = nextId then lcp else dep x
          let rep' : ℕ → ℕ := fun x => if x = nextId then repU else rep x
          have hdep0' : dep' 0 = 0 := by
            have hne : (0 : ℕ) ≠ nextId := by have := inv.nid_ge; omega
            simp [dep', hne, inv.dep0]
          have hrep0' : rep' 0 = rep 0 := by
            have hne : (0 : ℕ) ≠ nextId := by have := inv.nid_ge; omega
            simp [rep', hne]
          have hinv' : TrieInv q s keyOf hchunk useNoCol curKey
              ((nextId, lcp, repU) :: (p, dp, repP) :: rest) (nextId + 1)
              (leaves.push none)
              (edges.push (nextId * 2 ^ s + chunkAt q s lcp repU, (nextId, u))) dep' rep' := by
            refine ⟨by simp [inv.lvs_sz], by have := inv.nid_ge; omega, hdep0',
              List.cons_ne_nil _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · have hlast := inv.st_bot
              rw [List.getLast_cons (List.cons_ne_nil _ _)] at hlast
              rw [List.getLast_cons (List.cons_ne_nil _ _), hlast, hrep0']
            · rw [List.pairwise_cons]
              refine ⟨fun f hf => ?_, hpw.2⟩
              rcases List.mem_cons.mp hf with rfl | hf_r
              · dsimp only; omega
              · have := (List.pairwise_cons.mp hpw.2).1 f hf_r; dsimp only at this ⊢; omega
            · intro f hf
              rcases List.mem_cons.mp hf with rfl | hf_t
              · exact ⟨Nat.lt_succ_self _, by simp [dep'], by simp [rep'], by dsimp only; omega⟩
              · obtain ⟨h1, h2, h3, h4⟩ := inv.st_mem f (List.mem_cons_of_mem _ hf_t)
                have hne : f.1 ≠ nextId := by omega
                exact ⟨by omega, by simp [dep', hne, h2], by simp [rep', hne, h3], h4⟩
            · simp only [Array.toList_push, List.map_append, List.map_singleton]
              exact perm_range_replace_head (by simpa using inv.perm)
            · intro e he
              rw [Array.toList_push, List.mem_append, List.mem_singleton] at he
              rcases he with he | rfl
              · obtain ⟨h1, h2, h3, h4, h5⟩ := inv.edge_ok e he
                have hne1 : e.2.1 ≠ nextId := by omega
                have hne2 : e.2.2 ≠ nextId := by omega
                exact ⟨by omega, by omega, by simp [dep', hne1, hne2, h3],
                  by simp [dep', hne2, h4], by simp [dep', rep', hne1, hne2, h5]⟩
              · have hne_u : u ≠ nextId := by omega
                dsimp only at hu_mem ⊢
                exact ⟨Nat.lt_succ_self _, by omega,
                  by simp [dep', hne_u, hu_mem.2.1, hdu_gt],
                  by simp [dep', hne_u, hu_mem.2.1, hu_mem.2.2.2],
                  by simp [dep', rep', hne_u, hu_mem.2.2.1]⟩
            · intro x hx b hxb
              by_cases hxeq : x = nextId
              · have hget : (leaves.push none)[leaves.size]'(by simp) = none :=
                  Array.getElem_push_eq
                have heq : (leaves.push none)[x]'(by simp [inv.lvs_sz]; omega) =
                    (leaves.push none)[leaves.size]'(by simp) := by
                  congr 1; have := inv.lvs_sz; omega
                rw [heq, hget] at hxb; cases hxb
              · have hxlt : x < nextId := by omega
                rw [Array.getElem_push_lt (by rw [inv.lvs_sz]; exact hxlt)] at hxb
                obtain ⟨hd, hr⟩ := inv.leaf_dep x hxlt b hxb
                exact ⟨by simp [dep', hxeq, hd], by simp [rep', hxeq, hr]⟩
            · intro hnc e he j hj
              rw [Array.toList_push, List.mem_append, List.mem_singleton] at he
              rcases he with he | rfl
              · obtain ⟨h1, h2, _, _, _⟩ := inv.edge_ok e he
                have hne1 : e.2.1 ≠ nextId := by omega
                have hne2 : e.2.2 ≠ nextId := by omega
                simp only [dep', rep', hne1, hne2, ↓reduceIte] at hj ⊢
                exact inv.edge_pref hnc e he j hj
              · have hne_u : u ≠ nextId := by omega
                simp only [dep', rep', hne_u, ↓reduceIte] at hj ⊢
                rw [hu_mem.2.2.1]
            · intro hnc f hf j hj
              rcases List.mem_cons.mp hf with rfl | hf_t
              · exact inv.st_pref hnc (u, du, repU) (List.mem_cons_self ..) j
                  (by dsimp only at hj ⊢; omega)
              · exact inv.st_pref hnc f (List.mem_cons_of_mem _ hf_t) j hj
            · intro hnc e1 he1 e2 he2 hpar hne_ch
              rw [Array.toList_push, List.mem_append, List.mem_singleton] at he1 he2
              rcases he1 with he1 | rfl <;> rcases he2 with he2 | rfl
              · obtain ⟨h11, h12, _, _, _⟩ := inv.edge_ok e1 he1
                obtain ⟨h21, h22, _, _, _⟩ := inv.edge_ok e2 he2
                have hn11 : e1.2.1 ≠ nextId := by omega
                have hn12 : e1.2.2 ≠ nextId := by omega
                have hn21 : e2.2.1 ≠ nextId := by omega
                have hn22 : e2.2.2 ≠ nextId := by omega
                simp only [dep', rep', hn11, hn12, hn21, hn22, ↓reduceIte]
                exact inv.edge_distinct hnc e1 he1 e2 he2 hpar hne_ch
              · exfalso
                have := (inv.edge_ok e1 he1).1
                dsimp only at hpar; omega
              · exfalso
                have := (inv.edge_ok e2 he2).1
                dsimp only at hpar; omega
              · exact absurd rfl hne_ch
            · intro hnc f hf e he hpar
              rw [Array.toList_push, List.mem_append, List.mem_singleton] at he
              rcases he with he | rfl
              · obtain ⟨_, h2, _, _, _⟩ := inv.edge_ok e he
                have hne2 : e.2.2 ≠ nextId := by omega
                simp only [rep', hne2, ↓reduceIte]
                exact inv.tail_lt hnc f hf e he hpar
              · exfalso
                have := (inv.st_mem f (List.mem_cons_of_mem _ hf)).1
                dsimp only at hpar; omega
          refine ⟨dep', rep', hinv', le_rfl,
            by simp only [List.length_cons] at hlen ⊢; omega, rfl, ?_, ?_⟩
          · rw [Array.toList_push, List.filterMap_append]; simp
          · intro hnc e he hpar
            simp only [List.head_cons] at hpar
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at he
            rcases he with he | rfl
            · exfalso
              have := (inv.edge_ok e he).1
              omega
            · have hne_u : u ≠ nextId := by omega
              simp only [rep', hne_u, ↓reduceIte, hu_mem.2.2.1]
              rw [inv.st_pref hnc (u, du, repU) (List.mem_cons_self ..) lcp hdu_gt]

private theorem flushStackLoop_spec (q s : ℕ) (keyOf hchunk : ℕ → ℕ) (useNoCol : Prop)
    (curKey : ℕ) :
    ∀ stack nextId leaves edges dep rep,
      TrieInv q s keyOf hchunk useNoCol curKey stack nextId leaves edges dep rep →
      let res := flushStackLoop q s stack edges
      ∃ _inv' : TrieInv q s keyOf hchunk useNoCol curKey
          [(0, 0, rep 0)] nextId leaves res.val dep rep,
        res.cost ≤ 4 * stack.length + 1 := by
  intro stack
  induction hlen : stack.length generalizing stack with
  | zero =>
    intro nextId leaves edges dep rep inv
    exact absurd (List.eq_nil_of_length_eq_zero hlen) inv.st_ne
  | succ k ih =>
    intro nextId leaves edges dep rep inv
    cases stack with
    | nil => exact absurd rfl inv.st_ne
    | cons top tail =>
      rcases top with ⟨u, du, repU⟩
      cases tail with
      | nil =>
        have hbot := inv.st_bot
        simp only [List.getLast_singleton] at hbot
        rw [hbot] at inv
        unfold flushStackLoop
        simp only [CostM.val_charge, CostM.cost_charge]
        exact ⟨inv, by simp⟩
      | cons par rest =>
        rcases par with ⟨p, dp, repP⟩
        have hpw := List.pairwise_cons.mp inv.st_sorted
        have hdp_lt_du : dp < du := hpw.1 (p, dp, repP) (List.mem_cons_self ..)
        have hu_mem := inv.st_mem (u, du, repU) (List.mem_cons_self ..)
        have hp_mem := inv.st_mem (p, dp, repP)
          (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hstep : flushStackLoop q s ((u, du, repU) :: (p, dp, repP) :: rest) edges =
            (flushStackLoop q s ((p, dp, repP) :: rest)
              (edges.push (p * 2 ^ s + chunkAt q s dp repU, (p, u)))).bind fun out =>
                CostM.charge 4 out := by
          conv_lhs => unfold flushStackLoop
        set edges1 := edges.push (p * 2 ^ s + chunkAt q s dp repU, (p, u))
        have hinv1 : TrieInv q s keyOf hchunk useNoCol curKey
            ((p, dp, repP) :: rest) nextId leaves edges1 dep rep := by
          refine ⟨inv.lvs_sz, inv.nid_ge, inv.dep0, List.cons_ne_nil _ _, ?_, hpw.2,
            fun f hf => inv.st_mem f (List.mem_cons_of_mem _ hf), ?_, ?_, inv.leaf_dep,
            ?_, fun hnc f hf => inv.st_pref hnc f (List.mem_cons_of_mem _ hf), ?_, ?_⟩
          · have hlast := inv.st_bot
            rwa [List.getLast_cons (List.cons_ne_nil _ _)] at hlast
          · simp only [edges1, Array.toList_push, List.map_append, List.map_singleton]
            exact perm_range_move_head (by simpa using inv.perm)
          · intro e he
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at he
            rcases he with he | rfl
            · exact inv.edge_ok e he
            · dsimp only at hu_mem hp_mem ⊢
              exact ⟨hp_mem.1, hu_mem.1, by omega, by omega, by rw [hp_mem.2.1, hu_mem.2.2.1]⟩
          · intro hnc e he j hj
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at he
            rcases he with he | rfl
            · exact inv.edge_pref hnc e he j hj
            · dsimp only at hu_mem hp_mem hj ⊢
              rw [hp_mem.2.1] at hj
              rw [hu_mem.2.2.1, hp_mem.2.2.1,
                inv.st_pref hnc (u, du, repU) (List.mem_cons_self ..) j (by dsimp only; omega),
                inv.st_pref hnc (p, dp, repP)
                  (List.mem_cons_of_mem _ (List.mem_cons_self ..)) j hj]
          · intro hnc e1 he1 e2 he2 hpar hne_ch
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at he1 he2
            rcases he1 with he1 | rfl <;> rcases he2 with he2 | rfl
            · exact inv.edge_distinct hnc e1 he1 e2 he2 hpar hne_ch
            · dsimp only at hpar ⊢
              have hlt := inv.tail_lt hnc (p, dp, repP) (List.mem_cons_self ..) e1 he1 hpar
              have heq_c : chunkAt q s dp (rep u) = chunkAt q s dp curKey := by
                rw [hu_mem.2.2.1]
                exact inv.st_pref hnc (u, du, repU) (List.mem_cons_self ..) dp hdp_lt_du
              rw [hpar, hp_mem.2.1, heq_c]
              intro hceq; rw [hceq] at hlt; exact lt_irrefl _ hlt
            · dsimp only at hpar ⊢
              have hlt := inv.tail_lt hnc (p, dp, repP) (List.mem_cons_self ..) e2 he2 hpar.symm
              have heq_c : chunkAt q s dp (rep u) = chunkAt q s dp curKey := by
                rw [hu_mem.2.2.1]
                exact inv.st_pref hnc (u, du, repU) (List.mem_cons_self ..) dp hdp_lt_du
              rw [← hpar, hp_mem.2.1, heq_c]
              intro hceq; rw [← hceq] at hlt; exact lt_irrefl _ hlt
            · exact absurd rfl hne_ch
          · intro hnc f hf e he hpar
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at he
            rcases he with he | rfl
            · exact inv.tail_lt hnc f (List.mem_cons_of_mem _ hf) e he hpar
            · exfalso
              have hnd : (((u, du, repU) :: (p, dp, repP) :: rest).map Prod.fst ++
                  edges.toList.map (fun e => e.2.2)).Nodup :=
                inv.perm.nodup_iff.mpr List.nodup_range
              simp only [List.map_cons, List.cons_append, List.nodup_cons] at hnd
              exact hnd.2.1 (List.mem_append_left _ (List.mem_map.mpr ⟨f, hf, hpar.symm⟩))
        have hlen' : ((p, dp, repP) :: rest).length = k := by
          simp only [List.length_cons] at hlen ⊢; omega
        obtain ⟨inv', hc'⟩ := ih ((p, dp, repP) :: rest) hlen' nextId leaves edges1 dep rep hinv1
        dsimp only
        rw [hstep]
        simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge]
        exact ⟨inv', by simp only [List.length_cons] at hlen' ⊢; omega⟩

/-- Unconditional and collision-free specification of `buildSigTrie` for `ord.size ≥ 1`. -/
theorem buildSigTrie_spec {p s w : ℕ} (hq : 1 ≤ 2 ^ p)
    (keyOf hchunk : ℕ → ℕ) (useNoCol : Prop) (ord : Array (ℕ × ℕ)) (hord_pos : 1 ≤ ord.size)
    (hlcp_ok : useNoCol → ∀ t (ht : t + 1 < ord.size),
      let k1 := keyOf (ord[t]'(by omega)).2
      let k2 := keyOf (ord[t + 1]'ht).2
      let d := 2 ^ p - 1 - Nat.log 2 ((ord[t]'(by omega)).1 ^^^ (ord[t + 1]'ht).1) / w
      (∀ j < d, chunkAt (2 ^ p) s j k1 = chunkAt (2 ^ p) s j k2) ∧
      hchunk (chunkAt (2 ^ p) s d k1) < hchunk (chunkAt (2 ^ p) s d k2)) :
    let q := 2 ^ p
    let res := buildSigTrie q s w keyOf ord
    let nid := res.val.1
    let lvs := res.val.2.1
    let eds := res.val.2.2
    ∃ (dep rep : ℕ → ℕ) (hlvs : lvs.size = nid),
      2 ≤ nid ∧ nid ≤ 2 * ord.size ∧ dep 0 = 0 ∧
      (0 :: eds.toList.map (fun e => e.2.2)).Perm (List.range nid) ∧
      (∀ e ∈ eds.toList,
        e.2.1 < nid ∧ e.2.2 < nid ∧ dep e.2.1 < dep e.2.2 ∧ dep e.2.2 ≤ q ∧
        e.1 = e.2.1 * 2 ^ s + chunkAt q s (dep e.2.1) (rep e.2.2)) ∧
      (∀ u (hu : u < nid) b, lvs[u]'(hlvs.symm ▸ hu) = some b → dep u = q ∧ rep u = keyOf b) ∧
      lvs.toList.filterMap id = ord.toList.map Prod.snd ∧
      (useNoCol → ∀ e ∈ eds.toList, ∀ j < dep e.2.1,
        chunkAt q s j (rep e.2.2) = chunkAt q s j (rep e.2.1)) ∧
      (useNoCol → ∀ e1 ∈ eds.toList, ∀ e2 ∈ eds.toList,
        e1.2.1 = e2.2.1 → e1.2.2 ≠ e2.2.2 →
        chunkAt q s (dep e1.2.1) (rep e1.2.2) ≠ chunkAt q s (dep e2.2.1) (rep e2.2.2)) ∧
      res.cost ≤ 16 * ord.size + 14 := by
  set q := 2 ^ p
  have hloop : ∀ t (ht_ge : 1 ≤ t) (ht_le : t ≤ ord.size) stack nextId leaves edges dep rep,
      ∀ (inv : TrieInv q s keyOf hchunk useNoCol (keyOf (ord[t - 1]'(by omega)).2)
        stack nextId leaves edges dep rep),
      (stack.head inv.st_ne).2.1 = q →
      leaves.toList.filterMap id = (ord.toList.take t).map Prod.snd →
      let r := buildTrieLoop q s w keyOf ord t stack nextId leaves edges
      ∃ dep' rep', ∃ (inv' : TrieInv q s keyOf hchunk useNoCol
          (keyOf (ord[ord.size - 1]'(by omega)).2)
          r.val.1 r.val.2.1 r.val.2.2.1 r.val.2.2.2 dep' rep'),
        r.val.2.1 ≤ nextId + 2 * (ord.size - t) ∧
        r.val.2.2.1.toList.filterMap id = ord.toList.map Prod.snd ∧
        r.cost + 4 * r.val.1.length ≤ 4 * stack.length + 16 * (ord.size - t) + 1 := by
    intro t
    induction hrem : ord.size - t generalizing t with
    | zero =>
      intro ht_ge ht_le stack nextId leaves edges dep rep inv _ hfm
      have hteq : t = ord.size := by omega
      subst hteq
      dsimp only
      unfold buildTrieLoop
      simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge,
        Nat.mul_zero, Nat.add_zero]
      rw [List.take_of_length_le (by simp)] at hfm
      exact ⟨dep, rep, inv, le_rfl, hfm, by omega⟩
    | succ rem ih =>
      intro ht_ge ht_le stack nextId leaves edges dep rep inv hhd_q hfm
      have ht_lt : t < ord.size := by omega
      have hstep : buildTrieLoop q s w keyOf ord t stack nextId leaves edges =
          let prevSig := (ord.getD (t - 1) (0, 0)).1
          let curSig := (ord[t]'ht_lt).1
          let curBid := (ord[t]'ht_lt).2
          let curKey := keyOf curBid
          let lcp := q - 1 - Nat.log 2 (prevSig ^^^ curSig) / w
          (popStackLoop q s lcp stack nextId leaves edges).bind fun (st', nid', lvs', eds') =>
            (buildTrieLoop q s w keyOf ord (t + 1) ((nid', q, curKey) :: st') (nid' + 1)
              (lvs'.push (some curBid)) eds').bind fun out => CostM.charge 7 out := by
        conv_lhs => unfold buildTrieLoop
        simp only [ht_lt, ↓reduceDIte]
      set prevSig := (ord.getD (t - 1) (0, 0)).1
      set curSig := (ord[t]'ht_lt).1
      set curBid := (ord[t]'ht_lt).2
      set curKey := keyOf curBid
      set lcp := q - 1 - Nat.log 2 (prevSig ^^^ curSig) / w
      have hq_pos : 1 ≤ q := hq
      have hlcp_lt : lcp < q := by
        have hle : lcp ≤ q - 1 := Nat.sub_le _ _
        omega
      obtain ⟨dep1, rep1, inv1, hnid1, hcost1, hhd1, hfm1, htop1⟩ :=
        popStackLoop_spec q s lcp keyOf hchunk useNoCol
          (keyOf (ord[t - 1]'(by omega)).2) hlcp_lt stack nextId leaves edges dep rep inv
          (by rw [hhd_q]; exact hlcp_lt)
      set popRes := popStackLoop q s lcp stack nextId leaves edges
      set st1 := popRes.val.1
      set nid1 := popRes.val.2.1
      set lvs1 := popRes.val.2.2.1
      set eds1 := popRes.val.2.2.2
      have hprev_eq : prevSig = (ord[t - 1]'(by omega)).1 := by
        dsimp only [prevSig]
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
      have hlcp_prop : useNoCol →
          (∀ j < lcp, chunkAt q s j (keyOf (ord[t - 1]'(by omega)).2) = chunkAt q s j curKey) ∧
          hchunk (chunkAt q s lcp (keyOf (ord[t - 1]'(by omega)).2)) <
            hchunk (chunkAt q s lcp curKey) := by
        intro hnc
        have h := hlcp_ok hnc (t - 1) (by omega)
        have ht1 : t - 1 + 1 = t := by omega
        simp only [ht1] at h
        simpa only [lcp, q, curKey, curBid, hprev_eq] using h
      let dep2 : ℕ → ℕ := fun x => if x = nid1 then q else dep1 x
      let rep2 : ℕ → ℕ := fun x => if x = nid1 then curKey else rep1 x
      have hdep2_0 : dep2 0 = 0 := by
        have hne : (0 : ℕ) ≠ nid1 := by have := inv1.nid_ge; omega
        simp [dep2, hne, inv1.dep0]
      have hrep2_0 : rep2 0 = rep1 0 := by
        have hne : (0 : ℕ) ≠ nid1 := by have := inv1.nid_ge; omega
        simp [rep2, hne]
      have hhd1' : (st1.head inv1.st_ne).2.1 = lcp := hhd1
      have hst1_le : ∀ f ∈ st1, f.2.1 ≤ lcp := by
        cases hst : st1 with
        | nil => exact absurd hst inv1.st_ne
        | cons hd tl =>
          intro f hf
          have hhd_eq : hd.2.1 = lcp := by
            have h := hhd1'; simp only [hst, List.head_cons] at h; exact h
          rcases List.mem_cons.mp hf with rfl | htl
          · omega
          · have hpw1 := inv1.st_sorted
            rw [hst, List.pairwise_cons] at hpw1
            have := hpw1.1 f htl; omega
      have hinv2 : TrieInv q s keyOf hchunk useNoCol curKey
          ((nid1, q, curKey) :: st1) (nid1 + 1) (lvs1.push (some curBid)) eds1 dep2 rep2 := by
        refine ⟨by simp [inv1.lvs_sz], by have := inv1.nid_ge; omega, hdep2_0,
          List.cons_ne_nil _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [List.getLast_cons inv1.st_ne, inv1.st_bot, hrep2_0]
        · rw [List.pairwise_cons]
          exact ⟨fun f hf => by have := hst1_le f hf; dsimp only; omega, inv1.st_sorted⟩
        · intro f hf
          rcases List.mem_cons.mp hf with rfl | hf1
          · exact ⟨Nat.lt_succ_self _, by simp [dep2], by simp [rep2], le_rfl⟩
          · obtain ⟨h1, h2, h3, h4⟩ := inv1.st_mem f hf1
            have hne : f.1 ≠ nid1 := by omega
            exact ⟨by omega, by simp [dep2, hne, h2], by simp [rep2, hne, h3], h4⟩
        · simp only [List.map_cons, List.cons_append, List.range_succ]
          exact (List.perm_append_singleton nid1 _).symm.trans (inv1.perm.append_right [nid1])
        · intro e he
          obtain ⟨h1, h2, h3, h4, h5⟩ := inv1.edge_ok e he
          have hne1 : e.2.1 ≠ nid1 := by omega
          have hne2 : e.2.2 ≠ nid1 := by omega
          exact ⟨by omega, by omega, by simp [dep2, hne1, hne2, h3],
            by simp [dep2, hne2, h4], by simp [dep2, rep2, hne1, hne2, h5]⟩
        · intro x hx b hxb
          by_cases hxeq : x = nid1
          · subst hxeq
            have heq : (lvs1.push (some curBid))[nid1]'(by simp [inv1.lvs_sz]) =
                (lvs1.push (some curBid))[lvs1.size]'(by simp) := by
              congr 1; exact inv1.lvs_sz.symm
            rw [heq, Array.getElem_push_eq, Option.some.injEq] at hxb
            subst hxb
            exact ⟨by simp [dep2], by simp [rep2, curKey]⟩
          · have hxlt : x < nid1 := by omega
            rw [Array.getElem_push_lt (by rw [inv1.lvs_sz]; exact hxlt)] at hxb
            obtain ⟨hd, hr⟩ := inv1.leaf_dep x hxlt b hxb
            exact ⟨by simp [dep2, hxeq, hd], by simp [rep2, hxeq, hr]⟩
        · intro hnc e he j hj
          obtain ⟨h1, h2, _, _, _⟩ := inv1.edge_ok e he
          have hne1 : e.2.1 ≠ nid1 := by omega
          have hne2 : e.2.2 ≠ nid1 := by omega
          simp only [dep2, rep2, hne1, hne2, ↓reduceIte] at hj ⊢
          exact inv1.edge_pref hnc e he j hj
        · intro hnc f hf j hj
          rcases List.mem_cons.mp hf with rfl | hf1
          · rfl
          · have hfle : f.2.1 ≤ lcp := hst1_le f hf1
            rw [inv1.st_pref hnc f hf1 j hj, (hlcp_prop hnc).1 j (by omega)]
        · intro hnc e1 he1 e2 he2 hpar hne_ch
          obtain ⟨h11, h12, _, _, _⟩ := inv1.edge_ok e1 he1
          obtain ⟨h21, h22, _, _, _⟩ := inv1.edge_ok e2 he2
          have hn11 : e1.2.1 ≠ nid1 := by omega
          have hn12 : e1.2.2 ≠ nid1 := by omega
          have hn21 : e2.2.1 ≠ nid1 := by omega
          have hn22 : e2.2.2 ≠ nid1 := by omega
          simp only [dep2, rep2, hn11, hn12, hn21, hn22, ↓reduceIte]
          exact inv1.edge_distinct hnc e1 he1 e2 he2 hpar hne_ch
        · intro hnc f hf e he hpar
          obtain ⟨_, h2, _, _, _⟩ := inv1.edge_ok e he
          have hne2 : e.2.2 ≠ nid1 := by omega
          simp only [rep2, hne2, ↓reduceIte]
          simp only [List.tail_cons] at hf
          cases hst : st1 with
          | nil => exact absurd hst inv1.st_ne
          | cons hd tl =>
            rw [hst] at hf
            have hhd_eq : hd.2.1 = lcp := by
              have h := hhd1'; simp only [hst, List.head_cons] at h; exact h
            rcases List.mem_cons.mp hf with hfeq | htl
            · subst hfeq
              have hpar' : e.2.1 = (st1.head inv1.st_ne).1 := by
                simp only [hst, List.head_cons]; exact hpar
              have hle := htop1 hnc e he hpar'
              rw [hhd_eq]
              exact lt_of_le_of_lt hle (hlcp_prop hnc).2
            · have hpw1 := inv1.st_sorted
              rw [hst, List.pairwise_cons] at hpw1
              have hflt : f.2.1 < lcp := by have := hpw1.1 f htl; omega
              have hlt := inv1.tail_lt hnc f (by simpa [hst] using htl) e he hpar
              rwa [(hlcp_prop hnc).1 f.2.1 hflt] at hlt
      have hfm2 : (lvs1.push (some curBid)).toList.filterMap id =
          (ord.toList.take (t + 1)).map Prod.snd := by
        rw [Array.toList_push, List.filterMap_append, hfm1, hfm,
          List.take_succ_eq_append_getElem (by simpa using ht_lt), List.map_append]
        simp [curBid, Array.getElem_toList]
      obtain ⟨dep', rep', inv', hnid', hfm', hcost'⟩ :=
        ih (t + 1) (by omega) (by omega) (by omega) ((nid1, q, curKey) :: st1) (nid1 + 1)
          (lvs1.push (some curBid)) eds1 dep2 rep2 hinv2 rfl hfm2
      dsimp only
      rw [hstep]
      simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge]
      set recRes := buildTrieLoop q s w keyOf ord (t + 1) ((nid1, q, curKey) :: st1) (nid1 + 1)
        (lvs1.push (some curBid)) eds1
      refine ⟨dep', rep', inv', ?_, hfm', ?_⟩
      · omega
      · simp only [List.length_cons] at hcost'
        change popRes.cost + (recRes.cost + 7) + 4 * recRes.val.1.length ≤
          4 * stack.length + 16 * (rem + 1) + 1
        omega
  have h0 : ¬ ord.size = 0 := by omega
  set b0 := (ord[0]'(Nat.pos_of_ne_zero h0)).2
  set k0 := keyOf b0
  let dep0 : ℕ → ℕ := fun u => if u = 1 then q else 0
  let rep0 : ℕ → ℕ := fun _ => k0
  have hinv0 : TrieInv q s keyOf hchunk useNoCol k0 [(1, q, k0), (0, 0, k0)] 2
      #[none, some b0] #[] dep0 rep0 := by
    refine ⟨rfl, le_rfl, rfl, List.cons_ne_nil _ _, rfl, ?_, ?_, ?_,
      fun _ h => by simp at h, ?_, fun _ _ h => by simp at h, ?_,
      fun _ _ h => by simp at h, fun _ _ _ _ h => by simp at h⟩
    · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil, and_true]
      exact ⟨by omega, fun _ h => by cases h⟩
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact ⟨by omega, rfl, rfl, le_rfl⟩
      · exact ⟨by omega, rfl, rfl, Nat.zero_le _⟩
    · change [1, 0].Perm [0, 1]
      exact List.Perm.swap 0 1 []
    · intro u hu b hub
      rcases show u = 0 ∨ u = 1 by omega with rfl | rfl
      · cases hub
      · change some b0 = some b at hub
        rw [Option.some.injEq] at hub
        subst hub
        exact ⟨rfl, rfl⟩
    · intro _ f hf _ _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> rfl
  have hfm0 : (#[none, some b0] : Array (Option ℕ)).toList.filterMap id =
      (ord.toList.take 1).map Prod.snd := by
    rw [List.take_succ_eq_append_getElem (by simp; omega)]
    simp [b0, Array.getElem_toList]
  obtain ⟨dep1, rep1, inv1, hnid1, hfm1, hcost1⟩ :=
    hloop 1 le_rfl hord_pos [(1, q, k0), (0, 0, k0)] 2 #[none, some b0] #[] dep0 rep0 hinv0 rfl hfm0
  set loopRes := buildTrieLoop q s w keyOf ord 1 [(1, q, k0), (0, 0, k0)] 2 #[none, some b0] #[]
  obtain ⟨inv2, hfcost⟩ :=
    flushStackLoop_spec q s keyOf hchunk useNoCol (keyOf (ord[ord.size - 1]'(by omega)).2)
      loopRes.val.1 loopRes.val.2.1 loopRes.val.2.2.1 loopRes.val.2.2.2 dep1 rep1 inv1
  dsimp only
  unfold buildSigTrie
  simp only [h0, ↓reduceDIte, CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge]
  refine ⟨dep1, rep1, inv2.lvs_sz, inv2.nid_ge, ?_, inv2.dep0,
    by simpa using inv2.perm, inv2.edge_ok, inv2.leaf_dep, hfm1, inv2.edge_pref,
    inv2.edge_distinct, ?_⟩
  · change loopRes.val.2.1 ≤ 2 * ord.size; omega
  · simp only [List.length_cons, List.length_nil] at hcost1
    change loopRes.cost + ((flushStackLoop q s loopRes.val.1 loopRes.val.2.2.2).cost + 3) ≤ _
    omega

end Papers.arxiv_2508_05124
