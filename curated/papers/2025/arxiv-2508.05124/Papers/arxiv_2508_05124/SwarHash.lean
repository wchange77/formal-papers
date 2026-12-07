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

public import Papers.arxiv_2508_05124.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring

/-!
# SWAR Word-Parallel Multiply-Shift Signature Hashing

Dietzfelbinger odd-multiplier shift hashing `h_r(v) = (((2 * r + 1) * v) % 2^s) / 2^(s - w)`
evaluated across all `q = 2 ^ p` `s`-bit chunks of a `b`-bit word in parallel via even/odd
zero-carry multiplication and `p`-level SWAR butterfly packing in `O(p)` word-RAM operations
(Andersson–Hagerup–Nilsson–Raman 1998, Section 3).

## Main definitions

* `mulShiftHash`: Dietzfelbinger odd-multiplier shift hash on `s`-bit chunks.
* `chunkSum`: LSB-first binary-tree packing of `2 ^ p` fixed-width chunks.
* `SwarMasks`, `buildSwarMasks`: `O(p^2)` precomputed SWAR even/top/butterfly bitmasks.
* `swarHashAndPack`: `O(p)` word-parallel hash + butterfly-pack signature computation.

## Main results

* `mulShiftHash_collision_card_le`: exact Dietzfelbinger universality bound `≤ 2 ^ (s - w)`.
* `chunkSum_lt`, `chunkSum_extract`, `eq_chunkSum_of_lt`: chunk-sum bijection algebra.
* `swarHashAndPack_spec`: bit-exact equality with `chunkSum` in `≤ 4 * p + 13` word-RAM steps.
-/

public section

namespace Papers.arxiv_2508_05124

private theorem two_pow_eq_two_mul {n : ℕ} (hn : 1 ≤ n) : 2 ^ n = 2 * 2 ^ (n - 1) := by
  rw [← Nat.pow_succ']
  congr 1
  omega

/-- Dietzfelbinger odd-multiplier shift hash `h_r(v) = (((2 * r + 1) * v) % 2^s) / 2^(s - w)`. -/
@[expose] def mulShiftHash (s w r v : ℕ) : ℕ :=
  (((2 * r + 1) * v) % 2 ^ s) / 2 ^ (s - w)

theorem mulShiftHash_lt {s w r v : ℕ} (hw : w ≤ s) : mulShiftHash s w r v < 2 ^ w := by
  unfold mulShiftHash
  apply Nat.div_lt_of_lt_mul
  have h1 : ((2 * r + 1) * v) % 2 ^ s < 2 ^ s := Nat.mod_lt _ (Nat.two_pow_pos s)
  have h2 : 2 ^ (s - w) * 2 ^ w = 2 ^ s := by rw [← Nat.pow_add, Nat.sub_add_cancel hw]
  omega

private theorem exists_pow_two_mul_odd : ∀ n : ℕ, 0 < n → ∃ t d, n = 2 ^ t * d ∧ d % 2 = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hev : n % 2 = 0
    · obtain ⟨t, d, htd, hodd⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨t + 1, d, ?_, hodd⟩
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ t) 2, Nat.mul_assoc, ← htd]
      omega
    · exact ⟨0, n, by simp, by omega⟩

private theorem odd_coprime_two_pow {d : ℕ} (hd : d % 2 = 1) (k : ℕ) : Nat.Coprime d (2 ^ k) := by
  apply Nat.Coprime.pow_right
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hd]
  rfl

/-- Dietzfelbinger universality bound: for any `1 ≤ w ≤ s` and distinct `u ≠ v < 2 ^ s`, at most
`2 ^ (s - w)` odd multipliers `2 * r + 1` (`r : Fin (2 ^ (s - 1))`) collide on `(u, v)`. -/
theorem mulShiftHash_collision_card_le {s w u v : ℕ} (hw1 : 1 ≤ w) (hws : w ≤ s)
    (hu : u < 2 ^ s) (hv : v < 2 ^ s) (huv : u ≠ v) :
    ((Finset.univ : Finset (Fin (2 ^ (s - 1)))).filter fun r =>
      mulShiftHash s w r.val u = mulShiftHash s w r.val v).card ≤ 2 ^ (s - w) := by
  suffices hgt : ∀ u' v' : ℕ, v' < u' → u' < 2 ^ s →
      ((Finset.univ : Finset (Fin (2 ^ (s - 1)))).filter fun r =>
        mulShiftHash s w r.val u' = mulShiftHash s w r.val v').card ≤ 2 ^ (s - w) by
    rcases lt_or_gt_of_ne huv with hlt | hlt
    · have heq : (Finset.univ.filter fun r : Fin (2 ^ (s - 1)) =>
          mulShiftHash s w r.val u = mulShiftHash s w r.val v) =
          (Finset.univ.filter fun r : Fin (2 ^ (s - 1)) =>
            mulShiftHash s w r.val v = mulShiftHash s w r.val u) := by
        ext r; simp [eq_comm]
      rw [heq]; exact hgt v u hlt hv
    · exact hgt u v hlt hu
  intro u' v' hvlt hult
  set Δ := u' - v'
  have hΔ_pos : 0 < Δ := by omega
  have hΔ_lt : Δ < 2 ^ s := by omega
  obtain ⟨t, d, hΔ_eq, hd_odd⟩ := exists_pow_two_mul_odd Δ hΔ_pos
  have ht_lt : t < s := by
    by_contra hge
    have hpow : 2 ^ s ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
    have hd_pos : 1 ≤ d := by omega
    have hmul : 2 ^ t ≤ 2 ^ t * d := Nat.le_mul_of_pos_right _ hd_pos
    omega
  have hdiff_band : ∀ r : Fin (2 ^ (s - 1)),
      mulShiftHash s w r.val u' = mulShiftHash s w r.val v' →
      ((2 * r.val + 1) * Δ) % 2 ^ s < 2 ^ (s - w) ∨
      2 ^ s - 2 ^ (s - w) < ((2 * r.val + 1) * Δ) % 2 ^ s := by
    intro r hcol
    set a := 2 * r.val + 1
    set M := 2 ^ (s - w)
    have hMpos : 0 < M := Nat.two_pow_pos _
    have hX := Nat.div_add_mod ((a * u') % 2 ^ s) M
    have hY := Nat.div_add_mod ((a * v') % 2 ^ s) M
    have hmX := Nat.mod_lt ((a * u') % 2 ^ s) hMpos
    have hmY := Nat.mod_lt ((a * v') % 2 ^ s) hMpos
    have hq : ((a * u') % 2 ^ s) / M = ((a * v') % 2 ^ s) / M := hcol
    rw [hq] at hX
    have hclose1 : (a * u') % 2 ^ s < (a * v') % 2 ^ s + M := by omega
    have hclose2 : (a * v') % 2 ^ s < (a * u') % 2 ^ s + M := by omega
    have hadd : a * u' = a * v' + a * Δ := by rw [← Nat.mul_add]; congr 1; omega
    have hmod_add : (a * u') % 2 ^ s = ((a * v') % 2 ^ s + (a * Δ) % 2 ^ s) % 2 ^ s := by
      rw [hadd, Nat.add_mod]
    have hlt_v : (a * v') % 2 ^ s < 2 ^ s := Nat.mod_lt _ (Nat.two_pow_pos s)
    have hlt_d : (a * Δ) % 2 ^ s < 2 ^ s := Nat.mod_lt _ (Nat.two_pow_pos s)
    by_cases hsum : (a * v') % 2 ^ s + (a * Δ) % 2 ^ s < 2 ^ s
    · rw [Nat.mod_eq_of_lt hsum] at hmod_add
      left; omega
    · have hsub : ((a * v') % 2 ^ s + (a * Δ) % 2 ^ s) % 2 ^ s =
          (a * v') % 2 ^ s + (a * Δ) % 2 ^ s - 2 ^ s := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at hmod_add
      right; omega
  have hmod_fact : ∀ a : ℕ, (a * Δ) % 2 ^ s = 2 ^ t * ((a * d) % 2 ^ (s - t)) := by
    intro a
    have hpow : 2 ^ s = 2 ^ t * 2 ^ (s - t) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    have hmul : a * Δ = 2 ^ t * (a * d) := by rw [hΔ_eq]; ring
    rw [hmul, hpow, Nat.mul_mod_mul_left]
  by_cases hbig : s - w ≤ t
  · have hemp : ((Finset.univ : Finset (Fin (2 ^ (s - 1)))).filter fun r =>
        mulShiftHash s w r.val u' = mulShiftHash s w r.val v') = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r _ hcol
      have hb := hdiff_band r hcol
      rw [hmod_fact] at hb
      set y := ((2 * r.val + 1) * d) % 2 ^ (s - t)
      have h2dvd : 2 ∣ 2 ^ (s - t) := ⟨2 ^ (s - t - 1), two_pow_eq_two_mul (by omega)⟩
      have hy_odd : y % 2 = 1 := by
        dsimp only [y]
        rw [Nat.mod_mod_of_dvd _ h2dvd, Nat.mul_mod, hd_odd]
        omega
      have hy_lt : y < 2 ^ (s - t) := Nat.mod_lt _ (Nat.two_pow_pos _)
      have hy_ge1 : 1 ≤ y := by omega
      have hy_le : y ≤ 2 ^ (s - t) - 1 := by omega
      have hMle : 2 ^ (s - w) ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) hbig
      have hlow : 2 ^ t ≤ 2 ^ t * y := Nat.le_mul_of_pos_right _ hy_ge1
      have hpow_eq : 2 ^ t * 2 ^ (s - t) = 2 ^ s := by
        rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      have hhi : 2 ^ t * y + 2 ^ t ≤ 2 ^ s := by
        have h1 : 2 ^ t * y + 2 ^ t = 2 ^ t * (y + 1) := by ring
        rw [h1, ← hpow_eq]
        exact Nat.mul_le_mul_left _ (by omega)
      rcases hb with h1 | h2 <;> omega
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _
  · set k := s - t
    set e := s - w - t
    have he1 : 1 ≤ e := by omega
    have he_lt_k : e < k := by omega
    have hk2 : 2 ≤ k := by omega
    let φ : Fin (2 ^ (s - 1)) → ℕ × ℕ := fun r =>
      (r.val / 2 ^ (k - 1), (((2 * r.val + 1) * d) % 2 ^ k) / 2)
    let T1 : Finset ℕ := Finset.range (2 ^ t)
    let T2 : Finset ℕ :=
      Finset.range (2 ^ (e - 1)) ∪
        (Finset.range (2 ^ (e - 1))).image (fun z => 2 ^ (k - 1) - 2 ^ (e - 1) + z)
    let S := (Finset.univ : Finset (Fin (2 ^ (s - 1)))).filter fun r =>
      mulShiftHash s w r.val u' = mulShiftHash s w r.val v'
    have hle_ek : 2 ^ (e - 1) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hmaps : ∀ r ∈ S, φ r ∈ T1 ×ˢ T2 := by
      intro r hr
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have hb := hdiff_band r hr
      rw [hmod_fact] at hb
      rw [Finset.mem_product]
      constructor
      · simp only [T1, Finset.mem_range, φ]
        have hs1 : 2 ^ (s - 1) = 2 ^ (k - 1) * 2 ^ t := by
          rw [← Nat.pow_add]; congr 1; omega
        exact Nat.div_lt_of_lt_mul (hs1 ▸ r.isLt)
      · simp only [T2, Finset.mem_union, Finset.mem_range, Finset.mem_image, φ]
        set y := ((2 * r.val + 1) * d) % 2 ^ k
        have hpow_s : 2 ^ s = 2 ^ t * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
        have hpow_m : 2 ^ (s - w) = 2 ^ t * 2 ^ e := by rw [← Nat.pow_add]; congr 1; omega
        have hy_lt : y < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
        have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := two_pow_eq_two_mul (by omega)
        have h2e : 2 ^ e = 2 * 2 ^ (e - 1) := two_pow_eq_two_mul he1
        have hy_band : y < 2 ^ e ∨ 2 ^ k - 2 ^ e < y := by
          rw [hpow_s, hpow_m] at hb
          rcases hb with h1 | h2
          · left; exact Nat.lt_of_mul_lt_mul_left h1
          · right
            have hsub : 2 ^ t * 2 ^ k - 2 ^ t * 2 ^ e = 2 ^ t * (2 ^ k - 2 ^ e) :=
              (Nat.mul_sub _ _ _).symm
            rw [hsub] at h2
            exact Nat.lt_of_mul_lt_mul_left h2
        dsimp only [y] at hy_band hy_lt
        rcases hy_band with h1 | h2
        · left; omega
        · right
          refine ⟨(((2 * r.val + 1) * d) % 2 ^ k) / 2 - (2 ^ (k - 1) - 2 ^ (e - 1)), ?_, ?_⟩ <;>
            omega
    have hinj : Set.InjOn φ S := by
      intro r1 _ r2 _ heq
      have hq : r1.val / 2 ^ (k - 1) = r2.val / 2 ^ (k - 1) := congrArg Prod.fst heq
      have hhalf : (((2 * r1.val + 1) * d) % 2 ^ k) / 2 =
          (((2 * r2.val + 1) * d) % 2 ^ k) / 2 := congrArg Prod.snd heq
      have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := two_pow_eq_two_mul (by omega)
      have h2dvd : 2 ∣ 2 ^ k := ⟨2 ^ (k - 1), h2k⟩
      have hodd1 : (((2 * r1.val + 1) * d) % 2 ^ k) % 2 = 1 := by
        rw [Nat.mod_mod_of_dvd _ h2dvd, Nat.mul_mod, hd_odd]; omega
      have hodd2 : (((2 * r2.val + 1) * d) % 2 ^ k) % 2 = 1 := by
        rw [Nat.mod_mod_of_dvd _ h2dvd, Nat.mul_mod, hd_odd]; omega
      have hmod_eq : ((2 * r1.val + 1) * d) % 2 ^ k = ((2 * r2.val + 1) * d) % 2 ^ k := by omega
      have hmodeq : (2 * r1.val + 1) * d ≡ (2 * r2.val + 1) * d [MOD 2 ^ k] := hmod_eq
      have hcop := odd_coprime_two_pow hd_odd k
      have hcancel := Nat.ModEq.cancel_right_of_coprime hcop.symm hmodeq
      have h2eq : (2 * r1.val) % 2 ^ k = (2 * r2.val) % 2 ^ k := by
        have h1 : (2 * r1.val + 1) % 2 ^ k = (2 * r2.val + 1) % 2 ^ k := hcancel
        have hlt1 : (2 * r1.val) % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
        have hlt2 : (2 * r2.val) % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
        have hev1 : ((2 * r1.val) % 2 ^ k) % 2 = 0 := by
          rw [Nat.mod_mod_of_dvd _ h2dvd]; omega
        have hev2 : ((2 * r2.val) % 2 ^ k) % 2 = 0 := by
          rw [Nat.mod_mod_of_dvd _ h2dvd]; omega
        have h2k_ge2 : 2 ≤ 2 ^ k := by
          have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega); omega
        have ha1 : (2 * r1.val + 1) % 2 ^ k = (2 * r1.val) % 2 ^ k + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ k),
            Nat.mod_eq_of_lt (by omega)]
        have ha2 : (2 * r2.val + 1) % 2 ^ k = (2 * r2.val) % 2 ^ k + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ k),
            Nat.mod_eq_of_lt (by omega)]
        omega
      rw [h2k, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h2eq
      have hrmod : r1.val % 2 ^ (k - 1) = r2.val % 2 ^ (k - 1) := by omega
      ext
      have h1 := Nat.div_add_mod r1.val (2 ^ (k - 1))
      have h2 := Nat.div_add_mod r2.val (2 ^ (k - 1))
      rw [hq, hrmod] at h1
      omega
    have hcard := Finset.card_le_card_of_injOn φ hmaps hinj
    have hT2 : T2.card ≤ 2 ^ e := by
      calc T2.card ≤ (Finset.range (2 ^ (e - 1))).card +
            ((Finset.range (2 ^ (e - 1))).image (fun z => 2 ^ (k - 1) - 2 ^ (e - 1) + z)).card :=
            Finset.card_union_le _ _
        _ ≤ (Finset.range (2 ^ (e - 1))).card + (Finset.range (2 ^ (e - 1))).card :=
            Nat.add_le_add_left Finset.card_image_le _
        _ = 2 ^ (e - 1) + 2 ^ (e - 1) := by rw [Finset.card_range]
        _ = 2 ^ e := by have := two_pow_eq_two_mul he1; omega
    calc S.card ≤ (T1 ×ˢ T2).card := hcard
      _ = T1.card * T2.card := Finset.card_product _ _
      _ = 2 ^ t * T2.card := by rw [Finset.card_range]
      _ ≤ 2 ^ t * 2 ^ e := Nat.mul_le_mul_left _ hT2
      _ = 2 ^ (s - w) := by rw [← Nat.pow_add]; congr 1; omega

/-! ## SWAR Chunk-Sum Algebra & Word-Parallel Butterfly Packing -/

/-- Binary-tree sum of `2 ^ p` chunks of bit-width `step` packed LSB-first. -/
@[expose] def chunkSum : (p step : ℕ) → (ℕ → ℕ) → ℕ
  | 0, _, f => f 0
  | p + 1, step, f =>
    chunkSum p step f + chunkSum p step (fun i => f (i + 2 ^ p)) * 2 ^ (2 ^ p * step)

@[simp] theorem chunkSum_zero (step : ℕ) (f : ℕ → ℕ) : chunkSum 0 step f = f 0 := rfl

theorem chunkSum_succ (p step : ℕ) (f : ℕ → ℕ) :
    chunkSum (p + 1) step f =
      chunkSum p step f + chunkSum p step (fun i => f (i + 2 ^ p)) * 2 ^ (2 ^ p * step) := rfl

theorem chunkSum_congr (p step : ℕ) (f g : ℕ → ℕ) (h : ∀ i < 2 ^ p, f i = g i) :
    chunkSum p step f = chunkSum p step g := by
  induction p generalizing f g with
  | zero => exact h 0 (by omega)
  | succ p ih =>
    simp only [chunkSum]
    rw [ih f g (fun i hi => h i (by rw [Nat.pow_succ]; omega)),
      ih (fun i => f (i + 2 ^ p)) (fun i => g (i + 2 ^ p))
        (fun i hi => h (i + 2 ^ p) (by rw [Nat.pow_succ]; omega))]

theorem chunkSum_lt (p step : ℕ) (f : ℕ → ℕ) (hf : ∀ i < 2 ^ p, f i < 2 ^ step) :
    chunkSum p step f < 2 ^ (2 ^ p * step) := by
  induction p generalizing f with
  | zero => simpa [chunkSum] using hf 0 (by omega)
  | succ p ih =>
    simp only [chunkSum]
    have h1 := ih f (fun i hi => hf i (by rw [Nat.pow_succ]; omega))
    have h2 := ih (fun i => f (i + 2 ^ p))
      (fun i hi => hf (i + 2 ^ p) (by rw [Nat.pow_succ]; omega))
    have hpow : 2 ^ (2 ^ (p + 1) * step) = 2 ^ (2 ^ p * step) * 2 ^ (2 ^ p * step) := by
      rw [← Nat.pow_add, Nat.pow_succ]; congr 1; ring
    rw [hpow]
    have hmul : (chunkSum p step (fun i => f (i + 2 ^ p)) + 1) * 2 ^ (2 ^ p * step) ≤
        2 ^ (2 ^ p * step) * 2 ^ (2 ^ p * step) := Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

theorem chunkSum_extract (p step : ℕ) (f : ℕ → ℕ) (hf : ∀ i < 2 ^ p, f i < 2 ^ step)
    {c : ℕ} (hc : c < 2 ^ p) :
    (chunkSum p step f / 2 ^ (c * step)) % 2 ^ step = f c := by
  induction p generalizing f c with
  | zero =>
    have hc0 : c = 0 := by omega
    subst hc0
    simp only [chunkSum, Nat.zero_mul, Nat.pow_zero, Nat.div_one]
    exact Nat.mod_eq_of_lt (hf 0 (by omega))
  | succ p ih =>
    simp only [chunkSum]
    have hlo_lt := chunkSum_lt p step f (fun i hi => hf i (by rw [Nat.pow_succ]; omega))
    by_cases hcp : c < 2 ^ p
    · have hpow : 2 ^ (2 ^ p * step) = 2 ^ ((2 ^ p - c) * step) * 2 ^ (c * step) := by
        rw [← Nat.pow_add, ← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hcp)]
      have hdiv : (chunkSum p step f +
          chunkSum p step (fun i => f (i + 2 ^ p)) * 2 ^ (2 ^ p * step)) / 2 ^ (c * step) =
          chunkSum p step f / 2 ^ (c * step) +
            chunkSum p step (fun i => f (i + 2 ^ p)) * 2 ^ ((2 ^ p - c) * step) := by
        rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
      have hstep_dvd : 2 ^ step ∣ 2 ^ ((2 ^ p - c) * step) := by
        refine ⟨2 ^ ((2 ^ p - c - 1) * step), ?_⟩
        rw [← Nat.pow_add]
        congr 1
        have hge : 1 ≤ 2 ^ p - c := by omega
        calc (2 ^ p - c) * step = (1 + (2 ^ p - c - 1)) * step := by congr 1; omega
          _ = step + (2 ^ p - c - 1) * step := by rw [Nat.add_mul, Nat.one_mul]
      obtain ⟨q, hq⟩ := hstep_dvd
      rw [hdiv, hq, ← Nat.mul_assoc, Nat.mul_comm (chunkSum p step _), Nat.mul_assoc,
        Nat.add_mul_mod_self_left]
      exact ih f (fun i hi => hf i (by rw [Nat.pow_succ]; omega)) hcp
    · have hge : 2 ^ p ≤ c := by omega
      have hc' : c - 2 ^ p < 2 ^ p := by rw [Nat.pow_succ] at hc; omega
      have hpow : 2 ^ (c * step) = 2 ^ (2 ^ p * step) * 2 ^ ((c - 2 ^ p) * step) := by
        rw [← Nat.pow_add, ← Nat.add_mul, Nat.add_sub_of_le hge]
      rw [hpow, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt hlo_lt, Nat.zero_add]
      have := ih (fun i => f (i + 2 ^ p))
        (fun i hi => hf (i + 2 ^ p) (by rw [Nat.pow_succ]; omega)) hc'
      have hadd : c - 2 ^ p + 2 ^ p = c := by omega
      rwa [hadd] at this

theorem eq_chunkSum_of_lt (p step x : ℕ) (hx : x < 2 ^ (2 ^ p * step)) :
    x = chunkSum p step (fun c => (x / 2 ^ (c * step)) % 2 ^ step) := by
  induction p generalizing x with
  | zero =>
    simp only [chunkSum, Nat.zero_mul, Nat.pow_zero, Nat.div_one, Nat.one_mul] at hx ⊢
    exact (Nat.mod_eq_of_lt hx).symm
  | succ p ih =>
    simp only [chunkSum]
    have hpow : 2 ^ (2 ^ (p + 1) * step) = 2 ^ (2 ^ p * step) * 2 ^ (2 ^ p * step) := by
      rw [← Nat.pow_add, Nat.pow_succ]; congr 1; ring
    have hlo_lt : x % 2 ^ (2 ^ p * step) < 2 ^ (2 ^ p * step) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hhi_lt : x / 2 ^ (2 ^ p * step) < 2 ^ (2 ^ p * step) :=
      Nat.div_lt_of_lt_mul (hpow ▸ hx)
    have hlo_eq := ih (x % 2 ^ (2 ^ p * step)) hlo_lt
    have hhi_eq := ih (x / 2 ^ (2 ^ p * step)) hhi_lt
    have hlo_congr :
        chunkSum p step (fun c => ((x % 2 ^ (2 ^ p * step)) / 2 ^ (c * step)) % 2 ^ step) =
        chunkSum p step (fun c => (x / 2 ^ (c * step)) % 2 ^ step) := by
      refine chunkSum_congr p step _ _ fun c hc => ?_
      have hdm := Nat.div_add_mod x (2 ^ (2 ^ p * step))
      have hpow_c : 2 ^ (2 ^ p * step) = 2 ^ ((2 ^ p - c) * step) * 2 ^ (c * step) := by
        rw [← Nat.pow_add, ← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hc)]
      have hstep_dvd : 2 ^ step ∣ 2 ^ ((2 ^ p - c) * step) := by
        refine ⟨2 ^ ((2 ^ p - c - 1) * step), ?_⟩
        rw [← Nat.pow_add]; congr 1
        have hge : 1 ≤ 2 ^ p - c := by omega
        calc (2 ^ p - c) * step = (1 + (2 ^ p - c - 1)) * step := by congr 1; omega
          _ = step + (2 ^ p - c - 1) * step := by rw [Nat.add_mul, Nat.one_mul]
      obtain ⟨q, hq⟩ := hstep_dvd
      have hdiv : x / 2 ^ (c * step) =
          (x % 2 ^ (2 ^ p * step)) / 2 ^ (c * step) +
            2 ^ step * (q * (x / 2 ^ (2 ^ p * step))) := by
        have hterm : 2 ^ (2 ^ p * step) * (x / 2 ^ (2 ^ p * step)) =
            (2 ^ step * (q * (x / 2 ^ (2 ^ p * step)))) * 2 ^ (c * step) := by
          rw [hpow_c, hq]; ring
        conv_lhs => rw [← hdm, Nat.add_comm, hterm]
        rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
      rw [hdiv, Nat.add_mul_mod_self_left]
    have hhi_congr : chunkSum p step
          (fun c => ((x / 2 ^ (2 ^ p * step)) / 2 ^ (c * step)) % 2 ^ step) =
        chunkSum p step (fun c => (x / 2 ^ ((c + 2 ^ p) * step)) % 2 ^ step) := by
      refine chunkSum_congr p step _ _ fun c _ => ?_
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, ← Nat.add_mul, Nat.add_comm (2 ^ p) c]
    rw [← hlo_congr, ← hhi_congr, ← hlo_eq, ← hhi_eq, Nat.mul_comm _ (2 ^ (2 ^ p * step)),
      Nat.add_comm]
    exact (Nat.div_add_mod x (2 ^ (2 ^ p * step))).symm

private theorem land_add_mul_two_pow {K A B M N : ℕ} (hA : A < 2 ^ K) (hM : M < 2 ^ K) :
    (A + B * 2 ^ K) &&& (M + N * 2 ^ K) = (A &&& M) + (B &&& N) * 2 ^ K := by
  have hAM : A &&& M < 2 ^ K := Nat.and_lt_two_pow A hM
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have htb : ∀ X Y : ℕ, X < 2 ^ K →
      (X + Y * 2 ^ K).testBit i = if i < K then X.testBit i else Y.testBit (i - K) := by
    intro X Y hX
    rw [Nat.mul_comm Y (2 ^ K), Nat.add_comm, Nat.testBit_two_pow_mul_add _ hX]
  rw [htb A B hA, htb M N hM, htb (A &&& M) (B &&& N) hAM]
  split_ifs <;> simp [Nat.testBit_and]

private theorem lor_add_mul_two_pow {K A B M N : ℕ} (hA : A < 2 ^ K) (hM : M < 2 ^ K) :
    (A + B * 2 ^ K) ||| (M + N * 2 ^ K) = (A ||| M) + (B ||| N) * 2 ^ K := by
  have hAM : A ||| M < 2 ^ K := Nat.or_lt_two_pow hA hM
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  have htb : ∀ X Y : ℕ, X < 2 ^ K →
      (X + Y * 2 ^ K).testBit i = if i < K then X.testBit i else Y.testBit (i - K) := by
    intro X Y hX
    rw [Nat.mul_comm Y (2 ^ K), Nat.add_comm, Nat.testBit_two_pow_mul_add _ hX]
  rw [htb A B hA, htb M N hM, htb (A ||| M) (B ||| N) hAM]
  split_ifs <;> simp [Nat.testBit_or]

private theorem land_two_pow_sub_one (x k : ℕ) : x &&& (2 ^ k - 1) = x % 2 ^ k :=
  Nat.and_two_pow_sub_one_eq_mod x k

/-- SWAR constant-mask doubler: repeats a `w`-bit block mask `2 ^ k` times at stride `stride`
in `2 * k + 1` word-RAM shift-and-add steps. -/
def swarRepeatMask (k stride baseMask : ℕ) : CostM ℕ :=
  match k with
  | 0 => CostM.charge 1 baseMask
  | k' + 1 =>
    (swarRepeatMask k' stride baseMask).bind fun m =>
      CostM.charge 2 (m + m * 2 ^ (2 ^ k' * stride))

private theorem swarRepeatMask_spec (k stride baseMask : ℕ) :
    let res := swarRepeatMask k stride baseMask
    res.val = chunkSum k stride (fun _ => baseMask) ∧
    res.cost = 2 * k + 1 := by
  induction k with
  | zero => simp [swarRepeatMask, chunkSum]
  | succ k ih =>
    simp only [swarRepeatMask, CostM.val_bind, CostM.cost_bind, CostM.val_charge,
      CostM.cost_charge, chunkSum]
    rw [ih.1, ih.2]
    exact ⟨rfl, by omega⟩

private theorem chunkSum_and_const (k stride baseMask : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i < 2 ^ k, f i < 2 ^ stride) (hm : baseMask < 2 ^ stride) :
    chunkSum k stride f &&& chunkSum k stride (fun _ => baseMask) =
      chunkSum k stride (fun i => f i &&& baseMask) := by
  induction k generalizing f with
  | zero => simp [chunkSum]
  | succ k ih =>
    simp only [chunkSum]
    have h1 := chunkSum_lt k stride f (fun i hi => hf i (by rw [Nat.pow_succ]; omega))
    have h2 := chunkSum_lt k stride (fun _ => baseMask) (fun _ _ => hm)
    rw [land_add_mul_two_pow h1 h2, ih f (fun i hi => hf i (by rw [Nat.pow_succ]; omega)),
      ih (fun i => f (i + 2 ^ k)) (fun i hi => hf (i + 2 ^ k) (by rw [Nat.pow_succ]; omega))]

private theorem chunkSum_or (k stride : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ i < 2 ^ k, f i < 2 ^ stride) (hg : ∀ i < 2 ^ k, g i < 2 ^ stride) :
    chunkSum k stride f ||| chunkSum k stride g = chunkSum k stride (fun i => f i ||| g i) := by
  induction k generalizing f g with
  | zero => simp [chunkSum]
  | succ k ih =>
    simp only [chunkSum]
    have h1 := chunkSum_lt k stride f (fun i hi => hf i (by rw [Nat.pow_succ]; omega))
    have h2 := chunkSum_lt k stride g (fun i hi => hg i (by rw [Nat.pow_succ]; omega))
    rw [lor_add_mul_two_pow h1 h2,
      ih f g (fun i hi => hf i (by rw [Nat.pow_succ]; omega))
        (fun i hi => hg i (by rw [Nat.pow_succ]; omega)),
      ih (fun i => f (i + 2 ^ k)) (fun i => g (i + 2 ^ k))
        (fun i hi => hf (i + 2 ^ k) (by rw [Nat.pow_succ]; omega))
        (fun i hi => hg (i + 2 ^ k) (by rw [Nat.pow_succ]; omega))]

private theorem chunkSum_mul_const (k stride a : ℕ) (f : ℕ → ℕ) :
    chunkSum k stride f * a = chunkSum k stride (fun i => f i * a) := by
  induction k generalizing f with
  | zero => simp [chunkSum]
  | succ k ih =>
    simp only [chunkSum, Nat.add_mul]
    rw [ih f, ← ih (fun i => f (i + 2 ^ k))]
    ring

private theorem chunkSum_div_exact (k stride sh : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i < 2 ^ k, f i < 2 ^ stride) (hdvd : ∀ i < 2 ^ k, 2 ^ sh ∣ f i) :
    chunkSum k stride f / 2 ^ sh = chunkSum k stride (fun i => f i / 2 ^ sh) := by
  induction k generalizing f with
  | zero => simp [chunkSum]
  | succ k ih =>
    simp only [chunkSum]
    have h1 := ih f (fun i hi => hf i (by rw [Nat.pow_succ]; omega))
      (fun i hi => hdvd i (by rw [Nat.pow_succ]; omega))
    have h2 := ih (fun i => f (i + 2 ^ k))
      (fun i hi => hf (i + 2 ^ k) (by rw [Nat.pow_succ]; omega))
      (fun i hi => hdvd (i + 2 ^ k) (by rw [Nat.pow_succ]; omega))
    have hdvd_hi : 2 ^ sh ∣ chunkSum k stride (fun i => f (i + 2 ^ k)) := by
      have hgen : ∀ q (g : ℕ → ℕ), (∀ i < 2 ^ q, 2 ^ sh ∣ g i) →
          2 ^ sh ∣ chunkSum q stride g := by
        intro q
        induction q with
        | zero => intro g hg; exact hg 0 (by omega)
        | succ q ihq =>
          intro g hg
          simp only [chunkSum]
          exact Nat.dvd_add (ihq g (fun i hi => hg i (by rw [Nat.pow_succ]; omega)))
            (dvd_mul_of_dvd_left
              (ihq (fun i => g (i + 2 ^ q))
                (fun i hi => hg (i + 2 ^ q) (by rw [Nat.pow_succ]; omega))) _)
      exact hgen k _ (fun i hi => hdvd (i + 2 ^ k) (by rw [Nat.pow_succ]; omega))
    obtain ⟨q, hq⟩ := hdvd_hi
    have hre : 2 ^ sh * q * 2 ^ (2 ^ k * stride) = (q * 2 ^ (2 ^ k * stride)) * 2 ^ sh := by ring
    rw [hq, hre, Nat.add_mul_div_right _ _ (Nat.two_pow_pos sh), h1]
    rw [hq, Nat.mul_div_right _ (Nat.two_pow_pos sh)] at h2
    rw [h2]

private theorem chunkSum_pair (k stride : ℕ) (f : ℕ → ℕ) :
    chunkSum (k + 1) stride f =
      chunkSum k (2 * stride) (fun j => f (2 * j) + f (2 * j + 1) * 2 ^ stride) := by
  induction k generalizing f with
  | zero =>
    simp only [chunkSum, Nat.pow_zero, Nat.one_mul, Nat.mul_zero, Nat.zero_add]
  | succ k ih =>
    have hL : chunkSum (k + 2) stride f =
        chunkSum (k + 1) stride f +
          chunkSum (k + 1) stride (fun i => f (i + 2 ^ (k + 1))) *
            2 ^ (2 ^ (k + 1) * stride) := rfl
    rw [hL, ih f, ih (fun i => f (i + 2 ^ (k + 1)))]
    have hR : chunkSum (k + 1) (2 * stride) (fun j => f (2 * j) + f (2 * j + 1) * 2 ^ stride) =
        chunkSum k (2 * stride) (fun j => f (2 * j) + f (2 * j + 1) * 2 ^ stride) +
          chunkSum k (2 * stride)
            (fun j => f (2 * (j + 2 ^ k)) + f (2 * (j + 2 ^ k) + 1) * 2 ^ stride) *
            2 ^ (2 ^ k * (2 * stride)) := rfl
    rw [hR]
    have hpow : 2 ^ (2 ^ (k + 1) * stride) = 2 ^ (2 ^ k * (2 * stride)) := by
      congr 1; rw [Nat.pow_succ]; ring
    rw [hpow]
    congr 1; congr 1
    refine chunkSum_congr k (2 * stride) _ _ fun j _ => ?_
    have e1 : 2 * j + 2 ^ (k + 1) = 2 * (j + 2 ^ k) := by rw [Nat.pow_succ]; ring
    have e2 : 2 * j + 1 + 2 ^ (k + 1) = 2 * (j + 2 ^ k) + 1 := by rw [Nat.pow_succ]; ring
    rw [e1, e2]

/-- Precomputed SWAR masks for `q = 2 ^ p` (`p ≥ 1`) chunks of width `s` hashed to `w` bits. -/
structure SwarMasks where
  /-- Mask selecting even-indexed `s`-bit chunks (stride `2 * s`). -/
  evenMask : ℕ
  /-- Mask selecting the top `w` bits `[s - w, s)` of each even `2 * s`-bit slot. -/
  topMask : ℕ
  /-- `p` butterfly masks: at level `k`, selects even `2^k * w`-bit fields at stride `2^(k+1)*s`. -/
  bfEven : Array ℕ
  /-- `p` butterfly masks: at level `k`, selects odd `2^k * w`-bit fields at stride `2^(k+1)*s`. -/
  bfOdd : Array ℕ

private def buildBfMasksLoop (p s w k : ℕ) (ev od : Array ℕ) : CostM (Array ℕ × Array ℕ) :=
  if k < p then
    let width := 2 ^ k * w
    let stride := 2 ^ (k + 1) * s
    let baseE := 2 ^ width - 1
    let baseO := baseE * 2 ^ (2 ^ k * s)
    (swarRepeatMask (p - 1 - k) stride baseE).bind fun mE =>
      (swarRepeatMask (p - 1 - k) stride baseO).bind fun mO =>
        (buildBfMasksLoop p s w (k + 1) (ev.push mE) (od.push mO)).bind fun ans =>
          CostM.charge 4 ans
  else
    CostM.charge 1 (ev, od)
termination_by p - k

/-- Precompute all SWAR masks for `q = 2 ^ p` (`p ≥ 1`), chunk width `s`, hash width `w` in
`O(p^2)` word-RAM operations (`O((log log m)^2)` total, independent of `m` and `b`). -/
def buildSwarMasks (p s w : ℕ) : CostM SwarMasks :=
  (swarRepeatMask (p - 1) (2 * s) (2 ^ s - 1)).bind fun evM =>
    (swarRepeatMask (p - 1) (2 * s) ((2 ^ w - 1) * 2 ^ (s - w))).bind fun topM =>
      (buildBfMasksLoop p s w 0 #[] #[]).bind fun (bfE, bfO) =>
        CostM.charge 2 ⟨evM, topM, bfE, bfO⟩

private def butterflyPackLoop (p s w k cur : ℕ) (masks : SwarMasks) : CostM ℕ :=
  if k < p then
    let e := cur &&& masks.bfEven.getD k 0
    let o := (cur &&& masks.bfOdd.getD k 0) >>> (2 ^ k * (s - w))
    (butterflyPackLoop p s w (k + 1) (e ||| o) masks).bind fun ans => CostM.charge 4 ans
  else
    CostM.charge 1 cur
termination_by p - k

/-- Word-parallel SWAR signature computation on a single `b`-bit key `x < 2 ^ (2 ^ p * s)` using
odd multiplier `a = 2 * r + 1`: hashes all `2 ^ p` chunks in parallel with 2 multiplications and
packs the `2 ^ p` `w`-bit hashes via `p` butterfly steps in `O(p) = O(log log m)` word-RAM ops. -/
def swarHashAndPack (p s w r x : ℕ) (masks : SwarMasks) : CostM ℕ :=
  let a := 2 * r + 1
  let xe := x &&& masks.evenMask
  let xo := (x >>> s) &&& masks.evenMask
  let he := ((xe * a) &&& masks.topMask) >>> (s - w)
  let ho := (((xo * a) &&& masks.topMask) >>> (s - w)) <<< s
  (butterflyPackLoop p s w 0 (he ||| ho) masks).bind fun ans => CostM.charge 12 ans

private theorem buildBfMasksLoop_spec (p s w : ℕ) :
    ∀ k ev od, k ≤ p → (hev : ev.size = k) → (hod : od.size = k) →
      (∀ t (ht : t < k),
        ev[t]'(hev.symm ▸ ht) =
          chunkSum (p - 1 - t) (2 ^ (t + 1) * s) (fun _ => 2 ^ (2 ^ t * w) - 1) ∧
        od[t]'(hod.symm ▸ ht) =
          chunkSum (p - 1 - t) (2 ^ (t + 1) * s)
            (fun _ => (2 ^ (2 ^ t * w) - 1) * 2 ^ (2 ^ t * s))) →
      let res := buildBfMasksLoop p s w k ev od
      res.val.1.size = p ∧ res.val.2.size = p ∧
      (∀ t, t < p →
        res.val.1.getD t 0 =
          chunkSum (p - 1 - t) (2 ^ (t + 1) * s) (fun _ => 2 ^ (2 ^ t * w) - 1) ∧
        res.val.2.getD t 0 =
          chunkSum (p - 1 - t) (2 ^ (t + 1) * s)
            (fun _ => (2 ^ (2 ^ t * w) - 1) * 2 ^ (2 ^ t * s))) ∧
      res.cost ≤ (p - k) * (4 * p + 6) + 1 := by
  intro k
  induction hrem : p - k generalizing k with
  | zero =>
    intro ev od hk hev hod hprev
    have hkp : k = p := by omega
    subst hkp
    unfold buildBfMasksLoop
    simp only [lt_irrefl, ↓reduceIte, CostM.val_charge, CostM.cost_charge]
    refine ⟨hev, hod, fun t ht => ?_, by omega⟩
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some,
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hprev t ht
  | succ rem ih =>
    intro ev od hk hev hod hprev
    have hlt : k < p := by omega
    have hbody : buildBfMasksLoop p s w k ev od =
        (swarRepeatMask (p - 1 - k) (2 ^ (k + 1) * s) (2 ^ (2 ^ k * w) - 1)).bind fun mE =>
          (swarRepeatMask (p - 1 - k) (2 ^ (k + 1) * s)
              ((2 ^ (2 ^ k * w) - 1) * 2 ^ (2 ^ k * s))).bind fun mO =>
            (buildBfMasksLoop p s w (k + 1) (ev.push mE) (od.push mO)).bind fun ans =>
              CostM.charge 4 ans := by
      conv_lhs => unfold buildBfMasksLoop
      simp only [hlt, ↓reduceIte]
    dsimp only; rw [hbody]
    simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge]
    obtain ⟨hmE, hcE⟩ := swarRepeatMask_spec (p - 1 - k) (2 ^ (k + 1) * s) (2 ^ (2 ^ k * w) - 1)
    obtain ⟨hmO, hcO⟩ :=
      swarRepeatMask_spec (p - 1 - k) (2 ^ (k + 1) * s) ((2 ^ (2 ^ k * w) - 1) * 2 ^ (2 ^ k * s))
    set mE := (swarRepeatMask (p - 1 - k) (2 ^ (k + 1) * s) (2 ^ (2 ^ k * w) - 1)).val
    set mO := (swarRepeatMask (p - 1 - k) (2 ^ (k + 1) * s)
      ((2 ^ (2 ^ k * w) - 1) * 2 ^ (2 ^ k * s))).val
    obtain ⟨r1, r2, r3, r4⟩ := ih (k + 1) (by omega)
      (ev.push mE) (od.push mO)
      (by omega) (by simp [hev]) (by simp [hod]) (fun t ht => by
        by_cases htk : t < k
        · rw [Array.getElem_push_lt (by omega), Array.getElem_push_lt (by omega)]
          exact hprev t htk
        · have heq : t = k := by omega
          subst heq
          have e1 : (ev.push mE)[t]'(by simp [hev]) = mE := by
            simpa [hev] using Array.getElem_push_eq (xs := ev) (x := mE)
          have e2 : (od.push mO)[t]'(by simp [hod]) = mO := by
            simpa [hod] using Array.getElem_push_eq (xs := od) (x := mO)
          rw [e1, e2, hmE, hmO]; exact ⟨rfl, rfl⟩)
    refine ⟨r1, r2, r3, ?_⟩
    have hmul : (rem + 1) * (4 * p + 6) = rem * (4 * p + 6) + (4 * p + 6) := by ring
    rw [hmul]
    omega

/-- Bit-exact specification of `buildSwarMasks` and `swarHashAndPack`: for `p ≥ 1`, `1 ≤ s`,
`w ≤ s`, `r < 2 ^ (s - 1)`, and `x < 2 ^ (2 ^ p * s)`, `swarHashAndPack` computes the exact packed
`2 ^ p * w`-bit signature `chunkSum p w (fun c => mulShiftHash s w r ((x / 2^(c*s)) % 2^s))`
in `≤ 4 * p + 13` word-RAM steps (after `≤ 4 * p^2 + 10 * p + 5` mask precomputation steps). -/
theorem swarHashAndPack_spec {p s w r x : ℕ} (hp : 1 ≤ p) (hs : 1 ≤ s) (hws : w ≤ s)
    (hr : r < 2 ^ (s - 1)) (hx : x < 2 ^ (2 ^ p * s)) :
    let masksRes := buildSwarMasks p s w
    let res := swarHashAndPack p s w r x masksRes.val
    masksRes.cost ≤ 4 * p * p + 10 * p + 5 ∧
    res.val = chunkSum p w (fun c => mulShiftHash s w r ((x / 2 ^ (c * s)) % 2 ^ s)) ∧
    res.cost ≤ 4 * p + 13 := by
  have hm_ev := swarRepeatMask_spec (p - 1) (2 * s) (2 ^ s - 1)
  have hm_top := swarRepeatMask_spec (p - 1) (2 * s) ((2 ^ w - 1) * 2 ^ (s - w))
  have hm_bf := buildBfMasksLoop_spec p s w 0 #[] #[] (Nat.zero_le _) rfl rfl (fun _ h => by omega)
  set masks := (buildSwarMasks p s w).val
  have hm_cost : (buildSwarMasks p s w).cost ≤ 4 * p * p + 10 * p + 5 := by
    unfold buildSwarMasks
    simp only [CostM.cost_bind, CostM.cost_charge]
    have hc3 := hm_bf.2.2.2
    simp only [Nat.sub_zero] at hc3
    have hmul : p * (4 * p + 6) = 4 * p * p + 6 * p := by ring
    omega
  have hev_eq : masks.evenMask = chunkSum (p - 1) (2 * s) (fun _ => 2 ^ s - 1) := hm_ev.1
  have htop_eq : masks.topMask = chunkSum (p - 1) (2 * s) (fun _ => (2 ^ w - 1) * 2 ^ (s - w)) :=
    hm_top.1
  have hbf_eq : ∀ t < p,
      masks.bfEven.getD t 0 =
        chunkSum (p - 1 - t) (2 ^ (t + 1) * s) (fun _ => 2 ^ (2 ^ t * w) - 1) ∧
      masks.bfOdd.getD t 0 =
        chunkSum (p - 1 - t) (2 ^ (t + 1) * s)
          (fun _ => (2 ^ (2 ^ t * w) - 1) * 2 ^ (2 ^ t * s)) := hm_bf.2.2.1
  set ch : ℕ → ℕ := fun c => (x / 2 ^ (c * s)) % 2 ^ s
  have hch_lt : ∀ c, ch c < 2 ^ s := fun _ => Nat.mod_lt _ (Nat.two_pow_pos s)
  have hx_sum : x = chunkSum (p - 1) (2 * s) (fun j => ch (2 * j) + ch (2 * j + 1) * 2 ^ s) := by
    have h1 := eq_chunkSum_of_lt p s x hx
    have hp_eq : p = (p - 1) + 1 := by omega
    conv_lhs => rw [h1, hp_eq]
    exact chunkSum_pair (p - 1) s ch
  have ha_lt : 2 * r + 1 < 2 ^ s := by
    have := two_pow_eq_two_mul hs; omega
  have h2s_lt : ∀ j, ch (2 * j) + ch (2 * j + 1) * 2 ^ s < 2 ^ (2 * s) := fun j => by
    have h1 := hch_lt (2 * j)
    have h2 := hch_lt (2 * j + 1)
    have hpow : 2 ^ (2 * s) = 2 ^ s * 2 ^ s := by rw [← Nat.pow_add, Nat.two_mul]
    rw [hpow]
    have hmul : (ch (2 * j + 1) + 1) * 2 ^ s ≤ 2 ^ s * 2 ^ s := Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have hmask_lt : 2 ^ s - 1 < 2 ^ (2 * s) := by
    have h1 : 2 ^ s ≤ 2 ^ (2 * s) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := Nat.two_pow_pos s
    omega
  have htop_lt : (2 ^ w - 1) * 2 ^ (s - w) < 2 ^ (2 * s) := by
    have h1 : (2 ^ w - 1) * 2 ^ (s - w) < 2 ^ s := by
      have hpow : 2 ^ w * 2 ^ (s - w) = 2 ^ s := by rw [← Nat.pow_add, Nat.add_sub_of_le hws]
      have hpos := Nat.two_pow_pos w
      have hpos2 := Nat.two_pow_pos (s - w)
      have := Nat.mul_lt_mul_of_pos_right (show 2 ^ w - 1 < 2 ^ w by omega) hpos2
      omega
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
  have hxe : x &&& masks.evenMask = chunkSum (p - 1) (2 * s) (fun j => ch (2 * j)) := by
    rw [hx_sum, hev_eq, chunkSum_and_const (p - 1) (2 * s) _ _ (fun j _ => h2s_lt j) hmask_lt]
    refine chunkSum_congr (p - 1) (2 * s) _ _ fun j _ => ?_
    rw [land_two_pow_sub_one, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hch_lt (2 * j))]
  have hxo : (x >>> s) &&& masks.evenMask = chunkSum (p - 1) (2 * s) (fun j => ch (2 * j + 1)) := by
    have hxs : x >>> s = chunkSum (p - 1) (2 * s)
        (fun j => ch (2 * j + 1) +
          (if j + 1 < 2 ^ (p - 1) then ch (2 * (j + 1)) else 0) * 2 ^ s) := by
      rw [Nat.shiftRight_eq_div_pow]
      have hlt_s : x / 2 ^ s < 2 ^ (2 ^ p * s) := lt_of_le_of_lt (Nat.div_le_self _ _) hx
      have h1 := eq_chunkSum_of_lt p s (x / 2 ^ s) hlt_s
      have hp_eq : p = (p - 1) + 1 := by omega
      conv_lhs => rw [h1, hp_eq, chunkSum_pair (p - 1) s]
      refine chunkSum_congr (p - 1) (2 * s) _ _ fun j hj => ?_
      have e1 : ((x / 2 ^ s) / 2 ^ (2 * j * s)) % 2 ^ s = ch (2 * j + 1) := by
        dsimp only [ch]; rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
        congr 2; congr 1; ring
      have e2 : ((x / 2 ^ s) / 2 ^ ((2 * j + 1) * s)) % 2 ^ s =
          if j + 1 < 2 ^ (p - 1) then ch (2 * (j + 1)) else 0 := by
        dsimp only [ch]; rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
        have he : s + (2 * j + 1) * s = 2 * (j + 1) * s := by ring
        rw [he]
        split_ifs with hnext
        · rfl
        · have hge : 2 ^ p * s ≤ 2 * (j + 1) * s := by
            have h2p : 2 ^ p = 2 * 2 ^ (p - 1) := two_pow_eq_two_mul hp
            rw [h2p]; exact Nat.mul_le_mul_right s (by omega)
          have hdiv0 : x / 2 ^ (2 * (j + 1) * s) = 0 :=
            Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hge))
          rw [hdiv0, Nat.zero_mod]
      rw [e1, e2]
    have hlt_pair : ∀ j < 2 ^ (p - 1),
        ch (2 * j + 1) + (if j + 1 < 2 ^ (p - 1) then ch (2 * (j + 1)) else 0) * 2 ^ s <
          2 ^ (2 * s) := fun j _ => by
      have h1 := hch_lt (2 * j + 1)
      have h2 : (if j + 1 < 2 ^ (p - 1) then ch (2 * (j + 1)) else 0) < 2 ^ s := by
        split_ifs
        · exact hch_lt _
        · exact Nat.two_pow_pos s
      have hpow : 2 ^ (2 * s) = 2 ^ s * 2 ^ s := by rw [← Nat.pow_add, Nat.two_mul]
      rw [hpow]
      have hmul : ((if j + 1 < 2 ^ (p - 1) then ch (2 * (j + 1)) else 0) + 1) * 2 ^ s ≤
          2 ^ s * 2 ^ s := Nat.mul_le_mul_right _ h2
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    rw [hxs, hev_eq, chunkSum_and_const (p - 1) (2 * s) _ _ hlt_pair hmask_lt]
    refine chunkSum_congr (p - 1) (2 * s) _ _ fun j _ => ?_
    rw [land_two_pow_sub_one, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hch_lt (2 * j + 1))]
  have hslot_hash : ∀ v : ℕ, v < 2 ^ s →
      ((v * (2 * r + 1)) &&& ((2 ^ w - 1) * 2 ^ (s - w))) / 2 ^ (s - w) =
        mulShiftHash s w r v ∧
      2 ^ (s - w) ∣ ((v * (2 * r + 1)) &&& ((2 ^ w - 1) * 2 ^ (s - w))) := by
    intro v _
    set z := v * (2 * r + 1)
    have hband : z &&& ((2 ^ w - 1) * 2 ^ (s - w)) =
        ((z / 2 ^ (s - w)) % 2 ^ w) * 2 ^ (s - w) := by
      have hsplit : z = z % 2 ^ (s - w) + (z / 2 ^ (s - w)) * 2 ^ (s - w) := by
        rw [Nat.mul_comm _ (2 ^ (s - w)), Nat.add_comm]; exact (Nat.div_add_mod z _).symm
      have hmask_sp : (2 ^ w - 1) * 2 ^ (s - w) = 0 + (2 ^ w - 1) * 2 ^ (s - w) := by omega
      conv_lhs => rw [hsplit, hmask_sp]
      rw [land_add_mul_two_pow (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _),
        Nat.and_zero, Nat.zero_add, land_two_pow_sub_one]
    have hdvd : 2 ^ (s - w) ∣ (z &&& ((2 ^ w - 1) * 2 ^ (s - w))) := by
      rw [hband]; exact Nat.dvd_mul_left _ _
    refine ⟨?_, hdvd⟩
    rw [hband, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    unfold mulShiftHash
    have hcomm : (2 * r + 1) * v = z := Nat.mul_comm _ _
    rw [hcomm]
    have hpow : 2 ^ s = 2 ^ (s - w) * 2 ^ w := by rw [← Nat.pow_add, Nat.sub_add_cancel hws]
    rw [hpow]
    have hdm := Nat.div_add_mod z (2 ^ (s - w) * 2 ^ w)
    have hpos_prod : 0 < 2 ^ (s - w) * 2 ^ w := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    have hterm : 2 ^ (s - w) * 2 ^ w * (z / (2 ^ (s - w) * 2 ^ w)) =
        (z / (2 ^ (s - w) * 2 ^ w) * 2 ^ w) * 2 ^ (s - w) := by ring
    conv_lhs => rw [← hdm, Nat.add_comm, hterm]
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (Nat.mod_lt z hpos_prod))
  have hprod_lt : ∀ v < 2 ^ s, v * (2 * r + 1) < 2 ^ (2 * s) := fun v hv => by
    have hpow : 2 ^ (2 * s) = 2 ^ s * 2 ^ s := by rw [← Nat.pow_add, Nat.two_mul]
    rw [hpow]; exact Nat.mul_lt_mul_of_lt_of_lt hv ha_lt
  have hhe : (((x &&& masks.evenMask) * (2 * r + 1)) &&& masks.topMask) >>> (s - w) =
      chunkSum (p - 1) (2 * s) (fun j => mulShiftHash s w r (ch (2 * j))) := by
    rw [hxe, chunkSum_mul_const, htop_eq,
      chunkSum_and_const (p - 1) (2 * s) _ _ (fun j _ => hprod_lt _ (hch_lt _)) htop_lt,
      Nat.shiftRight_eq_div_pow,
      chunkSum_div_exact (p - 1) (2 * s) (s - w) _
        (fun j _ => Nat.and_lt_two_pow _ htop_lt)
        (fun j _ => (hslot_hash _ (hch_lt _)).2)]
    exact chunkSum_congr (p - 1) (2 * s) _ _ fun j _ => (hslot_hash _ (hch_lt _)).1
  have hho : ((((x >>> s) &&& masks.evenMask) * (2 * r + 1) &&& masks.topMask) >>> (s - w)) <<< s =
      chunkSum (p - 1) (2 * s) (fun j => mulShiftHash s w r (ch (2 * j + 1)) * 2 ^ s) := by
    rw [hxo, chunkSum_mul_const, htop_eq,
      chunkSum_and_const (p - 1) (2 * s) _ _ (fun j _ => hprod_lt _ (hch_lt _)) htop_lt,
      Nat.shiftRight_eq_div_pow,
      chunkSum_div_exact (p - 1) (2 * s) (s - w) _
        (fun j _ => Nat.and_lt_two_pow _ htop_lt)
        (fun j _ => (hslot_hash _ (hch_lt _)).2),
      Nat.shiftLeft_eq, chunkSum_mul_const]
    exact chunkSum_congr (p - 1) (2 * s) _ _ fun j _ => by rw [(hslot_hash _ (hch_lt _)).1]
  set hfun : ℕ → ℕ := fun c => mulShiftHash s w r (ch c)
  have hinit : ((((x &&& masks.evenMask) * (2 * r + 1)) &&& masks.topMask) >>> (s - w)) |||
      ((((x >>> s) &&& masks.evenMask) * (2 * r + 1) &&& masks.topMask) >>> (s - w)) <<< s =
      chunkSum p s hfun := by
    rw [hhe, hho]
    have hlt_e : ∀ j < 2 ^ (p - 1), mulShiftHash s w r (ch (2 * j)) < 2 ^ (2 * s) := fun j _ =>
      lt_of_lt_of_le (mulShiftHash_lt hws) (Nat.pow_le_pow_right (by omega) (by omega))
    have hlt_o : ∀ j < 2 ^ (p - 1), mulShiftHash s w r (ch (2 * j + 1)) * 2 ^ s < 2 ^ (2 * s) :=
      fun j _ => by
        have h1 : mulShiftHash s w r (ch (2 * j + 1)) < 2 ^ s :=
          lt_of_lt_of_le (mulShiftHash_lt hws) (Nat.pow_le_pow_right (by omega) hws)
        have hpow : 2 ^ (2 * s) = 2 ^ s * 2 ^ s := by rw [← Nat.pow_add, Nat.two_mul]
        rw [hpow]; exact Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos s)
    rw [chunkSum_or (p - 1) (2 * s) _ _ hlt_e hlt_o]
    have hp_eq : p = (p - 1) + 1 := by omega
    conv_rhs => rw [hp_eq, chunkSum_pair (p - 1) s]
    refine chunkSum_congr (p - 1) (2 * s) _ _ fun j _ => ?_
    have hle : mulShiftHash s w r (ch (2 * j)) < 2 ^ s :=
      lt_of_lt_of_le (mulShiftHash_lt hws) (Nat.pow_le_pow_right (by omega) hws)
    have h1 := lor_add_mul_two_pow (K := s) (A := mulShiftHash s w r (ch (2 * j)))
      (B := 0) (M := 0) (N := mulShiftHash s w r (ch (2 * j + 1))) hle (Nat.two_pow_pos s)
    simpa [hfun] using h1
  have hbf_inv : ∀ k (hk : k ≤ p),
      let cur := chunkSum (p - k) (2 ^ k * s)
        (fun j => chunkSum k w (fun i => hfun (j * 2 ^ k + i)))
      (butterflyPackLoop p s w k cur masks).val = chunkSum p w hfun ∧
      (butterflyPackLoop p s w k cur masks).cost ≤ 4 * (p - k) + 1 := by
    intro k
    induction hrem : p - k generalizing k with
    | zero =>
      intro hk
      have hkp : k = p := by omega
      subst hkp
      dsimp only
      unfold butterflyPackLoop
      simp only [lt_irrefl, ↓reduceIte, CostM.val_charge, CostM.cost_charge,
        chunkSum, Nat.zero_mul, Nat.zero_add]
      exact ⟨trivial, by omega⟩
    | succ rem ih =>
      intro hk
      have hlt : k < p := by omega
      set cur := chunkSum (p - k) (2 ^ k * s)
        (fun j => chunkSum k w (fun i => hfun (j * 2 ^ k + i)))
      have hbody : butterflyPackLoop p s w k cur masks =
          (butterflyPackLoop p s w (k + 1)
            ((cur &&& masks.bfEven.getD k 0) |||
              ((cur &&& masks.bfOdd.getD k 0) >>> (2 ^ k * (s - w)))) masks).bind fun ans =>
            CostM.charge 4 ans := by
        conv_lhs => unfold butterflyPackLoop
        simp only [hlt, ↓reduceIte]
      have hcur_eq : chunkSum (rem + 1) (2 ^ k * s)
          (fun j => chunkSum k w (fun i => hfun (j * 2 ^ k + i))) = cur := by
        dsimp only [cur]; rw [hrem]
      dsimp only; rw [hcur_eq, hbody]
      simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge]
      set g : ℕ → ℕ := fun j => chunkSum k w (fun i => hfun (j * 2 ^ k + i))
      have hg_lt : ∀ j, g j < 2 ^ (2 ^ k * w) := fun j =>
        chunkSum_lt k w _ (fun _ _ => mulShiftHash_lt hws)
      have hcur_pair : cur =
          chunkSum (p - 1 - k) (2 ^ (k + 1) * s)
            (fun j => g (2 * j) + g (2 * j + 1) * 2 ^ (2 ^ k * s)) := by
        have hpk : p - k = (p - 1 - k) + 1 := by omega
        have h2s : 2 * (2 ^ k * s) = 2 ^ (k + 1) * s := by rw [Nat.pow_succ]; ring
        dsimp only [cur]
        rw [hpk, chunkSum_pair (p - 1 - k) (2 ^ k * s) g, h2s]
      have hstep_le : 2 ^ k * w ≤ 2 ^ k * s := Nat.mul_le_mul_left _ hws
      have h2k_le : 2 ^ k * s ≤ 2 ^ (k + 1) * s := by
        rw [Nat.pow_succ]; exact Nat.mul_le_mul_right s (by omega)
      have hpair_lt : ∀ j, g (2 * j) + g (2 * j + 1) * 2 ^ (2 ^ k * s) < 2 ^ (2 ^ (k + 1) * s) :=
        fun j => by
          have h1 : g (2 * j) < 2 ^ (2 ^ k * s) :=
            lt_of_lt_of_le (hg_lt _) (Nat.pow_le_pow_right (by omega) hstep_le)
          have h2 : g (2 * j + 1) < 2 ^ (2 ^ k * s) :=
            lt_of_lt_of_le (hg_lt _) (Nat.pow_le_pow_right (by omega) hstep_le)
          have hpow : 2 ^ (2 ^ (k + 1) * s) = 2 ^ (2 ^ k * s) * 2 ^ (2 ^ k * s) := by
            rw [← Nat.pow_add, Nat.pow_succ]; congr 1; ring
          rw [hpow]
          have hmul : (g (2 * j + 1) + 1) * 2 ^ (2 ^ k * s) ≤
              2 ^ (2 ^ k * s) * 2 ^ (2 ^ k * s) := Nat.mul_le_mul_right _ h2
          rw [Nat.add_mul, Nat.one_mul] at hmul; omega
      have hmE_lt : 2 ^ (2 ^ k * w) - 1 < 2 ^ (2 ^ (k + 1) * s) := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (le_trans hstep_le h2k_le)
        have := Nat.two_pow_pos (2 ^ k * w); omega
      have hmO_lt : (2 ^ (2 ^ k * w) - 1) * 2 ^ (2 ^ k * s) < 2 ^ (2 ^ (k + 1) * s) := by
        have h1 : 2 ^ (2 ^ k * w) - 1 < 2 ^ (2 ^ k * s) := by
          have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hstep_le
          have := Nat.two_pow_pos (2 ^ k * w); omega
        have hpow : 2 ^ (2 ^ (k + 1) * s) = 2 ^ (2 ^ k * s) * 2 ^ (2 ^ k * s) := by
          rw [← Nat.pow_add, Nat.pow_succ]; congr 1; ring
        rw [hpow]; exact Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
      have hE_eq : cur &&& masks.bfEven.getD k 0 =
          chunkSum (p - 1 - k) (2 ^ (k + 1) * s) (fun j => g (2 * j)) := by
        rw [hcur_pair, (hbf_eq k hlt).1,
          chunkSum_and_const _ _ _ _ (fun j _ => hpair_lt j) hmE_lt]
        refine chunkSum_congr _ _ _ _ fun j _ => ?_
        rw [land_two_pow_sub_one]
        have hdvd : 2 ^ (2 ^ k * w) ∣ 2 ^ (2 ^ k * s) := Nat.pow_dvd_pow 2 hstep_le
        obtain ⟨q, hq⟩ := hdvd
        rw [hq, ← Nat.mul_assoc, Nat.mul_comm _ (2 ^ (2 ^ k * w)), Nat.mul_assoc,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hg_lt _)]
      have hO_eq : (cur &&& masks.bfOdd.getD k 0) >>> (2 ^ k * (s - w)) =
          chunkSum (p - 1 - k) (2 ^ (k + 1) * s) (fun j => g (2 * j + 1) * 2 ^ (2 ^ k * w)) := by
        rw [hcur_pair, (hbf_eq k hlt).2,
          chunkSum_and_const _ _ _ _ (fun j _ => hpair_lt j) hmO_lt,
          Nat.shiftRight_eq_div_pow]
        have hslotO : ∀ j < 2 ^ (p - 1 - k), (g (2 * j) + g (2 * j + 1) * 2 ^ (2 ^ k * s)) &&&
            ((2 ^ (2 ^ k * w) - 1) * 2 ^ (2 ^ k * s)) =
            g (2 * j + 1) * 2 ^ (2 ^ k * s) := fun j _ => by
          have hlt1 : g (2 * j) < 2 ^ (2 ^ k * s) :=
            lt_of_lt_of_le (hg_lt _) (Nat.pow_le_pow_right (by omega) hstep_le)
          have h1 := land_add_mul_two_pow (K := 2 ^ k * s) (A := g (2 * j)) (B := g (2 * j + 1))
            (M := 0) (N := 2 ^ (2 ^ k * w) - 1) hlt1 (Nat.two_pow_pos _)
          rw [Nat.zero_add] at h1
          rw [h1, Nat.and_zero, Nat.zero_add, land_two_pow_sub_one, Nat.mod_eq_of_lt (hg_lt _)]
        rw [chunkSum_congr _ _ _ _ hslotO]
        have hsh_eq : 2 ^ (2 ^ k * s) = 2 ^ (2 ^ k * w) * 2 ^ (2 ^ k * (s - w)) := by
          rw [← Nat.pow_add, ← Nat.mul_add, Nat.add_sub_of_le hws]
        rw [chunkSum_div_exact _ _ _ _
          (fun j _ => by
            have h1 : g (2 * j + 1) < 2 ^ (2 ^ k * s) :=
              lt_of_lt_of_le (hg_lt _) (Nat.pow_le_pow_right (by omega) hstep_le)
            have hpow : 2 ^ (2 ^ (k + 1) * s) = 2 ^ (2 ^ k * s) * 2 ^ (2 ^ k * s) := by
              rw [← Nat.pow_add, Nat.pow_succ]; congr 1; ring
            rw [hpow]; exact Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _))
          (fun j _ => by rw [hsh_eq, ← Nat.mul_assoc]; exact Nat.dvd_mul_left _ _)]
        refine chunkSum_congr _ _ _ _ fun j _ => ?_
        rw [hsh_eq, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
      have hnext : (cur &&& masks.bfEven.getD k 0) |||
          ((cur &&& masks.bfOdd.getD k 0) >>> (2 ^ k * (s - w))) =
          chunkSum rem (2 ^ (k + 1) * s)
            (fun j => chunkSum (k + 1) w (fun i => hfun (j * 2 ^ (k + 1) + i))) := by
        rw [hE_eq, hO_eq]
        have hlt_E : ∀ j < 2 ^ (p - 1 - k), g (2 * j) < 2 ^ (2 ^ (k + 1) * s) := fun j _ =>
          lt_of_lt_of_le (hg_lt _) (Nat.pow_le_pow_right (by omega) (le_trans hstep_le h2k_le))
        have hlt_O : ∀ j < 2 ^ (p - 1 - k),
            g (2 * j + 1) * 2 ^ (2 ^ k * w) < 2 ^ (2 ^ (k + 1) * s) := fun j _ => by
          have h1 : g (2 * j + 1) * 2 ^ (2 ^ k * w) < 2 ^ (2 ^ (k + 1) * w) := by
            have hpow : 2 ^ (2 ^ (k + 1) * w) = 2 ^ (2 ^ k * w) * 2 ^ (2 ^ k * w) := by
              rw [← Nat.pow_add, Nat.pow_succ]; congr 1; ring
            rw [hpow]; exact Nat.mul_lt_mul_of_pos_right (hg_lt _) (Nat.two_pow_pos _)
          exact lt_of_lt_of_le h1
            (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hws))
        rw [chunkSum_or _ _ _ _ hlt_E hlt_O]
        have hsub : p - 1 - k = rem := by omega
        rw [hsub]
        refine chunkSum_congr _ _ _ _ fun j _ => ?_
        have hor : g (2 * j) ||| (g (2 * j + 1) * 2 ^ (2 ^ k * w)) =
            g (2 * j) + g (2 * j + 1) * 2 ^ (2 ^ k * w) := by
          have h1 := lor_add_mul_two_pow (K := 2 ^ k * w) (A := g (2 * j)) (B := 0)
            (M := 0) (N := g (2 * j + 1)) (hg_lt _) (Nat.two_pow_pos _)
          simpa using h1
        rw [hor]
        simp only [g, chunkSum]
        have e1 : ∀ i, 2 * j * 2 ^ k + i = j * 2 ^ (k + 1) + i := fun i => by
          rw [Nat.pow_succ]; ring
        have e2 : ∀ i, (2 * j + 1) * 2 ^ k + i = j * 2 ^ (k + 1) + (i + 2 ^ k) := fun i => by
          rw [Nat.pow_succ]; ring
        simp_rw [e1, e2]
      rw [hnext]
      obtain ⟨rval, rcost⟩ := ih (k + 1) (by omega) (by omega)
      exact ⟨rval, by omega⟩
  have h0_eq : chunkSum (p - 0) (2 ^ 0 * s)
      (fun j => chunkSum 0 w (fun i => hfun (j * 2 ^ 0 + i))) = chunkSum p s hfun := by
    simp only [Nat.sub_zero, Nat.pow_zero, Nat.one_mul, chunkSum, Nat.mul_one, Nat.add_zero]
  have h0_val : (butterflyPackLoop p s w 0 (chunkSum p s hfun) masks).val = chunkSum p w hfun := by
    rw [← h0_eq]; exact (hbf_inv 0 (Nat.zero_le p)).1
  have h0_cost : (butterflyPackLoop p s w 0 (chunkSum p s hfun) masks).cost ≤ 4 * p + 1 := by
    rw [← h0_eq]; simpa using (hbf_inv 0 (Nat.zero_le p)).2
  refine ⟨hm_cost, ?_, ?_⟩
  · unfold swarHashAndPack
    simp only [CostM.val_bind, CostM.val_charge]
    change (butterflyPackLoop p s w 0 _ masks).val = _
    rw [hinit]
    exact h0_val
  · unfold swarHashAndPack
    simp only [CostM.cost_bind, CostM.cost_charge]
    change (butterflyPackLoop p s w 0 _ masks).cost + 12 ≤ 4 * p + 13
    rw [hinit]
    omega

end Papers.arxiv_2508_05124
