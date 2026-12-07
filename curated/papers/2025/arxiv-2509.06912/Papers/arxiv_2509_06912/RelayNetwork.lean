module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhipeng Li, Wenjie Ma, Zhifang Zhang,
   "Rate-Optimal Streaming Codes over Three-Node Relay Networks with Burst Erasures",
   arXiv:2509.06912 (v1), https://arxiv.org/abs/2509.06912. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_06912.RDCode

/-!
# Section III-C & Section IV: Relay Map, Rate-Optimal TBSC Theorems, Remark 1, and Example

This module formalizes Section III-C (Equation (10), Theorem 4 `\label{thm4}`, Theorem 5
`\label{thm5}`, Remark 1) and Section IV (Example `(b₁, b₂, T) = (2, 3, 7)`) of Zhipeng Li,
Wenjie Ma, and Zhifang Zhang,
*Rate-Optimal Streaming Codes over Three-Node Relay Networks with Burst Erasures*
(`arXiv:2509.06912v1`):

1. **Relay map (eq. (10)) and coordinate-reversal delay sum**:
   - Shift index `relayShiftL b₁ b₂ T r = ⌈(k + 1 - i) / b₂⌉ ∈ [1, p + 1]` and relay equation
     `R_i[t] = S_{k + 1 - i}[t - l_i b₁]`.
   - Exact coordinatewise delay-sum formulas for the two regimes in the proof of Theorem 4
     (lines 415–420) and the universal upper bound
     `srDelayProfile_add_rdDelayProfile_revCoord_le :`
     `srDelayProfile b₁ b₂ T s + rdDelayProfile b₁ b₂ T (revCoord s) ≤ T`.
2. **Theorem 4 (`\label{thm4}`, lines 407–424)**:
   When `b₁ < b₂` and `(p + 1) * b₁ ≤ T - b₂` (i.e. `(T - b₂) / b₁ ≥ p + 1 = ⌈(T - b₁) / b₂⌉`),
   `tbscLt` (and binary `binaryTBSCLt`) is a rate-optimal `(b₁, b₂, T)` TBSC achieving rate
   `(T - b₁) / (T - b₁ + b₂) = threeNodeRateBound b₁ b₂ T`.
3. **Theorem 5 (`\label{thm5}`, lines 426–459)**:
   When `b₂ < b₁` and `(p' + 1) * b₂ ≤ T - b₁` (i.e. `(T - b₁) / b₂ ≥ ⌈(T - b₂) / b₁⌉`), the dual
   construction `tbscGt` (using Section III-B for the SR code and Section III-A for the RD code)
   gives a rate-optimal binary `(b₁, b₂, T)` TBSC (`isRateOptimalTBSC_binaryTBSCGt`) achieving
   rate `(T - b₂) / (T - b₂ + b₁) = threeNodeRateBound b₁ b₂ T`.
4. **Remark 1 (lines 461–465)**:
   - Unified `(min, max)` condition for `b₁ ≠ b₂`.
   - Proof that the sufficient condition `T - b₁ - b₂ ≥ b₁ * b₂ / |b₁ - b₂|` (from the Abstract,
     Introduction, and Remark 1) implies the ceiling constraint and yields rate-optimal binary
     `(b₁, b₂, T)` TBSCs (`isRateOptimalTBSC_binaryTBSCLt_of_rat_cond`,
     `isRateOptimalTBSC_binaryTBSCGt_of_rat_cond`).
   - Parameter regime comparison for `(b₁, b₂) = (2, 3)` (`T = 5 ∨ 7 ≤ T` vs. `3 ∣ (T - 5)`).
5. **Section IV Example (`(b₁, b₂, T) = (2, 3, 7)`, lines 469–523)**:
   Explicit optimal rate `5 / 8`, parity matrices `P₁..P₄` and `P'₁..P'₅` over `ZMod 2`, delay
   profiles `![2, 2, 2, 4, 4]` and `![3, 3, 5, 5, 5]`, uniform total delay `7` across all
   coordinates, and non-vacuous rate-optimal TBSC instantiations.
-/

@[expose] public section

namespace Papers.arxiv_2509_06912

open PaperLib.InformationTheory Matrix BigOperators

/-! ### Decode-and-Forward Coordinate-Reversing Relay Map (Section III-C, Equation (10)) -/

/-- Coordinate reversal `r ↦ k - 1 - r` on `Fin k` (corresponding to 1-based `i ↦ k + 1 - i` in
eq. (10)). -/
def revCoord {k : ℕ} (r : Fin k) : Fin k :=
  ⟨k - 1 - r.1, by omega⟩

@[simp]
theorem revCoord_val {k : ℕ} (r : Fin k) : (revCoord r).1 = k - 1 - r.1 :=
  rfl

/-- `revCoord` is an involution on `Fin k`. -/
@[simp]
theorem revCoord_revCoord {k : ℕ} (r : Fin k) : revCoord (revCoord r) = r := by
  ext
  have hr : r.1 < k := r.2
  dsimp only [revCoord]
  omega

/-- Causal decode-and-forward relay map with coordinate reversal (eq. (10), \S III-C, line 399):
at time `t` and coordinate `r ∈ Fin k`, if `d₁ (revCoord r) ≤ t` and there exists a message stream
`S` consistent with the observed SR prefix `Y[0], ..., Y[t]` (depending strictly on `Y[0..t]`,
with no access to the erasure set `E₁`), output `S[t - d₁ (revCoord r)] (revCoord r)`; otherwise
output default symbol `a₀`. -/
noncomputable def dfRelay {A : Type*} {k n : ℕ} (a₀ : A)
    (srEnc : (ℕ → Fin k → A) → (ℕ → Fin n → A)) (d₁ : Fin k → ℕ)
    (Y : ℕ → Option (Fin n → A)) (t : ℕ) (r : Fin k) : A := by
  classical
  let Ypre : Fin (t + 1) → Option (Fin n → A) := fun s ↦ Y s.1
  exact if d₁ (revCoord r) ≤ t then
    if h : ∃ S : ℕ → Fin k → A,
        ∀ s : Fin (t + 1), ∀ x : Fin n → A, Ypre s = some x → srEnc S s.1 = x then
      (Classical.choose h) (t - d₁ (revCoord r)) (revCoord r)
    else a₀
  else a₀

/-- Causality of `dfRelay`: `R[t]` depends only on `Y[0], ..., Y[t]` (\S II-C, line 192). -/
theorem isCausalPacketEncoder_dfRelay {A : Type*} {k n : ℕ} (a₀ : A)
    (srEnc : (ℕ → Fin k → A) → (ℕ → Fin n → A)) (d₁ : Fin k → ℕ) :
    IsCausalPacketEncoder (dfRelay a₀ srEnc d₁) := by
  intro t Y₁ Y₂ hY
  ext r
  classical
  let f : (Fin (t + 1) → Option (Fin n → A)) → A := fun Ypre ↦
    if d₁ (revCoord r) ≤ t then
      if h : ∃ S : ℕ → Fin k → A,
          ∀ s : Fin (t + 1), ∀ x : Fin n → A, Ypre s = some x → srEnc S s.1 = x then
        (Classical.choose h) (t - d₁ (revCoord r)) (revCoord r)
      else a₀
    else a₀
  have hpre : (fun s : Fin (t + 1) ↦ Y₁ s.1) = (fun s : Fin (t + 1) ↦ Y₂ s.1) :=
    funext fun s ↦ hY s.1 (Nat.lt_succ_iff.mp s.2)
  exact congr_arg f hpre

/-- **Well-definedness of the decode-and-forward relay map (Theorem 4 proof, lines 411–413)**:
when `srEnc` satisfies `HasDelayProfile b₁ τ₁ srEnc d₁` and `E₁` is an admissible sliding-window
`(b₁, τ₁)` burst-erasure pattern, `dfRelay` computes the exact delayed reversed-coordinate symbol
`R_r[t] = S_{k - 1 - r}[t - d₁(k - 1 - r)]` (eq. (10)) for `d₁ (revCoord r) ≤ t`. -/
theorem dfRelay_observeStream_eq {A : Type*} {k n b₁ τ₁ : ℕ} (a₀ : A)
    {srEnc : (ℕ → Fin k → A) → (ℕ → Fin n → A)} {d₁ : Fin k → ℕ}
    (hsr : HasDelayProfile b₁ τ₁ srEnc d₁) {E₁ : Set ℕ}
    (hE₁ : IsDCSWChannelPattern 0 b₁ τ₁ E₁) (S : ℕ → Fin k → A) (t : ℕ) (r : Fin k) :
    dfRelay a₀ srEnc d₁ (observeStream E₁ (srEnc S)) t r =
      if d₁ (revCoord r) ≤ t then S (t - d₁ (revCoord r)) (revCoord r) else a₀ := by
  classical
  dsimp only [dfRelay]
  split_ifs with hle hex
  · have hspec := Classical.choose_spec hex
    have hobs : ∀ s ≤ (t - d₁ (revCoord r)) + d₁ (revCoord r), s ∉ E₁ →
        srEnc (Classical.choose hex) s = srEnc S s := by
      have hsum : (t - d₁ (revCoord r)) + d₁ (revCoord r) = t := Nat.sub_add_cancel hle
      rw [hsum]
      intro s hs hsE₁
      exact hspec ⟨s, Nat.lt_succ_of_le hs⟩ (srEnc S s) (observeStream_of_notMem hsE₁)
    exact hsr.2 E₁ hE₁ (t - d₁ (revCoord r)) (revCoord r) (Classical.choose hex) S hobs
  · refine (hex ⟨S, fun s x hx ↦ ?_⟩).elim
    by_cases hsE₁ : s.1 ∈ E₁
    · rw [observeStream_of_mem hsE₁] at hx
      cases hx
    · rw [observeStream_of_notMem hsE₁, Option.some.injEq] at hx
      exact hx
  · rfl

/-- Evaluating `dfRelay` at time `t + d₁ s` and coordinate `revCoord s` recovers `S_s[t]`
(eq. (10)). -/
theorem dfRelay_observeStream_add_delay {A : Type*} {k n b₁ τ₁ : ℕ} (a₀ : A)
    {srEnc : (ℕ → Fin k → A) → (ℕ → Fin n → A)} {d₁ : Fin k → ℕ}
    (hsr : HasDelayProfile b₁ τ₁ srEnc d₁) {E₁ : Set ℕ}
    (hE₁ : IsDCSWChannelPattern 0 b₁ τ₁ E₁) (S : ℕ → Fin k → A) (t : ℕ) (s : Fin k) :
    dfRelay a₀ srEnc d₁ (observeStream E₁ (srEnc S)) (t + d₁ s) (revCoord s) = S t s := by
  rw [dfRelay_observeStream_eq a₀ hsr hE₁ S (t + d₁ s) (revCoord s), revCoord_revCoord]
  simp

/-- Three-node streaming code (`ThreeNodeStreamingCode`) built from `srEnc`, `rdEnc`, and the
decode-and-forward coordinate-reversing relay map `dfRelay a₀ srEnc d₁`. -/
noncomputable def dfTBSC {A : Type*} {k n : ℕ} (a₀ : A)
    (srEnc rdEnc : (ℕ → Fin k → A) → (ℕ → Fin n → A)) (d₁ : Fin k → ℕ) :
    ThreeNodeStreamingCode A k n where
  srEnc := srEnc
  relay := dfRelay a₀ srEnc d₁
  rdEnc := rdEnc

/-- Stronger sub-window recoverability for `dfTBSC`: end-to-end `E₁`-independent delay-`T`
recoverability holds even against the strictly wider `(b₁, T - b₂)` SR and `(b₂, T - b₁)` RD
sliding-window erasure classes. -/
theorem dfTBSC_dest_recoverable_sub {A : Type*} {k n b₁ b₂ T : ℕ} (a₀ : A)
    {srEnc rdEnc : (ℕ → Fin k → A) → (ℕ → Fin n → A)} {d₁ d₂ : Fin k → ℕ}
    (hsr_prof : HasDelayProfile b₁ (T - b₂) srEnc d₁)
    (hrd_prof : HasDelayProfile b₂ (T - b₁) rdEnc d₂)
    (hsum : ∀ s : Fin k, d₁ s + d₂ (revCoord s) ≤ T)
    {E₁ E₁' E₂ : Set ℕ}
    (hE₁ : IsDCSWChannelPattern 0 b₁ (T - b₂) E₁)
    (hE₁' : IsDCSWChannelPattern 0 b₁ (T - b₂) E₁')
    (hE₂ : IsDCSWChannelPattern 0 b₂ (T - b₁) E₂)
    (t : ℕ) (S₁ S₂ : ℕ → Fin k → A)
    (hobs : ∀ s ≤ t + T, s ∉ E₂ →
      (dfTBSC a₀ srEnc rdEnc d₁).destStream E₁ S₁ s =
        (dfTBSC a₀ srEnc rdEnc d₁).destStream E₁' S₂ s) :
    S₁ t = S₂ t := by
  ext s
  let R₁ := dfRelay a₀ srEnc d₁ (observeStream E₁ (srEnc S₁))
  let R₂ := dfRelay a₀ srEnc d₁ (observeStream E₁' (srEnc S₂))
  have hR₁ : R₁ (t + d₁ s) (revCoord s) = S₁ t s :=
    dfRelay_observeStream_add_delay a₀ hsr_prof hE₁ S₁ t s
  have hR₂ : R₂ (t + d₁ s) (revCoord s) = S₂ t s :=
    dfRelay_observeStream_add_delay a₀ hsr_prof hE₁' S₂ t s
  rw [← hR₁, ← hR₂]
  refine hrd_prof.2 E₂ hE₂ (t + d₁ s) (revCoord s) R₁ R₂ fun u hu huE₂ ↦ ?_
  have hdelay := hsum s
  exact hobs u (by omega) huE₂

/-- **General decode-and-forward TBSC validity criterion (Theorem 4 & Theorem 5 proof framework)**:
if `srEnc` is a causal `(b₁, T - b₂)` streaming code with delay profile `d₁`, `rdEnc` is a causal
`(b₂, T - b₁)` streaming code with delay profile `d₂`, and the reversed-coordinate delay sum
satisfies `d₁ s + d₂ (revCoord s) ≤ T` for every `s ∈ Fin k`, then `dfTBSC a₀ srEnc rdEnc d₁`
is a valid `(b₁, b₂, T)` TBSC. -/
theorem isValidTBSC_dfTBSC {A : Type*} {k n b₁ b₂ T : ℕ} (a₀ : A)
    {srEnc rdEnc : (ℕ → Fin k → A) → (ℕ → Fin n → A)} {d₁ d₂ : Fin k → ℕ}
    (hT : b₁ + b₂ ≤ T)
    (hsr_causal : IsCausalPacketEncoder srEnc)
    (hsr_prof : HasDelayProfile b₁ (T - b₂) srEnc d₁)
    (hrd_causal : IsCausalPacketEncoder rdEnc)
    (hrd_prof : HasDelayProfile b₂ (T - b₁) rdEnc d₂)
    (hsum : ∀ s : Fin k, d₁ s + d₂ (revCoord s) ≤ T) :
    IsValidTBSC b₁ b₂ T (dfTBSC a₀ srEnc rdEnc d₁) where
  add_le_delay := hT
  sr_causal := hsr_causal
  sr_recoverable := ⟨d₁, hsr_prof⟩
  relay_causal := isCausalPacketEncoder_dfRelay a₀ srEnc d₁
  rd_causal := hrd_causal
  rd_recoverable := ⟨d₂, hrd_prof⟩
  dest_recoverable := fun _ _ _ hE₁ hE₁' hE₂ ↦
    dfTBSC_dest_recoverable_sub a₀ hsr_prof hrd_prof hsum
      (hE₁.anti_τ (Nat.sub_le T b₂)) (hE₁'.anti_τ (Nat.sub_le T b₂))
      (hE₂.anti_τ (Nat.sub_le T b₁))

/-! ### Section III-C: The Relay Map (Equation (10)) and Total Delay Analysis -/

/-- The shift multiplier `l_i = ⌈(k + 1 - i) / b₂⌉ = (revCoord r) / b₂ + 1` in eq. (10)
(\S III-C, line 405). -/
def relayShiftL (b₁ b₂ T : ℕ) (r : Fin (T - b₁)) : ℕ :=
  (revCoord r).1 / b₂ + 1

/-- `relayShiftL b₁ b₂ T r` ranges in `[1, p + 1]` (\S III-C, line 405). -/
theorem relayShiftL_mem_Icc (b₁ b₂ T : ℕ) (r : Fin (T - b₁)) :
    relayShiftL b₁ b₂ T r ∈ Set.Icc 1 (srP b₁ b₂ T + 1) :=
  ⟨Nat.le_add_left 1 _, Nat.add_le_add_right (div_le_srP_of_fin (revCoord r)) 1⟩

/-- The SR delay of the reversed coordinate `revCoord r` equals `l_r * b₁` (eq. (10)). -/
theorem srDelayProfile_revCoord_eq (b₁ b₂ T : ℕ) (r : Fin (T - b₁)) :
    srDelayProfile b₁ b₂ T (revCoord r) = relayShiftL b₁ b₂ T r * b₁ :=
  rfl

/-- First bullet in the proof of Theorem 4 (line 416): for relay coordinates `0 ≤ r < q`
(1-based `1 ≤ i ≤ q`, corresponding to source coordinates `p * b₂ ≤ k - 1 - r < p * b₂ + q`),
the SR delay is `(p + 1) * b₁`, the RD delay is `b₂`, and their sum is
`b₂ + (p + 1) * b₁ ≤ T`. -/
theorem delay_sum_first_q_coords {b₁ b₂ T : ℕ} (hb₂ : 0 < b₂) (hT : b₁ + b₂ ≤ T)
    (hcond : (srP b₁ b₂ T + 1) * b₁ ≤ T - b₂)
    (r : Fin (T - b₁)) (hr : r.1 < srQ b₁ b₂ T) :
    rdDelayProfile b₁ b₂ T r + srDelayProfile b₁ b₂ T (revCoord r) =
      b₂ + (srP b₁ b₂ T + 1) * b₁ ∧
    rdDelayProfile b₁ b₂ T r + srDelayProfile b₁ b₂ T (revCoord r) ≤ T := by
  have hdecomp := sub_eq_srP_mul_add_srQ b₂ (by omega : b₁ < T)
  have hrev_ge : srP b₁ b₂ T * b₂ ≤ (revCoord r).1 := by
    dsimp only [revCoord]
    omega
  have hrd : rdDelayProfile b₁ b₂ T r = b₂ := rdDelayProfile_eq_of_lt_srQ r hr
  have hsr : srDelayProfile b₁ b₂ T (revCoord r) = (srP b₁ b₂ T + 1) * b₁ :=
    srDelayProfile_eq_last_block hb₂ (revCoord r) hrev_ge
  rw [hrd, hsr]
  exact ⟨rfl, by omega⟩

/-- Second bullet in the proof of Theorem 4 (lines 418–419): for relay coordinates in the `u`-th
block `(u - 1) * b₂ + q ≤ r < u * b₂ + q` (`1 ≤ u ≤ p`, corresponding to source coordinates
`(p - u) * b₂ ≤ k - 1 - r < (p - u + 1) * b₂`), the RD delay is `u * b₂ + q`, the SR delay is
`(p - u + 1) * b₁`, and their sum is `u * b₂ + q + (p - u + 1) * b₁ ≤ p * b₂ + q + b₁ = T`
(with strict inequality `< T` whenever `u < p` and `b₁ < b₂`). -/
theorem delay_sum_block_coords {b₁ b₂ T u : ℕ} (hb : b₁ ≤ b₂) (hb₂ : 0 < b₂)
    (hT : b₁ + b₂ ≤ T) (hu₁ : 1 ≤ u) (hu₂ : u ≤ srP b₁ b₂ T) (r : Fin (T - b₁))
    (hr₁ : (u - 1) * b₂ + srQ b₁ b₂ T ≤ r.1) (hr₂ : r.1 < u * b₂ + srQ b₁ b₂ T) :
    rdDelayProfile b₁ b₂ T r + srDelayProfile b₁ b₂ T (revCoord r) =
      u * b₂ + srQ b₁ b₂ T + (srP b₁ b₂ T - u + 1) * b₁ ∧
    rdDelayProfile b₁ b₂ T r + srDelayProfile b₁ b₂ T (revCoord r) ≤ T := by
  have hdecomp := sub_eq_srP_mul_add_srQ b₂ (by omega : b₁ < T)
  have hrd : rdDelayProfile b₁ b₂ T r = u * b₂ + srQ b₁ b₂ T :=
    rdDelayProfile_eq_of_mem_block hb₂ hu₁ r hr₁ hr₂
  let j := srP b₁ b₂ T - u + 1
  have hj₁ : 1 ≤ j := Nat.le_add_left 1 _
  have hrev₁ : (j - 1) * b₂ ≤ (revCoord r).1 := by
    dsimp only [revCoord, j]
    rw [Nat.add_sub_cancel]
    have hmul : (srP b₁ b₂ T - u) * b₂ + u * b₂ = srP b₁ b₂ T * b₂ := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hu₂]
    omega
  have hrev₂ : (revCoord r).1 < j * b₂ := by
    dsimp only [revCoord, j]
    have hmul : (srP b₁ b₂ T - u + 1) * b₂ + (u - 1) * b₂ = srP b₁ b₂ T * b₂ := by
      rw [← Nat.add_mul]
      have hidx : srP b₁ b₂ T - u + 1 + (u - 1) = srP b₁ b₂ T := by omega
      rw [hidx]
    omega
  have hsr : srDelayProfile b₁ b₂ T (revCoord r) = (srP b₁ b₂ T - u + 1) * b₁ :=
    srDelayProfile_eq_mul_of_mem_block hb₂ hj₁ (revCoord r) hrev₁ hrev₂
  rw [hrd, hsr]
  refine ⟨rfl, ?_⟩
  have hmul_le : (srP b₁ b₂ T - u) * b₁ ≤ (srP b₁ b₂ T - u) * b₂ :=
    Nat.mul_le_mul_left _ hb
  have hsplit_b₁ : (srP b₁ b₂ T - u + 1) * b₁ = (srP b₁ b₂ T - u) * b₁ + b₁ := by ring
  have hsplit_b₂ : u * b₂ + (srP b₁ b₂ T - u) * b₂ = srP b₁ b₂ T * b₂ := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hu₂]
  omega

/-- Universal coordinatewise delay-sum bound (proof of Theorem 4, lines 414–421):
when `b₁ ≤ b₂`, `b₁ + b₂ ≤ T`, and `(p + 1) * b₁ ≤ T - b₂`, every source coordinate
`s ∈ Fin (T - b₁)` experiences total SR + RD delay at most `T`. -/
theorem srDelayProfile_add_rdDelayProfile_revCoord_le {b₁ b₂ T : ℕ}
    (hb : b₁ ≤ b₂) (hb₂ : 0 < b₂) (hT : b₁ + b₂ ≤ T)
    (hcond : (srP b₁ b₂ T + 1) * b₁ ≤ T - b₂) (s : Fin (T - b₁)) :
    srDelayProfile b₁ b₂ T s + rdDelayProfile b₁ b₂ T (revCoord s) ≤ T := by
  let r := revCoord s
  have hgoal :
      srDelayProfile b₁ b₂ T s + rdDelayProfile b₁ b₂ T (revCoord s) =
        rdDelayProfile b₁ b₂ T r + srDelayProfile b₁ b₂ T (revCoord r) := by
    dsimp only [r]
    rw [revCoord_revCoord, Nat.add_comm]
  rw [hgoal]
  by_cases hr_q : r.1 < srQ b₁ b₂ T
  · exact (delay_sum_first_q_coords hb₂ hT hcond r hr_q).2
  · have hdecomp := sub_eq_srP_mul_add_srQ b₂ (by omega : b₁ < T)
    let u := (r.1 - srQ b₁ b₂ T) / b₂ + 1
    have hu₁ : 1 ≤ u := Nat.le_add_left 1 _
    have hu₂ : u ≤ srP b₁ b₂ T := by
      have hlt : r.1 - srQ b₁ b₂ T < srP b₁ b₂ T * b₂ := by omega
      exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hb₂).mpr hlt)
    have hr₁ : (u - 1) * b₂ + srQ b₁ b₂ T ≤ r.1 := by
      dsimp only [u]
      rw [Nat.add_sub_cancel]
      have hle := Nat.div_mul_le_self (r.1 - srQ b₁ b₂ T) b₂
      omega
    have hr₂ : r.1 < u * b₂ + srQ b₁ b₂ T := by
      dsimp only [u]
      have hdm := Nat.div_add_mod (r.1 - srQ b₁ b₂ T) b₂
      have hlt := Nat.mod_lt (r.1 - srQ b₁ b₂ T) hb₂
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      omega
    exact (delay_sum_block_coords hb hb₂ hT hu₁ hu₂ r hr₁ hr₂).2

/-! ### Theorem 4: Rate-Optimal TBSC for `b₁ < b₂` -/

/-- The `(b₁, b₂, T)` three-node streaming code construction for `b₁ < b₂` (\S III-A–C),
combining `srEncoder b₁ b₂ T`, `rdEncoder b₁ b₂ T`, and the decode-and-forward coordinate-reversing
relay map `dfRelay 0 (srEncoder b₁ b₂ T) (srDelayProfile b₁ b₂ T)` (eq. (10)). -/
noncomputable def tbscLt (R : Type*) [CommRing R] (b₁ b₂ T : ℕ) :
    ThreeNodeStreamingCode R (T - b₁) ((T - b₁) + b₂) :=
  dfTBSC (0 : R) (srEncoder b₁ b₂ T) (rdEncoder b₁ b₂ T) (srDelayProfile b₁ b₂ T)

/-- Binary `(b₁, b₂, T)` TBSC for `b₁ < b₂` over `ZMod 2` (\S III, Theorem 4). -/
noncomputable abbrev binaryTBSCLt (b₁ b₂ T : ℕ) :
    ThreeNodeStreamingCode (ZMod 2) (T - b₁) ((T - b₁) + b₂) :=
  tbscLt (ZMod 2) b₁ b₂ T

/-- Relay equation (10) for `tbscLt`: against any admissible sliding-window
`(b₁, T - b₂)` SR burst-erasure pattern `E₁`, the relay packet `R_r[t]` equals
`S_{k - 1 - r}[t - l_r b₁]` for `l_r b₁ ≤ t`. -/
theorem tbscLt_relay_eq {R : Type*} [CommRing R] {b₁ b₂ T : ℕ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hcond : (srP b₁ b₂ T + 1) * b₁ ≤ T - b₂)
    {E₁ : Set ℕ} (hE₁ : IsDCSWChannelPattern 0 b₁ (T - b₂) E₁)
    (S : ℕ → Fin (T - b₁) → R) (t : ℕ) (r : Fin (T - b₁)) :
    (tbscLt R b₁ b₂ T).relay (observeStream E₁ ((tbscLt R b₁ b₂ T).srEnc S)) t r =
      if relayShiftL b₁ b₂ T r * b₁ ≤ t then
        S (t - relayShiftL b₁ b₂ T r * b₁) (revCoord r)
      else 0 :=
  dfRelay_observeStream_eq (0 : R) (hasDelayProfile_srCode hb₁ hb₂ hcond) hE₁ S t r

/-- Validity of `tbscLt R b₁ b₂ T` as a `(b₁, b₂, T)` TBSC (Theorem 4). -/
theorem isValidTBSC_tbscLt {R : Type*} [CommRing R] {b₁ b₂ T : ℕ}
    (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂) (hT : b₁ + b₂ ≤ T)
    (hcond : (srP b₁ b₂ T + 1) * b₁ ≤ T - b₂) :
    IsValidTBSC b₁ b₂ T (tbscLt R b₁ b₂ T) := by
  have hb₂ : 0 < b₂ := Nat.lt_of_lt_of_le hb₁ hb
  exact isValidTBSC_dfTBSC (0 : R) hT
    (isCausalPacketEncoder_srEncoder b₁ b₂ T)
    (hasDelayProfile_srCode hb₁ hb₂ hcond)
    (isCausalPacketEncoder_rdEncoder b₁ b₂ T)
    (hasDelayProfile_rdCode hb₂ hT)
    (srDelayProfile_add_rdDelayProfile_revCoord_le hb hb₂ hT hcond)

/-- Rate of `tbscLt R b₁ b₂ T` is `(T - b₁) / (T - b₁ + b₂)`. -/
@[simp]
theorem rate_tbscLt (R : Type*) [CommRing R] (b₁ b₂ T : ℕ) :
    (tbscLt R b₁ b₂ T).rate = ((T - b₁ : ℕ) : ℚ) / ((T - b₁ + b₂ : ℕ) : ℚ) :=
  rfl

/-- **Theorem 4 (`\label{thm4}`, lines 407–424)**: When `0 < b₁ < b₂`, `b₁ + b₂ ≤ T`, and
`(p + 1) * b₁ ≤ T - b₂` (i.e. `(T - b₂) / b₁ ≥ p + 1 = ⌈(T - b₁) / b₂⌉`), `tbscLt R b₁ b₂ T`
is a rate-optimal `(b₁, b₂, T)` TBSC achieving rate
`(T - b₁) / (T - b₁ + b₂) = threeNodeRateBound b₁ b₂ T`. -/
theorem isRateOptimalTBSC_tbscLt (R : Type*) [CommRing R] {b₁ b₂ T : ℕ}
    (hb₁ : 0 < b₁) (hb : b₁ < b₂) (hT : b₁ + b₂ ≤ T)
    (hcond : (srP b₁ b₂ T + 1) * b₁ ≤ T - b₂) :
    IsRateOptimalTBSC b₁ b₂ T (tbscLt R b₁ b₂ T) := by
  refine ⟨by omega, isValidTBSC_tbscLt hb₁ ( le_of_lt hb) hT hcond, ?_⟩
  rw [rate_tbscLt, threeNodeRateBound_eq_left hb₁ (le_of_lt hb) hT]

/-- Binary specialization of **Theorem 4** over `ZMod 2`. -/
theorem isRateOptimalTBSC_binaryTBSCLt {b₁ b₂ T : ℕ}
    (hb₁ : 0 < b₁) (hb : b₁ < b₂) (hT : b₁ + b₂ ≤ T)
    (hcond : (srP b₁ b₂ T + 1) * b₁ ≤ T - b₂) :
    IsRateOptimalTBSC b₁ b₂ T (binaryTBSCLt b₁ b₂ T) :=
  isRateOptimalTBSC_tbscLt (ZMod 2) hb₁ hb hT hcond

/-- **Theorem 4** stated directly with the paper's rational ceiling constraint
`⌈(T - b₁) / b₂⌉ ≤ (T - b₂) / b₁` (\S III, line 207). -/
theorem isRateOptimalTBSC_binaryTBSCLt_of_ceil {b₁ b₂ T : ℕ}
    (hb₁ : 0 < b₁) (hb : b₁ < b₂) (hT : b₁ + b₂ ≤ T)
    (hceil : (⌈((T - b₁ : ℕ) : ℚ) / (b₂ : ℚ)⌉₊ : ℚ) ≤ ((T - b₂ : ℕ) : ℚ) / (b₁ : ℚ)) :
    IsRateOptimalTBSC b₁ b₂ T (binaryTBSCLt b₁ b₂ T) :=
  isRateOptimalTBSC_binaryTBSCLt hb₁ hb hT
    ((srP_cond_iff_rat_div_ge_ceil hb₁ (by omega) (by omega)).mpr hceil)

/-! ### Theorem 5: Dual Rate-Optimal TBSC for `b₂ < b₁` -/

/-- The dual `(b₁, b₂, T)` three-node streaming code construction for `b₂ < b₁` (Theorem 5,
lines 426–459), using the Section III-B code `rdEncoder b₂ b₁ T` as the
`(b₁, T - b₂)` SR code, the Section III-A code `srEncoder b₂ b₁ T` as the `(b₂, T - b₁)` RD code,
and the decode-and-forward coordinate-reversing relay map. -/
noncomputable def tbscGt (R : Type*) [CommRing R] (b₁ b₂ T : ℕ) :
    ThreeNodeStreamingCode R (T - b₂) ((T - b₂) + b₁) :=
  dfTBSC (0 : R) (rdEncoder b₂ b₁ T) (srEncoder b₂ b₁ T) (rdDelayProfile b₂ b₁ T)

/-- Binary `(b₁, b₂, T)` TBSC for `b₂ < b₁` over `ZMod 2` (Theorem 5). -/
noncomputable abbrev binaryTBSCGt (b₁ b₂ T : ℕ) :
    ThreeNodeStreamingCode (ZMod 2) (T - b₂) ((T - b₂) + b₁) :=
  tbscGt (ZMod 2) b₁ b₂ T

/-- Coordinatewise delay-sum bound for the dual `b₂ ≤ b₁` construction (proof of Theorem 5,
lines 430–459): `rdDelayProfile b₂ b₁ T s + srDelayProfile b₂ b₁ T (revCoord s) ≤ T`. -/
theorem rdDelayProfile_add_srDelayProfile_revCoord_le {b₁ b₂ T : ℕ}
    (hb : b₂ ≤ b₁) (hb₁ : 0 < b₁) (hT : b₁ + b₂ ≤ T)
    (hcond : (srP b₂ b₁ T + 1) * b₂ ≤ T - b₁) (s : Fin (T - b₂)) :
    rdDelayProfile b₂ b₁ T s + srDelayProfile b₂ b₁ T (revCoord s) ≤ T := by
  have hcomm : b₂ + b₁ ≤ T := by omega
  have h := srDelayProfile_add_rdDelayProfile_revCoord_le hb hb₁ hcomm hcond (revCoord s)
  rw [revCoord_revCoord, Nat.add_comm] at h
  exact h

/-- Validity of `tbscGt R b₁ b₂ T` as a `(b₁, b₂, T)` TBSC (Theorem 5). -/
theorem isValidTBSC_tbscGt {R : Type*} [CommRing R] {b₁ b₂ T : ℕ}
    (hb₂ : 0 < b₂) (hb : b₂ ≤ b₁) (hT : b₁ + b₂ ≤ T)
    (hcond : (srP b₂ b₁ T + 1) * b₂ ≤ T - b₁) :
    IsValidTBSC b₁ b₂ T (tbscGt R b₁ b₂ T) := by
  have hb₁ : 0 < b₁ := Nat.lt_of_lt_of_le hb₂ hb
  have hcomm : b₂ + b₁ ≤ T := by omega
  exact isValidTBSC_dfTBSC (0 : R) hT
    (isCausalPacketEncoder_rdEncoder b₂ b₁ T)
    (hasDelayProfile_rdCode hb₁ hcomm)
    (isCausalPacketEncoder_srEncoder b₂ b₁ T)
    (hasDelayProfile_srCode hb₂ hb₁ hcond)
    (rdDelayProfile_add_srDelayProfile_revCoord_le hb hb₁ hT hcond)

/-- Rate of `tbscGt R b₁ b₂ T` is `(T - b₂) / (T - b₂ + b₁)`. -/
@[simp]
theorem rate_tbscGt (R : Type*) [CommRing R] (b₁ b₂ T : ℕ) :
    (tbscGt R b₁ b₂ T).rate = ((T - b₂ : ℕ) : ℚ) / ((T - b₂ + b₁ : ℕ) : ℚ) :=
  rfl

/-- **Theorem 5 (`\label{thm5}`, lines 426–459)**: When `0 < b₂ < b₁`, `b₁ + b₂ ≤ T`, and
`(p' + 1) * b₂ ≤ T - b₁` (i.e. `(T - b₁) / b₂ ≥ ⌈(T - b₂) / b₁⌉`), `tbscGt R b₁ b₂ T` is a
rate-optimal `(b₁, b₂, T)` TBSC achieving rate
`(T - b₂) / (T - b₂ + b₁) = threeNodeRateBound b₁ b₂ T`. -/
theorem isRateOptimalTBSC_tbscGt (R : Type*) [CommRing R] {b₁ b₂ T : ℕ}
    (hb₂ : 0 < b₂) (hb : b₂ < b₁) (hT : b₁ + b₂ ≤ T)
    (hcond : (srP b₂ b₁ T + 1) * b₂ ≤ T - b₁) :
    IsRateOptimalTBSC b₁ b₂ T (tbscGt R b₁ b₂ T) := by
  refine ⟨by omega, isValidTBSC_tbscGt hb₂ (le_of_lt hb) hT hcond, ?_⟩
  rw [rate_tbscGt, threeNodeRateBound_eq_right hb₂ (le_of_lt hb) hT]

/-- Binary specialization of **Theorem 5** over `ZMod 2`. -/
theorem isRateOptimalTBSC_binaryTBSCGt {b₁ b₂ T : ℕ}
    (hb₂ : 0 < b₂) (hb : b₂ < b₁) (hT : b₁ + b₂ ≤ T)
    (hcond : (srP b₂ b₁ T + 1) * b₂ ≤ T - b₁) :
    IsRateOptimalTBSC b₁ b₂ T (binaryTBSCGt b₁ b₂ T) :=
  isRateOptimalTBSC_tbscGt (ZMod 2) hb₂ hb hT hcond

/-- **Theorem 5** stated directly with the paper's rational ceiling constraint
`⌈(T - b₂) / b₁⌉ ≤ (T - b₁) / b₂` (line 427). -/
theorem isRateOptimalTBSC_binaryTBSCGt_of_ceil {b₁ b₂ T : ℕ}
    (hb₂ : 0 < b₂) (hb : b₂ < b₁) (hT : b₁ + b₂ ≤ T)
    (hceil : (⌈((T - b₂ : ℕ) : ℚ) / (b₁ : ℚ)⌉₊ : ℚ) ≤ ((T - b₁ : ℕ) : ℚ) / (b₂ : ℚ)) :
    IsRateOptimalTBSC b₁ b₂ T (binaryTBSCGt b₁ b₂ T) :=
  isRateOptimalTBSC_binaryTBSCGt hb₂ hb hT
    ((srP_cond_iff_rat_div_ge_ceil hb₂ (by omega) (by omega)).mpr hceil)

/-! ### Remark 1 (Lines 461–465): Unified Constraint, Sufficient Condition, and Regime Comparison -/

/-- **Sufficient condition from Abstract, Introduction, and Remark 1 (lines 70, 115, 463)**:
for `0 < b₁ < b₂` and `b₁ + b₂ ≤ T`, the condition
`b₁ * b₂ ≤ (T - b₁ - b₂) * (b₂ - b₁)` (i.e. `T - b₁ - b₂ ≥ b₁ * b₂ / |b₁ - b₂|`)
implies the ceiling constraint `(srP b₁ b₂ T + 1) * b₁ ≤ T - b₂`. -/
theorem srP_cond_of_mul_le_diff {b₁ b₂ T : ℕ} (hb : b₁ < b₂) (hT : b₁ + b₂ ≤ T)
    (hsuff : b₁ * b₂ ≤ (T - b₁ - b₂) * (b₂ - b₁)) :
    (srP b₁ b₂ T + 1) * b₁ ≤ T - b₂ := by
  have hb₂ : 0 < b₂ := by omega
  have hdecomp := sub_eq_srP_mul_add_srQ b₂ (by omega : b₁ < T)
  have hq : 0 < srQ b₁ b₂ T := srQ_pos b₁ b₂ T
  have hp_le : (srP b₁ b₂ T + 1) * b₂ ≤ T - b₁ + b₂ := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hmul₁ : (srP b₁ b₂ T + 1) * b₁ * b₂ ≤ (T - b₁ + b₂) * b₁ := by
    calc
      (srP b₁ b₂ T + 1) * b₁ * b₂ = (srP b₁ b₂ T + 1) * b₂ * b₁ := by ring
      _ ≤ (T - b₁ + b₂) * b₁ := Nat.mul_le_mul_right b₁ hp_le
  have hmul₂ : (T - b₁ + b₂) * b₁ ≤ (T - b₂) * b₂ := by
    obtain ⟨g, hg⟩ : ∃ g, T = b₁ + b₂ + g := ⟨T - b₁ - b₂, by omega⟩
    obtain ⟨d, hd⟩ : ∃ d, b₂ = b₁ + d := ⟨b₂ - b₁, by omega⟩
    have hsuff' : b₁ * (b₁ + d) ≤ g * d := by
      have h1 : T - b₁ - b₂ = g := by omega
      have h2 : b₂ - b₁ = d := by omega
      rwa [h1, h2, hd] at hsuff
    have hL : T - b₁ + b₂ = g + 2 * (b₁ + d) := by omega
    have hR : T - b₂ = b₁ + g := by omega
    rw [hL, hR, hd]
    calc
      (g + 2 * (b₁ + d)) * b₁ = g * b₁ + b₁ * (b₁ + d) + b₁ * (b₁ + d) := by ring
      _ ≤ g * b₁ + b₁ * (b₁ + d) + g * d := Nat.add_le_add_left hsuff' _
      _ = (b₁ + g) * (b₁ + d) := by ring
  exact Nat.le_of_mul_le_mul_right (hmul₁.trans hmul₂) hb₂

/-- Rational formulation of the sufficient condition from the Abstract and Remark 1:
`T ≥ b₁ + b₂ + b₁ * b₂ / |b₁ - b₂|` for `0 < b₁ < b₂` implies `(srP b₁ b₂ T + 1) * b₁ ≤ T - b₂`. -/
theorem srP_cond_of_rat_ge {b₁ b₂ T : ℕ} (hb : b₁ < b₂)
    (hrat : (b₁ : ℚ) + (b₂ : ℚ) + ((b₁ : ℚ) * (b₂ : ℚ)) / |(b₁ : ℚ) - (b₂ : ℚ)| ≤ (T : ℚ)) :
    b₁ + b₂ ≤ T ∧ (srP b₁ b₂ T + 1) * b₁ ≤ T - b₂ := by
  have hdiff_pos : (0 : ℚ) < (b₂ : ℚ) - (b₁ : ℚ) := by
    have : (b₁ : ℚ) < (b₂ : ℚ) := by exact_mod_cast hb
    linarith
  have habs : |(b₁ : ℚ) - (b₂ : ℚ)| = (b₂ : ℚ) - (b₁ : ℚ) := by
    rw [abs_sub_comm, abs_of_pos hdiff_pos]
  rw [habs] at hrat
  have hdiv_nonneg : (0 : ℚ) ≤ ((b₁ : ℚ) * (b₂ : ℚ)) / ((b₂ : ℚ) - (b₁ : ℚ)) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (le_of_lt hdiff_pos)
  have hT_rat : (b₁ : ℚ) + (b₂ : ℚ) ≤ (T : ℚ) := by linarith
  have hT : b₁ + b₂ ≤ T := by exact_mod_cast hT_rat
  refine ⟨hT, srP_cond_of_mul_le_diff hb hT ?_⟩
  have hle_div : ((b₁ : ℚ) * (b₂ : ℚ)) / ((b₂ : ℚ) - (b₁ : ℚ)) ≤
      (T : ℚ) - (b₁ : ℚ) - (b₂ : ℚ) := by linarith
  have hmul_rat : (b₁ : ℚ) * (b₂ : ℚ) ≤
      ((T : ℚ) - (b₁ : ℚ) - (b₂ : ℚ)) * ((b₂ : ℚ) - (b₁ : ℚ)) :=
    (div_le_iff₀ hdiff_pos).mp hle_div
  have hcast₁ : ((T - b₁ - b₂ : ℕ) : ℚ) = (T : ℚ) - (b₁ : ℚ) - (b₂ : ℚ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  have hcast₂ : ((b₂ - b₁ : ℕ) : ℚ) = (b₂ : ℚ) - (b₁ : ℚ) := by
    rw [Nat.cast_sub (le_of_lt hb)]
  rw [← hcast₁, ← hcast₂] at hmul_rat
  exact_mod_cast hmul_rat

/-- **Abstract / Remark 1 main theorem for `b₁ < b₂`**: Under the sufficient condition
`T ≥ b₁ + b₂ + b₁ * b₂ / |b₁ - b₂|`, `binaryTBSCLt b₁ b₂ T` is a rate-optimal binary
`(b₁, b₂, T)` TBSC. -/
theorem isRateOptimalTBSC_binaryTBSCLt_of_rat_cond {b₁ b₂ T : ℕ}
    (hb₁ : 0 < b₁) (hb : b₁ < b₂)
    (hrat : (b₁ : ℚ) + (b₂ : ℚ) + ((b₁ : ℚ) * (b₂ : ℚ)) / |(b₁ : ℚ) - (b₂ : ℚ)| ≤ (T : ℚ)) :
    IsRateOptimalTBSC b₁ b₂ T (binaryTBSCLt b₁ b₂ T) := by
  rcases srP_cond_of_rat_ge hb hrat with ⟨hT, hcond⟩
  exact isRateOptimalTBSC_binaryTBSCLt hb₁ hb hT hcond

/-- **Abstract / Remark 1 main theorem for `b₂ < b₁`**: Under the sufficient condition
`T ≥ b₁ + b₂ + b₁ * b₂ / |b₁ - b₂|`, `binaryTBSCGt b₁ b₂ T` is a rate-optimal binary
`(b₁, b₂, T)` TBSC. -/
theorem isRateOptimalTBSC_binaryTBSCGt_of_rat_cond {b₁ b₂ T : ℕ}
    (hb₂ : 0 < b₂) (hb : b₂ < b₁)
    (hrat : (b₁ : ℚ) + (b₂ : ℚ) + ((b₁ : ℚ) * (b₂ : ℚ)) / |(b₁ : ℚ) - (b₂ : ℚ)| ≤ (T : ℚ)) :
    IsRateOptimalTBSC b₁ b₂ T (binaryTBSCGt b₁ b₂ T) := by
  have hrat' :
      (b₂ : ℚ) + (b₁ : ℚ) + ((b₂ : ℚ) * (b₁ : ℚ)) / |(b₂ : ℚ) - (b₁ : ℚ)| ≤ (T : ℚ) := by
    rw [abs_sub_comm, mul_comm (b₂ : ℚ) (b₁ : ℚ), add_comm (b₂ : ℚ) (b₁ : ℚ)]
    exact hrat
  rcases srP_cond_of_rat_ge hb hrat' with ⟨hT, hcond⟩
  exact isRateOptimalTBSC_binaryTBSCGt hb₂ hb (by omega) hcond

/-- **Unified Remark 1 Theorem (lines 461–463)**: For any `0 < b₁`, `0 < b₂` with `b₁ ≠ b₂` and
`b₁ + b₂ ≤ T` satisfying the unified constraint
`(srP (min b₁ b₂) (max b₁ b₂) T + 1) * min b₁ b₂ ≤ T - max b₁ b₂`,
there exists an explicit rate-optimal binary `(b₁, b₂, T)` TBSC. -/
theorem exists_rateOptimalBinaryTBSC_of_unified_cond {b₁ b₂ T : ℕ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hne : b₁ ≠ b₂) (hT : b₁ + b₂ ≤ T)
    (hcond : (srP (min b₁ b₂) (max b₁ b₂) T + 1) * min b₁ b₂ ≤ T - max b₁ b₂) :
    ∃ (k n : ℕ) (C : ThreeNodeStreamingCode (ZMod 2) k n),
      IsRateOptimalTBSC b₁ b₂ T C := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)] at hcond
    exact ⟨T - b₁, (T - b₁) + b₂, binaryTBSCLt b₁ b₂ T,
      isRateOptimalTBSC_binaryTBSCLt hb₁ hlt hT hcond⟩
  · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)] at hcond
    exact ⟨T - b₂, (T - b₂) + b₁, binaryTBSCGt b₁ b₂ T,
      isRateOptimalTBSC_binaryTBSCGt hb₂ hgt hT hcond⟩

/-- **Unified Abstract / Introduction / Remark 1 Theorem (lines 70, 115, 463)**: For any
`0 < b₁`, `0 < b₂` with `b₁ ≠ b₂` satisfying `T ≥ b₁ + b₂ + b₁ * b₂ / |b₁ - b₂|`, there exists
an explicit rate-optimal binary `(b₁, b₂, T)` TBSC. -/
theorem exists_rateOptimalBinaryTBSC_of_rat_cond {b₁ b₂ T : ℕ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hne : b₁ ≠ b₂)
    (hrat : (b₁ : ℚ) + (b₂ : ℚ) + ((b₁ : ℚ) * (b₂ : ℚ)) / |(b₁ : ℚ) - (b₂ : ℚ)| ≤ (T : ℚ)) :
    ∃ (k n : ℕ) (C : ThreeNodeStreamingCode (ZMod 2) k n),
      IsRateOptimalTBSC b₁ b₂ T C := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨T - b₁, (T - b₁) + b₂, binaryTBSCLt b₁ b₂ T,
      isRateOptimalTBSC_binaryTBSCLt_of_rat_cond hb₁ hlt hrat⟩
  · exact ⟨T - b₂, (T - b₂) + b₁, binaryTBSCGt b₁ b₂ T,
      isRateOptimalTBSC_binaryTBSCGt_of_rat_cond hb₂ hgt hrat⟩

/-- **Remark 1 parameter regime comparison for `b₁ = 2, b₂ = 3` (lines 463–464)**:
for `T ≥ 5`, our constraint `(srP 2 3 T + 1) * 2 ≤ T - 3` holds if and only if `T = 5 ∨ 7 ≤ T`
(in particular holding for `T = 7`, which is excluded by Singhvi et al.'s divisibility constraint
`3 ∣ (T - 5)`). -/
theorem remark1_regime_two_three (T : ℕ) (hT : 5 ≤ T) :
    ((srP 2 3 T + 1) * 2 ≤ T - 3 ↔ (T = 5 ∨ 7 ≤ T)) ∧ ¬ (3 ∣ (7 - 5)) := by
  rw [srP_def]
  omega

/-- Non-vacuous instantiation of Remark 1 at the boundary parameter `(b₁, b₂, T) = (2, 3, 5)`
over `ZMod 2` (where `q = b₂ = 3`). -/
theorem isRateOptimalTBSC_example_two_three_five :
    IsRateOptimalTBSC 2 3 5 (binaryTBSCLt 2 3 5) :=
  isRateOptimalTBSC_binaryTBSCLt (by decide) (by decide) (by decide) (by decide)

/-! ### Section IV: Concrete Example (`b₁ = 2`, `b₂ = 3`, `T = 7`) -/

/-- Optimal rate `R = (7 - 2) / (7 - 2 + 3) = 5 / 8` for `(b₁, b₂, T) = (2, 3, 7)`
(\S IV, line 472). -/
theorem example_two_three_seven_rate :
    threeNodeRateBound 2 3 7 = 5 / 8 ∧ (binaryTBSCLt 2 3 7).rate = 5 / 8 := by
  rw [threeNodeRateBound_eq_left (by decide) (by decide) (by decide), rate_tbscLt]
  norm_num

/-- Division parameters `p = 1` and `q = 2` for `(b₁, b₂, T) = (2, 3, 7)`
(`T - b₁ = 5 = 1 * 3 + 2`). -/
theorem example_two_three_seven_pq : srP 2 3 7 = 1 ∧ srQ 2 3 7 = 2 := by
  decide

/-- In Section IV (`b₁ = 2, b₂ = 3, T = 7`), the SR parity matrices `P₁` and `P₃` vanish, `P₂`
has `I₃` in the top `3` rows, and `P₄` has `(I₂  0)` in the bottom `2` rows (lines 483–493). -/
theorem example_srParityMatrices_two_three_seven :
    srParityMatrix (R := ZMod 2) 2 3 7 1 = 0 ∧
    srParityMatrix (R := ZMod 2) 2 3 7 3 = 0 ∧
    (∀ (r : Fin 5) (c : Fin 3),
      srParityMatrix (R := ZMod 2) 2 3 7 2 r c = if r.1 = c.1 then 1 else 0) ∧
    (∀ (r : Fin 5) (c : Fin 3),
      srParityMatrix (R := ZMod 2) 2 3 7 4 r c = if r.1 = 3 + c.1 then 1 else 0) :=
  ⟨by ext r c; fin_cases r <;> fin_cases c <;> rfl,
   by ext r c; fin_cases r <;> fin_cases c <;> rfl,
   fun r c ↦ by fin_cases r <;> fin_cases c <;> rfl,
   fun r c ↦ by fin_cases r <;> fin_cases c <;> rfl⟩

/-- The SR delay profile for `(b₁, b₂, T) = (2, 3, 7)` is `(2, 2, 2, 4, 4)` (\S IV, line 493). -/
theorem example_srDelayProfile_two_three_seven :
    srDelayProfile 2 3 7 = ![2, 2, 2, 4, 4] := by
  ext r
  fin_cases r <;> rfl

/-- In Section IV (`b₁ = 2, b₂ = 3, T = 7`), the RD parity matrices `P'₁, ..., P'₅` over `ZMod 2`
match the explicit matrices displayed on lines 505–521. -/
theorem example_rdParityMatrices_two_three_seven :
    (∀ (r : Fin 5) (c : Fin 3),
      rdParityMatrix (R := ZMod 2) 2 3 7 1 r c = if r.1 = 0 ∧ c.1 = 2 then 1 else 0) ∧
    (∀ (r : Fin 5) (c : Fin 3),
      rdParityMatrix (R := ZMod 2) 2 3 7 2 r c = if r.1 = 1 ∧ c.1 = 2 then 1 else 0) ∧
    (∀ (r : Fin 5) (c : Fin 3),
      rdParityMatrix (R := ZMod 2) 2 3 7 3 r c = if r.1 < 2 ∧ r.1 = c.1 then 1 else 0) ∧
    rdParityMatrix (R := ZMod 2) 2 3 7 4 = 0 ∧
    (∀ (r : Fin 5) (c : Fin 3),
      rdParityMatrix (R := ZMod 2) 2 3 7 5 r c = if r.1 = 2 + c.1 then 1 else 0) :=
  ⟨fun r c ↦ by fin_cases r <;> fin_cases c <;> rfl,
   fun r c ↦ by fin_cases r <;> fin_cases c <;> rfl,
   fun r c ↦ by fin_cases r <;> fin_cases c <;> rfl,
   by ext r c; fin_cases r <;> fin_cases c <;> rfl,
   fun r c ↦ by fin_cases r <;> fin_cases c <;> rfl⟩

/-- The RD delay profile for `(b₁, b₂, T) = (2, 3, 7)` is `(3, 3, 5, 5, 5)` (\S IV, line 522). -/
theorem example_rdDelayProfile_two_three_seven :
    rdDelayProfile 2 3 7 = ![3, 3, 5, 5, 5] := by
  ext r
  fin_cases r <;> rfl

/-- In the Section IV Example (`b₁ = 2, b₂ = 3, T = 7`), using the decode-and-forward relay with
reversed coordinate ordering, every coordinate `s ∈ Fin 5` experiences an exact total delay of
`7` (\S IV, line 522). -/
theorem example_total_delay_two_three_seven (s : Fin 5) :
    srDelayProfile 2 3 7 s + rdDelayProfile 2 3 7 (revCoord s) = 7 := by
  fin_cases s <;> rfl

/-- Non-vacuous instantiation of **Theorem 4** on the Section IV Example
`(b₁, b₂, T) = (2, 3, 7)` over `ZMod 2`. -/
theorem isRateOptimalTBSC_example_two_three_seven :
    IsRateOptimalTBSC 2 3 7 (binaryTBSCLt 2 3 7) :=
  isRateOptimalTBSC_binaryTBSCLt (by decide) (by decide) (by decide) (by decide)

/-- Non-vacuous instantiation of **Theorem 5** on the dual parameters
`(b₁, b₂, T) = (3, 2, 7)` over `ZMod 2`. -/
theorem isRateOptimalTBSC_example_three_two_seven :
    IsRateOptimalTBSC 3 2 7 (binaryTBSCGt 3 2 7) :=
  isRateOptimalTBSC_binaryTBSCGt (by decide) (by decide) (by decide) (by decide)

end Papers.arxiv_2509_06912
