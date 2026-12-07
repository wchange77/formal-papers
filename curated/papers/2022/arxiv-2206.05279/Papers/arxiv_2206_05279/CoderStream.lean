module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ning Kang, Shanzhao Qiu, Shifeng Zhang,
Zhenguo Li, Shutao Xia, "PILC: Practical Image Lossless Compression with an End-to-end GPU
Oriented Neural Framework", arXiv:2206.05279 (v1), https://arxiv.org/abs/2206.05279.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2206_05279.CoderDesign

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Modified rANS and ANS-AI Algorithms and Stream Coding (`arXiv:2206.05279v1`)

Formalization of Algorithms 1–4 and multi-symbol semi-dynamic stream coding from Section 3.2 of
Ning Kang, Shanzhao Qiu, Shifeng Zhang, Zhenguo Li, and Shutao Xia, *PILC: Practical Image
Lossless Compression with an End-to-end GPU Oriented Neural Framework* (`arXiv:2206.05279v1`):

1. **Modified rANS `while`-loop normalization and single-step coders**:
   Formalization of the iterative `while S ≥ P_x * 2` normalization loop (`modRansNormalizeLoop`),
   the `while S < 2^M` renormalization loop (`modRansRenormalizeLoop`, `modRansRenormalizeWhile`),
   step-by-step proof that every intermediate state stays `< 2^M` before entering `[2^M, 2^{M+1})`
   at step `b = M - Nat.log 2 q`, their closed-form dyadic characterizations, and the single-step
   Modified rANS encoder `modRansEncodeStep` and decoder `modRansDecodeStep` on unshifted states
   $S_0 \in [0, 2^M)$.
2. **ANS-AI single-step table-driven coder**:
   Formalization of `ansAiEncodeStep`, `ansAiDecodeSymbol`, `ansAiDecodeBitCount`,
   `ansAiDecodeBaseState`, and `ansAiDecodeStep` on shifted states $S \in [2^M, 2^{M+1})$,
   proving numerical equivalence with Modified rANS (`ansAiEncodeStep_eq_modRansEncodeStep_shift`,
   `modRansDecodeStep_eq_ansAiDecodeStep_shift`) and exact two-sided single-step invertibility
   (`ansAiDecodeStep_ansAiEncodeStep`, `modRansDecodeStep_modRansEncodeStep`).
3. **Multi-symbol semi-dynamic LIFO bitstream encoding and decoding**:
   Formalization of `ansAiEncodeStream` and `ansAiDecodeStream`, proving state-interval
   invariance (`ansAiEncodeStream_state_mem_Ico`), concatenation laws, and exact LIFO and
   forward-order multi-symbol round-trip recovery (`ansAiDecodeStream_ansAiEncodeStream`,
   `ansAiDecodeStream_forward_ansAiEncodeStream`).

## Main declarations

- `Papers.arxiv_2206_05279.modRansNormalizeLoop`,
  `Papers.arxiv_2206_05279.modRansNormalizeLoop_eq`,
  `Papers.arxiv_2206_05279.modRansRenormalizeLoop`,
  `Papers.arxiv_2206_05279.modRansRenormalizeLoop_eq`,
  `Papers.arxiv_2206_05279.modRansRenormalizeWhile`,
  `Papers.arxiv_2206_05279.modRansRenormalize_intermediate_lt`,
  `Papers.arxiv_2206_05279.modRansRenormalize_final_mem_Ico`,
  `Papers.arxiv_2206_05279.modRansRenormalizeWhile_eq`.
- `Papers.arxiv_2206_05279.modRansEncodeStep`, `Papers.arxiv_2206_05279.modRansDecodeStep`,
  `Papers.arxiv_2206_05279.ansAiEncodeStep`, `Papers.arxiv_2206_05279.ansAiDecodeSymbol`,
  `Papers.arxiv_2206_05279.ansAiDecodeBitCount`,
  `Papers.arxiv_2206_05279.ansAiDecodeBaseState`, `Papers.arxiv_2206_05279.ansAiDecodeStep`,
  `Papers.arxiv_2206_05279.ansAiEncodeStep_eq_modRansEncodeStep_shift`,
  `Papers.arxiv_2206_05279.modRansDecodeStep_eq_ansAiDecodeStep_shift`,
  `Papers.arxiv_2206_05279.modRansDecodeStep_modRansEncodeStep`,
  `Papers.arxiv_2206_05279.ansAiDecodeStep_ansAiEncodeStep`.
- `Papers.arxiv_2206_05279.ansAiEncodeStream`, `Papers.arxiv_2206_05279.ansAiDecodeStream`,
  `Papers.arxiv_2206_05279.ansAiEncodeStream_state_mem_Ico`,
  `Papers.arxiv_2206_05279.ansAiDecodeStream_ansAiEncodeStream`,
  `Papers.arxiv_2206_05279.ansAiDecodeStream_forward_ansAiEncodeStream`.

## Source correspondence

In `arxiv.tex`:
- Section 3.2 (, , ,
  , lines 425–492): `modRansNormalizeLoop`,
  `modRansRenormalizeLoop`, `modRansRenormalizeWhile`, `modRansEncodeStep`, `modRansDecodeStep`,
  `ansAiEncodeStep`, `ansAiDecodeSymbol`, `ansAiDecodeBitCount`, `ansAiDecodeBaseState`,
  `ansAiDecodeStep`, `ansAiEncodeStep_eq_modRansEncodeStep_shift`,
  `modRansDecodeStep_eq_ansAiDecodeStep_shift`, `modRansDecodeStep_modRansEncodeStep`,
  `ansAiDecodeStep_ansAiEncodeStep`, `ansAiEncodeStream`, `ansAiDecodeStream`,
  `ansAiDecodeStream_ansAiEncodeStream`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_05279

open scoped BigOperators
open Finset

/-! ### Modified rANS `while`-Loop Normalization (Algorithms 1 & 2) -/

/-- Iterative `while S ≥ P_x * 2` normalization loop in Modified rANS encoding
(, lines 430–433): repeatedly pushes `S % 2` onto the LIFO bit stack
and halves `S` until `S < P_x * 2` (guarded by `1 ≤ Px` for well-founded termination), returning
`(bitCount, pushedBits, normalizedState)`. -/
def modRansNormalizeLoop (Px S : ℕ) : ℕ × ℕ × ℕ :=
  if h : 1 ≤ Px ∧ Px * 2 ≤ S then
    let recRes := modRansNormalizeLoop Px (S / 2)
    (recRes.1 + 1, recRes.2.1 * 2 + S % 2, recRes.2.2)
  else
    (0, 0, S)
termination_by S
decreasing_by
  omega

/-- Closed-form dyadic evaluation of `modRansNormalizeLoop Px S`: when `1 ≤ Px` and `Px ≤ S`, the
loop executes `b = Nat.log 2 (S / Px)` iterations, pushes the `b`-bit block `S % 2 ^ b` in LIFO
order, and terminates at `S / 2 ^ b`. -/
theorem modRansNormalizeLoop_eq {Px S : ℕ} (hPx : 1 ≤ Px) (hS : Px ≤ S) :
    modRansNormalizeLoop Px S =
      (Nat.log 2 (S / Px), S % 2 ^ Nat.log 2 (S / Px), S / 2 ^ Nat.log 2 (S / Px)) := by
  induction S using Nat.strongRecOn with
  | ind S ih =>
    unfold modRansNormalizeLoop
    by_cases hge : Px * 2 ≤ S
    · rw [dite_eq_left_of_eq_true (eq_true ⟨hPx, hge⟩)]
      have hhalf_lt : S / 2 < S := Nat.div_lt_self (by omega) (by decide)
      have hhalf_ge : Px ≤ S / 2 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
      have ih' := ih (S / 2) hhalf_lt hhalf_ge
      rw [ih']
      have hdiv_ge2 : 2 ≤ S / Px := (Nat.le_div_iff_mul_le hPx).mpr (by omega)
      set b := Nat.log 2 (S / 2 / Px)
      have hlog_eq : Nat.log 2 (S / Px) = b + 1 := by
        have hstep : S / 2 / Px = (S / Px) / 2 := by
          rw [Nat.div_div_eq_div_mul, Nat.mul_comm 2 Px, ← Nat.div_div_eq_div_mul]
        have hb : b = Nat.log 2 (S / Px) - 1 := by
          dsimp only [b]
          rw [hstep, Nat.log_div_base]
        have hlog_pos : 1 ≤ Nat.log 2 (S / Px) := by
          calc 1 = Nat.log 2 (2 ^ 1) := (Nat.log_pow (by decide) 1).symm
            _ ≤ Nat.log 2 (S / Px) := Nat.log_mono_right hdiv_ge2
        omega
      rw [hlog_eq]
      have hdiv2 : S / 2 / 2 ^ b = S / 2 ^ (b + 1) := by
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
      have hmod2 : (S / 2 % 2 ^ b) * 2 + S % 2 = S % 2 ^ (b + 1) := by
        have hlt_b : S / 2 % 2 ^ b < 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos b)
        have hlt_s : S % 2 < 2 := Nat.mod_lt S (by decide)
        have hdecomp : S = 2 ^ (b + 1) * (S / 2 / 2 ^ b) + ((S / 2 % 2 ^ b) * 2 + S % 2) := by
          have h1 := Nat.div_add_mod S 2
          have h2 := Nat.div_add_mod (S / 2) (2 ^ b)
          rw [Nat.pow_succ']
          linarith [show (2 * 2 ^ b) * (S / 2 / 2 ^ b) = 2 * (2 ^ b * (S / 2 / 2 ^ b)) by ring]
        have hlt_rem : (S / 2 % 2 ^ b) * 2 + S % 2 < 2 ^ (b + 1) := by
          rw [Nat.pow_succ']
          omega
        conv_rhs => rw [hdecomp]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_rem]
      exact Prod.ext rfl (Prod.ext hmod2 hdiv2)
    · rw [dite_eq_right_of_eq_false (eq_false (fun h ↦ hge h.2))]
      have hlt : S < Px * 2 := Nat.lt_of_not_le hge
      have hdiv1 : S / Px = 1 := by
        have h1 : 1 ≤ S / Px := (Nat.le_div_iff_mul_le hPx).mpr (by omega)
        have h2 : S / Px < 2 := (Nat.div_lt_iff_lt_mul hPx).mpr (by omega)
        omega
      rw [hdiv1, Nat.log_one_right, pow_zero, Nat.mod_one, Nat.div_one]

/-- Iterative `while S < 2 ^ M` renormalization loop in Modified rANS decoding
(, lines 445–447): pops `b` bits from the LIFO bitstream `bits` via
`S * 2 + (bits / 2 ^ (b - 1)) % 2` until `b = 0`. -/
def modRansRenormalizeLoop (S bits : ℕ) : ℕ → ℕ
  | 0 => S
  | b + 1 => modRansRenormalizeLoop (S * 2 + (bits / 2 ^ b) % 2) bits b

private lemma modRansRenormalizeLoop_congr {bits₁ bits₂ b : ℕ}
    (h : ∀ j < b, (bits₁ / 2 ^ j) % 2 = (bits₂ / 2 ^ j) % 2) (S : ℕ) :
    modRansRenormalizeLoop S bits₁ b = modRansRenormalizeLoop S bits₂ b := by
  induction b generalizing S with
  | zero =>
    unfold modRansRenormalizeLoop
    rfl
  | succ k ih =>
    rw [modRansRenormalizeLoop, modRansRenormalizeLoop, h k (Nat.lt_succ_self k)]
    exact ih (fun j hj ↦ h j (Nat.lt_trans hj (Nat.lt_succ_self k))) _

/-- Closed-form evaluation of `modRansRenormalizeLoop S bits b`: popping `b` LIFO bits from
`bits < 2 ^ b` reconstructs `S * 2 ^ b + bits`. -/
theorem modRansRenormalizeLoop_eq (S bits b : ℕ) (hbits : bits < 2 ^ b) :
    modRansRenormalizeLoop S bits b = S * 2 ^ b + bits := by
  induction b generalizing S bits with
  | zero =>
    have hb0 : bits = 0 := by omega
    subst hb0
    rw [modRansRenormalizeLoop, pow_zero, mul_one, Nat.add_zero]
  | succ b ih =>
    rw [modRansRenormalizeLoop]
    have hrem : bits % 2 ^ b < 2 ^ b := Nat.mod_lt bits (Nat.two_pow_pos b)
    have hdiv_lt : bits / 2 ^ b < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b), ← Nat.pow_succ']
      exact hbits
    have htop : (bits / 2 ^ b) % 2 = bits / 2 ^ b := Nat.mod_eq_of_lt hdiv_lt
    have hcongr : ∀ j < b, (bits / 2 ^ j) % 2 = ((bits % 2 ^ b) / 2 ^ j) % 2 := by
      intro j hj
      have hpow : 2 ^ b = 2 ^ j * 2 ^ (b - j) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hj)]
      have h1 : (bits % 2 ^ b) / 2 ^ j = (bits / 2 ^ j) % 2 ^ (b - j) := by
        rw [hpow, Nat.mod_mul_right_div_self]
      rw [h1]
      obtain ⟨m, hm⟩ : ∃ m, b - j = m + 1 := ⟨b - j - 1, by omega⟩
      rw [hm, Nat.pow_succ', Nat.mod_mul_right_mod]
    rw [htop, modRansRenormalizeLoop_congr hcongr, ih _ _ hrem]
    have hdecomp := Nat.div_add_mod bits (2 ^ b)
    rw [Nat.pow_succ']
    ring_nf at hdecomp ⊢
    omega

/-- Literal `while S < 2 ^ M` renormalization loop for Modified rANS decoding
(, lines 445–447): pops the next LIFO bit `(bits / 2 ^ k) % 2` and
doubles `S` while `S < 2 ^ M`, halting immediately once `2 ^ M ≤ S`. -/
def modRansRenormalizeWhile (M S bits : ℕ) : ℕ → ℕ
  | 0 => S
  | k + 1 =>
      if S < 2 ^ M then
        modRansRenormalizeWhile M (S * 2 + (bits / 2 ^ k) % 2) bits k
      else S

/-- Every intermediate state visited during `modRansRenormalizeLoop` stays strictly below `2 ^ M`:
for `b = M - Nat.log 2 q`, `bits < 2 ^ b`, and any iteration index `j < b`, the intermediate state
after `j` pops equals `q * 2 ^ j + bits / 2 ^ (b - j)` and satisfies `< 2 ^ M`
(, line 445). -/
theorem modRansRenormalize_intermediate_lt {M q bits b j : ℕ}
    (hb : b = M - Nat.log 2 q) (hbits : bits < 2 ^ b) (hj : j < b) :
    q * 2 ^ j + bits / 2 ^ (b - j) < 2 ^ M := by
  have hlog_lt : Nat.log 2 q < M := by omega
  have hq_lt : q < 2 ^ (Nat.log 2 q + 1) := Nat.lt_pow_succ_log_self (by decide) q
  have hbits_div : bits / 2 ^ (b - j) < 2 ^ j := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (b - j)), ← Nat.pow_add,
      Nat.add_sub_cancel' (Nat.le_of_lt hj)]
    exact hbits
  have hmul : (q + 1) * 2 ^ j ≤ 2 ^ M := by
    calc (q + 1) * 2 ^ j ≤ 2 ^ (Nat.log 2 q + 1) * 2 ^ j := Nat.mul_le_mul_right _ hq_lt
      _ = 2 ^ (Nat.log 2 q + 1 + j) := by rw [← Nat.pow_add]
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (by omega)
  linarith [show (q + 1) * 2 ^ j = q * 2 ^ j + 2 ^ j by ring]

/-- After popping all `b = M - Nat.log 2 q` bits (`bits < 2 ^ b`) from `1 ≤ q ≤ 2 ^ M`, the
renormalized state `q * 2 ^ b + bits` enters `[2 ^ M, 2 ^ (M + 1))`, terminating the
`while S < 2 ^ M` loop in Algorithm 2. -/
theorem modRansRenormalize_final_mem_Ico {M q bits b : ℕ}
    (hq_pos : 1 ≤ q) (hq_le : q ≤ 2 ^ M) (hb : b = M - Nat.log 2 q)
    (hbits : bits < 2 ^ b) :
    2 ^ M ≤ q * 2 ^ b + bits ∧ q * 2 ^ b + bits < 2 ^ (M + 1) := by
  have hq_lt : q < 2 ^ (Nat.log 2 q + 1) := Nat.lt_pow_succ_log_self (by decide) q
  have hlog_le : Nat.log 2 q ≤ M := by
    calc Nat.log 2 q ≤ Nat.log 2 (2 ^ M) := Nat.log_mono_right hq_le
      _ = M := Nat.log_pow (by decide) M
  have hlo : 2 ^ M ≤ q * 2 ^ b := by
    simpa [hb, ansAiShiftExp_def] using (ansAiShiftExp_spec hq_pos hq_le).1
  have hhi : (q + 1) * 2 ^ b ≤ 2 ^ (M + 1) := by
    calc (q + 1) * 2 ^ b ≤ 2 ^ (Nat.log 2 q + 1) * 2 ^ b := Nat.mul_le_mul_right _ hq_lt
      _ = 2 ^ (Nat.log 2 q + 1 + b) := by rw [← Nat.pow_add]
      _ = 2 ^ (M + 1) := by congr 1; omega
  refine ⟨by omega, ?_⟩
  linarith [show (q + 1) * 2 ^ b = q * 2 ^ b + 2 ^ b by ring]

private lemma modRansRenormalizeWhile_from_step {M q bits b : ℕ}
    (hb : b = M - Nat.log 2 q) (hbits : bits < 2 ^ b) :
    ∀ k ≤ b, modRansRenormalizeWhile M (q * 2 ^ (b - k) + bits / 2 ^ k) bits k =
      q * 2 ^ b + bits := by
  intro k hk
  induction k with
  | zero =>
    rw [Nat.sub_zero, pow_zero, Nat.div_one]
    unfold modRansRenormalizeWhile
    rfl
  | succ k ih =>
    rw [modRansRenormalizeWhile]
    have hlt_raw := modRansRenormalize_intermediate_lt (j := b - (k + 1)) hb hbits (by omega)
    have hsub : b - (b - (k + 1)) = k + 1 := by omega
    rw [hsub] at hlt_raw
    simp only [hlt_raw, ↓reduceIte]
    have hstep : (q * 2 ^ (b - (k + 1)) + bits / 2 ^ (k + 1)) * 2 + (bits / 2 ^ k) % 2 =
        q * 2 ^ (b - k) + bits / 2 ^ k := by
      have hpow : 2 ^ (b - k) = 2 ^ (b - (k + 1)) * 2 := by
        rw [← Nat.pow_succ]
        congr 1
        omega
      have hdiv2 : bits / 2 ^ (k + 1) = (bits / 2 ^ k) / 2 := by
        rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
      have hdm := Nat.div_add_mod (bits / 2 ^ k) 2
      rw [hpow, hdiv2]
      linarith [show (q * 2 ^ (b - (k + 1)) + (bits / 2 ^ k) / 2) * 2 + (bits / 2 ^ k) % 2 =
        q * (2 ^ (b - (k + 1)) * 2) + (2 * ((bits / 2 ^ k) / 2) + (bits / 2 ^ k) % 2) by ring]
    rw [hstep]
    exact ih (Nat.le_of_succ_le hk)

/-- Exact equivalence between the literal `while S < 2 ^ M` loop `modRansRenormalizeWhile` and
`modRansRenormalizeLoop` (hence `q * 2 ^ b + bits`) whenever `b = M - Nat.log 2 q` and
`bits < 2 ^ b`. -/
theorem modRansRenormalizeWhile_eq {M q bits b : ℕ}
    (hb : b = M - Nat.log 2 q) (hbits : bits < 2 ^ b) :
    modRansRenormalizeWhile M q bits b = modRansRenormalizeLoop q bits b := by
  have h0 : q * 2 ^ (b - b) + bits / 2 ^ b = q := by
    rw [Nat.sub_self, pow_zero, mul_one, Nat.div_eq_zero_iff.mpr (Or.inr hbits), Nat.add_zero]
  have hw := modRansRenormalizeWhile_from_step hb hbits b le_rfl
  rw [h0] at hw
  exact hw.trans (modRansRenormalizeLoop_eq q bits b hbits).symm

/-! ### Section 3.2: Modified rANS and ANS-AI Single-Step Coders (Algorithms 1–4) -/

/-- Single-symbol encoding step of Modified rANS (, Algorithm 1), operating
on unshifted states $S_0 \in [0, 2^M)$: shifts $S \gets S_0 + 2^M$, halves $S$ while
$S \ge P_x \cdot 2$ ($b = \mathrm{Nat.log}\, 2\, (S / P_x)$ times) while pushing the last $b$ bits
$S \bmod 2^b$ to the stream, and applies the post-addition $\lfloor S / 2^b \rfloor - P_x + C_x$. -/
def modRansEncodeStep {X : ℕ} (M : ℕ) (P : Fin X → ℕ) (x : Fin X) (S₀ : ℕ) : ℕ × ℕ × ℕ :=
  let S := S₀ + 2 ^ M
  let b := Nat.log 2 (S / P x)
  (b, S % 2 ^ b, S / 2 ^ b - P x + cdf P x)

/-- Definitional unfolding of `modRansEncodeStep`. -/
lemma modRansEncodeStep_def {X : ℕ} (M : ℕ) (P : Fin X → ℕ) (x : Fin X) (S₀ : ℕ) :
    modRansEncodeStep M P x S₀ =
      (Nat.log 2 ((S₀ + 2 ^ M) / P x),
        (S₀ + 2 ^ M) % 2 ^ Nat.log 2 ((S₀ + 2 ^ M) / P x),
        (S₀ + 2 ^ M) / 2 ^ Nat.log 2 ((S₀ + 2 ^ M) / P x) - P x + cdf P x) := by
  unfold modRansEncodeStep
  rfl

/-- Exact equivalence between `modRansEncodeStep` and executing Steps 1–5 of Algorithm 1 via
`modRansNormalizeLoop`. -/
theorem modRansEncodeStep_eq_loop {X : ℕ} (M : ℕ) (P : Fin X → ℕ) (x : Fin X) (S₀ : ℕ)
    (hPx_pos : 1 ≤ P x) (hPx_le : P x ≤ 2 ^ M) :
    let loop := modRansNormalizeLoop (P x) (S₀ + 2 ^ M)
    modRansEncodeStep M P x S₀ = (loop.1, loop.2.1, loop.2.2 - P x + cdf P x) := by
  have hle : P x ≤ S₀ + 2 ^ M := le_trans hPx_le (Nat.le_add_left _ _)
  rw [modRansEncodeStep_def, modRansNormalizeLoop_eq hPx_pos hle]

/-- Single-symbol encoding step of ANS-AI (, Algorithm 3), operating
directly on shifted states $S \in [2^M, 2^{M+1})$: computes
$b = \lfloor (\delta[d, x] + S) / 2^M \rfloor$, pushes the last $b$ bits $S \bmod 2^b$ to the
stream, and updates the state to $\lfloor S / 2^b \rfloor + \phi[d, x]$. -/
def ansAiEncodeStep {X : ℕ} (M : ℕ) (P : Fin X → ℕ) (x : Fin X) (S : ℕ) : ℕ × ℕ × ℕ :=
  let b := ansAiBitCount M (P x) S
  (b, S % 2 ^ b, S / 2 ^ b + ansAiPhi M (P x) (cdf P x))

/-- Definitional unfolding of `ansAiEncodeStep`. -/
lemma ansAiEncodeStep_def {X : ℕ} (M : ℕ) (P : Fin X → ℕ) (x : Fin X) (S : ℕ) :
    ansAiEncodeStep M P x S =
      (ansAiBitCount M (P x) S,
        S % 2 ^ ansAiBitCount M (P x) S,
        S / 2 ^ ansAiBitCount M (P x) S + ansAiPhi M (P x) (cdf P x)) := by
  unfold ansAiEncodeStep
  rfl

/-- Numerical equivalence of Modified rANS and ANS-AI
(, Appendix A.1 line 1088): for any unshifted state $S_0 < 2^M$ and
shifted state $S = S_0 + 2^M \in [2^M, 2^{M+1})$, both algorithms push the exact same bit count $b$
and bit block $S \bmod 2^b$, and the ANS-AI output state equals the Modified rANS output state
shifted by $+2^M$. -/
theorem ansAiEncodeStep_eq_modRansEncodeStep_shift {X : ℕ} (M : ℕ) (P : Fin X → ℕ) (x : Fin X)
    (S₀ : ℕ) (hS₀ : S₀ < 2 ^ M) (hPx_pos : 1 ≤ P x) (hPx_le : P x ≤ 2 ^ M) :
    (ansAiEncodeStep M P x (S₀ + 2 ^ M)).1 = (modRansEncodeStep M P x S₀).1 ∧
      (ansAiEncodeStep M P x (S₀ + 2 ^ M)).2.1 = (modRansEncodeStep M P x S₀).2.1 ∧
      (ansAiEncodeStep M P x (S₀ + 2 ^ M)).2.2 = (modRansEncodeStep M P x S₀).2.2 + 2 ^ M := by
  have hS_lo : 2 ^ M ≤ S₀ + 2 ^ M := Nat.le_add_left _ _
  have hS_hi : S₀ + 2 ^ M < 2 ^ (M + 1) := by
    rw [Nat.pow_succ]
    omega
  have hb := ansAiBitCount_eq_log hPx_pos hPx_le hS_lo hS_hi
  obtain ⟨hq_lo, _⟩ := ansAi_div_two_pow_mem_Ico hPx_pos hPx_le hS_lo hS_hi
  rw [ansAiEncodeStep_def, modRansEncodeStep_def, ← hb, ansAiPhi_def]
  dsimp only
  refine ⟨rfl, rfl, ?_⟩
  omega

/-- The state $S'$ produced by `ansAiEncodeStep M P x S` lies in the shifted symbol sub-interval
$[2^M + C_x, 2^M + C_x + P_x) \subseteq [2^M, 2^{M+1})$. -/
theorem ansAiEncodeStep_state_mem_Ico {X : ℕ} (M : ℕ) (P : Fin X → ℕ) (x : Fin X) (S : ℕ)
    (hPx_pos : 1 ≤ P x) (hcdf : cdf P x + P x ≤ 2 ^ M)
    (hS_lo : 2 ^ M ≤ S) (hS_hi : S < 2 ^ (M + 1)) :
    2 ^ M + cdf P x ≤ (ansAiEncodeStep M P x S).2.2 ∧
      (ansAiEncodeStep M P x S).2.2 < 2 ^ M + cdf P x + P x ∧
      2 ^ M ≤ (ansAiEncodeStep M P x S).2.2 ∧
      (ansAiEncodeStep M P x S).2.2 < 2 ^ (M + 1) := by
  have hPx_le : P x ≤ 2 ^ M := by omega
  obtain ⟨hq_lo, hq_hi⟩ := ansAi_div_two_pow_mem_Ico hPx_pos hPx_le hS_lo hS_hi
  rw [ansAiEncodeStep_def, ansAiPhi_def]
  dsimp only
  have h2M1 : 2 ^ (M + 1) = 2 ^ M + 2 ^ M := by
    rw [Nat.pow_succ]
    omega
  omega

/-- Decoding symbol lookup table entry $\Theta[d, S']$ (, Step 1,
line 487), returning the unique symbol $x : \mathrm{Fin}\, X$ with
$C_x \le S' - 2^M < C_x + P_x$. -/
noncomputable def ansAiDecodeSymbol {M X : ℕ} (P : Fin X → ℕ)
    (hsum : ∑ i : Fin X, P i = 2 ^ M) (S' : ℕ)
    (hS'_lo : 2 ^ M ≤ S') (hS'_hi : S' < 2 ^ (M + 1)) : Fin X :=
  ransSymbolLookup P hsum (S' - 2 ^ M) (by rw [Nat.pow_succ] at hS'_hi; omega)

/-- Definitional unfolding of `ansAiDecodeSymbol`. -/
lemma ansAiDecodeSymbol_def {M X : ℕ} (P : Fin X → ℕ)
    (hsum : ∑ i : Fin X, P i = 2 ^ M) (S' : ℕ)
    (hS'_lo : 2 ^ M ≤ S') (hS'_hi : S' < 2 ^ (M + 1)) :
    ansAiDecodeSymbol P hsum S' hS'_lo hS'_hi =
      ransSymbolLookup P hsum (S' - 2 ^ M) (by rw [Nat.pow_succ] at hS'_hi; omega) := by
  unfold ansAiDecodeSymbol
  rfl

/-- Specification of `ansAiDecodeSymbol`: the decoded symbol `x` satisfies
`2 ^ M + cdf P x ≤ S' ∧ S' < 2 ^ M + cdf P x + P x`. -/
theorem ansAiDecodeSymbol_spec {M X : ℕ} (P : Fin X → ℕ)
    (hsum : ∑ i : Fin X, P i = 2 ^ M) (S' : ℕ)
    (hS'_lo : 2 ^ M ≤ S') (hS'_hi : S' < 2 ^ (M + 1)) :
    let x := ansAiDecodeSymbol P hsum S' hS'_lo hS'_hi
    2 ^ M + cdf P x ≤ S' ∧ S' < 2 ^ M + cdf P x + P x := by
  have hs := ransSymbolLookup_spec P hsum (S' - 2 ^ M) (by rw [Nat.pow_succ] at hS'_hi; omega)
  rw [ansAiDecodeSymbol_def]
  omega

/-- Decoding bit-pop count table entry $B[d, S']$ (, Step 2, line 488),
representing the number of stream bits to pop when decoding state $S' \in [2^M, 2^{M+1})$ with
decoded symbol mass $P_x$ and cumulative distribution $C_x$. -/
def ansAiDecodeBitCount (M Px Cx S' : ℕ) : ℕ :=
  M - Nat.log 2 (S' - ansAiPhi M Px Cx)

/-- Definitional unfolding of `ansAiDecodeBitCount`. -/
lemma ansAiDecodeBitCount_def (M Px Cx S' : ℕ) :
    ansAiDecodeBitCount M Px Cx S' = M - Nat.log 2 (S' - ansAiPhi M Px Cx) := by
  unfold ansAiDecodeBitCount
  rfl

/-- Pointwise evaluation of `ansAiDecodeBitCount`. -/
@[simp, grind =]
lemma ansAiDecodeBitCount_apply (M Px Cx S' : ℕ) :
    ansAiDecodeBitCount M Px Cx S' = M - Nat.log 2 (S' - ansAiPhi M Px Cx) := by
  unfold ansAiDecodeBitCount
  rfl

/-- Decoding base-state table entry $N[d, S']$ (, Step 2, line 488),
merging Steps 2–4 of  into a single table lookup
$(S' - \phi[d, x]) \cdot 2^{B[d, S']}$. -/
def ansAiDecodeBaseState (M Px Cx S' : ℕ) : ℕ :=
  (S' - ansAiPhi M Px Cx) * 2 ^ ansAiDecodeBitCount M Px Cx S'

/-- Definitional unfolding of `ansAiDecodeBaseState`. -/
lemma ansAiDecodeBaseState_def (M Px Cx S' : ℕ) :
    ansAiDecodeBaseState M Px Cx S' =
      (S' - ansAiPhi M Px Cx) * 2 ^ ansAiDecodeBitCount M Px Cx S' := by
  unfold ansAiDecodeBaseState
  rfl

/-- Pointwise evaluation of `ansAiDecodeBaseState`. -/
@[simp, grind =]
lemma ansAiDecodeBaseState_apply (M Px Cx S' : ℕ) :
    ansAiDecodeBaseState M Px Cx S' =
      (S' - ansAiPhi M Px Cx) * 2 ^ ansAiDecodeBitCount M Px Cx S' := by
  unfold ansAiDecodeBaseState
  rfl

/-- Single-symbol decoding step of ANS-AI (, Algorithm 4): given state
$S' \in [2^M, 2^{M+1})$ and the $B[d, S']$-bit block `bits` popped from the stream, looks up
$x = \Theta[d, S']$ and updates the state to $N[d, S'] + \mathrm{bits}$. -/
noncomputable def ansAiDecodeStep {M X : ℕ} (P : Fin X → ℕ)
    (hsum : ∑ i : Fin X, P i = 2 ^ M) (S' : ℕ)
    (hS'_lo : 2 ^ M ≤ S') (hS'_hi : S' < 2 ^ (M + 1)) (bits : ℕ) : Fin X × ℕ :=
  let x := ansAiDecodeSymbol P hsum S' hS'_lo hS'_hi
  (x, ansAiDecodeBaseState M (P x) (cdf P x) S' + bits)

/-- Definitional unfolding of `ansAiDecodeStep`. -/
lemma ansAiDecodeStep_def {M X : ℕ} (P : Fin X → ℕ)
    (hsum : ∑ i : Fin X, P i = 2 ^ M) (S' : ℕ)
    (hS'_lo : 2 ^ M ≤ S') (hS'_hi : S' < 2 ^ (M + 1)) (bits : ℕ) :
    ansAiDecodeStep P hsum S' hS'_lo hS'_hi bits =
      let x := ansAiDecodeSymbol P hsum S' hS'_lo hS'_hi
      (x, ansAiDecodeBaseState M (P x) (cdf P x) S' + bits) := by
  unfold ansAiDecodeStep
  rfl

/-- Single-symbol decoding step of Modified rANS (, Algorithm 2) on
unshifted states $S_0' \in [0, 2^M)$. -/
noncomputable def modRansDecodeStep {M X : ℕ} (P : Fin X → ℕ)
    (hsum : ∑ i : Fin X, P i = 2 ^ M) (S₀' : ℕ) (hS₀' : S₀' < 2 ^ M) (bits : ℕ) :
    Fin X × ℕ :=
  let x := ransSymbolLookup P hsum S₀' hS₀'
  let q := S₀' - cdf P x + P x
  let b := M - Nat.log 2 q
  (x, q * 2 ^ b + bits - 2 ^ M)

/-- Definitional unfolding of `modRansDecodeStep`. -/
lemma modRansDecodeStep_def {M X : ℕ} (P : Fin X → ℕ)
    (hsum : ∑ i : Fin X, P i = 2 ^ M) (S₀' : ℕ) (hS₀' : S₀' < 2 ^ M) (bits : ℕ) :
    modRansDecodeStep P hsum S₀' hS₀' bits =
      let x := ransSymbolLookup P hsum S₀' hS₀'
      let q := S₀' - cdf P x + P x
      let b := M - Nat.log 2 q
      (x, q * 2 ^ b + bits - 2 ^ M) := by
  unfold modRansDecodeStep
  rfl

/-- Exact equivalence between `modRansDecodeStep` and executing Steps 1–6 of Algorithm 2 via
`modRansRenormalizeLoop`. -/
theorem modRansDecodeStep_eq_loop {M X : ℕ} (P : Fin X → ℕ)
    (hsum : ∑ i : Fin X, P i = 2 ^ M) (S₀' : ℕ) (hS₀' : S₀' < 2 ^ M) (bits : ℕ)
    (hbits : bits < 2 ^ (M - Nat.log 2 (S₀' - cdf P (ransSymbolLookup P hsum S₀' hS₀') +
      P (ransSymbolLookup P hsum S₀' hS₀')))) :
    let x := ransSymbolLookup P hsum S₀' hS₀'
    let q := S₀' - cdf P x + P x
    let b := M - Nat.log 2 q
    modRansDecodeStep P hsum S₀' hS₀' bits = (x, modRansRenormalizeLoop q bits b - 2 ^ M) := by
  rw [modRansDecodeStep_def]
  dsimp only
  rw [modRansRenormalizeLoop_eq _ _ _ hbits]

/-- Exact equivalence between `modRansDecodeStep` and the literal `while S < 2 ^ M` loop
`modRansRenormalizeWhile` in Algorithm 2. -/
theorem modRansDecodeStep_eq_while {M X : ℕ} (P : Fin X → ℕ)
    (hsum : ∑ i : Fin X, P i = 2 ^ M) (S₀' : ℕ) (hS₀' : S₀' < 2 ^ M) (bits : ℕ)
    (hbits : bits < 2 ^ (M - Nat.log 2 (S₀' - cdf P (ransSymbolLookup P hsum S₀' hS₀') +
      P (ransSymbolLookup P hsum S₀' hS₀')))) :
    let x := ransSymbolLookup P hsum S₀' hS₀'
    let q := S₀' - cdf P x + P x
    let b := M - Nat.log 2 q
    modRansDecodeStep P hsum S₀' hS₀' bits = (x, modRansRenormalizeWhile M q bits b - 2 ^ M) := by
  dsimp only
  rw [modRansDecodeStep_eq_loop P hsum S₀' hS₀' bits hbits,
    modRansRenormalizeWhile_eq rfl hbits]

/-- The ANS-AI decoding symbol table $\Theta[d, S']$ uniquely recovers the encoded symbol $x$ from
$S' = (\mathrm{ansAiEncodeStep}\, M\, P\, x\, S).2.2$. -/
theorem ansAiDecodeSymbol_ansAiEncodeStep {M X : ℕ} (P : Fin X → ℕ)
    (hP : ∀ i, 1 ≤ P i) (hsum : ∑ i : Fin X, P i = 2 ^ M)
    (x : Fin X) (S : ℕ) (hS_lo : 2 ^ M ≤ S) (hS_hi : S < 2 ^ (M + 1)) :
    have hstate := ansAiEncodeStep_state_mem_Ico M P x S (hP x)
      (cdf_add_le_two_pow hsum x) hS_lo hS_hi
    ansAiDecodeSymbol P hsum (ansAiEncodeStep M P x S).2.2 hstate.2.2.1 hstate.2.2.2 = x := by
  intro hstate
  rw [ansAiDecodeSymbol_def, ransSymbolLookup_eq_iff]
  exact ⟨by omega, by omega⟩

/-- The ANS-AI decoding bit-pop table $B[d, S']$ recovers the exact number of bits
$b = \mathrm{ansAiBitCount}\, M\, (P\, x)\, S$ pushed during `ansAiEncodeStep M P x S`. -/
theorem ansAiDecodeBitCount_ansAiEncodeStep {M X : ℕ} (P : Fin X → ℕ)
    (hP : ∀ i, 1 ≤ P i) (hsum : ∑ i : Fin X, P i = 2 ^ M)
    (x : Fin X) (S : ℕ) (hS_lo : 2 ^ M ≤ S) (hS_hi : S < 2 ^ (M + 1)) :
    ansAiDecodeBitCount M (P x) (cdf P x) (ansAiEncodeStep M P x S).2.2 =
      ansAiBitCount M (P x) S := by
  have hcdf := cdf_add_le_two_pow hsum x
  have hPx_pos := hP x
  have hPx_le : P x ≤ 2 ^ M := by omega
  obtain ⟨hq_lo, _⟩ := ansAi_div_two_pow_mem_Ico hPx_pos hPx_le hS_lo hS_hi
  have hb_le := ansAiBitCount_le hPx_pos hPx_le hS_lo hS_hi
  rw [ansAiDecodeBitCount_def, ansAiEncodeStep_def]
  dsimp only
  set b := ansAiBitCount M (P x) S
  have hsub : S / 2 ^ b + ansAiPhi M (P x) (cdf P x) - ansAiPhi M (P x) (cdf P x) = S / 2 ^ b :=
    Nat.add_sub_cancel _ _
  rw [hsub]
  have hlog : Nat.log 2 (S / 2 ^ b) = M - b := by
    have hq_ne : S / 2 ^ b ≠ 0 := by omega
    rw [Nat.log_eq_iff (Or.inr ⟨by decide, hq_ne⟩)]
    have hpow1 : 2 ^ M = 2 ^ (M - b) * 2 ^ b := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hb_le]
    have hpow2 : 2 ^ (M + 1) = 2 ^ (M - b + 1) * 2 ^ b := by
      rw [← Nat.pow_add]
      congr 1
      omega
    constructor
    · rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos b), ← hpow1]
      exact hS_lo
    · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b), ← hpow2]
      exact hS_hi
  rw [hlog]
  omega

/-- Exact round-trip invertibility of ANS-AI encoding and decoding: for any state $S \in [2^M,
2^{M+1})$ and symbol $x : \mathrm{Fin}\, X$,
encoding $(x, S)$ via `ansAiEncodeStep` and decoding the resulting state and bit block via
`ansAiDecodeStep` recovers $(x, S)$ identically. -/
theorem ansAiDecodeStep_ansAiEncodeStep {M X : ℕ} (P : Fin X → ℕ)
    (hP : ∀ i, 1 ≤ P i) (hsum : ∑ i : Fin X, P i = 2 ^ M)
    (x : Fin X) (S : ℕ) (hS_lo : 2 ^ M ≤ S) (hS_hi : S < 2 ^ (M + 1)) :
    have hstate := ansAiEncodeStep_state_mem_Ico M P x S (hP x)
      (cdf_add_le_two_pow hsum x) hS_lo hS_hi
    ansAiDecodeStep P hsum (ansAiEncodeStep M P x S).2.2 hstate.2.2.1 hstate.2.2.2
      (ansAiEncodeStep M P x S).2.1 = (x, S) := by
  intro hstate
  have hsym := ansAiDecodeSymbol_ansAiEncodeStep P hP hsum x S hS_lo hS_hi
  have hbit := ansAiDecodeBitCount_ansAiEncodeStep P hP hsum x S hS_lo hS_hi
  rw [ansAiDecodeStep_def]
  dsimp only
  rw [hsym]
  apply Prod.ext
  · rfl
  · dsimp only
    rw [ansAiDecodeBaseState_def, hbit, ansAiEncodeStep_def]
    dsimp only
    set b := ansAiBitCount M (P x) S
    rw [Nat.add_sub_cancel]
    have hdiv := Nat.div_add_mod S (2 ^ b)
    rw [Nat.mul_comm (2 ^ b) (S / 2 ^ b)] at hdiv
    omega

private lemma modRansDecodeStep_ge_two_pow {M X : ℕ} (P : Fin X → ℕ)
    (hP : ∀ i, 1 ≤ P i) (hsum : ∑ i : Fin X, P i = 2 ^ M) (S₀' : ℕ) (hS₀' : S₀' < 2 ^ M) :
    let x := ransSymbolLookup P hsum S₀' hS₀'
    let q := S₀' - cdf P x + P x
    2 ^ M ≤ q * 2 ^ (M - Nat.log 2 q) := by
  dsimp only
  set x := ransSymbolLookup P hsum S₀' hS₀'
  set q := S₀' - cdf P x + P x
  obtain ⟨hlo, _⟩ := ransSymbolLookup_spec P hsum S₀' hS₀'
  have hPx_pos := hP x
  have hcdf := cdf_add_le_two_pow hsum x
  have hPx_le : P x ≤ 2 ^ M := by omega
  have hq_pos : 1 ≤ q := by omega
  by_cases hq_le : q ≤ 2 ^ M
  · simpa [ansAiShiftExp_def] using (ansAiShiftExp_spec hq_pos hq_le).1
  · have hq_gt : 2 ^ M < q := Nat.lt_of_not_le hq_le
    have hq_lt : q < 2 ^ (M + 1) := by
      rw [Nat.pow_succ]
      omega
    have hlog : Nat.log 2 q = M :=
      (Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).mpr ⟨hq_gt.le, hq_lt⟩
    rw [hlog, Nat.sub_self, pow_zero, mul_one]
    exact hq_gt.le

/-- Numerical equivalence of Modified rANS decoding and ANS-AI decoding: for any unshifted state
$S_0' < 2^M$ and shifted state
$S' = S_0' + 2^M \in [2^M, 2^{M+1})$, both algorithms return the exact same decoded symbol $x$,
and the ANS-AI output state equals the Modified rANS output state shifted by $+2^M$. -/
theorem modRansDecodeStep_eq_ansAiDecodeStep_shift {M X : ℕ} (P : Fin X → ℕ)
    (hP : ∀ i, 1 ≤ P i) (hsum : ∑ i : Fin X, P i = 2 ^ M)
    (S₀' : ℕ) (hS₀' : S₀' < 2 ^ M) (bits : ℕ) :
    have hS'_lo : 2 ^ M ≤ S₀' + 2 ^ M := Nat.le_add_left _ _
    have hS'_hi : S₀' + 2 ^ M < 2 ^ (M + 1) := by rw [Nat.pow_succ]; omega
    (ansAiDecodeStep P hsum (S₀' + 2 ^ M) hS'_lo hS'_hi bits).1 =
        (modRansDecodeStep P hsum S₀' hS₀' bits).1 ∧
      (ansAiDecodeStep P hsum (S₀' + 2 ^ M) hS'_lo hS'_hi bits).2 =
        (modRansDecodeStep P hsum S₀' hS₀' bits).2 + 2 ^ M := by
  intro hS'_lo hS'_hi
  have hsym : ansAiDecodeSymbol P hsum (S₀' + 2 ^ M) hS'_lo hS'_hi =
      ransSymbolLookup P hsum S₀' hS₀' := by
    simp only [ansAiDecodeSymbol_def, Nat.add_sub_cancel]
  obtain ⟨hlo, _⟩ := ransSymbolLookup_spec P hsum S₀' hS₀'
  have hge := modRansDecodeStep_ge_two_pow P hP hsum S₀' hS₀'
  rw [ansAiDecodeStep_def, modRansDecodeStep_def]
  dsimp only
  rw [hsym]
  refine ⟨rfl, ?_⟩
  set x := ransSymbolLookup P hsum S₀' hS₀'
  have hPx_pos := hP x
  have hcdf := cdf_add_le_two_pow hsum x
  rw [ansAiDecodeBaseState_def, ansAiDecodeBitCount_def, ansAiPhi_def]
  have hsub : S₀' + 2 ^ M - (2 ^ M - P x + cdf P x) = S₀' - cdf P x + P x := by omega
  rw [hsub]
  dsimp only at hge
  set q := S₀' - cdf P x + P x
  set b := M - Nat.log 2 q
  omega

/-- Exact round-trip invertibility of Modified rANS encoding and
decoding on unshifted states $S_0 \in [0, 2^M)$. -/
theorem modRansDecodeStep_modRansEncodeStep {M X : ℕ} (P : Fin X → ℕ)
    (hP : ∀ i, 1 ≤ P i) (hsum : ∑ i : Fin X, P i = 2 ^ M)
    (x : Fin X) (S₀ : ℕ) (hS₀ : S₀ < 2 ^ M) :
    have hPx_le : P x ≤ 2 ^ M := by
      have := cdf_add_le_two_pow hsum x
      omega
    have hshift := ansAiEncodeStep_eq_modRansEncodeStep_shift M P x S₀ hS₀ (hP x) hPx_le
    have hstate := ansAiEncodeStep_state_mem_Ico M P x (S₀ + 2 ^ M) (hP x)
      (cdf_add_le_two_pow hsum x) (Nat.le_add_left _ _) (by rw [Nat.pow_succ]; omega)
    have hS₀' : (modRansEncodeStep M P x S₀).2.2 < 2 ^ M := by omega
    modRansDecodeStep P hsum (modRansEncodeStep M P x S₀).2.2 hS₀'
      (modRansEncodeStep M P x S₀).2.1 = (x, S₀) := by
  intro hPx_le hshift hstate hS₀'
  have heq := modRansDecodeStep_eq_ansAiDecodeStep_shift P hP hsum
    (modRansEncodeStep M P x S₀).2.2 hS₀' (modRansEncodeStep M P x S₀).2.1
  have had := ansAiDecodeStep_ansAiEncodeStep P hP hsum x (S₀ + 2 ^ M)
    (Nat.le_add_left _ _) (by rw [Nat.pow_succ]; omega)
  have h1 : (ansAiDecodeStep P hsum ((modRansEncodeStep M P x S₀).2.2 + 2 ^ M)
      (Nat.le_add_left _ _) (by rw [Nat.pow_succ]; omega)
      (modRansEncodeStep M P x S₀).2.1).1 = x := by
    simpa [hshift.2.2, hshift.2.1] using congrArg Prod.fst had
  have h2 : (ansAiDecodeStep P hsum ((modRansEncodeStep M P x S₀).2.2 + 2 ^ M)
      (Nat.le_add_left _ _) (by rw [Nat.pow_succ]; omega)
      (modRansEncodeStep M P x S₀).2.1).2 = S₀ + 2 ^ M := by
    simpa [hshift.2.2, hshift.2.1] using congrArg Prod.snd had
  apply Prod.ext
  · exact heq.1.symm.trans h1
  · omega

/-! ### Section 3.2: Multi-Symbol Semi-Dynamic ANS-AI Stream Encoder and Decoder -/

/-- Multi-symbol semi-dynamic ANS-AI stream encoder: starting from
state $S \in [2^M, 2^{M+1})$ and packed bitstream accumulator `bs : ℕ`, sequentially encodes
each `(d, x)` pair by pushing `b = ansAiBitCount M (P d x) S` low bits `bits = S % 2 ^ b`
onto `bs` (`bs * 2 ^ b + bits`) and updating $S \gets \lfloor S / 2^b \rfloor + \phi[d, x]$. -/
def ansAiEncodeStream {D : ℕ} (M : ℕ) {X : ℕ} (P : Fin D → Fin X → ℕ) :
    List (Fin D × Fin X) → ℕ → ℕ → ℕ × ℕ
  | [], S, bs => (S, bs)
  | (d, x) :: rest, S, bs =>
      let step := ansAiEncodeStep M (P d) x S
      ansAiEncodeStream M P rest step.2.2 (bs * 2 ^ step.1 + step.2.1)

/-- Base case of `ansAiEncodeStream` on the empty symbol list. -/
@[simp, grind =]
lemma ansAiEncodeStream_nil {D : ℕ} (M : ℕ) {X : ℕ} (P : Fin D → Fin X → ℕ) (S bs : ℕ) :
    ansAiEncodeStream M P [] S bs = (S, bs) := by
  rw [ansAiEncodeStream]

/-- Recursive step of `ansAiEncodeStream` on `(d, x) :: rest`. -/
@[simp, grind =]
lemma ansAiEncodeStream_cons {D : ℕ} (M : ℕ) {X : ℕ} (P : Fin D → Fin X → ℕ)
    (d : Fin D) (x : Fin X) (rest : List (Fin D × Fin X)) (S bs : ℕ) :
    ansAiEncodeStream M P ((d, x) :: rest) S bs =
      let step := ansAiEncodeStep M (P d) x S
      ansAiEncodeStream M P rest step.2.2 (bs * 2 ^ step.1 + step.2.1) := by
  rw [ansAiEncodeStream]

/-- Invariant preserving $S \in [2^M, 2^{M+1})$ across any multi-symbol `ansAiEncodeStream`
run. -/
theorem ansAiEncodeStream_state_mem_Ico {D M X : ℕ} (P : Fin D → Fin X → ℕ)
    (hP : ∀ d x, 1 ≤ P d x) (hsum : ∀ d, ∑ x : Fin X, P d x = 2 ^ M)
    (items : List (Fin D × Fin X)) (S bs : ℕ)
    (hS_lo : 2 ^ M ≤ S) (hS_hi : S < 2 ^ (M + 1)) :
    2 ^ M ≤ (ansAiEncodeStream M P items S bs).1 ∧
      (ansAiEncodeStream M P items S bs).1 < 2 ^ (M + 1) := by
  induction items generalizing S bs with
  | nil => exact ⟨hS_lo, hS_hi⟩
  | cons head tail ih =>
    rcases head with ⟨d, x⟩
    have hstate := ansAiEncodeStep_state_mem_Ico M (P d) x S (hP d x)
      (cdf_add_le_two_pow (hsum d) x) hS_lo hS_hi
    exact ih _ _ hstate.2.2.1 hstate.2.2.2

/-- Concatenation law for `ansAiEncodeStream`. -/
theorem ansAiEncodeStream_append {D : ℕ} (M : ℕ) {X : ℕ} (P : Fin D → Fin X → ℕ)
    (items₁ items₂ : List (Fin D × Fin X)) (S bs : ℕ) :
    ansAiEncodeStream M P (items₁ ++ items₂) S bs =
      ansAiEncodeStream M P items₂
        (ansAiEncodeStream M P items₁ S bs).1 (ansAiEncodeStream M P items₁ S bs).2 := by
  induction items₁ generalizing S bs with
  | nil => simp
  | cons head tail ih =>
    rcases head with ⟨d, x⟩
    simp only [List.cons_append, ansAiEncodeStream_cons]
    exact ih _ _

/-- Multi-symbol semi-dynamic ANS-AI stream decoder: given a list
of distribution indices `ds : List (Fin D)`, current state $S$, and packed bitstream `bs : ℕ`,
decodes each symbol $x = \Theta[d, S]$, pops $b = B[d, S]$ bits from `bs`, and updates
$S \gets N[d, S] + \mathrm{bits}$ until all distribution indices are consumed, returning the
decoded symbol list together with the recovered initial state and remaining bitstream. -/
noncomputable def ansAiDecodeStream {D M X : ℕ} (P : Fin D → Fin X → ℕ)
    (hsum : ∀ d, ∑ x : Fin X, P d x = 2 ^ M) :
    List (Fin D) → ℕ → ℕ → Option (List (Fin X) × ℕ × ℕ)
  | [], S, bs => some ([], S, bs)
  | d :: ds, S, bs =>
      if hS : 2 ^ M ≤ S ∧ S < 2 ^ (M + 1) then
        let x := ansAiDecodeSymbol (P d) (hsum d) S hS.1 hS.2
        let b := ansAiDecodeBitCount M (P d x) (cdf (P d) x) S
        let S' := ansAiDecodeBaseState M (P d x) (cdf (P d) x) S + bs % 2 ^ b
        match ansAiDecodeStream P hsum ds S' (bs / 2 ^ b) with
        | some (xs, S₀, bs₀) => some (x :: xs, S₀, bs₀)
        | none => none
      else none

/-- Base case of `ansAiDecodeStream` on the empty distribution list. -/
@[simp, grind =]
lemma ansAiDecodeStream_nil {D M X : ℕ} (P : Fin D → Fin X → ℕ)
    (hsum : ∀ d, ∑ x : Fin X, P d x = 2 ^ M) (S bs : ℕ) :
    ansAiDecodeStream P hsum [] S bs = some ([], S, bs) := by
  rw [ansAiDecodeStream]

/-- Recursive step of `ansAiDecodeStream` on `d :: ds`. -/
lemma ansAiDecodeStream_cons {D M X : ℕ} (P : Fin D → Fin X → ℕ)
    (hsum : ∀ d, ∑ x : Fin X, P d x = 2 ^ M)
    (d : Fin D) (ds : List (Fin D)) (S bs : ℕ) :
    ansAiDecodeStream P hsum (d :: ds) S bs =
      if hS : 2 ^ M ≤ S ∧ S < 2 ^ (M + 1) then
        let x := ansAiDecodeSymbol (P d) (hsum d) S hS.1 hS.2
        let b := ansAiDecodeBitCount M (P d x) (cdf (P d) x) S
        let S' := ansAiDecodeBaseState M (P d x) (cdf (P d) x) S + bs % 2 ^ b
        match ansAiDecodeStream P hsum ds S' (bs / 2 ^ b) with
        | some (xs, S₀, bs₀) => some (x :: xs, S₀, bs₀)
        | none => none
      else none := by
  conv_lhs => unfold ansAiDecodeStream
  rfl

/-- Concatenation law for `ansAiDecodeStream`. -/
theorem ansAiDecodeStream_append {D M X : ℕ} (P : Fin D → Fin X → ℕ)
    (hsum : ∀ d, ∑ x : Fin X, P d x = 2 ^ M)
    (ds₁ ds₂ : List (Fin D)) (S bs : ℕ) :
    ansAiDecodeStream P hsum (ds₁ ++ ds₂) S bs =
      match ansAiDecodeStream P hsum ds₁ S bs with
      | some (xs₁, S₁, bs₁) =>
          match ansAiDecodeStream P hsum ds₂ S₁ bs₁ with
          | some (xs₂, S₂, bs₂) => some (xs₁ ++ xs₂, S₂, bs₂)
          | none => none
      | none => none := by
  induction ds₁ generalizing S bs with
  | nil =>
    rw [List.nil_append, ansAiDecodeStream_nil]
    dsimp only
    cases h : ansAiDecodeStream P hsum ds₂ S bs with
    | none => rfl
    | some val =>
      rcases val with ⟨xs₂, S₂, bs₂⟩
      simp
  | cons d ds₁ ih =>
    rw [List.cons_append, ansAiDecodeStream_cons, ansAiDecodeStream_cons]
    split_ifs with hS
    · dsimp only
      rw [ih]
      cases h1 : ansAiDecodeStream P hsum ds₁ _ _ with
      | none => rfl
      | some val =>
        rcases val with ⟨xs₁, S₁, bs₁⟩
        dsimp only
        cases h2 : ansAiDecodeStream P hsum ds₂ S₁ bs₁ with
        | none => rfl
        | some val₂ =>
          rcases val₂ with ⟨xs₂, S₂, bs₂⟩
          simp
    · rfl

private lemma ansAiDecodeStream_singleton_step {D M X : ℕ} (P : Fin D → Fin X → ℕ)
    (hP : ∀ d x, 1 ≤ P d x) (hsum : ∀ d, ∑ x : Fin X, P d x = 2 ^ M)
    (d : Fin D) (x : Fin X) (S bs : ℕ) (hS_lo : 2 ^ M ≤ S) (hS_hi : S < 2 ^ (M + 1)) :
    let step := ansAiEncodeStep M (P d) x S
    ansAiDecodeStream P hsum [d] step.2.2 (bs * 2 ^ step.1 + step.2.1) =
      some ([x], S, bs) := by
  intro step
  have hstate := ansAiEncodeStep_state_mem_Ico M (P d) x S (hP d x)
    (cdf_add_le_two_pow (hsum d) x) hS_lo hS_hi
  have hsym := ansAiDecodeSymbol_ansAiEncodeStep (P d) (hP d) (hsum d) x S hS_lo hS_hi
  have hbit := ansAiDecodeBitCount_ansAiEncodeStep (P d) (hP d) (hsum d) x S hS_lo hS_hi
  have had := ansAiDecodeStep_ansAiEncodeStep (P d) (hP d) (hsum d) x S hS_lo hS_hi
  have hb_eq : step.1 = ansAiBitCount M (P d x) S := by
    dsimp only [step]
    rw [ansAiEncodeStep_def]
  have hbits_lt : step.2.1 < 2 ^ step.1 := by
    dsimp only [step]
    rw [ansAiEncodeStep_def]
    exact Nat.mod_lt S (Nat.two_pow_pos _)
  have hmod : (bs * 2 ^ step.1 + step.2.1) % 2 ^ step.1 = step.2.1 := by
    rw [Nat.mul_comm bs (2 ^ step.1), Nat.mul_add_mod, Nat.mod_eq_of_lt hbits_lt]
  have hdiv : (bs * 2 ^ step.1 + step.2.1) / 2 ^ step.1 = bs := by
    rw [Nat.mul_comm bs (2 ^ step.1), Nat.mul_add_div (Nat.two_pow_pos step.1),
      Nat.div_eq_zero_iff.mpr (Or.inr hbits_lt), Nat.add_zero]
  rw [ansAiDecodeStream_cons, dite_eq_left_of_eq_true (eq_true ⟨hstate.2.2.1, hstate.2.2.2⟩)]
  dsimp only
  rw [hsym, hbit, ← hb_eq, hmod, hdiv]
  have hbase : ansAiDecodeBaseState M (P d x) (cdf (P d) x) step.2.2 + step.2.1 = S := by
    have had2 := congrArg Prod.snd had
    rw [ansAiDecodeStep_def] at had2
    dsimp only at had2
    rwa [hsym] at had2
  rw [hbase, ansAiDecodeStream_nil]

/-- **Exact lossless round-trip invertibility of multi-symbol semi-dynamic ANS-AI coding**
(Section 3.2, Algorithms 3 & 4): for any sequence `items : List (Fin D × Fin X)` of
`(distribution, symbol)` pairs, initial state $S_0 \in [2^M, 2^{M+1})$, and initial bitstream
`bs₀ : ℕ`, running `ansAiDecodeStream` on the reversed distribution sequence
`(items.map Prod.fst).reverse` starting from the final state and packed bitstream produced by
`ansAiEncodeStream` recovers `(items.map Prod.snd).reverse`, `S₀`, and `bs₀` identically. -/
theorem ansAiDecodeStream_ansAiEncodeStream {D M X : ℕ} (P : Fin D → Fin X → ℕ)
    (hP : ∀ d x, 1 ≤ P d x) (hsum : ∀ d, ∑ x : Fin X, P d x = 2 ^ M)
    (items : List (Fin D × Fin X)) (S₀ bs₀ : ℕ)
    (hS_lo : 2 ^ M ≤ S₀) (hS_hi : S₀ < 2 ^ (M + 1)) :
    ansAiDecodeStream P hsum (items.map Prod.fst).reverse
      (ansAiEncodeStream M P items S₀ bs₀).1 (ansAiEncodeStream M P items S₀ bs₀).2 =
      some ((items.map Prod.snd).reverse, S₀, bs₀) := by
  induction items generalizing S₀ bs₀ with
  | nil => simp
  | cons head tail ih =>
    rcases head with ⟨d, x⟩
    have hstate := ansAiEncodeStep_state_mem_Ico M (P d) x S₀ (hP d x)
      (cdf_add_le_two_pow (hsum d) x) hS_lo hS_hi
    set step := ansAiEncodeStep M (P d) x S₀
    have ih' := ih step.2.2 (bs₀ * 2 ^ step.1 + step.2.1) hstate.2.2.1 hstate.2.2.2
    simp only [List.map_cons, List.reverse_cons, ansAiEncodeStream_cons]
    rw [ansAiDecodeStream_append, ih']
    dsimp only
    rw [ansAiDecodeStream_singleton_step P hP hsum d x S₀ bs₀ hS_lo hS_hi]

/-- Forward-order recovery for `ansAiDecodeStream` composed with `List.reverse` on decoded
symbols: recovers `items.map Prod.snd` together with `(S₀, bs₀)`. -/
theorem ansAiDecodeStream_forward_ansAiEncodeStream {D M X : ℕ} (P : Fin D → Fin X → ℕ)
    (hP : ∀ d x, 1 ≤ P d x) (hsum : ∀ d, ∑ x : Fin X, P d x = 2 ^ M)
    (items : List (Fin D × Fin X)) (S₀ bs₀ : ℕ)
    (hS_lo : 2 ^ M ≤ S₀) (hS_hi : S₀ < 2 ^ (M + 1)) :
    (ansAiDecodeStream P hsum (items.map Prod.fst).reverse
      (ansAiEncodeStream M P items S₀ bs₀).1 (ansAiEncodeStream M P items S₀ bs₀).2).map
        (fun res ↦ (res.1.reverse, res.2)) =
      some (items.map Prod.snd, S₀, bs₀) := by
  rw [ansAiDecodeStream_ansAiEncodeStream P hP hsum items S₀ bs₀ hS_lo hS_hi]
  simp

end Papers.arxiv_2206_05279
