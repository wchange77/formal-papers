module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boudhayan Gupta, "A replay-attack resistant
   message authentication scheme using time-based keying hash functions and unique message
   identifiers", arXiv:1602.02148v1, https://arxiv.org/abs/1602.02148v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Crypto.Primitives.Hash.HMAC
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Constructions: HMAC, Simplified TOTP, and TMAC

This module formalizes the core cryptographic constructions and validity-window properties from
Sections 3 and 4 of Boudhayan Gupta, *A replay-attack resistant message authentication scheme using
time-based keying hash functions and unique message identifiers* (`arXiv:1602.02148v1`):

* **Section 3.1 (`main.tex:59-74`, Eq. `equ_hmac_a`)**: Generic byte-level HMAC construction
  `H((K ⊕ opad) ‖ H((K ⊕ ipad) ‖ m))` with inner pad `0x36` and outer pad `0x5c`, MAC verification,
  and replay susceptibility of plain stateless MACs (Abstract `main.tex:23`, Section 1
  `main.tex:37`).
* **Section 3.2 (`main.tex:75-95`)**: Integer-division time counter `T_C = (t - T₀) / T_s`,
  simplified (untruncated) TOTP key derivation `TOTP(K) = HMAC(K, T_C)`, and exact validity
  interval bounds (`0 < remainingValidity ≤ T_s` in both discrete integer and continuous real time).
* **Section 4 (`main.tex:98-112`) and Section 6.3 (`main.tex:189-208`, Eqs. `equ_tmac_a`,
  `equ_totp_a`, `equ_tmac_b`)**: Generic `TMAC(K, m) = HMAC(TOTP(K), m) = HMAC(HMAC(K, T_C), m)`,
  inheritance of the TOTP validity window, and the concrete `TMAC-SHA256-UNIX-30` / `TMAC-SHA256`
  instance built directly on `Cslib.Crypto.HMAC.hmacSHA256` and `Cslib.Crypto.natToFixedBytesBE`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Papers.arxiv_1602_02148.ipadByte`, `opadByte`, `xorPadBlock`, `hmacBlock`, `hmac`:
  Eq. `equ_hmac_a` (`main.tex:66`).
* `Papers.arxiv_1602_02148.timeCounter`, `windowEnd`, `remainingValidity`, `realTimeCounter`,
  `realRemainingValidity`: time counter and validity duration (`main.tex:83, 94`).
* `Papers.arxiv_1602_02148.totp`, `totpOfCounter`, `tmac`, `tmacOfCounter`: simplified TOTP and
  TMAC constructions (`main.tex:91, 104, 193, 200, 207`).
* `Papers.arxiv_1602_02148.totpSHA256`, `tmacSHA256`, `tmacSHA256Unix30`: concrete SHA-256
  instantiation with default Unix epoch `0` and 30-second time step (`main.tex:107-109`).

## Main results

* `Papers.arxiv_1602_02148.hmac_eq_hmacBlock_of_length`, `hmac_append_zeros`: block-sized HMAC
  agreement with Eq. `equ_hmac_a` and zero-padding invariance.
* `Papers.arxiv_1602_02148.timeCounter_eq_iff`, `remainingValidity_pos`, `remainingValidity_le`,
  `realRemainingValidity_pos`, `realRemainingValidity_le`: TOTP validity window bounds
  (`main.tex:94`).
* `Papers.arxiv_1602_02148.tmac_eq_nested_hmac`, `tmac_valid_within_window`: nested-HMAC
  expansion (`equ_tmac_b`, `main.tex:207`) and TMAC validity-period inheritance (`main.tex:111`).
-/

public section

namespace Papers.arxiv_1602_02148

open Cslib.Crypto

/-! ### Section 3.1: Hash-based Message Authentication Codes (`main.tex:59-74`) -/

/-- The HMAC inner padding byte `0x36` (`main.tex:69`). -/
def ipadByte : Byte := 0x36

/-- The HMAC outer padding byte `0x5c` (`main.tex:69`). -/
def opadByte : Byte := 0x5c

/-- The inner and outer HMAC padding bytes are distinct (`0x36 ≠ 0x5c`). -/
theorem ipadByte_ne_opadByte : ipadByte ≠ opadByte := by
  decide

/-- Bitwise XOR of a block-sized key `key : FixedBytes B` with a repeated pad byte (`main.tex:66`,
`69`). -/
def xorPadBlock {B : ℕ} (key : FixedBytes B) (pad : Byte) : FixedBytes B := fun i ↦
  ⟨(key i).val ^^^ pad.val, Nat.xor_lt_two_pow (key i).isLt pad.isLt⟩

/-- XORing twice with the same pad byte recovers the original key block. -/
@[simp] theorem xorPadBlock_involutive {B : ℕ} (key : FixedBytes B) (pad : Byte) :
    xorPadBlock (xorPadBlock key pad) pad = key := by
  funext i
  apply Fin.ext
  change ((key i).val ^^^ pad.val) ^^^ pad.val = (key i).val
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- Distinct pad bytes produce distinct XOR-padded blocks whenever the block size is positive. -/
theorem xorPadBlock_ne_of_ne {B : ℕ} (hB : 0 < B) (key : FixedBytes B) {p₁ p₂ : Byte}
    (hp : p₁ ≠ p₂) : xorPadBlock key p₁ ≠ xorPadBlock key p₂ := by
  intro heq
  have hi := congrArg (fun f ↦ (f ⟨0, hB⟩).val) heq
  change (key ⟨0, hB⟩).val ^^^ p₁.val = (key ⟨0, hB⟩).val ^^^ p₂.val at hi
  have hval : p₁.val = p₂.val := by
    have hxor := congrArg ((key ⟨0, hB⟩).val ^^^ ·) hi
    simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using hxor
  exact hp (Fin.ext hval)

/-- For any positive block size, `K ⊕ ipad` and `K ⊕ opad` are distinct key blocks. -/
theorem xorPadBlock_ipad_ne_opad {B : ℕ} (hB : 0 < B) (key : FixedBytes B) :
    xorPadBlock key ipadByte ≠ xorPadBlock key opadByte :=
  xorPadBlock_ne_of_ne hB key ipadByte_ne_opadByte

/-- Block-sized key normalization for HMAC: keys longer than `B` bytes are hashed first, and all
keys are right-padded with zero bytes to length `B`. -/
def hmacKeyBlock (H : List Byte → List Byte) (B : ℕ) (key : List Byte) : FixedBytes B :=
  let km := if B < key.length then H key else key
  fun i ↦ km.getD i.val 0

/-- A key already of exact block length `B` normalizes to itself via `FixedBytes.ofListExact`. -/
theorem hmacKeyBlock_of_length_eq (H : List Byte → List Byte) {B : ℕ} (key : List Byte)
    (hlen : key.length = B) :
    hmacKeyBlock H B key = FixedBytes.ofListExact key hlen := by
  have hlist : (hmacKeyBlock H B key).toList = (FixedBytes.ofListExact key hlen).toList := by
    rw [FixedBytes.toList_ofListExact]
    apply List.ext_getElem
    · simp [FixedBytes.length_toList, hlen]
    · intro i hi₁ hi₂
      have hnot : ¬ B < key.length := by omega
      simp only [FixedBytes.toList, List.getElem_ofFn, hmacKeyBlock, hnot, ↓reduceIte,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂, Option.getD_some]
  exact List.ofFn_inj.mp hlist

/-- Appending zero bytes to a key that remains at most one block long does not change its
normalized block `hmacKeyBlock`. -/
theorem hmacKeyBlock_append_zeros (H : List Byte → List Byte) {B : ℕ} (key : List Byte)
    (padding : ℕ) (h : key.length + padding ≤ B) :
    hmacKeyBlock H B (key ++ List.replicate padding 0) = hmacKeyBlock H B key := by
  have hkey : ¬ B < key.length := by omega
  have hext : ¬ B < (key ++ List.replicate padding 0).length := by simp; omega
  simp only [hmacKeyBlock, hkey, hext, ↓reduceIte]
  funext i
  by_cases hi : i.val < key.length
  · exact List.getD_append key (List.replicate padding 0) 0 i.val hi
  · rw [List.getD_append_right key (List.replicate padding 0) 0 i.val (Nat.le_of_not_gt hi)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_getD_replicate_default_eq,
      List.getElem?_eq_none (Nat.le_of_not_gt hi)]

/-- Equation `equ_hmac_a` (`main.tex:66`): block-keyed HMAC
`HMAC(K, m) = H((K ⊕ opad) ‖ H((K ⊕ ipad) ‖ m))` for an arbitrary byte-list hash `H` with block
size `B`. -/
def hmacBlock {B : ℕ} (H : List Byte → List Byte) (key : FixedBytes B) (m : List Byte) :
    List Byte :=
  H ((xorPadBlock key opadByte).toList ++ H ((xorPadBlock key ipadByte).toList ++ m))

/-- General byte-list HMAC normalizing `key` to block size `B` and applying `hmacBlock`
(`main.tex:66, 69`). -/
def hmac (H : List Byte → List Byte) (B : ℕ) (key m : List Byte) : List Byte :=
  hmacBlock H (hmacKeyBlock H B key) m

/-- For a key of exact block length `B`, `hmac` reduces directly to `hmacBlock` (`equ_hmac_a`,
`main.tex:66`). -/
theorem hmac_eq_hmacBlock_of_length (H : List Byte → List Byte) {B : ℕ} (key m : List Byte)
    (hlen : key.length = B) :
    hmac H B key m = hmacBlock H (FixedBytes.ofListExact key hlen) m := by
  rw [hmac, hmacKeyBlock_of_length_eq H key hlen]

/-- Appending zero bytes to a key that still fits within one hash block leaves `hmac` unchanged. -/
theorem hmac_append_zeros (H : List Byte → List Byte) {B : ℕ} (key m : List Byte)
    (padding : ℕ) (h : key.length + padding ≤ B) :
    hmac H B (key ++ List.replicate padding 0) m = hmac H B key m := by
  rw [hmac, hmac, hmacKeyBlock_append_zeros H key padding h]

/-- Stateless MAC verification: recompute `mac key m` and compare with the received tag
(`main.tex:35, 73`). -/
def verifyTag {Key Msg Tag : Type*} [DecidableEq Tag] (mac : Key → Msg → Tag) (key : Key)
    (m : Msg) (tag : Tag) : Bool :=
  decide (mac key m = tag)

/-- Characterization of stateless MAC verification (`main.tex:73`). -/
theorem verifyTag_eq_true_iff {Key Msg Tag : Type*} [DecidableEq Tag] (mac : Key → Msg → Tag)
    (key : Key) (m : Msg) (tag : Tag) :
    verifyTag mac key m tag = true ↔ mac key m = tag := by
  simp [verifyTag]

/-- Honest tags always pass stateless MAC verification (`main.tex:73`). -/
@[simp] theorem verifyTag_self {Key Msg Tag : Type*} [DecidableEq Tag] (mac : Key → Msg → Tag)
    (key : Key) (m : Msg) : verifyTag mac key m (mac key m) = true := by
  simp [verifyTag]

/-- Stateless timestamped verification wrapper for a time-independent MAC (`main.tex:37`). -/
def verifyTagAt {Key Msg Tag : Type*} [DecidableEq Tag] (mac : Key → Msg → Tag) (_t : ℕ)
    (key : Key) (m : Msg) (tag : Tag) : Bool :=
  verifyTag mac key m tag

/-- Plain stateless MAC replay susceptibility (Abstract `main.tex:23`, Section 1 `main.tex:37`):
any pair `(m, tag)` that authenticates at time `t₁` under a time-independent MAC continues to
authenticate if replayed unmodified at any later time `t₂`. -/
theorem plain_mac_replay_succeeds {Key Msg Tag : Type*} [DecidableEq Tag] (mac : Key → Msg → Tag)
    (key : Key) (m : Msg) (tag : Tag) (t₁ t₂ : ℕ)
    (hauth : verifyTagAt mac t₁ key m tag = true) :
    verifyTagAt mac t₂ key m tag = true := by
  exact hauth

/-! ### Section 3.2: Time Counter and Simplified TOTP (`main.tex:75-95`) -/

/-- Equation (2) (`main.tex:83-86`): integer-division time counter `T_C = (t - T₀) / T_s`, throwing
away the remainder. Meaningful when `0 < T_s` and `T₀ ≤ t`. -/
def timeCounter (T₀ T_s t : ℕ) : ℕ :=
  (t - T₀) / T_s

/-- End timestamp (exclusive) of the validity window containing timestamp `t` (`main.tex:94`). -/
def windowEnd (T₀ T_s t : ℕ) : ℕ :=
  T₀ + (timeCounter T₀ T_s t + 1) * T_s

/-- Remaining discrete validity duration of the time counter at timestamp `t` (`main.tex:94`). -/
def remainingValidity (T₀ T_s t : ℕ) : ℕ :=
  windowEnd T₀ T_s t - t

/-- Window characterization of `timeCounter`: for `0 < T_s` and `T₀ ≤ t`, `timeCounter T₀ T_s t = k`
if and only if `t` lies in the half-open interval `[T₀ + k * T_s, T₀ + (k + 1) * T_s)`
(`main.tex:83, 94`). -/
theorem timeCounter_eq_iff {T₀ T_s t k : ℕ} (hTs : 0 < T_s) (ht : T₀ ≤ t) :
    timeCounter T₀ T_s t = k ↔ T₀ + k * T_s ≤ t ∧ t < T₀ + (k + 1) * T_s := by
  unfold timeCounter
  constructor
  · intro hk
    have hdiv := Nat.div_add_mod (t - T₀) T_s
    have hmod := Nat.mod_lt (t - T₀) hTs
    rw [hk] at hdiv
    have hmul : k * T_s = T_s * k := mul_comm k T_s
    have hmul' : (k + 1) * T_s = T_s * k + T_s := by ring
    omega
  · rintro ⟨hlo, hhi⟩
    have h1 : k * T_s ≤ t - T₀ := by omega
    have h2 : t - T₀ < (k + 1) * T_s := by omega
    have hge : k ≤ (t - T₀) / T_s := by
      rw [Nat.le_div_iff_mul_le hTs]
      exact h1
    have hlt : (t - T₀) / T_s < k + 1 := by
      rw [Nat.div_lt_iff_lt_mul hTs]
      exact h2
    omega

/-- The time counter is monotone non-decreasing in time (`main.tex:83`). -/
@[gcongr] theorem timeCounter_mono {T₀ T_s t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    timeCounter T₀ T_s t₁ ≤ timeCounter T₀ T_s t₂ :=
  Nat.div_le_div_right (Nat.sub_le_sub_right hle T₀)

/-- At the start of every window `T₀ + k * T_s`, the time counter equals `k`. -/
@[simp] theorem timeCounter_windowStart {T₀ T_s k : ℕ} (hTs : 0 < T_s) :
    timeCounter T₀ T_s (T₀ + k * T_s) = k := by
  rw [timeCounter_eq_iff hTs (Nat.le_add_right T₀ _)]
  exact ⟨le_rfl, by nlinarith⟩

/-- Expressing `remainingValidity` via the remainder `(t - T₀) % T_s`. -/
theorem remainingValidity_eq_sub_mod {T₀ T_s t : ℕ} (hTs : 0 < T_s) (ht : T₀ ≤ t) :
    remainingValidity T₀ T_s t = T_s - (t - T₀) % T_s := by
  unfold remainingValidity windowEnd timeCounter
  have hdiv := Nat.div_add_mod (t - T₀) T_s
  have hmod := Nat.mod_lt (t - T₀) hTs
  have hmul : ((t - T₀) / T_s + 1) * T_s = T_s * ((t - T₀) / T_s) + T_s := by ring
  omega

/-- Lower bound on discrete TOTP validity (`main.tex:94`): remaining validity is strictly positive
(hence at least `0` time units) at any timestamp `t ≥ T₀`. -/
theorem remainingValidity_pos {T₀ T_s t : ℕ} (hTs : 0 < T_s) (ht : T₀ ≤ t) :
    0 < remainingValidity T₀ T_s t := by
  rw [remainingValidity_eq_sub_mod hTs ht]
  have hmod := Nat.mod_lt (t - T₀) hTs
  omega

/-- Upper bound on discrete TOTP validity (`main.tex:94`): remaining validity is at most `T_s`
time units. -/
theorem remainingValidity_le {T₀ T_s t : ℕ} (hTs : 0 < T_s) (ht : T₀ ≤ t) :
    remainingValidity T₀ T_s t ≤ T_s := by
  rw [remainingValidity_eq_sub_mod hTs ht]
  exact Nat.sub_le T_s _

/-- Sharpness of the upper bound: at the beginning of a window, the remaining validity equals `T_s`.
-/
theorem remainingValidity_windowStart {T₀ T_s k : ℕ} (hTs : 0 < T_s) :
    remainingValidity T₀ T_s (T₀ + k * T_s) = T_s := by
  rw [remainingValidity_eq_sub_mod hTs (Nat.le_add_right T₀ _), Nat.add_sub_cancel_left,
    Nat.mul_mod_left, Nat.sub_zero]

/-- Sharpness of the discrete lower bound: at the final discrete tick `T₀ + k * T_s + (T_s - 1)`
of a window, the remaining validity equals `1` (so any step forward enters the next window). -/
theorem remainingValidity_windowLast {T₀ T_s k : ℕ} (hTs : 0 < T_s) :
    remainingValidity T₀ T_s (T₀ + k * T_s + (T_s - 1)) = 1 := by
  have ht : T₀ ≤ T₀ + k * T_s + (T_s - 1) := by omega
  rw [remainingValidity_eq_sub_mod hTs ht]
  have hsub : T₀ + k * T_s + (T_s - 1) - T₀ = (T_s - 1) + k * T_s := by omega
  rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : T_s - 1 < T_s)]
  omega

/-- Constancy within a validity window (`main.tex:94`): for every `t'` with `t ≤ t' < windowEnd`,
the time counter does not change. -/
theorem timeCounter_eq_of_lt_windowEnd {T₀ T_s t t' : ℕ} (hTs : 0 < T_s) (ht : T₀ ≤ t)
    (hle : t ≤ t') (hlt : t' < windowEnd T₀ T_s t) :
    timeCounter T₀ T_s t' = timeCounter T₀ T_s t := by
  have hcur := (timeCounter_eq_iff hTs ht).mp rfl
  rw [timeCounter_eq_iff hTs (le_trans ht hle)]
  exact ⟨le_trans hcur.1 hle, hlt⟩

/-- Expiry at `windowEnd` (`main.tex:94`): once `t' ≥ windowEnd T₀ T_s t`, the time counter has
strictly incremented. -/
theorem timeCounter_lt_of_windowEnd_le {T₀ T_s t t' : ℕ} (hTs : 0 < T_s)
    (hle : windowEnd T₀ T_s t ≤ t') :
    timeCounter T₀ T_s t < timeCounter T₀ T_s t' := by
  have hstart : timeCounter T₀ T_s (windowEnd T₀ T_s t) = timeCounter T₀ T_s t + 1 := by
    unfold windowEnd
    exact timeCounter_windowStart hTs
  have hmono : timeCounter T₀ T_s (windowEnd T₀ T_s t) ≤ timeCounter T₀ T_s t' :=
    timeCounter_mono hle
  omega

/-- After `T_s` time units have elapsed, the time counter has strictly incremented (`main.tex:94`).
-/
theorem timeCounter_lt_add_step {T₀ T_s t : ℕ} (hTs : 0 < T_s) (ht : T₀ ≤ t) :
    timeCounter T₀ T_s t < timeCounter T₀ T_s (t + T_s) := by
  apply timeCounter_lt_of_windowEnd_le hTs
  have hcur := (timeCounter_eq_iff hTs ht).mp rfl
  unfold windowEnd
  nlinarith

/-- Continuous real-time counterpart of Equation (2) (`main.tex:83`):
`T_C(t) = ⌊(t - T₀) / T_s⌋`. -/
noncomputable def realTimeCounter (T₀ T_s t : ℝ) : ℤ :=
  Int.floor ((t - T₀) / T_s)

/-- Remaining continuous validity duration until the real-time counter increments
(`main.tex:94`). -/
noncomputable def realRemainingValidity (T₀ T_s t : ℝ) : ℝ :=
  T₀ + ((realTimeCounter T₀ T_s t : ℝ) + 1) * T_s - t

/-- Continuous TOTP validity is strictly positive (`> 0`, hence at least `0` time units)
(`main.tex:94`). -/
theorem realRemainingValidity_pos {T₀ T_s t : ℝ} (hTs : 0 < T_s) :
    0 < realRemainingValidity T₀ T_s t := by
  unfold realRemainingValidity realTimeCounter
  have hlt : (t - T₀) / T_s < (Int.floor ((t - T₀) / T_s) : ℝ) + 1 := Int.lt_floor_add_one _
  have hmul : t - T₀ < ((Int.floor ((t - T₀) / T_s) : ℝ) + 1) * T_s := (div_lt_iff₀ hTs).mp hlt
  linarith

/-- Continuous TOTP validity is at most `T_s` time units (`main.tex:94`). -/
theorem realRemainingValidity_le {T₀ T_s t : ℝ} (hTs : 0 < T_s) :
    realRemainingValidity T₀ T_s t ≤ T_s := by
  unfold realRemainingValidity realTimeCounter
  have hle : (Int.floor ((t - T₀) / T_s) : ℝ) ≤ (t - T₀) / T_s := Int.floor_le _
  have hmul : (Int.floor ((t - T₀) / T_s) : ℝ) * T_s ≤ t - T₀ := (le_div_iff₀ hTs).mp hle
  linarith

/-- Continuous counter constancy within the remaining validity interval (`main.tex:94`). -/
theorem realTimeCounter_eq_of_lt_end {T₀ T_s t t' : ℝ} (hTs : 0 < T_s) (hle : t ≤ t')
    (hlt : t' < t + realRemainingValidity T₀ T_s t) :
    realTimeCounter T₀ T_s t' = realTimeCounter T₀ T_s t := by
  unfold realTimeCounter
  unfold realRemainingValidity realTimeCounter at hlt
  rw [Int.floor_eq_iff]
  constructor
  · exact le_trans (Int.floor_le _) (div_le_div_of_nonneg_right (by linarith) hTs.le)
  · rw [div_lt_iff₀ hTs]
    linarith

/-- Equation (3) (`main.tex:91`, `equ_totp_a` at `main.tex:200`): simplified (untruncated) TOTP key
derivation parameterized directly by a counter value `tc`. -/
def totpOfCounter {Key TC : Type*} (mac : Key → TC → Key) (key : Key) (tc : TC) : Key :=
  mac key tc

/-- Equation (3) (`main.tex:91`): simplified TOTP at timestamp `t`, deriving the counter
`timeCounter T₀ T_s t`, encoding it with `encodeCounter`, and applying `mac`. -/
def totp {Key Msg : Type*} (mac : Key → Msg → Key) (encodeCounter : ℕ → Msg) (T₀ T_s : ℕ)
    (key : Key) (t : ℕ) : Key :=
  totpOfCounter mac key (encodeCounter (timeCounter T₀ T_s t))

/-- TOTP is constant across any two timestamps sharing the same time counter (`main.tex:94`). -/
theorem totp_eq_of_timeCounter_eq {Key Msg : Type*} (mac : Key → Msg → Key)
    (encodeCounter : ℕ → Msg) {T₀ T_s t₁ t₂ : ℕ} (key : Key)
    (h : timeCounter T₀ T_s t₁ = timeCounter T₀ T_s t₂) :
    totp mac encodeCounter T₀ T_s key t₁ = totp mac encodeCounter T₀ T_s key t₂ := by
  simp [totp, totpOfCounter, h]

/-! ### Section 4: Time-based Message Authentication Codes (`main.tex:98-112`) -/

/-- Equations (4)–(5) (`main.tex:104`, `equ_tmac_a` at `main.tex:193`): generic counter-indexed TMAC
`TMAC(K, m) = HMAC(TOTP(K), m)`. -/
def tmacOfCounter {Key TC Msg Tag : Type*} (macIn : Key → TC → Key) (macOut : Key → Msg → Tag)
    (key : Key) (tc : TC) (m : Msg) : Tag :=
  macOut (totpOfCounter macIn key tc) m

/-- Equation (4) (`main.tex:104`): generic timestamp-indexed TMAC
`TMAC(K, m) = HMAC(TOTP(K), m)`. -/
def tmac {Key Msg Tag : Type*} (macIn : Key → Msg → Key) (macOut : Key → Msg → Tag)
    (encodeCounter : ℕ → Msg) (T₀ T_s : ℕ) (key : Key) (t : ℕ) (m : Msg) : Tag :=
  macOut (totp macIn encodeCounter T₀ T_s key t) m

/-- Equation (7) (`equ_tmac_b`, `main.tex:207`): substituting `equ_totp_a` into `equ_tmac_a`
rewrites counter-indexed TMAC as `HMAC(HMAC(K, T_C), m)`. -/
theorem tmacOfCounter_eq_nested_hmac {Key TC Msg Tag : Type*} (macIn : Key → TC → Key)
    (macOut : Key → Msg → Tag) (key : Key) (tc : TC) (m : Msg) :
    tmacOfCounter macIn macOut key tc m = macOut (macIn key tc) m := by
  rfl

/-- Equation (7) (`equ_tmac_b`, `main.tex:207`): timestamp-indexed TMAC expands to nested HMAC
`HMAC(HMAC(K, encode(T_C)), m)`. -/
theorem tmac_eq_nested_hmac {Key Msg Tag : Type*} (macIn : Key → Msg → Key)
    (macOut : Key → Msg → Tag) (encodeCounter : ℕ → Msg) (T₀ T_s : ℕ) (key : Key) (t : ℕ)
    (m : Msg) :
    tmac macIn macOut encodeCounter T₀ T_s key t m =
      macOut (macIn key (encodeCounter (timeCounter T₀ T_s t))) m := by
  rfl

/-- TMAC validity inheritance (`main.tex:111`): two timestamps with the same time counter yield the
exact same TMAC tag. -/
theorem tmac_eq_of_timeCounter_eq {Key Msg Tag : Type*} (macIn : Key → Msg → Key)
    (macOut : Key → Msg → Tag) (encodeCounter : ℕ → Msg) {T₀ T_s t₁ t₂ : ℕ} (key : Key)
    (m : Msg) (h : timeCounter T₀ T_s t₁ = timeCounter T₀ T_s t₂) :
    tmac macIn macOut encodeCounter T₀ T_s key t₁ m =
      tmac macIn macOut encodeCounter T₀ T_s key t₂ m := by
  simp [tmac, totp_eq_of_timeCounter_eq macIn encodeCounter key h]

/-- TMAC verification remains valid throughout the remaining TOTP validity window `[t, windowEnd)`
(`main.tex:111`). -/
theorem tmac_valid_within_window {Key Msg Tag : Type*} [DecidableEq Tag]
    (macIn : Key → Msg → Key) (macOut : Key → Msg → Tag) (encodeCounter : ℕ → Msg)
    {T₀ T_s t t' : ℕ} (hTs : 0 < T_s) (ht : T₀ ≤ t) (hle : t ≤ t')
    (hlt : t' < windowEnd T₀ T_s t) (key : Key) (m : Msg) :
    verifyTag (fun k msg ↦ tmac macIn macOut encodeCounter T₀ T_s k t' msg) key m
      (tmac macIn macOut encodeCounter T₀ T_s key t m) = true := by
  rw [verifyTag_eq_true_iff]
  exact tmac_eq_of_timeCounter_eq macIn macOut encodeCounter key m
    (timeCounter_eq_of_lt_windowEnd hTs ht hle hlt)

/-! ### Concrete SHA-256 Instance (`TMAC-SHA256-UNIX-30`, `main.tex:107-109`) -/

/-- Default Unix epoch `T₀ = 0` (`main.tex:107-109`). -/
@[expose] def unixEpoch : ℕ := 0

/-- Default TOTP/TMAC time step `T_s = 30` seconds (`main.tex:107-109, 309`). -/
@[expose] def defaultTimeStep : ℕ := 30

/-- Simplified TOTP instantiated with `Cslib.Crypto.HMAC.hmacSHA256` and 8-byte big-endian counter
encoding `Cslib.Crypto.natToFixedBytesBE 8` (`main.tex:91, 107`). -/
def totpSHA256 (T₀ T_s : ℕ) (key : List Byte) (t : ℕ) : FixedBytes 32 :=
  HMAC.hmacSHA256 key (natToFixedBytesBE 8 (timeCounter T₀ T_s t)).toList

/-- TMAC instantiated with `Cslib.Crypto.HMAC.hmacSHA256` (`main.tex:104, 107`). -/
def tmacSHA256 (T₀ T_s : ℕ) (key : List Byte) (t : ℕ) (m : List Byte) : FixedBytes 32 :=
  HMAC.hmacSHA256 (totpSHA256 T₀ T_s key t).toList m

/-- Concrete `TMAC-SHA256-UNIX-30` / `TMAC-SHA256` using the paper's default Unix epoch `0` and
time step `30` seconds (`main.tex:107-109`). -/
def tmacSHA256Unix30 (key : List Byte) (t : ℕ) (m : List Byte) : FixedBytes 32 :=
  tmacSHA256 unixEpoch defaultTimeStep key t m

/-- `tmacSHA256` is an instance of the generic `tmac` construction using
`Cslib.Crypto.HMAC.hmacSHA256`. -/
theorem tmacSHA256_eq_tmac (T₀ T_s : ℕ) (key : List Byte) (t : ℕ) (m : List Byte) :
    tmacSHA256 T₀ T_s key t m =
      tmac (fun k msg ↦ (HMAC.hmacSHA256 k msg).toList) HMAC.hmacSHA256
        (fun tc ↦ (natToFixedBytesBE 8 tc).toList) T₀ T_s key t m := by
  rfl

/-- Appending zero bytes to a master key that fits within one 64-byte SHA-256 block preserves
`tmacSHA256`, directly inheriting `Cslib.Crypto.HMAC.hmacSHA256_append_zeros`. -/
theorem tmacSHA256_append_zeros (T₀ T_s : ℕ) (key : List Byte) (t : ℕ) (m : List Byte)
    (padding : ℕ) (h : key.length + padding ≤ 64) :
    tmacSHA256 T₀ T_s (key ++ List.replicate padding 0) t m = tmacSHA256 T₀ T_s key t m := by
  unfold tmacSHA256 totpSHA256
  rw [HMAC.hmacSHA256_append_zeros key _ padding h]

/-- `TMAC-SHA256-UNIX-30` produces identical tags throughout any 30-second Unix epoch window
`[30k, 30(k + 1))` (`main.tex:107-111`). -/
theorem tmacSHA256Unix30_eq_of_same_window (key m : List Byte) {k t₁ t₂ : ℕ}
    (h₁ : k * 30 ≤ t₁ ∧ t₁ < (k + 1) * 30) (h₂ : k * 30 ≤ t₂ ∧ t₂ < (k + 1) * 30) :
    tmacSHA256Unix30 key t₁ m = tmacSHA256Unix30 key t₂ m := by
  have hTs : 0 < defaultTimeStep := by decide
  have h₀₁ : unixEpoch ≤ t₁ := by simp [unixEpoch]
  have h₀₂ : unixEpoch ≤ t₂ := by simp [unixEpoch]
  have hc₁ : timeCounter unixEpoch defaultTimeStep t₁ = k := by
    rw [timeCounter_eq_iff hTs h₀₁]
    simpa [unixEpoch, defaultTimeStep] using h₁
  have hc₂ : timeCounter unixEpoch defaultTimeStep t₂ = k := by
    rw [timeCounter_eq_iff hTs h₀₂]
    simpa [unixEpoch, defaultTimeStep] using h₂
  unfold tmacSHA256Unix30
  rw [tmacSHA256_eq_tmac, tmacSHA256_eq_tmac]
  exact tmac_eq_of_timeCounter_eq _ _ _ key m (hc₁.trans hc₂.symm)

end Papers.arxiv_1602_02148
