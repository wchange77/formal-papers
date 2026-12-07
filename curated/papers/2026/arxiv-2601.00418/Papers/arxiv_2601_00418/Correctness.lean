module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prajwal Panth, Sahaj Raj Malla, "Secure,
   Verifiable, and Scalable Multi-Client Data Sharing via Consensus-Based Privacy-Preserving
   Data Distribution", arXiv:2601.00418, https://arxiv.org/abs/2601.00418. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00418.Defs

/-!
# Correctness of the CPPDD Protocol (Theorem 1)

Formalizes Theorem 1 (`thm:correctness`, `main.tex:344-382`) of Panth and Malla
(`arXiv:2601.00418`), together with necessary-hypothesis counterexamples and an unconditional
non-degenerate joint-hypothesis witness.

## Main results

- `Papers.arxiv_2601_00418.decryptState_eq_encryptState`:
  telescoping layer cancellation `L^(k) = S_k` for all `k : Fin (N + 1)` under
  `ConsensusKeysInvertible`
- `Papers.arxiv_2601_00418.correctness_aggregate_recovery`:
  Theorem 1, Item 1 (`L^(N) = ∑_i O_i`)
- `Papers.arxiv_2601_00418.correctness_deobfuscation`:
  Theorem 1, Item 2 (`D_i = (O_i - r_i) · λ_i⁻¹`, unconditional)
- `Papers.arxiv_2601_00418.correctness_step_checksums`:
  Theorem 1, Item 3 (`σ'_{S,j} = σ_{S,j}` for all `j : Fin N`)
- `Papers.arxiv_2601_00418.correctness_data_checksums`:
  Theorem 1, Item 4 (`σ_{D,d} = 1` and `∑_d σ_{D,d} = D` in `𝔽_p`) under non-vanishing
  aggregate coordinates
- `Papers.arxiv_2601_00418.theorem_correctness`:
  bundled Theorem 1 (`thm:correctness`) under the sharp invertibility and non-vanishing conditions
- `Papers.arxiv_2601_00418.honest_protocol_succeeds`:
  sequential protocol execution with all honest clients succeeds with exact aggregate `∑_i O_i`
- `Papers.arxiv_2601_00418.correctness_fails_zero_mul_key`,
  `Papers.arxiv_2601_00418.dataChecksum_fails_zero_aggregate`:
  concrete counterexamples proving the necessity of `ConsensusKeysInvertible` and non-vanishing
  aggregate coordinates over `𝔽_p`
- `Papers.arxiv_2601_00418.correctness_nonvacuity`:
  concrete non-degenerate witness exercising all four operation codes `{+, -, ×, ÷}`
-/

public section

namespace Papers.arxiv_2601_00418

/-! ### Core Telescoping Invariant and Clauses 1–4 of Theorem 1 -/

/-- Under `ConsensusKeysInvertible θ kc`, forward decryption from `L_C = encryptState L₀ θ kc 0`
recovers every intermediate encryption state: `L^(k) = S_k` for all `k : Fin (N + 1)`. -/
theorem decryptState_eq_encryptState {N p D : ℕ} [Fact p.Prime]
    (L₀ : Fin D → ZMod p) (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (hinv : ConsensusKeysInvertible θ kc) (k : Fin (N + 1)) :
    decryptState (consensusLockedVec L₀ θ kc) θ kc k = encryptState L₀ θ kc k := by
  induction k using Fin.induction with
  | zero =>
    rw [decryptState_zero, consensusLockedVec_eq]
  | succ i ih =>
    rw [decryptState_succ, ih, encryptState_castSucc]
    exact applyOpVec_applyInvOpVec (hinv.layer i) (encryptState L₀ θ kc i.succ)

/-- Theorem 1, Item 1 (`thm:correctness`, `main.tex:348`): after full decryption across all `N`
invertible layers, the aggregate state equals `∑_{i=1}^N O_i`. -/
theorem correctness_aggregate_recovery {N p D : ℕ} [Fact p.Prime]
    (keys : Fin N → ObfKey p D) (data : Fin N → Fin D → ZMod p)
    (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (hinv : ConsensusKeysInvertible θ kc) :
    let obf := obfuscateAll keys data
    let L₀ := initialAggregate obf
    decryptState (consensusLockedVec L₀ θ kc) θ kc (Fin.last N) = L₀ := by
  intro obf L₀
  rw [decryptState_eq_encryptState L₀ θ kc hinv (Fin.last N), encryptState_last]

/-- Theorem 1, Item 2 (`thm:correctness`, `main.tex:349`): each client `C_i` recovers its private
data vector `D_i = (O_i - r_i) · λ_i⁻¹` exactly (unconditionally, since `λ_i ∈ 𝔽_p^×`). -/
theorem correctness_deobfuscation {p D : ℕ}
    (key : ObfKey p D) (x : Fin D → ZMod p) :
    deobfuscate key (obfuscate key x) = x := by
  funext d
  rw [deobfuscate_apply, obfuscate_apply, add_sub_cancel_right, mul_comm, ← mul_assoc]
  have hmul : (((key.lam⁻¹ : (ZMod p)ˣ) : ZMod p) * (key.lam : ZMod p)) = 1 := by
    exact_mod_cast Units.inv_mul key.lam
  rw [hmul, one_mul]

/-- Theorem 1, Item 3 (`thm:correctness`, `main.tex:350`): under `ConsensusKeysInvertible`,
every recomputed client step checksum matches the coordinator's precomputed checksum:
`σ'_{S,j} = σ_{S,j}` for all `j : Fin N`. -/
theorem correctness_step_checksums {N p D : ℕ} [Fact p.Prime] {α : Type*}
    (H : ZMod p → α) (keys : Fin N → ObfKey p D) (data : Fin N → Fin D → ZMod p)
    (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (hinv : ConsensusKeysInvertible θ kc) (j : Fin N) :
    let obf := obfuscateAll keys data
    let L₀ := initialAggregate obf
    clientStepChecksum H (consensusLockedVec L₀ θ kc) θ kc j =
      coordStepChecksums H L₀ θ kc j := by
  intro obf L₀
  rw [clientStepChecksum_eq, coordStepChecksums_apply,
    decryptState_eq_encryptState L₀ θ kc hinv j.succ]

/-- Theorem 1, Item 4 (`thm:correctness`, `main.tex:351`): under `ConsensusKeysInvertible` and
non-vanishing aggregate coordinates `∀ d, (∑_i O_{i,d}) ≠ 0`, every final data checksum equals
`1` in `𝔽_p`, and their sum equals `(D : 𝔽_p)`. -/
theorem correctness_data_checksums {N p D : ℕ} [Fact p.Prime]
    (keys : Fin N → ObfKey p D) (data : Fin N → Fin D → ZMod p)
    (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (hinv : ConsensusKeysInvertible θ kc)
    (hnz : ∀ d : Fin D, initialAggregate (obfuscateAll keys data) d ≠ 0) :
    let obf := obfuscateAll keys data
    let L₀ := initialAggregate obf
    let LN := decryptState (consensusLockedVec L₀ θ kc) θ kc (Fin.last N)
    (∀ d : Fin D, dataChecksum obf LN d = 1) ∧
      (∑ d : Fin D, dataChecksum obf LN d = (D : ZMod p)) := by
  intro obf L₀ LN
  have hLN : LN = L₀ := correctness_aggregate_recovery keys data θ kc hinv
  have hcoord : ∀ d : Fin D, dataChecksum obf LN d = 1 := by
    intro d
    rw [dataChecksum_apply, hLN]
    exact div_self (hnz d)
  refine ⟨hcoord, ?_⟩
  simp [hcoord]

/-- When `D < p`, the natural-number representative `ZMod.val` of `∑_d σ_{D,d}` equals `D`. -/
theorem correctness_data_checksums_val {N p D : ℕ} [Fact p.Prime]
    (keys : Fin N → ObfKey p D) (data : Fin N → Fin D → ZMod p)
    (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (hinv : ConsensusKeysInvertible θ kc)
    (hnz : ∀ d : Fin D, initialAggregate (obfuscateAll keys data) d ≠ 0)
    (hDp : D < p) :
    let obf := obfuscateAll keys data
    let L₀ := initialAggregate obf
    let LN := decryptState (consensusLockedVec L₀ θ kc) θ kc (Fin.last N)
    (∑ d : Fin D, dataChecksum obf LN d).val = D := by
  intro obf L₀ LN
  rw [(correctness_data_checksums keys data θ kc hinv hnz).2, ZMod.val_natCast_of_lt hDp]

/-- Bundled Theorem 1 (Correctness, `thm:correctness`, `main.tex:344-382`) under the sharp
invertibility (`ConsensusKeysInvertible`) and non-vanishing aggregate (`hnz`) hypotheses:
all four clauses hold simultaneously. -/
theorem theorem_correctness {N p D : ℕ} [Fact p.Prime] {α : Type*}
    (H : ZMod p → α) (keys : Fin N → ObfKey p D) (data : Fin N → Fin D → ZMod p)
    (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (hinv : ConsensusKeysInvertible θ kc)
    (hnz : ∀ d : Fin D, initialAggregate (obfuscateAll keys data) d ≠ 0) :
    let obf := obfuscateAll keys data
    let L₀ := initialAggregate obf
    let LC := consensusLockedVec L₀ θ kc
    let LN := decryptState LC θ kc (Fin.last N)
    (LN = L₀) ∧
      (∀ i : Fin N, deobfuscate (keys i) (obf i) = data i) ∧
      (∀ j : Fin N, clientStepChecksum H LC θ kc j = coordStepChecksums H L₀ θ kc j) ∧
      (∀ d : Fin D, dataChecksum obf LN d = 1) ∧
      (∑ d : Fin D, dataChecksum obf LN d = (D : ZMod p)) := by
  intro obf L₀ LC LN
  have h1 : LN = L₀ := correctness_aggregate_recovery keys data θ kc hinv
  have h2 : ∀ i : Fin N, deobfuscate (keys i) (obf i) = data i := by
    intro i
    rw [show obf i = obfuscate (keys i) (data i) from obfuscateAll_apply keys data i]
    exact correctness_deobfuscation (keys i) (data i)
  have h3 : ∀ j : Fin N, clientStepChecksum H LC θ kc j = coordStepChecksums H L₀ θ kc j :=
    fun j => correctness_step_checksums H keys data θ kc hinv j
  have h4 := correctness_data_checksums keys data θ kc hinv hnz
  exact ⟨h1, h2, h3, h4.1, h4.2⟩

/-! ### Honest Sequential Execution -/

/-- Every prefix `k ≤ N` of honest sequential execution agrees identically with Algorithm 2's
decryption state `decryptState LC θ kc ⟨k, _⟩` (and with `encryptState L₀ θ kc ⟨k, _⟩`). -/
theorem honest_protocol_prefix_eq {N p D : ℕ} [Fact p.Prime] {α : Type*} [DecidableEq α]
    (H : ZMod p → α) (L₀ : Fin D → ZMod p) (θ : Fin N → OpCode)
    (kc : Fin N → Fin D → ZMod p) (τ : ℕ)
    (hinv : ConsensusKeysInvertible θ kc) :
    ∀ (k : ℕ) (hk : k ≤ N),
      runProtocolPrefix H θ kc (coordStepChecksums H L₀ θ kc) τ (fun _ => .honest)
        (consensusLockedVec L₀ θ kc) k hk =
        .ok (encryptState L₀ θ kc ⟨k, Nat.lt_succ_of_le hk⟩)
  | 0, _ => by
    rw [runProtocolPrefix_zero, consensusLockedVec_eq]
    rfl
  | k + 1, hk => by
    have ih := honest_protocol_prefix_eq H L₀ θ kc τ hinv k (Nat.le_of_succ_le hk)
    rw [runProtocolPrefix_succ, ih]
    simp only
    rw [validateWithRetries_const]
    have hcast : (⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ : Fin (N + 1)) =
        (⟨k, hk⟩ : Fin N).castSucc := rfl
    have hsucc : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (N + 1)) =
        (⟨k, hk⟩ : Fin N).succ := rfl
    have hcancel : applyOpVec (θ ⟨k, hk⟩)
        (encryptState L₀ θ kc ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩) (kc ⟨k, hk⟩) =
        encryptState L₀ θ kc (⟨k, hk⟩ : Fin N).succ := by
      rw [hcast, encryptState_castSucc]
      exact applyOpVec_applyInvOpVec (hinv.layer ⟨k, hk⟩) _
    rw [hcancel, coordStepChecksums_apply, hsucc]
    simp only [↓reduceIte]

/-- Full honest sequential execution (`runProtocol`) completes without aborting and returns the
exact initial aggregate `L₀ = ∑_i O_i`. -/
theorem honest_protocol_succeeds {N p D : ℕ} [Fact p.Prime] {α : Type*} [DecidableEq α]
    (H : ZMod p → α) (L₀ : Fin D → ZMod p) (θ : Fin N → OpCode)
    (kc : Fin N → Fin D → ZMod p) (τ : ℕ)
    (hinv : ConsensusKeysInvertible θ kc) :
    runProtocol H θ kc (coordStepChecksums H L₀ θ kc) τ (fun _ => .honest)
      (consensusLockedVec L₀ θ kc) = .ok L₀ := by
  rw [runProtocol_eq_prefix, honest_protocol_prefix_eq H L₀ θ kc τ hinv N le_rfl]
  have hlast : (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) = Fin.last N := rfl
  rw [hlast, encryptState_last]

/-! ### Counterexamples for Omitted Invertibility and Non-Vanishing Hypotheses -/

/-- Counterexample showing `ConsensusKeysInvertible` is necessary for Theorem 1, Items 1 and 3:
in `𝔽_5` (`N = 1, D = 1`), choosing `θ_0 = ×` and `k_{c,0,0} = 0` (which belongs to `𝔽_5^1` as
stated in `main.tex:159, 218`) satisfies `OverflowCondition`, yet `L^(1) ≠ ∑_i O_i`, and in fact
multiplication by `0` admits no left inverse on `𝔽_5` at all. -/
theorem correctness_fails_zero_mul_key :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ (keys : Fin 1 → ObfKey 5 1) (data : Fin 1 → Fin 1 → ZMod 5)
      (θ : Fin 1 → OpCode) (kc : Fin 1 → Fin 1 → ZMod 5),
      OverflowCondition data keys ∧
      (let obf := obfuscateAll keys data
       let L₀ := initialAggregate obf
       decryptState (consensusLockedVec L₀ θ kc) θ kc (Fin.last 1) ≠ L₀) ∧
      (¬ ∃ g : ZMod 5 → ZMod 5, ∀ x : ZMod 5, g (applyOp .mul x 0) = x) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let keys : Fin 1 → ObfKey 5 1 := fun _ => ⟨1, fun _ => 0⟩
  let data : Fin 1 → Fin 1 → ZMod 5 := fun _ _ => 1
  let θ : Fin 1 → OpCode := fun _ => .mul
  let kc : Fin 1 → Fin 1 → ZMod 5 := fun _ _ => 0
  refine ⟨keys, data, θ, kc, ?_, ?_, ?_⟩
  · rw [overflowCondition_iff]
    intro i j d d'
    fin_cases i; fin_cases j; fin_cases d; fin_cases d'
    decide
  · intro obf L₀ hEq
    have h0 := congrFun hEq 0
    have hL0 : L₀ 0 = (1 : ZMod 5) := by
      simp [L₀, obf, initialAggregate_apply, obfuscateAll_apply, obfuscate_apply, keys, data]
    have hdec : decryptState (consensusLockedVec L₀ θ kc) θ kc (Fin.last 1) 0 = (0 : ZMod 5) := by
      have hlast : (Fin.last 1 : Fin 2) = (0 : Fin 1).succ := rfl
      rw [hlast, decryptState_succ, applyOpVec_apply]
      simp [θ, kc]
    rw [hdec, hL0] at h0
    exact (by decide : (0 : ZMod 5) ≠ 1) h0
  · rintro ⟨g, hg⟩
    have h0 := hg 0
    have h1 := hg 1
    simp only [applyOp_mul, zero_mul, one_mul] at h0 h1
    exact (by decide : (0 : ZMod 5) ≠ 1) (h0.symm.trans h1)

/-- Counterexample showing non-vanishing aggregate coordinates (`∀ d, ∑_i O_{i,d} ≠ 0`) are
necessary for Theorem 1, Item 4 (`main.tex:275, 351`): even in `𝔽_7` with nonzero payloads
`D_0 = D_1 = 1`, `r_0 = r_1 = 0` (satisfying `OverflowCondition`: `1 + 2·0 < 7`), invertible
`λ_0 = 3, λ_1 = 4 ∈ 𝔽_7^×`, and `ConsensusKeysInvertible`, the obfuscated sum vanishes
(`O_0 + O_1 = 3 + 4 = 0` in `𝔽_7`), so `L^(2)_0` is not a unit in `𝔽_7` and `σ_{D,0} ≠ 1`. -/
theorem dataChecksum_fails_zero_aggregate :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∃ (keys : Fin 2 → ObfKey 7 1) (data : Fin 2 → Fin 1 → ZMod 7)
      (θ : Fin 2 → OpCode) (kc : Fin 2 → Fin 1 → ZMod 7),
      OverflowCondition data keys ∧
      ConsensusKeysInvertible θ kc ∧
      (∀ i d, data i d ≠ 0) ∧
      (let obf := obfuscateAll keys data
       let L₀ := initialAggregate obf
       let LN := decryptState (consensusLockedVec L₀ θ kc) θ kc (Fin.last 2)
       ¬ IsUnit (LN 0) ∧ dataChecksum obf LN 0 ≠ 1) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let lam0 : (ZMod 7)ˣ := Units.mkOfMulEqOne 3 5 (by decide)
  let lam1 : (ZMod 7)ˣ := Units.mkOfMulEqOne 4 2 (by decide)
  let keys : Fin 2 → ObfKey 7 1 := ![⟨lam0, fun _ => 0⟩, ⟨lam1, fun _ => 0⟩]
  let data : Fin 2 → Fin 1 → ZMod 7 := fun _ _ => 1
  let θ : Fin 2 → OpCode := ![.add, .sub]
  let kc : Fin 2 → Fin 1 → ZMod 7 := ![fun _ => 2, fun _ => 5]
  have hinv : ConsensusKeysInvertible θ kc := by
    rw [consensusKeysInvertible_iff]
    intro i
    rw [vecOpInvertible_iff]
    intro d
    fin_cases i <;> simp [θ]
  refine ⟨keys, data, θ, kc, ?_, hinv, ?_, ?_⟩
  · rw [overflowCondition_iff]
    intro i j d d'
    fin_cases i <;> fin_cases j <;> fin_cases d <;> fin_cases d' <;> decide
  · intro i d
    decide
  · have hL0 : initialAggregate (obfuscateAll keys data) 0 = (0 : ZMod 7) := by
      rw [initialAggregate_apply, Fin.sum_univ_two]
      simp only [obfuscateAll_apply, obfuscate_apply, keys, data, lam0, lam1,
        Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_mkOfMulEqOne, mul_one, add_zero]
      decide
    have hLN : decryptState (consensusLockedVec
        (initialAggregate (obfuscateAll keys data)) θ kc) θ kc (Fin.last 2) =
        initialAggregate (obfuscateAll keys data) :=
      correctness_aggregate_recovery keys data θ kc hinv
    refine ⟨?_, ?_⟩
    · rw [hLN, hL0]
      exact not_isUnit_zero
    · rw [dataChecksum_apply, hLN, hL0, zero_div]
      decide

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witness for Theorem 1 -/

/-- Unconditional non-degenerate witness for `theorem_correctness` and `honest_protocol_succeeds`:
`p = 11`, `N = 4` clients, `D = 2` dimensions, exercising all four operation codes
`{add, sub, mul, div}`, distinct non-trivial data vectors, non-zero masking offsets, an injective
8-bit hash `H`, and simultaneously satisfying `OverflowCondition`, `ConsensusKeysInvertible`,
non-vanishing aggregate coordinates, `D < p`, and all four conclusions of Theorem 1. -/
theorem correctness_nonvacuity :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    ∃ (H : ZMod 11 → BitVec 8) (keys : Fin 4 → ObfKey 11 2)
      (data : Fin 4 → Fin 2 → ZMod 11)
      (θ : Fin 4 → OpCode) (kc : Fin 4 → Fin 2 → ZMod 11),
      Function.Injective H ∧
      OverflowCondition data keys ∧
      ConsensusKeysInvertible θ kc ∧
      (∀ d : Fin 2, initialAggregate (obfuscateAll keys data) d ≠ 0) ∧
      (let obf := obfuscateAll keys data
       let L₀ := initialAggregate obf
       let LC := consensusLockedVec L₀ θ kc
       let LN := decryptState LC θ kc (Fin.last 4)
       LN = L₀ ∧
         (∀ i : Fin 4, deobfuscate (keys i) (obf i) = data i) ∧
         (∀ j : Fin 4, clientStepChecksum H LC θ kc j = coordStepChecksums H L₀ θ kc j) ∧
         (∀ d : Fin 2, dataChecksum obf LN d = 1) ∧
         (∑ d : Fin 2, dataChecksum obf LN d).val = 2 ∧
         runProtocol H θ kc (coordStepChecksums H L₀ θ kc) 3 (fun _ => .honest) LC = .ok L₀) := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  let H : ZMod 11 → BitVec 8 := fun x => BitVec.ofNat 8 x.val
  let u2 : (ZMod 11)ˣ := Units.mkOfMulEqOne 2 6 (by decide)
  let u3 : (ZMod 11)ˣ := Units.mkOfMulEqOne 3 4 (by decide)
  let u5 : (ZMod 11)ˣ := Units.mkOfMulEqOne 5 9 (by decide)
  let u7 : (ZMod 11)ˣ := Units.mkOfMulEqOne 7 8 (by decide)
  let keys : Fin 4 → ObfKey 11 2 :=
    ![⟨u2, ![2, 2]⟩, ⟨u3, ![2, 1]⟩, ⟨u5, ![1, 1]⟩, ⟨u7, ![2, 2]⟩]
  let data : Fin 4 → Fin 2 → ZMod 11 :=
    ![![1, 2], ![2, 1], ![1, 0], ![2, 2]]
  let θ : Fin 4 → OpCode := ![.add, .sub, .mul, .div]
  let kc : Fin 4 → Fin 2 → ZMod 11 :=
    ![![3, 4], ![5, 6], ![2, 3], ![4, 5]]
  have hH : Function.Injective H := by
    intro a b hab
    have hval : a.val = b.val := by
      have := congrArg BitVec.toNat hab
      simp only [H, BitVec.toNat_ofNat] at this
      have ha : a.val < 2 ^ 8 := lt_trans a.val_lt (by decide)
      have hb : b.val < 2 ^ 8 := lt_trans b.val_lt (by decide)
      rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact ZMod.val_injective 11 hval
  have hov : OverflowCondition data keys := by
    rw [overflowCondition_iff]
    intro i j d d'
    fin_cases i <;> fin_cases j <;> fin_cases d <;> fin_cases d' <;> decide
  have hinv : ConsensusKeysInvertible θ kc := by
    rw [consensusKeysInvertible_iff]
    intro i
    rw [vecOpInvertible_iff]
    intro d
    rw [opInvertible_iff]
    fin_cases i <;> fin_cases d <;> decide
  have hnz : ∀ d : Fin 2, initialAggregate (obfuscateAll keys data) d ≠ 0 := by
    intro d
    fin_cases d
    · rw [initialAggregate_apply, Fin.sum_univ_four]
      simp only [obfuscateAll_apply, obfuscate_apply, keys, data, u2, u3, u5, u7,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val]
      decide
    · rw [initialAggregate_apply, Fin.sum_univ_four]
      simp only [obfuscateAll_apply, obfuscate_apply, keys, data, u2, u3, u5, u7,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val]
      decide
  refine ⟨H, keys, data, θ, kc, hH, hov, hinv, hnz, ?_⟩
  have hthm := theorem_correctness H keys data θ kc hinv hnz
  have hval := correctness_data_checksums_val keys data θ kc hinv hnz (by decide)
  have hrun := honest_protocol_succeeds H (initialAggregate (obfuscateAll keys data))
    θ kc 3 hinv
  exact ⟨hthm.1, hthm.2.1, hthm.2.2.1, hthm.2.2.2.1, hval, hrun⟩

end Papers.arxiv_2601_00418
