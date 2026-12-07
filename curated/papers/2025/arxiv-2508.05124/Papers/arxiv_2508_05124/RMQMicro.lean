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
public import Mathlib.Data.Nat.Log

/-!
# Fischer–Heun Micro-Block Cartesian Signatures for Linear-Space RMQ

Four-Russians micro-block layer supporting the deterministic `O(n)`-space, `O(1)`-query Range
Minimum Query structure in `RMQ.lean`. Computes monotone-stack Cartesian signatures of length
`≤ 2 * b` for blocks of size `b = max 1 (⌊log₂(n + 2) / 4⌋)` and precomputes all `4^b` micro-block
`b × b` argmin tables in deterministic `O(n)` primitive steps and `O(n)` words of space.

## Main definitions

* `rmqBlockSize`: block size `b = max 1 (Nat.log 2 (n + 2) / 4)`.
* `buildAllMicroLoop`: precomputes all `4^b` micro-block argmin tables.
* `buildBlocksLoop`: computes Cartesian signatures and block argmins for all blocks of `A`.
* `BlockInv`: micro-block and block-minimum correctness invariant.

## Main results

* `four_pow_block_mul_cube_le`, `sparse_table_cells_le`: linear-space/time arithmetic bounds.
* `buildAllMicroLoop_spec`, `buildBlocksLoop_spec`: exactness and `O(n)` step bounds.
-/

public section

namespace Papers.arxiv_2508_05124

/-! ## Array `getD` Helpers -/

theorem array_getD_push_lt {α : Type*} (a : Array α) (x d : α) {i : ℕ} (hi : i < a.size) :
    (a.push x).getD i d = a.getD i d := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem (by rw [Array.size_push]; omega),
    Array.getElem?_eq_getElem hi, Option.getD_some, Option.getD_some,
    Array.getElem_push_lt hi]

theorem array_getD_push_eq {α : Type*} (a : Array α) (x d : α) {i : ℕ} (hi : i = a.size) :
    (a.push x).getD i d = x := by
  subst hi
  rw [Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem (by rw [Array.size_push]; omega), Option.getD_some,
    Array.getElem_push_eq]

/-! ## Block Size & Arithmetic Bounds -/

/-- Block size `b = max 1 (Nat.log 2 (n + 2) / 4)` for Fischer–Heun linear-space RMQ. -/
@[expose] def rmqBlockSize (n : ℕ) : ℕ :=
  max 1 (Nat.log 2 (n + 2) / 4)

theorem rmqBlockSize_pos (n : ℕ) : 0 < rmqBlockSize n := by
  simp [rmqBlockSize]

theorem rmqBlockSize_le_add_one (n : ℕ) : rmqBlockSize n ≤ n + 1 := by
  have := Nat.log_lt_self 2 (show n + 2 ≠ 0 by omega)
  simp only [rmqBlockSize]; omega

private theorem cube_le_two_pow : ∀ b : ℕ, b * b * b ≤ 2 ^ (2 * b + 2) := by
  intro b
  induction b with
  | zero => simp
  | succ b ih =>
    have hpow : 2 ^ (2 * (b + 1) + 2) = 4 * 2 ^ (2 * b + 2) := by
      have : 2 * (b + 1) + 2 = (2 * b + 2) + 2 := by omega
      rw [this, Nat.pow_add, show (2 : ℕ) ^ 2 = 4 from rfl, Nat.mul_comm]
    rcases b with _ | _ | _ | _ | b
    · decide
    · decide
    · decide
    · decide
    · set m := b + 4
      have h1 : m * m ≤ m * m * m := Nat.le_mul_of_pos_right (m * m) (by omega)
      have h2 : 4 * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
      have h3 : 4 * (m * m) ≤ m * (m * m) := Nat.mul_le_mul_right (m * m) (by omega)
      have hassoc : m * (m * m) = m * m * m := (Nat.mul_assoc m m m).symm
      have hexp : (m + 1) * (m + 1) * (m + 1) = m * m * m + 3 * (m * m) + 3 * m + 1 := by
        have hsq : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
        rw [hsq, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_one,
          Nat.mul_assoc 2 m m]
        omega
      calc (m + 1) * (m + 1) * (m + 1)
          = m * m * m + 3 * (m * m) + 3 * m + 1 := hexp
        _ ≤ 4 * (m * m * m) := by omega
        _ ≤ 4 * 2 ^ (2 * m + 2) := Nat.mul_le_mul_left 4 ih
        _ = 2 ^ (2 * (m + 1) + 2) := hpow.symm

/-- Fundamental time & space bound for the Four-Russians micro-block table:
`4 ^ b * b ^ 3 ≤ 4 * n + 16` for `b = rmqBlockSize n`. -/
theorem four_pow_block_mul_cube_le (n : ℕ) :
    4 ^ (rmqBlockSize n) * (rmqBlockSize n * rmqBlockSize n * rmqBlockSize n) ≤ 4 * n + 16 := by
  set k := Nat.log 2 (n + 2)
  have h2k : 2 ^ k ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
  by_cases hk : k < 4
  · have hb : rmqBlockSize n = 1 := by
      simp only [rmqBlockSize]
      have : k / 4 = 0 := Nat.div_eq_of_lt hk
      rw [this]; rfl
    rw [hb]; omega
  · have hb : rmqBlockSize n = k / 4 := by
      simp only [rmqBlockSize]
      have : 1 ≤ k / 4 := Nat.div_pos (by omega) (by omega)
      exact Nat.max_eq_right this
    rw [hb]
    set q := k / 4
    have h4q : 4 * q ≤ k := Nat.mul_div_le k 4
    have h4pow : 4 ^ q = 2 ^ (2 * q) := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← Nat.pow_mul]
    calc 4 ^ q * (q * q * q) = 2 ^ (2 * q) * (q * q * q) := by rw [h4pow]
      _ ≤ 2 ^ (2 * q) * 2 ^ (2 * q + 2) := Nat.mul_le_mul_left _ (cube_le_two_pow q)
      _ = 2 ^ (4 * q + 2) := by rw [← Nat.pow_add]; congr 1; omega
      _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = 4 * 2 ^ k := by rw [Nat.pow_add, show (2 : ℕ) ^ 2 = 4 from rfl, Nat.mul_comm]
      _ ≤ 4 * (n + 2) := Nat.mul_le_mul_left 4 h2k
      _ ≤ 4 * n + 16 := by omega

theorem four_pow_block_mul_sq_le (n : ℕ) :
    4 ^ (rmqBlockSize n) * (rmqBlockSize n * rmqBlockSize n) ≤ 4 * n + 16 := by
  have hb : 1 ≤ rmqBlockSize n := rmqBlockSize_pos n
  have h1 : rmqBlockSize n * rmqBlockSize n ≤
      rmqBlockSize n * rmqBlockSize n * rmqBlockSize n :=
    Nat.le_mul_of_pos_right _ hb
  exact le_trans (Nat.mul_le_mul_left _ h1) (four_pow_block_mul_cube_le n)

theorem four_pow_block_le (n : ℕ) :
    4 ^ (rmqBlockSize n) ≤ 4 * n + 16 := by
  have hb : 1 ≤ rmqBlockSize n * rmqBlockSize n :=
    Nat.mul_pos (rmqBlockSize_pos n) (rmqBlockSize_pos n)
  exact le_trans (Nat.le_mul_of_pos_right _ hb) (four_pow_block_mul_sq_le n)

/-- Number of blocks `N_B = (n + b - 1) / b` times `log(N_B + 1) + 1` is `O(n)`. -/
theorem sparse_table_cells_le (n : ℕ) :
    let b := rmqBlockSize n
    let nb := (n + b - 1) / b
    nb * (Nat.log 2 (nb + 1) + 1) ≤ 10 * n + 10 := by
  set b := rmqBlockSize n
  set nb := (n + b - 1) / b
  have hb : 0 < b := rmqBlockSize_pos n
  have hnb_le : nb ≤ n + 1 := by
    exact Nat.div_le_of_le_mul (show n + b - 1 ≤ b * (n + 1) by
      have : 1 * n ≤ b * n := Nat.mul_le_mul_right n hb
      rw [Nat.mul_add, Nat.mul_one]; omega)
  have hlog_le : Nat.log 2 (nb + 1) ≤ 4 * b + 3 := by
    have h1 : nb + 1 ≤ n + 2 := by omega
    have h2 : Nat.log 2 (nb + 1) ≤ Nat.log 2 (n + 2) := Nat.log_mono_right h1
    have h3 : Nat.log 2 (n + 2) / 4 ≤ b := Nat.le_max_right 1 _
    omega
  have hnb_mul : nb * b ≤ n + b := by
    have hdiv : (n + b - 1) / b * b ≤ n + b - 1 := Nat.div_mul_le_self (n + b - 1) b
    change nb * b ≤ n + b - 1 at hdiv
    omega
  change nb * (Nat.log 2 (nb + 1) + 1) ≤ 10 * n + 10
  by_cases hn : n = 0
  · subst hn
    have hlog2 : Nat.log 2 2 = 1 := by decide
    have hb1 : b = 1 := by simp [b, rmqBlockSize, hlog2]
    have hnb0 : nb = 0 := by simp [nb, hb1]
    rw [hnb0]; simp
  · have hb_half : 2 * b ≤ n + 2 := by
      have hlog : Nat.log 2 (n + 2) ≤ n + 2 := by
        have := Nat.log_lt_self 2 (show n + 2 ≠ 0 by omega); omega
      simp only [b, rmqBlockSize]
      omega
    calc nb * (Nat.log 2 (nb + 1) + 1)
        ≤ nb * (4 * b + 4) := Nat.mul_le_mul_left nb (by omega)
      _ = 4 * (nb * b) + 4 * nb := by
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm nb 4, Nat.mul_assoc]
      _ ≤ 4 * (n + b) + 4 * (n + 1) := by
          have := Nat.mul_le_mul_left 4 hnb_mul
          have := Nat.mul_le_mul_left 4 hnb_le
          omega
      _ ≤ 10 * n + 10 := by omega

/-! ## Monotone-Stack Cartesian Signatures & Micro-Block Table -/

/-- Pop elements strictly greater than `v` from monotone stack `st`, encoding each pop as bit `0`
in `sig`. -/
private def popGreater (A : Array ℕ) (base v : ℕ) :
    List ℕ → ℕ → ℕ → CostM (List ℕ × ℕ × ℕ)
  | [], sig, bits => CostM.charge 1 ([], sig, bits)
  | top :: rest, sig, bits =>
    if v < A.getD (base + top) 0 then
      (popGreater A base v rest (sig * 2) (bits + 1)).bind fun r => CostM.charge 2 r
    else
      CostM.charge 2 (top :: rest, sig, bits)

/-- Compute the `≤ 2 * len`-bit monotone-stack signature of block `A[base .. base + len)`. -/
def blockSigLoop (A : Array ℕ) (base len i : ℕ) (st : List ℕ) (sig bits : ℕ) :
    CostM ℕ :=
  if i < len then
    (popGreater A base (A.getD (base + i) 0) st sig bits).bind fun ⟨st', sig', bits'⟩ =>
      (blockSigLoop A base len (i + 1) (i :: st') (sig' * 2 + 1) (bits' + 1)).bind fun out =>
        CostM.charge 2 out
  else
    CostM.charge 1 sig
termination_by len - i

/-- Step-counted binary decoding from MSB to LSB. -/
def decodeBitsCost : ℕ → List Bool → CostM (List Bool)
  | 0, acc => CostM.charge 1 acc
  | n + 1, acc =>
    (decodeBitsCost ((n + 1) / 2) (((n + 1) % 2 == 1) :: acc)).bind fun out => CostM.charge 1 out
termination_by n => n

/-- Replay a list of push/pop bits to build the array of monotone stacks at each push step. -/
def replayState : List Bool → ℕ × List ℕ × Array (List ℕ) → ℕ × List ℕ × Array (List ℕ)
  | [], s => s
  | true :: bs, (i, st, acc) => replayState bs (i + 1, i :: st, acc.push (i :: st))
  | false :: bs, (i, st, acc) => replayState bs (i, st.tail, acc)

/-- Step-counted replay of a list of push/pop bits. -/
private def replayBitsCost :
    List Bool → ℕ → List ℕ → Array (List ℕ) → CostM (Array (List ℕ))
  | [], _, _, acc => CostM.charge 1 acc
  | true :: bs, i, st, acc =>
    let st' := i :: st
    (replayBitsCost bs (i + 1) st' (acc.push st')).bind fun out => CostM.charge 2 out
  | false :: bs, i, st, acc =>
    (replayBitsCost bs i st.tail acc).bind fun out => CostM.charge 2 out

/-- Find the smallest index `≥ i` in a descending monotone stack `st` (the last element `≥ i`),
with explicit step count. -/
def stackArgminCost (i : ℕ) : List ℕ → CostM ℕ
  | [] => CostM.charge 1 i
  | [x] => if i ≤ x then CostM.charge 1 x else CostM.charge 1 i
  | x :: y :: xs =>
    if i ≤ x then
      if i ≤ y then
        (stackArgminCost i (y :: xs)).bind fun out => CostM.charge 1 out
      else
        CostM.charge 2 x
    else
      CostM.charge 1 i

/-- Fill the `b * b` flattened argmin table for one signature `sig`. -/
private def fillSigCells (b : ℕ) (stArr : Array (List ℕ)) (idx : ℕ) (acc : Array ℕ) :
    CostM (Array ℕ) :=
  if idx < b * b then
    let i := idx / b
    let j := idx % b
    if i ≤ j then
      (stackArgminCost i (stArr.getD j [])).bind fun m =>
        (fillSigCells b stArr (idx + 1) (acc.push m)).bind fun out => CostM.charge 2 out
    else
      (fillSigCells b stArr (idx + 1) (acc.push i)).bind fun out => CostM.charge 2 out
  else
    CostM.charge 1 acc
termination_by b * b - idx

/-- Precompute the `b × b` argmin table for one signature `sig` (flattened as length `b * b`). -/
private def buildSigTable (b sig : ℕ) : CostM (Array ℕ) :=
  (decodeBitsCost sig []).bind fun bs =>
    (replayBitsCost bs 0 [] #[]).bind fun stArr =>
      fillSigCells b stArr 0 #[]

/-! ### Correctness of Monotone-Stack Signatures -/

private def StackInv (A : Array ℕ) (base i : ℕ) (st : List ℕ) : Prop :=
  st.Pairwise (· > ·) ∧
  (∀ x ∈ st, x < i) ∧
  (st.Pairwise fun y x => A.getD (base + x) 0 ≤ A.getD (base + y) 0) ∧
  (∀ k < i, ∃ m ∈ st, k ≤ m ∧ A.getD (base + m) 0 ≤ A.getD (base + k) 0)

private def StackInvAt (A : Array ℕ) (base i v : ℕ) (st : List ℕ) : Prop :=
  st.Pairwise (· > ·) ∧
  (∀ x ∈ st, x < i) ∧
  (st.Pairwise fun y x => A.getD (base + x) 0 ≤ A.getD (base + y) 0) ∧
  (∀ k < i, (∃ m ∈ st, k ≤ m ∧ A.getD (base + m) 0 ≤ A.getD (base + k) 0) ∨
    v ≤ A.getD (base + k) 0)

private theorem popGreater_spec_aux (A : Array ℕ) (base i v : ℕ) (st : List ℕ) (sig bits : ℕ)
    (hinv : StackInvAt A base i v st) :
    let res := popGreater A base v st sig bits
    let st' := res.val.1
    let sig' := res.val.2.1
    let bits' := res.val.2.2
    let pops := st.length - st'.length
    st'.length ≤ st.length ∧
    sig' = sig * 2 ^ pops ∧
    bits' = bits + pops ∧
    st' = st.drop pops ∧
    res.cost ≤ 2 * pops + 2 ∧
    StackInvAt A base i v st' ∧
    (∀ x ∈ st', A.getD (base + x) 0 ≤ v) := by
  induction st generalizing sig bits with
  | nil =>
    simp only [popGreater, CostM.val_charge, CostM.cost_charge, List.length_nil, Nat.sub_self,
      Nat.pow_zero, Nat.mul_one, Nat.add_zero, List.drop_zero, le_rfl, true_and,
      List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by omega, hinv⟩
  | cons top rest ih =>
    obtain ⟨hpw_gt, hlt_i, hpw_val, hcov⟩ := hinv
    by_cases hgt : v < A.getD (base + top) 0
    · have hinv_rest : StackInvAt A base i v rest := by
        refine ⟨hpw_gt.tail, fun x hx => hlt_i x (List.mem_cons_of_mem _ hx), hpw_val.tail, ?_⟩
        intro k hk
        rcases hcov k hk with ⟨m, hm, hkm, hle⟩ | hvle
        · rcases List.mem_cons.mp hm with rfl | hmr
          · exact Or.inr (by omega)
          · exact Or.inl ⟨m, hmr, hkm, hle⟩
        · exact Or.inr hvle
      obtain ⟨hlen, hsig, hbits, hdrop, hcost, hinv', hle_v⟩ :=
        ih (sig * 2) (bits + 1) hinv_rest
      simp only [popGreater, hgt, ↓reduceIte, CostM.val_bind, CostM.val_charge,
        CostM.cost_bind, CostM.cost_charge, List.length_cons]
      set res := popGreater A base v rest (sig * 2) (bits + 1)
      have hpops : rest.length + 1 - res.val.1.length = (rest.length - res.val.1.length) + 1 := by
        omega
      refine ⟨by omega, ?_, by omega, ?_, by omega, hinv', hle_v⟩
      · rw [hsig, hpops, Nat.pow_succ, ← Nat.mul_assoc]
        rw [Nat.mul_assoc, Nat.mul_comm 2, ← Nat.mul_assoc]
      · rw [hpops, List.drop_succ_cons]
        exact hdrop
    · simp only [popGreater, hgt, ↓reduceIte, CostM.val_charge, CostM.cost_charge,
        Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.add_zero, List.drop_zero, le_rfl, true_and]
      refine ⟨⟨hpw_gt, hlt_i, hpw_val, hcov⟩, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxr
      · omega
      · have hle_top := (List.pairwise_cons.mp hpw_val).1 x hxr
        omega

private theorem popGreater_spec (A : Array ℕ) (base i : ℕ) (st : List ℕ) (sig bits : ℕ)
    (hinv : StackInv A base i st) :
    let v := A.getD (base + i) 0
    let res := popGreater A base v st sig bits
    let st' := res.val.1
    let sig' := res.val.2.1
    let bits' := res.val.2.2
    let pops := st.length - st'.length
    st'.length ≤ st.length ∧
    sig' = sig * 2 ^ pops ∧
    bits' = bits + pops ∧
    st' = st.drop pops ∧
    res.cost ≤ 2 * pops + 2 ∧
    StackInv A base (i + 1) (i :: st') := by
  set v := A.getD (base + i) 0
  have hinvAt : StackInvAt A base i v st :=
    ⟨hinv.1, hinv.2.1, hinv.2.2.1, fun k hk => Or.inl (hinv.2.2.2 k hk)⟩
  obtain ⟨hlen, hsig, hbits, hdrop, hcost, hinv', hle_v⟩ :=
    popGreater_spec_aux A base i v st sig bits hinvAt
  refine ⟨hlen, hsig, hbits, hdrop, hcost, ?_⟩
  obtain ⟨hpw_gt, hlt_i, hpw_val, hcov⟩ := hinv'
  refine ⟨List.pairwise_cons.mpr ⟨fun x hx => hlt_i x hx, hpw_gt⟩,
    fun x hx => ?_,
    List.pairwise_cons.mpr ⟨fun x hx => hle_v x hx, hpw_val⟩,
    fun k hk => ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hxr
    · omega
    · have := hlt_i x hxr; omega
  · by_cases hki : k < i
    · rcases hcov k hki with ⟨m, hm, hkm, hle⟩ | hvle
      · exact ⟨m, List.mem_cons_of_mem _ hm, hkm, hle⟩
      · exact ⟨i, List.mem_cons_self, by omega, hvle⟩
    · have hk_eq : k = i := by omega
      subst hk_eq
      exact ⟨k, List.mem_cons_self, le_rfl, le_rfl⟩

private theorem decodeBitsCost_append :
    ∀ (n : ℕ) (acc : List Bool),
      (decodeBitsCost n acc).val = (decodeBitsCost n []).val ++ acc := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro acc
    cases n with
    | zero => simp [decodeBitsCost]
    | succ k =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (by omega) (by omega)
      simp only [decodeBitsCost, CostM.val_bind, CostM.val_charge]
      rw [ih _ hlt (((k + 1) % 2 == 1) :: acc), ih _ hlt [((k + 1) % 2 == 1)],
        List.append_assoc, List.singleton_append]

private theorem decodeBitsCost_length_and_cost :
    ∀ (n k : ℕ) (acc : List Bool), n < 2 ^ k →
      (decodeBitsCost n acc).val.length ≤ k + acc.length ∧
      (decodeBitsCost n acc).cost ≤ k + 1 := by
  intro n k
  induction k generalizing n with
  | zero =>
    intro acc hn
    have hn0 : n = 0 := by omega
    subst hn0
    simp [decodeBitsCost]
  | succ k ih =>
    intro acc hn
    cases n with
    | zero => simp [decodeBitsCost]
    | succ m =>
      have hdiv : (m + 1) / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hn; omega
      obtain ⟨hl, hc⟩ := ih ((m + 1) / 2) (((m + 1) % 2 == 1) :: acc) hdiv
      simp only [decodeBitsCost, CostM.val_bind, CostM.val_charge, CostM.cost_bind,
        CostM.cost_charge, List.length_cons] at hl hc ⊢
      omega

private theorem decodeBitsCost_mul_two {n : ℕ} (hn : 0 < n) (acc : List Bool) :
    (decodeBitsCost (n * 2) acc).val = (decodeBitsCost n (false :: acc)).val := by
  have hpos : ∃ k, n * 2 = k + 1 := ⟨n * 2 - 1, by omega⟩
  obtain ⟨k, hk⟩ := hpos
  rw [hk]
  simp only [decodeBitsCost, CostM.val_bind, CostM.val_charge]
  rw [← hk]
  have h1 : (n * 2) / 2 = n := by omega
  have h2 : ((n * 2) % 2 == 1) = false := by
    have : (n * 2) % 2 = 0 := by omega
    simp [this]
  rw [h1, h2]

private theorem decodeBitsCost_mul_two_pow {n : ℕ} (hn : 0 < n) :
    ∀ (p : ℕ) (acc : List Bool),
      (decodeBitsCost (n * 2 ^ p) acc).val =
        (decodeBitsCost n (List.replicate p false ++ acc)).val := by
  intro p
  induction p with
  | zero => intro acc; simp
  | succ p ih =>
    intro acc
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    have hpos : 0 < n * 2 ^ p := Nat.mul_pos hn (Nat.pow_pos (by omega))
    rw [decodeBitsCost_mul_two hpos acc, ih (false :: acc)]
    have hrep : List.replicate (p + 1) false = List.replicate p false ++ [false] :=
      List.replicate_succ'
    rw [hrep, List.append_assoc, List.singleton_append]

private theorem decodeBitsCost_mul_two_add_one (n : ℕ) (acc : List Bool) :
    (decodeBitsCost (n * 2 + 1) acc).val = (decodeBitsCost n (true :: acc)).val := by
  simp only [decodeBitsCost, CostM.val_bind, CostM.val_charge]
  have h1 : (n * 2 + 1) / 2 = n := by omega
  have h2 : ((n * 2 + 1) % 2 == 1) = true := by
    have : (n * 2 + 1) % 2 = 1 := by omega
    simp [this]
  rw [h1, h2]

private theorem replayState_append (bs₁ bs₂ : List Bool) (s : ℕ × List ℕ × Array (List ℕ)) :
    replayState (bs₁ ++ bs₂) s = replayState bs₂ (replayState bs₁ s) := by
  induction bs₁ generalizing s with
  | nil => rfl
  | cons b bs ih =>
    rcases s with ⟨i, st, acc⟩
    cases b <;> exact ih _

private theorem replayState_replicate_false :
    ∀ (p i : ℕ) (st : List ℕ) (acc : Array (List ℕ)),
      replayState (List.replicate p false) (i, st, acc) = (i, st.drop p, acc) := by
  intro p
  induction p with
  | zero => intro i st acc; simp [replayState]
  | succ p ih =>
    intro i st acc
    simp only [List.replicate_succ, replayState]
    rw [ih i st.tail acc, List.drop_tail]

private theorem replayBitsCost_spec :
    ∀ (bs : List Bool) (i : ℕ) (st : List ℕ) (acc : Array (List ℕ)),
      (replayBitsCost bs i st acc).val = (replayState bs (i, st, acc)).2.2 ∧
      (replayBitsCost bs i st acc).cost ≤ 2 * bs.length + 1 := by
  intro bs
  induction bs with
  | nil => intro i st acc; simp [replayBitsCost, replayState]
  | cons b bs ih =>
    intro i st acc
    cases b
    · obtain ⟨hv, hc⟩ := ih i st.tail acc
      simp only [replayBitsCost, replayState, CostM.val_bind, CostM.val_charge,
        CostM.cost_bind, CostM.cost_charge, List.length_cons]
      exact ⟨hv, by omega⟩
    · obtain ⟨hv, hc⟩ := ih (i + 1) (i :: st) (acc.push (i :: st))
      simp only [replayBitsCost, replayState, CostM.val_bind, CostM.val_charge,
        CostM.cost_bind, CostM.cost_charge, List.length_cons]
      exact ⟨hv, by omega⟩

private theorem blockSigLoop_spec (A : Array ℕ) (base len : ℕ) :
    ∀ (i : ℕ) (st : List ℕ) (sig bits : ℕ) (acc : Array (List ℕ)),
      i ≤ len →
      (i = 0 → sig = 0 ∧ st = []) →
      (0 < i → 0 < sig) →
      sig < 2 ^ bits →
      bits + st.length = 2 * i →
      StackInv A base i st →
      replayState (decodeBitsCost sig []).val (0, [], #[]) = (i, st, acc) →
      acc.size = i →
      (∀ j < i, StackInv A base (j + 1) (acc.getD j []) ∧ (acc.getD j []).head? = some j) →
      let res := blockSigLoop A base len i st sig bits
      res.val < 4 ^ len ∧
      res.cost ≤ 2 * st.length + 6 * (len - i) + 1 ∧
      let stArr := (replayState (decodeBitsCost res.val []).val (0, [], #[])).2.2
      stArr.size = len ∧
      ∀ j < len, StackInv A base (j + 1) (stArr.getD j []) ∧
        (stArr.getD j []).head? = some j := by
  intro i
  induction hrem : len - i generalizing i with
  | zero =>
    intro st sig bits acc hi _ _ hlt hbits _ hrep hsz hacc
    have hieq : i = len := by omega
    subst hieq
    rw [blockSigLoop]
    simp only [lt_irrefl, ↓reduceIte, CostM.val_charge, CostM.cost_charge, hrep]
    have h4 : 2 ^ bits ≤ 4 ^ i := by
      have h2 : 4 ^ i = 2 ^ (2 * i) := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← Nat.pow_mul]
      rw [h2]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    exact ⟨Nat.lt_of_lt_of_le hlt h4, by omega, hsz, hacc⟩
  | succ r ih =>
    intro st sig bits acc hi h0 hpos hlt hbits hinv hrep hsz hacc
    have hilt : i < len := by omega
    rw [blockSigLoop]
    simp only [hilt, ↓reduceIte, CostM.val_bind, CostM.val_charge,
      CostM.cost_bind, CostM.cost_charge]
    obtain ⟨hlen, hsig', hbits', hdrop, hpop_cost, hinv_next⟩ :=
      popGreater_spec A base i st sig bits hinv
    set popRes := popGreater A base (A.getD (base + i) 0) st sig bits
    set st' := popRes.val.1
    set sig' := popRes.val.2.1
    set bits' := popRes.val.2.2
    set pops := st.length - st'.length
    change st'.length ≤ st.length at hlen
    change sig' = sig * 2 ^ pops at hsig'
    change bits' = bits + pops at hbits'
    change st' = st.drop pops at hdrop
    change popRes.cost ≤ 2 * pops + 2 at hpop_cost
    change StackInv A base (i + 1) (i :: st') at hinv_next
    have hsig_next_pos : 0 < sig' * 2 + 1 := by omega
    have hsig_next_lt : sig' * 2 + 1 < 2 ^ (bits' + 1) := by
      have h1 : sig' < 2 ^ bits' := by
        rw [hsig', hbits', Nat.pow_add]
        exact Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by omega))
      rw [Nat.pow_succ]
      omega
    have hbits_next : bits' + 1 + (i :: st').length = 2 * (i + 1) := by
      simp only [List.length_cons]; omega
    have hrep_next :
        replayState (decodeBitsCost (sig' * 2 + 1) []).val (0, [], #[]) =
          (i + 1, i :: st', acc.push (i :: st')) := by
      by_cases hi0 : i = 0
      · subst hi0
        obtain ⟨hsig0, hst0⟩ := h0 rfl
        have hsig'0 : sig' = 0 := by simp [hsig', hsig0]
        have hst'0 : st' = [] := by rw [hdrop, hst0, List.drop_nil]
        have hacc0 : acc = #[] := Array.eq_empty_of_size_eq_zero hsz
        rw [hsig'0, hst'0, hacc0]
        simp [decodeBitsCost, replayState]
      · have hsigpos : 0 < sig := hpos (by omega)
        have hdec : (decodeBitsCost (sig' * 2 + 1) []).val =
            (decodeBitsCost sig []).val ++ (List.replicate pops false ++ [true]) := by
          rw [decodeBitsCost_mul_two_add_one, hsig', decodeBitsCost_mul_two_pow hsigpos pops [true],
            decodeBitsCost_append]
        rw [hdec, replayState_append, hrep, replayState_append, replayState_replicate_false,
          ← hdrop]
        rfl
    have hacc_next : ∀ j < i + 1,
        StackInv A base (j + 1) ((acc.push (i :: st')).getD j []) ∧
        ((acc.push (i :: st')).getD j []).head? = some j := by
      intro j hj
      by_cases hji : j < i
      · rw [array_getD_push_lt acc (i :: st') [] (by omega)]
        exact hacc j hji
      · have hjeq : j = i := by omega
        subst hjeq
        rw [array_getD_push_eq acc (j :: st') [] hsz.symm]
        exact ⟨hinv_next, rfl⟩
    obtain ⟨hres_lt, hres_cost, hres_sz, hres_acc⟩ :=
      ih (i + 1) (by omega) (i :: st') (sig' * 2 + 1) (bits' + 1) (acc.push (i :: st'))
        (by omega) (fun h => by omega) (fun _ => hsig_next_pos) hsig_next_lt hbits_next
        hinv_next hrep_next (by rw [Array.size_push, hsz]) hacc_next
    refine ⟨hres_lt, ?_, hres_sz, hres_acc⟩
    have hst_len : (i :: st').length = st'.length + 1 := rfl
    change popRes.cost +
      ((blockSigLoop A base len (i + 1) (i :: st') (sig' * 2 + 1) (bits' + 1)).cost + 2) ≤
      2 * st.length + 6 * (r + 1) + 1
    omega

private theorem pairwise_val_le_of_gt {l : List ℕ} {f : ℕ → ℕ}
    (hgt : l.Pairwise (· > ·)) (hval : l.Pairwise fun y x => f x ≤ f y)
    {m x : ℕ} (hm : m ∈ l) (hx : x ∈ l) (hmx : m ≤ x) : f m ≤ f x := by
  induction l with
  | nil => simp at hm
  | cons a rest ih =>
    rw [List.pairwise_cons] at hgt hval
    rcases List.mem_cons.mp hm with rfl | hmr <;> rcases List.mem_cons.mp hx with hxa | hxr
    · subst hxa; exact le_rfl
    · have := hgt.1 x hxr; omega
    · subst hxa; exact hval.1 m hmr
    · exact ih hgt.2 hval.2 hmr hxr

private theorem stackArgminCost_spec (i : ℕ) :
    ∀ (st : List ℕ), st.Pairwise (· > ·) → (∃ x ∈ st, i ≤ x) →
      let res := stackArgminCost i st
      res.val ∈ st ∧ i ≤ res.val ∧ (∀ x ∈ st, i ≤ x → res.val ≤ x) ∧
      res.cost ≤ st.length + 2 := by
  intro st
  induction st with
  | nil =>
    intro _ ⟨x, hx, _⟩; simp at hx
  | cons x xs ih =>
    intro hgt hex
    have hix : i ≤ x := by
      obtain ⟨z, hz, hiz⟩ := hex
      rcases List.mem_cons.mp hz with rfl | hzs
      · exact hiz
      · have := (List.pairwise_cons.mp hgt).1 z hzs; omega
    cases xs with
    | nil =>
      rw [stackArgminCost]
      split_ifs
      simp only [CostM.val_charge, CostM.cost_charge, List.mem_singleton, List.length_singleton]
      exact ⟨trivial, hix, fun z hz _ => by rw [hz], by omega⟩
    | cons y rest =>
      rw [stackArgminCost]
      split_ifs with hiy
      · obtain ⟨hm, him, hmin, hcost⟩ := ih hgt.tail ⟨y, List.mem_cons_self, hiy⟩
        simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge,
          List.length_cons] at hcost ⊢
        refine ⟨List.mem_cons_of_mem _ hm, him, fun z hz hiz => ?_, by omega⟩
        rcases List.mem_cons.mp hz with rfl | hzr
        · have := (List.pairwise_cons.mp hgt).1 _ hm; omega
        · exact hmin z hzr hiz
      · simp only [CostM.val_charge, CostM.cost_charge, List.length_cons]
        refine ⟨List.mem_cons_self, hix, fun z hz hiz => ?_, by omega⟩
        rcases List.mem_cons.mp hz with rfl | hzr
        · exact le_rfl
        · rcases List.mem_cons.mp hzr with rfl | hzrest
          · omega
          · have := (List.pairwise_cons.mp hgt.tail).1 z hzrest; omega

private theorem stackArgminCost_cost_le (i : ℕ) :
    ∀ (st : List ℕ), (stackArgminCost i st).cost ≤ st.length + 2 := by
  intro st
  induction st with
  | nil => simp [stackArgminCost]
  | cons x xs ih =>
    cases xs with
    | nil =>
      rw [stackArgminCost]
      split_ifs <;> simp
    | cons y rest =>
      rw [stackArgminCost]
      simp only [List.length_cons] at ih
      split_ifs <;> simp only [CostM.cost_bind, CostM.cost_charge, List.length_cons] <;> omega

private theorem stackArgminCost_argmin (A : Array ℕ) (base i j : ℕ) (st : List ℕ)
    (hij : i ≤ j) (hinv : StackInv A base (j + 1) st) (hhead : st.head? = some j) :
    let m := (stackArgminCost i st).val
    i ≤ m ∧ m ≤ j ∧ ∀ k, i ≤ k → k ≤ j → A.getD (base + m) 0 ≤ A.getD (base + k) 0 := by
  have hj_mem : j ∈ st := by
    cases st with
    | nil => simp at hhead
    | cons a _ =>
      cases hhead
      exact List.mem_cons_self
  obtain ⟨hm_mem, him, hmin, _⟩ := stackArgminCost_spec i st hinv.1 ⟨j, hj_mem, hij⟩
  have hmj : (stackArgminCost i st).val ≤ j := by
    have := hinv.2.1 _ hm_mem; omega
  refine ⟨him, hmj, fun k hik hkj => ?_⟩
  obtain ⟨x, hx_mem, hkx, hxk⟩ := hinv.2.2.2 k (by omega)
  have hmx : (stackArgminCost i st).val ≤ x := hmin x hx_mem (by omega)
  have hval := pairwise_val_le_of_gt (f := fun t => A.getD (base + t) 0)
    hinv.1 hinv.2.2.1 hm_mem hx_mem hmx
  exact le_trans hval hxk

private theorem fillSigCells_spec (b M : ℕ) (stArr : Array (List ℕ))
    (hlen : ∀ j, (stArr.getD j []).length ≤ M) :
    ∀ (idx : ℕ) (acc : Array ℕ), idx ≤ b * b → acc.size = idx →
      (∀ t < idx, acc.getD t 0 =
        if t / b ≤ t % b then (stackArgminCost (t / b) (stArr.getD (t % b) [])).val else t / b) →
      let res := fillSigCells b stArr idx acc
      res.val.size = b * b ∧
      res.cost ≤ (M + 4) * (b * b - idx) + 1 ∧
      ∀ t < b * b, res.val.getD t 0 =
        if t / b ≤ t % b then (stackArgminCost (t / b) (stArr.getD (t % b) [])).val else t / b := by
  intro idx
  induction hrem : b * b - idx generalizing idx with
  | zero =>
    intro acc hidx hsz hprev
    have heq : idx = b * b := by omega
    subst heq
    rw [fillSigCells]
    simp only [lt_irrefl, ↓reduceIte, CostM.val_charge, CostM.cost_charge]
    exact ⟨hsz, by omega, hprev⟩
  | succ r ih =>
    intro acc hidx hsz hprev
    have hilt : idx < b * b := by omega
    rw [fillSigCells]
    simp only [hilt, ↓reduceIte]
    set i := idx / b
    set j := idx % b
    have hmul : (M + 4) * (r + 1) = (M + 4) + (M + 4) * r := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    by_cases hij : i ≤ j
    · simp only [hij, ↓reduceIte, CostM.val_bind, CostM.val_charge,
        CostM.cost_bind, CostM.cost_charge]
      set m := (stackArgminCost i (stArr.getD j [])).val
      have hprev' : ∀ t < idx + 1, (acc.push m).getD t 0 =
          if t / b ≤ t % b then (stackArgminCost (t / b) (stArr.getD (t % b) [])).val
          else t / b := by
        intro t ht
        by_cases hti : t < idx
        · rw [array_getD_push_lt acc m 0 (by omega)]; exact hprev t hti
        · have hteq : t = idx := by omega
          rw [array_getD_push_eq acc m 0 (by omega), hteq]
          change m = if i ≤ j then m else i
          simp only [hij, ↓reduceIte]
      obtain ⟨hsz', hcost', hval'⟩ :=
        ih (idx + 1) (by omega) (acc.push m) (by omega) (by rw [Array.size_push, hsz]) hprev'
      have hsc := stackArgminCost_cost_le i (stArr.getD j [])
      have hstlen := hlen j
      refine ⟨hsz', ?_, hval'⟩
      omega
    · simp only [hij, ↓reduceIte, CostM.val_bind, CostM.val_charge,
        CostM.cost_bind, CostM.cost_charge]
      have hprev' : ∀ t < idx + 1, (acc.push i).getD t 0 =
          if t / b ≤ t % b then (stackArgminCost (t / b) (stArr.getD (t % b) [])).val
          else t / b := by
        intro t ht
        by_cases hti : t < idx
        · rw [array_getD_push_lt acc i 0 (by omega)]; exact hprev t hti
        · have hteq : t = idx := by omega
          rw [array_getD_push_eq acc i 0 (by omega), hteq]
          change i = if i ≤ j then (stackArgminCost i (stArr.getD j [])).val else i
          simp only [hij, ↓reduceIte]
      obtain ⟨hsz', hcost', hval'⟩ :=
        ih (idx + 1) (by omega) (acc.push i) (by omega) (by rw [Array.size_push, hsz]) hprev'
      refine ⟨hsz', ?_, hval'⟩
      omega

private theorem replayState_len_bound (M : ℕ) :
    ∀ (bs : List Bool) (i : ℕ) (st : List ℕ) (acc : Array (List ℕ)),
      st.length ≤ i → i + bs.length ≤ M →
      (∀ j, (acc.getD j []).length ≤ M) →
      ∀ j, ((replayState bs (i, st, acc)).2.2.getD j []).length ≤ M := by
  intro bs
  induction bs with
  | nil => intro i st acc _ _ hacc j; exact hacc j
  | cons b bs ih =>
    intro i st acc hst hM hacc j
    simp only [List.length_cons] at hM
    cases b
    · have h1 : st.tail.length ≤ i := by cases st <;> simp at hst ⊢; omega
      exact ih i st.tail acc h1 (by omega) hacc j
    · have h1 : (i :: st).length ≤ i + 1 := by simp; omega
      have hacc' : ∀ k, ((acc.push (i :: st)).getD k []).length ≤ M := by
        intro k
        by_cases hk : k < acc.size
        · rw [array_getD_push_lt acc (i :: st) [] hk]
          exact hacc k
        · by_cases hkeq : k = acc.size
          · rw [array_getD_push_eq acc (i :: st) [] hkeq]
            simp; omega
          · have hget : (acc.push (i :: st)).getD k [] = [] := by
              rw [Array.getD_eq_getD_getElem?,
                Array.getElem?_eq_none (by rw [Array.size_push]; omega), Option.getD_none]
            rw [hget]; simp
      exact ih (i + 1) (i :: st) (acc.push (i :: st)) h1 (by omega) hacc' j

private theorem buildSigTable_spec (b sig : ℕ) (hsig : sig < 4 ^ b) :
    let res := buildSigTable b sig
    let stArr := (replayState (decodeBitsCost sig []).val (0, [], #[])).2.2
    res.val.size = b * b ∧
    res.cost ≤ 2 * (b * b * b) + 6 * (b * b) + 8 * b + 10 ∧
    ∀ i j, i ≤ j → j < b →
      res.val.getD (i * b + j) 0 = (stackArgminCost i (stArr.getD j [])).val := by
  unfold buildSigTable
  have hlt2 : sig < 2 ^ (2 * b) := by
    have : 4 ^ b = 2 ^ (2 * b) := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← Nat.pow_mul]
    omega
  obtain ⟨hbs_len, hdec_cost⟩ := decodeBitsCost_length_and_cost sig (2 * b) [] hlt2
  simp only [List.length_nil, Nat.add_zero] at hbs_len
  set bs := (decodeBitsCost sig []).val
  obtain ⟨hrep_val, hrep_cost⟩ := replayBitsCost_spec bs 0 [] #[]
  set stArr := (replayState bs (0, [], #[])).2.2
  have hst_len : ∀ j, (stArr.getD j []).length ≤ 2 * b := by
    intro j
    have h0 : ∀ k, ((#[] : Array (List ℕ)).getD k []).length ≤ 2 * b := by
      intro k; simp [Array.getD_eq_getD_getElem?]
    exact replayState_len_bound (2 * b) bs 0 [] #[] (by simp) (by omega) h0 j
  obtain ⟨hsz, hfc, hfv⟩ :=
    fillSigCells_spec b (2 * b) stArr hst_len 0 #[] (Nat.zero_le _) rfl (fun _ h => by omega)
  simp only [CostM.val_bind, CostM.cost_bind]
  rw [show (replayBitsCost (decodeBitsCost sig []).val 0 [] #[]).val = stArr from hrep_val]
  refine ⟨hsz, ?_, ?_⟩
  · have hmul : (2 * b + 4) * (b * b) = 2 * (b * b * b) + 4 * (b * b) := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
    have hsub0 : b * b - 0 = b * b := Nat.sub_zero _
    rw [hsub0, hmul] at hfc
    change (decodeBitsCost sig []).cost + ((replayBitsCost bs 0 [] #[]).cost +
      (fillSigCells b stArr 0 #[]).cost) ≤ _
    omega
  · intro i j hij hjb
    have hbpos : 0 < b := by omega
    have hit : i * b + j < b * b := by
      have : (i + 1) * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    have hdiv : (i * b + j) / b = i := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hbpos, Nat.div_eq_of_lt hjb, Nat.zero_add]
    have hmod : (i * b + j) % b = j := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjb]
    have h1 := hfv (i * b + j) hit
    rw [hdiv, hmod] at h1
    simpa only [hij, ↓reduceIte] using h1

/-! ## Building Micro-Tables & Block Summaries -/

/-- Build the array of all `4 ^ b` micro-block argmin tables. -/
def buildAllMicroLoop (b lim sig : ℕ) (acc : Array (Array ℕ)) :
    CostM (Array (Array ℕ)) :=
  if sig < lim then
    (buildSigTable b sig).bind fun tbl =>
      (buildAllMicroLoop b lim (sig + 1) (acc.push tbl)).bind fun out => CostM.charge 2 out
  else
    CostM.charge 1 acc
termination_by lim - sig

theorem buildAllMicroLoop_spec (b : ℕ) :
    ∀ (sig : ℕ) (acc : Array (Array ℕ)), sig ≤ 4 ^ b → acc.size = sig →
      (∀ s < sig, (acc.getD s #[]).size = b * b ∧
        ∀ i j, i ≤ j → j < b →
          (acc.getD s #[]).getD (i * b + j) 0 =
            (stackArgminCost i
              ((replayState (decodeBitsCost s []).val (0, [], #[])).2.2.getD j [])).val) →
      let res := buildAllMicroLoop b (4 ^ b) sig acc
      res.val.size = 4 ^ b ∧
      res.cost ≤ (2 * (b * b * b) + 6 * (b * b) + 8 * b + 12) * (4 ^ b - sig) + 1 ∧
      ∀ s < 4 ^ b, (res.val.getD s #[]).size = b * b ∧
        ∀ i j, i ≤ j → j < b →
          (res.val.getD s #[]).getD (i * b + j) 0 =
            (stackArgminCost i
              ((replayState (decodeBitsCost s []).val (0, [], #[])).2.2.getD j [])).val := by
  intro sig
  induction hrem : 4 ^ b - sig generalizing sig with
  | zero =>
    intro acc hsig hsz hprev
    have heq : sig = 4 ^ b := by omega
    subst heq
    rw [buildAllMicroLoop]
    simp only [lt_irrefl, ↓reduceIte, CostM.val_charge, CostM.cost_charge]
    exact ⟨hsz, by omega, hprev⟩
  | succ rem ih =>
    intro acc hsig hsz hprev
    have hslt : sig < 4 ^ b := by omega
    rw [buildAllMicroLoop]
    simp only [hslt, ↓reduceIte, CostM.val_bind, CostM.val_charge,
      CostM.cost_bind, CostM.cost_charge]
    set tblRes := buildSigTable b sig
    obtain ⟨htbl_sz, htbl_cost, htbl_val⟩ := buildSigTable_spec b sig hslt
    have hprev' : ∀ s < sig + 1, ((acc.push tblRes.val).getD s #[]).size = b * b ∧
        ∀ i j, i ≤ j → j < b →
          ((acc.push tblRes.val).getD s #[]).getD (i * b + j) 0 =
            (stackArgminCost i
              ((replayState (decodeBitsCost s []).val (0, [], #[])).2.2.getD j [])).val := by
      intro s hs
      by_cases hss : s < sig
      · rw [array_getD_push_lt acc tblRes.val #[] (by omega)]; exact hprev s hss
      · have hseq : s = sig := by omega
        subst hseq
        rw [array_getD_push_eq acc tblRes.val #[] hsz.symm]; exact ⟨htbl_sz, htbl_val⟩
    obtain ⟨hsz', hcost', hval'⟩ :=
      ih (sig + 1) (by omega) (acc.push tblRes.val) (by omega) (by rw [Array.size_push, hsz]) hprev'
    have hmul : (2 * (b * b * b) + 6 * (b * b) + 8 * b + 12) * (rem + 1) =
        (2 * (b * b * b) + 6 * (b * b) + 8 * b + 12) +
        (2 * (b * b * b) + 6 * (b * b) + 8 * b + 12) * rem := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    refine ⟨hsz', ?_, hval'⟩
    change (buildSigTable b sig).cost + ((buildAllMicroLoop b (4 ^ b) (sig + 1)
      (acc.push tblRes.val)).cost + 2) ≤
      (2 * (b * b * b) + 6 * (b * b) + 8 * b + 12) * (rem + 1) + 1
    omega

/-- Compute block signatures and block argmins for blocks `bi .. nb - 1`. -/
def buildBlocksLoop (A : Array ℕ) (b nb bi : ℕ) (microTbl : Array (Array ℕ))
    (sigs argmins : Array ℕ) : CostM (Array ℕ × Array ℕ) :=
  if bi < nb then
    let base := bi * b
    let len := min b (A.size - base)
    (blockSigLoop A base len 0 [] 0 0).bind fun sig =>
      let off := (microTbl.getD sig #[]).getD (len - 1) 0
      (buildBlocksLoop A b nb (bi + 1) microTbl (sigs.push sig) (argmins.push (base + off))).bind
        fun out => CostM.charge 4 out
  else
    CostM.charge 1 (sigs, argmins)
termination_by nb - bi

/-- Invariant for one block `bi < nb`. -/
@[expose] def BlockInv (A : Array ℕ) (b : ℕ) (microTbl : Array (Array ℕ))
    (sig argmin bi : ℕ) : Prop :=
  let base := bi * b
  let len := min b (A.size - base)
  sig < 4 ^ b ∧
  (∀ i j, i ≤ j → j < len →
    let off := (microTbl.getD sig #[]).getD (i * b + j) 0
    i ≤ off ∧ off ≤ j ∧
    ∀ k, i ≤ k → k ≤ j → A.getD (base + off) 0 ≤ A.getD (base + k) 0) ∧
  (0 < len →
    base ≤ argmin ∧ argmin < base + len ∧
    ∀ t, base ≤ t → t < base + len → A.getD argmin 0 ≤ A.getD t 0)

theorem buildBlocksLoop_spec (A : Array ℕ) (b nb : ℕ) (microTbl : Array (Array ℕ))
    (hmicro : ∀ s < 4 ^ b, ∀ i j, i ≤ j → j < b →
      (microTbl.getD s #[]).getD (i * b + j) 0 =
        (stackArgminCost i
          ((replayState (decodeBitsCost s []).val (0, [], #[])).2.2.getD j [])).val) :
    ∀ (bi : ℕ) (sigs argmins : Array ℕ), bi ≤ nb → sigs.size = bi → argmins.size = bi →
      (∀ j < bi, BlockInv A b microTbl (sigs.getD j 0) (argmins.getD j 0) j) →
      let res := buildBlocksLoop A b nb bi microTbl sigs argmins
      res.val.1.size = nb ∧ res.val.2.size = nb ∧
      res.cost ≤ (6 * b + 5) * (nb - bi) + 1 ∧
      ∀ j < nb, BlockInv A b microTbl (res.val.1.getD j 0) (res.val.2.getD j 0) j := by
  intro bi
  induction hrem : nb - bi generalizing bi with
  | zero =>
    intro sigs argmins hbi hs1 hs2 hprev
    have heq : bi = nb := by omega
    subst heq
    rw [buildBlocksLoop]
    simp only [lt_irrefl, ↓reduceIte, CostM.val_charge, CostM.cost_charge]
    exact ⟨hs1, hs2, by omega, hprev⟩
  | succ rem ih =>
    intro sigs argmins hbi hs1 hs2 hprev
    have hlt : bi < nb := by omega
    rw [buildBlocksLoop]
    simp only [hlt, ↓reduceIte, CostM.val_bind, CostM.val_charge,
      CostM.cost_bind, CostM.cost_charge]
    set base := bi * b
    set len := min b (A.size - base)
    set sigRes := blockSigLoop A base len 0 [] 0 0
    set sig := sigRes.val
    set off := (microTbl.getD sig #[]).getD (len - 1) 0
    have hinv0 : StackInv A base 0 [] :=
      ⟨by simp, fun _ h => by simp at h, by simp, fun _ h => by omega⟩
    obtain ⟨hsig_lt_len, hsig_cost, _, hstArr_inv⟩ :=
      blockSigLoop_spec A base len 0 [] 0 0 #[] (Nat.zero_le _) (fun _ => ⟨rfl, rfl⟩)
        (fun h => by omega) (by simp) (by simp) hinv0 (by simp [decodeBitsCost, replayState])
        rfl (fun _ h => by omega)
    have hsig_lt : sig < 4 ^ b :=
      Nat.lt_of_lt_of_le hsig_lt_len (Nat.pow_le_pow_right (by omega) (Nat.min_le_left _ _))
    have hlen_le_b : len ≤ b := Nat.min_le_left _ _
    have hbi_inv : BlockInv A b microTbl sig (base + off) bi := by
      have hmicro_ok : ∀ i j, i ≤ j → j < len →
          let o := (microTbl.getD sig #[]).getD (i * b + j) 0
          i ≤ o ∧ o ≤ j ∧
          ∀ k, i ≤ k → k ≤ j → A.getD (base + o) 0 ≤ A.getD (base + k) 0 := by
        intro i j hij hjlen
        dsimp only
        rw [hmicro sig hsig_lt i j hij (by omega)]
        obtain ⟨hst_inv, hst_head⟩ := hstArr_inv j hjlen
        exact stackArgminCost_argmin A base i j _ hij hst_inv hst_head
      refine ⟨hsig_lt, hmicro_ok, fun hlen_pos => ?_⟩
      obtain ⟨_, hoff_le, hoff_min⟩ := hmicro_ok 0 (len - 1) (Nat.zero_le _) (by omega)
      simp only [Nat.zero_mul, Nat.zero_add] at hoff_le hoff_min
      refine ⟨by omega, by omega, fun t ht1 ht2 => ?_⟩
      have h1 := hoff_min (t - base) (Nat.zero_le _) (by omega)
      have hadd : base + (t - base) = t := by omega
      rwa [hadd] at h1
    have hprev' : ∀ j < bi + 1,
        BlockInv A b microTbl ((sigs.push sig).getD j 0)
          ((argmins.push (base + off)).getD j 0) j := by
      intro j hj
      by_cases hjb : j < bi
      · rw [array_getD_push_lt sigs sig 0 (by omega),
          array_getD_push_lt argmins (base + off) 0 (by omega)]
        exact hprev j hjb
      · have hjeq : j = bi := by omega
        subst hjeq
        rw [array_getD_push_eq sigs sig 0 hs1.symm,
          array_getD_push_eq argmins (base + off) 0 hs2.symm]
        exact hbi_inv
    obtain ⟨hsz1', hsz2', hcost', hval'⟩ :=
      ih (bi + 1) (by omega) (sigs.push sig) (argmins.push (base + off)) (by omega)
        (by rw [Array.size_push, hs1]) (by rw [Array.size_push, hs2]) hprev'
    have hmul : (6 * b + 5) * (rem + 1) = (6 * b + 5) + (6 * b + 5) * rem := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    refine ⟨hsz1', hsz2', ?_, hval'⟩
    change (blockSigLoop A base len 0 [] 0 0).cost +
      ((buildBlocksLoop A b nb (bi + 1) microTbl (sigs.push sig)
      (argmins.push (base + off))).cost + 4) ≤ (6 * b + 5) * (rem + 1) + 1
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, Nat.sub_zero] at hsig_cost
    omega

end Papers.arxiv_2508_05124
