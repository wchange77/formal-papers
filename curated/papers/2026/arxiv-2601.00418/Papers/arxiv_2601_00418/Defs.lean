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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod

/-!
# CPPDD Protocol Definitions

Core algebraic and protocol definitions for the Consensus-Based Privacy-Preserving Data
Distribution (CPPDD) framework of Panth and Malla (`arXiv:2601.00418`, Sections 3–5,
Algorithms 1–2).

## Main definitions

- `Papers.arxiv_2601_00418.OpCode`: the four field operation codes `{+, -, ×, ÷}`
- `Papers.arxiv_2601_00418.applyOp`, `applyInvOp`, `applyOpVec`, `applyInvOpVec`:
  forward decryption and complementary encryption operations over `ZMod p` and `Fin D → ZMod p`
- `Papers.arxiv_2601_00418.OpInvertible`, `VecOpInvertible`, `ConsensusKeysInvertible`:
  invertibility predicates ensuring multiplicative/divisive consensus keys are nonzero in `ZMod p`
- `Papers.arxiv_2601_00418.ObfKey`, `obfuscate`, `deobfuscate`:
  per-client affine obfuscation `O_i = λ_i · D_i + r_i` and recovery `(O_i - r_i) · λ_i⁻¹`
- `Papers.arxiv_2601_00418.encryptState`, `consensusLockedVec`, `coordStepChecksums`:
  Algorithm 1 (`alg:encrypt`) sequential inverse-layer encryption and step checksums `σ_S`
- `Papers.arxiv_2601_00418.decryptState`, `clientStepChecksum`, `dataChecksum`:
  Algorithm 2 (`alg:client`) forward decryption, step verification `σ'_S`, and final ratios `σ_D`
- `Papers.arxiv_2601_00418.validateWithRetries`, `ClientAction`, `ExecOutcome`, `runProtocol`:
  sequential protocol execution semantics with retry bound `τ` and atomic abort
- `Papers.arxiv_2601_00418.OverflowCondition`:
  the prime-modulus overflow bound `p > max_i |D_i| + N · max_i |r_i|` from Section 5
-/

public section

namespace Papers.arxiv_2601_00418

/-! ### Protocol Phases and Data Organization (Sections 3.3–3.4, 4.1.1) -/

/-- The eight sequential phases of the CPPDD protocol octuple (`eq:phases`, `main.tex:168-174`). -/
inductive Phase where
  | organize
  | keyGen
  | obfuscate
  | encrypt
  | listForm
  | decrypt
  | validate
  | deobfuscate
  deriving DecidableEq, Repr

/-- An entry of the Client Contribution Index (CCI) matrix pairing a client UUID with a
payload in `𝔽_p^D` (`main.tex:154, 214-215`). -/
@[ext]
structure CciEntry (UUID : Type*) (p D : ℕ) where
  /-- Unique client identifier. -/
  uuid : UUID
  /-- Client private payload vector in `𝔽_p^D`. -/
  payload : Fin D → ZMod p

/-- Phase 1 (`Organize`, `main.tex:214-215`): order the CCI entries according to a priority
permutation `perm : Equiv.Perm (Fin N)`, returning the prioritized payload sequence. -/
def organizePayloads {UUID : Type*} {N p D : ℕ}
    (cci : Fin N → CciEntry UUID p D) (perm : Equiv.Perm (Fin N)) :
    Fin N → Fin D → ZMod p :=
  fun i => (cci (perm i)).payload

/-- Phase 1 (`Organize`, `main.tex:156, 215`): the induced priority-to-UUID mapping `I`. -/
def organizeUuidMap {UUID : Type*} {N p D : ℕ}
    (cci : Fin N → CciEntry UUID p D) (perm : Equiv.Perm (Fin N)) :
    Fin N → UUID :=
  fun i => (cci (perm i)).uuid

/-- If the raw CCI entries have pairwise distinct UUIDs, then `organizeUuidMap` is injective. -/
theorem organizeUuidMap_injective {UUID : Type*} {N p D : ℕ}
    (cci : Fin N → CciEntry UUID p D) (perm : Equiv.Perm (Fin N))
    (hinj : Function.Injective (fun i => (cci i).uuid)) :
    Function.Injective (organizeUuidMap cci perm) :=
  hinj.comp perm.injective

/-! ### Field Operations and Invertibility (Sections 3.3, 4.1.2, 4.1.4, 4.2.1) -/

/-- Operation codes `Θ ⊆ {+, -, ×, ÷}` mapped to element-wise operations in `𝔽_p`
(`main.tex:160, 218`). -/
inductive OpCode where
  | add
  | sub
  | mul
  | div
  deriving DecidableEq, Repr

instance : Inhabited OpCode := ⟨.add⟩

instance : Fintype OpCode where
  elems := {.add, .sub, .mul, .div}
  complete x := by cases x <;> simp

/-- Forward (decryption) field operation `x ∘_θ k` in `𝔽_p` (`main.tex:268, 293-295`). -/
def applyOp {p : ℕ} [Fact p.Prime] (θ : OpCode) (x k : ZMod p) : ZMod p :=
  match θ with
  | .add => x + k
  | .sub => x - k
  | .mul => x * k
  | .div => x / k

/-- Complementary (encryption) inverse field operation `x ∘'_θ k` in `𝔽_p`
(`main.tex:230-232, 254`). -/
def applyInvOp {p : ℕ} [Fact p.Prime] (θ : OpCode) (x k : ZMod p) : ZMod p :=
  match θ with
  | .add => x - k
  | .sub => x + k
  | .mul => x / k
  | .div => x * k

@[simp]
theorem applyOp_add {p : ℕ} [Fact p.Prime] (x k : ZMod p) :
    applyOp .add x k = x + k := by rfl

@[simp]
theorem applyOp_sub {p : ℕ} [Fact p.Prime] (x k : ZMod p) :
    applyOp .sub x k = x - k := by rfl

@[simp]
theorem applyOp_mul {p : ℕ} [Fact p.Prime] (x k : ZMod p) :
    applyOp .mul x k = x * k := by rfl

@[simp]
theorem applyOp_div {p : ℕ} [Fact p.Prime] (x k : ZMod p) :
    applyOp .div x k = x / k := by rfl

@[simp]
theorem applyInvOp_add {p : ℕ} [Fact p.Prime] (x k : ZMod p) :
    applyInvOp .add x k = x - k := by rfl

@[simp]
theorem applyInvOp_sub {p : ℕ} [Fact p.Prime] (x k : ZMod p) :
    applyInvOp .sub x k = x + k := by rfl

@[simp]
theorem applyInvOp_mul {p : ℕ} [Fact p.Prime] (x k : ZMod p) :
    applyInvOp .mul x k = x / k := by rfl

@[simp]
theorem applyInvOp_div {p : ℕ} [Fact p.Prime] (x k : ZMod p) :
    applyInvOp .div x k = x * k := by rfl

/-- Exact invertibility condition for a single scalar consensus key `k` under operation `θ`:
multiplicative and divisive layers require `k ≠ 0` in `𝔽_p`. -/
def OpInvertible {p : ℕ} (θ : OpCode) (k : ZMod p) : Prop :=
  (θ = .mul ∨ θ = .div) → k ≠ 0

/-- Characterization of `OpInvertible`. -/
theorem opInvertible_iff {p : ℕ} (θ : OpCode) (k : ZMod p) :
    OpInvertible θ k ↔ (θ = .mul ∨ θ = .div) → k ≠ 0 := by
  rfl

instance {p : ℕ} (θ : OpCode) (k : ZMod p) : Decidable (OpInvertible θ k) :=
  decidable_of_iff ((θ = .mul ∨ θ = .div) → k ≠ 0) (opInvertible_iff θ k).symm

@[simp]
theorem opInvertible_add {p : ℕ} (k : ZMod p) : OpInvertible .add k := by
  intro h; cases h <;> contradiction

@[simp]
theorem opInvertible_sub {p : ℕ} (k : ZMod p) : OpInvertible .sub k := by
  intro h; cases h <;> contradiction

/-- Multiplication invertibility holds iff the consensus key is nonzero. -/
theorem opInvertible_mul_iff {p : ℕ} (k : ZMod p) : OpInvertible .mul k ↔ k ≠ 0 := by
  simp [OpInvertible]

/-- Division invertibility holds iff the consensus key is nonzero. -/
theorem opInvertible_div_iff {p : ℕ} (k : ZMod p) : OpInvertible .div k ↔ k ≠ 0 := by
  simp [OpInvertible]

/-- Forward decryption cancels complementary encryption for any invertible scalar key. -/
theorem applyOp_applyInvOp {p : ℕ} [Fact p.Prime] {θ : OpCode} {k : ZMod p}
    (hk : OpInvertible θ k) (x : ZMod p) :
    applyOp θ (applyInvOp θ x k) k = x := by
  cases θ with
  | add => simp [sub_add_cancel]
  | sub => simp [add_sub_cancel_right]
  | mul =>
    have hne : k ≠ 0 := hk (Or.inl rfl)
    simp [div_mul_cancel₀ _ hne]
  | div =>
    have hne : k ≠ 0 := hk (Or.inr rfl)
    simp [mul_div_cancel_right₀ _ hne]

/-- Complementary encryption cancels forward decryption for any invertible scalar key. -/
theorem applyInvOp_applyOp {p : ℕ} [Fact p.Prime] {θ : OpCode} {k : ZMod p}
    (hk : OpInvertible θ k) (x : ZMod p) :
    applyInvOp θ (applyOp θ x k) k = x := by
  cases θ with
  | add => simp [add_sub_cancel_right]
  | sub => simp [sub_add_cancel]
  | mul =>
    have hne : k ≠ 0 := hk (Or.inl rfl)
    simp [mul_div_cancel_right₀ _ hne]
  | div =>
    have hne : k ≠ 0 := hk (Or.inr rfl)
    simp [div_mul_cancel₀ _ hne]

/-- Element-wise forward (decryption) operation on `𝔽_p^D`. -/
def applyOpVec {p D : ℕ} [Fact p.Prime] (θ : OpCode)
    (v k : Fin D → ZMod p) : Fin D → ZMod p :=
  fun d => applyOp θ (v d) (k d)

/-- Element-wise complementary (encryption) inverse operation on `𝔽_p^D`. -/
def applyInvOpVec {p D : ℕ} [Fact p.Prime] (θ : OpCode)
    (v k : Fin D → ZMod p) : Fin D → ZMod p :=
  fun d => applyInvOp θ (v d) (k d)

/-- Coordinate evaluation of `applyOpVec`. -/
theorem applyOpVec_apply {p D : ℕ} [Fact p.Prime] (θ : OpCode)
    (v k : Fin D → ZMod p) (d : Fin D) :
    applyOpVec θ v k d = applyOp θ (v d) (k d) := by rfl

/-- Coordinate evaluation of `applyInvOpVec`. -/
theorem applyInvOpVec_apply {p D : ℕ} [Fact p.Prime] (θ : OpCode)
    (v k : Fin D → ZMod p) (d : Fin D) :
    applyInvOpVec θ v k d = applyInvOp θ (v d) (k d) := by rfl

/-- Vector-level invertibility predicate for a consensus layer `(θ, k)`. -/
def VecOpInvertible {p D : ℕ} (θ : OpCode) (k : Fin D → ZMod p) : Prop :=
  ∀ d : Fin D, OpInvertible θ (k d)

/-- Characterization of `VecOpInvertible`. -/
theorem vecOpInvertible_iff {p D : ℕ} (θ : OpCode) (k : Fin D → ZMod p) :
    VecOpInvertible θ k ↔ ∀ d : Fin D, OpInvertible θ (k d) := by
  rfl

instance {p D : ℕ} (θ : OpCode) (k : Fin D → ZMod p) :
    Decidable (VecOpInvertible θ k) :=
  decidable_of_iff (∀ d : Fin D, OpInvertible θ (k d)) (vecOpInvertible_iff θ k).symm

/-- Protocol-wide invertibility predicate across all `N` consensus layers. -/
def ConsensusKeysInvertible {N p D : ℕ}
    (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p) : Prop :=
  ∀ i : Fin N, VecOpInvertible (θ i) (kc i)

/-- Characterization of `ConsensusKeysInvertible`. -/
theorem consensusKeysInvertible_iff {N p D : ℕ}
    (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p) :
    ConsensusKeysInvertible θ kc ↔ ∀ i : Fin N, VecOpInvertible (θ i) (kc i) := by
  rfl

/-- Extract layer-`i` vector invertibility from `ConsensusKeysInvertible`. -/
theorem ConsensusKeysInvertible.layer {N p D : ℕ}
    {θ : Fin N → OpCode} {kc : Fin N → Fin D → ZMod p}
    (h : ConsensusKeysInvertible θ kc) (i : Fin N) :
    VecOpInvertible (θ i) (kc i) :=
  (consensusKeysInvertible_iff θ kc).mp h i

instance {N p D : ℕ} (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p) :
    Decidable (ConsensusKeysInvertible θ kc) :=
  decidable_of_iff (∀ i : Fin N, VecOpInvertible (θ i) (kc i))
    (consensusKeysInvertible_iff θ kc).symm

/-- Forward vector decryption cancels complementary encryption when the layer key is invertible. -/
theorem applyOpVec_applyInvOpVec {p D : ℕ} [Fact p.Prime] {θ : OpCode}
    {k : Fin D → ZMod p} (hk : VecOpInvertible θ k) (v : Fin D → ZMod p) :
    applyOpVec θ (applyInvOpVec θ v k) k = v := by
  funext d
  exact applyOp_applyInvOp (hk d) (v d)

/-- Complementary vector encryption cancels forward decryption when the layer key is invertible. -/
theorem applyInvOpVec_applyOpVec {p D : ℕ} [Fact p.Prime] {θ : OpCode}
    {k : Fin D → ZMod p} (hk : VecOpInvertible θ k) (v : Fin D → ZMod p) :
    applyInvOpVec θ (applyOpVec θ v k) k = v := by
  funext d
  exact applyInvOp_applyOp (hk d) (v d)

/-- Forward consensus layer as a bijection on `𝔽_p^D` under `VecOpInvertible`. -/
def applyOpVecEquiv {p D : ℕ} [Fact p.Prime] (θ : OpCode)
    (k : Fin D → ZMod p) (hk : VecOpInvertible θ k) :
    (Fin D → ZMod p) ≃ (Fin D → ZMod p) where
  toFun v := applyOpVec θ v k
  invFun v := applyInvOpVec θ v k
  left_inv := applyInvOpVec_applyOpVec hk
  right_inv := applyOpVec_applyInvOpVec hk

@[simp]
theorem applyOpVecEquiv_apply {p D : ℕ} [Fact p.Prime] (θ : OpCode)
    (k : Fin D → ZMod p) (hk : VecOpInvertible θ k) (v : Fin D → ZMod p) :
    applyOpVecEquiv θ k hk v = applyOpVec θ v k := by rfl

@[simp]
theorem applyOpVecEquiv_symm_apply {p D : ℕ} [Fact p.Prime] (θ : OpCode)
    (k : Fin D → ZMod p) (hk : VecOpInvertible θ k) (v : Fin D → ZMod p) :
    (applyOpVecEquiv θ k hk).symm v = applyInvOpVec θ v k := by rfl

/-- Any invertible consensus decryption layer is injective on `𝔽_p^D`. -/
theorem applyOpVec_injective {p D : ℕ} [Fact p.Prime] {θ : OpCode}
    {k : Fin D → ZMod p} (hk : VecOpInvertible θ k) :
    Function.Injective (fun v => applyOpVec θ v k) :=
  (applyOpVecEquiv θ k hk).injective

/-! ### Per-Client Affine Obfuscation (Sections 3.3, 4.1.2–4.1.3, 4.2.3) -/

/-- Per-client obfuscation key pair `(λ_i, r_i) ∈ 𝔽_p^× × 𝔽_p^D` (`main.tex:158, 218`). -/
@[ext]
structure ObfKey (p D : ℕ) where
  /-- Invertible scalar multiplier `λ_i ∈ 𝔽_p^×`. -/
  lam : (ZMod p)ˣ
  /-- Additive masking vector `r_i ∈ 𝔽_p^D`. -/
  r : Fin D → ZMod p

instance {p D : ℕ} : DecidableEq (ObfKey p D) := fun a b =>
  decidable_of_iff (a.lam = b.lam ∧ a.r = b.r) (ObfKey.ext_iff.symm)

/-- Equivalence between `ObfKey p D` and `(ZMod p)ˣ × (Fin D → ZMod p)`. -/
def obfKeyEquivProd (p D : ℕ) : ObfKey p D ≃ (ZMod p)ˣ × (Fin D → ZMod p) where
  toFun k := (k.lam, k.r)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem obfKeyEquivProd_apply {p D : ℕ} (k : ObfKey p D) :
    obfKeyEquivProd p D k = (k.lam, k.r) := by rfl

@[simp]
theorem obfKeyEquivProd_symm_apply {p D : ℕ} (pair : (ZMod p)ˣ × (Fin D → ZMod p)) :
    (obfKeyEquivProd p D).symm pair = ⟨pair.1, pair.2⟩ := by rfl

instance {p D : ℕ} [NeZero p] : Fintype (ObfKey p D) :=
  Fintype.ofEquiv ((ZMod p)ˣ × (Fin D → ZMod p)) (obfKeyEquivProd p D).symm

instance {p D : ℕ} : Nonempty (ObfKey p D) :=
  ⟨⟨1, 0⟩⟩

/-- Phase 3 (`Obfuscate`, `main.tex:220-225`): compute `O_i = λ_i · D_i + r_i` element-wise. -/
def obfuscate {p D : ℕ} (key : ObfKey p D) (x : Fin D → ZMod p) : Fin D → ZMod p :=
  fun d => (key.lam : ZMod p) * x d + key.r d

/-- Phase 8 (`Deobfuscate`, `main.tex:279-283`): compute `D_i = (O_i - r_i) · λ_i⁻¹`
element-wise. -/
def deobfuscate {p D : ℕ} (key : ObfKey p D) (o : Fin D → ZMod p) : Fin D → ZMod p :=
  fun d => (o d - key.r d) * ((key.lam⁻¹ : (ZMod p)ˣ) : ZMod p)

/-- Coordinate evaluation of `obfuscate`. -/
theorem obfuscate_apply {p D : ℕ} (key : ObfKey p D) (x : Fin D → ZMod p) (d : Fin D) :
    obfuscate key x d = (key.lam : ZMod p) * x d + key.r d := by rfl

/-- Coordinate evaluation of `deobfuscate`. -/
theorem deobfuscate_apply {p D : ℕ} (key : ObfKey p D) (o : Fin D → ZMod p) (d : Fin D) :
    deobfuscate key o d = (o d - key.r d) * ((key.lam⁻¹ : (ZMod p)ˣ) : ZMod p) := by rfl

/-- In `𝔽_p` (`p` prime), multiplication by `key.lam⁻¹` equals field division by `key.lam`. -/
theorem deobfuscate_eq_div {p D : ℕ} [Fact p.Prime] (key : ObfKey p D)
    (o : Fin D → ZMod p) (d : Fin D) :
    deobfuscate key o d = (o d - key.r d) * (key.lam : ZMod p)⁻¹ := by
  rw [deobfuscate_apply, Units.val_inv_eq_inv_val]

/-- Per-client obfuscation vector `L_O = [O_1, ..., O_N]`. -/
def obfuscateAll {N p D : ℕ} (keys : Fin N → ObfKey p D)
    (data : Fin N → Fin D → ZMod p) : Fin N → Fin D → ZMod p :=
  fun i => obfuscate (keys i) (data i)

/-- Entry evaluation of `obfuscateAll`. -/
theorem obfuscateAll_apply {N p D : ℕ} (keys : Fin N → ObfKey p D)
    (data : Fin N → Fin D → ZMod p) (i : Fin N) :
    obfuscateAll keys data i = obfuscate (keys i) (data i) := by rfl

/-- Initial aggregate `L^(0) = ∑_{i=1}^N O_i` in `𝔽_p^D` (`main.tex:228, 247-250`). -/
def initialAggregate {N p D : ℕ} (obf : Fin N → Fin D → ZMod p) : Fin D → ZMod p :=
  fun d => ∑ i : Fin N, obf i d

/-- Coordinate evaluation of `initialAggregate`. -/
theorem initialAggregate_apply {N p D : ℕ} (obf : Fin N → Fin D → ZMod p) (d : Fin D) :
    initialAggregate obf d = ∑ i : Fin N, obf i d := by rfl

/-- `initialAggregate` equals the pointwise vector sum `∑ i, obf i`. -/
theorem initialAggregate_eq_sum {N p D : ℕ} (obf : Fin N → Fin D → ZMod p) :
    initialAggregate obf = ∑ i : Fin N, obf i := by
  funext d
  rw [initialAggregate_apply]
  have h : ∀ s : Finset (Fin N), (∑ i ∈ s, obf i) d = ∑ i ∈ s, obf i d := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha _ => simp [Finset.sum_insert ha]
  exact (h Finset.univ).symm

/-! ### Algorithm 1: Consensus Encryption and Step Checksums (`alg:encrypt`, `main.tex:241-259`) -/

private def encryptFromTop {N p D : ℕ} [Fact p.Prime]
    (L₀ : Fin D → ZMod p) (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p) :
    (k : ℕ) → k ≤ N → Fin D → ZMod p
  | 0, _ => L₀
  | k + 1, hk =>
    let idx : Fin N := ⟨N - (k + 1), Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.succ_pos k) hk)
      (Nat.succ_pos k)⟩
    applyInvOpVec (θ idx) (encryptFromTop L₀ θ kc k (Nat.le_of_succ_le hk)) (kc idx)

/-- Sequence of `N + 1` intermediate states produced during Algorithm 1 (`alg:encrypt`):
index `Fin.last N` holds `L₀ = ∑_i O_i`, each downward step `i.succ ↦ i.castSucc` applies
`applyInvOpVec (θ i) _ (kc i)`, and index `0` holds the consensus-locked vector `L_C`. -/
def encryptState {N p D : ℕ} [Fact p.Prime]
    (L₀ : Fin D → ZMod p) (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (i : Fin (N + 1)) : Fin D → ZMod p :=
  encryptFromTop L₀ θ kc (N - i.val) (Nat.sub_le N i.val)

@[simp]
theorem encryptState_last {N p D : ℕ} [Fact p.Prime]
    (L₀ : Fin D → ZMod p) (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p) :
    encryptState L₀ θ kc (Fin.last N) = L₀ := by
  unfold encryptState
  have hrec : ∀ (m : ℕ) (hm : m ≤ N), m = 0 → encryptFromTop L₀ θ kc m hm = L₀ := by
    rintro _ _ rfl
    rfl
  exact hrec (N - (Fin.last N).val) (Nat.sub_le N _) (Nat.sub_self N)

@[simp]
theorem encryptState_castSucc {N p D : ℕ} [Fact p.Prime]
    (L₀ : Fin D → ZMod p) (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (i : Fin N) :
    encryptState L₀ θ kc i.castSucc =
      applyInvOpVec (θ i) (encryptState L₀ θ kc i.succ) (kc i) := by
  unfold encryptState
  have hsub : N - i.castSucc.val = (N - i.succ.val) + 1 := by
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  have hidx : (⟨N - ((N - i.succ.val) + 1), by omega⟩ : Fin N) = i := by
    ext
    simp only [Fin.val_succ]
    omega
  have hrec : ∀ (m : ℕ) (hm : m ≤ N) (_ : m = (N - i.succ.val) + 1),
      encryptFromTop L₀ θ kc m hm =
        applyInvOpVec (θ i) (encryptFromTop L₀ θ kc (N - i.succ.val) (Nat.sub_le N _))
          (kc i) := by
    rintro _ hm rfl
    simp only [encryptFromTop, hidx]
  exact hrec (N - i.castSucc.val) (Nat.sub_le N i.castSucc.val) hsub

/-- Final consensus-locked vector `L_C` output by Algorithm 1 (`main.tex:232, 256`). -/
def consensusLockedVec {N p D : ℕ} [Fact p.Prime]
    (L₀ : Fin D → ZMod p) (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p) :
    Fin D → ZMod p :=
  encryptState L₀ θ kc 0

/-- `consensusLockedVec` is the bottom state `encryptState ... 0`. -/
theorem consensusLockedVec_eq {N p D : ℕ} [Fact p.Prime]
    (L₀ : Fin D → ZMod p) (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p) :
    consensusLockedVec L₀ θ kc = encryptState L₀ θ kc 0 := by rfl

/-- Scalar coordinate sum `∑_{d=1}^D L_d ∈ 𝔽_p` hashed in step checksums (`main.tex:234, 331`). -/
def coordSum {p D : ℕ} (v : Fin D → ZMod p) : ZMod p :=
  ∑ d : Fin D, v d

/-- Coordinate sum formula for `coordSum`. -/
theorem coordSum_apply {p D : ℕ} (v : Fin D → ZMod p) :
    coordSum v = ∑ d : Fin D, v d := by rfl

/-- Step checksum `H(∑_{d=1}^D L_d)` for a state vector `L ∈ 𝔽_p^D` (`main.tex:236, 253, 331`). -/
def stepChecksum {p D : ℕ} {α : Type*} (H : ZMod p → α) (v : Fin D → ZMod p) : α :=
  H (coordSum v)

/-- Evaluation formula for `stepChecksum`. -/
theorem stepChecksum_eq {p D : ℕ} {α : Type*} (H : ZMod p → α) (v : Fin D → ZMod p) :
    stepChecksum H v = H (∑ d : Fin D, v d) := by rfl

/-- Coordinator-precomputed step checksums `σ_S[i] = H(∑_d (S_{i+1})_d)` from Algorithm 1
(`main.tex:253`). Client `i` verifies this checksum immediately after removing layer `i`. -/
def coordStepChecksums {N p D : ℕ} [Fact p.Prime] {α : Type*}
    (H : ZMod p → α) (L₀ : Fin D → ZMod p)
    (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p) : Fin N → α :=
  fun i => stepChecksum H (encryptState L₀ θ kc i.succ)

/-- Entry evaluation of `coordStepChecksums`. -/
theorem coordStepChecksums_apply {N p D : ℕ} [Fact p.Prime] {α : Type*}
    (H : ZMod p → α) (L₀ : Fin D → ZMod p)
    (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p) (i : Fin N) :
    coordStepChecksums H L₀ θ kc i = stepChecksum H (encryptState L₀ θ kc i.succ) := by rfl

/-- Phase 5 (`ListForm`, `main.tex:238-239`): coordinator broadcast and setup package. -/
structure BroadcastPacket (UUID α : Type*) (N p D : ℕ) where
  /-- Final consensus-locked vector `L_C`. -/
  consensusLocked : Fin D → ZMod p
  /-- Operation codes `Θ`. -/
  opCodes : Fin N → OpCode
  /-- Consensus keys `K_c`. -/
  consensusKeys : Fin N → Fin D → ZMod p
  /-- Per-client obfuscation keys `K_o`. -/
  obfKeys : Fin N → ObfKey p D
  /-- Step checksums `σ_S`. -/
  stepChecksums : Fin N → α
  /-- Priority-to-UUID resolution map `I`. -/
  uuidMap : Fin N → UUID

/-! ### Algorithm 2: Client Decryption, Validation, and Data Checksums (`alg:client`) -/

private def decryptFromBottom {N p D : ℕ} [Fact p.Prime]
    (LC : Fin D → ZMod p) (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p) :
    (k : ℕ) → k ≤ N → Fin D → ZMod p
  | 0, _ => LC
  | k + 1, hk =>
    applyOpVec (θ ⟨k, hk⟩) (decryptFromBottom LC θ kc k (Nat.le_of_succ_le hk)) (kc ⟨k, hk⟩)

/-- Sequence of `N + 1` decryption states starting from `L^(0) = L_C` and advancing via
`L^(j+1) = L^(j) ∘_{θ_j} k_{c,j}` (`main.tex:266-269, 291-295`). -/
def decryptState {N p D : ℕ} [Fact p.Prime]
    (LC : Fin D → ZMod p) (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (i : Fin (N + 1)) : Fin D → ZMod p :=
  decryptFromBottom LC θ kc i.val (Nat.lt_succ_iff.mp i.isLt)

@[simp]
theorem decryptState_zero {N p D : ℕ} [Fact p.Prime]
    (LC : Fin D → ZMod p) (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p) :
    decryptState LC θ kc 0 = LC := by rfl

@[simp]
theorem decryptState_succ {N p D : ℕ} [Fact p.Prime]
    (LC : Fin D → ZMod p) (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (i : Fin N) :
    decryptState LC θ kc i.succ =
      applyOpVec (θ i) (decryptState LC θ kc i.castSucc) (kc i) := by rfl

/-- Client `i`'s recomputed step checksum `σ'_{S,i} = H(∑_d L^(i+1)_d)` (`main.tex:273, 296`). -/
def clientStepChecksum {N p D : ℕ} [Fact p.Prime] {α : Type*}
    (H : ZMod p → α) (LC : Fin D → ZMod p)
    (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p) (i : Fin N) : α :=
  stepChecksum H (decryptState LC θ kc i.succ)

/-- Evaluation formula for `clientStepChecksum`. -/
theorem clientStepChecksum_eq {N p D : ℕ} [Fact p.Prime] {α : Type*}
    (H : ZMod p → α) (LC : Fin D → ZMod p)
    (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p) (i : Fin N) :
    clientStepChecksum H LC θ kc i = stepChecksum H (decryptState LC θ kc i.succ) := by rfl

/-- Final per-dimension data checksum `σ_{D,d} = (∑_i O_{i,d}) / L^(N)_d` in `𝔽_p`
(`main.tex:274-277, 370-372`). -/
def dataChecksum {N p D : ℕ} [Fact p.Prime]
    (obf : Fin N → Fin D → ZMod p) (finalState : Fin D → ZMod p) (d : Fin D) : ZMod p :=
  initialAggregate obf d / finalState d

/-- Evaluation formula for `dataChecksum`. -/
theorem dataChecksum_apply {N p D : ℕ} [Fact p.Prime]
    (obf : Fin N → Fin D → ZMod p) (finalState : Fin D → ZMod p) (d : Fin D) :
    dataChecksum obf finalState d = initialAggregate obf d / finalState d := by rfl

/-! ### Sequential Execution with Retry Bound `τ` and Adversarial Actions (`main.tex:273, 337`) -/

/-- Validate up to `τ + 1` received predecessor states (`main.tex:273, 297, 337`), returning
the first decrypted state matching the expected step checksum, or `none` if all `τ + 1`
attempts fail. -/
def validateWithRetries {p D : ℕ} [Fact p.Prime] {α : Type*} [DecidableEq α]
    (H : ZMod p → α) (expected : α) (θi : OpCode) (ki : Fin D → ZMod p)
    (τ : ℕ) (attempts : Fin (τ + 1) → Fin D → ZMod p) : Option (Fin D → ZMod p) :=
  (List.finRange (τ + 1)).findSome? fun t =>
    let next := applyOpVec θi (attempts t) ki
    if stepChecksum H next = expected then some next else none

/-- For a constant incoming message `prev` repeated across all `τ + 1` attempts,
`validateWithRetries` succeeds with `some (applyOpVec θi prev ki)` iff its step checksum
matches `expected`. -/
theorem validateWithRetries_const {p D : ℕ} [Fact p.Prime] {α : Type*} [DecidableEq α]
    (H : ZMod p → α) (expected : α) (θi : OpCode) (ki : Fin D → ZMod p)
    (τ : ℕ) (prev : Fin D → ZMod p) :
    validateWithRetries H expected θi ki τ (fun _ => prev) =
      if stepChecksum H (applyOpVec θi prev ki) = expected then
        some (applyOpVec θi prev ki)
      else none := by
  unfold validateWithRetries
  split_ifs with h
  · have hhead : List.finRange (τ + 1) = (0 : Fin (τ + 1)) ::
        (List.finRange τ).map Fin.succ := List.finRange_succ
    rw [hhead, List.findSome?_cons]
    simp [h]
  · rw [List.findSome?_eq_none_iff]
    intro t _
    simp [h]

/-- Retry tolerance (`main.tex:273, 337`): if at least one of the `τ + 1` delivery attempts
yields a valid step checksum, then `validateWithRetries` succeeds and returns a state matching
the expected step checksum. -/
theorem validateWithRetries_tolerates_transient_faults {p D : ℕ} [Fact p.Prime]
    {α : Type*} [DecidableEq α]
    (H : ZMod p → α) (expected : α) (θi : OpCode) (ki : Fin D → ZMod p)
    (τ : ℕ) (attempts : Fin (τ + 1) → Fin D → ZMod p)
    (hex : ∃ t : Fin (τ + 1), stepChecksum H (applyOpVec θi (attempts t) ki) = expected) :
    ∃ v : Fin D → ZMod p,
      validateWithRetries H expected θi ki τ attempts = some v ∧
        stepChecksum H v = expected := by
  unfold validateWithRetries
  cases hfind : (List.finRange (τ + 1)).findSome? (fun t =>
      let next := applyOpVec θi (attempts t) ki
      if stepChecksum H next = expected then some next else none) with
  | none =>
    exfalso
    rcases hex with ⟨t, ht⟩
    have hnone := List.findSome?_eq_none_iff.mp hfind t (List.mem_finRange t)
    simp [ht] at hnone
  | some v =>
    refine ⟨v, rfl, ?_⟩
    rcases List.exists_of_findSome?_eq_some hfind with ⟨t, _, ht⟩
    dsimp only at ht
    split_ifs at ht with hchk
    injection ht with hv
    rw [← hv]
    exact hchk

/-- Behavior of a client in the sequential decryption chain: either `honest` (decrypts and
validates against `σ_S`) or `deviate` (corrupted client choosing an arbitrary outgoing vector
or withholding via `none`). -/
inductive ClientAction (p D : ℕ) where
  | honest
  | deviate (strategy : (Fin D → ZMod p) → Option (Fin D → ZMod p))

/-- Outcome of executing the sequential CPPDD decryption chain across all `N` clients. -/
inductive ExecOutcome (p D N : ℕ) where
  | ok (finalAggregate : Fin D → ZMod p)
  | aborted (atClient : Fin N)
  deriving DecidableEq

private def stepEval {N p D : ℕ} [Fact p.Prime] {α : Type*} [DecidableEq α]
    (H : ZMod p → α) (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (σS : Fin N → α) (τ : ℕ) (actions : Fin N → ClientAction p D)
    (idx : Fin N) (state : Fin D → ZMod p) : Option (Fin D → ZMod p) :=
  match actions idx with
  | .honest => validateWithRetries H (σS idx) (θ idx) (kc idx) τ (fun _ => state)
  | .deviate strat => strat state

private def runProtocolAux {N p D : ℕ} [Fact p.Prime] {α : Type*} [DecidableEq α]
    (H : ZMod p → α) (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (σS : Fin N → α) (τ : ℕ) (actions : Fin N → ClientAction p D)
    (state : Fin D → ZMod p) : (k : ℕ) → k ≤ N → ExecOutcome p D N
  | 0, _ => .ok state
  | k + 1, hk =>
    let idx : Fin N := ⟨N - (k + 1), by omega⟩
    match stepEval H θ kc σS τ actions idx state with
    | none => .aborted idx
    | some next => runProtocolAux H θ kc σS τ actions next k (Nat.le_of_succ_le hk)

/-- Execute the sequential CPPDD chain starting from `LC` through clients `0, 1, ..., N - 1`,
returning `.ok L^(N)` if no client aborts or `.aborted j` at the first aborting client `j`. -/
def runProtocol {N p D : ℕ} [Fact p.Prime] {α : Type*} [DecidableEq α]
    (H : ZMod p → α) (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (σS : Fin N → α) (τ : ℕ) (actions : Fin N → ClientAction p D)
    (LC : Fin D → ZMod p) : ExecOutcome p D N :=
  runProtocolAux H θ kc σS τ actions LC N le_rfl

/-- Stepwise execution prefix `runProtocolPrefix ... k` executing the first `k` clients
`0, ..., k - 1` starting from `LC`. -/
def runProtocolPrefix {N p D : ℕ} [Fact p.Prime] {α : Type*} [DecidableEq α]
    (H : ZMod p → α) (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (σS : Fin N → α) (τ : ℕ) (actions : Fin N → ClientAction p D)
    (LC : Fin D → ZMod p) : (k : ℕ) → k ≤ N → ExecOutcome p D N
  | 0, _ => .ok LC
  | k + 1, hk =>
    match runProtocolPrefix H θ kc σS τ actions LC k (Nat.le_of_succ_le hk) with
    | .aborted j => .aborted j
    | .ok prev =>
      let idx : Fin N := ⟨k, hk⟩
      match stepEval H θ kc σS τ actions idx prev with
      | none => .aborted idx
      | some next => .ok next

@[simp]
theorem runProtocolPrefix_zero {N p D : ℕ} [Fact p.Prime] {α : Type*} [DecidableEq α]
    (H : ZMod p → α) (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (σS : Fin N → α) (τ : ℕ) (actions : Fin N → ClientAction p D)
    (LC : Fin D → ZMod p) :
    runProtocolPrefix H θ kc σS τ actions LC 0 (Nat.zero_le N) = .ok LC := by rfl

/-- Recursive step equation for `runProtocolPrefix`. -/
theorem runProtocolPrefix_succ {N p D : ℕ} [Fact p.Prime] {α : Type*} [DecidableEq α]
    (H : ZMod p → α) (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (σS : Fin N → α) (τ : ℕ) (actions : Fin N → ClientAction p D)
    (LC : Fin D → ZMod p) (k : ℕ) (hk : k + 1 ≤ N) :
    runProtocolPrefix H θ kc σS τ actions LC (k + 1) hk =
      match runProtocolPrefix H θ kc σS τ actions LC k (Nat.le_of_succ_le hk) with
      | .aborted j => .aborted j
      | .ok prev =>
        let idx : Fin N := ⟨k, hk⟩
        let stepOut : Option (Fin D → ZMod p) :=
          match actions idx with
          | .honest => validateWithRetries H (σS idx) (θ idx) (kc idx) τ (fun _ => prev)
          | .deviate strat => strat prev
        match stepOut with
        | none => .aborted idx
        | some next => .ok next := by rfl

private theorem runProtocolAux_eq_prefix {N p D : ℕ} [Fact p.Prime] {α : Type*} [DecidableEq α]
    (H : ZMod p → α) (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (σS : Fin N → α) (τ : ℕ) (actions : Fin N → ClientAction p D)
    (LC : Fin D → ZMod p) :
    ∀ (k : ℕ) (hk : k ≤ N),
      (match runProtocolPrefix H θ kc σS τ actions LC (N - k) (Nat.sub_le N k) with
       | .aborted j => .aborted j
       | .ok st => runProtocolAux H θ kc σS τ actions st k hk) =
      runProtocolPrefix H θ kc σS τ actions LC N le_rfl
  | 0, _ => by
    simp only [Nat.sub_zero]
    cases runProtocolPrefix H θ kc σS τ actions LC N le_rfl <;> rfl
  | k + 1, hk => by
    have ih := runProtocolAux_eq_prefix H θ kc σS τ actions LC k (Nat.le_of_succ_le hk)
    rw [← ih]
    have hstep : N - k = (N - (k + 1)) + 1 := by omega
    have hpre : runProtocolPrefix H θ kc σS τ actions LC (N - k) (Nat.sub_le N k) =
        runProtocolPrefix H θ kc σS τ actions LC ((N - (k + 1)) + 1) (by omega) := by
      congr 1
    rw [hpre]
    simp only [runProtocolPrefix]
    cases runProtocolPrefix H θ kc σS τ actions LC (N - (k + 1)) (Nat.sub_le N (k + 1)) with
    | aborted j => rfl
    | ok st =>
      simp only [runProtocolAux]
      cases stepEval H θ kc σS τ actions ⟨N - (k + 1), by omega⟩ st <;> rfl

/-- `runProtocol` agrees identically with the full prefix `runProtocolPrefix ... N`. -/
theorem runProtocol_eq_prefix {N p D : ℕ} [Fact p.Prime] {α : Type*} [DecidableEq α]
    (H : ZMod p → α) (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (σS : Fin N → α) (τ : ℕ) (actions : Fin N → ClientAction p D)
    (LC : Fin D → ZMod p) :
    runProtocol H θ kc σS τ actions LC =
      runProtocolPrefix H θ kc σS τ actions LC N le_rfl := by
  have h := runProtocolAux_eq_prefix H θ kc σS τ actions LC N le_rfl
  simpa [runProtocol] using h

/-! ### Standing Overflow Condition (Section 5, `main.tex:323`) -/

/-- The prime-modulus overflow bound `p > max_i |D_i| + N · max_i |r_i|` from Section 5
(`main.tex:323`), expressed on canonical non-negative representatives `ZMod.val` in
`{0, ..., p - 1}`: every pair of client data and masking coordinates satisfies
`D_{i,d}.val + N · r_{j,d'}.val < p`. -/
def OverflowCondition {N p D : ℕ}
    (data : Fin N → Fin D → ZMod p) (keys : Fin N → ObfKey p D) : Prop :=
  ∀ (i j : Fin N) (d d' : Fin D),
    (data i d).val + N * ((keys j).r d').val < p

/-- Characterization of `OverflowCondition`. -/
theorem overflowCondition_iff {N p D : ℕ}
    (data : Fin N → Fin D → ZMod p) (keys : Fin N → ObfKey p D) :
    OverflowCondition data keys ↔
      ∀ (i j : Fin N) (d d' : Fin D), (data i d).val + N * ((keys j).r d').val < p := by
  rfl

end Papers.arxiv_2601_00418
