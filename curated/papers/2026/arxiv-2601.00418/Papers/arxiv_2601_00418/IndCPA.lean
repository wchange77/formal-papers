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

public import Cslib.Crypto.Negligible
public import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Game.HiddenBit
public import CslibFrontier.Crypto.Primitives.PRF.Finite
public import Papers.arxiv_2601_00418.Correctness
import Mathlib.Data.FinEnum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# IND-CPA Semantic Security of Masked Data (Theorem 3)

Formalizes Theorem 3 (`thm:indcpa`, `main.tex:409-436`) and the PRF preliminary remark
(`main.tex:327`) of Panth and Malla (`arXiv:2601.00418`).

## Main definitions

- `Papers.arxiv_2601_00418.affineObfEncScheme`:
  per-client affine masking packaged as a `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`
- `Papers.arxiv_2601_00418.AdversaryView`, `buildAdversaryView`:
  the full `(N - 1)`-corruption protocol view (`L_C`, `σ_S`, corrupted `O_i`, keys, and opcodes)
- `Papers.arxiv_2601_00418.IndCpaAdversary`, `indcpaGameAffine`:
  two-stage IND-CPA security game for affine CPPDD
- `Papers.arxiv_2601_00418.ProbIndCpaAdversary`, `indcpaExperimentPRF`, `indcpaToPrfAdversary`:
  probabilistic IND-CPA experiment for general keyed obfuscation families `F` and its explicit
  1-query `Cslib.Crypto.PRF.Adversary` reduction
- `Papers.arxiv_2601_00418.threeQueryAffineDistinguisher`:
  explicit 3-query `Cslib.Crypto.PRF.Adversary` against the affine family `(λ, r) ↦ λ · x + r`

## Main results

- `Papers.arxiv_2601_00418.obfuscate_dist_eq_uniform`,
  `Papers.arxiv_2601_00418.affineObfEncScheme_perfectlySecret`:
  uniformity of `O_k = λ_k · D_k + r_k` and perfect secrecy of affine masking
- `Papers.arxiv_2601_00418.initialAggregate_dist_eq_uniform`,
  `Papers.arxiv_2601_00418.consensusLocked_dist_eq_uniform`:
  exact uniformity of `L^(0)` and `L_C` over `𝔽_p^D` (`main.tex:429-435`)
- `Papers.arxiv_2601_00418.theorem_indcpa_affine`,
  `Papers.arxiv_2601_00418.theorem_indcpa_affine_asymptotic`:
  Theorem 3 for uniform affine keys — exact `0` guessing advantage against all adversaries
  (a fortiori negligible for all PPT adversaries)
- `Papers.arxiv_2601_00418.theorem_indcpa_prf_reduction`,
  `Papers.arxiv_2601_00418.theorem_indcpa_of_secure_prf`:
  Theorem 3 for general keyed PRF families `F` — exact equality between the CPPDD IND-CPA
  guessing advantage and `Cslib.Crypto.PRF.advantage F (indcpaToPrfAdversary ...)`, yielding
  asymptotic IND-CPA security from PRF security
- `Papers.arxiv_2601_00418.affine_not_multiquery_prf_three_queries`:
  formalization note on Section 5.1 (`main.tex:327`), showing the affine family achieves exact
  3-query PRF advantage `1 - p^(-D)` for `p ≥ 3, D ≥ 1` while having `0` 1-query advantage
- `Papers.arxiv_2601_00418.indcpa_nonvacuity`:
  concrete unconditional witness verifying both security theorems and the 3-query bound
-/

public section

namespace Papers.arxiv_2601_00418

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.PerfectSecrecy Cslib.Probability
open scoped ENNReal NNReal

/-! ### Part A: Uniformity, Bijectivity, and Perfect Secrecy of Affine Masking -/

/-- Sampling `(λ, r)` uniformly from `𝔽_p^× × 𝔽_p^D` renders `O = λ · x + r` exactly uniform
on `𝔽_p^D`, independent of `x` (`main.tex:427`). -/
theorem obfuscate_dist_eq_uniform {p D : ℕ} [NeZero p] (x : Fin D → ZMod p) :
    (PMF.uniformOfFintype (ObfKey p D)).map (fun key => obfuscate key x) =
      PMF.uniformOfFintype (Fin D → ZMod p) := by
  have heq : PMF.uniformOfFintype (ObfKey p D) =
      (PMF.uniformOfFintype ((ZMod p)ˣ × (Fin D → ZMod p))).map (obfKeyEquivProd p D).symm :=
    (PMF.uniformOfFintype_map_equiv (obfKeyEquivProd p D).symm).symm
  rw [heq, PMF.map_comp, ← PMF.uniformOfFintype_prod, PMF.map_bind]
  have hinner : ∀ lam : (ZMod p)ˣ,
      ((PMF.uniformOfFintype (Fin D → ZMod p)).map fun r => (lam, r)).map
        ((fun key => obfuscate key x) ∘ (obfKeyEquivProd p D).symm) =
      PMF.uniformOfFintype (Fin D → ZMod p) := by
    intro lam
    rw [PMF.map_comp]
    let shift : Fin D → ZMod p := fun d => (lam : ZMod p) * x d
    have hfun : (((fun key => obfuscate key x) ∘ (obfKeyEquivProd p D).symm) ∘
        fun r : Fin D → ZMod p => (lam, r)) = Equiv.addLeft shift := by
      funext r d
      simp [Function.comp_def, obfuscate_apply, shift]
    rw [hfun]
    exact PMF.uniformOfFintype_map_equiv (Equiv.addLeft shift)
  simp_rw [hinner]
  exact PMF.bind_const _ _

/-- Per-client affine masking packaged as a `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`. -/
noncomputable def affineObfEncScheme (p D : ℕ) [NeZero p] :
    EncScheme (Fin D → ZMod p) (ObfKey p D) (Fin D → ZMod p) :=
  EncScheme.ofPure (PMF.uniformOfFintype (ObfKey p D)) obfuscate deobfuscate
    correctness_deobfuscation

/-- Ciphertext distribution of `affineObfEncScheme` is uniform on `𝔽_p^D` for every message. -/
theorem affineObfEncScheme_ciphertextDist {p D : ℕ} [NeZero p] (x : Fin D → ZMod p) :
    (affineObfEncScheme p D).ciphertextDist x = PMF.uniformOfFintype (Fin D → ZMod p) := by
  change (PMF.uniformOfFintype (ObfKey p D)).bind
    (PMF.pure ∘ fun key => obfuscate key x) = _
  rw [PMF.bind_pure_comp]
  exact obfuscate_dist_eq_uniform x

/-- Per-client affine masking satisfies Shannon perfect secrecy (`EncScheme.PerfectlySecret`). -/
theorem affineObfEncScheme_perfectlySecret (p D : ℕ) [NeZero p] :
    (affineObfEncScheme p D).PerfectlySecret :=
  (EncScheme.perfectlySecret_iff_ciphertextIndist _).mpr fun x₀ x₁ =>
    (affineObfEncScheme_ciphertextDist x₀).trans (affineObfEncScheme_ciphertextDist x₁).symm

/-- Adding the honest client's masked vector `O_k` to the sum of the remaining `N - 1` vectors
acts as a one-time pad over `𝔽_p^D`, rendering `L^(0) = ∑_i O_i` uniform (`main.tex:430-433`). -/
theorem initialAggregate_dist_eq_uniform {N p D : ℕ} [NeZero p]
    (obf : Fin N → Fin D → ZMod p) (k : Fin N) (x : Fin D → ZMod p) :
    (PMF.uniformOfFintype (ObfKey p D)).map
      (fun key => initialAggregate (Function.update obf k (obfuscate key x))) =
      PMF.uniformOfFintype (Fin D → ZMod p) := by
  let restSum : Fin D → ZMod p := fun d => ∑ i ∈ Finset.univ.erase k, obf i d
  have hagg : ∀ ok : Fin D → ZMod p,
      initialAggregate (Function.update obf k ok) = Equiv.addLeft restSum ok := by
    intro ok
    funext d
    rw [initialAggregate_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    simp only [Function.update_self, Equiv.coe_addLeft, Pi.add_apply, restSum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    exact congrFun (Function.update_of_ne (Finset.ne_of_mem_erase hi) ok obf) d
  have hcomp : (fun key : ObfKey p D =>
      initialAggregate (Function.update obf k (obfuscate key x))) =
      (Equiv.addLeft restSum) ∘ (fun key => obfuscate key x) := by
    funext key
    exact hagg (obfuscate key x)
  rw [hcomp, ← PMF.map_comp, obfuscate_dist_eq_uniform x]
  exact PMF.uniformOfFintype_map_equiv (Equiv.addLeft restSum)

/-- Inverse telescoping identity: encrypting the fully decrypted state
`decryptState LC θ kc (Fin.last N)` recovers every intermediate state `decryptState LC θ kc i`. -/
theorem encryptState_decryptState_eq {N p D : ℕ} [Fact p.Prime]
    (LC : Fin D → ZMod p) (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (hinv : ConsensusKeysInvertible θ kc) (i : Fin (N + 1)) :
    encryptState (decryptState LC θ kc (Fin.last N)) θ kc i = decryptState LC θ kc i := by
  induction i using Fin.reverseInduction with
  | last =>
    rw [encryptState_last]
  | cast i ih =>
    rw [encryptState_castSucc, ih, decryptState_succ]
    exact applyInvOpVec_applyOpVec (hinv.layer i) _

/-- Under `ConsensusKeysInvertible`, the full Algorithm 1 encryption transformation
`L₀ ↦ L_C` is a bijection on `𝔽_p^D` (`main.tex:429, 435`). -/
def encryptChainEquiv {N p D : ℕ} [Fact p.Prime]
    (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (hinv : ConsensusKeysInvertible θ kc) :
    (Fin D → ZMod p) ≃ (Fin D → ZMod p) where
  toFun L₀ := consensusLockedVec L₀ θ kc
  invFun LC := decryptState LC θ kc (Fin.last N)
  left_inv L₀ := by
    dsimp only
    rw [decryptState_eq_encryptState L₀ θ kc hinv (Fin.last N), encryptState_last]
  right_inv LC := by
    dsimp only
    rw [consensusLockedVec_eq, encryptState_decryptState_eq LC θ kc hinv 0, decryptState_zero]

@[simp]
theorem encryptChainEquiv_apply {N p D : ℕ} [Fact p.Prime]
    (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (hinv : ConsensusKeysInvertible θ kc) (L₀ : Fin D → ZMod p) :
    encryptChainEquiv θ kc hinv L₀ = consensusLockedVec L₀ θ kc := by rfl

/-- Under `ConsensusKeysInvertible`, the final consensus-locked vector `L_C` is uniformly
distributed on `𝔽_p^D`, independent of the honest client's payload `D_k` (`main.tex:435`). -/
theorem consensusLocked_dist_eq_uniform {N p D : ℕ} [Fact p.Prime]
    (obf : Fin N → Fin D → ZMod p) (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (hinv : ConsensusKeysInvertible θ kc) (k : Fin N) (x : Fin D → ZMod p) :
    (PMF.uniformOfFintype (ObfKey p D)).map
      (fun key => consensusLockedVec
        (initialAggregate (Function.update obf k (obfuscate key x))) θ kc) =
      PMF.uniformOfFintype (Fin D → ZMod p) := by
  have hcomp : (fun key : ObfKey p D =>
      consensusLockedVec (initialAggregate (Function.update obf k (obfuscate key x))) θ kc) =
      (encryptChainEquiv θ kc hinv) ∘
        (fun key => initialAggregate (Function.update obf k (obfuscate key x))) := by
    funext key
    rfl
  rw [hcomp, ← PMF.map_comp, initialAggregate_dist_eq_uniform obf k x]
  exact PMF.uniformOfFintype_map_equiv (encryptChainEquiv θ kc hinv)

/-! ### Part B: Full Protocol View and Information-Theoretic IND-CPA Security -/

/-- Full adversary protocol view in the IND-CPA game with `N - 1` corrupted clients
(`main.tex:423`): final consensus-locked vector `L_C`, step checksums `σ_S`, all corrupted
obfuscated vectors `{O_i}_{i ≠ k}`, corrupted obfuscation keys `{(λ_i, r_i)}_{i ≠ k}`, and all
consensus operation codes and keys `(Θ, K_c)`. -/
@[ext]
structure AdversaryView (α : Type*) (N p D : ℕ) (k : Fin N) where
  /-- Final consensus-locked vector `L_C`. -/
  consensusLocked : Fin D → ZMod p
  /-- Precomputed step checksums `σ_S`. -/
  stepChecksums : Fin N → α
  /-- Corrupted clients' obfuscated vectors `{O_i}_{i ≠ k}`. -/
  corruptedObf : {i : Fin N // i ≠ k} → (Fin D → ZMod p)
  /-- Corrupted clients' obfuscation keys `{(λ_i, r_i)}_{i ≠ k}`. -/
  corruptedObfKeys : {i : Fin N // i ≠ k} → ObfKey p D
  /-- Operation codes `Θ`. -/
  opCodes : Fin N → OpCode
  /-- Consensus keys `K_c`. -/
  consensusKeys : Fin N → Fin D → ZMod p

/-- Deterministic map constructing the full adversary view from the fixed corrupted client setup
and the honest client `C_k`'s masked vector `ok ∈ 𝔽_p^D`. -/
def buildAdversaryView {N p D : ℕ} [Fact p.Prime] {α : Type*}
    (H : ZMod p → α) (k : Fin N)
    (corruptedData : {i : Fin N // i ≠ k} → (Fin D → ZMod p))
    (corruptedKeys : {i : Fin N // i ≠ k} → ObfKey p D)
    (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (ok : Fin D → ZMod p) : AdversaryView α N p D k :=
  let obf : Fin N → Fin D → ZMod p := fun i =>
    if h : i = k then ok else obfuscate (corruptedKeys ⟨i, h⟩) (corruptedData ⟨i, h⟩)
  let L₀ := initialAggregate obf
  { consensusLocked := consensusLockedVec L₀ θ kc
    stepChecksums := coordStepChecksums H L₀ θ kc
    corruptedObf := fun i => obfuscate (corruptedKeys i) (corruptedData i)
    corruptedObfKeys := corruptedKeys
    opCodes := θ
    consensusKeys := kc }

/-- The full adversary view distribution under fresh uniform affine keys `(λ_k, r_k)` is
identical for every honest payload `x` (equal to the view induced by uniform `U ∈ 𝔽_p^D`). -/
theorem indcpa_view_dist_indep {N p D : ℕ} [Fact p.Prime] {α : Type*}
    (H : ZMod p → α) (k : Fin N)
    (corruptedData : {i : Fin N // i ≠ k} → (Fin D → ZMod p))
    (corruptedKeys : {i : Fin N // i ≠ k} → ObfKey p D)
    (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (x : Fin D → ZMod p) :
    (PMF.uniformOfFintype (ObfKey p D)).map
      (fun key => buildAdversaryView H k corruptedData corruptedKeys θ kc (obfuscate key x)) =
    (PMF.uniformOfFintype (Fin D → ZMod p)).map
      (buildAdversaryView H k corruptedData corruptedKeys θ kc) := by
  have hcomp : (fun key : ObfKey p D =>
      buildAdversaryView H k corruptedData corruptedKeys θ kc (obfuscate key x)) =
      (buildAdversaryView H k corruptedData corruptedKeys θ kc) ∘
        (fun key => obfuscate key x) := rfl
  rw [hcomp, ← PMF.map_comp, obfuscate_dist_eq_uniform x]

/-- Two-stage randomized IND-CPA adversary (`main.tex:420-425`) against honest client `C_k`. -/
@[ext]
structure IndCpaAdversary (State α : Type*) (N p D : ℕ) (k : Fin N) where
  /-- Stage 1: output two challenge vectors `(D_k^0, D_k^1)` and saved state. -/
  choose : PMF (((Fin D → ZMod p) × (Fin D → ZMod p)) × State)
  /-- Stage 2: given saved state and full protocol view, output distinguishing bit `b'`. -/
  guess : State → AdversaryView α N p D k → PMF Bool

/-- Standard IND-CPA game for affine CPPDD (`main.tex:419-425`), returning `true` iff `b' = b`. -/
noncomputable def indcpaGameAffine {N p D : ℕ} [Fact p.Prime] {State α : Type*}
    (H : ZMod p → α) (k : Fin N)
    (corruptedData : {i : Fin N // i ≠ k} → (Fin D → ZMod p))
    (corruptedKeys : {i : Fin N // i ≠ k} → ObfKey p D)
    (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (adv : IndCpaAdversary State α N p D k) : Game :=
  (PMF.uniformOfFintype Bool).bind fun b =>
    adv.choose.bind fun ⟨⟨d0, d1⟩, st⟩ =>
      (PMF.uniformOfFintype (ObfKey p D)).bind fun key =>
        let ok := obfuscate key (if b then d1 else d0)
        let view := buildAdversaryView H k corruptedData corruptedKeys θ kc ok
        (adv.guess st view).map fun b' => (b' == b)

/-- **Theorem 3 (IND-CPA Semantic Security, Affine Information-Theoretic Form)**
(`thm:indcpa`, `main.tex:413-436`): with freshly sampled uniform obfuscation keys
`(λ_k, r_k) ∈ 𝔽_p^× × 𝔽_p^D` and a non-colluding coordinator, **every** randomized two-stage
adversary corrupting up to `N - 1` clients has guessing advantage identically `0`:
`|Pr[b' = b] - 1/2| = 0`. -/
theorem theorem_indcpa_affine {N p D : ℕ} [Fact p.Prime] {State α : Type*}
    (H : ZMod p → α) (k : Fin N)
    (corruptedData : {i : Fin N // i ≠ k} → (Fin D → ZMod p))
    (corruptedKeys : {i : Fin N // i ≠ k} → ObfKey p D)
    (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (adv : IndCpaAdversary State α N p D k) :
    let g := indcpaGameAffine H k corruptedData corruptedKeys θ kc adv
    Game.guessingAdvantage g = 0 ∧ |(Game.succProbability g : ℝ) - 1 / 2| = 0 := by
  intro g
  let idealGuess : PMF Bool :=
    adv.choose.bind fun ⟨_, st⟩ =>
      (PMF.uniformOfFintype (Fin D → ZMod p)).bind fun ok =>
        adv.guess st (buildAdversaryView H k corruptedData corruptedKeys θ kc ok)
  have hg : g = (PMF.uniformOfFintype Bool).bind fun b => idealGuess.map fun b' => (b' == b) := by
    dsimp only [g, indcpaGameAffine, idealGuess]
    congr 1
    funext b
    rw [PMF.map_bind]
    congr 1
    funext ⟨⟨d0, d1⟩, st⟩
    rw [PMF.map_bind]
    have hmap :
        ((PMF.uniformOfFintype (ObfKey p D)).bind fun key =>
          (adv.guess st (buildAdversaryView H k corruptedData corruptedKeys θ kc
            (obfuscate key (if b then d1 else d0)))).map fun b' => (b' == b)) =
        ((PMF.uniformOfFintype (ObfKey p D)).map
          (fun key => obfuscate key (if b then d1 else d0))).bind fun ok =>
            (adv.guess st (buildAdversaryView H k corruptedData corruptedKeys θ kc ok)).map
              fun b' => (b' == b) := by
      rw [PMF.bind_map]
      rfl
    rw [hmap, obfuscate_dist_eq_uniform]
  have hfair : g = PMF.uniformOfFintype Bool := by
    rw [hg, Game.uniform_bool_bind_map_beq_const]
  have hadv : Game.guessingAdvantage g = 0 := by
    rw [hfair, Game.guessingAdvantage, Game.advantage_self]
  refine ⟨hadv, ?_⟩
  rw [← Game.coe_guessingAdvantage, hadv, NNReal.coe_zero]

/-- Asymptotic IND-CPA security for any security-parameter-indexed family of affine CPPDD setups:
the guessing advantage is identically `0`, hence `Cslib.Crypto.Negligible`. -/
theorem theorem_indcpa_affine_asymptotic
    (N p D : ℕ → ℕ) [∀ n, Fact (p n).Prime] (State α : ℕ → Type*)
    (H : ∀ n, ZMod (p n) → α n) (k : ∀ n, Fin (N n))
    (corruptedData : ∀ n, {i : Fin (N n) // i ≠ k n} → (Fin (D n) → ZMod (p n)))
    (corruptedKeys : ∀ n, {i : Fin (N n) // i ≠ k n} → ObfKey (p n) (D n))
    (θ : ∀ n, Fin (N n) → OpCode) (kc : ∀ n, Fin (N n) → Fin (D n) → ZMod (p n))
    (adv : ∀ n, IndCpaAdversary (State n) (α n) (N n) (p n) (D n) (k n)) :
    Negligible (fun n =>
      Game.guessingAdvantage
        (indcpaGameAffine (H n) (k n) (corruptedData n) (corruptedKeys n)
          (θ n) (kc n) (adv n))) := by
  have hzero : (fun n => Game.guessingAdvantage
      (indcpaGameAffine (H n) (k n) (corruptedData n) (corruptedKeys n)
        (θ n) (kc n) (adv n))) = fun _ => 0 := by
    funext n
    exact (theorem_indcpa_affine (H n) (k n) (corruptedData n) (corruptedKeys n)
      (θ n) (kc n) (adv n)).1
  rw [hzero]
  exact negligible_zero

/-! ### Part C: General PRF Reduction (`Cslib.Crypto.PRF`, `main.tex:413-436`) -/

/-- Two-stage probabilistic-program IND-CPA adversary compatible with `Cslib.Crypto.PRF`. -/
@[ext]
structure ProbIndCpaAdversary (State α : Type) (N p D : ℕ) (k : Fin N) where
  /-- Stage 1: sample two challenge messages `(D_k^0, D_k^1)` and saved state. -/
  choose : ProbComp (((Fin D → ZMod p) × (Fin D → ZMod p)) × State)
  /-- Stage 2: given saved state and full protocol view, output distinguishing bit `b'`. -/
  guess : State → AdversaryView α N p D k → ProbComp Bool

/-- PRF-based CPPDD IND-CPA experiment where honest client `C_k`'s masked vector is computed as
`O_k^b = F s D_k^b` for a fresh uniform key `s ← Unif(Key)` (`main.tex:420-425`). -/
noncomputable def indcpaExperimentPRF {Key State α : Type} [Fintype Key] [Nonempty Key]
    {N p D : ℕ} [Fact p.Prime]
    (F : Key → (Fin D → ZMod p) → (Fin D → ZMod p))
    (H : ZMod p → α) (k : Fin N)
    (corruptedData : {i : Fin N // i ≠ k} → (Fin D → ZMod p))
    (corruptedKeys : {i : Fin N // i ≠ k} → ObfKey p D)
    (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (adv : ProbIndCpaAdversary State α N p D k) : ProbComp Bool := do
  let s ← ProbComp.uniform Key
  let b ← ProbComp.uniform Bool
  let ⟨⟨d0, d1⟩, st⟩ ← adv.choose
  let ok := F s (if b then d1 else d0)
  let view := buildAdversaryView H k corruptedData corruptedKeys θ kc ok
  let b' ← adv.guess st view
  pure (b' == b)

/-- Explicit 1-query `Cslib.Crypto.PRF.Adversary` reduction constructed from a CPPDD IND-CPA
adversary (`main.tex:427-436`): queries the PRF oracle once on `D_k^b`, constructs the full
protocol view, and checks whether `adv` guesses `b`. -/
noncomputable def indcpaToPrfAdversary {State α : Type} {N p D : ℕ} [Fact p.Prime]
    (H : ZMod p → α) (k : Fin N)
    (corruptedData : {i : Fin N // i ≠ k} → (Fin D → ZMod p))
    (corruptedKeys : {i : Fin N // i ≠ k} → ObfKey p D)
    (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (adv : ProbIndCpaAdversary State α N p D k) :
    PRF.Adversary (Fin D → ZMod p) (Fin D → ZMod p) :=
  (do
    let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
    let choice ← ProbOracleComp.sample adv.choose
    let ok ← ProbOracleComp.query (spec := fun _ : Fin D → ZMod p => Fin D → ZMod p)
      (if b then choice.1.2 else choice.1.1)
    let view := buildAdversaryView H k corruptedData corruptedKeys θ kc ok
    let b' ← ProbOracleComp.sample (adv.guess choice.2 view)
    pure (b' == b) : ProbOracleComp (fun _ : Fin D → ZMod p => Fin D → ZMod p) Bool)

/-- Running `PRF.realExperiment F` on `indcpaToPrfAdversary` equals `indcpaExperimentPRF F`. -/
theorem prf_realExperiment_indcpa_eq {Key State α : Type} [Fintype Key] [Nonempty Key]
    {N p D : ℕ} [Fact p.Prime]
    (F : Key → (Fin D → ZMod p) → (Fin D → ZMod p))
    (H : ZMod p → α) (k : Fin N)
    (corruptedData : {i : Fin N // i ≠ k} → (Fin D → ZMod p))
    (corruptedKeys : {i : Fin N // i ≠ k} → ObfKey p D)
    (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (adv : ProbIndCpaAdversary State α N p D k) :
    PRF.realExperiment F (indcpaToPrfAdversary H k corruptedData corruptedKeys θ kc adv) =
      indcpaExperimentPRF F H k corruptedData corruptedKeys θ kc adv := by
  simp only [PRF.realExperiment, indcpaToPrfAdversary, indcpaExperimentPRF,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_query,
    ProbOracleComp.run_pure, pure_bind]

/-- In the ideal PRF experiment (uniform random function oracle), the single oracle query returns
a fresh uniform vector independent of `b`, so `indcpaToPrfAdversary` outputs a fair coin. -/
theorem eval_prf_idealExperiment_indcpa {State α : Type} {N p D : ℕ} [Fact p.Prime]
    (H : ZMod p → α) (k : Fin N)
    (corruptedData : {i : Fin N // i ≠ k} → (Fin D → ZMod p))
    (corruptedKeys : {i : Fin N // i ≠ k} → ObfKey p D)
    (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (adv : ProbIndCpaAdversary State α N p D k) :
    ProbComp.eval
      (PRF.idealExperiment (indcpaToPrfAdversary H k corruptedData corruptedKeys θ kc adv)) =
      PMF.uniformOfFintype Bool := by
  rw [PRF.eval_idealExperiment_eq_runWith_memoize]
  simp only [indcpaToPrfAdversary, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, ProbComp.eval_uniform,
    PMF.map_bind, PMF.bind_map, Function.comp_def, memoize_of_none _ _ [] rfl,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, PMF.pure_map]
  let idealGuess : PMF Bool :=
    (ProbComp.eval adv.choose).bind fun choice =>
      (PMF.uniformOfFintype (Fin D → ZMod p)).bind fun ok =>
        ProbComp.eval
          (adv.guess choice.2 (buildAdversaryView H k corruptedData corruptedKeys θ kc ok))
  have hrew :
      ((PMF.uniformOfFintype Bool).bind fun b =>
        (ProbComp.eval adv.choose).bind fun choice =>
          (PMF.uniformOfFintype (Fin D → ZMod p)).bind fun ok =>
            (ProbComp.eval (adv.guess choice.2
              (buildAdversaryView H k corruptedData corruptedKeys θ kc ok))).bind fun b' =>
                PMF.pure (b' == b)) =
      (PMF.uniformOfFintype Bool).bind fun b => idealGuess.map fun b' => (b' == b) := by
    congr 1
    funext b
    dsimp only [idealGuess]
    rw [PMF.map_bind]
    congr 1
    funext choice
    rw [PMF.map_bind]
    rfl
  rw [hrew, Game.uniform_bool_bind_map_beq_const]

/-- **Theorem 3 (Concrete PRF Reduction)** (`thm:indcpa`, `main.tex:413-436`): for any finite
keyed obfuscation family `F`, the CPPDD IND-CPA guessing advantage equals **exactly** the
1-query `Cslib.Crypto.PRF.advantage` of the explicit reduction `indcpaToPrfAdversary`. -/
theorem theorem_indcpa_prf_reduction {Key State α : Type} [Fintype Key] [Nonempty Key]
    {N p D : ℕ} [Fact p.Prime]
    (F : Key → (Fin D → ZMod p) → (Fin D → ZMod p))
    (H : ZMod p → α) (k : Fin N)
    (corruptedData : {i : Fin N // i ≠ k} → (Fin D → ZMod p))
    (corruptedKeys : {i : Fin N // i ≠ k} → ObfKey p D)
    (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (adv : ProbIndCpaAdversary State α N p D k) :
    Game.guessingAdvantage
      (ProbComp.eval (indcpaExperimentPRF F H k corruptedData corruptedKeys θ kc adv)) =
      PRF.advantage F (indcpaToPrfAdversary H k corruptedData corruptedKeys θ kc adv) := by
  rw [PRF.advantage, prf_realExperiment_indcpa_eq, eval_prf_idealExperiment_indcpa]

/-- **Theorem 3 (Asymptotic IND-CPA from Secure PRF)** (`thm:indcpa`, `main.tex:413-436`):
given a family of CPPDD setups and keyed obfuscation families `F n`, if `F` is a secure PRF
against an admissible PRF-adversary class `AdmissiblePRF` (in `Cslib.Crypto.Game.Indistinguishable`)
and the reduction preserves admissibility, then every admissible IND-CPA adversary has
`Cslib.Crypto.Negligible` guessing advantage. -/
theorem theorem_indcpa_of_secure_prf
    (Key State α : ℕ → Type) [∀ n, Fintype (Key n)] [∀ n, Nonempty (Key n)]
    (N p D : ℕ → ℕ) [∀ n, Fact (p n).Prime]
    (F : ∀ n, Key n → (Fin (D n) → ZMod (p n)) → (Fin (D n) → ZMod (p n)))
    (H : ∀ n, ZMod (p n) → α n) (k : ∀ n, Fin (N n))
    (corruptedData : ∀ n, {i : Fin (N n) // i ≠ k n} → (Fin (D n) → ZMod (p n)))
    (corruptedKeys : ∀ n, {i : Fin (N n) // i ≠ k n} → ObfKey (p n) (D n))
    (θ : ∀ n, Fin (N n) → OpCode) (kc : ∀ n, Fin (N n) → Fin (D n) → ZMod (p n))
    (AdmissiblePRF : (∀ n, PRF.Adversary (Fin (D n) → ZMod (p n)) (Fin (D n) → ZMod (p n))) → Prop)
    (hPRF : Game.Indistinguishable
      (fun B n => ProbComp.eval (PRF.realExperiment (F n) (B n)))
      (fun B n => ProbComp.eval (PRF.idealExperiment (B n)))
      AdmissiblePRF)
    (adv : ∀ n, ProbIndCpaAdversary (State n) (α n) (N n) (p n) (D n) (k n))
    (hadm : AdmissiblePRF fun n =>
      indcpaToPrfAdversary (H n) (k n) (corruptedData n) (corruptedKeys n) (θ n) (kc n) (adv n)) :
    Negligible (fun n =>
      Game.guessingAdvantage (ProbComp.eval
        (indcpaExperimentPRF (F n) (H n) (k n) (corruptedData n) (corruptedKeys n)
          (θ n) (kc n) (adv n)))) := by
  have hneg := hPRF (fun n =>
    indcpaToPrfAdversary (H n) (k n) (corruptedData n) (corruptedKeys n) (θ n) (kc n) (adv n)) hadm
  refine hneg.congr fun n => ?_
  exact (theorem_indcpa_prf_reduction (F n) (H n) (k n) (corruptedData n) (corruptedKeys n)
    (θ n) (kc n) (adv n)).symm

/-! ### Part D: Formalization Note on Section 5.1 (`main.tex:327`) Affine PRF Claim -/

/-- The affine family `F_{(λ, r)}(x) = λ · x + r` described in Section 5.1 (`main.tex:327`). -/
def affinePrfFamily (p D : ℕ) : ObfKey p D → (Fin D → ZMod p) → (Fin D → ZMod p) :=
  obfuscate

/-- On the single-query reduction `indcpaToPrfAdversary`, the affine family has exact PRF
advantage `0` (explaining why single-session IND-CPA holds unconditionally). -/
theorem affine_one_query_indcpa_prf_advantage_zero {State α : Type} {N p D : ℕ} [Fact p.Prime]
    (H : ZMod p → α) (k : Fin N)
    (corruptedData : {i : Fin N // i ≠ k} → (Fin D → ZMod p))
    (corruptedKeys : {i : Fin N // i ≠ k} → ObfKey p D)
    (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (adv : ProbIndCpaAdversary State α N p D k) :
    PRF.advantage (affinePrfFamily p D)
      (indcpaToPrfAdversary H k corruptedData corruptedKeys θ kc adv) = 0 := by
  rw [← theorem_indcpa_prf_reduction]
  let pmfAdv : IndCpaAdversary State α N p D k :=
    { choose := ProbComp.eval adv.choose
      guess := fun st v => ProbComp.eval (adv.guess st v) }
  have heq : ProbComp.eval (indcpaExperimentPRF (affinePrfFamily p D) H k corruptedData
      corruptedKeys θ kc adv) =
      indcpaGameAffine H k corruptedData corruptedKeys θ kc pmfAdv := by
    simp only [indcpaExperimentPRF, indcpaGameAffine, pmfAdv, affinePrfFamily,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    rw [PMF.bind_comm]
    congr 1
    funext b
    rw [PMF.bind_comm]
    congr 1
  rw [heq]
  exact (theorem_indcpa_affine H k corruptedData corruptedKeys θ kc pmfAdv).1

/-- Explicit 3-query `Cslib.Crypto.PRF.Adversary` querying the constant vectors `0, 1, 2` and
testing the affine colinearity identity `f(2) - f(0) = 2 · (f(1) - f(0))`. -/
def threeQueryAffineDistinguisher (p D : ℕ) :
    PRF.Adversary (Fin D → ZMod p) (Fin D → ZMod p) :=
  (do
    let y0 ← ProbOracleComp.query (spec := fun _ : Fin D → ZMod p => Fin D → ZMod p)
      (fun _ => (0 : ZMod p))
    let y1 ← ProbOracleComp.query (spec := fun _ : Fin D → ZMod p => Fin D → ZMod p)
      (fun _ => (1 : ZMod p))
    let y2 ← ProbOracleComp.query (spec := fun _ : Fin D → ZMod p => Fin D → ZMod p)
      (fun _ => (2 : ZMod p))
    pure (decide (y2 - y0 = fun d => (2 : ZMod p) * (y1 d - y0 d))) :
    ProbOracleComp (fun _ : Fin D → ZMod p => Fin D → ZMod p) Bool)

/-- Formalization note on Section 5.1 (`main.tex:327`): for every prime `p ≥ 3` and dimension
`D ≥ 1`, the affine family `F_{(λ, r)}(x) = λ · x + r` is **not** a secure multi-query PRF:
`threeQueryAffineDistinguisher` achieves exact distinguishing advantage `1 - p^(-D) ≥ 2/3`. -/
theorem affine_not_multiquery_prf_three_queries {p D : ℕ} [Fact p.Prime]
    (hp : 3 ≤ p) (hD : 1 ≤ D) :
    PRF.advantage (affinePrfFamily p D) (threeQueryAffineDistinguisher p D) =
      1 - ((p ^ D : ℕ) : ℝ≥0)⁻¹ ∧
      (2 : ℝ) / 3 ≤
        (PRF.advantage (affinePrfFamily p D) (threeQueryAffineDistinguisher p D) : ℝ) := by
  let x0 : Fin D → ZMod p := fun _ => 0
  let x1 : Fin D → ZMod p := fun _ => 1
  let x2 : Fin D → ZMod p := fun _ => 2
  have h10 : x1 ≠ x0 := by
    intro h
    have h0 := congrFun h ⟨0, by omega⟩
    exact one_ne_zero h0
  have h20 : x2 ≠ x0 := by
    intro h
    have h0 : (2 : ZMod p) = 0 := congrFun h ⟨0, by omega⟩
    have hv := congrArg ZMod.val h0
    have h2lt : 2 < p := by omega
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) from rfl, ZMod.val_natCast_of_lt h2lt,
      ZMod.val_zero] at hv
    omega
  have h21 : x2 ≠ x1 := by
    intro h
    have h0 : (2 : ZMod p) = 1 := congrFun h ⟨0, by omega⟩
    have hv := congrArg ZMod.val h0
    have h2lt : 2 < p := by omega
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) from rfl,
      ZMod.val_natCast_of_lt h2lt, ZMod.val_one p] at hv
    omega
  -- Step 1: Real experiment accepts with probability 1.
  have hreal : ProbComp.eval
      (PRF.realExperiment (affinePrfFamily p D) (threeQueryAffineDistinguisher p D)) =
      PMF.pure true := by
    simp only [PRF.realExperiment, threeQueryAffineDistinguisher, ProbOracleComp.run_bind,
      ProbOracleComp.run_query, ProbOracleComp.run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    have haff : ∀ key : ObfKey p D,
        decide (affinePrfFamily p D key x2 - affinePrfFamily p D key x0 =
          fun d => (2 : ZMod p) * (affinePrfFamily p D key x1 d -
            affinePrfFamily p D key x0 d)) = true := by
      intro key
      rw [decide_eq_true_eq]
      funext d
      simp only [Pi.sub_apply, affinePrfFamily, obfuscate_apply, x0, x1, x2]
      ring
    change (PMF.uniformOfFintype (ObfKey p D)).bind
      (fun key => PMF.pure (decide (affinePrfFamily p D key x2 - affinePrfFamily p D key x0 =
        fun d => (2 : ZMod p) * (affinePrfFamily p D key x1 d -
          affinePrfFamily p D key x0 d)))) = PMF.pure true
    simp_rw [haff]
    exact PMF.bind_const _ _
  -- Step 2: Ideal experiment accepts with probability `(p ^ D)⁻¹`.
  have hideal_true :
      ProbComp.eval (PRF.idealExperiment (threeQueryAffineDistinguisher p D)) true =
        ((p ^ D : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [PRF.eval_idealExperiment_eq_runWith_memoize]
    simp only [threeQueryAffineDistinguisher, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, memoize_of_none _ _ [] rfl,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map,
      PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_apply]
    have hstep0 : ∀ y0 : Fin D → ZMod p,
        ((memoize (fun _ => PMF.uniformOfFintype (Fin D → ZMod p)) x1 [(x0, y0)]).bind fun p1 =>
          (memoize (fun _ => PMF.uniformOfFintype (Fin D → ZMod p)) x2 p1.2).bind fun p2 =>
            PMF.pure (decide (p2.1 - y0 = fun d => (2 : ZMod p) * (p1.1 d - y0 d)))) true =
        ((p ^ D : ℕ) : ℝ≥0∞)⁻¹ := by
      intro y0
      have hl1 : ([(x0, y0)] : List ((Fin D → ZMod p) × (Fin D → ZMod p))).lookup x1 = none := by
        simp [List.lookup, beq_eq_false_iff_ne.mpr h10]
      rw [memoize_of_none _ _ _ hl1]
      simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
      rw [PMF.bind_apply]
      have hstep1 : ∀ y1 : Fin D → ZMod p,
          ((memoize (fun _ => PMF.uniformOfFintype (Fin D → ZMod p)) x2
            [(x1, y1), (x0, y0)]).bind fun p2 =>
            PMF.pure (decide (p2.1 - y0 = fun d => (2 : ZMod p) * (y1 d - y0 d)))) true =
          ((p ^ D : ℕ) : ℝ≥0∞)⁻¹ := by
        intro y1
        have hl2 : ([(x1, y1), (x0, y0)] : List ((Fin D → ZMod p) × (Fin D → ZMod p))).lookup x2 =
            none := by
          simp [List.lookup, beq_eq_false_iff_ne.mpr h21, beq_eq_false_iff_ne.mpr h20]
        rw [memoize_of_none _ _ _ hl2]
        simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
        let target : Fin D → ZMod p := fun d => y0 d + (2 : ZMod p) * (y1 d - y0 d)
        rw [PMF.bind_apply, tsum_eq_single target]
        · have heqT : decide (target - y0 = fun d => (2 : ZMod p) * (y1 d - y0 d)) = true := by
            rw [decide_eq_true_eq]
            funext d
            simp only [Pi.sub_apply, target]
            ring
          rw [heqT, PMF.pure_apply_self, mul_one, PMF.uniformOfFintype_apply, Fintype.card_pi]
          simp [Finset.prod_const, ZMod.card]
        · intro y2 hy2
          have hneT : decide (y2 - y0 = fun d => (2 : ZMod p) * (y1 d - y0 d)) = false := by
            rw [decide_eq_false_iff_not]
            intro h
            apply hy2
            funext d
            have hd := congrFun h d
            simp only [Pi.sub_apply] at hd
            simp only [target, ← hd]
            ring
          rw [hneT, PMF.pure_apply_of_ne _ _ (by decide), mul_zero]
      simp_rw [hstep1]
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    change ∑' y0, PMF.uniformOfFintype (Fin D → ZMod p) y0 *
      ((memoize (fun _ => PMF.uniformOfFintype (Fin D → ZMod p)) x1 [(x0, y0)]).bind fun p1 =>
        (memoize (fun _ => PMF.uniformOfFintype (Fin D → ZMod p)) x2 p1.2).bind fun p2 =>
          PMF.pure (decide (p2.1 - y0 = fun d => (2 : ZMod p) * (p1.1 d - y0 d)))) true = _
    simp_rw [hstep0]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  -- Step 3: Exact PRF advantage and lower bound `≥ 2/3`.
  have hideal_succ : Game.succProbability
      (ProbComp.eval (PRF.idealExperiment (threeQueryAffineDistinguisher p D))) =
      ((p ^ D : ℕ) : ℝ≥0)⁻¹ := by
    rw [Game.succProbability, hideal_true, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]
  have hadv : PRF.advantage (affinePrfFamily p D) (threeQueryAffineDistinguisher p D) =
      1 - ((p ^ D : ℕ) : ℝ≥0)⁻¹ := by
    rw [PRF.advantage, hreal, Game.advantage_pure_true_left, Game.failProbability_eq, hideal_succ]
  refine ⟨hadv, ?_⟩
  rw [hadv]
  have hpD_ge : (3 : ℕ) ≤ p ^ D := by
    calc (3 : ℕ) ≤ p := hp
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ D := Nat.pow_le_pow_right (by omega) hD
  have hinv_le_nn : ((p ^ D : ℕ) : ℝ≥0)⁻¹ ≤ 1 := by
    have h1 : (1 : ℝ≥0) ≤ ((p ^ D : ℕ) : ℝ≥0) := by
      exact_mod_cast (show 1 ≤ p ^ D by omega)
    exact inv_le_one_of_one_le₀ h1
  rw [NNReal.coe_sub hinv_le_nn, NNReal.coe_one, NNReal.coe_inv, NNReal.coe_natCast]
  have hinv_le_third : ((p ^ D : ℕ) : ℝ)⁻¹ ≤ (1 : ℝ) / 3 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast hpD_ge)
  linarith

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witness for Theorem 3 -/

/-- Unconditional non-degenerate witness for `theorem_indcpa_affine`,
`theorem_indcpa_prf_reduction`, and `affine_not_multiquery_prf_three_queries`
(`p = 7, N = 3, D = 2, κ = 8`). -/
theorem indcpa_nonvacuity :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∃ (H : ZMod 7 → BitVec 8) (k : Fin 3)
      (corruptedData : {i : Fin 3 // i ≠ k} → (Fin 2 → ZMod 7))
      (corruptedKeys : {i : Fin 3 // i ≠ k} → ObfKey 7 2)
      (θ : Fin 3 → OpCode) (kc : Fin 3 → Fin 2 → ZMod 7)
      (adv : ProbIndCpaAdversary Unit (BitVec 8) 3 7 2 k),
      ConsensusKeysInvertible θ kc ∧
      Game.guessingAdvantage
        (ProbComp.eval (indcpaExperimentPRF (affinePrfFamily 7 2) H k
          corruptedData corruptedKeys θ kc adv)) = 0 ∧
      PRF.advantage (affinePrfFamily 7 2)
        (indcpaToPrfAdversary H k corruptedData corruptedKeys θ kc adv) = 0 ∧
      (2 : ℝ) / 3 ≤
        (PRF.advantage (affinePrfFamily 7 2) (threeQueryAffineDistinguisher 7 2) : ℝ) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let H : ZMod 7 → BitVec 8 := fun x => BitVec.ofNat 8 x.val
  let k : Fin 3 := ⟨1, by decide⟩
  let corruptedData : {i : Fin 3 // i ≠ k} → (Fin 2 → ZMod 7) := fun _ => ![1, 2]
  let u3 : (ZMod 7)ˣ := Units.mkOfMulEqOne 3 5 (by decide)
  let corruptedKeys : {i : Fin 3 // i ≠ k} → ObfKey 7 2 := fun _ => ⟨u3, ![1, 1]⟩
  let θ : Fin 3 → OpCode := ![.add, .mul, .sub]
  let kc : Fin 3 → Fin 2 → ZMod 7 := ![![2, 3], ![4, 5], ![1, 6]]
  let adv : ProbIndCpaAdversary Unit (BitVec 8) 3 7 2 k :=
    { choose := pure ((![1, 2], ![3, 4]), ())
      guess := fun _ view => pure (decide (view.consensusLocked 0 = 0)) }
  have hinv : ConsensusKeysInvertible θ kc := by
    rw [consensusKeysInvertible_iff]
    intro i
    rw [vecOpInvertible_iff]
    intro d
    rw [opInvertible_iff]
    fin_cases i <;> fin_cases d <;> decide
  have h1 := affine_one_query_indcpa_prf_advantage_zero H k corruptedData corruptedKeys θ kc adv
  have hred := theorem_indcpa_prf_reduction (affinePrfFamily 7 2) H k
    corruptedData corruptedKeys θ kc adv
  have h3 := (affine_not_multiquery_prf_three_queries (p := 7) (D := 2) (by decide) (by decide)).2
  exact ⟨H, k, corruptedData, corruptedKeys, θ, kc, adv, hinv, hred.trans h1, h1, h3⟩

end Papers.arxiv_2601_00418
