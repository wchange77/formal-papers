module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidong Guo, Tyler Kann, Teodora Baluta,
   Matthieu R. Bloch, "Covert Multi-bit LLM Watermarking: An Information Theory and Coding
   Approach", arXiv:2605.16709 (v1), https://arxiv.org/abs/2605.16709. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16709.Model
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.ZMod.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Polar Code Construction, Modified Successive Cancellation, and Decoders

Formalization of the finite-blocklength polar code construction for covert multi-bit LLM
watermarking from `Twocolumn.tex` (Section IV-B, `eq:polar set`, `eq:SCrule_modified`,
`eq:Decoder`, and one-time-pad masking). All results in this module are proved under standard
Lean axioms.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Kronecker NNReal
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2605_16709

/-! ### 1. Polarization matrix and polar transform bijection -/

section PolarMatrix

/-- Base polarization matrix `G = [[1, 0], [1, 1]]` over `ZMod 2`. -/
def polarBaseMatrix : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 0 else 1
/-- Pointwise evaluation of `polarBaseMatrix`. -/
@[simp, grind =] theorem polarBaseMatrix_apply (i j : Fin 2) :
    polarBaseMatrix i j = if i = 0 ∧ j = 1 then 0 else 1 := by rfl
/-- Over `ZMod 2`, the base polarization matrix `G` is self-inverse: `G * G = 1`. -/
theorem polarBaseMatrix_mul_self : polarBaseMatrix * polarBaseMatrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_two, polarBaseMatrix_apply, Matrix.one_apply]
     decide)

/-- Indexing equivalence identifying `Fin 2 × Fin (2 ^ p)` with `Fin (2 ^ (p + 1))`. -/
def polarIndexEquiv (p : ℕ) : Fin 2 × Fin (2 ^ p) ≃ Fin (2 ^ (p + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ' 2 p).symm)
/-- Pointwise evaluation of `polarIndexEquiv`. -/
@[simp] theorem polarIndexEquiv_apply (p : ℕ) (x : Fin 2 × Fin (2 ^ p)) :
    polarIndexEquiv p x = finCongr (pow_succ' 2 p).symm (finProdFinEquiv x) := by rfl

/-- The `p`-th order Kronecker power polarization matrix `G^{⊗ p}` over `ZMod 2`. -/
def polarMatrix : (p : ℕ) → Matrix (Fin (2 ^ p)) (Fin (2 ^ p)) (ZMod 2)
  | 0 => 1
  | p + 1 => Matrix.reindex (polarIndexEquiv p) (polarIndexEquiv p)
      (polarBaseMatrix ⊗ₖ polarMatrix p)
/-- Base case `G^{⊗ 0} = 1`. -/
@[simp] theorem polarMatrix_zero : polarMatrix 0 = 1 := by rfl
/-- Recursive Kronecker step `G^{⊗ (p + 1)} = G ⊗ G^{⊗ p}` up to index equivalence. -/
theorem polarMatrix_succ (p : ℕ) : polarMatrix (p + 1) =
    Matrix.reindex (polarIndexEquiv p) (polarIndexEquiv p)
      (polarBaseMatrix ⊗ₖ polarMatrix p) := by rfl
/-- Every polarization matrix `G^{⊗ p}` over `ZMod 2` is self-inverse. -/
theorem polarMatrix_mul_self (p : ℕ) : polarMatrix p * polarMatrix p = 1 := by
  induction p with
  | zero => simp [polarMatrix_zero]
  | succ p ih =>
    rw [polarMatrix_succ, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      ← Matrix.mul_kronecker_mul, polarBaseMatrix_mul_self, ih, Matrix.one_kronecker_one]
    ext i j; simp [Matrix.one_apply]

/-- Polar transform `v ↦ v G^{⊗ p}` on length-`2 ^ p` binary vectors. -/
def polarTransform (p : ℕ) (v : Fin (2 ^ p) → ZMod 2) : Fin (2 ^ p) → ZMod 2 :=
  Matrix.vecMul v (polarMatrix p)
/-- Definitional unfolding of `polarTransform`. -/
lemma polarTransform_def (p : ℕ) (v : Fin (2 ^ p) → ZMod 2) :
    polarTransform p v = Matrix.vecMul v (polarMatrix p) := by rfl
/-- Pointwise evaluation of `polarTransform`. -/
@[simp, grind =] theorem polarTransform_apply (p : ℕ) (v : Fin (2 ^ p) → ZMod 2)
    (j : Fin (2 ^ p)) : polarTransform p v j = ∑ i : Fin (2 ^ p), v i * polarMatrix p i j := by
  rw [polarTransform_def, Matrix.vecMul, dotProduct]
/-- The polar transform is an involution over `ZMod 2`: `(v G^{⊗ p}) G^{⊗ p} = v`. -/
theorem polarTransform_involutive (p : ℕ) : Function.Involutive (polarTransform p) := fun v ↦ by
  rw [polarTransform_def, polarTransform_def, Matrix.vecMul_vecMul, polarMatrix_mul_self,
    Matrix.vecMul_one]

/-- Self-inverse bijection `polarTransformEquiv` realizing `v ↔ v G^{⊗ p}`. -/
def polarTransformEquiv (p : ℕ) : (Fin (2 ^ p) → ZMod 2) ≃ (Fin (2 ^ p) → ZMod 2) :=
  (polarTransform_involutive p).toPerm
/-- Forward evaluation of `polarTransformEquiv`. -/
@[simp] theorem polarTransformEquiv_apply (p : ℕ) (v : Fin (2 ^ p) → ZMod 2) :
    polarTransformEquiv p v = polarTransform p v := by rfl
/-- Inverse evaluation of `polarTransformEquiv`. -/
@[simp] theorem polarTransformEquiv_symm_apply (p : ℕ) (u : Fin (2 ^ p) → ZMod 2) :
    (polarTransformEquiv p).symm u = polarTransform p u := by rfl
/-- Law transformation under the polar transform bijection: `P(U = u) = P(V = u G^{⊗ p})`. -/
theorem polarTransform_pushforward_pmf (p : ℕ) (pU : PMF (Fin (2 ^ p) → ZMod 2))
    (u : Fin (2 ^ p) → ZMod 2) : (pU.map (polarTransform p)) u = pU (polarTransform p u) := by
  classical
  rw [PMF.map_apply, ← (polarTransformEquiv p).tsum_eq]; simp [polarTransform_involutive p _]

/-- Pushforward of a block joint law `P_{U^L X^L S^L}` under `V^L = U^L G^{⊗ p}`. -/
def blockPolarJointPMF {p : ℕ} {X S : Type*}
    (pUXS : PMF ((Fin (2 ^ p) → ZMod 2) × (Fin (2 ^ p) → X) × (Fin (2 ^ p) → S))) :
    PMF ((Fin (2 ^ p) → ZMod 2) × (Fin (2 ^ p) → X) × (Fin (2 ^ p) → S)) :=
  pUXS.map fun z ↦ (polarTransform p z.1, z.2)
/-- Definitional unfolding of `blockPolarJointPMF`. -/
lemma blockPolarJointPMF_def {p : ℕ} {X S : Type*}
    (pUXS : PMF ((Fin (2 ^ p) → ZMod 2) × (Fin (2 ^ p) → X) × (Fin (2 ^ p) → S))) :
    blockPolarJointPMF pUXS = pUXS.map fun z ↦ (polarTransform p z.1, z.2) := by rfl
/-- Pointwise evaluation of `blockPolarJointPMF`: `P(V = v, X, S) = P(U = v G^{⊗ p}, X, S)`. -/
@[simp, grind =] theorem blockPolarJointPMF_apply {p : ℕ} {X S : Type*}
    (pUXS : PMF ((Fin (2 ^ p) → ZMod 2) × (Fin (2 ^ p) → X) × (Fin (2 ^ p) → S)))
    (v : Fin (2 ^ p) → ZMod 2) (x : Fin (2 ^ p) → X) (s : Fin (2 ^ p) → S) :
    blockPolarJointPMF pUXS (v, x, s) = pUXS (polarTransform p v, x, s) := by
  classical
  rw [blockPolarJointPMF_def, PMF.map_apply, ← (Equiv.prodCongr (polarTransformEquiv p)
    (Equiv.refl ((Fin (2 ^ p) → X) × (Fin (2 ^ p) → S)))).tsum_eq]
  simp [polarTransform_involutive p _, eq_comm]

/-- Equivalence converting `Bool` to `ZMod 2`. -/
def boolToZMod2Equiv : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0; invFun z := decide (z = 1)
  left_inv b := by cases b <;> rfl
  right_inv z := by fin_cases z <;> rfl
/-- Forward evaluation of `boolToZMod2Equiv` at `false`. -/
@[simp] theorem boolToZMod2Equiv_false : boolToZMod2Equiv false = 0 := by rfl
/-- Forward evaluation of `boolToZMod2Equiv` at `true`. -/
@[simp] theorem boolToZMod2Equiv_true : boolToZMod2Equiv true = 1 := by rfl

end PolarMatrix

/-! ### 2. Polar index sets and bit conditional entropies -/

section PolarSets

private lemma log_two_pos' : 0 < Real.log 2 := Real.log_pos (by norm_num)
private lemma measurableSpace_eq_top_of_finite {α : Type*} [Finite α]
    (m : MeasurableSpace α) [hm : @MeasurableSingletonClass α m] : m = ⊤ :=
  le_antisymm le_top fun s _ ↦ @Set.Finite.measurableSet α m hm s (Set.toFinite s)
private lemma condEntropyRVReal_bit_le_one {Ω Y : Type*} [MeasurableSpace Ω] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (P : Measure Ω) [IsProbabilityMeasure P]
    {U : Ω → ZMod 2} {V : Ω → Y} (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyRVReal U V P / Real.log 2 ≤ 1 := by
  rw [div_le_one log_two_pos']
  refine (condEntropyRVReal_le_shannonEntropyRVReal hU hV).trans ?_
  rw [shannonEntropyRVReal_def]; simpa [ZMod.card] using shannonEntropyReal_le_log_card (P.map U)

variable {p : ℕ} {X S : Type*}

section StatePolarSets
variable [Fintype S]
  (pVSX : PMF ((Fin (2 ^ p) → ZMod 2) × (Fin (2 ^ p) → X) × (Fin (2 ^ p) → S)))

/-- Base-2 conditional entropy `H_2(V_i | V^{i-1}, S^L)` of bit `i` given prefix and state. -/
def bitCondEntropyGivenState (i : Fin (2 ^ p)) : ℝ :=
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace S := ⊤
  condEntropyRVReal (fun z ↦ z.1 i)
    (fun z ↦ (fun j : Fin i.1 ↦ z.1 ⟨j.1, j.2.trans i.2⟩, z.2.2)) pVSX.toMeasure / Real.log 2
/-- Definitional unfolding of `bitCondEntropyGivenState`. -/
lemma bitCondEntropyGivenState_def (i : Fin (2 ^ p)) : bitCondEntropyGivenState pVSX i =
    let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace S := ⊤
    condEntropyRVReal (fun z ↦ z.1 i) (fun z ↦ (fun j : Fin i.1 ↦ z.1 ⟨j.1, j.2.trans i.2⟩,
      z.2.2)) pVSX.toMeasure / Real.log 2 := by rfl
/-- High-entropy encoder index set `H_enc = {i | 1 - Tε < H_2(V_i | V^{i-1}, S^L)}`. -/
def polarHighEnc (Tε : ℝ) : Finset (Fin (2 ^ p)) :=
  Finset.univ.filter fun i ↦ 1 - Tε < bitCondEntropyGivenState pVSX i
/-- Membership characterization for `polarHighEnc`. -/
@[simp] theorem mem_polarHighEnc_iff (Tε : ℝ) (i : Fin (2 ^ p)) :
    i ∈ polarHighEnc pVSX Tε ↔ 1 - Tε < bitCondEntropyGivenState pVSX i := by
  simp [polarHighEnc]
/-- Low-entropy encoder index set `L_enc = {i | H_2(V_i | V^{i-1}, S^L) ≤ 1 - Tε}`. -/
def polarLowEnc (Tε : ℝ) : Finset (Fin (2 ^ p)) :=
  Finset.univ.filter fun i ↦ bitCondEntropyGivenState pVSX i ≤ 1 - Tε
/-- Membership characterization for `polarLowEnc`. -/
@[simp] theorem mem_polarLowEnc_iff (Tε : ℝ) (i : Fin (2 ^ p)) :
    i ∈ polarLowEnc pVSX Tε ↔ bitCondEntropyGivenState pVSX i ≤ 1 - Tε := by
  simp [polarLowEnc]
/-- `polarHighEnc` and `polarLowEnc` are disjoint. -/
theorem disjoint_polarHighEnc_polarLowEnc (Tε : ℝ) :
    Disjoint (polarHighEnc pVSX Tε) (polarLowEnc pVSX Tε) :=
  Finset.disjoint_left.2 fun _ hi hlo ↦ by
    simp only [mem_polarHighEnc_iff, mem_polarLowEnc_iff] at hi hlo; linarith
/-- `polarHighEnc` and `polarLowEnc` partition `Fin (2 ^ p)`. -/
theorem polarHighEnc_union_polarLowEnc (Tε : ℝ) :
    polarHighEnc pVSX Tε ∪ polarLowEnc pVSX Tε = Finset.univ := by
  ext i; simp only [Finset.mem_union, mem_polarHighEnc_iff, mem_polarLowEnc_iff,
    Finset.mem_univ, iff_true]; exact lt_or_ge _ _
/-- `polarLowEnc` is the complement of `polarHighEnc`. -/
theorem polarLowEnc_eq_sdiff (Tε : ℝ) :
    polarLowEnc pVSX Tε = Finset.univ \ polarHighEnc pVSX Tε := by ext i; simp [not_lt]
/-- Nonnegativity of `bitCondEntropyGivenState`. -/
theorem bitCondEntropyGivenState_nonneg (i : Fin (2 ^ p)) :
    0 ≤ bitCondEntropyGivenState pVSX i := by
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace S := ⊤
  exact div_nonneg (condEntropyRVReal_nonneg _ _ _) log_two_pos'.le
end StatePolarSets

section TokenPolarSets
variable [Fintype X]
  (pVSX : PMF ((Fin (2 ^ p) → ZMod 2) × (Fin (2 ^ p) → X) × (Fin (2 ^ p) → S)))

/-- Base-2 conditional entropy `H_2(V_i | V^{i-1}, X^L)` of bit `i` given prefix and tokens. -/
def bitCondEntropyGivenToken (i : Fin (2 ^ p)) : ℝ :=
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace S := ⊤
  condEntropyRVReal (fun z ↦ z.1 i)
    (fun z ↦ (fun j : Fin i.1 ↦ z.1 ⟨j.1, j.2.trans i.2⟩, z.2.1)) pVSX.toMeasure / Real.log 2
/-- Definitional unfolding of `bitCondEntropyGivenToken`. -/
lemma bitCondEntropyGivenToken_def (i : Fin (2 ^ p)) : bitCondEntropyGivenToken pVSX i =
    let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace S := ⊤
    condEntropyRVReal (fun z ↦ z.1 i) (fun z ↦ (fun j : Fin i.1 ↦ z.1 ⟨j.1, j.2.trans i.2⟩,
      z.2.1)) pVSX.toMeasure / Real.log 2 := by rfl
/-- High-entropy decoder index set `H_dec = {i | Tδ ≤ H_2(V_i | V^{i-1}, X^L)}`. -/
def polarHighDec (Tδ : ℝ) : Finset (Fin (2 ^ p)) :=
  Finset.univ.filter fun i ↦ Tδ ≤ bitCondEntropyGivenToken pVSX i
/-- Membership characterization for `polarHighDec`. -/
@[simp] theorem mem_polarHighDec_iff (Tδ : ℝ) (i : Fin (2 ^ p)) :
    i ∈ polarHighDec pVSX Tδ ↔ Tδ ≤ bitCondEntropyGivenToken pVSX i := by simp [polarHighDec]
/-- Low-entropy decoder index set `L_dec = {i | H_2(V_i | V^{i-1}, X^L) < Tδ}`. -/
def polarLowDec (Tδ : ℝ) : Finset (Fin (2 ^ p)) :=
  Finset.univ.filter fun i ↦ bitCondEntropyGivenToken pVSX i < Tδ
/-- Membership characterization for `polarLowDec`. -/
@[simp] theorem mem_polarLowDec_iff (Tδ : ℝ) (i : Fin (2 ^ p)) :
    i ∈ polarLowDec pVSX Tδ ↔ bitCondEntropyGivenToken pVSX i < Tδ := by simp [polarLowDec]
/-- `polarHighDec` and `polarLowDec` are disjoint. -/
theorem disjoint_polarHighDec_polarLowDec (Tδ : ℝ) :
    Disjoint (polarHighDec pVSX Tδ) (polarLowDec pVSX Tδ) :=
  Finset.disjoint_left.2 fun _ hi hlo ↦ by
    simp only [mem_polarHighDec_iff, mem_polarLowDec_iff] at hi hlo; linarith
/-- `polarHighDec` and `polarLowDec` partition `Fin (2 ^ p)`. -/
theorem polarHighDec_union_polarLowDec (Tδ : ℝ) :
    polarHighDec pVSX Tδ ∪ polarLowDec pVSX Tδ = Finset.univ := by
  ext i; simp only [Finset.mem_union, mem_polarHighDec_iff, mem_polarLowDec_iff,
    Finset.mem_univ, iff_true]; exact le_or_gt _ _
/-- `polarLowDec` is the complement of `polarHighDec`. -/
theorem polarLowDec_eq_sdiff (Tδ : ℝ) :
    polarLowDec pVSX Tδ = Finset.univ \ polarHighDec pVSX Tδ := by ext i; simp [not_le]
/-- Nonnegativity of `bitCondEntropyGivenToken`. -/
theorem bitCondEntropyGivenToken_nonneg (i : Fin (2 ^ p)) :
    0 ≤ bitCondEntropyGivenToken pVSX i := by
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace S := ⊤
  exact div_nonneg (condEntropyRVReal_nonneg _ _ _) log_two_pos'.le
end TokenPolarSets

/-- Polar message index set `M = H_enc ∩ L_dec`. -/
def polarMsgSet [Fintype X] [Fintype S]
    (pVSX : PMF ((Fin (2 ^ p) → ZMod 2) × (Fin (2 ^ p) → X) × (Fin (2 ^ p) → S)))
    (Tε Tδ : ℝ) : Finset (Fin (2 ^ p)) := polarHighEnc pVSX Tε ∩ polarLowDec pVSX Tδ
/-- Definitional unfolding of `polarMsgSet`. -/
lemma polarMsgSet_def [Fintype X] [Fintype S]
    (pVSX : PMF ((Fin (2 ^ p) → ZMod 2) × (Fin (2 ^ p) → X) × (Fin (2 ^ p) → S))) (Tε Tδ : ℝ) :
    polarMsgSet pVSX Tε Tδ = polarHighEnc pVSX Tε ∩ polarLowDec pVSX Tδ := by rfl
/-- Membership characterization for `polarMsgSet`. -/
@[simp] theorem mem_polarMsgSet_iff [Fintype X] [Fintype S]
    (pVSX : PMF ((Fin (2 ^ p) → ZMod 2) × (Fin (2 ^ p) → X) × (Fin (2 ^ p) → S))) (Tε Tδ : ℝ)
    (i : Fin (2 ^ p)) : i ∈ polarMsgSet pVSX Tε Tδ ↔
      1 - Tε < bitCondEntropyGivenState pVSX i ∧ bitCondEntropyGivenToken pVSX i < Tδ := by
  simp [polarMsgSet_def]

/-- Compatibility of `bitCondEntropyGivenState` with discrete `MeasurableSpace` instances. -/
theorem bitCondEntropyGivenState_eq_condEntropyRVReal [Finite X] [Fintype S]
    [mX : MeasurableSpace X] [MeasurableSingletonClass X]
    [mS : MeasurableSpace S] [MeasurableSingletonClass S]
    (pVSX : PMF ((Fin (2 ^ p) → ZMod 2) × (Fin (2 ^ p) → X) × (Fin (2 ^ p) → S)))
    (i : Fin (2 ^ p)) : bitCondEntropyGivenState pVSX i =
      condEntropyRVReal (fun z ↦ z.1 i) (fun z ↦ (fun j : Fin i.1 ↦ z.1 ⟨j.1, j.2.trans i.2⟩,
        z.2.2)) pVSX.toMeasure / Real.log 2 := by
  obtain rfl := measurableSpace_eq_top_of_finite mX
  obtain rfl := measurableSpace_eq_top_of_finite mS; rfl
/-- Compatibility of `bitCondEntropyGivenToken` with discrete `MeasurableSpace` instances. -/
theorem bitCondEntropyGivenToken_eq_condEntropyRVReal [Fintype X] [Finite S]
    [mX : MeasurableSpace X] [MeasurableSingletonClass X]
    [mS : MeasurableSpace S] [MeasurableSingletonClass S]
    (pVSX : PMF ((Fin (2 ^ p) → ZMod 2) × (Fin (2 ^ p) → X) × (Fin (2 ^ p) → S)))
    (i : Fin (2 ^ p)) : bitCondEntropyGivenToken pVSX i =
      condEntropyRVReal (fun z ↦ z.1 i) (fun z ↦ (fun j : Fin i.1 ↦ z.1 ⟨j.1, j.2.trans i.2⟩,
        z.2.1)) pVSX.toMeasure / Real.log 2 := by
  obtain rfl := measurableSpace_eq_top_of_finite mX
  obtain rfl := measurableSpace_eq_top_of_finite mS; rfl

/-- Upper bound `H_2(V_i | V^{i-1}, S^L) ≤ 1 = log_2 2`. -/
theorem bitCondEntropyGivenState_le_one [Finite X] [Fintype S]
    (pVSX : PMF ((Fin (2 ^ p) → ZMod 2) × (Fin (2 ^ p) → X) × (Fin (2 ^ p) → S)))
    (i : Fin (2 ^ p)) : bitCondEntropyGivenState pVSX i ≤ 1 := by
  let _ : MeasurableSpace X := ⊤; have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace S := ⊤; have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  exact condEntropyRVReal_bit_le_one pVSX.toMeasure
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
/-- Upper bound `H_2(V_i | V^{i-1}, X^L) ≤ 1 = log_2 2`. -/
theorem bitCondEntropyGivenToken_le_one [Fintype X] [Finite S]
    (pVSX : PMF ((Fin (2 ^ p) → ZMod 2) × (Fin (2 ^ p) → X) × (Fin (2 ^ p) → S)))
    (i : Fin (2 ^ p)) : bitCondEntropyGivenToken pVSX i ≤ 1 := by
  let _ : MeasurableSpace X := ⊤; have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace S := ⊤; have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  exact condEntropyRVReal_bit_le_one pVSX.toMeasure
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable

private lemma condEntropyRVReal_seq_chain {Ω Y : Type*} [MeasurableSpace Ω] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (P : Measure Ω) [IsProbabilityMeasure P]
    {L : ℕ} (V : Ω → Fin L → ZMod 2) (Yrv : Ω → Y)
    (hV : AEMeasurable V P) (hY : AEMeasurable Yrv P) :
    ∑ i : Fin L, condEntropyRVReal (fun ω ↦ V ω i)
        (fun ω ↦ (fun j : Fin i.1 ↦ V ω ⟨j.1, j.2.trans i.2⟩, Yrv ω)) P =
      condEntropyRVReal V Yrv P := by
  induction L with
  | zero =>
    obtain rfl : V = fun _ ↦ Fin.elim0 := funext fun _ ↦ funext fun j ↦ Fin.elim0 j
    simp [condEntropyRVReal_const_left _ hY]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    let V0 : Ω → Fin n → ZMod 2 := fun ω j ↦ V ω j.castSucc
    have hV0 : AEMeasurable V0 P :=
      AEMeasurable.of_eval fun j ↦ (measurable_pi_apply j.castSucc).comp_aemeasurable hV
    have hVn : AEMeasurable (fun ω ↦ V ω (Fin.last n)) P :=
      (measurable_pi_apply (Fin.last n)).comp_aemeasurable hV
    let e : (ZMod 2 × (Fin n → ZMod 2)) ≃ᵐ (Fin (n + 1) → ZMod 2) :=
      { toFun := fun ⟨b, f⟩ ↦ Fin.snoc f b, invFun := fun g ↦ (g (Fin.last n), Fin.init g),
        left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp, right_inv := Fin.snoc_init_self,
        measurable_toFun := Measurable.of_discrete, measurable_invFun := Measurable.of_discrete }
    have hcomp : V = e ∘ fun ω ↦ (V ω (Fin.last n), V0 ω) := funext fun ω ↦ funext fun j ↦
      Fin.lastCases (by simp [e]) (fun k ↦ by simp [e, V0]) j
    have hR : condEntropyRVReal V Yrv P = condEntropyRVReal V0 Yrv P +
        condEntropyRVReal (fun ω ↦ V ω (Fin.last n)) (fun ω ↦ (V0 ω, Yrv ω)) P := by
      conv_lhs => rw [hcomp]
      rw [condEntropyRVReal_comp_equiv_left e (hVn.prodMk hV0) hY,
        condEntropyRVReal_prod_left hVn hV0 hY]
    exact (congrArg (· + _) (ih V0 hV0)).trans hR.symm

/-- Chain rule sum for `bitCondEntropyGivenState`. -/
theorem sum_bitCondEntropyGivenState [Finite X] [Fintype S]
    [mX : MeasurableSpace X] [MeasurableSingletonClass X]
    [mS : MeasurableSpace S] [MeasurableSingletonClass S]
    (pVSX : PMF ((Fin (2 ^ p) → ZMod 2) × (Fin (2 ^ p) → X) × (Fin (2 ^ p) → S))) :
    ∑ i : Fin (2 ^ p), bitCondEntropyGivenState pVSX i =
      condEntropyRVReal (fun z ↦ z.1) (fun z ↦ z.2.2) pVSX.toMeasure / Real.log 2 := by
  simp_rw [bitCondEntropyGivenState_eq_condEntropyRVReal, ← Finset.sum_div]
  rw [condEntropyRVReal_seq_chain pVSX.toMeasure (fun z ↦ z.1) (fun z ↦ z.2.2)
    measurable_fst.aemeasurable (measurable_snd.comp measurable_snd).aemeasurable]
/-- Chain rule sum for `bitCondEntropyGivenToken`. -/
theorem sum_bitCondEntropyGivenToken [Fintype X] [Finite S]
    [mX : MeasurableSpace X] [MeasurableSingletonClass X]
    [mS : MeasurableSpace S] [MeasurableSingletonClass S]
    (pVSX : PMF ((Fin (2 ^ p) → ZMod 2) × (Fin (2 ^ p) → X) × (Fin (2 ^ p) → S))) :
    ∑ i : Fin (2 ^ p), bitCondEntropyGivenToken pVSX i =
      condEntropyRVReal (fun z ↦ z.1) (fun z ↦ z.2.1) pVSX.toMeasure / Real.log 2 := by
  simp_rw [bitCondEntropyGivenToken_eq_condEntropyRVReal, ← Finset.sum_div]
  rw [condEntropyRVReal_seq_chain pVSX.toMeasure (fun z ↦ z.1) (fun z ↦ z.2.1)
    measurable_fst.aemeasurable (measurable_fst.comp measurable_snd).aemeasurable]

end PolarSets

private lemma fiberCond_map_apply_eq {α β γ : Type*} (p : PMF α) (f : α → β) (g : α → γ)
    (b : β) (hb : p.map f b ≠ 0) (c : γ) (a₀ : α) (ha₀f : f a₀ = b) (ha₀g : g a₀ = c)
    (huniq : ∀ a, f a = b → g a = c → a = a₀) :
    ((p.fiberCond f b hb).map g) c = p a₀ * (p.map f b)⁻¹ := by
  classical
  rw [PMF.map_apply, tsum_eq_single a₀]
  · simp [PMF.fiberCond_apply, ha₀f, ha₀g]
  · intro a hne; split_ifs with hg
    · simp only [PMF.fiberCond_apply, Set.indicator_apply, Set.mem_preimage,
        Set.mem_singleton_iff]; split_ifs with hf
      · exact absurd (huniq a hf hg.symm) hne
      · simp
    · rfl

/-! ### 3. Modified successive cancellation rule and conditional sampling equivalence -/

section ModifiedSC

variable {L : ℕ} {S_L : Type*}

/-- Restricted pre-transform set `V^* = {V ∈ F_2^L : V_M = m}` matching `Twocolumn.tex:392`. -/
def restrictedPreTransformSet (M : Finset (Fin L)) (m : M → ZMod 2) : Set (Fin L → ZMod 2) :=
  {v | ∀ i (hi : i ∈ M), v i = m ⟨i, hi⟩}
/-- Membership characterization for `restrictedPreTransformSet`. -/
@[simp, grind =] theorem mem_restrictedPreTransformSet_iff (M : Finset (Fin L)) (m : M → ZMod 2)
    (v : Fin L → ZMod 2) :
    v ∈ restrictedPreTransformSet M m ↔ ∀ i (hi : i ∈ M), v i = m ⟨i, hi⟩ := by rfl
/-- Constructive decidability of membership in `restrictedPreTransformSet`. -/
instance instDecidableMemRestrictedPreTransformSet (M : Finset (Fin L)) (m : M → ZMod 2)
    (v : Fin L → ZMod 2) : Decidable (v ∈ restrictedPreTransformSet M m) :=
  decidable_of_iff (∀ i : M, v i.1 = m i) ((mem_restrictedPreTransformSet_iff M m v).trans
    ⟨fun h (i : M) ↦ h i.1 i.2, fun h i hi ↦ h ⟨i, hi⟩⟩).symm

section RestrictedMassAndCond
variable (pVS : PMF ((Fin L → ZMod 2) × S_L)) (M : Finset (Fin L)) (m : M → ZMod 2) (sSeq : S_L)

/-- Unnormalized probability mass of `V^*` conditioned on `S^L = sSeq`. -/
def restrictedTotalMass : ℝ≥0∞ :=
  ∑ v : Fin L → ZMod 2, if v ∈ restrictedPreTransformSet M m then pVS (v, sSeq) else 0
/-- Definitional unfolding of `restrictedTotalMass`. -/
lemma restrictedTotalMass_def : restrictedTotalMass pVS M m sSeq =
    ∑ v : Fin L → ZMod 2, if v ∈ restrictedPreTransformSet M m then pVS (v, sSeq) else 0 := by rfl

private lemma restrictedTotalMass_le_one : restrictedTotalMass pVS M m sSeq ≤ 1 := by
  calc restrictedTotalMass pVS M m sSeq
      ≤ ∑ v : Fin L → ZMod 2, pVS (v, sSeq) := Finset.sum_le_sum fun v _ ↦ by split_ifs <;> simp
    _ = (pVS.map Prod.snd) sSeq := by
        rw [PMF.map_apply, tsum_prod', tsum_fintype]
        refine Finset.sum_congr rfl fun v _ ↦ by
          rw [tsum_eq_single sSeq fun s' hs' ↦ by simp [Ne.symm hs']]; simp
    _ ≤ 1 := (pVS.map Prod.snd).coe_le_one sSeq
private lemma restrictedTotalMass_ne_top : restrictedTotalMass pVS M m sSeq ≠ ⊤ :=
  (lt_of_le_of_lt (restrictedTotalMass_le_one pVS M m sSeq) ENNReal.one_lt_top).ne
private lemma restrictedTotalMass_ne_zero
    (hpos : ∃ v ∈ restrictedPreTransformSet M m, pVS (v, sSeq) ≠ 0) :
    restrictedTotalMass pVS M m sSeq ≠ 0 := by
  rcases hpos with ⟨v, hv, hpv⟩
  have hle : pVS (v, sSeq) ≤ restrictedTotalMass pVS M m sSeq := le_trans (by simp [hv])
    (Finset.single_le_sum (f := fun w ↦ if w ∈ restrictedPreTransformSet M m then pVS (w, sSeq)
      else 0) (fun _ _ ↦ zero_le) (Finset.mem_univ v))
  exact fun h0 ↦ hpv (le_zero_iff.mp (h0 ▸ hle))

/-- Normalized conditional PMF on `Fin L → ZMod 2` restricted to `V^*` given `S^L = sSeq`. -/
def restrictedCondPMF (hpos : ∃ v ∈ restrictedPreTransformSet M m, pVS (v, sSeq) ≠ 0) :
    PMF (Fin L → ZMod 2) :=
  PMF.ofFintype (fun v ↦ (if v ∈ restrictedPreTransformSet M m then pVS (v, sSeq) else 0) /
    restrictedTotalMass pVS M m sSeq) (by
      simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, ← restrictedTotalMass_def]
      exact ENNReal.mul_inv_cancel (restrictedTotalMass_ne_zero pVS M m sSeq hpos)
        (restrictedTotalMass_ne_top pVS M m sSeq))
/-- Pointwise formula for `restrictedCondPMF`. -/
@[simp, grind =] theorem restrictedCondPMF_apply
    (hpos : ∃ v ∈ restrictedPreTransformSet M m, pVS (v, sSeq) ≠ 0) (v : Fin L → ZMod 2) :
    restrictedCondPMF pVS M m sSeq hpos v =
      (if v ∈ restrictedPreTransformSet M m then pVS (v, sSeq) else 0) /
        restrictedTotalMass pVS M m sSeq := by rw [restrictedCondPMF, PMF.ofFintype_apply]

/-- Conditional-probability ratio form matching `Twocolumn.tex:396`. -/
theorem restrictedCondPMF_apply_cond
    (hpos : ∃ v ∈ restrictedPreTransformSet M m, pVS (v, sSeq) ≠ 0)
    (hs : pVS.map Prod.snd sSeq ≠ 0) (v : Fin L → ZMod 2) :
    let pVGivenS : PMF (Fin L → ZMod 2) := (pVS.fiberCond Prod.snd sSeq hs).map Prod.fst
    restrictedCondPMF pVS M m sSeq hpos v =
      (if v ∈ restrictedPreTransformSet M m then pVGivenS v else 0) /
        ∑ v' : Fin L → ZMod 2,
          if v' ∈ restrictedPreTransformSet M m then pVGivenS v' else 0 := by
  intro pVGivenS
  have hpv : ∀ w, pVGivenS w = pVS (w, sSeq) * (pVS.map Prod.snd sSeq)⁻¹ := fun w ↦
    fiberCond_map_apply_eq pVS Prod.snd Prod.fst sSeq hs w (w, sSeq) rfl rfl
      fun ⟨_, _⟩ hs' hw' ↦ Prod.ext hw' hs'
  have hsum : (∑ v', if v' ∈ restrictedPreTransformSet M m then pVGivenS v' else 0) =
      restrictedTotalMass pVS M m sSeq * (pVS.map Prod.snd sSeq)⁻¹ := by
    rw [restrictedTotalMass_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v' _ ↦ by rw [hpv v']; split_ifs <;> simp
  rw [restrictedCondPMF_apply, hsum, hpv v]
  by_cases hv : v ∈ restrictedPreTransformSet M m
  · have hct := ENNReal.inv_ne_top.mpr hs
    have hc0 := ENNReal.inv_ne_zero.mpr ((pVS.map Prod.snd).apply_ne_top sSeq)
    simp only [hv, ↓reduceIte, div_eq_mul_inv]
    rw [ENNReal.mul_inv (Or.inr hct) (Or.inl (restrictedTotalMass_ne_top pVS M m sSeq)),
      mul_assoc, mul_left_comm (pVS.map Prod.snd sSeq)⁻¹, ENNReal.mul_inv_cancel hc0 hct, mul_one]
  · simp [hv]
end RestrictedMassAndCond

/-- Join `(pref : Fin i.1 → ZMod 2)`, `b : ZMod 2`, and `suf : Fin (L - (i.1 + 1)) → ZMod 2`. -/
def joinTriple (i : Fin L) (pref : Fin i.1 → ZMod 2) (b : ZMod 2)
    (suf : Fin (L - (i.1 + 1)) → ZMod 2) : Fin L → ZMod 2 := fun j ↦
  if hj1 : j.1 < i.1 then pref ⟨j.1, hj1⟩ else if hj2 : j.1 = i.1 then b
  else suf ⟨j.1 - (i.1 + 1), by omega⟩
/-- Evaluation of `joinTriple` strictly before index `i`. -/
@[simp] theorem joinTriple_apply_lt (i : Fin L) (pref : Fin i.1 → ZMod 2) (b : ZMod 2)
    (suf : Fin (L - (i.1 + 1)) → ZMod 2) {j : Fin L} (hj : j.1 < i.1) :
    joinTriple i pref b suf j = pref ⟨j.1, hj⟩ := by rw [joinTriple]; simp [hj]
/-- Evaluation of `joinTriple` at index `i`. -/
@[simp] theorem joinTriple_apply_self (i : Fin L) (pref : Fin i.1 → ZMod 2) (b : ZMod 2)
    (suf : Fin (L - (i.1 + 1)) → ZMod 2) : joinTriple i pref b suf i = b := by
  rw [joinTriple]; simp
/-- Evaluation of `joinTriple` strictly after index `i`. -/
@[simp] theorem joinTriple_apply_gt (i : Fin L) (pref : Fin i.1 → ZMod 2) (b : ZMod 2)
    (suf : Fin (L - (i.1 + 1)) → ZMod 2) {j : Fin L} (hj : i.1 < j.1) :
    joinTriple i pref b suf j = suf ⟨j.1 - (i.1 + 1), by omega⟩ := by
  rw [joinTriple]; simp [show ¬ j.1 < i.1 by omega, show j.1 ≠ i.1 by omega]

/-- Bijection between `(prefix, bit, suffix)` triples at `i : Fin L` and full vectors. -/
def joinTripleEquiv (i : Fin L) :
    (Fin i.1 → ZMod 2) × ZMod 2 × (Fin (L - (i.1 + 1)) → ZMod 2) ≃ (Fin L → ZMod 2) where
  toFun t := joinTriple i t.1 t.2.1 t.2.2
  invFun v := (fun j : Fin i.1 ↦ v ⟨j.1, j.2.trans i.2⟩, v i,
    fun j : Fin (L - (i.1 + 1)) ↦ v ⟨i.1 + 1 + j.1, by omega⟩)
  left_inv := fun ⟨pref, b, suf⟩ ↦
    Prod.ext (funext fun j ↦ joinTriple_apply_lt i pref b suf j.2) <|
      Prod.ext (joinTriple_apply_self i pref b suf) <| funext fun j ↦ by
        dsimp only; rw [joinTriple_apply_gt i pref b suf (by dsimp only; omega)]
        exact congrArg suf (Fin.ext (by dsimp only; omega))
  right_inv v := by
    ext j; dsimp only; rcases Nat.lt_trichotomy j.1 i.1 with hj | hj | hj
    · exact joinTriple_apply_lt i _ _ _ hj
    · rw [Fin.ext hj]; exact joinTriple_apply_self i _ _ _
    · rw [joinTriple_apply_gt i _ _ _ hj]; exact congrArg v (Fin.ext (by dsimp only; omega))

private lemma joinTriple_prefix_eq_snoc_iff (i : Fin L) (pref pref' : Fin i.1 → ZMod 2)
    (b b' : ZMod 2) (suf : Fin (L - (i.1 + 1)) → ZMod 2) :
    (∀ j : Fin (i.1 + 1), joinTriple i pref' b' suf ⟨j.1, j.2.trans_le i.2⟩ =
      Fin.snoc (α := fun _ ↦ ZMod 2) pref b j) ↔ (pref' = pref ∧ b' = b) := by
  refine ⟨fun h ↦ ⟨funext fun j ↦ ?_, by simpa using h (Fin.last i.1)⟩, ?_⟩
  · have hj := h j.castSucc
    rwa [Fin.snoc_castSucc, joinTriple_apply_lt (hj := j.isLt)] at hj
  · rintro ⟨rfl, rfl⟩ j; refine Fin.lastCases (by simp) (fun j' ↦ ?_) j
    simp [Fin.snoc_castSucc, joinTriple_apply_lt]

section SequentialSC
variable (pVS : PMF ((Fin L → ZMod 2) × S_L)) (M : Finset (Fin L)) (m : M → ZMod 2) (sSeq : S_L)

/-- Total probability mass of vectors in `V^*` sharing prefix `pref : Fin k → ZMod 2`. -/
def prefixCompatWeight (k : ℕ) (hk : k ≤ L) (pref : Fin k → ZMod 2) : ℝ≥0∞ :=
  ∑ v : Fin L → ZMod 2,
    if v ∈ restrictedPreTransformSet M m ∧ ∀ j : Fin k, v ⟨j.1, j.2.trans_le hk⟩ = pref j
    then pVS (v, sSeq) else 0
private lemma prefixCompatWeight_zero (pref : Fin 0 → ZMod 2) :
    prefixCompatWeight pVS M m sSeq 0 (Nat.zero_le L) pref =
      restrictedTotalMass pVS M m sSeq :=
  Finset.sum_congr rfl fun _ _ ↦ by simp
private lemma prefixCompatWeight_ne_top (k : ℕ) (hk : k ≤ L) (pref : Fin k → ZMod 2) :
    prefixCompatWeight pVS M m sSeq k hk pref ≠ ⊤ := by
  have hle : prefixCompatWeight pVS M m sSeq k hk pref ≤ restrictedTotalMass pVS M m sSeq :=
    Finset.sum_le_sum fun v _ ↦ by
      by_cases hv : v ∈ restrictedPreTransformSet M m <;> [split_ifs <;> simp; simp [hv]]
  exact (lt_of_le_of_lt hle (lt_of_le_of_lt (restrictedTotalMass_le_one pVS M m sSeq)
    ENNReal.one_lt_top)).ne
private lemma prefixCompatWeight_full (v : Fin L → ZMod 2) :
    prefixCompatWeight pVS M m sSeq L le_rfl v =
      if v ∈ restrictedPreTransformSet M m then pVS (v, sSeq) else 0 := by
  rw [prefixCompatWeight, Finset.sum_eq_single v
    (fun w _ hne ↦ by simp [show ¬ ∀ j : Fin L, w j = v j from fun h ↦ hne (funext h)])
    (fun h ↦ absurd (Finset.mem_univ v) h)]; simp
private lemma prefixCompatWeight_succ_eq_sum (k : ℕ) (hk : k + 1 ≤ L) (pref : Fin k → ZMod 2) :
    ∑ b : ZMod 2, prefixCompatWeight pVS M m sSeq (k + 1) hk (Fin.snoc pref b) =
      prefixCompatWeight pVS M m sSeq k (Nat.le_of_succ_le hk) pref := by
  simp_rw [prefixCompatWeight]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hm : v ∈ restrictedPreTransformSet M m
  · by_cases hp : ∀ j : Fin k, v ⟨j.1, j.2.trans_le (Nat.le_of_succ_le hk)⟩ = pref j
    · have h1 : ∀ b : ZMod 2, (v ∈ restrictedPreTransformSet M m ∧
          ∀ j : Fin (k + 1), v ⟨j.1, j.2.trans_le hk⟩ =
            Fin.snoc (α := fun _ ↦ ZMod 2) pref b j) ↔ b = v ⟨k, hk⟩ := fun b ↦
        ⟨fun ⟨_, h⟩ ↦ by simpa using (h (Fin.last k)).symm, fun hb ↦
          ⟨hm, Fin.lastCases (by simpa using hb.symm) fun j' ↦ by simpa using hp j'⟩⟩
      simp_rw [h1]; simp [hm, hp]
    · simp only [hm, hp, and_false, ↓reduceIte]
      exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦
        absurd (fun j ↦ by simpa using h j.castSucc) hp
  · simp [hm]
private lemma prefixCompatWeight_snoc_eq_suffix_sum (i : Fin L) (pref : Fin i.1 → ZMod 2)
    (b : ZMod 2) : prefixCompatWeight pVS M m sSeq (i.1 + 1) i.2 (Fin.snoc pref b) =
      ∑ suf : Fin (L - (i.1 + 1)) → ZMod 2,
        if joinTriple i pref b suf ∈ restrictedPreTransformSet M m
        then pVS (joinTriple i pref b suf, sSeq) else 0 := by
  rw [prefixCompatWeight, ← (joinTripleEquiv i).sum_comp, Fintype.sum_prod_type]
  dsimp [joinTripleEquiv]; simp_rw [joinTriple_prefix_eq_snoc_iff]
  rw [Finset.sum_eq_single pref _ (fun h ↦ absurd (Finset.mem_univ pref) h)]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single b (fun _ _ hb' ↦ Finset.sum_eq_zero
      fun _ _ ↦ by simp [hb']) (fun h ↦ absurd (Finset.mem_univ b) h)]; simp
  · intro _ _ hp'; rw [Fintype.sum_prod_type]
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hp']

/-- Modified successive cancellation bit-sampling distribution at coordinate `i`. -/
def scBitCondPMF (i : Fin L) (pref : Fin i.1 → ZMod 2) : PMF (ZMod 2) :=
  if hi : i ∈ M then PMF.pure (m ⟨i, hi⟩)
  else let tot := prefixCompatWeight pVS M m sSeq i.1 i.2.le pref
    if htot : tot = 0 then PMF.pure 0
    else PMF.ofFintype
      (fun b ↦ prefixCompatWeight pVS M m sSeq (i.1 + 1) i.2 (Fin.snoc pref b) / tot) (by
        simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, prefixCompatWeight_succ_eq_sum]
        exact ENNReal.mul_inv_cancel htot
          (prefixCompatWeight_ne_top pVS M m sSeq i.1 i.2.le pref))
/-- At message coordinates `i ∈ M`, `scBitCondPMF` deterministically outputs `m ⟨i, hi⟩`. -/
@[simp] theorem scBitCondPMF_of_mem {i : Fin L} (hi : i ∈ M) (pref : Fin i.1 → ZMod 2) :
    scBitCondPMF pVS M m sSeq i pref = PMF.pure (m ⟨i, hi⟩) := by
  rw [scBitCondPMF]; split_ifs; rfl
/-- Outside `M`, when prefix mass is nonzero, `scBitCondPMF` equals the marginalized
suffix sum over `V_{i+1:L-1}` normalized by prefix mass. -/
theorem scBitCondPMF_apply_not_mem {i : Fin L} (hi : i ∉ M) (pref : Fin i.1 → ZMod 2)
    (htot : prefixCompatWeight pVS M m sSeq i.1 i.2.le pref ≠ 0) (b : ZMod 2) :
    scBitCondPMF pVS M m sSeq i pref b =
      (∑ suf : Fin (L - (i.1 + 1)) → ZMod 2,
        if joinTriple i pref b suf ∈ restrictedPreTransformSet M m
        then pVS (joinTriple i pref b suf, sSeq) else 0) /
        prefixCompatWeight pVS M m sSeq i.1 i.2.le pref := by
  rw [scBitCondPMF]; dsimp only; split_ifs
  rw [PMF.ofFintype_apply, prefixCompatWeight_snoc_eq_suffix_sum]

private lemma prefixCompatWeight_mul_scBitCondPMF (i : Fin L) (pref : Fin i.1 → ZMod 2)
    (b : ZMod 2) :
    prefixCompatWeight pVS M m sSeq i.1 i.2.le pref * scBitCondPMF pVS M m sSeq i pref b =
      prefixCompatWeight pVS M m sSeq (i.1 + 1) i.2 (Fin.snoc pref b) := by
  by_cases htot : prefixCompatWeight pVS M m sSeq i.1 i.2.le pref = 0
  · rw [htot, zero_mul]
    have hle := Finset.single_le_sum (f := fun b' ↦ prefixCompatWeight pVS M m sSeq (i.1 + 1) i.2
      (Fin.snoc pref b')) (fun _ _ ↦ by simp) (Finset.mem_univ b)
    rw [prefixCompatWeight_succ_eq_sum] at hle; exact (le_zero_iff.mp (hle.trans_eq htot)).symm
  · by_cases hi : i ∈ M
    · rw [scBitCondPMF_of_mem pVS M m sSeq hi pref, PMF.pure_apply]
      by_cases hb : b = m ⟨i, hi⟩
      · subst hb; simp only [↓reduceIte, mul_one]
        refine Finset.sum_congr rfl fun v _ ↦ if_congr (and_congr_right fun hv ↦ ?_) rfl rfl
        exact ⟨fun h ↦ Fin.lastCases (by simpa using hv i hi) fun j' ↦ by simpa using h j',
          fun h j ↦ by simpa using h j.castSucc⟩
      · simp only [hb, ↓reduceIte, mul_zero]; symm
        refine Finset.sum_eq_zero fun v _ ↦ ?_; split_ifs with h
        · exact absurd ((h.1 i hi).symm.trans (by simpa using h.2 (Fin.last i.1))).symm hb
        · rfl
    · rw [scBitCondPMF]; dsimp only; split_ifs
      rw [PMF.ofFintype_apply,
        ENNReal.mul_div_cancel htot (prefixCompatWeight_ne_top pVS M m sSeq i.1 i.2.le pref)]

/-- Sequentially sampled prefix PMF of length `k ≤ L` under modified SC. -/
def scPrefixPMF : ∀ k : ℕ, k ≤ L → PMF (Fin k → ZMod 2)
  | 0, _ => PMF.pure Fin.elim0
  | k + 1, hk => (scPrefixPMF k (Nat.le_of_succ_le hk)).bind fun pref ↦
      (scBitCondPMF pVS M m sSeq ⟨k, hk⟩ pref).map fun b ↦ Fin.snoc pref b
/-- Full sequential modified SC sampling distribution on `Fin L → ZMod 2`. -/
def scSequentialPMF : PMF (Fin L → ZMod 2) := scPrefixPMF pVS M m sSeq L le_rfl

/-- Exact prefix distribution formula for `scPrefixPMF`. -/
theorem scPrefixPMF_apply (hpos : ∃ v ∈ restrictedPreTransformSet M m, pVS (v, sSeq) ≠ 0)
    (k : ℕ) (hk : k ≤ L) (pref : Fin k → ZMod 2) : scPrefixPMF pVS M m sSeq k hk pref =
      prefixCompatWeight pVS M m sSeq k hk pref / restrictedTotalMass pVS M m sSeq := by
  induction k with
  | zero =>
    rw [scPrefixPMF, PMF.pure_apply, prefixCompatWeight_zero,
      ENNReal.div_self (restrictedTotalMass_ne_zero pVS M m sSeq hpos)
        (restrictedTotalMass_ne_top pVS M m sSeq)]
    simp [show pref = Fin.elim0 from funext fun j ↦ Fin.elim0 j]
  | succ k ih =>
    rw [scPrefixPMF, PMF.bind_apply]
    let pref0 := Fin.init pref; let b0 := pref (Fin.last k)
    have hsnoc : pref = Fin.snoc pref0 b0 := (Fin.snoc_init_self pref).symm
    rw [tsum_eq_single pref0]
    · rw [PMF.map_apply, tsum_eq_single b0]
      · simp only [← hsnoc, ↓reduceIte]
        rw [ih (Nat.le_of_succ_le hk) pref0, div_eq_mul_inv, mul_right_comm,
          prefixCompatWeight_mul_scBitCondPMF pVS M m sSeq ⟨k, hk⟩ pref0 b0,
          ← div_eq_mul_inv, ← hsnoc]
      · intro b' hb'; simp [show pref ≠ Fin.snoc pref0 b' from fun h ↦ hb' <| by
          simpa [b0] using congrArg (fun g ↦ g (Fin.last k)) h.symm]
    · intro pref' hpref'; rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun b' ↦ ?_, mul_zero]
      simp [show pref ≠ Fin.snoc pref' b' from fun h ↦ hpref' <| by
        simpa [pref0] using congrArg Fin.init h.symm]

/-- **Key Equivalence Theorem (`Twocolumn.tex:386-398`)**: sequential modified SC sampling
equals the restricted conditional distribution `restrictedCondPMF` on `V^*`. -/
theorem scSequentialPMF_eq_restrictedCondPMF
    (hpos : ∃ v ∈ restrictedPreTransformSet M m, pVS (v, sSeq) ≠ 0) :
    scSequentialPMF pVS M m sSeq = restrictedCondPMF pVS M m sSeq hpos := by
  ext v; rw [scSequentialPMF, scPrefixPMF_apply pVS M m sSeq hpos L le_rfl v,
    prefixCompatWeight_full, restrictedCondPMF_apply]
end SequentialSC

/-- Un-restricted marginalization identity (`eq:SCrule_modified`, `Twocolumn.tex:388`). -/
theorem scRule_modified_marginalization (pVS : PMF ((Fin L → ZMod 2) × S_L)) (sSeq : S_L)
    (i : Fin L) (pref : Fin i.1 → ZMod 2)
    (hpref : pVS.map (fun z ↦ (z.2, fun j : Fin i.1 ↦ z.1 ⟨j.1, j.2.trans i.2⟩))
      (sSeq, pref) ≠ 0) (b : ZMod 2) :
    let condJoint := pVS.fiberCond
      (fun z ↦ (z.2, fun j : Fin i.1 ↦ z.1 ⟨j.1, j.2.trans i.2⟩)) (sSeq, pref) hpref
    let condBitSuf := condJoint.map fun z ↦
      (z.1 i, fun j : Fin (L - (i.1 + 1)) ↦ z.1 ⟨i.1 + 1 + j.1, by omega⟩)
    (condJoint.map fun z ↦ z.1 i) b =
      ∑ suf : Fin (L - (i.1 + 1)) → ZMod 2, condBitSuf (b, suf) := by
  intro condJoint condBitSuf
  have hfst : condBitSuf.map Prod.fst = condJoint.map fun z ↦ z.1 i := PMF.map_comp _ _ _
  rw [← hfst, PMF.map_fst_apply_fintype]

end ModifiedSC

/-! ### 4. MAP and modified SC decoders, OTP masking, and polar block code -/

section DecodersAndOTP

variable {L : ℕ} {X_L : Type*}

section SCDecoderDefs
variable (pVX : PMF ((Fin L → ZMod 2) × X_L)) (xSeq : X_L)

/-- Joint likelihood of `(V_i = b, X^L = xSeq)` marginalized over suffix `V_{i+1:L-1}`. -/
def scBitSuffixLikelihood (i : Fin L) (pref : Fin i.1 → ZMod 2) (b : ZMod 2) : ℝ≥0∞ :=
  ∑ suf : Fin (L - (i.1 + 1)) → ZMod 2, pVX (joinTriple i pref b suf, xSeq)
/-- Definitional unfolding of `scBitSuffixLikelihood`. -/
lemma scBitSuffixLikelihood_def (i : Fin L) (pref : Fin i.1 → ZMod 2) (b : ZMod 2) :
    scBitSuffixLikelihood pVX xSeq i pref b =
      ∑ suf : Fin (L - (i.1 + 1)) → ZMod 2, pVX (joinTriple i pref b suf, xSeq) := by rfl
/-- Single-bit modified SC argmax decision step (`eq:Decoder`). -/
def scBitArgmaxStep (i : Fin L) (pref : Fin i.1 → ZMod 2) : ZMod 2 :=
  if scBitSuffixLikelihood pVX xSeq i pref 1 ≤ scBitSuffixLikelihood pVX xSeq i pref 0
  then 0 else 1
/-- `scBitArgmaxStep` maximizes `scBitSuffixLikelihood` over `b : ZMod 2`. -/
theorem scBitArgmaxStep_spec (i : Fin L) (pref : Fin i.1 → ZMod 2) (b : ZMod 2) :
    scBitSuffixLikelihood pVX xSeq i pref b ≤
      scBitSuffixLikelihood pVX xSeq i pref (scBitArgmaxStep pVX xSeq i pref) := by
  rw [scBitArgmaxStep]; fin_cases b <;> split_ifs with h <;>
    [exact le_rfl; exact le_of_lt (lt_of_not_ge h); exact h; exact le_rfl]

/-- `scBitArgmaxStep` maximizes the conditional suffix marginal (`eq:Decoder`). -/
theorem scBitArgmaxStep_condProb_max (i : Fin L) (pref : Fin i.1 → ZMod 2)
    (hpref : pVX.map (fun z ↦ (z.2, fun j : Fin i.1 ↦ z.1 ⟨j.1, j.2.trans i.2⟩))
      (xSeq, pref) ≠ 0) (b : ZMod 2) :
    let condJoint := pVX.fiberCond
      (fun z ↦ (z.2, fun j : Fin i.1 ↦ z.1 ⟨j.1, j.2.trans i.2⟩)) (xSeq, pref) hpref
    let condBitSuf := condJoint.map fun z ↦
      (z.1 i, fun j : Fin (L - (i.1 + 1)) ↦ z.1 ⟨i.1 + 1 + j.1, by omega⟩)
    (∑ suf : Fin (L - (i.1 + 1)) → ZMod 2, condBitSuf (b, suf)) ≤
      (∑ suf : Fin (L - (i.1 + 1)) → ZMod 2,
        condBitSuf (scBitArgmaxStep pVX xSeq i pref, suf)) := by
  intro condJoint condBitSuf
  let f : (Fin L → ZMod 2) × X_L → X_L × (Fin i.1 → ZMod 2) :=
    fun z ↦ (z.2, fun j : Fin i.1 ↦ z.1 ⟨j.1, j.2.trans i.2⟩)
  let g : (Fin L → ZMod 2) × X_L → ZMod 2 × (Fin (L - (i.1 + 1)) → ZMod 2) :=
    fun z ↦ (z.1 i, fun j : Fin (L - (i.1 + 1)) ↦ z.1 ⟨i.1 + 1 + j.1, by omega⟩)
  have heval : ∀ b' : ZMod 2, (∑ suf, condBitSuf (b', suf)) =
      scBitSuffixLikelihood pVX xSeq i pref b' * (pVX.map f (xSeq, pref))⁻¹ := fun b' ↦ by
    rw [scBitSuffixLikelihood_def, Finset.sum_mul]; refine Finset.sum_congr rfl fun suf _ ↦ ?_
    refine fiberCond_map_apply_eq pVX f g (xSeq, pref) hpref (b', suf)
      (joinTriple i pref b' suf, xSeq) ?_ ?_ ?_
    · exact Prod.ext rfl (funext fun j ↦ joinTriple_apply_lt i pref b' suf j.2)
    · exact Prod.ext (joinTriple_apply_self _ _ _ _) (funext fun j ↦ by
        dsimp [g]; rw [joinTriple_apply_gt i pref b' suf (by dsimp only; omega)]
        exact congrArg suf (Fin.ext (by dsimp only; omega)))
    · rintro ⟨v', x'⟩ hfx hgx; obtain ⟨hx, hpref'⟩ := Prod.mk.inj hfx
      obtain ⟨hb', hsuf'⟩ := Prod.mk.inj hgx; dsimp only at hx hpref' hb' hsuf'
      have hinv := (joinTripleEquiv i).right_inv v'; dsimp [joinTripleEquiv] at hinv
      rw [hb', hpref', hsuf'] at hinv; exact Prod.ext hinv.symm hx
  rw [heval b, heval (scBitArgmaxStep pVX xSeq i pref)]
  exact mul_le_mul_of_nonneg_right (scBitArgmaxStep_spec pVX xSeq i pref b) zero_le

/-- Prefix sequence constructed sequentially by the modified SC argmax decoder. -/
def scPrefixArgmaxDecoder : ∀ k : ℕ, k ≤ L → (Fin k → ZMod 2)
  | 0, _ => Fin.elim0
  | k + 1, hk => let pref := scPrefixArgmaxDecoder k (Nat.le_of_succ_le hk)
    Fin.snoc pref (scBitArgmaxStep pVX xSeq ⟨k, hk⟩ pref)
private lemma scPrefixArgmaxDecoder_coord (k : ℕ) (hk : k ≤ L) (j : Fin k) :
    scPrefixArgmaxDecoder pVX xSeq k hk j =
      scBitArgmaxStep pVX xSeq ⟨j.1, j.2.trans_le hk⟩
        (scPrefixArgmaxDecoder pVX xSeq j.1 (j.2.le.trans hk)) := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    refine Fin.lastCases (by rw [scPrefixArgmaxDecoder, Fin.snoc_last]; rfl) (fun j' ↦ by
      rw [scPrefixArgmaxDecoder, Fin.snoc_castSucc]; exact ih _ j') j

/-- Sequential modified SC argmax decoder (`eq:Decoder`, `Twocolumn.tex:403`). -/
def scBitArgmaxDecoder : Fin L → ZMod 2 := scPrefixArgmaxDecoder pVX xSeq L le_rfl
/-- Definitional unfolding of `scBitArgmaxDecoder`. -/
lemma scBitArgmaxDecoder_def :
    scBitArgmaxDecoder pVX xSeq = scPrefixArgmaxDecoder pVX xSeq L le_rfl := by rfl
/-- Every coordinate of `scBitArgmaxDecoder` attains the argmax of `scBitSuffixLikelihood`. -/
theorem scBitArgmaxDecoder_coord_max (i : Fin L) (b : ZMod 2) :
    let pref : Fin i.1 → ZMod 2 := fun j ↦ scBitArgmaxDecoder pVX xSeq ⟨j.1, j.2.trans i.2⟩
    scBitSuffixLikelihood pVX xSeq i pref b ≤
      scBitSuffixLikelihood pVX xSeq i pref (scBitArgmaxDecoder pVX xSeq i) := by
  intro pref
  have hpref : pref = scPrefixArgmaxDecoder pVX xSeq i.1 i.2.le := by
    ext j; dsimp only [pref]
    rw [scBitArgmaxDecoder_def, scPrefixArgmaxDecoder_coord pVX xSeq L le_rfl _,
      scPrefixArgmaxDecoder_coord pVX xSeq i.1 i.2.le j]
  rw [hpref, scBitArgmaxDecoder_def, scPrefixArgmaxDecoder_coord pVX xSeq L le_rfl i]
  exact scBitArgmaxStep_spec pVX xSeq i _ b

/-- Posterior MAP block decoder `argmax_{v} P(v, xSeq)` (`Twocolumn.tex:405`). -/
def mapBlockDecoder : Fin L → ZMod 2 :=
  (Finset.univ.exists_max_image (fun v : Fin L → ZMod 2 ↦ pVX (v, xSeq))
    Finset.univ_nonempty).choose
/-- Definitional optimality property of `mapBlockDecoder`. -/
theorem mapBlockDecoder_spec (v : Fin L → ZMod 2) :
    pVX (v, xSeq) ≤ pVX (mapBlockDecoder pVX xSeq, xSeq) :=
  (Finset.univ.exists_max_image (fun w : Fin L → ZMod 2 ↦ pVX (w, xSeq))
    Finset.univ_nonempty).choose_spec.2 v (Finset.mem_univ v)
end SCDecoderDefs

/-- **MAP Optimality**: `mapBlockDecoder pVX` minimizes `P(vHat(X^L) ≠ V^L)`. -/
theorem mapDecoder_min_error [Fintype X_L] (pVX : PMF ((Fin L → ZMod 2) × X_L))
    (vHat : X_L → (Fin L → ZMod 2)) :
    (∑ z : (Fin L → ZMod 2) × X_L, if mapBlockDecoder pVX z.2 ≠ z.1 then (pVX z).toReal else 0) ≤
    (∑ z : (Fin L → ZMod 2) × X_L, if vHat z.2 ≠ z.1 then (pVX z).toReal else 0) := by
  have hcompl : ∀ f : X_L → (Fin L → ZMod 2),
      (∑ z : (Fin L → ZMod 2) × X_L, if f z.2 ≠ z.1 then (pVX z).toReal else 0) =
        1 - ∑ x : X_L, (pVX (f x, x)).toReal := fun f ↦ by
    have hsplit : ∀ z : (Fin L → ZMod 2) × X_L, (if f z.2 ≠ z.1 then (pVX z).toReal else 0) =
        (pVX z).toReal - if z.1 = f z.2 then (pVX z).toReal else 0 :=
      fun z ↦ by by_cases h : z.1 = f z.2 <;> simp [h, Ne.symm]
    simp_rw [hsplit, Finset.sum_sub_distrib, pVX.sum_toReal_eq_one, Fintype.sum_prod_type_right]
    congr 1; exact Finset.sum_congr rfl fun x _ ↦ by simp
  rw [hcompl (mapBlockDecoder pVX), hcompl vHat]
  refine sub_le_sub_left (Finset.sum_le_sum fun x _ ↦ ?_) 1
  exact ENNReal.toReal_mono (pVX.apply_ne_top _) (mapBlockDecoder_spec pVX x (vHat x))

/-- Induced channel `W_V(v, s) := W(v G^{⊗ p}, s)` on pre-transform vectors `V^L`. -/
def polarInducedChannel {p : ℕ} {X S : Type*}
    (W : DiscreteChannel ((Fin (2 ^ p) → ZMod 2) × (Fin (2 ^ p) → S)) (Fin (2 ^ p) → X)) :
    DiscreteChannel ((Fin (2 ^ p) → ZMod 2) × (Fin (2 ^ p) → S)) (Fin (2 ^ p) → X) :=
  fun vs ↦ W (polarTransform p vs.1, vs.2)
/-- **Channel Bijection (`Twocolumn.tex:405`)**: channel evaluation form. -/
theorem polar_channel_bijection_channel {p : ℕ} {X S : Type*}
    (W : DiscreteChannel ((Fin (2 ^ p) → ZMod 2) × (Fin (2 ^ p) → S)) (Fin (2 ^ p) → X))
    (u : Fin (2 ^ p) → ZMod 2) (s : Fin (2 ^ p) → S) (x : Fin (2 ^ p) → X) :
    W (u, s) x = polarInducedChannel W (polarTransform p u, s) x := by
  dsimp [polarInducedChannel]; rw [polarTransform_involutive p u]
/-- Joint-PMF conditional form of `polar_channel_bijection` (`Twocolumn.tex:405`). -/
theorem polar_channel_bijection {p : ℕ} {X S : Type*}
    (pUXS : PMF ((Fin (2 ^ p) → ZMod 2) × (Fin (2 ^ p) → X) × (Fin (2 ^ p) → S)))
    (u : Fin (2 ^ p) → ZMod 2) (s : Fin (2 ^ p) → S)
    (hu : pUXS.map (fun z ↦ (z.1, z.2.2)) (u, s) ≠ 0)
    (hv : (blockPolarJointPMF pUXS).map (fun z ↦ (z.1, z.2.2)) (polarTransform p u, s) ≠ 0)
    (x : Fin (2 ^ p) → X) :
    ((pUXS.fiberCond (fun z ↦ (z.1, z.2.2)) (u, s) hu).map (fun z ↦ z.2.1)) x =
      (((blockPolarJointPMF pUXS).fiberCond (fun z ↦ (z.1, z.2.2))
        (polarTransform p u, s) hv).map (fun z ↦ z.2.1)) x := by
  classical
  have hmarg : (blockPolarJointPMF pUXS).map (fun z ↦ (z.1, z.2.2)) (polarTransform p u, s) =
      pUXS.map (fun z ↦ (z.1, z.2.2)) (u, s) := by
    rw [blockPolarJointPMF_def, PMF.map_comp, PMF.map_apply, PMF.map_apply]
    exact tsum_congr fun z ↦ by simp [(polarTransform_involutive p).injective.eq_iff]
  have heval : ∀ (q : PMF ((Fin (2 ^ p) → ZMod 2) × (Fin (2 ^ p) → X) × (Fin (2 ^ p) → S)))
      (a : Fin (2 ^ p) → ZMod 2) (ha : q.map (fun z ↦ (z.1, z.2.2)) (a, s) ≠ 0),
      ((q.fiberCond (fun z ↦ (z.1, z.2.2)) (a, s) ha).map (fun z ↦ z.2.1)) x =
        q (a, x, s) * (q.map (fun z ↦ (z.1, z.2.2)) (a, s))⁻¹ := fun q a ha ↦
    fiberCond_map_apply_eq q (fun z ↦ (z.1, z.2.2)) (fun z ↦ z.2.1) (a, s) ha x (a, x, s) rfl rfl
      fun ⟨_, _, _⟩ h1 h2 ↦ Prod.ext (Prod.mk.inj h1).1 (Prod.ext h2 (Prod.mk.inj h1).2)
  rw [heval pUXS u hu, heval (blockPolarJointPMF pUXS) (polarTransform p u) hv,
    hmarg, blockPolarJointPMF_apply, polarTransform_involutive p u]

/-- One-time pad (OTP) bit-wise XOR masking over `ZMod 2`. -/
def otpMask {k : ℕ} (msg key : Fin k → ZMod 2) : Fin k → ZMod 2 := fun i ↦ msg i + key i
/-- Definitional unfolding of `otpMask`. -/
lemma otpMask_def {k : ℕ} (msg key : Fin k → ZMod 2) :
    otpMask msg key = fun i ↦ msg i + key i := by rfl
/-- Pointwise evaluation of `otpMask`. -/
@[simp, grind =] theorem otpMask_apply {k : ℕ} (msg key : Fin k → ZMod 2) (i : Fin k) :
    otpMask msg key i = msg i + key i := by rfl
private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl
/-- OTP masking with a fixed `msg` is self-inverse over `ZMod 2`. -/
theorem otpMask_involutive {k : ℕ} (msg : Fin k → ZMod 2) :
    Function.Involutive (otpMask msg) := fun key ↦ by
  ext i; rw [otpMask_apply, otpMask_apply, ← add_assoc, zmod2_add_self, zero_add]
/-- **OTP Perfect Secrecy (`Twocolumn.tex:407`)**: masking with a uniform key preserves
uniformity, independent of `msg`. -/
theorem otpMask_uniform_indep {k : ℕ} (msg : Fin k → ZMod 2) :
    (PMF.uniformFintype (Fin k → ZMod 2)).map (otpMask msg) =
      PMF.uniformFintype (Fin k → ZMod 2) := by
  ext c; rw [PMF.map_apply, ← (otpMask_involutive msg).toPerm.tsum_eq]
  simp [otpMask_involutive msg _]

/-- Number of secret key bits `⌈I(U; X | S)⌉` masked in each block (`Twocolumn.tex:407`). -/
def otpKeyLen {p : ℕ} {X S : Type*} [Fintype X] [Fintype S]
    (pUXS : PMF ((Fin (2 ^ p) → ZMod 2) × (Fin (2 ^ p) → X) × (Fin (2 ^ p) → S))) : ℕ :=
  Nat.ceil (miUXGivenS pUXS)
/-- Prefix OTP mask on a length-`ℓ` bit message using a length-`r` key. -/
def otpMaskPrefix (ℓ r : ℕ) (m : Fin ℓ → ZMod 2) (k : Fin r → ZMod 2) : Fin ℓ → ZMod 2 :=
  fun j ↦ if hj : j.1 < r then m j + k ⟨j.1, hj⟩ else m j
/-- Applying `otpMaskPrefix` twice with the same key `k` recovers `m`. -/
@[simp] theorem otpMaskPrefix_involutive (ℓ r : ℕ) (k : Fin r → ZMod 2) (m : Fin ℓ → ZMod 2) :
    otpMaskPrefix ℓ r (otpMaskPrefix ℓ r m k) k = m := by
  ext j; dsimp only [otpMaskPrefix]; split_ifs <;> simp [add_assoc, zmod2_add_self]

private def polarPreTransformSelect {p : ℕ} {S : Type*}
    (pVS : PMF ((Fin (2 ^ p) → ZMod 2) × (Fin (2 ^ p) → S)))
    (M : Finset (Fin (2 ^ p))) (mBits : M → ZMod 2) (sSeq : Fin (2 ^ p) → S) :
    Fin (2 ^ p) → ZMod 2 :=
  let _ := Classical.propDecidable
  if hpos : ∃ v ∈ restrictedPreTransformSet M mBits, pVS (v, sSeq) ≠ 0 then
    (restrictedCondPMF pVS M mBits sSeq hpos).support_nonempty.some
  else fun i ↦ if hi : i ∈ M then mBits ⟨i, hi⟩ else 0
private lemma polarPreTransformSelect_mem {p : ℕ} {S : Type*}
    (pVS : PMF ((Fin (2 ^ p) → ZMod 2) × (Fin (2 ^ p) → S)))
    (M : Finset (Fin (2 ^ p))) (mBits : M → ZMod 2) (sSeq : Fin (2 ^ p) → S) :
    polarPreTransformSelect pVS M mBits sSeq ∈ restrictedPreTransformSet M mBits := by
  classical
  dsimp [polarPreTransformSelect]; split_ifs with hpos
  · have hs := (restrictedCondPMF pVS M mBits sSeq hpos).support_nonempty.some_mem
    rw [PMF.mem_support_iff, restrictedCondPMF_apply] at hs; by_contra hn; simp [hn] at hs
  · intro i hi; simp [hi]

section PolarBlockCodeInst
variable {p : ℕ} {X S : Type*} [Fintype X] [Fintype S]
  (pUXS : PMF ((Fin (2 ^ p) → ZMod 2) × (Fin (2 ^ p) → X) × (Fin (2 ^ p) → S)))
  (W : DiscreteChannel ((Fin (2 ^ p) → ZMod 2) × (Fin (2 ^ p) → S)) (Fin (2 ^ p) → X))
  (Tε Tδ : ℝ) (r : ℕ)

/-- Concrete polar watermarking block code `WatermarkBlockCode X S (ZMod 2) (2 ^ p) M.card r`
combining OTP masking, modified SC encoding over `V^*`, polar transform `U = V G^{⊗ p}`,
channel `W`, and sequential modified SC argmax decoding (`Twocolumn.tex:358-407`). -/
def polarWatermarkBlockCode :
    WatermarkBlockCode X S (ZMod 2) (2 ^ p)
      (polarMsgSet (blockPolarJointPMF pUXS) Tε Tδ).card r :=
  let pVSX := blockPolarJointPMF pUXS; let M := polarMsgSet pVSX Tε Tδ
  let eM : Fin M.card ≃ M := (M.orderIsoOfFin rfl).toEquiv
  { encoder := fun sSeq m k ↦
      let mM := otpMaskPrefix M.card r (boolToZMod2Equiv ∘ m) (boolToZMod2Equiv ∘ k)
      polarTransform p (polarPreTransformSelect (pVSX.map fun z ↦ (z.1, z.2.2)) M
        (fun i ↦ mM (eM.symm i)) sSeq)
    channel := W
    decoder := fun xSeq k ↦
      let vHat := scBitArgmaxDecoder (pVSX.map fun z ↦ (z.1, z.2.1)) xSeq
      let um := otpMaskPrefix M.card r (fun j ↦ vHat (eM j).1) (boolToZMod2Equiv ∘ k)
      fun j ↦ boolToZMod2Equiv.symm (um j) }

/-- Pre-transform invariant of `polarWatermarkBlockCode`. -/
theorem polarWatermarkBlockCode_preTransform_mem (sSeq : Fin (2 ^ p) → S)
    (m : Fin (polarMsgSet (blockPolarJointPMF pUXS) Tε Tδ).card → Bool) (k : Fin r → Bool) :
    let pVSX := blockPolarJointPMF pUXS; let M := polarMsgSet pVSX Tε Tδ
    let eM : Fin M.card ≃ M := (M.orderIsoOfFin rfl).toEquiv
    let mM := otpMaskPrefix M.card r (boolToZMod2Equiv ∘ m) (boolToZMod2Equiv ∘ k)
    polarTransform p ((polarWatermarkBlockCode pUXS W Tε Tδ r).encoder sSeq m k) ∈
      restrictedPreTransformSet M (fun i ↦ mM (eM.symm i)) := by
  dsimp only [polarWatermarkBlockCode]; rw [polarTransform_involutive p]
  exact polarPreTransformSelect_mem _ _ _ _

/-- Message recovery for `polarWatermarkBlockCode` when `scBitArgmaxDecoder` agrees on `M`. -/
theorem polarWatermarkBlockCode_decoder_eq_of_msg_eq (sSeq : Fin (2 ^ p) → S)
    (xSeq : Fin (2 ^ p) → X)
    (m : Fin (polarMsgSet (blockPolarJointPMF pUXS) Tε Tδ).card → Bool) (k : Fin r → Bool)
    (hrec : ∀ i ∈ polarMsgSet (blockPolarJointPMF pUXS) Tε Tδ,
      scBitArgmaxDecoder ((blockPolarJointPMF pUXS).map fun z ↦ (z.1, z.2.1)) xSeq i =
        polarTransform p ((polarWatermarkBlockCode pUXS W Tε Tδ r).encoder sSeq m k) i) :
    (polarWatermarkBlockCode pUXS W Tε Tδ r).decoder xSeq k = m := by
  let pVSX := blockPolarJointPMF pUXS; let M := polarMsgSet pVSX Tε Tδ
  let eM : Fin M.card ≃ M := (M.orderIsoOfFin rfl).toEquiv
  have hmem := polarWatermarkBlockCode_preTransform_mem pUXS W Tε Tδ r sSeq m k
  have hvHat : (fun j : Fin M.card ↦
      scBitArgmaxDecoder (pVSX.map fun z ↦ (z.1, z.2.1)) xSeq (eM j).1) =
      otpMaskPrefix M.card r (boolToZMod2Equiv ∘ m) (boolToZMod2Equiv ∘ k) := by
    ext j; rw [hrec (eM j).1 (eM j).2, hmem (eM j).1 (eM j).2]
    exact congrArg _ (eM.symm_apply_apply j)
  dsimp only [polarWatermarkBlockCode]; ext j
  change boolToZMod2Equiv.symm (otpMaskPrefix M.card r
    (fun j' ↦ scBitArgmaxDecoder (pVSX.map fun z ↦ (z.1, z.2.1)) xSeq (eM j').1)
    (boolToZMod2Equiv ∘ k) j) = m j
  rw [hvHat, otpMaskPrefix_involutive, Function.comp_apply, boolToZMod2Equiv.symm_apply_apply]
end PolarBlockCodeInst

/-- Non-degenerate `p = 1` (`L = 2`) polar watermarking code witness over `X = S = ZMod 2` with
nonempty message set `polarMsgSet = {1}` and exact message recovery under `scBitArgmaxDecoder`. -/
theorem exists_polarWatermarkBlockCode_p1_nonempty :
    ∃ (pUXS : PMF ((Fin (2 ^ 1) → ZMod 2) × (Fin (2 ^ 1) → ZMod 2) × (Fin (2 ^ 1) → ZMod 2)))
      (W : DiscreteChannel ((Fin (2 ^ 1) → ZMod 2) × (Fin (2 ^ 1) → ZMod 2))
        (Fin (2 ^ 1) → ZMod 2)),
      polarMsgSet (blockPolarJointPMF pUXS) (1 / 2) (1 / 2) = {(1 : Fin (2 ^ 1))} ∧
      ∀ (m : Fin (polarMsgSet (blockPolarJointPMF pUXS) (1 / 2) (1 / 2)).card → Bool)
        (k : Fin 1 → Bool),
        let C := polarWatermarkBlockCode pUXS W (1 / 2) (1 / 2) 1
        let s₀ : Fin (2 ^ 1) → ZMod 2 := fun _ ↦ 0
        C.decoder (C.encoder s₀ m k) k = m := by
  classical
  let pUXS : PMF ((Fin (2 ^ 1) → ZMod 2) × (Fin (2 ^ 1) → ZMod 2) × (Fin (2 ^ 1) → ZMod 2)) :=
    (PMF.uniformFintype (ZMod 2)).map fun b ↦ (fun _ ↦ b, fun _ ↦ b, fun _ ↦ 0)
  let W : DiscreteChannel ((Fin (2 ^ 1) → ZMod 2) × (Fin (2 ^ 1) → ZMod 2))
      (Fin (2 ^ 1) → ZMod 2) := fun p ↦ PMF.pure p.1
  let pVSX := blockPolarJointPMF pUXS
  have hu : (Finset.univ : Finset (Fin (2 ^ 1))) = {0, 1} := by decide
  have heq0 : polarIndexEquiv 0 (0, 0) = 0 := by decide
  have heq1 : polarIndexEquiv 0 (1, 0) = 1 := by decide
  have htr1 : ∀ v : Fin (2 ^ 1) → ZMod 2,
      polarTransform 1 v = fun j ↦ if j = 0 then v 0 + v 1 else v 1 := fun v ↦ by
    ext j; rw [polarTransform_apply, hu, Finset.sum_pair (by decide)]
    have hsy0 : (polarIndexEquiv 0).symm 0 = (0, 0) :=
      (polarIndexEquiv 0).symm_apply_eq.mpr heq0.symm
    have hsy1 : (polarIndexEquiv 0).symm 1 = (1, 0) :=
      (polarIndexEquiv 0).symm_apply_eq.mpr heq1.symm
    fin_cases j
    · simp [polarMatrix_succ, polarMatrix_zero, hsy0, hsy1, polarBaseMatrix_apply]
    · simp [polarMatrix_succ, polarMatrix_zero, hsy0, hsy1, polarBaseMatrix_apply]
  have hpol : ∀ b : ZMod 2,
      polarTransform 1 (fun _ : Fin (2 ^ 1) ↦ b) = fun i : Fin (2 ^ 1) ↦ if i = 0 then 0 else b :=
    fun b ↦ by rw [htr1]; ext j; fin_cases j <;> simp [zmod2_add_self]
  have hv₀_pol : ∀ b : ZMod 2,
      polarTransform 1 (fun i : Fin (2 ^ 1) ↦ if i = 0 then 0 else b) = fun _ ↦ b :=
    fun b ↦ by rw [htr1]; ext j; fin_cases j <;> simp
  have hpVSX_eq : pVSX = (PMF.uniformFintype (ZMod 2)).map fun b ↦
      (fun i : Fin (2 ^ 1) ↦ if i = 0 then 0 else b, fun _ ↦ b, fun _ ↦ 0) := by
    dsimp only [pVSX, pUXS]; rw [blockPolarJointPMF_def, PMF.map_comp]; congr 1; funext b
    exact Prod.ext (hpol b) rfl
  have hpVSX_supp : ∀ z, pVSX z ≠ 0 → ∃ b : ZMod 2,
      z = (fun i : Fin (2 ^ 1) ↦ if i = 0 then 0 else b, fun _ ↦ b, fun _ ↦ 0) := by
    intro z hz
    rw [hpVSX_eq, PMF.map_apply, tsum_fintype] at hz
    by_contra hnone; push Not at hnone
    exact hz (Finset.sum_eq_zero fun b _ ↦ by
      split_ifs with h
      · exact absurd h (hnone b)
      · rfl)
  have hbitS0 : bitCondEntropyGivenState pVSX 0 = 0 := by
    refine le_antisymm ?_ (bitCondEntropyGivenState_nonneg pVSX 0)
    let _ : MeasurableSpace (ZMod 2) := ⊤
    have _ : MeasurableSingletonClass (ZMod 2) := ⟨fun _ ↦ trivial⟩
    rw [bitCondEntropyGivenState_eq_condEntropyRVReal pVSX 0]
    have hzero : condEntropyRVReal
        (fun z : (Fin (2 ^ 1) → ZMod 2) × (Fin (2 ^ 1) → ZMod 2) × (Fin (2 ^ 1) → ZMod 2) ↦
          z.1 0)
        (fun z ↦ (fun j : Fin (0 : Fin (2 ^ 1)).1 ↦
          z.1 ⟨j.1, j.2.trans (0 : Fin (2 ^ 1)).2⟩, z.2.2))
        pVSX.toMeasure = 0 := by
      rw [condEntropyRVReal_eq_zero_iff Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable]
      intro y _; refine ⟨0, ?_⟩
      rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
        Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
        PMF.toMeasure_apply _ MeasurableSet.of_discrete,
        PMF.toMeasure_apply _ MeasurableSet.of_discrete, tsum_fintype, tsum_fintype]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hz : pVSX z = 0
      · rw [Set.indicator_apply, Set.indicator_apply, hz, ite_self, ite_self]
      · obtain ⟨b, rfl⟩ := hpVSX_supp z hz
        rw [Set.indicator_apply, Set.indicator_apply]
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, ↓reduceIte, true_and]
    rw [hzero, zero_div]
  have hbitTok : ∀ i : Fin (2 ^ 1), bitCondEntropyGivenToken pVSX i = 0 := by
    have hsum : ∑ i : Fin (2 ^ 1), bitCondEntropyGivenToken pVSX i = 0 := by
      let _ : MeasurableSpace (ZMod 2) := ⊤
      have _ : MeasurableSingletonClass (ZMod 2) := ⟨fun _ ↦ trivial⟩
      rw [sum_bitCondEntropyGivenToken]
      have hzero : condEntropyRVReal
          (fun z : (Fin (2 ^ 1) → ZMod 2) × (Fin (2 ^ 1) → ZMod 2) × (Fin (2 ^ 1) → ZMod 2) ↦ z.1)
          (fun z ↦ z.2.1) pVSX.toMeasure = 0 := by
        rw [condEntropyRVReal_eq_zero_iff Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aemeasurable]
        intro x _; refine ⟨polarTransform 1 x, ?_⟩
        rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
          Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
          PMF.toMeasure_apply _ MeasurableSet.of_discrete,
          PMF.toMeasure_apply _ MeasurableSet.of_discrete, tsum_fintype, tsum_fintype]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        by_cases hz : pVSX z = 0
        · rw [Set.indicator_apply, Set.indicator_apply, hz, ite_self, ite_self]
        · obtain ⟨b, rfl⟩ := hpVSX_supp z hz
          have heqv : ((fun i : Fin (2 ^ 1) ↦ if i = 0 then 0 else b) = polarTransform 1 x ∧
              (fun _ : Fin (2 ^ 1) ↦ b) = x) ↔ (fun _ : Fin (2 ^ 1) ↦ b) = x :=
            ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [← h, hpol b], h⟩⟩
          rw [Set.indicator_apply, Set.indicator_apply]
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, heqv]
      rw [hzero, zero_div]
    intro i
    have hi_le : bitCondEntropyGivenToken pVSX i ≤ ∑ j : Fin (2 ^ 1),
        bitCondEntropyGivenToken pVSX j :=
      Finset.single_le_sum (fun j _ ↦ bitCondEntropyGivenToken_nonneg pVSX j) (Finset.mem_univ i)
    linarith [bitCondEntropyGivenToken_nonneg pVSX i]
  have hbitS1 : bitCondEntropyGivenState pVSX 1 = 1 := by
    let _ : MeasurableSpace (ZMod 2) := ⊤
    have _ : MeasurableSingletonClass (ZMod 2) := ⟨fun _ ↦ trivial⟩
    have hsum := sum_bitCondEntropyGivenState pVSX
    change ∑ i : Fin 2, bitCondEntropyGivenState pVSX i = _ at hsum
    rw [Fin.sum_univ_two] at hsum
    have hcond : condEntropyRVReal
        (fun z : (Fin (2 ^ 1) → ZMod 2) × (Fin (2 ^ 1) → ZMod 2) × (Fin (2 ^ 1) → ZMod 2) ↦ z.1)
        (fun z ↦ z.2.2) pVSX.toMeasure = Real.log 2 := by
      rw [condEntropyRVReal_def]
      have hchain := shannonEntropyReal_eq_snd_add_condEntropyReal
        (pVSX.toMeasure.map (fun z ↦ (z.1, z.2.2)))
      have hsnd_eq : (pVSX.toMeasure.map (fun z ↦ (z.1, z.2.2))).snd =
          (PMF.pure (fun _ : Fin (2 ^ 1) ↦ (0 : ZMod 2))).toMeasure := by
        rw [Measure.snd_map_prodMk Measurable.of_discrete Measurable.of_discrete,
          PMF.toMeasure_map _ _ Measurable.of_discrete]
        congr 1; rw [hpVSX_eq, PMF.map_comp]; exact PMF.map_const _ _
      have hsnd_ent :
          shannonEntropyReal (pVSX.toMeasure.map (fun z ↦ (z.1, z.2.2))).snd = 0 := by
        rw [hsnd_eq, shannonEntropyReal_toMeasure, pmfShannonEntropyReal_pure]
      have hjoint_eq : pVSX.toMeasure.map (fun z ↦ (z.1, z.2.2)) =
          ((PMF.uniformFintype (ZMod 2)).map fun b ↦
            (fun i : Fin (2 ^ 1) ↦ if i = 0 then 0 else b,
              fun _ : Fin (2 ^ 1) ↦ (0 : ZMod 2))).toMeasure := by
        rw [PMF.toMeasure_map _ _ Measurable.of_discrete, hpVSX_eq, PMF.map_comp]; rfl
      have hinj : Function.Injective (fun b : ZMod 2 ↦
          (fun i : Fin (2 ^ 1) ↦ if i = 0 then 0 else b,
            fun _ : Fin (2 ^ 1) ↦ (0 : ZMod 2))) :=
        fun a b h ↦ by simpa using congrArg (fun p ↦ p.1 1) h
      have hjoint_ent : shannonEntropyReal (pVSX.toMeasure.map (fun z ↦ (z.1, z.2.2))) =
          Real.log 2 := by
        rw [hjoint_eq, shannonEntropyReal_toMeasure, pmfShannonEntropyReal_map_of_injective _ hinj,
          (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (ZMod 2))).mpr rfl, ZMod.card,
          Nat.cast_ofNat]
      linarith
    rw [hcond, div_self log_two_pos'.ne'] at hsum
    change bitCondEntropyGivenState pVSX 0 + bitCondEntropyGivenState pVSX 1 = 1 at hsum
    linarith
  have hM : polarMsgSet pVSX (1 / 2) (1 / 2) = {(1 : Fin (2 ^ 1))} := by
    ext i; fin_cases i
    · rw [Finset.mem_singleton, mem_polarMsgSet_iff]
      change (1 - 1 / 2 < bitCondEntropyGivenState pVSX 0 ∧
        bitCondEntropyGivenToken pVSX 0 < 1 / 2) ↔ (0 : Fin (2 ^ 1)) = 1
      rw [hbitS0]; norm_num
    · rw [Finset.mem_singleton, mem_polarMsgSet_iff]
      change (1 - 1 / 2 < bitCondEntropyGivenState pVSX 1 ∧
        bitCondEntropyGivenToken pVSX 1 < 1 / 2) ↔ (1 : Fin (2 ^ 1)) = 1
      rw [hbitS1, hbitTok 1]; norm_num
  refine ⟨pUXS, W, hM, fun m k ↦ ?_⟩
  let C := polarWatermarkBlockCode pUXS W (1 / 2) (1 / 2) 1
  let s₀ : Fin (2 ^ 1) → ZMod 2 := fun _ ↦ 0
  let uSeq := C.encoder s₀ m k
  let eM : Fin (polarMsgSet pVSX (1 / 2) (1 / 2)).card ≃ polarMsgSet pVSX (1 / 2) (1 / 2) :=
    ((polarMsgSet pVSX (1 / 2) (1 / 2)).orderIsoOfFin rfl).toEquiv
  let mM := otpMaskPrefix (polarMsgSet pVSX (1 / 2) (1 / 2)).card 1
    (boolToZMod2Equiv ∘ m) (boolToZMod2Equiv ∘ k)
  let pVS := pVSX.map fun z ↦ (z.1, z.2.2)
  let pVX := pVSX.map fun z ↦ (z.1, z.2.1)
  have hmem := polarWatermarkBlockCode_preTransform_mem pUXS W (1 / 2) (1 / 2) 1 s₀ m k
  let b₀ : ZMod 2 := polarTransform 1 uSeq 1
  let v₀ : Fin (2 ^ 1) → ZMod 2 := fun i ↦ if i = 0 then 0 else b₀
  have hv_mem : v₀ ∈ restrictedPreTransformSet (polarMsgSet pVSX (1 / 2) (1 / 2))
      (fun i ↦ mM (eM.symm i)) := by
    intro i hi
    have hi1 : i = 1 := by rw [hM, Finset.mem_singleton] at hi; exact hi
    subst hi1; exact hmem 1 hi
  have hv_pos : pVS (v₀, s₀) ≠ 0 := by
    dsimp only [pVS]; rw [hpVSX_eq, PMF.map_comp, PMF.map_apply, tsum_fintype]
    intro h0
    have hle : (PMF.uniformFintype (ZMod 2)) b₀ ≤ pVS (v₀, s₀) := by
      dsimp only [pVS]; rw [hpVSX_eq, PMF.map_comp, PMF.map_apply, tsum_fintype]
      refine le_trans (by simp [v₀, s₀]) (Finset.single_le_sum (fun _ _ ↦ zero_le)
        (Finset.mem_univ b₀))
    dsimp only [pVS] at hle
    rw [hpVSX_eq, PMF.map_comp, PMF.map_apply, tsum_fintype, h0] at hle
    simp [PMF.uniformFintype_apply, ZMod.card] at hle
  have hsel : polarTransform 1 uSeq = v₀ := by
    have hv0 : polarTransform 1 uSeq 0 = 0 := by
      by_contra hne
      have hp0 : pVS (polarTransform 1 uSeq, s₀) = 0 := by
        by_contra hpne
        dsimp only [pVS] at hpne; rw [PMF.map_apply, tsum_fintype] at hpne
        have hex : ∃ z, z.1 = polarTransform 1 uSeq ∧ pVSX z ≠ 0 := by
          by_contra hn; push Not at hn
          refine hpne (Finset.sum_eq_zero fun z _ ↦ ?_)
          split_ifs with h1
          · exact hn z (Prod.mk.inj h1).1.symm
          · rfl
        rcases hex with ⟨z, hzf, hzp⟩
        obtain ⟨b, rfl⟩ := hpVSX_supp z hzp
        have : (polarTransform 1 uSeq) 0 = 0 := by rw [← hzf]; simp
        exact hne this
      have hpos : ∃ v ∈ restrictedPreTransformSet (polarMsgSet pVSX (1 / 2) (1 / 2))
          (fun i ↦ mM (eM.symm i)), pVS (v, s₀) ≠ 0 := ⟨v₀, hv_mem, hv_pos⟩
      have hsupp := (restrictedCondPMF pVS (polarMsgSet pVSX (1 / 2) (1 / 2))
        (fun i ↦ mM (eM.symm i)) s₀ hpos).support_nonempty.some_mem
      rw [PMF.mem_support_iff, restrictedCondPMF_apply] at hsupp
      dsimp only [uSeq, C, polarWatermarkBlockCode] at hp0
      rw [polarTransform_involutive 1] at hp0
      change pVS (polarPreTransformSelect pVS (polarMsgSet pVSX (1 / 2) (1 / 2))
        (fun i ↦ mM (eM.symm i)) s₀, s₀) = 0 at hp0
      dsimp only [polarPreTransformSelect] at hp0
      split_ifs at hp0
      simp [hp0] at hsupp
    ext i; fin_cases i
    · exact hv0
    · rfl
  have huSeq : uSeq = fun _ ↦ b₀ := by
    rw [← polarTransform_involutive 1 uSeq, hsel, hv₀_pol b₀]
  have hpvx_pos : 0 < pVX (v₀, uSeq) := by
    dsimp only [pVX]; rw [hpVSX_eq, PMF.map_comp, PMF.map_apply, tsum_fintype]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ b₀))
    simp [v₀, huSeq, PMF.uniformFintype_apply, ZMod.card]
  have hpvx_zero_ne : ∀ v : Fin (2 ^ 1) → ZMod 2, v ≠ v₀ → pVX (v, uSeq) = 0 := by
    intro v hvne
    dsimp only [pVX]; rw [PMF.map_apply, tsum_fintype]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    split_ifs with heq
    · obtain ⟨rfl, hu⟩ := Prod.mk.inj heq
      by_contra hpne
      obtain ⟨b, rfl⟩ := hpVSX_supp z hpne
      have hb : b = b₀ := congrFun (hu.symm.trans huSeq) 0
      subst hb; exact hvne rfl
    · rfl
  have hdec0 : scBitArgmaxDecoder pVX uSeq 0 = 0 := by
    by_contra hne
    have hmax := scBitArgmaxDecoder_coord_max pVX uSeq 0 0
    let pref₀ : Fin (0 : Fin (2 ^ 1)).1 → ZMod 2 :=
      fun j ↦ scBitArgmaxDecoder pVX uSeq ⟨j.1, j.2.trans (0 : Fin (2 ^ 1)).2⟩
    have hlhs : pVX (v₀, uSeq) ≤ scBitSuffixLikelihood pVX uSeq 0 pref₀ 0 := by
      rw [scBitSuffixLikelihood_def]
      let suf₀ : Fin (2 ^ 1 - (0 + 1)) → ZMod 2 := fun _ ↦ b₀
      refine le_trans (le_of_eq ?_)
        (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ suf₀))
      refine congrArg pVX (Prod.ext (funext fun j ↦ ?_) rfl)
      fin_cases j
      · simp [v₀, joinTriple_apply_self]
      · simp [v₀, suf₀, joinTriple_apply_gt]
    have hrhs : scBitSuffixLikelihood pVX uSeq 0 pref₀ (scBitArgmaxDecoder pVX uSeq 0) = 0 := by
      rw [scBitSuffixLikelihood_def]
      refine Finset.sum_eq_zero fun suf _ ↦ hpvx_zero_ne _ fun heq ↦ hne ?_
      have h0 := congrFun heq 0
      rw [joinTriple_apply_self] at h0
      simpa [v₀] using h0
    exact hpvx_pos.ne' (le_antisymm (hrhs ▸ hlhs.trans hmax) zero_le)
  have hdec1 : scBitArgmaxDecoder pVX uSeq 1 = b₀ := by
    by_contra hne
    have hmax := scBitArgmaxDecoder_coord_max pVX uSeq 1 b₀
    dsimp only at hmax
    have hlhs : pVX (v₀, uSeq) ≤ scBitSuffixLikelihood pVX uSeq 1
        (fun j ↦ scBitArgmaxDecoder pVX uSeq ⟨j.1, j.2.trans (1 : Fin (2 ^ 1)).2⟩) b₀ := by
      rw [scBitSuffixLikelihood_def]
      let suf₁ : Fin (2 ^ 1 - (1 + 1)) → ZMod 2 := Fin.elim0
      refine le_trans (le_of_eq ?_)
        (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ suf₁))
      refine congrArg pVX (Prod.ext (funext fun j ↦ ?_) rfl)
      fin_cases j
      · have hlt := joinTriple_apply_lt (1 : Fin (2 ^ 1))
          (fun j ↦ scBitArgmaxDecoder pVX uSeq ⟨j.1, j.2.trans (1 : Fin (2 ^ 1)).2⟩) b₀ suf₁
          (j := (0 : Fin (2 ^ 1))) (by decide)
        simp [v₀, hdec0] at hlt ⊢
      · simp [v₀, joinTriple_apply_self]
    have hrhs : scBitSuffixLikelihood pVX uSeq 1
        (fun j ↦ scBitArgmaxDecoder pVX uSeq ⟨j.1, j.2.trans (1 : Fin (2 ^ 1)).2⟩)
        (scBitArgmaxDecoder pVX uSeq 1) = 0 := by
      rw [scBitSuffixLikelihood_def]
      refine Finset.sum_eq_zero fun suf _ ↦ hpvx_zero_ne _ fun heq ↦ hne ?_
      have h1 := congrFun heq 1
      rw [joinTriple_apply_self] at h1
      have hne1 : (1 : Fin (2 ^ 1)) ≠ 0 := by decide
      simpa [v₀, hne1] using h1
    exact hpvx_pos.ne' (le_antisymm (hrhs ▸ hlhs.trans hmax) zero_le)
  exact polarWatermarkBlockCode_decoder_eq_of_msg_eq pUXS W (1 / 2) (1 / 2) 1 s₀ uSeq m k
    (fun i hi ↦ by
      have hi1 : i = 1 := by rw [hM, Finset.mem_singleton] at hi; exact hi
      subst hi1; exact hdec1.trans (hsel ▸ rfl))

end DecodersAndOTP

end Papers.arxiv_2605_16709
end
end
