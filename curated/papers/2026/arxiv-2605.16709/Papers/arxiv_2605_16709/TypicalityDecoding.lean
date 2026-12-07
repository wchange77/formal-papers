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

public import Papers.arxiv_2605_16709.LikelihoodEncoder
public import PaperLib.InformationTheory.Entropy.LetterTypicality

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Joint Typicality Decoding, Deterministic Code Bins, and Expected Reliability

Formalization of the joint typicality decoder, decoding error event, reliability convergence
under both `\widetilde{Q}` and `\widetilde{P}`, deterministic bin code arrays `detWatermarkCode`,
reindexing of auxiliary alphabets, expected bin distribution TV decay, and the expected error
reduction from `detWatermarkCode` to `tildeJointPMF` (`appendix.tex:13, 68-83`). All results
in this module are proved under standard Lean axioms.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2605_16709

/-! ### 1. Private `PMF.pi` marginalization helpers -/

section PiHelpers

private lemma piSplit_hetero_toReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} (μ : ι → PMF α) (i₀ : ι) (a : α) (rest : {k // k ≠ i₀} → α) :
    (PMF.pi μ ((Equiv.piSplitAt i₀ (fun _ ↦ α)).symm (a, rest))).toReal =
      (μ i₀ a).toReal * (PMF.pi (fun k : {k // k ≠ i₀} ↦ μ k.1) rest).toReal := by
  let eqv := (Equiv.piSplitAt i₀ (fun _ ↦ α)).symm
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    show eqv (a, rest) i₀ = a by simp [eqv]]
  congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase i₀)]
  let esub : ↥(Finset.univ.erase i₀) ≃ {k : ι // k ≠ i₀} :=
    ⟨fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩,
      fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← esub.symm.prod_comp]; refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : eqv (a, rest) k.1 = rest k := by simp [eqv, k.2]
  exact congrArg (fun x ↦ (μ k.1 x).toReal) hk

private lemma sum_pi_eval_mul_fintype {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (μ : ι → PMF α) (g : α → ℝ) (i₀ : ι) :
    (∑ x : ι → α, (PMF.pi μ x).toReal * g (x i₀)) = ∑ a : α, (μ i₀ a).toReal * g a := by
  let eqv := (Equiv.piSplitAt i₀ (fun _ ↦ α)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (a : α) (rest : {k : ι // k ≠ i₀} → α),
      (PMF.pi μ (eqv (a, rest))).toReal * g (eqv (a, rest) i₀) = ((μ i₀ a).toReal * g a) *
        (PMF.pi (fun k : {k : ι // k ≠ i₀} ↦ μ k.1) rest).toReal := fun a rest ↦ by
    rw [show eqv (a, rest) i₀ = a by simp [eqv], piSplit_hetero_toReal μ i₀ a rest]; ring
  simp_rw [hterm, ← Finset.mul_sum,
    (PMF.pi (fun k : {k : ι // k ≠ i₀} ↦ μ k.1)).sum_toReal_eq_one, mul_one]

private lemma sum_pi_pair_prod_mul_fintype {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (μ : ι → PMF α) {i₁ i₂ : ι} (hne : i₂ ≠ i₁) (f g : α → ℝ) :
    (∑ x : ι → α, (PMF.pi μ x).toReal * (f (x i₁) * g (x i₂))) =
      (∑ a : α, (μ i₁ a).toReal * f a) * (∑ b : α, (μ i₂ b).toReal * g b) := by
  let eqv1 := (Equiv.piSplitAt i₁ (fun _ ↦ α)).symm
  let j₀ : {k : ι // k ≠ i₁} := ⟨i₂, hne⟩
  rw [← eqv1.sum_comp, Fintype.sum_prod_type]
  have hs1 : ∀ (a : α) (rest : {k : ι // k ≠ i₁} → α),
      (PMF.pi μ (eqv1 (a, rest))).toReal * (f (eqv1 (a, rest) i₁) * g (eqv1 (a, rest) i₂)) =
        ((μ i₁ a).toReal * f a) *
          ((PMF.pi (fun k : {k : ι // k ≠ i₁} ↦ μ k.1) rest).toReal * g (rest j₀)) :=
    fun a rest ↦ by
      rw [show eqv1 (a, rest) i₁ = a by simp [eqv1],
        show eqv1 (a, rest) i₂ = rest j₀ by simp [eqv1, j₀, hne],
        piSplit_hetero_toReal μ i₁ a rest]; ring
  simp_rw [hs1, ← Finset.mul_sum,
    sum_pi_eval_mul_fintype (fun k : {k : ι // k ≠ i₁} ↦ μ k.1) g j₀, ← Finset.sum_mul]
  dsimp [j₀]

private lemma tendsto_exp_neg_mul_nat {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ Real.exp (-c * n)) atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp <| by
    simp_rw [neg_mul]
    exact tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)

end PiHelpers

/-! ### 2. Joint typicality decoding and reliability (`appendix.tex:13, 68-82`) -/

section TypicalityDecoding

/-- Joint typicality decoder (`appendix.tex:13`): given `x^n` and key `k`, outputs the message
`m'` if there exists a unique `(m', j')` with `(c m' k j', x^n) ∈ T_ε^n(U, X)`, else
`fun _ ↦ false`. -/
def typicalityDecoder {U X : Type*} {n ℓ r J : ℕ} (pU : PMF U) (W_XU : DiscreteChannel U X)
    (ε : ℝ) (c : (Fin ℓ → Bool) → (Fin r → Bool) → Fin J → (Fin n → U))
    (xSeq : Fin n → X) (k : Fin r → Bool) : Fin ℓ → Bool :=
  by
    classical
    exact if h : ∃! p : (Fin ℓ → Bool) × Fin J,
        (c p.1 k p.2, xSeq) ∈ jointLetterTypicalSet n (channelJointPMF pU W_XU) ε
      then h.choose.1 else fun _ ↦ false

/-- Definitional unfolding of `typicalityDecoder`. -/
lemma typicalityDecoder_def {U X : Type*} {n ℓ r J : ℕ} (pU : PMF U)
    (W_XU : DiscreteChannel U X) (ε : ℝ)
    (c : (Fin ℓ → Bool) → (Fin r → Bool) → Fin J → (Fin n → U))
    (xSeq : Fin n → X) (k : Fin r → Bool) :
    typicalityDecoder pU W_XU ε c xSeq k =
      (by classical
        exact if h : ∃! p : (Fin ℓ → Bool) × Fin J,
            (c p.1 k p.2, xSeq) ∈ jointLetterTypicalSet n (channelJointPMF pU W_XU) ε
          then h.choose.1 else fun _ ↦ false) := by rfl

/-- When `(c m k j, xSeq)` is the unique jointly typical codeword at key `k`,
`typicalityDecoder` recovers `m`. -/
theorem typicalityDecoder_eq_of_unique {U X : Type*} {n ℓ r J : ℕ} {pU : PMF U}
    {W_XU : DiscreteChannel U X} {ε : ℝ}
    {c : (Fin ℓ → Bool) → (Fin r → Bool) → Fin J → (Fin n → U)}
    {xSeq : Fin n → X} {k : Fin r → Bool} {m : Fin ℓ → Bool} {j : Fin J}
    (hmem : (c m k j, xSeq) ∈ jointLetterTypicalSet n (channelJointPMF pU W_XU) ε)
    (huniq : ∀ m' j', (m', j') ≠ (m, j) →
      (c m' k j', xSeq) ∉ jointLetterTypicalSet n (channelJointPMF pU W_XU) ε) :
    typicalityDecoder pU W_XU ε c xSeq k = m := by
  rw [typicalityDecoder_def]; dsimp only
  split_ifs with h
  · exact congrArg Prod.fst (h.unique h.choose_spec.1 (y₂ := (m, j)) hmem)
  · exfalso; exact h ⟨(m, j), hmem, fun ⟨m', j'⟩ h' ↦ by_contra fun hne ↦ huniq m' j' hne h'⟩

/-- Decoding error event `E_n` (`appendix.tex:69, 74-75`) over
`Msg × Key × Fin J × (Fin n → S) × (Fin n → U) × (Fin n → X)`. -/
def typicalityErrorEvent {U S X Msg Key : Type*} {n J : ℕ} (pU : PMF U)
    (W_XU : DiscreteChannel U X) (ε : ℝ) (c : Msg → Key → Fin J → (Fin n → U)) :
    Set (Msg × Key × Fin J × (Fin n → S) × (Fin n → U) × (Fin n → X)) :=
  {z | (c z.1 z.2.1 z.2.2.1, z.2.2.2.2.2) ∉ jointLetterTypicalSet n (channelJointPMF pU W_XU) ε ∨
    ∃ (m' : Msg) (j' : Fin J), (m', j') ≠ (z.1, z.2.2.1) ∧
      (c m' z.2.1 j', z.2.2.2.2.2) ∈ jointLetterTypicalSet n (channelJointPMF pU W_XU) ε}

/-- Definitional unfolding of `typicalityErrorEvent`. -/
lemma typicalityErrorEvent_def {U S X Msg Key : Type*} {n J : ℕ} (pU : PMF U)
    (W_XU : DiscreteChannel U X) (ε : ℝ) (c : Msg → Key → Fin J → (Fin n → U)) :
    typicalityErrorEvent (S := S) pU W_XU ε c =
      {z | (c z.1 z.2.1 z.2.2.1,
        z.2.2.2.2.2) ∉ jointLetterTypicalSet n (channelJointPMF pU W_XU) ε ∨
        ∃ (m' : Msg) (j' : Fin J), (m', j') ≠ (z.1, z.2.2.1) ∧
          (c m' z.2.1 j', z.2.2.2.2.2) ∈ jointLetterTypicalSet n (channelJointPMF pU W_XU) ε} := by
            rfl

/-- Failure of `typicalityDecoder` implies membership in `typicalityErrorEvent`. -/
theorem mem_typicalityErrorEvent_of_typicalityDecoder_ne {U S X : Type*} {n ℓ r J : ℕ}
    {pU : PMF U} {W_XU : DiscreteChannel U X} {ε : ℝ}
    {c : (Fin ℓ → Bool) → (Fin r → Bool) → Fin J → (Fin n → U)}
    (z : (Fin ℓ → Bool) × (Fin r → Bool) × Fin J × (Fin n → S) × (Fin n → U) × (Fin n → X))
    (hne : typicalityDecoder pU W_XU ε c z.2.2.2.2.2 z.2.1 ≠ z.1) :
    z ∈ typicalityErrorEvent (S := S) pU W_XU ε c := by
  by_contra hnot; rw [typicalityErrorEvent_def] at hnot
  simp only [Set.mem_ofPred_eq, not_or, not_not, not_exists, not_and] at hnot
  exact hne (typicalityDecoder_eq_of_unique hnot.1 hnot.2)

private lemma sum_dmcExtend_mul_W_XUS_eq_singleLetterCondX {U S X : Type*} [Fintype S]
    (n : ℕ) (pS : PMF S) (pUGivenS : DiscreteChannel S U) (W_XUS : DiscreteChannel (U × S) X)
    (uSeq : Fin n → U) (xSeq : Fin n → X) :
    (∑ sSeq : Fin n → S,
      (dmcExtend n (singleLetterCondS pS pUGivenS) uSeq sSeq).toReal *
        (dmcExtend n W_XUS (fun i ↦ (uSeq i, sSeq i)) xSeq).toReal) =
      (dmcExtend n (singleLetterCondX pS pUGivenS W_XUS) uSeq xSeq).toReal := by
  have heq : (∑ sSeq : Fin n → S,
      dmcExtend n (singleLetterCondS pS pUGivenS) uSeq sSeq *
        dmcExtend n W_XUS (fun i ↦ (uSeq i, sSeq i)) xSeq) =
      dmcExtend n (singleLetterCondX pS pUGivenS W_XUS) uSeq xSeq := by
    simp_rw [dmcExtend_apply, PMF.pi_apply, ← Finset.prod_mul_distrib,
      ← Fintype.prod_sum fun (i : Fin n) (s : S) ↦
        singleLetterCondS pS pUGivenS (uSeq i) s * W_XUS (uSeq i, s) (xSeq i)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [singleLetterCondX_def, singleLetterCondXS_def, PMF.map_apply, tsum_prod',
      tsum_eq_single (xSeq i)]
    · rw [tsum_fintype]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [PMF.bind_apply, tsum_eq_single s]
      · rw [PMF.map_apply, tsum_eq_single (xSeq i)] <;>
          [simp; (intro x' hx'; simp [Ne.symm hx'])]
      · intro s' hs'; rw [PMF.map_apply, tsum_eq_zero_iff.mpr (fun x' ↦ by simp [Ne.symm hs']),
          mul_zero]
    · intro x' hx'; rw [tsum_eq_zero_iff.mpr fun s ↦ by simp [Ne.symm hx']]
  rw [← congrArg ENNReal.toReal heq,
    ENNReal.toReal_sum fun sSeq _ ↦ ENNReal.mul_ne_top ((dmcExtend n _ _).apply_ne_top _)
      ((dmcExtend n _ _).apply_ne_top _)]
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul.symm

private lemma sum_codebook_pair_prod_mul {U Msg Key : Type*} [Fintype Msg] [DecidableEq Msg]
    [Fintype Key] [DecidableEq Key] {n J : ℕ} (pU : PMF U) [Fintype U]
    (m : Msg) (k : Key) (j : Fin J) (m' : Msg) (j' : Fin J) (hne : (m', j') ≠ (m, j))
    (f g : (Fin n → U) → ℝ) :
    (∑ c : Msg → Key → Fin J → (Fin n → U),
      (PMF.pi (fun _ : Msg ↦ PMF.pi fun _ : Key ↦
        PMF.pi fun _ : Fin J ↦ stateSeqPMF pU n) c).toReal *
        (f (c m k j) * g (c m' k j'))) =
      (∑ u : Fin n → U, (stateSeqPMF pU n u).toReal * f u) *
        (∑ u' : Fin n → U, (stateSeqPMF pU n u').toReal * g u') := by
  let binCodePMF : PMF (Fin J → (Fin n → U)) := PMF.pi fun _ : Fin J ↦ stateSeqPMF pU n
  let keyCodePMF : PMF (Key → Fin J → (Fin n → U)) := PMF.pi fun _ : Key ↦ binCodePMF
  by_cases hm : m' = m
  · subst m'
    have hj : j' ≠ j := fun h ↦ hne (Prod.ext rfl h)
    rw [sum_pi_eval_mul_fintype (fun _ ↦ keyCodePMF) (fun ck ↦ f (ck k j) * g (ck k j')) m,
      sum_pi_eval_mul_fintype (fun _ ↦ binCodePMF) (fun cb ↦ f (cb j) * g (cb j')) k,
      sum_pi_pair_prod_mul_fintype (fun _ ↦ stateSeqPMF pU n) hj f g]
  · rw [sum_pi_pair_prod_mul_fintype (fun _ ↦ keyCodePMF) hm
      (fun ck ↦ f (ck k j)) (fun ck' ↦ g (ck' k j')),
      sum_pi_eval_mul_fintype (fun _ ↦ binCodePMF) (fun cb ↦ f (cb j)) k,
      sum_pi_eval_mul_fintype (fun _ ↦ binCodePMF) (fun cb' ↦ g (cb' j')) k,
      sum_pi_eval_mul_fintype (fun _ ↦ stateSeqPMF pU n) f j,
      sum_pi_eval_mul_fintype (fun _ ↦ stateSeqPMF pU n) g j']

private lemma ideal_error_prob_pointwise_bound {U S X Msg Key : Type*} [Fintype U] [Fintype S]
    [Fintype X] [Fintype Msg] [DecidableEq Msg] [Nonempty Msg] [Fintype Key] [DecidableEq Key]
    [Nonempty Key] (n J : ℕ) [NeZero J] (pS : PMF S) (pUGivenS : DiscreteChannel S U)
    (W_XUS : DiscreteChannel (U × S) X) (ε : ℝ) :
    let pU := channelOutputPMF pS pUGivenS
    let W_SU := singleLetterCondS pS pUGivenS
    let W_XU := singleLetterCondX pS pUGivenS W_XUS
    let T := jointLetterTypicalSet n (channelJointPMF pU W_XU) ε
    (∑ c : Msg → Key → Fin J → (Fin n → U),
      (PMF.pi (fun _ : Msg ↦ PMF.pi fun _ : Key ↦
        PMF.pi fun _ : Fin J ↦ stateSeqPMF pU n) c).toReal *
        ∑ z : Msg × Key × Fin J × (Fin n → S) × (Fin n → U) × (Fin n → X),
          (typicalityErrorEvent pU W_XU ε c).indicator
            (fun z ↦ (idealJointPMF n W_SU W_XUS c z).toReal) z) ≤
      (∑ z : (Fin n → U) × (Fin n → X), Tᶜ.indicator (fun z ↦
        (PMF.pi (fun _ : Fin n ↦ channelJointPMF pU W_XU) (fun i ↦ (z.1 i, z.2 i))).toReal) z) +
      ((Fintype.card Msg : ℝ) * (J : ℝ)) *
        (∑ z : (Fin n → U) × (Fin n → X), T.indicator (fun z ↦
          (PMF.pi (fun _ : Fin n ↦ pU) z.1).toReal *
            (PMF.pi (fun _ : Fin n ↦ channelOutputPMF pU W_XU) z.2).toReal) z) := by
  classical
  intro pU W_SU W_XU T
  let binCodePMF : PMF (Fin J → (Fin n → U)) := PMF.pi fun _ : Fin J ↦ stateSeqPMF pU n
  let keyCodePMF : PMF (Key → Fin J → (Fin n → U)) := PMF.pi fun _ : Key ↦ binCodePMF
  let codePMF : PMF (Msg → Key → Fin J → (Fin n → U)) := PMF.pi fun _ : Msg ↦ keyCodePMF
  have hM : (0 : ℝ) < (Fintype.card Msg : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hK : (0 : ℝ) < (Fintype.card Key : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (NeZero.pos J)
  let w : ℝ := ((Fintype.card Msg : ℝ))⁻¹ * ((Fintype.card Key : ℝ))⁻¹ * ((J : ℝ))⁻¹
  let trueErr := ∑ z : (Fin n → U) × (Fin n → X), Tᶜ.indicator (fun z ↦
    (PMF.pi (fun _ : Fin n ↦ channelJointPMF pU W_XU) (fun i ↦ (z.1 i, z.2 i))).toReal) z
  let falsePair := ∑ z : (Fin n → U) × (Fin n → X), T.indicator (fun z ↦
    (PMF.pi (fun _ : Fin n ↦ pU) z.1).toReal *
      (PMF.pi (fun _ : Fin n ↦ channelOutputPMF pU W_XU) z.2).toReal) z
  have hsplit_c : ∀ c : Msg → Key → Fin J → (Fin n → U),
      (∑ z, (typicalityErrorEvent pU W_XU ε c).indicator
        (fun z ↦ (idealJointPMF n W_SU W_XUS c z).toReal) z) ≤
      w * ∑ m : Msg, ∑ k : Key, ∑ j : Fin J,
        ((∑ xSeq : Fin n → X,
            Tᶜ.indicator (fun p ↦ (dmcExtend n W_XU p.1 p.2).toReal) (c m k j, xSeq)) +
          ∑ m' : Msg, ∑ j' : Fin J, if (m', j') ≠ (m, j) then ∑ xSeq : Fin n → X,
            T.indicator (fun p ↦ (dmcExtend n W_XU (c m k j) p.2).toReal) (c m' k j', xSeq)
          else 0) := fun c ↦ by
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hswap : (∑ sSeq, ∑ uSeq, ∑ xSeq, (typicalityErrorEvent pU W_XU ε c).indicator
        (fun z ↦ (idealJointPMF n W_SU W_XUS c z).toReal) (m, k, j, sSeq, uSeq, xSeq)) =
        ∑ xSeq, ∑ sSeq, (typicalityErrorEvent pU W_XU ε c).indicator
          (fun z ↦ (idealJointPMF n W_SU W_XUS c z).toReal) (m, k, j, sSeq, c m k j, xSeq) := by
      have hs : (∑ sSeq, ∑ uSeq, ∑ xSeq, (typicalityErrorEvent pU W_XU ε c).indicator
          (fun z ↦ (idealJointPMF n W_SU W_XUS c z).toReal) (m, k, j, sSeq, uSeq, xSeq)) =
          ∑ sSeq, ∑ xSeq, (typicalityErrorEvent pU W_XU ε c).indicator
            (fun z ↦ (idealJointPMF n W_SU W_XUS c z).toReal) (m, k, j, sSeq, c m k j, xSeq) :=
        Finset.sum_congr rfl fun sSeq _ ↦ by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun xSeq _ ↦
            Finset.sum_eq_single_of_mem (c m k j) (Finset.mem_univ _) fun u' _ hu' ↦ by
              simp [Set.indicator_apply, idealJointPMF_apply_ne _ _ _ _ _ _ _ _ hu']
      exact hs.trans Finset.sum_comm
    have hpt : ∀ xSeq : Fin n → X,
        (∑ sSeq, (typicalityErrorEvent pU W_XU ε c).indicator
          (fun z ↦ (idealJointPMF n W_SU W_XUS c z).toReal) (m, k, j, sSeq, c m k j, xSeq)) ≤
        w * (Tᶜ.indicator (fun p ↦ (dmcExtend n W_XU p.1 p.2).toReal) (c m k j, xSeq) +
          ∑ m' : Msg, ∑ j' : Fin J, if (m', j') ≠ (m, j) then
            T.indicator (fun p ↦ (dmcExtend n W_XU (c m k j) p.2).toReal) (c m' k j', xSeq)
          else 0) := by
      intro xSeq
      let g : Msg → Fin J → ℝ := fun m' j' ↦ if (m', j') ≠ (m, j) then
        T.indicator (fun p ↦ (dmcExtend n W_XU (c m k j) p.2).toReal) (c m' k j', xSeq) else 0
      have hg_nn : ∀ m' : Msg, ∀ j' : Fin J, 0 ≤ g m' j' := fun m' j' ↦ by
        dsimp [g]; by_cases h : (m', j') ≠ (m, j)
        · rw [ite_eq_left_iff.mpr fun hn ↦ (hn h).elim]
          exact Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _
        · rw [ite_eq_right_iff.mpr fun hp ↦ (h hp).elim]
      have h1_nn : 0 ≤ Tᶜ.indicator (fun p ↦ (dmcExtend n W_XU p.1 p.2).toReal)
          (c m k j, xSeq) := Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _
      have hs_nn : 0 ≤ ∑ m' : Msg, ∑ j' : Fin J, g m' j' :=
        Finset.sum_nonneg fun m' _ ↦ Finset.sum_nonneg fun j' _ ↦ hg_nn m' j'
      by_cases herr : (c m k j, xSeq) ∉ T ∨ ∃ m' j', (m', j') ≠ (m, j) ∧ (c m' k j', xSeq) ∈ T
      · have hmem : ∀ sSeq : Fin n → S,
            (m, k, j, sSeq, c m k j, xSeq) ∈ typicalityErrorEvent pU W_XU ε c := fun _ ↦ herr
        have hsum_sx : (∑ sSeq : Fin n → S, (typicalityErrorEvent pU W_XU ε c).indicator
            (fun z ↦ (idealJointPMF n W_SU W_XUS c z).toReal) (m, k, j, sSeq, c m k j, xSeq)) =
            w * (dmcExtend n W_XU (c m k j) xSeq).toReal := by
          simp_rw [Set.indicator_of_mem (hmem _),
            idealJointPMF_apply_eq, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
            show ∀ a b : ℝ, ((Fintype.card Msg : ℝ))⁻¹ * ((Fintype.card Key : ℝ))⁻¹ * ((J : ℝ))⁻¹ *
              a * b = w * (a * b) from fun _ _ ↦ by dsimp [w]; ring, ← Finset.mul_sum]
          rw [sum_dmcExtend_mul_W_XUS_eq_singleLetterCondX]
        rw [hsum_sx]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases herr with hnt | ⟨m₀, j₀, hne₀, hin₀⟩
        · rw [Set.indicator_of_mem (Set.mem_compl hnt)]; exact le_add_of_nonneg_right hs_nn
        · have hle : (dmcExtend n W_XU (c m k j) xSeq).toReal ≤
              ∑ m' : Msg, ∑ j' : Fin J, g m' j' := by
            have hval : (dmcExtend n W_XU (c m k j) xSeq).toReal = g m₀ j₀ := by
              dsimp [g]
              rw [ite_eq_left_iff.mpr fun h ↦ (h hne₀).elim, Set.indicator_of_mem hin₀]
            rw [hval]
            exact (Finset.single_le_sum (fun j' _ ↦ hg_nn m₀ j') (Finset.mem_univ j₀)).trans
              (Finset.single_le_sum (fun m' _ ↦ Finset.sum_nonneg fun j' _ ↦ hg_nn m' j')
                (Finset.mem_univ m₀))
          exact hle.trans (le_add_of_nonneg_left h1_nn)
      · have hnot : ∀ sSeq : Fin n → S,
            (m, k, j, sSeq, c m k j, xSeq) ∉ typicalityErrorEvent pU W_XU ε c := fun _ h ↦ herr h
        simp_rw [Set.indicator_of_notMem (hnot _), Finset.sum_const_zero]
        exact mul_nonneg (by positivity) (add_nonneg h1_nn hs_nn)
    refine hswap.symm ▸ (Finset.sum_le_sum fun xSeq _ ↦ hpt xSeq).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]; congr 2
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m' _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j' _ ↦ ?_
    by_cases hne : (m', j') ≠ (m, j)
    · simp_rw [ite_eq_left_iff.mpr fun h ↦ (h hne).elim]
    · simp_rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, Finset.sum_const_zero]
  have hE_true : ∀ (m : Msg) (k : Key) (j : Fin J),
      (∑ c, (codePMF c).toReal * ∑ xSeq : Fin n → X,
        Tᶜ.indicator (fun p ↦ (dmcExtend n W_XU p.1 p.2).toReal) (c m k j, xSeq)) = trueErr :=
    fun m k j ↦ by
      rw [sum_pi_eval_mul_fintype (fun _ ↦ keyCodePMF) (fun cm ↦ ∑ xSeq,
          Tᶜ.indicator (fun p ↦ (dmcExtend n W_XU p.1 p.2).toReal) (cm k j, xSeq)) m,
        sum_pi_eval_mul_fintype (fun _ ↦ binCodePMF) (fun ck ↦ ∑ xSeq,
          Tᶜ.indicator (fun p ↦ (dmcExtend n W_XU p.1 p.2).toReal) (ck j, xSeq)) k,
        sum_pi_eval_mul_fintype (fun _ ↦ stateSeqPMF pU n) (fun u ↦ ∑ xSeq,
          Tᶜ.indicator (fun p ↦ (dmcExtend n W_XU p.1 p.2).toReal) (u, xSeq)) j]
      simp_rw [Finset.mul_sum]; rw [← Fintype.sum_prod_type' (f := fun uSeq xSeq ↦
        (stateSeqPMF pU n uSeq).toReal *
          Tᶜ.indicator (fun p ↦ (dmcExtend n W_XU p.1 p.2).toReal) (uSeq, xSeq))]
      refine Finset.sum_congr rfl fun ⟨uSeq, xSeq⟩ _ ↦ ?_
      by_cases hnt : (uSeq, xSeq) ∈ T
      · simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hnt)]
      · simp only [Set.indicator_of_mem (Set.mem_compl hnt)]
        rw [← ENNReal.toReal_mul, ← channelJointPMF_apply, stateSeqPMF_def,
          channelJointPMF_pi_dmcExtend_apply]
  have hE_false : ∀ (m : Msg) (k : Key) (j : Fin J) (m' : Msg) (j' : Fin J), (m', j') ≠ (m, j) →
      (∑ c, (codePMF c).toReal * ∑ xSeq : Fin n → X,
        T.indicator (fun p ↦ (dmcExtend n W_XU (c m k j) p.2).toReal) (c m' k j', xSeq)) =
        falsePair := fun m k j m' j' hne ↦ by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hx : ∀ xSeq : Fin n → X, (∑ c, (codePMF c).toReal *
        T.indicator (fun p ↦ (dmcExtend n W_XU (c m k j) p.2).toReal) (c m' k j', xSeq)) =
        (PMF.pi (fun _ : Fin n ↦ channelOutputPMF pU W_XU) xSeq).toReal * ∑ u' : Fin n → U,
          (stateSeqPMF pU n u').toReal * T.indicator (fun _ ↦ (1 : ℝ)) (u', xSeq) := fun xSeq ↦ by
      simp_rw [show ∀ c : Msg → Key → Fin J → (Fin n → U),
        T.indicator (fun p ↦ (dmcExtend n W_XU (c m k j) p.2).toReal) (c m' k j', xSeq) =
          (dmcExtend n W_XU (c m k j) xSeq).toReal *
            T.indicator (fun _ ↦ (1 : ℝ)) (c m' k j', xSeq) from fun c ↦ by
        by_cases hin : (c m' k j', xSeq) ∈ T <;> simp [hin]]
      rw [sum_codebook_pair_prod_mul pU m k j m' j' hne
        (fun u ↦ (dmcExtend n W_XU u xSeq).toReal)
        (fun u' ↦ T.indicator (fun _ ↦ (1 : ℝ)) (u', xSeq)),
        ← channelOutputPMF_pi_dmcExtend, toReal_channelOutputPMF_apply, stateSeqPMF_def]
    simp_rw [hx, Finset.mul_sum]; rw [Finset.sum_comm, ← Fintype.sum_prod_type' (f := fun u' xSeq ↦
      (PMF.pi (fun _ : Fin n ↦ channelOutputPMF pU W_XU) xSeq).toReal *
        ((stateSeqPMF pU n u').toReal * T.indicator (fun _ ↦ (1 : ℝ)) (u', xSeq)))]
    refine Finset.sum_congr rfl fun ⟨u', xSeq⟩ _ ↦ ?_
    by_cases hin : (u', xSeq) ∈ T
    · simp [Set.indicator_of_mem hin, stateSeqPMF_def]; ring
    · simp [Set.indicator_of_notMem hin]
  have hf_nn : 0 ≤ falsePair := Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg
    (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) _
  calc _ ≤ w * ∑ _m : Msg, ∑ _k : Key, ∑ _j : Fin J,
          (trueErr + ((Fintype.card Msg : ℝ) * (J : ℝ)) * falsePair) := by
          refine (Finset.sum_le_sum fun c _ ↦
            mul_le_mul_of_nonneg_left (hsplit_c c) ENNReal.toReal_nonneg).trans ?_
          change (∑ c, (codePMF c).toReal * (w * _)) ≤ _
          simp_rw [mul_left_comm (codePMF _).toReal w, ← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun m _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_le_sum fun j _ ↦ ?_
          simp_rw [mul_add, Finset.sum_add_distrib, hE_true m k j]
          gcongr; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine (Finset.sum_le_sum fun m' _ ↦ ?_).trans_eq
            (show (∑ _m' : Msg, (J : ℝ) * falsePair) =
                ((Fintype.card Msg : ℝ) * (J : ℝ)) * falsePair by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc])
          rw [Finset.sum_comm]
          refine (Finset.sum_le_sum fun j' _ ↦ ?_).trans_eq
            (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
          by_cases hne : (m', j') ≠ (m, j)
          · simp_rw [ite_eq_left_iff.mpr fun h ↦ (h hne).elim, hE_false m k j m' j' hne, le_rfl]
          · simp_rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, mul_zero,
              Finset.sum_const_zero, hf_nn]
    _ = trueErr + ((Fintype.card Msg : ℝ) * (J : ℝ)) * falsePair := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, w]
          field_simp [hM.ne', hK.ne', hJpos.ne']

/-- Expected decoding error probability under `idealJointPMF` converges to `0` when
`R + R₀ < I(U; X)` (`appendix.tex:70-73`). -/
theorem ideal_error_prob_tendsto_zero {U S X : Type*} [Fintype U] [Fintype S] [Fintype X]
    (Msg Key : ℕ → Type*) [∀ n, Fintype (Msg n)] [∀ n, DecidableEq (Msg n)]
    [∀ n, Nonempty (Msg n)] [∀ n, Fintype (Key n)] [∀ n, DecidableEq (Key n)]
    [∀ n, Nonempty (Key n)]
    (pS : PMF S) (pUGivenS : DiscreteChannel S U) (W_XUS : DiscreteChannel (U × S) X)
    (J : ℕ → ℕ) [∀ n, NeZero (J n)] {R R₀ C : ℝ}
    (hRate : R + R₀ < miUX (singleLetterJointPMF pS pUGivenS W_XUS))
    (hMJ : ∀ᶠ (n : ℕ) in atTop,
      ((Fintype.card (Msg n) : ℝ) * (J n : ℝ)) ≤ C * (2 : ℝ) ^ ((n : ℝ) * (R + R₀))) :
    let pU := channelOutputPMF pS pUGivenS
    let W_SU := singleLetterCondS pS pUGivenS
    let W_XU := singleLetterCondX pS pUGivenS W_XUS
    let Hsum := pmfEntropyBase 2 pU + pmfEntropyBase 2 (channelOutputPMF pU W_XU) +
      pmfEntropyBase 2 (channelJointPMF pU W_XU)
    let ε := (channelMutualInfo pU W_XU - (R + R₀)) / (2 * (Hsum + 1))
    0 < ε ∧
    Tendsto (fun n : ℕ ↦
      ∑ c : Msg n → Key n → Fin (J n) → (Fin n → U),
        (PMF.pi (fun _ : Msg n ↦ PMF.pi fun _ : Key n ↦
          PMF.pi fun _ : Fin (J n) ↦ stateSeqPMF pU n) c).toReal *
          ∑ z : Msg n × Key n × Fin (J n) × (Fin n → S) × (Fin n → U) × (Fin n → X),
            (typicalityErrorEvent pU W_XU ε c).indicator
              (fun z ↦ (idealJointPMF n W_SU W_XUS c z).toReal) z)
      atTop (nhds 0) := by
  classical
  intro pU W_SU W_XU Hsum ε
  have hmi : channelMutualInfo pU W_XU = miUX (singleLetterJointPMF pS pUGivenS W_XUS) :=
    (miUX_singleLetter pS pUGivenS W_XUS).symm
  have hH_nn : 0 ≤ Hsum := add_nonneg (add_nonneg (pmfEntropyBase_nonneg _ _)
    (pmfEntropyBase_nonneg _ _)) (pmfEntropyBase_nonneg _ _)
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr (hmi ▸ hRate)) (by linarith)
  refine ⟨hε_pos, ?_⟩
  let δ : ℝ := (channelMutualInfo pU W_XU - (R + R₀)) / 2
  have hδ_pos : 0 < δ := half_pos (sub_pos.mpr (hmi ▸ hRate))
  have hexp_le : (R + R₀) - (channelMutualInfo pU W_XU - ε * Hsum) ≤ -δ := by
    have hεH : ε * Hsum ≤ (channelMutualInfo pU W_XU - (R + R₀)) / 2 := by
      dsimp [ε]; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 2 * (Hsum + 1))]
      nlinarith [sub_pos.mpr (hmi ▸ hRate)]
    dsimp [δ]; linarith
  have ht_false : Tendsto (fun n : ℕ ↦ ((Fintype.card (Msg n) : ℝ) * (J n : ℝ)) *
      ∑ z : (Fin n → U) × (Fin n →
        X), (jointLetterTypicalSet n (channelJointPMF pU W_XU) ε).indicator
        (fun z ↦ (PMF.pi (fun _ : Fin n ↦ pU) z.1).toReal *
          (PMF.pi (fun _ : Fin n ↦ channelOutputPMF pU W_XU) z.2).toReal) z) atTop (nhds 0) := by
    have ht_pow : Tendsto (fun n : ℕ ↦ C * ((2 : ℝ) ^ (-δ)) ^ n) atTop (nhds 0) := by
      have h2lt : (2 : ℝ) ^ (-δ) < 1 := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
          (neg_lt_zero.mpr hδ_pos)
      simpa using (tendsto_const_nhds (x := C)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _) h2lt)
    refine squeeze_zero' (Eventually.of_forall fun n ↦ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg
        (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) _)) ?_ ht_pow
    filter_upwards [hMJ] with n hMJn
    have hMJ_nn : 0 ≤ C * (2 : ℝ) ^ ((n : ℝ) * (R + R₀)) :=
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans hMJn
    have hC : 0 ≤ C := nonneg_of_mul_nonneg_left hMJ_nn (Real.rpow_pos_of_pos (by norm_num) _)
    calc _ ≤ (C * (2 : ℝ) ^ ((n : ℝ) * (R + R₀))) *
          (2 : ℝ) ^ (-(n : ℝ) * (channelMutualInfo pU W_XU - ε * Hsum)) :=
          mul_le_mul hMJn (indep_mem_jointLetterTypicalSet_channelJointPMF_prob_le n pU W_XU ε)
            (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg
              (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) _) hMJ_nn
      _ = C * (2 : ℝ) ^ ((n : ℝ) * ((R + R₀) - (channelMutualInfo pU W_XU - ε * Hsum))) := by
          rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 2; ring
      _ ≤ C * ((2 : ℝ) ^ (-δ)) ^ n := by
          refine mul_le_mul_of_nonneg_left ?_ hC
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (-δ)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg n))
  refine squeeze_zero' (Eventually.of_forall fun n ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ ↦
      Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _))
    (Eventually.of_forall fun n ↦ ideal_error_prob_pointwise_bound n (J n) pS pUGivenS W_XUS ε)
    (by simpa using (tendsto_prob_not_mem_jointLetterTypicalSet_zero (channelJointPMF pU W_XU)
      hε_pos).add ht_false)

/-- Expected decoding error probability under `tildeJointPMF` converges to `0` when
`I(U; S) < R₀` and `R + R₀ < I(U; X)` (`appendix.tex:78-81`). -/
theorem tilde_error_prob_tendsto_zero {U S X : Type*} [Fintype U] [Fintype S] [Fintype X]
    (Msg Key : ℕ → Type*) [∀ n, Fintype (Msg n)] [∀ n, DecidableEq (Msg n)]
    [∀ n, Nonempty (Msg n)] [∀ n, Fintype (Key n)] [∀ n, DecidableEq (Key n)]
    [∀ n, Nonempty (Key n)]
    (pS : PMF S) (pUGivenS : DiscreteChannel S U) (W_XUS : DiscreteChannel (U × S) X)
    (J : ℕ → ℕ) [∀ n, NeZero (J n)] {R R₀ C : ℝ}
    (hR₀_low : miUS (singleLetterJointPMF pS pUGivenS W_XUS) < R₀)
    (hR₀_high : R + R₀ < miUX (singleLetterJointPMF pS pUGivenS W_XUS))
    (hJ_low : ∀ᶠ (n : ℕ) in atTop, (2 : ℝ) ^ ((n : ℝ) * R₀) ≤ (J n : ℝ))
    (hMJ : ∀ᶠ (n : ℕ) in atTop,
      ((Fintype.card (Msg n) : ℝ) * (J n : ℝ)) ≤ C * (2 : ℝ) ^ ((n : ℝ) * (R + R₀))) :
    let pU := channelOutputPMF pS pUGivenS
    let W_SU := singleLetterCondS pS pUGivenS
    let W_XU := singleLetterCondX pS pUGivenS W_XUS
    let Hsum := pmfEntropyBase 2 pU + pmfEntropyBase 2 (channelOutputPMF pU W_XU) +
      pmfEntropyBase 2 (channelJointPMF pU W_XU)
    let ε := (channelMutualInfo pU W_XU - (R + R₀)) / (2 * (Hsum + 1))
    0 < ε ∧
    Tendsto (fun n : ℕ ↦
      ∑ c : Msg n → Key n → Fin (J n) → (Fin n → U),
        (PMF.pi (fun _ : Msg n ↦ PMF.pi fun _ : Key n ↦
          PMF.pi fun _ : Fin (J n) ↦ stateSeqPMF pU n) c).toReal *
          ∑ z : Msg n × Key n × Fin (J n) × (Fin n → S) × (Fin n → U) × (Fin n → X),
            (typicalityErrorEvent pU W_XU ε c).indicator
              (fun z ↦ (tildeJointPMF n pS W_SU W_XUS c z).toReal) z)
      atTop (nhds 0) := by
  classical
  intro pU W_SU W_XU Hsum ε
  have hmiS : channelMutualInfo pU W_SU = miUS (singleLetterJointPMF pS pUGivenS W_XUS) :=
    (miUS_singleLetter pS pUGivenS W_XUS).symm
  obtain ⟨ε_pos, hideal⟩ :=
    ideal_error_prob_tendsto_zero Msg Key pS pUGivenS W_XUS J hR₀_high hMJ
  obtain ⟨σ₁, hσ₁, htv⟩ := expected_pmfTVDist_tilde_ideal_le_exp Msg Key pU pS W_SU W_XUS
    (channelOutputPMF_singleLetterCondS pS pUGivenS) (hmiS ▸ hR₀_low) J hJ_low
  let codePMF : ∀ n, PMF (Msg n → Key n → Fin (J n) → (Fin n → U)) := fun n ↦
    PMF.pi fun _ : Msg n ↦ PMF.pi fun _ : Key n ↦ PMF.pi fun _ : Fin (J n) ↦ stateSeqPMF pU n
  let fId : ℕ → ℝ := fun n ↦ ∑ c, (codePMF n c).toReal *
    ∑ z, (typicalityErrorEvent (S := S) pU W_XU ε c).indicator
      (fun z ↦ (idealJointPMF n W_SU W_XUS c z).toReal) z
  have hlim : Tendsto (fun n ↦ fId n + Real.exp (-σ₁ * n)) atTop (nhds 0) := by
    simpa only [add_zero] using hideal.add (tendsto_exp_neg_mul_nat hσ₁)
  refine ⟨ε_pos, squeeze_zero' (Eventually.of_forall fun n ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ ↦
      Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _)) ?_ hlim⟩
  filter_upwards [htv] with n htv_n
  calc _ ≤ ∑ c, (codePMF n c).toReal *
          ((∑ z, (typicalityErrorEvent (S := S) pU W_XU ε c).indicator
            (fun z ↦ (idealJointPMF n W_SU W_XUS c z).toReal) z) +
            pmfTVDist (tildeJointPMF n pS W_SU W_XUS c) (idealJointPMF n W_SU W_XUS c)) :=
          Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (by
            linarith [(abs_le.mp (abs_tilde_sub_ideal_event_le_tvDist
              (tildeJointPMF n pS W_SU W_XUS c) (idealJointPMF n W_SU W_XUS c)
              (typicalityErrorEvent (S := S) pU W_XU ε c))).2]) ENNReal.toReal_nonneg
    _ = fId n + ∑ c, (codePMF n c).toReal *
          pmfTVDist (tildeJointPMF n pS W_SU W_XUS c) (idealJointPMF n W_SU W_XUS c) := by
          simp_rw [mul_add, Finset.sum_add_distrib]; rfl
    _ ≤ _ := add_le_add le_rfl htv_n

end TypicalityDecoding

/-! ### 3. Bin code distribution, deterministic code, and expectations (`appendix.tex:83`) -/

section BinModel

/-- Single `(m, k)` bin law drawing `J` i.i.d. codewords `c : Fin J → (Fin n → U)` from `p_U^n`
and independent likelihood-encoder choices `j*(s^n) ~ likelihoodEncPMF` per `s^n`. -/
def binPMF {U S : Type*} [Fintype S] (n : ℕ) {J : ℕ} [NeZero J] (pU : PMF U)
    (W_SU : DiscreteChannel U S) : PMF ((Fin J → (Fin n → U)) × ((Fin n → S) → Fin J)) :=
  (PMF.pi fun _ : Fin J ↦ stateSeqPMF pU n).bind fun c ↦
    (PMF.pi fun sSeq : Fin n → S ↦ likelihoodEncPMF n W_SU c sSeq).map fun jStar ↦ (c, jStar)

/-- Definitional unfolding of `binPMF`. -/
lemma binPMF_def {U S : Type*} [Fintype S] (n : ℕ) {J : ℕ} [NeZero J] (pU : PMF U)
    (W_SU : DiscreteChannel U S) :
    binPMF n (J := J) pU W_SU =
      (PMF.pi fun _ : Fin J ↦ stateSeqPMF pU n).bind fun c ↦
        (PMF.pi fun sSeq : Fin n → S ↦ likelihoodEncPMF n W_SU c sSeq).map fun jStar ↦
          (c, jStar) := by rfl

/-- Pointwise evaluation of `binPMF`. -/
@[simp, grind =]
theorem binPMF_apply {U S : Type*} [Fintype S] (n : ℕ) {J : ℕ} [NeZero J] (pU : PMF U)
    (W_SU : DiscreteChannel U S) (c : Fin J → (Fin n → U)) (jStar : (Fin n → S) → Fin J) :
    binPMF n (J := J) pU W_SU (c, jStar) =
      PMF.pi (fun _ : Fin J ↦ stateSeqPMF pU n) c *
        PMF.pi (fun sSeq : Fin n → S ↦ likelihoodEncPMF n W_SU c sSeq) jStar := by
  classical
  rw [binPMF_def, PMF.bind_apply, tsum_eq_single c (fun _ h ↦ by simp [Ne.symm h]),
    PMF.map_apply, tsum_eq_single jStar (fun _ h ↦ by simp [Ne.symm h])]
  simp

/-- Induced `(S^n, X^n)` distribution of a single `(m, k)` bin `(c, j*)`. -/
def binJointPMF {U S X : Type*} (n : ℕ) {J : ℕ} (pS : PMF S)
    (W_XUS : DiscreteChannel (U × S) X)
    (b : (Fin J → (Fin n → U)) × ((Fin n → S) → Fin J)) :
    PMF ((Fin n → S) × (Fin n → X)) :=
  channelJointPMF (stateSeqPMF pS n) fun sSeq ↦
    dmcExtend n W_XUS (fun i ↦ (b.1 (b.2 sSeq) i, sSeq i))

/-- Definitional unfolding of `binJointPMF`. -/
lemma binJointPMF_def {U S X : Type*} (n : ℕ) {J : ℕ} (pS : PMF S)
    (W_XUS : DiscreteChannel (U × S) X)
    (b : (Fin J → (Fin n → U)) × ((Fin n → S) → Fin J)) :
    binJointPMF n pS W_XUS b =
      channelJointPMF (stateSeqPMF pS n) fun sSeq ↦
        dmcExtend n W_XUS (fun i ↦ (b.1 (b.2 sSeq) i, sSeq i)) := by rfl

/-- Pointwise evaluation of `binJointPMF`. -/
@[simp, grind =]
theorem binJointPMF_apply {U S X : Type*} (n : ℕ) {J : ℕ} (pS : PMF S)
    (W_XUS : DiscreteChannel (U × S) X) (b : (Fin J → (Fin n → U)) × ((Fin n → S) → Fin J))
    (sSeq : Fin n → S) (xSeq : Fin n → X) :
    binJointPMF n pS W_XUS b (sSeq, xSeq) =
      stateSeqPMF pS n sSeq * dmcExtend n W_XUS (fun i ↦ (b.1 (b.2 sSeq) i, sSeq i)) xSeq := by
  rw [binJointPMF_def, channelJointPMF_apply]

/-- Key-averaged `(S^n, X^n)` distribution for a fixed message over `2^r` bins. -/
def binAvgPMF {U S X : Type*} (n r : ℕ) {J : ℕ} (pS : PMF S)
    (W_XUS : DiscreteChannel (U × S) X)
    (bs : (Fin r → Bool) → (Fin J → (Fin n → U)) × ((Fin n → S) → Fin J)) :
    PMF ((Fin n → S) × (Fin n → X)) :=
  (PMF.uniformFintype (Fin r → Bool)).bind fun k ↦ binJointPMF n pS W_XUS (bs k)

/-- Definitional unfolding of `binAvgPMF`. -/
lemma binAvgPMF_def {U S X : Type*} (n r : ℕ) {J : ℕ} (pS : PMF S)
    (W_XUS : DiscreteChannel (U × S) X)
    (bs : (Fin r → Bool) → (Fin J → (Fin n → U)) × ((Fin n → S) → Fin J)) :
    binAvgPMF n r pS W_XUS bs =
      (PMF.uniformFintype (Fin r → Bool)).bind fun k ↦ binJointPMF n pS W_XUS (bs k) := by rfl

/-- Real-valued pointwise formula for `binAvgPMF`. -/
theorem toReal_binAvgPMF_apply {U S X : Type*} (n r : ℕ) {J : ℕ} (pS : PMF S)
    (W_XUS : DiscreteChannel (U × S) X)
    (bs : (Fin r → Bool) → (Fin J → (Fin n → U)) × ((Fin n → S) → Fin J))
    (z : (Fin n → S) × (Fin n → X)) :
    (binAvgPMF n r pS W_XUS bs z).toReal =
      (∑ k : Fin r → Bool, (binJointPMF n pS W_XUS (bs k) z).toReal) / (2 : ℝ) ^ r := by
  rw [binAvgPMF_def, PMF.bind_apply, tsum_fintype]
  have hcard : Fintype.card (Fin r → Bool) = 2 ^ r := by simp [Fintype.card_bool]
  simp_rw [PMF.uniformFintype_apply, hcard, ← Finset.mul_sum]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun k _ ↦ (binJointPMF n pS W_XUS (bs k)).apply_ne_top z,
    ← div_eq_inv_mul]
  push_cast; rfl

/-- Deterministic watermarking block code induced by a bin array `bs`. -/
def detWatermarkCode {U S X : Type*} {n ℓ r J : ℕ} (pU : PMF U) (W_XU : DiscreteChannel U X)
    (W_XUS : DiscreteChannel (U × S) X) (ε : ℝ)
    (bs : (Fin ℓ → Bool) → (Fin r → Bool) → (Fin J → (Fin n → U)) × ((Fin n → S) → Fin J)) :
    WatermarkBlockCode X S U n ℓ r where
  encoder sSeq m k := (bs m k).1 ((bs m k).2 sSeq)
  channel p := dmcExtend n W_XUS (fun i ↦ (p.1 i, p.2 i))
  decoder xSeq k := typicalityDecoder pU W_XU ε (fun m' k' ↦ (bs m' k').1) xSeq k

/-- Induced message joint law of `detWatermarkCode` equals `binAvgPMF`. -/
theorem inducedMsgJointPMF_detWatermarkCode {U S X : Type*} {n ℓ r J : ℕ}
    (pS : PMF S) (pU : PMF U) (W_XU : DiscreteChannel U X) (W_XUS : DiscreteChannel (U × S) X)
    (ε : ℝ) (bs : (Fin ℓ → Bool) → (Fin r → Bool) →
      (Fin J → (Fin n → U)) × ((Fin n → S) → Fin J)) (m : Fin ℓ → Bool) :
    inducedMsgJointPMF pS (detWatermarkCode pU W_XU W_XUS ε bs) m =
      binAvgPMF n r pS W_XUS (bs m) := by
  ext ⟨sSeq, xSeq⟩
  rw [inducedMsgJointPMF_apply_eq_mul, inducedChannel_apply, binAvgPMF_def, PMF.bind_apply,
    tsum_fintype]
  have hcard : Fintype.card (Fin r → Bool) = 2 ^ r := by simp [Fintype.card_bool]
  rw [ENNReal.div_eq_inv_mul, Finset.mul_sum, Finset.mul_sum]
  simp_rw [PMF.uniformFintype_apply, hcard, binJointPMF_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp [detWatermarkCode]; ac_rfl

/-- Transport a `WatermarkBlockCode` across an equivalence `U ≃ U'` of auxiliary alphabets. -/
def reindexWatermarkCode {X S U U' : Type*} {n ℓ r : ℕ} (e : U ≃ U')
    (C : WatermarkBlockCode X S U n ℓ r) : WatermarkBlockCode X S U' n ℓ r where
  encoder sSeq m k i := e (C.encoder sSeq m k i)
  channel p := C.channel (fun i ↦ e.symm (p.1 i), p.2)
  decoder := C.decoder

/-- `inducedChannel` is invariant under `reindexWatermarkCode`. -/
theorem inducedChannel_reindexWatermarkCode {X S U U' : Type*} {n ℓ r : ℕ}
    (e : U ≃ U') (C : WatermarkBlockCode X S U n ℓ r) :
    inducedChannel (reindexWatermarkCode e C) = inducedChannel C := by
  funext m; ext sSeq xSeq; simp [inducedChannel_apply, reindexWatermarkCode]

/-- `watermarkAvgError` is invariant under `reindexWatermarkCode`. -/
theorem watermarkAvgError_reindexWatermarkCode {X S U U' : Type*} [Fintype X] [Fintype S]
    {n ℓ r : ℕ} (pS : PMF S) (e : U ≃ U') (C : WatermarkBlockCode X S U n ℓ r) :
    watermarkAvgError pS (reindexWatermarkCode e C) = watermarkAvgError pS C := by
  have hind : inducedCodeJointPMF pS (reindexWatermarkCode e C) = inducedCodeJointPMF pS C := by
    ext ⟨m, k, sSeq, xSeq⟩
    simp [reindexWatermarkCode]
  rw [watermarkAvgError_def, watermarkAvgError_def, hind]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- `watermarkMaxCovertTV` is invariant under `reindexWatermarkCode`. -/
theorem watermarkMaxCovertTV_reindexWatermarkCode {X S U U' : Type*} [Fintype X] [Fintype S]
    {n ℓ r : ℕ} (pS : PMF S) (pXGivenS : DiscreteChannel S X) (e : U ≃ U')
    (C : WatermarkBlockCode X S U n ℓ r) :
    watermarkMaxCovertTV pS pXGivenS (reindexWatermarkCode e C) =
      watermarkMaxCovertTV pS pXGivenS C := by
  have hmsg : ∀ m, inducedMsgJointPMF pS (reindexWatermarkCode e C) m = inducedMsgJointPMF pS C m :=
    fun m ↦ by simp [inducedMsgJointPMF_def, inducedChannel_reindexWatermarkCode]
  simp [watermarkMaxCovertTV_def, watermarkCovertTV_def, hmsg]

private def codeBinEquiv (Msg Key : Type*) (n J : ℕ) (U S : Type*) :
    (Msg → Key → (Fin J → (Fin n → U)) × ((Fin n → S) → Fin J)) ≃
      (Msg → Key → Fin J → (Fin n → U)) × (Msg → Key → (Fin n → S) → Fin J) where
  toFun bs := (fun m k ↦ (bs m k).1, fun m k ↦ (bs m k).2)
  invFun p m k := (p.1 m k, p.2 m k)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Marginalizing `binPMF` at a single state sequence `sSeq` extracts `likelihoodEncPMF`. -/
theorem sum_binPMF_mul_eval {U S : Type*} [Fintype U] [Fintype S] [DecidableEq S]
    {n J : ℕ} [NeZero J] (pU : PMF U) (W_SU : DiscreteChannel U S) (sSeq : Fin n → S)
    (h : (Fin J → (Fin n → U)) → Fin J → ℝ) :
    (∑ b : (Fin J → (Fin n → U)) × ((Fin n → S) → Fin J),
      (binPMF n (J := J) pU W_SU b).toReal * h b.1 (b.2 sSeq)) =
      ∑ c : Fin J → (Fin n → U), (PMF.pi (fun _ : Fin J ↦ stateSeqPMF pU n) c).toReal *
        ∑ j : Fin J, (likelihoodEncPMF n W_SU c sSeq j).toReal * h c j := by
  classical
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp_rw [binPMF_apply, ENNReal.toReal_mul, mul_assoc, ← Finset.mul_sum]
  congr 1; exact sum_pi_eval_mul_fintype (fun s' ↦ likelihoodEncPMF n W_SU c s') (h c) sSeq

/-- Expected `(S^n, X^n)` distribution of a random bin `(c, j*) ~ binPMF`. -/
def expectedBinPMF {U S X : Type*} [Fintype S] (n : ℕ) {J : ℕ} [NeZero J]
    (pU : PMF U) (pS : PMF S) (W_SU : DiscreteChannel U S)
    (W_XUS : DiscreteChannel (U × S) X) : PMF ((Fin n → S) × (Fin n → X)) :=
  (binPMF n (J := J) pU W_SU).bind (binJointPMF n pS W_XUS)

/-- Definitional unfolding of `expectedBinPMF`. -/
lemma expectedBinPMF_def {U S X : Type*} [Fintype S] (n : ℕ) {J : ℕ} [NeZero J]
    (pU : PMF U) (pS : PMF S) (W_SU : DiscreteChannel U S)
    (W_XUS : DiscreteChannel (U × S) X) :
    expectedBinPMF n (J := J) pU pS W_SU W_XUS =
      (binPMF n (J := J) pU W_SU).bind (binJointPMF n pS W_XUS) := by rfl

private lemma tildeJointPMF_unit_map_SX_apply {U S X : Type*} [Finite U] [Finite S] [Finite X]
    {n J : ℕ} [NeZero J] (pS : PMF S) (W_SU : DiscreteChannel U S)
    (W_XUS : DiscreteChannel (U × S) X) (c : Fin J → (Fin n → U))
    (sSeq : Fin n → S) (xSeq : Fin n → X) :
    ((tildeJointPMF n pS W_SU W_XUS (fun _ _ : Unit ↦ c)).map
        (fun z ↦ (z.2.2.2.1, z.2.2.2.2.2))) (sSeq, xSeq) =
      ∑ j : Fin J, stateSeqPMF pS n sSeq * likelihoodEncPMF n W_SU c sSeq j *
        dmcExtend n W_XUS (fun i ↦ (c j i, sSeq i)) xSeq := by
  classical
  let _ := Fintype.ofFinite U; let _ := Fintype.ofFinite S; let _ := Fintype.ofFinite X
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_unique]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_unique]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single_of_mem sSeq (Finset.mem_univ _) fun _ _ hs ↦ by simp [hs.symm],
    Finset.sum_eq_single_of_mem (c j) (Finset.mem_univ _) fun u' _ hu ↦
      Finset.sum_eq_zero fun x' _ ↦ by
        rw [tildeJointPMF_apply_ne n pS W_SU W_XUS (fun _ _ : Unit ↦ c) () () j sSeq hu x']
        simp,
    Finset.sum_eq_single_of_mem xSeq (Finset.mem_univ _) fun _ _ hx ↦ by simp [hx.symm]]
  simp [tildeJointPMF_apply_eq]

private lemma idealJointPMF_unit_map_SX_apply {U S X : Type*} [Finite U] [Finite S] [Finite X]
    {n J : ℕ} [NeZero J] (W_SU : DiscreteChannel U S) (W_XUS : DiscreteChannel (U × S) X)
    (c : Fin J → (Fin n → U)) (sSeq : Fin n → S) (xSeq : Fin n → X) :
    ((idealJointPMF n W_SU W_XUS (fun _ _ : Unit ↦ c)).map
        (fun z ↦ (z.2.2.2.1, z.2.2.2.2.2))) (sSeq, xSeq) =
      ((J : ℝ≥0∞))⁻¹ * ∑ j : Fin J, dmcExtend n W_SU (c j) sSeq *
        dmcExtend n W_XUS (fun i ↦ (c j i, sSeq i)) xSeq := by
  classical
  let _ := Fintype.ofFinite U; let _ := Fintype.ofFinite S; let _ := Fintype.ofFinite X
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_unique]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_unique, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single_of_mem sSeq (Finset.mem_univ _) fun _ _ hs ↦ by simp [hs.symm],
    Finset.sum_eq_single_of_mem (c j) (Finset.mem_univ _) fun u' _ hu ↦
      Finset.sum_eq_zero fun x' _ ↦ by
        rw [idealJointPMF_apply_ne n W_SU W_XUS (fun _ _ : Unit ↦ c) () () j sSeq hu x']
        simp,
    Finset.sum_eq_single_of_mem xSeq (Finset.mem_univ _) fun _ _ hx ↦ by simp [hx.symm]]
  simp [idealJointPMF_apply_eq, mul_assoc]

private lemma expectedBinPMF_eq_bind_tilde {U S X : Type*} [Finite U] [Fintype S] [Finite X]
    (n : ℕ) {J : ℕ} [NeZero J] (pU : PMF U) (pS : PMF S) (W_SU : DiscreteChannel U S)
    (W_XUS : DiscreteChannel (U × S) X) :
    expectedBinPMF n (J := J) pU pS W_SU W_XUS =
      (PMF.pi fun _ : Fin J ↦ stateSeqPMF pU n).bind fun c ↦
        (tildeJointPMF n pS W_SU W_XUS (fun _ _ : Unit ↦ c)).map
          (fun z ↦ (z.2.2.2.1, z.2.2.2.2.2)) := by
  classical
  let _ := Fintype.ofFinite U; let _ := Fintype.ofFinite X
  ext ⟨sSeq, xSeq⟩
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    expectedBinPMF_def, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  simp_rw [ENNReal.toReal_mul, binJointPMF_apply, ENNReal.toReal_mul]
  rw [sum_binPMF_mul_eval pU W_SU sSeq (fun c j ↦ (stateSeqPMF pS n sSeq).toReal *
      (dmcExtend n W_XUS (fun i ↦ (c j i, sSeq i)) xSeq).toReal),
    PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [ENNReal.toReal_mul, tildeJointPMF_unit_map_SX_apply,
    ENNReal.toReal_sum fun j _ ↦ ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)) (PMF.apply_ne_top _ _)]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul]; ring

private lemma bind_ideal_eq_baseJointPMF {U S X : Type*} [Fintype U] [Finite S] [Finite X]
    (n : ℕ) {J : ℕ} [NeZero J] (pS : PMF S) (pXGivenS : DiscreteChannel S X)
    (pUGivenS : DiscreteChannel S U) (W_XUS : DiscreteChannel (U × S) X)
    (hcov : IsCovertSingleLetter pS pXGivenS pUGivenS W_XUS) :
    ((PMF.pi fun _ : Fin J ↦ stateSeqPMF (channelOutputPMF pS pUGivenS) n).bind fun c ↦
      (idealJointPMF n (singleLetterCondS pS pUGivenS) W_XUS (fun _ _ : Unit ↦ c)).map
        (fun z ↦ (z.2.2.2.1, z.2.2.2.2.2))) = baseJointPMF pS pXGivenS n := by
  classical
  let _ := Fintype.ofFinite S; let _ := Fintype.ofFinite X
  let pU := channelOutputPMF pS pUGivenS
  let W_SU := singleLetterCondS pS pUGivenS
  ext ⟨sSeq, xSeq⟩
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  simp_rw [ENNReal.toReal_mul, idealJointPMF_unit_map_SX_apply, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    ENNReal.toReal_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm _ ((J : ℝ)⁻¹), ← Finset.mul_sum]
  have hj : ∀ j : Fin J, (∑ c : Fin J → (Fin n → U),
      (PMF.pi (fun _ : Fin J ↦ stateSeqPMF pU n) c).toReal *
        ((dmcExtend n W_SU (c j) sSeq).toReal *
          (dmcExtend n W_XUS (fun i ↦ (c j i, sSeq i)) xSeq).toReal)) =
      (baseJointPMF pS pXGivenS n (sSeq, xSeq)).toReal := fun j ↦ by
    rw [sum_pi_eval_mul_fintype (fun _ ↦ stateSeqPMF pU n)
      (fun uSeq ↦ (dmcExtend n W_SU uSeq sSeq).toReal *
        (dmcExtend n W_XUS (fun i ↦ (uSeq i, sSeq i)) xSeq).toReal) j]
    simp_rw [stateSeqPMF_apply, dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod,
      ← Finset.prod_mul_distrib, ← Fintype.prod_sum fun (i : Fin n) (u : U) ↦
        (pU u).toReal * ((W_SU u (sSeq i)).toReal * (W_XUS (u, sSeq i) (xSeq i)).toReal)]
    rw [baseJointPMF_apply, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hcov_i := congrArg ENNReal.toReal (isCovertSingleLetter_iff.mp hcov (xSeq i) (sSeq i))
    rw [ENNReal.toReal_sum fun u _ ↦ ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)) (PMF.apply_ne_top _ _),
      ENNReal.toReal_mul] at hcov_i
    rw [ENNReal.toReal_mul, ← hcov_i]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hus := congrArg (fun q : PMF (U × S) ↦ (q (u, sSeq i)).toReal)
      (channelJointPMF_singleLetterCondS pS pUGivenS)
    simp only [channelJointPMF_apply, ENNReal.toReal_mul] at hus
    rw [← mul_assoc]
    have hswap : ((channelJointPMF pS pUGivenS).map Prod.swap (u, sSeq i)).toReal =
        (pS (sSeq i)).toReal * (pUGivenS (sSeq i) u).toReal := by
      have h1 : (channelJointPMF pS pUGivenS).map Prod.swap (u, sSeq i) =
          pS (sSeq i) * pUGivenS (sSeq i) u := by
        rw [PMF.map_apply, tsum_eq_single (sSeq i, u) (fun ⟨s', u'⟩ hne ↦ by
          have : (u, sSeq i) ≠ (u', s') := fun h ↦ hne (by cases h; rfl)
          simp [this])]
        simp [channelJointPMF_apply]
      rw [h1, ENNReal.toReal_mul]
    rw [show (pU u).toReal * (W_SU u (sSeq i)).toReal =
      (pS (sSeq i)).toReal * (pUGivenS (sSeq i) u).toReal from hus.trans hswap,
      ENNReal.toReal_mul, ENNReal.toReal_mul]
  dsimp only [pU, W_SU] at hj
  simp_rw [hj, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne J)), one_mul]

/-- Exponential TV decay of `expectedBinPMF` toward `baseJointPMF` when `I(U; S) < R₀`. -/
theorem expectedBinPMF_tvDist_le_exp {U S X : Type*} [Fintype U] [Fintype S] [Fintype X]
    (pS : PMF S) (pXGivenS : DiscreteChannel S X) (pUGivenS : DiscreteChannel S U)
    (W_XUS : DiscreteChannel (U × S) X) (hcov : IsCovertSingleLetter pS pXGivenS pUGivenS W_XUS)
    {R₀ : ℝ} (hR₀ : miUS (singleLetterJointPMF pS pUGivenS W_XUS) < R₀)
    (J : ℕ → ℕ) [∀ n, NeZero (J n)]
    (hJ : ∀ᶠ (n : ℕ) in atTop, (2 : ℝ) ^ ((n : ℝ) * R₀) ≤ (J n : ℝ)) :
    ∃ σ₁ > 0, ∀ᶠ (n : ℕ) in atTop,
      pmfTVDist (expectedBinPMF n (J := J n) (channelOutputPMF pS pUGivenS) pS
        (singleLetterCondS pS pUGivenS) W_XUS) (baseJointPMF pS pXGivenS n) ≤
        Real.exp (-σ₁ * n) := by
  let pU := channelOutputPMF pS pUGivenS
  let W_SU := singleLetterCondS pS pUGivenS
  have hmi : channelMutualInfo pU W_SU = miUS (singleLetterJointPMF pS pUGivenS W_XUS) :=
    (miUS_singleLetter pS pUGivenS W_XUS).symm
  obtain ⟨σ₁, hσ₁, htv⟩ := expected_pmfTVDist_tilde_ideal_le_exp (fun _ ↦ Unit) (fun _ ↦ Unit)
    pU pS W_SU W_XUS (channelOutputPMF_singleLetterCondS pS pUGivenS) (hmi ▸ hR₀) J hJ
  refine ⟨σ₁, hσ₁, ?_⟩
  filter_upwards [htv] with n htv_n
  rw [expectedBinPMF_eq_bind_tilde n (J := J n) pU pS W_SU W_XUS,
    ← bind_ideal_eq_baseJointPMF n (J := J n) pS pXGivenS pUGivenS W_XUS hcov]
  refine (pmfTVDist_bind_right_le _ _ _).trans ?_
  refine (Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (pmfTVDist_map_le _ _ _)
    ENNReal.toReal_nonneg).trans ?_
  let e : (Fin (J n) → (Fin n → U)) ≃ (Unit → Unit → Fin (J n) → (Fin n → U)) :=
    { toFun := fun c _ _ ↦ c
      invFun := fun f ↦ f () ()
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ by ext _ _; rfl }
  calc _ = ∑ f : Unit → Unit → Fin (J n) → (Fin n → U),
        (PMF.pi (fun _ : Unit ↦ PMF.pi fun _ : Unit ↦
          PMF.pi fun _ : Fin (J n) ↦ stateSeqPMF pU n) f).toReal *
          pmfTVDist (tildeJointPMF n pS W_SU W_XUS f) (idealJointPMF n W_SU W_XUS f) := by
        rw [← e.sum_comp]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hpi : (PMF.pi (fun _ : Unit ↦ PMF.pi fun _ : Unit ↦
            PMF.pi fun _ : Fin (J n) ↦ stateSeqPMF pU n) (e c)) =
            PMF.pi (fun _ : Fin (J n) ↦ stateSeqPMF pU n) c := by
          simp [PMF.pi_apply, e]
        rw [hpi]; rfl
    _ ≤ Real.exp (-σ₁ * n) := htv_n

/-- Expected `watermarkAvgError` over random bins `bs` is bounded by expected `tildeJointPMF`
typicality-decoding error probability over codebooks `c`. -/
theorem expected_watermarkAvgError_detWatermarkCode_le {U S X : Type*}
    [Fintype U] [Fintype S] [Fintype X]
    (n ℓ r J : ℕ) [NeZero J]
    (pS : PMF S) (pU : PMF U) (W_SU : DiscreteChannel U S)
    (W_XU : DiscreteChannel U X) (W_XUS : DiscreteChannel (U × S) X) (ε : ℝ) :
    let binCodePMF := PMF.pi fun _ : Fin ℓ → Bool ↦ PMF.pi fun _ : Fin r → Bool ↦
      binPMF n (J := J) pU W_SU
    let codePMF := PMF.pi fun _ : Fin ℓ → Bool ↦ PMF.pi fun _ : Fin r → Bool ↦
      PMF.pi fun _ : Fin J ↦ stateSeqPMF pU n
    (∑' bs : (Fin ℓ → Bool) → (Fin r → Bool) → (Fin J → (Fin n → U)) × ((Fin n → S) → Fin J),
      (binCodePMF bs).toReal * watermarkAvgError pS (detWatermarkCode pU W_XU W_XUS ε bs)) ≤
      ∑ c : (Fin ℓ → Bool) → (Fin r → Bool) → Fin J → (Fin n → U), (codePMF c).toReal *
        ∑ z : (Fin ℓ → Bool) × (Fin r → Bool) × Fin J × (Fin n → S) × (Fin n → U) × (Fin n → X),
          (typicalityErrorEvent pU W_XU ε c).indicator
            (fun z ↦ (tildeJointPMF n pS W_SU W_XUS c z).toReal) z := by
  classical
  intro binCodePMF codePMF
  let _ : Fintype ((Fin J → (Fin n → U)) × ((Fin n → S) → Fin J)) := Fintype.ofFinite _
  let _ : Fintype ((Fin ℓ → Bool) → (Fin r → Bool) →
      (Fin J → (Fin n → U)) × ((Fin n → S) → Fin J)) := Fintype.ofFinite _
  let _ : Fintype ((Fin ℓ → Bool) → (Fin r → Bool) → (Fin n → S) → Fin J) := inferInstance
  rw [tsum_fintype]
  let jLaw : ((Fin ℓ → Bool) → (Fin r → Bool) → Fin J → (Fin n → U)) →
      PMF ((Fin ℓ → Bool) → (Fin r → Bool) → (Fin n → S) → Fin J) := fun c ↦
    PMF.pi fun m ↦ PMF.pi fun k ↦ PMF.pi fun sSeq ↦ likelihoodEncPMF n W_SU (c m k) sSeq
  have hpi_split : ∀ c jStar,
      (binCodePMF ((codeBinEquiv (Fin ℓ → Bool) (Fin r → Bool) n J U S).symm (c, jStar))).toReal =
        (codePMF c).toReal * (jLaw c jStar).toReal := fun c jStar ↦ by
    rw [← ENNReal.toReal_mul]; congr 1
    simp only [binCodePMF, codePMF, jLaw, PMF.pi_apply, binPMF_apply, codeBinEquiv,
      Equiv.coe_fn_symm_mk]
    simp_rw [Finset.prod_mul_distrib]
  rw [← (codeBinEquiv (Fin ℓ → Bool) (Fin r → Bool) n J U S).symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [hpi_split, mul_assoc]
  have hinner : ∀ c : (Fin ℓ → Bool) → (Fin r → Bool) → Fin J → (Fin n → U),
      (∑ jStar : (Fin ℓ → Bool) → (Fin r → Bool) → (Fin n → S) → Fin J,
        (jLaw c jStar).toReal * watermarkAvgError pS (detWatermarkCode pU W_XU W_XUS ε
          ((codeBinEquiv (Fin ℓ → Bool) (Fin r → Bool) n J U S).symm (c, jStar)))) ≤
      ∑ z : (Fin ℓ → Bool) × (Fin r → Bool) × Fin J × (Fin n → S) × (Fin n → U) × (Fin n → X),
        (typicalityErrorEvent pU W_XU ε c).indicator
          (fun z ↦ (tildeJointPMF n pS W_SU W_XUS c z).toReal) z := fun c ↦ by
    have heq_code : ∀ jStar,
        watermarkAvgError pS (detWatermarkCode pU W_XU W_XUS ε
          ((codeBinEquiv (Fin ℓ → Bool) (Fin r → Bool) n J U S).symm (c, jStar))) =
        ∑ m : Fin ℓ → Bool, ∑ k : Fin r → Bool, ∑ sSeq : Fin n → S, ∑ xSeq : Fin n → X,
          if typicalityDecoder pU W_XU ε c xSeq k ≠ m then
            ((Fintype.card (Fin ℓ → Bool) : ℝ))⁻¹ * ((Fintype.card (Fin r → Bool) : ℝ))⁻¹ *
              (stateSeqPMF pS n sSeq).toReal *
              (dmcExtend n W_XUS (fun i ↦ (c m k (jStar m k sSeq) i, sSeq i)) xSeq).toReal
          else 0 := fun jStar ↦ by
      rw [watermarkAvgError_def, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun sSeq _ ↦ Finset.sum_congr rfl fun xSeq _ ↦ ?_
      have hcardM : (Fintype.card (Fin ℓ → Bool) : ℝ) = ((2 ^ ℓ : ℕ) : ℝ) := by
        simp [Fintype.card_bool]
      have hcardK : (Fintype.card (Fin r → Bool) : ℝ) = ((2 ^ r : ℕ) : ℝ) := by
        simp [Fintype.card_bool]
      by_cases hdec : typicalityDecoder pU W_XU ε c xSeq k ≠ m
      · have hdec' : (detWatermarkCode pU W_XU W_XUS ε
            ((codeBinEquiv (Fin ℓ → Bool) (Fin r → Bool) n J U S).symm (c, jStar))).decoder
            xSeq k ≠ m := hdec
        rw [ite_eq_left_iff.mpr fun h ↦ (h hdec').elim,
          ite_eq_left_iff.mpr fun h ↦ (h hdec).elim,
          inducedCodeJointPMF_apply_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          ENNReal.toReal_natCast, hcardM, hcardK]; rfl
      · have hdec' : ¬(detWatermarkCode pU W_XU W_XUS ε
            ((codeBinEquiv (Fin ℓ → Bool) (Fin r → Bool) n J U S).symm (c, jStar))).decoder
            xSeq k ≠ m := hdec
        rw [ite_eq_right_iff.mpr fun h ↦ (hdec' h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hdec h).elim]
    simp_rw [heq_code, Finset.mul_sum]; rw [Finset.sum_comm]
    have hm_sum : ∀ m : Fin ℓ → Bool, (∑ jStar, ∑ k : Fin r → Bool, ∑ sSeq : Fin n → S,
        ∑ xSeq : Fin n → X,
        (jLaw c jStar).toReal * if typicalityDecoder pU W_XU ε c xSeq k ≠ m then
          ((Fintype.card (Fin ℓ → Bool) : ℝ))⁻¹ * ((Fintype.card (Fin r → Bool) : ℝ))⁻¹ *
            (stateSeqPMF pS n sSeq).toReal *
            (dmcExtend n W_XUS (fun i ↦ (c m k (jStar m k sSeq) i, sSeq i)) xSeq).toReal
        else 0) =
        ∑ k : Fin r → Bool, ∑ j : Fin J, ∑ sSeq : Fin n → S, ∑ xSeq : Fin n → X,
          if typicalityDecoder pU W_XU ε c xSeq k ≠ m then
            (tildeJointPMF n pS W_SU W_XUS c (m, k, j, sSeq, c m k j, xSeq)).toReal
          else 0 := fun m ↦ by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun sSeq _ ↦ ?_
      rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun xSeq _ ↦ ?_
      by_cases herr : typicalityDecoder pU W_XU ε c xSeq k ≠ m
      · simp_rw [ite_eq_left_iff.mpr fun h ↦ (h herr).elim]
        let f0 : Fin J → ℝ := fun j ↦
          ((Fintype.card (Fin ℓ → Bool) : ℝ))⁻¹ * ((Fintype.card (Fin r → Bool) : ℝ))⁻¹ *
            (stateSeqPMF pS n sSeq).toReal *
            (dmcExtend n W_XUS (fun i ↦ (c m k j i, sSeq i)) xSeq).toReal
        rw [sum_pi_eval_mul_fintype (fun m' ↦ PMF.pi fun k' ↦ PMF.pi fun s' ↦
            likelihoodEncPMF n W_SU (c m' k') s') (fun jm ↦ f0 (jm k sSeq)) m,
          sum_pi_eval_mul_fintype (fun k' ↦ PMF.pi fun s' ↦
            likelihoodEncPMF n W_SU (c m k') s') (fun jk ↦ f0 (jk sSeq)) k,
          sum_pi_eval_mul_fintype (fun s' ↦ likelihoodEncPMF n W_SU (c m k) s') f0 sSeq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [f0]
        rw [tildeJointPMF_apply_eq, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          ENNReal.toReal_natCast]; ring
      · simp [herr]
    refine (Finset.sum_congr rfl fun m _ ↦ hm_sum m).trans_le ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun sSeq _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine le_trans ?_ (Finset.single_le_sum (f := fun uSeq ↦
        ∑ xSeq : Fin n → X, (typicalityErrorEvent pU W_XU ε c).indicator
          (fun z ↦ (tildeJointPMF n pS W_SU W_XUS c z).toReal) (m, k, j, sSeq, uSeq, xSeq))
        (fun uSeq _ ↦ Finset.sum_nonneg fun xSeq _ ↦
          Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _)
        (Finset.mem_univ (c m k j)))
    refine Finset.sum_le_sum fun xSeq _ ↦ ?_
    by_cases herr : typicalityDecoder pU W_XU ε c xSeq k ≠ m
    · rw [ite_eq_left_iff.mpr fun h ↦ (h herr).elim, Set.indicator_of_mem]
      exact mem_typicalityErrorEvent_of_typicalityDecoder_ne
        (m, k, j, sSeq, c m k j, xSeq) herr
    · rw [ite_eq_right_iff.mpr fun h ↦ (herr h).elim]
      exact Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _
  exact Finset.sum_le_sum fun c _ ↦ by
    rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hinner c) ENNReal.toReal_nonneg

end BinModel

end Papers.arxiv_2605_16709

end

end
