module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidong Guo, Tyler Kann, Teodora Baluta,
   Matthieu R. Bloch, "Covert Multi-bit LLM Watermarking: An Information Theory and Coding
   Approach", arXiv:2605.16709 (v2), https://arxiv.org/abs/2605.16709. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16709.Model
public import PaperLib.InformationTheory.ChannelCapacity.SoftCovering

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Likelihood Encoder and Soft-Covering Total-Variation Bounds

Formalization of the soft-covering wrappers, the likelihood encoder `P_{J | M, K, S^n}`,
the induced joint law `\widetilde{P}_{MKJS^n U^n X^n}` vs. ideal joint law
`\widetilde{Q}_{MKJS^n U^n X^n}`, and the exponential TV bound (`TV1`) from `appendix.tex`
(Section A, lines 5–52). All results in this module are proved under standard Lean axioms.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2605_16709

/-! ### 1. Soft covering bounds and total-variation helpers -/

section SoftCoveringAndTV

/-- Expected total-variation soft covering bound (`appendix.tex:18-23`). -/
theorem softCovering_expected_bound {U X : Type*} [Fintype U] [Fintype X]
    (pU : PMF U) (W : DiscreteChannel U X) {R : ℝ} (hR : channelMutualInfo pU W < R)
    (M : ℕ → ℕ) [∀ n, NeZero (M n)]
    (hM : ∀ᶠ (n : ℕ) in atTop, (2 : ℝ) ^ ((n : ℝ) * R) ≤ (M n : ℝ)) :
    ∃ σ > 0, ∀ᶠ (n : ℕ) in atTop,
      (∑ c : Fin (M n) → (Fin n → U),
        (PMF.pi (fun _ : Fin (M n) ↦ stateSeqPMF pU n) c).toReal *
          pmfTVDist (softCoveringOutputPMF n (M n) W c)
            (stateSeqPMF (channelOutputPMF pU W) n)) ≤
        Real.exp (-σ * n) := by
  simpa only [stateSeqPMF_def, pmfTVDist_eq_pmfL1Dist_div_two] using
    softCovering_expected_tvDist_le_exp pU W hR M hM

/-- Doubly-exponential strong soft covering bound (`appendix.tex:24-28`, `eq:stronger_covering`). -/
theorem softCovering_strong_bound {U X : Type*} [Fintype U] [Fintype X]
    (pU : PMF U) (W : DiscreteChannel U X) {R : ℝ} (hR : channelMutualInfo pU W < R)
    (M : ℕ → ℕ) [∀ n, NeZero (M n)]
    (hM : ∀ᶠ (n : ℕ) in atTop, (2 : ℝ) ^ ((n : ℝ) * R) ≤ (M n : ℝ)) :
    ∃ γ₁ > 0, ∃ γ₂ > 0, ∀ᶠ (n : ℕ) in atTop,
      (∑ c : Fin (M n) → (Fin n → U),
        if (1 / Real.sqrt 2) * Real.exp (-γ₁ * n) <
            pmfTVDist (softCoveringOutputPMF n (M n) W c)
              (stateSeqPMF (channelOutputPMF pU W) n)
        then (PMF.pi (fun _ : Fin (M n) ↦ stateSeqPMF pU n) c).toReal
        else 0) ≤
        Real.exp (-Real.exp (γ₂ * n)) := by
  simpa only [stateSeqPMF_def, pmfTVDist_eq_pmfL1Dist_div_two] using
    strong_softCovering_prob_le_exp_exp pU W hR M hM

/-- Total-variation data processing inequality for discrete channels. -/
theorem pmfTVDist_bind_le {X Y : Type*} [Fintype X] [Fintype Y]
    (p q : PMF X) (W : DiscreteChannel X Y) :
    pmfTVDist (p.bind W) (q.bind W) ≤ pmfTVDist p q := by
  rw [pmfTVDist_eq_pmfL1Dist_div_two, pmfTVDist_eq_pmfL1Dist_div_two]
  exact div_le_div_of_nonneg_right (pmfL1Dist_bind_le p q W) (by norm_num)

/-- Total-variation data processing inequality for deterministic maps. -/
theorem pmfTVDist_map_le {X Y : Type*} [Fintype X] [Fintype Y]
    (p q : PMF X) (f : X → Y) :
    pmfTVDist (p.map f) (q.map f) ≤ pmfTVDist p q := by
  rw [pmfTVDist_eq_pmfL1Dist_div_two, pmfTVDist_eq_pmfL1Dist_div_two]
  exact div_le_div_of_nonneg_right (pmfL1Dist_map_le p q f) (by norm_num)

/-- Convexity (Jensen bound) of total-variation distance in the kernel. -/
theorem pmfTVDist_bind_right_le {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (W₁ W₂ : DiscreteChannel X Y) :
    pmfTVDist (p.bind W₁) (p.bind W₂) ≤
      ∑ x : X, (p x).toReal * pmfTVDist (W₁ x) (W₂ x) := by
  rw [pmfTVDist_eq_pmfL1Dist_div_two, pmfL1Dist_def]
  have hbw : ∀ (W : DiscreteChannel X Y) (y : Y),
      ((p.bind W) y).toReal = ∑ x : X, (p x).toReal * (W x y).toReal := fun W y ↦ by
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun x _ ↦ ENNReal.mul_ne_top (p.apply_ne_top x) ((W x).apply_ne_top y)]
    exact Finset.sum_congr rfl fun x _ ↦ ENNReal.toReal_mul
  have h1 : ∀ y : Y, |((p.bind W₁) y).toReal - ((p.bind W₂) y).toReal| ≤
      ∑ x : X, (p x).toReal * |(W₁ x y).toReal - (W₂ x y).toReal| := fun y ↦ by
    rw [hbw W₁ y, hbw W₂ y, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun x _ ↦ ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  calc (∑ y : Y, |((p.bind W₁) y).toReal - ((p.bind W₂) y).toReal|) / 2
      ≤ (∑ y : Y, ∑ x : X, (p x).toReal * |(W₁ x y).toReal - (W₂ x y).toReal|) / 2 :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ h1 y) (by norm_num)
    _ = ∑ x : X, (p x).toReal * pmfTVDist (W₁ x) (W₂ x) := by
          rw [Finset.sum_comm, Finset.sum_div]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.mul_sum, mul_div_assoc, pmfTVDist_eq_pmfL1Dist_div_two, pmfL1Dist_def]

/-- Sup-representation bound `|P(E) - Q(E)| ≤ pmfTVDist P Q` (`appendix.tex:77-79`). -/
theorem abs_tilde_sub_ideal_event_le_tvDist {α : Type*} [Fintype α]
    (P Q : PMF α) (E : Set α) :
    |(∑ a : α, E.indicator (fun x ↦ (P x).toReal) a) -
        (∑ a : α, E.indicator (fun x ↦ (Q x).toReal) a)| ≤ pmfTVDist P Q := by
  classical
  let Δ : α → ℝ := fun a ↦ (P a).toReal - (Q a).toReal
  have hsum0 : ∑ a : α, Δ a = 0 := by
    simp only [Δ, Finset.sum_sub_distrib, P.sum_toReal_eq_one, Q.sum_toReal_eq_one, sub_self]
  have hdiff : (∑ a : α, E.indicator (fun x ↦ (P x).toReal) a) -
      (∑ a : α, E.indicator (fun x ↦ (Q x).toReal) a) = ∑ a : α, E.indicator Δ a := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a ∈ E <;> simp [ha, Δ]
  have hcompl : ∑ a : α, E.indicator Δ a = -(∑ a : α, Eᶜ.indicator Δ a) :=
    eq_neg_of_add_eq_zero_left <| by
      rw [← Finset.sum_add_distrib]
      simp_rw [show ∀ a, E.indicator Δ a + Eᶜ.indicator Δ a = Δ a from
        fun a ↦ congrFun (Set.indicator_self_add_compl E Δ) a]; exact hsum0
  have h2 : 2 * |∑ a : α, E.indicator Δ a| ≤ ∑ a : α, |Δ a| := by
    calc 2 * |∑ a : α, E.indicator Δ a|
        = |∑ a : α, E.indicator Δ a| + |∑ a : α, Eᶜ.indicator Δ a| := by
            conv_lhs => rw [two_mul]; rhs; rw [hcompl, abs_neg]
      _ ≤ (∑ a : α, |E.indicator Δ a|) + (∑ a : α, |Eᶜ.indicator Δ a|) :=
            add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ a : α, |Δ a| := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a ∈ E <;> simp [ha]
  rw [hdiff, pmfTVDist_eq_pmfL1Dist_div_two, pmfL1Dist_def]; linarith

end SoftCoveringAndTV

/-! ### 2. Private `PMF.pi` marginalization helpers -/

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

end PiHelpers

/-! ### 3. Likelihood encoder and ideal vs. induced joint laws (`appendix.tex:5-14, 30-52`) -/

section LikelihoodEncoder

/-- Likelihood encoder conditional distribution `P_{J | M, K, S^n}(j | m, k, s^n)` for a single
sub-bin codebook `c : Fin J → (Fin n → U)` (`appendix.tex:9-11`), falling back to `PMF.pure 0`
when the normalizing denominator vanishes. -/
def likelihoodEncPMF {U S : Type*} (n : ℕ) {J : ℕ} [NeZero J]
    (W_SU : DiscreteChannel U S) (c : Fin J → (Fin n → U)) (sSeq : Fin n → S) : PMF (Fin J) :=
  let denom := ∑ j : Fin J, dmcExtend n W_SU (c j) sSeq
  if h : denom = 0 then PMF.pure 0
  else PMF.ofFintype (fun j ↦ dmcExtend n W_SU (c j) sSeq / denom) (by
    rw [← ENNReal.sum_div]
    exact ENNReal.div_self h
      (ENNReal.sum_ne_top.mpr fun j _ ↦ (dmcExtend n W_SU (c j)).apply_ne_top _))

/-- Definitional unfolding of `likelihoodEncPMF`. -/
lemma likelihoodEncPMF_def {U S : Type*} (n : ℕ) {J : ℕ} [NeZero J]
    (W_SU : DiscreteChannel U S) (c : Fin J → (Fin n → U)) (sSeq : Fin n → S) :
    likelihoodEncPMF n W_SU c sSeq =
      let denom := ∑ j : Fin J, dmcExtend n W_SU (c j) sSeq
      if h : denom = 0 then PMF.pure 0
      else PMF.ofFintype (fun j ↦ dmcExtend n W_SU (c j) sSeq / denom) (by
        rw [← ENNReal.sum_div]
        exact ENNReal.div_self h
          (ENNReal.sum_ne_top.mpr fun j _ ↦ (dmcExtend n W_SU (c j)).apply_ne_top _)) := by rfl

/-- Pointwise evaluation of `likelihoodEncPMF` when the denominator sum is nonzero. -/
theorem likelihoodEncPMF_apply_of_ne_zero {U S : Type*} {n J : ℕ} [NeZero J]
    {W_SU : DiscreteChannel U S} {c : Fin J → (Fin n → U)} {sSeq : Fin n → S}
    (hdenom : ∑ j : Fin J, dmcExtend n W_SU (c j) sSeq ≠ 0) (j : Fin J) :
    likelihoodEncPMF n W_SU c sSeq j =
      dmcExtend n W_SU (c j) sSeq / ∑ ℓ : Fin J, dmcExtend n W_SU (c ℓ) sSeq := by
  rw [likelihoodEncPMF_def]; dsimp only
  split_ifs with h
  · exact (hdenom h).elim
  · simp [PMF.ofFintype_apply]

/-- When the denominator sum vanishes, `likelihoodEncPMF` equals `PMF.pure 0`. -/
theorem likelihoodEncPMF_eq_pure_of_sum_eq_zero {U S : Type*} {n J : ℕ} [NeZero J]
    {W_SU : DiscreteChannel U S} {c : Fin J → (Fin n → U)} {sSeq : Fin n → S}
    (hdenom : ∑ j : Fin J, dmcExtend n W_SU (c j) sSeq = 0) :
    likelihoodEncPMF n W_SU c sSeq = PMF.pure 0 := by
  rw [likelihoodEncPMF_def]; dsimp only
  exact dite_eq_left_iff.mpr fun h ↦ absurd hdenom h

/-- Induced joint distribution `\widetilde{P}_{MKJS^nU^nX^n}` under the likelihood encoder
(`appendix.tex:32`). -/
def tildeJointPMF {U S X Msg Key : Type*} [Fintype Msg] [Nonempty Msg]
    [Fintype Key] [Nonempty Key] (n : ℕ) {J : ℕ} [NeZero J]
    (pS : PMF S) (W_SU : DiscreteChannel U S) (W_XUS : DiscreteChannel (U × S) X)
    (c : Msg → Key → Fin J → (Fin n → U)) :
    PMF (Msg × Key × Fin J × (Fin n → S) × (Fin n → U) × (Fin n → X)) :=
  (PMF.uniformFintype Msg).bind fun m ↦ (PMF.uniformFintype Key).bind fun k ↦
    (stateSeqPMF pS n).bind fun sSeq ↦ (likelihoodEncPMF n W_SU (c m k) sSeq).bind fun j ↦
      (dmcExtend n W_XUS (fun i ↦ (c m k j i, sSeq i))).map fun xSeq ↦
        (m, k, j, sSeq, c m k j, xSeq)

/-- Definitional unfolding of `tildeJointPMF`. -/
lemma tildeJointPMF_def {U S X Msg Key : Type*} [Fintype Msg] [Nonempty Msg]
    [Fintype Key] [Nonempty Key] (n : ℕ) {J : ℕ} [NeZero J]
    (pS : PMF S) (W_SU : DiscreteChannel U S) (W_XUS : DiscreteChannel (U × S) X)
    (c : Msg → Key → Fin J → (Fin n → U)) :
    tildeJointPMF n pS W_SU W_XUS c =
      (PMF.uniformFintype Msg).bind fun m ↦ (PMF.uniformFintype Key).bind fun k ↦
        (stateSeqPMF pS n).bind fun sSeq ↦ (likelihoodEncPMF n W_SU (c m k) sSeq).bind fun j ↦
          (dmcExtend n W_XUS (fun i ↦ (c m k j i, sSeq i))).map fun xSeq ↦
            (m, k, j, sSeq, c m k j, xSeq) := by rfl

/-- Pointwise evaluation of `tildeJointPMF` on the codeword `uSeq = c m k j`. -/
@[simp, grind =]
theorem tildeJointPMF_apply_eq {U S X Msg Key : Type*} [Fintype Msg] [Nonempty Msg]
    [Fintype Key] [Nonempty Key] (n : ℕ) {J : ℕ} [NeZero J]
    (pS : PMF S) (W_SU : DiscreteChannel U S) (W_XUS : DiscreteChannel (U × S) X)
    (c : Msg → Key → Fin J → (Fin n → U))
    (m : Msg) (k : Key) (j : Fin J) (sSeq : Fin n → S) (xSeq : Fin n → X) :
    tildeJointPMF n pS W_SU W_XUS c (m, k, j, sSeq, c m k j, xSeq) =
      ((Fintype.card Msg : ℝ≥0∞))⁻¹ * ((Fintype.card Key : ℝ≥0∞))⁻¹ *
        stateSeqPMF pS n sSeq * likelihoodEncPMF n W_SU (c m k) sSeq j *
        dmcExtend n W_XUS (fun i ↦ (c m k j i, sSeq i)) xSeq := by
  classical
  rw [tildeJointPMF_def, PMF.bind_apply,
    tsum_eq_single m (fun m' hm' ↦ by simp [PMF.bind_apply, PMF.map_apply, Ne.symm hm']),
    PMF.bind_apply, tsum_eq_single k (fun k' hk' ↦ by simp [PMF.bind_apply, PMF.map_apply,
      Ne.symm hk']),
    PMF.bind_apply, tsum_eq_single sSeq (fun s' hs' ↦ by simp [PMF.bind_apply, PMF.map_apply,
      Ne.symm hs']),
    PMF.bind_apply, tsum_eq_single j (fun j' hj' ↦ by simp [PMF.map_apply, Ne.symm hj']),
    PMF.map_apply, tsum_eq_single xSeq (fun x' hx' ↦ by simp [Ne.symm hx'])]
  simp [PMF.uniformFintype_apply, mul_assoc]

/-- Off-codeword entries of `tildeJointPMF` vanish. -/
@[simp]
theorem tildeJointPMF_apply_ne {U S X Msg Key : Type*} [Fintype Msg] [Nonempty Msg]
    [Fintype Key] [Nonempty Key] (n : ℕ) {J : ℕ} [NeZero J]
    (pS : PMF S) (W_SU : DiscreteChannel U S) (W_XUS : DiscreteChannel (U × S) X)
    (c : Msg → Key → Fin J → (Fin n → U))
    (m : Msg) (k : Key) (j : Fin J) (sSeq : Fin n → S) {uSeq : Fin n → U}
    (hu : uSeq ≠ c m k j) (xSeq : Fin n → X) :
    tildeJointPMF n pS W_SU W_XUS c (m, k, j, sSeq, uSeq, xSeq) = 0 := by
  classical
  rw [tildeJointPMF_def, PMF.bind_apply,
    tsum_eq_single m (fun m' hm' ↦ by simp [PMF.bind_apply, PMF.map_apply, Ne.symm hm']),
    PMF.bind_apply, tsum_eq_single k (fun k' hk' ↦ by simp [PMF.bind_apply, PMF.map_apply,
      Ne.symm hk']),
    PMF.bind_apply, tsum_eq_single sSeq (fun s' hs' ↦ by simp [PMF.bind_apply, PMF.map_apply,
      Ne.symm hs']),
    PMF.bind_apply, tsum_eq_single j (fun j' hj' ↦ by simp [PMF.map_apply, Ne.symm hj'])]
  simp [PMF.map_apply, hu]

/-- Ideal joint distribution `\widetilde{Q}_{MKJS^nU^nX^n}` (`appendix.tex:36`). -/
def idealJointPMF {U S X Msg Key : Type*} [Fintype Msg] [Nonempty Msg]
    [Fintype Key] [Nonempty Key] (n : ℕ) {J : ℕ} [NeZero J]
    (W_SU : DiscreteChannel U S) (W_XUS : DiscreteChannel (U × S) X)
    (c : Msg → Key → Fin J → (Fin n → U)) :
    PMF (Msg × Key × Fin J × (Fin n → S) × (Fin n → U) × (Fin n → X)) :=
  (PMF.uniformFintype Msg).bind fun m ↦ (PMF.uniformFintype Key).bind fun k ↦
    (PMF.uniformFintype (Fin J)).bind fun j ↦ (dmcExtend n W_SU (c m k j)).bind fun sSeq ↦
      (dmcExtend n W_XUS (fun i ↦ (c m k j i, sSeq i))).map fun xSeq ↦
        (m, k, j, sSeq, c m k j, xSeq)

/-- Definitional unfolding of `idealJointPMF`. -/
lemma idealJointPMF_def {U S X Msg Key : Type*} [Fintype Msg] [Nonempty Msg]
    [Fintype Key] [Nonempty Key] (n : ℕ) {J : ℕ} [NeZero J]
    (W_SU : DiscreteChannel U S) (W_XUS : DiscreteChannel (U × S) X)
    (c : Msg → Key → Fin J → (Fin n → U)) :
    idealJointPMF n W_SU W_XUS c =
      (PMF.uniformFintype Msg).bind fun m ↦ (PMF.uniformFintype Key).bind fun k ↦
        (PMF.uniformFintype (Fin J)).bind fun j ↦ (dmcExtend n W_SU (c m k j)).bind fun sSeq ↦
          (dmcExtend n W_XUS (fun i ↦ (c m k j i, sSeq i))).map fun xSeq ↦
            (m, k, j, sSeq, c m k j, xSeq) := by rfl

/-- Pointwise evaluation of `idealJointPMF` on the codeword `uSeq = c m k j`. -/
@[simp, grind =]
theorem idealJointPMF_apply_eq {U S X Msg Key : Type*} [Fintype Msg] [Nonempty Msg]
    [Fintype Key] [Nonempty Key] (n : ℕ) {J : ℕ} [NeZero J]
    (W_SU : DiscreteChannel U S) (W_XUS : DiscreteChannel (U × S) X)
    (c : Msg → Key → Fin J → (Fin n → U))
    (m : Msg) (k : Key) (j : Fin J) (sSeq : Fin n → S) (xSeq : Fin n → X) :
    idealJointPMF n W_SU W_XUS c (m, k, j, sSeq, c m k j, xSeq) =
      ((Fintype.card Msg : ℝ≥0∞))⁻¹ * ((Fintype.card Key : ℝ≥0∞))⁻¹ * ((J : ℝ≥0∞))⁻¹ *
        dmcExtend n W_SU (c m k j) sSeq *
        dmcExtend n W_XUS (fun i ↦ (c m k j i, sSeq i)) xSeq := by
  classical
  rw [idealJointPMF_def, PMF.bind_apply,
    tsum_eq_single m (fun m' hm' ↦ by simp [PMF.bind_apply, PMF.map_apply, Ne.symm hm']),
    PMF.bind_apply, tsum_eq_single k (fun k' hk' ↦ by simp [PMF.bind_apply, PMF.map_apply,
      Ne.symm hk']),
    PMF.bind_apply, tsum_eq_single j (fun j' hj' ↦ by simp [PMF.bind_apply, PMF.map_apply,
      Ne.symm hj']),
    PMF.bind_apply, tsum_eq_single sSeq (fun s' hs' ↦ by simp [PMF.map_apply, Ne.symm hs']),
    PMF.map_apply, tsum_eq_single xSeq (fun x' hx' ↦ by simp [Ne.symm hx'])]
  simp [PMF.uniformFintype_apply, Fintype.card_fin, mul_assoc]

/-- Off-codeword entries of `idealJointPMF` vanish. -/
@[simp]
theorem idealJointPMF_apply_ne {U S X Msg Key : Type*} [Fintype Msg] [Nonempty Msg]
    [Fintype Key] [Nonempty Key] (n : ℕ) {J : ℕ} [NeZero J]
    (W_SU : DiscreteChannel U S) (W_XUS : DiscreteChannel (U × S) X)
    (c : Msg → Key → Fin J → (Fin n → U))
    (m : Msg) (k : Key) (j : Fin J) (sSeq : Fin n → S) {uSeq : Fin n → U}
    (hu : uSeq ≠ c m k j) (xSeq : Fin n → X) :
    idealJointPMF n W_SU W_XUS c (m, k, j, sSeq, uSeq, xSeq) = 0 := by
  classical
  rw [idealJointPMF_def, PMF.bind_apply,
    tsum_eq_single m (fun m' hm' ↦ by simp [PMF.bind_apply, PMF.map_apply, Ne.symm hm']),
    PMF.bind_apply, tsum_eq_single k (fun k' hk' ↦ by simp [PMF.bind_apply, PMF.map_apply,
      Ne.symm hk']),
    PMF.bind_apply, tsum_eq_single j (fun j' hj' ↦ by simp [PMF.bind_apply, PMF.map_apply,
      Ne.symm hj']),
    PMF.bind_apply, tsum_eq_single sSeq (fun s' hs' ↦ by simp [PMF.map_apply, Ne.symm hs'])]
  simp [PMF.map_apply, hu]

private def projMKS {U S X Msg Key : Type*} {n J : ℕ}
    (z : Msg × Key × Fin J × (Fin n → S) × (Fin n → U) × (Fin n → X)) :
    Msg × Key × (Fin n → S) := (z.1, z.2.1, z.2.2.2.1)

private lemma idealJointPMF_map_MKS {U S X Msg Key : Type*} [Fintype Msg] [Nonempty Msg]
    [Fintype Key] [Nonempty Key] (n : ℕ) {J : ℕ} [NeZero J]
    (W_SU : DiscreteChannel U S) (W_XUS : DiscreteChannel (U × S) X)
    (c : Msg → Key → Fin J → (Fin n → U)) :
    (idealJointPMF n W_SU W_XUS c).map projMKS =
      (PMF.uniformFintype Msg).bind fun m ↦ (PMF.uniformFintype Key).bind fun k ↦
        (softCoveringOutputPMF n J W_SU (c m k)).map fun sSeq ↦ (m, k, sSeq) := by
  rw [idealJointPMF_def, PMF.map_bind]; congr 1; funext m; rw [PMF.map_bind]; congr 1; funext k
  rw [PMF.map_bind, softCoveringOutputPMF_def, PMF.map_bind]; congr 1; funext j
  rw [PMF.map_bind, ← PMF.bind_pure_comp]; congr 1; funext sSeq
  rw [PMF.map_comp, show projMKS ∘ (fun xSeq : Fin n → X ↦ (m, k, j, sSeq, c m k j, xSeq)) =
    Function.const (Fin n → X) (m, k, sSeq) from rfl, PMF.map_const]; rfl

private lemma bind_uniform_MKS_apply {Msg Key S : Type*} [Fintype Msg] [Nonempty Msg]
    [Fintype Key] [Nonempty Key] {n : ℕ} (f : Msg → Key → PMF (Fin n → S))
    (m : Msg) (k : Key) (sSeq : Fin n → S) :
    ((PMF.uniformFintype Msg).bind fun m' ↦ (PMF.uniformFintype Key).bind fun k' ↦
      (f m' k').map fun s' ↦ (m', k', s')) (m, k, sSeq) =
      ((Fintype.card Msg : ℝ≥0∞))⁻¹ * ((Fintype.card Key : ℝ≥0∞))⁻¹ * f m k sSeq := by
  classical
  rw [PMF.bind_apply, tsum_eq_single m (fun m' hm' ↦ by simp [PMF.bind_apply, PMF.map_apply,
      Ne.symm hm']),
    PMF.bind_apply, tsum_eq_single k (fun k' hk' ↦ by simp [PMF.map_apply, Ne.symm hk']),
    PMF.map_apply, tsum_eq_single sSeq (fun s' hs' ↦ by simp [Ne.symm hs'])]
  simp [PMF.uniformFintype_apply, mul_assoc]

/-- Conditional law of `J` given `(M, K, S^n)` under `idealJointPMF` equals `likelihoodEncPMF`
(`appendix.tex:40`). -/
theorem idealJointPMF_cond_J_eq_likelihoodEncPMF {U S X Msg Key : Type*} [Fintype Msg]
    [Nonempty Msg] [Fintype Key] [Nonempty Key] [Finite U] [Finite S] [Finite X]
    {n J : ℕ} [NeZero J] (W_SU : DiscreteChannel U S) (W_XUS : DiscreteChannel (U × S) X)
    (c : Msg → Key → Fin J → (Fin n → U)) (m : Msg) (k : Key) (sSeq : Fin n → S)
    (hy : (idealJointPMF n W_SU W_XUS c).map (fun z ↦ (z.1, z.2.1, z.2.2.2.1)) (m, k, sSeq) ≠ 0) :
    (((idealJointPMF n W_SU W_XUS c).fiberCond
      (fun z ↦ (z.1, z.2.1, z.2.2.2.1)) (m, k, sSeq) hy).map (fun z ↦ z.2.2.1)) =
      likelihoodEncPMF n W_SU (c m k) sSeq := by
  classical
  let _ := Fintype.ofFinite U; let _ := Fintype.ofFinite S; let _ := Fintype.ofFinite X
  let D := ∑ ℓ : Fin J, dmcExtend n W_SU (c m k ℓ) sSeq
  have hmap_eq : (idealJointPMF n W_SU W_XUS c).map (fun z ↦ (z.1, z.2.1, z.2.2.2.1))
      (m, k, sSeq) = ((Fintype.card Msg : ℝ≥0∞))⁻¹ * ((Fintype.card Key : ℝ≥0∞))⁻¹ *
        (D / (J : ℝ≥0∞)) := by
    change (idealJointPMF n W_SU W_XUS c).map projMKS (m, k, sSeq) = _
    rw [idealJointPMF_map_MKS, bind_uniform_MKS_apply, softCoveringOutputPMF_apply]
  have hdenom : D ≠ 0 := fun h0 ↦ hy (by rw [hmap_eq, h0, ENNReal.zero_div, mul_zero])
  ext j₀; rw [PMF.map_apply, tsum_fintype, likelihoodEncPMF_apply_of_ne_zero hdenom]
  let F := (idealJointPMF n W_SU W_XUS c).fiberCond
    (fun z ↦ (z.1, z.2.1, z.2.2.2.1)) (m, k, sSeq) hy
  have hsum_j : (∑ z, if j₀ = z.2.2.1 then F z else 0) =
      ∑ xSeq : Fin n → X, F (m, k, j₀, sSeq, c m k j₀, xSeq) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem m (Finset.mem_univ _) fun _ _ hm' ↦ by
      simp [F, PMF.fiberCond_apply, hm']]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _) fun _ _ hk' ↦ by
        simp [F, PMF.fiberCond_apply, hk'],
      Finset.sum_eq_single_of_mem j₀ (Finset.mem_univ _) fun _ _ hj' ↦ by simp [hj'.symm],
      Finset.sum_eq_single_of_mem sSeq (Finset.mem_univ _) fun _ _ hs' ↦ by
        simp [F, PMF.fiberCond_apply, hs'],
      Finset.sum_eq_single_of_mem (c m k j₀) (Finset.mem_univ _) fun _ _ hu' ↦ by
        simp [F, PMF.fiberCond_apply, idealJointPMF_apply_ne _ _ _ _ _ _ _ _ hu']]
    simp
  rw [show (∑ b, @ite ℝ≥0∞ (j₀ = b.2.2.1) (Classical.propDecidable _) (F b) 0) =
      ∑ xSeq : Fin n → X, F (m, k, j₀, sSeq, c m k j₀, xSeq) from
    (Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl).trans hsum_j]
  simp only [F, PMF.fiberCond_apply, Set.indicator_apply, Set.mem_preimage,
    Set.mem_singleton_iff, ↓reduceIte, idealJointPMF_apply_eq]
  rw [← Finset.sum_mul, ← Finset.mul_sum,
    show (∑ xSeq : Fin n → X, dmcExtend n W_XUS (fun i ↦ (c m k j₀ i, sSeq i)) xSeq) = 1 from by
      rw [← (dmcExtend n W_XUS (fun i ↦ (c m k j₀ i, sSeq i))).tsum_coe, tsum_fintype],
    mul_one, hmap_eq]
  let u : ℝ≥0∞ := ((Fintype.card Msg : ℝ≥0∞))⁻¹ * ((Fintype.card Key : ℝ≥0∞))⁻¹ * (J : ℝ≥0∞)⁻¹
  have hu0 : u ≠ 0 := mul_ne_zero (mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)))
    (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
  have hutop : u ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)))
    (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne J)))
  have hden : ((Fintype.card Msg : ℝ≥0∞))⁻¹ * ((Fintype.card Key : ℝ≥0∞))⁻¹ * (D / (J : ℝ≥0∞)) =
      u * D := by
    rw [div_eq_mul_inv]; dsimp only [u]; simp only [mul_assoc, mul_left_comm, mul_comm]
  calc (u * dmcExtend n W_SU (c m k j₀) sSeq) /
        (((Fintype.card Msg : ℝ≥0∞))⁻¹ * ((Fintype.card Key : ℝ≥0∞))⁻¹ * (D / (J : ℝ≥0∞)))
      = (u * dmcExtend n W_SU (c m k j₀) sSeq) * (u * D)⁻¹ := by
          rw [hden, div_eq_mul_inv]
    _ = (u * u⁻¹) * (dmcExtend n W_SU (c m k j₀) sSeq * D⁻¹) := by
          rw [ENNReal.mul_inv (Or.inl hu0) (Or.inl hutop)]
          simp only [mul_assoc, mul_left_comm]
    _ = dmcExtend n W_SU (c m k j₀) sSeq / D := by
          rw [ENNReal.mul_inv_cancel hu0 hutop, one_mul, div_eq_mul_inv]

/-- Full joint TV bound between `tildeJointPMF` and `idealJointPMF` (`appendix.tex:44-46`). -/
theorem pmfTVDist_tilde_ideal_joint_le {U S X Msg Key : Type*} [Fintype Msg] [Nonempty Msg]
    [Fintype Key] [Nonempty Key] [Fintype U] [Fintype S] [Fintype X]
    {n J : ℕ} [NeZero J] (pS : PMF S) (W_SU : DiscreteChannel U S)
    (W_XUS : DiscreteChannel (U × S) X) (c : Msg → Key → Fin J → (Fin n → U)) :
    pmfTVDist (tildeJointPMF n pS W_SU W_XUS c) (idealJointPMF n W_SU W_XUS c) ≤
      (∑ m : Msg, ∑ k : Key,
        pmfTVDist (stateSeqPMF pS n) (softCoveringOutputPMF n J W_SU (c m k))) /
        ((Fintype.card Msg : ℝ) * (Fintype.card Key : ℝ)) := by
  classical
  refine le_of_eq ?_
  rw [pmfTVDist_eq_pmfL1Dist_div_two, pmfL1Dist_def, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  let P := tildeJointPMF n pS W_SU W_XUS c
  let Q := idealJointPMF n W_SU W_XUS c
  have hid : ∀ m k j sSeq xSeq, Q (m, k, j, sSeq, c m k j, xSeq) =
      ((Fintype.card Msg : ℝ≥0∞))⁻¹ * ((Fintype.card Key : ℝ≥0∞))⁻¹ *
        softCoveringOutputPMF n J W_SU (c m k) sSeq *
        likelihoodEncPMF n W_SU (c m k) sSeq j *
        dmcExtend n W_XUS (fun i ↦ (c m k j i, sSeq i)) xSeq := fun m k j sSeq xSeq ↦ by
    dsimp [Q]; rw [idealJointPMF_apply_eq, softCoveringOutputPMF_apply]
    by_cases hdenom : ∑ ℓ : Fin J, dmcExtend n W_SU (c m k ℓ) sSeq = 0
    · have hj0 := le_zero_iff.mp ((Finset.single_le_sum (fun _ _ ↦ bot_le)
        (Finset.mem_univ j)).trans_eq hdenom)
      rw [hj0, hdenom, ENNReal.zero_div]; simp
    · rw [likelihoodEncPMF_apply_of_ne_zero hdenom, div_eq_mul_inv, div_eq_mul_inv]
      have htop : ∑ ℓ : Fin J, dmcExtend n W_SU (c m k ℓ) sSeq ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun ℓ _ ↦ (dmcExtend n W_SU (c m k ℓ)).apply_ne_top _
      calc ((Fintype.card Msg : ℝ≥0∞))⁻¹ * ((Fintype.card Key : ℝ≥0∞))⁻¹ * (J : ℝ≥0∞)⁻¹ *
            dmcExtend n W_SU (c m k j) sSeq *
            dmcExtend n W_XUS (fun i ↦ (c m k j i, sSeq i)) xSeq
          = ((Fintype.card Msg : ℝ≥0∞))⁻¹ * ((Fintype.card Key : ℝ≥0∞))⁻¹ * (J : ℝ≥0∞)⁻¹ *
              ((∑ ℓ, dmcExtend n W_SU (c m k ℓ) sSeq) *
                (∑ ℓ, dmcExtend n W_SU (c m k ℓ) sSeq)⁻¹) * dmcExtend n W_SU (c m k j) sSeq *
              dmcExtend n W_XUS (fun i ↦ (c m k j i, sSeq i)) xSeq := by
              rw [ENNReal.mul_inv_cancel hdenom htop, mul_one]
        _ = _ := by simp only [dmcExtend_apply, PMF.pi_apply, mul_assoc, mul_left_comm, mul_comm]
  have hinner : ∀ m k, (∑ j : Fin J, ∑ sSeq : Fin n → S, ∑ uSeq : Fin n → U, ∑ xSeq : Fin n → X,
      |(P (m, k, j, sSeq, uSeq, xSeq)).toReal - (Q (m, k, j, sSeq, uSeq, xSeq)).toReal|) =
      ((Fintype.card Msg : ℝ))⁻¹ * ((Fintype.card Key : ℝ))⁻¹ *
        pmfL1Dist (stateSeqPMF pS n) (softCoveringOutputPMF n J W_SU (c m k)) := fun m k ↦ by
    rw [Finset.sum_comm]
    have hs : ∀ sSeq, (∑ j : Fin J, ∑ uSeq : Fin n → U, ∑ xSeq : Fin n → X,
        |(P (m, k, j, sSeq, uSeq, xSeq)).toReal - (Q (m, k, j, sSeq, uSeq, xSeq)).toReal|) =
        ((Fintype.card Msg : ℝ))⁻¹ * ((Fintype.card Key : ℝ))⁻¹ *
          |(stateSeqPMF pS n sSeq).toReal -
            (softCoveringOutputPMF n J W_SU (c m k) sSeq).toReal| := fun sSeq ↦ by
      have hj : ∀ j : Fin J, (∑ uSeq : Fin n → U, ∑ xSeq : Fin n → X,
          |(P (m, k, j, sSeq, uSeq, xSeq)).toReal - (Q (m, k, j, sSeq, uSeq, xSeq)).toReal|) =
          (((Fintype.card Msg : ℝ))⁻¹ * ((Fintype.card Key : ℝ))⁻¹ *
            |(stateSeqPMF pS n sSeq).toReal -
              (softCoveringOutputPMF n J W_SU (c m k) sSeq).toReal|) *
            (likelihoodEncPMF n W_SU (c m k) sSeq j).toReal := fun j ↦ by
        rw [Finset.sum_eq_single_of_mem (c m k j) (Finset.mem_univ _) fun u' _ hu' ↦ by
          simp [P, Q, tildeJointPMF_apply_ne _ _ _ _ _ _ _ _ _ hu',
            idealJointPMF_apply_ne _ _ _ _ _ _ _ _ hu']]
        have hterm : ∀ xSeq, |(P (m, k, j, sSeq, c m k j, xSeq)).toReal -
              (Q (m, k, j, sSeq, c m k j, xSeq)).toReal| =
            (((Fintype.card Msg : ℝ))⁻¹ * ((Fintype.card Key : ℝ))⁻¹ *
              |(stateSeqPMF pS n sSeq).toReal -
                (softCoveringOutputPMF n J W_SU (c m k) sSeq).toReal| *
              (likelihoodEncPMF n W_SU (c m k) sSeq j).toReal) *
              (dmcExtend n W_XUS (fun i ↦ (c m k j i, sSeq i)) xSeq).toReal := fun xSeq ↦ by
          have hdiff : (P (m, k, j, sSeq, c m k j, xSeq)).toReal -
              (Q (m, k, j, sSeq, c m k j, xSeq)).toReal =
              (((Fintype.card Msg : ℝ))⁻¹ * ((Fintype.card Key : ℝ))⁻¹) *
                ((stateSeqPMF pS n sSeq).toReal -
                  (softCoveringOutputPMF n J W_SU (c m k) sSeq).toReal) *
                ((likelihoodEncPMF n W_SU (c m k) sSeq j).toReal *
                  (dmcExtend n W_XUS (fun i ↦ (c m k j i, sSeq i)) xSeq).toReal) := by
            dsimp [P]; rw [tildeJointPMF_apply_eq, hid]
            simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
              dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod]; ring
          rw [hdiff, abs_mul, abs_mul, abs_of_nonneg (by positivity),
            abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]; ring
        simp_rw [hterm, ← Finset.mul_sum,
          (dmcExtend n W_XUS (fun i ↦ (c m k j i, sSeq i))).sum_toReal_eq_one, mul_one]
      simp_rw [hj, ← Finset.mul_sum,
        (likelihoodEncPMF n W_SU (c m k) sSeq).sum_toReal_eq_one, mul_one]
    simp_rw [hs, ← Finset.mul_sum, pmfL1Dist_def]
  dsimp [P, Q] at hinner
  simp_rw [hinner, ← Finset.mul_sum, pmfTVDist_eq_pmfL1Dist_div_two, div_eq_mul_inv,
    ← Finset.sum_mul]; ring

/-- `(S^n, X^n)` marginal TV bound between `tildeJointPMF` and `idealJointPMF`
(`appendix.tex:44-46`). -/
theorem pmfTVDist_tilde_ideal_le {U S X Msg Key : Type*} [Fintype Msg] [Nonempty Msg]
    [Fintype Key] [Nonempty Key] [Finite U] [Fintype S] [Fintype X]
    {n J : ℕ} [NeZero J] (pS : PMF S) (W_SU : DiscreteChannel U S)
    (W_XUS : DiscreteChannel (U × S) X) (c : Msg → Key → Fin J → (Fin n → U)) :
    pmfTVDist
        ((tildeJointPMF n pS W_SU W_XUS c).map (fun z ↦ (z.2.2.2.1, z.2.2.2.2.2)))
        ((idealJointPMF n W_SU W_XUS c).map (fun z ↦ (z.2.2.2.1, z.2.2.2.2.2))) ≤
      (∑ m : Msg, ∑ k : Key,
        pmfTVDist (stateSeqPMF pS n) (softCoveringOutputPMF n J W_SU (c m k))) /
        ((Fintype.card Msg : ℝ) * (Fintype.card Key : ℝ)) := by
  let _ := Fintype.ofFinite U
  exact (pmfTVDist_map_le _ _ _).trans (pmfTVDist_tilde_ideal_joint_le pS W_SU W_XUS c)

/-- Expected total-variation distance between `tildeJointPMF` and `idealJointPMF` decays
exponentially when `I(U; S) < R₀` and `2^{n R₀} ≤ J n` (`appendix.tex:48-50`, `TV1`). -/
theorem expected_pmfTVDist_tilde_ideal_le_exp {U S X : Type*} [Fintype U] [Fintype S] [Fintype X]
    (Msg Key : ℕ → Type*) [∀ n, Fintype (Msg n)] [∀ n, DecidableEq (Msg n)]
    [∀ n, Nonempty (Msg n)] [∀ n, Fintype (Key n)] [∀ n, DecidableEq (Key n)]
    [∀ n, Nonempty (Key n)]
    (pU : PMF U) (pS : PMF S) (W_SU : DiscreteChannel U S) (W_XUS : DiscreteChannel (U × S) X)
    (hmargin : channelOutputPMF pU W_SU = pS) {R₀ : ℝ} (hR₀ : channelMutualInfo pU W_SU < R₀)
    (J : ℕ → ℕ) [∀ n, NeZero (J n)]
    (hJ : ∀ᶠ (n : ℕ) in atTop, (2 : ℝ) ^ ((n : ℝ) * R₀) ≤ (J n : ℝ)) :
    ∃ σ₁ > 0, ∀ᶠ (n : ℕ) in atTop,
      (∑ c : Msg n → Key n → Fin (J n) → (Fin n → U),
        (PMF.pi (fun _ : Msg n ↦ PMF.pi fun _ : Key n ↦
          PMF.pi fun _ : Fin (J n) ↦ stateSeqPMF pU n) c).toReal *
          pmfTVDist (tildeJointPMF n pS W_SU W_XUS c) (idealJointPMF n W_SU W_XUS c)) ≤
        Real.exp (-σ₁ * n) := by
  classical
  obtain ⟨σ₁, hσ₁, hsc⟩ := softCovering_expected_bound pU W_SU hR₀ J hJ
  refine ⟨σ₁, hσ₁, ?_⟩
  filter_upwards [hsc] with n hsc_n
  let binCodePMF : PMF (Fin (J n) → (Fin n → U)) := PMF.pi fun _ : Fin (J n) ↦ stateSeqPMF pU n
  let keyCodePMF : PMF (Key n → Fin (J n) → (Fin n → U)) := PMF.pi fun _ : Key n ↦ binCodePMF
  let codePMF : PMF (Msg n → Key n → Fin (J n) → (Fin n → U)) :=
    PMF.pi fun _ : Msg n ↦ keyCodePMF
  have hM : (0 : ℝ) < (Fintype.card (Msg n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hK : (0 : ℝ) < (Fintype.card (Key n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmk : ∀ (m : Msg n) (k : Key n), (∑ c, (codePMF c).toReal *
      pmfTVDist (stateSeqPMF pS n) (softCoveringOutputPMF n (J n) W_SU (c m k))) ≤
      Real.exp (-σ₁ * n) := fun m k ↦ by
    rw [sum_pi_eval_mul_fintype (fun _ ↦ keyCodePMF)
      (fun ck ↦ pmfTVDist (stateSeqPMF pS n) (softCoveringOutputPMF n (J n) W_SU (ck k))) m,
      sum_pi_eval_mul_fintype (fun _ ↦ binCodePMF)
        (fun cb ↦ pmfTVDist (stateSeqPMF pS n) (softCoveringOutputPMF n (J n) W_SU cb)) k]
    exact (Finset.sum_le_sum fun cb _ ↦ by rw [pmfTVDist_comm, hmargin]).trans hsc_n
  calc (∑ c, (codePMF c).toReal *
        pmfTVDist (tildeJointPMF n pS W_SU W_XUS c) (idealJointPMF n W_SU W_XUS c))
      ≤ (∑ m : Msg n, ∑ k : Key n, ∑ c, (codePMF c).toReal *
          pmfTVDist (stateSeqPMF pS n) (softCoveringOutputPMF n (J n) W_SU (c m k))) /
          ((Fintype.card (Msg n) : ℝ) * (Fintype.card (Key n) : ℝ)) := by
          refine (Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
            (pmfTVDist_tilde_ideal_joint_le pS W_SU W_XUS c) ENNReal.toReal_nonneg).trans_eq ?_
          simp_rw [mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]; congr 1
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ ≤ Real.exp (-σ₁ * n) := by
          rw [div_le_iff₀ (mul_pos hM hK)]
          exact (Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun k _ ↦ hmk m k).trans_eq
            (by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc, mul_comm])

end LikelihoodEncoder

end Papers.arxiv_2605_16709

end

end
