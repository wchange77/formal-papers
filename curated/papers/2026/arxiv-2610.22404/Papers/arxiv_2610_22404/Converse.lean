module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fubin Yan, Ruxuan Dong, Ruoxuan Shi, Duolei
   Wang, Kenneth W. Shum, "Aligning Information Theory and Formal Verification: A Lean
   Formalization of Rate-Distortion Theory", arXiv:2610.22404 (v1),
   https://arxiv.org/abs/2610.22404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22404.RateDistortionProps

import PaperLib.InformationTheory.Entropy.Conditional
import PaperLib.InformationTheory.Entropy.SourceCoding
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Converse of the Finite-Alphabet Rate-Distortion Theorem

Formalization of the finite-block and asymptotic converse theorems for finite-alphabet i.i.d.
rate-distortion coding from Section 6.1, Theorem 2.7 item 2, and Theorem 5.1 item 2 of
`CIEIT2026.tex`:

1. **Finite-block converse (`rateDistortionFunction_expectedDistortion_le_codeRate`)**: any `(n, M)`
   code with `0 < n` satisfies $R_I(D_n) \le (\log M)/n$, proved by averaging the coordinate test
   channels, applying $n$-ary convexity of channel mutual information, conditioning subadditivity,
   data processing, and the codebook-size entropy bound.
2. **Sequence and asymptotic converses**: passing from finite-block distortion bounds to
   $R_I(D + \varepsilon) \le \limsup_{n\to\infty} r_n$, removing the positive distortion slack
   $\varepsilon > 0$ via right continuity of $R_I$ (`rateDistortionRightContinuousAt_all`), and
   deducing `rate_distortion_converse`, `rate_distortion_converse_asymptotic`, and the
   non-achievability corollaries for $R < R_I(D)$.

## Main declarations

- Finite-block converse: `rateDistortionFunction_expectedDistortion_le_codeRate`.
- Sequence and asymptotic converses: `rate_distortion_sequence_converse_add`,
  `rate_distortion_converse_add`, `rate_distortion_converse_of_rightContinuousAt`,
  `rate_distortion_converse_pointwise_of_rightContinuousAt`, `rate_distortion_converse`,
  `rate_distortion_converse_asymptotic`, `not_isAchievable_of_lt_rateDistortionFunction`,
  `not_isAchievablePointwise_of_lt_rateDistortionFunction`.

## Source correspondence

From `CIEIT2026.tex` (`arXiv:2610.22404v1`):
- Section 2 / 2.1 (, Theorem 2.7 item 2,
  ) and Section 5.7 (,
  Theorem 5.1 item 2, ): `rate_distortion_converse`,
  `not_isAchievablePointwise_of_lt_rateDistortionFunction`.
- Section 6.1: `rateDistortionFunction_expectedDistortion_le_codeRate`,
  `rate_distortion_sequence_converse_add`, `rate_distortion_converse_add`,
  `rate_distortion_converse_of_rightContinuousAt`,
  `rate_distortion_converse_pointwise_of_rightContinuousAt`, `rate_distortion_converse_asymptotic`,
  `not_isAchievable_of_lt_rateDistortionFunction`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_22404

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

public section

noncomputable section

/-! ### Section 6.1: Finite-block converse -/

section FiniteBlockConverse

variable {X Y : Type*}

private def coordJointPMF
    (n M : ℕ) (code : RateDistortionCode X Y n M) (P : PMF X) (i : Fin n) : PMF (X × Y) :=
  (iidBlockPMF n P).map fun x ↦ (x i, code.decoder (code.encoder x) i)

private lemma map_fst_coordJointPMF
    (n M : ℕ) (code : RateDistortionCode X Y n M) (P : PMF X) (i : Fin n) :
    (coordJointPMF n M code P i).map Prod.fst = P := by
  rw [coordJointPMF, PMF.map_comp]
  exact map_eval_iidBlockPMF n P i

private def coordChannel [Fintype Y]
    (n M : ℕ) (hn : 0 < n) (code : RateDistortionCode X Y n M)
    (P : PMF X) (i : Fin n) : InformationTheory.DiscreteChannel X Y := by
  classical
  let y₀ : Y := code.decoder (code.encoder fun _ ↦ P.support_nonempty.choose) ⟨0, hn⟩
  exact fun x ↦ if hx : P x = 0 then PMF.pure y₀ else
    PMF.ofFintype (fun y ↦ coordJointPMF n M code P i (x, y) * (P x)⁻¹) (by
      rw [← Finset.sum_mul, ← PMF.map_fst_apply_fintype, map_fst_coordJointPMF]
      exact ENNReal.mul_inv_cancel hx (P.apply_ne_top x))

private lemma inducedJoint_coordChannel [Fintype Y]
    (n M : ℕ) (hn : 0 < n) (code : RateDistortionCode X Y n M)
    (P : PMF X) (i : Fin n) :
    inducedJoint P (coordChannel n M hn code P i) = coordJointPMF n M code P i := by
  classical
  ext ⟨x, y⟩
  rw [inducedJoint_apply, coordChannel]
  by_cases hx : P x = 0
  · simp only [hx, ↓reduceDIte, zero_mul]
    have hle : coordJointPMF n M code P i (x, y) ≤ 0 := by
      calc coordJointPMF n M code P i (x, y)
          ≤ ∑ y' : Y, coordJointPMF n M code P i (x, y') :=
            Finset.single_le_sum (f := fun y' ↦ coordJointPMF n M code P i (x, y'))
              (fun _ _ ↦ bot_le) (Finset.mem_univ y)
        _ = (coordJointPMF n M code P i).map Prod.fst x :=
            (PMF.map_fst_apply_fintype _ x).symm
        _ = P x := by rw [map_fst_coordJointPMF]
        _ = 0 := hx
    exact (le_antisymm hle bot_le).symm
  · simp only [hx, ↓reduceDIte, PMF.ofFintype_apply]
    rw [mul_left_comm, ENNReal.mul_inv_cancel hx (P.apply_ne_top x), mul_one]

private def avgCoordChannel [Fintype Y]
    (n : ℕ) (hn : 0 < n) (V : Fin n → InformationTheory.DiscreteChannel X Y) :
    InformationTheory.DiscreteChannel X Y :=
  fun x ↦ PMF.ofFintype (fun y ↦ (∑ i : Fin n, V i x y) / (n : ℝ≥0∞)) (by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    rw [Finset.sum_comm]
    have hsum : ∑ i : Fin n, ∑ y : Y, V i x y = (n : ℝ≥0∞) := by
      have h1 : ∀ i : Fin n, ∑ y : Y, V i x y = 1 := fun i ↦
        (tsum_fintype fun y ↦ V i x y).symm.trans (V i x).tsum_coe
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
    rw [hsum]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n))

private lemma avgCoordChannel_apply [Fintype Y]
    (n : ℕ) (hn : 0 < n) (V : Fin n → InformationTheory.DiscreteChannel X Y) (x : X) (y : Y) :
    avgCoordChannel n hn V x y = (∑ i : Fin n, V i x y) / (n : ℝ≥0∞) := by
  rw [avgCoordChannel, PMF.ofFintype_apply]

private lemma sum_pmf_map_mul_ennreal {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (f : α → β) (φ : β → ℝ≥0∞) :
    ∑ b : β, p.map f b * φ b = ∑ a : α, p a * φ (f a) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) fun a _ ↦ Finset.mem_univ (f a)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [PMF.map_apply, tsum_fintype]
  have h : ∑ a : α, (if b = f a then p a else 0) =
      ∑ a ∈ Finset.univ.filter (fun a ↦ f a = b), p a := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun a _ ↦ by
      by_cases ha : f a = b <;> [simp [ha]; simp [ha, Ne.symm ha]]
  rw [h, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]

private lemma expectedDistortionSingle_avgCoordChannel [Fintype X] [Fintype Y]
    (n M : ℕ) (hn : 0 < n) (code : RateDistortionCode X Y n M)
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) :
    expectedDistortionSingle P (avgCoordChannel n hn (coordChannel n M hn code P)) d =
      codeExpectedDistortion n M hn code P d := by
  rw [expectedDistortionSingle_def, codeExpectedDistortion_eq_sum]
  have h1 :
      ∑ x : X, P x * ∑ y : Y,
          avgCoordChannel n hn (coordChannel n M hn code P) x y * (d x y : ℝ≥0∞) =
        ∑ i : Fin n, (∑ z : X × Y, coordJointPMF n M code P i z * (d z.1 z.2 : ℝ≥0∞)) / n := by
    have hrow : ∀ x : X,
        P x * ∑ y : Y, avgCoordChannel n hn (coordChannel n M hn code P) x y * (d x y : ℝ≥0∞) =
          ∑ i : Fin n, (∑ y : Y, coordJointPMF n M code P i (x, y) * (d x y : ℝ≥0∞)) / n := by
      intro x
      rw [Finset.mul_sum]
      have hinner : ∀ y : Y,
          P x * (avgCoordChannel n hn (coordChannel n M hn code P) x y * (d x y : ℝ≥0∞)) =
            ∑ i : Fin n, coordJointPMF n M code P i (x, y) * (d x y : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ := by
        intro y
        rw [avgCoordChannel_apply, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← inducedJoint_coordChannel n M hn code P i, inducedJoint_apply]
        ring
      simp_rw [hinner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [div_eq_mul_inv, ← Finset.sum_mul]
    simp_rw [hrow]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Fintype.sum_prod_type]
  rw [h1]
  have h2 : ∀ i : Fin n,
      ∑ z : X × Y, coordJointPMF n M code P i z * (d z.1 z.2 : ℝ≥0∞) =
        ∑ b : Xblock n X,
          iidBlockPMF n P b * (d (b i) (code.decoder (code.encoder b) i) : ℝ≥0∞) := by
    intro i
    exact sum_pmf_map_mul_ennreal (iidBlockPMF n P)
      (fun b ↦ (b i, code.decoder (code.encoder b) i)) (fun z ↦ (d z.1 z.2 : ℝ≥0∞))
  simp_rw [h2, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mul_assoc, ← div_eq_mul_inv, ← blockDistortion_def]

private lemma channelMutualInfoNat_avg_succ_le [Fintype X] [Fintype Y] (P : PMF X) :
    ∀ (m : ℕ) (V : Fin (m + 1) → InformationTheory.DiscreteChannel X Y)
      (Vbar : InformationTheory.DiscreteChannel X Y),
      (∀ x y, Vbar x y = (∑ i : Fin (m + 1), V i x y) / ((m + 1 : ℕ) : ℝ≥0∞)) →
      InformationTheory.channelMutualInfoNat P Vbar ≤
        (∑ i : Fin (m + 1), InformationTheory.channelMutualInfoNat P (V i)) / ((m + 1 : ℕ) : ℝ)
  | 0, V, Vbar, hV => by
    have hVeq : Vbar = V 0 := by
      funext x; ext y
      simpa using hV x y
    rw [hVeq]
    simp
  | k + 1, V, Vbar, hV => by
    let V' : Fin (k + 1) → InformationTheory.DiscreteChannel X Y := fun j ↦ V j.castSucc
    let V'bar : InformationTheory.DiscreteChannel X Y := avgCoordChannel (k + 1) (Nat.succ_pos k) V'
    have hV' : ∀ x y, V'bar x y = (∑ j : Fin (k + 1), V' j x y) / ((k + 1 : ℕ) : ℝ≥0∞) :=
      fun x y ↦ avgCoordChannel_apply (k + 1) (Nat.succ_pos k) V' x y
    have ih := channelMutualInfoNat_avg_succ_le P k V' V'bar hV'
    let a : ℝ≥0 := ((k + 1 : ℕ) : ℝ≥0) / ((k + 2 : ℕ) : ℝ≥0)
    let b : ℝ≥0 := 1 / ((k + 2 : ℕ) : ℝ≥0)
    have hden_ne : ((k + 2 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (k + 1))
    have hab : a + b = 1 := by
      dsimp only [a, b]
      rw [← add_div, show ((k + 1 : ℕ) : ℝ≥0) + 1 = ((k + 2 : ℕ) : ℝ≥0) by push_cast; ring,
        div_self hden_ne]
    have hmix_eq : Vbar = InformationTheory.channelMix hab V'bar (V (Fin.last (k + 1))) := by
      funext x; ext y
      rw [hV x y, Fin.sum_univ_castSucc, InformationTheory.channelMix_apply, PMF.mix_apply,
        hV' x y]
      have ha_coe : (a : ℝ≥0∞) = ((k + 1 : ℕ) : ℝ≥0∞) / ((k + 2 : ℕ) : ℝ≥0∞) := by
        dsimp only [a]
        rw [ENNReal.coe_div hden_ne, ENNReal.coe_natCast, ENNReal.coe_natCast]
      have hb_coe : (b : ℝ≥0∞) = 1 / ((k + 2 : ℕ) : ℝ≥0∞) := by
        dsimp only [b]
        rw [ENNReal.coe_div hden_ne, ENNReal.coe_one, ENNReal.coe_natCast]
      rw [ha_coe, hb_coe]
      have hk1_ne0 : ((k + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hk1_top : ((k + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      simp only [div_eq_mul_inv, add_mul, one_mul, Nat.add_assoc, show (1 : ℕ) + 1 = 2 by rfl]
      refine congrArg₂ (· + ·) ?_ (mul_comm _ _)
      calc (∑ j : Fin (k + 1), V' j x y) * ((k + 2 : ℕ) : ℝ≥0∞)⁻¹
          = (∑ j : Fin (k + 1), V' j x y) *
              (((k + 1 : ℕ) : ℝ≥0∞) * ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) * ((k + 2 : ℕ) : ℝ≥0∞)⁻¹ := by
            rw [ENNReal.mul_inv_cancel hk1_ne0 hk1_top, mul_one]
        _ = ((k + 1 : ℕ) : ℝ≥0∞) * ((k + 2 : ℕ) : ℝ≥0∞)⁻¹ *
              ((∑ j : Fin (k + 1), V' j x y) * ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) := by ring
    rw [hmix_eq]
    have hconv := InformationTheory.channelMutualInfoNat_channelMix_le hab P V'bar
      (V (Fin.last (k + 1)))
    have ha_real : (a : ℝ) = ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) := by
      dsimp only [a]; push_cast; rfl
    have hb_real : (b : ℝ) = 1 / ((k + 2 : ℕ) : ℝ) := by
      dsimp only [b]; push_cast; rfl
    have hmul_ih := mul_le_mul_of_nonneg_left ih a.coe_nonneg
    rw [ha_real] at hmul_ih
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hcancel : (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) *
        ((∑ j : Fin (k + 1), InformationTheory.channelMutualInfoNat P (V' j)) /
          ((k + 1 : ℕ) : ℝ)) =
        (∑ j : Fin (k + 1), InformationTheory.channelMutualInfoNat P (V j.castSucc)) /
          ((k + 2 : ℕ) : ℝ) := by
      dsimp only [V']
      field_simp [hk1_pos.ne']
    rw [hcancel] at hmul_ih
    rw [ha_real, hb_real] at hconv
    calc InformationTheory.channelMutualInfoNat P
          (InformationTheory.channelMix hab V'bar (V (Fin.last (k + 1))))
        ≤ (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) *
            InformationTheory.channelMutualInfoNat P V'bar +
            (1 / ((k + 2 : ℕ) : ℝ)) *
              InformationTheory.channelMutualInfoNat P (V (Fin.last (k + 1))) := hconv
      _ ≤ (∑ j : Fin (k + 1), InformationTheory.channelMutualInfoNat P (V j.castSucc)) /
              ((k + 2 : ℕ) : ℝ) +
            (1 / ((k + 2 : ℕ) : ℝ)) *
              InformationTheory.channelMutualInfoNat P (V (Fin.last (k + 1))) := by
          linarith
      _ = (∑ i : Fin (k + 2), InformationTheory.channelMutualInfoNat P (V i)) /
            ((k + 2 : ℕ) : ℝ) := by
          conv_rhs => rw [Fin.sum_univ_castSucc]
          rw [add_div]
          ring

private lemma channelMutualInfoNat_avg_le [Fintype X] [Fintype Y]
    (P : PMF X) (n : ℕ) (hn : 0 < n) (V : Fin n → InformationTheory.DiscreteChannel X Y) :
    InformationTheory.channelMutualInfoNat P (avgCoordChannel n hn V) ≤
      (∑ i : Fin n, InformationTheory.channelMutualInfoNat P (V i)) / (n : ℝ) := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m =>
    exact channelMutualInfoNat_avg_succ_le P m V (avgCoordChannel (m + 1) hn V)
      (avgCoordChannel_apply (m + 1) hn V)

private lemma condEntropyRVReal_pi_le {Ω Z : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {P : Measure Ω} [IsProbabilityMeasure P] (V : Ω → Z) (hV : AEMeasurable V P) :
    ∀ (k : ℕ) (U : Fin k → Ω → X), (∀ i, AEMeasurable (U i) P) →
      InformationTheory.condEntropyRVReal (fun ω (i : Fin k) ↦ U i ω) V P ≤
        ∑ i : Fin k, InformationTheory.condEntropyRVReal (U i) V P
  | 0, U, _ => by
    have huniq : Unique (Fin 0 → X) := inferInstance
    have hconst : (fun ω (i : Fin 0) ↦ U i ω) = fun _ ↦ (default : Fin 0 → X) := by
      funext ω; exact Unique.eq_default _
    rw [hconst, InformationTheory.condEntropyRVReal_const_left _ hV]
    simp
  | m + 1, U, hU => by
    let e : (Fin (m + 1) → X) ≃ᵐ X × (Fin m → X) :=
      ⟨(Fin.snocEquiv (fun _ : Fin (m + 1) ↦ X)).symm,
        fun _ _ ↦ (Set.toFinite _).measurableSet,
        fun _ _ ↦ (Set.toFinite _).measurableSet⟩
    have heq : InformationTheory.condEntropyRVReal (fun ω (i : Fin (m + 1)) ↦ U i ω) V P =
        InformationTheory.condEntropyRVReal
          (fun ω ↦ (U (Fin.last m) ω, fun j : Fin m ↦ U j.castSucc ω)) V P := by
      rw [show (fun ω ↦ (U (Fin.last m) ω, fun j : Fin m ↦ U j.castSucc ω)) =
          e ∘ fun ω (i : Fin (m + 1)) ↦ U i ω by
        funext ω; ext1 <;> [rfl; (funext j; rfl)]]
      exact (InformationTheory.condEntropyRVReal_comp_equiv_left e
        (AEMeasurable.of_eval hU) hV).symm
    have hsplit := InformationTheory.condEntropyRVReal_prod_left
      (hU (Fin.last m)) (AEMeasurable.of_eval fun j : Fin m ↦ hU j.castSucc) hV
    have hdrop := InformationTheory.condEntropyRVReal_prod_right_le
      (hU (Fin.last m)) (AEMeasurable.of_eval fun j : Fin m ↦ hU j.castSucc) hV
    have ih := condEntropyRVReal_pi_le V hV m (fun j ↦ U j.castSucc) fun j ↦ hU j.castSucc
    rw [heq, hsplit, Fin.sum_univ_castSucc]
    exact add_le_add ih hdrop

private lemma pmfShannonEntropyReal_iidBlockPMF [Fintype X] (n : ℕ) (P : PMF X) :
    InformationTheory.pmfShannonEntropyReal (iidBlockPMF n P) =
      ∑ _i : Fin n, InformationTheory.pmfShannonEntropyReal P := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [iidBlockPMF_def]
  have h1 : InformationTheory.pmfShannonEntropyReal (PMF.pi fun _ : Fin n ↦ P) =
      Real.log 2 * InformationTheory.pmfEntropyBase 2 (PMF.pi fun _ : Fin n ↦ P) := by
    rw [InformationTheory.pmfEntropyBase_def, Nat.cast_ofNat,
      ← InformationTheory.pmfShannonEntropyReal_def, mul_div_cancel₀ _ hlog2]
  have h2 : InformationTheory.pmfEntropyBase 2 P * Real.log 2 =
      InformationTheory.pmfShannonEntropyReal P := by
    rw [InformationTheory.pmfEntropyBase_def, Nat.cast_ofNat,
      ← InformationTheory.pmfShannonEntropyReal_def, div_mul_cancel₀ _ hlog2]
  rw [h1, InformationTheory.pmfEntropyBase_pi 2 (fun _ : Fin n ↦ P), Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [mul_comm, h2]

/-- **Finite-block rate-distortion converse**: any deterministic `(n, M)` rate-distortion code with
`0 < n` satisfies $R_I(D_n) \le (\log M)/n$. -/
theorem rateDistortionFunction_expectedDistortion_le_codeRate [Fintype X] [Fintype Y]
    (n M : ℕ) (hn : 0 < n) (code : RateDistortionCode X Y n M)
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) :
    rateDistortionFunction P d (codeExpectedDistortion n M hn code P d) ≤
      ENNReal.ofReal (codeRate n M hn) := by
  let x₀ : X := P.support_nonempty.choose
  have hM : 0 < M := Fin.pos (code.encoder fun _ ↦ x₀)
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  let _ : MeasurableSpace (Fin M) := ⊤
  have _ : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace Y := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace (Fin M) := ⟨fun _ ↦ trivial⟩
  let Pn : PMF (Xblock n X) := iidBlockPMF n P
  let Pmeas : Measure (Xblock n X) := Pn.toMeasure
  have henc_meas : Measurable code.encoder := fun _ _ ↦ (Set.toFinite _).measurableSet
  have hcoord_meas : ∀ i : Fin n, Measurable (fun ω : Xblock n X ↦ ω i) := fun i ↦
    measurable_pi_apply i
  have hid_meas : Measurable (id : Xblock n X → Xblock n X) := measurable_id
  let V : Fin n → InformationTheory.DiscreteChannel X Y := fun i ↦ coordChannel n M hn code P i
  let Vbar : InformationTheory.DiscreteChannel X Y := avgCoordChannel n hn V
  have hfeas : expectedDistortionSingle P Vbar d ≤ codeExpectedDistortion n M hn code P d :=
    (expectedDistortionSingle_avgCoordChannel n M hn code P d).le
  have hcoord : ∀ i : Fin n,
      InformationTheory.channelMutualInfoNat P (V i) =
        InformationTheory.shannonEntropyRVReal (fun ω : Xblock n X ↦ ω i) Pmeas -
          InformationTheory.condEntropyRVReal (fun ω : Xblock n X ↦ ω i)
            (fun ω : Xblock n X ↦ code.decoder (code.encoder ω) i) Pmeas := by
    intro i
    let Xi : Xblock n X → X := fun ω ↦ ω i
    let Yi : Xblock n X → Y := fun ω ↦ code.decoder (code.encoder ω) i
    have hYi_meas : Measurable Yi := (Measurable.of_discrete (f := fun m ↦ code.decoder m i)).comp
      henc_meas
    have hmap : Pmeas.map (fun ω ↦ (Xi ω, Yi ω)) = (inducedJoint P (V i)).toMeasure := by
      dsimp only [Pmeas]
      rw [PMF.toMeasure_map _ _ ((hcoord_meas i).prodMk hYi_meas)]
      congr 1
      exact (inducedJoint_coordChannel n M hn code P i).symm
    rw [← InformationTheory.toReal_mutualInfo_channelJointPMF_eq_channelMutualInfoNat P (V i),
      ← inducedJoint_def, ← hmap, ← InformationTheory.mutualInfoRV_def,
      InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal
        (hcoord_meas i).aemeasurable hYi_meas.aemeasurable]
  have hXi_ent : ∀ i : Fin n,
      InformationTheory.shannonEntropyRVReal (fun ω : Xblock n X ↦ ω i) Pmeas =
        InformationTheory.pmfShannonEntropyReal P := by
    intro i
    dsimp only [Pmeas]
    rw [InformationTheory.shannonEntropyRVReal_def,
      PMF.toMeasure_map _ _ (hcoord_meas i), map_eval_iidBlockPMF,
      InformationTheory.shannonEntropyReal_toMeasure]
  have hXn_ent : InformationTheory.shannonEntropyRVReal (fun ω : Xblock n X ↦ ω) Pmeas =
      ∑ i : Fin n, InformationTheory.shannonEntropyRVReal (fun ω : Xblock n X ↦ ω i) Pmeas := by
    simp_rw [hXi_ent]
    dsimp only [Pmeas]
    rw [InformationTheory.shannonEntropyRVReal_def,
      show (fun ω : Xblock n X ↦ ω) = id from rfl, Measure.map_id,
      InformationTheory.shannonEntropyReal_toMeasure]
    exact pmfShannonEntropyReal_iidBlockPMF n P
  have hdpi : ∀ i : Fin n,
      InformationTheory.condEntropyRVReal (fun ω : Xblock n X ↦ ω i) code.encoder Pmeas ≤
        InformationTheory.condEntropyRVReal (fun ω : Xblock n X ↦ ω i)
          (fun ω : Xblock n X ↦ code.decoder (code.encoder ω) i) Pmeas := by
    intro i
    let dec_i : Fin M → Y := fun m ↦ code.decoder m i
    exact InformationTheory.condEntropyRVReal_le_comp_right
      (hcoord_meas i).aemeasurable henc_meas.aemeasurable
      (h := dec_i) (Measurable.of_discrete (f := dec_i))
  have hsub :
      InformationTheory.condEntropyRVReal (fun ω : Xblock n X ↦ ω) code.encoder Pmeas ≤
        ∑ i : Fin n,
          InformationTheory.condEntropyRVReal (fun ω : Xblock n X ↦ ω i) code.encoder Pmeas :=
    condEntropyRVReal_pi_le code.encoder henc_meas.aemeasurable n
      (fun i ω ↦ ω i) (fun i ↦ (hcoord_meas i).aemeasurable)
  have hmi_ub :
      (InformationTheory.mutualInfoRV (fun ω : Xblock n X ↦ ω) code.encoder Pmeas).toReal ≤
        Real.log M := by
    have h1 := InformationTheory.toReal_mutualInfoRV_eq_add_sub_joint (P := Pmeas)
      (U := fun ω : Xblock n X ↦ ω) (V := code.encoder)
      hid_meas.aemeasurable henc_meas.aemeasurable
    have h2 := InformationTheory.shannonEntropyRVReal_prod_eq_left (P := Pmeas)
      (U := fun ω : Xblock n X ↦ ω) (V := code.encoder)
      hid_meas.aemeasurable henc_meas.aemeasurable
    have hnn : 0 ≤ InformationTheory.condEntropyRVReal code.encoder
        (fun ω : Xblock n X ↦ ω) Pmeas :=
      InformationTheory.condEntropyRVReal_nonneg _ _ _
    have hcard : InformationTheory.shannonEntropyRVReal code.encoder Pmeas ≤ Real.log M := by
      dsimp only [Pmeas]
      rw [InformationTheory.shannonEntropyRVReal_def,
        PMF.toMeasure_map _ _ henc_meas,
        InformationTheory.shannonEntropyReal_toMeasure]
      simpa [Fintype.card_fin] using InformationTheory.pmfShannonEntropyReal_le_log_card
        (Pn.map code.encoder)
    linarith
  have hsum_mi :
      ∑ i : Fin n, InformationTheory.channelMutualInfoNat P (V i) ≤ Real.log M := by
    simp_rw [hcoord, Finset.sum_sub_distrib, ← hXn_ent]
    have hsum_dpi :
        ∑ i : Fin n,
            InformationTheory.condEntropyRVReal (fun ω : Xblock n X ↦ ω i) code.encoder Pmeas ≤
          ∑ i : Fin n,
            InformationTheory.condEntropyRVReal (fun ω : Xblock n X ↦ ω i)
              (fun ω : Xblock n X ↦ code.decoder (code.encoder ω) i) Pmeas :=
      Finset.sum_le_sum fun i _ ↦ hdpi i
    have hmi_eq := InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal (P := Pmeas)
      (U := fun ω : Xblock n X ↦ ω) (V := code.encoder)
      hid_meas.aemeasurable henc_meas.aemeasurable
    linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmi_avg : InformationTheory.channelMutualInfoNat P Vbar ≤ codeRate n M hn := by
    calc InformationTheory.channelMutualInfoNat P Vbar
        ≤ (∑ i : Fin n, InformationTheory.channelMutualInfoNat P (V i)) / (n : ℝ) :=
          channelMutualInfoNat_avg_le P n hn V
      _ ≤ Real.log M / (n : ℝ) := div_le_div_of_nonneg_right hsum_mi hn_pos.le
      _ = codeRate n M hn := by rw [codeRate_def]
  calc rateDistortionFunction P d (codeExpectedDistortion n M hn code P d)
      ≤ mutualInformation (inducedJoint P Vbar) := rateDistortionFunction_le_of_le hfeas
    _ = ENNReal.ofReal (InformationTheory.channelMutualInfoNat P Vbar) :=
        mutualInformation_inducedJoint_eq_ofReal P Vbar
    _ ≤ ENNReal.ofReal (codeRate n M hn) := ENNReal.ofReal_le_ofReal hmi_avg

end FiniteBlockConverse

/-! ### Section 6.1 & Theorems 2.7 / 5.1 (item 2): Sequence and asymptotic converses -/

section AsymptoticConverse

variable {X Y : Type*}

/-- **Sequence converse with positive distortion slack**: if `achievesDistortion seq P d D` and
`0 < ε`, then $R_I(D + \varepsilon) \le \limsup_{n\to\infty} r_n$. -/
theorem rate_distortion_sequence_converse_add [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y))
    (D ε : ℝ≥0∞) (seq : CodeSequence X Y)
    (hD : achievesDistortion seq P d D) (hε : 0 < ε) :
    rateDistortionFunction P d (D + ε) ≤ asymptoticRate seq := by
  have _ : Nonempty Y := ⟨(seq.code 0).decoder ⟨0, seq.hM 0⟩ 0⟩
  rcases eq_or_ne D ⊤ with rfl | hDtop
  · rw [top_add, rateDistortionFunction_top]
    exact bot_le
  · rw [achievesDistortion_iff, asymptoticDistortion_def] at hD
    have hlt :
        Filter.limsup
            (fun n ↦ codeExpectedDistortion (n + 1) (seq.M n) (Nat.succ_pos n) (seq.code n) P d)
            Filter.atTop <
          D + ε :=
      hD.trans_lt (ENNReal.lt_add_right hDtop hε.ne')
    have hev_dist := Filter.eventually_lt_of_limsup_lt hlt
    have hfreq : ∃ᶠ n in Filter.atTop,
        rateDistortionFunction P d (D + ε) ≤
          ENNReal.ofReal (codeRate (n + 1) (seq.M n) (Nat.succ_pos n)) := by
      refine (hev_dist.mono fun n hn ↦ ?_).frequently
      exact (rateDistortionFunction_anti P d hn.le).trans
        (rateDistortionFunction_expectedDistortion_le_codeRate
          (n + 1) (seq.M n) (Nat.succ_pos n) (seq.code n) P d)
    rw [asymptoticRate_def]
    exact Filter.le_limsup_of_frequently_le hfreq (by isBoundedDefault)

/-- **Asymptotic converse with positive distortion slack**: if `(R, D)` is achievable under the
asymptotic rate constraint and `0 < ε`, then $R_I(D + \varepsilon) \le R$. -/
theorem rate_distortion_converse_add [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y))
    (D ε : ℝ≥0∞) (R : ℝ) (hε : 0 < ε)
    (hA : isAchievable P d R D) :
    rateDistortionFunction P d (D + ε) ≤ ENNReal.ofReal R := by
  rw [isAchievable_iff] at hA
  obtain ⟨seq, hR, hD⟩ := hA
  exact (rate_distortion_sequence_converse_add P d D ε seq hD hε).trans hR

/-- **Asymptotic converse conditional on right continuity**: if `R_I` is right continuous at `D`
and `(R, D)` is achievable under the asymptotic rate constraint, then $R_I(D) \le R$. -/
theorem rate_distortion_converse_of_rightContinuousAt [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y))
    (D : ℝ≥0∞) (R : ℝ)
    (hcont : rateDistortionRightContinuousAt P d D)
    (hA : isAchievable P d R D) :
    rateDistortionFunction P d D ≤ ENNReal.ofReal R := by
  rw [rateDistortionRightContinuousAt_def] at hcont
  exact le_of_tendsto hcont
    (eventually_mem_nhdsWithin.mono fun ε hε ↦ rate_distortion_converse_add P d D ε R hε hA)

/-- **Pointwise converse conditional on right continuity**: if `R_I` is right continuous at `D`
and `(R, D)` is achievable under the pointwise rate constraint, then $R_I(D) \le R$. -/
theorem rate_distortion_converse_pointwise_of_rightContinuousAt [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y))
    (D : ℝ≥0∞) (R : ℝ)
    (hcont : rateDistortionRightContinuousAt P d D)
    (hA : isAchievablePointwise P d R D) :
    rateDistortionFunction P d D ≤ ENNReal.ofReal R :=
  rate_distortion_converse_of_rightContinuousAt P d D R hcont
    (isAchievablePointwise_imp_isAchievable P d R D hA)

/-- **Rate-distortion converse theorem** (pointwise achievability): if `(R, D)` is achievable
under the pointwise rate constraint, then $R_I(D) \le R$. -/
theorem rate_distortion_converse [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y))
    (D : ℝ≥0∞) (R : ℝ)
    (hA : isAchievablePointwise P d R D) :
    rateDistortionFunction P d D ≤ ENNReal.ofReal R :=
  rate_distortion_converse_pointwise_of_rightContinuousAt P d D R
    (rateDistortionRightContinuousAt_all P d D) hA

/-- **Rate-distortion converse theorem (asymptotic achievability)**: if `(R, D)` is achievable
under the asymptotic rate constraint, then $R_I(D) \le R$. -/
theorem rate_distortion_converse_asymptotic [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y))
    (D : ℝ≥0∞) (R : ℝ)
    (hA : isAchievable P d R D) :
    rateDistortionFunction P d D ≤ ENNReal.ofReal R :=
  rate_distortion_converse_of_rightContinuousAt P d D R
    (rateDistortionRightContinuousAt_all P d D) hA

/-- If $R < R_I(D)$, then `(R, D)` is not achievable under the asymptotic rate constraint. -/
theorem not_isAchievable_of_lt_rateDistortionFunction [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y))
    (D : ℝ≥0∞) (R : ℝ)
    (hlt : ENNReal.ofReal R < rateDistortionFunction P d D) :
    ¬ isAchievable P d R D :=
  fun hA ↦ hlt.not_ge (rate_distortion_converse_asymptotic P d D R hA)

/-- If $R < R_I(D)$, then `(R, D)` is not achievable under the pointwise rate constraint. -/
theorem not_isAchievablePointwise_of_lt_rateDistortionFunction [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y))
    (D : ℝ≥0∞) (R : ℝ)
    (hlt : ENNReal.ofReal R < rateDistortionFunction P d D) :
    ¬ isAchievablePointwise P d R D :=
  fun hA ↦ hlt.not_ge (rate_distortion_converse P d D R hA)

end AsymptoticConverse

end

end

end Papers.arxiv_2610_22404
