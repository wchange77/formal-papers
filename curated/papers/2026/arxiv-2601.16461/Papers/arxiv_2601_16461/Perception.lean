module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Kumar Yadav, Dan Song, Yanina Shkel,
   Ayfer Özgür, "Log-Likelihood Loss for Semantic Compression", arXiv:2601.16461 (v1),
   https://arxiv.org/abs/2601.16461. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16461.CompletelyPositive

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Data.Matrix.Scaling.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Rate-Distortion-Perception at Perfect Perception via Log-Likelihood Loss

Formalization of Section 5, Theorem 4, and Appendix D of `arXiv:2601.16461v1`.

## Main declarations

- `Papers.arxiv_2601_16461.symmetrizedChannel`,
  `Papers.arxiv_2601_16461.channelOutputPMF_symmetrizedChannel`,
  `Papers.arxiv_2601_16461.jointMatrix_symmetrizedChannel_isCompletelyPositive`.
- `Papers.arxiv_2601_16461.rlldf_latent_backwardChannel_achieves`,
  `Papers.arxiv_2601_16461.jointMatrix_isCompletelyPositive_iff_exists_latent`,
  `Papers.arxiv_2601_16461.exists_latent_of_jointMatrix_isCompletelyPositive`.
- `Papers.arxiv_2601_16461.exists_cp_optimal_perfectPerceptionRDF`,
  `Papers.arxiv_2601_16461.thm_perc_rdp_perfect`,
  `Papers.arxiv_2601_16461.thm_perc_exists_latent_rlldf`.

## Source correspondence

From `main.tex` (`arXiv:2601.16461v1`):
- Section 5 (`\label{sec:rdp}`, `L5293-5315`): `symmetrizedChannel`,
  `jointMatrix_symmetrizedChannel_isCompletelyPositive`, `rlldf_latent_backwardChannel_achieves`,
  `jointMatrix_isCompletelyPositive_iff_exists_latent`.
- Theorem 4 (`\label{thm:perc}`, `L5299-5311`): `thm_perc_rdp_perfect`,
  `thm_perc_exists_latent_rlldf`.
- Appendix D (`\label{app:perception}`, `L5619-5646`): `exists_cp_optimal_perfectPerceptionRDF`,
  `perfectPerceptionRDF_eq_iInf_symmetrizedChannel`.

## Formalization Notes

- Appendix D (`L5621-5643`, Eq. (118) / `\label{eq:rdp-structure}`): The informal KKT proof writes
  `log W*(x, y) = -λ d(x, y) + a(x) + b(y)` globally and normalizes at a single `x₀ ∈ X`,
  implicitly assuming strict positivity of `W*`, finite `d`, and `D > D_{min,0}`. Because
  `d : X → X → [0, ∞]` and general `p : PMF X` partition `supp(p)` into finite-distortion
  equivalence classes (`exp(-∞) = 0`), we prove CP optimality across all `D ∈ [0, ∞]` via
  support-aware diagonal scaling and closedness of the CP cone as `D ↓ D_{min,0}`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2601_16461

/-! ### Symmetrized latent Markov channel and CP equivalence -/

/-- Symmetrized Markov channel $W_{Y|X}(y \mid x) = \sum_z P_{Z|X}(z \mid x) P_{X|Z}(y \mid z)$
obtained by composing $P_{Z|X}$ with the Bayes posterior channel `backwardChannel p pZX`. -/
def symmetrizedChannel {X : Type*} [Fintype X] (p : PMF X) {Z : Type*}
    (pZX : DiscreteChannel X Z) : DiscreteChannel X X :=
  fun x ↦ (pZX x).bind (backwardChannel p pZX)

lemma symmetrizedChannel_def {X : Type*} [Fintype X] (p : PMF X) {Z : Type*}
    (pZX : DiscreteChannel X Z) :
    symmetrizedChannel p pZX = fun x ↦ (pZX x).bind (backwardChannel p pZX) := by rfl

@[simp] lemma symmetrizedChannel_apply {X : Type*} [Fintype X] (p : PMF X) {Z : Type*}
    (pZX : DiscreteChannel X Z) (x y : X) :
    symmetrizedChannel p pZX x y = ∑' z : Z, pZX x z * backwardChannel p pZX z y := by
  rw [symmetrizedChannel_def, PMF.bind_apply]

lemma symmetrizedChannel_apply_fintype {X Z : Type*} [Fintype X] [Fintype Z] (p : PMF X)
    (pZX : DiscreteChannel X Z) (x y : X) :
    symmetrizedChannel p pZX x y = ∑ z : Z, pZX x z * backwardChannel p pZX z y := by
  rw [symmetrizedChannel_apply, tsum_fintype]

/-- Every symmetrized latent channel preserves the source marginal `p` at its output. -/
@[simp] theorem channelOutputPMF_symmetrizedChannel {X : Type*} [Fintype X] (p : PMF X) {Z : Type*}
    (pZX : DiscreteChannel X Z) : channelOutputPMF p (symmetrizedChannel p pZX) = p := by
  rw [channelOutputPMF_def, symmetrizedChannel_def, ← PMF.bind_bind p pZX (backwardChannel p pZX),
    ← channelOutputPMF_def, ← channelOutputPMF_def, channelOutputPMF_backwardChannel]

/-- Any symmetrized channel within distortion `D` is zero-perception feasible under faithful `γ`. -/
theorem symmetrizedChannel_mem_rdpFeasibleChannels {X : Type*} [Fintype X] (p : PMF X)
    {d : X → X → ℝ≥0∞} {γ : PMF X → PMF X → ℝ≥0∞} (hγ : ∀ P Q, γ P Q = 0 ↔ P = Q)
    {D : ℝ≥0∞} {Z : Type*} (pZX : DiscreteChannel X Z)
    (hd : expectedExtDistortion p (symmetrizedChannel p pZX) d ≤ D) :
    symmetrizedChannel p pZX ∈ rdpFeasibleChannels p d γ D 0 := by
  rw [mem_rdpFeasibleChannels_iff, channelOutputPMF_symmetrizedChannel, nonpos_iff_eq_zero, hγ]
  exact ⟨hd, rfl⟩

/-- For finite `Z`, the joint coupling matrix of `symmetrizedChannel p pZX` is CP. -/
theorem jointMatrix_symmetrizedChannel_isCompletelyPositive {X Z : Type*} [Fintype X] [Finite Z]
    (p : PMF X) (pZX : DiscreteChannel X Z) : IsCompletelyPositive
      (Matrix.of fun x y ↦ (channelJointPMF p (symmetrizedChannel p pZX) (x, y)).toReal) := by
  have := Fintype.ofFinite Z
  let qZ := channelOutputPMF p pZX
  let v : Z → X → ℝ := fun z x ↦ Real.sqrt (qZ z).toReal * (backwardChannel p pZX z x).toReal
  have hmat : (Matrix.of fun x y ↦ (channelJointPMF p (symmetrizedChannel p pZX) (x, y)).toReal) =
      ∑ z : Z, Matrix.vecMulVec (v z) (v z) := by
    ext x y; simp only [Matrix.of_apply, channelJointPMF_apply, symmetrizedChannel_apply_fintype,
      Finset.mul_sum, Matrix.sum_apply, Matrix.vecMulVec_apply]
    have hterm : ∀ z : Z, p x * (pZX x z * backwardChannel p pZX z y) =
        qZ z * backwardChannel p pZX z x * backwardChannel p pZX z y := fun z ↦ by
      rw [← mul_assoc, ← channelOutputPMF_mul_backwardChannel p pZX z x]
    simp_rw [hterm]; rw [ENNReal.toReal_sum fun z _ ↦ ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (qZ.apply_ne_top z) ((backwardChannel p pZX z).apply_ne_top x))
      ((backwardChannel p pZX z).apply_ne_top y)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul]
    calc (qZ z).toReal * (backwardChannel p pZX z x).toReal * (backwardChannel p pZX z y).toReal
        = (Real.sqrt (qZ z).toReal * Real.sqrt (qZ z).toReal) *
            (backwardChannel p pZX z x).toReal * (backwardChannel p pZX z y).toReal := by
          rw [Real.mul_self_sqrt ENNReal.toReal_nonneg]
      _ = v z x * v z y := by simp only [v]; ring
  rw [hmat]; exact isCompletelyPositive_sum Finset.univ fun z _ ↦
    isCompletelyPositive_vecMulVec fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg

private lemma exists_condChannel {A B : Type*} [Fintype B] (p : PMF A) (q₀ : PMF B)
    (M : Matrix A B ℝ) (hM0 : ∀ a b, 0 ≤ M a b) (hrow : ∀ a, ∑ b, M a b = (p a).toReal) :
    ∃ V : DiscreteChannel A B, ∀ a b, (p a * V a b).toReal = M a b := by
  classical refine ⟨fun a ↦ if ha : p a = 0 then q₀ else
    PMF.ofFintype (fun b ↦ ENNReal.ofReal (M a b / (p a).toReal)) (by
      have hpa : 0 < (p a).toReal := ENNReal.toReal_pos ha (p.apply_ne_top a)
      rw [← ENNReal.ofReal_sum_of_nonneg fun b _ ↦ div_nonneg (hM0 a b) hpa.le]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, hrow a, mul_inv_cancel₀ hpa.ne', ENNReal.ofReal_one]), fun a b ↦ ?_⟩
  by_cases ha : p a = 0
  · have h0 : ∑ b' : B, M a b' = 0 := by simpa [ha] using hrow a
    simp [ha, (Finset.sum_eq_zero_iff_of_nonneg fun b' _ ↦ hM0 a b').mp h0 b (Finset.mem_univ b)]
  · have hpa : 0 < (p a).toReal := ENNReal.toReal_pos ha (p.apply_ne_top a)
    simp only [ha, ↓reduceDIte, PMF.ofFintype_apply, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (div_nonneg (hM0 a b) hpa.le), mul_div_cancel₀ _ hpa.ne']

private lemma channelMutualInfoNat_congr_joint {X : Type*} [Fintype X] {p : PMF X}
    {W₁ W₂ : DiscreteChannel X X} (h : channelJointPMF p W₁ = channelJointPMF p W₂) :
    channelMutualInfoNat p W₁ = channelMutualInfoNat p W₂ := by
  have hout : channelOutputPMF p W₁ = channelOutputPMF p W₂ := by
    rw [← map_snd_channelJointPMF p W₁, ← map_snd_channelJointPMF p W₂, h]
  rw [channelMutualInfoNat_def, channelMutualInfoNat_def, hout]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hpx : p x = 0
  · simp [hpx]
  · have hxy : p x * W₁ x y = p x * W₂ x y := by
      simpa [channelJointPMF_apply] using congrArg (fun q : PMF (X × X) ↦ q (x, y)) h
    rw [(ENNReal.mul_right_inj hpx (p.apply_ne_top x)).mp hxy]

private lemma channelMutualInfoNat_eq_sub_condEntropy {A B : Type*} [Fintype A] [Fintype B]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B] (q : PMF A) (V : DiscreteChannel A B) :
    channelMutualInfoNat q V =
      pmfShannonEntropyReal q - condEntropyReal (channelJointPMF q V).toMeasure := by
  let ρ := (channelJointPMF q V).toMeasure
  have hfst : ρ.fst = q.toMeasure := by
    rw [Measure.fst, PMF.toMeasure_map _ _ measurable_fst, map_fst_channelJointPMF]
  have h2 := toReal_mutualInfo_eq ρ; rw [hfst, shannonEntropyReal_toMeasure] at h2
  linarith [toReal_mutualInfo_channelJointPMF_eq_channelMutualInfoNat q V,
    shannonEntropyReal_eq_snd_add_condEntropyReal ρ]

private lemma channelJointPMF_backward_swap {A B : Type*} [Fintype A]
    (p : PMF A) (pZX : DiscreteChannel A B) :
    channelJointPMF (channelOutputPMF p pZX) (backwardChannel p pZX) =
      (channelJointPMF p pZX).map Prod.swap := by
  classical ext ⟨z, x⟩
  rw [channelJointPMF_apply, channelOutputPMF_mul_backwardChannel p pZX z x, PMF.map_apply,
    tsum_eq_single (x, z)]
  · split_ifs with h <;> [rw [channelJointPMF_apply]; exact False.elim (h rfl)]
  · rintro ⟨x', z'⟩ hne; split_ifs with h
    · exact False.elim (hne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)).symm)
    · rfl

private lemma channelMutualInfoNat_backward_eq {A B : Type*} [Fintype A] [Fintype B]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B] (p : PMF A) (pZX : DiscreteChannel A B) :
    channelMutualInfoNat (channelOutputPMF p pZX) (backwardChannel p pZX) =
      channelMutualInfoNat p pZX := by
  rw [← toReal_mutualInfo_channelJointPMF_eq_channelMutualInfoNat,
    ← toReal_mutualInfo_channelJointPMF_eq_channelMutualInfoNat,
    channelJointPMF_backward_swap, ← PMF.toMeasure_map _ _ measurable_swap, mutualInfo_swap]

/-- Compressing `Z ~ channelOutputPMF p pZX` under `logLikelihoodDistortion pZX` at `H(Z | X)` is
consistent with `p` and achieved by `backwardChannel p pZX` with rate `I(X; Z)`. -/
theorem rlldf_latent_backwardChannel_achieves {X Z : Type*} [Fintype X] [Fintype Z]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] (p : PMF X) (pZX : DiscreteChannel X Z) :
    let pZ := channelOutputPMF p pZX
    let H_ZX := condEntropyReal ((channelJointPMF p pZX).map Prod.swap).toMeasure
    IsConsistentModel pZ pZX p ∧
      backwardChannel p pZX ∈
        extRdFeasibleChannels pZ (logLikelihoodDistortion pZX) (ENNReal.ofReal H_ZX) ∧
      channelOutputPMF pZ (backwardChannel p pZX) = p ∧
      ENNReal.ofReal (channelMutualInfoNat pZ (backwardChannel p pZX)) =
        rlldf pZ pZX (ENNReal.ofReal H_ZX) ∧
      rlldf pZ pZX (ENNReal.ofReal H_ZX) = ENNReal.ofReal (channelMutualInfoNat p pZX) := by
  intro pZ H_ZX
  have hout : channelOutputPMF pZ (backwardChannel p pZX) = p :=
    channelOutputPMF_backwardChannel p pZX
  have hmi_eq := channelMutualInfoNat_backward_eq p pZX
  have hH_sub : H_ZX = pmfShannonEntropyReal pZ - channelMutualInfoNat p pZX := by
    dsimp only [H_ZX, pZ]; rw [← channelJointPMF_backward_swap p pZX]
    linarith [channelMutualInfoNat_eq_sub_condEntropy pZ (backwardChannel p pZX), hmi_eq]
  have hdist : expectedExtDistortion pZ (backwardChannel p pZX) (logLikelihoodDistortion pZX) =
      ENNReal.ofReal H_ZX := by
    rw [expectedExtDistortion_logLikelihoodDistortion_eq_kl, channelJointPMF_backward_swap p pZX]
    have hkl0 : ∑ x : X, channelOutputPMF pZ (backwardChannel p pZX) x *
        klDiv (backwardChannel pZ (backwardChannel p pZX) x).toMeasure (pZX x).toMeasure = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_; by_cases hx : p x = 0
      · simp [hout, hx]
      · have hback : backwardChannel pZ (backwardChannel p pZX) x = pZX x := by
          ext z; rw [backwardChannel_apply_of_ne_zero (by rwa [hout]), hout,
            channelOutputPMF_mul_backwardChannel p pZX z x, mul_comm (p x),
            ENNReal.mul_div_cancel_right hx (p.apply_ne_top x)]
        rw [hback, klDiv_self, mul_zero]
    rw [hkl0, add_zero]
  have hfeas : backwardChannel p pZX ∈
      extRdFeasibleChannels pZ (logLikelihoodDistortion pZX) (ENNReal.ofReal H_ZX) := by
    rw [mem_extRdFeasibleChannels_iff, hdist]
  have hlower : ENNReal.ofReal (channelMutualInfoNat p pZX) ≤
      rlldf pZ pZX (ENNReal.ofReal H_ZX) := by
    rw [rlldf_def]; refine le_extRateDistortion fun W hW ↦ ENNReal.ofReal_le_ofReal ?_
    rw [mem_extRdFeasibleChannels_iff, expectedExtDistortion_logLikelihoodDistortion_eq_kl] at hW
    have hcond := (ENNReal.ofReal_le_ofReal_iff (condEntropyReal_nonneg _)).1
      (le_self_add.trans hW)
    rw [channelMutualInfoNat_eq_sub_condEntropy pZ W]; linarith [hH_sub]
  have hrlldf : rlldf pZ pZX (ENNReal.ofReal H_ZX) = ENNReal.ofReal (channelMutualInfoNat p pZX) :=
    le_antisymm (by rw [rlldf_def, ← hmi_eq]; exact extRateDistortion_le_of_mem hfeas) hlower
  exact ⟨by rw [isConsistentModel_def], hfeas, hout, hmi_eq ▸ hrlldf.symm, hrlldf⟩

/-- Core latent factorization of any channel `W` whose joint coupling matrix under `p` is CP. -/
theorem exists_latent_channel_of_jointMatrix_isCompletelyPositive {X : Type*} [Fintype X]
    {p : PMF X} {W : DiscreteChannel X X}
    (hcp : IsCompletelyPositive (Matrix.of fun x y ↦ (channelJointPMF p W (x, y)).toReal)) :
    ∃ (r : ℕ), 1 ≤ r ∧ ∃ (pZX : DiscreteChannel X (Fin r)),
      channelJointPMF p (symmetrizedChannel p pZX) = channelJointPMF p W ∧
      channelOutputPMF p W = p ∧
      (∀ d : X → X → ℝ≥0∞,
        expectedExtDistortion p (symmetrizedChannel p pZX) d = expectedExtDistortion p W d) ∧
      channelMutualInfoNat p (symmetrizedChannel p pZX) = channelMutualInfoNat p W ∧
      IsConsistentModel (channelOutputPMF p pZX) pZX p := by
  rw [isCompletelyPositive_def] at hcp; obtain ⟨r, hr, B, hB, hP_eq⟩ := hcp
  let s : Fin r → ℝ := fun j ↦ ∑ x : X, B x j
  have hs_nn : ∀ j, 0 ≤ s j := fun j ↦ Finset.sum_nonneg fun x _ ↦ hB x j
  have hBB : ∀ x y, (channelJointPMF p W (x, y)).toReal = ∑ j : Fin r, B x j * B y j :=
    fun x y ↦ by simpa [Matrix.mul_apply] using congrArg (fun M : Matrix X X ℝ ↦ M x y) hP_eq
  have hrow : ∀ x : X, ∑ j : Fin r, B x j * s j = (p x).toReal := fun x ↦ by
    calc ∑ j : Fin r, B x j * s j = ∑ y : X, ∑ j : Fin r, B x j * B y j := by
          rw [← Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by simp [s, Finset.mul_sum]
      _ = ∑ y : X, (p x).toReal * (W x y).toReal := Finset.sum_congr rfl fun y _ ↦ by
          rw [← hBB x y, channelJointPMF_apply, ENNReal.toReal_mul]
      _ = (p x).toReal := by rw [← Finset.mul_sum, (W x).sum_toReal_eq_one, mul_one]
  obtain ⟨pZX, hp_pZX⟩ := exists_condChannel p (PMF.pure ⟨0, hr⟩)
    (Matrix.of fun x j ↦ B x j * s j) (fun x j ↦ mul_nonneg (hB x j) (hs_nn j)) hrow
  have hqZ : ∀ j : Fin r, (channelOutputPMF p pZX j).toReal = s j ^ 2 := fun j ↦ by
    rw [channelOutputPMF_apply_fintype,
      ENNReal.toReal_sum fun x _ ↦ ENNReal.mul_ne_top (p.apply_ne_top x) ((pZX x).apply_ne_top j)]
    simp_rw [hp_pZX, Matrix.of_apply, ← Finset.sum_mul, sq]; rfl
  have hjoint : channelJointPMF p (symmetrizedChannel p pZX) = channelJointPMF p W := by
    ext ⟨x, y⟩; rw [← ENNReal.toReal_eq_toReal_iff' ((channelJointPMF p _).apply_ne_top _)
      ((channelJointPMF p W).apply_ne_top _), hBB x y, channelJointPMF_apply,
      symmetrizedChannel_apply_fintype, Finset.mul_sum,
      ENNReal.toReal_sum fun j _ ↦ ENNReal.mul_ne_top (p.apply_ne_top x)
        (ENNReal.mul_ne_top ((pZX x).apply_ne_top j) ((backwardChannel p pZX j).apply_ne_top y))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, ENNReal.toReal_mul, hp_pZX, Matrix.of_apply]; by_cases hs0 : s j = 0
    · simp [(Finset.sum_eq_zero_iff_of_nonneg fun x' _ ↦ hB x' j).mp hs0 x (Finset.mem_univ x)]
    · have hqZ_ne : channelOutputPMF p pZX j ≠ 0 := fun h0 ↦
        hs0 (sq_eq_zero_iff.mp (by simpa [h0] using (hqZ j).symm))
      rw [backwardChannel_apply_of_ne_zero hqZ_ne, ENNReal.toReal_div, hp_pZX, Matrix.of_apply,
        hqZ, sq]; field_simp
  have hout : channelOutputPMF p W = p := by
    rw [← map_snd_channelJointPMF p W, ← hjoint, map_snd_channelJointPMF,
      channelOutputPMF_symmetrizedChannel]
  exact ⟨r, hr, pZX, hjoint, hout, fun d ↦ by rw [expectedExtDistortion_eq_sum_channelJointPMF,
      expectedExtDistortion_eq_sum_channelJointPMF, hjoint],
    channelMutualInfoNat_congr_joint hjoint, by rw [isConsistentModel_def]⟩

/-- Equivalence between zero-perception CP couplings and symmetrized latent Markov chains. -/
theorem jointMatrix_isCompletelyPositive_iff_exists_latent {X : Type*} [Fintype X]
    (p : PMF X) (W : DiscreteChannel X X) : (channelOutputPMF p W = p ∧
        IsCompletelyPositive (Matrix.of fun x y ↦ (channelJointPMF p W (x, y)).toReal)) ↔
      ∃ (r : ℕ), 1 ≤ r ∧ ∃ (pZX : DiscreteChannel X (Fin r)),
        channelJointPMF p (symmetrizedChannel p pZX) = channelJointPMF p W := by
  refine ⟨fun ⟨_, hcp⟩ ↦ ?_, fun ⟨r, _, pZX, hjoint⟩ ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨r, hr, pZX, hjoint, _⟩ := exists_latent_channel_of_jointMatrix_isCompletelyPositive hcp
    exact ⟨r, hr, pZX, hjoint⟩
  · rw [← map_snd_channelJointPMF p W, ← hjoint, map_snd_channelJointPMF,
      channelOutputPMF_symmetrizedChannel]
  · rw [← hjoint]; exact jointMatrix_symmetrizedChannel_isCompletelyPositive p pZX

/-- Every channel `W` with CP joint matrix under `p` is realized by a finite latent Markov chain
`X - Z - Y` (`Z = Fin r`, `1 ≤ r`) whose Bayes posterior `backwardChannel p pZX` achieves `rlldf`
at distortion level `H(Z | X)`. -/
theorem exists_latent_of_jointMatrix_isCompletelyPositive {X : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {p : PMF X} {W : DiscreteChannel X X}
    (d : X → X → ℝ≥0∞)
    (hcp : IsCompletelyPositive (Matrix.of fun x y ↦ (channelJointPMF p W (x, y)).toReal)) :
    ∃ (r : ℕ), 1 ≤ r ∧ ∃ (pZX : DiscreteChannel X (Fin r)),
      channelJointPMF p (symmetrizedChannel p pZX) = channelJointPMF p W ∧
      expectedExtDistortion p (symmetrizedChannel p pZX) d = expectedExtDistortion p W d ∧
      channelMutualInfoNat p (symmetrizedChannel p pZX) = channelMutualInfoNat p W ∧
      IsConsistentModel (channelOutputPMF p pZX) pZX p ∧
      backwardChannel p pZX ∈ extRdFeasibleChannels (channelOutputPMF p pZX)
        (logLikelihoodDistortion pZX)
        (ENNReal.ofReal (condEntropyReal ((channelJointPMF p pZX).map Prod.swap).toMeasure)) ∧
      rlldf (channelOutputPMF p pZX) pZX
        (ENNReal.ofReal (condEntropyReal ((channelJointPMF p pZX).map Prod.swap).toMeasure)) =
        ENNReal.ofReal (channelMutualInfoNat p pZX) ∧
      ENNReal.ofReal (channelMutualInfoNat (channelOutputPMF p pZX) (backwardChannel p pZX)) =
        ENNReal.ofReal (channelMutualInfoNat p pZX) := by
  obtain ⟨r, hr, pZX, hjoint, _, hdist, hmi, _⟩ :=
    exists_latent_channel_of_jointMatrix_isCompletelyPositive hcp
  obtain ⟨hcons, hfeas, _, hach, hrlldf⟩ := rlldf_latent_backwardChannel_achieves p pZX
  exact ⟨r, hr, pZX, hjoint, hdist d, hmi, hcons, hfeas, hrlldf, hach.trans hrlldf⟩

/-! ### Complete positivity of the optimal zero-perception coupling and Theorem 4 -/

section OptimalCouplingAndTheoremFour

variable {X : Type*} [Fintype X]

/-- At `D = ⊤`, `perfectPerceptionRDF p d ⊤ = 0`, attained by `fun _ ↦ p`. -/
theorem perfectPerceptionRDF_top_eq_zero (p : PMF X) (d : X → X → ℝ≥0∞) :
    perfectPerceptionRDF p d ⊤ = 0 := by
  let W₀ : DiscreteChannel X X := fun _ ↦ p
  have hout : channelOutputPMF p W₀ = p := by ext y; simp [channelOutputPMF_def, W₀]
  have hmi : channelMutualInfoNat p W₀ = 0 := by
    rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, hout]; simp [W₀, ← Finset.sum_mul]
  have hle : perfectPerceptionRDF p d ⊤ ≤ ENNReal.ofReal (channelMutualInfoNat p W₀) := by
    rw [perfectPerceptionRDF_def]; exact sInf_le ⟨W₀, ⟨le_top, hout⟩, rfl⟩
  rwa [hmi, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hle

private abbrev pReal (p : PMF X) : X → ℝ := fun x ↦ (p x).toReal
private abbrev prodRef (p : PMF X) : Matrix X X ℝ := Matrix.vecMulVec (pReal p) (pReal p)
private def distLinear (d : X → X → ℝ≥0∞) (P : Matrix X X ℝ) : ℝ :=
  ∑ x : X, ∑ y : X, P x y * (d x y).toReal

private def finiteDistCouplings (p : PMF X) (d : X → X → ℝ≥0∞) : Set (Matrix X X ℝ) :=
  {P | (∀ x y, 0 ≤ P x y) ∧ P.HasMarginals (pReal p) (pReal p)} ∩ {P | ∀ x y, d x y = ⊤ → P x y = 0}

private def distConstrainedCouplings (p : PMF X) (d : X → X → ℝ≥0∞) (D' : ℝ) :
    Set (Matrix X X ℝ) := {P ∈ finiteDistCouplings p d | distLinear d P ≤ D'}

private lemma continuous_distLinear (d : X → X → ℝ≥0∞) : Continuous (distLinear d) := by
  unfold distLinear; fun_prop

private lemma distLinear_combo (d : X → X → ℝ≥0∞) (P Q : Matrix X X ℝ) (a b : ℝ) :
    distLinear d (a • P + b • Q) = a * distLinear d P + b * distLinear d Q := by
  simp only [distLinear, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma isCompact_finiteDistCouplings (p : PMF X) (d : X → X → ℝ≥0∞) :
    IsCompact (finiteDistCouplings p d) := by
  refine (Matrix.isCompact_setOf_nonneg_hasMarginals _ _).inter_right ?_
  simp only [Set.ofPred_forall]; exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
    isClosed_iInter fun _ ↦ isClosed_eq (f := fun P : Matrix X X ℝ ↦ P x y) (by fun_prop)
      continuous_const

private lemma convex_finiteDistCouplings (p : PMF X) (d : X → X → ℝ≥0∞) :
    Convex ℝ (finiteDistCouplings p d) :=
  (Matrix.convex_setOf_nonneg_hasMarginals (pReal p) (pReal p)).inter
    fun _ hP _ hQ _ _ _ _ _ x y hd ↦ by
      simp [Set.mem_ofPred_eq.mp hP x y hd, Set.mem_ofPred_eq.mp hQ x y hd]

private lemma isCompact_distConstrainedCouplings (p : PMF X) (d : X → X → ℝ≥0∞) (D' : ℝ) :
    IsCompact (distConstrainedCouplings p d D') := (isCompact_finiteDistCouplings p d).inter_right
  (isClosed_le (continuous_distLinear d) continuous_const)

private lemma convex_distConstrainedCouplings (p : PMF X) (d : X → X → ℝ≥0∞) (D' : ℝ) :
    Convex ℝ (distConstrainedCouplings p d D') := fun P ⟨hP, hPd⟩ Q ⟨hQ, hQd⟩ a b ha hb hab ↦
  ⟨convex_finiteDistCouplings p d hP hQ ha hb hab, by
    rw [distLinear_combo]
    linarith [mul_le_mul_of_nonneg_left hPd ha, mul_le_mul_of_nonneg_left hQd hb,
      show a * D' + b * D' = D' by rw [← add_mul, hab, one_mul]]⟩

private lemma relEntropy_jointMatrix_eq_mutualInfo {p : PMF X} {W : DiscreteChannel X X}
    (hout : channelOutputPMF p W = p) :
    Matrix.relEntropy (Matrix.of fun x y ↦ (channelJointPMF p W (x, y)).toReal) (prodRef p) =
      channelMutualInfoNat p W := by
  rw [Matrix.relEntropy_def, channelMutualInfoNat_def, hout]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [Matrix.of_apply, channelJointPMF_apply, ENNReal.toReal_mul, prodRef, pReal,
    Matrix.vecMulVec_apply]; by_cases hxy : (p x).toReal * (W x y).toReal = 0
  · simp [hxy]
  · by_cases hpy : (p y).toReal = 0
    · have hsum : ∑ x' : X, (p x').toReal * (W x' y).toReal = 0 := by
        rw [← toReal_channelOutputPMF_apply, hout, hpy]
      exact absurd ((Finset.sum_eq_zero_iff_of_nonneg fun x' _ ↦
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp hsum x (Finset.mem_univ x)) hxy
    · rw [Real.log_mul (left_ne_zero_of_mul hxy) (right_ne_zero_of_mul hxy),
        Real.log_mul (left_ne_zero_of_mul hxy) hpy,
        Real.log_div (right_ne_zero_of_mul hxy) hpy]; ring

private lemma expectedExtDistortion_eq_ofReal_distLinear {p : PMF X} {d : X → X → ℝ≥0∞}
    {W : DiscreteChannel X X} {P : Matrix X X ℝ} (hP0 : ∀ x y, 0 ≤ P x y)
    (hjoint : ∀ x y, (p x * W x y).toReal = P x y)
    (htop_zero : ∀ x y, d x y = ⊤ → p x * W x y = 0) :
    expectedExtDistortion p W d = ENNReal.ofReal (distLinear d P) := by
  rw [expectedExtDistortion_def, distLinear, ENNReal.ofReal_sum_of_nonneg fun x _ ↦
    Finset.sum_nonneg fun y _ ↦ mul_nonneg (hP0 x y) ENNReal.toReal_nonneg]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun y _ ↦ mul_nonneg (hP0 x y) ENNReal.toReal_nonneg]
  refine Finset.sum_congr rfl fun y _ ↦ ?_; by_cases htop : d x y = ⊤
  · have hPxy0 : P x y = 0 := by rw [← hjoint x y, htop_zero x y htop, ENNReal.toReal_zero]
    simp [htop_zero x y htop, hPxy0]
  · rw [ENNReal.ofReal_mul (hP0 x y), ENNReal.ofReal_toReal htop, ← hjoint x y,
      ENNReal.ofReal_toReal (ENNReal.mul_ne_top (p.apply_ne_top x) ((W x).apply_ne_top y))]

private lemma jointMatrix_mem_distConstrainedCouplings {p : PMF X} {d : X → X → ℝ≥0∞}
    {D : ℝ≥0∞} (hD : D ≠ ⊤) {W : DiscreteChannel X X}
    (hd : expectedExtDistortion p W d ≤ D) (hout : channelOutputPMF p W = p) :
    (Matrix.of fun x y ↦ (channelJointPMF p W (x, y)).toReal) ∈
      distConstrainedCouplings p d D.toReal := by
  let P : Matrix X X ℝ := Matrix.of fun x y ↦ (channelJointPMF p W (x, y)).toReal
  have hP0 : ∀ x y, 0 ≤ P x y := fun _ _ ↦ ENNReal.toReal_nonneg
  have hPm : P.HasMarginals (pReal p) (pReal p) := by
    rw [Matrix.hasMarginals_def]; refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · simp [P, pReal, channelJointPMF_apply, ENNReal.toReal_mul, ← Finset.mul_sum]
    · simpa [P, pReal, channelJointPMF_apply, ENNReal.toReal_mul, hout] using
        (toReal_channelOutputPMF_apply p W y).symm
  have hd_top : ∀ x y, d x y = ⊤ → p x * W x y = 0 := fun x y htop ↦ by
    by_contra hne; have hterm_top : p x * W x y * d x y = ⊤ := by rw [htop, ENNReal.mul_top hne]
    have hle1 := Finset.single_le_sum (f := fun y' ↦ p x * W x y' * d x y') (fun _ _ ↦ zero_le)
      (Finset.mem_univ y)
    have hle2 : (∑ y' : X, p x * W x y' * d x y') ≤ expectedExtDistortion p W d := by
      rw [expectedExtDistortion_def]
      exact Finset.single_le_sum (f := fun x' ↦ ∑ y' : X, p x' * W x' y' * d x' y')
        (fun _ _ ↦ zero_le) (Finset.mem_univ x)
    exact hD (top_le_iff.mp (hterm_top ▸ hle1.trans (hle2.trans hd)))
  have hP_top : ∀ x y, d x y = ⊤ → P x y = 0 := fun x y htop ↦ by
    dsimp only [P]; rw [Matrix.of_apply, channelJointPMF_apply, hd_top x y htop,
      ENNReal.toReal_zero]
  have hdist_eq := expectedExtDistortion_eq_ofReal_distLinear hP0
    (fun x y ↦ by simp [P, channelJointPMF_apply]) hd_top
  refine ⟨⟨⟨hP0, hPm⟩, hP_top⟩, (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp ?_⟩
  rwa [← hdist_eq, ENNReal.ofReal_toReal hD]

private lemma exists_channel_of_mem_distConstrainedCouplings {p : PMF X} {d : X → X → ℝ≥0∞}
    {D : ℝ≥0∞} (hD : D ≠ ⊤) {P : Matrix X X ℝ} (hP : P ∈ distConstrainedCouplings p d D.toReal) :
    ∃ W : DiscreteChannel X X, expectedExtDistortion p W d ≤ D ∧ channelOutputPMF p W = p ∧
      (Matrix.of fun x y ↦ (channelJointPMF p W (x, y)).toReal) = P ∧
      channelMutualInfoNat p W = Matrix.relEntropy P (prodRef p) := by
  rcases hP with ⟨⟨⟨hP0, hPm⟩, hPtop⟩, hPd⟩; rw [Matrix.hasMarginals_def] at hPm
  obtain ⟨W, hjoint⟩ := exists_condChannel p p P hP0 hPm.1
  have hmat : (Matrix.of fun x y ↦ (channelJointPMF p W (x, y)).toReal) = P := by
    ext x y; simp [channelJointPMF_apply, hjoint]
  have hout : channelOutputPMF p W = p := by
    ext y; rw [← ENNReal.toReal_eq_toReal_iff' ((channelOutputPMF p W).apply_ne_top y)
      (p.apply_ne_top y), toReal_channelOutputPMF_apply]
    simpa [← ENNReal.toReal_mul, hjoint, pReal] using hPm.2 y
  have hd_top : ∀ x y, d x y = ⊤ → p x * W x y = 0 := fun x y htop ↦
    ((ENNReal.toReal_eq_zero_iff _).mp (by rw [hjoint, hPtop x y htop])).resolve_right
      (ENNReal.mul_ne_top (p.apply_ne_top x) ((W x).apply_ne_top y))
  have hdist : expectedExtDistortion p W d ≤ D := by
    rw [expectedExtDistortion_eq_ofReal_distLinear hP0 hjoint hd_top, ← ENNReal.ofReal_toReal hD]
    exact ENNReal.ofReal_le_ofReal hPd
  exact ⟨W, hdist, hout, hmat, by rw [← relEntropy_jointMatrix_eq_mutualInfo hout, hmat]⟩

private lemma strictConvexOn_relEntropy (K : Matrix X X ℝ) :
    StrictConvexOn ℝ {P : Matrix X X ℝ | ∀ x y, 0 ≤ P x y} (fun P ↦ Matrix.relEntropy P K) := by
  refine ⟨fun P hP Q hQ a b ha hb _ x y ↦ add_nonneg (mul_nonneg ha (hP x y))
    (mul_nonneg hb (hQ x y)), fun P hP Q hQ hne a b ha hb hab ↦ ?_⟩
  have hex : ∃ x₀ y₀ : X, P x₀ y₀ ≠ Q x₀ y₀ := by
    by_contra hall; push Not at hall; exact hne (Matrix.ext hall)
  obtain ⟨x₀, y₀, hxy₀⟩ := hex
  let term (M : Matrix X X ℝ) (x y : X) : ℝ := M x y * Real.log (M x y) - M x y * Real.log (K x y)
  simp only [Matrix.relEntropy_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hle : ∀ x y : X, term (a • P + b • Q) x y ≤ a * term P x y + b * term Q x y := fun x y ↦ by
    have hc := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr (hP x y)) (Set.mem_Ici.mpr (hQ x y))
      ha.le hb.le hab
    simp only [term, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hc ⊢; linarith
  have hlt : term (a • P + b • Q) x₀ y₀ < a * term P x₀ y₀ + b * term Q x₀ y₀ := by
    have hsc := Real.strictConvexOn_mul_log.2 (Set.mem_Ici.mpr (hP x₀ y₀))
      (Set.mem_Ici.mpr (hQ x₀ y₀)) hxy₀ ha hb hab
    simp only [term, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hsc ⊢; linarith
  exact Finset.sum_lt_sum (fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hle x y)
    ⟨x₀, Finset.mem_univ x₀, Finset.sum_lt_sum (fun y _ ↦ hle x₀ y) ⟨y₀, Finset.mem_univ y₀, hlt⟩⟩

private lemma eq_of_min_relEntropy {K : Matrix X X ℝ} {C : Set (Matrix X X ℝ)}
    (hC_conv : Convex ℝ C) (hC_nn : ∀ P ∈ C, ∀ x y, 0 ≤ P x y) {P₁ P₂ : Matrix X X ℝ}
    (hP₁ : P₁ ∈ C) (hP₂ : P₂ ∈ C) (hmin₁ : ∀ Q ∈ C, Matrix.relEntropy P₁ K ≤ Matrix.relEntropy Q K)
    (hmin₂ : ∀ Q ∈ C, Matrix.relEntropy P₂ K ≤ Matrix.relEntropy Q K) : P₁ = P₂ := by
  by_contra hne; let M : Matrix X X ℝ := (1 / 2 : ℝ) • P₁ + (1 / 2 : ℝ) • P₂
  have hM_mem : M ∈ C := hC_conv hP₁ hP₂ (by norm_num) (by norm_num) (by norm_num)
  have hlt := (strictConvexOn_relEntropy K).2 (hC_nn P₁ hP₁) (hC_nn P₂ hP₂) hne
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hlt; linarith [hmin₁ M hM_mem, hmin₂ P₁ hP₁]

private lemma expEntryMatrix_nonneg_param_isCompletelyPositive {Y : Type*} [Finite Y]
    {d : Y → Y → ℝ≥0∞}
    (hV : ∀ lam : ℝ, 0 < lam → IsCompletelyPositive (expEntryMatrix d lam))
    {lam : ℝ} (hlam : 0 ≤ lam) : IsCompletelyPositive (expEntryMatrix d lam) := by
  rcases hlam.eq_or_lt with rfl | hpos
  · have htend : Filter.Tendsto (fun n : ℕ ↦ expEntryMatrix d (1 / ((n : ℝ) + 1)))
        Filter.atTop (nhds (expEntryMatrix d 0)) := by
      refine tendsto_pi_nhds.mpr fun x ↦ tendsto_pi_nhds.mpr fun y ↦ ?_
      simp only [expEntryMatrix_apply, neg_zero, zero_mul]; by_cases htop : d x y = ⊤
      · simp [htop]
      · simp only [htop, ↓reduceIte]; exact (Real.continuous_exp.tendsto 0).comp (by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg.mul_const
            (d x y).toReal)
    exact isClosed_isCompletelyPositive.mem_of_tendsto htend
      (Filter.Eventually.of_forall fun n ↦ hV _ (by positivity))
  · exact hV lam hpos

private lemma diag_ne_top_of_nonempty_couplings {p : PMF X} {d : X → X → ℝ≥0∞}
    (hV : ∀ lam : ℝ, 0 < lam → IsCompletelyPositive (expEntryMatrix d lam))
    (hne : (finiteDistCouplings p d).Nonempty) {x : X} (hx : p x ≠ 0) : d x x ≠ ⊤ := by
  obtain ⟨P₀, ⟨hP₀_nn, hP₀_m⟩, hP₀_top⟩ := hne; rw [Matrix.hasMarginals_def] at hP₀_m
  have hex : ∃ y : X, 0 < P₀ x y := by
    by_contra hall; push Not at hall
    have h0 : ∑ y : X, P₀ x y = 0 := Finset.sum_eq_zero fun y _ ↦ le_antisymm (hall y) (hP₀_nn x y)
    linarith [ENNReal.toReal_pos hx (p.apply_ne_top x), show ∑ y, P₀ x y = (p x).toReal from
      hP₀_m.1 x]
  obtain ⟨y, hy⟩ := hex; have hdxy : d x y ≠ ⊤ := fun htop ↦ hy.ne' (hP₀_top x y htop)
  have hcs := (expEntryMatrix_nonneg_param_isCompletelyPositive hV le_rfl).sq_le_mul_diag x y
  intro hxx
  simp only [expEntryMatrix_apply, hdxy, hxx, ↓reduceIte, neg_zero, zero_mul, Real.exp_zero] at hcs
  linarith

private lemma ne_top_trans_on_support {p : PMF X} {d : X → X → ℝ≥0∞}
    (hV : ∀ lam : ℝ, 0 < lam → IsCompletelyPositive (expEntryMatrix d lam))
    (hne : (finiteDistCouplings p d).Nonempty) {x y z : X}
    (hx : p x ≠ 0) (hy : p y ≠ 0) (hz : p z ≠ 0) (hxy : d x y ≠ ⊤) (hyz : d y z ≠ ⊤) :
    d x z ≠ ⊤ := by
  have hdsym := symm_of_isCompletelyPositive_expEntryMatrix one_ne_zero (hV 1 zero_lt_one)
  have hxx := diag_ne_top_of_nonempty_couplings hV hne hx
  have hyy := diag_ne_top_of_nonempty_couplings hV hne hy
  have hzz := diag_ne_top_of_nonempty_couplings hV hne hz
  have hyx : d y x ≠ ⊤ := by rwa [hdsym y x]
  have hzy : d z y ≠ ⊤ := by rwa [hdsym z y]
  intro hxz; have hzx : d z x = ⊤ := by rw [hdsym z x, hxz]
  let e : Fin 3 → X := fun i ↦ if i = 0 then x else if i = 1 then y else z
  let v : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else if i = 1 then -1 else 1
  have hv := ((expEntryMatrix_nonneg_param_isCompletelyPositive hV le_rfl).submatrix
    e).posSemidef.dotProduct_mulVec_nonneg v
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.submatrix_apply, star_trivial,
    e, v, Fin.isValue, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide, expEntryMatrix_apply, neg_zero, zero_mul, Real.exp_zero,
    hxx, hyy, hzz, hxy, hyx, hyz, hzy, hxz, hzx] at hv; linarith

private def supportClassFinset (p : PMF X) (d : X → X → ℝ≥0∞) (x : X) : Finset X := by
  classical exact Finset.univ.filter fun z ↦ p z ≠ 0 ∧ d x z ≠ ⊤
private lemma mem_supportClassFinset_iff {p : PMF X} {d : X → X → ℝ≥0∞} {x z : X} :
    z ∈ supportClassFinset p d x ↔ p z ≠ 0 ∧ d x z ≠ ⊤ := by classical simp [supportClassFinset]

private lemma supportClassFinset_eq_of_rel {p : PMF X} {d : X → X → ℝ≥0∞}
    (hV : ∀ lam : ℝ, 0 < lam → IsCompletelyPositive (expEntryMatrix d lam))
    (hne : (finiteDistCouplings p d).Nonempty) {x y : X}
    (hx : p x ≠ 0) (hy : p y ≠ 0) (hxy : d x y ≠ ⊤) :
    supportClassFinset p d x = supportClassFinset p d y := by
  have hdsym := symm_of_isCompletelyPositive_expEntryMatrix one_ne_zero (hV 1 zero_lt_one)
  have hyx : d y x ≠ ⊤ := by rwa [hdsym y x]
  ext z; simp only [mem_supportClassFinset_iff]
  exact ⟨fun ⟨hz, hxz⟩ ↦ ⟨hz, ne_top_trans_on_support hV hne hy hx hz hyx hxz⟩,
    fun ⟨hz, hyz⟩ ↦ ⟨hz, ne_top_trans_on_support hV hne hx hy hz hxy hyz⟩⟩

private def blockIndepCoupling (p : PMF X) (d : X → X → ℝ≥0∞) : Matrix X X ℝ :=
  Matrix.of fun x y ↦ by
    classical exact if p x ≠ 0 ∧ p y ≠ 0 ∧ d x y ≠ ⊤ then
      (p x).toReal * (p y).toReal / ∑ z ∈ supportClassFinset p d x, (p z).toReal else 0

private lemma sum_supportClassFinset_pos {p : PMF X} {d : X → X → ℝ≥0∞}
    (hV : ∀ lam : ℝ, 0 < lam → IsCompletelyPositive (expEntryMatrix d lam))
    (hne : (finiteDistCouplings p d).Nonempty) {x : X} (hx : p x ≠ 0) :
    0 < ∑ z ∈ supportClassFinset p d x, (p z).toReal :=
  lt_of_lt_of_le (ENNReal.toReal_pos hx (p.apply_ne_top x))
    (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
      (mem_supportClassFinset_iff.mpr ⟨hx, diag_ne_top_of_nonempty_couplings hV hne hx⟩))

private lemma blockIndepCoupling_props {p : PMF X} {d : X → X → ℝ≥0∞}
    (hV : ∀ lam : ℝ, 0 < lam → IsCompletelyPositive (expEntryMatrix d lam))
    (hne : (finiteDistCouplings p d).Nonempty) :
    IsCompletelyPositive (blockIndepCoupling p d) ∧
      blockIndepCoupling p d ∈ finiteDistCouplings p d ∧
      ∀ (lam : ℝ) (x y : X), blockIndepCoupling p d x y = 0 ↔
        (p x).toReal * expEntryMatrix d lam x y * (p y).toReal = 0 := by
  classical
  have hdsym := symm_of_isCompletelyPositive_expEntryMatrix one_ne_zero (hV 1 zero_lt_one)
  let Q := blockIndepCoupling p d
  have hQ_apply : ∀ x y, Q x y = if p x ≠ 0 ∧ p y ≠ 0 ∧ d x y ≠ ⊤ then
      (p x).toReal * (p y).toReal / ∑ z ∈ supportClassFinset p d x, (p z).toReal else 0 :=
    fun x y ↦ by simp [Q, blockIndepCoupling]
  let classes : Finset (Finset X) :=
    (Finset.univ.filter fun x ↦ p x ≠ 0).image (supportClassFinset p d)
  let v : Finset X → X → ℝ := fun B x ↦
    if x ∈ B then (p x).toReal / Real.sqrt (∑ z ∈ B, (p z).toReal) else 0
  have hQ_eq : Q = ∑ B ∈ classes, Matrix.vecMulVec (v B) (v B) := by
    ext x y; rw [hQ_apply]; simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, v]
    by_cases h : p x ≠ 0 ∧ p y ≠ 0 ∧ d x y ≠ ⊤
    · obtain ⟨hx, hy, hdxy⟩ := h
      have hCx : supportClassFinset p d x ∈ classes :=
        Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩, rfl⟩
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hx, hy, hdxy⟩ hc,
        Finset.sum_eq_single (supportClassFinset p d x)]
      · simp only [mem_supportClassFinset_iff.mpr ⟨hx, diag_ne_top_of_nonempty_couplings hV hne hx⟩,
          mem_supportClassFinset_iff.mpr ⟨hy, hdxy⟩, ↓reduceIte]
        rw [div_mul_div_comm, Real.mul_self_sqrt (sum_supportClassFinset_pos hV hne hx).le]
      · intro B hB hBne; obtain ⟨z₀, hz₀_S, rfl⟩ := Finset.mem_image.mp hB
        have hx_not : x ∉ supportClassFinset p d z₀ := fun hxB ↦ hBne
          (supportClassFinset_eq_of_rel hV hne (Finset.mem_filter.mp hz₀_S).2 hx
            (mem_supportClassFinset_iff.mp hxB).2)
        simp [hx_not]
      · intro hc; exact False.elim (hc hCx)
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
      refine (Finset.sum_eq_zero fun B hB ↦ ?_).symm
      obtain ⟨z₀, hz₀_S, rfl⟩ := Finset.mem_image.mp hB
      by_cases hxB : x ∈ supportClassFinset p d z₀
      · by_cases hyB : y ∈ supportClassFinset p d z₀
        · obtain ⟨hx, hzx⟩ := mem_supportClassFinset_iff.mp hxB
          obtain ⟨hy, hzy⟩ := mem_supportClassFinset_iff.mp hyB
          exact False.elim (h ⟨hx, hy, ne_top_trans_on_support hV hne hx
            (Finset.mem_filter.mp hz₀_S).2 hy (by rwa [hdsym x z₀]) hzy⟩)
        · simp [hyB]
      · simp [hxB]
  have hQ_cp : IsCompletelyPositive Q := hQ_eq ▸ isCompletelyPositive_sum classes fun B _ ↦
    isCompletelyPositive_vecMulVec fun x ↦ by
      dsimp only [v]
      split_ifs <;> [exact div_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _); exact le_rfl]
  have hQ_row : ∀ x : X, ∑ y : X, Q x y = (p x).toReal := fun x ↦ by
    by_cases hx : p x = 0
    · simp [hQ_apply, hx]
    · have hm_pos := sum_supportClassFinset_pos hV hne hx
      have hsum : ∑ y : X, Q x y = ∑ y ∈ supportClassFinset p d x,
          (p x).toReal * (p y).toReal / ∑ z ∈ supportClassFinset p d x, (p z).toReal := by
        rw [← Finset.sum_subset (Finset.subset_univ (supportClassFinset p d x))]
        · refine Finset.sum_congr rfl fun y hy ↦ ?_
          obtain ⟨hy0, hdxy⟩ := mem_supportClassFinset_iff.mp hy
          simp [hQ_apply, hx, hy0, hdxy]
        · intro y _ hy; rw [mem_supportClassFinset_iff] at hy
          rw [hQ_apply, ite_eq_right_iff]; rintro ⟨_, hy0, hdxy⟩; exact absurd ⟨hy0, hdxy⟩ hy
      rw [hsum, ← Finset.sum_div, ← Finset.mul_sum, mul_div_cancel_right₀ _ hm_pos.ne']
  have hQ_mem : Q ∈ finiteDistCouplings p d :=
    ⟨⟨hQ_cp.nonneg, (Matrix.hasMarginals_def _ _ _).mpr ⟨hQ_row, fun y ↦ by
      simpa [hQ_cp.apply_comm] using hQ_row y⟩⟩, fun x y htop ↦ by simp [hQ_apply, htop]⟩
  refine ⟨hQ_cp, hQ_mem, fun lam x y ↦ ?_⟩
  change Q x y = 0 ↔ _; rw [hQ_apply, expEntryMatrix_apply]
  by_cases h : p x ≠ 0 ∧ p y ≠ 0 ∧ d x y ≠ ⊤
  · obtain ⟨hx, hy, hdxy⟩ := h
    have hpx_pos := ENNReal.toReal_pos hx (p.apply_ne_top x)
    have hpy_pos := ENNReal.toReal_pos hy (p.apply_ne_top y)
    have hpos_Q := div_pos (mul_pos hpx_pos hpy_pos) (sum_supportClassFinset_pos hV hne hx)
    simp [hx, hy, hdxy, hpos_Q.ne', hpx_pos.ne', hpy_pos.ne']
  · simp only [h, ↓reduceIte, true_iff]; by_contra hne
    exact h ⟨fun hx ↦ hne (by simp [hx]), fun hy ↦ hne (by simp [hy]),
      fun ht ↦ hne (by simp [ht])⟩

private def gibbsKernel (p : PMF X) (d : X → X → ℝ≥0∞) (lam : ℝ) : Matrix X X ℝ :=
  Matrix.of fun x y ↦ (p x).toReal * expEntryMatrix d lam x y * (p y).toReal

private lemma relEntropy_gibbsKernel_eq {p : PMF X} {d : X → X → ℝ≥0∞} (lam : ℝ)
    {P : Matrix X X ℝ} (hP : P ∈ finiteDistCouplings p d) :
    Matrix.relEntropy P (gibbsKernel p d lam) =
      Matrix.relEntropy P (prodRef p) + lam * distLinear d P := by
  rcases hP with ⟨⟨hP0, hPm⟩, hPtop⟩
  simp only [Matrix.relEntropy_def, gibbsKernel, distLinear, Matrix.of_apply, prodRef, pReal,
    Matrix.vecMulVec_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hPxy : P x y = 0
  · simp [hPxy]
  · have hpos : 0 < P x y := lt_of_le_of_ne (hP0 x y) (Ne.symm hPxy)
    have hdxy : d x y ≠ ⊤ := fun htop ↦ hPxy (hPtop x y htop)
    have hle := hPm.apply_le hP0 x y
    have hpx : 0 < (p x).toReal := lt_of_lt_of_le hpos hle.1
    have hpy : 0 < (p y).toReal := lt_of_lt_of_le hpos hle.2
    simp only [expEntryMatrix_apply, hdxy, ↓reduceIte]
    have hmul : (p x).toReal * Real.exp (-lam * (d x y).toReal) * (p y).toReal =
        ((p x).toReal * (p y).toReal) * Real.exp (-lam * (d x y).toReal) := by ring
    rw [hmul, Real.log_mul (mul_pos hpx hpy).ne' (Real.exp_pos _).ne', Real.log_exp]; ring

private lemma isCompletelyPositive_of_min_gibbsKernel {p : PMF X} {d : X → X → ℝ≥0∞}
    (hV : ∀ lam : ℝ, 0 < lam → IsCompletelyPositive (expEntryMatrix d lam))
    (hne : (finiteDistCouplings p d).Nonempty) {lam : ℝ} (hlam : 0 ≤ lam) {P : Matrix X X ℝ}
    (hP_mem : P ∈ finiteDistCouplings p d)
    (hmin : ∀ Q ∈ finiteDistCouplings p d,
      Matrix.relEntropy P (gibbsKernel p d lam) ≤ Matrix.relEntropy Q (gibbsKernel p d lam)) :
    IsCompletelyPositive P := by
  have hV_lam := expEntryMatrix_nonneg_param_isCompletelyPositive hV hlam
  have hdsym := symm_of_isCompletelyPositive_expEntryMatrix one_ne_zero (hV 1 zero_lt_one)
  let K := gibbsKernel p d lam
  have hK_nn : ∀ x y, 0 ≤ K x y := fun x y ↦
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (expEntryMatrix_nonneg d lam x y))
      ENNReal.toReal_nonneg
  have hK_symm : ∀ x y, K x y = K y x := fun x y ↦ by
    simp only [K, gibbsKernel, Matrix.of_apply, hV_lam.apply_comm x y]; ring
  have hK0_imp_P0 : ∀ M ∈ finiteDistCouplings p d, ∀ x y, K x y = 0 → M x y = 0 := by
    rintro M ⟨⟨hM0, hMm⟩, hMtop⟩ x y hKxy
    rcases mul_eq_zero.mp hKxy with h1 | hpy0
    · rcases mul_eq_zero.mp h1 with hpx0 | hexp0
      · exact le_antisymm ((hMm.apply_le hM0 x y).1.trans_eq hpx0) (hM0 x y)
      · exact hMtop x y (by_contra fun htop ↦ by
          simp [expEntryMatrix_apply, htop, (Real.exp_pos _).ne'] at hexp0)
    · exact le_antisymm ((hMm.apply_le hM0 x y).2.trans_eq hpy0) (hM0 x y)
  have hPt_mem : Pᵀ ∈ finiteDistCouplings p d := by
    rcases hP_mem with ⟨⟨hP0, hPm⟩, hPtop⟩; rw [Matrix.hasMarginals_def] at hPm
    exact ⟨⟨fun x y ↦ hP0 y x, (Matrix.hasMarginals_def _ _ _).mpr ⟨hPm.2, hPm.1⟩⟩,
      fun x y htop ↦ hPtop y x (by rw [hdsym y x, htop])⟩
  have hrel_Pt : Matrix.relEntropy Pᵀ K = Matrix.relEntropy P K := by
    rw [Matrix.relEntropy_def, Matrix.relEntropy_def, Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by
      simp [Matrix.transpose_apply, hK_symm y x]
  have hP_symm : ∀ x y, P x y = P y x := fun x y ↦
    (congrArg (fun M : Matrix X X ℝ ↦ M x y)
      (eq_of_min_relEntropy (convex_finiteDistCouplings p d) (fun M hM ↦ hM.1.1) hPt_mem hP_mem
        (fun Q hQ ↦ hrel_Pt ▸ hmin Q hQ) hmin)).symm
  obtain ⟨_, hQ_mem, hQK_iff⟩ := blockIndepCoupling_props hV hne
  obtain ⟨u, v, hu, hv, huv⟩ := Matrix.exists_isDiagonalScaling_of_relEntropy_minOn_support
    hK_nn hP_mem.1.1 hP_mem.1.2 (hK0_imp_P0 P hP_mem)
    (fun Q hQ0 hQm hQK ↦ hmin Q ⟨⟨hQ0, hQm⟩, fun x y htop ↦
      hQK x y (by simp [K, gibbsKernel, expEntryMatrix_apply, htop])⟩)
    hQ_mem.1.1 hQ_mem.1.2 (hQK_iff lam)
  rw [Matrix.isDiagonalScaling_def] at huv
  let φ : X → ℝ := fun x ↦ Real.sqrt (u x * v x) * (p x).toReal
  have hP_diag : P = Matrix.of fun x y ↦ φ x * expEntryMatrix d lam x y * φ y := by
    ext x y; simp only [Matrix.of_apply, φ]
    have hrhs : Real.sqrt (u x * v x) * (p x).toReal * expEntryMatrix d lam x y *
        (Real.sqrt (u y * v y) * (p y).toReal) =
        (Real.sqrt (u x * v x) * Real.sqrt (u y * v y)) * K x y := by
      simp only [K, gibbsKernel, Matrix.of_apply]; ring
    rw [hrhs, huv x y]
    by_cases hKxy : K x y = 0
    · simp [hKxy]
    · have huv_sym : u x * v y = u y * v x := by
        have h1 := hP_symm x y; rw [huv x y, huv y x, hK_symm y x] at h1
        exact mul_right_cancel₀ hKxy (by linear_combination h1)
      have hsqrt : Real.sqrt (u x * v x) * Real.sqrt (u y * v y) = u x * v y := by
        rw [← Real.sqrt_mul (mul_nonneg (hu x).le (hv x).le),
          show u x * v x * (u y * v y) = (u x * v y) * (u y * v x) by ring,
          ← huv_sym, ← sq, Real.sqrt_sq (mul_nonneg (hu x).le (hv y).le)]
      rw [hsqrt]; ring
  rw [hP_diag]
  exact hV_lam.mul_left_right_diag_entrywise fun _ ↦
    mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg

private lemma nonneg_of_pos_quadrant {a b : ℝ}
    (h : ∀ t r : ℝ, 0 < t → 0 < r → 0 < a * t + b * r) : 0 ≤ a := by
  by_contra ha; push Not at ha
  by_cases hb : b ≤ 0
  · linarith [h 1 1 zero_lt_one zero_lt_one]
  · push Not at hb
    have h1 := h 1 ((-a) / (2 * b)) zero_lt_one (div_pos (neg_pos.mpr ha) (mul_pos zero_lt_two hb))
    have hmul : b * ((-a) / (2 * b)) = -a / 2 := by field_simp
    linarith

private lemma isCompletelyPositive_min_of_gt_sInf {p : PMF X} {d : X → X → ℝ≥0∞}
    (hV : ∀ lam : ℝ, 0 < lam → IsCompletelyPositive (expEntryMatrix d lam))
    {P₀ : Matrix X X ℝ} (hP₀ : P₀ ∈ finiteDistCouplings p d) {D' : ℝ}
    (hSlater : distLinear d P₀ < D') {P_star : Matrix X X ℝ}
    (hPs_mem : P_star ∈ distConstrainedCouplings p d D')
    (hPs_min : ∀ Q ∈ distConstrainedCouplings p d D',
      Matrix.relEntropy P_star (prodRef p) ≤ Matrix.relEntropy Q (prodRef p)) :
    IsCompletelyPositive P_star := by
  let Pfin := finiteDistCouplings p d
  let f : Matrix X X ℝ → ℝ := fun P ↦ Matrix.relEntropy P (prodRef p)
  let g : Matrix X X ℝ → ℝ := distLinear d
  let U : Set (ℝ × ℝ) := {z | ∃ P ∈ Pfin, g P - D' < z.1 ∧ f P - f P_star < z.2}
  have hU_conv : Convex ℝ U := by
    rintro z₁ ⟨P₁, hP₁, hg₁, hf₁⟩ z₂ ⟨P₂, hP₂, hg₂, hf₂⟩ a b ha hb hab
    rcases ha.eq_or_lt with rfl | ha_pos
    · obtain rfl : b = 1 := by linarith
      simpa using ⟨P₂, hP₂, hg₂, hf₂⟩
    rcases hb.eq_or_lt with rfl | hb_pos
    · obtain rfl : a = 1 := by linarith
      simpa using ⟨P₁, hP₁, hg₁, hf₁⟩
    refine ⟨a • P₁ + b • P₂, convex_finiteDistCouplings p d hP₁ hP₂ ha_pos.le hb_pos.le hab,
      ?_, ?_⟩
    · change distLinear d (a • P₁ + b • P₂) - D' < a * z₁.1 + b * z₂.1
      dsimp only [g] at hg₁ hg₂; rw [distLinear_combo]
      linarith [mul_lt_mul_of_pos_left hg₁ ha_pos, mul_lt_mul_of_pos_left hg₂ hb_pos,
        show (a + b) * D' = D' by rw [hab, one_mul]]
    · have hf_conv : f (a • P₁ + b • P₂) ≤ a * f P₁ + b * f P₂ := by
        simpa [f, smul_eq_mul] using ((strictConvexOn_relEntropy (prodRef p)).convexOn).2
          hP₁.1.1 hP₂.1.1 ha_pos.le hb_pos.le hab
      change f (a • P₁ + b • P₂) - f P_star < a * z₁.2 + b * z₂.2
      linarith [mul_lt_mul_of_pos_left hf₁ ha_pos, mul_lt_mul_of_pos_left hf₂ hb_pos,
        show (a + b) * f P_star = f P_star by rw [hab, one_mul]]
  have hU_open : IsOpen U := by
    have heq : U = ⋃ P ∈ Pfin, (Set.Ioi (g P - D') ×ˢ Set.Ioi (f P - f P_star)) := by
      ext ⟨t, r⟩; simp only [U, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_Ioi]
      exact ⟨fun ⟨P, hP, h1, h2⟩ ↦ ⟨P, hP, h1, h2⟩, fun ⟨P, hP, h1, h2⟩ ↦ ⟨P, hP, h1, h2⟩⟩
    rw [heq]; exact isOpen_biUnion fun _ _ ↦ isOpen_Ioi.prod isOpen_Ioi
  have h0_disj : ((0 : ℝ), (0 : ℝ)) ∉ U := by
    rintro ⟨P, hP, hg, hf⟩; linarith [show f P_star ≤ f P from hPs_min P ⟨hP, by linarith⟩]
  obtain ⟨L, hL⟩ := geometric_hahn_banach_open_point hU_conv hU_open h0_disj
  let α : ℝ := -L (1, 0); let β : ℝ := -L (0, 1)
  have hsep : ∀ t r : ℝ, (t, r) ∈ U → 0 < α * t + β * r := fun t r htr ↦ by
    have hlt := hL (t, r) htr
    have hdecomp : (t, r) = t • ((1 : ℝ), (0 : ℝ)) + r • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, map_zero, hdecomp, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul] at hlt; dsimp only [α, β]; linarith
  have hPs_in : ∀ t r : ℝ, 0 < t → 0 < r → (t, r) ∈ U := fun t r ht hr ↦
    ⟨P_star, hPs_mem.1, by linarith [hPs_mem.2], by simp [hr]⟩
  have hα_nn : 0 ≤ α := nonneg_of_pos_quadrant (a := α) (b := β)
    fun t r ht hr ↦ hsep t r (hPs_in t r ht hr)
  have hβ_nn : 0 ≤ β := nonneg_of_pos_quadrant (a := β) (b := α) fun r t hr ht ↦ by
    linarith [hsep t r (hPs_in t r ht hr)]
  have hβ_pos : 0 < β := by
    refine lt_of_le_of_ne hβ_nn fun hβ0 ↦ ?_; let t₀ : ℝ := (g P₀ - D') / 2
    have h := hsep t₀ (|f P₀ - f P_star| + 1)
      ⟨P₀, hP₀, by dsimp [t₀]; linarith, by linarith [le_abs_self (f P₀ - f P_star)]⟩
    rw [← hβ0, zero_mul, add_zero] at h; nlinarith [show t₀ < 0 by dsimp [t₀]; linarith]
  have hineq : ∀ P ∈ Pfin, 0 ≤ α * (g P - D') + β * (f P - f P_star) := fun P hP ↦ by
    by_contra hneg; push Not at hneg
    let s := α * (g P - D') + β * (f P - f P_star); let ε : ℝ := (-s) / (2 * (α + β + 1))
    have hε : 0 < ε := div_pos (by dsimp [s]; linarith) (by positivity)
    have h := hsep _ _ (⟨P, hP, by linarith, by linarith⟩ :
      (g P - D' + ε, f P - f P_star + ε) ∈ U)
    have hle_ε : (α + β) * ε ≤ -s / 2 := by
      dsimp only [ε]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) zero_lt_two]
      nlinarith [show 0 < -s by dsimp [s]; linarith]
    linarith [show α * (g P - D' + ε) + β * (f P - f P_star + ε) = s + (α + β) * ε by
      dsimp [s]; ring]
  let lam : ℝ := α / β
  refine isCompletelyPositive_of_min_gibbsKernel hV ⟨P₀, hP₀⟩ (div_nonneg hα_nn hβ_pos.le)
    hPs_mem.1 fun Q hQ ↦ ?_
  rw [relEntropy_gibbsKernel_eq lam hPs_mem.1, relEntropy_gibbsKernel_eq lam hQ]
  have hmono : α * (g Q - D') ≤ α * (g Q - g P_star) :=
    mul_le_mul_of_nonneg_left (by linarith [show g P_star ≤ D' from hPs_mem.2]) hα_nn
  have hdiv : 0 ≤ (α * (g Q - g P_star) + β * (f Q - f P_star)) / β :=
    div_nonneg (by linarith [hineq Q hQ]) hβ_pos.le
  have hsimp : (α * (g Q - g P_star) + β * (f Q - f P_star)) / β =
      lam * (g Q - g P_star) + (f Q - f P_star) := by dsimp [lam]; field_simp
  change f P_star + lam * g P_star ≤ f Q + lam * g Q; linarith

private lemma isCompletelyPositive_min_distConstrainedCouplings {p : PMF X} {d : X → X → ℝ≥0∞}
    (hV : ∀ lam : ℝ, 0 < lam → IsCompletelyPositive (expEntryMatrix d lam))
    {D' : ℝ} {P_star : Matrix X X ℝ} (hPs_mem : P_star ∈ distConstrainedCouplings p d D')
    (hPs_min : ∀ Q ∈ distConstrainedCouplings p d D',
      Matrix.relEntropy P_star (prodRef p) ≤ Matrix.relEntropy Q (prodRef p)) :
    IsCompletelyPositive P_star := by
  let f : Matrix X X ℝ → ℝ := fun P ↦ Matrix.relEntropy P (prodRef p); let g := distLinear d
  obtain ⟨P₀, hP₀_mem, hP₀_min⟩ := (isCompact_finiteDistCouplings p d).exists_isMinOn
    ⟨P_star, hPs_mem.1⟩ (continuous_distLinear d).continuousOn
  rcases ((isMinOn_iff.mp hP₀_min P_star hPs_mem.1).trans hPs_mem.2).lt_or_eq with hSlater | hEq
  · exact isCompletelyPositive_min_of_gt_sInf hV hP₀_mem hSlater hPs_mem hPs_min
  · subst hEq; let D_seq : ℕ → ℝ := fun n ↦ g P₀ + 1 / ((n : ℝ) + 1)
    have hPs_in_seq : ∀ n : ℕ, P_star ∈ distConstrainedCouplings p d (D_seq n) := fun n ↦
      ⟨hPs_mem.1, hPs_mem.2.trans (by
        dsimp [D_seq]; linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity])⟩
    have hex_n : ∀ n : ℕ, ∃ Pn ∈ distConstrainedCouplings p d (D_seq n),
        ∀ Q ∈ distConstrainedCouplings p d (D_seq n), f Pn ≤ f Q := fun n ↦ by
      obtain ⟨Pn, hPn_mem, hPn_min⟩ :=
        (isCompact_distConstrainedCouplings p d (D_seq n)).exists_isMinOn ⟨P_star, hPs_in_seq n⟩
          (Matrix.continuous_relEntropy _).continuousOn
      exact ⟨Pn, hPn_mem, fun Q hQ ↦ isMinOn_iff.mp hPn_min Q hQ⟩
    let P_seq : ℕ → Matrix X X ℝ := fun n ↦ Classical.choose (hex_n n)
    have hPseq := fun n ↦ Classical.choose_spec (hex_n n)
    have hPseq_cp : ∀ n : ℕ, IsCompletelyPositive (P_seq n) := fun n ↦
      isCompletelyPositive_min_of_gt_sInf hV hP₀_mem
        (by dsimp [D_seq]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
        (hPseq n).1 (hPseq n).2
    let unmat : Matrix X X ℝ → (X → X → ℝ) := fun M x y ↦ M x y
    have hcomp_pi : IsCompact (unmat '' finiteDistCouplings p d) :=
      (isCompact_finiteDistCouplings p d).image (by fun_prop)
    obtain ⟨q_lim, ⟨Q_lim, hQ_Pfin, hq_eq⟩, φ, hφ_mono, hφ_pi⟩ :=
      hcomp_pi.isSeqCompact fun n ↦ ⟨P_seq n, (hPseq n).1.1, rfl⟩
    have hφ_tend : Filter.Tendsto (fun k ↦ P_seq (φ k)) Filter.atTop (nhds Q_lim) :=
      tendsto_pi_nhds.mpr fun x ↦ tendsto_pi_nhds.mpr fun y ↦ by
        have hxy := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hφ_pi x)) y; rwa [← hq_eq] at hxy
    have hD_tend : Filter.Tendsto (fun k ↦ D_seq (φ k)) Filter.atTop (nhds (g P₀)) := by
      simpa [D_seq] using tendsto_const_nhds.add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop)
    have hQ_mem : Q_lim ∈ distConstrainedCouplings p d (g P₀) :=
      ⟨hQ_Pfin, le_of_tendsto_of_tendsto
        ((continuous_distLinear d).continuousAt.tendsto.comp hφ_tend) hD_tend
        (Filter.Eventually.of_forall fun k ↦ (hPseq (φ k)).1.2)⟩
    have hQ_f : f Q_lim ≤ f P_star :=
      le_of_tendsto ((Matrix.continuous_relEntropy _).continuousAt.tendsto.comp hφ_tend)
        (Filter.Eventually.of_forall fun k ↦ (hPseq (φ k)).2 P_star (hPs_in_seq (φ k)))
    have hQ_eq : Q_lim = P_star :=
      eq_of_min_relEntropy (convex_distConstrainedCouplings p d (g P₀))
        (fun M hM ↦ hM.1.1.1) hQ_mem hPs_mem (fun R hR ↦ hQ_f.trans (hPs_min R hR)) hPs_min
    subst hQ_eq; exact isClosed_isCompletelyPositive.mem_of_tendsto hφ_tend
      (Filter.Eventually.of_forall fun k ↦ hPseq_cp (φ k))

/-- When `expEntryMatrix d lam` is CP for all `0 < lam` and a feasible zero-perception channel
exists at distortion `D`, `perfectPerceptionRDF p d D` is attained by a CP coupling channel. -/
theorem exists_cp_optimal_perfectPerceptionRDF (p : PMF X) (d : X → X → ℝ≥0∞)
    (hV : ∀ lam : ℝ, 0 < lam → IsCompletelyPositive (expEntryMatrix d lam)) {D : ℝ≥0∞}
    (hfeas : {W : DiscreteChannel X X |
      expectedExtDistortion p W d ≤ D ∧ channelOutputPMF p W = p}.Nonempty) :
    ∃ W_star : DiscreteChannel X X, expectedExtDistortion p W_star d ≤ D ∧
      channelOutputPMF p W_star = p ∧
      ENNReal.ofReal (channelMutualInfoNat p W_star) = perfectPerceptionRDF p d D ∧
      IsCompletelyPositive (Matrix.of fun x y ↦ (channelJointPMF p W_star (x, y)).toReal) := by
  by_cases hD : D = ⊤
  · subst hD; let W₀ : DiscreteChannel X X := fun _ ↦ p
    have hout : channelOutputPMF p W₀ = p := by ext y; simp [channelOutputPMF_def, W₀]
    have hmi : channelMutualInfoNat p W₀ = 0 := by
      rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, hout]; simp [W₀, ← Finset.sum_mul]
    have hmat : (Matrix.of fun x y ↦ (channelJointPMF p W₀ (x, y)).toReal) = prodRef p := by
      ext x y; simp only [Matrix.of_apply, W₀, prodRef, Matrix.vecMulVec_apply,
        channelJointPMF_apply, ENNReal.toReal_mul]
    refine ⟨W₀, le_top, hout, ?_, hmat ▸ isCompletelyPositive_vecMulVec fun _ ↦
      ENNReal.toReal_nonneg⟩
    rw [hmi, ENNReal.ofReal_zero, perfectPerceptionRDF_top_eq_zero]
  · obtain ⟨W_init, hW_init_d, hW_init_out⟩ := hfeas
    have hP_init := jointMatrix_mem_distConstrainedCouplings hD hW_init_d hW_init_out
    obtain ⟨P_star, hPs_mem, hPs_min_on⟩ :=
      (isCompact_distConstrainedCouplings p d D.toReal).exists_isMinOn ⟨_, hP_init⟩
        (Matrix.continuous_relEntropy _).continuousOn
    have hPs_min : ∀ Q ∈ distConstrainedCouplings p d D.toReal,
        Matrix.relEntropy P_star (prodRef p) ≤ Matrix.relEntropy Q (prodRef p) :=
      fun Q hQ ↦ isMinOn_iff.mp hPs_min_on Q hQ
    have hPs_cp := isCompletelyPositive_min_distConstrainedCouplings hV hPs_mem hPs_min
    obtain ⟨W_star, hWs_d, hWs_out, hWs_mat, hWs_mi⟩ :=
      exists_channel_of_mem_distConstrainedCouplings hD hPs_mem
    refine ⟨W_star, hWs_d, hWs_out, ?_, hWs_mat ▸ hPs_cp⟩
    rw [perfectPerceptionRDF_def]
    refine le_antisymm (le_sInf ?_) (sInf_le ⟨W_star, ⟨hWs_d, hWs_out⟩, rfl⟩)
    rintro _ ⟨W, ⟨hWd, hWout⟩, rfl⟩
    rw [ENNReal.ofReal_le_ofReal_iff (channelMutualInfoNat_nonneg p W), hWs_mi,
      ← relEntropy_jointMatrix_eq_mutualInfo hWout]
    exact hPs_min _ (jointMatrix_mem_distConstrainedCouplings hD hWd hWout)

/-- Under complete positivity of `expEntryMatrix d lam` for all `0 < lam`, `perfectPerceptionRDF`
equals the infimum over symmetrized finite latent Markov channels `pZX : DiscreteChannel X (Fin r)`
(`1 ≤ r`) meeting the distortion budget `D`. -/
theorem perfectPerceptionRDF_eq_iInf_symmetrizedChannel (p : PMF X) (d : X → X → ℝ≥0∞)
    (hV : ∀ lam : ℝ, 0 < lam → IsCompletelyPositive (expEntryMatrix d lam)) (D : ℝ≥0∞) :
    perfectPerceptionRDF p d D =
      ⨅ (r : ℕ) (_ : 1 ≤ r) (pZX : DiscreteChannel X (Fin r))
        (_ : expectedExtDistortion p (symmetrizedChannel p pZX) d ≤ D),
        ENNReal.ofReal (channelMutualInfoNat p (symmetrizedChannel p pZX)) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun r ↦ le_iInf fun _ ↦ le_iInf fun pZX ↦ le_iInf fun hd ↦ ?_
    rw [perfectPerceptionRDF_def]
    exact sInf_le ⟨symmetrizedChannel p pZX, ⟨hd, channelOutputPMF_symmetrizedChannel p pZX⟩, rfl⟩
  · by_cases hfeas : {W : DiscreteChannel X X |
        expectedExtDistortion p W d ≤ D ∧ channelOutputPMF p W = p}.Nonempty
    · obtain ⟨W_star, hWd, _, hWopt, hWcp⟩ := exists_cp_optimal_perfectPerceptionRDF p d hV hfeas
      obtain ⟨r, hr, pZX, _, _, hdist, hmi, _⟩ :=
        exists_latent_channel_of_jointMatrix_isCompletelyPositive hWcp
      have hd_sym := (hdist d).trans_le hWd
      calc (⨅ (r : ℕ) (_ : 1 ≤ r) (pZX : DiscreteChannel X (Fin r))
              (_ : expectedExtDistortion p (symmetrizedChannel p pZX) d ≤ D),
              ENNReal.ofReal (channelMutualInfoNat p (symmetrizedChannel p pZX)))
          ≤ ENNReal.ofReal (channelMutualInfoNat p (symmetrizedChannel p pZX)) :=
            iInf_le_of_le r (iInf_le_of_le hr (iInf_le_of_le pZX (iInf_le _ hd_sym)))
        _ = perfectPerceptionRDF p d D := by rw [hmi, hWopt]
    · rw [perfectPerceptionRDF_def, Set.not_nonempty_iff_eq_empty.mp hfeas, Set.image_empty,
        sInf_empty]
      exact le_top

/-- Variational characterization of the zero-perception rate-distortion-perception function
`rdpFunction p d γ D 0` via symmetrized latent Markov chains `X - Z - Y`. -/
theorem thm_perc_rdp_perfect (p : PMF X) (d : X → X → ℝ≥0∞)
    {γ : PMF X → PMF X → ℝ≥0∞} (hγ : ∀ P Q, γ P Q = 0 ↔ P = Q)
    (hV : ∀ lam : ℝ, 0 < lam → IsCompletelyPositive (expEntryMatrix d lam)) (D : ℝ≥0∞) :
    rdpFunction p d γ D 0 =
      ⨅ (r : ℕ) (_ : 1 ≤ r) (pZX : DiscreteChannel X (Fin r))
        (_ : expectedExtDistortion p (symmetrizedChannel p pZX) d ≤ D),
        ENNReal.ofReal (channelMutualInfoNat p (symmetrizedChannel p pZX)) := by
  rw [rdpFunction_zero_eq_perfectPerceptionRDF p d hγ D,
    perfectPerceptionRDF_eq_iInf_symmetrizedChannel p d hV D]

/-- Attainment of `rdpFunction p d γ D 0` via log-likelihood loss compression: whenever a feasible
zero-perception channel exists at distortion `D`, there exist `r ≥ 1` and
`pZX : DiscreteChannel X (Fin r)` such that `symmetrizedChannel p pZX` attains
`rdpFunction p d γ D 0` while `backwardChannel p pZX` achieves `rlldf` at `H(Z | X)`. -/
theorem thm_perc_exists_latent_rlldf [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : PMF X) (d : X → X → ℝ≥0∞)
    {γ : PMF X → PMF X → ℝ≥0∞} (hγ : ∀ P Q, γ P Q = 0 ↔ P = Q)
    (hV : ∀ lam : ℝ, 0 < lam → IsCompletelyPositive (expEntryMatrix d lam)) {D : ℝ≥0∞}
    (hfeas : (rdpFeasibleChannels p d γ D 0).Nonempty) :
    ∃ (r : ℕ), 1 ≤ r ∧ ∃ (pZX : DiscreteChannel X (Fin r)),
      symmetrizedChannel p pZX ∈ rdpFeasibleChannels p d γ D 0 ∧
      ENNReal.ofReal (channelMutualInfoNat p (symmetrizedChannel p pZX)) =
        rdpFunction p d γ D 0 ∧
      IsConsistentModel (channelOutputPMF p pZX) pZX p ∧
      backwardChannel p pZX ∈ extRdFeasibleChannels (channelOutputPMF p pZX)
        (logLikelihoodDistortion pZX)
        (ENNReal.ofReal (condEntropyReal ((channelJointPMF p pZX).map Prod.swap).toMeasure)) ∧
      rlldf (channelOutputPMF p pZX) pZX
        (ENNReal.ofReal (condEntropyReal ((channelJointPMF p pZX).map Prod.swap).toMeasure)) =
        ENNReal.ofReal (channelMutualInfoNat p pZX) ∧
      ENNReal.ofReal (channelMutualInfoNat (channelOutputPMF p pZX) (backwardChannel p pZX)) =
        ENNReal.ofReal (channelMutualInfoNat p pZX) := by
  have hfeas' : {W : DiscreteChannel X X |
      expectedExtDistortion p W d ≤ D ∧ channelOutputPMF p W = p}.Nonempty := by
    rwa [← rdpFeasibleChannels_zero_eq p d hγ D]
  obtain ⟨W_star, hWd, _, hWopt, hWcp⟩ := exists_cp_optimal_perfectPerceptionRDF p d hV hfeas'
  obtain ⟨r, hr, pZX, _, hdist, hmi, hcons, hback_feas, hrlldf, hback_mi⟩ :=
    exists_latent_of_jointMatrix_isCompletelyPositive d hWcp
  refine ⟨r, hr, pZX, symmetrizedChannel_mem_rdpFeasibleChannels p hγ pZX (hdist.trans_le hWd),
    ?_, hcons, hback_feas, hrlldf, hback_mi⟩
  rw [hmi, hWopt, rdpFunction_zero_eq_perfectPerceptionRDF p d hγ D]

end OptimalCouplingAndTheoremFour

end Papers.arxiv_2601_16461
