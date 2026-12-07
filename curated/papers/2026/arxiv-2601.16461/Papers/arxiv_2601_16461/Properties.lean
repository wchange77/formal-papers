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

public import Papers.arxiv_2601_16461.Defs

import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Properties of the Rate-Distortion Function under Log-Likelihood Loss

Formalization of Section 3 (`\label{sec:properties}`, `L470–5091`) and Appendices A–B
(`\label{app:prop}`, `L5328–5478`; `\label{app:logloss}`, `L5480–5510`) of `arXiv:2601.16461v1`.

## Main declarations

- `Papers.arxiv_2601_16461.channelPolytope`, `extRateDistortion_attained`, `rlldf_attained`:
  compactness of the stochastic channel polytope and attainment of extended RDF and RLLDF.
- `Papers.arxiv_2601_16461.rlldf_ne_top_iff`, `rlldf_eq_zero_iff`: feasibility (`D_min ≤ D`)
  and zero-rate (`D_max ≤ D`) characterizations.
- `Papers.arxiv_2601_16461.rlldf_dMin_attained`, `rlldf_dMin_eq`,
  `errata_thm_prop1_dMin_top_counterexample`, `rlldf_dMax_eq_zero`,
  `rlldf_specialOperatingPoint`: extreme operating points (`D_min` under `dMin ≠ ⊤`, plus
  counterexample at `dMin = ⊤`, and `D_max`) and consistent-model posterior operating point
  `D* = H(X | U)`.
- `Papers.arxiv_2601_16461.logLossRDF_eq_ofReal_sub`, `logLossRDF_le_rlldf`,
  `rlldf_eq_logLossRDF_of_isConsistentModel`: closed-form log-loss RDF `(H(X) - D)⁺`, lower bound
  on RLLDF, and equality at `D* = H(X | U)`.
- `Papers.arxiv_2601_16461.rlldf_eq_sub_of_two_consistentModels`,
  `exists_bool_finThree_two_consistentModels`: affine `H(X) - D` segment between two consistent
  priors and concrete `Bool × Fin 3` non-identifiable model witness.

## Source correspondence

From `main.tex` (`arXiv:2601.16461v1`):
- Theorem 1 & Appendix A (`\label{thm:prop1}`, `L474–495`,
  `L5328–5478`): `rlldf_attained`, `rlldf_ne_top_iff`, `rlldf_eq_zero_iff`,
  `rlldf_dMin_attained`, `rlldf_dMin_eq`, `errata_thm_prop1_dMin_top_counterexample`,
  `rlldf_dMax_eq_zero`, `rlldf_specialOperatingPoint`.
- Section 3.1, Theorem 2 & Appendix B (`\label{eq:comp:llrd}`, `L501–506`, `L5074–5080`,
  `L5480–5510`): `logLossRDF_eq_ofReal_sub`,
  `logLossRDF_le_rlldf`, `rlldf_eq_logLossRDF_of_isConsistentModel`.
- Section 3.1 Corollary & Figure 4 (`\label{fig:example2}`, `L3576–5073`, `L5084–5091`):
  `rlldf_eq_sub_of_two_consistentModels`, `exists_bool_finThree_two_consistentModels`.

## Formalization Notes

- Theorem 1(i) (`\label{thm:prop1}`, `L483–487` & Appendix A `\label{eq:sss}`,
  `L5354–5362`): The variational formula for `R_{ℓℓ}(D_min)` requires `D_min < ∞` (`dMin p pXU ≠ ⊤`,
  equivalently `∀ x ∈ supp(p), ∃ u, P_{X|U}(x|u) > 0`). When `dMin p pXU = ⊤`, constant zero-rate
  channels satisfy `∞ ≤ ∞` so `rlldf p pXU ⊤ = 0`, whereas the tie-set infimum can remain strictly
  positive (`errata_thm_prop1_dMin_top_counterexample` on uniform `Fin 3` and `U = Bool`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2601_16461

/-! ### Compactness, lower semicontinuity, and attainment -/

section CompactnessAndAttainment

variable {X Y U : Type*}

/-- Channel probability polytope `{w : X → Y → ℝ | (∀ x y, 0 ≤ w x y) ∧ ∀ x, ∑ y, w x y = 1}`. -/
def channelPolytope (X Y : Type*) [Fintype Y] : Set (X → Y → ℝ) :=
  {w | (∀ x y, 0 ≤ w x y) ∧ ∀ x, ∑ y : Y, w x y = 1}

lemma channelPolytope_def (X Y : Type*) [Fintype Y] :
    channelPolytope X Y = {w | (∀ x y, 0 ≤ w x y) ∧ ∀ x, ∑ y : Y, w x y = 1} := by rfl

@[simp] lemma mem_channelPolytope_iff [Fintype Y] {w : X → Y → ℝ} :
    w ∈ channelPolytope X Y ↔ (∀ x y, 0 ≤ w x y) ∧ ∀ x, ∑ y : Y, w x y = 1 := by rfl

/-- Compactness of `channelPolytope X Y` for finite output alphabet `Y`. -/
theorem isCompact_channelPolytope (X Y : Type*) [Fintype Y] : IsCompact (channelPolytope X Y) := by
  have hK : channelPolytope X Y = (⋂ x : X, ⋂ y : Y, {w : X → Y → ℝ | 0 ≤ w x y}) ∩
      (⋂ x : X, {w : X → Y → ℝ | ∑ y : Y, w x y = 1}) := by ext w; simp [channelPolytope_def]
  have hclosed : IsClosed (channelPolytope X Y) := hK ▸ (isClosed_iInter fun x ↦ isClosed_iInter
    fun y ↦ isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_iInter fun x ↦ isClosed_eq (by fun_prop) continuous_const)
  exact isCompact_Icc.of_isClosed_subset hclosed fun w hw ↦ ⟨hw.1, fun x y ↦
    (Finset.single_le_sum (fun y' _ ↦ hw.1 x y') (Finset.mem_univ y)).trans_eq (hw.2 x)⟩

/-- Sequential compactness of `channelPolytope X Y` for finite alphabets `X, Y`. -/
theorem isSeqCompact_channelPolytope (X Y : Type*) [Finite X] [Fintype Y] :
    IsSeqCompact (channelPolytope X Y) := (isCompact_channelPolytope X Y).isSeqCompact

private lemma channel_mem_channelPolytope [Fintype Y] (W : DiscreteChannel X Y) :
    (fun x y ↦ (W x y).toReal) ∈ channelPolytope X Y :=
  ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun x ↦ (W x).sum_toReal_eq_one⟩

private lemma channel_of_polytope [Fintype Y] {w : X → Y → ℝ} (hw : w ∈ channelPolytope X Y) :
    ∃ W : DiscreteChannel X Y, ∀ x y, (W x y).toReal = w x y :=
  ⟨fun x ↦ PMF.ofFintype (fun y ↦ ENNReal.ofReal (w x y)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hw.1 x y, hw.2 x, ENNReal.ofReal_one]),
    fun x y ↦ by rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw.1 x y)]⟩

/-- Real-valued mutual information functional on `X → Y → ℝ` extending `channelMutualInfoNat`. -/
def polyMutualInfoNat [Fintype X] [Fintype Y] (p : PMF X) (w : X → Y → ℝ) : ℝ :=
  (∑ y : Y, Real.negMulLog (∑ x : X, (p x).toReal * w x y)) -
    ∑ x : X, (p x).toReal * ∑ y : Y, Real.negMulLog (w x y)

lemma polyMutualInfoNat_def [Fintype X] [Fintype Y] (p : PMF X) (w : X → Y → ℝ) :
    polyMutualInfoNat p w = (∑ y : Y, Real.negMulLog (∑ x : X, (p x).toReal * w x y)) -
      ∑ x : X, (p x).toReal * ∑ y : Y, Real.negMulLog (w x y) := by rfl

@[simp] lemma polyMutualInfoNat_channel [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) :
    polyMutualInfoNat p (fun x y ↦ (W x y).toReal) = channelMutualInfoNat p W := by
  rw [polyMutualInfoNat_def, channelMutualInfoNat_eq_sub_pmfShannonEntropyReal,
    pmfShannonEntropyReal_def]; simp_rw [← toReal_channelOutputPMF_apply, pmfShannonEntropyReal_def]

/-- Continuity of `polyMutualInfoNat p` on `X → Y → ℝ`. -/
theorem continuous_polyMutualInfoNat [Fintype X] [Fintype Y] (p : PMF X) :
    Continuous (polyMutualInfoNat (Y := Y) p) := by
  rw [show polyMutualInfoNat (Y := Y) p = fun w ↦ (∑ y : Y, Real.negMulLog
    (∑ x : X, (p x).toReal * w x y)) - ∑ x : X, (p x).toReal * ∑ y : Y, Real.negMulLog (w x y) from
    funext (polyMutualInfoNat_def p)]; fun_prop

/-- Extended-real expected distortion functional on `X → Y → ℝ` extending
`expectedExtDistortion`. -/
def polyExtDistortion [Fintype X] [Fintype Y] (p : PMF X) (d : X → Y → ℝ≥0∞)
    (w : X → Y → ℝ) : ℝ≥0∞ := ∑ x : X, ∑ y : Y, p x * ENNReal.ofReal (w x y) * d x y

lemma polyExtDistortion_def [Fintype X] [Fintype Y] (p : PMF X) (d : X → Y → ℝ≥0∞)
    (w : X → Y → ℝ) :
    polyExtDistortion p d w = ∑ x : X, ∑ y : Y, p x * ENNReal.ofReal (w x y) * d x y := by rfl

@[simp] lemma polyExtDistortion_channel [Fintype X] [Fintype Y] (p : PMF X) (d : X → Y → ℝ≥0∞)
    (W : DiscreteChannel X Y) :
    polyExtDistortion p d (fun x y ↦ (W x y).toReal) = expectedExtDistortion p W d := by
  rw [polyExtDistortion_def, expectedExtDistortion_def]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
    rw [ENNReal.ofReal_toReal ((W x).apply_ne_top y)]

private lemma polyExtDistortion_le_iff_real [Fintype X] [Fintype Y] (p : PMF X)
    (d : X → Y → ℝ≥0∞) {D : ℝ≥0∞} (hD : D ≠ ⊤) (w : X → Y → ℝ) :
    polyExtDistortion p d w ≤ D ↔ (∀ x y, p x ≠ 0 → d x y = ⊤ → w x y ≤ 0) ∧
      ∑ x : X, ∑ y : Y, (if d x y = ⊤ then 0 else (p x).toReal * (d x y).toReal) *
        max 0 (w x y) ≤ D.toReal := by
  have heq : ∀ (_ : ∀ x y, p x ≠ 0 → d x y = ⊤ → w x y ≤ 0), polyExtDistortion p d w =
      ENNReal.ofReal (∑ x : X, ∑ y : Y,
        (if d x y = ⊤ then 0 else (p x).toReal * (d x y).toReal) * max 0 (w x y)) := fun hw ↦ by
    have hnn : ∀ x y, 0 ≤
        (if d x y = ⊤ then 0 else (p x).toReal * (d x y).toReal) * max 0 (w x y) := fun x y ↦ by
      split_ifs <;> positivity
    rw [polyExtDistortion_def, ENNReal.ofReal_sum_of_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
      hnn x y]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hnn x y]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hdy : d x y = ⊤
    · simp only [hdy, ↓reduceIte, zero_mul, ENNReal.ofReal_zero]
      by_cases hpx : p x = 0 <;> [simp [hpx]; simp [ENNReal.ofReal_of_nonpos (hw x y hpx hdy)]]
    · have hmax : ENNReal.ofReal (w x y) = ENNReal.ofReal (max 0 (w x y)) := by
        rcases le_total 0 (w x y) with h | h
        · rw [max_eq_right h]
        · rw [max_eq_left h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
      simp only [hdy, ↓reduceIte]; rw [mul_right_comm (p x), hmax,
        ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (p.apply_ne_top x), ENNReal.ofReal_toReal hdy]
  refine ⟨fun hle ↦ ?_, fun ⟨hz, hr⟩ ↦
    (heq hz).symm ▸ (ENNReal.ofReal_le_ofReal hr).trans_eq (ENNReal.ofReal_toReal hD)⟩
  have hz : ∀ x y, p x ≠ 0 → d x y = ⊤ → w x y ≤ 0 := fun x y hpx hdy ↦ by
    by_contra hlt; push Not at hlt
    have ht : p x * ENNReal.ofReal (w x y) * d x y = ⊤ :=
      hdy ▸ ENNReal.mul_top (mul_ne_zero hpx (ENNReal.ofReal_pos.2 hlt).ne')
    have h1 : p x * ENNReal.ofReal (w x y) * d x y ≤ polyExtDistortion p d w :=
      (Finset.single_le_sum (f := fun y' ↦ p x * ENNReal.ofReal (w x y') * d x y')
        (fun _ _ ↦ zero_le) (Finset.mem_univ y)).trans (Finset.single_le_sum
          (f := fun x' ↦ ∑ y' : Y, p x' * ENNReal.ofReal (w x' y') * d x' y')
          (fun _ _ ↦ zero_le) (Finset.mem_univ x))
    exact hD (top_unique (ht ▸ h1.trans hle))
  rw [heq hz, ← ENNReal.ofReal_toReal hD] at hle
  exact ⟨hz, (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hle⟩

/-- Sublevel sets of `polyExtDistortion p d` are closed in `X → Y → ℝ`. -/
theorem isClosed_polyExtDistortion_le [Fintype X] [Fintype Y] (p : PMF X) (d : X → Y → ℝ≥0∞)
    (D : ℝ≥0∞) : IsClosed {w : X → Y → ℝ | polyExtDistortion p d w ≤ D} := by
  by_cases hD : D = ⊤; · subst hD; simp [isClosed_univ]
  rw [show {w : X → Y → ℝ | polyExtDistortion p d w ≤ D} =
      (⋂ x : X, ⋂ y : Y, {w : X → Y → ℝ | p x ≠ 0 → d x y = ⊤ → w x y ≤ 0}) ∩
        {w : X → Y → ℝ | ∑ x : X, ∑ y : Y, (if d x y = ⊤ then 0 else
          (p x).toReal * (d x y).toReal) * max 0 (w x y) ≤ D.toReal} by
      ext w; simp [polyExtDistortion_le_iff_real p d hD w]]
  refine IsClosed.inter (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ ?_)
    (isClosed_le (by fun_prop) continuous_const)
  by_cases h : p x ≠ 0 ∧ d x y = ⊤
  · rw [show {w : X → Y → ℝ | p x ≠ 0 → d x y = ⊤ → w x y ≤ 0} =
      {w : X → Y → ℝ | w x y ≤ 0} by ext w; simp [h.1, h.2]]
    exact isClosed_le (by fun_prop) continuous_const
  · rw [show {w : X → Y → ℝ | p x ≠ 0 → d x y = ⊤ → w x y ≤ 0} = Set.univ by
      ext w; simpa using fun hpx hdy ↦ False.elim (h ⟨hpx, hdy⟩)]; exact isClosed_univ

/-- Lower semicontinuity of `polyExtDistortion p d` on `X → Y → ℝ`. -/
theorem lowerSemicontinuous_polyExtDistortion [Fintype X] [Fintype Y] (p : PMF X)
    (d : X → Y → ℝ≥0∞) : LowerSemicontinuous (polyExtDistortion p d) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]; intro D
  rw [show polyExtDistortion p d ⁻¹' Ioi D = ({w | polyExtDistortion p d w ≤ D})ᶜ by
    ext w; simp [not_le]]
  exact (isClosed_polyExtDistortion_le p d D).isOpen_compl

/-- Compact polytope attainment for `extRateDistortion`. -/
theorem extRateDistortion_attained [Fintype X] [Fintype Y] {p : PMF X} {d : X → Y → ℝ≥0∞}
    {D : ℝ≥0∞} (hfeas : (extRdFeasibleChannels p d D).Nonempty) :
    ∃ W ∈ extRdFeasibleChannels p d D,
      ENNReal.ofReal (channelMutualInfoNat p W) = extRateDistortion p d D := by
  have hKD := (isCompact_channelPolytope X Y).of_isClosed_subset
    ((isCompact_channelPolytope X Y).isClosed.inter (isClosed_polyExtDistortion_le p d D))
    Set.inter_subset_left
  obtain ⟨W₁, hW₁⟩ := hfeas
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := hKD.exists_isMinOn ⟨_, channel_mem_channelPolytope W₁, by
    rw [mem_extRdFeasibleChannels_iff] at hW₁; rwa [Set.mem_ofPred_eq, polyExtDistortion_channel]⟩
    (continuous_polyMutualInfoNat p).continuousOn
  obtain ⟨W₀, hW₀⟩ := channel_of_polytope hw₀_mem.1
  have hw₀_eq : (fun x y ↦ (W₀ x y).toReal) = w₀ := funext fun x ↦ funext (hW₀ x)
  have hW₀_feas : W₀ ∈ extRdFeasibleChannels p d D := by
    rw [mem_extRdFeasibleChannels_iff, ← polyExtDistortion_channel, hw₀_eq]; exact hw₀_mem.2
  refine ⟨W₀, hW₀_feas, le_antisymm ?_ (extRateDistortion_le_of_mem hW₀_feas)⟩
  refine le_extRateDistortion fun W hW ↦ ENNReal.ofReal_le_ofReal ?_
  rw [← polyMutualInfoNat_channel p W₀, ← polyMutualInfoNat_channel p W, hw₀_eq]
  exact hw₀_min ⟨channel_mem_channelPolytope W, by
    rw [mem_extRdFeasibleChannels_iff] at hW; rwa [Set.mem_ofPred_eq, polyExtDistortion_channel]⟩

/-- Compact polytope attainment for `rlldf`. -/
theorem rlldf_attained [Fintype X] [Fintype U] {p : PMF X} {pXU : DiscreteChannel U X}
    {D : ℝ≥0∞} (hfeas : (extRdFeasibleChannels p (logLikelihoodDistortion pXU) D).Nonempty) :
    ∃ W ∈ extRdFeasibleChannels p (logLikelihoodDistortion pXU) D,
      ENNReal.ofReal (channelMutualInfoNat p W) = rlldf p pXU D := by
  simpa only [rlldf_def] using extRateDistortion_attained hfeas

/-- Feasibility under log-likelihood distortion holds iff `dMin p pXU ≤ D`. -/
theorem extRdFeasibleChannels_logLikelihood_nonempty_iff [Fintype X] [Fintype U] [Nonempty U]
    (p : PMF X) (pXU : DiscreteChannel U X) (D : ℝ≥0∞) :
    (extRdFeasibleChannels p (logLikelihoodDistortion pXU) D).Nonempty ↔ dMin p pXU ≤ D := by
  refine ⟨fun ⟨W, hW⟩ ↦ (dMin_le_expectedExtDistortion p pXU W).trans
    (mem_extRdFeasibleChannels_iff.1 hW), fun hD ↦ ?_⟩
  classical
  let u₀ : X → U := fun x ↦ (mlTieFinset_nonempty pXU x).choose
  refine ⟨fun x ↦ PMF.pure (u₀ x), ?_⟩
  rw [mem_extRdFeasibleChannels_iff, expectedExtDistortion_def]
  have hrow : ∀ x : X, (∑ u : U, p x * (PMF.pure (u₀ x)) u * logLikelihoodDistortion pXU x u) =
      p x * ⨅ u' : U, logLikelihoodDistortion pXU x u' := fun x ↦ by
    have hu₀ : u₀ x ∈ mlTieSet pXU x := by
      rw [mem_mlTieSet_iff, ← mem_mlTieFinset_iff]; exact (mlTieFinset_nonempty pXU x).choose_spec
    rw [Finset.sum_eq_single (u₀ x)]
    · simp [(mem_mlTieSet_iff_logLikelihood_eq_iInf.1 hu₀).symm]
    · intro u _ hu; simp [PMF.pure_apply, hu]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  simp_rw [hrow, ← dMin_def]; exact hD

/-- `rlldf p pXU D` is finite if and only if `dMin p pXU ≤ D`. -/
theorem rlldf_ne_top_iff [Fintype X] [Fintype U] [Nonempty U]
    (p : PMF X) (pXU : DiscreteChannel U X) (D : ℝ≥0∞) : rlldf p pXU D ≠ ⊤ ↔ dMin p pXU ≤ D := by
  rw [rlldf_def, ← extRdFeasibleChannels_logLikelihood_nonempty_iff p pXU D]
  exact ⟨fun hne ↦ by_contra fun hemp ↦ hne (extRateDistortion_eq_top_of_empty
    (Set.not_nonempty_iff_eq_empty.1 hemp)), extRateDistortion_ne_top_of_nonempty⟩

private lemma channelJointPMF_eq_prod_of_channelMutualInfoNat_zero [Fintype X] [Fintype U]
    {p : PMF X} {W : DiscreteChannel X U} (hmi : channelMutualInfoNat p W = 0) (x : X) (u : U) :
    p x * W x u = p x * channelOutputPMF p W u := by
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace U := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass U := ⟨fun _ ↦ trivial⟩
  have hmi0 : mutualInfo (channelJointPMF p W).toMeasure = 0 := ((ENNReal.toReal_eq_zero_iff _).1
    (by rwa [toReal_mutualInfo_channelJointPMF_eq_channelMutualInfoNat])).resolve_right
    (mutualInfo_ne_top_of_fintype _)
  have hev := congrArg (fun μ : Measure (X × U) ↦ μ {(x, u)}) (mutualInfo_eq_zero_iff.1 hmi0)
  rwa [Measure.fst, PMF.toMeasure_map _ _ measurable_fst, map_fst_channelJointPMF,
    Measure.snd, PMF.toMeasure_map _ _ measurable_snd, map_snd_channelJointPMF,
    (channelJointPMF p W).toMeasure_apply_singleton _ (measurableSet_singleton _),
    channelJointPMF_apply, ← Set.singleton_prod_singleton, Measure.prod_prod,
    p.toMeasure_apply_singleton _ (measurableSet_singleton _),
    (channelOutputPMF p W).toMeasure_apply_singleton _ (measurableSet_singleton _)] at hev

/-- Exact zero-rate threshold characterization: `rlldf p pXU D = 0 ↔ dMax p pXU ≤ D`. -/
theorem rlldf_eq_zero_iff [Fintype X] [Fintype U] [Nonempty U]
    (p : PMF X) (pXU : DiscreteChannel U X) (D : ℝ≥0∞) : rlldf p pXU D = 0 ↔ dMax p pXU ≤ D := by
  constructor
  · intro h0
    obtain ⟨W, hW_feas, hW_eq⟩ := rlldf_attained
      ((extRdFeasibleChannels_logLikelihood_nonempty_iff p pXU D).2
        ((rlldf_ne_top_iff p pXU D).1 (by simp [h0])))
    rw [h0, ENNReal.ofReal_eq_zero] at hW_eq
    have hmi0 := le_antisymm hW_eq (channelMutualInfoNat_nonneg p W)
    refine le_trans ?_ (mem_extRdFeasibleChannels_iff.1 hW_feas); rw [expectedExtDistortion_def]
    calc dMax p pXU = (∑ u : U, channelOutputPMF p W u) * dMax p pXU := by
          rw [(tsum_fintype _).symm.trans (channelOutputPMF p W).tsum_coe, one_mul]
      _ = ∑ u : U, channelOutputPMF p W u * dMax p pXU := Finset.sum_mul _ _ _
      _ ≤ ∑ u : U, channelOutputPMF p W u * (∑ x : X, p x * logLikelihoodDistortion pXU x u) :=
          Finset.sum_le_sum fun u _ ↦
            mul_le_mul_of_nonneg_left (dMax_def p pXU ▸ iInf_le _ u) zero_le
      _ = ∑ x : X, ∑ u : U, p x * channelOutputPMF p W u * logLikelihoodDistortion pXU x u := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
      _ = ∑ x : X, ∑ u : U, p x * W x u * logLikelihoodDistortion pXU x u :=
          Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun u _ ↦ by
            rw [channelJointPMF_eq_prod_of_channelMutualInfoNat_zero hmi0 x u]
  · intro hD
    obtain ⟨u₀, _, hu₀⟩ := Finset.exists_min_image (Finset.univ : Finset U)
      (fun u ↦ ∑ x : X, p x * logLikelihoodDistortion pXU x u) Finset.univ_nonempty
    let W₀ : DiscreteChannel X U := fun _ ↦ PMF.pure u₀
    have hdmax : dMax p pXU = ∑ x : X, p x * logLikelihoodDistortion pXU x u₀ := le_antisymm
      (dMax_def p pXU ▸ iInf_le _ u₀) (dMax_def p pXU ▸ le_iInf fun u ↦ hu₀ u (Finset.mem_univ u))
    have hfeas : W₀ ∈ extRdFeasibleChannels p (logLikelihoodDistortion pXU) D := by
      rw [mem_extRdFeasibleChannels_iff, expectedExtDistortion_pure_channel, ← hdmax]; exact hD
    have hmi0 : channelMutualInfoNat p W₀ = 0 := by
      have hout : channelOutputPMF p W₀ = PMF.pure u₀ := by
        ext u; simp [channelOutputPMF_def, W₀, PMF.bind_const]
      rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, hout]
      simp [W₀, pmfShannonEntropyReal_pure]
    exact le_antisymm (rlldf_def p pXU D ▸ (extRateDistortion_le_of_mem hfeas).trans_eq
      (by simp [hmi0])) zero_le

end CompactnessAndAttainment

/-! ### Theorem 1 (`thm:prop1`): extreme and special operating points -/

section TheoremOne

variable {X U Y : Type*}

private lemma eq_of_le_of_sum_eq_of_ne_top {ι : Type*} [Fintype ι] {f g : ι → ℝ≥0∞}
    (hle : ∀ i, f i ≤ g i) (hsum : ∑ i, f i = ∑ i, g i) (htop : ∀ i, g i ≠ ⊤) (i : ι) :
    f i = g i := by
  by_contra hneq; have hlt := lt_of_le_of_ne (hle i) hneq
  have hsum_lt := Finset.sum_lt_sum (fun j _ ↦ ENNReal.toReal_mono (htop j) (hle j))
    ⟨i, Finset.mem_univ i, (ENNReal.toReal_lt_toReal (ne_top_of_lt hlt) (htop i)).2 hlt⟩
  rw [← ENNReal.toReal_sum fun j _ ↦ ne_top_of_le_ne_top (htop j) (hle j),
    ← ENNReal.toReal_sum fun j _ ↦ htop j, hsum] at hsum_lt; exact lt_irrefl _ hsum_lt

private lemma discreteKLDiv_pmf_nonneg [Fintype U] {w Q : PMF U} (hsub : w.support ⊆ Q.support) :
    0 ≤ discreteKLDiv (fun u ↦ (w u).toReal) (fun u ↦ (Q u).toReal) :=
  discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    w.sum_toReal_eq_one Q.sum_toReal_eq_one fun u hqu ↦ by
      have hq0 := ((ENNReal.toReal_eq_zero_iff (Q u)).1 hqu).resolve_right (Q.apply_ne_top u)
      by_contra hwu; exact hsub ((w.mem_support_iff u).2 fun h ↦ hwu (by simp [h])) hq0

private lemma discreteKLDiv_pmf_eq_zero_iff [Fintype U] {w Q : PMF U}
    (hsub : w.support ⊆ Q.support) :
    discreteKLDiv (fun u ↦ (w u).toReal) (fun u ↦ (Q u).toReal) = 0 ↔ w = Q := by
  let _ : MeasurableSpace U := ⊤; have _ : MeasurableSingletonClass U := ⟨fun _ ↦ trivial⟩
  have hce := pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv w Q
  rw [pmfCrossEntropy_fintype hsub, pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal] at hce
  have hreal : (∑ u : U, -(w u).toReal * Real.log (Q u).toReal) =
      pmfShannonEntropyReal w + discreteKLDiv (fun u ↦ (w u).toReal) (fun u ↦ (Q u).toReal) := by
    rw [pmfShannonEntropyReal_def, discreteKLDiv_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; by_cases hwu : w u = 0; · simp [hwu]
    · have hqu := hsub ((w.mem_support_iff u).2 hwu)
      rw [Real.negMulLog_def, Real.log_div (ENNReal.toReal_pos hwu (w.apply_ne_top u)).ne'
        (ENNReal.toReal_pos hqu (Q.apply_ne_top u)).ne']; ring
  rw [hreal, ENNReal.ofReal_add (pmfShannonEntropyReal_nonneg w) (discreteKLDiv_pmf_nonneg hsub)]
    at hce
  rw [← PMF.toMeasure_inj, ← klDiv_eq_zero_iff,
    ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 hce).symm, ENNReal.ofReal_eq_zero]
  exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (discreteKLDiv_pmf_nonneg hsub)⟩

private lemma channelMutualInfoNat_le_sum_discreteKLDiv [Fintype X] [Fintype U]
    (p : PMF X) (W : DiscreteChannel X U) (Q : PMF U)
    (hsupp : ∀ x ∈ p.support, (W x).support ⊆ Q.support) :
    channelMutualInfoNat p W ≤
      ∑ x : X, (p x).toReal * discreteKLDiv (fun u ↦ (W x u).toReal) (fun u ↦ (Q u).toReal) := by
  have hout_supp : (channelOutputPMF p W).support ⊆ Q.support := fun u hu ↦ by
    rw [PMF.mem_support_iff, channelOutputPMF_apply_fintype] at hu
    by_contra huq; apply hu; refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hpx : p x = 0; · simp [hpx]
    by_cases hwu : W x u = 0; · simp [hwu]
    exact False.elim (huq (hsupp x ((p.mem_support_iff x).2 hpx)
      ((W x).mem_support_iff u |>.2 hwu)))
  have hdiff : (∑ x : X, (p x).toReal * discreteKLDiv (fun u ↦ (W x u).toReal)
        (fun u ↦ (Q u).toReal)) - channelMutualInfoNat p W =
      discreteKLDiv (fun u ↦ (channelOutputPMF p W u).toReal) (fun u ↦ (Q u).toReal) := by
    rw [channelMutualInfoNat_eq_sum_discreteKLDiv, ← Finset.sum_sub_distrib]
    simp_rw [discreteKLDiv_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hterm : ∀ x : X,
        (p x).toReal * ((W x u).toReal * Real.log ((W x u).toReal / (Q u).toReal)) -
        (p x).toReal * ((W x u).toReal *
          Real.log ((W x u).toReal / (channelOutputPMF p W u).toReal)) =
        ((p x).toReal * (W x u).toReal) *
          Real.log ((channelOutputPMF p W u).toReal / (Q u).toReal) := fun x ↦ by
      by_cases hpx : p x = 0; · simp [hpx]
      by_cases hwu : W x u = 0; · simp [hwu]
      have hqu := hsupp x ((p.mem_support_iff x).2 hpx) ((W x).mem_support_iff u |>.2 hwu)
      have hou : channelOutputPMF p W u ≠ 0 := fun h0 ↦ mul_ne_zero hpx hwu (le_antisymm
        ((Finset.single_le_sum (f := fun x' ↦ p x' * W x' u) (fun _ _ ↦ zero_le)
          (Finset.mem_univ x)).trans_eq (by rwa [← channelOutputPMF_apply_fintype])) zero_le)
      have hwp := (ENNReal.toReal_pos hwu ((W x).apply_ne_top u)).ne'
      have hqp := (ENNReal.toReal_pos hqu (Q.apply_ne_top u)).ne'
      have hop := (ENNReal.toReal_pos hou ((channelOutputPMF p W).apply_ne_top u)).ne'
      rw [Real.log_div hwp hqp, Real.log_div hwp hop, Real.log_div hop hqp]; ring
    simp_rw [hterm, ← Finset.sum_mul, ← toReal_channelOutputPMF_apply p W u]
  linarith [discreteKLDiv_pmf_nonneg hout_supp]

private lemma sum_subset_ne_top (Q : PMF U) (T : Finset U) : ∑ u ∈ T, Q u ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top ((sum_le_tsum _).trans_eq Q.tsum_coe)

private def restrictedPMF [Fintype U] (Q : PMF U) (T : Finset U) (hqT : ∑ u ∈ T, Q u ≠ 0) :
    PMF U := by
  classical
  exact PMF.ofFintype (fun u ↦ if u ∈ T then Q u / ∑ u' ∈ T, Q u' else 0) (by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ENNReal.mul_inv_cancel hqT (sum_subset_ne_top Q T)])

private lemma restrictedPMF_apply_mem [Fintype U] {Q : PMF U} {T : Finset U}
    (hqT : ∑ u ∈ T, Q u ≠ 0) {u : U} (hu : u ∈ T) :
    restrictedPMF Q T hqT u = Q u / ∑ u' ∈ T, Q u' := by classical simp [restrictedPMF, hu]

private lemma restrictedPMF_apply_not_mem [Fintype U] {Q : PMF U} {T : Finset U}
    (hqT : ∑ u ∈ T, Q u ≠ 0) {u : U} (hu : u ∉ T) :
    restrictedPMF Q T hqT u = 0 := by classical simp [restrictedPMF, hu]

private lemma discreteKLDiv_restricted_eq [Fintype U] {w Q : PMF U} {T : Finset U}
    (hw : w.support ⊆ (T : Set U)) (hqT : ∑ u ∈ T, Q u ≠ 0) (hsub : w.support ⊆ Q.support) :
    discreteKLDiv (fun u ↦ (w u).toReal) (fun u ↦ (Q u).toReal) =
      discreteKLDiv (fun u ↦ (w u).toReal) (fun u ↦ (restrictedPMF Q T hqT u).toReal) +
        (-Real.log (∑ u ∈ T, Q u).toReal) := by
  have hpos : 0 < (∑ u ∈ T, Q u).toReal := ENNReal.toReal_pos hqT (sum_subset_ne_top Q T)
  rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum,
    show -Real.log (∑ u ∈ T, Q u).toReal = ∑ u : U, (w u).toReal * (-Real.log (∑ u ∈ T, Q u).toReal)
      by rw [← Finset.sum_mul, w.sum_toReal_eq_one, one_mul], ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_; by_cases hwu : w u = 0; · simp [hwu]
  · have hqu := hsub ((w.mem_support_iff u).2 hwu)
    have hwp := (ENNReal.toReal_pos hwu (w.apply_ne_top u)).ne'
    have hqp := (ENNReal.toReal_pos hqu (Q.apply_ne_top u)).ne'
    rw [restrictedPMF_apply_mem hqT (hw ((w.mem_support_iff u).2 hwu)), ENNReal.toReal_div,
      Real.log_div hwp hqp, Real.log_div hwp (div_pos (ENNReal.toReal_pos hqu (Q.apply_ne_top u))
        hpos).ne', Real.log_div hqp hpos.ne']; ring

private lemma sum_mlTieFinset_le_one [Fintype U] (pXU : DiscreteChannel U X) (Q : PMF U) (x : X) :
    ∑ u ∈ mlTieFinset pXU x, Q u ≤ 1 := (sum_le_tsum _).trans_eq Q.tsum_coe

private lemma mlTieObj_nonneg_and_ofReal [Fintype X] [Fintype U]
    (p : PMF X) (pXU : DiscreteChannel U X) (Q : PMF U)
    (hQ : ∀ x ∈ p.support, ∑ u ∈ mlTieFinset pXU x, Q u ≠ 0) :
    (∀ x : X, 0 ≤ (p x).toReal * (-Real.log (∑ u ∈ mlTieFinset pXU x, Q u).toReal)) ∧
      ENNReal.ofReal (∑ x : X,
          (p x).toReal * (-Real.log (∑ u ∈ mlTieFinset pXU x, Q u).toReal)) =
        ∑ x : X, p x * (-ENNReal.log (∑ u ∈ mlTieFinset pXU x, Q u)).toENNReal := by
  have hnn : ∀ x : X, 0 ≤ (p x).toReal * (-Real.log (∑ u ∈ mlTieFinset pXU x, Q u).toReal) :=
    fun x ↦ by
      by_cases hx : x ∈ p.support
      · have hle := sum_mlTieFinset_le_one pXU Q x
        have hpos := ENNReal.toReal_pos (hQ x hx) (ne_top_of_le_ne_top ENNReal.one_ne_top hle)
        exact mul_nonneg ENNReal.toReal_nonneg
          (neg_nonneg.2 (Real.log_nonpos hpos.le (ENNReal.toReal_mono ENNReal.one_ne_top hle)))
      · simp [show p x = 0 by simpa [PMF.mem_support_iff] using hx]
  refine ⟨hnn, (ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hnn x).trans (Finset.sum_congr rfl ?_)⟩
  intro x _; by_cases hx : x ∈ p.support
  · have hne := ne_top_of_le_ne_top ENNReal.one_ne_top (sum_mlTieFinset_le_one pXU Q x)
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top x),
      ENNReal.log_pos_real (hQ x hx) hne, ← EReal.coe_neg, EReal.real_coe_toENNReal]
  · simp [show p x = 0 by simpa [PMF.mem_support_iff] using hx]

private lemma support_subset_mlTieSet_of_feasible_dMin [Fintype X] [Fintype U]
    {p : PMF X} {pXU : DiscreteChannel U X} (hd : dMin p pXU ≠ ⊤) {W : DiscreteChannel X U}
    (hW : W ∈ extRdFeasibleChannels p (logLikelihoodDistortion pXU) (dMin p pXU)) :
    ∀ x ∈ p.support, (W x).support ⊆ mlTieSet pXU x := by
  have heq : expectedExtDistortion p W (logLikelihoodDistortion pXU) = dMin p pXU :=
    le_antisymm (mem_extRdFeasibleChannels_iff.1 hW) (dMin_le_expectedExtDistortion p pXU W)
  have hrow_le : ∀ x : X, p x * (⨅ u : U, logLikelihoodDistortion pXU x u) ≤
      ∑ u : U, p x * W x u * logLikelihoodDistortion pXU x u := fun x ↦ by
    calc p x * ⨅ u : U, logLikelihoodDistortion pXU x u
        = ∑ u : U, p x * W x u * ⨅ u' : U, logLikelihoodDistortion pXU x u' := by
          rw [← Finset.sum_mul, ← Finset.mul_sum,
            (tsum_fintype _).symm.trans (W x).tsum_coe, mul_one]
      _ ≤ ∑ u : U, p x * W x u * logLikelihoodDistortion pXU x u := Finset.sum_le_sum fun u _ ↦
          mul_le_mul_of_nonneg_left (iInf_le (logLikelihoodDistortion pXU x) u) zero_le
  have hrow_top : ∀ x : X, (∑ u : U, p x * W x u * logLikelihoodDistortion pXU x u) ≠ ⊤ :=
    fun x htop ↦ hd (heq ▸ expectedExtDistortion_def p W (logLikelihoodDistortion pXU) ▸
      ENNReal.sum_eq_top.2 ⟨x, Finset.mem_univ x, htop⟩)
  intro x hx u hu
  have hpx := (p.mem_support_iff x).1 hx; have hwu := ((W x).mem_support_iff u).1 hu
  have hrow_eq := eq_of_le_of_sum_eq_of_ne_top hrow_le
    (by rw [← dMin_def, ← expectedExtDistortion_def, heq]) hrow_top x
  have hterm_eq : (∑ u' : U, W x u' * ⨅ u'' : U, logLikelihoodDistortion pXU x u'') =
      ∑ u' : U, W x u' * logLikelihoodDistortion pXU x u' :=
    (ENNReal.mul_right_inj hpx (p.apply_ne_top x)).1 (by
      rw [← Finset.sum_mul, (tsum_fintype _).symm.trans (W x).tsum_coe, one_mul, Finset.mul_sum]
      simpa only [mul_assoc] using hrow_eq)
  have hsingle := eq_of_le_of_sum_eq_of_ne_top
    (fun u' ↦ mul_le_mul_of_nonneg_left (iInf_le (logLikelihoodDistortion pXU x) u') zero_le)
    hterm_eq (fun u' htop ↦ hrow_top x (ENNReal.sum_eq_top.2
      ⟨u', Finset.mem_univ u', by rw [mul_assoc, htop, ENNReal.mul_top hpx]⟩)) u
  rw [mem_mlTieSet_iff_logLikelihood_eq_iInf]
  exact ((ENNReal.mul_right_inj hwu ((W x).apply_ne_top u)).1 hsingle).symm

private lemma rlldf_dMin_le_obj [Fintype X] [Fintype U] [Nonempty U]
    (p : PMF X) (pXU : DiscreteChannel U X) (Q : PMF U) :
    rlldf p pXU (dMin p pXU) ≤
      ∑ x : X, p x * (-ENNReal.log (∑ u ∈ mlTieFinset pXU x, Q u)).toENNReal := by
  by_cases hzero : ∃ x ∈ p.support, ∑ u ∈ mlTieFinset pXU x, Q u = 0
  · obtain ⟨x₀, hx₀p, hx₀q⟩ := hzero
    rw [ENNReal.sum_eq_top.2 ⟨x₀, Finset.mem_univ x₀, by
      rw [hx₀q, ENNReal.log_zero, EReal.neg_bot, EReal.toENNReal_top,
        ENNReal.mul_top ((p.mem_support_iff x₀).1 hx₀p)]⟩]; exact le_top
  · push Not at hzero; classical
    let WQ : DiscreteChannel X U := fun x ↦
      if hx : x ∈ p.support then restrictedPMF Q (mlTieFinset pXU x) (hzero x hx)
      else PMF.pure (mlTieFinset_nonempty pXU x).choose
    have hWQ_pos : ∀ (x : X) (hx : x ∈ p.support),
        WQ x = restrictedPMF Q (mlTieFinset pXU x) (hzero x hx) := fun x hx ↦ dite_eq_left hx
    have hWQ_neg : ∀ x ∉ p.support, WQ x = PMF.pure (mlTieFinset_nonempty pXU x).choose :=
      fun x hx ↦ by dsimp only [WQ]; exact dite_eq_right hx
    have hWQ_supp : ∀ x : X, (WQ x).support ⊆ mlTieSet pXU x := fun x u hu ↦ by
      rw [PMF.mem_support_iff] at hu; rw [mem_mlTieSet_iff, ← mem_mlTieFinset_iff]
      by_cases hx : x ∈ p.support
      · by_contra hnot
        exact hu (by rw [hWQ_pos x hx, restrictedPMF_apply_not_mem (hzero x hx) hnot])
      · by_cases hueq : u = (mlTieFinset_nonempty pXU x).choose
        · rw [hueq]; exact (mlTieFinset_nonempty pXU x).choose_spec
        · exact False.elim (hu (by rw [hWQ_neg x hx, PMF.pure_apply]; exact ite_eq_right hueq))
    have hWQ_feas : WQ ∈ extRdFeasibleChannels p (logLikelihoodDistortion pXU) (dMin p pXU) := by
      rw [mem_extRdFeasibleChannels_iff, expectedExtDistortion_def, dMin_def]
      refine Finset.sum_le_sum fun x _ ↦ le_of_eq ?_
      calc ∑ u : U, p x * WQ x u * logLikelihoodDistortion pXU x u
          = ∑ u : U, p x * WQ x u * ⨅ u' : U, logLikelihoodDistortion pXU x u' :=
            Finset.sum_congr rfl fun u _ ↦ by
              by_cases hwu : WQ x u = 0; · simp [hwu]
              · rw [mem_mlTieSet_iff_logLikelihood_eq_iInf.1
                  (hWQ_supp x ((WQ x).mem_support_iff u |>.2 hwu))]
        _ = p x * (∑ u : U, WQ x u) * ⨅ u' : U, logLikelihoodDistortion pXU x u' := by
            rw [Finset.mul_sum, Finset.sum_mul]
        _ = p x * ⨅ u : U, logLikelihoodDistortion pXU x u := by
            rw [(tsum_fintype _).symm.trans (WQ x).tsum_coe, mul_one]
    have hWQ_Q : ∀ x ∈ p.support, (WQ x).support ⊆ Q.support := fun x hx u hu ↦ by
      by_contra huq; rw [PMF.mem_support_iff] at hu; apply hu; rw [hWQ_pos x hx]
      by_cases huT : u ∈ mlTieFinset pXU x
      · rw [restrictedPMF_apply_mem (hzero x hx) huT, (Q.apply_eq_zero_iff u).2 huq,
          ENNReal.zero_div]
      · rw [restrictedPMF_apply_not_mem (hzero x hx) huT]
    have hmi_le : channelMutualInfoNat p WQ ≤
        ∑ x : X, (p x).toReal * (-Real.log (∑ u ∈ mlTieFinset pXU x, Q u).toReal) := by
      refine (channelMutualInfoNat_le_sum_discreteKLDiv p WQ Q hWQ_Q).trans_eq
        (Finset.sum_congr rfl fun x _ ↦ ?_)
      by_cases hx : x ∈ p.support
      · have hsupp : (WQ x).support ⊆ (mlTieFinset pXU x : Set U) := fun u hu ↦ by
          have hum := hWQ_supp x hu; rwa [Finset.mem_coe, mem_mlTieFinset_iff, ← mem_mlTieSet_iff]
        rw [discreteKLDiv_restricted_eq hsupp (hzero x hx) (hWQ_Q x hx), ← hWQ_pos x hx,
          discreteKLDiv_self, zero_add]
      · simp [show p x = 0 by simpa [PMF.mem_support_iff] using hx]
    rw [rlldf_def]
    exact (extRateDistortion_le_of_mem hWQ_feas).trans ((ENNReal.ofReal_le_ofReal hmi_le).trans_eq
      (mlTieObj_nonneg_and_ofReal p pXU Q hzero).2)

/-- Attainment of `rlldf p pXU (dMin p pXU)` by an optimal output prior `Q_star` and randomized
maximum-likelihood tie-breaking decoder `W_star` when `dMin p pXU ≠ ⊤`. -/
theorem rlldf_dMin_attained [Fintype X] [Fintype U] [Nonempty U]
    (p : PMF X) (pXU : DiscreteChannel U X) (hd : dMin p pXU ≠ ⊤) :
    ∃ (Q_star : PMF U) (W_star : DiscreteChannel X U),
      W_star ∈ extRdFeasibleChannels p (logLikelihoodDistortion pXU) (dMin p pXU) ∧
      channelOutputPMF p W_star = Q_star ∧
      (∀ x : X, (W_star x).support ⊆ mlTieSet pXU x) ∧
      (∀ x ∈ p.support, ∑ u ∈ mlTieFinset pXU x, Q_star u ≠ 0 ∧
        ∀ u : U,
          (u ∈ mlTieFinset pXU x →
            W_star x u = Q_star u / ∑ u' ∈ mlTieFinset pXU x, Q_star u') ∧
          (u ∉ mlTieFinset pXU x → W_star x u = 0)) ∧
      ENNReal.ofReal (channelMutualInfoNat p W_star) = rlldf p pXU (dMin p pXU) ∧
      (∑ x : X, p x * (-ENNReal.log (∑ u ∈ mlTieFinset pXU x, Q_star u)).toENNReal) =
        rlldf p pXU (dMin p pXU) := by
  classical
  obtain ⟨W₀, hW₀_feas, hW₀_eq⟩ :=
    rlldf_attained ((extRdFeasibleChannels_logLikelihood_nonempty_iff p pXU (dMin p pXU)).2 le_rfl)
  let W_star : DiscreteChannel X U := fun x ↦
    if x ∈ p.support then W₀ x else PMF.pure (mlTieFinset_nonempty pXU x).choose
  let Q_star : PMF U := channelOutputPMF p W_star
  have hW_pos : ∀ x ∈ p.support, W_star x = W₀ x := fun x hx ↦ ite_eq_left hx
  have hW_neg : ∀ x ∉ p.support, W_star x = PMF.pure (mlTieFinset_nonempty pXU x).choose :=
    fun x hx ↦ ite_eq_right hx
  have hpx0 : ∀ x ∉ p.support, p x = 0 := fun x hx ↦ by simpa [PMF.mem_support_iff] using hx
  have hW_out : channelOutputPMF p W_star = channelOutputPMF p W₀ := by
    ext u; simp only [channelOutputPMF_apply_fintype]; exact Finset.sum_congr rfl fun x _ ↦ by
      by_cases hx : x ∈ p.support <;> [rw [hW_pos x hx]; simp [hpx0 x hx]]
  have hW_mi : channelMutualInfoNat p W_star = channelMutualInfoNat p W₀ := by
    rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal,
      channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, hW_out]
    congr 1; exact Finset.sum_congr rfl fun x _ ↦ by
      by_cases hx : x ∈ p.support <;> [rw [hW_pos x hx]; simp [hpx0 x hx]]
  have hW_feas : W_star ∈ extRdFeasibleChannels p (logLikelihoodDistortion pXU) (dMin p pXU) := by
    rw [mem_extRdFeasibleChannels_iff, expectedExtDistortion_def]
    rw [mem_extRdFeasibleChannels_iff, expectedExtDistortion_def] at hW₀_feas
    refine le_trans (le_of_eq <| Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun u _ ↦ by
      by_cases hx : x ∈ p.support <;> [rw [hW_pos x hx]; simp [hpx0 x hx]]) hW₀_feas
  have hW_supp_all : ∀ x : X, (W_star x).support ⊆ mlTieSet pXU x := fun x u hu ↦ by
    by_cases hx : x ∈ p.support
    · rw [hW_pos x hx] at hu; exact support_subset_mlTieSet_of_feasible_dMin hd hW₀_feas x hx hu
    · rw [PMF.mem_support_iff, hW_neg x hx, PMF.pure_apply] at hu
      by_cases hueq : u = (mlTieFinset_nonempty pXU x).choose
      · rw [mem_mlTieSet_iff, ← mem_mlTieFinset_iff, hueq]
        exact (mlTieFinset_nonempty pXU x).choose_spec
      · exact False.elim (hu (ite_eq_right hueq))
  have hW_supp_T : ∀ x : X, (W_star x).support ⊆ (mlTieFinset pXU x : Set U) := fun x u hu ↦ by
    have hum := hW_supp_all x hu; rwa [Finset.mem_coe, mem_mlTieFinset_iff, ← mem_mlTieSet_iff]
  have hW_Q : ∀ x ∈ p.support, (W_star x).support ⊆ Q_star.support := fun x hx u hu ↦ by
    rw [PMF.mem_support_iff]; dsimp only [Q_star]; rw [channelOutputPMF_apply_fintype]; intro h0
    have hm := le_antisymm ((Finset.single_le_sum (f := fun x' ↦ p x' * W_star x' u)
      (fun _ _ ↦ zero_le) (Finset.mem_univ x)).trans_eq h0) zero_le
    rcases mul_eq_zero.1 hm with hpx | hwu
    · exact (p.mem_support_iff x).1 hx hpx
    · exact ((W_star x).mem_support_iff u).1 hu hwu
  have hqT_ne : ∀ x ∈ p.support, ∑ u ∈ mlTieFinset pXU x, Q_star u ≠ 0 := fun x hx h0 ↦ by
    have hsum1 : ∑ u ∈ mlTieFinset pXU x, W_star x u = 1 := by
      rw [← (tsum_fintype _).symm.trans (W_star x).tsum_coe]
      refine Finset.sum_subset (Finset.subset_univ _) fun u _ huT ↦ ?_
      by_contra hwu; exact huT (hW_supp_T x ((W_star x).mem_support_iff u |>.2 hwu))
    have hle : p x ≤ ∑ u ∈ mlTieFinset pXU x, Q_star u := by
      calc p x = ∑ u ∈ mlTieFinset pXU x, p x * W_star x u := by
            rw [← Finset.mul_sum, hsum1, mul_one]
        _ ≤ ∑ u ∈ mlTieFinset pXU x, Q_star u := Finset.sum_le_sum fun u _ ↦ by
            dsimp only [Q_star]; rw [channelOutputPMF_apply_fintype]
            exact Finset.single_le_sum (f := fun x' ↦ p x' * W_star x' u) (fun _ _ ↦ zero_le)
              (Finset.mem_univ x)
    exact (p.mem_support_iff x).1 hx (le_antisymm (hle.trans_eq h0) zero_le)
  have hsub_QT : ∀ (x : X) (hx : x ∈ p.support),
      (W_star x).support ⊆ (restrictedPMF Q_star (mlTieFinset pXU x) (hqT_ne x hx)).support :=
    fun x hx u hu ↦ by
      rw [PMF.mem_support_iff, restrictedPMF_apply_mem (hqT_ne x hx) (hW_supp_T x hu),
        ne_eq, ENNReal.div_eq_zero_iff]
      rintro (h | h)
      · exact (Q_star.mem_support_iff u).1 (hW_Q x hx hu) h
      · exact ne_top_of_le_ne_top ENNReal.one_ne_top (sum_mlTieFinset_le_one pXU Q_star x) h
  have hmi_split : channelMutualInfoNat p W_star =
      (∑ x : X, if hx : x ∈ p.support then (p x).toReal * discreteKLDiv
        (fun u ↦ (W_star x u).toReal)
        (fun u ↦ (restrictedPMF Q_star (mlTieFinset pXU x) (hqT_ne x hx) u).toReal) else 0) +
      ∑ x : X, (p x).toReal * (-Real.log (∑ u ∈ mlTieFinset pXU x, Q_star u).toReal) := by
    rw [channelMutualInfoNat_eq_sum_discreteKLDiv, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; by_cases hx : x ∈ p.support
    · rw [dite_eq_left hx, discreteKLDiv_restricted_eq (hW_supp_T x) (hqT_ne x hx) (hW_Q x hx),
        mul_add]
    · rw [dite_eq_right hx]; simp [hpx0 x hx]
  have ⟨hnn_log, hobj_enn⟩ := mlTieObj_nonneg_and_ofReal p pXU Q_star hqT_ne
  have hkl_nonneg : ∀ x : X, 0 ≤ if hx : x ∈ p.support then (p x).toReal * discreteKLDiv
      (fun u ↦ (W_star x u).toReal)
      (fun u ↦ (restrictedPMF Q_star (mlTieFinset pXU x) (hqT_ne x hx) u).toReal) else 0 :=
    fun x ↦ by
      by_cases hx : x ∈ p.support
      · rw [dite_eq_left hx]
        exact mul_nonneg ENNReal.toReal_nonneg (discreteKLDiv_pmf_nonneg (hsub_QT x hx))
      · rw [dite_eq_right hx]
  have hlog_le_mi : (∑ x : X, (p x).toReal *
      (-Real.log (∑ u ∈ mlTieFinset pXU x, Q_star u).toReal)) ≤ channelMutualInfoNat p W_star := by
    rw [hmi_split]; linarith [Finset.sum_nonneg (s := Finset.univ) fun x _ ↦ hkl_nonneg x]
  have hQ_eq : ∑ x : X, p x * (-ENNReal.log (∑ u ∈ mlTieFinset pXU x, Q_star u)).toENNReal =
      rlldf p pXU (dMin p pXU) :=
    le_antisymm (hobj_enn ▸ (ENNReal.ofReal_le_ofReal hlog_le_mi).trans_eq (hW_mi ▸ hW₀_eq))
      (rlldf_dMin_le_obj p pXU Q_star)
  have hkl_zero := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hkl_nonneg x).1 (by
    have h1 := ((ENNReal.ofReal_eq_ofReal_iff (channelMutualInfoNat_nonneg p W_star)
      (Finset.sum_nonneg fun x _ ↦ hnn_log x)).1 (by rw [hW_mi, hW₀_eq, ← hQ_eq, hobj_enn]))
    linarith)
  refine ⟨Q_star, W_star, hW_feas, rfl, hW_supp_all, ?_, hW_mi ▸ hW₀_eq, hQ_eq⟩
  intro x hx; have h0 := hkl_zero x (Finset.mem_univ x); rw [dite_eq_left hx, mul_eq_zero] at h0
  have hpmf_eq := (discreteKLDiv_pmf_eq_zero_iff (hsub_QT x hx)).1 (h0.resolve_left
    (ENNReal.toReal_pos ((p.mem_support_iff x).1 hx) (p.apply_ne_top x)).ne')
  exact ⟨hqT_ne x hx, fun u ↦ ⟨fun hu ↦ hpmf_eq ▸ restrictedPMF_apply_mem (hqT_ne x hx) hu,
    fun hu ↦ hpmf_eq ▸ restrictedPMF_apply_not_mem (hqT_ne x hx) hu⟩⟩

/-- Variational representation of `rlldf p pXU (dMin p pXU)` as an infimum over output priors
`Q : PMF U` when `dMin p pXU ≠ ⊤`. -/
theorem rlldf_dMin_eq [Fintype X] [Fintype U] [Nonempty U]
    (p : PMF X) (pXU : DiscreteChannel U X) (hd : dMin p pXU ≠ ⊤) :
    rlldf p pXU (dMin p pXU) =
      ⨅ Q : PMF U, ∑ x : X, p x * (-ENNReal.log (∑ u ∈ mlTieFinset pXU x, Q u)).toENNReal := by
  refine le_antisymm (le_iInf fun Q ↦ rlldf_dMin_le_obj p pXU Q) ?_
  obtain ⟨Q_star, _, _, _, _, _, _, hQ⟩ := rlldf_dMin_attained p pXU hd; exact hQ ▸ iInf_le _ Q_star

/-- Counterexample showing `rlldf_dMin_eq` fails without `dMin p pXU ≠ ⊤`: for uniform `p` on
`Fin 3` and `pXU : DiscreteChannel Bool (Fin 3)` mapping `false ↦ δ_0` and `true ↦ δ_1`, symbol
`2` has zero likelihood under all `u`, so `dMin p pXU = ⊤` and `rlldf p pXU (dMin p pXU) = 0`,
whereas the tie-set variational infimum is at least `ENNReal.ofReal (Real.log 2 / 3) > 0`. -/
theorem errata_thm_prop1_dMin_top_counterexample :
    ∃ (p : PMF (Fin 3)) (pXU : DiscreteChannel Bool (Fin 3)),
      dMin p pXU = ⊤ ∧
      rlldf p pXU (dMin p pXU) = 0 ∧
      ENNReal.ofReal (Real.log 2 / 3) ≤
        (⨅ Q : PMF Bool,
          ∑ x : Fin 3, p x * (-ENNReal.log (∑ u ∈ mlTieFinset pXU x, Q u)).toENNReal) ∧
      rlldf p pXU (dMin p pXU) <
        ⨅ Q : PMF Bool,
          ∑ x : Fin 3, p x * (-ENNReal.log (∑ u ∈ mlTieFinset pXU x, Q u)).toENNReal := by
  let p : PMF (Fin 3) := PMF.ofFintype (fun _ ↦ ((1 / 3 : ℝ≥0) : ℝ≥0∞)) (by
    rw [Fin.sum_univ_three, ← ENNReal.coe_add, ← ENNReal.coe_add]
    exact congrArg _ (by norm_num))
  let pXU : DiscreteChannel Bool (Fin 3) := fun b ↦ if b then PMF.pure 1 else PMF.pure 0
  have hp_eq : ∀ x : Fin 3, p x = ENNReal.ofReal (1 / 3) := fun x ↦ by
    simp only [p, PMF.ofFintype_apply]
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    norm_num
  have hdMin : dMin p pXU = ⊤ := by
    rw [dMin_def, Fin.sum_univ_three]
    have h2 : ∀ u : Bool, logLikelihoodDistortion pXU 2 u = ⊤ := fun u ↦ by
      apply logLikelihoodDistortion_of_eq_zero; cases u <;> simp [pXU, PMF.pure_apply]
    have hp2 : p 2 ≠ 0 := by rw [hp_eq]; positivity
    simp [h2, ENNReal.mul_top hp2]
  have hrlldf : rlldf p pXU (dMin p pXU) = 0 :=
    (rlldf_eq_zero_iff p pXU (dMin p pXU)).2 (hdMin ▸ le_top)
  have hT0 : mlTieFinset pXU 0 = {false} := by
    ext u; rw [mem_mlTieFinset_iff, Finset.mem_singleton]; cases u
    · simp only [iff_true]; intro u'; cases u' <;> simp [pXU, PMF.pure_apply]
    · simp only [Bool.true_eq_false, iff_false]; intro h
      have h0 := h false; simp [pXU, PMF.pure_apply] at h0
  have hT1 : mlTieFinset pXU 1 = {true} := by
    ext u; rw [mem_mlTieFinset_iff, Finset.mem_singleton]; cases u
    · simp only [Bool.false_eq_true, iff_false]; intro h
      have h1 := h true; simp [pXU, PMF.pure_apply] at h1
    · simp only [iff_true]; intro u'; cases u' <;> simp [pXU, PMF.pure_apply]
  have hlog_bound : ∀ {q : ℝ≥0∞}, q ≠ ⊤ → q.toReal ≤ 1 / 2 →
      ENNReal.ofReal (Real.log 2) ≤ (-ENNReal.log q).toENNReal := fun {q} hq_top hq_le ↦ by
    by_cases hq0 : q = 0
    · subst hq0; simp
    · rw [ENNReal.log_pos_real hq0 hq_top, ← EReal.coe_neg, EReal.real_coe_toENNReal]
      refine ENNReal.ofReal_le_ofReal ?_
      have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
      have hle := Real.log_le_log hq_pos hq_le
      rw [one_div, Real.log_inv] at hle; linarith
  have hlower : ENNReal.ofReal (Real.log 2 / 3) ≤ ⨅ Q : PMF Bool,
      ∑ x : Fin 3, p x * (-ENNReal.log (∑ u ∈ mlTieFinset pXU x, Q u)).toENNReal := by
    refine le_iInf fun Q ↦ ?_
    have hQsum : (Q true).toReal + (Q false).toReal = 1 := by
      simpa [Fintype.sum_bool] using Q.sum_toReal_eq_one
    have hsplit : ENNReal.ofReal (Real.log 2 / 3) =
        ENNReal.ofReal (1 / 3) * ENNReal.ofReal (Real.log 2) := by
      rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    by_cases hqf : (Q false).toReal ≤ 1 / 2
    · refine le_trans ?_ (Finset.single_le_sum (f := fun x : Fin 3 ↦
        p x * (-ENNReal.log (∑ u ∈ mlTieFinset pXU x, Q u)).toENNReal)
        (fun _ _ ↦ zero_le) (Finset.mem_univ 0))
      rw [hsplit, hp_eq 0, hT0, Finset.sum_singleton]
      exact mul_le_mul_of_nonneg_left (hlog_bound (Q.apply_ne_top false) hqf) zero_le
    · refine le_trans ?_ (Finset.single_le_sum (f := fun x : Fin 3 ↦
        p x * (-ENNReal.log (∑ u ∈ mlTieFinset pXU x, Q u)).toENNReal)
        (fun _ _ ↦ zero_le) (Finset.mem_univ 1))
      rw [hsplit, hp_eq 1, hT1, Finset.sum_singleton]
      exact mul_le_mul_of_nonneg_left
        (hlog_bound (Q.apply_ne_top true) (by linarith)) zero_le
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.log 2 / 3) :=
    ENNReal.ofReal_pos.2 (div_pos (Real.log_pos (by norm_num)) (by norm_num))
  exact ⟨p, pXU, hdMin, hrlldf, hlower, hrlldf ▸ hpos.trans_le hlower⟩

/-- Zero-rate threshold property: `rlldf p pXU (dMax p pXU) = 0`. -/
theorem rlldf_dMax_eq_zero [Fintype X] [Fintype U] [Nonempty U]
    (p : PMF X) (pXU : DiscreteChannel U X) : rlldf p pXU (dMax p pXU) = 0 :=
  (rlldf_eq_zero_iff p pXU (dMax p pXU)).2 le_rfl

private lemma pmfShannonEntropy_le_dMax [Fintype X] (p : PMF X) (pXU : DiscreteChannel U X) :
    ENNReal.ofReal (pmfShannonEntropyReal p) ≤ dMax p pXU := by
  rw [dMax_eq_iInf_pmfCrossEntropy, ← pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]
  exact le_iInf fun u ↦ pmfShannonEntropy_le_pmfCrossEntropy p (pXU u)

private lemma channelMutualInfoNat_eq_sub_condEntropyReal [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfoNat p W =
      pmfShannonEntropyReal p - condEntropyReal (channelJointPMF p W).toMeasure := by
  let ρ := (channelJointPMF p W).toMeasure
  have hfst : ρ.fst = p.toMeasure := by
    rw [Measure.fst, PMF.toMeasure_map _ _ measurable_fst, map_fst_channelJointPMF]
  have h1 := toReal_mutualInfo_channelJointPMF_eq_channelMutualInfoNat p W
  have h2 := toReal_mutualInfo_eq ρ; have h3 := shannonEntropyReal_eq_snd_add_condEntropyReal ρ
  rw [hfst, shannonEntropyReal_toMeasure] at h2; linarith

private lemma channelJointPMF_backwardChannel_of_consistent [Fintype U]
    {p : PMF X} {pXU : DiscreteChannel U X} {pU : PMF U} (hcons : IsConsistentModel p pXU pU) :
    channelJointPMF p (backwardChannel pU pXU) = (channelJointPMF pU pXU).map Prod.swap := by
  classical
  ext ⟨x, u⟩; rw [isConsistentModel_def] at hcons
  rw [channelJointPMF_apply, ← hcons, channelOutputPMF_mul_backwardChannel pU pXU x u,
    PMF.map_apply, tsum_eq_single (u, x)]
  · simp [channelJointPMF_apply]
  · rintro ⟨u', x'⟩ hne
    exact ite_eq_right fun h ↦ hne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)).symm

private lemma channelMutualInfoNat_backwardChannel_of_consistent [Fintype X] [Fintype U]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    {p : PMF X} {pXU : DiscreteChannel U X} {pU : PMF U} (hcons : IsConsistentModel p pXU pU) :
    channelMutualInfoNat p (backwardChannel pU pXU) = channelMutualInfoNat pU pXU := by
  have h1 : ENNReal.ofReal (channelMutualInfoNat p (backwardChannel pU pXU)) =
      mutualInfo (channelJointPMF p (backwardChannel pU pXU)).toMeasure := by
    rw [← toReal_mutualInfo_channelJointPMF_eq_channelMutualInfoNat,
      ENNReal.ofReal_toReal (mutualInfo_ne_top_of_fintype _)]
  have h2 : ENNReal.ofReal (channelMutualInfoNat pU pXU) =
      mutualInfo (channelJointPMF pU pXU).toMeasure := by
    rw [← toReal_mutualInfo_channelJointPMF_eq_channelMutualInfoNat,
      ENNReal.ofReal_toReal (mutualInfo_ne_top_of_fintype _)]
  rw [channelJointPMF_backwardChannel_of_consistent hcons,
    ← PMF.toMeasure_map _ _ measurable_swap, mutualInfo_swap] at h1
  have hto := congrArg ENNReal.toReal (h1.trans h2.symm)
  rwa [ENNReal.toReal_ofReal (channelMutualInfoNat_nonneg _ _),
    ENNReal.toReal_ofReal (channelMutualInfoNat_nonneg _ _)] at hto

private lemma condEntropyReal_consistent_eq_sub [Fintype X] [Fintype U]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    {p : PMF X} {pXU : DiscreteChannel U X} {pU : PMF U} (hcons : IsConsistentModel p pXU pU) :
    condEntropyReal ((channelJointPMF pU pXU).map Prod.swap).toMeasure =
      pmfShannonEntropyReal p - channelMutualInfoNat pU pXU := by
  rw [← channelJointPMF_backwardChannel_of_consistent hcons]
  linarith [channelMutualInfoNat_eq_sub_condEntropyReal p (backwardChannel pU pXU),
    channelMutualInfoNat_backwardChannel_of_consistent hcons]

/-- Special operating point `D_star = H(X | U)` for a consistent latent model, attained by the
posterior channel `backwardChannel pU pXU` with output marginal `pU`. -/
theorem rlldf_specialOperatingPoint [Fintype X] [Fintype U]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    {p : PMF X} {pXU : DiscreteChannel U X} {pU : PMF U} (hcons : IsConsistentModel p pXU pU) :
    let D_star := condEntropyReal ((channelJointPMF pU pXU).map Prod.swap).toMeasure
    let W_star := backwardChannel pU pXU
    dMin p pXU ≤ ENNReal.ofReal D_star ∧ ENNReal.ofReal D_star ≤ dMax p pXU ∧
      rlldf p pXU (ENNReal.ofReal D_star) = ENNReal.ofReal (channelMutualInfoNat pU pXU) ∧
      W_star ∈ extRdFeasibleChannels p (logLikelihoodDistortion pXU) (ENNReal.ofReal D_star) ∧
      channelOutputPMF p W_star = pU ∧
      ENNReal.ofReal (channelMutualInfoNat p W_star) = rlldf p pXU (ENNReal.ofReal D_star) := by
  intro D_star W_star
  have hcons_eq : channelOutputPMF pU pXU = p := by rwa [isConsistentModel_def] at hcons
  have hout : channelOutputPMF p W_star = pU := by
    dsimp only [W_star]; rw [← hcons_eq, channelOutputPMF_backwardChannel]
  have hdist : expectedExtDistortion p W_star (logLikelihoodDistortion pXU) =
      ENNReal.ofReal D_star := by
    rw [expectedExtDistortion_logLikelihoodDistortion_eq_kl,
      channelJointPMF_backwardChannel_of_consistent hcons]
    have hsum0 : ∑ u : U, channelOutputPMF p W_star u *
        klDiv (backwardChannel p W_star u).toMeasure (pXU u).toMeasure = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ ?_; by_cases hu : pU u = 0; · simp [hout, hu]
      · have hback : backwardChannel p W_star u = pXU u := by
          ext x; rw [backwardChannel_apply_of_ne_zero (by rwa [hout]), hout, ← hcons_eq,
            channelOutputPMF_mul_backwardChannel pU pXU x u, mul_comm (pU u),
            ENNReal.mul_div_cancel_right hu (pU.apply_ne_top u)]
        rw [hback, klDiv_self, mul_zero]
    rw [hsum0, add_zero]
  have hW_feas : W_star ∈ extRdFeasibleChannels p (logLikelihoodDistortion pXU)
      (ENNReal.ofReal D_star) := by rw [mem_extRdFeasibleChannels_iff, hdist]
  have hmi_eq := channelMutualInfoNat_backwardChannel_of_consistent hcons
  have hD_le_H : D_star ≤ pmfShannonEntropyReal p := by
    dsimp only [D_star]; rw [condEntropyReal_consistent_eq_sub hcons]
    linarith [channelMutualInfoNat_nonneg pU pXU]
  have hlower : ENNReal.ofReal (channelMutualInfoNat pU pXU) ≤
      rlldf p pXU (ENNReal.ofReal D_star) := by
    rw [rlldf_def]; refine le_extRateDistortion fun W hW ↦ ENNReal.ofReal_le_ofReal ?_
    rw [mem_extRdFeasibleChannels_iff, expectedExtDistortion_logLikelihoodDistortion_eq_kl] at hW
    have hcond_real : condEntropyReal (channelJointPMF p W).toMeasure ≤ D_star :=
      (ENNReal.ofReal_le_ofReal_iff (condEntropyReal_nonneg _)).1 (le_trans le_self_add hW)
    rw [channelMutualInfoNat_eq_sub_condEntropyReal p W]
    have hsub := condEntropyReal_consistent_eq_sub hcons
    dsimp only [D_star] at hcond_real ⊢; linarith
  have hrlldf_eq : rlldf p pXU (ENNReal.ofReal D_star) =
      ENNReal.ofReal (channelMutualInfoNat pU pXU) :=
    le_antisymm (by rw [rlldf_def, ← hmi_eq]; exact extRateDistortion_le_of_mem hW_feas) hlower
  refine ⟨hdist ▸ dMin_le_expectedExtDistortion p pXU W_star,
    (ENNReal.ofReal_le_ofReal hD_le_H).trans (pmfShannonEntropy_le_dMax p pXU),
    hrlldf_eq, hW_feas, hout, hmi_eq ▸ hrlldf_eq.symm⟩

end TheoremOne

/-! ### Theorem 2 (`thm:logloss`), Corollary, and `fig:example2` witness -/

section TheoremTwoAndCorollary

variable {X U : Type*}

private def idConstMix (p : PMF X) (t : ℝ) : DiscreteChannel X X :=
  let b : ℝ≥0 := NNReal.mk (max 0 (min 1 t)) (le_max_left _ _)
  let a : ℝ≥0 := NNReal.mk (1 - (b : ℝ)) (sub_nonneg.2 (max_le zero_le_one (min_le_left _ _)))
  channelMix (show a + b = 1 from NNReal.coe_injective (sub_add_cancel _ _))
    (fun x ↦ PMF.pure x) (fun _ ↦ p)

private lemma condEntropyReal_idConstMix_continuous [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (p : PMF X) :
    Continuous (fun t ↦ condEntropyReal (channelJointPMF p (idConstMix p t)).toMeasure) := by
  have heq : (fun t ↦ condEntropyReal (channelJointPMF p (idConstMix p t)).toMeasure) =
      fun t ↦ pmfShannonEntropyReal p - polyMutualInfoNat p (fun x y ↦
        (1 - max 0 (min 1 t)) * ((PMF.pure x : PMF X) y).toReal +
          max 0 (min 1 t) * (p y).toReal) := by
    ext t
    have hmi_eq : channelMutualInfoNat p (idConstMix p t) = polyMutualInfoNat p (fun x y ↦
        (1 - max 0 (min 1 t)) * ((PMF.pure x : PMF X) y).toReal +
          max 0 (min 1 t) * (p y).toReal) := by
      rw [← polyMutualInfoNat_channel p (idConstMix p t)]; congr 1; ext x y
      dsimp only [idConstMix]; rw [channelMix_apply, PMF.mix_apply,
        ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top ((PMF.pure x).apply_ne_top y))
          (ENNReal.mul_ne_top ENNReal.coe_ne_top (p.apply_ne_top y)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]; rfl
    linarith [channelMutualInfoNat_eq_sub_condEntropyReal p (idConstMix p t)]
  rw [heq]; exact continuous_const.sub ((continuous_polyMutualInfoNat p).comp
    (continuous_pi fun x ↦ continuous_pi fun y ↦ by fun_prop))

/-- Closed-form expression for `logLossRDF p D`. -/
theorem logLossRDF_eq_ofReal_sub [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : PMF X) (D : ℝ≥0∞) :
    logLossRDF p D =
      if D = ⊤ then 0 else ENNReal.ofReal (max 0 (pmfShannonEntropyReal p - D.toReal)) := by
  let W_id : DiscreteChannel X X := fun x ↦ PMF.pure x
  let W_const : DiscreteChannel X X := fun _ ↦ p
  have hmi_const : channelMutualInfoNat p W_const = 0 := by
    have hout : channelOutputPMF p W_const = p := by
      ext x; rw [channelOutputPMF_apply_fintype]
      simp_rw [W_const, ← Finset.sum_mul, (tsum_fintype _).symm.trans p.tsum_coe, one_mul]
    rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, hout]
    simp_rw [W_const, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul, sub_self]
  have hcond_const : condEntropyReal (channelJointPMF p W_const).toMeasure =
      pmfShannonEntropyReal p := by linarith [channelMutualInfoNat_eq_sub_condEntropyReal p W_const]
  have hcond_id : condEntropyReal (channelJointPMF p W_id).toMeasure = 0 := by
    linarith [channelMutualInfoNat_eq_sub_condEntropyReal p W_id, channelMutualInfoNat_idChannel p]
  by_cases hD : D = ⊤
  · subst hD; rw [ite_eq_left_iff.2 fun h ↦ False.elim (h rfl)]
    exact le_antisymm ((logLossRDF_le_of_mem (W := W_const) le_top).trans_eq
      (by simp [hmi_const])) zero_le
  · rw [ite_eq_right_iff.2 fun h ↦ False.elim (hD h)]
    have hlower : ENNReal.ofReal (max 0 (pmfShannonEntropyReal p - D.toReal)) ≤ logLossRDF p D := by
      rw [logLossRDF_def]; refine le_sInf fun r ⟨W, hW, hr⟩ ↦ ?_; subst hr
      refine ENNReal.ofReal_le_ofReal ?_
      have hcond_le : ENNReal.ofReal (condEntropyReal (channelJointPMF p W).toMeasure) ≤
          ENNReal.ofReal D.toReal := by simpa [ENNReal.ofReal_toReal hD] using hW
      have hcond_real : condEntropyReal (channelJointPMF p W).toMeasure ≤ D.toReal :=
        (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hcond_le
      exact max_le (channelMutualInfoNat_nonneg p W)
        (by linarith [channelMutualInfoNat_eq_sub_condEntropyReal p W])
    refine le_antisymm ?_ hlower; by_cases hH : pmfShannonEntropyReal p ≤ D.toReal
    · rw [max_eq_left (by linarith), ENNReal.ofReal_zero]
      have hfeas_c : ENNReal.ofReal (condEntropyReal (channelJointPMF p W_const).toMeasure) ≤ D :=
        by rw [hcond_const, ← ENNReal.ofReal_toReal hD]; exact ENNReal.ofReal_le_ofReal hH
      exact (logLossRDF_le_of_mem hfeas_c).trans_eq (by simp [hmi_const])
    · push Not at hH
      have hh0 : condEntropyReal (channelJointPMF p (idConstMix p 0)).toMeasure = 0 := by
        have h0 : idConstMix p 0 = W_id := by
          ext x y; simp [idConstMix, channelMix_apply, PMF.mix_apply, W_id]
        rw [h0, hcond_id]
      have hh1 : condEntropyReal (channelJointPMF p (idConstMix p 1)).toMeasure =
          pmfShannonEntropyReal p := by
        have h1 : idConstMix p 1 = W_const := by
          ext x y; simp [idConstMix, channelMix_apply, PMF.mix_apply, W_const]
        rw [h1, hcond_const]
      obtain ⟨t, _, ht⟩ := intermediate_value_Icc (zero_le_one' ℝ)
        (condEntropyReal_idConstMix_continuous p).continuousOn
        (by rw [hh0, hh1]; exact ⟨ENNReal.toReal_nonneg, hH.le⟩)
      dsimp only at ht
      have hfeas_t :
          ENNReal.ofReal (condEntropyReal (channelJointPMF p (idConstMix p t)).toMeasure) ≤ D := by
        rw [ht, ENNReal.ofReal_toReal hD]
      have hmi_t : channelMutualInfoNat p (idConstMix p t) =
          max 0 (pmfShannonEntropyReal p - D.toReal) := by
        rw [channelMutualInfoNat_eq_sub_condEntropyReal, ht, max_eq_right (by linarith)]
      exact (logLossRDF_le_of_mem hfeas_t).trans_eq (by rw [hmi_t])

/-- Log-loss lower bound: `logLossRDF p D ≤ rlldf p pXU D` for every `D : ℝ≥0∞`. -/
theorem logLossRDF_le_rlldf [Fintype X] [Fintype U]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : PMF X) (pXU : DiscreteChannel U X) (D : ℝ≥0∞) : logLossRDF p D ≤ rlldf p pXU D := by
  let _ : MeasurableSpace U := ⊤; have _ : MeasurableSingletonClass U := ⟨fun _ ↦ trivial⟩
  rw [logLossRDF_eq_ofReal_sub p D]; by_cases hD : D = ⊤; · subst hD; simp
  · rw [ite_eq_right_iff.2 fun h ↦ False.elim (hD h), rlldf_def]
    refine le_extRateDistortion fun W hW ↦ ENNReal.ofReal_le_ofReal ?_
    rw [mem_extRdFeasibleChannels_iff, expectedExtDistortion_logLikelihoodDistortion_eq_kl] at hW
    have hcond_le : ENNReal.ofReal (condEntropyReal (channelJointPMF p W).toMeasure) ≤
        ENNReal.ofReal D.toReal := by simpa [ENNReal.ofReal_toReal hD] using le_trans le_self_add hW
    have hcond_real : condEntropyReal (channelJointPMF p W).toMeasure ≤ D.toReal :=
      (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hcond_le
    exact max_le (channelMutualInfoNat_nonneg p W)
      (by linarith [channelMutualInfoNat_eq_sub_condEntropyReal p W])

/-- Equality between `rlldf` and `logLossRDF` at the special operating point `D_star = H(X | U)`
of a consistent latent model. -/
theorem rlldf_eq_logLossRDF_of_isConsistentModel [Fintype X] [Fintype U]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    {p : PMF X} {pXU : DiscreteChannel U X} {pU : PMF U} (hcons : IsConsistentModel p pXU pU) :
    let D_star := condEntropyReal ((channelJointPMF pU pXU).map Prod.swap).toMeasure
    rlldf p pXU (ENNReal.ofReal D_star) = logLossRDF p (ENNReal.ofReal D_star) := by
  intro D_star; obtain ⟨_, _, hrlldf, _, _, _⟩ := rlldf_specialOperatingPoint hcons
  rw [hrlldf, logLossRDF_eq_ofReal_sub,
    ite_eq_right_iff.2 fun h ↦ False.elim (ENNReal.ofReal_ne_top h),
    ENNReal.toReal_ofReal (condEntropyReal_nonneg _), condEntropyReal_consistent_eq_sub hcons,
    sub_sub_cancel, max_eq_right (channelMutualInfoNat_nonneg pU pXU)]

/-- Linear-segment property: `rlldf p pXU (ENNReal.ofReal D) = ENNReal.ofReal (H(X) - D)` across
any distortion interval `[D₁, D₂]` spanned by two consistent latent priors `pU₁, pU₂`. -/
theorem rlldf_eq_sub_of_two_consistentModels [Fintype X] [Fintype U]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    {p : PMF X} {pXU : DiscreteChannel U X} {pU₁ pU₂ : PMF U}
    (h₁ : IsConsistentModel p pXU pU₁) (h₂ : IsConsistentModel p pXU pU₂) {D : ℝ}
    (hD₁ : condEntropyReal ((channelJointPMF pU₁ pXU).map Prod.swap).toMeasure ≤ D)
    (hD₂ : D ≤ condEntropyReal ((channelJointPMF pU₂ pXU).map Prod.swap).toMeasure) :
    rlldf p pXU (ENNReal.ofReal D) = ENNReal.ofReal (pmfShannonEntropyReal p - D) := by
  set D₁ := condEntropyReal ((channelJointPMF pU₁ pXU).map Prod.swap).toMeasure
  set D₂ := condEntropyReal ((channelJointPMF pU₂ pXU).map Prod.swap).toMeasure
  rcases eq_or_lt_of_le (hD₁.trans hD₂) with h12 | h12
  · have hD_eq : D = D₁ := le_antisymm (hD₂.trans_eq h12.symm) hD₁
    subst hD_eq; obtain ⟨_, _, hrlldf, _, _, _⟩ := rlldf_specialOperatingPoint h₁
    rw [hrlldf]; dsimp only [D₁]; rw [condEntropyReal_consistent_eq_sub h₁, sub_sub_cancel]
  · have hden : 0 < D₂ - D₁ := sub_pos.2 h12
    let a : ℝ≥0 := NNReal.mk ((D₂ - D) / (D₂ - D₁)) (div_nonneg (sub_nonneg.2 hD₂) hden.le)
    let b : ℝ≥0 := NNReal.mk ((D - D₁) / (D₂ - D₁)) (div_nonneg (sub_nonneg.2 hD₁) hden.le)
    have hab : a + b = 1 := NNReal.coe_injective (by
      change (D₂ - D) / (D₂ - D₁) + (D - D₁) / (D₂ - D₁) = 1
      have hne := hden.ne'; field_simp; ring)
    let pU_t : PMF U := pU₁.mix hab pU₂
    have hcons_t : IsConsistentModel p pXU pU_t := by
      rw [isConsistentModel_def] at h₁ h₂ ⊢; rw [channelOutputPMF_mix_left, h₁, h₂]
      ext x; rw [PMF.mix_apply, ← add_mul, ← ENNReal.coe_add, hab, ENNReal.coe_one, one_mul]
    have hD_t : condEntropyReal ((channelJointPMF pU_t pXU).map Prod.swap).toMeasure = D := by
      rw [condEntropyReal_consistent_model]
      have hsum : ∑ u : U, (pU_t u).toReal * pmfShannonEntropyReal (pXU u) =
          (a : ℝ) * ∑ u : U, (pU₁ u).toReal * pmfShannonEntropyReal (pXU u) +
            (b : ℝ) * ∑ u : U, (pU₂ u).toReal * pmfShannonEntropyReal (pXU u) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hmix : (pU_t u).toReal = (a : ℝ) * (pU₁ u).toReal + (b : ℝ) * (pU₂ u).toReal := by
          simp only [pU_t, PMF.mix_apply]
          rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (pU₁.apply_ne_top u))
              (ENNReal.mul_ne_top ENNReal.coe_ne_top (pU₂.apply_ne_top u)),
            ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
        rw [hmix]; ring
      rw [hsum, ← condEntropyReal_consistent_model pU₁ pXU,
        ← condEntropyReal_consistent_model pU₂ pXU]
      change (D₂ - D) / (D₂ - D₁) * D₁ + (D - D₁) / (D₂ - D₁) * D₂ = D
      have hne := hden.ne'; field_simp; ring
    obtain ⟨_, _, hrlldf, _, _, _⟩ := rlldf_specialOperatingPoint hcons_t
    rw [hD_t] at hrlldf
    rw [hrlldf, ← hD_t, condEntropyReal_consistent_eq_sub hcons_t, sub_sub_cancel]

/-- Concrete non-identifiable `Bool × Fin 3` latent model admitting two distinct consistent priors
with strictly separated conditional entropies `D₂ < D₁`. -/
theorem exists_bool_finThree_two_consistentModels :
    ∃ (p : PMF Bool) (pXU : DiscreteChannel (Fin 3) Bool) (pU₁ pU₂ : PMF (Fin 3)),
      p false = (13 / 20 : ℝ≥0∞) ∧ p true = (7 / 20 : ℝ≥0∞) ∧
      pXU 0 false = (4 / 5 : ℝ≥0∞) ∧ pXU 0 true = (1 / 5 : ℝ≥0∞) ∧
      pXU 1 false = (2 / 5 : ℝ≥0∞) ∧ pXU 1 true = (3 / 5 : ℝ≥0∞) ∧
      pXU 2 false = (1 / 5 : ℝ≥0∞) ∧ pXU 2 true = (4 / 5 : ℝ≥0∞) ∧
      pU₁ 0 = (5 / 8 : ℝ≥0∞) ∧ pU₁ 1 = (3 / 8 : ℝ≥0∞) ∧ pU₁ 2 = 0 ∧
      pU₂ 0 = (3 / 4 : ℝ≥0∞) ∧ pU₂ 1 = 0 ∧ pU₂ 2 = (1 / 4 : ℝ≥0∞) ∧
      IsConsistentModel p pXU pU₁ ∧ IsConsistentModel p pXU pU₂ ∧
      let D₁ := condEntropyReal ((channelJointPMF pU₁ pXU).map Prod.swap).toMeasure
      let D₂ := condEntropyReal ((channelJointPMF pU₂ pXU).map Prod.swap).toMeasure
      D₂ < D₁ ∧
        ∀ D : ℝ, D₂ ≤ D → D ≤ D₁ →
          rlldf p pXU (ENNReal.ofReal D) = ENNReal.ofReal (pmfShannonEntropyReal p - D) := by
  let hcast : ∀ {a b : ℝ≥0}, a = b → (a : ℝ≥0∞) = b := fun h ↦ congrArg _ h
  let mkB : ∀ q₀ q₁ : ℝ≥0, q₀ + q₁ = 1 → PMF Bool := fun q₀ q₁ hq ↦
    PMF.ofFintype (fun b ↦ ((cond b q₁ q₀ : ℝ≥0) : ℝ≥0∞))
      (by rw [Fintype.sum_bool]; simpa [add_comm] using hcast hq)
  let mk3 : ∀ q₀ q₁ q₂ : ℝ≥0, q₀ + q₁ + q₂ = 1 → PMF (Fin 3) := fun q₀ q₁ q₂ hq ↦
    PMF.ofFintype (fun i ↦ ((match i with | 0 => q₀ | 1 => q₁ | 2 => q₂ : ℝ≥0) : ℝ≥0∞))
      (by rw [Fin.sum_univ_three]; exact hcast hq)
  let p : PMF Bool := mkB (13 / 20) (7 / 20) (by norm_num)
  let row0 : PMF Bool := mkB (4 / 5) (1 / 5) (by norm_num)
  let row1 : PMF Bool := mkB (2 / 5) (3 / 5) (by norm_num)
  let row2 : PMF Bool := mkB (1 / 5) (4 / 5) (by norm_num)
  let pXU : DiscreteChannel (Fin 3) Bool := fun i ↦ match i with | 0 => row0 | 1 => row1 | 2 => row2
  let pU₁ : PMF (Fin 3) := mk3 (5 / 8) (3 / 8) 0 (by norm_num)
  let pU₂ : PMF (Fin 3) := mk3 (3 / 4) 0 (1 / 4) (by norm_num)
  have hcons₁ : IsConsistentModel p pXU pU₁ := by
    rw [isConsistentModel_iff]; intro x; rw [Fin.sum_univ_three]
    cases x <;> [simp only [p, pXU, row0, row1, row2, pU₁, mkB, mk3, PMF.ofFintype_apply,
      Bool.cond_false, ← ENNReal.coe_mul, ← ENNReal.coe_add];
      simp only [p, pXU, row0, row1, row2, pU₁, mkB, mk3, PMF.ofFintype_apply,
      Bool.cond_true, ← ENNReal.coe_mul, ← ENNReal.coe_add]] <;> exact hcast (by norm_num)
  have hcons₂ : IsConsistentModel p pXU pU₂ := by
    rw [isConsistentModel_iff]; intro x; rw [Fin.sum_univ_three]
    cases x <;> [simp only [p, pXU, row0, row1, row2, pU₂, mkB, mk3, PMF.ofFintype_apply,
      Bool.cond_false, ← ENNReal.coe_mul, ← ENNReal.coe_add];
      simp only [p, pXU, row0, row1, row2, pU₂, mkB, mk3, PMF.ofFintype_apply,
      Bool.cond_true, ← ENNReal.coe_mul, ← ENNReal.coe_add]] <;> exact hcast (by norm_num)
  have h02 : pmfShannonEntropyReal row2 = pmfShannonEntropyReal row0 := by
    have hmap : row0.map Bool.not = row2 := by
      ext b; rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]; cases b <;> simp [row0, row2, mkB]
    exact hmap ▸ pmfShannonEntropyReal_map_of_injective row0 fun a b h ↦ by
      cases a <;> cases b <;> simp_all
  have h0_lt_1 : pmfShannonEntropyReal row0 < pmfShannonEntropyReal row1 := by
    let a : ℝ≥0 := 1 / 3; let b : ℝ≥0 := 2 / 3
    have hab : a + b = 1 := by ext; norm_num [a, b]
    have hmix : row0.mix hab row2 = row1 := by
      ext x; cases x <;> [simp only [PMF.mix_apply, row0, row1, row2, mkB, PMF.ofFintype_apply,
        Bool.cond_false, ← ENNReal.coe_mul, ← ENNReal.coe_add, a, b];
        simp only [PMF.mix_apply, row0, row1, row2, mkB, PMF.ofFintype_apply,
        Bool.cond_true, ← ENNReal.coe_mul, ← ENNReal.coe_add, a, b]] <;> exact hcast (by norm_num)
    have hne : row0 ≠ row2 := fun heq ↦ by
      have hf := congrArg (fun q : PMF Bool ↦ q false) heq
      simp only [row0, row2, mkB, PMF.ofFintype_apply, Bool.cond_false] at hf
      have hf' : (4 / 5 : ℝ≥0) = 1 / 5 := by exact_mod_cast hf
      norm_num at hf'
    have hlt := lt_of_le_of_ne (add_mul_pmfShannonEntropyReal_le_mix hab row0 row2)
      ((add_mul_pmfShannonEntropyReal_eq_mix_iff (by norm_num [a]) (by norm_num [b]) hab
        row0 row2).not.2 hne)
    rw [hmix, h02, ← add_mul] at hlt
    have habR : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
    rwa [habR, one_mul] at hlt
  have hD₁_eq : condEntropyReal ((channelJointPMF pU₁ pXU).map Prod.swap).toMeasure =
      (5 / 8 : ℝ) * pmfShannonEntropyReal row0 + (3 / 8 : ℝ) * pmfShannonEntropyReal row1 := by
    rw [condEntropyReal_consistent_model, Fin.sum_univ_three]
    simp only [pXU, pU₁, mk3, PMF.ofFintype_apply]; norm_num
  have hD₂_eq : condEntropyReal ((channelJointPMF pU₂ pXU).map Prod.swap).toMeasure =
      pmfShannonEntropyReal row0 := by
    rw [condEntropyReal_consistent_model, Fin.sum_univ_three]
    simp only [pXU, pU₂, mk3, PMF.ofFintype_apply]; norm_num [h02]; ring
  have hD₂_lt_D₁ : condEntropyReal ((channelJointPMF pU₂ pXU).map Prod.swap).toMeasure <
      condEntropyReal ((channelJointPMF pU₁ pXU).map Prod.swap).toMeasure := by
    rw [hD₁_eq, hD₂_eq]; linarith
  refine ⟨p, pXU, pU₁, pU₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hcons₁, hcons₂, hD₂_lt_D₁, fun D hD₂ hD₁ ↦ rlldf_eq_sub_of_two_consistentModels hcons₂ hcons₁
      hD₂ hD₁⟩
  all_goals simp [p, pXU, row0, row1, row2, pU₁, pU₂, mkB, mk3]

end TheoremTwoAndCorollary

end Papers.arxiv_2601_16461

end
