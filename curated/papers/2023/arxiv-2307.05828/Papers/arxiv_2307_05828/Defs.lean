module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajaykrishnan Nageswaran, Prakash Narayan,
   "List Privacy Under Function Recoverability", arXiv:2307.05828,
   https://arxiv.org/abs/2307.05828. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Defs
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Probability.Kernel.PMF

import Mathlib.Topology.Order.Lattice
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# $\rho$-Recoverable Query Responses, List $\rho$-Privacy, and Add-Noise Mechanisms

Foundational definitions, canonical carrier bridges, MAP list estimation, compactness attainment,
monotonicity properties, and add-noise Markov-chain characterizations for $\rho$-recoverable
function computation with list privacy (`arXiv:2307.05828`).

## Main declarations

- `Papers.arxiv_2307_05828.IsRhoRecoverable`, `Papers.arxiv_2307_05828.detChannel`,
  `unifChannel`: $\rho$-recoverable discrete channels, deterministic and uniform
  channels, and $\rho = 1$ deterministic rigidity.
- `Papers.arxiv_2307_05828.channelEquivDiscreteMarkovKernel`,
  `Papers.arxiv_2307_05828.channelEquivMarkovKernel`, `Papers.arxiv_2307_05828.jointPMF`,
  `IsCoupledQR`: equivalences with `InformationTheory.IsDiscreteMarkovKernel` and
  `ProbabilityTheory.IsMarkovKernel`, joint `PMF`, and coupled random variables.
- `Papers.arxiv_2307_05828.listCandidates`, `Papers.arxiv_2307_05828.IsListEstimator`,
  `Papers.arxiv_2307_05828.listEstErrorProb`, `Papers.arxiv_2307_05828.channelListPrivacy`,
  `Papers.arxiv_2307_05828.IsMAPListEstimator`, `Papers.arxiv_2307_05828.listRhoPrivacy`,
  `dataRhoPrivacy`: $l$-list estimators, MAP optimality, list $\rho$-privacy,
  compactness attainment, and list-size / $\rho$ antitonicity.
- `Papers.arxiv_2307_05828.IsAddNoiseChannel`, `Papers.arxiv_2307_05828.addModFin`,
  `Papers.arxiv_2307_05828.IsDiscreteMarkovChain`: add-noise $\rho$-QR channels, modular addition on
  $\mathrm{Fin}\,k$, discrete Markov chains, and the `[Nages19, Lemma 1]` correspondence.

## Source correspondence

Source file: `an-pn-IT2024.tex` (lines 187–269 and 411–433):

- Definition `\label{def:rho-recov}` (`\eqref{eq:recov1}`, `\eqref{eq:recov2}`):
  `Papers.arxiv_2307_05828.IsRhoRecoverable`, `Papers.arxiv_2307_05828.detChannel`,
  `isRhoRecoverable_one_iff_eq_detChannel`, `unifChannel`,
  `Papers.arxiv_2307_05828.channelEquivDiscreteMarkovKernel`,
  `Papers.arxiv_2307_05828.channelEquivMarkovKernel`, `Papers.arxiv_2307_05828.jointPMF`,
  `Papers.arxiv_2307_05828.IsCoupledQR`,
  `Papers.arxiv_2307_05828.IsCoupledQR.forall_cond_ge_iff_isRhoRecoverable`.
- Definition `\label{def:list_privacy}` (`\eqref{eq:list_priv}`–`\eqref{eq:loplop}`, Remark):
  `Papers.arxiv_2307_05828.listCandidates`, `Papers.arxiv_2307_05828.IsListEstimator`,
  `Papers.arxiv_2307_05828.listEstErrorProb`, `Papers.arxiv_2307_05828.channelListPrivacy`,
  `Papers.arxiv_2307_05828.IsMAPListEstimator`,
  `Papers.arxiv_2307_05828.one_sub_channelListPrivacy_eq_sum_sup'`,
  `Papers.arxiv_2307_05828.listRhoPrivacy`,
  `Papers.arxiv_2307_05828.exists_isRhoRecoverable_achieves_listRhoPrivacy`,
  `dataRhoPrivacy`, `listRhoPrivacy_antitone_listSize`,
  `Papers.arxiv_2307_05828.listRhoPrivacy_antitone_rho`.
- Add-noise $\rho$-QR (`\eqref{eq:add-noise-QR}`–`\eqref{eq:mark_cond_imply}`,
  `[Nages19, Lemma 1]`): `IsAddNoiseChannel`, `addModFin`,
  `Papers.arxiv_2307_05828.IsDiscreteMarkovChain`,
  `Papers.arxiv_2307_05828.IsDiscreteMarkovChain.addModFin_of_noise`,
  `Papers.arxiv_2307_05828.exists_isAddNoiseChannel_of_isDiscreteMarkovChain`,
  `Papers.arxiv_2307_05828.IsAddNoiseChannel.exists_coupled_addModFin_realization`.
-/

public section

open scoped BigOperators ENNReal ProbabilityTheory

namespace Papers.arxiv_2307_05828

open InformationTheory MeasureTheory ProbabilityTheory

section RhoRecoverable

variable {X Z : Type*}

/-- A discrete channel $W : X \to \mathrm{PMF}\,Z$ is $\rho$-recoverable with respect to
$f : X \to Z$ if $(W(x)(f(x))).\mathrm{toReal} \ge \rho$ for every $x \in X$. -/
def IsRhoRecoverable (f : X → Z) (ρ : ℝ) (W : X → PMF Z) : Prop := ∀ x : X, ρ ≤ (W x (f x)).toReal

/-- Unfolding formula for `InformationTheory.IsRhoRecoverable`. -/
lemma isRhoRecoverable_def (f : X → Z) (ρ : ℝ) (W : X → PMF Z) :
    IsRhoRecoverable f ρ W = ∀ x : X, ρ ≤ (W x (f x)).toReal := by rfl

/-- Pointwise characterization of `InformationTheory.IsRhoRecoverable`. -/
@[simp, grind =] lemma isRhoRecoverable_iff {f : X → Z} {ρ : ℝ} {W : X → PMF Z} :
    IsRhoRecoverable f ρ W ↔ ∀ x : X, ρ ≤ (W x (f x)).toReal := by rfl

/-- Monotonicity of `IsRhoRecoverable` in the recoverability threshold $\rho$. -/
theorem IsRhoRecoverable.mono {f : X → Z} {ρ₁ ρ₂ : ℝ} {W : X → PMF Z}
    (hρ : ρ₁ ≤ ρ₂) (hW : IsRhoRecoverable f ρ₂ W) : IsRhoRecoverable f ρ₁ W :=
  fun x ↦ hρ.trans (hW x)

/-- Deterministic query-response channel sending each $x \in X$ to the point mass at $f(x)$. -/
noncomputable def detChannel (f : X → Z) (x : X) : PMF Z := PMF.pure (f x)

/-- Unfolding formula for `InformationTheory.detChannel`. -/
lemma detChannel_def (f : X → Z) (x : X) : detChannel f x = PMF.pure (f x) := by rfl

/-- At $f(x)$, `detChannel f x` assigns probability $1$. -/
@[simp, grind =] lemma detChannel_apply_self (f : X → Z) (x : X) : detChannel f x (f x) = 1 := by
  rw [detChannel_def]; exact PMF.pure_apply_self (f x)

/-- Away from $f(x)$, `detChannel f x` assigns probability $0$. -/
lemma detChannel_apply_of_ne (f : X → Z) (x : X) {i : Z} (hi : i ≠ f x) :
    detChannel f x i = 0 := by rw [detChannel_def]; exact PMF.pure_apply_of_ne (f x) i hi

/-- For every $\rho \le 1$, the deterministic channel `detChannel f` is $\rho$-recoverable. -/
theorem isRhoRecoverable_detChannel (f : X → Z) {ρ : ℝ} (hρ : ρ ≤ 1) :
    IsRhoRecoverable f ρ (detChannel f) := fun x ↦ by simpa [detChannel_apply_self] using hρ

/-- At $\rho = 1$, a channel $W : X \to \mathrm{PMF}\,Z$ is $1$-recoverable with respect to $f$
iff $W = \mathrm{detChannel}\,f$. -/
theorem isRhoRecoverable_one_iff_eq_detChannel {f : X → Z} {W : X → PMF Z} :
    IsRhoRecoverable f 1 W ↔ W = detChannel f := by
  refine ⟨fun hW ↦ funext fun x ↦ ?_, fun h ↦ h ▸ isRhoRecoverable_detChannel f le_rfl⟩
  have hle : (W x (f x)).toReal ≤ 1 :=
    ENNReal.toReal_mono ENNReal.one_ne_top ((W x).coe_le_one (f x))
  have hfx : (W x (f x)).toReal = 1 := le_antisymm hle (hW x)
  have hW1 : W x (f x) = 1 := by
    rw [← ENNReal.ofReal_toReal ((W x).apply_ne_top (f x)), hfx, ENNReal.ofReal_one]
  have hsupp : (W x).support = {f x} := ((W x).apply_eq_one_iff (f x)).mp hW1
  ext i; rcases eq_or_ne i (f x) with rfl | hne
  · rw [hW1, detChannel_apply_self]
  · rw [((W x).apply_eq_zero_iff i).mpr (by simp [hsupp, hne]), detChannel_apply_of_ne f x hne]

/-- Uniform query-response channel outputting a uniformly distributed element of finite nonempty
alphabet $Z$ regardless of the input $x \in X$. -/
noncomputable def unifChannel (X Z : Type*) [Fintype Z] [Nonempty Z] (_ : X) : PMF Z :=
  PMF.ofFintype (fun _ : Z ↦ (Fintype.card Z : ℝ≥0∞)⁻¹) (by
    simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top (Fintype.card Z))])

/-- Unfolding formula for `InformationTheory.unifChannel`. -/
lemma unifChannel_def (X Z : Type*) [Fintype Z] [Nonempty Z] (x : X) :
    unifChannel X Z x = PMF.ofFintype (fun _ : Z ↦ (Fintype.card Z : ℝ≥0∞)⁻¹) (by
      simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top (Fintype.card Z))]) := by rfl

/-- Point-mass evaluation of `InformationTheory.unifChannel` in `ℝ≥0∞`. -/
@[simp, grind =] lemma unifChannel_apply (X Z : Type*) [Fintype Z] [Nonempty Z] (x : X) (i : Z) :
    unifChannel X Z x i = (Fintype.card Z : ℝ≥0∞)⁻¹ := by rfl

/-- Every output symbol under `unifChannel X Z` has real probability $(|Z|)^{-1}$. -/
@[grind =] lemma toReal_unifChannel_apply (X Z : Type*) [Fintype Z] [Nonempty Z] (x : X) (i : Z) :
    (unifChannel X Z x i).toReal = (Fintype.card Z : ℝ)⁻¹ := by simp

/-- On nonempty $X$ and finite nonempty $Z$, `unifChannel X Z` is $\rho$-recoverable iff
$\rho \le 1 / |Z|$. -/
theorem isRhoRecoverable_unifChannel_iff [Fintype Z] [Nonempty Z] [Nonempty X]
    {f : X → Z} {ρ : ℝ} :
    IsRhoRecoverable f ρ (unifChannel X Z) ↔ ρ ≤ 1 / (Fintype.card Z : ℝ) := by
  simp [isRhoRecoverable_iff, one_div]

/-- For $\rho > 1$ on nonempty $X$, no channel $W : X \to \mathrm{PMF}\,Z$ is $\rho$-recoverable. -/
theorem not_exists_isRhoRecoverable_of_one_lt [Nonempty X] {f : X → Z} {ρ : ℝ} (hρ : 1 < ρ) :
    ¬ ∃ W : X → PMF Z, IsRhoRecoverable f ρ W := by
  rintro ⟨W, hW⟩; obtain ⟨x⟩ := ‹Nonempty X›; rw [isRhoRecoverable_iff] at hW
  have hle : (W x (f x)).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((W x).coe_le_one (f x))
  linarith [hW x]

end RhoRecoverable

section DiscreteMarkovKernelBridge

/-- Equivalence between discrete channels $X \to \mathrm{PMF}\,Z$ into finite $Z$ and real
stochastic matrices `{M : X → Z → ℝ // IsDiscreteMarkovKernel M}`. -/
noncomputable def channelEquivDiscreteMarkovKernel (X Z : Type*) [Fintype Z] :
    (X → PMF Z) ≃ {M : X → Z → ℝ // IsDiscreteMarkovKernel M} where
  toFun W := ⟨fun x ↦ ((probDistEquivPMF Z).symm (W x)).1,
    isDiscreteMarkovKernel_iff.mpr fun x ↦ ((probDistEquivPMF Z).symm (W x)).2⟩
  invFun M x := probDistEquivPMF Z ⟨M.1 x, isDiscreteMarkovKernel_iff.mp M.2 x⟩
  left_inv W := funext fun x ↦ (probDistEquivPMF Z).apply_symm_apply (W x)
  right_inv M := Subtype.ext <| funext fun x ↦
    congr_arg Subtype.val ((probDistEquivPMF Z).symm_apply_apply
      ⟨M.1 x, isDiscreteMarkovKernel_iff.mp M.2 x⟩)

/-- Unfolding formula for `InformationTheory.channelEquivDiscreteMarkovKernel`. -/
lemma channelEquivDiscreteMarkovKernel_def (X Z : Type*) [Fintype Z] :
    channelEquivDiscreteMarkovKernel X Z =
      { toFun := fun W ↦ ⟨fun x ↦ ((probDistEquivPMF Z).symm (W x)).1,
          isDiscreteMarkovKernel_iff.mpr fun x ↦ ((probDistEquivPMF Z).symm (W x)).2⟩
        invFun := fun M x ↦ probDistEquivPMF Z ⟨M.1 x, isDiscreteMarkovKernel_iff.mp M.2 x⟩
        left_inv := fun W ↦ funext fun x ↦ (probDistEquivPMF Z).apply_symm_apply (W x)
        right_inv := fun M ↦ Subtype.ext <| funext fun x ↦
          congr_arg Subtype.val ((probDistEquivPMF Z).symm_apply_apply
            ⟨M.1 x, isDiscreteMarkovKernel_iff.mp M.2 x⟩) } := by rfl

variable {X Z : Type*} [Fintype Z]

/-- Forward matrix-entry evaluation of `InformationTheory.channelEquivDiscreteMarkovKernel`. -/
@[simp, grind =] lemma channelEquivDiscreteMarkovKernel_apply (W : X → PMF Z) (x : X) (i : Z) :
    (channelEquivDiscreteMarkovKernel X Z W).1 x i = (W x i).toReal := by rfl

/-- Inverse row evaluation of `InformationTheory.channelEquivDiscreteMarkovKernel`. -/
@[simp, grind =] lemma channelEquivDiscreteMarkovKernel_symm_apply
    (M : {M : X → Z → ℝ // IsDiscreteMarkovKernel M}) (x : X) :
    (channelEquivDiscreteMarkovKernel X Z).symm M x =
      (isDiscreteMarkovKernel_iff.mp M.2 x).toPMF := by rfl

/-- Characterization of `IsRhoRecoverable` via `channelEquivDiscreteMarkovKernel`. -/
theorem isRhoRecoverable_iff_discreteMarkovKernel {f : X → Z} {ρ : ℝ} {W : X → PMF Z} :
    IsRhoRecoverable f ρ W ↔
      ∀ x : X, ρ ≤ (channelEquivDiscreteMarkovKernel X Z W).1 x (f x) := by
  simp [isRhoRecoverable_iff]

end DiscreteMarkovKernelBridge

section MarkovKernelBridge

/-- Equivalence between discrete channels $X \to \mathrm{PMF}\,Z$ and Markov kernels
`{κ : Kernel X Z // IsMarkovKernel κ}` on countable spaces with measurable singletons. -/
noncomputable def channelEquivMarkovKernel (X Z : Type*)
    [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    [MeasurableSpace Z] [Countable Z] [MeasurableSingletonClass Z] :
    (X → PMF Z) ≃ {κ : Kernel X Z // IsMarkovKernel κ} where
  toFun W := ⟨Kernel.ofPMF W, inferInstance⟩
  invFun κ := @Kernel.toPMF X Z _ _ _ _ κ.1 κ.2
  left_inv W := Kernel.toPMF_ofPMF W
  right_inv κ := Subtype.ext (@Kernel.ofPMF_toPMF X Z _ _ _ _ _ _ κ.1 κ.2)

/-- Unfolding formula for `InformationTheory.channelEquivMarkovKernel`. -/
lemma channelEquivMarkovKernel_def (X Z : Type*)
    [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    [MeasurableSpace Z] [Countable Z] [MeasurableSingletonClass Z] :
    channelEquivMarkovKernel X Z =
      { toFun := fun W ↦ ⟨Kernel.ofPMF W, inferInstance⟩
        invFun := fun κ ↦ @Kernel.toPMF X Z _ _ _ _ κ.1 κ.2
        left_inv := fun W ↦ Kernel.toPMF_ofPMF W
        right_inv := fun κ ↦ Subtype.ext (@Kernel.ofPMF_toPMF X Z _ _ _ _ _ _ κ.1 κ.2) } := by rfl

variable {X Z : Type*} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
  [MeasurableSpace Z] [Countable Z] [MeasurableSingletonClass Z]

/-- Forward evaluation of `InformationTheory.channelEquivMarkovKernel` via `Kernel.ofPMF`. -/
@[simp, grind =] lemma channelEquivMarkovKernel_apply (W : X → PMF Z) :
    (channelEquivMarkovKernel X Z W).1 = Kernel.ofPMF W := by rfl

/-- Inverse singleton evaluation of `InformationTheory.channelEquivMarkovKernel`. -/
@[simp, grind =] lemma channelEquivMarkovKernel_symm_apply
    (κ : {κ : Kernel X Z // IsMarkovKernel κ}) (x : X) (i : Z) :
    (channelEquivMarkovKernel X Z).symm κ x i = κ.1 x {i} := by
  rw [channelEquivMarkovKernel_def]; exact @Kernel.toPMF_apply X Z _ _ _ _ κ.1 κ.2 x i

end MarkovKernelBridge

section JointPMF

variable {X Z : Type*}

/-- Joint `PMF` on $X \times Z$ induced by prior $P_X : \mathrm{PMF}\,X$ and
channel $W : X \to \mathrm{PMF}\,Z$. -/
noncomputable def jointPMF (P_X : PMF X) (W : X → PMF Z) : PMF (X × Z) :=
  P_X.bind (fun x ↦ (W x).map (Prod.mk x))

/-- Unfolding formula for `InformationTheory.jointPMF`. -/
lemma jointPMF_def (P_X : PMF X) (W : X → PMF Z) :
    jointPMF P_X W = P_X.bind (fun x ↦ (W x).map (Prod.mk x)) := by rfl

/-- Point-mass evaluation of `InformationTheory.jointPMF` at $p = (x, i)$. -/
@[simp, grind =] lemma jointPMF_apply (P_X : PMF X) (W : X → PMF Z) (p : X × Z) :
    jointPMF P_X W p = P_X p.1 * W p.1 p.2 := by
  classical
  rw [jointPMF_def, PMF.bind_apply, tsum_eq_single p.1]
  · rw [PMF.map_apply]
    refine congr_arg (P_X p.1 * ·) ((tsum_congr fun z ↦ ?_).trans (tsum_ite_eq p.2 (W p.1 ·)))
    rcases p with ⟨x, i⟩; by_cases hz : z = i <;> simp [hz, eq_comm]
  · intro x hx; rw [PMF.map_apply]
    refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun z ↦ ?_)
    rcases p with ⟨x₀, i₀⟩; by_cases hxx : x₀ = x
    · exact (hx hxx.symm).elim
    · simp [hxx]

/-- Real point-mass evaluation of `jointPMF P_X W` at $p = (x, i)$. -/
@[grind =] lemma toReal_jointPMF_apply (P_X : PMF X) (W : X → PMF Z) (p : X × Z) :
    (jointPMF P_X W p).toReal = (P_X p.1).toReal * (W p.1 p.2).toReal := by simp

end JointPMF

section CoupledQR

variable {Ω X Z : Type*} [MeasurableSpace Ω]

/-- Predicate expressing that $(X_{\mathrm{rv}}, F_{\mathrm{rv}})$ on $(\Omega, P)$ has joint law
$P(X_{\mathrm{rv}} = x, F_{\mathrm{rv}} = i) = P_X(x)\,W(i \mid x)$ for all $(x, i)$. -/
def IsCoupledQR (P : Measure Ω) (P_X : PMF X) (W : X → PMF Z) (X_rv : Ω → X) (F_rv : Ω → Z) :
    Prop := ∀ x i, P.real {ω | X_rv ω = x ∧ F_rv ω = i} = (P_X x).toReal * (W x i).toReal

/-- Unfolding formula for `InformationTheory.IsCoupledQR`. -/
lemma isCoupledQR_def (P : Measure Ω) (P_X : PMF X) (W : X → PMF Z)
    (X_rv : Ω → X) (F_rv : Ω → Z) :
    IsCoupledQR P P_X W X_rv F_rv =
      ∀ x i, P.real {ω | X_rv ω = x ∧ F_rv ω = i} = (P_X x).toReal * (W x i).toReal := by rfl

/-- Pointwise joint-mass characterization of `InformationTheory.IsCoupledQR`. -/
@[simp, grind =] lemma isCoupledQR_iff {P : Measure Ω} {P_X : PMF X} {W : X → PMF Z}
    {X_rv : Ω → X} {F_rv : Ω → Z} :
    IsCoupledQR P P_X W X_rv F_rv ↔
      ∀ x i, P.real {ω | X_rv ω = x ∧ F_rv ω = i} = (P_X x).toReal * (W x i).toReal := by rfl

/-- Marginal law of $X_{\mathrm{rv}}$ under `IsCoupledQR`: $P(X_{\mathrm{rv}} = x) = P_X(x)$. -/
theorem IsCoupledQR.measureReal_fst_eq [Finite Z] {P : Measure Ω} [IsFiniteMeasure P]
    {P_X : PMF X} {W : X → PMF Z} {X_rv : Ω → X} {F_rv : Ω → Z}
    (h : IsCoupledQR P P_X W X_rv F_rv) {x : X}
    (hx : MeasurableSet {ω | X_rv ω = x}) (hF : ∀ i : Z, MeasurableSet {ω | F_rv ω = i}) :
    P.real {ω | X_rv ω = x} = (P_X x).toReal := by
  cases nonempty_fintype Z
  have hset : {ω | X_rv ω = x} =
      ⋃ i ∈ (Finset.univ : Finset Z), {ω | X_rv ω = x ∧ F_rv ω = i} := by ext ω; simp
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset Z))
      (fun i : Z ↦ {ω | X_rv ω = x ∧ F_rv ω = i}) := fun _ _ _ _ hij ↦
    Set.disjoint_left.mpr fun _ hωi hωj ↦ hij (hωi.2.symm.trans hωj.2)
  rw [hset, measureReal_biUnion_finset hdisj (fun i _ ↦ hx.inter (hF i))]
  simp_rw [h x, ← Finset.mul_sum, (W x).sum_toReal_eq_one, mul_one]

/-- Conditional probability under `IsCoupledQR`:
$P(F_{\mathrm{rv}} = i \mid X_{\mathrm{rv}} = x) = W(i \mid x)$. -/
theorem IsCoupledQR.cond_measureReal_eq [Finite Z] {P : Measure Ω} [IsFiniteMeasure P]
    {P_X : PMF X} {W : X → PMF Z} {X_rv : Ω → X} {F_rv : Ω → Z}
    (h : IsCoupledQR P P_X W X_rv F_rv) {x : X} (i : Z) (hx_pos : 0 < (P_X x).toReal)
    (hx : MeasurableSet {ω | X_rv ω = x}) (hF : ∀ j : Z, MeasurableSet {ω | F_rv ω = j}) :
    (P[|{ω | X_rv ω = x}]).real {ω | F_rv ω = i} = (W x i).toReal := by
  rw [MeasureTheory.measureReal_def, ProbabilityTheory.cond_apply hx, ENNReal.toReal_mul,
    ENNReal.toReal_inv]
  have hinter : ({ω | X_rv ω = x} ∩ {ω | F_rv ω = i}) = {ω | X_rv ω = x ∧ F_rv ω = i} := rfl
  rw [← MeasureTheory.measureReal_def, ← MeasureTheory.measureReal_def, hinter,
    h.measureReal_fst_eq hx hF, h x i, inv_mul_cancel_left₀ hx_pos.ne']

/-- Under `IsCoupledQR` on a finite measure space with finite output alphabet $Z$, positive prior
$P_X$, and measurable fibers, the conditional probability $P(F_{\mathrm{rv}} = f(x) \mid
X_{\mathrm{rv}} = x)$ is at least $\rho$ for all $x \in X$ iff `IsRhoRecoverable f ρ W` holds. -/
theorem IsCoupledQR.forall_cond_ge_iff_isRhoRecoverable [Finite Z] {P : Measure Ω}
    [IsFiniteMeasure P] {P_X : PMF X} {W : X → PMF Z} {X_rv : Ω → X} {F_rv : Ω → Z}
    (h : IsCoupledQR P P_X W X_rv F_rv) (f : X → Z) (ρ : ℝ)
    (hP_pos : ∀ x : X, 0 < (P_X x).toReal) (hX_meas : ∀ x : X, MeasurableSet {ω | X_rv ω = x})
    (hF_meas : ∀ i : Z, MeasurableSet {ω | F_rv ω = i}) :
    (∀ x : X, ρ ≤ (P[|{ω | X_rv ω = x}]).real {ω | F_rv ω = f x}) ↔ IsRhoRecoverable f ρ W := by
  rw [isRhoRecoverable_iff]
  exact forall_congr' fun x ↦ by rw [h.cond_measureReal_eq (f x) (hP_pos x) (hX_meas x) hF_meas]

end CoupledQR

/-- Canonical realization of `IsCoupledQR` on $\Omega = X \times Z$ under
`(jointPMF P_X W).toMeasure` and coordinate projections `Prod.fst`, `Prod.snd`. -/
theorem isCoupledQR_jointPMF_toMeasure {X Z : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] (P_X : PMF X) (W : X → PMF Z) :
    IsCoupledQR (jointPMF P_X W).toMeasure P_X W Prod.fst Prod.snd := by
  intro x i
  have hset : {p : X × Z | p.1 = x ∧ p.2 = i} = {(x, i)} := by ext ⟨a, b⟩; simp
  rw [hset, MeasureTheory.measureReal_def,
    PMF.toMeasure_apply_singleton _ (x, i) (measurableSet_singleton (x, i)), toReal_jointPMF_apply]

section ListCandidates

/-- The family $\mathcal{L}_l$ of all $l$-element subsets of a finite alphabet $X$. -/
def listCandidates (X : Type*) [Fintype X] (l : ℕ) : Finset (Finset X) :=
  Finset.univ.powersetCard l

/-- Unfolding formula for `InformationTheory.listCandidates`. -/
lemma listCandidates_def (X : Type*) [Fintype X] (l : ℕ) :
    listCandidates X l = Finset.univ.powersetCard l := by rfl

variable {X Z : Type*} [Fintype X]

/-- Membership in `listCandidates X l` holds iff the subset has cardinality $l$. -/
@[simp, grind =] lemma mem_listCandidates_iff {l : ℕ} {L : Finset X} :
    L ∈ listCandidates X l ↔ L.card = l := by simp [listCandidates_def]

/-- When $l \le |X|$, `listCandidates X l` is nonempty. -/
theorem listCandidates_nonempty {l : ℕ} (hl : l ≤ Fintype.card X) :
    (listCandidates X l).Nonempty := by
  rw [listCandidates_def]; exact Finset.powersetCard_nonempty.mpr (by simpa using hl)

/-- A list estimator $g : Z \to \mathrm{Finset}\,X$ of list size $l$ maps every $i \in Z$ to an
$l$-element subset of $X$. -/
def IsListEstimator (l : ℕ) (g : Z → Finset X) : Prop := ∀ i : Z, g i ∈ listCandidates X l

/-- Unfolding formula for `InformationTheory.IsListEstimator`. -/
lemma isListEstimator_def (l : ℕ) (g : Z → Finset X) :
    IsListEstimator l g = ∀ i : Z, g i ∈ listCandidates X l := by rfl

/-- Characterization of `InformationTheory.IsListEstimator` by pointwise cardinality $l$. -/
@[simp, grind =] lemma isListEstimator_iff {l : ℕ} {g : Z → Finset X} :
    IsListEstimator l g ↔ ∀ i : Z, (g i).card = l := by simp [isListEstimator_def]

/-- Maximum a posteriori (MAP) $l$-list estimator predicate: $g$ is an $l$-list estimator
maximizing $\sum_{x \in L} P_X(x)\,W(i \mid x)$ over $L \in \mathcal{L}_l$ for each $i \in Z$. -/
def IsMAPListEstimator (P_X : PMF X) (l : ℕ) (W : X → PMF Z) (g : Z → Finset X) : Prop :=
  IsListEstimator l g ∧ ∀ i : Z, ∀ L ∈ listCandidates X l,
    ∑ x ∈ L, (P_X x).toReal * (W x i).toReal ≤ ∑ x ∈ g i, (P_X x).toReal * (W x i).toReal

/-- Unfolding formula for `InformationTheory.IsMAPListEstimator`. -/
lemma isMAPListEstimator_def (P_X : PMF X) (l : ℕ) (W : X → PMF Z) (g : Z → Finset X) :
    IsMAPListEstimator P_X l W g = (IsListEstimator l g ∧ ∀ i : Z, ∀ L ∈ listCandidates X l,
      ∑ x ∈ L, (P_X x).toReal * (W x i).toReal ≤
        ∑ x ∈ g i, (P_X x).toReal * (W x i).toReal) := by rfl

/-- Characterization of `InformationTheory.IsMAPListEstimator` via cardinality-$l$ maximality. -/
@[simp, grind =] lemma isMAPListEstimator_iff {P_X : PMF X} {l : ℕ} {W : X → PMF Z}
    {g : Z → Finset X} :
    IsMAPListEstimator P_X l W g ↔ (∀ i : Z, (g i).card = l) ∧ ∀ i : Z, ∀ L : Finset X,
      L.card = l → ∑ x ∈ L, (P_X x).toReal * (W x i).toReal ≤
        ∑ x ∈ g i, (P_X x).toReal * (W x i).toReal := by simp [isMAPListEstimator_def]

/-- Existence of a MAP $l$-list estimator whenever $l \le |X|$. -/
theorem exists_isMAPListEstimator (P_X : PMF X) {l : ℕ} (hl : l ≤ Fintype.card X)
    (W : X → PMF Z) : ∃ g : Z → Finset X, IsMAPListEstimator P_X l W g := by
  have hmax : ∀ i : Z, ∃ L ∈ listCandidates X l, ∀ L' ∈ listCandidates X l,
      ∑ x ∈ L', (P_X x).toReal * (W x i).toReal ≤
        ∑ x ∈ L, (P_X x).toReal * (W x i).toReal := fun i ↦
    Finset.exists_max_image (listCandidates X l)
      (fun L ↦ ∑ x ∈ L, (P_X x).toReal * (W x i).toReal) (listCandidates_nonempty hl)
  choose g hg_mem hg_le using hmax
  exact ⟨g, by rw [isMAPListEstimator_def, isListEstimator_def]; exact ⟨hg_mem, hg_le⟩⟩

end ListCandidates

section ListPrivacy

private lemma sum_joint_toReal_eq_one {X Z : Type*} [Fintype X] [Fintype Z]
    (P_X : PMF X) (W : X → PMF Z) : ∑ i : Z, ∑ x : X, (P_X x).toReal * (W x i).toReal = 1 := by
  rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, (W _).sum_toReal_eq_one, mul_one]
  exact P_X.sum_toReal_eq_one

variable {X Z : Type*} [Fintype X] [Fintype Z]

/-- Probability $P(X \notin g(F(X)))$ that a list estimator $g : Z \to \mathrm{Finset}\,X$ fails
to include the true input $X$ under prior $P_X$ and channel $W$. -/
noncomputable def listEstErrorProb (P_X : PMF X) (W : X → PMF Z) (g : Z → Finset X) : ℝ := by
  classical
  exact ∑ i : Z, ∑ x : X, if x ∈ g i then 0 else (P_X x).toReal * (W x i).toReal

/-- Unfolding formula for `InformationTheory.listEstErrorProb` under `[DecidableEq X]`. -/
lemma listEstErrorProb_def [DecidableEq X] (P_X : PMF X) (W : X → PMF Z) (g : Z → Finset X) :
    listEstErrorProb P_X W g =
      ∑ i : Z, ∑ x : X, if x ∈ g i then 0 else (P_X x).toReal * (W x i).toReal := by
  unfold listEstErrorProb
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ g i <;> simp [hx]

/-- Complement identity: `listEstErrorProb P_X W g` equals
$1 - \sum_{i \in Z} \sum_{x \in g(i)} P_X(x)\,W(i \mid x)$. -/
theorem listEstErrorProb_eq_one_sub_sum (P_X : PMF X) (W : X → PMF Z) (g : Z → Finset X) :
    listEstErrorProb P_X W g = 1 - ∑ i : Z, ∑ x ∈ g i, (P_X x).toReal * (W x i).toReal := by
  classical
  have htot := sum_joint_toReal_eq_one P_X W
  have hsplit : (∑ i : Z, ∑ x ∈ g i, (P_X x).toReal * (W x i).toReal) +
      listEstErrorProb P_X W g = ∑ i : Z, ∑ x : X, (P_X x).toReal * (W x i).toReal := by
    rw [listEstErrorProb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmem : ∑ x ∈ g i, (P_X x).toReal * (W x i).toReal =
        ∑ x : X, if x ∈ g i then (P_X x).toReal * (W x i).toReal else 0 := by
      simp [Finset.sum_ite_mem]
    rw [hmem, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
  linarith

/-- List-estimation error probability is nonnegative. -/
theorem listEstErrorProb_nonneg (P_X : PMF X) (W : X → PMF Z) (g : Z → Finset X) :
    0 ≤ listEstErrorProb P_X W g := by
  classical
  rw [listEstErrorProb]; refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun x _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- List-estimation error probability is at most $1$. -/
theorem listEstErrorProb_le_one (P_X : PMF X) (W : X → PMF Z) (g : Z → Finset X) :
    listEstErrorProb P_X W g ≤ 1 := by
  rw [listEstErrorProb_eq_one_sub_sum]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ Finset.sum_nonneg fun x (_ : x ∈ g i) ↦
    mul_nonneg (ENNReal.toReal_nonneg (a := P_X x)) (ENNReal.toReal_nonneg (a := W x i))]

end ListPrivacy

/-- Under `IsCoupledQR`, $P(X_{\mathrm{rv}} \notin g(F_{\mathrm{rv}}))$ equals
`listEstErrorProb P_X W g`. -/
theorem IsCoupledQR.measureReal_notMem_eq_listEstErrorProb {Ω X Z : Type*}
    [MeasurableSpace Ω] [Fintype X] [Fintype Z] {P : Measure Ω} [IsFiniteMeasure P]
    {P_X : PMF X} {W : X → PMF Z} {X_rv : Ω → X} {F_rv : Ω → Z}
    (h : IsCoupledQR P P_X W X_rv F_rv) (g : Z → Finset X)
    (hX_meas : ∀ x : X, MeasurableSet {ω | X_rv ω = x})
    (hF_meas : ∀ i : Z, MeasurableSet {ω | F_rv ω = i}) :
    P.real {ω | X_rv ω ∉ g (F_rv ω)} = listEstErrorProb P_X W g := by
  classical
  have houter : {ω | X_rv ω ∉ g (F_rv ω)} =
      ⋃ i ∈ (Finset.univ : Finset Z), {ω | F_rv ω = i ∧ X_rv ω ∉ g i} := by ext ω; simp
  have houter_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset Z))
      (fun i : Z ↦ {ω | F_rv ω = i ∧ X_rv ω ∉ g i}) := fun _ _ _ _ hij ↦
    Set.disjoint_left.mpr fun _ hωi hωj ↦ hij (hωi.1.symm.trans hωj.1)
  have hinner_eq : ∀ i : Z, {ω | F_rv ω = i ∧ X_rv ω ∉ g i} =
      ⋃ x ∈ Finset.univ.filter (· ∉ g i), {ω | X_rv ω = x ∧ F_rv ω = i} := fun i ↦ by
    ext ω; simp [and_comm]
  have hinner_meas : ∀ i : Z, MeasurableSet {ω | F_rv ω = i ∧ X_rv ω ∉ g i} := fun i ↦ by
    rw [hinner_eq i]; exact Finset.measurableSet_biUnion _ fun x _ ↦ (hX_meas x).inter (hF_meas i)
  rw [houter, measureReal_biUnion_finset houter_disj (fun i _ ↦ hinner_meas i), listEstErrorProb]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner_disj : Set.PairwiseDisjoint (↑(Finset.univ.filter (· ∉ g i)))
      (fun x : X ↦ {ω | X_rv ω = x ∧ F_rv ω = i}) := fun _ _ _ _ hx ↦
    Set.disjoint_left.mpr fun _ hω₁ hω₂ ↦ hx (hω₁.1.symm.trans hω₂.1)
  rw [hinner_eq i,
    measureReal_biUnion_finset hinner_disj (fun x _ ↦ (hX_meas x).inter (hF_meas i)),
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ g i <;> simp [hx, h x i]

section ChannelAndListPrivacy

variable {X Z : Type*} [Fintype X] [Fintype Z]

/-- The $l$-list privacy $\pi_\rho^{(l)}(W)$ of a channel $W : X \to \mathrm{PMF}\,Z$, defined as
the minimum error probability over all $l$-list estimators $g : Z \to \mathcal{L}_l$. -/
noncomputable def channelListPrivacy (P_X : PMF X) (l : ℕ) (W : X → PMF Z) : ℝ :=
  sInf (listEstErrorProb P_X W '' {g : Z → Finset X | IsListEstimator l g})

/-- Unfolding formula for `InformationTheory.channelListPrivacy`. -/
lemma channelListPrivacy_def (P_X : PMF X) (l : ℕ) (W : X → PMF Z) :
    channelListPrivacy P_X l W =
      sInf (listEstErrorProb P_X W '' {g : Z → Finset X | IsListEstimator l g}) := by rfl

/-- Every $l$-list estimator upper-bounds `channelListPrivacy`. -/
theorem channelListPrivacy_le_listEstErrorProb (P_X : PMF X) {l : ℕ} (W : X → PMF Z)
    {g : Z → Finset X} (hg : IsListEstimator l g) :
    channelListPrivacy P_X l W ≤ listEstErrorProb P_X W g := by
  rw [channelListPrivacy_def]; refine csInf_le ⟨0, ?_⟩ ⟨g, hg, rfl⟩
  rintro _ ⟨g', _, rfl⟩; exact listEstErrorProb_nonneg P_X W g'

/-- Every MAP $l$-list estimator attains the minimum error probability
`channelListPrivacy P_X l W`. -/
theorem IsMAPListEstimator.listEstErrorProb_eq_channelListPrivacy {P_X : PMF X} {l : ℕ}
    {W : X → PMF Z} {g : Z → Finset X} (hg : IsMAPListEstimator P_X l W g) :
    listEstErrorProb P_X W g = channelListPrivacy P_X l W := by
  rw [isMAPListEstimator_def] at hg
  refine le_antisymm ?_ (channelListPrivacy_le_listEstErrorProb P_X W hg.1)
  rw [channelListPrivacy_def]; refine le_csInf ⟨listEstErrorProb P_X W g, g, hg.1, rfl⟩ ?_
  rintro _ ⟨g', hg', rfl⟩; change IsListEstimator l g' at hg'; rw [isListEstimator_def] at hg'
  rw [listEstErrorProb_eq_one_sub_sum, listEstErrorProb_eq_one_sub_sum]
  linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hg.2 i (g' i) (hg' i)]

/-- For $l \le |X|$, `1 - channelListPrivacy P_X l W` equals
$\sum_{i \in Z} \max_{L \in \mathcal{L}_l} \sum_{x \in L} P_X(x)\,W(i \mid x)$. -/
theorem one_sub_channelListPrivacy_eq_sum_sup' (P_X : PMF X) {l : ℕ}
    (hl : l ≤ Fintype.card X) (W : X → PMF Z) :
    1 - channelListPrivacy P_X l W =
      ∑ i : Z, (listCandidates X l).sup' (listCandidates_nonempty hl)
        (fun L ↦ ∑ x ∈ L, (P_X x).toReal * (W x i).toReal) := by
  obtain ⟨g, hg⟩ := exists_isMAPListEstimator P_X hl W
  rw [← hg.listEstErrorProb_eq_channelListPrivacy, listEstErrorProb_eq_one_sub_sum, sub_sub_cancel]
  rw [isMAPListEstimator_def, isListEstimator_def] at hg
  exact Finset.sum_congr rfl fun i _ ↦ le_antisymm
    (Finset.le_sup' (fun L ↦ ∑ x ∈ L, (P_X x).toReal * (W x i).toReal) (hg.1 i))
    (Finset.sup'_le (listCandidates_nonempty hl) _ (hg.2 i))

/-- List $\rho$-privacy $\pi^{(l)}(\rho)$, the supremum of `channelListPrivacy P_X l W` over all
$\rho$-recoverable channels $W : X \to \mathrm{PMF}\,Z$. -/
noncomputable def listRhoPrivacy (P_X : PMF X) (f : X → Z) (l : ℕ) (ρ : ℝ) : ℝ :=
  sSup (channelListPrivacy P_X l '' {W : X → PMF Z | IsRhoRecoverable f ρ W})

/-- Unfolding formula for `InformationTheory.listRhoPrivacy`. -/
lemma listRhoPrivacy_def (P_X : PMF X) (f : X → Z) (l : ℕ) (ρ : ℝ) :
    listRhoPrivacy P_X f l ρ =
      sSup (channelListPrivacy P_X l '' {W : X → PMF Z | IsRhoRecoverable f ρ W}) := by rfl

/-- Compactness attainment of list $\rho$-privacy: for $l \le |X|$ and $\rho \le 1$, there exists a
$\rho$-recoverable channel $W$ achieving `listRhoPrivacy P_X f l ρ`. -/
theorem exists_isRhoRecoverable_achieves_listRhoPrivacy (P_X : PMF X) (f : X → Z)
    {l : ℕ} (hl : l ≤ Fintype.card X) {ρ : ℝ} (hρ : ρ ≤ 1) :
    ∃ W : X → PMF Z, IsRhoRecoverable f ρ W ∧
      channelListPrivacy P_X l W = listRhoPrivacy P_X f l ρ := by
  let Φ : (X → Z → ℝ) → ℝ := fun M ↦
    1 - ∑ i : Z, (listCandidates X l).sup' (listCandidates_nonempty hl)
      (fun L ↦ ∑ x ∈ L, (P_X x).toReal * M x i)
  have hΦ_eq : ∀ W : X → PMF Z,
      channelListPrivacy P_X l W = Φ (channelEquivDiscreteMarkovKernel X Z W).1 := fun W ↦ by
    have h1 := one_sub_channelListPrivacy_eq_sum_sup' P_X hl W
    dsimp only [Φ]; simp_rw [channelEquivDiscreteMarkovKernel_apply]; linarith
  have hsup_cont : ∀ i : Z, Continuous (fun M : X → Z → ℝ ↦
      (listCandidates X l).sup' (listCandidates_nonempty hl)
        (fun L ↦ ∑ x ∈ L, (P_X x).toReal * M x i)) := fun i ↦
    Continuous.finset_sup'_apply (listCandidates_nonempty hl) fun L _ ↦ by fun_prop
  have hΦ_cont : Continuous Φ := by fun_prop
  let K : Set (X → Z → ℝ) := {M | IsDiscreteMarkovKernel M ∧ ∀ x : X, ρ ≤ M x (f x)}
  have hK_closed : IsClosed K := by
    have hK_eq : K = (⋂ (x : X) (i : Z), {M : X → Z → ℝ | 0 ≤ M x i}) ∩
        (⋂ x : X, {M : X → Z → ℝ | ∑ i : Z, M x i = 1}) ∩
        (⋂ x : X, {M : X → Z → ℝ | ρ ≤ M x (f x)}) := by ext M; simp [K, forall_and, and_assoc]
    rw [hK_eq]
    exact ((isClosed_iInter fun x ↦ isClosed_iInter fun i ↦
        isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_iInter fun x ↦ isClosed_eq (by fun_prop) continuous_const)).inter
      (isClosed_iInter fun x ↦ isClosed_le continuous_const (by fun_prop))
  have hK_compact : IsCompact K := IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : X ↦ isCompact_univ_pi fun _ : Z ↦ isCompact_Icc (a := (0 : ℝ))
      (b := 1)) hK_closed fun M hM x _ i _ ↦ (isDiscreteMarkovKernel_iff.mp hM.1 x).mem_Icc i
  have hK_nonempty : K.Nonempty :=
    ⟨(channelEquivDiscreteMarkovKernel X Z (detChannel f)).1,
      (channelEquivDiscreteMarkovKernel X Z (detChannel f)).2,
      isRhoRecoverable_iff_discreteMarkovKernel.mp (isRhoRecoverable_detChannel f hρ)⟩
  have hsymm : ∀ M (hMK : M ∈ K),
      let WM := (channelEquivDiscreteMarkovKernel X Z).symm ⟨M, hMK.1⟩
      IsRhoRecoverable f ρ WM ∧ channelListPrivacy P_X l WM = Φ M := fun M hMK ↦ by
    dsimp only
    have hmat : (channelEquivDiscreteMarkovKernel X Z
        ((channelEquivDiscreteMarkovKernel X Z).symm ⟨M, hMK.1⟩)).1 = M :=
      congr_arg Subtype.val ((channelEquivDiscreteMarkovKernel X Z).apply_symm_apply ⟨M, hMK.1⟩)
    exact ⟨by rw [isRhoRecoverable_iff_discreteMarkovKernel, hmat]; exact hMK.2,
      by rw [hΦ_eq, hmat]⟩
  obtain ⟨M₀, hM₀K, hM₀_max⟩ := hK_compact.exists_isMaxOn hK_nonempty hΦ_cont.continuousOn
  have himg : channelListPrivacy P_X l '' {W : X → PMF Z | IsRhoRecoverable f ρ W} = Φ '' K := by
    ext y; constructor
    · rintro ⟨W, hW, rfl⟩
      exact ⟨(channelEquivDiscreteMarkovKernel X Z W).1,
        ⟨(channelEquivDiscreteMarkovKernel X Z W).2,
          isRhoRecoverable_iff_discreteMarkovKernel.mp hW⟩, (hΦ_eq W).symm⟩
    · rintro ⟨M, hMK, rfl⟩
      exact ⟨(channelEquivDiscreteMarkovKernel X Z).symm ⟨M, hMK.1⟩,
        (hsymm M hMK).1, (hsymm M hMK).2⟩
  refine ⟨(channelEquivDiscreteMarkovKernel X Z).symm ⟨M₀, hM₀K.1⟩, (hsymm M₀ hM₀K).1, ?_⟩
  rw [listRhoPrivacy_def, himg, (hsymm M₀ hM₀K).2]
  refine le_antisymm (le_csSup (hK_compact.image hΦ_cont).bddAbove ⟨M₀, hM₀K, rfl⟩)
    (csSup_le (hK_nonempty.image Φ) ?_)
  rintro _ ⟨M, hMK, rfl⟩; exact isMaxOn_iff.mp hM₀_max M hMK

private lemma bddAbove_channelListPrivacy_image (P_X : PMF X) {l : ℕ}
    (hl : l ≤ Fintype.card X) (S : Set (X → PMF Z)) :
    BddAbove (channelListPrivacy P_X l '' S) := by
  refine ⟨1, ?_⟩; rintro _ ⟨W, _, rfl⟩; obtain ⟨g, hg⟩ := exists_isMAPListEstimator P_X hl W
  rw [← hg.listEstErrorProb_eq_channelListPrivacy]; exact listEstErrorProb_le_one P_X W g

/-- Every $\rho$-recoverable channel has list privacy at most `listRhoPrivacy P_X f l ρ` when
$l \le |X|$. -/
theorem le_listRhoPrivacy_of_isRhoRecoverable (P_X : PMF X) {f : X → Z} {l : ℕ}
    (hl : l ≤ Fintype.card X) {ρ : ℝ} {W : X → PMF Z} (hW : IsRhoRecoverable f ρ W) :
    channelListPrivacy P_X l W ≤ listRhoPrivacy P_X f l ρ := by
  rw [listRhoPrivacy_def]; exact le_csSup (bddAbove_channelListPrivacy_image P_X hl _) ⟨W, hW, rfl⟩

/-- Upper-bound characterization of `listRhoPrivacy` when $l \le |X|$ and $\rho \le 1$. -/
theorem listRhoPrivacy_le_iff (P_X : PMF X) (f : X → Z) {l : ℕ}
    (hl : l ≤ Fintype.card X) {ρ : ℝ} (hρ : ρ ≤ 1) {c : ℝ} :
    listRhoPrivacy P_X f l ρ ≤ c ↔
      ∀ W : X → PMF Z, IsRhoRecoverable f ρ W → channelListPrivacy P_X l W ≤ c := by
  refine ⟨fun hc W hW ↦ (le_listRhoPrivacy_of_isRhoRecoverable P_X hl hW).trans hc, fun hc ↦ ?_⟩
  rw [listRhoPrivacy_def]
  refine csSup_le ⟨channelListPrivacy P_X l (detChannel f), detChannel f,
    isRhoRecoverable_detChannel f hρ, rfl⟩ ?_
  rintro _ ⟨W, hW, rfl⟩; exact hc W hW

/-- Data $\rho$-privacy $\pi(\rho)$, defined as list $\rho$-privacy of list size $l = 1$. -/
noncomputable def dataRhoPrivacy (P_X : PMF X) (f : X → Z) (ρ : ℝ) : ℝ := listRhoPrivacy P_X f 1 ρ

/-- Unfolding formula for `InformationTheory.dataRhoPrivacy`. -/
lemma dataRhoPrivacy_def (P_X : PMF X) (f : X → Z) (ρ : ℝ) :
    dataRhoPrivacy P_X f ρ = listRhoPrivacy P_X f 1 ρ := by rfl

/-- At list size $l = 1$, `listRhoPrivacy` coincides with `dataRhoPrivacy`. -/
@[simp] lemma listRhoPrivacy_one_listSize_eq_dataRhoPrivacy (P_X : PMF X) (f : X → Z) (ρ : ℝ) :
    listRhoPrivacy P_X f 1 ρ = dataRhoPrivacy P_X f ρ := by rfl

/-- Antitonicity of `channelListPrivacy` in the list size $l$. -/
theorem channelListPrivacy_antitone_listSize (P_X : PMF X) {l₁ l₂ : ℕ}
    (hl₁₂ : l₁ ≤ l₂) (hl₂ : l₂ ≤ Fintype.card X) (W : X → PMF Z) :
    channelListPrivacy P_X l₂ W ≤ channelListPrivacy P_X l₁ W := by
  classical
  have hl₁ : l₁ ≤ Fintype.card X := hl₁₂.trans hl₂
  have h1 := one_sub_channelListPrivacy_eq_sum_sup' P_X hl₁ W
  have h2 := one_sub_channelListPrivacy_eq_sum_sup' P_X hl₂ W
  suffices hsup : ∑ i : Z, (listCandidates X l₁).sup' (listCandidates_nonempty hl₁)
        (fun L ↦ ∑ x ∈ L, (P_X x).toReal * (W x i).toReal) ≤
      ∑ i : Z, (listCandidates X l₂).sup' (listCandidates_nonempty hl₂)
        (fun L ↦ ∑ x ∈ L, (P_X x).toReal * (W x i).toReal) by linarith
  refine Finset.sum_le_sum fun i _ ↦ Finset.sup'_le (listCandidates_nonempty hl₁) _ fun L₁ hL₁ ↦ ?_
  rw [mem_listCandidates_iff] at hL₁
  obtain ⟨L₂, hL₁₂, hL₂_card⟩ := Finset.exists_superset_card_eq (hL₁ ▸ hl₁₂) hl₂
  exact (Finset.sum_le_sum_of_subset_of_nonneg hL₁₂ fun _ _ _ ↦
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans
    (Finset.le_sup' (fun L ↦ ∑ x ∈ L, (P_X x).toReal * (W x i).toReal)
      (mem_listCandidates_iff.mpr hL₂_card))

/-- Antitonicity of `listRhoPrivacy` in the list size $l$: for $l_1 \le l_2 \le |X|$ and
$\rho \le 1$, $\pi^{(l_2)}(\rho) \le \pi^{(l_1)}(\rho)$. -/
theorem listRhoPrivacy_antitone_listSize (P_X : PMF X) (f : X → Z) {l₁ l₂ : ℕ}
    (hl₁₂ : l₁ ≤ l₂) (hl₂ : l₂ ≤ Fintype.card X) {ρ : ℝ} (hρ : ρ ≤ 1) :
    listRhoPrivacy P_X f l₂ ρ ≤ listRhoPrivacy P_X f l₁ ρ := by
  rw [listRhoPrivacy_def]
  refine csSup_le ⟨channelListPrivacy P_X l₂ (detChannel f), detChannel f,
    isRhoRecoverable_detChannel f hρ, rfl⟩ ?_
  rintro _ ⟨W, hW, rfl⟩
  exact (channelListPrivacy_antitone_listSize P_X hl₁₂ hl₂ W).trans
    (le_listRhoPrivacy_of_isRhoRecoverable P_X (hl₁₂.trans hl₂) hW)

/-- List $\rho$-privacy is bounded above by data $\rho$-privacy $\pi(\rho) = \pi^{(1)}(\rho)$
whenever $1 \le l \le |X|$ and $\rho \le 1$. -/
theorem listRhoPrivacy_le_dataRhoPrivacy (P_X : PMF X) (f : X → Z) {l : ℕ}
    (hl₁ : 1 ≤ l) (hl : l ≤ Fintype.card X) {ρ : ℝ} (hρ : ρ ≤ 1) :
    listRhoPrivacy P_X f l ρ ≤ dataRhoPrivacy P_X f ρ := by
  rw [dataRhoPrivacy_def]; exact listRhoPrivacy_antitone_listSize P_X f hl₁ hl hρ

/-- Antitonicity of `listRhoPrivacy` in the recoverability parameter $\rho$. -/
theorem listRhoPrivacy_antitone_rho (P_X : PMF X) (f : X → Z) {l : ℕ} {ρ₁ ρ₂ : ℝ}
    (hρ₁₂ : ρ₁ ≤ ρ₂) (hρ₂ : ρ₂ ≤ 1) (hl : l ≤ Fintype.card X) :
    listRhoPrivacy P_X f l ρ₂ ≤ listRhoPrivacy P_X f l ρ₁ := by
  rw [listRhoPrivacy_def]
  refine csSup_le ⟨channelListPrivacy P_X l (detChannel f), detChannel f,
    isRhoRecoverable_detChannel f hρ₂, rfl⟩ ?_
  rintro _ ⟨W, hW, rfl⟩; exact le_listRhoPrivacy_of_isRhoRecoverable P_X hl (hW.mono hρ₁₂)

end ChannelAndListPrivacy

section MarkovChains

variable {Ω A B C : Type*} [MeasurableSpace Ω]

/-- Three discrete random variables $(U, V, Y)$ on $(\Omega, P)$ form a Markov chain $U - V - Y$
if $P(U = a, V = b, Y = c)\,P(V = b) = P(U = a, V = b)\,P(V = b, Y = c)$ for all $(a, b, c)$. -/
def IsDiscreteMarkovChain (P : Measure Ω) (U : Ω → A) (V : Ω → B) (Y : Ω → C) : Prop :=
  ∀ a b c, P.real {ω | U ω = a ∧ V ω = b ∧ Y ω = c} * P.real {ω | V ω = b} =
    P.real {ω | U ω = a ∧ V ω = b} * P.real {ω | V ω = b ∧ Y ω = c}

/-- Unfolding formula for `InformationTheory.IsDiscreteMarkovChain`. -/
lemma isDiscreteMarkovChain_def (P : Measure Ω) (U : Ω → A) (V : Ω → B) (Y : Ω → C) :
    IsDiscreteMarkovChain P U V Y = ∀ a b c,
      P.real {ω | U ω = a ∧ V ω = b ∧ Y ω = c} * P.real {ω | V ω = b} =
        P.real {ω | U ω = a ∧ V ω = b} * P.real {ω | V ω = b ∧ Y ω = c} := by rfl

/-- Pointwise conditional-independence characterization of `IsDiscreteMarkovChain`. -/
@[simp, grind =] lemma isDiscreteMarkovChain_iff {P : Measure Ω} {U : Ω → A} {V : Ω → B}
    {Y : Ω → C} : IsDiscreteMarkovChain P U V Y ↔ ∀ a b c,
      P.real {ω | U ω = a ∧ V ω = b ∧ Y ω = c} * P.real {ω | V ω = b} =
        P.real {ω | U ω = a ∧ V ω = b} * P.real {ω | V ω = b ∧ Y ω = c} := by rfl

/-- Symmetry of discrete Markov chains: if $U - V - Y$ holds, then $Y - V - U$ holds. -/
theorem IsDiscreteMarkovChain.symm {P : Measure Ω} {U : Ω → A} {V : Ω → B} {Y : Ω → C}
    (h : IsDiscreteMarkovChain P U V Y) : IsDiscreteMarkovChain P Y V U := by
  rw [isDiscreteMarkovChain_iff] at h ⊢; intro c b a
  have h1 : {ω | Y ω = c ∧ V ω = b ∧ U ω = a} = {ω | U ω = a ∧ V ω = b ∧ Y ω = c} := by
    ext; simp only [Set.mem_ofPred_eq]; tauto
  have h2 : {ω | Y ω = c ∧ V ω = b} = {ω | V ω = b ∧ Y ω = c} := by ext; simp [and_comm]
  have h3 : {ω | V ω = b ∧ U ω = a} = {ω | U ω = a ∧ V ω = b} := by ext; simp [and_comm]
  rw [h1, h2, h3, h a b c, mul_comm]

end MarkovChains

section AddNoiseQR

/-- A channel $W : X \to \mathrm{PMF}\,Z$ is an add-noise mechanism with respect to $f : X \to Z$
if $f(x_1) = f(x_2)$ implies $W(x_1) = W(x_2)$. -/
def IsAddNoiseChannel {X Z : Type*} (f : X → Z) (W : X → PMF Z) : Prop :=
  ∀ ⦃x₁ x₂ : X⦄, f x₁ = f x₂ → W x₁ = W x₂

/-- Unfolding formula for `InformationTheory.IsAddNoiseChannel`. -/
lemma isAddNoiseChannel_def {X Z : Type*} (f : X → Z) (W : X → PMF Z) :
    IsAddNoiseChannel f W = ∀ ⦃x₁ x₂ : X⦄, f x₁ = f x₂ → W x₁ = W x₂ := by rfl

/-- Characterization of `InformationTheory.IsAddNoiseChannel` by fiberwise constancy. -/
@[simp, grind =] lemma isAddNoiseChannel_iff {X Z : Type*} {f : X → Z} {W : X → PMF Z} :
    IsAddNoiseChannel f W ↔ ∀ ⦃x₁ x₂ : X⦄, f x₁ = f x₂ → W x₁ = W x₂ := by rfl

/-- On nonempty $Z$, `IsAddNoiseChannel f W` holds iff $W$ factors through $f$. -/
theorem isAddNoiseChannel_iff_exists_factor {X Z : Type*} [Nonempty Z]
    {f : X → Z} {W : X → PMF Z} :
    IsAddNoiseChannel f W ↔ ∃ V : Z → PMF Z, ∀ x, W x = V (f x) := by
  refine ⟨fun hW ↦ ?_, fun ⟨V, hV⟩ _ _ hf ↦ by rw [hV, hV, hf]⟩
  classical
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  refine ⟨fun i ↦ if h : ∃ x : X, f x = i then W (Classical.choose h) else PMF.pure z₀, fun x ↦ ?_⟩
  have hx : ∃ x' : X, f x' = f x := ⟨x, rfl⟩
  simp only [hx, ↓reduceDIte]; exact hW (Classical.choose_spec hx).symm

/-- Addition modulo $k$ on $\mathrm{Fin}\,k$. -/
def addModFin {k : ℕ} [NeZero k] (a b : Fin k) : Fin k :=
  ⟨(a.1 + b.1) % k, Nat.mod_lt _ (NeZero.pos k)⟩

/-- Unfolding formula for `InformationTheory.addModFin`. -/
lemma addModFin_def {k : ℕ} [NeZero k] (a b : Fin k) :
    addModFin a b = ⟨(a.1 + b.1) % k, Nat.mod_lt _ (NeZero.pos k)⟩ := by rfl

/-- Underlying natural-number value of `addModFin a b`. -/
@[simp] lemma val_addModFin {k : ℕ} [NeZero k] (a b : Fin k) :
    (addModFin a b).1 = (a.1 + b.1) % k := by rfl

private def subModFin {k : ℕ} [NeZero k] (c a : Fin k) : Fin k :=
  ⟨(c.1 + k - a.1) % k, Nat.mod_lt _ (NeZero.pos k)⟩

private lemma addModFin_subModFin {k : ℕ} [NeZero k] (a c : Fin k) :
    addModFin a (subModFin c a) = c := by
  ext; simp only [val_addModFin, subModFin, Nat.add_mod_mod]
  have heq : a.1 + (c.1 + k - a.1) = c.1 + k := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt c.2]

private lemma subModFin_addModFin {k : ℕ} [NeZero k] (a b : Fin k) :
    subModFin (addModFin a b) a = b := by
  ext; simp only [subModFin, val_addModFin]
  by_cases hlt : a.1 + b.1 < k
  · rw [Nat.mod_eq_of_lt hlt]
    have heq : a.1 + b.1 + k - a.1 = b.1 + k := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt b.2]
  · have hge : k ≤ a.1 + b.1 := Nat.le_of_not_lt hlt
    have hlt2 : a.1 + b.1 - k < k := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
    have heq : a.1 + b.1 - k + k - a.1 = b.1 := by omega
    rw [heq, Nat.mod_eq_of_lt b.2]

private lemma addModFin_eq_iff {k : ℕ} [NeZero k] {a b c : Fin k} :
    addModFin a b = c ↔ b = subModFin c a :=
  ⟨fun h ↦ by rw [← h, subModFin_addModFin], fun h ↦ by rw [h, addModFin_subModFin]⟩

private lemma subModFin_eq_iff {k : ℕ} [NeZero k] {c a b : Fin k} :
    subModFin c a = b ↔ c = addModFin a b :=
  ⟨fun h ↦ by rw [← h, addModFin_subModFin], fun h ↦ by rw [h, subModFin_addModFin]⟩

/-- Modular translation `b ↦ addModFin a b` on $\mathrm{Fin}\,k$ is bijective for every $a$. -/
theorem addModFin_right_bijective {k : ℕ} [NeZero k] (a : Fin k) :
    Function.Bijective (addModFin a) :=
  ⟨fun b₁ _ h ↦ by rw [← subModFin_addModFin a b₁, h, subModFin_addModFin],
    fun c ↦ ⟨subModFin c a, addModFin_subModFin a c⟩⟩

/-- If $(N_{\mathrm{rv}}, f \circ X_{\mathrm{rv}}, X_{\mathrm{rv}})$ forms a discrete Markov chain,
then $(X_{\mathrm{rv}}, f \circ X_{\mathrm{rv}}, \omega \mapsto f(X_{\mathrm{rv}}(\omega)) +
N_{\mathrm{rv}}(\omega) \bmod k)$ also forms a discrete Markov chain. -/
theorem IsDiscreteMarkovChain.addModFin_of_noise {Ω X : Type*} [MeasurableSpace Ω]
    {k : ℕ} [NeZero k] {P : Measure Ω} {f : X → Fin k} {X_rv : Ω → X} {N_rv : Ω → Fin k}
    (hMC : IsDiscreteMarkovChain P N_rv (f ∘ X_rv) X_rv) :
    IsDiscreteMarkovChain P X_rv (f ∘ X_rv) (fun ω ↦ addModFin (f (X_rv ω)) (N_rv ω)) := by
  rw [isDiscreteMarkovChain_iff] at hMC ⊢; intro x i j
  let n := subModFin j i
  have h1 : {ω | X_rv ω = x ∧ (f ∘ X_rv) ω = i ∧ addModFin (f (X_rv ω)) (N_rv ω) = j} =
      {ω | N_rv ω = n ∧ (f ∘ X_rv) ω = i ∧ X_rv ω = x} := by
    ext ω; simp only [Set.mem_ofPred_eq, Function.comp_apply]
    exact ⟨fun ⟨hx, hfx, hadd⟩ ↦ ⟨by rwa [hfx, addModFin_eq_iff] at hadd, hfx, hx⟩,
      fun ⟨hn, hfx, hx⟩ ↦ ⟨hx, hfx, by rwa [hfx, addModFin_eq_iff]⟩⟩
  have h2 : {ω | X_rv ω = x ∧ (f ∘ X_rv) ω = i} = {ω | (f ∘ X_rv) ω = i ∧ X_rv ω = x} := by
    ext ω; simp only [Set.mem_ofPred_eq]; tauto
  have h3 : {ω | (f ∘ X_rv) ω = i ∧ addModFin (f (X_rv ω)) (N_rv ω) = j} =
      {ω | N_rv ω = n ∧ (f ∘ X_rv) ω = i} := by
    ext ω; simp only [Set.mem_ofPred_eq, Function.comp_apply]
    exact ⟨fun ⟨hfx, hadd⟩ ↦ ⟨by rwa [hfx, addModFin_eq_iff] at hadd, hfx⟩,
      fun ⟨hn, hfx⟩ ↦ ⟨hfx, by rwa [hfx, addModFin_eq_iff]⟩⟩
  rw [h1, h2, h3, hMC n i x, mul_comm]

/-- On a finite measure space with finite $X$, measurable $X_{\mathrm{rv}}$ and $N_{\mathrm{rv}}$,
and $X_{\mathrm{rv}}$ distributed according to a positive prior $P_X$, an add-noise response
$F_{\mathrm{rv}} = f(X_{\mathrm{rv}}) + N_{\mathrm{rv}} \bmod k$ with Markov chain
$(N_{\mathrm{rv}}, f \circ X_{\mathrm{rv}}, X_{\mathrm{rv}})$ induces an add-noise channel
$W : X \to \mathrm{PMF}(\mathrm{Fin}\,k)$ satisfying `IsCoupledQR P P_X W X_rv F_rv`. -/
theorem exists_isAddNoiseChannel_of_isDiscreteMarkovChain {Ω X : Type*}
    [MeasurableSpace Ω] [Finite X] {k : ℕ} [NeZero k] (P : Measure Ω) [IsFiniteMeasure P]
    (P_X : PMF X) (f : X → Fin k) (X_rv : Ω → X) (N_rv F_rv : Ω → Fin k)
    (hMC : IsDiscreteMarkovChain P N_rv (f ∘ X_rv) X_rv)
    (hX_meas : ∀ x : X, MeasurableSet {ω | X_rv ω = x})
    (hN_meas : ∀ n : Fin k, MeasurableSet {ω | N_rv ω = n})
    (hX_law : ∀ x : X, P.real {ω | X_rv ω = x} = (P_X x).toReal)
    (hP_pos : ∀ x : X, 0 < (P_X x).toReal)
    (hF : ∀ ω : Ω, F_rv ω = addModFin (f (X_rv ω)) (N_rv ω)) :
    ∃ W : X → PMF (Fin k), IsAddNoiseChannel f W ∧ IsCoupledQR P P_X W X_rv F_rv := by
  cases nonempty_fintype X
  rcases (funext hF : F_rv = fun ω ↦ addModFin (f (X_rv ω)) (N_rv ω)) with rfl
  have hMC' := isDiscreteMarkovChain_iff.mp hMC.addModFin_of_noise
  have hf_meas : ∀ i : Fin k, MeasurableSet {ω | f (X_rv ω) = i} := fun i ↦ by
    have hset : {ω | f (X_rv ω) = i} =
        ⋃ x ∈ Finset.univ.filter (fun x : X ↦ f x = i), {ω | X_rv ω = x} := by ext ω; simp
    rw [hset]; exact Finset.measurableSet_biUnion _ fun x _ ↦ hX_meas x
  have hfF_meas : ∀ i j : Fin k,
      MeasurableSet {ω | f (X_rv ω) = i ∧ addModFin (f (X_rv ω)) (N_rv ω) = j} := fun i j ↦ by
    have hset : {ω | f (X_rv ω) = i ∧ addModFin (f (X_rv ω)) (N_rv ω) = j} =
        {ω | f (X_rv ω) = i} ∩ {ω | N_rv ω = subModFin j i} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact ⟨fun ⟨hfi, hadd⟩ ↦ ⟨hfi, by rwa [hfi, addModFin_eq_iff] at hadd⟩,
        fun ⟨hfi, hn⟩ ↦ ⟨hfi, by rwa [hfi, addModFin_eq_iff]⟩⟩
    rw [hset]; exact (hf_meas i).inter (hN_meas _)
  have hf_pos : ∀ x : X, 0 < P.real {ω | f (X_rv ω) = f x} := fun x ↦
    (hP_pos x).trans_le ((hX_law x) ▸ measureReal_mono fun _ hω ↦ congr_arg f hω)
  let M : X → Fin k → ℝ := fun x j ↦
    P.real {ω | f (X_rv ω) = f x ∧ addModFin (f (X_rv ω)) (N_rv ω) = j} /
      P.real {ω | f (X_rv ω) = f x}
  have hM_kernel : IsDiscreteMarkovKernel M := by
    rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun x _ ↦ div_nonneg measureReal_nonneg (hf_pos x).le, fun x ↦ ?_⟩
    have hpart : {ω | f (X_rv ω) = f x} = ⋃ j ∈ (Finset.univ : Finset (Fin k)),
        {ω | f (X_rv ω) = f x ∧ addModFin (f (X_rv ω)) (N_rv ω) = j} := by ext ω; simp
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k)))
        (fun j : Fin k ↦ {ω | f (X_rv ω) = f x ∧ addModFin (f (X_rv ω)) (N_rv ω) = j}) :=
      fun _ _ _ _ hj ↦ Set.disjoint_left.mpr fun _ hω₁ hω₂ ↦ hj (hω₁.2.symm.trans hω₂.2)
    have hsum_num : ∑ j : Fin k,
        P.real {ω | f (X_rv ω) = f x ∧ addModFin (f (X_rv ω)) (N_rv ω) = j} =
        P.real {ω | f (X_rv ω) = f x} := by
      conv_rhs => rw [hpart, measureReal_biUnion_finset hdisj (fun j _ ↦ hfF_meas (f x) j)]
    dsimp only [M]; rw [← Finset.sum_div, hsum_num, div_self (hf_pos x).ne']
  let W : X → PMF (Fin k) := (channelEquivDiscreteMarkovKernel X (Fin k)).symm ⟨M, hM_kernel⟩
  have hW_mat : ∀ x j, (W x j).toReal = M x j := fun x j ↦
    congr_fun (congr_fun (congr_arg Subtype.val
      ((channelEquivDiscreteMarkovKernel X (Fin k)).apply_symm_apply ⟨M, hM_kernel⟩)) x) j
  refine ⟨W, isAddNoiseChannel_iff.mpr fun x₁ x₂ hf ↦ ?_, isCoupledQR_iff.mpr fun x j ↦ ?_⟩
  · ext j
    rw [← ENNReal.ofReal_toReal ((W x₁).apply_ne_top j),
      ← ENNReal.ofReal_toReal ((W x₂).apply_ne_top j), hW_mat, hW_mat]
    dsimp only [M]; rw [hf]
  · have hchain := hMC' x (f x) j
    simp only [Function.comp_apply] at hchain
    have hset1 : {ω | X_rv ω = x ∧ f (X_rv ω) = f x ∧
        addModFin (f (X_rv ω)) (N_rv ω) = j} =
        {ω | X_rv ω = x ∧ addModFin (f (X_rv ω)) (N_rv ω) = j} := by ext ω; simp +contextual
    have hset2 : {ω | X_rv ω = x ∧ f (X_rv ω) = f x} = {ω | X_rv ω = x} := by
      ext ω; simp +contextual
    rw [hset1, hset2] at hchain; rw [hW_mat, ← hX_law x]; dsimp only [M]
    rw [mul_div_assoc', ← hchain, mul_div_cancel_right₀ _ (hf_pos x).ne']

/-- On a finite space $X$ with measurable singletons, every add-noise channel
$W : X \to \mathrm{PMF}(\mathrm{Fin}\,k)$ admits a probability-measure realization on
$X \times \mathrm{Fin}\,k$ with $(X_{\mathrm{rv}}, N_{\mathrm{rv}}, F_{\mathrm{rv}})$ satisfying
`IsDiscreteMarkovChain P N_rv (f ∘ X_rv) X_rv`, `IsDiscreteMarkovChain P X_rv (f ∘ X_rv) F_rv`,
$F_{\mathrm{rv}} = f(X_{\mathrm{rv}}) + N_{\mathrm{rv}} \bmod k$, and
`IsCoupledQR P P_X W X_rv F_rv`. -/
theorem IsAddNoiseChannel.exists_coupled_addModFin_realization {X : Type*} [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {k : ℕ} [NeZero k]
    (P_X : PMF X) {f : X → Fin k} {W : X → PMF (Fin k)} (hW : IsAddNoiseChannel f W) :
    ∃ (P : Measure (X × Fin k)) (_ : IsProbabilityMeasure P)
      (X_rv : X × Fin k → X) (N_rv F_rv : X × Fin k → Fin k),
      IsDiscreteMarkovChain P N_rv (f ∘ X_rv) X_rv ∧
      IsDiscreteMarkovChain P X_rv (f ∘ X_rv) F_rv ∧
      (∀ ω, F_rv ω = addModFin (f (X_rv ω)) (N_rv ω)) ∧
      IsCoupledQR P P_X W X_rv F_rv := by
  cases nonempty_fintype X; classical
  obtain ⟨V, hV⟩ := (isAddNoiseChannel_iff_exists_factor (f := f) (W := W)).mp hW
  let P : Measure (X × Fin k) := (jointPMF P_X W).toMeasure
  let N_rv : X × Fin k → Fin k := fun ω ↦ subModFin ω.2 (f ω.1)
  have hcoupled : IsCoupledQR P P_X W Prod.fst Prod.snd := isCoupledQR_jointPMF_toMeasure P_X W
  have hsingle : ∀ p : X × Fin k, P.real {p} = (P_X p.1).toReal * (W p.1 p.2).toReal := fun p ↦ by
    have hset : ({p} : Set (X × Fin k)) = {ω | ω.1 = p.1 ∧ ω.2 = p.2} := by
      rcases p with ⟨x, j⟩; ext ⟨a, b⟩; simp
    rw [hset]; exact hcoupled p.1 p.2
  have hreal : ∀ B : Set (X × Fin k), P.real B =
      ∑ x' : X, ∑ j' : Fin k, if (x', j') ∈ B then (P_X x').toReal * (V (f x') j').toReal else 0 :=
    fun B ↦ by
      rw [measureReal_eq_sum_singleton P B, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
      by_cases hB : (x', j') ∈ B <;> simp [hB, hsingle (x', j'), hV x']
  have hMC_noise : IsDiscreteMarkovChain P N_rv (f ∘ Prod.fst) Prod.fst := by
    rw [isDiscreteMarkovChain_iff]; intro n i x
    have h_fi : P.real {ω : X × Fin k | (f ∘ Prod.fst) ω = i} =
        ∑ x' : X, if f x' = i then (P_X x').toReal else 0 := by
      rw [hreal]; refine Finset.sum_congr rfl fun x' _ ↦ ?_
      by_cases hi : f x' = i <;> simp [hi, ← Finset.mul_sum, (V i).sum_toReal_eq_one]
    have h_nfi : P.real {ω : X × Fin k | N_rv ω = n ∧ (f ∘ Prod.fst) ω = i} =
        (∑ x' : X, if f x' = i then (P_X x').toReal else 0) * (V i (addModFin i n)).toReal := by
      rw [hreal, Finset.sum_mul]; refine Finset.sum_congr rfl fun x' _ ↦ ?_
      by_cases hi : f x' = i <;> simp [hi, N_rv, subModFin_eq_iff]
    have h_tr : P.real {ω : X × Fin k | N_rv ω = n ∧ (f ∘ Prod.fst) ω = i ∧ ω.1 = x} =
        if f x = i then (P_X x).toReal * (V i (addModFin i n)).toReal else 0 := by
      rw [hreal, Finset.sum_eq_single x]
      · by_cases hfx : f x = i <;> simp [hfx, N_rv, subModFin_eq_iff]
      · intro x' _ hx'; simp [hx']
      · intro hx; exact (hx (Finset.mem_univ x)).elim
    have h_pr : P.real {ω : X × Fin k | (f ∘ Prod.fst) ω = i ∧ ω.1 = x} =
        if f x = i then (P_X x).toReal else 0 := by
      rw [hreal, Finset.sum_eq_single x]
      · by_cases hfx : f x = i <;> simp [hfx, ← Finset.mul_sum, (V i).sum_toReal_eq_one]
      · intro x' _ hx'; simp [hx']
      · intro hx; exact (hx (Finset.mem_univ x)).elim
    rw [h_tr, h_fi, h_nfi, h_pr]
    by_cases hfx : f x = i <;> simp [hfx]
    ring
  have hF_add : ∀ ω : X × Fin k, ω.2 = addModFin (f ω.1) (N_rv ω) := fun ω ↦
    (addModFin_subModFin (f ω.1) ω.2).symm
  have hMC_resp : IsDiscreteMarkovChain P Prod.fst (f ∘ Prod.fst) Prod.snd := by
    have hF_fun : (Prod.snd : X × Fin k → Fin k) = fun ω ↦ addModFin (f ω.1) (N_rv ω) :=
      funext hF_add
    rw [hF_fun]; exact hMC_noise.addModFin_of_noise
  exact ⟨P, inferInstance, Prod.fst, N_rv, Prod.snd, hMC_noise, hMC_resp, hF_add, hcoupled⟩

end AddNoiseQR

end Papers.arxiv_2307_05828
