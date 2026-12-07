module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu,
   "Observer-Quotient Security: Composable Leakage Bounds for Hidden State Continuations",
   arXiv:2607.03610 (v1), https://arxiv.org/abs/2607.03610. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03610.ControlInterpretation
public import Papers.arxiv_2607_03610.LTISensorTemplate
public import Papers.arxiv_2607_03610.QuotientDynamics

import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Observer-Quotient Security: Concrete Instantiations and Case Studies

Concrete instantiations and case studies for `main.tex`
(`arXiv:2607.03610v1`):

1. **Refinement monotonicity**: `observerDist_mono`, `obsEquiv_anti`, `epsObsEquiv_anti`.
2. **IND-style bit encryption**: `uniformBoolMeasure`, `indBitCipherObserver`,
   `indBitRefreshKernel`, `indBitEncExperiment`, `indBitEnc_isOQSGSecure`.
3. **LTI sensor security**: `ltiA`, `ltiE2`, `ltiSensorObserver`, `ltiNominalKernel`,
   `ltiAttackedKernel`, `ltiSensorSec_isOQSGSecure`.
4. **Hidden counter with delayed leakage**: `counterStep`, `counterPi0`, `counterPi1`, and
   delayed separation `counter_delayed_separation`.
5. **Side-channel-aware encryption**: `sidePiCt`, `sidePiCtTime`, `sideCt_zero_and_sideCtTime_one`,
   and `sideEnc_refinement_invalidates_security`.
6. **Telemetry design in a controlled plant**: `plantA`, `plantC0`, `plantC1`,
   `plant_hidden_drives_safety`, and `plant_telemetry_compatibility_and_detection`.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2607_03610

universe u v

/-! ### Observer Refinement Monotonicity and Deterministic Trace Helpers -/

section RefinementAndHelpers

variable {X : Type u} [MeasurableSpace X]

/-- Enlarging an observer class `Pi ⊆ Pi'` cannot decrease the observer pseudometric. -/
theorem observerDist_mono {Pi Pi' : Set (ObserverChannel.{u, v} X)} (hsub : Pi ⊆ Pi')
    (x x' : X) : observerDist Pi x x' ≤ observerDist Pi' x x' := by
  rw [observerDist_def]
  refine Real.sSup_le ?_ (observerDist_nonneg Pi' x x')
  rintro _ ⟨π, -, rfl⟩
  rw [observerDist_def]
  refine le_csSup ⟨1, ?_⟩ ⟨⟨π.1, hsub π.2⟩, Set.mem_univ _, rfl⟩
  rintro _ ⟨_, -, rfl⟩; exact min_le_left 1 _

/-- Exact equivalence under a larger observer class `Pi'` implies equivalence under `Pi ⊆ Pi'`. -/
theorem obsEquiv_anti {Pi Pi' : Set (ObserverChannel.{u, v} X)} (hsub : Pi ⊆ Pi')
    {x x' : X} (h : ObsEquiv Pi' x x') : ObsEquiv Pi x x' := by
  rw [obsEquiv_iff] at h ⊢; exact fun π hπ ↦ h π (hsub hπ)

/-- Approximate `ε`-equivalence under `Pi'` implies `ε`-equivalence under `Pi ⊆ Pi'`. -/
theorem epsObsEquiv_anti {Pi Pi' : Set (ObserverChannel.{u, v} X)} (hsub : Pi ⊆ Pi')
    {ε : ℝ} {x x' : X} (h : EpsObsEquiv Pi' ε x x') : EpsObsEquiv Pi ε x x' := by
  rw [epsObsEquiv_iff] at h ⊢; exact (observerDist_mono hsub x x').trans h

/-- Equality in `X / Pi'` refines equality in `X / Pi` when `Pi ⊆ Pi'`. -/
theorem quotientMap_eq_of_subset {Pi Pi' : Set (ObserverChannel.{u, v} X)} (hsub : Pi ⊆ Pi')
    {x x' : X} (h : quotientMap Pi' x = quotientMap Pi' x') :
    quotientMap Pi x = quotientMap Pi x' := by
  rw [quotientMap_eq_iff] at h ⊢; exact obsEquiv_anti hsub h

/-- Exact observer equivalence gives `observerDist Pi x x' = 0` for Markov classes. -/
theorem observerDist_eq_zero_of_obsEquiv {Pi : Set (ObserverChannel.{u, v} X)}
    (hPi : IsMarkovObserverClass Pi) {x x' : X} (h : ObsEquiv Pi x x') :
    observerDist Pi x x' = 0 :=
  le_antisymm ((obsEquiv_iff_observerDist_le_zero hPi x x').mp h) (observerDist_nonneg Pi x x')

/-- If some Markov channel `π ∈ Pi` separates `x` and `x'` with `probTvDist = 1`, then
`observerDist Pi x x' = 1`. -/
theorem observerDist_eq_one_of_probTvDist_eq_one {Pi : Set (ObserverChannel.{u, v} X)}
    (hPi : IsMarkovObserverClass Pi) (π : ObserverChannel.{u, v} X) (hπ : π ∈ Pi)
    {x x' : X} (htv : probTvDist (π.kernel x) (π.kernel x') = 1) :
    observerDist Pi x x' = 1 :=
  le_antisymm (observerDist_le_one Pi x x') (htv ▸ probTvDist_le_observerDist hPi hπ x x')

private lemma dirac_eq_dirac_iff_local {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (a b : α) :
    Measure.dirac a = Measure.dirac b ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h1 : Measure.dirac a {a} = Measure.dirac b {a} := congrArg (fun μ ↦ μ {a}) h
  rw [Measure.dirac_apply' _ (measurableSet_singleton a),
    Measure.dirac_apply' _ (measurableSet_singleton a), Set.indicator_of_mem rfl] at h1
  by_contra hne
  rw [Set.indicator_of_notMem (by simp [Ne.symm hne])] at h1
  exact one_ne_zero h1

private lemma probTvDist_dirac_ne {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {a b : α} (hne : a ≠ b) : probTvDist (Measure.dirac a) (Measure.dirac b) = 1 := by
  refine le_antisymm (probTvDist_le_one _ _) ?_
  have hle := abs_measureReal_sub_le_probTvDist (Measure.dirac a) (Measure.dirac b)
    (measurableSet_singleton a)
  have h1 : (Measure.dirac a).real {a} = 1 := by simp [Measure.real_def]
  have h0 : (Measure.dirac b).real {a} = 0 := by simp [Measure.real_def, hne.symm]
  rw [h1, h0, sub_zero, abs_one] at hle; exact hle

private lemma measurable_finSnoc_local {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] :
    Measurable (fun p : (∀ i : Fin n, α i.castSucc) × α (Fin.last n) ↦ Fin.snoc p.1 p.2) := by
  refine measurable_pi_iff.2 <| Fin.lastCases (by simp [measurable_snd]) fun j ↦ ?_
  simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst

private lemma measurable_finZeroCases_local {α : Fin 1 → Type*} [∀ i, MeasurableSpace (α i)] :
    Measurable (fun z : α 0 ↦ @Fin.cases 0 α z (fun i : Fin 0 ↦ Fin.elim0 i)) := by
  refine measurable_pi_iff.2 fun i ↦ ?_; rcases Fin.eq_zero i with rfl; exact measurable_id

private lemma markovChainLawFrom_dirac_deterministic (step : X → X) (hstep : Measurable step)
    (x₀ : X) :
    ∀ T : ℕ, markovChainLawFrom (Measure.dirac x₀) (Kernel.deterministic step hstep) T =
      Measure.dirac (fun t : Fin (T + 1) ↦ step^[t.1] x₀)
  | 0 => by
    have hm : Measurable (fun x : X ↦ fun _ : Fin 1 ↦ x) :=
      measurable_pi_iff.2 fun _ ↦ measurable_id
    rw [markovChainLawFrom_zero, Measure.map_dirac' hm]
    congr 1; funext t; rcases Fin.eq_zero t with rfl; rfl
  | n + 1 => by
    have ih := markovChainLawFrom_dirac_deterministic step hstep x₀ n
    rw [markovChainLawFrom_succ, ih,
      Measure.dirac_bind (stateExtendKernel (Kernel.deterministic step hstep) n).measurable,
      stateExtendKernel_apply, Kernel.deterministic_apply]
    have hm : Measurable (fun y : X ↦
        (Fin.snoc (fun t : Fin (n + 1) ↦ step^[t.1] x₀) y : (t : Fin (n + 2)) → X)) :=
      measurable_pi_iff.2 <| Fin.lastCases (by simp only [Fin.snoc_last]; exact measurable_id)
        (fun j ↦ by simp only [Fin.snoc_castSucc]; exact measurable_const)
    rw [Measure.map_dirac' hm]
    congr 1; funext t; refine Fin.lastCases ?_ ?_ t
    · simp only [Fin.snoc_last, Fin.val_last, Function.iterate_succ_apply']
    · intro j; simp only [Fin.snoc_castSucc, Fin.val_castSucc]

private lemma obsTrajectoryKernel_deterministic :
    ∀ (T : ℕ) (π : (t : Fin (T + 1)) → ObserverChannel.{u, v} X)
      (obs : (t : Fin (T + 1)) → X → (π t).Out) (hobs : ∀ t, Measurable (obs t)),
      (∀ t, (π t).kernel = Kernel.deterministic (obs t) (hobs t)) →
      ∀ x : (t : Fin (T + 1)) → X,
        obsTrajectoryKernel T π x = Measure.dirac (fun t : Fin (T + 1) ↦ obs t (x t))
  | 0, π, obs, hobs, hπ, x => by
    rw [obsTrajectoryKernel_zero, hπ 0, Kernel.deterministic_apply,
      Measure.map_dirac' (measurable_finZeroCases_local (α := fun t ↦ (π t).Out))]
    congr 1; funext t; rcases Fin.eq_zero t with rfl; rfl
  | n + 1, π, obs, hobs, hπ, x => by
    have hmk : ∀ t, IsMarkovKernel (π t).kernel := fun t ↦ by rw [hπ t]; infer_instance
    have ih := obsTrajectoryKernel_deterministic n (fun t ↦ π t.castSucc)
      (fun t ↦ obs t.castSucc) (fun t ↦ hobs t.castSucc) (fun t ↦ hπ t.castSucc)
      (fun t ↦ x t.castSucc)
    rw [obsTrajectoryKernel_succ n π hmk x, ih, hπ (Fin.last (n + 1)),
      Kernel.deterministic_apply, Measure.dirac_prod, Measure.map_dirac' measurable_prodMk_left,
      Measure.map_dirac' (measurable_finSnoc_local (α := fun t ↦ (π t).Out))]
    congr 1; funext t
    refine Fin.lastCases (motive := fun s ↦
      @Fin.snoc (n + 1) (fun i ↦ (π i).Out) (fun i ↦ obs i.castSucc (x i.castSucc))
        (obs (Fin.last (n + 1)) (x (Fin.last (n + 1)))) s = obs s (x s)) ?_ ?_ t
    · simp
    · intro j; simp

private lemma transcriptLawFrom_dirac_deterministic (step : X → X) (hstep : Measurable step)
    (x₀ : X) (T : ℕ) (π : (t : Fin (T + 1)) → ObserverChannel.{u, v} X)
    (obs : (t : Fin (T + 1)) → X → (π t).Out) (hobs : ∀ t, Measurable (obs t))
    (hπ : ∀ t, (π t).kernel = Kernel.deterministic (obs t) (hobs t)) :
    transcriptLawFrom (Measure.dirac x₀) (Kernel.deterministic step hstep) T π =
      Measure.dirac (fun t : Fin (T + 1) ↦ obs t (step^[t.1] x₀)) := by
  have hmk : ∀ t, IsMarkovKernel (π t).kernel := fun t ↦ by rw [hπ t]; infer_instance
  have htraj := isMarkovKernel_obsTrajectoryKernel T π hmk
  rw [transcriptLawFrom_def, markovChainLawFrom_dirac_deterministic step hstep x₀ T,
    Measure.dirac_bind (obsTrajectoryKernel T π).measurable,
    obsTrajectoryKernel_deterministic T π obs hobs hπ]

private lemma oqsgAdvantage_eq_one_of_dirac_ne
    (Exp₀ Exp₁ : OQSGExperiment.{u, v} X) (hT : Exp₀.T = Exp₁.T) (hPi : Exp₀.Pi = Exp₁.Pi)
    (π : (t : Fin (Exp₀.T + 1)) → Exp₀.Pi)
    (tr₀ tr₁ : (t : Fin (Exp₀.T + 1)) → (π t).1.Out)
    (hlaw₀ : transcriptLaw Exp₀ π = Measure.dirac tr₀)
    (hlaw₁ : transcriptLawOn hT hPi Exp₁.x₀ Exp₁.K π = Measure.dirac tr₁)
    (t₀ : Fin (Exp₀.T + 1)) [MeasurableSingletonClass (π t₀).1.Out] (hne : tr₀ t₀ ≠ tr₁ t₀) :
    oqsgAdvantage Exp₀ Exp₁ hT hPi π {A | MeasurableSet A} = 1 := by
  refine le_antisymm (oqsgAdvantage_le_one Exp₀ Exp₁ hT hPi π _) ?_
  let E : Set ((t : Fin (Exp₀.T + 1)) → (π t).1.Out) := {z | z t₀ = tr₀ t₀}
  have hEm : MeasurableSet E := (measurableSet_singleton (tr₀ t₀)).preimage (measurable_pi_apply t₀)
  have h0 : (transcriptLaw Exp₀ π).real E = 1 := by
    rw [hlaw₀, Measure.real_def, Measure.dirac_apply' _ hEm]; simp [E]
  have h1 : (transcriptLawOn hT hPi Exp₁.x₀ Exp₁.K π).real E = 0 := by
    rw [hlaw₁, Measure.real_def, Measure.dirac_apply' _ hEm]; simp [E, hne.symm]
  have hsup : min 1 |(transcriptLaw Exp₀ π).real E -
      (transcriptLawOn hT hPi Exp₁.x₀ Exp₁.K π).real E| ≤
      oqsgAdvantage Exp₀ Exp₁ hT hPi π {A | MeasurableSet A} := by
    rw [oqsgAdvantage_def]
    refine le_csSup ⟨1, ?_⟩ ⟨⟨E, hEm⟩, Set.mem_univ _, rfl⟩
    rintro _ ⟨_, -, rfl⟩; exact min_le_left 1 _
  simpa [h0, h1] using hsup

end RefinementAndHelpers

/-! ### IND-Style Bit Encryption as an OQSG -/

section IndBitEncryption

/-- Uniform probability measure on `Bool`, assigning mass `1 / 2` to `false` and `true`. -/
noncomputable def uniformBoolMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

/-- Definitional unfolding of `uniformBoolMeasure`. -/
theorem uniformBoolMeasure_def :
    uniformBoolMeasure = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true) := by rfl

/-- `uniformBoolMeasure` is a probability measure. -/
instance isProbabilityMeasure_uniformBoolMeasure : IsProbabilityMeasure uniformBoolMeasure where
  measure_univ := by
    rw [uniformBoolMeasure_def, smul_apply, add_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
    simp only [Set.indicator_univ, Pi.one_apply, smul_eq_mul, one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- XOR-masking a uniform Boolean key by any fixed message bit preserves `uniformBoolMeasure`. -/
theorem uniformBoolMeasure_map_xor (msg : Bool) :
    uniformBoolMeasure.map (fun k : Bool ↦ xor k msg) = uniformBoolMeasure := by
  cases msg
  · have hid : (fun k : Bool ↦ xor k false) = id := by ext k; cases k <;> rfl
    rw [hid, Measure.map_id]
  · have hnot : (fun k : Bool ↦ xor k true) = Bool.not := by ext k; cases k <;> rfl
    rw [hnot, uniformBoolMeasure_def, Measure.map_smul,
      Measure.map_add (f := Bool.not) (Measure.dirac false) (Measure.dirac true)
        Measurable.of_discrete,
      Measure.map_dirac' Measurable.of_discrete, Measure.map_dirac' Measurable.of_discrete,
      Bool.not_false, Bool.not_true, add_comm]
    exact Measurable.of_discrete.aemeasurable

/-- Ciphertext observer channel on `(key, msg) : Bool × Bool`, deterministically outputting
the one-time-pad ciphertext `xor key msg`. -/
@[expose] noncomputable def indBitCipherObserver : ObserverChannel (Bool × Bool) where
  Out := Bool
  kernel := Kernel.deterministic (fun s : Bool × Bool ↦ xor s.1 s.2) Measurable.of_discrete

/-- Definitional unfolding of `indBitCipherObserver`. -/
theorem indBitCipherObserver_def : indBitCipherObserver =
    { Out := Bool
      kernel := Kernel.deterministic (fun s : Bool × Bool ↦ xor s.1 s.2)
        Measurable.of_discrete } := by rfl

/-- Pointwise evaluation of `indBitCipherObserver.kernel`. -/
@[simp, grind =] theorem indBitCipherObserver_apply (s : Bool × Bool) :
    indBitCipherObserver.kernel s = Measure.dirac (xor s.1 s.2) :=
  Kernel.deterministic_apply Measurable.of_discrete s

/-- Singleton observer class containing only `indBitCipherObserver`. -/
noncomputable def indBitEncObserverClass : Set (ObserverChannel (Bool × Bool)) :=
  {indBitCipherObserver}

/-- Definitional unfolding of `indBitEncObserverClass`. -/
theorem indBitEncObserverClass_def : indBitEncObserverClass = {indBitCipherObserver} := by rfl

/-- Every channel in `indBitEncObserverClass` is a Markov kernel. -/
theorem isMarkovObserverClass_indBitEncObserverClass :
    IsMarkovObserverClass indBitEncObserverClass := by
  rw [isMarkovObserverClass_iff]; intro π hπ
  rw [indBitEncObserverClass_def, Set.mem_singleton_iff] at hπ; subst hπ
  rw [indBitCipherObserver_def]; infer_instance

/-- Two `(key, msg)` states are observer-equivalent under `indBitEncObserverClass` if and only
if they yield the same ciphertext `xor key msg`. -/
@[grind =] theorem obsEquiv_indBitEncObserverClass_iff (s s' : Bool × Bool) :
    ObsEquiv indBitEncObserverClass s s' ↔ xor s.1 s.2 = xor s'.1 s'.2 := by
  rw [obsEquiv_iff, indBitEncObserverClass_def]
  simp only [Set.mem_singleton_iff, forall_eq, indBitCipherObserver_apply]
  exact dirac_eq_dirac_iff_local _ _

/-- Deterministic key-and-message involution `(key, msg) ↦ (!key, !msg)`, rotating the internal
key while preserving the observed ciphertext `xor key msg`. -/
def indBitKeyRotate (s : Bool × Bool) : Bool × Bool := (!s.1, !s.2)

/-- Definitional unfolding of `indBitKeyRotate`. -/
theorem indBitKeyRotate_def (s : Bool × Bool) : indBitKeyRotate s = (!s.1, !s.2) := by rfl

/-- Coordinate evaluation of `indBitKeyRotate`. -/
@[simp, grind =] theorem indBitKeyRotate_apply (s : Bool × Bool) :
    indBitKeyRotate s = (!s.1, !s.2) := by rfl

/-- Deterministic key rotation `indBitKeyRotate` is a hidden continuation at every state
`(key, msg)` under `indBitEncObserverClass`. -/
theorem indBitKeyRotate_hasDetHiddenContinuation (s : Bool × Bool) :
    HasDetHiddenContinuation indBitEncObserverClass indBitKeyRotate s := by
  rw [hasDetHiddenContinuation_iff, obsEquiv_indBitEncObserverClass_iff]
  rcases s with ⟨_ | _, _ | _⟩ <;> simp

/-- Transition kernel on `(key, msg) : Bool × Bool` refreshing `key` uniformly on `Bool`
while preserving `msg`. -/
noncomputable def indBitRefreshKernel : Kernel (Bool × Bool) (Bool × Bool) where
  toFun s := uniformBoolMeasure.map (fun k : Bool ↦ (k, s.2))
  measurable' := Measurable.of_discrete

/-- Definitional unfolding of `indBitRefreshKernel`. -/
theorem indBitRefreshKernel_def : indBitRefreshKernel =
    { toFun := fun s : Bool × Bool ↦ uniformBoolMeasure.map (fun k : Bool ↦ (k, s.2))
      measurable' := Measurable.of_discrete } := by rfl

/-- Pointwise evaluation of `indBitRefreshKernel`. -/
@[simp, grind =] theorem indBitRefreshKernel_apply (s : Bool × Bool) :
    indBitRefreshKernel s = uniformBoolMeasure.map (fun k : Bool ↦ (k, s.2)) := by rfl

/-- `indBitRefreshKernel` is a Markov kernel. -/
instance isMarkovKernel_indBitRefreshKernel : IsMarkovKernel indBitRefreshKernel where
  isProbabilityMeasure s := by
    rw [indBitRefreshKernel_apply]
    have hae : AEMeasurable (fun k : Bool ↦ (k, s.2)) uniformBoolMeasure :=
      Measurable.of_discrete.aemeasurable
    infer_instance

/-- Pushing `indBitRefreshKernel s` to `X / indBitEncObserverClass` gives the uniform law. -/
theorem indBitRefreshKernel_map_quotientMap (s : Bool × Bool) :
    (indBitRefreshKernel s).map (quotientMap indBitEncObserverClass) =
      uniformBoolMeasure.map (fun c : Bool ↦ quotientMap indBitEncObserverClass (c, false)) := by
  rw [indBitRefreshKernel_apply, Measure.map_map (measurable_quotientMap _) Measurable.of_discrete]
  have hcomp : (quotientMap indBitEncObserverClass ∘ fun k : Bool ↦ (k, s.2)) =
      (fun c : Bool ↦ quotientMap indBitEncObserverClass (c, false)) ∘ (fun k ↦ xor k s.2) := by
    ext k; simp only [Function.comp_apply, quotientMap_eq_iff, obsEquiv_indBitEncObserverClass_iff]
    cases k <;> cases s.2 <;> rfl
  have hf1 : Measurable (fun c : Bool ↦ quotientMap indBitEncObserverClass (c, false)) :=
    (measurable_quotientMap indBitEncObserverClass).comp Measurable.of_discrete
  have hf2 : Measurable (fun k : Bool ↦ xor k s.2) := Measurable.of_discrete
  rw [hcomp, ← Measure.map_map hf1 hf2, uniformBoolMeasure_map_xor]

/-- `indBitRefreshKernel` is quotient-compatible with `indBitEncObserverClass`. -/
theorem isQuotientCompatible_indBitRefreshKernel :
    IsQuotientCompatible indBitEncObserverClass indBitRefreshKernel := by
  rw [isQuotientCompatible_iff]; intro s s' _
  rw [indBitRefreshKernel_map_quotientMap s, indBitRefreshKernel_map_quotientMap s']

/-- Left-or-right bit-encryption experiment on `(key, msg) : Bool × Bool`. -/
@[expose] noncomputable def indBitEncExperiment (key₀ msg : Bool) (T : ℕ) :
    OQSGExperiment (Bool × Bool) where
  x₀ := (key₀, msg); K := indBitRefreshKernel; Pi := indBitEncObserverClass; T := T

/-- Definitional unfolding of `indBitEncExperiment`. -/
theorem indBitEncExperiment_def (key₀ msg : Bool) (T : ℕ) : indBitEncExperiment key₀ msg T =
    { x₀ := (key₀, msg), K := indBitRefreshKernel, Pi := indBitEncObserverClass, T := T } := by rfl

/-- `IsMarkovKernel` instance for `(indBitEncExperiment key₀ msg T).K`. -/
instance isMarkovKernel_indBitEncExperiment (key₀ msg : Bool) (T : ℕ) :
    IsMarkovKernel (indBitEncExperiment key₀ msg T).K := isMarkovKernel_indBitRefreshKernel

/-- Any two initial states `(k₀, m₀)` and `(k₁, m₁)` with matching initial ciphertext
`xor k₀ m₀ = xor k₁ m₁` are `(Pi, 𝒜, T, 0)`-indistinguishable over any horizon `T`. -/
theorem indBitEnc_isOQSGSecure_of_xor_eq {k₀ k₁ m₀ m₁ : Bool} (hxor : xor k₀ m₀ = xor k₁ m₁)
    (T : ℕ) (π : (t : Fin (T + 1)) → (indBitEncExperiment k₀ m₀ T).Pi)
    (𝒜 : Set (Set ((t : Fin (T + 1)) → (π t).1.Out))) :
    IsOQSGSecure (indBitEncExperiment k₀ m₀ T) (indBitEncExperiment k₁ m₁ T) rfl rfl π 𝒜 0 := by
  have hq₀ : quotientMap indBitEncObserverClass (k₀, m₀) =
      quotientMap indBitEncObserverClass (k₁, m₁) :=
    (quotientMap_eq_iff indBitEncObserverClass (k₀, m₀) (k₁, m₁)).2
      ((obsEquiv_indBitEncObserverClass_iff (k₀, m₀) (k₁, m₁)).2 hxor)
  exact isOQSGSecure_zero_of_quotient_trace_lifting
    (indBitEncExperiment k₀ m₀ T) (indBitEncExperiment k₁ m₁ T)
    isMarkovObserverClass_indBitEncObserverClass rfl rfl
    isQuotientCompatible_indBitRefreshKernel isQuotientCompatible_indBitRefreshKernel hq₀ rfl π 𝒜

/-- Bit encryption with uniform key refresh is `0`-secure between `msg = false` and `msg = true`
(with matching initial ciphertexts `(false, false)` and `(true, true)`). -/
theorem indBitEnc_isOQSGSecure (T : ℕ)
    (π : (t : Fin (T + 1)) → (indBitEncExperiment false false T).Pi)
    (𝒜 : Set (Set ((t : Fin (T + 1)) → (π t).1.Out))) :
    IsOQSGSecure (indBitEncExperiment false false T)
      (indBitEncExperiment true true T) rfl rfl π 𝒜 0 :=
  indBitEnc_isOQSGSecure_of_xor_eq (by decide) T π 𝒜

/-- With a uniformly random initial key, the transcript distributions for `msg = false` and
`msg = true` coincide identically over every finite horizon `T`. -/
theorem indBitEnc_randomKey_transcriptLawFrom_eq (T : ℕ)
    (π : (t : Fin (T + 1)) → ObserverChannel (Bool × Bool))
    (hπ : ∀ t, π t ∈ indBitEncObserverClass) :
    transcriptLawFrom (uniformBoolMeasure.map (fun k : Bool ↦ (k, false)))
        indBitRefreshKernel T π =
      transcriptLawFrom (uniformBoolMeasure.map (fun k : Bool ↦ (k, true)))
        indBitRefreshKernel T π := by
  have hmk : ∀ t, IsMarkovKernel (π t).kernel :=
    fun t ↦ (isMarkovObserverClass_iff.mp isMarkovObserverClass_indBitEncObserverClass)
      (π t) (hπ t)
  have hae₀ : AEMeasurable (fun k : Bool ↦ (k, false)) uniformBoolMeasure :=
    Measurable.of_discrete.aemeasurable
  have hae₁ : AEMeasurable (fun k : Bool ↦ (k, true)) uniformBoolMeasure :=
    Measurable.of_discrete.aemeasurable
  have hinit : (uniformBoolMeasure.map (fun k : Bool ↦ (k, false))).map
        (quotientMap indBitEncObserverClass) =
      (uniformBoolMeasure.map (fun k : Bool ↦ (k, true))).map
        (quotientMap indBitEncObserverClass) := by
    simpa [indBitRefreshKernel_apply] using
      (indBitRefreshKernel_map_quotientMap (false, false)).trans
        (indBitRefreshKernel_map_quotientMap (true, true)).symm
  rw [transcriptLawFrom_eq_quotBind _ indBitRefreshKernel T indBitEncObserverClass π hπ hmk,
    transcriptLawFrom_eq_quotBind _ indBitRefreshKernel T indBitEncObserverClass π hπ hmk,
    map_quotientMap_markovChainLawFrom indBitEncObserverClass indBitRefreshKernel
      isQuotientCompatible_indBitRefreshKernel,
    map_quotientMap_markovChainLawFrom indBitEncObserverClass indBitRefreshKernel
      isQuotientCompatible_indBitRefreshKernel, hinit]

end IndBitEncryption

/-! ### Sensor Security in an LTI Plant -/

section LTISensorSecurity

/-- State-transition matrix `A` for the 3-dimensional LTI sensor-security instantiation. -/
noncomputable def ltiA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 1 | 1, 0 => 1 | 1, 1 => 1 / 2 | 2, 2 => 4 / 5 | _, _ => 0

/-- Definitional unfolding of `ltiA`. -/
theorem ltiA_def : ltiA = Matrix.of fun i j : Fin 3 ↦ match i.1, j.1 with
    | 0, 0 => (1 : ℝ) | 1, 0 => 1 | 1, 1 => 1 / 2 | 2, 2 => 4 / 5 | _, _ => 0 := by rfl

/-- Entrywise evaluation of `ltiA`. -/
@[simp, grind =] theorem ltiA_apply (i j : Fin 3) : ltiA i j = match i.1, j.1 with
    | 0, 0 => 1 | 1, 0 => 1 | 1, 1 => 1 / 2 | 2, 2 => 4 / 5 | _, _ => 0 := by rfl

/-- Unobservable unit basis vector `e₂ = ![0, 0, 1]` in `Fin 3 → ℝ`. -/
def ltiE2 : Fin 3 → ℝ := ![0, 0, 1]

/-- Definitional unfolding of `ltiE2`. -/
theorem ltiE2_def : ltiE2 = ![0, 0, 1] := by rfl

/-- Coordinate evaluation of `ltiE2`. -/
@[simp, grind =] theorem ltiE2_apply (i : Fin 3) : ltiE2 i = if i = 2 then 1 else 0 := by
  fin_cases i <;> simp [ltiE2_def]

/-- Matrix-vector product `ltiA *ᵥ x` in coordinates. -/
@[simp, grind =] theorem ltiA_mulVec (x : Fin 3 → ℝ) :
    ltiA *ᵥ x = ![x 0, x 0 + (1 / 2 : ℝ) * x 1, (4 / 5 : ℝ) * x 2] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Measurability of the linear state map `x ↦ ltiA *ᵥ x`. -/
@[fun_prop] theorem measurable_ltiA_mulVec : Measurable (fun x : Fin 3 → ℝ ↦ ltiA *ᵥ x) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  fin_cases i <;>
    simp only [ltiA_mulVec, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    fun_prop

/-- Measurability of the attacked affine state map `x ↦ ltiA *ᵥ x + ltiE2`. -/
@[fun_prop] theorem measurable_ltiA_mulVec_add_e2 :
    Measurable (fun x : Fin 3 → ℝ ↦ ltiA *ᵥ x + ltiE2) :=
  measurable_ltiA_mulVec.add measurable_const

/-- Measurability of the first-coordinate sensor projection `x ↦ ![x 0]`. -/
@[fun_prop] theorem measurable_ltiSensorMap :
    Measurable (fun x : Fin 3 → ℝ ↦ (![x 0] : Fin 1 → ℝ)) := by
  refine measurable_pi_iff.2 fun i ↦ ?_; fin_cases i; exact measurable_pi_apply 0

/-- Sensor observer channel on `Fin 3 → ℝ` reading only the first coordinate `![x 0]`. -/
@[expose] noncomputable def ltiSensorObserver : ObserverChannel (Fin 3 → ℝ) where
  Out := Fin 1 → ℝ
  kernel := Kernel.deterministic (fun x : Fin 3 → ℝ ↦ ![x 0]) measurable_ltiSensorMap

/-- Definitional unfolding of `ltiSensorObserver`. -/
theorem ltiSensorObserver_def : ltiSensorObserver =
    { Out := Fin 1 → ℝ
      kernel := Kernel.deterministic (fun x : Fin 3 → ℝ ↦ ![x 0])
        measurable_ltiSensorMap } := by rfl

/-- Pointwise evaluation of `ltiSensorObserver.kernel`. -/
@[simp, grind =] theorem ltiSensorObserver_apply (x : Fin 3 → ℝ) :
    ltiSensorObserver.kernel x = Measure.dirac ![x 0] :=
  Kernel.deterministic_apply measurable_ltiSensorMap x

/-- Singleton observer class containing only `ltiSensorObserver`. -/
noncomputable def ltiSensorObserverClass : Set (ObserverChannel (Fin 3 → ℝ)) := {ltiSensorObserver}

/-- Definitional unfolding of `ltiSensorObserverClass`. -/
theorem ltiSensorObserverClass_def : ltiSensorObserverClass = {ltiSensorObserver} := by rfl

/-- Every channel in `ltiSensorObserverClass` is a Markov kernel. -/
theorem isMarkovObserverClass_ltiSensorObserverClass :
    IsMarkovObserverClass ltiSensorObserverClass := by
  rw [isMarkovObserverClass_iff]; intro π hπ
  rw [ltiSensorObserverClass_def, Set.mem_singleton_iff] at hπ; subst hπ
  rw [ltiSensorObserver_def]; infer_instance

/-- Two states in `Fin 3 → ℝ` are `ltiSensorObserverClass`-equivalent iff `x 0 = x' 0`. -/
@[grind =] theorem obsEquiv_ltiSensorObserverClass_iff (x x' : Fin 3 → ℝ) :
    ObsEquiv ltiSensorObserverClass x x' ↔ x 0 = x' 0 := by
  rw [obsEquiv_iff, ltiSensorObserverClass_def]
  simp only [Set.mem_singleton_iff, forall_eq, ltiSensorObserver_apply]
  exact (dirac_eq_dirac_iff_local _ _).trans
    ⟨fun h ↦ congrFun h 0, fun h ↦ by ext i; fin_cases i; exact h⟩

/-- The attacked LTI transition `x ↦ ltiA *ᵥ x + ltiE2` has a hidden continuation at `0`. -/
theorem ltiAttacked_hasDetHiddenContinuation :
    HasDetHiddenContinuation ltiSensorObserverClass (fun x ↦ ltiA *ᵥ x + ltiE2) 0 := by
  rw [hasDetHiddenContinuation_iff, obsEquiv_ltiSensorObserverClass_iff]
  exact ⟨fun h ↦ by have h2 := congrFun h 2; simp at h2, by simp⟩

/-- The nominal LTI transition `x ↦ ltiA *ᵥ x` has a hidden continuation at `ltiE2`. -/
theorem ltiNominal_hasDetHiddenContinuation :
    HasDetHiddenContinuation ltiSensorObserverClass (fun x ↦ ltiA *ᵥ x) ltiE2 := by
  rw [hasDetHiddenContinuation_iff, obsEquiv_ltiSensorObserverClass_iff]
  exact ⟨fun h ↦ by have h2 := congrFun h 2; simp at h2; norm_num at h2, by simp⟩

/-- Nominal LTI state-transition kernel `x ↦ δ_{ltiA *ᵥ x}`. -/
noncomputable def ltiNominalKernel : Kernel (Fin 3 → ℝ) (Fin 3 → ℝ) :=
  Kernel.deterministic (fun x : Fin 3 → ℝ ↦ ltiA *ᵥ x) measurable_ltiA_mulVec

/-- Definitional unfolding of `ltiNominalKernel`. -/
theorem ltiNominalKernel_def : ltiNominalKernel =
    Kernel.deterministic (fun x : Fin 3 → ℝ ↦ ltiA *ᵥ x) measurable_ltiA_mulVec := by rfl

/-- Pointwise evaluation of `ltiNominalKernel`. -/
@[simp, grind =] theorem ltiNominalKernel_apply (x : Fin 3 → ℝ) :
    ltiNominalKernel x = Measure.dirac (ltiA *ᵥ x) :=
  Kernel.deterministic_apply measurable_ltiA_mulVec x

/-- Attacked LTI state-transition kernel `x ↦ δ_{ltiA *ᵥ x + ltiE2}`. -/
noncomputable def ltiAttackedKernel : Kernel (Fin 3 → ℝ) (Fin 3 → ℝ) :=
  Kernel.deterministic (fun x : Fin 3 → ℝ ↦ ltiA *ᵥ x + ltiE2) measurable_ltiA_mulVec_add_e2

/-- Definitional unfolding of `ltiAttackedKernel`. -/
theorem ltiAttackedKernel_def : ltiAttackedKernel =
    Kernel.deterministic (fun x : Fin 3 → ℝ ↦ ltiA *ᵥ x + ltiE2)
      measurable_ltiA_mulVec_add_e2 := by rfl

/-- Pointwise evaluation of `ltiAttackedKernel`. -/
@[simp, grind =] theorem ltiAttackedKernel_apply (x : Fin 3 → ℝ) :
    ltiAttackedKernel x = Measure.dirac (ltiA *ᵥ x + ltiE2) :=
  Kernel.deterministic_apply measurable_ltiA_mulVec_add_e2 x

/-- `ltiNominalKernel` is quotient-compatible with `ltiSensorObserverClass`. -/
theorem isQuotientCompatible_ltiNominalKernel :
    IsQuotientCompatible ltiSensorObserverClass ltiNominalKernel := by
  rw [isQuotientCompatible_iff]; intro x x' hxx'
  rw [obsEquiv_ltiSensorObserverClass_iff] at hxx'
  rw [ltiNominalKernel_apply, ltiNominalKernel_apply,
    Measure.map_dirac' (measurable_quotientMap ltiSensorObserverClass),
    Measure.map_dirac' (measurable_quotientMap ltiSensorObserverClass)]
  congr 1; rw [quotientMap_eq_iff, obsEquiv_ltiSensorObserverClass_iff]; simp [hxx']

/-- `ltiAttackedKernel` is quotient-compatible with `ltiSensorObserverClass`. -/
theorem isQuotientCompatible_ltiAttackedKernel :
    IsQuotientCompatible ltiSensorObserverClass ltiAttackedKernel := by
  rw [isQuotientCompatible_iff]; intro x x' hxx'
  rw [obsEquiv_ltiSensorObserverClass_iff] at hxx'
  rw [ltiAttackedKernel_apply, ltiAttackedKernel_apply,
    Measure.map_dirac' (measurable_quotientMap ltiSensorObserverClass),
    Measure.map_dirac' (measurable_quotientMap ltiSensorObserverClass)]
  congr 1; rw [quotientMap_eq_iff, obsEquiv_ltiSensorObserverClass_iff]; simp [hxx']

/-- `ltiNominalKernel` and `ltiAttackedKernel` induce identical quotient kernels. -/
theorem inducedQuotientKernel_ltiNominal_eq_ltiAttacked :
    inducedQuotientKernel ltiSensorObserverClass ltiNominalKernel
        isQuotientCompatible_ltiNominalKernel =
      inducedQuotientKernel ltiSensorObserverClass ltiAttackedKernel
        isQuotientCompatible_ltiAttackedKernel := by
  ext q B hB
  induction q using Quotient.inductionOn with
  | h x =>
    change ((inducedQuotientKernel ltiSensorObserverClass ltiNominalKernel
        isQuotientCompatible_ltiNominalKernel) (quotientMap ltiSensorObserverClass x)) B =
      ((inducedQuotientKernel ltiSensorObserverClass ltiAttackedKernel
        isQuotientCompatible_ltiAttackedKernel) (quotientMap ltiSensorObserverClass x)) B
    rw [inducedQuotientKernel_apply, inducedQuotientKernel_apply, ltiNominalKernel_apply,
      ltiAttackedKernel_apply, Measure.map_dirac' (measurable_quotientMap ltiSensorObserverClass),
      Measure.map_dirac' (measurable_quotientMap ltiSensorObserverClass)]
    congr 2; rw [quotientMap_eq_iff, obsEquiv_ltiSensorObserverClass_iff]; simp

/-- LTI sensor-security experiment on `Fin 3 → ℝ`. -/
@[expose] noncomputable def ltiSensorSecExperiment (attacked : Bool) (x₀ : Fin 3 → ℝ) (T : ℕ) :
    OQSGExperiment (Fin 3 → ℝ) :=
  { x₀ := x₀, K := if attacked then ltiAttackedKernel else ltiNominalKernel,
    Pi := ltiSensorObserverClass, T := T }

/-- Definitional unfolding of `ltiSensorSecExperiment`. -/
theorem ltiSensorSecExperiment_def (attacked : Bool) (x₀ : Fin 3 → ℝ) (T : ℕ) :
    ltiSensorSecExperiment attacked x₀ T =
      { x₀ := x₀, K := if attacked then ltiAttackedKernel else ltiNominalKernel,
        Pi := ltiSensorObserverClass, T := T } := by rfl

/-- `IsMarkovKernel` instance for `(ltiSensorSecExperiment attacked x₀ T).K`. -/
instance isMarkovKernel_ltiSensorSecExperiment (attacked : Bool) (x₀ : Fin 3 → ℝ) (T : ℕ) :
    IsMarkovKernel (ltiSensorSecExperiment attacked x₀ T).K := by
  change IsMarkovKernel (if attacked then ltiAttackedKernel else ltiNominalKernel)
  cases attacked <;> [ (dsimp; rw [ltiNominalKernel_def]; infer_instance);
    (dsimp; rw [ltiAttackedKernel_def]; infer_instance) ]

/-- The nominal and stealthily attacked LTI sensor experiments have zero advantage whenever
`x₀ 0 = x₀' 0`. -/
theorem ltiSensorSec_isOQSGSecure {x₀ x₀' : Fin 3 → ℝ} (hx₀ : x₀ 0 = x₀' 0) (T : ℕ)
    (π : (t : Fin (T + 1)) → (ltiSensorSecExperiment false x₀ T).Pi)
    (𝒜 : Set (Set ((t : Fin (T + 1)) → (π t).1.Out))) :
    IsOQSGSecure (ltiSensorSecExperiment false x₀ T)
      (ltiSensorSecExperiment true x₀' T) rfl rfl π 𝒜 0 := by
  have hq₀ : quotientMap ltiSensorObserverClass x₀ =
      quotientMap ltiSensorObserverClass x₀' :=
    (quotientMap_eq_iff ltiSensorObserverClass x₀ x₀').2
      ((obsEquiv_ltiSensorObserverClass_iff x₀ x₀').2 hx₀)
  exact isOQSGSecure_zero_of_quotient_trace_lifting
    (ltiSensorSecExperiment false x₀ T) (ltiSensorSecExperiment true x₀' T)
    isMarkovObserverClass_ltiSensorObserverClass rfl rfl
    isQuotientCompatible_ltiNominalKernel isQuotientCompatible_ltiAttackedKernel
    hq₀ inducedQuotientKernel_ltiNominal_eq_ltiAttacked π 𝒜

end LTISensorSecurity

/-! ### Case Study: Hidden Counter with Delayed Leakage -/

section HiddenCounterCaseStudy

/-- Request transition incrementing the hidden mod-`4` counter while preserving `s : Bool`. -/
def counterStep (x : Bool × Fin 4) : Bool × Fin 4 := (x.1, x.2 + 1)

/-- Definitional unfolding of `counterStep`. -/
theorem counterStep_def (x : Bool × Fin 4) : counterStep x = (x.1, x.2 + 1) := by rfl

/-- Coordinate evaluation of `counterStep`. -/
@[simp, grind =] theorem counterStep_apply (x : Bool × Fin 4) :
    counterStep x = (x.1, x.2 + 1) := by rfl

/-- Iterates of `counterStep` preserve `x.1` and shift `x.2` by `Fin.ofNat 4 t`. -/
theorem counterStep_iterate (x : Bool × Fin 4) (t : ℕ) :
    counterStep^[t] x = (x.1, x.2 + Fin.ofNat 4 t) := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, counterStep_apply, ih]; ext
    · rfl
    · simp only [Fin.val_add, Fin.val_ofNat]; omega

/-- Deterministic kernel corresponding to `counterStep`. -/
noncomputable def counterKernel : Kernel (Bool × Fin 4) (Bool × Fin 4) :=
  Kernel.deterministic counterStep Measurable.of_discrete

/-- Definitional unfolding of `counterKernel`. -/
theorem counterKernel_def :
    counterKernel = Kernel.deterministic counterStep Measurable.of_discrete := by rfl

/-- Pointwise evaluation of `counterKernel`. -/
@[simp, grind =] theorem counterKernel_apply (x : Bool × Fin 4) :
    counterKernel x = Measure.dirac (counterStep x) :=
  Kernel.deterministic_apply Measurable.of_discrete x

/-- Ordinary functional observer seeing only `s = x.1` and ignoring the counter `n = x.2`. -/
@[expose] noncomputable def counterOrdinaryObserver : ObserverChannel (Bool × Fin 4) :=
  { Out := Bool, kernel := Kernel.deterministic Prod.fst Measurable.of_discrete }

/-- Definitional unfolding of `counterOrdinaryObserver`. -/
theorem counterOrdinaryObserver_def : counterOrdinaryObserver =
    { Out := Bool, kernel := Kernel.deterministic Prod.fst Measurable.of_discrete } := by rfl

/-- Pointwise evaluation of `counterOrdinaryObserver.kernel`. -/
@[simp, grind =] theorem counterOrdinaryObserver_apply (x : Bool × Fin 4) :
    counterOrdinaryObserver.kernel x = Measure.dirac x.1 :=
  Kernel.deterministic_apply Measurable.of_discrete x

/-- Maintenance packet observer revealing the parity `n % 2` of the counter `n : Fin 4`. -/
@[expose] noncomputable def counterMaintObserver : ObserverChannel (Bool × Fin 4) :=
  { Out := Bool
    kernel := Kernel.deterministic (fun x : Bool × Fin 4 ↦ decide (x.2.1 % 2 = 1))
      Measurable.of_discrete }

/-- Definitional unfolding of `counterMaintObserver`. -/
theorem counterMaintObserver_def : counterMaintObserver =
    { Out := Bool, kernel := Kernel.deterministic (fun x : Bool × Fin 4 ↦ decide (x.2.1 % 2 = 1))
        Measurable.of_discrete } := by rfl

/-- Pointwise evaluation of `counterMaintObserver.kernel`. -/
@[simp, grind =] theorem counterMaintObserver_apply (x : Bool × Fin 4) :
    counterMaintObserver.kernel x = Measure.dirac (decide (x.2.1 % 2 = 1)) :=
  Kernel.deterministic_apply Measurable.of_discrete x

/-- Ordinary observer class `Pi₀ = {ordinary}` excluding maintenance packets. -/
noncomputable def counterPi0 : Set (ObserverChannel (Bool × Fin 4)) := {counterOrdinaryObserver}

/-- Definitional unfolding of `counterPi0`. -/
theorem counterPi0_def : counterPi0 = {counterOrdinaryObserver} := by rfl

/-- Refined observer class `Pi₁ = Pi₀ ∪ {maint}` admitting the maintenance packet observer. -/
noncomputable def counterPi1 : Set (ObserverChannel (Bool × Fin 4)) :=
  counterPi0 ∪ {counterMaintObserver}

/-- Definitional unfolding of `counterPi1`. -/
theorem counterPi1_def : counterPi1 = counterPi0 ∪ {counterMaintObserver} := by rfl

/-- Inclusion `counterPi0 ⊆ counterPi1`. -/
theorem counterPi0_subset_counterPi1 : counterPi0 ⊆ counterPi1 := by
  rw [counterPi1_def]; exact Set.subset_union_left

/-- `counterPi0` is a Markov observer class. -/
theorem isMarkovObserverClass_counterPi0 : IsMarkovObserverClass counterPi0 := by
  rw [isMarkovObserverClass_iff]; intro π hπ
  rw [counterPi0_def, Set.mem_singleton_iff] at hπ; subst hπ
  rw [counterOrdinaryObserver_def]; infer_instance

/-- `counterPi1` is a Markov observer class. -/
theorem isMarkovObserverClass_counterPi1 : IsMarkovObserverClass counterPi1 := by
  rw [isMarkovObserverClass_iff]; intro π hπ
  rw [counterPi1_def, counterPi0_def, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_singleton_iff] at hπ
  rcases hπ with rfl | rfl
  · rw [counterOrdinaryObserver_def]; infer_instance
  · rw [counterMaintObserver_def]; infer_instance

/-- Two counter states are `counterPi0`-equivalent iff their functional state `s` agrees. -/
@[grind =] theorem obsEquiv_counterPi0_iff (x x' : Bool × Fin 4) :
    ObsEquiv counterPi0 x x' ↔ x.1 = x'.1 := by
  rw [obsEquiv_iff, counterPi0_def]
  simp only [Set.mem_singleton_iff, forall_eq, counterOrdinaryObserver_apply]
  exact dirac_eq_dirac_iff_local _ _

/-- Two counter states are `counterPi1`-equivalent iff `s` and `n % 2` both agree. -/
@[grind =] theorem obsEquiv_counterPi1_iff (x x' : Bool × Fin 4) :
    ObsEquiv counterPi1 x x' ↔
      x.1 = x'.1 ∧ decide (x.2.1 % 2 = 1) = decide (x'.2.1 % 2 = 1) := by
  rw [obsEquiv_iff, counterPi1_def, counterPi0_def]
  simp only [Set.mem_union, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    counterOrdinaryObserver_apply, counterMaintObserver_apply]
  exact and_congr (dirac_eq_dirac_iff_local _ _) (dirac_eq_dirac_iff_local _ _)

/-- Under `counterPi0`, `(s, n) ≡ (s, n + 1)` and `counterStep` is a hidden continuation. -/
theorem counterStep_counterPi0_hidden (s : Bool) (n : Fin 4) :
    ObsEquiv counterPi0 (s, n) (s, n + 1) ∧
      HasDetHiddenContinuation counterPi0 counterStep (s, n) ∧
      observerDist counterPi0 (s, n) (s, n + 1) = 0 := by
  have hobs : ObsEquiv counterPi0 (s, n) (s, n + 1) :=
    (obsEquiv_counterPi0_iff (s, n) (s, n + 1)).2 rfl
  refine ⟨hobs, ?_, observerDist_eq_zero_of_obsEquiv isMarkovObserverClass_counterPi0 hobs⟩
  rw [hasDetHiddenContinuation_iff, obsEquiv_counterPi0_iff, counterStep_apply]
  exact ⟨fun h ↦ by have h2 := congrArg Prod.snd h; fin_cases n <;> simp at h2, rfl⟩

/-- `counterKernel` is quotient-compatible with `counterPi0`. -/
theorem isQuotientCompatible_counterKernel_counterPi0 :
    IsQuotientCompatible counterPi0 counterKernel := by
  rw [isQuotientCompatible_iff]; intro x x' hxx'
  rw [obsEquiv_counterPi0_iff] at hxx'
  rw [counterKernel_apply, counterKernel_apply,
    Measure.map_dirac' (measurable_quotientMap counterPi0),
    Measure.map_dirac' (measurable_quotientMap counterPi0)]
  congr 1; rw [quotientMap_eq_iff, obsEquiv_counterPi0_iff]; simp [hxx']

/-- Counter protocol experiment under observer class `Pi`, initial state `x₀`, and horizon `T`. -/
@[expose] noncomputable def counterExperiment (Pi : Set (ObserverChannel (Bool × Fin 4)))
    (x₀ : Bool × Fin 4) (T : ℕ) : OQSGExperiment (Bool × Fin 4) where
  x₀ := x₀; K := counterKernel; Pi := Pi; T := T

/-- Definitional unfolding of `counterExperiment`. -/
theorem counterExperiment_def (Pi : Set (ObserverChannel (Bool × Fin 4)))
    (x₀ : Bool × Fin 4) (T : ℕ) :
    counterExperiment Pi x₀ T = { x₀ := x₀, K := counterKernel, Pi := Pi, T := T } := by rfl

/-- `IsMarkovKernel` instance for `(counterExperiment Pi x₀ T).K`. -/
instance isMarkovKernel_counterExperiment (Pi : Set (ObserverChannel (Bool × Fin 4)))
    (x₀ : Bool × Fin 4) (T : ℕ) : IsMarkovKernel (counterExperiment Pi x₀ T).K := by
  change IsMarkovKernel counterKernel; rw [counterKernel_def]; infer_instance

/-- Under `counterPi0`, two counter worlds `(s, n₀)` and `(s, n₁)` are `0`-indistinguishable over
every finite horizon `T` (including 1-step tests `T = 1`). -/
theorem counter_counterPi0_isOQSGSecure (s : Bool) (n₀ n₁ : Fin 4) (T : ℕ)
    (π : (t : Fin (T + 1)) → (counterExperiment counterPi0 (s, n₀) T).Pi)
    (𝒜 : Set (Set ((t : Fin (T + 1)) → (π t).1.Out))) :
    IsOQSGSecure (counterExperiment counterPi0 (s, n₀) T)
      (counterExperiment counterPi0 (s, n₁) T) rfl rfl π 𝒜 0 := by
  have hq₀ : quotientMap counterPi0 (s, n₀) = quotientMap counterPi0 (s, n₁) :=
    (quotientMap_eq_iff counterPi0 (s, n₀) (s, n₁)).2
      ((obsEquiv_counterPi0_iff (s, n₀) (s, n₁)).2 rfl)
  exact isOQSGSecure_zero_of_quotient_trace_lifting
    (counterExperiment counterPi0 (s, n₀) T) (counterExperiment counterPi0 (s, n₁) T)
    isMarkovObserverClass_counterPi0 rfl rfl
    isQuotientCompatible_counterKernel_counterPi0 isQuotientCompatible_counterKernel_counterPi0
    hq₀ rfl π 𝒜

/-- Once `counterMaintObserver` is admitted, `(s, n)` and `(s, n + 1)` are separated with
distance `1`, and `counterStep` is no longer a hidden continuation. -/
theorem counterStep_counterPi1_separated (s : Bool) (n : Fin 4) :
    ¬ ObsEquiv counterPi1 (s, n) (s, n + 1) ∧
      ¬ HasDetHiddenContinuation counterPi1 counterStep (s, n) ∧
      observerDist counterPi1 (s, n) (s, n + 1) = 1 := by
  have hne : ¬ ObsEquiv counterPi1 (s, n) (s, n + 1) := by
    rw [obsEquiv_counterPi1_iff]; rintro ⟨_, hpar⟩; fin_cases n <;> simp at hpar
  have : MeasurableSingletonClass counterMaintObserver.Out :=
    inferInstanceAs (MeasurableSingletonClass Bool)
  refine ⟨hne, ?_, ?_⟩
  · rw [hasDetHiddenContinuation_iff]; rintro ⟨_, heq⟩; exact hne (obsEquiv_symm heq)
  · refine observerDist_eq_one_of_probTvDist_eq_one isMarkovObserverClass_counterPi1
      counterMaintObserver
      (by rw [counterPi1_def]; exact Set.mem_union_right _ (Set.mem_singleton _)) ?_
    rw [counterMaintObserver_apply, counterMaintObserver_apply]
    refine probTvDist_dirac_ne fun h ↦ ?_; fin_cases n <;> simp at h

/-- Boolean observation function at step `t`: ordinary output `x.1` for `t < T` and maintenance
parity `decide (x.2.1 % 2 = 1)` at `t = T`. -/
def counterDelayedObs (T : ℕ) (t : Fin (T + 1)) (x : Bool × Fin 4) : Bool :=
  if t.1 < T then x.1 else decide (x.2.1 % 2 = 1)

/-- Definitional unfolding of `counterDelayedObs`. -/
theorem counterDelayedObs_def (T : ℕ) (t : Fin (T + 1)) (x : Bool × Fin 4) :
    counterDelayedObs T t x = if t.1 < T then x.1 else decide (x.2.1 % 2 = 1) := by rfl

/-- Step-`t` observer channel for the delayed-maintenance schedule, with `Out = Bool`. -/
@[expose] noncomputable def counterDelayedChannel (T : ℕ) (t : Fin (T + 1)) :
    ObserverChannel (Bool × Fin 4) where
  Out := Bool
  kernel := Kernel.deterministic (counterDelayedObs T t) Measurable.of_discrete

/-- Definitional unfolding of `counterDelayedChannel`. -/
theorem counterDelayedChannel_def (T : ℕ) (t : Fin (T + 1)) : counterDelayedChannel T t =
    { Out := Bool
      kernel := Kernel.deterministic (counterDelayedObs T t) Measurable.of_discrete } := by rfl

/-- Every `counterDelayedChannel T t` belongs to `counterPi1`. -/
theorem counterDelayedChannel_mem_counterPi1 (T : ℕ) (t : Fin (T + 1)) :
    counterDelayedChannel T t ∈ counterPi1 := by
  by_cases ht : t.1 < T
  · have hf : counterDelayedObs T t = (fun x : Bool × Fin 4 ↦ x.1) := by
      funext x; simp [counterDelayedObs_def, ht]
    have heq : counterDelayedChannel T t = counterOrdinaryObserver := by
      simp only [counterDelayedChannel_def, counterOrdinaryObserver_def, hf]
    rw [heq, counterPi1_def, counterPi0_def]; simp
  · have hf : counterDelayedObs T t = (fun x : Bool × Fin 4 ↦ decide (x.2.1 % 2 = 1)) := by
      funext x; simp [counterDelayedObs_def, ht]
    have heq : counterDelayedChannel T t = counterMaintObserver := by
      simp only [counterDelayedChannel_def, counterMaintObserver_def, hf]
    rw [heq, counterPi1_def]; simp

/-- Delayed-maintenance schedule over horizon `T`: ordinary outputs for `t < T` followed by the
maintenance observer at `Fin.last T`. -/
@[expose] noncomputable def counterDelayedSchedule (x₀ : Bool × Fin 4) (T : ℕ)
    (t : Fin (T + 1)) : (counterExperiment counterPi1 x₀ T).Pi :=
  ⟨counterDelayedChannel T t, counterDelayedChannel_mem_counterPi1 T t⟩

/-- Definitional unfolding of `counterDelayedSchedule`. -/
theorem counterDelayedSchedule_def (x₀ : Bool × Fin 4) (T : ℕ) (t : Fin (T + 1)) :
    counterDelayedSchedule x₀ T t =
      ⟨counterDelayedChannel T t, counterDelayedChannel_mem_counterPi1 T t⟩ := by rfl

/-- Under `counterDelayedSchedule`, worlds `(s, n₀)` and `(s, n₁)` with opposite parity
`n₀.1 % 2 ≠ n₁.1 % 2` match on every ordinary step `t < T` yet separate with advantage `1` at
`Fin.last T`. -/
theorem counter_delayed_separation (s : Bool) {n₀ n₁ : Fin 4}
    (hpar : n₀.1 % 2 ≠ n₁.1 % 2) (T : ℕ) :
    oqsgAdvantage (counterExperiment counterPi1 (s, n₀) T)
        (counterExperiment counterPi1 (s, n₁) T) rfl rfl
        (counterDelayedSchedule (s, n₀) T) {A | MeasurableSet A} = 1 := by
  let π := counterDelayedSchedule (s, n₀) T
  have hlaw : ∀ n : Fin 4,
      transcriptLawFrom (Measure.dirac (s, n)) counterKernel T (fun t ↦ (π t).1) =
        Measure.dirac (fun t : Fin (T + 1) ↦ counterDelayedObs T t (counterStep^[t.1] (s, n))) :=
    fun n ↦ by
      rw [counterKernel_def]
      exact transcriptLawFrom_dirac_deterministic counterStep Measurable.of_discrete (s, n) T
        (fun t ↦ (π t).1) (counterDelayedObs T) (fun _ ↦ Measurable.of_discrete) (fun _ ↦ rfl)
  have hlaw₀ : transcriptLaw (counterExperiment counterPi1 (s, n₀) T) π =
      Measure.dirac (fun t : Fin (T + 1) ↦ counterDelayedObs T t (counterStep^[t.1] (s, n₀))) :=
    (transcriptLaw_def (counterExperiment counterPi1 (s, n₀) T) π).trans (hlaw n₀)
  have hlaw₁ : transcriptLawOn (rfl : (counterExperiment counterPi1 (s, n₀) T).T =
        (counterExperiment counterPi1 (s, n₁) T).T)
      (rfl : (counterExperiment counterPi1 (s, n₀) T).Pi =
        (counterExperiment counterPi1 (s, n₁) T).Pi)
      (counterExperiment counterPi1 (s, n₁) T).x₀
      (counterExperiment counterPi1 (s, n₁) T).K π =
      Measure.dirac (fun t : Fin (T + 1) ↦ counterDelayedObs T t (counterStep^[t.1] (s, n₁))) :=
    (transcriptLawOn_rfl (counterExperiment counterPi1 (s, n₁) T).x₀
      (counterExperiment counterPi1 (s, n₁) T).K π).trans (hlaw n₁)
  have hms : MeasurableSingletonClass (π (Fin.last T)).1.Out :=
    inferInstanceAs (MeasurableSingletonClass Bool)
  have hne : counterDelayedObs T (Fin.last T) (counterStep^[T] (s, n₀)) ≠
      counterDelayedObs T (Fin.last T) (counterStep^[T] (s, n₁)) := by
    have hlt : ¬ (Fin.last T).1 < T := by simp
    simp only [counterDelayedObs_def, hlt, ↓reduceIte, counterStep_iterate]
    have hmod_eq : ∀ n : Fin 4, ((n + Fin.ofNat 4 T).1 % 2 = 1) ↔ ((n.1 + T) % 2 = 1) := by
      intro n; have hn : (n + Fin.ofNat 4 T).1 = (n.1 + T % 4) % 4 := by
        rw [Fin.val_add, Fin.val_ofNat]
      omega
    rw [ne_eq, decide_eq_decide, hmod_eq n₀, hmod_eq n₁]; omega
  exact oqsgAdvantage_eq_one_of_dirac_ne
    (counterExperiment counterPi1 (s, n₀) T) (counterExperiment counterPi1 (s, n₁) T)
    rfl rfl π _ _ hlaw₀ hlaw₁ (Fin.last T) hne

end HiddenCounterCaseStudy

/-! ### Case Study: Side-Channel-Aware Encryption -/

section SideChannelEncryption

section GenericObservers

variable (K R M C Tau : Type u) [MeasurableSpace K] [MeasurableSpace R]
  [MeasurableSpace M] [MeasurableSpace C] [MeasurableSpace Tau]

/-- Measurability of the ciphertext projection `(k, r, m, c, tau) ↦ c`. -/
@[fun_prop] theorem measurable_sideCt : Measurable (fun x : K × R × M × C × Tau ↦ x.2.2.2.1) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))

/-- Measurability of the ciphertext-and-timing projection `(k, r, m, c, tau) ↦ (c, tau)`. -/
@[fun_prop] theorem measurable_sideCtTime :
    Measurable (fun x : K × R × M × C × Tau ↦ (x.2.2.2.1, x.2.2.2.2)) :=
  measurable_snd.comp (measurable_snd.comp measurable_snd)

/-- Transcript-only ciphertext observer seeing `c` from `(k, r, m, c, tau)`. -/
@[expose] noncomputable def sideCtObserver : ObserverChannel (K × R × M × C × Tau) where
  Out := C
  kernel := Kernel.deterministic (fun x ↦ x.2.2.2.1) (measurable_sideCt K R M C Tau)

/-- Definitional unfolding of `sideCtObserver`. -/
theorem sideCtObserver_def : sideCtObserver K R M C Tau =
    { Out := C
      kernel := Kernel.deterministic (fun x : K × R × M × C × Tau ↦ x.2.2.2.1)
        (measurable_sideCt K R M C Tau) } := by rfl

/-- Pointwise evaluation of `sideCtObserver.kernel`. -/
@[simp, grind =] theorem sideCtObserver_apply (x : K × R × M × C × Tau) :
    (sideCtObserver K R M C Tau).kernel x = Measure.dirac x.2.2.2.1 :=
  Kernel.deterministic_apply (measurable_sideCt K R M C Tau) x

/-- Side-channel observer seeing `(c, tau)` from `(k, r, m, c, tau)`. -/
@[expose] noncomputable def sideCtTimeObserver : ObserverChannel (K × R × M × C × Tau) where
  Out := C × Tau
  kernel := Kernel.deterministic (fun x ↦ (x.2.2.2.1, x.2.2.2.2))
    (measurable_sideCtTime K R M C Tau)

/-- Definitional unfolding of `sideCtTimeObserver`. -/
theorem sideCtTimeObserver_def : sideCtTimeObserver K R M C Tau =
    { Out := C × Tau
      kernel := Kernel.deterministic (fun x : K × R × M × C × Tau ↦ (x.2.2.2.1, x.2.2.2.2))
        (measurable_sideCtTime K R M C Tau) } := by rfl

/-- Pointwise evaluation of `sideCtTimeObserver.kernel`. -/
@[simp, grind =] theorem sideCtTimeObserver_apply (x : K × R × M × C × Tau) :
    (sideCtTimeObserver K R M C Tau).kernel x = Measure.dirac (x.2.2.2.1, x.2.2.2.2) :=
  Kernel.deterministic_apply (measurable_sideCtTime K R M C Tau) x

/-- Ciphertext-only observer class `Pi_ct`. -/
noncomputable def sidePiCt : Set (ObserverChannel (K × R × M × C × Tau)) :=
  {sideCtObserver K R M C Tau}

/-- Definitional unfolding of `sidePiCt`. -/
theorem sidePiCt_def : sidePiCt K R M C Tau = {sideCtObserver K R M C Tau} := by rfl

/-- Timing-refined observer class `Pi_ct_time = Pi_ct ∪ {sideCtTimeObserver}`. -/
noncomputable def sidePiCtTime : Set (ObserverChannel (K × R × M × C × Tau)) :=
  sidePiCt K R M C Tau ∪ {sideCtTimeObserver K R M C Tau}

/-- Definitional unfolding of `sidePiCtTime`. -/
theorem sidePiCtTime_def :
    sidePiCtTime K R M C Tau = sidePiCt K R M C Tau ∪ {sideCtTimeObserver K R M C Tau} := by rfl

/-- Inclusion `Pi_ct ⊆ Pi_ct_time`. -/
theorem sidePiCt_subset_sidePiCtTime : sidePiCt K R M C Tau ⊆ sidePiCtTime K R M C Tau := by
  rw [sidePiCtTime_def]; exact Set.subset_union_left

/-- Refinement monotonicity `d_{Pi_ct} ≤ d_{Pi_ct_time}`. -/
theorem observerDist_sidePiCt_le_sidePiCtTime (x x' : K × R × M × C × Tau) :
    observerDist (sidePiCt K R M C Tau) x x' ≤ observerDist (sidePiCtTime K R M C Tau) x x' :=
  observerDist_mono (sidePiCt_subset_sidePiCtTime K R M C Tau) x x'

/-- `sidePiCt` is a Markov observer class. -/
theorem isMarkovObserverClass_sidePiCt : IsMarkovObserverClass (sidePiCt K R M C Tau) := by
  rw [isMarkovObserverClass_iff]; intro π hπ
  rw [sidePiCt_def, Set.mem_singleton_iff] at hπ; subst hπ
  rw [sideCtObserver_def]; infer_instance

/-- `sidePiCtTime` is a Markov observer class. -/
theorem isMarkovObserverClass_sidePiCtTime : IsMarkovObserverClass (sidePiCtTime K R M C Tau) := by
  rw [isMarkovObserverClass_iff]; intro π hπ
  rw [sidePiCtTime_def, sidePiCt_def, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_singleton_iff] at hπ
  rcases hπ with rfl | rfl
  · rw [sideCtObserver_def]; infer_instance
  · rw [sideCtTimeObserver_def]; infer_instance

/-- Equivalence under `sidePiCt` characterizes ciphertext equality. -/
@[grind =] theorem obsEquiv_sidePiCt_iff [MeasurableSingletonClass C]
    (x x' : K × R × M × C × Tau) :
    ObsEquiv (sidePiCt K R M C Tau) x x' ↔ x.2.2.2.1 = x'.2.2.2.1 := by
  rw [obsEquiv_iff, sidePiCt_def]
  simp only [Set.mem_singleton_iff, forall_eq, sideCtObserver_apply]
  exact dirac_eq_dirac_iff_local _ _

/-- Equivalence under `sidePiCtTime` characterizes equality of `(c, tau)`. -/
@[grind =] theorem obsEquiv_sidePiCtTime_iff [MeasurableSingletonClass C]
    [MeasurableSingletonClass Tau] (x x' : K × R × M × C × Tau) :
    ObsEquiv (sidePiCtTime K R M C Tau) x x' ↔
      x.2.2.2.1 = x'.2.2.2.1 ∧ x.2.2.2.2 = x'.2.2.2.2 := by
  rw [obsEquiv_iff, sidePiCtTime_def, sidePiCt_def]
  simp only [Set.mem_union, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    sideCtObserver_apply, sideCtTimeObserver_apply]
  refine (and_congr (dirac_eq_dirac_iff_local _ _) (dirac_eq_dirac_iff_local _ _)).trans ?_
  rw [Prod.mk.injEq]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.1, h⟩⟩

end GenericObservers

/-- Randomized one-time-pad ciphertext `xor (xor k r) m`. -/
def sideEnc (k r m : Bool) : Bool := xor (xor k r) m

/-- Definitional unfolding of `sideEnc`. -/
theorem sideEnc_def (k r m : Bool) : sideEnc k r m = xor (xor k r) m := by rfl

/-- Evaluation of `sideEnc`. -/
@[simp, grind =] theorem sideEnc_apply (k r m : Bool) : sideEnc k r m = xor (xor k r) m := by rfl

/-- Secret-dependent execution timing function modeling a timing side channel on `m`. -/
def sideExecTime (m : Bool) : ℕ := if m then 2 else 1

/-- Definitional unfolding of `sideExecTime`. -/
theorem sideExecTime_def (m : Bool) : sideExecTime m = if m then 2 else 1 := by rfl

/-- Evaluation of `sideExecTime`. -/
@[simp, grind =] theorem sideExecTime_apply (m : Bool) :
    sideExecTime m = if m then 2 else 1 := by rfl

/-- Genuine state encrypting `m = false` with key `k = false`, randomness `r = false`. -/
def sideWorld0State : Bool × Bool × Bool × Bool × ℕ :=
  (false, false, false, sideEnc false false false, sideExecTime false)

/-- Definitional unfolding of `sideWorld0State`. -/
theorem sideWorld0State_def :
    sideWorld0State = (false, false, false, sideEnc false false false, sideExecTime false) := by rfl

/-- Genuine state encrypting `m = true` with key `k = false`, randomness `r = true`. -/
def sideWorld1State : Bool × Bool × Bool × Bool × ℕ :=
  (false, true, true, sideEnc false true true, sideExecTime true)

/-- Definitional unfolding of `sideWorld1State`. -/
theorem sideWorld1State_def :
    sideWorld1State = (false, true, true, sideEnc false true true, sideExecTime true) := by rfl

/-- Concrete side-channel separation: `d_{Pi_ct}(x₀, x₁) = 0` while `d_{Pi_ct_time}(x₀, x₁) = 1`. -/
theorem sideCt_zero_and_sideCtTime_one :
    observerDist (sidePiCt Bool Bool Bool Bool ℕ) sideWorld0State sideWorld1State = 0 ∧
      observerDist (sidePiCtTime Bool Bool Bool Bool ℕ) sideWorld0State sideWorld1State = 1 := by
  have : MeasurableSingletonClass (sideCtTimeObserver Bool Bool Bool Bool ℕ).Out :=
    inferInstanceAs (MeasurableSingletonClass (Bool × ℕ))
  refine ⟨?_, ?_⟩
  · refine observerDist_eq_zero_of_obsEquiv
      (isMarkovObserverClass_sidePiCt Bool Bool Bool Bool ℕ) ?_
    rw [obsEquiv_sidePiCt_iff, sideWorld0State_def, sideWorld1State_def]; decide
  · refine observerDist_eq_one_of_probTvDist_eq_one
      (isMarkovObserverClass_sidePiCtTime Bool Bool Bool Bool ℕ)
      (sideCtTimeObserver Bool Bool Bool Bool ℕ)
      (by rw [sidePiCtTime_def]; exact Set.mem_union_right _ (Set.mem_singleton _)) ?_
    rw [sideCtTimeObserver_apply, sideCtTimeObserver_apply,
      sideWorld0State_def, sideWorld1State_def]
    refine probTvDist_dirac_ne fun h ↦ ?_
    have h2 := congrArg Prod.snd h; simp [sideExecTime_apply] at h2

/-- Transition kernel refreshing randomness `r` uniformly on `Bool` and recomputing `(c, tau)`. -/
noncomputable def sideEncRefreshKernel :
    Kernel (Bool × Bool × Bool × Bool × ℕ) (Bool × Bool × Bool × Bool × ℕ) where
  toFun x := uniformBoolMeasure.map (fun r' ↦
    (x.1, r', x.2.2.1, sideEnc x.1 r' x.2.2.1, sideExecTime x.2.2.1))
  measurable' := Measurable.of_discrete

/-- Definitional unfolding of `sideEncRefreshKernel`. -/
theorem sideEncRefreshKernel_def : sideEncRefreshKernel =
    { toFun := fun x : Bool × Bool × Bool × Bool × ℕ ↦ uniformBoolMeasure.map (fun r' ↦
        (x.1, r', x.2.2.1, sideEnc x.1 r' x.2.2.1, sideExecTime x.2.2.1))
      measurable' := Measurable.of_discrete } := by rfl

/-- Pointwise evaluation of `sideEncRefreshKernel`. -/
@[simp, grind =] theorem sideEncRefreshKernel_apply (x : Bool × Bool × Bool × Bool × ℕ) :
    sideEncRefreshKernel x = uniformBoolMeasure.map (fun r' ↦
      (x.1, r', x.2.2.1, sideEnc x.1 r' x.2.2.1, sideExecTime x.2.2.1)) := by rfl

/-- `sideEncRefreshKernel` is a Markov kernel. -/
instance isMarkovKernel_sideEncRefreshKernel : IsMarkovKernel sideEncRefreshKernel where
  isProbabilityMeasure x := by
    rw [sideEncRefreshKernel_apply]
    have hae : AEMeasurable (fun r' : Bool ↦
        (x.1, r', x.2.2.1, sideEnc x.1 r' x.2.2.1, sideExecTime x.2.2.1)) uniformBoolMeasure :=
      Measurable.of_discrete.aemeasurable
    infer_instance

/-- `sideEncRefreshKernel` is quotient-compatible with `sidePiCt`. -/
theorem isQuotientCompatible_sideEncRefreshKernel :
    IsQuotientCompatible (sidePiCt Bool Bool Bool Bool ℕ) sideEncRefreshKernel := by
  have hmap : ∀ x : Bool × Bool × Bool × Bool × ℕ,
      (sideEncRefreshKernel x).map (quotientMap (sidePiCt Bool Bool Bool Bool ℕ)) =
        uniformBoolMeasure.map (fun c : Bool ↦
          quotientMap (sidePiCt Bool Bool Bool Bool ℕ) (false, false, false, c, 1)) := by
    intro x
    rw [sideEncRefreshKernel_apply,
      Measure.map_map (measurable_quotientMap _) Measurable.of_discrete]
    have hcomp : (quotientMap (sidePiCt Bool Bool Bool Bool ℕ) ∘ fun r' : Bool ↦
        (x.1, r', x.2.2.1, sideEnc x.1 r' x.2.2.1, sideExecTime x.2.2.1)) =
        (fun c : Bool ↦ quotientMap (sidePiCt Bool Bool Bool Bool ℕ)
          (false, false, false, c, 1)) ∘ (fun r' : Bool ↦ xor r' (xor x.1 x.2.2.1)) := by
      ext r'
      simp only [Function.comp_apply, quotientMap_eq_iff, obsEquiv_sidePiCt_iff, sideEnc_apply]
      cases x.1 <;> cases r' <;> cases x.2.2.1 <;> rfl
    have hf1 : Measurable (fun c : Bool ↦
        quotientMap (sidePiCt Bool Bool Bool Bool ℕ) (false, false, false, c, 1)) :=
      (measurable_quotientMap _).comp Measurable.of_discrete
    have hf2 : Measurable (fun r' : Bool ↦ xor r' (xor x.1 x.2.2.1)) := Measurable.of_discrete
    rw [hcomp, ← Measure.map_map hf1 hf2, uniformBoolMeasure_map_xor]
  rw [isQuotientCompatible_iff]; intro x x' _; rw [hmap x, hmap x']

/-- Side-channel encryption experiment under observer class `Pi`, initial state `x₀`, and `T`. -/
@[expose] noncomputable def sideEncExperiment
    (Pi : Set (ObserverChannel (Bool × Bool × Bool × Bool × ℕ)))
    (x₀ : Bool × Bool × Bool × Bool × ℕ) (T : ℕ) :
    OQSGExperiment (Bool × Bool × Bool × Bool × ℕ) where
  x₀ := x₀; K := sideEncRefreshKernel; Pi := Pi; T := T

/-- Definitional unfolding of `sideEncExperiment`. -/
theorem sideEncExperiment_def (Pi : Set (ObserverChannel (Bool × Bool × Bool × Bool × ℕ)))
    (x₀ : Bool × Bool × Bool × Bool × ℕ) (T : ℕ) :
    sideEncExperiment Pi x₀ T = { x₀ := x₀, K := sideEncRefreshKernel, Pi := Pi, T := T } := by rfl

/-- `IsMarkovKernel` instance for `(sideEncExperiment Pi x₀ T).K`. -/
instance isMarkovKernel_sideEncExperiment
    (Pi : Set (ObserverChannel (Bool × Bool × Bool × Bool × ℕ)))
    (x₀ : Bool × Bool × Bool × Bool × ℕ) (T : ℕ) :
    IsMarkovKernel (sideEncExperiment Pi x₀ T).K := isMarkovKernel_sideEncRefreshKernel

/-- Under `sidePiCt`, `sideWorld0State` and `sideWorld1State` are `0`-secure over any horizon `T`,
whereas admitting `sideCtTimeObserver` yields distinguishing advantage `1`. -/
theorem sideEnc_refinement_invalidates_security (T : ℕ)
    (π : (t : Fin (T + 1)) →
      (sideEncExperiment (sidePiCt Bool Bool Bool Bool ℕ) sideWorld0State T).Pi)
    (𝒜 : Set (Set ((t : Fin (T + 1)) → (π t).1.Out))) :
    IsOQSGSecure (sideEncExperiment (sidePiCt Bool Bool Bool Bool ℕ) sideWorld0State T)
        (sideEncExperiment (sidePiCt Bool Bool Bool Bool ℕ) sideWorld1State T) rfl rfl π 𝒜 0 ∧
      oqsgAdvantage (sideEncExperiment (sidePiCtTime Bool Bool Bool Bool ℕ) sideWorld0State 0)
        (sideEncExperiment (sidePiCtTime Bool Bool Bool Bool ℕ) sideWorld1State 0) rfl rfl
        (fun _ : Fin 1 ↦ ⟨sideCtTimeObserver Bool Bool Bool Bool ℕ,
          by rw [sidePiCtTime_def]; exact Set.mem_union_right _ (Set.mem_singleton _)⟩)
        {A | MeasurableSet A} = 1 := by
  refine ⟨?_, ?_⟩
  · have hq₀ : quotientMap (sidePiCt Bool Bool Bool Bool ℕ) sideWorld0State =
        quotientMap (sidePiCt Bool Bool Bool Bool ℕ) sideWorld1State := by
      rw [quotientMap_eq_iff, obsEquiv_sidePiCt_iff, sideWorld0State_def, sideWorld1State_def]
      decide
    exact isOQSGSecure_zero_of_quotient_trace_lifting
      (sideEncExperiment (sidePiCt Bool Bool Bool Bool ℕ) sideWorld0State T)
      (sideEncExperiment (sidePiCt Bool Bool Bool Bool ℕ) sideWorld1State T)
      (isMarkovObserverClass_sidePiCt Bool Bool Bool Bool ℕ) rfl rfl
      isQuotientCompatible_sideEncRefreshKernel isQuotientCompatible_sideEncRefreshKernel
      hq₀ rfl π 𝒜
  · let πt : Fin 1 →
        (sideEncExperiment (sidePiCtTime Bool Bool Bool Bool ℕ) sideWorld0State 0).Pi :=
      fun _ ↦ ⟨sideCtTimeObserver Bool Bool Bool Bool ℕ,
        by rw [sidePiCtTime_def]; exact Set.mem_union_right _ (Set.mem_singleton _)⟩
    have hlaw : ∀ x₀ : Bool × Bool × Bool × Bool × ℕ,
        transcriptLawFrom (Measure.dirac x₀) sideEncRefreshKernel 0 (fun t ↦ (πt t).1) =
          Measure.dirac (fun _ : Fin 1 ↦ (x₀.2.2.2.1, x₀.2.2.2.2)) := fun x₀ ↦ by
      have hm0 : Measurable (fun x : Bool × Bool × Bool × Bool × ℕ ↦ fun _ : Fin 1 ↦ x) :=
        measurable_pi_iff.2 fun _ ↦ measurable_id
      rw [transcriptLawFrom_def, markovChainLawFrom_zero, Measure.map_dirac' hm0,
        Measure.dirac_bind (obsTrajectoryKernel 0 _).measurable, obsTrajectoryKernel_zero]
      exact ((congrArg (Measure.map _) (sideCtTimeObserver_apply Bool Bool Bool Bool ℕ x₀)).trans
        (Measure.map_dirac' (measurable_finZeroCases_local (α := fun _ : Fin 1 ↦ Bool × ℕ))
          (x₀.2.2.2.1, x₀.2.2.2.2))).trans (by
            congr 1; funext i; rcases Fin.eq_zero i with rfl; rfl)
    have hlaw₀ : transcriptLaw
        (sideEncExperiment (sidePiCtTime Bool Bool Bool Bool ℕ) sideWorld0State 0) πt =
        Measure.dirac (fun _ : Fin 1 ↦ (sideWorld0State.2.2.2.1, sideWorld0State.2.2.2.2)) :=
      (transcriptLaw_def
        (sideEncExperiment (sidePiCtTime Bool Bool Bool Bool ℕ) sideWorld0State 0) πt).trans
        (hlaw sideWorld0State)
    have hlaw₁ : transcriptLawOn (rfl :
          (sideEncExperiment (sidePiCtTime Bool Bool Bool Bool ℕ) sideWorld0State 0).T =
            (sideEncExperiment (sidePiCtTime Bool Bool Bool Bool ℕ) sideWorld1State 0).T)
        (rfl : (sidePiCtTime Bool Bool Bool Bool ℕ) = (sidePiCtTime Bool Bool Bool Bool ℕ))
        (sideEncExperiment (sidePiCtTime Bool Bool Bool Bool ℕ) sideWorld1State 0).x₀
        (sideEncExperiment (sidePiCtTime Bool Bool Bool Bool ℕ) sideWorld1State 0).K πt =
        Measure.dirac (fun _ : Fin 1 ↦ (sideWorld1State.2.2.2.1, sideWorld1State.2.2.2.2)) :=
      (transcriptLawOn_rfl
        (sideEncExperiment (sidePiCtTime Bool Bool Bool Bool ℕ) sideWorld1State 0).x₀
        (sideEncExperiment (sidePiCtTime Bool Bool Bool Bool ℕ) sideWorld1State 0).K πt).trans
        (hlaw sideWorld1State)
    have hms : MeasurableSingletonClass (πt 0).1.Out :=
      inferInstanceAs (MeasurableSingletonClass (Bool × ℕ))
    exact oqsgAdvantage_eq_one_of_dirac_ne
      (sideEncExperiment (sidePiCtTime Bool Bool Bool Bool ℕ) sideWorld0State 0)
      (sideEncExperiment (sidePiCtTime Bool Bool Bool Bool ℕ) sideWorld1State 0)
      rfl rfl πt _ _ hlaw₀ hlaw₁ 0
      (fun h ↦ by
        rw [sideWorld0State_def, sideWorld1State_def] at h
        have h2 := congrArg Prod.snd h; simp [sideExecTime_apply] at h2)

end SideChannelEncryption

/-! ### Case Study: Telemetry Design in a Controlled Plant -/

section ControlledPlantTelemetry

/-- Plant dynamics matrix `A = !![1, 1; 0, 1]`, so `(x_s', x_h') = (x_s + x_h, x_h)`. -/
def plantA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i.1, j.1 with
  | 0, 0 => 1 | 0, 1 => 1 | 1, 1 => 1 | _, _ => 0

/-- Definitional unfolding of `plantA`. -/
theorem plantA_def : plantA = Matrix.of fun i j : Fin 2 ↦ match i.1, j.1 with
  | 0, 0 => (1 : ℝ) | 0, 1 => 1 | 1, 1 => 1 | _, _ => 0 := by rfl

/-- Entrywise evaluation of `plantA`. -/
@[simp, grind =] theorem plantA_apply (i j : Fin 2) :
    plantA i j = match i.1, j.1 with | 0, 0 => 1 | 0, 1 => 1 | 1, 1 => 1 | _, _ => 0 := by rfl

/-- Coordinate action `plantA *ᵥ x = ![x 0 + x 1, x 1]`. -/
@[simp, grind =] theorem plantA_mulVec (x : Fin 2 → ℝ) : plantA *ᵥ x = ![x 0 + x 1, x 1] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Public single-row sensor matrix `C₀ = ![![1, 0]]` observing only `x_s`. -/
def plantC0 : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j.1 = 0 then 1 else 0

/-- Definitional unfolding of `plantC0`. -/
theorem plantC0_def :
    plantC0 = Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j.1 = 0 then (1 : ℝ) else 0 := by rfl

/-- Entrywise evaluation of `plantC0`. -/
@[simp, grind =] theorem plantC0_apply (i : Fin 1) (j : Fin 2) :
    plantC0 i j = if j.1 = 0 then 1 else 0 := by rfl

/-- Coordinate action `plantC0 *ᵥ x = ![x 0]`. -/
@[simp, grind =] theorem plantC0_mulVec (x : Fin 2 → ℝ) : plantC0 *ᵥ x = ![x 0] := by
  ext i; fin_cases i; simp [Matrix.mulVec, dotProduct]

/-- Additional sensor row `c = ![0, 1]` directly observing the hidden coordinate `x_h`. -/
def plantHiddenRow : Fin 2 → ℝ := ![0, 1]

/-- Definitional unfolding of `plantHiddenRow`. -/
theorem plantHiddenRow_def : plantHiddenRow = ![0, 1] := by rfl

/-- Entrywise evaluation of `plantHiddenRow`. -/
@[simp, grind =] theorem plantHiddenRow_apply (i : Fin 2) :
    plantHiddenRow i = if i = 1 then 1 else 0 := by fin_cases i <;> simp [plantHiddenRow_def]

/-- Augmented sensor matrix `C₁ = appendRow plantC0 plantHiddenRow`. -/
def plantC1 : Matrix (Fin 2) (Fin 2) ℝ := appendRow plantC0 plantHiddenRow

/-- Definitional unfolding of `plantC1`. -/
theorem plantC1_def : plantC1 = appendRow plantC0 plantHiddenRow := by rfl

/-- Entrywise evaluation of `plantC1`. -/
@[simp, grind =] theorem plantC1_apply (i j : Fin 2) :
    plantC1 i j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [plantC1_def, appendRow_apply]

/-- Coordinate action `plantC1 *ᵥ x = x`. -/
@[simp, grind =] theorem plantC1_mulVec (x : Fin 2 → ℝ) : plantC1 *ᵥ x = x := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- At horizon `T = 0`, the public sensor kernel `ker 𝒪₀(plantC0)` is `span {![0, 1]}`. -/
theorem ker_plantC0_zero_eq_span :
    LinearMap.ker (observabilityTrajectoryMap plantA plantC0 0) =
      Submodule.span ℝ ({plantHiddenRow} : Set (Fin 2 → ℝ)) := by
  ext v; rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  refine ⟨fun hv ↦ ?_, ?_⟩
  · have h0 := congrFun (congrFun hv 0) 0
    simp only [observabilityTrajectoryMap_apply, Fin.val_zero, pow_zero, Matrix.one_mulVec,
      plantC0_mulVec, Matrix.cons_val_zero, Pi.zero_apply] at h0
    refine ⟨v 1, ?_⟩; ext i; fin_cases i <;> simp [h0]
  · rintro ⟨a, rfl⟩; ext t i; fin_cases t; fin_cases i; simp [Matrix.mulVec, dotProduct]

/-- Even when `![x_s, x_h]` and `![x_s, 0]` match under `plantC0`, `x_h` drives `x_s` at `t = 1`. -/
theorem plant_hidden_drives_safety (x_s x_h : ℝ) :
    ¬ IsEqualityReflecting (observabilityTrajectoryMap plantA plantC0 0) ∧
      observabilityTrajectoryMap plantA plantC0 0 ![x_s, x_h] =
        observabilityTrajectoryMap plantA plantC0 0 ![x_s, 0] ∧
      (ltiStateTrajectory (m := 1) (q := 1) plantA 0 0 ![x_s, x_h] 0 0 1) 0 = x_s + x_h := by
  refine ⟨?_, ?_, by simp [ltiStateTrajectory_succ, ltiStateTrajectory_zero]⟩
  · rw [(observability_eq_equality_reflection plantA plantC0 0).1, ker_plantC0_zero_eq_span]
    intro hbot
    have hmem : plantHiddenRow ∈ Submodule.span ℝ ({plantHiddenRow} : Set (Fin 2 → ℝ)) :=
      Submodule.subset_span (Set.mem_singleton _)
    rw [hbot, Submodule.mem_bot] at hmem
    have h1 := congrFun hmem 1; simp at h1
  · ext t i; fin_cases t; fin_cases i; simp

/-- Adding `plantHiddenRow` collapses the kernel to `⊥`, refines the sample partition from `⊤` to
`⊥`, and makes the Gaussian output gap strictly positive. -/
theorem plantC1_collapses_ker_and_gap {σ : ℝ} (hσ : σ ≠ 0) (x_s : ℝ) {x_h : ℝ}
    (hx_h : x_h ≠ 0) :
    let x : Fin 2 → Fin 2 → ℝ := ![(0 : Fin 2 → ℝ), plantHiddenRow]
    LinearMap.ker (observabilityTrajectoryMap plantA plantC1 0) <
        LinearMap.ker (observabilityTrajectoryMap plantA plantC0 0) ∧
      LinearMap.ker (observabilityTrajectoryMap plantA plantC1 0) = ⊥ ∧
      IsEqualityReflecting (observabilityTrajectoryMap plantA plantC1 0) ∧
      (observabilityStackMatrix plantA plantC1 0).rank = 2 ∧
      Finpartition.ker (fun i ↦ observabilityTrajectoryMap plantA plantC1 0 (x i)) <
        Finpartition.ker (fun i ↦ observabilityTrajectoryMap plantA plantC0 0 (x i)) ∧
      Finpartition.ker (fun i ↦ observabilityTrajectoryMap plantA plantC0 0 (x i)) = ⊤ ∧
      Finpartition.ker (fun i ↦ observabilityTrajectoryMap plantA plantC1 0 (x i)) = ⊥ ∧
      gaussianObsGap plantA plantC0 0 ((σ ^ 2) • (1 : Matrix _ _ ℝ)) ![x_s, x_h] ![x_s, 0] = 0 ∧
      0 < gaussianObsGap plantA plantC1 0
        ((σ ^ 2) • (1 : Matrix _ _ ℝ)) ![x_s, x_h] ![x_s, 0] := by
  intro x
  have hv : plantHiddenRow ∈ LinearMap.ker (observabilityTrajectoryMap plantA plantC0 0) := by
    rw [ker_plantC0_zero_eq_span]; exact Submodule.subset_span (Set.mem_singleton _)
  have ht : ∃ t : Fin 1, plantHiddenRow ⬝ᵥ (plantA ^ (t : ℕ) *ᵥ plantHiddenRow) ≠ 0 :=
    ⟨0, by simp [dotProduct]⟩
  have hlt : LinearMap.ker (observabilityTrajectoryMap plantA plantC1 0) <
      LinearMap.ker (observabilityTrajectoryMap plantA plantC0 0) := by
    rw [plantC1_def]; exact sensor_row_improvement plantA plantC0 plantHiddenRow 0 hv ht
  have hker : LinearMap.ker (observabilityTrajectoryMap plantA plantC1 0) = ⊥ := by
    rw [eq_bot_iff]; intro v hv_ker; rw [LinearMap.mem_ker] at hv_ker
    have h0 := congrFun hv_ker 0
    simp only [observabilityTrajectoryMap_apply, Fin.val_zero, pow_zero, Matrix.one_mulVec,
      plantC1_mulVec, Pi.zero_apply] at h0
    rw [Submodule.mem_bot]; exact h0
  obtain ⟨_, hplt, hptop, hpbot⟩ :=
    sensor_row_improvement_partition_pair plantA plantC0 plantHiddenRow 0 hv ht
  rw [← plantC1_def] at hplt hpbot
  have hdiff_ker : ![x_s, x_h] - ![x_s, 0] ∈
      LinearMap.ker (observabilityTrajectoryMap plantA plantC0 0) := by
    rw [ker_plantC0_zero_eq_span, Submodule.mem_span_singleton]
    exact ⟨x_h, by ext i; fin_cases i <;> simp⟩
  have hdiff_row : ∃ t : Fin 1,
      plantHiddenRow ⬝ᵥ (plantA ^ (t : ℕ) *ᵥ (![x_s, x_h] - ![x_s, 0])) ≠ 0 :=
    ⟨0, by simp [dotProduct, hx_h]⟩
  let I₂ : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ := 1
  have hpos_cov : ((σ ^ 2) • I₂).PosDef := Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)
  obtain ⟨hg0, hglt⟩ := gaussianObsGap_lt_appendRow_of_mem_ker plantA plantC0 0 plantHiddenRow
    ((σ ^ 2) • 1) hpos_cov hdiff_ker hdiff_row
  rw [← plantC1_def] at hglt
  exact ⟨hlt, hker, (observability_eq_equality_reflection plantA plantC1 0).1.mpr hker,
    (observability_eq_equality_reflection plantA plantC1 0).2.1.mp hker,
    hplt, hptop, hpbot, hg0, by linarith⟩

/-- Measurability of the public sensor map `x ↦ plantC0 *ᵥ x`. -/
@[fun_prop] theorem measurable_plantC0_mulVec : Measurable (fun x : Fin 2 → ℝ ↦ plantC0 *ᵥ x) := by
  refine measurable_pi_iff.2 fun i ↦ ?_; fin_cases i
  simp only [plantC0_mulVec, Matrix.cons_val_fin_one]; exact measurable_pi_apply 0

/-- Measurability of the hidden-row sensor map `x ↦ ![plantHiddenRow ⬝ᵥ x]`. -/
@[fun_prop] theorem measurable_plantHiddenRow_dot :
    Measurable (fun x : Fin 2 → ℝ ↦ ![plantHiddenRow ⬝ᵥ x]) := by
  refine measurable_pi_iff.2 fun i ↦ ?_; fin_cases i
  simp only [Matrix.cons_val_fin_one, dotProduct, Fin.sum_univ_two, plantHiddenRow_apply,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, zero_add, one_mul]
  exact measurable_pi_apply 1

/-- Public sensor observer channel `x ↦ plantC0 *ᵥ x`. -/
@[expose] noncomputable def plantPublicObserver : ObserverChannel (Fin 2 → ℝ) where
  Out := Fin 1 → ℝ
  kernel := Kernel.deterministic (fun x : Fin 2 → ℝ ↦ plantC0 *ᵥ x) measurable_plantC0_mulVec

/-- Definitional unfolding of `plantPublicObserver`. -/
theorem plantPublicObserver_def : plantPublicObserver =
    { Out := Fin 1 → ℝ
      kernel := Kernel.deterministic (fun x : Fin 2 → ℝ ↦ plantC0 *ᵥ x)
        measurable_plantC0_mulVec } := by rfl

/-- Pointwise evaluation of `plantPublicObserver.kernel`. -/
@[simp, grind =] theorem plantPublicObserver_apply (x : Fin 2 → ℝ) :
    plantPublicObserver.kernel x = Measure.dirac (plantC0 *ᵥ x) :=
  Kernel.deterministic_apply measurable_plantC0_mulVec x

/-- Hidden-coordinate sensor observer channel `x ↦ ![plantHiddenRow ⬝ᵥ x]`. -/
@[expose] noncomputable def plantHiddenRowObserver : ObserverChannel (Fin 2 → ℝ) where
  Out := Fin 1 → ℝ
  kernel := Kernel.deterministic (fun x : Fin 2 → ℝ ↦ ![plantHiddenRow ⬝ᵥ x])
    measurable_plantHiddenRow_dot

/-- Definitional unfolding of `plantHiddenRowObserver`. -/
theorem plantHiddenRowObserver_def : plantHiddenRowObserver =
    { Out := Fin 1 → ℝ
      kernel := Kernel.deterministic (fun x : Fin 2 → ℝ ↦ ![plantHiddenRow ⬝ᵥ x])
        measurable_plantHiddenRow_dot } := by rfl

/-- Pointwise evaluation of `plantHiddenRowObserver.kernel`. -/
@[simp, grind =] theorem plantHiddenRowObserver_apply (x : Fin 2 → ℝ) :
    plantHiddenRowObserver.kernel x = Measure.dirac ![plantHiddenRow ⬝ᵥ x] :=
  Kernel.deterministic_apply measurable_plantHiddenRow_dot x

/-- Public plant observer class `{plantPublicObserver}`. -/
noncomputable def plantPi0 : Set (ObserverChannel (Fin 2 → ℝ)) := {plantPublicObserver}

/-- Definitional unfolding of `plantPi0`. -/
theorem plantPi0_def : plantPi0 = {plantPublicObserver} := by rfl

/-- Augmented plant observer class `{plantPublicObserver, plantHiddenRowObserver}`. -/
noncomputable def plantPi1 : Set (ObserverChannel (Fin 2 → ℝ)) :=
  plantPi0 ∪ {plantHiddenRowObserver}

/-- Definitional unfolding of `plantPi1`. -/
theorem plantPi1_def : plantPi1 = plantPi0 ∪ {plantHiddenRowObserver} := by rfl

/-- `plantPi0` is a Markov observer class. -/
theorem isMarkovObserverClass_plantPi0 : IsMarkovObserverClass plantPi0 := by
  rw [isMarkovObserverClass_iff]; intro π hπ
  rw [plantPi0_def, Set.mem_singleton_iff] at hπ; subst hπ
  rw [plantPublicObserver_def]; infer_instance

/-- `plantPi1` is a Markov observer class. -/
theorem isMarkovObserverClass_plantPi1 : IsMarkovObserverClass plantPi1 := by
  rw [isMarkovObserverClass_iff]; intro π hπ
  rw [plantPi1_def, plantPi0_def, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_singleton_iff] at hπ
  rcases hπ with rfl | rfl
  · rw [plantPublicObserver_def]; infer_instance
  · rw [plantHiddenRowObserver_def]; infer_instance

/-- `plantPi0` equivalence characterizes equality of `x_s = x 0`. -/
@[grind =] theorem obsEquiv_plantPi0_iff (x x' : Fin 2 → ℝ) :
    ObsEquiv plantPi0 x x' ↔ x 0 = x' 0 := by
  rw [obsEquiv_iff, plantPi0_def]
  simp only [Set.mem_singleton_iff, forall_eq, plantPublicObserver_apply]
  exact (dirac_eq_dirac_iff_local _ _).trans
    ⟨fun h ↦ by simpa using congrFun h 0, fun h ↦ by ext i; fin_cases i; simp [h]⟩

/-- `plantPi1` equivalence collapses to raw state equality `x = x'`. -/
@[grind =] theorem obsEquiv_plantPi1_iff (x x' : Fin 2 → ℝ) :
    ObsEquiv plantPi1 x x' ↔ x = x' := by
  rw [obsEquiv_iff, plantPi1_def, plantPi0_def]
  simp only [Set.mem_union, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    plantPublicObserver_apply, plantHiddenRowObserver_apply]
  refine (and_congr (dirac_eq_dirac_iff_local _ _) (dirac_eq_dirac_iff_local _ _)).trans ?_
  refine ⟨?_, by rintro rfl; exact ⟨rfl, rfl⟩⟩
  rintro ⟨h0, h1⟩; ext i; fin_cases i
  · simpa using congrFun h0 0
  · simpa [dotProduct, Fin.sum_univ_two] using congrFun h1 0

/-- Measurability of the linear plant transition `x ↦ plantA *ᵥ x`. -/
@[fun_prop] theorem measurable_plantA_mulVec : Measurable (fun x : Fin 2 → ℝ ↦ plantA *ᵥ x) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  fin_cases i <;>
    simp only [plantA_mulVec, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    fun_prop

/-- Deterministic plant transition kernel `x ↦ δ_{plantA *ᵥ x}`. -/
noncomputable def plantKernel : Kernel (Fin 2 → ℝ) (Fin 2 → ℝ) :=
  Kernel.deterministic (fun x : Fin 2 → ℝ ↦ plantA *ᵥ x) measurable_plantA_mulVec

/-- Definitional unfolding of `plantKernel`. -/
theorem plantKernel_def : plantKernel =
    Kernel.deterministic (fun x : Fin 2 → ℝ ↦ plantA *ᵥ x) measurable_plantA_mulVec := by rfl

/-- Pointwise evaluation of `plantKernel`. -/
@[simp, grind =] theorem plantKernel_apply (x : Fin 2 → ℝ) :
    plantKernel x = Measure.dirac (plantA *ᵥ x) :=
  Kernel.deterministic_apply measurable_plantA_mulVec x

/-- Under `plantPi0`, `plantKernel` is not quotient-compatible, whereas under `plantPi1` it is
quotient-compatible and detects any `x_h ≠ 0` immediately. -/
theorem plant_telemetry_compatibility_and_detection (x_s : ℝ) {x_h : ℝ} (hx_h : x_h ≠ 0) :
    ¬ IsQuotientCompatible plantPi0 plantKernel ∧
      IsQuotientCompatible plantPi1 plantKernel ∧
      observerDist plantPi0 ![x_s, x_h] ![x_s, 0] = 0 ∧
      observerDist plantPi1 ![x_s, x_h] ![x_s, 0] = 1 := by
  have : MeasurableSingletonClass plantHiddenRowObserver.Out :=
    inferInstanceAs (MeasurableSingletonClass (Fin 1 → ℝ))
  have hobs : ObsEquiv plantPi0 ![x_s, x_h] ![x_s, 0] :=
    (obsEquiv_plantPi0_iff ![x_s, x_h] ![x_s, 0]).2 rfl
  refine ⟨?_, ?_, observerDist_eq_zero_of_obsEquiv isMarkovObserverClass_plantPi0 hobs, ?_⟩
  · rw [isQuotientCompatible_iff]; intro hcomp
    have hmap := hcomp ![0, 0] ![0, 1] ((obsEquiv_plantPi0_iff ![0, 0] ![0, 1]).2 rfl)
    have hS : MeasurableSet (quotientMap plantPi0 ⁻¹' {quotientMap plantPi0 ![0, 0]}) := by
      have heq : quotientMap plantPi0 ⁻¹' {quotientMap plantPi0 ![0, 0]} =
          (fun x : Fin 2 → ℝ ↦ x 0) ⁻¹' {0} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, quotientMap_eq_iff,
          obsEquiv_plantPi0_iff, Matrix.cons_val_zero, eq_comm]
      rw [heq]; exact (measurableSet_singleton 0).preimage (measurable_pi_apply 0)
    have hSq : MeasurableSet
        ({quotientMap plantPi0 ![0, 0]} : Set (ObsQuotient (Fin 2 → ℝ) plantPi0)) := hS
    have hm1 := congrArg (fun μ ↦ μ {quotientMap plantPi0 ![0, 0]}) hmap
    rw [plantKernel_apply, plantKernel_apply,
      Measure.map_apply (measurable_quotientMap plantPi0) hSq,
      Measure.map_apply (measurable_quotientMap plantPi0) hSq,
      Measure.dirac_apply' _ hS, Measure.dirac_apply' _ hS] at hm1
    have h00 : plantA *ᵥ ![0, 0] ∈ quotientMap plantPi0 ⁻¹' {quotientMap plantPi0 ![0, 0]} := by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, plantA_mulVec,
        Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
    have h01 : plantA *ᵥ ![0, 1] ∉ quotientMap plantPi0 ⁻¹' {quotientMap plantPi0 ![0, 0]} := by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, quotientMap_eq_iff,
        obsEquiv_plantPi0_iff, plantA_mulVec, Matrix.cons_val_zero, zero_add]
      exact one_ne_zero
    rw [Set.indicator_of_mem h00, Set.indicator_of_notMem h01] at hm1
    exact one_ne_zero hm1
  · rw [isQuotientCompatible_iff]; intro x x' hxx'
    rw [obsEquiv_plantPi1_iff] at hxx'; subst hxx'; rfl
  · refine observerDist_eq_one_of_probTvDist_eq_one isMarkovObserverClass_plantPi1
      plantHiddenRowObserver
      (by rw [plantPi1_def]; exact Set.mem_union_right _ (Set.mem_singleton _)) ?_
    rw [plantHiddenRowObserver_apply, plantHiddenRowObserver_apply]
    refine probTvDist_dirac_ne fun h ↦ hx_h ?_
    simpa [dotProduct, plantHiddenRow_apply, Fin.sum_univ_two] using congrFun h 0

end ControlledPlantTelemetry

end Papers.arxiv_2607_03610
