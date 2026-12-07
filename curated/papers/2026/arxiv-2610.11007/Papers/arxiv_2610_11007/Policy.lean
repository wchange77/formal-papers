module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zexuan Liu, Yuning Yang, Tiancheng Zhao,
   "Curating Always-Loaded Context for LLM Agents: A Capacitated Assortment Model with Censored
   Feedback", arXiv:2610.11007 (v1), https://arxiv.org/abs/2610.11007. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Papers.arxiv_2610_11007.Observation.Channel
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-Horizon Adaptive Curation Policies, Trajectory Laws, and Regret

Formalizes finite-horizon randomized and deterministic curation policies, induced trajectory
probability laws via Markov-kernel composition-products, stopping-event trajectory agreement,
epoch and edit-cap accounting, capped optimal value $R(S^\star)$, maximum per-session loss
$\Delta_{\max}$, and finite-horizon expected regret $\mathrm{Reg}_T$ from Sections 4.2 and 4.4 and
Appendices C.3 and C.5 of Zexuan Liu, Yuning Yang, and Tiancheng Zhao, *Curating Always-Loaded
Context for LLM Agents: A Capacitated Assortment Model with Censored Feedback*
(`arXiv:2610.11007v1`), under standard Lean axioms.

## Main declarations

- `Trajectory`, `playedFile`, `prefixTrajectory`, `prefixPreObs`: finite-horizon file-observation
  history types and measurable coordinate/prefix projections.
- `AdaptivePolicy`, `AdaptivePolicy.ofDeterministic`, `sessionKernelOf`, `obsSessionMeasure`,
  `obsSessionKernel`, `magSessionMeasure`, `magSessionKernel`: Markov policy kernels from past
  histories to played files and single-session observation kernels under censored and magnitude
  feedback.
- `preObsMeasure`, `trajMeasure`, `AllFilesGood`, `PreObsGood`, `trajMeasure_noHit_eq`: induced
  trajectory probability measure and trajectory law invariance up to the first session playing a
  distinguished instruction.
- `epochOfSession`, `epochSessions`, `stepEdits`, `stepAdditions`, `IsEpochEditCapped`,
  `IsEpochAdditionCapped`: epoch index $e(t) = \lceil t / L \rceil$, symmetric-difference edit
  counts, addition counts, and per-epoch edit/addition caps from the empty initial file.
- `optValue`, `maxSessionLoss`, `policyRegret`: capped optimal value $R(S^\star)$, maximum
  per-session suboptimality $\Delta_{\max}$, and expected horizon-$T$ regret $\mathrm{Reg}_T$.

## Source correspondence

- Adaptive curation policies, epochs, edit caps, $\Delta_{\max}$, and $\mathrm{Reg}_T$:
  Section 4.4 (`\label{sec:editcap}`) and Appendix C.3 (`\label{app:deletion}`,
  `\label{prop:magnitude}`).
- Trajectory law factorization and first-play stopping event $\{\sigma_j > t\}$:
  Appendix C.5 (`\label{app:regret}`, proof of `\label{thm:lower}`).

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2610_11007

/-! ### Finite-Horizon Trajectories and Projections -/

/-- Finite-horizon history `(S_0, O_0, ..., S_{t-1}, O_{t-1})` of played files and session
observations over `t` completed sessions. -/
@[expose]
def Trajectory (Obs : Type*) : ℕ → Type _
  | 0 => PUnit
  | t + 1 => (Trajectory Obs t × Finset ℕ) × Obs

/-- Product measurable space on `Trajectory Obs t`. -/
@[instance_reducible]
instance instMeasurableSpaceTrajectory (Obs : Type*) [MeasurableSpace Obs] :
    (t : ℕ) → MeasurableSpace (Trajectory Obs t)
  | 0 => inferInstanceAs (MeasurableSpace PUnit)
  | t + 1 =>
      let _ := instMeasurableSpaceTrajectory Obs t
      inferInstanceAs (MeasurableSpace ((Trajectory Obs t × Finset ℕ) × Obs))

/-- Extract the file $S_u$ played in 0-indexed session `u` from a horizon-`T` trajectory (`∅` when
`T ≤ u`). -/
def playedFile {Obs : Type*} : (T u : ℕ) → Trajectory Obs T → Finset ℕ
  | 0, _ => fun _ ↦ ∅
  | T + 1, u => fun ω ↦
      if u = T then ω.1.2 else playedFile T u ω.1.1

/-- At the last session `T` of a `(T + 1)`-session trajectory, `playedFile` returns `ω.1.2`. -/
@[simp]
theorem playedFile_succ_self {Obs : Type*} (T : ℕ) (ω : Trajectory Obs (T + 1)) :
    playedFile (T + 1) T ω = ω.1.2 := by
  simp [playedFile]

/-- At an earlier session `u < T`, `playedFile (T + 1) u` factors through `ω.1.1`. -/
theorem playedFile_succ_of_lt {Obs : Type*} {T u : ℕ} (hu : u < T)
    (ω : Trajectory Obs (T + 1)) :
    playedFile (T + 1) u ω = playedFile T u ω.1.1 := by
  have hne : u ≠ T := ne_of_lt hu
  simp [playedFile, hne]

/-- Outside the horizon (`T ≤ u`), `playedFile T u` returns `∅`. -/
theorem playedFile_of_le {Obs : Type*} :
    ∀ {T u : ℕ}, T ≤ u → ∀ ω : Trajectory Obs T, playedFile T u ω = ∅
  | 0, _, _, _ => by unfold playedFile; rfl
  | T + 1, u, hTu, ω => by
      have hne : u ≠ T := by omega
      simp only [playedFile, hne, ↓reduceIte]
      exact playedFile_of_le (by omega) ω.1.1

/-- Coordinate map `playedFile T u` is measurable for every `T` and `u`. -/
theorem measurable_playedFile {Obs : Type*} [MeasurableSpace Obs] :
    (T u : ℕ) → Measurable (playedFile (Obs := Obs) T u)
  | 0, _ => measurable_const
  | T + 1, u => by
      unfold playedFile
      split_ifs
      · exact measurable_snd.comp measurable_fst
      · exact (measurable_playedFile T u).comp (measurable_fst.comp measurable_fst)

/-- Coordinate observation `O_u` extracted from a horizon-`T` trajectory (`dflt` when `T ≤ u`). -/
def trajObsDflt {Obs : Type*} (dflt : Obs) : (T u : ℕ) → Trajectory Obs T → Obs
  | 0, _ => fun _ ↦ dflt
  | T + 1, u => fun ω ↦ if u = T then ω.2 else trajObsDflt dflt T u ω.1.1

/-- At the last session `T` of a `(T + 1)`-session trajectory, `trajObsDflt` returns `ω.2`. -/
@[simp]
theorem trajObsDflt_succ_self {Obs : Type*} (dflt : Obs) (T : ℕ) (ω : Trajectory Obs (T + 1)) :
    trajObsDflt dflt (T + 1) T ω = ω.2 := by
  simp [trajObsDflt]

/-- At an earlier session `u < T`, `trajObsDflt dflt (T + 1) u` factors through `ω.1.1`. -/
theorem trajObsDflt_succ_of_lt {Obs : Type*} (dflt : Obs) {T u : ℕ} (hu : u < T)
    (ω : Trajectory Obs (T + 1)) :
    trajObsDflt dflt (T + 1) u ω = trajObsDflt dflt T u ω.1.1 := by
  have hne : u ≠ T := ne_of_lt hu
  simp [trajObsDflt, hne]

/-- Outside the horizon (`T ≤ u`), `trajObsDflt` returns `dflt`. -/
theorem trajObsDflt_of_le {Obs : Type*} (dflt : Obs) :
    ∀ {T u : ℕ}, T ≤ u → ∀ ω : Trajectory Obs T, trajObsDflt dflt T u ω = dflt
  | 0, _, _, _ => by unfold trajObsDflt; rfl
  | T + 1, u, hTu, ω => by
      have hne : u ≠ T := by omega
      simp only [trajObsDflt, hne, ↓reduceIte]
      exact trajObsDflt_of_le dflt (by omega) ω.1.1

/-- Coordinate map `trajObsDflt dflt T u` is measurable for every `T` and `u`. -/
theorem measurable_trajObsDflt {Obs : Type*} [MeasurableSpace Obs] (dflt : Obs) :
    (T u : ℕ) → Measurable (trajObsDflt dflt T u)
  | 0, _ => measurable_const
  | T + 1, u => by
      unfold trajObsDflt
      split_ifs
      · exact measurable_snd
      · exact (measurable_trajObsDflt dflt T u).comp (measurable_fst.comp measurable_fst)

/-- Prefix trajectory projection from `Trajectory Obs T` to `Trajectory Obs t` for `t ≤ T`. -/
def prefixTrajectory {Obs : Type*} : ∀ {T t : ℕ}, t ≤ T → Trajectory Obs T → Trajectory Obs t
  | _, 0, _, _ => PUnit.unit
  | T + 1, t + 1, ht, ω =>
      if hEq : t = T then hEq ▸ ω
      else prefixTrajectory (Nat.lt_succ_iff.mp (lt_of_le_of_ne ht (by omega))) ω.1.1

/-- `prefixTrajectory ht` is measurable. -/
theorem measurable_prefixTrajectory {Obs : Type*} [MeasurableSpace Obs] :
    ∀ {T t : ℕ} (ht : t ≤ T), Measurable (prefixTrajectory (Obs := Obs) ht)
  | _, 0, _ => by
      have : Subsingleton (Trajectory Obs 0) := inferInstanceAs (Subsingleton PUnit)
      intro s _
      rcases Set.eq_empty_or_nonempty s with rfl | ⟨y, hy⟩
      · simp
      · have hEq : s = Set.univ := Set.eq_univ_iff_forall.mpr fun z ↦ Subsingleton.elim z y ▸ hy
        simp [hEq]
  | T + 1, t + 1, ht => by
      by_cases hEq : t = T
      · subst hEq
        have hFun : prefixTrajectory (Obs := Obs) ht = id := by
          funext ω; simp [prefixTrajectory]
        rw [hFun]; exact measurable_id
      · have ht' : t + 1 ≤ T := Nat.lt_succ_iff.mp (lt_of_le_of_ne ht (by omega))
        have hFun : prefixTrajectory (Obs := Obs) ht =
            prefixTrajectory ht' ∘ (fun ω : Trajectory Obs (T + 1) ↦ ω.1.1) := by
          funext ω; simp [prefixTrajectory, hEq]
        rw [hFun]
        exact (measurable_prefixTrajectory ht').comp (measurable_fst.comp measurable_fst)

/-- Prefix-invariance of `trajObsDflt` for `u < t ≤ T`. -/
theorem trajObsDflt_prefixTrajectory {Obs : Type*} (dflt : Obs) :
    ∀ {T t u : ℕ} (ht : t ≤ T), u < t → ∀ (ω : Trajectory Obs T),
      trajObsDflt dflt t u (prefixTrajectory ht ω) = trajObsDflt dflt T u ω
  | _, 0, _, _, hu, _ => absurd hu (Nat.not_lt_zero _)
  | T + 1, t + 1, u, ht, hu, ω => by
      by_cases hEq : t = T
      · subst hEq
        simp [prefixTrajectory]
      · have hStep : prefixTrajectory ht ω =
            prefixTrajectory (Nat.lt_succ_iff.mp (lt_of_le_of_ne ht (by omega))) ω.1.1 := by
          simp [prefixTrajectory, hEq]
        rw [hStep, trajObsDflt_prefixTrajectory dflt _ hu ω.1.1,
          trajObsDflt_succ_of_lt dflt (lt_of_lt_of_le hu (by omega))]

/-! ### Adaptive Policies and Session Observation Kernels -/

/-- Randomized adaptive curation policy over observation space `Obs`, assigning to each 0-indexed
session `t` a Markov kernel from completed `t`-session histories to the next played file $S_t$. -/
structure AdaptivePolicy (Obs : Type*) [MeasurableSpace Obs] where
  /-- Transition kernel selecting $S_t$ from `(S_0, O_0, ..., S_{t-1}, O_{t-1})`. -/
  step : (t : ℕ) → Kernel (Trajectory Obs t) (Finset ℕ)
  /-- Each step kernel is a Markov kernel. -/
  isMarkov : ∀ t, IsMarkovKernel (step t)

attribute [instance] AdaptivePolicy.isMarkov

/-- Construct an `AdaptivePolicy` from a sequence of deterministic measurable file-selection
rules. -/
noncomputable def AdaptivePolicy.ofDeterministic {Obs : Type*} [MeasurableSpace Obs]
    (f : (t : ℕ) → Trajectory Obs t → Finset ℕ) (hf : ∀ t, Measurable (f t)) :
    AdaptivePolicy Obs where
  step t := Kernel.deterministic (f t) (hf t)
  isMarkov _ := inferInstance

/-- Step kernel of `AdaptivePolicy.ofDeterministic` at round `t`. -/
@[simp]
theorem AdaptivePolicy.ofDeterministic_step {Obs : Type*} [MeasurableSpace Obs]
    (f : (t : ℕ) → Trajectory Obs t → Finset ℕ) (hf : ∀ t, Measurable (f t)) (t : ℕ) :
    (AdaptivePolicy.ofDeterministic f hf).step t = Kernel.deterministic (f t) (hf t) := by
  unfold AdaptivePolicy.ofDeterministic; rfl

/-- Package any family of measures indexed by `Finset ℕ` as a kernel using the countable discrete
measurable structure on `Finset ℕ`. -/
noncomputable def sessionKernelOf {Obs : Type*} [MeasurableSpace Obs]
    (ν : Finset ℕ → Measure Obs) : Kernel (Finset ℕ) Obs where
  toFun := ν
  measurable' := measurable_of_countable ν

/-- Evaluation of `sessionKernelOf` on a file `S`. -/
@[simp]
theorem sessionKernelOf_apply {Obs : Type*} [MeasurableSpace Obs]
    (ν : Finset ℕ → Measure Obs) (S : Finset ℕ) :
    sessionKernelOf ν S = ν S := by
  unfold sessionKernelOf; rfl

/-- `sessionKernelOf ν` is a Markov kernel whenever every `ν S` is a probability measure. -/
instance instIsMarkovKernelSessionKernelOf {Obs : Type*} [MeasurableSpace Obs]
    (ν : Finset ℕ → Measure Obs) [hP : ∀ S, IsProbabilityMeasure (ν S)] :
    IsMarkovKernel (sessionKernelOf ν) :=
  ⟨fun S ↦ by rw [sessionKernelOf_apply]; exact hP S⟩

/-- Single-session censored observation law on `ℕ → ObsSymbol` when file `S` is loaded. -/
noncomputable def obsSessionMeasure (ϖ : FeedbackChannel) (S : Finset ℕ) :
    Measure (ℕ → ObsSymbol) :=
  Measure.infinitePi fun i : ℕ ↦ obsCellMeasure ϖ (decide (i ∈ S)) S i

/-- Definitional unfolding lemma for `obsSessionMeasure`. -/
theorem obsSessionMeasure_def (ϖ : FeedbackChannel) (S : Finset ℕ) :
    obsSessionMeasure ϖ S =
      Measure.infinitePi fun i : ℕ ↦ obsCellMeasure ϖ (decide (i ∈ S)) S i := by
  unfold obsSessionMeasure; rfl

/-- `obsSessionMeasure ϖ S` is a probability measure. -/
instance instIsProbabilityMeasureObsSessionMeasure (ϖ : FeedbackChannel) (S : Finset ℕ) :
    IsProbabilityMeasure (obsSessionMeasure ϖ S) := by
  rw [obsSessionMeasure_def]; infer_instance

/-- Markov kernel of single-session censored observations under channel `ϖ`. -/
noncomputable def obsSessionKernel (ϖ : FeedbackChannel) : Kernel (Finset ℕ) (ℕ → ObsSymbol) :=
  sessionKernelOf (obsSessionMeasure ϖ)

/-- Evaluation of `obsSessionKernel` on a file `S`. -/
@[simp]
theorem obsSessionKernel_apply (ϖ : FeedbackChannel) (S : Finset ℕ) :
    obsSessionKernel ϖ S = obsSessionMeasure ϖ S := by
  unfold obsSessionKernel; exact sessionKernelOf_apply _ S

/-- `obsSessionKernel ϖ` is a Markov kernel. -/
instance instIsMarkovKernelObsSessionKernel (ϖ : FeedbackChannel) :
    IsMarkovKernel (obsSessionKernel ϖ) := by
  unfold obsSessionKernel; exact instIsMarkovKernelSessionKernelOf _

/-- Single-session magnitude-feedback observation law on `ℕ → ObsSymbol × (Unit ⊕ ℝ)` when file `S`
is loaded. -/
noncomputable def magSessionMeasure (ϖ : FeedbackChannel) (laws : GainLaws ϖ) (S : Finset ℕ) :
    Measure (ℕ → ObsSymbol × (Unit ⊕ ℝ)) :=
  Measure.infinitePi fun i : ℕ ↦
    (cellMeasure ϖ laws S i).map (magObserveCell (decide (i ∈ S)))

/-- Definitional unfolding lemma for `magSessionMeasure`. -/
theorem magSessionMeasure_def (ϖ : FeedbackChannel) (laws : GainLaws ϖ) (S : Finset ℕ) :
    magSessionMeasure ϖ laws S =
      Measure.infinitePi fun i : ℕ ↦
        (cellMeasure ϖ laws S i).map (magObserveCell (decide (i ∈ S))) := by
  unfold magSessionMeasure; rfl

/-- `magSessionMeasure ϖ laws S` is a probability measure. -/
instance instIsProbabilityMeasureMagSessionMeasure (ϖ : FeedbackChannel) (laws : GainLaws ϖ)
    (S : Finset ℕ) : IsProbabilityMeasure (magSessionMeasure ϖ laws S) := by
  rw [magSessionMeasure_def]
  have : ∀ i : ℕ, IsProbabilityMeasure
      ((cellMeasure ϖ laws S i).map (magObserveCell (decide (i ∈ S)))) :=
    fun i ↦ ⟨by
      rw [Measure.map_apply (measurable_magObserveCell (decide (i ∈ S))) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
  infer_instance

/-- Markov kernel of single-session magnitude-feedback observations under `(ϖ, laws)`. -/
noncomputable def magSessionKernel (ϖ : FeedbackChannel) (laws : GainLaws ϖ) :
    Kernel (Finset ℕ) (ℕ → ObsSymbol × (Unit ⊕ ℝ)) :=
  sessionKernelOf (magSessionMeasure ϖ laws)

/-- Evaluation of `magSessionKernel` on a file `S`. -/
@[simp]
theorem magSessionKernel_apply (ϖ : FeedbackChannel) (laws : GainLaws ϖ) (S : Finset ℕ) :
    magSessionKernel ϖ laws S = magSessionMeasure ϖ laws S := by
  unfold magSessionKernel; exact sessionKernelOf_apply _ S

/-- `magSessionKernel ϖ laws` is a Markov kernel. -/
instance instIsMarkovKernelMagSessionKernel (ϖ : FeedbackChannel) (laws : GainLaws ϖ) :
    IsMarkovKernel (magSessionKernel ϖ laws) := by
  unfold magSessionKernel; exact instIsMarkovKernelSessionKernelOf _

/-- Two feedback channels that share `(p, q, h, η, δ)` (differing only in `(r^+, r^-)`) induce the
exact same `obsSessionKernel`. -/
theorem obsSessionKernel_eq_of_params_eq {ϖ ϖ' : FeedbackChannel}
    (hp : ϖ.relevanceProb = ϖ'.relevanceProb) (hq : ϖ.compliance = ϖ'.compliance)
    (hh : ϖ.harmProb = ϖ'.harmProb) (heta : ϖ.harmFlagRate = ϖ'.harmFlagRate)
    (hd : ϖ.gapRate = ϖ'.gapRate) :
    obsSessionKernel ϖ = obsSessionKernel ϖ' := by
  ext S s hs
  suffices obsSessionMeasure ϖ S = obsSessionMeasure ϖ' S by simp [this]
  simp only [obsSessionMeasure_def, obsCellMeasure_def, hp, hq, hh, heta, hd]

/-! ### Induced Trajectory Probability Law and Stopping-Event Agreement -/

/-- Joint trajectory law over `t` completed sessions induced by policy `π` and session kernel
`K`. -/
noncomputable def trajMeasure {Obs : Type*} [MeasurableSpace Obs]
    (π : AdaptivePolicy Obs) (K : Kernel (Finset ℕ) Obs) :
    (t : ℕ) → Measure (Trajectory Obs t)
  | 0 => Measure.dirac PUnit.unit
  | t + 1 => (trajMeasure π K t ⊗ₘ π.step t) ⊗ₘ K.comap Prod.snd measurable_snd

/-- Joint law of `(history_t, S_t)` prior to drawing session `t`'s observation. -/
noncomputable def preObsMeasure {Obs : Type*} [MeasurableSpace Obs]
    (π : AdaptivePolicy Obs) (K : Kernel (Finset ℕ) Obs) (t : ℕ) :
    Measure (Trajectory Obs t × Finset ℕ) :=
  trajMeasure π K t ⊗ₘ π.step t

/-- Definitional unfolding of `trajMeasure` at horizon `0`. -/
@[simp]
theorem trajMeasure_zero {Obs : Type*} [MeasurableSpace Obs]
    (π : AdaptivePolicy Obs) (K : Kernel (Finset ℕ) Obs) :
    trajMeasure π K 0 = Measure.dirac PUnit.unit := by
  unfold trajMeasure; rfl

/-- Definitional unfolding of `preObsMeasure`. -/
theorem preObsMeasure_def {Obs : Type*} [MeasurableSpace Obs]
    (π : AdaptivePolicy Obs) (K : Kernel (Finset ℕ) Obs) (t : ℕ) :
    preObsMeasure π K t = trajMeasure π K t ⊗ₘ π.step t := by
  unfold preObsMeasure; rfl

/-- Definitional unfolding of `trajMeasure` at horizon `t + 1`. -/
theorem trajMeasure_succ {Obs : Type*} [MeasurableSpace Obs]
    (π : AdaptivePolicy Obs) (K : Kernel (Finset ℕ) Obs) (t : ℕ) :
    trajMeasure π K (t + 1) = preObsMeasure π K t ⊗ₘ K.comap Prod.snd measurable_snd := by
  unfold trajMeasure preObsMeasure; rfl

/-- `trajMeasure π K t` is a probability measure whenever `K` is a Markov kernel. -/
instance instIsProbabilityMeasureTrajMeasure {Obs : Type*} [MeasurableSpace Obs]
    (π : AdaptivePolicy Obs) (K : Kernel (Finset ℕ) Obs) [IsMarkovKernel K] :
    (t : ℕ) → IsProbabilityMeasure (trajMeasure π K t)
  | 0 => ⟨by
      rw [trajMeasure_zero]
      exact @measure_univ PUnit PUnit.instMeasurableSpace (Measure.dirac PUnit.unit) inferInstance⟩
  | t + 1 => by
      have := instIsProbabilityMeasureTrajMeasure π K t
      have : IsProbabilityMeasure (preObsMeasure π K t) := by
        rw [preObsMeasure_def]; infer_instance
      rw [trajMeasure_succ]
      exact ⟨(Measure.compProd_apply_univ (μ := preObsMeasure π K t)
        (κ := K.comap Prod.snd measurable_snd)).trans measure_univ⟩

/-- `preObsMeasure π K t` is a probability measure whenever `K` is a Markov kernel. -/
instance instIsProbabilityMeasurePreObsMeasure {Obs : Type*} [MeasurableSpace Obs]
    (π : AdaptivePolicy Obs) (K : Kernel (Finset ℕ) Obs) [IsMarkovKernel K] (t : ℕ) :
    IsProbabilityMeasure (preObsMeasure π K t) := by
  rw [preObsMeasure_def]; infer_instance

/-- Marginalizing the final observation of `trajMeasure π K (t + 1)` recovers `preObsMeasure`. -/
@[simp]
theorem fst_trajMeasure_succ {Obs : Type*} [MeasurableSpace Obs]
    (π : AdaptivePolicy Obs) (K : Kernel (Finset ℕ) Obs) [IsMarkovKernel K] (t : ℕ) :
    (trajMeasure π K (t + 1)).fst = preObsMeasure π K t := by
  rw [trajMeasure_succ, Measure.fst_compProd]

/-- Marginalizing the chosen file of `preObsMeasure π K t` recovers `trajMeasure π K t`. -/
@[simp]
theorem fst_preObsMeasure {Obs : Type*} [MeasurableSpace Obs]
    (π : AdaptivePolicy Obs) (K : Kernel (Finset ℕ) Obs) [IsMarkovKernel K] (t : ℕ) :
    (preObsMeasure π K t).fst = trajMeasure π K t := by
  rw [preObsMeasure_def, Measure.fst_compProd]

/-- Event on `Trajectory Obs t` where every played file $S_0, \dots, S_{t-1}$ satisfies `P`. -/
def AllFilesGood {Obs : Type*} (P : Finset ℕ → Prop) : (t : ℕ) → Set (Trajectory Obs t)
  | 0 => Set.univ
  | t + 1 => {ω | ω.1.1 ∈ AllFilesGood P t ∧ P ω.1.2}

/-- Event on `Trajectory Obs t × Finset ℕ` where all past files and the newly chosen file $S_t$
satisfy `P`. -/
def PreObsGood {Obs : Type*} (P : Finset ℕ → Prop) (t : ℕ) :
    Set (Trajectory Obs t × Finset ℕ) :=
  AllFilesGood P t ×ˢ {S | P S}

/-- `AllFilesGood P t` is measurable for every predicate `P` (since `Finset ℕ` is countable and
discrete). -/
theorem measurableSet_allFilesGood {Obs : Type*} [MeasurableSpace Obs] (P : Finset ℕ → Prop) :
    (t : ℕ) → MeasurableSet (AllFilesGood (Obs := Obs) P t)
  | 0 => MeasurableSet.univ
  | t + 1 =>
      ((measurableSet_allFilesGood P t).preimage (measurable_fst.comp measurable_fst)).inter
        ((MeasurableSet.of_discrete (s := {S : Finset ℕ | P S})).preimage
          (measurable_snd.comp measurable_fst))

/-- `PreObsGood P t` is measurable for every predicate `P`. -/
theorem measurableSet_preObsGood {Obs : Type*} [MeasurableSpace Obs] (P : Finset ℕ → Prop)
    (t : ℕ) : MeasurableSet (PreObsGood (Obs := Obs) P t) :=
  (measurableSet_allFilesGood P t).prod MeasurableSet.of_discrete

/-- Membership in `AllFilesGood P T` is equivalent to `P (playedFile T u ω)` for all `u < T`. -/
theorem mem_allFilesGood_iff {Obs : Type*} (P : Finset ℕ → Prop) :
    ∀ (T : ℕ) (ω : Trajectory Obs T),
      ω ∈ AllFilesGood P T ↔ ∀ u < T, P (playedFile T u ω)
  | 0, _ => by simp [AllFilesGood]
  | T + 1, ω => by
      simp only [AllFilesGood, Set.mem_ofPred_eq, mem_allFilesGood_iff P T ω.1.1]
      constructor
      · rintro ⟨hPrev, hLast⟩ u hu
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
        · rw [playedFile_succ_of_lt hlt]; exact hPrev u hlt
        · simpa using hLast
      · intro hAll
        refine ⟨fun u hu ↦ ?_, by simpa using hAll T (Nat.lt_succ_self T)⟩
        have := hAll u (Nat.lt_succ_of_lt hu)
        rwa [playedFile_succ_of_lt hu] at this

private theorem compProd_eq_on_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ μ₂ : Measure α} [SFinite μ₁] [SFinite μ₂]
    {κ₁ κ₂ : Kernel α β} [IsSFiniteKernel κ₁] [IsSFiniteKernel κ₂]
    {A : Set α} (hA : MeasurableSet A)
    (hμ : ∀ E, MeasurableSet E → E ⊆ A → μ₁ E = μ₂ E)
    (hκ : ∀ a ∈ A, κ₁ a = κ₂ a)
    {F : Set (α × β)} (hF : MeasurableSet F) (hFsub : F ⊆ A ×ˢ Set.univ) :
    (μ₁ ⊗ₘ κ₁) F = (μ₂ ⊗ₘ κ₂) F := by
  have hMuRestr : μ₁.restrict A = μ₂.restrict A := by
    ext E hE
    rw [Measure.restrict_apply hE, Measure.restrict_apply hE]
    exact hμ (E ∩ A) (hE.inter hA) Set.inter_subset_right
  rw [Measure.compProd_apply hF, Measure.compProd_apply hF]
  have hZero : ∀ (κ : Kernel α β) (a : α), a ∉ A → κ a (Prod.mk a ⁻¹' F) = 0 := by
    intro κ a ha
    have hEmpty : Prod.mk a ⁻¹' F = ∅ := by
      ext b; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      intro hab; exact ha (hFsub hab).1
    rw [hEmpty, measure_empty]
  have hInt1 : ∫⁻ a, κ₁ a (Prod.mk a ⁻¹' F) ∂μ₁ = ∫⁻ a in A, κ₁ a (Prod.mk a ⁻¹' F) ∂μ₁ := by
    rw [← lintegral_indicator hA]
    refine lintegral_congr fun a ↦ ?_
    by_cases ha : a ∈ A <;> simp [Set.indicator, ha, hZero κ₁ a]
  have hInt2 : ∫⁻ a, κ₂ a (Prod.mk a ⁻¹' F) ∂μ₂ = ∫⁻ a in A, κ₂ a (Prod.mk a ⁻¹' F) ∂μ₂ := by
    rw [← lintegral_indicator hA]
    refine lintegral_congr fun a ↦ ?_
    by_cases ha : a ∈ A <;> simp [Set.indicator, ha, hZero κ₂ a]
  rw [hInt1, hInt2, hMuRestr]
  refine setLIntegral_congr_fun hA fun a ha ↦ ?_
  rw [hκ a ha]

/-- If two Markov session kernels `K₁` and `K₂` agree on all files satisfying `P`, then for every
policy `π`, `trajMeasure π K₁ t` and `trajMeasure π K₂ t` agree on all measurable subsets of
`AllFilesGood P t`. -/
theorem trajMeasure_eq_on_allFilesGood {Obs : Type*} [MeasurableSpace Obs]
    (π : AdaptivePolicy Obs) {K₁ K₂ : Kernel (Finset ℕ) Obs} [IsMarkovKernel K₁]
    [IsMarkovKernel K₂] {P : Finset ℕ → Prop} (hK : ∀ S, P S → K₁ S = K₂ S) :
    ∀ (t : ℕ) {E : Set (Trajectory Obs t)},
      MeasurableSet E → E ⊆ AllFilesGood P t → trajMeasure π K₁ t E = trajMeasure π K₂ t E
  | 0, _, _, _ => by rw [trajMeasure_zero, trajMeasure_zero]
  | t + 1, E, hE, hEsub => by
      have hPre : ∀ {F : Set (Trajectory Obs t × Finset ℕ)},
          MeasurableSet F → F ⊆ PreObsGood P t →
            preObsMeasure π K₁ t F = preObsMeasure π K₂ t F := by
        intro F hF hFsub
        rw [preObsMeasure_def, preObsMeasure_def]
        exact compProd_eq_on_prod (measurableSet_allFilesGood P t)
          (fun G hG hGsub ↦ trajMeasure_eq_on_allFilesGood π hK t hG hGsub)
          (fun _ _ ↦ rfl) hF
          (fun x hx ↦ ⟨(hFsub hx).1, trivial⟩)
      rw [trajMeasure_succ, trajMeasure_succ]
      refine compProd_eq_on_prod (measurableSet_preObsGood P t)
        (fun F hF hFsub ↦ hPre hF hFsub) (fun hs hhs ↦ ?_) hE
        (fun ω hω ↦ ⟨hEsub hω, trivial⟩)
      simp only [Kernel.comap_apply]
      exact hK hs.2 hhs.2

/-- Prefix projection from `Trajectory Obs T` to `Trajectory Obs u × Finset ℕ` for `u < T`. -/
def prefixPreObs {Obs : Type*} :
    ∀ {T u : ℕ}, u < T → Trajectory Obs T → Trajectory Obs u × Finset ℕ
  | T + 1, u, hu => fun ω ↦
      if hEq : u = T then hEq ▸ ω.1
      else prefixPreObs (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hu) hEq) ω.1.1

/-- `prefixPreObs hu` is measurable. -/
theorem measurable_prefixPreObs {Obs : Type*} [MeasurableSpace Obs] :
    ∀ {T u : ℕ} (hu : u < T), Measurable (prefixPreObs (Obs := Obs) hu)
  | T + 1, u, hu => by
      unfold prefixPreObs
      split_ifs with hEq
      · subst hEq; exact measurable_fst
      · exact (measurable_prefixPreObs _).comp (measurable_fst.comp measurable_fst)

/-- Pushing `trajMeasure π K T` forward along `prefixPreObs hu` recovers `preObsMeasure π K u`. -/
theorem trajMeasure_map_prefixPreObs {Obs : Type*} [MeasurableSpace Obs]
    (π : AdaptivePolicy Obs) (K : Kernel (Finset ℕ) Obs) [IsMarkovKernel K] :
    ∀ {T u : ℕ} (hu : u < T),
      (trajMeasure π K T).map (prefixPreObs hu) = preObsMeasure π K u
  | T + 1, u, hu => by
      by_cases hEq : u = T
      · subst hEq
        have hFun : prefixPreObs (Obs := Obs) (Nat.lt_succ_self u) = Prod.fst := by
          funext ω; simp [prefixPreObs]
        rw [hFun]
        exact fst_trajMeasure_succ π K u
      · have hu' : u < T := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hu) hEq
        let dropObs : Trajectory Obs (T + 1) → Trajectory Obs T := fun ω ↦ ω.1.1
        have hmDrop : Measurable dropObs := measurable_fst.comp measurable_fst
        have hDropMap : (trajMeasure π K (T + 1)).map dropObs = trajMeasure π K T := by
          rw [trajMeasure_succ]
          change (preObsMeasure π K T ⊗ₘ K.comap Prod.snd measurable_snd).map
            (Prod.fst ∘ Prod.fst) = trajMeasure π K T
          rw [← Measure.map_map measurable_fst measurable_fst]
          exact (congrArg Measure.fst (Measure.fst_compProd (preObsMeasure π K T) _)).trans
            (fst_preObsMeasure π K T)
        have hFun : prefixPreObs (Obs := Obs) hu = prefixPreObs hu' ∘ dropObs := by
          funext ω; simp [prefixPreObs, hEq, dropObs]
        rw [hFun, ← Measure.map_map (measurable_prefixPreObs hu') hmDrop, hDropMap]
        exact trajMeasure_map_prefixPreObs π K hu'

private theorem prefixPreObs_mem_preObsGood_iff {Obs : Type*} (P : Finset ℕ → Prop) :
    ∀ {T u : ℕ} (hu : u < T) (ω : Trajectory Obs T),
      prefixPreObs hu ω ∈ PreObsGood P u ↔ ∀ s ≤ u, P (playedFile T s ω)
  | T + 1, u, hu, ω => by
      by_cases hEq : u = T
      · subst hEq
        simp only [prefixPreObs, ↓reduceDIte, PreObsGood, Set.mem_prod, mem_allFilesGood_iff,
          Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hPrev, hLast⟩ s hs
          rcases lt_or_eq_of_le hs with hlt | rfl
          · rw [playedFile_succ_of_lt hlt]; exact hPrev s hlt
          · simpa using hLast
        · intro hAll
          refine ⟨fun s hs ↦ ?_, by simpa using hAll u le_rfl⟩
          have := hAll s hs.le
          rwa [playedFile_succ_of_lt hs] at this
      · have hu' : u < T := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hu) hEq
        have hStep : prefixPreObs hu ω = prefixPreObs hu' ω.1.1 := by simp [prefixPreObs, hEq]
        rw [hStep, prefixPreObs_mem_preObsGood_iff P hu' ω.1.1]
        refine forall_congr' fun s ↦ imp_congr_right fun hs ↦ ?_
        rw [playedFile_succ_of_lt (lt_of_le_of_lt hs hu')]

/-- Stopping-event law invariance (`{\sigma_j > t}`): if `K₁ S = K₂ S` whenever `j ∉ S`, then for
every `u < T`, the probability that none of $S_0, \dots, S_u$ contains `j` is identical under `K₁`
and `K₂`. -/
theorem trajMeasure_noHit_eq {Obs : Type*} [MeasurableSpace Obs]
    (π : AdaptivePolicy Obs) {K₁ K₂ : Kernel (Finset ℕ) Obs} [IsMarkovKernel K₁]
    [IsMarkovKernel K₂] {j : ℕ} (hK : ∀ S, j ∉ S → K₁ S = K₂ S) {T u : ℕ} (hu : u < T) :
    trajMeasure π K₁ T {ω | ∀ s ≤ u, j ∉ playedFile T s ω} =
      trajMeasure π K₂ T {ω | ∀ s ≤ u, j ∉ playedFile T s ω} := by
  let P : Finset ℕ → Prop := fun S ↦ j ∉ S
  have hEvent : {ω : Trajectory Obs T | ∀ s ≤ u, j ∉ playedFile T s ω} =
      prefixPreObs hu ⁻¹' PreObsGood P u := by
    ext ω; exact (prefixPreObs_mem_preObsGood_iff P hu ω).symm
  rw [hEvent,
    ← Measure.map_apply (measurable_prefixPreObs hu) (measurableSet_preObsGood P u),
    ← Measure.map_apply (measurable_prefixPreObs hu) (measurableSet_preObsGood P u),
    trajMeasure_map_prefixPreObs π K₁ hu, trajMeasure_map_prefixPreObs π K₂ hu,
    preObsMeasure_def, preObsMeasure_def]
  exact compProd_eq_on_prod (measurableSet_allFilesGood P u)
    (fun E hE hEsub ↦ trajMeasure_eq_on_allFilesGood π hK u hE hEsub)
    (fun _ _ ↦ rfl) (measurableSet_preObsGood P u)
    (fun x hx ↦ ⟨hx.1, trivial⟩)

/-- Pushing `trajMeasure π K T` forward along `prefixTrajectory ht` recovers `trajMeasure π K t`.
-/
theorem trajMeasure_map_prefixTrajectory {Obs : Type*} [MeasurableSpace Obs]
    (π : AdaptivePolicy Obs) (K : Kernel (Finset ℕ) Obs) [IsMarkovKernel K] :
    ∀ {T t : ℕ} (ht : t ≤ T),
      (trajMeasure π K T).map (prefixTrajectory ht) = trajMeasure π K t
  | _, 0, _ => by
      refine Measure.ext fun E _ ↦ ?_
      have : Subsingleton (Trajectory Obs 0) := inferInstanceAs (Subsingleton PUnit)
      rcases Set.eq_empty_or_nonempty E with rfl | ⟨y, hy⟩
      · rw [Measure.map_apply (measurable_prefixTrajectory _) MeasurableSet.empty,
          Set.preimage_empty, measure_empty, measure_empty]
      · have hEq : E = Set.univ := Set.eq_univ_iff_forall.mpr fun z ↦ Subsingleton.elim z y ▸ hy
        rw [hEq, Measure.map_apply (measurable_prefixTrajectory _) MeasurableSet.univ,
          Set.preimage_univ, measure_univ, measure_univ]
  | T + 1, t + 1, ht => by
      by_cases hEq : t = T
      · subst hEq
        have hFun : prefixTrajectory (Obs := Obs) (le_refl (t + 1)) = id := by
          funext ω; simp [prefixTrajectory]
        rw [hFun, Measure.map_id]
      · have ht' : t + 1 ≤ T := Nat.lt_succ_iff.mp (lt_of_le_of_ne ht (by omega))
        let dropObs : Trajectory Obs (T + 1) → Trajectory Obs T := fun ω ↦ ω.1.1
        have hmDrop : Measurable dropObs := measurable_fst.comp measurable_fst
        have hDropMap : (trajMeasure π K (T + 1)).map dropObs = trajMeasure π K T := by
          rw [trajMeasure_succ]
          change (preObsMeasure π K T ⊗ₘ K.comap Prod.snd measurable_snd).map
            (Prod.fst ∘ Prod.fst) = trajMeasure π K T
          rw [← Measure.map_map measurable_fst measurable_fst]
          exact (congrArg Measure.fst (Measure.fst_compProd (preObsMeasure π K T) _)).trans
            (fst_preObsMeasure π K T)
        have hFun : prefixTrajectory (Obs := Obs) ht = prefixTrajectory ht' ∘ dropObs := by
          funext ω; simp [prefixTrajectory, hEq, dropObs]
        rw [hFun, ← Measure.map_map (measurable_prefixTrajectory ht') hmDrop, hDropMap]
        exact trajMeasure_map_prefixTrajectory π K ht'

/-- When `π` follows a deterministic schedule `d` for all sessions `t < T₀`, the first `t ≤ T₀`
observations under `trajMeasure π K t` are distributed as `Measure.pi (fun u : Fin t ↦ K (d u))`.
-/
theorem trajMeasure_map_trajObsDflt_eq_pi {Obs : Type*} [MeasurableSpace Obs]
    (dflt : Obs) (π : AdaptivePolicy Obs) (K : Kernel (Finset ℕ) Obs) [IsMarkovKernel K]
    (d : ℕ → Finset ℕ) {T₀ : ℕ}
    (hDet : ∀ t < T₀, π.step t = Kernel.deterministic (fun _ ↦ d t) measurable_const) :
    ∀ t ≤ T₀,
      (trajMeasure π K t).map (fun ω (u : Fin t) ↦ trajObsDflt dflt t u.1 ω) =
        Measure.pi fun u : Fin t ↦ K (d u.1)
  | 0, _ => by
      refine Measure.ext fun E _ ↦ ?_
      let x₀ : Fin 0 → Obs := Fin.elim0
      by_cases hx : x₀ ∈ E
      · have hEq : E = Set.univ := by
          ext f; simp only [Set.mem_univ, iff_true]
          exact (show f = x₀ from funext fun u ↦ Fin.elim0 u) ▸ hx
        rw [hEq, Measure.map_apply (measurable_pi_iff.mpr fun u ↦ Fin.elim0 u)
          MeasurableSet.univ, Set.preimage_univ, measure_univ, measure_univ]
      · have hEq : E = ∅ := by
          ext f; simp only [Set.mem_empty_iff_false, iff_false]
          intro hf; exact hx ((show f = x₀ from funext fun u ↦ Fin.elim0 u) ▸ hf)
        rw [hEq, Measure.map_apply (measurable_pi_iff.mpr fun u ↦ Fin.elim0 u)
          MeasurableSet.empty, Set.preimage_empty, measure_empty, measure_empty]
  | t + 1, ht => by
      have htLt : t < T₀ := by omega
      have ih := trajMeasure_map_trajObsDflt_eq_pi dflt π K d hDet t htLt.le
      symm
      refine Measure.pi_eq fun s hs ↦ ?_
      let vecT : Trajectory Obs t → (Fin t → Obs) := fun ω u ↦ trajObsDflt dflt t u.1 ω
      let vecS : Trajectory Obs (t + 1) → (Fin (t + 1) → Obs) :=
        fun ω u ↦ trajObsDflt dflt (t + 1) u.1 ω
      have hmVecT : Measurable vecT :=
        measurable_pi_iff.mpr fun u ↦ measurable_trajObsDflt dflt t u.1
      have hmVecS : Measurable vecS :=
        measurable_pi_iff.mpr fun u ↦ measurable_trajObsDflt dflt (t + 1) u.1
      let A : Set (Trajectory Obs t) := vecT ⁻¹' Set.univ.pi (fun u : Fin t ↦ s u.castSucc)
      let B : Set Obs := s (Fin.last t)
      have hmA : MeasurableSet A :=
        (MeasurableSet.univ_pi fun u ↦ hs u.castSucc).preimage hmVecT
      have hmB : MeasurableSet B := hs (Fin.last t)
      have hPre : vecS ⁻¹' Set.univ.pi s = (A ×ˢ Set.univ) ×ˢ B := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, A, B, vecS, vecT]
        constructor
        · intro hAll
          refine ⟨⟨fun u _ ↦ ?_, trivial⟩, ?_⟩
          · have := hAll u.castSucc
            rwa [Fin.val_castSucc, trajObsDflt_succ_of_lt dflt u.isLt ω] at this
          · simpa [Fin.last] using hAll (Fin.last t)
        · rintro ⟨⟨hPrev, _⟩, hLast⟩ u
          simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left] at hPrev
          cases u using Fin.lastCases with
          | last => simpa [Fin.last] using hLast
          | cast v => simpa [Fin.val_castSucc, trajObsDflt_succ_of_lt dflt v.isLt ω] using hPrev v
      have hStepKer : π.step t = Kernel.const (Trajectory Obs t) (Measure.dirac (d t)) := by
        ext h E hE
        rw [hDet t htLt, Kernel.deterministic_apply, Kernel.const_apply]
      have hPreObs : preObsMeasure π K t = (trajMeasure π K t).prod (Measure.dirac (d t)) := by
        rw [preObsMeasure_def, hStepKer, Measure.compProd_const]
      rw [Measure.map_apply hmVecS (MeasurableSet.univ_pi hs), hPre, trajMeasure_succ]
      change (preObsMeasure π K t ⊗ₘ K.comap Prod.snd measurable_snd) ((A ×ˢ Set.univ) ×ˢ B) =
        ∏ i : Fin (t + 1), K (d i.1) (s i)
      rw [Measure.compProd_apply ((hmA.prod MeasurableSet.univ).prod hmB), hPreObs]
      trans ∫⁻ p, A.indicator (1 : Trajectory Obs t → ℝ≥0∞) p.1 * K p.2 B
          ∂((trajMeasure π K t).prod (Measure.dirac (d t)))
      · refine lintegral_congr fun ⟨h, S⟩ ↦ ?_
        by_cases hh : h ∈ A
        · have hPreP : Prod.mk (h, S) ⁻¹' ((A ×ˢ (Set.univ : Set (Finset ℕ))) ×ˢ B) = B := by
            ext o; simp [hh]
          simp [hPreP, hh, Kernel.comap_apply]
        · have hPreP : Prod.mk (h, S) ⁻¹' ((A ×ˢ (Set.univ : Set (Finset ℕ))) ×ˢ B) = ∅ := by
            ext o; simp [hh]
          simp [hPreP, hh]
      · rw [lintegral_prod_mul (measurable_one.indicator hmA).aemeasurable
          (K.measurable_coe hmB).aemeasurable, lintegral_indicator hmA]
        simp only [Pi.one_apply, lintegral_one, Measure.restrict_apply_univ, lintegral_dirac]
        have hMeasA : trajMeasure π K t A = ∏ u : Fin t, K (d u.castSucc.1) (s u.castSucc) := by
          dsimp only [A]
          rw [← Measure.map_apply hmVecT (MeasurableSet.univ_pi fun u ↦ hs u.castSucc), ih,
            Measure.pi_pi]
          rfl
        rw [hMeasA, Fin.prod_univ_castSucc]; rfl

/-- Variant of `trajMeasure_map_trajObsDflt_eq_pi` pushing forward from any larger horizon `T ≥ t`.
-/
theorem trajMeasure_map_trajObsDflt_of_le_eq_pi {Obs : Type*} [MeasurableSpace Obs]
    (dflt : Obs) (π : AdaptivePolicy Obs) (K : Kernel (Finset ℕ) Obs) [IsMarkovKernel K]
    (d : ℕ → Finset ℕ) {T₀ t T : ℕ} (htT₀ : t ≤ T₀) (htT : t ≤ T)
    (hDet : ∀ s < T₀, π.step s = Kernel.deterministic (fun _ ↦ d s) measurable_const) :
    (trajMeasure π K T).map (fun ω (u : Fin t) ↦ trajObsDflt dflt T u.1 ω) =
      Measure.pi fun u : Fin t ↦ K (d u.1) := by
  let vecT : Trajectory Obs t → (Fin t → Obs) := fun ω' u ↦ trajObsDflt dflt t u.1 ω'
  have hmVecT : Measurable vecT := measurable_pi_iff.mpr fun u ↦ measurable_trajObsDflt dflt t u.1
  have hFactor :
      (fun ω : Trajectory Obs T ↦ fun u : Fin t ↦ trajObsDflt dflt T u.1 ω) =
        vecT ∘ prefixTrajectory htT := by
    funext ω u
    exact (trajObsDflt_prefixTrajectory dflt htT u.2 ω).symm
  have hMapMap := Measure.map_map hmVecT (measurable_prefixTrajectory htT) (μ := trajMeasure π K T)
  rw [hFactor, ← hMapMap, trajMeasure_map_prefixTrajectory π K htT]
  exact trajMeasure_map_trajObsDflt_eq_pi dflt π K d hDet t htT₀

/-! ### Epochs and Edit-Cap Accounting -/

/-- 1-indexed epoch $e(t) = \lceil t / L \rceil$ of 0-indexed session `u` (representing session
$t = u + 1$). -/
def epochOfSession (L u : ℕ) : ℕ := u / L + 1

/-- Definitional unfolding lemma for `epochOfSession`. -/
theorem epochOfSession_def (L u : ℕ) : epochOfSession L u = u / L + 1 := by
  unfold epochOfSession; rfl

/-- Sessions in `[0, T)` belonging to 1-indexed epoch `e`. -/
def epochSessions (L T e : ℕ) : Finset ℕ :=
  (Finset.range T).filter fun u ↦ epochOfSession L u = e

/-- Definitional unfolding lemma for `epochSessions`. -/
theorem epochSessions_def (L T e : ℕ) :
    epochSessions L T e = (Finset.range T).filter fun u ↦ epochOfSession L u = e := by
  unfold epochSessions; rfl

/-- Number of symmetric-difference edits between the previous file ($S_{-1} = \emptyset$) and
$S_u$. -/
def stepEdits (files : ℕ → Finset ℕ) : ℕ → ℕ
  | 0 => (files 0).card
  | u + 1 => (symmDiff (files u) (files (u + 1))).card

/-- Session-0 edit count `stepEdits files 0 = (files 0).card`. -/
@[simp]
theorem stepEdits_zero (files : ℕ → Finset ℕ) : stepEdits files 0 = (files 0).card := by
  unfold stepEdits; rfl

/-- Transition edit count `stepEdits files (u + 1) = |files u ∆ files (u + 1)|`. -/
@[simp]
theorem stepEdits_succ (files : ℕ → Finset ℕ) (u : ℕ) :
    stepEdits files (u + 1) = (symmDiff (files u) (files (u + 1))).card := by
  unfold stepEdits; rfl

/-- Number of newly added instructions at 0-indexed session `u` from initial file $\emptyset$. -/
def stepAdditions (files : ℕ → Finset ℕ) : ℕ → ℕ
  | 0 => (files 0).card
  | u + 1 => (files (u + 1) \ files u).card

/-- Session-0 addition count `stepAdditions files 0 = (files 0).card`. -/
@[simp]
theorem stepAdditions_zero (files : ℕ → Finset ℕ) : stepAdditions files 0 = (files 0).card := by
  unfold stepAdditions; rfl

/-- Transition addition count `stepAdditions files (u + 1) = |files (u + 1) \ files u|`. -/
@[simp]
theorem stepAdditions_succ (files : ℕ → Finset ℕ) (u : ℕ) :
    stepAdditions files (u + 1) = (files (u + 1) \ files u).card := by
  unfold stepAdditions; rfl

/-- Additions at session `u` never exceed total symmetric-difference edits at session `u`. -/
theorem stepAdditions_le_stepEdits (files : ℕ → Finset ℕ) (u : ℕ) :
    stepAdditions files u ≤ stepEdits files u := by
  cases u with
  | zero => rfl
  | succ u =>
      simp only [stepAdditions_succ, stepEdits_succ, Finset.symmDiff_def]
      exact Finset.card_le_card Finset.subset_union_right

/-- Cardinality of the cumulative union $\bigcup_{s \le u} S_s$ is at most
$\sum_{s \le u} |S_s \setminus S_{s-1}|$ (with $S_{-1} = \emptyset$). -/
theorem card_biUnion_Iic_le_sum_stepAdditions (files : ℕ → Finset ℕ) :
    ∀ u : ℕ, ((Finset.Iic u).biUnion files).card ≤ ∑ s ∈ Finset.Iic u, stepAdditions files s
  | 0 => by
      have h0 : Finset.Iic (0 : ℕ) = {0} := by ext x; simp
      rw [h0]; simp
  | u + 1 => by
      have hEq : (Finset.Iic (u + 1)).biUnion files =
          (Finset.Iic u).biUnion files ∪ files (u + 1) := by
        ext x; simp only [Finset.mem_biUnion, Finset.mem_Iic, Finset.mem_union]
        constructor
        · rintro ⟨s, hs, hx⟩
          rcases Nat.of_le_succ hs with hle | rfl
          · exact Or.inl ⟨s, hle, hx⟩
          · exact Or.inr hx
        · rintro (⟨s, hs, hx⟩ | hx)
          · exact ⟨s, Nat.le_succ_of_le hs, hx⟩
          · exact ⟨u + 1, le_rfl, hx⟩
      have hSub : (Finset.Iic u).biUnion files ∪ files (u + 1) ⊆
          (Finset.Iic u).biUnion files ∪ (files (u + 1) \ files u) := by
        intro x hx
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_Iic, Finset.mem_sdiff] at hx ⊢
        rcases hx with hPrev | hNew
        · exact Or.inl hPrev
        · by_cases hInU : x ∈ files u
          · exact Or.inl ⟨u, le_rfl, hInU⟩
          · exact Or.inr ⟨hNew, hInU⟩
      have hSum : ∑ s ∈ Finset.Iic (u + 1), stepAdditions files s =
          (∑ s ∈ Finset.Iic u, stepAdditions files s) + stepAdditions files (u + 1) := by
        rw [show Finset.Iic (u + 1) = insert (u + 1) (Finset.Iic u) by
          ext s; simp only [Finset.mem_Iic, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp), add_comm]
      rw [hEq, hSum]
      exact (Finset.card_le_card hSub).trans
        ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (card_biUnion_Iic_le_sum_stepAdditions files u) _))

/-- Per-epoch symmetric-difference edit cap `m` over horizon `T`. -/
def IsEpochEditCapped (L T m : ℕ) (files : ℕ → Finset ℕ) : Prop :=
  ∀ e ≥ 1, ∑ u ∈ epochSessions L T e, stepEdits files u ≤ m

/-- Definitional unfolding lemma for `IsEpochEditCapped`. -/
theorem isEpochEditCapped_def (L T m : ℕ) (files : ℕ → Finset ℕ) :
    IsEpochEditCapped L T m files ↔
      ∀ e ≥ 1, ∑ u ∈ epochSessions L T e, stepEdits files u ≤ m := Iff.rfl

/-- Per-epoch instruction-addition cap `m` over horizon `T`. -/
def IsEpochAdditionCapped (L T m : ℕ) (files : ℕ → Finset ℕ) : Prop :=
  ∀ e ≥ 1, ∑ u ∈ epochSessions L T e, stepAdditions files u ≤ m

/-- Definitional unfolding lemma for `IsEpochAdditionCapped`. -/
theorem isEpochAdditionCapped_def (L T m : ℕ) (files : ℕ → Finset ℕ) :
    IsEpochAdditionCapped L T m files ↔
      ∀ e ≥ 1, ∑ u ∈ epochSessions L T e, stepAdditions files u ≤ m := Iff.rfl

/-- Every trajectory satisfying the per-epoch `m`-edit cap satisfies the per-epoch `m`-addition
cap. -/
theorem IsEpochEditCapped.isEpochAdditionCapped {L T m : ℕ} {files : ℕ → Finset ℕ}
    (hCap : IsEpochEditCapped L T m files) : IsEpochAdditionCapped L T m files :=
  fun e he ↦ (Finset.sum_le_sum fun u _ ↦ stepAdditions_le_stepEdits files u).trans (hCap e he)

/-- Under `IsEpochAdditionCapped L T m files`, for every `u < T`,
$|\bigcup_{s \le u} S_s| \le m \cdot e(u + 1)$. -/
theorem IsEpochAdditionCapped.card_biUnion_le {L T m : ℕ}
    {files : ℕ → Finset ℕ} (hCap : IsEpochAdditionCapped L T m files) {u : ℕ} (hu : u < T) :
    ((Finset.Iic u).biUnion files).card ≤ m * epochOfSession L u := by
  have hPart : Finset.Iic u ⊆
      (Finset.Icc 1 (epochOfSession L u)).biUnion (epochSessions L T) := by
    intro s hs
    rw [Finset.mem_Iic] at hs
    rw [Finset.mem_biUnion]
    refine ⟨epochOfSession L s, ?_, ?_⟩
    · rw [Finset.mem_Icc, epochOfSession_def, epochOfSession_def]
      exact ⟨Nat.succ_pos _, Nat.add_le_add_right (Nat.div_le_div_right hs) 1⟩
    · simp only [epochSessions, Finset.mem_filter, Finset.mem_range]
      exact ⟨lt_of_le_of_lt hs hu, trivial⟩
  have hDisj : Set.PairwiseDisjoint (Finset.Icc 1 (epochOfSession L u) : Set ℕ)
      (epochSessions L T) := by
    intro e₁ _ e₂ _ hne
    change Disjoint (epochSessions L T e₁) (epochSessions L T e₂)
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [epochSessions, Finset.mem_filter] at hs1 hs2
    exact hne (hs1.2.symm.trans hs2.2)
  calc
    ((Finset.Iic u).biUnion files).card
        ≤ ∑ s ∈ Finset.Iic u, stepAdditions files s :=
          card_biUnion_Iic_le_sum_stepAdditions files u
    _ ≤ ∑ s ∈ (Finset.Icc 1 (epochOfSession L u)).biUnion (epochSessions L T),
          stepAdditions files s :=
          Finset.sum_le_sum_of_subset hPart
    _ = ∑ e ∈ Finset.Icc 1 (epochOfSession L u),
          ∑ s ∈ epochSessions L T e, stepAdditions files s :=
          Finset.sum_biUnion hDisj
    _ ≤ ∑ _e ∈ Finset.Icc 1 (epochOfSession L u), m :=
          Finset.sum_le_sum fun e he ↦ hCap e (Finset.mem_Icc.mp he).1
    _ = m * epochOfSession L u := by
          rw [Finset.sum_const, Nat.card_Icc]
          have : 1 ≤ epochOfSession L u := by simp [epochOfSession_def]
          have : epochOfSession L u + 1 - 1 = epochOfSession L u := by omega
          rw [this, smul_eq_mul, mul_comm]

/-! ### Capped Optimal Value, Maximum Per-Session Loss, and Expected Regret -/

/-- Finite set of feasible files $\{S \subseteq [N] : C(S) \le B\}$ as a `Finset (Finset ℕ)`. -/
noncomputable def feasibleFinset (c : ℕ → ℝ) (B : ℝ) (N : ℕ) : Finset (Finset ℕ) :=
  let _ := Classical.decPred fun S : Finset ℕ ↦ fileCost c S ≤ B
  (pool N).powerset.filter fun S ↦ fileCost c S ≤ B

/-- Membership in `feasibleFinset c B N` is equivalent to `IsFeasibleFile c B N S`. -/
@[simp]
theorem mem_feasibleFinset_iff {c : ℕ → ℝ} {B : ℝ} {N : ℕ} {S : Finset ℕ} :
    S ∈ feasibleFinset c B N ↔ IsFeasibleFile c B N S := by
  simp [feasibleFinset, isFeasibleFile_def]

/-- When $B \ge 0$, the empty file belongs to `feasibleFinset c B N`. -/
theorem empty_mem_feasibleFinset (c : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B) (N : ℕ) :
    ∅ ∈ feasibleFinset c B N :=
  mem_feasibleFinset_iff.mpr (isFeasibleFile_empty c hB N)

/-- Capped optimal per-session value $R(S^\star) = \max \{R(S) : S \subseteq [N],\, C(S) \le B\}$
(`0` if $B < 0$). -/
noncomputable def optValue (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ) (κ B : ℝ) (N : ℕ) : ℝ :=
  if hB : 0 ≤ B then
    (feasibleFinset c B N).sup' ⟨∅, empty_mem_feasibleFinset c hB N⟩ (netValue c w q κ)
  else 0

/-- Every feasible file has net value at most `optValue`. -/
theorem netValue_le_optValue {c w : ℕ → ℝ} {q : Finset ℕ → ℕ → ℝ} {κ B : ℝ} (hB : 0 ≤ B)
    {N : ℕ} {S : Finset ℕ} (hFeas : IsFeasibleFile c B N S) :
    netValue c w q κ S ≤ optValue c w q κ B N := by
  simp only [optValue, hB, ↓reduceDIte]
  exact Finset.le_sup' (netValue c w q κ) (mem_feasibleFinset_iff.mpr hFeas)

/-- `optValue` equals `netValue c w q κ S★` for every optimal file `S★`. -/
theorem optValue_eq_of_isOptimalFile {c w : ℕ → ℝ} {q : Finset ℕ → ℕ → ℝ} {κ B : ℝ}
    (hB : 0 ≤ B) {N : ℕ} {S : Finset ℕ} (hOpt : IsOptimalFile c w q κ B N S) :
    optValue c w q κ B N = netValue c w q κ S := by
  refine le_antisymm ?_ (netValue_le_optValue hB hOpt.1)
  simp only [optValue, hB, ↓reduceDIte]
  exact Finset.sup'_le _ _ fun S' hS' ↦ hOpt.2 S' (mem_feasibleFinset_iff.mp hS')

/-- Maximum per-session suboptimality $\Delta_{\max} = \max_{C(S) \le B} [R(S^\star) - R(S)]$
(`0` if $B < 0$). -/
noncomputable def maxSessionLoss (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ) (κ B : ℝ) (N : ℕ) : ℝ :=
  if hB : 0 ≤ B then
    (feasibleFinset c B N).sup' ⟨∅, empty_mem_feasibleFinset c hB N⟩
      fun S ↦ optValue c w q κ B N - netValue c w q κ S
  else 0

/-- Every feasible file suffers per-session suboptimality at most `maxSessionLoss`. -/
theorem optValue_sub_netValue_le_maxSessionLoss {c w : ℕ → ℝ} {q : Finset ℕ → ℕ → ℝ}
    {κ B : ℝ} (hB : 0 ≤ B) {N : ℕ} {S : Finset ℕ} (hFeas : IsFeasibleFile c B N S) :
    optValue c w q κ B N - netValue c w q κ S ≤ maxSessionLoss c w q κ B N := by
  simp only [maxSessionLoss, hB, ↓reduceDIte]
  exact Finset.le_sup' (fun S' ↦ optValue c w q κ B N - netValue c w q κ S')
    (mem_feasibleFinset_iff.mpr hFeas)

/-- `maxSessionLoss` is bounded above by `U` whenever `optValue - R(S) ≤ U` for all feasible `S`. -/
theorem maxSessionLoss_le_of_forall {c w : ℕ → ℝ} {q : Finset ℕ → ℕ → ℝ} {κ B : ℝ}
    (hB : 0 ≤ B) {N : ℕ} {U : ℝ}
    (hU : ∀ S, IsFeasibleFile c B N S → optValue c w q κ B N - netValue c w q κ S ≤ U) :
    maxSessionLoss c w q κ B N ≤ U := by
  simp only [maxSessionLoss, hB, ↓reduceDIte]
  exact Finset.sup'_le _ _ fun S hS ↦ hU S (mem_feasibleFinset_iff.mp hS)

/-- `maxSessionLoss` is always nonnegative when $B \ge 0$. -/
theorem nonneg_maxSessionLoss (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ) (κ : ℝ) {B : ℝ}
    (hB : 0 ≤ B) (N : ℕ) : 0 ≤ maxSessionLoss c w q κ B N := by
  obtain ⟨S, hOpt, _⟩ := exists_isOptimalFile c w q κ hB N
  have hZero : optValue c w q κ B N - netValue c w q κ S = 0 := by
    rw [optValue_eq_of_isOptimalFile hB hOpt, sub_self]
  exact hZero ▸ optValue_sub_netValue_le_maxSessionLoss hB hOpt.1

/-- Expected horizon-`T` regret $\mathrm{Reg}_T = \sum_{u < T} (R(S^\star) - \mathbb{E}[R(S_u)])$
of adaptive policy `π` under session kernel `K`. -/
noncomputable def policyRegret {Obs : Type*} [MeasurableSpace Obs]
    (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ) (κ B : ℝ) (N T : ℕ)
    (π : AdaptivePolicy Obs) (K : Kernel (Finset ℕ) Obs) : ℝ :=
  ∑ u ∈ Finset.range T,
    (optValue c w q κ B N - ∫ ω, netValue c w q κ (playedFile T u ω) ∂trajMeasure π K T)

/-- Definitional unfolding lemma for `policyRegret`. -/
theorem policyRegret_def {Obs : Type*} [MeasurableSpace Obs]
    (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ) (κ B : ℝ) (N T : ℕ)
    (π : AdaptivePolicy Obs) (K : Kernel (Finset ℕ) Obs) :
    policyRegret c w q κ B N T π K =
      ∑ u ∈ Finset.range T,
        (optValue c w q κ B N - ∫ ω, netValue c w q κ (playedFile T u ω) ∂trajMeasure π K T) := by
  unfold policyRegret; rfl

/-- Rewriting `policyRegret` against any explicit optimal file $S^\star$. -/
theorem policyRegret_eq_sum_of_isOptimalFile {Obs : Type*} [MeasurableSpace Obs]
    {c w : ℕ → ℝ} {q : Finset ℕ → ℕ → ℝ} {κ B : ℝ} (hB : 0 ≤ B) {N T : ℕ}
    {SStar : Finset ℕ} (hOpt : IsOptimalFile c w q κ B N SStar)
    (π : AdaptivePolicy Obs) (K : Kernel (Finset ℕ) Obs) :
    policyRegret c w q κ B N T π K =
      ∑ u ∈ Finset.range T,
        (netValue c w q κ SStar - ∫ ω, netValue c w q κ (playedFile T u ω) ∂trajMeasure π K T) := by
  simp [policyRegret_def, optValue_eq_of_isOptimalFile hB hOpt]

/-- Any a.e.-pool-supported file coordinate has integrable `netValue` under any finite measure. -/
theorem integrable_netValue_playedFile {Obs : Type*} [MeasurableSpace Obs]
    (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ) (κ : ℝ) (N T u : ℕ)
    {μ : Measure (Trajectory Obs T)} [IsFiniteMeasure μ]
    (hPool : ∀ᵐ ω ∂μ, playedFile T u ω ⊆ pool N) :
    Integrable (fun ω ↦ netValue c w q κ (playedFile T u ω)) μ := by
  classical
  let vals : Finset ℝ := ((pool N).powerset.image (netValue c w q κ)) ∪ {(0 : ℝ)}
  let bound : ℝ := (vals.image norm).max' (Finset.image_nonempty.mpr ⟨(0 : ℝ), by simp [vals]⟩)
  have hMeas : AEStronglyMeasurable (fun ω ↦ netValue c w q κ (playedFile T u ω)) μ :=
    ((measurable_of_countable (netValue c w q κ)).comp
      (measurable_playedFile T u)).aestronglyMeasurable
  refine Integrable.of_bound hMeas bound ?_
  filter_upwards [hPool] with ω hω
  have hMem : netValue c w q κ (playedFile T u ω) ∈ vals := by
    simp only [vals, Finset.mem_union, Finset.mem_image, Finset.mem_powerset]
    exact Or.inl ⟨playedFile T u ω, hω, rfl⟩
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem norm hMem)

end Papers.arxiv_2610_11007
