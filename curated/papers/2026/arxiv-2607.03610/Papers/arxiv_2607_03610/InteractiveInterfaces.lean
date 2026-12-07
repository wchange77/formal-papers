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


public import Papers.arxiv_2607_03610.ComputationalAndHybrids
public import Papers.arxiv_2607_03610.TraceAndComposability

import PaperLib.Probability.Coupling.MaximalCoupling
import PaperLib.Probability.StatisticalMechanics.DobrushinRetraction
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Observer-Quotient Security: Interactive OQSG Interfaces and Execution Laws

Formalizes the interactive OQSG interface, execution machines (environment, scheduler, context,
simulator, ideal quotient functionality), and named interface lemmas from
`main.tex` (`arXiv:2607.03610v1`).
-/

public section

open Computability Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2607_03610

universe u v w r

/-! ### Interactive OQSG Interface -/

section InteractiveInterface

/-- Interactive command tag for an observer-quotient security game. -/
inductive InteractiveCommand (SID U Act ObsId LeakIdx PostId : Type*) where
  | init | invoke (sid : SID) (u : U) | continue (sid : SID) (a : Act)
  | observe (sid : SID) (π : ObsId) | leak (sid : SID) (j : LeakIdx) | post (g : PostId) | abort

/-- Publicly observable record emitted at one interactive activation step. -/
@[ext] structure PubStep (SID OracleAns LeakLabel Sigma : Type*) where
  /-- Session identifier. -/ sid : SID
  /-- Post-processed observer sample. -/ obs : Sigma
  /-- Oracle reply. -/ oracleAns : OracleAns
  /-- Admitted leakage label. -/ leak : LeakLabel
  /-- Session abort flag. -/ abort : Bool

/-- Equivalence between `PubStep` and nested Cartesian tuples. -/
def pubStepEquiv (SID OracleAns LeakLabel Sigma : Type*) :
    PubStep SID OracleAns LeakLabel Sigma ≃ SID × Sigma × OracleAns × LeakLabel × Bool where
  toFun s := (s.sid, s.obs, s.oracleAns, s.leak, s.abort)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv _ := rfl; right_inv _ := rfl

instance instMeasurableSpacePubStep {SID OracleAns LeakLabel Sigma : Type*}
    [MeasurableSpace SID] [MeasurableSpace OracleAns] [MeasurableSpace LeakLabel]
    [MeasurableSpace Sigma] : MeasurableSpace (PubStep SID OracleAns LeakLabel Sigma) :=
  MeasurableSpace.comap (pubStepEquiv SID OracleAns LeakLabel Sigma) inferInstance

/-- Measurable equivalence identifying `PubStep` with nested Cartesian tuples. -/
def pubStepMeasurableEquiv (SID OracleAns LeakLabel Sigma : Type*)
    [MeasurableSpace SID] [MeasurableSpace OracleAns] [MeasurableSpace LeakLabel]
    [MeasurableSpace Sigma] :
    PubStep SID OracleAns LeakLabel Sigma ≃ᵐ SID × Sigma × OracleAns × LeakLabel × Bool where
  toEquiv := pubStepEquiv SID OracleAns LeakLabel Sigma
  measurable_toFun := measurable_iff_comap_le.2 le_rfl
  measurable_invFun := by
    let e := pubStepEquiv SID OracleAns LeakLabel Sigma
    have h : (⇑e ∘ ⇑e.symm) = id := funext e.apply_symm_apply
    rw [measurable_iff_comap_le, instMeasurableSpacePubStep, MeasurableSpace.comap_comp, h,
      MeasurableSpace.comap_id]

/-- Interactive observer-quotient security game `(X, SID, Pi, O, Sigma)`. -/
structure InteractiveOQSG where
  /-- Internal state space. -/
  X : Type u
  /-- Measurable space on `X`. -/
  [instMeasX : MeasurableSpace X]
  /-- Session identifier space. -/
  SID : Type u
  /-- Measurable space on `SID`. -/
  [instMeasSID : MeasurableSpace SID]
  /-- Invocation argument space. -/
  InvokeArg : Type u
  /-- Measurable space on `InvokeArg`. -/
  [instMeasInvokeArg : MeasurableSpace InvokeArg]
  /-- Continuation action space. -/
  Act : Type u
  /-- Measurable space on `Act`. -/
  [instMeasAct : MeasurableSpace Act]
  /-- Oracle query space. -/
  Oracle : Type u
  /-- Measurable space on `Oracle`. -/
  [instMeasOracle : MeasurableSpace Oracle]
  /-- Oracle answer space. -/
  OracleAns : Type v
  /-- Measurable space on `OracleAns`. -/
  [instMeasOracleAns : MeasurableSpace OracleAns]
  /-- Leakage index space. -/
  LeakIdx : Type u
  /-- Measurable space on `LeakIdx`. -/
  [instMeasLeakIdx : MeasurableSpace LeakIdx]
  /-- Leakage label space. -/
  LeakLabel : Type v
  /-- Measurable space on `LeakLabel`. -/
  [instMeasLeakLabel : MeasurableSpace LeakLabel]
  /-- Public transcript alphabet. -/
  Sigma : Type v
  /-- Measurable space on `Sigma`. -/
  [instMeasSigma : MeasurableSpace Sigma]
  /-- Initial state distribution. -/ initLaw : Measure X
  [instProbInit : IsProbabilityMeasure initLaw]
  /-- Admissible observer class. -/ Pi : Set (ObserverChannel.{u, v} X)
  hPi : IsMarkovObserverClass Pi
  /-- Session invocation transition kernel. -/ invokeKernel : Kernel (X × SID × InvokeArg) X
  [instMarkovInvoke : IsMarkovKernel invokeKernel]
  /-- Continuation transition kernel. -/ continueKernel : Kernel (X × SID × Act) X
  [instMarkovContinue : IsMarkovKernel continueKernel]
  /-- Oracle response kernel. -/ oracleKernel : Kernel (X × Oracle) OracleAns
  [instMarkovOracle : IsMarkovKernel oracleKernel]
  /-- Admitted leakage kernel. -/ leakKernel : Kernel (X × SID × LeakIdx) LeakLabel
  [instMarkovLeak : IsMarkovKernel leakKernel]
  /-- Session abort kernel. -/ abortKernel : Kernel (X × SID) Bool
  [instMarkovAbort : IsMarkovKernel abortKernel]

scoped[Papers.arxiv_2607_03610] attribute [instance]
  InteractiveOQSG.instMeasX InteractiveOQSG.instMeasSID
  InteractiveOQSG.instMeasInvokeArg InteractiveOQSG.instMeasAct InteractiveOQSG.instMeasOracle
  InteractiveOQSG.instMeasOracleAns InteractiveOQSG.instMeasLeakIdx
  InteractiveOQSG.instMeasLeakLabel InteractiveOQSG.instMeasSigma InteractiveOQSG.instProbInit
  InteractiveOQSG.instMarkovInvoke InteractiveOQSG.instMarkovContinue
  InteractiveOQSG.instMarkovOracle InteractiveOQSG.instMarkovLeak InteractiveOQSG.instMarkovAbort

/-- Combined invocation-and-continuation transition kernel of an `InteractiveOQSG`. -/
noncomputable def InteractiveOQSG.stepTransitionKernel (G : InteractiveOQSG.{u, v}) :
    Kernel (G.X × G.SID × G.InvokeArg × G.Act) G.X :=
  G.continueKernel ∘ₖ ((G.invokeKernel.comap (fun p ↦ (p.1, p.2.1, p.2.2.1)) (by fun_prop)) ×ₖ
    Kernel.deterministic (fun p ↦ (p.2.1, p.2.2.2)) (by fun_prop))
/-- Definitional unfolding of `InteractiveOQSG.stepTransitionKernel`. -/
theorem InteractiveOQSG.stepTransitionKernel_def (G : InteractiveOQSG.{u, v}) :
    G.stepTransitionKernel = G.continueKernel ∘ₖ
      ((G.invokeKernel.comap (fun p ↦ (p.1, p.2.1, p.2.2.1)) (by fun_prop)) ×ₖ
        Kernel.deterministic (fun p ↦ (p.2.1, p.2.2.2)) (by fun_prop)) := by rfl
instance InteractiveOQSG.isMarkovKernel_stepTransitionKernel (G : InteractiveOQSG.{u, v}) :
    IsMarkovKernel G.stepTransitionKernel := by
  rw [InteractiveOQSG.stepTransitionKernel_def]; infer_instance

end InteractiveInterface

/-! ### Environment, Scheduler, Context, Simulator, and Ideal Functionality -/

section ExecutionMachines

/-- Public trace prefix of length `t` for an interactive OQSG. -/
abbrev PubTr (G : InteractiveOQSG.{u, v}) (t : ℕ) :=
  Fin t → PubStep G.SID G.OracleAns G.LeakLabel G.Sigma

/-- Adaptive observer scheduler mapping `(t, advice, tr_{<t})` measurably to `(sid_t, π_t, g_t)`
with `π_t ∈ G.Pi`. -/
structure ObserverScheduler (G : InteractiveOQSG.{u, v}) (Advice : Type u)
    [MeasurableSpace Advice] where
  /-- Scheduled session identifier map. -/ sidOf : (t : ℕ) → Advice → PubTr G t → G.SID
  measurable_sidOf : ∀ t, Measurable (fun p : Advice × PubTr G t ↦ sidOf t p.1 p.2)
  /-- Scheduled observer channel map. -/
  obsOf : (t : ℕ) → Advice → PubTr G t → ObserverChannel.{u, v} G.X
  obsOf_mem : ∀ t a tr, obsOf t a tr ∈ G.Pi
  /-- Output encoding equivalence into `G.Sigma`. -/
  obsEncode : ∀ t a tr, (obsOf t a tr).Out ≃ᵐ G.Sigma
  measurable_rawObsKernel : ∀ t, ∀ B : Set G.Sigma, MeasurableSet B →
    Measurable (fun p : G.X × Advice × PubTr G t ↦
      ((obsOf t p.2.1 p.2.2).kernel.map (obsEncode t p.2.1 p.2.2)) p.1 B)
  /-- Scheduled post-processing Markov kernel. -/
  postOf : (t : ℕ) → Advice → PubTr G t → Kernel G.Sigma G.Sigma
  isMarkov_postOf : ∀ t a tr, IsMarkovKernel (postOf t a tr)
  measurable_postKernel : ∀ t, ∀ B : Set G.Sigma, MeasurableSet B →
    Measurable (fun p : G.Sigma × Advice × PubTr G t ↦ postOf t p.2.1 p.2.2 p.1 B)

section SchedulerKernels
variable {G : InteractiveOQSG.{u, v}} {Advice : Type u} [MeasurableSpace Advice]
  (S : ObserverScheduler G Advice)

/-- Raw scheduled observer kernel `π_t(· | x)` encoded into `G.Sigma`. -/
noncomputable def ObserverScheduler.rawObsKernel (t : ℕ) (a : Advice) :
    Kernel (G.X × PubTr G t) G.Sigma where
  toFun p := ((S.obsOf t a p.2).kernel.map (S.obsEncode t a p.2)) p.1
  measurable' := Measure.measurable_of_measurable_coe _ fun B hB ↦
    (S.measurable_rawObsKernel t B hB).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
/-- Pointwise evaluation of `ObserverScheduler.rawObsKernel`. -/
@[simp, grind =] theorem ObserverScheduler.rawObsKernel_apply (t : ℕ) (a : Advice) (x : G.X)
    (tr : PubTr G t) :
    S.rawObsKernel t a (x, tr) = ((S.obsOf t a tr).kernel x).map (S.obsEncode t a tr) := by
  rw [ObserverScheduler.rawObsKernel, Kernel.coe_mk,
    Kernel.map_apply _ (S.obsEncode t a tr).measurable]
instance ObserverScheduler.isMarkovKernel_rawObsKernel (t : ℕ) (a : Advice) :
    IsMarkovKernel (S.rawObsKernel t a) where
  isProbabilityMeasure p := by
    rw [ObserverScheduler.rawObsKernel_apply]
    have _ := (isMarkovObserverClass_iff.mp G.hPi) _ (S.obsOf_mem t a p.2)
    exact (Measure.isProbabilityMeasure_map_iff (S.obsEncode t a p.2).measurable.aemeasurable).2
      inferInstance

/-- Joint scheduled post-processing kernel `g_t(· | σ, tr_{<t})`. -/
noncomputable def ObserverScheduler.postKernel (t : ℕ) (a : Advice) :
    Kernel (G.Sigma × PubTr G t) G.Sigma where
  toFun p := S.postOf t a p.2 p.1
  measurable' := Measure.measurable_of_measurable_coe _ fun B hB ↦
    (S.measurable_postKernel t B hB).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
/-- Pointwise evaluation of `ObserverScheduler.postKernel`. -/
@[simp, grind =] theorem ObserverScheduler.postKernel_apply (t : ℕ) (a : Advice) (σ : G.Sigma)
    (tr : PubTr G t) : S.postKernel t a (σ, tr) = S.postOf t a tr σ := by rfl
instance ObserverScheduler.isMarkovKernel_postKernel (t : ℕ) (a : Advice) :
    IsMarkovKernel (S.postKernel t a) where
  isProbabilityMeasure p := (S.isMarkov_postOf t a p.2).isProbabilityMeasure p.1

/-- Effective post-processed observer kernel `(g_t ∘ π_t)(· | x)` scheduled at step `t`. -/
noncomputable def ObserverScheduler.effectiveObsKernel (t : ℕ) (a : Advice) (tr : PubTr G t) :
    Kernel G.X G.Sigma := S.postOf t a tr ∘ₖ ((S.obsOf t a tr).kernel.map (S.obsEncode t a tr))
/-- Definitional unfolding of `ObserverScheduler.effectiveObsKernel`. -/
theorem ObserverScheduler.effectiveObsKernel_def (t : ℕ) (a : Advice) (tr : PubTr G t) :
    S.effectiveObsKernel t a tr =
      S.postOf t a tr ∘ₖ ((S.obsOf t a tr).kernel.map (S.obsEncode t a tr)) := by rfl
/-- Pointwise evaluation of `ObserverScheduler.effectiveObsKernel`. -/
@[simp, grind =] theorem ObserverScheduler.effectiveObsKernel_apply (t : ℕ) (a : Advice)
    (tr : PubTr G t) (x : G.X) : S.effectiveObsKernel t a tr x =
      (((S.obsOf t a tr).kernel x).map (S.obsEncode t a tr)).bind (S.postOf t a tr) := by
  rw [ObserverScheduler.effectiveObsKernel_def, Kernel.comp_apply,
    Kernel.map_apply _ (S.obsEncode t a tr).measurable]
instance ObserverScheduler.isMarkovKernel_effectiveObsKernel (t : ℕ) (a : Advice)
    (tr : PubTr G t) : IsMarkovKernel (S.effectiveObsKernel t a tr) := by
  have _ := (isMarkovObserverClass_iff.mp G.hPi) _ (S.obsOf_mem t a tr)
  have _ := Kernel.IsMarkovKernel.map ((S.obsOf t a tr).kernel) (S.obsEncode t a tr).measurable
  have _ := S.isMarkov_postOf t a tr
  rw [ObserverScheduler.effectiveObsKernel_def]; infer_instance

/-- Jointly measurable effective observer kernel on `(G.X × tr_{<t})`. -/
noncomputable def ObserverScheduler.jointEffectiveObsKernel (t : ℕ) (a : Advice) :
    Kernel (G.X × PubTr G t) G.Sigma :=
  S.postKernel t a ∘ₖ (S.rawObsKernel t a ×ₖ Kernel.deterministic Prod.snd measurable_snd)
/-- Pointwise evaluation of `ObserverScheduler.jointEffectiveObsKernel`. -/
@[simp, grind =] theorem ObserverScheduler.jointEffectiveObsKernel_apply (t : ℕ) (a : Advice)
    (x : G.X) (tr : PubTr G t) :
    S.jointEffectiveObsKernel t a (x, tr) = S.effectiveObsKernel t a tr x := by
  rw [ObserverScheduler.jointEffectiveObsKernel, Kernel.comp_apply, Kernel.prod_apply,
    Kernel.deterministic_apply measurable_snd, Measure.prod_dirac]
  change (Measure.map (fun σ : G.Sigma ↦ (σ, tr)) (S.rawObsKernel t a (x, tr))).bind
      (S.postKernel t a) = S.effectiveObsKernel t a tr x
  have hf : Measurable (fun σ : G.Sigma ↦ (σ, tr)) := measurable_id.prodMk measurable_const
  rw [Measure.bind_map hf.aemeasurable (S.postKernel t a).measurable.aemeasurable,
    ObserverScheduler.rawObsKernel_apply, ObserverScheduler.effectiveObsKernel_apply]; congr 1
instance ObserverScheduler.isMarkovKernel_jointEffectiveObsKernel (t : ℕ) (a : Advice) :
    IsMarkovKernel (S.jointEffectiveObsKernel t a) := by
  rw [ObserverScheduler.jointEffectiveObsKernel]; infer_instance

/-- Scheduled triple `(sid_t, π_t, g_t)` extracted from `(t, a, tr_{<t})`. -/
def ObserverScheduler.scheduledTriple (t : ℕ) (a : Advice) (tr : PubTr G t) :
    G.SID × ObserverChannel.{u, v} G.X × Kernel G.Sigma G.Sigma :=
  (S.sidOf t a tr, S.obsOf t a tr, S.postOf t a tr)
/-- Definitional unfolding of `ObserverScheduler.scheduledTriple`. -/
theorem ObserverScheduler.scheduledTriple_def (t : ℕ) (a : Advice) (tr : PubTr G t) :
    S.scheduledTriple t a tr = (S.sidOf t a tr, S.obsOf t a tr, S.postOf t a tr) := by rfl
end SchedulerKernels

/-- Interactive polynomial-size wrapper context `C[·]`. -/
structure InteractiveContext (G : InteractiveOQSG.{u, v}) (Advice : Type u)
    [MeasurableSpace Advice] where
  /-- Scheduled invocation argument. -/ invokeArgOf : (t : ℕ) → Advice → PubTr G t → G.InvokeArg
  measurable_invokeArgOf : ∀ t, Measurable (fun p : Advice × PubTr G t ↦ invokeArgOf t p.1 p.2)
  /-- Scheduled continuation action. -/ actOf : (t : ℕ) → Advice → PubTr G t → G.Act
  measurable_actOf : ∀ t, Measurable (fun p : Advice × PubTr G t ↦ actOf t p.1 p.2)
  /-- Scheduled oracle query. -/ oracleOf : (t : ℕ) → Advice → PubTr G t → G.Oracle
  measurable_oracleOf : ∀ t, Measurable (fun p : Advice × PubTr G t ↦ oracleOf t p.1 p.2)
  /-- Scheduled leakage index. -/ leakIdxOf : (t : ℕ) → Advice → PubTr G t → G.LeakIdx
  measurable_leakIdxOf : ∀ t, Measurable (fun p : Advice × PubTr G t ↦ leakIdxOf t p.1 p.2)
  /-- Oracle reply forwarding kernel. -/
  forwardKernel : (t : ℕ) → Kernel (G.OracleAns × Advice × PubTr G t) G.OracleAns
  isMarkov_forwardKernel : ∀ t, IsMarkovKernel (forwardKernel t)
  /-- Per-step runtime overhead. -/ stepTime : ℕ → ℕ
  poly_time : ∃ p : Polynomial ℕ, ∀ lam, stepTime lam ≤ p.eval lam
scoped[Papers.arxiv_2607_03610] attribute [instance] InteractiveContext.isMarkov_forwardKernel

/-- Nonuniform interactive environment `Z = (Z_alg, a_λ)`. -/
structure InteractiveEnvironment (G : InteractiveOQSG.{u, v}) (Advice : Type u)
    [MeasurableSpace Advice] where
  /-- Random-tape space. -/ Tape : Type r
  /-- Measurable space on `Tape`. -/ [instMeasTape : MeasurableSpace Tape]
  /-- Random-tape distribution. -/ tapeLaw : Measure Tape
  [instProbTape : IsProbabilityMeasure tapeLaw]
  /-- Nonuniform advice sequence. -/ advice : ℕ → Advice
  /-- Transcript distinguisher family. -/
  distinguisher : (T : ℕ) → CompDistinguisher (Advice × PubTr G T) Tape tapeLaw
  poly_size : ∃ p : Polynomial ℕ, ∀ T, (distinguisher T).circuitSize ≤ p.eval T
scoped[Papers.arxiv_2607_03610] attribute [instance]
  InteractiveEnvironment.instMeasTape InteractiveEnvironment.instProbTape

/-- Internal state `(q_Pi(x), sid, tr, z)` stored by the ideal quotient functionality. -/
structure IdealQuotientState (X : Type u) [MeasurableSpace X]
    (Pi : Set (ObserverChannel.{u, v} X)) (SID Tr : Type*) where
  /-- Quotient state class. -/ quot : ObsQuotient X Pi
  /-- Session identifier. -/ sid : SID
  /-- Public transcript prefix. -/ tr : Tr
  /-- Scalar boundary value. -/ boundary : ℝ

/-- Ideal quotient functionality `F_{Pi, B}` on `ObsQuotient G.X G.Pi`. -/
structure IdealQuotientFunctionality (G : InteractiveOQSG.{u, v}) where
  /-- Scalar boundary functional. -/ B : G.X → ℝ
  hB_nonneg : ∀ x, 0 ≤ B x
  /-- Initial quotient distribution. -/ initQuotLaw : Measure (ObsQuotient G.X G.Pi)
  [instProbInitQuot : IsProbabilityMeasure initQuotLaw]
  /-- Quotient pushforward step kernel. -/ quotStepKernel :
    Kernel (ObsQuotient G.X G.Pi × G.SID × G.InvokeArg × G.Act) (ObsQuotient G.X G.Pi)
  [instMarkovQuotStep : IsMarkovKernel quotStepKernel]
  /-- Ideal oracle answer kernel. -/ idealOracleKernel : (t : ℕ) →
    Kernel (ObsQuotient G.X G.Pi × G.Oracle × PubTr G t) G.OracleAns
  [instMarkovIdealOracle : ∀ t, IsMarkovKernel (idealOracleKernel t)]
  /-- Ideal leakage label kernel. -/ idealLeakKernel : (t : ℕ) →
    Kernel (ObsQuotient G.X G.Pi × G.SID × G.LeakIdx × PubTr G t) G.LeakLabel
  [instMarkovIdealLeak : ∀ t, IsMarkovKernel (idealLeakKernel t)]
  /-- Ideal abort bit kernel. -/ idealAbortKernel : (t : ℕ) →
    Kernel (ObsQuotient G.X G.Pi × G.SID × PubTr G t) Bool
  [instMarkovIdealAbort : ∀ t, IsMarkovKernel (idealAbortKernel t)]
scoped[Papers.arxiv_2607_03610] attribute [instance] IdealQuotientFunctionality.instProbInitQuot
  IdealQuotientFunctionality.instMarkovQuotStep IdealQuotientFunctionality.instMarkovIdealOracle
  IdealQuotientFunctionality.instMarkovIdealLeak IdealQuotientFunctionality.instMarkovIdealAbort

/-- Simulator/adaptor `S` bridging the real interface to `F_{Pi, B}`. -/
structure SimulatorAdaptor (G : InteractiveOQSG.{u, v}) (F : IdealQuotientFunctionality G) where
  /-- Conditional representative sampler. -/
  repSampler : (t : ℕ) → Kernel (ObsQuotient G.X G.Pi × PubTr G t) G.X
  [instMarkovRep : ∀ t, IsMarkovKernel (repSampler t)]
  /-- Simulated oracle reply kernel. -/ adaptOracle : (t : ℕ) →
    Kernel (ObsQuotient G.X G.Pi × G.Oracle × PubTr G t) G.OracleAns
  [instMarkovAdaptOracle : ∀ t, IsMarkovKernel (adaptOracle t)]
  /-- Simulated leakage label kernel. -/ adaptLeak : (t : ℕ) →
    Kernel (ObsQuotient G.X G.Pi × G.SID × G.LeakIdx × PubTr G t) G.LeakLabel
  [instMarkovAdaptLeak : ∀ t, IsMarkovKernel (adaptLeak t)]
  /-- Simulated abort bit kernel. -/ adaptAbort : (t : ℕ) →
    Kernel (ObsQuotient G.X G.Pi × G.SID × PubTr G t) Bool
  [instMarkovAdaptAbort : ∀ t, IsMarkovKernel (adaptAbort t)]
  /-- Simulator runtime per step. -/ stepTime : ℕ → ℕ
  poly_time : ∃ p : Polynomial ℕ, ∀ lam, stepTime lam ≤ p.eval lam
scoped[Papers.arxiv_2607_03610] attribute [instance]
  SimulatorAdaptor.instMarkovRep SimulatorAdaptor.instMarkovAdaptOracle
  SimulatorAdaptor.instMarkovAdaptLeak SimulatorAdaptor.instMarkovAdaptAbort

@[fun_prop] private lemma measurable_pubSnoc {α : Type*} [MeasurableSpace α] (n : ℕ) :
    Measurable (fun p : (Fin n → α) × α ↦ (@Fin.snoc n (fun _ ↦ α) p.1 p.2)) := by
  refine measurable_pi_iff.2 <| Fin.lastCases (by simp [measurable_snd]) fun j ↦ ?_
  simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst

/-- Finite-horizon sequential kernel trajectory law from `μ₀` along `stepK t`. -/
noncomputable def seqTrajLaw {Pref : ℕ → Type*} [∀ t, MeasurableSpace (Pref t)]
    (μ₀ : Measure (Pref 0)) (stepK : ∀ t, Kernel (Pref t) (Pref (t + 1))) :
    (T : ℕ) → Measure (Pref T)
  | 0 => μ₀ | t + 1 => (seqTrajLaw μ₀ stepK t).bind (stepK t)
/-- Base evaluation of `seqTrajLaw`. -/
@[simp, grind =] theorem seqTrajLaw_zero {Pref : ℕ → Type*} [∀ t, MeasurableSpace (Pref t)]
    (μ₀ : Measure (Pref 0)) (stepK : ∀ t, Kernel (Pref t) (Pref (t + 1))) :
    seqTrajLaw μ₀ stepK 0 = μ₀ := by rfl
/-- Step evaluation of `seqTrajLaw`. -/
@[simp, grind =] theorem seqTrajLaw_succ {Pref : ℕ → Type*} [∀ t, MeasurableSpace (Pref t)]
    (μ₀ : Measure (Pref 0)) (stepK : ∀ t, Kernel (Pref t) (Pref (t + 1))) (t : ℕ) :
    seqTrajLaw μ₀ stepK (t + 1) = (seqTrajLaw μ₀ stepK t).bind (stepK t) := by rfl
instance isProbabilityMeasure_seqTrajLaw {Pref : ℕ → Type*} [∀ t, MeasurableSpace (Pref t)]
    (μ₀ : Measure (Pref 0)) [IsProbabilityMeasure μ₀]
    (stepK : ∀ t, Kernel (Pref t) (Pref (t + 1))) [∀ t, IsMarkovKernel (stepK t)]
    (T : ℕ) : IsProbabilityMeasure (seqTrajLaw μ₀ stepK T) := by
  induction T with
  | zero => rw [seqTrajLaw_zero]; exact ‹IsProbabilityMeasure μ₀›
  | succ _ _ => rw [seqTrajLaw_succ]; infer_instance

/-- Telescoping total-variation bound between two sequential kernel trajectory laws. -/
theorem probTvDist_seqTrajLaw_le {Pref : ℕ → Type*} [∀ t, MeasurableSpace (Pref t)]
    (μ₀ ν₀ : Measure (Pref 0)) [IsProbabilityMeasure ν₀]
    (step₀ step₁ : ∀ t, Kernel (Pref t) (Pref (t + 1)))
    [∀ t, IsMarkovKernel (step₀ t)] [∀ t, IsMarkovKernel (step₁ t)]
    {η : ℝ} {δ : ℕ → ℝ} (hη : probTvDist μ₀ ν₀ ≤ η)
    (hstep : ∀ t p, probTvDist (step₀ t p) (step₁ t p) ≤ δ t) (T : ℕ) :
    probTvDist (seqTrajLaw μ₀ step₀ T) (seqTrajLaw ν₀ step₁ T) ≤
      η + ∑ t ∈ Finset.range T, δ t := by
  induction T with
  | zero => simpa using hη
  | succ t ih =>
    rw [seqTrajLaw_succ, seqTrajLaw_succ, Finset.sum_range_succ]
    have hL := (probTvDist_bind_left_le (step₀ t) _ (seqTrajLaw ν₀ step₁ t)).trans ih
    have hR := probTvDist_bind_right_le (seqTrajLaw ν₀ step₁ t) (step₀ t) (step₁ t) (hstep t)
    exact (probTvDist_triangle _ _ _).trans ((add_le_add hL hR).trans_eq (add_assoc _ _ _))

/-- Quotient-projected telescoping bound between two sequential kernel trajectory laws. -/
theorem probTvDist_seqTrajLaw_map_le {Pref₀ Pref₁ : ℕ → Type*}
    [∀ t, MeasurableSpace (Pref₀ t)] [∀ t, MeasurableSpace (Pref₁ t)]
    (proj : ∀ t, Pref₀ t → Pref₁ t) (hproj : ∀ t, Measurable (proj t))
    (μ₀ : Measure (Pref₀ 0)) (ν₀ : Measure (Pref₁ 0)) [IsProbabilityMeasure μ₀]
    (step₀ : ∀ t, Kernel (Pref₀ t) (Pref₀ (t + 1)))
    (step₁ : ∀ t, Kernel (Pref₁ t) (Pref₁ (t + 1)))
    [∀ t, IsMarkovKernel (step₀ t)] [∀ t, IsMarkovKernel (step₁ t)]
    {η : ℝ} {δ : ℕ → ℝ} (hη : probTvDist (μ₀.map (proj 0)) ν₀ ≤ η)
    (hstep : ∀ t p, probTvDist ((step₀ t p).map (proj (t + 1))) (step₁ t (proj t p)) ≤ δ t)
    (T : ℕ) :
    probTvDist ((seqTrajLaw μ₀ step₀ T).map (proj T)) (seqTrajLaw ν₀ step₁ T) ≤
      η + ∑ t ∈ Finset.range T, δ t := by
  induction T with
  | zero => simpa using hη
  | succ t ih =>
    rw [seqTrajLaw_succ, seqTrajLaw_succ, Finset.sum_range_succ,
      Measure.map_bind (step₀ t).aemeasurable (hproj (t + 1)).aemeasurable,
      Measure.bind_congr_right (Filter.Eventually.of_forall fun p ↦
        (Kernel.map_apply (step₀ t) (hproj (t + 1)) p).symm)]
    have _ := Kernel.IsMarkovKernel.map (step₀ t) (hproj (t + 1))
    have hmid : ((seqTrajLaw μ₀ step₀ t).map (proj t)).bind (step₁ t) =
        (seqTrajLaw μ₀ step₀ t).bind (fun p ↦ step₁ t (proj t p)) :=
      Measure.bind_map (hproj t).aemeasurable (step₁ t).aemeasurable
    have hL : probTvDist ((seqTrajLaw μ₀ step₀ t).bind ((step₀ t).map (proj (t + 1))))
        ((seqTrajLaw μ₀ step₀ t).bind (fun p ↦ step₁ t (proj t p))) ≤ δ t :=
      probTvDist_bind_right_le _ _ ((step₁ t).comap (proj t) (hproj t)) fun p ↦ by
        rw [Kernel.map_apply _ (hproj (t + 1)), Kernel.comap_apply]; exact hstep t p
    have hR := (probTvDist_bind_left_le (step₁ t) ((seqTrajLaw μ₀ step₀ t).map (proj t))
      (seqTrajLaw ν₀ step₁ t)).trans ih
    have htri := probTvDist_triangle
      ((seqTrajLaw μ₀ step₀ t).bind ((step₀ t).map (proj (t + 1))))
      (((seqTrajLaw μ₀ step₀ t).map (proj t)).bind (step₁ t))
      ((seqTrajLaw ν₀ step₁ t).bind (step₁ t))
    rw [hmid] at hR htri; linarith

/-- Prefix-state product `State × (Fin t → PubStep SID OracleAns LeakLabel Sigma)`. -/
abbrev StepPrefix (State SID OracleAns LeakLabel Sigma : Type*) (t : ℕ) :=
  State × (Fin t → PubStep SID OracleAns LeakLabel Sigma)

/-- Modular one-step execution kernel assembling `(nextState, sid, obs, orac, leak, abort)`. -/
noncomputable def assembleStepKernel {State SID OracleAns LeakLabel Sigma : Type*}
    [MeasurableSpace State] [MeasurableSpace SID] [MeasurableSpace OracleAns]
    [MeasurableSpace LeakLabel] [MeasurableSpace Sigma] (t : ℕ)
    (nextStateK : Kernel (StepPrefix State SID OracleAns LeakLabel Sigma t) State)
    (sidF : (Fin t → PubStep SID OracleAns LeakLabel Sigma) → SID) (hsid : Measurable sidF)
    (obsK : Kernel (StepPrefix State SID OracleAns LeakLabel Sigma t) Sigma)
    (oracK : Kernel (StepPrefix State SID OracleAns LeakLabel Sigma t) OracleAns)
    (leakK : Kernel (StepPrefix State SID OracleAns LeakLabel Sigma t) LeakLabel)
    (abortK : Kernel (StepPrefix State SID OracleAns LeakLabel Sigma t) Bool) :
    Kernel (StepPrefix State SID OracleAns LeakLabel Sigma t)
      (StepPrefix State SID OracleAns LeakLabel Sigma (t + 1)) :=
  let sidK := Kernel.deterministic (fun p : StepPrefix State SID OracleAns LeakLabel Sigma t ↦
    sidF p.2) (hsid.comp measurable_snd)
  let pubK := (sidK ×ₖ (obsK ×ₖ (oracK ×ₖ (leakK ×ₖ abortK)))).map
    (pubStepMeasurableEquiv SID OracleAns LeakLabel Sigma).symm
  (Kernel.id ×ₖ (nextStateK ×ₖ pubK)).map fun q ↦
    (q.2.1, @Fin.snoc t (fun _ ↦ PubStep SID OracleAns LeakLabel Sigma) q.1.2 q.2.2)

instance isMarkovKernel_assembleStepKernel {State SID OracleAns LeakLabel Sigma : Type*}
    [MeasurableSpace State] [MeasurableSpace SID] [MeasurableSpace OracleAns]
    [MeasurableSpace LeakLabel] [MeasurableSpace Sigma] (t : ℕ)
    (nextStateK : Kernel (StepPrefix State SID OracleAns LeakLabel Sigma t) State)
    [IsMarkovKernel nextStateK]
    (sidF : (Fin t → PubStep SID OracleAns LeakLabel Sigma) → SID) (hsid : Measurable sidF)
    (obsK : Kernel (StepPrefix State SID OracleAns LeakLabel Sigma t) Sigma) [IsMarkovKernel obsK]
    (oracK : Kernel (StepPrefix State SID OracleAns LeakLabel Sigma t) OracleAns)
    [IsMarkovKernel oracK]
    (leakK : Kernel (StepPrefix State SID OracleAns LeakLabel Sigma t) LeakLabel)
    [IsMarkovKernel leakK]
    (abortK : Kernel (StepPrefix State SID OracleAns LeakLabel Sigma t) Bool)
    [IsMarkovKernel abortK] :
    IsMarkovKernel (assembleStepKernel t nextStateK sidF hsid obsK oracK leakK abortK) := by
  dsimp [assembleStepKernel]
  have hm := (pubStepMeasurableEquiv SID OracleAns LeakLabel Sigma).symm.measurable
  have _ : IsMarkovKernel ((Kernel.deterministic
      (fun p : StepPrefix State SID OracleAns LeakLabel Sigma t ↦ sidF p.2)
      (hsid.comp measurable_snd) ×ₖ (obsK ×ₖ (oracK ×ₖ (leakK ×ₖ abortK)))).map
      (pubStepMeasurableEquiv SID OracleAns LeakLabel Sigma).symm) := Kernel.IsMarkovKernel.map _ hm
  exact Kernel.IsMarkovKernel.map _ (measurable_snd.fst.prodMk
    ((measurable_pubSnoc t).comp (measurable_fst.snd.prodMk measurable_snd.snd)))

/-- Pointwise evaluation of `assembleStepKernel` pushed along `Prod.map f id`. -/
theorem assembleStepKernel_map_prodMap {State State' SID OracleAns LeakLabel Sigma : Type*}
    [MeasurableSpace State] [MeasurableSpace State'] [MeasurableSpace SID]
    [MeasurableSpace OracleAns] [MeasurableSpace LeakLabel] [MeasurableSpace Sigma] (t : ℕ)
    (f : State → State') (hf : Measurable f)
    (nextStateK : Kernel (StepPrefix State SID OracleAns LeakLabel Sigma t) State)
    [IsMarkovKernel nextStateK]
    (sidF : (Fin t → PubStep SID OracleAns LeakLabel Sigma) → SID) (hsid : Measurable sidF)
    (obsK : Kernel (StepPrefix State SID OracleAns LeakLabel Sigma t) Sigma) [IsMarkovKernel obsK]
    (oracK : Kernel (StepPrefix State SID OracleAns LeakLabel Sigma t) OracleAns)
    [IsMarkovKernel oracK]
    (leakK : Kernel (StepPrefix State SID OracleAns LeakLabel Sigma t) LeakLabel)
    [IsMarkovKernel leakK]
    (abortK : Kernel (StepPrefix State SID OracleAns LeakLabel Sigma t) Bool)
    [IsMarkovKernel abortK] (s : State) (tr : Fin t → PubStep SID OracleAns LeakLabel Sigma) :
    ((assembleStepKernel t nextStateK sidF hsid obsK oracK leakK abortK (s, tr)).map
        (Prod.map f id)) =
      (((nextStateK (s, tr)).map f).prod
        ((((Measure.dirac (sidF tr)).prod ((obsK (s, tr)).prod ((oracK (s, tr)).prod
          ((leakK (s, tr)).prod (abortK (s, tr)))))).map
          (pubStepMeasurableEquiv SID OracleAns LeakLabel Sigma).symm))).map
        (fun w ↦ (w.1, @Fin.snoc t (fun _ ↦ PubStep SID OracleAns LeakLabel Sigma) tr w.2)) := by
  dsimp [assembleStepKernel]
  have hm_snoc : Measurable (fun q : StepPrefix State SID OracleAns LeakLabel Sigma t ×
      (State × PubStep SID OracleAns LeakLabel Sigma) ↦
      (q.2.1, @Fin.snoc t (fun _ ↦ PubStep SID OracleAns LeakLabel Sigma) q.1.2 q.2.2)) :=
    measurable_snd.fst.prodMk
      ((measurable_pubSnoc t).comp (measurable_fst.snd.prodMk measurable_snd.snd))
  have hm_pub := (pubStepMeasurableEquiv SID OracleAns LeakLabel Sigma).symm.measurable
  have hm_w : Measurable (fun w : State' × PubStep SID OracleAns LeakLabel Sigma ↦
      (w.1, @Fin.snoc t (fun _ ↦ PubStep SID OracleAns LeakLabel Sigma) tr w.2)) :=
    measurable_fst.prodMk ((measurable_pubSnoc t).comp (measurable_const.prodMk measurable_snd))
  rw [Kernel.map_apply _ hm_snoc, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map hm_snoc measurable_prodMk_left,
    Measure.map_map (hf.prodMap measurable_id) (hm_snoc.comp measurable_prodMk_left),
    Kernel.prod_apply, Kernel.map_apply _ hm_pub, Kernel.prod_apply,
    Kernel.deterministic_apply (f := fun p : State × _ ↦ sidF p.2) (hsid.comp measurable_snd),
    Kernel.prod_apply, Kernel.prod_apply, Kernel.prod_apply]
  have heq : ((Prod.map f id) ∘ (fun q ↦ (q.2.1,
      @Fin.snoc t (fun _ ↦ PubStep SID OracleAns LeakLabel Sigma) q.1.2 q.2.2)) ∘
      Prod.mk (s, tr)) = (fun w : State' × PubStep SID OracleAns LeakLabel Sigma ↦
        (w.1, @Fin.snoc t (fun _ ↦ PubStep SID OracleAns LeakLabel Sigma) tr w.2)) ∘
        (Prod.map f id) := rfl
  rw [heq, ← Measure.map_map hm_w (hf.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id]

section RealAndIdealLaws
variable (G : InteractiveOQSG.{u, v}) {Advice : Type u} [MeasurableSpace Advice]

/-- One-step real execution kernel updating `(x, tr)` along `G`, `𝒞`, `S`, `a`. -/
noncomputable def realStepKernel (𝒞 : InteractiveContext G Advice)
    (S : ObserverScheduler G Advice) (a : Advice) (t : ℕ) :
    Kernel (G.X × PubTr G t) (G.X × PubTr G (t + 1)) :=
  have _ := (S.measurable_sidOf t).comp (measurable_const.prodMk measurable_id)
  have _ := (𝒞.measurable_invokeArgOf t).comp (measurable_const.prodMk measurable_id)
  have _ := (𝒞.measurable_actOf t).comp (measurable_const.prodMk measurable_id)
  have _ := (𝒞.measurable_oracleOf t).comp (measurable_const.prodMk measurable_id)
  have _ := (𝒞.measurable_leakIdxOf t).comp (measurable_const.prodMk measurable_id)
  assembleStepKernel t
    (G.stepTransitionKernel.comap
      (fun p ↦ (p.1, S.sidOf t a p.2, 𝒞.invokeArgOf t a p.2, 𝒞.actOf t a p.2)) (by fun_prop))
    (S.sidOf t a) (by fun_prop) (S.jointEffectiveObsKernel t a)
    ((𝒞.forwardKernel t).comp
      ((G.oracleKernel.comap (fun p ↦ (p.1, 𝒞.oracleOf t a p.2)) (by fun_prop)) ×ₖ
        Kernel.deterministic (fun p ↦ (a, p.2)) (by fun_prop)))
    (G.leakKernel.comap (fun p ↦ (p.1, S.sidOf t a p.2, 𝒞.leakIdxOf t a p.2)) (by fun_prop))
    (G.abortKernel.comap (fun p ↦ (p.1, S.sidOf t a p.2)) (by fun_prop))
instance isMarkovKernel_realStepKernel (𝒞 : InteractiveContext G Advice)
    (S : ObserverScheduler G Advice) (a : Advice) (t : ℕ) :
    IsMarkovKernel (realStepKernel G 𝒞 S a t) := by dsimp [realStepKernel]; infer_instance

/-- Real execution trace distribution on `PubTr G T` under `G`, `𝒞`, `S`, and `a`. -/
noncomputable def realTraceLaw (𝒞 : InteractiveContext G Advice)
    (S : ObserverScheduler G Advice) (a : Advice) (T : ℕ) : Measure (PubTr G T) :=
  (seqTrajLaw (G.initLaw.map fun x ↦ (x, Fin.elim0)) (realStepKernel G 𝒞 S a) T).map Prod.snd
/-- Definitional unfolding of `realTraceLaw`. -/
theorem realTraceLaw_def (𝒞 : InteractiveContext G Advice)
    (S : ObserverScheduler G Advice) (a : Advice) (T : ℕ) :
    realTraceLaw G 𝒞 S a T =
      (seqTrajLaw (G.initLaw.map fun x ↦ (x, Fin.elim0))
        (realStepKernel G 𝒞 S a) T).map Prod.snd := by rfl
instance isProbabilityMeasure_realTraceLaw (𝒞 : InteractiveContext G Advice)
    (S : ObserverScheduler G Advice) (a : Advice) (T : ℕ) :
    IsProbabilityMeasure (realTraceLaw G 𝒞 S a T) := by
  dsimp [realTraceLaw]
  have _ : IsProbabilityMeasure (G.initLaw.map fun x : G.X ↦ (x, (Fin.elim0 : PubTr G 0))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_id.prodMk measurable_const).aemeasurable).2
      inferInstance
  exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance

/-- One-step ideal execution kernel for `S^{F_{Pi, B}}` on `(ObsQuotient G.X G.Pi × tr)`. -/
noncomputable def idealStepKernel (F : IdealQuotientFunctionality G)
    (𝒮 : SimulatorAdaptor G F) (𝒞 : InteractiveContext G Advice)
    (S : ObserverScheduler G Advice) (a : Advice) (t : ℕ) :
    Kernel (ObsQuotient G.X G.Pi × PubTr G t) (ObsQuotient G.X G.Pi × PubTr G (t + 1)) :=
  have _ := (S.measurable_sidOf t).comp (measurable_const.prodMk measurable_id)
  have _ := (𝒞.measurable_invokeArgOf t).comp (measurable_const.prodMk measurable_id)
  have _ := (𝒞.measurable_actOf t).comp (measurable_const.prodMk measurable_id)
  have _ := (𝒞.measurable_oracleOf t).comp (measurable_const.prodMk measurable_id)
  have _ := (𝒞.measurable_leakIdxOf t).comp (measurable_const.prodMk measurable_id)
  assembleStepKernel t
    (F.quotStepKernel.comap
      (fun p ↦ (p.1, S.sidOf t a p.2, 𝒞.invokeArgOf t a p.2, 𝒞.actOf t a p.2)) (by fun_prop))
    (S.sidOf t a) (by fun_prop)
    (S.jointEffectiveObsKernel t a ∘ₖ
      (𝒮.repSampler t ×ₖ Kernel.deterministic Prod.snd measurable_snd))
    ((𝒞.forwardKernel t).comp
      (((𝒮.adaptOracle t).comap (fun p ↦ (p.1, 𝒞.oracleOf t a p.2, p.2)) (by fun_prop)) ×ₖ
        Kernel.deterministic (fun p ↦ (a, p.2)) (by fun_prop)))
    ((𝒮.adaptLeak t).comap
      (fun p ↦ (p.1, S.sidOf t a p.2, 𝒞.leakIdxOf t a p.2, p.2)) (by fun_prop))
    ((𝒮.adaptAbort t).comap (fun p ↦ (p.1, S.sidOf t a p.2, p.2)) (by fun_prop))
instance isMarkovKernel_idealStepKernel (F : IdealQuotientFunctionality G)
    (𝒮 : SimulatorAdaptor G F) (𝒞 : InteractiveContext G Advice)
    (S : ObserverScheduler G Advice) (a : Advice) (t : ℕ) :
    IsMarkovKernel (idealStepKernel G F 𝒮 𝒞 S a t) := by dsimp [idealStepKernel]; infer_instance

/-- Ideal execution trace distribution on `PubTr G T` under `S^{F_{Pi, B}}`. -/
noncomputable def idealTraceLaw (F : IdealQuotientFunctionality G)
    (𝒮 : SimulatorAdaptor G F) (𝒞 : InteractiveContext G Advice)
    (S : ObserverScheduler G Advice) (a : Advice) (T : ℕ) : Measure (PubTr G T) :=
  (seqTrajLaw (F.initQuotLaw.map fun q ↦ (q, Fin.elim0))
    (idealStepKernel G F 𝒮 𝒞 S a) T).map Prod.snd
/-- Definitional unfolding of `idealTraceLaw`. -/
theorem idealTraceLaw_def (F : IdealQuotientFunctionality G)
    (𝒮 : SimulatorAdaptor G F) (𝒞 : InteractiveContext G Advice)
    (S : ObserverScheduler G Advice) (a : Advice) (T : ℕ) :
    idealTraceLaw G F 𝒮 𝒞 S a T =
      (seqTrajLaw (F.initQuotLaw.map fun q ↦ (q, Fin.elim0))
        (idealStepKernel G F 𝒮 𝒞 S a) T).map Prod.snd := by rfl
instance isProbabilityMeasure_idealTraceLaw (F : IdealQuotientFunctionality G)
    (𝒮 : SimulatorAdaptor G F) (𝒞 : InteractiveContext G Advice)
    (S : ObserverScheduler G Advice) (a : Advice) (T : ℕ) :
    IsProbabilityMeasure (idealTraceLaw G F 𝒮 𝒞 S a T) := by
  dsimp [idealTraceLaw]
  have _ : IsProbabilityMeasure
      (F.initQuotLaw.map fun q : ObsQuotient G.X G.Pi ↦ (q, (Fin.elim0 : PubTr G 0))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_id.prodMk measurable_const).aemeasurable).2
      inferInstance
  exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
end RealAndIdealLaws

end ExecutionMachines

/-! ### Named Interface Lemmas -/

section InterfaceLemmas

/-- Characterization of normalized total-variation distance via `(μ ⊓ ν).real Set.univ`. -/
theorem probTvDist_eq_one_sub_inf_real_univ {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    probTvDist μ ν = 1 - (μ ⊓ ν).real Set.univ := by
  rw [probTvDist_def, tvDist_eq_two_mul_real_univ_sub_inf_real_univ (by simp), probReal_univ]; ring

/-- Product total-variation inequality (binary product) on arbitrary measurable spaces. -/
theorem probTvDist_prod_le_one_sub_mul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₀ ν₀ : Measure α) (μ₁ ν₁ : Measure β) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν₀]
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁] :
    probTvDist (μ₀.prod μ₁) (ν₀.prod ν₁) ≤
      1 - (1 - probTvDist μ₀ ν₀) * (1 - probTvDist μ₁ ν₁) := by
  let m₀ := μ₀ ⊓ ν₀; let m₁ := μ₁ ⊓ ν₁
  have _ : IsFiniteMeasure m₀ := isFiniteMeasure_of_le μ₀ inf_le_left
  have _ : IsFiniteMeasure m₁ := isFiniteMeasure_of_le μ₁ inf_le_left
  have _ : IsFiniteMeasure ((μ₀.prod μ₁) ⊓ (ν₀.prod ν₁)) :=
    isFiniteMeasure_of_le (μ₀.prod μ₁) inf_le_left
  have hm : (m₀.prod m₁).real Set.univ ≤ ((μ₀.prod μ₁) ⊓ (ν₀.prod ν₁)).real Set.univ :=
    ENNReal.toReal_mono (measure_ne_top _ _) ((le_inf (Measure.prod_mono inf_le_left inf_le_left)
      (Measure.prod_mono inf_le_right inf_le_right)) Set.univ)
  have hp : (m₀.prod m₁).real Set.univ = m₀.real Set.univ * m₁.real Set.univ := by
    rw [measureReal_def, measureReal_def, measureReal_def, ← Set.univ_prod_univ,
      Measure.prod_prod, ENNReal.toReal_mul]
  simp only [probTvDist_eq_one_sub_inf_real_univ]; linarith [hm, hp]

/-- Product total-variation sum bound (binary product). -/
theorem probTvDist_prod_le_add {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₀ ν₀ : Measure α) (μ₁ ν₁ : Measure β) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν₀]
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁] :
    probTvDist (μ₀.prod μ₁) (ν₀.prod ν₁) ≤ probTvDist μ₀ ν₀ + probTvDist μ₁ ν₁ := by
  have h0 := probTvDist_nonneg μ₀ ν₀; have h1 := probTvDist_nonneg μ₁ ν₁
  have hm := probTvDist_prod_le_one_sub_mul μ₀ ν₀ μ₁ ν₁; nlinarith

/-- Unified step-kernel total-variation bound for `assembleStepKernel` under projection `proj`. -/
theorem probTvDist_assembleStepKernel_map_le {State₀ State₁ SID OracleAns LeakLabel Sigma : Type*}
    [MeasurableSpace State₀] [MeasurableSpace State₁] [MeasurableSpace SID]
    [MeasurableSpace OracleAns] [MeasurableSpace LeakLabel] [MeasurableSpace Sigma] (t : ℕ)
    (proj : State₀ → State₁) (hproj : Measurable proj)
    (nextState₀ : Kernel (StepPrefix State₀ SID OracleAns LeakLabel Sigma t) State₀)
    [IsMarkovKernel nextState₀]
    (nextState₁ : Kernel (StepPrefix State₁ SID OracleAns LeakLabel Sigma t) State₁)
    [IsMarkovKernel nextState₁]
    (sidF : (Fin t → PubStep SID OracleAns LeakLabel Sigma) → SID) (hsid : Measurable sidF)
    (obs₀ : Kernel (StepPrefix State₀ SID OracleAns LeakLabel Sigma t) Sigma) [IsMarkovKernel obs₀]
    (obs₁ : Kernel (StepPrefix State₁ SID OracleAns LeakLabel Sigma t) Sigma) [IsMarkovKernel obs₁]
    (orac₀ : Kernel (StepPrefix State₀ SID OracleAns LeakLabel Sigma t) OracleAns)
    [IsMarkovKernel orac₀]
    (orac₁ : Kernel (StepPrefix State₁ SID OracleAns LeakLabel Sigma t) OracleAns)
    [IsMarkovKernel orac₁]
    (leak₀ : Kernel (StepPrefix State₀ SID OracleAns LeakLabel Sigma t) LeakLabel)
    [IsMarkovKernel leak₀]
    (leak₁ : Kernel (StepPrefix State₁ SID OracleAns LeakLabel Sigma t) LeakLabel)
    [IsMarkovKernel leak₁]
    (abort₀ : Kernel (StepPrefix State₀ SID OracleAns LeakLabel Sigma t) Bool)
    [IsMarkovKernel abort₀]
    (abort₁ : Kernel (StepPrefix State₁ SID OracleAns LeakLabel Sigma t) Bool)
    [IsMarkovKernel abort₁] (s : State₀) (tr : Fin t → PubStep SID OracleAns LeakLabel Sigma) :
    probTvDist
      ((assembleStepKernel t nextState₀ sidF hsid obs₀ orac₀ leak₀ abort₀ (s, tr)).map
        (Prod.map proj id))
      (assembleStepKernel t nextState₁ sidF hsid obs₁ orac₁ leak₁ abort₁ (proj s, tr)) ≤
      probTvDist ((nextState₀ (s, tr)).map proj) (nextState₁ (proj s, tr)) +
      probTvDist (obs₀ (s, tr)) (obs₁ (proj s, tr)) +
      probTvDist (orac₀ (s, tr)) (orac₁ (proj s, tr)) +
      probTvDist (leak₀ (s, tr)) (leak₁ (proj s, tr)) +
      probTvDist (abort₀ (s, tr)) (abort₁ (proj s, tr)) := by
  have heq₁ : assembleStepKernel t nextState₁ sidF hsid obs₁ orac₁ leak₁ abort₁ (proj s, tr) =
      ((assembleStepKernel t nextState₁ sidF hsid obs₁ orac₁ leak₁ abort₁ (proj s, tr)).map
        (Prod.map id id)) := by simp
  rw [heq₁, assembleStepKernel_map_prodMap t proj hproj, assembleStepKernel_map_prodMap t id
    measurable_id, Measure.map_id]
  have hm_w : Measurable (fun w : State₁ × PubStep SID OracleAns LeakLabel Sigma ↦
      (w.1, @Fin.snoc t (fun _ ↦ PubStep SID OracleAns LeakLabel Sigma) tr w.2)) :=
    measurable_fst.prodMk ((measurable_pubSnoc t).comp (measurable_const.prodMk measurable_snd))
  have hm_pub := (pubStepMeasurableEquiv SID OracleAns LeakLabel Sigma).symm.measurable
  refine (probTvDist_map_le hm_w _ _).trans ?_
  let tup₀ := (Measure.dirac (sidF tr)).prod
    ((obs₀ (s, tr)).prod ((orac₀ (s, tr)).prod ((leak₀ (s, tr)).prod (abort₀ (s, tr)))))
  let tup₁ := (Measure.dirac (sidF tr)).prod
    ((obs₁ (proj s, tr)).prod ((orac₁ (proj s, tr)).prod
      ((leak₁ (proj s, tr)).prod (abort₁ (proj s, tr)))))
  have _ : IsProbabilityMeasure ((nextState₀ (s, tr)).map proj) :=
    (Measure.isProbabilityMeasure_map_iff hproj.aemeasurable).2 inferInstance
  have _ : IsProbabilityMeasure
      (tup₀.map (pubStepMeasurableEquiv SID OracleAns LeakLabel Sigma).symm) :=
    (Measure.isProbabilityMeasure_map_iff hm_pub.aemeasurable).2 inferInstance
  have _ : IsProbabilityMeasure
      (tup₁.map (pubStepMeasurableEquiv SID OracleAns LeakLabel Sigma).symm) :=
    (Measure.isProbabilityMeasure_map_iff hm_pub.aemeasurable).2 inferInstance
  have hst := probTvDist_prod_le_add ((nextState₀ (s, tr)).map proj) (nextState₁ (proj s, tr))
    (tup₀.map (pubStepMeasurableEquiv SID OracleAns LeakLabel Sigma).symm)
    (tup₁.map (pubStepMeasurableEquiv SID OracleAns LeakLabel Sigma).symm)
  have h1 := probTvDist_prod_le_add (Measure.dirac (sidF tr)) (Measure.dirac (sidF tr))
    ((obs₀ (s, tr)).prod ((orac₀ (s, tr)).prod ((leak₀ (s, tr)).prod (abort₀ (s, tr)))))
    ((obs₁ (proj s, tr)).prod ((orac₁ (proj s, tr)).prod
      ((leak₁ (proj s, tr)).prod (abort₁ (proj s, tr)))))
  rw [probTvDist_self, zero_add] at h1
  have h2 := probTvDist_prod_le_add (obs₀ (s, tr)) (obs₁ (proj s, tr))
    ((orac₀ (s, tr)).prod ((leak₀ (s, tr)).prod (abort₀ (s, tr))))
    ((orac₁ (proj s, tr)).prod ((leak₁ (proj s, tr)).prod (abort₁ (proj s, tr))))
  have h3 := probTvDist_prod_le_add (orac₀ (s, tr)) (orac₁ (proj s, tr))
    ((leak₀ (s, tr)).prod (abort₀ (s, tr))) ((leak₁ (proj s, tr)).prod (abort₁ (proj s, tr)))
  have h4 := probTvDist_prod_le_add (leak₀ (s, tr)) (leak₁ (proj s, tr))
    (abort₀ (s, tr)) (abort₁ (proj s, tr))
  linarith [hst, probTvDist_map_le hm_pub tup₀ tup₁, h1, h2, h3, h4]

/-- **Scheduling interface**: `(sid_t, π_t, g_t)` depends measurably only on `(advice, tr_{<t})`,
so prefix-conditioned step replacement preserves the scheduled observer and bounds trace shift. -/
theorem scheduling_interface (G : InteractiveOQSG.{u, v}) {Advice : Type u}
    [MeasurableSpace Advice] (S : ObserverScheduler G Advice) (t : ℕ) :
    Measurable (fun p : Advice × PubTr G t ↦ S.sidOf t p.1 p.2) ∧
    (∀ a tr, S.scheduledTriple t a tr = (S.sidOf t a tr, S.obsOf t a tr, S.postOf t a tr)) ∧
    (∀ {P : Type*} [MeasurableSpace P] (μ : Measure P) [IsProbabilityMeasure μ]
      (κ₀ κ₁ : Kernel P (PubStep G.SID G.OracleAns G.LeakLabel G.Sigma))
      [IsMarkovKernel κ₀] [IsMarkovKernel κ₁] (δ : ℝ),
      (∀ p, probTvDist (κ₀ p) (κ₁ p) ≤ δ) → probTvDist (μ.bind κ₀) (μ.bind κ₁) ≤ δ) :=
  ⟨S.measurable_sidOf t, fun a tr ↦ S.scheduledTriple_def t a tr,
    fun μ _ κ₀ κ₁ _ _ _ hδ ↦ probTvDist_bind_right_le μ κ₀ κ₁ hδ⟩

/-- Conditional step-replacement bound for distinguishers over `(prefix, nextStep)` pairs. -/
theorem prefix_step_replacement_tv_bound {P R Ω : Type*}
    [MeasurableSpace P] [MeasurableSpace R] [MeasurableSpace Ω] {μ_tape : Measure Ω}
    [IsProbabilityMeasure μ_tape] (ν_pref : Measure P) [IsProbabilityMeasure ν_pref]
    (κ₀ κ₁ : Kernel P R) [IsMarkovKernel κ₀] [IsMarkovKernel κ₁]
    (D : CompDistinguisher (P × R) Ω μ_tape) {δ : ℝ}
    (hδ : ∀ p : P, probTvDist (κ₀ p) (κ₁ p) ≤ δ) :
    |D.evalProb (ν_pref ⊗ₘ κ₀) - D.evalProb (ν_pref ⊗ₘ κ₁)| ≤ δ := by
  refine (D.abs_evalProb_sub_le_probTvDist (ν_pref ⊗ₘ κ₀) (ν_pref ⊗ₘ κ₁)).trans ?_
  rw [Measure.compProd_eq_comp_prod, Measure.compProd_eq_comp_prod]
  refine probTvDist_bind_right_le ν_pref (Kernel.id ×ₖ κ₀) (Kernel.id ×ₖ κ₁) fun p ↦ ?_
  rw [Kernel.prod_apply, Kernel.prod_apply, Kernel.id_apply]
  have h := probTvDist_prod_le_add (Measure.dirac p) (Measure.dirac p) (κ₀ p) (κ₁ p)
  rw [probTvDist_self, zero_add] at h; exact h.trans (hδ p)

/-- Elementary conditional probability measure `(ν E)⁻¹ • (ν.restrict E)` supported on `E`. -/
noncomputable def condFiberMeasure {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (E : Set α) : Measure α := (ν E)⁻¹ • ν.restrict E
/-- Definitional unfolding of `condFiberMeasure`. -/
theorem condFiberMeasure_def {α : Type*} [MeasurableSpace α] (ν : Measure α) (E : Set α) :
    condFiberMeasure ν E = (ν E)⁻¹ • ν.restrict E := by rfl
/-- Evaluation of `condFiberMeasure` on a set `A`. -/
@[simp, grind =] theorem condFiberMeasure_apply {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (E A : Set α) : condFiberMeasure ν E A = (ν E)⁻¹ * ν.restrict E A := by
  rw [condFiberMeasure_def, smul_apply, smul_eq_mul]
/-- `condFiberMeasure` is a probability measure on nonempty finite-measure sets `E`. -/
theorem isProbabilityMeasure_condFiberMeasure {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (E : Set α) (hpos : 0 < ν E) (htop : ν E ≠ ⊤) :
    IsProbabilityMeasure (condFiberMeasure ν E) where
  measure_univ := by
    rw [condFiberMeasure_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact ENNReal.inv_mul_cancel hpos.ne' htop
/-- `condFiberMeasure ν E` assigns zero mass to `Eᶜ`. -/
theorem condFiberMeasure_compl {α : Type*} [MeasurableSpace α]
    (ν : Measure α) {E : Set α} (hE : MeasurableSet E) : condFiberMeasure ν E Eᶜ = 0 := by
  rw [condFiberMeasure_apply, Measure.restrict_apply hE.compl, Set.compl_inter_self,
    measure_empty, mul_zero]

/-- **Representative sampling (exact fiber law)**: any probability measure supported on
`q_Pi⁻¹ {Q}` induces the exact same scheduled observer distribution as any representative `x₀`. -/
theorem representative_sampling_exact (G : InteractiveOQSG.{u, v}) {Advice : Type u}
    [MeasurableSpace Advice] (S : ObserverScheduler G Advice) (t : ℕ) (a : Advice)
    (tr : PubTr G t) (Q : ObsQuotient G.X G.Pi) (x₀ : G.X) (hx₀ : quotientMap G.Pi x₀ = Q)
    (μ_rep : Measure G.X) [IsProbabilityMeasure μ_rep]
    (hsupp : μ_rep (quotientMap G.Pi ⁻¹' {Q})ᶜ = 0) :
    μ_rep.bind (S.effectiveObsKernel t a tr) = S.effectiveObsKernel t a tr x₀ := by
  ext B hB; rw [Measure.bind_apply hB (S.effectiveObsKernel t a tr).aemeasurable]
  have heq : (fun x : G.X ↦ S.effectiveObsKernel t a tr x B) =ᵐ[μ_rep]
      fun _ ↦ S.effectiveObsKernel t a tr x₀ B := by
    filter_upwards [ae_iff.2 hsupp] with x hx
    have hπ := (obsEquiv_iff.mp ((quotientMap_eq_iff G.Pi x x₀).mp (hx.trans hx₀.symm))) _
      (S.obsOf_mem t a tr)
    simp only [ObserverScheduler.effectiveObsKernel_apply, hπ]
  rw [lintegral_congr_ae heq, lintegral_const, measure_univ, mul_one]

/-- **Representative sampling (conditional law & approximate defect)**: under a positive-mass
quotient fiber and approximate representative law `μ_rep`, every scheduled observer matches the
conditional law up to `δ_obs`. -/
theorem representative_sampling (G : InteractiveOQSG.{u, v}) {Advice : Type u}
    [MeasurableSpace Advice] (S : ObserverScheduler G Advice) (t : ℕ) (a : Advice)
    (tr : PubTr G t) (Q : ObsQuotient G.X G.Pi)
    (hQ : MeasurableSet ({Q} : Set (ObsQuotient G.X G.Pi)))
    (ν_real : Measure G.X) [IsFiniteMeasure ν_real]
    (hpos : 0 < ν_real (quotientMap G.Pi ⁻¹' {Q})) (μ_rep : Measure G.X) {δ_obs : ℝ}
    (happrox : ∀ x : G.X, quotientMap G.Pi x = Q →
      probTvDist (μ_rep.bind ((S.obsOf t a tr).kernel.map (S.obsEncode t a tr)))
        (((S.obsOf t a tr).kernel.map (S.obsEncode t a tr)) x) ≤ δ_obs) :
    let ν_cond := condFiberMeasure ν_real (quotientMap G.Pi ⁻¹' {Q})
    probTvDist (μ_rep.bind (S.effectiveObsKernel t a tr))
      (ν_cond.bind (S.effectiveObsKernel t a tr)) ≤ δ_obs := by
  intro ν_cond
  have _ := isProbabilityMeasure_condFiberMeasure _ _ hpos (measure_ne_top _ _)
  obtain ⟨x₀, hx₀⟩ : (quotientMap G.Pi ⁻¹' {Q}).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty.mp hemp, measure_empty] at hpos
    exact lt_irrefl 0 hpos
  rw [representative_sampling_exact G S t a tr Q x₀ hx₀ ν_cond
      (condFiberMeasure_compl ν_real ((measurable_quotientMap G.Pi) hQ)),
    ObserverScheduler.effectiveObsKernel_def]
  have _ := (isMarkovObserverClass_iff.mp G.hPi) _ (S.obsOf_mem t a tr)
  have _ := Kernel.IsMarkovKernel.map ((S.obsOf t a tr).kernel) (S.obsEncode t a tr).measurable
  have _ := S.isMarkov_postOf t a tr
  rw [(Measure.comp_assoc).symm, Kernel.comp_apply]
  exact (probTvDist_bind_left_le (S.postOf t a tr) _ _).trans (happrox x₀ hx₀)

private lemma compOQSGAdv_assembleStepKernel_le (G : InteractiveOQSG.{u, v}) {Advice : Type u}
    [MeasurableSpace Advice] (Z : InteractiveEnvironment G Advice)
    (initLaw : Measure G.X) [IsProbabilityMeasure initLaw]
    (k₀ k₁ : ∀ t, Kernel (G.X × PubTr G t) (G.X × PubTr G (t + 1)))
    [∀ t, IsMarkovKernel (k₀ t)] [∀ t, IsMarkovKernel (k₁ t)]
    (δ : ℕ → ℝ) (hk : ∀ t p, probTvDist (k₀ t p) (k₁ t p) ≤ δ t) (lam T : ℕ) :
    let init0 : Measure (G.X × PubTr G 0) := initLaw.map fun x ↦ (x, Fin.elim0)
    compOQSGAdv (Z.distinguisher T) (Z.advice lam)
      ((seqTrajLaw init0 k₀ T).map Prod.snd) ((seqTrajLaw init0 k₁ T).map Prod.snd) ≤
      ∑ t ∈ Finset.range T, δ t := by
  intro init0
  have _ : IsProbabilityMeasure init0 :=
    (Measure.isProbabilityMeasure_map_iff (measurable_id.prodMk measurable_const).aemeasurable).2
      inferInstance
  have _ : IsProbabilityMeasure ((seqTrajLaw init0 k₀ T).map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have _ : IsProbabilityMeasure ((seqTrajLaw init0 k₁ T).map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  refine (compOQSGAdv_le_probTvDist (Z.distinguisher T) (Z.advice lam) _ _).trans
    ((probTvDist_map_le measurable_snd _ _).trans ?_)
  have h := probTvDist_seqTrajLaw_le init0 init0 k₀ k₁ (by rw [probTvDist_self]) hk T
  rwa [zero_add] at h

/-- **Abort synchronization**: conditional abort shift `≤ δ_abort t` gives environment output
shift `≤ ∑ t ∈ Finset.range T, δ_abort t`. -/
theorem abort_synchronization (G : InteractiveOQSG.{u, v}) {Advice : Type u}
    [MeasurableSpace Advice] (Z : InteractiveEnvironment G Advice)
    (initLaw : Measure G.X) [IsProbabilityMeasure initLaw]
    (stepState : ∀ t, Kernel (G.X × PubTr G t) G.X) [∀ t, IsMarkovKernel (stepState t)]
    (sidF : ∀ t, PubTr G t → G.SID) (hsid : ∀ t, Measurable (sidF t))
    (stepObs : ∀ t, Kernel (G.X × PubTr G t) G.Sigma) [∀ t, IsMarkovKernel (stepObs t)]
    (stepOrac : ∀ t, Kernel (G.X × PubTr G t) G.OracleAns) [∀ t, IsMarkovKernel (stepOrac t)]
    (stepLeak : ∀ t, Kernel (G.X × PubTr G t) G.LeakLabel) [∀ t, IsMarkovKernel (stepLeak t)]
    (abortReal abortIdeal : ∀ t, Kernel (G.X × PubTr G t) Bool)
    [∀ t, IsMarkovKernel (abortReal t)] [∀ t, IsMarkovKernel (abortIdeal t)]
    (δ_abort : ℕ → ℝ) (habort : ∀ t p, probTvDist (abortReal t p) (abortIdeal t p) ≤ δ_abort t)
    (lam T : ℕ) :
    let init0 : Measure (G.X × PubTr G 0) := initLaw.map fun x ↦ (x, Fin.elim0)
    let kReal := fun t ↦ assembleStepKernel t (stepState t) (sidF t) (hsid t)
      (stepObs t) (stepOrac t) (stepLeak t) (abortReal t)
    let kIdeal := fun t ↦ assembleStepKernel t (stepState t) (sidF t) (hsid t)
      (stepObs t) (stepOrac t) (stepLeak t) (abortIdeal t)
    compOQSGAdv (Z.distinguisher T) (Z.advice lam)
      ((seqTrajLaw init0 kReal T).map Prod.snd)
      ((seqTrajLaw init0 kIdeal T).map Prod.snd) ≤ ∑ t ∈ Finset.range T, δ_abort t :=
  compOQSGAdv_assembleStepKernel_le G Z initLaw _ _ δ_abort (fun t p ↦ by
    have h := probTvDist_assembleStepKernel_map_le t id measurable_id (stepState t) (stepState t)
      (sidF t) (hsid t) (stepObs t) (stepObs t) (stepOrac t) (stepOrac t)
      (stepLeak t) (stepLeak t) (abortReal t) (abortIdeal t) p.1 p.2
    simp only [Measure.map_id, id_eq, probTvDist_self, add_zero, zero_add, Prod.map_id] at h
    exact h.trans (habort t p)) lam T

/-- **Leakage-label consistency**: conditional leakage-label shift `≤ δ_label t` gives
environment output shift `≤ ∑ t ∈ Finset.range T, δ_label t`. -/
theorem leakage_label_consistency (G : InteractiveOQSG.{u, v}) {Advice : Type u}
    [MeasurableSpace Advice] (Z : InteractiveEnvironment G Advice)
    (initLaw : Measure G.X) [IsProbabilityMeasure initLaw]
    (stepState : ∀ t, Kernel (G.X × PubTr G t) G.X) [∀ t, IsMarkovKernel (stepState t)]
    (sidF : ∀ t, PubTr G t → G.SID) (hsid : ∀ t, Measurable (sidF t))
    (stepObs : ∀ t, Kernel (G.X × PubTr G t) G.Sigma) [∀ t, IsMarkovKernel (stepObs t)]
    (stepOrac : ∀ t, Kernel (G.X × PubTr G t) G.OracleAns) [∀ t, IsMarkovKernel (stepOrac t)]
    (leakReal leakIdeal : ∀ t, Kernel (G.X × PubTr G t) G.LeakLabel)
    [∀ t, IsMarkovKernel (leakReal t)] [∀ t, IsMarkovKernel (leakIdeal t)]
    (stepAbort : ∀ t, Kernel (G.X × PubTr G t) Bool) [∀ t, IsMarkovKernel (stepAbort t)]
    (δ_label : ℕ → ℝ) (hleak : ∀ t p, probTvDist (leakReal t p) (leakIdeal t p) ≤ δ_label t)
    (lam T : ℕ) :
    let init0 : Measure (G.X × PubTr G 0) := initLaw.map fun x ↦ (x, Fin.elim0)
    let kReal := fun t ↦ assembleStepKernel t (stepState t) (sidF t) (hsid t)
      (stepObs t) (stepOrac t) (leakReal t) (stepAbort t)
    let kIdeal := fun t ↦ assembleStepKernel t (stepState t) (sidF t) (hsid t)
      (stepObs t) (stepOrac t) (leakIdeal t) (stepAbort t)
    compOQSGAdv (Z.distinguisher T) (Z.advice lam)
      ((seqTrajLaw init0 kReal T).map Prod.snd)
      ((seqTrajLaw init0 kIdeal T).map Prod.snd) ≤ ∑ t ∈ Finset.range T, δ_label t :=
  compOQSGAdv_assembleStepKernel_le G Z initLaw _ _ δ_label (fun t p ↦ by
    have h := probTvDist_assembleStepKernel_map_le t id measurable_id (stepState t) (stepState t)
      (sidF t) (hsid t) (stepObs t) (stepObs t) (stepOrac t) (stepOrac t)
      (leakReal t) (leakIdeal t) (stepAbort t) (stepAbort t) p.1 p.2
    simp only [Measure.map_id, id_eq, probTvDist_self, add_zero, zero_add, Prod.map_id] at h
    exact h.trans (hleak t p)) lam T

end InterfaceLemmas

end Papers.arxiv_2607_03610
