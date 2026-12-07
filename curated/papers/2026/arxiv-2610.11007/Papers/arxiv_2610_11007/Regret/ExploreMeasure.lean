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

public import Papers.arxiv_2610_11007.Regret.Algorithm
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Ring

/-!
# Exploration Observation Space, Empirical Statistics, and Latent Pushforward

Formalizes the measurable transcript extractors ($\xi_{i,t}$, $\xi_{i,t} F_{i,t}$, $Y_{i,t}$),
empirical batch exploration statistics ($N_i$, $\hat q_i$, $\bar Y_i$), the good exploration
event $\mathcal{G}_0$, the product exploration measure, and the exact pushforward and moment
identities connecting the exploration transcript law to independent cell latent draws from
Appendix C.5 of Zexuan Liu, Yuning Yang, and Tiancheng Zhao, *Curating Always-Loaded Context for
LLM Agents: A Capacitated Assortment Model with Censored Feedback* (`arXiv:2610.11007v1`), under
standard Lean axioms.

## Main declarations

- `obsRelevant`, `obsComplied`, `obsGain`, `empSessionObs`, `empRelevantCount`, `empCompliance`,
  `empGainBar`: measurable transcript extractors and empirical batch statistics for ETC-$m$.
- `goodBatchEvent`, `exploreObsMeasure`, `latentBatchMeasure`: good exploration event
  $\mathcal{G}_0$, product exploration observation law, and single-batch latent draw measure.
- `exploreObsMeasure_map_latent_eq`, `latentBatchMeasure_map_rel_comp`,
  `cellMeasure_gain_mem_Icc`, `integral_gain_cellMeasure`: distributional and moment identities for
  exploration batch statistics.

## Source correspondence

- Empirical exploration statistics and good event $\mathcal{G}_0$: Appendix C.5
  (`\label{app:regret}`, proof of Lemma C.10 `\label{lem:batch}`).

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory unitInterval

namespace Papers.arxiv_2610_11007

/-! ### Transcript Extractors and Empirical Exploration Statistics -/

/-- Extract the relevance indicator $\xi_{i,t}$ from a single loaded-cell magnitude observation. -/
def obsRelevant (o : ObsSymbol × (Unit ⊕ ℝ)) : Bool :=
  match o.1 with
  | .ignored | .followedNoHarm | .followedHarm => true
  | _ => false

/-- Definitional unfolding lemma for `obsRelevant`. -/
theorem obsRelevant_def (o : ObsSymbol × (Unit ⊕ ℝ)) :
    obsRelevant o =
      match o.1 with
      | .ignored | .followedNoHarm | .followedHarm => true
      | _ => false := by
  unfold obsRelevant; rfl

/-- On a loaded cell (`inFile = true`), `obsRelevant` recovers `x.relevant`. -/
theorem obsRelevant_magObserveCell_true (x : LatentDraw) :
    obsRelevant (magObserveCell true x) = x.relevant := by
  rw [obsRelevant_def, magObserveCell_true, observeCell_def]
  cases hxR : x.relevant <;> cases hxC : x.complied <;> cases hxH : x.harmful <;>
    cases hxF : x.harmFlagged <;> simp [*]

/-- Measurability of `obsRelevant`. -/
theorem measurable_obsRelevant : Measurable obsRelevant := by
  have hEq : obsRelevant = (fun s : ObsSymbol ↦
      match s with | .ignored | .followedNoHarm | .followedHarm => true | _ => false) ∘
      Prod.fst := rfl
  rw [hEq]
  exact (measurable_of_countable _).comp measurable_fst

/-- Extract the joint compliance indicator $\xi_{i,t} F_{i,t}$ from a single loaded-cell
magnitude observation. -/
def obsComplied (o : ObsSymbol × (Unit ⊕ ℝ)) : Bool :=
  match o.1 with
  | .followedNoHarm | .followedHarm => true
  | _ => false

/-- Definitional unfolding lemma for `obsComplied`. -/
theorem obsComplied_def (o : ObsSymbol × (Unit ⊕ ℝ)) :
    obsComplied o =
      match o.1 with
      | .followedNoHarm | .followedHarm => true
      | _ => false := by
  unfold obsComplied; rfl

/-- On a loaded cell (`inFile = true`), `obsComplied` recovers `x.relevant && x.complied`. -/
theorem obsComplied_magObserveCell_true (x : LatentDraw) :
    obsComplied (magObserveCell true x) = (x.relevant && x.complied) := by
  rw [obsComplied_def, magObserveCell_true, observeCell_def]
  cases hxR : x.relevant <;> cases hxC : x.complied <;> cases hxH : x.harmful <;>
    cases hxF : x.harmFlagged <;> simp [*]

/-- Measurability of `obsComplied`. -/
theorem measurable_obsComplied : Measurable obsComplied := by
  have hEq : obsComplied = (fun s : ObsSymbol ↦
      match s with | .followedNoHarm | .followedHarm => true | _ => false) ∘ Prod.fst := rfl
  rw [hEq]
  exact (measurable_of_countable _).comp measurable_fst

/-- Extract the realized session gain $Y_{i,t} = \xi_{i,t} F_{i,t} X_{i,t}$ from a single
magnitude observation (`0` when censored). -/
def obsGain (o : ObsSymbol × (Unit ⊕ ℝ)) : ℝ :=
  Sum.elim (fun _ ↦ 0) id o.2

/-- Definitional unfolding lemma for `obsGain`. -/
theorem obsGain_def (o : ObsSymbol × (Unit ⊕ ℝ)) :
    obsGain o = Sum.elim (fun _ ↦ 0) id o.2 := by
  unfold obsGain; rfl

/-- On a loaded cell (`inFile = true`), `obsGain` recovers
`if x.relevant && x.complied then x.gain else 0`. -/
theorem obsGain_magObserveCell_true (x : LatentDraw) :
    obsGain (magObserveCell true x) = if x.relevant && x.complied then x.gain else 0 := by
  rw [obsGain_def, magObserveCell_true]
  by_cases hrc : x.relevant && x.complied <;> simp [hrc]

/-- Measurability of `obsGain`. -/
theorem measurable_obsGain : Measurable obsGain :=
  (Measurable.sumElim measurable_const measurable_id).comp measurable_snd

/-- Extract item `i`'s observation during relative session `k` inside batch `j` from an
exploration-phase observation trajectory of length `J * n`. -/
def empSessionObs (N s n0 L j : ℕ)
    (obsSeq : Fin (etcBatchCount N s * exploreSessionsPerBatch n0 L) →
      ℕ → ObsSymbol × (Unit ⊕ ℝ))
    (k : Fin (exploreSessionsPerBatch n0 L)) (i : ℕ) : ObsSymbol × (Unit ⊕ ℝ) :=
  if h : j * exploreSessionsPerBatch n0 L + k.1 <
      etcBatchCount N s * exploreSessionsPerBatch n0 L then
    obsSeq ⟨j * exploreSessionsPerBatch n0 L + k.1, h⟩ i
  else (.notRelevant, Sum.inl ())

/-- When `j < etcBatchCount N s`, `j * n + k.1 < etcBatchCount N s * n`. -/
theorem batch_mul_add_lt {N s n0 L j : ℕ} (hj : j < etcBatchCount N s)
    (k : Fin (exploreSessionsPerBatch n0 L)) :
    j * exploreSessionsPerBatch n0 L + k.1 < etcBatchCount N s * exploreSessionsPerBatch n0 L := by
  have hk := k.isLt
  nlinarith

/-- Evaluation of `empSessionObs` when `j < etcBatchCount N s`. -/
theorem empSessionObs_of_lt {N s n0 L j : ℕ} (hj : j < etcBatchCount N s)
    (obsSeq : Fin (etcBatchCount N s * exploreSessionsPerBatch n0 L) →
      ℕ → ObsSymbol × (Unit ⊕ ℝ))
    (k : Fin (exploreSessionsPerBatch n0 L)) (i : ℕ) :
    empSessionObs N s n0 L j obsSeq k i =
      obsSeq ⟨j * exploreSessionsPerBatch n0 L + k.1, batch_mul_add_lt hj k⟩ i := by
  unfold empSessionObs
  simp [batch_mul_add_lt hj k]

/-- Measurability of `empSessionObs`. -/
theorem measurable_empSessionObs (N s n0 L j : ℕ)
    (k : Fin (exploreSessionsPerBatch n0 L)) (i : ℕ) :
    Measurable fun obsSeq :
        Fin (etcBatchCount N s * exploreSessionsPerBatch n0 L) →
          ℕ → ObsSymbol × (Unit ⊕ ℝ) ↦
      empSessionObs N s n0 L j obsSeq k i := by
  unfold empSessionObs
  split_ifs with h
  · exact (measurable_pi_apply i).comp
      (measurable_pi_apply (⟨j * exploreSessionsPerBatch n0 L + k.1, h⟩ :
        Fin (etcBatchCount N s * exploreSessionsPerBatch n0 L)))
  · exact measurable_const

/-- Empirical relevant-session count $N_i = \sum_{t \in I_j} \xi_{i,t}$ in item `i`'s batch. -/
def empRelevantCount (N s n0 L : ℕ)
    (obsSeq : Fin (etcBatchCount N s * exploreSessionsPerBatch n0 L) →
      ℕ → ObsSymbol × (Unit ⊕ ℝ))
    (i : ℕ) : ℕ :=
  ∑ k : Fin (exploreSessionsPerBatch n0 L),
    if obsRelevant (empSessionObs N s n0 L (batchOf s i) obsSeq k i) then 1 else 0

/-- Definitional unfolding lemma for `empRelevantCount`. -/
theorem empRelevantCount_def (N s n0 L : ℕ)
    (obsSeq : Fin (etcBatchCount N s * exploreSessionsPerBatch n0 L) →
      ℕ → ObsSymbol × (Unit ⊕ ℝ))
    (i : ℕ) :
    empRelevantCount N s n0 L obsSeq i =
      ∑ k : Fin (exploreSessionsPerBatch n0 L),
        if obsRelevant (empSessionObs N s n0 L (batchOf s i) obsSeq k i) then 1 else 0 := by
  unfold empRelevantCount; rfl

/-- Measurability of `empRelevantCount`. -/
theorem measurable_empRelevantCount (N s n0 L i : ℕ) :
    Measurable fun obsSeq :
        Fin (etcBatchCount N s * exploreSessionsPerBatch n0 L) →
          ℕ → ObsSymbol × (Unit ⊕ ℝ) ↦
      empRelevantCount N s n0 L obsSeq i := by
  simp_rw [empRelevantCount_def]
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    (measurable_of_countable fun b : Bool ↦ if b then (1 : ℕ) else 0).comp
      (measurable_obsRelevant.comp
        (measurable_empSessionObs N s n0 L (batchOf s i) k i))

/-- Empirical compliance $\hat q_i$ over relevant sessions in item `i`'s batch (`0` if $N_i = 0$).
-/
noncomputable def empCompliance (N s n0 L : ℕ)
    (obsSeq : Fin (etcBatchCount N s * exploreSessionsPerBatch n0 L) →
      ℕ → ObsSymbol × (Unit ⊕ ℝ))
    (i : ℕ) : ℝ :=
  if empRelevantCount N s n0 L obsSeq i = 0 then 0
  else
    (∑ k : Fin (exploreSessionsPerBatch n0 L),
      if obsRelevant (empSessionObs N s n0 L (batchOf s i) obsSeq k i) &&
          obsComplied (empSessionObs N s n0 L (batchOf s i) obsSeq k i) then (1 : ℝ) else 0) /
      (empRelevantCount N s n0 L obsSeq i : ℝ)

/-- Definitional unfolding lemma for `empCompliance`. -/
theorem empCompliance_def (N s n0 L : ℕ)
    (obsSeq : Fin (etcBatchCount N s * exploreSessionsPerBatch n0 L) →
      ℕ → ObsSymbol × (Unit ⊕ ℝ))
    (i : ℕ) :
    empCompliance N s n0 L obsSeq i =
      if empRelevantCount N s n0 L obsSeq i = 0 then 0
      else
        (∑ k : Fin (exploreSessionsPerBatch n0 L),
          if obsRelevant (empSessionObs N s n0 L (batchOf s i) obsSeq k i) &&
              obsComplied (empSessionObs N s n0 L (batchOf s i) obsSeq k i) then (1 : ℝ) else 0) /
          (empRelevantCount N s n0 L obsSeq i : ℝ) := by
  unfold empCompliance; rfl

/-- Measurability of `empCompliance`. -/
theorem measurable_empCompliance (N s n0 L i : ℕ) :
    Measurable fun obsSeq :
        Fin (etcBatchCount N s * exploreSessionsPerBatch n0 L) →
          ℕ → ObsSymbol × (Unit ⊕ ℝ) ↦
      empCompliance N s n0 L obsSeq i := by
  simp_rw [empCompliance_def]
  have hmCount := measurable_empRelevantCount N s n0 L i
  have hmCountR : Measurable fun obsSeq :
      Fin (etcBatchCount N s * exploreSessionsPerBatch n0 L) →
        ℕ → ObsSymbol × (Unit ⊕ ℝ) ↦
      (empRelevantCount N s n0 L obsSeq i : ℝ) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hmCount
  have hmCond : MeasurableSet
      {obsSeq : Fin (etcBatchCount N s * exploreSessionsPerBatch n0 L) →
          ℕ → ObsSymbol × (Unit ⊕ ℝ) |
        empRelevantCount N s n0 L obsSeq i = 0} :=
    (measurableSet_singleton 0).preimage hmCount
  have hmNum : Measurable fun obsSeq :
      Fin (etcBatchCount N s * exploreSessionsPerBatch n0 L) →
        ℕ → ObsSymbol × (Unit ⊕ ℝ) ↦
      ∑ k : Fin (exploreSessionsPerBatch n0 L),
        if obsRelevant (empSessionObs N s n0 L (batchOf s i) obsSeq k i) &&
            obsComplied (empSessionObs N s n0 L (batchOf s i) obsSeq k i) then
          (1 : ℝ) else 0 := by
    refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
    have hmInd : Measurable fun b : Bool × Bool ↦ if b.1 && b.2 then (1 : ℝ) else 0 :=
      measurable_of_countable _
    exact hmInd.comp
      ((measurable_obsRelevant.prodMk measurable_obsComplied).comp
        (measurable_empSessionObs N s n0 L (batchOf s i) k i))
  exact Measurable.ite hmCond measurable_const (hmNum.div hmCountR)

/-- Empirical mean gain $\bar Y_i = \frac{1}{n} \sum_{t \in I_j} \xi_{i,t} F_{i,t} X_{i,t}$ in
item `i`'s batch. -/
noncomputable def empGainBar (N s n0 L : ℕ)
    (obsSeq : Fin (etcBatchCount N s * exploreSessionsPerBatch n0 L) →
      ℕ → ObsSymbol × (Unit ⊕ ℝ))
    (i : ℕ) : ℝ :=
  (∑ k : Fin (exploreSessionsPerBatch n0 L),
    obsGain (empSessionObs N s n0 L (batchOf s i) obsSeq k i)) /
    (exploreSessionsPerBatch n0 L : ℝ)

/-- Definitional unfolding lemma for `empGainBar`. -/
theorem empGainBar_def (N s n0 L : ℕ)
    (obsSeq : Fin (etcBatchCount N s * exploreSessionsPerBatch n0 L) →
      ℕ → ObsSymbol × (Unit ⊕ ℝ))
    (i : ℕ) :
    empGainBar N s n0 L obsSeq i =
      (∑ k : Fin (exploreSessionsPerBatch n0 L),
        obsGain (empSessionObs N s n0 L (batchOf s i) obsSeq k i)) /
        (exploreSessionsPerBatch n0 L : ℝ) := by
  unfold empGainBar; rfl

/-- Measurability of `empGainBar`. -/
theorem measurable_empGainBar (N s n0 L i : ℕ) :
    Measurable fun obsSeq :
        Fin (etcBatchCount N s * exploreSessionsPerBatch n0 L) →
          ℕ → ObsSymbol × (Unit ⊕ ℝ) ↦
      empGainBar N s n0 L obsSeq i := by
  simp_rw [empGainBar_def]
  exact (Finset.measurable_sum Finset.univ fun k _ ↦
    measurable_obsGain.comp (measurable_empSessionObs N s n0 L (batchOf s i) k i)).div_const _

/-! ### Good Exploration Event and Exploration Probability Law -/

/-- Good exploration event $\mathcal{G}_0$ of Lemma C.10 (`lem:batch`): every $i \in [N]$ satisfies
(G1) $N_i \ge n p_i / 2$, (G2) $|\hat q_i - q_i(\mathcal{J}_{j(i)})| \le \epsilon_0$, and
(G3) $|\bar Y_i - w_i q_i(\mathcal{J}_{j(i)})| \le 2 \epsilon_0$. -/
def goodBatchEvent (ϖ : FeedbackChannel) (N s T : ℕ) (pMin : ℝ) (n0 L : ℕ) :
    Set (Fin (etcBatchCount N s * exploreSessionsPerBatch n0 L) →
      ℕ → ObsSymbol × (Unit ⊕ ℝ)) :=
  {obsSeq | ∀ i ∈ pool N,
    (exploreSessionsPerBatch n0 L : ℝ) * ϖ.relevanceProb i / 2 ≤
      (empRelevantCount N s n0 L obsSeq i : ℝ) ∧
    |empCompliance N s n0 L obsSeq i - ϖ.compliance (etcBatch N s (batchOf s i)) i| ≤
      epsZero N T n0 pMin ∧
    |empGainBar N s n0 L obsSeq i -
      ϖ.itemValue i * ϖ.compliance (etcBatch N s (batchOf s i)) i| ≤
      2 * epsZero N T n0 pMin}

/-- Definitional unfolding lemma for `goodBatchEvent`. -/
theorem goodBatchEvent_def (ϖ : FeedbackChannel) (N s T : ℕ) (pMin : ℝ) (n0 L : ℕ) :
    goodBatchEvent ϖ N s T pMin n0 L =
      {obsSeq | ∀ i ∈ pool N,
        (exploreSessionsPerBatch n0 L : ℝ) * ϖ.relevanceProb i / 2 ≤
          (empRelevantCount N s n0 L obsSeq i : ℝ) ∧
        |empCompliance N s n0 L obsSeq i - ϖ.compliance (etcBatch N s (batchOf s i)) i| ≤
          epsZero N T n0 pMin ∧
        |empGainBar N s n0 L obsSeq i -
          ϖ.itemValue i * ϖ.compliance (etcBatch N s (batchOf s i)) i| ≤
          2 * epsZero N T n0 pMin} := by
  unfold goodBatchEvent; rfl

/-- Measurability of `goodBatchEvent`. -/
theorem measurableSet_goodBatchEvent (ϖ : FeedbackChannel) (N s T : ℕ) (pMin : ℝ) (n0 L : ℕ) :
    MeasurableSet (goodBatchEvent ϖ N s T pMin n0 L) := by
  have hEq : goodBatchEvent ϖ N s T pMin n0 L =
      ⋂ i ∈ pool N,
        ({obsSeq | (exploreSessionsPerBatch n0 L : ℝ) * ϖ.relevanceProb i / 2 ≤
            (empRelevantCount N s n0 L obsSeq i : ℝ)} ∩
         {obsSeq | |empCompliance N s n0 L obsSeq i -
            ϖ.compliance (etcBatch N s (batchOf s i)) i| ≤ epsZero N T n0 pMin} ∩
         {obsSeq | |empGainBar N s n0 L obsSeq i -
            ϖ.itemValue i * ϖ.compliance (etcBatch N s (batchOf s i)) i| ≤
            2 * epsZero N T n0 pMin}) := by
    ext obsSeq
    simp only [goodBatchEvent_def, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro h i hi; exact ⟨⟨(h i hi).1, (h i hi).2.1⟩, (h i hi).2.2⟩
    · intro h i hi; exact ⟨(h i hi).1.1, (h i hi).1.2, (h i hi).2⟩
  rw [hEq]
  refine Finset.measurableSet_biInter (pool N) fun i _ ↦ ?_
  have hmCountR : Measurable fun obsSeq :
      Fin (etcBatchCount N s * exploreSessionsPerBatch n0 L) →
        ℕ → ObsSymbol × (Unit ⊕ ℝ) ↦
      (empRelevantCount N s n0 L obsSeq i : ℝ) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_empRelevantCount N s n0 L i)
  refine ((measurableSet_le measurable_const hmCountR).inter
    (measurableSet_le
      (continuous_abs.measurable.comp ((measurable_empCompliance N s n0 L i).sub_const _))
      measurable_const)).inter
    (measurableSet_le
      (continuous_abs.measurable.comp ((measurable_empGainBar N s n0 L i).sub_const _))
      measurable_const)

/-- Product observation law over the `J * n` exploration sessions under `exploreDesign`. -/
noncomputable def exploreObsMeasure (ϖ : FeedbackChannel) (laws : GainLaws ϖ) (N s n0 L : ℕ) :
    Measure (Fin (etcBatchCount N s * exploreSessionsPerBatch n0 L) →
      ℕ → ObsSymbol × (Unit ⊕ ℝ)) :=
  Measure.pi fun t ↦ magSessionMeasure ϖ laws (exploreDesign N s n0 L t.1)

/-- Definitional unfolding lemma for `exploreObsMeasure`. -/
theorem exploreObsMeasure_def (ϖ : FeedbackChannel) (laws : GainLaws ϖ) (N s n0 L : ℕ) :
    exploreObsMeasure ϖ laws N s n0 L =
      Measure.pi fun t : Fin (etcBatchCount N s * exploreSessionsPerBatch n0 L) ↦
        magSessionMeasure ϖ laws (exploreDesign N s n0 L t.1) := by
  unfold exploreObsMeasure; rfl

/-- `exploreObsMeasure` is a probability measure. -/
instance instIsProbabilityMeasureExploreObsMeasure (ϖ : FeedbackChannel) (laws : GainLaws ϖ)
    (N s n0 L : ℕ) : IsProbabilityMeasure (exploreObsMeasure ϖ laws N s n0 L) := by
  rw [exploreObsMeasure_def]; infer_instance

/-! ### Batch Observation Pushforward and Latent Representation -/

/-- Product latent-draw law over `n` i.i.d. sessions for instruction `i` under loaded file `S`.
-/
noncomputable def latentBatchMeasure (ϖ : FeedbackChannel) (laws : GainLaws ϖ)
    (S : Finset ℕ) (i n : ℕ) : Measure (Fin n → LatentDraw) :=
  Measure.pi fun _ : Fin n ↦ cellMeasure ϖ laws S i

/-- Definitional unfolding lemma for `latentBatchMeasure`. -/
theorem latentBatchMeasure_def (ϖ : FeedbackChannel) (laws : GainLaws ϖ)
    (S : Finset ℕ) (i n : ℕ) :
    latentBatchMeasure ϖ laws S i n = Measure.pi fun _ : Fin n ↦ cellMeasure ϖ laws S i := by
  unfold latentBatchMeasure; rfl

/-- `latentBatchMeasure` is a probability measure. -/
instance instIsProbabilityMeasureLatentBatchMeasure (ϖ : FeedbackChannel)
    (laws : GainLaws ϖ) (S : Finset ℕ) (i n : ℕ) :
    IsProbabilityMeasure (latentBatchMeasure ϖ laws S i n) := by
  rw [latentBatchMeasure_def]; infer_instance

private lemma exploreObsMeasure_map_empSessionObs (ϖ : FeedbackChannel) (laws : GainLaws ϖ)
    {N s n0 L i : ℕ} (hs : 1 ≤ s) (hi : i ∈ pool N) :
    let j := batchOf s i
    let n := exploreSessionsPerBatch n0 L
    (exploreObsMeasure ϖ laws N s n0 L).map
        (fun obsSeq (k : Fin n) ↦ empSessionObs N s n0 L j obsSeq k i) =
      Measure.pi fun _ : Fin n ↦
        (cellMeasure ϖ laws (etcBatch N s j) i).map (magObserveCell true) := by
  intro j n
  let S := etcBatch N s j
  have hj : j < etcBatchCount N s := batchOf_lt_etcBatchCount hs hi
  have hiS : i ∈ S := mem_etcBatch_batchOf hs hi
  have hmExtract : Measurable fun obsSeq :
      Fin (etcBatchCount N s * n) → ℕ → ObsSymbol × (Unit ⊕ ℝ) ↦
        fun k : Fin n ↦ empSessionObs N s n0 L j obsSeq k i :=
    measurable_pi_iff.mpr fun k ↦ measurable_empSessionObs N s n0 L j k i
  symm
  refine Measure.pi_eq fun E hE ↦ ?_
  let idx : Fin n → Fin (etcBatchCount N s * n) := fun k ↦ ⟨j * n + k.1, batch_mul_add_lt hj k⟩
  have hIdxInj : Function.Injective idx := fun k₁ k₂ h ↦ by
    have hVal : j * n + k₁.1 = j * n + k₂.1 := congrArg Fin.val h
    exact Fin.ext (Nat.add_left_cancel hVal)
  let rect : Fin (etcBatchCount N s * n) → Set (ℕ → ObsSymbol × (Unit ⊕ ℝ)) := fun t ↦
    if h : j * n ≤ t.1 ∧ t.1 < (j + 1) * n then
      (fun o : ℕ → ObsSymbol × (Unit ⊕ ℝ) ↦ o i) ⁻¹'
        (E ⟨t.1 - j * n, Nat.sub_lt_left_of_lt_add h.1 (Nat.succ_mul j n ▸ h.2)⟩)
    else Set.univ
  have hPre :
      (fun obsSeq (k : Fin n) ↦ empSessionObs N s n0 L j obsSeq k i) ⁻¹' Set.univ.pi E =
        Set.univ.pi rect := by
    ext obsSeq
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, rect]
    constructor
    · intro hAll t
      split_ifs with h
      · have hLt : t.1 - j * n < n := by rw [Nat.succ_mul] at h; omega
        have hEq : empSessionObs N s n0 L j obsSeq ⟨t.1 - j * n, hLt⟩ i = obsSeq t i := by
          rw [empSessionObs_of_lt hj]
          congr 1
          ext
          exact Nat.add_sub_cancel' h.1
        rw [Set.mem_preimage, ← hEq]
        exact hAll _
      · trivial
    · intro hAll k
      have hWin : j * n ≤ (idx k).1 ∧ (idx k).1 < (j + 1) * n := by
        dsimp [idx]
        have hk := k.isLt
        exact ⟨Nat.le_add_right _ _, by nlinarith⟩
      have hMem := hAll (idx k)
      rw [dite_eq_left_of_eq_true (eq_true hWin)] at hMem
      have hLtIdx : (idx k).1 - j * n < n := by
        have : (idx k).1 - j * n = k.1 := by dsimp [idx]; exact Nat.add_sub_cancel_left (j * n) k.1
        rw [this]; exact k.isLt
      have hkEq : (⟨(idx k).1 - j * n, hLtIdx⟩ : Fin n) = k := by
        ext; dsimp [idx]; exact Nat.add_sub_cancel_left (j * n) k.1
      rw [hkEq] at hMem
      rw [empSessionObs_of_lt hj]
      exact hMem
  rw [Measure.map_apply hmExtract (MeasurableSet.univ_pi hE), hPre, exploreObsMeasure_def,
    Measure.pi_pi]
  let W : Finset (Fin (etcBatchCount N s * n)) := Finset.univ.image idx
  have hOutside : ∀ t ∈ (Finset.univ : Finset (Fin (etcBatchCount N s * n))), t ∉ W →
      magSessionMeasure ϖ laws (exploreDesign N s n0 L t.1) (rect t) = 1 := by
    intro t _ htW
    have hNotWin : ¬ (j * n ≤ t.1 ∧ t.1 < (j + 1) * n) := by
      intro hWin
      apply htW
      have hLt : t.1 - j * n < n := by rw [Nat.succ_mul] at hWin; omega
      refine Finset.mem_image.mpr ⟨⟨t.1 - j * n, hLt⟩, Finset.mem_univ _, ?_⟩
      ext; dsimp [idx]; exact Nat.add_sub_cancel' hWin.1
    simp [rect, hNotWin, measure_univ]
  have hProdSub :
      ∏ t : Fin (etcBatchCount N s * n),
          magSessionMeasure ϖ laws (exploreDesign N s n0 L t.1) (rect t) =
        ∏ t ∈ W, magSessionMeasure ϖ laws (exploreDesign N s n0 L t.1) (rect t) := by
    symm
    exact Finset.prod_subset (Finset.subset_univ W) fun t ht hnt ↦ hOutside t ht hnt
  rw [hProdSub, Finset.prod_image (fun _ _ _ _ h ↦ hIdxInj h)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hWin : j * n ≤ (idx k).1 ∧ (idx k).1 < (j + 1) * n := by
    dsimp [idx]; have hk := k.isLt; exact ⟨Nat.le_add_right _ _, by nlinarith⟩
  have hMemWin : (idx k).1 ∈ batchWindow n0 L j := mem_batchWindow_iff.mpr hWin
  have hDes : exploreDesign N s n0 L (idx k).1 = S :=
    exploreDesign_of_mem_batchWindow hj hMemWin
  have hLtIdx : (idx k).1 - j * n < n := by
    have : (idx k).1 - j * n = k.1 := by dsimp [idx]; exact Nat.add_sub_cancel_left (j * n) k.1
    rw [this]; exact k.isLt
  have hkEq : (⟨(idx k).1 - j * n, hLtIdx⟩ : Fin n) = k := by
    ext; dsimp [idx]; exact Nat.add_sub_cancel_left (j * n) k.1
  dsimp only [rect]
  rw [dite_eq_left_of_eq_true (eq_true hWin), hkEq, hDes,
    ← Measure.map_apply (measurable_pi_apply i) (hE k),
    magSessionMeasure_def, Measure.infinitePi_map_eval, decide_eq_true hiS]

private lemma latentBatchMeasure_map_magObserveCell (ϖ : FeedbackChannel) (laws : GainLaws ϖ)
    (S : Finset ℕ) (i n : ℕ) :
    (latentBatchMeasure ϖ laws S i n).map
        (fun (x : Fin n → LatentDraw) (k : Fin n) ↦ magObserveCell true (x k)) =
      Measure.pi fun _ : Fin n ↦
        (cellMeasure ϖ laws S i).map (magObserveCell true) := by
  have hmMap : Measurable fun (x : Fin n → LatentDraw) (k : Fin n) ↦
      magObserveCell true (x k) :=
    measurable_pi_iff.mpr fun k ↦ (measurable_magObserveCell true).comp (measurable_pi_apply k)
  symm
  refine Measure.pi_eq fun E hE ↦ ?_
  have hPre :
      (fun (x : Fin n → LatentDraw) (k : Fin n) ↦ magObserveCell true (x k)) ⁻¹' Set.univ.pi E =
        Set.univ.pi fun k : Fin n ↦ magObserveCell true ⁻¹' E k := by
    ext x; simp
  rw [Measure.map_apply hmMap (MeasurableSet.univ_pi hE), hPre, latentBatchMeasure_def,
    Measure.pi_pi]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  exact (Measure.map_apply (measurable_magObserveCell true) (hE k)).symm

/-- Pushforward equality equating the batch-`j(i)` observation slice under `exploreObsMeasure`
to `n` i.i.d. loaded-cell latent draws under `latentBatchMeasure`. -/
theorem exploreObsMeasure_map_latent_eq (ϖ : FeedbackChannel) (laws : GainLaws ϖ)
    {N s n0 L i : ℕ} (hs : 1 ≤ s) (hi : i ∈ pool N) :
    let j := batchOf s i
    let n := exploreSessionsPerBatch n0 L
    (exploreObsMeasure ϖ laws N s n0 L).map
        (fun obsSeq (k : Fin n) ↦ empSessionObs N s n0 L j obsSeq k i) =
      (latentBatchMeasure ϖ laws (etcBatch N s j) i n).map
        (fun (x : Fin n → LatentDraw) (k : Fin n) ↦ magObserveCell true (x k)) :=
  (exploreObsMeasure_map_empSessionObs ϖ laws hs hi).trans
    (latentBatchMeasure_map_magObserveCell ϖ laws (etcBatch N s (batchOf s i)) i _).symm

/-- Joint law of `(relevant, complied)` pairs under `latentBatchMeasure` factorizes as a product of
i.i.d. Bernoulli vectors. -/
theorem latentBatchMeasure_map_rel_comp (ϖ : FeedbackChannel) (laws : GainLaws ϖ)
    (S : Finset ℕ) (i n : ℕ) :
    let pI : unitInterval := ⟨ϖ.relevanceProb i, ϖ.relevanceProb_nonneg i, ϖ.relevanceProb_le_one i⟩
    let qI : unitInterval := ⟨ϖ.compliance S i, ϖ.compliance_nonneg S i, ϖ.compliance_le_one S i⟩
    (latentBatchMeasure ϖ laws S i n).map
        (fun x : Fin n → LatentDraw ↦ (fun k ↦ (x k).relevant, fun k ↦ (x k).complied)) =
      (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false pI).prod
        (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false qI) := by
  intro pI qI
  have hmPair : Measurable fun x : Fin n → LatentDraw ↦
      (fun k ↦ (x k).relevant, fun k ↦ (x k).complied) :=
    (measurable_pi_iff.mpr fun k ↦ measurable_fst.comp (measurable_pi_apply k)).prodMk
      (measurable_pi_iff.mpr fun k ↦ (measurable_fst.comp measurable_snd).comp
        (measurable_pi_apply k))
  rw [Measure.ext_iff_singleton]
  rintro ⟨r, c⟩
  have hPre :
      (fun x : Fin n → LatentDraw ↦ (fun k ↦ (x k).relevant, fun k ↦ (x k).complied)) ⁻¹' {(r, c)} =
        Set.univ.pi fun k : Fin n ↦ ({r k} : Set Bool) ×ˢ (({c k} : Set Bool) ×ˢ Set.univ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff, Set.mem_pi, Set.mem_univ,
      forall_true_left, Set.mem_prod, and_true]
    change ((fun k ↦ (x k).1) = r ∧ (fun k ↦ (x k).2.1) = c) ↔
      ∀ k : Fin n, (x k).1 = r k ∧ (x k).2.1 = c k
    exact ⟨fun ⟨hr, hc⟩ k ↦ ⟨congrFun hr k, congrFun hc k⟩,
      fun h ↦ ⟨funext fun k ↦ (h k).1, funext fun k ↦ (h k).2⟩⟩
  have hSingletonProd :
      ((Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false pI).prod
        (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false qI)) {(r, c)} =
        (∏ k : Fin n, bernoulliMeasure true false pI {r k}) *
          (∏ k : Fin n, bernoulliMeasure true false qI {c k}) := by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, Measure.pi_singleton,
      Measure.pi_singleton]
  rw [Measure.map_apply hmPair (measurableSet_singleton (r, c)), hPre, latentBatchMeasure_def,
    Measure.pi_pi, hSingletonProd, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have := laws.posLaw_prob i
  have := laws.negLaw_prob i
  rw [cellMeasure_def, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one]

/-- Under `MagnitudeCondition`, the realized session gain `if x.relevant && x.complied then x.gain
else 0` lies a.e. in `[-1, 1]` under `cellMeasure`. -/
theorem cellMeasure_gain_mem_Icc (ϖ : FeedbackChannel) (laws : GainLaws ϖ)
    (hMag : MagnitudeCondition ϖ laws) (S : Finset ℕ) (i : ℕ) :
    ∀ᵐ x ∂cellMeasure ϖ laws S i,
      (if x.relevant && x.complied then x.gain else 0) ∈ Set.Icc (-1 : ℝ) 1 := by
  have := laws.posLaw_prob i
  have := laws.negLaw_prob i
  let pI : unitInterval := ⟨ϖ.relevanceProb i, ϖ.relevanceProb_nonneg i, ϖ.relevanceProb_le_one i⟩
  let qI : unitInterval := ⟨ϖ.compliance S i, ϖ.compliance_nonneg S i, ϖ.compliance_le_one S i⟩
  let hI : unitInterval := ⟨ϖ.harmProb i, ϖ.harmProb_nonneg i, ϖ.harmProb_le_one i⟩
  let etaI : unitInterval := ⟨ϖ.harmFlagRate, ϖ.harmFlagRate_pos.le, ϖ.harmFlagRate_le_one⟩
  let dI : unitInterval := ⟨ϖ.gapRate i, (ϖ.gapRate_pos i).le, ϖ.gapRate_le_one i⟩
  let μCond := condGainMeasure hI (laws.posLaw i) (laws.negLaw i)
  let μFlag := (bernoulliMeasure true false etaI).prod (bernoulliMeasure true false dI)
  have hCg : ∀ᵐ p : Bool × ℝ ∂μCond, p.2 ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [ae_iff]
    dsimp only [μCond]
    rw [condGainMeasure_def]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h0 : ((Measure.dirac false).prod (laws.posLaw i))
        {p : Bool × ℝ | ¬ p.2 ∈ Set.Icc (-1 : ℝ) 1} = 0 := by
      have hSub : {p : Bool × ℝ | ¬ p.2 ∈ Set.Icc (-1 : ℝ) 1} =
          Set.univ ×ˢ {x : ℝ | ¬ x ∈ Set.Icc (-1 : ℝ) 1} := by ext p; simp
      rw [hSub, Measure.prod_prod, ae_iff.mp (hMag.posLaw_mem_Icc i), mul_zero]
    have h1 : ((Measure.dirac true).prod (laws.negLaw i))
        {p : Bool × ℝ | ¬ p.2 ∈ Set.Icc (-1 : ℝ) 1} = 0 := by
      have hSub : {p : Bool × ℝ | ¬ p.2 ∈ Set.Icc (-1 : ℝ) 1} =
          Set.univ ×ˢ {x : ℝ | ¬ x ∈ Set.Icc (-1 : ℝ) 1} := by ext p; simp
      rw [hSub, Measure.prod_prod, ae_iff.mp (hMag.negLaw_mem_Icc i), mul_zero]
    rw [h0, h1, mul_zero, mul_zero, add_zero]
  have hmGain : Measurable (fun x : LatentDraw ↦ x.gain) :=
    measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hAeGain : ∀ᵐ x ∂cellMeasure ϖ laws S i, x.gain ∈ Set.Icc (-1 : ℝ) 1 := by
    have hmMap : Measurable (fun x : LatentDraw ↦ (x.harmful, x.gain)) :=
      (measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk hmGain
    have hMap : (cellMeasure ϖ laws S i).map (fun x : LatentDraw ↦ (x.harmful, x.gain)) =
        μCond := by
      rw [cellMeasure_def]
      change ((bernoulliMeasure true false pI).prod
          ((bernoulliMeasure true false qI).prod (μCond.prod μFlag))).map
          (Prod.fst ∘ Prod.snd ∘ Prod.snd) = μCond
      rw [← Measure.map_map measurable_fst (measurable_snd.comp measurable_snd),
        ← Measure.map_map measurable_snd measurable_snd]
      change ((((bernoulliMeasure true false pI).prod
          ((bernoulliMeasure true false qI).prod (μCond.prod μFlag))).snd).snd).fst = μCond
      rw [Measure.snd_prod, Measure.snd_prod, Measure.fst_prod]
    refine (ae_map_iff hmMap.aemeasurable
      (isClosed_Icc.measurableSet.preimage measurable_snd)).mp ?_
    rw [hMap]
    exact hCg
  filter_upwards [hAeGain] with x hx
  by_cases hrc : x.relevant && x.complied
  · simp [hrc, hx]
  · simp only [hrc, Bool.false_eq_true, ↓reduceIte, Set.mem_Icc]
    norm_num

private lemma integral_gain_condGainMeasure (ϖ : FeedbackChannel) (laws : GainLaws ϖ) (i : ℕ) :
    ∫ p : Bool × ℝ, p.2
      ∂(condGainMeasure ⟨ϖ.harmProb i, ϖ.harmProb_nonneg i, ϖ.harmProb_le_one i⟩
          (laws.posLaw i) (laws.negLaw i)) =
      ϖ.expectedGain i := by
  have := laws.posLaw_prob i
  have := laws.negLaw_prob i
  let hI : unitInterval := ⟨ϖ.harmProb i, ϖ.harmProb_nonneg i, ϖ.harmProb_le_one i⟩
  let μ₀ := (unitInterval.toNNReal (σ hI) : ℝ≥0∞) • (Measure.dirac false).prod (laws.posLaw i)
  let μ₁ := (unitInterval.toNNReal hI : ℝ≥0∞) • (Measure.dirac true).prod (laws.negLaw i)
  have hInt0 : Integrable (fun p : Bool × ℝ ↦ p.2) ((Measure.dirac false).prod (laws.posLaw i)) :=
    (laws.posLaw_integrable i).comp_snd (Measure.dirac false)
  have hInt1 : Integrable (fun p : Bool × ℝ ↦ p.2) ((Measure.dirac true).prod (laws.negLaw i)) :=
    (laws.negLaw_integrable i).comp_snd (Measure.dirac true)
  have hSmul0 : Integrable (fun p : Bool × ℝ ↦ p.2) μ₀ :=
    hInt0.smul_measure ENNReal.coe_lt_top.ne
  have hSmul1 : Integrable (fun p : Bool × ℝ ↦ p.2) μ₁ :=
    hInt1.smul_measure ENNReal.coe_lt_top.ne
  have hI0 : ∫ p : Bool × ℝ, p.2 ∂((Measure.dirac false).prod (laws.posLaw i)) = ϖ.gainPos i := by
    have := MeasureTheory.integral_prod (fun p : Bool × ℝ ↦ p.2) hInt0
    rw [this, integral_dirac (fun b ↦ ∫ y, y ∂laws.posLaw i) false]
    exact laws.posLaw_integral i
  have hI1 : ∫ p : Bool × ℝ, p.2 ∂((Measure.dirac true).prod (laws.negLaw i)) = -ϖ.lossNeg i := by
    have := MeasureTheory.integral_prod (fun p : Bool × ℝ ↦ p.2) hInt1
    rw [this, integral_dirac (fun b ↦ ∫ y, y ∂laws.negLaw i) true]
    exact laws.negLaw_integral i
  rw [condGainMeasure_def]
  change ∫ p : Bool × ℝ, p.2 ∂(μ₀ + μ₁) = ϖ.expectedGain i
  rw [integral_add_measure hSmul0 hSmul1, integral_smul_measure, integral_smul_measure, hI0, hI1]
  simp only [ENNReal.coe_toReal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, smul_eq_mul,
    FeedbackChannel.expectedGain_def, hI]
  ring

/-- Expectation of the realized session gain under `cellMeasure` equals $w_i q_i(S)$. -/
theorem integral_gain_cellMeasure (ϖ : FeedbackChannel) (laws : GainLaws ϖ)
    (S : Finset ℕ) (i : ℕ) :
    ∫ x : LatentDraw, (if x.relevant && x.complied then x.gain else 0)
      ∂cellMeasure ϖ laws S i =
      ϖ.itemValue i * ϖ.compliance S i := by
  have := laws.posLaw_prob i
  have := laws.negLaw_prob i
  let pI : unitInterval := ⟨ϖ.relevanceProb i, ϖ.relevanceProb_nonneg i, ϖ.relevanceProb_le_one i⟩
  let qI : unitInterval := ⟨ϖ.compliance S i, ϖ.compliance_nonneg S i, ϖ.compliance_le_one S i⟩
  let hI : unitInterval := ⟨ϖ.harmProb i, ϖ.harmProb_nonneg i, ϖ.harmProb_le_one i⟩
  let etaI : unitInterval := ⟨ϖ.harmFlagRate, ϖ.harmFlagRate_pos.le, ϖ.harmFlagRate_le_one⟩
  let dI : unitInterval := ⟨ϖ.gapRate i, (ϖ.gapRate_pos i).le, ϖ.gapRate_le_one i⟩
  let μCond := condGainMeasure hI (laws.posLaw i) (laws.negLaw i)
  let μFlag := (bernoulliMeasure true false etaI).prod (bernoulliMeasure true false dI)
  have hEqFun : (fun x : LatentDraw ↦ if x.relevant && x.complied then x.gain else 0) =
      fun x : LatentDraw ↦
        (if x.1 then (1 : ℝ) else 0) * ((if x.2.1 then (1 : ℝ) else 0) * x.2.2.1.2) := by
    ext x
    change (if x.1 && x.2.1 then x.2.2.1.2 else 0) = _
    cases h1 : x.1 <;> cases h2 : x.2.1 <;> simp
  have hIntTail :
      ∫ z : (Bool × ℝ) × (Bool × Bool), z.1.2 ∂(μCond.prod μFlag) = ϖ.expectedGain i := by
    have hMap : (μCond.prod μFlag).map Prod.fst = μCond := Measure.fst_prod
    have hmFst : Measurable (Prod.fst : (Bool × ℝ) × (Bool × Bool) → Bool × ℝ) := measurable_fst
    have hIntCg : Integrable (fun p : Bool × ℝ ↦ p.2) μCond := by
      have h0 : Integrable (fun p : Bool × ℝ ↦ p.2) ((Measure.dirac false).prod (laws.posLaw i)) :=
        (laws.posLaw_integrable i).comp_snd (Measure.dirac false)
      have h1 : Integrable (fun p : Bool × ℝ ↦ p.2) ((Measure.dirac true).prod (laws.negLaw i)) :=
        (laws.negLaw_integrable i).comp_snd (Measure.dirac true)
      dsimp only [μCond]
      rw [condGainMeasure_def]
      exact (h0.smul_measure ENNReal.coe_lt_top.ne).add_measure
        (h1.smul_measure ENNReal.coe_lt_top.ne)
    have hAeMap : AEStronglyMeasurable (fun p : Bool × ℝ ↦ p.2) ((μCond.prod μFlag).map Prod.fst) :=
      by rw [hMap]; exact hIntCg.aestronglyMeasurable
    have hIntEq := integral_map (φ := Prod.fst) (f := fun p : Bool × ℝ ↦ p.2)
      hmFst.aemeasurable hAeMap
    rw [hMap] at hIntEq
    exact hIntEq.symm.trans (integral_gain_condGainMeasure ϖ laws i)
  have hIntMid :
      ∫ z : Bool × ((Bool × ℝ) × (Bool × Bool)),
          (if z.1 then (1 : ℝ) else 0) * z.2.1.2
        ∂((bernoulliMeasure true false qI).prod (μCond.prod μFlag)) =
        ϖ.compliance S i * ϖ.expectedGain i := by
    rw [integral_prod_mul (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)
      (g := fun z : (Bool × ℝ) × (Bool × Bool) ↦ z.1.2),
      integral_bernoulliMeasure, hIntTail]
    simp [qI]
  rw [hEqFun, cellMeasure_def]
  change ∫ z : Bool × (Bool × ((Bool × ℝ) × (Bool × Bool))),
      (if z.1 then (1 : ℝ) else 0) * ((if z.2.1 then (1 : ℝ) else 0) * z.2.2.1.2)
    ∂((bernoulliMeasure true false pI).prod
      ((bernoulliMeasure true false qI).prod (μCond.prod μFlag))) =
    ϖ.itemValue i * ϖ.compliance S i
  rw [integral_prod_mul (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)
    (g := fun z : Bool × ((Bool × ℝ) × (Bool × Bool)) ↦
      (if z.1 then (1 : ℝ) else 0) * z.2.1.2),
    integral_bernoulliMeasure, hIntMid]
  simp only [Bool.false_eq_true, ↓reduceIte, smul_eq_mul, mul_one, pI,
    FeedbackChannel.itemValue_def]
  ring

end Papers.arxiv_2610_11007
