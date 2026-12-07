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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2610_11007.Regret.BatchBounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ETC-$m$ Policy and Finite-Horizon Regret Upper Bound

Formalizes the explore-then-commit policy `etcPolicy` (Algorithm 1, `alg:etc`), its trajectory
agreement and exploration-slice distribution identity, and the full finite-horizon feasibility,
edit-cap, and regret upper bound (`thm:etcfull`) from Section 4.4 and Appendix C.5 of Zexuan Liu,
Yuning Yang, and Tiancheng Zhao, *Curating Always-Loaded Context for LLM Agents: A Capacitated
Assortment Model with Censored Feedback* (`arXiv:2610.11007v1`), under standard Lean axioms.

## Main declarations

- `playedFile_ae_eq_ofDeterministic`: almost-sure agreement between trajectory coordinate
  `playedFile T u ω` and any deterministic measurable policy rule applied to `trajPrefix`.
- `magDfltObs`, `etcObsSeq`, `etcCommitFile`, `etcStepRule`, `etcPolicy`: full adaptive
  ETC-$m$ policy (`alg:etc`), exploration observation extraction, and commit assortment selection.
- `etcPolicy_playedFile_ae_eq`, `etcPolicy_map_etcObsSeq_eq`: trajectory realization as
  `etcScheduleFile` and exact distribution match with `exploreObsMeasure`.
- `etcLambdaTerm`, `etc_regret_full`: feasibility, per-epoch $m$-edit cap, and full horizon-$T$
  regret upper bound (`thm:etcfull`).

## Source correspondence

- ETC-$m$ algorithm: Section 4.4 (`\label{sec:editcap}`, `\label{alg:etc}`).
- Full finite-horizon regret upper bound: Appendix C.5
  (`\label{app:regret}`, `\label{thm:etcfull}`).

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2610_11007

/-! ### Deterministic Policy Trajectory Agreement and ETC-$m$ Policy -/

/-- Prefix trajectory projection from `Trajectory Obs T` to `Trajectory Obs t` for `t ≤ T`. -/
def trajPrefix {Obs : Type*} : ∀ {T t : ℕ}, t ≤ T → Trajectory Obs T → Trajectory Obs t
  | _, 0, _, _ => PUnit.unit
  | T + 1, t + 1, ht, ω =>
      if hEq : t = T then hEq ▸ ω
      else trajPrefix (Nat.lt_succ_iff.mp (lt_of_le_of_ne ht (by omega))) ω.1.1

private lemma trajPrefix_self {Obs : Type*} :
    ∀ {T : ℕ} (ω : Trajectory Obs T), trajPrefix (le_refl T) ω = ω
  | 0, _ => rfl
  | _ + 1, _ => by simp [trajPrefix]

private lemma trajPrefix_succ_self {Obs : Type*} :
    ∀ (T : ℕ) (ω : Trajectory Obs (T + 1)), trajPrefix (Nat.le_succ T) ω = ω.1.1
  | 0, _ => rfl
  | t + 1, ω => by
      simp only [trajPrefix, show t ≠ t + 1 by omega, ↓reduceDIte]

private lemma trajPrefix_succ_of_le {Obs : Type*} :
    ∀ {T u : ℕ} (hu : u ≤ T) (ω : Trajectory Obs (T + 1)),
      trajPrefix (Nat.le_succ_of_le hu) ω = trajPrefix hu ω.1.1
  | _, 0, _, _ => rfl
  | T, u + 1, hu, ω => by
      have hne : u ≠ T := by omega
      simp [trajPrefix, hne]

private lemma measurable_trajPrefix {Obs : Type*} [MeasurableSpace Obs] :
    ∀ {T t : ℕ} (ht : t ≤ T), Measurable (trajPrefix (Obs := Obs) ht)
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
        have hFun : trajPrefix (Obs := Obs) ht = id := by funext ω; simp [trajPrefix]
        rw [hFun]; exact measurable_id
      · have ht' : t + 1 ≤ T := Nat.lt_succ_iff.mp (lt_of_le_of_ne ht (by omega))
        have hFun : trajPrefix (Obs := Obs) ht =
            trajPrefix ht' ∘ (fun ω : Trajectory Obs (T + 1) ↦ ω.1.1) := by
          funext ω; simp [trajPrefix, hEq]
        rw [hFun]; exact (measurable_trajPrefix ht').comp (measurable_fst.comp measurable_fst)

private lemma trajObsDflt_trajPrefix {Obs : Type*} (dflt : Obs) :
    ∀ {T t u : ℕ} (ht : t ≤ T), u < t → ∀ (ω : Trajectory Obs T),
      trajObsDflt dflt t u (trajPrefix ht ω) = trajObsDflt dflt T u ω
  | _, 0, _, _, hu, _ => absurd hu (Nat.not_lt_zero _)
  | T + 1, t + 1, u, ht, hu, ω => by
      by_cases hEq : t = T
      · subst hEq; simp [trajPrefix]
      · have hStep : trajPrefix ht ω =
            trajPrefix (Nat.lt_succ_iff.mp (lt_of_le_of_ne ht (by omega))) ω.1.1 := by
          simp [trajPrefix, hEq]
        rw [hStep, trajObsDflt_trajPrefix dflt _ hu ω.1.1,
          trajObsDflt_succ_of_lt dflt (lt_of_lt_of_le hu (by omega))]

private lemma trajMeasure_map_drop {Obs : Type*} [MeasurableSpace Obs]
    (π : AdaptivePolicy Obs) (K : Kernel (Finset ℕ) Obs) [IsMarkovKernel K] (t : ℕ) :
    (trajMeasure π K (t + 1)).map (fun ω : Trajectory Obs (t + 1) ↦ ω.1.1) =
      trajMeasure π K t := by
  rw [trajMeasure_succ]
  change (preObsMeasure π K t ⊗ₘ K.comap Prod.snd measurable_snd).map
    (Prod.fst ∘ Prod.fst) = trajMeasure π K t
  rw [← Measure.map_map measurable_fst measurable_fst]
  exact (congrArg Measure.fst (Measure.fst_compProd (preObsMeasure π K t) _)).trans
    (fst_preObsMeasure π K t)

/-- Almost-sure agreement between `playedFile T u ω` and any deterministic measurable policy rule
`f u` evaluated on the prefix trajectory up to round `u`. -/
theorem playedFile_ae_eq_ofDeterministic {Obs : Type*} [MeasurableSpace Obs]
    (f : (t : ℕ) → Trajectory Obs t → Finset ℕ) (hf : ∀ t, Measurable (f t))
    (K : Kernel (Finset ℕ) Obs) [IsMarkovKernel K] :
    ∀ {T u : ℕ} (hu : u < T),
      ∀ᵐ ω ∂trajMeasure (AdaptivePolicy.ofDeterministic f hf) K T,
        playedFile T u ω = f u (trajPrefix hu.le ω)
  | 0, _, hu => absurd hu (Nat.not_lt_zero _)
  | T + 1, u, hu => by
      let π := AdaptivePolicy.ofDeterministic f hf
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
      · have ih := playedFile_ae_eq_ofDeterministic f hf K hlt
        have hmSet : MeasurableSet
            {h : Trajectory Obs T | playedFile T u h = f u (trajPrefix hlt.le h)} :=
          (MeasurableSet.of_discrete (s := {p : Finset ℕ × Finset ℕ | p.1 = p.2})).preimage
            ((measurable_playedFile T u).prodMk ((hf u).comp (measurable_trajPrefix hlt.le)))
        have hAe : ∀ᵐ ω ∂trajMeasure π K (T + 1),
            playedFile T u ω.1.1 = f u (trajPrefix hlt.le ω.1.1) := by
          refine (ae_map_iff (measurable_fst.comp measurable_fst).aemeasurable hmSet).mp ?_
          change ∀ᵐ h ∂(trajMeasure π K (T + 1)).map
              (fun ω : Trajectory Obs (T + 1) ↦ ω.1.1),
            playedFile T u h = f u (trajPrefix hlt.le h)
          rw [trajMeasure_map_drop]
          exact ih
        exact hAe.mono fun ω hω ↦ by
          rw [playedFile_succ_of_lt hlt, trajPrefix_succ_of_le hlt.le]
          exact hω
      · let E : Set (Trajectory Obs u × Finset ℕ) := {p | p.2 = f u p.1}
        have hmE : MeasurableSet E :=
          (MeasurableSet.of_discrete (s := {p : Finset ℕ × Finset ℕ | p.1 = p.2})).preimage
            (measurable_snd.prodMk ((hf u).comp measurable_fst))
        have hPre : ∀ᵐ p ∂preObsMeasure π K u, p ∈ E := by
          rw [preObsMeasure_def]
          refine (Measure.ae_compProd_iff (p := (· ∈ E)) hmE).mpr
            (Filter.Eventually.of_forall fun h ↦ ?_)
          rw [AdaptivePolicy.ofDeterministic_step, Kernel.deterministic_apply]
          exact (ae_dirac_iff (p := fun S : Finset ℕ ↦ (h, S) ∈ E)
            (hmE.preimage (measurable_const.prodMk measurable_id))).mpr rfl
        have hFst : ∀ᵐ ω ∂trajMeasure π K (u + 1), ω.1.2 = f u ω.1.1 := by
          refine (ae_map_iff measurable_fst.aemeasurable hmE).mp ?_
          change ∀ᵐ p ∂(trajMeasure π K (u + 1)).fst, p ∈ E
          rw [fst_trajMeasure_succ]
          exact hPre
        exact hFst.mono fun ω hω ↦ by
          rw [playedFile_succ_self, trajPrefix_succ_self]
          exact hω

/-- Canonical default per-session observation map used outside the horizon. -/
def magDfltObs : ℕ → ObsSymbol × (Unit ⊕ ℝ) := fun _ ↦ (.notRelevant, Sum.inl ())

/-- Extract the exploration-phase observation slice `(O_0, ..., O_{J n - 1})` from a horizon-`T`
trajectory. -/
def etcObsSeq (N s n0 L T : ℕ) (ω : Trajectory (ℕ → ObsSymbol × (Unit ⊕ ℝ)) T) :
    Fin (etcBatchCount N s * exploreSessionsPerBatch n0 L) → ℕ → ObsSymbol × (Unit ⊕ ℝ) :=
  fun k ↦ trajObsDflt magDfltObs T k.1 ω

/-- Measurability of `etcObsSeq N s n0 L T`. -/
theorem measurable_etcObsSeq (N s n0 L T : ℕ) : Measurable (etcObsSeq N s n0 L T) :=
  measurable_pi_iff.mpr fun k ↦ measurable_trajObsDflt magDfltObs T k.1

/-- Deterministic commit assortment $\hat S$ computed from the exploration observation slice. -/
noncomputable def etcCommitFile {M : SharedDilutionModel} {s : ℕ} (hT : TiedLoadsCondition M s)
    (B' : ℝ) (N n0 L T : ℕ) (ω : Trajectory (ℕ → ObsSymbol × (Unit ⊕ ℝ)) T) : Finset ℕ :=
  let obsSeq := etcObsSeq N s n0 L T ω
  commitFile hT B' N (empCompliance N s n0 L obsSeq) (empGainBar N s n0 L obsSeq)

/-- Measurability of `etcCommitFile`. -/
theorem measurable_etcCommitFile {M : SharedDilutionModel} {s : ℕ} (hT : TiedLoadsCondition M s)
    (B' : ℝ) (N n0 L T : ℕ) : Measurable (etcCommitFile hT B' N n0 L T) := by
  unfold etcCommitFile
  exact measurable_commitFile hT B' N
    (fun i ↦ (measurable_empCompliance N s n0 L i).comp (measurable_etcObsSeq N s n0 L T))
    (fun i ↦ (measurable_empGainBar N s n0 L i).comp (measurable_etcObsSeq N s n0 L T))

/-- Deterministic round-`t` file selection rule for ETC-$m$ (Algorithm 1, `alg:etc`). -/
noncomputable def etcStepRule {M : SharedDilutionModel} {s : ℕ} (hT : TiedLoadsCondition M s)
    (B' : ℝ) (N m n0 L t : ℕ) (h : Trajectory (ℕ → ObsSymbol × (Unit ⊕ ℝ)) t) : Finset ℕ :=
  if t < etcBatchCount N s * exploreSessionsPerBatch n0 L then
    etcBatch N s (t / exploreSessionsPerBatch n0 L)
  else
    etcScheduleFile N s m n0 L (etcCommitFile hT B' N n0 L t h) t

/-- Measurability of `etcStepRule hT B' N m n0 L t`. -/
theorem measurable_etcStepRule {M : SharedDilutionModel} {s : ℕ} (hT : TiedLoadsCondition M s)
    (B' : ℝ) (N m n0 L t : ℕ) : Measurable (etcStepRule hT B' N m n0 L t) := by
  unfold etcStepRule
  split_ifs
  · exact measurable_const
  · exact measurable_etcScheduleFile N s m n0 L t (measurable_etcCommitFile hT B' N n0 L t)

/-- Adaptive ETC-$m$ curation policy (`alg:etc`) over magnitude-feedback trajectories. -/
noncomputable def etcPolicy {M : SharedDilutionModel} {s : ℕ} (hT : TiedLoadsCondition M s)
    (B' : ℝ) (N m n0 L : ℕ) : AdaptivePolicy (ℕ → ObsSymbol × (Unit ⊕ ℝ)) :=
  AdaptivePolicy.ofDeterministic (etcStepRule hT B' N m n0 L)
    (measurable_etcStepRule hT B' N m n0 L)

/-- During exploration (`t < J * n`), `(etcPolicy hT B' N m n0 L).step t` is deterministic and
equals `exploreDesign N s n0 L t`. -/
theorem etcPolicy_step_lt {M : SharedDilutionModel} {s : ℕ} (hT : TiedLoadsCondition M s)
    (B' : ℝ) (N m n0 L t : ℕ)
    (ht : t < etcBatchCount N s * exploreSessionsPerBatch n0 L) :
    (etcPolicy hT B' N m n0 L).step t =
      Kernel.deterministic (fun _ ↦ exploreDesign N s n0 L t) measurable_const := by
  ext h E hE
  simp only [etcPolicy, AdaptivePolicy.ofDeterministic_step, Kernel.deterministic_apply,
    etcStepRule, exploreDesign_def, ht, ↓reduceIte]

/-- Along almost every trajectory under `etcPolicy`, every played file `playedFile T u ω` (`u < T`)
agrees with `etcScheduleFile N s m n0 L (etcCommitFile hT B' N n0 L T ω) u`. -/
theorem etcPolicy_playedFile_ae_eq {M : SharedDilutionModel} {s : ℕ}
    (hT : TiedLoadsCondition M s) (B' : ℝ) (N m n0 L T : ℕ)
    (K : Kernel (Finset ℕ) (ℕ → ObsSymbol × (Unit ⊕ ℝ))) [IsMarkovKernel K] :
    ∀ᵐ ω ∂trajMeasure (etcPolicy hT B' N m n0 L) K T,
      ∀ u < T, playedFile T u ω =
        etcScheduleFile N s m n0 L (etcCommitFile hT B' N n0 L T ω) u := by
  have hAll : ∀ᵐ ω ∂trajMeasure (etcPolicy hT B' N m n0 L) K T,
      ∀ u ∈ Finset.range T,
        ∀ hu : u < T, playedFile T u ω = etcStepRule hT B' N m n0 L u (trajPrefix hu.le ω) := by
    refine (Filter.eventually_all_finset (Finset.range T)).mpr fun u hu ↦ ?_
    have huLt : u < T := Finset.mem_range.mp hu
    exact (playedFile_ae_eq_ofDeterministic (etcStepRule hT B' N m n0 L)
      (measurable_etcStepRule hT B' N m n0 L) K huLt).mono fun ω hω _ ↦ hω
  refine hAll.mono fun ω hω u hu ↦ ?_
  rw [hω u (Finset.mem_range.mpr hu) hu]
  by_cases hLt : u < etcBatchCount N s * exploreSessionsPerBatch n0 L
  · simp [etcStepRule, etcScheduleFile_of_lt_explore, hLt]
  · have hGe : etcBatchCount N s * exploreSessionsPerBatch n0 L ≤ u := not_lt.mp hLt
    have hObsEq : etcObsSeq N s n0 L u (trajPrefix hu.le ω) = etcObsSeq N s n0 L T ω := by
      funext k
      change trajObsDflt magDfltObs u k.1 (trajPrefix hu.le ω) = trajObsDflt magDfltObs T k.1 ω
      exact trajObsDflt_trajPrefix magDfltObs hu.le (lt_of_lt_of_le k.isLt hGe) ω
    have hComEq : etcCommitFile hT B' N n0 L u (trajPrefix hu.le ω) =
        etcCommitFile hT B' N n0 L T ω := by
      dsimp only [etcCommitFile]
      rw [hObsEq]
    simp [etcStepRule, hLt, hComEq]

/-- When `J * n ≤ T`, pushing forward `trajMeasure (etcPolicy ...) (magSessionKernel ϖ laws) T`
along `etcObsSeq` yields `exploreObsMeasure ϖ laws N s n0 L`. -/
theorem etcPolicy_map_etcObsSeq_eq {M : SharedDilutionModel} {s : ℕ}
    (hT : TiedLoadsCondition M s) (B' : ℝ) (ϖ : FeedbackChannel) (laws : GainLaws ϖ)
    {N m n0 L T : ℕ} (hLe : etcBatchCount N s * exploreSessionsPerBatch n0 L ≤ T) :
    (trajMeasure (etcPolicy hT B' N m n0 L) (magSessionKernel ϖ laws) T).map
        (etcObsSeq N s n0 L T) =
      exploreObsMeasure ϖ laws N s n0 L := by
  have hPi := trajMeasure_map_trajObsDflt_of_le_eq_pi magDfltObs (etcPolicy hT B' N m n0 L)
    (magSessionKernel ϖ laws) (exploreDesign N s n0 L) le_rfl hLe
    fun t ht ↦ etcPolicy_step_lt hT B' N m n0 L t ht
  rw [show etcObsSeq N s n0 L T = fun ω (k : Fin _) ↦ trajObsDflt magDfltObs T k.1 ω from rfl,
    hPi, exploreObsMeasure_def]
  congr 1
  funext k
  exact magSessionKernel_apply ϖ laws _

/-! ### Full Finite-Horizon Regret Bound (`thm:etcfull`) -/

/-- Learning regret term
$\Lambda_T(n_0) = \Delta_{\max} J n_0 + 2 n_B T \varepsilon_{\mathrm{SD}}(n_0) + \Delta_{\max}$. -/
noncomputable def etcLambdaTerm {M : SharedDilutionModel} {s : ℕ} (hT : TiedLoadsCondition M s)
    (N T n0 nB : ℕ) (pMin ΔMax : ℝ) : ℝ :=
  ΔMax * (etcBatchCount N s : ℝ) * (n0 : ℝ) +
    2 * (nB : ℝ) * (T : ℝ) * epsSD hT N T nB pMin n0 + ΔMax

/-- Definitional unfolding lemma for `etcLambdaTerm`. -/
theorem etcLambdaTerm_def {M : SharedDilutionModel} {s : ℕ} (hT : TiedLoadsCondition M s)
    (N T n0 nB : ℕ) (pMin ΔMax : ℝ) :
    etcLambdaTerm hT N T n0 nB pMin ΔMax =
      ΔMax * (etcBatchCount N s : ℝ) * (n0 : ℝ) +
        2 * (nB : ℝ) * (T : ℝ) * epsSD hT N T nB pMin n0 + ΔMax := by
  unfold etcLambdaTerm; rfl

private lemma stepEdits_eq_stepEditCount (files : ℕ → Finset ℕ) (u : ℕ) :
    stepEdits files u = stepEditCount files u := by
  cases u <;> simp

/-- Full finite-horizon feasibility, per-epoch edit-cap, and regret upper bound (`thm:etcfull`)
for ETC-$m$. -/
theorem etc_regret_full (M : SharedDilutionModel) (ϖ : FeedbackChannel) (laws : GainLaws ϖ)
    (hMag : MagnitudeCondition ϖ laws)
    (hComp : ∀ S i, ϖ.compliance S i = M.compliance S i)
    (hVal : ∀ i, ϖ.itemValue i = M.toAssortmentModel.itemValue i)
    {N m n0 L T : ℕ} {B : ℝ} (hm : 2 ≤ m) (hN : 1 ≤ N) (hL : 1 ≤ L) (hT : 1 ≤ T)
    (hcPos : ∀ i, 0 < M.tokenCost i) (hB : maxPoolCost M.tokenCost N ≤ B)
    (hTied : TiedLoadsCondition M (etcBatchSize m B (maxPoolCost M.tokenCost N)))
    (hn0 : 8 * Real.log (6 * (N : ℝ) * (T : ℝ)) / hMag.pMin ≤ (n0 : ℝ)) :
    let s := etcBatchSize m B (maxPoolCost M.tokenCost N)
    let B' := effectiveBudget M hTied.lambda B
    let nB := maxFeasibleCard M.tokenCost B' N
    let π := etcPolicy hTied B' N m n0 L
    let ΔMax := maxSessionLoss M.tokenCost M.toAssortmentModel.itemValue
      M.toAssortmentModel.compliance M.tokenPrice B N
    (∀ u < T, ∀ᵐ ω ∂trajMeasure π (magSessionKernel ϖ laws) T,
      IsFeasibleFile M.tokenCost B N (playedFile T u ω)) ∧
    (∀ᵐ ω ∂trajMeasure π (magSessionKernel ϖ laws) T,
      IsEpochEditCapped L T m (fun u ↦ playedFile T u ω)) ∧
    policyRegret M.tokenCost M.toAssortmentModel.itemValue M.toAssortmentModel.compliance
      M.tokenPrice B N T π (magSessionKernel ϖ laws) ≤
      ΔMax * (L : ℝ) * ((etcBatchCount N s : ℝ) + (moveEpochs s nB m : ℝ)) +
        etcLambdaTerm hTied N T n0 nB hMag.pMin ΔMax := by
  intro s B' nB π ΔMax
  have hcMaxPos : 0 < maxPoolCost M.tokenCost N :=
    maxPoolCost_pos hN fun i _ ↦ hcPos i
  have hBPos : 0 < B := lt_of_lt_of_le hcMaxPos hB
  have hBNonneg : 0 ≤ B := hBPos.le
  have hsPos : 1 ≤ s := one_le_etcBatchSize hm hcMaxPos hB
  have hmPos : 1 ≤ m := by omega
  have h2sLe : 2 * s ≤ m := two_mul_etcBatchSize_le m B (maxPoolCost M.tokenCost N)
  have hpMinLe1 : hMag.pMin ≤ 1 := (hMag.pMin_le 0).trans (ϖ.relevanceProb_le_one 0)
  have h6NT : (6 : ℝ) ≤ 6 * (N : ℝ) * (T : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    nlinarith
  have hLogGt1 : 1 < Real.log (6 * (N : ℝ) * (T : ℝ)) := by
    have hBnd := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 1) one_pos
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, pow_one, abs_one, Nat.factorial_one, one_mul, Nat.succ_eq_add_one, Nat.reduceAdd,
      Nat.cast_ofNat] at hBnd
    have hExpLt6 : Real.exp 1 < 6 := by linarith [(abs_le.mp hBnd).2]
    have hLog := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le hExpLt6 h6NT)
    rwa [Real.log_exp] at hLog
  have hn0Pos : 1 ≤ n0 := by
    have h1 : 8 < 8 * Real.log (6 * (N : ℝ) * (T : ℝ)) := by linarith
    have h2 : 8 * Real.log (6 * (N : ℝ) * (T : ℝ)) ≤
        8 * Real.log (6 * (N : ℝ) * (T : ℝ)) / hMag.pMin :=
      le_div_self (by linarith) hMag.pMin_pos hpMinLe1
    have h3 : (1 : ℝ) ≤ (n0 : ℝ) := by linarith
    exact_mod_cast h3
  have hB'Nonneg : 0 ≤ B' := effectiveBudget_nonneg M hTied.lambda_pos.le hBNonneg
  have hB'Le : B' ≤ B := effectiveBudget_le M hTied.lambda B
  have hcNonneg : ∀ i, 0 ≤ M.tokenCost i := fun i ↦ (hcPos i).le
  have hDeltaNonneg : 0 ≤ ΔMax :=
    nonneg_maxSessionLoss M.tokenCost M.toAssortmentModel.itemValue
      M.toAssortmentModel.compliance M.tokenPrice hBNonneg N
  let μ := trajMeasure π (magSessionKernel ϖ laws) T
  have hSched := etcPolicy_playedFile_ae_eq hTied B' N m n0 L T (magSessionKernel ϖ laws)
  have hFeasAll : ∀ u < T, ∀ᵐ ω ∂μ, IsFeasibleFile M.tokenCost B N (playedFile T u ω) := by
    intro u hu
    refine hSched.mono fun ω hω ↦ ?_
    rw [hω u hu]
    exact isFeasibleFile_etcScheduleFile hBNonneg hcNonneg
      (commitFile_isFeasibleFile hTied hB'Nonneg hB'Le N _ _) u
  have hCapAll : ∀ᵐ ω ∂μ, IsEpochEditCapped L T m (fun u ↦ playedFile T u ω) := by
    refine hSched.mono fun ω hω ↦ ?_
    rw [isEpochEditCapped_def]
    intro e he
    have hCon : ∑ u ∈ epochSessions L T e, stepEdits (fun v ↦ playedFile T v ω) u =
        ∑ u ∈ epochSessions L T e,
          stepEditCount (etcScheduleFile N s m n0 L (etcCommitFile hTied B' N n0 L T ω)) u := by
      rw [epochSessions_def]
      calc
        ∑ u ∈ (Finset.range T).filter (fun u ↦ epochOfSession L u = e),
            stepEdits (fun v ↦ playedFile T v ω) u
            = ∑ u ∈ (Finset.range T).filter (fun u ↦ epochOfSession L u = e),
                stepEditCount (fun v ↦ playedFile T v ω) u := by
              refine Finset.sum_congr rfl fun u _ ↦ stepEdits_eq_stepEditCount _ u
        _ = ∑ u ∈ (Finset.range T).filter (fun u ↦ epochOfSession L u = e),
              stepEditCount (etcScheduleFile N s m n0 L (etcCommitFile hTied B' N n0 L T ω)) u :=
            sum_epoch_stepEditCount_congr fun u hu ↦ hω u hu
    rw [hCon, epochSessions_def]
    exact epoch_edits_etcScheduleFile_le hL hn0Pos h2sLe _ he
  refine ⟨hFeasAll, hCapAll, ?_⟩
  let c := M.tokenCost
  let w := M.toAssortmentModel.itemValue
  let q := M.toAssortmentModel.compliance
  let κ := M.tokenPrice
  have hIntPlayed : ∀ u < T, Integrable (fun ω ↦ netValue c w q κ (playedFile T u ω)) μ :=
    fun u hu ↦ integrable_netValue_playedFile c w q κ N T u ((hFeasAll u hu).mono fun _ h ↦ h.1)
  have hTermLeDelta : ∀ u < T,
      optValue c w q κ B N - ∫ ω, netValue c w q κ (playedFile T u ω) ∂μ ≤ ΔMax := by
    intro u hu
    have hAeLe : ∀ᵐ ω ∂μ, optValue c w q κ B N - netValue c w q κ (playedFile T u ω) ≤ ΔMax :=
      (hFeasAll u hu).mono fun ω hFeas ↦ optValue_sub_netValue_le_maxSessionLoss hBNonneg hFeas
    have hMono := integral_mono_ae ((integrable_const (optValue c w q κ B N)).sub (hIntPlayed u hu))
      (integrable_const ΔMax) hAeLe
    have hDiffEq : ∫ ω, (optValue c w q κ B N - netValue c w q κ (playedFile T u ω)) ∂μ =
        optValue c w q κ B N - ∫ ω, netValue c w q κ (playedFile T u ω) ∂μ := by
      rw [integral_sub (integrable_const _) (hIntPlayed u hu)]
      simp
    have hConst2 : ∫ _ω : Trajectory (ℕ → ObsSymbol × (Unit ⊕ ℝ)) T, ΔMax ∂μ = ΔMax := by simp
    change ∫ ω, (optValue c w q κ B N - netValue c w q κ (playedFile T u ω)) ∂μ ≤ _ at hMono
    linarith
  let Jn := etcBatchCount N s * exploreSessionsPerBatch n0 L
  let moveEp := moveEpochs s nB m
  let T1 := Jn + moveEp * L
  have hT1Le : (T1 : ℝ) ≤ (L : ℝ) * ((etcBatchCount N s : ℝ) + (moveEp : ℝ)) +
      (etcBatchCount N s : ℝ) * (n0 : ℝ) := by
    have hNat : T1 ≤ L * (etcBatchCount N s + moveEp) + etcBatchCount N s * n0 :=
      explore_add_move_sessions_le (etcBatchCount N s) n0 L moveEp
    exact_mod_cast hNat
  have hEpsNonneg : 0 ≤ epsSD hTied N T nB hMag.pMin n0 := epsSD_nonneg hTied N T nB hMag.pMin n0
  rw [policyRegret_def]
  by_cases hTLe : T ≤ T1
  · calc
      ∑ u ∈ Finset.range T, (optValue c w q κ B N - ∫ ω, netValue c w q κ (playedFile T u ω) ∂μ)
          ≤ ∑ _u ∈ Finset.range T, ΔMax := Finset.sum_le_sum fun u hu ↦
              hTermLeDelta u (Finset.mem_range.mp hu)
      _ = (T : ℝ) * ΔMax := by simp
      _ ≤ (T1 : ℝ) * ΔMax :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hTLe) hDeltaNonneg
      _ ≤ ((L : ℝ) * ((etcBatchCount N s : ℝ) + (moveEp : ℝ)) +
            (etcBatchCount N s : ℝ) * (n0 : ℝ)) * ΔMax :=
          mul_le_mul_of_nonneg_right hT1Le hDeltaNonneg
      _ = ΔMax * (L : ℝ) * ((etcBatchCount N s : ℝ) + (moveEp : ℝ)) +
            ΔMax * (etcBatchCount N s : ℝ) * (n0 : ℝ) := by ring
      _ ≤ ΔMax * (L : ℝ) * ((etcBatchCount N s : ℝ) + (moveEp : ℝ)) +
            etcLambdaTerm hTied N T n0 nB hMag.pMin ΔMax := by
          rw [etcLambdaTerm_def]
          have hExtra : 0 ≤ 2 * (nB : ℝ) * (T : ℝ) * epsSD hTied N T nB hMag.pMin n0 + ΔMax := by
            positivity
          linarith
  · have hT1Lt : T1 < T := lt_of_not_ge hTLe
    have hJnLeT : Jn ≤ T := (Nat.le_add_right Jn (moveEp * L)).trans hT1Lt.le
    have hSplit :
        ∑ u ∈ Finset.range T,
            (optValue c w q κ B N - ∫ ω, netValue c w q κ (playedFile T u ω) ∂μ) =
          ∑ u ∈ Finset.range T1,
            (optValue c w q κ B N - ∫ ω, netValue c w q κ (playedFile T u ω) ∂μ) +
          ∑ u ∈ Finset.Ico T1 T,
            (optValue c w q κ B N - ∫ ω, netValue c w q κ (playedFile T u ω) ∂μ) := by
      rw [show Finset.range T = Finset.range T1 ∪ Finset.Ico T1 T from by
        ext u; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega]
      exact Finset.sum_union (Finset.disjoint_left.mpr fun u hu1 hu2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at hu1 hu2; omega)
    have hFirstSum :
        ∑ u ∈ Finset.range T1,
            (optValue c w q κ B N - ∫ ω, netValue c w q κ (playedFile T u ω) ∂μ) ≤
          ΔMax * (L : ℝ) * ((etcBatchCount N s : ℝ) + (moveEp : ℝ)) +
            ΔMax * (etcBatchCount N s : ℝ) * (n0 : ℝ) := by
      calc
        ∑ u ∈ Finset.range T1,
            (optValue c w q κ B N - ∫ ω, netValue c w q κ (playedFile T u ω) ∂μ)
            ≤ ∑ _u ∈ Finset.range T1, ΔMax := Finset.sum_le_sum fun u hu ↦
                hTermLeDelta u (lt_trans (Finset.mem_range.mp hu) hT1Lt)
        _ = (T1 : ℝ) * ΔMax := by simp
        _ ≤ ((L : ℝ) * ((etcBatchCount N s : ℝ) + (moveEp : ℝ)) +
              (etcBatchCount N s : ℝ) * (n0 : ℝ)) * ΔMax :=
            mul_le_mul_of_nonneg_right hT1Le hDeltaNonneg
        _ = ΔMax * (L : ℝ) * ((etcBatchCount N s : ℝ) + (moveEp : ℝ)) +
              ΔMax * (etcBatchCount N s : ℝ) * (n0 : ℝ) := by ring
    have hw : ∀ i, |w i| ≤ 1 := fun i ↦ by
      dsimp only [w]
      rw [← hVal i]
      exact hMag.abs_itemValue_le_one i
    obtain ⟨SStar, hOptSStar, hMemSStar⟩ :=
      exists_isOptimalFile_mem_effectiveFeasibleFinset M hBNonneg hTied.lambda_pos
        hTied.tied_eq hw N
    have hOptVal : optValue c w q κ B N = netValue c w q κ SStar :=
      optValue_eq_of_isOptimalFile hBNonneg hOptSStar
    let G0 : Set (Trajectory (ℕ → ObsSymbol × (Unit ⊕ ℝ)) T) :=
      etcObsSeq N s n0 L T ⁻¹' goodBatchEvent ϖ N s T hMag.pMin n0 L
    have hmG0 : MeasurableSet G0 :=
      (measurableSet_goodBatchEvent ϖ N s T hMag.pMin n0 L).preimage
        (measurable_etcObsSeq N s n0 L T)
    have hBadProb : μ.real G0ᶜ ≤ 5 / (6 * (T : ℝ)) := by
      have hPreC : G0ᶜ = etcObsSeq N s n0 L T ⁻¹' (goodBatchEvent ϖ N s T hMag.pMin n0 L)ᶜ := rfl
      rw [hPreC, measureReal_def,
        ← Measure.map_apply (measurable_etcObsSeq N s n0 L T)
          (measurableSet_goodBatchEvent ϖ N s T hMag.pMin n0 L).compl,
        etcPolicy_map_etcObsSeq_eq hTied B' ϖ laws hJnLeT, ← measureReal_def]
      exact exploreObsMeasure_compl_goodBatchEvent_le ϖ laws hMag hN hT hL hsPos hn0
    have hIntNet : Integrable
        (fun ω ↦ netValue c w q κ (etcCommitFile hTied B' N n0 L T ω)) μ := by
      let vals : Finset ℝ := ((pool N).powerset.image (netValue c w q κ)) ∪ {(0 : ℝ)}
      let bd : ℝ := (vals.image norm).max' (Finset.image_nonempty.mpr ⟨(0 : ℝ), by simp [vals]⟩)
      have hMeas : AEStronglyMeasurable
          (fun ω ↦ netValue c w q κ (etcCommitFile hTied B' N n0 L T ω)) μ :=
        ((measurable_of_countable (netValue c w q κ)).comp
          (measurable_etcCommitFile hTied B' N n0 L T)).aestronglyMeasurable
      refine Integrable.of_bound hMeas bd (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hSub : etcCommitFile hTied B' N n0 L T ω ⊆ pool N :=
        (commitFile_isFeasibleFile hTied hB'Nonneg hB'Le N _ _).1
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem norm
        (by simp only [vals, Finset.mem_union, Finset.mem_image, Finset.mem_powerset]
            exact Or.inl ⟨_, hSub, rfl⟩))
    have hIntCommit : Integrable
        (fun ω ↦ optValue c w q κ B N - netValue c w q κ (etcCommitFile hTied B' N n0 L T ω)) μ :=
      (integrable_const _).sub hIntNet
    have hGoodBound : ∀ ω ∈ G0,
        optValue c w q κ B N - netValue c w q κ (etcCommitFile hTied B' N n0 L T ω) ≤
          2 * (nB : ℝ) * epsSD hTied N T nB hMag.pMin n0 := by
      intro ω hω
      let obsSeq := etcObsSeq N s n0 L T ω
      let qHat := empCompliance N s n0 L obsSeq
      let yBar := empGainBar N s n0 L obsSeq
      let SHat := etcCommitFile hTied B' N n0 L T ω
      have hSHatCard : SHat.card ≤ nB :=
        card_commitFile_le_maxFeasibleCard hTied hB'Nonneg N qHat yBar
      have hSHatPool : SHat ⊆ pool N :=
        (commitFile_isFeasibleFile hTied hB'Nonneg hB'Le N qHat yBar).1
      have hSStarCard : SStar.card ≤ nB := card_le_maxFeasibleCard hMemSStar
      have hSStarPool : SStar ⊆ pool N := (mem_feasibleFinset_iff.mp hMemSStar).1
      have hErrStar : |estNetValue hTied N qHat yBar SStar - netValue c w q κ SStar| ≤
          (SStar.card : ℝ) * epsSD hTied N T nB hMag.pMin n0 :=
        abs_estNetValue_sub_le hTied ϖ hComp hVal (fun i _ ↦ hw i) hsPos hω hSStarPool hSStarCard
      have hErrHat : |estNetValue hTied N qHat yBar SHat - netValue c w q κ SHat| ≤
          (SHat.card : ℝ) * epsSD hTied N T nB hMag.pMin n0 :=
        abs_estNetValue_sub_le hTied ϖ hComp hVal (fun i _ ↦ hw i) hsPos hω hSHatPool hSHatCard
      have hMax : estNetValue hTied N qHat yBar SStar ≤ estNetValue hTied N qHat yBar SHat :=
        estNetValue_le_commitFile hTied qHat yBar hMemSStar
      have h1 : netValue c w q κ SStar - estNetValue hTied N qHat yBar SStar ≤
          (nB : ℝ) * epsSD hTied N T nB hMag.pMin n0 := by
        have := (abs_le.mp hErrStar).1
        have hCard : (SStar.card : ℝ) * epsSD hTied N T nB hMag.pMin n0 ≤
            (nB : ℝ) * epsSD hTied N T nB hMag.pMin n0 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hSStarCard) hEpsNonneg
        linarith
      have h2 : estNetValue hTied N qHat yBar SHat - netValue c w q κ SHat ≤
          (nB : ℝ) * epsSD hTied N T nB hMag.pMin n0 := by
        have := (abs_le.mp hErrHat).2
        have hCard : (SHat.card : ℝ) * epsSD hTied N T nB hMag.pMin n0 ≤
            (nB : ℝ) * epsSD hTied N T nB hMag.pMin n0 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hSHatCard) hEpsNonneg
        linarith
      rw [hOptVal]
      linarith
    have hCommitIntLe :
        ∫ ω, (optValue c w q κ B N - netValue c w q κ (etcCommitFile hTied B' N n0 L T ω)) ∂μ ≤
          2 * (nB : ℝ) * epsSD hTied N T nB hMag.pMin n0 + ΔMax / (T : ℝ) := by
      let diff : Trajectory (ℕ → ObsSymbol × (Unit ⊕ ℝ)) T → ℝ :=
        fun ω ↦ optValue c w q κ B N - netValue c w q κ (etcCommitFile hTied B' N n0 L T ω)
      have hSplitInt : ∫ ω, diff ω ∂μ = (∫ ω in G0, diff ω ∂μ) + (∫ ω in G0ᶜ, diff ω ∂μ) := by
        rw [← setIntegral_union disjoint_compl_right hmG0.compl
          hIntCommit.integrableOn hIntCommit.integrableOn, Set.union_compl_self,
          setIntegral_univ]
      have hG0Int : ∫ ω in G0, diff ω ∂μ ≤ 2 * (nB : ℝ) * epsSD hTied N T nB hMag.pMin n0 := by
        have hSetLe : ∫ ω in G0, diff ω ∂μ ≤
            ∫ _ω in G0, (2 * (nB : ℝ) * epsSD hTied N T nB hMag.pMin n0) ∂μ := by
          refine setIntegral_mono_on hIntCommit.integrableOn (integrable_const _).integrableOn
            hmG0 hGoodBound
        rw [setIntegral_const, smul_eq_mul] at hSetLe
        have hProbLe1 : μ.real G0 ≤ 1 := measureReal_le_one
        have hMulLe : μ.real G0 * (2 * (nB : ℝ) * epsSD hTied N T nB hMag.pMin n0) ≤
            1 * (2 * (nB : ℝ) * epsSD hTied N T nB hMag.pMin n0) :=
          mul_le_mul_of_nonneg_right hProbLe1 (by positivity)
        linarith
      have hG0cInt : ∫ ω in G0ᶜ, diff ω ∂μ ≤ ΔMax / (T : ℝ) := by
        have hSetLe : ∫ ω in G0ᶜ, diff ω ∂μ ≤ ∫ _ω in G0ᶜ, ΔMax ∂μ := by
          refine setIntegral_mono_on hIntCommit.integrableOn (integrable_const _).integrableOn
            hmG0.compl fun ω _ ↦ ?_
          exact optValue_sub_netValue_le_maxSessionLoss hBNonneg
            (commitFile_isFeasibleFile hTied hB'Nonneg hB'Le N _ _)
        rw [setIntegral_const, smul_eq_mul] at hSetLe
        have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
        have h56Le : μ.real G0ᶜ ≤ 1 / (T : ℝ) := by
          refine hBadProb.trans ?_
          rw [show (1 : ℝ) / (T : ℝ) = 6 / (6 * (T : ℝ)) by field_simp [hTpos.ne']]
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
        have hMulLe : μ.real G0ᶜ * ΔMax ≤ (1 / (T : ℝ)) * ΔMax :=
          mul_le_mul_of_nonneg_right h56Le hDeltaNonneg
        linarith [show (1 / (T : ℝ)) * ΔMax = ΔMax / (T : ℝ) by ring]
      linarith
    have hCommitSum :
        ∑ u ∈ Finset.Ico T1 T,
            (optValue c w q κ B N - ∫ ω, netValue c w q κ (playedFile T u ω) ∂μ) ≤
          2 * (nB : ℝ) * (T : ℝ) * epsSD hTied N T nB hMag.pMin n0 + ΔMax := by
      have hTerm : ∀ u ∈ Finset.Ico T1 T,
          optValue c w q κ B N - ∫ ω, netValue c w q κ (playedFile T u ω) ∂μ ≤
            2 * (nB : ℝ) * epsSD hTied N T nB hMag.pMin n0 + ΔMax / (T : ℝ) := by
        intro u hu
        have huMem := Finset.mem_Ico.mp hu
        have hAeEq : ∀ᵐ ω ∂μ, playedFile T u ω = etcCommitFile hTied B' N n0 L T ω := by
          refine hSched.mono fun ω hω ↦ ?_
          rw [hω u huMem.2]
          exact etcScheduleFile_eq_commit hL hmPos
            (card_commitFile_le_maxFeasibleCard hTied hB'Nonneg N _ _) huMem.1
        have hIntEq : ∫ ω, netValue c w q κ (playedFile T u ω) ∂μ =
            ∫ ω, netValue c w q κ (etcCommitFile hTied B' N n0 L T ω) ∂μ :=
          integral_congr_ae (hAeEq.mono fun ω h ↦ by dsimp only; rw [h])
        have hIntDiff :
            optValue c w q κ B N -
                ∫ ω, netValue c w q κ (etcCommitFile hTied B' N n0 L T ω) ∂μ =
              ∫ ω, (optValue c w q κ B N -
                netValue c w q κ (etcCommitFile hTied B' N n0 L T ω)) ∂μ := by
          rw [integral_sub (integrable_const _) hIntNet]
          simp
        rw [hIntEq, hIntDiff]
        exact hCommitIntLe
      have hCardIco : (Finset.Ico T1 T).card ≤ T := by
        rw [Nat.card_Ico]; omega
      have hSumIco := Finset.sum_le_sum hTerm
      rw [Finset.sum_const, nsmul_eq_mul] at hSumIco
      have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
      have hNonneg : 0 ≤ 2 * (nB : ℝ) * epsSD hTied N T nB hMag.pMin n0 + ΔMax / (T : ℝ) := by
        positivity
      calc
        ∑ u ∈ Finset.Ico T1 T,
            (optValue c w q κ B N - ∫ ω, netValue c w q κ (playedFile T u ω) ∂μ)
            ≤ ((Finset.Ico T1 T).card : ℝ) *
                (2 * (nB : ℝ) * epsSD hTied N T nB hMag.pMin n0 + ΔMax / (T : ℝ)) := hSumIco
        _ ≤ (T : ℝ) * (2 * (nB : ℝ) * epsSD hTied N T nB hMag.pMin n0 + ΔMax / (T : ℝ)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCardIco) hNonneg
        _ = 2 * (nB : ℝ) * (T : ℝ) * epsSD hTied N T nB hMag.pMin n0 + ΔMax := by
            field_simp [hTpos.ne']
    rw [hSplit, etcLambdaTerm_def]
    linarith

end Papers.arxiv_2610_11007
