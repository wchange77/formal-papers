module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dor Tsur, Carol Xuan Long, Claudio Mayrink
   Verdun, Hsiang Hsu, Chen-Fu Chen, Haim Permuter, Sajani Vithana, Flavio P. Calmon,
   "HeavyWater and SimplexWater: Distortion-Free LLM Watermarks for Low-Entropy Next-Token
   Predictions", arXiv:2506.06409 (v1), https://arxiv.org/abs/2506.06409v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2506_06409.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Duality.Compact
public import TauCeti.MeasureTheory.OptimalTransport.Finite.Duality
public import TauCeti.Topology.Semicontinuity.GammaConvergence

/-!
# Optimal Transport Duality, Analytic Dual Properties, and Epi-Convergence

This module formalizes the optimal-transport duality and variational-analysis foundations used in
the proof of Theorem 3 (`thm:gumbel_as_ot`) of Tsur, Long, Mayrink Verdun, Hsu, Chen, Permuter,
Vithana, and Calmon, *"HeavyWater and SimplexWater: Distortion-Free LLM Watermarks for Low-Entropy
Next-Token Predictions"*, `arXiv:2506.06409v1`.

## Main declarations

- `kantorovich_duality_compact`, `kantorovich_duality_compact_couplings`: bridge between the
  paper's general Kantorovich duality statement and the canonical `TauCeti` carriers
  (`IsCoupling`, `transportCost`, `kantorovichDualValue`).
- `primalOTValue`, `dualFeasibleMax`, `dualObjMax`, `optimalBeta`, `empiricalDualObj`: finite
  primal maximization problem $C_{P,k}^*$, dual maximization constraints $\alpha_x + \beta_s \ge
  f(x, s)$, optimal $\beta_s = \max_{x'} [f(x', s) - \alpha_{x'}]$, and unconstrained empirical
  dual objective $f_k(\alpha)$.
- `exists_primal_dual_optimal`, `primalOTValue_eq_inf_empiricalDualObj`,
  `argmax_support_of_optimal_primal_dual`, `optimal_of_argmax_support`: strong finite Kantorovich
  duality and complementary slackness linking primal-optimal couplings to the argmax set of
  $f(x, s) - \alpha_x$.
- `empiricalDualObj_add_const`, `convexOn_empiricalDualObj`, `abs_empiricalDualObj_sub_le`,
  `lipschitzWith_empiricalDualObj`, `continuous_empiricalDualObj`: shift invariance, convexity,
  uniform $2$-Lipschitzness with respect to the $\ell_\infty$ norm, and continuity of
  `empiricalDualObj`.
- `IsEquiLowerSemicontinuous`, `tendstoGamma_of_tendsto_of_isEquiLowerSemicontinuous`,
  `isEquiLowerSemicontinuous_empiricalDualObj`: equi-lower semicontinuity, Salinetti–Wets
  Theorem 2 connecting pointwise convergence and epi-convergence (`TauCeti.TendstoGamma`), and
  equi-lower semicontinuity of empirical dual objectives.

## Source correspondence

- `appendix.tex` Section B.4 (`sec:appendix_proof_gumbel`, lines 447–530 and 550–612): Definition
  (Optimal Transport Problem), Theorem (Kantorovich Duality), Primal and Dual Formulations,
  Definitions (Epi-convergence, Equi-lower semicontinuity), Theorem `lemma:epi-convergence`
  (Salinetti–Wets Theorem 2), and the equi-lower semicontinuity lemma for empirical dual
  objectives.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2506_06409

open Filter MeasureTheory Topology TauCeti
open scoped BigOperators ENNReal NNReal

/-! ### General Kantorovich duality on compact spaces -/

section CompactDuality

/-- General Kantorovich duality for a continuous nonnegative cost on compact pseudometric spaces
(`appendix.tex:447-463`), connecting the paper's optimal transport problem and Kantorovich dual to
`TauCeti.transportCost` and `TauCeti.kantorovichDualValue`. -/
theorem kantorovich_duality_compact {X Y : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [PseudoMetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : X × Y → ℝ} (hc : Continuous c) (hc0 : ∀ z, 0 ≤ c z) :
    (transportCost (fun z ↦ ENNReal.ofReal (c z)) μ ν).toReal =
      sSup {r : ℝ | ∃ φ ψ, Continuous φ ∧ Continuous ψ ∧ (∀ x y, φ x + ψ y ≤ c (x, y)) ∧
        kantorovichDualValue μ ν φ ψ = r} :=
  TauCeti.toReal_transportCost_eq_sSup hc hc0

/-- Coupling-infimum form of general Kantorovich duality on compact spaces (`appendix.tex:447-463`),
expanding `TauCeti.transportCost` as an infimum over couplings `IsCoupling π μ ν`. -/
theorem kantorovich_duality_compact_couplings {X Y : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [PseudoMetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : X × Y → ℝ} (hc : Continuous c) (hc0 : ∀ z, 0 ≤ c z) :
    (⨅ (π : Measure (X × Y)) (_ : IsCoupling π μ ν), ∫⁻ z, ENNReal.ofReal (c z) ∂π).toReal =
      sSup {r : ℝ | ∃ φ ψ, Continuous φ ∧ Continuous ψ ∧ (∀ x y, φ x + ψ y ≤ c (x, y)) ∧
        kantorovichDualValue μ ν φ ψ = r} := by
  rw [← transportCost_def]
  exact kantorovich_duality_compact hc hc0

end CompactDuality

/-! ### Finite primal and dual optimal transport formulation -/

section FiniteDualDefs

variable {ι κ : Type*}

/-- Dual feasibility predicate for the maximization-form finite OT dual:
$\alpha_x + \beta_s \ge f(x, s)$ for all $x \in \mathcal{X}$ and $s \in \mathcal{S}$
(`appendix.tex:484`). -/
def dualFeasibleMax (f : ι → κ → ℝ) (α : ι → ℝ) (β : κ → ℝ) : Prop :=
  ∀ x s, f x s ≤ α x + β s

lemma dualFeasibleMax_def (f : ι → κ → ℝ) (α : ι → ℝ) (β : κ → ℝ) :
    dualFeasibleMax f α β = ∀ x s, f x s ≤ α x + β s := rfl

private lemma dualFeasibleMax_iff_neg (f : ι → κ → ℝ) (α : ι → ℝ) (β : κ → ℝ) :
    dualFeasibleMax f α β ↔ ∀ x s, (-α) x + (-β) s ≤ -f x s := by
  simp only [dualFeasibleMax_def, Pi.neg_apply]
  refine forall_congr' fun x ↦ forall_congr' fun s ↦ ?_
  constructor <;> intro h <;> linarith

variable [Fintype ι]

/-- Optimal choice of the second Kantorovich potential for fixed `α`:
$\beta_s(\alpha) = \max_{x'} [f(x', s) - \alpha_{x'}]$ (`appendix.tex:495`). -/
noncomputable def optimalBeta [Nonempty ι] (f : ι → κ → ℝ) (α : ι → ℝ) (s : κ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x s - α x)

lemma optimalBeta_def [Nonempty ι] (f : ι → κ → ℝ) (α : ι → ℝ) (s : κ) :
    optimalBeta f α s = Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x s - α x) := rfl

lemma dualFeasibleMax_optimalBeta [Nonempty ι] (f : ι → κ → ℝ) (α : ι → ℝ) :
    dualFeasibleMax f α (optimalBeta f α) := by
  intro x s
  have hle : f x s - α x ≤ optimalBeta f α s :=
    Finset.le_sup' (f := fun y ↦ f y s - α y) (Finset.mem_univ x)
  linarith

lemma optimalBeta_le_of_dualFeasibleMax [Nonempty ι] {f : ι → κ → ℝ} {α : ι → ℝ} {β : κ → ℝ}
    (hfeas : dualFeasibleMax f α β) (s : κ) :
    optimalBeta f α s ≤ β s := by
  rw [optimalBeta_def, Finset.sup'_le_iff]
  intro x _
  linarith [hfeas x s]

variable [Fintype κ]

/-- Dual objective for the maximization-form finite OT dual:
$\sum_x P_X(x) \alpha_x + \frac{1}{k} \sum_s \beta_s$ (`appendix.tex:481`). -/
noncomputable def dualObjMax (p : PMF ι) (α : ι → ℝ) (β : κ → ℝ) : ℝ :=
  ∑ x : ι, (p x).toReal * α x + ((Fintype.card κ : ℝ)⁻¹) * ∑ s : κ, β s

lemma dualObjMax_def (p : PMF ι) (α : ι → ℝ) (β : κ → ℝ) :
    dualObjMax p α β =
      ∑ x : ι, (p x).toReal * α x + ((Fintype.card κ : ℝ)⁻¹) * ∑ s : κ, β s := rfl

private lemma scoreExp_eq_neg_cost_neg (f : ι → κ → ℝ) {p : PMF ι} {q : PMF κ}
    (A : TransportMatrix p q) :
    scoreExp f A = -A.cost (fun z ↦ -f z.1 z.2) := by
  rw [scoreExp_def, TransportMatrix.cost_def, TransportMatrix.cost_def]
  simp [neg_mul]

/-- Unconstrained empirical dual objective after eliminating $\beta_s$:
$f_k(\alpha) = \sum_x P_X(x)\alpha_x + \frac{1}{k}\sum_s \max_{x'} [f(x', s) - \alpha_{x'}]$
(`appendix.tex:500`). -/
noncomputable def empiricalDualObj [Nonempty ι] (p : PMF ι) (f : ι → κ → ℝ) (α : ι → ℝ) : ℝ :=
  ∑ x : ι, (p x).toReal * α x +
    ((Fintype.card κ : ℝ)⁻¹) *
      ∑ s : κ, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x s - α x)

lemma empiricalDualObj_def [Nonempty ι] (p : PMF ι) (f : ι → κ → ℝ) (α : ι → ℝ) :
    empiricalDualObj p f α =
      ∑ x : ι, (p x).toReal * α x +
        ((Fintype.card κ : ℝ)⁻¹) *
          ∑ s : κ, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x s - α x) := rfl

lemma dualObjMax_optimalBeta [Nonempty ι] (p : PMF ι) (f : ι → κ → ℝ) (α : ι → ℝ) :
    dualObjMax p α (optimalBeta f α) = empiricalDualObj p f α := rfl

lemma empiricalDualObj_le_dualObjMax [Nonempty ι] (p : PMF ι) {f : ι → κ → ℝ} {α : ι → ℝ}
    {β : κ → ℝ} (hfeas : dualFeasibleMax f α β) :
    empiricalDualObj p f α ≤ dualObjMax p α β := by
  rw [← dualObjMax_optimalBeta, dualObjMax_def, dualObjMax_def]
  gcongr with s
  exact optimalBeta_le_of_dualFeasibleMax hfeas s

end FiniteDualDefs

section FinitePrimalDual

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]

/-- Primal optimal transport value
$C_{P,k}^* = \max_{P_{XS} \in \Pi(P_X, \mathrm{Unif}(\mathcal{S}))} \mathbb{E}_{P_{XS}}[f(X,S)]$
(`appendix.tex:471`). -/
noncomputable def primalOTValue (p : PMF ι) (f : ι → κ → ℝ) : ℝ :=
  sSup (Set.range fun A : TransportMatrix p (PMF.uniformFintype κ) ↦ scoreExp f A)

lemma primalOTValue_def (p : PMF ι) (f : ι → κ → ℝ) :
    primalOTValue p f =
      sSup (Set.range fun A : TransportMatrix p (PMF.uniformFintype κ) ↦ scoreExp f A) := rfl

/-- Attainment of the primal optimal transport value `primalOTValue p f`. -/
theorem exists_scoreExp_eq_primalOTValue (p : PMF ι) (f : ι → κ → ℝ) :
    ∃ A : TransportMatrix p (PMF.uniformFintype κ),
      scoreExp f A = primalOTValue p f ∧
      ∀ B : TransportMatrix p (PMF.uniformFintype κ), scoreExp f B ≤ scoreExp f A := by
  obtain ⟨A, hA⟩ := exists_optimal_coupling f p (PMF.uniformFintype κ)
  refine ⟨A, ?_, hA⟩
  rw [primalOTValue_def]
  symm
  refine IsGreatest.csSup_eq ⟨⟨A, rfl⟩, ?_⟩
  rintro _ ⟨B, rfl⟩
  exact hA B

lemma scoreExp_le_primalOTValue (p : PMF ι) (f : ι → κ → ℝ)
    (A : TransportMatrix p (PMF.uniformFintype κ)) :
    scoreExp f A ≤ primalOTValue p f := by
  obtain ⟨A₀, hA₀, hmax⟩ := exists_scoreExp_eq_primalOTValue p f
  rw [← hA₀]
  exact hmax A

/-- Relation between `primalOTValue` and `detectionGapAt`: they differ by the independent score
expectation $\mathbb{E}_{P_X P_S}[f(X, S)]$. -/
theorem primalOTValue_eq_detectionGapAt_add (p : PMF ι) (f : ι → κ → ℝ) :
    primalOTValue p f = detectionGapAt f p + indepScoreExp f p (PMF.uniformFintype κ) := by
  obtain ⟨A, hA, hAmax⟩ := exists_scoreExp_eq_primalOTValue p f
  obtain ⟨B, hB, hBmax⟩ := exists_couplingGap_eq_detectionGapAt f p
  have h1 : scoreExp f A - indepScoreExp f p (PMF.uniformFintype κ) ≤ couplingGap f B :=
    hBmax A
  have h2 : couplingGap f B ≤ scoreExp f A - indepScoreExp f p (PMF.uniformFintype κ) :=
    sub_le_sub_right (hAmax B) _
  linarith [hA, hB]

private lemma dualObjMax_eq_neg_finiteDualValue (p : PMF ι) (α : ι → ℝ) (β : κ → ℝ) :
    dualObjMax p α β = -finiteDualValue p (PMF.uniformFintype κ) (-α) (-β) := by
  rw [dualObjMax_def, finiteDualValue_def, Finset.mul_sum]
  have hcol :
      ∑ s : κ, ((PMF.uniformFintype κ) s).toReal * (-β) s =
        -(∑ s : κ, ((Fintype.card κ : ℝ)⁻¹) * β s) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Pi.neg_apply, PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    ring
  have hrow : ∑ x : ι, (p x).toReal * (-α) x = -(∑ x : ι, (p x).toReal * α x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [Pi.neg_apply]
  rw [hrow, hcol]
  ring

/-- Weak duality for the maximization-form finite OT dual: every feasible pair $(\alpha, \beta)$
upper-bounds every coupling's expected score. -/
theorem scoreExp_le_dualObjMax (p : PMF ι) (f : ι → κ → ℝ)
    (A : TransportMatrix p (PMF.uniformFintype κ)) {α : ι → ℝ} {β : κ → ℝ}
    (hfeas : dualFeasibleMax f α β) :
    scoreExp f A ≤ dualObjMax p α β := by
  rw [scoreExp_eq_neg_cost_neg, dualObjMax_eq_neg_finiteDualValue, neg_le_neg_iff]
  exact A.finiteDualValue_le_cost ((dualFeasibleMax_iff_neg f α β).mp hfeas)

variable [Nonempty ι]

/-- Weak duality for the unconstrained empirical dual objective: for every coupling `A` and
every potential `α`, `scoreExp f A ≤ empiricalDualObj p f α`. -/
theorem scoreExp_le_empiricalDualObj (p : PMF ι) (f : ι → κ → ℝ)
    (A : TransportMatrix p (PMF.uniformFintype κ)) (α : ι → ℝ) :
    scoreExp f A ≤ empiricalDualObj p f α := by
  rw [← dualObjMax_optimalBeta]
  exact scoreExp_le_dualObjMax p f A (dualFeasibleMax_optimalBeta f α)

/-- **Strong Finite Kantorovich Duality** (`appendix.tex:467-503`): both the primal coupling
problem and the unconstrained dual objective `empiricalDualObj` attain their optima, and their
optimal values coincide. -/
theorem exists_primal_dual_optimal (p : PMF ι) (f : ι → κ → ℝ) :
    ∃ (A : TransportMatrix p (PMF.uniformFintype κ)) (α : ι → ℝ),
      (∀ B : TransportMatrix p (PMF.uniformFintype κ), scoreExp f B ≤ scoreExp f A) ∧
      (∀ α' : ι → ℝ, empiricalDualObj p f α ≤ empiricalDualObj p f α') ∧
      scoreExp f A = empiricalDualObj p f α := by
  obtain ⟨A, φ, ψ, hA, hfeas, heq⟩ :=
    TauCeti.exists_cost_eq_finiteDualValue (fun z : ι × κ ↦ -f z.1 z.2) p (PMF.uniformFintype κ)
  let α : ι → ℝ := -φ
  let β : κ → ℝ := -ψ
  have hfeas' : dualFeasibleMax f α β := by
    rw [dualFeasibleMax_iff_neg]
    simpa [α, β] using hfeas
  have hscore_eq_dual : scoreExp f A = dualObjMax p α β := by
    rw [scoreExp_eq_neg_cost_neg, dualObjMax_eq_neg_finiteDualValue]
    simpa [α, β] using congrArg Neg.neg heq
  have hscore_eq_emp : scoreExp f A = empiricalDualObj p f α :=
    le_antisymm (scoreExp_le_empiricalDualObj p f A α)
      ((empiricalDualObj_le_dualObjMax p hfeas').trans_eq hscore_eq_dual.symm)
  refine ⟨A, α, fun B ↦ ?_, fun α' ↦ ?_, hscore_eq_emp⟩
  · rw [scoreExp_eq_neg_cost_neg, scoreExp_eq_neg_cost_neg, neg_le_neg_iff]
    exact hA B
  · rw [← hscore_eq_emp]
    exact scoreExp_le_empiricalDualObj p f A α'

/-- Strong duality in value form (`appendix.tex:471, 500`):
$C_{P,k}^* = \inf_\alpha f_k(\alpha)$. -/
theorem primalOTValue_eq_inf_empiricalDualObj (p : PMF ι) (f : ι → κ → ℝ) :
    primalOTValue p f = sInf (Set.range (empiricalDualObj p f)) := by
  obtain ⟨A, α, hAmax, hαmin, heq⟩ := exists_primal_dual_optimal p f
  have hprimal : primalOTValue p f = scoreExp f A := by
    rw [primalOTValue_def]
    refine IsGreatest.csSup_eq ⟨⟨A, rfl⟩, ?_⟩
    rintro _ ⟨B, rfl⟩
    exact hAmax B
  have hdual : sInf (Set.range (empiricalDualObj p f)) = empiricalDualObj p f α := by
    refine IsLeast.csInf_eq ⟨⟨α, rfl⟩, ?_⟩
    rintro _ ⟨α', rfl⟩
    exact hαmin α'
  rw [hprimal, hdual, heq]

/-- Complementary slackness equivalence for the unconstrained empirical dual: equality
`scoreExp f A = empiricalDualObj p f α` holds iff every nonzero entry `A x s` belongs to
$\arg\max_{x'} [f(x', s) - \alpha_{x'}]$. -/
theorem scoreExp_eq_empiricalDualObj_iff (p : PMF ι) (f : ι → κ → ℝ)
    (A : TransportMatrix p (PMF.uniformFintype κ)) (α : ι → ℝ) :
    scoreExp f A = empiricalDualObj p f α ↔
      ∀ x s, A x s ≠ 0 → ∀ x', f x' s - α x' ≤ f x s - α x := by
  have hfeas : ∀ x s, (-α) x + (-optimalBeta f α) s ≤ -f x s :=
    (dualFeasibleMax_iff_neg f α (optimalBeta f α)).mp (dualFeasibleMax_optimalBeta f α)
  have heq_iff :
      scoreExp f A = empiricalDualObj p f α ↔
        A.cost (fun z ↦ -f z.1 z.2) =
          finiteDualValue p (PMF.uniformFintype κ) (-α) (-optimalBeta f α) := by
    rw [scoreExp_eq_neg_cost_neg, ← dualObjMax_optimalBeta, dualObjMax_eq_neg_finiteDualValue,
      neg_inj]
  rw [heq_iff, A.cost_eq_finiteDualValue_iff hfeas]
  refine forall_congr' fun x ↦ forall_congr' fun s ↦ imp_congr_right fun _ ↦ ?_
  simp only [Pi.neg_apply]
  constructor
  · intro h x'
    have hle : f x' s - α x' ≤ optimalBeta f α s :=
      Finset.le_sup' (f := fun y ↦ f y s - α y) (Finset.mem_univ x')
    linarith
  · intro h
    have hge : optimalBeta f α s ≤ f x s - α x := by
      rw [optimalBeta_def, Finset.sup'_le_iff]
      exact fun x' _ ↦ h x'
    have hle : f x s - α x ≤ optimalBeta f α s :=
      Finset.le_sup' (f := fun y ↦ f y s - α y) (Finset.mem_univ x)
    linarith

/-- **Complementary slackness (necessity)** (`appendix.tex:436, 646`): if `A` is primal-optimal
and `α` minimizes `empiricalDualObj p f`, then every pair `(x, s)` in the support of `A` satisfies
$x \in \arg\max_{x'} [f(x', s) - \alpha_{x'}]$. -/
theorem argmax_support_of_optimal_primal_dual (p : PMF ι) (f : ι → κ → ℝ)
    {A : TransportMatrix p (PMF.uniformFintype κ)} {α : ι → ℝ}
    (hA : ∀ B : TransportMatrix p (PMF.uniformFintype κ), scoreExp f B ≤ scoreExp f A)
    (hα : ∀ α' : ι → ℝ, empiricalDualObj p f α ≤ empiricalDualObj p f α') :
    ∀ x s, A x s ≠ 0 → ∀ x', f x' s - α x' ≤ f x s - α x := by
  obtain ⟨A₀, α₀, -, -, heq₀⟩ := exists_primal_dual_optimal p f
  have hle1 : empiricalDualObj p f α ≤ empiricalDualObj p f α₀ := hα α₀
  have hle2 : scoreExp f A₀ ≤ scoreExp f A := hA A₀
  have hle3 : scoreExp f A ≤ empiricalDualObj p f α := scoreExp_le_empiricalDualObj p f A α
  have heq : scoreExp f A = empiricalDualObj p f α := by linarith
  exact (scoreExp_eq_empiricalDualObj_iff p f A α).mp heq

/-- **Complementary slackness (sufficiency)**: if every pair `(x, s)` in the support of a coupling
`A` achieves $\max_{x'} [f(x', s) - \alpha_{x'}]$, then `A` is primal-optimal and `α` minimizes
`empiricalDualObj p f`. -/
theorem optimal_of_argmax_support (p : PMF ι) (f : ι → κ → ℝ)
    {A : TransportMatrix p (PMF.uniformFintype κ)} {α : ι → ℝ}
    (hsupp : ∀ x s, A x s ≠ 0 → ∀ x', f x' s - α x' ≤ f x s - α x) :
    (∀ B : TransportMatrix p (PMF.uniformFintype κ), scoreExp f B ≤ scoreExp f A) ∧
      (∀ α' : ι → ℝ, empiricalDualObj p f α ≤ empiricalDualObj p f α') := by
  have heq : scoreExp f A = empiricalDualObj p f α :=
    (scoreExp_eq_empiricalDualObj_iff p f A α).mpr hsupp
  refine ⟨fun B ↦ ?_, fun α' ↦ ?_⟩
  · rw [heq]
    exact scoreExp_le_empiricalDualObj p f B α
  · rw [← heq]
    exact scoreExp_le_empiricalDualObj p f A α'

end FinitePrimalDual

/-! ### Analytic properties of the empirical dual objective -/

section AnalyticProperties

variable {ι : Type*}

/-- Pointwise stability of `Finset.sup'`: if `|g x - h x| ≤ M` on a nonempty finset `t`, then
`|t.sup' ht g - t.sup' ht h| ≤ M`. -/
lemma abs_sup'_sub_sup'_le {t : Finset ι} (ht : t.Nonempty) {g h : ι → ℝ} {M : ℝ}
    (hM : ∀ x ∈ t, |g x - h x| ≤ M) :
    |t.sup' ht g - t.sup' ht h| ≤ M := by
  rw [abs_le]
  constructor
  · have hle : t.sup' ht h ≤ t.sup' ht g + M := by
      rw [Finset.sup'_le_iff]
      intro x hx
      have h1 : g x ≤ t.sup' ht g := Finset.le_sup' g hx
      have h2 := (abs_le.mp (hM x hx)).1
      linarith
    linarith
  · have hle : t.sup' ht g ≤ t.sup' ht h + M := by
      rw [Finset.sup'_le_iff]
      intro x hx
      have h1 : h x ≤ t.sup' ht h := Finset.le_sup' h hx
      have h2 := (abs_le.mp (hM x hx)).2
      linarith
    linarith

/-- Shifting every value of a function by `-c` shifts its finite maximum by `-c`. -/
lemma sup'_sub_const {t : Finset ι} (ht : t.Nonempty) (g : ι → ℝ) (c : ℝ) :
    t.sup' ht (fun x ↦ g x - c) = t.sup' ht g - c := by
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    exact fun x hx ↦ sub_le_sub_right (Finset.le_sup' g hx) c
  · rw [sub_le_iff_le_add, Finset.sup'_le_iff]
    intro x hx
    have hle : g x - c ≤ t.sup' ht (fun y ↦ g y - c) :=
      Finset.le_sup' (f := fun y ↦ g y - c) hx
    linarith

/-- Convexity of the finite maximum `α ↦ sup'_x (v x - α x)`. -/
lemma sup'_sub_convex_ineq {t : Finset ι} (ht : t.Nonempty) (v α β : ι → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    t.sup' ht (fun x ↦ v x - (a * α x + b * β x)) ≤
      a * t.sup' ht (fun x ↦ v x - α x) + b * t.sup' ht (fun x ↦ v x - β x) := by
  rw [Finset.sup'_le_iff]
  intro x hx
  have h1 : v x - α x ≤ t.sup' ht (fun y ↦ v y - α y) :=
    Finset.le_sup' (f := fun y ↦ v y - α y) hx
  have h2 : v x - β x ≤ t.sup' ht (fun y ↦ v y - β y) :=
    Finset.le_sup' (f := fun y ↦ v y - β y) hx
  have hsplit : v x - (a * α x + b * β x) = a * (v x - α x) + b * (v x - β x) := by
    calc
      v x - (a * α x + b * β x) = (a + b) * v x - (a * α x + b * β x) := by rw [hab, one_mul]
      _ = a * (v x - α x) + b * (v x - β x) := by ring
  rw [hsplit]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

variable {κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]

/-- Additive shift invariance of `empiricalDualObj`: adding a constant `c` to every coordinate of
`α` leaves `empiricalDualObj p f α` unchanged. -/
theorem empiricalDualObj_add_const (p : PMF ι) (f : ι → κ → ℝ) (α : ι → ℝ) (c : ℝ) :
    empiricalDualObj p f (fun x ↦ α x + c) = empiricalDualObj p f α := by
  rw [empiricalDualObj_def, empiricalDualObj_def]
  have hlin : ∑ x : ι, (p x).toReal * (α x + c) = (∑ x : ι, (p x).toReal * α x) + c := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]
  have hsup : ∀ s : κ,
      Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x s - (α x + c)) =
        Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x s - α x) - c := fun s ↦ by
    have hfun : (fun x ↦ f x s - (α x + c)) = fun x ↦ (f x s - α x) - c := by
      funext x
      ring
    rw [hfun, sup'_sub_const]
  have hcard : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [hlin, hsup, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_sub, inv_mul_cancel_left₀ hcard]
  ring

/-- Global convexity of the empirical dual objective (`appendix.tex:550-560`). -/
theorem convexOn_empiricalDualObj (p : PMF ι) (f : ι → κ → ℝ) :
    ConvexOn ℝ Set.univ (empiricalDualObj p f) := by
  refine ⟨convex_univ, fun α _ β _ a b ha hb hab ↦ ?_⟩
  simp only [empiricalDualObj_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hlin :
      ∑ x : ι, (p x).toReal * (a * α x + b * β x) =
        a * (∑ x : ι, (p x).toReal * α x) + b * (∑ x : ι, (p x).toReal * β x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  have hsum :
      ∑ s : κ, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x s - (a * α x + b * β x)) ≤
        a * (∑ s : κ, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x s - α x)) +
          b * (∑ s : κ, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x s - β x)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun s _ ↦ sup'_sub_convex_ineq Finset.univ_nonempty (fun x ↦ f x s)
      α β ha hb hab
  have havg :
      ((Fintype.card κ : ℝ)⁻¹) *
          ∑ s : κ, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x s - (a * α x + b * β x)) ≤
        a * (((Fintype.card κ : ℝ)⁻¹) *
            ∑ s : κ, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x s - α x)) +
          b * (((Fintype.card κ : ℝ)⁻¹) *
            ∑ s : κ, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x s - β x)) := by
    calc
      ((Fintype.card κ : ℝ)⁻¹) *
          ∑ s : κ, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x s - (a * α x + b * β x))
        ≤ ((Fintype.card κ : ℝ)⁻¹) *
            (a * (∑ s : κ, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x s - α x)) +
              b * (∑ s : κ, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x s - β x))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by ring
  linarith

/-- Uniform $2$-Lipschitz bound for `empiricalDualObj` with respect to the $\ell_\infty$ norm on
`ι → ℝ` (`appendix.tex:579-612`). -/
theorem abs_empiricalDualObj_sub_le (p : PMF ι) (f : ι → κ → ℝ) (α β : ι → ℝ) :
    |empiricalDualObj p f α - empiricalDualObj p f β| ≤ 2 * ‖α - β‖ := by
  have hcoord : ∀ x : ι, |α x - β x| ≤ ‖α - β‖ := fun x ↦ by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (α - β) x
  have hlin :
      |(∑ x : ι, (p x).toReal * α x) - (∑ x : ι, (p x).toReal * β x)| ≤ ‖α - β‖ := by
    calc
      |(∑ x : ι, (p x).toReal * α x) - (∑ x : ι, (p x).toReal * β x)|
        = |∑ x : ι, (p x).toReal * (α x - β x)| := by
            rw [← Finset.sum_sub_distrib]
            congr 1
            exact Finset.sum_congr rfl fun x _ ↦ by ring
      _ ≤ ∑ x : ι, |(p x).toReal * (α x - β x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : ι, (p x).toReal * ‖α - β‖ := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left (hcoord x) ENNReal.toReal_nonneg
      _ = ‖α - β‖ := by rw [← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]
  have hsup : ∀ s : κ,
      |Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x s - α x) -
        Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x s - β x)| ≤ ‖α - β‖ := fun s ↦ by
    refine abs_sup'_sub_sup'_le Finset.univ_nonempty fun x _ ↦ ?_
    have hdiff : (f x s - α x) - (f x s - β x) = -(α x - β x) := by ring
    rw [hdiff, abs_neg]
    exact hcoord x
  have hcard : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have havg :
      |((Fintype.card κ : ℝ)⁻¹) *
            ∑ s : κ, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x s - α x) -
          ((Fintype.card κ : ℝ)⁻¹) *
            ∑ s : κ, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x s - β x)| ≤
        ‖α - β‖ := by
    calc
      |((Fintype.card κ : ℝ)⁻¹) *
            ∑ s : κ, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x s - α x) -
          ((Fintype.card κ : ℝ)⁻¹) *
            ∑ s : κ, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x s - β x)|
        = ((Fintype.card κ : ℝ)⁻¹) *
            |∑ s : κ, (Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x s - α x) -
              Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x s - β x))| := by
            rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ ((Fintype.card κ : ℝ)⁻¹) *
            ∑ s : κ, |Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x s - α x) -
              Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x s - β x)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ ((Fintype.card κ : ℝ)⁻¹) * ∑ _s : κ, ‖α - β‖ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ hsup s) (by positivity)
      _ = ‖α - β‖ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard]
  have hdecomp :
      empiricalDualObj p f α - empiricalDualObj p f β =
        ((∑ x : ι, (p x).toReal * α x) - (∑ x : ι, (p x).toReal * β x)) +
          (((Fintype.card κ : ℝ)⁻¹) *
              ∑ s : κ, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x s - α x) -
            ((Fintype.card κ : ℝ)⁻¹) *
              ∑ s : κ, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x s - β x)) := by
    rw [empiricalDualObj_def, empiricalDualObj_def]
    ring
  rw [hdecomp]
  calc
    _ ≤ |(∑ x : ι, (p x).toReal * α x) - (∑ x : ι, (p x).toReal * β x)| +
          |((Fintype.card κ : ℝ)⁻¹) *
              ∑ s : κ, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x s - α x) -
            ((Fintype.card κ : ℝ)⁻¹) *
              ∑ s : κ, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x s - β x)| :=
        abs_add_le _ _
    _ ≤ ‖α - β‖ + ‖α - β‖ := add_le_add hlin havg
    _ = 2 * ‖α - β‖ := by ring

/-- `empiricalDualObj p f` is $2$-Lipschitz on `ι → ℝ`. -/
theorem lipschitzWith_empiricalDualObj (p : PMF ι) (f : ι → κ → ℝ) :
    LipschitzWith 2 (empiricalDualObj p f) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro α β
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_ofNat]
  exact abs_empiricalDualObj_sub_le p f α β

/-- Continuity of `empiricalDualObj p f` (`appendix.tex:550-560`). -/
theorem continuous_empiricalDualObj (p : PMF ι) (f : ι → κ → ℝ) :
    Continuous (empiricalDualObj p f) :=
  (lipschitzWith_empiricalDualObj p f).continuous

end AnalyticProperties

/-! ### Epi-convergence and equi-lower semicontinuity -/

section EpiConvergence

/-- Equi-lower semicontinuity of a sequence of real-valued functionals `F : ℕ → X → ℝ`
(`appendix.tex:517-523`): for every `x` and `ε > 0`, there is a neighborhood `V ∈ 𝓝 x` on which
`F k x - ε < F k y` simultaneously for all `k : ℕ` and `y ∈ V`. -/
def IsEquiLowerSemicontinuous {X : Type*} [TopologicalSpace X] (F : ℕ → X → ℝ) : Prop :=
  ∀ x : X, ∀ ε > 0, ∃ V ∈ 𝓝 x, ∀ k : ℕ, ∀ y ∈ V, F k x - ε < F k y

lemma isEquiLowerSemicontinuous_def {X : Type*} [TopologicalSpace X] (F : ℕ → X → ℝ) :
    IsEquiLowerSemicontinuous F =
      ∀ x : X, ∀ ε > 0, ∃ V ∈ 𝓝 x, ∀ k : ℕ, ∀ y ∈ V, F k x - ε < F k y := rfl

/-- Equivalent infimum formulation of equi-lower semicontinuity matching `appendix.tex:520`:
$\inf_{y \in V} F_k(y) > F_k(x) - \varepsilon$ for all $k$ (with `BddBelow` guarding totalized
`Real.sInf`). -/
theorem isEquiLowerSemicontinuous_iff_sInf {X : Type*} [TopologicalSpace X] (F : ℕ → X → ℝ) :
    IsEquiLowerSemicontinuous F ↔
      ∀ x : X, ∀ ε > 0, ∃ V ∈ 𝓝 x, ∀ k : ℕ, BddBelow (F k '' V) ∧ F k x - ε < sInf (F k '' V) := by
  constructor
  · intro h x ε hε
    obtain ⟨V, hV, hF⟩ := h x (ε / 2) (half_pos hε)
    refine ⟨V, hV, fun k ↦ ?_⟩
    have hne : (F k '' V).Nonempty := ⟨F k x, x, mem_of_mem_nhds hV, rfl⟩
    have hbdd : BddBelow (F k '' V) := by
      refine ⟨F k x - ε / 2, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact (hF k y hy).le
    have hle : F k x - ε / 2 ≤ sInf (F k '' V) := by
      refine le_csInf hne ?_
      rintro _ ⟨y, hy, rfl⟩
      exact (hF k y hy).le
    exact ⟨hbdd, by linarith⟩
  · intro h x ε hε
    obtain ⟨V, hV, hF⟩ := h x ε hε
    exact ⟨V, hV, fun k y hy ↦ (hF k).2.trans_le (csInf_le (hF k).1 ⟨y, hy, rfl⟩)⟩

/-- Forward implication from `IsEquiLowerSemicontinuous` to the neighborhood infimum lower bound
`F k x - ε ≤ sInf (F k '' V)`. -/
theorem IsEquiLowerSemicontinuous.exists_nhds_le_sInf {X : Type*} [TopologicalSpace X]
    {F : ℕ → X → ℝ} (h : IsEquiLowerSemicontinuous F) (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ 𝓝 x, ∀ k : ℕ, F k x - ε ≤ sInf (F k '' V) := by
  obtain ⟨V, hV, hF⟩ := (isEquiLowerSemicontinuous_iff_sInf F).mp h x ε hε
  exact ⟨V, hV, fun k ↦ (hF k).2.le⟩

/-- **Salinetti–Wets Theorem 2** (`lemma:epi-convergence`, `appendix.tex:527-530`): if
`F : ℕ → X → ℝ` is equi-lower semicontinuous and converges pointwise to `f : X → ℝ`, then `F`
epi-converges (`TauCeti.TendstoGamma`) to `f` in `EReal`. -/
theorem tendstoGamma_of_tendsto_of_isEquiLowerSemicontinuous {X : Type*} [TopologicalSpace X]
    {F : ℕ → X → ℝ} {f : X → ℝ}
    (hEqui : IsEquiLowerSemicontinuous F)
    (hPt : ∀ x : X, Tendsto (fun k ↦ F k x) atTop (𝓝 (f x))) :
    TendstoGamma (fun k x ↦ (F k x : EReal)) (fun x ↦ (f x : EReal)) where
  le_liminf x u hu := by
    by_contra hlt
    push Not at hlt
    obtain ⟨c, hlc, hcf⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    have hcf' : c < f x := EReal.coe_lt_coe_iff.mp hcf
    set ε : ℝ := (f x - c) / 2 with hε_def
    have hε : 0 < ε := half_pos (sub_pos.mpr hcf')
    obtain ⟨V, hV, hFV⟩ := hEqui x ε hε
    have huV : ∀ᶠ k in atTop, u k ∈ V := hu.eventually hV
    have hFx : ∀ᶠ k in atTop, f x - ε < F k x :=
      (hPt x).eventually (Ioi_mem_nhds (by linarith))
    have hge : ∀ᶠ k in atTop, (c : EReal) ≤ (F k (u k) : EReal) := by
      filter_upwards [huV, hFx] with k hkV hkFx
      have h1 : F k x - ε < F k (u k) := hFV k (u k) hkV
      have h2 : c < F k (u k) := by linarith [hε_def]
      exact EReal.coe_le_coe_iff.mpr h2.le
    have hc_le : (c : EReal) ≤ liminf (fun k ↦ (F k (u k) : EReal)) atTop :=
      le_liminf_of_le (by isBoundedDefault) hge
    exact not_le_of_gt hlc hc_le
  exists_tendsto_limsup_le x := by
    refine ⟨fun _ ↦ x, tendsto_const_nhds, ?_⟩
    have hlim : Tendsto (fun k ↦ (F k x : EReal)) atTop (𝓝 (f x : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp (hPt x)
    exact hlim.limsup_eq.le

/-- Any uniformly Lipschitz sequence of real-valued functions on a pseudometric space is
equi-lower semicontinuous. -/
theorem isEquiLowerSemicontinuous_of_uniform_lipschitz {X : Type*} [PseudoMetricSpace X]
    {F : ℕ → X → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ k x y, |F k x - F k y| ≤ L * dist x y) :
    IsEquiLowerSemicontinuous F := by
  intro x ε hε
  refine ⟨Metric.ball x (ε / (L + 1)), Metric.ball_mem_nhds x (div_pos hε (by linarith)),
    fun k y hy ↦ ?_⟩
  have hdist : dist x y < ε / (L + 1) := by
    rw [dist_comm]
    exact Metric.mem_ball.mp hy
  have hbound : |F k x - F k y| < ε := by
    have h1 : L * dist x y ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hdist.le hL
    have h2 : L * (ε / (L + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    exact (hLip k x y).trans_lt (h1.trans_lt h2)
  linarith [(abs_lt.mp hbound).2]

/-- Equi-lower semicontinuity passes to continuous precompositions (for instance, restricting to
the normalized potential hyperplane). -/
lemma isEquiLowerSemicontinuous_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F : ℕ → Y → ℝ} {g : X → Y} (hF : IsEquiLowerSemicontinuous F) (hg : Continuous g) :
    IsEquiLowerSemicontinuous (fun k x ↦ F k (g x)) := by
  intro x ε hε
  obtain ⟨V, hV, hFV⟩ := hF (g x) ε hε
  exact ⟨g ⁻¹' V, hg.continuousAt.preimage_mem_nhds hV, fun k y hy ↦ hFV k (g y) hy⟩

/-- **Equi-lower semicontinuity of empirical dual objectives** (`appendix.tex:574-612`): any
sequence of empirical dual objectives `k ↦ empiricalDualObj p (f k)` (even with varying sample
index types `κ k` and without boundedness assumptions on `f k`) is uniformly $2$-Lipschitz and
therefore equi-lower semicontinuous. -/
theorem isEquiLowerSemicontinuous_empiricalDualObj {ι : Type*} [Fintype ι] [Nonempty ι]
    {κ : ℕ → Type*} [∀ k, Fintype (κ k)] [∀ k, Nonempty (κ k)]
    (p : PMF ι) (f : ∀ k, ι → κ k → ℝ) :
    IsEquiLowerSemicontinuous (fun k α ↦ empiricalDualObj p (f k) α) := by
  refine isEquiLowerSemicontinuous_of_uniform_lipschitz (L := 2) (by norm_num) fun k α β ↦ ?_
  simpa only [dist_eq_norm] using abs_empiricalDualObj_sub_le p (f k) α β

end EpiConvergence

end Papers.arxiv_2506_06409
