module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ioannis Mavrothalassitis, Stratis Skoulakis, Leello Tadesse Dadi, and Volkan Cevher,
"Efficient Continual Finite-Sum Minimization", arXiv:2406.04731 (v1),
https://arxiv.org/abs/2406.04731v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2406_04731.CsvrgEstimator
public import Papers.arxiv_2406_04731.LowerBound
public import Papers.arxiv_2406_04731.SparseSgd

/-!
# First-Order Method Realizations of `CSVRG`, `SGD-sparse`, and General-Initialization Lower Bounds

Connects the algorithmic recursions `csvrgOutput` and `sparseSgdOutput` to the formal continual
first-order method carrier `FirstOrderMethod`, its validity predicate `IsFirstOrderMethodOn`, and
the linear-span naturality class `IsNaturalFirstOrderMethod` from `arXiv:2406.04731v1`, and lifts
the oracle-complexity impossibility theorems to method families parameterized by arbitrary feasible
initial points.

1. **`CSVRG` as a `FirstOrderMethod`**: `csvrgFirstOrderMethod` packages Stage-`1` projected
   gradient descent (plus its end-of-stage cached gradient query) and Stage-`i` (`2 ≤ i ≤ n`)
   pre-`FUM` snapshot recomputation, `T i` three-oracle `FUM` inner steps, and post-`FUM`
   control-variate maintenance into `FirstOrderMethod (CsvrgSampleSpace n T) H n`, with exact
   first-order oracle complexity `(stageOneGdSteps μ L G ε + 1) +
   ∑ i ∈ Finset.Icc 2 n, (3 * T i + csvrgSnapshotFOs α i)` (`foComplexity_csvrgFirstOrderMethod`)
   and causal first-order validity `IsFirstOrderMethodOn`
   (`isFirstOrderMethodOn_csvrgFirstOrderMethod`).
2. **`SGD-sparse` as a randomized natural first-order method**: `sparseSgdFirstOrderMethod`
   packages multi-stage `SGD-sparse` into
   `FirstOrderMethod (SparseSgdSampleSpace n (fun _ ↦ K)) H n` satisfying
   `IsNaturalFirstOrderMethod` (`isNaturalFirstOrderMethod_sparseSgdFirstOrderMethod`), exact
   oracle count `sparseSgdTotalFOs` (`foComplexity_sparseSgdFirstOrderMethod`), and the
   existential continual-minimization guarantee (`exists_sparseSgd_naturalFirstOrderMethod`,
   `exists_uniform_sparseSgd_naturalFirstOrderMethod`).
3. **General-initialization impossibility corollaries**: lifts
   `not_exists_natural_subquadratic_log`, `not_exists_natural_linear_subfourth_power`, and
   `impossibility_natural_first_order` to method families `A n ε x₀` defined for every
   `x₀ ∈ unitHypercube 2` (`not_exists_natural_subquadratic_log_of_forall_init`,
   `not_exists_natural_linear_subfourth_power_of_forall_init`,
   `impossibility_natural_first_order_of_forall_init`).

## Main declarations

* **`CSVRG` realization**:
  `csvrgFirstOrderMethod`, `csvrgFirstOrderMethod_initPoint`,
  `csvrgFirstOrderMethod_output`,
  `stageFoComplexity_csvrgFirstOrderMethod_one`,
  `stageFoComplexity_csvrgFirstOrderMethod_of_two_le`,
  `foComplexity_csvrgFirstOrderMethod`,
  `isFirstOrderMethodOn_csvrgFirstOrderMethod`,
  `isFirstOrderMethodOn_csvrgFirstOrderMethod_of_components`.
* **`SGD-sparse` natural realization**:
  `sparseSgdFirstOrderMethod`, `sparseSgdFirstOrderMethod_initPoint`,
  `sparseSgdFirstOrderMethod_output`,
  `foComplexity_sparseSgdFirstOrderMethod`,
  `isNaturalFirstOrderMethod_sparseSgdFirstOrderMethod`,
  `exists_uniform_sparseSgd_naturalFirstOrderMethod`,
  `exists_sparseSgd_naturalFirstOrderMethod`.
* **General-initialization lower bounds**:
  `not_exists_natural_subquadratic_log_of_forall_init`,
  `not_exists_natural_linear_subfourth_power_of_forall_init`,
  `impossibility_natural_first_order_of_forall_init`.

## Source correspondence

Read against compiled files in `arXiv:2406.04731v1`:

* `sections_updated/prelims.tex` (`\label{thm:1}`, Remark 3, lines 23–93):
  `csvrgFirstOrderMethod`, `foComplexity_csvrgFirstOrderMethod`,
  `isFirstOrderMethodOn_csvrgFirstOrderMethod`,
  `sparseSgdFirstOrderMethod`, `foComplexity_sparseSgdFirstOrderMethod`,
  `isNaturalFirstOrderMethod_sparseSgdFirstOrderMethod`,
  `exists_sparseSgd_naturalFirstOrderMethod`,
  `not_exists_natural_subquadratic_log_of_forall_init`,
  `not_exists_natural_linear_subfourth_power_of_forall_init`,
  `impossibility_natural_first_order_of_forall_init`.
* `sections_updated/Algorithm.tex` and
  `appendix_updated/OmittedProofs.tex` (`\label{app:complex}`, lines 1–28):
  `stageFoComplexity_csvrgFirstOrderMethod_one`,
  `stageFoComplexity_csvrgFirstOrderMethod_of_two_le`,
  `foComplexity_csvrgFirstOrderMethod`.
* `appendix_updated/LowAccuracyRegime.tex`:
  `sparseSgdFirstOrderMethod`,
  `exists_uniform_sparseSgd_naturalFirstOrderMethod`,
  `exists_sparseSgd_naturalFirstOrderMethod`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2406_04731

open Optimization

/-! ### `CSVRG` as a continual first-order method -/

section CsvrgRealization
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Realization of `CSVRG` from initial point `x₀ : H` as an `n`-stage `FirstOrderMethod` over
`CsvrgSampleSpace n T`: stage `1` runs `stageOneGdSteps μ L G ε` projected gradient steps on `f₁`
followed by one cached gradient evaluation at `xHat₁`; each stage `2 ≤ i ≤ n` executes pre-`FUM`
snapshot recomputation (round `1`), `T i` three-oracle `FUM` steps (rounds `2` through `T i + 1`),
and post-`FUM` control-variate update (round `T i + 2`). -/
noncomputable def csvrgFirstOrderMethod {n : ℕ} (D : Set H) (μ L G ε α : ℝ) (T : ℕ → ℕ)
    (x₀ : H) : FirstOrderMethod (CsvrgSampleSpace n T) H n where
  initPoint := fun _ ↦ x₀
  numRounds := fun i ↦
    if i = 1 then stageOneGdSteps μ L G ε + 1
    else if 2 ≤ i then T i + 2
    else 0
  roundBudget := fun i t ↦
    if i = 1 then
      if 1 ≤ t ∧ t ≤ stageOneGdSteps μ L G ε + 1 then 1 else 0
    else if 2 ≤ i then
      if t = 1 then
        if csvrgTrigger α (csvrgPrevBefore α i) i then i - 1 else 0
      else if 2 ≤ t ∧ t ≤ T i + 1 then 3
      else if t = T i + 2 then
        if csvrgTrigger α (csvrgPrevBefore α i) i then i else 1
      else 0
    else 0
  queries := fun g i t ω ↦ by
    classical
    exact
      if i = 1 then
        if hn : 0 < n then
          let gdIter := fun k ↦
            ((fun x ↦ metricProj D (x - (1 / L) • g ⟨0, hn⟩ x))^[k]) x₀
          if 1 ≤ t ∧ t ≤ stageOneGdSteps μ L G ε then
            {(gdIter (t - 1), ⟨0, hn⟩)}
          else if t = stageOneGdSteps μ L G ε + 1 then
            {(gdIter (stageOneGdSteps μ L G ε), ⟨0, hn⟩)}
          else ∅
        else ∅
      else if hi : 2 ≤ i ∧ i ≤ n then
        if t = 1 then
          if csvrgTrigger α (csvrgPrevBefore α i) i then
            (Finset.univ : Finset (Fin (i - 1))).image fun k ↦
              (csvrgOutput D g μ L G ε α T x₀ (i - 1) ω, ⟨k.1, by omega⟩)
          else ∅
        else if 2 ≤ t ∧ t ≤ T i + 1 then
          let s := t - 2
          let u := csvrgRoundSample ω i s % (i - 1)
          have hu : u < n := by
            have := Nat.mod_lt (csvrgRoundSample ω i s) (by omega : 0 < i - 1)
            omega
          {(csvrgRoundIter D g μ L G ε α T x₀ i s ω, ⟨u, hu⟩),
            (csvrgOutput D g μ L G ε α T x₀ (csvrgFumPrev α i) ω, ⟨u, hu⟩),
            (csvrgRoundIter D g μ L G ε α T x₀ i s ω, ⟨i - 1, by omega⟩)}
        else if t = T i + 2 then
          if csvrgTrigger α (csvrgPrevBefore α i) i then
            (Finset.univ : Finset (Fin i)).image fun k ↦
              (csvrgOutput D g μ L G ε α T x₀ i ω, ⟨k.1, by omega⟩)
          else
            {(csvrgOutput D g μ L G ε α T x₀ (csvrgFumPrev α i) ω, ⟨i - 1, by omega⟩)}
        else ∅
      else ∅
  iterates := fun g i t ω ↦
    if i = 1 then
      if hn : 0 < n then
        let gdIter := fun k ↦
          ((fun x ↦ metricProj D (x - (1 / L) • g ⟨0, hn⟩ x))^[k]) x₀
        if 1 ≤ t ∧ t ≤ stageOneGdSteps μ L G ε then gdIter t
        else if t = stageOneGdSteps μ L G ε + 1 then gdIter (stageOneGdSteps μ L G ε)
        else x₀
      else x₀
    else if 2 ≤ i ∧ i ≤ n then
      if t = 1 then csvrgOutput D g μ L G ε α T x₀ (i - 1) ω
      else if 2 ≤ t ∧ t ≤ T i + 1 then
        let s := t - 2
        csvrgRoundIter D g μ L G ε α T x₀ i (s + 1) ω
      else if t = T i + 2 then
        csvrgOutput D g μ L G ε α T x₀ i ω
      else x₀
    else x₀
  output := fun g i ω ↦ csvrgOutput D g μ L G ε α T x₀ i ω

@[simp, grind =]
theorem csvrgFirstOrderMethod_initPoint {n : ℕ} (D : Set H) (μ L G ε α : ℝ) (T : ℕ → ℕ)
    (x₀ : H) (ω : CsvrgSampleSpace n T) :
    (csvrgFirstOrderMethod D μ L G ε α T x₀).initPoint ω = x₀ := by rfl

/-- Stage-`i` output of `csvrgFirstOrderMethod` coincides definitionally with `csvrgOutput`. -/
@[simp, grind =]
theorem csvrgFirstOrderMethod_output {n : ℕ} (D : Set H) (μ L G ε α : ℝ) (T : ℕ → ℕ)
    (x₀ : H) (g : Fin n → H → H) (i : ℕ) (ω : CsvrgSampleSpace n T) :
    (csvrgFirstOrderMethod D μ L G ε α T x₀).output g i ω =
      csvrgOutput D g μ L G ε α T x₀ i ω := by rfl

/-- Stage-`1` first-order oracle complexity of `csvrgFirstOrderMethod` equals
`stageOneGdSteps μ L G ε + 1`. -/
@[simp, grind =]
theorem stageFoComplexity_csvrgFirstOrderMethod_one {n : ℕ} (D : Set H) (μ L G ε α : ℝ)
    (T : ℕ → ℕ) (x₀ : H) :
    (csvrgFirstOrderMethod (n := n) D μ L G ε α T x₀).stageFoComplexity 1 =
      stageOneGdSteps μ L G ε + 1 := by
  rw [FirstOrderMethod.stageFoComplexity_def]
  have hnum : (csvrgFirstOrderMethod (n := n) D μ L G ε α T x₀).numRounds 1 =
      stageOneGdSteps μ L G ε + 1 := by simp [csvrgFirstOrderMethod]
  rw [hnum]
  have hsum : ∑ t ∈ Finset.Icc 1 (stageOneGdSteps μ L G ε + 1),
        (csvrgFirstOrderMethod (n := n) D μ L G ε α T x₀).roundBudget 1 t =
      ∑ _t ∈ Finset.Icc 1 (stageOneGdSteps μ L G ε + 1), 1 := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_Icc] at ht
    simp [csvrgFirstOrderMethod, ht.1, ht.2]
  rw [hsum, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
  omega

/-- Stage-`i` (`2 ≤ i`) first-order oracle complexity of `csvrgFirstOrderMethod` equals
`3 * T i + csvrgSnapshotFOs α i`. -/
theorem stageFoComplexity_csvrgFirstOrderMethod_of_two_le {n : ℕ} (D : Set H) (μ L G ε α : ℝ)
    (T : ℕ → ℕ) (x₀ : H) {i : ℕ} (hi : 2 ≤ i) :
    (csvrgFirstOrderMethod (n := n) D μ L G ε α T x₀).stageFoComplexity i =
      3 * T i + csvrgSnapshotFOs α i := by
  have hi_ne : i ≠ 1 := by omega
  rw [FirstOrderMethod.stageFoComplexity_def]
  have hnum : (csvrgFirstOrderMethod (n := n) D μ L G ε α T x₀).numRounds i = T i + 2 := by
    simp [csvrgFirstOrderMethod, hi_ne, hi]
  rw [hnum]
  let b := (csvrgFirstOrderMethod (n := n) D μ L G ε α T x₀).roundBudget i
  have hsplit₁ : Finset.Icc 1 (T i + 2) = insert 1 (Finset.Icc 2 (T i + 2)) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot₁ : (1 : ℕ) ∉ Finset.Icc 2 (T i + 2) := by simp
  have hsplit₂ : Finset.Icc 2 (T i + 2) = insert (T i + 2) (Finset.Icc 2 (T i + 1)) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot₂ : T i + 2 ∉ Finset.Icc 2 (T i + 1) := by simp
  change ∑ t ∈ Finset.Icc 1 (T i + 2), b t = 3 * T i + csvrgSnapshotFOs α i
  rw [hsplit₁, Finset.sum_insert hnot₁, hsplit₂, Finset.sum_insert hnot₂]
  have hb1 : b 1 = if csvrgTrigger α (csvrgPrevBefore α i) i then i - 1 else 0 := by
    simp [b, csvrgFirstOrderMethod, hi_ne, hi]
  have hb_end : b (T i + 2) = if csvrgTrigger α (csvrgPrevBefore α i) i then i else 1 := by
    have hne1 : T i + 2 ≠ 1 := by omega
    simp [b, csvrgFirstOrderMethod, hi_ne, hi, hne1]
  have hb_mid : ∑ t ∈ Finset.Icc 2 (T i + 1), b t = 3 * T i := by
    have hcongr : ∑ t ∈ Finset.Icc 2 (T i + 1), b t = ∑ _t ∈ Finset.Icc 2 (T i + 1), 3 := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Finset.mem_Icc] at ht
      have hne1 : t ≠ 1 := by omega
      simp [b, csvrgFirstOrderMethod, hi_ne, hi, hne1, ht.1, ht.2]
    rw [hcongr, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_comm]
    congr 1
  rw [hb1, hb_end, hb_mid, csvrgSnapshotFOs_def]
  split_ifs <;> omega

/-- Total `n`-stage (`1 ≤ n`) first-order oracle complexity of `csvrgFirstOrderMethod` equals
`(stageOneGdSteps μ L G ε + 1) + ∑ i ∈ Finset.Icc 2 n, (3 * T i + csvrgSnapshotFOs α i)`. -/
theorem foComplexity_csvrgFirstOrderMethod {n : ℕ} (hn : 1 ≤ n) (D : Set H) (μ L G ε α : ℝ)
    (T : ℕ → ℕ) (x₀ : H) :
    (csvrgFirstOrderMethod (n := n) D μ L G ε α T x₀).foComplexity =
      (stageOneGdSteps μ L G ε + 1) +
        ∑ i ∈ Finset.Icc 2 n, (3 * T i + csvrgSnapshotFOs α i) := by
  rw [FirstOrderMethod.foComplexity_def]
  have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : (1 : ℕ) ∉ Finset.Icc 2 n := by simp
  rw [hsplit, Finset.sum_insert hnot, stageFoComplexity_csvrgFirstOrderMethod_one]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact stageFoComplexity_csvrgFirstOrderMethod_of_two_le D μ L G ε α T x₀ (Finset.mem_Icc.mp hi).1

private lemma gdIter_mem {n : ℕ} {D : Set H} (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    {L : ℝ} (g : Fin n → H → H) (hn : 0 < n) {x₀ : H} (hx₀ : x₀ ∈ D) (k : ℕ) :
    (((fun x ↦ metricProj D (x - (1 / L) • g ⟨0, hn⟩ x))^[k]) x₀) ∈ D := by
  induction k with
  | zero => exact hx₀
  | succ m _ =>
    rw [Function.iterate_succ_apply']
    exact metricProj_mem ⟨x₀, hx₀⟩ hD_closed hD_conv _

private lemma gdIter_congr {n : ℕ} {D : Set H} {L : ℝ} {g₁ g₂ : Fin n → H → H} (hn : 0 < n)
    {x₀ : H} {k : ℕ}
    (hag : ∀ s < k,
      g₁ ⟨0, hn⟩ (((fun x ↦ metricProj D (x - (1 / L) • g₁ ⟨0, hn⟩ x))^[s]) x₀) =
        g₂ ⟨0, hn⟩ (((fun x ↦ metricProj D (x - (1 / L) • g₁ ⟨0, hn⟩ x))^[s]) x₀)) :
    (((fun x ↦ metricProj D (x - (1 / L) • g₁ ⟨0, hn⟩ x))^[k]) x₀) =
      (((fun x ↦ metricProj D (x - (1 / L) • g₂ ⟨0, hn⟩ x))^[k]) x₀) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hm := ih fun s hs ↦ hag s (Nat.lt_succ_of_lt hs)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← hm,
      hag m (Nat.lt_succ_self m)]

private lemma card_triple_le {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α).card ≤ 3 :=
  (Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))

private lemma csvrgFirstOrderMethod_step_valid {n : ℕ} {D : Set H}
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) {μ L G ε α : ℝ} {T : ℕ → ℕ} {x₀ : H}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hx₀ : x₀ ∈ D) (g : Fin n → H → H)
    (ω : CsvrgSampleSpace n T) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) {t : ℕ} (ht₁ : 1 ≤ t)
    (ht : t ≤ (csvrgFirstOrderMethod (n := n) D μ L G ε α T x₀).numRounds i) :
    let A := csvrgFirstOrderMethod (n := n) D μ L G ε α T x₀
    A.iterates g i t ω ∈ D ∧ (A.queries g i t ω).card ≤ A.roundBudget i t ∧
      ∀ q ∈ A.queries g i t ω, q.1 ∈ D ∧ q.2.1 < i := by
  intro A
  classical
  rcases eq_or_lt_of_le hi with rfl | hi2
  · have hn : 0 < n := by omega
    have ht_le : t ≤ stageOneGdSteps μ L G ε + 1 := by
      simpa [A, csvrgFirstOrderMethod] using ht
    have hbud : A.roundBudget 1 t = 1 := by simp [A, csvrgFirstOrderMethod, ht₁, ht_le]
    rw [hbud]
    by_cases htK : t ≤ stageOneGdSteps μ L G ε
    · have hiter : A.iterates g 1 t ω =
          ((fun x ↦ metricProj D (x - (1 / L) • g ⟨0, hn⟩ x))^[t]) x₀ := by
        simp [A, csvrgFirstOrderMethod, hn, ht₁, htK]
      have hq_eq : A.queries g 1 t ω = by
          classical
          exact {(((fun x ↦ metricProj D (x - (1 / L) • g ⟨0, hn⟩ x))^[t - 1]) x₀, ⟨0, hn⟩)} := by
        simp [A, csvrgFirstOrderMethod, hn, ht₁, htK]
      rw [hiter, hq_eq]
      refine ⟨gdIter_mem hD_closed hD_conv g hn hx₀ t, by simp, fun q hq ↦ ?_⟩
      rw [Finset.mem_singleton] at hq
      subst hq
      exact ⟨gdIter_mem hD_closed hD_conv g hn hx₀ (t - 1), Nat.zero_lt_one⟩
    · have ht_eq : t = stageOneGdSteps μ L G ε + 1 := by omega
      subst ht_eq
      have hnot_le : ¬ (stageOneGdSteps μ L G ε + 1 ≤ stageOneGdSteps μ L G ε) := by omega
      have hiter : A.iterates g 1 (stageOneGdSteps μ L G ε + 1) ω =
          ((fun x ↦ metricProj D (x - (1 / L) • g ⟨0, hn⟩ x))^[stageOneGdSteps μ L G ε]) x₀ := by
        simp [A, csvrgFirstOrderMethod, hn, hnot_le]
      have hq_eq : A.queries g 1 (stageOneGdSteps μ L G ε + 1) ω = by
          classical
          exact {(((fun x ↦ metricProj D (x - (1 / L) • g ⟨0, hn⟩ x))^[stageOneGdSteps μ L G ε]) x₀,
            ⟨0, hn⟩)} := by
        simp [A, csvrgFirstOrderMethod, hn, hnot_le]
      rw [hiter, hq_eq]
      refine ⟨gdIter_mem hD_closed hD_conv g hn hx₀ _, by simp, fun q hq ↦ ?_⟩
      rw [Finset.mem_singleton] at hq
      subst hq
      exact ⟨gdIter_mem hD_closed hD_conv g hn hx₀ _, Nat.zero_lt_one⟩
  · have hi2 : 2 ≤ i := hi2
    have hi_ne : i ≠ 1 := by omega
    have ht_le : t ≤ T i + 2 := by simpa [A, csvrgFirstOrderMethod, hi_ne, hi2] using ht
    by_cases ht1_eq : t = 1
    · subst ht1_eq
      have hiter : A.iterates g i 1 ω = csvrgOutput D g μ L G ε α T x₀ (i - 1) ω := by
        simp [A, csvrgFirstOrderMethod, hi_ne, hi2, hin]
      rw [hiter]
      refine ⟨csvrgOutput_mem_of_le hD_closed hD_conv hx₀ hμ hμL (i - 1) ω, ?_, ?_⟩
      · cases htrig : csvrgTrigger α (csvrgPrevBefore α i) i
        · simp [-csvrgTrigger_eq_true_iff, A, csvrgFirstOrderMethod, hi_ne, hi2, hin, htrig]
        · simp only [A, csvrgFirstOrderMethod, hi_ne, ↓reduceIte, hi2, hin, and_self,
            ↓reduceDIte, htrig]
          exact Finset.card_image_le.trans (by simp)
      · intro q hq
        cases htrig : csvrgTrigger α (csvrgPrevBefore α i) i
        · simp [-csvrgTrigger_eq_true_iff, A, csvrgFirstOrderMethod, hi_ne, hi2, hin, htrig] at hq
        · simp only [A, csvrgFirstOrderMethod, hi_ne, ↓reduceIte, hi2, hin, and_self,
            ↓reduceDIte, htrig, Finset.mem_image, Finset.mem_univ, true_and] at hq
          obtain ⟨k, rfl⟩ := hq
          exact ⟨csvrgOutput_mem_of_le hD_closed hD_conv hx₀ hμ hμL (i - 1) ω, by dsimp; omega⟩
    · by_cases ht_mid : 2 ≤ t ∧ t ≤ T i + 1
      · have hiter : A.iterates g i t ω =
            csvrgRoundIter D g μ L G ε α T x₀ i (t - 2 + 1) ω := by
          simp [A, csvrgFirstOrderMethod, hi_ne, hi2, hin, ht1_eq, ht_mid]
        have hbud : A.roundBudget i t = 3 := by
          simp [A, csvrgFirstOrderMethod, hi_ne, hi2, ht1_eq, ht_mid]
        rw [hiter, hbud]
        refine ⟨csvrgRoundIter_mem_of_le hD_closed hD_conv hx₀ hμ hμL i _ ω, ?_, ?_⟩
        · simp only [A, csvrgFirstOrderMethod, hi_ne, ↓reduceIte, hi2, hin, and_self,
            ↓reduceDIte, ht1_eq, ht_mid]
          exact card_triple_le _ _ _
        · intro q hq
          simp only [A, csvrgFirstOrderMethod, hi_ne, ↓reduceIte, hi2, hin, and_self,
            ↓reduceDIte, ht1_eq, ht_mid, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl
          · exact ⟨csvrgRoundIter_mem_of_le hD_closed hD_conv hx₀ hμ hμL i _ ω, by
              dsimp; have := Nat.mod_lt (csvrgRoundSample ω i (t - 2)) (by omega : 0 < i - 1)
              omega⟩
          · exact ⟨csvrgOutput_mem_of_le hD_closed hD_conv hx₀ hμ hμL _ ω, by
              dsimp; have := Nat.mod_lt (csvrgRoundSample ω i (t - 2)) (by omega : 0 < i - 1)
              omega⟩
          · exact ⟨csvrgRoundIter_mem_of_le hD_closed hD_conv hx₀ hμ hμL i _ ω, by dsimp; omega⟩
      · have ht_end : t = T i + 2 := by omega
        subst ht_end
        have hiter : A.iterates g i (T i + 2) ω = csvrgOutput D g μ L G ε α T x₀ i ω := by
          simp [A, csvrgFirstOrderMethod, hi_ne, hi2, hin, ht1_eq]
        rw [hiter]
        refine ⟨csvrgOutput_mem_of_le hD_closed hD_conv hx₀ hμ hμL i ω, ?_, ?_⟩
        · cases htrig : csvrgTrigger α (csvrgPrevBefore α i) i
          · simp [-csvrgTrigger_eq_true_iff, A, csvrgFirstOrderMethod, hi_ne, hi2, hin, ht1_eq,
              htrig]
          · simp only [A, csvrgFirstOrderMethod, hi_ne, ↓reduceIte, hi2, hin, and_self,
              ↓reduceDIte, ht1_eq, ht_mid, eq_self, htrig]
            exact Finset.card_image_le.trans (by simp)
        · intro q hq
          cases htrig : csvrgTrigger α (csvrgPrevBefore α i) i
          · simp only [A, csvrgFirstOrderMethod, hi_ne, ↓reduceIte, hi2, hin, and_self,
              ↓reduceDIte, ht1_eq, ht_mid, eq_self, htrig, Bool.false_eq_true,
              Finset.mem_singleton] at hq
            subst hq
            exact ⟨csvrgOutput_mem_of_le hD_closed hD_conv hx₀ hμ hμL _ ω, by dsimp; omega⟩
          · simp only [A, csvrgFirstOrderMethod, hi_ne, ↓reduceIte, hi2, hin, and_self,
              ↓reduceDIte, ht1_eq, ht_mid, eq_self, htrig, Finset.mem_image, Finset.mem_univ,
              true_and] at hq
            obtain ⟨k, rfl⟩ := hq
            exact ⟨csvrgOutput_mem_of_le hD_closed hD_conv hx₀ hμ hμL i ω, k.2⟩

private lemma csvrgTildeGradBefore_congr_queries {n : ℕ} {D : Set H} {μ L G ε α : ℝ} {T : ℕ → ℕ}
    {x₀ : H} {g₁ g₂ : Fin n → H → H} {ω : CsvrgSampleSpace n T} {i : ℕ} (hi : 2 ≤ i)
    (hin : i ≤ n)
    (hout_prev : csvrgOutput D g₁ μ L G ε α T x₀ (i - 1) ω =
      csvrgOutput D g₂ μ L G ε α T x₀ (i - 1) ω)
    (htg_prev : csvrgTildeGrad D g₁ μ L G ε α T x₀ (i - 1) ω =
      csvrgTildeGrad D g₂ μ L G ε α T x₀ (i - 1) ω)
    (hag1 : ∀ q ∈ (csvrgFirstOrderMethod D μ L G ε α T x₀).queries g₁ i 1 ω,
      g₁ q.2 q.1 = g₂ q.2 q.1) :
    csvrgTildeGradBefore D g₁ μ L G ε α T x₀ i ω =
      csvrgTildeGradBefore D g₂ μ L G ε α T x₀ i ω := by
  have hi_ne : i ≠ 1 := by omega
  rw [csvrgTildeGradBefore_of_two_le D g₁ μ L G ε α T x₀ hi hin ω,
    csvrgTildeGradBefore_of_two_le D g₂ μ L G ε α T x₀ hi hin ω]
  cases htrig : csvrgTrigger α (csvrgPrevBefore α i) i
  · simp [htg_prev]
  · simp only [↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmem : (csvrgOutput D g₁ μ L G ε α T x₀ (i - 1) ω, (⟨k.1, by omega⟩ : Fin n)) ∈
        (csvrgFirstOrderMethod D μ L G ε α T x₀).queries g₁ i 1 ω := by
      classical
      simp only [csvrgFirstOrderMethod, hi_ne, ↓reduceIte, hi, hin, and_self, ↓reduceDIte, htrig,
        Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨k, rfl⟩
    simpa [hout_prev] using hag1 _ hmem

private lemma csvrgRoundIter_congr_queries {n : ℕ} {D : Set H} {μ L G ε α : ℝ} {T : ℕ → ℕ}
    {x₀ : H} {g₁ g₂ : Fin n → H → H} {ω : CsvrgSampleSpace n T} {i k : ℕ} (hi : 2 ≤ i)
    (hin : i ≤ n) (hk : k ≤ T i)
    (hout_prev : ∀ j ≤ i - 1,
      csvrgOutput D g₁ μ L G ε α T x₀ j ω = csvrgOutput D g₂ μ L G ε α T x₀ j ω)
    (htg_before : csvrgTildeGradBefore D g₁ μ L G ε α T x₀ i ω =
      csvrgTildeGradBefore D g₂ μ L G ε α T x₀ i ω)
    (hag_mid : ∀ r < k,
      ∀ q ∈ (csvrgFirstOrderMethod D μ L G ε α T x₀).queries g₁ i (r + 2) ω,
        g₁ q.2 q.1 = g₂ q.2 q.1) :
    csvrgRoundIter D g₁ μ L G ε α T x₀ i k ω =
      csvrgRoundIter D g₂ μ L G ε α T x₀ i k ω := by
  have hi_ne : i ≠ 1 := by omega
  induction k with
  | zero =>
    rw [csvrgRoundIter_zero, csvrgRoundIter_zero]
    exact hout_prev (i - 1) le_rfl
  | succ s ih =>
    have hs_lt : s < T i := by omega
    have hxt := ih (by omega) fun r hr ↦ hag_mid r (Nat.lt_succ_of_lt hr)
    have hxPrev := hout_prev (csvrgFumPrev α i) (csvrgFumPrev_le_sub_one α hi)
    rw [csvrgRoundIter_succ, csvrgRoundIter_succ, hxt]
    congr 2; congr 1
    rw [csvrgRoundEst_def, csvrgRoundEst_def, fumEstimator_def, fumEstimator_def,
      dite_eq_left ⟨hi, hin⟩, dite_eq_left ⟨hi, hin⟩, ← hxt, ← hxPrev, htg_before]
    let u := csvrgRoundSample ω i s % (i - 1)
    have hu : u < n := by
      have := Nat.mod_lt (csvrgRoundSample ω i s) (by omega : 0 < i - 1)
      omega
    have hne1 : s + 2 ≠ 1 := by omega
    have hmid : 2 ≤ s + 2 ∧ s + 2 ≤ T i + 1 := by omega
    have hq₁ : (csvrgRoundIter D g₁ μ L G ε α T x₀ i s ω, (⟨u, hu⟩ : Fin n)) ∈
        (csvrgFirstOrderMethod D μ L G ε α T x₀).queries g₁ i (s + 2) ω := by
      classical
      simp [csvrgFirstOrderMethod, hi_ne, hi, hin, hne1, hmid, u]
    have hq₂ : (csvrgOutput D g₁ μ L G ε α T x₀ (csvrgFumPrev α i) ω, (⟨u, hu⟩ : Fin n)) ∈
        (csvrgFirstOrderMethod D μ L G ε α T x₀).queries g₁ i (s + 2) ω := by
      classical
      simp [csvrgFirstOrderMethod, hi_ne, hi, hin, hne1, hmid, u]
    have hq₃ : (csvrgRoundIter D g₁ μ L G ε α T x₀ i s ω, (⟨i - 1, by omega⟩ : Fin n)) ∈
        (csvrgFirstOrderMethod D μ L G ε α T x₀).queries g₁ i (s + 2) ω := by
      classical
      simp [csvrgFirstOrderMethod, hi_ne, hi, hin, hne1, hmid]
    have he₁ := hag_mid s (Nat.lt_succ_self s) _ hq₁
    have he₂ := hag_mid s (Nat.lt_succ_self s) _ hq₂
    have he₃ := hag_mid s (Nat.lt_succ_self s) _ hq₃
    dsimp only [u] at he₁ he₂
    dsimp only at he₃
    rw [he₁, he₂, he₃]

private lemma csvrgOutput_two_le_congr_queries {n : ℕ} {D : Set H} {μ L G ε α : ℝ} {T : ℕ → ℕ}
    {x₀ : H} {g₁ g₂ : Fin n → H → H} {ω : CsvrgSampleSpace n T} {i : ℕ} (hi : 2 ≤ i)
    (hin : i ≤ n)
    (hout_prev : ∀ j ≤ i - 1,
      csvrgOutput D g₁ μ L G ε α T x₀ j ω = csvrgOutput D g₂ μ L G ε α T x₀ j ω)
    (htg_prev : csvrgTildeGrad D g₁ μ L G ε α T x₀ (i - 1) ω =
      csvrgTildeGrad D g₂ μ L G ε α T x₀ (i - 1) ω)
    (hag_pre_end : ∀ τ, 1 ≤ τ → τ ≤ T i + 1 →
      ∀ q ∈ (csvrgFirstOrderMethod D μ L G ε α T x₀).queries g₁ i τ ω,
        g₁ q.2 q.1 = g₂ q.2 q.1) :
    csvrgOutput D g₁ μ L G ε α T x₀ i ω = csvrgOutput D g₂ μ L G ε α T x₀ i ω := by
  have htg_b := csvrgTildeGradBefore_congr_queries hi hin (hout_prev (i - 1) le_rfl) htg_prev
    (hag_pre_end 1 le_rfl (by omega))
  rw [csvrgOutput_of_two_le D g₁ μ L G ε α T x₀ hi hin ω,
    csvrgOutput_of_two_le D g₂ μ L G ε α T x₀ hi hin ω, fumOutput_def, fumOutput_def]
  dsimp only
  split_ifs with hdeg
  · exact hout_prev (i - 1) le_rfl
  · congr 1
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_lt : s < T i := Finset.mem_range.mp hs
    congr 1
    exact csvrgRoundIter_congr_queries hi hin (by omega : s + 1 ≤ T i) hout_prev htg_b
      fun r hr ↦ hag_pre_end (r + 2) (by omega) (by omega)

private lemma csvrg_stage_state_congr {n : ℕ} {D : Set H} {μ L G ε α : ℝ} {T : ℕ → ℕ} {x₀ : H}
    {g₁ g₂ : Fin n → H → H} {ω : CsvrgSampleSpace n T} {m : ℕ} (hmn : m ≤ n)
    (hag : ∀ m' τ, 1 ≤ m' → m' ≤ m → 1 ≤ τ →
      τ ≤ (csvrgFirstOrderMethod (n := n) D μ L G ε α T x₀).numRounds m' →
      ∀ q ∈ (csvrgFirstOrderMethod (n := n) D μ L G ε α T x₀).queries g₁ m' τ ω,
        g₁ q.2 q.1 = g₂ q.2 q.1) :
    (∀ j ≤ m, csvrgOutput D g₁ μ L G ε α T x₀ j ω = csvrgOutput D g₂ μ L G ε α T x₀ j ω) ∧
      csvrgTildeGrad D g₁ μ L G ε α T x₀ m ω = csvrgTildeGrad D g₂ μ L G ε α T x₀ m ω := by
  induction m with
  | zero =>
    refine ⟨fun j hj ↦ ?_, rfl⟩
    have hj0 : j = 0 := by omega
    subst hj0
    rfl
  | succ r ih =>
    cases r with
    | zero =>
      have hn : 0 < n := by omega
      set K₁ := stageOneGdSteps μ L G ε
      have hnum1 : (csvrgFirstOrderMethod (n := n) D μ L G ε α T x₀).numRounds 1 = K₁ + 1 := by
        simp [csvrgFirstOrderMethod, K₁]
      have hgd : (((fun x ↦ metricProj D (x - (1 / L) • g₁ ⟨0, hn⟩ x))^[K₁]) x₀) =
          (((fun x ↦ metricProj D (x - (1 / L) • g₂ ⟨0, hn⟩ x))^[K₁]) x₀) := by
        refine gdIter_congr hn fun s hs ↦ ?_
        have hs1 : 1 ≤ s + 1 ∧ s + 1 ≤ K₁ := by omega
        have hmem : ((((fun x ↦ metricProj D (x - (1 / L) • g₁ ⟨0, hn⟩ x))^[s]) x₀),
            (⟨0, hn⟩ : Fin n)) ∈
            (csvrgFirstOrderMethod D μ L G ε α T x₀).queries g₁ 1 (s + 1) ω := by
          classical
          simp [csvrgFirstOrderMethod, hn, K₁, hs1.1, hs1.2]
        exact hag 1 (s + 1) le_rfl le_rfl (by omega) (by rw [hnum1]; omega) _ hmem
      have hout1 : csvrgOutput D g₁ μ L G ε α T x₀ 1 ω =
          csvrgOutput D g₂ μ L G ε α T x₀ 1 ω := by
        rw [csvrgOutput_one hn, csvrgOutput_one hn]
        exact hgd
      refine ⟨fun j hj ↦ ?_, ?_⟩
      · rcases Nat.eq_zero_or_pos j with rfl | hj_pos
        · rfl
        · have hj1 : j = 1 := by omega
          subst hj1
          exact hout1
      · rw [csvrgTildeGrad_one hn, csvrgTildeGrad_one hn, csvrgOutput_one hn,
          csvrgOutput_one hn, ← hgd]
        have hnot_le : ¬ (K₁ + 1 ≤ K₁) := by omega
        have hmem_end : ((((fun x ↦ metricProj D (x - (1 / L) • g₁ ⟨0, hn⟩ x))^[K₁]) x₀),
            (⟨0, hn⟩ : Fin n)) ∈
            (csvrgFirstOrderMethod D μ L G ε α T x₀).queries g₁ 1 (K₁ + 1) ω := by
          classical
          simp [csvrgFirstOrderMethod, hn, K₁, hnot_le]
        exact hag 1 (K₁ + 1) le_rfl le_rfl (by omega) (by rw [hnum1]) _ hmem_end
    | succ q =>
      set i := q + 2
      have hi2 : 2 ≤ i := by omega
      have hi_ne : i ≠ 1 := by omega
      have hnum_i : (csvrgFirstOrderMethod (n := n) D μ L G ε α T x₀).numRounds i = T i + 2 := by
        simp [csvrgFirstOrderMethod, hi_ne, hi2]
      obtain ⟨hout_prev, htg_prev⟩ :=
        ih (by omega) fun m' τ hm'₁ hm' hτ₁ hτ ↦ hag m' τ hm'₁ (by omega) hτ₁ hτ
      have hout_i : csvrgOutput D g₁ μ L G ε α T x₀ i ω =
          csvrgOutput D g₂ μ L G ε α T x₀ i ω :=
        csvrgOutput_two_le_congr_queries hi2 hmn hout_prev htg_prev fun τ hτ₁ hτ ↦
          hag i τ (by omega) le_rfl hτ₁ (by rw [hnum_i]; omega)
      have htg_b := csvrgTildeGradBefore_congr_queries hi2 hmn (hout_prev (i - 1) le_rfl)
        htg_prev (hag i 1 (by omega) le_rfl le_rfl (by rw [hnum_i]; omega))
      refine ⟨fun j hj ↦ ?_, ?_⟩
      · rcases eq_or_lt_of_le hj with rfl | hj_lt
        · exact hout_i
        · exact hout_prev j (by omega)
      · rw [csvrgTildeGrad_of_two_le D g₁ μ L G ε α T x₀ hi2 hmn ω,
          csvrgTildeGrad_of_two_le D g₂ μ L G ε α T x₀ hi2 hmn ω]
        have hne1 : T i + 2 ≠ 1 := by omega
        have hnot_mid : ¬ (2 ≤ T i + 2 ∧ T i + 2 ≤ T i + 1) := by omega
        cases htrig : csvrgTrigger α (csvrgPrevBefore α i) i
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hxPrev := hout_prev (csvrgFumPrev α i) (csvrgFumPrev_le_sub_one α hi2)
          rw [htg_b, ← hxPrev]
          have hmem : (csvrgOutput D g₁ μ L G ε α T x₀ (csvrgFumPrev α i) ω,
              (⟨i - 1, by omega⟩ : Fin n)) ∈
              (csvrgFirstOrderMethod D μ L G ε α T x₀).queries g₁ i (T i + 2) ω := by
            classical
            simp [-csvrgTrigger_eq_true_iff, csvrgFirstOrderMethod, hi_ne, hi2, hmn, hne1, htrig]
          rw [hag i (T i + 2) (by omega) le_rfl (by omega) (by rw [hnum_i]) _ hmem]
        · simp only [↓reduceIte]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hmem : (csvrgOutput D g₁ μ L G ε α T x₀ i ω, (⟨k.1, by omega⟩ : Fin n)) ∈
              (csvrgFirstOrderMethod D μ L G ε α T x₀).queries g₁ i (T i + 2) ω := by
            classical
            simp only [csvrgFirstOrderMethod, hi_ne, ↓reduceIte, hi2, hmn, and_self,
              ↓reduceDIte, hne1, hnot_mid, eq_self, htrig, Finset.mem_image, Finset.mem_univ,
              true_and]
            exact ⟨k, rfl⟩
          simpa [hout_i] using hag i (T i + 2) (by omega) le_rfl (by omega) (by rw [hnum_i]) _ hmem

/-- `csvrgFirstOrderMethod D μ L G ε α T x₀` is a valid continual first-order method on any closed
convex set `D` containing `x₀` whenever `0 < μ` and `μ ≤ L`. -/
theorem isFirstOrderMethodOn_csvrgFirstOrderMethod {n : ℕ} {D : Set H} {μ L G ε α : ℝ}
    {T : ℕ → ℕ} {x₀ : H} (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    (hμ : 0 < μ) (hμL : μ ≤ L) (hx₀ : x₀ ∈ D) :
    IsFirstOrderMethodOn D (csvrgFirstOrderMethod (n := n) D μ L G ε α T x₀) := by
  refine ⟨fun _ ↦ hx₀,
    fun g i _ _ ↦ ⟨fun ω ↦ csvrgOutput_mem_of_le hD_closed hD_conv hx₀ hμ hμL i ω,
      StronglyMeasurable.of_discrete⟩,
    fun g ω i hi hin t ht₁ ht ↦
      csvrgFirstOrderMethod_step_valid hD_closed hD_conv hμ hμL hx₀ g ω hi hin ht₁ ht,
    fun g₁ g₂ ω i t hi hin ht₁ ht hag ↦ ?_,
    fun g₁ g₂ ω i t hi hin ht₁ ht hag ↦ ?_,
    fun g₁ g₂ ω i hi hin hag ↦ ?_⟩
  · rcases eq_or_lt_of_le hi with rfl | hi2
    · have hn : 0 < n := by omega
      set K₁ := stageOneGdSteps μ L G ε
      have ht_le : t ≤ K₁ + 1 := by simpa [csvrgFirstOrderMethod, K₁] using ht
      by_cases htK : t ≤ K₁
      · have hgd : (((fun x ↦ metricProj D (x - (1 / L) • g₁ ⟨0, hn⟩ x))^[t - 1]) x₀) =
            (((fun x ↦ metricProj D (x - (1 / L) • g₂ ⟨0, hn⟩ x))^[t - 1]) x₀) := by
          refine gdIter_congr hn fun s hs ↦ ?_
          have hs1 : 1 ≤ s + 1 ∧ s + 1 ≤ K₁ := by omega
          have hmem : ((((fun x ↦ metricProj D (x - (1 / L) • g₁ ⟨0, hn⟩ x))^[s]) x₀),
              (⟨0, hn⟩ : Fin n)) ∈
              (csvrgFirstOrderMethod D μ L G ε α T x₀).queries g₁ 1 (s + 1) ω := by
            classical
            simp [csvrgFirstOrderMethod, hn, K₁, hs1.1, hs1.2]
          exact hag 1 (s + 1) (Or.inr ⟨rfl, by omega, by omega⟩) _ hmem
        simp [-one_div, csvrgFirstOrderMethod, hn, K₁, ht₁, htK, hgd]
      · have ht_eq : t = K₁ + 1 := by omega
        subst ht_eq
        have hnot_le : ¬ (K₁ + 1 ≤ K₁) := by omega
        have hgd : (((fun x ↦ metricProj D (x - (1 / L) • g₁ ⟨0, hn⟩ x))^[K₁]) x₀) =
            (((fun x ↦ metricProj D (x - (1 / L) • g₂ ⟨0, hn⟩ x))^[K₁]) x₀) := by
          refine gdIter_congr hn fun s hs ↦ ?_
          have hs1 : 1 ≤ s + 1 ∧ s + 1 ≤ K₁ := by omega
          have hmem : ((((fun x ↦ metricProj D (x - (1 / L) • g₁ ⟨0, hn⟩ x))^[s]) x₀),
              (⟨0, hn⟩ : Fin n)) ∈
              (csvrgFirstOrderMethod D μ L G ε α T x₀).queries g₁ 1 (s + 1) ω := by
            classical
            simp [csvrgFirstOrderMethod, hn, K₁, hs1.1, hs1.2]
          exact hag 1 (s + 1) (Or.inr ⟨rfl, by omega, by omega⟩) _ hmem
        simp [-one_div, csvrgFirstOrderMethod, hn, K₁, hnot_le, hgd]
    · have hi2 : 2 ≤ i := hi2
      have hi_ne : i ≠ 1 := by omega
      have ht_le : t ≤ T i + 2 := by simpa [csvrgFirstOrderMethod, hi_ne, hi2] using ht
      obtain ⟨hout_prev, htg_prev⟩ := csvrg_stage_state_congr (m := i - 1) (by omega)
        fun m' τ hm'₁ hm' hτ₁ hτ ↦ hag m' τ (Or.inl ⟨hm'₁, by omega, hτ₁, hτ⟩)
      by_cases ht1_eq : t = 1
      · subst ht1_eq
        simp [csvrgFirstOrderMethod, hi_ne, hi2, hin, hout_prev (i - 1) le_rfl]
      · by_cases ht_mid : 2 ≤ t ∧ t ≤ T i + 1
        · have htg_b := csvrgTildeGradBefore_congr_queries hi2 hin (hout_prev (i - 1) le_rfl)
            htg_prev (hag i 1 (Or.inr ⟨rfl, le_rfl, by omega⟩))
          have hiter_eq := csvrgRoundIter_congr_queries hi2 hin (k := t - 2) (by omega)
            hout_prev htg_b fun r hr ↦ hag i (r + 2) (Or.inr ⟨rfl, by omega, by omega⟩)
          have hxPrev := hout_prev (csvrgFumPrev α i) (csvrgFumPrev_le_sub_one α hi2)
          simp [csvrgFirstOrderMethod, hi_ne, hi2, hin, ht1_eq, ht_mid, hiter_eq, hxPrev]
        · have ht_end : t = T i + 2 := by omega
          subst ht_end
          have hout_i := csvrgOutput_two_le_congr_queries hi2 hin hout_prev htg_prev
            fun τ hτ₁ hτ ↦ hag i τ (Or.inr ⟨rfl, hτ₁, by omega⟩)
          have hxPrev := hout_prev (csvrgFumPrev α i) (csvrgFumPrev_le_sub_one α hi2)
          simp [csvrgFirstOrderMethod, hi_ne, hi2, hin, ht1_eq, hout_i, hxPrev]
  · rcases eq_or_lt_of_le hi with rfl | hi2
    · have hn : 0 < n := by omega
      set K₁ := stageOneGdSteps μ L G ε
      have ht_le : t ≤ K₁ + 1 := by simpa [csvrgFirstOrderMethod, K₁] using ht
      by_cases htK : t ≤ K₁
      · have hgd : (((fun x ↦ metricProj D (x - (1 / L) • g₁ ⟨0, hn⟩ x))^[t]) x₀) =
            (((fun x ↦ metricProj D (x - (1 / L) • g₂ ⟨0, hn⟩ x))^[t]) x₀) := by
          refine gdIter_congr hn fun s hs ↦ ?_
          have hs1 : 1 ≤ s + 1 ∧ s + 1 ≤ K₁ := by omega
          have hmem : ((((fun x ↦ metricProj D (x - (1 / L) • g₁ ⟨0, hn⟩ x))^[s]) x₀),
              (⟨0, hn⟩ : Fin n)) ∈
              (csvrgFirstOrderMethod D μ L G ε α T x₀).queries g₁ 1 (s + 1) ω := by
            classical
            simp [csvrgFirstOrderMethod, hn, K₁, hs1.1, hs1.2]
          exact hag 1 (s + 1) (Or.inr ⟨rfl, by omega, by omega⟩) _ hmem
        simp [-one_div, csvrgFirstOrderMethod, hn, K₁, ht₁, htK, hgd]
      · have ht_eq : t = K₁ + 1 := by omega
        subst ht_eq
        have hnot_le : ¬ (K₁ + 1 ≤ K₁) := by omega
        have hgd : (((fun x ↦ metricProj D (x - (1 / L) • g₁ ⟨0, hn⟩ x))^[K₁]) x₀) =
            (((fun x ↦ metricProj D (x - (1 / L) • g₂ ⟨0, hn⟩ x))^[K₁]) x₀) := by
          refine gdIter_congr hn fun s hs ↦ ?_
          have hs1 : 1 ≤ s + 1 ∧ s + 1 ≤ K₁ := by omega
          have hmem : ((((fun x ↦ metricProj D (x - (1 / L) • g₁ ⟨0, hn⟩ x))^[s]) x₀),
              (⟨0, hn⟩ : Fin n)) ∈
              (csvrgFirstOrderMethod D μ L G ε α T x₀).queries g₁ 1 (s + 1) ω := by
            classical
            simp [csvrgFirstOrderMethod, hn, K₁, hs1.1, hs1.2]
          exact hag 1 (s + 1) (Or.inr ⟨rfl, by omega, by omega⟩) _ hmem
        simp [-one_div, csvrgFirstOrderMethod, hn, K₁, hnot_le, hgd]
    · have hi2 : 2 ≤ i := hi2
      have hi_ne : i ≠ 1 := by omega
      have ht_le : t ≤ T i + 2 := by simpa [csvrgFirstOrderMethod, hi_ne, hi2] using ht
      obtain ⟨hout_prev, htg_prev⟩ := csvrg_stage_state_congr (m := i - 1) (by omega)
        fun m' τ hm'₁ hm' hτ₁ hτ ↦ hag m' τ (Or.inl ⟨hm'₁, by omega, hτ₁, hτ⟩)
      by_cases ht1_eq : t = 1
      · subst ht1_eq
        simp [csvrgFirstOrderMethod, hi_ne, hi2, hin, hout_prev (i - 1) le_rfl]
      · by_cases ht_mid : 2 ≤ t ∧ t ≤ T i + 1
        · have htg_b := csvrgTildeGradBefore_congr_queries hi2 hin (hout_prev (i - 1) le_rfl)
            htg_prev (hag i 1 (Or.inr ⟨rfl, le_rfl, by omega⟩))
          have hiter_eq := csvrgRoundIter_congr_queries hi2 hin (k := t - 2 + 1) (by omega)
            hout_prev htg_b fun r hr ↦ hag i (r + 2) (Or.inr ⟨rfl, by omega, by omega⟩)
          simp [csvrgFirstOrderMethod, hi_ne, hi2, hin, ht1_eq, ht_mid, hiter_eq]
        · have ht_end : t = T i + 2 := by omega
          subst ht_end
          have hout_i := csvrgOutput_two_le_congr_queries hi2 hin hout_prev htg_prev
            fun τ hτ₁ hτ ↦ hag i τ (Or.inr ⟨rfl, hτ₁, by omega⟩)
          simp [csvrgFirstOrderMethod, hi_ne, hi2, hin, ht1_eq, hout_i]
  · exact (csvrg_stage_state_congr hin hag).1 i le_rfl

/-- Domain-component specialization of `isFirstOrderMethodOn_csvrgFirstOrderMethod`, deriving
`0 < μ`, `μ ≤ L`, and convexity of `D` directly from a `(μ, L, G)` continual component family on a
closed nontrivial domain `D` (`0 < n`). -/
theorem isFirstOrderMethodOn_csvrgFirstOrderMethod_of_components {n : ℕ} {D : Set H}
    {μ L G ε α : ℝ} {f : Fin n → H → ℝ} {T : ℕ → ℕ} {x₀ : H}
    (hD_closed : IsClosed D) (hD_nt : D.Nontrivial)
    (hf : ∀ j : Fin n, IsContinualComponent D μ L G (f j)) (hn : 0 < n) (hx₀ : x₀ ∈ D) :
    IsFirstOrderMethodOn D (csvrgFirstOrderMethod (n := n) D μ L G ε α T x₀) :=
  have hf₀ := hf ⟨0, hn⟩
  isFirstOrderMethodOn_csvrgFirstOrderMethod hD_closed hf₀.convex_domain hf₀.mu_pos
    (hf₀.le_smooth_of_nontrivial hD_nt) hx₀

end CsvrgRealization

/-! ### `SGD-sparse` as a randomized natural first-order method -/

section SparseSgdRealization
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Realization of multi-stage `SGD-sparse` from initial point `x₀ : H` as a randomized `n`-stage
`FirstOrderMethod` over `SparseSgdSampleSpace n (fun _ ↦ K)`: each triggered stage `1 ≤ i ≤ n`
executes `K` single-oracle projected SGD steps with step sizes `2 / (μ * (s + 2))` followed by one
zero-oracle iterate-averaging step setting `xHat_i = weightedSgdOutput`, and each non-triggered
stage performs `0` rounds and reuses `xHat_{i-1}`. -/
noncomputable def sparseSgdFirstOrderMethod {n : ℕ} (D : Set H) (μ α : ℝ) (K : ℕ) (x₀ : H) :
    FirstOrderMethod (SparseSgdSampleSpace n (fun _ ↦ K)) H n where
  initPoint := fun _ ↦ x₀
  numRounds := fun i ↦
    if 1 ≤ i ∧ sparseSgdTrigger α (sparseSgdPrevBefore α i) i then K + 1 else 0
  roundBudget := fun i t ↦
    if 1 ≤ i ∧ sparseSgdTrigger α (sparseSgdPrevBefore α i) i ∧ 1 ≤ t ∧ t ≤ K then 1 else 0
  queries := fun g i t ω ↦ by
    classical
    exact
      if h : 1 ≤ i ∧ i ≤ n ∧ sparseSgdTrigger α (sparseSgdPrevBefore α i) i = true ∧
          1 ≤ t ∧ t ≤ K then
        let xPrev := sparseSgdOutput D g μ α (fun _ ↦ K) x₀ ω (i - 1)
        let jSeq : ℕ → ℕ := fun s ↦
          if hs : s < K then (ω ⟨i - 1, by omega⟩ ⟨s, hs⟩).1 else 0
        have hj : jSeq (t - 1) < n := by
          have ht_lt : t - 1 < K := by omega
          dsimp only [jSeq]
          rw [dite_eq_left ht_lt]
          have hlt := (ω ⟨i - 1, by omega⟩ ⟨t - 1, ht_lt⟩).2
          dsimp at hlt
          omega
        {(sgdTraj D g (fun s ↦ 2 / (μ * ((s : ℝ) + 2))) i xPrev jSeq (t - 1),
          ⟨jSeq (t - 1), hj⟩)}
      else ∅
  iterates := fun g i t ω ↦
    if h : 1 ≤ i ∧ i ≤ n ∧ sparseSgdTrigger α (sparseSgdPrevBefore α i) i = true then
      let xPrev := sparseSgdOutput D g μ α (fun _ ↦ K) x₀ ω (i - 1)
      let jSeq : ℕ → ℕ := fun s ↦
        if hs : s < K then (ω ⟨i - 1, by omega⟩ ⟨s, hs⟩).1 else 0
      if 1 ≤ t ∧ t ≤ K then
        sgdTraj D g (fun s ↦ 2 / (μ * ((s : ℝ) + 2))) i xPrev jSeq t
      else if t = K + 1 then
        sparseSgdOutput D g μ α (fun _ ↦ K) x₀ ω i
      else x₀
    else x₀
  output := fun g i ω ↦ sparseSgdOutput D g μ α (fun _ ↦ K) x₀ ω i

@[simp, grind =]
theorem sparseSgdFirstOrderMethod_initPoint {n : ℕ} (D : Set H) (μ α : ℝ) (K : ℕ) (x₀ : H)
    (ω : SparseSgdSampleSpace n (fun _ ↦ K)) :
    (sparseSgdFirstOrderMethod D μ α K x₀).initPoint ω = x₀ := by rfl

/-- Stage-`i` output of `sparseSgdFirstOrderMethod` coincides definitionally with
`sparseSgdOutput`. -/
@[simp, grind =]
theorem sparseSgdFirstOrderMethod_output {n : ℕ} (D : Set H) (μ α : ℝ) (K : ℕ) (x₀ : H)
    (g : Fin n → H → H) (i : ℕ) (ω : SparseSgdSampleSpace n (fun _ ↦ K)) :
    (sparseSgdFirstOrderMethod D μ α K x₀).output g i ω =
      sparseSgdOutput D g μ α (fun _ ↦ K) x₀ ω i := by rfl

private lemma stageFoComplexity_sparseSgdFirstOrderMethod {n : ℕ} (D : Set H) (μ α : ℝ) (K : ℕ)
    (x₀ : H) {i : ℕ} (hi : 1 ≤ i) :
    (sparseSgdFirstOrderMethod (n := n) D μ α K x₀).stageFoComplexity i =
      if sparseSgdTrigger α (sparseSgdPrevBefore α i) i then K else 0 := by
  rw [FirstOrderMethod.stageFoComplexity_def]
  cases htrig : sparseSgdTrigger α (sparseSgdPrevBefore α i) i
  · simp [-sparseSgdTrigger_eq_true_iff, sparseSgdFirstOrderMethod, hi, htrig]
  · have hnum : (sparseSgdFirstOrderMethod (n := n) D μ α K x₀).numRounds i = K + 1 := by
      simp [-sparseSgdTrigger_eq_true_iff, sparseSgdFirstOrderMethod, hi, htrig]
    rw [hnum]
    have hsplit : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : K + 1 ∉ Finset.Icc 1 K := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hend : (sparseSgdFirstOrderMethod (n := n) D μ α K x₀).roundBudget i (K + 1) = 0 := by
      simp [-sparseSgdTrigger_eq_true_iff, sparseSgdFirstOrderMethod, hi, htrig]
    have hmid : ∑ t ∈ Finset.Icc 1 K,
          (sparseSgdFirstOrderMethod (n := n) D μ α K x₀).roundBudget i t = K := by
      have hcongr : ∑ t ∈ Finset.Icc 1 K,
            (sparseSgdFirstOrderMethod (n := n) D μ α K x₀).roundBudget i t =
          ∑ _t ∈ Finset.Icc 1 K, 1 := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [Finset.mem_Icc] at ht
        simp [-sparseSgdTrigger_eq_true_iff, sparseSgdFirstOrderMethod, hi, htrig, ht.1, ht.2]
      rw [hcongr, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
      omega
    rw [hend, hmid, zero_add]
    simp

/-- Total `n`-stage first-order oracle complexity of `sparseSgdFirstOrderMethod` under
`sparseSgdAlpha D G ε` and `sparseSgdSteps D μ G ε` equals `sparseSgdTotalFOs D μ G ε n`. -/
@[simp, grind =]
theorem foComplexity_sparseSgdFirstOrderMethod {n : ℕ} (D : Set H) (μ G ε : ℝ) (x₀ : H) :
    (sparseSgdFirstOrderMethod (n := n) D μ (sparseSgdAlpha D G ε)
      (sparseSgdSteps D μ G ε) x₀).foComplexity = sparseSgdTotalFOs D μ G ε n := by
  rw [FirstOrderMethod.foComplexity_def, ← sum_sparseSgdStageFOs_eq D μ G ε n]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact stageFoComplexity_sparseSgdFirstOrderMethod D μ (sparseSgdAlpha D G ε)
    (sparseSgdSteps D μ G ε) x₀ (Finset.mem_Icc.mp hi).1

private lemma sgdTraj_congr_queries {n : ℕ} {D : Set H} {μ α : ℝ} {K : ℕ} {x₀ : H}
    {g₁ g₂ : Fin n → H → H} {ω : SparseSgdSampleSpace n (fun _ ↦ K)} {i k : ℕ}
    (hi : 1 ≤ i) (hin : i ≤ n)
    (htrig : sparseSgdTrigger α (sparseSgdPrevBefore α i) i = true) (hk : k ≤ K)
    (hxPrev : sparseSgdOutput D g₁ μ α (fun _ ↦ K) x₀ ω (i - 1) =
      sparseSgdOutput D g₂ μ α (fun _ ↦ K) x₀ ω (i - 1))
    (hag : ∀ τ, 1 ≤ τ → τ ≤ k →
      ∀ q ∈ (sparseSgdFirstOrderMethod D μ α K x₀).queries g₁ i τ ω,
        g₁ q.2 q.1 = g₂ q.2 q.1) :
    let jSeq : ℕ → ℕ := fun s ↦
      if hs : s < K then (ω ⟨i - 1, by omega⟩ ⟨s, hs⟩).1 else 0
    sgdTraj D g₁ (fun s ↦ 2 / (μ * ((s : ℝ) + 2))) i
        (sparseSgdOutput D g₁ μ α (fun _ ↦ K) x₀ ω (i - 1)) jSeq k =
      sgdTraj D g₂ (fun s ↦ 2 / (μ * ((s : ℝ) + 2))) i
        (sparseSgdOutput D g₂ μ α (fun _ ↦ K) x₀ ω (i - 1)) jSeq k := by
  intro jSeq
  induction k with
  | zero => exact hxPrev
  | succ s ih =>
    have hs_lt : s < K := by omega
    have hy := ih (by omega) fun τ hτ₁ hτ ↦ hag τ hτ₁ (by omega)
    have hj_lt : jSeq s < i := by
      dsimp only [jSeq]
      rw [dite_eq_left hs_lt]
      have hlt := (ω ⟨i - 1, by omega⟩ ⟨s, hs_lt⟩).2
      dsimp at hlt
      omega
    rw [sgdTraj_succ, sgdTraj_succ, sgdStep_of_lt D g₁ _ hj_lt hin,
      sgdStep_of_lt D g₂ _ hj_lt hin, ← hy]
    congr 2; congr 1
    have hs_bounds : 1 ≤ s + 1 ∧ s + 1 ≤ K := by omega
    have hmem : (sgdTraj D g₁ (fun r ↦ 2 / (μ * ((r : ℝ) + 2))) i
          (sparseSgdOutput D g₁ μ α (fun _ ↦ K) x₀ ω (i - 1)) jSeq s,
        (⟨jSeq s, hj_lt.trans_le hin⟩ : Fin n)) ∈
        (sparseSgdFirstOrderMethod D μ α K x₀).queries g₁ i (s + 1) ω := by
      classical
      simp [-sparseSgdTrigger_eq_true_iff, sparseSgdFirstOrderMethod, hi, hin, htrig,
        hs_bounds.1, hs_bounds.2, jSeq]
    exact hag (s + 1) (by omega) le_rfl _ hmem

private lemma sparseSgdOutput_congr_queries {n : ℕ} {D : Set H} {μ α : ℝ} {K : ℕ} {x₀ : H}
    {g₁ g₂ : Fin n → H → H} {ω : SparseSgdSampleSpace n (fun _ ↦ K)} {m : ℕ} (hmn : m ≤ n)
    (hag : ∀ m' τ, 1 ≤ m' → m' ≤ m → 1 ≤ τ → τ ≤ K →
      ∀ q ∈ (sparseSgdFirstOrderMethod D μ α K x₀).queries g₁ m' τ ω,
        g₁ q.2 q.1 = g₂ q.2 q.1) :
    sparseSgdOutput D g₁ μ α (fun _ ↦ K) x₀ ω m =
      sparseSgdOutput D g₂ μ α (fun _ ↦ K) x₀ ω m := by
  induction m with
  | zero => rfl
  | succ r ih =>
    have hxPrev := ih (by omega) fun m' τ hm'₁ hm' hτ₁ hτ ↦ hag m' τ hm'₁ (by omega) hτ₁ hτ
    cases htrig : sparseSgdTrigger α (sparseSgdPrevBefore α (r + 1)) (r + 1)
    · rw [sparseSgdOutput_of_trigger_false D g₁ μ α _ x₀ ω (by omega) hmn htrig,
        sparseSgdOutput_of_trigger_false D g₂ μ α _ x₀ ω (by omega) hmn htrig]
      exact hxPrev
    · rw [sparseSgdOutput_of_trigger_true D g₁ μ α _ x₀ ω (by omega) hmn htrig,
        sparseSgdOutput_of_trigger_true D g₂ μ α _ x₀ ω (by omega) hmn htrig,
        weightedSgdOutput_def, weightedSgdOutput_def]
      split_ifs with hK0
      · exact hxPrev
      · congr 1
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hs_lt : s < K := Finset.mem_range.mp hs
        congr 1
        exact sgdTraj_congr_queries (i := r + 1) (k := s) (by omega) hmn htrig (by omega) hxPrev
          fun τ hτ₁ hτ ↦ hag (r + 1) τ (by omega) le_rfl hτ₁ (by omega)

private lemma sparseSgdOutput_mem_previousPoints {n : ℕ} (D : Set H) (μ α : ℝ) (K : ℕ) (x₀ : H)
    (g : Fin n → H → H) (ω : SparseSgdSampleSpace n (fun _ ↦ K)) {m i : ℕ}
    (hmi : m ≤ i - 1) (hmn : m ≤ n) (t : ℕ) :
    sparseSgdOutput D g μ α (fun _ ↦ K) x₀ ω m ∈
      (sparseSgdFirstOrderMethod (n := n) D μ α K x₀).previousPoints g i t ω := by
  induction m with
  | zero => exact FirstOrderMethod.initPoint_mem_previousPoints _ g i t ω
  | succ r ih =>
    cases htrig : sparseSgdTrigger α (sparseSgdPrevBefore α (r + 1)) (r + 1)
    · rw [sparseSgdOutput_of_trigger_false D g μ α _ x₀ ω (by omega) hmn htrig]
      exact ih (by omega) (by omega)
    · have hnum :
          (sparseSgdFirstOrderMethod (n := n) D μ α K x₀).numRounds (r + 1) = K + 1 := by
        simp [-sparseSgdTrigger_eq_true_iff, sparseSgdFirstOrderMethod, htrig]
      have hiter :
          (sparseSgdFirstOrderMethod (n := n) D μ α K x₀).iterates g (r + 1) (K + 1) ω =
            sparseSgdOutput D g μ α (fun _ ↦ K) x₀ ω (r + 1) := by
        have hnot_le : ¬ (K + 1 ≤ K) := by omega
        have hr1 : 1 ≤ r + 1 := by omega
        simp [-sparseSgdTrigger_eq_true_iff, sparseSgdFirstOrderMethod, hr1, hmn, htrig, hnot_le]
      rw [← hiter]
      exact FirstOrderMethod.iterates_mem_previousPoints_of_lt
        (sparseSgdFirstOrderMethod (n := n) D μ α K x₀) g t ω (by omega) hmi (by omega)
        (by rw [hnum])

/-- `sparseSgdFirstOrderMethod D μ α K x₀` is a randomized natural first-order method on any closed
convex constraint set `D` containing `x₀`. -/
theorem isNaturalFirstOrderMethod_sparseSgdFirstOrderMethod {n : ℕ} {D : Set H} {μ α : ℝ}
    {K : ℕ} {x₀ : H} (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) (hx₀ : x₀ ∈ D) :
    IsNaturalFirstOrderMethod D (sparseSgdFirstOrderMethod (n := n) D μ α K x₀) := by
  have hvalid : IsFirstOrderMethodOn D (sparseSgdFirstOrderMethod (n := n) D μ α K x₀) := by
    refine ⟨fun _ ↦ hx₀,
      fun g i _ _ ↦ ⟨fun ω ↦ sparseSgdOutput_mem hD_closed hD_conv g μ α _ hx₀ ω i,
        StronglyMeasurable.of_discrete⟩,
      fun g ω i hi hin t ht₁ ht ↦ ?_,
      fun g₁ g₂ ω i t hi hin ht₁ ht hag ↦ ?_,
      fun g₁ g₂ ω i t hi hin ht₁ ht hag ↦ ?_,
      fun g₁ g₂ ω i hi hin hag ↦ ?_⟩
    · cases htrig : sparseSgdTrigger α (sparseSgdPrevBefore α i) i
      · simp [-sparseSgdTrigger_eq_true_iff, sparseSgdFirstOrderMethod, hi, htrig] at ht; omega
      · have ht_le : t ≤ K + 1 := by
          simpa [-sparseSgdTrigger_eq_true_iff, sparseSgdFirstOrderMethod, hi, htrig] using ht
        by_cases htK : t ≤ K
        · have hxPrev_mem := sparseSgdOutput_mem hD_closed hD_conv g μ α (fun _ ↦ K) hx₀ ω (i - 1)
          simp only [sparseSgdFirstOrderMethod, hi, hin, htrig, ht₁, htK, and_self,
            ↓reduceDIte, ↓reduceIte, Finset.card_singleton, le_rfl, true_and]
          refine ⟨sgdTraj_mem hD_closed hD_conv g _ i hxPrev_mem _ t, fun q hq ↦ ?_⟩
          rw [Finset.mem_singleton] at hq
          subst hq
          refine ⟨sgdTraj_mem hD_closed hD_conv g _ i hxPrev_mem _ (t - 1), ?_⟩
          have ht_lt : t - 1 < K := by omega
          dsimp only
          rw [dite_eq_left ht_lt]
          have hlt := (ω ⟨i - 1, by omega⟩ ⟨t - 1, ht_lt⟩).2
          dsimp at hlt
          omega
        · have ht_eq : t = K + 1 := by omega
          subst ht_eq
          have hnot_le : ¬ (K + 1 ≤ K) := by omega
          simp only [sparseSgdFirstOrderMethod, hi, hin, htrig, hnot_le, and_false, eq_self,
            ↓reduceDIte, ↓reduceIte, Finset.card_empty, le_rfl, Finset.notMem_empty,
            IsEmpty.forall_iff, implies_true, and_self, and_true]
          exact sparseSgdOutput_mem hD_closed hD_conv g μ α (fun _ ↦ K) hx₀ ω i
    · cases htrig : sparseSgdTrigger α (sparseSgdPrevBefore α i) i
      · simp [-sparseSgdTrigger_eq_true_iff, sparseSgdFirstOrderMethod, hi, htrig]
      · by_cases htK : t ≤ K
        · have hxPrev :
              sparseSgdOutput D g₁ μ α (fun _ ↦ K) x₀ ω (i - 1) =
                sparseSgdOutput D g₂ μ α (fun _ ↦ K) x₀ ω (i - 1) :=
            sparseSgdOutput_congr_queries (by omega) fun m' τ hm'₁ hm' hτ₁ hτ ↦ by
              by_cases htrig' : sparseSgdTrigger α (sparseSgdPrevBefore α m') m' = true
              · have hnum' :
                    (sparseSgdFirstOrderMethod (n := n) D μ α K x₀).numRounds m' = K + 1 := by
                  simp [-sparseSgdTrigger_eq_true_iff, sparseSgdFirstOrderMethod, hm'₁, htrig']
                exact hag m' τ (Or.inl ⟨hm'₁, by omega, hτ₁, by rw [hnum']; omega⟩)
              · intro q hq
                simp [-sparseSgdTrigger_eq_true_iff, sparseSgdFirstOrderMethod, hm'₁, htrig'] at hq
          have hy := sgdTraj_congr_queries hi hin htrig (k := t - 1) (by omega) hxPrev
            fun τ hτ₁ hτ ↦ hag i τ (Or.inr ⟨rfl, hτ₁, by omega⟩)
          simp only [sparseSgdFirstOrderMethod, hi, hin, htrig, ht₁, htK, and_self, ↓reduceDIte]
          congr 1; congr 1
        · simp [-sparseSgdTrigger_eq_true_iff, sparseSgdFirstOrderMethod, hi, hin, htrig, htK]
    · cases htrig : sparseSgdTrigger α (sparseSgdPrevBefore α i) i
      · simp [-sparseSgdTrigger_eq_true_iff, sparseSgdFirstOrderMethod, hi, htrig]
      · have ht_le : t ≤ K + 1 := by
          simpa [-sparseSgdTrigger_eq_true_iff, sparseSgdFirstOrderMethod, hi, htrig] using ht
        have hxPrev :
            sparseSgdOutput D g₁ μ α (fun _ ↦ K) x₀ ω (i - 1) =
              sparseSgdOutput D g₂ μ α (fun _ ↦ K) x₀ ω (i - 1) :=
          sparseSgdOutput_congr_queries (by omega) fun m' τ hm'₁ hm' hτ₁ hτ ↦ by
            by_cases htrig' : sparseSgdTrigger α (sparseSgdPrevBefore α m') m' = true
            · have hnum' :
                  (sparseSgdFirstOrderMethod (n := n) D μ α K x₀).numRounds m' = K + 1 := by
                simp [-sparseSgdTrigger_eq_true_iff, sparseSgdFirstOrderMethod, hm'₁, htrig']
              exact hag m' τ (Or.inl ⟨hm'₁, by omega, hτ₁, by rw [hnum']; omega⟩)
            · intro q hq
              simp [-sparseSgdTrigger_eq_true_iff, sparseSgdFirstOrderMethod, hm'₁, htrig'] at hq
        by_cases htK : t ≤ K
        · have hy := sgdTraj_congr_queries hi hin htrig htK hxPrev
            fun τ hτ₁ hτ ↦ hag i τ (Or.inr ⟨rfl, hτ₁, hτ⟩)
          simp only [sparseSgdFirstOrderMethod, hi, hin, htrig, ht₁, htK, and_self,
            ↓reduceDIte, ↓reduceIte]
          exact hy
        · have ht_eq : t = K + 1 := by omega
          subst ht_eq
          have hnot_le : ¬ (K + 1 ≤ K) := by omega
          have hout_i :
              sparseSgdOutput D g₁ μ α (fun _ ↦ K) x₀ ω i =
                sparseSgdOutput D g₂ μ α (fun _ ↦ K) x₀ ω i :=
            sparseSgdOutput_congr_queries hin fun m' τ hm'₁ hm' hτ₁ hτ ↦ by
              rcases eq_or_lt_of_le hm' with rfl | hm'_lt
              · exact hag m' τ (Or.inr ⟨rfl, hτ₁, by omega⟩)
              · by_cases htrig' : sparseSgdTrigger α (sparseSgdPrevBefore α m') m' = true
                · have hnum' :
                      (sparseSgdFirstOrderMethod (n := n) D μ α K x₀).numRounds m' = K + 1 := by
                    simp [-sparseSgdTrigger_eq_true_iff, sparseSgdFirstOrderMethod, hm'₁, htrig']
                  exact hag m' τ (Or.inl ⟨hm'₁, hm'_lt, hτ₁, by rw [hnum']; omega⟩)
                · intro q hq
                  simp [-sparseSgdTrigger_eq_true_iff, sparseSgdFirstOrderMethod, hm'₁,
                    htrig'] at hq
          simp [-sparseSgdTrigger_eq_true_iff, sparseSgdFirstOrderMethod, hi, hin, htrig,
            hnot_le, hout_i]
    · exact sparseSgdOutput_congr_queries (K := K) hin fun m' τ hm'₁ hm' hτ₁ hτ ↦ by
        by_cases htrig' : sparseSgdTrigger α (sparseSgdPrevBefore α m') m' = true
        · have hnum' :
              (sparseSgdFirstOrderMethod (n := n) D μ α K x₀).numRounds m' = K + 1 := by
            simp [-sparseSgdTrigger_eq_true_iff, sparseSgdFirstOrderMethod, hm'₁, htrig']
          exact hag m' τ hm'₁ hm' hτ₁ (by rw [hnum']; omega)
        · intro q hq
          simp [-sparseSgdTrigger_eq_true_iff, sparseSgdFirstOrderMethod, hm'₁, htrig'] at hq
  refine ⟨hvalid, fun g ω i hi hin ↦ ⟨fun t ht₁ ht ↦ ⟨?_, ?_⟩, ?_⟩⟩
  · intro q hq
    cases htrig : sparseSgdTrigger α (sparseSgdPrevBefore α i) i
    · simp [-sparseSgdTrigger_eq_true_iff, sparseSgdFirstOrderMethod, hi, htrig] at hq
    · by_cases htK : t ≤ K
      · simp only [sparseSgdFirstOrderMethod, hi, hin, htrig, ht₁, htK, and_self,
          ↓reduceDIte, Finset.mem_singleton] at hq
        subst hq
        refine ⟨?_, ?_⟩
        · have ht_lt : t - 1 < K := by omega
          dsimp only
          rw [dite_eq_left ht_lt]
          have hlt := (ω ⟨i - 1, by omega⟩ ⟨t - 1, ht_lt⟩).2
          dsimp at hlt
          omega
        · rcases eq_or_lt_of_le ht₁ with rfl | ht₂
          · simpa using sparseSgdOutput_mem_previousPoints D μ α K x₀ g ω
              (m := i - 1) (i := i) le_rfl (by omega) 0
          · have ht_prev : 1 ≤ t - 1 ∧ t - 1 ≤ K := by omega
            have hiter_prev :
                (sparseSgdFirstOrderMethod (n := n) D μ α K x₀).iterates g i (t - 1) ω =
                  sgdTraj D g (fun s ↦ 2 / (μ * ((s : ℝ) + 2))) i
                    (sparseSgdOutput D g μ α (fun _ ↦ K) x₀ ω (i - 1))
                    (fun s ↦ if hs : s < K then (ω ⟨i - 1, by omega⟩ ⟨s, hs⟩).1 else 0)
                    (t - 1) := by
              simp [-sparseSgdTrigger_eq_true_iff, sparseSgdFirstOrderMethod, hi, hin, htrig,
                ht_prev.1, ht_prev.2]
            rw [← hiter_prev]
            exact FirstOrderMethod.iterates_mem_previousPoints_self
              (sparseSgdFirstOrderMethod (n := n) D μ α K x₀) g i ω ht_prev.1 le_rfl
      · simp [-sparseSgdTrigger_eq_true_iff, sparseSgdFirstOrderMethod, hi, hin, htrig, htK] at hq
  · cases htrig : sparseSgdTrigger α (sparseSgdPrevBefore α i) i
    · simp [-sparseSgdTrigger_eq_true_iff, sparseSgdFirstOrderMethod, hi, htrig] at ht; omega
    · have ht_le : t ≤ K + 1 := by
        simpa [-sparseSgdTrigger_eq_true_iff, sparseSgdFirstOrderMethod, hi, htrig] using ht
      let xPrev := sparseSgdOutput D g μ α (fun _ ↦ K) x₀ ω (i - 1)
      let jSeq : ℕ → ℕ := fun s ↦
        if hs : s < K then (ω ⟨i - 1, by omega⟩ ⟨s, hs⟩).1 else 0
      let η : ℕ → ℝ := fun s ↦ 2 / (μ * ((s : ℝ) + 2))
      by_cases htK : t ≤ K
      · let y := sgdTraj D g η i xPrev jSeq (t - 1)
        have ht_lt : t - 1 < K := by omega
        have hj_lt : jSeq (t - 1) < i := by
          dsimp only [jSeq]
          rw [dite_eq_left ht_lt]
          have hlt := (ω ⟨i - 1, by omega⟩ ⟨t - 1, ht_lt⟩).2
          dsimp at hlt
          omega
        let j : Fin n := ⟨jSeq (t - 1), hj_lt.trans_le hin⟩
        have hy_pp :
            y ∈ (sparseSgdFirstOrderMethod (n := n) D μ α K x₀).previousPoints g i (t - 1) ω := by
          rcases eq_or_lt_of_le ht₁ with rfl | ht₂
          · simpa [y, xPrev] using sparseSgdOutput_mem_previousPoints D μ α K x₀ g ω
              (m := i - 1) (i := i) le_rfl (by omega) 0
          · have ht_prev : 1 ≤ t - 1 ∧ t - 1 ≤ K := by omega
            have hiter_prev :
                (sparseSgdFirstOrderMethod (n := n) D μ α K x₀).iterates g i (t - 1) ω = y := by
              simp [-sparseSgdTrigger_eq_true_iff, sparseSgdFirstOrderMethod, hi, hin, htrig,
                ht_prev.1, ht_prev.2, y, xPrev, jSeq, η]
            rw [← hiter_prev]
            exact FirstOrderMethod.iterates_mem_previousPoints_self
              (sparseSgdFirstOrderMethod (n := n) D μ α K x₀) g i ω ht_prev.1 le_rfl
        have hq_mem :
            (y, j) ∈ (sparseSgdFirstOrderMethod (n := n) D μ α K x₀).queries g i t ω := by
          classical
          simp [-sparseSgdTrigger_eq_true_iff, sparseSgdFirstOrderMethod, hi, hin, htrig,
            ht₁, htK, y, xPrev, jSeq, η, j]
        have hiter_eq :
            (sparseSgdFirstOrderMethod (n := n) D μ α K x₀).iterates g i t ω =
              metricProj D (y - (η (t - 1)) • g j y) := by
          have h1 :
              (sparseSgdFirstOrderMethod (n := n) D μ α K x₀).iterates g i t ω =
                sgdTraj D g η i xPrev jSeq t := by
            simp [-sparseSgdTrigger_eq_true_iff, sparseSgdFirstOrderMethod, hi, hin, htrig,
              ht₁, htK, xPrev, jSeq, η]
          rw [h1]
          cases t with
          | zero => omega
          | succ s =>
            have hj_s : jSeq s < i := hj_lt
            change sgdTraj D g η i xPrev jSeq (s + 1) =
              metricProj D (sgdTraj D g η i xPrev jSeq s -
                η s • g ⟨jSeq s, hj_s.trans_le hin⟩ (sgdTraj D g η i xPrev jSeq s))
            rw [sgdTraj_succ, sgdStep_of_lt D g (η s) hj_s hin]
        rw [hiter_eq]
        refine ⟨y - (η (t - 1)) • g j y, Submodule.sub_mem _
          (Submodule.subset_span (Or.inr hy_pp))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ?_))), rfl⟩
        simp only [mem_iUnion, mem_singleton_iff]
        exact ⟨(y, j), hq_mem, rfl⟩
      · have ht_eq : t = K + 1 := by omega
        subst ht_eq
        have hnot_le : ¬ (K + 1 ≤ K) := by omega
        have hiter_eq :
            (sparseSgdFirstOrderMethod (n := n) D μ α K x₀).iterates g i (K + 1) ω =
              sparseSgdOutput D g μ α (fun _ ↦ K) x₀ ω i := by
          simp [-sparseSgdTrigger_eq_true_iff, sparseSgdFirstOrderMethod, hi, hin, htrig, hnot_le]
        rw [hiter_eq, Nat.add_sub_cancel]
        have hout_mem_D : sparseSgdOutput D g μ α (fun _ ↦ K) x₀ ω i ∈ D :=
          sparseSgdOutput_mem hD_closed hD_conv g μ α (fun _ ↦ K) hx₀ ω i
        refine ⟨sparseSgdOutput D g μ α (fun _ ↦ K) x₀ ω i, ?_, metricProj_eq_self hout_mem_D⟩
        rw [sparseSgdOutput_of_trigger_true D g μ α (fun _ ↦ K) x₀ ω hi hin htrig,
          weightedSgdOutput_def]
        rcases Nat.eq_zero_or_pos K with rfl | hK_pos
        · simp only [↓reduceIte]
          exact Submodule.subset_span
            (Or.inr (sparseSgdOutput_mem_previousPoints D μ α 0 x₀ g ω
              (m := i - 1) (i := i) le_rfl (by omega) 0))
        · rw [ite_eq_right hK_pos.ne']
          refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun s hs ↦ Submodule.smul_mem _ _ ?_)
          have hs_lt : s < K := Finset.mem_range.mp hs
          rcases Nat.eq_zero_or_pos s with rfl | hs_pos
          · rw [sgdTraj_zero]
            exact Submodule.subset_span
              (Or.inr (sparseSgdOutput_mem_previousPoints D μ α K x₀ g ω
                (m := i - 1) (i := i) le_rfl (by omega) K))
          · have hs_bounds : 1 ≤ s ∧ s ≤ K := by omega
            have hiter_s :
                (sparseSgdFirstOrderMethod (n := n) D μ α K x₀).iterates g i s ω =
                  sgdTraj D g η i xPrev jSeq s := by
              simp [-sparseSgdTrigger_eq_true_iff, sparseSgdFirstOrderMethod, hi, hin, htrig,
                hs_bounds.1, hs_bounds.2, xPrev, jSeq, η]
            refine Submodule.subset_span (Or.inr ?_)
            change sgdTraj D g η i xPrev jSeq s ∈
              (sparseSgdFirstOrderMethod (n := n) D μ α K x₀).previousPoints g i K ω
            rw [← hiter_s]
            exact FirstOrderMethod.iterates_mem_previousPoints_self
              (sparseSgdFirstOrderMethod (n := n) D μ α K x₀) g i ω hs_pos hs_bounds.2
  · have hout_pp :
        (sparseSgdFirstOrderMethod (n := n) D μ α K x₀).output g i ω ∈
          (sparseSgdFirstOrderMethod (n := n) D μ α K x₀).previousPoints g i
            ((sparseSgdFirstOrderMethod (n := n) D μ α K x₀).numRounds i) ω := by
      cases htrig : sparseSgdTrigger α (sparseSgdPrevBefore α i) i
      · change sparseSgdOutput D g μ α (fun _ ↦ K) x₀ ω i ∈ _
        rw [sparseSgdOutput_of_trigger_false D g μ α _ x₀ ω hi hin htrig]
        exact sparseSgdOutput_mem_previousPoints D μ α K x₀ g ω
          (m := i - 1) (i := i) le_rfl (by omega) _
      · have hnum :
            (sparseSgdFirstOrderMethod (n := n) D μ α K x₀).numRounds i = K + 1 := by
          simp [-sparseSgdTrigger_eq_true_iff, sparseSgdFirstOrderMethod, hi, htrig]
        have hnot_le : ¬ (K + 1 ≤ K) := by omega
        have hiter_end :
            (sparseSgdFirstOrderMethod (n := n) D μ α K x₀).iterates g i (K + 1) ω =
              (sparseSgdFirstOrderMethod (n := n) D μ α K x₀).output g i ω := by
          simp [-sparseSgdTrigger_eq_true_iff, sparseSgdFirstOrderMethod, hi, hin, htrig, hnot_le]
        rw [hnum, ← hiter_end]
        exact FirstOrderMethod.iterates_mem_previousPoints_self
          (sparseSgdFirstOrderMethod (n := n) D μ α K x₀) g i ω (by omega) le_rfl
    exact ⟨(sparseSgdFirstOrderMethod (n := n) D μ α K x₀).output g i ω,
      Submodule.subset_span hout_pp,
      metricProj_eq_self (hvalid.output_mem g hi hin ω)⟩

/-- Instance-oblivious existential realization of `SGD-sparse` as a randomized natural first-order
method: for any compact convex `D`, `x₀ ∈ D`, parameters `μ, G : ℝ`, `2 ≤ n`, and `0 < ε`, a single
natural first-order method `A` initialized at `x₀` simultaneously achieves expected continual
`ε`-optimality and `foComplexity ≤ 48 * (G ^ 3 * Metric.diam D * Real.log n / (μ * ε ^ 2))` across
all `(μ, L, G)`-regular component families `f : Fin n → H → ℝ`. -/
theorem exists_uniform_sparseSgd_naturalFirstOrderMethod {n : ℕ} {D : Set H}
    (hD_comp : IsCompact D) (hD_conv : Convex ℝ D) (μ G : ℝ)
    (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) {x₀ : H} (hx₀ : x₀ ∈ D) :
    ∃ A : FirstOrderMethod (SparseSgdSampleSpace n (fun _ ↦ sparseSgdSteps D μ G ε)) H n,
      IsNaturalFirstOrderMethod D A ∧
        (∀ ω, A.initPoint ω = x₀) ∧
        ∀ (L : ℝ) (f : Fin n → H → ℝ),
          (∀ j : Fin n, IsContinualComponent D μ L G (f j)) →
          IsExpectedEpsOptimalContinualSeq
              (sparseSgdMeasure n (fun _ ↦ sparseSgdSteps D μ G ε)) D f ε
              (fun i ω ↦ A.output (fun j ↦ gradient (f j)) i ω) ∧
            (A.foComplexity : ℝ) ≤
              48 * (G ^ 3 * Metric.diam D * Real.log (n : ℝ) / (μ * ε ^ 2)) := by
  refine ⟨sparseSgdFirstOrderMethod D μ (sparseSgdAlpha D G ε) (sparseSgdSteps D μ G ε) x₀,
    isNaturalFirstOrderMethod_sparseSgdFirstOrderMethod hD_comp.isClosed hD_conv hx₀,
    fun _ ↦ rfl, fun L f hf ↦ ?_⟩
  rw [foComplexity_sparseSgdFirstOrderMethod]
  exact sparseSgd_continual_guarantees hD_comp hf hn hε hx₀

/-- Existential natural first-order method guarantee of `SGD-sparse` over `2 ≤ n` stages with
`0 < ε` and `x₀ ∈ D`: there exists a randomized natural first-order method `A` achieving expected
continual `ε`-optimality under `sparseSgdMeasure` with total FO complexity at most
`48 * (G ^ 3 * Metric.diam D * Real.log n / (μ * ε ^ 2))`. -/
theorem exists_sparseSgd_naturalFirstOrderMethod {n : ℕ} {D : Set H} {μ L G ε : ℝ}
    {f : Fin n → H → ℝ} (hD_comp : IsCompact D)
    (hf : ∀ j : Fin n, IsContinualComponent D μ L G (f j)) (hn : 2 ≤ n) (hε : 0 < ε)
    {x₀ : H} (hx₀ : x₀ ∈ D) :
    ∃ A : FirstOrderMethod (SparseSgdSampleSpace n (fun _ ↦ sparseSgdSteps D μ G ε)) H n,
      IsNaturalFirstOrderMethod D A ∧
        IsExpectedEpsOptimalContinualSeq
          (sparseSgdMeasure n (fun _ ↦ sparseSgdSteps D μ G ε)) D f ε
          (fun i ω ↦ A.output (fun j ↦ gradient (f j)) i ω) ∧
        (A.foComplexity : ℝ) ≤
          48 * (G ^ 3 * Metric.diam D * Real.log (n : ℝ) / (μ * ε ^ 2)) := by
  obtain ⟨A, hnat, _, hguar⟩ := exists_uniform_sparseSgd_naturalFirstOrderMethod
    hD_comp (hf ⟨0, by omega⟩).convex_domain μ G hn hε hx₀
  exact ⟨A, hnat, hguar L f hf⟩

end SparseSgdRealization

/-! ### Initial-point-parameterized oracle lower bounds for natural methods -/

section GeneralInitLowerBounds

/-- Impossibility of subquadratic logarithmic continual natural methods parameterized by an
arbitrary feasible initial point `x₀ ∈ unitHypercube 2`: for any `0 < α` and `0 < C`, no family
`A n ε x₀` of natural first-order methods on `unitHypercube 2` with `initPoint = x₀` achieves
expected `ε`-optimality on all `(2, 6, 6 * √2)` continual sequences across `2 ≤ n` and
`ε ∈ (0, 1)` with `foComplexity ≤ C * n^(2 - α) * log(1 / ε)`. -/
theorem not_exists_natural_subquadratic_log_of_forall_init
    {Ω : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) → Type*} [∀ n ε x₀, MeasurableSpace (Ω n ε x₀)]
    (P : ∀ n ε x₀, Measure (Ω n ε x₀)) [∀ n ε x₀, IsProbabilityMeasure (P n ε x₀)]
    {α C : ℝ} (hα : 0 < α) (hC : 0 < C) :
    ¬ ∃ A : ∀ (n : ℕ) (ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)),
          FirstOrderMethod (Ω n ε x₀) (EuclideanSpace ℝ (Fin 2)) n,
        ∀ n, 2 ≤ n → ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ x₀ ∈ unitHypercube 2,
          IsNaturalFirstOrderMethod (unitHypercube 2) (A n ε x₀) ∧
            (∀ ω, (A n ε x₀).initPoint ω = x₀) ∧
            ((A n ε x₀).foComplexity : ℝ) ≤ C * (n : ℝ) ^ (2 - α) * Real.log (1 / ε) ∧
            ∀ f : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ,
              (∀ ℓ : Fin n, IsContinualComponent (unitHypercube 2) 2 6 (6 * Real.sqrt 2) (f ℓ)) →
              IsExpectedEpsOptimalContinualSeq (P n ε x₀) (unitHypercube 2) f ε
                (fun i ω ↦ (A n ε x₀).output (fun ℓ ↦ gradient (f ℓ)) i ω) := by
  rintro ⟨A, hA⟩
  exact not_exists_natural_subquadratic_log (fun n ε ↦ P n ε 0) hα hC
    ⟨fun n ε ↦ A n ε 0, fun n hn ε hε ↦ hA n hn ε hε 0 (zero_mem_unitHypercube 2)⟩

/-- Impossibility of `O(n / ε^α)` (`α < 1 / 4`) continual natural methods parameterized by an
arbitrary feasible initial point `x₀ ∈ unitHypercube 2`: for any `α < 1 / 4` and `0 < C`, no family
`A n ε x₀` of natural first-order methods on `unitHypercube 2` with `initPoint = x₀` achieves
expected `ε`-optimality on all `(2, 6, 6 * √2)` continual sequences across `2 ≤ n` and
`ε ∈ (0, 1)` with `foComplexity ≤ C * n / ε^α`. -/
theorem not_exists_natural_linear_subfourth_power_of_forall_init
    {Ω : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) → Type*} [∀ n ε x₀, MeasurableSpace (Ω n ε x₀)]
    (P : ∀ n ε x₀, Measure (Ω n ε x₀)) [∀ n ε x₀, IsProbabilityMeasure (P n ε x₀)]
    {α C : ℝ} (hα : α < 1 / 4) (hC : 0 < C) :
    ¬ ∃ A : ∀ (n : ℕ) (ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)),
          FirstOrderMethod (Ω n ε x₀) (EuclideanSpace ℝ (Fin 2)) n,
        ∀ n, 2 ≤ n → ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ x₀ ∈ unitHypercube 2,
          IsNaturalFirstOrderMethod (unitHypercube 2) (A n ε x₀) ∧
            (∀ ω, (A n ε x₀).initPoint ω = x₀) ∧
            ((A n ε x₀).foComplexity : ℝ) ≤ C * (n : ℝ) / ε ^ α ∧
            ∀ f : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ,
              (∀ ℓ : Fin n, IsContinualComponent (unitHypercube 2) 2 6 (6 * Real.sqrt 2) (f ℓ)) →
              IsExpectedEpsOptimalContinualSeq (P n ε x₀) (unitHypercube 2) f ε
                (fun i ω ↦ (A n ε x₀).output (fun ℓ ↦ gradient (f ℓ)) i ω) := by
  rintro ⟨A, hA⟩
  exact not_exists_natural_linear_subfourth_power (fun n ε ↦ P n ε 0) hα hC
    ⟨fun n ε ↦ A n ε 0, fun n hn ε hε ↦ hA n hn ε hε 0 (zero_mem_unitHypercube 2)⟩

/-- Combined oracle-complexity impossibility theorem for continual natural first-order method
families parameterized by any feasible initial point `x₀ ∈ unitHypercube 2`: neither
`O(n^(2 - α) * log(1 / ε))` for any `0 < α` nor `O(n / ε^α)` for any `α < 1 / 4` is achievable. -/
theorem impossibility_natural_first_order_of_forall_init
    {Ω : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) → Type*} [∀ n ε x₀, MeasurableSpace (Ω n ε x₀)]
    (P : ∀ n ε x₀, Measure (Ω n ε x₀)) [∀ n ε x₀, IsProbabilityMeasure (P n ε x₀)] :
    (∀ α > (0 : ℝ), ∀ C > (0 : ℝ),
      ¬ ∃ A : ∀ (n : ℕ) (ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)),
            FirstOrderMethod (Ω n ε x₀) (EuclideanSpace ℝ (Fin 2)) n,
          ∀ n, 2 ≤ n → ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ x₀ ∈ unitHypercube 2,
            IsNaturalFirstOrderMethod (unitHypercube 2) (A n ε x₀) ∧
              (∀ ω, (A n ε x₀).initPoint ω = x₀) ∧
              ((A n ε x₀).foComplexity : ℝ) ≤ C * (n : ℝ) ^ (2 - α) * Real.log (1 / ε) ∧
              ∀ f : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ,
                (∀ ℓ : Fin n, IsContinualComponent (unitHypercube 2) 2 6 (6 * Real.sqrt 2) (f ℓ)) →
                IsExpectedEpsOptimalContinualSeq (P n ε x₀) (unitHypercube 2) f ε
                  (fun i ω ↦ (A n ε x₀).output (fun ℓ ↦ gradient (f ℓ)) i ω)) ∧
      (∀ α < (1 / 4 : ℝ), ∀ C > (0 : ℝ),
        ¬ ∃ A : ∀ (n : ℕ) (ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)),
              FirstOrderMethod (Ω n ε x₀) (EuclideanSpace ℝ (Fin 2)) n,
            ∀ n, 2 ≤ n → ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ x₀ ∈ unitHypercube 2,
              IsNaturalFirstOrderMethod (unitHypercube 2) (A n ε x₀) ∧
                (∀ ω, (A n ε x₀).initPoint ω = x₀) ∧
                ((A n ε x₀).foComplexity : ℝ) ≤ C * (n : ℝ) / ε ^ α ∧
                ∀ f : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ,
                  (∀ ℓ : Fin n,
                    IsContinualComponent (unitHypercube 2) 2 6 (6 * Real.sqrt 2) (f ℓ)) →
                  IsExpectedEpsOptimalContinualSeq (P n ε x₀) (unitHypercube 2) f ε
                    (fun i ω ↦ (A n ε x₀).output (fun ℓ ↦ gradient (f ℓ)) i ω)) :=
  ⟨fun _ hα _ hC ↦ not_exists_natural_subquadratic_log_of_forall_init P hα hC,
    fun _ hα _ hC ↦ not_exists_natural_linear_subfourth_power_of_forall_init P hα hC⟩

end GeneralInitLowerBounds

end Papers.arxiv_2406_04731
