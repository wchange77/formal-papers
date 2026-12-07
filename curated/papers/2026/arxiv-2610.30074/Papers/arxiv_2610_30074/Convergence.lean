module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanmin Li, Yury Demidovich, Peter
   Richtárik, "Parallel AI Agent Collaboration as Graph-Structured Distributed Block
   Optimization", arXiv:2610.30074 (v1), https://arxiv.org/abs/2610.30074. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30074.Defs
public import Papers.arxiv_2610_30074.Integration
public import PaperLib.Combinatorics.FractionalColoring.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic

/-!
# Global Convergence from Local Progress

Formalization of Section 4 (`sec:theory`) and Appendix G (`app:proofs`, Proof of Theorem 5)
from Hanmin Li, Yury Demidovich, and Peter Richtárik, *Parallel AI Agent Collaboration as
Graph-Structured Distributed Block Optimization* (`arXiv:2610.30074v1`), using standard
Lean axioms.

## Main declarations

- **Assignment distribution and coverage** (`eq:coverage`): `IsProbDist`, `marginalAssignProb`,
  `blockCoverage`, `blockCoverage_eq_sum_matching`, `sum_blockCoverage_mul`, `minCoverage`.
- **Contraction parameter** (`eq:theta`): `contractionFactor`, `contractionFactor_nonneg`,
  `contractionFactor_le_one`, `contractionFactor_eq_div_fractionalChromaticNumber`.
- **Assumptions 2--3 and conditional assignment law**: `CondAssignDist`, `CondLocalImprove`
  (`ass:oracle`, `eq:oracle`), `BlockErrorBound` (`ass:error`, `eq:error`).
- **Conditional-expectation recursion** (`app:proofs`): `expected_local_progress` (`eq:drift`),
  `condExp_objGap_succ_le` (`eq:recursion`), `integral_objGap_succ_le` (`eq:mean-recursion`),
  `integral_objGap_le_pow` (`eq:induction`).
- **Geometric convergence** (`thm:rate`, `eq:rate`): `geometricConvergence_safe`,
  `geometricConvergence_optimistic`, `geometricConvergence_optimisticRound`, and the
  optimal-fractional and ordinary-coloring specializations.

## Source correspondence

- `main.tex` (`sec:theory`: `ass:oracle`, `ass:error`,
  `eq:coverage`, `eq:theta`, `thm:rate`; `app:proofs`: `eq:drift`, `eq:recursion`,
  `eq:mean-recursion`, `eq:induction`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_30074

open Finset
open MeasureTheory (Measure)
open scoped MeasureTheory

/-! ### 1. Assignment Distribution and Block Coverage -/

section Coverage

variable {I B : Type*}

/-- A probability distribution $p = (p_{\mathcal{M}})_{\mathcal{M} \in \mathfrak{M}}$ over
the finite set of agent--block matchings. -/
def IsProbDist [Fintype (Matching I B)] (p : Matching I B → ℝ) : Prop :=
  (∀ m, 0 ≤ p m) ∧ ∑ m, p m = 1

theorem isProbDist_def [Fintype (Matching I B)] (p : Matching I B → ℝ) :
    IsProbDist p ↔ (∀ m, 0 ≤ p m) ∧ ∑ m, p m = 1 :=
  Iff.rfl

theorem IsProbDist.nonneg [Fintype (Matching I B)] {p : Matching I B → ℝ} (hp : IsProbDist p)
    (m : Matching I B) : 0 ≤ p m := hp.1 m

theorem IsProbDist.sum_eq_one [Fintype (Matching I B)] {p : Matching I B → ℝ}
    (hp : IsProbDist p) : ∑ m, p m = 1 := hp.2

theorem IsProbDist.le_one [Fintype (Matching I B)] {p : Matching I B → ℝ} (hp : IsProbDist p)
    (m : Matching I B) : p m ≤ 1 :=
  (Finset.single_le_sum (fun m' _ ↦ hp.nonneg m') (mem_univ m)).trans_eq hp.sum_eq_one

private lemma sum_finset_ite_snd_eq [Fintype I] [DecidableEq I] [DecidableEq B]
    (η : I → B → ℝ) (S : Finset (I × B)) (b : B) :
    ∑ i : I, (if (i, b) ∈ S then η i b else 0) =
      ∑ pair ∈ S, if pair.2 = b then η pair.1 b else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij (fun i ↦ (i, b))
    (fun i hi ↦ mem_filter.mpr ⟨(mem_filter.mp hi).2, rfl⟩)
    (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).1)
    (fun pair hp ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨hpS, hpb⟩ := mem_filter.mp hp
  have hpair_eq : (pair.1, b) = pair := Prod.ext rfl hpb.symm
  exact ⟨pair.1, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hpair_eq.symm ▸ hpS⟩), hpair_eq⟩

section MarginalAndBlock

variable [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]

/-- The marginal probability $q_{ib} = \sum_{\mathcal{M} \ni (i, b)} p_{\mathcal{M}}$ that
agent `i` is assigned to block `b` under `p` (eq. (19)). -/
noncomputable def marginalAssignProb (p : Matching I B → ℝ) (i : I) (b : B) : ℝ :=
  ∑ m : Matching I B, if (i, b) ∈ m.1 then p m else 0

theorem marginalAssignProb_def (p : Matching I B → ℝ) (i : I) (b : B) :
    marginalAssignProb p i b = ∑ m : Matching I B, if (i, b) ∈ m.1 then p m else 0 := by rfl

theorem marginalAssignProb_nonneg {p : Matching I B → ℝ} (hp : ∀ m, 0 ≤ p m) (i : I) (b : B) :
    0 ≤ marginalAssignProb p i b := by
  rw [marginalAssignProb_def]
  exact Finset.sum_nonneg fun m _ ↦ by split_ifs <;> [exact hp m; exact le_rfl]

theorem sum_marginalAssignProb_le_sum {p : Matching I B → ℝ} (hp : ∀ m, 0 ≤ p m) (b : B) :
    ∑ i : I, marginalAssignProb p i b ≤ ∑ m : Matching I B, p m := by
  simp_rw [marginalAssignProb_def]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun i : I ↦ (i, b) ∈ m.1)).card ≤ 1 :=
    Finset.card_le_one.mpr fun i₁ h₁ i₂ h₂ ↦
      m.2.fst_eq_of_snd_eq (mem_filter.mp h₁).2 (mem_filter.mp h₂).2 rfl
  have hcard_r : ((Finset.univ.filter (fun i : I ↦ (i, b) ∈ m.1)).card : ℝ) ≤ 1 := by
    exact_mod_cast hcard
  exact (mul_le_mul_of_nonneg_right hcard_r (hp m)).trans_eq (one_mul _)

theorem sum_marginalAssignProb_le_one {p : Matching I B → ℝ} (hp : IsProbDist p) (b : B) :
    ∑ i : I, marginalAssignProb p i b ≤ 1 :=
  (sum_marginalAssignProb_le_sum hp.nonneg b).trans_eq hp.sum_eq_one

/-- The block coverage factor $a_b = \sum_i q_{ib} \eta_{ib}$ measuring the expected
guaranteed fraction of $D_b(x^k)$ recovered for block `b` (eq. (19)). -/
noncomputable def blockCoverage (η : I → B → ℝ) (p : Matching I B → ℝ) (b : B) : ℝ :=
  ∑ i : I, marginalAssignProb p i b * η i b

theorem blockCoverage_def (η : I → B → ℝ) (p : Matching I B → ℝ) (b : B) :
    blockCoverage η p b = ∑ i : I, marginalAssignProb p i b * η i b := by rfl

theorem blockCoverage_eq_sum_matching (η : I → B → ℝ) (p : Matching I B → ℝ) (b : B) :
    blockCoverage η p b =
      ∑ m : Matching I B, p m * ∑ pair ∈ m.1, if pair.2 = b then η pair.1 b else 0 := by
  simp_rw [blockCoverage_def, marginalAssignProb_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← sum_finset_ite_snd_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

theorem sum_blockCoverage_mul (η : I → B → ℝ) (p : Matching I B → ℝ) (D : B → ℝ) :
    ∑ b : B, blockCoverage η p b * D b =
      ∑ m : Matching I B, p m * ∑ pair ∈ m.1, η pair.1 pair.2 * D pair.2 := by
  simp_rw [blockCoverage_eq_sum_matching, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  refine congrArg (p m * ·) ?_
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun pair _ ↦ ?_
  have hite :
      ∑ b : B, (if pair.2 = b then η pair.1 b else 0) * D b =
        ∑ b : B, if pair.2 = b then η pair.1 b * D b else 0 :=
    Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> simp
  rw [hite, Finset.sum_ite_eq Finset.univ pair.2]
  simp

theorem blockCoverage_nonneg {η : I → B → ℝ} {p : Matching I B → ℝ} (hp : IsProbDist p)
    (hη : ∀ i b, η i b ∈ Set.Icc (0 : ℝ) 1) (b : B) : 0 ≤ blockCoverage η p b := by
  rw [blockCoverage_def]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (marginalAssignProb_nonneg hp.nonneg i b) (hη i b).1

theorem blockCoverage_le_one {η : I → B → ℝ} {p : Matching I B → ℝ} (hp : IsProbDist p)
    (hη : ∀ i b, η i b ∈ Set.Icc (0 : ℝ) 1) (b : B) : blockCoverage η p b ≤ 1 := by
  rw [blockCoverage_def]
  exact (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hη i b).2
    (marginalAssignProb_nonneg hp.nonneg i b)).trans <| by
      simpa using sum_marginalAssignProb_le_one hp b

variable [Nonempty B]

/-- The worst-case block coverage factor $a = \min_{b \in B} a_b$ (eq. (19)). -/
noncomputable def minCoverage (η : I → B → ℝ) (p : Matching I B → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (blockCoverage η p)

theorem minCoverage_def (η : I → B → ℝ) (p : Matching I B → ℝ) :
    minCoverage η p = Finset.univ.inf' Finset.univ_nonempty (blockCoverage η p) := by rfl

theorem minCoverage_le (η : I → B → ℝ) (p : Matching I B → ℝ) (b : B) :
    minCoverage η p ≤ blockCoverage η p b := by
  rw [minCoverage_def]
  exact Finset.inf'_le (blockCoverage η p) (mem_univ b)

theorem le_minCoverage_iff (η : I → B → ℝ) (p : Matching I B → ℝ) (c : ℝ) :
    c ≤ minCoverage η p ↔ ∀ b : B, c ≤ blockCoverage η p b := by
  rw [minCoverage_def, Finset.le_inf'_iff]
  simp only [mem_univ, forall_true_left]

theorem minCoverage_nonneg {η : I → B → ℝ} {p : Matching I B → ℝ} (hp : IsProbDist p)
    (hη : ∀ i b, η i b ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ minCoverage η p :=
  (le_minCoverage_iff η p 0).mpr fun b ↦ blockCoverage_nonneg hp hη b

theorem minCoverage_le_one {η : I → B → ℝ} {p : Matching I B → ℝ} (hp : IsProbDist p)
    (hη : ∀ i b, η i b ∈ Set.Icc (0 : ℝ) 1) : minCoverage η p ≤ 1 := by
  obtain ⟨b⟩ := ‹Nonempty B›
  exact (minCoverage_le η p b).trans (blockCoverage_le_one hp hη b)

end MarginalAndBlock

end Coverage

/-! ### 2. Contraction Factor -/

section Contraction

variable {I B : Type*} [Fintype I] [Fintype B] [Nonempty B] [DecidableEq I] [DecidableEq B]

/-- The per-round expected contraction parameter
$\theta_\lambda = \mu a / \Lambda(\lambda)$ (eq. (20)). -/
noncomputable def contractionFactor (μ : ℝ) (η : I → B → ℝ) (p : Matching I B → ℝ)
    (G : SimpleGraph B) (γ : Finset B → ℝ) : ℝ :=
  μ * minCoverage η p / G.totalWeight γ

theorem contractionFactor_def (μ : ℝ) (η : I → B → ℝ) (p : Matching I B → ℝ)
    (G : SimpleGraph B) (γ : Finset B → ℝ) :
    contractionFactor μ η p G γ = μ * minCoverage η p / G.totalWeight γ := by rfl

theorem contractionFactor_nonneg {μ : ℝ} (hμ : 0 ≤ μ) {η : I → B → ℝ} {p : Matching I B → ℝ}
    (hp : IsProbDist p) (hη : ∀ i b, η i b ∈ Set.Icc (0 : ℝ) 1) {G : SimpleGraph B}
    {γ : Finset B → ℝ} (hγ : G.IsFractionalColoring γ) :
    0 ≤ contractionFactor μ η p G γ := by
  rw [contractionFactor_def]
  exact div_nonneg (mul_nonneg hμ (minCoverage_nonneg hp hη)) hγ.totalWeight_nonneg

theorem contractionFactor_le_one {μ : ℝ} (hμ : μ ∈ Set.Ioc (0 : ℝ) 1) {η : I → B → ℝ}
    {p : Matching I B → ℝ} (hp : IsProbDist p) (hη : ∀ i b, η i b ∈ Set.Icc (0 : ℝ) 1)
    {G : SimpleGraph B} {γ : Finset B → ℝ} (hγ : G.IsFractionalColoring γ) :
    contractionFactor μ η p G γ ≤ 1 := by
  rw [contractionFactor_def, div_le_one (totalWeight_pos_of_nonempty hγ)]
  exact (mul_le_mul hμ.2 (minCoverage_le_one hp hη) (minCoverage_nonneg hp hη)
    zero_le_one).trans ((one_mul 1).trans_le (one_le_totalWeight_of_nonempty hγ))

theorem zero_le_one_sub_contractionFactor {μ : ℝ} (hμ : μ ∈ Set.Ioc (0 : ℝ) 1)
    {η : I → B → ℝ} {p : Matching I B → ℝ} (hp : IsProbDist p)
    (hη : ∀ i b, η i b ∈ Set.Icc (0 : ℝ) 1) {G : SimpleGraph B} {γ : Finset B → ℝ}
    (hγ : G.IsFractionalColoring γ) : 0 ≤ 1 - contractionFactor μ η p G γ :=
  sub_nonneg.mpr (contractionFactor_le_one hμ hp hη hγ)

theorem one_sub_contractionFactor_le_one {μ : ℝ} (hμ : 0 ≤ μ) {η : I → B → ℝ}
    {p : Matching I B → ℝ} (hp : IsProbDist p) (hη : ∀ i b, η i b ∈ Set.Icc (0 : ℝ) 1)
    {G : SimpleGraph B} {γ : Finset B → ℝ} (hγ : G.IsFractionalColoring γ) :
    1 - contractionFactor μ η p G γ ≤ 1 :=
  sub_le_self 1 (contractionFactor_nonneg hμ hp hη hγ)

theorem contractionFactor_eq_div_fractionalChromaticNumber (μ : ℝ) (η : I → B → ℝ)
    (p : Matching I B → ℝ) {G : SimpleGraph B} {γ : Finset B → ℝ}
    (htot : G.totalWeight γ = G.fractionalChromaticNumber) :
    contractionFactor μ η p G γ = μ * minCoverage η p / G.fractionalChromaticNumber := by
  rw [contractionFactor_def, htot]

theorem contractionFactor_integralWeight_ge {μ : ℝ} (hμ : 0 ≤ μ) {η : I → B → ℝ}
    {p : Matching I B → ℝ} (hp : IsProbDist p) (hη : ∀ i b, η i b ∈ Set.Icc (0 : ℝ) 1)
    {G : SimpleGraph B} {α : Type*} [Fintype α] (C : G.Coloring α) :
    μ * minCoverage η p / (Fintype.card α : ℝ) ≤
      contractionFactor μ η p G C.integralWeight := by
  rw [contractionFactor_def]
  exact div_le_div_of_nonneg_left (mul_nonneg hμ (minCoverage_nonneg hp hη))
    (totalWeight_pos_of_nonempty C.isFractionalColoring_integralWeight)
    C.totalWeight_integralWeight_le

end Contraction

/-! ### 3. Conditional Assignment Law, Assumption 2 (`ass:oracle`), and Assumption 3 -/

section Assumptions

section AssignDist

variable {I B Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Conditional assignment law: at every round `k`, the matching `M k` is drawn with
conditional probabilities `p m` given the pre-round history `ℋ k`:
$\Pr(\mathcal{M}_k = \mathcal{M} \mid \mathcal{H}_k) = p_{\mathcal{M}}$ (eq. (18)). -/
def CondAssignDist (P : Measure Ω) (ℋ : MeasureTheory.Filtration ℕ mΩ)
    (M : ℕ → Ω → Matching I B) (p : Matching I B → ℝ) : Prop :=
  ∀ k m, P[(M k ⁻¹' {m}).indicator (fun _ ↦ (1 : ℝ)) | ℋ k] =ᵐ[P] fun _ ↦ p m

theorem condAssignDist_def (P : Measure Ω) (ℋ : MeasureTheory.Filtration ℕ mΩ)
    (M : ℕ → Ω → Matching I B) (p : Matching I B → ℝ) :
    CondAssignDist P ℋ M p ↔
      ∀ k m, P[(M k ⁻¹' {m}).indicator (fun _ ↦ (1 : ℝ)) | ℋ k] =ᵐ[P] fun _ ↦ p m :=
  Iff.rfl

theorem CondAssignDist.condExp_indicator_eq {P : Measure Ω}
    {ℋ : MeasureTheory.Filtration ℕ mΩ} {M : ℕ → Ω → Matching I B} {p : Matching I B → ℝ}
    (hdist : CondAssignDist P ℋ M p) (k : ℕ) (m : Matching I B) :
    P[(M k ⁻¹' {m}).indicator (fun _ ↦ (1 : ℝ)) | ℋ k] =ᵐ[P] fun _ ↦ p m := by
  rw [condAssignDist_def] at hdist; exact hdist k m

theorem CondAssignDist.measureReal_eq {P : Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {ℋ : MeasureTheory.Filtration ℕ mΩ} {M : ℕ → Ω → Matching I B} {p : Matching I B → ℝ}
    (hdist : CondAssignDist P ℋ M p) {k : ℕ} (hMk : @Measurable Ω (Matching I B) mΩ ⊤ (M k))
    (m : Matching I B) : P.real (M k ⁻¹' {m}) = p m := by
  have hint := MeasureTheory.integral_congr_ae (hdist.condExp_indicator_eq k m)
  rw [MeasureTheory.integral_condExp (ℋ.le k)] at hint
  have hs : MeasurableSet[mΩ] (M k ⁻¹' {m}) := hMk MeasurableSpace.measurableSet_top
  rw [MeasureTheory.integral_indicator hs, MeasureTheory.setIntegral_const, smul_eq_mul,
    mul_one, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul] at hint
  exact hint

theorem CondAssignDist.measure_eq_zero_of_eq_zero {P : Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] {ℋ : MeasureTheory.Filtration ℕ mΩ}
    {M : ℕ → Ω → Matching I B} {p : Matching I B → ℝ} (hdist : CondAssignDist P ℋ M p)
    {k : ℕ} (hMk : @Measurable Ω (Matching I B) mΩ ⊤ (M k)) {m : Matching I B}
    (hpm : p m = 0) : P (M k ⁻¹' {m}) = 0 := by
  have hreal : P.real (M k ⁻¹' {m}) = 0 := (hdist.measureReal_eq hMk m).trans hpm
  rw [MeasureTheory.measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal
  exact hreal.resolve_right (MeasureTheory.measure_ne_top P _)

end AssignDist

section OracleAndError

variable {I B Ω : Type*} {X : B → Type*} [DecidableEq B] [∀ b, Fintype (X b)]
  [∀ b, Nonempty (X b)] {mΩ : MeasurableSpace Ω}

/-- Assumption 2 (`ass:oracle`, Conditional local improvement, eq. (15)):
for every round `k`, matching `m` with `0 < p m`, and assigned pair `(i, b) ∈ m.1`,
$\mathbb{E}[g_{ib}^k \mid \mathcal{H}_k, \mathcal{M}_k] \ge \eta_{ib} D_b(x^k)$ a.s. on
the event $\{ \mathcal{M}_k = m \}$. -/
def CondLocalImprove (P : Measure Ω) (ℋ : MeasureTheory.Filtration ℕ mΩ)
    (M : ℕ → Ω → Matching I B) (x : ℕ → Ω → ∀ b, X b) (Y : ℕ → Ω → I → ∀ b, X b)
    (F : (∀ b, X b) → ℝ) (p : Matching I B → ℝ) (η : I → B → ℝ) : Prop :=
  ∀ (k : ℕ) (m : Matching I B), 0 < p m → ∀ (i : I) (b : B), (i, b) ∈ m.1 →
    ∀ᵐ ω ∂P, M k ω = m →
      η i b * blockImprove b F (x k ω) ≤
        P[fun ω' ↦ singletonGain F (x k ω') b (Y k ω' i b) |
          ℋ k ⊔ MeasurableSpace.comap (M k) ⊤] ω

theorem condLocalImprove_def (P : Measure Ω) (ℋ : MeasureTheory.Filtration ℕ mΩ)
    (M : ℕ → Ω → Matching I B) (x : ℕ → Ω → ∀ b, X b) (Y : ℕ → Ω → I → ∀ b, X b)
    (F : (∀ b, X b) → ℝ) (p : Matching I B → ℝ) (η : I → B → ℝ) :
    CondLocalImprove P ℋ M x Y F p η ↔
      ∀ (k : ℕ) (m : Matching I B), 0 < p m → ∀ (i : I) (b : B), (i, b) ∈ m.1 →
        ∀ᵐ ω ∂P, M k ω = m →
          η i b * blockImprove b F (x k ω) ≤
            P[fun ω' ↦ singletonGain F (x k ω') b (Y k ω' i b) |
              ℋ k ⊔ MeasurableSpace.comap (M k) ⊤] ω :=
  Iff.rfl

theorem CondLocalImprove.ae_imp_le {P : Measure Ω} {ℋ : MeasureTheory.Filtration ℕ mΩ}
    {M : ℕ → Ω → Matching I B} {x : ℕ → Ω → ∀ b, X b} {Y : ℕ → Ω → I → ∀ b, X b}
    {F : (∀ b, X b) → ℝ} {p : Matching I B → ℝ} {η : I → B → ℝ}
    (h : CondLocalImprove P ℋ M x Y F p η) (k : ℕ) {m : Matching I B} (hpm : 0 < p m)
    {i : I} {b : B} (hib : (i, b) ∈ m.1) :
    ∀ᵐ ω ∂P, M k ω = m →
      η i b * blockImprove b F (x k ω) ≤
        P[fun ω' ↦ singletonGain F (x k ω') b (Y k ω' i b) |
          ℋ k ⊔ MeasurableSpace.comap (M k) ⊤] ω := by
  rw [condLocalImprove_def] at h; exact h k m hpm i b hib

variable [Fintype B]

/-- Assumption 3 (`ass:error`, Block error bound, eq. (16)): there exists $\mu \in (0, 1]$ such
that $\sum_{b} D_b(x^k) \ge \mu \Delta(x^k)$ almost surely at every round `k`. -/
def BlockErrorBound (P : Measure Ω) (x : ℕ → Ω → ∀ b, X b)
    (F : (∀ b, X b) → ℝ) (μ : ℝ) : Prop :=
  μ ∈ Set.Ioc (0 : ℝ) 1 ∧ ∀ k, ∀ᵐ ω ∂P, μ * objGap F (x k ω) ≤ ∑ b : B, blockImprove b F (x k ω)

theorem blockErrorBound_def (P : Measure Ω) (x : ℕ → Ω → ∀ b, X b)
    (F : (∀ b, X b) → ℝ) (μ : ℝ) :
    BlockErrorBound P x F μ ↔
      μ ∈ Set.Ioc (0 : ℝ) 1 ∧
        ∀ k, ∀ᵐ ω ∂P, μ * objGap F (x k ω) ≤ ∑ b : B, blockImprove b F (x k ω) :=
  Iff.rfl

theorem BlockErrorBound.mem_Ioc {P : Measure Ω} {x : ℕ → Ω → ∀ b, X b}
    {F : (∀ b, X b) → ℝ} {μ : ℝ} (h : BlockErrorBound P x F μ) : μ ∈ Set.Ioc (0 : ℝ) 1 := h.1

theorem BlockErrorBound.pos {P : Measure Ω} {x : ℕ → Ω → ∀ b, X b}
    {F : (∀ b, X b) → ℝ} {μ : ℝ} (h : BlockErrorBound P x F μ) : 0 < μ := h.1.1

theorem BlockErrorBound.le_one {P : Measure Ω} {x : ℕ → Ω → ∀ b, X b}
    {F : (∀ b, X b) → ℝ} {μ : ℝ} (h : BlockErrorBound P x F μ) : μ ≤ 1 := h.1.2

theorem BlockErrorBound.ae_le {P : Measure Ω} {x : ℕ → Ω → ∀ b, X b}
    {F : (∀ b, X b) → ℝ} {μ : ℝ} (h : BlockErrorBound P x F μ) (k : ℕ) :
    ∀ᵐ ω ∂P, μ * objGap F (x k ω) ≤ ∑ b : B, blockImprove b F (x k ω) := h.2 k

end OracleAndError

end Assumptions

/-! ### 4. Conditional-Expectation Proof (`app:proofs`) -/

section ConditionalExpectationProof

private lemma measurable_top_prodMk {Ω α β : Type*} [Finite α] [Finite β]
    {m : MeasurableSpace Ω} {f : Ω → α} {g : Ω → β}
    (hf : @Measurable Ω α m ⊤ f) (hg : @Measurable Ω β m ⊤ g) :
    @Measurable Ω (α × β) m ⊤ (fun ω ↦ (f ω, g ω)) := by
  intro s _
  have hs : (fun ω ↦ (f ω, g ω)) ⁻¹' s = ⋃ p ∈ s, (f ⁻¹' {p.1} ∩ g ⁻¹' {p.2}) := by
    ext ω; simp
  rw [hs]
  exact MeasurableSet.biUnion s.to_countable fun p _ ↦
    (hf MeasurableSpace.measurableSet_top).inter (hg MeasurableSpace.measurableSet_top)

private lemma stronglyMeasurable_comp_top {Ω α : Type*} {m : MeasurableSpace Ω}
    {f : Ω → α} (hf : @Measurable Ω α m ⊤ f) (g : α → ℝ) :
    StronglyMeasurable[m] (fun ω ↦ g (f ω)) :=
  (@Measurable.comp Ω α ℝ m ⊤ inferInstance g f measurable_from_top hf).stronglyMeasurable

private lemma integrable_comp_top {Ω α : Type*} [Finite α] {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [MeasureTheory.IsFiniteMeasure P] {f : Ω → α}
    (hf : @Measurable Ω α mΩ ⊤ f) (g : α → ℝ) :
    MeasureTheory.Integrable (fun ω ↦ g (f ω)) P := by
  have : Fintype α := Fintype.ofFinite α
  exact MeasureTheory.Integrable.of_bound
    (stronglyMeasurable_comp_top hf g).aestronglyMeasurable (∑ a : α, ‖g a‖)
    (Filter.Eventually.of_forall fun ω ↦
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (mem_univ (f ω)))

private lemma ae_ball_finset {Ω α : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (s : Finset α) {Q : α → Ω → Prop} (hQ : ∀ a ∈ s, ∀ᵐ ω ∂P, Q a ω) :
    ∀ᵐ ω ∂P, ∀ a ∈ s, Q a ω :=
  (MeasureTheory.ae_ball_iff s.countable_toSet).mpr hQ

private lemma condExp_objGap_succ_le_of_drift {B Ω : Type*} {X : B → Type*}
    [Fintype B] [∀ b, Fintype (X b)] [∀ b, Nonempty (X b)] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {ℋ : MeasureTheory.Filtration ℕ mΩ} {x : ℕ → Ω → ∀ b, X b}
    (hx_meas : ∀ k, @Measurable Ω (∀ b, X b) (ℋ k) ⊤ (x k))
    {F : (∀ b, X b) → ℝ} {θ : ℝ} (k : ℕ)
    (hdrift : ∀ᵐ ω ∂P, θ * objGap F (x k ω) ≤
      P[fun ω' ↦ F (x k ω') - F (x (k + 1) ω') | ℋ k] ω) :
    P[fun ω' ↦ objGap F (x (k + 1) ω') | ℋ k] ≤ᵐ[P]
      fun ω ↦ (1 - θ) * objGap F (x k ω) := by
  have hxk_mΩ := (hx_meas k).mono (ℋ.le k) le_rfl
  have hxk1_mΩ := (hx_meas (k + 1)).mono (ℋ.le (k + 1)) le_rfl
  have hgap_int := integrable_comp_top P hxk_mΩ (objGap F)
  have hdiff_int := (integrable_comp_top P hxk_mΩ F).sub (integrable_comp_top P hxk1_mΩ F)
  have hsub_eq : (fun ω' ↦ objGap F (x (k + 1) ω')) =
      (fun ω' ↦ objGap F (x k ω')) - (fun ω' ↦ F (x k ω') - F (x (k + 1) ω')) := by
    ext ω'; rw [Pi.sub_apply]; linarith [objGap_sub_objGap F (x k ω') (x (k + 1) ω')]
  have hce_sub : P[fun ω' ↦ objGap F (x (k + 1) ω') | ℋ k] =ᵐ[P]
      P[fun ω' ↦ objGap F (x k ω') | ℋ k] -
        P[fun ω' ↦ F (x k ω') - F (x (k + 1) ω') | ℋ k] := by
    rw [hsub_eq]; exact MeasureTheory.condExp_sub hgap_int hdiff_int (ℋ k)
  have hce_gap : P[fun ω' ↦ objGap F (x k ω') | ℋ k] = fun ω ↦ objGap F (x k ω) :=
    MeasureTheory.condExp_of_stronglyMeasurable (ℋ.le k)
      (stronglyMeasurable_comp_top (hx_meas k) (objGap F)) hgap_int
  filter_upwards [hce_sub, hdrift] with ω h1 h2
  rw [h1, Pi.sub_apply, hce_gap]; linarith

private lemma integral_objGap_succ_le_of_condExp {B Ω : Type*} {X : B → Type*}
    [Fintype B] [∀ b, Fintype (X b)] [∀ b, Nonempty (X b)] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {ℋ : MeasureTheory.Filtration ℕ mΩ} {x : ℕ → Ω → ∀ b, X b}
    (hx_meas : ∀ k, @Measurable Ω (∀ b, X b) (ℋ k) ⊤ (x k))
    {F : (∀ b, X b) → ℝ} {θ : ℝ} (k : ℕ)
    (hrec : P[fun ω' ↦ objGap F (x (k + 1) ω') | ℋ k] ≤ᵐ[P]
      fun ω ↦ (1 - θ) * objGap F (x k ω)) :
    ∫ ω, objGap F (x (k + 1) ω) ∂P ≤ (1 - θ) * ∫ ω, objGap F (x k ω) ∂P := by
  have hgap_int := integrable_comp_top P ((hx_meas k).mono (ℋ.le k) le_rfl) (objGap F)
  have hint := MeasureTheory.integral_mono_ae MeasureTheory.integrable_condExp
    (hgap_int.const_mul (1 - θ)) hrec
  rw [MeasureTheory.integral_condExp (ℋ.le k), MeasureTheory.integral_const_mul] at hint
  exact hint

private lemma integral_objGap_le_pow_of_succ {B Ω : Type*} {X : B → Type*}
    [Fintype B] [∀ b, Fintype (X b)] [∀ b, Nonempty (X b)] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {x : ℕ → Ω → ∀ b, X b} {F : (∀ b, X b) → ℝ} {θ : ℝ}
    (hθ : 0 ≤ 1 - θ)
    (hmean : ∀ k, ∫ ω, objGap F (x (k + 1) ω) ∂P ≤ (1 - θ) * ∫ ω, objGap F (x k ω) ∂P)
    (K : ℕ) :
    ∫ ω, objGap F (x K ω) ∂P ≤ (1 - θ) ^ K * ∫ ω, objGap F (x 0 ω) ∂P := by
  induction K with
  | zero => simp
  | succ k ih => exact (hmean k).trans <| (mul_le_mul_of_nonneg_left ih hθ).trans_eq (by ring)

private lemma integral_objGap_zero_eq {B Ω : Type*} {X : B → Type*} [Fintype B]
    [∀ b, Fintype (X b)] [∀ b, Nonempty (X b)] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] {x : ℕ → Ω → ∀ b, X b} {F : (∀ b, X b) → ℝ}
    {x₀ : ∀ b, X b} (hx0 : ∀ ω, x 0 ω = x₀) :
    ∫ ω, objGap F (x 0 ω) ∂P = objGap F x₀ := by
  have hcongr : (fun ω ↦ objGap F (x 0 ω)) = fun _ ↦ objGap F x₀ := funext fun ω ↦ by rw [hx0 ω]
  rw [hcongr, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]

section DriftAndRecursion

variable {I B Ω : Type*} {X : B → Type*} [Fintype I] [Fintype B] [DecidableEq I]
  [DecidableEq B] [∀ b, Fintype (X b)] [∀ b, Nonempty (X b)] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
  {ℋ : MeasureTheory.Filtration ℕ mΩ} {x : ℕ → Ω → ∀ b, X b}
  {M : ℕ → Ω → Matching I B} {Y : ℕ → Ω → I → ∀ b, X b}
  {F : (∀ b, X b) → ℝ} {p : Matching I B → ℝ} {η : I → B → ℝ}

private lemma condExp_indicator_sum_singletonGain_ge (hp : IsProbDist p)
    (hdist : CondAssignDist P ℋ M p) (horacle : CondLocalImprove P ℋ M x Y F p η) {k : ℕ}
    (hxk : @Measurable Ω (∀ b, X b) (ℋ k) ⊤ (x k))
    (hMk : @Measurable Ω (Matching I B) mΩ ⊤ (M k))
    (hYk : @Measurable Ω (I → ∀ b, X b) mΩ ⊤ (Y k)) (m : Matching I B) :
    (fun ω ↦ p m * ∑ pair ∈ m.1, η pair.1 pair.2 * blockImprove pair.2 F (x k ω)) ≤ᵐ[P]
      P[(M k ⁻¹' {m}).indicator (fun ω' ↦
        ∑ pair ∈ m.1, singletonGain F (x k ω') pair.2 (Y k ω' pair.1 pair.2)) | ℋ k] := by
  let gm : Ω → ℝ := fun ω ↦
    ∑ pair ∈ m.1, singletonGain F (x k ω) pair.2 (Y k ω pair.1 pair.2)
  let Dm : Ω → ℝ := fun ω ↦
    ∑ pair ∈ m.1, η pair.1 pair.2 * blockImprove pair.2 F (x k ω)
  let s : Set Ω := M k ⁻¹' {m}
  have hxk_mΩ := hxk.mono (ℋ.le k) le_rfl
  have hxYk := measurable_top_prodMk hxk_mΩ hYk
  have hgm_int := integrable_comp_top P hxYk
    (fun z ↦ ∑ pair ∈ m.1, singletonGain F z.1 pair.2 (z.2 pair.1 pair.2))
  have hs_mΩ : MeasurableSet[mΩ] s := hMk MeasurableSpace.measurableSet_top
  rcases (hp.nonneg m).eq_or_lt with hpm0 | hpm_pos
  · have hpm0' : p m = 0 := hpm0.symm
    have hns : ∀ᵐ ω ∂P, ω ∉ s := by
      rw [MeasureTheory.ae_iff]
      convert hdist.measure_eq_zero_of_eq_zero hMk hpm0' using 2
      ext ω; simp [s]
    have hind_ae : s.indicator gm =ᵐ[P] 0 := by
      filter_upwards [hns] with ω hω; simp [Set.indicator_of_notMem hω]
    have hce0 : P[s.indicator gm | ℋ k] =ᵐ[P] 0 :=
      (MeasureTheory.condExp_congr_ae hind_ae).trans
        (Filter.EventuallyEq.of_eq MeasureTheory.condExp_zero)
    filter_upwards [hce0] with ω hω
    change p m * Dm ω ≤ P[s.indicator gm | ℋ k] ω
    rw [hpm0', zero_mul, hω]; exact le_rfl
  · let 𝒢 : MeasurableSpace Ω := ℋ k ⊔ MeasurableSpace.comap (M k) ⊤
    have hs_𝒢 : MeasurableSet[𝒢] s :=
      (MeasurableSpace.le_def.mp le_sup_right) s ⟨{m}, MeasurableSpace.measurableSet_top, rfl⟩
    have hDm_sm := stronglyMeasurable_comp_top hxk
      (fun z ↦ ∑ pair ∈ m.1, η pair.1 pair.2 * blockImprove pair.2 F z)
    have hDm_int := integrable_comp_top P hxk_mΩ
      (fun z ↦ ∑ pair ∈ m.1, η pair.1 pair.2 * blockImprove pair.2 F z)
    have hsDm_eq : s.indicator Dm = s.indicator (fun _ ↦ (1 : ℝ)) * Dm := by
      ext ω; by_cases hω : ω ∈ s <;> simp [hω]
    have hpull :
        P[s.indicator Dm | ℋ k] =ᵐ[P] P[s.indicator (fun _ ↦ (1 : ℝ)) | ℋ k] * Dm := by
      rw [hsDm_eq]
      exact MeasureTheory.condExp_mul_of_stronglyMeasurable_right hDm_sm
        (hsDm_eq ▸ hDm_int.indicator hs_mΩ)
        ((MeasureTheory.integrable_const (1 : ℝ)).indicator hs_mΩ)
    have hlhs : (fun ω ↦ p m * Dm ω) =ᵐ[P] P[s.indicator Dm | ℋ k] := by
      refine Filter.EventuallyEq.trans ?_ hpull.symm
      filter_upwards [hdist.condExp_indicator_eq k m] with ω hω
      change p m * Dm ω = P[s.indicator (fun _ ↦ (1 : ℝ)) | ℋ k] ω * Dm ω
      rw [show P[s.indicator (fun _ ↦ (1 : ℝ)) | ℋ k] ω = p m from hω]
    have hpair_int : ∀ pair ∈ m.1, MeasureTheory.Integrable
        (fun ω' ↦ singletonGain F (x k ω') pair.2 (Y k ω' pair.1 pair.2)) P := fun pair _ ↦
      integrable_comp_top P hxYk (fun z ↦ singletonGain F z.1 pair.2 (z.2 pair.1 pair.2))
    have hgm_eq : gm = ∑ pair ∈ m.1,
        fun ω' ↦ singletonGain F (x k ω') pair.2 (Y k ω' pair.1 pair.2) := by ext ω'; simp [gm]
    have hsum_ce := hgm_eq ▸ MeasureTheory.condExp_finsetSum hpair_int 𝒢
    have horacle_all := ae_ball_finset m.1 fun pair hpair ↦ horacle.ae_imp_le k hpm_pos hpair
    have hpoint : s.indicator Dm ≤ᵐ[P] P[s.indicator gm | 𝒢] := by
      filter_upwards [MeasureTheory.condExp_indicator (m := 𝒢) hgm_int hs_𝒢,
        hsum_ce, horacle_all] with ω h1 h2 h3
      rw [h1]
      by_cases hω : ω ∈ s
      · simp only [Set.indicator_of_mem hω, Dm]
        rw [h2, Finset.sum_apply]
        exact Finset.sum_le_sum fun pair hpair ↦ h3 pair hpair hω
      · simp [Set.indicator_of_notMem hω]
    have hmono := MeasureTheory.condExp_mono (m := ℋ k) (hDm_int.indicator hs_mΩ)
      MeasureTheory.integrable_condExp hpoint
    have htower : P[P[s.indicator gm | 𝒢] | ℋ k] =ᵐ[P] P[s.indicator gm | ℋ k] :=
      MeasureTheory.condExp_condExp_of_le (le_sup_left : ℋ k ≤ 𝒢) (sup_le (ℋ.le k) hMk.comap_le)
    filter_upwards [hlhs, hmono, htower] with ω h1 h2 h3
    exact (h1 ▸ h2).trans_eq h3

variable [Nonempty B]

private lemma expected_local_progress_of_inv_le
    (hx_meas : ∀ k, @Measurable Ω (∀ b, X b) (ℋ k) ⊤ (x k))
    (hM_meas : ∀ k, @Measurable Ω (Matching I B) mΩ ⊤ (M k))
    (hY_meas : ∀ k, @Measurable Ω (I → ∀ b, X b) mΩ ⊤ (Y k))
    (hp : IsProbDist p) (hdist : CondAssignDist P ℋ M p)
    (hη : ∀ i b, η i b ∈ Set.Icc (0 : ℝ) 1) (horacle : CondLocalImprove P ℋ M x Y F p η)
    {μ : ℝ} (herror : BlockErrorBound P x F μ) {Λ : ℝ} (hΛ : 0 < Λ) (k : ℕ)
    (hstep : ∀ᵐ ω ∂P, Λ⁻¹ * totalSingletonGain F (x k ω) (M k ω).1 (Y k ω) ≤
      F (x k ω) - F (x (k + 1) ω)) :
    ∀ᵐ ω ∂P, (μ * minCoverage η p / Λ) * objGap F (x k ω) ≤
      P[fun ω' ↦ F (x k ω') - F (x (k + 1) ω') | ℋ k] ω := by
  have hxk_mΩ := (hx_meas k).mono (ℋ.le k) le_rfl
  have hxk1_mΩ := (hx_meas (k + 1)).mono (ℋ.le (k + 1)) le_rfl
  have hxMY := measurable_top_prodMk hxk_mΩ (measurable_top_prodMk (hM_meas k) (hY_meas k))
  have hxY := measurable_top_prodMk hxk_mΩ (hY_meas k)
  let g : Ω → ℝ := fun ω' ↦ totalSingletonGain F (x k ω') (M k ω').1 (Y k ω')
  have htot_int : MeasureTheory.Integrable g P :=
    integrable_comp_top P hxMY (fun z ↦ totalSingletonGain F z.1 z.2.1.1 z.2.2)
  have hdiff_int := (integrable_comp_top P hxk_mΩ F).sub (integrable_comp_top P hxk1_mΩ F)
  let term : Matching I B → Ω → ℝ := fun m ↦ (M k ⁻¹' {m}).indicator
    (fun ω' ↦ ∑ pair ∈ m.1, singletonGain F (x k ω') pair.2 (Y k ω' pair.1 pair.2))
  have hterm_int : ∀ m : Matching I B, MeasureTheory.Integrable (term m) P := fun m ↦
    (integrable_comp_top P hxY
      (fun z ↦ ∑ pair ∈ m.1, singletonGain F z.1 pair.2 (z.2 pair.1 pair.2))).indicator
      (hM_meas k MeasurableSpace.measurableSet_top)
  have hdecomp : g = ∑ m : Matching I B, term m := by
    ext ω'; dsimp only [g]
    rw [Finset.sum_apply, totalSingletonGain_def,
      ← Finset.add_sum_erase Finset.univ _ (mem_univ (M k ω'))]
    have hzero : ∑ m ∈ Finset.univ.erase (M k ω'), term m ω' = 0 :=
      Finset.sum_eq_zero fun m hm ↦
        Set.indicator_of_notMem (by simpa using (mem_erase.mp hm).1.symm) _
    rw [hzero, add_zero]; simp [term]
  have hce_sum := hdecomp ▸ MeasureTheory.condExp_finsetSum (fun m _ ↦ hterm_int m) (ℋ k)
  have hm_all := (ae_ball_finset Finset.univ fun m _ ↦
    condExp_indicator_sum_singletonGain_ge hp hdist horacle (hx_meas k) (hM_meas k)
      (hY_meas k) m).mono fun ω hω m ↦ hω m (mem_univ m)
  have hsmul : P[fun ω' ↦ Λ⁻¹ * g ω' | ℋ k] =ᵐ[P] fun ω ↦ Λ⁻¹ * P[g | ℋ k] ω := by
    rw [show (fun ω' ↦ Λ⁻¹ * g ω') = Λ⁻¹ • g from rfl]
    exact MeasureTheory.condExp_smul Λ⁻¹ g (ℋ k)
  have hmono := MeasureTheory.condExp_mono (m := ℋ k) (htot_int.const_mul Λ⁻¹) hdiff_int hstep
  filter_upwards [hce_sum, hm_all, hsmul, hmono, herror.ae_le k] with ω hce hm hsm hmno herr
  have htot_ge : minCoverage η p * (μ * objGap F (x k ω)) ≤ P[g | ℋ k] ω := by
    have h1 := mul_le_mul_of_nonneg_left herr (minCoverage_nonneg hp hη)
    have h2 : minCoverage η p * ∑ b : B, blockImprove b F (x k ω) ≤
        ∑ b : B, blockCoverage η p b * blockImprove b F (x k ω) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun b _ ↦
        mul_le_mul_of_nonneg_right (minCoverage_le η p b) (blockImprove_nonneg b F (x k ω))
    have h3 := sum_blockCoverage_mul η p (fun b ↦ blockImprove b F (x k ω))
    have h4 : ∑ m : Matching I B,
          p m * ∑ pair ∈ m.1, η pair.1 pair.2 * blockImprove pair.2 F (x k ω) ≤
        P[g | ℋ k] ω := by
      rw [hce, Finset.sum_apply]; exact Finset.sum_le_sum fun m _ ↦ hm m
    exact h1.trans (h2.trans (h3 ▸ h4))
  have hscaled := mul_le_mul_of_nonneg_left htot_ge (inv_nonneg.mpr hΛ.le)
  have hcalc : (μ * minCoverage η p / Λ) * objGap F (x k ω) =
      Λ⁻¹ * (minCoverage η p * (μ * objGap F (x k ω))) := by ring
  rw [hcalc]
  exact hscaled.trans (hsm ▸ hmno)

/-- Expected local progress (`eq:drift` in `app:proofs`):
$\mathbb{E}[F(x^k) - F(x^{k+1}) \mid \mathcal{H}_k] \ge \theta_\lambda \Delta(x^k)$ a.s. -/
theorem expected_local_progress
    (hx_meas : ∀ k, @Measurable Ω (∀ b, X b) (ℋ k) ⊤ (x k))
    (hM_meas : ∀ k, @Measurable Ω (Matching I B) mΩ ⊤ (M k))
    (hY_meas : ∀ k, @Measurable Ω (I → ∀ b, X b) mΩ ⊤ (Y k))
    {G : SimpleGraph B} {γ : Finset B → ℝ} (hγ : G.IsFractionalColoring γ)
    (hp : IsProbDist p) (hdist : CondAssignDist P ℋ M p)
    (hη : ∀ i b, η i b ∈ Set.Icc (0 : ℝ) 1) (horacle : CondLocalImprove P ℋ M x Y F p η)
    {μ : ℝ} (herror : BlockErrorBound P x F μ) (k : ℕ)
    (hstep : ∀ᵐ ω ∂P,
      (G.totalWeight γ)⁻¹ * totalSingletonGain F (x k ω) (M k ω).1 (Y k ω) ≤
        F (x k ω) - F (x (k + 1) ω)) :
    ∀ᵐ ω ∂P, contractionFactor μ η p G γ * objGap F (x k ω) ≤
      P[fun ω' ↦ F (x k ω') - F (x (k + 1) ω') | ℋ k] ω := by
  rw [contractionFactor_def]
  exact expected_local_progress_of_inv_le hx_meas hM_meas hY_meas hp hdist hη horacle herror
    (totalWeight_pos_of_nonempty hγ) k hstep

/-- One-step conditional gap recursion (`eq:recursion` in `app:proofs`):
$\mathbb{E}[\Delta(x^{k+1}) \mid \mathcal{H}_k] \le (1 - \theta_\lambda)\Delta(x^k)$ a.s. -/
theorem condExp_objGap_succ_le
    (hx_meas : ∀ k, @Measurable Ω (∀ b, X b) (ℋ k) ⊤ (x k))
    (hM_meas : ∀ k, @Measurable Ω (Matching I B) mΩ ⊤ (M k))
    (hY_meas : ∀ k, @Measurable Ω (I → ∀ b, X b) mΩ ⊤ (Y k))
    {G : SimpleGraph B} {γ : Finset B → ℝ} (hγ : G.IsFractionalColoring γ)
    (hp : IsProbDist p) (hdist : CondAssignDist P ℋ M p)
    (hη : ∀ i b, η i b ∈ Set.Icc (0 : ℝ) 1) (horacle : CondLocalImprove P ℋ M x Y F p η)
    {μ : ℝ} (herror : BlockErrorBound P x F μ) (k : ℕ)
    (hstep : ∀ᵐ ω ∂P,
      (G.totalWeight γ)⁻¹ * totalSingletonGain F (x k ω) (M k ω).1 (Y k ω) ≤
        F (x k ω) - F (x (k + 1) ω)) :
    P[fun ω' ↦ objGap F (x (k + 1) ω') | ℋ k] ≤ᵐ[P]
      fun ω ↦ (1 - contractionFactor μ η p G γ) * objGap F (x k ω) :=
  condExp_objGap_succ_le_of_drift hx_meas k
    (expected_local_progress hx_meas hM_meas hY_meas hγ hp hdist hη horacle herror k hstep)

/-- Mean gap recursion (`eq:mean-recursion` in `app:proofs`):
$\mathbb{E}[\Delta(x^{k+1})] \le (1 - \theta_\lambda)\mathbb{E}[\Delta(x^k)]$. -/
theorem integral_objGap_succ_le
    (hx_meas : ∀ k, @Measurable Ω (∀ b, X b) (ℋ k) ⊤ (x k))
    (hM_meas : ∀ k, @Measurable Ω (Matching I B) mΩ ⊤ (M k))
    (hY_meas : ∀ k, @Measurable Ω (I → ∀ b, X b) mΩ ⊤ (Y k))
    {G : SimpleGraph B} {γ : Finset B → ℝ} (hγ : G.IsFractionalColoring γ)
    (hp : IsProbDist p) (hdist : CondAssignDist P ℋ M p)
    (hη : ∀ i b, η i b ∈ Set.Icc (0 : ℝ) 1) (horacle : CondLocalImprove P ℋ M x Y F p η)
    {μ : ℝ} (herror : BlockErrorBound P x F μ) (k : ℕ)
    (hstep : ∀ᵐ ω ∂P,
      (G.totalWeight γ)⁻¹ * totalSingletonGain F (x k ω) (M k ω).1 (Y k ω) ≤
        F (x k ω) - F (x (k + 1) ω)) :
    ∫ ω, objGap F (x (k + 1) ω) ∂P ≤
      (1 - contractionFactor μ η p G γ) * ∫ ω, objGap F (x k ω) ∂P :=
  integral_objGap_succ_le_of_condExp hx_meas k
    (condExp_objGap_succ_le hx_meas hM_meas hY_meas hγ hp hdist hη horacle herror k hstep)

/-- Telescoping induction on the expected objective gap (`eq:induction` in `app:proofs`):
$\mathbb{E}[\Delta(x^K)] \le (1 - \theta_\lambda)^K \mathbb{E}[\Delta(x^0)]$. -/
theorem integral_objGap_le_pow
    (hx_meas : ∀ k, @Measurable Ω (∀ b, X b) (ℋ k) ⊤ (x k))
    (hM_meas : ∀ k, @Measurable Ω (Matching I B) mΩ ⊤ (M k))
    (hY_meas : ∀ k, @Measurable Ω (I → ∀ b, X b) mΩ ⊤ (Y k))
    {G : SimpleGraph B} {γ : Finset B → ℝ} (hγ : G.IsFractionalColoring γ)
    (hp : IsProbDist p) (hdist : CondAssignDist P ℋ M p)
    (hη : ∀ i b, η i b ∈ Set.Icc (0 : ℝ) 1) (horacle : CondLocalImprove P ℋ M x Y F p η)
    {μ : ℝ} (herror : BlockErrorBound P x F μ)
    (hstep : ∀ k, ∀ᵐ ω ∂P,
      (G.totalWeight γ)⁻¹ * totalSingletonGain F (x k ω) (M k ω).1 (Y k ω) ≤
        F (x k ω) - F (x (k + 1) ω)) (K : ℕ) :
    ∫ ω, objGap F (x K ω) ∂P ≤
      (1 - contractionFactor μ η p G γ) ^ K * ∫ ω, objGap F (x 0 ω) ∂P :=
  integral_objGap_le_pow_of_succ (zero_le_one_sub_contractionFactor herror.mem_Ioc hp hη hγ)
    (fun k ↦ integral_objGap_succ_le hx_meas hM_meas hY_meas hγ hp hdist hη horacle herror k
      (hstep k))
    K

end DriftAndRecursion

end ConditionalExpectationProof

/-! ### 5. Geometric Convergence (`thm:rate`, `eq:rate`) -/

section GeometricConvergence

variable {I B A Ω : Type*} {X : B → Type*} [Fintype I] [Fintype B] [Nonempty B]
  [DecidableEq I] [DecidableEq B] [∀ b, Fintype (X b)] [∀ b, Nonempty (X b)] [Fintype A]
  {F : (∀ b, X b) → ℝ} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [MeasureTheory.IsProbabilityMeasure P] {ℋ : MeasureTheory.Filtration ℕ mΩ}
  {x : ℕ → Ω → ∀ b, X b} {M : ℕ → Ω → Matching I B} {p : Matching I B → ℝ}
  {η : I → B → ℝ} {μ : ℝ}

/-- Theorem 5 (`thm:rate`, Safe-only integration rule, eq. (21)):
under Assumptions 1--3 (`ass:structure`, `ass:oracle`, `ass:error`) and the conditional
assignment law `p`, iterates generated by `safeCandidate` satisfy
$\mathbb{E}[\Delta(x^K)] \le (1 - \theta_\lambda)^K \Delta(x^0)$. -/
theorem geometricConvergence_safe (d : FactorDecomposition X A F) {G : SimpleGraph B}
    (hcert : d.IsDependencyCertificate G) {γ : Finset B → ℝ} (hγ : G.IsFractionalColoring γ)
    {Y : ℕ → Ω → I → ∀ b, X b}
    (hx_meas : ∀ k, @Measurable Ω (∀ b, X b) (ℋ k) ⊤ (x k))
    (hM_meas : ∀ k, @Measurable Ω (Matching I B) mΩ ⊤ (M k))
    (hY_meas : ∀ k, @Measurable Ω (I → ∀ b, X b) mΩ ⊤ (Y k))
    (hp : IsProbDist p) (hdist : CondAssignDist P ℋ M p)
    (hη : ∀ i b, η i b ∈ Set.Icc (0 : ℝ) 1) (horacle : CondLocalImprove P ℋ M x Y F p η)
    (herror : BlockErrorBound P x F μ)
    (hg : ∀ k ω, ∀ pair ∈ (M k ω).1, 0 ≤ singletonGain F (x k ω) pair.2 (Y k ω pair.1 pair.2))
    (hrule : ∀ k ω, x (k + 1) ω = safeCandidate G F (x k ω) (M k ω).1 (Y k ω) γ)
    {x₀ : ∀ b, X b} (hx0 : ∀ ω, x 0 ω = x₀) (K : ℕ) :
    ∫ ω, objGap F (x K ω) ∂P ≤ (1 - contractionFactor μ η p G γ) ^ K * objGap F x₀ := by
  have hpow := integral_objGap_le_pow hx_meas hM_meas hY_meas hγ hp hdist hη horacle herror
    (fun k ↦ Filter.Eventually.of_forall fun ω ↦ by
      rw [hrule k ω]; exact (fractionalMerge_bound d hcert (M k ω).2 hγ (hg k ω)).1) K
  rwa [integral_objGap_zero_eq hx0] at hpow

/-- Theorem 5 (`thm:rate`, Optimistic integration rule, eq. (21)):
under Assumptions 1--3 (`ass:structure`, `ass:oracle`, `ass:error`) and the conditional
assignment law `p`, iterates generated by `optimisticCandidate` satisfy
$\mathbb{E}[\Delta(x^K)] \le (1 - \theta_\lambda)^K \Delta(x^0)$. -/
theorem geometricConvergence_optimistic (d : FactorDecomposition X A F) {G : SimpleGraph B}
    (hcert : d.IsDependencyCertificate G) {γ : Finset B → ℝ} (hγ : G.IsFractionalColoring γ)
    {Y : ℕ → Ω → I → ∀ b, X b}
    (hx_meas : ∀ k, @Measurable Ω (∀ b, X b) (ℋ k) ⊤ (x k))
    (hM_meas : ∀ k, @Measurable Ω (Matching I B) mΩ ⊤ (M k))
    (hY_meas : ∀ k, @Measurable Ω (I → ∀ b, X b) mΩ ⊤ (Y k))
    (hp : IsProbDist p) (hdist : CondAssignDist P ℋ M p)
    (hη : ∀ i b, η i b ∈ Set.Icc (0 : ℝ) 1) (horacle : CondLocalImprove P ℋ M x Y F p η)
    (herror : BlockErrorBound P x F μ)
    (hg : ∀ k ω, ∀ pair ∈ (M k ω).1, 0 ≤ singletonGain F (x k ω) pair.2 (Y k ω pair.1 pair.2))
    {unionValid : ℕ → Ω → Prop} [∀ k ω, Decidable (unionValid k ω)]
    (hrule : ∀ k ω,
      x (k + 1) ω = optimisticCandidate G F (x k ω) (M k ω).1 (Y k ω) γ (unionValid k ω))
    {x₀ : ∀ b, X b} (hx0 : ∀ ω, x 0 ω = x₀) (K : ℕ) :
    ∫ ω, objGap F (x K ω) ∂P ≤ (1 - contractionFactor μ η p G γ) ^ K * objGap F x₀ := by
  have hpow := integral_objGap_le_pow hx_meas hM_meas hY_meas hγ hp hdist hη horacle herror
    (fun k ↦ Filter.Eventually.of_forall fun ω ↦ by
      rw [hrule k ω]
      exact le_sub_optimisticCandidate d hcert (M k ω).2 hγ (hg k ω) (unionValid k ω)) K
  rwa [integral_objGap_zero_eq hx0] at hpow

/-- Specialization of Theorem 5 to `optimisticRound` (`alg:round`), where raw proposals `raw`
are filtered against the current iterate `x k` so singleton gain nonnegativity holds
automatically. -/
theorem geometricConvergence_optimisticRound (d : FactorDecomposition X A F) {G : SimpleGraph B}
    (hcert : d.IsDependencyCertificate G) {γ : Finset B → ℝ} (hγ : G.IsFractionalColoring γ)
    (raw : ℕ → Ω → I → ∀ b, Option (X b))
    (hx_meas : ∀ k, @Measurable Ω (∀ b, X b) (ℋ k) ⊤ (x k))
    (hM_meas : ∀ k, @Measurable Ω (Matching I B) mΩ ⊤ (M k))
    (hraw_meas : ∀ k, @Measurable Ω (I → ∀ b, Option (X b)) mΩ ⊤ (raw k))
    (hp : IsProbDist p) (hdist : CondAssignDist P ℋ M p)
    (hη : ∀ i b, η i b ∈ Set.Icc (0 : ℝ) 1)
    (horacle : CondLocalImprove P ℋ M x (fun k ω ↦ filterProposals F (x k ω) (raw k ω)) F p η)
    (herror : BlockErrorBound P x F μ)
    {unionValid : ℕ → Ω → Prop} [∀ k ω, Decidable (unionValid k ω)]
    (hrule : ∀ k ω,
      x (k + 1) ω = optimisticRound G F (x k ω) (M k ω).1 (raw k ω) γ (unionValid k ω))
    {x₀ : ∀ b, X b} (hx0 : ∀ ω, x 0 ω = x₀) (K : ℕ) :
    ∫ ω, objGap F (x K ω) ∂P ≤ (1 - contractionFactor μ η p G γ) ^ K * objGap F x₀ := by
  let Y : ℕ → Ω → I → ∀ b, X b := fun k ω ↦ filterProposals F (x k ω) (raw k ω)
  have hY_meas : ∀ k, @Measurable Ω (I → ∀ b, X b) mΩ ⊤ (Y k) := fun k ↦ by
    have hpair := measurable_top_prodMk ((hx_meas k).mono (ℋ.le k) le_rfl) (hraw_meas k)
    change @Measurable Ω (I → ∀ b, X b) mΩ ⊤
      ((fun z : (∀ b, X b) × (I → ∀ b, Option (X b)) ↦ filterProposals F z.1 z.2) ∘
        fun ω ↦ (x k ω, raw k ω))
    exact (@measurable_from_top _ (I → ∀ b, X b) ⊤ _).comp hpair
  have hg : ∀ k ω, ∀ pair ∈ (M k ω).1, 0 ≤ singletonGain F (x k ω) pair.2 (Y k ω pair.1 pair.2) :=
    fun k ω ↦ forall_mem_singletonGain_filterProposals_nonneg F (x k ω) (raw k ω) (M k ω).1
  have hrule' : ∀ k ω,
      x (k + 1) ω = optimisticCandidate G F (x k ω) (M k ω).1 (Y k ω) γ (unionValid k ω) :=
    fun k ω ↦ by rw [hrule k ω, optimisticRound_def]
  exact geometricConvergence_optimistic d hcert hγ hx_meas hM_meas hY_meas hp hdist hη horacle
    herror hg hrule' hx0 K

/-- Optimal fractional coloring specialization of `geometricConvergence_safe`: when `γ` attains
the fractional chromatic number `G.fractionalChromaticNumber`, the contraction rate is
`1 - μ * minCoverage η p / G.fractionalChromaticNumber`. -/
theorem geometricConvergence_safe_of_optimal (d : FactorDecomposition X A F) {G : SimpleGraph B}
    (hcert : d.IsDependencyCertificate G) {γ : Finset B → ℝ} (hγ : G.IsFractionalColoring γ)
    (htot : G.totalWeight γ = G.fractionalChromaticNumber) {Y : ℕ → Ω → I → ∀ b, X b}
    (hx_meas : ∀ k, @Measurable Ω (∀ b, X b) (ℋ k) ⊤ (x k))
    (hM_meas : ∀ k, @Measurable Ω (Matching I B) mΩ ⊤ (M k))
    (hY_meas : ∀ k, @Measurable Ω (I → ∀ b, X b) mΩ ⊤ (Y k))
    (hp : IsProbDist p) (hdist : CondAssignDist P ℋ M p)
    (hη : ∀ i b, η i b ∈ Set.Icc (0 : ℝ) 1) (horacle : CondLocalImprove P ℋ M x Y F p η)
    (herror : BlockErrorBound P x F μ)
    (hg : ∀ k ω, ∀ pair ∈ (M k ω).1, 0 ≤ singletonGain F (x k ω) pair.2 (Y k ω pair.1 pair.2))
    (hrule : ∀ k ω, x (k + 1) ω = safeCandidate G F (x k ω) (M k ω).1 (Y k ω) γ)
    {x₀ : ∀ b, X b} (hx0 : ∀ ω, x 0 ω = x₀) (K : ℕ) :
    ∫ ω, objGap F (x K ω) ∂P ≤
      (1 - μ * minCoverage η p / G.fractionalChromaticNumber) ^ K * objGap F x₀ := by
  rw [← contractionFactor_eq_div_fractionalChromaticNumber μ η p htot]
  exact geometricConvergence_safe d hcert hγ hx_meas hM_meas hY_meas hp hdist hη horacle herror hg
    hrule hx0 K

/-- Optimal fractional coloring specialization of `geometricConvergence_optimistic`: when `γ`
attains the fractional chromatic number `G.fractionalChromaticNumber`, the contraction rate is
`1 - μ * minCoverage η p / G.fractionalChromaticNumber`. -/
theorem geometricConvergence_optimistic_of_optimal (d : FactorDecomposition X A F)
    {G : SimpleGraph B} (hcert : d.IsDependencyCertificate G) {γ : Finset B → ℝ}
    (hγ : G.IsFractionalColoring γ) (htot : G.totalWeight γ = G.fractionalChromaticNumber)
    {Y : ℕ → Ω → I → ∀ b, X b}
    (hx_meas : ∀ k, @Measurable Ω (∀ b, X b) (ℋ k) ⊤ (x k))
    (hM_meas : ∀ k, @Measurable Ω (Matching I B) mΩ ⊤ (M k))
    (hY_meas : ∀ k, @Measurable Ω (I → ∀ b, X b) mΩ ⊤ (Y k))
    (hp : IsProbDist p) (hdist : CondAssignDist P ℋ M p)
    (hη : ∀ i b, η i b ∈ Set.Icc (0 : ℝ) 1) (horacle : CondLocalImprove P ℋ M x Y F p η)
    (herror : BlockErrorBound P x F μ)
    (hg : ∀ k ω, ∀ pair ∈ (M k ω).1, 0 ≤ singletonGain F (x k ω) pair.2 (Y k ω pair.1 pair.2))
    {unionValid : ℕ → Ω → Prop} [∀ k ω, Decidable (unionValid k ω)]
    (hrule : ∀ k ω,
      x (k + 1) ω = optimisticCandidate G F (x k ω) (M k ω).1 (Y k ω) γ (unionValid k ω))
    {x₀ : ∀ b, X b} (hx0 : ∀ ω, x 0 ω = x₀) (K : ℕ) :
    ∫ ω, objGap F (x K ω) ∂P ≤
      (1 - μ * minCoverage η p / G.fractionalChromaticNumber) ^ K * objGap F x₀ := by
  rw [← contractionFactor_eq_div_fractionalChromaticNumber μ η p htot]
  exact geometricConvergence_optimistic d hcert hγ hx_meas hM_meas hY_meas hp hdist hη horacle
    herror hg hrule hx0 K

/-- Ordinary-coloring specialization (`sec:theory`): using a proper `α`-coloring `C`
via `bestColorCandidate`, the contraction factor is at least
`μ * minCoverage η p / Fintype.card α`. -/
theorem geometricConvergence_coloring {α : Type*} [Fintype α] [Nonempty α]
    (d : FactorDecomposition X A F) {G : SimpleGraph B}
    (hcert : d.IsDependencyCertificate G) (C : G.Coloring α) {Y : ℕ → Ω → I → ∀ b, X b}
    (hx_meas : ∀ k, @Measurable Ω (∀ b, X b) (ℋ k) ⊤ (x k))
    (hM_meas : ∀ k, @Measurable Ω (Matching I B) mΩ ⊤ (M k))
    (hY_meas : ∀ k, @Measurable Ω (I → ∀ b, X b) mΩ ⊤ (Y k))
    (hp : IsProbDist p) (hdist : CondAssignDist P ℋ M p)
    (hη : ∀ i b, η i b ∈ Set.Icc (0 : ℝ) 1) (horacle : CondLocalImprove P ℋ M x Y F p η)
    (herror : BlockErrorBound P x F μ)
    (hrule : ∀ k ω, x (k + 1) ω = bestColorCandidate G C F (x k ω) (M k ω).1 (Y k ω))
    {x₀ : ∀ b, X b} (hx0 : ∀ ω, x 0 ω = x₀) (K : ℕ) :
    ∫ ω, objGap F (x K ω) ∂P ≤
      (1 - μ * minCoverage η p / (Fintype.card α : ℝ)) ^ K * objGap F x₀ := by
  have hmean : ∀ k, ∫ ω, objGap F (x (k + 1) ω) ∂P ≤
      (1 - μ * minCoverage η p / (Fintype.card α : ℝ)) * ∫ ω, objGap F (x k ω) ∂P := fun k ↦
    integral_objGap_succ_le_of_condExp hx_meas k <|
      condExp_objGap_succ_le_of_drift hx_meas k <|
        expected_local_progress_of_inv_le hx_meas hM_meas hY_meas hp hdist hη horacle herror
          (by exact_mod_cast Fintype.card_pos) k (Filter.Eventually.of_forall fun ω ↦ by
            rw [hrule k ω]; exact ordinaryColor_bound d hcert C (M k ω).2 (Y k ω))
  have hle_one : μ * minCoverage η p / (Fintype.card α : ℝ) ≤ 1 :=
    (contractionFactor_integralWeight_ge herror.pos.le hp hη C).trans
      (contractionFactor_le_one herror.mem_Ioc hp hη C.isFractionalColoring_integralWeight)
  have hpow := integral_objGap_le_pow_of_succ (sub_nonneg.mpr hle_one) hmean K
  rwa [integral_objGap_zero_eq hx0] at hpow

end GeometricConvergence

end Papers.arxiv_2610_30074
