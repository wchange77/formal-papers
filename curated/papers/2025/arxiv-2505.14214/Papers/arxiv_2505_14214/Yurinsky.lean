module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattes Mollenhauer, Nicole Mücke, Dimitri
   Meunier, Arthur Gretton, "Regularized least squares learning with heavy-tailed noise is
   minimax optimal", arXiv:2505.14214 (v1), https://arxiv.org/abs/2505.14214. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Bases

import PaperLib.Probability.Concentration.HilbertPinelis
import PaperLib.Probability.Martingale.FukNagaev
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Probability.Independence.CondExp

/-!
# Appendix C.1–C.3: Hoeffding, Bennett, and Normed-Space Fuk–Nagaev Inequalities

This module formalizes Appendix C.1–C.3 (`\label{app:concentration_bounds}`,
`appendix.tex:983–1081`) of Mattes Mollenhauer, Nicole Mücke, Dimitri Meunier, and Arthur Gretton,
*"Regularized least squares learning with heavy-tailed noise is minimax optimal"*,
`arXiv:2505.14214v1`.

## Main Declarations

- `hilbert_hoeffding`: Hilbert-space Hoeffding inequality for empirical averages of independent
  centered bounded random variables.
- `hilbert_bennett`, `hilbert_bennett_iid`: Hilbert-space Bennett confidence inequalities (Pinelis
  1994, Theorem 3.4; Smale–Zhou 2007, Lemma 2) for independent and i.i.d. bounded random variables.
- `yurinskyC1`, `yurinskyC2`, `yurinskyC1_def`, `yurinskyC2_def`, `one_le_yurinskyC1`,
  `yurinskyC1_pos`, `yurinskyC2_pos`: explicit `q`-dependent constants in the general normed-space
  Fuk–Nagaev inequality.
- `normed_fukNagaev_sub_mean_norm`, `normed_fukNagaev_sub_mean_norm_lt`: Yurinsky's normed-space
  Fuk–Nagaev inequality for `‖S_n‖ - E[‖S_n‖]` proved via Doob martingale differences and
  `MeasureTheory.IsMartingaleDifference.measureReal_martingaleSum_ge_le_fukNagaev` without assuming
  Hilbert structure, separability, centering, or identical distributions.

## Source Correspondence (`arXiv:2505.14214v1`)

- `\label{prop:hoeffding}` (`appendix.tex:995–1011`): `hilbert_hoeffding`.
- `\label{prop:bennett}` (`appendix.tex:1020–1036`): `hilbert_bennett`, `hilbert_bennett_iid`.
- `\label{prop:fn_yurinsky}` and `\label{eq:fn_condition}` (`appendix.tex:1055–1081`, Yurinsky
  1995, Theorem 3.5.1): `yurinskyC1`, `yurinskyC2`, `normed_fukNagaev_sub_mean_norm`,
  `normed_fukNagaev_sub_mean_norm_lt`.

Source discrepancies: None. All declarations are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2505_14214

open MeasureTheory ProbabilityTheory Finset Filter Set
open TopologicalSpace (SeparableSpace)
open scoped ENNReal NNReal

/-! ### 1. Hilbert-Space Hoeffding Inequality (Proposition C.1) -/

section Hoeffding

/-- **Hilbert-space Hoeffding inequality** (`\label{prop:hoeffding}`, `appendix.tex:995–1011`;
Pinelis 1994, Theorem 3.5): for `0 < n` mutually independent centered random vectors
`ξ : Fin n → Ω → H` in a separable real Hilbert space with `‖ξ i ω‖ ≤ L` a.s. (`0 < L`) and
`0 < t`,
`P.real {ω | t ≤ ‖(n : ℝ)⁻¹ • ∑ i, ξ i ω‖} ≤ 2 * exp (-((n : ℝ) * t ^ 2) / (2 * L ^ 2))`. -/
theorem hilbert_hoeffding {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {n : ℕ} (hn : 0 < n) {ξ : Fin n → Ω → H} (h_indep : iIndepFun ξ P)
    (h_meas : ∀ i, AEMeasurable (ξ i) P) {L t : ℝ}
    (h_mean : ∀ i, ∫ ω, ξ i ω ∂P = 0)
    (h_bound : ∀ i, ∀ᵐ ω ∂P, ‖ξ i ω‖ ≤ L) (hL : 0 < L) (ht : 0 < t) :
    P.real {ω | t ≤ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ξ i ω‖} ≤
      2 * Real.exp (-((n : ℝ) * t ^ 2) / (2 * L ^ 2)) := by
  have _ : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  refine (h_indep.measureReal_norm_average_ge_le_hoeffding hn h_meas h_mean h_bound hL
    ht.le).trans_eq ?_
  rw [neg_mul]

end Hoeffding

/-! ### 2. Hilbert-Space Bennett Inequality (Proposition C.2) -/

section Bennett

/-- **Hilbert-space Bennett confidence inequality** (`\label{prop:bennett}`,
`appendix.tex:1020–1036`; Pinelis 1994, Theorem 3.4; Smale–Zhou 2007, Lemma 2): for `0 < n`
independent random vectors `ξ : Fin n → Ω → H` in a separable real Hilbert space with common mean
`m`, `‖ξ i ω‖ ≤ L` a.s. (`0 ≤ L`), `∫ ‖ξ i‖ ^ 2 ∂P ≤ σ ^ 2` (`0 ≤ σ`), and `δ ∈ (0, 1)`,
`1 - δ ≤ P.real {ω | ‖(n : ℝ)⁻¹ • ∑ i, ξ i ω - m‖ ≤`
`  2 * L * log (2 / δ) / n + √(2 * σ ^ 2 * log (2 / δ) / n)}`. -/
theorem hilbert_bennett {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {n : ℕ} (hn : 0 < n) {ξ : Fin n → Ω → H} (h_indep : iIndepFun ξ P)
    (h_meas : ∀ i, AEMeasurable (ξ i) P) {m : H} {L σ δ : ℝ}
    (h_mean : ∀ i, ∫ ω, ξ i ω ∂P = m)
    (h_bound : ∀ i, ∀ᵐ ω ∂P, ‖ξ i ω‖ ≤ L)
    (h_sq : ∀ i, ∫ ω, ‖ξ i ω‖ ^ 2 ∂P ≤ σ ^ 2)
    (hL : 0 ≤ L) (hσ : 0 ≤ σ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ P.real {ω | ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ξ i ω - m‖ ≤
      2 * L * Real.log (2 / δ) / n + √(2 * σ ^ 2 * Real.log (2 / δ) / n)} := by
  have _ : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  exact h_indep.one_sub_le_measureReal_norm_average_sub_mean_le_bennett hn h_meas h_mean h_bound
    h_sq hL hσ hδ.1 hδ.2

/-- **I.i.d. specialization of the Hilbert-space Bennett confidence inequality** matching
`\label{prop:bennett}` (`appendix.tex:1022–1035`) verbatim: if `ξ₀, ξ 0, ..., ξ (n - 1)` are
i.i.d. with `‖ξ₀‖ ≤ L` a.s. and `σ ^ 2 = ∫ ‖ξ₀‖ ^ 2 ∂P`, then with probability at least `1 - δ`,
`‖(n : ℝ)⁻¹ • ∑ i, ξ i ω - ∫ ω', ξ₀ ω' ∂P‖ ≤`
`  2 * L * log (2 / δ) / n + √(2 * σ ^ 2 * log (2 / δ) / n)`. -/
theorem hilbert_bennett_iid {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {n : ℕ} (hn : 0 < n) {ξ₀ : Ω → H} {ξ : Fin n → Ω → H} (h_indep : iIndepFun ξ P)
    (h_iid : ∀ i, IdentDistrib (ξ i) ξ₀ P P) {L σ δ : ℝ}
    (h_bound : ∀ᵐ ω ∂P, ‖ξ₀ ω‖ ≤ L)
    (hσ_sq : σ ^ 2 = ∫ ω, ‖ξ₀ ω‖ ^ 2 ∂P)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ P.real {ω | ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ξ i ω - ∫ ω', ξ₀ ω' ∂P‖ ≤
      2 * L * Real.log (2 / δ) / n + √(2 * σ ^ 2 * Real.log (2 / δ) / n)} := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hL : 0 ≤ L := by
    obtain ⟨ω, hω⟩ := h_bound.exists
    exact (norm_nonneg (ξ₀ ω)).trans hω
  have h_meas : ∀ i, AEMeasurable (ξ i) P := fun i ↦ (h_iid i).aemeasurable_fst
  have h_mean : ∀ i, ∫ ω, ξ i ω ∂P = ∫ ω', ξ₀ ω' ∂P := fun i ↦ (h_iid i).integral_eq
  have h_bound_i : ∀ i, ∀ᵐ ω ∂P, ‖ξ i ω‖ ≤ L := fun i ↦
    (h_iid i).symm.ae_snd (measurable_norm measurableSet_Iic) h_bound
  have h_sq_i : ∀ i, ∫ ω, ‖ξ i ω‖ ^ 2 ∂P ≤ |σ| ^ 2 := fun i ↦ by
    rw [sq_abs, hσ_sq]
    exact ((h_iid i).comp (measurable_norm.pow_const 2)).integral_eq.le
  simpa only [sq_abs] using hilbert_bennett hn h_indep h_meas h_mean h_bound_i h_sq_i hL
    (abs_nonneg σ) hδ

end Bennett

/-! ### 3. Normed-Space Fuk–Nagaev Inequality (Proposition C.3, Yurinsky 1995 Theorem 3.5.1) -/

section YurinskyFukNagaev

/-- Explicit `q`-dependent prefactor `c₁(q) = (2 * (1 + 2 / q)) ^ q` in Yurinsky's normed-space
Fuk–Nagaev inequality. -/
noncomputable def yurinskyC1 (q : ℕ) : ℝ :=
  (2 * (1 + 2 / (q : ℝ))) ^ q

/-- Explicit `q`-dependent exponential rate `c₂(q) = 1 / (2 * (q + 2) ^ 2 * exp q)` in Yurinsky's
normed-space Fuk–Nagaev inequality. -/
noncomputable def yurinskyC2 (q : ℕ) : ℝ :=
  1 / (2 * ((q : ℝ) + 2) ^ 2 * Real.exp (q : ℝ))

theorem yurinskyC1_def (q : ℕ) :
    yurinskyC1 q = (2 * (1 + 2 / (q : ℝ))) ^ q := by
  rfl

theorem yurinskyC2_def (q : ℕ) :
    yurinskyC2 q = 1 / (2 * ((q : ℝ) + 2) ^ 2 * Real.exp (q : ℝ)) := by
  rfl

/-- Lower bound `1 ≤ yurinskyC1 q` for every `q : ℕ`. -/
theorem one_le_yurinskyC1 (q : ℕ) : 1 ≤ yurinskyC1 q := by
  rw [yurinskyC1_def]
  have hdiv : (0 : ℝ) ≤ 2 / (q : ℝ) := div_nonneg (by norm_num) (Nat.cast_nonneg q)
  exact one_le_pow₀ (by linarith)

/-- Strict positivity of `yurinskyC1 q` for every `q : ℕ`. -/
theorem yurinskyC1_pos (q : ℕ) : 0 < yurinskyC1 q :=
  lt_of_lt_of_le zero_lt_one (one_le_yurinskyC1 q)

/-- Strict positivity of `yurinskyC2 q` for every `q : ℕ`. -/
theorem yurinskyC2_pos (q : ℕ) : 0 < yurinskyC2 q := by
  rw [yurinskyC2_def]
  have h1 : (0 : ℝ) < ((q : ℝ) + 2) ^ 2 := sq_pos_of_pos (by positivity)
  have h2 : (0 : ℝ) < Real.exp (q : ℝ) := Real.exp_pos _
  exact div_pos zero_lt_one (mul_pos (mul_pos zero_lt_two h1) h2)

/-- Elementary convexity power bound `(a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p)` for `a, b ≥ 0`
and `1 ≤ p`. -/
private lemma add_rpow_le_two_pow_sub_one_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 1 ≤ p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by
  let za : ℝ≥0 := ⟨a, ha⟩
  let zb : ℝ≥0 := ⟨b, hb⟩
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow za zb hp

/-- Measurability of the norm of a finite sum of `m`-measurable random vectors in any normed space
with measurable addition and measurable norm (without separability). -/
private lemma measurable_norm_finset_sum {Ω E ι : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [MeasurableAdd₂ E] (h_norm : Measurable (norm : E → ℝ))
    [MeasurableSpace Ω] (s : Finset ι) {X : ι → Ω → E}
    (hX : ∀ i ∈ s, Measurable (X i)) :
    Measurable (fun ω ↦ ‖∑ i ∈ s, X i ω‖) :=
  h_norm.comp (Finset.measurable_sum s hX)

/-- Strong measurability of `‖∑ i ∈ s, X i ω‖` with respect to any sub-σ-algebra `m` above
`comap (X i)` for `i ∈ s`, without assuming separability of `E`. -/
private lemma stronglyMeasurable_norm_finset_sum_of_comap_le {Ω E ι : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    (h_norm : Measurable (norm : E → ℝ)) (m : MeasurableSpace Ω) (s : Finset ι)
    {X : ι → Ω → E} (hX : ∀ i ∈ s, MeasurableSpace.comap (X i) inferInstance ≤ m) :
    StronglyMeasurable[m] (fun ω ↦ ‖∑ i ∈ s, X i ω‖) := by
  let _ : MeasurableSpace Ω := m
  exact (measurable_norm_finset_sum h_norm s fun i hi ↦
    measurable_iff_comap_le.mpr (hX i hi)).stronglyMeasurable

/-- Strong measurability of `‖X ω‖ ^ p` with respect to `m` when `comap X ≤ m`. -/
private lemma stronglyMeasurable_norm_rpow_of_comap_le {Ω E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (h_norm : Measurable (norm : E → ℝ)) (m : MeasurableSpace Ω)
    {X : Ω → E} (hle : MeasurableSpace.comap X inferInstance ≤ m) (p : ℝ) :
    StronglyMeasurable[m] (fun ω ↦ ‖X ω‖ ^ p) := by
  let _ : MeasurableSpace Ω := m
  exact ((h_norm.comp (measurable_iff_comap_le.mpr hle)).pow_const p).stronglyMeasurable

/-- Integrability of `‖∑ i ∈ s, ξ i ω‖` when each `‖ξ i ω‖` is integrable. -/
private lemma integrable_norm_finset_sum {Ω E ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    (h_norm : Measurable (norm : E → ℝ)) {s : Finset ι} {ξ : ι → Ω → E}
    (h_meas : ∀ i, Measurable (ξ i))
    (h_int : ∀ i, Integrable (fun ω ↦ ‖ξ i ω‖) P) :
    Integrable (fun ω ↦ ‖∑ i ∈ s, ξ i ω‖) P := by
  have hsum_int : Integrable (fun ω ↦ ∑ i ∈ s, ‖ξ i ω‖) P :=
    integrable_finsetSum s fun i _ ↦ h_int i
  have hf_meas : Measurable (fun ω ↦ ‖∑ i ∈ s, ξ i ω‖) :=
    measurable_norm_finset_sum h_norm s fun i _ ↦ h_meas i
  refine hsum_int.mono' hf_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_sum_le s fun i ↦ ξ i ω

/-- Coordinate filtration generated by the first `k` variables `ξ 0, ..., ξ (k - 1)`. -/
private def coordFiltration {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] {n : ℕ}
    (ξ : Fin n → Ω → E) (h_meas : ∀ i, Measurable (ξ i)) : Filtration ℕ mΩ where
  seq k := ⨆ (i : Fin n) (_ : (i : ℕ) < k), MeasurableSpace.comap (ξ i) inferInstance
  mono' _ _ hjk := iSup_le fun i ↦ iSup_le fun hij ↦
    le_iSup₂_of_le i (Nat.lt_of_lt_of_le hij hjk) le_rfl
  le' _ := iSup₂_le fun i _ ↦ (h_meas i).comap_le

private lemma coordFiltration_zero {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {n : ℕ} (ξ : Fin n → Ω → E) (h_meas : ∀ i, Measurable (ξ i)) :
    coordFiltration ξ h_meas 0 = ⊥ := by
  change (⨆ (i : Fin n) (_ : (i : ℕ) < 0), MeasurableSpace.comap (ξ i) inferInstance) = ⊥
  simp

private lemma comap_le_coordFiltration {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {n : ℕ} {ξ : Fin n → Ω → E} (h_meas : ∀ i, Measurable (ξ i))
    {k : ℕ} {i : Fin n} (hik : (i : ℕ) < k) :
    MeasurableSpace.comap (ξ i) inferInstance ≤ coordFiltration ξ h_meas k :=
  le_iSup₂ (f := fun (j : Fin n) (_ : (j : ℕ) < k) ↦ MeasurableSpace.comap (ξ j) inferInstance)
    i hik

@[instance_reducible]
private def futureSigma {Ω E : Type*} [MeasurableSpace E] {n : ℕ}
    (ξ : Fin n → Ω → E) (k : ℕ) : MeasurableSpace Ω :=
  ⨆ (i : Fin n) (_ : k < (i : ℕ)), MeasurableSpace.comap (ξ i) inferInstance

private lemma comap_le_futureSigma {Ω E : Type*} [MeasurableSpace E] {n : ℕ}
    {ξ : Fin n → Ω → E} {k : ℕ} {i : Fin n} (hki : k < (i : ℕ)) :
    MeasurableSpace.comap (ξ i) inferInstance ≤ futureSigma ξ k :=
  le_iSup₂ (f := fun (j : Fin n) (_ : k < (j : ℕ)) ↦ MeasurableSpace.comap (ξ j) inferInstance)
    i hki

private lemma futureSigma_le {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] {n : ℕ}
    {ξ : Fin n → Ω → E} (h_meas : ∀ i, Measurable (ξ i)) (k : ℕ) :
    futureSigma ξ k ≤ mΩ :=
  iSup₂_le fun i _ ↦ (h_meas i).comap_le

/-- Jensen and `(a + b)^p ≤ 2^(p-1) (a^p + b^p)` step for a Doob martingale difference `d k`:
given `|d k| ≤ᵐ[P] ‖ξ k‖ + ∫ ‖ξ k‖ ∂P`, `|d k|^p` is integrable and
`P[|d k|^p | ℱ k] ≤ᵐ[P] 2^p * ∫ ‖ξ k‖^p ∂P`. -/
private lemma condExp_abs_doobDiff_rpow_le {Ω E : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [MeasurableSpace E]
    (h_norm : Measurable (norm : E → ℝ)) {n : ℕ} {ξ : Fin n → Ω → E}
    (h_meas : ∀ i, Measurable (ξ i)) {ℱ : Filtration ℕ mΩ} {k : ℕ} {dk : Ω → ℝ}
    (hdk_meas : StronglyMeasurable[ℱ (k + 1)] dk) {i₀ : Fin n}
    (h_indep_i₀ : Indep (MeasurableSpace.comap (ξ i₀) inferInstance) (ℱ k) P)
    (hdk_le : (fun ω ↦ |dk ω|) ≤ᵐ[P] fun ω ↦ ‖ξ i₀ ω‖ + ∫ ω', ‖ξ i₀ ω'‖ ∂P)
    {p : ℝ} (hp : 1 ≤ p) (hYp_int : Integrable (fun ω ↦ ‖ξ i₀ ω‖ ^ p) P) :
    Integrable (fun ω ↦ |dk ω| ^ p) P ∧
      P[fun ω ↦ |dk ω| ^ p | ℱ k] ≤ᵐ[P] fun _ ↦ (2 : ℝ) ^ p * ∫ ω', ‖ξ i₀ ω'‖ ^ p ∂P := by
  let Y : Ω → ℝ := fun ω ↦ ‖ξ i₀ ω‖
  let μY : ℝ := ∫ ω', Y ω' ∂P
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hμY_nn : 0 ≤ μY := integral_nonneg fun _ ↦ norm_nonneg _
  have h_ae_bound : ∀ᵐ ω ∂P, |dk ω| ^ p ≤ (2 : ℝ) ^ (p - 1) * (Y ω ^ p + μY ^ p) := by
    filter_upwards [hdk_le] with ω hω
    calc
      |dk ω| ^ p ≤ (Y ω + μY) ^ p := Real.rpow_le_rpow (abs_nonneg _) hω hp0.le
      _ ≤ (2 : ℝ) ^ (p - 1) * (Y ω ^ p + μY ^ p) :=
        add_rpow_le_two_pow_sub_one_mul (norm_nonneg _) hμY_nn hp
  have h_rhs_int : Integrable (fun ω ↦ (2 : ℝ) ^ (p - 1) * (Y ω ^ p + μY ^ p)) P :=
    (hYp_int.add (integrable_const (μY ^ p))).const_mul _
  have hdk_meas_Ω : Measurable dk := (hdk_meas.mono (ℱ.le (k + 1))).measurable
  have hdkp_meas : AEStronglyMeasurable (fun ω ↦ |dk ω| ^ p) P :=
    ((continuous_abs.rpow_const fun _ ↦ Or.inr hp0.le).measurable.comp
      hdk_meas_Ω).aestronglyMeasurable
  have hdkp_int : Integrable (fun ω ↦ |dk ω| ^ p) P := by
    refine h_rhs_int.mono' hdkp_meas ?_
    filter_upwards [h_ae_bound] with ω hω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    exact hω
  refine ⟨hdkp_int, ?_⟩
  have h_cond_mono :
      P[fun ω ↦ |dk ω| ^ p | ℱ k] ≤ᵐ[P]
        P[fun ω ↦ (2 : ℝ) ^ (p - 1) * (Y ω ^ p + μY ^ p) | ℱ k] :=
    condExp_mono hdkp_int h_rhs_int h_ae_bound
  have h_cond_smul :
      P[fun ω ↦ (2 : ℝ) ^ (p - 1) * (Y ω ^ p + μY ^ p) | ℱ k] =ᵐ[P]
        (2 : ℝ) ^ (p - 1) • P[fun ω ↦ Y ω ^ p + μY ^ p | ℱ k] :=
    condExp_smul ((2 : ℝ) ^ (p - 1)) (fun ω ↦ Y ω ^ p + μY ^ p) (ℱ k)
  have h_cond_add :
      P[fun ω ↦ Y ω ^ p + μY ^ p | ℱ k] =ᵐ[P]
        P[fun ω ↦ Y ω ^ p | ℱ k] + P[fun _ ↦ μY ^ p | ℱ k] :=
    condExp_add hYp_int (integrable_const _) (ℱ k)
  have hYp_meas_i₀ :
      StronglyMeasurable[MeasurableSpace.comap (ξ i₀) inferInstance] (fun ω ↦ Y ω ^ p) :=
    stronglyMeasurable_norm_rpow_of_comap_le h_norm _ le_rfl p
  have h_cond_indep : P[fun ω ↦ Y ω ^ p | ℱ k] =ᵐ[P] fun _ ↦ ∫ ω', Y ω' ^ p ∂P :=
    condExp_indep_eq (h_meas i₀).comap_le (ℱ.le k) hYp_meas_i₀ h_indep_i₀
  have h_cond_const : P[fun _ ↦ μY ^ p | ℱ k] = fun _ ↦ μY ^ p :=
    condExp_const (ℱ.le k) (μY ^ p)
  have hjensen_ae : (‖P[Y | ⊥] ·‖ ^ p) ≤ᵐ[P] P[(‖Y ·‖ ^ p) | ⊥] := by
    refine Integrable.norm_condExp_rpow_le hp ?_
    simpa only [Y, Real.norm_of_nonneg (norm_nonneg _)] using hYp_int
  have h_jensen : μY ^ p ≤ ∫ ω', Y ω' ^ p ∂P := by
    obtain ⟨ω, hω⟩ := hjensen_ae.exists
    dsimp only at hω
    rw [condExp_bot, condExp_bot] at hω
    dsimp only [μY, Y] at hμY_nn ⊢
    rw [Real.norm_of_nonneg hμY_nn] at hω
    simpa only [Y, Real.norm_of_nonneg (norm_nonneg _)] using hω
  filter_upwards [h_cond_mono, h_cond_smul, h_cond_add, h_cond_indep] with ω h1 h2 h3 h4
  rw [h2, Pi.smul_apply, h3, Pi.add_apply, h4, h_cond_const, smul_eq_mul] at h1
  refine h1.trans ?_
  have h2p : (2 : ℝ) ^ (p - 1) * (2 * ∫ ω', Y ω' ^ p ∂P) = (2 : ℝ) ^ p * ∫ ω', Y ω' ^ p ∂P := by
    have hpow : (2 : ℝ) ^ p = (2 : ℝ) ^ (p - 1) * 2 := by
      calc
        (2 : ℝ) ^ p = (2 : ℝ) ^ ((p - 1) + 1) := by ring_nf
        _ = (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (1 : ℝ) := Real.rpow_add zero_lt_two (p - 1) 1
        _ = (2 : ℝ) ^ (p - 1) * 2 := by rw [Real.rpow_one]
    rw [hpow]; ring
  calc
    (2 : ℝ) ^ (p - 1) * (∫ ω', Y ω' ^ p ∂P + μY ^ p)
        ≤ (2 : ℝ) ^ (p - 1) * (∫ ω', Y ω' ^ p ∂P + ∫ ω', Y ω' ^ p ∂P) :=
          mul_le_mul_of_nonneg_left (add_le_add_right h_jensen (∫ ω', Y ω' ^ p ∂P))
            (by positivity)
    _ = (2 : ℝ) ^ (p - 1) * (2 * ∫ ω', Y ω' ^ p ∂P) := by ring
    _ = (2 : ℝ) ^ p * ∫ ω', Y ω' ^ p ∂P := h2p

/-- **Normed-space Fuk–Nagaev inequality** (Yurinsky 1995, Theorem 3.5.1;
`\label{prop:fn_yurinsky}`, `appendix.tex:1055–1081`): for mutually independent random variables
`ξ : Fin n → Ω → E` in a general real normed space with measurable addition and measurable norm
(no Hilbert structure, separability, centering, or identical distributions required), with `3 ≤ q`,
`MemLp (fun ω ↦ ‖ξ i ω‖) q P`, `∑ i, ∫ ‖ξ i‖ ^ 2 ∂P ≤ B ^ 2` (`0 < B`), and
`∑ i, ∫ ‖ξ i‖ ^ q ∂P ≤ A` (`0 < A`), for every `0 < t`:
`P.real {ω | t * B ≤ ‖∑ i, ξ i ω‖ - ∫ ω', ‖∑ i, ξ i ω'‖ ∂P} ≤`
`  yurinskyC1 q * (A / (B ^ q * t ^ q) + exp (-yurinskyC2 q * t ^ 2))`. -/
theorem normed_fukNagaev_sub_mean_norm {Ω E : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    (h_norm : Measurable (norm : E → ℝ))
    {n q : ℕ} (hq : 3 ≤ q) {ξ : Fin n → Ω → E} (h_indep : iIndepFun ξ P)
    (h_meas : ∀ i, Measurable (ξ i))
    (h_memLp : ∀ i, MemLp (fun ω ↦ ‖ξ i ω‖) q P)
    {B A t : ℝ} (hB : 0 < B) (hA : 0 < A) (ht : 0 < t)
    (h_sq : ∑ i : Fin n, ∫ ω, ‖ξ i ω‖ ^ 2 ∂P ≤ B ^ 2)
    (h_q : ∑ i : Fin n, ∫ ω, ‖ξ i ω‖ ^ q ∂P ≤ A) :
    P.real {ω | t * B ≤ ‖∑ i : Fin n, ξ i ω‖ - ∫ ω', ‖∑ i : Fin n, ξ i ω'‖ ∂P} ≤
      yurinskyC1 q * (A / (B ^ q * t ^ q) + Real.exp (-yurinskyC2 q * t ^ 2)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let ℱ := coordFiltration ξ h_meas
  let f : Ω → ℝ := fun ω ↦ ‖∑ i : Fin n, ξ i ω‖
  let d : ℕ → Ω → ℝ := fun k ↦ if k < n then P[f | ℱ (k + 1)] - P[f | ℱ k] else 0
  have hY_int : ∀ i, Integrable (fun ω ↦ ‖ξ i ω‖) P := fun i ↦
    memLp_one_iff_integrable.mp
      ((h_memLp i).mono_exponent (by exact_mod_cast (by omega : 1 ≤ q)))
  have hY2_int : ∀ i, Integrable (fun ω ↦ ‖ξ i ω‖ ^ (2 : ℝ)) P := fun i ↦ by
    have h2 : Integrable (fun ω ↦ ‖‖ξ i ω‖‖ ^ 2) P :=
      ((h_memLp i).mono_exponent (by exact_mod_cast (by omega : 2 ≤ q))).integrable_norm_pow
        (by decide)
    simpa only [norm_norm, Real.rpow_two] using h2
  have hYq_int : ∀ i, Integrable (fun ω ↦ ‖ξ i ω‖ ^ (q : ℝ)) P := fun i ↦ by
    have hq_int : Integrable (fun ω ↦ ‖‖ξ i ω‖‖ ^ q) P :=
      (h_memLp i).integrable_norm_pow (by omega)
    simpa only [norm_norm, Real.rpow_natCast] using hq_int
  have hf_int : Integrable f P := integrable_norm_finset_sum h_norm h_meas hY_int
  have hf_meas_n : StronglyMeasurable[ℱ n] f :=
    stronglyMeasurable_norm_finset_sum_of_comap_le h_norm (ℱ n) Finset.univ
      fun i _ ↦ comap_le_coordFiltration h_meas i.isLt
  have hdk_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (d k) := fun k ↦ by
    by_cases hk : k < n
    · simp only [d, hk, ↓reduceIte]
      exact stronglyMeasurable_condExp.sub (stronglyMeasurable_condExp.mono (ℱ.mono k.le_succ))
    · simp only [d, hk, ↓reduceIte]; exact stronglyMeasurable_zero
  have hd_mart : IsMartingaleDifference d ℱ P := by
    rw [isMartingaleDifference_iff]
    refine ⟨hdk_meas, fun k ↦ ?_, fun k ↦ ?_⟩
    · by_cases hk : k < n
      · simp only [d, hk, ↓reduceIte]
        exact integrable_condExp.sub integrable_condExp
      · simp only [d, hk, ↓reduceIte]; exact integrable_zero _ _ _
    · by_cases hk : k < n
      · simp only [d, hk, ↓reduceIte]
        have hsub := condExp_sub (integrable_condExp : Integrable P[f | ℱ (k + 1)] P)
          (integrable_condExp : Integrable P[f | ℱ k] P) (ℱ k)
        have h1 : P[P[f | ℱ (k + 1)] | ℱ k] =ᵐ[P] P[f | ℱ k] :=
          condExp_condExp_of_le (ℱ.mono k.le_succ) (ℱ.le (k + 1))
        have h2 : P[P[f | ℱ k] | ℱ k] =ᵐ[P] P[f | ℱ k] :=
          (condExp_of_stronglyMeasurable (ℱ.le k) stronglyMeasurable_condExp
            integrable_condExp).eventuallyEq
        filter_upwards [hsub, h1, h2] with ω hω1 hω2 hω3
        simp only [Pi.sub_apply, Pi.zero_apply] at hω1 hω2 hω3 ⊢
        linarith
      · simp only [d, hk, ↓reduceIte]; rw [condExp_zero]
  have h_tele : martingaleSum d n =ᵐ[P] fun ω ↦ f ω - ∫ ω', f ω' ∂P := by
    have hsum_eq (ω : Ω) : martingaleSum d n ω = P[f | ℱ n] ω - P[f | ℱ 0] ω := by
      rw [martingaleSum_def]
      have hcongr : ∑ k ∈ Finset.range n, d k ω =
          ∑ k ∈ Finset.range n, (P[f | ℱ (k + 1)] ω - P[f | ℱ k] ω) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp only [d, Finset.mem_range.mp hk, ↓reduceIte, Pi.sub_apply]
      rw [hcongr, Finset.sum_range_sub (fun k ↦ P[f | ℱ k] ω) n]
    have h_end : P[f | ℱ n] =ᵐ[P] f :=
      (condExp_of_stronglyMeasurable (ℱ.le n) hf_meas_n hf_int).eventuallyEq
    have h_bot : P[f | ℱ 0] = fun _ ↦ ∫ ω', f ω' ∂P := by
      rw [coordFiltration_zero, condExp_bot]
    filter_upwards [h_end] with ω hω
    rw [hsum_eq ω, hω, h_bot]
  have h_indep_i₀ (k : ℕ) (hk : k < n) :
      Indep (MeasurableSpace.comap (ξ ⟨k, hk⟩) inferInstance) (ℱ k) P := by
    let i₀ : Fin n := ⟨k, hk⟩
    have h_disj : Disjoint ({i₀} : Set (Fin n)) {i : Fin n | (i : ℕ) < k} :=
      Set.disjoint_left.mpr fun i hi1 hi2 ↦ by
        simp only [Set.mem_singleton_iff] at hi1
        simp only [Set.mem_ofPred_eq] at hi2
        subst hi1
        exact Nat.lt_irrefl k hi2
    have h_ind := indep_iSup_of_disjoint (fun i ↦ (h_meas i).comap_le) h_indep h_disj
    rw [_root_.iSup_singleton] at h_ind
    exact h_ind
  have hdk_bound (k : ℕ) (hk : k < n) :
      (fun ω ↦ |d k ω|) ≤ᵐ[P] fun ω ↦ ‖ξ ⟨k, hk⟩ ω‖ + ∫ ω', ‖ξ ⟨k, hk⟩ ω'‖ ∂P := by
    let i₀ : Fin n := ⟨k, hk⟩
    let s_k : Finset (Fin n) := Finset.univ.erase i₀
    let f_k : Ω → ℝ := fun ω ↦ ‖∑ i ∈ s_k, ξ i ω‖
    let Y : Ω → ℝ := fun ω ↦ ‖ξ i₀ ω‖
    have hf_k_int : Integrable f_k P := integrable_norm_finset_sum h_norm h_meas hY_int
    have hm_future_le : futureSigma ξ k ≤ mΩ := futureSigma_le h_meas k
    have h_disj_fut : Disjoint {i : Fin n | (i : ℕ) < k + 1} {i : Fin n | k < (i : ℕ)} :=
      Set.disjoint_left.mpr fun i hi1 hi2 ↦ by
        simp only [Set.mem_ofPred_eq] at hi1 hi2
        omega
    have h_indep_fut : Indep (ℱ (k + 1)) (futureSigma ξ k) P :=
      indep_iSup_of_disjoint (fun i ↦ (h_meas i).comap_le) h_indep h_disj_fut
    have hf_k_meas_sup : StronglyMeasurable[ℱ k ⊔ futureSigma ξ k] f_k := by
      refine stronglyMeasurable_norm_finset_sum_of_comap_le h_norm (ℱ k ⊔ futureSigma ξ k) s_k
        fun i hi ↦ ?_
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      have hnat_ne : (i : ℕ) ≠ k := fun heq ↦ hne (Fin.ext heq)
      rcases lt_or_gt_of_ne hnat_ne with hlt | hgt
      · exact le_trans (comap_le_coordFiltration h_meas hlt) le_sup_left
      · exact le_trans (comap_le_futureSigma hgt) le_sup_right
    have h_fk_cond : P[f_k | ℱ (k + 1)] =ᵐ[P] P[f_k | ℱ k] :=
      h_indep_fut.condExp_eq_of_le_of_stronglyMeasurable_sup (ℱ.mono k.le_succ) (ℱ.le (k + 1))
        hm_future_le hf_k_meas_sup hf_k_int
    have h_abs_diff (ω : Ω) : |f ω - f_k ω| ≤ Y ω := by
      have hsplit : ∑ i : Fin n, ξ i ω = ξ i₀ ω + ∑ i ∈ s_k, ξ i ω :=
        (Finset.add_sum_erase Finset.univ (fun i ↦ ξ i ω) (Finset.mem_univ i₀)).symm
      have hsub : (∑ i : Fin n, ξ i ω) - ∑ i ∈ s_k, ξ i ω = ξ i₀ ω := by
        rw [hsplit, add_sub_cancel_right]
      calc
        |f ω - f_k ω| ≤ ‖(∑ i : Fin n, ξ i ω) - ∑ i ∈ s_k, ξ i ω‖ :=
          abs_norm_sub_norm_le _ _
        _ = Y ω := by rw [hsub]
    have hY_meas_i₀ :
        StronglyMeasurable[MeasurableSpace.comap (ξ i₀) inferInstance] Y := by
      simpa only [Y, Real.rpow_one] using
        stronglyMeasurable_norm_rpow_of_comap_le h_norm _ le_rfl 1
    have hY_meas_succ : StronglyMeasurable[ℱ (k + 1)] Y := by
      simpa only [Y, Real.rpow_one] using
        stronglyMeasurable_norm_rpow_of_comap_le h_norm (ℱ (k + 1))
          (comap_le_coordFiltration h_meas (Nat.lt_succ_self k)) 1
    have h_cond_succ_Y : P[Y | ℱ (k + 1)] =ᵐ[P] Y :=
      (condExp_of_stronglyMeasurable (ℱ.le (k + 1)) hY_meas_succ (hY_int i₀)).eventuallyEq
    have h_cond_k_Y : P[Y | ℱ k] =ᵐ[P] fun _ ↦ ∫ ω', Y ω' ∂P :=
      condExp_indep_eq (h_meas i₀).comap_le (ℱ.le k) hY_meas_i₀ (h_indep_i₀ k hk)
    have h_succ_le : (fun ω ↦ |P[f - f_k | ℱ (k + 1)] ω|) ≤ᵐ[P] P[Y | ℱ (k + 1)] :=
      (abs_condExp_ae_le_condExp_abs (f - f_k)).trans
        (condExp_mono (hf_int.sub hf_k_int).abs (hY_int i₀) (Eventually.of_forall h_abs_diff))
    have h_k_le : (fun ω ↦ |P[f - f_k | ℱ k] ω|) ≤ᵐ[P] P[Y | ℱ k] :=
      (abs_condExp_ae_le_condExp_abs (f - f_k)).trans
        (condExp_mono (hf_int.sub hf_k_int).abs (hY_int i₀) (Eventually.of_forall h_abs_diff))
    have h_sub_succ := condExp_sub hf_int hf_k_int (ℱ (k + 1))
    have h_sub_k := condExp_sub hf_int hf_k_int (ℱ k)
    filter_upwards [h_fk_cond, h_cond_succ_Y, h_cond_k_Y, h_succ_le, h_k_le, h_sub_succ, h_sub_k]
      with ω hfk hY1 hY2 hs1 hs2 hss hsk
    have hd_eq : d k ω = P[f - f_k | ℱ (k + 1)] ω - P[f - f_k | ℱ k] ω := by
      simp only [d, hk, ↓reduceIte, Pi.sub_apply]
      rw [hss, hsk]
      simp only [Pi.sub_apply] at hfk ⊢
      linarith
    rw [hd_eq]
    calc
      |P[f - f_k | ℱ (k + 1)] ω - P[f - f_k | ℱ k] ω|
          ≤ |P[f - f_k | ℱ (k + 1)] ω| + |P[f - f_k | ℱ k] ω| := abs_sub _ _
      _ ≤ P[Y | ℱ (k + 1)] ω + P[Y | ℱ k] ω := add_le_add hs1 hs2
      _ = Y ω + ∫ ω', Y ω' ∂P := by rw [hY1, hY2]
  have h2_bound_term (k : ℕ) (hk : k < n) :
      P[fun ω ↦ (d k ω) ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ (4 : ℝ) * ∫ ω', ‖ξ ⟨k, hk⟩ ω'‖ ^ 2 ∂P := by
    have hstep := (condExp_abs_doobDiff_rpow_le h_norm h_meas (hdk_meas k) (h_indep_i₀ k hk)
      (hdk_bound k hk) (by norm_num : (1 : ℝ) ≤ 2) (hY2_int ⟨k, hk⟩)).2
    have h2sq : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    simpa only [Real.rpow_two, sq_abs, h2sq] using hstep
  have hq_step (k : ℕ) (hk : k < n) :
      Integrable (fun ω ↦ |d k ω| ^ (q : ℝ)) P ∧
        P[fun ω ↦ |d k ω| ^ (q : ℝ) | ℱ k] ≤ᵐ[P]
          fun _ ↦ (2 : ℝ) ^ q * ∫ ω', ‖ξ ⟨k, hk⟩ ω'‖ ^ q ∂P := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
    have hstep := condExp_abs_doobDiff_rpow_le h_norm h_meas (hdk_meas k) (h_indep_i₀ k hk)
      (hdk_bound k hk) hq1 (hYq_int ⟨k, hk⟩)
    refine ⟨hstep.1, ?_⟩
    simpa only [Real.rpow_natCast] using hstep.2
  have hv_sum :
      (∑ k ∈ Finset.range n, P[fun ω ↦ (d k ω) ^ 2 | ℱ k]) ≤ᵐ[P] fun _ ↦ 4 * B ^ 2 := by
    let g2 : ℕ → ℝ := fun k ↦ if hk : k < n then (4 : ℝ) * ∫ ω', ‖ξ ⟨k, hk⟩ ω'‖ ^ 2 ∂P else 0
    have hall : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range n, P[fun ω' ↦ (d k ω') ^ 2 | ℱ k] ω ≤ g2 k :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun k hk ↦ by
        have hk' : k < n := Finset.mem_range.mp hk
        filter_upwards [h2_bound_term k hk'] with ω hω
        simpa only [g2, hk', ↓reduceDIte] using hω
    have hsum_cast : ∑ k ∈ Finset.range n, g2 k = 4 * ∑ i : Fin n, ∫ ω', ‖ξ i ω'‖ ^ 2 ∂P := by
      have hcongr : ∑ i : Fin n, g2 i = ∑ i : Fin n, (4 : ℝ) * ∫ ω', ‖ξ i ω'‖ ^ 2 ∂P := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [g2, i.isLt, ↓reduceDIte, Fin.eta]
      rw [Finset.mul_sum, ← hcongr, Fin.sum_univ_eq_sum_range g2 n]
    filter_upwards [hall] with ω hω
    simp only [Finset.sum_apply]
    calc
      ∑ k ∈ Finset.range n, P[fun ω' ↦ (d k ω') ^ 2 | ℱ k] ω
          ≤ ∑ k ∈ Finset.range n, g2 k := Finset.sum_le_sum fun k hk ↦ hω k hk
      _ = 4 * ∑ i : Fin n, ∫ ω', ‖ξ i ω'‖ ^ 2 ∂P := hsum_cast
      _ ≤ 4 * B ^ 2 := mul_le_mul_of_nonneg_left h_sq (by norm_num)
  have hcp_sum :
      (∑ k ∈ Finset.range n, P[fun ω ↦ |d k ω| ^ (q : ℝ) | ℱ k]) ≤ᵐ[P]
        fun _ ↦ (2 : ℝ) ^ q * A := by
    let gq : ℕ → ℝ := fun k ↦ if hk : k < n then (2 : ℝ) ^ q * ∫ ω', ‖ξ ⟨k, hk⟩ ω'‖ ^ q ∂P else 0
    have hall : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range n,
        P[fun ω' ↦ |d k ω'| ^ (q : ℝ) | ℱ k] ω ≤ gq k :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun k hk ↦ by
        have hk' : k < n := Finset.mem_range.mp hk
        filter_upwards [(hq_step k hk').2] with ω hω
        simpa only [gq, hk', ↓reduceDIte] using hω
    have hsum_cast :
        ∑ k ∈ Finset.range n, gq k = (2 : ℝ) ^ q * ∑ i : Fin n, ∫ ω', ‖ξ i ω'‖ ^ q ∂P := by
      have hcongr :
          ∑ i : Fin n, gq i = ∑ i : Fin n, (2 : ℝ) ^ q * ∫ ω', ‖ξ i ω'‖ ^ q ∂P := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [gq, i.isLt, ↓reduceDIte, Fin.eta]
      rw [Finset.mul_sum, ← hcongr, Fin.sum_univ_eq_sum_range gq n]
    filter_upwards [hall] with ω hω
    simp only [Finset.sum_apply]
    calc
      ∑ k ∈ Finset.range n, P[fun ω' ↦ |d k ω'| ^ (q : ℝ) | ℱ k] ω
          ≤ ∑ k ∈ Finset.range n, gq k := Finset.sum_le_sum fun k hk ↦ hω k hk
      _ = (2 : ℝ) ^ q * ∑ i : Fin n, ∫ ω', ‖ξ i ω'‖ ^ q ∂P := hsum_cast
      _ ≤ (2 : ℝ) ^ q * A := mul_le_mul_of_nonneg_left h_q (by positivity)
  have hfn := hd_mart.measureReal_martingaleSum_ge_le_fukNagaev
    (p := (q : ℝ)) (by exact_mod_cast (by omega : 2 ≤ q)) n
    (fun k hk ↦ (hq_step k hk).1) (v := 4 * B ^ 2) (c_p := (2 : ℝ) ^ q * A)
    (by positivity) (by positivity) hv_sum hcp_sum (x := t * B) (mul_pos ht hB)
  have hmeas_eq :
      P.real {ω | t * B ≤ f ω - ∫ ω', f ω' ∂P} = P.real {ω | t * B ≤ martingaleSum d n ω} := by
    refine measureReal_congr ?_
    filter_upwards [h_tele] with ω hω
    simp only [hω]
  rw [hmeas_eq]
  refine hfn.trans ?_
  have hexp_eq :
      -(t * B) ^ 2 / (2 * ((((q : ℝ) + 2) ^ 2 * Real.exp (q : ℝ) / 4) * (4 * B ^ 2))) =
        -yurinskyC2 q * t ^ 2 := by
    rw [yurinskyC2_def]
    field_simp [hB.ne', (Real.exp_pos (q : ℝ)).ne']
  have hpoly_eq :
      (1 + 2 / (q : ℝ)) ^ (q : ℝ) * ((2 : ℝ) ^ q * A) / (t * B) ^ (q : ℝ) =
        yurinskyC1 q * (A / (B ^ q * t ^ q)) := by
    rw [yurinskyC1_def, Real.rpow_natCast, Real.rpow_natCast, mul_pow, mul_pow]
    ring
  rw [hexp_eq, hpoly_eq, mul_add]
  have hexp_le :
      Real.exp (-yurinskyC2 q * t ^ 2) ≤ yurinskyC1 q * Real.exp (-yurinskyC2 q * t ^ 2) :=
    le_mul_of_one_le_left (Real.exp_pos _).le (one_le_yurinskyC1 q)
  linarith

/-- Strict-moment-condition specialization matching `\label{prop:fn_yurinsky}` and
`\label{eq:fn_condition}` (`appendix.tex:1055–1081`) verbatim. -/
theorem normed_fukNagaev_sub_mean_norm_lt {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    (h_norm : Measurable (norm : E → ℝ))
    {n q : ℕ} (hq : 3 ≤ q) {ξ : Fin n → Ω → E} (h_indep : iIndepFun ξ P)
    (h_meas : ∀ i, Measurable (ξ i))
    (h_memLp : ∀ i, MemLp (fun ω ↦ ‖ξ i ω‖) q P)
    {B A t : ℝ} (hB : 0 < B) (hA : 0 < A) (ht : 0 < t)
    (h_sq : ∑ i : Fin n, ∫ ω, ‖ξ i ω‖ ^ 2 ∂P < B ^ 2)
    (h_q : ∑ i : Fin n, ∫ ω, ‖ξ i ω‖ ^ q ∂P < A) :
    P.real {ω | t * B ≤ ‖∑ i : Fin n, ξ i ω‖ - ∫ ω', ‖∑ i : Fin n, ξ i ω'‖ ∂P} ≤
      yurinskyC1 q * (A / (B ^ q * t ^ q) + Real.exp (-yurinskyC2 q * t ^ 2)) :=
  normed_fukNagaev_sub_mean_norm h_norm hq h_indep h_meas h_memLp hB hA ht h_sq.le h_q.le

end YurinskyFukNagaev

end Papers.arxiv_2505_14214
