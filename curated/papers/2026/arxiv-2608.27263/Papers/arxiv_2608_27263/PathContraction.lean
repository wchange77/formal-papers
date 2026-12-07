module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Chiara Cicolani, Elisa Continelli, and Cristina Pignotti, "Asymptotic consensus and flocking under
decaying persistent excitation on rooted digraphs", arXiv:2608.27263 (v1),
https://arxiv.org/abs/2608.27263. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2608_27263.DelayedComparison
public import Papers.arxiv_2608_27263.Preliminaries

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Rooted-Path Contraction Estimates for Delayed Linear Alignment (`arXiv:2608.27263v1`)

Epoch geometry, extremal directional projections and generalized diameters on epoch intervals,
rooted-path contraction constants `C*` and `Γ_n(ψ_low)`, unified inductive Grönwall contraction
along shortest paths from the root, and iterated product/log-sum/exponential decay consequences
underlying both first-order Hegselmann–Krause consensus and second-order Cucker–Smale velocity
flocking in Chiara Cicolani, Elisa Continelli, and Cristina Pignotti, *Asymptotic consensus and
flocking under decaying persistent excitation on rooted digraphs*, `arXiv:2608.27263v1`.
## Main declarations
* **Epoch geometry and extremal specializations**:
  `DelayedAlignment.epochStep`, `DelayedAlignment.epochRight`, `DelayedAlignment.epochLeft`,
  `DelayedAlignment.epochInterval`, `DelayedAlignment.epochScalarMin`,
  `DelayedAlignment.epochScalarMax`, `DelayedAlignment.epochGenDiam`,
  `DelayedAlignment.epochStep_pos`, `DelayedAlignment.epochRight_nonneg`,
  `DelayedAlignment.epochLeft_le_epochRight`, `DelayedAlignment.epochScalarMin_le_inner_of_ge`,
  `DelayedAlignment.inner_le_epochScalarMax_of_ge`,
  `DelayedAlignment.norm_sub_le_epochGenDiam_of_ge`, `DelayedAlignment.epochGenDiam_succ_le`,
  `DelayedAlignment.solDiam_le_epochGenDiam_of_ge`.
* **Contraction constants `C*` and `Γ_n(ψ_low)`**:
  `DelayedAlignment.baseContractionConst`, `DelayedAlignment.epochContractionFactor`,
  `DelayedAlignment.baseContractionConst_pos`,
  `DelayedAlignment.epochContractionFactor_eq_baseContractionConst_mul`,
  `DelayedAlignment.epochContractionFactor_mem_Ioo_of_alpha_tilde_le_inv`,
  `DelayedAlignment.epochContractionFactor_mem_Ioo`.
* **Unified rooted-path contraction theorem**:
  `DelayedAlignment.inner_le_epochScalarMax_sub_epochContractionFactor`,
  `DelayedAlignment.epochScalarMin_add_epochContractionFactor_le_inner`,
  `DelayedAlignment.inner_mem_Icc_epochContractionFactor`,
  `DelayedAlignment.epochScalarMax_sub_epochScalarMin_succ_le`,
  `DelayedAlignment.epochGenDiam_succ_le_one_sub_mul`.
* **Iterated product, log-sum, and exponential decay**:
  `DelayedAlignment.epochGenDiam_le_prod_one_sub_mul`,
  `DelayedAlignment.solDiam_le_exp_sum_log_mul`,
  `DelayedAlignment.solDiam_le_exp_decay_of_const_contraction`.
## Source correspondence
Coverage of Sections 3.1 and 4.1 (`arXiv:2608.27263v1`):
* Epoch intervals, directional extrema, and generalized diameters (`\label{quantonoff}`, lines
  307–328 and 609–629): `DelayedAlignment.epochStep`,
  `DelayedAlignment.epochRight`, `DelayedAlignment.epochLeft`, `DelayedAlignment.epochInterval`,
  `DelayedAlignment.epochScalarMin`, `DelayedAlignment.epochScalarMax`,
  `DelayedAlignment.epochGenDiam`.
* Epoch invariance and monotonicity (`\label{L1}`, lines 331–354 and 632–655):
  `DelayedAlignment.epochScalarMin_le_inner_of_ge`,
  `DelayedAlignment.inner_le_epochScalarMax_of_ge`,
  `DelayedAlignment.norm_sub_le_epochGenDiam_of_ge`, `DelayedAlignment.epochGenDiam_succ_le`,
  `DelayedAlignment.solDiam_le_epochGenDiam_of_ge`.
* Contraction constants (`\label{Gammaonoff}`,
  lines 375–382, 713–720, 755–758): `DelayedAlignment.baseContractionConst`,
  `DelayedAlignment.epochContractionFactor`,
  `DelayedAlignment.epochContractionFactor_eq_baseContractionConst_mul`,
  `DelayedAlignment.epochContractionFactor_mem_Ioo_of_alpha_tilde_le_inv`,
  `DelayedAlignment.epochContractionFactor_mem_Ioo`.
* Unified rooted-path contraction and diameter contraction (`\label{lemma3onoff}`, lines 370–518
  and 707–770):
  `DelayedAlignment.inner_le_epochScalarMax_sub_epochContractionFactor`,
  `DelayedAlignment.epochScalarMin_add_epochContractionFactor_le_inner`,
  `DelayedAlignment.inner_mem_Icc_epochContractionFactor`,
  `DelayedAlignment.epochScalarMax_sub_epochScalarMin_succ_le`,
  `DelayedAlignment.epochGenDiam_succ_le_one_sub_mul`.
* Iterated products, log-sums, and constant-rate exponential decay (lines 519–539, 798–806,
  867–873): `DelayedAlignment.epochGenDiam_le_prod_one_sub_mul`,
  `DelayedAlignment.solDiam_le_exp_sum_log_mul`,
  `DelayedAlignment.solDiam_le_exp_decay_of_const_contraction`.
## Formalization Notes
None.
-/
public section
open Filter Finset Function MeasureTheory Set
open scoped Topology
namespace Papers.arxiv_2608_27263
namespace DelayedAlignment
open _root_.Digraph
/-! ### Epoch geometry and extremal specializations -/
section EpochGeometry
/-- Length of a single rooted-path contraction epoch `γ_r * (T + τ) + τ`. -/
noncomputable def epochStep {V : Type*} (G : Digraph V) (r : V) (T τ : ℝ) : ℝ :=
  (G.ecc r : ℝ) * (T + τ) + τ
lemma epochStep_def {V : Type*} (G : Digraph V) (r : V) (T τ : ℝ) :
    epochStep G r T τ = (G.ecc r : ℝ) * (T + τ) + τ := by rfl
/-- Right endpoint `n * (γ_r * (T + τ) + τ)` of the `n`-th epoch interval `I_n`. -/
noncomputable def epochRight {V : Type*} (G : Digraph V) (r : V) (T τ : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * epochStep G r T τ
lemma epochRight_def {V : Type*} (G : Digraph V) (r : V) (T τ : ℝ) (n : ℕ) :
    epochRight G r T τ n = (n : ℝ) * epochStep G r T τ := by rfl
/-- Left endpoint `n * (γ_r * (T + τ) + τ) - τ` of the `n`-th epoch interval `I_n`. -/
noncomputable def epochLeft {V : Type*} (G : Digraph V) (r : V) (T τ : ℝ) (n : ℕ) : ℝ :=
  epochRight G r T τ n - τ
lemma epochLeft_def {V : Type*} (G : Digraph V) (r : V) (T τ : ℝ) (n : ℕ) :
    epochLeft G r T τ n = epochRight G r T τ n - τ := by rfl
/-- The `n`-th epoch time interval `I_n = [t_n - τ, t_n]`. -/
noncomputable def epochInterval {V : Type*} (G : Digraph V) (r : V) (T τ : ℝ) (n : ℕ) : Set ℝ :=
  Set.Icc (epochLeft G r T τ n) (epochRight G r T τ n)
lemma epochInterval_def {V : Type*} (G : Digraph V) (r : V) (T τ : ℝ) (n : ℕ) :
    epochInterval G r T τ n = Set.Icc (epochLeft G r T τ n) (epochRight G r T τ n) := by rfl
/-- Minimum directional scalar projection `⟨y i s, v⟩` across all agents and `s ∈ I_n`. -/
noncomputable def epochScalarMin {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
    (G : Digraph V) (r : V) (T τ : ℝ) (n : ℕ)
    (y : V → ℝ → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  windowScalarMin (epochLeft G r T τ n) (epochRight G r T τ n) y v

lemma epochScalarMin_def {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
    (G : Digraph V) (r : V) (T τ : ℝ) (n : ℕ)
    (y : V → ℝ → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    epochScalarMin G r T τ n y v =
      windowScalarMin (epochLeft G r T τ n) (epochRight G r T τ n) y v := by rfl

/-- Maximum directional scalar projection `⟨y i s, v⟩` across all agents and `s ∈ I_n`. -/
noncomputable def epochScalarMax {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
    (G : Digraph V) (r : V) (T τ : ℝ) (n : ℕ)
    (y : V → ℝ → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  windowScalarMax (epochLeft G r T τ n) (epochRight G r T τ n) y v

lemma epochScalarMax_def {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
    (G : Digraph V) (r : V) (T τ : ℝ) (n : ℕ)
    (y : V → ℝ → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    epochScalarMax G r T τ n y v =
      windowScalarMax (epochLeft G r T τ n) (epochRight G r T τ n) y v := by rfl

/-- Generalized diameter `max_{i, j} max_{σ, s ∈ I_n} ‖y i σ - y j s‖` on the `n`-th epoch
interval `I_n`. -/
noncomputable def epochGenDiam {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
    (G : Digraph V) (r : V) (T τ : ℝ) (n : ℕ)
    (y : V → ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  windowGenDiam (epochLeft G r T τ n) (epochRight G r T τ n) y

lemma epochGenDiam_def {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
    (G : Digraph V) (r : V) (T τ : ℝ) (n : ℕ)
    (y : V → ℝ → EuclideanSpace ℝ (Fin d)) :
    epochGenDiam G r T τ n y =
      windowGenDiam (epochLeft G r T τ n) (epochRight G r T τ n) y := by rfl

@[simp, grind =]
theorem epochRight_zero {V : Type*} (G : Digraph V) (r : V) (T τ : ℝ) :
    epochRight G r T τ 0 = 0 := by
  simp [epochRight_def]

@[simp, grind =]
theorem epochLeft_zero {V : Type*} (G : Digraph V) (r : V) (T τ : ℝ) :
    epochLeft G r T τ 0 = -τ := by
  simp [epochLeft_def]

@[simp, grind =]
theorem epochInterval_zero {V : Type*} (G : Digraph V) (r : V) (T τ : ℝ) :
    epochInterval G r T τ 0 = Set.Icc (-τ) 0 := by
  simp [epochInterval_def]

@[simp, grind =]
theorem epochScalarMin_zero {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
    (G : Digraph V) (r : V) (T τ : ℝ) (y : V → ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    epochScalarMin G r T τ 0 y v = windowScalarMin (-τ) 0 y v := by
  simp [epochScalarMin_def]

@[simp, grind =]
theorem epochScalarMax_zero {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
    (G : Digraph V) (r : V) (T τ : ℝ) (y : V → ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    epochScalarMax G r T τ 0 y v = windowScalarMax (-τ) 0 y v := by
  simp [epochScalarMax_def]

@[simp, grind =]
theorem epochGenDiam_zero {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
    (G : Digraph V) (r : V) (T τ : ℝ) (y : V → ℝ → EuclideanSpace ℝ (Fin d)) :
    epochGenDiam G r T τ 0 y = windowGenDiam (-τ) 0 y := by
  simp [epochGenDiam_def]

@[simp, grind =]
theorem epochRight_succ {V : Type*} (G : Digraph V) (r : V) (T τ : ℝ) (n : ℕ) :
    epochRight G r T τ (n + 1) = epochRight G r T τ n + epochStep G r T τ := by
  simp [epochRight_def, add_mul]

/-- The epoch step `epochStep G r T τ` is strictly positive whenever `0 ≤ T` and `0 < τ`. -/
theorem epochStep_pos {V : Type*} (G : Digraph V) (r : V) {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ) :
    0 < epochStep G r T τ := by
  rw [epochStep_def]
  have hecc : (0 : ℝ) ≤ G.ecc r := Nat.cast_nonneg _
  nlinarith

/-- Every epoch right endpoint `epochRight G r T τ n` is nonnegative for `0 ≤ T` and `0 < τ`. -/
theorem epochRight_nonneg {V : Type*} (G : Digraph V) (r : V) {T τ : ℝ}
    (hT : 0 ≤ T) (hτ : 0 < τ) (n : ℕ) : 0 ≤ epochRight G r T τ n := by
  rw [epochRight_def]
  exact mul_nonneg (Nat.cast_nonneg n) (epochStep_pos G r hT hτ).le

/-- The epoch left endpoint `epochLeft G r T τ n` never exceeds `epochRight G r T τ n` when
`0 ≤ τ`. -/
theorem epochLeft_le_epochRight {V : Type*} (G : Digraph V) (r : V) (T : ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) (n : ℕ) : epochLeft G r T τ n ≤ epochRight G r T τ n := by
  rw [epochLeft_def]
  linarith

/-- Epoch right endpoints are monotone in `n` when `0 ≤ T` and `0 < τ`. -/
theorem epochRight_mono {V : Type*} (G : Digraph V) (r : V) {T τ : ℝ}
    (hT : 0 ≤ T) (hτ : 0 < τ) {m n : ℕ} (hmn : m ≤ n) :
    epochRight G r T τ m ≤ epochRight G r T τ n := by
  rw [epochRight_def, epochRight_def]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) (epochStep_pos G r hT hτ).le

/-- Epoch left endpoints are monotone in `n` when `0 ≤ T` and `0 < τ`. -/
theorem epochLeft_mono {V : Type*} (G : Digraph V) (r : V) {T τ : ℝ}
    (hT : 0 ≤ T) (hτ : 0 < τ) {m n : ℕ} (hmn : m ≤ n) :
    epochLeft G r T τ m ≤ epochLeft G r T τ n := by
  rw [epochLeft_def, epochLeft_def]
  linarith [epochRight_mono G r hT hτ hmn]

/-- On `epochInterval G r T τ n`, all directional projections `⟨y i s, v⟩` are at least
`epochScalarMin G r T τ n y v` and at most `epochScalarMax G r T τ n y v` for all
`t ≥ epochLeft G r T τ n`. -/
theorem epochScalarMin_le_inner_of_ge {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
    {w τ_d : V → V → ℝ → ℝ} {τ : ℝ} {y₀ y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : IsLinearDelayedAlignmentSol w τ τ_d y₀ y) (hτ : 0 < τ)
    (hτ_mem : ∀ i j, ∀ t ≥ 0, τ_d i j t ∈ Set.Icc 0 τ)
    (hw_int : ∀ i j, ∀ T₁ ≥ 0, MeasureTheory.IntegrableOn (w i j) (Set.Icc 0 T₁))
    (hw_nn : ∀ i j, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi 0), 0 ≤ w i j t)
    (G : Digraph V) (r : V) {T : ℝ} (hT : 0 ≤ T) (n : ℕ)
    {t : ℝ} (ht : epochLeft G r T τ n ≤ t) (i : V) (v : EuclideanSpace ℝ (Fin d)) :
    epochScalarMin G r T τ n y v ≤ inner ℝ (y i t) v := by
  rw [epochLeft_def] at ht
  rw [epochScalarMin_def, epochLeft_def]
  exact windowScalarMin_le_inner_of_ge hy hτ hτ_mem hw_int hw_nn
    (epochRight_nonneg G r hT hτ n) ht i v

/-- For `t ≥ epochLeft G r T τ n`, every directional projection `⟨y i t, v⟩` is bounded above by
`epochScalarMax G r T τ n y v`. -/
theorem inner_le_epochScalarMax_of_ge {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
    {w τ_d : V → V → ℝ → ℝ} {τ : ℝ} {y₀ y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : IsLinearDelayedAlignmentSol w τ τ_d y₀ y) (hτ : 0 < τ)
    (hτ_mem : ∀ i j, ∀ t ≥ 0, τ_d i j t ∈ Set.Icc 0 τ)
    (hw_int : ∀ i j, ∀ T₁ ≥ 0, MeasureTheory.IntegrableOn (w i j) (Set.Icc 0 T₁))
    (hw_nn : ∀ i j, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi 0), 0 ≤ w i j t)
    (G : Digraph V) (r : V) {T : ℝ} (hT : 0 ≤ T) (n : ℕ)
    {t : ℝ} (ht : epochLeft G r T τ n ≤ t) (i : V) (v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (y i t) v ≤ epochScalarMax G r T τ n y v := by
  rw [epochLeft_def] at ht
  rw [epochScalarMax_def, epochLeft_def]
  exact inner_le_windowScalarMax_of_ge hy hτ hτ_mem hw_int hw_nn
    (epochRight_nonneg G r hT hτ n) ht i v

/-- For `s, t ≥ epochLeft G r T τ n` and any agents `i, j`, `‖y i s - y j t‖` is at most
`epochGenDiam G r T τ n y`. -/
theorem norm_sub_le_epochGenDiam_of_ge {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
    {w τ_d : V → V → ℝ → ℝ} {τ : ℝ} {y₀ y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : IsLinearDelayedAlignmentSol w τ τ_d y₀ y) (hτ : 0 < τ)
    (hτ_mem : ∀ i j, ∀ t ≥ 0, τ_d i j t ∈ Set.Icc 0 τ)
    (hw_int : ∀ i j, ∀ T₁ ≥ 0, MeasureTheory.IntegrableOn (w i j) (Set.Icc 0 T₁))
    (hw_nn : ∀ i j, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi 0), 0 ≤ w i j t)
    (G : Digraph V) (r : V) {T : ℝ} (hT : 0 ≤ T) (n : ℕ)
    {s t : ℝ} (hs : epochLeft G r T τ n ≤ s) (ht : epochLeft G r T τ n ≤ t) (i j : V) :
    ‖y i s - y j t‖ ≤ epochGenDiam G r T τ n y := by
  rw [epochLeft_def] at hs ht
  rw [epochGenDiam_def, epochLeft_def]
  exact norm_sub_le_windowGenDiam_of_ge hy hτ hτ_mem hw_int hw_nn
    (epochRight_nonneg G r hT hτ n) hs ht i j

/-- Generalized epoch diameters are nonincreasing: `epochGenDiam G r T τ (n + 1) y ≤
epochGenDiam G r T τ n y`. -/
theorem epochGenDiam_succ_le {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
    {w τ_d : V → V → ℝ → ℝ} {τ : ℝ} {y₀ y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : IsLinearDelayedAlignmentSol w τ τ_d y₀ y) (hτ : 0 < τ)
    (hτ_mem : ∀ i j, ∀ t ≥ 0, τ_d i j t ∈ Set.Icc 0 τ)
    (hw_int : ∀ i j, ∀ T₁ ≥ 0, MeasureTheory.IntegrableOn (w i j) (Set.Icc 0 T₁))
    (hw_nn : ∀ i j, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi 0), 0 ≤ w i j t)
    (G : Digraph V) (r : V) {T : ℝ} (hT : 0 ≤ T) (n : ℕ) :
    epochGenDiam G r T τ (n + 1) y ≤ epochGenDiam G r T τ n y := by
  rw [epochGenDiam_def, epochGenDiam_def, epochLeft_def, epochLeft_def]
  exact windowGenDiam_anti hy hτ hτ_mem hw_int hw_nn (epochRight_nonneg G r hT hτ n)
    (epochRight_mono G r hT hτ (Nat.le_succ n))

/-- For every `t ≥ epochLeft G r T τ n`, the instantaneous solution diameter `solDiam y t` is
bounded by `epochGenDiam G r T τ n y`. -/
theorem solDiam_le_epochGenDiam_of_ge {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
    {w τ_d : V → V → ℝ → ℝ} {τ : ℝ} {y₀ y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : IsLinearDelayedAlignmentSol w τ τ_d y₀ y) (hτ : 0 < τ)
    (hτ_mem : ∀ i j, ∀ t ≥ 0, τ_d i j t ∈ Set.Icc 0 τ)
    (hw_int : ∀ i j, ∀ T₁ ≥ 0, MeasureTheory.IntegrableOn (w i j) (Set.Icc 0 T₁))
    (hw_nn : ∀ i j, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi 0), 0 ≤ w i j t)
    (G : Digraph V) (r : V) {T : ℝ} (hT : 0 ≤ T) (n : ℕ)
    {t : ℝ} (ht : epochLeft G r T τ n ≤ t) :
    solDiam y t ≤ epochGenDiam G r T τ n y := by
  rw [epochLeft_def] at ht
  rw [epochGenDiam_def, epochLeft_def]
  exact solDiam_le_windowGenDiam_of_ge hy hτ hτ_mem hw_int hw_nn
    (epochRight_nonneg G r hT hτ n) ht
end EpochGeometry

/-! ### Contraction constants `C*` and `Γ_n(ψ_low)` -/
section ContractionConstants

/-- Base contraction constant
`C* = exp (-K * ((1/2) * (γ_r^2 + 3 * γ_r) * (T + τ) + τ)) * (α_tilde / (|V| - 1)) ^ γ_r`. -/
noncomputable def baseContractionConst {V : Type*} [Fintype V] (G : Digraph V) (r : V)
    (K T τ α_tilde : ℝ) : ℝ :=
  Real.exp (-K * ((1 / 2 : ℝ) * ((G.ecc r : ℝ) ^ 2 + 3 * (G.ecc r : ℝ)) * (T + τ) + τ)) *
    (α_tilde / ((Fintype.card V : ℝ) - 1)) ^ G.ecc r

lemma baseContractionConst_def {V : Type*} [Fintype V] (G : Digraph V) (r : V)
    (K T τ α_tilde : ℝ) :
    baseContractionConst G r K T τ α_tilde =
      Real.exp (-K * ((1 / 2 : ℝ) * ((G.ecc r : ℝ) ^ 2 + 3 * (G.ecc r : ℝ)) * (T + τ) + τ)) *
        (α_tilde / ((Fintype.card V : ℝ) - 1)) ^ G.ecc r := by rfl

/-- Epoch contraction factor `Γ_n(ψ_low)` at epoch `n` with lower interaction bound `ψ_low`. -/
noncomputable def epochContractionFactor {V : Type*} [Fintype V] (G : Digraph V) (r : V)
    (K T τ β α_tilde ψ_low : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-K * ((1 / 2 : ℝ) * ((G.ecc r : ℝ) ^ 2 + 3 * (G.ecc r : ℝ)) * (T + τ) + τ)) *
    (ψ_low * α_tilde /
      (((Fintype.card V : ℝ) - 1) *
        (1 + (n : ℝ) * epochStep G r T τ + ((G.ecc r : ℝ) - 1) * T + (G.ecc r : ℝ) * τ) ^ β)) ^
      G.ecc r

lemma epochContractionFactor_def {V : Type*} [Fintype V] (G : Digraph V) (r : V)
    (K T τ β α_tilde ψ_low : ℝ) (n : ℕ) :
    epochContractionFactor G r K T τ β α_tilde ψ_low n =
      Real.exp (-K * ((1 / 2 : ℝ) * ((G.ecc r : ℝ) ^ 2 + 3 * (G.ecc r : ℝ)) * (T + τ) + τ)) *
        (ψ_low * α_tilde /
          (((Fintype.card V : ℝ) - 1) *
            (1 + (n : ℝ) * epochStep G r T τ +
              ((G.ecc r : ℝ) - 1) * T + (G.ecc r : ℝ) * τ) ^ β)) ^ G.ecc r := by rfl

private lemma card_sub_one_pos {V : Type*} [Fintype V] [Nontrivial V] :
    (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hcard_r : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
  linarith

private lemma one_le_card_sub_one {V : Type*} [Fintype V] [Nontrivial V] :
    (1 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hcard_r : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
  linarith

/-- On a nontrivial finite vertex type with `0 < α_tilde`, `baseContractionConst` is strictly
positive. -/
theorem baseContractionConst_pos {V : Type*} [Fintype V] [Nontrivial V] (G : Digraph V) (r : V)
    (K T τ : ℝ) {α_tilde : ℝ} (hα : 0 < α_tilde) :
    0 < baseContractionConst G r K T τ α_tilde := by
  rw [baseContractionConst_def]
  exact mul_pos (Real.exp_pos _) (pow_pos (div_pos hα card_sub_one_pos) _)

/-- Factorization of `epochContractionFactor` in terms of `baseContractionConst` and the decaying
epoch scaling factor. -/
theorem epochContractionFactor_eq_baseContractionConst_mul {V : Type*} [Fintype V]
    (G : Digraph V) (r : V) (K T τ β α_tilde ψ_low : ℝ) (n : ℕ) :
    epochContractionFactor G r K T τ β α_tilde ψ_low n =
      baseContractionConst G r K T τ α_tilde *
        (ψ_low /
          (1 + (n : ℝ) * epochStep G r T τ + ((G.ecc r : ℝ) - 1) * T +
            (G.ecc r : ℝ) * τ) ^ β) ^ G.ecc r := by
  rw [epochContractionFactor_def, baseContractionConst_def]
  rw [mul_assoc (Real.exp _)]
  congr 1
  rw [← mul_pow]
  congr 1
  rw [div_mul_div_comm, mul_comm α_tilde ψ_low]

private lemma epoch_decay_base_ge_one {V : Type*} [Finite V] [Nontrivial V] {G : Digraph V} {r : V}
    (hroot : Digraph.IsRootedAt G r) {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 ≤ τ) (n : ℕ) :
    1 ≤ 1 + (n : ℝ) * epochStep G r T τ + ((G.ecc r : ℝ) - 1) * T + (G.ecc r : ℝ) * τ := by
  have hecc : (1 : ℝ) ≤ (G.ecc r : ℝ) := by exact_mod_cast (Digraph.IsRootedAt.one_le_ecc hroot)
  have hstep : 0 ≤ epochStep G r T τ := by
    rw [epochStep_def]
    positivity
  have h1 : 0 ≤ (n : ℝ) * epochStep G r T τ := mul_nonneg (Nat.cast_nonneg n) hstep
  have h2 : 0 ≤ ((G.ecc r : ℝ) - 1) * T := mul_nonneg (sub_nonneg.mpr hecc) hT
  have h3 : 0 ≤ (G.ecc r : ℝ) * τ := mul_nonneg (by linarith) hτ
  linarith

private lemma epochContractionFactor_pos {V : Type*} [Fintype V] [Nontrivial V] {G : Digraph V}
    {r : V} (hroot : Digraph.IsRootedAt G r) (K : ℝ) {T τ β α_tilde ψ_low : ℝ}
    (hT : 0 ≤ T) (hτ : 0 ≤ τ) (hα : 0 < α_tilde) (hψ : 0 < ψ_low) (n : ℕ) :
    0 < epochContractionFactor G r K T τ β α_tilde ψ_low n := by
  rw [epochContractionFactor_def]
  have hbase_ge :
      1 ≤ 1 + (n : ℝ) * epochStep G r T τ + ((G.ecc r : ℝ) - 1) * T + (G.ecc r : ℝ) * τ :=
    epoch_decay_base_ge_one hroot hT hτ n
  have hrpow :
      0 < (1 + (n : ℝ) * epochStep G r T τ + ((G.ecc r : ℝ) - 1) * T + (G.ecc r : ℝ) * τ) ^ β :=
    Real.rpow_pos_of_pos (by linarith) β
  exact mul_pos (Real.exp_pos _)
    (pow_pos (div_pos (mul_pos hψ hα) (mul_pos card_sub_one_pos hrpow)) _)

/-- When `α_tilde ≤ 1 / K` (with `0 < ψ_low ≤ K`), `epochContractionFactor` lies in `(0, 1)`. -/
theorem epochContractionFactor_mem_Ioo_of_alpha_tilde_le_inv {V : Type*} [Fintype V] [Nontrivial V]
    {G : Digraph V} {r : V} (hroot : Digraph.IsRootedAt G r) {K T τ β α_tilde ψ_low : ℝ}
    (hT : 0 < T) (hτ : 0 < τ) (hβ : 0 ≤ β) (hα : 0 < α_tilde)
    (hψ_pos : 0 < ψ_low) (hψ_le : ψ_low ≤ K) (hα_le : α_tilde ≤ 1 / K) (n : ℕ) :
    epochContractionFactor G r K T τ β α_tilde ψ_low n ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨epochContractionFactor_pos hroot K hT.le hτ.le hα hψ_pos n, ?_⟩
  rw [epochContractionFactor_def]
  have hK_pos : 0 < K := hψ_pos.trans_le hψ_le
  have hprod_le : ψ_low * α_tilde ≤ 1 := by
    calc
      ψ_low * α_tilde ≤ K * (1 / K) := mul_le_mul hψ_le hα_le hα.le hK_pos.le
      _ = 1 := mul_one_div_cancel hK_pos.ne'
  have hbase_ge :
      1 ≤ 1 + (n : ℝ) * epochStep G r T τ + ((G.ecc r : ℝ) - 1) * T + (G.ecc r : ℝ) * τ :=
    epoch_decay_base_ge_one hroot hT.le hτ.le n
  have hrpow_ge :
      1 ≤ (1 + (n : ℝ) * epochStep G r T τ + ((G.ecc r : ℝ) - 1) * T + (G.ecc r : ℝ) * τ) ^ β :=
    Real.one_le_rpow hbase_ge hβ
  have hden_ge :
      1 ≤ ((Fintype.card V : ℝ) - 1) *
        (1 + (n : ℝ) * epochStep G r T τ + ((G.ecc r : ℝ) - 1) * T + (G.ecc r : ℝ) * τ) ^ β := by
    simpa only [mul_one] using mul_le_mul one_le_card_sub_one hrpow_ge zero_le_one
      (by linarith [one_le_card_sub_one (V := V)])
  have hfrac_le :
      ψ_low * α_tilde /
        (((Fintype.card V : ℝ) - 1) *
          (1 + (n : ℝ) * epochStep G r T τ + ((G.ecc r : ℝ) - 1) * T + (G.ecc r : ℝ) * τ) ^ β) ≤
        1 :=
    (div_le_one (by linarith)).mpr (hprod_le.trans hden_ge)
  have hfrac_nn :
      0 ≤ ψ_low * α_tilde /
        (((Fintype.card V : ℝ) - 1) *
          (1 + (n : ℝ) * epochStep G r T τ + ((G.ecc r : ℝ) - 1) * T + (G.ecc r : ℝ) * τ) ^ β) :=
    div_nonneg (mul_nonneg hψ_pos.le hα.le) (by linarith)
  have hpow_le :
      (ψ_low * α_tilde /
        (((Fintype.card V : ℝ) - 1) *
          (1 + (n : ℝ) * epochStep G r T τ + ((G.ecc r : ℝ) - 1) * T +
            (G.ecc r : ℝ) * τ) ^ β)) ^ G.ecc r ≤ 1 :=
    pow_le_one₀ hfrac_nn hfrac_le
  have hecc_ge : (1 : ℝ) ≤ (G.ecc r : ℝ) := by exact_mod_cast (Digraph.IsRootedAt.one_le_ecc hroot)
  have hexp_arg_pos :
      0 < (1 / 2 : ℝ) * ((G.ecc r : ℝ) ^ 2 + 3 * (G.ecc r : ℝ)) * (T + τ) + τ := by
    positivity
  have hexp_lt :
      Real.exp (-K * ((1 / 2 : ℝ) * ((G.ecc r : ℝ) ^ 2 + 3 * (G.ecc r : ℝ)) * (T + τ) + τ)) <
        1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith
  calc
    Real.exp (-K * ((1 / 2 : ℝ) * ((G.ecc r : ℝ) ^ 2 + 3 * (G.ecc r : ℝ)) * (T + τ) + τ)) *
        (ψ_low * α_tilde /
          (((Fintype.card V : ℝ) - 1) *
            (1 + (n : ℝ) * epochStep G r T τ + ((G.ecc r : ℝ) - 1) * T +
              (G.ecc r : ℝ) * τ) ^ β)) ^ G.ecc r
      ≤ Real.exp (-K * ((1 / 2 : ℝ) * ((G.ecc r : ℝ) ^ 2 + 3 * (G.ecc r : ℝ)) * (T + τ) + τ)) *
          1 := mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le
    _ < 1 := by simpa only [mul_one] using hexp_lt

/-- Unconditionally under bounded weights and persistent excitation (`0 < τ`, `0 < ψ_low ≤ K`),
`epochContractionFactor` lies in `(0, 1)`. -/
theorem epochContractionFactor_mem_Ioo {V : Type*} [Fintype V] [Nontrivial V]
    {G : Digraph V} {r : V} (hroot : Digraph.IsRootedAt G r) {α : V → V → ℝ → ℝ}
    (hα_bdd : IsBoundedWeightFamily α) {β T α_tilde : ℝ}
    (hPE : IsPersistentlyExcited G α β T α_tilde) {K τ ψ_low : ℝ}
    (hτ : 0 < τ) (hψ_pos : 0 < ψ_low) (hψ_le : ψ_low ≤ K) (n : ℕ) :
    epochContractionFactor G r K T τ β α_tilde ψ_low n ∈ Set.Ioo (0 : ℝ) 1 := by
  have hT := hPE.horizon_pos
  have hα_pos := hPE.alpha_tilde_pos
  refine ⟨epochContractionFactor_pos hroot K hT.le hτ.le hα_pos hψ_pos n, ?_⟩
  rw [epochContractionFactor_def]
  have hα_le_T : α_tilde ≤ T := hPE.alpha_tilde_le_horizon hroot hα_bdd
  have hK_pos : 0 < K := hψ_pos.trans_le hψ_le
  have hprod_le : ψ_low * α_tilde ≤ K * T :=
    mul_le_mul hψ_le hα_le_T hα_pos.le hK_pos.le
  have hbase_ge :
      1 ≤ 1 + (n : ℝ) * epochStep G r T τ + ((G.ecc r : ℝ) - 1) * T + (G.ecc r : ℝ) * τ :=
    epoch_decay_base_ge_one hroot hT.le hτ.le n
  have hrpow_ge :
      1 ≤ (1 + (n : ℝ) * epochStep G r T τ + ((G.ecc r : ℝ) - 1) * T + (G.ecc r : ℝ) * τ) ^ β :=
    Real.one_le_rpow hbase_ge hPE.beta_nonneg
  have hden_ge :
      1 ≤ ((Fintype.card V : ℝ) - 1) *
        (1 + (n : ℝ) * epochStep G r T τ + ((G.ecc r : ℝ) - 1) * T + (G.ecc r : ℝ) * τ) ^ β := by
    simpa only [mul_one] using mul_le_mul one_le_card_sub_one hrpow_ge zero_le_one
      (by linarith [one_le_card_sub_one (V := V)])
  have hfrac_le :
      ψ_low * α_tilde /
        (((Fintype.card V : ℝ) - 1) *
          (1 + (n : ℝ) * epochStep G r T τ + ((G.ecc r : ℝ) - 1) * T +
            (G.ecc r : ℝ) * τ) ^ β) ≤ K * T :=
    (div_le_iff₀ (by linarith)).mpr
      (hprod_le.trans (le_mul_of_one_le_right (by positivity) hden_ge))
  have hfrac_nn :
      0 ≤ ψ_low * α_tilde /
        (((Fintype.card V : ℝ) - 1) *
          (1 + (n : ℝ) * epochStep G r T τ + ((G.ecc r : ℝ) - 1) * T +
            (G.ecc r : ℝ) * τ) ^ β) :=
    div_nonneg (mul_nonneg hψ_pos.le hα_pos.le) (by linarith)
  have hpow_le :
      (ψ_low * α_tilde /
        (((Fintype.card V : ℝ) - 1) *
          (1 + (n : ℝ) * epochStep G r T τ + ((G.ecc r : ℝ) - 1) * T +
            (G.ecc r : ℝ) * τ) ^ β)) ^ G.ecc r ≤ (K * T) ^ G.ecc r :=
    pow_le_pow_left₀ hfrac_nn hfrac_le _
  have hecc_ge1 : (1 : ℝ) ≤ (G.ecc r : ℝ) := by exact_mod_cast (Digraph.IsRootedAt.one_le_ecc hroot)
  have hcoeff_gt :
      (G.ecc r : ℝ) * T <
        (1 / 2 : ℝ) * ((G.ecc r : ℝ) ^ 2 + 3 * (G.ecc r : ℝ)) * (T + τ) + τ := by
    nlinarith [sq_nonneg ((G.ecc r : ℝ) - 1)]
  have hexp_lt :
      Real.exp (-K * ((1 / 2 : ℝ) * ((G.ecc r : ℝ) ^ 2 + 3 * (G.ecc r : ℝ)) * (T + τ) + τ)) <
        Real.exp (-K * ((G.ecc r : ℝ) * T)) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have hexp_pow :
      Real.exp (-K * ((G.ecc r : ℝ) * T)) = (Real.exp (-K * T)) ^ G.ecc r := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hKT_lt_exp : K * T * Real.exp (-K * T) < 1 := by
    have h1 : K * T < Real.exp (K * T) :=
      lt_of_lt_of_le (by linarith) (Real.add_one_le_exp (K * T))
    calc
      K * T * Real.exp (-K * T)
          = K * T * Real.exp (-(K * T)) := by rw [show -K * T = -(K * T) by ring]
      _ = K * T / Real.exp (K * T) := by rw [Real.exp_neg, div_eq_mul_inv]
      _ < 1 := (div_lt_one (Real.exp_pos _)).mpr h1
  have hpow_lt_one : (K * T * Real.exp (-K * T)) ^ G.ecc r < 1 :=
    pow_lt_one₀ (by positivity) hKT_lt_exp (Nat.one_le_iff_ne_zero.mp
      (Digraph.IsRootedAt.one_le_ecc hroot))
  calc
    Real.exp (-K * ((1 / 2 : ℝ) * ((G.ecc r : ℝ) ^ 2 + 3 * (G.ecc r : ℝ)) * (T + τ) + τ)) *
        (ψ_low * α_tilde /
          (((Fintype.card V : ℝ) - 1) *
            (1 + (n : ℝ) * epochStep G r T τ + ((G.ecc r : ℝ) - 1) * T +
              (G.ecc r : ℝ) * τ) ^ β)) ^ G.ecc r
      ≤ Real.exp (-K * ((1 / 2 : ℝ) * ((G.ecc r : ℝ) ^ 2 + 3 * (G.ecc r : ℝ)) * (T + τ) + τ)) *
          (K * T) ^ G.ecc r := mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le
    _ < Real.exp (-K * ((G.ecc r : ℝ) * T)) * (K * T) ^ G.ecc r :=
        mul_lt_mul_of_pos_right hexp_lt (pow_pos (mul_pos hK_pos hT) _)
    _ = (K * T * Real.exp (-K * T)) ^ G.ecc r := by rw [hexp_pow, mul_comm, ← mul_pow]
    _ < 1 := hpow_lt_one
end ContractionConstants

/-! ### Unified rooted-path contraction theorem -/
section PathContraction

private noncomputable def stepCoeff {V : Type*} [Fintype V] (G : Digraph V) (r : V)
    (K T τ β α_tilde ψ_low : ℝ) (n k : ℕ) : ℝ :=
  Real.exp
      (-K *
        (((k : ℝ) + 1) * (G.ecc r : ℝ) * (T + τ) -
          ((∑ l ∈ Finset.range k, (l : ℝ)) * (T + τ)) + τ)) *
    (ψ_low * α_tilde /
      (((Fintype.card V : ℝ) - 1) *
        (1 + epochRight G r T τ n + ((k : ℝ) - 1) * T + (k : ℝ) * τ) ^ β)) ^ k

private lemma sum_range_nat_cast_eq (m : ℕ) :
    ∑ l ∈ Finset.range m, (l : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma stepCoeff_zero {V : Type*} [Fintype V] (G : Digraph V) (r : V)
    (K T τ β α_tilde ψ_low : ℝ) (n : ℕ) :
    stepCoeff G r K T τ β α_tilde ψ_low n 0 =
      Real.exp (-K * ((G.ecc r : ℝ) * (T + τ) + τ)) := by
  simp [stepCoeff]

private lemma stepCoeff_ecc {V : Type*} [Fintype V] (G : Digraph V) (r : V)
    (K T τ β α_tilde ψ_low : ℝ) (n : ℕ) :
    stepCoeff G r K T τ β α_tilde ψ_low n (G.ecc r) =
      epochContractionFactor G r K T τ β α_tilde ψ_low n := by
  rw [stepCoeff, epochContractionFactor_def, epochRight_def, sum_range_nat_cast_eq]
  congr 2
  congr 1
  ring

private lemma stepCoeff_base_ge_one {V : Type*} (G : Digraph V) (r : V)
    {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 ≤ τ) (n k : ℕ) (hk : 1 ≤ k) :
    1 ≤ 1 + epochRight G r T τ n + ((k : ℝ) - 1) * T + (k : ℝ) * τ := by
  have htn : 0 ≤ epochRight G r T τ n := by
    rw [epochRight_def, epochStep_def]
    have hecc : (0 : ℝ) ≤ (G.ecc r : ℝ) := Nat.cast_nonneg _
    positivity
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 0 ≤ ((k : ℝ) - 1) * T := mul_nonneg (sub_nonneg.mpr hk1) hT
  have h2 : 0 ≤ (k : ℝ) * τ := mul_nonneg (Nat.cast_nonneg k) hτ
  linarith

private lemma stepCoeff_nonneg {V : Type*} [Fintype V] [Nontrivial V] (G : Digraph V) (r : V)
    (K : ℝ) {T τ β α_tilde ψ_low : ℝ} (hT : 0 ≤ T) (hτ : 0 ≤ τ) (hα : 0 ≤ α_tilde)
    (hψ : 0 ≤ ψ_low) (n k : ℕ) :
    0 ≤ stepCoeff G r K T τ β α_tilde ψ_low n k := by
  rcases k with _ | k
  · rw [stepCoeff_zero]
    exact (Real.exp_pos _).le
  · rw [stepCoeff]
    refine mul_nonneg (Real.exp_pos _).le (pow_nonneg (div_nonneg (mul_nonneg hψ hα) ?_) _)
    have hbase := stepCoeff_base_ge_one G r hT hτ n (k + 1) (Nat.succ_pos k)
    exact mul_nonneg card_sub_one_pos.le (Real.rpow_nonneg (by linarith) β)

private lemma stepCoeff_succ_le {V : Type*} [Fintype V] [Nontrivial V] {G : Digraph V} {r : V}
    (hroot : Digraph.IsRootedAt G r) {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {β T α_tilde K τ ψ_low : ℝ} (hPE : IsPersistentlyExcited G α β T α_tilde)
    (hτ : 0 < τ) (hψ_pos : 0 < ψ_low) (hψ_le : ψ_low ≤ K) (n k : ℕ) (hk : k < G.ecc r) :
    stepCoeff G r K T τ β α_tilde ψ_low n (k + 1) ≤
      stepCoeff G r K T τ β α_tilde ψ_low n k := by
  have hT := hPE.horizon_pos
  have hα_pos := hPE.alpha_tilde_pos
  have hβ := hPE.beta_nonneg
  have hK_pos : 0 < K := hψ_pos.trans_le hψ_le
  have hbase_succ :
      1 ≤ 1 + epochRight G r T τ n + (((k + 1 : ℕ) : ℝ) - 1) * T + ((k + 1 : ℕ) : ℝ) * τ :=
    stepCoeff_base_ge_one G r hT.le hτ.le n (k + 1) (Nat.succ_pos k)
  have hrpow_succ_ge :
      1 ≤ (1 + epochRight G r T τ n + (((k + 1 : ℕ) : ℝ) - 1) * T +
        ((k + 1 : ℕ) : ℝ) * τ) ^ β :=
    Real.one_le_rpow hbase_succ hβ
  have hden_succ_ge :
      1 ≤ ((Fintype.card V : ℝ) - 1) *
        (1 + epochRight G r T τ n + (((k + 1 : ℕ) : ℝ) - 1) * T +
          ((k + 1 : ℕ) : ℝ) * τ) ^ β := by
    simpa only [mul_one] using mul_le_mul one_le_card_sub_one hrpow_succ_ge zero_le_one
      (by linarith [one_le_card_sub_one (V := V)])
  have hfac_succ_le :
      ψ_low * α_tilde /
        (((Fintype.card V : ℝ) - 1) *
          (1 + epochRight G r T τ n + (((k + 1 : ℕ) : ℝ) - 1) * T +
            ((k + 1 : ℕ) : ℝ) * τ) ^ β) ≤ K * T := by
    have hα_le_T : α_tilde ≤ T := hPE.alpha_tilde_le_horizon hroot hα_bdd
    have hprod : ψ_low * α_tilde ≤ K * T := mul_le_mul hψ_le hα_le_T hα_pos.le hK_pos.le
    exact (div_le_iff₀ (by linarith)).mpr
      (hprod.trans (le_mul_of_one_le_right (by positivity) hden_succ_ge))
  have hpow_le :
      (ψ_low * α_tilde /
        (((Fintype.card V : ℝ) - 1) *
          (1 + epochRight G r T τ n + (((k + 1 : ℕ) : ℝ) - 1) * T +
            ((k + 1 : ℕ) : ℝ) * τ) ^ β)) ^ k ≤
      (ψ_low * α_tilde /
        (((Fintype.card V : ℝ) - 1) *
          (1 + epochRight G r T τ n + ((k : ℝ) - 1) * T + (k : ℝ) * τ) ^ β)) ^ k := by
    rcases k with _ | k
    · simp
    · have hbase_k := stepCoeff_base_ge_one G r hT.le hτ.le n (k + 1) (Nat.succ_pos k)
      have hbase_cmp :
          1 + epochRight G r T τ n + (((k + 1 : ℕ) : ℝ) - 1) * T + ((k + 1 : ℕ) : ℝ) * τ ≤
            1 + epochRight G r T τ n + ((((k + 1) + 1 : ℕ) : ℝ) - 1) * T +
              (((k + 1) + 1 : ℕ) : ℝ) * τ := by push_cast; nlinarith [hT.le, hτ.le]
      have hrpow_cmp := Real.rpow_le_rpow (by linarith) hbase_cmp hβ
      have hden_k_pos :
          0 < ((Fintype.card V : ℝ) - 1) *
            (1 + epochRight G r T τ n + (((k + 1 : ℕ) : ℝ) - 1) * T +
              ((k + 1 : ℕ) : ℝ) * τ) ^ β :=
        mul_pos card_sub_one_pos (Real.rpow_pos_of_pos (by linarith) β)
      have hdiv_le := div_le_div_of_nonneg_left (mul_pos hψ_pos hα_pos).le hden_k_pos
        (mul_le_mul_of_nonneg_left hrpow_cmp card_sub_one_pos.le)
      exact pow_le_pow_left₀ (div_nonneg (mul_pos hψ_pos hα_pos).le (by positivity)) hdiv_le _
  have hEdiff :
      (((k + 1 : ℕ) : ℝ) + 1) * (G.ecc r : ℝ) * (T + τ) -
          ((∑ l ∈ Finset.range (k + 1), (l : ℝ)) * (T + τ)) + τ =
        (((k : ℝ) + 1) * (G.ecc r : ℝ) * (T + τ) -
          ((∑ l ∈ Finset.range k, (l : ℝ)) * (T + τ)) + τ) +
          ((G.ecc r : ℝ) - (k : ℝ)) * (T + τ) := by
    rw [Finset.sum_range_succ]; push_cast; ring
  have hT_le_Ediff : T ≤ ((G.ecc r : ℝ) - (k : ℝ)) * (T + τ) := by
    have hk1 : (k : ℝ) + 1 ≤ (G.ecc r : ℝ) := by exact_mod_cast (hk : k + 1 ≤ G.ecc r)
    nlinarith [hT.le, hτ.le]
  have hexp_split :
      Real.exp (-K * ((((k + 1 : ℕ) : ℝ) + 1) * (G.ecc r : ℝ) * (T + τ) -
            ((∑ l ∈ Finset.range (k + 1), (l : ℝ)) * (T + τ)) + τ)) =
        Real.exp (-K * (((k : ℝ) + 1) * (G.ecc r : ℝ) * (T + τ) -
              ((∑ l ∈ Finset.range k, (l : ℝ)) * (T + τ)) + τ)) *
          Real.exp (-K * (((G.ecc r : ℝ) - (k : ℝ)) * (T + τ))) := by
    rw [hEdiff, mul_add, Real.exp_add]
  have hexp_diff_le :
      Real.exp (-K * (((G.ecc r : ℝ) - (k : ℝ)) * (T + τ))) ≤ Real.exp (-K * T) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hKT_le_one : K * T * Real.exp (-K * T) ≤ 1 := by
    have h1 : K * T ≤ Real.exp (K * T) := by linarith [Real.add_one_le_exp (K * T)]
    calc K * T * Real.exp (-K * T)
        = K * T * Real.exp (-(K * T)) := by rw [show -K * T = -(K * T) by ring]
      _ = K * T / Real.exp (K * T) := by rw [Real.exp_neg, div_eq_mul_inv]
      _ ≤ 1 := (div_le_one (Real.exp_pos _)).mpr h1
  have hden_succ_pos :
      0 < ((Fintype.card V : ℝ) - 1) * (1 + epochRight G r T τ n +
        (((k + 1 : ℕ) : ℝ) - 1) * T + ((k + 1 : ℕ) : ℝ) * τ) ^ β := by linarith
  have hpow_k_nn :
      0 ≤ (ψ_low * α_tilde / (((Fintype.card V : ℝ) - 1) *
        (1 + epochRight G r T τ n + ((k : ℝ) - 1) * T + (k : ℝ) * τ) ^ β)) ^ k := by
    rcases k with _ | k
    · simp
    · have hk1 := stepCoeff_base_ge_one G r hT.le hτ.le n (k + 1) (Nat.succ_pos k)
      exact pow_nonneg (div_nonneg (mul_pos hψ_pos hα_pos).le
        (mul_nonneg card_sub_one_pos.le (Real.rpow_nonneg (by linarith) β))) _
  let E := Real.exp (-K * (((k : ℝ) + 1) * (G.ecc r : ℝ) * (T + τ) -
    ((∑ l ∈ Finset.range k, (l : ℝ)) * (T + τ)) + τ))
  let Ed := Real.exp (-K * (((G.ecc r : ℝ) - (k : ℝ)) * (T + τ)))
  let fk := ψ_low * α_tilde / (((Fintype.card V : ℝ) - 1) *
    (1 + epochRight G r T τ n + ((k : ℝ) - 1) * T + (k : ℝ) * τ) ^ β)
  let fk1 := ψ_low * α_tilde / (((Fintype.card V : ℝ) - 1) *
    (1 + epochRight G r T τ n + (((k + 1 : ℕ) : ℝ) - 1) * T + ((k + 1 : ℕ) : ℝ) * τ) ^ β)
  rw [stepCoeff, stepCoeff, hexp_split, pow_succ]
  change (E * Ed) * (fk1 ^ k * fk1) ≤ E * fk ^ k
  calc (E * Ed) * (fk1 ^ k * fk1) = (E * fk1 ^ k) * (fk1 * Ed) := by ring
    _ ≤ (E * fk ^ k) * (K * T * Real.exp (-K * T)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le)
          (mul_le_mul hfac_succ_le hexp_diff_le (Real.exp_pos _).le (by positivity))
          (mul_nonneg (div_nonneg (mul_pos hψ_pos hα_pos).le hden_succ_pos.le) (Real.exp_pos _).le)
          (mul_nonneg (Real.exp_pos _).le hpow_k_nn)
    _ ≤ (E * fk ^ k) * 1 := mul_le_mul_of_nonneg_left hKT_le_one
        (stepCoeff_nonneg G r K hT.le hτ.le hα_pos.le hψ_pos.le n k)
    _ = E * fk ^ k := mul_one _

private lemma stepCoeff_anti {V : Type*} [Fintype V] [Nontrivial V] {G : Digraph V} {r : V}
    (hroot : Digraph.IsRootedAt G r) {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {β T α_tilde K τ ψ_low : ℝ} (hPE : IsPersistentlyExcited G α β T α_tilde)
    (hτ : 0 < τ) (hψ_pos : 0 < ψ_low) (hψ_le : ψ_low ≤ K) (n : ℕ)
    {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ G.ecc r) :
    stepCoeff G r K T τ β α_tilde ψ_low n q ≤
      stepCoeff G r K T τ β α_tilde ψ_low n p := by
  induction q with
  | zero =>
    obtain rfl : p = 0 := Nat.le_zero.mp hpq
    exact le_rfl
  | succ q ih =>
    rcases Nat.lt_or_eq_of_le hpq with hlt | rfl
    · exact (stepCoeff_succ_le hroot hα_bdd hPE hτ hψ_pos hψ_le n q hq).trans
        (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hq))
    · exact le_rfl

private lemma inDegree_loopless_mul_div_le {V : Type*} [Fintype V] [Nontrivial V] (G : Digraph V)
    (w : V) {K : ℝ} (hK : 0 ≤ K) :
    (G.loopless.inDegree w : ℝ) * (K / ((Fintype.card V : ℝ) - 1)) ≤ K := by
  have hdeg_le : (G.loopless.inDegree w : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    have h1 : G.loopless.inDegree w ≤ Fintype.card V - 1 :=
      Digraph.inDegree_loopless_le_card_sub_one G w
    have h1_r : (G.loopless.inDegree w : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    rwa [Nat.cast_sub Fintype.card_pos, Nat.cast_one] at h1_r
  have hratio : (G.loopless.inDegree w : ℝ) / ((Fintype.card V : ℝ) - 1) ≤ 1 :=
    (div_le_one card_sub_one_pos).mpr hdeg_le
  calc
    (G.loopless.inDegree w : ℝ) * (K / ((Fintype.card V : ℝ) - 1))
      = ((G.loopless.inDegree w : ℝ) / ((Fintype.card V : ℝ) - 1)) * K := by ring
    _ ≤ 1 * K := mul_le_mul_of_nonneg_right hratio hK
    _ = K := one_mul K

private lemma inner_le_stepCoeff_zero {V : Type*} [Fintype V] [Nontrivial V] {d : ℕ}
    {G : Digraph V} {r : V}
    {α : V → V → ℝ → ℝ} {β T α_tilde : ℝ} (hPE : IsPersistentlyExcited G α β T α_tilde)
    {τ : ℝ} {τ_d : V → V → ℝ → ℝ} (hτ : IsBoundedDelayFamily τ τ_d)
    {K ψ_low : ℝ} (hψ_pos : 0 < ψ_low) (hψ_le : ψ_low ≤ K) (n : ℕ)
    {b : V → V → ℝ → ℝ} {y₀ y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : IsLinearDelayedAlignmentSol (fun i j t ↦ Digraph.adjIndicator G i j * b i j t) τ τ_d y₀ y)
    (hb_int : ∀ i j, ∀ T₁ ≥ 0, MeasureTheory.IntegrableOn (b i j) (Set.Icc 0 T₁))
    (hb_bounds : ∀ i j, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi 0),
      0 ≤ b i j t ∧ b i j t ≤ K / ((Fintype.card V : ℝ) - 1))
    (v : EuclideanSpace ℝ (Fin d)) {t : ℝ}
    (ht : t ∈ Set.Icc (epochRight G r T τ n) (epochRight G r T τ (n + 1))) :
    inner ℝ (y r t) v ≤
      epochScalarMax G r T τ n y v -
        stepCoeff G r K T τ β α_tilde ψ_low n 0 *
          (epochScalarMax G r T τ n y v - inner ℝ (y r (epochRight G r T τ n)) v) := by
  classical
  have hT := hPE.horizon_pos
  have hτ_pos := hτ.delay_pos
  have hK_nn : 0 ≤ K := (hψ_pos.trans_le hψ_le).le
  set t_n := epochRight G r T τ n
  set t_n1 := epochRight G r T τ (n + 1)
  have ht_n_nn : 0 ≤ t_n := epochRight_nonneg G r hT.le hτ_pos n
  have htn_le : t_n ≤ t_n1 := epochRight_mono G r hT.le hτ_pos (Nat.le_succ n)
  have hw_int : ∀ i j, ∀ T₁ ≥ 0,
      MeasureTheory.IntegrableOn (fun s ↦ Digraph.adjIndicator G i j * b i j s) (Set.Icc 0 T₁) :=
    fun i j T₁ hT₁ ↦ (hb_int i j T₁ hT₁).const_mul _
  have hw_nn : ∀ i j, ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ioi 0),
      0 ≤ Digraph.adjIndicator G i j * b i j s := fun i j ↦
    (hb_bounds i j).mono fun s hs ↦ mul_nonneg (Digraph.adjIndicator_nonneg G i j) hs.1
  have hua : inner ℝ (y r t_n) v ≤ epochScalarMax G r T τ n y v :=
    inner_le_epochScalarMax_of_ge hy hτ_pos (fun i j s hs ↦ hτ.mem_Icc i j hs) hw_int hw_nn
      G r hT.le n (epochLeft_le_epochRight G r T hτ_pos.le n) r v
  have hderiv_ae :
      ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc t_n t_n1),
        ∃ u', HasDerivAt (fun ξ ↦ inner ℝ (y r ξ) v) u' s ∧
          u' ≤ K * (epochScalarMax G r T τ n y v - inner ℝ (y r s) v) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hne0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff, measure_singleton]
    have hb_ae : ∀ᵐ s : ℝ, ∀ j : V, s ∈ Set.Ioi 0 →
        0 ≤ b r j s ∧ b r j s ≤ K / ((Fintype.card V : ℝ) - 1) :=
      ae_all_iff.mpr fun j ↦ (ae_restrict_iff' measurableSet_Ioi).mp (hb_bounds r j)
    filter_upwards
      [(ae_restrict_iff' measurableSet_Icc).mp (hy.ae_hasDerivAt_inner_Icc r v ht_n_nn),
      hb_ae, hne0] with s hds hbs hs0 hs_mem
    refine ⟨inner ℝ (linearDelayedRHS (fun i j ξ ↦
      Digraph.adjIndicator G i j * b i j ξ) τ_d y r s) v,
      hds hs_mem, ?_⟩
    rw [inner_linearDelayedRHS]
    have hs_nn : 0 ≤ s := ht_n_nn.trans hs_mem.1
    have hs_pos : s ∈ Set.Ioi (0 : ℝ) := lt_of_le_of_ne hs_nn hs0.symm
    have hs_ge : epochLeft G r T τ n ≤ s := by rw [epochLeft_def]; linarith [hs_mem.1, hτ_pos]
    have hM_nn : 0 ≤ epochScalarMax G r T τ n y v - inner ℝ (y r s) v :=
      sub_nonneg.mpr (inner_le_epochScalarMax_of_ge hy hτ_pos (fun i j ξ hξ ↦ hτ.mem_Icc i j hξ)
        hw_int hw_nn G r hT.le n hs_ge r v)
    have hsum_le :
        (∑ j ∈ Finset.univ.filter (· ≠ r), Digraph.adjIndicator G r j * b r j s *
            (inner ℝ (y j (s - τ_d r j s)) v - inner ℝ (y r s) v)) ≤
          (∑ j ∈ Finset.univ.filter (· ≠ r), Digraph.adjIndicator G r j) *
            ((K / ((Fintype.card V : ℝ) - 1)) *
              (epochScalarMax G r T τ n y v - inner ℝ (y r s) v)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hτs := hτ.mem_Icc r j hs_nn
      have hdel_ge : epochLeft G r T τ n ≤ s - τ_d r j s := by
        rw [epochLeft_def]; linarith [hs_mem.1, hτs.2]
      have hdel_le := inner_le_epochScalarMax_of_ge hy hτ_pos (fun i' j' ξ hξ ↦ hτ.mem_Icc i' j' hξ)
        hw_int hw_nn G r hT.le n hdel_ge j v
      have hcoeff_nn : 0 ≤ Digraph.adjIndicator G r j * b r j s :=
        mul_nonneg (Digraph.adjIndicator_nonneg G r j) (hbs j hs_pos).1
      have hcoeff_le :
          Digraph.adjIndicator G r j * b r j s ≤ Digraph.adjIndicator G r j * (K / ((Fintype.card
            V : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left (hbs j hs_pos).2 (Digraph.adjIndicator_nonneg G r j)
      calc
        Digraph.adjIndicator G r j * b r j s * (inner ℝ (y j (s - τ_d r j s)) v - inner ℝ (y r s) v)
          ≤ Digraph.adjIndicator G r j * b r j s * (epochScalarMax G r T τ n y v - inner ℝ (y r s)
            v) :=
            mul_le_mul_of_nonneg_left (by linarith) hcoeff_nn
        _ ≤ Digraph.adjIndicator G r j * (K / ((Fintype.card V : ℝ) - 1)) *
              (epochScalarMax G r T τ n y v - inner ℝ (y r s) v) :=
            mul_le_mul_of_nonneg_right hcoeff_le hM_nn
        _ = Digraph.adjIndicator G r j *
              ((K / ((Fintype.card V : ℝ) - 1)) *
                (epochScalarMax G r T τ n y v - inner ℝ (y r s) v)) := by ring
    refine hsum_le.trans ?_
    rw [Digraph.sum_adjIndicator_ne_eq_inDegree_loopless G r, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (inDegree_loopless_mul_div_le G r hK_nn) hM_nn
  have hgron := le_sub_exp_mul_of_ae_hasDerivAt_le htn_le hK_nn hua
    (hy.acOn_inner r v ht_n_nn htn_le) hderiv_ae ht
  have hdiff : t_n1 - t_n = (G.ecc r : ℝ) * (T + τ) + τ := by
    simp only [t_n, t_n1, epochRight_succ, add_sub_cancel_left, epochStep_def]
  rw [hdiff, ← stepCoeff_zero G r K T τ β α_tilde ψ_low n] at hgron
  exact hgron

private lemma inner_le_stepCoeff_step {V : Type*} [Fintype V] [Nontrivial V] {d : ℕ}
    {G : Digraph V} {r : V}
    {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {β T α_tilde : ℝ} (hPE : IsPersistentlyExcited G α β T α_tilde)
    {τ : ℝ} {τ_d : V → V → ℝ → ℝ} (hτ : IsBoundedDelayFamily τ τ_d)
    {K ψ_low : ℝ} (hψ_pos : 0 < ψ_low) (hψ_le : ψ_low ≤ K) (n k : ℕ)
    {b : V → V → ℝ → ℝ} {y₀ y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : IsLinearDelayedAlignmentSol (fun i j t ↦ Digraph.adjIndicator G i j * b i j t) τ τ_d y₀ y)
    (hb_int : ∀ i j, ∀ T₁ ≥ 0, MeasureTheory.IntegrableOn (b i j) (Set.Icc 0 T₁))
    (hb_bounds : ∀ i j, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi 0),
      0 ≤ b i j t ∧ b i j t ≤ K / ((Fintype.card V : ℝ) - 1))
    (hb_low : ∀ i j, G.Adj j i →
      ∀ᵐ t ∂MeasureTheory.volume.restrict
        (Set.Icc (epochRight G r T τ n) (epochRight G r T τ (n + 1))),
        ψ_low / ((Fintype.card V : ℝ) - 1) * α i j t ≤ b i j t)
    {u w : V} (hadj : G.Adj u w) (hne : u ≠ w) (v : EuclideanSpace ℝ (Fin d))
    (hih : ∀ s ∈ Set.Icc (epochRight G r T τ n + (k : ℝ) * (T + τ)) (epochRight G r T τ (n + 1)),
      inner ℝ (y u s) v ≤
        epochScalarMax G r T τ n y v -
          stepCoeff G r K T τ β α_tilde ψ_low n k *
            (epochScalarMax G r T τ n y v - inner ℝ (y r (epochRight G r T τ n)) v))
    {t : ℝ}
    (ht : t ∈ Set.Icc (epochRight G r T τ n + ((k + 1 : ℕ) : ℝ) * (T + τ))
      (epochRight G r T τ (n + 1))) :
    inner ℝ (y w t) v ≤
      epochScalarMax G r T τ n y v -
        stepCoeff G r K T τ β α_tilde ψ_low n (k + 1) *
          (epochScalarMax G r T τ n y v - inner ℝ (y r (epochRight G r T τ n)) v) := by
  classical
  have hT := hPE.horizon_pos
  have hτ_pos := hτ.delay_pos
  have hα_pos := hPE.alpha_tilde_pos
  have hK_nn : 0 ≤ K := (hψ_pos.trans_le hψ_le).le
  set t_n := epochRight G r T τ n
  set t_n1 := epochRight G r T τ (n + 1)
  set a := t_n + (k : ℝ) * (T + τ) + τ
  have ht_n_nn : 0 ≤ t_n := epochRight_nonneg G r hT.le hτ_pos n
  have ha_ge_tn : t_n ≤ a := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [hT.le, hτ_pos.le]
  have ha_nn : 0 ≤ a := ht_n_nn.trans ha_ge_tn
  have ha_add_T : a + T = t_n + ((k + 1 : ℕ) : ℝ) * (T + τ) := by push_cast; ring
  have ha_le_tn1 : a ≤ t_n1 := by linarith [ht.1, ht.2, ha_add_T, hT.le]
  have ht_mem_ab : t ∈ Set.Icc a t_n1 := ⟨by linarith [ht.1, ha_add_T, hT.le], ht.2⟩
  have hw_int : ∀ i j, ∀ T₁ ≥ 0,
      MeasureTheory.IntegrableOn (fun s ↦ Digraph.adjIndicator G i j * b i j s) (Set.Icc 0 T₁) :=
    fun i j T₁ hT₁ ↦ (hb_int i j T₁ hT₁).const_mul _
  have hw_nn : ∀ i j, ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ioi 0),
      0 ≤ Digraph.adjIndicator G i j * b i j s := fun i j ↦
    (hb_bounds i j).mono fun s hs ↦ mul_nonneg (Digraph.adjIndicator_nonneg G i j) hs.1
  set M := epochScalarMax G r T τ n y v
  set Δ := M - inner ℝ (y r t_n) v
  have hΔ_nn : 0 ≤ Δ := by
    have hle := inner_le_epochScalarMax_of_ge hy hτ_pos (fun i j ξ hξ ↦ hτ.mem_Icc i j hξ)
      hw_int hw_nn G r hT.le n (epochLeft_le_epochRight G r T hτ_pos.le n) r v
    linarith
  have hua : inner ℝ (y w a) v ≤ M := by
    have ha_left : epochLeft G r T τ n ≤ a := by rw [epochLeft_def]; linarith [ha_ge_tn, hτ_pos]
    exact inner_le_epochScalarMax_of_ge hy hτ_pos (fun i j ξ hξ ↦ hτ.mem_Icc i j hξ)
      hw_int hw_nn G r hT.le n ha_left w v
  let lam : ℝ := (G.loopless.inDegree w : ℝ) * (K / ((Fintype.card V : ℝ) - 1))
  have hlam0 : 0 ≤ lam :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg hK_nn card_sub_one_pos.le)
  have hlamK : lam ≤ K := inDegree_loopless_mul_div_le G w hK_nn
  let Ak := stepCoeff G r K T τ β α_tilde ψ_low n k
  let c : ℝ := Ak * Δ * (ψ_low / ((Fintype.card V : ℝ) - 1))
  have hc_nn : 0 ≤ c := mul_nonneg (mul_nonneg
    (stepCoeff_nonneg G r K hT.le hτ_pos.le hα_pos.le hψ_pos.le n k) hΔ_nn)
    (div_nonneg hψ_pos.le card_sub_one_pos.le)
  have hα_int_ab : MeasureTheory.IntegrableOn (α w u) (Set.Icc a t_n1) :=
    hα_bdd.integrableOn_Icc w u ha_nn
  have hα_nn_ab : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc a t_n1), 0 ≤ α w u s :=
    hα_bdd.ae_nonneg_on_Icc w u ha_nn
  have hderiv_ae :
      ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc a t_n1),
        ∃ u', HasDerivAt (fun ξ ↦ inner ℝ (y w ξ) v) u' s ∧
          u' ≤ lam * (M - inner ℝ (y w s) v) - c * α w u s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hne0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff, measure_singleton]
    have hb_ae : ∀ᵐ s : ℝ, ∀ j : V, s ∈ Set.Ioi 0 →
        0 ≤ b w j s ∧ b w j s ≤ K / ((Fintype.card V : ℝ) - 1) :=
      ae_all_iff.mpr fun j ↦ (ae_restrict_iff' measurableSet_Ioi).mp (hb_bounds w j)
    have hlow_ae := (ae_restrict_iff' measurableSet_Icc).mp (hb_low w u hadj)
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hy.ae_hasDerivAt_inner_Icc w v ha_nn),
      hb_ae, hlow_ae, hne0] with s hds hbs hlow hs0 hs_mem
    refine ⟨inner ℝ (linearDelayedRHS (fun i j ξ ↦
      Digraph.adjIndicator G i j * b i j ξ) τ_d y w s) v,
      hds hs_mem, ?_⟩
    rw [inner_linearDelayedRHS]
    have hs_nn : 0 ≤ s := ha_nn.trans hs_mem.1
    have hs_pos : s ∈ Set.Ioi (0 : ℝ) := lt_of_le_of_ne hs_nn hs0.symm
    have hM_nn : 0 ≤ M - inner ℝ (y w s) v := by
      have hs_ge : epochLeft G r T τ n ≤ s := by
        rw [epochLeft_def]
        linarith [hs_mem.1, ha_ge_tn, hτ_pos]
      have hle := inner_le_epochScalarMax_of_ge hy hτ_pos (fun i' j' ξ hξ ↦ hτ.mem_Icc i' j' hξ)
        hw_int hw_nn G r hT.le n hs_ge w v
      linarith
    have hsplit :
        (∑ j ∈ Finset.univ.filter (· ≠ w),
          Digraph.adjIndicator G w j * b w j s *
            (inner ℝ (y j (s - τ_d w j s)) v - inner ℝ (y w s) v)) =
          (∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ w ∧ j ≠ u),
            Digraph.adjIndicator G w j * b w j s *
              (inner ℝ (y j (s - τ_d w j s)) v - inner ℝ (y w s) v)) +
            b w u s * (inner ℝ (y u (s - τ_d w u s)) v - inner ℝ (y w s) v) := by
      have hmem : u ∈ Finset.univ.filter (· ≠ w) := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩
      have herase :
          (Finset.univ.filter (· ≠ w)).erase u =
            Finset.univ.filter (fun j ↦ j ≠ w ∧ j ≠ u) := by
        ext j
        simp [and_comm]
      rw [← Finset.sum_erase_add _ _ hmem, herase, Digraph.adjIndicator_of_adj hadj, one_mul]
    rw [hsplit]
    have hrest_le :
        (∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ w ∧ j ≠ u),
          Digraph.adjIndicator G w j * b w j s *
            (inner ℝ (y j (s - τ_d w j s)) v - inner ℝ (y w s) v)) ≤
          (∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ w ∧ j ≠ u),
            Digraph.adjIndicator G w j * b w j s) * (M - inner ℝ (y w s) v) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hτs := hτ.mem_Icc w j hs_nn
      have hdel_ge : epochLeft G r T τ n ≤ s - τ_d w j s := by
        rw [epochLeft_def]
        linarith [hs_mem.1, ha_ge_tn, hτs.2]
      have hdel_le := inner_le_epochScalarMax_of_ge hy hτ_pos
        (fun i' j' ξ hξ ↦ hτ.mem_Icc i' j' hξ) hw_int hw_nn G r hT.le n hdel_ge j v
      have hcoeff_nn : 0 ≤ Digraph.adjIndicator G w j * b w j s :=
        mul_nonneg (Digraph.adjIndicator_nonneg G w j) (hbs j hs_pos).1
      exact mul_le_mul_of_nonneg_left (by linarith) hcoeff_nn
    have hsum_rest_le :
        (∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ w ∧ j ≠ u),
          Digraph.adjIndicator G w j * b w j s) ≤ lam - b w u s := by
      rw [Digraph.sum_adjIndicator_mul_filter_ne_and_ne hadj hne (fun j ↦ b w j s)]
      have hsub_le :
          (∑ j ∈ Finset.univ.filter (· ≠ w), Digraph.adjIndicator G w j * b w j s) ≤ lam := by
        calc
          (∑ j ∈ Finset.univ.filter (· ≠ w), Digraph.adjIndicator G w j * b w j s)
            ≤ ∑ j ∈ Finset.univ.filter (· ≠ w),
                Digraph.adjIndicator G w j * (K / ((Fintype.card V : ℝ) - 1)) := by
              refine Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_left (hbs j hs_pos).2 (Digraph.adjIndicator_nonneg G w j)
          _ = (∑ j ∈ Finset.univ.filter (· ≠ w), Digraph.adjIndicator G w j) *
                (K / ((Fintype.card V : ℝ) - 1)) := by rw [Finset.sum_mul]
          _ = lam := Digraph.sum_adjIndicator_ne_eq_inDegree_loopless G w ▸ rfl
      linarith
    have hτu := hτ.mem_Icc w u hs_nn
    have hdel_u_mem : s - τ_d w u s ∈ Set.Icc (t_n + (k : ℝ) * (T + τ)) t_n1 :=
      ⟨by linarith [hs_mem.1, hτu.2], by linarith [hs_mem.2, hτu.1]⟩
    have hdel_u_le := hih (s - τ_d w u s) hdel_u_mem
    have hbu_nn : 0 ≤ b w u s := (hbs u hs_pos).1
    have hbu_low : ψ_low / ((Fintype.card V : ℝ) - 1) * α w u s ≤ b w u s :=
      hlow ⟨ha_ge_tn.trans hs_mem.1, hs_mem.2⟩
    have hAkΔ_nn : 0 ≤ Ak * Δ :=
      mul_nonneg (stepCoeff_nonneg G r K hT.le hτ_pos.le hα_pos.le hψ_pos.le n k) hΔ_nn
    calc
      (∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ w ∧ j ≠ u),
          Digraph.adjIndicator G w j * b w j s *
            (inner ℝ (y j (s - τ_d w j s)) v - inner ℝ (y w s) v)) +
          b w u s * (inner ℝ (y u (s - τ_d w u s)) v - inner ℝ (y w s) v)
        ≤ (∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ w ∧ j ≠ u),
            Digraph.adjIndicator G w j * b w j s) * (M - inner ℝ (y w s) v) +
            b w u s * (M - Ak * Δ - inner ℝ (y w s) v) :=
          add_le_add hrest_le (mul_le_mul_of_nonneg_left (by linarith) hbu_nn)
      _ ≤ (lam - b w u s) * (M - inner ℝ (y w s) v) +
            b w u s * (M - Ak * Δ - inner ℝ (y w s) v) :=
          add_le_add (mul_le_mul_of_nonneg_right hsum_rest_le hM_nn) le_rfl
      _ = lam * (M - inner ℝ (y w s) v) - b w u s * (Ak * Δ) := by ring
      _ ≤ lam * (M - inner ℝ (y w s) v) -
            (ψ_low / ((Fintype.card V : ℝ) - 1) * α w u s) * (Ak * Δ) :=
          sub_le_sub_left (mul_le_mul_of_nonneg_right hbu_low hAkΔ_nn) _
      _ = lam * (M - inner ℝ (y w s) v) - c * α w u s := by simp only [c]; ring
  have hgron := le_sub_exp_mul_integral_of_ae_hasDerivAt_le ha_le_tn1 hlam0 hlamK hc_nn hua
    (hy.acOn_inner w v ha_nn ha_le_tn1) hα_int_ab hα_nn_ab hderiv_ae ht_mem_ab
  have hint_ge :
      α_tilde / (1 + a) ^ β ≤ ∫ s in a..t, α w u s := by
    have hsub_int :
        (∫ s in a..(a + T), α w u s) ≤ ∫ s in a..t, α w u s :=
      hα_bdd.integral_mono_interval w u ha_nn le_rfl (by linarith [hT.le])
        (by linarith [ht.1, ha_add_T])
    exact (hPE.integral_ge hadj ha_nn).trans hsub_int
  have hdiff_ab : t_n1 - a = ((G.ecc r : ℝ) - (k : ℝ)) * (T + τ) := by
    simp only [a, t_n, t_n1, epochRight_succ, epochStep_def]
    ring
  have hfactor_ge :
      stepCoeff G r K T τ β α_tilde ψ_low n (k + 1) * Δ ≤
        c * Real.exp (-K * (t_n1 - a)) * ∫ s in a..t, α w u s := by
    have h1 :
        c * Real.exp (-K * (t_n1 - a)) * (α_tilde / (1 + a) ^ β) ≤
          c * Real.exp (-K * (t_n1 - a)) * ∫ s in a..t, α w u s :=
      mul_le_mul_of_nonneg_left hint_ge (mul_nonneg hc_nn (Real.exp_pos _).le)
    refine le_trans ?_ h1
    have ha_eq : a = t_n + (k : ℝ) * T + ((k : ℝ) + 1) * τ := by simp only [a]; ring
    have hEdiff :
        (((k + 1 : ℕ) : ℝ) + 1) * (G.ecc r : ℝ) * (T + τ) -
            ((∑ l ∈ Finset.range (k + 1), (l : ℝ)) * (T + τ)) + τ =
          (((k : ℝ) + 1) * (G.ecc r : ℝ) * (T + τ) -
            ((∑ l ∈ Finset.range k, (l : ℝ)) * (T + τ)) + τ) +
            ((G.ecc r : ℝ) - (k : ℝ)) * (T + τ) := by
      rw [Finset.sum_range_succ]; push_cast; ring
    have hexp_split :
        Real.exp (-K * ((((k + 1 : ℕ) : ℝ) + 1) * (G.ecc r : ℝ) * (T + τ) -
              ((∑ l ∈ Finset.range (k + 1), (l : ℝ)) * (T + τ)) + τ)) =
          Real.exp (-K * (((k : ℝ) + 1) * (G.ecc r : ℝ) * (T + τ) -
                ((∑ l ∈ Finset.range k, (l : ℝ)) * (T + τ)) + τ)) *
            Real.exp (-K * (t_n1 - a)) := by
      rw [hEdiff, hdiff_ab, mul_add, Real.exp_add]
    have hden_eq :
        1 + t_n + (((k + 1 : ℕ) : ℝ) - 1) * T + ((k + 1 : ℕ) : ℝ) * τ = 1 + a := by
      rw [ha_eq]; push_cast; ring
    let N1 : ℝ := (Fintype.card V : ℝ) - 1
    let pa : ℝ := (1 + a) ^ β
    have hden_a_pos : 0 < N1 * pa :=
      mul_pos card_sub_one_pos (Real.rpow_pos_of_pos (by linarith) β)
    rcases k with _ | k
    · have hexp0 :
          Real.exp (-K * ((((0 + 1 : ℕ) : ℝ) + 1) * (G.ecc r : ℝ) * (T + τ) -
                ((∑ l ∈ Finset.range (0 + 1), (l : ℝ)) * (T + τ)) + τ)) =
            Real.exp (-K * ((G.ecc r : ℝ) * (T + τ) + τ)) * Real.exp (-K * (t_n1 - a)) := by
        simpa [Nat.cast_zero, zero_add, Finset.range_zero, Finset.sum_empty] using hexp_split
      rw [stepCoeff, hden_eq, pow_one, hexp0]
      simp only [c, Ak, stepCoeff_zero]
      change Real.exp (-K * ((G.ecc r : ℝ) * (T + τ) + τ)) * Real.exp (-K * (t_n1 - a)) *
          (ψ_low * α_tilde / (N1 * pa)) * Δ ≤
        Real.exp (-K * ((G.ecc r : ℝ) * (T + τ) + τ)) * Δ * (ψ_low / N1) *
          Real.exp (-K * (t_n1 - a)) * (α_tilde / pa)
      have heq :
          Real.exp (-K * ((G.ecc r : ℝ) * (T + τ) + τ)) * Real.exp (-K * (t_n1 - a)) *
              (ψ_low * α_tilde / (N1 * pa)) * Δ =
            Real.exp (-K * ((G.ecc r : ℝ) * (T + τ) + τ)) * Δ * (ψ_low / N1) *
              Real.exp (-K * (t_n1 - a)) * (α_tilde / pa) := by
        rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
      exact heq.le
    · have hbase_k := stepCoeff_base_ge_one G r hT.le hτ_pos.le n (k + 1) (Nat.succ_pos k)
      have hcmp :
          1 + t_n + (((k + 1 : ℕ) : ℝ) - 1) * T + ((k + 1 : ℕ) : ℝ) * τ ≤ 1 + a := by
        rw [ha_eq]; push_cast; nlinarith [hT.le, hτ_pos.le]
      let pk : ℝ := (1 + t_n + (((k + 1 : ℕ) : ℝ) - 1) * T + ((k + 1 : ℕ) : ℝ) * τ) ^ β
      have hrpow_cmp : pk ≤ pa := Real.rpow_le_rpow (by linarith) hcmp hPE.beta_nonneg
      have hden_k_pos : 0 < N1 * pk :=
        mul_pos card_sub_one_pos (Real.rpow_pos_of_pos (by linarith) β)
      have hdiv_le := div_le_div_of_nonneg_left (mul_pos hψ_pos hα_pos).le hden_k_pos
        (mul_le_mul_of_nonneg_left hrpow_cmp card_sub_one_pos.le)
      have hpow_le := pow_le_pow_left₀
        (div_nonneg (mul_pos hψ_pos hα_pos).le hden_a_pos.le) hdiv_le (k + 1)
      rw [stepCoeff, hden_eq, hexp_split, pow_succ]
      let E1 := Real.exp (-K * ((((k + 1 : ℕ) : ℝ) + 1) * (G.ecc r : ℝ) * (T + τ) -
        ((∑ l ∈ Finset.range (k + 1), (l : ℝ)) * (T + τ)) + τ))
      let E2 := Real.exp (-K * (t_n1 - a))
      change E1 * E2 * ((ψ_low * α_tilde / (N1 * pa)) ^ (k + 1) *
          (ψ_low * α_tilde / (N1 * pa))) * Δ ≤ _
      have hlhs_le :
          E1 * E2 * ((ψ_low * α_tilde / (N1 * pa)) ^ (k + 1) *
              (ψ_low * α_tilde / (N1 * pa))) * Δ ≤
            E1 * E2 * ((ψ_low * α_tilde / (N1 * pk)) ^ (k + 1) *
              (ψ_low * α_tilde / (N1 * pa))) * Δ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          hpow_le (div_nonneg (mul_pos hψ_pos hα_pos).le hden_a_pos.le))
          (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le) hΔ_nn
      refine hlhs_le.trans_eq ?_
      simp only [c, Ak, stepCoeff]
      change E1 * E2 * ((ψ_low * α_tilde / (N1 * pk)) ^ (k + 1) *
          (ψ_low * α_tilde / (N1 * pa))) * Δ =
        (E1 * (ψ_low * α_tilde / (N1 * pk)) ^ (k + 1)) * Δ * (ψ_low / N1) * E2 *
          (α_tilde / pa)
      simp only [div_eq_mul_inv, mul_inv]
      ring
  linarith

/-- **Rooted-path scalar upper contraction.**
Along any Carathéodory linear delayed alignment solution on a finite nontrivial rooted digraph `G`
with root `r`, bounded weights `α`, persistent excitation `IsPersistentlyExcited G α β T α_tilde`,
bounded continuous delays `τ_d ≤ τ`, and interaction kernel `b` bounded above by `K / (|V| - 1)`
and below along incoming active arcs on `[t_n, t_{n+1}]` by `(ψ_low / (|V| - 1)) * α`, every
agent's directional projection on `epochInterval G r T τ (n + 1)` contracts inward from
`epochScalarMax G r T τ n y v` toward `⟨y r t_n, v⟩` by at least
`epochContractionFactor G r K T τ β α_tilde ψ_low n`. -/
theorem inner_le_epochScalarMax_sub_epochContractionFactor
    {V : Type*} [Fintype V] [Nontrivial V] {d : ℕ}
    {G : Digraph V} {r : V} (hroot : Digraph.IsRootedAt G r)
    {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {β T α_tilde : ℝ} (hPE : IsPersistentlyExcited G α β T α_tilde)
    {τ : ℝ} {τ_d : V → V → ℝ → ℝ} (hτ : IsBoundedDelayFamily τ τ_d)
    {K ψ_low : ℝ} (hψ_pos : 0 < ψ_low) (hψ_le : ψ_low ≤ K) (n : ℕ)
    {b : V → V → ℝ → ℝ} {y₀ y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : IsLinearDelayedAlignmentSol (fun i j t ↦ Digraph.adjIndicator G i j * b i j t) τ τ_d y₀ y)
    (hb_int : ∀ i j, ∀ T₁ ≥ 0, MeasureTheory.IntegrableOn (b i j) (Set.Icc 0 T₁))
    (hb_bounds : ∀ i j, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi 0),
      0 ≤ b i j t ∧ b i j t ≤ K / ((Fintype.card V : ℝ) - 1))
    (hb_low : ∀ i j, G.Adj j i →
      ∀ᵐ t ∂MeasureTheory.volume.restrict
        (Set.Icc (epochRight G r T τ n) (epochRight G r T τ (n + 1))),
        ψ_low / ((Fintype.card V : ℝ) - 1) * α i j t ≤ b i j t)
    (v : EuclideanSpace ℝ (Fin d)) (i : V)
    {t : ℝ} (ht : t ∈ epochInterval G r T τ (n + 1)) :
    inner ℝ (y i t) v ≤
      epochScalarMax G r T τ n y v -
        epochContractionFactor G r K T τ β α_tilde ψ_low n *
          (epochScalarMax G r T τ n y v - inner ℝ (y r (epochRight G r T τ n)) v) := by
  have hT := hPE.horizon_pos
  have hτ_pos := hτ.delay_pos
  have hw_int : ∀ i' j', ∀ T₁ ≥ 0,
      MeasureTheory.IntegrableOn (fun s ↦
        Digraph.adjIndicator G i' j' * b i' j' s) (Set.Icc 0 T₁) :=
    fun i' j' T₁ hT₁ ↦ (hb_int i' j' T₁ hT₁).const_mul _
  have hw_nn : ∀ i' j', ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ioi 0),
      0 ≤ Digraph.adjIndicator G i' j' * b i' j' s := fun i' j' ↦
    (hb_bounds i' j').mono fun s hs ↦ mul_nonneg (Digraph.adjIndicator_nonneg G i' j') hs.1
  obtain ⟨p, seq, hp_dist, _, hseq0, hseqlast, hseq_adj⟩ :=
    (Digraph.IsRootedAt.exists_shortest_path hroot) i
  have hp_le_ecc : p ≤ G.ecc r := hp_dist ▸ (Digraph.IsRootedAt.dist_le_ecc hroot) i
  have hind :
      ∀ (k : ℕ) (hk : k ≤ p),
        ∀ s ∈ Set.Icc (epochRight G r T τ n + (k : ℝ) * (T + τ)) (epochRight G r T τ (n + 1)),
          inner ℝ (y (seq ⟨k, Nat.lt_succ_of_le hk⟩) s) v ≤
            epochScalarMax G r T τ n y v -
              stepCoeff G r K T τ β α_tilde ψ_low n k *
                (epochScalarMax G r T τ n y v - inner ℝ (y r (epochRight G r T τ n)) v) := by
    intro k
    induction k with
    | zero =>
      intro _ s hs
      have h0 : seq ⟨0, Nat.succ_pos p⟩ = r := by simpa using hseq0
      rw [h0]
      rw [Nat.cast_zero, zero_mul, add_zero] at hs
      exact inner_le_stepCoeff_zero hPE hτ hψ_pos hψ_le n hy hb_int hb_bounds v hs
    | succ k ih =>
      intro hk s hs
      have hk_le : k ≤ p := Nat.le_of_succ_le hk
      let idx : Fin p := ⟨k, hk⟩
      have hstep := hseq_adj idx
      have hu_eq : seq idx.castSucc = seq ⟨k, Nat.lt_succ_of_le hk_le⟩ := rfl
      have hw_eq : seq idx.succ = seq ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
      rw [← hw_eq]
      exact inner_le_stepCoeff_step hα_bdd hPE hτ hψ_pos hψ_le n k hy hb_int hb_bounds hb_low
        hstep.1 hstep.2 v (fun ξ hξ ↦ hu_eq ▸ ih hk_le ξ hξ) hs
  have ht_sub :
      t ∈ Set.Icc (epochRight G r T τ n + (p : ℝ) * (T + τ)) (epochRight G r T τ (n + 1)) := by
    rw [epochInterval_def, epochLeft_def] at ht
    refine ⟨?_, ht.2⟩
    have hp_r : (p : ℝ) ≤ (G.ecc r : ℝ) := by exact_mod_cast hp_le_ecc
    have hdiff : epochRight G r T τ (n + 1) - τ =
        epochRight G r T τ n + (G.ecc r : ℝ) * (T + τ) := by
      simp only [epochRight_succ, epochStep_def]
      ring
    nlinarith [ht.1, hdiff, hT.le, hτ_pos.le]
  have hpath := hind p le_rfl t ht_sub
  have hlast_eq : seq ⟨p, Nat.lt_succ_of_le le_rfl⟩ = i := by
    simpa [Fin.last] using hseqlast
  rw [hlast_eq] at hpath
  have hΔ_nn :
      0 ≤ epochScalarMax G r T τ n y v - inner ℝ (y r (epochRight G r T τ n)) v := by
    have hle := inner_le_epochScalarMax_of_ge hy hτ_pos (fun i' j' ξ hξ ↦ hτ.mem_Icc i' j' hξ)
      hw_int hw_nn G r hT.le n (epochLeft_le_epochRight G r T hτ_pos.le n) r v
    linarith
  have hcoeff_le :
      epochContractionFactor G r K T τ β α_tilde ψ_low n ≤
        stepCoeff G r K T τ β α_tilde ψ_low n p := by
    rw [← stepCoeff_ecc G r K T τ β α_tilde ψ_low n]
    exact stepCoeff_anti hroot hα_bdd hPE hτ_pos hψ_pos hψ_le n hp_le_ecc le_rfl
  have hmul_le := mul_le_mul_of_nonneg_right hcoeff_le hΔ_nn
  linarith

/-- **Rooted-path scalar lower contraction.**
Dual lower bound of `DelayedAlignment.inner_le_epochScalarMax_sub_epochContractionFactor`, obtained
by applying the upper bound in direction `-v`. -/
theorem epochScalarMin_add_epochContractionFactor_le_inner
    {V : Type*} [Fintype V] [Nontrivial V] {d : ℕ}
    {G : Digraph V} {r : V} (hroot : Digraph.IsRootedAt G r)
    {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {β T α_tilde : ℝ} (hPE : IsPersistentlyExcited G α β T α_tilde)
    {τ : ℝ} {τ_d : V → V → ℝ → ℝ} (hτ : IsBoundedDelayFamily τ τ_d)
    {K ψ_low : ℝ} (hψ_pos : 0 < ψ_low) (hψ_le : ψ_low ≤ K) (n : ℕ)
    {b : V → V → ℝ → ℝ} {y₀ y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : IsLinearDelayedAlignmentSol (fun i j t ↦ Digraph.adjIndicator G i j * b i j t) τ τ_d y₀ y)
    (hb_int : ∀ i j, ∀ T₁ ≥ 0, MeasureTheory.IntegrableOn (b i j) (Set.Icc 0 T₁))
    (hb_bounds : ∀ i j, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi 0),
      0 ≤ b i j t ∧ b i j t ≤ K / ((Fintype.card V : ℝ) - 1))
    (hb_low : ∀ i j, G.Adj j i →
      ∀ᵐ t ∂MeasureTheory.volume.restrict
        (Set.Icc (epochRight G r T τ n) (epochRight G r T τ (n + 1))),
        ψ_low / ((Fintype.card V : ℝ) - 1) * α i j t ≤ b i j t)
    (v : EuclideanSpace ℝ (Fin d)) (i : V)
    {t : ℝ} (ht : t ∈ epochInterval G r T τ (n + 1)) :
    epochScalarMin G r T τ n y v +
        epochContractionFactor G r K T τ β α_tilde ψ_low n *
          (inner ℝ (y r (epochRight G r T τ n)) v - epochScalarMin G r T τ n y v) ≤
      inner ℝ (y i t) v := by
  have hupper := inner_le_epochScalarMax_sub_epochContractionFactor hroot hα_bdd hPE hτ hψ_pos
    hψ_le n hy hb_int hb_bounds hb_low (-v) i ht
  have hy_c : ∀ k, ContinuousOn (y k) (Set.Icc (epochLeft G r T τ n) (epochRight G r T τ n)) :=
    fun k ↦ (hy.continuousOn k).mono fun s hs ↦ by
      rw [Set.mem_Ici]
      have htn := epochRight_nonneg G r hPE.horizon_pos.le hτ.delay_pos n
      rw [epochLeft_def] at hs
      linarith [hs.1, htn]
  have hmax_neg :
      epochScalarMax G r T τ n y (-v) = -epochScalarMin G r T τ n y v := by
    rw [epochScalarMax_def, epochScalarMin_def]
    exact windowScalarMax_neg (epochLeft_le_epochRight G r T hτ.delay_pos.le n) hy_c v
  rw [inner_neg_right, inner_neg_right, hmax_neg] at hupper
  linarith

/-- **Two-sided rooted-path directional contraction.**
Combines the lower and upper rooted-path contraction bounds on `epochInterval G r T τ (n + 1)`. -/
theorem inner_mem_Icc_epochContractionFactor
    {V : Type*} [Fintype V] [Nontrivial V] {d : ℕ}
    {G : Digraph V} {r : V} (hroot : Digraph.IsRootedAt G r)
    {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {β T α_tilde : ℝ} (hPE : IsPersistentlyExcited G α β T α_tilde)
    {τ : ℝ} {τ_d : V → V → ℝ → ℝ} (hτ : IsBoundedDelayFamily τ τ_d)
    {K ψ_low : ℝ} (hψ_pos : 0 < ψ_low) (hψ_le : ψ_low ≤ K) (n : ℕ)
    {b : V → V → ℝ → ℝ} {y₀ y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : IsLinearDelayedAlignmentSol (fun i j t ↦ Digraph.adjIndicator G i j * b i j t) τ τ_d y₀ y)
    (hb_int : ∀ i j, ∀ T₁ ≥ 0, MeasureTheory.IntegrableOn (b i j) (Set.Icc 0 T₁))
    (hb_bounds : ∀ i j, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi 0),
      0 ≤ b i j t ∧ b i j t ≤ K / ((Fintype.card V : ℝ) - 1))
    (hb_low : ∀ i j, G.Adj j i →
      ∀ᵐ t ∂MeasureTheory.volume.restrict
        (Set.Icc (epochRight G r T τ n) (epochRight G r T τ (n + 1))),
        ψ_low / ((Fintype.card V : ℝ) - 1) * α i j t ≤ b i j t)
    (v : EuclideanSpace ℝ (Fin d)) (i : V)
    {t : ℝ} (ht : t ∈ epochInterval G r T τ (n + 1)) :
    inner ℝ (y i t) v ∈
      Set.Icc
        (epochScalarMin G r T τ n y v +
          epochContractionFactor G r K T τ β α_tilde ψ_low n *
            (inner ℝ (y r (epochRight G r T τ n)) v - epochScalarMin G r T τ n y v))
        (epochScalarMax G r T τ n y v -
          epochContractionFactor G r K T τ β α_tilde ψ_low n *
            (epochScalarMax G r T τ n y v - inner ℝ (y r (epochRight G r T τ n)) v)) :=
  ⟨epochScalarMin_add_epochContractionFactor_le_inner hroot hα_bdd hPE hτ hψ_pos hψ_le n
      hy hb_int hb_bounds hb_low v i ht,
    inner_le_epochScalarMax_sub_epochContractionFactor hroot hα_bdd hPE hτ hψ_pos hψ_le n
      hy hb_int hb_bounds hb_low v i ht⟩

/-- **Directional oscillation contraction across epochs.**
From `epochInterval G r T τ n` to `epochInterval G r T τ (n + 1)`, every directional oscillation
`epochScalarMax - epochScalarMin` contracts by `1 - epochContractionFactor`. -/
theorem epochScalarMax_sub_epochScalarMin_succ_le
    {V : Type*} [Fintype V] [Nontrivial V] {d : ℕ}
    {G : Digraph V} {r : V} (hroot : Digraph.IsRootedAt G r)
    {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {β T α_tilde : ℝ} (hPE : IsPersistentlyExcited G α β T α_tilde)
    {τ : ℝ} {τ_d : V → V → ℝ → ℝ} (hτ : IsBoundedDelayFamily τ τ_d)
    {K ψ_low : ℝ} (hψ_pos : 0 < ψ_low) (hψ_le : ψ_low ≤ K) (n : ℕ)
    {b : V → V → ℝ → ℝ} {y₀ y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : IsLinearDelayedAlignmentSol (fun i j t ↦ Digraph.adjIndicator G i j * b i j t) τ τ_d y₀ y)
    (hb_int : ∀ i j, ∀ T₁ ≥ 0, MeasureTheory.IntegrableOn (b i j) (Set.Icc 0 T₁))
    (hb_bounds : ∀ i j, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi 0),
      0 ≤ b i j t ∧ b i j t ≤ K / ((Fintype.card V : ℝ) - 1))
    (hb_low : ∀ i j, G.Adj j i →
      ∀ᵐ t ∂MeasureTheory.volume.restrict
        (Set.Icc (epochRight G r T τ n) (epochRight G r T τ (n + 1))),
        ψ_low / ((Fintype.card V : ℝ) - 1) * α i j t ≤ b i j t)
    (v : EuclideanSpace ℝ (Fin d)) :
    epochScalarMax G r T τ (n + 1) y v - epochScalarMin G r T τ (n + 1) y v ≤
      (1 - epochContractionFactor G r K T τ β α_tilde ψ_low n) *
        (epochScalarMax G r T τ n y v - epochScalarMin G r T τ n y v) := by
  have hy_c1 :
      ∀ k, ContinuousOn (y k) (Set.Icc (epochLeft G r T τ (n + 1)) (epochRight G r T τ (n + 1))) :=
    fun k ↦ (hy.continuousOn k).mono fun s hs ↦ by
      rw [Set.mem_Ici]
      linarith [hs.1, epochLeft_def G r T τ (n + 1),
        epochRight_nonneg G r hPE.horizon_pos.le hτ.delay_pos (n + 1)]
  rw [epochScalarMax_def, epochScalarMin_def, epochScalarMax_def, epochScalarMin_def]
  exact windowScalarMax_sub_windowScalarMin_le_one_sub_mul
    (epochLeft_le_epochRight G r T hτ.delay_pos.le (n + 1)) hy_c1
    (y r (epochRight G r T τ n)) v
    (fun i t ht ↦ epochScalarMin_add_epochContractionFactor_le_inner hroot hα_bdd hPE hτ
      hψ_pos hψ_le n hy hb_int hb_bounds hb_low v i (by rw [epochInterval_def]; exact ht))
    (fun i t ht ↦ inner_le_epochScalarMax_sub_epochContractionFactor hroot hα_bdd hPE hτ
      hψ_pos hψ_le n hy hb_int hb_bounds hb_low v i (by rw [epochInterval_def]; exact ht))

/-- **Generalized epoch diameter contraction.**
Under the hypotheses of `DelayedAlignment.inner_le_epochScalarMax_sub_epochContractionFactor`,
the generalized diameter contracts across successive epochs:
`epochGenDiam G r T τ (n + 1) y ≤ (1 - Γ_n) * epochGenDiam G r T τ n y`. -/
theorem epochGenDiam_succ_le_one_sub_mul
    {V : Type*} [Fintype V] [Nontrivial V] {d : ℕ}
    {G : Digraph V} {r : V} (hroot : Digraph.IsRootedAt G r)
    {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {β T α_tilde : ℝ} (hPE : IsPersistentlyExcited G α β T α_tilde)
    {τ : ℝ} {τ_d : V → V → ℝ → ℝ} (hτ : IsBoundedDelayFamily τ τ_d)
    {K ψ_low : ℝ} (hψ_pos : 0 < ψ_low) (hψ_le : ψ_low ≤ K) (n : ℕ)
    {b : V → V → ℝ → ℝ} {y₀ y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : IsLinearDelayedAlignmentSol (fun i j t ↦ Digraph.adjIndicator G i j * b i j t) τ τ_d y₀ y)
    (hb_int : ∀ i j, ∀ T₁ ≥ 0, MeasureTheory.IntegrableOn (b i j) (Set.Icc 0 T₁))
    (hb_bounds : ∀ i j, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi 0),
      0 ≤ b i j t ∧ b i j t ≤ K / ((Fintype.card V : ℝ) - 1))
    (hb_low : ∀ i j, G.Adj j i →
      ∀ᵐ t ∂MeasureTheory.volume.restrict
        (Set.Icc (epochRight G r T τ n) (epochRight G r T τ (n + 1))),
        ψ_low / ((Fintype.card V : ℝ) - 1) * α i j t ≤ b i j t) :
    epochGenDiam G r T τ (n + 1) y ≤
      (1 - epochContractionFactor G r K T τ β α_tilde ψ_low n) *
        epochGenDiam G r T τ n y := by
  have hy_c0 :
      ∀ k, ContinuousOn (y k) (Set.Icc (epochLeft G r T τ n) (epochRight G r T τ n)) :=
    fun k ↦ (hy.continuousOn k).mono fun s hs ↦ by
      rw [Set.mem_Ici]
      linarith [hs.1, epochLeft_def G r T τ n,
        epochRight_nonneg G r hPE.horizon_pos.le hτ.delay_pos n]
  have hy_c1 :
      ∀ k, ContinuousOn (y k) (Set.Icc (epochLeft G r T τ (n + 1)) (epochRight G r T τ (n + 1))) :=
    fun k ↦ (hy.continuousOn k).mono fun s hs ↦ by
      rw [Set.mem_Ici]
      linarith [hs.1, epochLeft_def G r T τ (n + 1),
        epochRight_nonneg G r hPE.horizon_pos.le hτ.delay_pos (n + 1)]
  have hΓ_mem := epochContractionFactor_mem_Ioo hroot hα_bdd hPE hτ.delay_pos hψ_pos hψ_le n
  rw [epochGenDiam_def, epochGenDiam_def]
  refine windowGenDiam_le_one_sub_mul
    (epochLeft_le_epochRight G r T hτ.delay_pos.le n)
    (epochLeft_le_epochRight G r T hτ.delay_pos.le (n + 1))
    hΓ_mem.2.le hy_c0 hy_c1 fun v ↦ ?_
  simpa only [epochScalarMax_def, epochScalarMin_def] using
    epochScalarMax_sub_epochScalarMin_succ_le hroot hα_bdd hPE hτ hψ_pos hψ_le n
      hy hb_int hb_bounds hb_low v
end PathContraction

/-! ### Iterated product, log-sum, and exponential decay consequences -/
section IteratedDecay

/-- **Iterated product bound on generalized epoch diameters.**
If `epochGenDiam G r T τ (k + 1) y ≤ (1 - Γ k) * epochGenDiam G r T τ k y` with `Γ k ≤ 1` for
all `k < n`, then `epochGenDiam G r T τ n y ≤ (∏ k ∈ range n, (1 - Γ k)) *
epochGenDiam G r T τ 0 y`. -/
theorem epochGenDiam_le_prod_one_sub_mul {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
    (G : Digraph V) (r : V) (T τ : ℝ) (y : V → ℝ → EuclideanSpace ℝ (Fin d))
    (Γ : ℕ → ℝ) (n : ℕ)
    (hstep : ∀ k < n, epochGenDiam G r T τ (k + 1) y ≤ (1 - Γ k) * epochGenDiam G r T τ k y)
    (hΓ : ∀ k < n, Γ k ≤ 1) :
    epochGenDiam G r T τ n y ≤ (∏ k ∈ Finset.range n, (1 - Γ k)) * epochGenDiam G r T τ 0 y := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep_n : ∀ k < n, epochGenDiam G r T τ (k + 1) y ≤
        (1 - Γ k) * epochGenDiam G r T τ k y :=
      fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk)
    have hΓ_n : ∀ k < n, Γ k ≤ 1 := fun k hk ↦ hΓ k (Nat.lt_succ_of_lt hk)
    have ihn := ih hstep_n hΓ_n
    have hn := hstep n (Nat.lt_succ_self n)
    have h1Γ : 0 ≤ 1 - Γ n := sub_nonneg.mpr (hΓ n (Nat.lt_succ_self n))
    rw [Finset.prod_range_succ, mul_comm (∏ k ∈ Finset.range n, (1 - Γ k)), mul_assoc]
    exact hn.trans (mul_le_mul_of_nonneg_left ihn h1Γ)

/-- **Exponential log-sum decay bound on solution diameters.**
For a Carathéodory linear delayed alignment solution satisfying one-step contraction with factors
`Γ k ∈ (0, 1)` for `k < n`, the instantaneous diameter `solDiam y t` for `t ≥ epochLeft G r T τ n`
is bounded by `exp (∑ k ∈ range n, log (1 - Γ k)) * epochGenDiam G r T τ 0 y`. -/
theorem solDiam_le_exp_sum_log_mul {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
    {w τ_d : V → V → ℝ → ℝ} {τ : ℝ} {y₀ y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : IsLinearDelayedAlignmentSol w τ τ_d y₀ y) (hτ : 0 < τ)
    (hτ_mem : ∀ i j, ∀ t ≥ 0, τ_d i j t ∈ Set.Icc 0 τ)
    (hw_int : ∀ i j, ∀ T₁ ≥ 0, MeasureTheory.IntegrableOn (w i j) (Set.Icc 0 T₁))
    (hw_nn : ∀ i j, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi 0), 0 ≤ w i j t)
    (G : Digraph V) (r : V) {T : ℝ} (hT : 0 ≤ T) (Γ : ℕ → ℝ) (n : ℕ)
    (hstep : ∀ k < n, epochGenDiam G r T τ (k + 1) y ≤ (1 - Γ k) * epochGenDiam G r T τ k y)
    (hΓ : ∀ k < n, Γ k ∈ Set.Ioo (0 : ℝ) 1)
    {t : ℝ} (ht : epochLeft G r T τ n ≤ t) :
    solDiam y t ≤
      Real.exp (∑ k ∈ Finset.range n, Real.log (1 - Γ k)) * epochGenDiam G r T τ 0 y := by
  have hdiam := solDiam_le_epochGenDiam_of_ge hy hτ hτ_mem hw_int hw_nn G r hT n ht
  have hprod := epochGenDiam_le_prod_one_sub_mul G r T τ y Γ n hstep
    (fun k hk ↦ (hΓ k hk).2.le)
  rw [prod_one_sub_eq_exp_sum_log hΓ] at hprod
  exact hdiam.trans hprod

/-- **Exponential decay under constant-rate epoch contraction (`β = 0`).**
If `Γ ∈ (0, 1)` and `epochGenDiam G r T τ (k + 1) y ≤ (1 - Γ) * epochGenDiam G r T τ k y` for
all `k : ℕ`, then for every `t ≥ 0`,
`solDiam y t ≤ exp (-(1 / epochStep G r T τ) * log (1 / (1 - Γ)) * (t - epochStep G r T τ)) *
epochGenDiam G r T τ 0 y`. -/
theorem solDiam_le_exp_decay_of_const_contraction {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
    {w τ_d : V → V → ℝ → ℝ} {τ : ℝ} {y₀ y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : IsLinearDelayedAlignmentSol w τ τ_d y₀ y) (hτ : 0 < τ)
    (hτ_mem : ∀ i j, ∀ t ≥ 0, τ_d i j t ∈ Set.Icc 0 τ)
    (hw_int : ∀ i j, ∀ T₁ ≥ 0, MeasureTheory.IntegrableOn (w i j) (Set.Icc 0 T₁))
    (hw_nn : ∀ i j, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi 0), 0 ≤ w i j t)
    (G : Digraph V) (r : V) {T : ℝ} (hT : 0 ≤ T) {Γ : ℝ} (hΓ : Γ ∈ Set.Ioo (0 : ℝ) 1)
    (hstep : ∀ k : ℕ, epochGenDiam G r T τ (k + 1) y ≤ (1 - Γ) * epochGenDiam G r T τ k y)
    {t : ℝ} (ht : 0 ≤ t) :
    solDiam y t ≤
      Real.exp (-(1 / epochStep G r T τ) * Real.log (1 / (1 - Γ)) * (t - epochStep G r T τ)) *
        epochGenDiam G r T τ 0 y := by
  have hS_pos : 0 < epochStep G r T τ := epochStep_pos G r hT hτ
  let n : ℕ := ⌊t / epochStep G r T τ⌋₊
  have hn_le : (n : ℝ) ≤ t / epochStep G r T τ :=
    Nat.floor_le (div_nonneg ht hS_pos.le)
  have ht_lt_succ : t / epochStep G r T τ < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have htn_le_t : epochRight G r T τ n ≤ t := by
    rw [epochRight_def]
    exact (le_div_iff₀ hS_pos).mp hn_le
  have ht_ge_left : epochLeft G r T τ n ≤ t :=
    (epochLeft_le_epochRight G r T hτ.le n).trans htn_le_t
  have hlog_sum := solDiam_le_exp_sum_log_mul hy hτ hτ_mem hw_int hw_nn G r hT
    (fun _ ↦ Γ) n (fun k _ ↦ hstep k) (fun _ _ ↦ hΓ) ht_ge_left
  have h1Γ_pos : 0 < 1 - Γ := sub_pos.mpr hΓ.2
  have h1Γ_lt1 : 1 - Γ < 1 := by linarith [hΓ.1]
  have hlog_pos : 0 < Real.log (1 / (1 - Γ)) := by
    rw [one_div, Real.log_inv, neg_pos]
    exact Real.log_neg h1Γ_pos h1Γ_lt1
  have hsum_eq :
      ∑ _k ∈ Finset.range n, Real.log (1 - Γ) = -(n : ℝ) * Real.log (1 / (1 - Γ)) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, one_div, Real.log_inv]
    ring
  have hn_gt : (t - epochStep G r T τ) / epochStep G r T τ < (n : ℝ) := by
    have h1 : t < ((n : ℝ) + 1) * epochStep G r T τ := (div_lt_iff₀ hS_pos).mp ht_lt_succ
    exact (div_lt_iff₀ hS_pos).mpr (by linarith)
  have hexp_le :
      Real.exp (-(n : ℝ) * Real.log (1 / (1 - Γ))) ≤
        Real.exp (-(1 / epochStep G r T τ) * Real.log (1 / (1 - Γ)) * (t - epochStep G r T τ)) := by
    rw [Real.exp_le_exp]
    have hmul := mul_le_mul_of_nonneg_right hn_gt.le hlog_pos.le
    calc
      -(n : ℝ) * Real.log (1 / (1 - Γ))
        = -((n : ℝ) * Real.log (1 / (1 - Γ))) := by ring
      _ ≤ -((t - epochStep G r T τ) / epochStep G r T τ * Real.log (1 / (1 - Γ))) :=
          neg_le_neg hmul
      _ = -(1 / epochStep G r T τ) * Real.log (1 / (1 - Γ)) * (t - epochStep G r T τ) := by
          ring
  have hD0_nn : 0 ≤ epochGenDiam G r T τ 0 y := by
    have hy0 : ∀ k, ContinuousOn (y k) (Set.Icc (-τ) 0) :=
      fun k ↦ (hy.continuousOn k).mono fun s hs ↦ hs.1
    rw [epochGenDiam_zero]
    exact windowGenDiam_nonneg (by linarith) hy0
  rw [hsum_eq] at hlog_sum
  exact hlog_sum.trans (mul_le_mul_of_nonneg_right hexp_le hD0_nn)
end IteratedDecay
end DelayedAlignment
end Papers.arxiv_2608_27263
