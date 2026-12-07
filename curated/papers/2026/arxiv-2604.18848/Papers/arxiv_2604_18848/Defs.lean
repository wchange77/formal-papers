module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Continelli, Jan Haskovec, Cristina
   Pignotti, "Consensus and flocking with transmission and reaction delays", arXiv:2604.18848,
   https://arxiv.org/abs/2604.18848, DOI: https://doi.org/10.1016/j.nonrwa.2026.104776. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.Consensus.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact

/-!
# Definitions for Consensus and Flocking with Transmission and Reaction Delays

Core mathematical definitions and basic API lemmas for the delayed Hegselmann--Krause consensus
model and the delayed Cucker--Smale flocking model studied in `arXiv:2604.18848`.

## Main declarations

* `Papers.arxiv_2604_18848.IsInfluenceFn`: globally positive, continuous, nonincreasing influence
  function on $[0, \infty)$ bounded above by $1$.
* `Papers.arxiv_2604_18848.nonincRearrangement`: nonincreasing rearrangement
  $\Psi(u) := \inf_{s \in [0, u]} \psi(s)$ and its preservation of `IsInfluenceFn`.
* `Papers.arxiv_2604_18848.commRate`, `Papers.arxiv_2604_18848.minCommRate`: normalized
  delayed communication weights $a_{ij}(t)$ and minimum weight $\underline{a}(t)$.
* `Papers.arxiv_2604_18848.IsDelayedInteractionSol`: unified first-order delayed averaging
  dynamics $\dot{z}_i(t) = \sum_{j \neq i} a_{ij}(t)(z_j(t-\tau) - z_i(t-\sigma))$.
* `Papers.arxiv_2604_18848.IsFirstOrderDelaySol`,
  `Papers.arxiv_2604_18848.IsSecondOrderDelaySol`: global solutions of the delayed
  Hegselmann--Krause and Cucker--Smale initial-value problems.
* `Papers.arxiv_2604_18848.IsFlocking`: asymptotic flocking predicate (bounded position diameter
  on $[0, \infty)$ and asymptotic velocity consensus `Dynamics.ConvergesToConsensus v`).
* `Papers.arxiv_2604_18848.ZSeq`, `Papers.arxiv_2604_18848.calZSeq`,
  `Papers.arxiv_2604_18848.calWSeq`: comparison sequence $Z^k_\sigma$ and constants
  $\mathcal{Z}^K_\sigma$, $\mathcal{W}^K_\sigma$.
* `Papers.arxiv_2604_18848.lkFunctional`: Lyapunov--Krasovskii functional $F(t)$ / $G(t)$.

## Source correspondence

* `TransReactDelay_April_20_2026.tex`: `\eqref{hkp}`--`\eqref{incond}`,
  `\eqref{CS1}`--`\eqref{CS:incomp}`, `\label{def:G}`.

## Formalization notes

None for these definitions (the well-definedness condition $0 < \sigma$ when forming
$K = \lceil 2\tau/\sigma \rceil$ is imposed explicitly in downstream results).
-/

public section

namespace Papers.arxiv_2604_18848

open Filter MeasureTheory PaperLib Set Topology

/-! ### 1. Influence Function and Communication Rates -/

section Influence

/-- An admissible normalized influence function $\psi : [0, \infty) \to \mathbb{R}$: continuous,
globally positive, nonincreasing, and bounded above by $1$ on $[0, \infty)$. -/
def IsInfluenceFn (ψ : ℝ → ℝ) : Prop :=
  ContinuousOn ψ (Set.Ici 0) ∧ (∀ u ≥ 0, 0 < ψ u) ∧ AntitoneOn ψ (Set.Ici 0) ∧
    ∀ u ≥ 0, ψ u ≤ 1

/-- Definitional unfolding of `IsInfluenceFn`. -/
theorem isInfluenceFn_def (ψ : ℝ → ℝ) :
    IsInfluenceFn ψ =
      (ContinuousOn ψ (Set.Ici 0) ∧ (∀ u ≥ 0, 0 < ψ u) ∧ AntitoneOn ψ (Set.Ici 0) ∧
        ∀ u ≥ 0, ψ u ≤ 1) := by
  rfl

/-- Characterization of `IsInfluenceFn`. -/
@[simp]
theorem isInfluenceFn_iff (ψ : ℝ → ℝ) :
    IsInfluenceFn ψ ↔
      ContinuousOn ψ (Set.Ici 0) ∧ (∀ u ≥ 0, 0 < ψ u) ∧ AntitoneOn ψ (Set.Ici 0) ∧
        ∀ u ≥ 0, ψ u ≤ 1 := by
  rfl

theorem IsInfluenceFn.continuousOn {ψ : ℝ → ℝ} (hψ : IsInfluenceFn ψ) :
    ContinuousOn ψ (Set.Ici 0) :=
  hψ.1

theorem IsInfluenceFn.pos {ψ : ℝ → ℝ} (hψ : IsInfluenceFn ψ) {u : ℝ} (hu : 0 ≤ u) :
    0 < ψ u :=
  hψ.2.1 u hu

theorem IsInfluenceFn.antitoneOn {ψ : ℝ → ℝ} (hψ : IsInfluenceFn ψ) :
    AntitoneOn ψ (Set.Ici 0) :=
  hψ.2.2.1

theorem IsInfluenceFn.le_one {ψ : ℝ → ℝ} (hψ : IsInfluenceFn ψ) {u : ℝ} (hu : 0 ≤ u) :
    ψ u ≤ 1 :=
  hψ.2.2.2 u hu

/-- Nonincreasing rearrangement $\Psi(u) := \inf_{s \in [0, u]} \psi(s)$ for $u \ge 0$, used
when a continuous positive influence function $\psi$ bounded by $1$ is not initially monotone. -/
noncomputable def nonincRearrangement (ψ : ℝ → ℝ) (u : ℝ) : ℝ :=
  sInf (ψ '' Set.Icc 0 u)

/-- Definitional unfolding of `nonincRearrangement`. -/
theorem nonincRearrangement_def (ψ : ℝ → ℝ) (u : ℝ) :
    nonincRearrangement ψ u = sInf (ψ '' Set.Icc 0 u) := by
  rfl

/-- Pointwise dominance `nonincRearrangement ψ u ≤ ψ u` for continuous `ψ` on `[0, u]`. -/
theorem nonincRearrangement_le {ψ : ℝ → ℝ} (hcont : ContinuousOn ψ (Set.Ici 0)) {u : ℝ}
    (hu : 0 ≤ u) : nonincRearrangement ψ u ≤ ψ u := by
  have hcomp : IsCompact (ψ '' Set.Icc 0 u) :=
    isCompact_Icc.image_of_continuousOn (hcont.mono Icc_subset_Ici_self)
  exact csInf_le hcomp.bddBelow ⟨u, right_mem_Icc.mpr hu, rfl⟩

/-- The nonincreasing rearrangement of a continuous positive influence function bounded by `1` on
`[0, ∞)` is an `IsInfluenceFn`. -/
theorem isInfluenceFn_nonincRearrangement {ψ : ℝ → ℝ} (hcont : ContinuousOn ψ (Set.Ici 0))
    (hpos : ∀ u ≥ 0, 0 < ψ u) (hle : ∀ u ≥ 0, ψ u ≤ 1) :
    IsInfluenceFn (nonincRearrangement ψ) := by
  have hmin : ∀ u ≥ 0, ∃ s ∈ Set.Icc 0 u, nonincRearrangement ψ u = ψ s := by
    intro u hu
    have hne : (Set.Icc (0 : ℝ) u).Nonempty := ⟨0, left_mem_Icc.mpr hu⟩
    obtain ⟨s, hs, hmin_s⟩ :=
      isCompact_Icc.exists_isMinOn hne (hcont.mono Icc_subset_Ici_self)
    refine ⟨s, hs, ?_⟩
    rw [nonincRearrangement_def]
    exact le_antisymm (csInf_le (isCompact_Icc.image_of_continuousOn
      (hcont.mono Icc_subset_Ici_self)).bddBelow ⟨s, hs, rfl⟩)
      (le_csInf (hne.image ψ) fun _ ⟨r, hr, hr_eq⟩ ↦ hr_eq ▸ hmin_s hr)
  have hanti : AntitoneOn (nonincRearrangement ψ) (Set.Ici 0) := by
    intro u hu v hv huv
    have hcomp : IsCompact (ψ '' Set.Icc 0 v) :=
      isCompact_Icc.image_of_continuousOn (hcont.mono Icc_subset_Ici_self)
    have hne : (ψ '' Set.Icc 0 u).Nonempty := ⟨ψ 0, 0, left_mem_Icc.mpr hu, rfl⟩
    exact csInf_le_csInf hcomp.bddBelow hne (Set.image_mono (Icc_subset_Icc_right huv))
  have hcont_Psi : ContinuousOn (nonincRearrangement ψ) (Set.Ici 0) := by
    intro u hu
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.continuousWithinAt_iff.mp (hcont u hu) (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun v hv hdv ↦ ?_⟩
    rcases le_total u v with huv | hvu
    · obtain ⟨s, hs, hPs⟩ := hmin v hv
      have hle_u : nonincRearrangement ψ v ≤ nonincRearrangement ψ u := hanti hu hv huv
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_u)]
      rcases le_total s u with hsu | hus
      · have hge : nonincRearrangement ψ u ≤ ψ s := by
          have hcomp_u : IsCompact (ψ '' Set.Icc 0 u) :=
            isCompact_Icc.image_of_continuousOn (hcont.mono Icc_subset_Ici_self)
          exact csInf_le hcomp_u.bddBelow ⟨s, ⟨hs.1, hsu⟩, rfl⟩
        linarith
      · have hvu_lt : v - u < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr huv)] at hdv
          exact hdv
        have hdist_su : dist s u < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hus)]
          linarith [hs.2]
        have hψ_dist := hball hs.1 hdist_su
        rw [Real.dist_eq] at hψ_dist
        have h1 : nonincRearrangement ψ u ≤ ψ u := nonincRearrangement_le hcont hu
        linarith [abs_lt.mp hψ_dist]
    · obtain ⟨s, hs, hPs⟩ := hmin u hu
      have hle_v : nonincRearrangement ψ u ≤ nonincRearrangement ψ v := hanti hv hu hvu
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle_v)]
      rcases le_total s v with hsv | hvs
      · have hge : nonincRearrangement ψ v ≤ ψ s := by
          have hcomp_v : IsCompact (ψ '' Set.Icc 0 v) :=
            isCompact_Icc.image_of_continuousOn (hcont.mono Icc_subset_Ici_self)
          exact csInf_le hcomp_v.bddBelow ⟨s, ⟨hs.1, hsv⟩, rfl⟩
        linarith
      · have huv_lt : u - v < δ := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hvu)] at hdv
          exact hdv
        have hdist_su : dist s u < δ := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)]
          linarith [hvs]
        have hψ_dist := hball hs.1 hdist_su
        rw [Real.dist_eq] at hψ_dist
        have h1 : nonincRearrangement ψ v ≤ ψ v := nonincRearrangement_le hcont hv
        have hψ_v := hball hv hdv
        rw [Real.dist_eq] at hψ_v
        linarith [abs_lt.mp hψ_v, abs_lt.mp hψ_dist]
  refine ⟨hcont_Psi, ?_, hanti, ?_⟩
  · intro u hu
    obtain ⟨s, hs, hPs⟩ := hmin u hu
    rw [hPs]
    exact hpos s hs.1
  · intro u hu
    exact (nonincRearrangement_le hcont hu).trans (hle u hu)

end Influence

section CommRates

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Normalized delayed communication rate
$a_{ij}(t) := \frac{1}{N - 1} \psi(\|x_i(t - \sigma) - x_j(t - \tau)\|)$. -/
noncomputable def commRate (N : ℕ) (ψ : ℝ → ℝ) (x : Fin N → ℝ → E)
    (σ τ : ℝ) (i j : Fin N) (t : ℝ) : ℝ :=
  (1 / ((N : ℝ) - 1)) * ψ ‖x i (t - σ) - x j (t - τ)‖

/-- Definitional unfolding of `commRate`. -/
theorem commRate_def (N : ℕ) (ψ : ℝ → ℝ) (x : Fin N → ℝ → E) (σ τ : ℝ) (i j : Fin N) (t : ℝ) :
    commRate N ψ x σ τ i j t =
      (1 / ((N : ℝ) - 1)) * ψ ‖x i (t - σ) - x j (t - τ)‖ := by
  rfl

/-- Positivity of `commRate` for `2 ≤ N` and an influence function `ψ`. -/
theorem commRate_pos {N : ℕ} (hN : 2 ≤ N) {ψ : ℝ → ℝ} (hψ : IsInfluenceFn ψ)
    (x : Fin N → ℝ → E) (σ τ : ℝ) (i j : Fin N) (t : ℝ) :
    0 < commRate N ψ x σ τ i j t := by
  rw [commRate_def]
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  exact mul_pos (one_div_pos.mpr hN1) (hψ.pos (norm_nonneg _))

/-- Uniform upper bound `commRate N ψ x σ τ i j t ≤ 1 / (N - 1)`. -/
theorem commRate_le_inv {N : ℕ} (hN : 2 ≤ N) {ψ : ℝ → ℝ} (hψ : IsInfluenceFn ψ)
    (x : Fin N → ℝ → E) (σ τ : ℝ) (i j : Fin N) (t : ℝ) :
    commRate N ψ x σ τ i j t ≤ 1 / ((N : ℝ) - 1) := by
  rw [commRate_def]
  have hN1 : (0 : ℝ) ≤ 1 / ((N : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact div_nonneg zero_le_one (by linarith)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (hψ.le_one (norm_nonneg _)) hN1

/-- Row-sum bound `∑ j ≠ i, a_{ij}(t) ≤ 1` (`\eqref{bound:a}`). -/
theorem sum_erase_commRate_le_one {N : ℕ} (hN : 2 ≤ N) {ψ : ℝ → ℝ} (hψ : IsInfluenceFn ψ)
    (x : Fin N → ℝ → E) (σ τ : ℝ) (i : Fin N) (t : ℝ) :
    ∑ j ∈ Finset.univ.erase i, commRate N ψ x σ τ i j t ≤ 1 := by
  have hcard : ((Finset.univ.erase i : Finset (Fin N)).card : ℝ) = (N : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Nat.cast_sub (by omega),
      Nat.cast_one]
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  calc
    ∑ j ∈ Finset.univ.erase i, commRate N ψ x σ τ i j t
      ≤ ∑ _j ∈ Finset.univ.erase i, (1 / ((N : ℝ) - 1)) :=
        Finset.sum_le_sum fun j _ ↦ commRate_le_inv hN hψ x σ τ i j t
    _ = ((Finset.univ.erase i : Finset (Fin N)).card : ℝ) * (1 / ((N : ℝ) - 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = 1 := by rw [hcard]; field_simp [hN1]

/-- Minimum communication rate $\underline{a}(t) := \min_{i, j \in [N]} a_{ij}(t)$
(`\eqref{underlinea}`). -/
noncomputable def minCommRate (N : ℕ) [NeZero N] (ψ : ℝ → ℝ) (x : Fin N → ℝ → E)
    (σ τ : ℝ) (t : ℝ) : ℝ :=
  (Finset.univ ×ˢ Finset.univ).inf' (Finset.univ_nonempty.product Finset.univ_nonempty)
    fun p : Fin N × Fin N ↦ commRate N ψ x σ τ p.1 p.2 t

/-- Definitional unfolding of `minCommRate`. -/
theorem minCommRate_def (N : ℕ) [NeZero N] (ψ : ℝ → ℝ) (x : Fin N → ℝ → E)
    (σ τ : ℝ) (t : ℝ) :
    minCommRate N ψ x σ τ t =
      (Finset.univ ×ˢ Finset.univ).inf' (Finset.univ_nonempty.product Finset.univ_nonempty)
        fun p : Fin N × Fin N ↦ commRate N ψ x σ τ p.1 p.2 t := by
  rfl

/-- Every communication rate is at least `minCommRate`. -/
theorem minCommRate_le (N : ℕ) [NeZero N] (ψ : ℝ → ℝ) (x : Fin N → ℝ → E)
    (σ τ : ℝ) (i j : Fin N) (t : ℝ) :
    minCommRate N ψ x σ τ t ≤ commRate N ψ x σ τ i j t := by
  rw [minCommRate_def]
  have hmem : (i, j) ∈ Finset.univ ×ˢ Finset.univ :=
    Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩
  exact Finset.inf'_le (fun p : Fin N × Fin N ↦ commRate N ψ x σ τ p.1 p.2 t) hmem

/-- Lower bound on `minCommRate` from a uniform pairwise distance bound `≤ M` and monotonicity
of `ψ`. -/
theorem le_minCommRate_of_bound {N : ℕ} [NeZero N] (hN : 2 ≤ N) {ψ : ℝ → ℝ} (hψ : IsInfluenceFn ψ)
    {x : Fin N → ℝ → E} {σ τ t M : ℝ}
    (hbound : ∀ i j : Fin N, ‖x i (t - σ) - x j (t - τ)‖ ≤ M) :
    (1 / ((N : ℝ) - 1)) * ψ M ≤ minCommRate N ψ x σ τ t := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hbound 0 0)
  rw [minCommRate_def]
  refine Finset.le_inf' _ _ fun p _ ↦ ?_
  rw [commRate_def]
  have hN1 : (0 : ℝ) ≤ 1 / ((N : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact div_nonneg zero_le_one (by linarith)
  exact mul_le_mul_of_nonneg_left
    (hψ.antitoneOn (norm_nonneg _) hM (hbound p.1 p.2)) hN1

/-- `(N - 1) * minCommRate ≤ 1`. -/
theorem mul_minCommRate_le_one {N : ℕ} [NeZero N] (hN : 2 ≤ N) {ψ : ℝ → ℝ} (hψ : IsInfluenceFn ψ)
    (x : Fin N → ℝ → E) (σ τ t : ℝ) :
    ((N : ℝ) - 1) * minCommRate N ψ x σ τ t ≤ 1 := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hle : minCommRate N ψ x σ τ t ≤ 1 / ((N : ℝ) - 1) :=
    (minCommRate_le N ψ x σ τ 0 0 t).trans (commRate_le_inv hN hψ x σ τ 0 0 t)
  calc
    ((N : ℝ) - 1) * minCommRate N ψ x σ τ t
      ≤ ((N : ℝ) - 1) * (1 / ((N : ℝ) - 1)) := mul_le_mul_of_nonneg_left hle hN1.le
    _ = 1 := by field_simp [hN1.ne']

end CommRates

/-! ### 2. Global Delayed System Solutions and Flocking Definition -/

section Solutions

variable {E : Type*} [NormedAddCommGroup E]

/-- Asymptotic flocking: the position diameter remains uniformly bounded on
`[0, ∞)` and the velocity trajectories converge to consensus (`Dynamics.ConvergesToConsensus v`). -/
def IsFlocking {N : ℕ} [NeZero N] (x v : Fin N → ℝ → E) : Prop :=
  BddAbove ((fun t : ℝ ↦ Dynamics.configDiam x t) '' Set.Ici 0) ∧
    Dynamics.ConvergesToConsensus v

/-- Definitional unfolding of `IsFlocking`. -/
theorem isFlocking_def {N : ℕ} [NeZero N] (x v : Fin N → ℝ → E) :
    IsFlocking x v =
      (BddAbove ((fun t : ℝ ↦ Dynamics.configDiam x t) '' Set.Ici 0) ∧
        Dynamics.ConvergesToConsensus v) := by
  rfl

/-- Characterization of `IsFlocking`. -/
@[simp]
theorem isFlocking_iff {N : ℕ} [NeZero N] (x v : Fin N → ℝ → E) :
    IsFlocking x v ↔
      BddAbove ((fun t : ℝ ↦ Dynamics.configDiam x t) '' Set.Ici 0) ∧
        Dynamics.ConvergesToConsensus v := by
  rfl

/-- If trajectories `x` agree with initial history `x0` on `[-τ, 0]`, their initial window
diameters `Dynamics.windowDiam · τ 0` coincide. -/
theorem windowDiam_zero_eq_of_eqOn {N : ℕ} [NeZero N] {x0 x : Fin N → ℝ → E} {τ : ℝ}
    (hinit : ∀ i, ∀ t ∈ Set.Icc (-τ) 0, x i t = x0 i t) :
    Dynamics.windowDiam x τ 0 = Dynamics.windowDiam x0 τ 0 := by
  simp only [Dynamics.windowDiam_zero]
  congr 1; ext p; congr 1; ext r
  simp only [Set.mem_image, Set.mem_prod, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, b, ⟨ha, hb⟩, by rw [hinit p.1 a ha, hinit p.2 b hb]⟩
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, b, ⟨ha, hb⟩, by rw [hinit p.1 a ha, hinit p.2 b hb]⟩

private lemma continuousOn_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → E)
    (S : Set ℝ) (hf : ∀ j ∈ s, ContinuousOn (f j) S) :
    ContinuousOn (fun t ↦ ∑ j ∈ s, f j t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
      have h1 : ContinuousOn (f a) S := hf a (Finset.mem_insert_self a s)
      have h2 : ContinuousOn (fun t ↦ ∑ j ∈ s, f j t) S :=
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      simp_rw [Finset.sum_insert ha]
      exact h1.add h2

variable [NormedSpace ℝ E]

/-- Unified first-order delayed interaction solution on `[0, ∞)` with history on `[-τ, 0]`:
$\dot{z}_i(t) = \sum_{j \neq i} a_{ij}(t)(z_j(t - \tau) - z_i(t - \sigma))$ for $t > 0$, with
continuous trajectories, continuous weights $0 \le a_{ij}(t) \le \frac{1}{N - 1}$, and `dz i t`
giving the continuous extension of the right-hand side to `[0, ∞)`. -/
def IsDelayedInteractionSol (N : ℕ) (a : Fin N → Fin N → ℝ → ℝ) (σ τ : ℝ)
    (z dz : Fin N → ℝ → E) : Prop :=
  0 ≤ σ ∧ σ ≤ τ ∧
  (∀ i, ContinuousOn (z i) (Set.Ici (-τ))) ∧
  (∀ i, ContinuousOn (dz i) (Set.Ici 0)) ∧
  (∀ i j, ∀ t ≥ 0, 0 ≤ a i j t ∧ a i j t ≤ 1 / ((N : ℝ) - 1)) ∧
  (∀ i, ∀ t > 0, HasDerivAt (z i) (dz i t) t) ∧
  ∀ i, ∀ t ≥ 0,
    dz i t = ∑ j ∈ Finset.univ.erase i, a i j t • (z j (t - τ) - z i (t - σ))

/-- Definitional unfolding of `IsDelayedInteractionSol`. -/
theorem isDelayedInteractionSol_def (N : ℕ) (a : Fin N → Fin N → ℝ → ℝ) (σ τ : ℝ)
    (z dz : Fin N → ℝ → E) :
    IsDelayedInteractionSol N a σ τ z dz =
      (0 ≤ σ ∧ σ ≤ τ ∧
      (∀ i, ContinuousOn (z i) (Set.Ici (-τ))) ∧
      (∀ i, ContinuousOn (dz i) (Set.Ici 0)) ∧
      (∀ i j, ∀ t ≥ 0, 0 ≤ a i j t ∧ a i j t ≤ 1 / ((N : ℝ) - 1)) ∧
      (∀ i, ∀ t > 0, HasDerivAt (z i) (dz i t) t) ∧
      ∀ i, ∀ t ≥ 0,
        dz i t = ∑ j ∈ Finset.univ.erase i, a i j t • (z j (t - τ) - z i (t - σ))) := by
  rfl

/-- Characterization of `IsDelayedInteractionSol`. -/
@[simp]
theorem isDelayedInteractionSol_iff (N : ℕ) (a : Fin N → Fin N → ℝ → ℝ) (σ τ : ℝ)
    (z dz : Fin N → ℝ → E) :
    IsDelayedInteractionSol N a σ τ z dz ↔
      0 ≤ σ ∧ σ ≤ τ ∧
      (∀ i, ContinuousOn (z i) (Set.Ici (-τ))) ∧
      (∀ i, ContinuousOn (dz i) (Set.Ici 0)) ∧
      (∀ i j, ∀ t ≥ 0, 0 ≤ a i j t ∧ a i j t ≤ 1 / ((N : ℝ) - 1)) ∧
      (∀ i, ∀ t > 0, HasDerivAt (z i) (dz i t) t) ∧
      ∀ i, ∀ t ≥ 0,
        dz i t = ∑ j ∈ Finset.univ.erase i, a i j t • (z j (t - τ) - z i (t - σ)) := by
  rfl

theorem IsDelayedInteractionSol.sigma_nonneg {N : ℕ} {a : Fin N → Fin N → ℝ → ℝ} {σ τ : ℝ}
    {z dz : Fin N → ℝ → E} (hz : IsDelayedInteractionSol N a σ τ z dz) : 0 ≤ σ := hz.1

theorem IsDelayedInteractionSol.sigma_le_tau {N : ℕ} {a : Fin N → Fin N → ℝ → ℝ} {σ τ : ℝ}
    {z dz : Fin N → ℝ → E} (hz : IsDelayedInteractionSol N a σ τ z dz) : σ ≤ τ := hz.2.1

theorem IsDelayedInteractionSol.continuousOn_traj {N : ℕ} {a : Fin N → Fin N → ℝ → ℝ}
    {σ τ : ℝ} {z dz : Fin N → ℝ → E} (hz : IsDelayedInteractionSol N a σ τ z dz) (i : Fin N) :
    ContinuousOn (z i) (Set.Ici (-τ)) := hz.2.2.1 i

theorem IsDelayedInteractionSol.continuousOn_dz {N : ℕ} {a : Fin N → Fin N → ℝ → ℝ}
    {σ τ : ℝ} {z dz : Fin N → ℝ → E} (hz : IsDelayedInteractionSol N a σ τ z dz) (i : Fin N) :
    ContinuousOn (dz i) (Set.Ici 0) := hz.2.2.2.1 i

theorem IsDelayedInteractionSol.weight_nonneg {N : ℕ} {a : Fin N → Fin N → ℝ → ℝ}
    {σ τ : ℝ} {z dz : Fin N → ℝ → E} (hz : IsDelayedInteractionSol N a σ τ z dz)
    (i j : Fin N) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ a i j t := (hz.2.2.2.2.1 i j t ht).1

theorem IsDelayedInteractionSol.weight_le {N : ℕ} {a : Fin N → Fin N → ℝ → ℝ}
    {σ τ : ℝ} {z dz : Fin N → ℝ → E} (hz : IsDelayedInteractionSol N a σ τ z dz)
    (i j : Fin N) {t : ℝ} (ht : 0 ≤ t) : a i j t ≤ 1 / ((N : ℝ) - 1) :=
  (hz.2.2.2.2.1 i j t ht).2

theorem IsDelayedInteractionSol.hasDerivAt {N : ℕ} {a : Fin N → Fin N → ℝ → ℝ}
    {σ τ : ℝ} {z dz : Fin N → ℝ → E} (hz : IsDelayedInteractionSol N a σ τ z dz)
    (i : Fin N) {t : ℝ} (ht : 0 < t) : HasDerivAt (z i) (dz i t) t := hz.2.2.2.2.2.1 i t ht

theorem IsDelayedInteractionSol.dz_eq {N : ℕ} {a : Fin N → Fin N → ℝ → ℝ}
    {σ τ : ℝ} {z dz : Fin N → ℝ → E} (hz : IsDelayedInteractionSol N a σ τ z dz)
    (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    dz i t = ∑ j ∈ Finset.univ.erase i, a i j t • (z j (t - τ) - z i (t - σ)) :=
  hz.2.2.2.2.2.2 i t ht

/-- Global solution of the first-order delayed Hegselmann--Krause system
`\eqref{hkp}`--`\eqref{incond}` with continuous initial trajectories `x0` on `[-τ, 0]`. -/
def IsFirstOrderDelaySol (N : ℕ) (ψ : ℝ → ℝ) (σ τ : ℝ) (x0 x : Fin N → ℝ → E) : Prop :=
  0 ≤ σ ∧ σ ≤ τ ∧
  (∀ i, ContinuousOn (x0 i) (Set.Icc (-τ) 0)) ∧
  (∀ i, ContinuousOn (x i) (Set.Ici (-τ))) ∧
  (∀ i, ∀ t ∈ Set.Icc (-τ) 0, x i t = x0 i t) ∧
  ∀ i, ∀ t > 0, HasDerivAt (x i)
    (∑ j ∈ Finset.univ.erase i,
      commRate N ψ x σ τ i j t • (x j (t - τ) - x i (t - σ))) t

/-- Definitional unfolding of `IsFirstOrderDelaySol`. -/
theorem isFirstOrderDelaySol_def (N : ℕ) (ψ : ℝ → ℝ) (σ τ : ℝ) (x0 x : Fin N → ℝ → E) :
    IsFirstOrderDelaySol N ψ σ τ x0 x =
      (0 ≤ σ ∧ σ ≤ τ ∧
      (∀ i, ContinuousOn (x0 i) (Set.Icc (-τ) 0)) ∧
      (∀ i, ContinuousOn (x i) (Set.Ici (-τ))) ∧
      (∀ i, ∀ t ∈ Set.Icc (-τ) 0, x i t = x0 i t) ∧
      ∀ i, ∀ t > 0, HasDerivAt (x i)
        (∑ j ∈ Finset.univ.erase i,
          commRate N ψ x σ τ i j t • (x j (t - τ) - x i (t - σ))) t) := by
  rfl

/-- Characterization of `IsFirstOrderDelaySol`. -/
@[simp]
theorem isFirstOrderDelaySol_iff (N : ℕ) (ψ : ℝ → ℝ) (σ τ : ℝ) (x0 x : Fin N → ℝ → E) :
    IsFirstOrderDelaySol N ψ σ τ x0 x ↔
      0 ≤ σ ∧ σ ≤ τ ∧
      (∀ i, ContinuousOn (x0 i) (Set.Icc (-τ) 0)) ∧
      (∀ i, ContinuousOn (x i) (Set.Ici (-τ))) ∧
      (∀ i, ∀ t ∈ Set.Icc (-τ) 0, x i t = x0 i t) ∧
      ∀ i, ∀ t > 0, HasDerivAt (x i)
        (∑ j ∈ Finset.univ.erase i,
          commRate N ψ x σ τ i j t • (x j (t - τ) - x i (t - σ))) t := by
  rfl

theorem IsFirstOrderDelaySol.sigma_nonneg {N : ℕ} {ψ : ℝ → ℝ} {σ τ : ℝ}
    {x0 x : Fin N → ℝ → E} (hx : IsFirstOrderDelaySol N ψ σ τ x0 x) : 0 ≤ σ := hx.1

theorem IsFirstOrderDelaySol.sigma_le_tau {N : ℕ} {ψ : ℝ → ℝ} {σ τ : ℝ}
    {x0 x : Fin N → ℝ → E} (hx : IsFirstOrderDelaySol N ψ σ τ x0 x) : σ ≤ τ := hx.2.1

theorem IsFirstOrderDelaySol.continuousOn_init {N : ℕ} {ψ : ℝ → ℝ} {σ τ : ℝ}
    {x0 x : Fin N → ℝ → E} (hx : IsFirstOrderDelaySol N ψ σ τ x0 x) (i : Fin N) :
    ContinuousOn (x0 i) (Set.Icc (-τ) 0) := hx.2.2.1 i

theorem IsFirstOrderDelaySol.continuousOn_traj {N : ℕ} {ψ : ℝ → ℝ} {σ τ : ℝ}
    {x0 x : Fin N → ℝ → E} (hx : IsFirstOrderDelaySol N ψ σ τ x0 x) (i : Fin N) :
    ContinuousOn (x i) (Set.Ici (-τ)) := hx.2.2.2.1 i

theorem IsFirstOrderDelaySol.eqOn_init {N : ℕ} {ψ : ℝ → ℝ} {σ τ : ℝ}
    {x0 x : Fin N → ℝ → E} (hx : IsFirstOrderDelaySol N ψ σ τ x0 x) (i : Fin N)
    {t : ℝ} (ht : t ∈ Set.Icc (-τ) 0) : x i t = x0 i t := hx.2.2.2.2.1 i t ht

theorem IsFirstOrderDelaySol.hasDerivAt {N : ℕ} {ψ : ℝ → ℝ} {σ τ : ℝ}
    {x0 x : Fin N → ℝ → E} (hx : IsFirstOrderDelaySol N ψ σ τ x0 x) (i : Fin N)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (x i) (∑ j ∈ Finset.univ.erase i,
      commRate N ψ x σ τ i j t • (x j (t - τ) - x i (t - σ))) t :=
  hx.2.2.2.2.2 i t ht

/-- Global solution of the second-order delayed Cucker--Smale system
`\eqref{CS1}`--`\eqref{CS:incomp}` with compatible initial position and velocity trajectories
`x0`, `v0` on `[-τ, 0]`. -/
def IsSecondOrderDelaySol (N : ℕ) (ψ : ℝ → ℝ) (σ τ : ℝ)
    (x0 v0 x v : Fin N → ℝ → E) : Prop :=
  0 ≤ σ ∧ σ ≤ τ ∧
  (∀ i, ContinuousOn (x0 i) (Set.Icc (-τ) 0)) ∧
  (∀ i, ContinuousOn (v0 i) (Set.Icc (-τ) 0)) ∧
  (∀ i, ∀ t ∈ Set.Icc (-τ) 0, HasDerivWithinAt (x0 i) (v0 i t) (Set.Icc (-τ) 0) t) ∧
  (∀ i, ContinuousOn (x i) (Set.Ici (-τ))) ∧
  (∀ i, ContinuousOn (v i) (Set.Ici (-τ))) ∧
  (∀ i, ∀ t ∈ Set.Icc (-τ) 0, x i t = x0 i t ∧ v i t = v0 i t) ∧
  (∀ i, ∀ t > 0, HasDerivAt (x i) (v i t) t) ∧
  ∀ i, ∀ t > 0, HasDerivAt (v i)
    (∑ j ∈ Finset.univ.erase i,
      commRate N ψ x σ τ i j t • (v j (t - τ) - v i (t - σ))) t

/-- Definitional unfolding of `IsSecondOrderDelaySol`. -/
theorem isSecondOrderDelaySol_def (N : ℕ) (ψ : ℝ → ℝ) (σ τ : ℝ)
    (x0 v0 x v : Fin N → ℝ → E) :
    IsSecondOrderDelaySol N ψ σ τ x0 v0 x v =
      (0 ≤ σ ∧ σ ≤ τ ∧
      (∀ i, ContinuousOn (x0 i) (Set.Icc (-τ) 0)) ∧
      (∀ i, ContinuousOn (v0 i) (Set.Icc (-τ) 0)) ∧
      (∀ i, ∀ t ∈ Set.Icc (-τ) 0, HasDerivWithinAt (x0 i) (v0 i t) (Set.Icc (-τ) 0) t) ∧
      (∀ i, ContinuousOn (x i) (Set.Ici (-τ))) ∧
      (∀ i, ContinuousOn (v i) (Set.Ici (-τ))) ∧
      (∀ i, ∀ t ∈ Set.Icc (-τ) 0, x i t = x0 i t ∧ v i t = v0 i t) ∧
      (∀ i, ∀ t > 0, HasDerivAt (x i) (v i t) t) ∧
      ∀ i, ∀ t > 0, HasDerivAt (v i)
        (∑ j ∈ Finset.univ.erase i,
          commRate N ψ x σ τ i j t • (v j (t - τ) - v i (t - σ))) t) := by
  rfl

/-- Characterization of `IsSecondOrderDelaySol`. -/
@[simp]
theorem isSecondOrderDelaySol_iff (N : ℕ) (ψ : ℝ → ℝ) (σ τ : ℝ)
    (x0 v0 x v : Fin N → ℝ → E) :
    IsSecondOrderDelaySol N ψ σ τ x0 v0 x v ↔
      0 ≤ σ ∧ σ ≤ τ ∧
      (∀ i, ContinuousOn (x0 i) (Set.Icc (-τ) 0)) ∧
      (∀ i, ContinuousOn (v0 i) (Set.Icc (-τ) 0)) ∧
      (∀ i, ∀ t ∈ Set.Icc (-τ) 0, HasDerivWithinAt (x0 i) (v0 i t) (Set.Icc (-τ) 0) t) ∧
      (∀ i, ContinuousOn (x i) (Set.Ici (-τ))) ∧
      (∀ i, ContinuousOn (v i) (Set.Ici (-τ))) ∧
      (∀ i, ∀ t ∈ Set.Icc (-τ) 0, x i t = x0 i t ∧ v i t = v0 i t) ∧
      (∀ i, ∀ t > 0, HasDerivAt (x i) (v i t) t) ∧
      ∀ i, ∀ t > 0, HasDerivAt (v i)
        (∑ j ∈ Finset.univ.erase i,
          commRate N ψ x σ τ i j t • (v j (t - τ) - v i (t - σ))) t := by
  rfl

theorem IsSecondOrderDelaySol.sigma_nonneg {N : ℕ} {ψ : ℝ → ℝ} {σ τ : ℝ}
    {x0 v0 x v : Fin N → ℝ → E} (hcs : IsSecondOrderDelaySol N ψ σ τ x0 v0 x v) :
    0 ≤ σ := hcs.1

theorem IsSecondOrderDelaySol.sigma_le_tau {N : ℕ} {ψ : ℝ → ℝ} {σ τ : ℝ}
    {x0 v0 x v : Fin N → ℝ → E} (hcs : IsSecondOrderDelaySol N ψ σ τ x0 v0 x v) :
    σ ≤ τ := hcs.2.1

theorem IsSecondOrderDelaySol.continuousOn_pos_init {N : ℕ} {ψ : ℝ → ℝ} {σ τ : ℝ}
    {x0 v0 x v : Fin N → ℝ → E} (hcs : IsSecondOrderDelaySol N ψ σ τ x0 v0 x v) (i : Fin N) :
    ContinuousOn (x0 i) (Set.Icc (-τ) 0) := hcs.2.2.1 i

theorem IsSecondOrderDelaySol.continuousOn_vel_init {N : ℕ} {ψ : ℝ → ℝ} {σ τ : ℝ}
    {x0 v0 x v : Fin N → ℝ → E} (hcs : IsSecondOrderDelaySol N ψ σ τ x0 v0 x v) (i : Fin N) :
    ContinuousOn (v0 i) (Set.Icc (-τ) 0) := hcs.2.2.2.1 i

theorem IsSecondOrderDelaySol.hasDerivWithinAt_init {N : ℕ} {ψ : ℝ → ℝ} {σ τ : ℝ}
    {x0 v0 x v : Fin N → ℝ → E} (hcs : IsSecondOrderDelaySol N ψ σ τ x0 v0 x v) (i : Fin N)
    {t : ℝ} (ht : t ∈ Set.Icc (-τ) 0) :
    HasDerivWithinAt (x0 i) (v0 i t) (Set.Icc (-τ) 0) t := hcs.2.2.2.2.1 i t ht

theorem IsSecondOrderDelaySol.continuousOn_pos {N : ℕ} {ψ : ℝ → ℝ} {σ τ : ℝ}
    {x0 v0 x v : Fin N → ℝ → E} (hcs : IsSecondOrderDelaySol N ψ σ τ x0 v0 x v) (i : Fin N) :
    ContinuousOn (x i) (Set.Ici (-τ)) := hcs.2.2.2.2.2.1 i

theorem IsSecondOrderDelaySol.continuousOn_vel {N : ℕ} {ψ : ℝ → ℝ} {σ τ : ℝ}
    {x0 v0 x v : Fin N → ℝ → E} (hcs : IsSecondOrderDelaySol N ψ σ τ x0 v0 x v) (i : Fin N) :
    ContinuousOn (v i) (Set.Ici (-τ)) := hcs.2.2.2.2.2.2.1 i

theorem IsSecondOrderDelaySol.eqOn_init {N : ℕ} {ψ : ℝ → ℝ} {σ τ : ℝ}
    {x0 v0 x v : Fin N → ℝ → E} (hcs : IsSecondOrderDelaySol N ψ σ τ x0 v0 x v) (i : Fin N)
    {t : ℝ} (ht : t ∈ Set.Icc (-τ) 0) : x i t = x0 i t ∧ v i t = v0 i t :=
  hcs.2.2.2.2.2.2.2.1 i t ht

theorem IsSecondOrderDelaySol.hasDerivAt_pos {N : ℕ} {ψ : ℝ → ℝ} {σ τ : ℝ}
    {x0 v0 x v : Fin N → ℝ → E} (hcs : IsSecondOrderDelaySol N ψ σ τ x0 v0 x v) (i : Fin N)
    {t : ℝ} (ht : 0 < t) : HasDerivAt (x i) (v i t) t := hcs.2.2.2.2.2.2.2.2.1 i t ht

theorem IsSecondOrderDelaySol.hasDerivAt_vel {N : ℕ} {ψ : ℝ → ℝ} {σ τ : ℝ}
    {x0 v0 x v : Fin N → ℝ → E} (hcs : IsSecondOrderDelaySol N ψ σ τ x0 v0 x v) (i : Fin N)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (v i) (∑ j ∈ Finset.univ.erase i,
      commRate N ψ x σ τ i j t • (v j (t - τ) - v i (t - σ))) t :=
  hcs.2.2.2.2.2.2.2.2.2 i t ht

/-- Every `IsFirstOrderDelaySol` induces an `IsDelayedInteractionSol` on `x`. -/
theorem IsFirstOrderDelaySol.toDelayedInteractionSol {N : ℕ} (hN : 2 ≤ N) {ψ : ℝ → ℝ}
    (hψ : IsInfluenceFn ψ) {σ τ : ℝ} {x0 x : Fin N → ℝ → E}
    (hx : IsFirstOrderDelaySol N ψ σ τ x0 x) :
    IsDelayedInteractionSol N (commRate N ψ x σ τ) σ τ x
      (fun i t ↦ ∑ j ∈ Finset.univ.erase i,
        commRate N ψ x σ τ i j t • (x j (t - τ) - x i (t - σ))) := by
  rcases hx with ⟨hσ, hστ, _, hx_cont, _, hx_deriv⟩
  have ha_cont : ∀ i j, ContinuousOn (commRate N ψ x σ τ i j) (Set.Ici 0) := by
    intro i j
    refine continuousOn_const.mul (hψ.continuousOn.comp ?_ fun t _ ↦ norm_nonneg _)
    refine ((hx_cont i).comp (continuousOn_id.sub continuousOn_const) fun t ht ↦ ?_).sub
      ((hx_cont j).comp (continuousOn_id.sub continuousOn_const) fun t ht ↦ ?_) |>.norm
    · exact show -τ ≤ t - σ by linarith [show 0 ≤ t from ht]
    · exact show -τ ≤ t - τ by linarith [show 0 ≤ t from ht]
  refine ⟨hσ, hστ, hx_cont, ?_, ?_, hx_deriv, fun _ _ _ ↦ rfl⟩
  · intro i
    refine continuousOn_sum_finset _ _ _ fun j _ ↦ (ha_cont i j).smul ?_
    refine ((hx_cont j).comp (continuousOn_id.sub continuousOn_const) fun t ht ↦ ?_).sub
      ((hx_cont i).comp (continuousOn_id.sub continuousOn_const) fun t ht ↦ ?_)
    · exact show -τ ≤ t - τ by linarith [show 0 ≤ t from ht]
    · exact show -τ ≤ t - σ by linarith [show 0 ≤ t from ht]
  · intro i j t _
    exact ⟨(commRate_pos hN hψ x σ τ i j t).le, commRate_le_inv hN hψ x σ τ i j t⟩

/-- Every `IsSecondOrderDelaySol` induces an `IsDelayedInteractionSol` on the velocity `v`. -/
theorem IsSecondOrderDelaySol.toDelayedInteractionSol {N : ℕ} (hN : 2 ≤ N) {ψ : ℝ → ℝ}
    (hψ : IsInfluenceFn ψ) {σ τ : ℝ} {x0 v0 x v : Fin N → ℝ → E}
    (hcs : IsSecondOrderDelaySol N ψ σ τ x0 v0 x v) :
    IsDelayedInteractionSol N (commRate N ψ x σ τ) σ τ v
      (fun i t ↦ ∑ j ∈ Finset.univ.erase i,
        commRate N ψ x σ τ i j t • (v j (t - τ) - v i (t - σ))) := by
  rcases hcs with ⟨hσ, hστ, _, _, _, hx_cont, hv_cont, _, _, hv_deriv⟩
  have ha_cont : ∀ i j, ContinuousOn (commRate N ψ x σ τ i j) (Set.Ici 0) := by
    intro i j
    refine continuousOn_const.mul (hψ.continuousOn.comp ?_ fun t _ ↦ norm_nonneg _)
    refine ((hx_cont i).comp (continuousOn_id.sub continuousOn_const) fun t ht ↦ ?_).sub
      ((hx_cont j).comp (continuousOn_id.sub continuousOn_const) fun t ht ↦ ?_) |>.norm
    · exact show -τ ≤ t - σ by linarith [show 0 ≤ t from ht]
    · exact show -τ ≤ t - τ by linarith [show 0 ≤ t from ht]
  refine ⟨hσ, hστ, hv_cont, ?_, ?_, hv_deriv, fun _ _ _ ↦ rfl⟩
  · intro i
    refine continuousOn_sum_finset _ _ _ fun j _ ↦ (ha_cont i j).smul ?_
    refine ((hv_cont j).comp (continuousOn_id.sub continuousOn_const) fun t ht ↦ ?_).sub
      ((hv_cont i).comp (continuousOn_id.sub continuousOn_const) fun t ht ↦ ?_)
    · exact show -τ ≤ t - τ by linarith [show 0 ≤ t from ht]
    · exact show -τ ≤ t - σ by linarith [show 0 ≤ t from ht]
  · intro i j t _
    exact ⟨(commRate_pos hN hψ x σ τ i j t).le, commRate_le_inv hN hψ x σ τ i j t⟩

end Solutions

/-! ### 3. Comparison Sequences and Lyapunov--Krasovskii Functional -/

section SequencesAndLyapunov

/-- Comparison sequence $Z^k_\sigma$ (`\eqref{def:ZK}`, `\eqref{recc:ZK}`), defined recursively via
$Z^0_\sigma = 1$, $Z^1_\sigma = 2(1+\sigma)$, and
$Z^{k+2}_\sigma = (1+\sigma)(2 Z^{k+1}_\sigma - Z^k_\sigma)$. -/
def ZSeq (σ : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 2 * (1 + σ)
  | k + 2 => (1 + σ) * (2 * ZSeq σ (k + 1) - ZSeq σ k)

@[simp] theorem ZSeq_zero (σ : ℝ) : ZSeq σ 0 = 1 := by rfl
@[simp] theorem ZSeq_one (σ : ℝ) : ZSeq σ 1 = 2 * (1 + σ) := by rfl
theorem ZSeq_succ_succ (σ : ℝ) (k : ℕ) :
    ZSeq σ (k + 2) = (1 + σ) * (2 * ZSeq σ (k + 1) - ZSeq σ k) := by rfl

/-- Constant $\mathcal{Z}^K_\sigma := Z^K_\sigma + Z^{K-1}_\sigma \beta (1 - (1 + 2\tau)e^{-2\tau})$
(`\eqref{def:Z}`). -/
noncomputable def calZSeq (σ β τ : ℝ) (K : ℕ) : ℝ :=
  ZSeq σ K + ZSeq σ (K - 1) * β * (1 - (1 + 2 * τ) * Real.exp (-2 * τ))

/-- Definitional unfolding of `calZSeq`. -/
theorem calZSeq_def (σ β τ : ℝ) (K : ℕ) :
    calZSeq σ β τ K =
      ZSeq σ K + ZSeq σ (K - 1) * β * (1 - (1 + 2 * τ) * Real.exp (-2 * τ)) := by
  rfl

/-- Constant $\mathcal{W}^K_\sigma := Z^K_\sigma - (1 + \sigma)(Z^{K-1}_\sigma + 1)$
(`\eqref{def:W}`). -/
def calWSeq (σ : ℝ) (K : ℕ) : ℝ :=
  ZSeq σ K - (1 + σ) * (ZSeq σ (K - 1) + 1)

/-- Definitional unfolding of `calWSeq`. -/
theorem calWSeq_def (σ : ℝ) (K : ℕ) :
    calWSeq σ K = ZSeq σ K - (1 + σ) * (ZSeq σ (K - 1) + 1) := by
  rfl

/-- Maximum speed $\max_{i \in [N]} \|\dot{z}_i(t)\|$ across agents at time $t$. -/
noncomputable def maxDerivNorm {N : ℕ} [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (z : Fin N → ℝ → E) (t : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖deriv (z i) t‖

/-- Definitional unfolding of `maxDerivNorm`. -/
theorem maxDerivNorm_def {N : ℕ} [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (z : Fin N → ℝ → E) (t : ℝ) :
    maxDerivNorm z t = Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖deriv (z i) t‖ := by
  rfl

/-- Nonnegativity of `maxDerivNorm`. -/
theorem maxDerivNorm_nonneg {N : ℕ} [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (z : Fin N → ℝ → E) (t : ℝ) :
    0 ≤ maxDerivNorm z t :=
  (norm_nonneg _).trans (Finset.le_sup' (fun i ↦ ‖deriv (z i) t‖) (Finset.mem_univ 0))

/-- Individual derivative norm is bounded by `maxDerivNorm`. -/
theorem norm_deriv_le_maxDerivNorm {N : ℕ} [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (z : Fin N → ℝ → E) (i : Fin N) (t : ℝ) :
    ‖deriv (z i) t‖ ≤ maxDerivNorm z t :=
  Finset.le_sup' (fun j ↦ ‖deriv (z j) t‖) (Finset.mem_univ i)

/-- Lyapunov--Krasovskii functional
$F(t) := d_z(t) + \beta \int_{[t-2\tau]^+}^t e^{-(t-s)} \int_s^t
\max_{i\in[N]} \|\dot{z}_i(r)\|\,dr\,ds$ (`\eqref{def:F}`, `\eqref{def:G}`). -/
noncomputable def lkFunctional {N : ℕ} [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (z : Fin N → ℝ → E) (β τ t : ℝ) : ℝ :=
  Dynamics.configDiam z t +
    β * ∫ s in max 0 (t - 2 * τ)..t,
      Real.exp (-(t - s)) * ∫ r in s..t, maxDerivNorm z r

/-- Definitional unfolding of `lkFunctional`. -/
theorem lkFunctional_def {N : ℕ} [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (z : Fin N → ℝ → E) (β τ t : ℝ) :
    lkFunctional z β τ t =
      Dynamics.configDiam z t +
        β * ∫ s in max 0 (t - 2 * τ)..t,
          Real.exp (-(t - s)) * ∫ r in s..t, maxDerivNorm z r := by
  rfl

end SequencesAndLyapunov

end Papers.arxiv_2604_18848
