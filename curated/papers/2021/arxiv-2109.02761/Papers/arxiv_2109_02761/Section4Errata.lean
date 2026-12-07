module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahani Pathiraja, Wilhelm Stannat,
   "Analysis of the feedback particle filter with diffusion map based approximation of the
   gain", arXiv:2109.02761, https://arxiv.org/abs/2109.02761, DOI:
   https://doi.org/10.3934/fods.2021023. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02761.Defs
public import Papers.arxiv_2109_02761.AnalyticEstimates
public import Mathlib.Basic.NNReal.Basic

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Section 4 and Stationary Distribution Counterexamples (`arXiv:2109.02761v1`)

This module formalizes compiling counterexamples and structural obstructions on genuine
particle configurations in `EuclideanSpace ℝ (Fin d)` clarifying five technical points in
`arXiv:2109.02761v1`:

1. **Stationary distribution formula (Section 1.1, eq. (2.11)/(2.12))**: the unadjusted formula
   `paperStatDist ε X i = s_ε^i / ∑ j, s_ε^j` fails detailed balance whenever empirical degrees
   differ, and is not invariant for `N = 3`, `ε = 1`, `X = (0, 0, e₀)` (whereas `statDist ε X`
   with the extra factor `(empDegree ε X i)^(-1/2)` is reversible and invariant).
2. **Universal scaling obstruction for `τ_δ^N` (Section 4, Assumption 4.1)**: because
   `∑ i, s_ε^i = ∑ k, √(d_ε^k) ≤ N √N`, every particle configuration satisfies
   `∃ i, s_ε^i / N ≤ N^(-1/2)`, so the condition `∀ i, s_ε^i ≥ δ N` is unsatisfiable whenever
   `N > 1 / δ²` and `paperStoppingTime ε δ X = 0` for all trajectories.
3. **Counterexample to Lemma 4.2 (`lem:lipT`) at `(N = 2, δ = 1/2)`**: even where `s_ε^i ≥ δ N`
   is satisfied (`N = 2`, `δ = 1/2`), `|T_{00} - T̄_{00}|` remains bounded away from zero as
   `ε → 0⁺` for `X = (0, 0)` and `Xbar = (0, √ε e₀)`, exceeding any `C ε (...)` upper bound.
4. **Two-cluster obstruction under rescaled `s_ε^i / √N ≥ δ`**: for `N = 2m` particles split into
   two clusters separated by `R ≥ 1`, `s_1^i / √N ≥ 1/2` holds uniformly in `R`, while both the
   discrete Poisson potential oscillation and empirical gain grow without bound as `R → ∞`.
5. **Appendix D matrix-power series divergence**: for `X = (0, 0, e₀)` and `Xbar = (0, 0, 0)`,
   `∑ m, |T^n_{0m} - T̄^n_{0m}|` converges to `∑ m, |statDist 1 X m - 1/3| > 0`, so the series
   `∑_n ‖T^n_{k·} - T̄^n_{k·}‖₁` does not summably converge.

All results in this file are proved under standard Lean axioms.
-/

open Filter Topology
open scoped BigOperators NNReal

namespace Papers.arxiv_2109_02761

public section
noncomputable section

variable {d N : ℕ}

/-! ### 1. Stationary Distribution Formula Discrepancy (Section 1.1) -/

/-- Unadjusted stationary distribution formula `s_ε^i / ∑ j, s_ε^j` appearing in Section 1.1. -/
def paperStatDist (ε : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) : ℝ :=
  sEps ε X i / ∑ j : Fin N, sEps ε X j

theorem paperStatDist_def (ε : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    paperStatDist ε X = fun i ↦ sEps ε X i / ∑ j : Fin N, sEps ε X j := by rfl

@[simp] theorem paperStatDist_apply (ε : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    paperStatDist ε X i = sEps ε X i / ∑ j : Fin N, sEps ε X j := by rfl

/-- `paperStatDist` satisfies detailed balance between `i` and `j` iff
`empDegree ε X i = empDegree ε X j`. -/
theorem paperStatDist_detailed_balance_iff (ε : ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    paperStatDist ε X i * markovMat ε X i j = paperStatDist ε X j * markovMat ε X j i ↔
      empDegree ε X i = empDegree ε X j := by
  have hS_pos : 0 < ∑ m : Fin N, sEps ε X m :=
    lt_of_lt_of_le (sEps_pos ε X i)
      (Finset.single_le_sum (fun m _ ↦ (sEps_pos ε X m).le) (Finset.mem_univ i))
  have hsi := (sEps_pos ε X i).ne'
  have hsj := (sEps_pos ε X j).ne'
  have hdi := Real.sqrt_pos.mpr (empDegree_pos ε X i)
  have hdj := Real.sqrt_pos.mpr (empDegree_pos ε X j)
  have hg_ne := (gaussKernel_pos ε (X i) (X j)).ne'
  rw [paperStatDist_apply, paperStatDist_apply, markovMat_apply, markovMat_apply,
    qTilde_apply, qTilde_apply, gaussKernel_symm ε (X j) (X i)]
  have h_eq : (sEps ε X i / ∑ m : Fin N, sEps ε X m) *
        (gaussKernel ε (X i) (X j) / Real.sqrt (empDegree ε X j) / sEps ε X i) =
      (sEps ε X j / ∑ m : Fin N, sEps ε X m) *
        (gaussKernel ε (X i) (X j) / Real.sqrt (empDegree ε X i) / sEps ε X j) ↔
      Real.sqrt (empDegree ε X i) = Real.sqrt (empDegree ε X j) := by
    have hsimp1 : (sEps ε X i / ∑ m : Fin N, sEps ε X m) *
          (gaussKernel ε (X i) (X j) / Real.sqrt (empDegree ε X j) / sEps ε X i) =
        gaussKernel ε (X i) (X j) /
          ((∑ m : Fin N, sEps ε X m) * Real.sqrt (empDegree ε X j)) := by
      field_simp [hS_pos.ne', hsi, hdj.ne']
    have hsimp2 : (sEps ε X j / ∑ m : Fin N, sEps ε X m) *
          (gaussKernel ε (X i) (X j) / Real.sqrt (empDegree ε X i) / sEps ε X j) =
        gaussKernel ε (X i) (X j) /
          ((∑ m : Fin N, sEps ε X m) * Real.sqrt (empDegree ε X i)) := by
      field_simp [hS_pos.ne', hsj, hdi.ne']
    rw [hsimp1, hsimp2, div_eq_div_iff (mul_ne_zero hS_pos.ne' hdj.ne')
      (mul_ne_zero hS_pos.ne' hdi.ne'), mul_right_inj' hg_ne, mul_right_inj' hS_pos.ne', eq_comm]
  exact h_eq.trans (Real.sqrt_inj (empDegree_pos ε X i).le (empDegree_pos ε X j).le)

/-- Whenever two particles have distinct empirical degrees, `paperStatDist` fails detailed
balance. -/
theorem paperStatDist_not_detailed_balance_of_empDegree_ne (ε : ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {i j : Fin N}
    (hne : empDegree ε X i ≠ empDegree ε X j) :
    paperStatDist ε X i * markovMat ε X i j ≠ paperStatDist ε X j * markovMat ε X j i :=
  mt (paperStatDist_detailed_balance_iff ε X i j).mp hne

/-- First standard basis vector `e₀` in `EuclideanSpace ℝ (Fin d)` for `0 < d`. -/
def unitVec0 (d : ℕ) (hd : 0 < d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)

theorem unitVec0_def (d : ℕ) (hd : 0 < d) :
    unitVec0 d hd = EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) := by rfl

@[simp] theorem unitVec0_apply (d : ℕ) (hd : 0 < d) (i : Fin d) :
    unitVec0 d hd i = if i = ⟨0, hd⟩ then 1 else 0 := by
  simp [unitVec0, PiLp.single_apply]

private lemma norm_unitVec0 {d : ℕ} (hd : 0 < d) : ‖unitVec0 d hd‖ = 1 := by
  simp [unitVec0]

private lemma gaussKernel_unitVec0_zero (ε : ℝ) {d : ℕ} (hd : 0 < d) :
    gaussKernel ε (unitVec0 d hd) 0 = Real.exp (-(1 / (4 * ε))) := by
  rw [gaussKernel_apply, sub_zero, norm_unitVec0 hd, one_pow, mul_one]

private lemma gaussKernel_zero_unitVec0 (ε : ℝ) {d : ℕ} (hd : 0 < d) :
    gaussKernel ε 0 (unitVec0 d hd) = Real.exp (-(1 / (4 * ε))) := by
  rw [gaussKernel_symm, gaussKernel_unitVec0_zero ε hd]

private def X3 (d : ℕ) (hd : 0 < d) : Fin 3 → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | 1 => 0
  | 2 => unitVec0 d hd

private lemma empDegree_X3_0 (ε : ℝ) {d : ℕ} (hd : 0 < d) :
    empDegree ε (X3 d hd) 0 = 2 + Real.exp (-(1 / (4 * ε))) := by
  rw [empDegree_apply, Fin.sum_univ_three]
  simp only [X3, gaussKernel_self, gaussKernel_zero_unitVec0]
  ring

private lemma empDegree_X3_1 (ε : ℝ) {d : ℕ} (hd : 0 < d) :
    empDegree ε (X3 d hd) 1 = 2 + Real.exp (-(1 / (4 * ε))) := by
  rw [empDegree_apply, Fin.sum_univ_three]
  simp only [X3, gaussKernel_self, gaussKernel_zero_unitVec0]
  ring

private lemma empDegree_X3_2 (ε : ℝ) {d : ℕ} (hd : 0 < d) :
    empDegree ε (X3 d hd) 2 = 1 + 2 * Real.exp (-(1 / (4 * ε))) := by
  rw [empDegree_apply, Fin.sum_univ_three]
  simp only [X3, gaussKernel_self, gaussKernel_unitVec0_zero]
  ring

/-- Counterexample for the unadjusted stationary distribution formula on `N = 3`, `d = 1`, `ε = 1`:
for `X = (0, 0, e₀)`, `paperStatDist 1 X` is not left-invariant under `markovMat 1 X`. -/
theorem counterexample_paperStatDist_not_stationary :
    ∃ X : Fin 3 → EuclideanSpace ℝ (Fin 1),
      ∃ j : Fin 3, ∑ i : Fin 3, paperStatDist 1 X i * markovMat 1 X i j ≠ paperStatDist 1 X j := by
  let X := X3 1 Nat.one_pos
  refine ⟨X, 2, ?_⟩
  let a : ℝ := Real.exp (-(1 / (4 : ℝ)))
  have ha_pos : 0 < a := Real.exp_pos _
  have ha_lt : a < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hd0 : empDegree 1 X 0 = 2 + a := by simpa [X, a] using empDegree_X3_0 1 Nat.one_pos
  have hd1 : empDegree 1 X 1 = 2 + a := by simpa [X, a] using empDegree_X3_1 1 Nat.one_pos
  have hd2 : empDegree 1 X 2 = 1 + 2 * a := by simpa [X, a] using empDegree_X3_2 1 Nat.one_pos
  have hq02 : qTilde 1 X 0 2 = a / Real.sqrt (1 + 2 * a) := by
    rw [qTilde_apply, hd2]; simp only [X, X3, gaussKernel_zero_unitVec0, mul_one]; rfl
  have hq12 : qTilde 1 X 1 2 = a / Real.sqrt (1 + 2 * a) := by
    rw [qTilde_apply, hd2]; simp only [X, X3, gaussKernel_zero_unitVec0, mul_one]; rfl
  have hq20 : qTilde 1 X 2 0 = a / Real.sqrt (2 + a) := by
    rw [qTilde_apply, hd0]; simp only [X, X3, gaussKernel_unitVec0_zero, mul_one]; rfl
  have hq21 : qTilde 1 X 2 1 = a / Real.sqrt (2 + a) := by
    rw [qTilde_apply, hd1]; simp only [X, X3, gaussKernel_unitVec0_zero, mul_one]; rfl
  have hq22 : qTilde 1 X 2 2 = 1 / Real.sqrt (1 + 2 * a) := by
    rw [qTilde_apply, hd2]; simp [X, X3]
  have hs0 : sEps 1 X 0 = 2 / Real.sqrt (2 + a) + a / Real.sqrt (1 + 2 * a) := by
    rw [sEps_apply, Fin.sum_univ_three, qTilde_apply, qTilde_apply, hd0, hd1, hq02]
    simp only [X, X3, gaussKernel_self]; ring
  have hs1 : sEps 1 X 1 = sEps 1 X 0 := by
    rw [sEps_apply, Fin.sum_univ_three, qTilde_apply, qTilde_apply, hd0, hd1, hq12, hs0]
    simp only [X, X3, gaussKernel_self]; ring
  have hs2 : sEps 1 X 2 = 2 * a / Real.sqrt (2 + a) + 1 / Real.sqrt (1 + 2 * a) := by
    rw [sEps_apply, Fin.sum_univ_three, hq20, hq21, hq22]; ring
  have hS_pos : 0 < ∑ j : Fin 3, sEps 1 X j :=
    lt_of_lt_of_le (sEps_pos 1 X 0)
      (Finset.single_le_sum (fun j _ ↦ (sEps_pos 1 X j).le) (Finset.mem_univ 0))
  have hs0_ne : sEps 1 X 0 ≠ 0 := (sEps_pos 1 X 0).ne'
  have hs2_ne : sEps 1 X 2 ≠ 0 := (sEps_pos 1 X 2).ne'
  have hLHS : ∑ i : Fin 3, paperStatDist 1 X i * markovMat 1 X i 2 =
      (2 * qTilde 1 X 0 2 + qTilde 1 X 2 2) / ∑ j : Fin 3, sEps 1 X j := by
    rw [Fin.sum_univ_three]
    simp only [paperStatDist_apply, markovMat_apply]
    have hm0 : (sEps 1 X 0 / ∑ j : Fin 3, sEps 1 X j) * (qTilde 1 X 0 2 / sEps 1 X 0) =
        qTilde 1 X 0 2 / ∑ j : Fin 3, sEps 1 X j := by field_simp [hS_pos.ne', hs0_ne]
    have hm1 : (sEps 1 X 1 / ∑ j : Fin 3, sEps 1 X j) * (qTilde 1 X 1 2 / sEps 1 X 1) =
        qTilde 1 X 0 2 / ∑ j : Fin 3, sEps 1 X j := by
      rw [hs1, hq12, ← hq02]; field_simp [hS_pos.ne', hs0_ne]
    have hm2 : (sEps 1 X 2 / ∑ j : Fin 3, sEps 1 X j) * (qTilde 1 X 2 2 / sEps 1 X 2) =
        qTilde 1 X 2 2 / ∑ j : Fin 3, sEps 1 X j := by field_simp [hS_pos.ne', hs2_ne]
    rw [hm0, hm1, hm2]; ring
  rw [hLHS, paperStatDist_apply, ne_eq, div_eq_div_iff hS_pos.ne' hS_pos.ne',
    mul_left_inj' hS_pos.ne', hq02, hq22, hs2]
  have hlt_rad : 1 + 2 * a < 2 + a := by linarith
  have hlt_sqrt : Real.sqrt (1 + 2 * a) < Real.sqrt (2 + a) :=
    Real.sqrt_lt_sqrt (by positivity) hlt_rad
  have h12a_pos : 0 < Real.sqrt (1 + 2 * a) := Real.sqrt_pos.mpr (by positivity)
  have h2a_eq : 2 * (a / Real.sqrt (1 + 2 * a)) + 1 / Real.sqrt (1 + 2 * a) =
      (2 * a) / Real.sqrt (1 + 2 * a) + 1 / Real.sqrt (1 + 2 * a) := by ring
  rw [h2a_eq]
  have hdiff : 2 * a / Real.sqrt (2 + a) < 2 * a / Real.sqrt (1 + 2 * a) :=
    div_lt_div_of_pos_left (by positivity) h12a_pos hlt_sqrt
  linarith

/-! ### 2. Universal Scaling Obstruction for the Section 4 Stopping Time -/

/-- Exact degree-sum identity `∑ i, s_ε^i = ∑ k, √(empDegree ε X k)`. -/
theorem sum_sEps_eq_sum_sqrt_empDegree (ε : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin N, sEps ε X i = ∑ k : Fin N, Real.sqrt (empDegree ε X k) := by
  simp only [sEps_apply, qTilde_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_div]
  have hsum : ∑ i : Fin N, gaussKernel ε (X i) (X k) = empDegree ε X k := by
    rw [empDegree_apply]
    exact Finset.sum_congr rfl fun i _ ↦ gaussKernel_symm ε (X i) (X k)
  rw [hsum, Real.div_sqrt]

/-- Universal upper bound `∑ i, s_ε^i ≤ N √N` for every `0 ≤ ε` and every configuration `X`. -/
theorem sum_sEps_le_mul_sqrt {ε : ℝ} (hε : 0 ≤ ε) (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin N, sEps ε X i ≤ (N : ℝ) * Real.sqrt N := by
  rw [sum_sEps_eq_sum_sqrt_empDegree]
  calc ∑ k : Fin N, Real.sqrt (empDegree ε X k)
      ≤ ∑ _k : Fin N, Real.sqrt N :=
        Finset.sum_le_sum fun k _ ↦ Real.sqrt_le_sqrt (empDegree_le_card hε X k)
    _ = (N : ℝ) * Real.sqrt N := by simp

/-- For every `N > 0`, `ε ≥ 0`, and EVERY particle configuration `X`, there exists a particle
index `i` with `s_ε^i / N ≤ (√N)⁻¹`. -/
theorem exists_sEps_div_le_inv_sqrt {ε : ℝ} (hε : 0 ≤ ε) [NeZero N]
    (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∃ i : Fin N, sEps ε X i / (N : ℝ) ≤ (Real.sqrt N)⁻¹ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hsN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  by_contra h
  push Not at h
  have hsum_gt : (N : ℝ) * ((N : ℝ) * (Real.sqrt N)⁻¹) < ∑ i : Fin N, sEps ε X i := by
    have hpt : ∀ i : Fin N, (N : ℝ) * (Real.sqrt N)⁻¹ < sEps ε X i := fun i ↦
      (lt_div_iff₀ hN_pos).mp (h i) |>.trans_eq' (by ring)
    have hlt := Finset.sum_lt_sum (fun i _ ↦ (hpt i).le)
      ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩, Finset.mem_univ _, hpt _⟩
    simpa using hlt
  have hrhs : (N : ℝ) * ((N : ℝ) * (Real.sqrt N)⁻¹) = (N : ℝ) * Real.sqrt N := by
    field_simp [hsN_pos.ne']
    rw [Real.sq_sqrt hN_pos.le]
  have hle := sum_sEps_le_mul_sqrt hε X
  linarith

/-- Whenever `1 / δ² < N` and `0 < δ`, NO particle configuration `X` can satisfy
`∀ i, δ * N ≤ s_ε^i` for any `ε ≥ 0`. -/
theorem not_forall_sEps_ge_delta_mul_N {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε) [NeZero N]
    (hN : 1 / δ ^ 2 < (N : ℝ)) (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    ¬ (∀ i : Fin N, δ * (N : ℝ) ≤ sEps ε X i) := by
  intro hforall
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  obtain ⟨i, hi⟩ := exists_sEps_div_le_inv_sqrt hε X
  have h1 : δ ≤ sEps ε X i / (N : ℝ) := (le_div_iff₀ hN_pos).mpr (by linarith [hforall i])
  have h2 : δ ≤ (Real.sqrt N)⁻¹ := h1.trans hi
  have h3 : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have h4 : δ * Real.sqrt N ≤ 1 := by rwa [← one_div, le_div_iff₀ h3] at h2
  have h5 : δ ^ 2 * (N : ℝ) ≤ 1 := by
    have := pow_le_pow_left₀ (by positivity : 0 ≤ δ * Real.sqrt N) h4 2
    simpa [mul_pow, Real.sq_sqrt hN_pos.le] using this
  have h6 : 1 < δ ^ 2 * (N : ℝ) := (div_lt_iff₀' (sq_pos_of_pos hδ)).mp hN
  linarith

/-- Stopping time `τ_δ^N := inf {t ≥ 0 : ∃ i, s_ε^i(X_t) / N < δ}` on `WithTop ℝ≥0`, matching
Section 4 (lines 564–565). -/
def paperStoppingTime (ε δ : ℝ) (X : Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin d)) : WithTop ℝ≥0 :=
  sInf {t : WithTop ℝ≥0 |
    ∃ (t0 : ℝ≥0), t = t0 ∧ ∃ i : Fin N, sEps ε (fun k ↦ X k t0) i / (N : ℝ) < δ}

theorem paperStoppingTime_def (ε δ : ℝ) (X : Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin d)) :
    paperStoppingTime ε δ X =
      sInf {t : WithTop ℝ≥0 |
        ∃ (t0 : ℝ≥0), t = t0 ∧ ∃ i : Fin N, sEps ε (fun k ↦ X k t0) i / (N : ℝ) < δ} := by rfl

@[simp] theorem paperStoppingTime_apply (ε δ : ℝ) (X : Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin d)) :
    paperStoppingTime ε δ X =
      sInf {t : WithTop ℝ≥0 |
        ∃ (t0 : ℝ≥0), t = t0 ∧ ∃ i : Fin N, sEps ε (fun k ↦ X k t0) i / (N : ℝ) < δ} := by rfl

/-- For every `0 < δ`, `0 ≤ ε`, and `N > 1 / δ²`, the stopping time `paperStoppingTime ε δ X`
equals `0` identically for EVERY trajectory `X`. -/
theorem paperStoppingTime_eq_zero_of_gt_inv_sq {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε) [NeZero N]
    (hN : 1 / δ ^ 2 < (N : ℝ)) (X : Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin d)) :
    paperStoppingTime ε δ X = 0 := by
  have hnot := not_forall_sEps_ge_delta_mul_N hδ hε hN (fun k ↦ X k 0)
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hmem : (0 : WithTop ℝ≥0) ∈ {t : WithTop ℝ≥0 |
      ∃ (t0 : ℝ≥0), t = t0 ∧ ∃ i : Fin N, sEps ε (fun k ↦ X k t0) i / (N : ℝ) < δ} :=
    ⟨0, rfl, i, (div_lt_iff₀ hN_pos).mpr (by linarith)⟩
  rw [paperStoppingTime_apply]
  apply le_antisymm
  · exact sInf_le hmem
  · exact le_sInf fun b _ ↦ bot_le

/-! ### 3. Counterexample to Lemma 4.2 (`lem:lipT`) at `(N = 2, δ = 1/2)` -/

private def X2 (_ε : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 1)
  | 0 => 0
  | 1 => 0

private def Xbar2 (ε : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 1)
  | 0 => 0
  | 1 => Real.sqrt ε • unitVec0 1 Nat.one_pos

private lemma gaussKernel_Xbar2_01 {ε : ℝ} (hε : 0 < ε) :
    gaussKernel ε (Xbar2 ε 0) (Xbar2 ε 1) = Real.exp (-(1 / 4)) := by
  simp only [Xbar2, gaussKernel_apply, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), norm_unitVec0 Nat.one_pos, mul_one, Real.sq_sqrt hε.le]
  congr 1; field_simp [hε.ne']

/-- Counterexample to Lemma 4.2 (`eq:Tcontcond`, line 618) at non-vacuous `(N = 2, δ = 1/2)`:
both `X` and `Xbar` satisfy `∀ i, δ * 2 ≤ s_ε^i`, yet for every `C : ℝ`, there exists `ε > 0`
for which the asserted upper bound fails strictly. -/
theorem counterexample_lem_lipT :
    ∀ C : ℝ, ∃ ε > 0, ∃ X Xbar : Fin 2 → EuclideanSpace ℝ (Fin 1),
      (∀ i : Fin 2, (1 / 2 : ℝ) * 2 ≤ sEps ε X i) ∧
      (∀ i : Fin 2, (1 / 2 : ℝ) * 2 ≤ sEps ε Xbar i) ∧
      C * (1 * ε) *
          ((1 / ((1 / 2 : ℝ) ^ 3 * (2 : ℝ) ^ (3 / 2 : ℝ))) * ‖X 0 - Xbar 0‖ +
           (1 / ((1 / 2 : ℝ) ^ 2 * (2 : ℝ) ^ (3 / 2 : ℝ))) * ‖X 0 - Xbar 0‖ +
           (1 / ((1 / 2 : ℝ) ^ 4 * (2 : ℝ) ^ 2)) * ∑ l : Fin 2, ‖X l - Xbar l‖) <
        |markovMat ε X 0 0 - markovMat ε Xbar 0 0| := by
  intro C
  let b : ℝ := Real.exp (-(1 / (4 : ℝ)))
  have hb_pos : 0 < b := Real.exp_pos _
  have hb_lt : b < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  let lhsGap : ℝ := (1 + b)⁻¹ - 1 / 2
  have hgap_pos : 0 < lhsGap := by
    dsimp only [lhsGap]
    have h2 : 1 + b < 2 := by linarith
    have hinv : (2 : ℝ)⁻¹ < (1 + b)⁻¹ := inv_strictAnti₀ (by positivity) h2
    linarith
  let K : ℝ := 4 * max C 1
  have hK_pos : 0 < K := by positivity
  let ε : ℝ := min 1 ((lhsGap / (2 * K)) ^ 2)
  have hε : 0 < ε := by positivity
  refine ⟨ε, hε, X2 ε, Xbar2 ε, ?_, ?_, ?_⟩
  · intro i
    have hs : sEps ε (X2 ε) i = Real.sqrt 2 := by
      have hd : ∀ j : Fin 2, empDegree ε (X2 ε) j = 2 := fun j ↦ by
        fin_cases j <;> simp [empDegree_apply, Fin.sum_univ_two, X2] <;> norm_num
      fin_cases i
      · change sEps ε (X2 ε) 0 = Real.sqrt 2
        rw [sEps_apply, Fin.sum_univ_two, qTilde_apply, qTilde_apply, hd 0, hd 1]
        simp only [X2, gaussKernel_self, ← add_div]
        norm_num
      · change sEps ε (X2 ε) 1 = Real.sqrt 2
        rw [sEps_apply, Fin.sum_univ_two, qTilde_apply, qTilde_apply, hd 0, hd 1]
        simp only [X2, gaussKernel_self, ← add_div]
        norm_num
    rw [hs]
    norm_num
  · intro i
    have hd : ∀ j : Fin 2, empDegree ε (Xbar2 ε) j = 1 + b := fun j ↦ by
      fin_cases j
      · change empDegree ε (Xbar2 ε) 0 = 1 + b
        rw [empDegree_apply, Fin.sum_univ_two, gaussKernel_self, gaussKernel_Xbar2_01 hε]
      · change empDegree ε (Xbar2 ε) 1 = 1 + b
        rw [empDegree_apply, Fin.sum_univ_two, gaussKernel_symm, gaussKernel_Xbar2_01 hε,
          gaussKernel_self]
        ring
    have hs : sEps ε (Xbar2 ε) i = Real.sqrt (1 + b) := by
      fin_cases i
      · change sEps ε (Xbar2 ε) 0 = Real.sqrt (1 + b)
        rw [sEps_apply, Fin.sum_univ_two, qTilde_apply, qTilde_apply, hd 0, hd 1,
          gaussKernel_self, gaussKernel_Xbar2_01 hε, ← add_div, Real.div_sqrt]
      · change sEps ε (Xbar2 ε) 1 = Real.sqrt (1 + b)
        rw [sEps_apply, Fin.sum_univ_two, qTilde_apply, qTilde_apply, hd 0, hd 1,
          gaussKernel_symm, gaussKernel_Xbar2_01 hε, gaussKernel_self, ← add_div,
          add_comm b 1, Real.div_sqrt]
    rw [hs]
    norm_num
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1 + b), Real.sqrt_nonneg (1 + b)]
  · have hT00 : markovMat ε (X2 ε) 0 0 = 1 / 2 := by
      have hd : ∀ j : Fin 2, empDegree ε (X2 ε) j = 2 := fun j ↦ by
        fin_cases j <;> simp [empDegree_apply, Fin.sum_univ_two, X2] <;> norm_num
      rw [markovMat_apply, sEps_apply, Fin.sum_univ_two, qTilde_apply, qTilde_apply,
        hd 0, hd 1]
      simp only [X2, gaussKernel_self]
      have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hsq2]; ring
    have hTbar00 : markovMat ε (Xbar2 ε) 0 0 = (1 + b)⁻¹ := by
      have hd : ∀ j : Fin 2, empDegree ε (Xbar2 ε) j = 1 + b := fun j ↦ by
        fin_cases j
        · change empDegree ε (Xbar2 ε) 0 = 1 + b
          rw [empDegree_apply, Fin.sum_univ_two, gaussKernel_self, gaussKernel_Xbar2_01 hε]
        · change empDegree ε (Xbar2 ε) 1 = 1 + b
          rw [empDegree_apply, Fin.sum_univ_two, gaussKernel_symm, gaussKernel_Xbar2_01 hε,
            gaussKernel_self]
          ring
      rw [markovMat_apply, sEps_apply, Fin.sum_univ_two, qTilde_apply, qTilde_apply,
        hd 0, hd 1, gaussKernel_self, gaussKernel_Xbar2_01 hε]
      have hsq : Real.sqrt (1 + b) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hsq]; rfl
    have hdiff_abs : |markovMat ε (X2 ε) 0 0 - markovMat ε (Xbar2 ε) 0 0| = lhsGap := by
      rw [hT00, hTbar00, abs_sub_comm, abs_of_pos hgap_pos]
    rw [hdiff_abs]
    have hx0 : ‖X2 ε 0 - Xbar2 ε 0‖ = 0 := by simp [X2, Xbar2]
    have hx1 : ‖X2 ε 1 - Xbar2 ε 1‖ = Real.sqrt ε := by
      simp [X2, Xbar2, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        norm_unitVec0 Nat.one_pos]
    have hsum_l : ∑ l : Fin 2, ‖X2 ε l - Xbar2 ε l‖ = Real.sqrt ε := by
      rw [Fin.sum_univ_two, hx0, hx1, zero_add]
    rw [hx0, hsum_l]
    have hcoef_eq : C * (1 * ε) * ((1 / ((1 / 2 : ℝ) ^ 3 * (2 : ℝ) ^ (3 / 2 : ℝ))) * 0 +
        (1 / ((1 / 2 : ℝ) ^ 2 * (2 : ℝ) ^ (3 / 2 : ℝ))) * 0 +
        (1 / ((1 / 2 : ℝ) ^ 4 * (2 : ℝ) ^ 2)) * Real.sqrt ε) =
        4 * C * (ε * Real.sqrt ε) := by
      norm_num; ring
    rw [hcoef_eq]
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    have hε_le_sq : ε ≤ (lhsGap / (2 * K)) ^ 2 := min_le_right _ _
    have hsqrt_le : Real.sqrt ε ≤ lhsGap / (2 * K) := by
      calc Real.sqrt ε ≤ Real.sqrt ((lhsGap / (2 * K)) ^ 2) := Real.sqrt_le_sqrt hε_le_sq
        _ = lhsGap / (2 * K) := Real.sqrt_sq (by positivity)
    have hC_le : 4 * C ≤ K := by
      have := le_max_left C 1
      dsimp only [K]; linarith
    calc 4 * C * (ε * Real.sqrt ε)
        ≤ K * (ε * Real.sqrt ε) := mul_le_mul_of_nonneg_right hC_le (by positivity)
      _ ≤ K * (1 * (lhsGap / (2 * K))) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul hε_le1 hsqrt_le (Real.sqrt_nonneg _) zero_le_one) hK_pos.le
      _ = lhsGap / 2 := by field_simp [hK_pos.ne']
      _ < lhsGap := half_lt_self hgap_pos

/-! ### 4. Two-Cluster Obstruction Under Rescaled `s_ε^i / √N ≥ δ` -/

/-- Two-cluster particle configuration with `m` particles at `0` and `m` particles at `R e₀`. -/
def twoCluster (m : ℕ) (R : ℝ) (i : Fin (2 * m)) : EuclideanSpace ℝ (Fin 1) :=
  if (i : ℕ) < m then 0 else R • unitVec0 1 Nat.one_pos

theorem twoCluster_def (m : ℕ) (R : ℝ) :
    twoCluster m R =
      fun i : Fin (2 * m) ↦ if (i : ℕ) < m then 0 else R • unitVec0 1 Nat.one_pos := by
  rfl

@[simp] theorem twoCluster_apply (m : ℕ) (R : ℝ) (i : Fin (2 * m)) :
    twoCluster m R i = if (i : ℕ) < m then 0 else R • unitVec0 1 Nat.one_pos := by rfl

private lemma sum_twoCluster_split {m : ℕ} (hm : 1 ≤ m) (f : Fin (2 * m) → ℝ)
    (hf1 : ∀ i : Fin (2 * m), (i : ℕ) < m → f i = f ⟨0, by omega⟩)
    (hf2 : ∀ i : Fin (2 * m), m ≤ (i : ℕ) → f i = f ⟨m, by omega⟩) :
    ∑ i : Fin (2 * m), f i = (m : ℝ) * f ⟨0, by omega⟩ + (m : ℝ) * f ⟨m, by omega⟩ := by
  have h1 : ∀ i : Fin (2 * m), f i =
      (if (i : ℕ) < m then f ⟨0, by omega⟩ else 0) +
      (if m ≤ (i : ℕ) then f ⟨m, by omega⟩ else 0) := fun i ↦ by
    by_cases hlt : (i : ℕ) < m
    · have hnge : ¬ m ≤ (i : ℕ) := by omega
      simp [hlt, hnge, hf1 i hlt]
    · have hge : m ≤ (i : ℕ) := by omega
      simp [hlt, hge, hf2 i hge]
  rw [Finset.sum_congr rfl fun i _ ↦ h1 i]
  simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  have hc1 : (Finset.univ.filter (fun i : Fin (2 * m) ↦ (i : ℕ) < m)).card = m := by
    let e : Fin m ↪ Fin (2 * m) :=
      ⟨fun k ↦ ⟨k.1, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have heq : Finset.univ.filter (fun i : Fin (2 * m) ↦ (i : ℕ) < m) = Finset.univ.map e := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
      constructor
      · intro hi; exact ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
      · rintro ⟨k, rfl⟩; exact k.2
    rw [heq, Finset.card_map, Finset.card_fin]
  have hc2 : (Finset.univ.filter (fun i : Fin (2 * m) ↦ m ≤ (i : ℕ))).card = m := by
    let e : Fin m ↪ Fin (2 * m) :=
      ⟨fun k ↦ ⟨m + k.1, by omega⟩, fun a b h ↦ Fin.ext (by
        have hv : m + a.1 = m + b.1 := congrArg Fin.val h
        omega)⟩
    have heq : Finset.univ.filter (fun i : Fin (2 * m) ↦ m ≤ (i : ℕ)) = Finset.univ.map e := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
      constructor
      · intro hi
        have his := i.isLt
        exact ⟨⟨i.1 - m, by omega⟩, Fin.ext (Nat.add_sub_of_le hi)⟩
      · rintro ⟨k, rfl⟩; exact Nat.le_add_right m k.1
    rw [heq, Finset.card_map, Finset.card_fin]
  rw [hc1, hc2]

private lemma sum_twoCluster_split_vec {m : ℕ} (hm : 1 ≤ m)
    (f : Fin (2 * m) → EuclideanSpace ℝ (Fin 1))
    (hf1 : ∀ i : Fin (2 * m), (i : ℕ) < m → f i = f ⟨0, by omega⟩)
    (hf2 : ∀ i : Fin (2 * m), m ≤ (i : ℕ) → f i = f ⟨m, by omega⟩) :
    ∑ i : Fin (2 * m), f i = (m : ℝ) • f ⟨0, by omega⟩ + (m : ℝ) • f ⟨m, by omega⟩ := by
  ext c
  change (∑ i : Fin (2 * m), f i) c =
    ((m : ℝ) • f ⟨0, by omega⟩ + (m : ℝ) • f ⟨m, by omega⟩) c
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
  have h1 : ∀ i : Fin (2 * m), (i : ℕ) < m → f i c = f ⟨0, by omega⟩ c := fun i hi ↦ by
    rw [hf1 i hi]
  have h2 : ∀ i : Fin (2 * m), m ≤ (i : ℕ) → f i c = f ⟨m, by omega⟩ c := fun i hi ↦ by
    rw [hf2 i hi]
  exact sum_twoCluster_split hm (fun i ↦ f i c) h1 h2

/-- Bounded `1`-Lipschitz ramp function `x ↦ max 0 (min 1 (x 0))` on `EuclideanSpace ℝ (Fin 1)`. -/
def bumpH (x : EuclideanSpace ℝ (Fin 1)) : ℝ := max 0 (min 1 (x 0))

theorem bumpH_def : bumpH = fun x : EuclideanSpace ℝ (Fin 1) ↦ max 0 (min 1 (x 0)) := by rfl

@[simp] theorem bumpH_apply (x : EuclideanSpace ℝ (Fin 1)) :
    bumpH x = max 0 (min 1 (x 0)) := by rfl

private lemma abs_bumpH_le (x : EuclideanSpace ℝ (Fin 1)) : |bumpH x| ≤ 1 := by
  rw [bumpH_apply, abs_le]
  constructor
  · linarith [le_max_left 0 (min 1 (x 0))]
  · exact max_le (by norm_num) (min_le_left 1 (x 0))

private lemma abs_bumpH_sub_le (x y : EuclideanSpace ℝ (Fin 1)) :
    |bumpH x - bumpH y| ≤ 1 * ‖x - y‖ := by
  rw [bumpH_apply, bumpH_apply]
  have hcoord : |x 0 - y 0| ≤ ‖x - y‖ := by
    have h := PiLp.norm_apply_le (x - y) 0
    simpa [Real.norm_eq_abs] using h
  have h1 : |min 1 (x 0) - min 1 (y 0)| ≤ |x 0 - y 0| := by
    rw [abs_le]
    rcases le_total 1 (x 0) with hx | hx <;> rcases le_total 1 (y 0) with hy | hy
    · rw [min_eq_left hx, min_eq_left hy, sub_self]
      exact ⟨by linarith [abs_nonneg (x 0 - y 0)], abs_nonneg _⟩
    · rw [min_eq_left hx, min_eq_right hy]
      constructor <;> linarith [le_abs_self (x 0 - y 0), neg_abs_le (x 0 - y 0)]
    · rw [min_eq_right hx, min_eq_left hy]
      constructor <;> linarith [le_abs_self (x 0 - y 0), neg_abs_le (x 0 - y 0)]
    · rw [min_eq_right hx, min_eq_right hy]
      exact ⟨neg_abs_le _, le_abs_self _⟩
  have h2 : |max 0 (min 1 (x 0)) - max 0 (min 1 (y 0))| ≤ |min 1 (x 0) - min 1 (y 0)| := by
    set u := min 1 (x 0)
    set v := min 1 (y 0)
    rw [abs_le]
    rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
    · rw [max_eq_right hu, max_eq_right hv]
      exact ⟨neg_abs_le _, le_abs_self _⟩
    · rw [max_eq_right hu, max_eq_left hv]
      constructor <;> linarith [le_abs_self (u - v), neg_abs_le (u - v)]
    · rw [max_eq_left hu, max_eq_right hv]
      constructor <;> linarith [le_abs_self (u - v), neg_abs_le (u - v)]
    · rw [max_eq_left hu, max_eq_left hv, sub_self]
      exact ⟨by linarith [abs_nonneg (u - v)], abs_nonneg _⟩
  linarith

private lemma bumpH_zero : bumpH 0 = 0 := by
  simp [bumpH_apply]

private lemma bumpH_smul_unitVec0 {R : ℝ} (hR : 1 ≤ R) :
    bumpH (R • unitVec0 1 Nat.one_pos) = 1 := by
  rw [bumpH_apply, PiLp.smul_apply, unitVec0_apply]
  have h0 : (0 : Fin 1) = ⟨0, Nat.one_pos⟩ := rfl
  rw [h0]
  simp only [↓reduceIte, smul_eq_mul, mul_one]
  rw [min_eq_left hR, max_eq_right zero_le_one]

/-- Exact block-symmetry computation for `twoCluster m R` and `bumpH`:
1. Uniform lower bound `(1/2) √(2m) ≤ s_1^i` for all `R ≥ 1` and all `i`.
2. Exact values of `rInf 1 (twoCluster m R) bumpH` and `‖empGainInf 1 (twoCluster m R) bumpH‖`. -/
theorem twoCluster_exact_and_rescaled_lower_bound {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 1 ≤ R) :
    (∀ i : Fin (2 * m), (1 / 2 : ℝ) * Real.sqrt ((2 * m : ℕ) : ℝ) ≤ sEps 1 (twoCluster m R) i) ∧
    (rInf 1 (twoCluster m R) bumpH ⟨m, by omega⟩ - rInf 1 (twoCluster m R) bumpH ⟨0, by omega⟩ =
      (1 + 3 * Real.exp (-R ^ 2 / 4)) / (2 * Real.exp (-R ^ 2 / 4))) ∧
    (R / 16 ≤ ‖empGainInf 1 (twoCluster m R) bumpH ⟨0, by omega⟩‖) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h0m : (0 : ℕ) < m := hm
  have hnm : ¬ (m : ℕ) < m := lt_irrefl m
  let X := twoCluster m R
  let α : ℝ := Real.exp (-R ^ 2 / 4)
  have hα_pos : 0 < α := Real.exp_pos _
  have hα_le : α ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hg_same1 : ∀ i j : Fin (2 * m), (i : ℕ) < m → (j : ℕ) < m →
      gaussKernel 1 (X i) (X j) = 1 := fun i j hi hj ↦ by
    simp [X, twoCluster_apply, hi, hj]
  have hg_same2 : ∀ i j : Fin (2 * m), m ≤ (i : ℕ) → m ≤ (j : ℕ) →
      gaussKernel 1 (X i) (X j) = 1 := fun i j hi hj ↦ by
    have hni : ¬ (i : ℕ) < m := by omega
    have hnj : ¬ (j : ℕ) < m := by omega
    simp [X, twoCluster_apply, hni, hnj]
  have hg_cross12 : ∀ i j : Fin (2 * m), (i : ℕ) < m → m ≤ (j : ℕ) →
      gaussKernel 1 (X i) (X j) = α := fun i j hi hj ↦ by
    have hnj : ¬ (j : ℕ) < m := by omega
    simp only [X, twoCluster_apply, hi, ↓reduceIte, hnj, gaussKernel_apply, zero_sub, norm_neg,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ R), norm_unitVec0 Nat.one_pos,
      mul_one, α]
    congr 1; ring
  have hg_cross21 : ∀ i j : Fin (2 * m), m ≤ (i : ℕ) → (j : ℕ) < m →
      gaussKernel 1 (X i) (X j) = α := fun i j hi hj ↦ by
    rw [gaussKernel_symm]; exact hg_cross12 j i hj hi
  have hdeg : ∀ j : Fin (2 * m), empDegree 1 X j = (m : ℝ) * (1 + α) := fun j ↦ by
    rw [empDegree_apply]
    by_cases hj : (j : ℕ) < m
    · rw [sum_twoCluster_split hm (fun l ↦ gaussKernel 1 (X j) (X l))
        (fun l hl ↦ by rw [hg_same1 j l hj hl, hg_same1 j ⟨0, by omega⟩ hj h0m])
        (fun l hl ↦ by rw [hg_cross12 j l hj hl, hg_cross12 j ⟨m, by omega⟩ hj (le_refl m)])]
      rw [hg_same1 j ⟨0, by omega⟩ hj h0m, hg_cross12 j ⟨m, by omega⟩ hj (le_refl m)]
      ring
    · have hj_ge : m ≤ (j : ℕ) := by omega
      rw [sum_twoCluster_split hm (fun l ↦ gaussKernel 1 (X j) (X l))
        (fun l hl ↦ by rw [hg_cross21 j l hj_ge hl, hg_cross21 j ⟨0, by omega⟩ hj_ge h0m])
        (fun l hl ↦ by rw [hg_same2 j l hj_ge hl, hg_same2 j ⟨m, by omega⟩ hj_ge (le_refl m)])]
      rw [hg_cross21 j ⟨0, by omega⟩ hj_ge h0m, hg_same2 j ⟨m, by omega⟩ hj_ge (le_refl m)]
      ring
  have hsEps : ∀ i : Fin (2 * m), sEps 1 X i = Real.sqrt ((m : ℝ) * (1 + α)) := fun i ↦ by
    rw [sEps_apply]
    simp_rw [qTilde_apply, hdeg]
    rw [← Finset.sum_div]
    have hnum : ∑ l : Fin (2 * m), gaussKernel 1 (X i) (X l) = (m : ℝ) * (1 + α) := by
      simpa only [← empDegree_apply] using hdeg i
    rw [hnum, Real.div_sqrt]
  have hsEps_lb : ∀ i : Fin (2 * m),
      (1 / 2 : ℝ) * Real.sqrt ((2 * m : ℕ) : ℝ) ≤ sEps 1 X i := fun i ↦ by
    rw [hsEps i]
    have hsq : ((1 / 2 : ℝ) * Real.sqrt ((2 * m : ℕ) : ℝ)) ^ 2 ≤
        (Real.sqrt ((m : ℝ) * (1 + α))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      push_cast
      nlinarith
    nlinarith [Real.sqrt_nonneg ((m : ℝ) * (1 + α)), Real.sqrt_nonneg ((2 * m : ℕ) : ℝ)]
  have hT11 : ∀ i j : Fin (2 * m), (i : ℕ) < m → (j : ℕ) < m →
      markovMat 1 X i j = 1 / ((m : ℝ) * (1 + α)) := fun i j hi hj ↦ by
    rw [markovMat_apply, qTilde_apply, hdeg j, hsEps i, hg_same1 i j hi hj, div_div,
      Real.mul_self_sqrt (by positivity), one_div]
  have hT22 : ∀ i j : Fin (2 * m), m ≤ (i : ℕ) → m ≤ (j : ℕ) →
      markovMat 1 X i j = 1 / ((m : ℝ) * (1 + α)) := fun i j hi hj ↦ by
    rw [markovMat_apply, qTilde_apply, hdeg j, hsEps i, hg_same2 i j hi hj, div_div,
      Real.mul_self_sqrt (by positivity), one_div]
  have hT12 : ∀ i j : Fin (2 * m), (i : ℕ) < m → m ≤ (j : ℕ) →
      markovMat 1 X i j = α / ((m : ℝ) * (1 + α)) := fun i j hi hj ↦ by
    rw [markovMat_apply, qTilde_apply, hdeg j, hsEps i, hg_cross12 i j hi hj, div_div,
      Real.mul_self_sqrt (by positivity)]
  have hT21 : ∀ i j : Fin (2 * m), m ≤ (i : ℕ) → (j : ℕ) < m →
      markovMat 1 X i j = α / ((m : ℝ) * (1 + α)) := fun i j hi hj ↦ by
    rw [markovMat_apply, qTilde_apply, hdeg j, hsEps i, hg_cross21 i j hi hj, div_div,
      Real.mul_self_sqrt (by positivity)]
  let c : ℝ := (1 + α) / (4 * α)
  let Φ : Fin (2 * m) → ℝ := fun i ↦ if (i : ℕ) < m then -c else c
  have hstat_eq : ∀ i : Fin (2 * m), statDist 1 X i = 1 / (2 * (m : ℝ)) := fun i ↦ by
    have hw : ∀ j : Fin (2 * m), sEps 1 X j / Real.sqrt (empDegree 1 X j) = 1 := fun j ↦ by
      rw [hsEps j, hdeg j, div_self (Real.sqrt_pos.mpr (by positivity)).ne']
    simp only [statDist_apply, hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    push_cast; rfl
  have hh_val : ∀ i : Fin (2 * m), bumpH (X i) = if (i : ℕ) < m then 0 else 1 := fun i ↦ by
    by_cases hi : (i : ℕ) < m
    · simp only [X, twoCluster_apply, hi, ↓reduceIte, bumpH_zero]
    · simp only [X, twoCluster_apply, hi, ↓reduceIte, bumpH_smul_unitVec0 hR]
  have hmean_h : empMeanPi 1 X bumpH = 1 / 2 := by
    rw [empMeanPi_apply]
    simp_rw [hstat_eq, hh_val]
    rw [sum_twoCluster_split hm (fun i ↦ (1 / (2 * (m : ℝ))) * (if (i : ℕ) < m then 0 else 1))
      (fun i hi ↦ by simp [hi, h0m])
      (fun i hi ↦ by
        have hni : ¬ (i : ℕ) < m := by omega
        simp [hni])]
    simp only [h0m, hnm, ↓reduceIte, mul_zero, mul_one, zero_add]
    field_simp [hm_pos.ne']
  have hmean_Φ : ∑ i : Fin (2 * m), statDist 1 X i * Φ i = 0 := by
    simp_rw [hstat_eq]
    rw [sum_twoCluster_split hm (fun i ↦ (1 / (2 * (m : ℝ))) * Φ i)
      (fun i hi ↦ by simp [Φ, hi, h0m])
      (fun i hi ↦ by
        have hni : ¬ (i : ℕ) < m := by omega
        simp [Φ, hni])]
    simp [Φ, h0m]
  have hTΦ : ∀ i : Fin (2 * m), (markovMat 1 X).mulVec Φ i =
      if (i : ℕ) < m then -((1 - α) / (1 + α)) * c else ((1 - α) / (1 + α)) * c := fun i ↦ by
    rw [Matrix.mulVec, dotProduct]
    by_cases hi : (i : ℕ) < m
    · rw [sum_twoCluster_split hm (fun j ↦ markovMat 1 X i j * Φ j)
        (fun j hj ↦ by rw [hT11 i j hi hj, hT11 i ⟨0, by omega⟩ hi h0m]; simp [Φ, hj, h0m])
        (fun j hj ↦ by
          have hnj : ¬ (j : ℕ) < m := by omega
          rw [hT12 i j hi hj, hT12 i ⟨m, by omega⟩ hi (le_refl m)]; simp [Φ, hnj])]
      rw [hT11 i ⟨0, by omega⟩ hi h0m, hT12 i ⟨m, by omega⟩ hi (le_refl m)]
      simp only [Φ, h0m, hnm, ↓reduceIte, hi]
      field_simp [hm_pos.ne', (by positivity : 1 + α ≠ 0)]
      ring
    · have hi_ge : m ≤ (i : ℕ) := by omega
      rw [sum_twoCluster_split hm (fun j ↦ markovMat 1 X i j * Φ j)
        (fun j hj ↦ by rw [hT21 i j hi_ge hj, hT21 i ⟨0, by omega⟩ hi_ge h0m]; simp [Φ, hj, h0m])
        (fun j hj ↦ by
          have hnj : ¬ (j : ℕ) < m := by omega
          rw [hT22 i j hi_ge hj, hT22 i ⟨m, by omega⟩ hi_ge (le_refl m)]; simp [Φ, hnj])]
      rw [hT21 i ⟨0, by omega⟩ hi_ge h0m, hT22 i ⟨m, by omega⟩ hi_ge (le_refl m)]
      simp only [Φ, h0m, hnm, ↓reduceIte, hi]
      field_simp [hm_pos.ne', (by positivity : 1 + α ≠ 0)]
      ring
  have hfp : Φ = (markovMat 1 X).mulVec Φ + (1 : ℝ) • centeredHVec 1 X bumpH := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, centeredHVec_apply, hmean_h,
      hh_val, hTΦ i]
    by_cases hi : (i : ℕ) < m
    · simp only [Φ, hi, ↓reduceIte]
      dsimp only [c]; field_simp [hα_pos.ne', (by positivity : 1 + α ≠ 0)]; ring
    · simp only [Φ, hi, ↓reduceIte]
      dsimp only [c]; field_simp [hα_pos.ne', (by positivity : 1 + α ≠ 0)]; ring
  have hphi_eq : phiInf 1 X bumpH = Φ := (phiInf_eq_of_fixedPoint 1 X bumpH hfp hmean_Φ).symm
  have hr_eq : ∀ i : Fin (2 * m), rInf 1 X bumpH i = Φ i + bumpH (X i) := fun i ↦ by
    rw [rInf_apply, hphi_eq, one_mul]
  have hr_diff : rInf 1 X bumpH ⟨m, by omega⟩ - rInf 1 X bumpH ⟨0, by omega⟩ =
      (1 + 3 * α) / (2 * α) := by
    rw [hr_eq ⟨m, by omega⟩, hr_eq ⟨0, by omega⟩, hh_val ⟨m, by omega⟩, hh_val ⟨0, by omega⟩]
    simp only [Φ, h0m, hnm, ↓reduceIte]
    dsimp only [c]; field_simp [hα_pos.ne']; ring
  have hr_diff_all : ∀ j k : Fin (2 * m),
      rInf 1 X bumpH j - rInf 1 X bumpH k =
        (if (j : ℕ) < m then -c else c + 1) - (if (k : ℕ) < m then -c else c + 1) := fun j k ↦ by
    rw [hr_eq j, hr_eq k, hh_val j, hh_val k]
    by_cases hj : (j : ℕ) < m <;> by_cases hk : (k : ℕ) < m <;>
      simp [Φ, hj, hk]
  have hgain0 : empGainInf 1 X bumpH ⟨0, by omega⟩ =
      (((1 + 3 * α) / (4 * (1 + α) ^ 2)) * R) • unitVec0 1 Nat.one_pos := by
    rw [empGainInf_apply, empGainOfR_eq_shifted]
    have hx_sub : ∀ j : Fin (2 * m), X j - X ⟨0, by omega⟩ =
        if (j : ℕ) < m then 0 else R • unitVec0 1 Nat.one_pos := fun j ↦ by
      by_cases hj : (j : ℕ) < m <;> simp [X, twoCluster_apply, hj, h0m]
    have hinner : ∀ j : Fin (2 * m), m ≤ (j : ℕ) →
        ∑ k : Fin (2 * m), markovMat 1 X ⟨0, by omega⟩ k *
          (rInf 1 X bumpH j - rInf 1 X bumpH k) = (1 + 3 * α) / (2 * α * (1 + α)) := fun j hj ↦ by
      have hnj : ¬ (j : ℕ) < m := by omega
      rw [sum_twoCluster_split hm
        (fun k ↦ markovMat 1 X ⟨0, by omega⟩ k * (rInf 1 X bumpH j - rInf 1 X bumpH k))
        (fun k hk ↦ by
          rw [hT11 ⟨0, by omega⟩ k h0m hk, hT11 ⟨0, by omega⟩ ⟨0, by omega⟩ h0m h0m,
            hr_diff_all j k, hr_diff_all j ⟨0, by omega⟩]
          simp [hk, h0m])
        (fun k hk ↦ by
          have hnk : ¬ (k : ℕ) < m := by omega
          rw [hT12 ⟨0, by omega⟩ k h0m hk, hT12 ⟨0, by omega⟩ ⟨m, by omega⟩ h0m (le_refl m),
            hr_diff_all j k, hr_diff_all j ⟨m, by omega⟩]
          simp [hnk])]
      rw [hT11 ⟨0, by omega⟩ ⟨0, by omega⟩ h0m h0m,
        hT12 ⟨0, by omega⟩ ⟨m, by omega⟩ h0m (le_refl m),
        hr_diff_all j ⟨0, by omega⟩, hr_diff_all j ⟨m, by omega⟩]
      simp only [h0m, hnj, hnm, ↓reduceIte, sub_self, mul_zero, add_zero]
      dsimp only [c]; field_simp [hm_pos.ne', hα_pos.ne', (by positivity : 1 + α ≠ 0)]; ring
    have houter : ∑ j : Fin (2 * m), ∑ k : Fin (2 * m),
        (markovMat 1 X ⟨0, by omega⟩ j * markovMat 1 X ⟨0, by omega⟩ k *
          (rInf 1 X bumpH j - rInf 1 X bumpH k)) • (X j - X ⟨0, by omega⟩) =
        (((1 + 3 * α) / (2 * (1 + α) ^ 2)) * R) • unitVec0 1 Nat.one_pos := by
      have hterm : ∀ j : Fin (2 * m),
          ∑ k : Fin (2 * m),
            (markovMat 1 X ⟨0, by omega⟩ j * markovMat 1 X ⟨0, by omega⟩ k *
              (rInf 1 X bumpH j - rInf 1 X bumpH k)) • (X j - X ⟨0, by omega⟩) =
          if (j : ℕ) < m then 0 else
            ((α / ((m : ℝ) * (1 + α))) * ((1 + 3 * α) / (2 * α * (1 + α))) * R) •
              unitVec0 1 Nat.one_pos := fun j ↦ by
        rw [hx_sub j]
        by_cases hj : (j : ℕ) < m
        · simp [hj]
        · have hj_ge : m ≤ (j : ℕ) := by omega
          simp only [hj, ↓reduceIte]
          have hpull : ∀ k : Fin (2 * m),
              (markovMat 1 X ⟨0, by omega⟩ j * markovMat 1 X ⟨0, by omega⟩ k *
                (rInf 1 X bumpH j - rInf 1 X bumpH k)) • (R • unitVec0 1 Nat.one_pos) =
              (markovMat 1 X ⟨0, by omega⟩ j *
                (markovMat 1 X ⟨0, by omega⟩ k * (rInf 1 X bumpH j - rInf 1 X bumpH k)) * R) •
                unitVec0 1 Nat.one_pos := fun k ↦ by rw [smul_smul]; congr 1; ring
          simp_rw [hpull, ← Finset.sum_smul, ← Finset.sum_mul, ← Finset.mul_sum,
            hT12 ⟨0, by omega⟩ j h0m hj_ge, hinner j hj_ge]
      simp_rw [hterm]
      rw [sum_twoCluster_split_vec hm _
        (fun i hi ↦ by simp [hi, h0m])
        (fun i hi ↦ by
          have hni : ¬ (i : ℕ) < m := by omega
          simp [hni])]
      simp only [h0m, hnm, ↓reduceIte, smul_zero, zero_add, smul_smul]
      congr 1
      field_simp [hm_pos.ne', hα_pos.ne', (by positivity : 1 + α ≠ 0)]
    rw [houter, smul_smul]
    congr 1
    field_simp [(by positivity : 1 + α ≠ 0)]
    ring
  refine ⟨hsEps_lb, hr_diff, ?_⟩
  rw [hgain0, norm_smul, Real.norm_eq_abs, norm_unitVec0 Nat.one_pos, mul_one,
    abs_of_nonneg (by positivity)]
  have h1pα : (1 + α) ^ 2 ≤ 4 := by nlinarith
  have hnum_ge : 1 ≤ 1 + 3 * α := by linarith
  have hden_pos : 0 < 4 * (1 + α) ^ 2 := by positivity
  have hfrac_ge : (1 : ℝ) / 16 ≤ (1 + 3 * α) / (4 * (1 + α) ^ 2) := by
    calc (1 : ℝ) / 16 = 1 / (4 * 4) := by norm_num
      _ ≤ 1 / (4 * (1 + α) ^ 2) := div_le_div_of_nonneg_left zero_le_one hden_pos (by nlinarith)
      _ ≤ (1 + 3 * α) / (4 * (1 + α) ^ 2) := div_le_div_of_nonneg_right hnum_ge hden_pos.le
  exact (mul_le_mul_of_nonneg_right hfrac_ge (by positivity)).trans_eq' (by ring)

/-- For every `m ≥ 1` and every `M : ℝ`, there exists `R ≥ 1` such that `twoCluster m R`
satisfies the rescaled stopping-time condition `s_1^i / √N ≥ 1/2` globally while both
`|rInf 1 (twoCluster m R) bumpH ⟨m⟩ - rInf 1 (twoCluster m R) bumpH ⟨0⟩|` and
`‖empGainInf 1 (twoCluster m R) bumpH ⟨0⟩‖` exceed `M` for the fixed `1`-Lipschitz
bounded function `bumpH` (`|bumpH x| ≤ 1`). -/
theorem twoCluster_rescaled_unbounded_phiInf_and_gain {m : ℕ} (hm : 1 ≤ m) :
    (∀ x : EuclideanSpace ℝ (Fin 1), |bumpH x| ≤ 1) ∧
    (∀ x y : EuclideanSpace ℝ (Fin 1), |bumpH x - bumpH y| ≤ 1 * ‖x - y‖) ∧
    ∀ M : ℝ, ∃ R : ℝ, 1 ≤ R ∧
      (∀ i : Fin (2 * m), (1 / 2 : ℝ) * Real.sqrt ((2 * m : ℕ) : ℝ) ≤ sEps 1 (twoCluster m R) i) ∧
      M < |rInf 1 (twoCluster m R) bumpH ⟨m, by omega⟩ -
            rInf 1 (twoCluster m R) bumpH ⟨0, by omega⟩| ∧
      M < ‖empGainInf 1 (twoCluster m R) bumpH ⟨0, by omega⟩‖ := by
  refine ⟨abs_bumpH_le, abs_bumpH_sub_le, fun M ↦ ?_⟩
  let R : ℝ := max 1 (max (16 * M + 16) (2 * Real.sqrt (2 * max M 0 + 2)))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR16 : 16 * M + 16 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hRsqrt : 2 * Real.sqrt (2 * max M 0 + 2) ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨hs, hr, hg⟩ := twoCluster_exact_and_rescaled_lower_bound hm hR1
  refine ⟨R, hR1, hs, ?_, ?_⟩
  · have hα_pos : 0 < Real.exp (-R ^ 2 / 4) := Real.exp_pos _
    have hexp_ge : 1 + R ^ 2 / 4 ≤ Real.exp (R ^ 2 / 4) := by
      linarith [Real.add_one_le_exp (R ^ 2 / 4)]
    have hr2 : 4 * (2 * max M 0 + 2) ≤ R ^ 2 := by
      have hsq : (2 * Real.sqrt (2 * max M 0 + 2)) ^ 2 ≤ R ^ 2 := by
        nlinarith [Real.sqrt_nonneg (2 * max M 0 + 2)]
      calc 4 * (2 * max M 0 + 2) = (2 * Real.sqrt (2 * max M 0 + 2)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        _ ≤ R ^ 2 := hsq
    have hM_lt_exp : M < Real.exp (R ^ 2 / 4) / 2 := by
      have : 2 * max M 0 + 2 ≤ R ^ 2 / 4 := by linarith
      linarith [le_max_left M 0]
    have hr_ge : Real.exp (R ^ 2 / 4) / 2 ≤
        (1 + 3 * Real.exp (-R ^ 2 / 4)) / (2 * Real.exp (-R ^ 2 / 4)) := by
      rw [show (1 + 3 * Real.exp (-R ^ 2 / 4)) / (2 * Real.exp (-R ^ 2 / 4)) =
          Real.exp (R ^ 2 / 4) / 2 + 3 / 2 by
        have : Real.exp (-R ^ 2 / 4) = (Real.exp (R ^ 2 / 4))⁻¹ := by
          rw [neg_div, Real.exp_neg]
        rw [this]; field_simp [(Real.exp_pos (R ^ 2 / 4)).ne']]
      linarith
    have hr_pos : 0 ≤ (1 + 3 * Real.exp (-R ^ 2 / 4)) / (2 * Real.exp (-R ^ 2 / 4)) := by
      positivity
    rw [hr, abs_of_nonneg hr_pos]
    linarith
  · linarith

/-! ### 5. Appendix D Matrix-Power Series Divergence Counterexample -/

private lemma markovMat_Xbar0_eq (ε : ℝ) {d N : ℕ} [NeZero N] (i j : Fin N) :
    markovMat ε (fun _ : Fin N ↦ (0 : EuclideanSpace ℝ (Fin d))) i j = (N : ℝ)⁻¹ := by
  have hdeg : ∀ k : Fin N, empDegree ε (fun _ : Fin N ↦ (0 : EuclideanSpace ℝ (Fin d))) k = N :=
    fun k ↦ by simp [empDegree_apply]
  have hs : sEps ε (fun _ : Fin N ↦ (0 : EuclideanSpace ℝ (Fin d))) i = Real.sqrt N := by
    rw [sEps_apply]; simp_rw [qTilde_apply, hdeg, gaussKernel_self]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
    exact Real.div_sqrt
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  rw [markovMat_apply, qTilde_apply, hdeg j, hs, gaussKernel_self, div_div,
    Real.mul_self_sqrt hN_pos.le, one_div]

private lemma markovMat_pow_Xbar0_eq (ε : ℝ) {d N : ℕ} [NeZero N] {n : ℕ} (hn : 1 ≤ n)
    (i j : Fin N) :
    ((markovMat ε (fun _ : Fin N ↦ (0 : EuclideanSpace ℝ (Fin d)))) ^ n) i j = (N : ℝ)⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m generalizing i j with
  | zero => simpa using markovMat_Xbar0_eq ε (d := d) i j
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    refine (Finset.sum_congr rfl fun k _ ↦ by
      rw [markovMat_Xbar0_eq ε (d := d) i k, ih k j]).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    field_simp [hN_ne]

private lemma statDist_Xbar0_eq (ε : ℝ) {d N : ℕ} [NeZero N] (i : Fin N) :
    statDist ε (fun _ : Fin N ↦ (0 : EuclideanSpace ℝ (Fin d))) i = (N : ℝ)⁻¹ := by
  have hdeg : ∀ k : Fin N, empDegree ε (fun _ : Fin N ↦ (0 : EuclideanSpace ℝ (Fin d))) k = N :=
    fun k ↦ by simp [empDegree_apply]
  have hs : ∀ k : Fin N, sEps ε (fun _ : Fin N ↦ (0 : EuclideanSpace ℝ (Fin d))) k = Real.sqrt N :=
    fun k ↦ by
      rw [sEps_apply]; simp_rw [qTilde_apply, hdeg, gaussKernel_self]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
      exact Real.div_sqrt
  simp only [statDist_apply, hs, hdeg, div_self (Real.sqrt_pos.mpr (Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero (NeZero.ne N)))).ne', Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, one_div]

private lemma tendsto_markovMat_pow_statDist {N : ℕ} [NeZero N] (ε : ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    Tendsto (fun n : ℕ ↦ ((markovMat ε X) ^ n) i j) atTop (𝓝 (statDist ε X j)) := by
  set T := markovMat ε X
  set π := statDist ε X
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun p : Fin N × Fin N ↦ T p.1 p.2)
  have hm_pos : 0 < m := by
    dsimp only [m]; rw [Finset.lt_inf'_iff]; exact fun p _ ↦ markovMat_pos ε X p.1 p.2
  have hm_le : ∀ a b : Fin N, m ≤ T a b := fun a b ↦
    Finset.inf'_le (fun p : Fin N × Fin N ↦ T p.1 p.2) (Finset.mem_univ (a, b))
  let ρ : ℝ := 1 - (N : ℝ) * m
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hρ_nn : 0 ≤ ρ := by
    have h0 : Fin N := ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩
    have hsum : ∑ k : Fin N, (T h0 k - m) = ρ := by
      rw [Finset.sum_sub_distrib, show ∑ k : Fin N, T h0 k = 1 from sum_markovMat_eq_one ε X h0]
      simp [ρ]
    rw [← hsum]; exact Finset.sum_nonneg fun k _ ↦ sub_nonneg.mpr (hm_le h0 k)
  have hρ_lt : ρ < 1 := by dsimp only [ρ]; nlinarith
  let e_j : Fin N → ℝ := fun k ↦ if k = j then 1 else 0
  have hrow_osc : ∀ (n : ℕ) (a b : Fin N),
      |((T ^ n).mulVec e_j a) - ((T ^ n).mulVec e_j b)| ≤ ρ ^ n := by
    intro n
    induction n with
    | zero =>
      intro a b
      simp only [pow_zero, Matrix.one_mulVec, e_j]
      split_ifs <;> norm_num
    | succ n ih =>
      intro a b
      let v := (T ^ n).mulVec e_j
      let Mv := Finset.univ.sup' Finset.univ_nonempty v
      let mv := Finset.univ.inf' Finset.univ_nonempty v
      have hspan : Mv - mv ≤ ρ ^ n := by
        obtain ⟨imax, -, himax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
        obtain ⟨imin, -, himin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty v
        dsimp only [Mv, mv]; rw [himax, himin]; exact (le_abs_self _).trans (ih imax imin)
      have hpair : ∀ x y : Fin N, T.mulVec v x - T.mulVec v y ≤ ρ * (Mv - mv) := fun x y ↦ by
        have hx_row : ∑ k : Fin N, (T x k - m) = ρ := by
          rw [Finset.sum_sub_distrib, show ∑ k : Fin N, T x k = 1 from sum_markovMat_eq_one ε X x]
          simp [ρ]
        have hy_row : ∑ k : Fin N, (T y k - m) = ρ := by
          rw [Finset.sum_sub_distrib, show ∑ k : Fin N, T y k = 1 from sum_markovMat_eq_one ε X y]
          simp [ρ]
        have hup : ∑ k : Fin N, (T x k - m) * v k ≤ ρ * Mv := by
          rw [← hx_row, Finset.sum_mul]
          exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
            (Finset.le_sup' v (Finset.mem_univ k)) (sub_nonneg.mpr (hm_le x k))
        have hlo : ρ * mv ≤ ∑ k : Fin N, (T y k - m) * v k := by
          rw [← hy_row, Finset.sum_mul]
          exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
            (Finset.inf'_le v (Finset.mem_univ k)) (sub_nonneg.mpr (hm_le y k))
        have heq : T.mulVec v x - T.mulVec v y =
            (∑ k : Fin N, (T x k - m) * v k) - ∑ k : Fin N, (T y k - m) * v k := by
          simp only [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]; ring
        rw [heq]; linarith
      have hsucc : ∀ x : Fin N, (T ^ (n + 1)).mulVec e_j x = T.mulVec v x := fun x ↦ by
        dsimp only [v]; rw [pow_succ', ← Matrix.mulVec_mulVec]
      rw [hsucc a, hsucc b, abs_le]
      constructor
      · have hle := hpair b a
        rw [pow_succ']
        nlinarith [pow_nonneg hρ_nn n]
      · have hle := hpair a b
        rw [pow_succ']
        nlinarith [pow_nonneg hρ_nn n]
  have hpi_mv : ∀ n : ℕ, ∑ k : Fin N, π k * ((T ^ n).mulVec e_j k) = π j := fun n ↦ by
    rw [empMeanPi_mulVec_markovMat_pow]
    simp [e_j, π]
  have hbound : ∀ n : ℕ, |((T ^ n) i j) - π j| ≤ ρ ^ n := fun n ↦ by
    have hentry : (T ^ n) i j = (T ^ n).mulVec e_j i := by
      simp [Matrix.mulVec, dotProduct, e_j]
    rw [hentry]
    have hrep : (T ^ n).mulVec e_j i - π j =
        ∑ k : Fin N, π k * ((T ^ n).mulVec e_j i - (T ^ n).mulVec e_j k) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [show ∑ k : Fin N, π k = 1 from sum_statDist_eq_one ε X, one_mul, hpi_mv n]
    rw [hrep]
    calc |∑ k : Fin N, π k * ((T ^ n).mulVec e_j i - (T ^ n).mulVec e_j k)|
        ≤ ∑ k : Fin N, |π k * ((T ^ n).mulVec e_j i - (T ^ n).mulVec e_j k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin N, π k * |(T ^ n).mulVec e_j i - (T ^ n).mulVec e_j k| :=
          Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_of_nonneg (statDist_nonneg ε X k)]
      _ ≤ ∑ k : Fin N, π k * ρ ^ n :=
          Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (hrow_osc n i k) (statDist_nonneg ε X k)
      _ = ρ ^ n := by
          rw [← Finset.sum_mul, show ∑ k : Fin N, π k = 1 from sum_statDist_eq_one ε X, one_mul]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by simpa [Real.norm_eq_abs] using hbound n)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt))

/-- Counterexample refuting the Appendix D claim that `∑_n ‖T^n_{k·} - T̄^n_{k·}‖₁` is summable:
for `d = 1`, `N = 3`, `ε = 1`, taking `X = (0, 0, e₀)` and `Xbar = (0, 0, 0)`, the row `ℓ¹`
differences converge to `∑ m, |statDist 1 X m - statDist 1 Xbar m| > 0`, so the series of
row `ℓ¹` differences cannot be summable. -/
theorem counterexample_appendixD_markovMat_pow_diff_not_tendsto_zero :
    ∃ X Xbar : Fin 3 → EuclideanSpace ℝ (Fin 1),
      Tendsto (fun n : ℕ ↦ ∑ m : Fin 3, |((markovMat 1 X) ^ n) 0 m - ((markovMat 1 Xbar) ^ n) 0 m|)
        atTop (𝓝 (∑ m : Fin 3, |statDist 1 X m - statDist 1 Xbar m|)) ∧
      0 < ∑ m : Fin 3, |statDist 1 X m - statDist 1 Xbar m| ∧
      ¬ Summable (fun n : ℕ ↦
        ∑ m : Fin 3, |((markovMat 1 X) ^ (n + 1)) 0 m - ((markovMat 1 Xbar) ^ (n + 1)) 0 m|) := by
  let X : Fin 3 → EuclideanSpace ℝ (Fin 1) := X3 1 Nat.one_pos
  let Xbar : Fin 3 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  have htendL : Tendsto (fun n : ℕ ↦
      ∑ m : Fin 3, |((markovMat 1 X) ^ n) 0 m - ((markovMat 1 Xbar) ^ n) 0 m|)
      atTop (𝓝 (∑ m : Fin 3, |statDist 1 X m - statDist 1 Xbar m|)) := by
    have hterm : ∀ m : Fin 3,
        Tendsto (fun n : ℕ ↦ |((markovMat 1 X) ^ n) 0 m - ((markovMat 1 Xbar) ^ n) 0 m|)
          atTop (𝓝 |statDist 1 X m - statDist 1 Xbar m|) := fun m ↦
      ((tendsto_markovMat_pow_statDist 1 X 0 m).sub
        (tendsto_markovMat_pow_statDist 1 Xbar 0 m)).abs
    simp_rw [Fin.sum_univ_three]
    exact ((hterm 0).add (hterm 1)).add (hterm 2)
  have hpos : 0 < ∑ m : Fin 3, |statDist 1 X m - statDist 1 Xbar m| := by
    have ha_pos : 0 < Real.exp (-(1 / (4 : ℝ))) := Real.exp_pos _
    have ha_lt : Real.exp (-(1 / (4 : ℝ))) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    let a : ℝ := Real.exp (-(1 / (4 : ℝ)))
    have hd0 : empDegree 1 X 0 = 2 + a := by simpa [X, a] using empDegree_X3_0 1 Nat.one_pos
    have hd1 : empDegree 1 X 1 = 2 + a := by simpa [X, a] using empDegree_X3_1 1 Nat.one_pos
    have hd2 : empDegree 1 X 2 = 1 + 2 * a := by simpa [X, a] using empDegree_X3_2 1 Nat.one_pos
    have hstat_ne : statDist 1 X 0 ≠ statDist 1 X 2 := by
      have hw0 : sEps 1 X 0 / Real.sqrt (empDegree 1 X 0) =
          (2 + a * Real.sqrt (2 + a) / Real.sqrt (1 + 2 * a)) / (2 + a) := by
        rw [sEps_apply, Fin.sum_univ_three, qTilde_apply, qTilde_apply, qTilde_apply,
          hd0, hd1, hd2]
        simp only [X, X3, gaussKernel_self, gaussKernel_zero_unitVec0, mul_one]
        change (1 / Real.sqrt (2 + a) + 1 / Real.sqrt (2 + a) + a / Real.sqrt (1 + 2 * a)) /
          Real.sqrt (2 + a) = _
        have h2a : (2 + a : ℝ) ≠ 0 := by positivity
        have hsq2a : Real.sqrt (2 + a) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hsq12a : Real.sqrt (1 + 2 * a) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hsq : Real.sqrt (2 + a) ^ 2 = 2 + a := Real.sq_sqrt (by positivity)
        rw [div_eq_div_iff hsq2a h2a]
        field_simp [hsq2a, hsq12a]
        rw [hsq]
        ring
      have hw2 : sEps 1 X 2 / Real.sqrt (empDegree 1 X 2) =
          (1 + 2 * a * Real.sqrt (1 + 2 * a) / Real.sqrt (2 + a)) / (1 + 2 * a) := by
        rw [sEps_apply, Fin.sum_univ_three, qTilde_apply, qTilde_apply, qTilde_apply,
          hd0, hd1, hd2]
        simp only [X, X3, gaussKernel_self, gaussKernel_unitVec0_zero, mul_one]
        change (a / Real.sqrt (2 + a) + a / Real.sqrt (2 + a) + 1 / Real.sqrt (1 + 2 * a)) /
          Real.sqrt (1 + 2 * a) = _
        set u := Real.sqrt (2 + a)
        set v := Real.sqrt (1 + 2 * a)
        have hu : u ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hv : v ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hv2 : v * v = 1 + 2 * a := Real.mul_self_sqrt (by positivity)
        rw [← hv2]; field_simp [hu, hv]; ring
      have hsum_pos : 0 < ∑ j : Fin 3, sEps 1 X j / Real.sqrt (empDegree 1 X j) := by
        have hj0 : 0 < sEps 1 X 0 / Real.sqrt (empDegree 1 X 0) :=
          div_pos (sEps_pos 1 X 0) (Real.sqrt_pos.mpr (empDegree_pos 1 X 0))
        exact lt_of_lt_of_le hj0 (Finset.single_le_sum (fun j _ ↦
          div_nonneg (sEps_pos 1 X j).le (Real.sqrt_nonneg _)) (Finset.mem_univ 0))
      have hw_ne : sEps 1 X 0 / Real.sqrt (empDegree 1 X 0) ≠
          sEps 1 X 2 / Real.sqrt (empDegree 1 X 2) := by
        rw [hw0, hw2]
        have hsq12_lt : Real.sqrt (1 + 2 * a) < Real.sqrt (2 + a) :=
          Real.sqrt_lt_sqrt (by positivity) (by linarith)
        have h12_pos : 0 < Real.sqrt (1 + 2 * a) := Real.sqrt_pos.mpr (by positivity)
        have h2_pos : 0 < Real.sqrt (2 + a) := Real.sqrt_pos.mpr (by positivity)
        have hratio1 : 1 < Real.sqrt (2 + a) / Real.sqrt (1 + 2 * a) :=
          (one_lt_div h12_pos).mpr hsq12_lt
        have hratio2 : Real.sqrt (1 + 2 * a) / Real.sqrt (2 + a) < 1 :=
          (div_lt_one h2_pos).mpr hsq12_lt
        have hpos_inner : 0 < 3 + (1 + 2 * a) * (Real.sqrt (2 + a) / Real.sqrt (1 + 2 * a)) -
            2 * (2 + a) * (Real.sqrt (1 + 2 * a) / Real.sqrt (2 + a)) := by nlinarith
        have hdiff_pos : 0 <
            (2 + a * Real.sqrt (2 + a) / Real.sqrt (1 + 2 * a)) * (1 + 2 * a) -
            (1 + 2 * a * Real.sqrt (1 + 2 * a) / Real.sqrt (2 + a)) * (2 + a) := by
          calc (2 + a * Real.sqrt (2 + a) / Real.sqrt (1 + 2 * a)) * (1 + 2 * a) -
                (1 + 2 * a * Real.sqrt (1 + 2 * a) / Real.sqrt (2 + a)) * (2 + a)
              = a * (3 + (1 + 2 * a) * (Real.sqrt (2 + a) / Real.sqrt (1 + 2 * a)) -
                  2 * (2 + a) * (Real.sqrt (1 + 2 * a) / Real.sqrt (2 + a))) := by ring
            _ > 0 := mul_pos ha_pos hpos_inner
        intro heq
        have hmul := (div_eq_div_iff (by positivity) (by positivity)).mp heq
        linarith
      intro h02
      rw [statDist_apply, statDist_apply, div_eq_div_iff hsum_pos.ne' hsum_pos.ne',
        mul_left_inj' hsum_pos.ne'] at h02
      exact hw_ne h02
    have hxbar0 : statDist 1 Xbar 0 = 1 / 3 := by
      have h := statDist_Xbar0_eq 1 (N := 3) (d := 1) 0
      simpa only [Xbar, one_div, Nat.cast_ofNat] using h
    have hxbar2 : statDist 1 Xbar 2 = 1 / 3 := by
      have h := statDist_Xbar0_eq 1 (N := 3) (d := 1) 2
      simpa only [Xbar, one_div, Nat.cast_ofNat] using h
    have hnot : ¬ (|statDist 1 X 0 - statDist 1 Xbar 0| = 0 ∧
        |statDist 1 X 2 - statDist 1 Xbar 2| = 0) := by
      rintro ⟨h0, h2⟩
      have he0 : statDist 1 X 0 = 1 / 3 := by linarith [abs_eq_zero.mp h0, hxbar0]
      have he2 : statDist 1 X 2 = 1 / 3 := by linarith [abs_eq_zero.mp h2, hxbar2]
      exact hstat_ne (he0.trans he2.symm)
    have hnonneg : ∀ m : Fin 3, 0 ≤ |statDist 1 X m - statDist 1 Xbar m| := fun _ ↦ abs_nonneg _
    have hsum_nn : 0 ≤ ∑ m : Fin 3, |statDist 1 X m - statDist 1 Xbar m| :=
      Finset.sum_nonneg fun m _ ↦ hnonneg m
    refine lt_of_le_of_ne hsum_nn (fun heq ↦ ?_)
    have hzero : ∀ m ∈ (Finset.univ : Finset (Fin 3)),
        |statDist 1 X m - statDist 1 Xbar m| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ hnonneg m).mp heq.symm
    exact hnot ⟨hzero 0 (Finset.mem_univ _), hzero 2 (Finset.mem_univ _)⟩
  refine ⟨X, Xbar, htendL, hpos, fun hsum ↦ ?_⟩
  have htend0 := hsum.tendsto_atTop_zero
  have htend_shift : Tendsto (fun n : ℕ ↦
      ∑ m : Fin 3, |((markovMat 1 X) ^ (n + 1)) 0 m - ((markovMat 1 Xbar) ^ (n + 1)) 0 m|)
      atTop (𝓝 (∑ m : Fin 3, |statDist 1 X m - statDist 1 Xbar m|)) :=
    htendL.comp (tendsto_add_atTop_nat 1)
  have huniq := tendsto_nhds_unique htend_shift htend0
  linarith

end
end
end Papers.arxiv_2109_02761
