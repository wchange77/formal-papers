module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixuan He, Gesine Reinert, David Wipf,
   Mihai Cucuringu, "Robust Angular Synchronization via Directed Graph Neural Networks",
   arXiv:2310.05842 (v1), https://arxiv.org/abs/2310.05842. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.DirectionalStationarity
public import Papers.arxiv_2310_05842.Defs

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2310_05842.LossStationarity

/-!
# Directional Differentiability and Stationarity of Cycle Losses (`arXiv:2310.05842v1`)

This module extends `Papers.arxiv_2310_05842.LossStationarity` to the `r`-dependent cycle
inconsistency losses from Section 4.3 and Appendix A.1 (`ICLR2024.tex:270-296, 487-495`) of
Yixuan He, Gesine Reinert, David Wipf, and Mihai Cucuringu, *Robust Angular Synchronization via
Directed Graph Neural Networks* (`arXiv:2310.05842v1`), under standard Lean axioms:

1. **Directional derivative calculus and fixed-graph cycle term**:
   neighborhood congruence, finite-sum, product, reciprocal, and `1`-Lipschitz directional
   chain-rule lemmas for `VariationalAnalysis.HasRightDirDerivAt`, together with global directional
   differentiability of `S ↦ (1 / |T|) ∑_{t ∈ T} circleDist (S_{i,j} + S_{j,q} + S_{q,i})`
   (`isDirDifferentiable_sum_circleDist`).
2. **Confidence reweighting under fixed group assignment (`reweightedFixedCycleLoss`)**:
   although limiting-subdifferential chain rules fail for `1 / (1 + M_{i,j})`
   (`ICLR2024.tex:493-494`), right-sided directional derivatives do satisfy a chain rule through
   `normConfidenceMatrix A r` (`hasRightDirDerivAt_reweightedAdj`), yielding directional
   differentiability and unconstrained/`kAngularBox`-constrained directional stationarity of
   `reweightedFixedCycleLoss A g` and `kUpsetLoss A + reweightedFixedCycleLoss A g` whenever active
   reweighted edge weights avoid integer multiples of `2π` (guaranteed automatically when all
   entries satisfy `A i j < 2π / (1 + π)` via `reweightedAdj_lt_two_pi_of_lt`).
3. **Full `r`-dependent `cycleLoss` and `unweightedCycleLoss`**:
   at any `r` satisfying `IsStrictEdgeGroupAssign A r`, `edgeGroupAssign A ·` is locally constant
   on active edges, so `cycleLoss A` agrees near `r` with `reweightedFixedCycleLoss A g` and
   `unweightedCycleLoss A` agrees near `r` with `fixedCycleLoss A g`, yielding `prop:sol`-type
   local-minimum stationarity theorems for both objectives and their sums with `kUpsetLoss A`.

## Main declarations

- `Papers.arxiv_2310_05842.isDirDifferentiable_sum_circleDist`.
- `Papers.arxiv_2310_05842.hasRightDirDerivAt_reweightedAdj`,
  `Papers.arxiv_2310_05842.reweightedAdj_lt_two_pi_of_lt`.
- `Papers.arxiv_2310_05842.isDirDifferentiableAt_reweightedFixedCycleLoss`,
  `Papers.arxiv_2310_05842.prop_sol_reweightedFixedCycleLoss_unconstrained`,
  `Papers.arxiv_2310_05842.prop_sol_reweightedFixedCycleLoss_constrained`,
  `Papers.arxiv_2310_05842.prop_sol_kUpset_add_reweightedFixedCycleLoss_unconstrained`,
  `Papers.arxiv_2310_05842.prop_sol_kUpset_add_reweightedFixedCycleLoss_constrained`.
- `Papers.arxiv_2310_05842.isDirDifferentiableAt_cycleLoss`,
  `Papers.arxiv_2310_05842.prop_sol_cycleLoss_unconstrained`,
  `Papers.arxiv_2310_05842.prop_sol_cycleLoss_constrained`,
  `Papers.arxiv_2310_05842.prop_sol_kUpset_add_cycleLoss_unconstrained`,
  `Papers.arxiv_2310_05842.prop_sol_kUpset_add_cycleLoss_constrained`,
  `Papers.arxiv_2310_05842.prop_sol_cycleLoss_unconstrained_of_lt`,
  `Papers.arxiv_2310_05842.prop_sol_cycleLoss_constrained_of_lt`,
  `Papers.arxiv_2310_05842.prop_sol_kUpset_add_cycleLoss_unconstrained_of_lt`,
  `Papers.arxiv_2310_05842.prop_sol_kUpset_add_cycleLoss_constrained_of_lt`.
- `Papers.arxiv_2310_05842.isDirDifferentiableAt_unweightedCycleLoss`,
  `Papers.arxiv_2310_05842.prop_sol_unweightedCycleLoss_unconstrained`,
  `Papers.arxiv_2310_05842.prop_sol_unweightedCycleLoss_constrained`,
  `Papers.arxiv_2310_05842.prop_sol_kUpset_add_unweightedCycleLoss_unconstrained`,
  `Papers.arxiv_2310_05842.prop_sol_kUpset_add_unweightedCycleLoss_constrained`.

## Source correspondence

Anchored to `ICLR2024.tex` (`arXiv:2310.05842v1`), Section 4.3 and Appendix A.1
(Eqs. (4) and (5), Proposition 3, `ICLR2024.tex:270-296, 487-495`).
-/

public section

namespace Papers.arxiv_2310_05842

open Filter Set
open scoped BigOperators Matrix Matrix.Norms.Frobenius Topology NNReal

/-! ### 1. Directional Derivative Calculus Helpers and Fixed-Graph Cycle Term -/

section CalculusHelpers

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma tendsto_add_smul_right {x v : E} :
    Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
  have hcont : Continuous (fun t : ℝ ↦ x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact (hcont.tendsto' (0 : ℝ) x (by simp)).mono_left nhdsWithin_le_nhds

/-- Congruence of `VariationalAnalysis.HasRightDirDerivAt` under equality on a neighborhood. -/
theorem hasRightDirDerivAt_congr_nhds {f g : E → ℝ} {x v : E} {d : ℝ}
    (hfg : f =ᶠ[𝓝 x] g) (hf : VariationalAnalysis.HasRightDirDerivAt f x v d) :
    VariationalAnalysis.HasRightDirDerivAt g x v d := by
  rw [VariationalAnalysis.hasRightDirDerivAt_iff] at hf ⊢
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (f (x + t • v) - f x) / t = (g (x + t • v) - g x) / t := by
    have hfx : f x = g x := hfg.eq_of_nhds
    filter_upwards [tendsto_add_smul_right.eventually hfg] with t ht
    rw [ht, hfx]
  exact hf.congr' hev

private lemma tendsto_eval_right_of_hasRightDirDerivAt {f : E → ℝ} {x v : E} {d : ℝ}
    (hf : VariationalAnalysis.HasRightDirDerivAt f x v d) :
    Tendsto (fun t : ℝ ↦ f (x + t • v)) (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
  rw [VariationalAnalysis.hasRightDirDerivAt_iff] at hf
  have hmul : Tendsto (fun t : ℝ ↦ t * ((f (x + t • v) - f x) / t)) (𝓝[>] (0 : ℝ))
      (𝓝 (0 * d)) :=
    (continuous_id.tendsto' (0 : ℝ) 0 rfl |>.mono_left nhdsWithin_le_nhds).mul hf
  rw [zero_mul] at hmul
  have hsub : Tendsto (fun t : ℝ ↦ f (x + t • v) - f x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    field_simp [ht.ne']
  simpa only [sub_add_cancel, zero_add] using hsub.add_const (f x)

/-- Finite-sum rule for `VariationalAnalysis.HasRightDirDerivAt`. -/
theorem hasRightDirDerivAt_sum {ι : Type*} (s : Finset ι) (f : ι → E → ℝ) (x v : E)
    (d : ι → ℝ) (hf : ∀ i ∈ s, VariationalAnalysis.HasRightDirDerivAt (f i) x v (d i)) :
    VariationalAnalysis.HasRightDirDerivAt (fun y ↦ ∑ i ∈ s, f i y) x v (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      exact VariationalAnalysis.HasRightDirDerivAt.const (0 : ℝ) x v
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have ha' := hf a (Finset.mem_insert_self a s)
      have hs' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simpa [Finset.sum_insert ha] using ha'.add hs'

/-- Product rule for `VariationalAnalysis.HasRightDirDerivAt`. -/
theorem hasRightDirDerivAt_mul {f₁ f₂ : E → ℝ} {x v : E} {d₁ d₂ : ℝ}
    (h₁ : VariationalAnalysis.HasRightDirDerivAt f₁ x v d₁)
    (h₂ : VariationalAnalysis.HasRightDirDerivAt f₂ x v d₂) :
    VariationalAnalysis.HasRightDirDerivAt (fun y ↦ f₁ y * f₂ y) x v
      (d₁ * f₂ x + f₁ x * d₂) := by
  have hlim₂ := tendsto_eval_right_of_hasRightDirDerivAt h₂
  rw [VariationalAnalysis.hasRightDirDerivAt_iff] at h₁ h₂ ⊢
  have hcomb : Tendsto
      (fun t : ℝ ↦ ((f₁ (x + t • v) - f₁ x) / t) * f₂ (x + t • v) +
        f₁ x * ((f₂ (x + t • v) - f₂ x) / t))
      (𝓝[>] (0 : ℝ)) (𝓝 (d₁ * f₂ x + f₁ x * d₂)) :=
    (h₁.mul hlim₂).add (tendsto_const_nhds.mul h₂)
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have ht0 : t ≠ 0 := ht.ne'
  field_simp [ht0]
  ring

/-- Reciprocal rule for `VariationalAnalysis.HasRightDirDerivAt` at a nonzero value. -/
theorem hasRightDirDerivAt_inv {f : E → ℝ} {x v : E} {d : ℝ} (hfx : f x ≠ 0)
    (hf : VariationalAnalysis.HasRightDirDerivAt f x v d) :
    VariationalAnalysis.HasRightDirDerivAt (fun y ↦ (f y)⁻¹) x v (-d / (f x ^ 2)) := by
  have hlim := tendsto_eval_right_of_hasRightDirDerivAt hf
  have hne : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), f (x + t • v) ≠ 0 :=
    hlim.eventually (isOpen_ne.mem_nhds hfx)
  rw [VariationalAnalysis.hasRightDirDerivAt_iff] at hf ⊢
  have hcomb : Tendsto
      (fun t : ℝ ↦ -((f (x + t • v) - f x) / t) / (f (x + t • v) * f x))
      (𝓝[>] (0 : ℝ)) (𝓝 (-d / (f x * f x))) :=
    (hf.neg).div (hlim.mul tendsto_const_nhds) (mul_ne_zero hfx hfx)
  rw [show f x * f x = f x ^ 2 by ring] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hne] with t (ht : 0 < t) hft
  field_simp [ht.ne', hft, hfx]
  ring

/-- Right-sided directional derivative from right-ray local affinity. -/
theorem hasRightDirDerivAt_of_ray_affine {f : E → ℝ} {x v : E} (a b δ : ℝ)
    (hδ : 0 < δ) (hray : ∀ t ∈ Set.Icc (0 : ℝ) δ, f (x + t • v) = a + b * t) :
    VariationalAnalysis.HasRightDirDerivAt f x v b := by
  have ha : f x = a := by simpa using hray 0 ⟨le_refl 0, hδ.le⟩
  rw [VariationalAnalysis.hasRightDirDerivAt_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  rw [hray t ⟨ht.1.le, ht.2.le⟩, ha]
  have ht0 : t ≠ 0 := ht.1.ne'
  field_simp [ht0]
  ring

/-- Chain rule for `circleDist ∘ g` whenever `g` has a finite right-sided directional derivative. -/
theorem hasRightDirDerivAt_circleDist_comp {g : E → ℝ} {x v : E} {d : ℝ}
    (hg : VariationalAnalysis.HasRightDirDerivAt g x v d) :
    ∃ b : ℝ, VariationalAnalysis.HasRightDirDerivAt (fun y ↦ circleDist (g y)) x v b := by
  obtain ⟨a, b, δ₀, hδ₀, hray⟩ := exists_ray_affine_circleDist (g x) d
  have ha : circleDist (g x) = a := by simpa using hray 0 ⟨le_refl 0, hδ₀.le⟩
  refine ⟨b, ?_⟩
  rw [VariationalAnalysis.hasRightDirDerivAt_iff] at hg ⊢
  have herr : Tendsto (fun t : ℝ ↦ (g (x + t • v) - (g x + t * d)) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hsub : Tendsto (fun t : ℝ ↦ (g (x + t • v) - g x) / t - d)
        (𝓝[>] (0 : ℝ)) (𝓝 (d - d)) := hg.sub_const d
    rw [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    field_simp [ht.ne']
    ring
  have habs_err : Tendsto (fun t : ℝ ↦ |(g (x + t • v) - (g x + t * d)) / t|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using herr.abs
  have hzero : Tendsto
      (fun t : ℝ ↦ (circleDist (g (x + t • v)) - circleDist (g x)) / t - b)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Ioo_mem_nhdsGT hδ₀, habs_err.eventually (gt_mem_nhds hε)] with t ht hbt
    have ht0 : 0 < t := ht.1
    have hray_t : circleDist (g x + t * d) = circleDist (g x) + b * t := by
      rw [hray t ⟨ht0.le, ht.2.le⟩, ha]
    have hlip : |circleDist (g (x + t • v)) - circleDist (g x + t * d)| ≤
        |g (x + t • v) - (g x + t * d)| := by
      simpa [Real.dist_eq, one_mul] using
        lipschitzWith_one_circleDist.dist_le_mul (g (x + t • v)) (g x + t * d)
    have hdiv :
        |(circleDist (g (x + t • v)) - circleDist (g x)) / t - b| ≤
          |(g (x + t • v) - (g x + t * d)) / t| := by
      have h1 : (circleDist (g (x + t • v)) - circleDist (g x)) / t - b =
          (circleDist (g (x + t • v)) - circleDist (g x + t * d)) / t := by
        rw [hray_t]; field_simp [ht0.ne']; ring
      rw [h1, abs_div, abs_div, abs_of_pos ht0]
      exact div_le_div_of_nonneg_right hlip ht0.le
    simpa [Real.dist_eq] using hdiv.trans_lt hbt
  simpa using hzero.add_const b

end CalculusHelpers

/-- As a function of a fixed-support weighted adjacency matrix `S : Matrix (Fin n) (Fin n) ℝ`, the
cycle inconsistency average `(1 / |T|) ∑_{t ∈ T} circleDist (S_{i,j} + S_{j,q} + S_{q,i})` over
any fixed finset `T` of directed 3-cycles is globally right-directionally differentiable
(`ICLR2024.tex:490-491`). -/
theorem isDirDifferentiable_sum_circleDist {n : ℕ} (T : Finset (Fin n × Fin n × Fin n)) :
    VariationalAnalysis.IsDirDifferentiable
      (fun S : Matrix (Fin n) (Fin n) ℝ ↦
        (∑ t ∈ T, circleDist (S t.1 t.2.1 + S t.2.1 t.2.2 + S t.2.2 t.1)) / (T.card : ℝ)) := by
  rw [VariationalAnalysis.isDirDifferentiable_iff]; intro S
  rw [VariationalAnalysis.isDirDifferentiableAt_iff]; intro V
  have hterm : ∀ t ∈ T, ∃ b : ℝ,
      VariationalAnalysis.HasRightDirDerivAt
        (fun X : Matrix (Fin n) (Fin n) ℝ ↦
          circleDist (X t.1 t.2.1 + X t.2.1 t.2.2 + X t.2.2 t.1)) S V b := by
    intro t _
    obtain ⟨a, b, δ₀, hδ₀, hray⟩ := exists_ray_affine_circleDist
      (S t.1 t.2.1 + S t.2.1 t.2.2 + S t.2.2 t.1)
      (V t.1 t.2.1 + V t.2.1 t.2.2 + V t.2.2 t.1)
    refine ⟨b, hasRightDirDerivAt_of_ray_affine a b δ₀ hδ₀ fun u hu ↦ ?_⟩
    have hlin : (S + u • V) t.1 t.2.1 + (S + u • V) t.2.1 t.2.2 + (S + u • V) t.2.2 t.1 =
        (S t.1 t.2.1 + S t.2.1 t.2.2 + S t.2.2 t.1) +
          u * (V t.1 t.2.1 + V t.2.1 t.2.2 + V t.2.2 t.1) := by
      simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hlin]; exact hray u hu
  choose b hb using hterm
  have hsum := hasRightDirDerivAt_sum T
    (fun t (X : Matrix (Fin n) (Fin n) ℝ) ↦
      circleDist (X t.1 t.2.1 + X t.2.1 t.2.2 + X t.2.2 t.1))
    S V (fun t ↦ if ht : t ∈ T then b t ht else 0)
    fun t ht ↦ by split_ifs; exact hb t ht
  refine ⟨(T.card : ℝ)⁻¹ * ∑ t ∈ T, (if ht : t ∈ T then b t ht else 0), ?_⟩
  convert hsum.const_mul (T.card : ℝ)⁻¹ using 1
  ext X; rw [div_eq_inv_mul]

/-! ### 2. Confidence Reweighting and `reweightedFixedCycleLoss` Stationarity -/

private lemma residualMatrix_nonneg_loc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ)
    (i j : Fin n) : 0 ≤ residualMatrix A r i j := by
  by_cases h : A i j = 0
  · simp [residualMatrix_of_eq_zero r h]
  · rw [residualMatrix_of_ne_zero_eq_circleDist r h]; exact circleDist_nonneg _

private lemma kResidualMatrix_nonneg_loc {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) (i j : Fin n) : 0 ≤ kResidualMatrix A r i j := by
  rw [kResidualMatrix_apply, Finset.le_inf'_iff]
  intro l _; rw [kGroupResidualMatrix_apply]; exact residualMatrix_nonneg_loc A _ i j

private lemma kResidualMatrix_le_pi {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) (i j : Fin n) : kResidualMatrix A r i j ≤ Real.pi := by
  rw [kResidualMatrix_apply]
  refine (Finset.inf'_le (fun l : Fin k ↦ kGroupResidualMatrix A r l i j)
    (Finset.mem_univ (0 : Fin k))).trans ?_
  rw [kGroupResidualMatrix_apply]
  by_cases h : A i j = 0
  · simp [residualMatrix_of_eq_zero _ h, Real.pi_nonneg]
  · rw [residualMatrix_of_ne_zero_eq_circleDist _ h]; exact circleDist_le_pi _

private lemma normConfidenceDenom_pos {n k : ℕ} [NeZero k] {A : Matrix (Fin n) (Fin n) ℝ}
    (r : Matrix (Fin n) (Fin k) ℝ) (hnonneg : ∀ i j : Fin n, 0 ≤ A i j)
    (hpos : ∃ i j : Fin n, 0 < A i j) :
    0 < ∑ u : Fin n, ∑ v : Fin n, A u v * rawConfidenceMatrix A r u v := by
  obtain ⟨i₀, j₀, hij⟩ := hpos
  refine Finset.sum_pos' (fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_) ?_
  · by_cases h : A u v = 0
    · simp [h]
    · refine mul_nonneg (hnonneg u v) ?_
      rw [rawConfidenceMatrix_of_ne_zero r h]
      exact div_nonneg zero_le_one (by linarith [kResidualMatrix_nonneg_loc A r u v])
  · refine ⟨i₀, Finset.mem_univ _, Finset.sum_pos' (fun v _ ↦ ?_) ⟨j₀, Finset.mem_univ _, ?_⟩⟩
    · by_cases h : A i₀ v = 0
      · simp [h]
      · refine mul_nonneg (hnonneg i₀ v) ?_
        rw [rawConfidenceMatrix_of_ne_zero r h]
        exact div_nonneg zero_le_one (by linarith [kResidualMatrix_nonneg_loc A r i₀ v])
    · rw [rawConfidenceMatrix_of_ne_zero r hij.ne']
      exact mul_pos hij (div_pos zero_lt_one (by linarith [kResidualMatrix_nonneg_loc A r i₀ j₀]))

private lemma continuous_matrix_entry {n k : ℕ} (i : Fin n) (l : Fin k) :
    Continuous (fun x : Matrix (Fin n) (Fin k) ℝ ↦ x i l) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε, hε, fun {y} hy ↦ ?_⟩
  have hle : |y i l - x i l| ≤ ‖y - x‖ := by
    simpa [Matrix.sub_apply, Real.norm_eq_abs] using
      (Matrix.norm_apply_le_frobenius_norm (y - x) i l)
  simpa [Real.dist_eq, dist_eq_norm] using hle.trans_lt hy

private lemma continuous_kGroupResidualMatrix {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (l : Fin k) (i j : Fin n) :
    Continuous (fun x : Matrix (Fin n) (Fin k) ℝ ↦ kGroupResidualMatrix A x l i j) := by
  by_cases h : A i j = 0
  · simp_rw [kGroupResidualMatrix_apply, residualMatrix_of_eq_zero _ h]
    exact continuous_const
  · simp_rw [kGroupResidualMatrix_apply, residualMatrix_of_ne_zero_eq_circleDist _ h]
    exact lipschitzWith_one_circleDist.continuous.comp
      (((continuous_matrix_entry i l).sub (continuous_matrix_entry j l)).sub continuous_const)

private lemma continuous_finset_inf' {E ι : Type*} [TopologicalSpace E]
    (f : ι → E → ℝ) (hf : ∀ i, Continuous (f i)) (s : Finset ι) (hs : s.Nonempty) :
    Continuous (fun x : E ↦ s.inf' hs fun i ↦ f i x) := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs (by simp)
  | @insert a s ha ih =>
      by_cases hs' : s.Nonempty
      · have hcont := (hf a).min (ih hs')
        refine hcont.congr fun x ↦ ?_
        simp [Finset.inf'_insert hs']
      · obtain rfl : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
        simpa using hf a

private lemma continuous_kResidualMatrix {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    Continuous (fun x : Matrix (Fin n) (Fin k) ℝ ↦ kResidualMatrix A x i j) := by
  simpa [kResidualMatrix_apply] using continuous_finset_inf'
    (fun l (x : Matrix (Fin n) (Fin k) ℝ) ↦ kGroupResidualMatrix A x l i j)
    (fun l ↦ continuous_kGroupResidualMatrix A l i j) Finset.univ Finset.univ_nonempty

private lemma continuous_rawConfidenceMatrix {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    Continuous (fun x : Matrix (Fin n) (Fin k) ℝ ↦ rawConfidenceMatrix A x i j) := by
  by_cases h : A i j = 0
  · simp_rw [rawConfidenceMatrix_of_eq_zero _ h]
    exact continuous_const
  · simp_rw [rawConfidenceMatrix_of_ne_zero _ h, one_div]
    refine Continuous.inv₀ (continuous_const.add (continuous_kResidualMatrix A i j)) fun x ↦ ?_
    linarith [kResidualMatrix_nonneg_loc A x i j]

private lemma continuous_finset_sum_loc {E ι : Type*} [TopologicalSpace E]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : E ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_normConfidenceMatrix {n k : ℕ} [NeZero k] {A : Matrix (Fin n) (Fin n) ℝ}
    (hnonneg : ∀ i j : Fin n, 0 ≤ A i j) (hpos : ∃ i j : Fin n, 0 < A i j) (i j : Fin n) :
    Continuous (fun x : Matrix (Fin n) (Fin k) ℝ ↦ normConfidenceMatrix A x i j) := by
  simp_rw [normConfidenceMatrix_apply]
  refine (continuous_rawConfidenceMatrix A i j).mul
    (continuous_const.div (continuous_finset_sum_loc Finset.univ _ fun u _ ↦
      continuous_finset_sum_loc Finset.univ _ fun v _ ↦
        continuous_const.mul (continuous_rawConfidenceMatrix A u v)) fun x ↦ ?_)
  exact (normConfidenceDenom_pos x hnonneg hpos).ne'

/-- Continuity of `x ↦ reweightedAdj A x i j` on `Matrix (Fin n) (Fin k) ℝ` whenever `A` has
nonnegative entries with at least one positive entry. -/
theorem continuous_reweightedAdj {n k : ℕ} [NeZero k] {A : Matrix (Fin n) (Fin n) ℝ}
    (hnonneg : ∀ i j : Fin n, 0 ≤ A i j) (hpos : ∃ i j : Fin n, 0 < A i j) (i j : Fin n) :
    Continuous (fun x : Matrix (Fin n) (Fin k) ℝ ↦ reweightedAdj A x i j) := by
  simp_rw [reweightedAdj_apply]
  exact continuous_const.mul (continuous_normConfidenceMatrix hnonneg hpos i j)

private lemma hasRightDirDerivAt_kResidualMatrix {n k : ℕ} [NeZero k]
    (A : Matrix (Fin n) (Fin n) ℝ) (r v : Matrix (Fin n) (Fin k) ℝ) (i j : Fin n) :
    ∃ d : ℝ, VariationalAnalysis.HasRightDirDerivAt
      (fun x : Matrix (Fin n) (Fin k) ℝ ↦ kResidualMatrix A x i j) r v d := by
  obtain ⟨a, b, δ, hδ, hray⟩ := kResidualMatrix_ray_affine A r v i j
  exact ⟨b, hasRightDirDerivAt_of_ray_affine a b δ hδ hray⟩

private lemma hasRightDirDerivAt_rawConfidenceMatrix {n k : ℕ} [NeZero k]
    (A : Matrix (Fin n) (Fin n) ℝ) (r v : Matrix (Fin n) (Fin k) ℝ) (i j : Fin n) :
    ∃ d : ℝ, VariationalAnalysis.HasRightDirDerivAt
      (fun x : Matrix (Fin n) (Fin k) ℝ ↦ rawConfidenceMatrix A x i j) r v d := by
  by_cases h : A i j = 0
  · refine ⟨0, ?_⟩
    have hconst : (fun x : Matrix (Fin n) (Fin k) ℝ ↦ rawConfidenceMatrix A x i j) =
        fun _ ↦ 0 := by
      ext x; exact rawConfidenceMatrix_of_eq_zero x h
    rw [hconst]; exact VariationalAnalysis.HasRightDirDerivAt.const 0 r v
  · obtain ⟨d, hd⟩ := hasRightDirDerivAt_kResidualMatrix A r v i j
    have hadd : VariationalAnalysis.HasRightDirDerivAt
        (fun x : Matrix (Fin n) (Fin k) ℝ ↦ 1 + kResidualMatrix A x i j) r v (0 + d) :=
      (VariationalAnalysis.HasRightDirDerivAt.const (1 : ℝ) r v).add hd
    have hpos_denom : 1 + kResidualMatrix A r i j ≠ 0 := by
      linarith [kResidualMatrix_nonneg_loc A r i j]
    have heq : (fun x : Matrix (Fin n) (Fin k) ℝ ↦ rawConfidenceMatrix A x i j) =
        fun x ↦ (1 + kResidualMatrix A x i j)⁻¹ := by
      ext x; rw [rawConfidenceMatrix_of_ne_zero _ h, one_div]
    rw [heq]
    exact ⟨-(0 + d) / (1 + kResidualMatrix A r i j) ^ 2, hasRightDirDerivAt_inv hpos_denom hadd⟩

private lemma hasRightDirDerivAt_normConfidenceMatrix {n k : ℕ} [NeZero k]
    {A : Matrix (Fin n) (Fin n) ℝ} (hnonneg : ∀ i j : Fin n, 0 ≤ A i j)
    (hpos : ∃ i j : Fin n, 0 < A i j) (r v : Matrix (Fin n) (Fin k) ℝ) (i j : Fin n) :
    ∃ d : ℝ, VariationalAnalysis.HasRightDirDerivAt
      (fun x : Matrix (Fin n) (Fin k) ℝ ↦ normConfidenceMatrix A x i j) r v d := by
  have hraw : ∀ u v' : Fin n, ∃ d : ℝ, VariationalAnalysis.HasRightDirDerivAt
      (fun x : Matrix (Fin n) (Fin k) ℝ ↦ rawConfidenceMatrix A x u v') r v d :=
    fun u v' ↦ hasRightDirDerivAt_rawConfidenceMatrix A r v u v'
  choose draw hdraw using hraw
  let denom : Matrix (Fin n) (Fin k) ℝ → ℝ :=
    fun x ↦ ∑ u : Fin n, ∑ v' : Fin n, A u v' * rawConfidenceMatrix A x u v'
  let ddenom : ℝ := ∑ u : Fin n, ∑ v' : Fin n, A u v' * draw u v'
  have hdenom : VariationalAnalysis.HasRightDirDerivAt denom r v ddenom :=
    hasRightDirDerivAt_sum Finset.univ
      (fun u x ↦ ∑ v' : Fin n, A u v' * rawConfidenceMatrix A x u v') r v
      (fun u ↦ ∑ v' : Fin n, A u v' * draw u v') fun u _ ↦
      hasRightDirDerivAt_sum Finset.univ
        (fun v' x ↦ A u v' * rawConfidenceMatrix A x u v') r v
        (fun v' ↦ A u v' * draw u v') fun v' _ ↦ (hdraw u v').const_mul (A u v')
  have hdenom_ne : denom r ≠ 0 := (normConfidenceDenom_pos r hnonneg hpos).ne'
  have hinv := hasRightDirDerivAt_inv hdenom_ne hdenom
  have hscale := hinv.const_mul (∑ u : Fin n, ∑ v' : Fin n, A u v')
  have hprod := hasRightDirDerivAt_mul (hdraw i j) hscale
  have heq : (fun x : Matrix (Fin n) (Fin k) ℝ ↦ normConfidenceMatrix A x i j) =
      fun x ↦ rawConfidenceMatrix A x i j *
        ((∑ u : Fin n, ∑ v' : Fin n, A u v') * (denom x)⁻¹) := by
    ext x; simp only [normConfidenceMatrix_apply, denom, div_eq_mul_inv]
  rw [heq]
  exact ⟨_, hprod⟩

/-- Right-sided directional differentiability of each confidence-reweighted adjacency entry
`x ↦ reweightedAdj A x i j` at every `r` in every direction `v`. -/
theorem hasRightDirDerivAt_reweightedAdj {n k : ℕ} [NeZero k] {A : Matrix (Fin n) (Fin n) ℝ}
    (hnonneg : ∀ i j : Fin n, 0 ≤ A i j) (hpos : ∃ i j : Fin n, 0 < A i j)
    (r v : Matrix (Fin n) (Fin k) ℝ) (i j : Fin n) :
    ∃ d : ℝ, VariationalAnalysis.HasRightDirDerivAt
      (fun x : Matrix (Fin n) (Fin k) ℝ ↦ reweightedAdj A x i j) r v d := by
  obtain ⟨d, hd⟩ := hasRightDirDerivAt_normConfidenceMatrix hnonneg hpos r v i j
  have heq : (fun x : Matrix (Fin n) (Fin k) ℝ ↦ reweightedAdj A x i j) =
      fun x ↦ A i j * normConfidenceMatrix A x i j := by
    ext x; rw [reweightedAdj_apply]
  rw [heq]
  exact ⟨A i j * d, hd.const_mul (A i j)⟩

/-- Positivity of `reweightedAdj A r i j` on any strictly positive edge `0 < A i j`. -/
private lemma reweightedAdj_pos_of_pos {n k : ℕ} [NeZero k] {A : Matrix (Fin n) (Fin n) ℝ}
    (hnonneg : ∀ i j : Fin n, 0 ≤ A i j) (hpos : ∃ i j : Fin n, 0 < A i j)
    (r : Matrix (Fin n) (Fin k) ℝ) {i j : Fin n} (hij : 0 < A i j) :
    0 < reweightedAdj A r i j := by
  rw [reweightedAdj_apply, normConfidenceMatrix_apply]
  have hraw : 0 < rawConfidenceMatrix A r i j := by
    rw [rawConfidenceMatrix_of_ne_zero r hij.ne']
    exact div_pos zero_lt_one (by linarith [kResidualMatrix_nonneg_loc A r i j])
  have hnum : 0 < ∑ u : Fin n, ∑ v : Fin n, A u v := by
    obtain ⟨u₀, v₀, huv₀⟩ := hpos
    exact Finset.sum_pos' (fun u _ ↦ Finset.sum_nonneg fun v _ ↦ hnonneg u v)
      ⟨u₀, Finset.mem_univ _, Finset.sum_pos' (fun v _ ↦ hnonneg u₀ v)
        ⟨v₀, Finset.mem_univ _, huv₀⟩⟩
  exact mul_pos hij (mul_pos hraw (div_pos hnum (normConfidenceDenom_pos r hnonneg hpos)))

/-- Whenever all entries of nonnegative nonzero `A` satisfy `A i j < 2π / (1 + π)`, every active
confidence-reweighted edge weight satisfies `0 < reweightedAdj A r i j < 2π` at every `r`. -/
theorem reweightedAdj_lt_two_pi_of_lt {n k : ℕ} [NeZero k] {A : Matrix (Fin n) (Fin n) ℝ}
    (hnonneg : ∀ i j : Fin n, 0 ≤ A i j) (hpos : ∃ i j : Fin n, 0 < A i j)
    (hsmall : ∀ i j : Fin n, A i j < 2 * Real.pi / (1 + Real.pi))
    (r : Matrix (Fin n) (Fin k) ℝ) (i j : Fin n) :
    reweightedAdj A r i j < 2 * Real.pi := by
  have hpi1 : 0 < 1 + Real.pi := by linarith [Real.pi_pos]
  by_cases h0 : A i j = 0
  · rw [reweightedAdj_apply, h0, zero_mul]; exact Real.two_pi_pos
  · have hij : 0 < A i j := lt_of_le_of_ne (hnonneg i j) (Ne.symm h0)
    have hraw_le : rawConfidenceMatrix A r i j ≤ 1 := by
      rw [rawConfidenceMatrix_of_ne_zero r h0]
      exact div_le_one_of_le₀ (by linarith [kResidualMatrix_nonneg_loc A r i j])
        (by linarith [kResidualMatrix_nonneg_loc A r i j])
    have hdenom_ge : (∑ u : Fin n, ∑ v : Fin n, A u v) / (1 + Real.pi) ≤
        ∑ u : Fin n, ∑ v : Fin n, A u v * rawConfidenceMatrix A r u v := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      by_cases huv : A u v = 0
      · simp [huv]
      · rw [div_eq_mul_inv, rawConfidenceMatrix_of_ne_zero r huv]
        refine mul_le_mul_of_nonneg_left ?_ (hnonneg u v)
        rw [one_div]
        exact inv_anti₀ (by linarith [kResidualMatrix_nonneg_loc A r u v])
          (by linarith [kResidualMatrix_le_pi A r u v])
    have hsum_pos : 0 < ∑ u : Fin n, ∑ v : Fin n, A u v := by
      obtain ⟨u₀, v₀, huv₀⟩ := hpos
      exact Finset.sum_pos' (fun u _ ↦ Finset.sum_nonneg fun v _ ↦ hnonneg u v)
        ⟨u₀, Finset.mem_univ _, Finset.sum_pos' (fun v _ ↦ hnonneg u₀ v)
          ⟨v₀, Finset.mem_univ _, huv₀⟩⟩
    have hdenom_pos := normConfidenceDenom_pos r hnonneg hpos
    have hnorm_le : normConfidenceMatrix A r i j ≤ 1 + Real.pi := by
      rw [normConfidenceMatrix_apply]
      have hfrac : (∑ u : Fin n, ∑ v : Fin n, A u v) /
          (∑ u : Fin n, ∑ v : Fin n, A u v * rawConfidenceMatrix A r u v) ≤ 1 + Real.pi := by
        rw [div_le_iff₀ hdenom_pos]
        calc
          ∑ u : Fin n, ∑ v : Fin n, A u v =
              (1 + Real.pi) * ((∑ u : Fin n, ∑ v : Fin n, A u v) / (1 + Real.pi)) := by
            field_simp [hpi1.ne']
          _ ≤ (1 + Real.pi) * ∑ u : Fin n, ∑ v : Fin n, A u v * rawConfidenceMatrix A r u v :=
            mul_le_mul_of_nonneg_left hdenom_ge hpi1.le
      calc
        rawConfidenceMatrix A r i j *
            ((∑ u : Fin n, ∑ v : Fin n, A u v) /
              (∑ u : Fin n, ∑ v : Fin n, A u v * rawConfidenceMatrix A r u v)) ≤
            1 * (1 + Real.pi) := by
          refine mul_le_mul hraw_le hfrac (div_nonneg hsum_pos.le hdenom_pos.le) zero_le_one
        _ = 1 + Real.pi := one_mul _
    rw [reweightedAdj_apply]
    calc
      A i j * normConfidenceMatrix A r i j ≤ A i j * (1 + Real.pi) :=
        mul_le_mul_of_nonneg_left hnorm_le (hnonneg i j)
      _ < (2 * Real.pi / (1 + Real.pi)) * (1 + Real.pi) :=
        mul_lt_mul_of_pos_right (hsmall i j) hpi1
      _ = 2 * Real.pi := by field_simp [hpi1.ne']

private lemma reweightedAdj_notMem_two_pi_int_of_lt {n k : ℕ} [NeZero k]
    {A : Matrix (Fin n) (Fin n) ℝ} (hnonneg : ∀ i j : Fin n, 0 ≤ A i j)
    (hpos : ∃ i j : Fin n, 0 < A i j)
    (hsmall : ∀ i j : Fin n, A i j < 2 * Real.pi / (1 + Real.pi))
    (r : Matrix (Fin n) (Fin k) ℝ) :
    ∀ i j : Fin n, A i j ≠ 0 →
      reweightedAdj A r i j ∉ Set.range (fun m : ℤ ↦ (m : ℝ) * (2 * Real.pi)) := by
  intro i j hij ⟨m, hm⟩
  have hpos_w := reweightedAdj_pos_of_pos hnonneg hpos r (lt_of_le_of_ne (hnonneg i j) hij.symm)
  have hlt_w := reweightedAdj_lt_two_pi_of_lt hnonneg hpos hsmall r i j
  rw [← hm] at hpos_w hlt_w
  have hm0 : (0 : ℝ) < m := by nlinarith [Real.two_pi_pos]
  have hm1 : (m : ℝ) < 1 := by nlinarith [Real.two_pi_pos]
  have hm0z : (0 : ℤ) < m := Int.cast_pos.mp hm0
  have hm1z : m < 1 := by exact_mod_cast hm1
  omega

private lemma modTwoPi_eq_sub_of_mem_Ioo {x : ℝ} {m : ℤ}
    (hm1 : (m : ℝ) * (2 * Real.pi) < x) (hm2 : x < ((m + 1 : ℤ) : ℝ) * (2 * Real.pi)) :
    modTwoPi x = x - (m : ℝ) * (2 * Real.pi) ∧ 0 < modTwoPi x := by
  have hx0 : 0 < x - (m : ℝ) * (2 * Real.pi) := sub_pos.mpr hm1
  have hx2pi : x - (m : ℝ) * (2 * Real.pi) < 2 * Real.pi := by
    push_cast at hm2; linarith
  have hmod : modTwoPi x = x - (m : ℝ) * (2 * Real.pi) := by
    have hper := modTwoPi_periodic (x - (m : ℝ) * (2 * Real.pi)) m
    rw [sub_add_cancel] at hper
    rw [hper]
    exact modTwoPi_eq_self ⟨hx0.le, hx2pi⟩
  exact ⟨hmod, hmod ▸ hx0⟩

private lemma exists_nhds_modTwoPi_of_notMem {w₀ : ℝ}
    (hw : w₀ ∉ Set.range (fun m : ℤ ↦ (m : ℝ) * (2 * Real.pi))) :
    ∃ m : ℤ, (m : ℝ) * (2 * Real.pi) < w₀ ∧ w₀ < ((m + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
  let m : ℤ := toIcoDiv Real.two_pi_pos 0 w₀
  have hsub : modTwoPi w₀ = w₀ - (m : ℝ) * (2 * Real.pi) := by
    linarith [self_sub_modTwoPi_eq w₀]
  have hmem := modTwoPi_mem_Ico w₀
  have hne : w₀ ≠ (m : ℝ) * (2 * Real.pi) := fun h ↦ hw ⟨m, h.symm⟩
  have hpos : 0 < modTwoPi w₀ :=
    lt_of_le_of_ne hmem.1 (by rw [hsub]; exact (sub_ne_zero.mpr hne).symm)
  refine ⟨m, ?_, ?_⟩
  · linarith [hmem.1, hsub]
  · push_cast; linarith [hmem.2, hsub]

private lemma local_reweightedSkewAdj_of_nowrap {n k : ℕ} [NeZero k]
    {A : Matrix (Fin n) (Fin n) ℝ} (hOne : IsOneSidedAdjacency A)
    (hnonneg : ∀ i j : Fin n, 0 ≤ A i j) (hpos : ∃ i j : Fin n, 0 < A i j)
    {r : Matrix (Fin n) (Fin k) ℝ}
    (hnowrap : ∀ i j : Fin n, A i j ≠ 0 →
      reweightedAdj A r i j ∉ Set.range (fun m : ℤ ↦ (m : ℝ) * (2 * Real.pi)))
    (i j : Fin n) :
    ∃ U ∈ 𝓝 r,
      (∀ x ∈ U, (0 < reweightedSkewAdj A x i j ↔ 0 < reweightedSkewAdj A r i j)) ∧
      (∀ v : Matrix (Fin n) (Fin k) ℝ, ∃ d : ℝ,
        VariationalAnalysis.HasRightDirDerivAt
          (fun x : Matrix (Fin n) (Fin k) ℝ ↦ reweightedSkewAdj A x i j) r v d) := by
  by_cases hij : A i j = 0 ∧ A j i = 0
  · refine ⟨Set.univ, Filter.univ_mem, fun x _ ↦ ?_, fun v ↦ ⟨0, ?_⟩⟩
    · simp [reweightedSkewAdj_apply, reweightedAdj_apply, hij.1, hij.2]
    · have hzero : (fun x : Matrix (Fin n) (Fin k) ℝ ↦ reweightedSkewAdj A x i j) = fun _ ↦ 0 := by
        ext x; simp [reweightedSkewAdj_apply, reweightedAdj_apply, hij.1, hij.2]
      rw [hzero]; exact VariationalAnalysis.HasRightDirDerivAt.const 0 r v
  · have hnot : reweightedAdj A r i j - reweightedAdj A r j i ∉
        Set.range (fun m : ℤ ↦ (m : ℝ) * (2 * Real.pi)) := by
      rcases not_and_or.mp hij with hij0 | hji0
      · have hji : A j i = 0 := ((isOneSidedAdjacency_iff.mp hOne).2 i j).resolve_left hij0
        simpa [reweightedAdj_apply, hji] using hnowrap i j hij0
      · have hij_z : A i j = 0 := ((isOneSidedAdjacency_iff.mp hOne).2 i j).resolve_right hji0
        intro ⟨m, hm⟩
        refine hnowrap j i hji0 ⟨-m, ?_⟩
        have hm' : -reweightedAdj A r j i = (m : ℝ) * (2 * Real.pi) := by
          rw [reweightedAdj_apply, hij_z] at hm
          simpa using hm.symm
        push_cast; linarith
    obtain ⟨m, hm1, hm2⟩ := exists_nhds_modTwoPi_of_notMem hnot
    have hcont : Continuous (fun x : Matrix (Fin n) (Fin k) ℝ ↦
        reweightedAdj A x i j - reweightedAdj A x j i) :=
      (continuous_reweightedAdj hnonneg hpos i j).sub (continuous_reweightedAdj hnonneg hpos j i)
    let U : Set (Matrix (Fin n) (Fin k) ℝ) :=
      {x | (m : ℝ) * (2 * Real.pi) < reweightedAdj A x i j - reweightedAdj A x j i ∧
        reweightedAdj A x i j - reweightedAdj A x j i < ((m + 1 : ℤ) : ℝ) * (2 * Real.pi)}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)
    have hrU : r ∈ U := ⟨hm1, hm2⟩
    refine ⟨U, hU_open.mem_nhds hrU, ?_, ?_⟩
    · intro x hx
      have hx_pos := (modTwoPi_eq_sub_of_mem_Ioo hx.1 hx.2).2
      have hr_pos := (modTwoPi_eq_sub_of_mem_Ioo hm1 hm2).2
      simp only [reweightedSkewAdj_apply]
      exact iff_of_true hx_pos hr_pos
    · intro v
      obtain ⟨d₁, hd₁⟩ := hasRightDirDerivAt_reweightedAdj hnonneg hpos r v i j
      obtain ⟨d₂, hd₂⟩ := hasRightDirDerivAt_reweightedAdj hnonneg hpos r v j i
      have hdiff := (hd₁.sub hd₂).sub (VariationalAnalysis.HasRightDirDerivAt.const
        ((m : ℝ) * (2 * Real.pi)) r v)
      refine ⟨d₁ - d₂ - 0, hasRightDirDerivAt_congr_nhds ?_ hdiff⟩
      filter_upwards [hU_open.mem_nhds hrU] with x hx
      rw [reweightedSkewAdj_apply]
      exact ((modTwoPi_eq_sub_of_mem_Ioo hx.1 hx.2).1).symm

private lemma activeTriangles_eq_of_pos_iff {n : ℕ} {B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    (hnonneg₁ : ∀ u v : Fin n, 0 ≤ B₁ u v) (hnonneg₂ : ∀ u v : Fin n, 0 ≤ B₂ u v)
    (hiff : ∀ u v : Fin n, 0 < B₁ u v ↔ 0 < B₂ u v) :
    activeTriangles B₁ = activeTriangles B₂ := by
  ext t
  simp only [mem_activeTriangles_iff]
  have h1 : 0 < B₁ t.1 t.2.1 * B₁ t.2.1 t.2.2 * B₁ t.2.2 t.1 ↔
      0 < B₁ t.1 t.2.1 ∧ 0 < B₁ t.2.1 t.2.2 ∧ 0 < B₁ t.2.2 t.1 := by
    constructor
    · intro h
      have ha := hnonneg₁ t.1 t.2.1
      have hb := hnonneg₁ t.2.1 t.2.2
      have hc := hnonneg₁ t.2.2 t.1
      rcases ha.eq_or_lt with h0 | ha'
      · simp [← h0] at h
      rcases hb.eq_or_lt with h0 | hb'
      · simp [← h0] at h
      rcases hc.eq_or_lt with h0 | hc'
      · simp [← h0] at h
      exact ⟨ha', hb', hc'⟩
    · rintro ⟨ha, hb, hc⟩; exact mul_pos (mul_pos ha hb) hc
  have h2 : 0 < B₂ t.1 t.2.1 * B₂ t.2.1 t.2.2 * B₂ t.2.2 t.1 ↔
      0 < B₂ t.1 t.2.1 ∧ 0 < B₂ t.2.1 t.2.2 ∧ 0 < B₂ t.2.2 t.1 := by
    constructor
    · intro h
      have ha := hnonneg₂ t.1 t.2.1
      have hb := hnonneg₂ t.2.1 t.2.2
      have hc := hnonneg₂ t.2.2 t.1
      rcases ha.eq_or_lt with h0 | ha'
      · simp [← h0] at h
      rcases hb.eq_or_lt with h0 | hb'
      · simp [← h0] at h
      rcases hc.eq_or_lt with h0 | hc'
      · simp [← h0] at h
      exact ⟨ha', hb', hc'⟩
    · rintro ⟨ha, hb, hc⟩; exact mul_pos (mul_pos ha hb) hc
  rw [h1, h2, hiff, hiff, hiff]

private lemma reweightedFixedGroupAdj_nonneg {n k : ℕ} [NeZero k]
    (A : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → Fin n → Fin k) (r : Matrix (Fin n) (Fin k) ℝ)
    (l : Fin k) (i j : Fin n) : 0 ≤ reweightedFixedGroupAdj A g r l i j := by
  rw [reweightedFixedGroupAdj_apply]
  split_ifs
  · rw [reweightedSkewAdj_apply]; exact modTwoPi_nonneg _
  · exact le_refl 0

/-- Directional differentiability at `r` of the confidence-reweighted cycle loss
`reweightedFixedCycleLoss A g` under fixed edge-to-group assignment `g`, provided active
reweighted edge weights `reweightedAdj A r i j` avoid integer multiples of `2π`. -/
theorem isDirDifferentiableAt_reweightedFixedCycleLoss {n k : ℕ} [NeZero k]
    {A : Matrix (Fin n) (Fin n) ℝ} (hOne : IsOneSidedAdjacency A)
    (hnonneg : ∀ i j : Fin n, 0 ≤ A i j) (hpos : ∃ i j : Fin n, 0 < A i j)
    (g : Fin n → Fin n → Fin k) {r : Matrix (Fin n) (Fin k) ℝ}
    (hnowrap : ∀ i j : Fin n, A i j ≠ 0 →
      reweightedAdj A r i j ∉ Set.range (fun m : ℤ ↦ (m : ℝ) * (2 * Real.pi))) :
    VariationalAnalysis.IsDirDifferentiableAt (reweightedFixedCycleLoss A g) r := by
  have hloc := fun i j ↦ local_reweightedSkewAdj_of_nowrap hOne hnonneg hpos hnowrap i j
  choose U hU_nhds hU_pos hU_deriv using hloc
  have hUall : (⋂ p : Fin n × Fin n, U p.1 p.2) ∈ 𝓝 r :=
    Filter.iInter_mem.mpr fun p ↦ hU_nhds p.1 p.2
  have hgroup : ∀ l : Fin k, VariationalAnalysis.IsDirDifferentiableAt
      (fun x : Matrix (Fin n) (Fin k) ℝ ↦ reweightedFixedGroupCycleLoss A g x l) r := by
    intro l
    rw [VariationalAnalysis.isDirDifferentiableAt_iff]; intro v
    let T := activeTriangles (reweightedFixedGroupAdj A g r l)
    have hactive : ∀ᶠ x in 𝓝 r,
        activeTriangles (reweightedFixedGroupAdj A g x l) = T := by
      filter_upwards [hUall] with x hx
      refine activeTriangles_eq_of_pos_iff
        (reweightedFixedGroupAdj_nonneg A g x l) (reweightedFixedGroupAdj_nonneg A g r l)
        fun i j ↦ ?_
      simp only [reweightedFixedGroupAdj_apply]
      split_ifs
      · exact hU_pos i j x (Set.mem_iInter.mp hx (i, j))
      · rfl
    have hadj_deriv : ∀ i j : Fin n, ∃ d : ℝ, VariationalAnalysis.HasRightDirDerivAt
        (fun x : Matrix (Fin n) (Fin k) ℝ ↦ reweightedFixedGroupAdj A g x l i j) r v d := by
      intro i j
      by_cases hg : g i j = l
      · obtain ⟨d, hd⟩ := hU_deriv i j v
        refine ⟨d, ?_⟩
        convert hd using 1
        ext x; simp [reweightedFixedGroupAdj_apply, hg]
      · refine ⟨0, ?_⟩
        have hzero : (fun x : Matrix (Fin n) (Fin k) ℝ ↦
            reweightedFixedGroupAdj A g x l i j) = fun _ ↦ 0 := by
          ext x; simp [reweightedFixedGroupAdj_apply, hg]
        rw [hzero]; exact VariationalAnalysis.HasRightDirDerivAt.const 0 r v
    choose dadj hdadj using hadj_deriv
    have hterm : ∀ t ∈ T, ∃ b : ℝ, VariationalAnalysis.HasRightDirDerivAt
        (fun x : Matrix (Fin n) (Fin k) ℝ ↦
          circleDist (reweightedFixedGroupAdj A g x l t.1 t.2.1 +
            reweightedFixedGroupAdj A g x l t.2.1 t.2.2 +
            reweightedFixedGroupAdj A g x l t.2.2 t.1)) r v b := by
      intro t _
      have harg := (hdadj t.1 t.2.1).add (hdadj t.2.1 t.2.2) |>.add (hdadj t.2.2 t.1)
      exact hasRightDirDerivAt_circleDist_comp harg
    choose bt hbt using hterm
    have hsum := hasRightDirDerivAt_sum T
      (fun t (x : Matrix (Fin n) (Fin k) ℝ) ↦
        circleDist (reweightedFixedGroupAdj A g x l t.1 t.2.1 +
          reweightedFixedGroupAdj A g x l t.2.1 t.2.2 +
          reweightedFixedGroupAdj A g x l t.2.2 t.1))
      r v (fun t ↦ if ht : t ∈ T then bt t ht else 0)
      fun t ht ↦ by split_ifs; exact hbt t ht
    have hscaled := hsum.const_mul (T.card : ℝ)⁻¹
    refine ⟨_, hasRightDirDerivAt_congr_nhds ?_ hscaled⟩
    filter_upwards [hactive] with x hx
    rw [reweightedFixedGroupCycleLoss_def, div_eq_inv_mul, ← hx]
  rw [VariationalAnalysis.isDirDifferentiableAt_iff]; intro v
  choose dl hdl using fun l : Fin k ↦
    VariationalAnalysis.isDirDifferentiableAt_iff.mp (hgroup l) v
  have hsum := hasRightDirDerivAt_sum Finset.univ
    (fun l (x : Matrix (Fin n) (Fin k) ℝ) ↦ reweightedFixedGroupCycleLoss A g x l) r v dl
    fun l _ ↦ hdl l
  refine ⟨(k : ℝ)⁻¹ * ∑ l : Fin k, dl l, ?_⟩
  convert hsum.const_mul (k : ℝ)⁻¹ using 1
  ext x; rw [reweightedFixedCycleLoss_def, div_eq_inv_mul]

private lemma box_constrained_stationarity_and_charIndicator {n k : ℕ}
    {f : Matrix (Fin n) (Fin k) ℝ → ℝ} {r : Matrix (Fin n) (Fin k) ℝ}
    (hr : r ∈ kAngularBox n k)
    (hdiff : VariationalAnalysis.IsDirDifferentiableAt f r)
    (hmin : IsLocalMinOn f (kAngularBox n k) r) :
    VariationalAnalysis.IsDirStationaryOn f (kAngularBox n k) r ∧
      ∀ d : Matrix (Fin n) (Fin k) ℝ, ∃ v : EReal,
        VariationalAnalysis.HasRightDirDerivAtEReal
          (fun x : Matrix (Fin n) (Fin k) ℝ ↦
            ((f x : ℝ) : EReal) + VariationalAnalysis.charIndicator (kAngularBox n k) x)
          r d v ∧ 0 ≤ v := by
  have hstat := VariationalAnalysis.IsLocalMinOn.isDirStationaryOn
    (convex_kAngularBox n k) hr hmin
    fun v _ ↦ VariationalAnalysis.isDirDifferentiableAt_iff.mp hdiff v
  exact ⟨hstat, (VariationalAnalysis.isDirStationaryOn_iff_charIndicator_nonneg
    (convex_kAngularBox n k) hr hdiff).mp hstat⟩

private lemma isDirDifferentiableAt_kUpset_add {n k : ℕ} [NeZero k]
    (A : Matrix (Fin n) (Fin n) ℝ) {f : Matrix (Fin n) (Fin k) ℝ → ℝ}
    {r : Matrix (Fin n) (Fin k) ℝ}
    (hf : VariationalAnalysis.IsDirDifferentiableAt f r) :
    VariationalAnalysis.IsDirDifferentiableAt
      (fun x : Matrix (Fin n) (Fin k) ℝ ↦ kUpsetLoss A x + f x) r := by
  rw [VariationalAnalysis.isDirDifferentiableAt_iff]; intro v
  obtain ⟨d₁, hd₁⟩ := VariationalAnalysis.isDirDifferentiableAt_iff.mp
    (VariationalAnalysis.isDirDifferentiable_iff.mp (isDirDifferentiable_kUpsetLoss A) r) v
  obtain ⟨d₂, hd₂⟩ := VariationalAnalysis.isDirDifferentiableAt_iff.mp hf v
  exact ⟨d₁ + d₂, hd₁.add hd₂⟩

/-- Every unconstrained local minimizer of `reweightedFixedCycleLoss A g` (retaining `r`-dependent
confidence reweighting under fixed `g`) at a non-wrap-around point `r` is an unconstrained
directional stationary point. -/
theorem prop_sol_reweightedFixedCycleLoss_unconstrained {n k : ℕ} [NeZero k]
    {A : Matrix (Fin n) (Fin n) ℝ} (hOne : IsOneSidedAdjacency A)
    (hnonneg : ∀ i j : Fin n, 0 ≤ A i j) (hpos : ∃ i j : Fin n, 0 < A i j)
    (g : Fin n → Fin n → Fin k) (r : Matrix (Fin n) (Fin k) ℝ)
    (hnowrap : ∀ i j : Fin n, A i j ≠ 0 →
      reweightedAdj A r i j ∉ Set.range (fun m : ℤ ↦ (m : ℝ) * (2 * Real.pi)))
    (hmin : IsLocalMin (reweightedFixedCycleLoss A g) r) :
    VariationalAnalysis.IsDirStationary (reweightedFixedCycleLoss A g) r :=
  VariationalAnalysis.IsLocalMin.isDirStationary hmin
    (isDirDifferentiableAt_reweightedFixedCycleLoss hOne hnonneg hpos g hnowrap)

/-- Every constrained local minimizer of `reweightedFixedCycleLoss A g` on `kAngularBox n k` at a
non-wrap-around point `r` is a constrained directional stationary point on `kAngularBox n k`. -/
theorem prop_sol_reweightedFixedCycleLoss_constrained {n k : ℕ} [NeZero k]
    {A : Matrix (Fin n) (Fin n) ℝ} (hOne : IsOneSidedAdjacency A)
    (hnonneg : ∀ i j : Fin n, 0 ≤ A i j) (hpos : ∃ i j : Fin n, 0 < A i j)
    (g : Fin n → Fin n → Fin k) {r : Matrix (Fin n) (Fin k) ℝ} (hr : r ∈ kAngularBox n k)
    (hnowrap : ∀ i j : Fin n, A i j ≠ 0 →
      reweightedAdj A r i j ∉ Set.range (fun m : ℤ ↦ (m : ℝ) * (2 * Real.pi)))
    (hmin : IsLocalMinOn (reweightedFixedCycleLoss A g) (kAngularBox n k) r) :
    VariationalAnalysis.IsDirStationaryOn (reweightedFixedCycleLoss A g) (kAngularBox n k) r ∧
      ∀ d : Matrix (Fin n) (Fin k) ℝ, ∃ v : EReal,
        VariationalAnalysis.HasRightDirDerivAtEReal
          (fun x : Matrix (Fin n) (Fin k) ℝ ↦
            ((reweightedFixedCycleLoss A g x : ℝ) : EReal) +
              VariationalAnalysis.charIndicator (kAngularBox n k) x) r d v ∧ 0 ≤ v :=
  box_constrained_stationarity_and_charIndicator hr
    (isDirDifferentiableAt_reweightedFixedCycleLoss hOne hnonneg hpos g hnowrap) hmin

/-- Every unconstrained local minimizer of `kUpsetLoss A + reweightedFixedCycleLoss A g` at a
non-wrap-around point `r` is an unconstrained directional stationary point. -/
theorem prop_sol_kUpset_add_reweightedFixedCycleLoss_unconstrained {n k : ℕ} [NeZero k]
    {A : Matrix (Fin n) (Fin n) ℝ} (hOne : IsOneSidedAdjacency A)
    (hnonneg : ∀ i j : Fin n, 0 ≤ A i j) (hpos : ∃ i j : Fin n, 0 < A i j)
    (g : Fin n → Fin n → Fin k) (r : Matrix (Fin n) (Fin k) ℝ)
    (hnowrap : ∀ i j : Fin n, A i j ≠ 0 →
      reweightedAdj A r i j ∉ Set.range (fun m : ℤ ↦ (m : ℝ) * (2 * Real.pi)))
    (hmin : IsLocalMin (fun x : Matrix (Fin n) (Fin k) ℝ ↦
      kUpsetLoss A x + reweightedFixedCycleLoss A g x) r) :
    VariationalAnalysis.IsDirStationary
      (fun x : Matrix (Fin n) (Fin k) ℝ ↦ kUpsetLoss A x + reweightedFixedCycleLoss A g x) r :=
  VariationalAnalysis.IsLocalMin.isDirStationary hmin
    (isDirDifferentiableAt_kUpset_add A
      (isDirDifferentiableAt_reweightedFixedCycleLoss hOne hnonneg hpos g hnowrap))

/-- Every constrained local minimizer of `kUpsetLoss A + reweightedFixedCycleLoss A g` on
`kAngularBox n k` at a non-wrap-around point `r` is a constrained directional stationary point on
`kAngularBox n k`. -/
theorem prop_sol_kUpset_add_reweightedFixedCycleLoss_constrained {n k : ℕ} [NeZero k]
    {A : Matrix (Fin n) (Fin n) ℝ} (hOne : IsOneSidedAdjacency A)
    (hnonneg : ∀ i j : Fin n, 0 ≤ A i j) (hpos : ∃ i j : Fin n, 0 < A i j)
    (g : Fin n → Fin n → Fin k) {r : Matrix (Fin n) (Fin k) ℝ} (hr : r ∈ kAngularBox n k)
    (hnowrap : ∀ i j : Fin n, A i j ≠ 0 →
      reweightedAdj A r i j ∉ Set.range (fun m : ℤ ↦ (m : ℝ) * (2 * Real.pi)))
    (hmin : IsLocalMinOn (fun x : Matrix (Fin n) (Fin k) ℝ ↦
      kUpsetLoss A x + reweightedFixedCycleLoss A g x) (kAngularBox n k) r) :
    VariationalAnalysis.IsDirStationaryOn
      (fun x : Matrix (Fin n) (Fin k) ℝ ↦ kUpsetLoss A x + reweightedFixedCycleLoss A g x)
      (kAngularBox n k) r ∧
      ∀ d : Matrix (Fin n) (Fin k) ℝ, ∃ v : EReal,
        VariationalAnalysis.HasRightDirDerivAtEReal
          (fun x : Matrix (Fin n) (Fin k) ℝ ↦
            (((kUpsetLoss A x + reweightedFixedCycleLoss A g x : ℝ) : EReal) +
              VariationalAnalysis.charIndicator (kAngularBox n k) x)) r d v ∧ 0 ≤ v :=
  box_constrained_stationarity_and_charIndicator hr
    (isDirDifferentiableAt_kUpset_add A
      (isDirDifferentiableAt_reweightedFixedCycleLoss hOne hnonneg hpos g hnowrap)) hmin

/-! ### 3. Full `cycleLoss` and Unweighted `unweightedCycleLoss` under `IsStrictEdgeGroupAssign` -/

private lemma eventually_edgeGroupAssign_eq_of_isStrict {n k : ℕ} [NeZero k]
    {A : Matrix (Fin n) (Fin n) ℝ} {r : Matrix (Fin n) (Fin k) ℝ}
    (hstrict : IsStrictEdgeGroupAssign A r) :
    ∀ᶠ x : Matrix (Fin n) (Fin k) ℝ in 𝓝 r,
      ∀ i j : Fin n, A i j ≠ 0 ∨ A j i ≠ 0 → edgeGroupAssign A x i j = edgeGroupAssign A r i j := by
  let score : Fin n → Fin n → Fin k → Matrix (Fin n) (Fin k) ℝ → ℝ := fun i j l x ↦
    kGroupResidualMatrix A x l i j + kGroupResidualMatrix A x l j i
  have hcont : ∀ i j : Fin n, ∀ l : Fin k, Continuous (score i j l) := fun i j l ↦
    (continuous_kGroupResidualMatrix A l i j).add (continuous_kGroupResidualMatrix A l j i)
  have hpair : ∀ i j : Fin n, ∀ l : Fin k, ∀ᶠ x in 𝓝 r,
      (A i j ≠ 0 ∨ A j i ≠ 0) → l ≠ edgeGroupAssign A r i j →
        score i j (edgeGroupAssign A r i j) x < score i j l x := by
    intro i j l
    by_cases hact : A i j ≠ 0 ∨ A j i ≠ 0
    · by_cases hl : l = edgeGroupAssign A r i j
      · exact Filter.Eventually.of_forall fun _ _ hne ↦ absurd hl hne
      · have hlt := (isStrictEdgeGroupAssign_iff.mp hstrict) i j hact l hl
        have hopen : IsOpen {x | score i j (edgeGroupAssign A r i j) x < score i j l x} :=
          isOpen_lt (hcont i j (edgeGroupAssign A r i j)) (hcont i j l)
        filter_upwards [hopen.mem_nhds hlt] with x hx _ _
        exact hx
    · exact Filter.Eventually.of_forall fun _ hact' _ ↦ absurd hact' hact
  have hall : ∀ᶠ x in 𝓝 r, ∀ i j : Fin n, ∀ l : Fin k,
      (A i j ≠ 0 ∨ A j i ≠ 0) → l ≠ edgeGroupAssign A r i j →
        score i j (edgeGroupAssign A r i j) x < score i j l x := by
    simpa [Filter.eventually_all] using hpair
  filter_upwards [hall] with x hx i j hact
  by_contra hne
  have hlt := hx i j (edgeGroupAssign A x i j) hact hne
  have hle := edgeGroupAssign_score_le A x i j (edgeGroupAssign A r i j)
  exact hlt.not_ge hle

private lemma eventually_cycleLoss_eq_reweightedFixedCycleLoss {n k : ℕ} [NeZero k]
    {A : Matrix (Fin n) (Fin n) ℝ} {r : Matrix (Fin n) (Fin k) ℝ}
    (hstrict : IsStrictEdgeGroupAssign A r) :
    cycleLoss A =ᶠ[𝓝 r] reweightedFixedCycleLoss A (edgeGroupAssign A r) := by
  filter_upwards [eventually_edgeGroupAssign_eq_of_isStrict hstrict] with x hx
  have hadj : ∀ l : Fin k,
      groupReweightedAdj A x l = reweightedFixedGroupAdj A (edgeGroupAssign A r) x l := by
    intro l; ext i j
    simp only [groupReweightedAdj_apply, reweightedFixedGroupAdj_apply]
    by_cases hact : A i j ≠ 0 ∨ A j i ≠ 0
    · rw [hx i j hact]
    · push Not at hact
      simp [reweightedSkewAdj_apply, reweightedAdj_apply, hact.1, hact.2]
  rw [cycleLoss_def, reweightedFixedCycleLoss_def]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [groupCycleLoss_def, reweightedFixedGroupCycleLoss_def, groupTriangles_def]
  simp_rw [triangleAngleSum_apply, hadj l]

/-- Directional differentiability at `r` of the full `r`-dependent `cycleLoss A` whenever
`IsStrictEdgeGroupAssign A r` holds and active reweighted edge weights avoid `2πℤ`. -/
theorem isDirDifferentiableAt_cycleLoss {n k : ℕ} [NeZero k]
    {A : Matrix (Fin n) (Fin n) ℝ} (hOne : IsOneSidedAdjacency A)
    (hnonneg : ∀ i j : Fin n, 0 ≤ A i j) (hpos : ∃ i j : Fin n, 0 < A i j)
    {r : Matrix (Fin n) (Fin k) ℝ} (hstrict : IsStrictEdgeGroupAssign A r)
    (hnowrap : ∀ i j : Fin n, A i j ≠ 0 →
      reweightedAdj A r i j ∉ Set.range (fun m : ℤ ↦ (m : ℝ) * (2 * Real.pi))) :
    VariationalAnalysis.IsDirDifferentiableAt (cycleLoss A) r := by
  rw [VariationalAnalysis.isDirDifferentiableAt_iff]; intro v
  obtain ⟨d, hd⟩ := VariationalAnalysis.isDirDifferentiableAt_iff.mp
    (isDirDifferentiableAt_reweightedFixedCycleLoss hOne hnonneg hpos
      (edgeGroupAssign A r) hnowrap) v
  exact ⟨d, hasRightDirDerivAt_congr_nhds
    (eventually_cycleLoss_eq_reweightedFixedCycleLoss hstrict).symm hd⟩

/-- Small-weight directional differentiability at `r` of the full `r`-dependent `cycleLoss A`
under `IsStrictEdgeGroupAssign A r` and `∀ i j, A i j < 2π / (1 + π)`. -/
theorem isDirDifferentiableAt_cycleLoss_of_lt {n k : ℕ} [NeZero k]
    {A : Matrix (Fin n) (Fin n) ℝ} (hOne : IsOneSidedAdjacency A)
    (hnonneg : ∀ i j : Fin n, 0 ≤ A i j) (hpos : ∃ i j : Fin n, 0 < A i j)
    (hsmall : ∀ i j : Fin n, A i j < 2 * Real.pi / (1 + Real.pi))
    {r : Matrix (Fin n) (Fin k) ℝ} (hstrict : IsStrictEdgeGroupAssign A r) :
    VariationalAnalysis.IsDirDifferentiableAt (cycleLoss A) r :=
  isDirDifferentiableAt_cycleLoss hOne hnonneg hpos hstrict
    (reweightedAdj_notMem_two_pi_int_of_lt hnonneg hpos hsmall r)

/-- Every unconstrained local minimizer of the full `r`-dependent `cycleLoss A` satisfying
`IsStrictEdgeGroupAssign A r` and the non-wrap-around condition is an unconstrained directional
stationary point. -/
theorem prop_sol_cycleLoss_unconstrained {n k : ℕ} [NeZero k]
    {A : Matrix (Fin n) (Fin n) ℝ} (hOne : IsOneSidedAdjacency A)
    (hnonneg : ∀ i j : Fin n, 0 ≤ A i j) (hpos : ∃ i j : Fin n, 0 < A i j)
    {r : Matrix (Fin n) (Fin k) ℝ} (hstrict : IsStrictEdgeGroupAssign A r)
    (hnowrap : ∀ i j : Fin n, A i j ≠ 0 →
      reweightedAdj A r i j ∉ Set.range (fun m : ℤ ↦ (m : ℝ) * (2 * Real.pi)))
    (hmin : IsLocalMin (cycleLoss A) r) :
    VariationalAnalysis.IsDirStationary (cycleLoss A) r :=
  VariationalAnalysis.IsLocalMin.isDirStationary hmin
    (isDirDifferentiableAt_cycleLoss hOne hnonneg hpos hstrict hnowrap)

/-- Every constrained local minimizer of the full `r`-dependent `cycleLoss A` on `kAngularBox n k`
satisfying `IsStrictEdgeGroupAssign A r` and the non-wrap-around condition is a constrained
directional stationary point on `kAngularBox n k`. -/
theorem prop_sol_cycleLoss_constrained {n k : ℕ} [NeZero k]
    {A : Matrix (Fin n) (Fin n) ℝ} (hOne : IsOneSidedAdjacency A)
    (hnonneg : ∀ i j : Fin n, 0 ≤ A i j) (hpos : ∃ i j : Fin n, 0 < A i j)
    {r : Matrix (Fin n) (Fin k) ℝ} (hr : r ∈ kAngularBox n k)
    (hstrict : IsStrictEdgeGroupAssign A r)
    (hnowrap : ∀ i j : Fin n, A i j ≠ 0 →
      reweightedAdj A r i j ∉ Set.range (fun m : ℤ ↦ (m : ℝ) * (2 * Real.pi)))
    (hmin : IsLocalMinOn (cycleLoss A) (kAngularBox n k) r) :
    VariationalAnalysis.IsDirStationaryOn (cycleLoss A) (kAngularBox n k) r ∧
      ∀ d : Matrix (Fin n) (Fin k) ℝ, ∃ v : EReal,
        VariationalAnalysis.HasRightDirDerivAtEReal
          (fun x : Matrix (Fin n) (Fin k) ℝ ↦
            ((cycleLoss A x : ℝ) : EReal) +
              VariationalAnalysis.charIndicator (kAngularBox n k) x) r d v ∧ 0 ≤ v :=
  box_constrained_stationarity_and_charIndicator hr
    (isDirDifferentiableAt_cycleLoss hOne hnonneg hpos hstrict hnowrap) hmin

/-- Every unconstrained local minimizer of the full `r`-dependent `kUpsetLoss A + cycleLoss A`
satisfying `IsStrictEdgeGroupAssign A r` and the non-wrap-around condition is an unconstrained
directional stationary point. -/
theorem prop_sol_kUpset_add_cycleLoss_unconstrained {n k : ℕ} [NeZero k]
    {A : Matrix (Fin n) (Fin n) ℝ} (hOne : IsOneSidedAdjacency A)
    (hnonneg : ∀ i j : Fin n, 0 ≤ A i j) (hpos : ∃ i j : Fin n, 0 < A i j)
    {r : Matrix (Fin n) (Fin k) ℝ} (hstrict : IsStrictEdgeGroupAssign A r)
    (hnowrap : ∀ i j : Fin n, A i j ≠ 0 →
      reweightedAdj A r i j ∉ Set.range (fun m : ℤ ↦ (m : ℝ) * (2 * Real.pi)))
    (hmin : IsLocalMin (fun x : Matrix (Fin n) (Fin k) ℝ ↦ kUpsetLoss A x + cycleLoss A x) r) :
    VariationalAnalysis.IsDirStationary
      (fun x : Matrix (Fin n) (Fin k) ℝ ↦ kUpsetLoss A x + cycleLoss A x) r :=
  VariationalAnalysis.IsLocalMin.isDirStationary hmin
    (isDirDifferentiableAt_kUpset_add A
      (isDirDifferentiableAt_cycleLoss hOne hnonneg hpos hstrict hnowrap))

/-- Every constrained local minimizer of the full `r`-dependent `kUpsetLoss A + cycleLoss A` on
`kAngularBox n k` satisfying `IsStrictEdgeGroupAssign A r` and the non-wrap-around condition is a
constrained directional stationary point on `kAngularBox n k`. -/
theorem prop_sol_kUpset_add_cycleLoss_constrained {n k : ℕ} [NeZero k]
    {A : Matrix (Fin n) (Fin n) ℝ} (hOne : IsOneSidedAdjacency A)
    (hnonneg : ∀ i j : Fin n, 0 ≤ A i j) (hpos : ∃ i j : Fin n, 0 < A i j)
    {r : Matrix (Fin n) (Fin k) ℝ} (hr : r ∈ kAngularBox n k)
    (hstrict : IsStrictEdgeGroupAssign A r)
    (hnowrap : ∀ i j : Fin n, A i j ≠ 0 →
      reweightedAdj A r i j ∉ Set.range (fun m : ℤ ↦ (m : ℝ) * (2 * Real.pi)))
    (hmin : IsLocalMinOn (fun x : Matrix (Fin n) (Fin k) ℝ ↦ kUpsetLoss A x + cycleLoss A x)
      (kAngularBox n k) r) :
    VariationalAnalysis.IsDirStationaryOn
      (fun x : Matrix (Fin n) (Fin k) ℝ ↦ kUpsetLoss A x + cycleLoss A x)
      (kAngularBox n k) r ∧
      ∀ d : Matrix (Fin n) (Fin k) ℝ, ∃ v : EReal,
        VariationalAnalysis.HasRightDirDerivAtEReal
          (fun x : Matrix (Fin n) (Fin k) ℝ ↦
            (((kUpsetLoss A x + cycleLoss A x : ℝ) : EReal) +
              VariationalAnalysis.charIndicator (kAngularBox n k) x)) r d v ∧ 0 ≤ v :=
  box_constrained_stationarity_and_charIndicator hr
    (isDirDifferentiableAt_kUpset_add A
      (isDirDifferentiableAt_cycleLoss hOne hnonneg hpos hstrict hnowrap)) hmin

/-- Small-weight unconstrained `prop:sol` for `cycleLoss A` under `IsStrictEdgeGroupAssign A r` and
`∀ i j, A i j < 2π / (1 + π)`. -/
theorem prop_sol_cycleLoss_unconstrained_of_lt {n k : ℕ} [NeZero k]
    {A : Matrix (Fin n) (Fin n) ℝ} (hOne : IsOneSidedAdjacency A)
    (hnonneg : ∀ i j : Fin n, 0 ≤ A i j) (hpos : ∃ i j : Fin n, 0 < A i j)
    (hsmall : ∀ i j : Fin n, A i j < 2 * Real.pi / (1 + Real.pi))
    {r : Matrix (Fin n) (Fin k) ℝ} (hstrict : IsStrictEdgeGroupAssign A r)
    (hmin : IsLocalMin (cycleLoss A) r) :
    VariationalAnalysis.IsDirStationary (cycleLoss A) r :=
  prop_sol_cycleLoss_unconstrained hOne hnonneg hpos hstrict
    (reweightedAdj_notMem_two_pi_int_of_lt hnonneg hpos hsmall r) hmin

/-- Small-weight box-constrained `prop:sol` for `cycleLoss A` under `IsStrictEdgeGroupAssign A r`
and `∀ i j, A i j < 2π / (1 + π)`. -/
theorem prop_sol_cycleLoss_constrained_of_lt {n k : ℕ} [NeZero k]
    {A : Matrix (Fin n) (Fin n) ℝ} (hOne : IsOneSidedAdjacency A)
    (hnonneg : ∀ i j : Fin n, 0 ≤ A i j) (hpos : ∃ i j : Fin n, 0 < A i j)
    (hsmall : ∀ i j : Fin n, A i j < 2 * Real.pi / (1 + Real.pi))
    {r : Matrix (Fin n) (Fin k) ℝ} (hr : r ∈ kAngularBox n k)
    (hstrict : IsStrictEdgeGroupAssign A r)
    (hmin : IsLocalMinOn (cycleLoss A) (kAngularBox n k) r) :
    VariationalAnalysis.IsDirStationaryOn (cycleLoss A) (kAngularBox n k) r ∧
      ∀ d : Matrix (Fin n) (Fin k) ℝ, ∃ v : EReal,
        VariationalAnalysis.HasRightDirDerivAtEReal
          (fun x : Matrix (Fin n) (Fin k) ℝ ↦
            ((cycleLoss A x : ℝ) : EReal) +
              VariationalAnalysis.charIndicator (kAngularBox n k) x) r d v ∧ 0 ≤ v :=
  prop_sol_cycleLoss_constrained hOne hnonneg hpos hr hstrict
    (reweightedAdj_notMem_two_pi_int_of_lt hnonneg hpos hsmall r) hmin

/-- Small-weight unconstrained `prop:sol` for `kUpsetLoss A + cycleLoss A` under
`IsStrictEdgeGroupAssign A r` and `∀ i j, A i j < 2π / (1 + π)`. -/
theorem prop_sol_kUpset_add_cycleLoss_unconstrained_of_lt {n k : ℕ} [NeZero k]
    {A : Matrix (Fin n) (Fin n) ℝ} (hOne : IsOneSidedAdjacency A)
    (hnonneg : ∀ i j : Fin n, 0 ≤ A i j) (hpos : ∃ i j : Fin n, 0 < A i j)
    (hsmall : ∀ i j : Fin n, A i j < 2 * Real.pi / (1 + Real.pi))
    {r : Matrix (Fin n) (Fin k) ℝ} (hstrict : IsStrictEdgeGroupAssign A r)
    (hmin : IsLocalMin (fun x : Matrix (Fin n) (Fin k) ℝ ↦ kUpsetLoss A x + cycleLoss A x) r) :
    VariationalAnalysis.IsDirStationary
      (fun x : Matrix (Fin n) (Fin k) ℝ ↦ kUpsetLoss A x + cycleLoss A x) r :=
  prop_sol_kUpset_add_cycleLoss_unconstrained hOne hnonneg hpos hstrict
    (reweightedAdj_notMem_two_pi_int_of_lt hnonneg hpos hsmall r) hmin

/-- Small-weight box-constrained `prop:sol` for `kUpsetLoss A + cycleLoss A` under
`IsStrictEdgeGroupAssign A r` and `∀ i j, A i j < 2π / (1 + π)`. -/
theorem prop_sol_kUpset_add_cycleLoss_constrained_of_lt {n k : ℕ} [NeZero k]
    {A : Matrix (Fin n) (Fin n) ℝ} (hOne : IsOneSidedAdjacency A)
    (hnonneg : ∀ i j : Fin n, 0 ≤ A i j) (hpos : ∃ i j : Fin n, 0 < A i j)
    (hsmall : ∀ i j : Fin n, A i j < 2 * Real.pi / (1 + Real.pi))
    {r : Matrix (Fin n) (Fin k) ℝ} (hr : r ∈ kAngularBox n k)
    (hstrict : IsStrictEdgeGroupAssign A r)
    (hmin : IsLocalMinOn (fun x : Matrix (Fin n) (Fin k) ℝ ↦ kUpsetLoss A x + cycleLoss A x)
      (kAngularBox n k) r) :
    VariationalAnalysis.IsDirStationaryOn
      (fun x : Matrix (Fin n) (Fin k) ℝ ↦ kUpsetLoss A x + cycleLoss A x)
      (kAngularBox n k) r ∧
      ∀ d : Matrix (Fin n) (Fin k) ℝ, ∃ v : EReal,
        VariationalAnalysis.HasRightDirDerivAtEReal
          (fun x : Matrix (Fin n) (Fin k) ℝ ↦
            (((kUpsetLoss A x + cycleLoss A x : ℝ) : EReal) +
              VariationalAnalysis.charIndicator (kAngularBox n k) x)) r d v ∧ 0 ≤ v :=
  prop_sol_kUpset_add_cycleLoss_constrained hOne hnonneg hpos hr hstrict
    (reweightedAdj_notMem_two_pi_int_of_lt hnonneg hpos hsmall r) hmin

private lemma eventually_unweightedCycleLoss_eq_fixedCycleLoss {n k : ℕ} [NeZero k]
    {A : Matrix (Fin n) (Fin n) ℝ} {r : Matrix (Fin n) (Fin k) ℝ}
    (hstrict : IsStrictEdgeGroupAssign A r) :
    unweightedCycleLoss A =ᶠ[𝓝 r] fun _ ↦ fixedCycleLoss A (edgeGroupAssign A r) := by
  filter_upwards [eventually_edgeGroupAssign_eq_of_isStrict hstrict] with x hx
  have hadj : ∀ l : Fin k,
      fixedGroupAdj A (edgeGroupAssign A x) l = fixedGroupAdj A (edgeGroupAssign A r) l := by
    intro l; ext i j
    simp only [fixedGroupAdj_apply]
    by_cases hact : A i j ≠ 0 ∨ A j i ≠ 0
    · rw [hx i j hact]
    · push Not at hact
      simp [unweightedSkewAdj_apply, hact.1, hact.2]
  rw [unweightedCycleLoss_def, fixedCycleLoss_def, fixedCycleLoss_def]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [fixedGroupCycleLoss_def, fixedGroupCycleLoss_def, hadj l]

/-- Directional differentiability at `r` of `unweightedCycleLoss A` (which is locally constant near
`r` whenever `IsStrictEdgeGroupAssign A r` holds). -/
theorem isDirDifferentiableAt_unweightedCycleLoss {n k : ℕ} [NeZero k]
    {A : Matrix (Fin n) (Fin n) ℝ} {r : Matrix (Fin n) (Fin k) ℝ}
    (hstrict : IsStrictEdgeGroupAssign A r) :
    VariationalAnalysis.IsDirDifferentiableAt (unweightedCycleLoss A) r := by
  rw [VariationalAnalysis.isDirDifferentiableAt_iff]; intro v
  refine ⟨0, hasRightDirDerivAt_congr_nhds
    (eventually_unweightedCycleLoss_eq_fixedCycleLoss hstrict).symm
    (VariationalAnalysis.HasRightDirDerivAt.const _ r v)⟩

/-- Every unconstrained local minimizer of `unweightedCycleLoss A` satisfying
`IsStrictEdgeGroupAssign A r` is an unconstrained directional stationary point. -/
theorem prop_sol_unweightedCycleLoss_unconstrained {n k : ℕ} [NeZero k]
    {A : Matrix (Fin n) (Fin n) ℝ} {r : Matrix (Fin n) (Fin k) ℝ}
    (hstrict : IsStrictEdgeGroupAssign A r)
    (hmin : IsLocalMin (unweightedCycleLoss A) r) :
    VariationalAnalysis.IsDirStationary (unweightedCycleLoss A) r :=
  VariationalAnalysis.IsLocalMin.isDirStationary hmin
    (isDirDifferentiableAt_unweightedCycleLoss hstrict)

/-- Every constrained local minimizer of `unweightedCycleLoss A` on `kAngularBox n k` satisfying
`IsStrictEdgeGroupAssign A r` is a constrained directional stationary point on `kAngularBox n k`. -/
theorem prop_sol_unweightedCycleLoss_constrained {n k : ℕ} [NeZero k]
    {A : Matrix (Fin n) (Fin n) ℝ} {r : Matrix (Fin n) (Fin k) ℝ}
    (hr : r ∈ kAngularBox n k) (hstrict : IsStrictEdgeGroupAssign A r)
    (hmin : IsLocalMinOn (unweightedCycleLoss A) (kAngularBox n k) r) :
    VariationalAnalysis.IsDirStationaryOn (unweightedCycleLoss A) (kAngularBox n k) r ∧
      ∀ d : Matrix (Fin n) (Fin k) ℝ, ∃ v : EReal,
        VariationalAnalysis.HasRightDirDerivAtEReal
          (fun x : Matrix (Fin n) (Fin k) ℝ ↦
            ((unweightedCycleLoss A x : ℝ) : EReal) +
              VariationalAnalysis.charIndicator (kAngularBox n k) x) r d v ∧ 0 ≤ v :=
  box_constrained_stationarity_and_charIndicator hr
    (isDirDifferentiableAt_unweightedCycleLoss hstrict) hmin

/-- Every unconstrained local minimizer of `kUpsetLoss A + unweightedCycleLoss A` satisfying
`IsStrictEdgeGroupAssign A r` is an unconstrained directional stationary point. -/
theorem prop_sol_kUpset_add_unweightedCycleLoss_unconstrained {n k : ℕ} [NeZero k]
    {A : Matrix (Fin n) (Fin n) ℝ} {r : Matrix (Fin n) (Fin k) ℝ}
    (hstrict : IsStrictEdgeGroupAssign A r)
    (hmin : IsLocalMin (fun x : Matrix (Fin n) (Fin k) ℝ ↦
      kUpsetLoss A x + unweightedCycleLoss A x) r) :
    VariationalAnalysis.IsDirStationary
      (fun x : Matrix (Fin n) (Fin k) ℝ ↦ kUpsetLoss A x + unweightedCycleLoss A x) r :=
  VariationalAnalysis.IsLocalMin.isDirStationary hmin
    (isDirDifferentiableAt_kUpset_add A (isDirDifferentiableAt_unweightedCycleLoss hstrict))

/-- Every constrained local minimizer of `kUpsetLoss A + unweightedCycleLoss A` on
`kAngularBox n k` satisfying `IsStrictEdgeGroupAssign A r` is a constrained directional stationary
point on `kAngularBox n k`. -/
theorem prop_sol_kUpset_add_unweightedCycleLoss_constrained {n k : ℕ} [NeZero k]
    {A : Matrix (Fin n) (Fin n) ℝ} {r : Matrix (Fin n) (Fin k) ℝ}
    (hr : r ∈ kAngularBox n k) (hstrict : IsStrictEdgeGroupAssign A r)
    (hmin : IsLocalMinOn (fun x : Matrix (Fin n) (Fin k) ℝ ↦
      kUpsetLoss A x + unweightedCycleLoss A x) (kAngularBox n k) r) :
    VariationalAnalysis.IsDirStationaryOn
      (fun x : Matrix (Fin n) (Fin k) ℝ ↦ kUpsetLoss A x + unweightedCycleLoss A x)
      (kAngularBox n k) r ∧
      ∀ d : Matrix (Fin n) (Fin k) ℝ, ∃ v : EReal,
        VariationalAnalysis.HasRightDirDerivAtEReal
          (fun x : Matrix (Fin n) (Fin k) ℝ ↦
            ((kUpsetLoss A x + unweightedCycleLoss A x : ℝ) : EReal) +
              VariationalAnalysis.charIndicator (kAngularBox n k) x) r d v ∧ 0 ≤ v :=
  box_constrained_stationarity_and_charIndicator hr
    (isDirDifferentiableAt_kUpset_add A (isDirDifferentiableAt_unweightedCycleLoss hstrict)) hmin

end Papers.arxiv_2310_05842
