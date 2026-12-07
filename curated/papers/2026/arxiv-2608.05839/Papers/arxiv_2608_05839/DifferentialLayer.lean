module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexander Auras, Martin Burger, Samira Kabri,
Michael Moeller, Michael Schopf-Kuester, "A neural operator view on U-Nets for inverse imaging
problems", arXiv:2608.05839 (v1, 2026-08-06), https://arxiv.org/abs/2608.05839v1. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Papers.arxiv_2608_05839.DiscreteConvolution

/-!
# Differential Convolutional Layers, Directional Derivative Limits, and PDE Stability

Formalization of Section 4 (intro and Subsection 4.2, "PDE perspective") of Auras, Burger,
Kabri, Moeller, and Schopf-Kuester, *A neural operator view on U-Nets for inverse imaging
problems* (`arXiv:2608.05839v1`):

1. **Kernel invariants and `Diff^n` layer** (lines 503-524): `kernelSum` ($\tilde{\kappa}$),
   `kernelMoment` ($b = -\sum_{j \in [m]^2} j \kappa_j$), `zeroMeanShiftKernel`, and
   `diffConvLayer` ($\mathrm{Diff}^n(\kappa, u)$).
2. **Convergence to directional derivatives** (lines 499-547): `aa_lem:diffconvergence`
   (`tendsto_scaled_discConvZero_of_kernelSum_zero`), general Corollary (`tendsto_diffConvLayer`),
   identity reproduction (`diffConvLayer_identity`), and Example `aa_ex:dirderivative`
   (`dirDerivKernel`, `tendsto_diffConvLayer_dirDerivKernel`).
3. **PDE perspective and CFL instability** (Subsection 4.2, lines 598-641): `firstDiffKernel`,
   `laplacianKernel`, `resCnnStep`/`resCnnIter`, `diffAlphaLayer`, `finDiffReluStep`,
   `finDiffReluIter`, `supNorm`, `IsConditionallyStable` (Strikwerda Def. 1.5.1), CFL
   equivalence, step-count blowup, and Footnote 5 instability of differential-layer schemes.

## Formalization Notes

* Footnote 5 of `main.tex` (lines 630–631) writes
  `\|u^n(t_0)\| = \kappa_j` (omitting the absolute value when $\kappa_j < 0$; the true sup-norm
  is $|\kappa_j|$) and writes `\|u^n(t_1)\| \ge ||\kappa_j| - |c| (\Delta t / \Delta x^\alpha)
  \kappa_j^2|` (which assumes $u^n(t_1)_{-j}$ cannot suffer cancellation when $j \neq (0,0)$;
  see `footnote5_literal_counterexample` and `supNorm_finDiffReluStep_dirac_ge`).
-/

public section

open scoped BigOperators Distributions InnerProductSpace Topology

namespace Papers.arxiv_2608_05839

/-! ### 1. Kernel Invariants and Differential Convolutional Layer -/

section KernelInvariants

/-- Total entry sum $\tilde{\kappa} = \sum_{j \in [m]^2} \kappa_j$ of an $m \times m$ kernel. -/
def kernelSum (m : ℕ) (κ : (ℤ × ℤ) → ℝ) : ℝ := ∑ j ∈ centeredBoxFinset m, κ j
theorem kernelSum_def (m : ℕ) : kernelSum m = fun κ ↦ ∑ j ∈ centeredBoxFinset m, κ j := by
  rfl
@[simp, grind =] theorem kernelSum_apply (m : ℕ) (κ : (ℤ × ℤ) → ℝ) :
    kernelSum m κ = ∑ j ∈ centeredBoxFinset m, κ j := by rfl

/-- First-moment directional vector $b = -\sum_{j \in [m]^2} j \, \kappa_j \in \mathbb{R}^2$. -/
noncomputable def kernelMoment (m : ℕ) (κ : (ℤ × ℤ) → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  -(∑ j ∈ centeredBoxFinset m, (κ j) • WithLp.toLp 2 ![(j.1 : ℝ), (j.2 : ℝ)])
theorem kernelMoment_def (m : ℕ) : kernelMoment m = fun κ ↦
    -(∑ j ∈ centeredBoxFinset m, (κ j) • WithLp.toLp 2 ![(j.1 : ℝ), (j.2 : ℝ)]) := by rfl
@[simp, grind =] theorem kernelMoment_apply (m : ℕ) (κ : (ℤ × ℤ) → ℝ) : kernelMoment m κ =
    -(∑ j ∈ centeredBoxFinset m, (κ j) • WithLp.toLp 2 ![(j.1 : ℝ), (j.2 : ℝ)]) := by rfl

private lemma piLp_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    (∑ j ∈ s, f j) k = ∑ j ∈ s, f j k := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

theorem kernelMoment_apply_zero (m : ℕ) (κ : (ℤ × ℤ) → ℝ) :
    kernelMoment m κ 0 = -(∑ j ∈ centeredBoxFinset m, κ j * (j.1 : ℝ)) := by
  rw [kernelMoment_apply, PiLp.neg_apply, piLp_sum_apply]; simp

theorem kernelMoment_apply_one (m : ℕ) (κ : (ℤ × ℤ) → ℝ) :
    kernelMoment m κ 1 = -(∑ j ∈ centeredBoxFinset m, κ j * (j.2 : ℝ)) := by
  rw [kernelMoment_apply, PiLp.neg_apply, piLp_sum_apply]; simp

/-- Shifting the center entry $\kappa_{0,0}$ by $-\tilde{\kappa}$ to enforce zero kernel sum
while preserving the directional moment vector $b$. -/
def zeroMeanShiftKernel (m : ℕ) (κ : (ℤ × ℤ) → ℝ) (j : ℤ × ℤ) : ℝ :=
  if j = (0, 0) then κ j - kernelSum m κ else κ j
theorem zeroMeanShiftKernel_def (m : ℕ) (κ : (ℤ × ℤ) → ℝ) :
    zeroMeanShiftKernel m κ = fun j ↦ if j = (0, 0) then κ j - kernelSum m κ else κ j := by rfl
@[simp, grind =] theorem zeroMeanShiftKernel_apply (m : ℕ) (κ : (ℤ × ℤ) → ℝ) (j : ℤ × ℤ) :
    zeroMeanShiftKernel m κ j = if j = (0, 0) then κ j - kernelSum m κ else κ j := by rfl

/-- For `0 < m`, `zeroMeanShiftKernel m κ` has total sum `0`. -/
theorem kernelSum_zeroMeanShiftKernel {m : ℕ} (hm : 0 < m) (κ : (ℤ × ℤ) → ℝ) :
    kernelSum m (zeroMeanShiftKernel m κ) = 0 := by
  rw [kernelSum_apply]
  have hrew : ∀ j ∈ centeredBoxFinset m,
      zeroMeanShiftKernel m κ j = κ j - if j = (0, 0) then kernelSum m κ else 0 := fun j _ ↦ by
    by_cases hj : j = (0, 0) <;> simp [hj]
  rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp [zero_mem_centeredBoxFinset hm]

/-- Shifting the center entry `(0, 0)` preserves the directional moment `kernelMoment m κ`. -/
theorem kernelMoment_zeroMeanShiftKernel (m : ℕ) (κ : (ℤ × ℤ) → ℝ) :
    kernelMoment m (zeroMeanShiftKernel m κ) = kernelMoment m κ := by
  rw [kernelMoment_apply, kernelMoment_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j = (0, 0)
  · subst hj
    have hvec : WithLp.toLp 2 ![(0 : ℝ), (0 : ℝ)] = (0 : EuclideanSpace ℝ (Fin 2)) := by
      ext k; fin_cases k <;> simp
    simp [hvec]
  · simp [hj]

/-- Differential convolutional layer $\mathrm{Diff}^n(\kappa, u) :=
n \, \kappa * u + (1 - n) \, \tilde{\kappa} \, u$ with zero-padding outside $[n]^2$. -/
def diffConvLayer (n m : ℕ) (κ u : (ℤ × ℤ) → ℝ) (i : ℤ × ℤ) : ℝ :=
  (n : ℝ) * discConvZero m n κ u i + (1 - (n : ℝ)) * kernelSum m κ * zeroPadGrid n u i
theorem diffConvLayer_def (n m : ℕ) (κ u : (ℤ × ℤ) → ℝ) : diffConvLayer n m κ u = fun i ↦
    (n : ℝ) * discConvZero m n κ u i + (1 - (n : ℝ)) * kernelSum m κ * zeroPadGrid n u i := by rfl
@[simp, grind =] theorem diffConvLayer_apply (n m : ℕ) (κ u : (ℤ × ℤ) → ℝ) (i : ℤ × ℤ) :
    diffConvLayer n m κ u i =
      (n : ℝ) * discConvZero m n κ u i + (1 - (n : ℝ)) * kernelSum m κ * zeroPadGrid n u i := by
  rfl

/-- For a differential kernel (`kernelSum m κ = 0`), `diffConvLayer n m κ u` reduces to
`n * discConvZero m n κ u`. -/
theorem diffConvLayer_eq_of_kernelSum_zero (n m : ℕ) {κ : (ℤ × ℤ) → ℝ}
    (hκ : kernelSum m κ = 0) (u : (ℤ × ℤ) → ℝ) (i : ℤ × ℤ) :
    diffConvLayer n m κ u i = (n : ℝ) * discConvZero m n κ u i := by
  rw [diffConvLayer_apply, hκ]; ring

/-- Identity reproduction: for the $1 \times 1$ Kronecker delta kernel at $(0, 0)$,
`diffConvLayer n 1` reproduces `zeroPadGrid n u` for every resolution `n`. -/
theorem diffConvLayer_identity (n : ℕ) (u : (ℤ × ℤ) → ℝ) :
    diffConvLayer n 1 (fun j ↦ if j = (0, 0) then 1 else 0) u = zeroPadGrid n u := by
  have hbox1 : centeredBoxFinset 1 = {(0, 0)} := by
    ext j
    simp only [centeredBoxFinset_def, mem_centeredIndexFinset, Finset.mem_product,
      Finset.mem_singleton, Prod.ext_iff]
    omega
  have hsum1 : kernelSum 1 (fun j ↦ if j = (0, 0) then (1 : ℝ) else 0) = 1 := by
    simp [kernelSum_apply, hbox1]
  ext i
  rw [diffConvLayer_apply, hsum1]
  by_cases hi : i ∈ centeredBoxFinset n
  · rw [discConvZero_of_mem _ _ _ _ hi, hbox1, Finset.sum_singleton,
      show i - (0, 0) = i from Prod.ext (sub_zero _) (sub_zero _), zeroPadGrid_of_mem n u hi]
    simp only [↓reduceIte, one_mul]; ring
  · simp [hi]

end KernelInvariants

/-! ### 2. Pointwise Convergence to Directional Derivatives -/

section Convergence

private lemma mul_mem_centeredIndexFinset {l n : ℕ} (hl : 0 < l) (hn : 0 < n) {a : ℤ}
    (ha : a ∈ centeredIndexFinset n) : (l : ℤ) * a ∈ centeredIndexFinset (l * n) := by
  have hmem := (mem_centeredIndexFinset_iff_div_mem_Ico hn).mp ha
  have hlR : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  have hdiv : (((l : ℤ) * a : ℤ) : ℝ) / ((l * n : ℕ) : ℝ) = (a : ℝ) / n := by
    push_cast; field_simp
  exact (mem_centeredIndexFinset_iff_div_mem_Ico (Nat.mul_pos hl hn)).mpr (by rwa [hdiv])

private lemma mul_mem_centeredBoxFinset {l n : ℕ} (hl : 0 < l) (hn : 0 < n) {i : ℤ × ℤ}
    (hi : i ∈ centeredBoxFinset n) :
    ((l : ℤ) * i.1, (l : ℤ) * i.2) ∈ centeredBoxFinset (l * n) := by
  have h := (mem_centeredBoxFinset n i).mp hi
  exact (mem_centeredBoxFinset (l * n) _).mpr
    ⟨mul_mem_centeredIndexFinset hl hn h.1, mul_mem_centeredIndexFinset hl hn h.2⟩

private lemma support_testFunction_subset_omegaHalfOpen (u : 𝓓^{1}(omegaOpen, ℝ)) :
    Function.support (u : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ omegaHalfOpenSet :=
  (subset_tsupport (u : EuclideanSpace ℝ (Fin 2) → ℝ)).trans
    (u.tsupport_subset.trans (by rw [coe_omegaOpen]; exact omegaSet_subset_omegaHalfOpenSet))

private lemma gridPoint_sub_offset {l n : ℕ} (hl : l ≠ 0) (i j : ℤ × ℤ) :
    gridPoint (l * n) (((l : ℤ) * i.1, (l : ℤ) * i.2) - j) =
      gridPoint n i + (((l * n : ℕ) : ℝ)⁻¹) • (-WithLp.toLp 2 ![(j.1 : ℝ), (j.2 : ℝ)]) := by
  rw [gridPoint_sub, gridPoint_mul_left hl i, sub_eq_add_neg, smul_neg]
  congr 1; ext k; fin_cases k <;> simp [div_eq_inv_mul]

private lemma tendsto_inv_mul_nat_nhdsGT {n : ℕ} (hn : 0 < n) :
    Filter.Tendsto (fun l : ℕ ↦ ((l * n : ℕ) : ℝ)⁻¹) Filter.atTop (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hmul : Filter.Tendsto (fun l : ℕ ↦ ((l * n : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
      simpa [Nat.cast_mul] using
        Filter.Tendsto.atTop_mul_const (Nat.cast_pos.mpr hn) tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp hmul
  · exact Filter.eventually_atTop.mpr ⟨1, fun l hl ↦
      Set.mem_Ioi.mpr (inv_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos hl hn)))⟩

private lemma tendsto_scaled_diff_pointwise (u : 𝓓^{1}(omegaOpen, ℝ)) {n : ℕ} (hn : 0 < n)
    (i j : ℤ × ℤ) :
    Filter.Tendsto
      (fun l : ℕ ↦ ((l * n : ℕ) : ℝ) *
        (u (gridPoint (l * n) (((l : ℤ) * i.1, (l : ℤ) * i.2) - j)) - u (gridPoint n i)))
      Filter.atTop
      (𝓝 (-(fderiv ℝ (u : EuclideanSpace ℝ (Fin 2) → ℝ) (gridPoint n i)
        (WithLp.toLp 2 ![(j.1 : ℝ), (j.2 : ℝ)])))) := by
  let x₀ := gridPoint n i
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(j.1 : ℝ), (j.2 : ℝ)]
  have hdf : HasFDerivAt (u : EuclideanSpace ℝ (Fin 2) → ℝ)
      (fderiv ℝ (u : EuclideanSpace ℝ (Fin 2) → ℝ) x₀) (x₀ + (0 : ℝ) • (-v)) := by
    simpa using ((u.contDiff.differentiable (by simp)) x₀).hasFDerivAt
  have hpath : HasDerivAt (fun t : ℝ ↦ x₀ + t • (-v)) (-v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-v)).const_add x₀
  have hlim := (hdf.comp_hasDerivAt 0 hpath).tendsto_slope_zero_right.comp
    (tendsto_inv_mul_nat_nhdsGT hn)
  rw [map_neg] at hlim
  refine hlim.congr' (Filter.eventually_atTop.mpr ⟨1, fun l hl ↦ ?_⟩)
  dsimp only [Function.comp_def]
  rw [smul_eq_mul, inv_inv, zero_add, zero_smul, add_zero,
    gridPoint_sub_offset (Nat.ne_of_gt hl) i j]

/-- **Differential Layer Convergence Corollary** (`aa_lem:diffconvergence` corollary): for any
kernel $\kappa$, test function $u \in C_0^1(\Omega, \mathbb{R})$, base resolution $n > 0$, and
$i \in [n]^2$, $\mathrm{Diff}^{l \cdot n}(\kappa, u^{l \cdot n})_{l \cdot i} \to
\tilde{\kappa} u(i/n) + D u(i/n)(b)$ as $l \to \infty$. -/
theorem tendsto_diffConvLayer (m : ℕ) {n : ℕ} (hn : 0 < n) (κ : (ℤ × ℤ) → ℝ)
    (u : 𝓓^{1}(omegaOpen, ℝ)) {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n) :
    Filter.Tendsto
      (fun l : ℕ ↦
        diffConvLayer (l * n) m κ (sampleGrid u (l * n)) ((l : ℤ) * i.1, (l : ℤ) * i.2))
      Filter.atTop
      (𝓝 (kernelSum m κ * u (gridPoint n i) +
        fderiv ℝ (u : EuclideanSpace ℝ (Fin 2) → ℝ) (gridPoint n i) (kernelMoment m κ))) := by
  let L := fderiv ℝ (u : EuclideanSpace ℝ (Fin 2) → ℝ) (gridPoint n i)
  have hsum : Filter.Tendsto
      (fun l : ℕ ↦ ∑ j ∈ centeredBoxFinset m, κ j * (((l * n : ℕ) : ℝ) *
        (u (gridPoint (l * n) (((l : ℤ) * i.1, (l : ℤ) * i.2) - j)) - u (gridPoint n i))))
      Filter.atTop
      (𝓝 (∑ j ∈ centeredBoxFinset m, κ j * (-(L (WithLp.toLp 2 ![(j.1 : ℝ), (j.2 : ℝ)]))))) :=
    tendsto_finsetSum _ fun j _ ↦ tendsto_const_nhds.mul (tendsto_scaled_diff_pointwise u hn i j)
  have hlimVal :
      ∑ j ∈ centeredBoxFinset m, κ j * (-(L (WithLp.toLp 2 ![(j.1 : ℝ), (j.2 : ℝ)]))) =
        L (kernelMoment m κ) := by
    rw [kernelMoment_apply, map_neg, map_sum]
    simp only [map_smul, smul_eq_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlimVal] at hsum
  refine (tendsto_const_nhds.add hsum).congr' (Filter.eventually_atTop.mpr ⟨1, fun l hl ↦ ?_⟩)
  dsimp only
  have hli := mul_mem_centeredBoxFinset hl hn hi
  have hconv := discConvZero_sampleGrid_eq_of_support_subset (Nat.mul_pos hl hn) m κ
    (support_testFunction_subset_omegaHalfOpen u) hli
  have hpad : zeroPadGrid (l * n) (sampleGrid u (l * n)) ((l : ℤ) * i.1, (l : ℤ) * i.2) =
      u (gridPoint n i) := by
    rw [zeroPadGrid_of_mem _ _ hli, sampleGrid_apply, gridPoint_mul_left (Nat.ne_of_gt hl)]
  rw [diffConvLayer_apply, hconv, hpad, kernelSum_apply]
  have hrhs :
      (∑ j ∈ centeredBoxFinset m, κ j * (((l * n : ℕ) : ℝ) *
        (u (gridPoint (l * n) (((l : ℤ) * i.1, (l : ℤ) * i.2) - j)) - u (gridPoint n i)))) =
      ((l * n : ℕ) : ℝ) * (∑ j ∈ centeredBoxFinset m,
        κ j * u (gridPoint (l * n) (((l : ℤ) * i.1, (l : ℤ) * i.2) - j))) -
      ((l * n : ℕ) : ℝ) * (∑ j ∈ centeredBoxFinset m, κ j) * u (gridPoint n i) := by
    simp_rw [mul_sub, mul_left_comm (κ _) ((l * n : ℕ) : ℝ), Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul]; ring
  rw [hrhs]; ring

/-- Gradient inner-product formulation of `tendsto_diffConvLayer`: the limit equals
$\tilde{\kappa}\,u(i/n) + \langle b, \nabla u(i/n)\rangle$. -/
theorem tendsto_diffConvLayer_gradient (m : ℕ) {n : ℕ} (hn : 0 < n) (κ : (ℤ × ℤ) → ℝ)
    (u : 𝓓^{1}(omegaOpen, ℝ)) {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n) :
    Filter.Tendsto
      (fun l : ℕ ↦
        diffConvLayer (l * n) m κ (sampleGrid u (l * n)) ((l : ℤ) * i.1, (l : ℤ) * i.2))
      Filter.atTop
      (𝓝 (kernelSum m κ * u (gridPoint n i) +
        ⟪kernelMoment m κ,
          gradient (u : EuclideanSpace ℝ (Fin 2) → ℝ) (gridPoint n i)⟫_ℝ)) := by
  rw [real_inner_comm, inner_gradient_left]
  exact tendsto_diffConvLayer m hn κ u hi

/-- **Lemma `aa_lem:diffconvergence`** ([Liu-Schiaffini et al., Prop. 3.1]): for any differential
kernel $\kappa$ (`kernelSum m κ = 0`) and test function $u \in C_0^1(\Omega, \mathbb{R})$,
$(l \cdot n)(\kappa * u^{l \cdot n})_{l \cdot i} \to D u(i/n)(b)$ as $l \to \infty$. -/
theorem tendsto_scaled_discConvZero_of_kernelSum_zero (m : ℕ) {n : ℕ} (hn : 0 < n)
    {κ : (ℤ × ℤ) → ℝ} (hκ : kernelSum m κ = 0) (u : 𝓓^{1}(omegaOpen, ℝ)) {i : ℤ × ℤ}
    (hi : i ∈ centeredBoxFinset n) :
    Filter.Tendsto
      (fun l : ℕ ↦ ((l * n : ℕ) : ℝ) *
        discConvZero m (l * n) κ (sampleGrid u (l * n)) ((l : ℤ) * i.1, (l : ℤ) * i.2))
      Filter.atTop
      (𝓝 (fderiv ℝ (u : EuclideanSpace ℝ (Fin 2) → ℝ) (gridPoint n i) (kernelMoment m κ))) := by
  have h := tendsto_diffConvLayer m hn κ u hi
  simp only [diffConvLayer_eq_of_kernelSum_zero _ m hκ, hκ, zero_mul, zero_add] at h
  exact h

/-- Gradient inner-product formulation of Lemma `aa_lem:diffconvergence`:
$(l \cdot n)(\kappa * u^{l \cdot n})_{l \cdot i} \to \langle b, \nabla u(i/n)\rangle$. -/
theorem tendsto_scaled_discConvZero_grad_of_kernelSum_zero (m : ℕ) {n : ℕ} (hn : 0 < n)
    {κ : (ℤ × ℤ) → ℝ} (hκ : kernelSum m κ = 0) (u : 𝓓^{1}(omegaOpen, ℝ)) {i : ℤ × ℤ}
    (hi : i ∈ centeredBoxFinset n) :
    Filter.Tendsto
      (fun l : ℕ ↦ ((l * n : ℕ) : ℝ) *
        discConvZero m (l * n) κ (sampleGrid u (l * n)) ((l : ℤ) * i.1, (l : ℤ) * i.2))
      Filter.atTop
      (𝓝 ⟪kernelMoment m κ,
        gradient (u : EuclideanSpace ℝ (Fin 2) → ℝ) (gridPoint n i)⟫_ℝ) := by
  have h := tendsto_diffConvLayer_gradient m hn κ u hi
  simp only [diffConvLayer_eq_of_kernelSum_zero _ m hκ, hκ, zero_mul, zero_add] at h
  exact h

/-- The $3 \times 3$ stencil from Example `aa_ex:dirderivative`:
`(0, 0) ↦ κ₁ + κ₂ + c`, `(0, 1) ↦ -κ₁`, `(1, 0) ↦ -κ₂`, and `0` elsewhere. -/
def dirDerivKernel (κ₁ κ₂ c : ℝ) (j : ℤ × ℤ) : ℝ :=
  if j = (0, 0) then κ₁ + κ₂ + c
  else if j = (0, 1) then -κ₁ else if j = (1, 0) then -κ₂ else 0
theorem dirDerivKernel_def (κ₁ κ₂ c : ℝ) : dirDerivKernel κ₁ κ₂ c = fun j ↦
    if j = (0, 0) then κ₁ + κ₂ + c
    else if j = (0, 1) then -κ₁ else if j = (1, 0) then -κ₂ else 0 := by rfl
@[simp, grind =] theorem dirDerivKernel_apply (κ₁ κ₂ c : ℝ) (j : ℤ × ℤ) :
    dirDerivKernel κ₁ κ₂ c j = if j = (0, 0) then κ₁ + κ₂ + c
      else if j = (0, 1) then -κ₁ else if j = (1, 0) then -κ₂ else 0 := by rfl

theorem kernelSum_dirDerivKernel (κ₁ κ₂ c : ℝ) :
    kernelSum 3 (dirDerivKernel κ₁ κ₂ c) = c := by
  rw [kernelSum_apply, centeredBoxFinset_def, centeredIndexFinset_three, Finset.sum_product]
  simp; ring

theorem kernelMoment_dirDerivKernel (κ₁ κ₂ c : ℝ) :
    kernelMoment 3 (dirDerivKernel κ₁ κ₂ c) = WithLp.toLp 2 ![κ₂, κ₁] := by
  ext k; fin_cases k
  · change kernelMoment 3 (dirDerivKernel κ₁ κ₂ c) 0 = _
    rw [kernelMoment_apply_zero, centeredBoxFinset_def, centeredIndexFinset_three,
      Finset.sum_product]; simp
  · change kernelMoment 3 (dirDerivKernel κ₁ κ₂ c) 1 = _
    rw [kernelMoment_apply_one, centeredBoxFinset_def, centeredIndexFinset_three,
      Finset.sum_product]; simp

/-- **Example `aa_ex:dirderivative`**: applying `diffConvLayer` with `dirDerivKernel κ₁ κ₂ c`
approximates $c \, u(i/n) + \kappa_2 \, \partial_1 u(i/n) + \kappa_1 \, \partial_2 u(i/n)$. -/
theorem tendsto_diffConvLayer_dirDerivKernel (κ₁ κ₂ c : ℝ) {n : ℕ} (hn : 0 < n)
    (u : 𝓓^{1}(omegaOpen, ℝ)) {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n) :
    Filter.Tendsto
      (fun l : ℕ ↦ diffConvLayer (l * n) 3 (dirDerivKernel κ₁ κ₂ c)
        (sampleGrid u (l * n)) ((l : ℤ) * i.1, (l : ℤ) * i.2))
      Filter.atTop
      (𝓝 (c * u (gridPoint n i) +
        κ₂ * fderiv ℝ (u : EuclideanSpace ℝ (Fin 2) → ℝ) (gridPoint n i)
          (WithLp.toLp 2 ![(1 : ℝ), 0]) +
        κ₁ * fderiv ℝ (u : EuclideanSpace ℝ (Fin 2) → ℝ) (gridPoint n i)
          (WithLp.toLp 2 ![0, (1 : ℝ)]))) := by
  have hdecomp : WithLp.toLp 2 ![κ₂, κ₁] =
      κ₂ • WithLp.toLp 2 ![(1 : ℝ), 0] + κ₁ • WithLp.toLp 2 ![0, (1 : ℝ)] := by
    ext k; fin_cases k <;> simp
  have hlim := tendsto_diffConvLayer 3 hn (dirDerivKernel κ₁ κ₂ c) u hi
  rw [kernelSum_dirDerivKernel, kernelMoment_dirDerivKernel, hdecomp, map_add, map_smul,
    map_smul, smul_eq_mul, smul_eq_mul, ← add_assoc] at hlim
  exact hlim

/-- Gradient-coordinate version of Example `aa_ex:dirderivative`:
$c \, u(i/n) + \kappa_2 \, (\nabla u(i/n))_0 + \kappa_1 \, (\nabla u(i/n))_1$. -/
theorem tendsto_diffConvLayer_dirDerivKernel_grad (κ₁ κ₂ c : ℝ) {n : ℕ} (hn : 0 < n)
    (u : 𝓓^{1}(omegaOpen, ℝ)) {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n) :
    Filter.Tendsto
      (fun l : ℕ ↦ diffConvLayer (l * n) 3 (dirDerivKernel κ₁ κ₂ c)
        (sampleGrid u (l * n)) ((l : ℤ) * i.1, (l : ℤ) * i.2))
      Filter.atTop
      (𝓝 (c * u (gridPoint n i) +
        κ₂ * gradient (u : EuclideanSpace ℝ (Fin 2) → ℝ) (gridPoint n i) 0 +
        κ₁ * gradient (u : EuclideanSpace ℝ (Fin 2) → ℝ) (gridPoint n i) 1)) := by
  have hinner : ⟪WithLp.toLp 2 ![κ₂, κ₁],
        gradient (u : EuclideanSpace ℝ (Fin 2) → ℝ) (gridPoint n i)⟫_ℝ =
      κ₂ * gradient (u : EuclideanSpace ℝ (Fin 2) → ℝ) (gridPoint n i) 0 +
        κ₁ * gradient (u : EuclideanSpace ℝ (Fin 2) → ℝ) (gridPoint n i) 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hlim := tendsto_diffConvLayer_gradient 3 hn (dirDerivKernel κ₁ κ₂ c) u hi
  rw [kernelSum_dirDerivKernel, kernelMoment_dirDerivKernel, hinner, ← add_assoc] at hlim
  exact hlim

end Convergence

/-! ### 3. PDE Perspective, Finite Difference Schemes, and CFL Instability -/

section PDEPerspective

/-- First-order finite-difference stencil `((0,0,0), (0,2,-1), (0,-1,0))` from Subsection 4.2. -/
def firstDiffKernel (j : ℤ × ℤ) : ℝ :=
  if j = (0, 0) then 2 else if j = (0, 1) ∨ j = (1, 0) then -1 else 0
theorem firstDiffKernel_def : firstDiffKernel = fun j ↦
    if j = (0, 0) then 2 else if j = (0, 1) ∨ j = (1, 0) then -1 else 0 := by rfl
@[simp, grind =] theorem firstDiffKernel_apply (j : ℤ × ℤ) : firstDiffKernel j =
    if j = (0, 0) then 2 else if j = (0, 1) ∨ j = (1, 0) then -1 else 0 := by rfl

theorem firstDiffKernel_eq_dirDerivKernel : firstDiffKernel = dirDerivKernel 1 1 0 := by
  ext j
  by_cases h0 : j = (0, 0)
  · simp [h0]; norm_num
  · by_cases h1 : j = (0, 1)
    · simp [h1]
    · by_cases h2 : j = (1, 0) <;> simp [h0, h1, h2]

theorem kernelSum_firstDiffKernel : kernelSum 3 firstDiffKernel = 0 := by
  rw [firstDiffKernel_eq_dirDerivKernel, kernelSum_dirDerivKernel]

theorem kernelMoment_firstDiffKernel :
    kernelMoment 3 firstDiffKernel = WithLp.toLp 2 ![(1 : ℝ), 1] := by
  rw [firstDiffKernel_eq_dirDerivKernel, kernelMoment_dirDerivKernel]

/-- Five-point discrete Laplacian stencil `((0,1,0), (1,-4,1), (0,1,0))` from Subsection 4.2. -/
def laplacianKernel (j : ℤ × ℤ) : ℝ :=
  if j = (0, 0) then -4
  else if j = (-1, 0) ∨ j = (1, 0) ∨ j = (0, -1) ∨ j = (0, 1) then 1 else 0
theorem laplacianKernel_def : laplacianKernel = fun j ↦
    if j = (0, 0) then -4
    else if j = (-1, 0) ∨ j = (1, 0) ∨ j = (0, -1) ∨ j = (0, 1) then 1 else 0 := by rfl
@[simp, grind =] theorem laplacianKernel_apply (j : ℤ × ℤ) : laplacianKernel j =
    if j = (0, 0) then -4
    else if j = (-1, 0) ∨ j = (1, 0) ∨ j = (0, -1) ∨ j = (0, 1) then 1 else 0 := by rfl

theorem kernelSum_laplacianKernel : kernelSum 3 laplacianKernel = 0 := by
  rw [kernelSum_apply, centeredBoxFinset_def, centeredIndexFinset_three, Finset.sum_product]
  simp; norm_num

theorem kernelMoment_laplacianKernel : kernelMoment 3 laplacianKernel = 0 := by
  ext k; fin_cases k
  · change kernelMoment 3 laplacianKernel 0 = _
    rw [kernelMoment_apply_zero, centeredBoxFinset_def, centeredIndexFinset_three,
      Finset.sum_product]; simp
  · change kernelMoment 3 laplacianKernel 1 = _
    rw [kernelMoment_apply_one, centeredBoxFinset_def, centeredIndexFinset_three,
      Finset.sum_product]; simp

/-- One step of the residual CNN iteration \eqref{aa_eq:residual_cnn}. -/
def resCnnStep (m n : ℕ) (κ u : (ℤ × ℤ) → ℝ) (i : ℤ × ℤ) : ℝ :=
  u i + NeuralNetwork.relu (discConvZero m n κ u i)
theorem resCnnStep_def (m n : ℕ) (κ u : (ℤ × ℤ) → ℝ) :
    resCnnStep m n κ u = fun i ↦ u i + NeuralNetwork.relu (discConvZero m n κ u i) := by rfl
@[simp, grind =] theorem resCnnStep_apply (m n : ℕ) (κ u : (ℤ × ℤ) → ℝ) (i : ℤ × ℤ) :
    resCnnStep m n κ u i = u i + NeuralNetwork.relu (discConvZero m n κ u i) := by rfl

/-- $k$-step residual CNN trajectory starting from $u_0$. -/
def resCnnIter (m n : ℕ) (κ u0 : (ℤ × ℤ) → ℝ) (k : ℕ) (i : ℤ × ℤ) : ℝ :=
  (resCnnStep m n κ)^[k] u0 i
theorem resCnnIter_def (m n : ℕ) (κ u0 : (ℤ × ℤ) → ℝ) (k : ℕ) :
    resCnnIter m n κ u0 k = (resCnnStep m n κ)^[k] u0 := by rfl
@[simp, grind =] theorem resCnnIter_apply (m n : ℕ) (κ u0 : (ℤ × ℤ) → ℝ) (k : ℕ)
    (i : ℤ × ℤ) : resCnnIter m n κ u0 k i = (resCnnStep m n κ)^[k] u0 i := by rfl
@[simp] theorem resCnnIter_zero (m n : ℕ) (κ u0 : (ℤ × ℤ) → ℝ) :
    resCnnIter m n κ u0 0 = u0 := by rfl
@[simp] theorem resCnnIter_succ (m n : ℕ) (κ u0 : (ℤ × ℤ) → ℝ) (k : ℕ) :
    resCnnIter m n κ u0 (k + 1) = resCnnStep m n κ (resCnnIter m n κ u0 k) :=
  Function.iterate_succ_apply' _ _ _

/-- Order-$\alpha$ scaled differential layer
$\mathrm{Diff}_\alpha^n(\kappa, u) = (\kappa * u) / \Delta x^\alpha =
n^\alpha (\kappa * u)$. -/
def diffAlphaLayer (α n m : ℕ) (κ u : (ℤ × ℤ) → ℝ) : (ℤ × ℤ) → ℝ :=
  fun i ↦ (n : ℝ) ^ α * discConvZero m n κ u i
theorem diffAlphaLayer_def (α n m : ℕ) (κ u : (ℤ × ℤ) → ℝ) :
    diffAlphaLayer α n m κ u = fun i ↦ (n : ℝ) ^ α * discConvZero m n κ u i := by rfl
@[simp, grind =] theorem diffAlphaLayer_apply (α n m : ℕ) (κ u : (ℤ × ℤ) → ℝ) (i : ℤ × ℤ) :
    diffAlphaLayer α n m κ u i = (n : ℝ) ^ α * discConvZero m n κ u i := by rfl

theorem diffAlphaLayer_eq_div_pow (α n m : ℕ) (κ u : (ℤ × ℤ) → ℝ) (i : ℤ × ℤ) :
    discConvZero m n κ u i / ((1 / (n : ℝ)) ^ α) = diffAlphaLayer α n m κ u i := by
  rw [diffAlphaLayer_apply, one_div, inv_pow, div_inv_eq_mul, mul_comm]

/-- One step of the explicit finite-difference ReLU scheme \eqref{aa_eq:findiffscheme}. -/
def finDiffReluStep (α m n : ℕ) (c dt : ℝ) (κ u : (ℤ × ℤ) → ℝ) (i : ℤ × ℤ) : ℝ :=
  u i + (c * dt) * NeuralNetwork.relu (diffAlphaLayer α n m κ u i)
theorem finDiffReluStep_def (α m n : ℕ) (c dt : ℝ) (κ u : (ℤ × ℤ) → ℝ) :
    finDiffReluStep α m n c dt κ u =
      fun i ↦ u i + (c * dt) * NeuralNetwork.relu (diffAlphaLayer α n m κ u i) := by rfl
@[simp, grind =] theorem finDiffReluStep_apply (α m n : ℕ) (c dt : ℝ) (κ u : (ℤ × ℤ) → ℝ)
    (i : ℤ × ℤ) : finDiffReluStep α m n c dt κ u i =
      u i + (c * dt) * NeuralNetwork.relu (diffAlphaLayer α n m κ u i) := by rfl

/-- $k$-step trajectory of `finDiffReluStep`. -/
def finDiffReluIter (α m n : ℕ) (c dt : ℝ) (κ u0 : (ℤ × ℤ) → ℝ) (k : ℕ) (i : ℤ × ℤ) : ℝ :=
  (finDiffReluStep α m n c dt κ)^[k] u0 i
theorem finDiffReluIter_def (α m n : ℕ) (c dt : ℝ) (κ u0 : (ℤ × ℤ) → ℝ) (k : ℕ) :
    finDiffReluIter α m n c dt κ u0 k = (finDiffReluStep α m n c dt κ)^[k] u0 := by rfl
@[simp, grind =] theorem finDiffReluIter_apply (α m n : ℕ) (c dt : ℝ) (κ u0 : (ℤ × ℤ) → ℝ)
    (k : ℕ) (i : ℤ × ℤ) :
    finDiffReluIter α m n c dt κ u0 k i = (finDiffReluStep α m n c dt κ)^[k] u0 i := by rfl
@[simp] theorem finDiffReluIter_zero (α m n : ℕ) (c dt : ℝ) (κ u0 : (ℤ × ℤ) → ℝ) :
    finDiffReluIter α m n c dt κ u0 0 = u0 := by rfl
@[simp] theorem finDiffReluIter_succ (α m n : ℕ) (c dt : ℝ) (κ u0 : (ℤ × ℤ) → ℝ) (k : ℕ) :
    finDiffReluIter α m n c dt κ u0 (k + 1) =
      finDiffReluStep α m n c dt κ (finDiffReluIter α m n c dt κ u0 k) :=
  Function.iterate_succ_apply' _ _ _

/-- Discrete $\ell^\infty$ norm $\|u\|_\infty = \sup_{i \in [n]^2} |u_i|$ on `[n]^2`. -/
noncomputable def supNorm (n : ℕ) (u : (ℤ × ℤ) → ℝ) : ℝ :=
  ((centeredBoxFinset n).sup (fun i ↦ ‖u i‖₊) : NNReal)
theorem supNorm_def (n : ℕ) :
    supNorm n = fun u ↦ (((centeredBoxFinset n).sup (fun i ↦ ‖u i‖₊) : NNReal) : ℝ) := by rfl
@[simp, grind =] theorem supNorm_apply (n : ℕ) (u : (ℤ × ℤ) → ℝ) :
    supNorm n u = (((centeredBoxFinset n).sup (fun i ↦ ‖u i‖₊) : NNReal) : ℝ) := by rfl

theorem abs_le_supNorm {n : ℕ} (u : (ℤ × ℤ) → ℝ) {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n) :
    |u i| ≤ supNorm n u := by
  have hle : ‖u i‖₊ ≤ (centeredBoxFinset n).sup (fun j ↦ ‖u j‖₊) :=
    Finset.le_sup (f := fun j ↦ ‖u j‖₊) hi
  simpa [supNorm_apply, coe_nnNorm, Real.norm_eq_abs] using NNReal.coe_le_coe.mpr hle

theorem supNorm_le_iff {n : ℕ} (u : (ℤ × ℤ) → ℝ) {C : ℝ} (hC : 0 ≤ C) :
    supNorm n u ≤ C ↔ ∀ i ∈ centeredBoxFinset n, |u i| ≤ C := by
  rw [supNorm_apply, ← NNReal.coe_mk C hC, NNReal.coe_le_coe, Finset.sup_le_iff]
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · simpa [coe_nnNorm, Real.norm_eq_abs] using NNReal.coe_le_coe.mpr (h i hi)
  · exact NNReal.coe_le_coe.mp (by simpa [coe_nnNorm, Real.norm_eq_abs] using h i hi)

/-- Conditional stability ([Strikwerda 2004, Definition 1.5.1]) under a step schedule `dt`. -/
def IsConditionallyStable (α m : ℕ) (c : ℝ) (κ : (ℤ × ℤ) → ℝ) (dt : ℕ → ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ), 0 < n → ∀ (u0 : (ℤ × ℤ) → ℝ) (k : ℕ), (k : ℝ) * dt n ≤ T →
      supNorm n (finDiffReluIter α m n c (dt n) κ u0 k) ≤ C * supNorm n u0
theorem isConditionallyStable_def (α m : ℕ) (c : ℝ) (κ : (ℤ × ℤ) → ℝ) (dt : ℕ → ℝ) :
    IsConditionallyStable α m c κ dt =
      (∀ T : ℝ, 0 < T → ∃ C : ℝ, 0 ≤ C ∧
        ∀ (n : ℕ), 0 < n → ∀ (u0 : (ℤ × ℤ) → ℝ) (k : ℕ), (k : ℝ) * dt n ≤ T →
          supNorm n (finDiffReluIter α m n c (dt n) κ u0 k) ≤ C * supNorm n u0) := by rfl
@[simp, grind =] theorem isConditionallyStable_iff (α m : ℕ) (c : ℝ) (κ : (ℤ × ℤ) → ℝ)
    (dt : ℕ → ℝ) : IsConditionallyStable α m c κ dt ↔
      (∀ T : ℝ, 0 < T → ∃ C : ℝ, 0 ≤ C ∧
        ∀ (n : ℕ), 0 < n → ∀ (u0 : (ℤ × ℤ) → ℝ) (k : ℕ), (k : ℝ) * dt n ≤ T →
          supNorm n (finDiffReluIter α m n c (dt n) κ u0 k) ≤ C * supNorm n u0) := Iff.rfl

/-- Under the CFL condition $0 \le c \, \Delta t$ and $c \, \Delta t / \Delta x^\alpha = 1$,
the finite-difference ReLU step agrees with the unscaled residual CNN step `resCnnStep`. -/
theorem finDiffReluStep_eq_resCnnStep_of_cfl (α m n : ℕ) {c dt : ℝ} (hnonneg : 0 ≤ c * dt)
    (hcfl : c * dt * (n : ℝ) ^ α = 1) (κ u : (ℤ × ℤ) → ℝ) :
    finDiffReluStep α m n c dt κ u = resCnnStep m n κ u := by
  ext i
  rw [finDiffReluStep_apply, resCnnStep_apply, diffAlphaLayer_apply,
    ← NeuralNetwork.relu_mul_of_nonneg hnonneg,
    show (c * dt) * ((n : ℝ) ^ α * discConvZero m n κ u i) =
      (c * dt * (n : ℝ) ^ α) * discConvZero m n κ u i by ring, hcfl, one_mul]

/-- Under the CFL condition, the iterated finite-difference ReLU scheme equals `resCnnIter`. -/
theorem finDiffReluIter_eq_resCnnIter_of_cfl (α m n : ℕ) {c dt : ℝ} (hnonneg : 0 ≤ c * dt)
    (hcfl : c * dt * (n : ℝ) ^ α = 1) (κ u0 : (ℤ × ℤ) → ℝ) (k : ℕ) :
    finDiffReluIter α m n c dt κ u0 k = resCnnIter m n κ u0 k := by
  rw [finDiffReluIter_def, resCnnIter_def,
    funext fun u ↦ finDiffReluStep_eq_resCnnStep_of_cfl α m n hnonneg hcfl κ u]

/-- Substituting `diffAlphaLayer` into a residual ReLU step matches `finDiffReluStep` with
$\Delta t = 1/c$ ($c \ne 0$). -/
theorem diffAlpha_scheme_eq_finDiffReluStep (α m n : ℕ) {c : ℝ} (hc : c ≠ 0)
    (κ u : (ℤ × ℤ) → ℝ) (i : ℤ × ℤ) :
    u i + NeuralNetwork.relu (diffAlphaLayer α n m κ u i) =
      finDiffReluStep α m n c c⁻¹ κ u i := by
  rw [finDiffReluStep_apply, mul_inv_cancel₀ hc, one_mul]

/-- Under the CFL scaling $\Delta t = c (1/n)^\alpha$ ($c > 0, T > 0, \alpha \ge 1$), the step
count $T / (c (1/n)^\alpha) \to \infty$ as $n \to \infty$. -/
theorem tendsto_cfl_stepCount_atTop {c T : ℝ} (hc : 0 < c) (hT : 0 < T) {α : ℕ} (hα : 1 ≤ α) :
    Filter.Tendsto (fun n : ℕ ↦ T / (c * (1 / (n : ℝ)) ^ α)) Filter.atTop Filter.atTop := by
  have hpow : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ tendsto_natCast_atTop_atTop
    exact Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
      simpa using pow_le_pow_right₀ (by exact_mod_cast hn : (1 : ℝ) ≤ n) hα⟩
  refine (Filter.Tendsto.const_mul_atTop (div_pos hT hc) hpow).congr'
    (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  dsimp only; rw [one_div, inv_pow, mul_comm c _, ← div_div, div_inv_eq_mul]; ring

/-- Footnote 5 convolution evaluation: for a point mass $u_0$ supported at $-j$ with value
$\kappa_j$, $(\kappa * u_0)_{(0, 0)} = \kappa_j^2$. -/
theorem discConvZero_dirac_at_zero (m n : ℕ) (κ : (ℤ × ℤ) → ℝ) {j : ℤ × ℤ}
    (hj : j ∈ centeredBoxFinset m) (h0 : (0, 0) ∈ centeredBoxFinset n)
    (hnj : -j ∈ centeredBoxFinset n) :
    discConvZero m n κ (fun q ↦ if q = -j then κ j else 0) (0, 0) = (κ j) ^ 2 := by
  rw [discConvZero_of_mem m n κ _ h0]
  have hterm : ∀ r ∈ centeredBoxFinset m,
      κ r * zeroPadGrid n (fun q ↦ if q = -j then κ j else 0) ((0, 0) - r) =
        if r = j then (κ j) ^ 2 else 0 := by
    intro r _
    rw [show ((0 : ℤ), (0 : ℤ)) - r = -r from Prod.ext (zero_sub _) (zero_sub _)]
    by_cases hr : r = j
    · subst hr; rw [zeroPadGrid_of_mem n _ hnj]; simp [sq]
    · have hne : -r ≠ -j := fun h ↦ hr (neg_inj.mp h)
      by_cases hnr : -r ∈ centeredBoxFinset n
      · rw [zeroPadGrid_of_mem n _ hnr]; simp [hne, hr]
      · rw [zeroPadGrid_of_notMem n _ hnr]; simp [hr]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp [hj]

/-- Sup-norm of the single-spike initial datum `fun q ↦ if q = -j then κ j else 0`. -/
theorem supNorm_dirac {n : ℕ} (κ : (ℤ × ℤ) → ℝ) {j : ℤ × ℤ} (hnj : -j ∈ centeredBoxFinset n) :
    supNorm n (fun q ↦ if q = -j then κ j else 0) = |κ j| := by
  refine le_antisymm ?_ (by simpa using abs_le_supNorm (fun q ↦ if q = -j then κ j else 0) hnj)
  rw [supNorm_le_iff _ (abs_nonneg _)]
  intro q _; by_cases hq : q = -j <;> simp [hq]

/-- Footnote 5 single-step value at `(0, 0)`: `ReLU` acts as identity on $n^\alpha \kappa_j^2$. -/
theorem finDiffReluStep_dirac_at_zero (α m n : ℕ) (c dt : ℝ) (κ : (ℤ × ℤ) → ℝ) {j : ℤ × ℤ}
    (hj : j ∈ centeredBoxFinset m) (h0 : (0, 0) ∈ centeredBoxFinset n)
    (hnj : -j ∈ centeredBoxFinset n) :
    finDiffReluStep α m n c dt κ (fun q ↦ if q = -j then κ j else 0) (0, 0) =
      (if (0, 0) = -j then κ j else 0) + c * dt * (n : ℝ) ^ α * (κ j) ^ 2 := by
  rw [finDiffReluStep_apply, diffAlphaLayer_apply, discConvZero_dirac_at_zero m n κ hj h0 hnj,
    NeuralNetwork.relu_eq_self_of_nonneg (by positivity)]; ring

/-- Footnote 5 sup-norm lower bound on one step of `finDiffReluStep`. -/
theorem supNorm_finDiffReluStep_dirac_ge (α m n : ℕ) (c dt : ℝ) (κ : (ℤ × ℤ) → ℝ) {j : ℤ × ℤ}
    (hj : j ∈ centeredBoxFinset m) (h0 : (0, 0) ∈ centeredBoxFinset n)
    (hnj : -j ∈ centeredBoxFinset n) :
    |c * dt| * (n : ℝ) ^ α * (κ j) ^ 2 - |κ j| ≤
      supNorm n (finDiffReluStep α m n c dt κ (fun q ↦ if q = -j then κ j else 0)) := by
  let u0 : (ℤ × ℤ) → ℝ := fun q ↦ if q = -j then κ j else 0
  have hsup : |finDiffReluStep α m n c dt κ u0 (0, 0)| ≤
      supNorm n (finDiffReluStep α m n c dt κ u0) := abs_le_supNorm _ h0
  rw [finDiffReluStep_dirac_at_zero α m n c dt κ hj h0 hnj] at hsup
  have hu0_abs : |u0 (0, 0)| ≤ |κ j| := by by_cases h : (0, 0) = -j <;> simp [u0, h]
  have h1 := abs_add_le (u0 (0, 0) + c * dt * (n : ℝ) ^ α * (κ j) ^ 2) (-u0 (0, 0))
  have h2 : u0 (0, 0) + c * dt * (n : ℝ) ^ α * (κ j) ^ 2 + -u0 (0, 0) =
      c * dt * (n : ℝ) ^ α * (κ j) ^ 2 := by ring
  rw [h2, abs_neg, abs_mul, abs_mul,
    show |(n : ℝ) ^ α| = (n : ℝ) ^ α from abs_of_nonneg (by positivity),
    show |(κ j) ^ 2| = (κ j) ^ 2 from abs_of_nonneg (by positivity)] at h1
  change |u0 (0, 0) + c * dt * (n : ℝ) ^ α * (κ j) ^ 2| ≤ _ at hsup
  linarith

/-- Footnote 5 blowup: whenever $|c| \, \Delta t \, n^\alpha \to \infty$ along a filter $F$, the
one-step sup-norm $\|u^n(t_1)\|_\infty$ diverges to $+\infty$. -/
theorem tendsto_supNorm_finDiffReluStep_dirac {ι : Type*} {F : Filter ι} (α m : ℕ)
    (n : ι → ℕ) (c : ℝ) (dt : ι → ℝ) (κ : (ℤ × ℤ) → ℝ) {j : ℤ × ℤ}
    (hj : j ∈ centeredBoxFinset m) (hκ : κ j ≠ 0)
    (hgrid : ∀ᶠ x in F, (0, 0) ∈ centeredBoxFinset (n x) ∧
      -j ∈ centeredBoxFinset (n x) ∧ 0 ≤ dt x)
    (hblow : Filter.Tendsto (fun x ↦ |c| * (dt x * (n x : ℝ) ^ α)) F Filter.atTop) :
    Filter.Tendsto
      (fun x ↦ supNorm (n x)
        (finDiffReluStep α m (n x) c (dt x) κ (fun q ↦ if q = -j then κ j else 0)))
      F Filter.atTop := by
  have hlin : Filter.Tendsto
      (fun x ↦ |c| * (dt x * (n x : ℝ) ^ α) * (κ j) ^ 2 - |κ j|) F Filter.atTop :=
    Filter.tendsto_atTop.mpr fun B ↦
      ((hblow.atTop_mul_const (sq_pos_of_ne_zero hκ)).eventually
        (Filter.eventually_ge_atTop (B + |κ j|))).mono fun _ h ↦ by linarith
  refine Filter.tendsto_atTop_mono' F (hgrid.mono fun x ⟨h0, hnj, hdt⟩ ↦ ?_) hlin
  have hge := supNorm_finDiffReluStep_dirac_ge α m (n x) c (dt x) κ hj h0 hnj
  rwa [abs_mul, abs_of_nonneg hdt, mul_assoc |c| (dt x)] at hge

private lemma neg_mem_centeredBoxFinset_of_large {n : ℕ} (j : ℤ × ℤ)
    (hn : 2 * max j.1.natAbs j.2.natAbs + 2 ≤ n) : -j ∈ centeredBoxFinset n := by
  rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]
  simp only [Prod.fst_neg, Prod.snd_neg]
  rcases Int.natAbs_eq j.1 with hj1 | hj1 <;> rcases Int.natAbs_eq j.2 with hj2 | hj2 <;> omega

/-- Any nonzero kernel fails conditional stability whenever $\Delta t(n)$ is bounded above while
$|c| \, \Delta t(n) \, n^\alpha \to \infty$. -/
theorem not_isConditionallyStable_of_tendsto (α m : ℕ) (c : ℝ) (κ : (ℤ × ℤ) → ℝ)
    (dt : ℕ → ℝ) {j : ℤ × ℤ} (hj : j ∈ centeredBoxFinset m) (hκ : κ j ≠ 0)
    (hdt_nonneg : ∀ᶠ n in Filter.atTop, 0 ≤ dt n)
    (hdt_bdd : ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ᶠ n in Filter.atTop, dt n ≤ T₀)
    (hblow : Filter.Tendsto (fun n : ℕ ↦ |c| * (dt n * (n : ℝ) ^ α))
      Filter.atTop Filter.atTop) :
    ¬ IsConditionallyStable α m c κ dt := by
  intro hstab
  obtain ⟨T₀, hT₀, hdt_le⟩ := hdt_bdd
  obtain ⟨C, _, hbound⟩ := hstab T₀ hT₀
  let u0 : (ℤ × ℤ) → ℝ := fun q ↦ if q = -j then κ j else 0
  let N₀ := 2 * max j.1.natAbs j.2.natAbs + 2
  have hidx : ∀ᶠ n in Filter.atTop, (0, 0) ∈ centeredBoxFinset n ∧ -j ∈ centeredBoxFinset n :=
    Filter.eventually_atTop.mpr ⟨max 1 N₀, fun n hn ↦
      ⟨zero_mem_centeredBoxFinset (by omega), neg_mem_centeredBoxFinset_of_large j (by omega)⟩⟩
  have hgrid : ∀ᶠ n in Filter.atTop,
      (0, 0) ∈ centeredBoxFinset n ∧ -j ∈ centeredBoxFinset n ∧ 0 ≤ dt n :=
    (hidx.and hdt_nonneg).mono fun _ h ↦ ⟨h.1.1, h.1.2, h.2⟩
  have hdiv := tendsto_supNorm_finDiffReluStep_dirac α m (fun n ↦ n) c dt κ hj hκ hgrid hblow
  have hev := (hgrid.and hdt_le).and (hdiv.eventually (Filter.eventually_gt_atTop (C * |κ j|)))
  obtain ⟨n, ⟨⟨h0, hnj, _⟩, hdtT⟩, hsup_gt⟩ := hev.exists
  have hnpos : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by simp [hn0] at h0
  have hle := hbound n hnpos u0 1 (by simpa using hdtT)
  rw [finDiffReluIter_succ, finDiffReluIter_zero, supNorm_dirac κ hnj] at hle
  linarith

/-- Instability of the differential-layer PDE scheme ($\Delta t = 1/c$, $c > 0$, $\alpha \ge 1$):
no nontrivial kernel yields a conditionally stable scheme. -/
theorem not_isConditionallyStable_diffAlpha_scheme {α : ℕ} (hα : 1 ≤ α) (m : ℕ) {c : ℝ}
    (hc : 0 < c) (κ : (ℤ × ℤ) → ℝ) {j : ℤ × ℤ} (hj : j ∈ centeredBoxFinset m)
    (hκ : κ j ≠ 0) :
    ¬ IsConditionallyStable α m c κ (fun _ ↦ c⁻¹) := by
  have hblow : Filter.Tendsto (fun n : ℕ ↦ |c| * (c⁻¹ * (n : ℝ) ^ α))
      Filter.atTop Filter.atTop := by
    have hpow : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono' Filter.atTop ?_ tendsto_natCast_atTop_atTop
      exact Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
        simpa using pow_le_pow_right₀ (by exact_mod_cast hn : (1 : ℝ) ≤ n) hα⟩
    refine hpow.congr fun n ↦ ?_
    rw [abs_of_pos hc, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  exact not_isConditionallyStable_of_tendsto α m c κ (fun _ ↦ c⁻¹) hj hκ
    (Filter.Eventually.of_forall fun _ ↦ inv_nonneg.mpr hc.le)
    ⟨c⁻¹, inv_pos.mpr hc, Filter.Eventually.of_forall fun _ ↦ le_rfl⟩
    hblow

/-- Counterexample refuting the literal norm formula `\|u^n(t_0)\| = \kappa_j` and lower bound
`\|u^n(t_1)\| \ge ||\kappa_j| - |c| (\Delta t / \Delta x^\alpha) \kappa_j^2|` in Footnote 5
(`main.tex` lines 630–631): for `n = 3, m = 3, α = 1`, kernel `(0, 0) ↦ -10`, `(1, 0) ↦ -1`,
`j = (1, 0)`, `c = 1 / 30`, `dt = 1`, we have `supNorm 3 u0 = 1 ≠ -1 = κ j`, while
`supNorm 3 u1 = 1 / 10 < 9 / 10 = ||κ j| - |c| * (dt / (1 / 3 : ℝ) ^ 1) * (κ j) ^ 2|`. -/
theorem footnote5_literal_counterexample :
    let κ : (ℤ × ℤ) → ℝ := fun q ↦ if q = (0, 0) then -10 else if q = (1, 0) then -1 else 0
    let j : ℤ × ℤ := (1, 0)
    let u0 : (ℤ × ℤ) → ℝ := fun q ↦ if q = -j then κ j else 0
    let u1 : (ℤ × ℤ) → ℝ := finDiffReluStep 1 3 3 (1 / 30) 1 κ u0
    j ∈ centeredBoxFinset 3 ∧ κ j = -1 ∧ supNorm 3 u0 = 1 ∧ supNorm 3 u0 ≠ κ j ∧
      supNorm 3 u1 = 1 / 10 ∧
      |(|κ j| - |(1 / 30 : ℝ)| * (1 / (1 / (3 : ℝ)) ^ 1) * (κ j) ^ 2)| = 9 / 10 ∧
      supNorm 3 u1 < |(|κ j| - |(1 / 30 : ℝ)| * (1 / (1 / (3 : ℝ)) ^ 1) * (κ j) ^ 2)| := by
  dsimp only
  let κ : (ℤ × ℤ) → ℝ := fun q ↦ if q = (0, 0) then -10 else if q = (1, 0) then -1 else 0
  let j : ℤ × ℤ := (1, 0)
  let u0 : (ℤ × ℤ) → ℝ := fun q ↦ if q = -j then κ j else 0
  let u1 : (ℤ × ℤ) → ℝ := finDiffReluStep 1 3 3 (1 / 30) 1 κ u0
  have hj : j ∈ centeredBoxFinset 3 := by
    dsimp only [j]; rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]
    omega
  have hnj : -j ∈ centeredBoxFinset 3 := by
    dsimp only [j]; rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]
    decide
  have hκ00 : κ (0, 0) = -10 := by simp [κ]
  have hκ10 : κ (1, 0) = -1 := by simp [κ]
  have hκj : κ j = -1 := hκ10
  have hsup0 : supNorm 3 u0 = 1 := by
    rw [supNorm_dirac κ hnj, hκj]; norm_num
  have hsub : {(0, 0), (1, 0)} ⊆ centeredBoxFinset 3 := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;>
      · simp only [mem_centeredBoxFinset, mem_centeredIndexFinset]; omega
  have hu0_def : ∀ q : ℤ × ℤ, u0 q = if q = (-1, 0) then -1 else 0 := fun q ↦ by
    simp only [u0, j, hκ10]; rfl
  have hz_eq : ∀ i : ℤ × ℤ, i ∈ centeredBoxFinset 3 →
      discConvZero 3 3 κ u0 i =
        (-10) * zeroPadGrid 3 u0 i + (-1) * zeroPadGrid 3 u0 (i.1 - 1, i.2) := by
    intro i hi
    rw [discConvZero_of_mem _ _ _ _ hi, ← Finset.sum_subset hsub]
    · rw [Finset.sum_pair (by decide), hκ00, hκ10,
        show i - (0, 0) = i from Prod.ext (sub_zero _) (sub_zero _),
        show i - (1, 0) = (i.1 - 1, i.2) from Prod.ext rfl (sub_zero _)]
    · intro q _ hq
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      simp [κ, hq.1, hq.2]
  have hconv : ∀ i ∈ centeredBoxFinset 3,
      discConvZero 3 3 κ u0 i =
        if i = (-1, 0) then 10 else if i = (0, 0) then 1 else 0 := by
    intro i hi
    rw [hz_eq i hi]
    have hm10 : ((-1 : ℤ), (0 : ℤ)) ∈ centeredBoxFinset 3 := hnj
    by_cases him1 : i = (-1, 0)
    · subst him1
      have hout : ((-1 : ℤ) - 1, (0 : ℤ)) ∉ centeredBoxFinset 3 := by
        rw [mem_centeredBoxFinset, mem_centeredIndexFinset]; omega
      rw [zeroPadGrid_of_mem _ _ hm10, zeroPadGrid_of_notMem _ _ hout, hu0_def]
      norm_num
    · have hu0_i : zeroPadGrid 3 u0 i = 0 := by
        by_cases hmem : i ∈ centeredBoxFinset 3
        · rw [zeroPadGrid_of_mem _ _ hmem, hu0_def, ite_eq_right_iff.mpr fun h ↦ absurd h him1]
        · exact zeroPadGrid_of_notMem _ _ hmem
      rw [hu0_i, mul_zero, zero_add]
      by_cases hi0 : i = (0, 0)
      · subst hi0
        have hsub0 : ((0 : ℤ) - 1, (0 : ℤ)) = (-1, 0) := by norm_num
        rw [hsub0, zeroPadGrid_of_mem _ _ hm10, hu0_def]
        norm_num [him1]
      · have hne_prev : (i.1 - 1, i.2) ≠ (-1, 0) := fun h ↦ hi0 <| by
          have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
          dsimp only at h1 h2; ext <;> omega
        have hz_prev : zeroPadGrid 3 u0 (i.1 - 1, i.2) = 0 := by
          by_cases hmem : (i.1 - 1, i.2) ∈ centeredBoxFinset 3
          · rw [zeroPadGrid_of_mem _ _ hmem, hu0_def,
              ite_eq_right_iff.mpr fun h ↦ absurd h hne_prev]
          · exact zeroPadGrid_of_notMem _ _ hmem
        rw [hz_prev, mul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h him1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hi0]
  have hu1_val : ∀ i ∈ centeredBoxFinset 3,
      u1 i = if i = (0, 0) then 1 / 10 else 0 := by
    intro i hi
    rw [show u1 i = finDiffReluStep 1 3 3 (1 / 30) 1 κ u0 i from rfl, finDiffReluStep_apply,
      diffAlphaLayer_apply, hconv i hi, hu0_def]
    by_cases him1 : i = (-1, 0)
    · subst him1
      simp only [↓reduceIte, pow_one, Nat.cast_ofNat]
      rw [show (3 : ℝ) * 10 = 30 by norm_num,
        NeuralNetwork.relu_eq_self_of_nonneg (by norm_num)]
      norm_num
    · by_cases hi0 : i = (0, 0)
      · subst hi0
        simp only [him1, ↓reduceIte, pow_one, Nat.cast_ofNat]
        rw [NeuralNetwork.relu_eq_self_of_nonneg (by norm_num)]
        norm_num
      · simp [him1, hi0, NeuralNetwork.relu_zero]
  have hsup1 : supNorm 3 u1 = 1 / 10 := by
    have h00 : ((0 : ℤ), (0 : ℤ)) ∈ centeredBoxFinset 3 := zero_mem_centeredBoxFinset (by norm_num)
    refine le_antisymm ?_ ?_
    · rw [supNorm_le_iff _ (by norm_num)]
      intro i hi
      rw [hu1_val i hi]
      split_ifs <;> norm_num
    · have habs := abs_le_supNorm u1 h00
      rw [hu1_val _ h00] at habs
      simpa using habs
  have hbound :
      |(|κ j| - |(1 / 30 : ℝ)| * (1 / (1 / (3 : ℝ)) ^ 1) * (κ j) ^ 2)| = 9 / 10 := by
    rw [hκj]; norm_num
  refine ⟨hj, hκj, hsup0, ?_, hsup1, hbound, ?_⟩
  · change supNorm 3 u0 ≠ κ j
    rw [hsup0, hκj]; norm_num
  · change supNorm 3 u1 < |(|κ j| - |(1 / 30 : ℝ)| * (1 / (1 / (3 : ℝ)) ^ 1) * (κ j) ^ 2)|
    rw [hsup1, hbound]; norm_num

end PDEPerspective

end Papers.arxiv_2608_05839
