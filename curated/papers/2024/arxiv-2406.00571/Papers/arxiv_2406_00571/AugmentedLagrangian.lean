module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisha Dayag, Kevin Bui, Fredrick Park,
   Jack Xin, "An Image Segmentation Model with Transformed Total Variation", arXiv:2406.00571
   (v1), https://arxiv.org/abs/2406.00571v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Papers.arxiv_2406_00571.ProximalTL1
public import Papers.arxiv_2406_00571.SegmentationModel

/-!
# Augmented Lagrangian and Subproblem Optimality for TTV Segmentation

Formalizes the Section 2 Augmented Lagrangian functional `ℒ(U, D, V, p, q, c)` and the closed-form
primal subproblem reductions, variational equivalences, and global optimality/uniqueness theorems
for the `U`-subproblem (simplex projection) and `D`-subproblem (pixelwise TL1 proximal operator)
from Elisha Dayag, Kevin Bui, Fredrick Park, and Jack Xin, *An Image Segmentation Model with
Transformed Total Variation*, `arXiv:2406.00571v1` (`https://arxiv.org/abs/2406.00571v1`).

## Main declarations

* **Augmented Lagrangian**:
  * `ttvAugLagrangianReal`, `ttvAugLagrangianReal_def`, `ttvAugLagrangianReal_eq_energy_of_eq`
  * `ttvAugLagrangian`, `ttvAugLagrangian_def`, `ttvAugLagrangian_of_mem`,
    `ttvAugLagrangian_of_notMem`, `ttvAugLagrangian_eq_energy_of_eq`
* **`U`-subproblem (simplex projection)**:
  * `fidelityMap`, `fidelityMap_def`, `fidelityMap_apply`, `inner_fidelityMap_eq_fidelityInner`
  * `uSubproblemTarget`, `uSubproblemTarget_def`, `uSubproblemTarget_apply`, `uUpdate`,
    `uUpdate_def`, `uUpdate_mem_fuzzySimplex`, `ttvAugLagrangianReal_uSubproblem_decomp`,
    `ttvAugLagrangian_uUpdate_le`, `eq_uUpdate_of_ttvAugLagrangian_le`
* **`D`-subproblem (TL1 proximal operator)**:
  * `dSubproblemObj`, `dSubproblemObj_def`, `dUpdate`, `dUpdate_def`, `dUpdate_fst`, `dUpdate_snd`,
    `ttvAugLagrangianReal_dSubproblem_decomp`, `dSubproblemObj_dUpdate_le`,
    `dSubproblemObj_dUpdate_lt`, `ttvAugLagrangianReal_dUpdate_le`, `ttvAugLagrangian_dUpdate_le`

## Source correspondence

`arXiv:2406.00571v1` (`conference_101719.tex`), Section 2:

* Augmented Lagrangian `\mathcal{L}(U, D, V, p, q, c)` (lines 143–148): `ttvAugLagrangianReal`,
  `ttvAugLagrangian`, `ttvAugLagrangian_eq_energy_of_eq`.
* `U`-subproblem rewrite and simplex projection (lines 158–164): `fidelityMap`,
  `uSubproblemTarget`, `uUpdate`, `ttvAugLagrangianReal_uSubproblem_decomp`,
  `ttvAugLagrangian_uUpdate_le`, `eq_uUpdate_of_ttvAugLagrangian_le`.
* `D`-subproblem  and  (lines 165–177): `dSubproblemObj`,
  `dUpdate`, `dSubproblemObj_dUpdate_le`, `dSubproblemObj_dUpdate_lt`,
  `ttvAugLagrangian_dUpdate_le`.

## Formalization Notes

None (see `SimplexProjection.lean` and `SegmentationModel.lean` for display-index notes on lines
133 and 155).
-/

@[expose] public section

namespace Papers.arxiv_2406_00571

open scoped InnerProductSpace

/-! ### 1. Augmented Lagrangian functional -/

section AugmentedLagrangian

variable {m n N : ℕ} [NeZero m] [NeZero n]

/-- Finite real part of the TTV segmentation augmented Lagrangian `ℒ(U, D, V, p, q, c)` without
the extended-real simplex indicator `χ_𝒮(U)`. -/
noncomputable def ttvAugLagrangianReal
    (f : ImageSpace m n) (lam a β₁ β₂ : ℝ)
    (U : Fin N → ImageSpace m n) (D : Fin N → GradSpace m n)
    (V p : Fin N → ImageSpace m n) (q : Fin N → GradSpace m n)
    (c : Fin N → ℝ) : ℝ :=
  (∑ k : Fin N, (fidelityInner f (U k) (c k) + lam * ttvGradNorm a (D k))) +
    (∑ k : Fin N, (⟪p k, U k - V k⟫_ℝ + β₁ / 2 * ‖U k - V k‖ ^ 2)) +
    (∑ k : Fin N,
      (⟪q k, discreteGrad (V k) - D k⟫_ℝ + β₂ / 2 * ‖discreteGrad (V k) - D k‖ ^ 2))

/-- Unfolding identity for `ttvAugLagrangianReal`. -/
theorem ttvAugLagrangianReal_def
    (f : ImageSpace m n) (lam a β₁ β₂ : ℝ)
    (U : Fin N → ImageSpace m n) (D : Fin N → GradSpace m n)
    (V p : Fin N → ImageSpace m n) (q : Fin N → GradSpace m n)
    (c : Fin N → ℝ) :
    ttvAugLagrangianReal f lam a β₁ β₂ U D V p q c =
      (∑ k : Fin N, (fidelityInner f (U k) (c k) + lam * ttvGradNorm a (D k))) +
        (∑ k : Fin N, (⟪p k, U k - V k⟫_ℝ + β₁ / 2 * ‖U k - V k‖ ^ 2)) +
        (∑ k : Fin N,
          (⟪q k, discreteGrad (V k) - D k⟫_ℝ + β₂ / 2 * ‖discreteGrad (V k) - D k‖ ^ 2)) :=
  rfl

/-- Full extended-real augmented Lagrangian
`ℒ(U, D, V, p, q, c) = ttvAugLagrangianReal(...) + χ_𝒮(U)` using the canonical characteristic
indicator `VariationalAnalysis.charIndicator`. -/
noncomputable def ttvAugLagrangian
    (f : ImageSpace m n) (lam a β₁ β₂ : ℝ)
    (U : Fin N → ImageSpace m n) (D : Fin N → GradSpace m n)
    (V p : Fin N → ImageSpace m n) (q : Fin N → GradSpace m n)
    (c : Fin N → ℝ) : EReal :=
  (ttvAugLagrangianReal f lam a β₁ β₂ U D V p q c : EReal) +
    VariationalAnalysis.charIndicator (fuzzySimplex N m n) U

/-- Unfolding identity for `ttvAugLagrangian`. -/
theorem ttvAugLagrangian_def
    (f : ImageSpace m n) (lam a β₁ β₂ : ℝ)
    (U : Fin N → ImageSpace m n) (D : Fin N → GradSpace m n)
    (V p : Fin N → ImageSpace m n) (q : Fin N → GradSpace m n)
    (c : Fin N → ℝ) :
    ttvAugLagrangian f lam a β₁ β₂ U D V p q c =
      (ttvAugLagrangianReal f lam a β₁ β₂ U D V p q c : EReal) +
        VariationalAnalysis.charIndicator (fuzzySimplex N m n) U :=
  rfl

/-- On `U ∈ fuzzySimplex N m n`, `ttvAugLagrangian` coincides with
`(ttvAugLagrangianReal ... : EReal)`. -/
@[simp]
theorem ttvAugLagrangian_of_mem
    {f : ImageSpace m n} {lam a β₁ β₂ : ℝ}
    {U : Fin N → ImageSpace m n} (hU : U ∈ fuzzySimplex N m n)
    (D : Fin N → GradSpace m n) (V p : Fin N → ImageSpace m n)
    (q : Fin N → GradSpace m n) (c : Fin N → ℝ) :
    ttvAugLagrangian f lam a β₁ β₂ U D V p q c =
      (ttvAugLagrangianReal f lam a β₁ β₂ U D V p q c : EReal) := by
  rw [ttvAugLagrangian_def, VariationalAnalysis.charIndicator_of_mem hU, add_zero]

/-- Outside `fuzzySimplex N m n`, `ttvAugLagrangian` takes the value `⊤`. -/
@[simp]
theorem ttvAugLagrangian_of_notMem
    {f : ImageSpace m n} {lam a β₁ β₂ : ℝ}
    {U : Fin N → ImageSpace m n} (hU : U ∉ fuzzySimplex N m n)
    (D : Fin N → GradSpace m n) (V p : Fin N → ImageSpace m n)
    (q : Fin N → GradSpace m n) (c : Fin N → ℝ) :
    ttvAugLagrangian f lam a β₁ β₂ U D V p q c = ⊤ := by
  rw [ttvAugLagrangian_def, VariationalAnalysis.charIndicator_of_notMem hU, EReal.coe_add_top]

/-- Consistency of the variable splitting `V = U` and `D_k = ∇ V_k`: on the feasible manifold,
`ttvAugLagrangianReal` reduces exactly to `ttvSegmentationEnergy`. -/
theorem ttvAugLagrangianReal_eq_energy_of_eq
    (f : ImageSpace m n) (lam a β₁ β₂ : ℝ)
    (U p : Fin N → ImageSpace m n) (q : Fin N → GradSpace m n) (c : Fin N → ℝ) :
    ttvAugLagrangianReal f lam a β₁ β₂ U (fun k ↦ discreteGrad (U k)) U p q c =
      ttvSegmentationEnergy f lam a U c := by
  simp [ttvAugLagrangianReal_def, ttvSegmentationEnergy_def]

/-- Consistency of the full extended-real augmented Lagrangian with `ttvSegmentationEnergy` when
`U ∈ fuzzySimplex N m n`, `V = U`, and `D_k = ∇ U_k`. -/
theorem ttvAugLagrangian_eq_energy_of_eq
    {f : ImageSpace m n} {lam a β₁ β₂ : ℝ}
    {U : Fin N → ImageSpace m n} (hU : U ∈ fuzzySimplex N m n)
    (p : Fin N → ImageSpace m n) (q : Fin N → GradSpace m n) (c : Fin N → ℝ) :
    ttvAugLagrangian f lam a β₁ β₂ U (fun k ↦ discreteGrad (U k)) U p q c =
      (ttvSegmentationEnergy f lam a U c : EReal) := by
  rw [ttvAugLagrangian_of_mem hU, ttvAugLagrangianReal_eq_energy_of_eq]

end AugmentedLagrangian

/-! ### 2. `U`-subproblem: completing the square and simplex projection -/

section USubproblem

/-- Pixelwise squared-intensity discrepancy map `F_k = (f - c_k)^2` in `ImageSpace m n`. -/
def fidelityMap {m n N : ℕ} (f : ImageSpace m n) (c : Fin N → ℝ) : Fin N → ImageSpace m n :=
  fun k ↦ mkImage fun i j ↦ (f (i, j) - c k) ^ 2

/-- Unfolding identity for `fidelityMap`. -/
theorem fidelityMap_def {m n N : ℕ} (f : ImageSpace m n) (c : Fin N → ℝ) :
    fidelityMap f c = fun k ↦ mkImage fun i j ↦ (f (i, j) - c k) ^ 2 :=
  rfl

/-- Pixel evaluation of `fidelityMap f c k`. -/
@[simp]
theorem fidelityMap_apply {m n N : ℕ} (f : ImageSpace m n) (c : Fin N → ℝ)
    (k : Fin N) (i : Fin m) (j : Fin n) :
    fidelityMap f c k (i, j) = (f (i, j) - c k) ^ 2 :=
  rfl

/-- Inner-product representation `⟪F_k, u_k⟫ = fidelityInner f u_k c_k`. -/
theorem inner_fidelityMap_eq_fidelityInner {m n N : ℕ}
    (f : ImageSpace m n) (c : Fin N → ℝ) (k : Fin N) (u : ImageSpace m n) :
    ⟪fidelityMap f c k, u⟫_ℝ = fidelityInner f u (c k) := by
  rw [inner_imageSpace_eq_sum, fidelityInner_def]
  simp [fidelityMap_apply]

/-- Target tensor `V - (F + p) / β₁` projected onto `fuzzySimplex N m n` in the `U`-subproblem. -/
noncomputable def uSubproblemTarget {m n N : ℕ}
    (f : ImageSpace m n) (β₁ : ℝ) (V p : Fin N → ImageSpace m n) (c : Fin N → ℝ) :
    Fin N → ImageSpace m n :=
  fun k ↦ V k - (1 / β₁) • (fidelityMap f c k + p k)

/-- Unfolding identity for `uSubproblemTarget`. -/
theorem uSubproblemTarget_def {m n N : ℕ}
    (f : ImageSpace m n) (β₁ : ℝ) (V p : Fin N → ImageSpace m n) (c : Fin N → ℝ) :
    uSubproblemTarget f β₁ V p c =
      fun k ↦ V k - (1 / β₁) • (fidelityMap f c k + p k) :=
  rfl

/-- Pixelwise evaluation of `uSubproblemTarget`. -/
@[simp]
theorem uSubproblemTarget_apply {m n N : ℕ}
    (f : ImageSpace m n) (β₁ : ℝ) (V p : Fin N → ImageSpace m n) (c : Fin N → ℝ)
    (k : Fin N) (i : Fin m) (j : Fin n) :
    uSubproblemTarget f β₁ V p c k (i, j) =
      V k (i, j) - ((f (i, j) - c k) ^ 2 + p k (i, j)) / β₁ := by
  simp only [uSubproblemTarget_def, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
    fidelityMap_apply, smul_eq_mul, one_div]
  ring

/-- Closed-form ADMM `U`-update `proj_𝒮(V - (F + p) / β₁)`. -/
noncomputable def uUpdate {m n N : ℕ}
    (f : ImageSpace m n) (β₁ : ℝ) (V p : Fin N → ImageSpace m n) (c : Fin N → ℝ) :
    Fin N → ImageSpace m n :=
  fuzzySimplexProj (uSubproblemTarget f β₁ V p c)

/-- Unfolding identity for `uUpdate`. -/
theorem uUpdate_def {m n N : ℕ}
    (f : ImageSpace m n) (β₁ : ℝ) (V p : Fin N → ImageSpace m n) (c : Fin N → ℝ) :
    uUpdate f β₁ V p c = fuzzySimplexProj (uSubproblemTarget f β₁ V p c) :=
  rfl

/-- Simplex feasibility of `uUpdate` when `0 < N`. -/
theorem uUpdate_mem_fuzzySimplex {m n N : ℕ} (hN : 0 < N)
    (f : ImageSpace m n) (β₁ : ℝ) (V p : Fin N → ImageSpace m n) (c : Fin N → ℝ) :
    uUpdate f β₁ V p c ∈ fuzzySimplex N m n :=
  fuzzySimplexProj_mem hN (uSubproblemTarget f β₁ V p c)

private lemma complete_square_inner_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {β : ℝ} (hβ : β ≠ 0) (a u v : E) :
    ⟪a, u⟫_ℝ + β / 2 * ‖u - v‖ ^ 2 =
      β / 2 * ‖u - (v - (1 / β) • a)‖ ^ 2 + ⟪a, v⟫_ℝ - 1 / (2 * β) * ‖a‖ ^ 2 := by
  have hw : u - (v - (1 / β) • a) = (u - v) + (1 / β) • a := by abel
  rw [hw, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right,
    real_inner_comm a (u - v), inner_sub_right]
  field_simp [hβ]
  ring

/-- Completing-the-square identity showing that for fixed `(D, V, p, q, c)` and `β₁ ≠ 0`,
`ttvAugLagrangianReal` differs from `(β₁ / 2) ∑_k ‖U_k - uSubproblemTarget_k‖²` by a constant
independent of `U`. -/
theorem ttvAugLagrangianReal_uSubproblem_decomp {m n N : ℕ} [NeZero m] [NeZero n]
    (f : ImageSpace m n) (lam a : ℝ) {β₁ : ℝ} (hβ₁ : β₁ ≠ 0) (β₂ : ℝ)
    (U₁ U₂ : Fin N → ImageSpace m n) (D : Fin N → GradSpace m n)
    (V p : Fin N → ImageSpace m n) (q : Fin N → GradSpace m n) (c : Fin N → ℝ) :
    ttvAugLagrangianReal f lam a β₁ β₂ U₁ D V p q c -
        ttvAugLagrangianReal f lam a β₁ β₂ U₂ D V p q c =
      β₁ / 2 * ((∑ k : Fin N, ‖U₁ k - uSubproblemTarget f β₁ V p c k‖ ^ 2) -
        ∑ k : Fin N, ‖U₂ k - uSubproblemTarget f β₁ V p c k‖ ^ 2) := by
  have hU : ∀ U : Fin N → ImageSpace m n,
      (∑ k : Fin N, (fidelityInner f (U k) (c k) + lam * ttvGradNorm a (D k))) +
          (∑ k : Fin N, (⟪p k, U k - V k⟫_ℝ + β₁ / 2 * ‖U k - V k‖ ^ 2)) =
        β₁ / 2 * (∑ k : Fin N, ‖U k - uSubproblemTarget f β₁ V p c k‖ ^ 2) +
          ∑ k : Fin N, (lam * ttvGradNorm a (D k) + ⟪fidelityMap f c k, V k⟫_ℝ -
            1 / (2 * β₁) * ‖fidelityMap f c k + p k‖ ^ 2) := by
    intro U
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← inner_fidelityMap_eq_fidelityInner, inner_sub_right]
    have hlin : (⟪fidelityMap f c k, U k⟫_ℝ + lam * ttvGradNorm a (D k)) +
        (⟪p k, U k⟫_ℝ - ⟪p k, V k⟫_ℝ + β₁ / 2 * ‖U k - V k‖ ^ 2) =
        (⟪fidelityMap f c k + p k, U k⟫_ℝ + β₁ / 2 * ‖U k - V k‖ ^ 2) +
          lam * ttvGradNorm a (D k) - ⟪p k, V k⟫_ℝ := by
      rw [inner_add_left]
      ring
    rw [hlin, complete_square_inner_norm hβ₁ (fidelityMap f c k + p k) (U k) (V k),
      inner_add_left, uSubproblemTarget_def]
    ring
  rw [ttvAugLagrangianReal_def, ttvAugLagrangianReal_def, hU U₁, hU U₂]
  ring

/-- Global optimality of `uUpdate` for the full extended-real `U`-subproblem when `0 < N` and
`0 < β₁`. -/
theorem ttvAugLagrangian_uUpdate_le {m n N : ℕ} [NeZero m] [NeZero n]
    (hN : 0 < N) (f : ImageSpace m n) (lam a : ℝ) {β₁ : ℝ} (hβ₁ : 0 < β₁) (β₂ : ℝ)
    (U : Fin N → ImageSpace m n) (D : Fin N → GradSpace m n)
    (V p : Fin N → ImageSpace m n) (q : Fin N → GradSpace m n) (c : Fin N → ℝ) :
    ttvAugLagrangian f lam a β₁ β₂ (uUpdate f β₁ V p c) D V p q c ≤
      ttvAugLagrangian f lam a β₁ β₂ U D V p q c := by
  by_cases hU : U ∈ fuzzySimplex N m n
  · rw [ttvAugLagrangian_of_mem (uUpdate_mem_fuzzySimplex hN f β₁ V p c),
      ttvAugLagrangian_of_mem hU, EReal.coe_le_coe_iff]
    have hdiff := ttvAugLagrangianReal_uSubproblem_decomp f lam a hβ₁.ne' β₂
      U (uUpdate f β₁ V p c) D V p q c
    have hproj := isMinOn_norm_sq_fuzzySimplexProj hN (uSubproblemTarget f β₁ V p c) hU
    rw [uUpdate_def] at hdiff ⊢
    have hnn : 0 ≤ β₁ / 2 * ((∑ k : Fin N, ‖U k - uSubproblemTarget f β₁ V p c k‖ ^ 2) -
        ∑ k : Fin N,
          ‖fuzzySimplexProj (uSubproblemTarget f β₁ V p c) k -
            uSubproblemTarget f β₁ V p c k‖ ^ 2) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hproj)
    linarith
  · rw [ttvAugLagrangian_of_notMem hU]
    exact le_top

/-- Uniqueness of the `U`-subproblem minimizer when `0 < N` and `0 < β₁`. -/
theorem eq_uUpdate_of_ttvAugLagrangian_le {m n N : ℕ} [NeZero m] [NeZero n]
    (hN : 0 < N) (f : ImageSpace m n) (lam a : ℝ) {β₁ : ℝ} (hβ₁ : 0 < β₁) (β₂ : ℝ)
    {U : Fin N → ImageSpace m n} (D : Fin N → GradSpace m n)
    (V p : Fin N → ImageSpace m n) (q : Fin N → GradSpace m n) (c : Fin N → ℝ)
    (hmin : ∀ U', ttvAugLagrangian f lam a β₁ β₂ U D V p q c ≤
      ttvAugLagrangian f lam a β₁ β₂ U' D V p q c) :
    U = uUpdate f β₁ V p c := by
  have hU_mem : U ∈ fuzzySimplex N m n := by
    by_contra hnot
    have hle := hmin (uUpdate f β₁ V p c)
    rw [ttvAugLagrangian_of_notMem hnot,
      ttvAugLagrangian_of_mem (uUpdate_mem_fuzzySimplex hN f β₁ V p c), top_le_iff] at hle
    exact EReal.coe_ne_top _ hle
  refine eq_fuzzySimplexProj_of_isMinOn hN (uSubproblemTarget f β₁ V p c) hU_mem ?_
  intro U' hU'
  have hle := hmin U'
  rw [ttvAugLagrangian_of_mem hU_mem, ttvAugLagrangian_of_mem hU', EReal.coe_le_coe_iff] at hle
  have hdiff := ttvAugLagrangianReal_uSubproblem_decomp f lam a hβ₁.ne' β₂ U U' D V p q c
  have hnonpos : β₁ / 2 * ((∑ k : Fin N, ‖U k - uSubproblemTarget f β₁ V p c k‖ ^ 2) -
      ∑ k : Fin N, ‖U' k - uSubproblemTarget f β₁ V p c k‖ ^ 2) ≤ 0 := by linarith
  have hsub : (∑ k : Fin N, ‖U k - uSubproblemTarget f β₁ V p c k‖ ^ 2) -
      ∑ k : Fin N, ‖U' k - uSubproblemTarget f β₁ V p c k‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hnonpos (by positivity)
  linarith

end USubproblem

/-! ### 3. `D`-subproblem: pixelwise TL1 proximal reduction -/

section DSubproblem

variable {m n N : ℕ} [NeZero m] [NeZero n]

/-- Single-phase `D`-subproblem objective:
`lam * ‖d‖_{\mathrm{TL1}(a)} + (β₂ / 2) * ‖d - (∇ v + q / β₂)‖²`. -/
noncomputable def dSubproblemObj (lam a β₂ : ℝ)
    (v : ImageSpace m n) (q d : GradSpace m n) : ℝ :=
  lam * ttvGradNorm a d + β₂ / 2 * ‖d - (discreteGrad v + (1 / β₂) • q)‖ ^ 2

/-- Unfolding identity for `dSubproblemObj`. -/
theorem dSubproblemObj_def (lam a β₂ : ℝ)
    (v : ImageSpace m n) (q d : GradSpace m n) :
    dSubproblemObj lam a β₂ v q d =
      lam * ttvGradNorm a d + β₂ / 2 * ‖d - (discreteGrad v + (1 / β₂) • q)‖ ^ 2 :=
  rfl

/-- Closed-form pixelwise TL1 proximal update for the auxiliary gradient variable `D`. -/
noncomputable def dUpdate (lam a β₂ : ℝ)
    (V : Fin N → ImageSpace m n) (q : Fin N → GradSpace m n) : Fin N → GradSpace m n :=
  fun k ↦ mkGrad
    (mkImage fun i j ↦
      tl1ScalarProx a (lam / β₂) (diffX (V k) (i, j) + (q k).fst (i, j) / β₂))
    (mkImage fun i j ↦
      tl1ScalarProx a (lam / β₂) (diffY (V k) (i, j) + (q k).snd (i, j) / β₂))

/-- Unfolding identity for `dUpdate`. -/
theorem dUpdate_def (lam a β₂ : ℝ)
    (V : Fin N → ImageSpace m n) (q : Fin N → GradSpace m n) :
    dUpdate lam a β₂ V q = fun k ↦ mkGrad
      (mkImage fun i j ↦
        tl1ScalarProx a (lam / β₂) (diffX (V k) (i, j) + (q k).fst (i, j) / β₂))
      (mkImage fun i j ↦
        tl1ScalarProx a (lam / β₂) (diffY (V k) (i, j) + (q k).snd (i, j) / β₂)) :=
  rfl

/-- Horizontal pixelwise formula for `dUpdate`. -/
@[simp]
theorem dUpdate_fst (lam a β₂ : ℝ)
    (V : Fin N → ImageSpace m n) (q : Fin N → GradSpace m n)
    (k : Fin N) (i : Fin m) (j : Fin n) :
    (dUpdate lam a β₂ V q k).fst (i, j) =
      tl1ScalarProx a (lam / β₂) (diffX (V k) (i, j) + (q k).fst (i, j) / β₂) :=
  rfl

/-- Vertical pixelwise formula for `dUpdate`. -/
@[simp]
theorem dUpdate_snd (lam a β₂ : ℝ)
    (V : Fin N → ImageSpace m n) (q : Fin N → GradSpace m n)
    (k : Fin N) (i : Fin m) (j : Fin n) :
    (dUpdate lam a β₂ V q k).snd (i, j) =
      tl1ScalarProx a (lam / β₂) (diffY (V k) (i, j) + (q k).snd (i, j) / β₂) :=
  rfl

/-- Completing-the-square identity reducing the `D`-dependence of `ttvAugLagrangianReal` to the
sum of decoupled objectives `∑_k dSubproblemObj lam a β₂ (V k) (q k) (D k)`. -/
theorem ttvAugLagrangianReal_dSubproblem_decomp
    (f : ImageSpace m n) (lam a β₁ : ℝ) {β₂ : ℝ} (hβ₂ : β₂ ≠ 0)
    (U : Fin N → ImageSpace m n) (D₁ D₂ : Fin N → GradSpace m n)
    (V p : Fin N → ImageSpace m n) (q : Fin N → GradSpace m n) (c : Fin N → ℝ) :
    ttvAugLagrangianReal f lam a β₁ β₂ U D₁ V p q c -
        ttvAugLagrangianReal f lam a β₁ β₂ U D₂ V p q c =
      (∑ k : Fin N, dSubproblemObj lam a β₂ (V k) (q k) (D₁ k)) -
        ∑ k : Fin N, dSubproblemObj lam a β₂ (V k) (q k) (D₂ k) := by
  have hterm : ∀ (k : Fin N) (d : GradSpace m n),
      lam * ttvGradNorm a d +
        (⟪q k, discreteGrad (V k) - d⟫_ℝ + β₂ / 2 * ‖discreteGrad (V k) - d‖ ^ 2) =
      dSubproblemObj lam a β₂ (V k) (q k) d - 1 / (2 * β₂) * ‖q k‖ ^ 2 := by
    intro k d
    have hnorm : ‖discreteGrad (V k) - d‖ ^ 2 = ‖d - discreteGrad (V k)‖ ^ 2 := by
      rw [norm_sub_rev]
    have hinner : ⟪q k, discreteGrad (V k) - d⟫_ℝ =
        ⟪q k, discreteGrad (V k)⟫_ℝ - ⟪q k, d⟫_ℝ := by
      rw [inner_sub_right]
    have hcs := complete_square_inner_norm hβ₂ (-q k) d (discreteGrad (V k))
    have htarget : discreteGrad (V k) - (1 / β₂) • (-q k) =
        discreteGrad (V k) + (1 / β₂) • q k := by
      rw [smul_neg, sub_neg_eq_add]
    rw [hnorm, hinner, dSubproblemObj_def]
    rw [htarget, inner_neg_left, inner_neg_left, norm_neg] at hcs
    linarith
  have hsum : ∀ D : Fin N → GradSpace m n,
      (∑ k : Fin N, (fidelityInner f (U k) (c k) + lam * ttvGradNorm a (D k))) +
          (∑ k : Fin N,
            (⟪q k, discreteGrad (V k) - D k⟫_ℝ + β₂ / 2 * ‖discreteGrad (V k) - D k‖ ^ 2)) =
        (∑ k : Fin N, dSubproblemObj lam a β₂ (V k) (q k) (D k)) +
          ∑ k : Fin N, (fidelityInner f (U k) (c k) - 1 / (2 * β₂) * ‖q k‖ ^ 2) := by
    intro D
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := hterm k (D k)
    linarith
  rw [ttvAugLagrangianReal_def, ttvAugLagrangianReal_def]
  have h1 := hsum D₁
  have h2 := hsum D₂
  linarith

private lemma dSubproblemObj_eq_sum_tl1VecProxObj
    {lam a β₂ : ℝ} (hlam : lam ≠ 0) (hβ₂ : β₂ ≠ 0)
    (v : ImageSpace m n) (q d : GradSpace m n) :
    dSubproblemObj lam a β₂ v q d =
      lam * (tl1VecProxObj a (lam / β₂)
          (fun ij : Fin m × Fin n ↦ diffX v ij + q.fst ij / β₂) (fun ij ↦ d.fst ij) +
        tl1VecProxObj a (lam / β₂)
          (fun ij : Fin m × Fin n ↦ diffY v ij + q.snd ij / β₂) (fun ij ↦ d.snd ij)) := by
  rw [dSubproblemObj_def, ttvGradNorm_def, tl1VecProxObj_def, tl1VecProxObj_def]
  have hfst : ‖(d - (discreteGrad v + (1 / β₂) • q)).fst‖ ^ 2 =
      ∑ ij : Fin m × Fin n, (d.fst ij - (diffX v ij + q.fst ij / β₂)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
    change (d.fst (i, j) - (diffX v (i, j) + (1 / β₂) * q.fst (i, j))) ^ 2 = _
    ring
  have hsnd : ‖(d - (discreteGrad v + (1 / β₂) • q)).snd‖ ^ 2 =
      ∑ ij : Fin m × Fin n, (d.snd ij - (diffY v ij + q.snd ij / β₂)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
    change (d.snd (i, j) - (diffY v (i, j) + (1 / β₂) * q.snd (i, j))) ^ 2 = _
    ring
  rw [norm_sq_gradSpace_eq_sum, hfst, hsnd]
  field_simp [hlam, hβ₂]
  ring

/-- Global optimality of `dUpdate` for each phase `k` of `dSubproblemObj` when `0 < a`,
`0 ≤ lam`, and `0 < β₂`. -/
theorem dSubproblemObj_dUpdate_le
    {lam a β₂ : ℝ} (ha : 0 < a) (hlam : 0 ≤ lam) (hβ₂ : 0 < β₂)
    (V : Fin N → ImageSpace m n) (q : Fin N → GradSpace m n)
    (k : Fin N) (d : GradSpace m n) :
    dSubproblemObj lam a β₂ (V k) (q k) (dUpdate lam a β₂ V q k) ≤
      dSubproblemObj lam a β₂ (V k) (q k) d := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · rw [dSubproblemObj_def, dSubproblemObj_def, zero_mul, zero_mul, zero_add, zero_add]
    have hzero : dUpdate 0 a β₂ V q k - (discreteGrad (V k) + (1 / β₂) • q k) = 0 := by
      apply WithLp.ofLp_injective 2
      ext ⟨i, j⟩
      · change tl1ScalarProx a (0 / β₂) (diffX (V k) (i, j) + (q k).fst (i, j) / β₂) -
            (diffX (V k) (i, j) + (1 / β₂) * (q k).fst (i, j)) = 0
        have ht : diffX (V k) (i, j) + (q k).fst (i, j) / β₂ =
            diffX (V k) (i, j) + (1 / β₂) * (q k).fst (i, j) := by ring
        rw [zero_div]
        set t := diffX (V k) (i, j) + (q k).fst (i, j) / β₂
        have hthresh : tl1Threshold a 0 = 0 := by
          rw [tl1Threshold_def,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_ge (by positivity)))]
          ring
        by_cases ht0 : t = 0
        · rw [← ht, ht0, tl1ScalarProx_def, hthresh]
          simp
        · have habs : 0 < |t| := abs_pos.mpr ht0
          have hgt : tl1Threshold a 0 < |t| := by rwa [hthresh]
          rw [tl1ScalarProx_eq_branch_of_gt hgt, tl1Branch_def, tl1Angle_def]
          simp only [mul_zero, zero_mul, zero_div, sub_zero, Real.arccos_one, Real.cos_zero]
          have hval : 2 / 3 * (a + |t|) * 1 - 2 * a / 3 + |t| / 3 = |t| := by ring
          rw [hval, ← ht]
          rcases lt_or_gt_of_ne ht0 with hneg | hpos
          · rw [Real.sign_of_neg hneg, abs_of_neg hneg]; ring
          · rw [Real.sign_of_pos hpos, abs_of_pos hpos]; ring
      · change tl1ScalarProx a (0 / β₂) (diffY (V k) (i, j) + (q k).snd (i, j) / β₂) -
            (diffY (V k) (i, j) + (1 / β₂) * (q k).snd (i, j)) = 0
        have ht : diffY (V k) (i, j) + (q k).snd (i, j) / β₂ =
            diffY (V k) (i, j) + (1 / β₂) * (q k).snd (i, j) := by ring
        rw [zero_div]
        set t := diffY (V k) (i, j) + (q k).snd (i, j) / β₂
        have hthresh : tl1Threshold a 0 = 0 := by
          rw [tl1Threshold_def,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_ge (by positivity)))]
          ring
        by_cases ht0 : t = 0
        · rw [← ht, ht0, tl1ScalarProx_def, hthresh]
          simp
        · have habs : 0 < |t| := abs_pos.mpr ht0
          have hgt : tl1Threshold a 0 < |t| := by rwa [hthresh]
          rw [tl1ScalarProx_eq_branch_of_gt hgt, tl1Branch_def, tl1Angle_def]
          simp only [mul_zero, zero_mul, zero_div, sub_zero, Real.arccos_one, Real.cos_zero]
          have hval : 2 / 3 * (a + |t|) * 1 - 2 * a / 3 + |t| / 3 = |t| := by ring
          rw [hval, ← ht]
          rcases lt_or_gt_of_ne ht0 with hneg | hpos
          · rw [Real.sign_of_neg hneg, abs_of_neg hneg]; ring
          · rw [Real.sign_of_pos hpos, abs_of_pos hpos]; ring
    rw [hzero, norm_zero, sq, mul_zero, mul_zero]
    positivity
  · rw [dSubproblemObj_eq_sum_tl1VecProxObj hlam_pos.ne' hβ₂.ne',
      dSubproblemObj_eq_sum_tl1VecProxObj hlam_pos.ne' hβ₂.ne']
    have hdiv : 0 < lam / β₂ := div_pos hlam_pos hβ₂
    have hfst_eq : (fun ij : Fin m × Fin n ↦ (dUpdate lam a β₂ V q k).fst ij) =
        tl1VecProx a (lam / β₂) (fun ij ↦ diffX (V k) ij + (q k).fst ij / β₂) := by
      ext ⟨i, j⟩
      rfl
    have hsnd_eq : (fun ij : Fin m × Fin n ↦ (dUpdate lam a β₂ V q k).snd ij) =
        tl1VecProx a (lam / β₂) (fun ij ↦ diffY (V k) ij + (q k).snd ij / β₂) := by
      ext ⟨i, j⟩
      rfl
    rw [hfst_eq, hsnd_eq]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (isMinOn_tl1VecProx ha hdiv _ _) (isMinOn_tl1VecProx ha hdiv _ _))
      hlam_pos.le

/-- Strict optimality (uniqueness) of `dUpdate` for `dSubproblemObj` when `0 < a`, `0 < lam`,
`0 < β₂`, and the non-boundary condition holds. -/
theorem dSubproblemObj_dUpdate_lt
    {lam a β₂ : ℝ} (ha : 0 < a) (hlam : 0 < lam) (hβ₂ : 0 < β₂)
    (V : Fin N → ImageSpace m n) (q : Fin N → GradSpace m n)
    (k : Fin N) {d : GradSpace m n}
    (huniqX : ∀ ij : Fin m × Fin n,
      |diffX (V k) ij + (q k).fst ij / β₂| ≠ tl1Threshold a (lam / β₂) ∨
        lam / β₂ ≤ a ^ 2 / (2 * (a + 1)))
    (huniqY : ∀ ij : Fin m × Fin n,
      |diffY (V k) ij + (q k).snd ij / β₂| ≠ tl1Threshold a (lam / β₂) ∨
        lam / β₂ ≤ a ^ 2 / (2 * (a + 1)))
    (hd : d ≠ dUpdate lam a β₂ V q k) :
    dSubproblemObj lam a β₂ (V k) (q k) (dUpdate lam a β₂ V q k) <
      dSubproblemObj lam a β₂ (V k) (q k) d := by
  rw [dSubproblemObj_eq_sum_tl1VecProxObj hlam.ne' hβ₂.ne',
    dSubproblemObj_eq_sum_tl1VecProxObj hlam.ne' hβ₂.ne']
  have hdiv : 0 < lam / β₂ := div_pos hlam hβ₂
  have hfst_eq : (fun ij : Fin m × Fin n ↦ (dUpdate lam a β₂ V q k).fst ij) =
      tl1VecProx a (lam / β₂) (fun ij ↦ diffX (V k) ij + (q k).fst ij / β₂) := by
    ext ⟨i, j⟩; rfl
  have hsnd_eq : (fun ij : Fin m × Fin n ↦ (dUpdate lam a β₂ V q k).snd ij) =
      tl1VecProx a (lam / β₂) (fun ij ↦ diffY (V k) ij + (q k).snd ij / β₂) := by
    ext ⟨i, j⟩; rfl
  rw [hfst_eq, hsnd_eq]
  have hne : (fun ij : Fin m × Fin n ↦ d.fst ij) ≠
      tl1VecProx a (lam / β₂) (fun ij ↦ diffX (V k) ij + (q k).fst ij / β₂) ∨
      (fun ij : Fin m × Fin n ↦ d.snd ij) ≠
      tl1VecProx a (lam / β₂) (fun ij ↦ diffY (V k) ij + (q k).snd ij / β₂) := by
    by_contra h
    push Not at h
    apply hd
    apply WithLp.ofLp_injective 2
    ext ⟨i, j⟩
    · exact congrFun h.1 (i, j)
    · exact congrFun h.2 (i, j)
  refine mul_lt_mul_of_pos_left ?_ hlam
  rcases hne with hne1 | hne2
  · exact add_lt_add_of_lt_of_le
      (tl1VecProxObj_lt_of_ne ha hdiv _ _ huniqX hne1)
      (isMinOn_tl1VecProx ha hdiv _ _)
  · exact add_lt_add_of_le_of_lt
      (isMinOn_tl1VecProx ha hdiv _ _)
      (tl1VecProxObj_lt_of_ne ha hdiv _ _ huniqY hne2)

/-- Global optimality of `dUpdate` for `ttvAugLagrangianReal` when `0 < a`, `0 ≤ lam`, and
`0 < β₂`. -/
theorem ttvAugLagrangianReal_dUpdate_le
    (f : ImageSpace m n) {lam a : ℝ} (ha : 0 < a) (hlam : 0 ≤ lam) (β₁ : ℝ)
    {β₂ : ℝ} (hβ₂ : 0 < β₂)
    (U : Fin N → ImageSpace m n) (D : Fin N → GradSpace m n)
    (V p : Fin N → ImageSpace m n) (q : Fin N → GradSpace m n) (c : Fin N → ℝ) :
    ttvAugLagrangianReal f lam a β₁ β₂ U (dUpdate lam a β₂ V q) V p q c ≤
      ttvAugLagrangianReal f lam a β₁ β₂ U D V p q c := by
  have hdiff := ttvAugLagrangianReal_dSubproblem_decomp f lam a β₁ hβ₂.ne'
    U (dUpdate lam a β₂ V q) D V p q c
  have hle : (∑ k : Fin N, dSubproblemObj lam a β₂ (V k) (q k) (dUpdate lam a β₂ V q k)) ≤
      ∑ k : Fin N, dSubproblemObj lam a β₂ (V k) (q k) (D k) :=
    Finset.sum_le_sum fun k _ ↦ dSubproblemObj_dUpdate_le ha hlam hβ₂ V q k (D k)
  linarith

/-- Global optimality of `dUpdate` for the full extended-real `ttvAugLagrangian` when `0 < a`,
`0 ≤ lam`, and `0 < β₂`. -/
theorem ttvAugLagrangian_dUpdate_le
    (f : ImageSpace m n) {lam a : ℝ} (ha : 0 < a) (hlam : 0 ≤ lam) (β₁ : ℝ)
    {β₂ : ℝ} (hβ₂ : 0 < β₂)
    (U : Fin N → ImageSpace m n) (D : Fin N → GradSpace m n)
    (V p : Fin N → ImageSpace m n) (q : Fin N → GradSpace m n) (c : Fin N → ℝ) :
    ttvAugLagrangian f lam a β₁ β₂ U (dUpdate lam a β₂ V q) V p q c ≤
      ttvAugLagrangian f lam a β₁ β₂ U D V p q c := by
  by_cases hU : U ∈ fuzzySimplex N m n
  · rw [ttvAugLagrangian_of_mem hU, ttvAugLagrangian_of_mem hU, EReal.coe_le_coe_iff]
    exact ttvAugLagrangianReal_dUpdate_le f ha hlam β₁ hβ₂ U D V p q c
  · rw [ttvAugLagrangian_of_notMem hU, ttvAugLagrangian_of_notMem hU]

end DSubproblem

end Papers.arxiv_2406_00571
