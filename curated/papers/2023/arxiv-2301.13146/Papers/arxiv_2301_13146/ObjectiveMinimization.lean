module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthew J. H. Wright, "Enhancing Neural Network Differential Equation Solvers", arXiv:2301.13146
(v1), https://arxiv.org/abs/2301.13146. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Papers.arxiv_2301_13146.ErrorCorrection
public import Papers.arxiv_2301_13146.StochasticGalerkin
public import Papers.arxiv_2301_13146.UniversalApprox

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Deep Galerkin Objective Minimization, Sinusoidal Density, and Poisson Error Correction

Formalization under standard Lean axioms of Theorem 4 and its Section 3.1 and Section 3.3
applications in Matthew J. H. Wright, *Enhancing Neural Network Differential Equation Solvers*
(`arXiv:2301.13146v1`):

1. **Counterexample to Equation (3) (`\label{Lippy}`)**:
   `Papers.«arxiv-2301.13146».not_forall_singleLayerSet_laplacian_sub_le_grad_diff` shows that for
   every positive dimension `d ≥ 1`, every nonempty domain `Ω ⊆ ℝ^d`, every bounded nonconstant
   `C²` activation `σ`, every target `φ`, and all exponents `a, b : ℝ`, the uniform pointwise
   gradient bound $|\Delta \mathcal{N} - \Delta \phi| \le (\|\nabla \mathcal{N}\|^{a/2} +
   \|\nabla \phi\|^{b/2})\|\nabla \mathcal{N} - \nabla \phi\|$ fails across the shallow-network
   class `singleLayerSet d σ`.
2. **Sharp repaired Theorem 4 for Poisson's equation**:
   `Papers.«arxiv-2301.13146».forall_pos_exists_singleLayerSet_dgmObjective_lt` and
   `Papers.«arxiv-2301.13146».exists_kappa_forall_pos_exists_singleLayerSet_dgmObjective_le` prove
   that for any compact domain `Ω`, finite Borel measures `ν₁, ν₂`, `C²` solution `φ` to `Δ φ = f`
   on `Ω` with `φ = g` on `frontier Ω`, and any `C²` bounded nonconstant activation `σ`, shallow
   networks in `singleLayerSet d σ` make `dgmObjective Ω f g ν₁ ν₂ N` arbitrarily small, with
   uniform quantifier order `∃ κ > 0, ∀ ε > 0`.
3. **Semilinear polynomial-growth gradient-term theorem**:
   `semilinearDgmObjective`, `sq_rpow_half_add_le`, and
   `exists_kappa_forall_pos_exists_singleLayerSet_semilinearDgmObjective_le`
   prove the corresponding uniform objective-minimization theorem for semilinear PDEs
   `Δ φ + F(x, ∇ φ) = f` under continuity of `F` on `Ω × ℝ^d` and the polynomial-growth local
   Lipschitz condition $|F(x, p) - F(x, q)| \le (\|p\|^{a/2} + \|q\|^{b/2}) \|p - q\|$ with
   `0 ≤ a, b`.
4. **Sinusoidal (`Real.sin`) $C^m$ universality (Section 3.1)**:
   `Papers.«arxiv-2301.13146».exists_mem_singleLayerSet_sin_euclidPartialDeriv_sub_lt` and
   `Papers.«arxiv-2301.13146».exists_mem_singleLayerSet_sin_max_sup_euclidPartialDeriv_sub_lt`
   specialize compact $C^m$ universal approximation to `Real.sin` for arbitrary `m : ℕ`.
5. **Poisson error-correction objective minimization (Section 3.3)**:
   `Papers.«arxiv-2301.13146».dgmObjective_cumulativeApprox_add_eq` and
   `Papers.«arxiv-2301.13146».forall_pos_exists_singleLayerSet_errorCorrection_dgmObjective_lt` show
   that minimizing the `(k + 1)`-th stage residual Poisson objective simultaneously minimizes the
   original Poisson objective of `(cumulativeApprox nets k).1 + N_next`.
6. **Non-degenerate intended-domain witnesses**:
   `Papers.«arxiv-2301.13146».witness_intended_domain_poisson_ball_dim3` exhibits a concrete
   nonconstant `C²` solution on `Metric.closedBall 0 1 ⊆ ℝ³` where classical solvability,
   uniqueness, repaired Theorem 4, and the error-correction approximation guarantee hold jointly,
   and `witness_semilinear_dgmObjective_dim2` instantiates the semilinear Theorem 4 on
   `Metric.closedBall 0 1 ⊆ ℝ²` with quadratic gradient nonlinearity $F(x, p) = \|p\|^2$.

## Main declarations

* `Papers.«arxiv-2301.13146».not_forall_singleLayerSet_laplacian_sub_le_grad_diff`
* `Papers.«arxiv-2301.13146».forall_pos_exists_singleLayerSet_dgmObjective_lt`
* `Papers.«arxiv-2301.13146».exists_kappa_forall_pos_exists_singleLayerSet_dgmObjective_le`
* `Papers.«arxiv-2301.13146».semilinearDgmObjective`,
  `Papers.«arxiv-2301.13146».semilinearDgmObjective_def`,
  `Papers.«arxiv-2301.13146».semilinearDgmObjective_nonneg`
* `Papers.«arxiv-2301.13146».sq_rpow_half_add_le`
* `exists_kappa_forall_pos_exists_singleLayerSet_semilinearDgmObjective_le`
* `Papers.«arxiv-2301.13146».exists_mem_singleLayerSet_sin_euclidPartialDeriv_sub_lt`
* `Papers.«arxiv-2301.13146».exists_mem_singleLayerSet_sin_max_sup_euclidPartialDeriv_sub_lt`
* `Papers.«arxiv-2301.13146».dgmObjective_cumulativeApprox_add_eq`
* `Papers.«arxiv-2301.13146».forall_pos_exists_singleLayerSet_errorCorrection_dgmObjective_lt`
* `Papers.«arxiv-2301.13146».witness_intended_domain_poisson_ball_dim3`
* `Papers.«arxiv-2301.13146».witness_semilinear_dgmObjective_dim2`

## Source correspondence

* `main.tex` (`arXiv:2301.13146v1`):
  - Section 2.2, Equation (3) (`\label{Lippy}`, lines 150–152):
    `Papers.«arxiv-2301.13146».not_forall_singleLayerSet_laplacian_sub_le_grad_diff`.
  - Section 2.2, Theorem 4 (`\label{bigboy}`, lines 147–201):
    `Papers.«arxiv-2301.13146».forall_pos_exists_singleLayerSet_dgmObjective_lt`,
    `Papers.«arxiv-2301.13146».exists_kappa_forall_pos_exists_singleLayerSet_dgmObjective_le`,
    `Papers.«arxiv-2301.13146».semilinearDgmObjective`,
    `Papers.«arxiv-2301.13146».sq_rpow_half_add_le`,
    `exists_kappa_forall_pos_exists_singleLayerSet_semilinearDgmObjective_le`,
    `Papers.«arxiv-2301.13146».witness_semilinear_dgmObjective_dim2`.
  - Section 3.1, sinusoidal $C^\infty$ universality (line 219):
    `Papers.«arxiv-2301.13146».exists_mem_singleLayerSet_sin_euclidPartialDeriv_sub_lt`,
    `Papers.«arxiv-2301.13146».exists_mem_singleLayerSet_sin_max_sup_euclidPartialDeriv_sub_lt`.
  - Section 3.3, Poisson error-correction application of Theorem 4 (lines 439–448):
    `Papers.«arxiv-2301.13146».dgmObjective_cumulativeApprox_add_eq`,
    `Papers.«arxiv-2301.13146».forall_pos_exists_singleLayerSet_errorCorrection_dgmObjective_lt`.
-/

public section
noncomputable section

open MeasureTheory Metric Set Topology
open scoped ContDiff Laplacian Gradient InnerProductSpace

namespace Papers.arxiv_2301_13146

/-! ### Private ridge-atom calculus and second-derivative norm helpers -/

private lemma ridgeAtom_mem_singleLayerSet {d : ℕ} (σ : ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    ShallowNetwork.ridgeAtom σ w b ∈ singleLayerSet d σ := by
  have heq : ShallowNetwork.ridgeAtom σ w b =
      ShallowNetwork.eval σ (ShallowNetwork.Params.single 1 w b) := by
    funext x
    simp [ShallowNetwork.eval_single]
  rw [heq]
  exact eval_mem_singleLayerSet σ (ShallowNetwork.Params.single 1 w b)

private lemma hasGradientAt_affine_inner {d : ℕ} (w x : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪w, y⟫_ℝ + b) w x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) w).hasFDerivAt).add_const b

private lemma laplacian_affine_inner {d : ℕ} (w x : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    Δ (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪w, y⟫_ℝ + b) x = 0 := by
  have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪w, y⟫_ℝ + b) =
      fun _ ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) w := by
    funext y
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) w).hasFDerivAt.add_const b).fderiv
  rw [TauCeti.laplacian_eq_traceL, hfd,
    (hasFDerivAt_const (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) w) x).fderiv,
    map_zero]

private lemma gradient_ridgeAtom {d : ℕ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (w x : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    ∇ (ShallowNetwork.ridgeAtom σ w b) x = deriv σ (⟪w, x⟫_ℝ + b) • w := by
  have heq : ShallowNetwork.ridgeAtom σ w b =
      σ ∘ (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪w, y⟫_ℝ + b) := by
    funext y
    exact ShallowNetwork.ridgeAtom_def σ w b y
  have hfd : HasFDerivAt (ShallowNetwork.ridgeAtom σ w b)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (deriv σ (⟪w, x⟫_ℝ + b) • w)) x := by
    rw [heq, map_smul]
    have hσd : HasDerivAt σ (deriv σ (⟪w, x⟫_ℝ + b)) (⟪w, x⟫_ℝ + b) :=
      (hσ.differentiable one_ne_zero _).hasDerivAt
    exact hσd.comp_hasFDerivAt x (hasGradientAt_affine_inner w x b).hasFDerivAt
  exact HasGradientAt.gradient hfd

private lemma laplacian_ridgeAtom {d : ℕ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ)
    (w x : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    Δ (ShallowNetwork.ridgeAtom σ w b) x = deriv (deriv σ) (⟪w, x⟫_ℝ + b) * ‖w‖ ^ 2 := by
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ⟪w, y⟫_ℝ + b
  have heq : ShallowNetwork.ridgeAtom σ w b = σ ∘ q := by
    funext y
    exact ShallowNetwork.ridgeAtom_def σ w b y
  have hq_cd : ContDiffAt ℝ 2 q x :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) w).contDiff.add
      contDiff_const).contDiffAt
  have hσ_cd : ContDiffAt ℝ 2 σ (q x) := hσ.contDiffAt
  rw [heq, hσ_cd.laplacian_comp hq_cd, (hasGradientAt_affine_inner w x b).gradient,
    laplacian_affine_inner, mul_zero, add_zero]

private lemma abs_laplacian_le_dim_mul_iteratedFDeriv_two {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    |Δ ψ x| ≤ (d : ℝ) * ‖iteratedFDeriv ℝ 2 ψ x‖ := by
  have h := TauCeti.norm_laplacian_le ψ x
  rw [Real.norm_eq_abs, finrank_euclideanSpace_fin,
    ← norm_iteratedFDeriv_one (fderiv ℝ ψ), norm_iteratedFDeriv_fderiv] at h
  exact h

private lemma norm_gradient_eq_norm_iteratedFDeriv_one {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖∇ ψ x‖ = ‖iteratedFDeriv ℝ 1 ψ x‖ := by
  rw [← (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).norm_map (∇ ψ x),
    toDual_gradient, norm_iteratedFDeriv_one]

private lemma gradient_add_eq {d : ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf₁ : DifferentiableAt ℝ f₁ x)
    (hf₂ : DifferentiableAt ℝ f₂ x) :
    ∇ (f₁ + f₂) x = ∇ f₁ x + ∇ f₂ x := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
  rw [map_add, toDual_gradient, toDual_gradient, toDual_gradient]
  exact fderiv_add hf₁ hf₂

private lemma gradient_sub_eq {d : ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf₁ : DifferentiableAt ℝ f₁ x)
    (hf₂ : DifferentiableAt ℝ f₂ x) :
    ∇ (fun y ↦ f₁ y - f₂ y) x = ∇ f₁ x - ∇ f₂ x := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
  rw [map_sub, toDual_gradient, toDual_gradient, toDual_gradient]
  exact fderiv_sub hf₁ hf₂

private lemma gradient_smul_eq {d : ℕ} (c : ℝ) {f₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf₁ : DifferentiableAt ℝ f₁ x) :
    ∇ (c • f₁) x = c • ∇ f₁ x := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
  rw [map_smul, toDual_gradient, toDual_gradient]
  exact fderiv_const_smul hf₁ c

private lemma continuous_gradient_of_contDiff {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 2 φ) : Continuous (∇ φ) := by
  have heq : ∇ φ = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ∘ fderiv ℝ φ := by
    funext x
    rfl
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
    (hφ.continuous_fderiv (by norm_num))

/-! ### Section 1: Counterexample to Equation (3) (`\label{Lippy}`) -/

section LippyCounterexample

/-- For every positive dimension `d ≥ 1`, every nonempty domain `Ω ⊆ ℝ^d`, every `C²` bounded
nonconstant activation `σ : ℝ → ℝ`, every target `φ : ℝ^d → ℝ`, and all exponents `a b : ℝ`,
the pointwise inequality
$|\Delta \mathcal{N}(x) - \Delta \phi(x)| \le (\|\nabla \mathcal{N}(x)\|^{a/2} +
\|\nabla \phi(x)\|^{b/2}) \|\nabla \mathcal{N}(x) - \nabla \phi(x)\|$
fails for some $\mathcal{N} \in \mathscr{A}(\sigma)$ at some $x \in \Omega$. -/
theorem not_forall_singleLayerSet_laplacian_sub_le_grad_diff {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Ω.Nonempty)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M)
    (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (a b : ℝ) :
    ¬ ∀ N ∈ singleLayerSet d σ, ∀ x ∈ Ω,
      |Δ N x - Δ φ x| ≤ (‖∇ N x‖ ^ (a / 2) + ‖∇ φ x‖ ^ (b / 2)) * ‖∇ N x - ∇ φ x‖ := by
  intro hall
  obtain ⟨x₀, hx₀⟩ := hΩ
  obtain ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩ :=
    exists_deriv_and_deriv2_ne_zero_of_bounded_nonconstant hσ hbdd hnc
  have hσ1 : ContDiff ℝ 1 σ := hσ.of_le (by norm_num)
  let v : EuclideanSpace ℝ (Fin d) := ∇ φ x₀
  let r₀ : EuclideanSpace ℝ (Fin d) → ℝ :=
    ShallowNetwork.ridgeAtom σ v (t₁ - ⟪v, x₀⟫_ℝ)
  let g₀ : EuclideanSpace ℝ (Fin d) → ℝ := (deriv σ t₁)⁻¹ • r₀
  have hg₀_mem : g₀ ∈ singleLayerSet d σ :=
    smul_mem_singleLayerSet _ (ridgeAtom_mem_singleLayerSet σ v _)
  have hr₀_cd : ContDiff ℝ 2 r₀ := ShallowNetwork.contDiff_ridgeAtom hσ v _
  have hg₀_cd : ContDiff ℝ 2 g₀ := hr₀_cd.const_smul (deriv σ t₁)⁻¹
  have hg₀_grad : ∇ g₀ x₀ = v := by
    have hr₀_grad : ∇ r₀ x₀ = deriv σ t₁ • v := by
      simpa [r₀] using gradient_ridgeAtom hσ1 v x₀ (t₁ - ⟪v, x₀⟫_ℝ)
    rw [show g₀ = (deriv σ t₁)⁻¹ • r₀ from rfl,
      gradient_smul_eq _ (hr₀_cd.differentiable (by norm_num) x₀), hr₀_grad, smul_smul,
      inv_mul_cancel₀ ht₁, one_smul]
  let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hne₀_norm : ‖-e₀‖ = 1 := by simp [he₀_norm]
  let r₁ : EuclideanSpace ℝ (Fin d) → ℝ :=
    ShallowNetwork.ridgeAtom σ e₀ (t₂ - ⟪e₀, x₀⟫_ℝ)
  let r₂ : EuclideanSpace ℝ (Fin d) → ℝ :=
    ShallowNetwork.ridgeAtom σ (-e₀) (t₂ - ⟪-e₀, x₀⟫_ℝ)
  have hr₁_cd : ContDiff ℝ 2 r₁ := ShallowNetwork.contDiff_ridgeAtom hσ e₀ _
  have hr₂_cd : ContDiff ℝ 2 r₂ := ShallowNetwork.contDiff_ridgeAtom hσ (-e₀) _
  let h : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun c ↦ c • (r₁ + r₂)
  have hh_mem (c : ℝ) : h c ∈ singleLayerSet d σ :=
    smul_mem_singleLayerSet c
      (add_mem_singleLayerSet
        (ridgeAtom_mem_singleLayerSet σ e₀ _) (ridgeAtom_mem_singleLayerSet σ (-e₀) _))
  have hh_cd (c : ℝ) : ContDiff ℝ 2 (h c) := (hr₁_cd.add hr₂_cd).const_smul c
  have hh_grad (c : ℝ) : ∇ (h c) x₀ = 0 := by
    have h1 : ∇ r₁ x₀ = deriv σ t₂ • e₀ := by
      simpa [r₁] using gradient_ridgeAtom hσ1 e₀ x₀ (t₂ - ⟪e₀, x₀⟫_ℝ)
    have h2 : ∇ r₂ x₀ = deriv σ t₂ • (-e₀) := by
      simpa [r₂] using gradient_ridgeAtom hσ1 (-e₀) x₀ (t₂ - ⟪-e₀, x₀⟫_ℝ)
    have hsum : ∇ (r₁ + r₂) x₀ = 0 := by
      rw [gradient_add_eq (hr₁_cd.differentiable (by norm_num) x₀)
        (hr₂_cd.differentiable (by norm_num) x₀), h1, h2]
      simp [smul_neg]
    have hr12_diff : DifferentiableAt ℝ (r₁ + r₂) x₀ :=
      (hr₁_cd.contDiffAt.add hr₂_cd.contDiffAt).differentiableAt (by norm_num)
    rw [show h c = c • (r₁ + r₂) from rfl, gradient_smul_eq c hr12_diff, hsum, smul_zero]
  have hh_lap (c : ℝ) : Δ (h c) x₀ = 2 * c * deriv (deriv σ) t₂ := by
    have hl1 : Δ r₁ x₀ = deriv (deriv σ) t₂ := by
      simpa [r₁, he₀_norm] using laplacian_ridgeAtom hσ e₀ x₀ (t₂ - ⟪e₀, x₀⟫_ℝ)
    have hl2 : Δ r₂ x₀ = deriv (deriv σ) t₂ := by
      simpa [r₂, hne₀_norm] using laplacian_ridgeAtom hσ (-e₀) x₀ (t₂ - ⟪-e₀, x₀⟫_ℝ)
    have hr12_cd : ContDiffAt ℝ 2 (r₁ + r₂) x₀ := hr₁_cd.contDiffAt.add hr₂_cd.contDiffAt
    rw [show h c = c • (r₁ + r₂) from rfl,
      InnerProductSpace.laplacian_smul c hr12_cd,
      hr₁_cd.contDiffAt.laplacian_add hr₂_cd.contDiffAt, hl1, hl2, smul_eq_mul]
    ring
  have hN_bound (c : ℝ) : Δ (g₀ + h c) x₀ = Δ φ x₀ := by
    have hmem : g₀ + h c ∈ singleLayerSet d σ :=
      add_mem_singleLayerSet hg₀_mem (hh_mem c)
    have hgrad : ∇ (g₀ + h c) x₀ = ∇ φ x₀ := by
      rw [gradient_add_eq (hg₀_cd.differentiable (by norm_num) x₀)
        ((hh_cd c).differentiable (by norm_num) x₀), hg₀_grad, hh_grad c, add_zero]
    have hle := hall (g₀ + h c) hmem x₀ hx₀
    rw [hgrad, sub_self, norm_zero, mul_zero] at hle
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
  have h0 := hN_bound 0
  have h1 := hN_bound 1
  rw [hg₀_cd.contDiffAt.laplacian_add (hh_cd 0).contDiffAt, hh_lap 0] at h0
  rw [hg₀_cd.contDiffAt.laplacian_add (hh_cd 1).contDiffAt, hh_lap 1] at h1
  have hdiff : 2 * deriv (deriv σ) t₂ = 0 := by linarith
  exact ht₂ (by linarith)

end LippyCounterexample

/-! ### Section 2: Sharp Repaired Theorem 4 for Poisson's Equation -/

section PoissonTheoremFour

/-- For any `C²` bounded nonconstant activation `σ : ℝ → ℝ`, compact domain
`Ω ⊆ EuclideanSpace ℝ (Fin d)`, finite measures `ν₁, ν₂`, `C²` solution `φ` to `Δ φ = f` on
`Ω` with `φ = g` on `frontier Ω`, and any `ε > 0`, there exists a shallow network
`N ∈ singleLayerSet d σ` with `dgmObjective Ω f g ν₁ ν₂ N < ε`. -/
theorem forall_pos_exists_singleLayerSet_dgmObjective_lt {d : ℕ}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M)
    (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    (ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {f g φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hΔ : ∀ x ∈ Ω, Δ φ x = f x) (hg : ∀ y ∈ frontier Ω, φ y = g y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N ∈ singleLayerSet d σ, dgmObjective Ω f g ν₁ ν₂ N < ε := by
  let M₁ : ℝ := (ν₁ Ω).toReal
  let M₂ : ℝ := (ν₂ (frontier Ω)).toReal
  let C : ℝ := (d : ℝ) ^ 2 * M₁ + M₂ + 1
  have hC_pos : 0 < C := by positivity
  let δ : ℝ := Real.sqrt (ε / (2 * C))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hδ_sq : δ ^ 2 = ε / (2 * C) := Real.sq_sqrt (by positivity)
  obtain ⟨N, hN, happrox⟩ := exists_mem_singleLayerSet_iteratedFDeriv_sub_lt
    (m := 2) hσ hbdd hnc hΩ hφ hδ_pos
  have hN_cd : ContDiff ℝ 2 N := contDiff_of_mem_singleLayerSet hσ hN
  refine ⟨N, hN, ?_⟩
  rw [dgmObjective_def]
  have hΩ_fr : IsCompact (frontier Ω) :=
    hΩ.of_isClosed_subset isClosed_frontier hΩ.isClosed.frontier_subset
  have heq₁ : ∫ x in Ω, (Δ N x - f x) ^ 2 ∂ν₁ = ∫ x in Ω, (Δ N x - Δ φ x) ^ 2 ∂ν₁ :=
    setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ by rw [hΔ x hx]
  have heq₂ : ∫ y in frontier Ω, (N y - g y) ^ 2 ∂ν₂ =
      ∫ y in frontier Ω, (N y - φ y) ^ 2 ∂ν₂ :=
    setIntegral_congr_fun isClosed_frontier.measurableSet fun y hy ↦ by rw [hg y hy]
  have hint₁ : IntegrableOn (fun x ↦ (Δ N x - Δ φ x) ^ 2) Ω ν₁ :=
    ((hN_cd.continuous_laplacian.sub
      hφ.continuous_laplacian).pow 2).continuousOn.integrableOn_compact hΩ
  have hint₂ : IntegrableOn (fun y ↦ (N y - φ y) ^ 2) (frontier Ω) ν₂ :=
    ((hN_cd.continuous.sub hφ.continuous).pow 2).continuousOn.integrableOn_compact hΩ_fr
  have hbound₁ : ∫ x in Ω, (Δ N x - Δ φ x) ^ 2 ∂ν₁ ≤ ((d : ℝ) ^ 2 * δ ^ 2) * M₁ := by
    have hpt : ∀ x ∈ Ω, (Δ N x - Δ φ x) ^ 2 ≤ (d : ℝ) ^ 2 * δ ^ 2 := fun x hx ↦ by
      have hsub : Δ N x - Δ φ x = Δ (fun y ↦ N y - φ y) x :=
        (hN_cd.contDiffAt.laplacian_sub hφ.contDiffAt).symm
      have hle : |Δ N x - Δ φ x| ≤ (d : ℝ) * δ := by
        rw [hsub]
        calc |Δ (fun y ↦ N y - φ y) x|
          _ ≤ (d : ℝ) * ‖iteratedFDeriv ℝ 2 (fun y ↦ N y - φ y) x‖ :=
              abs_laplacian_le_dim_mul_iteratedFDeriv_two _ x
          _ ≤ (d : ℝ) * δ := by
              gcongr
              exact (happrox 2 le_rfl x hx).le
      calc (Δ N x - Δ φ x) ^ 2
        _ = |Δ N x - Δ φ x| ^ 2 := (sq_abs _).symm
        _ ≤ ((d : ℝ) * δ) ^ 2 := by gcongr
        _ = (d : ℝ) ^ 2 * δ ^ 2 := by ring
    calc ∫ x in Ω, (Δ N x - Δ φ x) ^ 2 ∂ν₁
      _ ≤ ∫ _ in Ω, ((d : ℝ) ^ 2 * δ ^ 2) ∂ν₁ :=
          setIntegral_mono_on hint₁ (integrableOn_const (measure_lt_top ν₁ Ω).ne)
            hΩ.isClosed.measurableSet hpt
      _ = ((d : ℝ) ^ 2 * δ ^ 2) * M₁ := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
  have hbound₂ : ∫ y in frontier Ω, (N y - φ y) ^ 2 ∂ν₂ ≤ δ ^ 2 * M₂ := by
    have hpt : ∀ y ∈ frontier Ω, (N y - φ y) ^ 2 ≤ δ ^ 2 := fun y hy ↦ by
      have hyΩ : y ∈ Ω := hΩ.isClosed.frontier_subset hy
      have h0 : |N y - φ y| < δ := by
        simpa [Real.norm_eq_abs, norm_iteratedFDeriv_zero] using happrox 0 (Nat.zero_le 2) y hyΩ
      calc (N y - φ y) ^ 2
        _ = |N y - φ y| ^ 2 := (sq_abs _).symm
        _ ≤ δ ^ 2 := by gcongr
    calc ∫ y in frontier Ω, (N y - φ y) ^ 2 ∂ν₂
      _ ≤ ∫ _ in frontier Ω, δ ^ 2 ∂ν₂ :=
          setIntegral_mono_on hint₂ (integrableOn_const (measure_lt_top ν₂ (frontier Ω)).ne)
            isClosed_frontier.measurableSet hpt
      _ = δ ^ 2 * M₂ := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
  rw [heq₁, heq₂]
  have hsum_le : ((d : ℝ) ^ 2 * δ ^ 2) * M₁ + δ ^ 2 * M₂ ≤ C * δ ^ 2 := by
    dsimp [C]
    nlinarith [sq_nonneg δ]
  have hCeq : C * δ ^ 2 = ε / 2 := by
    rw [hδ_sq]
    field_simp [hC_pos.ne']
  linarith [half_lt_self hε]

/-- Uniform-constant Deep Galerkin objective approximation (`∃ κ > 0, ∀ ε > 0`) for Poisson's
equation: there exists a constant `κ > 0` independent of `ε` such that for every `ε > 0`, some
`N ∈ singleLayerSet d σ` satisfies `dgmObjective Ω f g ν₁ ν₂ N ≤ κ * ε`. -/
theorem exists_kappa_forall_pos_exists_singleLayerSet_dgmObjective_le {d : ℕ}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M)
    (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    (ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {f g φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hΔ : ∀ x ∈ Ω, Δ φ x = f x) (hg : ∀ y ∈ frontier Ω, φ y = g y) :
    ∃ κ > (0 : ℝ), ∀ ε > (0 : ℝ),
      ∃ N ∈ singleLayerSet d σ, dgmObjective Ω f g ν₁ ν₂ N ≤ κ * ε := by
  refine ⟨1, one_pos, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN, hlt⟩ :=
    forall_pos_exists_singleLayerSet_dgmObjective_lt hσ hbdd hnc hΩ ν₁ ν₂ hφ hΔ hg hε
  exact ⟨N, hN, by linarith⟩

end PoissonTheoremFour

/-! ### Section 3: Semilinear Polynomial-Growth Gradient-Term Theorem -/

section SemilinearTheoremFour

/-- Semilinear Deep Galerkin population objective
$\mathcal{J}_F(\mathcal{N}) = \int_\Omega (\Delta \mathcal{N}(x) + F(x, \nabla \mathcal{N}(x))
- f(x))^2 \,d\nu_1(x) + \int_{\partial \Omega} (\mathcal{N}(y) - g(y))^2 \,d\nu_2(y)$. -/
def semilinearDgmObjective {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin d)))
    (N : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ x in Ω, (Δ N x + F x (∇ N x) - f x) ^ 2 ∂ν₁) +
    ∫ y in frontier Ω, (N y - g y) ^ 2 ∂ν₂

/-- Definitional equation for `Papers.«arxiv-2301.13146».semilinearDgmObjective`. -/
theorem semilinearDgmObjective_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin d)))
    (N : EuclideanSpace ℝ (Fin d) → ℝ) :
    semilinearDgmObjective Ω F f g ν₁ ν₂ N =
      (∫ x in Ω, (Δ N x + F x (∇ N x) - f x) ^ 2 ∂ν₁) +
        ∫ y in frontier Ω, (N y - g y) ^ 2 ∂ν₂ := by
  rfl

/-- The semilinear Deep Galerkin population objective is always nonnegative. -/
theorem semilinearDgmObjective_nonneg {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin d)))
    (N : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ semilinearDgmObjective Ω F f g ν₁ ν₂ N := by
  rw [semilinearDgmObjective_def]
  exact add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Elementary quadratic Young bound on real half-powers: for all `0 ≤ u`, `0 ≤ v`, and `a b : ℝ`,
`(u ^ (a / 2) + v ^ (b / 2)) ^ 2 ≤ 2 * (u ^ a + v ^ b)`. -/
theorem sq_rpow_half_add_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (a b : ℝ) :
    (u ^ (a / 2) + v ^ (b / 2)) ^ 2 ≤ 2 * (u ^ a + v ^ b) := by
  have hu2 : (u ^ (a / 2)) ^ 2 = u ^ a := by
    calc (u ^ (a / 2)) ^ 2
      _ = (u ^ (a / 2)) ^ (2 : ℝ) := (Real.rpow_two (u ^ (a / 2))).symm
      _ = u ^ ((a / 2) * 2) := (Real.rpow_mul hu (a / 2) 2).symm
      _ = u ^ a := by ring_nf
  have hv2 : (v ^ (b / 2)) ^ 2 = v ^ b := by
    calc (v ^ (b / 2)) ^ 2
      _ = (v ^ (b / 2)) ^ (2 : ℝ) := (Real.rpow_two (v ^ (b / 2))).symm
      _ = v ^ ((b / 2) * 2) := (Real.rpow_mul hv (b / 2) 2).symm
      _ = v ^ b := by ring_nf
  rw [← hu2, ← hv2]
  nlinarith [sq_nonneg (u ^ (a / 2) - v ^ (b / 2))]

/-- If `σ : ℝ → ℝ` is `C²`, bounded, and nonconstant, `Ω ⊆ ℝ^d` is compact, `ν₁, ν₂` are finite
measures, `F` is continuous on `Ω ×ˢ Set.univ` and satisfies the polynomial-growth local Lipschitz
bound $|F(x, p) - F(x, q)| \le (\|p\|^{a/2} + \|q\|^{b/2}) \|p - q\|$ on `Ω` with `0 ≤ a, b`,
and `φ` is a `C²` solution to `Δ φ + F(x, ∇ φ) = f` on `Ω` with `φ = g` on `frontier Ω`, then
there exists `κ > 0` such that for every `ε > 0`, some `N ∈ singleLayerSet d σ`
satisfies `semilinearDgmObjective Ω F f g ν₁ ν₂ N ≤ κ * ε`. -/
theorem exists_kappa_forall_pos_exists_singleLayerSet_semilinearDgmObjective_le {d : ℕ}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M)
    (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    (ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_cont : ContinuousOn (Function.uncurry F) (Ω ×ˢ Set.univ))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hF_lip : ∀ x ∈ Ω, ∀ p q : EuclideanSpace ℝ (Fin d),
      |F x p - F x q| ≤ (‖p‖ ^ (a / 2) + ‖q‖ ^ (b / 2)) * ‖p - q‖)
    {f g φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hPDE : ∀ x ∈ Ω, Δ φ x + F x (∇ φ x) = f x) (hg : ∀ y ∈ frontier Ω, φ y = g y) :
    ∃ κ > (0 : ℝ), ∀ ε > (0 : ℝ),
      ∃ N ∈ singleLayerSet d σ,
        semilinearDgmObjective Ω F f g ν₁ ν₂ N ≤ κ * ε := by
  obtain ⟨R₀, hR₀⟩ := hΩ.exists_bound_of_continuousOn
    (continuous_gradient_of_contDiff hφ).continuousOn
  let R : ℝ := max R₀ 0
  have hR_nonneg : 0 ≤ R := le_max_right R₀ 0
  have hgrad_bd : ∀ x ∈ Ω, ‖∇ φ x‖ ≤ R := fun x hx ↦ (hR₀ x hx).trans (le_max_left R₀ 0)
  let L_F : ℝ := 2 * ((1 + R) ^ a + (1 + R) ^ b)
  have hLF_nonneg : 0 ≤ L_F := by
    dsimp [L_F]
    positivity
  let M₁ : ℝ := (ν₁ Ω).toReal
  let M₂ : ℝ := (ν₂ (frontier Ω)).toReal
  let C : ℝ := 2 * ((d : ℝ) ^ 2 + L_F) * M₁ + M₂ + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun ε hε ↦ ?_⟩
  let δ : ℝ := min 1 (Real.sqrt ε)
  have hδ_pos : 0 < δ := lt_min one_pos (Real.sqrt_pos.mpr hε)
  have hδ_le_one : δ ≤ 1 := min_le_left 1 (Real.sqrt ε)
  have hδ_sq_le : δ ^ 2 ≤ ε := by
    calc δ ^ 2
      _ ≤ (Real.sqrt ε) ^ 2 := by gcongr; exact min_le_right 1 (Real.sqrt ε)
      _ = ε := Real.sq_sqrt hε.le
  obtain ⟨N, hN, happrox⟩ := exists_mem_singleLayerSet_iteratedFDeriv_sub_lt
    (m := 2) hσ hbdd hnc hΩ hφ hδ_pos
  have hN_cd : ContDiff ℝ 2 N := contDiff_of_mem_singleLayerSet hσ hN
  refine ⟨N, hN, ?_⟩
  rw [semilinearDgmObjective_def]
  have hΩ_fr : IsCompact (frontier Ω) :=
    hΩ.of_isClosed_subset isClosed_frontier hΩ.isClosed.frontier_subset
  have heq₁ : ∫ x in Ω, (Δ N x + F x (∇ N x) - f x) ^ 2 ∂ν₁ =
      ∫ x in Ω, ((Δ N x - Δ φ x) + (F x (∇ N x) - F x (∇ φ x))) ^ 2 ∂ν₁ :=
    setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ by
      rw [← hPDE x hx]
      ring_nf
  have heq₂ : ∫ y in frontier Ω, (N y - g y) ^ 2 ∂ν₂ =
      ∫ y in frontier Ω, (N y - φ y) ^ 2 ∂ν₂ :=
    setIntegral_congr_fun isClosed_frontier.measurableSet fun y hy ↦ by rw [hg y hy]
  have hcont_FN : ContinuousOn (fun x ↦ F x (∇ N x)) Ω :=
    hF_cont.comp (continuous_id.prodMk (continuous_gradient_of_contDiff hN_cd)).continuousOn
      fun x hx ↦ ⟨hx, Set.mem_univ _⟩
  have hcont_Fφ : ContinuousOn (fun x ↦ F x (∇ φ x)) Ω :=
    hF_cont.comp (continuous_id.prodMk (continuous_gradient_of_contDiff hφ)).continuousOn
      fun x hx ↦ ⟨hx, Set.mem_univ _⟩
  have hint₁ : IntegrableOn
      (fun x ↦ ((Δ N x - Δ φ x) + (F x (∇ N x) - F x (∇ φ x))) ^ 2) Ω ν₁ :=
    (((hN_cd.continuous_laplacian.continuousOn.sub hφ.continuous_laplacian.continuousOn).add
      (hcont_FN.sub hcont_Fφ)).pow 2).integrableOn_compact hΩ
  have hint₂ : IntegrableOn (fun y ↦ (N y - φ y) ^ 2) (frontier Ω) ν₂ :=
    ((hN_cd.continuous.sub hφ.continuous).pow 2).continuousOn.integrableOn_compact hΩ_fr
  have hbound₁ : ∫ x in Ω, ((Δ N x - Δ φ x) + (F x (∇ N x) - F x (∇ φ x))) ^ 2 ∂ν₁ ≤
      (2 * ((d : ℝ) ^ 2 + L_F) * δ ^ 2) * M₁ := by
    have hpt : ∀ x ∈ Ω, ((Δ N x - Δ φ x) + (F x (∇ N x) - F x (∇ φ x))) ^ 2 ≤
        2 * ((d : ℝ) ^ 2 + L_F) * δ ^ 2 := fun x hx ↦ by
      have hsub_lap : Δ N x - Δ φ x = Δ (fun y ↦ N y - φ y) x :=
        (hN_cd.contDiffAt.laplacian_sub hφ.contDiffAt).symm
      have hlap_le : |Δ N x - Δ φ x| ≤ (d : ℝ) * δ := by
        rw [hsub_lap]
        calc |Δ (fun y ↦ N y - φ y) x|
          _ ≤ (d : ℝ) * ‖iteratedFDeriv ℝ 2 (fun y ↦ N y - φ y) x‖ :=
              abs_laplacian_le_dim_mul_iteratedFDeriv_two _ x
          _ ≤ (d : ℝ) * δ := by
              gcongr
              exact (happrox 2 le_rfl x hx).le
      have hsub_grad : ∇ N x - ∇ φ x = ∇ (fun y ↦ N y - φ y) x :=
        (gradient_sub_eq (hN_cd.differentiable (by norm_num) x)
          (hφ.differentiable (by norm_num) x)).symm
      have hgrad_diff : ‖∇ N x - ∇ φ x‖ ≤ δ := by
        rw [hsub_grad, norm_gradient_eq_norm_iteratedFDeriv_one]
        exact (happrox 1 (by norm_num) x hx).le
      have hgrad_N : ‖∇ N x‖ ≤ 1 + R := by
        calc ‖∇ N x‖
          _ = ‖(∇ N x - ∇ φ x) + ∇ φ x‖ := by abel_nf
          _ ≤ ‖∇ N x - ∇ φ x‖ + ‖∇ φ x‖ := norm_add_le _ _
          _ ≤ δ + R := add_le_add hgrad_diff (hgrad_bd x hx)
          _ ≤ 1 + R := by linarith
      have hgrad_φ : ‖∇ φ x‖ ≤ 1 + R := (hgrad_bd x hx).trans (by linarith)
      have hF_sq : |F x (∇ N x) - F x (∇ φ x)| ^ 2 ≤ L_F * δ ^ 2 := by
        have hlip := hF_lip x hx (∇ N x) (∇ φ x)
        have hyoung := sq_rpow_half_add_le (norm_nonneg (∇ N x)) (norm_nonneg (∇ φ x)) a b
        have hrpowN : ‖∇ N x‖ ^ a ≤ (1 + R) ^ a :=
          Real.rpow_le_rpow (norm_nonneg _) hgrad_N ha
        have hrpowφ : ‖∇ φ x‖ ^ b ≤ (1 + R) ^ b :=
          Real.rpow_le_rpow (norm_nonneg _) hgrad_φ hb
        calc |F x (∇ N x) - F x (∇ φ x)| ^ 2
          _ ≤ ((‖∇ N x‖ ^ (a / 2) + ‖∇ φ x‖ ^ (b / 2)) * ‖∇ N x - ∇ φ x‖) ^ 2 := by
              gcongr
          _ = (‖∇ N x‖ ^ (a / 2) + ‖∇ φ x‖ ^ (b / 2)) ^ 2 * ‖∇ N x - ∇ φ x‖ ^ 2 := by ring
          _ ≤ (2 * (‖∇ N x‖ ^ a + ‖∇ φ x‖ ^ b)) * δ ^ 2 := by
              gcongr
          _ ≤ (2 * ((1 + R) ^ a + (1 + R) ^ b)) * δ ^ 2 := by
              gcongr
          _ = L_F * δ ^ 2 := rfl
      have hlap_sq : (Δ N x - Δ φ x) ^ 2 ≤ (d : ℝ) ^ 2 * δ ^ 2 := by
        calc (Δ N x - Δ φ x) ^ 2
          _ = |Δ N x - Δ φ x| ^ 2 := (sq_abs _).symm
          _ ≤ ((d : ℝ) * δ) ^ 2 := by gcongr
          _ = (d : ℝ) ^ 2 * δ ^ 2 := by ring
      have hF_sq' : (F x (∇ N x) - F x (∇ φ x)) ^ 2 ≤ L_F * δ ^ 2 := by
        simpa [sq_abs] using hF_sq
      nlinarith [sq_nonneg ((Δ N x - Δ φ x) - (F x (∇ N x) - F x (∇ φ x)))]
    calc ∫ x in Ω, ((Δ N x - Δ φ x) + (F x (∇ N x) - F x (∇ φ x))) ^ 2 ∂ν₁
      _ ≤ ∫ _ in Ω, (2 * ((d : ℝ) ^ 2 + L_F) * δ ^ 2) ∂ν₁ :=
          setIntegral_mono_on hint₁ (integrableOn_const (measure_lt_top ν₁ Ω).ne)
            hΩ.isClosed.measurableSet hpt
      _ = (2 * ((d : ℝ) ^ 2 + L_F) * δ ^ 2) * M₁ := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
  have hbound₂ : ∫ y in frontier Ω, (N y - φ y) ^ 2 ∂ν₂ ≤ δ ^ 2 * M₂ := by
    have hpt : ∀ y ∈ frontier Ω, (N y - φ y) ^ 2 ≤ δ ^ 2 := fun y hy ↦ by
      have hyΩ : y ∈ Ω := hΩ.isClosed.frontier_subset hy
      have h0 : |N y - φ y| < δ := by
        simpa [Real.norm_eq_abs, norm_iteratedFDeriv_zero] using happrox 0 (Nat.zero_le 2) y hyΩ
      calc (N y - φ y) ^ 2
        _ = |N y - φ y| ^ 2 := (sq_abs _).symm
        _ ≤ δ ^ 2 := by gcongr
    calc ∫ y in frontier Ω, (N y - φ y) ^ 2 ∂ν₂
      _ ≤ ∫ _ in frontier Ω, δ ^ 2 ∂ν₂ :=
          setIntegral_mono_on hint₂ (integrableOn_const (measure_lt_top ν₂ (frontier Ω)).ne)
            isClosed_frontier.measurableSet hpt
      _ = δ ^ 2 * M₂ := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
  rw [heq₁, heq₂]
  have hsum_le : (2 * ((d : ℝ) ^ 2 + L_F) * δ ^ 2) * M₁ + δ ^ 2 * M₂ ≤ C * δ ^ 2 := by
    dsimp [C]
    nlinarith [sq_nonneg δ]
  calc (∫ x in Ω, ((Δ N x - Δ φ x) + (F x (∇ N x) - F x (∇ φ x))) ^ 2 ∂ν₁) +
      ∫ y in frontier Ω, (N y - φ y) ^ 2 ∂ν₂
    _ ≤ (2 * ((d : ℝ) ^ 2 + L_F) * δ ^ 2) * M₁ + δ ^ 2 * M₂ := add_le_add hbound₁ hbound₂
    _ ≤ C * δ ^ 2 := hsum_le
    _ ≤ C * ε := mul_le_mul_of_nonneg_left hδ_sq_le hC_pos.le

end SemilinearTheoremFour

/-! ### Section 4: Sinusoidal (`Real.sin`) Shallow Network $C^m$ Universality (Section 3.1) -/

section SinusoidalUniversality

/-- Because `Real.sin` is `C^∞`, bounded, and nonconstant,
`singleLayerSet d Real.sin` approximates every `C^m` target `φ` and all its
multi-index partial derivatives of order `|α| ≤ m` uniformly within any `ε > 0` on every compact
set `Ω ⊆ EuclideanSpace ℝ (Fin d)`. -/
theorem exists_mem_singleLayerSet_sin_euclidPartialDeriv_sub_lt {d m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ (m : ℕ∞) φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N ∈ singleLayerSet d Real.sin,
      ∀ α : MultiIndex d, α.degree ≤ m → ∀ x ∈ Ω,
        |euclidPartialDeriv α N x - euclidPartialDeriv α φ x| < ε :=
  exists_mem_singleLayerSet_euclidPartialDeriv_sub_lt
    Real.contDiff_sin ⟨1, Real.abs_sin_le_one⟩ ⟨0, Real.pi / 2, by simp⟩ hΩ hφ hε

/-- On every nonempty compact set `Ω ⊆ EuclideanSpace ℝ (Fin d)` and for every `m : ℕ`, `φ ∈ C^m`,
and `ε > 0`, there exists `N ∈ singleLayerSet d Real.sin` satisfying
$\max_{|\alpha| \le m} \sup_{x \in \Omega} |\partial_x^{(\alpha)} N(x) -
\partial_x^{(\alpha)} \varphi(x)| < \varepsilon$. -/
theorem exists_mem_singleLayerSet_sin_max_sup_euclidPartialDeriv_sub_lt {d m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ (m : ℕ∞) φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N ∈ singleLayerSet d Real.sin,
      (multiIndicesLe d m).sup' (multiIndicesLe_nonempty d m)
        (fun α ↦ sSup ((fun x ↦ |euclidPartialDeriv α N x -
          euclidPartialDeriv α φ x|) '' Ω)) < ε :=
  exists_mem_singleLayerSet_max_sup_euclidPartialDeriv_sub_lt
    Real.contDiff_sin ⟨1, Real.abs_sin_le_one⟩ ⟨0, Real.pi / 2, by simp⟩ hΩ hΩ_ne hφ hε

end SinusoidalUniversality

/-! ### Section 5: Poisson Error-Correction Objective Minimization (Section 3.3) -/

section PoissonErrorCorrection

/-- For any sequence of `C²` stage networks `nets : ℕ → contDiffTwoSubmodule d`, stage `k : ℕ`, and
candidate correction `N_next : contDiffTwoSubmodule d`, the Poisson Deep Galerkin objective of the
updated cumulative approximation `(cumulativeApprox nets k).1 + N_next.1` equals the `(k + 1)`-th
stage Poisson objective of `N_next.1` with right-hand side
`f_next = -errorCorrectionOp (laplacianLinearMap d) 0 (-f) nets k (nets k)` and boundary target
`g_next = g - (cumulativeApprox nets k).1`. -/
theorem dgmObjective_cumulativeApprox_add_eq {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin d)))
    (nets : ℕ → contDiffTwoSubmodule d) (k : ℕ) (N_next : contDiffTwoSubmodule d) :
    dgmObjective Ω f g ν₁ ν₂ ((cumulativeApprox nets k).1 + N_next.1) =
      dgmObjective Ω
        (-errorCorrectionOp (laplacianLinearMap d) 0 (-f) nets k (nets k))
        (g - (cumulativeApprox nets k).1) ν₁ ν₂ N_next.1 := by
  have hcum_cd : ContDiff ℝ 2 (cumulativeApprox nets k).1 :=
    mem_contDiffTwoSubmodule_iff.mp (cumulativeApprox nets k).2
  have hN_cd : ContDiff ℝ 2 N_next.1 := mem_contDiffTwoSubmodule_iff.mp N_next.2
  have hf_next : -errorCorrectionOp (laplacianLinearMap d) 0 (-f) nets k (nets k) =
      fun x ↦ f x - Δ (cumulativeApprox nets k).1 x := by
    rw [errorCorrectionOp_apply_net_eq_initialDiffOp_cumulativeApprox,
      initialDiffOp_laplacianLinearMap_eq_poissonResidualOp]
    ext x
    rw [Pi.neg_apply, poissonResidualOp_def]
    ring
  rw [dgmObjective_def, dgmObjective_def, hf_next]
  congr 1
  · refine congrArg (fun h : EuclideanSpace ℝ (Fin d) → ℝ ↦ ∫ x in Ω, h x ∂ν₁) (funext fun x ↦ ?_)
    rw [hcum_cd.contDiffAt.laplacian_add hN_cd.contDiffAt]
    ring
  · refine congrArg (fun h : EuclideanSpace ℝ (Fin d) → ℝ ↦ ∫ y in frontier Ω, h y ∂ν₂)
        (funext fun y ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring

/-- For any `C²` bounded nonconstant activation `σ : ℝ → ℝ`, compact domain `Ω`, finite
measures `ν₁, ν₂`, `C²` solution `φ` to `Δ φ = f` on `Ω` with `φ = g` on `frontier Ω`, any
sequence `nets : ℕ → contDiffTwoSubmodule d` of `C²` stage networks, any stage `k : ℕ`, and any
`ε > 0`, there exists a `C²` shallow network `N_next ∈ singleLayerSet d σ` whose
`(k + 1)`-th stage Poisson objective is `< ε` and whose cumulative sum
`(cumulativeApprox nets k).1 + N_next` satisfies `dgmObjective Ω f g ν₁ ν₂ ... < ε`. -/
theorem forall_pos_exists_singleLayerSet_errorCorrection_dgmObjective_lt {d : ℕ}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M)
    (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    (ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (φ : contDiffTwoSubmodule d)
    (hΔ : ∀ x ∈ Ω, Δ φ.1 x = f x) (hg : ∀ y ∈ frontier Ω, φ.1 y = g y)
    (nets : ℕ → contDiffTwoSubmodule d) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let f_next := -errorCorrectionOp (laplacianLinearMap d) 0 (-f) nets k (nets k)
    let g_next := g - (cumulativeApprox nets k).1
    ∃ N_next ∈ singleLayerSet d σ,
      ContDiff ℝ 2 N_next ∧
        dgmObjective Ω f_next g_next ν₁ ν₂ N_next < ε ∧
          dgmObjective Ω f g ν₁ ν₂ ((cumulativeApprox nets k).1 + N_next) < ε := by
  intro f_next g_next
  let φ_next : contDiffTwoSubmodule d := errorSeq φ nets (k + 1)
  have hφ_cd : ContDiff ℝ 2 φ.1 := mem_contDiffTwoSubmodule_iff.mp φ.2
  have hcum_cd : ContDiff ℝ 2 (cumulativeApprox nets k).1 :=
    mem_contDiffTwoSubmodule_iff.mp (cumulativeApprox nets k).2
  have hφ_next_cd : ContDiff ℝ 2 φ_next.1 := mem_contDiffTwoSubmodule_iff.mp φ_next.2
  have hφ_next_eq : φ_next.1 = φ.1 - (cumulativeApprox nets k).1 := by
    change (errorSeq φ nets (k + 1)).1 = _
    rw [errorSeq_succ_eq_sub_cumulativeApprox]
    rfl
  have hf_next_eq : f_next = fun x ↦ f x - Δ (cumulativeApprox nets k).1 x := by
    dsimp [f_next]
    rw [errorCorrectionOp_apply_net_eq_initialDiffOp_cumulativeApprox,
      initialDiffOp_laplacianLinearMap_eq_poissonResidualOp]
    ext x
    rw [Pi.neg_apply, poissonResidualOp_def]
    ring
  have hΔ_next : ∀ x ∈ Ω, Δ φ_next.1 x = f_next x := fun x hx ↦ by
    rw [hφ_next_eq, hφ_cd.contDiffAt.laplacian_sub hcum_cd.contDiffAt, hΔ x hx, hf_next_eq]
  have hg_next : ∀ y ∈ frontier Ω, φ_next.1 y = g_next y := fun y hy ↦ by
    rw [hφ_next_eq]
    simp only [g_next, Pi.sub_apply, hg y hy]
  obtain ⟨N_next, hN_mem, hN_obj⟩ :=
    forall_pos_exists_singleLayerSet_dgmObjective_lt hσ hbdd hnc hΩ ν₁ ν₂ hφ_next_cd
      hΔ_next hg_next hε
  have hN2 : ContDiff ℝ 2 N_next := contDiff_of_mem_singleLayerSet hσ hN_mem
  let N_sub : contDiffTwoSubmodule d := ⟨N_next, mem_contDiffTwoSubmodule_iff.mpr hN2⟩
  refine ⟨N_next, hN_mem, hN2, hN_obj, ?_⟩
  rw [show ((cumulativeApprox nets k).1 + N_next) = ((cumulativeApprox nets k).1 + N_sub.1)
      from rfl, dgmObjective_cumulativeApprox_add_eq]
  exact hN_obj

end PoissonErrorCorrection

/-! ### Section 6: Non-Degenerate Intended-Domain Joint Non-Vacuity Witness -/

section JointWitness

/-- On `d = 3` and `Ω = Metric.closedBall 0 1 ⊆ EuclideanSpace ℝ (Fin 3)`, with
`ν₁ = volume.restrict Ω` (finite, non-atomic interior Lebesgue measure),
`ν₂ = Measure.dirac (EuclideanSpace.single 0 1)` (probability measure supported on `frontier Ω`),
nonconstant `C²` solution `φ(x) = Real.sin (x.ofLp 0) + ‖x‖ ^ 2`, and `σ = Real.sin`, classical
Dirichlet Poisson solvability, classical uniqueness, both strict and uniform-`κ` Deep Galerkin
objective approximation bounds, and the arbitrary-stage Poisson error-correction approximation
guarantee all hold simultaneously. -/
theorem witness_intended_domain_poisson_ball_dim3 :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall 0 1
    let ν₁ : Measure (EuclideanSpace ℝ (Fin 3)) := Measure.restrict volume Ω
    let ν₂ : Measure (EuclideanSpace ℝ (Fin 3)) :=
      Measure.dirac (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ -Real.sin (x.ofLp 0) + 6
    let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ Real.sin (y.ofLp 0) + 1
    let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ Real.sin (x.ofLp 0) + ‖x‖ ^ 2
    Ω.Nonempty ∧ IsCompact Ω ∧ (interior Ω).Nonempty ∧
      IsFiniteMeasure ν₁ ∧ IsProbabilityMeasure ν₂ ∧
      NullSingletonClass ν₁ ∧
      ν₁ Ωᶜ = 0 ∧ interior Ω ⊆ ν₁.support ∧
      ν₂ (frontier Ω)ᶜ = 0 ∧ ν₂.support ⊆ frontier Ω ∧
      φ 0 ≠ φ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ∧
      IsDirichletPoissonSolution Ω f g φ ∧
      (∀ φ' : EuclideanSpace ℝ (Fin 3) → ℝ,
        IsDirichletPoissonSolution Ω f g φ' → Set.EqOn φ' φ Ω) ∧
      (∀ {ε : ℝ}, 0 < ε →
        ∃ N ∈ singleLayerSet 3 Real.sin, dgmObjective Ω f g ν₁ ν₂ N < ε) ∧
      (∃ κ > (0 : ℝ), ∀ ε > (0 : ℝ),
        ∃ N ∈ singleLayerSet 3 Real.sin, dgmObjective Ω f g ν₁ ν₂ N ≤ κ * ε) ∧
      (∀ (nets : ℕ → contDiffTwoSubmodule 3) (k : ℕ) {ε : ℝ}, 0 < ε →
        let f_next := -errorCorrectionOp (laplacianLinearMap 3) 0 (-f) nets k (nets k)
        let g_next := g - (cumulativeApprox nets k).1
        ∃ N_next ∈ singleLayerSet 3 Real.sin,
          ContDiff ℝ 2 N_next ∧
            dgmObjective Ω f_next g_next ν₁ ν₂ N_next < ε ∧
              dgmObjective Ω f g ν₁ ν₂ ((cumulativeApprox nets k).1 + N_next) < ε) := by
  intro Ω ν₁ ν₂ f g φ
  have hΩ_ne : Ω.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hΩ_comp : IsCompact Ω := isCompact_closedBall 0 1
  have hΩ_int_ne : (interior Ω).Nonempty :=
    ⟨0, by rw [interior_closedBall 0 one_ne_zero]; exact Metric.mem_ball_self zero_lt_one⟩
  have hν₁_fin : IsFiniteMeasure ν₁ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_comp.measure_lt_top⟩
  have hν₂_prob : IsProbabilityMeasure ν₂ := inferInstance
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 3)) :=
    ⟨0, EuclideanSpace.single 0 1, fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) h
      simp at h0⟩
  have hν₁_null : NullSingletonClass ν₁ := inferInstance
  have hν₁_compl : ν₁ Ωᶜ = 0 := by
    rw [Measure.restrict_apply hΩ_comp.isClosed.measurableSet.compl,
      Set.compl_inter_self, measure_empty]
  have hν₁_supp : interior Ω ⊆ ν₁.support := by
    have hsupp_vol : (volume : Measure (EuclideanSpace ℝ (Fin 3))).support = Set.univ :=
      Measure.support_eq_univ
    simpa [ν₁, hsupp_vol] using
      Measure.interior_inter_support (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) (s := Ω)
  let p₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hp₀_norm : ‖p₀‖ = 1 := by simp [p₀]
  have hp₀_fr : p₀ ∈ frontier Ω := by
    rw [frontier_closedBall 0 one_ne_zero, Metric.mem_sphere, dist_zero_right]
    exact hp₀_norm
  have hν₂_compl : ν₂ (frontier Ω)ᶜ = 0 := by
    rw [Measure.dirac_apply' _ isClosed_frontier.isOpen_compl.measurableSet,
      Set.indicator_of_notMem (show p₀ ∉ (frontier Ω)ᶜ from not_not.mpr hp₀_fr)]
  have hν₂_supp : ν₂.support ⊆ frontier Ω :=
    Measure.support_subset_of_isClosed isClosed_frontier (mem_ae_iff.mpr hν₂_compl)
  have hφ_nc : φ 0 ≠ φ p₀ := by
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hp₀_coord : p₀.ofLp 0 = 1 := by simp [p₀]
    have hsin1 : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
    have hφp₀ : 0 < φ p₀ := by
      dsimp [φ]
      rw [hp₀_coord, hp₀_norm]
      linarith
    rw [hφ0]
    exact hφp₀.ne
  let φ₁ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ Real.sin (x.ofLp 0)
  let φ₂ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ‖x‖ ^ 2
  have hφ₁_eq : φ₁ = ShallowNetwork.ridgeAtom Real.sin p₀ 0 := by
    funext x
    rw [ShallowNetwork.ridgeAtom_def]
    have hinner : ⟪p₀, x⟫_ℝ = x.ofLp 0 := by
      simp [p₀, PiLp.inner_apply]
    rw [hinner, add_zero]
  have hφ₁_cd : ContDiff ℝ 2 φ₁ := by
    rw [hφ₁_eq]
    exact ShallowNetwork.contDiff_ridgeAtom Real.contDiff_sin p₀ 0
  have hφ₂_cd : ContDiff ℝ 2 φ₂ := contDiff_norm_sq ℝ
  have hφ_cd : ContDiff ℝ 2 φ := hφ₁_cd.add hφ₂_cd
  have hΔ_eq : ∀ x : EuclideanSpace ℝ (Fin 3), Δ φ x = f x := fun x ↦ by
    have h1 : Δ φ₁ x = -Real.sin (x.ofLp 0) := by
      rw [hφ₁_eq, laplacian_ridgeAtom Real.contDiff_sin p₀ x 0, hp₀_norm, one_pow, mul_one]
      have hinner : ⟪p₀, x⟫_ℝ + 0 = x.ofLp 0 := by
        simp [p₀, PiLp.inner_apply]
      rw [hinner]
      change deriv (deriv Real.sin) (x.ofLp 0) = -Real.sin (x.ofLp 0)
      rw [Real.deriv_sin, Real.deriv_cos]
    have h2 : Δ φ₂ x = 6 := by
      dsimp [φ₂]
      rw [TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]
      norm_num
    change Δ (φ₁ + φ₂) x = f x
    rw [hφ₁_cd.contDiffAt.laplacian_add hφ₂_cd.contDiffAt, h1, h2]
  have hg_eq : ∀ y ∈ frontier Ω, φ y = g y := fun y hy ↦ by
    rw [frontier_closedBall 0 one_ne_zero, Metric.mem_sphere, dist_zero_right] at hy
    dsimp [φ, g]
    rw [hy, one_pow]
  have hsol : IsDirichletPoissonSolution Ω f g φ :=
    IsDirichletPoissonSolution.of_contDiff hφ_cd (fun x _ ↦ hΔ_eq x) hg_eq
  have hsin_cd : ContDiff ℝ 2 Real.sin := Real.contDiff_sin
  have hsin_bdd : ∃ M : ℝ, ∀ t : ℝ, |Real.sin t| ≤ M := ⟨1, Real.abs_sin_le_one⟩
  have hsin_nc : ∃ t₁ t₂ : ℝ, Real.sin t₁ ≠ Real.sin t₂ := ⟨0, Real.pi / 2, by simp⟩
  let φ_sub : contDiffTwoSubmodule 3 := ⟨φ, mem_contDiffTwoSubmodule_iff.mpr hφ_cd⟩
  refine ⟨hΩ_ne, hΩ_comp, hΩ_int_ne, hν₁_fin, hν₂_prob, hν₁_null, hν₁_compl, hν₁_supp,
    hν₂_compl, hν₂_supp, hφ_nc, hsol,
    fun φ' hφ' ↦ eqOn_of_isDirichletPoissonSolution hΩ_comp hφ' hsol,
    fun {ε} hε ↦ forall_pos_exists_singleLayerSet_dgmObjective_lt hsin_cd hsin_bdd hsin_nc
      hΩ_comp ν₁ ν₂ hφ_cd (fun x _ ↦ hΔ_eq x) hg_eq hε,
    exists_kappa_forall_pos_exists_singleLayerSet_dgmObjective_le hsin_cd hsin_bdd hsin_nc
      hΩ_comp ν₁ ν₂ hφ_cd (fun x _ ↦ hΔ_eq x) hg_eq,
    fun nets k {ε} hε ↦ forall_pos_exists_singleLayerSet_errorCorrection_dgmObjective_lt
      hsin_cd hsin_bdd hsin_nc hΩ_comp ν₁ ν₂ φ_sub (fun x _ ↦ hΔ_eq x) hg_eq nets k hε⟩

/-- On `d = 2` and `Ω = Metric.closedBall 0 1 ⊆ EuclideanSpace ℝ (Fin 2)`, with
`F(x, p) = ‖p‖ ^ 2`, exponents `a = 2, b = 2`, `φ(x) = ‖x‖ ^ 2`, `f(x) = 4 + 4 * ‖x‖ ^ 2`,
`g(y) = 1`, `ν₁ = volume.restrict Ω`, `ν₂ = Measure.dirac (EuclideanSpace.single 0 1)`, and
`σ = Real.sin`, the semilinear polynomial-growth Lipschitz hypothesis and uniform-`κ` Deep
Galerkin approximation guarantee hold jointly on a non-degenerate classical solution. -/
theorem witness_semilinear_dgmObjective_dim2 :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let ν₁ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.restrict volume Ω
    let ν₂ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      Measure.dirac (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ p ↦ ‖p‖ ^ 2
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 4 + 4 * ‖x‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    Ω.Nonempty ∧ IsCompact Ω ∧ (interior Ω).Nonempty ∧
      IsFiniteMeasure ν₁ ∧ IsProbabilityMeasure ν₂ ∧
      φ 0 ≠ φ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∧
      F 0 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ≠ 0 ∧
      (∃ κ > (0 : ℝ), ∀ ε > (0 : ℝ),
        ∃ N ∈ singleLayerSet 2 Real.sin,
          semilinearDgmObjective Ω F f g ν₁ ν₂ N ≤ κ * ε) := by
  intro Ω ν₁ ν₂ F f g φ
  have hΩ_comp : IsCompact Ω := isCompact_closedBall 0 1
  have hν₁_fin : IsFiniteMeasure ν₁ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_comp.measure_lt_top⟩
  have hν₂_prob : IsProbabilityMeasure ν₂ := inferInstance
  have hF_cont : ContinuousOn (Function.uncurry F) (Ω ×ˢ Set.univ) :=
    ((continuous_norm.comp continuous_snd).pow 2).continuousOn
  have hF_lip : ∀ x ∈ Ω, ∀ p q : EuclideanSpace ℝ (Fin 2),
      |F x p - F x q| ≤ (‖p‖ ^ ((2 : ℝ) / 2) + ‖q‖ ^ ((2 : ℝ) / 2)) * ‖p - q‖ := by
    intro _ _ p q
    have h2 : (2 : ℝ) / 2 = 1 := by norm_num
    rw [h2, Real.rpow_one, Real.rpow_one]
    have hdiff : |‖p‖ ^ 2 - ‖q‖ ^ 2| = (‖p‖ + ‖q‖) * |‖p‖ - ‖q‖| := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
    rw [hdiff]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le p q) (by positivity)
  have hφ_cd : ContDiff ℝ 2 φ := contDiff_norm_sq ℝ
  have hPDE : ∀ x ∈ Ω, Δ φ x + F x (∇ φ x) = f x := fun x _ ↦ by
    have hΔ : Δ φ x = 4 := by
      dsimp [φ]
      rw [TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]
      norm_num
    have hgrad : ∇ φ x = (2 : ℝ) • x := by
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
      have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) _ x :=
        (hasFDerivAt_id x).norm_sq
      dsimp [φ]
      rw [toDual_gradient, hfd.fderiv, map_smul]
      ext y
      simp [two_smul]
    dsimp [F, f]
    rw [hΔ, hgrad, norm_smul, Real.norm_ofNat]
    ring
  have hg_eq : ∀ y ∈ frontier Ω, φ y = g y := fun y hy ↦ by
    rw [frontier_closedBall 0 one_ne_zero, Metric.mem_sphere, dist_zero_right] at hy
    dsimp [φ, g]
    rw [hy, one_pow]
  refine ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, hΩ_comp,
    ⟨0, by rw [interior_closedBall 0 one_ne_zero]; exact Metric.mem_ball_self zero_lt_one⟩,
    hν₁_fin, hν₂_prob, by simp [φ], by simp [F],
    exists_kappa_forall_pos_exists_singleLayerSet_semilinearDgmObjective_le
      Real.contDiff_sin ⟨1, Real.abs_sin_le_one⟩ ⟨0, Real.pi / 2, by simp⟩
      hΩ_comp ν₁ ν₂ hF_cont zero_le_two zero_le_two hF_lip hφ_cd hPDE hg_eq⟩

end JointWitness

end Papers.arxiv_2301_13146

end
