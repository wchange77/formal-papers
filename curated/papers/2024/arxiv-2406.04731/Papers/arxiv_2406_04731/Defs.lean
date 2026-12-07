module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ioannis Mavrothalassitis, Stratis Skoulakis, Leello Tadesse Dadi, and Volkan Cevher,
"Efficient Continual Finite-Sum Minimization", arXiv:2406.04731 (v1),
https://arxiv.org/abs/2406.04731v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.Katyusha
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.Gradient

/-!
# Problem Formulation, Prefix Minimizer Drift, and Stage-One Initialization

Core definitions, regularity bridges, prefix-minimizer drift bounds, Stage-1 projected gradient
descent guarantees, and intended-domain ridge-regression witnesses for continual finite-sum
minimization (`arXiv:2406.04731v1`) in a real Hilbert space `H`.

Given component functions `f : Fin n → H → ℝ` on a nonempty compact convex constraint set
`D : Set H`, stage `i ∈ {1, …, n}` forms the empirical prefix objective
`prefixObj f i x = i⁻¹ * ∑_{j < i} f j x` with unique constrained minimizer
`prefixMinimizer D f i ∈ D`. Continual finite-sum minimization seeks feasible iterates `xHat i ∈ D`
achieving suboptimality `≤ ε` (deterministically or in expectation) across every stage
`1 ≤ i ≤ n`.

## Main declarations

* **First-order strong convexity & component regularity**:
  `strongConvexOn_iff_inner_gradient_le`, `IsContinualComponent`,
  `isContinualComponent_def`, `isContinualComponent_iff`,
  `IsContinualComponent.abs_sub_le`,
  `IsContinualComponent.apply_le_add_inner_add_half`,
  `IsContinualComponent.le_smooth_of_nontrivial`.
* **Prefix objectives, gradients & constrained minimizers**:
  `prefixObj`, `prefixGrad`, `prefixObj_one`,
  `prefixObj_last`, `gradient_prefixObj`, `prefixObj_split`,
  `IsContinualComponent.prefixObj`,
  `existsUnique_isMinOn_of_strongConvexOn`, `constrainedMinimizer`,
  `prefixMinimizer`, `prefixMinimizer_mem`,
  `isMinOn_prefixMinimizer`, `eq_prefixMinimizer_iff`,
  `inner_gradient_prefixMinimizer_nonneg`,
  `half_mul_norm_sub_prefixMinimizer_sq_le`,
  `norm_sub_prefixMinimizer_le`, `prefixObj_sub_prefixMinimizer_le`.
* **Continual `ε`-optimality predicates**:
  `IsEpsOptimalOn`, `IsEpsOptimalContinualSeq`,
  `IsExpectedEpsOptimalContinualSeq`.
* **Drift bounds between prefix minimizers**:
  `norm_prefixMinimizer_add_sub_le`,
  `norm_sub_prefixMinimizer_sq_le`.
* **Stage-1 projected gradient descent**:
  `projGdStep`, `projGdIter`, `projGdIter_mem`,
  `norm_projGdStep_sub_constrainedMinimizer_sq_le`,
  `norm_projGdIter_sub_constrainedMinimizer_sq_le`,
  `stageOneGdSteps`, `projGdIter_stageOneGdSteps_sub_le`,
  `stageOneGdSteps_add_one_le`.
* **Hypercube & regularized ridge-regression benchmark witnesses**:
  `unitHypercube`, `isCompact_unitHypercube`,
  `convex_unitHypercube`, `nonempty_unitHypercube`,
  `nontrivial_unitHypercube`, `ridgeLoss`,
  `isContinualComponent_unitHypercube_ridgeLoss`,
  `isContinualComponent_unitHypercube_prefixObj_ridgeLoss`.

## Source correspondence

Read against compiled files in `arXiv:2406.04731v1`:

* `sections_updated/Introduction.tex`:
  `prefixObj_last`, `IsEpsOptimalOn`,
  `IsEpsOptimalContinualSeq`, `IsExpectedEpsOptimalContinualSeq`.
* `sections_updated/prelims.tex` (`\label{eq:StrongConvex}`, lines 1–20):
  `strongConvexOn_iff_inner_gradient_le`, `IsContinualComponent`,
  `prefixObj`, `prefixGrad`, `constrainedMinimizer`,
  `prefixMinimizer`.
* `appendix_updated/Consecutive.tex`:
  `norm_prefixMinimizer_add_sub_le`,
  `norm_sub_prefixMinimizer_sq_le`.
* `appendix_updated/OmittedProofs.tex` (line 28, Stage-1 projected gradient descent on `f₁`):
  `projGdStep`, `projGdIter`, `stageOneGdSteps`,
  `projGdIter_stageOneGdSteps_sub_le`, `stageOneGdSteps_add_one_le`.
* `sections_updated/Experiments.tex` (line 11, ridge-regression Continual Finite-Sum benchmark):
  `unitHypercube`, `ridgeLoss`,
  `isContinualComponent_unitHypercube_ridgeLoss`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2406_04731

open Optimization

/-! ### First-order strong convexity and continual component regularity -/

section ComponentRegularity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- First-order gradient characterization of `μ`-strong convexity on a convex subset `D` of a
complete real inner product space `H` for a globally differentiable function `f : H → ℝ`. -/
theorem strongConvexOn_iff_inner_gradient_le {D : Set H} {μ : ℝ} {f : H → ℝ}
    (hD : Convex ℝ D) (hf : Differentiable ℝ f) :
    StrongConvexOn D μ f ↔
      ∀ x ∈ D, ∀ y ∈ D, f y + ⟪gradient f y, x - y⟫_ℝ + μ / 2 * ‖x - y‖ ^ 2 ≤ f x := by
  rw [PaperLib.Optimization.FirstOrder.strongConvexOn_iff_tangent_le_of_hasGradientAt
    hD (fun z _ ↦ (hf z).hasGradientAt)]
  exact ⟨fun h x hx y hy ↦ h y hy x hx, fun h x hx y hy ↦ h y hy x hx⟩

/-- Standing regularity condition on a continual finite-sum component `f : H → ℝ` over `D : Set H`:
`0 < μ`, `0 ≤ L`, `0 ≤ G`, global differentiability of `f`, `μ`-strong convexity of `f` on `D`,
`L`-Lipschitz continuity of `gradient f` on `D`, and uniform bound `‖gradient f x‖ ≤ G` on `D`. -/
def IsContinualComponent (D : Set H) (μ L G : ℝ) (f : H → ℝ) : Prop :=
  0 < μ ∧ 0 ≤ L ∧ 0 ≤ G ∧ Differentiable ℝ f ∧ StrongConvexOn D μ f ∧
    (∀ x ∈ D, ∀ y ∈ D, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) ∧
    (∀ x ∈ D, ‖gradient f x‖ ≤ G)

/-- Definitional unfolding of `IsContinualComponent`. -/
theorem isContinualComponent_def (D : Set H) (μ L G : ℝ) (f : H → ℝ) :
    IsContinualComponent D μ L G f =
      (0 < μ ∧ 0 ≤ L ∧ 0 ≤ G ∧ Differentiable ℝ f ∧ StrongConvexOn D μ f ∧
        (∀ x ∈ D, ∀ y ∈ D, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) ∧
        (∀ x ∈ D, ‖gradient f x‖ ≤ G)) := rfl

@[simp, grind =]
theorem isContinualComponent_iff {D : Set H} {μ L G : ℝ} {f : H → ℝ} :
    IsContinualComponent D μ L G f ↔
      0 < μ ∧ 0 ≤ L ∧ 0 ≤ G ∧ Differentiable ℝ f ∧ StrongConvexOn D μ f ∧
        (∀ x ∈ D, ∀ y ∈ D, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) ∧
        (∀ x ∈ D, ‖gradient f x‖ ≤ G) := Iff.rfl

namespace IsContinualComponent
section Projections
variable {D : Set H} {μ L G : ℝ} {f : H → ℝ}

/-- Positivity `0 < μ` of the strong convexity parameter. -/
theorem mu_pos (hf : IsContinualComponent D μ L G f) : 0 < μ := hf.1
/-- Nonnegativity `0 ≤ L` of the gradient Lipschitz constant. -/
theorem smooth_nonneg (hf : IsContinualComponent D μ L G f) : 0 ≤ L := hf.2.1
/-- Nonnegativity `0 ≤ G` of the gradient norm bound. -/
theorem lip_nonneg (hf : IsContinualComponent D μ L G f) : 0 ≤ G := hf.2.2.1
/-- Global Fréchet differentiability of `f`. -/
theorem differentiable (hf : IsContinualComponent D μ L G f) : Differentiable ℝ f := hf.2.2.2.1
/-- `μ`-strong convexity of `f` on `D`. -/
theorem strongConvexOn (hf : IsContinualComponent D μ L G f) : StrongConvexOn D μ f :=
  hf.2.2.2.2.1
/-- `L`-Lipschitz continuity of `gradient f` across points in `D`. -/
theorem norm_gradient_sub_le (hf : IsContinualComponent D μ L G f) {x y : H}
    (hx : x ∈ D) (hy : y ∈ D) : ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ :=
  hf.2.2.2.2.2.1 x hx y hy
/-- Uniform gradient norm bound `‖gradient f x‖ ≤ G` on `D`. -/
theorem norm_gradient_le (hf : IsContinualComponent D μ L G f) {x : H} (hx : x ∈ D) :
    ‖gradient f x‖ ≤ G := hf.2.2.2.2.2.2 x hx
/-- Convexity of the domain `D` underlying `IsContinualComponent`. -/
theorem convex_domain (hf : IsContinualComponent D μ L G f) : Convex ℝ D := hf.strongConvexOn.1
/-- Convexity of `f` on `D` deduced from `μ`-strong convexity with `0 < μ`. -/
theorem convexOn (hf : IsContinualComponent D μ L G f) : ConvexOn ℝ D f :=
  hf.strongConvexOn.convexOn fun _ ↦ by have := hf.mu_pos; positivity
/-- Global continuity of `f`. -/
theorem continuous (hf : IsContinualComponent D μ L G f) : Continuous f :=
  hf.differentiable.continuous
/-- Continuity of `f` restricted to `D`. -/
theorem continuousOn (hf : IsContinualComponent D μ L G f) : ContinuousOn f D :=
  hf.continuous.continuousOn

/-- First-order strong convexity lower bound for an `IsContinualComponent` on `D`. -/
theorem add_inner_add_half_le (hf : IsContinualComponent D μ L G f) {x y : H}
    (hx : x ∈ D) (hy : y ∈ D) :
    f y + ⟪gradient f y, x - y⟫_ℝ + μ / 2 * ‖x - y‖ ^ 2 ≤ f x :=
  (strongConvexOn_iff_inner_gradient_le hf.convex_domain hf.differentiable).mp
    hf.strongConvexOn x hx y hy

private lemma sub_le_lip_mul_norm (hf : IsContinualComponent D μ L G f) {x y : H}
    (hx : x ∈ D) (hy : y ∈ D) : f x - f y ≤ G * ‖x - y‖ := by
  have hμ := hf.mu_pos
  have hsc := hf.add_inner_add_half_le hy hx
  have hnn : 0 ≤ μ / 2 * ‖x - y‖ ^ 2 := by positivity
  have hcs : ⟪gradient f x, x - y⟫_ℝ ≤ G * ‖x - y‖ :=
    (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hf.norm_gradient_le hx) (norm_nonneg _))
  rw [show y - x = -(x - y) by abel, inner_neg_right, norm_neg] at hsc
  linarith

/-- `G`-Lipschitz continuity `|f x - f y| ≤ G * ‖x - y‖` on `D` from convexity and bounded
gradients on `D`. -/
theorem abs_sub_le (hf : IsContinualComponent D μ L G f) {x y : H}
    (hx : x ∈ D) (hy : y ∈ D) : |f x - f y| ≤ G * ‖x - y‖ :=
  abs_sub_le_iff.mpr ⟨hf.sub_le_lip_mul_norm hx hy,
    (hf.sub_le_lip_mul_norm hy hx).trans_eq (by rw [norm_sub_rev])⟩

/-- Quadratic smoothness upper bound (Descent Lemma) on `D`: for `x, y ∈ D`,
`f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2`. -/
theorem apply_le_add_inner_add_half (hf : IsContinualComponent D μ L G f) {x y : H}
    (hx : x ∈ D) (hy : y ∈ D) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2 := by
  let ψ : ℝ → ℝ := fun t ↦
    f (x + t • (y - x)) - t * ⟪gradient f x, y - x⟫_ℝ - L / 2 * ‖y - x‖ ^ 2 * t ^ 2
  let ψ' : ℝ → ℝ := fun t ↦
    ⟪gradient f (x + t • (y - x)) - gradient f x, y - x⟫_ℝ - L * ‖y - x‖ ^ 2 * t
  have hderiv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t ↦ by
    have hpath : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hf_comp : HasDerivAt (fun s : ℝ ↦ f (x + s • (y - x)))
        ⟪gradient f (x + t • (y - x)), y - x⟫_ℝ t := by
      have hfd : HasFDerivAt f (InnerProductSpace.toDual ℝ H (gradient f (x + t • (y - x))))
          (x + t • (y - x)) := (hf.differentiable (x + t • (y - x))).hasGradientAt.hasFDerivAt
      simpa [Function.comp_def] using hfd.comp_hasDerivAt t hpath
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪gradient f x, y - x⟫_ℝ)
        ⟪gradient f x, y - x⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪gradient f x, y - x⟫_ℝ
    have hquad : HasDerivAt (fun s : ℝ ↦ L / 2 * ‖y - x‖ ^ 2 * s ^ 2)
        (L * ‖y - x‖ ^ 2 * t) t :=
      ((hasDerivAt_pow 2 t).const_mul (L / 2 * ‖y - x‖ ^ 2)).congr_deriv (by ring)
    exact (((hf_comp.sub hlin).sub hquad).congr_deriv (by simp only [ψ', inner_sub_left]))
  have hnonpos : ∀ t ∈ interior (Icc (0 : ℝ) 1), ψ' t ≤ 0 := fun t ht ↦ by
    have htIcc : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
    have hseg : x + t • (y - x) ∈ D := by
      rw [show x + t • (y - x) = (1 - t) • x + t • y by module]
      exact hf.convex_domain hx hy (sub_nonneg.mpr htIcc.2) htIcc.1 (sub_add_cancel 1 t)
    have hlip := hf.norm_gradient_sub_le hseg hx
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htIcc.1] at hlip
    have hcs : ⟪gradient f (x + t • (y - x)) - gradient f x, y - x⟫_ℝ ≤
        L * ‖y - x‖ ^ 2 * t :=
      (real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right hlip (norm_nonneg _)).trans_eq (by ring))
    dsimp only [ψ']; linarith
  have hant : AntitoneOn ψ (Icc (0 : ℝ) 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt).continuousOn
      (fun t _ ↦ (hderiv t).hasDerivWithinAt) hnonpos
  have h10 := hant (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  dsimp only [ψ] at h10
  simp only [zero_smul, add_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, one_smul, add_sub_cancel, one_mul, one_pow] at h10
  linarith

/-- On any nontrivial domain `D`, the strong convexity modulus satisfies `μ ≤ L`. -/
theorem le_smooth_of_nontrivial (hf : IsContinualComponent D μ L G f) (hD : D.Nontrivial) :
    μ ≤ L := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hD
  have hlow := hf.add_inner_add_half_le hy hx
  have hupp := hf.apply_le_add_inner_add_half hx hy
  have hpos : 0 < ‖y - x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm))
  nlinarith

/-- On any nontrivial domain `D`, the smoothness constant satisfies `0 < L`. -/
theorem smooth_pos_of_nontrivial (hf : IsContinualComponent D μ L G f) (hD : D.Nontrivial) :
    0 < L := hf.mu_pos.trans_le (hf.le_smooth_of_nontrivial hD)

/-- On any nontrivial domain `D`, the gradient norm bound satisfies `0 < G`. -/
theorem lip_pos_of_nontrivial (hf : IsContinualComponent D μ L G f) (hD : D.Nontrivial) :
    0 < G := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hD
  by_contra hG
  have hG0 : G = 0 := le_antisymm (not_lt.mp hG) hf.lip_nonneg
  have hgx : gradient f x = 0 := norm_le_zero_iff.mp (hG0 ▸ hf.norm_gradient_le hx)
  have hgy : gradient f y = 0 := norm_le_zero_iff.mp (hG0 ▸ hf.norm_gradient_le hy)
  have h1 := hf.add_inner_add_half_le hx hy
  have h2 := hf.add_inner_add_half_le hy hx
  rw [hgy, inner_zero_left, add_zero] at h1
  rw [hgx, inner_zero_left, add_zero, norm_sub_rev] at h2
  have hpos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
  have hμ := hf.mu_pos
  nlinarith
end Projections
end IsContinualComponent
end ComponentRegularity

/-! ### Prefix-sum objectives and gradients -/

section PrefixBasic
variable {H : Type*}

/-- Stage-`i` empirical prefix objective `g_i(x) = i⁻¹ * ∑_{j < i} f_j(x)` for `f : Fin n → H → ℝ`.
Totalized to `0` at `i = 0`. -/
noncomputable def prefixObj {n : ℕ} (f : Fin n → H → ℝ) (i : ℕ) (x : H) : ℝ :=
  (i : ℝ)⁻¹ * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i), f j x

/-- Definitional unfolding of `prefixObj`. -/
theorem prefixObj_def {n : ℕ} (f : Fin n → H → ℝ) (i : ℕ) (x : H) :
    prefixObj f i x = (i : ℝ)⁻¹ * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i), f j x := rfl

@[simp, grind =]
theorem prefixObj_zero {n : ℕ} (f : Fin n → H → ℝ) (x : H) : prefixObj f 0 x = 0 := by
  simp [prefixObj_def]

@[simp, grind =]
theorem prefixObj_one {n : ℕ} (f : Fin n → H → ℝ) (hn : 0 < n) (x : H) :
    prefixObj f 1 x = f ⟨0, hn⟩ x := by
  rw [prefixObj_def, Nat.cast_one, inv_one, one_mul]
  have hfin : Finset.univ.filter (fun j : Fin n ↦ j.1 < 1) = {⟨0, hn⟩} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hfin, Finset.sum_singleton]

@[simp, grind =]
theorem prefixObj_last {n : ℕ} (f : Fin n → H → ℝ) (x : H) :
    prefixObj f n x = TauCeti.finiteSumObj f x := by
  rw [prefixObj_def, TauCeti.finiteSumObj_def, Finset.filter_true_of_mem fun j _ ↦ j.2]

private lemma card_filter_lt_eq {n i : ℕ} (hin : i ≤ n) :
    (Finset.univ.filter (fun j : Fin n ↦ j.1 < i)).card = i := by
  calc (Finset.univ.filter (fun j : Fin n ↦ j.1 < i)).card
      = (Finset.univ : Finset (Fin i)).card := by
        symm
        exact Finset.card_bij (fun (k : Fin i) _ ↦ (⟨k.1, by omega⟩ : Fin n))
          (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
          (fun _ _ _ _ h ↦ by ext; simpa using congrArg Fin.val h)
          (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, by ext; rfl⟩)
    _ = i := by simp

private lemma sum_filter_lt_add_eq {M : Type*} [AddCommMonoid M] {n i j : ℕ}
    (hij : i + j ≤ n) (g : Fin n → M) :
    ∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ u.1 < i + j), g u =
      ∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ u.1 < i), g u +
        ∑ k : Fin j, g ⟨i + k.1, by omega⟩ := by
  let S₁ := Finset.univ.filter (fun u : Fin n ↦ u.1 < i)
  let S₂ := Finset.univ.filter (fun u : Fin n ↦ i ≤ u.1 ∧ u.1 < i + j)
  have hunion : Finset.univ.filter (fun u : Fin n ↦ u.1 < i + j) = S₁ ∪ S₂ := by
    ext u
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ by
    have h₁ := (Finset.mem_filter.mp hu₁).2
    have h₂ := (Finset.mem_filter.mp hu₂).2
    omega
  have htail : ∑ u ∈ S₂, g u = ∑ k : Fin j, g ⟨i + k.1, by omega⟩ := by
    symm
    refine Finset.sum_bij (fun (k : Fin j) _ ↦ (⟨i + k.1, by omega⟩ : Fin n))
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
      (fun k₁ _ k₂ _ h ↦ by
        have hv : i + k₁.1 = i + k₂.1 := congrArg Fin.val h
        ext; omega)
      (fun u hu ↦ ?_) (fun _ _ ↦ rfl)
    have hu' := (Finset.mem_filter.mp hu).2
    exact ⟨⟨u.1 - i, by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩
  rw [hunion, Finset.sum_union hdisj, htail]

/-- Decomposition of `prefixObj f (i + j) x` into the weighted stage-`i` prefix objective and the
`j` newly revealed components `f_{i}, …, f_{i + j - 1}` when `1 ≤ i` and `i + j ≤ n`. -/
theorem prefixObj_split {n : ℕ} (f : Fin n → H → ℝ) {i j : ℕ} (hi : 1 ≤ i) (hij : i + j ≤ n)
    (x : H) :
    prefixObj f (i + j) x =
      (i : ℝ) / ((i : ℝ) + (j : ℝ)) * prefixObj f i x +
        ((i : ℝ) + (j : ℝ))⁻¹ * ∑ k : Fin j, f ⟨i + k.1, by omega⟩ x := by
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi
  have hij_pos : (0 : ℝ) < (i : ℝ) + (j : ℝ) := by positivity
  rw [prefixObj_def, prefixObj_def, sum_filter_lt_add_eq hij (fun u ↦ f u x), Nat.cast_add]
  field_simp [hi_pos.ne', hij_pos.ne']

/-- Single-step incremental recursion for `prefixObj` from stage `i` to stage `i + 1`. -/
theorem prefixObj_succ {n : ℕ} (f : Fin n → H → ℝ) {i : ℕ} (hi : 1 ≤ i) (hi1 : i + 1 ≤ n)
    (x : H) :
    prefixObj f (i + 1) x =
      (i : ℝ) / ((i : ℝ) + 1) * prefixObj f i x + ((i : ℝ) + 1)⁻¹ * f ⟨i, hi1⟩ x := by
  rw [prefixObj_split f hi hi1 x, Nat.cast_one, Fin.sum_univ_one]
  rfl
end PrefixBasic

section PrefixCalculus
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Stage-`i` empirical prefix gradient `i⁻¹ • ∑_{j < i} gradient (f j) x` on `H`. -/
noncomputable def prefixGrad {n : ℕ} (f : Fin n → H → ℝ) (i : ℕ) (x : H) : H :=
  (i : ℝ)⁻¹ • ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i), gradient (f j) x

/-- Definitional unfolding of `prefixGrad`. -/
theorem prefixGrad_def {n : ℕ} (f : Fin n → H → ℝ) (i : ℕ) (x : H) :
    prefixGrad f i x =
      (i : ℝ)⁻¹ • ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i), gradient (f j) x := rfl

@[simp, grind =]
theorem prefixGrad_zero {n : ℕ} (f : Fin n → H → ℝ) (x : H) : prefixGrad f 0 x = 0 := by
  simp [prefixGrad_def]

@[simp, grind =]
theorem prefixGrad_one {n : ℕ} (f : Fin n → H → ℝ) (hn : 0 < n) (x : H) :
    prefixGrad f 1 x = gradient (f ⟨0, hn⟩) x := by
  rw [prefixGrad_def, Nat.cast_one, inv_one, one_smul]
  have hfin : Finset.univ.filter (fun j : Fin n ↦ j.1 < 1) = {⟨0, hn⟩} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hfin, Finset.sum_singleton]

/-- Decomposition of `prefixGrad f (i + j) x` into the weighted stage-`i` prefix gradient and the
`j` newly revealed component gradients when `1 ≤ i` and `i + j ≤ n`. -/
theorem prefixGrad_split {n : ℕ} (f : Fin n → H → ℝ) {i j : ℕ} (hi : 1 ≤ i) (hij : i + j ≤ n)
    (x : H) :
    prefixGrad f (i + j) x =
      ((i : ℝ) / ((i : ℝ) + (j : ℝ))) • prefixGrad f i x +
        ((i : ℝ) + (j : ℝ))⁻¹ • ∑ k : Fin j, gradient (f ⟨i + k.1, by omega⟩) x := by
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi
  have hij_pos : (0 : ℝ) < (i : ℝ) + (j : ℝ) := by positivity
  rw [prefixGrad_def, prefixGrad_def, sum_filter_lt_add_eq hij (fun u ↦ gradient (f u) x),
    Nat.cast_add, smul_add, smul_smul]
  congr 2
  field_simp [hi_pos.ne', hij_pos.ne']

/-- Single-step incremental recursion for `prefixGrad` from stage `i` to stage `i + 1`. -/
theorem prefixGrad_succ {n : ℕ} (f : Fin n → H → ℝ) {i : ℕ} (hi : 1 ≤ i) (hi1 : i + 1 ≤ n)
    (x : H) :
    prefixGrad f (i + 1) x =
      ((i : ℝ) / ((i : ℝ) + 1)) • prefixGrad f i x +
        ((i : ℝ) + 1)⁻¹ • gradient (f ⟨i, hi1⟩) x := by
  rw [prefixGrad_split f hi hi1 x, Nat.cast_one, Fin.sum_univ_one]
  rfl

/-- When every component `f j` is differentiable, `prefixObj f i` has gradient `prefixGrad f i x`
at every `x : H`. -/
theorem hasGradientAt_prefixObj {n : ℕ} {f : Fin n → H → ℝ}
    (hf : ∀ j : Fin n, Differentiable ℝ (f j)) (i : ℕ) (x : H) :
    HasGradientAt (prefixObj f i) (prefixGrad f i x) x := by
  let S := Finset.univ.filter (fun j : Fin n ↦ j.1 < i)
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsum : HasFDerivAt (fun y ↦ ∑ j ∈ S, f j y)
      (∑ j ∈ S, InnerProductSpace.toDual ℝ H (gradient (f j) x)) x :=
    HasFDerivAt.fun_sum fun j _ ↦ (hf j x).hasGradientAt.hasFDerivAt
  refine ((hsum.const_smul (i : ℝ)⁻¹).congr_fderiv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by simp [prefixObj_def, S])
  rw [prefixGrad_def, map_smul, map_sum]

/-- When every component `f j` is differentiable, `prefixObj f i` is globally differentiable. -/
theorem differentiable_prefixObj {n : ℕ} {f : Fin n → H → ℝ}
    (hf : ∀ j : Fin n, Differentiable ℝ (f j)) (i : ℕ) : Differentiable ℝ (prefixObj f i) :=
  fun x ↦ (hasGradientAt_prefixObj hf i x).differentiableAt

/-- Gradient linearity for `prefixObj`: `gradient (prefixObj f i) x = prefixGrad f i x` when all
components are differentiable. -/
theorem gradient_prefixObj {n : ℕ} {f : Fin n → H → ℝ}
    (hf : ∀ j : Fin n, Differentiable ℝ (f j)) (i : ℕ) (x : H) :
    gradient (prefixObj f i) x = prefixGrad f i x :=
  (hasGradientAt_prefixObj hf i x).gradient

/-- Stability of `IsContinualComponent` under prefix averaging: if every `f j` satisfies
`IsContinualComponent D μ L G (f j)` and `1 ≤ i ≤ n`, then `prefixObj f i` also satisfies
`IsContinualComponent D μ L G (prefixObj f i)`. -/
theorem IsContinualComponent.prefixObj {n : ℕ} {D : Set H} {μ L G : ℝ} {f : Fin n → H → ℝ}
    (hf : ∀ j : Fin n, IsContinualComponent D μ L G (f j)) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    IsContinualComponent D μ L G (Papers.arxiv_2406_04731.prefixObj f i) := by
  have hn : 0 < n := by omega
  let j₀ : Fin n := ⟨0, hn⟩
  have hdiff_all : ∀ j : Fin n, Differentiable ℝ (f j) := fun j ↦ (hf j).differentiable
  have hdiff_pref : Differentiable ℝ (Papers.arxiv_2406_04731.prefixObj f i) :=
    differentiable_prefixObj hdiff_all i
  have hD : Convex ℝ D := (hf j₀).convex_domain
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi
  let S := Finset.univ.filter (fun j : Fin n ↦ j.1 < i)
  have hcard : (S.card : ℝ) = i := by exact_mod_cast card_filter_lt_eq hin
  refine ⟨(hf j₀).mu_pos, (hf j₀).smooth_nonneg, (hf j₀).lip_nonneg, hdiff_pref, ?_, ?_, ?_⟩
  · rw [strongConvexOn_iff_inner_gradient_le hD hdiff_pref]
    intro x hx y hy
    rw [gradient_prefixObj hdiff_all i y, prefixObj_def, prefixObj_def, prefixGrad_def,
      real_inner_smul_left, sum_inner]
    have hsum : ∑ j ∈ S, (f j y + ⟪gradient (f j) y, x - y⟫_ℝ + μ / 2 * ‖x - y‖ ^ 2) ≤
        ∑ j ∈ S, f j x :=
      Finset.sum_le_sum fun j _ ↦ (hf j).add_inner_add_half_le hx hy
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hi_pos.le)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      hcard] at hmul
    have hEq : (i : ℝ)⁻¹ * (∑ j ∈ S, f j y + ∑ j ∈ S, ⟪gradient (f j) y, x - y⟫_ℝ +
        (i : ℝ) * (μ / 2 * ‖x - y‖ ^ 2)) =
        (i : ℝ)⁻¹ * ∑ j ∈ S, f j y + (i : ℝ)⁻¹ * ∑ j ∈ S, ⟪gradient (f j) y, x - y⟫_ℝ +
          μ / 2 * ‖x - y‖ ^ 2 := by
      field_simp [hi_pos.ne']
    linarith
  · intro x hx y hy
    rw [gradient_prefixObj hdiff_all i x, gradient_prefixObj hdiff_all i y, prefixGrad_def,
      prefixGrad_def, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hi_pos.le)]
    have hsum : ‖∑ j ∈ S, (gradient (f j) x - gradient (f j) y)‖ ≤ (i : ℝ) * (L * ‖x - y‖) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦
        (hf j).norm_gradient_sub_le hx hy).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, hcard]))
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hi_pos.le)).trans_eq
      (inv_mul_cancel_left₀ hi_pos.ne' _)
  · intro x hx
    rw [gradient_prefixObj hdiff_all i x, prefixGrad_def, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hi_pos.le)]
    have hsum : ‖∑ j ∈ S, gradient (f j) x‖ ≤ (i : ℝ) * G :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦
        (hf j).norm_gradient_le hx).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, hcard]))
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hi_pos.le)).trans_eq
      (inv_mul_cancel_left₀ hi_pos.ne' _)
end PrefixCalculus

/-! ### Constrained minimizer, prefix minimizer, and continual optimality -/

section EpsOptimalBasic
variable {H : Type*}

/-- Deterministic `ε`-accuracy on `D`: `xHat ∈ D` and `g xHat ≤ g x + ε` for every `x ∈ D`. -/
def IsEpsOptimalOn (D : Set H) (g : H → ℝ) (ε : ℝ) (xHat : H) : Prop :=
  xHat ∈ D ∧ ∀ x ∈ D, g xHat ≤ g x + ε

/-- Definitional unfolding of `IsEpsOptimalOn`. -/
theorem isEpsOptimalOn_def (D : Set H) (g : H → ℝ) (ε : ℝ) (xHat : H) :
    IsEpsOptimalOn D g ε xHat = (xHat ∈ D ∧ ∀ x ∈ D, g xHat ≤ g x + ε) := rfl

@[simp, grind =]
theorem isEpsOptimalOn_iff {D : Set H} {g : H → ℝ} {ε : ℝ} {xHat : H} :
    IsEpsOptimalOn D g ε xHat ↔ xHat ∈ D ∧ ∀ x ∈ D, g xHat ≤ g x + ε := Iff.rfl
end EpsOptimalBasic

section MinimizerDefs
variable {H : Type*} [NormedAddCommGroup H]

/-- Proof-irrelevant constrained minimizer of `g : H → ℝ` on `D : Set H`, selecting a minimizer
in `D` whenever one exists and defaulting to `0` otherwise. -/
noncomputable def constrainedMinimizer (D : Set H) (g : H → ℝ) : H :=
  @dite H (∃ xStar, xStar ∈ D ∧ IsMinOn g D xStar) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Definitional unfolding of `constrainedMinimizer`. -/
theorem constrainedMinimizer_def (D : Set H) (g : H → ℝ) :
    constrainedMinimizer D g =
      @dite H (∃ xStar, xStar ∈ D ∧ IsMinOn g D xStar) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

/-- For nonempty compact `D` and continuous `g` on `D`, `constrainedMinimizer D g` lies in `D`. -/
theorem constrainedMinimizer_mem {D : Set H} {g : H → ℝ} (hD_ne : D.Nonempty)
    (hD_comp : IsCompact D) (hg_cont : ContinuousOn g D) : constrainedMinimizer D g ∈ D := by
  have hex : ∃ xStar, xStar ∈ D ∧ IsMinOn g D xStar := by
    obtain ⟨xStar, hxD, hmin⟩ := hD_comp.exists_isMinOn hD_ne hg_cont
    exact ⟨xStar, hxD, hmin⟩
  rw [constrainedMinimizer_def, dite_eq_left hex]
  exact hex.choose_spec.1

/-- For nonempty compact `D` and continuous `g` on `D`, `constrainedMinimizer D g` minimizes `g`
on `D`. -/
theorem isMinOn_constrainedMinimizer {D : Set H} {g : H → ℝ} (hD_ne : D.Nonempty)
    (hD_comp : IsCompact D) (hg_cont : ContinuousOn g D) :
    IsMinOn g D (constrainedMinimizer D g) := by
  have hex : ∃ xStar, xStar ∈ D ∧ IsMinOn g D xStar := by
    obtain ⟨xStar, hxD, hmin⟩ := hD_comp.exists_isMinOn hD_ne hg_cont
    exact ⟨xStar, hxD, hmin⟩
  rw [constrainedMinimizer_def, dite_eq_left hex]
  exact hex.choose_spec.2

/-- On a compact set `D` with continuous `g`, `IsEpsOptimalOn D g ε xHat` is equivalent to
feasibility `xHat ∈ D` and `g xHat - g (constrainedMinimizer D g) ≤ ε`. -/
theorem isEpsOptimalOn_iff_sub_constrainedMinimizer_le {D : Set H} {g : H → ℝ}
    (hD_comp : IsCompact D) (hg_cont : ContinuousOn g D) {ε : ℝ} {xHat : H} :
    IsEpsOptimalOn D g ε xHat ↔ xHat ∈ D ∧ g xHat - g (constrainedMinimizer D g) ≤ ε := by
  refine ⟨fun ⟨hxD, hle⟩ ↦ ⟨hxD, ?_⟩, fun ⟨hxD, hle⟩ ↦ ⟨hxD, fun x hx ↦ ?_⟩⟩
  · linarith [hle _ (constrainedMinimizer_mem ⟨xHat, hxD⟩ hD_comp hg_cont)]
  · have hmin : g (constrainedMinimizer D g) ≤ g x :=
      isMinOn_iff.mp (isMinOn_constrainedMinimizer ⟨xHat, hxD⟩ hD_comp hg_cont) x hx
    linarith

/-- Stage-`i` constrained prefix minimizer `x_i^⋆ = argmin_{x ∈ D} g_i(x)`. -/
noncomputable def prefixMinimizer {n : ℕ} (D : Set H) (f : Fin n → H → ℝ) (i : ℕ) : H :=
  constrainedMinimizer D (prefixObj f i)

/-- Definitional unfolding of `prefixMinimizer`. -/
theorem prefixMinimizer_def {n : ℕ} (D : Set H) (f : Fin n → H → ℝ) (i : ℕ) :
    prefixMinimizer D f i = constrainedMinimizer D (prefixObj f i) := rfl

@[simp, grind =]
theorem prefixMinimizer_one {n : ℕ} (D : Set H) (f : Fin n → H → ℝ) (hn : 0 < n) :
    prefixMinimizer D f 1 = constrainedMinimizer D (f ⟨0, hn⟩) := by
  rw [prefixMinimizer_def, show prefixObj f 1 = f ⟨0, hn⟩ from funext (prefixObj_one f hn)]

/-- Deterministic continual `ε`-optimal sequence: for every stage `1 ≤ i ≤ n`, `xHat i ∈ D` and
`prefixObj f i (xHat i) - prefixObj f i (prefixMinimizer D f i) ≤ ε`. -/
def IsEpsOptimalContinualSeq {n : ℕ} (D : Set H) (f : Fin n → H → ℝ) (ε : ℝ)
    (xHat : ℕ → H) : Prop :=
  ∀ i, 1 ≤ i → i ≤ n →
    xHat i ∈ D ∧ prefixObj f i (xHat i) - prefixObj f i (prefixMinimizer D f i) ≤ ε

/-- Definitional unfolding of `IsEpsOptimalContinualSeq`. -/
theorem isEpsOptimalContinualSeq_def {n : ℕ} (D : Set H) (f : Fin n → H → ℝ) (ε : ℝ)
    (xHat : ℕ → H) :
    IsEpsOptimalContinualSeq D f ε xHat =
      (∀ i, 1 ≤ i → i ≤ n →
        xHat i ∈ D ∧ prefixObj f i (xHat i) - prefixObj f i (prefixMinimizer D f i) ≤ ε) := rfl

@[simp, grind =]
theorem isEpsOptimalContinualSeq_iff {n : ℕ} {D : Set H} {f : Fin n → H → ℝ} {ε : ℝ}
    {xHat : ℕ → H} :
    IsEpsOptimalContinualSeq D f ε xHat ↔
      ∀ i, 1 ≤ i → i ≤ n →
        xHat i ∈ D ∧ prefixObj f i (xHat i) - prefixObj f i (prefixMinimizer D f i) ≤ ε := Iff.rfl

/-- Expected continual `ε`-optimal random sequence under measure `P`: for every stage `1 ≤ i ≤ n`,
`xHat i` is pointwise in `D`, `ω ↦ prefixObj f i (xHat i ω)` is `P`-integrable, and
`(∫ ω, prefixObj f i (xHat i ω) ∂P) - prefixObj f i (prefixMinimizer D f i) ≤ ε`. -/
def IsExpectedEpsOptimalContinualSeq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (D : Set H) (f : Fin n → H → ℝ) (ε : ℝ) (xHat : ℕ → Ω → H) : Prop :=
  ∀ i, 1 ≤ i → i ≤ n →
    (∀ ω, xHat i ω ∈ D) ∧ Integrable (fun ω ↦ prefixObj f i (xHat i ω)) P ∧
      (∫ ω, prefixObj f i (xHat i ω) ∂P) - prefixObj f i (prefixMinimizer D f i) ≤ ε

/-- Definitional unfolding of `IsExpectedEpsOptimalContinualSeq`. -/
theorem isExpectedEpsOptimalContinualSeq_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (D : Set H) (f : Fin n → H → ℝ) (ε : ℝ) (xHat : ℕ → Ω → H) :
    IsExpectedEpsOptimalContinualSeq P D f ε xHat =
      (∀ i, 1 ≤ i → i ≤ n →
        (∀ ω, xHat i ω ∈ D) ∧ Integrable (fun ω ↦ prefixObj f i (xHat i ω)) P ∧
          (∫ ω, prefixObj f i (xHat i ω) ∂P) - prefixObj f i (prefixMinimizer D f i) ≤ ε) := rfl

@[simp, grind =]
theorem isExpectedEpsOptimalContinualSeq_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {D : Set H} {f : Fin n → H → ℝ} {ε : ℝ} {xHat : ℕ → Ω → H} :
    IsExpectedEpsOptimalContinualSeq P D f ε xHat ↔
      ∀ i, 1 ≤ i → i ≤ n →
        (∀ ω, xHat i ω ∈ D) ∧ Integrable (fun ω ↦ prefixObj f i (xHat i ω)) P ∧
          (∫ ω, prefixObj f i (xHat i ω) ∂P) - prefixObj f i (prefixMinimizer D f i) ≤ ε := Iff.rfl

/-- Every deterministic `ε`-optimal continual sequence embeds as an expected `ε`-optimal continual
sequence over any probability space `(Ω, P)`. -/
theorem IsEpsOptimalContinualSeq.isExpectedEpsOptimalContinualSeq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} {D : Set H} {f : Fin n → H → ℝ} {ε : ℝ}
    {xHat : ℕ → H} (h : IsEpsOptimalContinualSeq D f ε xHat) :
    IsExpectedEpsOptimalContinualSeq P D f ε (fun i _ ↦ xHat i) := by
  intro i hi hin
  obtain ⟨hxD, hsub⟩ := h i hi hin
  refine ⟨fun _ ↦ hxD, integrable_const _, ?_⟩
  simpa [probReal_univ] using hsub
end MinimizerDefs

section MinimizerUniqueness
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Existence and uniqueness of a constrained minimizer on a nonempty compact set `D` for a
continuous `μ`-strongly convex function `g : H → ℝ` with `0 < μ` (`Convex ℝ D` is bundled in
`StrongConvexOn D μ g`). -/
theorem existsUnique_isMinOn_of_strongConvexOn {D : Set H} {μ : ℝ} {g : H → ℝ}
    (hD_ne : D.Nonempty) (hD_comp : IsCompact D) (hg_cont : ContinuousOn g D)
    (hg_strong : StrongConvexOn D μ g) (hμ : 0 < μ) :
    ∃! xStar, xStar ∈ D ∧ IsMinOn g D xStar := by
  obtain ⟨xStar, hxD, hmin⟩ := hD_comp.exists_isMinOn hD_ne hg_cont
  refine ⟨xStar, ⟨hxD, hmin⟩, fun y ⟨hyD, hymin⟩ ↦ ?_⟩
  by_contra hne
  have hstrict := (hg_strong.strictConvexOn hμ).2 hxD hyD (Ne.symm hne)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmid : g xStar ≤ g ((1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • y) :=
    hmin (hg_strong.1 hxD hyD (by norm_num) (by norm_num) (by norm_num))
  have heq : g xStar = g y := le_antisymm (hmin hyD) (hymin hxD)
  simp only [smul_eq_mul] at hstrict
  linarith

/-- Unique optimality characterization of `constrainedMinimizer D g` under `μ`-strong convexity
(`0 < μ`). -/
theorem eq_constrainedMinimizer_iff {D : Set H} {μ : ℝ} {g : H → ℝ} (hD_ne : D.Nonempty)
    (hD_comp : IsCompact D) (hg_cont : ContinuousOn g D) (hg_strong : StrongConvexOn D μ g)
    (hμ : 0 < μ) {x : H} :
    x = constrainedMinimizer D g ↔ x ∈ D ∧ IsMinOn g D x := by
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro rfl
    exact ⟨constrainedMinimizer_mem hD_ne hD_comp hg_cont,
      isMinOn_constrainedMinimizer hD_ne hD_comp hg_cont⟩
  · obtain ⟨_, _, huniq⟩ :=
      existsUnique_isMinOn_of_strongConvexOn hD_ne hD_comp hg_cont hg_strong hμ
    exact (huniq x hx).trans (huniq _
      ⟨constrainedMinimizer_mem hD_ne hD_comp hg_cont,
        isMinOn_constrainedMinimizer hD_ne hD_comp hg_cont⟩).symm
end MinimizerUniqueness

section MinimizerProperties
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- First-order variational optimality at `constrainedMinimizer D g` for differentiable `g` on
compact convex `D`: `0 ≤ ⟪gradient g (constrainedMinimizer D g), y - constrainedMinimizer D g⟫_ℝ`
for every `y ∈ D`. -/
theorem inner_gradient_constrainedMinimizer_nonneg {D : Set H} {g : H → ℝ}
    (hD_comp : IsCompact D) (hD_conv : Convex ℝ D) (hg_diff : Differentiable ℝ g)
    {y : H} (hy : y ∈ D) :
    0 ≤ ⟪gradient g (constrainedMinimizer D g), y - constrainedMinimizer D g⟫_ℝ := by
  set xStar := constrainedMinimizer D g
  have hxStar : xStar ∈ D :=
    constrainedMinimizer_mem ⟨y, hy⟩ hD_comp hg_diff.continuous.continuousOn
  have hmin : IsMinOn g D xStar :=
    isMinOn_constrainedMinimizer ⟨y, hy⟩ hD_comp hg_diff.continuous.continuousOn
  let φ : ℝ → ℝ := fun t ↦ g (xStar + t • (y - xStar))
  have hpath : HasDerivAt (fun t : ℝ ↦ xStar + t • (y - xStar)) (y - xStar) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - xStar)).const_add xStar
  have hd : HasDerivAt φ ⟪gradient g xStar, y - xStar⟫_ℝ 0 := by
    have hg0 : HasFDerivAt g (InnerProductSpace.toDual ℝ H (gradient g xStar))
        (xStar + (0 : ℝ) • (y - xStar)) := by
      simpa using (hg_diff xStar).hasGradientAt.hasFDerivAt
    simpa [φ, Function.comp_def] using hg0.comp_hasDerivAt (0 : ℝ) hpath
  have hlim : Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 ⟪gradient g xStar, y - xStar⟫_ℝ) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hd.hasDerivWithinAt
  have hsl : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ slope φ 0 t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hmem : xStar + t • (y - xStar) ∈ D := by
      rw [show xStar + t • (y - xStar) = (1 - t) • xStar + t • y by module]
      exact hD_conv hxStar hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    simp only [slope_def_field, φ, sub_zero, zero_smul, add_zero]
    exact div_nonneg (sub_nonneg.mpr (hmin hmem)) ht.1.le
  exact ge_of_tendsto hlim hsl

/-- Quadratic growth at `constrainedMinimizer D g` for an `IsContinualComponent`:
`μ / 2 * ‖x - constrainedMinimizer D g‖ ^ 2 ≤ g x - g (constrainedMinimizer D g)` for `x ∈ D`. -/
theorem half_mul_norm_sub_constrainedMinimizer_sq_le {D : Set H} {μ L G : ℝ} {g : H → ℝ}
    (hD_comp : IsCompact D) (hg : IsContinualComponent D μ L G g) {x : H} (hx : x ∈ D) :
    μ / 2 * ‖x - constrainedMinimizer D g‖ ^ 2 ≤ g x - g (constrainedMinimizer D g) := by
  have hxStar : constrainedMinimizer D g ∈ D :=
    constrainedMinimizer_mem ⟨x, hx⟩ hD_comp hg.continuousOn
  have hsc := hg.add_inner_add_half_le hx hxStar
  have hvi :=
    inner_gradient_constrainedMinimizer_nonneg hD_comp hg.convex_domain hg.differentiable hx
  linarith

/-- Distance bound `‖x - constrainedMinimizer D g‖ ≤ 2 * G / μ` for `x ∈ D` under
`IsContinualComponent D μ L G g`. -/
theorem norm_sub_constrainedMinimizer_le {D : Set H} {μ L G : ℝ} {g : H → ℝ}
    (hD_comp : IsCompact D) (hg : IsContinualComponent D μ L G g) {x : H} (hx : x ∈ D) :
    ‖x - constrainedMinimizer D g‖ ≤ 2 * G / μ := by
  set xStar := constrainedMinimizer D g
  have hμ := hg.mu_pos; have hG := hg.lip_nonneg
  have hxStar : xStar ∈ D := constrainedMinimizer_mem ⟨x, hx⟩ hD_comp hg.continuousOn
  rcases eq_or_lt_of_le (norm_nonneg (x - xStar)) with h0 | hpos
  · rw [← h0]; positivity
  · have hq := half_mul_norm_sub_constrainedMinimizer_sq_le hD_comp hg hx
    have hlip : g x - g xStar ≤ G * ‖x - xStar‖ :=
      (le_abs_self _).trans (hg.abs_sub_le hx hxStar)
    have hle : μ / 2 * ‖x - xStar‖ ≤ G := le_of_mul_le_mul_right (by nlinarith) hpos
    exact (le_div_iff₀ hμ).mpr (by linarith)

/-- Uniform suboptimality bound `g x - g (constrainedMinimizer D g) ≤ 2 * G ^ 2 / μ` on `D` under
`IsContinualComponent D μ L G g`. -/
theorem sub_constrainedMinimizer_le {D : Set H} {μ L G : ℝ} {g : H → ℝ}
    (hD_comp : IsCompact D) (hg : IsContinualComponent D μ L G g) {x : H} (hx : x ∈ D) :
    g x - g (constrainedMinimizer D g) ≤ 2 * G ^ 2 / μ := by
  set xStar := constrainedMinimizer D g
  have hxStar : xStar ∈ D := constrainedMinimizer_mem ⟨x, hx⟩ hD_comp hg.continuousOn
  calc g x - g xStar ≤ |g x - g xStar| := le_abs_self _
    _ ≤ G * ‖x - xStar‖ := hg.abs_sub_le hx hxStar
    _ ≤ G * (2 * G / μ) :=
        mul_le_mul_of_nonneg_left (norm_sub_constrainedMinimizer_le hD_comp hg hx) hg.lip_nonneg
    _ = 2 * G ^ 2 / μ := by ring

/-- Feasibility `prefixMinimizer D f i ∈ D` for `1 ≤ i ≤ n` under continual component regularity. -/
theorem prefixMinimizer_mem {n : ℕ} {D : Set H} {μ L G : ℝ} {f : Fin n → H → ℝ}
    (hD_ne : D.Nonempty) (hD_comp : IsCompact D)
    (hf : ∀ j : Fin n, IsContinualComponent D μ L G (f j)) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    prefixMinimizer D f i ∈ D :=
  constrainedMinimizer_mem hD_ne hD_comp (IsContinualComponent.prefixObj hf hi hin).continuousOn

/-- Optimality `IsMinOn (prefixObj f i) D (prefixMinimizer D f i)` for `1 ≤ i ≤ n`. -/
theorem isMinOn_prefixMinimizer {n : ℕ} {D : Set H} {μ L G : ℝ} {f : Fin n → H → ℝ}
    (hD_ne : D.Nonempty) (hD_comp : IsCompact D)
    (hf : ∀ j : Fin n, IsContinualComponent D μ L G (f j)) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    IsMinOn (prefixObj f i) D (prefixMinimizer D f i) :=
  isMinOn_constrainedMinimizer hD_ne hD_comp (IsContinualComponent.prefixObj hf hi hin).continuousOn

/-- Unique characterization `x = prefixMinimizer D f i ↔ x ∈ D ∧ IsMinOn (prefixObj f i) D x`
for `1 ≤ i ≤ n` under continual component regularity. -/
theorem eq_prefixMinimizer_iff {n : ℕ} {D : Set H} {μ L G : ℝ} {f : Fin n → H → ℝ}
    (hD_ne : D.Nonempty) (hD_comp : IsCompact D)
    (hf : ∀ j : Fin n, IsContinualComponent D μ L G (f j)) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n)
    {x : H} :
    x = prefixMinimizer D f i ↔ x ∈ D ∧ IsMinOn (prefixObj f i) D x := by
  have hpref := IsContinualComponent.prefixObj hf hi hin
  exact eq_constrainedMinimizer_iff hD_ne hD_comp hpref.continuousOn hpref.strongConvexOn
    hpref.mu_pos

/-- First-order variational optimality at `prefixMinimizer D f i` for `y ∈ D` and `1 ≤ i ≤ n`. -/
theorem inner_gradient_prefixMinimizer_nonneg {n : ℕ} {D : Set H} {μ L G : ℝ} {f : Fin n → H → ℝ}
    (hD_comp : IsCompact D) (hf : ∀ j : Fin n, IsContinualComponent D μ L G (f j))
    {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) {y : H} (hy : y ∈ D) :
    0 ≤ ⟪gradient (prefixObj f i) (prefixMinimizer D f i), y - prefixMinimizer D f i⟫_ℝ := by
  have hpref := IsContinualComponent.prefixObj hf hi hin
  exact inner_gradient_constrainedMinimizer_nonneg hD_comp hpref.convex_domain
    hpref.differentiable hy

/-- Quadratic growth of `prefixObj f i` around `prefixMinimizer D f i` on `D` (`1 ≤ i ≤ n`). -/
theorem half_mul_norm_sub_prefixMinimizer_sq_le {n : ℕ} {D : Set H} {μ L G : ℝ}
    {f : Fin n → H → ℝ} (hD_comp : IsCompact D)
    (hf : ∀ j : Fin n, IsContinualComponent D μ L G (f j)) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n)
    {x : H} (hx : x ∈ D) :
    μ / 2 * ‖x - prefixMinimizer D f i‖ ^ 2 ≤
      prefixObj f i x - prefixObj f i (prefixMinimizer D f i) :=
  half_mul_norm_sub_constrainedMinimizer_sq_le hD_comp
    (IsContinualComponent.prefixObj hf hi hin) hx

/-- Distance bound `‖x - prefixMinimizer D f i‖ ≤ 2 * G / μ` for `x ∈ D` and `1 ≤ i ≤ n`. -/
theorem norm_sub_prefixMinimizer_le {n : ℕ} {D : Set H} {μ L G : ℝ} {f : Fin n → H → ℝ}
    (hD_comp : IsCompact D) (hf : ∀ j : Fin n, IsContinualComponent D μ L G (f j))
    {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) {x : H} (hx : x ∈ D) :
    ‖x - prefixMinimizer D f i‖ ≤ 2 * G / μ :=
  norm_sub_constrainedMinimizer_le hD_comp (IsContinualComponent.prefixObj hf hi hin) hx

/-- Suboptimality bound `prefixObj f i x - prefixObj f i (prefixMinimizer D f i) ≤ 2 * G ^ 2 / μ`
for `x ∈ D` and `1 ≤ i ≤ n`. -/
theorem prefixObj_sub_prefixMinimizer_le {n : ℕ} {D : Set H} {μ L G : ℝ} {f : Fin n → H → ℝ}
    (hD_comp : IsCompact D) (hf : ∀ j : Fin n, IsContinualComponent D μ L G (f j))
    {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) {x : H} (hx : x ∈ D) :
    prefixObj f i x - prefixObj f i (prefixMinimizer D f i) ≤ 2 * G ^ 2 / μ :=
  sub_constrainedMinimizer_le hD_comp (IsContinualComponent.prefixObj hf hi hin) hx

/-- Under continual component regularity on compact `D`, `IsEpsOptimalContinualSeq` coincides with
stagewise `IsEpsOptimalOn D (prefixObj f i) ε (xHat i)` across `1 ≤ i ≤ n`. -/
theorem isEpsOptimalContinualSeq_iff_forall_isEpsOptimalOn {n : ℕ} {D : Set H} {μ L G : ℝ}
    {f : Fin n → H → ℝ} (hD_comp : IsCompact D)
    (hf : ∀ j : Fin n, IsContinualComponent D μ L G (f j)) {ε : ℝ} {xHat : ℕ → H} :
    IsEpsOptimalContinualSeq D f ε xHat ↔
      ∀ i, 1 ≤ i → i ≤ n → IsEpsOptimalOn D (prefixObj f i) ε (xHat i) :=
  forall₃_congr fun i hi hin ↦ by
    rw [isEpsOptimalOn_iff_sub_constrainedMinimizer_le hD_comp
      (IsContinualComponent.prefixObj hf hi hin).continuousOn, prefixMinimizer_def]
end MinimizerProperties

/-! ### Drift bounds between prefix minimizers -/

section MinimizerDrift
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Drift bound between constrained prefix minimizers `x_{i+j}^⋆` and `x_i^⋆` for `1 ≤ i`,
`1 ≤ j`, and `i + j ≤ n`:
`‖prefixMinimizer D f (i + j) - prefixMinimizer D f i‖ ≤ 2 * j * G / (μ * (2 * i + j))`. -/
theorem norm_prefixMinimizer_add_sub_le {n : ℕ} {D : Set H} {μ L G : ℝ} {f : Fin n → H → ℝ}
    (hD_ne : D.Nonempty) (hD_comp : IsCompact D)
    (hf : ∀ k : Fin n, IsContinualComponent D μ L G (f k))
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i + j ≤ n) :
    ‖prefixMinimizer D f (i + j) - prefixMinimizer D f i‖ ≤
      2 * (j : ℝ) * G / (μ * (2 * (i : ℝ) + (j : ℝ))) := by
  have hn : 0 < n := by omega
  have hμ : 0 < μ := (hf ⟨0, hn⟩).mu_pos; have hG : 0 ≤ G := (hf ⟨0, hn⟩).lip_nonneg
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hij_pos : (0 : ℝ) < (i : ℝ) + (j : ℝ) := by positivity
  have hden_pos : 0 < μ * (2 * (i : ℝ) + (j : ℝ)) := by positivity
  set xi := prefixMinimizer D f i
  set xij := prefixMinimizer D f (i + j)
  set d := ‖xij - xi‖
  rcases eq_or_lt_of_le (norm_nonneg (xij - xi)) with hd0 | hd_pos
  · have hnn : 0 ≤ 2 * (j : ℝ) * G / (μ * (2 * (i : ℝ) + (j : ℝ))) := by positivity
    linarith
  · have hxi : xi ∈ D := prefixMinimizer_mem hD_ne hD_comp hf hi (by omega)
    have hxij : xij ∈ D := prefixMinimizer_mem hD_ne hD_comp hf (by omega) hij
    have hq_ij : μ / 2 * d ^ 2 ≤ prefixObj f (i + j) xi - prefixObj f (i + j) xij := by
      simpa only [xi, xij, d, norm_sub_rev] using
        half_mul_norm_sub_prefixMinimizer_sq_le hD_comp hf (by omega) hij hxi
    have hq_i : μ / 2 * d ^ 2 ≤ prefixObj f i xij - prefixObj f i xi :=
      half_mul_norm_sub_prefixMinimizer_sq_le hD_comp hf hi (by omega) hxij
    have hsplit_diff : prefixObj f (i + j) xi - prefixObj f (i + j) xij =
        (i : ℝ) / ((i : ℝ) + (j : ℝ)) * (prefixObj f i xi - prefixObj f i xij) +
          ((i : ℝ) + (j : ℝ))⁻¹ *
            ∑ k : Fin j, (f ⟨i + k.1, by omega⟩ xi - f ⟨i + k.1, by omega⟩ xij) := by
      rw [prefixObj_split f hi hij xi, prefixObj_split f hi hij xij, Finset.sum_sub_distrib]
      ring
    have htail_le : ∑ k : Fin j, (f ⟨i + k.1, by omega⟩ xi - f ⟨i + k.1, by omega⟩ xij) ≤
        (j : ℝ) * G * d := by
      calc ∑ k : Fin j, (f ⟨i + k.1, by omega⟩ xi - f ⟨i + k.1, by omega⟩ xij)
          ≤ ∑ _k : Fin j, G * d := Finset.sum_le_sum fun k _ ↦ by
            have hlip := (hf ⟨i + k.1, by omega⟩).abs_sub_le hxi hxij
            rw [norm_sub_rev] at hlip
            exact (le_abs_self _).trans hlip
        _ = (j : ℝ) * G * d := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hcomb : μ / 2 * d ^ 2 ≤
        (i : ℝ) / ((i : ℝ) + (j : ℝ)) * (-(μ / 2 * d ^ 2)) +
          ((i : ℝ) + (j : ℝ))⁻¹ * ((j : ℝ) * G * d) := by
      rw [hsplit_diff] at hq_ij
      have h1 := mul_le_mul_of_nonneg_left (show prefixObj f i xi - prefixObj f i xij ≤
        -(μ / 2 * d ^ 2) by linarith) (by positivity : 0 ≤ (i : ℝ) / ((i : ℝ) + (j : ℝ)))
      have h2 := mul_le_mul_of_nonneg_left htail_le (inv_nonneg.mpr hij_pos.le)
      linarith
    have hscaled := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 2 * ((i : ℝ) + (j : ℝ)))
    have hlhs : 2 * ((i : ℝ) + (j : ℝ)) * (μ / 2 * d ^ 2) =
        μ * ((i : ℝ) + (j : ℝ)) * d ^ 2 := by ring
    have hrhs : 2 * ((i : ℝ) + (j : ℝ)) *
          ((i : ℝ) / ((i : ℝ) + (j : ℝ)) * (-(μ / 2 * d ^ 2)) +
            ((i : ℝ) + (j : ℝ))⁻¹ * ((j : ℝ) * G * d)) =
        -(μ * (i : ℝ) * d ^ 2) + 2 * (j : ℝ) * G * d := by
      field_simp [hij_pos.ne']
    rw [hlhs, hrhs] at hscaled
    have hlin : μ * (2 * (i : ℝ) + (j : ℝ)) * d ≤ 2 * (j : ℝ) * G :=
      le_of_mul_le_mul_right (by nlinarith) hd_pos
    exact (le_div_iff₀ hden_pos).mpr (by linarith)

/-- Squared distance transfer bound from stage `j` to a later stage `i` (`1 ≤ j < i ≤ n`) for any
point `xHat : H`:
`‖xHat - prefixMinimizer D f i‖ ^ 2 ≤ 8 / μ ^ 2 * (G * (i - j) / (i + j)) ^ 2 +
2 * ‖xHat - prefixMinimizer D f j‖ ^ 2`. -/
theorem norm_sub_prefixMinimizer_sq_le {n : ℕ} {D : Set H} {μ L G : ℝ} {f : Fin n → H → ℝ}
    (hD_ne : D.Nonempty) (hD_comp : IsCompact D)
    (hf : ∀ k : Fin n, IsContinualComponent D μ L G (f k))
    {i j : ℕ} (hj : 1 ≤ j) (hji : j < i) (hi : i ≤ n) (xHat : H) :
    ‖xHat - prefixMinimizer D f i‖ ^ 2 ≤
      8 / μ ^ 2 * (G * ((i : ℝ) - (j : ℝ)) / ((i : ℝ) + (j : ℝ))) ^ 2 +
        2 * ‖xHat - prefixMinimizer D f j‖ ^ 2 := by
  have hn : 0 < n := by omega
  have hμ : 0 < μ := (hf ⟨0, hn⟩).mu_pos
  have hij_pos : (0 : ℝ) < (i : ℝ) + (j : ℝ) := by
    have : (0 : ℝ) < j := Nat.cast_pos.mpr hj
    positivity
  let m : ℕ := i - j
  have hm : 1 ≤ m := by omega
  have hjm : j + m = i := Nat.add_sub_of_le hji.le
  have hdrift := norm_prefixMinimizer_add_sub_le hD_ne hD_comp hf hj hm (hjm ▸ hi)
  have hm_cast : (m : ℝ) = (i : ℝ) - (j : ℝ) := Nat.cast_sub hji.le
  rw [hjm, hm_cast,
    show 2 * (j : ℝ) + ((i : ℝ) - (j : ℝ)) = (i : ℝ) + (j : ℝ) by ring] at hdrift
  set xi := prefixMinimizer D f i; set xj := prefixMinimizer D f j
  have hpara : ‖xHat - xi‖ ^ 2 ≤ 2 * ‖xi - xj‖ ^ 2 + 2 * ‖xHat - xj‖ ^ 2 := by
    have hadd := norm_add_sq_real (xHat - xj) (xj - xi)
    have hsub := norm_sub_sq_real (xHat - xj) (xj - xi)
    rw [sub_add_sub_cancel, norm_sub_rev xj xi] at hadd
    rw [norm_sub_rev xj xi] at hsub
    linarith [sq_nonneg ‖(xHat - xj) - (xj - xi)‖]
  have hsq : ‖xi - xj‖ ^ 2 ≤
      (2 * ((i : ℝ) - (j : ℝ)) * G / (μ * ((i : ℝ) + (j : ℝ)))) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdrift 2
  have hrew : 2 * (2 * ((i : ℝ) - (j : ℝ)) * G / (μ * ((i : ℝ) + (j : ℝ)))) ^ 2 =
      8 / μ ^ 2 * (G * ((i : ℝ) - (j : ℝ)) / ((i : ℝ) + (j : ℝ))) ^ 2 := by
    field_simp [hμ.ne', hij_pos.ne']
    ring
  linarith
end MinimizerDrift

/-! ### Stage-1 projected gradient descent -/

section StageOneProjectedGD
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Single projected gradient descent step `x ↦ metricProj D (x - η • gradient g x)`. -/
noncomputable def projGdStep (D : Set H) (g : H → ℝ) (η : ℝ) (x : H) : H :=
  metricProj D (x - η • gradient g x)

/-- Definitional unfolding of `projGdStep`. -/
theorem projGdStep_def (D : Set H) (g : H → ℝ) (η : ℝ) (x : H) :
    projGdStep D g η x = metricProj D (x - η • gradient g x) := rfl

/-- `k`-fold iterate `(projGdStep D g η)^[k] x₀` of projected gradient descent from `x₀`. -/
noncomputable def projGdIter (D : Set H) (g : H → ℝ) (η : ℝ) (k : ℕ) (x₀ : H) : H :=
  (projGdStep D g η)^[k] x₀

/-- Definitional unfolding of `projGdIter`. -/
theorem projGdIter_def (D : Set H) (g : H → ℝ) (η : ℝ) (k : ℕ) (x₀ : H) :
    projGdIter D g η k x₀ = (projGdStep D g η)^[k] x₀ := rfl

@[simp, grind =]
theorem projGdIter_zero (D : Set H) (g : H → ℝ) (η : ℝ) (x₀ : H) :
    projGdIter D g η 0 x₀ = x₀ := rfl

/-- Step-`(k + 1)` evaluation rule for `projGdIter`. -/
theorem projGdIter_succ (D : Set H) (g : H → ℝ) (η : ℝ) (k : ℕ) (x₀ : H) :
    projGdIter D g η (k + 1) x₀ = projGdStep D g η (projGdIter D g η k x₀) :=
  Function.iterate_succ_apply' (projGdStep D g η) k x₀

/-- Feasibility of a single projected gradient step on a nonempty closed convex set `D`. -/
theorem projGdStep_mem {D : Set H} (hD_ne : D.Nonempty) (hD_closed : IsClosed D)
    (hD_conv : Convex ℝ D) (g : H → ℝ) (η : ℝ) (x : H) :
    projGdStep D g η x ∈ D :=
  metricProj_mem hD_ne hD_closed hD_conv _

/-- Feasibility of all projected gradient iterates `projGdIter D g η k x₀ ∈ D` starting from
`x₀ ∈ D` on a closed convex set `D`. -/
theorem projGdIter_mem {D : Set H} (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    (g : H → ℝ) (η : ℝ) (k : ℕ) {x₀ : H} (hx₀ : x₀ ∈ D) :
    projGdIter D g η k x₀ ∈ D := by
  induction k with
  | zero => exact hx₀
  | succ k _ =>
    rw [projGdIter_succ]
    exact projGdStep_mem ⟨x₀, hx₀⟩ hD_closed hD_conv g η _

/-- One-step squared-distance contraction of projected gradient descent at step size `1 / L` on a
compact domain `D` under `IsContinualComponent D μ L G g` and `0 < L`:
`‖projGdStep D g (1 / L) x - constrainedMinimizer D g‖ ^ 2 ≤
(1 - μ / L) * ‖x - constrainedMinimizer D g‖ ^ 2`. -/
theorem norm_projGdStep_sub_constrainedMinimizer_sq_le {D : Set H} {μ L G : ℝ} {g : H → ℝ}
    (hD_comp : IsCompact D) (hg : IsContinualComponent D μ L G g) (hL : 0 < L)
    {x : H} (hx : x ∈ D) :
    ‖projGdStep D g (1 / L) x - constrainedMinimizer D g‖ ^ 2 ≤
      (1 - μ / L) * ‖x - constrainedMinimizer D g‖ ^ 2 := by
  set xStar := constrainedMinimizer D g
  set xNext := projGdStep D g (1 / L) x
  have hD_ne : D.Nonempty := ⟨x, hx⟩
  have hD_closed : IsClosed D := hD_comp.isClosed
  have hD_conv : Convex ℝ D := hg.convex_domain
  have hxStar : xStar ∈ D := constrainedMinimizer_mem hD_ne hD_comp hg.continuousOn
  have hmin : IsMinOn g D xStar := isMinOn_constrainedMinimizer hD_ne hD_comp hg.continuousOn
  have hxNext : xNext ∈ D := projGdStep_mem hD_ne hD_closed hD_conv g (1 / L) x
  have hdesc := hg.apply_le_add_inner_add_half hx hxNext
  have hsc := hg.add_inner_add_half_le hxStar hx
  rw [norm_sub_rev xStar x] at hsc
  have hsplit_inner : ⟪gradient g x, xNext - x⟫_ℝ - ⟪gradient g x, xStar - x⟫_ℝ =
      ⟪gradient g x, xNext - xStar⟫_ℝ := by
    rw [← inner_sub_right, sub_sub_sub_cancel_right]
  have hvi : ⟪(x - (1 / L) • gradient g x) - xNext, xStar - xNext⟫_ℝ ≤ 0 :=
    inner_sub_metricProj_le_zero hD_ne hD_closed hD_conv (x - (1 / L) • gradient g x) hxStar
  have hproj_inner : ⟪gradient g x, xNext - xStar⟫_ℝ ≤ L * ⟪x - xNext, xNext - xStar⟫_ℝ := by
    rw [show (x - (1 / L) • gradient g x) - xNext = (x - xNext) - (1 / L) • gradient g x by abel,
      inner_sub_left, real_inner_smul_left, show xStar - xNext = -(xNext - xStar) by abel,
      inner_neg_right, inner_neg_right] at hvi
    have hmul := mul_le_mul_of_nonneg_left hvi hL.le
    have hc : L * (-(⟪x - xNext, xNext - xStar⟫_ℝ) - -(1 / L * ⟪gradient g x, xNext - xStar⟫_ℝ)) =
        ⟪gradient g x, xNext - xStar⟫_ℝ - L * ⟪x - xNext, xNext - xStar⟫_ℝ := by
      field_simp [hL.ne']; ring
    linarith
  have h3pt : 2 * ⟪x - xNext, xNext - xStar⟫_ℝ =
      ‖x - xStar‖ ^ 2 - ‖xNext - x‖ ^ 2 - ‖xNext - xStar‖ ^ 2 := by
    have h := norm_add_sq_real (x - xNext) (xNext - xStar)
    rw [sub_add_sub_cancel, norm_sub_rev x xNext] at h; linarith
  have hmin_le : g xStar ≤ g xNext := hmin hxNext
  have hL_bound : L / 2 * ‖xNext - xStar‖ ^ 2 ≤ (L - μ) / 2 * ‖x - xStar‖ ^ 2 := by nlinarith
  have hdiv : L / 2 * ((1 - μ / L) * ‖x - xStar‖ ^ 2) = (L - μ) / 2 * ‖x - xStar‖ ^ 2 := by
    field_simp [hL.ne']
  rw [← hdiv] at hL_bound
  exact le_of_mul_le_mul_left hL_bound (by positivity : 0 < L / 2)

/-- `k`-step geometric squared-distance contraction of projected gradient descent at step size
`1 / L` when `0 < L` and `μ ≤ L`. -/
theorem norm_projGdIter_sub_constrainedMinimizer_sq_le {D : Set H} {μ L G : ℝ} {g : H → ℝ}
    (hD_comp : IsCompact D) (hg : IsContinualComponent D μ L G g) (hL : 0 < L) (hμL : μ ≤ L)
    (k : ℕ) {x₀ : H} (hx₀ : x₀ ∈ D) :
    ‖projGdIter D g (1 / L) k x₀ - constrainedMinimizer D g‖ ^ 2 ≤
      (1 - μ / L) ^ k * ‖x₀ - constrainedMinimizer D g‖ ^ 2 := by
  have hfactor : 0 ≤ 1 - μ / L := sub_nonneg.mpr ((div_le_one hL).mpr hμL)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [projGdIter_succ, pow_succ' (1 - μ / L) k, mul_assoc]
    have hmem : projGdIter D g (1 / L) k x₀ ∈ D :=
      projGdIter_mem hD_comp.isClosed hg.convex_domain g (1 / L) k hx₀
    exact (norm_projGdStep_sub_constrainedMinimizer_sq_le hD_comp hg hL hmem).trans
      (mul_le_mul_of_nonneg_left ih hfactor)

/-- Iteration budget for Stage-1 projected gradient descent on `f₁` to reach accuracy `ε > 0`. -/
noncomputable def stageOneGdSteps (μ L G ε : ℝ) : ℕ :=
  if 2 * G ^ 2 / μ ≤ ε ∨ L ≤ 0 ∨ L < μ then 0
  else Nat.ceil (2 * L / μ * Real.log (2 * G ^ 2 / (μ * ε)))

/-- Definitional unfolding of `stageOneGdSteps`. -/
theorem stageOneGdSteps_def (μ L G ε : ℝ) :
    stageOneGdSteps μ L G ε =
      if 2 * G ^ 2 / μ ≤ ε ∨ L ≤ 0 ∨ L < μ then 0
      else Nat.ceil (2 * L / μ * Real.log (2 * G ^ 2 / (μ * ε))) := rfl

private lemma one_lt_two_mul_sq_div {μ G ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε)
    (hε_lt : ε < 2 * G ^ 2 / μ) : 1 < 2 * G ^ 2 / (μ * ε) := by
  rw [one_lt_div (mul_pos hμ hε)]
  exact ((lt_div_iff₀ hμ).mp hε_lt).trans_eq' (mul_comm ε μ)

/-- Stage-1 projected gradient descent accuracy guarantee: for compact `D`,
`IsContinualComponent D μ L G g`, `0 < ε`, and `x₀ ∈ D`, running `stageOneGdSteps μ L G ε` steps of
projected gradient descent with step size `1 / L` achieves suboptimality `≤ ε`. -/
theorem projGdIter_stageOneGdSteps_sub_le {D : Set H} {μ L G ε : ℝ} {g : H → ℝ}
    (hD_comp : IsCompact D) (hg : IsContinualComponent D μ L G g) (hε : 0 < ε)
    {x₀ : H} (hx₀ : x₀ ∈ D) :
    g (projGdIter D g (1 / L) (stageOneGdSteps μ L G ε) x₀) - g (constrainedMinimizer D g) ≤ ε := by
  set xStar := constrainedMinimizer D g
  have hμ : 0 < μ := hg.mu_pos
  by_cases hdeg : 2 * G ^ 2 / μ ≤ ε ∨ L ≤ 0 ∨ L < μ
  · have hK0 : stageOneGdSteps μ L G ε = 0 := by rw [stageOneGdSteps_def, ite_eq_left hdeg]
    rw [hK0, projGdIter_zero]
    rcases hdeg with hsmall | hL_deg
    · exact (sub_constrainedMinimizer_le hD_comp hg hx₀).trans hsmall
    · have hnot_nt : ¬ D.Nontrivial := fun hnt ↦ by
        have hLpos := hg.smooth_pos_of_nontrivial hnt
        have hμL := hg.le_smooth_of_nontrivial hnt
        rcases hL_deg with hL0 | hLμ <;> linarith
      have hxStar : xStar ∈ D := constrainedMinimizer_mem ⟨x₀, hx₀⟩ hD_comp hg.continuousOn
      have heq : x₀ = xStar := by
        by_contra hne; exact hnot_nt ⟨x₀, hx₀, xStar, hxStar, hne⟩
      rw [heq, sub_self]; exact hε.le
  · have hK_eq : stageOneGdSteps μ L G ε =
        Nat.ceil (2 * L / μ * Real.log (2 * G ^ 2 / (μ * ε))) := by
      rw [stageOneGdSteps_def, ite_eq_right hdeg]
    push Not at hdeg
    obtain ⟨hε_lt, hL, hμL⟩ := hdeg
    set K := stageOneGdSteps μ L G ε
    have hG_pos : 0 < G := by
      have hG2' : 0 < 2 * G ^ 2 := (div_pos_iff_of_pos_right hμ).mp (hε.trans hε_lt)
      exact lt_of_le_of_ne hg.lip_nonneg (Ne.symm fun h0 ↦ by simp [h0] at hG2')
    have hratio_gt_one := one_lt_two_mul_sq_div hμ hε hε_lt
    have hratio_pos : 0 < 2 * G ^ 2 / (μ * ε) := zero_lt_one.trans hratio_gt_one
    have hK_ge : 2 * L / μ * Real.log (2 * G ^ 2 / (μ * ε)) ≤ (K : ℝ) :=
      hK_eq ▸ Nat.le_ceil _
    set xK := projGdIter D g (1 / L) K x₀
    have hxK : xK ∈ D := projGdIter_mem hD_comp.isClosed hg.convex_domain g (1 / L) K hx₀
    have hxStar : xStar ∈ D := constrainedMinimizer_mem ⟨x₀, hx₀⟩ hD_comp hg.continuousOn
    rcases le_or_gt (g xK - g xStar) 0 with hnonpos | hsub_pos
    · exact hnonpos.trans hε.le
    · have hlip : g xK - g xStar ≤ G * ‖xK - xStar‖ :=
        (le_abs_self _).trans (hg.abs_sub_le hxK hxStar)
      have hiter_sq := norm_projGdIter_sub_constrainedMinimizer_sq_le hD_comp hg hL hμL K hx₀
      have hinit_sq : ‖x₀ - xStar‖ ^ 2 ≤ (2 * G / μ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sub_constrainedMinimizer_le hD_comp hg hx₀) 2
      have hexp_step : (1 - μ / L) ^ K ≤ Real.exp (-(K : ℝ) * (μ / L)) := by
        have hbase : 1 - μ / L ≤ Real.exp (-(μ / L)) := by linarith [Real.add_one_le_exp (-(μ / L))]
        have hnn : 0 ≤ 1 - μ / L := sub_nonneg.mpr ((div_le_one hL).mpr hμL)
        exact (pow_le_pow_left₀ hnn hbase K).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)
      have hexp_le : Real.exp (-(K : ℝ) * (μ / L)) ≤ (μ * ε / (2 * G ^ 2)) ^ 2 := by
        have hm := mul_le_mul_of_nonneg_right hK_ge (div_nonneg hμ.le hL.le)
        have hc : 2 * L / μ * Real.log (2 * G ^ 2 / (μ * ε)) * (μ / L) =
            2 * Real.log (2 * G ^ 2 / (μ * ε)) := by field_simp [hμ.ne', hL.ne']
        have hexp_mono : Real.exp (-(K : ℝ) * (μ / L)) ≤
            Real.exp (-(2 * Real.log (2 * G ^ 2 / (μ * ε)))) := Real.exp_le_exp.mpr (by linarith)
        refine hexp_mono.trans_eq ?_
        rw [show -(2 * Real.log (2 * G ^ 2 / (μ * ε))) =
            (2 : ℕ) * (-Real.log (2 * G ^ 2 / (μ * ε))) by push_cast; ring,
          Real.exp_nat_mul, Real.exp_neg, Real.exp_log hratio_pos, inv_div]
      have hsq_final : (g xK - g xStar) ^ 2 ≤ ε ^ 2 := by
        calc (g xK - g xStar) ^ 2
            ≤ (G * ‖xK - xStar‖) ^ 2 := pow_le_pow_left₀ hsub_pos.le hlip 2
          _ = G ^ 2 * ‖xK - xStar‖ ^ 2 := mul_pow _ _ 2
          _ ≤ G ^ 2 * ((1 - μ / L) ^ K * ‖x₀ - xStar‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hiter_sq (sq_nonneg G)
          _ ≤ G ^ 2 * (Real.exp (-(K : ℝ) * (μ / L)) * (2 * G / μ) ^ 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hexp_step hinit_sq (sq_nonneg _) (Real.exp_nonneg _)) (sq_nonneg G)
          _ ≤ G ^ 2 * ((μ * ε / (2 * G ^ 2)) ^ 2 * (2 * G / μ) ^ 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hexp_le (sq_nonneg _)) (sq_nonneg G)
          _ = ε ^ 2 := by field_simp [hG_pos.ne', hμ.ne']
      nlinarith

/-- `IsEpsOptimalOn` corollary for Stage-1 projected gradient descent. -/
theorem isEpsOptimalOn_projGdIter_stageOneGdSteps {D : Set H} {μ L G ε : ℝ} {g : H → ℝ}
    (hD_comp : IsCompact D) (hg : IsContinualComponent D μ L G g) (hε : 0 < ε)
    {x₀ : H} (hx₀ : x₀ ∈ D) :
    IsEpsOptimalOn D g ε (projGdIter D g (1 / L) (stageOneGdSteps μ L G ε) x₀) :=
  (isEpsOptimalOn_iff_sub_constrainedMinimizer_le hD_comp hg.continuousOn).mpr
    ⟨projGdIter_mem hD_comp.isClosed hg.convex_domain g (1 / L) _ hx₀,
      projGdIter_stageOneGdSteps_sub_le hD_comp hg hε hx₀⟩
end StageOneProjectedGD

section StageOneComplexity
/-- Stage-1 first-order oracle budget domination: `stageOneGdSteps μ L G ε + 1` is bounded by
`3 * (720 * G * L ^ 2 / (μ ^ (5 / 2) * √ε) + 864 * L ^ 2 / μ ^ 2)` whenever `0 < μ ≤ L`,
`0 < G`, and `0 < ε`. -/
theorem stageOneGdSteps_add_one_le {μ L G ε : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hG : 0 < G)
    (hε : 0 < ε) :
    (stageOneGdSteps μ L G ε : ℝ) + 1 ≤
      3 * (720 * G * L ^ 2 / (μ ^ (5 / 2 : ℝ) * Real.sqrt ε) + 864 * L ^ 2 / μ ^ 2) := by
  have hL : 0 < L := hμ.trans_le hμL
  have hκ1 : 1 ≤ L / μ := (one_le_div hμ).mpr hμL
  have hκ2 : 1 ≤ L ^ 2 / μ ^ 2 := by rw [← div_pow]; exact one_le_pow₀ hκ1
  have hterm1_nn : 0 ≤ 720 * G * L ^ 2 / (μ ^ (5 / 2 : ℝ) * Real.sqrt ε) := by positivity
  by_cases hdeg : 2 * G ^ 2 / μ ≤ ε ∨ L ≤ 0 ∨ L < μ
  · have hK0 : stageOneGdSteps μ L G ε = 0 := by rw [stageOneGdSteps_def, ite_eq_left hdeg]
    rw [hK0, Nat.cast_zero, zero_add]
    have h864 : (1 : ℝ) ≤ 3 * (864 * L ^ 2 / μ ^ 2) := by
      rw [show 864 * L ^ 2 / μ ^ 2 = 864 * (L ^ 2 / μ ^ 2) by ring]; linarith
    linarith
  · have hK_eq : stageOneGdSteps μ L G ε =
        Nat.ceil (2 * L / μ * Real.log (2 * G ^ 2 / (μ * ε))) := by
      rw [stageOneGdSteps_def, ite_eq_right hdeg]
    push Not at hdeg
    obtain ⟨hε_lt, _, _⟩ := hdeg
    have hratio_gt_one := one_lt_two_mul_sq_div hμ hε hε_lt
    have hratio_pos : 0 < 2 * G ^ 2 / (μ * ε) := zero_lt_one.trans hratio_gt_one
    have hlog_pos : 0 < Real.log (2 * G ^ 2 / (μ * ε)) := Real.log_pos hratio_gt_one
    have hceil : (stageOneGdSteps μ L G ε : ℝ) ≤
        2 * L / μ * Real.log (2 * G ^ 2 / (μ * ε)) + 1 := by
      rw [hK_eq]; exact (Nat.ceil_lt_add_one (by positivity)).le
    set s := Real.sqrt (2 * G ^ 2 / (μ * ε))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hratio_pos
    have hlog_le : Real.log (2 * G ^ 2 / (μ * ε)) ≤ 2 * s := by
      rw [show 2 * G ^ 2 / (μ * ε) = s ^ 2 from (Real.sq_sqrt hratio_pos.le).symm,
        Real.log_pow, Nat.cast_ofNat]
      linarith [Real.log_le_sub_one_of_pos hs_pos]
    have hs_le : s ≤ 2 * G / (Real.sqrt μ * Real.sqrt ε) := by
      dsimp only [s]
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_sq hG.le,
        Real.sqrt_mul hμ.le]
      have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      gcongr
    have hrpow : μ ^ (5 / 2 : ℝ) = μ ^ 2 * Real.sqrt μ := by
      rw [show (5 / 2 : ℝ) = (2 : ℝ) + (1 / 2 : ℝ) by norm_num, Real.rpow_add hμ,
        Real.rpow_two, Real.sqrt_eq_rpow]
    have hmain : 2 * L / μ * Real.log (2 * G ^ 2 / (μ * ε)) ≤
        8 * G * L ^ 2 / (μ ^ (5 / 2 : ℝ) * Real.sqrt ε) := by
      calc 2 * L / μ * Real.log (2 * G ^ 2 / (μ * ε))
          ≤ 2 * (L / μ) * (2 * (2 * G / (Real.sqrt μ * Real.sqrt ε))) := by
            rw [show 2 * L / μ = 2 * (L / μ) by ring]
            exact mul_le_mul_of_nonneg_left (hlog_le.trans (by linarith)) (by positivity)
        _ ≤ 2 * (L / μ) ^ 2 * (2 * (2 * G / (Real.sqrt μ * Real.sqrt ε))) := by
            have hκ_sq : L / μ ≤ (L / μ) ^ 2 := by nlinarith
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 8 * G * L ^ 2 / (μ ^ (5 / 2 : ℝ) * Real.sqrt ε) := by
            rw [hrpow]
            have hsm : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
            have hse : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
            field_simp [hμ.ne', hsm, hse]; ring
    have h1_le : 8 * G * L ^ 2 / (μ ^ (5 / 2 : ℝ) * Real.sqrt ε) ≤
        3 * (720 * G * L ^ 2 / (μ ^ (5 / 2 : ℝ) * Real.sqrt ε)) := by
      have hfactor : 0 ≤ G * L ^ 2 / (μ ^ (5 / 2 : ℝ) * Real.sqrt ε) := by positivity
      rw [show 8 * G * L ^ 2 / (μ ^ (5 / 2 : ℝ) * Real.sqrt ε) =
            8 * (G * L ^ 2 / (μ ^ (5 / 2 : ℝ) * Real.sqrt ε)) by ring,
        show 3 * (720 * G * L ^ 2 / (μ ^ (5 / 2 : ℝ) * Real.sqrt ε)) =
            2160 * (G * L ^ 2 / (μ ^ (5 / 2 : ℝ) * Real.sqrt ε)) by ring]
      linarith
    have h2_le : (2 : ℝ) ≤ 3 * (864 * L ^ 2 / μ ^ 2) := by
      rw [show 864 * L ^ 2 / μ ^ 2 = 864 * (L ^ 2 / μ ^ 2) by ring]; linarith
    linarith
end StageOneComplexity

/-! ### Intended-domain benchmark witness: `[-1, 1]^d` and ridge regression -/

section BenchmarkWitness
/-- The symmetric closed unit hypercube `[-1, 1]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def unitHypercube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ l, x l ∈ Icc (-1 : ℝ) 1}

/-- Definitional unfolding of `unitHypercube`. -/
theorem unitHypercube_def (d : ℕ) :
    unitHypercube d = {x : EuclideanSpace ℝ (Fin d) | ∀ l, x l ∈ Icc (-1 : ℝ) 1} := rfl

/-- `unitHypercube d` coincides with `Optimization.productSet` of `[-1, 1]`. -/
theorem unitHypercube_eq_productSet (d : ℕ) :
    unitHypercube d = productSet (fun _ : Fin d ↦ Icc (-1 : ℝ) 1) := rfl

@[simp, grind =]
theorem mem_unitHypercube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitHypercube d ↔ ∀ l, x l ∈ Icc (-1 : ℝ) 1 := Iff.rfl

/-- The origin `0` belongs to `unitHypercube d` for every dimension `d`. -/
theorem zero_mem_unitHypercube (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ unitHypercube d :=
  fun _ ↦ ⟨by norm_num, by norm_num⟩

/-- `unitHypercube d` is nonempty for every dimension `d`. -/
theorem nonempty_unitHypercube (d : ℕ) : (unitHypercube d).Nonempty :=
  ⟨0, zero_mem_unitHypercube d⟩

/-- `unitHypercube d` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_unitHypercube (d : ℕ) : IsClosed (unitHypercube d) :=
  isClosed_productSet fun _ ↦ isClosed_Icc

/-- `unitHypercube d` is convex in `EuclideanSpace ℝ (Fin d)`. -/
theorem convex_unitHypercube (d : ℕ) : Convex ℝ (unitHypercube d) :=
  convex_productSet fun _ ↦ convex_Icc (-1 : ℝ) 1

/-- Euclidean norm bound `‖x‖ ≤ √d` for every `x ∈ unitHypercube d`. -/
theorem norm_le_sqrt_of_mem_unitHypercube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitHypercube d) : ‖x‖ ≤ Real.sqrt d := by
  rw [← Real.sqrt_sq (norm_nonneg x)]
  refine Real.sqrt_le_sqrt ?_
  rw [PiLp.norm_sq_eq_of_L2]
  calc ∑ l : Fin d, ‖x l‖ ^ 2
      ≤ ∑ _l : Fin d, (1 : ℝ) := Finset.sum_le_sum fun l _ ↦ by
        rw [Real.norm_eq_abs, sq_abs, sq_le_one_iff_abs_le_one, abs_le]
        exact hx l
    _ = d := by simp

/-- `unitHypercube d` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_unitHypercube (d : ℕ) : IsCompact (unitHypercube d) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d)).of_isClosed_subset
    (isClosed_unitHypercube d) fun x hx ↦ ?_
  simpa [Metric.mem_closedBall, dist_zero_right] using norm_le_sqrt_of_mem_unitHypercube hx

/-- For any positive dimension `0 < d`, `unitHypercube d` contains at least two distinct points. -/
theorem nontrivial_unitHypercube {d : ℕ} (hd : 0 < d) : (unitHypercube d).Nontrivial := by
  let e : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ)
  have he : e ∈ unitHypercube d := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hne : (0 : EuclideanSpace ℝ (Fin d)) ≠ e := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h
    norm_num [e] at h0
  exact ⟨0, zero_mem_unitHypercube d, e, he, hne⟩

section RidgeDef
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Regularized ridge-regression loss `x ↦ (⟪a, x⟫_ℝ - b) ^ 2 + lam * ‖x‖ ^ 2` on a real inner
product space `H`. -/
def ridgeLoss (a : H) (b lam : ℝ) (x : H) : ℝ :=
  (⟪a, x⟫_ℝ - b) ^ 2 + lam * ‖x‖ ^ 2

/-- Definitional unfolding of `ridgeLoss`. -/
theorem ridgeLoss_def (a : H) (b lam : ℝ) (x : H) :
    ridgeLoss a b lam x = (⟪a, x⟫_ℝ - b) ^ 2 + lam * ‖x‖ ^ 2 := rfl
end RidgeDef

section RidgeCalculus
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Exact Fréchet gradient of `ridgeLoss a b lam` at `x : H`. -/
theorem hasGradientAt_ridgeLoss (a : H) (b lam : ℝ) (x : H) :
    HasGradientAt (ridgeLoss a b lam) ((2 * (⟪a, x⟫_ℝ - b)) • a + (2 * lam) • x) x := by
  have hlin : HasGradientAt (fun y : H ↦ ⟪a, y⟫_ℝ - b) a x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (((innerSL ℝ a).hasFDerivAt (x := x)).sub_const b).congr_fderiv ?_
    ext v; simp
  have hsq : HasGradientAt (fun y : H ↦ (⟪a, y⟫_ℝ - b) ^ 2) ((2 * (⟪a, x⟫_ℝ - b)) • a) x := by
    have hd : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * (⟪a, x⟫_ℝ - b)) (⟪a, x⟫_ℝ - b) := by
      simpa using hasDerivAt_pow 2 (⟪a, x⟫_ℝ - b)
    exact HasDerivAt.comp_hasGradientAt
      (f := fun u : ℝ ↦ u ^ 2) (g := fun y : H ↦ ⟪a, y⟫_ℝ - b) hd hlin
  have hreg : HasGradientAt (fun y : H ↦ lam * ‖y‖ ^ 2) ((2 * lam) • x) x :=
    (TauCeti.hasGradientAt_mul_norm_sq_add (2 * lam) 0 x).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp; ring)
  rw [hasGradientAt_iff_hasFDerivAt] at hsq hreg ⊢
  exact (hsq.add hreg).congr_fderiv (map_add _ _ _).symm

/-- Global differentiability of `ridgeLoss a b lam`. -/
theorem differentiable_ridgeLoss (a : H) (b lam : ℝ) : Differentiable ℝ (ridgeLoss a b lam) :=
  fun x ↦ (hasGradientAt_ridgeLoss a b lam x).differentiableAt

/-- Closed-form gradient formula for `ridgeLoss a b lam`. -/
theorem gradient_ridgeLoss (a : H) (b lam : ℝ) (x : H) :
    gradient (ridgeLoss a b lam) x = (2 * (⟪a, x⟫_ℝ - b)) • a + (2 * lam) • x :=
  (hasGradientAt_ridgeLoss a b lam x).gradient

/-- On any convex set `D : Set H`, `ridgeLoss a b lam` is `(2 * lam)`-strongly convex. -/
theorem strongConvexOn_ridgeLoss {D : Set H} (hD : Convex ℝ D) (a : H) (b lam : ℝ) :
    StrongConvexOn D (2 * lam) (ridgeLoss a b lam) := by
  rw [strongConvexOn_iff_inner_gradient_le hD (differentiable_ridgeLoss a b lam)]
  intro x _ y _
  rw [gradient_ridgeLoss, ridgeLoss_def, ridgeLoss_def, inner_add_left, real_inner_smul_left,
    real_inner_smul_left]
  have hnorm : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪y, x - y⟫_ℝ - ‖y‖ ^ 2 := by
    have h := norm_add_sq_real y (x - y); rw [add_sub_cancel] at h; linarith
  have halg : (⟪a, x⟫_ℝ - b) ^ 2 + lam * ‖x‖ ^ 2 -
      (((⟪a, y⟫_ℝ - b) ^ 2 + lam * ‖y‖ ^ 2) +
        (2 * (⟪a, y⟫_ℝ - b) * ⟪a, x - y⟫_ℝ + 2 * lam * ⟪y, x - y⟫_ℝ) +
        2 * lam / 2 * ‖x - y‖ ^ 2) = ⟪a, x - y⟫_ℝ ^ 2 := by
    rw [hnorm, show ⟪a, x - y⟫_ℝ = ⟪a, x⟫_ℝ - ⟪a, y⟫_ℝ from inner_sub_right a x y]; ring
  linarith [sq_nonneg ⟪a, x - y⟫_ℝ]
end RidgeCalculus

/-- Concrete intended-domain non-vacuity witness: on `unitHypercube d`, every regularized
ridge-regression loss `x ↦ (⟪a, x⟫_ℝ - b) ^ 2 + lam * ‖x‖ ^ 2` with `0 < lam` satisfies
`IsContinualComponent` with `μ = 2 * lam`, `L = 2 * ‖a‖ ^ 2 + 2 * lam`, and
`G = 2 * (‖a‖ * √d + |b|) * ‖a‖ + 2 * lam * √d`. -/
theorem isContinualComponent_unitHypercube_ridgeLoss (d : ℕ) (a : EuclideanSpace ℝ (Fin d))
    (b : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    IsContinualComponent (unitHypercube d) (2 * lam) (2 * ‖a‖ ^ 2 + 2 * lam)
      (2 * (‖a‖ * Real.sqrt d + |b|) * ‖a‖ + 2 * lam * Real.sqrt d) (ridgeLoss a b lam) := by
  refine ⟨by positivity, by positivity, by positivity, differentiable_ridgeLoss a b lam,
    strongConvexOn_ridgeLoss (convex_unitHypercube d) a b lam, ?_, ?_⟩
  · intro x _ y _
    rw [gradient_ridgeLoss, gradient_ridgeLoss,
      show ((2 * (⟪a, x⟫_ℝ - b)) • a + (2 * lam) • x) -
          ((2 * (⟪a, y⟫_ℝ - b)) • a + (2 * lam) • y) =
        (2 * ⟪a, x - y⟫_ℝ) • a + (2 * lam) • (x - y) by rw [inner_sub_right]; module]
    calc ‖(2 * ⟪a, x - y⟫_ℝ) • a + (2 * lam) • (x - y)‖
        ≤ ‖(2 * ⟪a, x - y⟫_ℝ) • a‖ + ‖(2 * lam) • (x - y)‖ := norm_add_le _ _
      _ = 2 * |⟪a, x - y⟫_ℝ| * ‖a‖ + 2 * lam * ‖x - y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two,
            Real.norm_of_nonneg (by positivity : 0 ≤ 2 * lam)]
      _ ≤ 2 * (‖a‖ * ‖x - y‖) * ‖a‖ + 2 * lam * ‖x - y‖ := by
          gcongr; exact abs_real_inner_le_norm a (x - y)
      _ = (2 * ‖a‖ ^ 2 + 2 * lam) * ‖x - y‖ := by ring
  · intro x hx
    have hx_norm : ‖x‖ ≤ Real.sqrt d := norm_le_sqrt_of_mem_unitHypercube hx
    rw [gradient_ridgeLoss]
    calc ‖(2 * (⟪a, x⟫_ℝ - b)) • a + (2 * lam) • x‖
        ≤ ‖(2 * (⟪a, x⟫_ℝ - b)) • a‖ + ‖(2 * lam) • x‖ := norm_add_le _ _
      _ = 2 * |⟪a, x⟫_ℝ - b| * ‖a‖ + 2 * lam * ‖x‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two,
            Real.norm_of_nonneg (by positivity : 0 ≤ 2 * lam)]
      _ ≤ 2 * (|⟪a, x⟫_ℝ| + |b|) * ‖a‖ + 2 * lam * Real.sqrt d := by
          gcongr; exact abs_sub _ _
      _ ≤ 2 * (‖a‖ * Real.sqrt d + |b|) * ‖a‖ + 2 * lam * Real.sqrt d := by
          gcongr
          exact (abs_real_inner_le_norm a x).trans
            (mul_le_mul_of_nonneg_left hx_norm (norm_nonneg a))

/-- Multi-stage intended-domain witness: for any bounded ridge-regression dataset
`‖a j‖ ≤ A`, `|b j| ≤ B` (`0 ≤ B`) and `0 < lam`, every stage prefix objective
`prefixObj (fun j ↦ ridgeLoss (a j) (b j) lam) i` (`1 ≤ i ≤ n`) satisfies `IsContinualComponent`
on `unitHypercube d`. -/
theorem isContinualComponent_unitHypercube_prefixObj_ridgeLoss {n d : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) {A B lam : ℝ}
    (hA : ∀ j, ‖a j‖ ≤ A) (hB : ∀ j, |b j| ≤ B) (hB_nn : 0 ≤ B) (hlam : 0 < lam)
    {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    IsContinualComponent (unitHypercube d) (2 * lam) (2 * A ^ 2 + 2 * lam)
      (2 * (A * Real.sqrt d + B) * A + 2 * lam * Real.sqrt d)
      (prefixObj (fun j ↦ ridgeLoss (a j) (b j) lam) i) := by
  refine IsContinualComponent.prefixObj (fun j ↦ ?_) hi hin
  have hcomp := isContinualComponent_unitHypercube_ridgeLoss d (a j) (b j) hlam
  have hA_nn : 0 ≤ A := (norm_nonneg (a j)).trans (hA j)
  have hL_le : 2 * ‖a j‖ ^ 2 + 2 * lam ≤ 2 * A ^ 2 + 2 * lam := by gcongr; exact hA j
  have hG_le : 2 * (‖a j‖ * Real.sqrt d + |b j|) * ‖a j‖ + 2 * lam * Real.sqrt d ≤
      2 * (A * Real.sqrt d + B) * A + 2 * lam * Real.sqrt d := by
    have hinner : ‖a j‖ * Real.sqrt d + |b j| ≤ A * Real.sqrt d + B :=
      add_le_add (mul_le_mul_of_nonneg_right (hA j) (Real.sqrt_nonneg d)) (hB j)
    have hprod : (‖a j‖ * Real.sqrt d + |b j|) * ‖a j‖ ≤ (A * Real.sqrt d + B) * A :=
      mul_le_mul hinner (hA j) (norm_nonneg _) (by positivity)
    linarith
  exact ⟨hcomp.mu_pos, by positivity, by positivity, hcomp.differentiable, hcomp.strongConvexOn,
    fun x hx y hy ↦ (hcomp.norm_gradient_sub_le hx hy).trans
      (mul_le_mul_of_nonneg_right hL_le (norm_nonneg _)),
    fun x hx ↦ (hcomp.norm_gradient_le hx).trans hG_le⟩
end BenchmarkWitness

end Papers.arxiv_2406_04731
