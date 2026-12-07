module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Zozoulenko, Daniel Falkowski, Thomas
   Cass, Lukas Gonon, "Affine-invariant Cubic Newton with Weak Learners", arXiv:2610.33516 (v1),
   https://arxiv.org/abs/2610.33516. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Papers.arxiv_2610_33516.EmpiricalTreeGeometry
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

/-!
# Dyadic Tree Benchmark and Metric-Unit Sphere Projection Law

Dyadic benchmark tree construction, weighted leaf-average characterization, metric-unit sphere
uniform measure, Beta subspace-projection law, and measurable Markov kernel for Section 4.1 and
Appendices F–G of Nikita Zozoulenko, Daniel Falkowski, Thomas Cass, and Lukas Gonon,
*Affine-invariant Cubic Newton with Weak Learners* (`arXiv:2610.33516v1`), in Lean with standard
axioms.

## Main declarations

- **Exact leaf-subspace dimension and dyadic benchmark**: `leafSubspaceEquivFinset`,
  `finrank_leafSubspace_eq_card_image`, `dyadicTree`, `dyadicTree_depth_le`,
  `finrank_leafSubspace_dyadicTree`, `leafSubspace_dyadicTree_eq_top`,
  `empiricalTreeCosine_eq_one_of_le_two_pow`, `dyadicFit`, `dyadicFit_eq_weighted_avg_of_diag`,
  `dyadicSquaredCosine`, `dyadicSquaredCosine_le_empiricalTreeCosine_sq`, and
  `dyadicSquaredCosine_le_weakCosineAngle_sq`.
- **Metric-unit sphere and subspace projection Beta law**: `metricUnitSphere`,
  `uniformMetricSphereMeasure`, `isProbabilityMeasure_uniformMetricSphereMeasure`,
  `hasLaw_empMetricNorm_sq_empMetricProj_uniformMetricSphereMeasure`, and `metricSphereKernel`.

## Source correspondence

Reference: `references.tex` (`arXiv:2610.33516v1`).

- `alg:dyadic-tree-benchmark` — `dyadicTree`, `dyadicTree_depth_le`,
  `finrank_leafSubspace_dyadicTree`, `dyadicFit`, `dyadicFit_eq_weighted_avg_of_diag`,
  `dyadicSquaredCosine`, and `dyadicSquaredCosine_le_empiricalTreeCosine_sq`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

noncomputable section

namespace Papers.arxiv_2610_33516

section DyadicBenchmark

/-- Linear equivalence between `leafSubspace T x` and real-valued functions on the finite set of
distinct leaf paths realized by the sample `x`. -/
def leafSubspaceEquivFinset {n p : ℕ} (T : AxisAlignedTree p) (x : Fin n → Fin p → ℝ) :
    leafSubspace T x ≃ₗ[ℝ] ((Finset.univ.image (fun i : Fin n ↦ T.leafPath (x i))) → ℝ) where
  toFun g path := g.1.ofFun (Finset.mem_image.mp path.2).choose
  invFun c :=
    ⟨⟨fun i ↦ c ⟨T.leafPath (x i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩⟩,
      mem_leafSubspace.mpr fun i j hij ↦ by simp only [hij]⟩
  left_inv g := by
    ext i
    have hi : T.leafPath (x i) ∈ Finset.univ.image (fun j : Fin n ↦ T.leafPath (x j)) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ i)
    exact mem_leafSubspace.mp g.2 _ i (Finset.mem_image.mp hi).choose_spec.2
  right_inv c := by
    ext path; exact congrArg c (Subtype.ext (Finset.mem_image.mp path.2).choose_spec.2)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-- The dimension of `leafSubspace T x` equals the number of distinct leaf paths realized by `x`.
-/
theorem finrank_leafSubspace_eq_card_image {n p : ℕ} (T : AxisAlignedTree p)
    (x : Fin n → Fin p → ℝ) :
    Module.finrank ℝ (leafSubspace T x) =
      (Finset.univ.image (fun i : Fin n ↦ T.leafPath (x i))).card := by
  rw [(leafSubspaceEquivFinset T x).finrank_eq, Module.finrank_pi, Fintype.card_coe]

/-- If `T` separates all sample points `x` into distinct leaves, then `leafSubspace T x = ⊤`. -/
theorem leafSubspace_eq_top_of_injective_leafPath {n p : ℕ} {T : AxisAlignedTree p}
    {x : Fin n → Fin p → ℝ} (hinj : Function.Injective (fun i : Fin n ↦ T.leafPath (x i))) :
    leafSubspace T x = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_leafSubspace_eq_card_image, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_fin, finrank_empiricalVec]

/-- Recursive dyadic bisection helper building an axis-aligned decision tree of depth at most `J`
over sorted first-coordinate values `y`. -/
def dyadicTreeAux {p : ℕ} (hp : 0 < p) :
    (J m : ℕ) → (Fin m → ℝ) → AxisAlignedTree p
  | 0, _, _ => .leaf 0
  | J + 1, m, y =>
      if _ : 2 ≤ m then
        let m₁ := m / 2
        .split ⟨0, hp⟩ ((y ⟨m₁ - 1, by omega⟩ + y ⟨m₁, by omega⟩) / 2)
          (dyadicTreeAux hp J m₁ (fun k ↦ y ⟨k, by omega⟩))
          (dyadicTreeAux hp J (m - m₁) (fun k ↦ y ⟨m₁ + k, by omega⟩))
      else .leaf 0

/-- Base-case reduction of `dyadicTreeAux` at depth `0`. -/
lemma dyadicTreeAux_zero {p : ℕ} (hp : 0 < p) (m : ℕ) (y : Fin m → ℝ) :
    dyadicTreeAux hp 0 m y = .leaf 0 := (rfl)

/-- Recursive unfolding equation for `dyadicTreeAux` at depth `J + 1`. -/
lemma dyadicTreeAux_succ {p : ℕ} (hp : 0 < p) (J m : ℕ) (y : Fin m → ℝ) :
    dyadicTreeAux hp (J + 1) m y =
      if _ : 2 ≤ m then
        let m₁ := m / 2
        .split ⟨0, hp⟩ ((y ⟨m₁ - 1, by omega⟩ + y ⟨m₁, by omega⟩) / 2)
          (dyadicTreeAux hp J m₁ (fun k ↦ y ⟨k, by omega⟩))
          (dyadicTreeAux hp J (m - m₁) (fun k ↦ y ⟨m₁ + k, by omega⟩))
      else .leaf 0 := (rfl)

private lemma dyadicTreeAux_depth_le {p : ℕ} (hp : 0 < p) :
    ∀ (J m : ℕ) (y : Fin m → ℝ), (dyadicTreeAux hp J m y).depth ≤ J
  | 0, _, _ => by simp [dyadicTreeAux]
  | J + 1, m, y => by
      dsimp only [dyadicTreeAux]; split_ifs with hm
      · simp only [AxisAlignedTree.depth_split]
        have := dyadicTreeAux_depth_le hp J (m / 2) (fun k ↦ y ⟨k, by omega⟩)
        have := dyadicTreeAux_depth_le hp J (m - m / 2) (fun k ↦ y ⟨m / 2 + k, by omega⟩); omega
      · simp

private lemma card_image_leafPath_dyadicTreeAux {p : ℕ} (hp : 0 < p) :
    ∀ (J m : ℕ) (y : Fin m → ℝ), StrictMono y →
      ∀ (z : Fin m → Fin p → ℝ), (∀ k : Fin m, z k ⟨0, hp⟩ = y k) →
        (Finset.univ.image (fun k : Fin m ↦ (dyadicTreeAux hp J m y).leafPath (z k))).card =
          min (2 ^ J) m
  | 0, m, y, _, z, _ => by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [dyadicTreeAux]
      · have himg :
            Finset.univ.image (fun k : Fin m ↦ (dyadicTreeAux hp 0 m y).leafPath (z k)) = {[]} := by
          ext path; simp only [dyadicTreeAux, AxisAlignedTree.leafPath_leaf, Finset.mem_image,
            Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨⟨0, hm⟩, h.symm⟩⟩
        rw [himg, Finset.card_singleton]; omega
  | J + 1, m, y, hy, z, hz => by
      dsimp only [dyadicTreeAux]; split_ifs with hm
      · set m₁ := m / 2
        let yL : Fin m₁ → ℝ := fun k ↦ y ⟨k, by omega⟩
        let yR : Fin (m - m₁) → ℝ := fun k ↦ y ⟨m₁ + k, by omega⟩
        let thresh := (y ⟨m₁ - 1, by omega⟩ + y ⟨m₁, by omega⟩) / 2
        let TL := dyadicTreeAux hp J m₁ yL; let TR := dyadicTreeAux hp J (m - m₁) yR
        have hlt_mid : y ⟨m₁ - 1, by omega⟩ < y ⟨m₁, by omega⟩ :=
          hy (Fin.lt_def.mpr (by dsimp only; omega))
        have hyL : StrictMono yL := fun a b hab ↦ hy (Fin.lt_def.mpr hab)
        have hyR : StrictMono yR := fun a b hab ↦
          hy (Fin.lt_def.mpr (by dsimp only; have := Fin.lt_def.mp hab; omega))
        let zL : Fin m₁ → Fin p → ℝ := fun k ↦ z ⟨k, by omega⟩
        let zR : Fin (m - m₁) → Fin p → ℝ := fun k ↦ z ⟨m₁ + k, by omega⟩
        let f : Fin m → List Bool := fun k ↦
          (AxisAlignedTree.split ⟨0, hp⟩ thresh TL TR).leafPath (z k)
        have hfL : ∀ k : Fin m₁, f ⟨k, by omega⟩ = false :: TL.leafPath (zL k) := fun k ↦ by
          have hle : z ⟨k, by omega⟩ ⟨0, hp⟩ ≤ thresh := by
            rw [hz ⟨k, by omega⟩]
            have := hy.monotone (Fin.le_def.mpr (by dsimp only; omega) :
              (⟨k, by omega⟩ : Fin m) ≤ ⟨m₁ - 1, by omega⟩)
            dsimp only [thresh]; linarith
          simp only [f, AxisAlignedTree.leafPath_split, hle, ↓reduceIte, zL]
        have hfR : ∀ k : Fin (m - m₁), f ⟨m₁ + k, by omega⟩ = true :: TR.leafPath (zR k) :=
          fun k ↦ by
            have hgt : ¬ z ⟨m₁ + k, by omega⟩ ⟨0, hp⟩ ≤ thresh := by
              rw [hz ⟨m₁ + k, by omega⟩]
              have := hy.monotone (Fin.le_def.mpr (by dsimp only; omega) :
                (⟨m₁, by omega⟩ : Fin m) ≤ ⟨m₁ + k, by omega⟩)
              dsimp only [thresh]; linarith
            simp only [f, AxisAlignedTree.leafPath_split, hgt, ↓reduceIte, zR]
        have himg_eq : Finset.univ.image f =
            (Finset.univ.image (fun k : Fin m₁ ↦ TL.leafPath (zL k))).image (false :: ·) ∪
            (Finset.univ.image (fun k : Fin (m - m₁) ↦ TR.leafPath (zR k))).image (true :: ·) := by
          ext path; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union]
          constructor
          · rintro ⟨k, rfl⟩
            by_cases hk : (k : ℕ) < m₁
            · exact Or.inl ⟨TL.leafPath (zL ⟨k, hk⟩), ⟨⟨k, hk⟩, rfl⟩, (hfL ⟨k, hk⟩).symm⟩
            · refine Or.inr ⟨TR.leafPath (zR ⟨k - m₁, by omega⟩), ⟨⟨k - m₁, by omega⟩, rfl⟩, ?_⟩
              have hidx : (⟨m₁ + (k - m₁), by omega⟩ : Fin m) = k := by ext; dsimp only; omega
              rw [← hfR ⟨k - m₁, by omega⟩, hidx]
          · rintro (⟨_, ⟨k, rfl⟩, rfl⟩ | ⟨_, ⟨k, rfl⟩, rfl⟩)
            · exact ⟨⟨k, by omega⟩, hfL k⟩
            · exact ⟨⟨m₁ + k, by omega⟩, hfR k⟩
        have hdisj : Disjoint
            ((Finset.univ.image (fun k : Fin m₁ ↦ TL.leafPath (zL k))).image (false :: ·))
            ((Finset.univ.image (fun k : Fin (m - m₁) ↦ TR.leafPath (zR k))).image (true :: ·))
            := by
          rw [Finset.disjoint_left]; intro p hp1 hp2
          rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hp2 with ⟨_, _, h⟩; cases h
        rw [himg_eq, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2),
          Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2),
          card_image_leafPath_dyadicTreeAux hp J m₁ yL hyL zL (fun k ↦ hz ⟨k, by omega⟩),
          card_image_leafPath_dyadicTreeAux hp J (m - m₁) yR hyR zR (fun k ↦ hz ⟨m₁ + k, by omega⟩),
          pow_succ']; omega
      · by_cases hm0 : m = 0
        · subst hm0; simp
        · have hm1 : m = 1 := by omega
          subst hm1
          have himg : Finset.univ.image
              (fun k : Fin 1 ↦ (AxisAlignedTree.leaf 0).leafPath (z k)) = {[]} := by
            ext path; simp only [AxisAlignedTree.leafPath_leaf, Finset.mem_image, Finset.mem_univ,
              true_and, Finset.mem_singleton]
            exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩
          rw [himg, Finset.card_singleton]; have : 1 ≤ 2 ^ (J + 1) := Nat.one_le_two_pow; omega

/-- Constructive depth-`J` dyadic axis-aligned decision tree obtained by sorting the sample
points `x` along the first coordinate and recursively bisecting consecutive blocks as evenly as
possible. -/
@[expose] def dyadicTree {n p : ℕ} (hp : 0 < p) (x : Fin n → Fin p → ℝ) (J : ℕ) :
    AxisAlignedTree p :=
  let σ := Tuple.sort (fun i : Fin n ↦ x i ⟨0, hp⟩)
  dyadicTreeAux hp J n (fun k ↦ x (σ k) ⟨0, hp⟩)

/-- The constructive dyadic tree `dyadicTree hp x J` has depth at most `J`. -/
theorem dyadicTree_depth_le {n p : ℕ} (hp : 0 < p) (x : Fin n → Fin p → ℝ) (J : ℕ) :
    (dyadicTree hp x J).depth ≤ J := dyadicTreeAux_depth_le hp J n _

/-- When the first coordinates of `x` are pairwise distinct, the leaf subspace of
`dyadicTree hp x J` has exact dimension `min (2 ^ J) n`. -/
theorem finrank_leafSubspace_dyadicTree {n p : ℕ} (hp : 0 < p) {x : Fin n → Fin p → ℝ}
    (hx : Function.Injective (fun i : Fin n ↦ x i ⟨0, hp⟩)) (J : ℕ) :
    Module.finrank ℝ (leafSubspace (dyadicTree hp x J) x) = min (2 ^ J) n := by
  let f : Fin n → ℝ := fun i ↦ x i ⟨0, hp⟩; let σ : Equiv.Perm (Fin n) := Tuple.sort f
  have hy : StrictMono (f ∘ σ) :=
    (Tuple.monotone_sort f).strictMono_of_injective (hx.comp σ.injective)
  have himg : Finset.univ.image (fun i : Fin n ↦ (dyadicTree hp x J).leafPath (x i)) =
      Finset.univ.image (fun k : Fin n ↦ (dyadicTree hp x J).leafPath (x (σ k))) := by
    ext path; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by simpa using hi⟩, fun ⟨k, hk⟩ ↦ ⟨σ k, hk⟩⟩
  rw [finrank_leafSubspace_eq_card_image, himg]
  exact card_image_leafPath_dyadicTreeAux hp J n (f ∘ σ) hy (fun k ↦ x (σ k)) (fun _ ↦ rfl)

/-- When `2 ^ J < n` and the first coordinates of `x` are pairwise distinct, the leaf subspace of
`dyadicTree hp x J` has dimension `2 ^ J`. -/
theorem finrank_leafSubspace_dyadicTree_of_two_pow_lt {n p J : ℕ} (hp : 0 < p)
    {x : Fin n → Fin p → ℝ} (hx : Function.Injective (fun i : Fin n ↦ x i ⟨0, hp⟩))
    (hJ : 2 ^ J < n) : Module.finrank ℝ (leafSubspace (dyadicTree hp x J) x) = 2 ^ J := by
  rw [finrank_leafSubspace_dyadicTree hp hx J]; exact Nat.min_eq_left hJ.le

/-- When `n ≤ 2 ^ J` and the first coordinates of `x` are pairwise distinct, the leaf subspace of
`dyadicTree hp x J` is the entire space `⊤`. -/
theorem leafSubspace_dyadicTree_eq_top {n p J : ℕ} (hp : 0 < p) {x : Fin n → Fin p → ℝ}
    (hx : Function.Injective (fun i : Fin n ↦ x i ⟨0, hp⟩)) (hJ : n ≤ 2 ^ J) :
    leafSubspace (dyadicTree hp x J) x = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_leafSubspace_dyadicTree hp hx J, Nat.min_eq_right hJ, finrank_empiricalVec]

/-- Sharp exact cosine attainment: when `n ≤ 2 ^ J` and the first coordinates of `x` are pairwise
distinct, `empiricalTreeCosine J x f A = 1` for every strictly positive `A` and nonzero `f`. -/
theorem empiricalTreeCosine_eq_one_of_le_two_pow {n p J : ℕ} (hp : 0 < p)
    {x : Fin n → Fin p → ℝ} (hx : Function.Injective (fun i : Fin n ↦ x i ⟨0, hp⟩))
    (hJ : n ≤ 2 ^ J) {f : EmpiricalVec n} {A : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hA : IsStrictlyPositive A) (hf : f ≠ 0) : empiricalTreeCosine J x f A = 1 := by
  refine le_antisymm (empiricalTreeCosine_le_one hA hf) ?_
  have hnf : 0 < empMetricNorm A f := (empMetricNorm_pos_iff hA).mpr hf
  have hf_mem : f ∈ treeClass J x \ {0} := by
    refine ⟨?_, hf⟩; rw [mem_treeClass_iff_exists_leafSubspace]
    refine ⟨dyadicTree hp x J, dyadicTree_depth_le hp x J, ?_⟩
    rw [leafSubspace_dyadicTree_eq_top hp hx hJ]; trivial
  have hbdd : BddAbove
      ((fun g ↦ empMetricInner A f g / (empMetricNorm A f * empMetricNorm A g)) ''
        (treeClass J x \ {0})) := by
    refine ⟨1, ?_⟩; rintro _ ⟨g, ⟨_, hg0⟩, rfl⟩
    exact div_le_one_of_le₀ (empMetricInner_le hA f g)
      (mul_pos hnf ((empMetricNorm_pos_iff hA).mpr hg0)).le
  rw [empiricalTreeCosine_def]; refine (le_of_eq ?_).trans (le_csSup hbdd ⟨f, hf_mem, rfl⟩)
  dsimp only; rw [← empMetricNorm_sq hA f, pow_two, div_self (mul_pos hnf hnf).ne']

/-- Dyadic constructive tree fit $g_J^{\mathrm{dyad}}$: the `H`-orthogonal projection of `t` onto
the leaf subspace of `dyadicTree hp x J`. -/
def dyadicFit {n p : ℕ} (hp : 0 < p) (H : EmpiricalVec n →L[ℝ] EmpiricalVec n)
    (x : Fin n → Fin p → ℝ) (t : EmpiricalVec n) (J : ℕ) : EmpiricalVec n :=
  empMetricProj H (leafSubspace (dyadicTree hp x J) x) t

/-- Unfolding lemma for `dyadicFit`. -/
theorem dyadicFit_def {n p : ℕ} (hp : 0 < p) (H : EmpiricalVec n →L[ℝ] EmpiricalVec n)
    (x : Fin n → Fin p → ℝ) (t : EmpiricalVec n) (J : ℕ) :
    dyadicFit hp H x t J = empMetricProj H (leafSubspace (dyadicTree hp x J) x) t := (rfl)

/-- `dyadicFit hp H x t J` lies in the leaf subspace of `dyadicTree hp x J`. -/
theorem mem_dyadicFit_leafSubspace {n p : ℕ} (hp : 0 < p)
    {H : EmpiricalVec n →L[ℝ] EmpiricalVec n} (hH : IsStrictlyPositive H)
    (x : Fin n → Fin p → ℝ) (t : EmpiricalVec n) (J : ℕ) :
    dyadicFit hp H x t J ∈ leafSubspace (dyadicTree hp x J) x := mem_empMetricProj hH _ t

/-- On a diagonal metric operator `(H u)_i = a_i u_i` with `a_i > 0`, the dyadic fit
`dyadicFit hp H x t J` evaluates on every sample point `i` to the `a`-weighted leaf average
`(∑_{k ∈ B} a_k t_k) / (∑_{k ∈ B} a_k)` over its leaf block `B`. -/
theorem dyadicFit_eq_weighted_avg_of_diag {n p : ℕ} (hp : 0 < p)
    {H : EmpiricalVec n →L[ℝ] EmpiricalVec n} (hH : IsStrictlyPositive H)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (hdiag : ∀ (u : EmpiricalVec n) (i : Fin n), (H u).ofFun i = a i * u.ofFun i)
    (x : Fin n → Fin p → ℝ) (t : EmpiricalVec n) (J : ℕ) (i : Fin n) :
    (dyadicFit hp H x t J).ofFun i =
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦
          (dyadicTree hp x J).leafPath (x k) = (dyadicTree hp x J).leafPath (x i)),
        a k * t.ofFun k) /
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦
          (dyadicTree hp x J).leafPath (x k) = (dyadicTree hp x J).leafPath (x i)), a k) := by
  classical
  let T := dyadicTree hp x J
  let B : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ T.leafPath (x k) = T.leafPath (x i))
  let indB : EmpiricalVec n := ⟨fun k ↦ if k ∈ B then 1 else 0⟩
  have hindB : indB ∈ leafSubspace T x := by
    rw [mem_leafSubspace]; intro k₁ k₂ hk; dsimp only [indB, B]
    have hiff : T.leafPath (x k₁) = T.leafPath (x i) ↔ T.leafPath (x k₂) = T.leafPath (x i) := by
      rw [hk]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff]
  have horth := empMetricInner_empMetricProj_eq hH (leafSubspace T x) t hindB
  have hconst : ∀ k ∈ B, (dyadicFit hp H x t J).ofFun k = (dyadicFit hp H x t J).ofFun i :=
    fun k hk ↦ mem_leafSubspace.mp (mem_dyadicFit_leafSubspace hp hH x t J) k i
      (Finset.mem_filter.mp hk).2
  have hfilt : Finset.univ.filter (fun k : Fin n ↦ k ∈ B) = B := by ext k; simp
  have hinner_lhs : empMetricInner H (dyadicFit hp H x t J) indB =
      (n : ℝ)⁻¹ * ((dyadicFit hp H x t J).ofFun i * ∑ k ∈ B, a k) := by
    rw [empMetricInner_def, inner_eq]; congr 1
    simp_rw [hdiag, indB, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, hfilt, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [hconst k hk]
  have hinner_rhs : empMetricInner H t indB = (n : ℝ)⁻¹ * ∑ k ∈ B, a k * t.ofFun k := by
    rw [empMetricInner_def, inner_eq]; congr 1
    simp_rw [hdiag, indB, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, hfilt]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hden_pos : 0 < ∑ k ∈ B, a k :=
    Finset.sum_pos (fun k _ ↦ ha k) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  rw [← dyadicFit_def, hinner_lhs, hinner_rhs] at horth
  exact (eq_div_iff hden_pos.ne').mpr
    (mul_left_cancel₀ (inv_ne_zero (Nat.cast_pos.mpr (Fin.pos i)).ne') horth)

/-- Squared cosine $(\theta_J^{\mathrm{dyad}})^2$ of the dyadic constructive tree fit
`dyadicFit hp H x t J`, equal to `0` when the fit vanishes. -/
def dyadicSquaredCosine {n p : ℕ} (hp : 0 < p) (H : EmpiricalVec n →L[ℝ] EmpiricalVec n)
    (x : Fin n → Fin p → ℝ) (t : EmpiricalVec n) (J : ℕ) : ℝ :=
  empMetricInner H t (dyadicFit hp H x t J) ^ 2 /
    (empMetricNorm H t ^ 2 * empMetricNorm H (dyadicFit hp H x t J) ^ 2)

/-- Unfolding lemma for `dyadicSquaredCosine`. -/
theorem dyadicSquaredCosine_def {n p : ℕ} (hp : 0 < p)
    (H : EmpiricalVec n →L[ℝ] EmpiricalVec n) (x : Fin n → Fin p → ℝ)
    (t : EmpiricalVec n) (J : ℕ) :
    dyadicSquaredCosine hp H x t J =
      empMetricInner H t (dyadicFit hp H x t J) ^ 2 /
        (empMetricNorm H t ^ 2 * empMetricNorm H (dyadicFit hp H x t J) ^ 2) := (rfl)

/-- Projection-norm ratio formula for `dyadicSquaredCosine` when `H` is strictly positive. -/
theorem dyadicSquaredCosine_eq_norm_sq_div {n p : ℕ} (hp : 0 < p)
    {H : EmpiricalVec n →L[ℝ] EmpiricalVec n} (hH : IsStrictlyPositive H)
    (x : Fin n → Fin p → ℝ) (t : EmpiricalVec n) (J : ℕ) :
    dyadicSquaredCosine hp H x t J =
      empMetricNorm H (dyadicFit hp H x t J) ^ 2 / empMetricNorm H t ^ 2 := by
  rw [dyadicSquaredCosine_def]; set g := dyadicFit hp H x t J
  by_cases hg : g = 0
  · simp [hg, empMetricInner_def]
  · have hng : 0 < empMetricNorm H g := (empMetricNorm_pos_iff hH).mpr hg
    have hinner : empMetricInner H t g = empMetricNorm H g ^ 2 := by
      rw [← empMetricInner_empMetricProj_eq hH _ t (mem_dyadicFit_leafSubspace hp hH x t J),
        ← dyadicFit_def, ← empMetricNorm_sq hH g]
    rw [hinner]; field_simp [hng.ne']

/-- Nonnegativity of `dyadicSquaredCosine`. -/
theorem dyadicSquaredCosine_nonneg {n p : ℕ} (hp : 0 < p)
    (H : EmpiricalVec n →L[ℝ] EmpiricalVec n) (x : Fin n → Fin p → ℝ)
    (t : EmpiricalVec n) (J : ℕ) : 0 ≤ dyadicSquaredCosine hp H x t J := by
  rw [dyadicSquaredCosine_def]; positivity

/-- Upper bound `dyadicSquaredCosine hp H x t J ≤ 1` for strictly positive `H`. -/
theorem dyadicSquaredCosine_le_one {n p : ℕ} (hp : 0 < p)
    {H : EmpiricalVec n →L[ℝ] EmpiricalVec n} (hH : IsStrictlyPositive H)
    (x : Fin n → Fin p → ℝ) (t : EmpiricalVec n) (J : ℕ) :
    dyadicSquaredCosine hp H x t J ≤ 1 := by
  rw [dyadicSquaredCosine_eq_norm_sq_div hp hH]
  by_cases ht : t = 0
  · simp [ht]
  · exact (div_le_one (sq_pos_of_pos ((empMetricNorm_pos_iff hH).mpr ht))).mpr
      (pow_le_pow_left₀ (empMetricNorm_nonneg H _) (empMetricNorm_empMetricProj_le hH _ t) 2)

/-- The dyadic constructive squared cosine lower-bounds the optimal depth-`J` tree cosine
squared `empiricalTreeCosine J x t H ^ 2`. -/
theorem dyadicSquaredCosine_le_empiricalTreeCosine_sq {n p : ℕ} (hp : 0 < p)
    {H : EmpiricalVec n →L[ℝ] EmpiricalVec n} (hH : IsStrictlyPositive H)
    (x : Fin n → Fin p → ℝ) (t : EmpiricalVec n) (J : ℕ) :
    dyadicSquaredCosine hp H x t J ≤ empiricalTreeCosine J x t H ^ 2 := by
  by_cases ht : t = 0
  · subst ht; rw [dyadicSquaredCosine_eq_norm_sq_div hp hH]
    simp only [empMetricNorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      div_zero]; exact sq_nonneg _
  · rw [dyadicSquaredCosine_eq_norm_sq_div hp hH, ← div_pow]
    refine pow_le_pow_left₀ (div_nonneg (empMetricNorm_nonneg H _) (empMetricNorm_nonneg H _)) ?_ 2
    obtain ⟨B, hB⟩ := TreeTemplate.exists_template_leafSubspace_eq x (dyadicTree hp x J)
      (dyadicTree_depth_le hp x J)
    rw [empiricalTreeCosine_eq_sup_proj hH ht, dyadicFit_def]
    have hproj : empMetricProj H (leafSubspace (dyadicTree hp x J) x) t =
        empMetricProj H (leafSubspace (B.toTree x) x) t := by rw [hB]
    rw [hproj]
    exact Finset.le_sup' (fun B' : TreeTemplate n p J ↦
      empMetricNorm H (empMetricProj H (leafSubspace (B'.toTree x) x) t) / empMetricNorm H t)
      (Finset.mem_univ B)

/-- The dyadic constructive squared cosine at target `exactNewtonStep H g` lower-bounds
`weakCosineAngle H (treeClass J x) g ^ 2`. -/
theorem dyadicSquaredCosine_le_weakCosineAngle_sq {n p : ℕ} (hp : 0 < p)
    {H : EmpiricalVec n →L[ℝ] EmpiricalVec n} (hH : IsStrictlyPositive H)
    (x : Fin n → Fin p → ℝ) (g : EmpiricalVec n) (J : ℕ) :
    dyadicSquaredCosine hp H x (exactNewtonStep H g) J ≤
      weakCosineAngle H (treeClass J x) g ^ 2 := by
  rw [weakCosineAngle_treeClass_eq_empiricalTreeCosine hH g]
  exact dyadicSquaredCosine_le_empiricalTreeCosine_sq hp hH x (exactNewtonStep H g) J

private lemma empMetricProj_top_eq_self {n : ℕ} {H : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hH : IsStrictlyPositive H) (t : EmpiricalVec n) : empMetricProj H ⊤ t = t := by
  have horth := empMetricInner_sub_empMetricProj_eq_zero hH ⊤ t
    (v := t - empMetricProj H ⊤ t) Submodule.mem_top
  have hsub0 : t - empMetricProj H ⊤ t = 0 := by
    by_contra hne
    exact ((empMetricNorm_pos_iff hH).mpr hne).ne'
      (by rw [empMetricNorm_def, horth, Real.sqrt_zero])
  exact (sub_eq_zero.mp hsub0).symm

/-- When `n ≤ 2 ^ J` and the first coordinates of `x` are pairwise distinct, `dyadicSquaredCosine`
equals `1` for every nonzero `t`. -/
theorem dyadicSquaredCosine_eq_one_of_le_two_pow {n p J : ℕ} (hp : 0 < p)
    {H : EmpiricalVec n →L[ℝ] EmpiricalVec n} (hH : IsStrictlyPositive H)
    {x : Fin n → Fin p → ℝ} (hx : Function.Injective (fun i : Fin n ↦ x i ⟨0, hp⟩))
    (hJ : n ≤ 2 ^ J) {t : EmpiricalVec n} (ht : t ≠ 0) :
    dyadicSquaredCosine hp H x t J = 1 := by
  rw [dyadicSquaredCosine_eq_norm_sq_div hp hH, dyadicFit_def,
    leafSubspace_dyadicTree_eq_top hp hx hJ, empMetricProj_top_eq_self hH t,
    div_self (sq_pos_of_pos ((empMetricNorm_pos_iff hH).mpr ht)).ne']

end DyadicBenchmark

section MetricSphereLaw

/-- Applying `CFC.sqrt H` to `(H ^ (-1/2)) y` recovers `y` when `H` is strictly positive. -/
lemma sqrt_rpow_neg_half_apply {n : ℕ} {H : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hH : IsStrictlyPositive H) (y : EmpiricalVec n) :
    CFC.sqrt H ((H ^ (-(1 / 2 : ℝ))) y) = y := by
  have hmul : CFC.sqrt H * H ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [CFC.sqrt_eq_rpow, CFC.rpow_mul_rpow_neg (1 / 2) hH]
  exact congrFun (congrArg DFunLike.coe hmul) y

/-- Applying `(H ^ (-1/2))` to `CFC.sqrt H y` recovers `y` when `H` is strictly positive. -/
lemma rpow_neg_half_sqrt_apply {n : ℕ} {H : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hH : IsStrictlyPositive H) (y : EmpiricalVec n) :
    (H ^ (-(1 / 2 : ℝ))) (CFC.sqrt H y) = y := by
  have hmul : H ^ (-(1 / 2 : ℝ)) * CFC.sqrt H = 1 := by
    rw [CFC.sqrt_eq_rpow, CFC.rpow_neg_mul_rpow (1 / 2) hH]
  exact congrFun (congrArg DFunLike.coe hmul) y

/-- Orthogonal projection onto a submodule `V` of `EmpiricalVec n` with respect to the unweighted
Euclidean inner product. -/
@[expose] def projSubspace {n : ℕ} (V : Submodule ℝ (EmpiricalVec n)) (y : EmpiricalVec n) :
    EmpiricalVec n := V.starProjection y

/-- Unfolding lemma for `projSubspace`. -/
lemma projSubspace_def {n : ℕ} (V : Submodule ℝ (EmpiricalVec n)) (y : EmpiricalVec n) :
    projSubspace V y = V.starProjection y := (rfl)

/-- Congruence lemma for `projSubspace` under submodule equality. -/
lemma projSubspace_congr {n : ℕ} {V₁ V₂ : Submodule ℝ (EmpiricalVec n)} (hV : V₁ = V₂)
    (y : EmpiricalVec n) : projSubspace V₁ y = projSubspace V₂ y := by subst hV; rfl

private lemma starProjection_congr_euc {n : ℕ} {W₁ W₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hW : W₁ = W₂) (y : EuclideanSpace ℝ (Fin n)) :
    W₁.starProjection y = W₂.starProjection y := by subst hW; rfl

private lemma nontrivial_empiricalVec_of_pos {n : ℕ} (hn : 0 < n) : Nontrivial (EmpiricalVec n) :=
  ⟨⟨⟨fun _ ↦ 1⟩, 0, fun h ↦ by
    have h0 := congrFun (congrArg EmpiricalVec.ofFun h) ⟨0, hn⟩; simp at h0⟩⟩

private lemma nontrivial_euclideanSpace_of_pos {n : ℕ} (hn : 0 < n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, fun h ↦ by
    simpa using congrFun (congrArg WithLp.ofLp h) ⟨0, hn⟩⟩⟩

/-- The identity operator on `EmpiricalVec n` is strictly positive whenever `0 < n`. -/
theorem isStrictlyPositive_one_emp {n : ℕ} (hn : 0 < n) :
    IsStrictlyPositive (1 : EmpiricalVec n →L[ℝ] EmpiricalVec n) := by
  let _ := nontrivial_empiricalVec_of_pos hn; exact isStrictlyPositive_one

/-- The `H`-unit sphere $S_H(\mathcal{H}_X) = \{f \in \mathcal{H}_X : \|f\|_H = 1\}$. -/
def metricUnitSphere {n : ℕ} (H : EmpiricalVec n →L[ℝ] EmpiricalVec n) : Set (EmpiricalVec n) :=
  {f : EmpiricalVec n | empMetricNorm H f = 1}

/-- Unfolding lemma for `metricUnitSphere`. -/
theorem metricUnitSphere_def {n : ℕ} (H : EmpiricalVec n →L[ℝ] EmpiricalVec n) :
    metricUnitSphere H = {f : EmpiricalVec n | empMetricNorm H f = 1} := (rfl)

/-- Membership characterization for `metricUnitSphere`. -/
@[simp]
theorem mem_metricUnitSphere_iff {n : ℕ} {H : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    {f : EmpiricalVec n} : f ∈ metricUnitSphere H ↔ empMetricNorm H f = 1 := Iff.rfl

/-- Pullback map from the Euclidean unit sphere in `EuclideanSpace ℝ (Fin n)` to `EmpiricalVec n`
sending `y` to `(H ^ (-1/2)) ((toEuclidean n).symm y.1)`. -/
def sphereToMetricUnitSphere {n : ℕ} (H : EmpiricalVec n →L[ℝ] EmpiricalVec n)
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : EmpiricalVec n :=
  (H ^ (-(1 / 2 : ℝ))) ((toEuclidean n).symm y.1)

/-- Unfolding lemma for `sphereToMetricUnitSphere`. -/
theorem sphereToMetricUnitSphere_def {n : ℕ} (H : EmpiricalVec n →L[ℝ] EmpiricalVec n)
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphereToMetricUnitSphere H y = (H ^ (-(1 / 2 : ℝ))) ((toEuclidean n).symm y.1) := (rfl)

/-- Measurability of `sphereToMetricUnitSphere H`. -/
@[fun_prop]
theorem measurable_sphereToMetricUnitSphere {n : ℕ}
    (H : EmpiricalVec n →L[ℝ] EmpiricalVec n) : Measurable (sphereToMetricUnitSphere H) :=
  ((H ^ (-(1 / 2 : ℝ))).continuous.comp
    ((toEuclidean n).symm.continuous.comp continuous_subtype_val)).measurable

/-- For strictly positive `H`, `sphereToMetricUnitSphere H` maps into `metricUnitSphere H`. -/
theorem sphereToMetricUnitSphere_mem {n : ℕ} {H : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hH : IsStrictlyPositive H) (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphereToMetricUnitSphere H y ∈ metricUnitSphere H := by
  rw [mem_metricUnitSphere_iff, empMetricNorm_eq_norm_sqrt hH, sphereToMetricUnitSphere_def,
    sqrt_rpow_neg_half_apply hH, LinearIsometryEquiv.norm_map]
  exact norm_eq_of_mem_sphere y

/-- Uniform probability measure on the `H`-unit sphere `metricUnitSphere H` for strictly positive
`H`, and `0` when `H` is not strictly positive. -/
def uniformMetricSphereMeasure {n : ℕ} (H : EmpiricalVec n →L[ℝ] EmpiricalVec n) :
    Measure (EmpiricalVec n) := by
  classical
  exact if IsStrictlyPositive H then
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
      (sphereToMetricUnitSphere H)
  else 0

/-- Simplification of `uniformMetricSphereMeasure H` when `H` is strictly positive. -/
theorem uniformMetricSphereMeasure_of_isStrictlyPositive {n : ℕ}
    {H : EmpiricalVec n →L[ℝ] EmpiricalVec n} (hH : IsStrictlyPositive H) :
    uniformMetricSphereMeasure H =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
        (sphereToMetricUnitSphere H) := by
  dsimp [uniformMetricSphereMeasure]; split_ifs with h
  · rfl
  · exact absurd hH h

/-- Simplification of `uniformMetricSphereMeasure H` when `H` is not strictly positive. -/
theorem uniformMetricSphereMeasure_of_not_isStrictlyPositive {n : ℕ}
    {H : EmpiricalVec n →L[ℝ] EmpiricalVec n} (hH : ¬ IsStrictlyPositive H) :
    uniformMetricSphereMeasure H = 0 := by
  dsimp [uniformMetricSphereMeasure]; split_ifs with h
  · exact absurd h hH
  · rfl

/-- `uniformMetricSphereMeasure H` is a probability measure whenever `0 < n` and `H` is strictly
positive. -/
theorem isProbabilityMeasure_uniformMetricSphereMeasure {n : ℕ} (hn : 0 < n)
    {H : EmpiricalVec n →L[ℝ] EmpiricalVec n} (hH : IsStrictlyPositive H) :
    IsProbabilityMeasure (uniformMetricSphereMeasure H) := by
  let _ := nontrivial_euclideanSpace_of_pos hn
  rw [uniformMetricSphereMeasure_of_isStrictlyPositive hH]; infer_instance

/-- `uniformMetricSphereMeasure H` is a finite measure for every operator `H`. -/
theorem isFiniteMeasure_uniformMetricSphereMeasure {n : ℕ}
    (H : EmpiricalVec n →L[ℝ] EmpiricalVec n) :
    IsFiniteMeasure (uniformMetricSphereMeasure H) := by
  by_cases hH : IsStrictlyPositive H
  · rw [uniformMetricSphereMeasure_of_isStrictlyPositive hH]; infer_instance
  · rw [uniformMetricSphereMeasure_of_not_isStrictlyPositive hH]; infer_instance

/-- Continuity of `empMetricNorm H` on `EmpiricalVec n`. -/
lemma continuous_empMetricNorm {n : ℕ} (H : EmpiricalVec n →L[ℝ] EmpiricalVec n) :
    Continuous (empMetricNorm H) := by
  have heq : empMetricNorm H = fun u ↦ √(inner ℝ u (H u)) := by
    ext u; rw [empMetricNorm_def, empMetricInner_def]
  rw [heq]; exact Real.continuous_sqrt.comp (continuous_id.inner H.continuous)

/-- Borel measurability of `metricUnitSphere H`. -/
theorem measurableSet_metricUnitSphere {n : ℕ}
    (H : EmpiricalVec n →L[ℝ] EmpiricalVec n) : MeasurableSet (metricUnitSphere H) :=
  (isClosed_eq (continuous_empMetricNorm H) continuous_const).measurableSet

/-- A point drawn from `uniformMetricSphereMeasure H` lies on `metricUnitSphere H` almost surely.
-/
theorem ae_mem_metricUnitSphere {n : ℕ} (H : EmpiricalVec n →L[ℝ] EmpiricalVec n) :
    ∀ᵐ u ∂uniformMetricSphereMeasure H, u ∈ metricUnitSphere H := by
  by_cases hH : IsStrictlyPositive H
  · rw [uniformMetricSphereMeasure_of_isStrictlyPositive hH,
      ae_map_iff (p := (· ∈ metricUnitSphere H))
        (measurable_sphereToMetricUnitSphere H).aemeasurable
        (measurableSet_metricUnitSphere H)]
    exact Filter.Eventually.of_forall (sphereToMetricUnitSphere_mem hH)
  · rw [uniformMetricSphereMeasure_of_not_isStrictlyPositive hH]; simp

/-- A point drawn from `uniformMetricSphereMeasure H` is nonzero almost surely. -/
theorem ae_ne_zero_uniformMetricSphereMeasure {n : ℕ}
    (H : EmpiricalVec n →L[ℝ] EmpiricalVec n) :
    ∀ᵐ u ∂uniformMetricSphereMeasure H, u ≠ 0 := by
  filter_upwards [ae_mem_metricUnitSphere H] with u hu h0
  rw [h0, mem_metricUnitSphere_iff, empMetricNorm_zero] at hu; norm_num at hu

/-- Linear isomorphism between `EmpiricalVec n` equipped with the `H`-inner product and
`EuclideanSpace ℝ (Fin n)` induced by `CFC.sqrt H`. -/
@[expose] def sqrtMetricEquiv {n : ℕ} {H : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hH : IsStrictlyPositive H) : EmpiricalVec n ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun u := toEuclidean n (CFC.sqrt H u)
  invFun y := (H ^ (-(1 / 2 : ℝ))) ((toEuclidean n).symm y)
  map_add' u v := by rw [map_add, map_add]
  map_smul' c u := by rw [map_smul, map_smul]; rfl
  left_inv u := by
    simp only [LinearIsometryEquiv.symm_apply_apply]; exact rpow_neg_half_sqrt_apply hH u
  right_inv y := by
    simp only [sqrt_rpow_neg_half_apply hH]; exact (toEuclidean n).apply_symm_apply y

/-- Pullback identity expressing `empMetricProj H V` as Euclidean orthogonal projection under
`sqrtMetricEquiv hH`. -/
lemma toEuclidean_sqrt_empMetricProj {n : ℕ} {H : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hH : IsStrictlyPositive H) (V : Submodule ℝ (EmpiricalVec n)) (u : EmpiricalVec n) :
    toEuclidean n (CFC.sqrt H (empMetricProj H V u)) =
      (V.map (sqrtMetricEquiv hH).toLinearMap).starProjection (toEuclidean n (CFC.sqrt H u)) := by
  rw [sqrt_empMetricProj hH V u]
  have h1 := Submodule.starProjection_map_apply (toEuclidean n)
    (V.map (CFC.sqrt H).toLinearMap) ((toEuclidean n) (CFC.sqrt H u))
  rw [LinearIsometryEquiv.symm_apply_apply] at h1; rw [← h1]
  refine starProjection_congr_euc ?_ (toEuclidean n (CFC.sqrt H u))
  rw [← Submodule.map_comp]; congr 1

private lemma exists_orthonormalBasis_adapted {n m : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hdim : Module.finrank ℝ W = m) :
    ∃ b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      ∀ x : EuclideanSpace ℝ (Fin n),
        ‖W.starProjection x‖ ^ 2 =
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m), (b.repr x i) ^ 2 := by
  have hm_le : m ≤ n := by
    rw [← hdim]; exact (Submodule.finrank_le W).trans_eq finrank_euclideanSpace_fin
  let bW : OrthonormalBasis (Fin m) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hdim)
  let s_set : Set (Fin n) := {i : Fin n | (i : ℕ) < m}
  let v₀ : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦
    if hi : (i : ℕ) < m then (bW ⟨i, hi⟩ : EuclideanSpace ℝ (Fin n)) else 0
  have hv₀ : Orthonormal ℝ (s_set.domRestrict v₀) := by
    rw [orthonormal_iff_ite]; intro a b
    have ha : s_set.domRestrict v₀ a = (bW ⟨a.1.1, a.2⟩ : EuclideanSpace ℝ (Fin n)) := by
      rw [Set.domRestrict_apply]; exact dite_eq_left a.2
    have hb : s_set.domRestrict v₀ b = (bW ⟨b.1.1, b.2⟩ : EuclideanSpace ℝ (Fin n)) := by
      rw [Set.domRestrict_apply]; exact dite_eq_left b.2
    rw [ha, hb]; change ⟪bW ⟨a.1.1, a.2⟩, bW ⟨b.1.1, b.2⟩⟫_ℝ = _
    rw [orthonormal_iff_ite.mp bW.orthonormal]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : (⟨a.1.1, a.2⟩ : Fin m) ≠ ⟨b.1.1, b.2⟩ := fun h ↦
        hab (Subtype.ext (Fin.ext (Fin.mk.inj h)))
      simp [hab, hne]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (by simp) hv₀
  refine ⟨b, fun x ↦ ?_⟩
  have hrepr : ∀ i : Fin n,
      b.repr (W.starProjection x) i = if (i : ℕ) < m then b.repr x i else 0 := by
    intro i; rw [b.repr_apply_apply]
    by_cases hi : (i : ℕ) < m
    · have hbi : b i = (bW ⟨i, hi⟩ : EuclideanSpace ℝ (Fin n)) := by
        have := hb i hi; simpa [v₀, hi] using this
      have hmem : b i ∈ W := by rw [hbi]; exact (bW ⟨i, hi⟩).2
      rw [ite_eq_left hi, ← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr hmem, b.repr_apply_apply]
    · rw [ite_eq_right hi]
      have horth : b i ∈ Wᗮ := by
        rw [Submodule.mem_orthogonal]; intro w hw
        have hw_sum : w = ∑ k : Fin m, (bW.repr ⟨w, hw⟩ k) • (bW k : EuclideanSpace ℝ (Fin n)) := by
          have h1 := congrArg (Subtype.val : W → EuclideanSpace ℝ (Fin n)) (bW.sum_repr ⟨w, hw⟩)
          simpa only [Submodule.coe_sum, Submodule.coe_smul] using h1.symm
        rw [hw_sum, sum_inner]; refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [inner_smul_left, RCLike.conj_to_real]
        have hbk : (bW k : EuclideanSpace ℝ (Fin n)) = b ⟨k.1, k.2.trans_le hm_le⟩ := by
          have := hb ⟨k.1, k.2.trans_le hm_le⟩ k.2; simpa [v₀, k.2] using this.symm
        have hne : (⟨k.1, k.2.trans_le hm_le⟩ : Fin n) ≠ i := by
          intro h; have hk_lt : k.1 < m := k.2; have hi_eq : k.1 = i.1 := Fin.mk.inj h; omega
        rw [hbk, b.inner_eq_zero hne, mul_zero]
      exact Submodule.inner_left_of_mem_orthogonal (W.starProjection_apply_mem x) horth
  rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
  simp_rw [hrepr, Real.norm_eq_abs, sq_abs, ite_pow, zero_pow (by norm_num : 2 ≠ 0),
    Finset.sum_ite, Finset.sum_const_zero, add_zero]

/-- **Beta distribution of subspace projection energy**: for any strictly positive `H` and any
subspace `V ⊆ EmpiricalVec n` of dimension `m` (`1 ≤ m < n`), under `uniformMetricSphereMeasure H`
the squared `H`-orthogonal projection norm `u ↦ empMetricNorm H (empMetricProj H V u) ^ 2`
follows `betaMeasure ((m : ℝ) / 2) (((n : ℝ) - m) / 2)`. -/
theorem hasLaw_empMetricNorm_sq_empMetricProj_uniformMetricSphereMeasure {n m : ℕ}
    {H : EmpiricalVec n →L[ℝ] EmpiricalVec n} (hH : IsStrictlyPositive H)
    (V : Submodule ℝ (EmpiricalVec n)) (hdim : Module.finrank ℝ V = m)
    (hm_pos : 1 ≤ m) (hm_lt : m < n) :
    HasLaw (fun u : EmpiricalVec n ↦ empMetricNorm H (empMetricProj H V u) ^ 2)
      (betaMeasure ((m : ℝ) / 2) (((n : ℝ) - m) / 2))
      (uniformMetricSphereMeasure H) := by
  classical
  have hmeas_proj : Measurable (empMetricProj H V) := by
    rw [funext (empMetricProj_def H V)]
    exact ((H ^ (-(1 / 2 : ℝ))).continuous.comp
      ((V.map (CFC.sqrt H).toLinearMap).starProjection.continuous.comp
        (CFC.sqrt H).continuous)).measurable
  have hmeas : Measurable (fun u : EmpiricalVec n ↦ empMetricNorm H (empMetricProj H V u) ^ 2) :=
    ((continuous_empMetricNorm H).measurable.comp hmeas_proj).pow_const 2
  refine ⟨hmeas.aemeasurable, ?_⟩
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := V.map (sqrtMetricEquiv hH).toLinearMap
  have hdimW : Module.finrank ℝ W = m := by rw [(sqrtMetricEquiv hH).finrank_map_eq V, hdim]
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_adapted W hdimW
  let s : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m)
  have hs_ne : s.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_pos⟩⟩
  have hsc_ne : sᶜ.Nonempty := ⟨⟨m, hm_lt⟩, Finset.mem_compl.mpr (by simp [s])⟩
  have hs_card : s.card = m := by
    have hbij : s = Finset.univ.map ⟨fun k : Fin m ↦ ⟨k.1, k.2.trans hm_lt⟩,
        fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
      ext i; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.2⟩
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hsc_card : sᶜ.card = n - m := by rw [Finset.card_compl, Fintype.card_fin, hs_card]
  have hproj_eq : ∀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      empMetricNorm H (empMetricProj H V (sphereToMetricUnitSphere H y)) ^ 2 =
        ∑ i ∈ s, (b.repr y.1 i) ^ 2 := by
    intro y
    rw [← hb y.1, empMetricNorm_eq_norm_sqrt hH, ← (toEuclidean n).norm_map,
      toEuclidean_sqrt_empMetricProj hH V, sphereToMetricUnitSphere_def,
      sqrt_rpow_neg_half_apply hH, LinearIsometryEquiv.apply_symm_apply]
  rw [uniformMetricSphereMeasure_of_isStrictlyPositive hH,
    Measure.map_map hmeas (measurable_sphereToMetricUnitSphere H)]
  have hcomp :
      ((fun u : EmpiricalVec n ↦ empMetricNorm H (empMetricProj H V u) ^ 2) ∘
        sphereToMetricUnitSphere H) =
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ ∑ i ∈ s, (y.1 i) ^ 2) ∘
        (Subtype.map b.repr fun x hx ↦ by simpa using hx) := by
    ext y; exact hproj_eq y
  rw [hcomp, ← Measure.map_map (by fun_prop) (b.repr.continuous.measurable.subtype_map _),
    b.repr.map_uniformSphereMeasure,
    TauCeti.Probability.map_sum_sq_uniformSphereMeasure hs_ne hsc_ne,
    hs_card, hsc_card, Nat.cast_sub hm_lt.le]

private lemma isClosed_nonneg_clm {n : ℕ} :
    IsClosed {H : EmpiricalVec n →L[ℝ] EmpiricalVec n | 0 ≤ H} := by
  have heq : {H : EmpiricalVec n →L[ℝ] EmpiricalVec n | 0 ≤ H} =
      (⋂ x : EmpiricalVec n, ⋂ y : EmpiricalVec n, {H | ⟪H x, y⟫_ℝ = ⟪x, H y⟫_ℝ}) ∩
        (⋂ x : EmpiricalVec n, {H | 0 ≤ ⟪H x, x⟫_ℝ}) := by
    ext H; simp only [Set.mem_ofPred_eq, ContinuousLinearMap.nonneg_iff_isPositive,
      ContinuousLinearMap.isPositive_iff, Set.mem_inter_iff, Set.mem_iInter, LinearMap.IsSymmetric,
      ContinuousLinearMap.coe_coe]
  rw [heq]; refine IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ ?_
    have h1 : Continuous (fun H : EmpiricalVec n →L[ℝ] EmpiricalVec n ↦ ⟪H x, y⟫_ℝ) := by
      have heq1 : (fun H : EmpiricalVec n →L[ℝ] EmpiricalVec n ↦ ⟪H x, y⟫_ℝ) =
          fun H ↦ ⟪y, H x⟫_ℝ := funext fun H ↦ real_inner_comm _ _
      rw [heq1]
      exact (innerSL ℝ y).continuous.comp
        (ContinuousLinearMap.apply ℝ (EmpiricalVec n) x).continuous
    exact isClosed_eq h1
      ((innerSL ℝ x).continuous.comp (ContinuousLinearMap.apply ℝ (EmpiricalVec n) y).continuous)
  · refine isClosed_iInter fun x ↦ ?_
    have h2 : Continuous (fun H : EmpiricalVec n →L[ℝ] EmpiricalVec n ↦ ⟪H x, x⟫_ℝ) := by
      have heq2 : (fun H : EmpiricalVec n →L[ℝ] EmpiricalVec n ↦ ⟪H x, x⟫_ℝ) =
          fun H ↦ ⟪x, H x⟫_ℝ := funext fun H ↦ real_inner_comm _ _
      rw [heq2]
      exact (innerSL ℝ x).continuous.comp
        (ContinuousLinearMap.apply ℝ (EmpiricalVec n) x).continuous
    exact isClosed_le continuous_const h2

/-- The set of strictly positive operators on `EmpiricalVec n` is Borel measurable. -/
theorem measurableSet_isStrictlyPositive {n : ℕ} :
    MeasurableSet {H : EmpiricalVec n →L[ℝ] EmpiricalVec n | IsStrictlyPositive H} := by
  have heq : {H : EmpiricalVec n →L[ℝ] EmpiricalVec n | IsStrictlyPositive H} =
      {H | 0 ≤ H} ∩ {H | IsUnit H} := by
    ext H; exact IsStrictlyPositive.iff_of_unital
  rw [heq]; exact isClosed_nonneg_clm.measurableSet.inter Units.isOpen.measurableSet

/-- Borel measurability of the continuous functional calculus square root `CFC.sqrt` on bounded
operators on `EmpiricalVec n`. -/
lemma measurable_cfc_sqrt_emp {n : ℕ} :
    Measurable (CFC.sqrt : (EmpiricalVec n →L[ℝ] EmpiricalVec n) →
      (EmpiricalVec n →L[ℝ] EmpiricalVec n)) := by
  classical
  convert CFC.continuousOn_sqrt.measurable_piecewise (continuousOn_const (c := 0))
    isClosed_nonneg_clm.measurableSet
  ext H; by_cases hH : 0 ≤ H <;> simp [hH, CFC.sqrt_of_not_nonneg]

/-- Measurable piecewise inverse square root `H ^ (-1/2)` on strictly positive operators `H`,
defaulting to `1` outside the strictly positive locus. -/
def invSqrtPos {n : ℕ} (H : EmpiricalVec n →L[ℝ] EmpiricalVec n) :
    EmpiricalVec n →L[ℝ] EmpiricalVec n := by
  classical
  exact if IsStrictlyPositive H then H ^ (-(1 / 2 : ℝ)) else 1

/-- Unfolding of `invSqrtPos H` to `H ^ (-(1 / 2 : ℝ))` when `H` is strictly positive. -/
lemma invSqrtPos_of_isStrictlyPositive {n : ℕ}
    {H : EmpiricalVec n →L[ℝ] EmpiricalVec n} (hH : IsStrictlyPositive H) :
    invSqrtPos H = H ^ (-(1 / 2 : ℝ)) := by
  dsimp [invSqrtPos]; split_ifs with h
  · rfl
  · exact absurd hH h

/-- Borel measurability of `invSqrtPos` on bounded operators on `EmpiricalVec n`. -/
lemma measurable_invSqrtPos {n : ℕ} :
    Measurable (invSqrtPos : (EmpiricalVec n →L[ℝ] EmpiricalVec n) →
      (EmpiricalVec n →L[ℝ] EmpiricalVec n)) := by
  classical
  have heq : invSqrtPos =
      {H : EmpiricalVec n →L[ℝ] EmpiricalVec n | IsStrictlyPositive H}.piecewise
        (fun H ↦ H ^ (-(1 / 2 : ℝ))) (fun _ ↦ 1) := by
    ext H; by_cases hH : IsStrictlyPositive H <;> simp [invSqrtPos, hH]
  rw [heq]
  exact (CFC.continuousOn_rpow (-(1 / 2 : ℝ))).measurable_piecewise
    continuousOn_const measurableSet_isStrictlyPositive

/-- Measurable Markov kernel sending `H : EmpiricalVec n →L[ℝ] EmpiricalVec n` to
`uniformMetricSphereMeasure H` whenever `H` is strictly positive (and to
`uniformMetricSphereMeasure 1` on the complement). -/
def metricSphereKernel (n : ℕ) :
    Kernel (EmpiricalVec n →L[ℝ] EmpiricalVec n) (EmpiricalVec n) where
  toFun H :=
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        invSqrtPos H ((toEuclidean n).symm y.1))
  measurable' := by
    apply Measure.measurable_measure.2; intro s hs
    have hmap : ∀ H : EmpiricalVec n →L[ℝ] EmpiricalVec n,
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
          (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            invSqrtPos H ((toEuclidean n).symm y.1)) s =
          ∫⁻ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            s.indicator 1 (invSqrtPos H ((toEuclidean n).symm y.1))
              ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
      intro H
      have hmeas_y : Measurable (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          invSqrtPos H ((toEuclidean n).symm y.1)) :=
        ((invSqrtPos H).continuous.comp
          ((toEuclidean n).symm.continuous.comp continuous_subtype_val)).measurable
      rw [Measure.map_apply hmeas_y hs, ← lintegral_indicator_one (hmeas_y hs)]; rfl
    simp_rw [hmap]
    have hpair : Measurable
        (fun p : (EmpiricalVec n →L[ℝ] EmpiricalVec n) ×
            Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          s.indicator (1 : EmpiricalVec n → ℝ≥0∞)
            (invSqrtPos p.1 ((toEuclidean n).symm p.2.1))) := by
      refine (measurable_const.indicator hs).comp ?_
      have heval : Measurable
          (fun q : (EmpiricalVec n →L[ℝ] EmpiricalVec n) × EmpiricalVec n ↦ q.1 q.2) :=
        isBoundedBilinearMap_apply.continuous.measurable
      exact heval.comp ((measurable_invSqrtPos.comp measurable_fst).prodMk
        ((toEuclidean n).symm.continuous.measurable.comp
          (continuous_subtype_val.measurable.comp measurable_snd)))
    exact hpair.lintegral_prod_right'

/-- `metricSphereKernel n` is a Markov kernel whenever `NeZero n`. -/
instance isMarkovKernel_metricSphereKernel {n : ℕ} [NeZero n] :
    IsMarkovKernel (metricSphereKernel n) where
  isProbabilityMeasure H := by
    let _ := nontrivial_euclideanSpace_of_pos (NeZero.pos n)
    change IsProbabilityMeasure
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map _)
    infer_instance

/-- Evaluation of `metricSphereKernel n` at a strictly positive operator `H` equals
`uniformMetricSphereMeasure H`. -/
theorem metricSphereKernel_apply_of_isStrictlyPositive {n : ℕ}
    {H : EmpiricalVec n →L[ℝ] EmpiricalVec n} (hH : IsStrictlyPositive H) :
    metricSphereKernel n H = uniformMetricSphereMeasure H := by
  rw [uniformMetricSphereMeasure_of_isStrictlyPositive hH]
  change (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map _ =
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map _
  congr 1; ext y; simp only [sphereToMetricUnitSphere_def, invSqrtPos_of_isStrictlyPositive hH]

end MetricSphereLaw

end Papers.arxiv_2610_33516
