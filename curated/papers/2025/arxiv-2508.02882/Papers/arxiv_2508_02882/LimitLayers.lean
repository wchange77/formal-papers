module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Massucco, Davide Murari,
   Carola-Bibiane Schönlieb, "Deep Network Trainability via Persistent Subspace Orthogonality",
   arXiv:2508.02882 (v1), https://arxiv.org/abs/2508.02882. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2508_02882.Defs
public import TauCeti.Topology.PL.Map

import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import PaperLib.Analysis.Matrix.OrthogonalPerturbation
import PaperLib.Topology.PL.MaxMin
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Measure
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.InnerProductSpace.PiL2

/-!
# Partition Approximation Density and Dynamical Isometry of Limit Layers

Formalization of Subsection 3.1 (`Dependence on the partition`) and Appendix C (`Further results
on the limit layers`) of Alex Massucco, Davide Murari, and Carola-Bibiane Schönlieb, *Deep
Network Trainability via Persistent Subspace Orthogonality* (`arXiv:2508.02882v1`), proved under
standard Lean axioms.

## Main declarations

* Max-min representations: `exists_max_min_of_isPiecewiseAffineOn_univ`,
  `exists_twoSlopeMaxMinForm_on_Icc`, `exists_twoSlopeMaxMinForm_of_finite_components`.
* Partition density and intended-domain boxes: `focusMap_eq_paramFocusLayer_on_iUnion`,
  `AdmitsFineAdmissiblePartitions`, `admitsFineAdmissiblePartitions_iff`, `closedBox`,
  `closedBox_def`, `mem_closedBox_iff`, `admitsFineAdmissiblePartitions_closedBox`,
  `exists_partition_approx_paramFocusLayer`, `exists_partition_approx_paramFocusLayer_closedBox`.
* Limit layers, Jacobians, and singular-value perturbation:
  `paramFocusLayer_maxTwoSlopes_eq_reluLimitLayer`, `jacobianMatrix_reluLimitLayer`,
  `singularValue_jacobianMatrix_reluLimitLayer_mem_Icc`,
  `ae_singularValue_jacobianMatrix_reluLimitLayer_mem_Icc`,
  `ae_singularValue_jacobianMatrix_reluLimitLayer_mem_Icc_of_isOpen`,
  `le_card_singularValue_eq_one_of_rank_eq`,
  `card_singularValue_reluLimitLayer_ne_one_le_four`,
  `ae_card_singularValue_reluLimitLayer_ne_one_le_four`,
  `exists_nonconst_reluLimitLayer_dynIsometry_witness`.

## Source correspondence

* `mainArxiv_new.tex` (`arXiv:2508.02882v1`):
  - `\eqref{eq:pwcontinuous}` -> `focusMap_eq_paramFocusLayer_on_iUnion`.
  - `\label{thm:density}` -> `AdmitsFineAdmissiblePartitions`, `closedBox`,
    `admitsFineAdmissiblePartitions_closedBox`, `exists_partition_approx_paramFocusLayer`,
    `exists_partition_approx_paramFocusLayer_closedBox`.
  - `\label{lemma:maxMin}` & `\eqref{eq:pwl}` -> `exists_max_min_of_isPiecewiseAffineOn_univ`,
    `exists_twoSlopeMaxMinForm_on_Icc`, `exists_twoSlopeMaxMinForm_of_finite_components`.
  - `\eqref{eq:limit_layers}` & `\eqref{eq:limit_jac}` ->
    `paramFocusLayer_maxTwoSlopes_eq_reluLimitLayer`, `jacobianMatrix_reluLimitLayer`.
  - `\label{thm:dynIsometry}` -> `singularValue_jacobianMatrix_reluLimitLayer_mem_Icc`,
    `ae_singularValue_jacobianMatrix_reluLimitLayer_mem_Icc`,
    `ae_singularValue_jacobianMatrix_reluLimitLayer_mem_Icc_of_isOpen`.
  - `\label{lemma:rankPerturbation}` & unlabelled four-singular-value corollary ->
    `le_card_singularValue_eq_one_of_rank_eq`,
    `card_singularValue_reluLimitLayer_ne_one_le_four`,
    `ae_card_singularValue_reluLimitLayer_ne_one_le_four`.

## Formalization notes

* In `\label{lemma:maxMin}`, global finite max-min representability on $\mathbb{R}$ holds for maps
  with finitely many affine pieces (`TauCeti.IsPiecewiseAffineOn σ Set.univ` or finitely many
  smooth components for `TwoSlopePiecewiseAffine`), while locally finite infinite covers require
  restriction to compact intervals `[p, q]`.
* In `\label{thm:density}`, the piecewise-constant indicator approximations vanish on the null
  partition-boundary set $\Omega \setminus \bigcup_i \Omega_i$; the uniform $\ell^\infty$ bound
  holds pointwise across $\bigcup_i \Omega_i$ and $\text{a.e.}$ on $\Omega$, under fine admissible
  partitionability (`AdmitsFineAdmissiblePartitions`, discharged unconditionally for nondegenerate
  boxes `closedBox`).
* In `\eqref{eq:limit_layers}`, the RHS `m(x)x + q(x)1_n + (1 - m(x))(x + Bᵀb) + 2BᵀReLU(-Bx-b)`
  matches `paramFocusLayer Ω B b TwoSlopeMaxMinForm.maxTwoSlopes m q x` directly at `(B, b)`
  (rather than substituting `(-B, -b)`), while `\eqref{eq:limit_jac}` writes `ReLU'(Bx + b)`
  where differentiation of `\eqref{eq:limit_layers}` gives `ReLU'(-Bx - b)`.
* In `\label{thm:dynIsometry}`, the standing hypothesis $B \in \mathcal{O}(n)$ from
  `\eqref{eq:limit_layers}` is assumed explicitly; the singular-value bound holds at all interior
  differentiability points (`singularValue_jacobianMatrix_reluLimitLayer_mem_Icc`) and $\text{a.e.}$
  on $\mathrm{int}(\Omega)$.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2508_02882

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
local notation "Mat " n:arg => Matrix (Fin n) (Fin n) ℝ

/-! ### 1. Max-Min Representations of Piecewise-Affine Activations -/

/-- Every scalar map $\sigma : \mathbb{R} \to \mathbb{R}$ satisfying
`TauCeti.IsPiecewiseAffineOn σ Set.univ` admits a global finite max-min representation
$\sigma(x) = \max_i \min_j (a_{i,j} x + b_{i,j})$ across all $x \in \mathbb{R}$. -/
theorem exists_max_min_of_isPiecewiseAffineOn_univ {σ : ℝ → ℝ}
    (hσ : TauCeti.IsPiecewiseAffineOn σ Set.univ) :
    ∃ (k : ℕ) (hk : 0 < k) (ℓ : Fin k → ℕ) (hℓ : ∀ i, 0 < ℓ i)
      (a b : ∀ i : Fin k, Fin (ℓ i) → ℝ), ∀ x : ℝ,
        σ x = (Finset.univ : Finset (Fin k)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
          fun i ↦ (Finset.univ : Finset (Fin (ℓ i))).inf'
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, hℓ i⟩⟩) fun j ↦ a i j * x + b i j := by
  obtain ⟨k, hk, ℓ, hℓ, a, b, hrep⟩ :=
    ContinuousAffineMap.exists_max_min_real_eqOn_of_isPiecewiseAffineOn
      convex_univ ⟨0, mem_univ 0⟩ hσ
  exact ⟨k, hk, ℓ, hℓ, a, b, fun x ↦ hrep x (mem_univ x)⟩

private lemma exists_mem_of_isOpen_of_ae {U : Set ℝ} (hU : IsOpen U) (hne : U.Nonempty)
    {P : ℝ → Prop} (hae : ∀ᵐ t : ℝ, P t) : ∃ t ∈ U, P t := by
  by_contra! hno
  exact hU.measure_ne_zero volume hne (measure_mono_null (fun t ht ↦ hno t ht) (ae_iff.mp hae))

private lemma exists_affine_twoSlope_on_component {α β : ℝ} {σ : ℝ → ℝ}
    (hσ : σ ∈ TwoSlopePiecewiseAffine α β) {C : Set ℝ}
    (hC : C ∈ connectedComponentIn (scalarNonDiffSet σ)ᶜ '' (scalarNonDiffSet σ)ᶜ) :
    IsOpen C ∧ Convex ℝ C ∧ ∃ a ∈ ({α, β} : Set ℝ), ∃ b : ℝ, EqOn σ (fun s ↦ a * s + b) C := by
  obtain ⟨hae, hpa, -⟩ := mem_twoSlopePiecewiseAffine_iff.mp hσ
  obtain ⟨hc1, haff⟩ := isScalarPiecewiseAffine_iff.mp hpa
  obtain ⟨t, ht, rfl⟩ := hC
  have hC_open := (isScalarPiecewiseC1_iff.mp hc1).2.1.isOpen_compl.connectedComponentIn (x := t)
  obtain ⟨a, b, hab⟩ := haff t ht
  obtain ⟨s, hsC, hs_ab⟩ :=
    exists_mem_of_isOpen_of_ae hC_open ⟨t, mem_connectedComponentIn ht⟩ hae
  have hev : σ =ᶠ[𝓝 s] fun u ↦ a * u + b :=
    Filter.eventuallyEq_of_mem (hC_open.mem_nhds hsC) fun u hu ↦ hab u hu
  have hderiv : deriv σ s = a :=
    hev.deriv_eq.trans ((((hasDerivAt_id s).const_mul a).add_const b).deriv.trans (mul_one a))
  exact ⟨hC_open, (isConnected_connectedComponentIn_iff.mpr ht).isPreconnected.convex,
    a, hderiv ▸ hs_ab, b, hab⟩

private lemma twoSlopeMaxMinForm_of_raw {α β : ℝ} {k : ℕ} (hk : 0 < k) {ℓ : Fin k → ℕ}
    (hℓ : ∀ i, 0 < ℓ i) {a b : ∀ i : Fin k, Fin (ℓ i) → ℝ}
    (ha : ∀ i j, a i j ∈ ({α, β} : Set ℝ)) :
    ∃ S : TwoSlopeMaxMinForm, ∀ t : ℝ,
      S.eval α β t = (Finset.univ : Finset (Fin k)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
        fun i ↦ (Finset.univ : Finset (Fin (ℓ i))).inf'
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, hℓ i⟩⟩) fun j ↦ a i j * t + b i j := by
  classical
  refine ⟨⟨k, hk, ℓ, hℓ, fun i j ↦ decide (a i j = α), b⟩, fun t ↦ ?_⟩
  rw [TwoSlopeMaxMinForm.eval_apply]
  refine Finset.sup'_congr _ rfl fun i _ ↦ Finset.inf'_congr _ rfl fun j _ ↦ ?_
  rcases (by simpa using ha i j : a i j = α ∨ a i j = β) with hij | hij
  · simp [hij]
  · by_cases hαβ : β = α <;> simp [hij, hαβ]

/-- On every nonempty compact interval $[p, q]$ ($p \le q$), any activation
$\sigma \in \mathcal{L}(\alpha, \beta)$ agrees with `S.eval α β` for some finite template
`S : TwoSlopeMaxMinForm`. -/
theorem exists_twoSlopeMaxMinForm_on_Icc {α β p q : ℝ} {σ : ℝ → ℝ}
    (hσ : σ ∈ TwoSlopePiecewiseAffine α β) (hpq : p ≤ q) :
    ∃ S : TwoSlopeMaxMinForm, ∀ x ∈ Icc p q, σ x = S.eval α β x := by
  classical
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · refine ⟨⟨1, Nat.one_pos, fun _ ↦ 1, fun _ ↦ Nat.one_pos, fun _ _ ↦ true,
      fun _ _ ↦ σ p - α * p⟩, fun x hx ↦ ?_⟩
    rw [Icc_self, mem_singleton_iff] at hx; subst hx; rw [TwoSlopeMaxMinForm.eval_apply]; simp
  · obtain ⟨-, hpa, hcont⟩ := mem_twoSlopePiecewiseAffine_iff.mp hσ
    obtain ⟨L, hL⟩ := (isScalarPiecewiseC1_iff.mp (isScalarPiecewiseAffine_iff.mp hpa).1).1
    have hfin := (isScalarPiecewiseC1_iff.mp
      (isScalarPiecewiseAffine_iff.mp hpa).1).2.2.2 (Icc p q) isCompact_Icc
    let F : Finset (Set ℝ) := hfin.toFinset
    let B : Finset ℝ := F.biUnion fun C : Set ℝ ↦ {sInf (C ∩ Icc p q), sSup (C ∩ Icc p q)}
    obtain ⟨M, s, hM, hs, -, hdisj⟩ :=
      Order.exists_strictIntervalSubdivision_disjoint_finset hlt B
    obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
    have hsub_cell : ∀ r : Fin (N + 1), ∃ a ∈ ({α, β} : Set ℝ), ∃ b : ℝ,
        EqOn σ (fun x ↦ a * x + b) (Icc (s r.castSucc) (s r.succ)) := fun r ↦ by
      have hr_lt : s r.castSucc < s r.succ := hs.apply_castSucc_lt_succ r
      have hioo_sub : Ioo (s r.castSucc) (s r.succ) ⊆ Icc p q := fun x hx ↦
        ⟨((hs.isIntervalSubdivision.mem_Icc r.castSucc).1.trans_lt hx.1).le,
          (hx.2.trans_le (hs.isIntervalSubdivision.mem_Icc r.succ).2).le⟩
      obtain ⟨t₀, ht₀_ioo, ht₀_diff⟩ := exists_mem_of_isOpen_of_ae isOpen_Ioo
        (nonempty_Ioo.mpr hr_lt) (hL.ae_differentiableAt (μ := volume))
      let C₀ : Set ℝ := connectedComponentIn (scalarNonDiffSet σ)ᶜ t₀
      have ht₀_c : t₀ ∈ (scalarNonDiffSet σ)ᶜ := by
        rw [mem_compl_iff, mem_scalarNonDiffSet_iff, not_not]; exact ht₀_diff
      have hC₀_F : C₀ ∈ F := hfin.mem_toFinset.mpr
        ⟨⟨t₀, ht₀_c, rfl⟩, ⟨t₀, mem_connectedComponentIn ht₀_c, hioo_sub ht₀_ioo⟩⟩
      obtain ⟨-, hC₀_conv, a, ha, b, hab⟩ :=
        exists_affine_twoSlope_on_component hσ ⟨t₀, ht₀_c, rfl⟩
      let J : Set ℝ := C₀ ∩ Icc p q
      have ht₀_J : t₀ ∈ J := ⟨mem_connectedComponentIn ht₀_c, hioo_sub ht₀_ioo⟩
      have hC₀_B : sInf J ∈ B ∧ sSup J ∈ B :=
        ⟨Finset.mem_biUnion.mpr ⟨C₀, hC₀_F, by simp [J]⟩,
          Finset.mem_biUnion.mpr ⟨C₀, hC₀_F, by simp [J]⟩⟩
      have hinf_le : sInf J ≤ s r.castSucc := by
        by_contra! hgt
        exact disjoint_left.mp (hdisj r) hC₀_B.1
          ⟨hgt, (csInf_le (bddBelow_Icc.mono inter_subset_right) ht₀_J).trans_lt ht₀_ioo.2⟩
      have hsup_ge : s r.succ ≤ sSup J := by
        by_contra! hlt'
        exact disjoint_left.mp (hdisj r) hC₀_B.2
          ⟨ht₀_ioo.1.trans_le (le_csSup (bddAbove_Icc.mono inter_subset_right) ht₀_J), hlt'⟩
      have hioo_C₀ : Ioo (s r.castSucc) (s r.succ) ⊆ C₀ := fun x hx ↦ by
        obtain ⟨u, huJ, hu_lt⟩ := exists_lt_of_csInf_lt ⟨t₀, ht₀_J⟩ (hinf_le.trans_lt hx.1)
        obtain ⟨v, hvJ, hv_gt⟩ := exists_lt_of_lt_csSup ⟨t₀, ht₀_J⟩ (hx.2.trans_le hsup_ge)
        exact (convex_iff_ordConnected.mp hC₀_conv).out huJ.1 hvJ.1 ⟨hu_lt.le, hv_gt.le⟩
      have hcl := (hab.mono hioo_C₀).closure hcont (by fun_prop)
      rw [closure_Ioo hr_lt.ne] at hcl; exact ⟨a, ha, b, hcl⟩
    choose s_slope hs_mem c_int heq_cell using hsub_cell
    obtain ⟨k, hk, ℓ, hℓ, a, b, ha_range, hrep⟩ :=
      ContinuousAffineMap.exists_max_min_real_with_slopes_of_intervalSubdivision
        hs.isIntervalSubdivision heq_cell
    obtain ⟨S, hS⟩ := twoSlopeMaxMinForm_of_raw (α := α) (β := β) hk hℓ (a := a) (b := b)
      fun i j ↦ by obtain ⟨r, hr⟩ := ha_range i j; exact hr ▸ hs_mem r
    exact ⟨S, fun x hx ↦ (hrep x hx).trans (hS x).symm⟩

private lemma isConvexPolyhedron_closure_convex_real {C : Set ℝ}
    (hconv : Convex ℝ C) (hne : C.Nonempty) : TauCeti.IsConvexPolyhedron (closure C) := by
  by_cases hlow : BddBelow (closure C) <;> by_cases hupp : BddAbove (closure C)
  · have hcpt : IsCompact (closure C) := Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨isClosed_closure, Metric.isBounded_of_bddAbove_of_bddBelow hupp hlow⟩
    rw [TauCeti.eq_Icc_sInf_sSup_of_isCompact_convex hcpt hconv.closure hne.closure]
    exact TauCeti.isConvexPolyhedron_Icc _ _
  · have heq : closure C = Ici (sInf (closure C)) :=
      Subset.antisymm (fun x hx ↦ csInf_le hlow hx) fun x hx ↦ by
        rcases eq_or_lt_of_le hx with rfl | hgt
        · exact isClosed_closure.csInf_mem hne.closure hlow
        · obtain ⟨u, hu, hu_lt⟩ := exists_lt_of_csInf_lt hne.closure hgt
          obtain ⟨v, hv, hv_gt⟩ := not_bddAbove_iff.mp hupp x
          exact (convex_iff_ordConnected.mp hconv.closure).out hu hv ⟨hu_lt.le, hv_gt.le⟩
    rw [heq]; exact TauCeti.isConvexPolyhedron_Ici _
  · have heq : closure C = Iic (sSup (closure C)) :=
      Subset.antisymm (fun x hx ↦ le_csSup hupp hx) fun x hx ↦ by
        rcases eq_or_lt_of_le hx with rfl | hlt
        · exact isClosed_closure.csSup_mem hne.closure hupp
        · obtain ⟨v, hv, hv_gt⟩ := exists_lt_of_lt_csSup hne.closure hlt
          obtain ⟨u, hu, hu_lt⟩ := not_bddBelow_iff.mp hlow x
          exact (convex_iff_ordConnected.mp hconv.closure).out hu hv ⟨hu_lt.le, hv_gt.le⟩
    rw [heq]; exact TauCeti.isConvexPolyhedron_Iic _
  · have heq : closure C = univ := eq_univ_of_forall fun x ↦ by
      obtain ⟨u, hu, hu_lt⟩ := not_bddBelow_iff.mp hlow x
      obtain ⟨v, hv, hv_gt⟩ := not_bddAbove_iff.mp hupp x
      exact (convex_iff_ordConnected.mp hconv.closure).out hu hv ⟨hu_lt.le, hv_gt.le⟩
    rw [heq]; exact TauCeti.isConvexPolyhedron_univ

/-- Every $\sigma \in \mathcal{L}(\alpha, \beta)$ whose smooth complement `(scalarNonDiffSet σ)ᶜ`
has finitely many connected components admits a global `TwoSlopeMaxMinForm` representation on all
of $\mathbb{R}$. -/
theorem exists_twoSlopeMaxMinForm_of_finite_components {α β : ℝ} {σ : ℝ → ℝ}
    (hσ : σ ∈ TwoSlopePiecewiseAffine α β)
    (hfin : (connectedComponentIn (scalarNonDiffSet σ)ᶜ '' (scalarNonDiffSet σ)ᶜ).Finite) :
    ∃ S : TwoSlopeMaxMinForm, ∀ x : ℝ, σ x = S.eval α β x := by
  classical
  obtain ⟨-, hpa, hcont⟩ := mem_twoSlopePiecewiseAffine_iff.mp hσ
  obtain ⟨L, hL⟩ := (isScalarPiecewiseC1_iff.mp (isScalarPiecewiseAffine_iff.mp hpa).1).1
  let F : Finset (Set ℝ) := hfin.toFinset
  have hF_prop : ∀ C : F, IsOpen C.1 ∧ Convex ℝ C.1 ∧ C.1.Nonempty ∧
      ∃ a ∈ ({α, β} : Set ℝ), ∃ b : ℝ, EqOn σ (fun s ↦ a * s + b) C.1 := fun C ↦ by
    obtain ⟨t, ht, hCt⟩ := hfin.mem_toFinset.mp C.2
    obtain ⟨ho, hc, hex⟩ := exists_affine_twoSlope_on_component hσ ⟨t, ht, hCt⟩
    exact ⟨ho, hc, hCt ▸ ⟨t, mem_connectedComponentIn ht⟩, hex⟩
  choose _ hconv hne s_slope hs_mem c_int heq_C using hF_prop
  have hcov_cl : (univ : Set ℝ) ⊆ ⋃ C : F, closure C.1 := by
    have hcl_compl : closure (scalarNonDiffSet σ)ᶜ = univ :=
      Dense.closure_eq fun x ↦ Metric.mem_closure_iff.mpr fun δ hδ ↦ by
        obtain ⟨y, hy_b, hy_d⟩ := exists_mem_of_isOpen_of_ae Metric.isOpen_ball
          (Metric.nonempty_ball.mpr hδ) (hL.ae_differentiableAt (μ := volume))
        exact ⟨y, by rw [mem_compl_iff, mem_scalarNonDiffSet_iff, not_not]; exact hy_d,
          Metric.mem_ball'.mp hy_b⟩
    have hunion : (scalarNonDiffSet σ)ᶜ = ⋃ C : F, C.1 := by
      ext y; constructor
      · intro hy; exact mem_iUnion.mpr ⟨⟨connectedComponentIn (scalarNonDiffSet σ)ᶜ y,
          hfin.mem_toFinset.mpr ⟨y, hy, rfl⟩⟩, mem_connectedComponentIn hy⟩
      · rintro ⟨_, ⟨C, rfl⟩, hyC⟩
        obtain ⟨t, ht, hCt⟩ := hfin.mem_toFinset.mp C.2
        exact connectedComponentIn_subset _ _ (by rwa [hCt])
    rw [← hcl_compl, hunion, closure_iUnion_of_finite]
  let eF : Fin F.card ≃ F := F.equivFin.symm
  obtain ⟨k, hk, ℓ, hℓ, a, b, ha_range, hrep⟩ :=
    ContinuousAffineMap.exists_max_min_real_of_polyhedral_cover convex_univ ⟨0, mem_univ 0⟩
      (C := fun r : Fin F.card ↦ closure (eF r).1)
      (s := fun r ↦ s_slope (eF r)) (c := fun r ↦ c_int (eF r))
      (fun r ↦ isConvexPolyhedron_closure_convex_real (hconv (eF r)) (hne (eF r)))
      (fun x hx ↦ by
        obtain ⟨C, hC⟩ := mem_iUnion.mp (hcov_cl hx)
        exact mem_iUnion.mpr ⟨eF.symm C, by simpa using hC⟩)
      (fun r ↦ ((heq_C (eF r)).closure hcont (by fun_prop)).mono inter_subset_right)
  obtain ⟨S, hS⟩ := twoSlopeMaxMinForm_of_raw (α := α) (β := β) hk hℓ (a := a) (b := b)
    fun i j ↦ by obtain ⟨r, hr⟩ := ha_range i j; exact hr ▸ hs_mem (eF r)
  exact ⟨S, fun x ↦ (hrep x (mem_univ x)).trans (hS x).symm⟩

/-! ### 2. Partition Approximation Density and Intended-Domain Boxes -/

private lemma piecewiseConstSum_eq_of_pairwiseDisjoint {n N : ℕ} {Ωs : Fin N → Set (Euc n)}
    (hdisj : Pairwise (fun i j ↦ Disjoint (Ωs i) (Ωs j))) (vals : Fin N → ℝ) {i : Fin N}
    {x : Euc n} (hx : x ∈ Ωs i) : piecewiseConstSum Ωs vals x = vals i := by
  rw [piecewiseConstSum_apply, Finset.sum_eq_single i
      (fun j _ hji ↦ indicator_of_notMem (disjoint_right.mp (hdisj hji) hx) _)
      (fun hi ↦ (hi (Finset.mem_univ i)).elim),
    indicator_of_mem hx]

/-- On the union $\bigcup_i \Omega_i$ of pairwise disjoint cells $\Omega_i \subseteq \Omega$,
`focusMap` with $A = B$, $d_i = 1$, and $\sigma_i = S.\mathrm{eval}(1 - \ell_i, -1 - \ell_i)$
equals `paramFocusLayer` evaluated at `piecewiseConstSum Ωs ℓ` and `piecewiseConstSum Ωs c`. -/
theorem focusMap_eq_paramFocusLayer_on_iUnion {n N : ℕ} {Ω : Set (Euc n)}
    {Ωs : Fin N → Set (Euc n)} (hdisj : Pairwise (fun i j ↦ Disjoint (Ωs i) (Ωs j)))
    (hsub : ∀ i, Ωs i ⊆ Ω) (B : Mat n) (b : Euc n) (ℓ c : Fin N → ℝ) (S : TwoSlopeMaxMinForm)
    {x : Euc n} (hx : x ∈ ⋃ i, Ωs i) :
    focusMap Ωs B B b ℓ c (fun _ ↦ 1) (fun i ↦ S.eval (1 - ℓ i) (-1 - ℓ i)) x =
      paramFocusLayer Ω B b S (piecewiseConstSum Ωs ℓ) (piecewiseConstSum Ωs c) x := by
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
  rw [focusMap_apply, Finset.sum_eq_single i
      (fun j _ hji ↦ indicator_of_notMem (disjoint_right.mp (hdisj hji) hxi) _)
      (fun hi ↦ (hi (Finset.mem_univ i)).elim),
    indicator_of_mem hxi, pieceLayer_apply, one_smul, paramFocusLayer_apply,
    indicator_of_mem (hsub i hxi), piecewiseConstSum_eq_of_pairwiseDisjoint hdisj ℓ hxi,
    piecewiseConstSum_eq_of_pairwiseDisjoint hdisj c hxi]

/-- A domain $\Omega \subseteq \mathbb{R}^n$ admits fine admissible partitions if for every
$\delta > 0$ there is an admissible partition $\{\Omega_i\}_{i=1}^N \in \mathcal{P}(\Omega)$
whose pieces each have Euclidean diameter strictly below $\delta$. -/
def AdmitsFineAdmissiblePartitions {n : ℕ} (Ω : Set (Euc n)) : Prop :=
  ∀ δ > 0, ∃ (N : ℕ) (Ωs : Fin N → Set (Euc n)),
    IsAdmissiblePartition Ω Ωs ∧ ∀ i : Fin N, ∀ x ∈ Ωs i, ∀ y ∈ Ωs i, ‖x - y‖ < δ

@[simp, grind =]
theorem admitsFineAdmissiblePartitions_iff {n : ℕ} {Ω : Set (Euc n)} :
    AdmitsFineAdmissiblePartitions Ω ↔ ∀ δ > 0, ∃ (N : ℕ) (Ωs : Fin N → Set (Euc n)),
      IsAdmissiblePartition Ω Ωs ∧ ∀ i : Fin N, ∀ x ∈ Ωs i, ∀ y ∈ Ωs i, ‖x - y‖ < δ := by rfl

/-- Axis-aligned closed box $\prod_{r=1}^n [\mathrm{lo}_r, \mathrm{hi}_r]$ in
`EuclideanSpace ℝ (Fin n)`. -/
def closedBox {n : ℕ} (lo hi : Fin n → ℝ) : Set (Euc n) :=
  {x : Euc n | ∀ r : Fin n, x r ∈ Icc (lo r) (hi r)}

theorem closedBox_def {n : ℕ} (lo hi : Fin n → ℝ) :
    closedBox lo hi = {x : Euc n | ∀ r : Fin n, x r ∈ Icc (lo r) (hi r)} := by rfl

@[simp, grind =]
theorem mem_closedBox_iff {n : ℕ} {lo hi : Fin n → ℝ} {x : Euc n} :
    x ∈ closedBox lo hi ↔ ∀ r : Fin n, x r ∈ Icc (lo r) (hi r) := by rfl

private noncomputable def eucSuccLinearIsometryEquiv (m : ℕ) :
    Euc (m + 1) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × Euc m) :=
  { toLinearEquiv :=
      { toFun := fun x ↦ WithLp.toLp 2 (x 0, WithLp.toLp 2 fun i : Fin m ↦ x i.succ)
        invFun := fun y ↦ WithLp.toLp 2 (Fin.cons y.fst y.snd.ofLp)
        map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by ext i; simp)
        map_smul' := fun _ _ ↦ WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by ext i; simp)
        left_inv := fun x ↦ by ext i; cases i using Fin.cases <;> simp
        right_inv := fun _ ↦ WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by ext i; simp) }
    norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_succ]
      simp [Real.norm_eq_abs] }

private lemma openBox_properties {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ r, a r < b r) :
    let U : Set (Euc n) := {x : Euc n | ∀ r, x r ∈ Ioo (a r) (b r)}
    IsOpen U ∧ Convex ℝ U ∧ IsConnected U ∧ closure U = closedBox a b ∧
      HasLipschitzZeroMeasureBoundary U := by
  intro U
  let eh := (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  have hpre : U = eh ⁻¹' (univ.pi fun r ↦ Ioo (a r) (b r)) := by ext x; simp [U, eh]
  have ho : IsOpen U :=
    hpre ▸ (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).preimage eh.continuous
  have hc : Convex ℝ U := fun x hx y hy u v hu hv huv r ↦ by
    simpa only [PiLp.add_apply, PiLp.smul_apply] using
      convex_Ioo (a r) (b r) (hx r) (hy r) hu hv huv
  have hne : U.Nonempty := ⟨WithLp.toLp 2 fun r ↦ (a r + b r) / 2,
    fun r ↦ ⟨left_lt_add_div_two.mpr (hab r), add_div_two_lt_right.mpr (hab r)⟩⟩
  have hcl : closure U = closedBox a b := by
    rw [hpre, ← eh.preimage_closure, closure_pi_set]
    ext x; simp only [mem_preimage, mem_univ_pi, closure_Ioo (hab _).ne, mem_closedBox_iff, eh]
    rfl
  have hlip : HasLipschitzZeroMeasureBoundary U := by
    rw [hasLipschitzZeroMeasureBoundary_iff]
    refine ⟨fun hn ↦ ?_, hc.closure.addHaar_frontier volume⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    simpa using hc.isLipschitzDomain_of_affineIsometryEquiv ho
      (eucSuccLinearIsometryEquiv m).toAffineIsometryEquiv
  exact ⟨ho, hc, ⟨hne, hc.isPreconnected⟩, hcl, hlip⟩

/-- Every nondegenerate compact box `closedBox lo hi` (`lo r < hi r`) in $\mathbb{R}^n$ is
compact, connected, and satisfies `AdmitsFineAdmissiblePartitions`. -/
theorem admitsFineAdmissiblePartitions_closedBox {n : ℕ} {lo hi : Fin n → ℝ}
    (hlt : ∀ r : Fin n, lo r < hi r) :
    IsCompact (closedBox lo hi) ∧ IsConnected (closedBox lo hi) ∧
      AdmitsFineAdmissiblePartitions (closedBox lo hi) := by
  let eh := (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  have hbox_img : closedBox lo hi = eh.symm '' (univ.pi fun r ↦ Icc (lo r) (hi r)) := by
    ext x; refine ⟨fun hx ↦ ⟨eh x, fun r _ ↦ mem_closedBox_iff.mp hx r, eh.symm_apply_apply x⟩,
      fun ⟨y, hy, hyx⟩ ↦ mem_closedBox_iff.mpr fun r ↦ hyx ▸ hy r (mem_univ r)⟩
  have hcpt : IsCompact (closedBox lo hi) :=
    hbox_img ▸ (isCompact_univ_pi fun _ ↦ isCompact_Icc).image eh.symm.continuous
  have hconv : Convex ℝ (closedBox lo hi) := fun x hx y hy u v hu hv huv r ↦ by
    simpa only [PiLp.add_apply, PiLp.smul_apply] using
      convex_Icc (lo r) (hi r) (hx r) (hy r) hu hv huv
  have hconn : IsConnected (closedBox lo hi) :=
    ⟨⟨WithLp.toLp 2 lo, fun r ↦ left_mem_Icc.mpr (hlt r).le⟩, hconv.isPreconnected⟩
  refine ⟨hcpt, hconn, admitsFineAdmissiblePartitions_iff.mpr fun δ hδ ↦ ?_⟩
  classical
  let Lmax : ℝ := 1 + ∑ r : Fin n, (hi r - lo r)
  have hLmax_pos : 0 < Lmax :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun r _ ↦ sub_nonneg.mpr (hlt r).le)
  have hwidth_le : ∀ r : Fin n, hi r - lo r ≤ Lmax := fun r ↦ by
    have hsum := Finset.single_le_sum (fun s _ ↦ sub_nonneg.mpr (hlt s).le) (Finset.mem_univ r)
    linarith
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (Real.sqrt n * Lmax / δ)
  let K : ℕ := M + 1; have hK_pos : 0 < K := Nat.succ_pos M
  have hK_real_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  let cellLo : (Fin n → Fin K) → Fin n → ℝ := fun g r ↦ Real.gridKnot (lo r) (hi r) K (g r)
  let cellHi : (Fin n → Fin K) → Fin n → ℝ :=
    fun g r ↦ Real.gridKnot (lo r) (hi r) K ((g r : ℕ) + 1)
  have hcell_lt : ∀ g r, cellLo g r < cellHi g r :=
    fun g r ↦ Real.strictMono_gridKnot (hlt r) hK_pos (Nat.lt_succ_self _)
  let eqv := Fintype.equivFin (Fin n → Fin K)
  let Ωs : Fin (Fintype.card (Fin n → Fin K)) → Set (Euc n) := fun i ↦
    {x : Euc n | ∀ r : Fin n, x r ∈ Ioo (cellLo (eqv.symm i) r) (cellHi (eqv.symm i) r)}
  refine ⟨Fintype.card (Fin n → Fin K), Ωs, isAdmissiblePartition_iff.mpr
    ⟨hcpt.isClosed, hconn, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i j hij; rw [disjoint_left]; intro x hxi hxj
    have hex_r : ∃ r, eqv.symm i r ≠ eqv.symm j r := by
      by_contra! hall; exact (eqv.symm.injective.ne hij) (funext hall)
    obtain ⟨r, hne_r⟩ := hex_r
    have hmono := (Real.strictMono_gridKnot (hlt r) hK_pos).monotone
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_r) with hlt_r | hgt_r
    · exact lt_irrefl (x r) (((hxi r).2.trans_le (hmono hlt_r)).trans (hxj r).1)
    · exact lt_irrefl (x r) (((hxj r).2.trans_le (hmono hgt_r)).trans (hxi r).1)
  · intro i; obtain ⟨ho, -, hc, -, -⟩ := openBox_properties (hcell_lt (eqv.symm i))
    refine ⟨fun x hx r ↦ ?_, ho, hc⟩
    exact ⟨(Real.gridKnot_mem_Icc (hlt r).le hK_pos (eqv.symm i r).2.le).1.trans (hx r).1.le,
      (hx r).2.le.trans (Real.gridKnot_mem_Icc (hlt r).le hK_pos (eqv.symm i r).2).2⟩
  · refine Subset.antisymm (fun x hx ↦ ?_) (iUnion_subset fun i ↦ ?_)
    · have hex_k : ∀ r : Fin n, ∃ k : Fin K,
          x r ∈ Icc (Real.gridKnot (lo r) (hi r) K k)
            (Real.gridKnot (lo r) (hi r) K ((k : ℕ) + 1)) := fun r ↦ by
        have hsub : Order.IsIntervalSubdivision (fun m ↦ Real.gridKnot (lo r) (hi r) K m)
            (lo r) (hi r) := Order.isIntervalSubdivision_iff.mpr
          ⟨(Real.strictMono_gridKnot (hlt r) hK_pos).monotone.comp fun _ _ h ↦ h,
            Real.gridKnot_zero _ _ _, Real.gridKnot_self hK_pos.ne'⟩
        have hxr := hx r
        rw [← hsub.iUnion_Icc_castSucc_succ hK_pos, mem_iUnion] at hxr; exact hxr
      choose g hg using hex_k
      refine mem_iUnion.mpr ⟨eqv g, ?_⟩
      have hcl : closure (Ωs (eqv g)) = closedBox (cellLo g) (cellHi g) := by
        simpa [Ωs] using (openBox_properties (hcell_lt g)).2.2.2.1
      rwa [hcl, mem_closedBox_iff]
    · rw [(openBox_properties (hcell_lt (eqv.symm i))).2.2.2.1]
      intro x hx r
      exact ⟨(Real.gridKnot_mem_Icc (hlt r).le hK_pos (eqv.symm i r).2.le).1.trans (hx r).1,
        (hx r).2.trans (Real.gridKnot_mem_Icc (hlt r).le hK_pos (eqv.symm i r).2).2⟩
  · exact fun i ↦ (openBox_properties (hcell_lt (eqv.symm i))).2.2.2.2
  · intro i x hx y hy
    have hsup_le : supNorm (x - y) ≤ Lmax / K :=
      (supNorm_le_iff (div_nonneg hLmax_pos.le hK_real_pos.le)).mpr fun r ↦ by
        have hstep := Real.gridKnot_succ_sub (lo r) (hi r) K (eqv.symm i r)
        have habs : |(x - y) r| ≤ (hi r - lo r) / K := by
          rw [PiLp.sub_apply, abs_sub_le_iff]
          exact ⟨by linarith [(hx r).1, (hx r).2, (hy r).1, (hy r).2, hstep],
            by linarith [(hx r).1, (hx r).2, (hy r).1, (hy r).2, hstep]⟩
        exact habs.trans (div_le_div_of_nonneg_right (hwidth_le r) hK_real_pos.le)
    have hK_gt : Real.sqrt n * Lmax / δ < K := hM_gt.trans (by exact_mod_cast Nat.lt_succ_self M)
    have hmul_lt : Real.sqrt n * (Lmax / K) < δ := by
      rw [← mul_div_assoc]
      exact (div_lt_iff₀ hK_real_pos).mpr ((div_lt_iff₀ hδ).mp hK_gt |>.trans_eq (mul_comm _ _))
    exact (norm_le_sqrt_mul_supNorm (x - y)).trans_lt <|
      (mul_le_mul_of_nonneg_left hsup_le (Real.sqrt_nonneg n)).trans_lt hmul_lt

private lemma abs_eval_twoSlopeMaxMinForm_sub_le (S : TwoSlopeMaxMinForm) (u v t : ℝ) :
    |S.eval (1 - u) (-1 - u) t - S.eval (1 - v) (-1 - v) t| ≤ |u - v| * |t| := by
  have hsup : ∀ u' v', S.eval (1 - u') (-1 - u') t - S.eval (1 - v') (-1 - v') t ≤
      |u' - v'| * |t| := fun u' v' ↦ by
    rw [TwoSlopeMaxMinForm.eval_apply, TwoSlopeMaxMinForm.eval_apply, sub_le_iff_le_add]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have hinf : (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, S.hℓ i⟩⟩) fun j ↦
        (if S.slopeChoice i j then 1 - u' else -1 - u') * t + S.intercept i j) -
        |u' - v'| * |t| ≤ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, S.hℓ i⟩⟩) fun j ↦
          (if S.slopeChoice i j then 1 - v' else -1 - v') * t + S.intercept i j := by
      refine Finset.le_inf' _ _ fun j _ ↦ ?_
      have hj := Finset.inf'_le (fun j ↦
        (if S.slopeChoice i j then 1 - u' else -1 - u') * t + S.intercept i j) (Finset.mem_univ j)
      have hb : ((if S.slopeChoice i j then 1 - u' else -1 - u') * t + S.intercept i j) -
          ((if S.slopeChoice i j then 1 - v' else -1 - v') * t + S.intercept i j) ≤
          |u' - v'| * |t| := by
        have hdiff : ((if S.slopeChoice i j then 1 - u' else -1 - u') * t + S.intercept i j) -
            ((if S.slopeChoice i j then 1 - v' else -1 - v') * t + S.intercept i j) =
            -(u' - v') * t := by cases S.slopeChoice i j <;> simp <;> ring
        exact hdiff ▸ (le_abs_self _).trans_eq (by rw [abs_mul, abs_neg])
      linarith
    have hle := Finset.le_sup' (fun i ↦
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, S.hℓ i⟩⟩) fun j ↦
        (if S.slopeChoice i j then 1 - v' else -1 - v') * t + S.intercept i j)
      (Finset.mem_univ i)
    linarith
  rw [abs_sub_le_iff]
  exact ⟨hsup u v, by simpa [abs_sub_comm] using hsup v u⟩

private lemma transpose_isOrthonormalCols {n : ℕ} {B : Mat n}
    (hB : B ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Bᵀ.IsOrthonormalCols :=
  Matrix.isOrthonormalCols_of_mem_orthogonalGroup
    ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mpr
      (by rw [Matrix.transpose_transpose]; exact (Matrix.mem_orthogonalGroup_iff _ _).mp hB))

/-- Partition approximation density for `paramFocusLayer`: on any compact domain
$\Omega \subseteq \mathbb{R}^n$ admitting fine admissible partitions, any orthogonal matrix
$B \in \mathcal{O}(n)$, bias $b \in \mathbb{R}^n$, template $S$, tolerance $\varepsilon > 0$, and
continuous functions $m, q : \Omega \to \mathbb{R}$ can be approximated within $\varepsilon$ in
`supNorm` across $\bigcup_i \Omega_i$ (and almost everywhere on $\Omega$) by piecewise-constant
coefficients on an admissible partition $\{\Omega_i\} \in \mathcal{P}(\Omega)$. -/
theorem exists_partition_approx_paramFocusLayer {n : ℕ} {Ω : Set (Euc n)}
    (hΩ_cpt : IsCompact Ω) (hΩ_part : AdmitsFineAdmissiblePartitions Ω)
    {B : Mat n} (hB : B ∈ Matrix.orthogonalGroup (Fin n) ℝ) (b : Euc n)
    (S : TwoSlopeMaxMinForm) {ε : ℝ} (hε : 0 < ε) {m q : Euc n → ℝ}
    (hm : ContinuousOn m Ω) (hq : ContinuousOn q Ω) :
    ∃ (N : ℕ) (Ωs : Fin N → Set (Euc n)) (ms qs : Fin N → ℝ),
      IsAdmissiblePartition Ω Ωs ∧
        (∀ x ∈ ⋃ i, Ωs i, supNorm (paramFocusLayer Ω B b S m q x -
          paramFocusLayer Ω B b S (piecewiseConstSum Ωs ms) (piecewiseConstSum Ωs qs) x) < ε) ∧
        (∀ᵐ x ∂(volume.restrict Ω), supNorm (paramFocusLayer Ω B b S m q x -
          paramFocusLayer Ω B b S (piecewiseConstSum Ωs ms)
            (piecewiseConstSum Ωs qs) x) < ε) := by
  classical
  obtain ⟨MΩ, hMΩ_sub⟩ := hΩ_cpt.isBounded.subset_ball (0 : Euc n)
  let R : ℝ := max MΩ 1
  have hnorm_le_R : ∀ x ∈ Ω, ‖x‖ ≤ R :=
    fun x hx ↦ (by simpa using hMΩ_sub hx : ‖x‖ < MΩ).le.trans (le_max_left MΩ 1)
  let C : ℝ := 1 + R + Real.sqrt n * (R + ‖b‖)
  have hC_pos : 0 < C := by positivity
  let ηm : ℝ := ε / (2 * C)
  have hηm_pos : 0 < ηm := div_pos hε (mul_pos two_pos hC_pos)
  obtain ⟨δm, hδm_pos, hδm⟩ := Metric.uniformContinuousOn_iff.mp
    (hΩ_cpt.uniformContinuousOn_of_continuous hm) ηm hηm_pos
  obtain ⟨δq, hδq_pos, hδq⟩ := Metric.uniformContinuousOn_iff.mp
    (hΩ_cpt.uniformContinuousOn_of_continuous hq) (ε / 2) (half_pos hε)
  obtain ⟨N, Ωs, hadm, hdiam⟩ :=
    (admitsFineAdmissiblePartitions_iff.mp hΩ_part) (min δm δq) (lt_min hδm_pos hδq_pos)
  have hsub : ∀ i, Ωs i ⊆ Ω := fun i ↦ ((isAdmissiblePartition_iff.mp hadm).2.2.2.1 i).1
  have hdisj := (isAdmissiblePartition_iff.mp hadm).2.2.1
  let ms : Fin N → ℝ := fun i ↦ if h : (Ωs i).Nonempty then m h.some else 0
  let qs : Fin N → ℝ := fun i ↦ if h : (Ωs i).Nonempty then q h.some else 0
  have hpt : ∀ x ∈ ⋃ i, Ωs i, supNorm (paramFocusLayer Ω B b S m q x -
      paramFocusLayer Ω B b S (piecewiseConstSum Ωs ms) (piecewiseConstSum Ωs qs) x) < ε := by
    intro x hx; obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    have hne : (Ωs i).Nonempty := ⟨x, hxi⟩; let xi := hne.some
    have hdist : dist x xi < min δm δq := dist_eq_norm x xi ▸ hdiam i x hxi xi hne.some_mem
    have hm_lt : |m x - piecewiseConstSum Ωs ms x| ≤ ηm := by
      rw [piecewiseConstSum_eq_of_pairwiseDisjoint hdisj ms hxi]
      dsimp only [ms]; rw [dite_eq_left hne, ← Real.dist_eq]
      exact (hδm x (hsub i hxi) xi (hsub i hne.some_mem) (hdist.trans_le (min_le_left _ _))).le
    have hq_lt : |q x - piecewiseConstSum Ωs qs x| < ε / 2 := by
      rw [piecewiseConstSum_eq_of_pairwiseDisjoint hdisj qs hxi]
      dsimp only [qs]; rw [dite_eq_left hne, ← Real.dist_eq]
      exact hδq x (hsub i hxi) xi (hsub i hne.some_mem) (hdist.trans_le (min_le_right _ _))
    let dm := m x - piecewiseConstSum Ωs ms x; let dq := q x - piecewiseConstSum Ωs qs x
    let dv := entrywiseMap (S.eval (1 - m x) (-1 - m x)) (B.toEuclideanLin x + b) -
      entrywiseMap (S.eval (1 - piecewiseConstSum Ωs ms x) (-1 - piecewiseConstSum Ωs ms x))
        (B.toEuclideanLin x + b)
    have hdiff_eq : paramFocusLayer Ω B b S m q x -
        paramFocusLayer Ω B b S (piecewiseConstSum Ωs ms) (piecewiseConstSum Ωs qs) x =
        (dm • x + Bᵀ.toEuclideanLin dv) + dq • onesVec n := by
      rw [paramFocusLayer_apply, paramFocusLayer_apply, indicator_of_mem (hsub i hxi),
        indicator_of_mem (hsub i hxi)]
      dsimp only [dm, dq, dv]; rw [map_sub, sub_smul, sub_smul]; abel
    have hBxb : ‖B.toEuclideanLin x + b‖ ≤ R + ‖b‖ := (norm_add_le _ _).trans <|
      add_le_add (((Matrix.isOrthonormalCols_of_mem_orthogonalGroup hB).norm_toEuclideanLin
        x).trans_le (hnorm_le_R x (hsub i hxi))) le_rfl
    have hdv_sup : supNorm dv ≤ |dm| * (R + ‖b‖) :=
      (supNorm_le_iff (mul_nonneg (abs_nonneg dm) (by positivity))).mpr fun r ↦ by
        rw [PiLp.sub_apply, entrywiseMap_apply, entrywiseMap_apply]
        exact (abs_eval_twoSlopeMaxMinForm_sub_le S (m x) (piecewiseConstSum Ωs ms x)
          ((B.toEuclideanLin x + b) r)).trans <|
          mul_le_mul_of_nonneg_left
            ((abs_apply_le_supNorm _ r).trans ((supNorm_le_norm _).trans hBxb)) (abs_nonneg dm)
    have hBT_dv : supNorm (Bᵀ.toEuclideanLin dv) ≤ |dm| * (Real.sqrt n * (R + ‖b‖)) := by
      calc supNorm (Bᵀ.toEuclideanLin dv) ≤ ‖Bᵀ.toEuclideanLin dv‖ := supNorm_le_norm _
        _ = ‖dv‖ := (transpose_isOrthonormalCols hB).norm_toEuclideanLin dv
        _ ≤ Real.sqrt n * supNorm dv := norm_le_sqrt_mul_supNorm dv
        _ ≤ Real.sqrt n * (|dm| * (R + ‖b‖)) :=
            mul_le_mul_of_nonneg_left hdv_sup (Real.sqrt_nonneg n)
        _ = |dm| * (Real.sqrt n * (R + ‖b‖)) := by ring
    have hdmx : supNorm (dm • x) ≤ |dm| * R := by
      rw [supNorm_smul]
      exact mul_le_mul_of_nonneg_left
        ((supNorm_le_norm x).trans (hnorm_le_R x (hsub i hxi))) (abs_nonneg dm)
    have hdq_sup : supNorm (dq • onesVec n) ≤ |dq| := by
      rw [supNorm_smul]
      exact (mul_le_mul_of_nonneg_left ((supNorm_le_iff zero_le_one).mpr fun _ ↦ by simp)
        (abs_nonneg dq)).trans_eq (mul_one _)
    have hfirst : supNorm (dm • x + Bᵀ.toEuclideanLin dv) ≤ ε / 2 := by
      calc supNorm (dm • x + Bᵀ.toEuclideanLin dv)
          ≤ supNorm (dm • x) + supNorm (Bᵀ.toEuclideanLin dv) := supNorm_add_le _ _
        _ ≤ |dm| * (R + Real.sqrt n * (R + ‖b‖)) := by linarith
        _ ≤ ηm * C := mul_le_mul hm_lt (by dsimp [C]; linarith) (by positivity) hηm_pos.le
        _ = ε / 2 := by dsimp [ηm]; field_simp [hC_pos.ne']
    rw [hdiff_eq]
    exact (supNorm_add_le _ _).trans_lt
      ((add_lt_add_of_le_of_lt hfirst (hdq_sup.trans_lt hq_lt)).trans_eq (add_halves ε))
  refine ⟨N, Ωs, ms, qs, hadm, hpt, ?_⟩
  have hae : ∀ᵐ x ∂(volume.restrict Ω), x ∈ ⋃ i, Ωs i := by
    rw [ae_restrict_iff' hΩ_cpt.isClosed.measurableSet, ae_iff]
    exact measure_mono_null (fun x hx ↦ by rw [Set.mem_ofPred_eq, not_imp] at hx; exact hx)
      hadm.volume_diff_iUnion_eq_zero
  exact hae.mono fun x hx ↦ hpt x hx

/-- Unconditional partition approximation density on any nondegenerate compact box
`closedBox lo hi` (`lo r < hi r`), discharging `AdmitsFineAdmissiblePartitions` automatically. -/
theorem exists_partition_approx_paramFocusLayer_closedBox {n : ℕ} {lo hi : Fin n → ℝ}
    (hlt : ∀ r : Fin n, lo r < hi r) {B : Mat n} (hB : B ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (b : Euc n) (S : TwoSlopeMaxMinForm) {ε : ℝ} (hε : 0 < ε) {m q : Euc n → ℝ}
    (hm : ContinuousOn m (closedBox lo hi)) (hq : ContinuousOn q (closedBox lo hi)) :
    ∃ (N : ℕ) (Ωs : Fin N → Set (Euc n)) (ms qs : Fin N → ℝ),
      IsAdmissiblePartition (closedBox lo hi) Ωs ∧
        (∀ x ∈ ⋃ i, Ωs i, supNorm (paramFocusLayer (closedBox lo hi) B b S m q x -
          paramFocusLayer (closedBox lo hi) B b S
            (piecewiseConstSum Ωs ms) (piecewiseConstSum Ωs qs) x) < ε) ∧
        (∀ᵐ x ∂(volume.restrict (closedBox lo hi)),
          supNorm (paramFocusLayer (closedBox lo hi) B b S m q x -
            paramFocusLayer (closedBox lo hi) B b S
              (piecewiseConstSum Ωs ms) (piecewiseConstSum Ωs qs) x) < ε) := by
  obtain ⟨hcpt, -, hpart⟩ := admitsFineAdmissiblePartitions_closedBox hlt
  exact exists_partition_approx_paramFocusLayer hcpt hpart hB b S hε hm hq

/-! ### 3. Limit Layers, Jacobians, and Singular-Value Perturbation -/

/-- Specializing `paramFocusLayer` to `B`, `b`, and `TwoSlopeMaxMinForm.maxTwoSlopes` for
$B \in \mathcal{O}(n)$ recovers `reluLimitLayer B b m q` on $\Omega$. -/
theorem paramFocusLayer_maxTwoSlopes_eq_reluLimitLayer {n : ℕ} {Ω : Set (Euc n)} {B : Mat n}
    (hB : B ∈ Matrix.orthogonalGroup (Fin n) ℝ) (b : Euc n) (m q : Euc n → ℝ) {x : Euc n}
    (hx : x ∈ Ω) :
    paramFocusLayer Ω B b TwoSlopeMaxMinForm.maxTwoSlopes m q x =
      reluLimitLayer B b m q x := by
  have hBTB : Bᵀ * B = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hB
  have hmax : ∀ s : ℝ, TwoSlopeMaxMinForm.maxTwoSlopes.eval (1 - m x) (-1 - m x) s =
      (1 - m x) * s + 2 * Real.relu (-s) := fun s ↦ by
    rw [TwoSlopeMaxMinForm.eval_maxTwoSlopes, Real.relu_def]
    rcases le_total 0 (-s) with hs | hs
    · rw [max_eq_right (mul_le_mul_of_nonpos_right (by linarith) (by linarith)), max_eq_right hs]
      ring
    · rw [max_eq_left (mul_le_mul_of_nonneg_right (by linarith) (by linarith)), max_eq_left hs]
      ring
  let u := B.toEuclideanLin x + b
  have hentry : entrywiseMap (TwoSlopeMaxMinForm.maxTwoSlopes.eval (1 - m x) (-1 - m x)) u =
      (1 - m x) • u + (2 : ℝ) • entrywiseMap Real.relu (-u) := by
    ext r; simp only [entrywiseMap_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
      smul_eq_mul, hmax (u r)]
  have hBT_u : Bᵀ.toEuclideanLin u = x + Bᵀ.toEuclideanLin b := by
    dsimp only [u]; rw [map_add]
    have hBBx : Bᵀ.toEuclideanLin (B.toEuclideanLin x) = x := by
      ext r; change (Bᵀ *ᵥ (B *ᵥ x.ofLp)) r = x.ofLp r
      rw [Matrix.mulVec_mulVec, hBTB, Matrix.one_mulVec]
    rw [hBBx]
  rw [paramFocusLayer_apply, indicator_of_mem hx, show B.toEuclideanLin x + b = u from rfl,
    hentry, map_add, map_smul, map_smul, hBT_u, reluLimitLayer_apply,
    show -B.toEuclideanLin x - b = -u by dsimp only [u]; abel]
  abel

private noncomputable def reluReflectMap {n : ℕ} (B : Mat n) (b x : Euc n) : Euc n :=
  x + (2 : ℝ) • Bᵀ.toEuclideanLin (entrywiseMap Real.relu (-B.toEuclideanLin x - b))

private noncomputable def reluSkipPerturb {n : ℕ} (B : Mat n) (b : Euc n) (m q : Euc n → ℝ)
    (x : Euc n) : Euc n := q x • onesVec n + (1 - m x) • Bᵀ.toEuclideanLin b

private lemma reluLimitLayer_eq_perturb_add_reflect {n : ℕ} (B : Mat n) (b : Euc n)
    (m q : Euc n → ℝ) :
    reluLimitLayer B b m q = fun x ↦ reluSkipPerturb B b m q x + reluReflectMap B b x :=
  funext fun x ↦ reluLimitLayer_eq_add B b m q x

private lemma diagZeroOne_orthogonal {n : ℕ} {B : Mat n}
    (hB : B ∈ Matrix.orthogonalGroup (Fin n) ℝ) {d : Fin n → ℝ}
    (hd : ∀ r, d r = 0 ∨ d r = 1) :
    (1 - (2 : ℝ) • (Bᵀ * Matrix.diagonal d * B)) ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  have hBBT : B * Bᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hB
  have hd_sq : Matrix.diagonal d * Matrix.diagonal d = Matrix.diagonal d := by
    rw [Matrix.diagonal_mul_diagonal]
    ext r s; rcases hd r with hr | hr <;> simp [Matrix.diagonal, hr]
  have hsymm : (1 - (2 : ℝ) • (Bᵀ * Matrix.diagonal d * B))ᵀ =
      1 - (2 : ℝ) • (Bᵀ * Matrix.diagonal d * B) := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  rw [Matrix.mem_orthogonalGroup_iff', hsymm]
  have hsq : (Bᵀ * Matrix.diagonal d * B) * (Bᵀ * Matrix.diagonal d * B) =
      Bᵀ * Matrix.diagonal d * B := by
    calc (Bᵀ * Matrix.diagonal d * B) * (Bᵀ * Matrix.diagonal d * B)
        = Bᵀ * Matrix.diagonal d * (B * Bᵀ) * Matrix.diagonal d * B := by
            simp only [Matrix.mul_assoc]
      _ = Bᵀ * (Matrix.diagonal d * Matrix.diagonal d) * B := by
            rw [hBBT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Bᵀ * Matrix.diagonal d * B := by rw [hd_sq]
  calc (1 - (2 : ℝ) • (Bᵀ * Matrix.diagonal d * B)) *
        (1 - (2 : ℝ) • (Bᵀ * Matrix.diagonal d * B))
      = 1 - (4 : ℝ) • (Bᵀ * Matrix.diagonal d * B) +
          (4 : ℝ) • ((Bᵀ * Matrix.diagonal d * B) * (Bᵀ * Matrix.diagonal d * B)) := by
        ext r s; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul]; ring
    _ = 1 := by rw [hsq, sub_add_cancel]

private lemma lipschitzWith_one_reluReflectMap {n : ℕ} {B : Mat n}
    (hB : B ∈ Matrix.orthogonalGroup (Fin n) ℝ) (b : Euc n) :
    LipschitzWith 1 (reluReflectMap B b) := by
  have hB_orth := Matrix.isOrthonormalCols_of_mem_orthogonalGroup hB
  have hBTB : Bᵀ * B = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hB
  have habs_id : ∀ s : ℝ, s + 2 * Real.relu (-s) = |s| := fun s ↦ by
    rw [Real.relu_def]; rcases le_total 0 (-s) with hs | hs
    · rw [max_eq_right hs, abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left hs, abs_of_nonneg (by linarith)]; ring
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  let ux := B.toEuclideanLin x + b; let uy := B.toEuclideanLin y + b
  have hrel : ∀ z : Euc n, reluReflectMap B b z =
      Bᵀ.toEuclideanLin (entrywiseMap abs (B.toEuclideanLin z + b)) - Bᵀ.toEuclideanLin b :=
    fun z ↦ by
      have hBBz : Bᵀ.toEuclideanLin (B.toEuclideanLin z) = z := by
        ext r; change (Bᵀ *ᵥ (B *ᵥ z.ofLp)) r = z.ofLp r
        rw [Matrix.mulVec_mulVec, hBTB, Matrix.one_mulVec]
      have heq_in : entrywiseMap abs (B.toEuclideanLin z + b) =
          (B.toEuclideanLin z + b) + (2 : ℝ) • entrywiseMap Real.relu (-B.toEuclideanLin z - b) :=
        by
          ext r; simp only [entrywiseMap_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply,
            PiLp.smul_apply, smul_eq_mul]
          rw [show -(B.toEuclideanLin z) r - b r = -((B.toEuclideanLin z) r + b r) by ring,
            habs_id]
      rw [heq_in, map_add, map_add, map_smul, hBBz, reluReflectMap]; abel
  have hgx_sub : reluReflectMap B b x - reluReflectMap B b y =
      Bᵀ.toEuclideanLin (entrywiseMap abs ux - entrywiseMap abs uy) := by
    rw [hrel x, hrel y, map_sub]; dsimp only [ux, uy]; abel
  rw [hgx_sub, (transpose_isOrthonormalCols hB).norm_toEuclideanLin]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← hB_orth.norm_toEuclideanLin (x - y),
    show B.toEuclideanLin (x - y) = ux - uy by dsimp [ux, uy]; rw [map_sub]; abel,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  simp only [PiLp.sub_apply, entrywiseMap_apply, Real.norm_eq_abs, sq_abs]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub (ux r) (uy r)) 2
  rwa [sq_abs, sq_abs] at hsq

private lemma reluReflectMap_decomp {n : ℕ} (B : Mat n) (b : Euc n) (d : Fin n → ℝ) (z : Euc n) :
    reluReflectMap B b z =
      ((1 - (2 : ℝ) • (Bᵀ * Matrix.diagonal d * B)).toEuclideanLin z -
        (2 : ℝ) • (Bᵀ * Matrix.diagonal d).toEuclideanLin b) +
      (2 : ℝ) • Bᵀ.toEuclideanLin
        (entrywiseMap Real.relu (-B.toEuclideanLin z - b) -
          (Matrix.diagonal d).toEuclideanLin (-B.toEuclideanLin z - b)) := by
  let u := -B.toEuclideanLin z - b
  have hmul1 : Bᵀ.toEuclideanLin ((Matrix.diagonal d).toEuclideanLin u) =
      (Bᵀ * Matrix.diagonal d).toEuclideanLin u := by
    ext r; exact congrFun (Matrix.mulVec_mulVec u.ofLp Bᵀ (Matrix.diagonal d)) r
  have hmul2 : (Bᵀ * Matrix.diagonal d).toEuclideanLin (B.toEuclideanLin z) =
      (Bᵀ * Matrix.diagonal d * B).toEuclideanLin z := by
    ext r; exact congrFun (Matrix.mulVec_mulVec z.ofLp (Bᵀ * Matrix.diagonal d) B) r
  have hone : (1 : Mat n).toEuclideanLin z = z := by
    ext r; exact congrFun (Matrix.one_mulVec z.ofLp) r
  have hRz : (1 - (2 : ℝ) • (Bᵀ * Matrix.diagonal d * B)).toEuclideanLin z =
      z - (2 : ℝ) • (Bᵀ * Matrix.diagonal d * B).toEuclideanLin z := by
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hone]
  have hlin : z + (2 : ℝ) • Bᵀ.toEuclideanLin ((Matrix.diagonal d).toEuclideanLin u) =
      (1 - (2 : ℝ) • (Bᵀ * Matrix.diagonal d * B)).toEuclideanLin z -
        (2 : ℝ) • (Bᵀ * Matrix.diagonal d).toEuclideanLin b := by
    rw [hmul1, show u = -B.toEuclideanLin z - b from rfl, map_sub, map_neg, hmul2, hRz,
      smul_sub, smul_neg]; abel
  rw [← hlin, reluReflectMap, show -B.toEuclideanLin z - b = u from rfl]
  simp only [map_sub, smul_sub]; abel

private lemma hasFDerivAt_reluReflectMap_of_ne_zero {n : ℕ} (B : Mat n) (b : Euc n) {x : Euc n}
    (hne : ∀ r : Fin n, (-B.toEuclideanLin x - b) r ≠ 0) :
    let d : Fin n → ℝ := fun r ↦ if 0 < (-B.toEuclideanLin x - b) r then 1 else 0
    let R : Mat n := 1 - (2 : ℝ) • (Bᵀ * Matrix.diagonal d * B)
    (reluReflectMap B b =ᶠ[𝓝 x] fun z ↦
      R.toEuclideanLin z - (2 : ℝ) • (Bᵀ * Matrix.diagonal d).toEuclideanLin b) ∧
      HasFDerivAt (reluReflectMap B b) (LinearMap.toContinuousLinearMap R.toEuclideanLin) x := by
  intro d R; let u : Euc n → Euc n := fun z ↦ -B.toEuclideanLin z - b
  have hopen : IsOpen {z : Euc n | ∀ r : Fin n, 0 < u z r * u x r} := by
    rw [show {z : Euc n | ∀ r : Fin n, 0 < u z r * u x r} =
        ⋂ r : Fin n, (fun z : Euc n ↦ u z r * u x r) ⁻¹' Ioi 0 by ext z; simp]
    exact isOpen_iInter_of_finite fun r ↦ isOpen_Ioi.preimage
      (((EuclideanSpace.proj r).continuous.comp (((LinearMap.toContinuousLinearMap
        B.toEuclideanLin).continuous.neg).sub continuous_const)).mul continuous_const)
  have hev : reluReflectMap B b =ᶠ[𝓝 x] fun z ↦
      R.toEuclideanLin z - (2 : ℝ) • (Bᵀ * Matrix.diagonal d).toEuclideanLin b := by
    refine Filter.eventuallyEq_of_mem
      (hopen.mem_nhds fun r ↦ mul_self_pos.mpr (hne r)) fun z hz ↦ ?_
    have hentry :
        entrywiseMap Real.relu (u z) - (Matrix.diagonal d).toEuclideanLin (u z) = 0 := by
      ext r
      have hdiag : ((Matrix.diagonal d).toEuclideanLin (u z)) r = d r * u z r := by
        change (Matrix.diagonal d *ᵥ (u z).ofLp) r = _; rw [Matrix.mulVec_diagonal]
      rw [PiLp.sub_apply, PiLp.zero_apply, entrywiseMap_apply, hdiag]
      by_cases hpos : 0 < u x r
      · dsimp only [d]; rw [ite_eq_left_iff.mpr fun h ↦ (h hpos).elim, one_mul,
          Real.relu_of_nonneg (pos_of_mul_pos_left (hz r) hpos.le).le, sub_self]
      · have hneg : u x r < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hne r)
        dsimp only [d]; rw [ite_eq_right_iff.mpr fun h ↦ (hpos h).elim, zero_mul,
          Real.relu_of_nonpos (neg_of_mul_pos_left (hz r) hneg.le).le, sub_zero]
    rw [reluReflectMap_decomp B b d z, show -B.toEuclideanLin z - b = u z from rfl, hentry,
      map_zero, smul_zero, add_zero]
  have haff : HasFDerivAt
      (fun z ↦ R.toEuclideanLin z - (2 : ℝ) • (Bᵀ * Matrix.diagonal d).toEuclideanLin b)
      (LinearMap.toContinuousLinearMap R.toEuclideanLin) x := by
    simpa using
      ((LinearMap.toContinuousLinearMap R.toEuclideanLin).hasFDerivAt (x := x)).sub_const
        ((2 : ℝ) • (Bᵀ * Matrix.diagonal d).toEuclideanLin b)
  exact ⟨hev, haff.congr_of_eventuallyEq hev⟩

/-- Explicit Fréchet differentiability and Jacobian matrix formula for `reluLimitLayer B b m q` at
every point $x \in \mathbb{R}^n$ where $m$ and $q$ are differentiable and $(-Bx - b)_i \ne 0$ for
all $i$. -/
theorem jacobianMatrix_reluLimitLayer {n : ℕ} (B : Mat n) (b : Euc n) {m q : Euc n → ℝ}
    {x : Euc n} (hm : DifferentiableAt ℝ m x) (hq : DifferentiableAt ℝ q x)
    (hne : ∀ i : Fin n, (-B.toEuclideanLin x - b) i ≠ 0) :
    DifferentiableAt ℝ (reluLimitLayer B b m q) x ∧
      EuclideanSpace.jacobianMatrix (reluLimitLayer B b m q) x =
        Matrix.vecMulVec (onesVec n).ofLp (gradient q x).ofLp -
          Matrix.vecMulVec (Bᵀ.toEuclideanLin b).ofLp (gradient m x).ofLp +
          (1 - (2 : ℝ) • (Bᵀ * Matrix.diagonal
            (fun i ↦ if 0 < (-B.toEuclideanLin x - b) i then (1 : ℝ) else 0) * B)) := by
  let d : Fin n → ℝ := fun i ↦ if 0 < (-B.toEuclideanLin x - b) i then 1 else 0
  let R := 1 - (2 : ℝ) • (Bᵀ * Matrix.diagonal d * B)
  obtain ⟨-, hg_fd⟩ := hasFDerivAt_reluReflectMap_of_ne_zero B b hne
  have hq_fd := hasGradientAt_iff_hasFDerivAt.mp hq.hasGradientAt
  have hm_fd := hasGradientAt_iff_hasFDerivAt.mp hm.hasGradientAt
  have hh_fd := (hq_fd.smul_const (onesVec n)).add
    ((by simpa using hm_fd.const_sub (1 : ℝ) : HasFDerivAt (fun z ↦ 1 - m z)
      (-(InnerProductSpace.toDual ℝ (Euc n) (gradient m x))) x).smul_const (Bᵀ.toEuclideanLin b))
  have hf_fd : HasFDerivAt (reluLimitLayer B b m q)
      (((InnerProductSpace.toDual ℝ (Euc n) (gradient q x)).smulRight (onesVec n) +
        (-(InnerProductSpace.toDual ℝ (Euc n) (gradient m x))).smulRight (Bᵀ.toEuclideanLin b)) +
        LinearMap.toContinuousLinearMap R.toEuclideanLin) x := by
    rw [reluLimitLayer_eq_perturb_add_reflect]; exact hh_fd.add hg_fd
  refine ⟨hf_fd.differentiableAt, hf_fd.jacobianMatrix_eq fun v ↦ ?_⟩
  ext i
  have hvecMulVec : ∀ (u w : Euc n), (Matrix.vecMulVec u.ofLp w.ofLp *ᵥ v.ofLp) i =
      ⟪w, v⟫_ℝ * u i := fun u w ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hR_apply : (R.toEuclideanLin v) i = (R *ᵥ v.ofLp) i := rfl
  rw [add_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smulRight_apply, neg_apply, InnerProductSpace.toDual_apply_apply,
    InnerProductSpace.toDual_apply_apply, LinearMap.coe_toContinuousLinearMap',
    PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
    hR_apply]
  change ⟪gradient q x, v⟫_ℝ * (onesVec n) i + -⟪gradient m x, v⟫_ℝ * (Bᵀ.toEuclideanLin b) i +
      (R *ᵥ v.ofLp) i =
    (WithLp.toLp 2 ((Matrix.vecMulVec (onesVec n).ofLp (gradient q x).ofLp -
      Matrix.vecMulVec (Bᵀ.toEuclideanLin b).ofLp (gradient m x).ofLp + R) *ᵥ v.ofLp)).ofLp i
  rw [WithLp.ofLp_toLp, Matrix.add_mulVec,
    Matrix.sub_mulVec (Matrix.vecMulVec (onesVec n).ofLp (gradient q x).ofLp)
      (Matrix.vecMulVec (Bᵀ.toEuclideanLin b).ofLp (gradient m x).ofLp) v.ofLp]
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [hvecMulVec (onesVec n) (gradient q x), hvecMulVec (Bᵀ.toEuclideanLin b) (gradient m x)]
  ring

private lemma lipschitzOnWith_reluSkipPerturb {n : ℕ} {Ω : Set (Euc n)} (B : Mat n) (b : Euc n)
    {Km Kq : ℝ≥0} {m q : Euc n → ℝ} (hm : LipschitzOnWith Km m Ω)
    (hq : LipschitzOnWith Kq q Ω) {ε : ℝ} (hε : 0 ≤ ε)
    (hKm : (Km : ℝ) * ‖b‖ ≤ ε / 2) (hKq : (Kq : ℝ) * Real.sqrt n ≤ ε / 2)
    (hB : B ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    LipschitzOnWith ε.toNNReal (reluSkipPerturb B b m q) Ω := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal ε hε, dist_eq_norm, dist_eq_norm]
  have hsub : reluSkipPerturb B b m q x - reluSkipPerturb B b m q y =
      (q x - q y) • onesVec n - (m x - m y) • Bᵀ.toEuclideanLin b := by
    dsimp only [reluSkipPerturb]
    ext r; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hq_d : |q x - q y| ≤ (Kq : ℝ) * ‖x - y‖ := by
    have h := hq.dist_le_mul x hx y hy; rwa [Real.dist_eq, dist_eq_norm] at h
  have hm_d : |m x - m y| ≤ (Km : ℝ) * ‖x - y‖ := by
    have h := hm.dist_le_mul x hx y hy; rwa [Real.dist_eq, dist_eq_norm] at h
  rw [hsub]
  calc ‖(q x - q y) • onesVec n - (m x - m y) • Bᵀ.toEuclideanLin b‖
      ≤ ‖(q x - q y) • onesVec n‖ + ‖(m x - m y) • Bᵀ.toEuclideanLin b‖ := norm_sub_le _ _
    _ = |q x - q y| * Real.sqrt n + |m x - m y| * ‖b‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_onesVec,
          (transpose_isOrthonormalCols hB).norm_toEuclideanLin]
    _ ≤ ((Kq : ℝ) * Real.sqrt n + (Km : ℝ) * ‖b‖) * ‖x - y‖ := by
        have h1 := add_le_add (mul_le_mul_of_nonneg_right hq_d (Real.sqrt_nonneg n))
          (mul_le_mul_of_nonneg_right hm_d (norm_nonneg b))
        linarith
    _ ≤ ε * ‖x - y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

private lemma second_diff_reluReflectMap_at_zero {n : ℕ} {B : Mat n}
    (hB : B ∈ Matrix.orthogonalGroup (Fin n) ℝ) (b : Euc n) {x : Euc n} {r : Fin n}
    (hr0 : (-B.toEuclideanLin x - b) r = 0) (t : ℝ) :
    reluReflectMap B b (x + t • Bᵀ.toEuclideanLin (EuclideanSpace.single r 1)) +
      reluReflectMap B b (x - t • Bᵀ.toEuclideanLin (EuclideanSpace.single r 1)) -
      (2 : ℝ) • reluReflectMap B b x =
      (2 * |t|) • Bᵀ.toEuclideanLin (EuclideanSpace.single r 1) := by
  have hBBT : B * Bᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hB
  let w := Bᵀ.toEuclideanLin (EuclideanSpace.single r 1)
  have hBw : B.toEuclideanLin w = EuclideanSpace.single r 1 := by
    ext s; change (B *ᵥ (Bᵀ *ᵥ (EuclideanSpace.single r (1 : ℝ)).ofLp)) s =
      (EuclideanSpace.single r (1 : ℝ)).ofLp s
    rw [Matrix.mulVec_mulVec, hBBT, Matrix.one_mulVec]
  have hcoord : ∀ s : ℝ, (-B.toEuclideanLin (x + s • w) - b) =
      (-B.toEuclideanLin x - b) - s • EuclideanSpace.single r 1 :=
    fun s ↦ by rw [map_add, map_smul, hBw]; abel
  have hentry : entrywiseMap Real.relu (-B.toEuclideanLin (x + t • w) - b) +
      entrywiseMap Real.relu (-B.toEuclideanLin (x - t • w) - b) -
      (2 : ℝ) • entrywiseMap Real.relu (-B.toEuclideanLin x - b) =
      |t| • EuclideanSpace.single r 1 := by
    rw [show x - t • w = x + (-t) • w by rw [neg_smul, sub_eq_add_neg], hcoord t, hcoord (-t)]
    ext j
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, entrywiseMap_apply, smul_eq_mul,
      EuclideanSpace.single, PiLp.single_apply]
    by_cases hjr : j = r
    · subst hjr; have h0 : (-B.toEuclideanLin x).ofLp j - b.ofLp j = 0 := hr0
      rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, h0]
      simp only [mul_one, zero_sub, neg_neg, Real.relu_zero, mul_zero, sub_zero]
      rw [add_comm, Real.relu_add_relu_neg]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hjr h).elim]; simp only [mul_zero, sub_zero]; ring
  have hlin : reluReflectMap B b (x + t • w) + reluReflectMap B b (x - t • w) -
      (2 : ℝ) • reluReflectMap B b x =
      (2 : ℝ) • Bᵀ.toEuclideanLin (entrywiseMap Real.relu (-B.toEuclideanLin (x + t • w) - b) +
        entrywiseMap Real.relu (-B.toEuclideanLin (x - t • w) - b) -
        (2 : ℝ) • entrywiseMap Real.relu (-B.toEuclideanLin x - b)) := by
    rw [map_sub, map_add, map_smul, smul_sub, smul_add, smul_smul, reluReflectMap, reluReflectMap,
      reluReflectMap]
    ext j; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hlin, hentry, map_smul, smul_smul]

private lemma tendsto_symmetric_diff_quotient_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x w : E}
    (hf : DifferentiableAt ℝ f x) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • w) + f (x - t • w) - (2 : ℝ) • f x))
      (𝓝[>] 0) (𝓝 0) := by
  have hp : HasDerivAt (fun t : ℝ ↦ f (x + t • w)) (fderiv ℝ f x w) 0 := by
    have h0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • w) := by simpa using hf.hasFDerivAt
    exact h0.comp_hasDerivAt 0 (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x)
  have hm : HasDerivAt (fun t : ℝ ↦ f (x - t • w)) (-(fderiv ℝ f x w)) 0 := by
    have h0 : HasFDerivAt f (fderiv ℝ f x) (x + (-(0 : ℝ)) • w) := by simpa using hf.hasFDerivAt
    have h1 : HasDerivAt (fun t : ℝ ↦ x + (-t) • w) (-w) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg.smul_const w).const_add x
    have h2 : HasDerivAt (fun t : ℝ ↦ f (x + (-t) • w)) (-(fderiv ℝ f x w)) 0 := by
      rw [← map_neg (fderiv ℝ f x) w]; exact h0.comp_hasDerivAt 0 h1
    rwa [show (fun t : ℝ ↦ f (x - t • w)) = fun t : ℝ ↦ f (x + (-t) • w) from
      funext fun t ↦ by rw [sub_eq_add_neg, neg_smul]]
  have hsum : HasDerivAt (fun t : ℝ ↦ f (x + t • w) + f (x - t • w)) 0 0 := by
    have ha := hp.add hm; rwa [add_neg_cancel] at ha
  refine hsum.tendsto_slope_zero_right.congr fun t ↦ ?_
  simp only [zero_add, zero_smul, add_zero, sub_zero, two_smul]

/-- Pointwise dynamical-isometry singular-value bound for `reluLimitLayer`: on any domain
$\Omega \subseteq \mathbb{R}^n$, if $B \in \mathcal{O}(n)$, $m$ is $K_m$-Lipschitz on $\Omega$,
$q$ is $K_q$-Lipschitz on $\Omega$, $K_m \|b\|_2 \le \varepsilon / 2$, and
$K_q \le \varepsilon / (2 \sqrt{n})$ ($\varepsilon > 0$), then at every interior differentiability
point $x$ of `reluLimitLayer B b m q`, all singular values of its Jacobian
lie in $[1 - \varepsilon, 1 + \varepsilon]$. -/
theorem singularValue_jacobianMatrix_reluLimitLayer_mem_Icc {n : ℕ} {Ω : Set (Euc n)}
    {B : Mat n} (hB : B ∈ Matrix.orthogonalGroup (Fin n) ℝ) (b : Euc n) {Km Kq : ℝ≥0}
    {m q : Euc n → ℝ} (hm : LipschitzOnWith Km m Ω) (hq : LipschitzOnWith Kq q Ω)
    {ε : ℝ} (hε : 0 < ε) (hKm : (Km : ℝ) * ‖b‖ ≤ ε / 2)
    (hKq : (Kq : ℝ) ≤ ε / (2 * Real.sqrt n)) {x : Euc n} (hx : x ∈ interior Ω)
    (hdiff : DifferentiableAt ℝ (reluLimitLayer B b m q) x) (i : Fin n) :
    (EuclideanSpace.jacobianMatrix (reluLimitLayer B b m q) x).singularValue i ∈
      Icc (1 - ε) (1 + ε) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact Fin.elim0 i
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
  have hh_lip : LipschitzOnWith ε.toNNReal (reluSkipPerturb B b m q) Ω :=
    lipschitzOnWith_reluSkipPerturb B b hm hq hε.le hKm
      (by linarith [(le_div_iff₀ (mul_pos two_pos hsqrt_pos)).mp hKq]) hB
  have hg_lip := lipschitzWith_one_reluReflectMap hB b
  have hΩ_nhds : Ω ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
  by_cases hε1 : 1 ≤ ε
  · have hsv_nonneg :=
      Matrix.singularValue_nonneg (EuclideanSpace.jacobianMatrix (reluLimitLayer B b m q) x) i
    have hf_lip : LipschitzOnWith (ε.toNNReal + 1) (reluLimitLayer B b m q) Ω := by
      rw [reluLimitLayer_eq_perturb_add_reflect]
      exact hh_lip.add (hg_lip.lipschitzOnWith (s := Ω))
    have hnorm_le : ‖fderiv ℝ (reluLimitLayer B b m q) x‖ ≤ 1 + ε :=
      (norm_fderiv_le_of_lipschitzOn (𝕜 := ℝ) hΩ_nhds hf_lip).trans_eq
        (by push_cast; rw [Real.coe_toNNReal ε hε.le, add_comm])
    refine ⟨by linarith, ?_⟩
    calc (EuclideanSpace.jacobianMatrix (reluLimitLayer B b m q) x).singularValue i
        ≤ (EuclideanSpace.jacobianMatrix (reluLimitLayer B b m q) x).singularValue 0 :=
          Matrix.singularValue_antitone _ (Nat.zero_le _)
      _ = (EuclideanSpace.jacobianMatrix (reluLimitLayer B b m q) x).spectralNorm :=
          Matrix.singularValue_zero_eq_spectralNorm _
      _ = ‖fderiv ℝ (reluLimitLayer B b m q) x‖ := spectralNorm_jacobianMatrix _ _
      _ ≤ 1 + ε := hnorm_le
  · push Not at hε1
    have hne : ∀ r : Fin n, (-B.toEuclideanLin x - b) r ≠ 0 := fun r hr0 ↦ by
      let w := Bᵀ.toEuclideanLin (EuclideanSpace.single r 1)
      have hw_norm : ‖w‖ = 1 := by
        rw [(transpose_isOrthonormalCols hB).norm_toEuclideanLin, EuclideanSpace.single,
          PiLp.norm_single, norm_one]
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hΩ_nhds
      have hioo : Ioo (0 : ℝ) δ ∈ 𝓝[>] 0 := mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Iio δ, Iio_mem_nhds hδ_pos, fun _ hs ↦ ⟨hs.2, hs.1⟩⟩
      obtain ⟨t, ht_ioo, ht_ball⟩ := (nhdsWithin_Ioi_neBot le_rfl).nonempty_of_mem
        (inter_mem hioo ((tendsto_symmetric_diff_quotient_zero (w := w) hdiff).eventually
          (Metric.ball_mem_nhds 0 (show (0 : ℝ) < 2 * (1 - ε) by linarith))))
      have ht_pos : 0 < t := ht_ioo.1
      have hmem : ∀ s : ℝ, |s| = t → x + s • w ∈ Ω := fun s hs ↦ hball <| by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hs,
          hw_norm, mul_one]; exact ht_ioo.2
      have h1 : ‖reluSkipPerturb B b m q (x + t • w) - reluSkipPerturb B b m q x‖ ≤ ε * t := by
        have hd := hh_lip.dist_le_mul _ (hmem t (abs_of_pos ht_pos)) x (interior_subset hx)
        rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal ε hε.le, add_sub_cancel_left,
          norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hw_norm, mul_one] at hd
      have h2 : ‖reluSkipPerturb B b m q (x - t • w) - reluSkipPerturb B b m q x‖ ≤ ε * t := by
        have hd := hh_lip.dist_le_mul _ (hmem (-t) (by rw [abs_neg, abs_of_pos ht_pos]))
          x (interior_subset hx)
        rw [neg_smul, ← sub_eq_add_neg] at hd
        rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal ε hε.le, sub_sub_cancel_left,
          norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hw_norm, mul_one] at hd
      have hh_bound : ‖reluSkipPerturb B b m q (x + t • w) + reluSkipPerturb B b m q (x - t • w) -
          (2 : ℝ) • reluSkipPerturb B b m q x‖ ≤ 2 * ε * t := by
        rw [two_smul, show ∀ a b' c : Euc n, a + b' - (c + c) = (a - c) + (b' - c) by
          intro _ _ _; abel]
        exact (norm_add_le _ _).trans (by linarith)
      have hf_eq : reluLimitLayer B b m q (x + t • w) + reluLimitLayer B b m q (x - t • w) -
          (2 : ℝ) • reluLimitLayer B b m q x = (2 * t) • w +
          (reluSkipPerturb B b m q (x + t • w) + reluSkipPerturb B b m q (x - t • w) -
            (2 : ℝ) • reluSkipPerturb B b m q x) := by
        have hg' : reluReflectMap B b (x + t • w) + reluReflectMap B b (x - t • w) -
            (2 : ℝ) • reluReflectMap B b x = (2 * t) • w := by
          simpa [abs_of_pos ht_pos] using second_diff_reluReflectMap_at_zero hB b hr0 t
        rw [← hg']; simp only [reluLimitLayer_eq_perturb_add_reflect, smul_add]; abel
      have htri := norm_sub_norm_le ((2 * t) • w) (-(reluSkipPerturb B b m q (x + t • w) +
        reluSkipPerturb B b m q (x - t • w) - (2 : ℝ) • reluSkipPerturb B b m q x))
      rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (mul_pos two_pos ht_pos), hw_norm, mul_one, ← hf_eq] at htri
      have ht_norm : ‖t⁻¹ • (reluLimitLayer B b m q (x + t • w) +
          reluLimitLayer B b m q (x - t • w) - (2 : ℝ) • reluLimitLayer B b m q x)‖ <
          2 * (1 - ε) := by simpa [Metric.mem_ball, dist_zero_right] using ht_ball
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)] at ht_norm
      have ht_upp := mul_lt_mul_of_pos_left ht_norm ht_pos
      rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul, mul_comm t] at ht_upp
      linarith
    obtain ⟨-, hg_fd⟩ := hasFDerivAt_reluReflectMap_of_ne_zero B b hne
    let d : Fin n → ℝ := fun r ↦ if 0 < (-B.toEuclideanLin x - b) r then 1 else 0
    let R := 1 - (2 : ℝ) • (Bᵀ * Matrix.diagonal d * B)
    have hR_orth : R ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
      diagZeroOne_orthogonal hB fun r ↦ by
        dsimp only [d]; by_cases h : 0 < (-B.toEuclideanLin x - b) r
        · exact Or.inr (ite_eq_left_iff.mpr fun hn ↦ (hn h).elim)
        · exact Or.inl (ite_eq_right_iff.mpr fun hp ↦ (h hp).elim)
    have hh_fd : HasFDerivAt (reluSkipPerturb B b m q)
        (fderiv ℝ (reluLimitLayer B b m q) x -
          LinearMap.toContinuousLinearMap R.toEuclideanLin) x := by
      rw [show reluSkipPerturb B b m q = fun z ↦ reluLimitLayer B b m q z - reluReflectMap B b z
        by funext z; rw [reluLimitLayer_eq_perturb_add_reflect, add_sub_cancel_right]]
      exact hdiff.hasFDerivAt.sub hg_fd
    let J := EuclideanSpace.jacobianMatrix (reluLimitLayer B b m q) x
    have hJR_clm : LinearMap.toContinuousLinearMap (J - R).toEuclideanLin =
        fderiv ℝ (reluSkipPerturb B b m q) x := by
      rw [hh_fd.fderiv]; ext v i'
      change ((J - R) *ᵥ v.ofLp) i' =
        ((fderiv ℝ (reluLimitLayer B b m q) x v - R.toEuclideanLin v) : Euc n) i'
      rw [Matrix.sub_mulVec, Pi.sub_apply, PiLp.sub_apply]
      have hJv : (J *ᵥ v.ofLp) i' = (fderiv ℝ (reluLimitLayer B b m q) x v) i' := by
        simpa using congrArg (fun z : Euc n ↦ z i')
          (EuclideanSpace.toEuclideanLin_jacobianMatrix (reluLimitLayer B b m q) x v)
      rw [hJv]; rfl
    have hJR_spec : (J - R).spectralNorm ≤ ε := by
      rw [Matrix.spectralNorm_def, hJR_clm]
      exact (norm_fderiv_le_of_lipschitzOn (𝕜 := ℝ) hΩ_nhds hh_lip).trans_eq
        (Real.coe_toNNReal ε hε.le)
    have hweyl := Matrix.abs_singularValue_sub_one_le_of_mem_orthogonalGroup (M := J - R) hR_orth
      (k := i) (by simp)
    rw [add_sub_cancel] at hweyl
    have habs := abs_le.mp (hweyl.trans hJR_spec)
    exact ⟨by linarith, by linarith⟩

private lemma ae_differentiableAt_reluLimitLayer {n : ℕ} {Ω : Set (Euc n)} {B : Mat n}
    (hB : B ∈ Matrix.orthogonalGroup (Fin n) ℝ) (b : Euc n) {Km Kq : ℝ≥0} {m q : Euc n → ℝ}
    (hm : LipschitzOnWith Km m Ω) (hq : LipschitzOnWith Kq q Ω) :
    ∀ᵐ x ∂(volume.restrict (interior Ω)), DifferentiableAt ℝ (reluLimitLayer B b m q) x := by
  obtain ⟨m_ext, hm_ext_lip, hm_eq⟩ := hm.extend_real
  obtain ⟨q_ext, hq_ext_lip, hq_eq⟩ := hq.extend_real
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet,
    ae_restrict_of_ae (s := interior Ω) (hm_ext_lip.ae_differentiableAt (μ := volume)),
    ae_restrict_of_ae (s := interior Ω) (hq_ext_lip.ae_differentiableAt (μ := volume)),
    ae_restrict_of_ae (s := interior Ω)
      ((lipschitzWith_one_reluReflectMap hB b).ae_differentiableAt (μ := volume))]
    with x hx hm_d hq_d hg_d
  have hf_ev : reluLimitLayer B b m q =ᶠ[𝓝 x] reluLimitLayer B b m_ext q_ext :=
    Filter.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hx) fun z hz ↦ by
      rw [reluLimitLayer_apply, reluLimitLayer_apply, hm_eq hz, hq_eq hz]
  have hf_ext_d : DifferentiableAt ℝ (reluLimitLayer B b m_ext q_ext) x := by
    rw [reluLimitLayer_eq_perturb_add_reflect]
    exact ((hq_d.smul_const _).add (((differentiableAt_const (1 : ℝ)).sub hm_d).smul_const _)).add
      hg_d
  exact (hf_ext_d.hasFDerivAt.congr_of_eventuallyEq hf_ev).differentiableAt

/-- Almost-everywhere dynamical-isometry singular-value bound on `interior Ω`: when $m$ and $q$
are Lipschitz on $\Omega$ with $K_m \|b\|_2 \le \varepsilon / 2$ and
$K_q \le \varepsilon / (2 \sqrt{n})$, `reluLimitLayer B b m q` is differentiable almost everywhere
on $\mathrm{int}(\Omega)$ with all Jacobian singular values in
$[1 - \varepsilon, 1 + \varepsilon]$. -/
theorem ae_singularValue_jacobianMatrix_reluLimitLayer_mem_Icc {n : ℕ} {Ω : Set (Euc n)}
    {B : Mat n} (hB : B ∈ Matrix.orthogonalGroup (Fin n) ℝ) (b : Euc n) {Km Kq : ℝ≥0}
    {m q : Euc n → ℝ} (hm : LipschitzOnWith Km m Ω) (hq : LipschitzOnWith Kq q Ω)
    {ε : ℝ} (hε : 0 < ε) (hKm : (Km : ℝ) * ‖b‖ ≤ ε / 2)
    (hKq : (Kq : ℝ) ≤ ε / (2 * Real.sqrt n)) :
    ∀ᵐ x ∂(volume.restrict (interior Ω)),
      DifferentiableAt ℝ (reluLimitLayer B b m q) x ∧
        ∀ i : Fin n,
          (EuclideanSpace.jacobianMatrix (reluLimitLayer B b m q) x).singularValue i ∈
            Icc (1 - ε) (1 + ε) := by
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet,
    ae_differentiableAt_reluLimitLayer hB b hm hq] with x hx hf_d
  exact ⟨hf_d, fun i ↦
    singularValue_jacobianMatrix_reluLimitLayer_mem_Icc hB b hm hq hε hKm hKq hx hf_d i⟩

/-- Almost-everywhere dynamical-isometry singular-value bound directly on an open domain
$\Omega \subseteq \mathbb{R}^n$. -/
theorem ae_singularValue_jacobianMatrix_reluLimitLayer_mem_Icc_of_isOpen {n : ℕ} {Ω : Set (Euc n)}
    (hΩ : IsOpen Ω) {B : Mat n} (hB : B ∈ Matrix.orthogonalGroup (Fin n) ℝ) (b : Euc n)
    {Km Kq : ℝ≥0} {m q : Euc n → ℝ} (hm : LipschitzOnWith Km m Ω)
    (hq : LipschitzOnWith Kq q Ω) {ε : ℝ} (hε : 0 < ε) (hKm : (Km : ℝ) * ‖b‖ ≤ ε / 2)
    (hKq : (Kq : ℝ) ≤ ε / (2 * Real.sqrt n)) :
    ∀ᵐ x ∂(volume.restrict Ω),
      DifferentiableAt ℝ (reluLimitLayer B b m q) x ∧
        ∀ i : Fin n,
          (EuclideanSpace.jacobianMatrix (reluLimitLayer B b m q) x).singularValue i ∈
            Icc (1 - ε) (1 + ε) := by
  simpa only [hΩ.interior_eq] using
    ae_singularValue_jacobianMatrix_reluLimitLayer_mem_Icc hB b hm hq hε hKm hKq

/-- Rank-limited singular-value perturbation: for $M \in \mathbb{R}^{n \times n}$ of rank
$r < \lfloor n / 2 \rfloor$ and $R \in \mathcal{O}(n)$, strictly positive count $0 < n - 2r$ holds
and at least $n - 2r$ singular values of $R + M$ equal $1$. -/
theorem le_card_singularValue_eq_one_of_rank_eq {r n : ℕ} (hr : r < n / 2)
    {M R : Mat n} (hM : M.rank = r) (hR : R ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    0 < n - 2 * r ∧ n - 2 * r ≤ ((Finset.univ : Finset (Fin n)).filter
      (fun i : Fin n ↦ (R + M).singularValue i = 1)).card :=
  ⟨by omega, hM ▸ Matrix.le_card_singularValue_fin_eq_one_of_mem_orthogonalGroup hR⟩

/-- At every differentiability point $x \in \mathbb{R}^n$ of `reluLimitLayer B b m q` for
$B \in \mathcal{O}(n)$, at most four singular values of its Jacobian differ from $1$. -/
theorem card_singularValue_reluLimitLayer_ne_one_le_four {n : ℕ} {B : Mat n}
    (hB : B ∈ Matrix.orthogonalGroup (Fin n) ℝ) (b : Euc n) {m q : Euc n → ℝ} {x : Euc n}
    (hdiff : DifferentiableAt ℝ (reluLimitLayer B b m q) x) :
    ((Finset.univ : Finset (Fin n)).filter
      (fun i : Fin n ↦
        (EuclideanSpace.jacobianMatrix (reluLimitLayer B b m q) x).singularValue i ≠ 1)).card ≤
      4 := by
  classical
  let sU : Finset (Euc n) := {onesVec n, Bᵀ.toEuclideanLin b}
  let U : Submodule ℝ (Euc n) := Submodule.span ℝ (sU : Set (Euc n))
  have hfinU : Module.finrank ℝ U ≤ 2 := by
    have h1 := finrank_span_le_card (R := ℝ) (sU : Set (Euc n))
    rw [Finset.toFinset_coe] at h1; exact h1.trans Finset.card_le_two
  have hinner_eq : ∀ w ∈ Uᗮ, ∀ z : Euc n,
      ⟪w, reluLimitLayer B b m q z⟫_ℝ = ⟪w, reluReflectMap B b z⟫_ℝ := fun w hw z ↦ by
    rw [reluLimitLayer_eq_add, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right,
      Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (by simp [sU])) hw,
      Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (by simp [sU])) hw,
      mul_zero, mul_zero, add_zero, zero_add]
    rfl
  have hzero_mem_U : ∀ r : Fin n, (-B.toEuclideanLin x - b) r = 0 →
      Bᵀ.toEuclideanLin (EuclideanSpace.single r 1) ∈ U := fun r hr0 ↦ by
    let er := Bᵀ.toEuclideanLin (EuclideanSpace.single r 1)
    rw [← Submodule.orthogonal_orthogonal U]; intro w hw
    have htend := tendsto_symmetric_diff_quotient_zero (w := er)
      ((InnerProductSpace.toDual ℝ (Euc n) w).differentiableAt.comp x hdiff)
    have hquot : ∀ t : ℝ, 0 < t →
        t⁻¹ • (⟪w, reluLimitLayer B b m q (x + t • er)⟫_ℝ +
          ⟪w, reluLimitLayer B b m q (x - t • er)⟫_ℝ -
          (2 : ℝ) • ⟪w, reluLimitLayer B b m q x⟫_ℝ) = 2 * ⟪w, er⟫_ℝ := fun t ht ↦ by
      rw [hinner_eq w hw (x + t • er), hinner_eq w hw (x - t • er), hinner_eq w hw x]
      have hsec := congrArg (⟪w, ·⟫_ℝ) (second_diff_reluReflectMap_at_zero hB b hr0 t)
      rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        abs_of_pos ht] at hsec
      rw [smul_eq_mul, smul_eq_mul] at *
      rw [hsec]; change t⁻¹ * (2 * t * ⟪w, er⟫_ℝ) = 2 * ⟪w, er⟫_ℝ
      rw [← mul_assoc, mul_left_comm t⁻¹ 2 t, inv_mul_cancel₀ ht.ne', mul_one]
    have hlim : 2 * ⟪w, er⟫_ℝ = 0 := tendsto_nhds_unique
      (f := fun _ : ℝ ↦ 2 * ⟪w, er⟫_ℝ) (l := 𝓝[>] (0 : ℝ)) tendsto_const_nhds
      (htend.congr' (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall hquot)))
    linarith
  let d : Fin n → ℝ := fun r ↦ if 0 < (-B.toEuclideanLin x - b) r then 1 else 0
  let R := 1 - (2 : ℝ) • (Bᵀ * Matrix.diagonal d * B)
  have hR_orth : R ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    diagZeroOne_orthogonal hB fun r ↦ by
      dsimp only [d]; by_cases h : 0 < (-B.toEuclideanLin x - b) r
      · exact Or.inr (ite_eq_left_iff.mpr fun hn ↦ (hn h).elim)
      · exact Or.inl (ite_eq_right_iff.mpr fun hp ↦ (h hp).elim)
  let J := EuclideanSpace.jacobianMatrix (reluLimitLayer B b m q) x
  have hker : Uᗮ ≤ LinearMap.ker (J - R)ᵀ.toEuclideanLin := fun w hw ↦ by
    have hinner_ev : (fun z ↦ ⟪w, reluReflectMap B b z⟫_ℝ) =ᶠ[𝓝 x]
        fun z ↦ ⟪w, R.toEuclideanLin z -
          (2 : ℝ) • (Bᵀ * Matrix.diagonal d).toEuclideanLin b⟫_ℝ := by
      let S_nz := Finset.univ.filter fun r : Fin n ↦ (-B.toEuclideanLin x - b) r ≠ 0
      let u : Euc n → Euc n := fun z ↦ -B.toEuclideanLin z - b
      have hopen : IsOpen {z : Euc n | ∀ r ∈ S_nz, 0 < u z r * u x r} := by
        rw [show {z : Euc n | ∀ r ∈ S_nz, 0 < u z r * u x r} =
            ⋂ r ∈ S_nz, (fun z : Euc n ↦ u z r * u x r) ⁻¹' Ioi 0 by ext z; simp]
        exact S_nz.finite_toSet.isOpen_biInter fun r _ ↦ isOpen_Ioi.preimage
          (((EuclideanSpace.proj r).continuous.comp (((LinearMap.toContinuousLinearMap
            B.toEuclideanLin).continuous.neg).sub continuous_const)).mul continuous_const)
      refine Filter.eventuallyEq_of_mem (hopen.mem_nhds fun r hr ↦
          mul_self_pos.mpr (Finset.mem_filter.mp hr).2) fun z hz ↦ ?_
      have hdiff_vec : entrywiseMap Real.relu (u z) - (Matrix.diagonal d).toEuclideanLin (u z) =
          ∑ r : Fin n, (Real.relu (u z r) - d r * u z r) • EuclideanSpace.single r 1 := by
        ext r
        have hdiag : ((Matrix.diagonal d).toEuclideanLin (u z)) r = d r * u z r := by
          change (Matrix.diagonal d *ᵥ (u z).ofLp) r = _; rw [Matrix.mulVec_diagonal]
        rw [PiLp.sub_apply, entrywiseMap_apply, hdiag, WithLp.ofLp_sum, Finset.sum_apply]
        simp_rw [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply, mul_ite,
          mul_one, mul_zero]
        rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, ite_true]
      have hterm_orth : ⟪w, Bᵀ.toEuclideanLin
          (entrywiseMap Real.relu (u z) - (Matrix.diagonal d).toEuclideanLin (u z))⟫_ℝ = 0 := by
        rw [hdiff_vec, map_sum, inner_sum]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [map_smul, real_inner_smul_right]
        by_cases hr0 : u x r = 0
        · rw [Submodule.inner_left_of_mem_orthogonal (hzero_mem_U r hr0) hw, mul_zero]
        · have hprod := hz r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr0⟩)
          have hcoef : Real.relu (u z r) - d r * u z r = 0 := by
            by_cases hpos : 0 < u x r
            · dsimp only [d]; rw [ite_eq_left_iff.mpr fun hn ↦ (hn hpos).elim, one_mul,
                Real.relu_of_nonneg (pos_of_mul_pos_left hprod hpos.le).le, sub_self]
            · have hneg : u x r < 0 := lt_of_le_of_ne (not_lt.mp hpos) hr0
              dsimp only [d]; rw [ite_eq_right_iff.mpr fun hp ↦ (hpos hp).elim, zero_mul,
                Real.relu_of_nonpos (neg_of_mul_pos_left hprod hneg.le).le, sub_zero]
          rw [hcoef, zero_mul]
      rw [reluReflectMap_decomp B b d z, show -B.toEuclideanLin z - b = u z from rfl,
        inner_add_right, real_inner_smul_right, hterm_orth, mul_zero, add_zero]
    have haff : HasFDerivAt
        (fun z ↦ R.toEuclideanLin z - (2 : ℝ) • (Bᵀ * Matrix.diagonal d).toEuclideanLin b)
        (LinearMap.toContinuousLinearMap R.toEuclideanLin) x := by
      simpa using ((LinearMap.toContinuousLinearMap R.toEuclideanLin).hasFDerivAt
        (x := x)).sub_const ((2 : ℝ) • (Bᵀ * Matrix.diagonal d).toEuclideanLin b)
    have hfd_lhs : HasFDerivAt (fun z ↦ ⟪w, reluLimitLayer B b m q z⟫_ℝ)
        ((InnerProductSpace.toDual ℝ (Euc n) w).comp (fderiv ℝ (reluLimitLayer B b m q) x)) x :=
      (InnerProductSpace.toDual ℝ (Euc n) w).hasFDerivAt.comp x hdiff.hasFDerivAt
    have hfd_rhs : HasFDerivAt
        (fun z ↦ ⟪w, R.toEuclideanLin z - (2 : ℝ) • (Bᵀ * Matrix.diagonal d).toEuclideanLin b⟫_ℝ)
        ((InnerProductSpace.toDual ℝ (Euc n) w).comp
          (LinearMap.toContinuousLinearMap R.toEuclideanLin)) x :=
      (InnerProductSpace.toDual ℝ (Euc n) w).hasFDerivAt.comp x haff
    have hinner_ev₀ : (fun z ↦ ⟪w, reluLimitLayer B b m q z⟫_ℝ) =ᶠ[𝓝 x]
        fun z ↦ ⟪w, reluReflectMap B b z⟫_ℝ := Filter.Eventually.of_forall (hinner_eq w hw)
    have hclm_eq :=
      (hfd_lhs.congr_of_eventuallyEq (hinner_ev₀.trans hinner_ev).symm).unique hfd_rhs
    rw [LinearMap.mem_ker]; refine ext_inner_right ℝ fun v ↦ ?_
    have hconj : (J - R)ᵀ = (J - R)ᴴ := by ext r s; simp [Matrix.conjTranspose_apply]
    rw [inner_zero_left, hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_left, map_sub, LinearMap.sub_apply,
      EuclideanSpace.toEuclideanLin_jacobianMatrix]
    have hv := ContinuousLinearMap.ext_iff.mp hclm_eq v
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      LinearMap.coe_toContinuousLinearMap'] at hv
    rw [inner_sub_right, hv, sub_self]
  have hrank_le : (J - R).rank ≤ 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (J - R)ᵀ.toEuclideanLin
    have horth := Submodule.finrank_add_finrank_orthogonal U
    rw [finrank_euclideanSpace, Fintype.card_fin] at hrn horth
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, Matrix.rank_transpose] at hrn
    have := Submodule.finrank_mono hker
    omega
  calc ((Finset.univ : Finset (Fin n)).filter
        (fun i : Fin n ↦ J.singularValue i ≠ 1)).card
      = ((Finset.univ : Finset (Fin n)).filter
          (fun i : Fin n ↦ (R + (J - R)).singularValue i ≠ 1)).card := by rw [add_sub_cancel]
    _ ≤ 2 * (J - R).rank := Matrix.card_singularValue_fin_ne_one_le_two_mul_rank hR_orth
    _ ≤ 4 := by omega

/-- Almost-everywhere four-singular-value bound on `interior Ω`: when $B \in \mathcal{O}(n)$ and
$m, q$ are Lipschitz on $\Omega$, at most four singular values of the Jacobian of
`reluLimitLayer B b m q` differ from $1$ for almost every $x \in \mathrm{int}(\Omega)$. -/
theorem ae_card_singularValue_reluLimitLayer_ne_one_le_four {n : ℕ} {Ω : Set (Euc n)}
    {B : Mat n} (hB : B ∈ Matrix.orthogonalGroup (Fin n) ℝ) (b : Euc n) {Km Kq : ℝ≥0}
    {m q : Euc n → ℝ} (hm : LipschitzOnWith Km m Ω) (hq : LipschitzOnWith Kq q Ω) :
    ∀ᵐ x ∂(volume.restrict (interior Ω)),
      DifferentiableAt ℝ (reluLimitLayer B b m q) x ∧
        ((Finset.univ : Finset (Fin n)).filter
          (fun i : Fin n ↦
            (EuclideanSpace.jacobianMatrix (reluLimitLayer B b m q) x).singularValue i ≠
              1)).card ≤ 4 := by
  filter_upwards [ae_differentiableAt_reluLimitLayer hB b hm hq] with x hf_d
  exact ⟨hf_d, card_singularValue_reluLimitLayer_ne_one_le_four hB b hf_d⟩

/-- Unconditional non-degenerate joint-hypothesis witness for the dynamical-isometry and
four-singular-value theorems (`singularValue_jacobianMatrix_reluLimitLayer_mem_Icc`,
`ae_singularValue_jacobianMatrix_reluLimitLayer_mem_Icc_of_isOpen`, and
`ae_card_singularValue_reluLimitLayer_ne_one_le_four`) in dimension `n = 2` with `B = 1 ∈ O(2)`,
nonzero bias `b = EuclideanSpace.single 0 1`, non-constant linear `m, q`, and `ε = 1 / 2`. -/
theorem exists_nonconst_reluLimitLayer_dynIsometry_witness :
    let Ω : Set (Euc 2) := Set.univ
    let B : Mat 2 := 1
    let b : Euc 2 := EuclideanSpace.single 0 1
    let m : Euc 2 → ℝ := fun x ↦ (1 / 4 : ℝ) * x 0
    let q : Euc 2 → ℝ := fun x ↦ (1 / (4 * Real.sqrt 2)) * x 1
    let ε : ℝ := 1 / 2
    let x₀ : Euc 2 := EuclideanSpace.single 1 1
    B ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      b ≠ 0 ∧
      m 0 ≠ m (EuclideanSpace.single 0 1) ∧
      q 0 ≠ q (EuclideanSpace.single 1 1) ∧
      0 < ε ∧
      x₀ ∈ interior Ω ∧
      DifferentiableAt ℝ (reluLimitLayer B b m q) x₀ ∧
      (∀ i : Fin 2,
        (EuclideanSpace.jacobianMatrix (reluLimitLayer B b m q) x₀).singularValue i ∈
          Icc (1 - ε) (1 + ε)) ∧
      (∀ᵐ x : Euc 2,
        DifferentiableAt ℝ (reluLimitLayer B b m q) x ∧
          (∀ i : Fin 2,
            (EuclideanSpace.jacobianMatrix (reluLimitLayer B b m q) x).singularValue i ∈
              Icc (1 - ε) (1 + ε)) ∧
          ((Finset.univ : Finset (Fin 2)).filter
            (fun i : Fin 2 ↦
              (EuclideanSpace.jacobianMatrix (reluLimitLayer B b m q) x).singularValue i ≠
                1)).card ≤ 4) := by
  intro Ω B b m q ε x₀
  have hB : B ∈ Matrix.orthogonalGroup (Fin 2) ℝ := one_mem _
  have hb : b ≠ 0 := by
    intro h0
    have hcoord : b 0 = (0 : Euc 2) 0 := congrArg (fun v : Euc 2 ↦ v 0) h0
    simp [b] at hcoord
  have hm_nc : m 0 ≠ m (EuclideanSpace.single 0 1) := by simp [m]
  have hq_nc : q 0 ≠ q (EuclideanSpace.single 1 1) := by
    simp [q, Real.sqrt_eq_zero]
  have hε : 0 < ε := by norm_num [ε]
  have hx₀ : x₀ ∈ interior Ω := by simp [Ω]
  let Km : ℝ≥0 := ⟨1 / 4, by norm_num⟩
  let Kq : ℝ≥0 := ⟨1 / (4 * Real.sqrt 2), by positivity⟩
  have hm_lip : LipschitzOnWith Km m Ω := by
    refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    rw [Real.dist_eq, dist_eq_norm,
      show m x - m y = (1 / 4 : ℝ) * (x - y) 0 by dsimp [m]; ring,
      abs_mul, abs_of_pos (by norm_num)]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (x - y) 0) (by norm_num)
  have hq_lip : LipschitzOnWith Kq q Ω := by
    refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    rw [Real.dist_eq, dist_eq_norm,
      show q x - q y = (1 / (4 * Real.sqrt 2)) * (x - y) 1 by dsimp [q]; ring,
      abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (x - y) 1) (by positivity)
  have hb_norm : ‖b‖ = 1 := by
    simp [b, EuclideanSpace.single, PiLp.norm_single]
  have hKm : (Km : ℝ) * ‖b‖ ≤ ε / 2 := by
    rw [hb_norm]; change (1 / 4 : ℝ) * 1 ≤ (1 / 2) / 2; norm_num
  have hKq : (Kq : ℝ) ≤ ε / (2 * Real.sqrt (2 : ℕ)) := by
    change 1 / (4 * Real.sqrt 2) ≤ (1 / 2) / (2 * Real.sqrt (2 : ℕ))
    norm_num
    exact le_of_eq (by ring)
  have hdiff0 : DifferentiableAt ℝ (reluLimitLayer B b m q) x₀ := by
    have hm0 : DifferentiableAt ℝ m x₀ :=
      ((EuclideanSpace.proj (0 : Fin 2)).differentiableAt (𝕜 := ℝ)).const_mul (1 / 4 : ℝ)
    have hq0 : DifferentiableAt ℝ q x₀ :=
      ((EuclideanSpace.proj (1 : Fin 2)).differentiableAt (𝕜 := ℝ)).const_mul
        (1 / (4 * Real.sqrt 2))
    have hne0 : ∀ r : Fin 2, (-B.toEuclideanLin x₀ - b) r ≠ 0 := by
      intro r
      have h1 : (B.toEuclideanLin x₀) r = x₀ r := congrFun (Matrix.one_mulVec x₀.ofLp) r
      rw [PiLp.sub_apply, PiLp.neg_apply, h1]
      fin_cases r <;> simp [x₀, b]
    exact (jacobianMatrix_reluLimitLayer B b hm0 hq0 hne0).1
  have hsv0 : ∀ i : Fin 2,
      (EuclideanSpace.jacobianMatrix (reluLimitLayer B b m q) x₀).singularValue i ∈
        Icc (1 - ε) (1 + ε) :=
    singularValue_jacobianMatrix_reluLimitLayer_mem_Icc hB b hm_lip hq_lip hε hKm hKq hx₀ hdiff0
  have hae1 :=
    ae_singularValue_jacobianMatrix_reluLimitLayer_mem_Icc_of_isOpen isOpen_univ hB b hm_lip hq_lip
      hε hKm hKq
  have hae2 := ae_card_singularValue_reluLimitLayer_ne_one_le_four hB b hm_lip hq_lip
  rw [Measure.restrict_univ] at hae1
  rw [interior_univ, Measure.restrict_univ] at hae2
  refine ⟨hB, hb, hm_nc, hq_nc, hε, hx₀, hdiff0, hsv0, ?_⟩
  filter_upwards [hae1, hae2] with x hx1 hx2
  exact ⟨hx1.1, hx1.2, hx2.2⟩

end Papers.arxiv_2508_02882


