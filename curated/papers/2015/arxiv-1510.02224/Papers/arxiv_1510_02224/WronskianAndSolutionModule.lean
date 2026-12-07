module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kit Ian Kou, Yong-Hui Xia, "Linear
   Quaternion Differential Equations: Basic Theory and Fundamental Results", arXiv:1510.02224,
   https://arxiv.org/abs/1510.02224. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Quaternion.ComplexAdjoint
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.StdBasis
public import Papers.arxiv_1510_02224.QuaternionPreliminaries

import PaperLib.Analysis.ODE.Wronskian
import PaperLib.LinearAlgebra.Quaternion.MatrixNorms
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Quaternionic Wronskian, Liouville Formula, and Right Free Module Structure of Solutions

This module formalizes, under standard Lean axioms, the module-theoretic foundations,
quaternionic Wronskian theory, Liouville formula, and solution-module structure theorems for
two-dimensional homogeneous linear quaternion differential equations (QDEs)
$\dot{x}(t) = A(t)\,x(t)$ over Hamilton's noncommutative division ring $\mathbb{H}$ (`ℍ[ℝ]`).

## Main declarations

- `quat_not_commutative`, `not_stdCommutative_quat_mul`: noncommutativity of `ℍ[ℝ]`.
- `submodule_directSum_tfae`, `submodule_iSupIndep_iff_forall_inf_ne_bot`,
  `submodule_iSupIndep_iff_unique_rep`, `submodule_iSupIndep_iff_eq_rep`,
  `submodule_iSupIndep_iff_directSum_isInternal`: four-way direct-sum equivalence for
  `N : Fin m → Submodule R A`.
- `AreRightLinearlyDependentOn`, `AreRightLinearlyIndependentOn`, `AreLeftLinearlyDependentOn`,
  `AreLeftLinearlyIndependentOn`, negation equivalences, and bridges to
  `LinearIndependent ℍ[ℝ]ᵐᵒᵖ` and `LinearIndependent ℍ[ℝ]`.
- `cayleyRDet`, `cayleyCDet`, `colPairMatrix`, `quatWronskianODE`,
  `exists_rightLinearlyDependent_quatWronskianODE_ne_zero`: Cayley determinants, two-column
  matrix construction, and counterexample to the naive ODE Cayley Wronskian.
- `quatDDet`, `quatWronskian`, `det_quatToComplex_fin_two`, `quatDDet_mul`, `quatDDet_nonneg`,
  `quatDDet_eq_cayleyRDet_conjTranspose_mul`, `exists_cayleyRDet_mul_conjTranspose_ne`,
  `isUnit_iff_quatDDet_ne_zero`, `exists_ne_zero_mulVec_eq_zero_iff_quatDDet_eq_zero`:
  real Study/double determinant $\mathrm{ddet}(M) = \mathrm{rdet}(M M^+)$, exact bridge to
  `(M.quatToComplex).det`, multiplicativity, nonnegativity, non-multiplicativity warning for
  `cayleyRDet`, and invertibility / right-kernel criteria.
- `trace_add_conjTranspose_eq_coe_two_re_trace`, `re_trace_add_conjTranspose`,
  `quatWronskian_eq_zero_of_areRightLinearlyDependentOn`,
  `exists_leftLinearlyDependent_quatWronskian_ne_zero`, `hasDerivWithinAt_quatWronskian`,
  `quatWronskian_eq_exp_integral_trace`, `quatWronskian_eq_zero_iff`,
  `areRightLinearlyDependentOn_of_quatWronskian_eq_zero`,
  `areRightLinearlyDependentOn_iff_exists_quatWronskian_eq_zero`,
  `areRightLinearlyIndependentOn_iff_forall_quatWronskian_ne_zero`: dependence-vanishing law
  (plus left-dependence failure), trace identity `tr(A + A⁺) = 2 Re(tr A)`, quaternionic
  Liouville formula via `Matrix.hasDerivWithinAt_det_of_mul_left`, zero/nonzero dichotomies, and
  Wronskian criteria.
- `IsLinearQDESolOn.rightLinearComb`, `qdeSolutionSubmodule`, `qdeSolutionSubmoduleEquiv`,
  `qdeSolutionBasis`, `qdeSolutionSubmodule_free`, `finrank_qdeSolutionSubmodule`,
  `exists_eq_rightLinearComb_of_areRightLinearlyIndependentOn`,
  `span_eq_top_of_areRightLinearlyIndependentOn_icc`: superposition, right free `ℍ[ℝ]`-module
  structure of rank `2`, evaluation basis, and spanning by independent solutions.
- `hasDerivAt_mul_const_right_1D`, `exists_not_hasDerivAt_mul_const_left_1D`,
  `existsUnique_nonautonomous_1D_fundamental`, `qdeSolutionSubmodule1D`, `qdeSolutionBasis1D`,
  `qdeSolutionSubmodule1D_free`, `finrank_qdeSolutionSubmodule1D`, `hasDerivAt_exp_smul_mul_1D`,
  `eq_exp_smul_mul_of_hasDerivAt_1D`: 1D nonautonomous and autonomous QDE remarks, fundamental
  solutions, and 1-dimensional right free `ℍ[ℝ]`-module structure.
- `complexIncompleteCoeff`, `complexIncompleteSol₁`, `complexIncompleteSol₂`,
  `complexIncompleteExtraSol`, `not_exists_complex_rightLinearComb_complexIncompleteExtraSol`,
  `not_exists_complex_leftLinearComb_complexIncompleteExtraSol`: $\mathbb{C}$-incompleteness
  counterexample for $\dot{x} = \mathrm{diag}(\mathbf{i}, \mathbf{j})\,x$.

## Source correspondence

- `QDE1-2017-9-1-PRE.tex`, Section 4 (`lines 705-1545`):
  - Remark 4.1 (`lines 771-773`): `quat_not_commutative`, `not_stdCommutative_quat_mul`.
  - Lemma 4.2 (`lines 806-815`): `submodule_directSum_tfae`.
  - Definition 4.3 (`lines 850-875`): `AreRightLinearlyDependentOn`,
    `AreRightLinearlyIndependentOn`, `AreLeftLinearlyDependentOn`,
    `AreLeftLinearlyIndependentOn`, and `LinearIndependent` bridges.
  - Cayley determinants and `W_{ODE}` failure (`lines 878-978`): `cayleyRDet`, `cayleyCDet`,
    `colPairMatrix`, `quatWronskianODE`, `exists_rightLinearlyDependent_quatWronskianODE_ne_zero`.
  - Definition 4.4, Remarks 4.5 & 4.8 (`lines 980-1035`, `1416-1423`): `quatDDet`,
    `quatWronskian`, `quatDDet_apply`, `cayleyRDet_mul_conjTranspose_eq_coe_quatDDet`,
    `exists_cayleyRDet_mul_conjTranspose_ne`, `quatDDet_eq_cayleyRDet_conjTranspose_mul`.
  - Proposition 4.6 (`lines 1038-1060`):
    `quatWronskian_eq_zero_of_areRightLinearlyDependentOn`.
  - Theorem 4.7 (`lines 1107-1415`): `hasDerivWithinAt_quatWronskian`,
    `quatWronskian_eq_exp_integral_trace`, `quatWronskian_eq_zero_iff`.
  - Lemma 4.9 (`lines 1425-1429`): `isUnit_iff_quatDDet_ne_zero`,
    `exists_ne_zero_mulVec_eq_zero_iff_quatDDet_eq_zero`.
  - Proposition 4.10 (`lines 1431-1445`):
    `areRightLinearlyDependentOn_of_quatWronskian_eq_zero`.
  - Theorem 4.11 (`lines 1450-1452`):
    `areRightLinearlyDependentOn_iff_exists_quatWronskian_eq_zero`,
    `areRightLinearlyIndependentOn_iff_forall_quatWronskian_ne_zero`.
  - Theorem 4.12 (`lines 1458-1466`, `1514-1545`): `qdeSolutionSubmodule`,
    `qdeSolutionSubmoduleEquiv`, `qdeSolutionBasis`, `qdeSolutionSubmodule_free`,
    `finrank_qdeSolutionSubmodule`, `exists_eq_rightLinearComb_of_areRightLinearlyIndependentOn`.
  - Remark 4.13 (`lines 1468-1486`) and $\mathbb{C}$-incompleteness (`lines 1489-1513`).

## Formalization notes

See `README.md` (`## Formalization Notes`) for the full list of Section 4 statement discrepancies
and typographical notes, including:
- Definition 4.4, Eq. (4.3) (`line 994`, `arXiv:1510.02224`) prints
  `\frac{1}{2}\mathrm{rdet}(M(t) M^+(t))`, whereas `line 997`, Eq. (4.4) (`lines 1014-1023`),
  Remark 4.8 (`line 1419`), and Section 5 (`\mathrm{ddet}(MQ) = \mathrm{ddet}(M)\mathrm{ddet}(Q)`,
  `\mathrm{ddet}\,E = 1`) omit `1/2`; `quatDDet` uses `\mathrm{rdet}(M M^+)`
  (`half_quatDDet_one_ne_one`).
- Proof of Proposition 4.6 (`line 1051`) divides implicitly by `q₁` and prints
  `|x₁₁(t)|^2 |η|^2 |x₂₂(t)|^2` for `|x₁₂(t)|^2 |η|^2 |x₂₂(t)|^2`;
  `quatWronskian_eq_zero_of_areRightLinearlyDependentOn` avoids division.
- Proof of Proposition 4.10 (`lines 1435-1444`) requires Theorem 3.1 IVP uniqueness on
  `y(t) = x₁(t) q₁ + x₂(t) q₂` to obtain constant `(q₁, q₂)` across `I`; completed in
  `areRightLinearlyDependentOn_of_quatWronskian_eq_zero`.
- Minor typographical slips at `line 825` ("right" for left), `line 843` (`r_k` for `r_n`),
  `line 1451` ("absolute value" where `W_{QDE} ≥ 0`), and `line 1526` ("dependent" for
  independent) are formalized as intended.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Real Set Topology
open scoped Quaternion Matrix

namespace Papers.arxiv_1510_02224

/-! ### 1. Right/Left Modules, Lemma 4.2, and Definition 4.3 -/

/-- Hamilton multiplication on `ℍ[ℝ]` is noncommutative (`i * j ≠ j * i`). -/
theorem quat_not_commutative : ∃ p q : ℍ[ℝ], p * q ≠ q * p := by
  refine ⟨quatI, quatJ, fun h ↦ ?_⟩
  have hk := congrArg QuaternionAlgebra.imK h
  rw [quatI_mul_quatJ, quatJ_mul_quatI] at hk
  simp only [quatK_imK, Quaternion.imK_neg] at hk
  linarith

/-- Multiplication on `ℍ[ℝ]` does not satisfy `Std.Commutative`. -/
theorem not_stdCommutative_quat_mul : ¬ Std.Commutative (α := ℍ[ℝ]) (· * ·) := fun h ↦
  let ⟨p, q, hpq⟩ := quat_not_commutative; hpq (h.comm p q)

/-- **Four-way direct-sum equivalence for finite families of submodules**: for `N : Fin m →
Submodule R A`, unique sum representation, mutual disjointness `(⨆ j ≠ k, N j) ⊓ N k = ⊥`,
sequential disjointness `(⨆ j < k, N j) ⊓ N k = ⊥` (`1 ≤ k`), and zero-sum triviality are
equivalent. -/
theorem submodule_directSum_tfae {R A : Type*} [Ring R] [AddCommGroup A] [Module R A]
    {m : ℕ} (N : Fin m → Submodule R A) :
    List.TFAE
      [ (∀ x ∈ (⨆ i, N i), ∃! f : (i : Fin m) → N i, ∑ i, (f i : A) = x),
        (∀ k : Fin m, (⨆ (j : Fin m) (_ : j ≠ k), N j) ⊓ N k = ⊥),
        (∀ k : Fin m, 1 ≤ (k : ℕ) → (⨆ (j : Fin m) (_ : j < k), N j) ⊓ N k = ⊥),
        (∀ x : Fin m → A, (∀ i, x i ∈ N i) → ∑ i, x i = 0 → ∀ i, x i = 0) ] := by
  classical
  have h14 : (∀ x ∈ (⨆ i, N i), ∃! f : (i : Fin m) → N i, ∑ i, (f i : A) = x) →
      (∀ x : Fin m → A, (∀ i, x i ∈ N i) → ∑ i, x i = 0 → ∀ i, x i = 0) := fun h x hx hs i ↦ by
    obtain ⟨_, _, hu⟩ := h 0 (Submodule.zero_mem _)
    have hf : (fun j ↦ (⟨x j, hx j⟩ : N j)) = (fun j ↦ (0 : N j)) :=
      (hu _ hs).trans (hu _ (by simp)).symm
    exact congrArg Subtype.val (congr_fun hf i)
  have h42 : (∀ x : Fin m → A, (∀ i, x i ∈ N i) → ∑ i, x i = 0 → ∀ i, x i = 0) →
      (∀ k : Fin m, (⨆ (j : Fin m) (_ : j ≠ k), N j) ⊓ N k = ⊥) := fun h k ↦ by
    have hind : iSupIndep N := by
      rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
      intro s v hv hv0 i hi
      let w : Fin m → A := fun j ↦ if j ∈ s then v j else 0
      have hw_mem : ∀ j, w j ∈ N j := fun j ↦ by
        dsimp only [w]; split_ifs with hj
        · exact hv j hj
        · exact (N j).zero_mem
      have hw_sum : ∑ j, w j = 0 := by
        simpa only [w, Finset.sum_ite_mem, Finset.univ_inter] using hv0
      simpa [w, hi] using h w hw_mem hw_sum i
    rw [inf_comm, ← disjoint_iff]; exact hind k
  have h23 : (∀ k : Fin m, (⨆ (j : Fin m) (_ : j ≠ k), N j) ⊓ N k = ⊥) →
      (∀ k : Fin m, 1 ≤ (k : ℕ) → (⨆ (j : Fin m) (_ : j < k), N j) ⊓ N k = ⊥) := fun h k _ ↦
    le_antisymm (le_trans (inf_le_inf_right (N k)
      (iSup_mono fun j ↦ iSup_le fun hj ↦ le_iSup (fun _ : j ≠ k ↦ N j) hj.ne)) (h k).le) bot_le
  have h34 : (∀ k : Fin m, 1 ≤ (k : ℕ) → (⨆ (j : Fin m) (_ : j < k), N j) ⊓ N k = ⊥) →
      (∀ x : Fin m → A, (∀ i, x i ∈ N i) → ∑ i, x i = 0 → ∀ i, x i = 0) := fun h x hx hs ↦ by
    by_contra hne
    have hnot : ∃ i : Fin m, x i ≠ 0 := by
      by_contra hall; exact hne fun i ↦ by by_contra hxi; exact hall ⟨i, hxi⟩
    let S : Finset (Fin m) := Finset.univ.filter (fun i ↦ x i ≠ 0)
    have hSne : S.Nonempty :=
      let ⟨i, hi⟩ := hnot; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let k : Fin m := S.max' hSne
    have hxk_ne : x k ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    have hsum_split : (∑ j ∈ Finset.univ.filter (· < k), x j) + x k = 0 := by
      rw [← hs]
      have hsub : (∑ j : Fin m, x j) = ∑ j ∈ Finset.univ.filter (· ≤ k), x j := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hjnot ↦ ?_
        by_contra hj0
        exact hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j,
          Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩)⟩)
      have hpart : Finset.univ.filter (· ≤ k) = insert k (Finset.univ.filter (· < k)) := by
        ext j; simp [le_iff_eq_or_lt]
      rw [hsub, hpart, Finset.sum_insert (by simp), add_comm]
    by_cases hk0 : (k : ℕ) = 0
    · have hempty : Finset.univ.filter (· < k) = ∅ := Finset.filter_eq_empty_iff.mpr fun j _ hj ↦ by
        have : (j : ℕ) < (k : ℕ) := hj; omega
      rw [hempty, Finset.sum_empty, zero_add] at hsum_split; exact hxk_ne hsum_split
    · have hmem_lt : x k ∈ ⨆ (j : Fin m) (_ : j < k), N j := by
        rw [eq_neg_of_add_eq_zero_right hsum_split, Submodule.neg_mem_iff]
        exact Submodule.sum_mem _ fun j hj ↦ Submodule.mem_iSup_of_mem j
          (Submodule.mem_iSup_of_mem (Finset.mem_filter.mp hj).2 (hx j))
      have hmem_inf : x k ∈ (⨆ (j : Fin m) (_ : j < k), N j) ⊓ N k := ⟨hmem_lt, hx k⟩
      rw [h k (Nat.pos_of_ne_zero hk0), Submodule.mem_bot] at hmem_inf; exact hxk_ne hmem_inf
  have h41 : (∀ x : Fin m → A, (∀ i, x i ∈ N i) → ∑ i, x i = 0 → ∀ i, x i = 0) →
      (∀ x ∈ (⨆ i, N i), ∃! f : (i : Fin m) → N i, ∑ i, (f i : A) = x) := fun h x hx ↦ by
    obtain ⟨f, hf, hsum_f⟩ := (Submodule.mem_iSup_iff_exists_finsupp N x).mp hx
    have hsum_eq : ∑ i : Fin m, f i = x :=
      hsum_f ▸ (Finsupp.sum_fintype f (fun _ a ↦ a) (fun _ ↦ rfl)).symm
    refine ⟨fun i ↦ ⟨f i, hf i⟩, hsum_eq, fun g hg ↦ funext fun i ↦ Subtype.ext ?_⟩
    have hdiff : ∑ j, ((g j : A) - f j) = 0 := by rw [Finset.sum_sub_distrib, hg, hsum_eq, sub_self]
    exact sub_eq_zero.mp (h _ (fun j ↦ (N j).sub_mem (g j).2 (hf j)) hdiff i)
  tfae_finish

/-- Equivalence between `iSupIndep N` and condition `(ii)` of `submodule_directSum_tfae`. -/
theorem submodule_iSupIndep_iff_forall_inf_ne_bot {R A : Type*} [Ring R] [AddCommGroup A]
    [Module R A] {m : ℕ} (N : Fin m → Submodule R A) :
    iSupIndep N ↔ ∀ k : Fin m, (⨆ (j : Fin m) (_ : j ≠ k), N j) ⊓ N k = ⊥ := by
  simp_rw [iSupIndep_def, disjoint_iff, inf_comm]

/-- Equivalence between `iSupIndep N` and unique representation in `⨆ i, N i`. -/
theorem submodule_iSupIndep_iff_unique_rep {R A : Type*} [Ring R] [AddCommGroup A]
    [Module R A] {m : ℕ} (N : Fin m → Submodule R A) :
    iSupIndep N ↔ ∀ x ∈ (⨆ i, N i), ∃! f : (i : Fin m) → N i, ∑ i, (f i : A) = x :=
  (submodule_iSupIndep_iff_forall_inf_ne_bot N).trans ((submodule_directSum_tfae N).out 2 1)

/-- Two-representation uniqueness equivalence for `N : Fin m → Submodule R A`. -/
theorem submodule_iSupIndep_iff_eq_rep {R A : Type*} [Ring R] [AddCommGroup A]
    [Module R A] {m : ℕ} (N : Fin m → Submodule R A) :
    iSupIndep N ↔ ∀ x y : Fin m → A, (∀ i, x i ∈ N i) → (∀ i, y i ∈ N i) →
        ∑ i, x i = ∑ i, y i → ∀ i, x i = y i := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_imp_eq]
  refine ⟨fun h x y hx hy hxy i ↦ h Finset.univ x y (fun j _ ↦ ⟨hx j, hy j⟩) hxy i
      (Finset.mem_univ i), fun h s v w hvw hsum i hi ↦ ?_⟩
  let v' : Fin m → A := fun j ↦ if j ∈ s then v j else 0
  let w' : Fin m → A := fun j ↦ if j ∈ s then w j else 0
  have hv' : ∀ j, v' j ∈ N j := fun j ↦ by
    dsimp only [v']; split_ifs with hj
    · exact (hvw j hj).1
    · exact (N j).zero_mem
  have hw' : ∀ j, w' j ∈ N j := fun j ↦ by
    dsimp only [w']; split_ifs with hj
    · exact (hvw j hj).2
    · exact (N j).zero_mem
  have hsum' : ∑ j, v' j = ∑ j, w' j := by
    have hv_eq : ∑ j : Fin m, v' j = ∑ j ∈ s, v j := by simp [v', Finset.sum_ite_mem]
    have hw_eq : ∑ j : Fin m, w' j = ∑ j ∈ s, w j := by simp [w', Finset.sum_ite_mem]
    rw [hv_eq, hw_eq, hsum]
  simpa [v', w', hi] using h v' w' hv' hw' hsum' i

/-- Equivalence between `iSupIndep N` and `DirectSum.IsInternal` on `⨆ j, N j`. -/
theorem submodule_iSupIndep_iff_directSum_isInternal {R A : Type*} [Ring R] [AddCommGroup A]
    [Module R A] {m : ℕ} (N : Fin m → Submodule R A) :
    iSupIndep N ↔
      DirectSum.IsInternal (fun i : Fin m ↦ (N i).comap (⨆ j, N j).subtype) := by
  classical
  let p := ⨆ j, N j
  have hmap_i : ∀ i : Fin m, ((N i).comap p.subtype).map p.subtype = N i := fun i ↦ by
    rw [Submodule.map_comap_subtype, inf_of_le_right (le_iSup N i)]
  have htop : (⨆ i : Fin m, (N i).comap p.subtype) = ⊤ := by
    apply Submodule.map_injective_of_injective p.injective_subtype
    rw [Submodule.map_iSup, Submodule.map_top, Submodule.range_subtype]
    simp_rw [hmap_i]; rfl
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top, and_iff_left htop]
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero, iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  refine ⟨fun h s v hv hv0 i hi ↦ Subtype.ext ?_, fun h s v hv hv0 i hi ↦ ?_⟩
  · have hsum : ∑ j ∈ s, (v j : A) = 0 := by
      simpa only [map_sum, Submodule.subtype_apply, ZeroMemClass.coe_zero] using
        congrArg p.subtype hv0
    exact h s (fun j ↦ (v j : A)) (fun j hj ↦ hv j hj) hsum i hi
  · let w : Fin m → p := fun j ↦ if hj : j ∈ s then ⟨v j, le_iSup N j (hv j hj)⟩ else 0
    have hw_sum : ∑ j ∈ s, w j = 0 := by
      apply Subtype.ext
      have hcoe : p.subtype (∑ j ∈ s, w j) = ∑ j ∈ s, v j := by
        rw [map_sum]; exact Finset.sum_congr rfl fun j hj ↦ by simp [w, hj]
      simpa only [Submodule.subtype_apply, ZeroMemClass.coe_zero, hv0] using hcoe
    have hwi := congrArg Subtype.val (h s w (fun j hj ↦ by simp [w, hj, hv j hj]) hw_sum i hi)
    simpa [w, hi] using hwi

/-- Right linear dependence of `x₁, x₂ : ℝ → (n → ℍ[ℝ])` on `I`. -/
def AreRightLinearlyDependentOn {n : Type*} (I : Set ℝ) (x₁ x₂ : ℝ → (n → ℍ[ℝ])) : Prop :=
  ∃ q₁ q₂ : ℍ[ℝ], (q₁ ≠ 0 ∨ q₂ ≠ 0) ∧ ∀ t ∈ I, (fun i ↦ x₁ t i * q₁ + x₂ t i * q₂) = 0

theorem areRightLinearlyDependentOn_def {n : Type*} (I : Set ℝ) (x₁ x₂ : ℝ → (n → ℍ[ℝ])) :
    AreRightLinearlyDependentOn I x₁ x₂ =
      ∃ q₁ q₂ : ℍ[ℝ], (q₁ ≠ 0 ∨ q₂ ≠ 0) ∧ ∀ t ∈ I, (fun i ↦ x₁ t i * q₁ + x₂ t i * q₂) = 0 := rfl

@[grind =] theorem areRightLinearlyDependentOn_iff {n : Type*} (I : Set ℝ)
    (x₁ x₂ : ℝ → (n → ℍ[ℝ])) : AreRightLinearlyDependentOn I x₁ x₂ ↔
      ∃ q₁ q₂ : ℍ[ℝ], (q₁ ≠ 0 ∨ q₂ ≠ 0) ∧ ∀ t ∈ I, (fun i ↦ x₁ t i * q₁ + x₂ t i * q₂) = 0 :=
  Iff.rfl

/-- Right linear independence of `x₁, x₂ : ℝ → (n → ℍ[ℝ])` on `I`. -/
def AreRightLinearlyIndependentOn {n : Type*} (I : Set ℝ) (x₁ x₂ : ℝ → (n → ℍ[ℝ])) : Prop :=
  ∀ q₁ q₂ : ℍ[ℝ], (∀ t ∈ I, (fun i ↦ x₁ t i * q₁ + x₂ t i * q₂) = 0) → q₁ = 0 ∧ q₂ = 0

theorem areRightLinearlyIndependentOn_def {n : Type*} (I : Set ℝ) (x₁ x₂ : ℝ → (n → ℍ[ℝ])) :
    AreRightLinearlyIndependentOn I x₁ x₂ =
      ∀ q₁ q₂ : ℍ[ℝ], (∀ t ∈ I, (fun i ↦ x₁ t i * q₁ + x₂ t i * q₂) = 0) → q₁ = 0 ∧ q₂ = 0 := rfl

@[grind =] theorem areRightLinearlyIndependentOn_iff {n : Type*} (I : Set ℝ)
    (x₁ x₂ : ℝ → (n → ℍ[ℝ])) : AreRightLinearlyIndependentOn I x₁ x₂ ↔
      ∀ q₁ q₂ : ℍ[ℝ], (∀ t ∈ I, (fun i ↦ x₁ t i * q₁ + x₂ t i * q₂) = 0) → q₁ = 0 ∧ q₂ = 0 :=
  Iff.rfl

/-- Left linear dependence of `x₁, x₂ : ℝ → (n → ℍ[ℝ])` on `I`. -/
def AreLeftLinearlyDependentOn {n : Type*} (I : Set ℝ) (x₁ x₂ : ℝ → (n → ℍ[ℝ])) : Prop :=
  ∃ q₁ q₂ : ℍ[ℝ], (q₁ ≠ 0 ∨ q₂ ≠ 0) ∧ ∀ t ∈ I, (fun i ↦ q₁ * x₁ t i + q₂ * x₂ t i) = 0

theorem areLeftLinearlyDependentOn_def {n : Type*} (I : Set ℝ) (x₁ x₂ : ℝ → (n → ℍ[ℝ])) :
    AreLeftLinearlyDependentOn I x₁ x₂ =
      ∃ q₁ q₂ : ℍ[ℝ], (q₁ ≠ 0 ∨ q₂ ≠ 0) ∧ ∀ t ∈ I, (fun i ↦ q₁ * x₁ t i + q₂ * x₂ t i) = 0 := rfl

@[grind =] theorem areLeftLinearlyDependentOn_iff {n : Type*} (I : Set ℝ)
    (x₁ x₂ : ℝ → (n → ℍ[ℝ])) : AreLeftLinearlyDependentOn I x₁ x₂ ↔
      ∃ q₁ q₂ : ℍ[ℝ], (q₁ ≠ 0 ∨ q₂ ≠ 0) ∧ ∀ t ∈ I, (fun i ↦ q₁ * x₁ t i + q₂ * x₂ t i) = 0 :=
  Iff.rfl

/-- Left linear independence of `x₁, x₂ : ℝ → (n → ℍ[ℝ])` on `I`. -/
def AreLeftLinearlyIndependentOn {n : Type*} (I : Set ℝ) (x₁ x₂ : ℝ → (n → ℍ[ℝ])) : Prop :=
  ∀ q₁ q₂ : ℍ[ℝ], (∀ t ∈ I, (fun i ↦ q₁ * x₁ t i + q₂ * x₂ t i) = 0) → q₁ = 0 ∧ q₂ = 0

theorem areLeftLinearlyIndependentOn_def {n : Type*} (I : Set ℝ) (x₁ x₂ : ℝ → (n → ℍ[ℝ])) :
    AreLeftLinearlyIndependentOn I x₁ x₂ =
      ∀ q₁ q₂ : ℍ[ℝ], (∀ t ∈ I, (fun i ↦ q₁ * x₁ t i + q₂ * x₂ t i) = 0) → q₁ = 0 ∧ q₂ = 0 := rfl

@[grind =] theorem areLeftLinearlyIndependentOn_iff {n : Type*} (I : Set ℝ)
    (x₁ x₂ : ℝ → (n → ℍ[ℝ])) : AreLeftLinearlyIndependentOn I x₁ x₂ ↔
      ∀ q₁ q₂ : ℍ[ℝ], (∀ t ∈ I, (fun i ↦ q₁ * x₁ t i + q₂ * x₂ t i) = 0) → q₁ = 0 ∧ q₂ = 0 :=
  Iff.rfl

@[simp] theorem not_areRightLinearlyDependentOn_iff {n : Type*} (I : Set ℝ)
    (x₁ x₂ : ℝ → (n → ℍ[ℝ])) :
    ¬ AreRightLinearlyDependentOn I x₁ x₂ ↔ AreRightLinearlyIndependentOn I x₁ x₂ :=
  ⟨fun h q₁ q₂ hall ↦ by_contra fun hn ↦ h ⟨q₁, q₂, not_and_or.mp hn, hall⟩,
   fun h ⟨q₁, q₂, hne, hall⟩ ↦
     hne.elim (fun h1 ↦ h1 (h q₁ q₂ hall).1) (fun h2 ↦ h2 (h q₁ q₂ hall).2)⟩

@[simp] theorem not_areLeftLinearlyDependentOn_iff {n : Type*} (I : Set ℝ)
    (x₁ x₂ : ℝ → (n → ℍ[ℝ])) :
    ¬ AreLeftLinearlyDependentOn I x₁ x₂ ↔ AreLeftLinearlyIndependentOn I x₁ x₂ :=
  ⟨fun h q₁ q₂ hall ↦ by_contra fun hn ↦ h ⟨q₁, q₂, not_and_or.mp hn, hall⟩,
   fun h ⟨q₁, q₂, hne, hall⟩ ↦
     hne.elim (fun h1 ↦ h1 (h q₁ q₂ hall).1) (fun h2 ↦ h2 (h q₁ q₂ hall).2)⟩

@[simp] theorem not_areRightLinearlyIndependentOn_iff {n : Type*} (I : Set ℝ)
    (x₁ x₂ : ℝ → (n → ℍ[ℝ])) :
    ¬ AreRightLinearlyIndependentOn I x₁ x₂ ↔ AreRightLinearlyDependentOn I x₁ x₂ := by
  rw [← not_areRightLinearlyDependentOn_iff, not_not]

@[simp] theorem not_areLeftLinearlyIndependentOn_iff {n : Type*} (I : Set ℝ)
    (x₁ x₂ : ℝ → (n → ℍ[ℝ])) :
    ¬ AreLeftLinearlyIndependentOn I x₁ x₂ ↔ AreLeftLinearlyDependentOn I x₁ x₂ := by
  rw [← not_areLeftLinearlyDependentOn_iff, not_not]

/-- Equivalence between `AreRightLinearlyIndependentOn` and Mathlib's
`LinearIndependent ℍ[ℝ]ᵐᵒᵖ ![I.domRestrict x₁, I.domRestrict x₂]`. -/
theorem areRightLinearlyIndependentOn_iff_linearIndependent {n : Type*} (I : Set ℝ)
    (x₁ x₂ : ℝ → (n → ℍ[ℝ])) :
    AreRightLinearlyIndependentOn I x₁ x₂ ↔
      LinearIndependent ℍ[ℝ]ᵐᵒᵖ ![I.domRestrict x₁, I.domRestrict x₂] := by
  rw [areRightLinearlyIndependentOn_iff, Fintype.linearIndependent_iff]
  refine ⟨fun h g hg i ↦ ?_, fun h q₁ q₂ hrel ↦ ?_⟩
  · have hsum : ∀ t ∈ I,
        (fun j ↦ x₁ t j * MulOpposite.unop (g 0) + x₂ t j * MulOpposite.unop (g 1)) = 0 :=
      fun t ht ↦ funext fun j ↦ by
        simpa [Fin.sum_univ_two, MulOpposite.smul_eq_mul_unop] using
          congr_fun (congr_fun hg ⟨t, ht⟩) j
    have h0 := h (MulOpposite.unop (g 0)) (MulOpposite.unop (g 1)) hsum
    fin_cases i
    · exact MulOpposite.unop_injective h0.1
    · exact MulOpposite.unop_injective h0.2
  · let g : Fin 2 → ℍ[ℝ]ᵐᵒᵖ := ![MulOpposite.op q₁, MulOpposite.op q₂]
    have hg : ∑ i : Fin 2, g i • ![I.domRestrict x₁, I.domRestrict x₂] i = 0 := by
      funext ⟨t, ht⟩ j
      simpa [g, Fin.sum_univ_two, MulOpposite.smul_eq_mul_unop] using congr_fun (hrel t ht) j
    exact ⟨MulOpposite.op_injective (h g hg 0), MulOpposite.op_injective (h g hg 1)⟩

/-- Equivalence between `AreLeftLinearlyIndependentOn` and Mathlib's
`LinearIndependent ℍ[ℝ] ![I.domRestrict x₁, I.domRestrict x₂]`. -/
theorem areLeftLinearlyIndependentOn_iff_linearIndependent {n : Type*} (I : Set ℝ)
    (x₁ x₂ : ℝ → (n → ℍ[ℝ])) :
    AreLeftLinearlyIndependentOn I x₁ x₂ ↔
      LinearIndependent ℍ[ℝ] ![I.domRestrict x₁, I.domRestrict x₂] := by
  rw [areLeftLinearlyIndependentOn_iff, Fintype.linearIndependent_iff]
  refine ⟨fun h g hg i ↦ ?_, fun h q₁ q₂ hrel ↦ ?_⟩
  · have hsum : ∀ t ∈ I, (fun j ↦ g 0 * x₁ t j + g 1 * x₂ t j) = 0 := fun t ht ↦ funext fun j ↦ by
      simpa [Fin.sum_univ_two, smul_eq_mul] using congr_fun (congr_fun hg ⟨t, ht⟩) j
    have h0 := h (g 0) (g 1) hsum
    fin_cases i
    · exact h0.1
    · exact h0.2
  · let g : Fin 2 → ℍ[ℝ] := ![q₁, q₂]
    have hg : ∑ i : Fin 2, g i • ![I.domRestrict x₁, I.domRestrict x₂] i = 0 := by
      funext ⟨t, ht⟩ j; simpa [g, Fin.sum_univ_two, smul_eq_mul] using congr_fun (hrel t ht) j
    exact ⟨h g hg 0, h g hg 1⟩

/-! ### 2. Cayley `rdet`/`cdet`, `W_ODE` Failure, Double Determinant, and `W_QDE` -/

/-- Cayley row determinant `rdet M = M 0 0 * M 1 1 - M 0 1 * M 1 0`. -/
def cayleyRDet (M : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) : ℍ[ℝ] := M 0 0 * M 1 1 - M 0 1 * M 1 0
theorem cayleyRDet_def (M : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    cayleyRDet M = M 0 0 * M 1 1 - M 0 1 * M 1 0 := rfl
@[simp, grind =] theorem cayleyRDet_apply (M : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    cayleyRDet M = M 0 0 * M 1 1 - M 0 1 * M 1 0 := rfl

/-- Cayley column determinant `cdet M = M 0 0 * M 1 1 - M 1 0 * M 0 1`. -/
def cayleyCDet (M : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) : ℍ[ℝ] := M 0 0 * M 1 1 - M 1 0 * M 0 1
theorem cayleyCDet_def (M : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    cayleyCDet M = M 0 0 * M 1 1 - M 1 0 * M 0 1 := rfl
@[simp, grind =] theorem cayleyCDet_apply (M : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    cayleyCDet M = M 0 0 * M 1 1 - M 1 0 * M 0 1 := rfl

theorem cayleyRDet_zero : cayleyRDet 0 = 0 := by simp
theorem cayleyRDet_one : cayleyRDet 1 = 1 := by simp
theorem cayleyCDet_zero : cayleyCDet 0 = 0 := by simp
theorem cayleyCDet_one : cayleyCDet 1 = 1 := by simp

/-- `2 × 2` quaternionic matrix whose columns are `x₁` and `x₂`. -/
def colPairMatrix (x₁ x₂ : Fin 2 → ℍ[ℝ]) : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  Matrix.of fun i j ↦ if j = 0 then x₁ i else x₂ i
theorem colPairMatrix_def (x₁ x₂ : Fin 2 → ℍ[ℝ]) :
    colPairMatrix x₁ x₂ = Matrix.of fun i j ↦ if j = 0 then x₁ i else x₂ i := rfl
theorem colPairMatrix_apply (x₁ x₂ : Fin 2 → ℍ[ℝ]) (i j : Fin 2) :
    colPairMatrix x₁ x₂ i j = if j = 0 then x₁ i else x₂ i := rfl
@[simp, grind =] theorem colPairMatrix_apply_zero (x₁ x₂ : Fin 2 → ℍ[ℝ]) (i : Fin 2) :
    colPairMatrix x₁ x₂ i 0 = x₁ i := rfl
@[simp, grind =] theorem colPairMatrix_apply_one (x₁ x₂ : Fin 2 → ℍ[ℝ]) (i : Fin 2) :
    colPairMatrix x₁ x₂ i 1 = x₂ i := rfl

@[simp, grind =] theorem colPairMatrix_mulVec (x₁ x₂ q : Fin 2 → ℍ[ℝ]) :
    colPairMatrix x₁ x₂ *ᵥ q = fun i ↦ x₁ i * q 0 + x₂ i * q 1 := by
  funext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem mul_colPairMatrix (A : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (x₁ x₂ : Fin 2 → ℍ[ℝ]) :
    A * colPairMatrix x₁ x₂ = colPairMatrix (A *ᵥ x₁) (A *ᵥ x₂) := by
  funext i j; fin_cases j <;> simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem colPairMatrix_conjTranspose_mul_colPairMatrix (x₁ x₂ : Fin 2 → ℍ[ℝ]) (j k : Fin 2) :
    ((colPairMatrix x₁ x₂)ᴴ * colPairMatrix x₁ x₂) j k =
      star (colPairMatrix x₁ x₂ 0 j) * colPairMatrix x₁ x₂ 0 k +
        star (colPairMatrix x₁ x₂ 1 j) * colPairMatrix x₁ x₂ 1 k := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]

theorem colPairMatrix_mul_conjTranspose (x₁ x₂ : Fin 2 → ℍ[ℝ]) (i l : Fin 2) :
    (colPairMatrix x₁ x₂ * (colPairMatrix x₁ x₂)ᴴ) i l =
      x₁ i * star (x₁ l) + x₂ i * star (x₂ l) := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]

theorem hasDerivWithinAt_colPairMatrix_iff {x₁ x₂ : ℝ → (Fin 2 → ℍ[ℝ])}
    {x₁' x₂' : Fin 2 → ℍ[ℝ]} {I : Set ℝ} {t : ℝ} :
    HasDerivWithinAt (fun s ↦ colPairMatrix (x₁ s) (x₂ s)) (colPairMatrix x₁' x₂') I t ↔
      HasDerivWithinAt x₁ x₁' I t ∧ HasDerivWithinAt x₂ x₂' I t := by
  rw [hasDerivWithinAt_quatMatrix_iff, hasDerivWithinAt_quatVec_iff, hasDerivWithinAt_quatVec_iff]
  refine ⟨fun h ↦ ⟨fun i ↦ h i 0, fun i ↦ h i 1⟩, fun ⟨h₁, h₂⟩ i j ↦ ?_⟩
  fin_cases j
  · exact h₁ i
  · exact h₂ i

theorem colPairMatrix_hasDerivWithinAt_of_isLinearQDESolOn
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} {I : Set ℝ} {x₁ x₂ : ℝ → (Fin 2 → ℍ[ℝ])}
    (hx₁ : IsLinearQDESolOn A I x₁) (hx₂ : IsLinearQDESolOn A I x₂) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun s ↦ colPairMatrix (x₁ s) (x₂ s))
      (A t * colPairMatrix (x₁ t) (x₂ t)) I t := by
  rw [mul_colPairMatrix, hasDerivWithinAt_colPairMatrix_iff]; exact ⟨hx₁ t ht, hx₂ t ht⟩

/-- Naive ODE-style Cayley Wronskian `W_{ODE}(t) = rdet [x₁(t), x₂(t)]` in `ℍ[ℝ]`. -/
def quatWronskianODE (x₁ x₂ : ℝ → (Fin 2 → ℍ[ℝ])) (t : ℝ) : ℍ[ℝ] :=
  cayleyRDet (colPairMatrix (x₁ t) (x₂ t))
theorem quatWronskianODE_def (x₁ x₂ : ℝ → (Fin 2 → ℍ[ℝ])) (t : ℝ) :
    quatWronskianODE x₁ x₂ t = cayleyRDet (colPairMatrix (x₁ t) (x₂ t)) := rfl
@[simp, grind =] theorem quatWronskianODE_apply (x₁ x₂ : ℝ → (Fin 2 → ℍ[ℝ])) (t : ℝ) :
    quatWronskianODE x₁ x₂ t = x₁ t 0 * x₂ t 1 - x₂ t 0 * x₁ t 1 := rfl

/-- **Failure of the naive ODE Cayley Wronskian for QDEs**: there exist right linearly dependent
global solutions `x₁ = x₂ * η` of `x'(t) = A(t) x(t)` with `quatWronskianODE x₁ x₂ t ≠ 0`. -/
theorem exists_rightLinearlyDependent_quatWronskianODE_ne_zero :
    ∃ (A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (x₁ x₂ : ℝ → (Fin 2 → ℍ[ℝ])) (η : ℍ[ℝ]),
      Continuous A ∧ IsLinearQDESol A x₁ ∧ IsLinearQDESol A x₂ ∧
        (∀ t i, x₁ t i = x₂ t i * η) ∧ AreRightLinearlyDependentOn Set.univ x₁ x₂ ∧
        ∀ t, quatWronskianODE x₁ x₂ t ≠ 0 := by
  let A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ] := fun _ ↦ 1
  let v : Fin 2 → ℍ[ℝ] := ![1, quatJ]
  let x₂ : ℝ → (Fin 2 → ℍ[ℝ]) := fun t i ↦ (Real.exp t : ℍ[ℝ]) * v i
  let η : ℍ[ℝ] := quatI
  let x₁ : ℝ → (Fin 2 → ℍ[ℝ]) := fun t i ↦ x₂ t i * η
  have hx₂ : IsLinearQDESol A x₂ := by
    rw [isLinearQDESol_iff]; intro t; rw [hasDerivAt_quatVec_iff]; intro i
    have hmul : (A t *ᵥ x₂ t) i = x₂ t i := by simp [A]
    have hexp : HasDerivAt (fun τ ↦ ((Real.exp τ : ℝ) : ℍ[ℝ])) ((Real.exp t : ℝ) : ℍ[ℝ]) t :=
      (Algebra.linearMap ℝ ℍ[ℝ]).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        (Real.hasDerivAt_exp t)
    rw [hmul]; simpa [x₂] using hexp.mul_const (v i)
  have hx₁ : IsLinearQDESol A x₁ := by
    rw [← isLinearQDESolOn_univ_iff]; exact (hx₂.isLinearQDESolOn univ).mul_const_right η
  have hdep : AreRightLinearlyDependentOn Set.univ x₁ x₂ :=
    ⟨1, -η, Or.inl one_ne_zero, fun t _ ↦ funext fun i ↦ by simp [x₁]⟩
  refine ⟨A, x₁, x₂, η, continuous_const, hx₁, hx₂, fun _ _ ↦ rfl, hdep, fun t h0 ↦ ?_⟩
  have hval : quatWronskianODE x₁ x₂ t = ((2 * Real.exp t ^ 2 : ℝ) : ℍ[ℝ]) * quatK := by
    rw [quatWronskianODE_apply]
    have hsq : ((Real.exp t : ℝ) : ℍ[ℝ]) * ((Real.exp t : ℝ) : ℍ[ℝ]) =
        ((Real.exp t ^ 2 : ℝ) : ℍ[ℝ]) := by rw [← Quaternion.coe_mul, ← sq]
    have h1 : x₁ t 0 * x₂ t 1 = ((Real.exp t ^ 2 : ℝ) : ℍ[ℝ]) * quatK := by
      simp only [x₁, x₂, η, v, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
      rw [← mul_assoc (((Real.exp t : ℝ) : ℍ[ℝ]) * quatI) _ quatJ,
        mul_assoc ((Real.exp t : ℝ) : ℍ[ℝ]) quatI _,
        ← Quaternion.coe_commutes (Real.exp t) quatI,
        ← mul_assoc, hsq, mul_assoc, quatI_mul_quatJ]
    have h2 : x₂ t 0 * x₁ t 1 = -(((Real.exp t ^ 2 : ℝ) : ℍ[ℝ]) * quatK) := by
      simp only [x₁, x₂, η, v, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
      rw [mul_assoc ((Real.exp t : ℝ) : ℍ[ℝ]) quatJ quatI,
        ← mul_assoc ((Real.exp t : ℝ) : ℍ[ℝ]), hsq, quatJ_mul_quatI, mul_neg]
    have hsum : ((Real.exp t ^ 2 : ℝ) : ℍ[ℝ]) + ((Real.exp t ^ 2 : ℝ) : ℍ[ℝ]) =
        ((2 * Real.exp t ^ 2 : ℝ) : ℍ[ℝ]) := by rw [← Quaternion.coe_add, two_mul]
    rw [h1, h2, sub_neg_eq_add, ← add_mul, hsum]
  rw [hval] at h0
  have hk := congrArg QuaternionAlgebra.imK h0
  simp only [Quaternion.imK_mul, Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe,
    Quaternion.imK_coe, quatK_re, quatK_imI, quatK_imJ, quatK_imK, mul_one, mul_zero,
    add_zero, Quaternion.imK_zero] at hk
  have hpos : 0 < 2 * Real.exp t ^ 2 := by positivity
  linarith

/-- Real-valued double (Study) determinant `ddet M = Re (rdet (M * Mᴴ))`. -/
def quatDDet (M : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) : ℝ := (cayleyRDet (M * Mᴴ)).re
theorem quatDDet_def (M : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    quatDDet M = (cayleyRDet (M * Mᴴ)).re := rfl

/-- Explicit coordinate expansion of `quatDDet M = (cayleyRDet (M * Mᴴ)).re`. -/
theorem quatDDet_apply (M : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    quatDDet M =
      ‖M 0 0‖ ^ 2 * ‖M 1 1‖ ^ 2 + ‖M 0 1‖ ^ 2 * ‖M 1 0‖ ^ 2 -
        (M 0 1 * star (M 1 1) * M 1 0 * star (M 0 0)).re -
        (M 0 0 * star (M 1 0) * M 1 1 * star (M 0 1)).re := by
  rw [quatDDet_def, cayleyRDet_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, norm_sq_eq_normSq,
    Quaternion.normSq_def', Quaternion.re_sub, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_add, Quaternion.imI_add,
    Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]
  ring

/-- `cayleyRDet (M * Mᴴ)` is purely real and equals `(quatDDet M : ℍ[ℝ])`. -/
theorem cayleyRDet_mul_conjTranspose_eq_coe_quatDDet (M : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    cayleyRDet (M * Mᴴ) = (quatDDet M : ℍ[ℝ]) := by
  ext
  · rfl
  all_goals
    simp only [cayleyRDet_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe, Quaternion.imI_sub,
      Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_add, Quaternion.imI_add,
      Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star]
    ring

/-- `cayleyRDet (Mᴴ * M) = cayleyRDet (M * Mᴴ)` identically on `2 × 2` matrices. -/
theorem cayleyRDet_conjTranspose_mul_eq_mul_conjTranspose (M : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    cayleyRDet (Mᴴ * M) = cayleyRDet (M * Mᴴ) := by
  ext <;>
    simp only [cayleyRDet_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] <;>
    ring

/-- Conjugate-first real form: `quatDDet M = (cayleyRDet (Mᴴ * M)).re`. -/
theorem quatDDet_eq_cayleyRDet_conjTranspose_mul (M : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    quatDDet M = (cayleyRDet (Mᴴ * M)).re := by
  rw [quatDDet_def, cayleyRDet_conjTranspose_mul_eq_mul_conjTranspose]

/-- Non-multiplicativity of `cayleyRDet`: `cayleyRDet (M * Mᴴ) ≠ cayleyRDet M * cayleyRDet Mᴴ`. -/
theorem exists_cayleyRDet_mul_conjTranspose_ne :
    ∃ M : Matrix (Fin 2) (Fin 2) ℍ[ℝ],
      cayleyRDet (M * Mᴴ) ≠ cayleyRDet M * cayleyRDet Mᴴ := by
  let M : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then quatI
    else if i = 1 ∧ j = 0 then quatJ else quatK
  refine ⟨M, ?_⟩
  have hM0 : cayleyRDet M = 0 := by
    simp [M, cayleyRDet_apply, quatI_mul_quatJ]
  have hMMH : cayleyRDet (M * Mᴴ) = ((4 : ℝ) : ℍ[ℝ]) := by
    rw [cayleyRDet_mul_conjTranspose_eq_coe_quatDDet, quatDDet_apply]
    have h00 : M 0 0 = 1 := rfl
    have h01 : M 0 1 = quatI := rfl
    have h10 : M 1 0 = quatJ := rfl
    have h11 : M 1 1 = quatK := rfl
    have hc1 : (quatI * star quatK * quatJ * star (1 : ℍ[ℝ])).re = -1 := by simp
    have hc2 : (1 * star quatJ * quatK * star quatI).re = -1 := by simp
    rw [h00, h01, h10, h11, hc1, hc2, norm_one, norm_quatI, norm_quatJ, norm_quatK]; norm_num
  rw [hM0, zero_mul, hMMH]
  intro h; have hre := congrArg QuaternionAlgebra.re h
  simp only [Quaternion.re_coe, Quaternion.re_zero] at hre; norm_num at hre

/-- Spurious `1/2` factor check: `(1 / 2) * quatDDet 1 ≠ 1`. -/
theorem half_quatDDet_one_ne_one :
    (1 / 2 : ℝ) * quatDDet (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) ≠ 1 := by
  have h1 : quatDDet (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) = 1 := by simp [quatDDet_def]
  rw [h1]; norm_num

private lemma finSumFinEquiv_two_symm_zero :
    (finSumFinEquiv (m := 2) (n := 2)).symm 0 = Sum.inl 0 :=
  finSumFinEquiv_symm_apply_castAdd (0 : Fin 2)
private lemma finSumFinEquiv_two_symm_one :
    (finSumFinEquiv (m := 2) (n := 2)).symm 1 = Sum.inl 1 :=
  finSumFinEquiv_symm_apply_castAdd (1 : Fin 2)
private lemma finSumFinEquiv_two_symm_two :
    (finSumFinEquiv (m := 2) (n := 2)).symm 2 = Sum.inr 0 :=
  finSumFinEquiv_symm_apply_natAdd (0 : Fin 2)
private lemma finSumFinEquiv_two_symm_three :
    (finSumFinEquiv (m := 2) (n := 2)).symm 3 = Sum.inr 1 :=
  finSumFinEquiv_symm_apply_natAdd (1 : Fin 2)

private lemma det_fin_four {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3
        + A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1)
      - A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3
        + A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0)
      + A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3
        + A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0)
      - A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2
        + A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    one_mul, neg_one_mul]
  norm_num [Fin.succAbove]; ring

/-- **Complex-adjoint determinant identity in dimension `2`**:
`M.quatToComplex.det = (quatDDet M : ℂ)`. -/
theorem det_quatToComplex_fin_two (M : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    M.quatToComplex.det = (quatDDet M : ℂ) := by
  rw [← Matrix.det_reindex_self (finSumFinEquiv (m := 2) (n := 2)) M.quatToComplex, det_fin_four]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_two_symm_zero,
    finSumFinEquiv_two_symm_one, finSumFinEquiv_two_symm_two, finSumFinEquiv_two_symm_three,
    Matrix.quatToComplex_inl_inl, Matrix.quatToComplex_inl_inr, Matrix.quatToComplex_inr_inl,
    Matrix.quatToComplex_inr_inr]
  rw [quatDDet_apply]
  apply Complex.ext <;>
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.neg_re,
      Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.neg_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Quaternion.cFst_re, Quaternion.cFst_im, Quaternion.cSnd_re, Quaternion.cSnd_im,
      norm_sq_eq_normSq, Quaternion.normSq_def', Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star] <;>
    ring

@[simp] theorem quatDDet_zero : quatDDet (0 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) = 0 := by
  simp [quatDDet_def]
@[simp] theorem quatDDet_one : quatDDet (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) = 1 := by
  simp [quatDDet_def]

/-- Multiplicativity of `quatDDet`: `quatDDet (M * Q) = quatDDet M * quatDDet Q`. -/
theorem quatDDet_mul (M Q : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    quatDDet (M * Q) = quatDDet M * quatDDet Q := by
  rw [← Complex.ofReal_inj, Complex.ofReal_mul, ← det_quatToComplex_fin_two,
    ← det_quatToComplex_fin_two, ← det_quatToComplex_fin_two, Matrix.quatToComplex_mul,
    Matrix.det_mul]

/-- Nonnegativity of `quatDDet`: `0 ≤ quatDDet M`. -/
theorem quatDDet_nonneg (M : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) : 0 ≤ quatDDet M := by
  have hre_sq : ∀ q : ℍ[ℝ], q.re ≤ ‖q‖ := fun q ↦ by
    have hq2 : q.re ^ 2 ≤ ‖q‖ ^ 2 := by
      rw [norm_sq_eq_normSq, Quaternion.normSq_def']
      nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
    exact (le_abs_self q.re).trans ((sq_le_sq₀ (abs_nonneg q.re) (norm_nonneg q)).mp (by simpa))
  have hb1 : (M 0 1 * star (M 1 1) * M 1 0 * star (M 0 0)).re ≤
      (‖M 0 0‖ * ‖M 1 1‖) * (‖M 0 1‖ * ‖M 1 0‖) :=
    (hre_sq _).trans_eq (by simp only [norm_mul_eq_quat, norm_star]; ring)
  have hb2 : (M 0 0 * star (M 1 0) * M 1 1 * star (M 0 1)).re ≤
      (‖M 0 0‖ * ‖M 1 1‖) * (‖M 0 1‖ * ‖M 1 0‖) :=
    (hre_sq _).trans_eq (by simp only [norm_mul_eq_quat, norm_star]; ring)
  rw [quatDDet_apply]; linarith [sq_nonneg (‖M 0 0‖ * ‖M 1 1‖ - ‖M 0 1‖ * ‖M 1 0‖)]

@[simp] theorem quatDDet_conjTranspose (M : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    quatDDet Mᴴ = quatDDet M := by
  rw [← Complex.ofReal_inj, ← det_quatToComplex_fin_two, Matrix.quatToComplex_conjTranspose,
    Matrix.det_conjTranspose, det_quatToComplex_fin_two, Complex.star_def, Complex.conj_ofReal]

/-- Quaternionic Wronskian `W_{QDE}(t) = ddet (colPairMatrix (x₁ t) (x₂ t))`. -/
def quatWronskian (x₁ x₂ : ℝ → (Fin 2 → ℍ[ℝ])) (t : ℝ) : ℝ :=
  quatDDet (colPairMatrix (x₁ t) (x₂ t))
theorem quatWronskian_def (x₁ x₂ : ℝ → (Fin 2 → ℍ[ℝ])) (t : ℝ) :
    quatWronskian x₁ x₂ t = quatDDet (colPairMatrix (x₁ t) (x₂ t)) := rfl
@[simp, grind =] theorem quatWronskian_apply (x₁ x₂ : ℝ → (Fin 2 → ℍ[ℝ])) (t : ℝ) :
    quatWronskian x₁ x₂ t = quatDDet (colPairMatrix (x₁ t) (x₂ t)) := rfl
theorem quatWronskian_nonneg (x₁ x₂ : ℝ → (Fin 2 → ℍ[ℝ])) (t : ℝ) :
    0 ≤ quatWronskian x₁ x₂ t := quatDDet_nonneg _
theorem quatWronskian_eq_det_quatToComplex (x₁ x₂ : ℝ → (Fin 2 → ℍ[ℝ])) (t : ℝ) :
    (quatWronskian x₁ x₂ t : ℂ) = (colPairMatrix (x₁ t) (x₂ t)).quatToComplex.det :=
  (det_quatToComplex_fin_two _).symm

/-- A `2 × 2` quaternionic matrix `M` is two-sided invertible iff `quatDDet M ≠ 0`. -/
theorem isUnit_iff_quatDDet_ne_zero (M : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsUnit M ↔ quatDDet M ≠ 0 := by
  rw [← Matrix.isUnit_quatToComplex_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    det_quatToComplex_fin_two, ne_eq, Complex.ofReal_eq_zero]

/-- Right-kernel criterion: `M` annihilates a nonzero `q : Fin 2 → ℍ[ℝ]` iff `quatDDet M = 0`. -/
theorem exists_ne_zero_mulVec_eq_zero_iff_quatDDet_eq_zero (M : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    (∃ q : Fin 2 → ℍ[ℝ], q ≠ 0 ∧ M *ᵥ q = 0) ↔ quatDDet M = 0 := by
  rw [← Complex.ofReal_eq_zero, ← det_quatToComplex_fin_two, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun ⟨q, hq, hMq⟩ ↦ ⟨Quaternion.vecToComplex (Fin 2) q,
      fun h0 ↦ hq ((Quaternion.vecToComplex (Fin 2)).injective (by simpa only [map_zero] using h0)),
      by rw [← Matrix.vecToComplex_mulVec, hMq, map_zero]⟩,
    fun ⟨v, hv, hMv⟩ ↦ ⟨(Quaternion.vecToComplex (Fin 2)).symm v,
      fun h0 ↦ hv (by rw [← (Quaternion.vecToComplex (Fin 2)).apply_symm_apply v, h0, map_zero]),
      (Quaternion.vecToComplex (Fin 2)).injective
        (by rw [Matrix.vecToComplex_mulVec, LinearEquiv.apply_symm_apply, hMv, map_zero])⟩⟩

/-! ### 3. Right Dependence, Quaternionic Liouville Formula, and Wronskian Criterion -/

/-- If `x₁, x₂` are right linearly dependent on `I`, then `quatWronskian x₁ x₂ t = 0` for all
`t ∈ I`. -/
theorem quatWronskian_eq_zero_of_areRightLinearlyDependentOn
    {I : Set ℝ} {x₁ x₂ : ℝ → (Fin 2 → ℍ[ℝ])}
    (hdep : AreRightLinearlyDependentOn I x₁ x₂) {t : ℝ} (ht : t ∈ I) :
    quatWronskian x₁ x₂ t = 0 := by
  obtain ⟨q₁, q₂, hne, hrel⟩ := hdep
  let q : Fin 2 → ℍ[ℝ] := ![q₁, q₂]
  have hq_ne : q ≠ 0 := fun h0 ↦ hne.elim
    (fun h ↦ h (by simpa [q] using congr_fun h0 0))
    (fun h ↦ h (by simpa [q] using congr_fun h0 1))
  have hMq : colPairMatrix (x₁ t) (x₂ t) *ᵥ q = 0 := by
    rw [colPairMatrix_mulVec]
    simpa only [q, Matrix.cons_val_zero, Matrix.cons_val_one] using hrel t ht
  exact (exists_ne_zero_mulVec_eq_zero_iff_quatDDet_eq_zero _).mp ⟨q, hq_ne, hMq⟩

/-- Left linear dependence does not force `quatWronskian` to vanish: `x₁ = ![1, i]`,
`x₂ = ![j, -k]` are left linearly dependent solutions of `x' = 0 * x` with `W_{QDE} = 4 ≠ 0`. -/
theorem exists_leftLinearlyDependent_quatWronskian_ne_zero :
    ∃ x₁ x₂ : ℝ → (Fin 2 → ℍ[ℝ]),
      IsLinearQDESol 0 x₁ ∧ IsLinearQDESol 0 x₂ ∧
        AreLeftLinearlyDependentOn Set.univ x₁ x₂ ∧ ∀ t, quatWronskian x₁ x₂ t ≠ 0 := by
  let x₁ : ℝ → (Fin 2 → ℍ[ℝ]) := fun _ ↦ ![1, quatI]
  let x₂ : ℝ → (Fin 2 → ℍ[ℝ]) := fun _ ↦ ![quatJ, -quatK]
  have hx₁ : IsLinearQDESol 0 x₁ := fun t ↦ by simpa using hasDerivAt_const t (x₁ 0)
  have hx₂ : IsLinearQDESol 0 x₂ := fun t ↦ by simpa using hasDerivAt_const t (x₂ 0)
  have hldep : AreLeftLinearlyDependentOn Set.univ x₁ x₂ :=
    ⟨-quatJ, 1, Or.inr one_ne_zero, fun _ _ ↦ funext fun i ↦ by fin_cases i <;> simp [x₁, x₂]⟩
  refine ⟨x₁, x₂, hx₁, hx₂, hldep, fun t ↦ ?_⟩
  have hval : quatWronskian x₁ x₂ t = 4 := by
    rw [quatWronskian_apply, quatDDet_apply]
    have h1 : (quatJ * star (-quatK) * quatI * star (1 : ℍ[ℝ])).re = -1 := by simp
    have h2 : (1 * star quatI * (-quatK) * star quatJ).re = -1 := by simp
    simp only [x₁, x₂, colPairMatrix_apply_zero, colPairMatrix_apply_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, norm_one, norm_quatI, norm_quatJ, h1, h2]; norm_num
  rw [hval]; norm_num

/-- Trace of `A + Aᴴ` as a real scalar in `ℍ[ℝ]`. -/
theorem trace_add_conjTranspose_eq_coe_two_re_trace (A : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    (A + Aᴴ).trace = ((2 * A.trace.re : ℝ) : ℍ[ℝ]) := by
  ext
  · simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]; ring
  all_goals simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]

/-- Real part of `(A + Aᴴ).trace` equals `2 * A.trace.re`. -/
theorem re_trace_add_conjTranspose (A : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    (A + Aᴴ).trace.re = 2 * A.trace.re := by
  rw [trace_add_conjTranspose_eq_coe_two_re_trace, Quaternion.re_coe]

section QuatToComplexDeriv

open scoped Matrix.Norms.Operator

private lemma hasDerivWithinAt_det_colPairMatrix {A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    {I : Set ℝ} {x₁ x₂ : ℝ → (Fin 2 → ℍ[ℝ])} (hx₁ : IsLinearQDESolOn A I x₁)
    (hx₂ : IsLinearQDESolOn A I x₂) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun s ↦ (colPairMatrix (x₁ s) (x₂ s)).quatToComplex.det)
      ((A t).quatToComplex.trace * (colPairMatrix (x₁ t) (x₂ t)).quatToComplex.det) I t := by
  let L : ((Fin 2 → ℍ[ℝ]) × (Fin 2 → ℍ[ℝ])) →ₗ[ℝ]
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
    { toFun := fun p ↦ (colPairMatrix p.1 p.2).quatToComplex
      map_add' := fun p q ↦ by
        have hcol : colPairMatrix (p + q).1 (p + q).2 =
            colPairMatrix p.1 p.2 + colPairMatrix q.1 q.2 :=
          Matrix.ext fun i j ↦ by fin_cases j <;> simp
        rw [hcol, Matrix.quatToComplex_add]
      map_smul' := fun r p ↦ by
        have hcol : colPairMatrix (r • p).1 (r • p).2 = r • colPairMatrix p.1 p.2 :=
          Matrix.ext fun i j ↦ by fin_cases j <;> simp [Algebra.smul_def]
        rw [hcol, RingHom.id_apply, Matrix.quatToComplex_smul] }
  have hMC : HasDerivWithinAt (fun s ↦ (colPairMatrix (x₁ s) (x₂ s)).quatToComplex)
      ((A t).quatToComplex * (colPairMatrix (x₁ t) (x₂ t)).quatToComplex) I t := by
    have hcomp := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
      (HasDerivWithinAt.prodMk (hx₁ t ht) (hx₂ t ht))
    exact hcomp.congr_deriv (by
      change (colPairMatrix (A t *ᵥ x₁ t) (A t *ᵥ x₂ t)).quatToComplex = _
      rw [← mul_colPairMatrix, Matrix.quatToComplex_mul])
  exact Matrix.hasDerivWithinAt_det_of_mul_left (A := fun s ↦ (A s).quatToComplex) hMC

end QuatToComplexDeriv

/-- **Pointwise derivative of the quaternionic Wronskian**:
`W'_{QDE}(t) = tr(A(t) + A⁺(t)) W_{QDE}(t)` at every `t ∈ I`. -/
theorem hasDerivWithinAt_quatWronskian {A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} {I : Set ℝ}
    {x₁ x₂ : ℝ → (Fin 2 → ℍ[ℝ])} (hx₁ : IsLinearQDESolOn A I x₁)
    (hx₂ : IsLinearQDESolOn A I x₂) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (quatWronskian x₁ x₂)
      ((A t + (A t)ᴴ).trace.re * quatWronskian x₁ x₂ t) I t := by
  have hdet := hasDerivWithinAt_det_colPairMatrix hx₁ hx₂ ht
  have hdet' : HasDerivWithinAt (fun s ↦ (quatWronskian x₁ x₂ s : ℂ))
      (((A t + (A t)ᴴ).trace.re * quatWronskian x₁ x₂ t : ℝ) : ℂ) I t := by
    refine hdet.congr (fun s _ ↦ (det_quatToComplex_fin_two _).symm)
      (det_quatToComplex_fin_two _).symm |>.congr_deriv ?_
    rw [Matrix.trace_quatToComplex, det_quatToComplex_fin_two, re_trace_add_conjTranspose]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Quaternion.re_add]
    push_cast; rfl
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hdet').congr
    (fun s _ ↦ Complex.ofReal_re _) (Complex.ofReal_re _)

theorem hasDerivAt_quatWronskian {A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    {x₁ x₂ : ℝ → (Fin 2 → ℍ[ℝ])} (hx₁ : IsLinearQDESol A x₁) (hx₂ : IsLinearQDESol A x₂)
    (t : ℝ) :
    HasDerivAt (quatWronskian x₁ x₂)
      ((A t + (A t)ᴴ).trace.re * quatWronskian x₁ x₂ t) t := by
  rw [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_quatWronskian (hx₁.isLinearQDESolOn univ)
    (hx₂.isLinearQDESolOn univ) (mem_univ t)

private lemma continuousOn_re_trace_add_conjTranspose
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} {I : Set ℝ} (hA : ContinuousOn A I) :
    ContinuousOn (fun s ↦ (A s + (A s)ᴴ).trace.re) I := by
  have heq : (fun s ↦ (A s + (A s)ᴴ).trace.re) =
      fun s ↦ 2 * ((A s 0 0).re + (A s 1 1).re) := funext fun s ↦ by
    rw [re_trace_add_conjTranspose]; simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  rw [heq]
  have h00 : ContinuousOn (fun s ↦ (A s 0 0).re) I := Quaternion.continuous_re.comp_continuousOn
    ((continuous_apply 0).comp_continuousOn ((continuous_apply 0).comp_continuousOn hA))
  have h11 : ContinuousOn (fun s ↦ (A s 1 1).re) I := Quaternion.continuous_re.comp_continuousOn
    ((continuous_apply 1).comp_continuousOn ((continuous_apply 1).comp_continuousOn hA))
  exact continuousOn_const.mul (h00.add h11)

/-- **Quaternionic Liouville Formula**: on an order-connected interval `I ⊆ ℝ` where `A` is
continuous, `W_{QDE}(t) = exp (∫ s in t₀..t, tr(A(s) + A⁺(s))) * W_{QDE}(t₀)`. -/
theorem quatWronskian_eq_exp_integral_trace {I : Set ℝ} (hI : I.OrdConnected)
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hA : ContinuousOn A I)
    {x₁ x₂ : ℝ → (Fin 2 → ℍ[ℝ])} (hx₁ : IsLinearQDESolOn A I x₁)
    (hx₂ : IsLinearQDESolOn A I x₂) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    quatWronskian x₁ x₂ t =
      Real.exp (∫ s in t₀..t, (A s + (A s)ᴴ).trace.re) * quatWronskian x₁ x₂ t₀ := by
  have hderiv : ∀ s ∈ I, HasDerivWithinAt (quatWronskian x₁ x₂)
      ((A s + (A s)ᴴ).trace.re • quatWronskian x₁ x₂ s) I s := fun s hs ↦ by
    simpa only [smul_eq_mul] using hasDerivWithinAt_quatWronskian hx₁ hx₂ hs
  simpa only [smul_eq_mul] using TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul hI
    (continuousOn_re_trace_add_conjTranspose hA) hderiv ht₀ ht

theorem quatWronskian_eq_exp_integral_two_re_trace {I : Set ℝ} (hI : I.OrdConnected)
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hA : ContinuousOn A I)
    {x₁ x₂ : ℝ → (Fin 2 → ℍ[ℝ])} (hx₁ : IsLinearQDESolOn A I x₁)
    (hx₂ : IsLinearQDESolOn A I x₂) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    quatWronskian x₁ x₂ t =
      Real.exp (∫ s in t₀..t, 2 * (A s).trace.re) * quatWronskian x₁ x₂ t₀ := by
  rw [quatWronskian_eq_exp_integral_trace hI hA hx₁ hx₂ ht₀ ht]
  simp_rw [re_trace_add_conjTranspose]

/-- Vanishing dichotomy for `quatWronskian`: `W_{QDE}(t) = 0 ↔ W_{QDE}(t₀) = 0`. -/
theorem quatWronskian_eq_zero_iff {I : Set ℝ} (hI : I.OrdConnected)
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hA : ContinuousOn A I)
    {x₁ x₂ : ℝ → (Fin 2 → ℍ[ℝ])} (hx₁ : IsLinearQDESolOn A I x₁)
    (hx₂ : IsLinearQDESolOn A I x₂) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    quatWronskian x₁ x₂ t = 0 ↔ quatWronskian x₁ x₂ t₀ = 0 := by
  rw [quatWronskian_eq_exp_integral_trace hI hA hx₁ hx₂ ht₀ ht, mul_eq_zero]
  exact or_iff_right (Real.exp_ne_zero _)

theorem quatWronskian_ne_zero_iff {I : Set ℝ} (hI : I.OrdConnected)
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hA : ContinuousOn A I)
    {x₁ x₂ : ℝ → (Fin 2 → ℍ[ℝ])} (hx₁ : IsLinearQDESolOn A I x₁)
    (hx₂ : IsLinearQDESolOn A I x₂) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    quatWronskian x₁ x₂ t ≠ 0 ↔ quatWronskian x₁ x₂ t₀ ≠ 0 :=
  not_congr (quatWronskian_eq_zero_iff hI hA hx₁ hx₂ ht₀ ht)

private lemma isLinearQDESolOn_mono {n : Type*} [Fintype n]
    {A : ℝ → Matrix n n ℍ[ℝ]} {S I : Set ℝ} (hSI : S ⊆ I)
    {Ψ : ℝ → (n → ℍ[ℝ])} (hΨ : IsLinearQDESolOn A I Ψ) :
    IsLinearQDESolOn A S Ψ := by
  rw [isLinearQDESolOn_iff] at hΨ ⊢; exact fun t ht ↦ (hΨ t (hSI ht)).mono hSI

/-- If `quatWronskian x₁ x₂ t₀ = 0` at some `t₀ ∈ I` on an order-connected interval `I` where `A`
is continuous, then `x₁` and `x₂` are right linearly dependent on `I`. -/
theorem areRightLinearlyDependentOn_of_quatWronskian_eq_zero
    {I : Set ℝ} (hI : I.OrdConnected) {A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hA : ContinuousOn A I) {x₁ x₂ : ℝ → (Fin 2 → ℍ[ℝ])}
    (hx₁ : IsLinearQDESolOn A I x₁) (hx₂ : IsLinearQDESolOn A I x₂)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hW : quatWronskian x₁ x₂ t₀ = 0) :
    AreRightLinearlyDependentOn I x₁ x₂ := by
  obtain ⟨q, hq_ne, hMq⟩ :=
    (exists_ne_zero_mulVec_eq_zero_iff_quatDDet_eq_zero (colPairMatrix (x₁ t₀) (x₂ t₀))).mpr hW
  have hq_pair : q 0 ≠ 0 ∨ q 1 ≠ 0 := by
    by_contra hboth; rw [not_or, not_ne_iff, not_ne_iff] at hboth
    exact hq_ne (funext fun i ↦ by fin_cases i <;> [exact hboth.1; exact hboth.2])
  let y : ℝ → (Fin 2 → ℍ[ℝ]) := fun t i ↦ x₁ t i * q 0 + x₂ t i * q 1
  have hy_sol : IsLinearQDESolOn A I y :=
    (hx₁.mul_const_right (q 0)).add (hx₂.mul_const_right (q 1))
  have hy₀ : y t₀ = 0 := by simpa [y, colPairMatrix_mulVec] using hMq
  refine ⟨q 0, q 1, hq_pair, fun t ht ↦ ?_⟩
  have hsub : Icc (min t₀ t) (max t₀ t) ⊆ I := hI.uIcc_subset ht₀ ht
  exact (eqOn_of_isLinearQDESolOn_icc (a := min t₀ t) (b := max t₀ t)
    ⟨min_le_left t₀ t, le_max_left t₀ t⟩ (hA.mono hsub)
    (isLinearQDESolOn_mono hsub hy_sol) (isLinearQDESolOn_zero A _) (by simp [hy₀]))
    ⟨min_le_right t₀ t, le_max_right t₀ t⟩

/-- **Quaternionic Wronskian criterion**: on a nonempty order-connected interval `I` where `A` is
continuous, two solutions `x₁, x₂` are right linearly dependent on `I` iff `W_{QDE}(t₀) = 0` at
some `t₀ ∈ I`. -/
theorem areRightLinearlyDependentOn_iff_exists_quatWronskian_eq_zero
    {I : Set ℝ} (hI : I.OrdConnected) (hIne : I.Nonempty)
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hA : ContinuousOn A I)
    {x₁ x₂ : ℝ → (Fin 2 → ℍ[ℝ])} (hx₁ : IsLinearQDESolOn A I x₁)
    (hx₂ : IsLinearQDESolOn A I x₂) :
    AreRightLinearlyDependentOn I x₁ x₂ ↔ ∃ t₀ ∈ I, quatWronskian x₁ x₂ t₀ = 0 :=
  ⟨fun hdep ↦ let ⟨t₀, ht₀⟩ := hIne; ⟨t₀, ht₀,
     quatWronskian_eq_zero_of_areRightLinearlyDependentOn hdep ht₀⟩,
   fun ⟨_, ht₀, hW⟩ ↦ areRightLinearlyDependentOn_of_quatWronskian_eq_zero hI hA hx₁ hx₂ ht₀ hW⟩

theorem areRightLinearlyDependentOn_iff_forall_quatWronskian_eq_zero
    {I : Set ℝ} (hI : I.OrdConnected) (hIne : I.Nonempty)
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hA : ContinuousOn A I)
    {x₁ x₂ : ℝ → (Fin 2 → ℍ[ℝ])} (hx₁ : IsLinearQDESolOn A I x₁)
    (hx₂ : IsLinearQDESolOn A I x₂) :
    AreRightLinearlyDependentOn I x₁ x₂ ↔ ∀ t ∈ I, quatWronskian x₁ x₂ t = 0 := by
  rw [areRightLinearlyDependentOn_iff_exists_quatWronskian_eq_zero hI hIne hA hx₁ hx₂]
  exact ⟨fun ⟨t₀, ht₀, hW⟩ t ht ↦ (quatWronskian_eq_zero_iff hI hA hx₁ hx₂ ht₀ ht).mpr hW,
    fun hall ↦ let ⟨t₀, ht₀⟩ := hIne; ⟨t₀, ht₀, hall t₀ ht₀⟩⟩

theorem areRightLinearlyIndependentOn_iff_forall_quatWronskian_ne_zero
    {I : Set ℝ} (hI : I.OrdConnected) (hIne : I.Nonempty)
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hA : ContinuousOn A I)
    {x₁ x₂ : ℝ → (Fin 2 → ℍ[ℝ])} (hx₁ : IsLinearQDESolOn A I x₁)
    (hx₂ : IsLinearQDESolOn A I x₂) :
    AreRightLinearlyIndependentOn I x₁ x₂ ↔ ∀ t ∈ I, quatWronskian x₁ x₂ t ≠ 0 := by
  rw [← not_areRightLinearlyDependentOn_iff,
    areRightLinearlyDependentOn_iff_exists_quatWronskian_eq_zero hI hIne hA hx₁ hx₂]
  push Not; rfl

theorem areRightLinearlyIndependentOn_iff_exists_quatWronskian_ne_zero
    {I : Set ℝ} (hI : I.OrdConnected) (hIne : I.Nonempty)
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hA : ContinuousOn A I)
    {x₁ x₂ : ℝ → (Fin 2 → ℍ[ℝ])} (hx₁ : IsLinearQDESolOn A I x₁)
    (hx₂ : IsLinearQDESolOn A I x₂) :
    AreRightLinearlyIndependentOn I x₁ x₂ ↔ ∃ t₀ ∈ I, quatWronskian x₁ x₂ t₀ ≠ 0 := by
  rw [← not_areRightLinearlyDependentOn_iff,
    areRightLinearlyDependentOn_iff_forall_quatWronskian_eq_zero hI hIne hA hx₁ hx₂]
  push Not; rfl

/-! ### 4. Right Free Module Structure, 1D Remarks, and $\mathbb{C}$-Incompleteness -/

/-- Right superposition principle for ambient QDE solutions on `I`. -/
theorem IsLinearQDESolOn.rightLinearComb {n : Type*} [Fintype n]
    {A : ℝ → Matrix n n ℍ[ℝ]} {I : Set ℝ} {x₁ x₂ : ℝ → (n → ℍ[ℝ])}
    (hx₁ : IsLinearQDESolOn A I x₁) (hx₂ : IsLinearQDESolOn A I x₂) (q₁ q₂ : ℍ[ℝ]) :
    IsLinearQDESolOn A I (fun t i ↦ x₁ t i * q₁ + x₂ t i * q₂) :=
  (hx₁.mul_const_right q₁).add (hx₂.mul_const_right q₂)

/-- Right superposition principle for global QDE solutions on `ℝ`. -/
theorem IsLinearQDESol.rightLinearComb {n : Type*} [Fintype n]
    {A : ℝ → Matrix n n ℍ[ℝ]} {x₁ x₂ : ℝ → (n → ℍ[ℝ])}
    (hx₁ : IsLinearQDESol A x₁) (hx₂ : IsLinearQDESol A x₂) (q₁ q₂ : ℍ[ℝ]) :
    IsLinearQDESol A (fun t i ↦ x₁ t i * q₁ + x₂ t i * q₂) := by
  rw [← isLinearQDESolOn_univ_iff] at hx₁ hx₂ ⊢; exact hx₁.rightLinearComb hx₂ q₁ q₂

/-- Right superposition principle for interval-domain QDE solutions on `I`. -/
theorem IsIntervalLinearQDESol.rightLinearComb {n : Type*} [Fintype n]
    {A : ℝ → Matrix n n ℍ[ℝ]} {I : Set ℝ} {x₁ x₂ : I → (n → ℍ[ℝ])}
    (hx₁ : IsIntervalLinearQDESol A I x₁) (hx₂ : IsIntervalLinearQDESol A I x₂) (q₁ q₂ : ℍ[ℝ]) :
    IsIntervalLinearQDESol A I (MulOpposite.op q₁ • x₁ + MulOpposite.op q₂ • x₂) :=
  (hx₁.smul_op q₁).add (hx₂.smul_op q₂)

/-- The canonical right `ℍ[ℝ]`-submodule of interval solutions `Ψ : I → (Fin 2 → ℍ[ℝ])`. -/
def qdeSolutionSubmodule (A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (I : Set ℝ) :
    Submodule ℍ[ℝ]ᵐᵒᵖ (I → (Fin 2 → ℍ[ℝ])) where
  carrier := {Ψ | IsIntervalLinearQDESol A I Ψ}
  zero_mem' := isIntervalLinearQDESol_zero A I
  add_mem' h₁ h₂ := IsIntervalLinearQDESol.add h₁ h₂
  smul_mem' q Ψ hΨ := by
    rw [← MulOpposite.op_unop q]; exact IsIntervalLinearQDESol.smul_op hΨ (MulOpposite.unop q)

theorem qdeSolutionSubmodule_def (A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (I : Set ℝ) :
    (qdeSolutionSubmodule A I : Set (I → (Fin 2 → ℍ[ℝ]))) =
      {Ψ | IsIntervalLinearQDESol A I Ψ} := rfl
@[simp, grind =] theorem mem_qdeSolutionSubmodule_iff {A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    {I : Set ℝ} {Ψ : I → (Fin 2 → ℍ[ℝ])} :
    Ψ ∈ qdeSolutionSubmodule A I ↔ IsIntervalLinearQDESol A I Ψ := Iff.rfl

/-- Right `ℍ[ℝ]`-linear initial-value evaluation map at `t₀ ∈ I`. -/
def qdeSolutionSubmoduleEvalMap (A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) {I : Set ℝ}
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    qdeSolutionSubmodule A I →ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ]) where
  toFun Ψ := (Ψ : I → (Fin 2 → ℍ[ℝ])) ⟨t₀, ht₀⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem qdeSolutionSubmoduleEvalMap_apply
    (A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) {I : Set ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (Ψ : qdeSolutionSubmodule A I) :
    qdeSolutionSubmoduleEvalMap A ht₀ Ψ = (Ψ : I → (Fin 2 → ℍ[ℝ])) ⟨t₀, ht₀⟩ := rfl

/-- Explicit right `ℍ[ℝ]`-linear equivalence between `qdeSolutionSubmodule A (Set.Icc a b)` and
`Fin 2 → ℍ[ℝ]` via evaluation at `⟨t₀, ht₀⟩`. -/
noncomputable def qdeSolutionSubmoduleEquiv (A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ])
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hA : ContinuousOn A (Icc a b)) :
    qdeSolutionSubmodule A (Icc a b) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ]) where
  toLinearMap := qdeSolutionSubmoduleEvalMap A ht₀
  invFun ξ :=
    ⟨(existsUnique_intervalLinearQDESol_fin_two A ht₀ hA ξ).choose,
      (existsUnique_intervalLinearQDESol_fin_two A ht₀ hA ξ).choose_spec.1.1⟩
  left_inv Ψ := Subtype.ext (((existsUnique_intervalLinearQDESol_fin_two A ht₀ hA
      ((Ψ : Icc a b → (Fin 2 → ℍ[ℝ])) ⟨t₀, ht₀⟩)).choose_spec.2 Ψ ⟨Ψ.2, rfl⟩).symm)
  right_inv ξ := (existsUnique_intervalLinearQDESol_fin_two A ht₀ hA ξ).choose_spec.1.2

@[simp, grind =] theorem qdeSolutionSubmoduleEquiv_apply
    (A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hA : ContinuousOn A (Icc a b)) (Ψ : qdeSolutionSubmodule A (Icc a b)) :
    qdeSolutionSubmoduleEquiv A ht₀ hA Ψ = (Ψ : Icc a b → (Fin 2 → ℍ[ℝ])) ⟨t₀, ht₀⟩ := rfl

@[simp, grind =] theorem qdeSolutionSubmoduleEquiv_symm_init
    (A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hA : ContinuousOn A (Icc a b)) (ξ : Fin 2 → ℍ[ℝ]) :
    ((qdeSolutionSubmoduleEquiv A ht₀ hA).symm ξ : Icc a b → (Fin 2 → ℍ[ℝ])) ⟨t₀, ht₀⟩ = ξ :=
  (qdeSolutionSubmoduleEquiv A ht₀ hA).apply_symm_apply ξ

/-- Right `ℍ[ℝ]`-linear equivalence `(n → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (n → ℍ[ℝ]ᵐᵒᵖ)`. -/
def quatVecOpLinearEquiv (n : Type*) : (n → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (n → ℍ[ℝ]ᵐᵒᵖ) where
  toFun v i := MulOpposite.op (v i)
  map_add' _ _ := rfl
  map_smul' q v := funext fun _ ↦ by obtain ⟨r⟩ := q; rfl
  invFun w i := MulOpposite.unop (w i)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Explicit `Fin 2`-basis of `qdeSolutionSubmodule A (Set.Icc a b)` taking standard basis values
at `t₀ ∈ [a, b]`. -/
noncomputable def qdeSolutionBasis (A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ])
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hA : ContinuousOn A (Icc a b)) :
    Module.Basis (Fin 2) ℍ[ℝ]ᵐᵒᵖ (qdeSolutionSubmodule A (Icc a b)) :=
  (Pi.basisFun ℍ[ℝ]ᵐᵒᵖ (Fin 2)).map
    ((qdeSolutionSubmoduleEquiv A ht₀ hA).trans (quatVecOpLinearEquiv (Fin 2))).symm

@[simp, grind =] theorem qdeSolutionBasis_apply_init (A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ])
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hA : ContinuousOn A (Icc a b)) (j : Fin 2) :
    ((qdeSolutionBasis A ht₀ hA j : Icc a b → (Fin 2 → ℍ[ℝ])) ⟨t₀, ht₀⟩) =
      Pi.single j (1 : ℍ[ℝ]) := by
  funext i
  simp only [qdeSolutionBasis, Module.Basis.map_apply, LinearEquiv.symm_trans_apply,
    qdeSolutionSubmoduleEquiv_symm_init, Pi.basisFun_apply]
  change MulOpposite.unop (Pi.single (M := fun _ ↦ ℍ[ℝ]ᵐᵒᵖ) j 1 i) =
    Pi.single (M := fun _ ↦ ℍ[ℝ]) j 1 i
  simp only [Pi.single_apply]; split_ifs <;> rfl

/-- **Right free module structure**: `qdeSolutionSubmodule A (Set.Icc a b)` is a free right
`ℍ[ℝ]`-module for `a ≤ b` and continuous `A` on `[a, b]`. -/
theorem qdeSolutionSubmodule_free (A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ])
    {a b : ℝ} (hab : a ≤ b) (hA : ContinuousOn A (Icc a b)) :
    Module.Free ℍ[ℝ]ᵐᵒᵖ (qdeSolutionSubmodule A (Icc a b)) :=
  Module.Free.of_basis (qdeSolutionBasis A (left_mem_Icc.mpr hab) hA)

/-- **Rank `2` of the solution module**:
`Module.finrank ℍ[ℝ]ᵐᵒᵖ (qdeSolutionSubmodule A (Icc a b)) = 2`. -/
theorem finrank_qdeSolutionSubmodule (A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ])
    {a b : ℝ} (hab : a ≤ b) (hA : ContinuousOn A (Icc a b)) :
    Module.finrank ℍ[ℝ]ᵐᵒᵖ (qdeSolutionSubmodule A (Icc a b)) = 2 := by
  rw [Module.finrank_eq_card_basis (qdeSolutionBasis A (left_mem_Icc.mpr hab) hA),
    Fintype.card_fin]

/-- **General solution representation**: every solution `x` on a nonempty order-connected
interval `I` is a right linear combination of any two right linearly independent solutions
`x₁, x₂` on `I`. -/
theorem exists_eq_rightLinearComb_of_areRightLinearlyIndependentOn
    {I : Set ℝ} (hI : I.OrdConnected) (hIne : I.Nonempty)
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hA : ContinuousOn A I)
    {x₁ x₂ x : ℝ → (Fin 2 → ℍ[ℝ])} (hx₁ : IsLinearQDESolOn A I x₁)
    (hx₂ : IsLinearQDESolOn A I x₂) (hli : AreRightLinearlyIndependentOn I x₁ x₂)
    (hx : IsLinearQDESolOn A I x) :
    ∃ q₁ q₂ : ℍ[ℝ], ∀ t ∈ I, x t = fun i ↦ x₁ t i * q₁ + x₂ t i * q₂ := by
  obtain ⟨t₀, ht₀⟩ := hIne
  have hW : quatWronskian x₁ x₂ t₀ ≠ 0 :=
    (areRightLinearlyIndependentOn_iff_forall_quatWronskian_ne_zero hI ⟨t₀, ht₀⟩ hA hx₁ hx₂).mp
      hli t₀ ht₀
  have hunit : IsUnit (colPairMatrix (x₁ t₀) (x₂ t₀)) := (isUnit_iff_quatDDet_ne_zero _).mpr hW
  let Minv : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := ↑hunit.unit⁻¹
  let q : Fin 2 → ℍ[ℝ] := Minv *ᵥ x t₀
  have hMq : colPairMatrix (x₁ t₀) (x₂ t₀) *ᵥ q = x t₀ := by rw [Matrix.mulVec_mulVec]; simp [Minv]
  let y : ℝ → (Fin 2 → ℍ[ℝ]) := fun t i ↦ x₁ t i * q 0 + x₂ t i * q 1
  have hy_sol : IsLinearQDESolOn A I y := hx₁.rightLinearComb hx₂ (q 0) (q 1)
  have hy₀ : y t₀ = x t₀ := by simpa [y, colPairMatrix_mulVec] using hMq
  refine ⟨q 0, q 1, fun t ht ↦ ?_⟩
  have hsub : Icc (min t₀ t) (max t₀ t) ⊆ I := hI.uIcc_subset ht₀ ht
  exact (eqOn_of_isLinearQDESolOn_icc (a := min t₀ t) (b := max t₀ t)
    ⟨min_le_left t₀ t, le_max_left t₀ t⟩ (hA.mono hsub)
    (isLinearQDESolOn_mono hsub hx) (isLinearQDESolOn_mono hsub hy_sol) hy₀.symm)
    ⟨min_le_right t₀ t, le_max_right t₀ t⟩

theorem exists_eq_rightLinearComb_of_areRightLinearlyIndependentOn_icc
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} {a b : ℝ} (hab : a ≤ b)
    (hA : ContinuousOn A (Icc a b)) {x₁ x₂ x : Icc a b → (Fin 2 → ℍ[ℝ])}
    (hx₁ : IsIntervalLinearQDESol A (Icc a b) x₁)
    (hx₂ : IsIntervalLinearQDESol A (Icc a b) x₂)
    (hli : AreRightLinearlyIndependentOn (Icc a b) (extendOn x₁) (extendOn x₂))
    (hx : IsIntervalLinearQDESol A (Icc a b) x) :
    ∃ q₁ q₂ : ℍ[ℝ], x = MulOpposite.op q₁ • x₁ + MulOpposite.op q₂ • x₂ := by
  obtain ⟨q₁, q₂, hq⟩ := exists_eq_rightLinearComb_of_areRightLinearlyIndependentOn
    ordConnected_Icc ⟨a, left_mem_Icc.mpr hab⟩ hA hx₁ hx₂ hli hx
  refine ⟨q₁, q₂, funext fun ⟨t, ht⟩ ↦ funext fun i ↦ ?_⟩
  have hqt := congr_fun (hq t ht) i
  rwa [extendOn_of_mem x ht, extendOn_of_mem x₁ ht, extendOn_of_mem x₂ ht] at hqt

/-- Any two right linearly independent interval solutions `x₁, x₂` on `[a, b]` span
`qdeSolutionSubmodule A (Set.Icc a b)` over `ℍ[ℝ]ᵐᵒᵖ`. -/
theorem span_eq_top_of_areRightLinearlyIndependentOn_icc
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} {a b : ℝ} (hab : a ≤ b)
    (hA : ContinuousOn A (Icc a b)) {x₁ x₂ : Icc a b → (Fin 2 → ℍ[ℝ])}
    (hx₁ : IsIntervalLinearQDESol A (Icc a b) x₁)
    (hx₂ : IsIntervalLinearQDESol A (Icc a b) x₂)
    (hli : AreRightLinearlyIndependentOn (Icc a b) (extendOn x₁) (extendOn x₂)) :
    Submodule.span ℍ[ℝ]ᵐᵒᵖ
      ({(⟨x₁, hx₁⟩ : qdeSolutionSubmodule A (Icc a b)), ⟨x₂, hx₂⟩} :
        Set (qdeSolutionSubmodule A (Icc a b))) = ⊤ := by
  rw [eq_top_iff]; rintro ⟨x, hx⟩ _
  obtain ⟨q₁, q₂, hq⟩ :=
    exists_eq_rightLinearComb_of_areRightLinearlyIndependentOn_icc hab hA hx₁ hx₂ hli hx
  have hcomb : (⟨x, hx⟩ : qdeSolutionSubmodule A (Icc a b)) =
      MulOpposite.op q₁ • ⟨x₁, hx₁⟩ + MulOpposite.op q₂ • ⟨x₂, hx₂⟩ := Subtype.ext hq
  rw [hcomb]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- **Right closure of 1D QDE solutions**: `(x q)'(t) = a(t) (x(t) q)`. -/
theorem hasDerivAt_mul_const_right_1D {a x : ℝ → ℍ[ℝ]} {t : ℝ}
    (hx : HasDerivAt x (a t * x t) t) (q : ℍ[ℝ]) :
    HasDerivAt (fun s ↦ x s * q) (a t * (x t * q)) t := by
  simpa only [mul_assoc] using hx.mul_const q

/-- **Failure of left scalar multiplication on 1D QDEs**: `q * x` need not solve
`y'(t) = a(t) y(t)` when `x` does. -/
theorem exists_not_hasDerivAt_mul_const_left_1D :
    ∃ (a x : ℝ → ℍ[ℝ]) (q : ℍ[ℝ]) (t : ℝ),
      (∀ s, HasDerivAt x (a s * x s) s) ∧ ¬ HasDerivAt (fun s ↦ q * x s) (a t * (q * x t)) t := by
  let a : ℝ → ℍ[ℝ] := fun _ ↦ quatI
  let x : ℝ → ℍ[ℝ] := fun s ↦ NormedSpace.exp (s • quatI)
  refine ⟨a, x, quatJ, 0, fun s ↦ by simpa only [a, x] using hasDerivAt_exp_smul_const' quatI s,
    fun h ↦ ?_⟩
  have heq := ((hasDerivAt_exp_smul_const' (𝕂 := ℝ) quatI 0).const_mul quatJ).unique h
  simp only [x, zero_smul, NormedSpace.exp_zero, mul_one, a, quatJ_mul_quatI,
    quatI_mul_quatJ] at heq
  have hk := congrArg QuaternionAlgebra.imK heq
  simp only [Quaternion.imK_neg, quatK_imK] at hk; linarith

/-- **1D nonautonomous fundamental solution and spanning set**: for continuous `a : ℝ → ℍ[ℝ]`,
there is a unique fundamental solution `xBar` with `xBar t₀ = 1` of `x'(t) = a(t) x(t)`, it
never vanishes, and every solution `x` is uniquely `x(t) = xBar(t) * q` with `q = x(t₀)`. -/
theorem existsUnique_nonautonomous_1D_fundamental {a : ℝ → ℍ[ℝ]} (ha : Continuous a) (t₀ : ℝ) :
    ∃! xBar : ℝ → ℍ[ℝ],
      (∀ t, HasDerivAt xBar (a t * xBar t) t) ∧ xBar t₀ = 1 ∧
      (∀ t, xBar t ≠ 0) ∧
      ∀ x : ℝ → ℍ[ℝ], (∀ t, HasDerivAt x (a t * x t) t) →
        ∃! q : ℍ[ℝ], ∀ t, x t = xBar t * q := by
  let A : ℝ → Matrix (Fin 1) (Fin 1) ℍ[ℝ] := fun t ↦ Matrix.of fun _ _ ↦ a t
  have hA : Continuous A := continuous_matrix fun _ _ ↦ ha
  obtain ⟨Ψ, ⟨hΨ_sol, hΨ_init⟩, hΨ_uniq⟩ := existsUnique_linearQDESol A hA t₀ (fun _ ↦ 1)
  let xBar : ℝ → ℍ[ℝ] := fun t ↦ Ψ t 0
  have hxBar_sol : ∀ t, HasDerivAt xBar (a t * xBar t) t := fun t ↦ by
    simpa [A, xBar, Matrix.mulVec, dotProduct] using (hasDerivAt_pi.mp (hΨ_sol t)) 0
  have hxBar_init : xBar t₀ = 1 := congr_fun hΨ_init 0
  have hxBar_rep : ∀ x : ℝ → ℍ[ℝ], (∀ t, HasDerivAt x (a t * x t) t) →
      ∀ t, x t = xBar t * x t₀ := fun x hx t ↦ by
    let X₁ : ℝ → (Fin 1 → ℍ[ℝ]) := fun s _ ↦ x s
    let X₂ : ℝ → (Fin 1 → ℍ[ℝ]) := fun s _ ↦ xBar s * x t₀
    have hX₁ : IsLinearQDESol A X₁ := fun s ↦ hasDerivAt_pi.mpr fun _ ↦ by
      simpa [A, X₁, Matrix.mulVec, dotProduct] using hx s
    have hX₂ : IsLinearQDESol A X₂ := fun s ↦ hasDerivAt_pi.mpr fun _ ↦ by
      simpa [A, X₂, Matrix.mulVec, dotProduct] using
        hasDerivAt_mul_const_right_1D (hxBar_sol s) (x t₀)
    have hEq := (existsUnique_linearQDESol A hA t₀ (fun _ ↦ x t₀)).unique
      ⟨hX₁, funext fun _ ↦ rfl⟩ ⟨hX₂, funext fun _ ↦ by simp [X₂, hxBar_init]⟩
    exact congr_fun (congr_fun hEq t) 0
  have hxBar_ne : ∀ t, xBar t ≠ 0 := fun t ht ↦ by
    obtain ⟨Φ, ⟨hΦ_sol, hΦ_init⟩, _⟩ := existsUnique_linearQDESol A hA t (fun _ ↦ 1)
    have hφ_sol : ∀ s, HasDerivAt (fun u ↦ Φ u 0) (a s * Φ s 0) s := fun s ↦ by
      simpa [A, Matrix.mulVec, dotProduct] using (hasDerivAt_pi.mp (hΦ_sol s)) 0
    have h1 := hxBar_rep (fun u ↦ Φ u 0) hφ_sol t
    rw [ht, zero_mul] at h1
    exact one_ne_zero ((congr_fun hΦ_init 0).symm.trans h1)
  refine ⟨xBar, ⟨hxBar_sol, hxBar_init, hxBar_ne, fun x hx ↦ ⟨x t₀, hxBar_rep x hx,
    fun q hq ↦ by simpa [hxBar_init] using (hq t₀).symm⟩⟩, ?_⟩
  rintro y ⟨hy_sol, hy_init, _, _⟩
  let Y : ℝ → (Fin 1 → ℍ[ℝ]) := fun t _ ↦ y t
  have hY : IsLinearQDESol A Y := fun s ↦ hasDerivAt_pi.mpr fun _ ↦ by
    simpa [A, Y, Matrix.mulVec, dotProduct] using hy_sol s
  have hEq := hΨ_uniq Y ⟨hY, funext fun _ ↦ hy_init⟩
  exact funext fun t ↦ congr_fun (congr_fun hEq t) 0

/-- The canonical right `ℍ[ℝ]`-submodule of global solutions `x : ℝ → ℍ[ℝ]` to the 1D
nonautonomous linear QDE `x'(t) = a(t) x(t)`. -/
def qdeSolutionSubmodule1D (a : ℝ → ℍ[ℝ]) : Submodule ℍ[ℝ]ᵐᵒᵖ (ℝ → ℍ[ℝ]) where
  carrier := {x | ∀ t, HasDerivAt x (a t * x t) t}
  zero_mem' t := by
    change HasDerivAt (fun _ : ℝ ↦ (0 : ℍ[ℝ])) (a t * 0) t
    rw [mul_zero]; exact hasDerivAt_const t (0 : ℍ[ℝ])
  add_mem' hx hy t := by simpa only [Pi.add_apply, mul_add] using (hx t).add (hy t)
  smul_mem' q x hx t := by
    change HasDerivAt (fun s ↦ x s * MulOpposite.unop q)
      (a t * (x t * MulOpposite.unop q)) t
    exact hasDerivAt_mul_const_right_1D (hx t) (MulOpposite.unop q)

@[simp, grind =] theorem mem_qdeSolutionSubmodule1D_iff {a x : ℝ → ℍ[ℝ]} :
    x ∈ qdeSolutionSubmodule1D a ↔ ∀ t, HasDerivAt x (a t * x t) t := Iff.rfl

/-- Right `ℍ[ℝ]`-linear evaluation equivalence `qdeSolutionSubmodule1D a ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] ℍ[ℝ]ᵐᵒᵖ`
via initial value `x t₀` for continuous `a : ℝ → ℍ[ℝ]`. -/
noncomputable def qdeSolutionSubmodule1DEquiv {a : ℝ → ℍ[ℝ]} (ha : Continuous a) (t₀ : ℝ) :
    qdeSolutionSubmodule1D a ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] ℍ[ℝ]ᵐᵒᵖ where
  toFun x := MulOpposite.op ((x : ℝ → ℍ[ℝ]) t₀)
  map_add' _ _ := rfl
  map_smul' q x := by
    obtain ⟨r⟩ := q
    change MulOpposite.op ((x : ℝ → ℍ[ℝ]) t₀ * r) = MulOpposite.op r * MulOpposite.op (x.1 t₀)
    rfl
  invFun q :=
    let xBar := (existsUnique_nonautonomous_1D_fundamental ha t₀).choose
    let hspec := (existsUnique_nonautonomous_1D_fundamental ha t₀).choose_spec.1
    ⟨fun t ↦ xBar t * MulOpposite.unop q, fun t ↦ hasDerivAt_mul_const_right_1D (hspec.1 t) _⟩
  left_inv x := by
    let hspec := (existsUnique_nonautonomous_1D_fundamental ha t₀).choose_spec.1
    obtain ⟨q, hq, huniq⟩ := hspec.2.2.2 x.1 x.2
    have hq' : (x : ℝ → ℍ[ℝ]) t₀ = q := by
      simpa only [hspec.2.1, one_mul] using hq t₀
    exact Subtype.ext (funext fun t ↦ by dsimp only; rw [MulOpposite.unop_op, hq', hq t])
  right_inv q := by
    let hspec := (existsUnique_nonautonomous_1D_fundamental ha t₀).choose_spec.1
    simp [hspec.2.1]

/-- Explicit 1-element basis of `qdeSolutionSubmodule1D a` given by the fundamental solution with
`x(0) = 1`. -/
noncomputable def qdeSolutionBasis1D {a : ℝ → ℍ[ℝ]} (ha : Continuous a) :
    Module.Basis (Fin 1) ℍ[ℝ]ᵐᵒᵖ (qdeSolutionSubmodule1D a) :=
  (Pi.basisFun ℍ[ℝ]ᵐᵒᵖ (Fin 1)).map
    ((qdeSolutionSubmodule1DEquiv ha 0).trans
      (LinearEquiv.funUnique (Fin 1) ℍ[ℝ]ᵐᵒᵖ ℍ[ℝ]ᵐᵒᵖ).symm).symm

/-- For continuous `a : ℝ → ℍ[ℝ]`, `qdeSolutionSubmodule1D a` is a free right `ℍ[ℝ]`-module. -/
theorem qdeSolutionSubmodule1D_free {a : ℝ → ℍ[ℝ]} (ha : Continuous a) :
    Module.Free ℍ[ℝ]ᵐᵒᵖ (qdeSolutionSubmodule1D a) :=
  Module.Free.of_basis (qdeSolutionBasis1D ha)

/-- For continuous `a : ℝ → ℍ[ℝ]`, the right `ℍ[ℝ]`-module `qdeSolutionSubmodule1D a` has rank `1`.
-/
theorem finrank_qdeSolutionSubmodule1D {a : ℝ → ℍ[ℝ]} (ha : Continuous a) :
    Module.finrank ℍ[ℝ]ᵐᵒᵖ (qdeSolutionSubmodule1D a) = 1 := by
  rw [Module.finrank_eq_card_basis (qdeSolutionBasis1D ha), Fintype.card_fin]

/-- **1D autonomous fundamental solution**: `t ↦ exp (t • a) * q` solves `x' = a x`. -/
theorem hasDerivAt_exp_smul_mul_1D (a q : ℍ[ℝ]) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • a) * q)
      (a * (NormedSpace.exp (t • a) * q)) t := by
  simpa only [mul_assoc] using (hasDerivAt_exp_smul_const' (𝕂 := ℝ) a t).mul_const q

/-- Uniqueness for the 1D autonomous QDE `x'(t) = a * x(t)`. -/
theorem eq_exp_smul_mul_of_hasDerivAt_1D {a : ℍ[ℝ]} {x : ℝ → ℍ[ℝ]}
    (hx : ∀ t, HasDerivAt x (a * x t) t) (t : ℝ) :
    x t = NormedSpace.exp (t • a) * x 0 := by
  let A : ℝ → Matrix (Fin 1) (Fin 1) ℍ[ℝ] := fun _ ↦ Matrix.of fun _ _ ↦ a
  let X₁ : ℝ → (Fin 1 → ℍ[ℝ]) := fun s _ ↦ x s
  let X₂ : ℝ → (Fin 1 → ℍ[ℝ]) := fun s _ ↦ NormedSpace.exp (s • a) * x 0
  have hX₁ : IsLinearQDESolOn A (Icc (min 0 t) (max 0 t)) X₁ := fun s _ ↦ by
    rw [hasDerivWithinAt_quatVec_iff]
    exact fun _ ↦ by simpa [A, X₁, Matrix.mulVec, dotProduct] using (hx s).hasDerivWithinAt
  have hX₂ : IsLinearQDESolOn A (Icc (min 0 t) (max 0 t)) X₂ := fun s _ ↦ by
    rw [hasDerivWithinAt_quatVec_iff]
    exact fun _ ↦ by
      simpa [A, X₂, Matrix.mulVec, dotProduct] using
        (hasDerivAt_exp_smul_mul_1D a (x 0) s).hasDerivWithinAt
  exact congr_fun (eqOn_of_isLinearQDESolOn_icc (a := min 0 t) (b := max 0 t)
    ⟨min_le_left 0 t, le_max_left 0 t⟩ continuousOn_const hX₁ hX₂
    (funext fun _ ↦ by simp [X₁, X₂]) ⟨min_le_right 0 t, le_max_right 0 t⟩) 0

/-- Coefficient matrix `diag(i, j)` for the $\mathbb{C}$-incompleteness counterexample. -/
def complexIncompleteCoeff : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.diagonal ![quatI, quatJ]
theorem complexIncompleteCoeff_def :
    complexIncompleteCoeff = Matrix.diagonal ![quatI, quatJ] := rfl
@[simp, grind =] theorem complexIncompleteCoeff_apply (r c : Fin 2) :
    complexIncompleteCoeff r c = if r = c then if r = 0 then quatI else quatJ else 0 := by
  fin_cases r <;> fin_cases c <;> simp [complexIncompleteCoeff_def]

/-- First fundamental solution `x₁(t) = (exp(i t), 0)ᵀ` of `x' = diag(i, j) x`. -/
noncomputable def complexIncompleteSol₁ (t : ℝ) : Fin 2 → ℍ[ℝ] := ![NormedSpace.exp (t • quatI), 0]
theorem complexIncompleteSol₁_def (t : ℝ) :
    complexIncompleteSol₁ t = ![NormedSpace.exp (t • quatI), 0] := rfl
@[simp, grind =] theorem complexIncompleteSol₁_apply_zero (t : ℝ) :
    complexIncompleteSol₁ t 0 = NormedSpace.exp (t • quatI) := rfl
@[simp, grind =] theorem complexIncompleteSol₁_apply_one (t : ℝ) :
    complexIncompleteSol₁ t 1 = 0 := rfl

/-- Second fundamental solution `x₂(t) = (0, exp(j t))ᵀ` of `x' = diag(i, j) x`. -/
noncomputable def complexIncompleteSol₂ (t : ℝ) : Fin 2 → ℍ[ℝ] := ![0, NormedSpace.exp (t • quatJ)]
theorem complexIncompleteSol₂_def (t : ℝ) :
    complexIncompleteSol₂ t = ![0, NormedSpace.exp (t • quatJ)] := rfl
@[simp, grind =] theorem complexIncompleteSol₂_apply_zero (t : ℝ) :
    complexIncompleteSol₂ t 0 = 0 := rfl
@[simp, grind =] theorem complexIncompleteSol₂_apply_one (t : ℝ) :
    complexIncompleteSol₂ t 1 = NormedSpace.exp (t • quatJ) := rfl

/-- Third solution `x(t) = (exp(i t) k, 0)ᵀ` witnessing $\mathbb{C}$-incompleteness. -/
noncomputable def complexIncompleteExtraSol (t : ℝ) : Fin 2 → ℍ[ℝ] :=
  ![NormedSpace.exp (t • quatI) * quatK, 0]
theorem complexIncompleteExtraSol_def (t : ℝ) :
    complexIncompleteExtraSol t = ![NormedSpace.exp (t • quatI) * quatK, 0] := rfl
@[simp, grind =] theorem complexIncompleteExtraSol_apply_zero (t : ℝ) :
    complexIncompleteExtraSol t 0 = NormedSpace.exp (t • quatI) * quatK := rfl
@[simp, grind =] theorem complexIncompleteExtraSol_apply_one (t : ℝ) :
    complexIncompleteExtraSol t 1 = 0 := rfl

theorem isLinearQDESol_complexIncompleteSol₁ :
    IsLinearQDESol (fun _ ↦ complexIncompleteCoeff) complexIncompleteSol₁ := fun t ↦ by
  rw [hasDerivAt_quatVec_fin_two_iff]
  have hmul0 : (complexIncompleteCoeff *ᵥ complexIncompleteSol₁ t) 0 =
      quatI * NormedSpace.exp (t • quatI) := by simp [Matrix.mulVec, dotProduct]
  have hmul1 : (complexIncompleteCoeff *ᵥ complexIncompleteSol₁ t) 1 = 0 := by
    simp [Matrix.mulVec, dotProduct]
  rw [hmul0, hmul1]
  exact ⟨by simpa only [complexIncompleteSol₁_apply_zero] using
      hasDerivAt_exp_smul_const' (𝕂 := ℝ) quatI t,
    by simpa only [complexIncompleteSol₁_apply_one] using hasDerivAt_const t (0 : ℍ[ℝ])⟩

theorem isLinearQDESol_complexIncompleteSol₂ :
    IsLinearQDESol (fun _ ↦ complexIncompleteCoeff) complexIncompleteSol₂ := fun t ↦ by
  rw [hasDerivAt_quatVec_fin_two_iff]
  have hmul0 : (complexIncompleteCoeff *ᵥ complexIncompleteSol₂ t) 0 = 0 := by
    simp [Matrix.mulVec, dotProduct]
  have hmul1 : (complexIncompleteCoeff *ᵥ complexIncompleteSol₂ t) 1 =
      quatJ * NormedSpace.exp (t • quatJ) := by simp [Matrix.mulVec, dotProduct]
  rw [hmul0, hmul1]
  exact ⟨by simpa only [complexIncompleteSol₂_apply_zero] using hasDerivAt_const t (0 : ℍ[ℝ]),
    by simpa only [complexIncompleteSol₂_apply_one] using
      hasDerivAt_exp_smul_const' (𝕂 := ℝ) quatJ t⟩

theorem isLinearQDESol_complexIncompleteExtraSol :
    IsLinearQDESol (fun _ ↦ complexIncompleteCoeff) complexIncompleteExtraSol := by
  rw [← isLinearQDESolOn_univ_iff]
  have h1 := (isLinearQDESol_complexIncompleteSol₁.isLinearQDESolOn univ).mul_const_right quatK
  have heq : (fun s i ↦ complexIncompleteSol₁ s i * quatK) = complexIncompleteExtraSol := by
    funext s i; fin_cases i <;> simp [complexIncompleteSol₁, complexIncompleteExtraSol]
  rwa [heq] at h1

theorem areRightLinearlyIndependentOn_complexIncompleteSols :
    AreRightLinearlyIndependentOn Set.univ complexIncompleteSol₁ complexIncompleteSol₂ := by
  rw [areRightLinearlyIndependentOn_iff]; intro q₁ q₂ h
  have hc0 := congr_fun (h 0 (mem_univ 0)) 0
  have hc1 := congr_fun (h 0 (mem_univ 0)) 1
  simp only [complexIncompleteSol₁_apply_zero, complexIncompleteSol₂_apply_zero,
    complexIncompleteSol₁_apply_one, complexIncompleteSol₂_apply_one, zero_smul,
    NormedSpace.exp_zero, one_mul, zero_mul, add_zero, zero_add, Pi.zero_apply] at hc0 hc1
  exact ⟨hc0, hc1⟩

/-- **$\mathbb{C}$-incompleteness counterexample (right $\mathbb{C}$-span)**:
`complexIncompleteExtraSol` is not a right `ℂ`-linear combination of `complexIncompleteSol₁` and
`complexIncompleteSol₂`. -/
theorem not_exists_complex_rightLinearComb_complexIncompleteExtraSol :
    ¬ ∃ c₁ c₂ : ℂ, ∀ t : ℝ,
      complexIncompleteExtraSol t =
        fun i ↦ complexIncompleteSol₁ t i * (c₁ : ℍ[ℝ]) +
          complexIncompleteSol₂ t i * (c₂ : ℍ[ℝ]) := by
  rintro ⟨c₁, c₂, hc⟩
  have h0 := congr_fun (hc 0) 0
  simp only [complexIncompleteExtraSol_apply_zero, complexIncompleteSol₁_apply_zero,
    complexIncompleteSol₂_apply_zero, zero_smul, NormedSpace.exp_zero, one_mul, zero_mul,
    add_zero] at h0
  have hk := congrArg QuaternionAlgebra.imK h0
  simp only [quatK_imK, Quaternion.imK_coeComplex] at hk; norm_num at hk

/-- **$\mathbb{C}$-incompleteness counterexample (left $\mathbb{C}$-span)**:
`complexIncompleteExtraSol` is not a left `ℂ`-linear combination of `complexIncompleteSol₁` and
`complexIncompleteSol₂`. -/
theorem not_exists_complex_leftLinearComb_complexIncompleteExtraSol :
    ¬ ∃ c₁ c₂ : ℂ, ∀ t : ℝ,
      complexIncompleteExtraSol t =
        fun i ↦ (c₁ : ℍ[ℝ]) * complexIncompleteSol₁ t i +
          (c₂ : ℍ[ℝ]) * complexIncompleteSol₂ t i := by
  rintro ⟨c₁, c₂, hc⟩
  have h0 := congr_fun (hc 0) 0
  simp only [complexIncompleteExtraSol_apply_zero, complexIncompleteSol₁_apply_zero,
    complexIncompleteSol₂_apply_zero, zero_smul, NormedSpace.exp_zero, one_mul, mul_one,
    mul_zero, add_zero] at h0
  have hk := congrArg QuaternionAlgebra.imK h0
  simp only [quatK_imK, Quaternion.imK_coeComplex] at hk; norm_num at hk

end Papers.arxiv_1510_02224
