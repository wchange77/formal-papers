module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orizon P. Ferreira, Max V. Lemes, Leandro
   F. Prudente, "On the inexact scaled gradient projection method", arXiv:2106.04786,
   https://arxiv.org/abs/2106.04786. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04786.Algorithm

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.Normed
import PaperLib.Optimization.Conic.SemidefiniteCone

/-!
# Numerical Experiments Problem Formulations and Spectral Stepsize Rules

Formalization of the matrix optimization test problems, feasible sets, safeguarded
Barzilai–Borwein spectral stepsizes, and entrywise stopping criterion in Section 6 (`Sec:NumExp`)
of O. P. Ferreira, M. V. Lemes, and L. F. Prudente, *"On the inexact scaled gradient projection
method"* (`arXiv:2106.04786v1`), under standard Lean axioms:

- **Matrix objective function (Eq. (42), `expObjFun`)**: smooth least-squares plus
  Rosenbrock-type matrix objective
  $$f(X) = \frac{1}{2} \|AX - B\|_F^2 +
    \sum_{i=1}^{n-1} \left[c (X_{i+1,i+1} - X_{i,i}^2)^2 + (1 - X_{i,i})^2\right],$$
  certified differentiable on $\mathbb{R}^{n \times n}$ with continuous Fréchet derivative.
- **Problem I feasible set (`sddPlusRowSet`, `sddPlusSet`, `problemISet`)**: the symmetric
  diagonally dominant cone $SDD^+ = \bigcap_{i=1}^n SDD^+_i$ (certified positive semidefinite via
  `posSemidef_of_mem_sddPlusSet`) intersected with entrywise matrix box bounds
  $\{X : L \le X \le U\}$, proved closed, convex, and compact.
- **Problem II feasible set (`unitTraceSpectrahedron`)**: the unit-trace spectrahedron
  $\{X \in \mathbb{S}^n_+ : \mathrm{tr}(X) = 1\}$, proved closed, convex, compact, and nonempty
  for $n \ge 1$.
- **Safeguarded spectral SPG stepsizes and stopping test (`spectralInitialAlpha`,
  `spectralBBAlpha`, `entryMaxStop`)**: safeguarded initial step scaling $\alpha_0$, safeguarded
  Barzilai–Borwein spectral step scaling $\alpha_k$ (`SGPMNonMon4Junho2021.tex:917–923`), and
  entrywise maximum-norm stopping predicate $\max_{i,j} |X_{i,j} - W_{i,j}| \le \varepsilon$.

## Main declarations

- `Papers.arxiv_2106_04786.expObjFun`,
  `Papers.arxiv_2106_04786.differentiable_expObjFun`,
  `Papers.arxiv_2106_04786.continuous_fderiv_expObjFun`.
- `Papers.arxiv_2106_04786.sddPlusRowSet`, `Papers.arxiv_2106_04786.sddPlusSet`,
  `Papers.arxiv_2106_04786.sddPlusSet_eq_iInter`,
  `Papers.arxiv_2106_04786.posSemidef_of_mem_sddPlusSet`,
  `Papers.arxiv_2106_04786.problemISet`,
  `Papers.arxiv_2106_04786.isClosed_problemISet`,
  `Papers.arxiv_2106_04786.convex_problemISet`,
  `Papers.arxiv_2106_04786.isCompact_problemISet`.
- `Papers.arxiv_2106_04786.unitTraceSpectrahedron`,
  `Papers.arxiv_2106_04786.isClosed_unitTraceSpectrahedron`,
  `Papers.arxiv_2106_04786.convex_unitTraceSpectrahedron`,
  `Papers.arxiv_2106_04786.isCompact_unitTraceSpectrahedron`,
  `Papers.arxiv_2106_04786.unitTraceSpectrahedron_nonempty`.
- `Papers.arxiv_2106_04786.spectralInitialAlpha`,
  `Papers.arxiv_2106_04786.spectralInitialAlpha_bounds`,
  `Papers.arxiv_2106_04786.spectralInitialAlpha_pos`,
  `Papers.arxiv_2106_04786.spectralBBAlpha`,
  `Papers.arxiv_2106_04786.spectralBBAlpha_bounds`,
  `Papers.arxiv_2106_04786.spectralBBAlpha_pos`,
  `Papers.arxiv_2106_04786.entryMaxStop`,
  `Papers.arxiv_2106_04786.entryMaxStop_iff`,
  `Papers.arxiv_2106_04786.entryMaxStop_zero_iff`.

## Source correspondence

- `SGPMNonMon4Junho2021.tex` (`arXiv:2106.04786v1`), Section 6:
  - Eq. (42) (`SGPMNonMon4Junho2021.tex:859–864`): `expObjFun`, `differentiable_expObjFun`,
    `continuous_fderiv_expObjFun`.
  - Problem I (lines 873–906): `sddPlusRowSet`, `sddPlusSet`, `sddPlusSet_eq_iInter`,
    `posSemidef_of_mem_sddPlusSet`, `problemISet`, `isClosed_problemISet`, `convex_problemISet`,
    `isCompact_problemISet`.
  - Problem II (lines 886–900): `unitTraceSpectrahedron`, `isClosed_unitTraceSpectrahedron`,
    `convex_unitTraceSpectrahedron`, `isCompact_unitTraceSpectrahedron`,
    `unitTraceSpectrahedron_nonempty`.
  - Safeguarded spectral SPG stepsizes (`SGPMNonMon4Junho2021.tex:917–923`): `spectralInitialAlpha`,
    `spectralInitialAlpha_bounds`, `spectralInitialAlpha_pos`, `spectralBBAlpha`,
    `spectralBBAlpha_of_pos`, `spectralBBAlpha_of_nonpos`, `spectralBBAlpha_bounds`,
    `spectralBBAlpha_pos`.
  - Stopping criterion (lines 927–929): `entryMaxStop`, `entryMaxStop_iff`,
    `entryMaxStop_zero_iff`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2106_04786

/-! ### 1. Matrix Least-Squares and Rosenbrock Objective -/

section Objective

open scoped Matrix.Norms.Frobenius

/-- Smooth matrix objective combining a Frobenius-norm least-squares residual
$\frac{1}{2}\|AX - B\|_F^2$ with a diagonal Rosenbrock-type penalty
$\sum_{i=1}^{n-1} [c (X_{i+1,i+1} - X_{i,i}^2)^2 + (1 - X_{i,i})^2]$. -/
@[nolint defsWithUnderscore]
noncomputable def expObjFun {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) (c : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖A * X - B‖ ^ 2 +
    ∑ i : Fin (n - 1),
      let i0 : Fin n := ⟨i.1, by omega⟩
      let i1 : Fin n := ⟨i.1 + 1, by omega⟩
      c * (X i1 i1 - X i0 i0 ^ 2) ^ 2 + (1 - X i0 i0) ^ 2

/-- Unapplied definitional formula for `expObjFun`. -/
theorem expObjFun_def {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) :
    expObjFun A B c = fun X ↦
      (1 / 2 : ℝ) * ‖A * X - B‖ ^ 2 +
        ∑ i : Fin (n - 1),
          let i0 : Fin n := ⟨i.1, by omega⟩
          let i1 : Fin n := ⟨i.1 + 1, by omega⟩
          c * (X i1 i1 - X i0 i0 ^ 2) ^ 2 + (1 - X i0 i0) ^ 2 := by rfl

/-- Pointwise evaluation formula for `expObjFun`. -/
@[simp, grind =]
theorem expObjFun_apply {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) (c : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    expObjFun A B c X =
      (1 / 2 : ℝ) * ‖A * X - B‖ ^ 2 +
        ∑ i : Fin (n - 1),
          let i0 : Fin n := ⟨i.1, by omega⟩
          let i1 : Fin n := ⟨i.1 + 1, by omega⟩
          c * (X i1 i1 - X i0 i0 ^ 2) ^ 2 + (1 - X i0 i0) ^ 2 := by rfl

private lemma contDiff_matrix_mul_const {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun X : Matrix (Fin n) (Fin k) ℝ ↦ A * X) := by
  let L : Matrix (Fin n) (Fin k) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin k) ℝ :=
    { toFun := fun X ↦ A * X
      map_add' := fun X Y ↦ Matrix.mul_add A X Y
      map_smul' := fun r X ↦ Matrix.mul_smul A r X }
  exact L.toContinuousLinearMap.contDiff

private lemma contDiff_expObjFun {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (expObjFun A B c) := by
  have heq : expObjFun A B c = fun X ↦
      (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin n, ((A * X - B) i j) ^ 2) +
        ∑ i : Fin (n - 1),
          (c * (X ⟨i.1 + 1, by omega⟩ ⟨i.1 + 1, by omega⟩ -
              X ⟨i.1, by omega⟩ ⟨i.1, by omega⟩ ^ 2) ^ 2 +
            (1 - X ⟨i.1, by omega⟩ ⟨i.1, by omega⟩) ^ 2) := by
    funext X
    rw [expObjFun_apply]
    congr 1
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, Real.rpow_two]
  rw [heq]
  have hmul : ContDiff ℝ (⊤ : ℕ∞) (fun X : Matrix (Fin n) (Fin n) ℝ ↦ A * X - B) :=
    (contDiff_matrix_mul_const A).sub contDiff_const
  have hentry : ∀ {p q : ℕ} (r : Fin p) (s : Fin q), ContDiff ℝ (⊤ : ℕ∞)
      (fun X : Matrix (Fin p) (Fin q) ℝ ↦ X r s) := fun {p q} r s ↦ by
    let L : Matrix (Fin p) (Fin q) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun X ↦ X r s
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact L.toContinuousLinearMap.contDiff
  refine (contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_)).add
    (ContDiff.sum fun i _ ↦ ?_)
  · have hij : ContDiff ℝ (⊤ : ℕ∞) (fun X : Matrix (Fin n) (Fin n) ℝ ↦ (A * X - B) i j) :=
      (hentry (p := m) (q := n) i j).comp hmul
    exact hij.pow 2
  · have h0 := hentry (p := n) (q := n) ⟨i.1, by omega⟩ ⟨i.1, by omega⟩
    have h1 := hentry (p := n) (q := n) ⟨i.1 + 1, by omega⟩ ⟨i.1 + 1, by omega⟩
    exact (contDiff_const.mul ((h1.sub (h0.pow 2)).pow 2)).add ((contDiff_const.sub h0).pow 2)

/-- `expObjFun A B c` is smooth ($C^\infty$), hence differentiable everywhere on
`Matrix (Fin n) (Fin n) ℝ` equipped with the Frobenius norm. -/
theorem differentiable_expObjFun {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) :
    Differentiable ℝ (expObjFun A B c) :=
  (contDiff_expObjFun A B c).differentiable (by simp)

/-- The Fréchet derivative `fderiv ℝ (expObjFun A B c)` is continuous on
`Matrix (Fin n) (Fin n) ℝ` equipped with the Frobenius norm. -/
theorem continuous_fderiv_expObjFun {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) :
    Continuous (fderiv ℝ (expObjFun A B c)) :=
  (contDiff_expObjFun A B c).continuous_fderiv (by simp)

end Objective

/-! ### 2. Symmetric Diagonally Dominant Cone and Box-Constrained Feasible Set -/

section ProblemI

/-- Single-row symmetric diagonally dominant cone slice
$\{X \in \mathbb{R}^{n \times n} : X = X^\top,\ X_{i,i} \ge \sum_{j \neq i} |X_{i,j}|\}$. -/
@[nolint defsWithUnderscore]
def sddPlusRowSet (n : ℕ) (i : Fin n) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | X.IsSymm ∧ ∑ j ∈ Finset.univ.erase i, |X i j| ≤ X i i}

/-- Definitional equality for `sddPlusRowSet`. -/
theorem sddPlusRowSet_def (n : ℕ) (i : Fin n) :
    sddPlusRowSet n i = {X | X.IsSymm ∧ ∑ j ∈ Finset.univ.erase i, |X i j| ≤ X i i} := by rfl

/-- Membership characterization for `sddPlusRowSet`. -/
@[grind =]
theorem mem_sddPlusRowSet_iff {n : ℕ} {i : Fin n} {X : Matrix (Fin n) (Fin n) ℝ} :
    X ∈ sddPlusRowSet n i ↔ X.IsSymm ∧ ∑ j ∈ Finset.univ.erase i, |X i j| ≤ X i i :=
  by rfl

/-- Cone of symmetric diagonally dominant real matrices with nonnegative diagonal
$\{X \in \mathbb{R}^{n \times n} : X = X^\top,\
\forall i,\, X_{i,i} \ge \sum_{j \neq i} |X_{i,j}|\}$. -/
@[nolint defsWithUnderscore]
def sddPlusSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | X.IsSymm ∧ ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, |X i j| ≤ X i i}

/-- Definitional equality for `sddPlusSet`. -/
theorem sddPlusSet_def (n : ℕ) :
    sddPlusSet n =
      {X | X.IsSymm ∧ ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, |X i j| ≤ X i i} := by rfl

/-- Membership characterization for `sddPlusSet`. -/
@[grind =]
theorem mem_sddPlusSet_iff {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} :
    X ∈ sddPlusSet n ↔ X.IsSymm ∧ ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, |X i j| ≤ X i i :=
  by rfl

/-- Decomposition of `sddPlusSet n` as the intersection of row slices `sddPlusRowSet n i`
for nonempty index sets. -/
theorem sddPlusSet_eq_iInter (n : ℕ) [NeZero n] :
    sddPlusSet n = ⋂ i : Fin n, sddPlusRowSet n i := by
  ext X
  simp only [mem_sddPlusSet_iff, Set.mem_iInter, mem_sddPlusRowSet_iff]
  exact ⟨fun ⟨hsym, h⟩ i ↦ ⟨hsym, h i⟩, fun h ↦ ⟨(h 0).1, fun i ↦ (h i).2⟩⟩

/-- Each row slice `sddPlusRowSet n i` is closed in `Matrix (Fin n) (Fin n) ℝ`. -/
theorem isClosed_sddPlusRowSet (n : ℕ) (i : Fin n) : IsClosed (sddPlusRowSet n i) := by
  have heq : sddPlusRowSet n i =
      {X : Matrix (Fin n) (Fin n) ℝ | Xᵀ = X} ∩
        {X : Matrix (Fin n) (Fin n) ℝ | ∑ j ∈ Finset.univ.erase i, |X i j| ≤ X i i} := rfl
  rw [heq]
  refine (isClosed_eq
    (continuous_id : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ ↦ X)).matrix_transpose
    continuous_id).inter ?_
  have hcont_lhs : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ ↦
      ∑ j ∈ Finset.univ.erase i, |X i j|) :=
    continuous_finsetSum _ fun j _ ↦
      continuous_abs.comp ((continuous_apply j).comp (continuous_apply i))
  have hcont_rhs : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ ↦ X i i) :=
    (continuous_apply i).comp (continuous_apply i)
  exact isClosed_le hcont_lhs hcont_rhs

/-- Each row slice `sddPlusRowSet n i` is convex over `ℝ`. -/
theorem convex_sddPlusRowSet (n : ℕ) (i : Fin n) : Convex ℝ (sddPlusRowSet n i) := by
  intro X hX Y hY a b ha hb _
  refine ⟨?_, ?_⟩
  · simp only [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, hX.1.eq, hY.1.eq]
  · calc ∑ j ∈ Finset.univ.erase i, |(a • X + b • Y) i j|
        = ∑ j ∈ Finset.univ.erase i, |a * X i j + b * Y i j| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      _ ≤ ∑ j ∈ Finset.univ.erase i, (a * |X i j| + b * |Y i j|) := by
          refine Finset.sum_le_sum fun j _ ↦ (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ = a * ∑ j ∈ Finset.univ.erase i, |X i j| +
            b * ∑ j ∈ Finset.univ.erase i, |Y i j| := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ a * X i i + b * Y i i :=
          add_le_add (mul_le_mul_of_nonneg_left hX.2 ha) (mul_le_mul_of_nonneg_left hY.2 hb)
      _ = (a • X + b • Y) i i := by
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

/-- The symmetric diagonally dominant cone `sddPlusSet n` is closed. -/
theorem isClosed_sddPlusSet (n : ℕ) : IsClosed (sddPlusSet n) := by
  cases n with
  | zero =>
    have huniv : sddPlusSet 0 = Set.univ := by
      ext X
      simp only [mem_sddPlusSet_iff, Set.mem_univ, iff_true]
      exact ⟨by ext i; exact Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    rw [huniv]
    exact isClosed_univ
  | succ m =>
    rw [sddPlusSet_eq_iInter]
    exact isClosed_iInter fun i ↦ isClosed_sddPlusRowSet (m + 1) i

/-- The symmetric diagonally dominant cone `sddPlusSet n` is convex over `ℝ`. -/
theorem convex_sddPlusSet (n : ℕ) : Convex ℝ (sddPlusSet n) := by
  cases n with
  | zero =>
    have huniv : sddPlusSet 0 = Set.univ := by
      ext X
      simp only [mem_sddPlusSet_iff, Set.mem_univ, iff_true]
      exact ⟨by ext i; exact Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    rw [huniv]
    exact convex_univ
  | succ m =>
    rw [sddPlusSet_eq_iInter]
    exact convex_iInter fun i ↦ convex_sddPlusRowSet (m + 1) i

private lemma offDiag_sum_swap_of_isSymm {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsSymm) (x : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |X i j| * x j ^ 2) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |X i j| * x i ^ 2 := by
  have hfilter : ∀ f : Fin n → Fin n → ℝ,
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f i j) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2), f p.1 p.2 := fun f ↦ by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if i ≠ j then f i j else 0)
      (Finset.mem_univ i)]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    have heq : ∑ j ∈ Finset.univ.erase i, (if i ≠ j then f i j else 0) =
        ∑ j ∈ Finset.univ.erase i, f i j :=
      Finset.sum_congr rfl fun j hj ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (not_not.mp h).symm (Finset.ne_of_mem_erase hj)
    rw [heq, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  rw [hfilter, hfilter]
  let s := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)
  exact (Finset.sum_bij (s := s) (t := s) (fun p _ ↦ (p.2, p.1))
    (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.symm⟩)
    (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (fun q hq ↦ ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hq).2.symm⟩, rfl⟩)
    (fun p _ ↦ by
      have hsym : X p.1 p.2 = X p.2 p.1 := by
        change X p.1 p.2 = Xᵀ p.1 p.2
        rw [hX.eq]
      dsimp only
      rw [hsym])).symm

/-- Every matrix in `sddPlusSet n` is symmetric positive semidefinite. -/
theorem posSemidef_of_mem_sddPlusSet {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X ∈ sddPlusSet n) : X.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr hX.1, fun x ↦ ?_⟩
  simp only [star_trivial]
  have hsum_bd : 0 ≤ ∑ i : Fin n, X i i * x i ^ 2 -
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |X i j| * |x i * x j| := by
    have hdiag : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, |X i j| * x i ^ 2 ≤ X i i * x i ^ 2 :=
      fun i ↦ by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hX.2 i) (sq_nonneg _)
    have hcomb : ∀ i j : Fin n,
        |X i j| * |x i * x j| ≤ (1 / 2 : ℝ) * |X i j| * (x i ^ 2 + x j ^ 2) := fun i j ↦ by
      rw [abs_mul]
      have hsq : 2 * (|x i| * |x j|) ≤ x i ^ 2 + x j ^ 2 := by
        nlinarith [sq_abs (x i), sq_abs (x j), sq_nonneg (|x i| - |x j|)]
      have h1 := mul_le_mul_of_nonneg_left hsq (abs_nonneg (X i j))
      linarith
    have hsum2 : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |X i j| * |x i * x j| ≤
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |X i j| * x i ^ 2 := by
      calc ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |X i j| * |x i * x j|
          ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
              (1 / 2 : ℝ) * |X i j| * (x i ^ 2 + x j ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hcomb i j
        _ = (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |X i j| * x i ^ 2 +
              (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |X i j| * x j ^ 2 := by
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
        _ = ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |X i j| * x i ^ 2 := by
            rw [offDiag_sum_swap_of_isSymm hX.1 x]
            ring
    have hdiag_sum : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |X i j| * x i ^ 2 ≤
        ∑ i : Fin n, X i i * x i ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ hdiag i
    linarith
  have hquad : ∑ i : Fin n, X i i * x i ^ 2 -
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |X i j| * |x i * x j| ≤
      x ⬝ᵥ X *ᵥ x := by
    have hdot : x ⬝ᵥ X *ᵥ x = ∑ i : Fin n, (X i i * x i ^ 2 +
        ∑ j ∈ Finset.univ.erase i, X i j * (x i * x j)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdot, Finset.sum_add_distrib]
    have hoff : -∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |X i j| * |x i * x j| ≤
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, X i j * (x i * x j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← abs_mul]
      exact neg_abs_le (X i j * (x i * x j))
    linarith
  exact hsum_bd.trans hquad

/-- Box-constrained symmetric diagonally dominant feasible set
$SDD^+ \cap \{X \in \mathbb{R}^{n \times n} : \forall i, j,\, L_{i,j} \le X_{i,j} \le U_{i,j}\}$.
-/
@[nolint defsWithUnderscore]
def problemISet {n : ℕ} (L U : Matrix (Fin n) (Fin n) ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  sddPlusSet n ∩ {X | ∀ i j, L i j ≤ X i j ∧ X i j ≤ U i j}

/-- Definitional equality for `problemISet`. -/
theorem problemISet_def {n : ℕ} (L U : Matrix (Fin n) (Fin n) ℝ) :
    problemISet L U = sddPlusSet n ∩ {X | ∀ i j, L i j ≤ X i j ∧ X i j ≤ U i j} := by rfl

/-- Membership characterization for `problemISet`. -/
@[grind =]
theorem mem_problemISet_iff {n : ℕ} {L U X : Matrix (Fin n) (Fin n) ℝ} :
    X ∈ problemISet L U ↔ X ∈ sddPlusSet n ∧ ∀ i j, L i j ≤ X i j ∧ X i j ≤ U i j :=
  by rfl

/-- The box-constrained symmetric diagonally dominant set `problemISet L U` is closed. -/
theorem isClosed_problemISet {n : ℕ} (L U : Matrix (Fin n) (Fin n) ℝ) :
    IsClosed (problemISet L U) := by
  refine (isClosed_sddPlusSet n).inter ?_
  have hbox : {X : Matrix (Fin n) (Fin n) ℝ | ∀ i j, L i j ≤ X i j ∧ X i j ≤ U i j} =
      ⋂ p : Fin n × Fin n, {X | L p.1 p.2 ≤ X p.1 p.2 ∧ X p.1 p.2 ≤ U p.1 p.2} := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Prod.forall]
  rw [hbox]
  refine isClosed_iInter fun p ↦ ?_
  have hcont : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ ↦ X p.1 p.2) :=
    (continuous_apply p.2).comp (continuous_apply p.1)
  exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)

/-- The box-constrained symmetric diagonally dominant set `problemISet L U` is convex over `ℝ`. -/
theorem convex_problemISet {n : ℕ} (L U : Matrix (Fin n) (Fin n) ℝ) :
    Convex ℝ (problemISet L U) := by
  refine (convex_sddPlusSet n).inter ?_
  intro X hX Y hY a b ha hb hab i j
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  have hXij := hX i j
  have hYij := hY i j
  have hL : L i j = a * L i j + b * L i j := by
    rw [← add_mul, hab, one_mul]
  have hU : U i j = a * U i j + b * U i j := by
    rw [← add_mul, hab, one_mul]
  exact ⟨by nlinarith, by nlinarith⟩

/-- The box-constrained symmetric diagonally dominant set `problemISet L U` is compact. -/
theorem isCompact_problemISet {n : ℕ} (L U : Matrix (Fin n) (Fin n) ℝ) :
    IsCompact (problemISet L U) := by
  have hbox : IsCompact
      (Set.pi Set.univ fun i : Fin n ↦ Set.pi Set.univ fun j : Fin n ↦
        Set.Icc (L i j) (U i j)) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_problemISet L U) fun X hX i _ j _ ↦ ?_
  exact hX.2 i j

end ProblemI

/-! ### 3. Unit-Trace Spectrahedron Feasible Set -/

section ProblemII

/-- Unit-trace spectrahedron
$\{X \in \mathbb{R}^{n \times n} : X \succeq 0,\ \mathrm{tr}(X) = 1\}$. -/
@[nolint defsWithUnderscore]
def unitTraceSpectrahedron (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | X.PosSemidef ∧ X.trace = 1}

/-- Definitional equality for `unitTraceSpectrahedron`. -/
theorem unitTraceSpectrahedron_def (n : ℕ) :
    unitTraceSpectrahedron n = {X | X.PosSemidef ∧ X.trace = 1} := by rfl

/-- Membership characterization for `unitTraceSpectrahedron`. -/
@[grind =]
theorem mem_unitTraceSpectrahedron_iff {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} :
    X ∈ unitTraceSpectrahedron n ↔ X.PosSemidef ∧ X.trace = 1 :=
  by rfl

/-- The unit-trace spectrahedron `unitTraceSpectrahedron n` is closed. -/
theorem isClosed_unitTraceSpectrahedron (n : ℕ) : IsClosed (unitTraceSpectrahedron n) := by
  have heq : unitTraceSpectrahedron n =
      {X : Matrix (Fin n) (Fin n) ℝ | X.PosSemidef} ∩
        {X : Matrix (Fin n) (Fin n) ℝ | X.trace = 1} := rfl
  rw [heq]
  refine (isClosed_setOfPred_posSemidef (n := Fin n) (R := ℝ)).inter ?_
  have htr : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ ↦ X.trace) :=
    continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp (continuous_apply i)
  exact isClosed_eq htr continuous_const

/-- The unit-trace spectrahedron `unitTraceSpectrahedron n` is convex over `ℝ`. -/
theorem convex_unitTraceSpectrahedron (n : ℕ) : Convex ℝ (unitTraceSpectrahedron n) := by
  intro X hX Y hY a b ha hb hab
  refine ⟨(hX.1.smul ha).add (hY.1.smul hb), ?_⟩
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hX.2, hY.2, smul_eq_mul,
    smul_eq_mul]
  linarith

private lemma twoPoint_quadForm_eq_of_isSymm {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsSymm) {i j : Fin n} (hij : i ≠ j) (a b : ℝ) :
    (Pi.single i a + Pi.single j b) ⬝ᵥ X *ᵥ (Pi.single i a + Pi.single j b) =
      X i i * a ^ 2 + 2 * a * b * X i j + X j j * b ^ 2 := by
  have hsym : X j i = X i j := by
    change Xᵀ i j = X i j
    rw [hX.eq]
  have hrow : ∀ r : Fin n,
      ∑ c : Fin n, X r c * ((if c = i then a else 0) + (if c = j then b else 0)) =
        X r i * a + X r j * b := fun r ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
    have h0 : ∑ c ∈ (Finset.univ.erase i).erase j, X r c *
        ((if c = i then a else 0) + (if c = j then b else 0)) = 0 :=
      Finset.sum_eq_zero fun c hc ↦ by
        have hcj := (Finset.mem_erase.mp hc).1
        have hci := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
        simp [hci, hcj]
    simp [hij, Ne.symm hij, h0]
  simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.single_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) _
      (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
  have h0 : ∑ r ∈ (Finset.univ.erase i).erase j,
      ((if r = i then a else 0) + (if r = j then b else 0)) *
        ∑ c : Fin n, X r c * ((if c = i then a else 0) + (if c = j then b else 0)) = 0 :=
    Finset.sum_eq_zero fun r hr ↦ by
      have hrj := (Finset.mem_erase.mp hr).1
      have hri := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      simp [hri, hrj]
  simp only [h0, add_zero, hij, ↓reduceIte, Ne.symm hij, zero_add, hrow i, hrow j, hsym]
  ring

private lemma sq_apply_le_mul_diag_of_posSemidef {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) (i j : Fin n) :
    X i j ^ 2 ≤ X i i * X j j := by
  by_cases hij : i = j
  · subst hij; exact le_of_eq (sq (X i i))
  · have hsym : X.IsSymm := Matrix.isHermitian_iff_isSymm.mp hX.isHermitian
    have hquad_ab : ∀ a b : ℝ, 0 ≤ X i i * a ^ 2 + 2 * a * b * X i j + X j j * b ^ 2 :=
      fun a b ↦ by
        have h := hX.dotProduct_mulVec_nonneg (Pi.single i a + Pi.single j b)
        simp only [star_trivial] at h
        rwa [twoPoint_quadForm_eq_of_isSymm hsym hij a b] at h
    rcases eq_or_lt_of_le (hX.diag_nonneg (i := j)) with hj0 | hjpos
    · rw [← hj0, mul_zero]
      by_contra hlt
      have hne : X i j ≠ 0 := fun h0 ↦ by simp [h0] at hlt
      have hw := hquad_ab 1 (-(X i i + 1) / (2 * X i j))
      rw [← hj0] at hw
      have hcalc : X i i * 1 ^ 2 + 2 * 1 * (-(X i i + 1) / (2 * X i j)) * X i j +
          0 * (-(X i i + 1) / (2 * X i j)) ^ 2 = -1 := by
        field_simp [hne]
        ring
      linarith
    · have hv := hquad_ab (X j j) (-X i j)
      have hfac : X i i * X j j ^ 2 + 2 * X j j * (-X i j) * X i j + X j j * (-X i j) ^ 2 =
          X j j * (X i i * X j j - X i j ^ 2) := by ring
      rw [hfac] at hv
      linarith [nonneg_of_mul_nonneg_right hv hjpos]

/-- The unit-trace spectrahedron `unitTraceSpectrahedron n` is compact. -/
theorem isCompact_unitTraceSpectrahedron (n : ℕ) : IsCompact (unitTraceSpectrahedron n) := by
  have hbox : IsCompact ((Set.Icc (-1 : ℝ) 1).matrix : Set (Matrix (Fin n) (Fin n) ℝ)) :=
    isCompact_Icc.matrix
  refine hbox.of_isClosed_subset (isClosed_unitTraceSpectrahedron n) fun X hX i j ↦ ?_
  rw [Set.mem_Icc]
  have hdiag_le : ∀ k : Fin n, 0 ≤ X k k ∧ X k k ≤ 1 := fun k ↦ by
    have hnn := hX.1.diag_nonneg (i := k)
    have hsum : X k k ≤ ∑ r : Fin n, X r r :=
      Finset.single_le_sum (fun r _ ↦ hX.1.diag_nonneg (i := r)) (Finset.mem_univ k)
    exact ⟨hnn, hsum.trans_eq hX.2⟩
  have h2x2 := sq_apply_le_mul_diag_of_posSemidef hX.1 i j
  have hsq_le : X i j ^ 2 ≤ 1 := by
    nlinarith [(hdiag_le i).1, (hdiag_le i).2, (hdiag_le j).1, (hdiag_le j).2]
  exact abs_le.mp ((sq_le_one_iff_abs_le_one (X i j)).mp hsq_le)

/-- For every `n ≥ 1`, `unitTraceSpectrahedron n` is nonempty (witnessed by `(1 / n) • 1`). -/
theorem unitTraceSpectrahedron_nonempty (n : ℕ) [NeZero n] :
    (unitTraceSpectrahedron n).Nonempty := by
  refine ⟨((1 : ℝ) / n) • (1 : Matrix (Fin n) (Fin n) ℝ), ?_, ?_⟩
  · exact Matrix.PosSemidef.one.smul (div_nonneg zero_le_one (Nat.cast_nonneg n))
  · rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    field_simp [hn]

end ProblemII

/-! ### 4. Safeguarded Spectral Barzilai–Borwein Stepsizes and Stopping Criterion -/

section SpectralSPG

/-- Safeguarded initial spectral step scaling
$\alpha_0 = \min(\alpha_{\max}, \max(\alpha_{\min}, 1 / \|g_0\|))$. -/
@[nolint defsWithUnderscore]
noncomputable def spectralInitialAlpha {E : Type*} [NormedAddCommGroup E]
    (p : InexProjSGPParameters) (grad0 : E) : ℝ :=
  min p.alphaMax (max p.alphaMin (1 / ‖grad0‖))

/-- Unapplied definitional formula for `spectralInitialAlpha`. -/
theorem spectralInitialAlpha_def {E : Type*} [NormedAddCommGroup E]
    (p : InexProjSGPParameters) :
    spectralInitialAlpha (E := E) p =
      fun grad0 ↦ min p.alphaMax (max p.alphaMin (1 / ‖grad0‖)) := by rfl

/-- Pointwise evaluation formula for `spectralInitialAlpha`. -/
@[simp, grind =]
theorem spectralInitialAlpha_apply {E : Type*} [NormedAddCommGroup E]
    (p : InexProjSGPParameters) (grad0 : E) :
    spectralInitialAlpha p grad0 = min p.alphaMax (max p.alphaMin (1 / ‖grad0‖)) := by rfl

/-- When `p.alphaMin ≤ p.alphaMax`, `spectralInitialAlpha p grad0` lies in
`[p.alphaMin, p.alphaMax]`. -/
theorem spectralInitialAlpha_bounds {E : Type*} [NormedAddCommGroup E]
    {p : InexProjSGPParameters} (h : p.alphaMin ≤ p.alphaMax) (grad0 : E) :
    p.alphaMin ≤ spectralInitialAlpha p grad0 ∧
      spectralInitialAlpha p grad0 ≤ p.alphaMax := by
  rw [spectralInitialAlpha_apply]
  exact ⟨le_min h (le_max_left _ _), min_le_left _ _⟩

/-- Under admissible algorithmic parameters, `spectralInitialAlpha p grad0` is strictly
positive. -/
theorem spectralInitialAlpha_pos {E : Type*} [NormedAddCommGroup E]
    {p : InexProjSGPParameters} (hp : p.IsAdmissible) (grad0 : E) :
    0 < spectralInitialAlpha p grad0 :=
  hp.alphaMin_pos.trans_le (spectralInitialAlpha_bounds hp.alphaMin_le_alphaMax grad0).1

/-- Safeguarded Barzilai–Borwein spectral step scaling:
$\min(\alpha_{\max}, \max(\alpha_{\min}, \langle s, s \rangle / \langle s, y \rangle))$ when
$\langle s, y \rangle > 0$, and $\alpha_{\max}$ otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def spectralBBAlpha {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : InexProjSGPParameters) (s y : E) : ℝ :=
  if 0 < ⟪s, y⟫_ℝ then min p.alphaMax (max p.alphaMin (⟪s, s⟫_ℝ / ⟪s, y⟫_ℝ))
  else p.alphaMax

/-- Definitional formula for `spectralBBAlpha`. -/
theorem spectralBBAlpha_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : InexProjSGPParameters) (s y : E) :
    spectralBBAlpha p s y =
      if 0 < ⟪s, y⟫_ℝ then min p.alphaMax (max p.alphaMin (⟪s, s⟫_ℝ / ⟪s, y⟫_ℝ))
      else p.alphaMax := by rfl

/-- Evaluation of `spectralBBAlpha` under positive secant curvature `0 < ⟪s, y⟫_ℝ`. -/
@[simp]
theorem spectralBBAlpha_of_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : InexProjSGPParameters) {s y : E} (h : 0 < ⟪s, y⟫_ℝ) :
    spectralBBAlpha p s y = min p.alphaMax (max p.alphaMin (⟪s, s⟫_ℝ / ⟪s, y⟫_ℝ)) := by
  rw [spectralBBAlpha_def p s y, ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot]

/-- Evaluation of `spectralBBAlpha` under nonpositive secant curvature `⟪s, y⟫_ℝ ≤ 0`. -/
@[simp]
theorem spectralBBAlpha_of_nonpos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : InexProjSGPParameters) {s y : E} (h : ⟪s, y⟫_ℝ ≤ 0) :
    spectralBBAlpha p s y = p.alphaMax := by
  rw [spectralBBAlpha_def p s y, ite_eq_right_iff.mpr fun hpos ↦ absurd hpos (not_lt.mpr h)]

/-- When `p.alphaMin ≤ p.alphaMax`, `spectralBBAlpha p s y` lies in `[p.alphaMin, p.alphaMax]`. -/
theorem spectralBBAlpha_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : InexProjSGPParameters} (h : p.alphaMin ≤ p.alphaMax) (s y : E) :
    p.alphaMin ≤ spectralBBAlpha p s y ∧ spectralBBAlpha p s y ≤ p.alphaMax := by
  rw [spectralBBAlpha_def]
  split_ifs
  · exact ⟨le_min h (le_max_left _ _), min_le_left _ _⟩
  · exact ⟨h, le_rfl⟩

/-- Under admissible algorithmic parameters, `spectralBBAlpha p s y` is strictly positive. -/
theorem spectralBBAlpha_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : InexProjSGPParameters} (hp : p.IsAdmissible) (s y : E) :
    0 < spectralBBAlpha p s y :=
  hp.alphaMin_pos.trans_le (spectralBBAlpha_bounds hp.alphaMin_le_alphaMax s y).1

/-- Entrywise maximum-norm stopping predicate $\max_{i,j} |X_{i,j} - W_{i,j}| \le \mathrm{tol}$,
expressed via the canonical elementwise supremum norm on `Matrix (Fin m) (Fin n) ℝ`. -/
@[nolint defsWithUnderscore]
def entryMaxStop {m n : ℕ} (tol : ℝ) (X W : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  open scoped Matrix.Norms.Elementwise in ‖X - W‖ ≤ tol

/-- Definitional equality for `entryMaxStop` in terms of the elementwise matrix norm. -/
theorem entryMaxStop_def {m n : ℕ} (tol : ℝ) (X W : Matrix (Fin m) (Fin n) ℝ) :
    entryMaxStop tol X W = (open scoped Matrix.Norms.Elementwise in ‖X - W‖ ≤ tol) := by rfl

/-- For nonnegative tolerance `0 ≤ tol`, `entryMaxStop tol X W` holds if and only if every
entry difference satisfies `|X i j - W i j| ≤ tol`. -/
@[grind =]
theorem entryMaxStop_iff {m n : ℕ} {tol : ℝ} (htol : 0 ≤ tol)
    {X W : Matrix (Fin m) (Fin n) ℝ} :
    entryMaxStop tol X W ↔ ∀ i j, |X i j - W i j| ≤ tol := by
  open scoped Matrix.Norms.Elementwise in
  simpa only [entryMaxStop_def, Matrix.sub_apply, Real.norm_eq_abs] using
    (Matrix.norm_le_iff (α := ℝ) htol (A := X - W))

/-- At zero tolerance, `entryMaxStop 0 X W` holds if and only if `X = W`. -/
theorem entryMaxStop_zero_iff {m n : ℕ} {X W : Matrix (Fin m) (Fin n) ℝ} :
    entryMaxStop 0 X W ↔ X = W := by
  open scoped Matrix.Norms.Elementwise in
  rw [entryMaxStop_def, norm_le_zero_iff, sub_eq_zero]

end SpectralSPG

end Papers.arxiv_2106_04786
