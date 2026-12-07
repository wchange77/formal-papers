module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Akkerman, Julien Ferry, Théo Guyard,
   Thibaut Vidal, "PACE: Prune-And-Compress Ensemble Models", arXiv:2605.06278 (v1),
   https://arxiv.org/abs/2605.06278v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Papers.arxiv_2605_06278.Framework

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Column Generation, Dual Pricing, and Improving Learner Detection

Inequality-form LP column generation and outer-loop learner pricing from Section 3 and Appendix B
of Fabian Akkerman, Julien Ferry, Théo Guyard, and Thibaut Vidal, *PACE: Prune-And-Compress
Ensemble Models* (`arXiv:2605.06278v1`).

## Main declarations

- `Papers.arxiv_2605_06278.restrictedMatrix`, `Papers.arxiv_2605_06278.restrictedCost`,
  `Papers.arxiv_2605_06278.extendColumnVec`,
  `Papers.arxiv_2605_06278.columnGeneration_master_optimal_to_extended`,
  `Papers.arxiv_2605_06278.exists_strict_column_improvement_iff_forall_dualOpt`.
- `Papers.arxiv_2605_06278.ActiveConstraint`, `Papers.arxiv_2605_06278.ensembleLPMatrix`,
  `Papers.arxiv_2605_06278.weightsOfLP`, `Papers.arxiv_2605_06278.lpVecOfWeights`,
  `Papers.arxiv_2605_06278.exists_l1RelaxationOptimal_and_dualOptimal_of_feasible`.
- `Papers.arxiv_2605_06278.pricingMarginScore`, `Papers.arxiv_2605_06278.learnerReducedCost`,
  `Papers.arxiv_2605_06278.minReducedCost`,
  `Papers.arxiv_2605_06278.pricing_stopping_of_reducedCost_nonneg`,
  `Papers.arxiv_2605_06278.mem_improvingLearnerSet_iff_forall_dualOpt`,
  `Papers.arxiv_2605_06278.pricing_minimizer_mem_improvingLearnerSet_of_unique_dualOpt`,
  `Papers.arxiv_2605_06278.binaryTargetScore`,
  `Papers.arxiv_2605_06278.pricingMarginScore_bool_eq_of_sum_eq`,
  `Papers.arxiv_2605_06278.pricingMarginScore_bool_eq`,
  `Papers.arxiv_2605_06278.columnGeneration_outer_steps_le_card_sub`.

## Source correspondence

- `sections/supp-cg.tex`: `restrictedMatrix`, `restrictedCost`,
  `extendColumnVec`, `dualSlack_nonneg_of_mem`, `dualSlack_eq_zero_of_pos`,
  `columnGeneration_master_optimal_to_extended`,
  `exists_strict_column_improvement_iff_forall_dualOpt`.
- `sections/outerloop.tex` & `sections/supp-cg.tex`: `ActiveConstraint`, `ensembleLPMatrix`,
  `weightsOfLP`,
  `lpVecOfWeights`, `exists_l1RelaxationOptimal_and_dualOptimal_of_feasible`, `learnerReducedCost`,
  `learnerReducedCost_eq_double_sum`, `pricingMarginScore`, `minReducedCost`,
  `pricing_stopping_of_reducedCost_nonneg`, `pricing_stopping_of_minReducedCost_nonneg`,
  `mem_improvingLearnerSet_iff_forall_dualOpt`,
  `pricing_minimizer_mem_improvingLearnerSet_of_unique_dualOpt`, `binaryTargetScore`,
  `pricingMarginScore_bool_eq_of_sum_eq`, `pricingMarginScore_bool_eq`,
  `columnGeneration_outer_steps_le_card_sub`.

## Formalization Notes

Statement notes for `arXiv:2605.06278v1` (see `README.md#formalization-notes` §2):
- `\label{prob:lp-dual}`: `A_I^\top v ≥ d_I` reverses `A_I^\top v ≤ d_I`, and `c_i = 0` holds on
  active columns `w_i^\star > 0` (`dualSlack_eq_zero_of_pos`) while `i ∈ I` gives `c_i ≥ 0`.
- `\label{prop:pricing}`: `c^\star ≥ 0` unconditionally gives `ℓ(ens) = ℓ(family)` and
  `ℒ(ens) = ∅`; under dual degeneracy, `h ∈ ℒ(ens)` holds iff `c_h < 0` across all dual optima.
- `\label{prob:pricing-binary}`: holds iff `h_{\mathrm{true}}(x) + h_{\mathrm{false}}(x) = c` is
  constant across `h ∈ family` on `Xo` (`pricingMarginScore_bool_eq_of_sum_eq`).
-/

public section
open scoped ENNReal Matrix
namespace Papers.arxiv_2605_06278
open LinearProgramming

/-! ### General inequality-form column generation -/

section GeneralColumnGeneration
variable {m n : Type*}
/-- Column-restricted constraint matrix `A_I`. -/
def restrictedMatrix (A : Matrix m n ℝ) (I : Finset n) : Matrix m I ℝ := Matrix.of fun i j ↦ A i j.1
@[simp] lemma restrictedMatrix_apply (A : Matrix m n ℝ) (I : Finset n) (i : m) (j : I) :
    restrictedMatrix A I i j = A i j.1 := by rfl
/-- Column-restricted objective vector `d_I`. -/
def restrictedCost (d : n → ℝ) (I : Finset n) : I → ℝ := fun j ↦ d j.1
@[simp] lemma restrictedCost_apply (d : n → ℝ) (I : Finset n) (j : I) :
    restrictedCost d I j = d j.1 := by rfl
/-- Zero-extension of a restricted primal vector `wI : I → ℝ` to the full column index type `n`. -/
noncomputable def extendColumnVec (I : Finset n) (wI : I → ℝ) (j : n) : ℝ :=
  by classical exact if hj : j ∈ I then wI ⟨j, hj⟩ else 0
@[simp] lemma extendColumnVec_of_mem {I : Finset n} (wI : I → ℝ) {j : n} (hj : j ∈ I) :
    extendColumnVec I wI j = wI ⟨j, hj⟩ := by classical simp [extendColumnVec, hj]
@[simp] lemma extendColumnVec_of_notMem {I : Finset n} (wI : I → ℝ) {j : n} (hj : j ∉ I) :
    extendColumnVec I wI j = 0 := by classical simp [extendColumnVec, hj]
private lemma extendColumnVec_nonneg {I : Finset n} {wI : I → ℝ} (hw : ∀ k : I, 0 ≤ wI k) (j : n) :
    0 ≤ extendColumnVec I wI j := by by_cases hj : j ∈ I <;> simp [hj, hw]
private lemma sum_extendColumnVec_subset {I J : Finset n} (hIJ : I ⊆ J) (f : n → ℝ) (wI : I → ℝ) :
    ∑ k : J, f k.1 * extendColumnVec I wI k.1 = ∑ k : I, f k.1 * wI k := by
  classical
  rw [Finset.univ_eq_attach, Finset.sum_attach J fun j ↦ f j * extendColumnVec I wI j,
    Finset.univ_eq_attach,
    show ∑ k ∈ I.attach, f k.1 * wI k = ∑ j ∈ I, f j * extendColumnVec I wI j from
      (Finset.sum_congr rfl fun k _ ↦ by rw [extendColumnVec_of_mem wI k.2]).trans
        (Finset.sum_attach I fun j ↦ f j * extendColumnVec I wI j)]
  exact (Finset.sum_subset hIJ fun j _ hj ↦ by rw [extendColumnVec_of_notMem wI hj, mul_zero]).symm
private lemma sum_univ_extendColumnVec [Fintype n] (f : n → ℝ) (I : Finset n) (wI : I → ℝ) :
    ∑ j : n, f j * extendColumnVec I wI j = ∑ k : I, f k.1 * wI k := by
  rw [← Finset.sum_attach Finset.univ (fun j ↦ f j * extendColumnVec I wI j),
    ← Finset.univ_eq_attach]
  exact sum_extendColumnVec_subset (Finset.subset_univ I) f wI
private lemma isIneqPrimalFeasible_restricted_mono {A : Matrix m n ℝ} {b : m → ℝ}
    {I J : Finset n} (hIJ : I ⊆ J) {wI : I → ℝ}
    (hwI : IsIneqPrimalFeasible (restrictedMatrix A I) b wI) :
    IsIneqPrimalFeasible (restrictedMatrix A J) b (fun k : J ↦ extendColumnVec I wI k.1) :=
  ⟨fun i ↦ (hwI.le_mulVec i).trans_eq (sum_extendColumnVec_subset hIJ (fun j ↦ A i j) wI).symm,
   fun k ↦ extendColumnVec_nonneg hwI.nonneg k.1⟩

variable [Fintype m]
@[simp] lemma transpose_restrictedMatrix_mulVec (A : Matrix m n ℝ) (I : Finset n) (v : m → ℝ)
    (j : I) : ((restrictedMatrix A I)ᵀ *ᵥ v) j = (Aᵀ *ᵥ v) j.1 := by
  simp [Matrix.mulVec, dotProduct]
lemma dualSlack_restrictedMatrix (A : Matrix m n ℝ) (d : n → ℝ) (I : Finset n) (v : m → ℝ)
    (j : I) : dualSlack (restrictedMatrix A I) (restrictedCost d I) v j = dualSlack A d v j.1 := by
  simp [dualSlack_apply]
/-- Dual feasibility on restricted master columns `I` implies `0 ≤ dualSlack A d v j` on `I`. -/
theorem dualSlack_nonneg_of_mem {A : Matrix m n ℝ} {d : n → ℝ} {I : Finset n} {v : m → ℝ}
    (hv : IsIneqDualFeasible (restrictedMatrix A I) (restrictedCost d I) v) {j : n} (hj : j ∈ I) :
    0 ≤ dualSlack A d v j :=
  dualSlack_restrictedMatrix A d I v ⟨j, hj⟩ ▸ hv.to_isDualFeasible.dualSlack_nonneg ⟨j, hj⟩
/-- Active columns `j ∈ I` (`wI ⟨j, hj⟩ > 0`) in a zero-gap pair `(wI, v)` satisfy `c_j = 0`. -/
theorem dualSlack_eq_zero_of_pos {A : Matrix m n ℝ} {b : m → ℝ} {d : n → ℝ} {I : Finset n}
    {wI : I → ℝ} {v : m → ℝ} (hw : IsIneqPrimalFeasible (restrictedMatrix A I) b wI)
    (hv : IsIneqDualFeasible (restrictedMatrix A I) (restrictedCost d I) v)
    (hgap : restrictedCost d I ⬝ᵥ wI = b ⬝ᵥ v) {j : n} (hj : j ∈ I) (hpos : 0 < wI ⟨j, hj⟩) :
    dualSlack A d v j = 0 := by
  have hcs := ((ineq_complementary_slackness_iff hw hv).mp hgap).1 ⟨j, hj⟩
  rw [dualSlack_restrictedMatrix] at hcs; exact (mul_eq_zero.mp hcs).resolve_right hpos.ne'
private lemma ineq_primalOptimal_eq_dualOptimal {k : Type*} [Fintype k] {B : Matrix m k ℝ}
    {b : m → ℝ} {c x : k → ℝ} {y : m → ℝ} (hx : IsIneqPrimalOptimal B b c x)
    (hy : IsIneqDualOptimal B b c y) : c ⬝ᵥ x = b ⬝ᵥ y := by
  obtain ⟨y₀, hy₀, hEq⟩ := exists_isIneqDualOptimal_of_isIneqPrimalOptimal hx
  exact hEq.symm.trans (le_antisymm (hy.dotProduct_le hy₀.isIneqDualFeasible)
    (hy₀.dotProduct_le hy.isIneqDualFeasible))
private lemma exists_isIneqPrimalOptimal_of_isIneqDualOptimal {k : Type*} [Fintype k]
    {B : Matrix m k ℝ} {b : m → ℝ} {c : k → ℝ} {y : m → ℝ} (hy : IsIneqDualOptimal B b c y) :
    ∃ x : k → ℝ, IsIneqPrimalOptimal B b c x ∧ c ⬝ᵥ x = b ⬝ᵥ y := by
  have hiff : ∀ y' : m → ℝ, IsIneqPrimalFeasible (-Bᵀ) (-c) y' ↔ IsIneqDualFeasible B c y' :=
    fun _ ↦ by simp [isIneqPrimalFeasible_iff, isIneqDualFeasible_iff, Matrix.neg_mulVec]
  have hprim : IsIneqPrimalOptimal (-Bᵀ) (-c) (-b) y :=
    ⟨(hiff y).mpr hy.isIneqDualFeasible, fun y' hy' ↦ by
      simpa only [neg_dotProduct, neg_le_neg_iff] using hy.dotProduct_le ((hiff y').mp hy')⟩
  obtain ⟨x, hx, hEq⟩ := exists_isIneqDualOptimal_of_isIneqPrimalOptimal hprim
  have hx_feas : IsIneqPrimalFeasible B b x :=
    ⟨fun i ↦ by simpa only [Matrix.transpose_neg, Matrix.transpose_transpose, Matrix.neg_mulVec,
      Pi.neg_apply, neg_le_neg_iff] using hx.isIneqDualFeasible.le i, hx.isIneqDualFeasible.nonneg⟩
  have hcx : c ⬝ᵥ x = b ⬝ᵥ y := by simpa only [neg_dotProduct, neg_inj] using hEq
  exact ⟨x, ⟨hx_feas, fun _ hx' ↦ hcx.trans_le (ineq_weak_duality hx' hy.isIneqDualFeasible)⟩, hcx⟩
/-- **Column-generation optimality transfer** (`sections/supp-cg.tex`): zero gap on `I` and
nonnegative reduced costs across `n` certify extended optimality of `(extendColumnVec I wI, v)`. -/
theorem columnGeneration_master_optimal_to_extended [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {d : n → ℝ} {I : Finset n} {wI : I → ℝ} {v : m → ℝ}
    (hw : IsIneqPrimalFeasible (restrictedMatrix A I) b wI)
    (hv : IsIneqDualFeasible (restrictedMatrix A I) (restrictedCost d I) v)
    (hgap : restrictedCost d I ⬝ᵥ wI = b ⬝ᵥ v) (hrc : ∀ j : n, 0 ≤ dualSlack A d v j) :
    IsIneqPrimalOptimal A b d (extendColumnVec I wI) ∧ IsIneqDualOptimal A b d v ∧
      d ⬝ᵥ extendColumnVec I wI = restrictedCost d I ⬝ᵥ wI := by
  have hobj : d ⬝ᵥ extendColumnVec I wI = restrictedCost d I ⬝ᵥ wI :=
    sum_univ_extendColumnVec d I wI
  have hwExt : IsIneqPrimalFeasible A b (extendColumnVec I wI) :=
    ⟨fun i ↦ (hw.le_mulVec i).trans_eq (sum_univ_extendColumnVec (fun j ↦ A i j) I wI).symm,
     extendColumnVec_nonneg hw.nonneg⟩
  have hvExt : IsIneqDualFeasible A d v := ⟨isDualFeasible_iff_dualSlack_nonneg.mpr hrc, hv.nonneg⟩
  have hgapExt : d ⬝ᵥ extendColumnVec I wI = b ⬝ᵥ v := hobj.trans hgap
  exact ⟨⟨hwExt, fun _ hx ↦ hgapExt.trans_le (ineq_weak_duality hx hvExt)⟩,
    ⟨hvExt, fun _ hy ↦ (ineq_weak_duality hwExt hy).trans_eq hgapExt⟩, hobj⟩
/-- **Exact strict column-improvement criterion**: under `d ≥ 0`, adding `j` to `I` strictly lowers
the master optimal value iff `dualSlack A d v j < 0` for all dual optima `v` on `I`. -/
theorem exists_strict_column_improvement_iff_forall_dualOpt [DecidableEq n] {A : Matrix m n ℝ}
    {b : m → ℝ} {d : n → ℝ} (hd : ∀ k : n, 0 ≤ d k) {I : Finset n} {wStar : I → ℝ}
    (hwStar : IsIneqPrimalOptimal (restrictedMatrix A I) b (restrictedCost d I) wStar) (j : n) :
    (∃ w' : ↥(insert j I) → ℝ, IsIneqPrimalFeasible (restrictedMatrix A (insert j I)) b w' ∧
        restrictedCost d (insert j I) ⬝ᵥ w' < restrictedCost d I ⬝ᵥ wStar) ↔
      ∀ v : m → ℝ, IsIneqDualOptimal (restrictedMatrix A I) b (restrictedCost d I) v →
        dualSlack A d v j < 0 := by
  refine ⟨fun ⟨w', hw', hlt⟩ v hvOpt ↦ by_contra fun hnn ↦ ?_, fun hneg ↦ ?_⟩
  · have hvIns : IsIneqDualFeasible (restrictedMatrix A (insert j I))
        (restrictedCost d (insert j I)) v :=
      ⟨isDualFeasible_iff_dualSlack_nonneg.mpr fun k ↦ by
        rw [dualSlack_restrictedMatrix]; rcases Finset.mem_insert.mp k.2 with hkj | hkI
        · rw [hkj]; exact not_lt.mp hnn
        · exact dualSlack_nonneg_of_mem hvOpt.isIneqDualFeasible hkI,
       hvOpt.isIneqDualFeasible.nonneg⟩
    linarith [ineq_weak_duality hw' hvIns, ineq_primalOptimal_eq_dualOptimal hwStar hvOpt]
  · have hIJ : I ⊆ insert j I := Finset.subset_insert j I
    have hwExt := isIneqPrimalFeasible_restricted_mono hIJ hwStar.isIneqPrimalFeasible
    obtain ⟨wOpt, vOpt, hwOpt, hvOpt, hEq⟩ :=
      exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow ⟨_, hwExt⟩
        ⟨0, by rintro _ ⟨w', hw', rfl⟩
               exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hd k.1) (hw'.nonneg k)⟩
    have hle : restrictedCost d (insert j I) ⬝ᵥ wOpt ≤ restrictedCost d I ⬝ᵥ wStar :=
      (hwOpt.le_dotProduct hwExt).trans_eq (sum_extendColumnVec_subset hIJ d wStar)
    refine ⟨wOpt, hwOpt.isIneqPrimalFeasible, lt_of_le_of_ne hle fun hEqVal ↦ ?_⟩
    have hvI_opt : IsIneqDualOptimal (restrictedMatrix A I) b (restrictedCost d I) vOpt :=
      ⟨⟨isDualFeasible_iff_dualSlack_nonneg.mpr fun k ↦
          (dualSlack_restrictedMatrix A d I vOpt k).symm ▸
            dualSlack_nonneg_of_mem hvOpt.isIneqDualFeasible (hIJ k.2),
        hvOpt.isIneqDualFeasible.nonneg⟩,
       fun _ hv' ↦ (ineq_weak_duality hwStar.isIneqPrimalFeasible hv').trans_eq
         (hEqVal.symm.trans hEq)⟩
    linarith [hneg vOpt hvI_opt,
      dualSlack_nonneg_of_mem hvOpt.isIneqDualFeasible (Finset.mem_insert_self j I)]
end GeneralColumnGeneration

/-! ### Ensemble LP `(prob:l1-lp)` bridge and strong duality -/

section EnsembleLPBridge
variable {X Y : Type*}
/-- Active margin-constraint index `(x, y)` with `x ∈ Xo` and `y ≠ y₀ x` in `\eqref{prob:l1-lp}`. -/
abbrev ActiveConstraint (Xo : Finset X) (Y : Type*) (y₀ : X → Y) : Type _ :=
  {p : Xo × Y // p.2 ≠ y₀ p.1.1}
private def fullEnsembleMatrix (Xo : Finset X) (y₀ : X → Y) :
    Matrix (ActiveConstraint Xo Y y₀) (Learner X Y) ℝ :=
  Matrix.of fun p h ↦ h.score p.1.1.1 (y₀ p.1.1.1) - h.score p.1.1.1 p.1.2
/-- Constraint matrix of the restricted ensemble LP `\eqref{prob:l1-lp}` over `Xo` and `ens`. -/
def ensembleLPMatrix (Xo : Finset X) (y₀ : X → Y) (ens : Finset (Learner X Y)) :
    Matrix (ActiveConstraint Xo Y y₀) ens ℝ :=
  Matrix.of fun p h ↦ h.1.score p.1.1.1 (y₀ p.1.1.1) - h.1.score p.1.1.1 p.1.2
@[simp] lemma ensembleLPMatrix_apply (Xo : Finset X) (y₀ : X → Y) (ens : Finset (Learner X Y))
    (p : ActiveConstraint Xo Y y₀) (h : ens) :
    ensembleLPMatrix Xo y₀ ens p h = h.1.score p.1.1.1 (y₀ p.1.1.1) - h.1.score p.1.1.1 p.1.2 := by
  rfl
/-- Embeds a finite-ensemble LP vector `u : ens → ℝ` as a finitely-supported weight vector. -/
noncomputable def weightsOfLP (ens : Finset (Learner X Y)) (u : ens → ℝ) : Learner X Y →₀ ℝ :=
  ∑ h : ens, Finsupp.single h.1 (u h)
/-- Restricts a finitely-supported learner weight vector `w` to coordinates in `ens`. -/
def lpVecOfWeights (ens : Finset (Learner X Y)) (w : Learner X Y →₀ ℝ) : ens → ℝ := fun h ↦ w h.1
@[simp] lemma lpVecOfWeights_apply (ens : Finset (Learner X Y)) (w : Learner X Y →₀ ℝ) (h : ens) :
    lpVecOfWeights ens w h = w h.1 := by rfl
private lemma finsupp_sum_apply {α M ι : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → α →₀ M) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih => rw [Finset.sum_insert hnot, Finsupp.add_apply, ih, Finset.sum_insert hnot]
@[simp] lemma weightsOfLP_apply_mem (ens : Finset (Learner X Y)) (u : ens → ℝ) {h : Learner X Y}
    (hh : h ∈ ens) : weightsOfLP ens u h = u ⟨h, hh⟩ := by
  classical rw [weightsOfLP, finsupp_sum_apply, Finset.sum_eq_single (⟨h, hh⟩ : ↥ens)]
  · simp
  · exact fun _ _ hk ↦ Finsupp.single_eq_of_ne fun heq ↦ hk (Subtype.ext heq.symm)
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
@[simp] lemma weightsOfLP_apply_notMem (ens : Finset (Learner X Y)) (u : ens → ℝ) {h : Learner X Y}
    (hh : h ∉ ens) : weightsOfLP ens u h = 0 := by
  classical rw [weightsOfLP, finsupp_sum_apply]
  exact Finset.sum_eq_zero fun k _ ↦ Finsupp.single_eq_of_ne fun heq ↦ hh (heq ▸ k.2)
@[simp] lemma lpVecOfWeights_weightsOfLP (ens : Finset (Learner X Y)) (u : ens → ℝ) :
    lpVecOfWeights ens (weightsOfLP ens u) = u := by ext h; exact weightsOfLP_apply_mem ens u h.2
/-- Whenever `w` is supported inside `ens`, `weightsOfLP ens (lpVecOfWeights ens w) = w`. -/
theorem weightsOfLP_lpVecOfWeights {ens : Finset (Learner X Y)} {w : Learner X Y →₀ ℝ}
    (hsupp : (w.support : Set (Learner X Y)) ⊆ ↑ens) :
    weightsOfLP ens (lpVecOfWeights ens w) = w := by
  ext h; by_cases hh : h ∈ ens
  · exact weightsOfLP_apply_mem ens (lpVecOfWeights ens w) hh
  · rw [weightsOfLP_apply_notMem ens (lpVecOfWeights ens w) hh]
    symm; by_contra hne; exact hh (hsupp (Finsupp.mem_support_iff.mpr hne))
private lemma support_weightsOfLP_subset (ens : Finset (Learner X Y)) (u : ens → ℝ) :
    ((weightsOfLP ens u).support : Set (Learner X Y)) ⊆ ↑ens := fun _ hh ↦ by
  by_contra hnot; exact (Finsupp.mem_support_iff.mp hh) (weightsOfLP_apply_notMem ens u hnot)
lemma isSupportedNonneg_weightsOfLP_iff {ens : Finset (Learner X Y)} {u : ens → ℝ} :
    IsSupportedNonneg (↑ens) (weightsOfLP ens u) ↔ ∀ h : ens, 0 ≤ u h := by
  rw [isSupportedNonneg_iff]
  refine ⟨fun ⟨_, hnn⟩ h ↦ by simpa [weightsOfLP_apply_mem ens u h.2] using hnn h.1,
    fun hu ↦ ⟨support_weightsOfLP_subset ens u, fun h ↦ ?_⟩⟩
  by_cases hh : h ∈ ens <;> simp [hh, hu]
private lemma ensembleLPMatrix_mulVec_eq_margin (Xo : Finset X) (y₀ : X → Y)
    (ens : Finset (Learner X Y)) (u : ens → ℝ) (p : ActiveConstraint Xo Y y₀) :
    (ensembleLPMatrix Xo y₀ ens *ᵥ u) p =
      ensembleMargin (weightsOfLP ens u) p.1.1.1 (y₀ p.1.1.1) p.1.2 := by
  rw [ensembleMargin_eq_sum_finset (support_weightsOfLP_subset ens u), Matrix.mulVec, dotProduct,
    Finset.univ_eq_attach, ← Finset.sum_attach ens]
  exact Finset.sum_congr rfl fun h _ ↦ by
    rw [ensembleLPMatrix_apply, weightsOfLP_apply_mem ens u h.2, mul_comm]
/-- For `u ≥ 0`, the LP objective `1 ⬝ᵥ u` coincides with `l1Norm (weightsOfLP ens u)`. -/
theorem one_dotProduct_eq_l1Norm_weightsOfLP {ens : Finset (Learner X Y)} {u : ens → ℝ}
    (hu : ∀ h : ens, 0 ≤ u h) : (1 : ens → ℝ) ⬝ᵥ u = l1Norm (weightsOfLP ens u) := by
  rw [l1Norm_eq_sum_finset_of_nonneg (isSupportedNonneg_weightsOfLP_iff.mpr hu), dotProduct,
    Finset.univ_eq_attach, ← Finset.sum_attach ens]
  exact Finset.sum_congr rfl fun h _ ↦ by
    rw [Pi.one_apply, one_mul, weightsOfLP_apply_mem ens u h.2]
/-- For `w` supported and nonnegative on `ens`, `1 ⬝ᵥ lpVecOfWeights ens w = l1Norm w`. -/
theorem one_dotProduct_lpVecOfWeights {ens : Finset (Learner X Y)} {w : Learner X Y →₀ ℝ}
    (hw : IsSupportedNonneg (↑ens) w) : (1 : ens → ℝ) ⬝ᵥ lpVecOfWeights ens w = l1Norm w := by
  rw [one_dotProduct_eq_l1Norm_weightsOfLP (u := lpVecOfWeights ens w) (fun h ↦ hw.nonneg h.1),
    weightsOfLP_lpVecOfWeights hw.support_subset]
/-- Primal LP feasibility on `ens` iff `IsL1RelaxationFeasible`. -/
theorem isIneqPrimalFeasible_ensembleLPMatrix_iff (Xo : Finset X) (y₀ : X → Y)
    (ens : Finset (Learner X Y)) (u : ens → ℝ) :
    IsIneqPrimalFeasible (ensembleLPMatrix Xo y₀ ens) 1 u ↔
      IsL1RelaxationFeasible (↑Xo) y₀ (↑ens) (weightsOfLP ens u) := by
  rw [isIneqPrimalFeasible_iff, isL1RelaxationFeasible_iff, isSupportedNonneg_weightsOfLP_iff,
    and_comm]
  refine and_congr Iff.rfl ⟨fun h x hx y hy ↦ ?_, fun h p ↦ ?_⟩
  · have hp := h ⟨(⟨x, hx⟩, y), hy⟩; rwa [Pi.one_apply, ensembleLPMatrix_mulVec_eq_margin] at hp
  · rw [Pi.one_apply, ensembleLPMatrix_mulVec_eq_margin]; exact h p.1.1.1 p.1.1.2 p.1.2 p.2
/-- `(R)`-feasibility of `w` on `ens` iff `w.support ⊆ ens` and `lpVecOfWeights ens w` is LP
feasible. -/
theorem isL1RelaxationFeasible_iff_lpVecOfWeights (Xo : Finset X) (y₀ : X → Y)
    (ens : Finset (Learner X Y)) (w : Learner X Y →₀ ℝ) :
    IsL1RelaxationFeasible (↑Xo) y₀ (↑ens) w ↔ (w.support : Set (Learner X Y)) ⊆ ↑ens ∧
      IsIneqPrimalFeasible (ensembleLPMatrix Xo y₀ ens) 1 (lpVecOfWeights ens w) := by
  rw [isIneqPrimalFeasible_ensembleLPMatrix_iff]
  refine ⟨fun hw ↦ ?_, fun ⟨hsupp, hw⟩ ↦ by rwa [weightsOfLP_lpVecOfWeights hsupp] at hw⟩
  have hsupp := (isL1RelaxationFeasible_iff.mp hw).1.support_subset
  exact ⟨hsupp, by rwa [weightsOfLP_lpVecOfWeights hsupp]⟩
private lemma isIneqPrimalOptimal_ensembleLPMatrix_iff (Xo : Finset X) (y₀ : X → Y)
    (ens : Finset (Learner X Y)) (u : ens → ℝ) :
    IsIneqPrimalOptimal (ensembleLPMatrix Xo y₀ ens) 1 1 u ↔
      IsL1RelaxationOptimal (↑Xo) y₀ (↑ens) (weightsOfLP ens u) := by
  rw [isIneqPrimalOptimal_iff, isL1RelaxationOptimal_iff, isIneqPrimalFeasible_ensembleLPMatrix_iff]
  refine and_congr_right fun hw ↦ ?_
  have hu := isSupportedNonneg_weightsOfLP_iff.mp (isL1RelaxationFeasible_iff.mp hw).1
  refine ⟨fun hopt w' hw' ↦ ?_, fun hopt u' hu' ↦ ?_⟩
  · rw [← one_dotProduct_eq_l1Norm_weightsOfLP hu,
      ← one_dotProduct_lpVecOfWeights (isL1RelaxationFeasible_iff.mp hw').1]
    exact hopt _ ((isL1RelaxationFeasible_iff_lpVecOfWeights Xo y₀ ens w').mp hw').2
  · rw [one_dotProduct_eq_l1Norm_weightsOfLP hu, one_dotProduct_eq_l1Norm_weightsOfLP hu'.nonneg]
    exact hopt _ ((isIneqPrimalFeasible_ensembleLPMatrix_iff Xo y₀ ens u').mp hu')

variable [Fintype Y] [DecidableEq Y] {Xo : Finset X} {y₀ : X → Y} {ens : Finset (Learner X Y)}
private lemma exists_l1RelaxationOptimal_of_dualOptimal {v : ActiveConstraint Xo Y y₀ → ℝ}
    (hv : IsIneqDualOptimal (ensembleLPMatrix Xo y₀ ens) 1 1 v) :
    ∃ wStar : Learner X Y →₀ ℝ, IsL1RelaxationOptimal (↑Xo) y₀ (↑ens) wStar ∧
      1 ⬝ᵥ v = l1Norm wStar ∧ ENNReal.ofReal (1 ⬝ᵥ v) = l1OptimalValue (↑Xo) y₀ (↑ens) := by
  obtain ⟨uStar, huStar, hEq⟩ := exists_isIneqPrimalOptimal_of_isIneqDualOptimal hv
  have hwStar := (isIneqPrimalOptimal_ensembleLPMatrix_iff Xo y₀ ens uStar).mp huStar
  have hl1 : 1 ⬝ᵥ v = l1Norm (weightsOfLP ens uStar) :=
    hEq.symm.trans (one_dotProduct_eq_l1Norm_weightsOfLP huStar.isIneqPrimalFeasible.nonneg)
  exact ⟨weightsOfLP ens uStar, hwStar, hl1,
    (congrArg ENNReal.ofReal hl1).trans hwStar.ofReal_l1Norm_eq⟩
/-- **Strong duality and attainment for `(R)`**: feasibility on `ens` yields
primal optimal `wStar` and dual optimal `vStar` with `1 ⬝ᵥ vStar = ‖wStar‖₁`. -/
theorem exists_l1RelaxationOptimal_and_dualOptimal_of_feasible
    (hfeas : ∃ w, IsL1RelaxationFeasible (↑Xo) y₀ (↑ens) w) :
    ∃ (wStar : Learner X Y →₀ ℝ) (vStar : ActiveConstraint Xo Y y₀ → ℝ),
      IsL1RelaxationOptimal (↑Xo) y₀ (↑ens) wStar ∧
        IsIneqDualOptimal (ensembleLPMatrix Xo y₀ ens) 1 1 vStar ∧ 1 ⬝ᵥ vStar = l1Norm wStar ∧
        ENNReal.ofReal (1 ⬝ᵥ vStar) = l1OptimalValue (↑Xo) y₀ (↑ens) := by
  obtain ⟨w₀, hw₀⟩ := hfeas
  obtain ⟨_, vStar, _, hvStar, _⟩ :=
    exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow (c := 1)
      ⟨lpVecOfWeights ens w₀, ((isL1RelaxationFeasible_iff_lpVecOfWeights Xo y₀ ens w₀).mp hw₀).2⟩
      ⟨0, by rintro _ ⟨u, hu, rfl⟩
             exact Finset.sum_nonneg fun h _ ↦ mul_nonneg zero_le_one (hu.nonneg h)⟩
  obtain ⟨wStar, hwStar, hl1, hval⟩ := exists_l1RelaxationOptimal_of_dualOptimal hvStar
  exact ⟨wStar, vStar, hwStar, hvStar, hl1, hval⟩
end EnsembleLPBridge
/-! ### Pricing problem, Proposition 1, binary classification, and finite termination -/

section FiniteLabelPricing
variable {X Y : Type*} [Fintype Y] [DecidableEq Y]
/-- Weighted margin objective of `\eqref{prob:pricing-reformulated}`. -/
noncomputable def pricingMarginScore (Xo : Finset X) (y₀ : X → Y)
    (v : ActiveConstraint Xo Y y₀ → ℝ) (h : Learner X Y) : ℝ :=
  ∑ p : ActiveConstraint Xo Y y₀, v p * (h.score p.1.1.1 (y₀ p.1.1.1) - h.score p.1.1.1 p.1.2)
lemma pricingMarginScore_def (Xo : Finset X) (y₀ : X → Y) (v : ActiveConstraint Xo Y y₀ → ℝ)
    (h : Learner X Y) : pricingMarginScore Xo y₀ v h =
      ∑ p : ActiveConstraint Xo Y y₀,
        v p * (h.score p.1.1.1 (y₀ p.1.1.1) - h.score p.1.1.1 p.1.2) := by rfl
/-- Candidate learner reduced cost `1 - pricingMarginScore`. -/
noncomputable def learnerReducedCost (Xo : Finset X) (y₀ : X → Y)
    (v : ActiveConstraint Xo Y y₀ → ℝ) (h : Learner X Y) : ℝ :=
  1 - pricingMarginScore Xo y₀ v h
lemma learnerReducedCost_def (Xo : Finset X) (y₀ : X → Y) (v : ActiveConstraint Xo Y y₀ → ℝ)
    (h : Learner X Y) : learnerReducedCost Xo y₀ v h =
      1 - ∑ p : ActiveConstraint Xo Y y₀,
        v p * (h.score p.1.1.1 (y₀ p.1.1.1) - h.score p.1.1.1 p.1.2) := by rfl
/-- Affine relation `learnerReducedCost = 1 - pricingMarginScore`. -/
theorem learnerReducedCost_eq_one_sub_pricingMarginScore (Xo : Finset X) (y₀ : X → Y)
    (v : ActiveConstraint Xo Y y₀ → ℝ) (h : Learner X Y) :
    learnerReducedCost Xo y₀ v h = 1 - pricingMarginScore Xo y₀ v h := by rfl
private lemma dualSlack_fullEnsembleMatrix_eq (Xo : Finset X) (y₀ : X → Y)
    (v : ActiveConstraint Xo Y y₀ → ℝ) (h : Learner X Y) :
    dualSlack (fullEnsembleMatrix Xo y₀) 1 v h = learnerReducedCost Xo y₀ v h := by
  simp [dualSlack_apply, fullEnsembleMatrix, learnerReducedCost_def, Matrix.mulVec, dotProduct,
    mul_comm]
lemma dualSlack_ensembleLPMatrix_eq (Xo : Finset X) (y₀ : X → Y)
    (ens : Finset (Learner X Y)) (v : ActiveConstraint Xo Y y₀ → ℝ) (h : ens) :
    dualSlack (ensembleLPMatrix Xo y₀ ens) 1 v h = learnerReducedCost Xo y₀ v h.1 := by
  change dualSlack (restrictedMatrix (fullEnsembleMatrix Xo y₀) ens) (restrictedCost 1 ens) v h = _
  rw [dualSlack_restrictedMatrix, dualSlack_fullEnsembleMatrix_eq]
/-- Expansion of `learnerReducedCost` as the nested double sum matching `\eqref{prob:pricing}`. -/
theorem learnerReducedCost_eq_double_sum (Xo : Finset X) (y₀ : X → Y)
    (v : ActiveConstraint Xo Y y₀ → ℝ) (h : Learner X Y) :
    learnerReducedCost Xo y₀ v h =
      1 - ∑ x ∈ Xo.attach, ∑ y ∈ (Finset.univ.filter (· ≠ y₀ x.1)).attach,
        v ⟨(x, y.1), (Finset.mem_filter.mp y.2).2⟩ * (h.score x.1 (y₀ x.1) - h.score x.1 y.1) := by
  rw [learnerReducedCost_def]; congr 1
  let e : ActiveConstraint Xo Y y₀ ≃ (x : Xo) × {y : Y // y ≠ y₀ x.1} :=
    ⟨fun p ↦ ⟨p.1.1, ⟨p.1.2, p.2⟩⟩, fun q ↦ ⟨(q.1, q.2.1), q.2.2⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩
  rw [Fintype.sum_equiv e _
    (fun q ↦ v ⟨(q.1, q.2.1), q.2.2⟩ * (h.score q.1.1 (y₀ q.1.1) - h.score q.1.1 q.2.1))
    (fun ⟨⟨_, _⟩, _⟩ ↦ rfl), Fintype.sum_sigma, Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  let ey : {y : Y // y ≠ y₀ x.1} ≃ ↥(Finset.univ.filter (· ≠ y₀ x.1)) :=
    ⟨fun y ↦ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ y.1, y.2⟩⟩,
     fun y ↦ ⟨y.1, (Finset.mem_filter.mp y.2).2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [← Finset.univ_eq_attach]; exact Fintype.sum_equiv ey _ _ fun ⟨_, _⟩ ↦ rfl
/-- Equivalence between minimizing `learnerReducedCost` and maximizing `pricingMarginScore`. -/
theorem learnerReducedCost_le_iff_pricingMarginScore_le (Xo : Finset X) (y₀ : X → Y)
    (v : ActiveConstraint Xo Y y₀ → ℝ) (h₁ h₂ : Learner X Y) :
    learnerReducedCost Xo y₀ v h₁ ≤ learnerReducedCost Xo y₀ v h₂ ↔
      pricingMarginScore Xo y₀ v h₂ ≤ pricingMarginScore Xo y₀ v h₁ := by
  rw [learnerReducedCost_eq_one_sub_pricingMarginScore,
    learnerReducedCost_eq_one_sub_pricingMarginScore, sub_le_sub_iff_left]
/-- Strict negative-reduced-cost threshold `learnerReducedCost < 0 ↔ 1 < pricingMarginScore`. -/
theorem learnerReducedCost_lt_zero_iff_one_lt_pricingMarginScore (Xo : Finset X) (y₀ : X → Y)
    (v : ActiveConstraint Xo Y y₀ → ℝ) (h : Learner X Y) :
    learnerReducedCost Xo y₀ v h < 0 ↔ 1 < pricingMarginScore Xo y₀ v h := by
  rw [learnerReducedCost_eq_one_sub_pricingMarginScore, sub_lt_zero]
/-- Minimum reduced cost `c^\star = \min_{h ∈ ℋ} c_h` on `family`. -/
noncomputable def minReducedCost (Xo : Finset X) (y₀ : X → Y) (family : Finset (Learner X Y))
    (hne : family.Nonempty) (v : ActiveConstraint Xo Y y₀ → ℝ) : ℝ :=
  family.inf' hne (learnerReducedCost Xo y₀ v)
lemma minReducedCost_def (Xo : Finset X) (y₀ : X → Y) (family : Finset (Learner X Y))
    (hne : family.Nonempty) (v : ActiveConstraint Xo Y y₀ → ℝ) :
    minReducedCost Xo y₀ family hne v = family.inf' hne (learnerReducedCost Xo y₀ v) := by rfl
/-- `minReducedCost` bounds the reduced cost of every candidate `h ∈ family` from below. -/
theorem minReducedCost_le {Xo : Finset X} {y₀ : X → Y} {family : Finset (Learner X Y)}
    (hne : family.Nonempty) {v : ActiveConstraint Xo Y y₀ → ℝ} {h : Learner X Y}
    (hh : h ∈ family) : minReducedCost Xo y₀ family hne v ≤ learnerReducedCost Xo y₀ v h :=
  Finset.inf'_le (learnerReducedCost Xo y₀ v) hh
/-- Attainment of `minReducedCost` by some learner `hStar ∈ family`. -/
theorem exists_mem_eq_minReducedCost (Xo : Finset X) (y₀ : X → Y) (family : Finset (Learner X Y))
    (hne : family.Nonempty) (v : ActiveConstraint Xo Y y₀ → ℝ) :
    ∃ hStar ∈ family, learnerReducedCost Xo y₀ v hStar = minReducedCost Xo y₀ family hne v :=
  let ⟨hStar, hh, heq⟩ := Finset.exists_mem_eq_inf' hne (learnerReducedCost Xo y₀ v)
  ⟨hStar, hh, heq.symm⟩

variable {Xo : Finset X} {y₀ : X → Y} {ens : Finset (Learner X Y)}
/-- **Unconditional pricing stopping guarantee** (`\label{prop:pricing}`, arbitrary `family`):
nonnegative reduced costs on `family` yield `ℓ(ens) = ℓ(family)` and `ℒ(ens) = ∅`. -/
theorem pricing_stopping_of_reducedCost_nonneg {family : Set (Learner X Y)}
    {v : ActiveConstraint Xo Y y₀ → ℝ} (hens : (ens : Set (Learner X Y)) ⊆ family)
    (hv : IsIneqDualOptimal (ensembleLPMatrix Xo y₀ ens) 1 1 v)
    (hrc : ∀ h ∈ family, 0 ≤ learnerReducedCost Xo y₀ v h) :
    l1OptimalValue (↑Xo) y₀ (↑ens) = l1OptimalValue (↑Xo) y₀ family ∧
      improvingLearnerSet (↑Xo) y₀ family (↑ens) = ∅ := by
  classical
  obtain ⟨_, _, _, hval⟩ := exists_l1RelaxationOptimal_of_dualOptimal hv
  have heq : l1OptimalValue (↑Xo) y₀ (↑ens) = l1OptimalValue (↑Xo) y₀ family := by
    apply le_antisymm _ (l1OptimalValue_anti hens)
    rw [← hval, l1OptimalValue_def]; refine le_sInf ?_; rintro _ ⟨w', hw', rfl⟩
    obtain ⟨hw'_supp, hw'_marg⟩ := isL1RelaxationFeasible_iff.mp hw'
    let J : Finset (Learner X Y) := ens ∪ w'.support
    have hsuppJ : (w'.support : Set (Learner X Y)) ⊆ ↑J := by
      rw [Finset.coe_union]; exact Set.subset_union_right
    have hJ_fam : (J : Set (Learner X Y)) ⊆ family := by
      rw [Finset.coe_union]; exact Set.union_subset hens hw'_supp.support_subset
    have hw'J_sn := isSupportedNonneg_iff.mpr ⟨hsuppJ, hw'_supp.nonneg⟩
    have hw'J := ((isL1RelaxationFeasible_iff_lpVecOfWeights Xo y₀ J w').mp
      (isL1RelaxationFeasible_iff.mpr ⟨hw'J_sn, hw'_marg⟩)).2
    have hvJ : IsIneqDualFeasible (ensembleLPMatrix Xo y₀ J) 1 v :=
      ⟨isDualFeasible_iff_dualSlack_nonneg.mpr fun h ↦
        (dualSlack_ensembleLPMatrix_eq Xo y₀ J v h).symm ▸ hrc h.1 (hJ_fam h.2),
       hv.isIneqDualFeasible.nonneg⟩
    exact ENNReal.ofReal_le_ofReal ((ineq_weak_duality hw'J hvJ).trans_eq
      (one_dotProduct_lpVecOfWeights hw'J_sn))
  exact ⟨heq, improvingLearnerSet_eq_empty_of_eq_extended hens heq⟩
/-- **Finite-family pricing stopping guarantee** (`\label{prop:pricing}`, `c^\star ≥ 0`). -/
theorem pricing_stopping_of_minReducedCost_nonneg {family : Finset (Learner X Y)}
    (hens : ens ⊆ family) (hne : family.Nonempty) {v : ActiveConstraint Xo Y y₀ → ℝ}
    (hv : IsIneqDualOptimal (ensembleLPMatrix Xo y₀ ens) 1 1 v)
    (hc : 0 ≤ minReducedCost Xo y₀ family hne v) :
    l1OptimalValue (↑Xo) y₀ (↑ens) = l1OptimalValue (↑Xo) y₀ (↑family) ∧
      improvingLearnerSet (↑Xo) y₀ (↑family) (↑ens) = ∅ :=
  pricing_stopping_of_reducedCost_nonneg (Finset.coe_subset.mpr hens) hv fun _ hh ↦
    hc.trans (minReducedCost_le hne hh)
/-- **Exact improving-learner pricing characterization**: when `(R)` is feasible on `ens` and
`h ∈ family`, `h ∈ ℒ(ens)` iff `learnerReducedCost Xo y₀ v h < 0` for all dual optima `v`. -/
theorem mem_improvingLearnerSet_iff_forall_dualOpt {family : Set (Learner X Y)} {h : Learner X Y}
    (hfeas : ∃ w, IsL1RelaxationFeasible (↑Xo) y₀ (↑ens) w) (hh : h ∈ family) :
    h ∈ improvingLearnerSet (↑Xo) y₀ family (↑ens) ↔ ∀ v : ActiveConstraint Xo Y y₀ → ℝ,
      IsIneqDualOptimal (ensembleLPMatrix Xo y₀ ens) 1 1 v → learnerReducedCost Xo y₀ v h < 0 := by
  classical
  obtain ⟨wStar, _, hwStar, _, _, _⟩ := exists_l1RelaxationOptimal_and_dualOptimal_of_feasible hfeas
  have hwStar_sn := (isL1RelaxationFeasible_iff.mp (isL1RelaxationOptimal_iff.mp hwStar).1).1
  have huStar : IsIneqPrimalOptimal (restrictedMatrix (fullEnsembleMatrix Xo y₀) ens) 1
      (restrictedCost 1 ens) (lpVecOfWeights ens wStar) := by
    change IsIneqPrimalOptimal (ensembleLPMatrix Xo y₀ ens) 1 1 (lpVecOfWeights ens wStar)
    rwa [isIneqPrimalOptimal_ensembleLPMatrix_iff,
      weightsOfLP_lpVecOfWeights hwStar_sn.support_subset]
  have hiff := exists_strict_column_improvement_iff_forall_dualOpt
    (A := fullEnsembleMatrix Xo y₀) (b := 1) (d := 1) (fun _ ↦ zero_le_one) huStar h
  rw [mem_improvingLearnerSet_iff, and_iff_right hh, ← Finset.coe_insert h ens,
    ← hwStar.ofReal_l1Norm_eq, l1OptimalValue_def, sInf_lt_iff]
  refine Iff.trans ?_ (hiff.trans ?_)
  · refine ⟨fun ⟨_, ⟨w', hw', rfl⟩, hlt⟩ ↦ ?_, fun ⟨u', hu', hlt⟩ ↦ ?_⟩
    · refine ⟨lpVecOfWeights (insert h ens) w',
        ((isL1RelaxationFeasible_iff_lpVecOfWeights Xo y₀ (insert h ens) w').mp hw').2, ?_⟩
      change (1 : ↥(insert h ens) → ℝ) ⬝ᵥ lpVecOfWeights (insert h ens) w' <
        (1 : ens → ℝ) ⬝ᵥ lpVecOfWeights ens wStar
      rw [one_dotProduct_lpVecOfWeights (isL1RelaxationFeasible_iff.mp hw').1,
        one_dotProduct_lpVecOfWeights hwStar_sn]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (l1Norm_nonneg w')).mp hlt
    · refine ⟨_, ⟨weightsOfLP (insert h ens) u',
        (isIneqPrimalFeasible_ensembleLPMatrix_iff Xo y₀ (insert h ens) u').mp hu', rfl⟩, ?_⟩
      rwa [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (l1Norm_nonneg _),
        ← one_dotProduct_eq_l1Norm_weightsOfLP hu'.nonneg,
        ← one_dotProduct_lpVecOfWeights hwStar_sn]
  · refine forall_congr' fun v ↦ ?_
    change (IsIneqDualOptimal (ensembleLPMatrix Xo y₀ ens) 1 1 v → _) ↔ _
    rw [dualSlack_fullEnsembleMatrix_eq]
/-- **Unique-dual-optimum pricing guarantee** (`\label{prop:pricing}`, `c^\star < 0`). -/
theorem pricing_minimizer_mem_improvingLearnerSet_of_unique_dualOpt
    {family : Finset (Learner X Y)} (hne : family.Nonempty) {v : ActiveConstraint Xo Y y₀ → ℝ}
    (hv : IsIneqDualOptimal (ensembleLPMatrix Xo y₀ ens) 1 1 v)
    (huniq : ∀ v', IsIneqDualOptimal (ensembleLPMatrix Xo y₀ ens) 1 1 v' → v' = v)
    (hc : minReducedCost Xo y₀ family hne v < 0) {hStar : Learner X Y} (hh : hStar ∈ family)
    (hmin : learnerReducedCost Xo y₀ v hStar = minReducedCost Xo y₀ family hne v) :
    hStar ∈ improvingLearnerSet (↑Xo) y₀ (↑family) (↑ens) := by
  obtain ⟨wStar, hwStar, _, _⟩ := exists_l1RelaxationOptimal_of_dualOptimal hv
  rw [mem_improvingLearnerSet_iff_forall_dualOpt ⟨wStar, (isL1RelaxationOptimal_iff.mp hwStar).1⟩
    (Finset.mem_coe.mpr hh)]
  intro v' hv'; rw [huniq v' hv', hmin]; exact hc
end FiniteLabelPricing

section BinaryAndTermination
variable {X Y : Type*}
/-- Binary-classification weighted target-score objective. -/
noncomputable def binaryTargetScore (Xo : Finset X) (y₀ : X → Bool)
    (v : ActiveConstraint Xo Bool y₀ → ℝ) (h : Learner X Bool) : ℝ :=
  ∑ x ∈ Xo.attach, v ⟨(x, !y₀ x.1), Bool.not_ne_self (y₀ x.1)⟩ * h.score x.1 (y₀ x.1)
lemma binaryTargetScore_def (Xo : Finset X) (y₀ : X → Bool)
    (v : ActiveConstraint Xo Bool y₀ → ℝ) (h : Learner X Bool) :
    binaryTargetScore Xo y₀ v h =
      ∑ x ∈ Xo.attach, v ⟨(x, !y₀ x.1), Bool.not_ne_self (y₀ x.1)⟩ * h.score x.1 (y₀ x.1) := by
  rfl
/-- **Constant-sum binary classification pricing identity**: when
each learner satisfies `h_{\mathrm{true}}(x) + h_{\mathrm{false}}(x) = c` on `Xo`,
`pricingMarginScore = 2 * binaryTargetScore - c * ∑_p v_p`. -/
theorem pricingMarginScore_bool_eq_of_sum_eq (Xo : Finset X) (y₀ : X → Bool)
    (v : ActiveConstraint Xo Bool y₀ → ℝ) (h : Learner X Bool) (c : ℝ)
    (hsum : ∀ x ∈ Xo, h.score x true + h.score x false = c) :
    pricingMarginScore Xo y₀ v h =
      2 * binaryTargetScore Xo y₀ v h - c * ∑ p : ActiveConstraint Xo Bool y₀, v p := by
  let e : Xo ≃ ActiveConstraint Xo Bool y₀ :=
    ⟨fun x ↦ ⟨(x, !y₀ x.1), Bool.not_ne_self (y₀ x.1)⟩, fun p ↦ p.1.1, fun _ ↦ rfl,
      fun ⟨⟨x, y⟩, hy⟩ ↦ by
        apply Subtype.ext; dsimp only; refine Prod.ext rfl ?_
        cases y <;> cases h0 : y₀ x.1 <;> simp_all⟩
  rw [pricingMarginScore_def, (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm,
    (Fintype.sum_equiv e (fun x ↦ v (e x)) v fun _ ↦ rfl).symm, binaryTargetScore_def,
    ← Finset.univ_eq_attach, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hdiff : h.score x.1 (y₀ x.1) - h.score x.1 (!y₀ x.1) = 2 * h.score x.1 (y₀ x.1) - c := by
    have hx := hsum x.1 x.2
    cases y₀ x.1 <;> simp only [Bool.not_true, Bool.not_false] <;> linarith
  change v (e x) * (h.score x.1 (y₀ x.1) - h.score x.1 (!y₀ x.1)) =
    2 * (v (e x) * h.score x.1 (y₀ x.1)) - c * v (e x)
  rw [hdiff]; ring

/-- **Binary classification pricing identity**: under
`h_{\mathrm{true}}(x) + h_{\mathrm{false}}(x) = 1` on `Xo`,
`pricingMarginScore = 2 * binaryTargetScore - ∑_p v_p`. -/
theorem pricingMarginScore_bool_eq (Xo : Finset X) (y₀ : X → Bool)
    (v : ActiveConstraint Xo Bool y₀ → ℝ) (h : Learner X Bool)
    (hnorm : ∀ x ∈ Xo, h.score x true + h.score x false = 1) :
    pricingMarginScore Xo y₀ v h =
      2 * binaryTargetScore Xo y₀ v h - ∑ p : ActiveConstraint Xo Bool y₀, v p := by
  simpa using pricingMarginScore_bool_eq_of_sum_eq Xo y₀ v h 1 hnorm

/-- Maximizing `pricingMarginScore` iff maximizing `binaryTargetScore` across any constant-sum `c`
binary learners (`h_{\mathrm{true}}(x) + h_{\mathrm{false}}(x) = c` on `Xo`). -/
theorem pricingMarginScore_bool_le_iff_binaryTargetScore_le_of_sum_eq (Xo : Finset X)
    (y₀ : X → Bool) (v : ActiveConstraint Xo Bool y₀ → ℝ) {h₁ h₂ : Learner X Bool} (c : ℝ)
    (hsum₁ : ∀ x ∈ Xo, h₁.score x true + h₁.score x false = c)
    (hsum₂ : ∀ x ∈ Xo, h₂.score x true + h₂.score x false = c) :
    pricingMarginScore Xo y₀ v h₁ ≤ pricingMarginScore Xo y₀ v h₂ ↔
      binaryTargetScore Xo y₀ v h₁ ≤ binaryTargetScore Xo y₀ v h₂ := by
  rw [pricingMarginScore_bool_eq_of_sum_eq Xo y₀ v h₁ c hsum₁,
    pricingMarginScore_bool_eq_of_sum_eq Xo y₀ v h₂ c hsum₂]
  constructor <;> intro h <;> linarith

/-- Maximizing `pricingMarginScore` iff maximizing `binaryTargetScore` on normalized learners. -/
theorem pricingMarginScore_bool_le_iff_binaryTargetScore_le (Xo : Finset X) (y₀ : X → Bool)
    (v : ActiveConstraint Xo Bool y₀ → ℝ) {h₁ h₂ : Learner X Bool}
    (hnorm₁ : ∀ x ∈ Xo, h₁.score x true + h₁.score x false = 1)
    (hnorm₂ : ∀ x ∈ Xo, h₂.score x true + h₂.score x false = 1) :
    pricingMarginScore Xo y₀ v h₁ ≤ pricingMarginScore Xo y₀ v h₂ ↔
      binaryTargetScore Xo y₀ v h₁ ≤ binaryTargetScore Xo y₀ v h₂ :=
  pricingMarginScore_bool_le_iff_binaryTargetScore_le_of_sum_eq Xo y₀ v 1 hnorm₁ hnorm₂
/-- Every improving learner `h ∈ ℒ(ens)` lies strictly outside the current ensemble `ens`. -/
theorem improving_notMem_ens {Xo : Set X} {y₀ : X → Y} {family ens : Set (Learner X Y)}
    {h : Learner X Y} (hh : h ∈ improvingLearnerSet Xo y₀ family ens) : h ∉ ens :=
  fun hm ↦ lt_irrefl _ (Set.insert_eq_of_mem hm ▸ (mem_improvingLearnerSet_iff.mp hh).2)
/-- **Finite outer-loop termination**: augmenting `ens` by `h k ∈ ℒ(ens k)` inside a finite
`family` increases `(ens k).card` by `1` per step and satisfies `T ≤ family.card - (ens 0).card`. -/
theorem columnGeneration_outer_steps_le_card_sub {Xo : Set X} {y₀ : X → Y}
    {family : Finset (Learner X Y)} {ens : ℕ → Finset (Learner X Y)} {h : ℕ → Learner X Y}
    {T : ℕ} (h0 : ens 0 ⊆ family)
    (himp : ∀ k < T, h k ∈ improvingLearnerSet Xo y₀ (↑family) (↑(ens k)))
    (hstep : ∀ k < T, (ens (k + 1) : Set (Learner X Y)) = insert (h k) ↑(ens k)) :
    T ≤ family.card - (ens 0).card ∧ (ens T).card = (ens 0).card + T ∧ ens T ⊆ family := by
  classical
  have hind : ∀ k ≤ T, (ens k).card = (ens 0).card + k ∧ ens k ⊆ family := fun k hk ↦ by
    induction k with
    | zero => exact ⟨Nat.add_zero _, h0⟩
    | succ k ih =>
      have hk_lt : k < T := Nat.lt_of_succ_le hk; obtain ⟨hcard, hsub⟩ := ih hk_lt.le
      have hhk := himp k hk_lt
      have hnot : h k ∉ ens k := fun hm ↦ improving_notMem_ens hhk (Finset.mem_coe.mpr hm)
      have hins : ens (k + 1) = insert (h k) (ens k) :=
        Finset.coe_inj.mp ((hstep k hk_lt).trans (Finset.coe_insert (h k) (ens k)).symm)
      rw [hins, Finset.card_insert_of_notMem hnot, hcard, Nat.add_assoc]
      exact ⟨rfl, Finset.insert_subset (Finset.mem_coe.mp (mem_improvingLearnerSet_iff.mp hhk).1)
        hsub⟩
  obtain ⟨hcard, hsub⟩ := hind T le_rfl
  exact ⟨Nat.le_sub_of_add_le' (hcard ▸ Finset.card_le_card hsub), hcard, hsub⟩
end BinaryAndTermination
end Papers.arxiv_2605_06278
