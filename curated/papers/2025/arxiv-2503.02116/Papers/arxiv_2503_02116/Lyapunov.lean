module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Verma, Soheil Mohajer, Behrouz
   Touri, "Multi-Agent Fact Checking", arXiv:2503.02116 (v1), https://arxiv.org/abs/2503.02116.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02116.MeanField
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Calculus.Sard.OutermostStratum
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Kullback–Leibler Lyapunov Function, Boundary Analysis, and Sublevel Compactness

Formalization in Lean 4 under standard Lean axioms of the Kullback–Leibler divergence Lyapunov
candidate, interior and singly-extreme boundary gradient identities, known interior equilibria,
boundary equilibrium characterization, non-closedness of open-cube sublevel sets, compact extended
sublevel sets, compact equilibrium locus, and Morse–Sard empty-interior property from Verma,
Mohajer, and Touri, "Multi-Agent Fact Checking" (`arXiv:2503.02116v1`).

## Main declarations

* KL divergence and boundary derivatives: `lyapunovKL`, `lyapunovConst`,
  `klDiv_outputMeasure_eq_ofReal_lyapunovKL`, `klDiv_outputMeasure_eq_top_of_zero_pos`,
  `contDiffOn_lyapunovKL`, `tendsto_lyapunovKL_inward_slope_of_mem_boundarySetAt`.
* Coordinate gradient and interior equilibria: `meanField_eq_neg_mul_gradient_of_mem_extendedCube`,
  `gradient_lyapunovKL_apply_of_mem_openCube`,
  `inner_gradient_lyapunovKL_meanField_of_mem_openCube`,
  `inner_gradient_lyapunovKL_meanField_eq_zero_iff_of_mem_openCube`,
  `self_mem_interiorEquilibriumSet`, `one_sub_mem_interiorEquilibriumSet`,
  `const_half_mem_interiorEquilibriumSet`.
* Boundary cross-entropy, equilibria, and sublevel non-closedness: `binaryCrossEntropy`,
  `lyapunovKL_eq_of_mem_boundarySetAt`, `meanField_apply_ne_of_mem_boundarySetAt`,
  `meanField_eq_neg_mul_gradient_of_mem_boundarySet`,
  `meanField_eq_zero_iff_mem_boundaryEquilibriumSet`, `equilibriumSet_eq_zeroLocus`,
  `minBoundaryLyapunovLevel`, `not_isClosed_openCube_sublevelSet`.
* Extended Lyapunov assumptions and Sard property: `sublevelSet`, `isCompact_sublevelSet`,
  `fderiv_lyapunovKL_smoothMeanField_lt_zero`, `equilibriumPolytope`, `isCompact_equilibriumSet`,
  `lyapunovEquilibriumBound`, `exists_lyapunov_upper_bound_on_equilibriumSet`,
  `interior_image_equilibriumSet_eq_empty`, `interior_closure_image_equilibriumSet_eq_empty`.

## Source correspondence

* Section 5.2, Def. 2 (`main.tex:499-502`), Eqs. (18)–(19), and `main.tex:530-538`:
  `lyapunovKL`, `lyapunovConst`,
  `klDiv_outputMeasure_eq_ofReal_lyapunovKL`, `klDiv_outputMeasure_eq_top_of_zero_pos`,
  `lyapunovKL_nonneg`, `lyapunovKL_self`, `lyapunovKL_eq_sub_sum`, `contDiffOn_lyapunovKL`,
  `hasDerivAt_lyapunovKL_line_of_mem_boundarySetAt`,
  `eventually_add_inward_mem_openCube_of_mem_boundarySetAt`,
  `tendsto_lyapunovKL_inward_slope_of_mem_boundarySetAt`.
* Section 5.2, Theorem 3, Appendix C (`main.tex:729-770`), and
  Section 4 (`main.tex:399-400`): `fderiv_log_outputProb_single_of_mem_openCube`,
  `gradient_lyapunovKL_apply_of_mem_openCube`,
  `inner_gradient_lyapunovKL_meanField_of_mem_openCube`,
  `inner_gradient_lyapunovKL_meanField_eq_zero_iff_of_mem_openCube`,
  `indistinguishableSet_subset_interiorEquilibriumSet`, `self_mem_interiorEquilibriumSet`,
  `one_sub_mem_interiorEquilibriumSet`, `const_half_mem_interiorEquilibriumSet`.
* Section 5.3, Lemma 4, Corollary 1 (`main.tex:582-584`),
  `main.tex:591-595`, and Appendix D (`\label{appendix:proof_extreme}`, `main.tex:774-845`):
  `binaryCrossEntropy`, `binaryCrossEntropy_self_le`, `lyapunovKL_eq_of_mem_boundarySetAt`,
  `meanField_apply_eq_zero_of_mem_boundarySetAt`, `meanField_apply_ne_of_mem_boundarySetAt`,
  `meanField_eq_neg_mul_gradient_of_mem_boundarySet`,
  `meanField_eq_zero_iff_mem_boundaryEquilibriumSet`, `equilibriumSet_eq_zeroLocus`,
  `minBoundaryLyapunovLevel`, `not_isClosed_openCube_sublevelSet`.
* Section 5.3, Lemma 5 and Appendix D (`main.tex:850-899`):
  `sublevelSet`, `inner_gradient_lyapunovKL_meanField_le_zero`,
  `inner_gradient_lyapunovKL_meanField_eq_zero_iff`, `fderiv_lyapunovKL_smoothMeanField_lt_zero`,
  `isCompact_sublevelSet`, `equilibriumPolytope`, `isClosed_equilibriumSet`,
  `isCompact_equilibriumSet`, `lyapunovEquilibriumBound`,
  `exists_lyapunov_upper_bound_on_equilibriumSet`, `interior_image_equilibriumSet_eq_empty`,
  `interior_closure_image_equilibriumSet_eq_empty`.

## Formalization Notes

* Eq. (19) (`\label{eq:gx_extend}`, `arXiv:2503.02116v1`) omits `1 / 2` before the off-boundary
  product, summing to `2` (`sum_unnormalizedBoundaryProb_eq_two`), whereas Appendix D
  (`main.tex:783`) and Lemma 4(i) (`main.tex:571`) include `1 / 2`.
* Lemma 4(iii) (`\label{lem:Vvalue_extremepoint}`, `main.tex:577, 852`) omits `-` in
  `f_j(x) = -x_j (1 - x_j) ∂V(x)/∂x_j` derived in its proof (`main.tex:834-844`); refuted in
  `exists_boundarySet_meanField_ne_pos_mul_gradient` and repaired in
  `meanField_eq_neg_mul_gradient_of_mem_boundarySet`.
-/

public section
open Filter Finset Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2503_02116

variable {n : ℕ}

/-! ### Discrete Kullback–Leibler Divergence and Lyapunov Candidate -/

/-- Kullback–Leibler Lyapunov candidate `V(x) = D_KL(g_π ‖ g_x)` for true parameter `π`. -/
noncomputable def lyapunovKL (π x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  InformationTheory.discreteKLDiv (outputProb π) (outputProb x)
/-- Definitional unfolding lemma for `lyapunovKL`. -/
theorem lyapunovKL_def (π x : EuclideanSpace ℝ (Fin n)) :
    lyapunovKL π x = InformationTheory.discreteKLDiv (outputProb π) (outputProb x) := by rfl

/-- Negative-entropy offset constant `C_π = ∑ r, g_π(r) log g_π(r)` of `outputProb π`. -/
noncomputable def lyapunovConst (π : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ r : Verdict n, outputProb π r * Real.log (outputProb π r)
/-- Definitional unfolding lemma for `lyapunovConst`. -/
theorem lyapunovConst_def (π : EuclideanSpace ℝ (Fin n)) :
    lyapunovConst π = ∑ r : Verdict n, outputProb π r * Real.log (outputProb π r) := by rfl

/-- On `extendedCube n`, `klDiv` on `outputMeasure` equals `ENNReal.ofReal (lyapunovKL π x)`. -/
theorem klDiv_outputMeasure_eq_ofReal_lyapunovKL {π x : EuclideanSpace ℝ (Fin n)}
    (hπ : π ∈ closedCube n) (hx : x ∈ extendedCube n) :
    InformationTheory.klDiv (outputMeasure π hπ)
        (outputMeasure x (extendedCube_subset_closedCube n hx)) =
      ENNReal.ofReal (lyapunovKL π x) := by
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton (fun r ↦ by
      rw [outputMeasure_singleton, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact outputProb_pos_of_mem_extendedCube hx r),
    lyapunovKL_def, InformationTheory.discreteKLDiv_eq_sum]
  congr 1; simp only [outputMeasure_real_singleton, probReal_univ, add_sub_cancel_right]

/-- If `outputProb x r = 0` and `0 < outputProb π r`, `klDiv` on `outputMeasure` equals `⊤`. -/
theorem klDiv_outputMeasure_eq_top_of_zero_pos {π x : EuclideanSpace ℝ (Fin n)}
    (hπ : π ∈ closedCube n) (hx : x ∈ closedCube n)
    (h : ∃ r : Verdict n, outputProb x r = 0 ∧ 0 < outputProb π r) :
    InformationTheory.klDiv (outputMeasure π hπ) (outputMeasure x hx) = ⊤ := by
  refine InformationTheory.klDiv_of_not_ac fun hac ↦ ?_
  obtain ⟨r, hxr, hπr⟩ := h
  have hπ0 := hac (by simp [hxr] : outputMeasure x hx {r} = 0)
  rw [outputMeasure_singleton, ENNReal.ofReal_eq_zero] at hπ0; linarith

/-- Nonnegativity `0 ≤ lyapunovKL π x` for `π ∈ closedCube n` and `x ∈ extendedCube n`. -/
theorem lyapunovKL_nonneg {π x : EuclideanSpace ℝ (Fin n)}
    (hπ : π ∈ closedCube n) (hx : x ∈ extendedCube n) : 0 ≤ lyapunovKL π x :=
  InformationTheory.discreteKLDiv_nonneg (outputProb_nonneg_of_mem_closedCube hπ)
    (outputProb_nonneg_of_mem_closedCube (extendedCube_subset_closedCube n hx))
    (sum_outputProb_eq_one π) (sum_outputProb_eq_one x)
    (fun r h0 ↦ absurd h0 (outputProb_pos_of_mem_extendedCube hx r).ne')

/-- Self-divergence `lyapunovKL π π` vanishes. -/
@[simp, grind =] theorem lyapunovKL_self (π : EuclideanSpace ℝ (Fin n)) : lyapunovKL π π = 0 := by
  rw [lyapunovKL_def, InformationTheory.discreteKLDiv_self]

/-- Decomposition `V(x) = C_π - ∑ r, g_π(r) log g_x(r)` on `smoothDomain n`. -/
theorem lyapunovKL_eq_sub_sum (π : EuclideanSpace ℝ (Fin n)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ smoothDomain n) :
    lyapunovKL π x =
      lyapunovConst π - ∑ r : Verdict n, outputProb π r * Real.log (outputProb x r) := by
  rw [lyapunovKL_def, InformationTheory.discreteKLDiv_def, lyapunovConst_def,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  split_ifs with hπr
  · simp [hπr]
  · rw [Real.log_div hπr ((mem_smoothDomain_iff.1 hx) r).ne']; ring

/-- `lyapunovKL π` is smooth (`C^ω`) on the open set `smoothDomain n`. -/
theorem contDiffOn_lyapunovKL (π : EuclideanSpace ℝ (Fin n)) :
    ContDiffOn ℝ ⊤ (lyapunovKL π) (smoothDomain n) :=
  (contDiffOn_const.sub (ContDiffOn.sum fun r _ ↦ contDiffOn_const.mul
    ((contDiff_outputProb r).contDiffOn.log fun _ hx ↦ ((mem_smoothDomain_iff.1 hx) r).ne'))).congr
    fun _ hx ↦ lyapunovKL_eq_sub_sum π hx

private lemma hasDerivAt_line_single (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j 1) 0 := by
  simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ)) |>.const_add x

private lemma hasDerivAt_comp_line_single {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hV : DifferentiableAt ℝ V x) (j : Fin n) :
    HasDerivAt (fun t : ℝ ↦ V (x + t • EuclideanSpace.single j 1))
      (fderiv ℝ V x (EuclideanSpace.single j 1)) 0 :=
  (show HasFDerivAt V (fderiv ℝ V x) (x + (0 : ℝ) • EuclideanSpace.single j 1) by
    simpa using hV.hasFDerivAt).comp_hasDerivAt 0 (hasDerivAt_line_single x j)

private lemma gradient_apply_eq_fderiv_single (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    gradient V x j = fderiv ℝ V x (EuclideanSpace.single j 1) := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right]; simp

/-- Directional derivative of `lyapunovKL π` at `x ∈ boundarySetAt n i` along `e_j`. -/
theorem hasDerivAt_lyapunovKL_line_of_mem_boundarySetAt (π : EuclideanSpace ℝ (Fin n))
    {i : Fin n} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ boundarySetAt n i) (j : Fin n) :
    HasDerivAt (fun h : ℝ ↦ lyapunovKL π (x + h • EuclideanSpace.single j 1))
      (gradient (lyapunovKL π) x j) 0 := by
  have hx_sm := extendedCube_subset_smoothDomain n
    (boundarySet_subset_extendedCube n (boundarySetAt_subset_boundarySet n i hx))
  rw [gradient_apply_eq_fderiv_single]
  exact hasDerivAt_comp_line_single (((contDiffOn_lyapunovKL π).contDiffAt
    ((isOpen_smoothDomain n).mem_nhds hx_sm)).differentiableAt (by simp)) j

/-- Moving inward from `x ∈ boundarySetAt n i` enters `openCube n` for small `h > 0`. -/
theorem eventually_add_inward_mem_openCube_of_mem_boundarySetAt {i : Fin n}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ boundarySetAt n i) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      x + ((if x i = 0 then (1 : ℝ) else -1) * h) • EuclideanSpace.single i 1 ∈ openCube n := by
  obtain ⟨hxi, hx_other⟩ := mem_boundarySetAt_iff.1 hx
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h ⟨hh0, hh1⟩
  rw [mem_openCube_iff]; intro j
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  by_cases hji : j = i
  · subst hji; rcases hxi with h0 | h1 <;> [simp [h0, hh0, hh1]; simp [h1, hh0, hh1]]
  · simp [hji, hx_other j hji]

/-- One-sided inward slope of `lyapunovKL π` at `x ∈ boundarySetAt n i` tends to `∇V(x)_i`. -/
theorem tendsto_lyapunovKL_inward_slope_of_mem_boundarySetAt (π : EuclideanSpace ℝ (Fin n))
    {i : Fin n} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ boundarySetAt n i) :
    Tendsto (fun h : ℝ ↦
      (lyapunovKL π (x + ((if x i = 0 then (1 : ℝ) else -1) * h) • EuclideanSpace.single i 1) -
        lyapunovKL π x) / ((if x i = 0 then (1 : ℝ) else -1) * h))
      (𝓝[>] 0) (𝓝 (gradient (lyapunovKL π) x i)) := by
  set s : ℝ := if x i = 0 then 1 else -1
  have hs_ne : s ≠ 0 := by dsimp [s]; split_ifs <;> norm_num
  have hmul : Tendsto (fun h : ℝ ↦ s * h) (𝓝[>] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
    ⟨by simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul s).mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with h hh
      exact mul_ne_zero hs_ne (Set.mem_Ioi.1 hh).ne'⟩
  simpa [Function.comp_def, zero_smul, add_zero, smul_eq_mul, div_eq_inv_mul] using
    (hasDerivAt_iff_tendsto_slope_zero.1
      (hasDerivAt_lyapunovKL_line_of_mem_boundarySetAt π hx i)).comp hmul

/-! ### Exact Coordinate Gradient Formula, Interior Lyapunov Theorem, and Known Equilibria -/

private lemma mul_fderiv_negBranchProb_single (r : Verdict n) (x : EuclideanSpace ℝ (Fin n))
    (j : Fin n) :
    x j * (1 - x j) * fderiv ℝ (fun y ↦ negBranchProb r y) x (EuclideanSpace.single j 1) =
      ((1 + signOfBool (r j)) / 2 - x j) * negBranchProb r x := by
  set P : ℝ := ∏ k ∈ Finset.univ.erase j, if r k then x k else 1 - x k
  have hline_d : HasDerivAt (fun t : ℝ ↦ negBranchProb r (x + t • EuclideanSpace.single j 1))
      (signOfBool (r j) * P) 0 := by
    have heq : (fun t : ℝ ↦ negBranchProb r (x + t • EuclideanSpace.single j 1)) =
        fun t : ℝ ↦ (if r j then x j + t else 1 - (x j + t)) * P := by
      ext t; rw [negBranchProb_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      exact congrArg₂ (· * ·) (by simp [PiLp.add_apply, PiLp.smul_apply])
        (Finset.prod_congr rfl fun k hk ↦ by
          simp [PiLp.add_apply, PiLp.smul_apply, Finset.ne_of_mem_erase hk])
    rw [heq]; cases r j <;> simp only [Bool.false_eq_true, ↓reduceIte, signOfBool_false,
      signOfBool_true]
    · simpa using (((hasDerivAt_id (0 : ℝ)).const_add (x j)).const_sub 1).mul_const P
    · simpa using ((hasDerivAt_id (0 : ℝ)).const_add (x j)).mul_const P
  rw [(hasDerivAt_comp_line_single ((contDiff_negBranchProb r).differentiable (by simp) x) j).unique
    hline_d, negBranchProb_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  cases r j <;> simp [P] <;> ring

private lemma mul_fderiv_log_outputProb_single (r : Verdict n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ smoothDomain n) (j : Fin n) :
    x j * (1 - x j) *
      fderiv ℝ (fun y ↦ Real.log (outputProb y r)) x (EuclideanSpace.single j 1) =
      smoothUpdateField r x j := by
  have hp := hasDerivAt_comp_line_single ((contDiff_posBranchProb r).differentiable (by simp) x) j
  have hn := hasDerivAt_comp_line_single ((contDiff_negBranchProb r).differentiable (by simp) x) j
  have hx_ne : outputProb x r ≠ 0 := ((mem_smoothDomain_iff.1 hx) r).ne'
  have hlog := (((hp.fun_add hn).div_const 2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ outputProb_def _ r)).log (by simpa using hx_ne)
  simp only [zero_smul, add_zero] at hlog
  rw [(hasDerivAt_comp_line_single
      (((contDiff_outputProb r).differentiable (by simp) x).log hx_ne) j).unique hlog,
    smoothUpdateField_apply]
  have h1 : x j * (1 - x j) * fderiv ℝ (fun y ↦ posBranchProb r y) x (EuclideanSpace.single j 1) =
      ((1 - signOfBool (r j)) / 2 - x j) * posBranchProb r x := by
    simpa only [negBranchProb_not, signOfBool_not, ← sub_eq_add_neg] using
      mul_fderiv_negBranchProb_single (fun k ↦ !r k) x j
  have h2 := mul_fderiv_negBranchProb_single r x j
  have hout_eq : posBranchProb r x + negBranchProb r x = 2 * outputProb x r := by
    rw [outputProb_def]; ring
  field_simp [hx_ne, mul_ne_zero two_ne_zero hx_ne]
  linear_combination 2 * h1 + 2 * h2 + (1 - 2 * x j) * hout_eq

/-- Coordinate gradient identity for `smoothMeanField` on `smoothDomain n`. -/
theorem smoothMeanField_eq_neg_mul_gradient_of_mem_smoothDomain (π : EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ smoothDomain n) (j : Fin n) :
    smoothMeanField π x j = -x j * (1 - x j) * gradient (lyapunovKL π) x j := by
  let φ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • EuclideanSpace.single j 1
  have hev : (fun t ↦ lyapunovKL π (φ t)) =ᶠ[𝓝 0] fun t ↦
      lyapunovConst π - ∑ r : Verdict n, outputProb π r * Real.log (outputProb (φ t) r) :=
    ((hasDerivAt_line_single x j).continuousAt.eventually
      ((isOpen_smoothDomain n).mem_nhds (by simpa [φ] using hx))).mono
      fun _ ht ↦ lyapunovKL_eq_sub_sum π ht
  have hsum_d := HasDerivAt.fun_sum (u := Finset.univ) fun r _ ↦ (hasDerivAt_comp_line_single
    (((contDiff_outputProb r).differentiable (by simp) x).log
      ((mem_smoothDomain_iff.1 hx) r).ne') j).const_mul (outputProb π r)
  have hV_d := hasDerivAt_comp_line_single (((contDiffOn_lyapunovKL π).contDiffAt
    ((isOpen_smoothDomain n).mem_nhds hx)).differentiableAt (by simp)) j
  rw [gradient_apply_eq_fderiv_single,
    hV_d.unique ((hsum_d.const_sub (lyapunovConst π)).congr_of_eventuallyEq hev),
    smoothMeanField_apply]
  have hmul : -x j * (1 - x j) * -(∑ r : Verdict n, outputProb π r *
      fderiv ℝ (fun y ↦ Real.log (outputProb y r)) x (EuclideanSpace.single j 1)) =
      ∑ r : Verdict n, outputProb π r * (x j * (1 - x j) *
        fderiv ℝ (fun y ↦ Real.log (outputProb y r)) x (EuclideanSpace.single j 1)) := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hmul]; exact Finset.sum_congr rfl fun r _ ↦ by rw [mul_fderiv_log_outputProb_single r hx j]

/-- Coordinate gradient identity `f_j(x) = -x_j (1 - x_j) ∂V(x)/∂x_j` on `extendedCube n`. -/
theorem meanField_eq_neg_mul_gradient_of_mem_extendedCube (π : EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ extendedCube n) (j : Fin n) :
    meanField π x j = -x j * (1 - x j) * gradient (lyapunovKL π) x j := by
  rw [meanField_eq_smooth π hx]
  exact smoothMeanField_eq_neg_mul_gradient_of_mem_smoothDomain π
    (extendedCube_subset_smoothDomain n hx) j

/-- Partial derivative of `log g_x(r)` on `openCube n` equals `f̃_i(r, x) / (x_i (1 - x_i))`. -/
theorem fderiv_log_outputProb_single_of_mem_openCube (r : Verdict n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ openCube n) (i : Fin n) :
    fderiv ℝ (fun y ↦ Real.log (outputProb y r)) x (EuclideanSpace.single i 1) =
      stochasticUpdateField r x i / (x i * (1 - x i)) := by
  have hx_ext := openCube_subset_extendedCube n hx
  have hmul := mul_fderiv_log_outputProb_single r (extendedCube_subset_smoothDomain n hx_ext) i
  rw [← stochasticUpdateField_eq_smooth hx_ext] at hmul
  obtain ⟨hi0, hi1⟩ := mem_openCube_iff.1 hx i
  rw [eq_div_iff (mul_pos hi0 (sub_pos.2 hi1)).ne', mul_comm]; exact hmul

/-- Coordinate gradient formula `∇V(x)_i = -f_i(x) / (x_i (1 - x_i))` on `openCube n`. -/
theorem gradient_lyapunovKL_apply_of_mem_openCube (π : EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ openCube n) (i : Fin n) :
    gradient (lyapunovKL π) x i = -meanField π x i / (x i * (1 - x i)) := by
  have h := meanField_eq_neg_mul_gradient_of_mem_extendedCube π
    (openCube_subset_extendedCube n hx) i
  obtain ⟨hi0, hi1⟩ := mem_openCube_iff.1 hx i
  rw [eq_div_iff (mul_pos hi0 (sub_pos.2 hi1)).ne']; linarith

/-- On all of `extendedCube n`, `⟨∇V(x), f(x)⟩ ≤ 0`. -/
theorem inner_gradient_lyapunovKL_meanField_le_zero (π : EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ extendedCube n) :
    inner ℝ (gradient (lyapunovKL π) x) (meanField π x) ≤ 0 := by
  rw [PiLp.inner_apply]; refine Finset.sum_nonpos fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial,
    meanField_eq_neg_mul_gradient_of_mem_extendedCube π hx i]
  obtain ⟨hi0, hi1⟩ := mem_closedCube_iff.1 (extendedCube_subset_closedCube n hx) i
  nlinarith [mul_nonneg hi0 (sub_nonneg.2 hi1), sq_nonneg (gradient (lyapunovKL π) x i)]

private lemma inner_gradient_lyapunovKL_meanField_eq_zero_iff_meanField_eq_zero
    (π : EuclideanSpace ℝ (Fin n)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ extendedCube n) :
    inner ℝ (gradient (lyapunovKL π) x) (meanField π x) = 0 ↔ meanField π x = 0 := by
  have hterm_le : ∀ i : Fin n,
      inner ℝ (gradient (lyapunovKL π) x i) (meanField π x i) ≤ 0 := fun i ↦ by
    simp only [RCLike.inner_apply, conj_trivial,
      meanField_eq_neg_mul_gradient_of_mem_extendedCube π hx i]
    obtain ⟨hi0, hi1⟩ := mem_closedCube_iff.1 (extendedCube_subset_closedCube n hx) i
    nlinarith [mul_nonneg hi0 (sub_nonneg.2 hi1), sq_nonneg (gradient (lyapunovKL π) x i)]
  rw [PiLp.inner_apply, ← neg_eq_zero, ← Finset.sum_neg_distrib,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ neg_nonneg.2 (hterm_le i), PiLp.ext_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [Finset.mem_univ, true_implies, neg_eq_zero, RCLike.inner_apply, conj_trivial,
    PiLp.zero_apply]
  refine ⟨fun h ↦ (mul_eq_zero.1 h).elim id fun hg0 ↦ ?_, fun h ↦ by rw [h, zero_mul]⟩
  rw [meanField_eq_neg_mul_gradient_of_mem_extendedCube π hx i, hg0, mul_zero]

/-- On `openCube n`, the directional derivative `⟨∇V(x), f(x)⟩` is nonpositive. -/
theorem inner_gradient_lyapunovKL_meanField_of_mem_openCube (π : EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ openCube n) :
    inner ℝ (gradient (lyapunovKL π) x) (meanField π x) ≤ 0 :=
  inner_gradient_lyapunovKL_meanField_le_zero π (openCube_subset_extendedCube n hx)

/-- On `openCube n`, `⟨∇V(x), f(x)⟩ = 0` if and only if `x ∈ interiorEquilibriumSet π`. -/
theorem inner_gradient_lyapunovKL_meanField_eq_zero_iff_of_mem_openCube
    (π : EuclideanSpace ℝ (Fin n)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ openCube n) :
    inner ℝ (gradient (lyapunovKL π) x) (meanField π x) = 0 ↔ x ∈ interiorEquilibriumSet π := by
  rw [inner_gradient_lyapunovKL_meanField_eq_zero_iff_meanField_eq_zero π
    (openCube_subset_extendedCube n hx), mem_interiorEquilibriumSet_iff, and_iff_right hx]

/-- Every parameter `x ∈ indistinguishableSet π` is an interior equilibrium of `meanField π`. -/
theorem indistinguishableSet_subset_interiorEquilibriumSet (π : EuclideanSpace ℝ (Fin n)) :
    indistinguishableSet π ⊆ interiorEquilibriumSet π := by
  intro x hx; obtain ⟨hx_open, hprob⟩ := mem_indistinguishableSet_iff.1 hx
  refine mem_interiorEquilibriumSet_iff.2 ⟨hx_open, ?_⟩
  have hpi_eq : outputProb π = outputProb x := funext fun r ↦ (hprob r).symm
  have hV0 : lyapunovKL π x = 0 := by
    rw [lyapunovKL_def, hpi_eq, InformationTheory.discreteKLDiv_self]
  have hmin : IsLocalMin (lyapunovKL π) x :=
    Filter.eventually_of_mem ((isOpen_openCube n).mem_nhds hx_open) fun y hy ↦ by
      rw [hV0, lyapunovKL_def, hpi_eq, ← lyapunovKL_def]
      exact lyapunovKL_nonneg (openCube_subset_closedCube n hx_open)
        (openCube_subset_extendedCube n hy)
  ext i; rw [PiLp.zero_apply,
    meanField_eq_neg_mul_gradient_of_mem_extendedCube π (openCube_subset_extendedCube n hx_open) i,
    gradient_apply_eq_fderiv_single, hmin.fderiv_eq_zero, zero_apply, mul_zero]

/-- For `π ∈ openCube n`, the true parameter `π` belongs to `interiorEquilibriumSet π`. -/
theorem self_mem_interiorEquilibriumSet {π : EuclideanSpace ℝ (Fin n)} (hπ : π ∈ openCube n) :
    π ∈ interiorEquilibriumSet π :=
  indistinguishableSet_subset_interiorEquilibriumSet π (self_mem_indistinguishableSet hπ)

/-- For `π ∈ openCube n`, the flipped parameter `1 - π` belongs to `interiorEquilibriumSet π`. -/
theorem one_sub_mem_interiorEquilibriumSet {π : EuclideanSpace ℝ (Fin n)} (hπ : π ∈ openCube n) :
    (WithLp.toLp 2 fun i ↦ 1 - π i) ∈ interiorEquilibriumSet π :=
  indistinguishableSet_subset_interiorEquilibriumSet π (one_sub_mem_indistinguishableSet hπ)

/-- The uninformative center point `(1 / 2, …, 1 / 2)` belongs to `interiorEquilibriumSet π`. -/
theorem const_half_mem_interiorEquilibriumSet (π : EuclideanSpace ℝ (Fin n)) :
    (WithLp.toLp 2 fun _ : Fin n ↦ (1 / 2 : ℝ)) ∈ interiorEquilibriumSet π := by
  let c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ : Fin n ↦ (1 / 2 : ℝ)
  have hc : c ∈ openCube n := mem_openCube_iff.2 fun _ ↦ by norm_num [c]
  refine mem_interiorEquilibriumSet_iff.2 ⟨hc, ?_⟩
  have hbranch : ∀ r : Verdict n, negBranchProb r c = posBranchProb r c := fun r ↦ by
    rw [negBranchProb_def, posBranchProb_def]
    exact Finset.prod_congr rfl fun i _ ↦ by cases r i <;> norm_num [c]
  ext i; rw [PiLp.zero_apply, meanField_apply]; refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [stochasticUpdateField_apply,
    likelihoodRatioFactor_eq_div_of_mem_extendedCube (openCube_subset_extendedCube n hc),
    hbranch r, sub_self, zero_div, zero_mul, add_zero]; norm_num [c]

/-! ### Singly-Extreme Boundary Behavior, Binary Cross-Entropy, and Source Discrepancy Witnesses -/

/-- Binary cross-entropy `H_a(x) = -a log x - (1 - a) log (1 - x)`. -/
noncomputable def binaryCrossEntropy (a x : ℝ) : ℝ := -a * Real.log x - (1 - a) * Real.log (1 - x)
/-- Definitional unfolding lemma for `binaryCrossEntropy`. -/
theorem binaryCrossEntropy_def (a x : ℝ) :
    binaryCrossEntropy a x = -a * Real.log x - (1 - a) * Real.log (1 - x) := by rfl

/-- Gibbs' inequality `H_a(a) ≤ H_a(x)` for `a ∈ [0, 1]` and `x ∈ (0, 1)`. -/
theorem binaryCrossEntropy_self_le {a x : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hx0 : 0 < x)
    (hx1 : x < 1) : binaryCrossEntropy a a ≤ binaryCrossEntropy a x := by
  have hx1' : 0 < 1 - x := sub_pos.2 hx1
  rcases eq_or_lt_of_le ha0 with rfl | ha0_pos
  · simp [binaryCrossEntropy_def]; linarith [Real.log_nonpos hx1'.le (by linarith)]
  rcases eq_or_lt_of_le ha1 with rfl | ha1_lt
  · simp [binaryCrossEntropy_def]; linarith [Real.log_nonpos hx0.le hx1.le]
  have ha1' : 0 < 1 - a := sub_pos.2 ha1_lt
  have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx0 ha0_pos)) ha0_pos.le
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx1' ha1')) ha1'.le
  rw [Real.log_div hx0.ne' ha0_pos.ne'] at h1; rw [Real.log_div hx1'.ne' ha1'.ne'] at h2
  have hc1 : a * (x / a - 1) = x - a := by field_simp [ha0_pos.ne']
  have hc2 : (1 - a) * ((1 - x) / (1 - a) - 1) = a - x := by field_simp [ha1'.ne']; ring
  rw [binaryCrossEntropy_def, binaryCrossEntropy_def]; linarith

private lemma sum_outputProb_ite_eq (π : EuclideanSpace ℝ (Fin n)) {i j : Fin n} (hij : i ≠ j)
    (u v : ℝ) : (∑ r : Verdict n, outputProb π r * (if r j = r i then u else v)) =
      agreementProb (π i) (π j) * u + (1 - agreementProb (π i) (π j)) * v := by
  let e : Verdict n ≃ Verdict n :=
    { toFun := fun r k ↦ !r k, invFun := fun r k ↦ !r k,
      left_inv := fun r ↦ funext fun k ↦ Bool.not_not (r k),
      right_inv := fun r ↦ funext fun k ↦ Bool.not_not (r k) }
  have hpair := sum_outputProb_filter_pair π hij; rw [Finset.sum_filter] at hpair
  have hnot := e.sum_comp (fun r ↦ if r i = true ∧ r j = true then outputProb π r else 0)
  simp only [e, Equiv.coe_fn_mk, outputProb_neg_verdict] at hnot
  have hfilt : (∑ r : Verdict n, if r i = r j then outputProb π r else 0) =
      agreementProb (π i) (π j) := by
    simp_rw [show ∀ r : Verdict n, (if r i = r j then outputProb π r else 0) =
      (if r i = true ∧ r j = true then outputProb π r else 0) +
        (if (!r i) = true ∧ (!r j) = true then outputProb π r else 0) from
      fun r ↦ by cases r i <;> cases r j <;> simp]
    rw [Finset.sum_add_distrib, hnot, hpair, agreementProb_def]; ring
  simp_rw [show ∀ r : Verdict n, outputProb π r * (if r j = r i then u else v) =
      (if r i = r j then outputProb π r else 0) * (u - v) + outputProb π r * v from
    fun r ↦ by cases r i <;> cases r j <;> simp <;> ring,
    Finset.sum_add_distrib, ← Finset.sum_mul, hfilt, sum_outputProb_eq_one π]; ring

private lemma outputProb_eq_prod_agreementProb_of_mem_boundarySetAt {i : Fin n}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ boundarySetAt n i) (r : Verdict n) :
    outputProb x r = (∏ k ∈ Finset.univ.erase i,
      if r k = r i then agreementProb (x i) (x k) else 1 - agreementProb (x i) (x k)) / 2 := by
  rw [outputProb_def, posBranchProb_eq_of_mem_boundarySetAt hx,
    negBranchProb_eq_of_mem_boundarySetAt hx]
  rcases (mem_boundarySetAt_iff.1 hx).1 with h0 | h1
  · rw [h0]; simp only [decide_true, agreementProb_zero_left]
    cases r i <;> [simp only [Bool.false_eq_true, ↓reduceIte, zero_add];
      simp only [↓reduceIte, add_zero]] <;>
      (congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_; cases r k <;> simp)
  · rw [h1]; simp only [show decide ((1 : ℝ) = 0) = false from decide_eq_false one_ne_zero,
      agreementProb_one_left]
    cases r i <;> [simp only [↓reduceIte, add_zero];
      simp only [Bool.true_eq_false, ↓reduceIte, zero_add]]
    congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_; cases r k <;> simp

/-- Cross-entropy formula for `lyapunovKL π x` at `x ∈ boundarySetAt n i`. -/
theorem lyapunovKL_eq_of_mem_boundarySetAt (π : EuclideanSpace ℝ (Fin n)) {i : Fin n}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ boundarySetAt n i) :
    lyapunovKL π x = lyapunovConst π + Real.log 2 + ∑ k ∈ Finset.univ.erase i,
      binaryCrossEntropy (agreementProb (π i) (π k)) (agreementProb (x i) (x k)) := by
  have hx_sm := extendedCube_subset_smoothDomain n
    (boundarySet_subset_extendedCube n (boundarySetAt_subset_boundarySet n i hx))
  obtain ⟨hxi, hx_other⟩ := mem_boundarySetAt_iff.1 hx
  have hne : ∀ (r : Verdict n), ∀ k ∈ Finset.univ.erase i,
      (if r k = r i then agreementProb (x i) (x k) else 1 - agreementProb (x i) (x k)) ≠ 0 :=
    fun r k hk ↦ by
      obtain ⟨hk0, hk1⟩ := hx_other k (Finset.ne_of_mem_erase hk)
      rcases hxi with h0 | h1 <;> split_ifs <;>
        [exact (by simp [h0, sub_pos.2 hk1] : (0 : ℝ) < _).ne';
         exact (by simp [h0, hk0] : (0 : ℝ) < _).ne';
         exact (by simp [h1, hk0] : (0 : ℝ) < _).ne';
         exact (by simp [h1, sub_pos.2 hk1] : (0 : ℝ) < _).ne']
  have hlog : ∀ r : Verdict n, Real.log (outputProb x r) = -Real.log 2 +
      ∑ k ∈ Finset.univ.erase i, (if r k = r i then Real.log (agreementProb (x i) (x k))
        else Real.log (1 - agreementProb (x i) (x k))) := fun r ↦ by
    rw [outputProb_eq_prod_agreementProb_of_mem_boundarySetAt hx r,
      Real.log_div (Finset.prod_ne_zero_iff.2 (hne r)) two_ne_zero, Real.log_prod (hne r)]
    simp only [apply_ite Real.log]; ring
  rw [lyapunovKL_eq_sub_sum π hx_sm]
  simp_rw [hlog, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_outputProb_eq_one π,
    one_mul, Finset.mul_sum]
  rw [Finset.sum_comm, show (∑ k ∈ Finset.univ.erase i, ∑ r : Verdict n, outputProb π r *
      (if r k = r i then Real.log (agreementProb (x i) (x k))
        else Real.log (1 - agreementProb (x i) (x k)))) =
      ∑ k ∈ Finset.univ.erase i,
        -binaryCrossEntropy (agreementProb (π i) (π k)) (agreementProb (x i) (x k)) from
    Finset.sum_congr rfl fun k hk ↦ by
      rw [sum_outputProb_ite_eq π (Finset.ne_of_mem_erase hk).symm, binaryCrossEntropy_def]; ring,
    Finset.sum_neg_distrib]; ring

/-- At `x ∈ boundarySetAt n i`, the `i`-th coordinate of `meanField π x` vanishes. -/
theorem meanField_apply_eq_zero_of_mem_boundarySetAt (π : EuclideanSpace ℝ (Fin n)) {i : Fin n}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ boundarySetAt n i) : meanField π x i = 0 := by
  rw [meanField_eq_neg_mul_gradient_of_mem_extendedCube π
    (boundarySet_subset_extendedCube n (boundarySetAt_subset_boundarySet n i hx)) i]
  rcases (mem_boundarySetAt_iff.1 hx).1 with h0 | h1 <;> [simp [h0]; simp [h1]]

/-- At `x ∈ boundarySetAt n i` and `j ≠ i`, `meanField π x j = h(π_i, h(x_i, π_j)) - x_j`. -/
theorem meanField_apply_ne_of_mem_boundarySetAt (π : EuclideanSpace ℝ (Fin n)) {i j : Fin n}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ boundarySetAt n i) (hj : j ≠ i) :
    meanField π x j = agreementProb (π i) (agreementProb (x i) (π j)) - x j := by
  obtain ⟨hxi, _⟩ := mem_boundarySetAt_iff.1 hx
  have hterm : ∀ r : Verdict n, stochasticUpdateField r x j =
      (if r j = r i then (if x i = 0 then (0 : ℝ) else 1)
        else (if x i = 0 then 1 else 0)) - x j := fun r ↦ by
    rw [stochasticUpdateField_apply, likelihoodRatioFactor_eq_of_mem_boundarySetAt hx]
    rcases hxi with h0 | h1 <;> [rw [h0]; rw [h1]] <;> cases r i <;> cases r j <;> simp
  rw [meanField_apply]
  simp_rw [hterm, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_outputProb_eq_one π,
    one_mul, sum_outputProb_ite_eq π hj.symm]
  rcases hxi with h0 | h1 <;> [simp [h0, one_sub_agreementProb]; simp [h1]]

/-- Repaired boundary gradient relation `f_j(x) = -x_j (1 - x_j) ∂V(x)/∂x_j` on `boundarySet n`. -/
theorem meanField_eq_neg_mul_gradient_of_mem_boundarySet (π : EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ boundarySet n) (j : Fin n) :
    meanField π x j = -x j * (1 - x j) * gradient (lyapunovKL π) x j :=
  meanField_eq_neg_mul_gradient_of_mem_extendedCube π (boundarySet_subset_extendedCube n hx) j

/-- On `boundarySet n`, `meanField π x = 0` holds if and only if `x ∈ boundaryEquilibriumSet π`. -/
theorem meanField_eq_zero_iff_mem_boundaryEquilibriumSet (π : EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ boundarySet n) :
    meanField π x = 0 ↔ x ∈ boundaryEquilibriumSet π := by
  obtain ⟨i, hxi⟩ := mem_boundarySet_iff.1 hx
  obtain ⟨hxi_ext, hxi_other⟩ := mem_boundarySetAt_iff.1 hxi
  have htarget : ∀ j : Fin n, agreementProb (π i) (agreementProb (x i) (π j)) =
      (1 - x i) * agreementProb (π i) (1 - π j) + x i * agreementProb (π i) (π j) := fun j ↦ by
    rcases hxi_ext with h0 | h1 <;> [simp [h0]; simp [h1]]
  refine ⟨fun hf0 ↦ mem_boundaryEquilibriumSet_iff.2 ⟨i, hx, hxi_ext, fun j hji ↦ ?_⟩,
    fun hmem ↦ ?_⟩
  · have hj := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hf0
    rw [PiLp.zero_apply, meanField_apply_ne_of_mem_boundarySetAt π hxi hji, htarget j] at hj
    linarith
  · obtain ⟨i', _, hxi', hxj'⟩ := mem_boundaryEquilibriumSet_iff.1 hmem
    have hii' : i' = i := by
      by_contra hne; obtain ⟨h0, h1⟩ := hxi_other i' hne; rcases hxi' with hc | hc <;> linarith
    cases hii'; ext j; rw [PiLp.zero_apply]
    by_cases hji : j = i
    · subst hji; exact meanField_apply_eq_zero_of_mem_boundarySetAt π hxi
    · rw [meanField_apply_ne_of_mem_boundarySetAt π hxi hji, htarget j, hxj' j hji, sub_self]

/-- `equilibriumSet π` is contained in `extendedCube n`. -/
theorem equilibriumSet_subset_extendedCube (π : EuclideanSpace ℝ (Fin n)) :
    equilibriumSet π ⊆ extendedCube n := fun _ hx ↦
  (mem_equilibriumSet_iff.1 hx).elim
    (fun h ↦ openCube_subset_extendedCube n (mem_interiorEquilibriumSet_iff.1 h).1)
    (fun h ↦ boundarySet_subset_extendedCube n (mem_boundaryEquilibriumSet_iff.1 h).choose_spec.1)

/-- The zero locus of `meanField π` on `extendedCube n` equals `equilibriumSet π`. -/
theorem equilibriumSet_eq_zeroLocus (π : EuclideanSpace ℝ (Fin n)) :
    {x ∈ extendedCube n | meanField π x = 0} = equilibriumSet π := by
  ext x; simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨hx, hf0⟩ ↦ (mem_extendedCube_iff.1 hx).elim
    (fun ho ↦ mem_equilibriumSet_iff.2 (Or.inl (mem_interiorEquilibriumSet_iff.2 ⟨ho, hf0⟩)))
    (fun hb ↦ mem_equilibriumSet_iff.2
      (Or.inr ((meanField_eq_zero_iff_mem_boundaryEquilibriumSet π hb).1 hf0))),
    fun hx ↦ ⟨equilibriumSet_subset_extendedCube π hx, ?_⟩⟩
  rcases mem_equilibriumSet_iff.1 hx with hint | hbd
  · exact (mem_interiorEquilibriumSet_iff.1 hint).2
  · exact (meanField_eq_zero_iff_mem_boundaryEquilibriumSet π
      (mem_boundaryEquilibriumSet_iff.1 hbd).choose_spec.1).2 hbd

/-- Minimum boundary Lyapunov level `M_min` across the `n` singly-extreme faces. -/
noncomputable def minBoundaryLyapunovLevel (π : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⨅ i : Fin n, (lyapunovConst π + Real.log 2 + ∑ k ∈ Finset.univ.erase i,
    binaryCrossEntropy (agreementProb (π i) (π k)) (agreementProb (π i) (π k)))
/-- Definitional unfolding lemma for `minBoundaryLyapunovLevel`. -/
theorem minBoundaryLyapunovLevel_def (π : EuclideanSpace ℝ (Fin n)) :
    minBoundaryLyapunovLevel π = ⨅ i : Fin n, (lyapunovConst π + Real.log 2 +
      ∑ k ∈ Finset.univ.erase i,
        binaryCrossEntropy (agreementProb (π i) (π k)) (agreementProb (π i) (π k))) := by rfl

/-- For `n ≥ 1`, `π ∈ openCube n`, and `M > minBoundaryLyapunovLevel π`, the open-cube sublevel set
`{x ∈ openCube n | lyapunovKL π x ≤ M}` is not closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem not_isClosed_openCube_sublevelSet [NeZero n] {π : EuclideanSpace ℝ (Fin n)}
    (hπ : π ∈ openCube n) {M : ℝ} (hM : minBoundaryLyapunovLevel π < M) :
    ¬ IsClosed {x ∈ openCube n | lyapunovKL π x ≤ M} := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 (NeZero.pos n)
  obtain ⟨i, hiM⟩ :=
    (ciInf_lt_iff (Finite.bddBelow_range _)).1 (minBoundaryLyapunovLevel_def π ▸ hM)
  let z : EuclideanSpace ℝ (Fin n) := boundaryEquilibriumPoint π i true
  have hz_bd : z ∈ boundarySetAt n i := boundaryEquilibriumPoint_mem_boundarySetAt hπ i true
  have hz_val : lyapunovKL π z < M := by
    rw [lyapunovKL_eq_of_mem_boundarySetAt π hz_bd, show (∑ k ∈ Finset.univ.erase i,
        binaryCrossEntropy (agreementProb (π i) (π k)) (agreementProb (z i) (z k))) =
      ∑ k ∈ Finset.univ.erase i,
        binaryCrossEntropy (agreementProb (π i) (π k)) (agreementProb (π i) (π k)) from
      Finset.sum_congr rfl fun k hk ↦ by simp [z, Finset.ne_of_mem_erase hk]]; exact hiM
  let γ : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun h ↦ z + ((if z i = 0 then (1 : ℝ) else -1) * h) • EuclideanSpace.single i 1
  have hγ_tendsto : Tendsto γ (𝓝[>] 0) (𝓝 z) := by
    simpa [γ] using (by fun_prop : Continuous γ).tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hV_cont : ContinuousAt (lyapunovKL π) z :=
    (contDiffOn_lyapunovKL π).continuousOn.continuousAt ((isOpen_smoothDomain n).mem_nhds
      (extendedCube_subset_smoothDomain n
        (boundarySet_subset_extendedCube n (boundarySetAt_subset_boundarySet n i hz_bd))))
  intro hclosed
  have hz_mem := hclosed.mem_of_tendsto hγ_tendsto
    ((eventually_add_inward_mem_openCube_of_mem_boundarySetAt hz_bd).and
      ((hV_cont.tendsto.comp hγ_tendsto).eventually (gt_mem_nhds hz_val)) |>.mono
      fun _ ⟨ho, hlt⟩ ↦ ⟨ho, hlt.le⟩)
  have hzi1 : z i = 1 := by simp [z]
  linarith [(mem_openCube_iff.1 hz_mem.1 i).2]

/-- The unnormalized singly-extreme boundary expression sums to `2` on `boundarySetAt n i`. -/
theorem sum_unnormalizedBoundaryProb_eq_two {i : Fin n} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ boundarySetAt n i) :
    (∑ r : Verdict n, if r i = decide (x i = 0) then ∏ k ∈ Finset.univ.erase i,
        x k ^ ((1 - signOfBool (r k)) / 2) * (1 - x k) ^ ((1 + signOfBool (r k)) / 2)
      else ∏ k ∈ Finset.univ.erase i,
        x k ^ ((1 + signOfBool (r k)) / 2) * (1 - x k) ^ ((1 - signOfBool (r k)) / 2)) = 2 :=
  (Finset.sum_congr rfl (g := fun r ↦ 2 * outputProb x r) fun r _ ↦ by
    linarith [outputProb_eq_of_mem_boundarySetAt hx r]).trans <| by
    rw [← Finset.mul_sum, sum_outputProb_eq_one x, mul_one]

/-- Counterexample on `openCube 2` and `boundarySet 2` refuting the unsigned boundary gradient
identity `meanField π x j = x j * (1 - x j) * gradient (lyapunovKL π) x j`. -/
theorem exists_boundarySet_meanField_ne_pos_mul_gradient :
    ∃ (π x : EuclideanSpace ℝ (Fin 2)), π ∈ openCube 2 ∧ x ∈ boundarySet 2 ∧
      meanField π x 1 ≠ x 1 * (1 - x 1) * gradient (lyapunovKL π) x 1 := by
  let π : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ : Fin 2 ↦ (1 / 4 : ℝ)
  let x : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 fun j : Fin 2 ↦ if j = 0 then (0 : ℝ) else 1 / 4
  have hx0 : x ∈ boundarySetAt 2 0 := mem_boundarySetAt_iff.2
    ⟨Or.inl (by simp [x]), fun j hj ↦ by simp [x, hj]; norm_num⟩
  have hx : x ∈ boundarySet 2 := boundarySetAt_subset_boundarySet 2 0 hx0
  refine ⟨π, x, mem_openCube_iff.2 fun _ ↦ by norm_num [π], hx, ?_⟩
  have hval : meanField π x 1 = 1 / 8 := by
    rw [meanField_apply_ne_of_mem_boundarySetAt π hx0 (by decide)]
    simp [π, x, agreementProb_def]; norm_num
  have hgrad := meanField_eq_neg_mul_gradient_of_mem_boundarySet π hx 1
  intro hbad; linarith

/-! ### Sublevel Compactness, Compact Equilibrium Locus, and Empty-Interior Critical Values -/

/-- Sublevel set `W̄_M = {x ∈ extendedCube n | lyapunovKL π x ≤ M}` over `extendedCube n`. -/
def sublevelSet (π : EuclideanSpace ℝ (Fin n)) (M : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ extendedCube n | lyapunovKL π x ≤ M}
/-- Definitional unfolding lemma for `sublevelSet`. -/
theorem sublevelSet_def (π : EuclideanSpace ℝ (Fin n)) (M : ℝ) :
    sublevelSet π M = {x ∈ extendedCube n | lyapunovKL π x ≤ M} := by rfl
/-- Membership characterization for `sublevelSet`. -/
@[simp, grind =] theorem mem_sublevelSet_iff {π x : EuclideanSpace ℝ (Fin n)} {M : ℝ} :
    x ∈ sublevelSet π M ↔ x ∈ extendedCube n ∧ lyapunovKL π x ≤ M := by rfl

/-- On `extendedCube n`, `⟨∇V(x), f(x)⟩ = 0` holds if and only if `x ∈ equilibriumSet π`. -/
theorem inner_gradient_lyapunovKL_meanField_eq_zero_iff (π : EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ extendedCube n) :
    inner ℝ (gradient (lyapunovKL π) x) (meanField π x) = 0 ↔ x ∈ equilibriumSet π := by
  rw [inner_gradient_lyapunovKL_meanField_eq_zero_iff_meanField_eq_zero π hx,
    ← equilibriumSet_eq_zeroLocus, Set.mem_ofPred_eq, and_iff_right hx]

/-- Strict Lyapunov descent `fderiv ℝ (lyapunovKL π) x (smoothMeanField π x) < 0` off equilibria. -/
theorem fderiv_lyapunovKL_smoothMeanField_lt_zero (π : EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ extendedCube n \ equilibriumSet π) :
    fderiv ℝ (lyapunovKL π) x (smoothMeanField π x) < 0 := by
  rw [← inner_gradient_left, ← meanField_eq_smooth π hx.1]
  exact lt_of_le_of_ne (inner_gradient_lyapunovKL_meanField_le_zero π hx.1)
    fun heq ↦ hx.2 ((inner_gradient_lyapunovKL_meanField_eq_zero_iff π hx.1).1 heq)

private lemma exists_two_extreme_of_mem_closedCube_not_mem_extendedCube
    {z : EuclideanSpace ℝ (Fin n)} (hz_cl : z ∈ closedCube n) (hz_not : z ∉ extendedCube n) :
    ∃ i j : Fin n, i ≠ j ∧ (z i = 0 ∨ z i = 1) ∧ (z j = 0 ∨ z j = 1) := by
  have hz_no : z ∉ openCube n := fun h ↦ hz_not (openCube_subset_extendedCube n h)
  rw [mem_openCube_iff] at hz_no; push Not at hz_no; obtain ⟨i, hi_not⟩ := hz_no
  obtain ⟨hi0, hi1⟩ := mem_closedCube_iff.1 hz_cl i
  have hzi : z i = 0 ∨ z i = 1 := if h0 : 0 < z i then Or.inr (le_antisymm hi1 (hi_not h0))
    else Or.inl (le_antisymm (not_lt.1 h0) hi0)
  have hnot_at : z ∉ boundarySetAt n i :=
    fun h ↦ hz_not (boundarySet_subset_extendedCube n (boundarySetAt_subset_boundarySet n i h))
  rw [mem_boundarySetAt_iff] at hnot_at; push Not at hnot_at; obtain ⟨j, hji, hj_not⟩ := hnot_at hzi
  obtain ⟨hj0, hj1⟩ := mem_closedCube_iff.1 hz_cl j
  exact ⟨i, j, hji.symm, hzi, if h0 : 0 < z j then Or.inr (le_antisymm hj1 (hj_not h0))
    else Or.inl (le_antisymm (not_lt.1 h0) hj0)⟩

/-- For `π ∈ openCube n` and every real `M`, `sublevelSet π M` is compact. -/
theorem isCompact_sublevelSet {π : EuclideanSpace ℝ (Fin n)} (hπ : π ∈ openCube n) (M : ℝ) :
    IsCompact (sublevelSet π M) := by
  refine (isCompact_closedCube n).of_isClosed_subset
    (IsSeqClosed.isClosed fun seq z hseq hz ↦ ?_)
    (fun x hx ↦ extendedCube_subset_closedCube n (mem_sublevelSet_iff.1 hx).1)
  have hz_cl : z ∈ closedCube n := (isCompact_closedCube n).isClosed.mem_of_tendsto hz
    (Filter.Eventually.of_forall fun k ↦
      extendedCube_subset_closedCube n (mem_sublevelSet_iff.1 (hseq k)).1)
  have hz_ext : z ∈ extendedCube n := by
    by_contra hz_not
    obtain ⟨i, j, hij, hzi, hzj⟩ :=
      exists_two_extreme_of_mem_closedCube_not_mem_extendedCube hz_cl hz_not
    let r₀ : Verdict n := fun k ↦ if k = i then decide (z i = 1) else decide (z j = 0)
    have hp0 : posBranchProb r₀ z = 0 := posBranchProb_def r₀ z ▸ Finset.prod_eq_zero
      (Finset.mem_univ i) (by rcases hzi with h0 | h1 <;> [simp [r₀, h0]; simp [r₀, h1]])
    have hn0 : negBranchProb r₀ z = 0 := negBranchProb_def r₀ z ▸ Finset.prod_eq_zero
      (Finset.mem_univ j) (by rcases hzj with h0 | h1 <;>
        [simp [r₀, hij.symm, h0]; simp [r₀, hij.symm, h1]])
    have hout_z : outputProb z r₀ = 0 := by simp [outputProb_def, hp0, hn0]
    have hπ_pos := outputProb_pos_of_mem_extendedCube (openCube_subset_extendedCube n hπ) r₀
    have hπ_cl := openCube_subset_closedCube n hπ
    let δ : ℝ := Real.exp (-(M - lyapunovConst π) / outputProb π r₀)
    have hδ_le : ∀ k : ℕ, δ ≤ outputProb (seq k) r₀ := fun k ↦ by
      obtain ⟨hk_ext, hk_M⟩ := mem_sublevelSet_iff.1 (hseq k)
      have hk_cl := extendedCube_subset_closedCube n hk_ext
      have hsingle : outputProb π r₀ * (-Real.log (outputProb (seq k) r₀)) ≤
          M - lyapunovConst π :=
        (Finset.single_le_sum (fun r _ ↦ mul_nonneg (outputProb_nonneg_of_mem_closedCube hπ_cl r)
          (neg_nonneg.2 (Real.log_nonpos (outputProb_pos_of_mem_extendedCube hk_ext r).le
            ((Finset.single_le_sum (fun r' _ ↦ outputProb_nonneg_of_mem_closedCube hk_cl r')
              (Finset.mem_univ r)).trans_eq (sum_outputProb_eq_one _)))))
          (Finset.mem_univ r₀)).trans <| by
          rw [show (∑ r : Verdict n, outputProb π r * (-Real.log (outputProb (seq k) r))) =
            lyapunovKL π (seq k) - lyapunovConst π by
              rw [lyapunovKL_eq_sub_sum π (extendedCube_subset_smoothDomain n hk_ext)]
              simp [mul_neg, Finset.sum_neg_distrib]]; exact sub_le_sub_right hk_M _
      exact (Real.exp_le_exp.2 ((div_le_iff₀ hπ_pos).2 (by linarith))).trans_eq
        (Real.exp_log (outputProb_pos_of_mem_extendedCube hk_ext r₀))
    have hlim := ge_of_tendsto (((contDiff_outputProb r₀).continuous.tendsto z).comp hz)
      (Filter.Eventually.of_forall hδ_le)
    linarith [Real.exp_pos (-(M - lyapunovConst π) / outputProb π r₀)]
  have hV_cont : ContinuousAt (lyapunovKL π) z :=
    (contDiffOn_lyapunovKL π).continuousOn.continuousAt
      ((isOpen_smoothDomain n).mem_nhds (extendedCube_subset_smoothDomain n hz_ext))
  exact mem_sublevelSet_iff.2 ⟨hz_ext, le_of_tendsto (hV_cont.tendsto.comp hz)
    (Filter.Eventually.of_forall fun k ↦ (mem_sublevelSet_iff.1 (hseq k)).2)⟩

/-- Auxiliary compact polytope bounding pairwise coordinate sums and differences of equilibria. -/
def equilibriumPolytope (π : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ closedCube n | ∀ i j : Fin n, i ≠ j →
    |x i - x j| ≤ agreementProb (π i) (1 - π j) ∧ |1 - x i - x j| ≤ agreementProb (π i) (π j)}
/-- Definitional unfolding lemma for `equilibriumPolytope`. -/
theorem equilibriumPolytope_def (π : EuclideanSpace ℝ (Fin n)) :
    equilibriumPolytope π = {x ∈ closedCube n | ∀ i j : Fin n, i ≠ j →
      |x i - x j| ≤ agreementProb (π i) (1 - π j) ∧
        |1 - x i - x j| ≤ agreementProb (π i) (π j)} := by rfl
/-- Membership characterization for `equilibriumPolytope`. -/
@[simp, grind =] theorem mem_equilibriumPolytope_iff {π x : EuclideanSpace ℝ (Fin n)} :
    x ∈ equilibriumPolytope π ↔ x ∈ closedCube n ∧ ∀ i j : Fin n, i ≠ j →
      |x i - x j| ≤ agreementProb (π i) (1 - π j) ∧
        |1 - x i - x j| ≤ agreementProb (π i) (π j) := by rfl

/-- `equilibriumPolytope π` is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_equilibriumPolytope (π : EuclideanSpace ℝ (Fin n)) :
    IsCompact (equilibriumPolytope π) := by
  refine (isCompact_closedCube n).of_isClosed_subset ?_
    (fun _ hx ↦ (mem_equilibriumPolytope_iff.1 hx).1)
  rw [show equilibriumPolytope π = closedCube n ∩ ⋂ (i : Fin n) (j : Fin n) (_ : i ≠ j),
      ({x : EuclideanSpace ℝ (Fin n) | |x i - x j| ≤ agreementProb (π i) (1 - π j)} ∩
        {x : EuclideanSpace ℝ (Fin n) | |1 - x i - x j| ≤ agreementProb (π i) (π j)}) by
    ext x; simp [mem_equilibriumPolytope_iff]]
  refine (isCompact_closedCube n).isClosed.inter <|
    isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_
  have hci := PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i
  have hcj := PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j
  exact (isClosed_le (hci.sub hcj).abs continuous_const).inter
    (isClosed_le ((continuous_const.sub hci).sub hcj).abs continuous_const)

/-- For `π ∈ openCube n`, `equilibriumPolytope π` is contained in `extendedCube n`. -/
theorem equilibriumPolytope_subset_extendedCube {π : EuclideanSpace ℝ (Fin n)}
    (hπ : π ∈ openCube n) : equilibriumPolytope π ⊆ extendedCube n := by
  intro z hz; obtain ⟨hz_cl, hz_ineq⟩ := mem_equilibriumPolytope_iff.1 hz
  by_contra hz_not
  obtain ⟨i, j, hij, hzi, hzj⟩ :=
    exists_two_extreme_of_mem_closedCube_not_mem_extendedCube hz_cl hz_not
  obtain ⟨hπi0, hπi1⟩ := mem_openCube_iff.1 hπ i
  obtain ⟨hπj0, hπj1⟩ := mem_openCube_iff.1 hπ j
  have hlt_diff := agreementProb_lt_one_of_mem_Ioo hπi0 hπi1 (sub_pos.2 hπj1) (sub_lt_self 1 hπj0)
  have hlt_sum := agreementProb_lt_one_of_mem_Ioo hπi0 hπi1 hπj0 hπj1
  obtain ⟨hdiff, hsum⟩ := hz_ineq i j hij
  rcases hzi with hi0 | hi1 <;> rcases hzj with hj0 | hj1 <;>
    [ (rw [hi0, hj0] at hsum; norm_num at hsum; linarith);
      (rw [hi0, hj1] at hdiff; norm_num at hdiff; linarith);
      (rw [hi1, hj0] at hdiff; norm_num at hdiff; linarith);
      (rw [hi1, hj1] at hsum; norm_num at hsum; linarith) ]

private lemma abs_sum_outputProb_mul_likelihoodRatioFactor_le
    {π x : EuclideanSpace ℝ (Fin n)} (hπ : π ∈ closedCube n) (hx : x ∈ extendedCube n)
    (ψ : Verdict n → ℝ) :
    |∑ r : Verdict n, outputProb π r * (likelihoodRatioFactor r x * ψ r)| ≤
      ∑ r : Verdict n, outputProb π r * |ψ r| :=
  (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun r _ ↦ by
    have hx_cl := extendedCube_subset_closedCube n hx
    have hden := mul_pos zero_lt_two (outputProb_pos_of_mem_extendedCube hx r)
    have hL : |likelihoodRatioFactor r x| ≤ 1 := by
      rw [likelihoodRatioFactor_eq_div_of_mem_extendedCube hx, abs_div, abs_of_pos hden,
        div_le_one hden, show 2 * outputProb x r = posBranchProb r x + negBranchProb r x by
          rw [outputProb_def]; ring, abs_le]
      exact ⟨by linarith [negBranchProb_nonneg_of_mem_closedCube hx_cl r],
        by linarith [posBranchProb_nonneg_of_mem_closedCube hx_cl r]⟩
    rw [abs_mul, abs_mul, abs_of_nonneg (outputProb_nonneg_of_mem_closedCube hπ r)]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hL (abs_nonneg _)).trans_eq (one_mul _))
      (outputProb_nonneg_of_mem_closedCube hπ r)

/-- For `π ∈ closedCube n`, `equilibriumSet π` is contained in `equilibriumPolytope π`. -/
theorem equilibriumSet_subset_equilibriumPolytope {π : EuclideanSpace ℝ (Fin n)}
    (hπ : π ∈ closedCube n) : equilibriumSet π ⊆ equilibriumPolytope π := by
  intro x hx; rw [← equilibriumSet_eq_zeroLocus] at hx; obtain ⟨hx_ext, hf0⟩ := hx
  refine mem_equilibriumPolytope_iff.2 ⟨extendedCube_subset_closedCube n hx_ext, fun i j hij ↦ ?_⟩
  have hfi : meanField π x i = 0 := by rw [hf0]; rfl
  have hfj : meanField π x j = 0 := by rw [hf0]; rfl
  rw [meanField_apply] at hfi hfj
  have hlin (s : ℝ) : (1 + s) / 2 - (x i + s * x j) = -(∑ r : Verdict n, outputProb π r *
      (likelihoodRatioFactor r x * ((signOfBool (r i) + s * signOfBool (r j)) / 2))) := by
    have h0 : (∑ r : Verdict n, outputProb π r * stochasticUpdateField r x i) +
        s * (∑ r : Verdict n, outputProb π r * stochasticUpdateField r x j) = 0 := by
      rw [hfi, hfj]; ring
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, show (∑ r : Verdict n,
        (outputProb π r * stochasticUpdateField r x i +
          s * (outputProb π r * stochasticUpdateField r x j))) =
        ((1 + s) / 2 - (x i + s * x j)) + ∑ r : Verdict n, outputProb π r *
          (likelihoodRatioFactor r x * ((signOfBool (r i) + s * signOfBool (r j)) / 2)) by
      rw [show (1 + s) / 2 - (x i + s * x j) =
        ∑ r : Verdict n, outputProb π r * ((1 + s) / 2 - (x i + s * x j)) by
          rw [← Finset.sum_mul, sum_outputProb_eq_one π, one_mul], ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by simp only [stochasticUpdateField_apply]; ring] at h0
    linarith
  refine ⟨?_, ?_⟩
  · have hd := congrArg abs (hlin (-1))
    rw [show (1 + (-1 : ℝ)) / 2 - (x i + -1 * x j) = -(x i - x j) by ring, abs_neg, abs_neg] at hd
    rw [hd]; refine (abs_sum_outputProb_mul_likelihoodRatioFactor_le hπ hx_ext _).trans_eq ?_
    simp_rw [show ∀ r : Verdict n, |(signOfBool (r i) + -1 * signOfBool (r j)) / 2| =
      if r j = r i then 0 else 1 from fun r ↦ by cases r i <;> cases r j <;> norm_num]
    rw [sum_outputProb_ite_eq π hij, ← one_sub_agreementProb]; ring
  · have hs := congrArg abs (hlin 1)
    rw [show (1 + (1 : ℝ)) / 2 - (x i + 1 * x j) = 1 - x i - x j by ring, abs_neg] at hs
    rw [hs]; refine (abs_sum_outputProb_mul_likelihoodRatioFactor_le hπ hx_ext _).trans_eq ?_
    simp_rw [show ∀ r : Verdict n, |(signOfBool (r i) + 1 * signOfBool (r j)) / 2| =
      if r j = r i then 1 else 0 from fun r ↦ by cases r i <;> cases r j <;> norm_num]
    rw [sum_outputProb_ite_eq π hij]; ring

/-- For `π ∈ openCube n`, `equilibriumSet π` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_equilibriumSet {π : EuclideanSpace ℝ (Fin n)} (hπ : π ∈ openCube n) :
    IsClosed (equilibriumSet π) := by
  have heq : equilibriumSet π = equilibriumPolytope π ∩ smoothMeanField π ⁻¹' {0} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun ⟨hpoly, hsm0⟩ ↦ ?_⟩
    · have hp := equilibriumSet_subset_equilibriumPolytope (openCube_subset_closedCube n hπ) hx
      rw [← equilibriumSet_eq_zeroLocus] at hx
      exact ⟨hp, (meanField_eq_smooth π hx.1).symm.trans hx.2⟩
    · have hx_ext := equilibriumPolytope_subset_extendedCube hπ hpoly
      rw [← equilibriumSet_eq_zeroLocus]; exact ⟨hx_ext, (meanField_eq_smooth π hx_ext).trans hsm0⟩
  rw [heq]; exact ((contDiffOn_smoothMeanField π).continuousOn.mono
    ((equilibriumPolytope_subset_extendedCube hπ).trans
      (extendedCube_subset_smoothDomain n))).preimage_isClosed_of_isClosed
    (isCompact_equilibriumPolytope π).isClosed isClosed_singleton

/-- For `π ∈ openCube n`, `equilibriumSet π` is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_equilibriumSet {π : EuclideanSpace ℝ (Fin n)} (hπ : π ∈ openCube n) :
    IsCompact (equilibriumSet π) :=
  (isCompact_equilibriumPolytope π).of_isClosed_subset (isClosed_equilibriumSet hπ)
    (equilibriumSet_subset_equilibriumPolytope (openCube_subset_closedCube n hπ))

/-- Explicit positive strict upper bound `M̄₀` on `lyapunovKL π` over `equilibriumSet π`. -/
noncomputable def lyapunovEquilibriumBound (π : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max 0 (sSup (lyapunovKL π '' equilibriumSet π)) + 1
/-- Definitional unfolding lemma for `lyapunovEquilibriumBound`. -/
theorem lyapunovEquilibriumBound_def (π : EuclideanSpace ℝ (Fin n)) :
    lyapunovEquilibriumBound π = max 0 (sSup (lyapunovKL π '' equilibriumSet π)) + 1 := by rfl
/-- `lyapunovEquilibriumBound π` is strictly positive. -/
theorem lyapunovEquilibriumBound_pos (π : EuclideanSpace ℝ (Fin n)) :
    0 < lyapunovEquilibriumBound π := by
  rw [lyapunovEquilibriumBound_def]
  linarith [le_max_left 0 (sSup (lyapunovKL π '' equilibriumSet π))]

/-- Every `x ∈ equilibriumSet π` satisfies `lyapunovKL π x < lyapunovEquilibriumBound π`. -/
theorem lyapunovKL_lt_lyapunovEquilibriumBound_of_mem_equilibriumSet
    {π x : EuclideanSpace ℝ (Fin n)} (hπ : π ∈ openCube n) (hx : x ∈ equilibriumSet π) :
    lyapunovKL π x < lyapunovEquilibriumBound π := by
  have hcont := (contDiffOn_lyapunovKL π).continuousOn.mono
    ((equilibriumSet_subset_extendedCube π).trans (extendedCube_subset_smoothDomain n))
  have hle : lyapunovKL π x ≤ sSup (lyapunovKL π '' equilibriumSet π) :=
    le_csSup ((isCompact_equilibriumSet hπ).image_of_continuousOn hcont).bddAbove ⟨x, hx, rfl⟩
  rw [lyapunovEquilibriumBound_def]
  linarith [le_max_right 0 (sSup (lyapunovKL π '' equilibriumSet π))]

/-- For `π ∈ openCube n`, `∃ M₀ > 0` with `equilibriumSet π ⊆ {x ∈ extendedCube n | V(x) < M₀}`. -/
theorem exists_lyapunov_upper_bound_on_equilibriumSet {π : EuclideanSpace ℝ (Fin n)}
    (hπ : π ∈ openCube n) :
    ∃ M₀ > 0, equilibriumSet π ⊆ {x ∈ extendedCube n | lyapunovKL π x < M₀} :=
  ⟨lyapunovEquilibriumBound π, lyapunovEquilibriumBound_pos π, fun _ hx ↦
    ⟨equilibriumSet_subset_extendedCube π hx,
      lyapunovKL_lt_lyapunovEquilibriumBound_of_mem_equilibriumSet hπ hx⟩⟩

/-- For `π ∈ openCube n`, `lyapunovKL π '' equilibriumSet π` has empty interior in `ℝ`. -/
theorem interior_image_equilibriumSet_eq_empty {π : EuclideanSpace ℝ (Fin n)}
    (hπ : π ∈ openCube n) : interior (lyapunovKL π '' equilibriumSet π) = ∅ := by
  have hsub_crit : interiorEquilibriumSet π ⊆
      openCube n ∩ {x | ¬ Function.Surjective (fderiv ℝ (lyapunovKL π) x)} := fun x hx ↦ by
    obtain ⟨hx_open, hf0⟩ := mem_interiorEquilibriumSet_iff.1 hx
    refine ⟨hx_open, fun hsurj ↦ ?_⟩
    have hgrad0 : gradient (lyapunovKL π) x = 0 := by
      ext i; rw [PiLp.zero_apply, gradient_lyapunovKL_apply_of_mem_openCube π hx_open i, hf0,
        PiLp.zero_apply, neg_zero, zero_div]
    obtain ⟨v, hv⟩ := hsurj 1
    rw [← inner_gradient_left, hgrad0, inner_zero_left] at hv; exact zero_ne_one hv
  have hf_smooth : ∀ x ∈ openCube n, ContDiffAt ℝ ⊤ (lyapunovKL π) x := fun x hx ↦
    (contDiffOn_lyapunovKL π).contDiffAt ((isOpen_smoothDomain n).mem_nhds
      (extendedCube_subset_smoothDomain n (openCube_subset_extendedCube n hx)))
  have hnull_int : MeasureTheory.volume (lyapunovKL π '' interiorEquilibriumSet π) = 0 :=
    measure_mono_null (Set.image_mono hsub_crit)
      (TauCeti.addHaar_image_criticalPoints_eq_zero MeasureTheory.volume hf_smooth le_top)
  have hnull_bd : MeasureTheory.volume (lyapunovKL π '' boundaryEquilibriumSet π) = 0 :=
    (((boundaryEquilibriumSet_eq_range hπ) ▸ Set.finite_range _).image
      (lyapunovKL π)).countable.measure_zero _
  have hnull_eq : MeasureTheory.volume (lyapunovKL π '' equilibriumSet π) = 0 := by
    rw [equilibriumSet_def, Set.image_union]; exact measure_union_null hnull_int hnull_bd
  by_contra hne
  exact isOpen_interior.measure_ne_zero MeasureTheory.volume (Set.nonempty_iff_ne_empty.2 hne)
    (measure_mono_null interior_subset hnull_eq)

/-- For `π ∈ openCube n`, `closure (lyapunovKL π '' equilibriumSet π)` has empty interior in `ℝ`. -/
theorem interior_closure_image_equilibriumSet_eq_empty {π : EuclideanSpace ℝ (Fin n)}
    (hπ : π ∈ openCube n) : interior (closure (lyapunovKL π '' equilibriumSet π)) = ∅ := by
  have hcont := (contDiffOn_lyapunovKL π).continuousOn.mono
    ((equilibriumSet_subset_extendedCube π).trans (extendedCube_subset_smoothDomain n))
  rw [((isCompact_equilibriumSet hπ).image_of_continuousOn hcont).isClosed.closure_eq]
  exact interior_image_equilibriumSet_eq_empty hπ

end Papers.arxiv_2503_02116
