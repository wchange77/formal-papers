module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pooya Ashtari, Pourya Behmandpoor, Fateme
   Nateghi Haredasht, Jonathan H. Chen, Panagiotis Patrinos, Sabine Van Huffel,
   "Quantization-aware Matrix Factorization for Low Bit Rate Image Compression",
   arXiv:2408.12691 (v2), https://arxiv.org/abs/2408.12691, DOI:
   https://doi.org/10.1016/j.ins.2025.122646. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2408_12691.Defs

import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.Matrix

/-!
# Surrogate Objective and PALM Convergence Analysis for QMF

Unconstrained extended-real surrogate formulation, verification of the proximal alternating
linearized minimization (PALM) regularity and Kurdyka--Łojasiewicz properties, and finite-step
global convergence to critical points under standard Lean axioms for
*Quantization-aware Matrix Factorization for Low Bit Rate Image Compression* (`arXiv:2408.12691v2`).

## Main declarations

- `smoothObj`, `IsRealFeasibleFactor`, `colBoxIntIndicator`, `boxIntIndicator`, `qmfSurrogateObj`:
  smooth objective `f_0`, real quantized feasibility predicate, indicators, and `\Psi`.
- `qmfSurrogateObj_eq_qmfObj`, `qmfSurrogateObj_eq_top_of_not_feasible`,
  `isMin_qmfSurrogateObj_iff_isMin_qmfObj`: exact equivalence between constrained QMF and `\Psi`.
- `boxIntIndicator_proper`, `boxIntIndicator_lowerSemicontinuous`, `qmfSurrogateObj_proper`,
  `qmfSurrogateObj_lowerSemicontinuous`: properness and lower semicontinuity.
- `gradUObj`, `gradVObj`, `lipschitzModU`, `lipschitzModV`, `smoothObj_sub_gradU_inner`,
  `smoothObj_sub_gradV_inner`, `gradUObj_lipschitz`, `gradVObj_lipschitz`: partial gradients,
  exact second-order Taylor identities, and global partial-gradient Lipschitz moduli.
- `lipschitzMod_bounds_of_feasible`, `prop_assumptions_iterates_bounded`, `jointFrobeniusNorm`,
  `prop_assumptions_full_grad_lipschitz`: iterate/modulus bounds and box Lipschitz continuity.
- `qmfSurrogateObj_hasLocalMetricKLAt`, `qmfSurrogateObj_isSubdiffKLFun`: metric and
  subdifferential Kurdyka--Łojasiewicz properties of `\Psi`.
- `IsPALMSequence`, `smoothObj_quad_descent_left`, `smoothObj_quad_descent_right`,
  `palm_sufficient_decrease`, `palm_eventually_const`, `prop_convergence`: PALM iterates,
  sufficient decrease, finite-step stabilization, convergence, and critical-point stationarity.

## Source correspondence

- `sections/appendix.tex` (`app:convergence_proof`, `eq:qmf_surrogate`, `eq:palm_updates`,
  `prop:assumptions`, `prop:convergence`).
-/

public section

noncomputable section

namespace Papers.arxiv_2408_12691

open Filter Set Topology
open scoped BigOperators Matrix NNReal

section SurrogateObjective

/-- Smooth data-fitting objective `f_0(U, V) = \|X - U V^{\mathsf{T}}\|_{\mathrm{F}}^2`. -/
def smoothObj {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (X : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) : ℝ :=
  frobeniusNormSq (X - U * Vᵀ)

theorem smoothObj_def {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (X : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) :
    smoothObj X U V = frobeniusNormSq (X - U * Vᵀ) := by rfl

/-- Nonnegativity of `smoothObj`. -/
theorem smoothObj_nonneg {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (X : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) : 0 ≤ smoothObj X U V := by
  rw [smoothObj_def]; exact frobeniusNormSq_nonneg _

@[simp, grind =] theorem smoothObj_intMatToReal {m n r : Type*}
    [Fintype m] [Fintype n] [Fintype r]
    (X : Matrix m n ℝ) (U : Matrix m r ℤ) (V : Matrix n r ℤ) :
    smoothObj X (intMatToReal U) (intMatToReal V) = qmfObj X U V := by
  rw [smoothObj_def, qmfObj_def]

/-- Real-matrix feasibility predicate requiring every entry of `U : Matrix m r ℝ` to equal `(z : ℝ)`
for some integer `z ∈ quantizedInterval α β`. -/
def IsRealFeasibleFactor {m r : Type*} (α β : ℤ) (U : Matrix m r ℝ) : Prop :=
  ∀ i k, ∃ z : ℤ, z ∈ quantizedInterval α β ∧ U i k = (z : ℝ)

@[grind =] theorem isRealFeasibleFactor_iff {m r : Type*} {α β : ℤ} {U : Matrix m r ℝ} :
    IsRealFeasibleFactor α β U ↔
      ∀ i k, ∃ z : ℤ, z ∈ quantizedInterval α β ∧ U i k = (z : ℝ) := by rfl

/-- Injectivity of `intMatToReal`. -/
theorem intMatToReal_injective {m r : Type*} :
    Function.Injective (intMatToReal (m := m) (n := r)) := fun _ _ h ↦ by
  ext i k; simpa using congr_arg (fun M ↦ M i k) h

@[simp, grind =] theorem isRealFeasibleFactor_intMatToReal_iff {m r : Type*}
    {α β : ℤ} {U_int : Matrix m r ℤ} :
    IsRealFeasibleFactor α β (intMatToReal U_int) ↔ IsFeasibleFactor α β U_int := by
  rw [isRealFeasibleFactor_iff, isFeasibleFactor_iff]
  refine forall₂_congr fun i k ↦ ⟨?_, fun h ↦ ⟨U_int i k, h, rfl⟩⟩
  rintro ⟨z, hz, heq⟩; rw [intMatToReal_apply] at heq; rwa [Int.cast_injective heq]

/-- `IsRealFeasibleFactor α β U` holds iff `U = intMatToReal U_int` for a feasible `U_int`. -/
theorem isRealFeasibleFactor_iff_exists_intMat {m r : Type*} {α β : ℤ} {U : Matrix m r ℝ} :
    IsRealFeasibleFactor α β U ↔
      ∃ U_int : Matrix m r ℤ, IsFeasibleFactor α β U_int ∧ U = intMatToReal U_int := by
  refine ⟨fun h ↦ ?_, fun ⟨U_int, hU, hEq⟩ ↦ hEq ▸ isRealFeasibleFactor_intMatToReal_iff.2 hU⟩
  choose Z hZ_mem hZ_eq using isRealFeasibleFactor_iff.1 h
  exact ⟨Matrix.of Z, fun i k ↦ hZ_mem i k, Matrix.ext fun i k ↦ by simpa using hZ_eq i k⟩

/-- Every entry of a feasible real factor matrix lies in `Set.Icc (α : ℝ) (β : ℝ)`. -/
theorem mem_Icc_of_isRealFeasibleFactor {m r : Type*} {α β : ℤ} {U : Matrix m r ℝ}
    (hU : IsRealFeasibleFactor α β U) (i : m) (k : r) : U i k ∈ Set.Icc (α : ℝ) (β : ℝ) := by
  rcases isRealFeasibleFactor_iff.1 hU i k with ⟨z, ⟨hz₁, hz₂⟩, hzeq⟩
  exact hzeq ▸ ⟨by exact_mod_cast hz₁, by exact_mod_cast hz₂⟩

/-- Column-wise box-and-integer extended-real indicator
`\delta_{[\alpha,\beta]}(u)+\delta_\mathbb{Z}(u)`. -/
def colBoxIntIndicator {m : Type*} (α β : ℤ) (u : m → ℝ) : EReal := by
  classical exact if ∀ i, ∃ z : ℤ, z ∈ quantizedInterval α β ∧ u i = (z : ℝ) then 0 else ⊤

/-- Matrix box-and-integer extended-real indicator (`0` on `IsRealFeasibleFactor α β`, `⊤` else). -/
def boxIntIndicator {m r : Type*} (α β : ℤ) (U : Matrix m r ℝ) : EReal := by
  classical exact if ∀ i k, ∃ z : ℤ, z ∈ quantizedInterval α β ∧ U i k = (z : ℝ) then 0 else ⊤

/-- Evaluation of `boxIntIndicator` on a feasible real factor matrix. -/
theorem boxIntIndicator_of_feasible {m r : Type*} {α β : ℤ} {U : Matrix m r ℝ}
    (hU : IsRealFeasibleFactor α β U) : boxIntIndicator α β U = 0 := by
  classical exact ite_eq_left_iff.2 fun h ↦ absurd (isRealFeasibleFactor_iff.1 hU) h

/-- Evaluation of `boxIntIndicator` on an infeasible real factor matrix. -/
theorem boxIntIndicator_of_not_feasible {m r : Type*} {α β : ℤ} {U : Matrix m r ℝ}
    (hU : ¬ IsRealFeasibleFactor α β U) : boxIntIndicator α β U = ⊤ := by
  classical exact ite_eq_right_iff.2 fun h ↦ absurd (isRealFeasibleFactor_iff.2 h) hU

@[simp, grind =] theorem boxIntIndicator_eq_zero_iff {m r : Type*} {α β : ℤ} {U : Matrix m r ℝ} :
    boxIntIndicator α β U = 0 ↔ IsRealFeasibleFactor α β U := by
  by_cases hU : IsRealFeasibleFactor α β U
  · exact iff_of_true (boxIntIndicator_of_feasible hU) hU
  · rw [boxIntIndicator_of_not_feasible hU]; exact iff_of_false EReal.top_ne_zero hU

@[simp, grind =] theorem boxIntIndicator_eq_top_iff {m r : Type*} {α β : ℤ} {U : Matrix m r ℝ} :
    boxIntIndicator α β U = ⊤ ↔ ¬ IsRealFeasibleFactor α β U := by
  by_cases hU : IsRealFeasibleFactor α β U
  · rw [boxIntIndicator_of_feasible hU]; exact iff_of_false EReal.zero_ne_top (not_not.2 hU)
  · exact iff_of_true (boxIntIndicator_of_not_feasible hU) hU

@[simp] theorem boxIntIndicator_ne_bot {m r : Type*} (α β : ℤ) (U : Matrix m r ℝ) :
    boxIntIndicator α β U ≠ ⊥ := by
  by_cases hU : IsRealFeasibleFactor α β U
  · rw [boxIntIndicator_of_feasible hU]; exact EReal.zero_ne_bot
  · simp [boxIntIndicator_of_not_feasible hU]

/-- Nonnegativity of `boxIntIndicator`. -/
theorem boxIntIndicator_nonneg {m r : Type*} (α β : ℤ) (U : Matrix m r ℝ) :
    0 ≤ boxIntIndicator α β U := by
  by_cases hU : IsRealFeasibleFactor α β U
  · rw [boxIntIndicator_of_feasible hU]
  · rw [boxIntIndicator_of_not_feasible hU]; exact le_top

/-- Identification of `boxIntIndicator` with `VariationalAnalysis.charIndicator`. -/
theorem boxIntIndicator_eq_charIndicator {m r : Type*} (α β : ℤ) (U : Matrix m r ℝ) :
    boxIntIndicator α β U =
      VariationalAnalysis.charIndicator {W : Matrix m r ℝ | IsRealFeasibleFactor α β W} U := by
  by_cases hU : IsRealFeasibleFactor α β U
  · rw [boxIntIndicator_of_feasible hU, VariationalAnalysis.charIndicator_of_mem hU]
  · rw [boxIntIndicator_of_not_feasible hU, VariationalAnalysis.charIndicator_of_notMem hU]

/-- `boxIntIndicator` equals the sum of column indicators `\sum_k f(U_{:k})`. -/
theorem boxIntIndicator_eq_sum_colBoxIntIndicator {m r : Type*} [Fintype r]
    (α β : ℤ) (U : Matrix m r ℝ) :
    boxIntIndicator α β U = ∑ k : r, colBoxIntIndicator α β (fun i ↦ U i k) := by
  classical
  by_cases hU : IsRealFeasibleFactor α β U
  · rw [boxIntIndicator_of_feasible hU]
    exact (Finset.sum_eq_zero fun k _ ↦ ite_eq_left_iff.2 fun hk ↦
      absurd (fun i ↦ isRealFeasibleFactor_iff.1 hU i k) hk).symm
  · rw [boxIntIndicator_of_not_feasible hU]
    rw [isRealFeasibleFactor_iff] at hU; push Not at hU; rcases hU with ⟨i₀, k₀, hk₀⟩
    have hterm : colBoxIntIndicator α β (fun i ↦ U i k₀) = ⊤ :=
      ite_eq_right_iff.2 fun h ↦ by
        rcases h i₀ with ⟨z, hz, heq⟩; exact False.elim (hk₀ z hz heq)
    have hnn : ∀ k ∈ (Finset.univ : Finset r).erase k₀,
        0 ≤ colBoxIntIndicator α β (fun i ↦ U i k) := fun k _ ↦ by
      change 0 ≤ if _ then (0 : EReal) else ⊤; split_ifs <;> simp
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀), hterm]
    exact (EReal.top_add_of_ne_bot
      (ne_bot_of_le_ne_bot EReal.zero_ne_bot (Finset.sum_nonneg hnn))).symm

/-- Unconstrained extended-real QMF surrogate objective
`\Psi(U, V) = f_0(U, V) + \sum_k f(U_{:k}) + \sum_k g(V_{:k})`. -/
def qmfSurrogateObj {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (X : Matrix m n ℝ) (α β : ℤ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) : EReal :=
  (smoothObj X U V : EReal) + boxIntIndicator α β U + boxIntIndicator α β V

theorem qmfSurrogateObj_def {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (X : Matrix m n ℝ) (α β : ℤ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) :
    qmfSurrogateObj X α β U V =
      (smoothObj X U V : EReal) + boxIntIndicator α β U + boxIntIndicator α β V := by rfl

@[simp] theorem qmfSurrogateObj_ne_bot {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (X : Matrix m n ℝ) (α β : ℤ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) :
    qmfSurrogateObj X α β U V ≠ ⊥ :=
  ne_bot_of_le_ne_bot EReal.zero_ne_bot <| qmfSurrogateObj_def X α β U V ▸
    add_nonneg (add_nonneg (by exact_mod_cast smoothObj_nonneg X U V)
      (boxIntIndicator_nonneg α β U)) (boxIntIndicator_nonneg α β V)

/-- On feasible quantized factors `(U_int, V_int)`, `qmfSurrogateObj` coincides with `qmfObj`. -/
theorem qmfSurrogateObj_eq_qmfObj {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (X : Matrix m n ℝ) {α β : ℤ} {U_int : Matrix m r ℤ} {V_int : Matrix n r ℤ}
    (hU : IsFeasibleFactor α β U_int) (hV : IsFeasibleFactor α β V_int) :
    qmfSurrogateObj X α β (intMatToReal U_int) (intMatToReal V_int) =
      (qmfObj X U_int V_int : EReal) := by
  rw [qmfSurrogateObj_def, boxIntIndicator_of_feasible (isRealFeasibleFactor_intMatToReal_iff.2 hU),
    boxIntIndicator_of_feasible (isRealFeasibleFactor_intMatToReal_iff.2 hV),
    add_zero, add_zero, smoothObj_intMatToReal]

/-- Outside the feasible quantized factor set, `qmfSurrogateObj` evaluates to `⊤`. -/
theorem qmfSurrogateObj_eq_top_of_not_feasible {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (X : Matrix m n ℝ) {α β : ℤ} {U : Matrix m r ℝ} {V : Matrix n r ℝ}
    (h : ¬ (IsRealFeasibleFactor α β U ∧ IsRealFeasibleFactor α β V)) :
    qmfSurrogateObj X α β U V = ⊤ := by
  rw [qmfSurrogateObj_def]
  by_cases hU : IsRealFeasibleFactor α β U
  · rw [boxIntIndicator_of_feasible hU, boxIntIndicator_of_not_feasible (fun hV ↦ h ⟨hU, hV⟩),
      add_zero]
    exact EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)
  · rw [boxIntIndicator_of_not_feasible hU, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    exact EReal.top_add_of_ne_bot (boxIntIndicator_ne_bot α β V)

@[simp, grind =] theorem qmfSurrogateObj_ne_top_iff {m n r : Type*}
    [Fintype m] [Fintype n] [Fintype r]
    (X : Matrix m n ℝ) (α β : ℤ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) :
    qmfSurrogateObj X α β U V ≠ ⊤ ↔
      IsRealFeasibleFactor α β U ∧ IsRealFeasibleFactor α β V := by
  refine ⟨fun hne ↦ by_contra fun hnot ↦ hne (qmfSurrogateObj_eq_top_of_not_feasible X hnot), ?_⟩
  rintro ⟨hU, hV⟩
  rcases isRealFeasibleFactor_iff_exists_intMat.1 hU with ⟨U_int, hUi, rfl⟩
  rcases isRealFeasibleFactor_iff_exists_intMat.1 hV with ⟨V_int, hVi, rfl⟩
  rw [qmfSurrogateObj_eq_qmfObj X hUi hVi]; exact EReal.coe_ne_top _

/-- Global optimality equivalence between constrained QMF and `qmfSurrogateObj`. -/
theorem isMin_qmfSurrogateObj_iff_isMin_qmfObj {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (X : Matrix m n ℝ) {α β : ℤ} {U_int : Matrix m r ℤ} {V_int : Matrix n r ℤ}
    (hU : IsFeasibleFactor α β U_int) (hV : IsFeasibleFactor α β V_int) :
    (∀ (U : Matrix m r ℝ) (V : Matrix n r ℝ),
      qmfSurrogateObj X α β (intMatToReal U_int) (intMatToReal V_int) ≤
        qmfSurrogateObj X α β U V) ↔
      ∀ (U' : Matrix m r ℤ) (V' : Matrix n r ℤ),
        IsFeasibleFactor α β U' → IsFeasibleFactor α β V' →
          qmfObj X U_int V_int ≤ qmfObj X U' V' := by
  rw [qmfSurrogateObj_eq_qmfObj X hU hV]
  refine ⟨fun hmin U' V' hU' hV' ↦ ?_, fun hmin U V ↦ ?_⟩
  · simpa [qmfSurrogateObj_eq_qmfObj X hU' hV'] using hmin (intMatToReal U') (intMatToReal V')
  · by_cases hfeas : IsRealFeasibleFactor α β U ∧ IsRealFeasibleFactor α β V
    · rcases isRealFeasibleFactor_iff_exists_intMat.1 hfeas.1 with ⟨U', hU', rfl⟩
      rcases isRealFeasibleFactor_iff_exists_intMat.1 hfeas.2 with ⟨V', hV', rfl⟩
      rw [qmfSurrogateObj_eq_qmfObj X hU' hV', EReal.coe_le_coe_iff]; exact hmin U' V' hU' hV'
    · rw [qmfSurrogateObj_eq_top_of_not_feasible X hfeas]; exact le_top

end SurrogateObjective

section AssumptionsVerification

/-- Closedness of the real quantized factor set in `Matrix m r ℝ`. -/
theorem isClosed_realFeasibleFactorSet {m r : Type*} (α β : ℤ) :
    IsClosed {U : Matrix m r ℝ | IsRealFeasibleFactor α β U} := by
  let S : Set ℝ := (Int.cast : ℤ → ℝ) '' (quantizedFinset α β : Set ℤ)
  have hS : IsClosed S := ((Finset.finite_toSet (quantizedFinset α β)).image Int.cast).isClosed
  have heq : {U : Matrix m r ℝ | IsRealFeasibleFactor α β U} =
      ⋂ (i : m) (k : r), (fun U : Matrix m r ℝ ↦ U i k) ⁻¹' S := by
    ext U; simp only [Set.mem_ofPred_eq, isRealFeasibleFactor_iff, Set.mem_iInter, Set.mem_preimage,
      S, Set.mem_image, Finset.mem_coe, mem_quantizedFinset, mem_quantizedInterval]
    exact forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm
  exact heq ▸ isClosed_iInter fun i ↦ isClosed_iInter fun k ↦
    hS.preimage (continuous_id.matrix_elem i k)

/-- Properness of `boxIntIndicator α β` when `α ≤ β`. -/
theorem boxIntIndicator_proper {m r : Type*} {α β : ℤ} (hαβ : α ≤ β) :
    TauCeti.IsProper (boxIntIndicator α β : Matrix m r ℝ → EReal) := by
  rw [TauCeti.isProper_iff]
  refine ⟨boxIntIndicator_ne_bot α β, Matrix.of fun _ _ ↦ (α : ℝ), ?_⟩
  rw [ne_eq, boxIntIndicator_eq_top_iff, not_not, isRealFeasibleFactor_iff]
  exact fun _ _ ↦ ⟨α, ⟨le_rfl, hαβ⟩, rfl⟩

/-- Lower semicontinuity of `boxIntIndicator α β` on `Matrix m r ℝ`. -/
theorem boxIntIndicator_lowerSemicontinuous {m r : Type*} (α β : ℤ) :
    LowerSemicontinuous (boxIntIndicator α β : Matrix m r ℝ → EReal) := by
  rw [funext (boxIntIndicator_eq_charIndicator α β),
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff]
  exact isClosed_realFeasibleFactorSet α β

open scoped Matrix.Norms.Frobenius

private lemma frobeniusNorm_eq_norm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNorm A = ‖A‖ := by
  rw [frobeniusNorm_def, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow, frobeniusNormSq_def]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]

private lemma frobeniusNormSq_eq_norm_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNormSq A = ‖A‖ ^ 2 := by rw [← sq_frobeniusNorm, frobeniusNorm_eq_norm]

private lemma frobeniusNorm_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobeniusNorm (A + B) ≤ frobeniusNorm A + frobeniusNorm B := by
  simp only [frobeniusNorm_eq_norm]; exact norm_add_le A B

private lemma frobeniusNorm_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℝ) (A : Matrix m n ℝ) :
    frobeniusNorm (c • A) = |c| * frobeniusNorm A := by
  simp only [frobeniusNorm_eq_norm, norm_smul, Real.norm_eq_abs]

private lemma frobeniusNorm_mul_le {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    frobeniusNorm (A * B) ≤ frobeniusNorm A * frobeniusNorm B := by
  simp only [frobeniusNorm_eq_norm]; exact Matrix.frobenius_norm_mul A B

private lemma frobeniusNormSq_add_eq {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobeniusNormSq (A + B) = frobeniusNormSq A + 2 * frobeniusInner A B + frobeniusNormSq B := by
  simp only [frobeniusNormSq_def, frobeniusInner_def, Matrix.add_apply]
  have h1 : ∀ i : m, ∑ j : n, (A i j + B i j) ^ 2 =
      (∑ j : n, (A i j) ^ 2) + 2 * (∑ j : n, A i j * B i j) + ∑ j : n, (B i j) ^ 2 := fun i ↦ by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma frobeniusNormSq_neg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNormSq (-A) = frobeniusNormSq A := by
  simp only [frobeniusNormSq_def, Matrix.neg_apply, neg_sq]

private lemma frobeniusInner_comm {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobeniusInner A B = frobeniusInner B A := by simp only [frobeniusInner_def, mul_comm]

private lemma frobeniusInner_transpose {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobeniusInner Aᵀ Bᵀ = frobeniusInner A B := by
  rw [frobeniusInner_def, frobeniusInner_def, Finset.sum_comm]; rfl

theorem frobeniusInner_le_mul_frobeniusNorm {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : frobeniusInner A B ≤ frobeniusNorm A * frobeniusNorm B := by
  nlinarith [frobeniusNorm_add_le A B, frobeniusNorm_nonneg (A + B), frobeniusNormSq_add_eq A B,
    sq_frobeniusNorm A, sq_frobeniusNorm B, sq_frobeniusNorm (A + B)]

private lemma frobeniusInner_mul_transpose_right {m n r : Type*}
    [Fintype m] [Fintype n] [Fintype r] (A : Matrix m n ℝ) (B : Matrix m r ℝ) (C : Matrix n r ℝ) :
    frobeniusInner A (B * Cᵀ) = frobeniusInner (A * C) B := by
  simp only [frobeniusInner_def, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Equality of Gram Frobenius norms `\|U^{\mathsf{T}} U\|_{\mathrm{F}} =
\|U U^{\mathsf{T}}\|_{\mathrm{F}}`. -/
theorem frobeniusNorm_transpose_mul_self {m r : Type*} [Fintype m] [Fintype r]
    (U : Matrix m r ℝ) : frobeniusNorm (Uᵀ * U) = frobeniusNorm (U * Uᵀ) := by
  rw [frobeniusNorm_def, frobeniusNorm_def]; congr 1; symm
  calc
    frobeniusNormSq (U * Uᵀ) = frobeniusInner (U * (Uᵀ * U)) U := by
      simp only [frobeniusNormSq_def, sq]
      rw [← frobeniusInner_def, frobeniusInner_mul_transpose_right, Matrix.mul_assoc]
    _ = frobeniusInner (Uᵀ * U) (Uᵀ * U) := by
      rw [← frobeniusInner_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, ← frobeniusInner_mul_transpose_right,
        Matrix.transpose_transpose]
    _ = frobeniusNormSq (Uᵀ * U) := by simp [frobeniusNormSq_def, frobeniusInner_def, sq]

private lemma continuous_sum_real {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    exact ((hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))).congr fun x ↦
      (Finset.sum_insert (f := fun j ↦ f j x) hi).symm

/-- Continuity of `smoothObj X` on `Matrix m r ℝ × Matrix n r ℝ`. -/
theorem smoothObj_continuous {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (X : Matrix m n ℝ) :
    Continuous (fun p : Matrix m r ℝ × Matrix n r ℝ ↦ smoothObj X p.1 p.2) := by
  have hrew : (fun p : Matrix m r ℝ × Matrix n r ℝ ↦ smoothObj X p.1 p.2) =
      fun p ↦ ∑ i : m, ∑ j : n, (X i j - ∑ k : r, p.1 i k * p.2 j k) ^ 2 := by
    ext p; simp [smoothObj_def, frobeniusNormSq_def, Matrix.mul_apply]
  rw [hrew]
  refine continuous_sum_real _ fun i _ ↦ continuous_sum_real _ fun j _ ↦ Continuous.pow ?_ 2
  exact continuous_const.sub <| continuous_sum_real _ fun k _ ↦
    (continuous_fst.matrix_elem i k).mul (continuous_snd.matrix_elem j k)

/-- Properness of `qmfSurrogateObj X α β` when `α ≤ β`. -/
theorem qmfSurrogateObj_proper {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (X : Matrix m n ℝ) {α β : ℤ} (hαβ : α ≤ β) :
    TauCeti.IsProper (fun p : Matrix m r ℝ × Matrix n r ℝ ↦ qmfSurrogateObj X α β p.1 p.2) := by
  rw [TauCeti.isProper_iff]
  refine ⟨fun p ↦ qmfSurrogateObj_ne_bot X α β p.1 p.2,
    (Matrix.of fun _ _ ↦ (α : ℝ), Matrix.of fun _ _ ↦ (α : ℝ)), ?_⟩
  rw [qmfSurrogateObj_ne_top_iff, isRealFeasibleFactor_iff, isRealFeasibleFactor_iff]
  exact ⟨fun _ _ ↦ ⟨α, ⟨le_rfl, hαβ⟩, rfl⟩, fun _ _ ↦ ⟨α, ⟨le_rfl, hαβ⟩, rfl⟩⟩

/-- Lower semicontinuity of `qmfSurrogateObj X α β` on `Matrix m r ℝ × Matrix n r ℝ`. -/
theorem qmfSurrogateObj_lowerSemicontinuous {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (X : Matrix m n ℝ) (α β : ℤ) :
    LowerSemicontinuous (fun p : Matrix m r ℝ × Matrix n r ℝ ↦ qmfSurrogateObj X α β p.1 p.2) := by
  have h0U : LowerSemicontinuous (fun p : Matrix m r ℝ × Matrix n r ℝ ↦
      (smoothObj X p.1 p.2 : EReal) + boxIntIndicator α β p.1) :=
    ((EReal.continuous_coe_iff.2 (smoothObj_continuous X)).lowerSemicontinuous).add'
      ((boxIntIndicator_lowerSemicontinuous α β).comp continuous_fst) fun p ↦
      EReal.continuousAt_add (.inr (boxIntIndicator_ne_bot α β p.1)) (.inl (EReal.coe_ne_bot _))
  convert h0U.add' ((boxIntIndicator_lowerSemicontinuous α β).comp continuous_snd) fun p ↦
    EReal.continuousAt_add (.inr (boxIntIndicator_ne_bot α β p.2))
      (.inl (ne_bot_of_le_ne_bot EReal.zero_ne_bot
        (add_nonneg (by exact_mod_cast smoothObj_nonneg X p.1 p.2)
          (boxIntIndicator_nonneg α β p.1)))) using 1
  ext p; rfl

/-- Partial gradient `\nabla_U f_0(U, V) = 2 (U V^{\mathsf{T}} - X) V` of `smoothObj` in `U`. -/
def gradUObj {m n r : Type*} [Fintype n] [Fintype r]
    (X : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) : Matrix m r ℝ :=
  (2 : ℝ) • ((U * Vᵀ - X) * V)

theorem gradUObj_def {m n r : Type*} [Fintype n] [Fintype r]
    (X : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) :
    gradUObj X U V = (2 : ℝ) • ((U * Vᵀ - X) * V) := by rfl

/-- Partial gradient `\nabla_V f_0(U, V) = 2 (U V^{\mathsf{T}} - X)^{\mathsf{T}} U` in `V`. -/
def gradVObj {m n r : Type*} [Fintype m] [Fintype r]
    (X : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) : Matrix n r ℝ :=
  (2 : ℝ) • ((U * Vᵀ - X)ᵀ * U)

theorem gradVObj_def {m n r : Type*} [Fintype m] [Fintype r]
    (X : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) :
    gradVObj X U V = (2 : ℝ) • ((U * Vᵀ - X)ᵀ * U) := by rfl

/-- Partial-gradient Lipschitz modulus `L_1(V) = 2 \|V^{\mathsf{T}} V\|_{\mathrm{F}}`. -/
def lipschitzModU {n r : Type*} [Fintype n] [Fintype r] (V : Matrix n r ℝ) : ℝ :=
  2 * frobeniusNorm (Vᵀ * V)

theorem lipschitzModU_def {n r : Type*} [Fintype n] [Fintype r] (V : Matrix n r ℝ) :
    lipschitzModU V = 2 * frobeniusNorm (Vᵀ * V) := by rfl

/-- Partial-gradient Lipschitz modulus `L_2(U) = 2 \|U^{\mathsf{T}} U\|_{\mathrm{F}}`. -/
def lipschitzModV {m r : Type*} [Fintype m] [Fintype r] (U : Matrix m r ℝ) : ℝ :=
  2 * frobeniusNorm (Uᵀ * U)

theorem lipschitzModV_def {m r : Type*} [Fintype m] [Fintype r] (U : Matrix m r ℝ) :
    lipschitzModV U = 2 * frobeniusNorm (Uᵀ * U) := by rfl

private lemma smoothObj_transpose {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (X : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) :
    smoothObj X U V = smoothObj Xᵀ V U := by
  rw [smoothObj_def, smoothObj_def, ← frobeniusNormSq_transpose (X - U * Vᵀ),
    Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma gradVObj_eq_gradUObj_transpose {m n r : Type*} [Fintype m] [Fintype r]
    (X : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) :
    gradVObj X U V = gradUObj Xᵀ V U := by
  rw [gradVObj_def, gradUObj_def, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- Exact second-order directional Taylor identity for `smoothObj` in `U`. -/
theorem smoothObj_sub_gradU_inner {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (X : Matrix m n ℝ) (U₁ U₂ : Matrix m r ℝ) (V : Matrix n r ℝ) :
    smoothObj X U₁ V - smoothObj X U₂ V - frobeniusInner (gradUObj X U₂ V) (U₁ - U₂) =
      frobeniusNormSq ((U₁ - U₂) * Vᵀ) := by
  have hdecomp : X - U₁ * Vᵀ = -((U₂ * Vᵀ - X) + (U₁ - U₂) * Vᵀ) := by rw [Matrix.sub_mul]; abel
  have hneg₂ : X - U₂ * Vᵀ = -(U₂ * Vᵀ - X) := by abel
  rw [smoothObj_def, smoothObj_def, hdecomp, hneg₂, frobeniusNormSq_neg, frobeniusNormSq_neg,
    frobeniusNormSq_add_eq, gradUObj_def]
  have hlin : frobeniusInner ((2 : ℝ) • ((U₂ * Vᵀ - X) * V)) (U₁ - U₂) =
      2 * frobeniusInner (U₂ * Vᵀ - X) ((U₁ - U₂) * Vᵀ) := by
    rw [frobeniusInner_mul_transpose_right]
    simp only [frobeniusInner_def, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlin]; ring

/-- Exact second-order directional Taylor identity for `smoothObj` in `V`. -/
theorem smoothObj_sub_gradV_inner {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (X : Matrix m n ℝ) (U : Matrix m r ℝ) (V₁ V₂ : Matrix n r ℝ) :
    smoothObj X U V₁ - smoothObj X U V₂ - frobeniusInner (gradVObj X U V₂) (V₁ - V₂) =
      frobeniusNormSq (U * (V₁ - V₂)ᵀ) := by
  rw [smoothObj_transpose X U V₁, smoothObj_transpose X U V₂, gradVObj_eq_gradUObj_transpose,
    smoothObj_sub_gradU_inner, ← frobeniusNormSq_transpose ((V₁ - V₂) * Uᵀ),
    Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Global Lipschitz continuity of `U \mapsto \nabla_U f_0(U, V)` with modulus
`2 \|V^{\mathsf{T}} V\|_{\mathrm{F}}`. -/
theorem gradUObj_lipschitz {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (X : Matrix m n ℝ) (U₁ U₂ : Matrix m r ℝ) (V : Matrix n r ℝ) :
    frobeniusNorm (gradUObj X U₁ V - gradUObj X U₂ V) ≤
      (2 * frobeniusNorm (Vᵀ * V)) * frobeniusNorm (U₁ - U₂) := by
  have hdiff : gradUObj X U₁ V - gradUObj X U₂ V = (2 : ℝ) • ((U₁ - U₂) * (Vᵀ * V)) := by
    rw [gradUObj_def, gradUObj_def, ← smul_sub, ← Matrix.sub_mul, sub_sub_sub_cancel_right,
      ← Matrix.sub_mul, Matrix.mul_assoc]
  rw [hdiff, frobeniusNorm_smul, abs_of_pos two_pos]
  linarith [frobeniusNorm_mul_le (U₁ - U₂) (Vᵀ * V)]

/-- Global Lipschitz continuity of `V \mapsto \nabla_V f_0(U, V)` with modulus
`2 \|U^{\mathsf{T}} U\|_{\mathrm{F}}`. -/
theorem gradVObj_lipschitz {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (X : Matrix m n ℝ) (U : Matrix m r ℝ) (V₁ V₂ : Matrix n r ℝ) :
    frobeniusNorm (gradVObj X U V₁ - gradVObj X U V₂) ≤
      (2 * frobeniusNorm (Uᵀ * U)) * frobeniusNorm (V₁ - V₂) := by
  rw [gradVObj_eq_gradUObj_transpose, gradVObj_eq_gradUObj_transpose]
  exact gradUObj_lipschitz Xᵀ V₁ V₂ U

private lemma frobeniusNormSq_le_of_mem_Icc {m r : Type*} [Fintype m] [Fintype r]
    {a b : ℝ} {U : Matrix m r ℝ} (hU : ∀ i k, U i k ∈ Set.Icc a b) :
    frobeniusNormSq U ≤ (Fintype.card m * Fintype.card r : ℝ) * max |a| |b| ^ 2 := by
  rw [frobeniusNormSq_def]
  have hentry : ∀ i k, (U i k) ^ 2 ≤ max |a| |b| ^ 2 := fun i k ↦ by
    rcases hU i k with ⟨h₁, h₂⟩
    have habs : |U i k| ≤ max |a| |b| := abs_le.2
      ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
        by linarith [le_abs_self b, le_max_right |a| |b|]⟩
    nlinarith [abs_nonneg (U i k), sq_abs (U i k)]
  exact (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ hentry i k).trans_eq
    (by simp [mul_assoc])

/-- Uniform box bounds and `L_1(V)` / `L_2(U)` bounds for feasible real factors. -/
theorem lipschitzMod_bounds_of_feasible {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    {α β : ℤ} {U : Matrix m r ℝ} {V : Matrix n r ℝ}
    (hU : IsRealFeasibleFactor α β U) (hV : IsRealFeasibleFactor α β V) :
    (∀ i k, U i k ∈ Set.Icc (α : ℝ) (β : ℝ)) ∧ (∀ j k, V j k ∈ Set.Icc (α : ℝ) (β : ℝ)) ∧
      0 ≤ lipschitzModU V ∧
      lipschitzModU V ≤
        2 * ((Fintype.card n * Fintype.card r : ℝ) * max |(α : ℝ)| |(β : ℝ)| ^ 2) ∧
      0 ≤ lipschitzModV U ∧
      lipschitzModV U ≤
        2 * ((Fintype.card m * Fintype.card r : ℝ) * max |(α : ℝ)| |(β : ℝ)| ^ 2) := by
  have hUb := mem_Icc_of_isRealFeasibleFactor hU
  have hVb := mem_Icc_of_isRealFeasibleFactor hV
  have hVmul : frobeniusNorm (Vᵀ * V) ≤ frobeniusNormSq V := by
    simpa [frobeniusNorm_transpose, ← sq, sq_frobeniusNorm] using frobeniusNorm_mul_le Vᵀ V
  have hUmul : frobeniusNorm (Uᵀ * U) ≤ frobeniusNormSq U := by
    simpa [frobeniusNorm_transpose, ← sq, sq_frobeniusNorm] using frobeniusNorm_mul_le Uᵀ U
  rw [lipschitzModU_def, lipschitzModV_def]
  exact ⟨hUb, hVb, mul_nonneg zero_le_two (frobeniusNorm_nonneg _),
    by linarith [frobeniusNormSq_le_of_mem_Icc hVb],
    mul_nonneg zero_le_two (frobeniusNorm_nonneg _),
    by linarith [frobeniusNormSq_le_of_mem_Icc hUb]⟩

/-- Boundedness of feasible iterate sequences `(U k, V k)` and uniform bounds on `L_1`, `L_2`. -/
theorem prop_assumptions_iterates_bounded {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    {α β : ℤ} {U : ℕ → Matrix m r ℝ} {V : ℕ → Matrix n r ℝ}
    (hU : ∀ k, IsRealFeasibleFactor α β (U k)) (hV : ∀ k, IsRealFeasibleFactor α β (V k)) :
    (∀ k i s, U k i s ∈ Set.Icc (α : ℝ) (β : ℝ)) ∧
      (∀ k j s, V k j s ∈ Set.Icc (α : ℝ) (β : ℝ)) ∧
      ∃ C₁ C₂ : ℝ, ∀ k,
        0 ≤ lipschitzModU (V k) ∧ lipschitzModU (V k) ≤ C₁ ∧
          0 ≤ lipschitzModV (U k) ∧ lipschitzModV (U k) ≤ C₂ :=
  ⟨fun k ↦ mem_Icc_of_isRealFeasibleFactor (hU k), fun k ↦ mem_Icc_of_isRealFeasibleFactor (hV k),
    2 * ((Fintype.card n * Fintype.card r : ℝ) * max |(α : ℝ)| |(β : ℝ)| ^ 2),
    2 * ((Fintype.card m * Fintype.card r : ℝ) * max |(α : ℝ)| |(β : ℝ)| ^ 2),
    fun k ↦ (lipschitzMod_bounds_of_feasible (hU k) (hV k)).2.2⟩

/-- Joint Euclidean norm `\|(U, V)\|_2 = \sqrt{\|U\|_{\mathrm{F}}^2 + \|V\|_{\mathrm{F}}^2}`. -/
def jointFrobeniusNorm {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (U : Matrix m r ℝ) (V : Matrix n r ℝ) : ℝ :=
  Real.sqrt (frobeniusNormSq U + frobeniusNormSq V)

theorem jointFrobeniusNorm_def {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (U : Matrix m r ℝ) (V : Matrix n r ℝ) :
    jointFrobeniusNorm U V = Real.sqrt (frobeniusNormSq U + frobeniusNormSq V) := by rfl

private lemma cross_grad_bound {a b r : Type*} [Fintype a] [Fintype b] [Fintype r]
    {BA BB : ℝ} (hBA : 0 ≤ BA) (M : Matrix a b ℝ) (A : Matrix a r ℝ)
    (B₁ B₂ : Matrix b r ℝ) (hA : frobeniusNorm A ≤ BA) (hB₁ : frobeniusNorm B₁ ≤ BB)
    (hB₂ : frobeniusNorm B₂ ≤ BB) :
    frobeniusNorm (gradUObj M A B₁ - gradUObj M A B₂) ≤
      (4 * BA * BB + 2 * frobeniusNorm M) * frobeniusNorm (B₁ - B₂) := by
  have hid : gradUObj M A B₁ - gradUObj M A B₂ =
      (2 : ℝ) • (A * ((B₁ - B₂)ᵀ * B₁ + B₂ᵀ * (B₁ - B₂)) + -(M * (B₁ - B₂))) := by
    rw [gradUObj_def, gradUObj_def, ← smul_sub]; congr 1
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.transpose_sub, Matrix.mul_sub,
      Matrix.mul_assoc]; abel
  rw [hid, frobeniusNorm_smul, abs_of_pos two_pos]
  have hBsum : frobeniusNorm ((B₁ - B₂)ᵀ * B₁ + B₂ᵀ * (B₁ - B₂)) ≤
      2 * BB * frobeniusNorm (B₁ - B₂) := by
    have h2 := frobeniusNorm_mul_le (B₁ - B₂)ᵀ B₁
    have h3 := frobeniusNorm_mul_le B₂ᵀ (B₁ - B₂)
    rw [frobeniusNorm_transpose] at h2 h3
    nlinarith [frobeniusNorm_add_le ((B₁ - B₂)ᵀ * B₁) (B₂ᵀ * (B₁ - B₂)),
      frobeniusNorm_nonneg (B₁ - B₂)]
  have hAmul := (frobeniusNorm_mul_le A ((B₁ - B₂)ᵀ * B₁ + B₂ᵀ * (B₁ - B₂))).trans
    (mul_le_mul hA hBsum (frobeniusNorm_nonneg _) hBA)
  have hMmul : frobeniusNorm (-(M * (B₁ - B₂))) ≤ frobeniusNorm M * frobeniusNorm (B₁ - B₂) := by
    rw [frobeniusNorm_def, frobeniusNormSq_neg, ← frobeniusNorm_def]
    exact frobeniusNorm_mul_le M (B₁ - B₂)
  linarith [frobeniusNorm_add_le (A * ((B₁ - B₂)ᵀ * B₁ + B₂ᵀ * (B₁ - B₂))) (-(M * (B₁ - B₂)))]

/-- Joint Lipschitz continuity of `(\nabla_U f_0, \nabla_V f_0)` on `[\alpha, \beta]`. -/
theorem prop_assumptions_full_grad_lipschitz {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (X : Matrix m n ℝ) (α β : ℤ) :
    ∃ M > (0 : ℝ), ∀ (U₁ U₂ : Matrix m r ℝ) (V₁ V₂ : Matrix n r ℝ),
      (∀ i k, U₁ i k ∈ Set.Icc (α : ℝ) (β : ℝ)) → (∀ i k, U₂ i k ∈ Set.Icc (α : ℝ) (β : ℝ)) →
      (∀ j k, V₁ j k ∈ Set.Icc (α : ℝ) (β : ℝ)) → (∀ j k, V₂ j k ∈ Set.Icc (α : ℝ) (β : ℝ)) →
        jointFrobeniusNorm (gradUObj X U₁ V₁ - gradUObj X U₂ V₂)
            (gradVObj X U₁ V₁ - gradVObj X U₂ V₂) ≤
          M * jointFrobeniusNorm (U₁ - U₂) (V₁ - V₂) := by
  let BU := Real.sqrt ((Fintype.card m * Fintype.card r : ℝ) * max |(α : ℝ)| |(β : ℝ)| ^ 2)
  let BV := Real.sqrt ((Fintype.card n * Fintype.card r : ℝ) * max |(α : ℝ)| |(β : ℝ)| ^ 2)
  let M : ℝ := 2 * BV ^ 2 + 2 * BU ^ 2 + 8 * BU * BV + 4 * frobeniusNorm X + 1
  have hBU : 0 ≤ BU := Real.sqrt_nonneg _; have hBV : 0 ≤ BV := Real.sqrt_nonneg _
  refine ⟨M, by dsimp only [M]; positivity [frobeniusNorm_nonneg X],
    fun U₁ U₂ V₁ V₂ hU₁ hU₂ hV₁ hV₂ ↦ ?_⟩
  have hU₁b : frobeniusNorm U₁ ≤ BU := Real.sqrt_le_sqrt (frobeniusNormSq_le_of_mem_Icc hU₁)
  have hU₂b : frobeniusNorm U₂ ≤ BU := Real.sqrt_le_sqrt (frobeniusNormSq_le_of_mem_Icc hU₂)
  have hV₁b : frobeniusNorm V₁ ≤ BV := Real.sqrt_le_sqrt (frobeniusNormSq_le_of_mem_Icc hV₁)
  have hV₂b : frobeniusNorm V₂ ≤ BV := Real.sqrt_le_sqrt (frobeniusNormSq_le_of_mem_Icc hV₂)
  have hBV_sq : frobeniusNorm (V₁ᵀ * V₁) ≤ BV ^ 2 :=
    (frobeniusNorm_mul_le V₁ᵀ V₁).trans
      (by rw [frobeniusNorm_transpose]; nlinarith [frobeniusNorm_nonneg V₁])
  have hBU_sq : frobeniusNorm (U₂ᵀ * U₂) ≤ BU ^ 2 :=
    (frobeniusNorm_mul_le U₂ᵀ U₂).trans
      (by rw [frobeniusNorm_transpose]; nlinarith [frobeniusNorm_nonneg U₂])
  have hU₁₂ : frobeniusNorm (gradUObj X U₁ V₁ - gradUObj X U₂ V₁) ≤
      2 * BV ^ 2 * frobeniusNorm (U₁ - U₂) :=
    (gradUObj_lipschitz X U₁ U₂ V₁).trans (by nlinarith [frobeniusNorm_nonneg (U₁ - U₂)])
  have hU₂₂ := cross_grad_bound hBU X U₂ V₁ V₂ hU₂b hV₁b hV₂b
  have hV₂₂ : frobeniusNorm (gradVObj X U₂ V₁ - gradVObj X U₂ V₂) ≤
      2 * BU ^ 2 * frobeniusNorm (V₁ - V₂) :=
    (gradVObj_lipschitz X U₂ V₁ V₂).trans (by nlinarith [frobeniusNorm_nonneg (V₁ - V₂)])
  have hV₁₂ : frobeniusNorm (gradVObj X U₁ V₁ - gradVObj X U₂ V₁) ≤
      (4 * BU * BV + 2 * frobeniusNorm X) * frobeniusNorm (U₁ - U₂) := by
    rw [gradVObj_eq_gradUObj_transpose, gradVObj_eq_gradUObj_transpose, ← frobeniusNorm_transpose X]
    nlinarith [cross_grad_bound hBV Xᵀ V₁ U₁ U₂ hV₁b hU₁b hU₂b, frobeniusNorm_nonneg (U₁ - U₂)]
  have hsU : gradUObj X U₁ V₁ - gradUObj X U₂ V₂ =
      (gradUObj X U₁ V₁ - gradUObj X U₂ V₁) + (gradUObj X U₂ V₁ - gradUObj X U₂ V₂) := by abel
  have hsV : gradVObj X U₁ V₁ - gradVObj X U₂ V₂ =
      (gradVObj X U₁ V₁ - gradVObj X U₂ V₁) + (gradVObj X U₂ V₁ - gradVObj X U₂ V₂) := by abel
  have hUtot := hsU ▸ frobeniusNorm_add_le (gradUObj X U₁ V₁ - gradUObj X U₂ V₁)
    (gradUObj X U₂ V₁ - gradUObj X U₂ V₂)
  have hVtot := hsV ▸ frobeniusNorm_add_le (gradVObj X U₁ V₁ - gradVObj X U₂ V₁)
    (gradVObj X U₂ V₁ - gradVObj X U₂ V₂)
  let J := jointFrobeniusNorm (U₁ - U₂) (V₁ - V₂)
  have hjU : frobeniusNorm (U₁ - U₂) ≤ J :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (frobeniusNormSq_nonneg _))
  have hjV : frobeniusNorm (V₁ - V₂) ≤ J :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_left (frobeniusNormSq_nonneg _))
  have hJ_nn : 0 ≤ J := (frobeniusNorm_nonneg _).trans hjU
  have hsum : jointFrobeniusNorm (gradUObj X U₁ V₁ - gradUObj X U₂ V₂)
      (gradVObj X U₁ V₁ - gradVObj X U₂ V₂) ≤
      frobeniusNorm (gradUObj X U₁ V₁ - gradUObj X U₂ V₂) +
        frobeniusNorm (gradVObj X U₁ V₁ - gradVObj X U₂ V₂) := by
    rw [jointFrobeniusNorm_def]
    refine Real.sqrt_le_iff.2 ⟨add_nonneg (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _), ?_⟩
    rw [← sq_frobeniusNorm, ← sq_frobeniusNorm]
    nlinarith [frobeniusNorm_nonneg (gradUObj X U₁ V₁ - gradUObj X U₂ V₂),
      frobeniusNorm_nonneg (gradVObj X U₁ V₁ - gradVObj X U₂ V₂)]
  have hK1 := mul_le_mul_of_nonneg_left hjU (by positivity : 0 ≤ 2 * BV ^ 2)
  have hK2 := mul_le_mul_of_nonneg_left hjV
    (by positivity [frobeniusNorm_nonneg X] : 0 ≤ 4 * BU * BV + 2 * frobeniusNorm X)
  have hK3 := mul_le_mul_of_nonneg_left hjU
    (by positivity [frobeniusNorm_nonneg X] : 0 ≤ 4 * BU * BV + 2 * frobeniusNorm X)
  have hK4 := mul_le_mul_of_nonneg_left hjV (by positivity : 0 ≤ 2 * BU ^ 2)
  dsimp only [M]; linarith

theorem one_le_norm_sub_of_realFeasible_ne {a b : Type*} [Fintype a] [Fintype b]
    {α β : ℤ} {M₁ M₂ : Matrix a b ℝ} (h₁ : IsRealFeasibleFactor α β M₁)
    (h₂ : IsRealFeasibleFactor α β M₂) (hne : M₁ ≠ M₂) : (1 : ℝ) ≤ ‖M₁ - M₂‖ := by
  obtain ⟨i₀, k₀, hik⟩ : ∃ i k, M₁ i k ≠ M₂ i k := by
    by_contra hall; push Not at hall; exact hne (Matrix.ext hall)
  rcases isRealFeasibleFactor_iff.1 h₁ i₀ k₀ with ⟨z₁, _, hz₁⟩
  rcases isRealFeasibleFactor_iff.1 h₂ i₀ k₀ with ⟨z₂, _, hz₂⟩
  have hreal : (1 : ℝ) ≤ |M₁ i₀ k₀ - M₂ i₀ k₀| := by
    rw [hz₁, hz₂, ← Int.cast_sub, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 fun h ↦ hik (by rw [hz₁, hz₂, h]))
  have hrow := Finset.single_le_sum (f := fun k ↦ (M₁ i₀ k - M₂ i₀ k) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k₀)
  have hmat : ∑ k : b, (M₁ i₀ k - M₂ i₀ k) ^ 2 ≤ frobeniusNormSq (M₁ - M₂) := by
    rw [frobeniusNormSq_def]; simpa only [Matrix.sub_apply] using Finset.single_le_sum
      (f := fun i ↦ ∑ k : b, (M₁ i k - M₂ i k) ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
  rw [← frobeniusNorm_eq_norm, frobeniusNorm_def]
  simpa using Real.sqrt_le_sqrt (by nlinarith [sq_abs (M₁ i₀ k₀ - M₂ i₀ k₀)] : (1 : ℝ) ≤ _)

/-- Distinct integer-valued factor pairs lie at Frobenius product distance at least `1`. -/
theorem one_le_dist_of_realFeasible_ne {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    {α β : ℤ} {p q : Matrix m r ℝ × Matrix n r ℝ}
    (hpU : IsRealFeasibleFactor α β p.1) (hpV : IsRealFeasibleFactor α β p.2)
    (hqU : IsRealFeasibleFactor α β q.1) (hqV : IsRealFeasibleFactor α β q.2) (hne : p ≠ q) :
    (1 : ℝ) ≤ dist p q := by
  rw [Prod.dist_eq]
  by_cases h1 : p.1 = q.1
  · exact (dist_eq_norm p.2 q.2 ▸
      one_le_norm_sub_of_realFeasible_ne hpV hqV fun h2 ↦ hne (Prod.ext h1 h2)).trans
      (le_max_right _ _)
  · exact (dist_eq_norm p.1 q.1 ▸ one_le_norm_sub_of_realFeasible_ne hpU hqU h1).trans
      (le_max_left _ _)

private lemma eq_of_mem_ball_feasible {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    {α β : ℤ} {p z : Matrix m r ℝ × Matrix n r ℝ} (hp : p ∈ Metric.ball z (1 / 2))
    (hpU : IsRealFeasibleFactor α β p.1) (hpV : IsRealFeasibleFactor α β p.2)
    (hzU : IsRealFeasibleFactor α β z.1) (hzV : IsRealFeasibleFactor α β z.2) : p = z := by
  by_contra hne
  linarith [one_le_dist_of_realFeasible_ne hpU hpV hzU hzV hne, Metric.mem_ball.1 hp]

/-- Local metric Kurdyka--Łojasiewicz property of `qmfSurrogateObj X α β` at every feasible
quantized factor pair `(U_star, V_star)` with power profile `lojasiewiczProfile 1 (1 / 2)`. -/
theorem qmfSurrogateObj_hasLocalMetricKLAt {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (X : Matrix m n ℝ) {α β : ℤ} {U_star : Matrix m r ℝ} {V_star : Matrix n r ℝ}
    (hU : IsRealFeasibleFactor α β U_star) (hV : IsRealFeasibleFactor α β V_star) :
    TauCeti.HasLocalMetricKLAt
      (fun p : Matrix m r ℝ × Matrix n r ℝ ↦ qmfSurrogateObj X α β p.1 p.2) (U_star, V_star) := by
  refine ⟨(qmfSurrogateObj_ne_top_iff X α β U_star V_star).2 ⟨hU, hV⟩,
    qmfSurrogateObj_ne_bot X α β U_star V_star, Metric.ball (U_star, V_star) (1 / 2),
    Metric.ball_mem_nhds _ (by norm_num), 1, TauCeti.lojasiewiczProfile 1 (1 / 2),
    TauCeti.isDesingularizingOn_lojasiewiczProfile zero_lt_one zero_lt_one
      ⟨by norm_num, by norm_num⟩, fun p hp htop _ hmem ↦ ?_⟩
  have hpf := (qmfSurrogateObj_ne_top_iff X α β p.1 p.2).1 htop
  rw [eq_of_mem_ball_feasible hp hpf.1 hpf.2 hU hV] at hmem
  exact absurd hmem.1 (lt_irrefl _)

/-- Global subdifferential Kurdyka--Łojasiewicz property (`VariationalAnalysis.IsSubdiffKLFun`)
of `qmfSurrogateObj X α β`. -/
theorem qmfSurrogateObj_isSubdiffKLFun {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (X : Matrix m n ℝ) (α β : ℤ) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun p : Matrix m r ℝ × Matrix n r ℝ ↦ qmfSurrogateObj X α β p.1 p.2) := by
  rw [VariationalAnalysis.isSubdiffKLFun_iff]
  rintro ⟨U_star, V_star⟩ ⟨ξ, hξ⟩
  have htop := (VariationalAnalysis.mem_limitingSubdiff_iff.1 hξ).2.1
  have hf := (qmfSurrogateObj_ne_top_iff X α β U_star V_star).1 htop
  refine ⟨qmfSurrogateObj_ne_bot X α β U_star V_star, htop, Metric.ball (U_star, V_star) (1 / 2),
    Metric.ball_mem_nhds _ (by norm_num), 1, TauCeti.lojasiewiczProfile 1 (1 / 2),
    TauCeti.isDesingularizingOn_lojasiewiczProfile zero_lt_one zero_lt_one
      ⟨by norm_num, by norm_num⟩, fun p hp _ hptop hmem ↦ ?_⟩
  have hpf := (qmfSurrogateObj_ne_top_iff X α β p.1 p.2).1 hptop
  rw [eq_of_mem_ball_feasible hp hpf.1 hpf.2 hf.1 hf.2] at hmem
  exact absurd hmem.1 (lt_irrefl _)

end AssumptionsVerification

section PALMConvergence

open scoped Matrix.Norms.Frobenius ENNReal

/-- Equivalence between `TauCeti.moreauYosidaResolvent` with parameter `γ⁻¹` and global
minimization of `\varphi(U') + \frac{\gamma}{2} \|U' - W\|_{\mathrm{F}}^2` for `γ > 0`. -/
theorem mem_moreauYosidaResolvent_iff_isMinOn_frobeniusNormSq {m r : Type*}
    [Fintype m] [Fintype r] (φ : Matrix m r ℝ → EReal) {γ : ℝ} (hγ : 0 < γ) (W U : Matrix m r ℝ) :
    U ∈ TauCeti.moreauYosidaResolvent φ (Real.toNNReal γ⁻¹) W ↔
      IsMinOn (fun U' ↦ φ U' + ((γ / 2 * frobeniusNormSq (U' - W) : ℝ) : EReal)) Set.univ U := by
  have hτ : (0 : ℝ≥0) < Real.toNNReal γ⁻¹ := Real.toNNReal_pos.2 (inv_pos.2 hγ)
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn]; congr! with z
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ W z]; congr 1
  rw [dist_comm, dist_eq_norm, ← frobeniusNormSq_eq_norm_sq,
    Real.coe_toNNReal γ⁻¹ (inv_nonneg.2 hγ.le)]
  field_simp [hγ.ne']

/-- PALM iterate predicate for `qmfSurrogateObj X α β` with step sizes
`c k > 2 \|(V k)^{\mathsf{T}} V k\|_{\mathrm{F}}` and
`d k > 2 \|(U (k + 1))^{\mathsf{T}} U (k + 1)\|_{\mathrm{F}}`. -/
def IsPALMSequence {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (X : Matrix m n ℝ) (α β : ℤ) (c d : ℕ → ℝ)
    (U : ℕ → Matrix m r ℝ) (V : ℕ → Matrix n r ℝ) : Prop :=
  ∀ k,
    2 * frobeniusNorm ((V k)ᵀ * V k) < c k ∧
    2 * frobeniusNorm ((U (k + 1))ᵀ * U (k + 1)) < d k ∧
    IsMinOn (fun U' ↦ boxIntIndicator α β U' +
        ((c k / 2 *
          frobeniusNormSq (U' - (U k - (1 / c k) • gradUObj X (U k) (V k))) : ℝ) : EReal))
      Set.univ (U (k + 1)) ∧
    IsMinOn (fun V' ↦ boxIntIndicator α β V' +
        ((d k / 2 *
          frobeniusNormSq (V' - (V k - (1 / d k) • gradVObj X (U (k + 1)) (V k))) : ℝ) : EReal))
      Set.univ (V (k + 1))

@[grind =] theorem isPALMSequence_iff {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    {X : Matrix m n ℝ} {α β : ℤ} {c d : ℕ → ℝ}
    {U : ℕ → Matrix m r ℝ} {V : ℕ → Matrix n r ℝ} :
    IsPALMSequence X α β c d U V ↔
      ∀ k,
        2 * frobeniusNorm ((V k)ᵀ * V k) < c k ∧
        2 * frobeniusNorm ((U (k + 1))ᵀ * U (k + 1)) < d k ∧
        IsMinOn (fun U' ↦ boxIntIndicator α β U' +
            ((c k / 2 *
              frobeniusNormSq (U' - (U k - (1 / c k) • gradUObj X (U k) (V k))) : ℝ) : EReal))
          Set.univ (U (k + 1)) ∧
        IsMinOn (fun V' ↦ boxIntIndicator α β V' +
            ((d k / 2 *
              frobeniusNormSq (V' - (V k - (1 / d k) • gradVObj X (U (k + 1)) (V k))) : ℝ) :
              EReal))
          Set.univ (V (k + 1)) := by rfl

/-- Quadratic descent upper bound for `smoothObj` in `U` (`L_1(V)/2 = \|V^{\mathsf{T}} V\|_F`). -/
theorem smoothObj_quad_descent_left {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (X : Matrix m n ℝ) (U₁ U₂ : Matrix m r ℝ) (V : Matrix n r ℝ) :
    smoothObj X U₁ V ≤
      smoothObj X U₂ V + frobeniusInner (gradUObj X U₂ V) (U₁ - U₂) +
        frobeniusNorm (Vᵀ * V) * frobeniusNormSq (U₁ - U₂) := by
  have hid := smoothObj_sub_gradU_inner X U₁ U₂ V
  have hrem : frobeniusNormSq ((U₁ - U₂) * Vᵀ) ≤
      frobeniusNorm (Vᵀ * V) * frobeniusNormSq (U₁ - U₂) :=
    calc
      frobeniusNormSq ((U₁ - U₂) * Vᵀ) = frobeniusInner ((U₁ - U₂) * (Vᵀ * V)) (U₁ - U₂) := by
        simp only [frobeniusNormSq_def, sq]
        rw [← frobeniusInner_def, frobeniusInner_mul_transpose_right, Matrix.mul_assoc]
      _ ≤ (frobeniusNorm (U₁ - U₂) * frobeniusNorm (Vᵀ * V)) * frobeniusNorm (U₁ - U₂) :=
        (frobeniusInner_le_mul_frobeniusNorm _ _).trans
          (mul_le_mul_of_nonneg_right (frobeniusNorm_mul_le _ _) (frobeniusNorm_nonneg _))
      _ = frobeniusNorm (Vᵀ * V) * frobeniusNormSq (U₁ - U₂) := by
        rw [← sq_frobeniusNorm]; ring
  linarith

/-- Quadratic descent upper bound for `smoothObj` in `V` (`L_2(U)/2 = \|U^{\mathsf{T}} U\|_F`). -/
theorem smoothObj_quad_descent_right {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (X : Matrix m n ℝ) (U : Matrix m r ℝ) (V₁ V₂ : Matrix n r ℝ) :
    smoothObj X U V₁ ≤
      smoothObj X U V₂ + frobeniusInner (gradVObj X U V₂) (V₁ - V₂) +
        frobeniusNorm (Uᵀ * U) * frobeniusNormSq (V₁ - V₂) := by
  rw [smoothObj_transpose X U V₁, smoothObj_transpose X U V₂, gradVObj_eq_gradUObj_transpose]
  exact smoothObj_quad_descent_left Xᵀ V₁ V₂ U

private lemma isRealFeasibleFactor_of_isMinOn_boxInt {m r : Type*} [Fintype m] [Fintype r]
    {α β : ℤ} (hαβ : α ≤ β) {γ : ℝ} {W U : Matrix m r ℝ}
    (hmin : IsMinOn (fun U' ↦ boxIntIndicator α β U' +
      ((γ / 2 * frobeniusNormSq (U' - W) : ℝ) : EReal)) Set.univ U) :
    IsRealFeasibleFactor α β U := by
  let U₀ : Matrix m r ℝ := Matrix.of fun _ _ ↦ (α : ℝ)
  have hle : boxIntIndicator α β U + ((γ / 2 * frobeniusNormSq (U - W) : ℝ) : EReal) ≤
      boxIntIndicator α β U₀ + ((γ / 2 * frobeniusNormSq (U₀ - W) : ℝ) : EReal) :=
    hmin (Set.mem_univ U₀)
  have hU₀ : IsRealFeasibleFactor α β U₀ :=
    isRealFeasibleFactor_iff.2 fun _ _ ↦ ⟨α, ⟨le_rfl, hαβ⟩, rfl⟩
  rw [boxIntIndicator_of_feasible hU₀, zero_add] at hle
  by_contra hnot
  rw [boxIntIndicator_of_not_feasible hnot,
    EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), top_le_iff] at hle
  exact EReal.coe_ne_top _ hle

private lemma prox_linear_ineq {m r : Type*} [Fintype m] [Fintype r]
    {α β : ℤ} {γ : ℝ} (hγ : 0 < γ) {U_cur U_next G : Matrix m r ℝ}
    (hcur : IsRealFeasibleFactor α β U_cur) (hnext : IsRealFeasibleFactor α β U_next)
    (hmin : IsMinOn (fun U' ↦ boxIntIndicator α β U' +
      ((γ / 2 * frobeniusNormSq (U' - (U_cur - (1 / γ) • G)) : ℝ) : EReal)) Set.univ U_next) :
    frobeniusInner G (U_next - U_cur) + γ / 2 * frobeniusNormSq (U_next - U_cur) ≤ 0 := by
  have hle : boxIntIndicator α β U_next +
      ((γ / 2 * frobeniusNormSq (U_next - (U_cur - (1 / γ) • G)) : ℝ) : EReal) ≤
      boxIntIndicator α β U_cur +
      ((γ / 2 * frobeniusNormSq (U_cur - (U_cur - (1 / γ) • G)) : ℝ) : EReal) :=
    hmin (Set.mem_univ U_cur)
  rw [boxIntIndicator_of_feasible hnext, boxIntIndicator_of_feasible hcur, zero_add, zero_add,
    EReal.coe_le_coe_iff] at hle
  have hrw₁ : U_next - (U_cur - (1 / γ) • G) = (U_next - U_cur) + (1 / γ) • G := by abel
  have hrw₂ : U_cur - (U_cur - (1 / γ) • G) = (1 / γ) • G := by abel
  rw [hrw₁, hrw₂, frobeniusNormSq_add_eq] at hle
  have hsmul : frobeniusInner (U_next - U_cur) ((1 / γ) • G) =
      (1 / γ) * frobeniusInner G (U_next - U_cur) := by
    rw [frobeniusInner_comm]
    simp only [frobeniusInner_def, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsmul] at hle
  have hcancel : γ / 2 * (2 * ((1 / γ) * frobeniusInner G (U_next - U_cur))) =
      frobeniusInner G (U_next - U_cur) := by field_simp [hγ.ne']
  linarith

/-- Sufficient decrease of `smoothObj` across each PALM iteration `k ≥ 1`. -/
theorem palm_sufficient_decrease {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    {X : Matrix m n ℝ} {α β : ℤ} (hαβ : α ≤ β) {c d : ℕ → ℝ}
    {U : ℕ → Matrix m r ℝ} {V : ℕ → Matrix n r ℝ}
    (hpalm : IsPALMSequence X α β c d U V) {k : ℕ} (hk : 1 ≤ k) :
    IsRealFeasibleFactor α β (U k) ∧ IsRealFeasibleFactor α β (V k) ∧
      IsRealFeasibleFactor α β (U (k + 1)) ∧ IsRealFeasibleFactor α β (V (k + 1)) ∧
      smoothObj X (U (k + 1)) (V (k + 1)) +
        (c k - 2 * frobeniusNorm ((V k)ᵀ * V k)) / 2 * frobeniusNormSq (U (k + 1) - U k) +
        (d k - 2 * frobeniusNorm ((U (k + 1))ᵀ * U (k + 1))) / 2 *
          frobeniusNormSq (V (k + 1) - V k) ≤ smoothObj X (U k) (V k) := by
  obtain ⟨k₀, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hp0 := isPALMSequence_iff.1 hpalm k₀
  have hUk := isRealFeasibleFactor_of_isMinOn_boxInt hαβ hp0.2.2.1
  have hVk := isRealFeasibleFactor_of_isMinOn_boxInt hαβ hp0.2.2.2
  rcases isPALMSequence_iff.1 hpalm (k₀ + 1) with ⟨hck, hdk, hUmin, hVmin⟩
  have hUk1 := isRealFeasibleFactor_of_isMinOn_boxInt hαβ hUmin
  have hVk1 := isRealFeasibleFactor_of_isMinOn_boxInt hαβ hVmin
  have hc_pos : 0 < c (k₀ + 1) := (mul_nonneg zero_le_two (frobeniusNorm_nonneg _)).trans_lt hck
  have hd_pos : 0 < d (k₀ + 1) := (mul_nonneg zero_le_two (frobeniusNorm_nonneg _)).trans_lt hdk
  exact ⟨hUk, hVk, hUk1, hVk1, by
    linarith [prox_linear_ineq hc_pos hUk hUk1 hUmin, prox_linear_ineq hd_pos hVk hVk1 hVmin,
      smoothObj_quad_descent_left X (U (k₀ + 2)) (U (k₀ + 1)) (V (k₀ + 1)),
      smoothObj_quad_descent_right X (U (k₀ + 2)) (V (k₀ + 2)) (V (k₀ + 1))]⟩

private lemma finite_realFeasibleMat {a b : Type*} [Finite a] [Finite b] (α β : ℤ) :
    Set.Finite {M : Matrix a b ℝ | IsRealFeasibleFactor α β M} := by
  have hS : ((Int.cast : ℤ → ℝ) '' (quantizedFinset α β : Set ℤ)).Finite :=
    (Finset.finite_toSet (quantizedFinset α β)).image Int.cast
  refine ((Set.Finite.pi fun _ : a ↦ Set.Finite.pi fun _ : b ↦ hS).image Matrix.of).subset ?_
  intro M hM; refine ⟨fun i k ↦ M i k, fun i _ k _ ↦ ?_, rfl⟩
  rcases isRealFeasibleFactor_iff.1 hM i k with ⟨z, hz, hzeq⟩
  exact ⟨z, mem_quantizedFinset.2 hz, hzeq.symm⟩

/-- Every PALM sequence on `qmfSurrogateObj X α β` (`α ≤ β`) stabilizes in finitely many steps
at a feasible quantized factor pair `(U_star, V_star)`. -/
theorem palm_eventually_const {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    {X : Matrix m n ℝ} {α β : ℤ} (hαβ : α ≤ β) {c d : ℕ → ℝ}
    {U : ℕ → Matrix m r ℝ} {V : ℕ → Matrix n r ℝ} (hpalm : IsPALMSequence X α β c d U V) :
    ∃ (U_star : Matrix m r ℝ) (V_star : Matrix n r ℝ) (K₀ : ℕ),
      IsRealFeasibleFactor α β U_star ∧ IsRealFeasibleFactor α β V_star ∧
        ∀ k ≥ K₀, (U k, V k) = (U_star, V_star) := by
  classical
  let a : ℕ → ℝ := fun t ↦ smoothObj X (U (t + 1)) (V (t + 1))
  have ha_anti : Antitone a := antitone_nat_of_succ_le fun t ↦ by
    have hdec := (palm_sufficient_decrease hαβ hpalm (Nat.le_add_left 1 t)).2.2.2.2
    rcases isPALMSequence_iff.1 hpalm (t + 1) with ⟨hck, hdk, -, -⟩
    have h1 := mul_nonneg
      (by linarith : 0 ≤ (c (t + 1) - 2 * frobeniusNorm ((V (t + 1))ᵀ * V (t + 1))) / 2)
      (frobeniusNormSq_nonneg (U (t + 2) - U (t + 1)))
    have h2 := mul_nonneg
      (by linarith : 0 ≤ (d (t + 1) - 2 * frobeniusNorm ((U (t + 2))ᵀ * U (t + 2))) / 2)
      (frobeniusNormSq_nonneg (V (t + 2) - V (t + 1)))
    dsimp only [a]; linarith
  have hrange_fin : (Set.range a).Finite :=
    (((finite_realFeasibleMat (a := m) (b := r) α β).prod
      (finite_realFeasibleMat (a := n) (b := r) α β)).image
      (fun p ↦ smoothObj X p.1 p.2)).subset fun _ ⟨t, ht⟩ ↦ by
      have hd := palm_sufficient_decrease hαβ hpalm (Nat.le_add_left 1 t)
      exact ⟨(U (t + 1), V (t + 1)), ⟨hd.1, hd.2.1⟩, ht⟩
  let S : Finset ℝ := hrange_fin.toFinset
  rcases hrange_fin.mem_toFinset.1 (Finset.min'_mem S ⟨a 0, hrange_fin.mem_toFinset.2 ⟨0, rfl⟩⟩)
    with ⟨T, hT⟩
  have hstep_eq : ∀ k ≥ T + 1, (U (k + 1), V (k + 1)) = (U k, V k) := fun k hk ↦ by
    obtain ⟨d0, rfl⟩ := Nat.exists_eq_add_of_le' hk
    set t := d0 + T
    have ht : T ≤ t := Nat.le_add_left T d0
    have hrew1 : d0 + (T + 1) + 1 = t + 2 := by omega
    have hrew2 : d0 + (T + 1) = t + 1 := by omega
    rw [hrew1, hrew2]
    have hge : a T ≤ a (t + 1) :=
      hT ▸ Finset.min'_le S (a (t + 1)) (hrange_fin.mem_toFinset.2 ⟨t + 1, rfl⟩)
    have ha_eq : a (t + 1) = a t := le_antisymm (ha_anti (Nat.le_succ t)) ((ha_anti ht).trans hge)
    have hdec := (palm_sufficient_decrease hαβ hpalm (Nat.le_add_left 1 t)).2.2.2.2
    rcases isPALMSequence_iff.1 hpalm (t + 1) with ⟨hck, hdk, -, -⟩
    have hUnn := frobeniusNormSq_nonneg (U (t + 2) - U (t + 1))
    have hVnn := frobeniusNormSq_nonneg (V (t + 2) - V (t + 1))
    dsimp only [a] at ha_eq
    have hUzero : (c (t + 1) - 2 * frobeniusNorm ((V (t + 1))ᵀ * V (t + 1))) / 2 *
        frobeniusNormSq (U (t + 2) - U (t + 1)) = 0 := by
      have h2nn : 0 ≤ (d (t + 1) - 2 * frobeniusNorm ((U (t + 2))ᵀ * U (t + 2))) / 2 *
          frobeniusNormSq (V (t + 2) - V (t + 1)) :=
        mul_nonneg (by linarith) hVnn
      have h1nn : 0 ≤ (c (t + 1) - 2 * frobeniusNorm ((V (t + 1))ᵀ * V (t + 1))) / 2 *
          frobeniusNormSq (U (t + 2) - U (t + 1)) :=
        mul_nonneg (by linarith) hUnn
      linarith
    have hVzero : (d (t + 1) - 2 * frobeniusNorm ((U (t + 2))ᵀ * U (t + 2))) / 2 *
        frobeniusNormSq (V (t + 2) - V (t + 1)) = 0 := by
      have h2nn : 0 ≤ (d (t + 1) - 2 * frobeniusNorm ((U (t + 2))ᵀ * U (t + 2))) / 2 *
          frobeniusNormSq (V (t + 2) - V (t + 1)) :=
        mul_nonneg (by linarith) hVnn
      linarith
    have hc_ne : (c (t + 1) - 2 * frobeniusNorm ((V (t + 1))ᵀ * V (t + 1))) / 2 ≠ 0 := by linarith
    have hd_ne : (d (t + 1) - 2 * frobeniusNorm ((U (t + 2))ᵀ * U (t + 2))) / 2 ≠ 0 := by linarith
    exact Prod.ext
      (sub_eq_zero.1 <| (frobeniusNormSq_eq_zero_iff _).1
        ((mul_eq_zero.1 hUzero).resolve_left hc_ne))
      (sub_eq_zero.1 <| (frobeniusNormSq_eq_zero_iff _).1
        ((mul_eq_zero.1 hVzero).resolve_left hd_ne))
  have hdecT := palm_sufficient_decrease hαβ hpalm (Nat.le_add_left 1 T)
  refine ⟨U (T + 1), V (T + 1), T + 1, hdecT.1, hdecT.2.1, ?_⟩
  exact Nat.le_induction rfl fun k hk ih ↦ (hstep_eq k hk).trans ih

/-- Every feasible quantized factor pair `(U_star, V_star)` is a critical point of
`qmfSurrogateObj X α β` (`0 ∈ limitingSubdiff`). -/
theorem zero_mem_limitingSubdiff_qmfSurrogateObj {m n r : Type*}
    [Fintype m] [Fintype n] [Fintype r]
    (X : Matrix m n ℝ) {α β : ℤ} {U_star : Matrix m r ℝ} {V_star : Matrix n r ℝ}
    (hU : IsRealFeasibleFactor α β U_star) (hV : IsRealFeasibleFactor α β V_star) :
    (0 : (Matrix m r ℝ × Matrix n r ℝ) →L[ℝ] ℝ) ∈
      VariationalAnalysis.limitingSubdiff
        (fun p : Matrix m r ℝ × Matrix n r ℝ ↦ qmfSurrogateObj X α β p.1 p.2)
        (U_star, V_star) := by
  refine VariationalAnalysis.zero_mem_limitingSubdiff_of_isMinOn
    (qmfSurrogateObj_ne_bot X α β U_star V_star)
    ((qmfSurrogateObj_ne_top_iff X α β U_star V_star).2 ⟨hU, hV⟩)
    (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 2)) fun p hp ↦ ?_
  change qmfSurrogateObj X α β U_star V_star ≤ qmfSurrogateObj X α β p.1 p.2
  by_cases hpf : IsRealFeasibleFactor α β p.1 ∧ IsRealFeasibleFactor α β p.2
  · rw [eq_of_mem_ball_feasible hp hpf.1 hpf.2 hU hV]
  · rw [qmfSurrogateObj_eq_top_of_not_feasible X hpf]; exact le_top

/-- Global convergence of PALM iterates on `qmfSurrogateObj X α β` (`α ≤ β`): every sequence
generated by PALM stabilizes in finitely many steps and converges to a feasible critical point
`(U_star, V_star)` satisfying `0 ∈ limitingSubdiff`. -/
theorem prop_convergence {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    {X : Matrix m n ℝ} {α β : ℤ} (hαβ : α ≤ β) {c d : ℕ → ℝ}
    {U : ℕ → Matrix m r ℝ} {V : ℕ → Matrix n r ℝ} (hpalm : IsPALMSequence X α β c d U V) :
    ∃ (U_star : Matrix m r ℝ) (V_star : Matrix n r ℝ),
      IsRealFeasibleFactor α β U_star ∧ IsRealFeasibleFactor α β V_star ∧
      (∃ K₀ : ℕ, ∀ k ≥ K₀, (U k, V k) = (U_star, V_star)) ∧
      Tendsto (fun k ↦ (U k, V k)) atTop (𝓝 (U_star, V_star)) ∧
      (0 : (Matrix m r ℝ × Matrix n r ℝ) →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff
          (fun p : Matrix m r ℝ × Matrix n r ℝ ↦ qmfSurrogateObj X α β p.1 p.2)
          (U_star, V_star) := by
  obtain ⟨U_star, V_star, K₀, hU, hV, hconst⟩ := palm_eventually_const hαβ hpalm
  refine ⟨U_star, V_star, hU, hV, ⟨K₀, hconst⟩, tendsto_const_nhds.congr' ?_,
    zero_mem_limitingSubdiff_qmfSurrogateObj X hU hV⟩
  filter_upwards [Filter.Ici_mem_atTop K₀] with k hk
  exact (hconst k hk).symm

end PALMConvergence

end Papers.arxiv_2408_12691
