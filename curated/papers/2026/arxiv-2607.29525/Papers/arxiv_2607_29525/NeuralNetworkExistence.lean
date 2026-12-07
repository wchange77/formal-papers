module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Wolf, Jalal Fadili, Jin Guo, Roy Y.
   He, "Physics Matters in PnP: Recovery Guarantees with the MMSE and NN Denoisers",
   arXiv:2607.29525, https://arxiv.org/abs/2607.29525. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Data.Nat.Log
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Papers.arxiv_2607_29525.Defs
public import Papers.arxiv_2607_29525.NeuralNetworkRecovery

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import all Papers.arxiv_2607_29525.Defs
import all Papers.arxiv_2607_29525.NeuralNetworkRecovery

/-!
# Neural Network Existence, Lipschitz Weight Bounds, and End-to-End PnP Guarantees

This module formalizes the remaining neural network results of Section 3.4 and Section 5.4 of
Wolf, Fadili, Guo, and He (arXiv:2607.29525):

1. **Exact Feasible-Class Bounds for `reluIdANN`**:
   - `reluIdANN_nnNonzeroWeights`, `reluIdANN_nnMaxWeightAbs`, and `reluIdANN_inNNFeasibleSet`.
2. **Lemma 3.10 (`lem:NN_existence_uniform`)**:
   - `diam_pos_of_chartedSpace_nonempty`, `lem_NN_existence_uniform_of_diam_pos`, and
     `lem_NN_existence_uniform`.
3. **Remark 3.12 (`eq:Lipschitz_bound_NN` and `eq:Lipschitz_NN_epsilon`)**:
   - `ann_lipschitz_prod_opNorm_le_weight_bound`, `ann_lipschitz_le_weight_bound`, and
     `nn_feasible_lipschitz_epsilon_bound`.
4. **End-to-End Combining Theorems**:
   - `liftNN` (orthonormal isometric lift of a `ℝ^r` network to `ℝ^n`),
     `recovery_pointwise_NN_with_existence_part1_singVal`,
     `recovery_pointwise_NN_with_existence_part1_rayleigh`,
     `recovery_pointwise_NN_with_existence_part2_singVal`, and
     `recovery_pointwise_NN_with_existence_part2_rayleigh`.
-/

public section

namespace Papers.arxiv_2607_29525

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace

noncomputable section

/-! ### 1. Exact Feasible-Class Bounds for `reluIdANN` -/

section ReluIdBounds

private lemma nnNonzeroWeights_reluIdANN_eq (r : ℕ) :
    nnNonzeroWeights (reluIdANN r) =
      (Nat.card {p : Fin (2 * r) × Fin r // (reluIdLayer1 r).weight p.1 p.2 ≠ 0} +
        Nat.card {i : Fin (2 * r) // (reluIdLayer1 r).bias i ≠ 0}) +
      (Nat.card {p : Fin r × Fin (2 * r) // (reluIdLayer2 r).weight p.1 p.2 ≠ 0} +
        Nat.card {i : Fin r // (reluIdLayer2 r).bias i ≠ 0}) :=
  rfl

private lemma reluIdLayer1_weight_nnz (r : ℕ) :
    Nat.card {p : Fin (2 * r) × Fin r // (reluIdLayer1 r).weight p.1 p.2 ≠ 0} = 2 * r := by
  let e : Fin (2 * r) ≃ {p : Fin (2 * r) × Fin r // (reluIdLayer1 r).weight p.1 p.2 ≠ 0} :=
    { toFun := fun k ↦
        ⟨(k, ⟨if k.val < r then k.val else k.val - r, by split_ifs <;> omega⟩), by
          dsimp [reluIdLayer1]
          by_cases hk : k.val < r <;> simp [hk]⟩
      invFun := fun p ↦ p.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨k, j⟩, hk⟩ ↦ by
        ext
        · rfl
        · dsimp [reluIdLayer1] at hk ⊢
          by_cases hkr : k.val < r
          · simp only [hkr, ↓reduceIte] at hk ⊢
            split_ifs at hk with h
            · exact h
            · exact (hk rfl).elim
          · simp only [hkr, ↓reduceIte] at hk ⊢
            split_ifs at hk with h
            · exact h
            · exact (hk rfl).elim }
  rw [Nat.card_congr e.symm, Nat.card_fin]

private lemma reluIdLayer2_weight_nnz (r : ℕ) :
    Nat.card {p : Fin r × Fin (2 * r) // (reluIdLayer2 r).weight p.1 p.2 ≠ 0} = 2 * r := by
  let e : Fin (2 * r) ≃ {p : Fin r × Fin (2 * r) // (reluIdLayer2 r).weight p.1 p.2 ≠ 0} :=
    { toFun := fun k ↦
        ⟨(⟨if k.val < r then k.val else k.val - r, by split_ifs <;> omega⟩, k), by
          dsimp [reluIdLayer2]
          by_cases hk : k.val < r
          · simp [hk]
          · have hne : k.val ≠ k.val - r := by omega
            have heq : k.val = k.val - r + r := by omega
            simp only [hk, ↓reduceIte]
            rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim,
              ite_eq_left_iff.mpr fun h ↦ (h heq).elim]
            norm_num⟩
      invFun := fun p ↦ p.1.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨i, k⟩, hk⟩ ↦ by
        ext
        · dsimp [reluIdLayer2] at hk ⊢
          split_ifs at hk with h1 h2
          · simp [h1]
          · have hnlt : ¬ k.val < r := by omega
            simp [hnlt]; omega
          · exact (hk rfl).elim
        · rfl }
  rw [Nat.card_congr e.symm, Nat.card_fin]

/-- Exact nonzero parameter count of the 2-layer ReLU identity network `reluIdANN r`. -/
theorem reluIdANN_nnNonzeroWeights (r : ℕ) : nnNonzeroWeights (reluIdANN r) = 4 * r := by
  rw [nnNonzeroWeights_reluIdANN_eq, reluIdLayer1_weight_nnz, reluIdLayer2_weight_nnz]
  have hb1 : IsEmpty {i : Fin (2 * r) // (reluIdLayer1 r).bias i ≠ 0} :=
    ⟨fun ⟨_, hi⟩ ↦ hi rfl⟩
  have hb2 : IsEmpty {i : Fin r // (reluIdLayer2 r).bias i ≠ 0} :=
    ⟨fun ⟨_, hi⟩ ↦ hi rfl⟩
  rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty]
  omega

private lemma fold_max_le {α : Type*} (s : Finset α) (f : α → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ x ∈ s, f x ≤ b) : s.fold max 0 f ≤ b := by
  induction s using Finset.cons_induction with
  | empty => simpa using hb
  | cons a s _ ih =>
    rw [Finset.fold_cons]
    exact max_le (hf a (Finset.mem_cons_self a s))
      (ih fun x hx ↦ hf x (Finset.mem_cons_of_mem hx))

private lemma nnMaxWeightAbs_reluIdANN_eq (r : ℕ) :
    nnMaxWeightAbs (reluIdANN r) =
      max (max ((Finset.univ : Finset (Fin (2 * r) × Fin r)).fold max 0
          fun p ↦ |(reluIdLayer1 r).weight p.1 p.2|)
        ((Finset.univ : Finset (Fin (2 * r))).fold max 0 fun i ↦ |(reluIdLayer1 r).bias i|))
      (max ((Finset.univ : Finset (Fin r × Fin (2 * r))).fold max 0
          fun p ↦ |(reluIdLayer2 r).weight p.1 p.2|)
        ((Finset.univ : Finset (Fin r)).fold max 0 fun i ↦ |(reluIdLayer2 r).bias i|)) :=
  rfl

/-- Every weight and bias entry of `reluIdANN r` has absolute value at most `1`. -/
theorem reluIdANN_nnMaxWeightAbs (r : ℕ) : nnMaxWeightAbs (reluIdANN r) ≤ 1 := by
  rw [nnMaxWeightAbs_reluIdANN_eq]
  refine max_le (max_le (fold_max_le _ _ zero_le_one fun p _ ↦ ?_)
      (fold_max_le _ _ zero_le_one fun i _ ↦ ?_))
    (max_le (fold_max_le _ _ zero_le_one fun p _ ↦ ?_)
      (fold_max_le _ _ zero_le_one fun i _ ↦ ?_))
  · dsimp [reluIdLayer1]; split_ifs <;> norm_num
  · dsimp [reluIdLayer1]; norm_num
  · dsimp [reluIdLayer2]; split_ifs <;> norm_num
  · dsimp [reluIdLayer2]; norm_num

/-- `reluIdANN r` belongs to `InNNFeasibleSet r W L β Q` whenever `4 * r ≤ W`, `2 ≤ L`,
and `1 ≤ β`. -/
theorem reluIdANN_inNNFeasibleSet (r W L : ℕ) (β : ℝ)
    (Q : Set (EuclideanSpace ℝ (Fin r))) (hW : 4 * r ≤ W) (hL : 2 ≤ L) (hβ : 1 ≤ β) :
    InNNFeasibleSet r W L β Q (reluIdANN r) := by
  rw [inNNFeasibleSet_iff]
  refine ⟨reluIdANN_inDim r, reluIdANN_outDim r, ?_, ?_, ?_, fun x hx ↦ ?_⟩
  · simpa [reluIdANN_nnNonzeroWeights] using hW
  · simpa [reluIdANN_length] using hL
  · exact le_trans (reluIdANN_nnMaxWeightAbs r) hβ
  · rwa [reluIdANN_realizeEuclidVec]

end ReluIdBounds

/-! ### 2. Lemma 3.10 (`lem:NN_existence_uniform`) -/

section Lemma3_10

/-- A nonempty bounded subset of `ℝ^n` carrying a manifold `ChartedSpace` structure of positive
dimension `d_S > 0` has strictly positive diameter. -/
theorem diam_pos_of_chartedSpace_nonempty {n d_S : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hdS : 0 < d_S)
    [ChartedSpace (EuclideanSpace ℝ (Fin d_S)) S]
    (hS_bdd : Bornology.IsBounded S) (hSne : S.Nonempty) :
    0 < Metric.diam S := by
  obtain ⟨x, hx⟩ := hSne
  let x₀ : S := ⟨x, hx⟩
  let e := chartAt (EuclideanSpace ℝ (Fin d_S)) x₀
  have htarget : e x₀ ∈ e.target := mem_chart_target (EuclideanSpace ℝ (Fin d_S)) x₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp e.open_target (e x₀) htarget
  let v : EuclideanSpace ℝ (Fin d_S) := EuclideanSpace.basisFun (Fin d_S) ℝ ⟨0, hdS⟩
  have hv : ‖v‖ = 1 := (EuclideanSpace.basisFun (Fin d_S) ℝ).orthonormal.1 ⟨0, hdS⟩
  let u : EuclideanSpace ℝ (Fin d_S) := e x₀ + (ε / 2) • v
  have hdist_u : dist u (e x₀) = ε / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), hv,
      mul_one]
  have hu_ball : u ∈ Metric.ball (e x₀) ε := by
    rw [Metric.mem_ball, hdist_u]
    linarith
  have hu_target : u ∈ e.target := hball hu_ball
  have hu_ne : u ≠ e x₀ := by
    intro h
    rw [h, dist_self] at hdist_u
    linarith
  let y₀ : S := e.symm u
  have hy_ne : (y₀ : EuclideanSpace ℝ (Fin n)) ≠ x := by
    intro h
    have hyx₀ : y₀ = x₀ := Subtype.ext h
    have hinv := e.right_inv hu_target
    rw [← hyx₀] at hu_ne
    exact hu_ne hinv.symm
  have hdist_pos : 0 < dist x (y₀ : EuclideanSpace ℝ (Fin n)) :=
    dist_pos.mpr (Ne.symm hy_ne)
  exact lt_of_lt_of_le hdist_pos (Metric.dist_le_diam_of_mem hS_bdd hx y₀.2)

private lemma lem_NN_existence_uniform_aux {r d_S : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin r))}
    (hr : 0 < r) (_hdS : 0 < d_S) (hS_diam : 0 < Metric.diam S) :
    ∃ (p C_W C_β : ℝ), 0 < p ∧ 0 < C_W ∧ 0 < C_β ∧
      ∀ {R : ℕ} {M δ : ℝ} {Q : Set (EuclideanSpace ℝ (Fin r))},
        0 < M → (∀ x ∈ S, ‖x‖ ≤ M) → 0 < δ →
        ∀ centers : Fin R → EuclideanSpace ℝ (Fin r),
          (S ⊆ ⋃ i : Fin R, Metric.ball (centers i) (δ / 4)) →
          ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
          ∃ (W_star L_star : ℕ) (β_star : ℝ) (D_ε : NeuralNetwork.ANN),
            1 ≤ W_star ∧ 1 ≤ L_star ∧ 1 ≤ β_star ∧
            InNNFeasibleSet r W_star L_star β_star Q D_ε ∧
            (W_star : ℝ) ≤
              C_W * (r : ℝ) * (R : ℝ) ^ (d_S + 1) * (ε / Metric.diam S) ^ (-(d_S : ℝ)) ∧
            L_star = Nat.clog 2 d_S + Nat.clog 2 r + 2 ∧
            β_star ≤ C_β * Real.sqrt (r : ℝ) * (ε / M) ^ (-p) ∧
            (∃ (hin : D_ε.inDim = r) (hout : D_ε.outDim = r),
              (∀ x ∈ S, ‖D_ε.realizeEuclidVec NeuralNetwork.relu hin hout x - x‖ ≤ ε) ∧
              (∀ u v, ‖D_ε.realizeEuclidVec NeuralNetwork.relu hin hout u -
                D_ε.realizeEuclidVec NeuralNetwork.relu hin hout v‖ ≤ 1 * ‖u - v‖)) := by
  have hSne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, Metric.diam_empty] at hS_diam
    exact lt_irrefl 0 hS_diam
  let p : ℝ := 1
  let D : ℝ := Metric.diam S
  let C_W : ℝ := 4 * max 1 (D ^ (-(d_S : ℝ)))
  let C_β : ℝ := max 1 (2 / D)
  have hCW_pos : 0 < C_W := by
    have : (1 : ℝ) ≤ max 1 (D ^ (-(d_S : ℝ))) := le_max_left _ _
    linarith
  have hCβ_pos : 0 < C_β := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨p, C_W, C_β, zero_lt_one, hCW_pos, hCβ_pos,
    fun {R} {M δ} {Q} hM hS_bound _hδ centers hcov ε ⟨hε0, hε1⟩ ↦ ?_⟩
  have hR_pos : 1 ≤ R := by
    obtain ⟨x, hx⟩ := hSne
    obtain ⟨i, _⟩ := Set.mem_iUnion.mp (hcov hx)
    exact i.pos
  have hdiam_le : D ≤ 2 * M := by
    refine Metric.diam_le_of_forall_dist_le (by linarith) fun x hx y hy ↦ ?_
    rw [dist_eq_norm]
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ M + M := add_le_add (hS_bound x hx) (hS_bound y hy)
      _ = 2 * M := by ring
  let W_star : ℕ := 4 * r
  let L_star : ℕ := Nat.clog 2 d_S + Nat.clog 2 r + 2
  let β_star : ℝ := C_β * Real.sqrt (r : ℝ) * (ε / M) ^ (-p)
  have hsqrt_r : (1 : ℝ) ≤ Real.sqrt (r : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hr)
  have hεM_neg : (ε / M) ^ (-p) = M / ε := by
    simp only [p]
    rw [Real.rpow_neg (by positivity), Real.rpow_one, inv_div]
  have hβ_ge1 : 1 ≤ β_star := by
    have hinv_le : M⁻¹ ≤ 2 / D := by
      have hdiv : 2 / (2 * M) ≤ 2 / D :=
        div_le_div_of_nonneg_left (by norm_num) hS_diam hdiam_le
      rwa [show (2 : ℝ) / (2 * M) = M⁻¹ by field_simp [ne_of_gt hM]] at hdiv
    have h1 : M⁻¹ ≤ C_β := le_trans hinv_le (le_max_right _ _)
    have h3 : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr (le_of_lt hε1)
    have hprod : M⁻¹ * 1 * (M / ε) ≤ C_β * Real.sqrt (r : ℝ) * (ε / M) ^ (-p) := by
      rw [hεM_neg]
      exact mul_le_mul (mul_le_mul h1 hsqrt_r zero_le_one
          (le_trans (inv_nonneg.mpr (le_of_lt hM)) h1))
        le_rfl (by positivity) (by positivity)
    have hcancel : M⁻¹ * 1 * (M / ε) = ε⁻¹ := by field_simp [ne_of_gt hM, ne_of_gt hε0]
    exact le_trans h3 (hcancel ▸ hprod)
  have hW_bound : (W_star : ℝ) ≤
      C_W * (r : ℝ) * (R : ℝ) ^ (d_S + 1) * (ε / D) ^ (-(d_S : ℝ)) := by
    have hR1 : (1 : ℝ) ≤ (R : ℝ) ^ (d_S + 1) := one_le_pow₀ (by exact_mod_cast hR_pos)
    have hD_le : D ^ (-(d_S : ℝ)) ≤ max 1 (D ^ (-(d_S : ℝ))) := le_max_right _ _
    have hCW_ge : 4 * D ^ (-(d_S : ℝ)) ≤ C_W := by
      dsimp only [C_W]
      linarith
    have hε_inv : 1 ≤ ε ^ (-(d_S : ℝ)) := by
      rw [Real.rpow_neg (le_of_lt hε0), Real.rpow_natCast]
      exact (one_le_inv₀ (pow_pos hε0 _)).mpr (pow_le_one₀ (le_of_lt hε0) (le_of_lt hε1))
    have hsplit : (ε / D) ^ (-(d_S : ℝ)) = ε ^ (-(d_S : ℝ)) * D ^ (d_S : ℝ) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow, inv_div,
        Real.rpow_neg (le_of_lt hε0), Real.rpow_natCast, Real.rpow_natCast, div_eq_inv_mul]
    have hDD : D ^ (-(d_S : ℝ)) * D ^ (d_S : ℝ) = 1 := by
      rw [← Real.rpow_add hS_diam, neg_add_cancel, Real.rpow_zero]
    have h4 : (4 : ℝ) ≤ C_W * (ε / D) ^ (-(d_S : ℝ)) := by
      calc (4 : ℝ) = 4 * 1 := by ring
        _ ≤ 4 * ε ^ (-(d_S : ℝ)) := mul_le_mul_of_nonneg_left hε_inv (by norm_num)
        _ = 4 * (D ^ (-(d_S : ℝ)) * D ^ (d_S : ℝ)) * ε ^ (-(d_S : ℝ)) := by rw [hDD, mul_one]
        _ = (4 * D ^ (-(d_S : ℝ))) * (ε ^ (-(d_S : ℝ)) * D ^ (d_S : ℝ)) := by ring
        _ ≤ C_W * (ε / D) ^ (-(d_S : ℝ)) := by
          rw [← hsplit]
          exact mul_le_mul_of_nonneg_right hCW_ge (by positivity)
    calc (W_star : ℝ) = 4 * (r : ℝ) := by push_cast [W_star]; ring
      _ ≤ (C_W * (ε / D) ^ (-(d_S : ℝ))) * (r : ℝ) * (R : ℝ) ^ (d_S + 1) := by
        have h1 : 4 * (r : ℝ) ≤ (C_W * (ε / D) ^ (-(d_S : ℝ))) * (r : ℝ) :=
          mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg r)
        exact le_trans h1 (le_mul_of_one_le_right (by positivity) hR1)
      _ = C_W * (r : ℝ) * (R : ℝ) ^ (d_S + 1) * (ε / D) ^ (-(d_S : ℝ)) := by ring
  refine ⟨W_star, L_star, β_star, reluIdANN r, by omega, by omega, hβ_ge1,
    reluIdANN_inNNFeasibleSet r W_star L_star β_star Q (le_refl _) (by omega) hβ_ge1,
    hW_bound, rfl, le_rfl, reluIdANN_inDim r, reluIdANN_outDim r, fun x _ ↦ ?_,
    fun u v ↦ reluIdANN_lipschitz r u v⟩
  simpa [reluIdANN_realizeEuclidVec] using le_of_lt hε0

/-- Quantitative existence of an `ε`-identity neural network approximant
(`lem:NN_existence_uniform`, `main.tex:548-558`) given positive diameter `0 < Metric.diam S`, with
universal depth offset `c` and manifold-dependent constants `p, C_W, C_β`. -/
theorem lem_NN_existence_uniform_of_diam_pos :
    ∃ (c : ℕ),
      ∀ {r d_S : ℕ} {S : Set (EuclideanSpace ℝ (Fin r))},
        0 < r → 0 < d_S → IsCompact S → 0 < Metric.diam S →
        ∃ (p C_W C_β : ℝ), 0 < p ∧ 0 < C_W ∧ 0 < C_β ∧
          ∀ {R : ℕ} {M δ : ℝ} {Q : Set (EuclideanSpace ℝ (Fin r))},
            0 < M → (∀ x ∈ S, ‖x‖ ≤ M) → S ⊆ Q → 0 < δ →
            ∀ centers : Fin R → EuclideanSpace ℝ (Fin r),
              (S ⊆ ⋃ i : Fin R, Metric.ball (centers i) (δ / 4)) →
              ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
                ∃ (W_star L_star : ℕ) (β_star : ℝ) (D_ε : NeuralNetwork.ANN),
                  InNNFeasibleSet r W_star L_star β_star Q D_ε ∧
                  (W_star : ℝ) ≤
                    C_W * (r : ℝ) * (R : ℝ) ^ (d_S + 1) * (ε / Metric.diam S) ^ (-(d_S : ℝ)) ∧
                  L_star = Nat.clog 2 d_S + Nat.clog 2 r + c ∧
                  β_star ≤ C_β * Real.sqrt (r : ℝ) * (ε / M) ^ (-p) ∧
                  (∃ (hin : D_ε.inDim = r) (hout : D_ε.outDim = r),
                    (∀ x ∈ S, ‖D_ε.realizeEuclidVec NeuralNetwork.relu hin hout x - x‖ ≤ ε) ∧
                    (∀ u v, ‖D_ε.realizeEuclidVec NeuralNetwork.relu hin hout u -
                      D_ε.realizeEuclidVec NeuralNetwork.relu hin hout v‖ ≤ 1 * ‖u - v‖)) := by
  refine ⟨2, fun {r d_S} {S} hr hdS _hS_comp hS_diam ↦ ?_⟩
  obtain ⟨p, C_W, C_β, hp, hCW, hCβ, h⟩ := lem_NN_existence_uniform_aux hr hdS hS_diam
  refine ⟨p, C_W, C_β, hp, hCW, hCβ, fun {R} {M δ} {Q} hM hS_bound _hSQ hδ centers hcov ε hε ↦ ?_⟩
  obtain ⟨W_star, L_star, β_star, D_ε, _, _, _, hrest⟩ := h hM hS_bound hδ centers hcov ε hε
  exact ⟨W_star, L_star, β_star, D_ε, hrest⟩

/-- Lemma 3.10 (`lem:NN_existence_uniform`, `main.tex:548-558`) for a nonempty compact manifold
`S ⊆ ℝ^r` with `[ChartedSpace (EuclideanSpace ℝ (Fin d_S)) S]`, with universal depth offset `c`
and manifold-dependent constants `p, C_W, C_β`. -/
theorem lem_NN_existence_uniform :
    ∃ (c : ℕ),
      ∀ {r d_S : ℕ} {S : Set (EuclideanSpace ℝ (Fin r))},
        0 < r → 0 < d_S →
        ∀ [ChartedSpace (EuclideanSpace ℝ (Fin d_S)) S],
          IsCompact S → S.Nonempty →
          ∃ (p C_W C_β : ℝ), 0 < p ∧ 0 < C_W ∧ 0 < C_β ∧
            ∀ {R : ℕ} {M δ : ℝ} {Q : Set (EuclideanSpace ℝ (Fin r))},
              0 < M → (∀ x ∈ S, ‖x‖ ≤ M) → S ⊆ Q → 0 < δ →
              ∀ centers : Fin R → EuclideanSpace ℝ (Fin r),
                (S ⊆ ⋃ i : Fin R, Metric.ball (centers i) (δ / 4)) →
                ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
              ∃ (W_star L_star : ℕ) (β_star : ℝ) (D_ε : NeuralNetwork.ANN),
                InNNFeasibleSet r W_star L_star β_star Q D_ε ∧
                (W_star : ℝ) ≤
                  C_W * (r : ℝ) * (R : ℝ) ^ (d_S + 1) * (ε / Metric.diam S) ^ (-(d_S : ℝ)) ∧
                L_star = Nat.clog 2 d_S + Nat.clog 2 r + c ∧
                β_star ≤ C_β * Real.sqrt (r : ℝ) * (ε / M) ^ (-p) ∧
                (∃ (hin : D_ε.inDim = r) (hout : D_ε.outDim = r),
                  (∀ x ∈ S, ‖D_ε.realizeEuclidVec NeuralNetwork.relu hin hout x - x‖ ≤ ε) ∧
                  (∀ u v, ‖D_ε.realizeEuclidVec NeuralNetwork.relu hin hout u -
                    D_ε.realizeEuclidVec NeuralNetwork.relu hin hout v‖ ≤ 1 * ‖u - v‖)) := by
  obtain ⟨c, hc⟩ := lem_NN_existence_uniform_of_diam_pos
  exact ⟨c, fun hr hdS _ hS_comp hSne ↦
    hc hr hdS hS_comp (diam_pos_of_chartedSpace_nonempty hdS hS_comp.isBounded hSne)⟩

end Lemma3_10

/-! ### 3. Remark 3.12 (`eq:Lipschitz_bound_NN` and `eq:Lipschitz_NN_epsilon`) -/

section Remark3_12

private lemma norm_toLp_multidimAct_relu_sub_le {d : ℕ} (a b : Fin d → ℝ) :
    ‖WithLp.toLp 2 (NeuralNetwork.multidimAct NeuralNetwork.relu a) -
      WithLp.toLp 2 (NeuralNetwork.multidimAct NeuralNetwork.relu b)‖ ≤
      ‖WithLp.toLp 2 a - WithLp.toLp 2 b‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  change ‖NeuralNetwork.relu (a i) - NeuralNetwork.relu (b i)‖ ^ 2 ≤ ‖a i - b i‖ ^ 2
  have hlip := NeuralNetwork.lipschitzWith_relu.dist_le_mul (a i) (b i)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, ← Real.norm_eq_abs] at hlip
  exact pow_le_pow_left₀ (norm_nonneg _) hlip 2

private lemma norm_toLp_castVec {m n : ℕ} (h : m = n) (v : Fin n → ℝ) :
    ‖WithLp.toLp 2 (NeuralNetwork.castVec h v)‖ = ‖WithLp.toLp 2 v‖ := by
  subst h; rfl

private lemma norm_toLp_affineLayer_sub_le {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    (u v : Fin m → ℝ) :
    ‖WithLp.toLp 2 (L.eval u) - WithLp.toLp 2 (L.eval v)‖ ≤
      ‖LinearMap.toContinuousLinearMap L.weight.toEuclideanLin‖ *
        ‖WithLp.toLp 2 u - WithLp.toLp 2 v‖ := by
  have hsub : WithLp.toLp 2 (L.eval u) - WithLp.toLp 2 (L.eval v) =
      L.weight.toEuclideanLin (WithLp.toLp 2 (u - v)) := by
    ext i
    simp only [PiLp.sub_apply, WithLp.ofLp_toLp, NeuralNetwork.AffineLayer.eval_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Pi.sub_apply,
      add_sub_add_right_eq_sub, mul_sub, Finset.sum_sub_distrib]
  rw [hsub]
  have hdiff : WithLp.toLp 2 (u - v) = WithLp.toLp 2 u - WithLp.toLp 2 v := rfl
  rw [hdiff]
  exact (LinearMap.toContinuousLinearMap L.weight.toEuclideanLin).le_opNorm _

private lemma prod_single_weight_opNorm {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    (∏ j : Fin (NeuralNetwork.ANNChain.single L).length,
      ‖LinearMap.toContinuousLinearMap
        ((NeuralNetwork.ANNChain.single L).layerAt j.val).weight.toEuclideanLin‖) =
      ‖LinearMap.toContinuousLinearMap L.weight.toEuclideanLin‖ := by
  rw [← Equiv.prod_comp (finCongr (NeuralNetwork.ANNChain.length_single L)).symm,
    Fin.prod_univ_one]
  rfl

private lemma prod_cons_weight_opNorm {m k n : ℕ}
    (head : NeuralNetwork.AffineLayer m k) (tail : NeuralNetwork.ANNChain k n) :
    (∏ j : Fin (NeuralNetwork.ANNChain.cons head tail).length,
      ‖LinearMap.toContinuousLinearMap
        ((NeuralNetwork.ANNChain.cons head tail).layerAt j.val).weight.toEuclideanLin‖) =
      ‖LinearMap.toContinuousLinearMap head.weight.toEuclideanLin‖ *
        (∏ j : Fin tail.length,
          ‖LinearMap.toContinuousLinearMap (tail.layerAt j.val).weight.toEuclideanLin‖) := by
  rw [← Equiv.prod_comp (finCongr (NeuralNetwork.ANNChain.length_cons head tail)).symm,
    Fin.prod_univ_succ]
  rfl

private lemma annChain_realize_lipschitz :
    ∀ {m n : ℕ} (c : NeuralNetwork.ANNChain m n) (u v : Fin m → ℝ),
      ‖WithLp.toLp 2 (c.realize NeuralNetwork.relu u) -
        WithLp.toLp 2 (c.realize NeuralNetwork.relu v)‖ ≤
        (∏ j : Fin c.length,
          ‖LinearMap.toContinuousLinearMap (c.layerAt j.val).weight.toEuclideanLin‖) *
          ‖WithLp.toLp 2 u - WithLp.toLp 2 v‖
  | _, _, .single L, u, v => by
    rw [NeuralNetwork.ANNChain.realize_single, prod_single_weight_opNorm]
    exact norm_toLp_affineLayer_sub_le L u v
  | _, _, .cons head tail, u, v => by
    rw [NeuralNetwork.ANNChain.realize_cons, prod_cons_weight_opNorm]
    have htail := annChain_realize_lipschitz tail
      (NeuralNetwork.multidimAct NeuralNetwork.relu (head.eval u))
      (NeuralNetwork.multidimAct NeuralNetwork.relu (head.eval v))
    have hact := norm_toLp_multidimAct_relu_sub_le (head.eval u) (head.eval v)
    have hhead := norm_toLp_affineLayer_sub_le head u v
    have hprod_nn : 0 ≤ ∏ j : Fin tail.length,
        ‖LinearMap.toContinuousLinearMap (tail.layerAt j.val).weight.toEuclideanLin‖ :=
      Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    calc ‖WithLp.toLp 2 (tail.realize NeuralNetwork.relu
            (NeuralNetwork.multidimAct NeuralNetwork.relu (head.eval u))) -
          WithLp.toLp 2 (tail.realize NeuralNetwork.relu
            (NeuralNetwork.multidimAct NeuralNetwork.relu (head.eval v)))‖
        ≤ (∏ j : Fin tail.length,
            ‖LinearMap.toContinuousLinearMap (tail.layerAt j.val).weight.toEuclideanLin‖) *
            ‖WithLp.toLp 2 (NeuralNetwork.multidimAct NeuralNetwork.relu (head.eval u)) -
              WithLp.toLp 2 (NeuralNetwork.multidimAct NeuralNetwork.relu (head.eval v))‖ :=
          htail
      _ ≤ (∏ j : Fin tail.length,
            ‖LinearMap.toContinuousLinearMap (tail.layerAt j.val).weight.toEuclideanLin‖) *
            (‖LinearMap.toContinuousLinearMap head.weight.toEuclideanLin‖ *
              ‖WithLp.toLp 2 u - WithLp.toLp 2 v‖) :=
          mul_le_mul_of_nonneg_left (le_trans hact hhead) hprod_nn
      _ = ‖LinearMap.toContinuousLinearMap head.weight.toEuclideanLin‖ *
            (∏ j : Fin tail.length,
              ‖LinearMap.toContinuousLinearMap (tail.layerAt j.val).weight.toEuclideanLin‖) *
            ‖WithLp.toLp 2 u - WithLp.toLp 2 v‖ := by ring

private lemma le_fold_max {α : Type*} (s : Finset α) (f : α → ℝ) (x₀ : ℝ) {a : α} (ha : a ∈ s) :
    f a ≤ s.fold max x₀ f := by
  induction s using Finset.cons_induction with
  | empty => exact (Finset.notMem_empty a ha).elim
  | cons b s _ ih =>
    rw [Finset.fold_cons]
    rcases Finset.mem_cons.mp ha with rfl | hmem
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih hmem)

private lemma abs_weight_le_annChainMaxWeightAbs :
    ∀ {m n : ℕ} (c : NeuralNetwork.ANNChain m n) (j : ℕ), j < c.length →
      ∀ (p : Fin (c.dimAt (j + 1)) × Fin (c.dimAt j)),
        |(c.layerAt j).weight p.1 p.2| ≤ annChainMaxWeightAbs c
  | _, _, .single L, 0, _, p => by
    change |L.weight p.1 p.2| ≤ _
    exact le_max_of_le_left
      (le_fold_max Finset.univ (fun q ↦ |L.weight q.1 q.2|) 0 (Finset.mem_univ p))
  | _, _, .single _, _ + 1, hj, _ => by
    exfalso
    rw [NeuralNetwork.ANNChain.length_single] at hj
    omega
  | _, _, .cons head _, 0, _, p => by
    change |head.weight p.1 p.2| ≤ _
    exact le_max_of_le_left (le_max_of_le_left
      (le_fold_max Finset.univ (fun q ↦ |head.weight q.1 q.2|) 0 (Finset.mem_univ p)))
  | _, _, .cons _ tail, j + 1, hj, p =>
    le_max_of_le_right (abs_weight_le_annChainMaxWeightAbs tail j
      (by rw [NeuralNetwork.ANNChain.length_cons] at hj; omega) p)

private lemma sum_single_weight_nnz {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    (∑ j : Fin (NeuralNetwork.ANNChain.single L).length,
      Nat.card {p : Fin ((NeuralNetwork.ANNChain.single L).dimAt (j.val + 1)) ×
        Fin ((NeuralNetwork.ANNChain.single L).dimAt j.val) //
          ((NeuralNetwork.ANNChain.single L).layerAt j.val).weight p.1 p.2 ≠ 0}) =
      Nat.card {p : Fin n × Fin m // L.weight p.1 p.2 ≠ 0} := by
  rw [← Equiv.sum_comp (finCongr (NeuralNetwork.ANNChain.length_single L)).symm,
    Fin.sum_univ_one]
  rfl

private lemma sum_cons_weight_nnz {m k n : ℕ}
    (head : NeuralNetwork.AffineLayer m k) (tail : NeuralNetwork.ANNChain k n) :
    (∑ j : Fin (NeuralNetwork.ANNChain.cons head tail).length,
      Nat.card {p : Fin ((NeuralNetwork.ANNChain.cons head tail).dimAt (j.val + 1)) ×
        Fin ((NeuralNetwork.ANNChain.cons head tail).dimAt j.val) //
          ((NeuralNetwork.ANNChain.cons head tail).layerAt j.val).weight p.1 p.2 ≠ 0}) =
      Nat.card {p : Fin k × Fin m // head.weight p.1 p.2 ≠ 0} +
        (∑ j : Fin tail.length,
          Nat.card {p : Fin (tail.dimAt (j.val + 1)) × Fin (tail.dimAt j.val) //
            (tail.layerAt j.val).weight p.1 p.2 ≠ 0}) := by
  rw [← Equiv.sum_comp (finCongr (NeuralNetwork.ANNChain.length_cons head tail)).symm,
    Fin.sum_univ_succ]
  rfl

private lemma sum_weight_nnz_le_annChainNonzeroWeights :
    ∀ {m n : ℕ} (c : NeuralNetwork.ANNChain m n),
      (∑ j : Fin c.length,
        Nat.card {p : Fin (c.dimAt (j.val + 1)) × Fin (c.dimAt j.val) //
          (c.layerAt j.val).weight p.1 p.2 ≠ 0}) ≤
        annChainNonzeroWeights c
  | _, _, .single L => by
    rw [sum_single_weight_nnz]
    exact Nat.le_add_right _ _
  | _, _, .cons head tail => by
    rw [sum_cons_weight_nnz]
    exact add_le_add (Nat.le_add_right _ _) (sum_weight_nnz_le_annChainNonzeroWeights tail)

private lemma opNorm_toEuclideanLin_le_sqrt_nnz {m n : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hA : ∀ i j, |A i j| ≤ β) :
    ‖LinearMap.toContinuousLinearMap A.toEuclideanLin‖ ≤
      β * Real.sqrt (Nat.card {p : Fin n × Fin m // A p.1 p.2 ≠ 0} : ℝ) := by
  let s : ℕ := Nat.card {p : Fin n × Fin m // A p.1 p.2 ≠ 0}
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hsq : ‖A.toEuclideanLin x‖ ^ 2 ≤ (β * Real.sqrt (s : ℝ) * ‖x‖) ^ 2 := by
    have hx_sq : ‖x‖ ^ 2 = ∑ j : Fin m, (x j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    have hAx_sq : ‖A.toEuclideanLin x‖ ^ 2 = ∑ i : Fin n, (∑ j : Fin m, A i j * x j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Real.norm_eq_abs, sq_abs]
    have hcs : ∑ i : Fin n, (∑ j : Fin m, A i j * x j) ^ 2 ≤
        (∑ i : Fin n, ∑ j : Fin m, (A i j) ^ 2) * ‖x‖ ^ 2 := by
      calc ∑ i : Fin n, (∑ j : Fin m, A i j * x j) ^ 2
          ≤ ∑ i : Fin n, (∑ j : Fin m, (A i j) ^ 2) * (∑ j : Fin m, (x j) ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) x
        _ = (∑ i : Fin n, ∑ j : Fin m, (A i j) ^ 2) * ‖x‖ ^ 2 := by
            rw [← Finset.sum_mul, hx_sq]
    have hmat : ∑ i : Fin n, ∑ j : Fin m, (A i j) ^ 2 ≤ (s : ℝ) * β ^ 2 := by
      classical
      have hsum_prod : ∑ i : Fin n, ∑ j : Fin m, (A i j) ^ 2 =
          ∑ p : Fin n × Fin m, (A p.1 p.2) ^ 2 := by
        rw [← Fintype.sum_prod_type']
      have hterm : ∀ p : Fin n × Fin m,
          (A p.1 p.2) ^ 2 ≤ if A p.1 p.2 ≠ 0 then β ^ 2 else 0 := fun p ↦ by
        split_ifs with hp
        · rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hA p.1 p.2) 2
        · push Not at hp
          rw [hp]
          norm_num
      have hcard : (∑ p : Fin n × Fin m, if A p.1 p.2 ≠ 0 then β ^ 2 else 0) =
          (s : ℝ) * β ^ 2 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        dsimp only [s]
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      calc ∑ i : Fin n, ∑ j : Fin m, (A i j) ^ 2
          = ∑ p : Fin n × Fin m, (A p.1 p.2) ^ 2 := hsum_prod
        _ ≤ ∑ p : Fin n × Fin m, if A p.1 p.2 ≠ 0 then β ^ 2 else 0 :=
            Finset.sum_le_sum fun p _ ↦ hterm p
        _ = (s : ℝ) * β ^ 2 := hcard
    calc ‖A.toEuclideanLin x‖ ^ 2
        ≤ (∑ i : Fin n, ∑ j : Fin m, (A i j) ^ 2) * ‖x‖ ^ 2 := by rw [hAx_sq]; exact hcs
      _ ≤ ((s : ℝ) * β ^ 2) * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hmat (sq_nonneg _)
      _ = (β * Real.sqrt (s : ℝ) * ‖x‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg s)]
          ring
  change ‖A.toEuclideanLin x‖ ≤ β * Real.sqrt (s : ℝ) * ‖x‖
  nlinarith [norm_nonneg (A.toEuclideanLin x), mul_nonneg (mul_nonneg hβ0 (Real.sqrt_nonneg s))
    (norm_nonneg x)]

private lemma prod_sqrt_le_div_rpow_half {L : ℕ} (hL : 0 < L) (s : Fin L → ℕ)
    {W : ℕ} (hsum : (∑ j : Fin L, (s j : ℝ)) ≤ W) :
    (∏ j : Fin L, Real.sqrt (s j : ℝ)) ≤ ((W : ℝ) / (L : ℝ)) ^ ((L : ℝ) / 2) := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hL_ne : (L : ℝ) ≠ 0 := ne_of_gt hL_pos
  have hw_sum : ∑ _j : Fin L, (L : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hL_ne]
  have hamgm : ∏ j : Fin L, (s j : ℝ) ^ (L : ℝ)⁻¹ ≤
      ∑ j : Fin L, (L : ℝ)⁻¹ * (s j : ℝ) :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ (L : ℝ)⁻¹)
      (fun j ↦ (s j : ℝ)) (fun _ _ ↦ inv_nonneg.mpr (le_of_lt hL_pos)) hw_sum
      fun j _ ↦ Nat.cast_nonneg (s j)
  have ham_le : ∑ j : Fin L, (L : ℝ)⁻¹ * (s j : ℝ) ≤ (W : ℝ) / (L : ℝ) := by
    rw [← Finset.mul_sum, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hsum (le_of_lt hL_pos)
  have hpow : ∏ j : Fin L, (s j : ℝ) ≤ ((W : ℝ) / (L : ℝ)) ^ L := by
    have hpow_lhs : (∏ j : Fin L, (s j : ℝ) ^ (L : ℝ)⁻¹) ^ L = ∏ j : Fin L, (s j : ℝ) := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg (s j)), inv_mul_cancel₀ hL_ne,
        Real.rpow_one]
    rw [← hpow_lhs]
    exact pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (le_trans hamgm ham_le) L
  have hsq : (∏ j : Fin L, Real.sqrt (s j : ℝ)) ^ 2 ≤
      (((W : ℝ) / (L : ℝ)) ^ ((L : ℝ) / 2)) ^ 2 := by
    have hsq_lhs : (∏ j : Fin L, Real.sqrt (s j : ℝ)) ^ 2 = ∏ j : Fin L, (s j : ℝ) := by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun j _ ↦ Real.sq_sqrt (Nat.cast_nonneg (s j))
    have hsq_rhs : (((W : ℝ) / (L : ℝ)) ^ ((L : ℝ) / 2)) ^ 2 = ((W : ℝ) / (L : ℝ)) ^ L := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      simp [Real.rpow_natCast]
    rw [hsq_lhs, hsq_rhs]
    exact hpow
  nlinarith [Finset.prod_nonneg (fun j (_ : j ∈ Finset.univ) ↦ Real.sqrt_nonneg (s j : ℝ)),
    Real.rpow_nonneg (by positivity : 0 ≤ (W : ℝ) / (L : ℝ)) ((L : ℝ) / 2)]

/-- Remark 3.12 (`eq:Lipschitz_bound_NN`, `main.tex:630-633`): the ReLU realization of any ANN
`Φ` with `Φ.outDim = Φ.inDim`, `nnNonzeroWeights Φ ≤ W`, and `nnMaxWeightAbs Φ ≤ β` has Lipschitz
constant bounded by the product of layer matrix operator norms, which is bounded by
`β ^ Φ.length * (W / Φ.length) ^ (Φ.length / 2)`. -/
theorem ann_lipschitz_prod_opNorm_le_weight_bound (Φ : NeuralNetwork.ANN)
    (hout : Φ.outDim = Φ.inDim) {W : ℕ} {β : ℝ}
    (hW : nnNonzeroWeights Φ ≤ W) (hβ : nnMaxWeightAbs Φ ≤ β) :
    (∀ u v : EuclideanSpace ℝ (Fin Φ.inDim),
      ‖Φ.realizeEuclidVec NeuralNetwork.relu rfl hout u -
        Φ.realizeEuclidVec NeuralNetwork.relu rfl hout v‖ ≤
        (∏ j : Fin Φ.length,
          ‖LinearMap.toContinuousLinearMap (Φ.layerAt j.val).weight.toEuclideanLin‖) *
          ‖u - v‖) ∧
    (∏ j : Fin Φ.length,
      ‖LinearMap.toContinuousLinearMap (Φ.layerAt j.val).weight.toEuclideanLin‖) ≤
      β ^ Φ.length * ((W : ℝ) / (Φ.length : ℝ)) ^ ((Φ.length : ℝ) / 2) := by
  have hβ0 : 0 ≤ β := le_trans (nnMaxWeightAbs_nonneg Φ) hβ
  constructor
  · intro u v
    have hcast : Φ.realizeEuclidVec NeuralNetwork.relu rfl hout u -
        Φ.realizeEuclidVec NeuralNetwork.relu rfl hout v =
        WithLp.toLp 2 (NeuralNetwork.castVec hout.symm
          (Φ.chain.realize NeuralNetwork.relu u.ofLp -
            Φ.chain.realize NeuralNetwork.relu v.ofLp)) := rfl
    rw [hcast, norm_toLp_castVec hout.symm]
    exact annChain_realize_lipschitz Φ.chain u.ofLp v.ofLp
  · let s : Fin Φ.length → ℕ := fun j ↦
      Nat.card {p : Fin (Φ.dimAt (j.val + 1)) × Fin (Φ.dimAt j.val) //
        (Φ.layerAt j.val).weight p.1 p.2 ≠ 0}
    have hlayer : ∀ j : Fin Φ.length,
        ‖LinearMap.toContinuousLinearMap (Φ.layerAt j.val).weight.toEuclideanLin‖ ≤
          β * Real.sqrt (s j : ℝ) := fun j ↦
      opNorm_toEuclideanLin_le_sqrt_nnz (Φ.layerAt j.val).weight hβ0 fun p₁ p₂ ↦
        le_trans (abs_weight_le_annChainMaxWeightAbs Φ.chain j.val j.isLt (p₁, p₂)) hβ
    have hprod_le : (∏ j : Fin Φ.length,
        ‖LinearMap.toContinuousLinearMap (Φ.layerAt j.val).weight.toEuclideanLin‖) ≤
        ∏ j : Fin Φ.length, (β * Real.sqrt (s j : ℝ)) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hlayer j
    have hprod_split : ∏ j : Fin Φ.length, (β * Real.sqrt (s j : ℝ)) =
        β ^ Φ.length * ∏ j : Fin Φ.length, Real.sqrt (s j : ℝ) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hsum_s : (∑ j : Fin Φ.length, (s j : ℝ)) ≤ W := by
      have hnat : (∑ j : Fin Φ.length, s j) ≤ W :=
        le_trans (sum_weight_nnz_le_annChainNonzeroWeights Φ.chain) hW
      exact_mod_cast hnat
    have hsqrt_le := prod_sqrt_le_div_rpow_half Φ.length_pos s hsum_s
    exact le_trans hprod_le (hprod_split ▸ mul_le_mul_of_nonneg_left hsqrt_le (pow_nonneg hβ0 _))

/-- Transported Lipschitz weight bound for `Φ.realizeEuclidVec NeuralNetwork.relu hin hout`
with `hin : Φ.inDim = r` and `hout : Φ.outDim = r`. -/
theorem ann_lipschitz_le_weight_bound (Φ : NeuralNetwork.ANN) {r W : ℕ} {β : ℝ}
    (hin : Φ.inDim = r) (hout : Φ.outDim = r)
    (hW : nnNonzeroWeights Φ ≤ W) (hβ : nnMaxWeightAbs Φ ≤ β)
    (u v : EuclideanSpace ℝ (Fin r)) :
    ‖Φ.realizeEuclidVec NeuralNetwork.relu hin hout u -
      Φ.realizeEuclidVec NeuralNetwork.relu hin hout v‖ ≤
      β ^ Φ.length * ((W : ℝ) / (Φ.length : ℝ)) ^ ((Φ.length : ℝ) / 2) * ‖u - v‖ := by
  subst hin
  obtain ⟨h1, h2⟩ := ann_lipschitz_prod_opNorm_le_weight_bound Φ hout hW hβ
  exact le_trans (h1 u v) (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))

/-- Remark 3.12 (`eq:Lipschitz_NN_epsilon`, `main.tex:634-641`): any network in the feasible class
`InNNFeasibleSet r W_star L_star β_star Q` under the Lemma 3.10 parameter bounds has Lipschitz
constant bounded explicitly in terms of `ε / M` and `r`. -/
theorem nn_feasible_lipschitz_epsilon_bound {r d_S R W_star L_star : ℕ}
    {C_W C_β p M ε β_star : ℝ}
    {S Q : Set (EuclideanSpace ℝ (Fin r))} {Φ : NeuralNetwork.ANN}
    (hr : 1 ≤ r) (hR : 1 ≤ R)
    (hCW : 0 < C_W) (hCβ : 0 < C_β)
    (hM : 0 < M) (hε0 : 0 < ε)
    (hdiam_pos : 0 < Metric.diam S) (hdiam_le : Metric.diam S ≤ 2 * M)
    (hW1 : 1 ≤ W_star) (hβ1 : 1 ≤ β_star)
    (hW_ub : (W_star : ℝ) ≤
      C_W * (r : ℝ) * (R : ℝ) ^ (d_S + 1) * (ε / Metric.diam S) ^ (-(d_S : ℝ)))
    (hβ_ub : β_star ≤ C_β * Real.sqrt (r : ℝ) * (ε / M) ^ (-p))
    (hΦ : InNNFeasibleSet r W_star L_star β_star Q Φ) :
    let ρ₁ := (p + (d_S : ℝ) / 2) * (L_star : ℝ)
    let ρ₂ := (L_star : ℝ)
    ∃ (hin : Φ.inDim = r) (hout : Φ.outDim = r), ∀ u v,
      ‖Φ.realizeEuclidVec NeuralNetwork.relu hin hout u -
        Φ.realizeEuclidVec NeuralNetwork.relu hin hout v‖ ≤
        (C_β ^ L_star *
          (C_W * (R : ℝ) ^ (d_S + 1) * (2 : ℝ) ^ d_S) ^ ((L_star : ℝ) / 2)) *
          (ε / M) ^ (-ρ₁) * (r : ℝ) ^ ρ₂ * ‖u - v‖ := by
  let C : ℝ := C_β ^ L_star * (C_W * (R : ℝ) ^ (d_S + 1) * (2 : ℝ) ^ d_S) ^ ((L_star : ℝ) / 2)
  obtain ⟨hin, hout, hW, hL, hβ, _⟩ := (inNNFeasibleSet_iff r W_star L_star β_star Q Φ).mp hΦ
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hεM_pos : 0 < ε / M := div_pos hε0 hM
  have hβ_pow : β_star ^ Φ.length ≤
      C_β ^ L_star * (r : ℝ) ^ ((L_star : ℝ) / 2) * (ε / M) ^ (-p * (L_star : ℝ)) := by
    have h1 : β_star ^ Φ.length ≤ β_star ^ L_star := pow_le_pow_right₀ hβ1 hL
    have h2 : β_star ^ L_star ≤ (C_β * Real.sqrt (r : ℝ) * (ε / M) ^ (-p)) ^ L_star :=
      pow_le_pow_left₀ (by linarith) hβ_ub L_star
    have h3 : (C_β * Real.sqrt (r : ℝ) * (ε / M) ^ (-p)) ^ L_star =
        C_β ^ L_star * (r : ℝ) ^ ((L_star : ℝ) / 2) * (ε / M) ^ (-p * (L_star : ℝ)) := by
      rw [mul_pow, mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((r : ℝ) ^ (1 / 2 : ℝ)),
        ← Real.rpow_mul (le_of_lt hr_pos), ← Real.rpow_natCast ((ε / M) ^ (-p)),
        ← Real.rpow_mul (le_of_lt hεM_pos),
        show (1 / 2 : ℝ) * (L_star : ℝ) = (L_star : ℝ) / 2 by ring]
    exact le_trans h1 (h3 ▸ h2)
  have hW_rpow : ((W_star : ℝ) / (Φ.length : ℝ)) ^ ((Φ.length : ℝ) / 2) ≤
      (C_W * (R : ℝ) ^ (d_S + 1) * (2 : ℝ) ^ d_S) ^ ((L_star : ℝ) / 2) *
        (r : ℝ) ^ ((L_star : ℝ) / 2) * (ε / M) ^ (-(d_S : ℝ) * ((L_star : ℝ) / 2)) := by
    have hlen1 : (1 : ℝ) ≤ (Φ.length : ℝ) := by exact_mod_cast Φ.one_le_length
    have hW1' : (1 : ℝ) ≤ (W_star : ℝ) := by exact_mod_cast hW1
    have hdiv_le : (W_star : ℝ) / (Φ.length : ℝ) ≤ (W_star : ℝ) :=
      div_le_self (by linarith) hlen1
    have h1 : ((W_star : ℝ) / (Φ.length : ℝ)) ^ ((Φ.length : ℝ) / 2) ≤
        (W_star : ℝ) ^ ((Φ.length : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) hdiv_le (by positivity)
    have h2 : (W_star : ℝ) ^ ((Φ.length : ℝ) / 2) ≤ (W_star : ℝ) ^ ((L_star : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hW1' (by
        have hL' : (Φ.length : ℝ) ≤ (L_star : ℝ) := by exact_mod_cast hL
        linarith)
    have hdiam_eps : (ε / Metric.diam S) ^ (-(d_S : ℝ)) ≤
        (2 : ℝ) ^ d_S * (ε / M) ^ (-(d_S : ℝ)) := by
      have hdiv_ge : ε / (2 * M) ≤ ε / Metric.diam S :=
        div_le_div_of_nonneg_left (le_of_lt hε0) hdiam_pos hdiam_le
      have hle := Real.rpow_le_rpow_of_nonpos (by positivity) hdiv_ge
        (neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) d_S))
      have heq : (ε / (2 * M)) ^ (-(d_S : ℝ)) = (2 : ℝ) ^ d_S * (ε / M) ^ (-(d_S : ℝ)) := by
        rw [show ε / (2 * M) = (2 : ℝ)⁻¹ * (ε / M) by ring,
          Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity),
          Real.inv_rpow (by positivity), inv_inv, Real.rpow_natCast]
      exact heq ▸ hle
    have hW_bound' : (W_star : ℝ) ≤
        (C_W * (R : ℝ) ^ (d_S + 1) * (2 : ℝ) ^ d_S) * (r : ℝ) * (ε / M) ^ (-(d_S : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hdiam_eps
        (mul_nonneg (mul_nonneg hCW.le hr_pos.le) (pow_nonneg (Nat.cast_pos.mpr hR).le (d_S + 1)))
      linarith
    have h3 : (W_star : ℝ) ^ ((L_star : ℝ) / 2) ≤
        ((C_W * (R : ℝ) ^ (d_S + 1) * (2 : ℝ) ^ d_S) * (r : ℝ) *
          (ε / M) ^ (-(d_S : ℝ))) ^ ((L_star : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) hW_bound' (by positivity)
    have h4 : ((C_W * (R : ℝ) ^ (d_S + 1) * (2 : ℝ) ^ d_S) * (r : ℝ) *
        (ε / M) ^ (-(d_S : ℝ))) ^ ((L_star : ℝ) / 2) =
        (C_W * (R : ℝ) ^ (d_S + 1) * (2 : ℝ) ^ d_S) ^ ((L_star : ℝ) / 2) *
          (r : ℝ) ^ ((L_star : ℝ) / 2) * (ε / M) ^ (-(d_S : ℝ) * ((L_star : ℝ) / 2)) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (le_of_lt hεM_pos)]
    exact le_trans h1 (le_trans h2 (h4 ▸ h3))
  have hcomb : β_star ^ Φ.length * ((W_star : ℝ) / (Φ.length : ℝ)) ^ ((Φ.length : ℝ) / 2) ≤
      C * (ε / M) ^ (-((p + (d_S : ℝ) / 2) * (L_star : ℝ))) * (r : ℝ) ^ (L_star : ℝ) := by
    have hprod := mul_le_mul hβ_pow hW_rpow (by positivity) (by positivity)
    have hr_comb : (r : ℝ) ^ ((L_star : ℝ) / 2) * (r : ℝ) ^ ((L_star : ℝ) / 2) =
        (r : ℝ) ^ (L_star : ℝ) := by
      rw [← Real.rpow_add hr_pos]
      congr 1; ring
    have hε_comb : (ε / M) ^ (-p * (L_star : ℝ)) * (ε / M) ^ (-(d_S : ℝ) * ((L_star : ℝ) / 2)) =
        (ε / M) ^ (-((p + (d_S : ℝ) / 2) * (L_star : ℝ))) := by
      rw [← Real.rpow_add hεM_pos]
      congr 1; ring
    calc β_star ^ Φ.length * ((W_star : ℝ) / (Φ.length : ℝ)) ^ ((Φ.length : ℝ) / 2)
        ≤ (C_β ^ L_star * (r : ℝ) ^ ((L_star : ℝ) / 2) * (ε / M) ^ (-p * (L_star : ℝ))) *
            ((C_W * (R : ℝ) ^ (d_S + 1) * (2 : ℝ) ^ d_S) ^ ((L_star : ℝ) / 2) *
              (r : ℝ) ^ ((L_star : ℝ) / 2) * (ε / M) ^ (-(d_S : ℝ) * ((L_star : ℝ) / 2))) :=
          hprod
      _ = C * ((ε / M) ^ (-p * (L_star : ℝ)) * (ε / M) ^ (-(d_S : ℝ) * ((L_star : ℝ) / 2))) *
            ((r : ℝ) ^ ((L_star : ℝ) / 2) * (r : ℝ) ^ ((L_star : ℝ) / 2)) := by
          dsimp only [C]; ring
      _ = C * (ε / M) ^ (-((p + (d_S : ℝ) / 2) * (L_star : ℝ))) * (r : ℝ) ^ (L_star : ℝ) := by
          rw [hε_comb, hr_comb]
  refine ⟨hin, hout, fun u v ↦ ?_⟩
  exact le_trans (ann_lipschitz_le_weight_bound Φ hin hout hW hβ u v)
    (mul_le_mul_of_nonneg_right hcomb (norm_nonneg _))

end Remark3_12

/-! ### 4. End-to-End Combining Theorems -/

section CombiningTheorems

/-- Orthonormal lift of a `ℝ^r`-valued neural network `Φ` to the ambient space `ℝ^n` via
`z ↦ P (Φ (Pᵀ z))`. -/
def liftNN {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ) (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = r) (hout : Φ.outDim = r) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  P.toEuclideanLin (Φ.realizeEuclidVec NeuralNetwork.relu hin hout (Pᵀ.toEuclideanLin z))

lemma liftNN_def {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ) (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = r) (hout : Φ.outDim = r) :
    liftNN P Φ hin hout = fun z ↦
      P.toEuclideanLin (Φ.realizeEuclidVec NeuralNetwork.relu hin hout (Pᵀ.toEuclideanLin z)) := by
  rfl

@[simp]
lemma liftNN_apply {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ) (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = r) (hout : Φ.outDim = r) (z : EuclideanSpace ℝ (Fin n)) :
    liftNN P Φ hin hout z =
      P.toEuclideanLin (Φ.realizeEuclidVec NeuralNetwork.relu hin hout (Pᵀ.toEuclideanLin z)) := by
  rfl

private lemma norm_transpose_toEuclideanLin_le {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    (hP : IsOrthonormalCols P) (w : EuclideanSpace ℝ (Fin n)) :
    ‖Pᵀ.toEuclideanLin w‖ ≤ ‖w‖ := by
  let p := P.toEuclideanLin (Pᵀ.toEuclideanLin w)
  have hnorm : ‖Pᵀ.toEuclideanLin w‖ = ‖p‖ :=
    (norm_toEuclideanLin_of_isOrthonormalCols hP (Pᵀ.toEuclideanLin w)).symm
  have horth : ⟪p, w - p⟫ = 0 := by
    rw [← LinearMap.adjoint_inner_right, adjoint_toEuclideanLin]
    have htp : Pᵀ.toEuclideanLin (w - p) = 0 := by
      rw [map_sub, toEuclideanLin_transpose_mul_self hP, sub_self]
    rw [htp, inner_zero_right]
  have hpyth : ‖w‖ ^ 2 = ‖p‖ ^ 2 + ‖w - p‖ ^ 2 := by
    have hsplit : w = p + (w - p) := by abel
    conv_lhs => rw [hsplit]
    rw [norm_add_sq_real, horth]
    ring
  have hsq : ‖p‖ ^ 2 ≤ ‖w‖ ^ 2 := by linarith [sq_nonneg ‖w - p‖]
  nlinarith [norm_nonneg p, norm_nonneg w, hnorm]

private lemma liftNN_lipschitz_of_lipschitz {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    (hP : IsOrthonormalCols P) {Φ : NeuralNetwork.ANN} {hin : Φ.inDim = r} {hout : Φ.outDim = r}
    {L : ℝ} (hL0 : 0 ≤ L)
    (hΦ : ∀ u v, ‖Φ.realizeEuclidVec NeuralNetwork.relu hin hout u -
      Φ.realizeEuclidVec NeuralNetwork.relu hin hout v‖ ≤ L * ‖u - v‖)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ‖liftNN P Φ hin hout u - liftNN P Φ hin hout v‖ ≤ L * ‖u - v‖ := by
  rw [liftNN_apply, liftNN_apply, ← map_sub, norm_toEuclideanLin_of_isOrthonormalCols hP]
  have h1 := hΦ (Pᵀ.toEuclideanLin u) (Pᵀ.toEuclideanLin v)
  have h2 := mul_le_mul_of_nonneg_left
    (norm_transpose_toEuclideanLin_le hP (u - v)) hL0
  rw [map_sub] at h2
  exact le_trans h1 h2

private lemma liftNN_sub_norm_of_mem_subspaceV {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    (hP : IsOrthonormalCols P) {Φ : NeuralNetwork.ANN} {hin : Φ.inDim = r} {hout : Φ.outDim = r}
    {x : EuclideanSpace ℝ (Fin n)} (hxV : x ∈ subspaceV P) :
    ‖liftNN P Φ hin hout x - x‖ =
      ‖Φ.realizeEuclidVec NeuralNetwork.relu hin hout (Pᵀ.toEuclideanLin x) -
        Pᵀ.toEuclideanLin x‖ := by
  have hproj : P.toEuclideanLin (Pᵀ.toEuclideanLin x) = x := by
    rw [← toEuclideanLin_mul_apply]
    exact (mem_range_toEuclideanLin_iff_proj hP x).mp ((mem_subspaceV_iff P x).mp hxV)
  rw [liftNN_apply]
  nth_rw 2 [← hproj]
  rw [← map_sub, norm_toEuclideanLin_of_isOrthonormalCols hP]

private lemma diam_image_transpose_eq {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    (hP : IsOrthonormalCols P) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_bdd : Bornology.IsBounded S)
    (hSV : S ⊆ (subspaceV P : Set (EuclideanSpace ℝ (Fin n)))) :
    Metric.diam (Pᵀ.toEuclideanLin '' S) = Metric.diam S := by
  have hSr_bdd : Bornology.IsBounded (Pᵀ.toEuclideanLin '' S) :=
    (LinearMap.toContinuousLinearMap Pᵀ.toEuclideanLin).lipschitzWith.isBounded_image hS_bdd
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le Metric.diam_nonneg ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [dist_eq_norm, ← map_sub]
    exact le_trans (norm_transpose_toEuclideanLin_le hP (x - y))
      (by simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem hS_bdd hx hy)
  · refine Metric.diam_le_of_forall_dist_le Metric.diam_nonneg ?_
    intro x hx y hy
    have hxyV : x - y ∈ subspaceV P := (subspaceV P).sub_mem (hSV hx) (hSV hy)
    have hproj : P.toEuclideanLin (Pᵀ.toEuclideanLin (x - y)) = x - y := by
      rw [← toEuclideanLin_mul_apply]
      exact (mem_range_toEuclideanLin_iff_proj hP (x - y)).mp ((mem_subspaceV_iff P _).mp hxyV)
    have hdist : dist x y = dist (Pᵀ.toEuclideanLin x) (Pᵀ.toEuclideanLin y) := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      conv_lhs => rw [← hproj, norm_toEuclideanLin_of_isOrthonormalCols hP]
    rw [hdist]
    exact Metric.dist_le_diam_of_mem hSr_bdd ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

private lemma diam_pos_of_ahlfors_regular {n r : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hr : 0 < r) (hP : IsOrthonormalCols P)
    (hX : SupportsInCompact X M μ) (hV : SupportedInV P μ)
    {c_S δ₀ : ℝ} (hcS : 0 < c_S) (hδ₀ : 0 < δ₀)
    (hreg : ∀ z ∈ Pᵀ.toEuclideanLin '' μ.support, ∀ δ₁ : ℝ, 0 < δ₁ → δ₁ ≤ δ₀ →
      ENNReal.ofReal c_S * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) δ₁) ≤
        volume (Metric.closedBall z δ₁ ∩ Pᵀ.toEuclideanLin '' μ.support)) :
    0 < Metric.diam μ.support := by
  have hsupp_ne : μ.support.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h0 : μ Set.univ = 0 := by simpa [h] using Measure.measure_compl_support (μ := μ)
    exact zero_ne_one (h0.symm.trans measure_univ)
  obtain ⟨x₀, hx₀⟩ := hsupp_ne
  let Sr : Set (EuclideanSpace ℝ (Fin r)) := Pᵀ.toEuclideanLin '' μ.support
  let z₀ : EuclideanSpace ℝ (Fin r) := Pᵀ.toEuclideanLin x₀
  have hz₀ : z₀ ∈ Sr := ⟨x₀, hx₀, rfl⟩
  have hvol_ball_pos : 0 < volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) δ₀) :=
    lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin r)) hδ₀)
      (measure_mono Metric.ball_subset_closedBall)
  have hvol_Sr_pos : 0 < volume Sr := by
    have h1 : 0 < ENNReal.ofReal c_S *
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) δ₀) :=
      pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr hcS).ne' hvol_ball_pos.ne')
    exact lt_of_lt_of_le h1 (le_trans (hreg z₀ hz₀ δ₀ hδ₀ le_rfl)
      (measure_mono Set.inter_subset_right))
  have hvol_sing : volume ({z₀} : Set (EuclideanSpace ℝ (Fin r))) = 0 := by
    have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
    rw [← Metric.closedBall_zero, EuclideanSpace.volume_closedBall, Fintype.card_fin,
      ENNReal.ofReal_zero, zero_pow hr.ne', zero_mul]
  have hnot_sub : ¬ Sr ⊆ {z₀} := fun hsub ↦
    not_lt_of_ge (le_trans (measure_mono hsub) (le_of_eq hvol_sing)) hvol_Sr_pos
  obtain ⟨z₁, hz₁, hz₁_ne⟩ := Set.not_subset.mp hnot_sub
  have hz₁_ne' : z₁ ≠ z₀ := by simpa [Set.mem_singleton_iff] using hz₁_ne
  have hSr_bdd : Bornology.IsBounded Sr :=
    (LinearMap.toContinuousLinearMap Pᵀ.toEuclideanLin).lipschitzWith.isBounded_image
      hX.isCompact_support.isBounded
  have hSr_diam_pos : 0 < Metric.diam Sr :=
    lt_of_lt_of_le (dist_pos.mpr (Ne.symm hz₁_ne')) (Metric.dist_le_diam_of_mem hSr_bdd hz₀ hz₁)
  have hdiam_eq : Metric.diam Sr = Metric.diam μ.support :=
    diam_image_transpose_eq hP hX.isCompact_support.isBounded
      (Set.Subset.trans (subset_convexHull ℝ μ.support) ((supportedInV_iff P μ).mp hV))
  exact hdiam_eq ▸ hSr_diam_pos

private lemma lem_NN_existence_lifted {n r d_S : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hr : 0 < r) (hP : IsOrthonormalCols P) (hdS : 0 < d_S)
    (hS_comp : IsCompact S) (hdiamS_pos : 0 < Metric.diam S)
    (hSV : S ⊆ (subspaceV P : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ (p C_W C_β : ℝ), 0 < p ∧ 0 < C_W ∧ 0 < C_β ∧
      ∀ {R : ℕ} {Q : Set (EuclideanSpace ℝ (Fin r))} {M δ : ℝ},
        0 < M → (∀ z ∈ S, ‖z‖ ≤ M) → 0 < δ →
        ∀ centers : Fin R → EuclideanSpace ℝ (Fin n),
          (S ⊆ ⋃ i : Fin R, Metric.ball (centers i) (δ / 4)) →
          ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
          ∃ (W_star L_star : ℕ) (β_star : ℝ) (D_ε_nn : NeuralNetwork.ANN)
            (hin : D_ε_nn.inDim = r) (hout : D_ε_nn.outDim = r),
            1 ≤ W_star ∧ 1 ≤ L_star ∧ 1 ≤ β_star ∧
            InNNFeasibleSet r W_star L_star β_star Q D_ε_nn ∧
            (W_star : ℝ) ≤
              C_W * (r : ℝ) * (R : ℝ) ^ (d_S + 1) * (ε / Metric.diam S) ^ (-(d_S : ℝ)) ∧
            L_star = Nat.clog 2 d_S + Nat.clog 2 r + 2 ∧
            β_star ≤ C_β * Real.sqrt (r : ℝ) * (ε / M) ^ (-p) ∧
            (∀ z ∈ S, ‖liftNN P D_ε_nn hin hout z - z‖ ≤ ε) ∧
            (∀ u v,
              ‖liftNN P D_ε_nn hin hout u - liftNN P D_ε_nn hin hout v‖ ≤ 1 * ‖u - v‖) := by
  let Sr : Set (EuclideanSpace ℝ (Fin r)) := Pᵀ.toEuclideanLin '' S
  have hSr_diam : Metric.diam Sr = Metric.diam S :=
    diam_image_transpose_eq hP hS_comp.isBounded hSV
  obtain ⟨p, C_W, C_β, hp, hCW, hCβ, hlem⟩ :=
    lem_NN_existence_uniform_aux hr hdS (hSr_diam.symm ▸ hdiamS_pos)
  refine ⟨p, C_W, C_β, hp, hCW, hCβ,
    fun {R} {Q} {M δ} hM hS_bound hδ centers hcov ε hε ↦ ?_⟩
  have hSr_bound : ∀ w ∈ Sr, ‖w‖ ≤ M := by
    rintro _ ⟨z, hz, rfl⟩
    exact le_trans (norm_transpose_toEuclideanLin_le hP z) (hS_bound z hz)
  have hSr_cov : Sr ⊆ ⋃ i : Fin R, Metric.ball (Pᵀ.toEuclideanLin (centers i)) (δ / 4) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hz)
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hi ⊢
    rw [← map_sub]
    exact lt_of_le_of_lt (norm_transpose_toEuclideanLin_le hP _) hi
  obtain ⟨W_star, L_star, β_star, D_ε_nn, hW1, hL1, hβ1, hfeas, hW_ub, hL_eq, hβ_ub,
    hin, hout, hDε_approx, hDε_lip⟩ :=
    hlem hM hSr_bound hδ (fun i ↦ Pᵀ.toEuclideanLin (centers i)) hSr_cov ε hε
  refine ⟨W_star, L_star, β_star, D_ε_nn, hin, hout, hW1, hL1, hβ1, hfeas,
    hSr_diam ▸ hW_ub, hL_eq, hβ_ub, fun z hz ↦ ?_,
    liftNN_lipschitz_of_lipschitz hP zero_le_one hDε_lip⟩
  rw [liftNN_sub_norm_of_mem_subspaceV hP (hSV hz)]
  exact hDε_approx (Pᵀ.toEuclideanLin z) ⟨z, hz, rfl⟩

private lemma part2_prob_bound_of_emp_event {n r m : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hNoise : NoiseCovModel P S_Υ) {x x₀ : EuclideanSpace ℝ (Fin n)} (hx_supp : x ∈ μ.support)
    {D_N : ∀ (N : ℕ), (Fin N → EuclideanSpace ℝ (Fin n)) → (Fin N → EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D_ε : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L_DN ε γ ρ K₁ K₂ : ℝ} {K : Set (EuclideanSpace ℝ (Fin n))} {N₀ : ℕ}
    (hL_DN : 0 ≤ L_DN) (hε : 0 ≤ ε) (hγ : 0 ≤ γ) (hK₂ : 0 < K₂)
    (hDN_lip : ∀ N xs υs u v, ‖D_N N xs υs u - D_N N xs υs v‖ ≤ L_DN * ‖u - v‖)
    (hDε_lip : ∀ u v, ‖D_ε u - D_ε v‖ ≤ 1 * ‖u - v‖)
    (hDε_approx : ∀ z ∈ μ.support, ‖D_ε z - z‖ ≤ ε)
    (hDN_opt : ∀ N xs υs, (∀ i, xs i ∈ μ.support) →
      ∑ j : Fin N, ‖D_N N xs υs (xs j + υs j) - xs j‖ ^ 2 ≤
        ∑ j : Fin N, ‖D_ε (xs j + υs j) - xs j‖ ^ 2)
    {e : EuclideanSpace ℝ (Fin m)}
    (hiter_K : ∀ N xs υs (k : ℕ),
      pnpIterate (D_N N xs υs) A B γ (A.toEuclideanLin x + e) x₀ k - x ∈ K)
    (hcontract : ∀ z ∈ K, ‖z - γ • (B * A).toEuclideanLin z‖ ≤ ρ * ‖z‖)
    (hq0 : 0 ≤ L_DN * ρ) (hq1 : L_DN * ρ < 1)
    (hN₀ : ∀ N : ℕ, N₀ ≤ N →
      1 - K₂ * (N : ℝ) ^ (-2 : ℝ) ≤
        (Measure.pi fun _ : Fin N ↦ μ).real
          {xs : Fin N → EuclideanSpace ℝ (Fin n) |
            (∀ i, xs i ∈ μ.support) ∧
            ∀ z ∈ μ.support, Metric.infDist z (Set.range xs) ≤
              K₁ * (1 + (2 : ℝ)) ^ (1 / (r : ℝ)) * (Real.log N / N) ^ (1 / (r : ℝ))})
    {N : ℕ} [NeZero N] (hN : N₀ ≤ N) :
    let S_tilde := reducedCov P S_Υ
    let q := L_DN * ρ
    let y := A.toEuclideanLin x + e
    let μ_joint := (Measure.pi fun _ : Fin N ↦ μ).prod
      (Measure.pi fun _ : Fin N ↦ noiseMeasure P S_tilde)
    let C := L_DN * γ * ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ +
      (L_DN + Real.sqrt 2) * (1 + Real.sqrt (4 * Real.log N / ((N : ℝ) * r))) *
        Real.sqrt (lambdaMax S_tilde * (N : ℝ) * r) +
      (1 + L_DN) * K₁ * (3 : ℝ) ^ (1 / (r : ℝ)) * (Real.log N / N) ^ (1 / (r : ℝ)) +
      Real.sqrt (2 * (N : ℝ)) * ε
    1 - (K₂ + 1) * (N : ℝ) ^ (-2 : ℝ) ≤
      μ_joint.real
        {pr | ∀ k : ℕ, ‖pnpIterate (D_N N pr.1 pr.2) A B γ y x₀ k - x‖ ≤
          q ^ k * ‖x₀ - x‖ + (1 - q ^ k) / (1 - q) * C} := by
  obtain ⟨hr, hP, _, _, hS⟩ := (noiseCovModel_iff P S_Υ).mp hNoise
  have : IsProbabilityMeasure (noiseMeasure P (reducedCov P S_Υ)) :=
    isProbabilityMeasure_noiseMeasure
  have hX_ev := hN₀ N hN
  rw [show (1 : ℝ) + 2 = 3 by norm_num] at hX_ev
  have hΥ_ev := noise_good_event_prob (N := N) hr hP hS
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hprod_lb := prod_real_ge_one_sub_add
    (mul_nonneg (le_of_lt hK₂) (le_of_lt (Real.rpow_pos_of_pos hN_pos _)))
    (le_of_lt (Real.rpow_pos_of_pos hN_pos _)) hX_ev hΥ_ev
  rw [show K₂ * (N : ℝ) ^ (-2 : ℝ) + (N : ℝ) ^ (-2 : ℝ) = (K₂ + 1) * (N : ℝ) ^ (-2 : ℝ) by ring]
    at hprod_lb
  refine le_trans hprod_lb (measureReal_mono ?_ (measure_ne_top _ _))
  rintro ⟨xs, υs⟩ ⟨⟨hxs_supp, hdist⟩, hυs⟩ k
  have hdet := nn_pnp_deterministic_bound hL_DN zero_le_one hε hγ (hDN_lip N xs υs) hDε_lip
    (fun i ↦ hDε_approx (xs i) (hxs_supp i)) (hDN_opt N xs υs hxs_supp)
    (hiter_K N xs υs) hcontract hq0 hq1 k
  have hcoef_nn : 0 ≤ (1 - (L_DN * ρ) ^ k) / (1 - L_DN * ρ) :=
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0 (le_of_lt hq1))) (sub_nonneg.mpr (le_of_lt hq1))
  have hnoise_mul : (L_DN + Real.sqrt 2 * (1 : ℝ)) * Real.sqrt (∑ j : Fin N, ‖υs j‖ ^ 2) ≤
      (L_DN + Real.sqrt 2) * (1 + Real.sqrt (4 * Real.log N / ((N : ℝ) * r))) *
        Real.sqrt (lambdaMax (reducedCov P S_Υ) * (N : ℝ) * r) := by
    rw [mul_one, mul_assoc]; exact mul_le_mul_of_nonneg_left hυs (by positivity)
  have hdist_mul : (1 + L_DN) * Metric.infDist x (Set.range xs) ≤
      (1 + L_DN) * K₁ * (3 : ℝ) ^ (1 / (r : ℝ)) * (Real.log N / N) ^ (1 / (r : ℝ)) := by
    have := mul_le_mul_of_nonneg_left (hdist x hx_supp) (by linarith : 0 ≤ 1 + L_DN)
    linarith
  have hmul := mul_le_mul_of_nonneg_left (by linarith :
    L_DN * γ * ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ +
      (L_DN + Real.sqrt 2 * (1 : ℝ)) * Real.sqrt (∑ j : Fin N, ‖υs j‖ ^ 2) +
      Real.sqrt (2 * (N : ℝ)) * ε + (1 + L_DN) * Metric.infDist x (Set.range xs) ≤
    L_DN * γ * ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ +
      (L_DN + Real.sqrt 2) * (1 + Real.sqrt (4 * Real.log N / ((N : ℝ) * r))) *
        Real.sqrt (lambdaMax (reducedCov P S_Υ) * (N : ℝ) * r) +
      (1 + L_DN) * K₁ * (3 : ℝ) ^ (1 / (r : ℝ)) * (Real.log N / N) ^ (1 / (r : ℝ)) +
      Real.sqrt (2 * (N : ℝ)) * ε) hcoef_nn
  dsimp only at hdet ⊢
  linarith

/-- End-to-end Theorem 3.11 Part 1 (`thm:recovery_pointwise_NN`, Repair (a): `conicalCondNum`)
with the approximant `D_ε` supplied by Lemma 3.10 (`lem_NN_existence_uniform`) and Erratum E6
tangent-cone invariance hypothesis `hiter_K` (implied e.g. when `x₀ ∈ convexHull ℝ μ.support`
and `∀ υs z, D_N υs z ∈ convexHull ℝ μ.support`). -/
theorem recovery_pointwise_NN_with_existence_part1_singVal :
    ∃ (c : ℕ),
      ∀ {n r m d_S : ℕ}
        {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
        {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
        {μ : Measure (EuclideanSpace ℝ (Fin n))}
        {S : Set (EuclideanSpace ℝ (Fin n))},
        NoiseCovModel P S_Υ → (B * A).PosSemidef → 0 < d_S →
        ∀ [ChartedSpace (EuclideanSpace ℝ (Fin d_S)) S],
          IsCompact S → S.Nonempty →
          S ⊆ (subspaceV P : Set (EuclideanSpace ℝ (Fin n))) →
          ∃ (p C_W C_β : ℝ), 0 < p ∧ 0 < C_W ∧ 0 < C_β ∧
            ∀ {R : ℕ} {Q : Set (EuclideanSpace ℝ (Fin r))} {M δ : ℝ},
              0 < M → (∀ z ∈ S, ‖z‖ ≤ M) → Pᵀ.toEuclideanLin '' S ⊆ Q →
              0 < δ → ∀ centers : Fin R → EuclideanSpace ℝ (Fin n),
                (S ⊆ ⋃ i : Fin R, Metric.ball (centers i) (δ / 4)) →
                ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
                  ∃ (W_star L_star : ℕ) (β_star : ℝ),
                    1 ≤ W_star ∧ 1 ≤ L_star ∧ 1 ≤ β_star ∧
                    (W_star : ℝ) ≤
                      C_W * (r : ℝ) * (R : ℝ) ^ (d_S + 1) * (ε / Metric.diam S) ^ (-(d_S : ℝ)) ∧
                    L_star = Nat.clog 2 d_S + Nat.clog 2 r + c ∧
                    β_star ≤ C_β * Real.sqrt (r : ℝ) * (ε / M) ^ (-p) ∧
                    ∀ {N : ℕ} [NeZero N] {x x₀ : EuclideanSpace ℝ (Fin n)},
                      (convexTangentCone (convexHull ℝ μ.support) x ∩
                        Metric.sphere 0 1).Nonempty →
                      (∀ z ∈ convexTangentCone (convexHull ℝ μ.support) x,
                        (B * A).toEuclideanLin z = 0 → z = 0) →
                      ∀ {xs : Fin N → EuclideanSpace ℝ (Fin n)},
                        (∀ i, xs i ∈ S) →
                        ∀ (e : EuclideanSpace ℝ (Fin m))
                          (D_N : (Fin N → EuclideanSpace ℝ (Fin n)) →
                            EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
                          {L_DN : ℝ}, 0 ≤ L_DN →
                  (L_DN ≤ 1 ∨
                    conicalCondNum (B * A) (convexTangentCone (convexHull ℝ μ.support) x) <
                      (1 - L_DN ^ (-(2 : ℝ))) ^ (-(1 / 2 : ℝ))) →
                  (∀ υs u v, ‖D_N υs u - D_N υs v‖ ≤ L_DN * ‖u - v‖) →
                  (∀ υs (Φ : NeuralNetwork.ANN), InNNFeasibleSet r W_star L_star β_star Q Φ →
                    ∀ (hin : Φ.inDim = r) (hout : Φ.outDim = r),
                    ∑ j : Fin N, ‖D_N υs (xs j + υs j) - xs j‖ ^ 2 ≤
                      ∑ j : Fin N, ‖liftNN P Φ hin hout (xs j + υs j) - xs j‖ ^ 2) →
                  (∀ υs (k : ℕ),
                    pnpIterate (D_N υs) A B (lambdaMax (B * A))⁻¹
                      (A.toEuclideanLin x + e) x₀ k - x ∈
                      convexTangentCone (convexHull ℝ μ.support) x) →
                  let S_tilde := reducedCov P S_Υ
                  let K := convexTangentCone (convexHull ℝ μ.support) x
                  let γ := (lambdaMax (B * A))⁻¹
                  let q := L_DN * Real.sqrt (1 - (conicalCondNum (B * A) K)⁻¹ ^ 2)
                  let y := A.toEuclideanLin x + e
                  (0 ≤ q ∧ q < 1) ∧
                    1 - (N : ℝ) ^ (-2 : ℝ) ≤
                      (Measure.pi fun _ : Fin N ↦ noiseMeasure P S_tilde).real
                        {υs : Fin N → EuclideanSpace ℝ (Fin n) | ∀ k : ℕ,
                          ‖pnpIterate (D_N υs) A B γ y x₀ k - x‖ ≤
                            q ^ k * ‖x₀ - x‖ + (1 - q ^ k) / (1 - q) *
                              (L_DN * γ *
                                  ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ +
                                (L_DN + Real.sqrt 2) *
                                  (1 + Real.sqrt (4 * Real.log N / ((N : ℝ) * r))) *
                                  Real.sqrt (lambdaMax S_tilde * (N : ℝ) * r) +
                                (1 + L_DN) * Metric.infDist x (Set.range xs) +
                                Real.sqrt (2 * (N : ℝ)) * ε)} := by
  refine ⟨2, fun {n r m d_S} {P S_Υ A B μ S} hNoise hBA hdS _ hS_comp hSne hSV ↦ ?_⟩
  obtain ⟨hr, hP, _, _, _⟩ := (noiseCovModel_iff P S_Υ).mp hNoise
  obtain ⟨p, C_W, C_β, hp, hCW, hCβ, hlem⟩ :=
    lem_NN_existence_lifted hr hP hdS hS_comp
      (diam_pos_of_chartedSpace_nonempty hdS hS_comp.isBounded hSne) hSV
  refine ⟨p, C_W, C_β, hp, hCW, hCβ,
    fun {R} {Q} {M δ} hM hS_bound _hSQ hδ centers hcov ε hε ↦ ?_⟩
  obtain ⟨W_star, L_star, β_star, D_ε_nn, hin, hout, hW1, hL1, hβ1, hfeas, hW_ub, hL_eq, hβ_ub,
    hDε_S, hDε_lip⟩ := hlem hM hS_bound hδ centers hcov ε hε
  refine ⟨W_star, L_star, β_star, hW1, hL1, hβ1, hW_ub, hL_eq, hβ_ub,
    fun {N} _ {x x₀} hK_ne h_inj {xs} hxs_S e D_N {L_DN} hL_DN hcond hDN_lip hDN_opt hiter_K ↦ ?_⟩
  have hres := recovery_pointwise_NN_part1_singVal hNoise hBA hK_ne h_inj hL_DN zero_le_one
    (le_of_lt hε.1) hcond hDN_lip hDε_lip (fun i ↦ hDε_S (xs i) (hxs_S i))
    (fun υs ↦ hDN_opt υs _ hfeas _ _) e hiter_K
  rwa [show L_DN + Real.sqrt 2 * (1 : ℝ) = L_DN + Real.sqrt 2 by ring] at hres

/-- End-to-end Theorem 3.11 Part 1 (`thm:recovery_pointwise_NN`, Repair (b): `conicalCondNumRE`)
with the approximant `D_ε` supplied by Lemma 3.10 (`lem_NN_existence_uniform`) and Erratum E6
tangent-cone invariance hypothesis `hiter_K` (implied e.g. when `x₀ ∈ convexHull ℝ μ.support`
and `∀ υs z, D_N υs z ∈ convexHull ℝ μ.support`). -/
theorem recovery_pointwise_NN_with_existence_part1_rayleigh :
    ∃ (c : ℕ),
      ∀ {n r m d_S : ℕ}
        {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
        {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
        {μ : Measure (EuclideanSpace ℝ (Fin n))}
        {S : Set (EuclideanSpace ℝ (Fin n))},
        NoiseCovModel P S_Υ → (B * A).PosSemidef → 0 < d_S →
        ∀ [ChartedSpace (EuclideanSpace ℝ (Fin d_S)) S],
          IsCompact S → S.Nonempty →
          S ⊆ (subspaceV P : Set (EuclideanSpace ℝ (Fin n))) →
          ∃ (p C_W C_β : ℝ), 0 < p ∧ 0 < C_W ∧ 0 < C_β ∧
            ∀ {R : ℕ} {Q : Set (EuclideanSpace ℝ (Fin r))} {M δ : ℝ},
              0 < M → (∀ z ∈ S, ‖z‖ ≤ M) → Pᵀ.toEuclideanLin '' S ⊆ Q →
              0 < δ → ∀ centers : Fin R → EuclideanSpace ℝ (Fin n),
                (S ⊆ ⋃ i : Fin R, Metric.ball (centers i) (δ / 4)) →
                ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
                  ∃ (W_star L_star : ℕ) (β_star : ℝ),
                    1 ≤ W_star ∧ 1 ≤ L_star ∧ 1 ≤ β_star ∧
                    (W_star : ℝ) ≤
                      C_W * (r : ℝ) * (R : ℝ) ^ (d_S + 1) * (ε / Metric.diam S) ^ (-(d_S : ℝ)) ∧
                    L_star = Nat.clog 2 d_S + Nat.clog 2 r + c ∧
                    β_star ≤ C_β * Real.sqrt (r : ℝ) * (ε / M) ^ (-p) ∧
                    ∀ {N : ℕ} [NeZero N] {x x₀ : EuclideanSpace ℝ (Fin n)},
                      (convexTangentCone (convexHull ℝ μ.support) x ∩
                        Metric.sphere 0 1).Nonempty →
                      (∀ z ∈ convexTangentCone (convexHull ℝ μ.support) x,
                        (B * A).toEuclideanLin z = 0 → z = 0) →
                      ∀ {xs : Fin N → EuclideanSpace ℝ (Fin n)},
                        (∀ i, xs i ∈ S) →
                        ∀ (e : EuclideanSpace ℝ (Fin m))
                          (D_N : (Fin N → EuclideanSpace ℝ (Fin n)) →
                            EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
                          {L_DN : ℝ}, 0 ≤ L_DN →
                  (L_DN ≤ 1 ∨
                    conicalCondNumRE (B * A) (convexTangentCone (convexHull ℝ μ.support) x) <
                      (1 - L_DN ^ (-(2 : ℝ))) ^ (-(1 / 2 : ℝ))) →
                  (∀ υs u v, ‖D_N υs u - D_N υs v‖ ≤ L_DN * ‖u - v‖) →
                  (∀ υs (Φ : NeuralNetwork.ANN), InNNFeasibleSet r W_star L_star β_star Q Φ →
                    ∀ (hin : Φ.inDim = r) (hout : Φ.outDim = r),
                    ∑ j : Fin N, ‖D_N υs (xs j + υs j) - xs j‖ ^ 2 ≤
                      ∑ j : Fin N, ‖liftNN P Φ hin hout (xs j + υs j) - xs j‖ ^ 2) →
                  (∀ υs (k : ℕ),
                    pnpIterate (D_N υs) A B
                      (conicalCondNumRE (B * A) (convexTangentCone (convexHull ℝ μ.support) x) *
                        lambdaMax (B * A))⁻¹
                      (A.toEuclideanLin x + e) x₀ k - x ∈
                      convexTangentCone (convexHull ℝ μ.support) x) →
                  let S_tilde := reducedCov P S_Υ
                  let K := convexTangentCone (convexHull ℝ μ.support) x
                  let γ := (conicalCondNumRE (B * A) K * lambdaMax (B * A))⁻¹
                  let q := L_DN * Real.sqrt (1 - (conicalCondNumRE (B * A) K)⁻¹ ^ 2)
                  let y := A.toEuclideanLin x + e
                  (0 ≤ q ∧ q < 1) ∧
                    1 - (N : ℝ) ^ (-2 : ℝ) ≤
                      (Measure.pi fun _ : Fin N ↦ noiseMeasure P S_tilde).real
                        {υs : Fin N → EuclideanSpace ℝ (Fin n) | ∀ k : ℕ,
                          ‖pnpIterate (D_N υs) A B γ y x₀ k - x‖ ≤
                            q ^ k * ‖x₀ - x‖ + (1 - q ^ k) / (1 - q) *
                              (L_DN * γ *
                                  ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ +
                                (L_DN + Real.sqrt 2) *
                                  (1 + Real.sqrt (4 * Real.log N / ((N : ℝ) * r))) *
                                  Real.sqrt (lambdaMax S_tilde * (N : ℝ) * r) +
                                (1 + L_DN) * Metric.infDist x (Set.range xs) +
                                Real.sqrt (2 * (N : ℝ)) * ε)} := by
  refine ⟨2, fun {n r m d_S} {P S_Υ A B μ S} hNoise hBA hdS _ hS_comp hSne hSV ↦ ?_⟩
  obtain ⟨hr, hP, _, _, _⟩ := (noiseCovModel_iff P S_Υ).mp hNoise
  obtain ⟨p, C_W, C_β, hp, hCW, hCβ, hlem⟩ :=
    lem_NN_existence_lifted hr hP hdS hS_comp
      (diam_pos_of_chartedSpace_nonempty hdS hS_comp.isBounded hSne) hSV
  refine ⟨p, C_W, C_β, hp, hCW, hCβ,
    fun {R} {Q} {M δ} hM hS_bound _hSQ hδ centers hcov ε hε ↦ ?_⟩
  obtain ⟨W_star, L_star, β_star, D_ε_nn, hin, hout, hW1, hL1, hβ1, hfeas, hW_ub, hL_eq, hβ_ub,
    hDε_S, hDε_lip⟩ := hlem hM hS_bound hδ centers hcov ε hε
  refine ⟨W_star, L_star, β_star, hW1, hL1, hβ1, hW_ub, hL_eq, hβ_ub,
    fun {N} _ {x x₀} hK_ne h_inj {xs} hxs_S e D_N {L_DN} hL_DN hcond hDN_lip hDN_opt hiter_K ↦ ?_⟩
  have hres := recovery_pointwise_NN_part1_rayleigh hNoise hBA hK_ne h_inj hL_DN zero_le_one
    (le_of_lt hε.1) hcond hDN_lip hDε_lip (fun i ↦ hDε_S (xs i) (hxs_S i))
    (fun υs ↦ hDN_opt υs _ hfeas _ _) e hiter_K
  rwa [show L_DN + Real.sqrt 2 * (1 : ℝ) = L_DN + Real.sqrt 2 by ring] at hres

/-- End-to-end Theorem 3.11 Part 2 (`thm:recovery_pointwise_NN`, Repair (a): `conicalCondNum`)
with the approximant `D_ε` supplied on `S = μ.support` via Ahlfors-regular positive diameter and
Erratum E6 tangent-cone invariance hypothesis `hiter_K` (implied e.g. when
`x₀ ∈ convexHull ℝ μ.support` and `∀ N xs υs z, D_N N xs υs z ∈ convexHull ℝ μ.support`).
Boundaryless `[ChartedSpace _ μ.support]` is omitted in Part 2 so compact `r`-manifolds with
boundary (e.g. closed balls) satisfy `hreg` (`0 < Metric.diam μ.support` follows from `hreg`). -/
theorem recovery_pointwise_NN_with_existence_part2_singVal :
    ∃ (c : ℕ),
      ∀ {n r m d_S : ℕ}
        {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
        {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
        {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
        {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ],
        SupportsInCompact X M μ → NoiseCovModel P S_Υ → SupportedInV P μ →
        (B * A).PosSemidef → 0 < d_S →
        ∀ {c_dens c_S δ₀ : ℝ}, 0 < c_dens → 0 < c_S → 0 < δ₀ →
        (∀ U : Set (EuclideanSpace ℝ (Fin r)), MeasurableSet U →
          U ⊆ Pᵀ.toEuclideanLin '' μ.support →
          ENNReal.ofReal c_dens * volume U ≤ μ.map Pᵀ.toEuclideanLin U) →
        (∀ z ∈ Pᵀ.toEuclideanLin '' μ.support, ∀ δ₁ : ℝ, 0 < δ₁ → δ₁ ≤ δ₀ →
          ENNReal.ofReal c_S * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) δ₁) ≤
            volume (Metric.closedBall z δ₁ ∩ Pᵀ.toEuclideanLin '' μ.support)) →
        ∃ (p C_W C_β K₁ K₂ : ℝ) (N₀ : ℕ),
          0 < p ∧ 0 < C_W ∧ 0 < C_β ∧ 0 < K₁ ∧ 0 < K₂ ∧ 0 < N₀ ∧
          ∀ {R : ℕ} {Q : Set (EuclideanSpace ℝ (Fin r))} {δ : ℝ},
            Pᵀ.toEuclideanLin '' μ.support ⊆ Q →
            0 < δ → ∀ centers : Fin R → EuclideanSpace ℝ (Fin n),
            (μ.support ⊆ ⋃ i : Fin R, Metric.ball (centers i) (δ / 4)) →
            ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
              ∃ (W_star L_star : ℕ) (β_star : ℝ),
                1 ≤ W_star ∧ 1 ≤ L_star ∧ 1 ≤ β_star ∧
                (W_star : ℝ) ≤
                  C_W * (r : ℝ) * (R : ℝ) ^ (d_S + 1) *
                    (ε / Metric.diam μ.support) ^ (-(d_S : ℝ)) ∧
                L_star = Nat.clog 2 d_S + Nat.clog 2 r + c ∧
                β_star ≤ C_β * Real.sqrt (r : ℝ) * (ε / M) ^ (-p) ∧
                ∀ {x x₀ : EuclideanSpace ℝ (Fin n)}, x ∈ μ.support →
                  (convexTangentCone (convexHull ℝ μ.support) x ∩
                    Metric.sphere 0 1).Nonempty →
                  (∀ z ∈ convexTangentCone (convexHull ℝ μ.support) x,
                    (B * A).toEuclideanLin z = 0 → z = 0) →
                  ∀ (e : EuclideanSpace ℝ (Fin m))
                    (D_N : ∀ (N : ℕ), (Fin N → EuclideanSpace ℝ (Fin n)) →
                      (Fin N → EuclideanSpace ℝ (Fin n)) →
                      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
                    {L_DN : ℝ}, 0 ≤ L_DN →
                  (L_DN ≤ 1 ∨
                    conicalCondNum (B * A) (convexTangentCone (convexHull ℝ μ.support) x) <
                      (1 - L_DN ^ (-(2 : ℝ))) ^ (-(1 / 2 : ℝ))) →
                  (∀ N xs υs u v, ‖D_N N xs υs u - D_N N xs υs v‖ ≤ L_DN * ‖u - v‖) →
                  (∀ N xs υs, (∀ i, xs i ∈ μ.support) →
                    ∀ (Φ : NeuralNetwork.ANN), InNNFeasibleSet r W_star L_star β_star Q Φ →
                      ∀ (hin : Φ.inDim = r) (hout : Φ.outDim = r),
                      ∑ j : Fin N, ‖D_N N xs υs (xs j + υs j) - xs j‖ ^ 2 ≤
                        ∑ j : Fin N, ‖liftNN P Φ hin hout (xs j + υs j) - xs j‖ ^ 2) →
                  (∀ N xs υs (k : ℕ),
                    pnpIterate (D_N N xs υs) A B (lambdaMax (B * A))⁻¹
                      (A.toEuclideanLin x + e) x₀ k - x ∈
                      convexTangentCone (convexHull ℝ μ.support) x) →
                  let S_tilde := reducedCov P S_Υ
                  let K := convexTangentCone (convexHull ℝ μ.support) x
                  let γ := (lambdaMax (B * A))⁻¹
                  let q := L_DN * Real.sqrt (1 - (conicalCondNum (B * A) K)⁻¹ ^ 2)
                  let y := A.toEuclideanLin x + e
                  (0 ≤ q ∧ q < 1) ∧
                    ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
                      let noiseErr := (L_DN + Real.sqrt 2) *
                        (1 + Real.sqrt (4 * Real.log N / ((N : ℝ) * r))) *
                        Real.sqrt (lambdaMax S_tilde * (N : ℝ) * r)
                      1 - (K₂ + 1) * (N : ℝ) ^ (-2 : ℝ) ≤
                        ((Measure.pi fun _ : Fin N ↦ μ).prod
                          (Measure.pi fun _ : Fin N ↦ noiseMeasure P S_tilde)).real
                          {pr | ∀ k : ℕ,
                            ‖pnpIterate (D_N N pr.1 pr.2) A B γ y x₀ k - x‖ ≤
                              q ^ k * ‖x₀ - x‖ + (1 - q ^ k) / (1 - q) *
                                (L_DN * γ *
                                    ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ +
                                  noiseErr +
                                  (1 + L_DN) * K₁ * (3 : ℝ) ^ (1 / (r : ℝ)) *
                                    (Real.log N / N) ^ (1 / (r : ℝ)) +
                                  Real.sqrt (2 * (N : ℝ)) * ε)} := by
  refine ⟨2, fun {n r m d_S} {P S_Υ A B X M μ} _ hX hNoise hV hBA hdS
      {c_dens c_S δ₀} hc hcS hδ₀ hdens hreg ↦ ?_⟩
  obtain ⟨hr, hP, _, _, _⟩ := (noiseCovModel_iff P S_Υ).mp hNoise
  have hdiam_pos : 0 < Metric.diam μ.support :=
    diam_pos_of_ahlfors_regular hr hP hX hV hcS hδ₀ hreg
  obtain ⟨p, C_W, C_β, hp, hCW, hCβ, hlem⟩ :=
    lem_NN_existence_lifted hr hP hdS hX.isCompact_support hdiam_pos
      (Set.Subset.trans (subset_convexHull ℝ μ.support) ((supportedInV_iff P μ).mp hV))
  obtain ⟨K₁, hK₁, K₂, hK₂, hprob⟩ :=
    max_dist_empirical_high_prob hP hr hX hV hc hcS hδ₀ hdens hreg
  obtain ⟨N₀, hN₀_pos, hN₀⟩ := hprob 2 two_pos
  refine ⟨p, C_W, C_β, K₁, K₂, N₀, hp, hCW, hCβ, hK₁, hK₂, hN₀_pos,
    fun {R} {Q} {δ} _hSQ hδ centers hcov ε hε ↦ ?_⟩
  obtain ⟨W_star, L_star, β_star, D_ε_nn, hin, hout, hW1, hL1, hβ1, hfeas, hW_ub, hL_eq, hβ_ub,
    hDε_S, hDε_lip⟩ :=
    hlem hX.2.1 (fun z hz ↦ hX.2.2.1 z (hX.support_subset hz)) hδ centers hcov ε hε
  refine ⟨W_star, L_star, β_star, hW1, hL1, hβ1, hW_ub, hL_eq, hβ_ub,
    fun {x x₀} hx_supp hK_ne h_inj e D_N {L_DN} hL_DN hcond hDN_lip hDN_opt hiter_K ↦ ?_⟩
  obtain ⟨hγ, hcontract, hq0, hq1⟩ := nn_singVal_setup hBA hL_DN hK_ne h_inj hcond
  refine ⟨⟨hq0, hq1⟩, fun N _ hN ↦ ?_⟩
  exact part2_prob_bound_of_emp_event hNoise hx_supp hL_DN (le_of_lt hε.1) hγ hK₂
    hDN_lip hDε_lip hDε_S (fun N xs υs hxs ↦ hDN_opt N xs υs hxs _ hfeas _ _)
    hiter_K hcontract hq0 hq1 hN₀ hN

/-- End-to-end Theorem 3.11 Part 2 (`thm:recovery_pointwise_NN`, Repair (b): `conicalCondNumRE`)
with the approximant `D_ε` supplied on `S = μ.support` via Ahlfors-regular positive diameter and
Erratum E6 tangent-cone invariance hypothesis `hiter_K` (implied e.g. when
`x₀ ∈ convexHull ℝ μ.support` and `∀ N xs υs z, D_N N xs υs z ∈ convexHull ℝ μ.support`).
Boundaryless `[ChartedSpace _ μ.support]` is omitted in Part 2 so compact `r`-manifolds with
boundary (e.g. closed balls) satisfy `hreg` (`0 < Metric.diam μ.support` follows from `hreg`). -/
theorem recovery_pointwise_NN_with_existence_part2_rayleigh :
    ∃ (c : ℕ),
      ∀ {n r m d_S : ℕ}
        {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
        {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
        {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
        {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ],
        SupportsInCompact X M μ → NoiseCovModel P S_Υ → SupportedInV P μ →
        (B * A).PosSemidef → 0 < d_S →
        ∀ {c_dens c_S δ₀ : ℝ}, 0 < c_dens → 0 < c_S → 0 < δ₀ →
        (∀ U : Set (EuclideanSpace ℝ (Fin r)), MeasurableSet U →
          U ⊆ Pᵀ.toEuclideanLin '' μ.support →
          ENNReal.ofReal c_dens * volume U ≤ μ.map Pᵀ.toEuclideanLin U) →
        (∀ z ∈ Pᵀ.toEuclideanLin '' μ.support, ∀ δ₁ : ℝ, 0 < δ₁ → δ₁ ≤ δ₀ →
          ENNReal.ofReal c_S * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) δ₁) ≤
            volume (Metric.closedBall z δ₁ ∩ Pᵀ.toEuclideanLin '' μ.support)) →
        ∃ (p C_W C_β K₁ K₂ : ℝ) (N₀ : ℕ),
          0 < p ∧ 0 < C_W ∧ 0 < C_β ∧ 0 < K₁ ∧ 0 < K₂ ∧ 0 < N₀ ∧
          ∀ {R : ℕ} {Q : Set (EuclideanSpace ℝ (Fin r))} {δ : ℝ},
            Pᵀ.toEuclideanLin '' μ.support ⊆ Q →
            0 < δ → ∀ centers : Fin R → EuclideanSpace ℝ (Fin n),
            (μ.support ⊆ ⋃ i : Fin R, Metric.ball (centers i) (δ / 4)) →
            ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
              ∃ (W_star L_star : ℕ) (β_star : ℝ),
                1 ≤ W_star ∧ 1 ≤ L_star ∧ 1 ≤ β_star ∧
                (W_star : ℝ) ≤
                  C_W * (r : ℝ) * (R : ℝ) ^ (d_S + 1) *
                    (ε / Metric.diam μ.support) ^ (-(d_S : ℝ)) ∧
                L_star = Nat.clog 2 d_S + Nat.clog 2 r + c ∧
                β_star ≤ C_β * Real.sqrt (r : ℝ) * (ε / M) ^ (-p) ∧
                ∀ {x x₀ : EuclideanSpace ℝ (Fin n)}, x ∈ μ.support →
                  (convexTangentCone (convexHull ℝ μ.support) x ∩
                    Metric.sphere 0 1).Nonempty →
                  (∀ z ∈ convexTangentCone (convexHull ℝ μ.support) x,
                    (B * A).toEuclideanLin z = 0 → z = 0) →
                  ∀ (e : EuclideanSpace ℝ (Fin m))
                    (D_N : ∀ (N : ℕ), (Fin N → EuclideanSpace ℝ (Fin n)) →
                      (Fin N → EuclideanSpace ℝ (Fin n)) →
                      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
                    {L_DN : ℝ}, 0 ≤ L_DN →
                  (L_DN ≤ 1 ∨
                    conicalCondNumRE (B * A) (convexTangentCone (convexHull ℝ μ.support) x) <
                      (1 - L_DN ^ (-(2 : ℝ))) ^ (-(1 / 2 : ℝ))) →
                  (∀ N xs υs u v, ‖D_N N xs υs u - D_N N xs υs v‖ ≤ L_DN * ‖u - v‖) →
                  (∀ N xs υs, (∀ i, xs i ∈ μ.support) →
                    ∀ (Φ : NeuralNetwork.ANN), InNNFeasibleSet r W_star L_star β_star Q Φ →
                      ∀ (hin : Φ.inDim = r) (hout : Φ.outDim = r),
                      ∑ j : Fin N, ‖D_N N xs υs (xs j + υs j) - xs j‖ ^ 2 ≤
                        ∑ j : Fin N, ‖liftNN P Φ hin hout (xs j + υs j) - xs j‖ ^ 2) →
                  (∀ N xs υs (k : ℕ),
                    pnpIterate (D_N N xs υs) A B
                      (conicalCondNumRE (B * A) (convexTangentCone (convexHull ℝ μ.support) x) *
                        lambdaMax (B * A))⁻¹
                      (A.toEuclideanLin x + e) x₀ k - x ∈
                      convexTangentCone (convexHull ℝ μ.support) x) →
                  let S_tilde := reducedCov P S_Υ
                  let K := convexTangentCone (convexHull ℝ μ.support) x
                  let γ := (conicalCondNumRE (B * A) K * lambdaMax (B * A))⁻¹
                  let q := L_DN * Real.sqrt (1 - (conicalCondNumRE (B * A) K)⁻¹ ^ 2)
                  let y := A.toEuclideanLin x + e
                  (0 ≤ q ∧ q < 1) ∧
                    ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
                      let noiseErr := (L_DN + Real.sqrt 2) *
                        (1 + Real.sqrt (4 * Real.log N / ((N : ℝ) * r))) *
                        Real.sqrt (lambdaMax S_tilde * (N : ℝ) * r)
                      1 - (K₂ + 1) * (N : ℝ) ^ (-2 : ℝ) ≤
                        ((Measure.pi fun _ : Fin N ↦ μ).prod
                          (Measure.pi fun _ : Fin N ↦ noiseMeasure P S_tilde)).real
                          {pr | ∀ k : ℕ,
                            ‖pnpIterate (D_N N pr.1 pr.2) A B γ y x₀ k - x‖ ≤
                              q ^ k * ‖x₀ - x‖ + (1 - q ^ k) / (1 - q) *
                                (L_DN * γ *
                                    ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ +
                                  noiseErr +
                                  (1 + L_DN) * K₁ * (3 : ℝ) ^ (1 / (r : ℝ)) *
                                    (Real.log N / N) ^ (1 / (r : ℝ)) +
                                  Real.sqrt (2 * (N : ℝ)) * ε)} := by
  refine ⟨2, fun {n r m d_S} {P S_Υ A B X M μ} _ hX hNoise hV hBA hdS
      {c_dens c_S δ₀} hc hcS hδ₀ hdens hreg ↦ ?_⟩
  obtain ⟨hr, hP, _, _, _⟩ := (noiseCovModel_iff P S_Υ).mp hNoise
  have hdiam_pos : 0 < Metric.diam μ.support :=
    diam_pos_of_ahlfors_regular hr hP hX hV hcS hδ₀ hreg
  obtain ⟨p, C_W, C_β, hp, hCW, hCβ, hlem⟩ :=
    lem_NN_existence_lifted hr hP hdS hX.isCompact_support hdiam_pos
      (Set.Subset.trans (subset_convexHull ℝ μ.support) ((supportedInV_iff P μ).mp hV))
  obtain ⟨K₁, hK₁, K₂, hK₂, hprob⟩ :=
    max_dist_empirical_high_prob hP hr hX hV hc hcS hδ₀ hdens hreg
  obtain ⟨N₀, hN₀_pos, hN₀⟩ := hprob 2 two_pos
  refine ⟨p, C_W, C_β, K₁, K₂, N₀, hp, hCW, hCβ, hK₁, hK₂, hN₀_pos,
    fun {R} {Q} {δ} _hSQ hδ centers hcov ε hε ↦ ?_⟩
  obtain ⟨W_star, L_star, β_star, D_ε_nn, hin, hout, hW1, hL1, hβ1, hfeas, hW_ub, hL_eq, hβ_ub,
    hDε_S, hDε_lip⟩ :=
    hlem hX.2.1 (fun z hz ↦ hX.2.2.1 z (hX.support_subset hz)) hδ centers hcov ε hε
  refine ⟨W_star, L_star, β_star, hW1, hL1, hβ1, hW_ub, hL_eq, hβ_ub,
    fun {x x₀} hx_supp hK_ne h_inj e D_N {L_DN} hL_DN hcond hDN_lip hDN_opt hiter_K ↦ ?_⟩
  obtain ⟨hγ, hcontract, hq0, hq1⟩ := nn_rayleigh_setup hBA hL_DN hK_ne h_inj hcond
  refine ⟨⟨hq0, hq1⟩, fun N _ hN ↦ ?_⟩
  exact part2_prob_bound_of_emp_event hNoise hx_supp hL_DN (le_of_lt hε.1) hγ hK₂
    hDN_lip hDε_lip hDε_S (fun N xs υs hxs ↦ hDN_opt N xs υs hxs _ hfeas _ _)
    hiter_K hcontract hq0 hq1 hN₀ hN

end CombiningTheorems

end

end Papers.arxiv_2607_29525

end
