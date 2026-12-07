module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonhard Grosse, Sara Saeidian, Tobias
   Oechtering, "Extremal Mechanisms for Pointwise Maximal Leakage", arXiv:2310.07381 (v1),
   https://arxiv.org/abs/2310.07381v1, DOI: https://doi.org/10.1109/TIFS.2024.3449556. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07381.UniformOpt

import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Jensen

/-!
# Extremal Mechanisms for Pointwise Maximal Leakage: General Linear Program

Polytope of feasible lift vectors $\mathbf{V}(k, P_X)$, extreme-point enumeration procedure
(Algorithm 1), linear-program reformulation over $\mathbf{V}^*(k, P_X)$ (Theorem 5), vertex-count
upper bound and uniform-prior strict-inequality analysis (Remark 2), and ternary boundary analysis
(Example 3) for `arXiv:2310.07381v1` ("Extremal Mechanisms for Pointwise Maximal Leakage",
Leonhard Grosse, Sara Saeidian, Tobias Oechtering, 2023; IEEE TIFS 2024, DOI
`10.1109/TIFS.2024.3449556`).

## Main declarations

- `Papers.arxiv_2310_07381.liftPolytope`: the polytope $\mathbf{V}(k, P_X)$ of feasible lift
  vectors in Eq. (13) (`eq:liftVertices`).
- `Papers.arxiv_2310_07381.isCompactPolyhedron_liftPolytope`,
  `Papers.arxiv_2310_07381.isPolytope_liftPolytope`: compactness and convexity of
  `liftPolytope pX ε` via `Matrix.halfspacePolyhedron`.
- `Papers.arxiv_2310_07381.liftVertexOfSubset`,
  `Papers.arxiv_2310_07381.enumLiftVertices`,
  `Papers.arxiv_2310_07381.mem_extremePoints_liftPolytope_iff_mem_enumLiftVertices`: Algorithm 1
  (`alg:vertexenumeration`) and exact equivalence between its output set and the extreme points
  $\mathbf{V}^*(k, P_X)$ of `liftPolytope pX ε`.
- `Papers.arxiv_2310_07381.IsLPFeasibleWeights`, `Papers.arxiv_2310_07381.lpObjective`,
  `Papers.arxiv_2310_07381.exists_mem_feasibleMechanismsN_ge_lpObjective`,
  `Papers.arxiv_2310_07381.exists_lpWeights_ge_subconvexUtility`: **Theorem 5** (`thrm:LP`),
  proving that the linear program over $\mathbf{V}^*(k, P_X)$ has the same optimal value as
  maximizing `subconvexUtility μ` over $\mathcal{M}_N(\varepsilon)$.
- `Papers.arxiv_2310_07381.card_enumLiftVertices_le`,
  `Papers.arxiv_2310_07381.remark2_uniform_equality_counterexample`: **Remark 2**
  (`remark:LPsize`, Eq. (14)), proving the upper bound
  $|\mathbf{V}^*(k, P_X)| \le \sum_{l=1}^k (N - l + 1) \binom{N}{l - 1}$ and showing strict
  inequality ($6 < 9$) for the uniform prior on $N = 3$ with $k = 2$, $\varepsilon = \log 2$.
- `Papers.arxiv_2310_07381.example3_res`,
  `Papers.arxiv_2310_07381.example3_pair01_mem_extremePoints`,
  `Papers.arxiv_2310_07381.example3_v1_mem_extremePoints_iff`,
  `Papers.arxiv_2310_07381.example3_v1_not_mem_counterexample`,
  `Papers.arxiv_2310_07381.example3_r33_nonpos_and_not_mem`: **Example 3**, characterizing all
  four displayed ternary candidate vectors in privacy region $k = 2$.

## Source correspondence

From `conference_101719.tex` (`arXiv:2310.07381v1`):

- `sections/lp.tex`: `\label{eq:liftVertices}` (`liftPolytope`), `\label{alg:vertexenumeration}`
  (`liftVertexOfSubset`, `enumLiftVertices`), `\label{thrm:LP}` (`IsLPFeasibleWeights`,
  `lpObjective`, `exists_mem_feasibleMechanismsN_ge_lpObjective`,
  `exists_lpWeights_ge_subconvexUtility`), `\label{remark:LPsize}` and
  `\label{eq:LPorderupperbound}` (`card_enumLiftVertices_le`,
  `remark2_uniform_equality_counterexample`), and Example 3 (`example3_res`,
  `example3_pair01_mem_extremePoints`, `example3_v1_mem_extremePoints_iff`,
  `example3_v1_not_mem_counterexample`, `example3_r33_nonpos_and_not_mem`).
- `sections/appendix.tex`: `\label{app:LP}`.

## Formalization Notes

See `README.md#formalization-notes` for formal counterexamples to the equality claim in
Remark 2 (`remark2_uniform_equality_counterexample`) and to the unconditional membership of
$(e^\varepsilon, 0, r_3(1))^T$ and $(e^\varepsilon, e^\varepsilon, r_3(3))^T$ in Example 3
(`example3_v1_not_mem_counterexample`, `example3_r33_nonpos_and_not_mem`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2310_07381

open InformationTheory ProbabilityTheory Real

section LiftPolytope

/-- Polytope $\mathbf{V}(k, P_X)$ of feasible lift vectors in Eq. (13):
vectors $\bm{\lambda} \in [0, e^\varepsilon]^N$ satisfying $\sum_{i=1}^N \lambda_i P_X(x_i) = 1$
and $\sum_{i=1}^N \mathbb{I}(\lambda_i > 0) P_X(x_i) \ge e^{-\varepsilon}$. -/
noncomputable def liftPolytope {N : ℕ} (pX : Fin N → ℝ) (ε : ℝ) : Set (Fin N → ℝ) :=
  {lam | (∀ i : Fin N, 0 ≤ lam i ∧ lam i ≤ Real.exp ε) ∧
    (∑ i : Fin N, lam i * pX i = 1) ∧
    Real.exp (-ε) ≤ ∑ i : Fin N with 0 < lam i, pX i}

/-- Unfolding membership characterization for `liftPolytope`. -/
lemma mem_liftPolytope_iff {N : ℕ} {pX : Fin N → ℝ} {ε : ℝ} {lam : Fin N → ℝ} :
    lam ∈ liftPolytope pX ε ↔
      (∀ i : Fin N, 0 ≤ lam i ∧ lam i ≤ Real.exp ε) ∧
        (∑ i : Fin N, lam i * pX i = 1) ∧
        Real.exp (-ε) ≤ ∑ i : Fin N with 0 < lam i, pX i :=
  Iff.rfl

/-- For a probability distribution `pX`, the support-mass condition
$\sum_{i : \lambda_i > 0} P_X(x_i) \ge e^{-\varepsilon}$ is automatically implied by
$\bm{\lambda} \in [0, e^\varepsilon]^N$ and $\sum_i \lambda_i P_X(x_i) = 1$, so `liftPolytope`
is defined purely by linear inequalities and equations. -/
lemma mem_liftPolytope_iff_linear {N : ℕ} {pX : Fin N → ℝ} (hpX : IsProbDist pX) {ε : ℝ}
    {lam : Fin N → ℝ} :
    lam ∈ liftPolytope pX ε ↔
      (∀ i : Fin N, 0 ≤ lam i ∧ lam i ≤ Real.exp ε) ∧ ∑ i : Fin N, lam i * pX i = 1 := by
  rw [mem_liftPolytope_iff]
  refine ⟨fun ⟨hbox, hsum, _⟩ ↦ ⟨hbox, hsum⟩, fun ⟨hbox, hsum⟩ ↦ ⟨hbox, hsum, ?_⟩⟩
  have h1 : (1 : ℝ) ≤ Real.exp ε * ∑ i : Fin N with 0 < lam i, pX i := by
    calc
      (1 : ℝ) = ∑ i : Fin N, lam i * pX i := hsum.symm
      _ = ∑ i : Fin N with 0 < lam i, lam i * pX i := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N ↦ 0 < lam i)]
            have hzero :
                ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ¬ 0 < lam i), lam i * pX i = 0 :=
              Finset.sum_eq_zero fun i hi ↦ by
                have hle : lam i ≤ 0 := not_lt.mp (Finset.mem_filter.mp hi).2
                have heq : lam i = 0 := le_antisymm hle (hbox i).1
                simp [heq]
            rw [hzero, add_zero]
      _ ≤ ∑ i : Fin N with 0 < lam i, Real.exp ε * pX i :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (hbox i).2 (hpX.nonneg i)
      _ = Real.exp ε * ∑ i : Fin N with 0 < lam i, pX i :=
            (Finset.mul_sum _ _ _).symm
  rw [Real.exp_neg]
  have hexp_pos : 0 < Real.exp ε := Real.exp_pos ε
  calc
    (Real.exp ε)⁻¹ = (Real.exp ε)⁻¹ * 1 := (mul_one _).symm
    _ ≤ (Real.exp ε)⁻¹ * (Real.exp ε * ∑ i : Fin N with 0 < lam i, pX i) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hexp_pos.le)
    _ = ∑ i : Fin N with 0 < lam i, pX i :=
          inv_mul_cancel_left₀ hexp_pos.ne' _

/-- Halfspace constraint matrix representing `liftPolytope pX ε` in `Fin N → ℝ`. -/
private def liftPolyMatrix {N : ℕ} (pX : Fin N → ℝ) :
    Matrix (Fin N ⊕ Fin N ⊕ Unit ⊕ Unit) (Fin N) ℝ :=
  Matrix.of fun r c ↦ match r with
    | Sum.inl i => if c = i then 1 else 0
    | Sum.inr (Sum.inl i) => if c = i then -1 else 0
    | Sum.inr (Sum.inr (Sum.inl ())) => pX c
    | Sum.inr (Sum.inr (Sum.inr ())) => -pX c

/-- Halfspace right-hand side vector representing `liftPolytope pX ε`. -/
private noncomputable def liftPolyRHS (N : ℕ) (ε : ℝ) : Fin N ⊕ Fin N ⊕ Unit ⊕ Unit → ℝ
  | Sum.inl _ => Real.exp ε
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr (Sum.inl ())) => 1
  | Sum.inr (Sum.inr (Sum.inr ())) => -1

private lemma liftPolytope_eq_halfspace {N : ℕ} {pX : Fin N → ℝ} (hpX : IsProbDist pX) (ε : ℝ) :
    liftPolytope pX ε = (liftPolyMatrix pX).halfspacePolyhedron (liftPolyRHS N ε) := by
  ext lam
  rw [mem_liftPolytope_iff_linear hpX, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
  have hhi_row (i : Fin N) : ((liftPolyMatrix pX) *ᵥ lam) (Sum.inl i) = lam i := by
    simp [Matrix.mulVec, dotProduct, liftPolyMatrix]
  have hlo_row (i : Fin N) : ((liftPolyMatrix pX) *ᵥ lam) (Sum.inr (Sum.inl i)) = -lam i := by
    simp [Matrix.mulVec, dotProduct, liftPolyMatrix]
  have hsum_up :
      ((liftPolyMatrix pX) *ᵥ lam) (Sum.inr (Sum.inr (Sum.inl ()))) =
        ∑ i : Fin N, lam i * pX i := by
    simp only [Matrix.mulVec, dotProduct, liftPolyMatrix, Matrix.of_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hsum_lo :
      ((liftPolyMatrix pX) *ᵥ lam) (Sum.inr (Sum.inr (Sum.inr ()))) =
        -(∑ i : Fin N, lam i * pX i) := by
    simp only [Matrix.mulVec, dotProduct, liftPolyMatrix, Matrix.of_apply, neg_mul,
      Finset.sum_neg_distrib]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
  refine ⟨fun ⟨hbox, hsum⟩ r ↦ ?_, fun h ↦ ⟨fun i ↦ ⟨?_, ?_⟩, ?_⟩⟩
  · rcases r with i | i | ⟨⟩ | ⟨⟩
    · rw [hhi_row i, liftPolyRHS]; exact (hbox i).2
    · rw [hlo_row i, liftPolyRHS]; linarith [(hbox i).1]
    · rw [hsum_up, liftPolyRHS]; exact hsum.le
    · rw [hsum_lo, liftPolyRHS]; linarith
  · have hlo := h (Sum.inr (Sum.inl i))
    rw [hlo_row i, liftPolyRHS] at hlo
    linarith
  · have hhi := h (Sum.inl i)
    rwa [hhi_row i, liftPolyRHS] at hhi
  · have hup := h (Sum.inr (Sum.inr (Sum.inl ())))
    have hlo := h (Sum.inr (Sum.inr (Sum.inr ())))
    rw [hsum_up, liftPolyRHS] at hup
    rw [hsum_lo, liftPolyRHS] at hlo
    linarith

/-- For a probability distribution `pX` and `0 ≤ ε`, `liftPolytope pX ε` is a nonempty compact
convex polyhedron in `Fin N → ℝ`. -/
theorem isCompactPolyhedron_liftPolytope {N : ℕ} {pX : Fin N → ℝ} (hpX : IsProbDist pX)
    {ε : ℝ} (hε : 0 ≤ ε) :
    Convex.IsCompactPolyhedron (liftPolytope pX ε) := by
  have heq := liftPolytope_eq_halfspace hpX ε
  have hbdd : Bornology.IsBounded (liftPolytope pX ε) := by
    refine (Metric.isBounded_Icc (0 : Fin N → ℝ) (fun _ ↦ Real.exp ε)).subset fun lam hlam ↦ ?_
    obtain ⟨hbox, _⟩ := (mem_liftPolytope_iff_linear hpX).mp hlam
    exact ⟨fun i ↦ (hbox i).1, fun i ↦ (hbox i).2⟩
  have hpoly : Convex.IsPolytope (liftPolytope pX ε) := by
    rw [heq, ← (liftPolyMatrix pX).convexHull_extremePoints_halfspacePolyhedron (heq ▸ hbdd)]
    exact ⟨((liftPolyMatrix pX).finite_extremePoints_halfspacePolyhedron
      (liftPolyRHS N ε)).toFinset, by simp⟩
  have hne : (liftPolytope pX ε).Nonempty := by
    refine ⟨fun _ ↦ (1 : ℝ), (mem_liftPolytope_iff_linear hpX).mpr ⟨fun _ ↦ ?_, ?_⟩⟩
    · exact ⟨zero_le_one, Real.one_le_exp hε⟩
    · simp [hpX.sum_eq_one]
  exact Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨hne, hpoly⟩

/-- For a probability distribution `pX` and `0 ≤ ε`, `liftPolytope pX ε` is a convex polytope
(`Convex.IsPolytope`). -/
theorem isPolytope_liftPolytope {N : ℕ} {pX : Fin N → ℝ} (hpX : IsProbDist pX)
    {ε : ℝ} (hε : 0 ≤ ε) :
    Convex.IsPolytope (liftPolytope pX ε) :=
  (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
    (isCompactPolyhedron_liftPolytope hpX hε)).2

/-- Helper: for an antitone vector `pX : Fin N → ℝ`, the sum over any subset `S` of cardinality
`l ≤ N` is at most the prefix sum over `{i | i.val < l}`. -/
private lemma sum_subset_le_prefix_local {N : ℕ} {pX : Fin N → ℝ} (hanti : Antitone pX)
    (S : Finset (Fin N)) :
    ∑ x ∈ S, pX x ≤ ∑ x : Fin N with x.val < S.card, pX x := by
  let l : ℕ := S.card
  have hl_le_N : l ≤ N := (Finset.card_le_univ S).trans_eq (Fintype.card_fin N)
  let e : Fin l ↪o Fin N := S.orderEmbOfFin rfl
  have hval_le (i : Fin l) : i.val ≤ (e i).val := by
    obtain ⟨v, hv⟩ := i
    induction v with
    | zero => exact Nat.zero_le _
    | succ v ih =>
      have hv_lt : v < l := Nat.lt_of_succ_lt hv
      have hlt : (⟨v, hv_lt⟩ : Fin l) < ⟨v + 1, hv⟩ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self v)
      have helt : (e ⟨v, hv_lt⟩).val < (e ⟨v + 1, hv⟩).val := e.strictMono hlt
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih hv_lt) helt)
  have hsum_e : ∑ x ∈ S, pX x = ∑ i : Fin l, pX (e i) := by
    have hmap : S = Finset.univ.map e.toEmbedding := by ext x; simp [e]
    rw [hmap, Finset.sum_map]
    rfl
  have hsum_pref : ∑ x : Fin N with x.val < l, pX x =
      ∑ i : Fin l, pX ⟨i.val, Nat.lt_of_lt_of_le i.isLt hl_le_N⟩ := by
    refine Finset.sum_bij
      (fun (x : Fin N) (hx : x ∈ Finset.univ.filter fun z : Fin N ↦ z.val < l) ↦
        (⟨x.val, (Finset.mem_filter.mp hx).2⟩ : Fin l))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ hab ↦ Fin.ext (congrArg (Fin.val : Fin l → ℕ) hab))
      (fun i _ ↦ ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt hl_le_N⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_e, hsum_pref]
  exact Finset.sum_le_sum fun i _ ↦ hanti (Fin.mk_le_mk.mpr (hval_le i))

/-- Any extreme point `lam` of `liftPolytope pX ε` has at most one coordinate strictly between `0`
and `Real.exp ε`. -/
private lemma extremePoint_liftPolytope_unique_nonextremal {N : ℕ} {pX : Fin N → ℝ}
    (hpX : IsFullSupportOrderedPrior pX) {ε : ℝ} {lam : Fin N → ℝ}
    (hlam : lam ∈ Set.extremePoints ℝ (liftPolytope pX ε)) :
    ∀ j₁ j₂ : Fin N,
      0 < lam j₁ → lam j₁ < Real.exp ε →
      0 < lam j₂ → lam j₂ < Real.exp ε → j₁ = j₂ := by
  intro j₁ j₂ hj₁_lo hj₁_hi hj₂_lo hj₂_hi
  by_contra hne
  obtain ⟨hbox, hsum⟩ := (mem_liftPolytope_iff_linear hpX.isProbDist).mp (extremePoints_subset hlam)
  have hp1 : 0 < pX j₁ := hpX.pos j₁
  have hp2 : 0 < pX j₂ := hpX.pos j₂
  let δ1 : ℝ := min (lam j₁) (Real.exp ε - lam j₁) * pX j₁
  let δ2 : ℝ := min (lam j₂) (Real.exp ε - lam j₂) * pX j₂
  let δ : ℝ := min δ1 δ2 / 2
  have hδ1_pos : 0 < δ1 := mul_pos (lt_min hj₁_lo (sub_pos.mpr hj₁_hi)) hp1
  have hδ2_pos : 0 < δ2 := mul_pos (lt_min hj₂_lo (sub_pos.mpr hj₂_hi)) hp2
  have hδ_pos : 0 < δ := half_pos (lt_min hδ1_pos hδ2_pos)
  have hδ_lt1 : δ / pX j₁ < min (lam j₁) (Real.exp ε - lam j₁) := by
    rw [div_lt_iff₀ hp1]
    exact lt_of_lt_of_le (half_lt_self (lt_min hδ1_pos hδ2_pos)) (min_le_left _ _)
  have hδ_lt2 : δ / pX j₂ < min (lam j₂) (Real.exp ε - lam j₂) := by
    rw [div_lt_iff₀ hp2]
    exact lt_of_lt_of_le (half_lt_self (lt_min hδ1_pos hδ2_pos)) (min_le_right _ _)
  let d : Fin N → ℝ := fun i ↦ if i = j₁ then δ / pX j₁ else if i = j₂ then -(δ / pX j₂) else 0
  have hd_sum : ∑ i : Fin N, d i * pX i = 0 := by
    have hterm (i : Fin N) :
        d i * pX i = (if i = j₁ then δ else 0) + (if i = j₂ then -δ else 0) := by
      dsimp only [d]
      by_cases h1 : i = j₁
      · simp [h1, hne, div_mul_cancel₀ _ hp1.ne']
      · by_cases h2 : i = j₂
        · simp [h2, Ne.symm hne, div_mul_cancel₀ _ hp2.ne']
        · simp [h1, h2]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp
  have hu_mem : lam + d ∈ liftPolytope pX ε := by
    rw [mem_liftPolytope_iff_linear hpX.isProbDist]
    refine ⟨fun i ↦ ?_, ?_⟩
    · simp only [Pi.add_apply, d]
      by_cases h1 : i = j₁
      · simp only [h1, ↓reduceIte]
        have h1' := lt_of_lt_of_le hδ_lt1 (min_le_left _ _)
        have h2' := lt_of_lt_of_le hδ_lt1 (min_le_right _ _)
        exact ⟨by linarith [(hbox j₁).1, div_pos hδ_pos hp1], by linarith⟩
      · simp only [h1, ↓reduceIte]
        by_cases h2 : i = j₂
        · simp only [h2, ↓reduceIte]
          have h1' := lt_of_lt_of_le hδ_lt2 (min_le_left _ _)
          have h2' := lt_of_lt_of_le hδ_lt2 (min_le_right _ _)
          exact ⟨by linarith, by linarith [(hbox j₂).2, div_pos hδ_pos hp2]⟩
        · simp only [h2, ↓reduceIte, add_zero]
          exact hbox i
    · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hsum, hd_sum, add_zero]
  have hv_mem : lam - d ∈ liftPolytope pX ε := by
    rw [mem_liftPolytope_iff_linear hpX.isProbDist]
    refine ⟨fun i ↦ ?_, ?_⟩
    · simp only [Pi.sub_apply, d]
      by_cases h1 : i = j₁
      · simp only [h1, ↓reduceIte]
        have h1' := lt_of_lt_of_le hδ_lt1 (min_le_left _ _)
        have h2' := lt_of_lt_of_le hδ_lt1 (min_le_right _ _)
        exact ⟨by linarith, by linarith [(hbox j₁).2, div_pos hδ_pos hp1]⟩
      · simp only [h1, ↓reduceIte]
        by_cases h2 : i = j₂
        · simp only [h2, ↓reduceIte]
          have h1' := lt_of_lt_of_le hδ_lt2 (min_le_left _ _)
          have h2' := lt_of_lt_of_le hδ_lt2 (min_le_right _ _)
          exact ⟨by linarith [(hbox j₂).1, div_pos hδ_pos hp2], by linarith⟩
        · simp only [h2, ↓reduceIte, sub_zero]
          exact hbox i
    · simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hsum, hd_sum, sub_zero]
  have hcomb : (1 / 2 : ℝ) • (lam + d) + (1 / 2 : ℝ) • (lam - d) = lam := by
    ext i; simp; ring
  have huv_eq : lam + d = lam :=
    hlam.2 hu_mem hv_mem ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hcomb⟩
  have hd_j1 : (lam + d) j₁ = lam j₁ := congrFun huv_eq j₁
  simp only [Pi.add_apply, d, ↓reduceIte] at hd_j1
  have : δ / pX j₁ = 0 := by linarith
  exact (div_pos hδ_pos hp1).ne' this

/-- Any point `lam ∈ liftPolytope pX ε` whose entries all lie in `{0, Real.exp ε}` except at most
one index `j` is an extreme point of `liftPolytope pX ε`. -/
private lemma mem_extremePoints_liftPolytope_of_at_most_one_interior {N : ℕ} {pX : Fin N → ℝ}
    (hpX : IsFullSupportOrderedPrior pX) {ε : ℝ} {lam : Fin N → ℝ}
    (hlam : lam ∈ liftPolytope pX ε) (j : Fin N)
    (hext_other : ∀ i : Fin N, i ≠ j → lam i = 0 ∨ lam i = Real.exp ε) :
    lam ∈ Set.extremePoints ℝ (liftPolytope pX ε) := by
  rw [mem_extremePoints_iff_left]
  refine ⟨hlam, fun u hu v hv ⟨a, b, ha, hb, hab, huv⟩ ↦ ?_⟩
  obtain ⟨hubox, husum⟩ := (mem_liftPolytope_iff_linear hpX.isProbDist).mp hu
  obtain ⟨hvbox, _⟩ := (mem_liftPolytope_iff_linear hpX.isProbDist).mp hv
  have hcomb (i : Fin N) : a * u i + b * v i = lam i := by
    have h := congrFun huv i
    simpa [Pi.smul_apply, Pi.add_apply, smul_eq_mul] using h
  have heq_other : ∀ i : Fin N, i ≠ j → u i = lam i := by
    intro i hij
    rcases hext_other i hij with h0 | hhi
    · have hc := hcomb i; rw [h0] at hc
      have ha0 : a * u i = 0 :=
        le_antisymm (by linarith [mul_nonneg hb.le (hvbox i).1]) (mul_nonneg ha.le (hubox i).1)
      rw [h0]
      exact (mul_eq_zero.mp ha0).resolve_left ha.ne'
    · have hc := hcomb i; rw [hhi] at hc
      have hdiff_sum : a * (Real.exp ε - u i) + b * (Real.exp ε - v i) = 0 := by
        calc
          a * (Real.exp ε - u i) + b * (Real.exp ε - v i)
              = (a + b) * Real.exp ε - (a * u i + b * v i) := by ring
          _ = 1 * Real.exp ε - Real.exp ε := by rw [hab, hc]
          _ = 0 := by ring
      have ha0 : a * (Real.exp ε - u i) = 0 :=
        le_antisymm
          (by linarith [mul_nonneg hb.le (sub_nonneg.mpr (hvbox i).2)])
          (mul_nonneg ha.le (sub_nonneg.mpr (hubox i).2))
      have hdiff0 : Real.exp ε - u i = 0 := (mul_eq_zero.mp ha0).resolve_left ha.ne'
      rw [hhi]
      linarith
  have heq_j : u j = lam j := by
    have hdiff : ∑ i : Fin N, (u i - lam i) * pX i = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, husum,
        ((mem_liftPolytope_iff_linear hpX.isProbDist).mp hlam).2, sub_self]
    have hsingle : (u j - lam j) * pX j = 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)] at hdiff
      have hrest : ∑ i ∈ Finset.univ.erase j, (u i - lam i) * pX i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [heq_other i (Finset.ne_of_mem_erase hi), sub_self, zero_mul]
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsingle).resolve_right (hpX.pos j).ne')
  ext i
  by_cases hij : i = j
  · exact hij ▸ heq_j
  · exact heq_other i hij

/-- Candidate vertex generated by Algorithm 1 (`alg:vertexenumeration`) from a support subset
`J : Finset (Fin N)` and distinguished index `j ∈ J`. -/
noncomputable def liftVertexOfSubset {N : ℕ} (pX : Fin N → ℝ) (ε : ℝ)
    (J : Finset (Fin N)) (j : Fin N) : Fin N → ℝ :=
  fun i ↦
    if i = j then (1 - Real.exp ε * ∑ m ∈ J.erase j, pX m) / pX j
    else if i ∈ J then Real.exp ε
    else 0

/-- Evaluation lemma for `liftVertexOfSubset`. -/
@[simp, grind =]
lemma liftVertexOfSubset_apply {N : ℕ} (pX : Fin N → ℝ) (ε : ℝ)
    (J : Finset (Fin N)) (j i : Fin N) :
    liftVertexOfSubset pX ε J j i =
      if i = j then (1 - Real.exp ε * ∑ m ∈ J.erase j, pX m) / pX j
      else if i ∈ J then Real.exp ε
      else 0 := by
  unfold liftVertexOfSubset; rfl

/-- Finite vertex set $\mathbf{V}^*(k, P_X)$ computed by Algorithm 1 (`alg:vertexenumeration`)
across privacy levels $l \in \{1, \dots, k\}$ and subsets $J \subseteq \text{Fin } N$ of size
$N - l + 1$. -/
noncomputable def enumLiftVertices {N : ℕ} (pX : Fin N → ℝ) (k : ℕ) (ε : ℝ) :
    Finset (Fin N → ℝ) :=
  (Finset.Icc 1 k).biUnion fun l ↦
    (Finset.univ.powersetCard (N - l + 1)).biUnion fun J ↦
      if Real.exp (-ε) ≤ ∑ m ∈ J, pX m then
        (J.filter fun j ↦ Real.exp ε * ∑ m ∈ J.erase j, pX m ≤ 1).image
          (liftVertexOfSubset pX ε J)
      else ∅

/-- Soundness of Algorithm 1: every vector in `enumLiftVertices pX k ε` is an extreme point of
`liftPolytope pX ε`. -/
theorem enumLiftVertices_subset_extremePoints {N : ℕ} {pX : Fin N → ℝ}
    (hpX : IsFullSupportOrderedPrior pX) (k : ℕ) (ε : ℝ) :
    (enumLiftVertices pX k ε : Set (Fin N → ℝ)) ⊆ Set.extremePoints ℝ (liftPolytope pX ε) := by
  intro lam hlam
  rw [Finset.mem_coe, enumLiftVertices, Finset.mem_biUnion] at hlam
  obtain ⟨l, _, hlam⟩ := hlam
  rw [Finset.mem_biUnion] at hlam
  obtain ⟨J, _, hlam⟩ := hlam
  split_ifs at hlam with hmass
  swap
  · exact False.elim (Finset.notMem_empty _ hlam)
  rw [Finset.mem_image] at hlam
  obtain ⟨j, hj_filt, rfl⟩ := hlam
  obtain ⟨hjJ, hj_le1⟩ := Finset.mem_filter.mp hj_filt
  have hpj_pos : 0 < pX j := hpX.pos j
  have hexp_pos : 0 < Real.exp ε := Real.exp_pos ε
  have hmem : liftVertexOfSubset pX ε J j ∈ liftPolytope pX ε := by
    rw [mem_liftPolytope_iff_linear hpX.isProbDist]
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [liftVertexOfSubset_apply]
      split_ifs with hij hiJ
      · subst hij
        refine ⟨div_nonneg (sub_nonneg.mpr hj_le1) hpj_pos.le, ?_⟩
        rw [div_le_iff₀ hpj_pos]
        have hJ_split : ∑ m ∈ J, pX m = pX i + ∑ m ∈ J.erase i, pX m :=
          (Finset.add_sum_erase J pX hjJ).symm
        have h1_le : 1 ≤ Real.exp ε * pX i + Real.exp ε * ∑ m ∈ J.erase i, pX m := by
          calc
            (1 : ℝ) = Real.exp ε * Real.exp (-ε) := by rw [← Real.exp_add]; simp
            _ ≤ Real.exp ε * ∑ m ∈ J, pX m := mul_le_mul_of_nonneg_left hmass hexp_pos.le
            _ = Real.exp ε * pX i + Real.exp ε * ∑ m ∈ J.erase i, pX m := by
                  rw [hJ_split, mul_add]
        linarith
      · exact ⟨hexp_pos.le, le_rfl⟩
      · exact ⟨le_rfl, hexp_pos.le⟩
    · have hterm (i : Fin N) :
          liftVertexOfSubset pX ε J j i * pX i =
            (if i = j then 1 - Real.exp ε * ∑ m ∈ J.erase j, pX m else 0) +
              (if i ∈ J.erase j then Real.exp ε * pX i else 0) := by
        rw [liftVertexOfSubset_apply]
        by_cases hij : i = j
        · subst hij
          simp [div_mul_cancel₀ _ hpj_pos.ne']
        · by_cases hiJ : i ∈ J
          · have hi_er : i ∈ J.erase j := Finset.mem_erase.mpr ⟨hij, hiJ⟩
            simp [hij, hiJ, hi_er]
          · have hi_er : i ∉ J.erase j := fun h ↦ hiJ (Finset.mem_of_mem_erase h)
            simp [hij, hiJ, hi_er]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun i : Fin N ↦ i ∈ J.erase j) = J.erase j := by
        ext i; simp
      rw [hfilt, ← Finset.mul_sum]
      simp
  refine mem_extremePoints_liftPolytope_of_at_most_one_interior hpX hmem j fun i hij ↦ ?_
  rw [liftVertexOfSubset_apply]
  simp only [hij, ↓reduceIte]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- **Algorithm 1 (`alg:vertexenumeration`)**: for `1 ≤ N`, `ε` in privacy region `k ∈ [N - 1]`,
and a full-support ordered prior `pX`, `enumLiftVertices pX k ε` enumerates the exact set of
extreme points $\mathbf{V}^*(k, P_X)$ of `liftPolytope pX ε`. -/
theorem mem_extremePoints_liftPolytope_iff_mem_enumLiftVertices {N k : ℕ} (hN : 1 ≤ N)
    {pX : Fin N → ℝ} (hpX : IsFullSupportOrderedPrior pX) {ε : ℝ}
    (hreg : InPrivacyRegion pX k ε) (lam : Fin N → ℝ) :
    lam ∈ Set.extremePoints ℝ (liftPolytope pX ε) ↔ lam ∈ enumLiftVertices pX k ε := by
  refine ⟨fun hlam ↦ ?_, fun hmem ↦ enumLiftVertices_subset_extremePoints hpX k ε hmem⟩
  obtain ⟨hk1, hkN, _, hε_hi⟩ := inPrivacyRegion_iff.mp hreg
  obtain ⟨hbox, hsum, hsupp_mass⟩ := mem_liftPolytope_iff.mp (extremePoints_subset hlam)
  let S : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ 0 < lam i
  have hS_card_ge : N - k + 1 ≤ S.card := by
    by_contra hlt
    push Not at hlt
    have hle : S.card ≤ N - k := by omega
    have hmass_le : ∑ i ∈ S, pX i ≤ ∑ i : Fin N with i.val < N - k, pX i := by
      refine (sum_subset_le_prefix_local hpX.antitone S).trans ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) (fun i _ _ ↦ (hpX.pos i).le)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega
    have hlt_exp : ∑ i : Fin N with i.val < N - k, pX i < Real.exp (-ε) := by
      have hexp : Real.exp (-privacyThreshold pX k) < Real.exp (-ε) :=
        Real.exp_lt_exp.mpr (neg_lt_neg hε_hi)
      rwa [exp_neg_privacyThreshold hpX (by omega : k < N)] at hexp
    linarith
  have hS_le_N : S.card ≤ N := (Finset.card_le_univ S).trans_eq (Fintype.card_fin N)
  have hunique := extremePoint_liftPolytope_unique_nonextremal hpX hlam
  by_cases hex_int : ∃ j ∈ S, lam j < Real.exp ε
  · obtain ⟨j, hjS, hj_hi⟩ := hex_int
    have hj_pos : 0 < lam j := (Finset.mem_filter.mp hjS).2
    let l : ℕ := N + 1 - S.card
    have hl_mem : l ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hS_size : S.card = N - l + 1 := by omega
    have hother_eq : ∀ i ∈ S.erase j, lam i = Real.exp ε := by
      intro i hi
      obtain ⟨hij, hiS⟩ := Finset.mem_erase.mp hi
      have hi_pos : 0 < lam i := (Finset.mem_filter.mp hiS).2
      by_contra hne_exp
      have hi_lt : lam i < Real.exp ε := lt_of_le_of_ne (hbox i).2 hne_exp
      exact hij (hunique i j hi_pos hi_lt hj_pos hj_hi)
    have hrem : Real.exp ε * ∑ m ∈ S.erase j, pX m = 1 - lam j * pX j := by
      have hsum_S : ∑ i ∈ S, lam i * pX i = 1 := by
        rw [← hsum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N ↦ 0 < lam i)]
        have hz : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ¬ 0 < lam i), lam i * pX i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have h0 : lam i = 0 :=
              le_antisymm (not_lt.mp (Finset.mem_filter.mp hi).2) (hbox i).1
            simp [h0]
        rw [hz, add_zero]
      rw [← Finset.add_sum_erase S (fun i ↦ lam i * pX i) hjS] at hsum_S
      have hsum_er : ∑ m ∈ S.erase j, lam m * pX m = Real.exp ε * ∑ m ∈ S.erase j, pX m := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m hm ↦ by rw [hother_eq m hm]
      linarith
    have hj_cond : Real.exp ε * ∑ m ∈ S.erase j, pX m ≤ 1 := by
      linarith [mul_pos hj_pos (hpX.pos j)]
    have hlam_eq : liftVertexOfSubset pX ε S j = lam := by
      ext i
      rw [liftVertexOfSubset_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, hrem, sub_sub_cancel]
        exact mul_div_cancel_right₀ _ (hpX.pos i).ne'
      · simp only [hij, ↓reduceIte]
        by_cases hiS : i ∈ S
        · simp only [hiS, ↓reduceIte]
          exact (hother_eq i (Finset.mem_erase.mpr ⟨hij, hiS⟩)).symm
        · simp only [hiS, ↓reduceIte]
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hiS
          exact (le_antisymm hiS (hbox i).1).symm
    rw [enumLiftVertices, Finset.mem_biUnion]
    refine ⟨l, hl_mem, Finset.mem_biUnion.mpr ⟨S, ?_, ?_⟩⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS_size⟩
    · have hsupp_S : Real.exp (-ε) ≤ ∑ m ∈ S, pX m := hsupp_mass
      simp only [hsupp_S, ↓reduceIte, Finset.mem_image, Finset.mem_filter]
      exact ⟨j, ⟨hjS, hj_cond⟩, hlam_eq⟩
  · push Not at hex_int
    have hS_ext : ∀ i ∈ S, lam i = Real.exp ε := fun i hi ↦
      le_antisymm (hbox i).2 (hex_int i hi)
    have hS_mass : Real.exp ε * ∑ i ∈ S, pX i = 1 := by
      rw [← hsum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N ↦ 0 < lam i)]
      have hz : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ¬ 0 < lam i), lam i * pX i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have h0 : lam i = 0 :=
            le_antisymm (not_lt.mp (Finset.mem_filter.mp hi).2) (hbox i).1
          simp [h0]
      rw [hz, add_zero, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hS_ext i hi]
    by_cases hS_full : S.card = N
    · have hS_eq : S = Finset.univ :=
        Finset.eq_univ_of_card S (hS_full.trans (Fintype.card_fin N).symm)
      rw [hS_eq, hpX.isProbDist.sum_eq_one, mul_one] at hS_mass
      let j0 : Fin N := ⟨0, by omega⟩
      have hj0_S : j0 ∈ S := hS_eq ▸ Finset.mem_univ j0
      have hS_er : Real.exp ε * ∑ m ∈ S.erase j0, pX m ≤ 1 := by
        rw [hS_mass, one_mul]
        calc
          ∑ m ∈ S.erase j0, pX m ≤ ∑ m : Fin N, pX m :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun _ _ ↦ Finset.mem_univ _)
              (fun m _ _ ↦ hpX.isProbDist.nonneg m)
          _ = 1 := hpX.isProbDist.sum_eq_one
      have hlam_eq : liftVertexOfSubset pX ε S j0 = lam := by
        ext i
        rw [liftVertexOfSubset_apply]
        by_cases hij : i = j0
        · rw [hij]
          have hsum_er : ∑ m ∈ S.erase j0, pX m = 1 - pX j0 := by
            have hadd : pX j0 + ∑ m ∈ S.erase j0, pX m = ∑ m ∈ S, pX m :=
              Finset.add_sum_erase S pX hj0_S
            have htot : ∑ m ∈ S, pX m = 1 := by rw [hS_eq]; exact hpX.isProbDist.sum_eq_one
            linarith
          simp only [↓reduceIte, hS_mass, one_mul, hsum_er, sub_sub_cancel]
          rw [div_self (hpX.pos j0).ne', hS_ext j0 hj0_S, hS_mass]
        · have hiS : i ∈ S := hS_eq ▸ Finset.mem_univ i
          simp only [hij, ↓reduceIte, hiS, (hS_ext i hiS).symm]
      rw [enumLiftVertices, Finset.mem_biUnion]
      refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk1⟩, Finset.mem_biUnion.mpr ⟨S, ?_, ?_⟩⟩
      · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, by omega⟩
      · have hsupp_S : Real.exp (-ε) ≤ ∑ m ∈ S, pX m := hsupp_mass
        simp only [hsupp_S, ↓reduceIte, Finset.mem_image, Finset.mem_filter]
        exact ⟨j0, ⟨hj0_S, hS_er⟩, hlam_eq⟩
    · have hex_out : ∃ j : Fin N, j ∉ S := by
        by_contra hall
        push Not at hall
        have : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        exact hS_full (this ▸ Fintype.card_fin N)
      obtain ⟨j, hjS⟩ := hex_out
      let J : Finset (Fin N) := insert j S
      have hJ_er : J.erase j = S := Finset.erase_insert hjS
      have hJ_card : J.card = S.card + 1 := Finset.card_insert_of_notMem hjS
      let l : ℕ := N + 1 - J.card
      have hl_mem : l ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hJ_size : J.card = N - l + 1 := by omega
      have hJ_mass : Real.exp (-ε) ≤ ∑ m ∈ J, pX m := by
        calc
          Real.exp (-ε) ≤ ∑ m ∈ S, pX m := hsupp_mass
          _ ≤ ∑ m ∈ J, pX m :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert j S)
                  (fun m _ _ ↦ hpX.isProbDist.nonneg m)
      have hj_cond : Real.exp ε * ∑ m ∈ J.erase j, pX m ≤ 1 := by
        rw [hJ_er]; exact hS_mass.le
      have hlam_eq : liftVertexOfSubset pX ε J j = lam := by
        ext i
        rw [liftVertexOfSubset_apply, hJ_er]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, hS_mass, sub_self, zero_div]
          have h0 : lam i ≤ 0 := by
            simpa [S] using hjS
          exact (le_antisymm h0 (hbox i).1).symm
        · simp only [hij, ↓reduceIte, J, Finset.mem_insert, false_or]
          by_cases hiS : i ∈ S
          · simp only [hiS, ↓reduceIte]
            exact (hS_ext i hiS).symm
          · simp only [hiS, ↓reduceIte]
            have h0 : lam i ≤ 0 := by simpa [S] using hiS
            exact (le_antisymm h0 (hbox i).1).symm
      rw [enumLiftVertices, Finset.mem_biUnion]
      refine ⟨l, hl_mem, Finset.mem_biUnion.mpr ⟨J, ?_, ?_⟩⟩
      · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J, hJ_size⟩
      · simp only [hJ_mass, ↓reduceIte, Finset.mem_image, Finset.mem_filter]
        exact ⟨j, ⟨Finset.mem_insert_self j S, hj_cond⟩, hlam_eq⟩

end LiftPolytope

section LinearProgramEquivalence

/-- Feasibility predicate for output weights `w : (Fin N → ℝ) → ℝ` on the enumerated extremal
lift vertices `enumLiftVertices pX k ε` in Theorem 5 (`thrm:LP`):
$w(\bm{\lambda}^*) \ge 0$, $\sum_{\bm{\lambda}^*} w(\bm{\lambda}^*) = 1$, and
$\sum_{\bm{\lambda}^*} w(\bm{\lambda}^*) \lambda^*_i = 1$ for every $i \in \text{Fin } N$. -/
noncomputable def IsLPFeasibleWeights {N : ℕ} (pX : Fin N → ℝ) (k : ℕ) (ε : ℝ)
    (w : (Fin N → ℝ) → ℝ) : Prop :=
  (∀ v ∈ enumLiftVertices pX k ε, 0 ≤ w v) ∧
    (∑ v ∈ enumLiftVertices pX k ε, w v = 1) ∧
    (∀ i : Fin N, ∑ v ∈ enumLiftVertices pX k ε, w v * v i = 1)

/-- Linear-program objective $\sum_{\bm{\lambda}^* \in \mathbf{V}^*(k, P_X)}
P_Y(\bm{\lambda}^*) \mu(\bm{\lambda}^*)$ in Theorem 5 (`thrm:LP`). -/
noncomputable def lpObjective {N : ℕ} (pX : Fin N → ℝ) (k : ℕ) (ε : ℝ)
    (μ : (Fin N → ℝ) → ℝ) (w : (Fin N → ℝ) → ℝ) : ℝ :=
  ∑ v ∈ enumLiftVertices pX k ε, w v * μ v

/-- General soundness of the lift-polytope linear program (not requiring permutation symmetry of
`μ`): every feasible weight vector `w` over $\mathbf{V}^*(k, P_X)$ induces a mechanism
$P \in \mathcal{M}_N(\varepsilon)$ with `lpObjective pX k ε μ w ≤ subconvexUtility μ P`. -/
theorem exists_mem_feasibleMechanismsN_ge_lpObjective_of_isSublinear {N k : ℕ} {pX : Fin N → ℝ}
    (hpX : IsFullSupportOrderedPrior pX) {ε : ℝ} (hreg : InPrivacyRegion pX k ε)
    (μ : (Fin N → ℝ) → ℝ) (hμ : IsSublinear μ)
    {w : (Fin N → ℝ) → ℝ} (hw : IsLPFeasibleWeights pX k ε w) :
    ∃ P ∈ feasibleMechanismsN N pX ε, lpObjective pX k ε μ w ≤ subconvexUtility μ P := by
  obtain ⟨hk1, _, hε_lo, _⟩ := inPrivacyRegion_iff.mp hreg
  have hε0 : 0 ≤ ε := (privacyThreshold_nonneg hpX (by omega)).trans hε_lo
  obtain ⟨hw_nn, _, hw_row1⟩ := hw
  let V : Finset (Fin N → ℝ) := enumLiftVertices pX k ε
  let e : V ≃ Fin V.card := V.equivFin
  let Q : Fin N → Fin V.card → ℝ := fun i m ↦ w (e.symm m).1 * (e.symm m).1 i
  have hv_mem_poly (v : V) : v.1 ∈ liftPolytope pX ε :=
    extremePoints_subset (enumLiftVertices_subset_extremePoints hpX k ε v.2)
  have hQK : IsDiscreteMarkovKernel Q := by
    rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun i m ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨hbox, _, _⟩ := mem_liftPolytope_iff.mp (hv_mem_poly (e.symm m))
      exact mul_nonneg (hw_nn _ (e.symm m).2) (hbox i).1
    · dsimp only [Q]
      rw [Equiv.sum_comp e.symm (fun v : V ↦ w v.1 * v.1 i),
        Finset.sum_coe_sort V (fun v ↦ w v * v i)]
      exact hw_row1 i
  have hQPML : IsEpsPML pX Q ε := by
    rw [isEpsPML_iff_linear hpX.isProbDist.nonneg hQK.nonneg hε0]
    intro i _ m
    obtain ⟨hbox, hsum_v, _⟩ := mem_liftPolytope_iff.mp (hv_mem_poly (e.symm m))
    have hmarg : outputMarginal pX Q m = w (e.symm m).1 := by
      simp only [outputMarginal_apply, Q]
      have hfact :
          (∑ i' : Fin N, pX i' * (w (e.symm m).1 * (e.symm m).1 i')) =
            w (e.symm m).1 * ∑ i' : Fin N, (e.symm m).1 i' * pX i' := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i' _ ↦ by ring
      rw [hfact, hsum_v, mul_one]
    rw [hmarg]
    dsimp only [Q]
    calc
      w (e.symm m).1 * (e.symm m).1 i
          ≤ w (e.symm m).1 * Real.exp ε :=
            mul_le_mul_of_nonneg_left (hbox i).2 (hw_nn _ (e.symm m).2)
      _ = Real.exp ε * w (e.symm m).1 := mul_comm _ _
  have hQ_feas : Q ∈ feasibleMechanismsNM N V.card pX ε :=
    mem_feasibleMechanismsNM_iff.mpr ⟨hQK, hQPML⟩
  have hQ_util : subconvexUtility μ Q = lpObjective pX k ε μ w := by
    simp only [subconvexUtility_apply, lpObjective]
    rw [Equiv.sum_comp e.symm (fun v : V ↦ μ (fun i : Fin N ↦ w v.1 * v.1 i)),
      Finset.sum_coe_sort V (fun v ↦ μ (fun i : Fin N ↦ w v * v i))]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    obtain ⟨hbox, _, _⟩ := mem_liftPolytope_iff.mp (hv_mem_poly ⟨v, hv⟩)
    have hcol : (fun i : Fin N ↦ w v * v i) = w v • v := rfl
    rw [hcol, hμ.smul (hw_nn v hv) (fun i ↦ (hbox i).1)]
  obtain ⟨P, hP_feas, hle⟩ := exists_mem_feasibleMechanismsN_ge hpX.isProbDist hε0 hQ_feas μ hμ
  exact ⟨P, hP_feas, hQ_util.symm.trans_le hle⟩

/-- **Theorem 5 (`thrm:LP`, soundness)**: every feasible weight vector `w` of the linear program
over $\mathbf{V}^*(k, P_X)$ induces a mechanism $P \in \mathcal{M}_N(\varepsilon)$ (and hence every
column-equivalent $P' \in [P]$) with `lpObjective pX k ε μ w ≤ subconvexUtility μ P'`. -/
theorem exists_mem_feasibleMechanismsN_ge_lpObjective {N k : ℕ} {pX : Fin N → ℝ}
    (hpX : IsFullSupportOrderedPrior pX) {ε : ℝ} (hreg : InPrivacyRegion pX k ε)
    (μ : (Fin N → ℝ) → ℝ) (hμ : IsSublinear μ)
    {w : (Fin N → ℝ) → ℝ} (hw : IsLPFeasibleWeights pX k ε w) :
    ∃ P ∈ feasibleMechanismsN N pX ε,
      ∀ P' : Fin N → Fin N → ℝ, AreColumnEquiv P P' →
        lpObjective pX k ε μ w ≤ subconvexUtility μ P' := by
  obtain ⟨P, hP, hle⟩ := exists_mem_feasibleMechanismsN_ge_lpObjective_of_isSublinear
    hpX hreg μ hμ hw
  refine ⟨P, hP, fun P' hPP' ↦ ?_⟩
  exact hle.trans_eq (subconvexUtility_eq_of_areColumnEquiv μ hPP').symm

/-- **Theorem 5 (`thrm:LP`, completeness)**: for `1 ≤ N`, `ε` in privacy region `k ∈ [N - 1]`,
a full-support ordered prior `pX`, and a sub-linear column functional `μ`, every feasible
mechanism `P ∈ feasibleMechanismsN N pX ε` is dominated in utility by a feasible weight vector `w`
of the linear program over $\mathbf{V}^*(k, P_X)$. -/
theorem exists_lpWeights_ge_subconvexUtility_of_isSublinear {N k : ℕ} (hN : 1 ≤ N)
    {pX : Fin N → ℝ} (hpX : IsFullSupportOrderedPrior pX) {ε : ℝ} (hreg : InPrivacyRegion pX k ε)
    {P : Fin N → Fin N → ℝ} (hP : P ∈ feasibleMechanismsN N pX ε)
    (μ : (Fin N → ℝ) → ℝ) (hμ : IsSublinear μ) :
    ∃ w : (Fin N → ℝ) → ℝ,
      IsLPFeasibleWeights pX k ε w ∧ subconvexUtility μ P ≤ lpObjective pX k ε μ w := by
  obtain ⟨hk1, _, hε_lo, _⟩ := inPrivacyRegion_iff.mp hreg
  have hε0 : 0 ≤ ε := (privacyThreshold_nonneg hpX (by omega)).trans hε_lo
  obtain ⟨hPK, hPPML⟩ := mem_feasibleMechanismsN_iff.mp hP
  have hlin := (isEpsPML_iff_linear hpX.isProbDist.nonneg hPK.nonneg hε0).mp hPPML
  let V : Finset (Fin N → ℝ) := enumLiftVertices pX k ε
  have hV_hull : convexHull ℝ (V : Set (Fin N → ℝ)) = liftPolytope pX ε := by
    have hV_ext : (V : Set (Fin N → ℝ)) = Set.extremePoints ℝ (liftPolytope pX ε) := by
      ext lam
      exact (mem_extremePoints_liftPolytope_iff_mem_enumLiftVertices hN hpX hreg lam).symm
    rw [hV_ext]
    exact (isPolytope_liftPolytope hpX.isProbDist hε0).convexHull_extremePoints.symm
  let PosP : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ 0 < outputMarginal pX P j
  have hcol_repr : ∀ j : Fin N, ∃ α : (Fin N → ℝ) → ℝ,
      j ∈ PosP →
        (∀ v ∈ V, 0 ≤ α v) ∧ (∑ v ∈ V, α v = 1) ∧
          (∑ v ∈ V, α v • v = fun i : Fin N ↦ P i j / outputMarginal pX P j) := by
    intro j
    by_cases hj : j ∈ PosP
    · have hj_pos : 0 < outputMarginal pX P j := (Finset.mem_filter.mp hj).2
      let lam : Fin N → ℝ := fun i : Fin N ↦ P i j / outputMarginal pX P j
      have hlam_mem : lam ∈ liftPolytope pX ε := by
        rw [mem_liftPolytope_iff_linear hpX.isProbDist]
        refine ⟨fun i ↦ ?_, ?_⟩
        · refine ⟨div_nonneg (hPK.nonneg i j) hj_pos.le, ?_⟩
          rw [div_le_iff₀ hj_pos]
          simpa [mul_comm] using hlin i (hpX.pos i) j
        · have hsum_num : ∑ i : Fin N, P i j * pX i = outputMarginal pX P j := by
            rw [outputMarginal_apply]
            exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
          simp only [lam, div_mul_eq_mul_div, ← Finset.sum_div, hsum_num]
          exact div_self hj_pos.ne'
      rw [← hV_hull, Finset.mem_convexHull] at hlam_mem
      obtain ⟨α, hα_nn, hα_sum, hα_cm⟩ := hlam_mem
      refine ⟨α, fun _ ↦ ⟨hα_nn, hα_sum, ?_⟩⟩
      simp only [Finset.centerMass, hα_sum, inv_one, one_smul, id_eq] at hα_cm
      exact hα_cm
    · exact ⟨fun _ ↦ 0, fun hj' ↦ False.elim (hj hj')⟩
  choose α hα_spec using hcol_repr
  have hα_nn (j : Fin N) (hj : j ∈ PosP) : ∀ v ∈ V, 0 ≤ α j v := (hα_spec j hj).1
  have hα_sum (j : Fin N) (hj : j ∈ PosP) : ∑ v ∈ V, α j v = 1 := (hα_spec j hj).2.1
  have hα_eq (j : Fin N) (hj : j ∈ PosP) :
      ∑ v ∈ V, α j v • v = fun i : Fin N ↦ P i j / outputMarginal pX P j := (hα_spec j hj).2.2
  let w : (Fin N → ℝ) → ℝ := fun v ↦ ∑ j ∈ PosP, outputMarginal pX P j * α j v
  have hmarg_pos_sum : ∑ j ∈ PosP, outputMarginal pX P j = 1 := by
    rw [← (isProbDist_outputMarginal hpX.isProbDist hPK).sum_eq_one,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin N ↦ 0 < outputMarginal pX P j)]
    have hz :
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬ 0 < outputMarginal pX P j),
          outputMarginal pX P j = 0 :=
      Finset.sum_eq_zero fun j hj ↦
        le_antisymm (not_lt.mp (Finset.mem_filter.mp hj).2)
          (outputMarginal_nonneg hpX.isProbDist.nonneg hPK.nonneg j)
    rw [hz, add_zero]
  refine ⟨w, ⟨fun v hv ↦ ?_, ?_, fun i ↦ ?_⟩, ?_⟩
  · exact Finset.sum_nonneg fun j hj ↦
      mul_nonneg (Finset.mem_filter.mp hj).2.le (hα_nn j hj v hv)
  · dsimp only [w]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have h1 : ∑ j ∈ PosP, outputMarginal pX P j * ∑ v ∈ V, α j v =
        ∑ j ∈ PosP, outputMarginal pX P j :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hα_sum j hj, mul_one]
    exact h1.trans hmarg_pos_sum
  · dsimp only [w]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hcol_i (j : Fin N) (hj : j ∈ PosP) :
        ∑ v ∈ V, outputMarginal pX P j * α j v * v i = P i j := by
      have hj_pos : 0 < outputMarginal pX P j := (Finset.mem_filter.mp hj).2
      have hvec := congrFun (hα_eq j hj) i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hvec
      calc
        ∑ v ∈ V, outputMarginal pX P j * α j v * v i
            = outputMarginal pX P j * ∑ v ∈ V, α j v * v i := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun v _ ↦ by ring
        _ = outputMarginal pX P j * (P i j / outputMarginal pX P j) := by rw [hvec]
        _ = P i j := mul_div_cancel₀ _ hj_pos.ne'
    calc
      ∑ j ∈ PosP, ∑ v ∈ V, outputMarginal pX P j * α j v * v i
          = ∑ j ∈ PosP, P i j := Finset.sum_congr rfl hcol_i
      _ = ∑ j : Fin N, P i j := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun j : Fin N ↦ 0 < outputMarginal pX P j)]
            have hz :
                ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬ 0 < outputMarginal pX P j), P i j = 0 :=
              Finset.sum_eq_zero fun j hj ↦ by
                have hm0 : outputMarginal pX P j = 0 :=
                  le_antisymm (not_lt.mp (Finset.mem_filter.mp hj).2)
                    (outputMarginal_nonneg hpX.isProbDist.nonneg hPK.nonneg j)
                rw [outputMarginal_apply] at hm0
                have hterm0 : pX i * P i j = 0 :=
                  le_antisymm ((Finset.single_le_sum (f := fun x ↦ pX x * P x j)
                    (fun x _ ↦ mul_nonneg (hpX.pos x).le (hPK.nonneg x j))
                    (Finset.mem_univ i)).trans_eq hm0)
                    (mul_nonneg (hpX.pos i).le (hPK.nonneg i j))
                exact (mul_eq_zero.mp hterm0).resolve_left (hpX.pos i).ne'
            rw [hz, add_zero]
      _ = 1 := hPK.sum_eq_one i
  · simp only [subconvexUtility_apply, lpObjective, w]
    have hsplit : ∑ j : Fin N, μ (fun i : Fin N ↦ P i j) =
        ∑ j ∈ PosP, μ (fun i : Fin N ↦ P i j) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin N ↦ 0 < outputMarginal pX P j)]
      have hz :
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬ 0 < outputMarginal pX P j),
            μ (fun i : Fin N ↦ P i j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hm0 : outputMarginal pX P j = 0 :=
            le_antisymm (not_lt.mp (Finset.mem_filter.mp hj).2)
              (outputMarginal_nonneg hpX.isProbDist.nonneg hPK.nonneg j)
          have hcol0 : (fun i : Fin N ↦ P i j) = 0 := by
            ext i
            rw [outputMarginal_apply] at hm0
            have hterm0 : pX i * P i j = 0 :=
              le_antisymm ((Finset.single_le_sum (f := fun x ↦ pX x * P x j)
                (fun x _ ↦ mul_nonneg (hpX.pos x).le (hPK.nonneg x j))
                (Finset.mem_univ i)).trans_eq hm0)
                (mul_nonneg (hpX.pos i).le (hPK.nonneg i j))
            exact (mul_eq_zero.mp hterm0).resolve_left (hpX.pos i).ne'
          rw [hcol0, hμ.map_zero]
      rw [hz, add_zero]
    rw [hsplit]
    have hj_bound (j : Fin N) (hj : j ∈ PosP) :
        μ (fun i : Fin N ↦ P i j) ≤
          ∑ v ∈ V, (outputMarginal pX P j * α j v) * μ v := by
      have hj_pos : 0 < outputMarginal pX P j := (Finset.mem_filter.mp hj).2
      have hcol_smul :
          (fun i : Fin N ↦ P i j) =
            outputMarginal pX P j • ∑ v ∈ V, α j v • v := by
        rw [hα_eq j hj]
        ext i
        simp only [Pi.smul_apply, smul_eq_mul]
        exact (mul_div_cancel₀ _ hj_pos.ne').symm
      have hv_nn (v : Fin N → ℝ) (hv : v ∈ V) : ∀ i : Fin N, 0 ≤ v i := fun i ↦
        ((mem_liftPolytope_iff_linear hpX.isProbDist).mp
          (extremePoints_subset (enumLiftVertices_subset_extremePoints hpX k ε hv))).1 i |>.1
      have hsum_nn : ∀ i : Fin N, 0 ≤ (∑ v ∈ V, α j v • v) i := by
        intro i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_nonneg fun v hv ↦ mul_nonneg (hα_nn j hj v hv) (hv_nn v hv i)
      rw [hcol_smul, hμ.smul hj_pos.le hsum_nn]
      have hconvex_comb : μ (∑ v ∈ V, α j v • v) ≤ ∑ v ∈ V, α j v * μ v := by
        simpa [Finset.centerMass, hα_sum j hj, smul_eq_mul] using
          hμ.convexOn_nonneg.map_centerMass_le
            (t := V) (w := α j) (p := id)
            (fun v hv ↦ hα_nn j hj v hv)
            (by rw [hα_sum j hj]; exact zero_lt_one)
            (fun v hv ↦ hv_nn v hv)
      calc
        outputMarginal pX P j * μ (∑ v ∈ V, α j v • v)
            ≤ outputMarginal pX P j * ∑ v ∈ V, α j v * μ v :=
              mul_le_mul_of_nonneg_left hconvex_comb hj_pos.le
        _ = ∑ v ∈ V, (outputMarginal pX P j * α j v) * μ v := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun v _ ↦ by ring
    calc
      ∑ j ∈ PosP, μ (fun i : Fin N ↦ P i j)
          ≤ ∑ j ∈ PosP, ∑ v ∈ V, (outputMarginal pX P j * α j v) * μ v :=
            Finset.sum_le_sum hj_bound
      _ = ∑ v ∈ V, (∑ j ∈ PosP, outputMarginal pX P j * α j v) * μ v := by
            rw [Finset.sum_comm]
            simp_rw [Finset.sum_mul]

/-- **Theorem 5 (`thrm:LP`, completeness)**: for `1 ≤ N`, `ε` in privacy region `k ∈ [N - 1]`,
a full-support ordered prior `pX`, and a sub-linear column functional `μ` (generalizing Theorem 5
by dropping the superfluous coordinate-permutation hypothesis on `μ`), every feasible mechanism
`P ∈ feasibleMechanismsN N pX ε` (and every column-equivalent `P' ∈ [P]`) is dominated in utility
by a feasible weight vector `w` of the linear program over $\mathbf{V}^*(k, P_X)$. -/
theorem exists_lpWeights_ge_subconvexUtility {N k : ℕ} (hN : 1 ≤ N) {pX : Fin N → ℝ}
    (hpX : IsFullSupportOrderedPrior pX) {ε : ℝ} (hreg : InPrivacyRegion pX k ε)
    {P : Fin N → Fin N → ℝ} (hP : P ∈ feasibleMechanismsN N pX ε)
    (μ : (Fin N → ℝ) → ℝ) (hμ : IsSublinear μ) :
    ∃ w : (Fin N → ℝ) → ℝ,
      IsLPFeasibleWeights pX k ε w ∧
        ∀ P' : Fin N → Fin N → ℝ, AreColumnEquiv P P' →
          subconvexUtility μ P' ≤ lpObjective pX k ε μ w := by
  obtain ⟨w, hw, hle⟩ := exists_lpWeights_ge_subconvexUtility_of_isSublinear hN hpX hreg hP μ hμ
  refine ⟨w, hw, fun P' hPP' ↦ ?_⟩
  rw [subconvexUtility_eq_of_areColumnEquiv μ hPP']
  exact hle

end LinearProgramEquivalence

section Remark2AndExample3

/-- **Remark 2 (`remark:LPsize`, vertex-count upper bound, Eq. (14), `eq:LPorderupperbound`)**:
for every `k ≤ N`, the number of enumerated extremal lift vertices satisfies
$|\mathbf{V}^*(k, P_X)| \le \sum_{l=1}^k (N - l + 1) \binom{N}{l - 1}$. -/
theorem card_enumLiftVertices_le {N k : ℕ} (hk : k ≤ N) (pX : Fin N → ℝ) (ε : ℝ) :
    (enumLiftVertices pX k ε).card ≤ ∑ l ∈ Finset.Icc 1 k, (N - l + 1) * Nat.choose N (l - 1) := by
  rw [enumLiftVertices]
  calc
    ((Finset.Icc 1 k).biUnion fun l ↦
      (Finset.univ.powersetCard (N - l + 1)).biUnion fun J ↦
        if Real.exp (-ε) ≤ ∑ m ∈ J, pX m then
          (J.filter fun j ↦ Real.exp ε * ∑ m ∈ J.erase j, pX m ≤ 1).image
            (liftVertexOfSubset pX ε J)
        else ∅).card
        ≤ ∑ l ∈ Finset.Icc 1 k,
            ((Finset.univ.powersetCard (N - l + 1)).biUnion fun J ↦
              if Real.exp (-ε) ≤ ∑ m ∈ J, pX m then
                (J.filter fun j ↦ Real.exp ε * ∑ m ∈ J.erase j, pX m ≤ 1).image
                  (liftVertexOfSubset pX ε J)
              else ∅).card := Finset.card_biUnion_le
    _ ≤ ∑ l ∈ Finset.Icc 1 k, (N - l + 1) * Nat.choose N (l - 1) := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
          have hlk : l ≤ k := (Finset.mem_Icc.mp hl).2
          have hchoose : Nat.choose N (N - l + 1) = Nat.choose N (l - 1) := by
            have hsub : N - (l - 1) = N - l + 1 := by omega
            rw [← hsub, Nat.choose_symm (by omega)]
          calc
            ((Finset.univ.powersetCard (N - l + 1)).biUnion fun J ↦
              if Real.exp (-ε) ≤ ∑ m ∈ J, pX m then
                (J.filter fun j ↦ Real.exp ε * ∑ m ∈ J.erase j, pX m ≤ 1).image
                  (liftVertexOfSubset pX ε J)
              else ∅).card
                ≤ ∑ J ∈ Finset.univ.powersetCard (N - l + 1),
                    (if Real.exp (-ε) ≤ ∑ m ∈ J, pX m then
                      (J.filter fun j ↦ Real.exp ε * ∑ m ∈ J.erase j, pX m ≤ 1).image
                        (liftVertexOfSubset pX ε J)
                    else ∅).card := Finset.card_biUnion_le
            _ ≤ ∑ _J ∈ Finset.univ.powersetCard (N - l + 1), (N - l + 1) := by
                  refine Finset.sum_le_sum fun J hJ ↦ ?_
                  have hJ_card : J.card = N - l + 1 := (Finset.mem_powersetCard.mp hJ).2
                  split_ifs
                  · exact Finset.card_image_le.trans
                      ((Finset.card_filter_le _ _).trans_eq hJ_card)
                  · exact Nat.zero_le _
            _ = (Finset.univ.powersetCard (N - l + 1)).card * (N - l + 1) := by
                  rw [Finset.sum_const, smul_eq_mul]
            _ = (N - l + 1) * Nat.choose N (l - 1) := by
                  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, hchoose,
                    mul_comm]

private lemma fin3_powersetCard_two (J : Finset (Fin 3)) (hJ : J.card = 2) :
    J = {0, 1} ∨ J = {0, 2} ∨ J = {1, 2} := by
  revert J
  decide

/-- **Counterexample to the equality claim in Remark 2 (`remark:LPsize`, Eq. (14))**: for the
uniform prior on $N = 3$ in privacy region $k = 2$ with $\varepsilon = \log 2 \in [\varepsilon_1,
\varepsilon_2)$, `enumLiftVertices (uniformPrior 3) 2 (Real.log 2)` has cardinality `6`, strictly
smaller than $\sum_{l=1}^2 (3 - l + 1) \binom{3}{l - 1} = 9$ (because the $l = 1$ branch yields
$1 - e^\varepsilon (2/3) = -1/3 < 0$). -/
theorem remark2_uniform_equality_counterexample :
    let pX := uniformPrior 3
    let ε := Real.log 2
    InPrivacyRegion pX 2 ε ∧
      (enumLiftVertices pX 2 ε).card = 6 ∧
      (∑ l ∈ Finset.Icc 1 2, (3 - l + 1) * Nat.choose 3 (l - 1)) = 9 := by
  intro pX ε
  have hreg : InPrivacyRegion pX 2 ε := by
    rw [inPrivacyRegion_iff, privacyThreshold_uniformPrior (by omega : 2 - 1 < 3),
      privacyThreshold_uniformPrior (by omega : 2 < 3)]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · simp only [ε, Nat.reduceSub, Nat.cast_ofNat]
      have h0 : (0 : ℝ) ≤ Real.log (((3 - 1 : ℝ) / 3) * 2) := Real.log_nonneg (by norm_num)
      rw [Real.log_mul (by norm_num) (by norm_num)] at h0
      linarith
    · simp only [ε, Nat.cast_ofNat]
      have h0 : Real.log (2 * ((3 - 2 : ℝ) / 3)) < 0 := Real.log_neg (by norm_num) (by norm_num)
      rw [Real.log_mul (by norm_num) (by norm_num)] at h0
      linarith
  have hexp2 : Real.exp ε = 2 := Real.exp_log (by norm_num)
  have hexp_neg2 : Real.exp (-ε) = 1 / 2 := by rw [Real.exp_neg, hexp2]; norm_num
  let V6 : Finset (Fin 3 → ℝ) :=
    {![2, 1, 0], ![2, 0, 1], ![1, 2, 0], ![1, 0, 2], ![0, 2, 1], ![0, 1, 2]}
  have hV6_card : V6.card = 6 := by
    have hdisj (u v : Fin 3 → ℝ) (h0 : u 0 ≠ v 0 ∨ u 1 ≠ v 1) : u ≠ v := by
      rintro rfl
      rcases h0 with h | h <;> exact h rfl
    dsimp only [V6]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      exact hdisj _ _ (Or.inr (by norm_num))
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hdisj _ _ (Or.inl (by norm_num)), hdisj _ _ (Or.inl (by norm_num))⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hdisj _ _ (Or.inr (by norm_num)), hdisj _ _ (Or.inl (by norm_num)),
        hdisj _ _ (Or.inl (by norm_num))⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hdisj _ _ (Or.inr (by norm_num)), hdisj _ _ (Or.inl (by norm_num)),
        hdisj _ _ (Or.inl (by norm_num)), hdisj _ _ (Or.inl (by norm_num))⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hdisj _ _ (Or.inr (by norm_num)), hdisj _ _ (Or.inl (by norm_num)),
        hdisj _ _ (Or.inl (by norm_num)), hdisj _ _ (Or.inl (by norm_num)),
        hdisj _ _ (Or.inl (by norm_num))⟩
  have hV_eq : enumLiftVertices pX 2 ε = V6 := by
    ext lam
    refine ⟨fun hlam ↦ ?_, fun hlam ↦ ?_⟩
    · rw [enumLiftVertices, Finset.mem_biUnion] at hlam
      obtain ⟨l, hl_mem, hlam⟩ := hlam
      have hl_cases : l = 1 ∨ l = 2 := by
        simp only [Finset.mem_Icc] at hl_mem; omega
      rcases hl_cases with rfl | rfl
      · rw [Finset.mem_biUnion] at hlam
        obtain ⟨J, hJ, hlam⟩ := hlam
        have hJ_univ : J = Finset.univ :=
          Finset.eq_univ_of_card J
            ((Finset.mem_powersetCard.mp hJ).2.trans (Fintype.card_fin 3).symm)
        subst hJ_univ
        split_ifs at hlam with hmass
        swap
        · exact False.elim (Finset.notMem_empty _ hlam)
        rw [Finset.mem_image] at hlam
        obtain ⟨j, hj_filt, _⟩ := hlam
        obtain ⟨_, hj_cond⟩ := Finset.mem_filter.mp hj_filt
        fin_cases j <;>
          (simp [pX, uniformPrior_apply, hexp2] at hj_cond; norm_num at hj_cond)
      · rw [Finset.mem_biUnion] at hlam
        obtain ⟨J, hJ, hlam⟩ := hlam
        split_ifs at hlam with hmass
        swap
        · exact False.elim (Finset.notMem_empty _ hlam)
        rw [Finset.mem_image] at hlam
        obtain ⟨j, hj_filt, rfl⟩ := hlam
        obtain ⟨hjJ, _⟩ := Finset.mem_filter.mp hj_filt
        have hJ_cases := fin3_powersetCard_two J (Finset.mem_powersetCard.mp hJ).2
        have hvec_eq (v : Fin 3 → ℝ)
            (h0 : liftVertexOfSubset pX ε J j 0 = v 0)
            (h1 : liftVertexOfSubset pX ε J j 1 = v 1)
            (h2 : liftVertexOfSubset pX ε J j 2 = v 2) :
            liftVertexOfSubset pX ε J j = v := by
          ext i; fin_cases i
          · exact h0
          · exact h1
          · exact h2
        rcases hJ_cases with rfl | rfl | rfl
        · fin_cases j
          · simp only [V6, Finset.mem_insert, Finset.mem_singleton]
            right; right; left
            refine hvec_eq _ ?_ ?_ ?_ <;>
              norm_num [liftVertexOfSubset_apply, pX, uniformPrior_apply, hexp2]
          · simp only [V6, Finset.mem_insert, Finset.mem_singleton]
            left
            refine hvec_eq _ ?_ ?_ ?_ <;>
              norm_num [liftVertexOfSubset_apply, pX, uniformPrior_apply, hexp2]
          · simp at hjJ
        · fin_cases j
          · simp only [V6, Finset.mem_insert, Finset.mem_singleton]
            right; right; right; left
            refine hvec_eq _ ?_ ?_ ?_ <;>
              norm_num [liftVertexOfSubset_apply, pX, uniformPrior_apply, hexp2]
          · simp at hjJ
          · simp only [V6, Finset.mem_insert, Finset.mem_singleton]
            right; left
            refine hvec_eq _ ?_ ?_ ?_ <;>
              norm_num [liftVertexOfSubset_apply, pX, uniformPrior_apply, hexp2]
        · fin_cases j
          · simp at hjJ
          · simp only [V6, Finset.mem_insert, Finset.mem_singleton]
            right; right; right; right; right
            refine hvec_eq _ ?_ ?_ ?_ <;>
              norm_num [liftVertexOfSubset_apply, pX, uniformPrior_apply, hexp2]
          · simp only [V6, Finset.mem_insert, Finset.mem_singleton]
            right; right; right; right; left
            refine hvec_eq _ ?_ ?_ ?_ <;>
              norm_num [liftVertexOfSubset_apply, pX, uniformPrior_apply, hexp2]
    · simp only [V6, Finset.mem_insert, Finset.mem_singleton] at hlam
      rw [enumLiftVertices, Finset.mem_biUnion]
      refine ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_biUnion.mpr ?_⟩
      rcases hlam with rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨{0, 1}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by decide⟩, ?_⟩
        have hm : Real.exp (-ε) ≤ ∑ m ∈ ({0, 1} : Finset (Fin 3)), pX m := by
          norm_num [pX, uniformPrior_apply, hexp_neg2]
        simp only [hm, ↓reduceIte, Finset.mem_image]
        refine ⟨1, Finset.mem_filter.mpr ⟨by decide,
          by norm_num [pX, uniformPrior_apply, hexp2]⟩, ?_⟩
        ext i; fin_cases i <;>
          norm_num [liftVertexOfSubset_apply, pX, uniformPrior_apply, hexp2]
      · refine ⟨{0, 2}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by decide⟩, ?_⟩
        have hm : Real.exp (-ε) ≤ ∑ m ∈ ({0, 2} : Finset (Fin 3)), pX m := by
          norm_num [pX, uniformPrior_apply, hexp_neg2]
        simp only [hm, ↓reduceIte, Finset.mem_image]
        refine ⟨2, Finset.mem_filter.mpr ⟨by decide,
          by norm_num [pX, uniformPrior_apply, hexp2]⟩, ?_⟩
        ext i; fin_cases i <;>
          norm_num [liftVertexOfSubset_apply, pX, uniformPrior_apply, hexp2]
      · refine ⟨{0, 1}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by decide⟩, ?_⟩
        have hm : Real.exp (-ε) ≤ ∑ m ∈ ({0, 1} : Finset (Fin 3)), pX m := by
          norm_num [pX, uniformPrior_apply, hexp_neg2]
        simp only [hm, ↓reduceIte, Finset.mem_image]
        refine ⟨0, Finset.mem_filter.mpr ⟨by decide,
          by norm_num [pX, uniformPrior_apply, hexp2]⟩, ?_⟩
        ext i; fin_cases i <;>
          norm_num [liftVertexOfSubset_apply, pX, uniformPrior_apply, hexp2]
      · refine ⟨{0, 2}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by decide⟩, ?_⟩
        have hm : Real.exp (-ε) ≤ ∑ m ∈ ({0, 2} : Finset (Fin 3)), pX m := by
          norm_num [pX, uniformPrior_apply, hexp_neg2]
        simp only [hm, ↓reduceIte, Finset.mem_image]
        refine ⟨0, Finset.mem_filter.mpr ⟨by decide,
          by norm_num [pX, uniformPrior_apply, hexp2]⟩, ?_⟩
        ext i; fin_cases i <;>
          norm_num [liftVertexOfSubset_apply, pX, uniformPrior_apply, hexp2]
      · refine ⟨{1, 2}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by decide⟩, ?_⟩
        have hm : Real.exp (-ε) ≤ ∑ m ∈ ({1, 2} : Finset (Fin 3)), pX m := by
          norm_num [pX, uniformPrior_apply, hexp_neg2]
        simp only [hm, ↓reduceIte, Finset.mem_image]
        refine ⟨2, Finset.mem_filter.mpr ⟨by decide,
          by norm_num [pX, uniformPrior_apply, hexp2]⟩, ?_⟩
        ext i; fin_cases i <;>
          norm_num [liftVertexOfSubset_apply, pX, uniformPrior_apply, hexp2]
      · refine ⟨{1, 2}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by decide⟩, ?_⟩
        have hm : Real.exp (-ε) ≤ ∑ m ∈ ({1, 2} : Finset (Fin 3)), pX m := by
          norm_num [pX, uniformPrior_apply, hexp_neg2]
        simp only [hm, ↓reduceIte, Finset.mem_image]
        refine ⟨1, Finset.mem_filter.mpr ⟨by decide,
          by norm_num [pX, uniformPrior_apply, hexp2]⟩, ?_⟩
        ext i; fin_cases i <;>
          norm_num [liftVertexOfSubset_apply, pX, uniformPrior_apply, hexp2]
  exact ⟨hreg, by rw [hV_eq, hV6_card], by decide⟩

/-- Residual coordinate formula $r_i(j) := \frac{1 - e^\varepsilon P_X(x_j)}{P_X(x_i)}$ in
Example 3 (Section IV-E). -/
noncomputable def example3_res {N : ℕ} (pX : Fin N → ℝ) (ε : ℝ) (i j : Fin N) : ℝ :=
  (1 - Real.exp ε * pX j) / pX i

/-- Evaluation lemma for `example3_res`. -/
@[simp, grind =]
lemma example3_res_apply {N : ℕ} (pX : Fin N → ℝ) (ε : ℝ) (i j : Fin N) :
    example3_res pX ε i j = (1 - Real.exp ε * pX j) / pX i := by
  unfold example3_res; rfl

/-- **Example 3 (unconditional support-`{0, 1}` vertices)**: for any ternary full-support ordered
prior `pX` ($N = 3$) and $\varepsilon$ in the second privacy region ($k = 2$, i.e.,
$\varepsilon_1(P_X) \le \varepsilon < \varepsilon_2(P_X)$), both displayed vectors
$(r_1(2), e^\varepsilon, 0)^T$ and $(e^\varepsilon, r_2(1), 0)^T$ unconditionally belong to
$\mathbf{V}^*(2, P_X)$. -/
theorem example3_pair01_mem_extremePoints {pX : Fin 3 → ℝ} (hpX : IsFullSupportOrderedPrior pX)
    {ε : ℝ} (hreg : InPrivacyRegion pX 2 ε) :
    (![example3_res pX ε 0 1, Real.exp ε, 0] : Fin 3 → ℝ) ∈
        Set.extremePoints ℝ (liftPolytope pX ε) ∧
      (![Real.exp ε, example3_res pX ε 1 0, 0] : Fin 3 → ℝ) ∈
        Set.extremePoints ℝ (liftPolytope pX ε) := by
  obtain ⟨_, _, hε1_le, hε2_lt⟩ := inPrivacyRegion_iff.mp hreg
  have hsum_01 : (∑ i : Fin 3 with i.val < 3 - 1, pX i) = pX 0 + pX 1 := by
    have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ i.val < 3 - 1) = {0, 1} := by
      ext i; fin_cases i <;> simp
    rw [hfilt, Finset.sum_pair (by decide)]
  have hsum_0 : (∑ i : Fin 3 with i.val < 3 - 2, pX i) = pX 0 := by
    have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ i.val < 3 - 2) = {0} := by
      ext i; fin_cases i <;> simp
    rw [hfilt, Finset.sum_singleton]
  have hmass_01 : Real.exp (-ε) ≤ ∑ m ∈ ({0, 1} : Finset (Fin 3)), pX m := by
    have hexp_le : Real.exp (-ε) ≤ Real.exp (-privacyThreshold pX 1) :=
      Real.exp_le_exp.mpr (neg_le_neg hε1_le)
    rw [exp_neg_privacyThreshold hpX (by omega : 1 < 3), hsum_01] at hexp_le
    rwa [Finset.sum_pair (by decide)]
  have hp0_lt : Real.exp ε * pX 0 < 1 := by
    have hexp_lt : Real.exp (-privacyThreshold pX 2) < Real.exp (-ε) :=
      Real.exp_lt_exp.mpr (neg_lt_neg hε2_lt)
    rw [exp_neg_privacyThreshold hpX (by omega : 2 < 3), hsum_0] at hexp_lt
    have hmul := mul_lt_mul_of_pos_left hexp_lt (Real.exp_pos ε)
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  have hp1_le : Real.exp ε * pX 1 ≤ 1 := by
    have hanti : pX 1 ≤ pX 0 := hpX.antitone (by decide : (0 : Fin 3) ≤ 1)
    exact (mul_le_mul_of_nonneg_left hanti (Real.exp_pos ε).le).trans hp0_lt.le
  refine ⟨?_, ?_⟩
  · refine enumLiftVertices_subset_extremePoints hpX 2 ε ?_
    rw [Finset.mem_coe, enumLiftVertices, Finset.mem_biUnion]
    refine ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_biUnion.mpr ?_⟩
    refine ⟨{0, 1}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by decide⟩, ?_⟩
    simp only [hmass_01, ↓reduceIte, Finset.mem_image]
    refine ⟨0, Finset.mem_filter.mpr ⟨by decide, ?_⟩, ?_⟩
    · have her : ({0, 1} : Finset (Fin 3)).erase 0 = {1} := by decide
      rw [her, Finset.sum_singleton]
      exact hp1_le
    · ext i; fin_cases i <;> simp [liftVertexOfSubset_apply, example3_res_apply]
  · refine enumLiftVertices_subset_extremePoints hpX 2 ε ?_
    rw [Finset.mem_coe, enumLiftVertices, Finset.mem_biUnion]
    refine ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_biUnion.mpr ?_⟩
    refine ⟨{0, 1}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by decide⟩, ?_⟩
    simp only [hmass_01, ↓reduceIte, Finset.mem_image]
    refine ⟨1, Finset.mem_filter.mpr ⟨by decide, ?_⟩, ?_⟩
    · have her : ({0, 1} : Finset (Fin 3)).erase 1 = {0} := by decide
      rw [her, Finset.sum_singleton]
      exact hp0_lt.le
    · ext i; fin_cases i <;> simp [liftVertexOfSubset_apply, example3_res_apply]

/-- **Example 3 (sharp characterization of $(e^\varepsilon, 0, r_3(1))^T$)**: for any ternary
full-support ordered prior `pX` ($N = 3$) and $\varepsilon$ in the second privacy region ($k = 2$),
the first displayed vector $(e^\varepsilon, 0, r_3(1))^T$ belongs to $\mathbf{V}^*(2, P_X)$
(equivalently, to $\mathbf{V}(2, P_X)$) if and only if $e^{-\varepsilon} \le P_X(x_1) + P_X(x_3)$.
-/
theorem example3_v1_mem_extremePoints_iff {pX : Fin 3 → ℝ} (hpX : IsFullSupportOrderedPrior pX)
    {ε : ℝ} (hreg : InPrivacyRegion pX 2 ε) :
    (![Real.exp ε, 0, example3_res pX ε 2 0] : Fin 3 → ℝ) ∈
        Set.extremePoints ℝ (liftPolytope pX ε) ↔
      Real.exp (-ε) ≤ pX 0 + pX 2 := by
  obtain ⟨_, _, _, hε2_lt⟩ := inPrivacyRegion_iff.mp hreg
  have hsum_0 : (∑ i : Fin 3 with i.val < 3 - 2, pX i) = pX 0 := by
    have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ i.val < 3 - 2) = {0} := by
      ext i; fin_cases i <;> simp
    rw [hfilt, Finset.sum_singleton]
  have hp0_lt : Real.exp ε * pX 0 < 1 := by
    have hexp_lt : Real.exp (-privacyThreshold pX 2) < Real.exp (-ε) :=
      Real.exp_lt_exp.mpr (neg_lt_neg hε2_lt)
    rw [exp_neg_privacyThreshold hpX (by omega : 2 < 3), hsum_0] at hexp_lt
    have hmul := mul_lt_mul_of_pos_left hexp_lt (Real.exp_pos ε)
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  refine ⟨fun hmem ↦ ?_, fun hmass ↦ ?_⟩
  · obtain ⟨hbox, _⟩ := (mem_liftPolytope_iff_linear hpX.isProbDist).mp (extremePoints_subset hmem)
    have hr_le : (1 - Real.exp ε * pX 0) / pX 2 ≤ Real.exp ε := by
      simpa [example3_res_apply] using (hbox 2).2
    have h1_le : 1 ≤ Real.exp ε * (pX 0 + pX 2) := by
      have hdiv := (div_le_iff₀ (hpX.pos 2)).mp hr_le
      linarith
    calc
      Real.exp (-ε) = Real.exp (-ε) * 1 := (mul_one _).symm
      _ ≤ Real.exp (-ε) * (Real.exp ε * (pX 0 + pX 2)) :=
            mul_le_mul_of_nonneg_left h1_le (Real.exp_pos (-ε)).le
      _ = pX 0 + pX 2 := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  · refine enumLiftVertices_subset_extremePoints hpX 2 ε ?_
    rw [Finset.mem_coe, enumLiftVertices, Finset.mem_biUnion]
    refine ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_biUnion.mpr ?_⟩
    refine ⟨{0, 2}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by decide⟩, ?_⟩
    have hmass_02 : Real.exp (-ε) ≤ ∑ m ∈ ({0, 2} : Finset (Fin 3)), pX m := by
      rwa [Finset.sum_pair (by decide)]
    simp only [hmass_02, ↓reduceIte, Finset.mem_image]
    refine ⟨2, Finset.mem_filter.mpr ⟨by decide, ?_⟩, ?_⟩
    · have her : ({0, 2} : Finset (Fin 3)).erase 2 = {0} := by decide
      rw [her, Finset.sum_singleton]
      exact hp0_lt.le
    · ext i; fin_cases i <;> simp [liftVertexOfSubset_apply, example3_res_apply]

/-- **Counterexample to unconditional membership of $(e^\varepsilon, 0, r_3(1))^T$ in Example 3**:
for the full-support ordered ternary prior $P_X = (9/20, 9/20, 1/10)$ and
$\varepsilon = \log(10/7) \in [\varepsilon_1(P_X), \varepsilon_2(P_X))$ ($k = 2$), we have
$r_3(1) = 25/7 > 10/7 = e^\varepsilon$, so $(e^\varepsilon, 0, r_3(1))^T \notin
\mathbf{V}^*(2, P_X)$ (and $\notin \mathbf{V}(2, P_X)$). -/
theorem example3_v1_not_mem_counterexample :
    let pX : Fin 3 → ℝ := ![9 / 20, 9 / 20, 1 / 10]
    let ε : ℝ := Real.log (10 / 7)
    IsFullSupportOrderedPrior pX ∧
      InPrivacyRegion pX 2 ε ∧
      example3_res pX ε 2 0 > Real.exp ε ∧
      (![Real.exp ε, 0, example3_res pX ε 2 0] : Fin 3 → ℝ) ∉ liftPolytope pX ε ∧
      (![Real.exp ε, 0, example3_res pX ε 2 0] : Fin 3 → ℝ) ∉
        Set.extremePoints ℝ (liftPolytope pX ε) := by
  intro pX ε
  have hpX : IsFullSupportOrderedPrior pX := by
    rw [isFullSupportOrderedPrior_iff, isProbDist_iff]
    refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [pX], ?_⟩,
      fun i ↦ by fin_cases i <;> norm_num [pX],
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [pX] at hij ⊢ <;> norm_num⟩
    simp [Fin.sum_univ_three, pX]
    norm_num
  have hexp : Real.exp ε = 10 / 7 := Real.exp_log (by norm_num)
  have hexp_neg : Real.exp (-ε) = 7 / 10 := by rw [Real.exp_neg, hexp]; norm_num
  have hsum_01 : (∑ i : Fin 3 with i.val < 3 - 1, pX i) = 9 / 10 := by
    have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ i.val < 3 - 1) = {0, 1} := by
      ext i; fin_cases i <;> simp
    rw [hfilt, Finset.sum_pair (by decide)]
    norm_num [pX]
  have hsum_0 : (∑ i : Fin 3 with i.val < 3 - 2, pX i) = 9 / 20 := by
    have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ i.val < 3 - 2) = {0} := by
      ext i; fin_cases i <;> simp
    rw [hfilt, Finset.sum_singleton]
    norm_num [pX]
  have hreg : InPrivacyRegion pX 2 ε := by
    rw [inPrivacyRegion_iff, privacyThreshold_apply, privacyThreshold_apply, hsum_01, hsum_0]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [← Real.log_inv]
      exact Real.log_le_log (by norm_num) (by norm_num)
    · rw [← Real.log_inv]
      exact Real.log_lt_log (by norm_num) (by norm_num)
  have hgt : example3_res pX ε 2 0 > Real.exp ε := by
    norm_num [example3_res_apply, pX, hexp]
  have hnot_poly : (![Real.exp ε, 0, example3_res pX ε 2 0] : Fin 3 → ℝ) ∉ liftPolytope pX ε := by
    intro hmem
    obtain ⟨hbox, _⟩ := (mem_liftPolytope_iff_linear hpX.isProbDist).mp hmem
    have hle : example3_res pX ε 2 0 ≤ Real.exp ε := by simpa using (hbox 2).2
    linarith
  exact ⟨hpX, hreg, hgt, hnot_poly, fun hext ↦ hnot_poly (extremePoints_subset hext)⟩

/-- **Example 3 (nonpositivity of $r_3(3)$ in privacy region $k = 2$)**: for any ternary
full-support ordered prior `pX` ($N = 3$) and $\varepsilon$ in the second privacy region ($k = 2$,
i.e., $\varepsilon_1(P_X) \le \varepsilon < \varepsilon_2(P_X)$), the entry
$r_3(3) := \frac{1 - e^\varepsilon(1 - P_X(x_3))}{P_X(x_3)}$ is always nonpositive ($r_3(3) \le 0$),
and whenever $\varepsilon_1(P_X) < \varepsilon$ we have $r_3(3) < 0$ so
$(e^\varepsilon, e^\varepsilon, r_3(3))^T \notin \mathbf{V}^*(2, P_X)$ (whereas at the boundary
$\varepsilon = \varepsilon_1(P_X)$, $r_3(3) = 0$ and $(e^\varepsilon, e^\varepsilon, 0)^T \in
\mathbf{V}^*(2, P_X)$). -/
theorem example3_r33_nonpos_and_not_mem {pX : Fin 3 → ℝ} (hpX : IsFullSupportOrderedPrior pX)
    {ε : ℝ} (hreg : InPrivacyRegion pX 2 ε) :
    let r33 : ℝ := (1 - Real.exp ε * (1 - pX 2)) / pX 2
    r33 ≤ 0 ∧
      (privacyThreshold pX 1 < ε →
        r33 < 0 ∧
          (![Real.exp ε, Real.exp ε, r33] : Fin 3 → ℝ) ∉
            Set.extremePoints ℝ (liftPolytope pX ε)) := by
  intro r33
  obtain ⟨_, _, hε1_le, _⟩ := inPrivacyRegion_iff.mp hreg
  have hp2_pos : 0 < pX 2 := hpX.pos 2
  have hall : pX 0 + pX 1 + pX 2 = 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using hpX.isProbDist.sum_eq_one
  have hsum_01 : (∑ i : Fin 3 with i.val < 3 - 1, pX i) = 1 - pX 2 := by
    have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ i.val < 3 - 1) = {0, 1} := by
      ext i; fin_cases i <;> simp
    rw [hfilt, Finset.sum_pair (by decide)]
    linarith
  have h1_sub_pos : 0 < 1 - pX 2 := by linarith [hpX.pos 0, hpX.pos 1]
  have hexp1 : Real.exp (privacyThreshold pX 1) = (1 - pX 2)⁻¹ := by
    rw [privacyThreshold_apply, hsum_01, Real.exp_neg, Real.exp_log h1_sub_pos]
  have hle1 : 1 ≤ Real.exp ε * (1 - pX 2) := by
    have hlo := Real.exp_le_exp.mpr hε1_le
    rw [hexp1] at hlo
    calc
      (1 : ℝ) = (1 - pX 2)⁻¹ * (1 - pX 2) := (inv_mul_cancel₀ h1_sub_pos.ne').symm
      _ ≤ Real.exp ε * (1 - pX 2) := mul_le_mul_of_nonneg_right hlo h1_sub_pos.le
  refine ⟨div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle1) hp2_pos.le, fun hε1_lt ↦ ?_⟩
  have hlt1 : 1 < Real.exp ε * (1 - pX 2) := by
    have hlt := Real.exp_lt_exp.mpr hε1_lt
    rw [hexp1] at hlt
    calc
      (1 : ℝ) = (1 - pX 2)⁻¹ * (1 - pX 2) := (inv_mul_cancel₀ h1_sub_pos.ne').symm
      _ < Real.exp ε * (1 - pX 2) := mul_lt_mul_of_pos_right hlt h1_sub_pos
  have hr33_neg : r33 < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hlt1) hp2_pos
  refine ⟨hr33_neg, fun hmem ↦ ?_⟩
  obtain ⟨hbox, _⟩ := (mem_liftPolytope_iff_linear hpX.isProbDist).mp (extremePoints_subset hmem)
  have hnn : 0 ≤ r33 := by simpa using (hbox 2).1
  linarith

end Remark2AndExample3

end Papers.arxiv_2310_07381

end
