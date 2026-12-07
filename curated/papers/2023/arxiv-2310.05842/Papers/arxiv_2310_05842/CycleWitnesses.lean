module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixuan He, Gesine Reinert, David Wipf,
   Mihai Cucuringu, "Robust Angular Synchronization via Directed Graph Neural Networks",
   arXiv:2310.05842 (v1), https://arxiv.org/abs/2310.05842. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_05842.CycleStationarity

import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2310_05842.CycleAndEvaluation
import Papers.arxiv_2310_05842.CycleCounterexampleHelpers
import Papers.arxiv_2310_05842.CycleQuad6Helpers
import Papers.arxiv_2310_05842.LossStationarity

/-!
# Cycle-Loss Joint Non-Vacuity Witness and Tie Counterexamples (`arXiv:2310.05842v1`)

This module pairs with `Papers.arxiv_2310_05842.CycleStationarity` to provide:

1. **Joint non-vacuity witness (`exists_joint_witness_prop_sol_cycleLoss`)**:
   an explicit `n = 5, k = 2` offset adjacency matrix `A` (`IsOffsetAdjacency A`,
   `0 < nonzeroCount A`, `∀ i j, A i j < 2π / (1 + π)`) and interior angle matrix
   `r ∈ kAngularBox 5 2` that satisfies `IsStrictEdgeGroupAssign A r`, has nonempty active
   triangles in **both** groups (`∀ l : Fin 2, (groupTriangles A r l).Nonempty`) and strictly
   positive losses (`0 < kUpsetLoss A r`, `0 < cycleLoss A r`), exhibits genuine `r`-dependence
   (`cycleLoss A` is non-constant on every neighborhood of `r`), and is an actual unconstrained
   and `kAngularBox 5 2`-constrained local minimizer of `cycleLoss A`, `kUpsetLoss A + cycleLoss A`,
   `reweightedFixedCycleLoss A (edgeGroupAssign A r)`, and
   `kUpsetLoss A + reweightedFixedCycleLoss A (edgeGroupAssign A r)`.
2. **Sharpness counterexamples when `IsStrictEdgeGroupAssign` fails (all with nonempty active
   triangles in every group near `r`, avoiding any `0 / 0` division artifact)**:
   - `not_prop_sol_unweightedCycleLoss_counterexample` (`n = 5, k = 2`): global minimizer
     `r ∈ kAngularBox 5 2` of `unweightedCycleLoss A` (value `0`) with nonempty active triangles in
     every group near `r`, failing both unconstrained and box-constrained directional stationarity
     due to an edge-assignment tie jump.
   - `not_prop_sol_cycleLoss_counterexample` (`n = 5, k = 2`): global minimizer
     `r ∈ kAngularBox 5 2` of the full `r`-dependent `cycleLoss A` (value `0`, even with
     `∀ i j, A i j < 2π / (1 + π)`) with nonempty active triangles in every group near `r`, failing
     both unconstrained and box-constrained directional stationarity.
   - `not_prop_sol_kUpset_add_unweightedCycleLoss_counterexample` (`n = 6, k = 2`): genuine
     unconstrained and `kAngularBox 6 2`-constrained local minimizer `r ∈ kAngularBox 6 2` of
     `kUpsetLoss A + unweightedCycleLoss A` with nonempty active triangles in every group near `r`,
     failing both unconstrained and box-constrained directional stationarity.

## Main declarations

- `Papers.arxiv_2310_05842.exists_joint_witness_prop_sol_cycleLoss`.
- `Papers.arxiv_2310_05842.not_prop_sol_unweightedCycleLoss_counterexample`,
  `Papers.arxiv_2310_05842.not_prop_sol_cycleLoss_counterexample`,
  `Papers.arxiv_2310_05842.not_prop_sol_kUpset_add_unweightedCycleLoss_counterexample`.

## Source correspondence

Anchored to `ICLR2024.tex` (`arXiv:2310.05842v1`), Section 4.3 and Appendix A.1
(Eqs. (4) and (5), Proposition 3, `ICLR2024.tex:270-296, 487-495`).
-/

public section

namespace Papers.arxiv_2310_05842

open Filter Set
open scoped BigOperators Matrix Matrix.Norms.Frobenius Topology NNReal

/-! ### 1. Elementary Helpers -/

private lemma circleDist_of_mem_Icc_zero_pi_w {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) Real.pi) :
    circleDist w = w := by
  have h1 : modTwoPi w = w := modTwoPi_eq_self ⟨hw.1, hw.2.trans_lt (by linarith [Real.pi_pos])⟩
  have h2 : modTwoPi (-w) = if w = 0 then 0 else 2 * Real.pi - w := by
    split_ifs with hw0
    · simp [hw0]
    · have hlt : -w + 1 * (2 * Real.pi) = 2 * Real.pi - w := by ring
      have hmem : 2 * Real.pi - w ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
        ⟨by linarith [hw.2, Real.pi_pos], by linarith [lt_of_le_of_ne hw.1 (Ne.symm hw0)]⟩
      have hper := modTwoPi_periodic (-w) 1
      rw [Int.cast_one, hlt] at hper
      rw [← hper, modTwoPi_eq_self hmem]
  rw [circleDist_def, h1, h2]
  split_ifs with hw0
  · simp [hw0]
  · exact min_eq_left (by linarith [hw.2])

private lemma circleDist_of_mem_Icc_neg_pi_zero_w {w : ℝ} (hw : w ∈ Set.Icc (-Real.pi) 0) :
    circleDist w = -w := by
  rw [← circleDist_neg]
  exact circleDist_of_mem_Icc_zero_pi_w ⟨by linarith [hw.2], by linarith [hw.1]⟩

private lemma circleDist_sub_two_pi_mul (x : ℝ) (m : ℤ) :
    circleDist (x - (m : ℝ) * (2 * Real.pi)) = circleDist x := by
  simpa [sub_eq_add_neg, Int.cast_neg, neg_mul] using circleDist_periodic x (-m)

private lemma circleDist_ge_sub {x y : ℝ} : circleDist y - |x - y| ≤ circleDist x := by
  have h := (lipschitzWith_iff_dist_le_mul.mp lipschitzWith_one_circleDist) x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
  linarith [(abs_le.mp h).1]

private lemma circleDist_le_add {x y : ℝ} : circleDist x ≤ circleDist y + |x - y| := by
  have h := (lipschitzWith_iff_dist_le_mul.mp lipschitzWith_one_circleDist) x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
  linarith [(abs_le.mp h).2]

private lemma modTwoPi_neg_of_Ioo_w {w : ℝ} (hw0 : 0 < w) (hw2pi : w < 2 * Real.pi) :
    modTwoPi (-w) = 2 * Real.pi - w := by
  have hper := modTwoPi_periodic (-w) 1
  rw [Int.cast_one, one_mul, show -w + 2 * Real.pi = 2 * Real.pi - w by ring] at hper
  rw [← hper]
  exact modTwoPi_eq_self ⟨by linarith, by linarith⟩

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by revert x; decide

private lemma fin5_cases (x : Fin 5) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  revert x; decide

private lemma fin6_cases (x : Fin 6) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
  revert x; decide

private lemma edgeGroupAssign_fin2_eq_zero_of_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin 2) ℝ) (i j : Fin n)
    (hle : kGroupResidualMatrix A r 0 i j + kGroupResidualMatrix A r 0 j i ≤
      kGroupResidualMatrix A r 1 i j + kGroupResidualMatrix A r 1 j i) :
    edgeGroupAssign A r i j = 0 := by
  refine edgeGroupAssign_eq_of_le A r i j (fun l ↦ ?_) (fun l hl ↦ by omega)
  rcases fin2_cases l with rfl | rfl <;> [exact le_refl _; exact hle]

private lemma edgeGroupAssign_fin2_eq_one_of_lt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin 2) ℝ) (i j : Fin n)
    (hlt : kGroupResidualMatrix A r 1 i j + kGroupResidualMatrix A r 1 j i <
      kGroupResidualMatrix A r 0 i j + kGroupResidualMatrix A r 0 j i) :
    edgeGroupAssign A r i j = 1 := by
  have hle := edgeGroupAssign_score_le A r i j 1
  have hne : edgeGroupAssign A r i j ≠ 0 := fun h ↦ by rw [h] at hle; linarith
  have h0 : (edgeGroupAssign A r i j).val ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
  have hlt2 := (edgeGroupAssign A r i j).isLt
  exact Fin.ext (by omega)

private lemma not_hasRightDirDerivAt_of_jump {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {r d : E} {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hjump : ∀ t ∈ Set.Ioo (0 : ℝ) δ, f r + c ≤ f (r + t • d)) :
    ¬ ∃ v : ℝ, VariationalAnalysis.HasRightDirDerivAt f r d v := by
  rintro ⟨v, hv⟩
  rw [VariationalAnalysis.hasRightDirDerivAt_iff] at hv
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (f (r + t • d) - f r) / t < |v| + 1 :=
    hv.eventually (gt_mem_nhds (lt_of_le_of_lt (le_abs_self v) (lt_add_one |v|)))
  let δ' : ℝ := min δ (c / (|v| + 1))
  have hδ' : 0 < δ' := lt_min hδ (div_pos hc (by positivity))
  obtain ⟨t, hlt_ev, ht0, htδ'⟩ := (hev.and (Ioo_mem_nhdsGT hδ')).exists
  have htδ : t < δ := lt_of_lt_of_le htδ' (min_le_left _ _)
  have htc : t < c / (|v| + 1) := lt_of_lt_of_le htδ' (min_le_right _ _)
  have h1 : c / t ≤ (f (r + t • d) - f r) / t :=
    div_le_div_of_nonneg_right (by linarith [hjump t ⟨ht0, htδ⟩]) ht0.le
  have h2 : |v| + 1 < c / t := (lt_div_iff₀ ht0).mpr
    ((lt_div_iff₀ (by positivity : 0 < |v| + 1)).mp htc |> fun h ↦ by linarith)
  linarith [hlt_ev]

private lemma pi_div_four_lt_bound : Real.pi / 4 < 2 * Real.pi / (1 + Real.pi) := by
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpi1 : 0 < 1 + Real.pi := by linarith [Real.pi_pos]
  rw [lt_div_iff₀ hpi1]; nlinarith [Real.pi_pos]

private lemma three_pi_div_eight_lt_bound : 3 * Real.pi / 8 < 2 * Real.pi / (1 + Real.pi) := by
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpi1 : 0 < 1 + Real.pi := by linarith [Real.pi_pos]
  rw [lt_div_iff₀ hpi1]; nlinarith [Real.pi_pos]

private lemma frobenius_sq_le_of_entry {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) (i : Fin n)
    (l : Fin k) : |M i l| ≤ ‖M‖ := by
  simpa [Real.norm_eq_abs] using (Matrix.norm_apply_le_frobenius_norm M i l)

private lemma kGroupResidual_nz {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) (l : Fin k) (i j : Fin n) (h : A i j ≠ 0) :
    kGroupResidualMatrix A r l i j = circleDist (r i l - r j l - A i j) := by
  rw [kGroupResidualMatrix_apply, residualMatrix_of_ne_zero_eq_circleDist _ h]

private lemma kGroupResidual_z {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (r : Matrix (Fin n) (Fin k) ℝ) (l : Fin k) (i j : Fin n) (h : A i j = 0) :
    kGroupResidualMatrix A r l i j = 0 := by
  rw [kGroupResidualMatrix_apply, residualMatrix_of_eq_zero _ h]

private lemma kGroupResidual_nonneg {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) (l : Fin k) (i j : Fin n) :
    0 ≤ kGroupResidualMatrix A r l i j := by
  by_cases h : A i j = 0
  · rw [kGroupResidual_z r l i j h]
  · rw [kGroupResidual_nz A r l i j h]; exact circleDist_nonneg _

private lemma kResidual_z {n k : ℕ} [NeZero k] {A : Matrix (Fin n) (Fin n) ℝ}
    (r : Matrix (Fin n) (Fin k) ℝ) (i j : Fin n) (h : A i j = 0) :
    kResidualMatrix A r i j = 0 := by
  rw [kResidualMatrix_apply]
  exact le_antisymm
    ((Finset.inf'_le _ (Finset.mem_univ 0)).trans (by rw [kGroupResidual_z r 0 i j h]))
    (Finset.le_inf' _ _ fun l _ ↦ by rw [kGroupResidual_z r l i j h])

private lemma kResidual_nonneg {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) (i j : Fin n) : 0 ≤ kResidualMatrix A r i j := by
  rw [kResidualMatrix_apply, Finset.le_inf'_iff]
  intro l _; exact kGroupResidual_nonneg A r l i j

private lemma kGroupResidual_near_bounds {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {r x : Matrix (Fin n) (Fin k) ℝ} {δ : ℝ} (hx : ‖x - r‖ < δ)
    {i j : Fin n} (l : Fin k) (hij : A i j ≠ 0) :
    circleDist (r i l - r j l - A i j) - 2 * δ < kGroupResidualMatrix A x l i j ∧
      kGroupResidualMatrix A x l i j < circleDist (r i l - r j l - A i j) + 2 * δ := by
  have hi := abs_lt.mp <| lt_of_le_of_lt
    (by simpa [Matrix.sub_apply] using frobenius_sq_le_of_entry (x - r) i l) hx
  have hj := abs_lt.mp <| lt_of_le_of_lt
    (by simpa [Matrix.sub_apply] using frobenius_sq_le_of_entry (x - r) j l) hx
  have habs : |(x i l - x j l - A i j) - (r i l - r j l - A i j)| < 2 * δ :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [kGroupResidual_nz A x l i j hij]
  exact ⟨by
    linarith [circleDist_ge_sub (x := x i l - x j l - A i j) (y := r i l - r j l - A i j)],
    by
    linarith [circleDist_le_add (x := x i l - x j l - A i j) (y := r i l - r j l - A i j)]⟩

private lemma kResidual_eq_of_fin2_lt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {x : Matrix (Fin n) (Fin 2) ℝ} {i j : Fin n} {l₀ l₁ : Fin 2} (hne : l₀ ≠ l₁)
    (hlt : kGroupResidualMatrix A x l₀ i j < kGroupResidualMatrix A x l₁ i j) :
    kResidualMatrix A x i j = kGroupResidualMatrix A x l₀ i j := by
  rw [kResidualMatrix_apply]
  refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ l₀)) (Finset.le_inf' _ _ fun l _ ↦ ?_)
  rcases fin2_cases l₀ with rfl | rfl <;> rcases fin2_cases l₁ with rfl | rfl <;>
    rcases fin2_cases l with rfl | rfl
  all_goals first | exact absurd rfl hne | exact le_rfl | exact hlt.le

private lemma strict_fin2_pair_of_lt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {r : Matrix (Fin n) (Fin 2) ℝ} {i j : Fin n} {l₀ l₁ : Fin 2} (hne : l₀ ≠ l₁)
    (hji : A j i = 0)
    (hlt : kGroupResidualMatrix A r l₀ i j < kGroupResidualMatrix A r l₁ i j)
    (hg : edgeGroupAssign A r i j = l₀) :
    (∀ l : Fin 2, l ≠ edgeGroupAssign A r i j →
      kGroupResidualMatrix A r (edgeGroupAssign A r i j) i j +
        kGroupResidualMatrix A r (edgeGroupAssign A r i j) j i <
      kGroupResidualMatrix A r l i j + kGroupResidualMatrix A r l j i) ∧
    (∀ l : Fin 2, l ≠ edgeGroupAssign A r j i →
      kGroupResidualMatrix A r (edgeGroupAssign A r j i) j i +
        kGroupResidualMatrix A r (edgeGroupAssign A r j i) i j <
      kGroupResidualMatrix A r l j i + kGroupResidualMatrix A r l i j) := by
  have hsym : edgeGroupAssign A r j i = l₀ := (edgeGroupAssign_symm A r i j).trans hg
  have hpair : ∀ l : Fin 2, l ≠ l₀ →
      kGroupResidualMatrix A r l₀ i j + kGroupResidualMatrix A r l₀ j i <
      kGroupResidualMatrix A r l i j + kGroupResidualMatrix A r l j i := by
    intro l hl
    rw [kGroupResidual_z r l₀ j i hji, kGroupResidual_z r l j i hji, add_zero, add_zero]
    rcases fin2_cases l₀ with rfl | rfl <;> rcases fin2_cases l₁ with rfl | rfl <;>
      rcases fin2_cases l with rfl | rfl
    all_goals first | exact absurd rfl hne | exact absurd rfl hl | exact hlt
  refine ⟨fun l hl ↦ by rw [hg] at hl ⊢; exact hpair l hl, fun l hl ↦ ?_⟩
  rw [hsym] at hl ⊢; linarith [hpair l hl]

private lemma ratio_mono_of_le {a a' b b' : ℝ} (ha : 0 < a) (hb : 0 < b) (hb' : 0 < b')
    (haa : a ≤ a') (hbb : b' ≤ b) : a / (a + b) ≤ a' / (a' + b') := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma reweightedSkewAdj_zero_of_zero {n k : ℕ} [NeZero k]
    {A : Matrix (Fin n) (Fin n) ℝ} (x : Matrix (Fin n) (Fin k) ℝ) {i j : Fin n}
    (hij : A i j = 0) (hji : A j i = 0) :
    reweightedSkewAdj A x i j = 0 := by
  simp [reweightedSkewAdj_apply, reweightedAdj_apply, hij, hji]

private lemma unweightedSkewAdj_zero_of_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {i j : Fin n} (hij : A i j = 0) (hji : A j i = 0) :
    unweightedSkewAdj A i j = 0 := by
  simp [unweightedSkewAdj_apply, hij, hji]

private lemma cycleLoss_nonneg {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Matrix (Fin n) (Fin k) ℝ) : 0 ≤ cycleLoss A x := by
  rw [cycleLoss_def]
  refine div_nonneg (Finset.sum_nonneg fun l _ ↦ ?_) (Nat.cast_nonneg k)
  rw [groupCycleLoss_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ circleDist_nonneg _) (Nat.cast_nonneg _)

private lemma unweightedCycleLoss_nonneg {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Matrix (Fin n) (Fin k) ℝ) : 0 ≤ unweightedCycleLoss A x := by
  rw [unweightedCycleLoss_def, fixedCycleLoss_def]
  refine div_nonneg (Finset.sum_nonneg fun l _ ↦ ?_) (Nat.cast_nonneg k)
  rw [fixedGroupCycleLoss_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ circleDist_nonneg _) (Nat.cast_nonneg _)

private lemma activeTriangles_edges_ne_zero {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    {a b c : Fin n} (ht : (a, b, c) ∈ activeTriangles B) :
    B a b ≠ 0 ∧ B b c ≠ 0 ∧ B c a ≠ 0 := by
  rw [mem_activeTriangles_iff] at ht
  dsimp only at ht
  refine ⟨fun h ↦ by simp [h] at ht, fun h ↦ by simp [h] at ht, fun h ↦ by simp [h] at ht⟩

private lemma activeTriangles_ne_of_pendant {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    {p q : Fin n} (hdiag : B q q = 0)
    (hp : ∀ u : Fin n, B p u ≠ 0 ∨ B u p ≠ 0 → u = q)
    {a b c : Fin n} (ht : (a, b, c) ∈ activeTriangles B) :
    a ≠ p ∧ b ≠ p ∧ c ≠ p := by
  obtain ⟨hab, hbc, hca⟩ := activeTriangles_edges_ne_zero ht
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; have hb := hp b (.inl hab); have hc := hp c (.inr hca)
    subst hb; subst hc; exact hbc hdiag
  · rintro rfl; have hc := hp c (.inl hbc); have ha := hp a (.inr hab)
    subst hc; subst ha; exact hca hdiag
  · rintro rfl; have ha := hp a (.inl hca); have hb := hp b (.inr hbc)
    subst ha; subst hb; exact hab hdiag

private lemma activeTriangles_sum_on_verts {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    {i₀ i₁ i₂ : Fin n} (hdiag : ∀ i : Fin n, B i i = 0)
    {a b c : Fin n} (ht : (a, b, c) ∈ activeTriangles B)
    (ha : a = i₀ ∨ a = i₁ ∨ a = i₂)
    (hb : b = i₀ ∨ b = i₁ ∨ b = i₂)
    (hc : c = i₀ ∨ c = i₁ ∨ c = i₂) :
    B a b + B b c + B c a = B i₀ i₁ + B i₁ i₂ + B i₂ i₀ ∨
      B a b + B b c + B c a = B i₁ i₀ + B i₀ i₂ + B i₂ i₁ := by
  obtain ⟨hab, hbc, hca⟩ := activeTriangles_edges_ne_zero ht
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;>
    first
      | exact absurd (hdiag _) hab
      | exact absurd (hdiag _) hbc
      | exact absurd (hdiag _) hca
      | (left; ring1)
      | (right; ring1)

private lemma sum_sq_three_min_of_sum (a b c d : ℝ) (h : a + b + c = 3 * d) :
    3 * d ^ 2 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  have hid : (a - d) ^ 2 + (b - d) ^ 2 + (c - d) ^ 2 =
      a ^ 2 + b ^ 2 + c ^ 2 - 2 * d * (a + b + c) + 3 * d ^ 2 := by ring
  rw [h] at hid
  nlinarith [sq_nonneg (a - d), sq_nonneg (b - d), sq_nonneg (c - d)]

private lemma frobenius_norm_le_of_sq_sum_le {m n : Type*} [Fintype m] [Fintype n]
    (M N : Matrix m n ℝ) (h : ∑ i, ∑ j, M i j ^ 2 ≤ ∑ i, ∑ j, N i j ^ 2) :
    ‖M‖ ≤ ‖N‖ := by
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
  exact Real.rpow_le_rpow
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
    (by simpa [Real.norm_eq_abs, sq_abs] using h) (by norm_num)

private lemma rawConfidence_pos {n k : ℕ} [NeZero k] {A : Matrix (Fin n) (Fin n) ℝ}
    (x : Matrix (Fin n) (Fin k) ℝ) {i j : Fin n} (h : A i j ≠ 0) :
    0 < rawConfidenceMatrix A x i j := by
  rw [rawConfidenceMatrix_of_ne_zero x h]
  refine div_pos zero_lt_one ?_
  linarith [kResidual_nonneg A x i j]

private lemma reweightedAdj_pos_of_pos {n k : ℕ} [NeZero k] {A : Matrix (Fin n) (Fin n) ℝ}
    (hnonneg : ∀ i j : Fin n, 0 ≤ A i j) (hpos : ∃ i j : Fin n, 0 < A i j)
    (x : Matrix (Fin n) (Fin k) ℝ) {i j : Fin n} (hij : 0 < A i j) :
    0 < reweightedAdj A x i j := by
  rw [reweightedAdj_apply, normConfidenceMatrix_apply]
  obtain ⟨u₀, v₀, huv⟩ := hpos
  have hnum : 0 < ∑ u : Fin n, ∑ v : Fin n, A u v :=
    Finset.sum_pos' (fun u _ ↦ Finset.sum_nonneg fun v _ ↦ hnonneg u v)
      ⟨u₀, Finset.mem_univ _, Finset.sum_pos' (fun v _ ↦ hnonneg u₀ v)
        ⟨v₀, Finset.mem_univ _, huv⟩⟩
  exact mul_pos hij (mul_pos (rawConfidence_pos x hij.ne')
    (div_pos hnum (rawConfidenceMatrix_denom_pos x hnonneg ⟨u₀, v₀, huv⟩)))

private lemma activeTriangles_zero_of_noiseless_verts {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    {i₀ i₁ i₂ : Fin n} (hdiag : ∀ i : Fin n, B i i = 0)
    (hverts : ∀ {a b c : Fin n}, (a, b, c) ∈ activeTriangles B →
      (a = i₀ ∨ a = i₁ ∨ a = i₂) ∧ (b = i₀ ∨ b = i₁ ∨ b = i₂) ∧
      (c = i₀ ∨ c = i₁ ∨ c = i₂))
    (w01 w12 w02 : ℝ) (h01_pos : 0 < w01) (h12_pos : 0 < w12)
    (hsum : w01 + w12 = w02)
    (hB01 : B i₀ i₁ = w01) (hB12 : B i₁ i₂ = w12) (hB20 : B i₂ i₀ = 2 * Real.pi - w02)
    (hB10 : B i₁ i₀ = 2 * Real.pi - w01) (hB02 : B i₀ i₂ = w02)
    (hB21 : B i₂ i₁ = 2 * Real.pi - w12)
    (hw02_lt : w02 < 2 * Real.pi) :
    (∑ q ∈ activeTriangles B, circleDist (B q.1 q.2.1 + B q.2.1 q.2.2 + B q.2.2 q.1)) /
        ((activeTriangles B).card : ℝ) = 0 ∧
      (activeTriangles B).Nonempty := by
  have hne : (activeTriangles B).Nonempty := by
    refine ⟨(i₀, i₁, i₂), ?_⟩
    rw [mem_activeTriangles_iff, hB01, hB12, hB20]
    exact mul_pos (mul_pos h01_pos h12_pos) (by linarith)
  have hall : ∀ q ∈ activeTriangles B,
      circleDist (B q.1 q.2.1 + B q.2.1 q.2.2 + B q.2.2 q.1) = 0 := by
    rintro ⟨a, b, c⟩ hq
    obtain ⟨ha, hb, hc⟩ := hverts hq
    rcases activeTriangles_sum_on_verts hdiag hq ha hb hc with h | h <;> rw [h]
    · rw [hB01, hB12, hB20, show w01 + w12 + (2 * Real.pi - w02) = 2 * Real.pi by linarith]
      simpa using circleDist_periodic (0 : ℝ) 1
    · rw [hB10, hB02, hB21,
        show (2 * Real.pi - w01) + w02 + (2 * Real.pi - w12) = 2 * (2 * Real.pi) by linarith]
      simpa using circleDist_periodic (0 : ℝ) 2
  exact ⟨by rw [Finset.sum_eq_zero hall, zero_div], hne⟩

/-! ### 2. `n = 5, k = 2` Joint Non-Vacuity Witness for `prop_sol_cycleLoss_*` -/

private noncomputable def witA : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of
    ![![0, Real.pi / 8, 0, 0, 0],
      ![0, 0, Real.pi / 8, 0, 0],
      ![Real.pi / 8, 0, 0, Real.pi / 8, Real.pi / 4],
      ![0, 0, 0, 0, Real.pi / 8],
      ![0, 0, 0, 0, 0]]

private noncomputable def witR : Matrix (Fin 5) (Fin 2) ℝ :=
  Matrix.of
    ![![Real.pi, Real.pi / 2],
      ![Real.pi, Real.pi],
      ![Real.pi, 3 * Real.pi / 2],
      ![Real.pi, 11 * Real.pi / 8],
      ![Real.pi, 5 * Real.pi / 4]]

private lemma witA_isOffsetAdjacency : IsOffsetAdjacency witA := by
  rw [isOffsetAdjacency_iff, isOneSidedAdjacency_iff]
  refine ⟨⟨fun i ↦ by fin_cases i <;> simp [witA],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [witA]⟩, fun i j ↦ ?_⟩
  have hval : witA i j = 0 ∨ witA i j = Real.pi / 8 ∨ witA i j = Real.pi / 4 := by
    fin_cases i <;> fin_cases j <;> simp [witA]
  rcases hval with h | h | h <;> rw [h] <;> exact ⟨by positivity, by linarith [Real.pi_pos]⟩

private lemma witA_nonzeroCount : nonzeroCount witA = 6 := by
  classical
  rw [nonzeroCount_def]
  have hcard :
      ((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p ↦ witA p.1 p.2 ≠ 0) =
        {(0, 1), (1, 2), (2, 0), (2, 3), (3, 4), (2, 4)} := by
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [witA, Real.pi_pos.ne']
  exact (by convert congr_arg Finset.card hcard; decide)

private lemma witA_small : ∀ i j : Fin 5, witA i j < 2 * Real.pi / (1 + Real.pi) := by
  have hpos_b : 0 < 2 * Real.pi / (1 + Real.pi) :=
    div_pos Real.two_pi_pos (by linarith [Real.pi_pos])
  have hpi8 : Real.pi / 8 < 2 * Real.pi / (1 + Real.pi) :=
    lt_trans (by linarith [Real.pi_pos]) pi_div_four_lt_bound
  intro i j; fin_cases i <;> fin_cases j <;> simp [witA, hpos_b, hpi8, pi_div_four_lt_bound]

private lemma witA_sum : ∑ u : Fin 5, ∑ v : Fin 5, witA u v = 7 * Real.pi / 8 := by
  simp [Fin.sum_univ_five, witA]; ring

private lemma witR_mem_box : witR ∈ kAngularBox 5 2 := by
  rw [mem_kAngularBox_iff]; intro i l
  fin_cases i <;> fin_cases l <;> simp [witR] <;> constructor <;> linarith [Real.pi_pos]

private lemma witR_residuals_near {x : Matrix (Fin 5) (Fin 2) ℝ}
    (hx : ‖x - witR‖ < Real.pi / 32) :
    kGroupResidualMatrix witA x 0 0 1 = Real.pi / 8 - (x 0 0 - x 1 0) ∧
    kGroupResidualMatrix witA x 0 1 2 = Real.pi / 8 - (x 1 0 - x 2 0) ∧
    kGroupResidualMatrix witA x 0 2 0 = Real.pi / 8 - (x 2 0 - x 0 0) ∧
    kGroupResidualMatrix witA x 0 0 1 < kGroupResidualMatrix witA x 1 0 1 ∧
    kGroupResidualMatrix witA x 0 1 2 < kGroupResidualMatrix witA x 1 1 2 ∧
    kGroupResidualMatrix witA x 0 2 0 < kGroupResidualMatrix witA x 1 2 0 ∧
    kGroupResidualMatrix witA x 1 2 3 < kGroupResidualMatrix witA x 0 2 3 ∧
    kGroupResidualMatrix witA x 1 3 4 < kGroupResidualMatrix witA x 0 3 4 ∧
    kGroupResidualMatrix witA x 1 2 4 < kGroupResidualMatrix witA x 0 2 4 := by
  have hb : ∀ i : Fin 5, ∀ l : Fin 2, |x i l - witR i l| < Real.pi / 32 := fun i l ↦
    lt_of_le_of_lt
      (by simpa [Matrix.sub_apply] using frobenius_sq_le_of_entry (x - witR) i l) hx
  have hpi8 : Real.pi / 8 ≠ 0 := by positivity
  have hpi4 : Real.pi / 4 ≠ 0 := by positivity
  have hm0 : ∀ {i j : Fin 5}, witA i j = Real.pi / 8 → witR i 0 = Real.pi →
      witR j 0 = Real.pi →
      kGroupResidualMatrix witA x 0 i j = Real.pi / 8 - (x i 0 - x j 0) := by
    intro i j hij hi hj
    have hxi := abs_lt.mp (hb i 0); have hxj := abs_lt.mp (hb j 0)
    rw [hi] at hxi; rw [hj] at hxj
    rw [kGroupResidual_nz witA x 0 i j (by rw [hij]; exact hpi8), hij,
      circleDist_of_mem_Icc_neg_pi_zero_w ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
    ring
  have hm0_01 := hm0 (i := 0) (j := 1) (by simp [witA]) (by simp [witR]) (by simp [witR])
  have hm0_12 := hm0 (i := 1) (j := 2) (by simp [witA]) (by simp [witR]) (by simp [witR])
  have hm0_20 := hm0 (i := 2) (j := 0) (by simp [witA]) (by simp [witR]) (by simp [witR])
  have hbd := fun {i j : Fin 5} l hij ↦
    kGroupResidual_near_bounds (A := witA) hx (i := i) (j := j) l hij
  have b001 := hbd 0 (by simp [witA, hpi8] : witA 0 1 ≠ 0)
  have b101 := hbd 1 (by simp [witA, hpi8] : witA 0 1 ≠ 0)
  have b012 := hbd 0 (by simp [witA, hpi8] : witA 1 2 ≠ 0)
  have b112 := hbd 1 (by simp [witA, hpi8] : witA 1 2 ≠ 0)
  have b020 := hbd 0 (by simp [witA, hpi8] : witA 2 0 ≠ 0)
  have b120 := hbd 1 (by simp [witA, hpi8] : witA 2 0 ≠ 0)
  have b023 := hbd 0 (by simp [witA, hpi8] : witA 2 3 ≠ 0)
  have b123 := hbd 1 (by simp [witA, hpi8] : witA 2 3 ≠ 0)
  have b034 := hbd 0 (by simp [witA, hpi8] : witA 3 4 ≠ 0)
  have b134 := hbd 1 (by simp [witA, hpi8] : witA 3 4 ≠ 0)
  have b024 := hbd 0 (by simp [witA, hpi4] : witA 2 4 ≠ 0)
  have b124 := hbd 1 (by simp [witA, hpi4] : witA 2 4 ≠ 0)
  have cneg : ∀ w : ℝ, w ∈ Set.Icc (-Real.pi) 0 → circleDist w = -w :=
    fun _ hw ↦ circleDist_of_mem_Icc_neg_pi_zero_w hw
  have cpos : ∀ w : ℝ, w ∈ Set.Icc (0 : ℝ) Real.pi → circleDist w = w :=
    fun _ hw ↦ circleDist_of_mem_Icc_zero_pi_w hw
  have cd_neg : ∀ (i j : Fin 5) (l : Fin 2) (v : ℝ),
      witR i l - witR j l - witA i j = -v → 0 ≤ v → v ≤ Real.pi →
      circleDist (witR i l - witR j l - witA i j) = v := fun i j l v hw h0 hpi ↦ by
    rw [hw, cneg (-v) ⟨by linarith, by linarith⟩, neg_neg]
  have cd_pos : ∀ (i j : Fin 5) (l : Fin 2) (v : ℝ),
      witR i l - witR j l - witA i j = v → 0 ≤ v → v ≤ Real.pi →
      circleDist (witR i l - witR j l - witA i j) = v := fun i j l v hw h0 hpi ↦ by
    rw [hw, cpos v ⟨h0, hpi⟩]
  have mk_z : ∀ (i j : Fin 5) (l : Fin 2), witR i l - witR j l - witA i j = 0 →
      circleDist (witR i l - witR j l - witA i j) = 0 := fun i j l h ↦ by
    rw [h, circleDist_zero]
  rw [mk_z 2 3 1 (by simp [witR, witA]; ring)] at b123
  rw [mk_z 3 4 1 (by simp [witR, witA]; ring)] at b134
  rw [mk_z 2 4 1 (by simp [witR, witA]; ring)] at b124
  rw [cd_neg 0 1 0 (Real.pi / 8) (by simp [witR, witA]) (by positivity)
    (by linarith [Real.pi_pos])] at b001
  rw [cd_neg 1 2 0 (Real.pi / 8) (by simp [witR, witA]) (by positivity)
    (by linarith [Real.pi_pos])] at b012
  rw [cd_neg 2 0 0 (Real.pi / 8) (by simp [witR, witA]) (by positivity)
    (by linarith [Real.pi_pos])] at b020
  rw [cd_neg 2 3 0 (Real.pi / 8) (by simp [witR, witA]) (by positivity)
    (by linarith [Real.pi_pos])] at b023
  rw [cd_neg 3 4 0 (Real.pi / 8) (by simp [witR, witA]) (by positivity)
    (by linarith [Real.pi_pos])] at b034
  rw [cd_neg 2 4 0 (Real.pi / 4) (by simp [witR, witA]) (by positivity)
    (by linarith [Real.pi_pos])] at b024
  rw [cd_neg 0 1 1 (5 * Real.pi / 8) (by simp [witR, witA]; ring) (by positivity)
    (by linarith [Real.pi_pos])] at b101
  rw [cd_neg 1 2 1 (5 * Real.pi / 8) (by simp [witR, witA]; ring) (by positivity)
    (by linarith [Real.pi_pos])] at b112
  rw [cd_pos 2 0 1 (7 * Real.pi / 8) (by simp [witR, witA]; ring) (by positivity)
    (by linarith [Real.pi_pos])] at b120
  refine ⟨hm0_01, hm0_12, hm0_20, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

private lemma witR_assign_near {x : Matrix (Fin 5) (Fin 2) ℝ} (hx : ‖x - witR‖ < Real.pi / 32) :
    edgeGroupAssign witA x 0 1 = 0 ∧ edgeGroupAssign witA x 1 2 = 0 ∧
    edgeGroupAssign witA x 2 0 = 0 ∧ edgeGroupAssign witA x 2 3 = 1 ∧
    edgeGroupAssign witA x 3 4 = 1 ∧ edgeGroupAssign witA x 2 4 = 1 := by
  have hres := witR_residuals_near hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine edgeGroupAssign_fin2_eq_zero_of_le witA x 0 1 ?_
    rw [kGroupResidual_z x 0 1 0 (by simp [witA]), kGroupResidual_z x 1 1 0 (by simp [witA])]
    linarith [hres.2.2.2.1]
  · refine edgeGroupAssign_fin2_eq_zero_of_le witA x 1 2 ?_
    rw [kGroupResidual_z x 0 2 1 (by simp [witA]), kGroupResidual_z x 1 2 1 (by simp [witA])]
    linarith [hres.2.2.2.2.1]
  · refine edgeGroupAssign_fin2_eq_zero_of_le witA x 2 0 ?_
    rw [kGroupResidual_z x 0 0 2 (by simp [witA]), kGroupResidual_z x 1 0 2 (by simp [witA])]
    linarith [hres.2.2.2.2.2.1]
  · refine edgeGroupAssign_fin2_eq_one_of_lt witA x 2 3 ?_
    rw [kGroupResidual_z x 0 3 2 (by simp [witA]), kGroupResidual_z x 1 3 2 (by simp [witA])]
    linarith [hres.2.2.2.2.2.2.1]
  · refine edgeGroupAssign_fin2_eq_one_of_lt witA x 3 4 ?_
    rw [kGroupResidual_z x 0 4 3 (by simp [witA]), kGroupResidual_z x 1 4 3 (by simp [witA])]
    linarith [hres.2.2.2.2.2.2.2.1]
  · refine edgeGroupAssign_fin2_eq_one_of_lt witA x 2 4 ?_
    rw [kGroupResidual_z x 0 4 2 (by simp [witA]), kGroupResidual_z x 1 4 2 (by simp [witA])]
    linarith [hres.2.2.2.2.2.2.2.2]

private lemma witA_C_group1_eq_one {x : Matrix (Fin 5) (Fin 2) ℝ}
    (hcol : ∀ i : Fin 5, x i 1 = witR i 1) :
    rawConfidenceMatrix witA x 2 3 = 1 ∧ rawConfidenceMatrix witA x 3 4 = 1 ∧
      rawConfidenceMatrix witA x 2 4 = 1 := by
  have hz : ∀ {i j : Fin 5}, witA i j ≠ 0 →
      witR i 1 - witR j 1 - witA i j = 0 → rawConfidenceMatrix witA x i j = 1 := by
    intro i j hij hdiff
    rw [rawConfidenceMatrix_of_ne_zero x hij]
    have h0 : kResidualMatrix witA x i j = 0 := by
      rw [kResidualMatrix_apply]
      refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 1)).trans ?_)
        (Finset.le_inf' _ _ fun l _ ↦ kGroupResidual_nonneg witA x l i j)
      rw [kGroupResidual_nz witA x 1 i j hij, hcol i, hcol j, hdiff, circleDist_zero]
    rw [h0]; norm_num
  refine ⟨hz (by simp [witA, Real.pi_pos.ne']) (by simp [witA, witR]; ring),
    hz (by simp [witA, Real.pi_pos.ne']) (by simp [witA, witR]; ring),
    hz (by simp [witA, Real.pi_pos.ne']) (by simp [witA, witR]; ring)⟩

private lemma witA_group0_loss_near {x : Matrix (Fin 5) (Fin 2) ℝ}
    (hx : ‖x - witR‖ < Real.pi / 32) :
    let S1 : ℝ := (Real.pi / 8) * (rawConfidenceMatrix witA x 0 1 +
      rawConfidenceMatrix witA x 1 2 + rawConfidenceMatrix witA x 2 0)
    let S2 : ℝ := (Real.pi / 8) * rawConfidenceMatrix witA x 2 3 +
      (Real.pi / 8) * rawConfidenceMatrix witA x 3 4 +
      (Real.pi / 4) * rawConfidenceMatrix witA x 2 4
    groupCycleLoss witA x 0 = (7 * Real.pi / 8) * (S1 / (S1 + S2)) ∧
      (groupTriangles witA x 0).Nonempty ∧
      0 < S1 ∧ 0 < S2 ∧ S2 ≤ Real.pi / 2 ∧
      (3 * Real.pi / 8) / (1 + Real.pi / 8) ≤ S1 ∧
      (x 0 0 ≠ x 1 0 → (3 * Real.pi / 8) / (1 + Real.pi / 8) < S1) := by
  have hnonneg : ∀ i j : Fin 5, 0 ≤ witA i j :=
    fun i j ↦ (isOffsetAdjacency_iff.mp witA_isOffsetAdjacency).2 i j |>.1
  have hpos : ∃ i j : Fin 5, 0 < witA i j := ⟨0, 1, by simp [witA, Real.pi_pos]⟩
  have hres := witR_residuals_near hx
  obtain ⟨h01, h12, h20, h23, h34, h24⟩ := witR_assign_near hx
  have h10 := (edgeGroupAssign_symm witA x 0 1).trans h01
  have h21 := (edgeGroupAssign_symm witA x 1 2).trans h12
  have h02 := (edgeGroupAssign_symm witA x 2 0).trans h20
  have h32 := (edgeGroupAssign_symm witA x 2 3).trans h23
  have h43 := (edgeGroupAssign_symm witA x 3 4).trans h34
  have h42 := (edgeGroupAssign_symm witA x 2 4).trans h24
  have hM01 := kResidual_eq_of_fin2_lt (by decide : (0 : Fin 2) ≠ 1) hres.2.2.2.1
  have hM12 := kResidual_eq_of_fin2_lt (by decide : (0 : Fin 2) ≠ 1) hres.2.2.2.2.1
  have hM20 := kResidual_eq_of_fin2_lt (by decide : (0 : Fin 2) ≠ 1) hres.2.2.2.2.2.1
  let C01 := rawConfidenceMatrix witA x 0 1
  let C12 := rawConfidenceMatrix witA x 1 2
  let C20 := rawConfidenceMatrix witA x 2 0
  let C23 := rawConfidenceMatrix witA x 2 3
  let C34 := rawConfidenceMatrix witA x 3 4
  let C24 := rawConfidenceMatrix witA x 2 4
  let S1 : ℝ := (Real.pi / 8) * (C01 + C12 + C20)
  let S2 : ℝ := (Real.pi / 8) * C23 + (Real.pi / 8) * C34 + (Real.pi / 4) * C24
  have hC01_pos : 0 < C01 := rawConfidence_pos x (by simp [witA, Real.pi_pos.ne'])
  have hC12_pos : 0 < C12 := rawConfidence_pos x (by simp [witA, Real.pi_pos.ne'])
  have hC20_pos : 0 < C20 := rawConfidence_pos x (by simp [witA, Real.pi_pos.ne'])
  have hC23_pos : 0 < C23 := rawConfidence_pos x (by simp [witA, Real.pi_pos.ne'])
  have hC34_pos : 0 < C34 := rawConfidence_pos x (by simp [witA, Real.pi_pos.ne'])
  have hC24_pos : 0 < C24 := rawConfidence_pos x (by simp [witA, Real.pi_pos.ne'])
  have hS1_pos : 0 < S1 := by dsimp [S1]; positivity
  have hS2_pos : 0 < S2 := by dsimp [S2]; positivity
  have hCle : ∀ {i j : Fin 5}, witA i j ≠ 0 → rawConfidenceMatrix witA x i j ≤ 1 := by
    intro i j hij; rw [rawConfidenceMatrix_of_ne_zero x hij]
    exact div_le_one_of_le₀ (by linarith [kResidual_nonneg witA x i j])
      (by linarith [kResidual_nonneg witA x i j])
  have hS2_le : S2 ≤ Real.pi / 2 := by
    have h1 := hCle (i := 2) (j := 3) (by simp [witA, Real.pi_pos.ne'])
    have h2 := hCle (i := 3) (j := 4) (by simp [witA, Real.pi_pos.ne'])
    have h3 := hCle (i := 2) (j := 4) (by simp [witA, Real.pi_pos.ne'])
    dsimp [S2, C23, C34, C24]; nlinarith [Real.pi_pos]
  have hdenom_eq : ∑ u : Fin 5, ∑ v : Fin 5, witA u v * rawConfidenceMatrix witA x u v =
      S1 + S2 := by
    simp [Fin.sum_univ_five, witA, S1, S2, C01, C12, C20, C23, C34, C24]; ring
  have h01_p := reweightedAdj_pos_of_pos hnonneg hpos x (by simp [witA, Real.pi_pos] : 0 < witA 0 1)
  have h12_p := reweightedAdj_pos_of_pos hnonneg hpos x (by simp [witA, Real.pi_pos] : 0 < witA 1 2)
  have h20_p := reweightedAdj_pos_of_pos hnonneg hpos x (by simp [witA, Real.pi_pos] : 0 < witA 2 0)
  have h01_lt := reweightedAdj_lt_two_pi_of_lt hnonneg hpos witA_small x 0 1
  have h12_lt := reweightedAdj_lt_two_pi_of_lt hnonneg hpos witA_small x 1 2
  have h20_lt := reweightedAdj_lt_two_pi_of_lt hnonneg hpos witA_small x 2 0
  have hzero : ∀ i j : Fin 5, witA i j = 0 → reweightedAdj witA x i j = 0 := fun i j h ↦ by
    simp [reweightedAdj_apply, h]
  have hs01 : reweightedSkewAdj witA x 0 1 = reweightedAdj witA x 0 1 := by
    rw [reweightedSkewAdj_apply, hzero 1 0 (by simp [witA]), sub_zero]
    exact modTwoPi_eq_self ⟨h01_p.le, h01_lt⟩
  have hs12 : reweightedSkewAdj witA x 1 2 = reweightedAdj witA x 1 2 := by
    rw [reweightedSkewAdj_apply, hzero 2 1 (by simp [witA]), sub_zero]
    exact modTwoPi_eq_self ⟨h12_p.le, h12_lt⟩
  have hs20 : reweightedSkewAdj witA x 2 0 = reweightedAdj witA x 2 0 := by
    rw [reweightedSkewAdj_apply, hzero 0 2 (by simp [witA]), sub_zero]
    exact modTwoPi_eq_self ⟨h20_p.le, h20_lt⟩
  have hs10 : reweightedSkewAdj witA x 1 0 = 2 * Real.pi - reweightedAdj witA x 0 1 := by
    rw [reweightedSkewAdj_apply, hzero 1 0 (by simp [witA]), zero_sub]
    exact modTwoPi_neg_of_Ioo_w h01_p h01_lt
  have hs21 : reweightedSkewAdj witA x 2 1 = 2 * Real.pi - reweightedAdj witA x 1 2 := by
    rw [reweightedSkewAdj_apply, hzero 2 1 (by simp [witA]), zero_sub]
    exact modTwoPi_neg_of_Ioo_w h12_p h12_lt
  have hs02 : reweightedSkewAdj witA x 0 2 = 2 * Real.pi - reweightedAdj witA x 2 0 := by
    rw [reweightedSkewAdj_apply, hzero 0 2 (by simp [witA]), zero_sub]
    exact modTwoPi_neg_of_Ioo_w h20_p h20_lt
  have hsum_tri : reweightedAdj witA x 0 1 + reweightedAdj witA x 1 2 +
      reweightedAdj witA x 2 0 = (7 * Real.pi / 8) * (S1 / (S1 + S2)) := by
    rw [reweightedAdj_apply, reweightedAdj_apply, reweightedAdj_apply,
      normConfidenceMatrix_apply, normConfidenceMatrix_apply, normConfidenceMatrix_apply,
      witA_sum, hdenom_eq, show witA 0 1 = Real.pi / 8 by simp [witA],
      show witA 1 2 = Real.pi / 8 by simp [witA], show witA 2 0 = Real.pi / 8 by simp [witA]]
    dsimp [S1, C01, C12, C20]; ring
  have hval_lt : (7 * Real.pi / 8) * (S1 / (S1 + S2)) < Real.pi := by
    have hlt1 : S1 / (S1 + S2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith [mul_lt_of_lt_one_right (by positivity : 0 < 7 * Real.pi / 8) hlt1, Real.pi_pos]
  have hval_nonneg : 0 ≤ (7 * Real.pi / 8) * (S1 / (S1 + S2)) := by positivity
  have hne : (groupTriangles witA x 0).Nonempty := by
    refine ⟨(0, 1, 2), ?_⟩
    rw [groupTriangles_def, mem_activeTriangles_iff]
    simp only [groupReweightedAdj_apply, h01, h12, h20, ↓reduceIte, hs01, hs12, hs20]
    exact mul_pos (mul_pos h01_p h12_p) h20_p
  have hall : ∀ t ∈ groupTriangles witA x 0,
      circleDist (triangleAngleSum witA x 0 t) = (7 * Real.pi / 8) * (S1 / (S1 + S2)) := by
    rintro ⟨a, b, c⟩ ht
    rw [groupTriangles_def] at ht
    have hdiag : ∀ i : Fin 5, groupReweightedAdj witA x 0 i i = 0 := fun i ↦ by
      simp [groupReweightedAdj_apply, reweightedSkewAdj_apply]
    have hz_off : ∀ {u v : Fin 5}, u = 3 ∨ u = 4 →
        groupReweightedAdj witA x 0 u v = 0 := by
      intro u v hu
      rcases hu with rfl | rfl <;> rcases fin5_cases v with rfl|rfl|rfl|rfl|rfl
      all_goals first
        | (simp [groupReweightedAdj_apply, h32, h34, h43, h42]; done)
        | (rw [groupReweightedAdj_apply]; split_ifs <;> first
           | exact reweightedSkewAdj_zero_of_zero x (by simp [witA]) (by simp [witA])
           | rfl)
    have hverts : (a = 0 ∨ a = 1 ∨ a = 2) ∧ (b = 0 ∨ b = 1 ∨ b = 2) ∧
        (c = 0 ∨ c = 1 ∨ c = 2) := by
      obtain ⟨hab, hbc, hca⟩ := activeTriangles_edges_ne_zero ht
      refine ⟨?_, ?_, ?_⟩ <;> [rcases fin5_cases a with h|h|h|h|h;
        rcases fin5_cases b with h|h|h|h|h; rcases fin5_cases c with h|h|h|h|h] <;>
        first
          | exact absurd (by subst h; exact hz_off (.inl rfl)) hab
          | exact absurd (by subst h; exact hz_off (.inl rfl)) hbc
          | exact absurd (by subst h; exact hz_off (.inl rfl)) hca
          | exact absurd (by subst h; exact hz_off (.inr rfl)) hab
          | exact absurd (by subst h; exact hz_off (.inr rfl)) hbc
          | exact absurd (by subst h; exact hz_off (.inr rfl)) hca
          | simp [h]
    rw [triangleAngleSum_apply]
    have hcd_pos : circleDist ((7 * Real.pi / 8) * (S1 / (S1 + S2))) =
        (7 * Real.pi / 8) * (S1 / (S1 + S2)) :=
      circleDist_of_mem_Icc_zero_pi_w ⟨hval_nonneg, hval_lt.le⟩
    have hcd_neg : circleDist (6 * Real.pi - (7 * Real.pi / 8) * (S1 / (S1 + S2))) =
        (7 * Real.pi / 8) * (S1 / (S1 + S2)) := by
      have hsub := circleDist_sub_two_pi_mul
        (6 * Real.pi - (7 * Real.pi / 8) * (S1 / (S1 + S2))) 3
      rw [Int.cast_ofNat] at hsub
      rw [← hsub,
        show 6 * Real.pi - (7 * Real.pi / 8) * (S1 / (S1 + S2)) - 3 * (2 * Real.pi) =
          -((7 * Real.pi / 8) * (S1 / (S1 + S2))) by ring, circleDist_neg]
      exact hcd_pos
    rcases activeTriangles_sum_on_verts hdiag ht hverts.1 hverts.2.1 hverts.2.2 with h | h <;>
      rw [h]
    · simp only [groupReweightedAdj_apply, h01, h12, h20, ↓reduceIte, hs01, hs12, hs20]
      rw [hsum_tri]; exact hcd_pos
    · simp only [groupReweightedAdj_apply, h10, h02, h21, ↓reduceIte, hs10, hs02, hs21]
      rw [show (2 * Real.pi - reweightedAdj witA x 0 1) +
          (2 * Real.pi - reweightedAdj witA x 2 0) +
          (2 * Real.pi - reweightedAdj witA x 1 2) =
          6 * Real.pi - (7 * Real.pi / 8) * (S1 / (S1 + S2)) by linarith]
      exact hcd_neg
  have hloss : groupCycleLoss witA x 0 = (7 * Real.pi / 8) * (S1 / (S1 + S2)) := by
    rw [groupCycleLoss_def, Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hne.card_pos.ne')
  let a1 : ℝ := 1 + kResidualMatrix witA x 0 1
  let a2 : ℝ := 1 + kResidualMatrix witA x 1 2
  let a3 : ℝ := 1 + kResidualMatrix witA x 2 0
  have ha1 : 0 < a1 := by dsimp [a1]; linarith [kResidual_nonneg witA x 0 1]
  have ha2 : 0 < a2 := by dsimp [a2]; linarith [kResidual_nonneg witA x 1 2]
  have ha3 : 0 < a3 := by dsimp [a3]; linarith [kResidual_nonneg witA x 2 0]
  have ha_sum : a1 + a2 + a3 = 3 * (1 + Real.pi / 8) := by
    dsimp [a1, a2, a3]; rw [hM01, hM12, hM20, hres.1, hres.2.1, hres.2.2.1]; ring
  have hCsum_id : 3 * (1 + Real.pi / 8) * (C01 + C12 + C20) - 9 =
      (a1 - a2) ^ 2 / (a1 * a2) + (a2 - a3) ^ 2 / (a2 * a3) +
        (a1 - a3) ^ 2 / (a1 * a3) := by
    rw [← ha_sum]
    dsimp [C01, C12, C20]
    rw [rawConfidenceMatrix_of_ne_zero x (by simp [witA, Real.pi_pos.ne']),
      rawConfidenceMatrix_of_ne_zero x (by simp [witA, Real.pi_pos.ne']),
      rawConfidenceMatrix_of_ne_zero x (by simp [witA, Real.pi_pos.ne'])]
    change (a1 + a2 + a3) * (1 / a1 + 1 / a2 + 1 / a3) - 9 = _
    field_simp; ring
  have hC_ge : 3 / (1 + Real.pi / 8) ≤ C01 + C12 + C20 := by
    have hrhs : 0 ≤ (a1 - a2) ^ 2 / (a1 * a2) + (a2 - a3) ^ 2 / (a2 * a3) +
        (a1 - a3) ^ 2 / (a1 * a3) := by positivity
    rw [div_le_iff₀ (by linarith [Real.pi_pos])]; linarith
  have hS1_ge : (3 * Real.pi / 8) / (1 + Real.pi / 8) ≤ S1 := by
    dsimp [S1]; rw [show (3 * Real.pi / 8) / (1 + Real.pi / 8) =
      (Real.pi / 8) * (3 / (1 + Real.pi / 8)) by ring]
    exact mul_le_mul_of_nonneg_left hC_ge (by positivity)
  have hS1_gt : x 0 0 ≠ x 1 0 → (3 * Real.pi / 8) / (1 + Real.pi / 8) < S1 := by
    intro hne_x
    have hneq : a1 ≠ a2 ∨ a2 ≠ a3 := by
      by_contra! heq
      have h12_eq : x 0 0 - x 1 0 = x 1 0 - x 2 0 := by
        have h := heq.1; dsimp [a1, a2] at h; rw [hM01, hM12, hres.1, hres.2.1] at h; linarith
      have h23_eq : x 1 0 - x 2 0 = x 2 0 - x 0 0 := by
        have h := heq.2; dsimp [a2, a3] at h; rw [hM12, hM20, hres.2.1, hres.2.2.1] at h; linarith
      apply hne_x; linarith
    have hrhs : 0 < (a1 - a2) ^ 2 / (a1 * a2) + (a2 - a3) ^ 2 / (a2 * a3) +
        (a1 - a3) ^ 2 / (a1 * a3) := by
      rcases hneq with h12 | h23
      · have hp : 0 < (a1 - a2) ^ 2 / (a1 * a2) :=
          div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h12)) (mul_pos ha1 ha2)
        have hnn : 0 ≤ (a2 - a3) ^ 2 / (a2 * a3) + (a1 - a3) ^ 2 / (a1 * a3) := by positivity
        linarith
      · have hp : 0 < (a2 - a3) ^ 2 / (a2 * a3) :=
          div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h23)) (mul_pos ha2 ha3)
        have hnn1 : 0 ≤ (a1 - a2) ^ 2 / (a1 * a2) := by positivity
        have hnn2 : 0 ≤ (a1 - a3) ^ 2 / (a1 * a3) := by positivity
        linarith
    have hC_gt : 3 / (1 + Real.pi / 8) < C01 + C12 + C20 := by
      rw [div_lt_iff₀ (by linarith [Real.pi_pos])]; linarith
    dsimp [S1]; rw [show (3 * Real.pi / 8) / (1 + Real.pi / 8) =
      (Real.pi / 8) * (3 / (1 + Real.pi / 8)) by ring]
    exact mul_lt_mul_of_pos_left hC_gt (by positivity)
  exact ⟨hloss, hne, hS1_pos, hS2_pos, hS2_le, hS1_ge, hS1_gt⟩

private lemma witA_group1_at_witR :
    groupCycleLoss witA witR 1 = 0 ∧ (groupTriangles witA witR 1).Nonempty := by
  have hnonneg : ∀ i j : Fin 5, 0 ≤ witA i j :=
    fun i j ↦ (isOffsetAdjacency_iff.mp witA_isOffsetAdjacency).2 i j |>.1
  have hpos : ∃ i j : Fin 5, 0 < witA i j := ⟨0, 1, by simp [witA, Real.pi_pos]⟩
  have hx0 : ‖witR - witR‖ < Real.pi / 32 := by simp [Real.pi_pos]
  obtain ⟨h01, h12, h20, h23, h34, h24⟩ := witR_assign_near hx0
  have h10 := (edgeGroupAssign_symm witA witR 0 1).trans h01
  have h21 := (edgeGroupAssign_symm witA witR 1 2).trans h12
  have h02 := (edgeGroupAssign_symm witA witR 2 0).trans h20
  have h32 := (edgeGroupAssign_symm witA witR 2 3).trans h23
  have h43 := (edgeGroupAssign_symm witA witR 3 4).trans h34
  have h42 := (edgeGroupAssign_symm witA witR 2 4).trans h24
  obtain ⟨hC23, hC34, hC24⟩ := witA_C_group1_eq_one (x := witR) (fun _ ↦ rfl)
  set α : ℝ := (∑ u : Fin 5, ∑ v : Fin 5, witA u v) /
      (∑ u : Fin 5, ∑ v : Fin 5, witA u v * rawConfidenceMatrix witA witR u v)
  have hα_pos : 0 < α :=
    div_pos (by rw [witA_sum]; positivity) (rawConfidenceMatrix_denom_pos witR hnonneg hpos)
  have hzero : ∀ i j : Fin 5, witA i j = 0 → reweightedAdj witA witR i j = 0 := fun i j h ↦ by
    simp [reweightedAdj_apply, h]
  have hs_of : ∀ {i j : Fin 5}, 0 < witA i j → rawConfidenceMatrix witA witR i j = 1 →
      witA j i = 0 → reweightedSkewAdj witA witR i j = α * witA i j ∧
        reweightedSkewAdj witA witR j i = 2 * Real.pi - α * witA i j := by
    intro i j hij hC hji
    have hp := reweightedAdj_pos_of_pos hnonneg hpos witR hij
    have hlt := reweightedAdj_lt_two_pi_of_lt hnonneg hpos witA_small witR i j
    have heq : reweightedAdj witA witR i j = α * witA i j := by
      rw [reweightedAdj_apply, normConfidenceMatrix_apply, hC, one_mul]; ring
    refine ⟨?_, ?_⟩
    · rw [reweightedSkewAdj_apply, hzero j i hji, sub_zero, modTwoPi_eq_self ⟨hp.le, hlt⟩, heq]
    · rw [reweightedSkewAdj_apply, hzero j i hji, zero_sub, modTwoPi_neg_of_Ioo_w hp hlt, heq]
  have ⟨hs23, hs32⟩ := hs_of (by simp [witA, Real.pi_pos]) hC23 (by simp [witA])
  have ⟨hs34, hs43⟩ := hs_of (by simp [witA, Real.pi_pos]) hC34 (by simp [witA])
  have ⟨hs24, hs42⟩ := hs_of (by simp [witA, Real.pi_pos]) hC24 (by simp [witA])
  have hz_off : ∀ {u v : Fin 5}, u = 0 ∨ u = 1 →
      groupReweightedAdj witA witR 1 u v = 0 := by
    intro u v hu
    rcases hu with rfl | rfl <;> rcases fin5_cases v with rfl|rfl|rfl|rfl|rfl
    all_goals first
      | (simp [groupReweightedAdj_apply, h01, h10, h12, h02]; done)
      | (rw [groupReweightedAdj_apply]; split_ifs <;> first
         | exact reweightedSkewAdj_zero_of_zero witR (by simp [witA]) (by simp [witA])
         | rfl)
  have hverts : ∀ {a b c : Fin 5}, (a, b, c) ∈ activeTriangles (groupReweightedAdj witA witR 1) →
      (a = 2 ∨ a = 3 ∨ a = 4) ∧ (b = 2 ∨ b = 3 ∨ b = 4) ∧ (c = 2 ∨ c = 3 ∨ c = 4) := by
    intro a b c ht
    obtain ⟨hab, hbc, hca⟩ := activeTriangles_edges_ne_zero ht
    refine ⟨?_, ?_, ?_⟩ <;> [rcases fin5_cases a with h|h|h|h|h;
      rcases fin5_cases b with h|h|h|h|h; rcases fin5_cases c with h|h|h|h|h] <;>
      first
        | exact absurd (by subst h; exact hz_off (.inl rfl)) hab
        | exact absurd (by subst h; exact hz_off (.inl rfl)) hbc
        | exact absurd (by subst h; exact hz_off (.inl rfl)) hca
        | exact absurd (by subst h; exact hz_off (.inr rfl)) hab
        | exact absurd (by subst h; exact hz_off (.inr rfl)) hbc
        | exact absurd (by subst h; exact hz_off (.inr rfl)) hca
        | simp [h]
  have hdiag : ∀ i : Fin 5, groupReweightedAdj witA witR 1 i i = 0 := fun i ↦ by
    simp [groupReweightedAdj_apply, reweightedSkewAdj_apply]
  have hw24_lt : α * (Real.pi / 4) < 2 * Real.pi := by
    have heq : α * (Real.pi / 4) = reweightedAdj witA witR 2 4 := by
      rw [reweightedAdj_apply, normConfidenceMatrix_apply,
        show witA 2 4 = Real.pi / 4 by simp [witA], hC24, one_mul]; ring
    rw [heq]; exact reweightedAdj_lt_two_pi_of_lt hnonneg hpos witA_small witR 2 4
  rw [groupCycleLoss_def, groupTriangles_def]
  simp_rw [triangleAngleSum_apply]
  exact activeTriangles_zero_of_noiseless_verts hdiag hverts
    (α * (Real.pi / 8)) (α * (Real.pi / 8)) (α * (Real.pi / 4))
    (by positivity) (by positivity) (by ring)
    (by simp only [groupReweightedAdj_apply, h23, ↓reduceIte]
        rw [hs23, show witA 2 3 = Real.pi / 8 by simp [witA]])
    (by simp only [groupReweightedAdj_apply, h34, ↓reduceIte]
        rw [hs34, show witA 3 4 = Real.pi / 8 by simp [witA]])
    (by simp only [groupReweightedAdj_apply, h42, ↓reduceIte]
        rw [hs42, show witA 2 4 = Real.pi / 4 by simp [witA]])
    (by simp only [groupReweightedAdj_apply, h32, ↓reduceIte]
        rw [hs32, show witA 2 3 = Real.pi / 8 by simp [witA]])
    (by simp only [groupReweightedAdj_apply, h24, ↓reduceIte]
        rw [hs24, show witA 2 4 = Real.pi / 4 by simp [witA]])
    (by simp only [groupReweightedAdj_apply, h43, ↓reduceIte]
        rw [hs43, show witA 3 4 = Real.pi / 8 by simp [witA]])
    hw24_lt

private lemma witA_C_group0_at_witR :
    rawConfidenceMatrix witA witR 0 1 = 1 / (1 + Real.pi / 8) ∧
    rawConfidenceMatrix witA witR 1 2 = 1 / (1 + Real.pi / 8) ∧
    rawConfidenceMatrix witA witR 2 0 = 1 / (1 + Real.pi / 8) := by
  have hx0 : ‖witR - witR‖ < Real.pi / 32 := by simp [Real.pi_pos]
  have hres := witR_residuals_near hx0
  have hev : ∀ {i j : Fin 5}, witA i j ≠ 0 →
      kGroupResidualMatrix witA witR 0 i j = Real.pi / 8 →
      kGroupResidualMatrix witA witR 0 i j < kGroupResidualMatrix witA witR 1 i j →
      rawConfidenceMatrix witA witR i j = 1 / (1 + Real.pi / 8) := by
    intro i j hij h0 hlt
    rw [rawConfidenceMatrix_of_ne_zero witR hij,
      kResidual_eq_of_fin2_lt (by decide : (0 : Fin 2) ≠ 1) hlt, h0]
  refine ⟨hev (by simp [witA, Real.pi_pos.ne']) (by rw [hres.1]; simp [witR]) hres.2.2.2.1,
    hev (by simp [witA, Real.pi_pos.ne']) (by rw [hres.2.1]; simp [witR]) hres.2.2.2.2.1,
    hev (by simp [witA, Real.pi_pos.ne']) (by rw [hres.2.2.1]; simp [witR]) hres.2.2.2.2.2.1⟩

private lemma witR_nhds_props :
    ∀ᶠ x : Matrix (Fin 5) (Fin 2) ℝ in 𝓝 witR,
      cycleLoss witA witR ≤ cycleLoss witA x ∧
      kUpsetLoss witA witR ≤ kUpsetLoss witA x ∧
      reweightedFixedCycleLoss witA (edgeGroupAssign witA witR) x = cycleLoss witA x := by
  have hx0 : ‖witR - witR‖ < Real.pi / 32 := by simp [Real.pi_pos]
  have hres_r := witR_residuals_near hx0
  obtain ⟨hr01, hr12, hr20, hr23, hr34, hr24⟩ := witR_assign_near hx0
  have hr10 := (edgeGroupAssign_symm witA witR 0 1).trans hr01
  have hr21 := (edgeGroupAssign_symm witA witR 1 2).trans hr12
  have hr02 := (edgeGroupAssign_symm witA witR 2 0).trans hr20
  have hr32 := (edgeGroupAssign_symm witA witR 2 3).trans hr23
  have hr43 := (edgeGroupAssign_symm witA witR 3 4).trans hr34
  have hr42 := (edgeGroupAssign_symm witA witR 2 4).trans hr24
  obtain ⟨hg0_r, _, _, _, _, _, _⟩ := witA_group0_loss_near hx0
  obtain ⟨hg1_r, _⟩ := witA_group1_at_witR
  obtain ⟨hC01_r, hC12_r, hC20_r⟩ := witA_C_group0_at_witR
  obtain ⟨hC23_r, hC34_r, hC24_r⟩ := witA_C_group1_eq_one (x := witR) (fun _ ↦ rfl)
  have hS1_r : (Real.pi / 8) * (rawConfidenceMatrix witA witR 0 1 +
      rawConfidenceMatrix witA witR 1 2 + rawConfidenceMatrix witA witR 2 0) =
      (3 * Real.pi / 8) / (1 + Real.pi / 8) := by rw [hC01_r, hC12_r, hC20_r]; ring
  have hS2_r : (Real.pi / 8) * rawConfidenceMatrix witA witR 2 3 +
      (Real.pi / 8) * rawConfidenceMatrix witA witR 3 4 +
      (Real.pi / 4) * rawConfidenceMatrix witA witR 2 4 = Real.pi / 2 := by
    rw [hC23_r, hC34_r, hC24_r]; ring
  have hM_r_01 : kResidualMatrix witA witR 0 1 = Real.pi / 8 := by
    rw [kResidual_eq_of_fin2_lt (by decide : (0 : Fin 2) ≠ 1) hres_r.2.2.2.1, hres_r.1]; simp [witR]
  have hM_r_12 : kResidualMatrix witA witR 1 2 = Real.pi / 8 := by
    rw [kResidual_eq_of_fin2_lt (by decide : (0 : Fin 2) ≠ 1) hres_r.2.2.2.2.1, hres_r.2.1]
    simp [witR]
  have hM_r_20 : kResidualMatrix witA witR 2 0 = Real.pi / 8 := by
    rw [kResidual_eq_of_fin2_lt (by decide : (0 : Fin 2) ≠ 1) hres_r.2.2.2.2.2.1, hres_r.2.2.1]
    simp [witR]
  have hr_z : kResidualMatrix witA witR 2 3 = 0 ∧ kResidualMatrix witA witR 3 4 = 0 ∧
      kResidualMatrix witA witR 2 4 = 0 := by
    have h1 : ∀ i j, witA i j ≠ 0 → rawConfidenceMatrix witA witR i j = 1 →
        kResidualMatrix witA witR i j = 0 := by
      intro i j hij hC
      rw [rawConfidenceMatrix_of_ne_zero witR hij, div_eq_one_iff_eq (by
        linarith [kResidual_nonneg witA witR i j])] at hC
      linarith
    exact ⟨h1 2 3 (by simp [witA, Real.pi_pos.ne']) hC23_r,
      h1 3 4 (by simp [witA, Real.pi_pos.ne']) hC34_r,
      h1 2 4 (by simp [witA, Real.pi_pos.ne']) hC24_r⟩
  have hsum_r : ∑ u : Fin 5, ∑ v : Fin 5, kResidualMatrix witA witR u v ^ 2 =
      kResidualMatrix witA witR 0 1 ^ 2 + kResidualMatrix witA witR 1 2 ^ 2 +
      kResidualMatrix witA witR 2 0 ^ 2 := by
    have hz : ∀ u v : Fin 5, witA u v = 0 → kResidualMatrix witA witR u v = 0 :=
      fun u v h ↦ kResidual_z witR u v h
    simp only [Fin.sum_univ_five]
    rw [hz 0 0 (by simp [witA]), hz 0 2 (by simp [witA]), hz 0 3 (by simp [witA]),
      hz 0 4 (by simp [witA]), hz 1 0 (by simp [witA]), hz 1 1 (by simp [witA]),
      hz 1 3 (by simp [witA]), hz 1 4 (by simp [witA]), hz 2 1 (by simp [witA]),
      hz 2 2 (by simp [witA]), hz 3 0 (by simp [witA]), hz 3 1 (by simp [witA]),
      hz 3 2 (by simp [witA]), hz 3 3 (by simp [witA]), hz 4 0 (by simp [witA]),
      hz 4 1 (by simp [witA]), hz 4 2 (by simp [witA]), hz 4 3 (by simp [witA]),
      hz 4 4 (by simp [witA]), hr_z.1, hr_z.2.1, hr_z.2.2]
    ring
  filter_upwards [Metric.ball_mem_nhds witR (by positivity : 0 < Real.pi / 32)] with x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hres := witR_residuals_near hx
  obtain ⟨hx01, hx12, hx20, hx23, hx34, hx24⟩ := witR_assign_near hx
  have hx10 := (edgeGroupAssign_symm witA x 0 1).trans hx01
  have hx21 := (edgeGroupAssign_symm witA x 1 2).trans hx12
  have hx02 := (edgeGroupAssign_symm witA x 2 0).trans hx20
  have hx32 := (edgeGroupAssign_symm witA x 2 3).trans hx23
  have hx43 := (edgeGroupAssign_symm witA x 3 4).trans hx34
  have hx42 := (edgeGroupAssign_symm witA x 2 4).trans hx24
  obtain ⟨hg0_x, _, _, hS2_pos, hS2_le, hS1_ge, _⟩ := witA_group0_loss_near hx
  have hratio_le := ratio_mono_of_le (by positivity : 0 < (3 * Real.pi / 8) / (1 + Real.pi / 8))
    (by positivity : 0 < Real.pi / 2) hS2_pos hS1_ge hS2_le
  have hg0_le : groupCycleLoss witA witR 0 ≤ groupCycleLoss witA x 0 := by
    rw [hg0_r, hg0_x, hS1_r, hS2_r]; exact mul_le_mul_of_nonneg_left hratio_le (by positivity)
  have hg1_le : groupCycleLoss witA witR 1 ≤ groupCycleLoss witA x 1 := by
    rw [hg1_r, groupCycleLoss_def]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ circleDist_nonneg _) (Nat.cast_nonneg _)
  have hcyc_le : cycleLoss witA witR ≤ cycleLoss witA x := by
    rw [cycleLoss_def, cycleLoss_def, Fin.sum_univ_two, Fin.sum_univ_two]; linarith
  have hupset_le : kUpsetLoss witA witR ≤ kUpsetLoss witA x := by
    have hM01 := kResidual_eq_of_fin2_lt (by decide : (0 : Fin 2) ≠ 1) hres.2.2.2.1
    have hM12 := kResidual_eq_of_fin2_lt (by decide : (0 : Fin 2) ≠ 1) hres.2.2.2.2.1
    have hM20 := kResidual_eq_of_fin2_lt (by decide : (0 : Fin 2) ≠ 1) hres.2.2.2.2.2.1
    have hsum_res : kResidualMatrix witA x 0 1 + kResidualMatrix witA x 1 2 +
        kResidualMatrix witA x 2 0 = 3 * (Real.pi / 8) := by
      rw [hM01, hM12, hM20, hres.1, hres.2.1, hres.2.2.1]; ring
    have h01_sq : kResidualMatrix witA witR 0 1 ^ 2 + kResidualMatrix witA witR 1 2 ^ 2 +
        kResidualMatrix witA witR 2 0 ^ 2 ≤
        kResidualMatrix witA x 0 1 ^ 2 + kResidualMatrix witA x 1 2 ^ 2 +
        kResidualMatrix witA x 2 0 ^ 2 := by
      rw [hM_r_01, hM_r_12, hM_r_20]
      linarith [sum_sq_three_min_of_sum (kResidualMatrix witA x 0 1) (kResidualMatrix witA x 1 2)
        (kResidualMatrix witA x 2 0) (Real.pi / 8) hsum_res]
    have hsum_x : kResidualMatrix witA x 0 1 ^ 2 + kResidualMatrix witA x 1 2 ^ 2 +
        kResidualMatrix witA x 2 0 ^ 2 ≤
        ∑ u : Fin 5, ∑ v : Fin 5, kResidualMatrix witA x u v ^ 2 := by
      rw [← Fintype.sum_prod_type']
      have hsub : ({(0, 1), (1, 2), (2, 0)} : Finset (Fin 5 × Fin 5)) ⊆ Finset.univ :=
        Finset.subset_univ _
      have hs := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun p : Fin 5 × Fin 5 ↦ kResidualMatrix witA x p.1 p.2 ^ 2) hsub
        (fun _ _ _ ↦ sq_nonneg _)
      simpa [Finset.sum_insert, Finset.sum_singleton, add_assoc] using hs
    rw [kUpsetLoss_def, kUpsetLoss_def, witA_nonzeroCount]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact frobenius_norm_le_of_sq_sum_le (kResidualMatrix witA witR) (kResidualMatrix witA x)
      (hsum_r.symm ▸ h01_sq.trans hsum_x)
  have hrew_eq : reweightedFixedCycleLoss witA (edgeGroupAssign witA witR) x =
      cycleLoss witA x := by
    rw [reweightedFixedCycleLoss_def, cycleLoss_def]
    congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [reweightedFixedGroupCycleLoss_def, groupCycleLoss_def, groupTriangles_def]
    have hadj : reweightedFixedGroupAdj witA (edgeGroupAssign witA witR) x l =
        groupReweightedAdj witA x l := by
      have heq_g : ∀ u v : Fin 5, witA u v ≠ 0 ∨ witA v u ≠ 0 →
          edgeGroupAssign witA witR u v = edgeGroupAssign witA x u v := by
        intro u v huv
        rcases fin5_cases u with rfl|rfl|rfl|rfl|rfl <;>
          rcases fin5_cases v with rfl|rfl|rfl|rfl|rfl
        all_goals first
          | (simp [witA] at huv; done)
          | exact hr01.trans hx01.symm | exact hr10.trans hx10.symm
          | exact hr12.trans hx12.symm | exact hr21.trans hx21.symm
          | exact hr20.trans hx20.symm | exact hr02.trans hx02.symm
          | exact hr23.trans hx23.symm | exact hr32.trans hx32.symm
          | exact hr34.trans hx34.symm | exact hr43.trans hx43.symm
          | exact hr24.trans hx24.symm | exact hr42.trans hx42.symm
      ext u v
      rw [reweightedFixedGroupAdj_apply, groupReweightedAdj_apply]
      by_cases huv : witA u v = 0 ∧ witA v u = 0
      · simp [huv.1, huv.2, modTwoPi_zero]
      · rw [heq_g u v (not_and_or.mp huv)]
    simp_rw [hadj, triangleAngleSum_apply]
  exact ⟨hcyc_le, hupset_le, hrew_eq⟩

private lemma witA_cycleLoss_nonconst :
    ∀ U ∈ 𝓝 witR, ∃ x ∈ U, cycleLoss witA x ≠ cycleLoss witA witR := by
  intro U hU
  let d : Matrix (Fin 5) (Fin 2) ℝ := Matrix.of fun i l ↦ if i = 0 ∧ l = 0 then 1 else 0
  have hcont : Continuous fun t : ℝ ↦ witR + t • d :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hU' : U ∈ 𝓝 (witR + (0 : ℝ) • d) := by simpa using hU
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), witR + t • d ∈ U :=
    nhdsWithin_le_nhds (hcont.tendsto 0 hU')
  obtain ⟨t, hx_U, ht0, ht_lt⟩ :=
    (hev.and (Ioo_mem_nhdsGT (by positivity : 0 < Real.pi / 32))).exists
  let x : Matrix (Fin 5) (Fin 2) ℝ := witR + t • d
  have hd_norm : ‖d‖ = 1 := by
    rw [Matrix.frobenius_norm_def]
    have hd0 : ∀ i : Fin 5, ∀ l : Fin 2, ‖d i l‖ ^ (2 : ℝ) =
        if i = 0 ∧ l = 0 then 1 else 0 := fun i l ↦ by
      by_cases h : i = 0 ∧ l = 0 <;> simp [d, h]
    have hs : ∑ i : Fin 5, ∑ l : Fin 2, ‖d i l‖ ^ (2 : ℝ) = (1 : ℝ) := by
      simp_rw [hd0]; simp only [Fin.sum_univ_five, Fin.sum_univ_two]; norm_num
    rw [hs]; norm_num
  have hx_norm : ‖x - witR‖ = t := by
    rw [show x - witR = t • d by simp [x], norm_smul, Real.norm_of_nonneg ht0.le, hd_norm, mul_one]
  have hx_ball : ‖x - witR‖ < Real.pi / 32 := hx_norm ▸ ht_lt
  have hx0 : ‖witR - witR‖ < Real.pi / 32 := by simp [Real.pi_pos]
  obtain ⟨hg0_r, _, _, _, _, _, _⟩ := witA_group0_loss_near hx0
  obtain ⟨hg1_r, _⟩ := witA_group1_at_witR
  obtain ⟨hg0_x, _, _, _, _, _, hS1_gt⟩ := witA_group0_loss_near hx_ball
  have hx00 : x 0 0 = Real.pi + t := by
    simp only [x, d, witR, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    norm_num
  have hx10 : x 1 0 = Real.pi := by
    simp only [x, d, witR, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    norm_num
  have hx00_ne : x 0 0 ≠ x 1 0 := by linarith
  have hS1_strict := hS1_gt hx00_ne
  have hcol : ∀ i : Fin 5, x i 1 = witR i 1 := fun i ↦ by simp [x, d]
  obtain ⟨hC23_x, hC34_x, hC24_x⟩ := witA_C_group1_eq_one hcol
  obtain ⟨hC23_r, hC34_r, hC24_r⟩ := witA_C_group1_eq_one (x := witR) (fun _ ↦ rfl)
  obtain ⟨hC01_r, hC12_r, hC20_r⟩ := witA_C_group0_at_witR
  have hS2_x : (Real.pi / 8) * rawConfidenceMatrix witA x 2 3 +
      (Real.pi / 8) * rawConfidenceMatrix witA x 3 4 +
      (Real.pi / 4) * rawConfidenceMatrix witA x 2 4 = Real.pi / 2 := by
    rw [hC23_x, hC34_x, hC24_x]; ring
  have hS2_r : (Real.pi / 8) * rawConfidenceMatrix witA witR 2 3 +
      (Real.pi / 8) * rawConfidenceMatrix witA witR 3 4 +
      (Real.pi / 4) * rawConfidenceMatrix witA witR 2 4 = Real.pi / 2 := by
    rw [hC23_r, hC34_r, hC24_r]; ring
  have hS1_r : (Real.pi / 8) * (rawConfidenceMatrix witA witR 0 1 +
      rawConfidenceMatrix witA witR 1 2 + rawConfidenceMatrix witA witR 2 0) =
      (3 * Real.pi / 8) / (1 + Real.pi / 8) := by rw [hC01_r, hC12_r, hC20_r]; ring
  have hg0_lt : groupCycleLoss witA witR 0 < groupCycleLoss witA x 0 := by
    rw [hg0_r, hg0_x, hS1_r, hS2_r, hS2_x]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  have hg1_ge : 0 ≤ groupCycleLoss witA x 1 := by
    rw [groupCycleLoss_def]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ circleDist_nonneg _) (Nat.cast_nonneg _)
  refine ⟨x, hx_U, ne_of_gt ?_⟩
  rw [cycleLoss_def, cycleLoss_def, Fin.sum_univ_two, Fin.sum_univ_two]
  linarith

/-- Joint non-vacuity witness for `prop_sol_cycleLoss_*`, `prop_sol_kUpset_add_cycleLoss_*`, and the
`reweightedFixedCycleLoss` stationarity theorems (`ICLR2024.tex:487-495`): on `n = 5` nodes and
`k = 2` groups, `(witA, witR)` satisfies `IsOffsetAdjacency witA`, `0 < nonzeroCount witA`,
`∀ i j, witA i j < 2π / (1 + π)`, `witR ∈ kAngularBox 5 2`, `IsStrictEdgeGroupAssign witA witR`,
nonempty active triangles in **both** groups (`∀ l : Fin 2, (groupTriangles witA witR l).Nonempty`),
`0 < kUpsetLoss witA witR`, and `0 < cycleLoss witA witR`, exhibits genuine non-constant
`r`-dependence (`∀ U ∈ 𝓝 witR, ∃ x ∈ U, cycleLoss witA x ≠ cycleLoss witA witR`), and is
simultaneously a genuine unconstrained and box-constrained local minimizer of `cycleLoss witA`,
`kUpsetLoss witA + cycleLoss witA`, `reweightedFixedCycleLoss witA (edgeGroupAssign witA witR)`,
and `kUpsetLoss witA + reweightedFixedCycleLoss witA (edgeGroupAssign witA witR)`. -/
theorem exists_joint_witness_prop_sol_cycleLoss :
    ∃ (A : Matrix (Fin 5) (Fin 5) ℝ) (r : Matrix (Fin 5) (Fin 2) ℝ),
      IsOffsetAdjacency A ∧ 0 < nonzeroCount A ∧
      (∀ i j : Fin 5, A i j < 2 * Real.pi / (1 + Real.pi)) ∧
      r ∈ kAngularBox 5 2 ∧ IsStrictEdgeGroupAssign A r ∧
      (∀ l : Fin 2, (groupTriangles A r l).Nonempty) ∧
      0 < kUpsetLoss A r ∧ 0 < cycleLoss A r ∧
      (∀ U ∈ 𝓝 r, ∃ x ∈ U, cycleLoss A x ≠ cycleLoss A r) ∧
      IsLocalMin (cycleLoss A) r ∧
      IsLocalMinOn (cycleLoss A) (kAngularBox 5 2) r ∧
      IsLocalMin (fun x : Matrix (Fin 5) (Fin 2) ℝ ↦ kUpsetLoss A x + cycleLoss A x) r ∧
      IsLocalMinOn (fun x : Matrix (Fin 5) (Fin 2) ℝ ↦ kUpsetLoss A x + cycleLoss A x)
        (kAngularBox 5 2) r ∧
      IsLocalMin (reweightedFixedCycleLoss A (edgeGroupAssign A r)) r ∧
      IsLocalMin (fun x : Matrix (Fin 5) (Fin 2) ℝ ↦
        kUpsetLoss A x + reweightedFixedCycleLoss A (edgeGroupAssign A r) x) r := by
  have hx0 : ‖witR - witR‖ < Real.pi / 32 := by simp [Real.pi_pos]
  have hres := witR_residuals_near hx0
  obtain ⟨h01, h12, h20, h23, h34, h24⟩ := witR_assign_near hx0
  obtain ⟨hg0_r, hne0, _, _, _, _, _⟩ := witA_group0_loss_near hx0
  obtain ⟨hg1_r, hne1⟩ := witA_group1_at_witR
  have hball := witR_nhds_props
  have hrew_r : reweightedFixedCycleLoss witA (edgeGroupAssign witA witR) witR =
      cycleLoss witA witR := hball.self_of_nhds.2.2
  have hs01 := strict_fin2_pair_of_lt (by decide : (0 : Fin 2) ≠ 1) (by simp [witA])
    hres.2.2.2.1 h01
  have hs12 := strict_fin2_pair_of_lt (by decide : (0 : Fin 2) ≠ 1) (by simp [witA])
    hres.2.2.2.2.1 h12
  have hs20 := strict_fin2_pair_of_lt (by decide : (0 : Fin 2) ≠ 1) (by simp [witA])
    hres.2.2.2.2.2.1 h20
  have hs23 := strict_fin2_pair_of_lt (by decide : (1 : Fin 2) ≠ 0) (by simp [witA])
    hres.2.2.2.2.2.2.1 h23
  have hs34 := strict_fin2_pair_of_lt (by decide : (1 : Fin 2) ≠ 0) (by simp [witA])
    hres.2.2.2.2.2.2.2.1 h34
  have hs24 := strict_fin2_pair_of_lt (by decide : (1 : Fin 2) ≠ 0) (by simp [witA])
    hres.2.2.2.2.2.2.2.2 h24
  refine ⟨witA, witR, witA_isOffsetAdjacency, by rw [witA_nonzeroCount]; omega, witA_small,
    witR_mem_box, ?_, ?_, ?_, ?_, witA_cycleLoss_nonconst, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isStrictEdgeGroupAssign_iff]
    intro i j hact l hl
    rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;>
      rcases fin5_cases j with rfl|rfl|rfl|rfl|rfl <;>
      simp [witA] at hact
    · exact hs01.1 l hl
    · exact hs20.2 l hl
    · exact hs01.2 l hl
    · exact hs12.1 l hl
    · exact hs20.1 l hl
    · exact hs12.2 l hl
    · exact hs23.1 l hl
    · exact hs24.1 l hl
    · exact hs23.2 l hl
    · exact hs34.1 l hl
    · exact hs24.2 l hl
    · exact hs34.2 l hl
  · intro l; rcases fin2_cases l with rfl | rfl <;> [exact hne0; exact hne1]
  · rw [kUpsetLoss_def, witA_nonzeroCount]
    refine div_pos ?_ (by positivity)
    rw [norm_pos_iff]; intro hzero
    have hz01 : kResidualMatrix witA witR 0 1 = 0 := by
      have := congr_fun (congr_fun hzero 0) 1; simpa using this
    have hmin01 : kResidualMatrix witA witR 0 1 = Real.pi / 8 := by
      rw [kResidual_eq_of_fin2_lt (by decide : (0 : Fin 2) ≠ 1) hres.2.2.2.1, hres.1]; simp [witR]
    linarith [Real.pi_pos, hz01, hmin01]
  · rw [cycleLoss_def, Fin.sum_univ_two, hg0_r, hg1_r, add_zero]; positivity
  · exact hball.mono fun x hx ↦ hx.1
  · exact nhdsWithin_le_nhds (hball.mono fun x hx ↦ hx.1)
  · exact hball.mono fun x hx ↦ by dsimp only; linarith [hx.1, hx.2.1]
  · exact nhdsWithin_le_nhds (hball.mono fun x hx ↦ by dsimp only; linarith [hx.1, hx.2.1])
  · exact hball.mono fun x hx ↦ by rw [hrew_r, hx.2.2]; exact hx.1
  · exact hball.mono fun x hx ↦ by dsimp only; rw [hrew_r, hx.2.2]; linarith [hx.1, hx.2.1]

/-! ### 3. `n = 5, k = 2` Tie-Jump Counterexamples for `unweightedCycleLoss` and `cycleLoss` -/

/-- Counterexample showing that without `IsStrictEdgeGroupAssign`, Proposition 1 / Appendix A.1
(`ICLR2024.tex:487-495`) fails for `unweightedCycleLoss A`: on `n = 5` nodes and `k = 2` groups,
`tie5R ∈ kAngularBox 5 2` is an unconstrained and box-constrained global minimizer of
`unweightedCycleLoss tie5A` (with value `0`) whose active triangle sets are nonempty in **both**
groups across a neighborhood of `tie5R` (avoiding any `0 / 0` division), yet `tie5R` fails both
unconstrained and `kAngularBox 5 2`-constrained directional stationarity due to a tie jump along
`tie5D`. -/
theorem not_prop_sol_unweightedCycleLoss_counterexample :
    ∃ (A : Matrix (Fin 5) (Fin 5) ℝ) (r : Matrix (Fin 5) (Fin 2) ℝ),
      IsOffsetAdjacency A ∧ 0 < nonzeroCount A ∧ r ∈ kAngularBox 5 2 ∧
      ¬ IsStrictEdgeGroupAssign A r ∧
      (∀ l : Fin 2, (activeTriangles (unweightedGroupAdj A r l)).Nonempty) ∧
      (∀ᶠ x : Matrix (Fin 5) (Fin 2) ℝ in 𝓝 r,
        ∀ l : Fin 2, (activeTriangles (unweightedGroupAdj A x l)).Nonempty) ∧
      unweightedCycleLoss A r = 0 ∧
      IsMinOn (unweightedCycleLoss A) Set.univ r ∧
      IsLocalMin (unweightedCycleLoss A) r ∧
      IsLocalMinOn (unweightedCycleLoss A) (kAngularBox 5 2) r ∧
      ¬ VariationalAnalysis.IsDirStationary (unweightedCycleLoss A) r ∧
      ¬ VariationalAnalysis.IsDirStationaryOn (unweightedCycleLoss A) (kAngularBox 5 2) r := by
  have hmin : IsMinOn (unweightedCycleLoss tie5A) Set.univ tie5R := fun x _ ↦
    tie5R_unweighted_zero_at_r.symm ▸ unweightedCycleLoss_nonneg tie5A x
  have hloc : IsLocalMin (unweightedCycleLoss tie5A) tie5R :=
    Filter.Eventually.of_forall fun x ↦
      tie5R_unweighted_zero_at_r.symm ▸ unweightedCycleLoss_nonneg tie5A x
  have hnojump :
      ¬ ∃ v : ℝ, VariationalAnalysis.HasRightDirDerivAt (unweightedCycleLoss tie5A)
        tie5R tie5D v :=
    not_hasRightDirDerivAt_of_jump (by positivity : 0 < Real.pi / 2000)
      (by positivity : 0 < Real.pi / 32) fun t ht ↦ by
        rw [tie5R_unweighted_zero_at_r, zero_add]
        exact tie5R_unweighted_jump_on_ray t ht
  refine ⟨tie5A, tie5R, tie5A_isOffsetAdjacency, tie5A_nonzeroCount_pos, tie5R_mem_box,
    tie5R_not_strict, tie5R_unweighted_active_near.self_of_nhds, tie5R_unweighted_active_near,
    tie5R_unweighted_zero_at_r, hmin, hloc, nhdsWithin_le_nhds hloc, ?_, ?_⟩
  · intro hstat
    rw [VariationalAnalysis.isDirStationary_iff] at hstat
    obtain ⟨v, hv, _⟩ := hstat tie5D
    exact hnojump ⟨v, hv⟩
  · intro hstat
    rw [VariationalAnalysis.isDirStationaryOn_iff] at hstat
    obtain ⟨v, hv, _⟩ := hstat.2 tie5D tie5D_mem_feasible
    exact hnojump ⟨v, hv⟩

/-- Counterexample showing that without `IsStrictEdgeGroupAssign`, Appendix A.1 directional
stationarity (`ICLR2024.tex:487-495`) fails for the full `r`-dependent `cycleLoss A` even when
all edge weights satisfy `A i j < 2π / (1 + π)` (ruling out any `2πℤ` wraparound) and both
groups have nonempty active triangles across a neighborhood of `tie5R`. -/
theorem not_prop_sol_cycleLoss_counterexample :
    ∃ (A : Matrix (Fin 5) (Fin 5) ℝ) (r : Matrix (Fin 5) (Fin 2) ℝ),
      IsOffsetAdjacency A ∧ 0 < nonzeroCount A ∧
      (∀ i j : Fin 5, A i j < 2 * Real.pi / (1 + Real.pi)) ∧
      r ∈ kAngularBox 5 2 ∧ ¬ IsStrictEdgeGroupAssign A r ∧
      (∀ l : Fin 2, (groupTriangles A r l).Nonempty) ∧
      (∀ᶠ x : Matrix (Fin 5) (Fin 2) ℝ in 𝓝 r,
        ∀ l : Fin 2, (groupTriangles A x l).Nonempty) ∧
      cycleLoss A r = 0 ∧
      IsMinOn (cycleLoss A) Set.univ r ∧
      IsLocalMin (cycleLoss A) r ∧
      IsLocalMinOn (cycleLoss A) (kAngularBox 5 2) r ∧
      ¬ VariationalAnalysis.IsDirStationary (cycleLoss A) r ∧
      ¬ VariationalAnalysis.IsDirStationaryOn (cycleLoss A) (kAngularBox 5 2) r := by
  have hmin : IsMinOn (cycleLoss tie5A) Set.univ tie5R := fun x _ ↦
    tie5R_reweighted_zero_at_r.symm ▸ cycleLoss_nonneg tie5A x
  have hloc : IsLocalMin (cycleLoss tie5A) tie5R :=
    Filter.Eventually.of_forall fun x ↦
      tie5R_reweighted_zero_at_r.symm ▸ cycleLoss_nonneg tie5A x
  obtain ⟨c, hc_pos, hjump⟩ := tie5R_reweighted_jump_on_ray
  have hnojump :
      ¬ ∃ v : ℝ, VariationalAnalysis.HasRightDirDerivAt (cycleLoss tie5A) tie5R tie5D v :=
    not_hasRightDirDerivAt_of_jump hc_pos (by positivity : 0 < Real.pi / 32) fun t ht ↦ by
      rw [tie5R_reweighted_zero_at_r, zero_add]
      exact hjump t ht.1 ht.2
  refine ⟨tie5A, tie5R, tie5A_isOffsetAdjacency, tie5A_nonzeroCount_pos, tie5A_small,
    tie5R_mem_box, tie5R_not_strict, tie5R_reweighted_active_near.self_of_nhds,
    tie5R_reweighted_active_near, tie5R_reweighted_zero_at_r, hmin, hloc, nhdsWithin_le_nhds hloc,
    ?_, ?_⟩
  · intro hstat
    rw [VariationalAnalysis.isDirStationary_iff] at hstat
    obtain ⟨v, hv, _⟩ := hstat tie5D
    exact hnojump ⟨v, hv⟩
  · intro hstat
    rw [VariationalAnalysis.isDirStationaryOn_iff] at hstat
    obtain ⟨v, hv, _⟩ := hstat.2 tie5D tie5D_mem_feasible
    exact hnojump ⟨v, hv⟩

/-! ### 4. `n = 6, k = 2` Joint `kUpsetLoss + unweightedCycleLoss` Tie-Jump Counterexample -/

/-- Counterexample showing that without `IsStrictEdgeGroupAssign`, directional stationarity also
fails for the joint objective `kUpsetLoss A + unweightedCycleLoss A` on `n = 6` nodes and `k = 2`
groups: `quad6R ∈ kAngularBox 6 2` has `0 < kUpsetLoss quad6A quad6R`, nonempty active triangles
in **both** groups across a neighborhood of `quad6R` (avoiding any `0 / 0` division), and is a
genuine unconstrained and `kAngularBox 6 2`-constrained local minimizer of
`kUpsetLoss quad6A + unweightedCycleLoss quad6A`, yet fails both unconstrained and constrained
directional stationarity due to a tie jump along `quad6D`. -/
theorem not_prop_sol_kUpset_add_unweightedCycleLoss_counterexample :
    ∃ (A : Matrix (Fin 6) (Fin 6) ℝ) (r : Matrix (Fin 6) (Fin 2) ℝ),
      IsOffsetAdjacency A ∧ 0 < nonzeroCount A ∧ r ∈ kAngularBox 6 2 ∧
      ¬ IsStrictEdgeGroupAssign A r ∧
      (∀ l : Fin 2, (activeTriangles (unweightedGroupAdj A r l)).Nonempty) ∧
      (∀ᶠ x : Matrix (Fin 6) (Fin 2) ℝ in 𝓝 r,
        ∀ l : Fin 2, (activeTriangles (unweightedGroupAdj A x l)).Nonempty) ∧
      0 < kUpsetLoss A r ∧
      IsLocalMin (fun x : Matrix (Fin 6) (Fin 2) ℝ ↦
        kUpsetLoss A x + unweightedCycleLoss A x) r ∧
      IsLocalMinOn (fun x : Matrix (Fin 6) (Fin 2) ℝ ↦
        kUpsetLoss A x + unweightedCycleLoss A x) (kAngularBox 6 2) r ∧
      ¬ VariationalAnalysis.IsDirStationary
        (fun x : Matrix (Fin 6) (Fin 2) ℝ ↦ kUpsetLoss A x + unweightedCycleLoss A x) r ∧
      ¬ VariationalAnalysis.IsDirStationaryOn
        (fun x : Matrix (Fin 6) (Fin 2) ℝ ↦ kUpsetLoss A x + unweightedCycleLoss A x)
        (kAngularBox 6 2) r := by
  have hmin : IsLocalMin (fun x : Matrix (Fin 6) (Fin 2) ℝ ↦
      kUpsetLoss quad6A x + unweightedCycleLoss quad6A x) quad6R := by
    filter_upwards [quad6R_kUpsetLoss_min_near] with x hx
    linarith [quad6R_unweighted_zero_at_r, unweightedCycleLoss_nonneg quad6A x]
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp quad6R_kUpsetLoss_min_near
  have hnojump :
      ¬ ∃ v : ℝ, VariationalAnalysis.HasRightDirDerivAt
        (fun x : Matrix (Fin 6) (Fin 2) ℝ ↦ kUpsetLoss quad6A x + unweightedCycleLoss quad6A x)
        quad6R quad6D v := by
    refine not_hasRightDirDerivAt_of_jump (by positivity : 0 < Real.pi / 864)
      (lt_min hε (by positivity : 0 < Real.pi / 32)) fun t ht ↦ ?_
    have ht_eps : dist (quad6R + t • quad6D) quad6R < ε := by
      rw [dist_eq_norm, show (quad6R + t • quad6D) - quad6R = t • quad6D by simp,
        norm_smul, Real.norm_of_nonneg ht.1.le, quad6D_norm_one, mul_one]
      exact lt_of_lt_of_le ht.2 (min_le_left _ _)
    have hup := hball ht_eps
    have hcy := quad6R_unweighted_jump_on_ray t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
    linarith [quad6R_unweighted_zero_at_r]
  refine ⟨quad6A, quad6R, quad6A_isOffsetAdjacency, by rw [quad6A_nonzeroCount]; omega,
    quad6R_mem_box, quad6R_not_strict, quad6R_unweighted_active_near.self_of_nhds,
    quad6R_unweighted_active_near, quad6R_kUpsetLoss_pos, hmin, nhdsWithin_le_nhds hmin, ?_, ?_⟩
  · intro hstat
    rw [VariationalAnalysis.isDirStationary_iff] at hstat
    obtain ⟨v, hv, _⟩ := hstat quad6D
    exact hnojump ⟨v, hv⟩
  · intro hstat
    rw [VariationalAnalysis.isDirStationaryOn_iff] at hstat
    obtain ⟨v, hv, _⟩ := hstat.2 quad6D quad6D_mem_feasible
    exact hnojump ⟨v, hv⟩

end Papers.arxiv_2310_05842
