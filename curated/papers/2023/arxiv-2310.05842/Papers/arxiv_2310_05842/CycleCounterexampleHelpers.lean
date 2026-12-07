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
import Papers.arxiv_2310_05842.LossStationarity

/-!
# `n = 5, k = 2` Tie-Jump Construction for `CycleWitnesses` (`arXiv:2310.05842v1`)

Internal helper definitions and neighborhood/ray estimates (`tie5A` / `tie5R` / `tie5D`) supporting
the `n = 5, k = 2` tie-jump counterexamples for `unweightedCycleLoss` and `cycleLoss` in
`Papers.arxiv_2310_05842.CycleWitnesses`, maintaining nonempty active triangles in both groups
across a neighborhood of `tie5R`.
-/

public section

namespace Papers.arxiv_2310_05842

open Filter Set
open scoped BigOperators Matrix Matrix.Norms.Frobenius Topology NNReal

/-! ### 1. Shared Local Helpers -/

private lemma circleDist_of_mem_Icc_zero_pi_c {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) Real.pi) :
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

private lemma circleDist_of_mem_Icc_neg_pi_zero_c {w : ℝ} (hw : w ∈ Set.Icc (-Real.pi) 0) :
    circleDist w = -w := by
  rw [← circleDist_neg]
  exact circleDist_of_mem_Icc_zero_pi_c ⟨by linarith [hw.2], by linarith [hw.1]⟩

private lemma circleDist_ge_sub_c {x y : ℝ} : circleDist y - |x - y| ≤ circleDist x := by
  have h := (lipschitzWith_iff_dist_le_mul.mp lipschitzWith_one_circleDist) x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
  linarith [(abs_le.mp h).1]

private lemma circleDist_le_add_c {x y : ℝ} : circleDist x ≤ circleDist y + |x - y| := by
  have h := (lipschitzWith_iff_dist_le_mul.mp lipschitzWith_one_circleDist) x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
  linarith [(abs_le.mp h).2]

private lemma modTwoPi_neg_of_Ioo_c {w : ℝ} (hw0 : 0 < w) (hw2pi : w < 2 * Real.pi) :
    modTwoPi (-w) = 2 * Real.pi - w := by
  have hper := modTwoPi_periodic (-w) 1
  rw [Int.cast_one, one_mul, show -w + 2 * Real.pi = 2 * Real.pi - w by ring] at hper
  rw [← hper]
  exact modTwoPi_eq_self ⟨by linarith, by linarith⟩

private lemma fin2_cases_c (x : Fin 2) : x = 0 ∨ x = 1 := by revert x; decide

private lemma fin5_cases_c (x : Fin 5) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  revert x; decide

private lemma fin6_cases_c (x : Fin 6) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
  revert x; decide

private lemma edgeGroupAssign_fin2_eq_zero_of_le_c {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin 2) ℝ) (i j : Fin n)
    (hle : kGroupResidualMatrix A r 0 i j + kGroupResidualMatrix A r 0 j i ≤
      kGroupResidualMatrix A r 1 i j + kGroupResidualMatrix A r 1 j i) :
    edgeGroupAssign A r i j = 0 := by
  refine edgeGroupAssign_eq_of_le A r i j (fun l ↦ ?_) (fun l hl ↦ by omega)
  rcases fin2_cases_c l with rfl | rfl <;> [exact le_refl _; exact hle]

private lemma edgeGroupAssign_fin2_eq_one_of_lt_c {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin 2) ℝ) (i j : Fin n)
    (hlt : kGroupResidualMatrix A r 1 i j + kGroupResidualMatrix A r 1 j i <
      kGroupResidualMatrix A r 0 i j + kGroupResidualMatrix A r 0 j i) :
    edgeGroupAssign A r i j = 1 := by
  have hle := edgeGroupAssign_score_le A r i j 1
  have hne : edgeGroupAssign A r i j ≠ 0 := fun h ↦ by rw [h] at hle; linarith
  have h0 : (edgeGroupAssign A r i j).val ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
  have hlt2 := (edgeGroupAssign A r i j).isLt
  exact Fin.ext (by omega)

private lemma kGroupResidual_nz_c {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) (l : Fin k) (i j : Fin n) (h : A i j ≠ 0) :
    kGroupResidualMatrix A r l i j = circleDist (r i l - r j l - A i j) := by
  rw [kGroupResidualMatrix_apply, residualMatrix_of_ne_zero_eq_circleDist _ h]

private lemma kGroupResidual_z_c {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (r : Matrix (Fin n) (Fin k) ℝ) (l : Fin k) (i j : Fin n) (h : A i j = 0) :
    kGroupResidualMatrix A r l i j = 0 := by
  rw [kGroupResidualMatrix_apply, residualMatrix_of_eq_zero _ h]

private lemma kGroupResidual_nonneg_c {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) (l : Fin k) (i j : Fin n) :
    0 ≤ kGroupResidualMatrix A r l i j := by
  by_cases h : A i j = 0
  · rw [kGroupResidual_z_c r l i j h]
  · rw [kGroupResidual_nz_c A r l i j h]; exact circleDist_nonneg _

private lemma kResidual_z_c {n k : ℕ} [NeZero k] {A : Matrix (Fin n) (Fin n) ℝ}
    (r : Matrix (Fin n) (Fin k) ℝ) (i j : Fin n) (h : A i j = 0) :
    kResidualMatrix A r i j = 0 := by
  rw [kResidualMatrix_apply]
  exact le_antisymm
    ((Finset.inf'_le _ (Finset.mem_univ 0)).trans (by rw [kGroupResidual_z_c r 0 i j h]))
    (Finset.le_inf' _ _ fun l _ ↦ by rw [kGroupResidual_z_c r l i j h])

private lemma kResidual_nonneg_c {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) (i j : Fin n) : 0 ≤ kResidualMatrix A r i j := by
  rw [kResidualMatrix_apply, Finset.le_inf'_iff]
  intro l _; exact kGroupResidual_nonneg_c A r l i j

private lemma kGroupResidual_near_bounds_c {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {r x : Matrix (Fin n) (Fin k) ℝ} {δ : ℝ} (hx : ‖x - r‖ < δ)
    {i j : Fin n} (l : Fin k) (hij : A i j ≠ 0) :
    circleDist (r i l - r j l - A i j) - 2 * δ < kGroupResidualMatrix A x l i j ∧
      kGroupResidualMatrix A x l i j < circleDist (r i l - r j l - A i j) + 2 * δ := by
  have hi := abs_lt.mp <| lt_of_le_of_lt
    (by simpa [Matrix.sub_apply, Real.norm_eq_abs] using
      Matrix.norm_apply_le_frobenius_norm (x - r) i l) hx
  have hj := abs_lt.mp <| lt_of_le_of_lt
    (by simpa [Matrix.sub_apply, Real.norm_eq_abs] using
      Matrix.norm_apply_le_frobenius_norm (x - r) j l) hx
  have habs : |(x i l - x j l - A i j) - (r i l - r j l - A i j)| < 2 * δ :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [kGroupResidual_nz_c A x l i j hij]
  exact ⟨by
    linarith [circleDist_ge_sub_c (x := x i l - x j l - A i j) (y := r i l - r j l - A i j)],
    by
    linarith [circleDist_le_add_c (x := x i l - x j l - A i j) (y := r i l - r j l - A i j)]⟩

private lemma kResidual_eq_of_fin2_lt_c {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {x : Matrix (Fin n) (Fin 2) ℝ} {i j : Fin n} {l₀ l₁ : Fin 2} (hne : l₀ ≠ l₁)
    (hlt : kGroupResidualMatrix A x l₀ i j < kGroupResidualMatrix A x l₁ i j) :
    kResidualMatrix A x i j = kGroupResidualMatrix A x l₀ i j := by
  rw [kResidualMatrix_apply]
  refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ l₀)) (Finset.le_inf' _ _ fun l _ ↦ ?_)
  rcases fin2_cases_c l₀ with rfl | rfl <;> rcases fin2_cases_c l₁ with rfl | rfl <;>
    rcases fin2_cases_c l with rfl | rfl
  all_goals first | exact absurd rfl hne | exact le_rfl | exact hlt.le

private lemma activeTriangles_edges_ne_zero_c {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    {a b c : Fin n} (ht : (a, b, c) ∈ activeTriangles B) :
    B a b ≠ 0 ∧ B b c ≠ 0 ∧ B c a ≠ 0 := by
  rw [mem_activeTriangles_iff] at ht
  dsimp only at ht
  refine ⟨fun h ↦ by simp [h] at ht, fun h ↦ by simp [h] at ht, fun h ↦ by simp [h] at ht⟩

private lemma activeTriangles_ne_of_pendant_c {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    {p q : Fin n} (hdiag : B q q = 0)
    (hp : ∀ u : Fin n, B p u ≠ 0 ∨ B u p ≠ 0 → u = q)
    {a b c : Fin n} (ht : (a, b, c) ∈ activeTriangles B) :
    a ≠ p ∧ b ≠ p ∧ c ≠ p := by
  obtain ⟨hab, hbc, hca⟩ := activeTriangles_edges_ne_zero_c ht
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; have hb := hp b (.inl hab); have hc := hp c (.inr hca)
    subst hb; subst hc; exact hbc hdiag
  · rintro rfl; have hc := hp c (.inl hbc); have ha := hp a (.inr hab)
    subst hc; subst ha; exact hca hdiag
  · rintro rfl; have ha := hp a (.inl hca); have hb := hp b (.inr hbc)
    subst ha; subst hb; exact hab hdiag

private lemma activeTriangles_sum_on_verts_c {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    {i₀ i₁ i₂ : Fin n} (hdiag : ∀ i : Fin n, B i i = 0)
    {a b c : Fin n} (ht : (a, b, c) ∈ activeTriangles B)
    (ha : a = i₀ ∨ a = i₁ ∨ a = i₂)
    (hb : b = i₀ ∨ b = i₁ ∨ b = i₂)
    (hc : c = i₀ ∨ c = i₁ ∨ c = i₂) :
    B a b + B b c + B c a = B i₀ i₁ + B i₁ i₂ + B i₂ i₀ ∨
      B a b + B b c + B c a = B i₁ i₀ + B i₀ i₂ + B i₂ i₁ := by
  obtain ⟨hab, hbc, hca⟩ := activeTriangles_edges_ne_zero_c ht
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;>
    first
      | exact absurd (hdiag _) hab
      | exact absurd (hdiag _) hbc
      | exact absurd (hdiag _) hca
      | (left; ring1)
      | (right; ring1)

private lemma activeTriangles_zero_of_noiseless_verts_c {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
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
    rcases activeTriangles_sum_on_verts_c hdiag hq ha hb hc with h | h <;> rw [h]
    · rw [hB01, hB12, hB20, show w01 + w12 + (2 * Real.pi - w02) = 2 * Real.pi by linarith]
      simpa using circleDist_periodic (0 : ℝ) 1
    · rw [hB10, hB02, hB21,
        show (2 * Real.pi - w01) + w02 + (2 * Real.pi - w12) = 2 * (2 * Real.pi) by linarith]
      simpa using circleDist_periodic (0 : ℝ) 2
  exact ⟨by rw [Finset.sum_eq_zero hall, zero_div], hne⟩

private lemma reweightedAdj_pos_of_pos_c {n k : ℕ} [NeZero k] {A : Matrix (Fin n) (Fin n) ℝ}
    (hnonneg : ∀ i j : Fin n, 0 ≤ A i j) (hpos : ∃ i j : Fin n, 0 < A i j)
    (x : Matrix (Fin n) (Fin k) ℝ) {i j : Fin n} (hij : 0 < A i j) :
    0 < reweightedAdj A x i j := by
  rw [reweightedAdj_apply, normConfidenceMatrix_apply]
  obtain ⟨u₀, v₀, huv⟩ := hpos
  have hnum : 0 < ∑ u : Fin n, ∑ v : Fin n, A u v :=
    Finset.sum_pos' (fun u _ ↦ Finset.sum_nonneg fun v _ ↦ hnonneg u v)
      ⟨u₀, Finset.mem_univ _, Finset.sum_pos' (fun v _ ↦ hnonneg u₀ v)
        ⟨v₀, Finset.mem_univ _, huv⟩⟩
  have hC : 0 < rawConfidenceMatrix A x i j := by
    rw [rawConfidenceMatrix_of_ne_zero x hij.ne']
    exact div_pos zero_lt_one (by linarith [kResidual_nonneg_c A x i j])
  exact mul_pos hij (mul_pos hC
    (div_pos hnum (rawConfidenceMatrix_denom_pos x hnonneg ⟨u₀, v₀, huv⟩)))

private lemma reweightedSkewAdj_zero_of_zero_c {n k : ℕ} [NeZero k]
    {A : Matrix (Fin n) (Fin n) ℝ} (x : Matrix (Fin n) (Fin k) ℝ) {i j : Fin n}
    (hij : A i j = 0) (hji : A j i = 0) :
    reweightedSkewAdj A x i j = 0 := by
  simp [reweightedSkewAdj_apply, reweightedAdj_apply, hij, hji]

private lemma unweightedSkewAdj_zero_of_zero_c {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {i j : Fin n} (hij : A i j = 0) (hji : A j i = 0) :
    unweightedSkewAdj A i j = 0 := by
  simp [unweightedSkewAdj_apply, hij, hji]

private lemma fixedGroupAdj_edgeGroupAssign_c {n k : ℕ} [NeZero k]
    (A : Matrix (Fin n) (Fin n) ℝ) (r : Matrix (Fin n) (Fin k) ℝ) (l : Fin k) :
    fixedGroupAdj A (edgeGroupAssign A r) l = unweightedGroupAdj A r l := by
  ext i j; simp [fixedGroupAdj_apply, unweightedGroupAdj_apply]

private lemma frobenius_norm_le_of_sq_sum_le_c {m n : Type*} [Fintype m] [Fintype n]
    (M N : Matrix m n ℝ) (h : ∑ i, ∑ j, M i j ^ 2 ≤ ∑ i, ∑ j, N i j ^ 2) :
    ‖M‖ ≤ ‖N‖ := by
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
  exact Real.rpow_le_rpow
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
    (by simpa [Real.norm_eq_abs, sq_abs] using h) (by norm_num)

/-! ### 2. `n = 5, k = 2` Tie-Jump Construction (`tie5A`, `tie5R`, `tie5D`) -/

/-- Five-node offset adjacency matrix exhibiting an edge-assignment tie jump for `cycleLoss` and
`unweightedCycleLoss` with nonempty active triangles in both groups. -/
noncomputable def tie5A : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of
    ![![0, Real.pi / 8, Real.pi / 4, Real.pi / 8, 3 * Real.pi / 8],
      ![0, 0, Real.pi / 8, 0, 0],
      ![0, 0, 0, Real.pi / 8, Real.pi / 4],
      ![0, 0, 0, 0, Real.pi / 8],
      ![0, 0, 0, 0, 0]]

/-- Five-node, two-group interior angle matrix in `kAngularBox 5 2` attaining global minimum `0`
at an assignment tie on edge `(0, 4)`. -/
noncomputable def tie5R : Matrix (Fin 5) (Fin 2) ℝ :=
  Matrix.of
    ![![Real.pi / 2, Real.pi / 2],
      ![3 * Real.pi / 8, Real.pi / 2],
      ![Real.pi / 4, Real.pi / 2],
      ![Real.pi / 4, 3 * Real.pi / 8],
      ![Real.pi / 4, Real.pi / 4]]

/-- Perturbation direction `(0, 1) ↦ 1` breaking the assignment tie of `tie5R` along
`tie5R + t • tie5D`. -/
def tie5D : Matrix (Fin 5) (Fin 2) ℝ :=
  Matrix.of fun i l ↦ if i = 0 ∧ l = 1 then 1 else 0

private lemma tie5D_apply (i : Fin 5) (l : Fin 2) :
    tie5D i l = if i = 0 ∧ l = 1 then 1 else 0 := rfl

theorem tie5A_isOffsetAdjacency : IsOffsetAdjacency tie5A := by
  rw [isOffsetAdjacency_iff, isOneSidedAdjacency_iff]
  refine ⟨⟨fun i ↦ by fin_cases i <;> simp [tie5A],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [tie5A]⟩, fun i j ↦ ?_⟩
  have hval : tie5A i j = 0 ∨ tie5A i j = Real.pi / 8 ∨ tie5A i j = Real.pi / 4 ∨
      tie5A i j = 3 * Real.pi / 8 := by
    fin_cases i <;> fin_cases j <;> simp [tie5A]
  rcases hval with h | h | h | h <;> rw [h] <;> exact ⟨by positivity, by linarith [Real.pi_pos]⟩

theorem tie5A_nonzeroCount_pos : 0 < nonzeroCount tie5A :=
  nonzeroCount_pos_iff.mpr ⟨0, 1, by simp [tie5A, Real.pi_pos.ne']⟩

theorem tie5A_small : ∀ i j : Fin 5, tie5A i j < 2 * Real.pi / (1 + Real.pi) := by
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpi1 : 0 < 1 + Real.pi := by linarith [Real.pi_pos]
  have hb38 : 3 * Real.pi / 8 < 2 * Real.pi / (1 + Real.pi) := by
    rw [lt_div_iff₀ hpi1]; nlinarith [Real.pi_pos]
  have hb14 : Real.pi / 4 < 2 * Real.pi / (1 + Real.pi) :=
    lt_trans (by linarith [Real.pi_pos]) hb38
  have hb18 : Real.pi / 8 < 2 * Real.pi / (1 + Real.pi) :=
    lt_trans (by linarith [Real.pi_pos]) hb14
  have hb0 : 0 < 2 * Real.pi / (1 + Real.pi) := div_pos Real.two_pi_pos hpi1
  intro i j; fin_cases i <;> fin_cases j <;> simp [tie5A, hb0, hb18, hb14, hb38]

theorem tie5R_mem_box : tie5R ∈ kAngularBox 5 2 := by
  rw [mem_kAngularBox_iff]; intro i l
  fin_cases i <;> fin_cases l <;> simp [tie5R] <;> constructor <;> linarith [Real.pi_pos]

theorem tie5D_mem_feasible :
    tie5D ∈ VariationalAnalysis.feasibleDirCone (kAngularBox 5 2) tie5R := by
  refine ⟨Real.pi / 4, by positivity, ?_⟩
  rw [mem_kAngularBox_iff]; intro i l
  fin_cases i <;> fin_cases l <;> simp [tie5R, tie5D] <;> constructor <;> linarith [Real.pi_pos]

private lemma tie5R_residuals_near {x : Matrix (Fin 5) (Fin 2) ℝ}
    (hx : ‖x - tie5R‖ < Real.pi / 32) :
    kGroupResidualMatrix tie5A x 0 0 1 < kGroupResidualMatrix tie5A x 1 0 1 ∧
    kGroupResidualMatrix tie5A x 0 1 2 < kGroupResidualMatrix tie5A x 1 1 2 ∧
    kGroupResidualMatrix tie5A x 0 0 2 < kGroupResidualMatrix tie5A x 1 0 2 ∧
    kGroupResidualMatrix tie5A x 1 2 3 < kGroupResidualMatrix tie5A x 0 2 3 ∧
    kGroupResidualMatrix tie5A x 1 3 4 < kGroupResidualMatrix tie5A x 0 3 4 ∧
    kGroupResidualMatrix tie5A x 1 2 4 < kGroupResidualMatrix tie5A x 0 2 4 ∧
    kGroupResidualMatrix tie5A x 1 0 3 < kGroupResidualMatrix tie5A x 0 0 3 := by
  have hpi8 : Real.pi / 8 ≠ 0 := by positivity
  have hpi4 : Real.pi / 4 ≠ 0 := by positivity
  have hbd := fun {i j : Fin 5} l hij ↦
    kGroupResidual_near_bounds_c (A := tie5A) hx (i := i) (j := j) l hij
  have b001 := hbd 0 (by simp [tie5A, hpi8] : tie5A 0 1 ≠ 0)
  have b101 := hbd 1 (by simp [tie5A, hpi8] : tie5A 0 1 ≠ 0)
  have b012 := hbd 0 (by simp [tie5A, hpi8] : tie5A 1 2 ≠ 0)
  have b112 := hbd 1 (by simp [tie5A, hpi8] : tie5A 1 2 ≠ 0)
  have b002 := hbd 0 (by simp [tie5A, hpi4] : tie5A 0 2 ≠ 0)
  have b102 := hbd 1 (by simp [tie5A, hpi4] : tie5A 0 2 ≠ 0)
  have b023 := hbd 0 (by simp [tie5A, hpi8] : tie5A 2 3 ≠ 0)
  have b123 := hbd 1 (by simp [tie5A, hpi8] : tie5A 2 3 ≠ 0)
  have b034 := hbd 0 (by simp [tie5A, hpi8] : tie5A 3 4 ≠ 0)
  have b134 := hbd 1 (by simp [tie5A, hpi8] : tie5A 3 4 ≠ 0)
  have b024 := hbd 0 (by simp [tie5A, hpi4] : tie5A 2 4 ≠ 0)
  have b124 := hbd 1 (by simp [tie5A, hpi4] : tie5A 2 4 ≠ 0)
  have b003 := hbd 0 (by simp [tie5A, hpi8] : tie5A 0 3 ≠ 0)
  have b103 := hbd 1 (by simp [tie5A, hpi8] : tie5A 0 3 ≠ 0)
  have cneg : ∀ w : ℝ, w ∈ Set.Icc (-Real.pi) 0 → circleDist w = -w :=
    fun _ hw ↦ circleDist_of_mem_Icc_neg_pi_zero_c hw
  have cpos : ∀ w : ℝ, w ∈ Set.Icc (0 : ℝ) Real.pi → circleDist w = w :=
    fun _ hw ↦ circleDist_of_mem_Icc_zero_pi_c hw
  have cd_eq : ∀ (i j : Fin 5) (l : Fin 2) (v : ℝ),
      circleDist (tie5R i l - tie5R j l - tie5A i j) = v →
      circleDist (tie5R i l - tie5R j l - tie5A i j) = v := fun _ _ _ _ h ↦ h
  have mk_z : ∀ (i j : Fin 5) (l : Fin 2), tie5R i l - tie5R j l - tie5A i j = 0 →
      circleDist (tie5R i l - tie5R j l - tie5A i j) = 0 := fun i j l h ↦ by
    rw [h, circleDist_zero]
  rw [mk_z 0 1 0 (by simp [tie5R, tie5A]; ring)] at b001
  rw [mk_z 1 2 0 (by simp [tie5R, tie5A]; ring)] at b012
  rw [mk_z 0 2 0 (by simp [tie5R, tie5A]; ring)] at b002
  rw [mk_z 2 3 1 (by simp [tie5R, tie5A]; ring)] at b123
  rw [mk_z 0 3 1 (by simp [tie5R, tie5A]; ring)] at b103
  rw [mk_z 3 4 1 (by simp [tie5R, tie5A]; ring)] at b134
  rw [mk_z 2 4 1 (by simp [tie5R, tie5A]; ring)] at b124
  rw [cd_eq 0 1 1 (Real.pi / 8) (by
    rw [show tie5R 0 1 - tie5R 1 1 - tie5A 0 1 = -(Real.pi / 8) by simp [tie5R, tie5A],
      cneg _ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]; ring)] at b101
  rw [cd_eq 1 2 1 (Real.pi / 8) (by
    rw [show tie5R 1 1 - tie5R 2 1 - tie5A 1 2 = -(Real.pi / 8) by simp [tie5R, tie5A],
      cneg _ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]; ring)] at b112
  rw [cd_eq 0 2 1 (Real.pi / 4) (by
    rw [show tie5R 0 1 - tie5R 2 1 - tie5A 0 2 = -(Real.pi / 4) by simp [tie5R, tie5A],
      cneg _ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]; ring)] at b102
  rw [cd_eq 2 3 0 (Real.pi / 8) (by
    rw [show tie5R 2 0 - tie5R 3 0 - tie5A 2 3 = -(Real.pi / 8) by simp [tie5R, tie5A],
      cneg _ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]; ring)] at b023
  rw [cd_eq 3 4 0 (Real.pi / 8) (by
    rw [show tie5R 3 0 - tie5R 4 0 - tie5A 3 4 = -(Real.pi / 8) by simp [tie5R, tie5A],
      cneg _ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]; ring)] at b034
  rw [cd_eq 2 4 0 (Real.pi / 4) (by
    rw [show tie5R 2 0 - tie5R 4 0 - tie5A 2 4 = -(Real.pi / 4) by simp [tie5R, tie5A],
      cneg _ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]; ring)] at b024
  rw [cd_eq 0 3 0 (Real.pi / 8) (by
    rw [show tie5R 0 0 - tie5R 3 0 - tie5A 0 3 = Real.pi / 8 by simp [tie5R, tie5A]; ring]
    exact cpos _ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)] at b003
  refine ⟨by linarith only [b001, b101], by linarith only [b012, b112],
    by linarith only [b002, b102], by linarith only [b023, b123],
    by linarith only [b034, b134], by linarith only [b024, b124],
    by linarith only [b003, b103]⟩

theorem tie5R_assign_near {x : Matrix (Fin 5) (Fin 2) ℝ} (hx : ‖x - tie5R‖ < Real.pi / 32) :
    edgeGroupAssign tie5A x 0 1 = 0 ∧ edgeGroupAssign tie5A x 1 2 = 0 ∧
    edgeGroupAssign tie5A x 0 2 = 0 ∧ edgeGroupAssign tie5A x 2 3 = 1 ∧
    edgeGroupAssign tie5A x 3 4 = 1 ∧ edgeGroupAssign tie5A x 2 4 = 1 ∧
    edgeGroupAssign tie5A x 0 3 = 1 := by
  have hres := tie5R_residuals_near hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine edgeGroupAssign_fin2_eq_zero_of_le_c tie5A x 0 1 ?_
    rw [kGroupResidual_z_c x 0 1 0 (by simp [tie5A]), kGroupResidual_z_c x 1 1 0 (by simp [tie5A])]
    linarith only [hres.1]
  · refine edgeGroupAssign_fin2_eq_zero_of_le_c tie5A x 1 2 ?_
    rw [kGroupResidual_z_c x 0 2 1 (by simp [tie5A]), kGroupResidual_z_c x 1 2 1 (by simp [tie5A])]
    linarith only [hres.2.1]
  · refine edgeGroupAssign_fin2_eq_zero_of_le_c tie5A x 0 2 ?_
    rw [kGroupResidual_z_c x 0 2 0 (by simp [tie5A]), kGroupResidual_z_c x 1 2 0 (by simp [tie5A])]
    linarith only [hres.2.2.1]
  · refine edgeGroupAssign_fin2_eq_one_of_lt_c tie5A x 2 3 ?_
    rw [kGroupResidual_z_c x 0 3 2 (by simp [tie5A]), kGroupResidual_z_c x 1 3 2 (by simp [tie5A])]
    linarith only [hres.2.2.2.1]
  · refine edgeGroupAssign_fin2_eq_one_of_lt_c tie5A x 3 4 ?_
    rw [kGroupResidual_z_c x 0 4 3 (by simp [tie5A]), kGroupResidual_z_c x 1 4 3 (by simp [tie5A])]
    linarith only [hres.2.2.2.2.1]
  · refine edgeGroupAssign_fin2_eq_one_of_lt_c tie5A x 2 4 ?_
    rw [kGroupResidual_z_c x 0 4 2 (by simp [tie5A]), kGroupResidual_z_c x 1 4 2 (by simp [tie5A])]
    linarith only [hres.2.2.2.2.2.1]
  · refine edgeGroupAssign_fin2_eq_one_of_lt_c tie5A x 0 3 ?_
    rw [kGroupResidual_z_c x 0 3 0 (by simp [tie5A]), kGroupResidual_z_c x 1 3 0 (by simp [tie5A])]
    linarith only [hres.2.2.2.2.2.2]

theorem tie5R_assign_04_at_zero : edgeGroupAssign tie5A tie5R 0 4 = 0 := by
  refine edgeGroupAssign_fin2_eq_zero_of_le_c tie5A tie5R 0 4 ?_
  rw [kGroupResidual_z_c tie5R 0 4 0 (by simp [tie5A]),
    kGroupResidual_z_c tie5R 1 4 0 (by simp [tie5A]),
    kGroupResidual_nz_c tie5A tie5R 0 0 4 (by simp [tie5A, Real.pi_pos.ne']),
    kGroupResidual_nz_c tie5A tie5R 1 0 4 (by simp [tie5A, Real.pi_pos.ne'])]
  simp [tie5A, tie5R]

theorem tie5R_not_strict : ¬ IsStrictEdgeGroupAssign tie5A tie5R := by
  intro hs
  rw [isStrictEdgeGroupAssign_iff] at hs
  have hlt := hs 0 4 (.inl (by simp [tie5A, Real.pi_pos.ne'])) 1
    (by rw [tie5R_assign_04_at_zero]; decide)
  rw [tie5R_assign_04_at_zero, kGroupResidual_z_c tie5R 0 4 0 (by simp [tie5A]),
    kGroupResidual_z_c tie5R 1 4 0 (by simp [tie5A]),
    kGroupResidual_nz_c tie5A tie5R 0 0 4 (by simp [tie5A, Real.pi_pos.ne']),
    kGroupResidual_nz_c tie5A tie5R 1 0 4 (by simp [tie5A, Real.pi_pos.ne'])] at hlt
  simp [tie5A, tie5R] at hlt

theorem tie5R_assign_04_on_ray :
    ∀ t ∈ Set.Ioo (0 : ℝ) (Real.pi / 32), edgeGroupAssign tie5A (tie5R + t • tie5D) 0 4 = 1 := by
  intro t ⟨ht0, ht_lt⟩
  let x := tie5R + t • tie5D
  refine edgeGroupAssign_fin2_eq_one_of_lt_c tie5A x 0 4 ?_
  rw [kGroupResidual_z_c x 0 4 0 (by simp [tie5A]), kGroupResidual_z_c x 1 4 0 (by simp [tie5A]),
    kGroupResidual_nz_c tie5A x 0 0 4 (by simp [tie5A, Real.pi_pos.ne']),
    kGroupResidual_nz_c tie5A x 1 0 4 (by simp [tie5A, Real.pi_pos.ne']), add_zero, add_zero]
  have hx00 : x 0 0 - x 4 0 - tie5A 0 4 = -(Real.pi / 8) := by
    simp only [x, tie5R, tie5D, tie5A, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_four, smul_eq_mul]
    norm_num; ring
  have hx10 : x 0 1 - x 4 1 - tie5A 0 4 = -(Real.pi / 8 - t) := by
    simp only [x, tie5R, tie5D, tie5A, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons, smul_eq_mul]
    norm_num; ring
  rw [hx00, hx10,
    circleDist_of_mem_Icc_neg_pi_zero_c ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    circleDist_of_mem_Icc_neg_pi_zero_c ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
  linarith

theorem tie5R_unweighted_active_near :
    ∀ᶠ x : Matrix (Fin 5) (Fin 2) ℝ in 𝓝 tie5R,
      ∀ l : Fin 2, (activeTriangles (unweightedGroupAdj tie5A x l)).Nonempty := by
  filter_upwards [Metric.ball_mem_nhds tie5R (by positivity : 0 < Real.pi / 32)] with x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  obtain ⟨h01, h12, h02, h23, h34, h24, _⟩ := tie5R_assign_near hx
  have h20 := (edgeGroupAssign_symm tie5A x 0 2).trans h02
  have h42 := (edgeGroupAssign_symm tie5A x 2 4).trans h24
  intro l; rcases fin2_cases_c l with rfl | rfl
  · refine ⟨(0, 1, 2), ?_⟩
    rw [mem_activeTriangles_iff]
    simp only [unweightedGroupAdj_apply, h01, h12, h20, ↓reduceIte, unweightedSkewAdj_apply]
    have h10 : tie5A 1 0 = 0 := by simp [tie5A]
    have h21 : tie5A 2 1 = 0 := by simp [tie5A]
    have h02' : tie5A 0 2 = Real.pi / 4 := by simp [tie5A]
    have h20' : tie5A 2 0 = 0 := by simp [tie5A]
    rw [show tie5A 0 1 = Real.pi / 8 by simp [tie5A], h10,
      show tie5A 1 2 = Real.pi / 8 by simp [tie5A], h21, h20', h02', sub_zero, zero_sub,
      modTwoPi_eq_self ⟨by positivity, by linarith [Real.pi_pos]⟩,
      modTwoPi_neg_of_Ioo_c (by positivity) (by linarith [Real.pi_pos])]
    exact mul_pos (mul_pos (by positivity) (by positivity)) (by linarith [Real.pi_pos])
  · refine ⟨(2, 3, 4), ?_⟩
    rw [mem_activeTriangles_iff]
    simp only [unweightedGroupAdj_apply, h23, h34, h42, ↓reduceIte, unweightedSkewAdj_apply]
    have h32 : tie5A 3 2 = 0 := by simp [tie5A]
    have h43 : tie5A 4 3 = 0 := by simp [tie5A]
    have h24' : tie5A 2 4 = Real.pi / 4 := by simp [tie5A]
    have h42' : tie5A 4 2 = 0 := by simp [tie5A]
    rw [show tie5A 2 3 = Real.pi / 8 by simp [tie5A], h32,
      show tie5A 3 4 = Real.pi / 8 by simp [tie5A], h43, h42', h24', sub_zero, zero_sub,
      modTwoPi_eq_self ⟨by positivity, by linarith [Real.pi_pos]⟩,
      modTwoPi_neg_of_Ioo_c (by positivity) (by linarith [Real.pi_pos])]
    exact mul_pos (mul_pos (by positivity) (by positivity)) (by linarith [Real.pi_pos])

theorem tie5R_unweighted_zero_at_r : unweightedCycleLoss tie5A tie5R = 0 := by
  have hx0 : ‖tie5R - tie5R‖ < Real.pi / 32 := by simp [Real.pi_pos]
  obtain ⟨h01, h12, h02, h23, h34, h24, h03⟩ := tie5R_assign_near hx0
  have h10 := (edgeGroupAssign_symm tie5A tie5R 0 1).trans h01
  have h21 := (edgeGroupAssign_symm tie5A tie5R 1 2).trans h12
  have h20 := (edgeGroupAssign_symm tie5A tie5R 0 2).trans h02
  have h32 := (edgeGroupAssign_symm tie5A tie5R 2 3).trans h23
  have h43 := (edgeGroupAssign_symm tie5A tie5R 3 4).trans h34
  have h42 := (edgeGroupAssign_symm tie5A tie5R 2 4).trans h24
  have h30 := (edgeGroupAssign_symm tie5A tie5R 0 3).trans h03
  have h04 := tie5R_assign_04_at_zero
  have h40 := (edgeGroupAssign_symm tie5A tie5R 0 4).trans h04
  have hs : ∀ {i j : Fin 5}, 0 < tie5A i j → tie5A j i = 0 →
      unweightedSkewAdj tie5A i j = tie5A i j ∧
        unweightedSkewAdj tie5A j i = 2 * Real.pi - tie5A i j := by
    intro i j hij hji
    have hlt : tie5A i j < 2 * Real.pi :=
      (isOffsetAdjacency_iff.mp tie5A_isOffsetAdjacency).2 i j |>.2
    refine ⟨?_, ?_⟩
    · rw [unweightedSkewAdj_apply, hji, sub_zero, modTwoPi_eq_self ⟨hij.le, hlt⟩]
    · rw [unweightedSkewAdj_apply, hji, zero_sub, modTwoPi_neg_of_Ioo_c hij hlt]
  have ⟨hs01, hs10⟩ := hs (i := 0) (j := 1) (by simp [tie5A, Real.pi_pos]) (by simp [tie5A])
  have ⟨hs12, hs21⟩ := hs (i := 1) (j := 2) (by simp [tie5A, Real.pi_pos]) (by simp [tie5A])
  have ⟨hs02, hs20⟩ := hs (i := 0) (j := 2) (by simp [tie5A, Real.pi_pos]) (by simp [tie5A])
  have ⟨hs23, hs32⟩ := hs (i := 2) (j := 3) (by simp [tie5A, Real.pi_pos]) (by simp [tie5A])
  have ⟨hs34, hs43⟩ := hs (i := 3) (j := 4) (by simp [tie5A, Real.pi_pos]) (by simp [tie5A])
  have ⟨hs24, hs42⟩ := hs (i := 2) (j := 4) (by simp [tie5A, Real.pi_pos]) (by simp [tie5A])
  have hg0 : unweightedGroupCycleLoss tie5A tie5R 0 = 0 := by
    have hdiag : ∀ i : Fin 5, unweightedGroupAdj tie5A tie5R 0 i i = 0 := fun i ↦ by
      simp [unweightedGroupAdj_apply, unweightedSkewAdj_apply]
    have hz3 : ∀ u : Fin 5, unweightedGroupAdj tie5A tie5R 0 3 u = 0 ∧
        unweightedGroupAdj tie5A tie5R 0 u 3 = 0 := fun u ↦ by
      rcases fin5_cases_c u with rfl|rfl|rfl|rfl|rfl
      all_goals first
        | (simp [unweightedGroupAdj_apply, h03, h30, h23, h32, h34, h43]; done)
        | (refine ⟨?_, ?_⟩ <;> (rw [unweightedGroupAdj_apply]; split_ifs <;> first
            | exact unweightedSkewAdj_zero_of_zero_c (by simp [tie5A]) (by simp [tie5A])
            | rfl))
    have hp4 : ∀ u : Fin 5, unweightedGroupAdj tie5A tie5R 0 4 u ≠ 0 ∨
        unweightedGroupAdj tie5A tie5R 0 u 4 ≠ 0 → u = 0 := fun u hu ↦ by
      rcases fin5_cases_c u with rfl|rfl|rfl|rfl|rfl
      · rfl
      all_goals exfalso; rcases hu with h | h <;> apply h
      all_goals first
        | (simp [unweightedGroupAdj_apply, h24, h42, h34, h43]; done)
        | (rw [unweightedGroupAdj_apply]; split_ifs <;> first
           | exact unweightedSkewAdj_zero_of_zero_c (by simp [tie5A]) (by simp [tie5A])
           | rfl)
    have hverts : ∀ {a b c : Fin 5},
        (a, b, c) ∈ activeTriangles (unweightedGroupAdj tie5A tie5R 0) →
        (a = 0 ∨ a = 1 ∨ a = 2) ∧ (b = 0 ∨ b = 1 ∨ b = 2) ∧
        (c = 0 ∨ c = 1 ∨ c = 2) := by
      intro a b c ht
      obtain ⟨hab, hbc, hca⟩ := activeTriangles_edges_ne_zero_c ht
      obtain ⟨ha4, hb4, hc4⟩ := activeTriangles_ne_of_pendant_c (hdiag 0) hp4 ht
      refine ⟨?_, ?_, ?_⟩ <;> [rcases fin5_cases_c a with h|h|h|h|h;
        rcases fin5_cases_c b with h|h|h|h|h; rcases fin5_cases_c c with h|h|h|h|h] <;>
        first
          | exact absurd h ha4 | exact absurd h hb4 | exact absurd h hc4
          | exact absurd (by subst h; exact (hz3 _).1) hab
          | exact absurd (by subst h; exact (hz3 _).1) hbc
          | exact absurd (by subst h; exact (hz3 _).1) hca
          | simp [h]
    rw [unweightedGroupCycleLoss_def, fixedGroupCycleLoss_def, fixedGroupAdj_edgeGroupAssign_c]
    exact (activeTriangles_zero_of_noiseless_verts_c hdiag hverts (Real.pi / 8) (Real.pi / 8)
      (Real.pi / 4) (by positivity) (by positivity) (by ring)
      (by simp only [unweightedGroupAdj_apply, h01, ↓reduceIte]; rw [hs01]; simp [tie5A])
      (by simp only [unweightedGroupAdj_apply, h12, ↓reduceIte]; rw [hs12]; simp [tie5A])
      (by simp only [unweightedGroupAdj_apply, h20, ↓reduceIte]; rw [hs20]; simp [tie5A])
      (by simp only [unweightedGroupAdj_apply, h10, ↓reduceIte]; rw [hs10]; simp [tie5A])
      (by simp only [unweightedGroupAdj_apply, h02, ↓reduceIte]; rw [hs02]; simp [tie5A])
      (by simp only [unweightedGroupAdj_apply, h21, ↓reduceIte]; rw [hs21]; simp [tie5A])
      (by linarith [Real.pi_pos])).1
  have hg1 : unweightedGroupCycleLoss tie5A tie5R 1 = 0 := by
    have hdiag : ∀ i : Fin 5, unweightedGroupAdj tie5A tie5R 1 i i = 0 := fun i ↦ by
      simp [unweightedGroupAdj_apply, unweightedSkewAdj_apply]
    have hz1 : ∀ u : Fin 5, unweightedGroupAdj tie5A tie5R 1 1 u = 0 ∧
        unweightedGroupAdj tie5A tie5R 1 u 1 = 0 := fun u ↦ by
      rcases fin5_cases_c u with rfl|rfl|rfl|rfl|rfl
      all_goals first
        | (simp [unweightedGroupAdj_apply, h01, h10, h12, h21]; done)
        | (refine ⟨?_, ?_⟩ <;> (rw [unweightedGroupAdj_apply]; split_ifs <;> first
            | exact unweightedSkewAdj_zero_of_zero_c (by simp [tie5A]) (by simp [tie5A])
            | rfl))
    have hp0 : ∀ u : Fin 5, unweightedGroupAdj tie5A tie5R 1 0 u ≠ 0 ∨
        unweightedGroupAdj tie5A tie5R 1 u 0 ≠ 0 → u = 3 := fun u hu ↦ by
      rcases fin5_cases_c u with rfl|rfl|rfl|rfl|rfl
      · exfalso; rcases hu with h | h <;> exact h (hdiag 0)
      · exfalso; rcases hu with h | h <;> apply h <;> simp [unweightedGroupAdj_apply, h01, h10]
      · exfalso; rcases hu with h | h <;> apply h <;> simp [unweightedGroupAdj_apply, h02, h20]
      · rfl
      · exfalso; rcases hu with h | h <;> apply h <;> simp [unweightedGroupAdj_apply, h04, h40]
    have hverts : ∀ {a b c : Fin 5},
        (a, b, c) ∈ activeTriangles (unweightedGroupAdj tie5A tie5R 1) →
        (a = 2 ∨ a = 3 ∨ a = 4) ∧ (b = 2 ∨ b = 3 ∨ b = 4) ∧
        (c = 2 ∨ c = 3 ∨ c = 4) := by
      intro a b c ht
      obtain ⟨hab, hbc, hca⟩ := activeTriangles_edges_ne_zero_c ht
      obtain ⟨ha0, hb0, hc0⟩ := activeTriangles_ne_of_pendant_c (hdiag 3) hp0 ht
      refine ⟨?_, ?_, ?_⟩ <;> [rcases fin5_cases_c a with h|h|h|h|h;
        rcases fin5_cases_c b with h|h|h|h|h; rcases fin5_cases_c c with h|h|h|h|h] <;>
        first
          | exact absurd h ha0 | exact absurd h hb0 | exact absurd h hc0
          | exact absurd (by subst h; exact (hz1 _).1) hab
          | exact absurd (by subst h; exact (hz1 _).1) hbc
          | exact absurd (by subst h; exact (hz1 _).1) hca
          | simp [h]
    rw [unweightedGroupCycleLoss_def, fixedGroupCycleLoss_def, fixedGroupAdj_edgeGroupAssign_c]
    exact (activeTriangles_zero_of_noiseless_verts_c hdiag hverts (Real.pi / 8) (Real.pi / 8)
      (Real.pi / 4) (by positivity) (by positivity) (by ring)
      (by simp only [unweightedGroupAdj_apply, h23, ↓reduceIte]; rw [hs23]; simp [tie5A])
      (by simp only [unweightedGroupAdj_apply, h34, ↓reduceIte]; rw [hs34]; simp [tie5A])
      (by simp only [unweightedGroupAdj_apply, h42, ↓reduceIte]; rw [hs42]; simp [tie5A])
      (by simp only [unweightedGroupAdj_apply, h32, ↓reduceIte]; rw [hs32]; simp [tie5A])
      (by simp only [unweightedGroupAdj_apply, h24, ↓reduceIte]; rw [hs24]; simp [tie5A])
      (by simp only [unweightedGroupAdj_apply, h43, ↓reduceIte]; rw [hs43]; simp [tie5A])
      (by linarith [Real.pi_pos])).1
  rw [unweightedCycleLoss_def, fixedCycleLoss_def, Fin.sum_univ_two, ← unweightedGroupCycleLoss_def,
    ← unweightedGroupCycleLoss_def, hg0, hg1, add_zero, zero_div]

theorem tie5R_unweighted_jump_on_ray :
    ∀ t ∈ Set.Ioo (0 : ℝ) (Real.pi / 32),
      Real.pi / 2000 ≤ unweightedCycleLoss tie5A (tie5R + t • tie5D) := by
  intro t ⟨ht0, ht_lt⟩
  let x := tie5R + t • tie5D
  have hd_norm : ‖tie5D‖ = 1 := by
    rw [Matrix.frobenius_norm_def]
    have hd0 : ∀ i : Fin 5, ∀ l : Fin 2, ‖tie5D i l‖ ^ (2 : ℝ) =
        if i = 0 ∧ l = 0 then 0 else if i = 0 ∧ l = 1 then 1 else 0 := fun i l ↦ by
      by_cases h : i = 0 ∧ l = 1 <;> simp [tie5D, h]
    have hs : ∑ i : Fin 5, ∑ l : Fin 2, ‖tie5D i l‖ ^ (2 : ℝ) = (1 : ℝ) := by
      simp_rw [hd0]; simp only [Fin.sum_univ_five, Fin.sum_univ_two]; norm_num
    rw [hs]; norm_num
  have hx_ball : ‖x - tie5R‖ < Real.pi / 32 := by
    rw [show x - tie5R = t • tie5D by simp [x], norm_smul, Real.norm_of_nonneg ht0.le, hd_norm,
      mul_one]
    exact ht_lt
  obtain ⟨_, _, _, _, h34, _, h03⟩ := tie5R_assign_near hx_ball
  have h04 := tie5R_assign_04_on_ray t ⟨ht0, ht_lt⟩
  have h40 := (edgeGroupAssign_symm tie5A x 0 4).trans h04
  have h03_v : unweightedGroupAdj tie5A x 1 0 3 = Real.pi / 8 := by
    simp only [unweightedGroupAdj_apply, h03, ↓reduceIte, unweightedSkewAdj_apply]
    rw [show tie5A 0 3 = Real.pi / 8 by simp [tie5A], show tie5A 3 0 = 0 by simp [tie5A],
      sub_zero, modTwoPi_eq_self ⟨by positivity, by linarith [Real.pi_pos]⟩]
  have h34_v : unweightedGroupAdj tie5A x 1 3 4 = Real.pi / 8 := by
    simp only [unweightedGroupAdj_apply, h34, ↓reduceIte, unweightedSkewAdj_apply]
    rw [show tie5A 3 4 = Real.pi / 8 by simp [tie5A], show tie5A 4 3 = 0 by simp [tie5A],
      sub_zero, modTwoPi_eq_self ⟨by positivity, by linarith [Real.pi_pos]⟩]
  have h40_v : unweightedGroupAdj tie5A x 1 4 0 = 2 * Real.pi - 3 * Real.pi / 8 := by
    simp only [unweightedGroupAdj_apply, h40, ↓reduceIte, unweightedSkewAdj_apply]
    rw [show tie5A 4 0 = 0 by simp [tie5A], show tie5A 0 4 = 3 * Real.pi / 8 by simp [tie5A],
      zero_sub, modTwoPi_neg_of_Ioo_c (by positivity) (by linarith [Real.pi_pos])]
  have hmem : (0, 3, 4) ∈ activeTriangles (unweightedGroupAdj tie5A x 1) := by
    rw [mem_activeTriangles_iff, h03_v, h34_v, h40_v]
    exact mul_pos (mul_pos (by positivity) (by positivity)) (by linarith [Real.pi_pos])
  have hterm : circleDist (unweightedGroupAdj tie5A x 1 0 3 + unweightedGroupAdj tie5A x 1 3 4 +
      unweightedGroupAdj tie5A x 1 4 0) = Real.pi / 8 := by
    rw [h03_v, h34_v, h40_v,
      show Real.pi / 8 + Real.pi / 8 + (2 * Real.pi - 3 * Real.pi / 8) =
        -(Real.pi / 8) + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
      circleDist_periodic,
      circleDist_of_mem_Icc_neg_pi_zero_c ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
    ring
  have hsum_ge : Real.pi / 8 ≤ ∑ q ∈ activeTriangles (unweightedGroupAdj tie5A x 1),
      circleDist (unweightedGroupAdj tie5A x 1 q.1 q.2.1 +
        unweightedGroupAdj tie5A x 1 q.2.1 q.2.2 + unweightedGroupAdj tie5A x 1 q.2.2 q.1) := by
    have hle := Finset.single_le_sum
      (f := fun q : Fin 5 × Fin 5 × Fin 5 ↦ circleDist (unweightedGroupAdj tie5A x 1 q.1 q.2.1 +
        unweightedGroupAdj tie5A x 1 q.2.1 q.2.2 + unweightedGroupAdj tie5A x 1 q.2.2 q.1))
      (fun q _ ↦ circleDist_nonneg _) hmem
    linarith
  have hcard_le : ((activeTriangles (unweightedGroupAdj tie5A x 1)).card : ℝ) ≤ 125 := by
    have hle : (activeTriangles (unweightedGroupAdj tie5A x 1)).card ≤ 125 :=
      (Finset.card_le_univ _).trans_eq (by simp)
    exact_mod_cast hle
  have hcard_pos : (0 : ℝ) < (activeTriangles (unweightedGroupAdj tie5A x 1)).card :=
    Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨_, hmem⟩)
  have hg1_ge : Real.pi / 1000 ≤ unweightedGroupCycleLoss tie5A x 1 := by
    rw [unweightedGroupCycleLoss_def, fixedGroupCycleLoss_def, fixedGroupAdj_edgeGroupAssign_c]
    calc Real.pi / 1000 = (Real.pi / 8) / 125 := by ring
      _ ≤ (Real.pi / 8) / (activeTriangles (unweightedGroupAdj tie5A x 1)).card :=
          div_le_div_of_nonneg_left (by positivity) hcard_pos hcard_le
      _ ≤ (∑ q ∈ activeTriangles (unweightedGroupAdj tie5A x 1),
            circleDist (unweightedGroupAdj tie5A x 1 q.1 q.2.1 +
              unweightedGroupAdj tie5A x 1 q.2.1 q.2.2 +
              unweightedGroupAdj tie5A x 1 q.2.2 q.1)) /
            (activeTriangles (unweightedGroupAdj tie5A x 1)).card :=
          div_le_div_of_nonneg_right hsum_ge hcard_pos.le
  have hg0_ge : 0 ≤ unweightedGroupCycleLoss tie5A x 0 := by
    rw [unweightedGroupCycleLoss_def, fixedGroupCycleLoss_def]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ circleDist_nonneg _) (Nat.cast_nonneg _)
  rw [unweightedCycleLoss_def, fixedCycleLoss_def, Fin.sum_univ_two, ← unweightedGroupCycleLoss_def,
    ← unweightedGroupCycleLoss_def]
  linarith

theorem tie5R_reweighted_active_near :
    ∀ᶠ x : Matrix (Fin 5) (Fin 2) ℝ in 𝓝 tie5R,
      ∀ l : Fin 2, (groupTriangles tie5A x l).Nonempty := by
  have hnonneg : ∀ i j : Fin 5, 0 ≤ tie5A i j :=
    fun i j ↦ (isOffsetAdjacency_iff.mp tie5A_isOffsetAdjacency).2 i j |>.1
  have hpos : ∃ i j : Fin 5, 0 < tie5A i j := ⟨0, 1, by simp [tie5A, Real.pi_pos]⟩
  filter_upwards [Metric.ball_mem_nhds tie5R (by positivity : 0 < Real.pi / 32)] with x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  obtain ⟨h01, h12, h02, h23, h34, h24, _⟩ := tie5R_assign_near hx
  have h20 := (edgeGroupAssign_symm tie5A x 0 2).trans h02
  have h42 := (edgeGroupAssign_symm tie5A x 2 4).trans h24
  have hskew_pos : ∀ {i j : Fin 5}, 0 < tie5A i j → tie5A j i = 0 →
      0 < reweightedSkewAdj tie5A x i j ∧
        0 < reweightedSkewAdj tie5A x j i := by
    intro i j hij hji
    have hp := reweightedAdj_pos_of_pos_c hnonneg hpos x hij
    have hlt := reweightedAdj_lt_two_pi_of_lt hnonneg hpos tie5A_small x i j
    have hz : reweightedAdj tie5A x j i = 0 := by simp [reweightedAdj_apply, hji]
    refine ⟨?_, ?_⟩
    · rw [reweightedSkewAdj_apply, hz, sub_zero, modTwoPi_eq_self ⟨hp.le, hlt⟩]; exact hp
    · rw [reweightedSkewAdj_apply, hz, zero_sub, modTwoPi_neg_of_Ioo_c hp hlt]; linarith
  intro l; rcases fin2_cases_c l with rfl | rfl
  · refine ⟨(0, 1, 2), ?_⟩
    rw [groupTriangles_def, mem_activeTriangles_iff]
    simp only [groupReweightedAdj_apply, h01, h12, h20, ↓reduceIte]
    have p01 := (hskew_pos (i := 0) (j := 1) (by simp [tie5A, Real.pi_pos]) (by simp [tie5A])).1
    have p12 := (hskew_pos (i := 1) (j := 2) (by simp [tie5A, Real.pi_pos]) (by simp [tie5A])).1
    have p20 := (hskew_pos (i := 0) (j := 2) (by simp [tie5A, Real.pi_pos]) (by simp [tie5A])).2
    exact mul_pos (mul_pos p01 p12) p20
  · refine ⟨(2, 3, 4), ?_⟩
    rw [groupTriangles_def, mem_activeTriangles_iff]
    simp only [groupReweightedAdj_apply, h23, h34, h42, ↓reduceIte]
    have p23 := (hskew_pos (i := 2) (j := 3) (by simp [tie5A, Real.pi_pos]) (by simp [tie5A])).1
    have p34 := (hskew_pos (i := 3) (j := 4) (by simp [tie5A, Real.pi_pos]) (by simp [tie5A])).1
    have p42 := (hskew_pos (i := 2) (j := 4) (by simp [tie5A, Real.pi_pos]) (by simp [tie5A])).2
    exact mul_pos (mul_pos p23 p34) p42

theorem tie5R_reweighted_zero_at_r : cycleLoss tie5A tie5R = 0 := by
  have hnonneg : ∀ i j : Fin 5, 0 ≤ tie5A i j :=
    fun i j ↦ (isOffsetAdjacency_iff.mp tie5A_isOffsetAdjacency).2 i j |>.1
  have hpos : ∃ i j : Fin 5, 0 < tie5A i j := ⟨0, 1, by simp [tie5A, Real.pi_pos]⟩
  have hx0 : ‖tie5R - tie5R‖ < Real.pi / 32 := by simp [Real.pi_pos]
  obtain ⟨h01, h12, h02, h23, h34, h24, h03⟩ := tie5R_assign_near hx0
  have h10 := (edgeGroupAssign_symm tie5A tie5R 0 1).trans h01
  have h21 := (edgeGroupAssign_symm tie5A tie5R 1 2).trans h12
  have h20 := (edgeGroupAssign_symm tie5A tie5R 0 2).trans h02
  have h32 := (edgeGroupAssign_symm tie5A tie5R 2 3).trans h23
  have h43 := (edgeGroupAssign_symm tie5A tie5R 3 4).trans h34
  have h42 := (edgeGroupAssign_symm tie5A tie5R 2 4).trans h24
  have h30 := (edgeGroupAssign_symm tie5A tie5R 0 3).trans h03
  have h04 := tie5R_assign_04_at_zero
  have h40 := (edgeGroupAssign_symm tie5A tie5R 0 4).trans h04
  have hC_one : ∀ {i j : Fin 5} (l : Fin 2), 0 < tie5A i j →
      tie5R i l - tie5R j l - tie5A i j = 0 → rawConfidenceMatrix tie5A tie5R i j = 1 := by
    intro i j l hij hdiff
    rw [rawConfidenceMatrix_of_ne_zero tie5R hij.ne']
    have hM : kResidualMatrix tie5A tie5R i j = 0 := by
      rw [kResidualMatrix_apply]
      refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ l)).trans ?_)
        (Finset.le_inf' _ _ fun m _ ↦ kGroupResidual_nonneg_c tie5A tie5R m i j)
      rw [kGroupResidual_nz_c tie5A tie5R l i j hij.ne', hdiff, circleDist_zero]
    rw [hM]; norm_num
  set α : ℝ := (∑ u : Fin 5, ∑ v : Fin 5, tie5A u v) /
      (∑ u : Fin 5, ∑ v : Fin 5, tie5A u v * rawConfidenceMatrix tie5A tie5R u v)
  have hsumA_eq : ∑ u : Fin 5, ∑ v : Fin 5, tie5A u v = 3 * Real.pi / 2 := by
    simp [Fin.sum_univ_five, tie5A]; ring
  have hsumA : 0 < ∑ u : Fin 5, ∑ v : Fin 5, tie5A u v := by rw [hsumA_eq]; positivity
  have hα_pos : 0 < α := div_pos hsumA (rawConfidenceMatrix_denom_pos tie5R hnonneg hpos)
  have hs_of : ∀ {i j : Fin 5} (l : Fin 2), 0 < tie5A i j → tie5A j i = 0 →
      tie5R i l - tie5R j l - tie5A i j = 0 →
      reweightedSkewAdj tie5A tie5R i j = α * tie5A i j ∧
        reweightedSkewAdj tie5A tie5R j i = 2 * Real.pi - α * tie5A i j := by
    intro i j l hij hji hdiff
    have hp := reweightedAdj_pos_of_pos_c hnonneg hpos tie5R hij
    have hlt := reweightedAdj_lt_two_pi_of_lt hnonneg hpos tie5A_small tie5R i j
    have hz : reweightedAdj tie5A tie5R j i = 0 := by simp [reweightedAdj_apply, hji]
    have heq : reweightedAdj tie5A tie5R i j = α * tie5A i j := by
      rw [reweightedAdj_apply, normConfidenceMatrix_apply, hC_one l hij hdiff, one_mul]; ring
    refine ⟨?_, ?_⟩
    · rw [reweightedSkewAdj_apply, hz, sub_zero, modTwoPi_eq_self ⟨hp.le, hlt⟩, heq]
    · rw [reweightedSkewAdj_apply, hz, zero_sub, modTwoPi_neg_of_Ioo_c hp hlt, heq]
  have ⟨hs01, hs10⟩ := hs_of (i := 0) (j := 1) 0 (by simp [tie5A, Real.pi_pos]) (by simp [tie5A])
    (by simp [tie5R, tie5A]; ring)
  have ⟨hs12, hs21⟩ := hs_of (i := 1) (j := 2) 0 (by simp [tie5A, Real.pi_pos]) (by simp [tie5A])
    (by simp [tie5R, tie5A]; ring)
  have ⟨hs02, hs20⟩ := hs_of (i := 0) (j := 2) 0 (by simp [tie5A, Real.pi_pos]) (by simp [tie5A])
    (by simp [tie5R, tie5A]; ring)
  have ⟨hs23, hs32⟩ := hs_of (i := 2) (j := 3) 1 (by simp [tie5A, Real.pi_pos]) (by simp [tie5A])
    (by simp [tie5R, tie5A]; ring)
  have ⟨hs34, hs43⟩ := hs_of (i := 3) (j := 4) 1 (by simp [tie5A, Real.pi_pos]) (by simp [tie5A])
    (by simp [tie5R, tie5A]; ring)
  have ⟨hs24, hs42⟩ := hs_of (i := 2) (j := 4) 1 (by simp [tie5A, Real.pi_pos]) (by simp [tie5A])
    (by simp [tie5R, tie5A]; ring)
  have hα14_lt : α * (Real.pi / 4) < 2 * Real.pi := by
    have heq : α * (Real.pi / 4) = reweightedAdj tie5A tie5R 0 2 := by
      rw [reweightedAdj_apply, normConfidenceMatrix_apply,
        hC_one 0 (by simp [tie5A, Real.pi_pos]) (by simp [tie5R, tie5A]; ring),
        show tie5A 0 2 = Real.pi / 4 by simp [tie5A], one_mul]; ring
    rw [heq]; exact reweightedAdj_lt_two_pi_of_lt hnonneg hpos tie5A_small tie5R 0 2
  have hg0 : groupCycleLoss tie5A tie5R 0 = 0 := by
    have hdiag : ∀ i : Fin 5, groupReweightedAdj tie5A tie5R 0 i i = 0 := fun i ↦ by
      simp [groupReweightedAdj_apply, reweightedSkewAdj_apply]
    have hz3 : ∀ u : Fin 5, groupReweightedAdj tie5A tie5R 0 3 u = 0 ∧
        groupReweightedAdj tie5A tie5R 0 u 3 = 0 := fun u ↦ by
      rcases fin5_cases_c u with rfl|rfl|rfl|rfl|rfl
      all_goals first
        | (simp [groupReweightedAdj_apply, h03, h30, h23, h32, h34, h43]; done)
        | (refine ⟨?_, ?_⟩ <;> (rw [groupReweightedAdj_apply]; split_ifs <;> first
            | exact reweightedSkewAdj_zero_of_zero_c tie5R (by simp [tie5A]) (by simp [tie5A])
            | rfl))
    have hp4 : ∀ u : Fin 5, groupReweightedAdj tie5A tie5R 0 4 u ≠ 0 ∨
        groupReweightedAdj tie5A tie5R 0 u 4 ≠ 0 → u = 0 := fun u hu ↦ by
      rcases fin5_cases_c u with rfl|rfl|rfl|rfl|rfl
      · rfl
      all_goals exfalso; rcases hu with h | h <;> apply h
      all_goals first
        | (simp [groupReweightedAdj_apply, h24, h42, h34, h43]; done)
        | (rw [groupReweightedAdj_apply]; split_ifs <;> first
           | exact reweightedSkewAdj_zero_of_zero_c tie5R (by simp [tie5A]) (by simp [tie5A])
           | rfl)
    have hverts : ∀ {a b c : Fin 5},
        (a, b, c) ∈ activeTriangles (groupReweightedAdj tie5A tie5R 0) →
        (a = 0 ∨ a = 1 ∨ a = 2) ∧ (b = 0 ∨ b = 1 ∨ b = 2) ∧
        (c = 0 ∨ c = 1 ∨ c = 2) := by
      intro a b c ht
      obtain ⟨hab, hbc, hca⟩ := activeTriangles_edges_ne_zero_c ht
      obtain ⟨ha4, hb4, hc4⟩ := activeTriangles_ne_of_pendant_c (hdiag 0) hp4 ht
      refine ⟨?_, ?_, ?_⟩ <;> [rcases fin5_cases_c a with h|h|h|h|h;
        rcases fin5_cases_c b with h|h|h|h|h; rcases fin5_cases_c c with h|h|h|h|h] <;>
        first
          | exact absurd h ha4 | exact absurd h hb4 | exact absurd h hc4
          | exact absurd (by subst h; exact (hz3 _).1) hab
          | exact absurd (by subst h; exact (hz3 _).1) hbc
          | exact absurd (by subst h; exact (hz3 _).1) hca
          | simp [h]
    rw [groupCycleLoss_def, groupTriangles_def]; simp_rw [triangleAngleSum_apply]
    exact (activeTriangles_zero_of_noiseless_verts_c hdiag hverts
      (α * (Real.pi / 8)) (α * (Real.pi / 8)) (α * (Real.pi / 4))
      (by positivity) (by positivity) (by ring)
      (by simp only [groupReweightedAdj_apply, h01, ↓reduceIte]
          rw [hs01, show tie5A 0 1 = Real.pi / 8 by simp [tie5A]])
      (by simp only [groupReweightedAdj_apply, h12, ↓reduceIte]
          rw [hs12, show tie5A 1 2 = Real.pi / 8 by simp [tie5A]])
      (by simp only [groupReweightedAdj_apply, h20, ↓reduceIte]
          rw [hs20, show tie5A 0 2 = Real.pi / 4 by simp [tie5A]])
      (by simp only [groupReweightedAdj_apply, h10, ↓reduceIte]
          rw [hs10, show tie5A 0 1 = Real.pi / 8 by simp [tie5A]])
      (by simp only [groupReweightedAdj_apply, h02, ↓reduceIte]
          rw [hs02, show tie5A 0 2 = Real.pi / 4 by simp [tie5A]])
      (by simp only [groupReweightedAdj_apply, h21, ↓reduceIte]
          rw [hs21, show tie5A 1 2 = Real.pi / 8 by simp [tie5A]])
      hα14_lt).1
  have hg1 : groupCycleLoss tie5A tie5R 1 = 0 := by
    have hdiag : ∀ i : Fin 5, groupReweightedAdj tie5A tie5R 1 i i = 0 := fun i ↦ by
      simp [groupReweightedAdj_apply, reweightedSkewAdj_apply]
    have hz1 : ∀ u : Fin 5, groupReweightedAdj tie5A tie5R 1 1 u = 0 ∧
        groupReweightedAdj tie5A tie5R 1 u 1 = 0 := fun u ↦ by
      rcases fin5_cases_c u with rfl|rfl|rfl|rfl|rfl
      all_goals first
        | (simp [groupReweightedAdj_apply, h01, h10, h12, h21]; done)
        | (refine ⟨?_, ?_⟩ <;> (rw [groupReweightedAdj_apply]; split_ifs <;> first
            | exact reweightedSkewAdj_zero_of_zero_c tie5R (by simp [tie5A]) (by simp [tie5A])
            | rfl))
    have hp0 : ∀ u : Fin 5, groupReweightedAdj tie5A tie5R 1 0 u ≠ 0 ∨
        groupReweightedAdj tie5A tie5R 1 u 0 ≠ 0 → u = 3 := fun u hu ↦ by
      rcases fin5_cases_c u with rfl|rfl|rfl|rfl|rfl
      · exfalso; rcases hu with h | h <;> exact h (hdiag 0)
      · exfalso; rcases hu with h | h <;> apply h <;> simp [groupReweightedAdj_apply, h01, h10]
      · exfalso; rcases hu with h | h <;> apply h <;> simp [groupReweightedAdj_apply, h02, h20]
      · rfl
      · exfalso; rcases hu with h | h <;> apply h <;> simp [groupReweightedAdj_apply, h04, h40]
    have hverts : ∀ {a b c : Fin 5},
        (a, b, c) ∈ activeTriangles (groupReweightedAdj tie5A tie5R 1) →
        (a = 2 ∨ a = 3 ∨ a = 4) ∧ (b = 2 ∨ b = 3 ∨ b = 4) ∧
        (c = 2 ∨ c = 3 ∨ c = 4) := by
      intro a b c ht
      obtain ⟨hab, hbc, hca⟩ := activeTriangles_edges_ne_zero_c ht
      obtain ⟨ha0, hb0, hc0⟩ := activeTriangles_ne_of_pendant_c (hdiag 3) hp0 ht
      refine ⟨?_, ?_, ?_⟩ <;> [rcases fin5_cases_c a with h|h|h|h|h;
        rcases fin5_cases_c b with h|h|h|h|h; rcases fin5_cases_c c with h|h|h|h|h] <;>
        first
          | exact absurd h ha0 | exact absurd h hb0 | exact absurd h hc0
          | exact absurd (by subst h; exact (hz1 _).1) hab
          | exact absurd (by subst h; exact (hz1 _).1) hbc
          | exact absurd (by subst h; exact (hz1 _).1) hca
          | simp [h]
    rw [groupCycleLoss_def, groupTriangles_def]; simp_rw [triangleAngleSum_apply]
    exact (activeTriangles_zero_of_noiseless_verts_c hdiag hverts
      (α * (Real.pi / 8)) (α * (Real.pi / 8)) (α * (Real.pi / 4))
      (by positivity) (by positivity) (by ring)
      (by simp only [groupReweightedAdj_apply, h23, ↓reduceIte]
          rw [hs23, show tie5A 2 3 = Real.pi / 8 by simp [tie5A]])
      (by simp only [groupReweightedAdj_apply, h34, ↓reduceIte]
          rw [hs34, show tie5A 3 4 = Real.pi / 8 by simp [tie5A]])
      (by simp only [groupReweightedAdj_apply, h42, ↓reduceIte]
          rw [hs42, show tie5A 2 4 = Real.pi / 4 by simp [tie5A]])
      (by simp only [groupReweightedAdj_apply, h32, ↓reduceIte]
          rw [hs32, show tie5A 2 3 = Real.pi / 8 by simp [tie5A]])
      (by simp only [groupReweightedAdj_apply, h24, ↓reduceIte]
          rw [hs24, show tie5A 2 4 = Real.pi / 4 by simp [tie5A]])
      (by simp only [groupReweightedAdj_apply, h43, ↓reduceIte]
          rw [hs43, show tie5A 3 4 = Real.pi / 8 by simp [tie5A]])
      hα14_lt).1
  rw [cycleLoss_def, Fin.sum_univ_two, hg0, hg1, add_zero, zero_div]

theorem tie5R_reweighted_jump_on_ray :
    ∃ c > 0, ∀ t : ℝ, 0 < t → t < Real.pi / 32 →
      c ≤ cycleLoss tie5A (tie5R + t • tie5D) := by
  let c : ℝ := (Real.pi / 8) * ((1 - Real.pi / 4) / (1 + Real.pi / 8)) / 250
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hc_pos : 0 < c := by
    dsimp [c]; exact div_pos (mul_pos (by positivity)
      (div_pos (by linarith) (by linarith [Real.pi_pos]))) (by positivity)
  refine ⟨c, hc_pos, fun t ht0 ht_lt ↦ ?_⟩
  let x := tie5R + t • tie5D
  have hnonneg : ∀ i j : Fin 5, 0 ≤ tie5A i j :=
    fun i j ↦ (isOffsetAdjacency_iff.mp tie5A_isOffsetAdjacency).2 i j |>.1
  have hpos : ∃ i j : Fin 5, 0 < tie5A i j := ⟨0, 1, by simp [tie5A, Real.pi_pos]⟩
  have hd_norm : ‖tie5D‖ = 1 := by
    rw [Matrix.frobenius_norm_def]
    have hd0 : ∀ i : Fin 5, ∀ l : Fin 2, ‖tie5D i l‖ ^ (2 : ℝ) =
        if i = 0 ∧ l = 0 then 0 else if i = 0 ∧ l = 1 then 1 else 0 := fun i l ↦ by
      by_cases h : i = 0 ∧ l = 1 <;> simp [tie5D, h]
    have hs : ∑ i : Fin 5, ∑ l : Fin 2, ‖tie5D i l‖ ^ (2 : ℝ) = (1 : ℝ) := by
      simp_rw [hd0]; simp only [Fin.sum_univ_five, Fin.sum_univ_two]; norm_num
    rw [hs]; norm_num
  have hx_ball : ‖x - tie5R‖ < Real.pi / 32 := by
    rw [show x - tie5R = t • tie5D by simp [x], norm_smul, Real.norm_of_nonneg ht0.le, hd_norm,
      mul_one]
    exact ht_lt
  obtain ⟨_, _, _, _, h34, _, h03⟩ := tie5R_assign_near hx_ball
  have h04 := tie5R_assign_04_on_ray t ⟨ht0, ht_lt⟩
  have h40 := (edgeGroupAssign_symm tie5A x 0 4).trans h04
  have hM34 : kResidualMatrix tie5A x 3 4 = 0 := by
    rw [kResidualMatrix_apply]
    refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 1)).trans ?_)
      (Finset.le_inf' _ _ fun l _ ↦ kGroupResidual_nonneg_c tie5A x l 3 4)
    rw [kGroupResidual_nz_c tie5A x 1 3 4 (by simp [tie5A, Real.pi_pos.ne']),
      show x 3 1 - x 4 1 - tie5A 3 4 = 0 by
        simp only [x, tie5R, tie5D, tie5A, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
          Matrix.cons_val_one, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
          Matrix.tail_cons, smul_eq_mul]
        norm_num; ring,
      circleDist_zero]
  have hC34 : rawConfidenceMatrix tie5A x 3 4 = 1 := by
    rw [rawConfidenceMatrix_of_ne_zero x (by simp [tie5A, Real.pi_pos.ne']), hM34]; norm_num
  have hM03_1 : kGroupResidualMatrix tie5A x 1 0 3 = t := by
    rw [kGroupResidual_nz_c tie5A x 1 0 3 (by simp [tie5A, Real.pi_pos.ne']),
      show x 0 1 - x 3 1 - tie5A 0 3 = t by
        simp only [x, tie5R, tie5D, tie5A, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_three, Matrix.head_cons,
          Matrix.tail_cons, smul_eq_mul]
        norm_num; ring]
    exact circleDist_of_mem_Icc_zero_pi_c ⟨ht0.le, by linarith [Real.pi_pos]⟩
  have hM03_0 : kGroupResidualMatrix tie5A x 0 0 3 = Real.pi / 8 := by
    rw [kGroupResidual_nz_c tie5A x 0 0 3 (by simp [tie5A, Real.pi_pos.ne']),
      show x 0 0 - x 3 0 - tie5A 0 3 = Real.pi / 8 by
        simp only [x, tie5R, tie5D, tie5A, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_three, smul_eq_mul]
        norm_num; ring]
    exact circleDist_of_mem_Icc_zero_pi_c ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hM03 : kResidualMatrix tie5A x 0 3 = t := by
    rw [kResidual_eq_of_fin2_lt_c (by decide : (1 : Fin 2) ≠ 0) (by rw [hM03_1, hM03_0]; linarith),
      hM03_1]
  have hC03 : rawConfidenceMatrix tie5A x 0 3 = 1 / (1 + t) := by
    rw [rawConfidenceMatrix_of_ne_zero x (by simp [tie5A, Real.pi_pos.ne']), hM03]
  have hM04_1 : kGroupResidualMatrix tie5A x 1 0 4 = Real.pi / 8 - t := by
    rw [kGroupResidual_nz_c tie5A x 1 0 4 (by simp [tie5A, Real.pi_pos.ne']),
      show x 0 1 - x 4 1 - tie5A 0 4 = -(Real.pi / 8 - t) by
        simp only [x, tie5R, tie5D, tie5A, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_four, Matrix.head_cons,
          Matrix.tail_cons, smul_eq_mul]
        norm_num; ring,
      circleDist_of_mem_Icc_neg_pi_zero_c ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
    ring
  have hM04_0 : kGroupResidualMatrix tie5A x 0 0 4 = Real.pi / 8 := by
    rw [kGroupResidual_nz_c tie5A x 0 0 4 (by simp [tie5A, Real.pi_pos.ne']),
      show x 0 0 - x 4 0 - tie5A 0 4 = -(Real.pi / 8) by
        simp only [x, tie5R, tie5D, tie5A, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_four, smul_eq_mul]
        norm_num; ring,
      circleDist_of_mem_Icc_neg_pi_zero_c ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
    ring
  have hM04 : kResidualMatrix tie5A x 0 4 = Real.pi / 8 - t := by
    rw [kResidual_eq_of_fin2_lt_c (by decide : (1 : Fin 2) ≠ 0) (by rw [hM04_1, hM04_0]; linarith),
      hM04_1]
  have hC04 : rawConfidenceMatrix tie5A x 0 4 = 1 / (1 + Real.pi / 8 - t) := by
    rw [rawConfidenceMatrix_of_ne_zero x (by simp [tie5A, Real.pi_pos.ne']), hM04]; ring
  have hM_le : ∀ u v : Fin 5, tie5A u v ≠ 0 → kResidualMatrix tie5A x u v ≤ Real.pi / 8 := by
    intro u v huv
    have hz_col : ∀ (l : Fin 2), tie5R u l - tie5R v l - tie5A u v = 0 →
        x u l - x v l - tie5A u v = 0 → kResidualMatrix tie5A x u v = 0 := by
      intro l _ hdx
      rw [kResidualMatrix_apply]
      refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ l)).trans ?_)
        (Finset.le_inf' _ _ fun m _ ↦ kGroupResidual_nonneg_c tie5A x m u v)
      rw [kGroupResidual_nz_c tie5A x l u v huv, hdx, circleDist_zero]
    rcases fin5_cases_c u with rfl|rfl|rfl|rfl|rfl <;>
      rcases fin5_cases_c v with rfl|rfl|rfl|rfl|rfl
    all_goals first
      | (simp [tie5A] at huv; done)
      | (rw [hM03]; linarith only [ht_lt, Real.pi_pos])
      | (rw [hM04]; linarith only [ht0, ht_lt, Real.pi_pos])
      | (rw [hz_col 0 (by simp [tie5R, tie5A]; ring)
           (by dsimp only [x]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
                 tie5D_apply]; simp [tie5R, tie5A]; ring)]
         positivity)
      | (rw [hz_col 1 (by simp [tie5R, tie5A]; ring)
           (by dsimp only [x]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
                 tie5D_apply]; simp [tie5R, tie5A]; ring)]
         positivity)
  have hC_bounds : ∀ u v : Fin 5, tie5A u v ≠ 0 →
      1 / (1 + Real.pi / 8) ≤ rawConfidenceMatrix tie5A x u v ∧
        rawConfidenceMatrix tie5A x u v ≤ 1 := by
    intro u v huv
    rw [rawConfidenceMatrix_of_ne_zero x huv]
    have hnn := kResidual_nonneg_c tie5A x u v
    have hle := hM_le u v huv
    exact ⟨div_le_div_of_nonneg_left zero_le_one (by linarith only [hnn])
        (by linarith only [hle]),
      div_le_one_of_le₀ (by linarith only [hnn]) (by linarith only [hnn])⟩
  set S_A : ℝ := ∑ u : Fin 5, ∑ v : Fin 5, tie5A u v
  set D_x : ℝ := ∑ u : Fin 5, ∑ v : Fin 5, tie5A u v * rawConfidenceMatrix tie5A x u v
  set αx : ℝ := S_A / D_x
  have hSA_eq : S_A = 3 * Real.pi / 2 := by
    dsimp [S_A]; simp [Fin.sum_univ_five, tie5A]; ring
  have hSA_pos : 0 < S_A := by rw [hSA_eq]; positivity
  have hDx_pos : 0 < D_x := rawConfidenceMatrix_denom_pos x hnonneg hpos
  have hDx_le : D_x ≤ S_A := by
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
    by_cases huv : tie5A u v = 0
    · simp [huv]
    · exact mul_le_of_le_one_right (hnonneg u v) (hC_bounds u v huv).2
  have hDx_ge : S_A / (1 + Real.pi / 8) ≤ D_x := by
    rw [div_eq_mul_one_div, Finset.sum_mul]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    by_cases huv : tie5A u v = 0
    · simp [huv]
    · exact mul_le_mul_of_nonneg_left (hC_bounds u v huv).1 (hnonneg u v)
  have hαx_ge : 1 ≤ αx := (one_le_div hDx_pos).mpr hDx_le
  have hαx_le : αx ≤ 1 + Real.pi / 8 := by
    dsimp [αx]; rw [div_le_iff₀ hDx_pos]
    have h := mul_le_mul_of_nonneg_left hDx_ge (by positivity : 0 ≤ 1 + Real.pi / 8)
    rw [mul_div_cancel₀ _ (by positivity)] at h; linarith only [h]
  have hskew03 : reweightedSkewAdj tie5A x 0 3 =
      αx * (Real.pi / 8) * rawConfidenceMatrix tie5A x 0 3 := by
    have hp := reweightedAdj_pos_of_pos_c hnonneg hpos x
      (by simp [tie5A, Real.pi_pos] : 0 < tie5A 0 3)
    have hlt := reweightedAdj_lt_two_pi_of_lt hnonneg hpos tie5A_small x 0 3
    have hz : reweightedAdj tie5A x 3 0 = 0 := by
      simp [reweightedAdj_apply, show tie5A 3 0 = 0 by simp [tie5A]]
    rw [reweightedSkewAdj_apply, hz, sub_zero, modTwoPi_eq_self ⟨hp.le, hlt⟩,
      reweightedAdj_apply, normConfidenceMatrix_apply, show tie5A 0 3 = Real.pi / 8 by simp [tie5A]]
    dsimp [αx, S_A, D_x]; ring
  have hskew34 : reweightedSkewAdj tie5A x 3 4 = αx * (Real.pi / 8) := by
    have hp := reweightedAdj_pos_of_pos_c hnonneg hpos x
      (by simp [tie5A, Real.pi_pos] : 0 < tie5A 3 4)
    have hlt := reweightedAdj_lt_two_pi_of_lt hnonneg hpos tie5A_small x 3 4
    have hz : reweightedAdj tie5A x 4 3 = 0 := by
      simp [reweightedAdj_apply, show tie5A 4 3 = 0 by simp [tie5A]]
    rw [reweightedSkewAdj_apply, hz, sub_zero, modTwoPi_eq_self ⟨hp.le, hlt⟩,
      reweightedAdj_apply, normConfidenceMatrix_apply, hC34,
      show tie5A 3 4 = Real.pi / 8 by simp [tie5A]]
    dsimp [αx, S_A, D_x]; ring
  have hskew40 : reweightedSkewAdj tie5A x 4 0 =
      2 * Real.pi - αx * (3 * Real.pi / 8) * rawConfidenceMatrix tie5A x 0 4 := by
    have hp := reweightedAdj_pos_of_pos_c hnonneg hpos x
      (by simp [tie5A, Real.pi_pos] : 0 < tie5A 0 4)
    have hlt := reweightedAdj_lt_two_pi_of_lt hnonneg hpos tie5A_small x 0 4
    have hz : reweightedAdj tie5A x 4 0 = 0 := by
      simp [reweightedAdj_apply, show tie5A 4 0 = 0 by simp [tie5A]]
    rw [reweightedSkewAdj_apply, hz, zero_sub, modTwoPi_neg_of_Ioo_c hp hlt,
      reweightedAdj_apply, normConfidenceMatrix_apply,
      show tie5A 0 4 = 3 * Real.pi / 8 by simp [tie5A]]
    dsimp [αx, S_A, D_x]; ring
  have h03_v : groupReweightedAdj tie5A x 1 0 3 = reweightedSkewAdj tie5A x 0 3 := by
    simp only [groupReweightedAdj_apply, h03, ↓reduceIte]
  have h34_v : groupReweightedAdj tie5A x 1 3 4 = reweightedSkewAdj tie5A x 3 4 := by
    simp only [groupReweightedAdj_apply, h34, ↓reduceIte]
  have h40_v : groupReweightedAdj tie5A x 1 4 0 = reweightedSkewAdj tie5A x 4 0 := by
    simp only [groupReweightedAdj_apply, h40, ↓reduceIte]
  have hmem : (0, 3, 4) ∈ groupTriangles tie5A x 1 := by
    rw [groupTriangles_def, mem_activeTriangles_iff, h03_v, h34_v, h40_v]
    have hp03 := reweightedAdj_pos_of_pos_c hnonneg hpos x
      (by simp [tie5A, Real.pi_pos] : 0 < tie5A 0 3)
    have hp34 := reweightedAdj_pos_of_pos_c hnonneg hpos x
      (by simp [tie5A, Real.pi_pos] : 0 < tie5A 3 4)
    have hp04 := reweightedAdj_pos_of_pos_c hnonneg hpos x
      (by simp [tie5A, Real.pi_pos] : 0 < tie5A 0 4)
    have hlt04 := reweightedAdj_lt_two_pi_of_lt hnonneg hpos tie5A_small x 0 4
    have hz03 : reweightedAdj tie5A x 3 0 = 0 := by
      simp [reweightedAdj_apply, show tie5A 3 0 = 0 by simp [tie5A]]
    have hz34 : reweightedAdj tie5A x 4 3 = 0 := by
      simp [reweightedAdj_apply, show tie5A 4 3 = 0 by simp [tie5A]]
    have hz40 : reweightedAdj tie5A x 4 0 = 0 := by
      simp [reweightedAdj_apply, show tie5A 4 0 = 0 by simp [tie5A]]
    have p1 : 0 < reweightedSkewAdj tie5A x 0 3 := by
      rw [reweightedSkewAdj_apply, hz03, sub_zero, modTwoPi_eq_self ⟨hp03.le,
        reweightedAdj_lt_two_pi_of_lt hnonneg hpos tie5A_small x 0 3⟩]; exact hp03
    have p2 : 0 < reweightedSkewAdj tie5A x 3 4 := by
      rw [reweightedSkewAdj_apply, hz34, sub_zero, modTwoPi_eq_self ⟨hp34.le,
        reweightedAdj_lt_two_pi_of_lt hnonneg hpos tie5A_small x 3 4⟩]; exact hp34
    have p3 : 0 < reweightedSkewAdj tie5A x 4 0 := by
      rw [reweightedSkewAdj_apply, hz40, zero_sub, modTwoPi_neg_of_Ioo_c hp04 hlt04]
      linarith only [hp04, hlt04]
    exact mul_pos (mul_pos p1 p2) p3
  let C03 := rawConfidenceMatrix tie5A x 0 3
  let C04 := rawConfidenceMatrix tie5A x 0 4
  let g : ℝ := αx * (Real.pi / 8) * (3 * C04 - C03 - 1)
  have hC03_lt : C03 < 1 := by
    dsimp [C03]; rw [hC03, div_lt_one (by linarith only [ht0])]; linarith only [ht0]
  have hC03_pos : 0 < C03 := by dsimp [C03]; rw [hC03]; positivity
  have hC04_gt : 1 / (1 + Real.pi / 8) < C04 := by
    dsimp [C04]; rw [hC04]
    exact div_lt_div_of_pos_left zero_lt_one (by linarith only [ht0, ht_lt, hpi4, Real.pi_pos])
      (by linarith only [ht0])
  have hC04_le : C04 ≤ 1 := (hC_bounds 0 4 (by simp [tie5A, Real.pi_pos.ne'])).2
  have hdiff_ge : (1 - Real.pi / 4) / (1 + Real.pi / 8) ≤ 3 * C04 - C03 - 1 := by
    have h : (1 - Real.pi / 4) / (1 + Real.pi / 8) = 3 * (1 / (1 + Real.pi / 8)) - 1 - 1 := by
      field_simp; ring
    linarith only [h, hC03_lt, hC04_gt]
  have h0_nn : 0 ≤ (1 - Real.pi / 4) / (1 + Real.pi / 8) :=
    div_nonneg (by linarith only [hpi4]) (by linarith only [Real.pi_pos])
  have hg_ge : (Real.pi / 8) * ((1 - Real.pi / 4) / (1 + Real.pi / 8)) ≤ g := by
    dsimp [g]
    calc (Real.pi / 8) * ((1 - Real.pi / 4) / (1 + Real.pi / 8))
        ≤ (αx * (Real.pi / 8)) * ((1 - Real.pi / 4) / (1 + Real.pi / 8)) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hαx_ge) h0_nn
      _ ≤ αx * (Real.pi / 8) * (3 * C04 - C03 - 1) :=
          mul_le_mul_of_nonneg_left hdiff_ge (by positivity)
  have hg_nn : 0 ≤ g := le_trans (mul_nonneg (by positivity) h0_nn) hg_ge
  have hg_lt_pi : g < Real.pi := by
    have h1 : 3 * C04 - C03 - 1 ≤ 2 := by linarith only [hC03_pos, hC04_le]
    have h2 : g ≤ (1 + Real.pi / 8) * (Real.pi / 8) * 2 := by
      dsimp [g]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hαx_le (by positivity)) h1
        (by linarith only [hdiff_ge, h0_nn]) (by positivity)
    have hpi_ub : (1 + Real.pi / 8) * (Real.pi / 8) * 2 < Real.pi := by
      nlinarith only [hpi4, Real.pi_pos]
    exact lt_of_le_of_lt h2 hpi_ub
  have hterm : circleDist (triangleAngleSum tie5A x 1 (0, 3, 4)) = g := by
    rw [triangleAngleSum_apply, h03_v, h34_v, h40_v, hskew03, hskew34, hskew40]
    have hsum_eq : αx * (Real.pi / 8) * C03 + αx * (Real.pi / 8) +
        (2 * Real.pi - αx * (3 * Real.pi / 8) * C04) =
        -g + (1 : ℤ) * (2 * Real.pi) := by dsimp [g, C03, C04]; push_cast; ring
    rw [hsum_eq, circleDist_periodic, circleDist_neg]
    exact circleDist_of_mem_Icc_zero_pi_c ⟨hg_nn, hg_lt_pi.le⟩
  have hsum_ge : g ≤ ∑ q ∈ groupTriangles tie5A x 1, circleDist (triangleAngleSum tie5A x 1 q) := by
    have hle := Finset.single_le_sum
      (f := fun q : Fin 5 × Fin 5 × Fin 5 ↦ circleDist (triangleAngleSum tie5A x 1 q))
      (fun q _ ↦ circleDist_nonneg _) hmem
    linarith only [hle, hterm]
  have hcard_le : ((groupTriangles tie5A x 1).card : ℝ) ≤ 125 := by
    have hle : (groupTriangles tie5A x 1).card ≤ 125 :=
      (Finset.card_le_univ _).trans_eq (by simp)
    exact_mod_cast hle
  have hcard_pos : (0 : ℝ) < (groupTriangles tie5A x 1).card :=
    Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨_, hmem⟩)
  have hg1_ge : 2 * c ≤ groupCycleLoss tie5A x 1 := by
    rw [groupCycleLoss_def]
    calc 2 * c = ((Real.pi / 8) * ((1 - Real.pi / 4) / (1 + Real.pi / 8))) / 125 := by
          dsimp [c]; ring
      _ ≤ g / 125 := div_le_div_of_nonneg_right hg_ge (by positivity)
      _ ≤ g / (groupTriangles tie5A x 1).card :=
          div_le_div_of_nonneg_left hg_nn hcard_pos hcard_le
      _ ≤ (∑ q ∈ groupTriangles tie5A x 1, circleDist (triangleAngleSum tie5A x 1 q)) /
            (groupTriangles tie5A x 1).card :=
          div_le_div_of_nonneg_right hsum_ge hcard_pos.le
  have hg0_ge : 0 ≤ groupCycleLoss tie5A x 0 := by
    rw [groupCycleLoss_def]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ circleDist_nonneg _) (Nat.cast_nonneg _)
  rw [cycleLoss_def, Fin.sum_univ_two]; linarith only [hg0_ge, hg1_ge]

end Papers.arxiv_2310_05842
