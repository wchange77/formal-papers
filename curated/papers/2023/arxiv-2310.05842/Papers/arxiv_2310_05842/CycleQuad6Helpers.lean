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
# `n = 6, k = 2` Counterexample Construction for `CycleWitnesses` (`arXiv:2310.05842v1`)

Internal helper definitions and neighborhood/ray estimates (`quad6A` / `quad6R` / `quad6D`)
supporting `not_prop_sol_kUpset_add_unweightedCycleLoss_counterexample` in
`Papers.arxiv_2310_05842.CycleWitnesses`, maintaining nonempty active triangles in both groups
across a neighborhood of `quad6R`.
-/

public section

namespace Papers.arxiv_2310_05842

open Filter Set
open scoped BigOperators Matrix Matrix.Norms.Frobenius Topology NNReal

/-! ### 1. Local Helpers -/

private lemma circleDist_of_mem_Icc_zero_pi_q {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) Real.pi) :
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

private lemma circleDist_of_mem_Icc_neg_pi_zero_q {w : ℝ} (hw : w ∈ Set.Icc (-Real.pi) 0) :
    circleDist w = -w := by
  rw [← circleDist_neg]
  exact circleDist_of_mem_Icc_zero_pi_q ⟨by linarith [hw.2], by linarith [hw.1]⟩

private lemma circleDist_ge_sub_q {x y : ℝ} : circleDist y - |x - y| ≤ circleDist x := by
  have h := (lipschitzWith_iff_dist_le_mul.mp lipschitzWith_one_circleDist) x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
  linarith [(abs_le.mp h).1]

private lemma circleDist_le_add_q {x y : ℝ} : circleDist x ≤ circleDist y + |x - y| := by
  have h := (lipschitzWith_iff_dist_le_mul.mp lipschitzWith_one_circleDist) x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
  linarith [(abs_le.mp h).2]

private lemma modTwoPi_neg_of_Ioo_q {w : ℝ} (hw0 : 0 < w) (hw2pi : w < 2 * Real.pi) :
    modTwoPi (-w) = 2 * Real.pi - w := by
  have hper := modTwoPi_periodic (-w) 1
  rw [Int.cast_one, one_mul, show -w + 2 * Real.pi = 2 * Real.pi - w by ring] at hper
  rw [← hper]
  exact modTwoPi_eq_self ⟨by linarith, by linarith⟩

private lemma fin2_cases_q (x : Fin 2) : x = 0 ∨ x = 1 := by revert x; decide

private lemma fin6_cases_q (x : Fin 6) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
  revert x; decide

private lemma edgeGroupAssign_fin2_eq_zero_of_le_q {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin 2) ℝ) (i j : Fin n)
    (hle : kGroupResidualMatrix A r 0 i j + kGroupResidualMatrix A r 0 j i ≤
      kGroupResidualMatrix A r 1 i j + kGroupResidualMatrix A r 1 j i) :
    edgeGroupAssign A r i j = 0 := by
  refine edgeGroupAssign_eq_of_le A r i j (fun l ↦ ?_) (fun l hl ↦ by omega)
  rcases fin2_cases_q l with rfl | rfl <;> [exact le_refl _; exact hle]

private lemma edgeGroupAssign_fin2_eq_one_of_lt_q {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin 2) ℝ) (i j : Fin n)
    (hlt : kGroupResidualMatrix A r 1 i j + kGroupResidualMatrix A r 1 j i <
      kGroupResidualMatrix A r 0 i j + kGroupResidualMatrix A r 0 j i) :
    edgeGroupAssign A r i j = 1 := by
  have hle := edgeGroupAssign_score_le A r i j 1
  have hne : edgeGroupAssign A r i j ≠ 0 := fun h ↦ by rw [h] at hle; linarith
  have h0 : (edgeGroupAssign A r i j).val ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
  have hlt2 := (edgeGroupAssign A r i j).isLt
  exact Fin.ext (by omega)

private lemma kGroupResidual_nz_q {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) (l : Fin k) (i j : Fin n) (h : A i j ≠ 0) :
    kGroupResidualMatrix A r l i j = circleDist (r i l - r j l - A i j) := by
  rw [kGroupResidualMatrix_apply, residualMatrix_of_ne_zero_eq_circleDist _ h]

private lemma kGroupResidual_z_q {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (r : Matrix (Fin n) (Fin k) ℝ) (l : Fin k) (i j : Fin n) (h : A i j = 0) :
    kGroupResidualMatrix A r l i j = 0 := by
  rw [kGroupResidualMatrix_apply, residualMatrix_of_eq_zero _ h]

private lemma kGroupResidual_nonneg_q {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) (l : Fin k) (i j : Fin n) :
    0 ≤ kGroupResidualMatrix A r l i j := by
  by_cases h : A i j = 0
  · rw [kGroupResidual_z_q r l i j h]
  · rw [kGroupResidual_nz_q A r l i j h]; exact circleDist_nonneg _

private lemma kResidual_z_q {n k : ℕ} [NeZero k] {A : Matrix (Fin n) (Fin n) ℝ}
    (r : Matrix (Fin n) (Fin k) ℝ) (i j : Fin n) (h : A i j = 0) :
    kResidualMatrix A r i j = 0 := by
  rw [kResidualMatrix_apply]
  exact le_antisymm
    ((Finset.inf'_le _ (Finset.mem_univ 0)).trans (by rw [kGroupResidual_z_q r 0 i j h]))
    (Finset.le_inf' _ _ fun l _ ↦ by rw [kGroupResidual_z_q r l i j h])

private lemma kGroupResidual_near_bounds_q {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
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
  rw [kGroupResidual_nz_q A x l i j hij]
  exact ⟨by
    linarith [circleDist_ge_sub_q (x := x i l - x j l - A i j) (y := r i l - r j l - A i j)],
    by
    linarith [circleDist_le_add_q (x := x i l - x j l - A i j) (y := r i l - r j l - A i j)]⟩

private lemma kResidual_eq_of_fin2_lt_q {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {x : Matrix (Fin n) (Fin 2) ℝ} {i j : Fin n} {l₀ l₁ : Fin 2} (hne : l₀ ≠ l₁)
    (hlt : kGroupResidualMatrix A x l₀ i j < kGroupResidualMatrix A x l₁ i j) :
    kResidualMatrix A x i j = kGroupResidualMatrix A x l₀ i j := by
  rw [kResidualMatrix_apply]
  refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ l₀)) (Finset.le_inf' _ _ fun l _ ↦ ?_)
  rcases fin2_cases_q l₀ with rfl | rfl <;> rcases fin2_cases_q l₁ with rfl | rfl <;>
    rcases fin2_cases_q l with rfl | rfl
  all_goals first | exact absurd rfl hne | exact le_rfl | exact hlt.le

private lemma activeTriangles_edges_ne_zero_q {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    {a b c : Fin n} (ht : (a, b, c) ∈ activeTriangles B) :
    B a b ≠ 0 ∧ B b c ≠ 0 ∧ B c a ≠ 0 := by
  rw [mem_activeTriangles_iff] at ht
  dsimp only at ht
  refine ⟨fun h ↦ by simp [h] at ht, fun h ↦ by simp [h] at ht, fun h ↦ by simp [h] at ht⟩

private lemma activeTriangles_ne_of_pendant_q {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    {p q : Fin n} (hdiag : B q q = 0)
    (hp : ∀ u : Fin n, B p u ≠ 0 ∨ B u p ≠ 0 → u = q)
    {a b c : Fin n} (ht : (a, b, c) ∈ activeTriangles B) :
    a ≠ p ∧ b ≠ p ∧ c ≠ p := by
  obtain ⟨hab, hbc, hca⟩ := activeTriangles_edges_ne_zero_q ht
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; have hb := hp b (.inl hab); have hc := hp c (.inr hca)
    subst hb; subst hc; exact hbc hdiag
  · rintro rfl; have hc := hp c (.inl hbc); have ha := hp a (.inr hab)
    subst hc; subst ha; exact hca hdiag
  · rintro rfl; have ha := hp a (.inl hca); have hb := hp b (.inr hbc)
    subst ha; subst hb; exact hab hdiag

private lemma activeTriangles_sum_on_verts_q {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    {i₀ i₁ i₂ : Fin n} (hdiag : ∀ i : Fin n, B i i = 0)
    {a b c : Fin n} (ht : (a, b, c) ∈ activeTriangles B)
    (ha : a = i₀ ∨ a = i₁ ∨ a = i₂)
    (hb : b = i₀ ∨ b = i₁ ∨ b = i₂)
    (hc : c = i₀ ∨ c = i₁ ∨ c = i₂) :
    B a b + B b c + B c a = B i₀ i₁ + B i₁ i₂ + B i₂ i₀ ∨
      B a b + B b c + B c a = B i₁ i₀ + B i₀ i₂ + B i₂ i₁ := by
  obtain ⟨hab, hbc, hca⟩ := activeTriangles_edges_ne_zero_q ht
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;>
    first
      | exact absurd (hdiag _) hab
      | exact absurd (hdiag _) hbc
      | exact absurd (hdiag _) hca
      | (left; ring1)
      | (right; ring1)

private lemma activeTriangles_zero_of_noiseless_verts_q {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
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
    rcases activeTriangles_sum_on_verts_q hdiag hq ha hb hc with h | h <;> rw [h]
    · rw [hB01, hB12, hB20, show w01 + w12 + (2 * Real.pi - w02) = 2 * Real.pi by linarith]
      simpa using circleDist_periodic (0 : ℝ) 1
    · rw [hB10, hB02, hB21,
        show (2 * Real.pi - w01) + w02 + (2 * Real.pi - w12) = 2 * (2 * Real.pi) by linarith]
      simpa using circleDist_periodic (0 : ℝ) 2
  exact ⟨by rw [Finset.sum_eq_zero hall, zero_div], hne⟩

private lemma unweightedSkewAdj_zero_of_zero_q {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {i j : Fin n} (hij : A i j = 0) (hji : A j i = 0) :
    unweightedSkewAdj A i j = 0 := by
  simp [unweightedSkewAdj_apply, hij, hji]

private lemma fixedGroupAdj_edgeGroupAssign_q {n k : ℕ} [NeZero k]
    (A : Matrix (Fin n) (Fin n) ℝ) (r : Matrix (Fin n) (Fin k) ℝ) (l : Fin k) :
    fixedGroupAdj A (edgeGroupAssign A r) l = unweightedGroupAdj A r l := by
  ext i j; simp [fixedGroupAdj_apply, unweightedGroupAdj_apply]

private lemma frobenius_norm_le_of_sq_sum_le_q {m n : Type*} [Fintype m] [Fintype n]
    (M N : Matrix m n ℝ) (h : ∑ i, ∑ j, M i j ^ 2 ≤ ∑ i, ∑ j, N i j ^ 2) :
    ‖M‖ ≤ ‖N‖ := by
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
  exact Real.rpow_le_rpow
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
    (by simpa [Real.norm_eq_abs, sq_abs] using h) (by norm_num)

/-! ### 2. `n = 6, k = 2` Counterexample Construction (`quad6A`, `quad6R`, `quad6D`) -/

/-- Six-node offset adjacency matrix exhibiting an edge-assignment tie jump for the joint objective
`kUpsetLoss + unweightedCycleLoss` with nonempty active triangles in both groups. -/
noncomputable def quad6A : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of
    ![![0, Real.pi / 4, 0, 3 * Real.pi / 2, 0, 0],
      ![0, 0, Real.pi, 0, 0, 0],
      ![Real.pi / 4, 0, 0, Real.pi / 8, Real.pi / 4, 0],
      ![0, Real.pi / 4, 0, 0, Real.pi / 8, 0],
      ![0, Real.pi / 8, 0, 0, 0, 0],
      ![0, Real.pi / 4, 0, 0, Real.pi / 8, 0]]

/-- Six-node, two-group interior angle matrix in `kAngularBox 6 2` at an assignment tie on `(0, 1)`
that locally minimizes `kUpsetLoss quad6A + unweightedCycleLoss quad6A`. -/
noncomputable def quad6R : Matrix (Fin 6) (Fin 2) ℝ :=
  Matrix.of
    ![![Real.pi / 2, Real.pi / 2],
      ![Real.pi / 4, Real.pi / 4],
      ![7 * Real.pi / 4, Real.pi],
      ![13 * Real.pi / 8, 3 * Real.pi / 4],
      ![3 * Real.pi / 2, 3 * Real.pi / 8],
      ![3 * Real.pi / 2, Real.pi / 2]]

/-- Perturbation direction `(0, 0) ↦ 1` breaking the assignment tie of `quad6R` along
`quad6R + t • quad6D`. -/
def quad6D : Matrix (Fin 6) (Fin 2) ℝ :=
  Matrix.of fun i l ↦ if i = 0 ∧ l = 0 then 1 else 0

theorem quad6A_isOffsetAdjacency : IsOffsetAdjacency quad6A := by
  rw [isOffsetAdjacency_iff, isOneSidedAdjacency_iff]
  refine ⟨⟨fun i ↦ by fin_cases i <;> simp [quad6A],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [quad6A]⟩, fun i j ↦ ?_⟩
  have hval : quad6A i j = 0 ∨ quad6A i j = Real.pi / 8 ∨ quad6A i j = Real.pi / 4 ∨
      quad6A i j = Real.pi ∨ quad6A i j = 3 * Real.pi / 2 := by
    fin_cases i <;> fin_cases j <;> simp [quad6A]
  rcases hval with h | h | h | h | h <;> rw [h] <;> exact ⟨by positivity, by linarith [Real.pi_pos]⟩

theorem quad6A_nonzeroCount : nonzeroCount quad6A = 11 := by
  classical
  rw [nonzeroCount_def]
  have hcard :
      ((Finset.univ : Finset (Fin 6 × Fin 6)).filter fun p ↦ quad6A p.1 p.2 ≠ 0) =
        {(0, 1), (0, 3), (1, 2), (2, 0), (2, 3), (2, 4), (3, 1), (3, 4),
          (4, 1), (5, 1), (5, 4)} := by
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [quad6A, Real.pi_pos.ne']
  exact (by convert congr_arg Finset.card hcard; decide)

theorem quad6R_mem_box : quad6R ∈ kAngularBox 6 2 := by
  rw [mem_kAngularBox_iff]; intro i l
  fin_cases i <;> fin_cases l <;> simp [quad6R] <;> constructor <;> linarith [Real.pi_pos]

theorem quad6D_mem_feasible :
    quad6D ∈ VariationalAnalysis.feasibleDirCone (kAngularBox 6 2) quad6R := by
  refine ⟨Real.pi / 2, by positivity, ?_⟩
  rw [mem_kAngularBox_iff]; intro i l
  fin_cases i <;> fin_cases l <;> simp [quad6R, quad6D] <;> constructor <;> linarith [Real.pi_pos]

private lemma quad6R_residuals_near {x : Matrix (Fin 6) (Fin 2) ℝ}
    (hx : ‖x - quad6R‖ < Real.pi / 32) :
    kGroupResidualMatrix quad6A x 1 1 2 < kGroupResidualMatrix quad6A x 0 1 2 ∧
    kGroupResidualMatrix quad6A x 1 2 0 < kGroupResidualMatrix quad6A x 0 2 0 ∧
    kGroupResidualMatrix quad6A x 1 0 3 < kGroupResidualMatrix quad6A x 0 0 3 ∧
    kGroupResidualMatrix quad6A x 1 3 1 < kGroupResidualMatrix quad6A x 0 3 1 ∧
    kGroupResidualMatrix quad6A x 0 2 3 < kGroupResidualMatrix quad6A x 1 2 3 ∧
    kGroupResidualMatrix quad6A x 0 3 4 < kGroupResidualMatrix quad6A x 1 3 4 ∧
    kGroupResidualMatrix quad6A x 0 2 4 < kGroupResidualMatrix quad6A x 1 2 4 ∧
    kGroupResidualMatrix quad6A x 1 4 1 < kGroupResidualMatrix quad6A x 0 4 1 ∧
    kGroupResidualMatrix quad6A x 1 5 4 < kGroupResidualMatrix quad6A x 0 5 4 ∧
    kGroupResidualMatrix quad6A x 1 5 1 < kGroupResidualMatrix quad6A x 0 5 1 ∧
    kGroupResidualMatrix quad6A x 1 1 2 = x 1 1 - x 2 1 + Real.pi ∧
    kGroupResidualMatrix quad6A x 1 2 0 = x 2 1 - x 0 1 - Real.pi / 4 ∧
    kGroupResidualMatrix quad6A x 1 0 3 = x 0 1 - x 3 1 + Real.pi / 2 ∧
    kGroupResidualMatrix quad6A x 1 3 1 = x 3 1 - x 1 1 - Real.pi / 4 := by
  have hb : ∀ i : Fin 6, ∀ l : Fin 2, |x i l - quad6R i l| < Real.pi / 32 := fun i l ↦
    lt_of_le_of_lt
      (by simpa [Matrix.sub_apply, Real.norm_eq_abs] using
        Matrix.norm_apply_le_frobenius_norm (x - quad6R) i l) hx
  have hpi8 : Real.pi / 8 ≠ 0 := by positivity
  have hpi4 : Real.pi / 4 ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := by positivity
  have h3pi2 : 3 * Real.pi / 2 ≠ 0 := by positivity
  have hbd := fun {i j : Fin 6} l hij ↦
    kGroupResidual_near_bounds_q (A := quad6A) hx (i := i) (j := j) l hij
  have b012 := hbd 0 (by simp [quad6A, hpi] : quad6A 1 2 ≠ 0)
  have b112 := hbd 1 (by simp [quad6A, hpi] : quad6A 1 2 ≠ 0)
  have b020 := hbd 0 (by simp [quad6A, hpi4] : quad6A 2 0 ≠ 0)
  have b120 := hbd 1 (by simp [quad6A, hpi4] : quad6A 2 0 ≠ 0)
  have b003 := hbd 0 (by simp [quad6A, h3pi2] : quad6A 0 3 ≠ 0)
  have b103 := hbd 1 (by simp [quad6A, h3pi2] : quad6A 0 3 ≠ 0)
  have b031 := hbd 0 (by simp [quad6A, hpi4] : quad6A 3 1 ≠ 0)
  have b131 := hbd 1 (by simp [quad6A, hpi4] : quad6A 3 1 ≠ 0)
  have b023 := hbd 0 (by simp [quad6A, hpi8] : quad6A 2 3 ≠ 0)
  have b123 := hbd 1 (by simp [quad6A, hpi8] : quad6A 2 3 ≠ 0)
  have b034 := hbd 0 (by simp [quad6A, hpi8] : quad6A 3 4 ≠ 0)
  have b134 := hbd 1 (by simp [quad6A, hpi8] : quad6A 3 4 ≠ 0)
  have b024 := hbd 0 (by simp [quad6A, hpi4] : quad6A 2 4 ≠ 0)
  have b124 := hbd 1 (by simp [quad6A, hpi4] : quad6A 2 4 ≠ 0)
  have b041 := hbd 0 (by simp [quad6A, hpi8] : quad6A 4 1 ≠ 0)
  have b141 := hbd 1 (by simp [quad6A, hpi8] : quad6A 4 1 ≠ 0)
  have b054 := hbd 0 (by simp [quad6A, hpi8] : quad6A 5 4 ≠ 0)
  have b154 := hbd 1 (by simp [quad6A, hpi8] : quad6A 5 4 ≠ 0)
  have b051 := hbd 0 (by simp [quad6A, hpi4] : quad6A 5 1 ≠ 0)
  have b151 := hbd 1 (by simp [quad6A, hpi4] : quad6A 5 1 ≠ 0)
  have cneg : ∀ w : ℝ, w ∈ Set.Icc (-Real.pi) 0 → circleDist w = -w :=
    fun _ hw ↦ circleDist_of_mem_Icc_neg_pi_zero_q hw
  have cpos : ∀ w : ℝ, w ∈ Set.Icc (0 : ℝ) Real.pi → circleDist w = w :=
    fun _ hw ↦ circleDist_of_mem_Icc_zero_pi_q hw
  have cd_eq : ∀ (i j : Fin 6) (l : Fin 2) (v : ℝ),
      circleDist (quad6R i l - quad6R j l - quad6A i j) = v →
      circleDist (quad6R i l - quad6R j l - quad6A i j) = v := fun _ _ _ _ h ↦ h
  have mk_z : ∀ (i j : Fin 6) (l : Fin 2), quad6R i l - quad6R j l - quad6A i j = 0 →
      circleDist (quad6R i l - quad6R j l - quad6A i j) = 0 := fun i j l h ↦ by
    rw [h, circleDist_zero]
  have mk_pi : ∀ (i j : Fin 6) (l : Fin 2), quad6R i l - quad6R j l - quad6A i j = Real.pi →
      circleDist (quad6R i l - quad6R j l - quad6A i j) = Real.pi := fun i j l h ↦ by
    rw [h]; exact cpos _ ⟨by linarith [Real.pi_pos], le_rfl⟩
  have cd_add : ∀ w u : ℝ, w + 1 * (2 * Real.pi) = u → circleDist w = circleDist u := by
    intro w u h; rw [← h]; simpa using (circleDist_periodic w 1).symm
  have cd_shift : ∀ w u : ℝ, w - 1 * (2 * Real.pi) = u → circleDist w = circleDist u := by
    intro w u h; rw [← h, one_mul, sub_eq_add_neg]
    simpa using (circleDist_periodic w (-1)).symm
  rw [cd_eq 1 2 0 (Real.pi / 2) (by
    rw [cd_add _ (-(Real.pi / 2)) (by simp [quad6R, quad6A]; ring),
      cneg _ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]; ring)] at b012
  rw [cd_eq 1 2 1 (Real.pi / 4) (by
    rw [cd_add _ (Real.pi / 4) (by simp [quad6R, quad6A]; ring)]
    exact cpos _ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)] at b112
  rw [mk_pi 2 0 0 (by simp [quad6R, quad6A]; ring)] at b020
  rw [cd_eq 2 0 1 (Real.pi / 4) (by
    rw [show quad6R 2 1 - quad6R 0 1 - quad6A 2 0 = Real.pi / 4 by simp [quad6R, quad6A]; ring]
    exact cpos _ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)] at b120
  rw [cd_eq 0 3 0 (5 * Real.pi / 8) (by
    rw [cd_add _ (-(5 * Real.pi / 8)) (by simp [quad6R, quad6A]; ring),
      cneg _ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]; ring)] at b003
  rw [cd_eq 0 3 1 (Real.pi / 4) (by
    rw [cd_add _ (Real.pi / 4) (by simp [quad6R, quad6A]; ring)]
    exact cpos _ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)] at b103
  rw [cd_eq 3 1 0 (7 * Real.pi / 8) (by
    rw [cd_shift _ (-(7 * Real.pi / 8)) (by simp [quad6R, quad6A]; ring),
      cneg _ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]; ring)] at b031
  rw [cd_eq 4 1 0 (7 * Real.pi / 8) (by
    rw [cd_shift _ (-(7 * Real.pi / 8)) (by simp [quad6R, quad6A]; ring),
      cneg _ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]; ring)] at b041
  rw [cd_eq 3 1 1 (Real.pi / 4) (by
    rw [show quad6R 3 1 - quad6R 1 1 - quad6A 3 1 = Real.pi / 4 by simp [quad6R, quad6A]; ring]
    exact cpos _ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)] at b131
  rw [mk_z 2 3 0 (by simp [quad6R, quad6A]; ring)] at b023
  rw [cd_eq 2 3 1 (Real.pi / 8) (by
    rw [show quad6R 2 1 - quad6R 3 1 - quad6A 2 3 = Real.pi / 8 by simp [quad6R, quad6A]; ring]
    exact cpos _ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)] at b123
  rw [mk_z 3 4 0 (by simp [quad6R, quad6A]; ring)] at b034
  rw [cd_eq 3 4 1 (Real.pi / 4) (by
    rw [show quad6R 3 1 - quad6R 4 1 - quad6A 3 4 = Real.pi / 4 by simp [quad6R, quad6A]; ring]
    exact cpos _ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)] at b134
  rw [mk_z 2 4 0 (by simp [quad6R, quad6A]; ring)] at b024
  rw [cd_eq 2 4 1 (3 * Real.pi / 8) (by
    rw [show quad6R 2 1 - quad6R 4 1 - quad6A 2 4 = 3 * Real.pi / 8 by simp [quad6R, quad6A]; ring]
    exact cpos _ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)] at b124
  rw [mk_z 4 1 1 (by simp [quad6R, quad6A]; ring)] at b141
  rw [cd_eq 5 4 0 (Real.pi / 8) (by
    rw [show quad6R 5 0 - quad6R 4 0 - quad6A 5 4 = -(Real.pi / 8) by simp [quad6R, quad6A],
      cneg _ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]; ring)] at b054
  rw [mk_z 5 4 1 (by simp [quad6R, quad6A]; ring)] at b154
  rw [mk_pi 5 1 0 (by simp [quad6R, quad6A]; ring)] at b051
  rw [mk_z 5 1 1 (by simp [quad6R, quad6A]; ring)] at b151
  have h11 := abs_lt.mp (hb 1 1); have h21 := abs_lt.mp (hb 2 1)
  have h01 := abs_lt.mp (hb 0 1); have h31 := abs_lt.mp (hb 3 1)
  simp only [quad6R, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    at h11 h21 h01 h31
  have hm12 : kGroupResidualMatrix quad6A x 1 1 2 = x 1 1 - x 2 1 + Real.pi := by
    rw [kGroupResidual_nz_q quad6A x 1 1 2 (by simp [quad6A, hpi]),
      show quad6A 1 2 = Real.pi by simp [quad6A],
      show x 1 1 - x 2 1 - Real.pi = (x 1 1 - x 2 1 + Real.pi) + (-1 : ℤ) * (2 * Real.pi)
        by push_cast; ring, circleDist_periodic]
    exact cpos _ ⟨by linarith only [h11.1, h11.2, h21.1, h21.2, Real.pi_pos],
      by linarith only [h11.1, h11.2, h21.1, h21.2, Real.pi_pos]⟩
  have hm20 : kGroupResidualMatrix quad6A x 1 2 0 = x 2 1 - x 0 1 - Real.pi / 4 := by
    rw [kGroupResidual_nz_q quad6A x 1 2 0 (by simp [quad6A, hpi4]),
      show quad6A 2 0 = Real.pi / 4 by simp [quad6A]]
    exact cpos _ ⟨by linarith only [h21.1, h21.2, h01.1, h01.2, Real.pi_pos],
      by linarith only [h21.1, h21.2, h01.1, h01.2, Real.pi_pos]⟩
  have hm03 : kGroupResidualMatrix quad6A x 1 0 3 = x 0 1 - x 3 1 + Real.pi / 2 := by
    rw [kGroupResidual_nz_q quad6A x 1 0 3 (by simp [quad6A, h3pi2]),
      show quad6A 0 3 = 3 * Real.pi / 2 by simp [quad6A],
      show x 0 1 - x 3 1 - 3 * Real.pi / 2 =
        (x 0 1 - x 3 1 + Real.pi / 2) + (-1 : ℤ) * (2 * Real.pi) by push_cast; ring,
      circleDist_periodic]
    exact cpos _ ⟨by linarith only [h01.1, h01.2, h31.1, h31.2, Real.pi_pos],
      by linarith only [h01.1, h01.2, h31.1, h31.2, Real.pi_pos]⟩
  have hm31 : kGroupResidualMatrix quad6A x 1 3 1 = x 3 1 - x 1 1 - Real.pi / 4 := by
    rw [kGroupResidual_nz_q quad6A x 1 3 1 (by simp [quad6A, hpi4]),
      show quad6A 3 1 = Real.pi / 4 by simp [quad6A]]
    exact cpos _ ⟨by linarith only [h31.1, h31.2, h11.1, h11.2, Real.pi_pos],
      by linarith only [h31.1, h31.2, h11.1, h11.2, Real.pi_pos]⟩
  exact ⟨by linarith only [b012, b112], by linarith only [b020, b120],
    by linarith only [b003, b103], by linarith only [b031, b131],
    by linarith only [b023, b123], by linarith only [b034, b134],
    by linarith only [b024, b124], by linarith only [b041, b141],
    by linarith only [b054, b154], by linarith only [b051, b151],
    hm12, hm20, hm03, hm31⟩

theorem quad6R_assign_near {x : Matrix (Fin 6) (Fin 2) ℝ} (hx : ‖x - quad6R‖ < Real.pi / 32) :
    edgeGroupAssign quad6A x 1 2 = 1 ∧ edgeGroupAssign quad6A x 2 0 = 1 ∧
    edgeGroupAssign quad6A x 0 3 = 1 ∧ edgeGroupAssign quad6A x 3 1 = 1 ∧
    edgeGroupAssign quad6A x 2 3 = 0 ∧ edgeGroupAssign quad6A x 3 4 = 0 ∧
    edgeGroupAssign quad6A x 2 4 = 0 ∧ edgeGroupAssign quad6A x 4 1 = 1 ∧
    edgeGroupAssign quad6A x 5 4 = 1 ∧ edgeGroupAssign quad6A x 5 1 = 1 := by
  have hres := quad6R_residuals_near hx
  have mk1 : ∀ {i j : Fin 6}, quad6A j i = 0 →
      kGroupResidualMatrix quad6A x 1 i j < kGroupResidualMatrix quad6A x 0 i j →
      edgeGroupAssign quad6A x i j = 1 := fun {i j} hji hlt ↦ by
    refine edgeGroupAssign_fin2_eq_one_of_lt_q quad6A x i j ?_
    rw [kGroupResidual_z_q x 0 j i hji, kGroupResidual_z_q x 1 j i hji]; linarith only [hlt]
  have mk0 : ∀ {i j : Fin 6}, quad6A j i = 0 →
      kGroupResidualMatrix quad6A x 0 i j < kGroupResidualMatrix quad6A x 1 i j →
      edgeGroupAssign quad6A x i j = 0 := fun {i j} hji hlt ↦ by
    refine edgeGroupAssign_fin2_eq_zero_of_le_q quad6A x i j ?_
    rw [kGroupResidual_z_q x 0 j i hji, kGroupResidual_z_q x 1 j i hji]; linarith only [hlt]
  exact ⟨mk1 (by simp [quad6A]) hres.1, mk1 (by simp [quad6A]) hres.2.1,
    mk1 (by simp [quad6A]) hres.2.2.1, mk1 (by simp [quad6A]) hres.2.2.2.1,
    mk0 (by simp [quad6A]) hres.2.2.2.2.1, mk0 (by simp [quad6A]) hres.2.2.2.2.2.1,
    mk0 (by simp [quad6A]) hres.2.2.2.2.2.2.1, mk1 (by simp [quad6A]) hres.2.2.2.2.2.2.2.1,
    mk1 (by simp [quad6A]) hres.2.2.2.2.2.2.2.2.1, mk1 (by simp [quad6A]) hres.2.2.2.2.2.2.2.2.2.1⟩

theorem quad6R_assign_01_at_zero : edgeGroupAssign quad6A quad6R 0 1 = 0 := by
  refine edgeGroupAssign_fin2_eq_zero_of_le_q quad6A quad6R 0 1 ?_
  rw [kGroupResidual_z_q quad6R 0 1 0 (by simp [quad6A]),
    kGroupResidual_z_q quad6R 1 1 0 (by simp [quad6A]),
    kGroupResidual_nz_q quad6A quad6R 0 0 1 (by simp [quad6A, Real.pi_pos.ne']),
    kGroupResidual_nz_q quad6A quad6R 1 0 1 (by simp [quad6A, Real.pi_pos.ne'])]
  simp [quad6A, quad6R]

theorem quad6R_assign_01_on_ray :
    ∀ t ∈ Set.Ioo (0 : ℝ) (Real.pi / 32), edgeGroupAssign quad6A (quad6R + t • quad6D) 0 1 = 1 := by
  intro t ⟨ht0, ht_lt⟩
  let x := quad6R + t • quad6D
  refine edgeGroupAssign_fin2_eq_one_of_lt_q quad6A x 0 1 ?_
  rw [kGroupResidual_z_q x 0 1 0 (by simp [quad6A]), kGroupResidual_z_q x 1 1 0 (by simp [quad6A]),
    kGroupResidual_nz_q quad6A x 0 0 1 (by simp [quad6A, Real.pi_pos.ne']),
    kGroupResidual_nz_q quad6A x 1 0 1 (by simp [quad6A, Real.pi_pos.ne']), add_zero, add_zero,
    show x 0 0 - x 1 0 - quad6A 0 1 = t by
      simp only [x, quad6R, quad6D, quad6A, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      norm_num; ring,
    show x 0 1 - x 1 1 - quad6A 0 1 = 0 by
      simp only [x, quad6R, quad6D, quad6A, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      norm_num; ring,
    circleDist_zero, circleDist_of_mem_Icc_zero_pi_q ⟨ht0.le, by linarith [Real.pi_pos]⟩]
  exact ht0

private lemma sum_sq_four_min_of_sum_q (a b c d s : ℝ) (h : a + b + c + d = 4 * s) :
    4 * s ^ 2 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  have hid : (a - s) ^ 2 + (b - s) ^ 2 + (c - s) ^ 2 + (d - s) ^ 2 =
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 - 2 * s * (a + b + c + d) + 4 * s ^ 2 := by ring
  rw [h] at hid
  nlinarith [sq_nonneg (a - s), sq_nonneg (b - s), sq_nonneg (c - s), sq_nonneg (d - s)]

theorem quad6R_kUpsetLoss_min_near :
    ∀ᶠ x : Matrix (Fin 6) (Fin 2) ℝ in 𝓝 quad6R,
      kUpsetLoss quad6A quad6R ≤ kUpsetLoss quad6A x := by
  have hx0 : ‖quad6R - quad6R‖ < Real.pi / 32 := by simp [Real.pi_pos]
  have hres0 := quad6R_residuals_near hx0
  have hM0_12 : kResidualMatrix quad6A quad6R 1 2 = Real.pi / 4 := by
    rw [kResidual_eq_of_fin2_lt_q (by decide : (1 : Fin 2) ≠ 0) hres0.1,
      hres0.2.2.2.2.2.2.2.2.2.2.1]
    simp [quad6R]
  have hM0_20 : kResidualMatrix quad6A quad6R 2 0 = Real.pi / 4 := by
    rw [kResidual_eq_of_fin2_lt_q (by decide : (1 : Fin 2) ≠ 0) hres0.2.1,
      hres0.2.2.2.2.2.2.2.2.2.2.2.1]
    simp [quad6R]; ring
  have hM0_03 : kResidualMatrix quad6A quad6R 0 3 = Real.pi / 4 := by
    rw [kResidual_eq_of_fin2_lt_q (by decide : (1 : Fin 2) ≠ 0) hres0.2.2.1,
      hres0.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp [quad6R]; ring
  have hM0_31 : kResidualMatrix quad6A quad6R 3 1 = Real.pi / 4 := by
    rw [kResidual_eq_of_fin2_lt_q (by decide : (1 : Fin 2) ≠ 0) hres0.2.2.2.1,
      hres0.2.2.2.2.2.2.2.2.2.2.2.2.2]
    simp [quad6R]; ring
  have hz_k : ∀ {i j : Fin 6} (l : Fin 2), quad6A i j ≠ 0 →
      quad6R i l - quad6R j l - quad6A i j = 0 → kResidualMatrix quad6A quad6R i j = 0 := by
    intro i j l hij hdiff
    rw [kResidualMatrix_apply]
    refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ l)).trans ?_)
      (Finset.le_inf' _ _ fun m _ ↦ kGroupResidual_nonneg_q quad6A quad6R m i j)
    rw [kGroupResidual_nz_q quad6A quad6R l i j hij, hdiff, circleDist_zero]
  have hsum0 : ∑ u : Fin 6, ∑ v : Fin 6, kResidualMatrix quad6A quad6R u v ^ 2 =
      4 * (Real.pi / 4) ^ 2 := by
    have hz : ∀ u v : Fin 6, quad6A u v = 0 → kResidualMatrix quad6A quad6R u v = 0 :=
      fun u v h ↦ kResidual_z_q quad6R u v h
    have h01 := hz_k (i := 0) (j := 1) 0 (by simp [quad6A, Real.pi_pos.ne'])
      (by simp [quad6R, quad6A]; ring)
    have h23 := hz_k (i := 2) (j := 3) 0 (by simp [quad6A, Real.pi_pos.ne'])
      (by simp [quad6R, quad6A]; ring)
    have h24 := hz_k (i := 2) (j := 4) 0 (by simp [quad6A, Real.pi_pos.ne'])
      (by simp [quad6R, quad6A]; ring)
    have h34 := hz_k (i := 3) (j := 4) 0 (by simp [quad6A, Real.pi_pos.ne'])
      (by simp [quad6R, quad6A]; ring)
    have h41 := hz_k (i := 4) (j := 1) 1 (by simp [quad6A, Real.pi_pos.ne'])
      (by simp [quad6R, quad6A]; ring)
    have h51 := hz_k (i := 5) (j := 1) 1 (by simp [quad6A, Real.pi_pos.ne'])
      (by simp [quad6R, quad6A]; ring)
    have h54 := hz_k (i := 5) (j := 4) 1 (by simp [quad6A, Real.pi_pos.ne'])
      (by simp [quad6R, quad6A]; ring)
    have r0 : ∑ v : Fin 6, kResidualMatrix quad6A quad6R 0 v ^ 2 = (Real.pi / 4) ^ 2 := by
      simp only [Fin.sum_univ_six]
      rw [hz 0 0 (by simp [quad6A]), h01, hz 0 2 (by simp [quad6A]), hM0_03,
        hz 0 4 (by simp [quad6A]), hz 0 5 (by simp [quad6A])]; ring
    have r1 : ∑ v : Fin 6, kResidualMatrix quad6A quad6R 1 v ^ 2 = (Real.pi / 4) ^ 2 := by
      simp only [Fin.sum_univ_six]
      rw [hz 1 0 (by simp [quad6A]), hz 1 1 (by simp [quad6A]), hM0_12,
        hz 1 3 (by simp [quad6A]), hz 1 4 (by simp [quad6A]), hz 1 5 (by simp [quad6A])]; ring
    have r2 : ∑ v : Fin 6, kResidualMatrix quad6A quad6R 2 v ^ 2 = (Real.pi / 4) ^ 2 := by
      simp only [Fin.sum_univ_six]
      rw [hM0_20, hz 2 1 (by simp [quad6A]), hz 2 2 (by simp [quad6A]), h23, h24,
        hz 2 5 (by simp [quad6A])]; ring
    have r3 : ∑ v : Fin 6, kResidualMatrix quad6A quad6R 3 v ^ 2 = (Real.pi / 4) ^ 2 := by
      simp only [Fin.sum_univ_six]
      rw [hz 3 0 (by simp [quad6A]), hM0_31, hz 3 2 (by simp [quad6A]),
        hz 3 3 (by simp [quad6A]), h34, hz 3 5 (by simp [quad6A])]; ring
    have r4 : ∑ v : Fin 6, kResidualMatrix quad6A quad6R 4 v ^ 2 = 0 := by
      simp only [Fin.sum_univ_six]
      rw [hz 4 0 (by simp [quad6A]), h41, hz 4 2 (by simp [quad6A]), hz 4 3 (by simp [quad6A]),
        hz 4 4 (by simp [quad6A]), hz 4 5 (by simp [quad6A])]; ring
    have r5 : ∑ v : Fin 6, kResidualMatrix quad6A quad6R 5 v ^ 2 = 0 := by
      simp only [Fin.sum_univ_six]
      rw [hz 5 0 (by simp [quad6A]), h51, hz 5 2 (by simp [quad6A]), hz 5 3 (by simp [quad6A]),
        h54, hz 5 5 (by simp [quad6A])]; ring
    rw [Fin.sum_univ_six, r0, r1, r2, r3, r4, r5]; ring
  filter_upwards [Metric.ball_mem_nhds quad6R (by positivity : 0 < Real.pi / 32)] with x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hres := quad6R_residuals_near hx
  have hM12 := kResidual_eq_of_fin2_lt_q (by decide : (1 : Fin 2) ≠ 0) hres.1
  have hM20 := kResidual_eq_of_fin2_lt_q (by decide : (1 : Fin 2) ≠ 0) hres.2.1
  have hM03 := kResidual_eq_of_fin2_lt_q (by decide : (1 : Fin 2) ≠ 0) hres.2.2.1
  have hM31 := kResidual_eq_of_fin2_lt_q (by decide : (1 : Fin 2) ≠ 0) hres.2.2.2.1
  have hsum_lin : kResidualMatrix quad6A x 1 2 + kResidualMatrix quad6A x 2 0 +
      kResidualMatrix quad6A x 0 3 + kResidualMatrix quad6A x 3 1 = 4 * (Real.pi / 4) := by
    rw [hM12, hM20, hM03, hM31, hres.2.2.2.2.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.2.2.2.2.1,
      hres.2.2.2.2.2.2.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.2.2.2.2.2.2]; ring
  have h4sq := sum_sq_four_min_of_sum_q _ _ _ _ (Real.pi / 4) hsum_lin
  have hsum_x : kResidualMatrix quad6A x 1 2 ^ 2 + kResidualMatrix quad6A x 2 0 ^ 2 +
      kResidualMatrix quad6A x 0 3 ^ 2 + kResidualMatrix quad6A x 3 1 ^ 2 ≤
      ∑ u : Fin 6, ∑ v : Fin 6, kResidualMatrix quad6A x u v ^ 2 := by
    rw [← Fintype.sum_prod_type']
    have hsub : ({(1, 2), (2, 0), (0, 3), (3, 1)} : Finset (Fin 6 × Fin 6)) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hs := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun p : Fin 6 × Fin 6 ↦ kResidualMatrix quad6A x p.1 p.2 ^ 2) hsub
      (fun _ _ _ ↦ sq_nonneg _)
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at hs
    linarith
  rw [kUpsetLoss_def, kUpsetLoss_def, quad6A_nonzeroCount]
  exact div_le_div_of_nonneg_right
    (frobenius_norm_le_of_sq_sum_le_q _ _ (hsum0.symm ▸ h4sq.trans hsum_x)) (by positivity)

theorem quad6R_unweighted_active_near :
    ∀ᶠ x : Matrix (Fin 6) (Fin 2) ℝ in 𝓝 quad6R,
      ∀ l : Fin 2, (activeTriangles (unweightedGroupAdj quad6A x l)).Nonempty := by
  filter_upwards [Metric.ball_mem_nhds quad6R (by positivity : 0 < Real.pi / 32)] with x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  obtain ⟨_, _, _, _, h23, h34, h24, h41, h54, h51⟩ := quad6R_assign_near hx
  have h42 := (edgeGroupAssign_symm quad6A x 2 4).trans h24
  have h15 := (edgeGroupAssign_symm quad6A x 5 1).trans h51
  intro l; rcases fin2_cases_q l with rfl | rfl
  · refine ⟨(2, 3, 4), ?_⟩
    rw [mem_activeTriangles_iff]
    simp only [unweightedGroupAdj_apply, h23, h34, h42, ↓reduceIte, unweightedSkewAdj_apply]
    rw [show quad6A 2 3 = Real.pi / 8 by simp [quad6A], show quad6A 3 2 = 0 by simp [quad6A],
      show quad6A 3 4 = Real.pi / 8 by simp [quad6A], show quad6A 4 3 = 0 by simp [quad6A],
      show quad6A 4 2 = 0 by simp [quad6A], show quad6A 2 4 = Real.pi / 4 by simp [quad6A],
      sub_zero, zero_sub,
      modTwoPi_eq_self ⟨by positivity, by linarith [Real.pi_pos]⟩,
      modTwoPi_neg_of_Ioo_q (by positivity) (by linarith [Real.pi_pos])]
    exact mul_pos (mul_pos (by positivity) (by positivity)) (by linarith [Real.pi_pos])
  · refine ⟨(4, 1, 5), ?_⟩
    rw [mem_activeTriangles_iff]
    simp only [unweightedGroupAdj_apply, h41, h15, h54, ↓reduceIte, unweightedSkewAdj_apply]
    rw [show quad6A 4 1 = Real.pi / 8 by simp [quad6A], show quad6A 1 4 = 0 by simp [quad6A],
      show quad6A 1 5 = 0 by simp [quad6A], show quad6A 5 1 = Real.pi / 4 by simp [quad6A],
      show quad6A 5 4 = Real.pi / 8 by simp [quad6A], show quad6A 4 5 = 0 by simp [quad6A],
      sub_zero, zero_sub,
      modTwoPi_eq_self ⟨by positivity, by linarith [Real.pi_pos]⟩,
      modTwoPi_neg_of_Ioo_q (by positivity) (by linarith [Real.pi_pos])]
    exact mul_pos (mul_pos (by positivity) (by linarith [Real.pi_pos])) (by positivity)

theorem quad6R_unweighted_zero_at_r : unweightedCycleLoss quad6A quad6R = 0 := by
  have hx0 : ‖quad6R - quad6R‖ < Real.pi / 32 := by simp [Real.pi_pos]
  obtain ⟨h12, h20, h03, h31, h23, h34, h24, h41, h54, h51⟩ := quad6R_assign_near hx0
  have h21 := (edgeGroupAssign_symm quad6A quad6R 1 2).trans h12
  have h02 := (edgeGroupAssign_symm quad6A quad6R 2 0).trans h20
  have h30 := (edgeGroupAssign_symm quad6A quad6R 0 3).trans h03
  have h13 := (edgeGroupAssign_symm quad6A quad6R 3 1).trans h31
  have h32 := (edgeGroupAssign_symm quad6A quad6R 2 3).trans h23
  have h43 := (edgeGroupAssign_symm quad6A quad6R 3 4).trans h34
  have h42 := (edgeGroupAssign_symm quad6A quad6R 2 4).trans h24
  have h14 := (edgeGroupAssign_symm quad6A quad6R 4 1).trans h41
  have h45 := (edgeGroupAssign_symm quad6A quad6R 5 4).trans h54
  have h15 := (edgeGroupAssign_symm quad6A quad6R 5 1).trans h51
  have h01 := quad6R_assign_01_at_zero
  have h10 := (edgeGroupAssign_symm quad6A quad6R 0 1).trans h01
  have hs : ∀ {i j : Fin 6}, 0 < quad6A i j → quad6A j i = 0 →
      unweightedSkewAdj quad6A i j = quad6A i j ∧
        unweightedSkewAdj quad6A j i = 2 * Real.pi - quad6A i j := by
    intro i j hij hji
    have hlt : quad6A i j < 2 * Real.pi :=
      (isOffsetAdjacency_iff.mp quad6A_isOffsetAdjacency).2 i j |>.2
    refine ⟨?_, ?_⟩
    · rw [unweightedSkewAdj_apply, hji, sub_zero, modTwoPi_eq_self ⟨hij.le, hlt⟩]
    · rw [unweightedSkewAdj_apply, hji, zero_sub, modTwoPi_neg_of_Ioo_q hij hlt]
  have ⟨hs23, hs32⟩ := hs (i := 2) (j := 3) (by simp [quad6A, Real.pi_pos]) (by simp [quad6A])
  have ⟨hs34, hs43⟩ := hs (i := 3) (j := 4) (by simp [quad6A, Real.pi_pos]) (by simp [quad6A])
  have ⟨hs24, hs42⟩ := hs (i := 2) (j := 4) (by simp [quad6A, Real.pi_pos]) (by simp [quad6A])
  have ⟨hs41, hs14⟩ := hs (i := 4) (j := 1) (by simp [quad6A, Real.pi_pos]) (by simp [quad6A])
  have ⟨hs54, hs45⟩ := hs (i := 5) (j := 4) (by simp [quad6A, Real.pi_pos]) (by simp [quad6A])
  have ⟨hs51, hs15⟩ := hs (i := 5) (j := 1) (by simp [quad6A, Real.pi_pos]) (by simp [quad6A])
  have hg0 : unweightedGroupCycleLoss quad6A quad6R 0 = 0 := by
    have hdiag : ∀ i : Fin 6, unweightedGroupAdj quad6A quad6R 0 i i = 0 := fun i ↦ by
      simp [unweightedGroupAdj_apply, unweightedSkewAdj_apply]
    have hz5 : ∀ u : Fin 6, unweightedGroupAdj quad6A quad6R 0 5 u = 0 ∧
        unweightedGroupAdj quad6A quad6R 0 u 5 = 0 := fun u ↦ by
      rcases fin6_cases_q u with rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first
        | (simp [unweightedGroupAdj_apply, h51, h15, h54, h45]; done)
        | (refine ⟨?_, ?_⟩ <;> (rw [unweightedGroupAdj_apply]; split_ifs <;> first
            | exact unweightedSkewAdj_zero_of_zero_q (by simp [quad6A]) (by simp [quad6A])
            | rfl))
    have hp0 : ∀ u : Fin 6, unweightedGroupAdj quad6A quad6R 0 0 u ≠ 0 ∨
        unweightedGroupAdj quad6A quad6R 0 u 0 ≠ 0 → u = 1 := fun u hu ↦ by
      rcases fin6_cases_q u with rfl|rfl|rfl|rfl|rfl|rfl
      · exfalso; rcases hu with h | h <;> exact h (hdiag 0)
      · rfl
      · exfalso; rcases hu with h | h <;> apply h <;> simp [unweightedGroupAdj_apply, h02, h20]
      · exfalso; rcases hu with h | h <;> apply h <;> simp [unweightedGroupAdj_apply, h03, h30]
      all_goals exfalso; rcases hu with h | h <;> apply h <;>
        (rw [unweightedGroupAdj_apply]; split_ifs <;> first
         | exact unweightedSkewAdj_zero_of_zero_q (by simp [quad6A]) (by simp [quad6A])
         | rfl)
    have hp1 : ∀ u : Fin 6, unweightedGroupAdj quad6A quad6R 0 1 u ≠ 0 ∨
        unweightedGroupAdj quad6A quad6R 0 u 1 ≠ 0 → u = 0 := fun u hu ↦ by
      rcases fin6_cases_q u with rfl|rfl|rfl|rfl|rfl|rfl
      · rfl
      · exfalso; rcases hu with h | h <;> exact h (hdiag 1)
      · exfalso; rcases hu with h | h <;> apply h <;> simp [unweightedGroupAdj_apply, h12, h21]
      · exfalso; rcases hu with h | h <;> apply h <;> simp [unweightedGroupAdj_apply, h13, h31]
      · exfalso; rcases hu with h | h <;> apply h <;> simp [unweightedGroupAdj_apply, h14, h41]
      · exfalso; rcases hu with h | h <;> apply h <;> simp [unweightedGroupAdj_apply, h15, h51]
    have hverts : ∀ {a b c : Fin 6},
        (a, b, c) ∈ activeTriangles (unweightedGroupAdj quad6A quad6R 0) →
        (a = 2 ∨ a = 3 ∨ a = 4) ∧ (b = 2 ∨ b = 3 ∨ b = 4) ∧
        (c = 2 ∨ c = 3 ∨ c = 4) := by
      intro a b c ht
      obtain ⟨hab, hbc, hca⟩ := activeTriangles_edges_ne_zero_q ht
      obtain ⟨ha0, hb0, hc0⟩ := activeTriangles_ne_of_pendant_q (hdiag 1) hp0 ht
      obtain ⟨ha1, hb1, hc1⟩ := activeTriangles_ne_of_pendant_q (hdiag 0) hp1 ht
      refine ⟨?_, ?_, ?_⟩ <;> [rcases fin6_cases_q a with h|h|h|h|h|h;
        rcases fin6_cases_q b with h|h|h|h|h|h; rcases fin6_cases_q c with h|h|h|h|h|h] <;>
        first
          | exact absurd h ha0 | exact absurd h hb0 | exact absurd h hc0
          | exact absurd h ha1 | exact absurd h hb1 | exact absurd h hc1
          | exact absurd (by subst h; exact (hz5 _).1) hab
          | exact absurd (by subst h; exact (hz5 _).1) hbc
          | exact absurd (by subst h; exact (hz5 _).1) hca
          | simp [h]
    rw [unweightedGroupCycleLoss_def, fixedGroupCycleLoss_def, fixedGroupAdj_edgeGroupAssign_q]
    exact (activeTriangles_zero_of_noiseless_verts_q hdiag hverts (Real.pi / 8) (Real.pi / 8)
      (Real.pi / 4) (by positivity) (by positivity) (by ring)
      (by simp only [unweightedGroupAdj_apply, h23, ↓reduceIte]; rw [hs23]; simp [quad6A])
      (by simp only [unweightedGroupAdj_apply, h34, ↓reduceIte]; rw [hs34]; simp [quad6A])
      (by simp only [unweightedGroupAdj_apply, h42, ↓reduceIte]; rw [hs42]; simp [quad6A])
      (by simp only [unweightedGroupAdj_apply, h32, ↓reduceIte]; rw [hs32]; simp [quad6A])
      (by simp only [unweightedGroupAdj_apply, h24, ↓reduceIte]; rw [hs24]; simp [quad6A])
      (by simp only [unweightedGroupAdj_apply, h43, ↓reduceIte]; rw [hs43]; simp [quad6A])
      (by linarith [Real.pi_pos])).1
  have hg1 : unweightedGroupCycleLoss quad6A quad6R 1 = 0 := by
    have hdiag : ∀ i : Fin 6, unweightedGroupAdj quad6A quad6R 1 i i = 0 := fun i ↦ by
      simp [unweightedGroupAdj_apply, unweightedSkewAdj_apply]
    have h0_nb : ∀ u : Fin 6, unweightedGroupAdj quad6A quad6R 1 0 u ≠ 0 ∨
        unweightedGroupAdj quad6A quad6R 1 u 0 ≠ 0 → u = 2 ∨ u = 3 := fun u hu ↦ by
      rcases fin6_cases_q u with rfl|rfl|rfl|rfl|rfl|rfl
      · exfalso; rcases hu with h | h <;> exact h (hdiag 0)
      · exfalso; rcases hu with h | h <;> apply h <;> simp [unweightedGroupAdj_apply, h01, h10]
      · left; rfl
      · right; rfl
      all_goals exfalso; rcases hu with h | h <;> apply h <;>
        (rw [unweightedGroupAdj_apply]; split_ifs <;> first
         | exact unweightedSkewAdj_zero_of_zero_q (by simp [quad6A]) (by simp [quad6A])
         | rfl)
    have h23_z : unweightedGroupAdj quad6A quad6R 1 2 3 = 0 ∧
        unweightedGroupAdj quad6A quad6R 1 3 2 = 0 := by
      simp [unweightedGroupAdj_apply, h23, h32]
    have hno0 : ∀ {a b c : Fin 6},
        (a, b, c) ∈ activeTriangles (unweightedGroupAdj quad6A quad6R 1) →
        a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 := by
      intro a b c ht
      obtain ⟨hab, hbc, hca⟩ := activeTriangles_edges_ne_zero_q ht
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl
        rcases h0_nb b (.inl hab) with rfl | rfl <;> rcases h0_nb c (.inr hca) with rfl | rfl
        all_goals first | exact hbc (hdiag _) | exact hbc h23_z.1 | exact hbc h23_z.2
      · rintro rfl
        rcases h0_nb c (.inl hbc) with rfl | rfl <;> rcases h0_nb a (.inr hab) with rfl | rfl
        all_goals first | exact hca (hdiag _) | exact hca h23_z.1 | exact hca h23_z.2
      · rintro rfl
        rcases h0_nb a (.inl hca) with rfl | rfl <;> rcases h0_nb b (.inr hbc) with rfl | rfl
        all_goals first | exact hab (hdiag _) | exact hab h23_z.1 | exact hab h23_z.2
    have h2_nb : ∀ u : Fin 6, unweightedGroupAdj quad6A quad6R 1 2 u ≠ 0 ∨
        unweightedGroupAdj quad6A quad6R 1 u 2 ≠ 0 → u = 0 ∨ u = 1 := fun u hu ↦ by
      rcases fin6_cases_q u with rfl|rfl|rfl|rfl|rfl|rfl
      · left; rfl
      · right; rfl
      · exfalso; rcases hu with h | h <;> exact h (hdiag 2)
      · exfalso; rcases hu with h | h <;> apply h <;> simp [unweightedGroupAdj_apply, h23, h32]
      · exfalso; rcases hu with h | h <;> apply h <;> simp [unweightedGroupAdj_apply, h24, h42]
      · exfalso; rcases hu with h | h <;> apply h <;>
          (rw [unweightedGroupAdj_apply]; split_ifs <;> first
           | exact unweightedSkewAdj_zero_of_zero_q (by simp [quad6A]) (by simp [quad6A])
           | rfl)
    have h3_nb : ∀ u : Fin 6, unweightedGroupAdj quad6A quad6R 1 3 u ≠ 0 ∨
        unweightedGroupAdj quad6A quad6R 1 u 3 ≠ 0 → u = 0 ∨ u = 1 := fun u hu ↦ by
      rcases fin6_cases_q u with rfl|rfl|rfl|rfl|rfl|rfl
      · left; rfl
      · right; rfl
      · exfalso; rcases hu with h | h <;> apply h <;> simp [unweightedGroupAdj_apply, h23, h32]
      · exfalso; rcases hu with h | h <;> exact h (hdiag 3)
      · exfalso; rcases hu with h | h <;> apply h <;> simp [unweightedGroupAdj_apply, h34, h43]
      · exfalso; rcases hu with h | h <;> apply h <;>
          (rw [unweightedGroupAdj_apply]; split_ifs <;> first
           | exact unweightedSkewAdj_zero_of_zero_q (by simp [quad6A]) (by simp [quad6A])
           | rfl)
    have hno2 : ∀ {a b c : Fin 6},
        (a, b, c) ∈ activeTriangles (unweightedGroupAdj quad6A quad6R 1) →
        a ≠ 2 ∧ b ≠ 2 ∧ c ≠ 2 := by
      intro a b c ht
      obtain ⟨hab, hbc, hca⟩ := activeTriangles_edges_ne_zero_q ht
      obtain ⟨ha0, hb0, hc0⟩ := hno0 ht
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl; have hb := (h2_nb b (.inl hab)).resolve_left hb0
        have hc := (h2_nb c (.inr hca)).resolve_left hc0
        subst hb; subst hc; exact hbc (hdiag 1)
      · rintro rfl; have hc := (h2_nb c (.inl hbc)).resolve_left hc0
        have ha := (h2_nb a (.inr hab)).resolve_left ha0
        subst hc; subst ha; exact hca (hdiag 1)
      · rintro rfl; have ha := (h2_nb a (.inl hca)).resolve_left ha0
        have hb := (h2_nb b (.inr hbc)).resolve_left hb0
        subst ha; subst hb; exact hab (hdiag 1)
    have hno3 : ∀ {a b c : Fin 6},
        (a, b, c) ∈ activeTriangles (unweightedGroupAdj quad6A quad6R 1) →
        a ≠ 3 ∧ b ≠ 3 ∧ c ≠ 3 := by
      intro a b c ht
      obtain ⟨hab, hbc, hca⟩ := activeTriangles_edges_ne_zero_q ht
      obtain ⟨ha0, hb0, hc0⟩ := hno0 ht
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl; have hb := (h3_nb b (.inl hab)).resolve_left hb0
        have hc := (h3_nb c (.inr hca)).resolve_left hc0
        subst hb; subst hc; exact hbc (hdiag 1)
      · rintro rfl; have hc := (h3_nb c (.inl hbc)).resolve_left hc0
        have ha := (h3_nb a (.inr hab)).resolve_left ha0
        subst hc; subst ha; exact hca (hdiag 1)
      · rintro rfl; have ha := (h3_nb a (.inl hca)).resolve_left ha0
        have hb := (h3_nb b (.inr hbc)).resolve_left hb0
        subst ha; subst hb; exact hab (hdiag 1)
    have hverts : ∀ {a b c : Fin 6},
        (a, b, c) ∈ activeTriangles (unweightedGroupAdj quad6A quad6R 1) →
        (a = 5 ∨ a = 4 ∨ a = 1) ∧ (b = 5 ∨ b = 4 ∨ b = 1) ∧
        (c = 5 ∨ c = 4 ∨ c = 1) := by
      intro a b c ht
      obtain ⟨ha0, hb0, hc0⟩ := hno0 ht
      obtain ⟨ha2, hb2, hc2⟩ := hno2 ht
      obtain ⟨ha3, hb3, hc3⟩ := hno3 ht
      refine ⟨?_, ?_, ?_⟩ <;> [rcases fin6_cases_q a with h|h|h|h|h|h;
        rcases fin6_cases_q b with h|h|h|h|h|h; rcases fin6_cases_q c with h|h|h|h|h|h] <;>
        first | exact absurd h ha0 | exact absurd h hb0 | exact absurd h hc0
              | exact absurd h ha2 | exact absurd h hb2 | exact absurd h hc2
              | exact absurd h ha3 | exact absurd h hb3 | exact absurd h hc3
              | simp [h]
    rw [unweightedGroupCycleLoss_def, fixedGroupCycleLoss_def, fixedGroupAdj_edgeGroupAssign_q]
    exact (activeTriangles_zero_of_noiseless_verts_q hdiag hverts (Real.pi / 8) (Real.pi / 8)
      (Real.pi / 4) (by positivity) (by positivity) (by ring)
      (by simp only [unweightedGroupAdj_apply, h54, ↓reduceIte]; rw [hs54]; simp [quad6A])
      (by simp only [unweightedGroupAdj_apply, h41, ↓reduceIte]; rw [hs41]; simp [quad6A])
      (by simp only [unweightedGroupAdj_apply, h15, ↓reduceIte]; rw [hs15]; simp [quad6A])
      (by simp only [unweightedGroupAdj_apply, h45, ↓reduceIte]; rw [hs45]; simp [quad6A])
      (by simp only [unweightedGroupAdj_apply, h51, ↓reduceIte]; rw [hs51]; simp [quad6A])
      (by simp only [unweightedGroupAdj_apply, h14, ↓reduceIte]; rw [hs14]; simp [quad6A])
      (by linarith [Real.pi_pos])).1
  rw [unweightedCycleLoss_def, fixedCycleLoss_def, Fin.sum_univ_two, ← unweightedGroupCycleLoss_def,
    ← unweightedGroupCycleLoss_def, hg0, hg1, add_zero, zero_div]

theorem quad6R_unweighted_jump_on_ray :
    ∀ t ∈ Set.Ioo (0 : ℝ) (Real.pi / 32),
      Real.pi / 864 ≤ unweightedCycleLoss quad6A (quad6R + t • quad6D) := by
  intro t ⟨ht0, ht_lt⟩
  let x := quad6R + t • quad6D
  have hd_norm : ‖quad6D‖ = 1 := by
    rw [Matrix.frobenius_norm_def]
    have hd0 : ∀ i : Fin 6, ∀ l : Fin 2, ‖quad6D i l‖ ^ (2 : ℝ) =
        if i = 0 ∧ l = 0 then 1 else 0 := fun i l ↦ by
      by_cases h : i = 0 ∧ l = 0 <;> simp [quad6D, h]
    have hs : ∑ i : Fin 6, ∑ l : Fin 2, ‖quad6D i l‖ ^ (2 : ℝ) = (1 : ℝ) := by
      simp_rw [hd0]; simp only [Fin.sum_univ_six, Fin.sum_univ_two]; norm_num
    rw [hs]; norm_num
  have hx_ball : ‖x - quad6R‖ < Real.pi / 32 := by
    rw [show x - quad6R = t • quad6D by simp [x], norm_smul, Real.norm_of_nonneg ht0.le, hd_norm,
      mul_one]
    exact ht_lt
  obtain ⟨h12, h20, _, _, _, _, _, _, _, _⟩ := quad6R_assign_near hx_ball
  have h01 : edgeGroupAssign quad6A x 0 1 = 1 := quad6R_assign_01_on_ray t ⟨ht0, ht_lt⟩
  have h01_v : unweightedGroupAdj quad6A x 1 0 1 = Real.pi / 4 := by
    simp only [unweightedGroupAdj_apply, h01, ↓reduceIte, unweightedSkewAdj_apply]
    rw [show quad6A 0 1 = Real.pi / 4 by simp [quad6A], show quad6A 1 0 = 0 by simp [quad6A],
      sub_zero, modTwoPi_eq_self ⟨by positivity, by linarith [Real.pi_pos]⟩]
  have h12_v : unweightedGroupAdj quad6A x 1 1 2 = Real.pi := by
    simp only [unweightedGroupAdj_apply, h12, ↓reduceIte, unweightedSkewAdj_apply]
    rw [show quad6A 1 2 = Real.pi by simp [quad6A], show quad6A 2 1 = 0 by simp [quad6A],
      sub_zero, modTwoPi_eq_self ⟨by positivity, by linarith [Real.pi_pos]⟩]
  have h20_v : unweightedGroupAdj quad6A x 1 2 0 = Real.pi / 4 := by
    simp only [unweightedGroupAdj_apply, h20, ↓reduceIte, unweightedSkewAdj_apply]
    rw [show quad6A 2 0 = Real.pi / 4 by simp [quad6A], show quad6A 0 2 = 0 by simp [quad6A],
      sub_zero, modTwoPi_eq_self ⟨by positivity, by linarith [Real.pi_pos]⟩]
  have hmem : (0, 1, 2) ∈ activeTriangles (unweightedGroupAdj quad6A x 1) := by
    rw [mem_activeTriangles_iff, h01_v, h12_v, h20_v]; positivity
  have hterm : circleDist (unweightedGroupAdj quad6A x 1 0 1 + unweightedGroupAdj quad6A x 1 1 2 +
      unweightedGroupAdj quad6A x 1 2 0) = Real.pi / 2 := by
    rw [h01_v, h12_v, h20_v,
      show Real.pi / 4 + Real.pi + Real.pi / 4 = -(Real.pi / 2) + (1 : ℤ) * (2 * Real.pi)
        by push_cast; ring, circleDist_periodic,
      circleDist_of_mem_Icc_neg_pi_zero_q ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
    ring
  have hsum_ge : Real.pi / 2 ≤ ∑ q ∈ activeTriangles (unweightedGroupAdj quad6A x 1),
      circleDist (unweightedGroupAdj quad6A x 1 q.1 q.2.1 +
        unweightedGroupAdj quad6A x 1 q.2.1 q.2.2 + unweightedGroupAdj quad6A x 1 q.2.2 q.1) := by
    have hle := Finset.single_le_sum
      (f := fun q : Fin 6 × Fin 6 × Fin 6 ↦ circleDist (unweightedGroupAdj quad6A x 1 q.1 q.2.1 +
        unweightedGroupAdj quad6A x 1 q.2.1 q.2.2 + unweightedGroupAdj quad6A x 1 q.2.2 q.1))
      (fun q _ ↦ circleDist_nonneg _) hmem
    linarith
  have hcard_le : ((activeTriangles (unweightedGroupAdj quad6A x 1)).card : ℝ) ≤ 216 := by
    have hle : (activeTriangles (unweightedGroupAdj quad6A x 1)).card ≤ 216 :=
      (Finset.card_le_univ _).trans_eq (by simp)
    exact_mod_cast hle
  have hcard_pos : (0 : ℝ) < (activeTriangles (unweightedGroupAdj quad6A x 1)).card :=
    Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨_, hmem⟩)
  have hg1_ge : Real.pi / 432 ≤ unweightedGroupCycleLoss quad6A x 1 := by
    rw [unweightedGroupCycleLoss_def, fixedGroupCycleLoss_def, fixedGroupAdj_edgeGroupAssign_q]
    calc Real.pi / 432 = (Real.pi / 2) / 216 := by ring
      _ ≤ (Real.pi / 2) / (activeTriangles (unweightedGroupAdj quad6A x 1)).card :=
          div_le_div_of_nonneg_left (by positivity) hcard_pos hcard_le
      _ ≤ (∑ q ∈ activeTriangles (unweightedGroupAdj quad6A x 1),
            circleDist (unweightedGroupAdj quad6A x 1 q.1 q.2.1 +
              unweightedGroupAdj quad6A x 1 q.2.1 q.2.2 +
              unweightedGroupAdj quad6A x 1 q.2.2 q.1)) /
            (activeTriangles (unweightedGroupAdj quad6A x 1)).card :=
          div_le_div_of_nonneg_right hsum_ge hcard_pos.le
  have hg0_ge : 0 ≤ unweightedGroupCycleLoss quad6A x 0 := by
    rw [unweightedGroupCycleLoss_def, fixedGroupCycleLoss_def]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ circleDist_nonneg _) (Nat.cast_nonneg _)
  rw [unweightedCycleLoss_def, fixedCycleLoss_def, Fin.sum_univ_two, ← unweightedGroupCycleLoss_def,
    ← unweightedGroupCycleLoss_def]
  linarith

theorem quad6R_not_strict : ¬ IsStrictEdgeGroupAssign quad6A quad6R := by
  intro hs
  rw [isStrictEdgeGroupAssign_iff] at hs
  have hlt := hs 0 1 (.inl (by simp [quad6A, Real.pi_pos.ne'])) 1
    (by rw [quad6R_assign_01_at_zero]; decide)
  rw [quad6R_assign_01_at_zero, kGroupResidual_z_q quad6R 0 1 0 (by simp [quad6A]),
    kGroupResidual_z_q quad6R 1 1 0 (by simp [quad6A]),
    kGroupResidual_nz_q quad6A quad6R 0 0 1 (by simp [quad6A, Real.pi_pos.ne']),
    kGroupResidual_nz_q quad6A quad6R 1 0 1 (by simp [quad6A, Real.pi_pos.ne'])] at hlt
  simp [quad6A, quad6R] at hlt

theorem quad6R_kUpsetLoss_pos : 0 < kUpsetLoss quad6A quad6R := by
  rw [kUpsetLoss_def, quad6A_nonzeroCount]
  refine div_pos ?_ (by positivity)
  rw [norm_pos_iff]; intro hzero
  have hz12 : kResidualMatrix quad6A quad6R 1 2 = 0 := by
    have := congr_fun (congr_fun hzero 1) 2; simpa using this
  have h012 : kGroupResidualMatrix quad6A quad6R 0 1 2 = Real.pi / 2 := by
    rw [kGroupResidual_nz_q quad6A quad6R 0 1 2 (by simp [quad6A, Real.pi_pos.ne']),
      show quad6R 1 0 - quad6R 2 0 - quad6A 1 2 = -(Real.pi / 2) + (-1 : ℤ) * (2 * Real.pi)
        by simp [quad6R, quad6A]; ring, circleDist_periodic,
      circleDist_of_mem_Icc_neg_pi_zero_q ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
    ring
  have h112 : kGroupResidualMatrix quad6A quad6R 1 1 2 = Real.pi / 4 := by
    rw [kGroupResidual_nz_q quad6A quad6R 1 1 2 (by simp [quad6A, Real.pi_pos.ne']),
      show quad6R 1 1 - quad6R 2 1 - quad6A 1 2 = Real.pi / 4 + (-1 : ℤ) * (2 * Real.pi)
        by simp [quad6R, quad6A]; ring, circleDist_periodic,
      circleDist_of_mem_Icc_zero_pi_q ⟨by positivity, by linarith [Real.pi_pos]⟩]
  have hmin12 : kResidualMatrix quad6A quad6R 1 2 = Real.pi / 4 := by
    rw [kResidual_eq_of_fin2_lt_q (by decide : (1 : Fin 2) ≠ 0)
      (by rw [h012, h112]; linarith [Real.pi_pos]), h112]
  linarith [Real.pi_pos]

theorem quad6D_norm_one : ‖quad6D‖ = 1 := by
  rw [Matrix.frobenius_norm_def]
  have hd0 : ∀ i : Fin 6, ∀ l : Fin 2, ‖quad6D i l‖ ^ (2 : ℝ) =
      if i = 0 ∧ l = 0 then 1 else 0 := fun i l ↦ by
    by_cases h : i = 0 ∧ l = 0 <;> simp [quad6D, h]
  have hs : ∑ i : Fin 6, ∑ l : Fin 2, ‖quad6D i l‖ ^ (2 : ℝ) = (1 : ℝ) := by
    simp_rw [hd0]; simp only [Fin.sum_univ_six, Fin.sum_univ_two]; norm_num
  rw [hs]; norm_num

end Papers.arxiv_2310_05842
