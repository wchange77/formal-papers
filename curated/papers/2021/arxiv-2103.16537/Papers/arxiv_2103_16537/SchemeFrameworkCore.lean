module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esten Nicolai Wøien, Markus Grasmair, "A
   PDE-based Method for Shape Registration", arXiv:2103.16537, https://arxiv.org/abs/2103.16537.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16537.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Half-Relaxed Grid Limit Engine on $[0, 1]^2$

Cartesian grid geometry on $[0, 1]_{1/N}^2$ and the Barles–Souganidis half-relaxed limit
machinery for stationary Hamilton–Jacobi–Bellman discretisations on $(0, 1]^2$.

## Main declarations

* `Papers.arxiv_2103_16537.inner_eq_sum_fin2`, `norm_sq_eq_fin2`, `norm_eq_sqrt_fin2`,
  `abs_apply_le_norm_fin2`: planar Euclidean inner-product and norm coordinate identities.
* `Papers.arxiv_2103_16537.finite_grid01`, `grid01_eq_union`,
  `exists_grid01_dist_le`: compactness, finiteness, inflow/interior partition, and $O(1 / N)$
  approximation properties of `grid01 N`.
* `Papers.arxiv_2103_16537.upperHalfRelaxed`, `lowerHalfRelaxed`,
  `abs_upperHalfRelaxed_le`, `lowerHalfRelaxed_le_upperHalfRelaxed`,
  `upperSemicontinuousOn_upperHalfRelaxed`, `lowerSemicontinuousOn_lowerHalfRelaxed`:
  boundedness, ordering, and semicontinuity of half-relaxed grid limits on $[0, 1]^2$.
* `Papers.arxiv_2103_16537.exists_seq_tendsto_upperHalfRelaxed`,
  `exists_gridInterior_max_seq_of_strictTouchesFromAbove`,
  `convergesOnGrid_of_halfRelaxed_sandwich`, `upperHalfRelaxed_sq_eq`,
  `strictTouchesFromAbove_add_norm_sq`, `tendsto_backward_diff_quotient`: attaining grid
  sequences, discrete-maximum touching transfer on $(0, 1]^2$, uniform grid convergence
  from half-relaxed sandwiching, quadratic half-relaxed commutation, and directional
  finite-difference Taylor convergence.

## Source correspondence

* `chapters/dphjb.tex`: `\label{sec:schemeu}`, `\label{thm:scheme2}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_16537

open Filter InnerProductSpace Metric Set Topology
open scoped ENNReal Gradient NNReal

/-! ### Section 1: Cartesian Grid Geometry on $[0, 1]^2$ -/

@[simp]
theorem vec2_add (a₁ a₂ b₁ b₂ : ℝ) : vec2 (a₁ + b₁) (a₂ + b₂) = vec2 a₁ a₂ + vec2 b₁ b₂ := by
  rw [vec2_def, vec2_def, vec2_def]; ext i; fin_cases i <;> rfl

@[simp]
theorem vec2_sub (a₁ a₂ b₁ b₂ : ℝ) : vec2 (a₁ - b₁) (a₂ - b₂) = vec2 a₁ a₂ - vec2 b₁ b₂ := by
  rw [vec2_def, vec2_def, vec2_def]; ext i; fin_cases i <;> rfl

@[simp]
theorem vec2_smul (c a₁ a₂ : ℝ) : vec2 (c * a₁) (c * a₂) = c • vec2 a₁ a₂ := by
  rw [vec2_def, vec2_def]; ext i; fin_cases i <;> rfl

theorem inner_eq_sum_fin2 (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

theorem norm_sq_eq_fin2 (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_fin2]; ring

theorem norm_eq_sqrt_fin2 (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
  rw [← norm_sq_eq_fin2, Real.sqrt_sq (norm_nonneg x)]

theorem abs_apply_le_norm_fin2 (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  have hsq : x i ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_fin2]; fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  simpa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg x)] using Real.sqrt_le_sqrt hsq

/-- Continuous linear evaluation of coordinate `i` on Euclidean $\mathbb{R}^2$. -/
def coordCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i

/-- Definitional unfolding of `coordCLM`. -/
theorem coordCLM_def (i : Fin 2) : coordCLM i = EuclideanSpace.proj i := by rfl

@[simp]
theorem coordCLM_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : coordCLM i x = x i := by
  rw [coordCLM_def]; rfl

theorem continuous_apply_fin2 (i : Fin 2) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
  (coordCLM i).continuous

private theorem isCompact_box01_core : IsCompact box01 := by
  have heq : box01 = (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    ext x
    simp only [mem_box01_iff, Set.mem_image, Set.mem_prod, Set.mem_Icc]
    exact ⟨fun hx ↦ ⟨(x 0, x 1), hx, vec2_eta x⟩,
      by rintro ⟨⟨a, b⟩, hab, rfl⟩; simpa using hab⟩
  rw [heq]
  have hcont : Continuous (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) =
      fun p : ℝ × ℝ ↦ p.1 • vec2 1 0 + p.2 • vec2 0 1 by
        ext p i; fin_cases i <;> simp [vec2_def]]
    exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  exact (isCompact_Icc.prod isCompact_Icc).image hcont

theorem hjbDomain_subset_box01 : hjbDomain ⊆ box01 := fun _ hx ↦ by
  rw [mem_hjbDomain_iff] at hx
  exact mem_box01_iff.mpr ⟨⟨hx.1.1.le, hx.1.2⟩, ⟨hx.2.1.le, hx.2.2⟩⟩

@[simp]
theorem mem_grid01_iff {N : ℕ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ grid01 N ↔
      ∃ i j : ℕ, i ≤ N ∧ j ≤ N ∧ x = vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N) := by
  rw [grid01_def]; rfl

@[simp]
theorem mem_gridInterior_iff {N : ℕ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ gridInterior N ↔
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ N ∧ 1 ≤ j ∧ j ≤ N ∧
        x = vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N) := by
  rw [gridInterior_def]; rfl

@[simp]
theorem mem_gridBoundary_iff {N : ℕ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ gridBoundary N ↔ x ∈ grid01 N ∧ x ∈ inflowBoundary := by
  rw [gridBoundary_def]; rfl

theorem gridStep_pos {N : ℕ} (hN : 1 ≤ N) : 0 < gridStep N := by
  rw [gridStep_def]; exact one_div_pos.mpr (by exact_mod_cast (show 0 < N by omega))

theorem gridStep_nonneg (N : ℕ) : 0 ≤ gridStep N := by rw [gridStep_def]; positivity

theorem mul_gridStep_self {N : ℕ} (hN : 1 ≤ N) : (N : ℝ) * gridStep N = 1 := by
  rw [gridStep_def]; have : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  field_simp

theorem tendsto_gridStep_atTop : Tendsto gridStep atTop (𝓝 0) :=
  (funext gridStep_def : gridStep = fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) ▸
    tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)

theorem grid01_subset_box01 (N : ℕ) : grid01 N ⊆ box01 := by
  intro x hx; rw [mem_grid01_iff] at hx; rcases hx with ⟨i, j, hi, hj, hx⟩
  rw [hx, mem_box01_iff, vec2_zero_apply, vec2_one_apply]
  by_cases hN : N = 0
  · subst hN; simp [gridStep_def]
  · have hN1 := Nat.one_le_iff_ne_zero.mpr hN
    have hbd (m : ℕ) (hm : m ≤ N) : (m : ℝ) * gridStep N ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (gridStep_nonneg N)).trans_eq
        (mul_gridStep_self hN1)
    exact ⟨⟨mul_nonneg (Nat.cast_nonneg i) (gridStep_nonneg N), hbd i hi⟩,
      ⟨mul_nonneg (Nat.cast_nonneg j) (gridStep_nonneg N), hbd j hj⟩⟩

theorem gridInterior_subset_grid01 (N : ℕ) : gridInterior N ⊆ grid01 N := fun x hx ↦ by
  rw [mem_gridInterior_iff] at hx; rcases hx with ⟨i, j, _, hi, _, hj, hx⟩
  exact mem_grid01_iff.mpr ⟨i, j, hi, hj, hx⟩

theorem gridInterior_subset_hjbDomain {N : ℕ} (hN : 1 ≤ N) : gridInterior N ⊆ hjbDomain := by
  intro x hx_int
  have hbox := grid01_subset_box01 N (gridInterior_subset_grid01 N hx_int)
  rw [mem_gridInterior_iff] at hx_int; rcases hx_int with ⟨i, j, hi1, _, hj1, _, hx⟩
  rw [mem_box01_iff, hx, vec2_zero_apply, vec2_one_apply] at hbox
  rw [mem_hjbDomain_iff, hx, vec2_zero_apply, vec2_one_apply]
  exact ⟨⟨mul_pos (by exact_mod_cast (show 0 < i by omega)) (gridStep_pos hN), hbox.1.2⟩,
    ⟨mul_pos (by exact_mod_cast (show 0 < j by omega)) (gridStep_pos hN), hbox.2.2⟩⟩

theorem disjoint_gridBoundary_gridInterior {N : ℕ} (hN : 1 ≤ N) :
    Disjoint (gridBoundary N) (gridInterior N) := by
  rw [Set.disjoint_left]
  intro x hbd hint
  have hdom := gridInterior_subset_hjbDomain hN hint
  rw [mem_hjbDomain_iff] at hdom
  rw [mem_gridBoundary_iff, mem_inflowBoundary_iff] at hbd
  rcases hbd.2.2 with h0 | h1 <;> linarith

theorem grid01_eq_union (N : ℕ) :
    grid01 N = gridBoundary N ∪ gridInterior N := by
  ext x; constructor
  · intro hx
    have hx_g := hx
    rw [mem_grid01_iff] at hx
    rcases hx with ⟨i, j, hi, hj, rfl⟩
    by_cases hij : i = 0 ∨ j = 0
    · left
      rw [mem_gridBoundary_iff, mem_inflowBoundary_iff]
      refine ⟨hx_g, grid01_subset_box01 N hx_g, ?_⟩
      rcases hij with rfl | rfl <;> simp
    · right
      push Not at hij
      exact mem_gridInterior_iff.mpr ⟨i, j, by omega, hi, by omega, hj, rfl⟩
  · rintro (h | h)
    · exact (mem_gridBoundary_iff.mp h).1
    · exact gridInterior_subset_grid01 N h

theorem finite_grid01 (N : ℕ) : (grid01 N).Finite := by
  let S : Finset (ℕ × ℕ) := Finset.Iic N ×ˢ Finset.Iic N
  have hsub : grid01 N ⊆
      (fun p : ℕ × ℕ ↦ vec2 ((p.1 : ℝ) * gridStep N) ((p.2 : ℝ) * gridStep N)) ''
        (S : Set (ℕ × ℕ)) := by
    intro x hx
    rw [mem_grid01_iff] at hx
    rcases hx with ⟨i, j, hi, hj, rfl⟩
    exact ⟨(i, j), Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Finset.mem_Iic.mpr hi, Finset.mem_Iic.mpr hj⟩), rfl⟩
  exact (S.finite_toSet.image _).subset hsub

theorem zero_mem_grid01 (N : ℕ) : (0 : EuclideanSpace ℝ (Fin 2)) ∈ grid01 N :=
  mem_grid01_iff.mpr ⟨0, 0, Nat.zero_le N, Nat.zero_le N, by simp⟩

/-- Every point of $[0, 1]^2$ is within $\sqrt{2} h$ of a Cartesian grid node in `grid01 N`. -/
theorem exists_grid01_dist_le {N : ℕ} (hN : 1 ≤ N) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ box01) :
    ∃ y ∈ grid01 N, dist y x ≤ Real.sqrt 2 * gridStep N := by
  rw [mem_box01_iff] at hx
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let i := ⌊x 0 * (N : ℝ)⌋₊
  let j := ⌊x 1 * (N : ℝ)⌋₊
  have hiN : i ≤ N := Nat.floor_le_of_le (mul_le_of_le_one_left hNpos.le hx.1.2)
  have hjN : j ≤ N := Nat.floor_le_of_le (mul_le_of_le_one_left hNpos.le hx.2.2)
  refine ⟨vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N),
    mem_grid01_iff.mpr ⟨i, j, hiN, hjN, rfl⟩, ?_⟩
  have hcoord (t : ℝ) (ht0 : 0 ≤ t) :
      |((⌊t * (N : ℝ)⌋₊ : ℕ) : ℝ) * gridStep N - t| ≤ gridStep N := by
    have h1 : ((⌊t * (N : ℝ)⌋₊ : ℕ) : ℝ) ≤ t * (N : ℝ) :=
      Nat.floor_le (mul_nonneg ht0 hNpos.le)
    have h2 : t * (N : ℝ) < ((⌊t * (N : ℝ)⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hle1 : ((⌊t * (N : ℝ)⌋₊ : ℕ) : ℝ) * gridStep N ≤ t := by
      rw [gridStep_def, mul_one_div, div_le_iff₀ hNpos]
      exact h1
    have hle2 : t - gridStep N ≤ ((⌊t * (N : ℝ)⌋₊ : ℕ) : ℝ) * gridStep N := by
      rw [gridStep_def, mul_one_div, le_div_iff₀ hNpos, sub_mul, div_mul_cancel₀ _ hNpos.ne']
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hd0 := hcoord (x 0) hx.1.1
  have hd1 := hcoord (x 1) hx.2.1
  rw [dist_eq_norm, norm_eq_sqrt_fin2]
  have hsq : (vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N) - x) 0 ^ 2 +
      (vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N) - x) 1 ^ 2 ≤
      (Real.sqrt 2 * gridStep N) ^ 2 := by
    simp only [PiLp.sub_apply, vec2_zero_apply, vec2_one_apply, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h0sq : ((i : ℝ) * gridStep N - x 0) ^ 2 ≤ (gridStep N) ^ 2 := by
      nlinarith [abs_le.mp hd0, gridStep_nonneg N]
    have h1sq : ((j : ℝ) * gridStep N - x 1) ^ 2 ≤ (gridStep N) ^ 2 := by
      nlinarith [abs_le.mp hd1, gridStep_nonneg N]
    linarith
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) (gridStep_nonneg N)))

/-! ### Section 2: Half-Relaxed Grid Limit Engine on $[0, 1]^2$ -/

/-- Barles–Souganidis upper half-relaxed grid limit $\overline{u}(x)$ on $[0, 1]^2$. -/
def upperHalfRelaxed (uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sInf {L : ℝ | ∃ r > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ y ∈ grid01 N, dist y x < r → uSeq N y ≤ L}

/-- Definitional unfolding of `upperHalfRelaxed`. -/
theorem upperHalfRelaxed_def (uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    upperHalfRelaxed uSeq x =
      sInf {L : ℝ | ∃ r > 0, ∃ N₀ : ℕ,
        ∀ N ≥ N₀, ∀ y ∈ grid01 N, dist y x < r → uSeq N y ≤ L} := by rfl

/-- Barles–Souganidis lower half-relaxed grid limit $\underline{u}(x) = -\overline{(-u)}(x)$. -/
def lowerHalfRelaxed (uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -upperHalfRelaxed (fun N y ↦ -uSeq N y) x

/-- Definitional unfolding of `lowerHalfRelaxed`. -/
theorem lowerHalfRelaxed_def (uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    lowerHalfRelaxed uSeq x = -upperHalfRelaxed (fun N y ↦ -uSeq N y) x := by rfl

@[simp]
theorem lowerHalfRelaxed_apply (uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    lowerHalfRelaxed uSeq x = -upperHalfRelaxed (fun N y ↦ -uSeq N y) x :=
  lowerHalfRelaxed_def uSeq x

private lemma exists_grid_near {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01)
    {r : ℝ} (hr : 0 < r) (N₀ : ℕ) :
    ∃ N ≥ max N₀ 1, ∃ y ∈ grid01 N, dist y x < r := by
  have htend : Tendsto (fun N ↦ Real.sqrt 2 * gridStep N) atTop (𝓝 0) := by
    simpa using tendsto_gridStep_atTop.const_mul (Real.sqrt 2)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds hr))
  let N := max (max N₀ 1) N₁
  obtain ⟨y, hy, hdist⟩ := exists_grid01_dist_le (N := N) (by omega) hx
  exact ⟨N, le_max_left _ _, y, hy, hdist.trans_lt (hN₁ N (le_max_right _ _))⟩

private lemma upperHalfRelaxed_bdd {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {M : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01)
    (hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uSeq N y| ≤ M) :
    let B : Set ℝ := {L : ℝ | ∃ r > 0, ∃ N₀ : ℕ,
      ∀ N ≥ N₀, ∀ y ∈ grid01 N, dist y x < r → uSeq N y ≤ L}
    B.Nonempty ∧ BddBelow B := by
  obtain ⟨N_M, hNM⟩ := eventually_atTop.mp hbd
  refine ⟨⟨M, 1, zero_lt_one, N_M, fun N hN y hy _ ↦ (abs_le.mp (hNM N hN y hy)).2⟩,
    ⟨-M, fun L ⟨r, hr, N₀, hL⟩ ↦ ?_⟩⟩
  obtain ⟨N, hN, y, hy, hdy⟩ := exists_grid_near hx hr (max N₀ N_M)
  have h1 := (abs_le.mp (hNM N ((le_max_right N₀ N_M).trans ((le_max_left _ 1).trans hN)) y hy)).1
  have h2 := hL N ((le_max_left N₀ N_M).trans ((le_max_left _ 1).trans hN)) y hy hdy
  linarith

/-- Uniform grid boundedness transfers to `upperHalfRelaxed` on $[0, 1]^2$. -/
theorem abs_upperHalfRelaxed_le {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {M : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01)
    (hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uSeq N y| ≤ M) :
    |upperHalfRelaxed uSeq x| ≤ M := by
  rw [upperHalfRelaxed_def]
  obtain ⟨hne, hbb⟩ := upperHalfRelaxed_bdd hx hbd
  obtain ⟨N_M, hNM⟩ := eventually_atTop.mp hbd
  refine abs_le.mpr ⟨le_csInf hne fun L ⟨r, hr, N₀, hL⟩ ↦ ?_,
    csInf_le hbb ⟨1, zero_lt_one, N_M, fun N hN y hy _ ↦ (abs_le.mp (hNM N hN y hy)).2⟩⟩
  obtain ⟨N, hN, y, hy, hdy⟩ := exists_grid_near hx hr (max N₀ N_M)
  linarith [(abs_le.mp (hNM N ((le_max_right N₀ N_M).trans ((le_max_left _ 1).trans hN)) y hy)).1,
    hL N ((le_max_left N₀ N_M).trans ((le_max_left _ 1).trans hN)) y hy hdy]

/-- Uniform grid boundedness transfers to `lowerHalfRelaxed` on $[0, 1]^2$. -/
theorem abs_lowerHalfRelaxed_le {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {M : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01)
    (hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uSeq N y| ≤ M) :
    |lowerHalfRelaxed uSeq x| ≤ M := by
  rw [lowerHalfRelaxed_apply, abs_neg]
  exact abs_upperHalfRelaxed_le hx (hbd.mono fun N hN y hy ↦ by simpa [abs_neg] using hN y hy)

/-- Pointwise ordering $\underline{u}(x) \le \overline{u}(x)$ on $[0, 1]^2$. -/
theorem lowerHalfRelaxed_le_upperHalfRelaxed {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {M : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01)
    (hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uSeq N y| ≤ M) :
    lowerHalfRelaxed uSeq x ≤ upperHalfRelaxed uSeq x := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hbd_neg : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |-uSeq N y| ≤ M :=
    hbd.mono fun N hN y hy ↦ by simpa [abs_neg] using hN y hy
  have hlt1 : upperHalfRelaxed uSeq x < upperHalfRelaxed uSeq x + ε / 2 := by linarith
  have hlt2 : upperHalfRelaxed (fun N y ↦ -uSeq N y) x <
      upperHalfRelaxed (fun N y ↦ -uSeq N y) x + ε / 2 := by linarith
  rw [upperHalfRelaxed_def] at hlt1 hlt2
  obtain ⟨L₁, ⟨r₁, hr₁, N₁, hL₁⟩, hL₁_lt⟩ :=
    exists_lt_of_csInf_lt (upperHalfRelaxed_bdd hx hbd).1 hlt1
  obtain ⟨L₂, ⟨r₂, hr₂, N₂, hL₂⟩, hL₂_lt⟩ :=
    exists_lt_of_csInf_lt (upperHalfRelaxed_bdd hx hbd_neg).1 hlt2
  obtain ⟨N, hN, y, hy, hdy⟩ := exists_grid_near hx (lt_min hr₁ hr₂) (max N₁ N₂)
  have hu1 := hL₁ N ((le_max_left N₁ N₂).trans ((le_max_left _ 1).trans hN)) y hy
    (hdy.trans_le (min_le_left _ _))
  have hu2 := hL₂ N ((le_max_right N₁ N₂).trans ((le_max_left _ 1).trans hN)) y hy
    (hdy.trans_le (min_le_right _ _))
  rw [← upperHalfRelaxed_def] at hL₁_lt hL₂_lt
  rw [lowerHalfRelaxed_apply]
  linarith

theorem upperHalfRelaxed_le_of_eventually_le {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {M L : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01)
    (hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uSeq N y| ≤ M)
    (hle : ∃ r > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ y ∈ grid01 N, dist y x < r → uSeq N y ≤ L) :
    upperHalfRelaxed uSeq x ≤ L := by
  rw [upperHalfRelaxed_def]
  exact csInf_le (upperHalfRelaxed_bdd hx hbd).2 hle

/-- Upper semicontinuity of `upperHalfRelaxed uSeq` on $[0, 1]^2$. -/
theorem upperSemicontinuousOn_upperHalfRelaxed {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {M : ℝ} (hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uSeq N y| ≤ M) :
    UpperSemicontinuousOn (upperHalfRelaxed uSeq) box01 := by
  intro x₀ hx₀ c hc
  rw [upperHalfRelaxed_def] at hc
  obtain ⟨L, ⟨r, hr, N₀, hL⟩, hLc⟩ :=
    exists_lt_of_csInf_lt (upperHalfRelaxed_bdd hx₀ hbd).1 hc
  refine eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr
    ⟨r / 2, half_pos hr, fun x hdist hx ↦ ?_⟩)
  refine (upperHalfRelaxed_le_of_eventually_le hx hbd ⟨r / 2, half_pos hr, N₀,
    fun N hN y hy hdy ↦ hL N hN y hy ?_⟩).trans_lt hLc
  exact (dist_triangle y x x₀).trans_lt ((add_lt_add hdy hdist).trans_eq (add_halves r))

/-- Lower semicontinuity of `lowerHalfRelaxed uSeq` on $[0, 1]^2$. -/
theorem lowerSemicontinuousOn_lowerHalfRelaxed {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {M : ℝ} (hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uSeq N y| ≤ M) :
    LowerSemicontinuousOn (lowerHalfRelaxed uSeq) box01 := by
  intro x₀ hx₀ c hc
  have hbd_neg : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |-uSeq N y| ≤ M :=
    hbd.mono fun N hN y hy ↦ by simpa [abs_neg] using hN y hy
  have hmem := upperSemicontinuousOn_upperHalfRelaxed hbd_neg x₀ hx₀ (-c) (by
    change upperHalfRelaxed (fun N y ↦ -uSeq N y) x₀ < -c
    change c < lowerHalfRelaxed uSeq x₀ at hc
    rw [lowerHalfRelaxed_apply] at hc; linarith)
  exact hmem.mono fun x hx ↦ by
    change c < lowerHalfRelaxed uSeq x
    change upperHalfRelaxed (fun N y ↦ -uSeq N y) x < -c at hx
    rw [lowerHalfRelaxed_apply]; linarith

/-- Existence of a grid sequence $y_k \in [0, 1]_{1/N_k}^2$ converging to $x$ and attaining
$\overline{u}(x)$. -/
theorem exists_seq_tendsto_upperHalfRelaxed {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {M : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01)
    (hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uSeq N y| ≤ M) :
    ∃ (NSeq : ℕ → ℕ) (ySeq : ℕ → EuclideanSpace ℝ (Fin 2)),
      StrictMono NSeq ∧
      (∀ k, ySeq k ∈ grid01 (NSeq k)) ∧
      Tendsto ySeq atTop (𝓝 x) ∧
      Tendsto (fun k ↦ uSeq (NSeq k) (ySeq k)) atTop (𝓝 (upperHalfRelaxed uSeq x)) := by
  obtain ⟨hne, _⟩ := upperHalfRelaxed_bdd hx hbd
  have hstep (k Nmin : ℕ) : ∃ N ≥ Nmin, ∃ y ∈ grid01 N,
      dist y x < 1 / (k + 1 : ℝ) ∧
      |uSeq N y - upperHalfRelaxed uSeq x| < 1 / (k + 1 : ℝ) := by
    have hkpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
    have hlt : upperHalfRelaxed uSeq x < upperHalfRelaxed uSeq x + 1 / (k + 1 : ℝ) := by linarith
    rw [upperHalfRelaxed_def] at hlt
    obtain ⟨L, ⟨r, hr, N₀, hL⟩, hL_lt⟩ := exists_lt_of_csInf_lt hne hlt
    have hnot : ¬ ∃ r' > 0, ∃ N' : ℕ, ∀ N ≥ N', ∀ y ∈ grid01 N,
        dist y x < r' → uSeq N y ≤ upperHalfRelaxed uSeq x - 1 / (k + 1 : ℝ) := fun hm ↦ by
      have hle := upperHalfRelaxed_le_of_eventually_le hx hbd hm
      linarith
    push Not at hnot
    obtain ⟨N, hN, y, hy, hdist, hgt⟩ :=
      hnot (min r (1 / (k + 1 : ℝ))) (lt_min hr hkpos) (max N₀ Nmin)
    refine ⟨N, (le_max_right _ _).trans hN, y, hy, hdist.trans_le (min_le_right _ _),
      abs_lt.mpr ⟨by linarith, sub_lt_iff_lt_add'.mpr ?_⟩⟩
    rw [upperHalfRelaxed_def]
    exact (hL N ((le_max_left _ _).trans hN) y hy
      (hdist.trans_le (min_le_left _ _))).trans_lt hL_lt
  let pick (k Nmin : ℕ) : {p : ℕ × EuclideanSpace ℝ (Fin 2) //
      Nmin ≤ p.1 ∧ p.2 ∈ grid01 p.1 ∧ dist p.2 x < 1 / (k + 1 : ℝ) ∧
      |uSeq p.1 p.2 - upperHalfRelaxed uSeq x| < 1 / (k + 1 : ℝ)} :=
    let N := Classical.choose (hstep k Nmin)
    let h1 := Classical.choose_spec (hstep k Nmin)
    let y := Classical.choose h1.2
    let h2 := Classical.choose_spec h1.2
    ⟨(N, y), h1.1, h2.1, h2.2.1, h2.2.2⟩
  let g : (n : ℕ) → {p : ℕ × EuclideanSpace ℝ (Fin 2) //
      p.2 ∈ grid01 p.1 ∧ dist p.2 x < 1 / (n + 1 : ℝ) ∧
      |uSeq p.1 p.2 - upperHalfRelaxed uSeq x| < 1 / (n + 1 : ℝ)} :=
    Nat.rec ⟨(pick 0 0).1, (pick 0 0).2.2⟩
      fun n prev ↦ ⟨(pick (n + 1) (prev.1.1 + 1)).1, (pick (n + 1) (prev.1.1 + 1)).2.2⟩
  refine ⟨fun k ↦ (g k).1.1, fun k ↦ (g k).1.2,
    strictMono_nat_of_lt_succ fun k ↦ (pick (k + 1) ((g k).1.1 + 1)).2.1,
    fun k ↦ (g k).2.1, ?_, ?_⟩ <;>
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨K, fun k hk ↦ ?_⟩
    exact ((by first | exact (g k).2.2.1 | exact (g k).2.2.2 : _ < 1 / (k + 1 : ℝ))).trans_le
      ((one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)).trans
        hK.le)

/-- Existence of a grid sequence $y_k \in [0, 1]_{1/N_k}^2$ converging to $x$ and attaining
$\underline{u}(x)$. -/
theorem exists_seq_tendsto_lowerHalfRelaxed {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {M : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01)
    (hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uSeq N y| ≤ M) :
    ∃ (NSeq : ℕ → ℕ) (ySeq : ℕ → EuclideanSpace ℝ (Fin 2)),
      StrictMono NSeq ∧
      (∀ k, ySeq k ∈ grid01 (NSeq k)) ∧
      Tendsto ySeq atTop (𝓝 x) ∧
      Tendsto (fun k ↦ uSeq (NSeq k) (ySeq k)) atTop (𝓝 (lowerHalfRelaxed uSeq x)) := by
  have hbd_neg : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |-uSeq N y| ≤ M :=
    hbd.mono fun N hN y hy ↦ by simpa [abs_neg] using hN y hy
  obtain ⟨NSeq, ySeq, hmono, hy, hlim, hulim⟩ := exists_seq_tendsto_upperHalfRelaxed hx hbd_neg
  refine ⟨NSeq, ySeq, hmono, hy, hlim, ?_⟩
  rw [lowerHalfRelaxed_apply]
  simpa using hulim.neg

/-- Discrete-maximum touching transfer: if a continuous test function $\psi$ strictly touches
$\overline{u}$ from above on $(0, 1]^2$ at $x_0 \in (0, 1]^2$, then along a sequence
$N_k \to \infty$ there exist local grid maximisers $y_k \in (0, 1]_{1/N_k}^2$ of $u_{N_k} - \psi$
on $[0, 1]_{1/N_k}^2 \cap \overline{B}_r(x_0)$ with $y_k \to x_0$ and
$u_{N_k}(y_k) - \psi(y_k) \to 0$. -/
theorem exists_gridInterior_max_seq_of_strictTouchesFromAbove
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uSeq N y| ≤ M)
    (hψ_cont : Continuous ψ)
    (htouch : TauCeti.PDE.StrictTouchesFromAboveOn hjbDomain (upperHalfRelaxed uSeq) ψ x₀) :
    ∃ (r : ℝ) (NSeq : ℕ → ℕ) (ySeq : ℕ → EuclideanSpace ℝ (Fin 2)),
      0 < r ∧
      StrictMono NSeq ∧
      (∀ k, 1 ≤ NSeq k ∧ ySeq k ∈ gridInterior (NSeq k) ∧ dist (ySeq k) x₀ ≤ r) ∧
      Tendsto ySeq atTop (𝓝 x₀) ∧
      Tendsto (fun k ↦ uSeq (NSeq k) (ySeq k) - ψ (ySeq k)) atTop (𝓝 0) ∧
      ∀ k, ∀ z ∈ grid01 (NSeq k), dist z x₀ ≤ r →
        uSeq (NSeq k) z - ψ z ≤ uSeq (NSeq k) (ySeq k) - ψ (ySeq k) := by
  classical
  rw [TauCeti.PDE.strictTouchesFromAboveOn_iff] at htouch
  rcases htouch with ⟨hx₀, hu_eq, hstrict_ev⟩
  have hx₀_box : x₀ ∈ box01 := hjbDomain_subset_box01 hx₀
  rw [mem_hjbDomain_iff] at hx₀
  obtain ⟨r₀, hr₀, hball_strict⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hstrict_ev)
  set r := min (r₀ / 2) (min (x₀ 0) (x₀ 1) / 2)
  have hr : 0 < r := lt_min (half_pos hr₀) (half_pos (lt_min hx₀.1.1 hx₀.2.1))
  have hK_hjb : ∀ z ∈ box01, dist z x₀ ≤ r → z ∈ hjbDomain := fun z hz hdz ↦ by
    have hr_lt : r < min (x₀ 0) (x₀ 1) :=
      (min_le_right _ _).trans_lt (half_lt_self (lt_min hx₀.1.1 hx₀.2.1))
    have h0 := (abs_apply_le_norm_fin2 (z - x₀) 0).trans_eq (dist_eq_norm z x₀).symm
    have h1 := (abs_apply_le_norm_fin2 (z - x₀) 1).trans_eq (dist_eq_norm z x₀).symm
    rw [PiLp.sub_apply] at h0 h1
    rw [mem_box01_iff] at hz; rw [mem_hjbDomain_iff]
    exact ⟨⟨by linarith [abs_le.mp (h0.trans hdz), min_le_left (x₀ 0) (x₀ 1)], hz.1.2⟩,
      ⟨by linarith [abs_le.mp (h1.trans hdz), min_le_right (x₀ 0) (x₀ 1)], hz.2.2⟩⟩
  have hgrid_int : ∀ {N : ℕ}, 1 ≤ N → ∀ z ∈ grid01 N, dist z x₀ ≤ r → z ∈ gridInterior N := by
    intro N _ z hz hdz
    have hz' : z ∈ gridBoundary N ∪ gridInterior N := by rwa [← grid01_eq_union N]
    rcases hz' with hbd_z | hint_z
    · exfalso
      have hhjb := hK_hjb z (grid01_subset_box01 N hz) hdz
      rw [mem_hjbDomain_iff] at hhjb
      rw [mem_gridBoundary_iff, mem_inflowBoundary_iff] at hbd_z
      rcases hbd_z.2.2 with h0 | h1 <;> linarith
    · exact hint_z
  obtain ⟨N₀Seq, z₀Seq, hN₀_mono, hz₀_grid, hz₀_tend, huz₀_tend⟩ :=
    exists_seq_tendsto_upperHalfRelaxed hx₀_box hbd
  have hev_z : ∀ᶠ k in atTop, 1 ≤ N₀Seq k ∧ dist (z₀Seq k) x₀ ≤ r := by
    filter_upwards [hN₀_mono.tendsto_atTop.eventually (eventually_ge_atTop 1),
      (hz₀_tend.eventually (Metric.ball_mem_nhds x₀ hr))] with k hk1 hk2
    exact ⟨hk1, le_of_lt hk2⟩
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hev_z
  let NSeq : ℕ → ℕ := fun k ↦ N₀Seq (k + k₀)
  let zSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ z₀Seq (k + k₀)
  have hN_mono : StrictMono NSeq := fun a b hab ↦ hN₀_mono (Nat.add_lt_add_right hab k₀)
  have hz_mem : ∀ k, 1 ≤ NSeq k ∧ zSeq k ∈ grid01 (NSeq k) ∧ dist (zSeq k) x₀ ≤ r :=
    fun k ↦ ⟨(hk₀ (k + k₀) (Nat.le_add_left k₀ k)).1, hz₀_grid (k + k₀),
      (hk₀ (k + k₀) (Nat.le_add_left k₀ k)).2⟩
  have hz_tend : Tendsto zSeq atTop (𝓝 x₀) := hz₀_tend.comp (tendsto_add_atTop_nat k₀)
  have huz_tend : Tendsto (fun k ↦ uSeq (NSeq k) (zSeq k)) atTop (𝓝 (upperHalfRelaxed uSeq x₀)) :=
    huz₀_tend.comp (tendsto_add_atTop_nat k₀)
  have hex_max : ∀ k, ∃ y ∈ grid01 (NSeq k) ∩ Metric.closedBall x₀ r,
      ∀ z ∈ grid01 (NSeq k) ∩ Metric.closedBall x₀ r,
        uSeq (NSeq k) z - ψ z ≤ uSeq (NSeq k) y - ψ y := fun k ↦ by
    have hfin : (grid01 (NSeq k) ∩ Metric.closedBall x₀ r).Finite :=
      (finite_grid01 (NSeq k)).subset Set.inter_subset_left
    have hne : hfin.toFinset.Nonempty :=
      hfin.toFinset_nonempty.mpr ⟨zSeq k, (hz_mem k).2.1, Metric.mem_closedBall.mpr (hz_mem k).2.2⟩
    obtain ⟨y, hy, hmax⟩ := hfin.toFinset.exists_max_image (fun z ↦ uSeq (NSeq k) z - ψ z) hne
    exact ⟨y, hfin.mem_toFinset.mp hy, fun z hz ↦ hmax z (hfin.mem_toFinset.mpr hz)⟩
  choose ySeq hySeq hmaxSeq using hex_max
  have hy_tend : Tendsto ySeq atTop (𝓝 x₀) := by
    rw [Metric.tendsto_atTop]; intro ε hε; by_contra! hnot
    let pickSub (m : ℕ) : {k : ℕ // m ≤ k ∧ ε ≤ dist (ySeq k) x₀} :=
      ⟨Classical.choose (hnot m), Classical.choose_spec (hnot m)⟩
    let sub : ℕ → ℕ := Nat.rec (pickSub 0).1 fun _ prev ↦ (pickSub (prev + 1)).1
    have hsub_mono : StrictMono sub := strictMono_nat_of_lt_succ fun j ↦ (pickSub (sub j + 1)).2.1
    have hsub_far : ∀ j, ε ≤ dist (ySeq (sub j)) x₀ := fun
      | 0 => (pickSub 0).2.2 | j + 1 => (pickSub (sub j + 1)).2.2
    obtain ⟨ybar, hybar_K, φ_sub, hφ_mono, hy_sub⟩ :=
      (isCompact_box01_core.inter (isCompact_closedBall x₀ r)).tendsto_subseq fun j ↦
        ⟨grid01_subset_box01 _ (hySeq (sub j)).1, (hySeq (sub j)).2⟩
    have hybar_ne : ybar ≠ x₀ := fun heq ↦ by
      have hlim : Tendsto (fun j ↦ dist (ySeq (sub (φ_sub j))) x₀) atTop (𝓝 0) := by
        simpa [heq] using hy_sub.dist (tendsto_const_nhds (x := x₀))
      linarith [le_of_tendsto_of_tendsto tendsto_const_nhds hlim
        (Filter.Eventually.of_forall fun j ↦ hsub_far (φ_sub j))]
    have hybar_hjb := hK_hjb ybar hybar_K.1 (Metric.mem_closedBall.mp hybar_K.2)
    have hr_lt_r0 : dist ybar x₀ < r₀ :=
      (Metric.mem_closedBall.mp hybar_K.2).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₀))
    have hgap : 0 < ψ ybar - upperHalfRelaxed uSeq ybar :=
      sub_pos.mpr (hball_strict hr_lt_r0 hybar_hjb hybar_ne)
    set δ := (ψ ybar - upperHalfRelaxed uSeq ybar) / 4; have hδ : 0 < δ := by positivity
    have hlt_u : upperHalfRelaxed uSeq ybar < upperHalfRelaxed uSeq ybar + δ := by linarith
    rw [upperHalfRelaxed_def] at hlt_u
    obtain ⟨L, ⟨r', hr', N', hL⟩, hL_lt⟩ :=
      exists_lt_of_csInf_lt (upperHalfRelaxed_bdd hybar_K.1 hbd).1 hlt_u
    rw [← upperHalfRelaxed_def] at hL_lt
    let idx := sub ∘ φ_sub; have hidx := (hsub_mono.comp hφ_mono).tendsto_atTop
    have hdiff_z : Tendsto (fun k ↦ uSeq (NSeq k) (zSeq k) - ψ (zSeq k)) atTop (𝓝 0) := by
      simpa [hu_eq] using huz_tend.sub ((hψ_cont.tendsto x₀).comp hz_tend)
    obtain ⟨j, hNj, hyj_ball, hψj, hzj⟩ :=
      (((hN_mono.tendsto_atTop.comp hidx).eventually (eventually_ge_atTop N')).and
        ((hy_sub.eventually (Metric.ball_mem_nhds ybar hr')).and
          ((((hψ_cont.tendsto ybar).comp hy_sub).eventually (Metric.ball_mem_nhds (ψ ybar) hδ)).and
            ((hdiff_z.comp hidx).eventually (Metric.ball_mem_nhds 0 hδ))))).exists
    have hmax_j := hmaxSeq (idx j) (zSeq (idx j))
      ⟨(hz_mem (idx j)).2.1, Metric.mem_closedBall.mpr (hz_mem (idx j)).2.2⟩
    have hup_j := hL (NSeq (idx j)) hNj (ySeq (idx j)) (hySeq (idx j)).1 hyj_ball
    rw [Real.dist_eq, abs_lt] at hψj hzj; dsimp only [idx, Function.comp_apply, δ] at *; linarith
  have hξ_tend : Tendsto (fun k ↦ uSeq (NSeq k) (ySeq k) - ψ (ySeq k)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro η hη; have hη3 : 0 < η / 3 := by positivity
    have hlt_u : upperHalfRelaxed uSeq x₀ < upperHalfRelaxed uSeq x₀ + η / 3 := by linarith
    rw [upperHalfRelaxed_def] at hlt_u
    obtain ⟨L, ⟨r', hr', N', hL⟩, hL_lt⟩ :=
      exists_lt_of_csInf_lt (upperHalfRelaxed_bdd hx₀_box hbd).1 hlt_u
    rw [← upperHalfRelaxed_def] at hL_lt
    have hdiff_z : Tendsto (fun k ↦ uSeq (NSeq k) (zSeq k) - ψ (zSeq k)) atTop (𝓝 0) := by
      simpa [hu_eq] using huz_tend.sub ((hψ_cont.tendsto x₀).comp hz_tend)
    have hev := ((hN_mono.tendsto_atTop.eventually (eventually_ge_atTop N')).and
      ((hy_tend.eventually (Metric.ball_mem_nhds x₀ hr')).and
        ((((hψ_cont.tendsto x₀).comp hy_tend).eventually (Metric.ball_mem_nhds (ψ x₀) hη3)).and
          (hdiff_z.eventually (Metric.ball_mem_nhds 0 hη3)))))
    refine eventually_atTop.mp (hev.mono fun k ⟨hNk, hyk_ball, hψk, hzk⟩ ↦ ?_)
    have hmax_k := hmaxSeq k (zSeq k)
      ⟨(hz_mem k).2.1, Metric.mem_closedBall.mpr (hz_mem k).2.2⟩
    have hup_k := hL (NSeq k) hNk (ySeq k) (hySeq k).1 hyk_ball
    rw [Real.dist_eq, abs_lt] at hψk hzk ⊢; dsimp only [Function.comp_apply] at *
    exact ⟨by linarith, by linarith⟩
  refine ⟨r, NSeq, ySeq, hr, hN_mono, fun k ↦ ⟨(hz_mem k).1,
    hgrid_int (hz_mem k).1 (ySeq k) (hySeq k).1 (Metric.mem_closedBall.mp (hySeq k).2),
    Metric.mem_closedBall.mp (hySeq k).2⟩, hy_tend, hξ_tend,
    fun k z hz hdz ↦ hmaxSeq k z ⟨hz, Metric.mem_closedBall.mpr hdz⟩⟩

/-- Uniform grid convergence criterion: if $u$ is continuous on $[0, 1]^2$ and
$\overline{u} \le u \le \underline{u}$ on $[0, 1]^2$, then $u_N \to u$ uniformly on
$[0, 1]_{1/N}^2$. -/
theorem convergesOnGrid_of_halfRelaxed_sandwich
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    (hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uSeq N y| ≤ M)
    (hu_cont : ContinuousOn u box01)
    (hsand : ∀ x ∈ box01, upperHalfRelaxed uSeq x ≤ u x ∧ u x ≤ lowerHalfRelaxed uSeq x) :
    ConvergesOnGrid uSeq u := by
  rw [convergesOnGrid_iff]; intro ε hε; by_contra! hnot; rw [Filter.frequently_atTop] at hnot
  let pickSub (m : ℕ) : {p : ℕ × EuclideanSpace ℝ (Fin 2) //
      m ≤ p.1 ∧ p.2 ∈ grid01 p.1 ∧ ε ≤ |uSeq p.1 p.2 - u p.2|} :=
    let N := Classical.choose (hnot m); let h1 := Classical.choose_spec (hnot m)
    let y := Classical.choose h1.2; let h2 := Classical.choose_spec h1.2
    ⟨(N, y), h1.1, h2.1, h2.2⟩
  let sub : ℕ → ℕ × EuclideanSpace ℝ (Fin 2) :=
    Nat.rec (pickSub 0).1 fun _ prev ↦ (pickSub (prev.1 + 1)).1
  have hsub_mono : StrictMono (fun k ↦ (sub k).1) :=
    strictMono_nat_of_lt_succ fun k ↦ (pickSub ((sub k).1 + 1)).2.1
  have hsub_mem : ∀ k,
      (sub k).2 ∈ grid01 (sub k).1 ∧ ε ≤ |uSeq (sub k).1 (sub k).2 - u (sub k).2| := fun
    | 0 => (pickSub 0).2.2 | k + 1 => (pickSub ((sub k).1 + 1)).2.2
  obtain ⟨x₀, hx₀, φ_sub, hφ_mono, hy_sub⟩ := isCompact_box01_core.tendsto_subseq fun k ↦
    grid01_subset_box01 _ (hsub_mem k).1
  have hbd_neg : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |-uSeq N y| ≤ M :=
    hbd.mono fun N hN y hy ↦ by simpa [abs_neg] using hN y hy
  have hlt1 : upperHalfRelaxed uSeq x₀ < u x₀ + ε / 2 := by linarith [(hsand x₀ hx₀).1]
  have hlt2 : upperHalfRelaxed (fun N y ↦ -uSeq N y) x₀ < -u x₀ + ε / 2 := by
    have := (hsand x₀ hx₀).2; rw [lowerHalfRelaxed_apply] at this; linarith
  rw [upperHalfRelaxed_def] at hlt1 hlt2
  obtain ⟨L₁, ⟨r₁, hr₁, N₁, hL₁⟩, hL₁_lt⟩ :=
    exists_lt_of_csInf_lt (upperHalfRelaxed_bdd hx₀ hbd).1 hlt1
  obtain ⟨L₂, ⟨r₂, hr₂, N₂, hL₂⟩, hL₂_lt⟩ :=
    exists_lt_of_csInf_lt (upperHalfRelaxed_bdd hx₀ hbd_neg).1 hlt2
  have hu_tend : Tendsto (fun j ↦ u (sub (φ_sub j)).2) atTop (𝓝 (u x₀)) :=
    (hu_cont x₀ hx₀).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_sub
        (Filter.Eventually.of_forall fun j ↦ grid01_subset_box01 _ (hsub_mem (φ_sub j)).1))
  have hN_tend := hsub_mono.tendsto_atTop.comp hφ_mono.tendsto_atTop
  obtain ⟨j, hNj, hyj, huj⟩ := ((hN_tend.eventually (eventually_ge_atTop (max N₁ N₂))).and
    ((hy_sub.eventually (Metric.ball_mem_nhds x₀ (lt_min hr₁ hr₂))).and
      (hu_tend.eventually (Metric.ball_mem_nhds (u x₀) (half_pos hε))))).exists
  have h1 := hL₁ (sub (φ_sub j)).1 ((le_max_left _ _).trans hNj) (sub (φ_sub j)).2
    (hsub_mem (φ_sub j)).1 (hyj.trans_le (min_le_left _ _))
  have h2 := hL₂ (sub (φ_sub j)).1 ((le_max_right _ _).trans hNj) (sub (φ_sub j)).2
    (hsub_mem (φ_sub j)).1 (hyj.trans_le (min_le_right _ _))
  have hbad := (hsub_mem (φ_sub j)).2; rw [Real.dist_eq, abs_lt] at huj
  linarith [abs_lt.mpr ⟨(by linarith : -ε < uSeq (sub (φ_sub j)).1 (sub (φ_sub j)).2 -
    u (sub (φ_sub j)).2), by linarith⟩]

/-- Non-negativity and quadratic commutation $\overline{u^2}(x) = \overline{u}(x)^2$ for
uniformly bounded non-negative grid sequences on $[0, 1]^2$. -/
theorem upperHalfRelaxed_sq_eq {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01)
    (hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, 0 ≤ uSeq N y ∧ uSeq N y ≤ M) :
    0 ≤ upperHalfRelaxed uSeq x ∧
      upperHalfRelaxed (fun N y ↦ (uSeq N y) ^ 2) x = (upperHalfRelaxed uSeq x) ^ 2 := by
  have hbd_abs : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uSeq N y| ≤ max M 0 :=
    hbd.mono fun N hN y hy ↦ abs_le.mpr
      ⟨by linarith [(hN y hy).1, le_max_right M 0], (hN y hy).2.trans (le_max_left M 0)⟩
  have hbd_sq : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |(uSeq N y) ^ 2| ≤ (max M 0) ^ 2 :=
    hbd.mono fun N hN y hy ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [(hN y hy).1, (hN y hy).2, le_max_left M 0, le_max_right M 0]
  obtain ⟨N₁, y₁, hN₁, hy₁, hy₁_lim, hu₁_lim⟩ := exists_seq_tendsto_upperHalfRelaxed hx hbd_abs
  have hu_nn : 0 ≤ upperHalfRelaxed uSeq x :=
    ge_of_tendsto hu₁_lim ((hN₁.tendsto_atTop.eventually hbd).mono fun k hk ↦ (hk _ (hy₁ k)).1)
  refine ⟨hu_nn, le_antisymm ?_ ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set δ := min 1 (ε / (2 * upperHalfRelaxed uSeq x + 2))
    have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
    have hlt : upperHalfRelaxed uSeq x < upperHalfRelaxed uSeq x + δ := by linarith
    rw [upperHalfRelaxed_def] at hlt
    obtain ⟨L, ⟨r, hr, N₀, hL⟩, hL_lt⟩ :=
      exists_lt_of_csInf_lt (upperHalfRelaxed_bdd hx hbd_abs).1 hlt
    rw [← upperHalfRelaxed_def] at hL_lt
    obtain ⟨N_p, hNp⟩ := eventually_atTop.mp hbd
    refine (upperHalfRelaxed_le_of_eventually_le (L := (upperHalfRelaxed uSeq x + δ) ^ 2)
      hx hbd_sq ⟨r, hr, max N₀ N_p, fun N hN y hy hdy ↦ ?_⟩).trans ?_
    · nlinarith [(hNp N ((le_max_right _ _).trans hN) y hy).1,
        (hL N ((le_max_left _ _).trans hN) y hy hdy).trans hL_lt.le]
    · have hδ2 : δ * (2 * upperHalfRelaxed uSeq x + 2) ≤ ε :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
          (div_mul_cancel₀ ε (by positivity))
      nlinarith [min_le_left 1 (ε / (2 * upperHalfRelaxed uSeq x + 2))]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt : upperHalfRelaxed (fun N y ↦ (uSeq N y) ^ 2) x <
        upperHalfRelaxed (fun N y ↦ (uSeq N y) ^ 2) x + ε := by linarith
    rw [upperHalfRelaxed_def] at hlt
    obtain ⟨L, ⟨r, hr, N₀, hL⟩, hL_lt⟩ :=
      exists_lt_of_csInf_lt (upperHalfRelaxed_bdd hx hbd_sq).1 hlt
    rw [← upperHalfRelaxed_def] at hL_lt
    have hev : ∀ᶠ k in atTop, (uSeq (N₁ k) (y₁ k)) ^ 2 ≤ L := by
      filter_upwards [hN₁.tendsto_atTop.eventually (eventually_ge_atTop N₀),
        hy₁_lim.eventually (Metric.ball_mem_nhds x hr)] with k hk1 hk2
      exact hL (N₁ k) hk1 (y₁ k) (hy₁ k) hk2
    linarith [le_of_tendsto (hu₁_lim.pow 2) hev]

/-- Quadratic strict-touching perturbation: adding $\lVert y - x_0 \rVert^2$ to a smooth test
function touching from above preserves smoothness and the gradient at $x_0$ while making the
touching strict. -/
theorem strictTouchesFromAbove_add_norm_sq {u φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hφ : ContDiff ℝ ⊤ φ)
    (ht : TauCeti.PDE.TouchesFromAboveOn hjbDomain u φ x₀) :
    let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ φ y + ‖y - x₀‖ ^ 2
    ContDiff ℝ ⊤ ψ ∧ TauCeti.PDE.StrictTouchesFromAboveOn hjbDomain u ψ x₀ ∧ ∇ ψ x₀ = ∇ φ x₀ := by
  rw [TauCeti.PDE.touchesFromAboveOn_iff] at ht
  have hsq_cd : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - x₀‖ ^ 2) := by
    have hsub : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y - x₀) :=
      contDiff_id.sub contDiff_const
    simpa [real_inner_self_eq_norm_sq] using hsub.inner ℝ hsub
  refine ⟨hφ.add hsq_cd, ?_, ?_⟩
  · rw [TauCeti.PDE.strictTouchesFromAboveOn_iff]
    refine ⟨ht.1, by simp [ht.2.1], ht.2.2.mono fun y hy hne ↦ ?_⟩
    linarith [sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]
  · change ∇ (φ + fun y ↦ ‖y - x₀‖ ^ 2) x₀ = ∇ φ x₀
    rw [TauCeti.gradient_add (hφ.differentiable (by simp) x₀) (hsq_cd.differentiable (by simp) x₀),
      TauCeti.gradient_norm_sq_sub x₀ x₀, sub_self, smul_zero, add_zero]

/-- Directional backward finite-difference limit for smooth test functions. -/
theorem tendsto_backward_diff_quotient {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x₀ α₀ : EuclideanSpace ℝ (Fin 2)} {ySeq αSeq : ℕ → EuclideanSpace ℝ (Fin 2)}
    {hSeq : ℕ → ℝ} (hψ : ContDiff ℝ ⊤ ψ) (hy : Tendsto ySeq atTop (𝓝 x₀))
    (hα : Tendsto αSeq atTop (𝓝 α₀)) (hh : Tendsto hSeq atTop (𝓝 0))
    (hh_pos : ∀ k, 0 < hSeq k) :
    Tendsto (fun k ↦ (ψ (ySeq k - hSeq k • αSeq k) - ψ (ySeq k)) / hSeq k) atTop
      (𝓝 (-⟪∇ ψ x₀, α₀⟫_ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let p₀ := ∇ ψ x₀
  let r_fn : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ψ z - ⟪p₀, z⟫_ℝ
  have hfderiv_r : ∀ z, HasFDerivAt r_fn (InnerProductSpace.toDual ℝ _ (∇ ψ z - p₀)) z := fun z ↦ by
    have h1 := hasGradientAt_iff_hasFDerivAt.mp (hψ.differentiable (by simp) z).hasGradientAt
    have h2 : HasFDerivAt (fun w ↦ ⟪p₀, w⟫_ℝ) (InnerProductSpace.toDual ℝ _ p₀) z :=
      ((innerSL ℝ p₀).hasFDerivAt (x := z)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
    exact (h1.sub h2).congr_fderiv (map_sub _ _ _).symm
  set Cα := ‖α₀‖ + 2
  have hCα : 0 < Cα := by positivity
  have hcont0 : ∀ᶠ z in 𝓝 x₀, ‖∇ ψ z - p₀‖ < ε / (2 * Cα) := by
    have ht := ((hψ.continuous_gradient (by simp)).tendsto x₀).sub (tendsto_const_nhds (x := p₀))
    rw [sub_self] at ht
    exact (ht.eventually
      (Metric.ball_mem_nhds 0 (show 0 < ε / (2 * Cα) by positivity))).mono fun z hz ↦ by
      simpa [dist_zero_right] using hz
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hcont0
  have hshift_tend : Tendsto (fun k ↦ ySeq k - hSeq k • αSeq k) atTop (𝓝 x₀) := by
    simpa using hy.sub (hh.smul hα)
  have hev := (hy.eventually (Metric.ball_mem_nhds x₀ hδ)).and
    ((hshift_tend.eventually (Metric.ball_mem_nhds x₀ hδ)).and
      (((hα.norm).eventually (Iio_mem_nhds (show ‖α₀‖ < Cα by dsimp [Cα]; linarith))).and
        (((tendsto_const_nhds.inner hα).neg).eventually
          (Metric.ball_mem_nhds (-⟪p₀, α₀⟫_ℝ) (half_pos hε)))))
  refine eventually_atTop.mp (hev.mono fun k ⟨hyk, hsk, hαk, hink⟩ ↦ ?_)
  have hmvt := (convex_ball x₀ δ).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hfderiv_r z).differentiableAt)
    (fun z hz ↦ by
      rw [(hfderiv_r z).fderiv, LinearIsometryEquiv.norm_map]
      exact (hball hz).le) (Metric.mem_ball.mpr hyk) (Metric.mem_ball.mpr hsk)
  have hrem_eq : r_fn (ySeq k - hSeq k • αSeq k) - r_fn (ySeq k) =
      (ψ (ySeq k - hSeq k • αSeq k) - ψ (ySeq k)) + hSeq k * ⟪p₀, αSeq k⟫_ℝ := by
    dsimp only [r_fn]; rw [inner_sub_right, real_inner_smul_right]; ring
  rw [hrem_eq, Real.norm_eq_abs, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_pos (hh_pos k)] at hmvt
  have hquot : |(ψ (ySeq k - hSeq k • αSeq k) - ψ (ySeq k)) / hSeq k - (-⟪p₀, αSeq k⟫_ℝ)| ≤
      ε / 2 := by
    have hdiv : ((ψ (ySeq k - hSeq k • αSeq k) - ψ (ySeq k)) + hSeq k * ⟪p₀, αSeq k⟫_ℝ) / hSeq k =
        (ψ (ySeq k - hSeq k • αSeq k) - ψ (ySeq k)) / hSeq k - (-⟪p₀, αSeq k⟫_ℝ) := by
      field_simp [(hh_pos k).ne']; ring
    rw [← hdiv, abs_div, abs_of_pos (hh_pos k), div_le_iff₀ (hh_pos k)]
    refine hmvt.trans ?_
    calc ε / (2 * Cα) * (hSeq k * ‖αSeq k‖)
        ≤ ε / (2 * Cα) * (hSeq k * Cα) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (le_of_lt hαk) (hh_pos k).le) (by positivity)
      _ = ε / 2 * hSeq k := by field_simp [hCα.ne']
  rw [Real.dist_eq] at hink ⊢
  calc |(ψ (ySeq k - hSeq k • αSeq k) - ψ (ySeq k)) / hSeq k - -⟪p₀, α₀⟫_ℝ|
      ≤ |(ψ (ySeq k - hSeq k • αSeq k) - ψ (ySeq k)) / hSeq k - -⟪p₀, αSeq k⟫_ℝ| +
          |-⟪p₀, αSeq k⟫_ℝ - -⟪p₀, α₀⟫_ℝ| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hquot hink
    _ = ε := add_halves ε

end Papers.arxiv_2103_16537
