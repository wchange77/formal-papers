module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Massucco, Davide Murari,
   Carola-Bibiane Schönlieb, "Deep Network Trainability via Persistent Subspace Orthogonality",
   arXiv:2508.02882 (v1), https://arxiv.org/abs/2508.02882. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02882.ExactArchitectures

import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Formalization Notes Counterexamples for Skip-Term Partition Refinement

Compiling genuine-carrier counterexamples for the Remark following
`\label{thm:char_RtoR_fields}` (`mainArxiv_new.tex`,
lines 303–305), proved strictly under standard Lean axioms.

## Main declarations

* `exists_scalarPiecewiseC1_skip_orth_not_affine_on_any_open`: smooth nonlinear cancellation
  (`g(t) = t + sin t`, `σ(t) = sin t`, `d = -1`, `A = B = Iₙ`) makes `F(x) = x` globally
  orthogonal-Jacobian while `g` (and `entrywiseMap g`) is not affine on any nonempty open set.
* `exists_locallyFinite_piecewiseAffine_skip_orth_not_finite_partition`: a locally finite
  periodic piecewise-affine skip (`g(t) = min(t - ⌊t⌋, ⌊t⌋ + 1 - t)`, with `σ = 0`, `A = B = Iₙ`,
  `d = 1`) yields a piecewise rigid map with orthogonal Jacobian a.e., yet admits no finite
  admissible partition making the entrywise skip affine on every cell.
* `exists_finiteBreakpoint_entrywise_skip_not_scalar_affine_fin_two`: in dimension `n = 2`, even a
  single-breakpoint entrywise skip (`abs`, `σ = 0`, `A = B = I₂`, `d = 1`) has piecewise-rigid
  orthogonal Jacobian a.e. yet cannot reduce to scalar skips `ℓ_j x + v_j` on every open cell of
  any finite admissible partition.

## Source correspondence

* `mainArxiv_new.tex` (`arXiv:2508.02882v1`):
  Remark following Theorem `\ref{thm:char_RtoR_fields}` (lines 303–305).

## Formalization notes

See `README.md#formalization-notes` for full mathematical discussion.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2508_02882

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
local notation "Mat " n:arg => Matrix (Fin n) (Fin n) ℝ

private lemma one_mem_orthGroup (n : ℕ) : (1 : Mat n) ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  Submonoid.one_mem _

private lemma connectedComponentIn_univ_eq {α : Type*} [TopologicalSpace α] [PreconnectedSpace α]
    (x : α) : connectedComponentIn Set.univ x = Set.univ :=
  Subset.antisymm (subset_univ _)
    (isPreconnected_univ.subset_connectedComponentIn (mem_univ x) Subset.rfl)

/-- Counterexample 1 to the Remark at `mainArxiv_new.tex:303–305`:
for every `1 ≤ n`, taking `A = B = 1 ∈ O(n)`, `b = 0`, `d = -1`, smooth Lipschitz
`g t = t + Real.sin t`, and `σ t = Real.sin t`, the resulting vector field
`F x = entrywiseMap g x + d • Aᵀ (entrywiseMap σ (B x + b))` equals `id` (hence is globally
piecewise rigid with orthogonal Jacobian everywhere), yet neither `entrywiseMap g` nor `g` is
affine on any nonempty open set (so no partition refinement can render `g` affine on cells). -/
theorem exists_scalarPiecewiseC1_skip_orth_not_affine_on_any_open {n : ℕ} (hn : 1 ≤ n) :
    let A : Mat n := 1
    let B : Mat n := 1
    let b : Euc n := 0
    let d : ℝ := -1
    let g : ℝ → ℝ := fun t ↦ t + Real.sin t
    let σ : ℝ → ℝ := Real.sin
    let F : Euc n → Euc n := fun x ↦
      entrywiseMap g x + d • Aᵀ.toEuclideanLin (entrywiseMap σ (B.toEuclideanLin x + b))
    A ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      B ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      d ≠ 0 ∧
      IsScalarPiecewiseC1 g ∧
      IsScalarPiecewiseC1 σ ∧
      (∀ x : Euc n, F x = x) ∧
      IsPiecewiseRigidMap F Set.univ ∧
      (∀ x : Euc n, EuclideanSpace.jacobianMatrix F x ∈ Matrix.orthogonalGroup (Fin n) ℝ) ∧
      (∀ U : Set (Euc n), IsOpen U → U.Nonempty →
        ¬ ∃ (M : Mat n) (v : Euc n), ∀ x ∈ U, entrywiseMap g x = M.toEuclideanLin x + v) ∧
      (∀ V : Set ℝ, IsOpen V → V.Nonempty → ¬ ∃ a c : ℝ, ∀ t ∈ V, g t = a * t + c) := by
  intro A B b d g σ F
  have hσ_lip : LipschitzWith 1 σ := Real.lipschitzWith_sin
  have hg_lip : LipschitzWith 2 g := by
    have h2 : (2 : ℝ≥0) = 1 + 1 := by norm_num
    rw [h2]; exact LipschitzWith.id.add hσ_lip
  have hσ_diff : ∀ t : ℝ, DifferentiableAt ℝ σ t := Real.differentiable_sin
  have hg_diff : ∀ t : ℝ, DifferentiableAt ℝ g t := fun t ↦ differentiableAt_id.add (hσ_diff t)
  have hσ_nd : scalarNonDiffSet σ = ∅ := by
    ext t; simp [mem_scalarNonDiffSet_iff, hσ_diff t]
  have hg_nd : scalarNonDiffSet g = ∅ := by
    ext t; simp [mem_scalarNonDiffSet_iff, hg_diff t]
  have hσ_pc1 : IsScalarPiecewiseC1 σ := by
    rw [isScalarPiecewiseC1_iff, hσ_nd]
    refine ⟨⟨1, hσ_lip⟩, isClosed_empty, fun _ _ ↦ Real.contDiff_sin.contDiffOn,
      fun K _ ↦ Set.Finite.subset (Set.finite_singleton Set.univ) ?_⟩
    rintro C ⟨⟨t, _, rfl⟩, _⟩
    rw [compl_empty, connectedComponentIn_univ_eq t]; rfl
  have hg_pc1 : IsScalarPiecewiseC1 g := by
    rw [isScalarPiecewiseC1_iff, hg_nd]
    refine ⟨⟨2, hg_lip⟩, isClosed_empty,
      fun _ _ ↦ (contDiff_id.add Real.contDiff_sin).contDiffOn,
      fun K _ ↦ Set.Finite.subset (Set.finite_singleton Set.univ) ?_⟩
    rintro C ⟨⟨t, _, rfl⟩, _⟩
    rw [compl_empty, connectedComponentIn_univ_eq t]; rfl
  have hF_eq : ∀ x : Euc n, F x = x := fun x ↦ by
    ext i
    simp [F, g, σ, A, B, b, d]
  have hF_fun : F = id := funext hF_eq
  have hF_nd : nonDiffSetOn F Set.univ = ∅ := by
    ext x; simp [mem_nonDiffSetOn_iff, hF_fun, differentiableAt_id.differentiableWithinAt]
  have hF_rig : IsPiecewiseRigidMap F Set.univ := by
    rw [isPiecewiseRigidMap_iff, isPiecewiseC1Map_iff, hF_nd]
    refine ⟨⟨⟨1, LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by
        rw [NNReal.coe_one, one_mul, hF_eq x, hF_eq y]⟩, ?_,
      fun _ _ ↦ ?_, fun K _ _ ↦ Set.Finite.subset (Set.finite_singleton Set.univ) ?_⟩,
      fun x _ ↦ ⟨1, one_mem_orthGroup n, 0, fun y _ ↦ ?_⟩⟩
    · simp
    · rw [sdiff_empty, connectedComponentIn_univ_eq]
      exact contDiffOn_id.congr fun y _ ↦ hF_eq y
    · rintro C ⟨⟨y, _, rfl⟩, _⟩
      rw [sdiff_empty, connectedComponentIn_univ_eq]; rfl
    · rw [hF_eq y]; ext i
      change y i = ((1 : Mat n) *ᵥ y.ofLp) i + 0
      rw [Matrix.one_mulVec, add_zero]
  have hF_orth : ∀ x : Euc n, EuclideanSpace.jacobianMatrix F x ∈
      Matrix.orthogonalGroup (Fin n) ℝ := fun x ↦ by
    have hfd : HasFDerivAt F (ContinuousLinearMap.id ℝ (Euc n)) x := by
      rw [hF_fun]; exact hasFDerivAt_id x
    have hJ : EuclideanSpace.jacobianMatrix F x = 1 :=
      hfd.jacobianMatrix_eq fun v ↦ by
        ext i; change v i = ((1 : Mat n) *ᵥ v.ofLp) i; rw [Matrix.one_mulVec]
    rw [hJ]; exact one_mem_orthGroup n
  have hnot_1d : ∀ V : Set ℝ, IsOpen V → V.Nonempty → ¬ ∃ a c : ℝ, ∀ t ∈ V, g t = a * t + c := by
    rintro V hVo ⟨t₀, ht₀⟩ ⟨a, c, hac⟩
    have h1 : ∀ t ∈ V, 1 + Real.cos t = a := fun t ht ↦ by
      have hg1 : HasDerivAt g (1 + Real.cos t) t :=
        (hasDerivAt_id t).add (Real.hasDerivAt_sin t)
      have ha1 : HasDerivAt (fun s : ℝ ↦ a * s + c) a t := by
        simpa using ((hasDerivAt_id t).const_mul a).add_const c
      have hev : g =ᶠ[𝓝 t] fun s : ℝ ↦ a * s + c :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hVo.mem_nhds ht, hac⟩
      exact (hg1.congr_of_eventuallyEq hev.symm).unique ha1
    have h2 : ∀ t ∈ V, Real.sin t = 0 := fun t ht ↦ by
      have hcs : HasDerivAt (fun s : ℝ ↦ 1 + Real.cos s) (-Real.sin t) t := by
        simpa using (Real.hasDerivAt_cos t).const_add 1
      have ha2 : HasDerivAt (fun _ : ℝ ↦ a) 0 t := hasDerivAt_const t a
      have hev : (fun s : ℝ ↦ 1 + Real.cos s) =ᶠ[𝓝 t] fun _ ↦ a :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hVo.mem_nhds ht, h1⟩
      linarith [(hcs.congr_of_eventuallyEq hev.symm).unique ha2]
    have h3 : Real.cos t₀ = 0 := by
      have hs : HasDerivAt Real.sin (Real.cos t₀) t₀ := Real.hasDerivAt_sin t₀
      have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t₀ := hasDerivAt_const t₀ 0
      have hev : Real.sin =ᶠ[𝓝 t₀] fun _ ↦ (0 : ℝ) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hVo.mem_nhds ht₀, h2⟩
      exact (hs.congr_of_eventuallyEq hev.symm).unique h0
    have hsc := Real.sin_sq_add_cos_sq t₀
    rw [h2 t₀ ht₀, h3] at hsc; norm_num at hsc
  have hnot_nd : ∀ U : Set (Euc n), IsOpen U → U.Nonempty →
      ¬ ∃ (M : Mat n) (v : Euc n), ∀ x ∈ U, entrywiseMap g x = M.toEuclideanLin x + v := by
    rintro U hUo ⟨x₀, hx₀⟩ ⟨M, v, hMv⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo x₀ hx₀
    let i₀ : Fin n := ⟨0, hn⟩
    let e₀ : Euc n := EuclideanSpace.single i₀ 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    let V : Set ℝ := Metric.ball (x₀ i₀) r
    refine hnot_1d V Metric.isOpen_ball ⟨x₀ i₀, Metric.mem_ball_self hr⟩
      ⟨M i₀ i₀, (M.toEuclideanLin x₀) i₀ + v i₀ - M i₀ i₀ * x₀ i₀, fun t ht ↦ ?_⟩
    let y : Euc n := x₀ + (t - x₀ i₀) • e₀
    have hy_ball : y ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, show y - x₀ = (t - x₀ i₀) • e₀ by simp [y],
        norm_smul, Real.norm_eq_abs, he₀, mul_one]
      dsimp only [V] at ht
      simpa [Metric.mem_ball, Real.dist_eq] using ht
    have hy0 : y i₀ = t := by simp [y, e₀, EuclideanSpace.single]
    have hy_eq := congrArg (fun z : Euc n ↦ z i₀) (hMv y (hball hy_ball))
    rw [entrywiseMap_apply, hy0, PiLp.add_apply] at hy_eq
    have hlin : (M.toEuclideanLin y) i₀ = (M.toEuclideanLin x₀) i₀ + (t - x₀ i₀) * M i₀ i₀ := by
      rw [show y = x₀ + (t - x₀ i₀) • e₀ from rfl, map_add, map_smul, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      have hMe : (M.toEuclideanLin e₀) i₀ = M i₀ i₀ := by
        simp [e₀, Matrix.toLpLin_apply, EuclideanSpace.single]
      rw [hMe]
    rw [hy_eq, hlin]; ring
  exact ⟨one_mem_orthGroup n, one_mem_orthGroup n, by norm_num, hg_pc1, hσ_pc1, hF_eq, hF_rig,
    hF_orth, hnot_nd, hnot_1d⟩

private noncomputable def sawWave (x : ℝ) : ℝ := min (x - ⌊x⌋) (⌊x⌋ + 1 - x)

private lemma sawWave_nonneg (x : ℝ) : 0 ≤ sawWave x :=
  le_min (sub_nonneg.mpr (Int.floor_le x)) (sub_nonneg.mpr (Int.lt_floor_add_one x).le)

private lemma sawWave_eq_at_int (k : ℤ) : sawWave k = 0 := by simp [sawWave]

private lemma sawWave_eq_half (k : ℤ) : sawWave (k + 1 / 2) = 1 / 2 := by
  have hfl : ⌊(k : ℝ) + 1 / 2⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  dsimp only [sawWave]; rw [hfl]; norm_num

private lemma abs_sawWave_sub_le_of_le {x y : ℝ} (hxy : x ≤ y) :
    |sawWave x - sawWave y| ≤ y - x := by
  by_cases hfl : ⌊x⌋ = ⌊y⌋
  · dsimp only [sawWave]; rw [hfl]
    exact (abs_min_sub_min_le_max _ _ _ _).trans <| max_le
      (by rw [show x - ↑⌊y⌋ - (y - ↑⌊y⌋) = x - y by ring, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr hxy)])
      (by rw [show ↑⌊y⌋ + 1 - x - (↑⌊y⌋ + 1 - y) = y - x by ring,
        abs_of_nonneg (sub_nonneg.mpr hxy)])
  · have hlt : ⌊x⌋ + 1 ≤ ⌊y⌋ :=
      Int.add_one_le_iff.mpr (lt_of_le_of_ne (Int.floor_mono hxy) hfl)
    have hfl_le : (↑⌊x⌋ : ℝ) + 1 ≤ ↑⌊y⌋ := by exact_mod_cast hlt
    have h1 : sawWave x ≤ ↑⌊x⌋ + 1 - x := min_le_right _ _
    have h2 : sawWave y ≤ y - ↑⌊y⌋ := min_le_left _ _
    have hnx := sawWave_nonneg x
    have hny := sawWave_nonneg y
    rw [abs_le]; constructor <;> linarith

private lemma lipschitzWith_sawWave : LipschitzWith 1 sawWave := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact abs_sawWave_sub_le_of_le hxy
  · rw [abs_sub_comm (sawWave x) (sawWave y), abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact abs_sawWave_sub_le_of_le hyx

private lemma sawWave_hasDerivAt_even (k : ℤ) {t : ℝ} (h1 : (k : ℝ) < t) (h2 : t < k + 1 / 2) :
    HasDerivAt sawWave 1 t ∧ (sawWave =ᶠ[𝓝 t] fun s ↦ s - k) := by
  have hev : sawWave =ᶠ[𝓝 t] fun s ↦ s - k := by
    refine eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ⟨h1, h2⟩) fun s ⟨hs1, hs2⟩ ↦ ?_
    have hfl : ⌊s⌋ = k := Int.floor_eq_iff.mpr ⟨hs1.le, by linarith⟩
    dsimp only [sawWave]; rw [hfl]; exact min_eq_left (by linarith)
  exact ⟨((hasDerivAt_id t).sub_const (k : ℝ)).congr_of_eventuallyEq hev, hev⟩

private lemma sawWave_hasDerivAt_odd (k : ℤ) {t : ℝ} (h1 : (k : ℝ) + 1 / 2 < t) (h2 : t < k + 1) :
    HasDerivAt sawWave (-1) t ∧ (sawWave =ᶠ[𝓝 t] fun s ↦ k + 1 - s) := by
  have hev : sawWave =ᶠ[𝓝 t] fun s ↦ k + 1 - s := by
    refine eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ⟨h1, h2⟩) fun s ⟨hs1, hs2⟩ ↦ ?_
    have hfl : ⌊s⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, hs2⟩
    dsimp only [sawWave]; rw [hfl]; exact min_eq_right (by linarith)
  have hd0 : HasDerivAt (fun s : ℝ ↦ (k : ℝ) + 1 - s) (0 - 1) t :=
    ((hasDerivAt_const t ((k : ℝ) + 1)).sub (hasDerivAt_id t)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [zero_sub] at hd0
  exact ⟨hd0.congr_of_eventuallyEq hev, hev⟩

private lemma sawWave_not_diff_int (k : ℤ) : ¬ DifferentiableAt ℝ sawWave k := fun hd ↦ by
  have hL : Tendsto (fun t : ℝ ↦ t⁻¹ * (sawWave (k + t) - sawWave k))
      (𝓝[<] 0) (𝓝 (deriv sawWave k)) := hd.hasDerivAt.tendsto_slope_zero_left
  have hR : Tendsto (fun t : ℝ ↦ t⁻¹ * (sawWave (k + t) - sawWave k))
      (𝓝[>] 0) (𝓝 (deriv sawWave k)) := hd.hasDerivAt.tendsto_slope_zero_right
  have hL1 : Tendsto (fun _ : ℝ ↦ (-1 : ℝ)) (𝓝[<] 0) (𝓝 (deriv sawWave k)) := by
    refine hL.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (-1 / 2 : ℝ) < 0 by norm_num)] with t ht
    have hfl : ⌊(k : ℝ) + t⌋ = k - 1 :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith [ht.1], by push_cast; linarith [ht.2]⟩
    have hsw : sawWave (k + t) = -t := by
      dsimp only [sawWave]; rw [hfl]; push_cast
      exact (min_eq_right (by linarith [ht.1])).trans (by ring)
    rw [sawWave_eq_at_int, sub_zero, hsw]
    have hne : t ≠ 0 := ht.2.ne
    field_simp
  have hR1 : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[>] 0) (𝓝 (deriv sawWave k)) := by
    refine hR.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
    have hfl : ⌊(k : ℝ) + t⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsw : sawWave (k + t) = t := by
      dsimp only [sawWave]; rw [hfl]; exact (min_eq_left (by linarith [ht.2])).trans (by ring)
    rw [sawWave_eq_at_int, sub_zero, hsw, inv_mul_cancel₀ ht.1.ne']
  linarith [tendsto_nhds_unique hL1 tendsto_const_nhds,
    tendsto_nhds_unique hR1 tendsto_const_nhds]

private lemma sawWave_not_diff_half (k : ℤ) : ¬ DifferentiableAt ℝ sawWave (k + 1 / 2) :=
  fun hd ↦ by
    have hL : Tendsto (fun t : ℝ ↦ t⁻¹ * (sawWave (k + 1 / 2 + t) - sawWave (k + 1 / 2)))
        (𝓝[<] 0) (𝓝 (deriv sawWave (k + 1 / 2))) := hd.hasDerivAt.tendsto_slope_zero_left
    have hR : Tendsto (fun t : ℝ ↦ t⁻¹ * (sawWave (k + 1 / 2 + t) - sawWave (k + 1 / 2)))
        (𝓝[>] 0) (𝓝 (deriv sawWave (k + 1 / 2))) := hd.hasDerivAt.tendsto_slope_zero_right
    have hL1 : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[<] 0) (𝓝 (deriv sawWave (k + 1 / 2))) := by
      refine hL.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show (-1 / 2 : ℝ) < 0 by norm_num)] with t ht
      have hfl : ⌊(k : ℝ) + 1 / 2 + t⌋ = k :=
        Int.floor_eq_iff.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hsw : sawWave (k + 1 / 2 + t) = 1 / 2 + t := by
        dsimp only [sawWave]; rw [hfl]; exact (min_eq_left (by linarith [ht.2])).trans (by ring)
      rw [sawWave_eq_half, hsw, show 1 / 2 + t - 1 / 2 = t by ring, inv_mul_cancel₀ ht.2.ne]
    have hR1 : Tendsto (fun _ : ℝ ↦ (-1 : ℝ)) (𝓝[>] 0) (𝓝 (deriv sawWave (k + 1 / 2))) := by
      refine hR.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
      have hfl : ⌊(k : ℝ) + 1 / 2 + t⌋ = k :=
        Int.floor_eq_iff.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hsw : sawWave (k + 1 / 2 + t) = 1 / 2 - t := by
        dsimp only [sawWave]; rw [hfl]; exact (min_eq_right (by linarith [ht.1])).trans (by ring)
      rw [sawWave_eq_half, hsw, show 1 / 2 - t - 1 / 2 = -t by ring]
      have hne : t ≠ 0 := ht.1.ne'
      field_simp
    linarith [tendsto_nhds_unique hL1 tendsto_const_nhds,
      tendsto_nhds_unique hR1 tendsto_const_nhds]

private lemma isClosed_intSet : IsClosed (Set.range ((↑) : ℤ → ℝ)) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  have hx_not : ∀ m : ℤ, x ≠ m := fun m h ↦ hx ⟨m, h.symm⟩
  have h1 : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (hx_not ⌊x⌋).symm
  have h2 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  let r : ℝ := min (x - ⌊x⌋) (⌊x⌋ + 1 - x)
  refine ⟨r, lt_min (sub_pos.mpr h1) (sub_pos.mpr h2), fun y hy ⟨m, hm⟩ ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hy
  have hyb := abs_lt.mp hy
  have hr1 : r ≤ x - ⌊x⌋ := min_le_left _ _
  have hr2 : r ≤ ⌊x⌋ + 1 - x := min_le_right _ _
  have hm1 : ⌊x⌋ < m := by exact_mod_cast (by linarith [hyb.1] : (⌊x⌋ : ℝ) < m)
  have hm2 : m < ⌊x⌋ + 1 := by exact_mod_cast (by linarith [hyb.2] : (m : ℝ) < ⌊x⌋ + 1)
  omega

private lemma sawWave_affine_on_halfUnitInterval (m : ℤ) :
    ∃ a b : ℝ, ∀ s ∈ Ioo ((m : ℝ) / 2) (((m : ℝ) + 1) / 2), sawWave s = a * s + b := by
  rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨1, -(k : ℝ), fun s ⟨hs1, hs2⟩ ↦ ?_⟩
    push_cast at hs1 hs2
    exact ((sawWave_hasDerivAt_even k (by linarith) (by linarith)).2.self_of_nhds).trans (by ring)
  · refine ⟨-1, (k : ℝ) + 1, fun s ⟨hs1, hs2⟩ ↦ ?_⟩
    push_cast at hs1 hs2
    exact ((sawWave_hasDerivAt_odd k (by linarith) (by linarith)).2.self_of_nhds).trans (by ring)

private lemma sawWave_isScalarPiecewiseAffine : IsScalarPiecewiseAffine sawWave := by
  have hnd_eq : scalarNonDiffSet sawWave = {t : ℝ | ∃ m : ℤ, 2 * t = m} := by
    ext t; rw [mem_scalarNonDiffSet_iff]
    constructor
    · intro hnt; by_contra hnot; simp only [mem_ofPred_eq, not_exists] at hnot
      let k : ℤ := ⌊t⌋
      have hk1 : (k : ℝ) < t := lt_of_le_of_ne (Int.floor_le t) fun heq ↦
        hnot (2 * k) (by push_cast; linarith)
      have hk2 : t < (k : ℝ) + 1 := Int.lt_floor_add_one t
      rcases lt_or_gt_of_ne (show t ≠ k + 1 / 2 from fun heq ↦
          hnot (2 * k + 1) (by push_cast; linarith)) with hlt | hgt
      · exact hnt (sawWave_hasDerivAt_even k hk1 hlt).1.differentiableAt
      · exact hnt (sawWave_hasDerivAt_odd k hgt hk2).1.differentiableAt
    · rintro ⟨m, hm⟩; rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [show t = k by push_cast at hm; linarith]; exact sawWave_not_diff_int k
      · rw [show t = k + 1 / 2 by push_cast at hm; linarith]; exact sawWave_not_diff_half k
  have hconn_eq : ∀ t ∈ (scalarNonDiffSet sawWave)ᶜ,
      connectedComponentIn (scalarNonDiffSet sawWave)ᶜ t =
        Ioo ((⌊2 * t⌋ : ℝ) / 2) (((⌊2 * t⌋ : ℝ) + 1) / 2) := fun t ht ↦ by
    have hnot : ¬ ∃ m : ℤ, 2 * t = m := by simpa [hnd_eq] using ht
    let m : ℤ := ⌊2 * t⌋
    have hm1 : (m : ℝ) / 2 < t := by
      have := lt_of_le_of_ne (Int.floor_le (2 * t)) fun heq ↦ hnot ⟨m, heq.symm⟩; linarith
    have hm2 : t < ((m : ℝ) + 1) / 2 := by linarith [Int.lt_floor_add_one (2 * t)]
    refine Subset.antisymm ?_ (isPreconnected_Ioo.subset_connectedComponentIn ⟨hm1, hm2⟩ ?_)
    · intro y hy
      have hconn := isPreconnected_connectedComponentIn (F := (scalarNonDiffSet sawWave)ᶜ) (x := t)
      have ht_mem : t ∈ connectedComponentIn (scalarNonDiffSet sawWave)ᶜ t :=
        mem_connectedComponentIn ht
      constructor
      · by_contra hle; push Not at hle
        exact connectedComponentIn_subset _ _ (hconn.Icc_subset hy ht_mem ⟨hle, hm1.le⟩)
          (by rw [hnd_eq]; exact ⟨m, by ring⟩)
      · by_contra hge; push Not at hge
        exact connectedComponentIn_subset _ _ (hconn.Icc_subset ht_mem hy ⟨hm2.le, hge⟩)
          (by rw [hnd_eq]; exact ⟨m + 1, by push_cast; ring⟩)
    · intro z ⟨hz1, hz2⟩; rw [mem_compl_iff, hnd_eq]; rintro ⟨r, hr⟩
      have hr1 : m < r := by exact_mod_cast (by linarith : (m : ℝ) < r)
      have hr2 : r < m + 1 := by exact_mod_cast (by linarith : (r : ℝ) < m + 1)
      omega
  have hnd_closed : IsClosed (scalarNonDiffSet sawWave) := by
    rw [hnd_eq]
    have : {t : ℝ | ∃ m : ℤ, 2 * t = m} = (fun t : ℝ ↦ 2 * t) ⁻¹' Set.range ((↑) : ℤ → ℝ) := by
      ext t; simp [eq_comm]
    rw [this]; exact isClosed_intSet.preimage (continuous_const_mul 2)
  have hpieces : ∀ t ∈ (scalarNonDiffSet sawWave)ᶜ, ∃ a b : ℝ,
      ∀ s ∈ connectedComponentIn (scalarNonDiffSet sawWave)ᶜ t, sawWave s = a * s + b :=
    fun t ht ↦ by
      rw [hconn_eq t ht]; exact sawWave_affine_on_halfUnitInterval ⌊2 * t⌋
  rw [isScalarPiecewiseAffine_iff, isScalarPiecewiseC1_iff]
  refine ⟨⟨⟨1, lipschitzWith_sawWave⟩, hnd_closed, fun t ht ↦ ?_, fun K hK ↦ ?_⟩, hpieces⟩
  · obtain ⟨a, b, hab⟩ := hpieces t ht
    exact ((contDiffOn_id.const_smul a).add (contDiffOn_const (c := b))).congr fun s hs ↦ hab s hs
  · obtain ⟨M, hM⟩ := hK.isBounded.subset_ball (0 : ℝ)
    let S : Finset ℤ := Finset.Icc ⌊-2 * M - 2⌋ ⌈2 * M + 2⌉
    have hsub : {C ∈ connectedComponentIn (scalarNonDiffSet sawWave)ᶜ ''
          (scalarNonDiffSet sawWave)ᶜ | (C ∩ K).Nonempty} ⊆
        (fun m : ℤ ↦ Ioo ((m : ℝ) / 2) (((m : ℝ) + 1) / 2)) '' (S : Set ℤ) := by
      rintro C ⟨⟨t, ht, rfl⟩, x, hxC, hxK⟩
      rw [hconn_eq t ht] at hxC ⊢
      have hxM : |x| < M := by simpa [Metric.mem_ball, dist_zero_right] using hM hxK
      have hxb := abs_lt.mp hxM
      refine ⟨⌊2 * t⌋, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨?_, ?_⟩), rfl⟩
      · have hle : -2 * M - 2 ≤ (⌊2 * t⌋ : ℝ) := by linarith [hxC.2, hxb.1]
        exact (Int.floor_le (-2 * M - 2)) |> fun hf ↦ by exact_mod_cast hf.trans hle
      · have hle : (⌊2 * t⌋ : ℝ) ≤ 2 * M + 2 := by linarith [hxC.1, hxb.2]
        exact (Int.le_ceil (2 * M + 2)) |> fun hc ↦ by exact_mod_cast hle.trans hc
    exact (S.finite_toSet.image _).subset hsub

private lemma entrywise_sawWave_piecewiseRigid (n : ℕ) :
    IsPiecewiseRigidMap (entrywiseMap (n := n) sawWave) Set.univ := by
  let F : Euc n → Euc n := entrywiseMap sawWave
  let K_n : Set (Euc n) := {x : Euc n | ∃ r : Fin n, ∃ m : ℤ, 2 * x r = m}
  have hLipF : LipschitzOnWith 1 F Set.univ := by
    refine LipschitzWith.of_dist_le_mul (fun x y ↦ ?_) |>.lipschitzOnWith
    rw [NNReal.coe_one, one_mul, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun r _ ↦ ?_)
    have hr := lipschitzWith_sawWave.dist_le_mul (x r) (y r)
    rw [NNReal.coe_one, one_mul] at hr
    dsimp only [F]; rw [entrywiseMap_apply, entrywiseMap_apply]
    exact pow_le_pow_left₀ dist_nonneg hr 2
  have hbox_eq : ∀ (m : Fin n → ℤ), ∃ (R : Mat n) (v : Euc n),
      R ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      ∀ y ∈ {z : Euc n | ∀ r : Fin n, (m r : ℝ) / 2 < z r ∧ z r < ((m r : ℝ) + 1) / 2},
        F y = R.toEuclideanLin y + v := fun m ↦ by
    let diag : Fin n → ℝ := fun r ↦ if Even (m r) then 1 else -1
    let c : Fin n → ℝ := fun r ↦ if Even (m r) then -((m r / 2 : ℤ) : ℝ) else
      (((m r - 1) / 2 : ℤ) : ℝ) + 1
    let R : Mat n := Matrix.diagonal diag
    let v : Euc n := WithLp.toLp 2 c
    have hR : R ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; by_cases h : Even (m i) <;> simp [diag, h]
      · simp [hij]
    refine ⟨R, v, hR, fun y hy ↦ ?_⟩
    ext r
    simp only [F, entrywiseMap_apply, PiLp.add_apply, v]
    have hmul : (R.toEuclideanLin y) r = diag r * y r := by
      simp [R, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    rw [hmul]
    rcases Int.even_or_odd (m r) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hev : Even (m r) := ⟨k, hk ▸ rfl⟩
      have hdiv : m r / 2 = k := by omega
      simp only [diag, c, hev, ↓reduceIte, hdiv]
      have hy1 : (k : ℝ) < y r := by have := (hy r).1; rw [hk] at this; push_cast at this; linarith
      have hy2 : y r < k + 1 / 2 := by
        have := (hy r).2; rw [hk] at this; push_cast at this; linarith
      exact ((sawWave_hasDerivAt_even k hy1 hy2).2.self_of_nhds).trans (by ring)
    · have hodd : ¬ Even (m r) := Int.not_even_iff_odd.mpr ⟨k, hk⟩
      have hdiv : (m r - 1) / 2 = k := by omega
      simp only [diag, c, hodd, ↓reduceIte, hdiv]
      have hy1 : (k : ℝ) + 1 / 2 < y r := by
        have := (hy r).1; rw [hk] at this; push_cast at this; linarith
      have hy2 : y r < k + 1 := by have := (hy r).2; rw [hk] at this; push_cast at this; linarith
      exact ((sawWave_hasDerivAt_odd k hy1 hy2).2.self_of_nhds).trans (by ring)
  have hnd_eq : nonDiffSetOn F Set.univ = K_n := by
    ext x; rw [mem_nonDiffSetOn_iff, and_iff_right (mem_univ x), differentiableWithinAt_univ]
    constructor
    · intro hnd; by_contra hxK
      let m : Fin n → ℤ := fun r ↦ ⌊2 * x r⌋
      let U : Set (Euc n) := {z : Euc n | ∀ r : Fin n,
        (m r : ℝ) / 2 < z r ∧ z r < ((m r : ℝ) + 1) / 2}
      have hUo : IsOpen U := by
        have : U = ⋂ r : Fin n, {z : Euc n | (m r : ℝ) / 2 < z r ∧
            z r < ((m r : ℝ) + 1) / 2} := by ext z; simp [U]
        rw [this]; refine isOpen_iInter_of_finite fun r ↦ ?_
        have hp : Continuous (fun z : Euc n ↦ z r) := (EuclideanSpace.proj r).continuous
        exact (isOpen_lt continuous_const hp).inter (isOpen_lt hp continuous_const)
      have hxU : x ∈ U := fun r ↦ by
        have hnot : ¬ ∃ k : ℤ, 2 * x r = k := fun ⟨k, hk⟩ ↦ hxK ⟨r, k, hk⟩
        have h1 : (m r : ℝ) / 2 < x r := by
          have := lt_of_le_of_ne (Int.floor_le (2 * x r)) fun heq ↦ hnot ⟨m r, heq.symm⟩
          linarith
        have h2 : x r < ((m r : ℝ) + 1) / 2 := by linarith [Int.lt_floor_add_one (2 * x r)]
        exact ⟨h1, h2⟩
      obtain ⟨R, v, _, hRv⟩ := hbox_eq m
      have hev : F =ᶠ[𝓝 x] fun z ↦ R.toEuclideanLin z + v :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hUo.mem_nhds hxU, hRv⟩
      have haff : DifferentiableAt ℝ (fun z : Euc n ↦ R.toEuclideanLin z + v) x :=
        (LinearMap.toContinuousLinearMap R.toEuclideanLin).differentiableAt.add_const v
      exact hnd (haff.congr_of_eventuallyEq hev)
    · rintro ⟨r, m, hm⟩ hdiff
      let e_r : Euc n := EuclideanSpace.single r 1
      let φ : ℝ → Euc n := fun t ↦ x + t • e_r
      have hφ_diff : DifferentiableAt ℝ φ 0 :=
        (differentiableAt_id.smul_const e_r).const_add x
      have hφ0 : φ 0 = x := by simp [φ]
      have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ (F (φ t)) r) 0 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) r).differentiableAt.comp (0 : ℝ)
          ((hφ0 ▸ hdiff).comp (0 : ℝ) hφ_diff))
      have hsw_eq : (fun t : ℝ ↦ (F (φ t)) r) = fun t : ℝ ↦ sawWave ((m : ℝ) / 2 + t) := by
        ext t; simp [F, φ, e_r, EuclideanSpace.single, show x r = (m : ℝ) / 2 by linarith]
      rw [hsw_eq] at hcomp
      have hshift : DifferentiableAt ℝ sawWave ((m : ℝ) / 2) := by
        let ψ : ℝ → ℝ := fun t ↦ t - (m : ℝ) / 2
        have hcomp₀ : DifferentiableAt ℝ (fun t : ℝ ↦ sawWave ((m : ℝ) / 2 + t))
            (ψ ((m : ℝ) / 2)) := by simpa [ψ] using hcomp
        have hcomp' := hcomp₀.comp ((m : ℝ) / 2)
          ((differentiableAt_id : DifferentiableAt ℝ id _).sub_const ((m : ℝ) / 2))
        refine hcomp'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
        dsimp [ψ]; rw [add_sub_cancel]
      rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact sawWave_not_diff_int k <| by
          convert hshift using 2; push_cast; ring
      · exact sawWave_not_diff_half k <| by
          convert hshift using 2; push_cast; ring
  have hK_closed : IsClosed K_n := by
    have : K_n = ⋃ r : Fin n, (fun x : Euc n ↦ 2 * x r) ⁻¹' Set.range ((↑) : ℤ → ℝ) := by
      ext x; simp [K_n, eq_comm]
    rw [this]; refine isClosed_iUnion_of_finite fun r ↦ ?_
    exact isClosed_intSet.preimage
      (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) r).continuous)
  have hcomp_eq : ∀ x ∈ Set.univ \ K_n,
      connectedComponentIn (Set.univ \ K_n) x =
        {z : Euc n | ∀ r : Fin n, (⌊2 * x r⌋ : ℝ) / 2 < z r ∧
          z r < ((⌊2 * x r⌋ : ℝ) + 1) / 2} := fun x hx ↦ by
    let m : Fin n → ℤ := fun r ↦ ⌊2 * x r⌋
    let U : Set (Euc n) := {z : Euc n | ∀ r : Fin n,
      (m r : ℝ) / 2 < z r ∧ z r < ((m r : ℝ) + 1) / 2}
    have hUconv : Convex ℝ U := fun u hu v hv a b ha hb hab r ↦ by
      have hlin : (a • u + b • v) r = a * u r + b * v r := rfl
      rw [hlin]
      exact convex_Ioo ((m r : ℝ) / 2) (((m r : ℝ) + 1) / 2) (hu r) (hv r) ha hb hab
    have hxU : x ∈ U := fun r ↦ by
      have hnot : ¬ ∃ k : ℤ, 2 * x r = k := fun ⟨k, hk⟩ ↦ hx.2 ⟨r, k, hk⟩
      have h1 : (m r : ℝ) / 2 < x r := by
        have := lt_of_le_of_ne (Int.floor_le (2 * x r)) fun heq ↦ hnot ⟨m r, heq.symm⟩; linarith
      have h2 : x r < ((m r : ℝ) + 1) / 2 := by linarith [Int.lt_floor_add_one (2 * x r)]
      exact ⟨h1, h2⟩
    have hU_sub : U ⊆ Set.univ \ K_n := fun z hz ↦ ⟨mem_univ z, fun ⟨r, k, hk⟩ ↦ by
      have hk1 : m r < k := by exact_mod_cast (by linarith [(hz r).1] : (m r : ℝ) < k)
      have hk2 : k < m r + 1 := by exact_mod_cast (by linarith [(hz r).2] : (k : ℝ) < m r + 1)
      omega⟩
    refine Subset.antisymm (fun y hy r ↦ ?_) (hUconv.isPreconnected.subset_connectedComponentIn
      hxU hU_sub)
    have hconn := isPreconnected_connectedComponentIn (F := Set.univ \ K_n) (x := x)
    have hx_mem : x ∈ connectedComponentIn (Set.univ \ K_n) x := mem_connectedComponentIn hx
    have hproj_conn :=
      hconn.image (fun z : Euc n ↦ z r) (EuclideanSpace.proj r).continuous.continuousOn
    constructor
    · by_contra hle; push Not at hle
      obtain ⟨z, hzC, hzr⟩ := hproj_conn.ordConnected.out (mem_image_of_mem _ hy)
        (mem_image_of_mem _ hx_mem) ⟨hle, (hxU r).1.le⟩
      exact (connectedComponentIn_subset _ _ hzC).2 ⟨r, m r, by linarith⟩
    · by_contra hge; push Not at hge
      obtain ⟨z, hzC, hzr⟩ := hproj_conn.ordConnected.out (mem_image_of_mem _ hx_mem)
        (mem_image_of_mem _ hy) ⟨(hxU r).2.le, hge⟩
      exact (connectedComponentIn_subset _ _ hzC).2 ⟨r, m r + 1, by push_cast; linarith⟩
  rw [isPiecewiseRigidMap_iff, isPiecewiseC1Map_iff, hnd_eq]
  refine ⟨⟨⟨1, hLipF⟩, ?_, fun x hx ↦ ?_, fun K _ hK ↦ ?_⟩, fun x hx ↦ ?_⟩
  · exact hK_closed.preimage continuous_subtype_val
  · rw [hcomp_eq x hx]
    obtain ⟨R, v, _, hRv⟩ := hbox_eq (fun r ↦ ⌊2 * x r⌋)
    have haff : ContDiffOn ℝ 1 (fun z : Euc n ↦ R.toEuclideanLin z + v)
        {z : Euc n | ∀ r : Fin n, (⌊2 * x r⌋ : ℝ) / 2 < z r ∧ z r < ((⌊2 * x r⌋ : ℝ) + 1) / 2} :=
      ((LinearMap.toContinuousLinearMap R.toEuclideanLin).contDiff.add contDiff_const).contDiffOn
    exact haff.congr hRv
  · obtain ⟨M, hM⟩ := hK.isBounded.subset_ball (0 : Euc n)
    let S : Finset ℤ := Finset.Icc ⌊-2 * M - 2⌋ ⌈2 * M + 2⌉
    let box : (Fin n → ℤ) → Set (Euc n) := fun m ↦
      {z : Euc n | ∀ r : Fin n, (m r : ℝ) / 2 < z r ∧ z r < ((m r : ℝ) + 1) / 2}
    have hfin : (box '' {m : Fin n → ℤ | ∀ r, m r ∈ S}).Finite :=
      ((Set.Finite.pi' fun _ ↦ S.finite_toSet).image box)
    refine hfin.subset ?_
    rintro C ⟨⟨t, ht, rfl⟩, x, hxC, hxK⟩
    rw [hcomp_eq t ht] at hxC ⊢
    refine ⟨fun r ↦ ⌊2 * t r⌋, fun r ↦ ?_, rfl⟩
    have hxr : |x r| < M :=
      (abs_apply_le_supNorm x r).trans_lt ((supNorm_le_norm x).trans_lt
        (by simpa [Metric.mem_ball, dist_zero_right] using hM hxK))
    have hxb := abs_lt.mp hxr
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · have hle : -2 * M - 2 ≤ (⌊2 * t r⌋ : ℝ) := by linarith [(hxC r).2, hxb.1]
      exact (Int.floor_le (-2 * M - 2)) |> fun hf ↦ by exact_mod_cast hf.trans hle
    · have hle : (⌊2 * t r⌋ : ℝ) ≤ 2 * M + 2 := by linarith [(hxC r).1, hxb.2]
      exact (Int.le_ceil (2 * M + 2)) |> fun hc ↦ by exact_mod_cast hle.trans hc
  · rw [hcomp_eq x hx]
    obtain ⟨R, v, hR, hRv⟩ := hbox_eq (fun r ↦ ⌊2 * x r⌋)
    exact ⟨R, hR, v, hRv⟩

/-- Counterexample 2 to the Remark at `mainArxiv_new.tex:303–305`:
for every `1 ≤ n`, taking `A = B = 1 ∈ O(n)`, `b = 0`, `d = 1`, locally finite piecewise affine
`g = sawWave`, and `σ = 0`, the resulting layer `F = entrywiseMap sawWave` is globally piecewise
rigid (`IsPiecewiseRigidMap F Set.univ`) and has orthogonal Jacobian almost everywhere, yet no
finite admissible partition `Ωs : Fin M → Set (Euc n)` renders `entrywiseMap sawWave` affine on
every open cell `Ωs j`. -/
theorem exists_locallyFinite_piecewiseAffine_skip_orth_not_finite_partition {n : ℕ} (hn : 1 ≤ n) :
    let A : Mat n := 1
    let B : Mat n := 1
    let b : Euc n := 0
    let d : ℝ := 1
    let g : ℝ → ℝ := fun x ↦ min (x - ⌊x⌋) (⌊x⌋ + 1 - x)
    let σ : ℝ → ℝ := fun _ ↦ 0
    let F : Euc n → Euc n := fun x ↦
      entrywiseMap g x + d • Aᵀ.toEuclideanLin (entrywiseMap σ (B.toEuclideanLin x + b))
    A ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      B ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      d ≠ 0 ∧
      IsScalarPiecewiseAffine g ∧
      IsScalarPiecewiseC1 σ ∧
      (∀ x : Euc n, F x = entrywiseMap g x) ∧
      IsPiecewiseRigidMap F Set.univ ∧
      (∀ᵐ x : Euc n, EuclideanSpace.jacobianMatrix F x ∈ Matrix.orthogonalGroup (Fin n) ℝ) ∧
      ∀ (M : ℕ) (Ωs : Fin M → Set (Euc n)), IsAdmissiblePartition Set.univ Ωs →
        ¬ (∀ j : Fin M, ∃ (R : Mat n) (v : Euc n),
          ∀ x ∈ Ωs j, entrywiseMap g x = R.toEuclideanLin x + v) := by
  intro A B b d g σ F
  have hg_eq : g = sawWave := rfl
  have hσ_pc1 : IsScalarPiecewiseC1 σ := by
    rw [isScalarPiecewiseC1_iff]
    have hnd : scalarNonDiffSet σ = ∅ := by
      ext t; simp [mem_scalarNonDiffSet_iff, σ, differentiableAt_const]
    rw [hnd]
    refine ⟨⟨0, LipschitzWith.const 0⟩, isClosed_empty,
      fun _ _ ↦ contDiffOn_const, fun K _ ↦ Set.Finite.subset (Set.finite_singleton Set.univ) ?_⟩
    rintro C ⟨⟨t, _, rfl⟩, _⟩; rw [compl_empty, connectedComponentIn_univ_eq t]; rfl
  have hF_eq : ∀ x : Euc n, F x = entrywiseMap g x := fun x ↦ by
    ext i; simp [F, σ, entrywiseMap_def, Matrix.toLpLin_apply, Matrix.mulVec_apply]
  have hF_rig : IsPiecewiseRigidMap F Set.univ := by
    rw [show F = entrywiseMap sawWave from funext fun x ↦ (hF_eq x).trans (by rw [hg_eq])]
    exact entrywise_sawWave_piecewiseRigid n
  have hF_orth : ∀ᵐ x : Euc n,
      EuclideanSpace.jacobianMatrix F x ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    have hae := (ae_jacobianMatrix_orthogonal_iff_forall_isPiecewiseRigidMap
      (isAdmissiblePartition_univ_fin_one n)
      (fun _ ↦ (isPiecewiseRigidMap_iff.mp hF_rig).1)).mpr (fun _ ↦ hF_rig)
    rwa [Measure.restrict_univ] at hae
  refine ⟨one_mem_orthGroup n, one_mem_orthGroup n, one_ne_zero,
    hg_eq ▸ sawWave_isScalarPiecewiseAffine, hσ_pc1, hF_eq, hF_rig, hF_orth, ?_⟩
  intro M Ωs hpart haff
  have hp := isAdmissiblePartition_iff.mp hpart
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : Euc n := EuclideanSpace.single i₀ 1
  have hunb : ∃ j₀ : Fin M, ∀ R : ℝ, ∃ x ∈ Ωs j₀, R < |x i₀| := by
    by_contra! hbd
    choose B_bd hB_bd using hbd
    let Bmax : ℝ := ∑ j : Fin M, max (B_bd j) 0
    have hle_B : ∀ j : Fin M, ∀ x ∈ Ωs j, |x i₀| ≤ Bmax := fun j x hx ↦
      (hB_bd j x hx).trans ((le_max_left _ 0).trans
        (Finset.single_le_sum (fun r _ ↦ le_max_right (B_bd r) 0) (Finset.mem_univ j)))
    have hcl_B : ∀ j : Fin M, ∀ y ∈ closure (Ωs j), |y i₀| ≤ Bmax := fun j y hy ↦ by
      have hcont : Continuous fun z : Euc n ↦ |z i₀| :=
        continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) i₀).continuous
      have hcl : IsClosed {z : Euc n | |z i₀| ≤ Bmax} := isClosed_Iic.preimage hcont
      exact hcl.closure_subset_iff.mpr (fun x hx ↦ hle_B j x hx) hy
    let y₀ : Euc n := (Bmax + 1) • e₀
    have hy₀ : y₀ ∈ ⋃ j : Fin M, closure (Ωs j) := by rw [← hp.2.2.2.2.1]; exact mem_univ y₀
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy₀
    have h1 := hcl_B j y₀ hj
    have hy₀_coord : y₀ i₀ = Bmax + 1 := by simp [y₀, e₀, EuclideanSpace.single]
    have hB_nonneg : 0 ≤ Bmax := Finset.sum_nonneg fun r _ ↦ le_max_right (B_bd r) 0
    rw [hy₀_coord, abs_of_pos (by linarith)] at h1
    linarith
  obtain ⟨j₀, hj₀⟩ := hunb
  obtain ⟨R, v, hRv⟩ := haff j₀
  obtain ⟨x₀, hx₀⟩ := (hp.2.2.2.1 j₀).2.2.1
  obtain ⟨x₁, hx₁, hx₁_gt⟩ := hj₀ (|x₀ i₀| + 2)
  let S₀ : Set ℝ := (fun z : Euc n ↦ z i₀) '' Ωs j₀
  have hS₀_ord : S₀.OrdConnected := ((hp.2.2.2.1 j₀).2.2.2.image _
    (EuclideanSpace.proj (𝕜 := ℝ) i₀).continuous.continuousOn).ordConnected
  have hhalf : ∃ k : ℤ, (k : ℝ) + 1 / 2 ∈ S₀ := by
    have ht0 : x₀ i₀ ∈ S₀ := ⟨x₀, hx₀, rfl⟩
    have ht1 : x₁ i₀ ∈ S₀ := ⟨x₁, hx₁, rfl⟩
    rcases le_or_gt (x₀ i₀) (x₁ i₀) with hle | hlt
    · have hx1_pos : 0 < x₁ i₀ := by
        by_contra! hx1_le
        have h1 : |x₁ i₀| ≤ |x₀ i₀| := by
          rw [abs_of_nonpos hx1_le, abs_of_nonpos (hle.trans hx1_le)]; linarith
        linarith [hx₁_gt]
      have hx1_gt' : |x₀ i₀| + 2 < x₁ i₀ := by rwa [abs_of_pos hx1_pos] at hx₁_gt
      let k : ℤ := ⌈x₀ i₀⌉
      have hk1 : x₀ i₀ ≤ k := Int.le_ceil _
      have hk2 : (k : ℝ) < x₀ i₀ + 1 := Int.ceil_lt_add_one _
      refine ⟨k, hS₀_ord.out ht0 ht1 ⟨by linarith, by linarith [le_abs_self (x₀ i₀)]⟩⟩
    · have hx1_neg : x₁ i₀ < 0 := by
        by_contra! hx1_ge
        have h1 : |x₁ i₀| ≤ |x₀ i₀| := by
          rw [abs_of_nonneg hx1_ge, abs_of_nonneg (hx1_ge.trans hlt.le)]; linarith
        linarith [hx₁_gt]
      have hx1_lt' : x₁ i₀ < -|x₀ i₀| - 2 := by
        rw [abs_of_neg hx1_neg] at hx₁_gt; linarith
      let k : ℤ := ⌊x₀ i₀⌋ - 1
      have hk_eq : (k : ℝ) = ↑⌊x₀ i₀⌋ - 1 := by simp [k]
      have hfl := Int.floor_le (x₀ i₀)
      have hfl1 := Int.lt_floor_add_one (x₀ i₀)
      refine ⟨k, hS₀_ord.out ht1 ht0 ⟨by linarith [neg_le_abs (x₀ i₀)], by linarith⟩⟩
  obtain ⟨k, xh, hxh_mem, hxh_eq⟩ := hhalf
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hp.2.2.2.1 j₀).2.1 xh hxh_mem
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hcurve_diff : DifferentiableAt ℝ (fun t : ℝ ↦ entrywiseMap sawWave (xh + t • e₀) i₀) 0 := by
    have hev : (fun t : ℝ ↦ entrywiseMap sawWave (xh + t • e₀) i₀) =ᶠ[𝓝 0]
        fun t : ℝ ↦ (R.toEuclideanLin (xh + t • e₀) + v) i₀ := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with t ht
      have hpt : xh + t • e₀ ∈ Metric.ball xh r := by
        rw [Metric.mem_ball, dist_eq_norm, show xh + t • e₀ - xh = t • e₀ by simp,
          norm_smul, Real.norm_eq_abs, he₀, mul_one]
        simpa [Metric.mem_ball, Real.dist_eq] using ht
      exact congrArg (fun z : Euc n ↦ z i₀) (by rw [← hg_eq]; exact hRv _ (hball hpt))
    have haff : DifferentiableAt ℝ (fun t : ℝ ↦ (R.toEuclideanLin (xh + t • e₀) + v) i₀) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) i₀).differentiableAt.comp (0 : ℝ)
        (((LinearMap.toContinuousLinearMap R.toEuclideanLin).differentiableAt.comp (0 : ℝ)
          ((differentiableAt_id.smul_const e₀).const_add xh)).add_const v)
    exact haff.congr_of_eventuallyEq hev
  have hsw_eq : (fun t : ℝ ↦ entrywiseMap sawWave (xh + t • e₀) i₀) =
      fun t : ℝ ↦ sawWave ((k : ℝ) + 1 / 2 + t) := by
    ext t; simp [e₀, EuclideanSpace.single, hxh_eq]
  rw [hsw_eq] at hcurve_diff
  have hshift : DifferentiableAt ℝ sawWave ((k : ℝ) + 1 / 2) := by
    let ψ : ℝ → ℝ := fun t ↦ t - ((k : ℝ) + 1 / 2)
    have hcurve' : DifferentiableAt ℝ (fun t : ℝ ↦ sawWave ((k : ℝ) + 1 / 2 + t))
        (ψ ((k : ℝ) + 1 / 2)) := by simpa [ψ] using hcurve_diff
    have hcomp := hcurve'.comp ((k : ℝ) + 1 / 2)
      ((differentiableAt_id : DifferentiableAt ℝ id _).sub_const ((k : ℝ) + 1 / 2))
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp [ψ]; congr 1; ring
  exact sawWave_not_diff_half k hshift

private lemma not_differentiableAt_abs_zero : ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := fun hd ↦ by
  have hL : Tendsto (fun t : ℝ ↦ t⁻¹ * (|0 + t| - |0|)) (𝓝[<] 0) (𝓝 (deriv abs 0)) :=
    hd.hasDerivAt.tendsto_slope_zero_left
  have hR : Tendsto (fun t : ℝ ↦ t⁻¹ * (|0 + t| - |0|)) (𝓝[>] 0) (𝓝 (deriv abs 0)) :=
    hd.hasDerivAt.tendsto_slope_zero_right
  have hL1 : Tendsto (fun _ : ℝ ↦ (-1 : ℝ)) (𝓝[<] 0) (𝓝 (deriv abs 0)) := by
    refine hL.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    rw [zero_add, abs_zero, sub_zero, abs_of_neg ht]
    have hne : t ≠ 0 := ht.ne
    field_simp
  have hR1 : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[>] 0) (𝓝 (deriv abs 0)) := by
    refine hR.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [zero_add, abs_zero, sub_zero, abs_of_pos ht, inv_mul_cancel₀ ht.ne']
  linarith [tendsto_nhds_unique hL1 tendsto_const_nhds,
    tendsto_nhds_unique hR1 tendsto_const_nhds]

private lemma abs_isScalarPiecewiseAffine :
    IsScalarPiecewiseAffine abs ∧ (scalarNonDiffSet abs).Finite := by
  have hnd : scalarNonDiffSet abs = {0} := by
    ext t; rw [mem_scalarNonDiffSet_iff, mem_singleton_iff]; constructor
    · intro hnt; by_contra ht0
      rcases lt_or_gt_of_ne ht0 with hlt | hgt
      · exact hnt ((hasDerivAt_id t).neg.congr_of_eventuallyEq
          (Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨Iio 0, isOpen_Iio.mem_nhds hlt, fun s hs ↦ abs_of_neg hs⟩)).differentiableAt
      · exact hnt ((hasDerivAt_id t).congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Ioi 0, isOpen_Ioi.mem_nhds hgt, fun s hs ↦ abs_of_pos hs⟩)).differentiableAt
    · rintro rfl; exact not_differentiableAt_abs_zero
  have hLip : LipschitzWith 1 (abs : ℝ → ℝ) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]; exact abs_abs_sub_abs_le_abs_sub x y
  have hconn_eq : ∀ t ∈ (scalarNonDiffSet abs)ᶜ,
      connectedComponentIn (scalarNonDiffSet abs)ᶜ t =
        if 0 < t then Ioi (0 : ℝ) else Iio (0 : ℝ) := fun t ht ↦ by
    have ht0 : t ≠ 0 := by simpa [hnd] using ht
    rcases lt_or_gt_of_ne ht0 with hlt | hgt
    · simp only [hlt.not_gt, ↓reduceIte]
      refine Subset.antisymm (fun y hy ↦ ?_) (isPreconnected_Iio.subset_connectedComponentIn hlt
        fun z hz ↦ by simpa [hnd] using ne_of_lt hz)
      have hconn := isPreconnected_connectedComponentIn (F := (scalarNonDiffSet abs)ᶜ) (x := t)
      change y < 0; by_contra! hge
      exact connectedComponentIn_subset _ _ (hconn.Icc_subset (mem_connectedComponentIn ht) hy
        (show (0 : ℝ) ∈ Icc t y from ⟨hlt.le, hge⟩)) (by simp [hnd])
    · simp only [hgt, ↓reduceIte]
      refine Subset.antisymm (fun y hy ↦ ?_) (isPreconnected_Ioi.subset_connectedComponentIn hgt
        fun z hz ↦ by simpa [hnd] using ne_of_gt hz)
      have hconn := isPreconnected_connectedComponentIn (F := (scalarNonDiffSet abs)ᶜ) (x := t)
      change 0 < y; by_contra! hle
      exact connectedComponentIn_subset _ _ (hconn.Icc_subset hy (mem_connectedComponentIn ht)
        (show (0 : ℝ) ∈ Icc y t from ⟨hle, hgt.le⟩)) (by simp [hnd])
  have hpieces : ∀ t ∈ (scalarNonDiffSet abs)ᶜ, ∃ a b : ℝ,
      ∀ s ∈ connectedComponentIn (scalarNonDiffSet abs)ᶜ t, abs s = a * s + b := fun t ht ↦ by
    rw [hconn_eq t ht]; split_ifs
    · exact ⟨1, 0, fun s hs ↦ by rw [abs_of_pos hs]; ring⟩
    · exact ⟨-1, 0, fun s hs ↦ by rw [abs_of_neg hs]; ring⟩
  refine ⟨isScalarPiecewiseAffine_iff.mpr ⟨isScalarPiecewiseC1_iff.mpr ?_, hpieces⟩,
    hnd ▸ Set.finite_singleton 0⟩
  refine ⟨⟨1, hLip⟩, hnd ▸ isClosed_singleton, fun t ht ↦ ?_, fun K _ ↦ ?_⟩
  · obtain ⟨a, b, hab⟩ := hpieces t ht
    exact ((contDiffOn_id.const_smul a).add (contDiffOn_const (c := b))).congr fun s hs ↦ hab s hs
  · refine Set.Finite.subset ({Ioi (0 : ℝ), Iio (0 : ℝ)} : Set (Set ℝ)).toFinite ?_
    rintro C ⟨⟨t, ht, rfl⟩, _⟩; rw [hconn_eq t ht]; split_ifs <;> simp

private lemma entrywise_abs_piecewiseRigid_fin_two :
    IsPiecewiseRigidMap (entrywiseMap (n := 2) abs) Set.univ := by
  let F : Euc 2 → Euc 2 := entrywiseMap abs
  let K₂ : Set (Euc 2) := {x : Euc 2 | ∃ r : Fin 2, x r = 0}
  have hLipF : LipschitzOnWith 1 F Set.univ := by
    refine LipschitzWith.of_dist_le_mul (fun x y ↦ ?_) |>.lipschitzOnWith
    rw [NNReal.coe_one, one_mul, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun r _ ↦ ?_)
    have hr := abs_abs_sub_abs_le_abs_sub (x r) (y r)
    dsimp only [F]; simp only [entrywiseMap_apply, Real.dist_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) hr 2
  have hquad_eq : ∀ s : Fin 2 → Bool, ∃ R : Mat 2, R ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      ∀ y ∈ {z : Euc 2 | ∀ r : Fin 2, if s r then 0 < z r else z r < 0},
        F y = R.toEuclideanLin y := fun s ↦ by
    let diag : Fin 2 → ℝ := fun r ↦ if s r then 1 else -1
    let R : Mat 2 := Matrix.diagonal diag
    have hR : R ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; cases h : s i <;> simp [diag, h]
      · simp [hij]
    refine ⟨R, hR, fun y hy ↦ ?_⟩
    ext r
    simp only [F, entrywiseMap_apply, R, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    have hyr := hy r
    cases hs : s r <;> simp only [diag, hs, Bool.false_eq_true, ↓reduceIte] at hyr ⊢
    · rw [abs_of_neg hyr, neg_one_mul]
    · rw [abs_of_pos hyr, one_mul]
  have hnd_eq : nonDiffSetOn F Set.univ = K₂ := by
    ext x; rw [mem_nonDiffSetOn_iff, and_iff_right (mem_univ x), differentiableWithinAt_univ]
    constructor
    · intro hnd; by_contra hxK
      let s : Fin 2 → Bool := fun r ↦ decide (0 < x r)
      let U : Set (Euc 2) := {z : Euc 2 | ∀ r : Fin 2, if s r then 0 < z r else z r < 0}
      have hUo : IsOpen U := by
        have : U = ⋂ r : Fin 2, {z : Euc 2 | if s r then 0 < z r else z r < 0} := by
          ext z; simp [U]
        rw [this]; refine isOpen_iInter_of_finite fun r ↦ ?_
        have hp : Continuous (fun z : Euc 2 ↦ z r) := (EuclideanSpace.proj (𝕜 := ℝ) r).continuous
        cases s r
        · exact isOpen_lt hp continuous_const
        · exact isOpen_lt continuous_const hp
      have hxU : x ∈ U := fun r ↦ by
        have hne : x r ≠ 0 := fun h ↦ hxK ⟨r, h⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [s, decide_eq_false hlt.not_gt, hlt]
        · simp [s, decide_eq_true hgt, hgt]
      obtain ⟨R, _, hRv⟩ := hquad_eq s
      have hev : F =ᶠ[𝓝 x] R.toEuclideanLin :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hUo.mem_nhds hxU, hRv⟩
      exact hnd
        ((LinearMap.toContinuousLinearMap R.toEuclideanLin).differentiableAt.congr_of_eventuallyEq
          hev)
    · rintro ⟨r, hr⟩ hdiff
      let e_r : Euc 2 := EuclideanSpace.single r 1
      have hx0 : x + (0 : ℝ) • e_r = x := by simp
      have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ (F (x + t • e_r)) r) (0 : ℝ) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) r).differentiableAt.comp (0 : ℝ)
          ((hx0 ▸ hdiff).comp (0 : ℝ) ((differentiableAt_id.smul_const e_r).const_add x)))
      have habs : (fun t : ℝ ↦ (F (x + t • e_r)) r) = abs := by
        ext t; simp [F, e_r, EuclideanSpace.single, hr]
      rw [habs] at hcomp; exact not_differentiableAt_abs_zero hcomp
  have hK_closed : IsClosed K₂ := by
    have : K₂ = ⋃ r : Fin 2, (EuclideanSpace.proj (𝕜 := ℝ) r) ⁻¹' {0} := by ext x; simp [K₂]
    rw [this]; exact isClosed_iUnion_of_finite fun r ↦
      isClosed_singleton.preimage (EuclideanSpace.proj (𝕜 := ℝ) r).continuous
  have hcomp_eq : ∀ x ∈ Set.univ \ K₂,
      connectedComponentIn (Set.univ \ K₂) x =
        {z : Euc 2 | ∀ r : Fin 2, if decide (0 < x r) then 0 < z r else z r < 0} := fun x hx ↦ by
    let s : Fin 2 → Bool := fun r ↦ decide (0 < x r)
    let U : Set (Euc 2) := {z : Euc 2 | ∀ r : Fin 2, if s r then 0 < z r else z r < 0}
    have hUconv : Convex ℝ U := fun u hu v hv a b ha hb hab r ↦ by
      have hlin : (a • u + b • v) r = a * u r + b * v r := rfl
      rw [hlin]; cases hs : s r <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact convex_Iio (0 : ℝ) (by simpa [hs] using hu r) (by simpa [hs] using hv r) ha hb hab
      · exact convex_Ioi (0 : ℝ) (by simpa [hs] using hu r) (by simpa [hs] using hv r) ha hb hab
    have hxU : x ∈ U := fun r ↦ by
      have hne : x r ≠ 0 := fun h ↦ hx.2 ⟨r, h⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [s, decide_eq_false hlt.not_gt, hlt]
      · simp [s, decide_eq_true hgt, hgt]
    have hU_sub : U ⊆ Set.univ \ K₂ := fun z hz ↦ ⟨mem_univ z, fun ⟨r, hr0⟩ ↦ by
      have hzr := hz r
      cases hs : s r <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hzr <;> linarith⟩
    refine Subset.antisymm (fun y hy r ↦ ?_) (hUconv.isPreconnected.subset_connectedComponentIn
      hxU hU_sub)
    have hconn := isPreconnected_connectedComponentIn (F := Set.univ \ K₂) (x := x)
    have hx_mem : x ∈ connectedComponentIn (Set.univ \ K₂) x := mem_connectedComponentIn hx
    have hproj_conn :=
      hconn.image (fun z : Euc 2 ↦ z r) (EuclideanSpace.proj r).continuous.continuousOn
    cases hs : s r
    · have hxr : x r < 0 := by simpa [hs] using hxU r
      simp only [s, hs, Bool.false_eq_true, ↓reduceIte]
      by_contra! hle
      obtain ⟨z, hzC, hzr⟩ := hproj_conn.ordConnected.out (mem_image_of_mem _ hx_mem)
        (mem_image_of_mem _ hy) ⟨hxr.le, hle⟩
      exact (connectedComponentIn_subset _ _ hzC).2 ⟨r, hzr⟩
    · have hxr : 0 < x r := by simpa [hs] using hxU r
      simp only [s, hs, ↓reduceIte]
      by_contra! hle
      obtain ⟨z, hzC, hzr⟩ := hproj_conn.ordConnected.out (mem_image_of_mem _ hy)
        (mem_image_of_mem _ hx_mem) ⟨hle, hxr.le⟩
      exact (connectedComponentIn_subset _ _ hzC).2 ⟨r, hzr⟩
  rw [isPiecewiseRigidMap_iff, isPiecewiseC1Map_iff, hnd_eq]
  refine ⟨⟨⟨1, hLipF⟩, hK_closed.preimage continuous_subtype_val, fun x hx ↦ ?_, fun K _ _ ↦ ?_⟩,
    fun x hx ↦ ?_⟩
  · rw [hcomp_eq x hx]
    obtain ⟨R, _, hRv⟩ := hquad_eq (fun r ↦ decide (0 < x r))
    exact (LinearMap.toContinuousLinearMap R.toEuclideanLin).contDiff.contDiffOn.congr hRv
  · let box : (Fin 2 → Bool) → Set (Euc 2) := fun s ↦
      {z : Euc 2 | ∀ r : Fin 2, if s r then 0 < z r else z r < 0}
    refine (Set.finite_range box).subset ?_
    rintro C ⟨⟨t, ht, rfl⟩, _⟩; exact ⟨fun r ↦ decide (0 < t r), (hcomp_eq t ht).symm⟩
  · rw [hcomp_eq x hx]
    obtain ⟨R, hR, hRv⟩ := hquad_eq (fun r ↦ decide (0 < x r))
    exact ⟨R, hR, 0, fun y hy ↦ by rw [show entrywiseMap (n := 2) abs y = F y from rfl, hRv y hy,
      add_zero]⟩

/-- Counterexample 3 to the Remark at `mainArxiv_new.tex:303–305`:
in dimension `n = 2`, even for a single-breakpoint entrywise skip `g = abs` (`σ = 0`, `A = B = 1`,
`d = 1`), `F = entrywiseMap abs` is piecewise rigid with orthogonal Jacobian almost everywhere, yet
no finite admissible partition `Ωs : Fin M → Set (Euc 2)` makes `entrywiseMap abs` reduce to
scalar-multiple affine skips `ℓ_j • x + v_j` on every open cell `Ωs j` (mixed-sign quadrants
require diagonal linear part `diag(1, -1)`). -/
theorem exists_finiteBreakpoint_entrywise_skip_not_scalar_affine_fin_two :
    let A : Mat 2 := 1
    let B : Mat 2 := 1
    let b : Euc 2 := 0
    let d : ℝ := 1
    let g : ℝ → ℝ := abs
    let σ : ℝ → ℝ := fun _ ↦ 0
    let F : Euc 2 → Euc 2 := fun x ↦
      entrywiseMap g x + d • Aᵀ.toEuclideanLin (entrywiseMap σ (B.toEuclideanLin x + b))
    A ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      B ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      d ≠ 0 ∧
      IsScalarPiecewiseAffine g ∧
      (scalarNonDiffSet g).Finite ∧
      IsScalarPiecewiseC1 σ ∧
      (∀ x : Euc 2, F x = entrywiseMap g x) ∧
      IsPiecewiseRigidMap F Set.univ ∧
      (∀ᵐ x : Euc 2, EuclideanSpace.jacobianMatrix F x ∈ Matrix.orthogonalGroup (Fin 2) ℝ) ∧
      ∀ (M : ℕ) (Ωs : Fin M → Set (Euc 2)), IsAdmissiblePartition Set.univ Ωs →
        ¬ (∀ j : Fin M, ∃ (ℓ : ℝ) (v : Euc 2),
          ∀ x ∈ Ωs j, entrywiseMap g x = ℓ • x + v) := by
  intro A B b d g σ F
  have hσ_pc1 : IsScalarPiecewiseC1 σ := by
    rw [isScalarPiecewiseC1_iff]
    have hnd : scalarNonDiffSet σ = ∅ := by
      ext t; simp [mem_scalarNonDiffSet_iff, σ, differentiableAt_const]
    rw [hnd]
    refine ⟨⟨0, LipschitzWith.const 0⟩, isClosed_empty,
      fun _ _ ↦ contDiffOn_const, fun K _ ↦ Set.Finite.subset (Set.finite_singleton Set.univ) ?_⟩
    rintro C ⟨⟨t, _, rfl⟩, _⟩; rw [compl_empty, connectedComponentIn_univ_eq t]; rfl
  have hF_eq : ∀ x : Euc 2, F x = entrywiseMap abs x := fun x ↦ by
    ext i; simp [F, g, σ, entrywiseMap_def, Matrix.toLpLin_apply, Matrix.mulVec_apply]
  have hF_rig : IsPiecewiseRigidMap F Set.univ := by
    rw [show F = entrywiseMap abs from funext hF_eq]
    exact entrywise_abs_piecewiseRigid_fin_two
  have hF_orth : ∀ᵐ x : Euc 2,
      EuclideanSpace.jacobianMatrix F x ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    have hae := (ae_jacobianMatrix_orthogonal_iff_forall_isPiecewiseRigidMap
      (isAdmissiblePartition_univ_fin_one 2)
      (fun _ ↦ (isPiecewiseRigidMap_iff.mp hF_rig).1)).mpr (fun _ ↦ hF_rig)
    rwa [Measure.restrict_univ] at hae
  refine ⟨one_mem_orthGroup 2, one_mem_orthGroup 2, one_ne_zero, abs_isScalarPiecewiseAffine.1,
    abs_isScalarPiecewiseAffine.2, hσ_pc1, hF_eq, hF_rig, hF_orth, ?_⟩
  intro M Ωs hpart hscal
  have hp := isAdmissiblePartition_iff.mp hpart
  let Q : Set (Euc 2) := {x : Euc 2 | 0 < x 0 ∧ x 1 < 0}
  have hQo : IsOpen Q :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)
  have hQne : Q.Nonempty := ⟨WithLp.toLp 2 ![1, -1], by norm_num [Q], by norm_num [Q]⟩
  have hposQ : 0 < volume Q := hQo.measure_pos volume hQne
  have hhit : ∃ x₀ ∈ Q, x₀ ∈ ⋃ j : Fin M, Ωs j := by
    by_contra hno; push Not at hno
    have hsub : Q ⊆ (Set.univ : Set (Euc 2)) \ ⋃ j, Ωs j := fun x hx ↦ ⟨trivial, hno x hx⟩
    exact hposQ.ne' (measure_mono_null hsub hpart.volume_diff_iUnion_eq_zero)
  obtain ⟨x₀, hx₀Q, hx₀U⟩ := hhit
  obtain ⟨j, hx₀j⟩ := mem_iUnion.mp hx₀U
  obtain ⟨ℓ, v, hℓv⟩ := hscal j
  have hU_open : IsOpen (Q ∩ Ωs j) := hQo.inter (hp.2.2.2.1 j).2.1
  have hev1 : entrywiseMap (n := 2) abs =ᶠ[𝓝 x₀]
      fun x : Euc 2 ↦ (Matrix.diagonal ![(1 : ℝ), -1]).toEuclideanLin x := by
    filter_upwards [hU_open.mem_nhds ⟨hx₀Q, hx₀j⟩] with y hy
    ext r; fin_cases r
    · simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, abs_of_pos hy.1.1]
    · simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, abs_of_neg hy.1.2]
  have hev2 : entrywiseMap (n := 2) abs =ᶠ[𝓝 x₀] fun x : Euc 2 ↦ ℓ • x + v :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Q ∩ Ωs j, hU_open.mem_nhds ⟨hx₀Q, hx₀j⟩,
      fun y hy ↦ hℓv y hy.2⟩
  have hD1 : HasFDerivAt (entrywiseMap (n := 2) abs)
      (LinearMap.toContinuousLinearMap (Matrix.diagonal ![(1 : ℝ), -1]).toEuclideanLin) x₀ :=
    (LinearMap.toContinuousLinearMap
      (Matrix.diagonal ![(1 : ℝ), -1]).toEuclideanLin).hasFDerivAt.congr_of_eventuallyEq hev1
  have hD2 : HasFDerivAt (entrywiseMap (n := 2) abs)
      (ℓ • ContinuousLinearMap.id ℝ (Euc 2)) x₀ :=
    ((hasFDerivAt_id x₀).const_smul ℓ |>.add_const v).congr_of_eventuallyEq hev2
  have hDeq := hD1.unique hD2
  have h0 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 ↦ (L (EuclideanSpace.single 0 1)) 0) hDeq
  have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 ↦ (L (EuclideanSpace.single 1 1)) 1) hDeq
  simp [Matrix.toLpLin_apply, EuclideanSpace.single] at h0 h1
  linarith

end Papers.arxiv_2508_02882

