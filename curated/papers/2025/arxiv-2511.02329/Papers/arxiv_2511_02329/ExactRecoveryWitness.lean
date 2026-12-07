module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaohan Li, Yunpeng Shi, Gilad Lerman,
   "Cycle-Sync: Robust Global Camera Pose Estimation through Enhanced Cycle-Consistent
   Synchronization", arXiv:2511.02329 (v1), https://arxiv.org/abs/2511.02329. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02329.ExactRecovery

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Joint Non-Vacuity Witness for Theorem 2.1 (`exact_location_recovery_taab`)

This module constructs an explicit, nondegenerate tripartite 3D camera-network witness
$K_{5000,5000,5000}$ on `Fin 3 × Fin 5000` demonstrating that **all** hypotheses of Theorem 2.1
(`Papers.arxiv_2511_02329.exact_location_recovery_taab`) hold jointly on a genuine domain
configuration in $\mathbb{R}^3$, and applies `exact_location_recovery_taab` to that witness.
-/

public section

namespace Papers.arxiv_2511_02329

open Real
open scoped InnerProductSpace

section NonVacuityWitness

private lemma norm_groundTruthDir_of_ne' {V : Type*} {tStar : V → EuclideanSpace ℝ (Fin 3)}
    {i j : V} (hij : tStar i ≠ tStar j) :
    ‖groundTruthDir tStar i j‖ = 1 := by
  rw [groundTruthDir_def, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hij))

private def anchorVec : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![1, 0, 0]
  | 1 => WithLp.toLp 2 ![0, 1, 0]
  | 2 => WithLp.toLp 2 ![0, 0, 1]

private lemma anchorVec_sub_inner {a b c : Fin 3} (hac : a ≠ c) (hbc : b ≠ c) (hab : a ≠ b) :
    ⟪anchorVec a - anchorVec c, anchorVec b - anchorVec c⟫_ℝ = 1 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first
    | exact absurd rfl hac
    | exact absurd rfl hbc
    | exact absurd rfl hab
    | simp [anchorVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]

private lemma anchorVec_sub_norm_sq {a b : Fin 3} (hab : a ≠ b) :
    ‖anchorVec a - anchorVec b‖ ^ 2 = 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;>
    first | exact absurd rfl hab | (simp [anchorVec]; norm_num)

private lemma anchorVec_sub_norm {a b : Fin 3} (hab : a ≠ b) :
    ‖anchorVec a - anchorVec b‖ = Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg _), anchorVec_sub_norm_sq hab]

private lemma threeVec_norm_sq (x y z : ℝ) :
    ‖WithLp.toLp 2 (![x, y, z] : Fin 3 → ℝ)‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma cone_inconsistency_ge_one_tenth
    {γBad γvk γku n0 : EuclideanSpace ℝ (Fin 3)}
    (hγBad : ‖γBad‖ = 1) (hγvk : ‖γvk‖ = 1) (hγku : ‖γku‖ = 1) (hn0 : ‖n0‖ = 1)
    (hne : -γku + -γvk ≠ 0)
    (hcone_z : |⟪-γku, -γvk⟫_ℝ| ≤ 3 / 4)
    (hku_n0 : |⟪γku, n0⟫_ℝ| ≤ 1 / 1000)
    (hvk_n0 : |⟪γvk, n0⟫_ℝ| ≤ 1 / 1000)
    (hbad_inner : ⟪γBad, n0⟫_ℝ = 1 / Real.sqrt 3) :
    1 / 10 ≤ aabInconsistency γBad γvk γku := by
  rw [aabInconsistency_def]
  refine le_csInf ?_ ?_
  · obtain ⟨ω₀, hω₀⟩ := aabConeSet_nonempty_of_add_ne_zero
      (by simpa [norm_neg] using hγku) (by simpa [norm_neg] using hγvk) hne
    rw [neg_neg, neg_neg] at hω₀
    exact ⟨InnerProductGeometry.angle γBad ω₀ / Real.pi, ω₀, hω₀, rfl⟩
  · rintro _ ⟨ω, hω, rfl⟩
    obtain ⟨hω_norm, a, b, ha, hb, rfl⟩ := mem_aabConeSet_iff_pos_comb.mp hω
    set z : ℝ := ⟪-γku, -γvk⟫_ℝ
    have hω_sq : a ^ 2 + 2 * a * b * z + b ^ 2 = 1 := by
      have h1 : ‖a • (-γku) + b • (-γvk)‖ ^ 2 = 1 := by rw [hω_norm, one_pow]
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        norm_neg, norm_neg, hγku, hγvk, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
      change a ^ 2 + 2 * (a * (b * z)) + b ^ 2 = 1 at h1
      linarith only [h1]
    have hz2 : 7 / 16 ≤ 1 - z ^ 2 := by
      have hz := abs_le.mp hcone_z
      nlinarith only [hz.1, hz.2, sq_nonneg z]
    have hcoord_le : ∀ u v : ℝ, 0 < u → u ^ 2 + 2 * u * v * z + v ^ 2 = 1 → u ≤ 2 := by
      intro u v hu huv_sq
      have hsq : u ^ 2 * (1 - z ^ 2) ≤ 1 := by
        have hid : (v + u * z) ^ 2 + u ^ 2 * (1 - z ^ 2) = u ^ 2 + 2 * u * v * z + v ^ 2 := by
          ring
        linarith only [huv_sq, hid, sq_nonneg (v + u * z)]
      nlinarith only [hu, (by nlinarith only [hsq, hz2, sq_nonneg u] : u ^ 2 ≤ 4)]
    have ha_le : a ≤ 2 := hcoord_le a b ha hω_sq
    have hb_le : b ≤ 2 := hcoord_le b a hb (by linarith only [hω_sq])
    have hω_inner_n0 : |⟪a • (-γku) + b • (-γvk), n0⟫_ℝ| ≤ 4 / 1000 := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_neg_left,
        inner_neg_left]
      calc |a * (-⟪γku, n0⟫_ℝ) + b * (-⟪γvk, n0⟫_ℝ)|
          ≤ |a * (-⟪γku, n0⟫_ℝ)| + |b * (-⟪γvk, n0⟫_ℝ)| := abs_add_le _ _
        _ = a * |⟪γku, n0⟫_ℝ| + b * |⟪γvk, n0⟫_ℝ| := by
            rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb, abs_neg, abs_neg]
        _ ≤ 2 * (1 / 1000) + 2 * (1 / 1000) := by gcongr
        _ = 4 / 1000 := by norm_num
    have hnorm_sub_ge : 1 / 2 ≤ ‖γBad - (a • (-γku) + b • (-γvk))‖ := by
      have h1 : 1 / Real.sqrt 3 - 4 / 1000 ≤ |⟪γBad - (a • (-γku) + b • (-γvk)), n0⟫_ℝ| := by
        rw [inner_sub_left, hbad_inner]
        exact le_trans (by linarith [(abs_le.mp hω_inner_n0).2]) (le_abs_self _)
      have h2 : 1 / 2 ≤ 1 / Real.sqrt 3 - 4 / 1000 := by
        rw [le_sub_iff_add_le, le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
        have hs3 : Real.sqrt 3 ≤ 7 / 4 := by rw [Real.sqrt_le_iff]; norm_num
        linarith
      have hcs := abs_real_inner_le_norm (γBad - (a • (-γku) + b • (-γvk))) n0
      rw [hn0, mul_one] at hcs
      linarith only [h1, h2, hcs]
    have hang_ge := InnerProductGeometry.norm_sub_le_angle hγBad hω_norm
    rw [le_div_iff₀ Real.pi_pos]
    nlinarith only [hnorm_sub_ge, hang_ge, Real.pi_lt_four]

private abbrev witnessV : Type := Fin 3 × Fin 5000

private def witnessGraph : SimpleGraph witnessV where
  Adj u v := u.1 ≠ v.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

private instance instDecidableRelWitnessGraph : DecidableRel witnessGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 ≠ v.1))

private def witnessU0 : witnessV := (0, 0)
private def witnessV0 : witnessV := (1, 0)
private def witnessEBad : Sym2 witnessV := s(witnessU0, witnessV0)
private def witnessEb : Finset (Sym2 witnessV) := {witnessEBad}
private noncomputable def witnessEg : Finset (Sym2 witnessV) := witnessGraph.edgeFinset \ witnessEb
private def witnessEpsVec : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
private noncomputable def witnessN0 : EuclideanSpace ℝ (Fin 3) := (Real.sqrt 3)⁻¹ • witnessEpsVec

private noncomputable def witnessTStar (u : witnessV) : EuclideanSpace ℝ (Fin 3) :=
  anchorVec u.1 + ((u.2 : ℝ) / 100000000) • witnessEpsVec

private def witnessγBad : EuclideanSpace ℝ (Fin 3) := anchorVec 2

private noncomputable def witnessγ (u v : witnessV) : EuclideanSpace ℝ (Fin 3) :=
  if u = witnessU0 ∧ v = witnessV0 then witnessγBad
  else if u = witnessV0 ∧ v = witnessU0 then -witnessγBad
  else groundTruthDir witnessTStar u v

private noncomputable def witnessAncDir (a b : witnessV) : EuclideanSpace ℝ (Fin 3) :=
  ‖anchorVec a.1 - anchorVec b.1‖⁻¹ • (anchorVec a.1 - anchorVec b.1)

private lemma witness_γ_symm (u v : witnessV) : witnessγ v u = -witnessγ u v := by
  dsimp [witnessγ]
  by_cases h1 : u = witnessU0 ∧ v = witnessV0
  · rcases h1 with ⟨rfl, rfl⟩
    have hne : witnessV0 ≠ witnessU0 := by decide
    simp [hne]
  · by_cases h2 : u = witnessV0 ∧ v = witnessU0
    · rcases h2 with ⟨rfl, rfl⟩
      have hne : witnessU0 ≠ witnessV0 := by decide
      simp [hne]
    · have h1' : ¬ (v = witnessU0 ∧ u = witnessV0) := fun ⟨hv, hu⟩ ↦ h2 ⟨hu, hv⟩
      have h2' : ¬ (v = witnessV0 ∧ u = witnessU0) := fun ⟨hv, hu⟩ ↦ h1 ⟨hu, hv⟩
      simp only [h1, h2, h1', h2', ↓reduceIte]
      exact groundTruthDir_symm witnessTStar u v

private lemma witness_eps_norm_sq : ‖witnessEpsVec‖ ^ 2 = 3 := by
  dsimp [witnessEpsVec]; rw [threeVec_norm_sq]; norm_num

private lemma witness_eps_norm : ‖witnessEpsVec‖ = Real.sqrt 3 := by
  rw [← Real.sqrt_sq (norm_nonneg witnessEpsVec), witness_eps_norm_sq]

private lemma witness_n0_norm : ‖witnessN0‖ = 1 := by
  dsimp [witnessN0]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))),
    witness_eps_norm, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3))]

private lemma witness_eps_ortho (a b : Fin 3) :
    ⟪anchorVec a - anchorVec b, witnessEpsVec⟫_ℝ = 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [anchorVec, witnessEpsVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three]

private lemma witness_tStar_sub_norm_ge {u v : witnessV} (huv : witnessGraph.Adj u v) :
    Real.sqrt 2 ≤ ‖witnessTStar u - witnessTStar v‖ := by
  have hsq : ‖witnessTStar u - witnessTStar v‖ ^ 2 = ‖anchorVec u.1 - anchorVec v.1‖ ^ 2 +
      (((u.2 : ℝ) - (v.2 : ℝ)) / 100000000) ^ 2 * ‖witnessEpsVec‖ ^ 2 := by
    have hid : witnessTStar u - witnessTStar v = (anchorVec u.1 - anchorVec v.1) +
        (((u.2 : ℝ) - (v.2 : ℝ)) / 100000000) • witnessEpsVec := by dsimp [witnessTStar]; module
    rw [hid, norm_add_sq_real, real_inner_smul_right, witness_eps_ortho]
    simp only [mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [anchorVec_sub_norm_sq huv] at hsq
  have h2le : 2 ≤ ‖witnessTStar u - witnessTStar v‖ ^ 2 := by
    linarith [sq_nonneg ((((u.2 : ℝ) - (v.2 : ℝ)) / 100000000) * ‖witnessEpsVec‖),
      witness_eps_norm_sq]
  have hsq2 : Real.sqrt 2 ^ 2 ≤ ‖witnessTStar u - witnessTStar v‖ ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]; exact h2le
  nlinarith [norm_nonneg (witnessTStar u - witnessTStar v), Real.sqrt_nonneg 2]

private lemma witness_tStar_ne (u v : witnessV) (huv : witnessGraph.Adj u v) :
    witnessTStar u ≠ witnessTStar v := by
  intro h
  have hge := witness_tStar_sub_norm_ge huv
  rw [h, sub_self, norm_zero] at hge
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

private lemma witness_tStar_diff_bound (u v : witnessV) :
    ‖witnessTStar u - witnessTStar v - (anchorVec u.1 - anchorVec v.1)‖ ≤ 1 / 10000 := by
  have hid : witnessTStar u - witnessTStar v - (anchorVec u.1 - anchorVec v.1) =
      (((u.2 : ℝ) - (v.2 : ℝ)) / 100000000) • witnessEpsVec := by dsimp [witnessTStar]; module
  rw [hid, norm_smul, Real.norm_eq_abs, witness_eps_norm]
  have hu : (u.2 : ℝ) < 5000 := by exact_mod_cast u.2.isLt
  have hv : (v.2 : ℝ) < 5000 := by exact_mod_cast v.2.isLt
  have habs : |((u.2 : ℝ) - (v.2 : ℝ)) / 100000000| ≤ 1 / 20000 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 100000000), div_le_iff₀ (by norm_num), abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) u.2, Nat.cast_nonneg (α := ℝ) v.2]
  have hsqrt3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  nlinarith [abs_nonneg (((u.2 : ℝ) - (v.2 : ℝ)) / 100000000), Real.sqrt_nonneg 3]

private lemma witness_dir_close {u v : witnessV} (huv : witnessGraph.Adj u v) :
    ‖groundTruthDir witnessTStar u v - witnessAncDir u v‖ ≤ 1 / 5000 := by
  set x := witnessTStar u - witnessTStar v
  set y := anchorVec u.1 - anchorVec v.1
  have hy_norm : ‖y‖ = Real.sqrt 2 := anchorVec_sub_norm huv
  have hxy := witness_tStar_diff_bound u v
  have hx_pos : 0 < ‖x‖ :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) (witness_tStar_sub_norm_ge huv)
  have hy_pos : 0 < ‖y‖ := hy_norm ▸ Real.sqrt_pos.mpr (by norm_num)
  have hsplit : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y = ‖y‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • x := by module
  have hid_norm : ‖(‖x‖⁻¹ - ‖y‖⁻¹) • x‖ = |‖y‖ - ‖x‖| / ‖y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
    conv_lhs => rhs; rw [← abs_of_pos hx_pos]
    have heq : (‖y‖⁻¹ - ‖x‖⁻¹) * ‖x‖ = (‖x‖ - ‖y‖) / ‖y‖ := by
      field_simp [hx_pos.ne', hy_pos.ne']
    rw [← abs_mul, heq, abs_div, abs_of_pos hy_pos, abs_sub_comm]
  have htri2 : |‖y‖ - ‖x‖| ≤ 1 / 10000 := (abs_sub_comm ‖y‖ ‖x‖) ▸
    (abs_norm_sub_norm_le x y).trans hxy
  have h1y : ‖y‖⁻¹ ≤ 1 := by
    rw [hy_norm, inv_le_one_iff₀]; right; rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  calc ‖groundTruthDir witnessTStar u v - witnessAncDir u v‖
      = ‖‖y‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • x‖ := by
        rw [groundTruthDir_def]; exact congrArg norm hsplit
    _ ≤ ‖‖y‖⁻¹ • (x - y)‖ + ‖(‖x‖⁻¹ - ‖y‖⁻¹) • x‖ := norm_add_le _ _
    _ = ‖y‖⁻¹ * ‖x - y‖ + |‖y‖ - ‖x‖| / ‖y‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy_pos), hid_norm]
    _ ≤ ‖y‖⁻¹ * (1 / 10000) + (1 / 10000) / ‖y‖ := by gcongr
    _ = (2 / 10000) * ‖y‖⁻¹ := by ring
    _ ≤ (2 / 10000) * 1 := by gcongr
    _ = 1 / 5000 := by norm_num

private lemma witness_γBad_norm : ‖witnessγBad‖ = 1 := by
  have hsq : ‖witnessγBad‖ ^ 2 = 1 := by
    dsimp [witnessγBad, anchorVec]; rw [threeVec_norm_sq]; norm_num
  nlinarith [norm_nonneg witnessγBad]

private lemma witness_γ_norm (u v : witnessV) (huv : witnessGraph.Adj u v) :
    ‖witnessγ u v‖ = 1 := by
  dsimp [witnessγ]
  split_ifs
  · exact witness_γBad_norm
  · rw [norm_neg]; exact witness_γBad_norm
  · exact norm_groundTruthDir_of_ne' (witness_tStar_ne u v huv)

private lemma witness_eBad_mem : witnessEBad ∈ witnessGraph.edgeFinset :=
  witnessGraph.mem_edgeFinset.mpr (by decide)

private lemma witness_disj : Disjoint witnessEg witnessEb := disjoint_sdiff_self_left

private lemma witness_union : witnessEg ∪ witnessEb = witnessGraph.edgeFinset :=
  Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr witness_eBad_mem)

private lemma witness_γ_good (u v : witnessV) (huv : s(u, v) ∈ witnessEg) :
    witnessγ u v = groundTruthDir witnessTStar u v := by
  have hnot : s(u, v) ≠ witnessEBad :=
    (Finset.mem_sdiff.mp huv).2 ∘ Finset.mem_singleton.mpr
  simp [witnessγ, show ¬ (u = witnessU0 ∧
    v = witnessV0) from fun ⟨hu, hv⟩ ↦ hnot (by subst hu hv; rfl),
    show ¬ (u = witnessV0 ∧
      v = witnessU0) from fun ⟨hu, hv⟩ ↦ hnot (by subst hu hv; exact Sym2.eq_swap)]

private lemma witness_γ_bad (u v : witnessV) (huv : s(u, v) ∈ witnessEb) :
    witnessγ u v ≠ groundTruthDir witnessTStar u v := by
  rw [witnessEb, Finset.mem_singleton] at huv
  have hsub : witnessTStar witnessU0 - witnessTStar witnessV0 = WithLp.toLp 2 ![1, -1, 0] := by
    ext i; fin_cases i <;> simp [witnessTStar, witnessU0, witnessV0, anchorVec, witnessEpsVec]
  have hnorm : ‖witnessTStar witnessU0 - witnessTStar witnessV0‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsub, threeVec_norm_sq]; norm_num
  have hneq0 : witnessγBad ≠ groundTruthDir witnessTStar witnessU0 witnessV0 := by
    intro heq
    have h2 := congr_fun (congrArg WithLp.ofLp heq) 2
    rw [groundTruthDir_def, hnorm, hsub] at h2
    simp [witnessγBad, anchorVec] at h2
  rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa [witnessγ] using hneq0
  · have hne : ¬ (witnessV0 = witnessU0 ∧ witnessU0 = witnessV0) := by decide
    have hval : witnessγ witnessV0 witnessU0 = -witnessγBad := by simp [witnessγ, hne]
    rw [hval, groundTruthDir_symm]
    exact fun h ↦ hneq0 (neg_inj.mp h)

private lemma fin3_third_cluster (a b : Fin 3) (hab : a ≠ b) :
    ∃ c : Fin 3, c ≠ a ∧ c ≠ b ∧ ∀ x : Fin 3, x ≠ a ∧ x ≠ b → x = c := by
  fin_cases a <;> fin_cases b <;> first
    | exact absurd rfl hab
    | exact ⟨0, by decide, by decide, by decide⟩
    | exact ⟨1, by decide, by decide, by decide⟩
    | exact ⟨2, by decide, by decide, by decide⟩

private lemma witness_N_card (u v : witnessV) (huv : witnessGraph.Adj u v) :
    (commonNeighborsFinset witnessGraph u v).card = 5000 := by
  obtain ⟨c, hcu, hcv, huniq⟩ := fin3_third_cluster u.1 v.1 huv
  have hset : commonNeighborsFinset witnessGraph u v =
      (Finset.univ : Finset (Fin 5000)).map
        ⟨fun l ↦ (c, l), fun l₁ l₂ h ↦ by injection h⟩ := by
    refine Finset.ext fun k ↦ ?_
    rw [mem_commonNeighborsFinset]
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hk1, hk2⟩ ↦ ⟨k.2, Prod.ext (huniq k.1 ⟨hk1.symm, hk2.symm⟩).symm rfl⟩,
      fun ⟨_, hl⟩ ↦ hl ▸ ⟨hcu.symm, hcv.symm⟩⟩
  rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma witness_N_ne (u v : witnessV) (huv : witnessGraph.Adj u v) :
    (commonNeighborsFinset witnessGraph u v).Nonempty := by
  rw [← Finset.card_pos, witness_N_card u v huv]; norm_num

private lemma witness_B_card_le (u v : witnessV) (huv : witnessGraph.Adj u v) :
    (badCommonNeighborsFinset witnessGraph witnessEg u v).card ≤ 1 := by
  obtain ⟨c, _, _, huniq⟩ := fin3_third_cluster u.1 v.1 huv
  have hend : ∀ {x y : witnessV}, s(x, y) = witnessEBad → y = witnessU0 ∨ y = witnessV0 := by
    intro x y hxy; rcases Sym2.eq_iff.mp hxy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  have hk_in : ∀ k : witnessV, witnessGraph.Adj u k → witnessGraph.Adj v k →
      ¬ (s(u, k) ∈ witnessEg ∧ s(v, k) ∈ witnessEg) →
      (k = witnessU0 ∨ k = witnessV0) ∧ k.1 = c := by
    intro k huk hvk hnot
    have hor : s(u, k) = witnessEBad ∨ s(v, k) = witnessEBad := by
      by_contra h; push Not at h
      exact hnot ⟨Finset.mem_sdiff.mpr ⟨witnessGraph.mem_edgeFinset.mpr huk,
          Finset.notMem_singleton.mpr h.1⟩,
        Finset.mem_sdiff.mpr ⟨witnessGraph.mem_edgeFinset.mpr hvk,
          Finset.notMem_singleton.mpr h.2⟩⟩
    exact ⟨hor.elim hend hend, huniq k.1 ⟨huk.symm, hvk.symm⟩⟩
  refine Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ ↦ ?_
  rw [mem_badCommonNeighborsFinset] at hk₁ hk₂
  rcases hk_in k₁ hk₁.1 hk₁.2.1 hk₁.2.2 with ⟨rfl | rfl, hc1⟩ <;>
    rcases hk_in k₂ hk₂.1 hk₂.2.1 hk₂.2.2 with ⟨rfl | rfl, hc2⟩ <;>
    first | rfl | exact absurd (hc1.trans hc2.symm) (by decide)

private lemma witness_B_witness_pos : 0 < maxBadNeighborRatio witnessGraph witnessEg := by
  let w0 : witnessV := (2, 0)
  have h0w : witnessGraph.Adj witnessU0 w0 := by decide
  have hmem : witnessV0 ∈ badCommonNeighborsFinset witnessGraph witnessEg witnessU0 w0 := by
    rw [mem_badCommonNeighborsFinset]
    refine ⟨by decide, by decide, fun ⟨hbad, _⟩ ↦ ?_⟩
    rw [witnessEg, Finset.mem_sdiff, witnessEb, Finset.mem_singleton] at hbad
    exact hbad.2 rfl
  have hpos_card : (0 : ℝ) <
      (badCommonNeighborsFinset witnessGraph witnessEg witnessU0 w0).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨witnessV0, hmem⟩)
  have hN_pos : (0 : ℝ) < (commonNeighborsFinset witnessGraph witnessU0 w0).card :=
    Nat.cast_pos.mpr (witness_N_ne witnessU0 w0 h0w).card_pos
  exact lt_of_lt_of_le (div_pos hpos_card hN_pos)
    (card_bad_div_card_common_le_maxBadNeighborRatio witnessGraph witnessEg h0w)

private lemma witness_lam_le : maxBadNeighborRatio witnessGraph witnessEg ≤ 1 / 5000 := by
  refine maxBadNeighborRatio_le_of_forall witnessGraph witnessEg
    ⟨witnessEBad, witness_eBad_mem⟩ fun u v huv ↦ ?_
  rw [show ((commonNeighborsFinset witnessGraph u v).card : ℝ) = 5000 from
    by exact_mod_cast witness_N_card u v huv]
  exact div_le_div_of_nonneg_right (by exact_mod_cast witness_B_card_le u v huv) (by norm_num)

private lemma witness_ancDir_norm {a b : witnessV} (hab : witnessGraph.Adj a b) :
    ‖witnessAncDir a b‖ = 1 := by
  dsimp [witnessAncDir]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr
    (anchorVec_sub_norm hab ▸ Real.sqrt_pos.mpr (by norm_num))),
    inv_mul_cancel₀ (anchorVec_sub_norm hab ▸ Real.sqrt_pos.mpr (by norm_num)).ne']

private lemma witness_ancDir_inner {a b c : witnessV}
    (hac : witnessGraph.Adj a c) (hbc : witnessGraph.Adj b c) (hab : a.1 ≠ b.1) :
    ⟪witnessAncDir a c, witnessAncDir b c⟫_ℝ = 1 / 2 := by
  dsimp [witnessAncDir]
  rw [real_inner_smul_left, real_inner_smul_right, anchorVec_sub_inner hac hbc hab,
    anchorVec_sub_norm hac, anchorVec_sub_norm hbc]
  have hsqrt : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  linarith only [hsqrt]

private lemma witness_γ_anc {a b : witnessV} (hab : witnessGraph.Adj a b)
    (hne : s(a, b) ≠ witnessEBad) :
    ‖witnessγ a b - witnessAncDir a b‖ ≤ 1 / 5000 := by
  have hmem : s(a, b) ∈ witnessEg :=
    Finset.mem_sdiff.mpr ⟨witnessGraph.mem_edgeFinset.mpr hab, Finset.notMem_singleton.mpr hne⟩
  rw [witness_γ_good a b hmem]
  exact witness_dir_close hab

private lemma abs_inner_sub_le_of_close {x y x₀ y₀ : EuclideanSpace ℝ (Fin 3)}
    (hx : ‖x - x₀‖ ≤ 1 / 5000) (hy : ‖y - y₀‖ ≤ 1 / 5000)
    (hx₀ : ‖x₀‖ = 1) (hy1 : ‖y‖ = 1) :
    |⟪x, y⟫_ℝ - ⟪x₀, y₀⟫_ℝ| ≤ 1 / 2500 := by
  have hid : ⟪x, y⟫_ℝ - ⟪x₀, y₀⟫_ℝ = ⟪x - x₀, y⟫_ℝ + ⟪x₀, y - y₀⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right]; ring
  rw [hid]
  calc |⟪x - x₀, y⟫_ℝ + ⟪x₀, y - y₀⟫_ℝ|
      ≤ |⟪x - x₀, y⟫_ℝ| + |⟪x₀, y - y₀⟫_ℝ| := abs_add_le _ _
    _ ≤ ‖x - x₀‖ * ‖y‖ + ‖x₀‖ * ‖y - y₀‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ (1 / 5000) * 1 + 1 * (1 / 5000) := by rw [hy1, hx₀]; gcongr
    _ = 1 / 2500 := by norm_num

private lemma witness_inner_lt_of_bad_left {a b k : witnessV}
    (hab : witnessGraph.Adj a b) (hak : witnessGraph.Adj a k) (hbk : witnessGraph.Adj b k)
    (hak_bad : s(a, k) = witnessEBad) (hbk_good : s(b, k) ≠ witnessEBad) :
    |⟪witnessγ a k, witnessγ b k⟫_ℝ| < Real.sqrt 3 / 2 := by
  have hcases : (b.1 = 2 ∧ k.1 = 1 ∧ witnessγ a k = anchorVec 2) ∨
      (b.1 = 2 ∧ k.1 = 0 ∧ witnessγ a k = -anchorVec 2) := by
    rcases Sym2.eq_iff.mp hak_bad with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hb0 : b.1.val ≠ 0 := fun h ↦ hab.symm (Fin.ext h)
      have hb1 : b.1.val ≠ 1 := fun h ↦ hbk (Fin.ext h)
      exact Or.inl ⟨Fin.ext (by have := b.1.isLt; omega), rfl, by simp [witnessγ, witnessγBad]⟩
    · have hb0 : b.1.val ≠ 0 := fun h ↦ hbk (Fin.ext h)
      have hb1 : b.1.val ≠ 1 := fun h ↦ hab.symm (Fin.ext h)
      have hne : ¬ (witnessV0 = witnessU0 ∧ witnessU0 = witnessV0) := by decide
      exact Or.inr ⟨Fin.ext (by have := b.1.isLt; omega), rfl,
        by simp [witnessγ, witnessγBad, hne]⟩
  have h1 : |⟪witnessγ a k, witnessAncDir b k⟫_ℝ| = 1 / Real.sqrt 2 := by
    have hb_norm := anchorVec_sub_norm hbk
    have hdot : |⟪witnessγ a k, anchorVec b.1 - anchorVec k.1⟫_ℝ| = 1 := by
      rcases hcases with ⟨hb1, hk1, hγ⟩ | ⟨hb1, hk1, hγ⟩ <;>
        rw [hγ, hb1, hk1] <;>
        simp [anchorVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    dsimp [witnessAncDir]
    rw [real_inner_smul_right, abs_mul,
      abs_of_pos (inv_pos.mpr (hb_norm ▸ Real.sqrt_pos.mpr (by norm_num))), hdot, hb_norm,
      mul_one, inv_eq_one_div]
  have hdiff : |⟪witnessγ a k, witnessγ b k⟫_ℝ - ⟪witnessγ a k, witnessAncDir b k⟫_ℝ| ≤
      1 / 5000 := by
    rw [← inner_sub_right]
    calc |⟪witnessγ a k, witnessγ b k - witnessAncDir b k⟫_ℝ|
        ≤ ‖witnessγ a k‖ * ‖witnessγ b k - witnessAncDir b k‖ := abs_real_inner_le_norm _ _
      _ = 1 * ‖witnessγ b k - witnessAncDir b k‖ := by rw [witness_γ_norm a k hak]
      _ ≤ 1 / 5000 := by rw [one_mul]; exact witness_γ_anc hbk hbk_good
  have hsqrt2 : 1 / Real.sqrt 2 < 3 / 4 := by
    rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
    have : (16 : ℝ) < 9 * 2 := by norm_num
    nlinarith only [this, Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqrt3 : 3 / 4 + 1 / 5000 < Real.sqrt 3 / 2 := by
    have : (1501 : ℝ) ^ 2 < 3 * 1000 ^ 2 := by norm_num
    nlinarith only [this, Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  linarith only [(abs_sub_abs_le_abs_sub (⟪witnessγ a k, witnessγ b k⟫_ℝ)
    (⟪witnessγ a k, witnessAncDir b k⟫_ℝ)), h1, hdiff, hsqrt2, hsqrt3]

private lemma witness_angle_pi6 (u v : witnessV) (huv_adj : witnessGraph.Adj u v)
    (k : witnessV) (hk : k ∈ commonNeighborsFinset witnessGraph u v) :
    Real.pi / 6 < InnerProductGeometry.angle (witnessγ u k) (witnessγ v k) ∧
      InnerProductGeometry.angle (witnessγ u k) (witnessγ v k) < Real.pi - Real.pi / 6 := by
  rw [mem_commonNeighborsFinset] at hk
  rcases hk with ⟨huk, hvk⟩
  have hcos_abs_lt : |⟪witnessγ u k, witnessγ v k⟫_ℝ| < Real.sqrt 3 / 2 := by
    by_cases huk_bad : s(u, k) = witnessEBad
    · have hvk_good : s(v, k) ≠ witnessEBad := by
        intro hvk_bad
        have hne_u0v0 : witnessU0 ≠ witnessV0 := by decide
        rcases Sym2.eq_iff.mp huk_bad with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases Sym2.eq_iff.mp hvk_bad with ⟨hv, hkv⟩ | ⟨hv, hku⟩
        · exact witnessGraph.ne_of_adj huv_adj hv.symm
        · exact hne_u0v0 hku.symm
        · exact hne_u0v0 hkv
        · exact witnessGraph.ne_of_adj huv_adj hv.symm
      exact witness_inner_lt_of_bad_left huv_adj huk hvk huk_bad hvk_good
    · by_cases hvk_bad : s(v, k) = witnessEBad
      · rw [real_inner_comm]
        exact witness_inner_lt_of_bad_left huv_adj.symm hvk huk hvk_bad huk_bad
      · have h0 := witness_ancDir_inner huk hvk huv_adj
        have hdiff := abs_inner_sub_le_of_close (witness_γ_anc huk huk_bad)
          (witness_γ_anc hvk hvk_bad) (witness_ancDir_norm huk) (witness_γ_norm v k hvk)
        have hsqrt3 : 1 / 2 + 1 / 2500 < Real.sqrt 3 / 2 := by
          have : (1251 : ℝ) ^ 2 < 3 * 1250 ^ 2 := by norm_num
          nlinarith only [this, Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        rw [h0] at hdiff
        exact (abs_le.mpr ⟨by linarith [(abs_le.mp hdiff).1],
          by linarith [(abs_le.mp hdiff).2]⟩).trans_lt hsqrt3
  have hcos_eq : Real.cos (InnerProductGeometry.angle (witnessγ u k) (witnessγ v k)) =
      ⟪witnessγ u k, witnessγ v k⟫_ℝ :=
    (InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one (witness_γ_norm u k huk)
      (witness_γ_norm v k hvk)).symm
  have hcos_pi6 : Real.cos (Real.pi / 6) = Real.sqrt 3 / 2 := Real.cos_pi_div_six
  have hcos_5pi6 : Real.cos (Real.pi - Real.pi / 6) = -(Real.sqrt 3 / 2) := by
    rw [Real.cos_pi_sub, hcos_pi6]
  have hθ_mem : InnerProductGeometry.angle (witnessγ u k) (witnessγ v k) ∈
      Set.Icc (0 : ℝ) Real.pi :=
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  have hpi6_mem : Real.pi / 6 ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h5pi6_mem : Real.pi - Real.pi / 6 ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  exact ⟨(Real.strictAntiOn_cos.lt_iff_gt hθ_mem hpi6_mem).mp
      (by rw [hcos_pi6, hcos_eq]; exact (abs_lt.mp hcos_abs_lt).2),
    (Real.strictAntiOn_cos.lt_iff_gt h5pi6_mem hθ_mem).mp
      (by rw [hcos_5pi6, hcos_eq]; exact (abs_lt.mp hcos_abs_lt).1)⟩

private lemma witness_groundTruthDir_inner_n0_le {a b : witnessV} (hab : witnessGraph.Adj a b) :
    |⟪groundTruthDir witnessTStar a b, witnessN0⟫_ℝ| ≤ 1 / 1000 := by
  have hortho : ⟪anchorVec a.1 - anchorVec b.1, witnessN0⟫_ℝ = 0 := by
    dsimp [witnessN0]; rw [real_inner_smul_right, witness_eps_ortho, mul_zero]
  have hnorm_ge := witness_tStar_sub_norm_ge hab
  have hnorm_pos : 0 < ‖witnessTStar a - witnessTStar b‖ :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hnorm_ge
  have hid : ⟪witnessTStar a - witnessTStar b, witnessN0⟫_ℝ =
      ⟪witnessTStar a - witnessTStar b - (anchorVec a.1 - anchorVec b.1), witnessN0⟫_ℝ := by
    conv_rhs => rw [inner_sub_left, hortho, sub_zero]
  rw [groundTruthDir_def, real_inner_smul_left, hid, abs_mul, abs_of_pos (inv_pos.mpr hnorm_pos)]
  have hcs := abs_real_inner_le_norm
    (witnessTStar a - witnessTStar b - (anchorVec a.1 - anchorVec b.1)) witnessN0
  have hdiff := witness_tStar_diff_bound a b
  have hinv : ‖witnessTStar a - witnessTStar b‖⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]; right
    exact (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num :
      (1 : ℝ) ≤ Real.sqrt 2).trans hnorm_ge
  rw [witness_n0_norm, mul_one] at hcs
  calc ‖witnessTStar a - witnessTStar b‖⁻¹ *
        |⟪witnessTStar a - witnessTStar b - (anchorVec a.1 - anchorVec b.1), witnessN0⟫_ℝ|
      ≤ 1 * (1 / 10000) := by gcongr; exact hcs.trans hdiff
    _ ≤ 1 / 1000 := by norm_num

private lemma witness_mu_u0v0 :
    1 / 10 ≤
      (∑ k ∈ goodCommonNeighborsFinset witnessGraph witnessEg witnessU0 witnessV0,
          aabEdgeInconsistency witnessγ witnessU0 witnessV0 k) /
        (((goodCommonNeighborsFinset witnessGraph witnessEg witnessU0 witnessV0).card : ℝ) *
          angularCorruption (witnessγ witnessU0 witnessV0)
            (groundTruthDir witnessTStar witnessU0 witnessV0)) := by
  have huv_adj : witnessGraph.Adj witnessU0 witnessV0 := by decide
  have hG_pos : (0 : ℝ) <
      (goodCommonNeighborsFinset witnessGraph witnessEg witnessU0 witnessV0).card := by
    have hB : ((badCommonNeighborsFinset witnessGraph witnessEg witnessU0 witnessV0).card : ℝ) ≤
        1 := by exact_mod_cast witness_B_card_le witnessU0 witnessV0 huv_adj
    have hpartR :
        ((goodCommonNeighborsFinset witnessGraph witnessEg witnessU0 witnessV0).card : ℝ) +
          ((badCommonNeighborsFinset witnessGraph witnessEg witnessU0 witnessV0).card : ℝ) =
            5000 := by
      exact_mod_cast (witness_N_card witnessU0 witnessV0 huv_adj ▸
        card_good_add_card_bad witnessGraph witnessEg witnessU0 witnessV0)
    linarith only [hB, hpartR]
  have hcorr_le1 := angularCorruption_le_one (witnessγ witnessU0 witnessV0)
    (groundTruthDir witnessTStar witnessU0 witnessV0)
  have hcorr_pos :
      0 < angularCorruption (witnessγ witnessU0 witnessV0)
        (groundTruthDir witnessTStar witnessU0 witnessV0) := by
    refine lt_of_le_of_ne (angularCorruption_nonneg _ _) (Ne.symm fun h0 ↦ ?_)
    rw [angularCorruption_eq_zero_iff (witness_γ_norm witnessU0 witnessV0 huv_adj)
      (norm_groundTruthDir_of_ne' (witness_tStar_ne witnessU0 witnessV0 huv_adj))] at h0
    exact witness_γ_bad witnessU0 witnessV0 (Finset.mem_singleton_self _) h0
  have hd_lb : ∀ k ∈ goodCommonNeighborsFinset witnessGraph witnessEg witnessU0 witnessV0,
      1 / 10 ≤ aabEdgeInconsistency witnessγ witnessU0 witnessV0 k := by
    intro k hk
    rw [mem_goodCommonNeighborsFinset] at hk
    rcases hk with ⟨huk, hvk, huk_g, hvk_g⟩
    have hγu0 : witnessγ witnessU0 witnessV0 = witnessγBad := by simp [witnessγ]
    have hγvk : witnessγ witnessV0 k = groundTruthDir witnessTStar witnessV0 k :=
      witness_γ_good witnessV0 k hvk_g
    have hγku : witnessγ k witnessU0 = groundTruthDir witnessTStar k witnessU0 := by
      rw [witness_γ_symm witnessU0 k, groundTruthDir_symm, witness_γ_good witnessU0 k huk_g]
    have hγvk_inner_n0 : |⟪witnessγ witnessV0 k, witnessN0⟫_ℝ| ≤ 1 / 1000 :=
      hγvk ▸ witness_groundTruthDir_inner_n0_le hvk
    have hγku_inner_n0 : |⟪witnessγ k witnessU0, witnessN0⟫_ℝ| ≤ 1 / 1000 :=
      hγku ▸ witness_groundTruthDir_inner_n0_le huk.symm
    have hbad_inner : ⟪witnessγBad, witnessN0⟫_ℝ = 1 / Real.sqrt 3 := by
      dsimp [witnessN0, witnessγBad, anchorVec, witnessEpsVec]
      rw [real_inner_smul_right]
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    have hk1 : k.1 = 2 := by
      have hk0 : k.1.val ≠ 0 := fun h ↦ huk (Fin.ext h.symm)
      have hk1' : k.1.val ≠ 1 := fun h ↦ hvk (Fin.ext h.symm)
      exact Fin.ext (by have := k.1.isLt; omega)
    have hcone_z : |⟪-witnessγ k witnessU0, -witnessγ witnessV0 k⟫_ℝ| ≤ 3 / 4 := by
      rw [inner_neg_neg, hγku, hγvk]
      have hd_base : ⟪witnessAncDir k witnessU0, witnessAncDir witnessV0 k⟫_ℝ = -(1 / 2) := by
        dsimp [witnessAncDir]
        rw [real_inner_smul_left, real_inner_smul_right, anchorVec_sub_norm huk.symm,
          anchorVec_sub_norm hvk, hk1]
        have hdot : ⟪anchorVec 2 - anchorVec witnessU0.1,
            anchorVec witnessV0.1 - anchorVec 2⟫_ℝ = -1 := by
          simp [witnessU0, witnessV0, anchorVec, EuclideanSpace.inner_eq_star_dotProduct,
            dotProduct, Fin.sum_univ_three]
        rw [hdot]
        field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
        linarith only [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hdiff_in := abs_inner_sub_le_of_close (witness_dir_close huk.symm)
        (witness_dir_close hvk) (witness_ancDir_norm huk.symm)
        (norm_groundTruthDir_of_ne' (witness_tStar_ne witnessV0 k hvk))
      rw [hd_base] at hdiff_in
      exact abs_le.mpr ⟨by linarith [(abs_le.mp hdiff_in).1],
        by linarith [(abs_le.mp hdiff_in).2]⟩
    have hne_cone : -witnessγ k witnessU0 + -witnessγ witnessV0 k ≠ 0 := by
      intro h0
      have hEq : -witnessγ k witnessU0 = witnessγ witnessV0 k :=
        eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)
      rw [hEq, inner_neg_right, real_inner_self_eq_norm_sq,
        witness_γ_norm witnessV0 k hvk, one_pow, abs_neg, abs_one] at hcone_z
      norm_num at hcone_z
    rw [aabEdgeInconsistency_def, hγu0]
    exact cone_inconsistency_ge_one_tenth witness_γBad_norm (witness_γ_norm witnessV0 k hvk)
      (witness_γ_norm k witnessU0 huk.symm) witness_n0_norm hne_cone hcone_z hγku_inner_n0
      hγvk_inner_n0 hbad_inner
  have hsum_ge :
      ((goodCommonNeighborsFinset witnessGraph witnessEg witnessU0 witnessV0).card : ℝ) * (1 / 10) ≤
      ∑ k ∈ goodCommonNeighborsFinset witnessGraph witnessEg witnessU0 witnessV0,
        aabEdgeInconsistency witnessγ witnessU0 witnessV0 k := by
    simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hd_lb
  rw [le_div_iff₀ (mul_pos hG_pos hcorr_pos)]
  nlinarith [mul_le_mul_of_nonneg_left hcorr_le1 hG_pos.le, hsum_ge]

private lemma witness_mu_ge :
    1 / 10 ≤ minCleanWedgeRatio witnessGraph witnessEg witnessEb witnessTStar witnessγ
      witness_γ_symm := by
  refine le_minCleanWedgeRatio_of_forall witnessGraph witnessEg witnessEb witnessTStar witnessγ
    witness_γ_symm ⟨witnessEBad, Finset.mem_singleton_self _⟩ fun u v huv ↦ ?_
  rw [witnessEb, Finset.mem_singleton] at huv
  rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact witness_mu_u0v0
  · rw [goodCommonNeighborsFinset_symm, witness_γ_symm witnessU0 witnessV0,
      groundTruthDir_symm witnessTStar witnessU0 witnessV0, angularCorruption_neg_neg,
      Finset.sum_congr rfl fun k _ ↦ aabEdgeInconsistency_symm witness_γ_symm witnessU0 witnessV0 k]
    exact witness_mu_u0v0

private lemma stabilityConst_pi_div_six_le : stabilityConst (Real.pi / 6) ≤ 20 := by
  rw [stabilityConst_def, Real.cos_pi_div_six, Real.sin_pi_div_six]
  have hsqrt3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_iff]; norm_num
  have h54 : 5 - 4 * (Real.sqrt 3 / 2) ^ 2 = 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [h54, show (1 / 2 : ℝ) ^ 2 = 1 / 4 from by norm_num]
  linarith only [hsqrt3, hsqrt2]

private lemma witness_recoveryThreshold_gt {C μ : ℝ} (hC_pos : 0 < C) (hC_le : C ≤ 20)
    (hμ_ge : 1 / 10 ≤ μ) :
    1 / 2000 < recoveryThreshold C μ := by
  have hμ_pos : 0 < μ := by linarith only [hμ_ge]
  set K : ℝ := Real.exp 1 * C / μ
  have hK_pos : 0 < K := div_pos (mul_pos (Real.exp_pos 1) hC_pos) hμ_pos
  have hprod : Real.exp 1 * C < 60 := by
    nlinarith [Real.exp_one_lt_three, Real.exp_pos 1, hC_le]
  have hK_lt : K < 600 := by
    dsimp [K]; rw [div_lt_iff₀ hμ_pos]; linarith only [hprod, hμ_ge]
  have hsqrt_lt : Real.sqrt (K * (2 + K)) < K + 1 := by
    rw [Real.sqrt_lt' (by positivity)]; nlinarith only
  have hden_pos : 0 < 1 + K + Real.sqrt (K * (2 + K)) := by positivity
  rw [recoveryThreshold_eq_inv hC_pos hμ_pos]
  exact one_div_lt_one_div_of_lt hden_pos (by linarith only [hK_lt, hsqrt_lt])

/-- **Non-vacuity witness for Theorem 2.1 (`exact_location_recovery_taab`)**: constructs a
nondegenerate complete tripartite viewing graph $K_{5000,5000,5000}$ on `Fin 3 × Fin 5000` with
distinct camera centers at the corners of a regular 2-simplex in $\mathbb{R}^3$ (`anchorVec`)
plus small distinct cluster offsets, one corrupted edge `((0, 0), (1, 0))` directed along
`anchorVec 2`, and parameters `α = π / 6`, `β₀ = 2500`, `r = 3 / 2`, proving that **all**
hypotheses of `exact_location_recovery_taab` hold jointly and yield the exact recovery bounds. -/
theorem exact_location_recovery_nonvacuity_witness :
    ∃ (G : SimpleGraph (Fin 3 × Fin 5000)) (_ : DecidableRel G.Adj)
      (Eg Eb : Finset (Sym2 (Fin 3 × Fin 5000)))
      (tStar : Fin 3 × Fin 5000 → EuclideanSpace ℝ (Fin 3))
      (γ : Fin 3 × Fin 5000 → Fin 3 × Fin 5000 → EuclideanSpace ℝ (Fin 3))
      (hγ_symm : ∀ u v, γ v u = -γ u v)
      (α β₀ r : ℝ),
      Disjoint Eg Eb ∧ Eg ∪ Eb = G.edgeFinset ∧
      (∀ u v, G.Adj u v → tStar u ≠ tStar v) ∧
      (∀ u v, G.Adj u v → ‖γ u v‖ = 1) ∧
      (∀ u v, s(u, v) ∈ Eg → γ u v = groundTruthDir tStar u v) ∧
      (∀ u v, s(u, v) ∈ Eb → γ u v ≠ groundTruthDir tStar u v) ∧
      (∀ u v, G.Adj u v → (commonNeighborsFinset G u v).Nonempty) ∧
      0 < α ∧
      (∀ u v, s(u, v) ∈ Eg → ∀ k ∈ commonNeighborsFinset G u v,
        α < InnerProductGeometry.angle (γ u k) (γ v k) ∧
          InnerProductGeometry.angle (γ u k) (γ v k) < Real.pi - α) ∧
      0 < maxBadNeighborRatio G Eg ∧
      0 < minCleanWedgeRatio G Eg Eb tStar γ hγ_symm ∧
      maxBadNeighborRatio G Eg <
        recoveryThreshold (stabilityConst α) (minCleanWedgeRatio G Eg Eb tStar γ hγ_symm) ∧
      0 < β₀ ∧ β₀ ≤ 1 / (2 * maxBadNeighborRatio G Eg) ∧
      1 < r ∧
      r < minCleanWedgeRatio G Eg Eb tStar γ hγ_symm * (1 - maxBadNeighborRatio G Eg) ^ 2 /
        (2 * Real.exp 1 * stabilityConst α * maxBadNeighborRatio G Eg) ∧
      (∀ t : ℕ,
        (∀ u v, s(u, v) ∈ Eg →
          reweightedAabIter (commonNeighborsFinset G) γ β₀ r t u v ≤ 1 / (2 * β₀ * r ^ t)) ∧
        (∀ u v, s(u, v) ∈ Eb →
          (minCleanWedgeRatio G Eg Eb tStar γ hγ_symm / Real.exp 1) *
              (1 - maxBadNeighborRatio G Eg) *
              angularCorruption (γ u v) (groundTruthDir tStar u v) ≤
            reweightedAabIter (commonNeighborsFinset G) γ β₀ r t u v)) := by
  have hC_pos := stabilityConst_pos (by positivity : (0 : ℝ) < Real.pi / 6)
    (by linarith only [Real.pi_pos])
  have hC_le := stabilityConst_pi_div_six_le
  have hmu_ge := witness_mu_ge
  have hmu_pos : 0 < minCleanWedgeRatio witnessGraph witnessEg witnessEb
      witnessTStar witnessγ witness_γ_symm := by linarith only [hmu_ge]
  have hlam_pos := witness_B_witness_pos
  have hlam_le := witness_lam_le
  have hlam_lt : maxBadNeighborRatio witnessGraph witnessEg <
      recoveryThreshold (stabilityConst (Real.pi / 6))
        (minCleanWedgeRatio witnessGraph witnessEg witnessEb witnessTStar witnessγ
          witness_γ_symm) :=
    lt_of_le_of_lt hlam_le
      (lt_trans (by norm_num) (witness_recoveryThreshold_gt hC_pos hC_le hmu_ge))
  have hβ₀_le : (2500 : ℝ) ≤ 1 / (2 * maxBadNeighborRatio witnessGraph witnessEg) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) hlam_pos)]; linarith only [hlam_le]
  have hr_lt : (3 / 2 : ℝ) <
      minCleanWedgeRatio witnessGraph witnessEg witnessEb witnessTStar witnessγ witness_γ_symm *
          (1 - maxBadNeighborRatio witnessGraph witnessEg) ^ 2 /
        (2 * Real.exp 1 * stabilityConst (Real.pi / 6) *
          maxBadNeighborRatio witnessGraph witnessEg) := by
    set lam := maxBadNeighborRatio witnessGraph witnessEg
    set mu := minCleanWedgeRatio witnessGraph witnessEg witnessEb witnessTStar witnessγ
      witness_γ_symm
    set C := stabilityConst (Real.pi / 6)
    have hden_pos : 0 < 2 * Real.exp 1 * C * lam := by positivity
    have h1 : 2 * Real.exp 1 * C ≤ 120 := by
      nlinarith [Real.exp_one_lt_three, Real.exp_pos 1, hC_le]
    have hden_ub : 2 * Real.exp 1 * C * lam ≤ 3 / 125 :=
      (mul_le_mul h1 hlam_le hlam_pos.le (by positivity)).trans (by norm_num)
    have hnum_lb : (1 / 10 : ℝ) * (4999 / 5000) ^ 2 ≤ mu * (1 - lam) ^ 2 :=
      mul_le_mul hmu_ge (by nlinarith [hlam_le]) (by positivity) (by positivity)
    rw [lt_div_iff₀ hden_pos]; nlinarith only [hden_ub, hnum_lb, hden_pos]
  have hangle_eg : ∀ u v, s(u, v) ∈ witnessEg → ∀ k ∈ commonNeighborsFinset witnessGraph u v,
      Real.pi / 6 < InnerProductGeometry.angle (witnessγ u k) (witnessγ v k) ∧
        InnerProductGeometry.angle (witnessγ u k) (witnessγ v k) < Real.pi - Real.pi / 6 :=
    fun u v huv ↦ witness_angle_pi6 u v (witnessGraph.mem_edgeFinset.mp (Finset.sdiff_subset huv))
  have hrec := exact_location_recovery_taab witnessGraph witnessEg witnessEb witness_union
    witnessTStar witness_tStar_ne witnessγ witness_γ_symm witness_γ_norm witness_γ_good
    witness_γ_bad witness_N_ne (by positivity) hangle_eg hlam_pos hmu_pos hlam_lt
    (by norm_num : (0 : ℝ) < 2500) hβ₀_le (by norm_num : (1 : ℝ) < 3 / 2) hr_lt
  exact ⟨witnessGraph, instDecidableRelWitnessGraph, witnessEg, witnessEb, witnessTStar,
    witnessγ, witness_γ_symm, Real.pi / 6, 2500, 3 / 2, witness_disj, witness_union,
    witness_tStar_ne, witness_γ_norm, witness_γ_good, witness_γ_bad, witness_N_ne,
    by positivity, hangle_eg, hlam_pos, hmu_pos, hlam_lt, by norm_num, hβ₀_le,
    by norm_num, hr_lt, hrec⟩

private lemma witness_wellShaped_eq_common (u v : witnessV) (huv : witnessGraph.Adj u v) :
    wellShapedNeighborsFinset witnessGraph (Real.pi / 6) witnessγ u v =
      commonNeighborsFinset witnessGraph u v := by
  ext k
  rw [mem_wellShapedNeighborsFinset, mem_commonNeighborsFinset]
  refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  have hang := witness_angle_pi6 u v huv k ((mem_commonNeighborsFinset witnessGraph u v k).mpr ⟨h1,
    h2⟩)
  exact ⟨h1, h2, hang.1, hang.2⟩

/-- **Joint non-vacuity witness for Truncated AAB (`exact_location_recovery_truncated_aab`)**:
verifies that all hypotheses of `exact_location_recovery_truncated_aab` hold jointly on the
tripartite $K_{5000,5000,5000}$ camera network with `α = π / 6`, `β₀ = 2500`, `r = 3 / 2`. -/
theorem exact_location_recovery_truncated_aab_nonvacuity_witness :
    ∃ (G : SimpleGraph (Fin 3 × Fin 5000)) (_ : DecidableRel G.Adj)
      (Eg Eb : Finset (Sym2 (Fin 3 × Fin 5000)))
      (tStar : Fin 3 × Fin 5000 → EuclideanSpace ℝ (Fin 3))
      (γ : Fin 3 × Fin 5000 → Fin 3 × Fin 5000 → EuclideanSpace ℝ (Fin 3))
      (hγ_symm : ∀ u v, γ v u = -γ u v)
      (α β₀ r : ℝ),
      Disjoint Eg Eb ∧ Eg ∪ Eb = G.edgeFinset ∧
      (∀ u v, G.Adj u v → tStar u ≠ tStar v) ∧
      (∀ u v, G.Adj u v → ‖γ u v‖ = 1) ∧
      (∀ u v, s(u, v) ∈ Eg → γ u v = groundTruthDir tStar u v) ∧
      (∀ u v, s(u, v) ∈ Eb → γ u v ≠ groundTruthDir tStar u v) ∧
      0 < α ∧
      (∀ u v, G.Adj u v → (wellShapedNeighborsFinset G α γ u v).Nonempty) ∧
      0 < truncatedMaxBadNeighborRatio G Eg α γ ∧
      0 < truncatedMinCleanWedgeRatio G Eg Eb α tStar γ hγ_symm ∧
      truncatedMaxBadNeighborRatio G Eg α γ <
        recoveryThreshold (stabilityConst α)
          (truncatedMinCleanWedgeRatio G Eg Eb α tStar γ hγ_symm) ∧
      0 < β₀ ∧ β₀ ≤ 1 / (2 * truncatedMaxBadNeighborRatio G Eg α γ) ∧
      1 < r ∧
      r < truncatedMinCleanWedgeRatio G Eg Eb α tStar γ hγ_symm *
          (1 - truncatedMaxBadNeighborRatio G Eg α γ) ^ 2 /
        (2 * Real.exp 1 * stabilityConst α * truncatedMaxBadNeighborRatio G Eg α γ) := by
  have hC_pos := stabilityConst_pos (by positivity : (0 : ℝ) < Real.pi / 6)
    (by linarith only [Real.pi_pos])
  have hC_le := stabilityConst_pi_div_six_le
  have hmu_ge := witness_mu_ge
  have hlam_pos := witness_B_witness_pos
  have hlam_le := witness_lam_le
  have hC_ne : ∀ u v, witnessGraph.Adj u v →
      (wellShapedNeighborsFinset witnessGraph (Real.pi / 6) witnessγ u v).Nonempty := by
    intro u v huv
    rw [witness_wellShaped_eq_common u v huv]
    exact witness_N_ne u v huv
  have hgood_eq : ∀ u v, witnessGraph.Adj u v →
      truncatedGoodNeighborsFinset witnessGraph witnessEg (Real.pi / 6) witnessγ u v =
        goodCommonNeighborsFinset witnessGraph witnessEg u v := by
    intro u v huv
    ext k
    rw [mem_truncatedGoodNeighborsFinset, mem_goodCommonNeighborsFinset,
      witness_wellShaped_eq_common u v huv, mem_commonNeighborsFinset, and_assoc]
  have hbad_eq : ∀ u v, witnessGraph.Adj u v →
      truncatedBadNeighborsFinset witnessGraph witnessEg (Real.pi / 6) witnessγ u v =
        badCommonNeighborsFinset witnessGraph witnessEg u v := by
    intro u v huv
    ext k
    simp only [mem_truncatedBadNeighborsFinset, mem_badCommonNeighborsFinset,
      witness_wellShaped_eq_common u v huv, mem_commonNeighborsFinset, and_assoc]
  have hlam_pos :
      0 < truncatedMaxBadNeighborRatio witnessGraph witnessEg (Real.pi / 6) witnessγ := by
    let w0 : witnessV := (2, 0)
    have h0w : witnessGraph.Adj witnessU0 w0 := by decide
    have hmem : witnessV0 ∈
        truncatedBadNeighborsFinset witnessGraph witnessEg (Real.pi / 6) witnessγ witnessU0 w0 := by
      rw [hbad_eq witnessU0 w0 h0w, mem_badCommonNeighborsFinset]
      refine ⟨by decide, by decide, fun ⟨hbad, _⟩ ↦ ?_⟩
      rw [witnessEg, Finset.mem_sdiff, witnessEb, Finset.mem_singleton] at hbad
      exact hbad.2 rfl
    have hpos_card : (0 : ℝ) <
        (truncatedBadNeighborsFinset witnessGraph witnessEg (Real.pi / 6) witnessγ
          witnessU0 w0).card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨witnessV0, hmem⟩)
    have hN_pos : (0 : ℝ) <
        (wellShapedNeighborsFinset witnessGraph (Real.pi / 6) witnessγ witnessU0 w0).card :=
      Nat.cast_pos.mpr (hC_ne witnessU0 w0 h0w).card_pos
    exact lt_of_lt_of_le (div_pos hpos_card hN_pos)
      (card_truncatedBad_div_le_truncatedMaxBadNeighborRatio witnessGraph witnessEg
        (Real.pi / 6) witnessγ h0w)
  have hlam_le :
      truncatedMaxBadNeighborRatio witnessGraph witnessEg (Real.pi / 6) witnessγ ≤ 1 / 5000 := by
    refine truncatedMaxBadNeighborRatio_le_of_forall witnessGraph witnessEg (Real.pi / 6) witnessγ
      ⟨witnessEBad, witness_eBad_mem⟩ fun u v huv ↦ ?_
    rw [hbad_eq u v huv, witness_wellShaped_eq_common u v huv,
      show ((commonNeighborsFinset witnessGraph u v).card : ℝ) = 5000 from
        by exact_mod_cast witness_N_card u v huv]
    exact div_le_div_of_nonneg_right (by exact_mod_cast witness_B_card_le u v huv) (by norm_num)
  have hmu_ge : 1 / 10 ≤
      truncatedMinCleanWedgeRatio witnessGraph witnessEg witnessEb (Real.pi / 6) witnessTStar
        witnessγ witness_γ_symm := by
    refine le_truncatedMinCleanWedgeRatio_of_forall witnessGraph witnessEg witnessEb
      (Real.pi / 6) witnessTStar witnessγ witness_γ_symm
      ⟨witnessEBad, Finset.mem_singleton_self _⟩ fun u v huv ↦ ?_
    rw [witnessEb, Finset.mem_singleton] at huv
    rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hgood_eq witnessU0 witnessV0 (by decide)]
      exact witness_mu_u0v0
    · rw [hgood_eq witnessV0 witnessU0 (by decide), goodCommonNeighborsFinset_symm,
        witness_γ_symm witnessU0 witnessV0, groundTruthDir_symm witnessTStar witnessU0 witnessV0,
        angularCorruption_neg_neg, Finset.sum_congr rfl fun k _ ↦
          aabEdgeInconsistency_symm witness_γ_symm witnessU0 witnessV0 k]
      exact witness_mu_u0v0
  have hmu_pos : 0 < truncatedMinCleanWedgeRatio witnessGraph witnessEg witnessEb (Real.pi / 6)
      witnessTStar witnessγ witness_γ_symm := by linarith only [hmu_ge]
  have hlam_lt : truncatedMaxBadNeighborRatio witnessGraph witnessEg (Real.pi / 6) witnessγ <
      recoveryThreshold (stabilityConst (Real.pi / 6))
        (truncatedMinCleanWedgeRatio witnessGraph witnessEg witnessEb (Real.pi / 6) witnessTStar
          witnessγ witness_γ_symm) :=
    lt_of_le_of_lt hlam_le
      (lt_trans (by norm_num) (witness_recoveryThreshold_gt hC_pos hC_le hmu_ge))
  have hβ₀_le : (2500 : ℝ) ≤
      1 / (2 * truncatedMaxBadNeighborRatio witnessGraph witnessEg (Real.pi / 6) witnessγ) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) hlam_pos)]; linarith only [hlam_le]
  have hr_lt : (3 / 2 : ℝ) <
      truncatedMinCleanWedgeRatio witnessGraph witnessEg witnessEb (Real.pi / 6) witnessTStar
          witnessγ witness_γ_symm *
        (1 - truncatedMaxBadNeighborRatio witnessGraph witnessEg (Real.pi / 6) witnessγ) ^ 2 /
      (2 * Real.exp 1 * stabilityConst (Real.pi / 6) *
        truncatedMaxBadNeighborRatio witnessGraph witnessEg (Real.pi / 6) witnessγ) := by
    set lam := truncatedMaxBadNeighborRatio witnessGraph witnessEg (Real.pi / 6) witnessγ
    set mu := truncatedMinCleanWedgeRatio witnessGraph witnessEg witnessEb (Real.pi / 6)
      witnessTStar witnessγ witness_γ_symm
    set C := stabilityConst (Real.pi / 6)
    have hden_pos : 0 < 2 * Real.exp 1 * C * lam := by positivity
    have h1 : 2 * Real.exp 1 * C ≤ 120 := by
      nlinarith [Real.exp_one_lt_three, Real.exp_pos 1, hC_le]
    have hden_ub : 2 * Real.exp 1 * C * lam ≤ 3 / 125 :=
      (mul_le_mul h1 hlam_le hlam_pos.le (by positivity)).trans (by norm_num)
    have hnum_lb : (1 / 10 : ℝ) * (4999 / 5000) ^ 2 ≤ mu * (1 - lam) ^ 2 :=
      mul_le_mul hmu_ge (by nlinarith [hlam_le]) (by positivity) (by positivity)
    rw [lt_div_iff₀ hden_pos]; nlinarith only [hden_ub, hnum_lb, hden_pos]
  exact ⟨witnessGraph, instDecidableRelWitnessGraph, witnessEg, witnessEb, witnessTStar,
    witnessγ, witness_γ_symm, Real.pi / 6, 2500, 3 / 2, witness_disj, witness_union,
    witness_tStar_ne, witness_γ_norm, witness_γ_good, witness_γ_bad, by positivity,
    hC_ne, hlam_pos, hmu_pos, hlam_lt, by norm_num, hβ₀_le, by norm_num, hr_lt⟩

end NonVacuityWitness

end Papers.arxiv_2511_02329
