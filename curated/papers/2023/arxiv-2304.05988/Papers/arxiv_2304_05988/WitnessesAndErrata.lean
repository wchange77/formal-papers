module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filipa Valdeira, Cláudia Soares, João
   Gomes, "Parameter-free Maximum Likelihood Localization of a Network of Moving Agents from
   Ranges, Bearings and Velocity measurements", arXiv:2304.05988v2,
   https://arxiv.org/abs/2304.05988v2, DOI: https://doi.org/10.1016/j.sigpro.2024.109471. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_05988.FistaConvergence
public import Papers.arxiv_2304_05988.ParameterEstimation

/-!
# Intended-Domain Witnesses and Genuine-Carrier Discrepancy Counterexamples

Non-degenerate 2D and 3D dynamic localization network witnesses jointly instantiating the
convergence, spectral, and parameter-estimation guarantees of `FistaConvergence` and
`ParameterEstimation`, together with genuine-carrier counterexamples for all seven source
discrepancies in Filipa Valdeira, Cláudia Soares, and João Gomes, *Parameter-free Maximum
Likelihood Localization of a Network of Moving Agents from Ranges, Bearings and Velocity
measurements* (`ML_DynRangeBearing.tex`, `arXiv:2304.05988v2`).

## Main declarations

- **2D witness**: `sampleDir2D`, `sampleNet2D`, `sampleDir2D_isOrientationOf`,
  `sampleNet2D_rangeGraph_connected`, `sampleNet2D_rangeGraph_not_complete`,
  `sampleNet2D_bearingGraph_lt_rangeGraph`, `sampleNet2D_anchorBearing_lt_anchorRange`,
  `sampleNet2D_anchorRange_nonempty`, `sampleNet2D_rangeStd_unequal`,
  `sampleNet2D_anchorConstEnergy_pos`, `sampleNet2D_distFista_convergence`.
- **3D witness**: `sampleDir3D`, `sampleNet3D`, `sampleDir3D_isOrientationOf`,
  `sampleNet3D_distFista_convergence`, `sampleTraj3D`, `sampleSpeed3D`, `sampleVelDir3D`,
  `sampleTraj3D_centralDiffVelNat_eight`, `sampleTraj3D_parameter_estimation_joint`.
- **Discrepancy counterexamples**: `erratum1Dir`, `erratum1Net`,
  `erratum1_staticAngObj_ne_literal_range_sum`, `erratum2_quadObj_lt_dynRelaxObj`,
  `erratum3_alg1_momentum_mismatch`, `erratum4_alg1_sUpdate_mismatch`,
  `erratum5_sigN_sq_mul_matA_gram_not_symm`, `erratum5_max_std_inv_lt_opNorm_sigN`,
  `erratum6_unnormalized_vel_and_lag_mismatch`,
  `erratum7_section5_bessel_divisor_mismatch`.

## Source correspondence

From `ML_DynRangeBearing.tex` (`v2`):
- Eq. `(5)` `\eqref{convex approximation}` (line 209):
  `erratum1_staticAngObj_ne_literal_range_sum`.
- Eq. `(15)` `\eqref{Final_Formulation_Z}` (lines 293, 309): `erratum2_quadObj_lt_dynRelaxObj`.
- Algorithm 1 `\eqref{alg:ALG1}` (line 639) and Appendix B Eq. `(B.1)` (line 670) vs. Eq. `(17)`
  `\eqref{eq:fista_method}` (line 323): `erratum3_alg1_momentum_mismatch`.
- Algorithm 1 (line 651) vs. Eq. `(B.9)` `\eqref{eq:up3}` (line 755):
  `erratum4_alg1_sUpdate_mismatch`.
- Appendix A Eq. `(A.2)` (lines 574–576, 590) and Section 4.1 (line 357):
  `erratum5_sigN_sq_mul_matA_gram_not_symm`, `erratum5_max_std_inv_lt_opNorm_sigN`.
- Section 5.1 (lines 400, 406) and Algorithm 2 (lines 813–820):
  `erratum6_unnormalized_vel_and_lag_mismatch`.
- Section 5.1 (lines 392, 404) vs. Algorithm 2 (lines 802, 809, 818):
  `erratum7_section5_bessel_divisor_mismatch`.
-/

public section

namespace Papers.arxiv_2304_05988

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal

/-! ### Euclidean vector helpers -/

section VectorHelpers

private def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]
private def vec3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, c]
private lemma vec2_ofLp (a b : ℝ) (i : Fin 2) : (vec2 a b).ofLp i = ![a, b] i := rfl
private lemma vec3_ofLp (a b c : ℝ) (i : Fin 3) : (vec3 a b c).ofLp i = ![a, b, c] i := rfl

private lemma vec2_inner (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪vec2 a₁ b₁, vec2 a₂ b₂⟫_ℝ = a₁ * a₂ + b₁ * b₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_two, vec2_ofLp]
  change a₂ * a₁ + b₂ * b₁ = _; ring

private lemma vec3_inner (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    ⟪vec3 a₁ b₁ c₁, vec3 a₂ b₂ c₂⟫_ℝ = a₁ * a₂ + b₁ * b₂ + c₁ * c₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_three, vec3_ofLp]
  change a₂ * a₁ + b₂ * b₁ + c₂ * c₁ = _; ring

private lemma vec2_norm_sq (a b : ℝ) : ‖vec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, vec2_inner]; ring

private lemma vec3_norm_sq (a b c : ℝ) : ‖vec3 a b c‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, vec3_inner]; ring

private lemma vec2_norm_of_sq {a b r : ℝ} (hr : 0 ≤ r) (h : a ^ 2 + b ^ 2 = r ^ 2) :
    ‖vec2 a b‖ = r := by
  rw [← Real.sqrt_sq (norm_nonneg _), vec2_norm_sq, h, Real.sqrt_sq hr]

private lemma vec3_norm_of_sq {a b c r : ℝ} (hr : 0 ≤ r) (h : a ^ 2 + b ^ 2 + c ^ 2 = r ^ 2) :
    ‖vec3 a b c‖ = r := by
  rw [← Real.sqrt_sq (norm_nonneg _), vec3_norm_sq, h, Real.sqrt_sq hr]

end VectorHelpers

/-! ### 1. Non-degenerate 2D witness (`sampleNet2D`, `sampleDir2D`) -/

section Witness2D

/-- Directed orientation of the path graph `P_3` on `Fin 3` (`0 → 1 → 2`). -/
def sampleDir2D : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)

/-- Adjacency characterization for `sampleDir2D`. -/
@[simp] theorem sampleDir2D_adj (u v : Fin 3) :
    sampleDir2D.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) := by rfl

/-- Decidability of adjacency in `sampleDir2D`. -/
scoped instance instDecidableRelSampleDir2DAdj : DecidableRel sampleDir2D.Adj :=
  fun u v ↦ decidable_of_iff ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)) (sampleDir2D_adj u v).symm

private def arc01 : Arc sampleDir2D := ⟨(0, 1), Or.inl ⟨rfl, rfl⟩⟩
private def arc12 : Arc sampleDir2D := ⟨(1, 2), Or.inr ⟨rfl, rfl⟩⟩
private lemma arc01_fst : arc01.1 = (0, 1) := rfl
private lemma arc12_fst : arc12.1 = (1, 2) := rfl

private def arcSampleDir2DEquiv : Arc sampleDir2D ≃ Fin 2 where
  toFun e := if e.1.1 = 0 then 0 else 1
  invFun i := if i = 0 then arc01 else arc12
  left_inv e := by
    rcases e with ⟨⟨u, v⟩, h⟩; rw [sampleDir2D_adj] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma sum_arc_sampleDir2D {M : Type*} [AddCommMonoid M] (f : Arc sampleDir2D → M) :
    ∑ e : Arc sampleDir2D, f e = f arc01 + f arc12 := by
  rw [← arcSampleDir2DEquiv.symm.sum_comp f, Fin.sum_univ_two]; rfl

/-- Concrete non-degenerate 2D dynamic localization network on `P_3` (`Fin 3`), 2 anchors (`Fin 2`),
and `T = 3` instants: `0~1` carries range+bearing while `1~2` is range-only; node `0` has anchor
ranges `{0, 1}` and anchor bearings `{0}`; range stds are `1` on `0~1` and `2` on `1~2`. -/
noncomputable def sampleNet2D : DynLocNetwork (Fin 3) (Fin 2) 2 3 where
  rangeGraph := SimpleGraph.pathGraph 3
  bearingGraph := SimpleGraph.fromRel (fun u v : Fin 3 ↦ u = 0 ∧ v = 1)
  bearing_le_range := fun u v h ↦ by
    rw [SimpleGraph.fromRel_adj] at h; rw [SimpleGraph.pathGraph_adj]
    fin_cases u <;> fin_cases v <;> simp_all
  anchorRange := fun i ↦ if i = 0 then Finset.univ else ∅
  anchorBearing := fun i ↦ if i = 0 then {0} else ∅
  anchorBearing_subset := fun i k hk ↦ by fin_cases i <;> simp_all
  anchorPos := fun _ k ↦ if k = 0 then vec2 1 0 else vec2 0 2
  distMeas := fun _ _ _ ↦ 1
  distMeas_symm := fun _ _ _ ↦ rfl
  distMeas_nonneg := fun _ _ _ _ ↦ zero_le_one
  distMeas_pos_of_bearing := fun _ _ _ _ ↦ zero_lt_one
  rangeStd := fun _ i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 2
  rangeStd_symm := fun _ i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  rangeStd_pos := fun _ _ _ _ ↦ by split_ifs <;> norm_num
  bearingDir := fun _ i j ↦ if i < j then vec2 1 0 else if j < i then -vec2 1 0 else 0
  bearingDir_antisymm := fun _ i j ↦ by fin_cases i <;> fin_cases j <;> simp
  bearingDir_norm := fun _ i j hadj ↦ by
    rw [SimpleGraph.fromRel_adj] at hadj
    fin_cases i <;> fin_cases j <;>
      simp_all [vec2_norm_of_sq zero_le_one (by norm_num : (1 : ℝ) ^ 2 + 0 ^ 2 = 1 ^ 2)]
  bearingConc := fun _ _ _ ↦ 1
  bearingConc_symm := fun _ _ _ ↦ rfl
  bearingConc_nonneg := fun _ _ _ _ ↦ zero_le_one
  anchorDistMeas := fun _ _ _ ↦ 1
  anchorDistMeas_nonneg := fun _ _ _ _ ↦ zero_le_one
  anchorDistMeas_pos_of_bearing := fun _ _ _ _ ↦ zero_lt_one
  anchorStd := fun _ _ _ ↦ 1
  anchorStd_pos := fun _ _ _ _ ↦ zero_lt_one
  anchorDir := fun _ _ _ ↦ vec2 0 1
  anchorDir_norm := fun _ _ _ _ ↦ vec2_norm_of_sq zero_le_one (by norm_num)
  anchorConc := fun _ _ _ ↦ 1
  anchorConc_nonneg := fun _ _ _ _ ↦ zero_le_one
  deltaT := 1
  deltaT_pos := zero_lt_one
  velSpeed := fun _ _ ↦ 10
  velDir := fun _ _ ↦ vec2 1 0
  velStd := fun _ _ ↦ 3
  velConc := fun _ _ ↦ 1
  velSpeed_nonneg := fun _ _ ↦ by norm_num
  velConc_nonneg := fun _ _ ↦ zero_le_one
  velSpeed_pos_of_conc := fun _ _ _ ↦ by norm_num
  velDir_norm := fun _ _ _ ↦ vec2_norm_of_sq zero_le_one (by norm_num)
  velStd_pos := fun _ _ ↦ by norm_num

section SampleNet2DAPI

/-- Range graph adjacency for `sampleNet2D`. -/
@[simp] theorem sampleNet2D_rangeGraph_adj (u v : Fin 3) :
    sampleNet2D.rangeGraph.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by
  have h : sampleNet2D.rangeGraph = SimpleGraph.pathGraph 3 := by rfl
  rw [h, SimpleGraph.pathGraph_adj]; fin_cases u <;> fin_cases v <;> decide

/-- Decidability of range graph adjacency in `sampleNet2D`. -/
scoped instance instDecidableRelSampleNet2DRangeAdj :
    DecidableRel sampleNet2D.rangeGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (sampleNet2D_rangeGraph_adj u v).symm

/-- Bearing graph adjacency for `sampleNet2D`. -/
@[simp] theorem sampleNet2D_bearingGraph_adj (u v : Fin 3) :
    sampleNet2D.bearingGraph.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
  have h : sampleNet2D.bearingGraph =
      SimpleGraph.fromRel (fun a b : Fin 3 ↦ a = 0 ∧ b = 1) := by rfl
  rw [h, SimpleGraph.fromRel_adj]; fin_cases u <;> fin_cases v <;> decide

/-- Decidability of bearing graph adjacency in `sampleNet2D`. -/
scoped instance instDecidableRelSampleNet2DBearingAdj :
    DecidableRel sampleNet2D.bearingGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (sampleNet2D_bearingGraph_adj u v).symm

/-- Anchor range neighborhoods of `sampleNet2D`. -/
@[simp] theorem sampleNet2D_anchorRange (i : Fin 3) :
    sampleNet2D.anchorRange i = if i = 0 then Finset.univ else ∅ := by rfl
/-- Anchor bearing neighborhoods of `sampleNet2D`. -/
@[simp] theorem sampleNet2D_anchorBearing (i : Fin 3) :
    sampleNet2D.anchorBearing i = if i = 0 then {0} else ∅ := by rfl
/-- Anchor positions of `sampleNet2D`. -/
@[simp] theorem sampleNet2D_anchorPos (τ : Fin 3) (k : Fin 2) :
    sampleNet2D.anchorPos τ k =
      if k = 0 then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![0, 2] := by rfl
/-- Range measurements of `sampleNet2D`. -/
@[simp] theorem sampleNet2D_distMeas (τ : Fin 3) (i j : Fin 3) :
    sampleNet2D.distMeas τ i j = 1 := by rfl
/-- Range noise stds of `sampleNet2D`. -/
@[simp] theorem sampleNet2D_rangeStd (τ : Fin 3) (i j : Fin 3) :
    sampleNet2D.rangeStd τ i j = if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 2 := by rfl
/-- Bearing unit vectors of `sampleNet2D`. -/
@[simp] theorem sampleNet2D_bearingDir (τ : Fin 3) (i j : Fin 3) :
    sampleNet2D.bearingDir τ i j = if i < j then WithLp.toLp 2 ![1, 0]
      else if j < i then -WithLp.toLp 2 ![1, 0] else 0 := by rfl
/-- Bearing concentration weights of `sampleNet2D`. -/
@[simp] theorem sampleNet2D_bearingConc (τ : Fin 3) (i j : Fin 3) :
    sampleNet2D.bearingConc τ i j = 1 := by rfl
/-- Anchor distance measurements of `sampleNet2D`. -/
@[simp] theorem sampleNet2D_anchorDistMeas (τ : Fin 3) (i : Fin 3) (k : Fin 2) :
    sampleNet2D.anchorDistMeas τ i k = 1 := by rfl
/-- Anchor stds of `sampleNet2D`. -/
@[simp] theorem sampleNet2D_anchorStd (τ : Fin 3) (i : Fin 3) (k : Fin 2) :
    sampleNet2D.anchorStd τ i k = 1 := by rfl
/-- Sampling interval of `sampleNet2D`. -/
@[simp] theorem sampleNet2D_deltaT : sampleNet2D.deltaT = 1 := by rfl
/-- Speed measurements of `sampleNet2D`. -/
@[simp] theorem sampleNet2D_velSpeed (k : Fin 2) (i : Fin 3) :
    sampleNet2D.velSpeed k i = 10 := by rfl
/-- Velocity headings of `sampleNet2D`. -/
@[simp] theorem sampleNet2D_velDir (k : Fin 2) (i : Fin 3) :
    sampleNet2D.velDir k i = WithLp.toLp 2 ![1, 0] := by rfl
/-- Velocity noise stds of `sampleNet2D`. -/
@[simp] theorem sampleNet2D_velStd (k : Fin 2) (i : Fin 3) :
    sampleNet2D.velStd k i = 3 := by rfl
/-- Velocity concentration weights of `sampleNet2D`. -/
@[simp] theorem sampleNet2D_velConc (k : Fin 2) (i : Fin 3) :
    sampleNet2D.velConc k i = 1 := by rfl

end SampleNet2DAPI

private def anc2D0 : AnchorPair sampleNet2D.anchorRange := ⟨0, ⟨0, by simp⟩⟩
private def anc2D1 : AnchorPair sampleNet2D.anchorRange := ⟨0, ⟨1, by simp⟩⟩

private def ancPair2DEquiv : AnchorPair sampleNet2D.anchorRange ≃ Fin 2 where
  toFun ik := ik.2.1
  invFun k := if k = 0 then anc2D0 else anc2D1
  left_inv ik := by
    rcases ik with ⟨i, ⟨k, hk⟩⟩
    have hi : i = 0 := by by_contra h; simp [h] at hk
    subst hi; fin_cases k <;> rfl
  right_inv k := by fin_cases k <;> rfl

private lemma sum_ancPair2D {M : Type*} [AddCommMonoid M]
    (f : AnchorPair sampleNet2D.anchorRange → M) :
    ∑ ik : AnchorPair sampleNet2D.anchorRange, f ik = f anc2D0 + f anc2D1 := by
  rw [← ancPair2DEquiv.symm.sum_comp f, Fin.sum_univ_two]; rfl

private lemma sum_anc0_2D {M : Type*} [AddCommMonoid M]
    (f : {k : Fin 2 // k ∈ sampleNet2D.anchorRange 0} → M) :
    ∑ k, f k = f ⟨0, by simp⟩ + f ⟨1, by simp⟩ := by
  let e : {k : Fin 2 // k ∈ sampleNet2D.anchorRange 0} ≃ Fin 2 :=
    ⟨fun k ↦ k.1, fun k ↦ ⟨k, by simp⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  rw [← e.symm.sum_comp f, Fin.sum_univ_two]; rfl

private lemma sum_anc_empty_2D {M : Type*} [AddCommMonoid M] {i : Fin 3} (hi : i ≠ 0)
    (f : {k : Fin 2 // k ∈ sampleNet2D.anchorRange i} → M) : ∑ k, f k = 0 :=
  Finset.sum_eq_zero fun ⟨_, hk⟩ _ ↦ by simp [hi] at hk

/-- `sampleDir2D` is an orientation of `sampleNet2D.rangeGraph`. -/
theorem sampleDir2D_isOrientationOf : sampleDir2D.IsOrientationOf sampleNet2D.rangeGraph := by
  rw [Digraph.isOrientationOf_iff, Digraph.isOriented_iff]
  refine ⟨fun u v huv hvu ↦ ?_, ?_⟩
  · rw [sampleDir2D_adj] at huv hvu
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hvu with ⟨h0, h1⟩ | ⟨h1, h2⟩ <;> omega
  · ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, sampleDir2D_adj,
      sampleNet2D_rangeGraph_adj]
    fin_cases u <;> fin_cases v <;> decide

/-- `sampleNet2D.rangeGraph` (`P_3`) is connected. -/
theorem sampleNet2D_rangeGraph_connected : sampleNet2D.rangeGraph.Connected := by
  rw [SimpleGraph.connected_iff]; refine ⟨fun u v ↦ ?_, ⟨0⟩⟩
  have h01 : sampleNet2D.rangeGraph.Adj 0 1 := by simp
  have h12 : sampleNet2D.rangeGraph.Adj 1 2 := by simp
  fin_cases u <;> fin_cases v <;>
    first | exact SimpleGraph.Reachable.refl _ | exact h01.reachable | exact h12.reachable |
      exact h01.symm.reachable | exact h12.symm.reachable |
      exact h01.reachable.trans h12.reachable | exact h12.symm.reachable.trans h01.symm.reachable

/-- `sampleNet2D.rangeGraph` is not complete (`0 ≁ 2`). -/
theorem sampleNet2D_rangeGraph_not_complete :
    ¬ sampleNet2D.rangeGraph.Adj 0 2 ∧ sampleNet2D.rangeGraph ≠ ⊤ := by
  refine ⟨by simp, fun h ↦ ?_⟩
  have hadj : sampleNet2D.rangeGraph.Adj 0 2 := by rw [h]; exact (by decide : (0 : Fin 3) ≠ 2)
  simp at hadj

/-- `sampleNet2D.bearingGraph < sampleNet2D.rangeGraph` strictly (`1~2` is range-only). -/
theorem sampleNet2D_bearingGraph_lt_rangeGraph :
    sampleNet2D.bearingGraph < sampleNet2D.rangeGraph := by
  refine lt_of_le_of_ne sampleNet2D.bearing_le_range fun h ↦ ?_
  have hadj : sampleNet2D.bearingGraph.Adj 1 2 := by rw [h]; simp
  simp at hadj

/-- `sampleNet2D.anchorBearing < sampleNet2D.anchorRange` strictly (`1 ∈ anchorRange 0` only). -/
theorem sampleNet2D_anchorBearing_lt_anchorRange :
    sampleNet2D.anchorBearing 0 ⊂ sampleNet2D.anchorRange 0 ∧
      sampleNet2D.anchorBearing < sampleNet2D.anchorRange := by
  have hss : sampleNet2D.anchorBearing 0 ⊂ sampleNet2D.anchorRange 0 := by
    rw [Finset.ssubset_iff]; exact ⟨1, by simp, fun k hk ↦ by simp at hk ⊢⟩
  refine ⟨hss, lt_of_le_of_ne sampleNet2D.anchorBearing_subset fun h ↦ hss.ne (congrFun h 0)⟩

/-- Node `0` of `sampleNet2D` has a nonempty anchor neighborhood. -/
theorem sampleNet2D_anchorRange_nonempty : ∃ i₀ : Fin 3, (sampleNet2D.anchorRange i₀).Nonempty :=
  ⟨0, ⟨0, by simp⟩⟩

/-- Unequal positive node-node range standard deviations on `sampleNet2D`. -/
theorem sampleNet2D_rangeStd_unequal :
    sampleNet2D.rangeStd 0 0 1 = 1 ∧ sampleNet2D.rangeStd 0 1 2 = 2 := by simp

/-- Exact positive anchor constant energy `anchorConstEnergy sampleNet2D = 15 / 2 > 0`. -/
theorem sampleNet2D_anchorConstEnergy_pos :
    anchorConstEnergy sampleNet2D = 15 / 2 ∧ 0 < anchorConstEnergy sampleNet2D := by
  have heq : anchorConstEnergy sampleNet2D = 15 / 2 := by
    rw [anchorConstEnergy_def]; simp_rw [sum_ancPair2D, Fin.sum_univ_three]
    simp only [sampleNet2D_anchorPos, sampleNet2D_anchorStd, anc2D0, anc2D1, ↓reduceIte,
      Fin.one_eq_zero_iff]
    change (1 / 2 : ℝ) * ((‖vec2 1 0‖ ^ 2 / 1 ^ 2 + ‖vec2 0 2‖ ^ 2 / 1 ^ 2) +
      (‖vec2 1 0‖ ^ 2 / 1 ^ 2 + ‖vec2 0 2‖ ^ 2 / 1 ^ 2) +
      (‖vec2 1 0‖ ^ 2 / 1 ^ 2 + ‖vec2 0 2‖ ^ 2 / 1 ^ 2)) = 15 / 2
    rw [vec2_norm_of_sq (r := 1) zero_le_one (by norm_num),
      vec2_norm_of_sq (r := 2) (by norm_num) (by norm_num)]
    norm_num
  exact ⟨heq, by rw [heq]; norm_num⟩

private lemma sampleNet2D_degree_le (v : Fin 3) : sampleNet2D.rangeGraph.degree v ≤ 2 := by
  fin_cases v
  · have hn : sampleNet2D.rangeGraph.neighborFinset 0 = {1} := by
      ext j; rw [SimpleGraph.mem_neighborFinset, sampleNet2D_rangeGraph_adj]; fin_cases j <;> decide
    simp [SimpleGraph.degree, hn]
  · have hn : sampleNet2D.rangeGraph.neighborFinset 1 = {0, 2} := by
      ext j; rw [SimpleGraph.mem_neighborFinset, sampleNet2D_rangeGraph_adj]; fin_cases j <;> decide
    simp [SimpleGraph.degree, hn]
  · have hn : sampleNet2D.rangeGraph.neighborFinset 2 = {1} := by
      ext j; rw [SimpleGraph.mem_neighborFinset, sampleNet2D_rangeGraph_adj]; fin_cases j <;> decide
    simp [SimpleGraph.degree, hn]

private lemma sampleNet2D_maxDegree : sampleNet2D.rangeGraph.maxDegree = 2 := by
  refine le_antisymm
    (SimpleGraph.maxDegree_le_of_forall_degree_le _ 2 sampleNet2D_degree_le) ?_
  have hn : sampleNet2D.rangeGraph.neighborFinset 1 = {0, 2} := by
    ext j; rw [SimpleGraph.mem_neighborFinset, sampleNet2D_rangeGraph_adj]; fin_cases j <;> decide
  have hdeg1 : sampleNet2D.rangeGraph.degree 1 = 2 := by simp [SimpleGraph.degree, hn]
  have hle := sampleNet2D.rangeGraph.degree_le_maxDegree 1; omega

private lemma sampleNet2D_maxAnchorDegree : maxAnchorDegree sampleNet2D.anchorRange = 2 := by
  refine le_antisymm (by
      rw [maxAnchorDegree_def]; exact Finset.sup_le fun i _ ↦ by fin_cases i <;> simp) ?_
  have h0 : (sampleNet2D.anchorRange 0).card = 2 := by simp
  have hle := card_anchorRange_le_maxAnchorDegree sampleNet2D.anchorRange 0; omega

private lemma sampleNet2D_minRangeStd : minRangeStd sampleNet2D sampleDir2D = 1 := by
  refine le_antisymm (by simpa [arc01_fst] using minRangeStd_le sampleNet2D sampleDir2D 0 arc01) ?_
  let _ : Nonempty (Fin 3 × Arc sampleDir2D) := ⟨(0, arc01)⟩
  rw [minRangeStd_eq_inf', Finset.le_inf'_iff]
  intro q _; simp only [sampleNet2D_rangeStd]; split_ifs <;> norm_num

private lemma sampleNet2D_minAnchorStd : minAnchorStd sampleNet2D = 1 := by
  refine le_antisymm (by simpa [anc2D0] using minAnchorStd_le sampleNet2D 0 anc2D0) ?_
  let _ : Nonempty (Fin 3 × AnchorPair sampleNet2D.anchorRange) := ⟨(0, anc2D0)⟩
  rw [minAnchorStd_eq_inf', Finset.le_inf'_iff]; intro q _; simp

private lemma sampleNet2D_minVelStd : minVelStd sampleNet2D = 3 := by
  refine le_antisymm (by simpa using minVelStd_le sampleNet2D 0 0) ?_
  let _ : Nonempty (Fin 2 × Fin 3) := ⟨(0, 0)⟩
  rw [minVelStd_eq_inf', Finset.le_inf'_iff]; intro q _; simp

/-- Joint intended-domain instantiation of `dynRelaxObj_distFista_convergence_networkBounds` and
`dynRelaxObj_distFista_convergence` on `sampleNet2D` (`L = 77 / 9 > 0`, `zStar ≠ 0`). -/
theorem sampleNet2D_distFista_convergence :
    let L := lipschitzUpperBound (minRangeStd sampleNet2D sampleDir2D)
      (minAnchorStd sampleNet2D) (minVelStd sampleNet2D)
      sampleNet2D.rangeGraph.maxDegree (maxAnchorDegree sampleNet2D.anchorRange) 3
    L = 77 / 9 ∧ 0 < L ∧ L = lipschitzUpperBound 1 1 3 2 2 3 ∧
      ∃ zStar ∈ dynConstraintSet sampleNet2D sampleDir2D, zStar ≠ 0 ∧
        IsMinOn (quadObj sampleNet2D sampleDir2D) (dynConstraintSet sampleNet2D sampleDir2D) zStar ∧
        sInf {r : ℝ | ∃ x y w s, IsDynFeasible sampleNet2D sampleDir2D y w s ∧
            dynRelaxObj sampleNet2D sampleDir2D x y w s = r} =
          quadObj sampleNet2D sampleDir2D zStar + anchorConstEnergy sampleNet2D ∧
        ∀ m : ℕ,
          distFistaX sampleNet2D sampleDir2D L 0 (m + 1) ∈
            dynConstraintSet sampleNet2D sampleDir2D ∧
          dynRelaxObj sampleNet2D sampleDir2D
              (zX (distFistaX sampleNet2D sampleDir2D L 0 (m + 1)))
              (zY (distFistaX sampleNet2D sampleDir2D L 0 (m + 1)))
              (zW (distFistaX sampleNet2D sampleDir2D L 0 (m + 1)))
              (zS (distFistaX sampleNet2D sampleDir2D L 0 (m + 1))) -
              sInf {r : ℝ | ∃ x y w s, IsDynFeasible sampleNet2D sampleDir2D y w s ∧
                dynRelaxObj sampleNet2D sampleDir2D x y w s = r} ≤
            2 * L * ‖(0 : ZVec (Fin 3) sampleNet2D.anchorRange sampleDir2D 2 3) - zStar‖ ^ 2 /
              ((m : ℝ) + 2) ^ 2 := by
  have hLval : lipschitzUpperBound (minRangeStd sampleNet2D sampleDir2D)
      (minAnchorStd sampleNet2D) (minVelStd sampleNet2D)
      sampleNet2D.rangeGraph.maxDegree (maxAnchorDegree sampleNet2D.anchorRange) 3 =
      lipschitzUpperBound 1 1 3 2 2 3 := by
    rw [sampleNet2D_minRangeStd, sampleNet2D_minAnchorStd, sampleNet2D_minVelStd,
      sampleNet2D_maxDegree, sampleNet2D_maxAnchorDegree]
  have hLnum : lipschitzUpperBound 1 1 3 2 2 3 = 77 / 9 := by
    rw [lipschitzUpperBound_def, velMaxDegree_of_two_lt (by decide : 2 < 3)]; norm_num
  have hreach : ∀ i : Fin 3, ∃ i₀ : Fin 3,
      sampleNet2D.rangeGraph.Reachable i i₀ ∧ (sampleNet2D.anchorRange i₀).Nonempty := fun i ↦
    ⟨0, sampleNet2D_rangeGraph_connected.preconnected i 0, ⟨0, by simp⟩⟩
  obtain ⟨zStar, hzStar, hmin, hinf, hiter⟩ :=
    dynRelaxObj_distFista_convergence_networkBounds sampleNet2D sampleDir2D_isOrientationOf hreach 0
  let zTest : ZVec (Fin 3) sampleNet2D.anchorRange sampleDir2D 2 3 :=
    mkZ sampleDir2D 0 (fun τ e ↦ if τ = 0 ∧ e = arc01 then (1 / 2 : ℝ) • vec2 1 0 else 0) 0 0
  have hzTest_mem : zTest ∈ dynConstraintSet sampleNet2D sampleDir2D := by
    rw [mem_dynConstraintSet_iff, isDynFeasible_iff]
    refine ⟨fun τ e ↦ ?_, fun _ _ ↦ by simp [zTest], fun _ _ ↦ by simp [zTest]⟩
    dsimp [zTest]; rw [zY_mkZ]
    split_ifs
    · rw [norm_smul, Real.norm_of_nonneg (by norm_num),
        vec2_norm_of_sq zero_le_one (by norm_num)]; norm_num
    · simp
  have hquad_test : quadObj sampleNet2D sampleDir2D zTest < 0 := by
    rw [quadObj_def, dotProduct_matM_mulVec, vecB_def, inner_add_left]
    have harc_ne : arc12 ≠ arc01 := fun h ↦ absurd (congrArg (·.1.1) h) one_ne_zero
    have h2ne0 : (2 : Fin 3) ≠ 0 := by decide
    have hM : (∑ τ : Fin 3, ∑ e : Arc sampleDir2D,
          ‖zX zTest τ e.1.1 - zX zTest τ e.1.2 - zY zTest τ e‖ ^ 2 /
            sampleNet2D.rangeStd τ e.1.1 e.1.2 ^ 2) +
        (∑ τ : Fin 3, ∑ ik : AnchorPair sampleNet2D.anchorRange,
          ‖zX zTest τ ik.1 - zW zTest τ ik‖ ^ 2 / sampleNet2D.anchorStd τ ik.1 ik.2.1 ^ 2) +
        (∑ k : Fin 2, ∑ i : Fin 3,
          ‖zX zTest (stepCurr k) i - zX zTest (stepPrev k) i - zS zTest k i‖ ^ 2 /
            sampleNet2D.velStd k i ^ 2) = 1 / 4 := by
      simp_rw [sum_arc_sampleDir2D, sum_ancPair2D, Fin.sum_univ_three, Fin.sum_univ_two]
      simp only [zTest, zX_mkZ, zY_mkZ, zW_mkZ, zS_mkZ, Pi.zero_apply, zero_sub, sub_self,
        norm_zero, zero_pow two_ne_zero, zero_div, add_zero, norm_neg,
        sampleNet2D_rangeStd, arc01_fst, arc12_fst, and_self, true_or, ↓reduceIte,
        false_and, one_ne_zero, h2ne0, harc_ne, and_false, and_true, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      change (1 / 2 * ‖vec2 1 0‖) ^ 2 / 1 ^ 2 = 1 / 4
      rw [vec2_norm_of_sq (r := 1) zero_le_one (by norm_num)]; norm_num
    have hb1 : ⟪vecB1 sampleNet2D sampleDir2D, zTest⟫_ℝ = 0 := by
      rw [vecB1_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp,
        dotProduct_comm, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
      simp only [dotProduct, Fintype.sum_prod_type, sigA_mulVec_apply, blkB2_mulVec_mkZ,
        Pi.zero_apply, sub_self, WithLp.ofLp_zero, mul_zero, Finset.sum_const_zero]
    have hb2 : ⟪vecB2 sampleNet2D sampleDir2D, zTest⟫_ℝ = 1 / 2 := by
      rw [vecB2_def]; dsimp [zTest]; rw [inner_mkZ]
      simp only [Pi.zero_apply, inner_zero_right, Finset.sum_const_zero, zero_add, add_zero]
      simp_rw [sum_arc_sampleDir2D, Fin.sum_univ_three]
      simp only [vecU_def, sampleNet2D_bearingGraph_adj, arc01_fst, arc12_fst, true_or,
        false_or, ↓reduceIte, sampleNet2D_bearingConc, sampleNet2D_distMeas,
        sampleNet2D_bearingDir, Fin.zero_lt_one, inv_one, mul_one, one_smul,
        real_inner_smul_right, and_self, one_ne_zero, h2ne0, harc_ne, false_and, and_false,
        inner_zero_right, add_zero]
      change 1 / 2 * ⟪vec2 1 0, vec2 1 0⟫_ℝ = 1 / 2; rw [vec2_inner]; norm_num
    rw [hM, hb1, hb2]; norm_num
  have hzStar_ne : zStar ≠ 0 := fun hz0 ↦ by
    have h0 : quadObj sampleNet2D sampleDir2D zStar = 0 := by rw [hz0, quadObj_def]; simp
    linarith [isMinOn_iff.mp hmin zTest hzTest_mem]
  exact ⟨hLval.trans hLnum, by rw [hLval, hLnum]; norm_num, hLval, zStar, hzStar, hzStar_ne,
    hmin, hinf, fun m ↦ ⟨(hiter m).1, (hiter m).2.2.2⟩⟩

end Witness2D

/-! ### 2. Non-degenerate 3D network & quadratic trajectory witness -/

section Witness3D

/-- Orientation of `P_2` on `Fin 2` (`0 → 1`). -/
def sampleDir3D : Digraph (Fin 2) where Adj u v := u = 0 ∧ v = 1

/-- Adjacency characterization for `sampleDir3D`. -/
@[simp] theorem sampleDir3D_adj (u v : Fin 2) :
    sampleDir3D.Adj u v ↔ u = 0 ∧ v = 1 := by rfl

/-- Decidability of adjacency in `sampleDir3D`. -/
scoped instance instDecidableRelSampleDir3DAdj : DecidableRel sampleDir3D.Adj :=
  fun u v ↦ decidable_of_iff (u = 0 ∧ v = 1) (sampleDir3D_adj u v).symm

/-- Non-degenerate 3D dynamic localization network (`V = Fin 2`, `K = Fin 3`, `p = 3`, `T = 4`). -/
noncomputable def sampleNet3D : DynLocNetwork (Fin 2) (Fin 3) 3 4 where
  rangeGraph := SimpleGraph.pathGraph 2
  bearingGraph := SimpleGraph.pathGraph 2
  bearing_le_range := le_rfl
  anchorRange := fun i ↦ if i = 0 then Finset.univ else {2}
  anchorBearing := fun i ↦ if i = 0 then {0, 1} else ∅
  anchorBearing_subset := fun i k hk ↦ by fin_cases i <;> simp_all
  anchorPos := fun _ k ↦ if k = 0 then vec3 1 0 0 else if k = 1 then vec3 0 1 0 else vec3 0 0 1
  distMeas := fun _ _ _ ↦ 1
  distMeas_symm := fun _ _ _ ↦ rfl
  distMeas_nonneg := fun _ _ _ _ ↦ zero_le_one
  distMeas_pos_of_bearing := fun _ _ _ _ ↦ zero_lt_one
  rangeStd := fun _ _ _ ↦ 2
  rangeStd_symm := fun _ _ _ ↦ rfl
  rangeStd_pos := fun _ _ _ _ ↦ by norm_num
  bearingDir := fun _ i j ↦ if i < j then vec3 1 0 0 else if j < i then -vec3 1 0 0 else 0
  bearingDir_antisymm := fun _ i j ↦ by fin_cases i <;> fin_cases j <;> simp
  bearingDir_norm := fun _ i j hadj ↦ by
    rw [SimpleGraph.pathGraph_adj] at hadj
    fin_cases i <;> fin_cases j <;>
      simp_all [vec3_norm_of_sq zero_le_one (by norm_num : (1 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 = 1 ^ 2)]
  bearingConc := fun _ _ _ ↦ 1
  bearingConc_symm := fun _ _ _ ↦ rfl
  bearingConc_nonneg := fun _ _ _ _ ↦ zero_le_one
  anchorDistMeas := fun _ _ _ ↦ 1
  anchorDistMeas_nonneg := fun _ _ _ _ ↦ zero_le_one
  anchorDistMeas_pos_of_bearing := fun _ _ _ _ ↦ zero_lt_one
  anchorStd := fun _ _ _ ↦ 1
  anchorStd_pos := fun _ _ _ _ ↦ zero_lt_one
  anchorDir := fun _ _ k ↦ if k = 0 then vec3 1 0 0 else if k = 1 then vec3 0 1 0 else vec3 0 0 1
  anchorDir_norm := fun _ _ k _ ↦ by
    split_ifs <;> exact vec3_norm_of_sq (r := 1) zero_le_one (by norm_num)
  anchorConc := fun _ _ _ ↦ 1
  anchorConc_nonneg := fun _ _ _ _ ↦ zero_le_one
  deltaT := 1
  deltaT_pos := zero_lt_one
  velSpeed := fun _ _ ↦ 2
  velDir := fun _ _ ↦ vec3 0 0 1
  velStd := fun _ _ ↦ 1
  velConc := fun _ _ ↦ 1
  velSpeed_nonneg := fun _ _ ↦ by norm_num
  velConc_nonneg := fun _ _ ↦ zero_le_one
  velSpeed_pos_of_conc := fun _ _ _ ↦ by norm_num
  velDir_norm := fun _ _ _ ↦ vec3_norm_of_sq zero_le_one (by norm_num)
  velStd_pos := fun _ _ ↦ zero_lt_one

/-- Range graph adjacency for `sampleNet3D`. -/
@[simp] theorem sampleNet3D_rangeGraph_adj (u v : Fin 2) :
    sampleNet3D.rangeGraph.Adj u v ↔ u ≠ v := by
  have h : sampleNet3D.rangeGraph = SimpleGraph.pathGraph 2 := by rfl
  rw [h, SimpleGraph.pathGraph_adj]; fin_cases u <;> fin_cases v <;> decide

/-- Decidability of range graph adjacency in `sampleNet3D`. -/
scoped instance instDecidableRelSampleNet3DRangeAdj :
    DecidableRel sampleNet3D.rangeGraph.Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v) (sampleNet3D_rangeGraph_adj u v).symm

/-- Anchor range neighborhoods of `sampleNet3D`. -/
@[simp] theorem sampleNet3D_anchorRange (i : Fin 2) :
    sampleNet3D.anchorRange i = if i = 0 then Finset.univ else {2} := by rfl
/-- Range stds of `sampleNet3D`. -/
@[simp] theorem sampleNet3D_rangeStd (τ : Fin 4) (i j : Fin 2) :
    sampleNet3D.rangeStd τ i j = 2 := by rfl
/-- Anchor stds of `sampleNet3D`. -/
@[simp] theorem sampleNet3D_anchorStd (τ : Fin 4) (i : Fin 2) (k : Fin 3) :
    sampleNet3D.anchorStd τ i k = 1 := by rfl
/-- Velocity stds of `sampleNet3D`. -/
@[simp] theorem sampleNet3D_velStd (k : Fin 3) (i : Fin 2) :
    sampleNet3D.velStd k i = 1 := by rfl

/-- `sampleDir3D` is an orientation of `sampleNet3D.rangeGraph`. -/
theorem sampleDir3D_isOrientationOf : sampleDir3D.IsOrientationOf sampleNet3D.rangeGraph := by
  rw [Digraph.isOrientationOf_iff, Digraph.isOriented_iff]
  refine ⟨fun u v huv hvu ↦ ?_, ?_⟩
  · rw [sampleDir3D_adj] at huv hvu; omega
  · ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, sampleDir3D_adj,
      sampleNet3D_rangeGraph_adj]
    fin_cases u <;> fin_cases v <;> decide

/-- Joint FISTA convergence instantiation on `sampleNet3D` (`p = 3, T = 4`). -/
theorem sampleNet3D_distFista_convergence :
    let L := lipschitzUpperBound 2 1 1 1 3 4
    0 < L ∧ sampleNet3D.rangeGraph.Connected ∧
      (∃ i₀ : Fin 2, (sampleNet3D.anchorRange i₀).Nonempty) ∧
      ∃ zStar ∈ dynConstraintSet sampleNet3D sampleDir3D,
        IsMinOn (quadObj sampleNet3D sampleDir3D) (dynConstraintSet sampleNet3D sampleDir3D) zStar ∧
        ∀ m : ℕ,
          dynRelaxObj sampleNet3D sampleDir3D
              (zX (distFistaX sampleNet3D sampleDir3D L 0 (m + 1)))
              (zY (distFistaX sampleNet3D sampleDir3D L 0 (m + 1)))
              (zW (distFistaX sampleNet3D sampleDir3D L 0 (m + 1)))
              (zS (distFistaX sampleNet3D sampleDir3D L 0 (m + 1))) -
              sInf {r : ℝ | ∃ x y w s, IsDynFeasible sampleNet3D sampleDir3D y w s ∧
                dynRelaxObj sampleNet3D sampleDir3D x y w s = r} ≤
            2 * L * ‖(0 : ZVec (Fin 2) sampleNet3D.anchorRange sampleDir3D 3 4) - zStar‖ ^ 2 /
              ((m : ℝ) + 2) ^ 2 := by
  have hconn : sampleNet3D.rangeGraph.Connected := by
    rw [SimpleGraph.connected_iff]; refine ⟨fun u v ↦ ?_, ⟨0⟩⟩
    have h01 : sampleNet3D.rangeGraph.Adj 0 1 := by simp
    fin_cases u <;> fin_cases v <;>
      first | exact SimpleGraph.Reachable.refl _ | exact h01.reachable | exact h01.symm.reachable
  have hreach : ∀ i : Fin 2, ∃ i₀ : Fin 2,
      sampleNet3D.rangeGraph.Reachable i i₀ ∧ (sampleNet3D.anchorRange i₀).Nonempty := fun i ↦
    ⟨0, hconn.preconnected i 0, ⟨0, by simp⟩⟩
  obtain ⟨zStar, hzStar, hmin, _, hiter⟩ := dynRelaxObj_distFista_convergence sampleNet3D
    sampleDir3D_isOrientationOf hreach (by norm_num : (0 : ℝ) < 2) one_pos one_pos
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (maxDeg := 1) (maxAnchors := 3)
    (fun v ↦ by
      have hsub : sampleNet3D.rangeGraph.neighborFinset v ⊆ {if v = 0 then 1 else 0} := by
        intro w hw; rw [SimpleGraph.mem_neighborFinset, sampleNet3D_rangeGraph_adj] at hw
        fin_cases v <;> fin_cases w <;> simp at hw ⊢
      exact (Finset.card_le_card hsub).trans (by simp))
    (fun v ↦ by fin_cases v <;> simp) 0
  exact ⟨lipschitzUpperBound_pos (by norm_num) one_pos one_pos 1 3 4, hconn, ⟨0, ⟨0, by simp⟩⟩,
    zStar, hzStar, hmin, fun m ↦ (hiter m).2.2.2⟩

/-- Explicit 3D constant-acceleration trajectory `x(τ) = τ e₀ + (τ² / 2) e₁` (`ΔT = 1`). -/
noncomputable def sampleTraj3D (τ : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  vec3 0 0 0 + ((τ : ℝ) * 1) • vec3 1 0 0 + ((1 / 2 : ℝ) * ((τ : ℝ) * 1) ^ 2) • vec3 0 1 0

/-- True instantaneous speed along `sampleTraj3D`. -/
noncomputable def sampleSpeed3D (τ : ℕ) : ℝ := ‖vec3 1 0 0 + (τ : ℝ) • vec3 0 1 0‖

/-- True instantaneous unit heading along `sampleTraj3D`. -/
noncomputable def sampleVelDir3D (τ : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  (sampleSpeed3D τ)⁻¹ • (vec3 1 0 0 + (τ : ℝ) • vec3 0 1 0)

/-- At `t = 8`, `centralDiffVelNat sampleTraj3D 1 8` recovers `WithLp.toLp 2 ![1, 4, 0]` (lagged
midpoint `t - 4 = 4`), strictly distinct from the true velocity at `t = 8`. -/
theorem sampleTraj3D_centralDiffVelNat_eight :
    centralDiffVelNat sampleTraj3D 1 8 = WithLp.toLp 2 ![1, 4, 0] ∧
      centralDiffVelNat sampleTraj3D 1 8 ≠
        WithLp.toLp 2 ![1, 0, 0] + (8 : ℝ) • WithLp.toLp 2 ![0, 1, 0] := by
  have htraj : sampleTraj3D = fun τ : ℕ ↦ WithLp.toLp 2 ![0, 0, 0] +
      ((τ : ℝ) * 1) • WithLp.toLp 2 ![1, 0, 0] +
      ((1 / 2 : ℝ) * ((τ : ℝ) * 1) ^ 2) • WithLp.toLp 2 ![0, 1, 0] := by rfl
  have hquad := centralDiffVelNat_quadratic (WithLp.toLp 2 ![0, 0, 0]) (WithLp.toLp 2 ![1, 0, 0])
    (WithLp.toLp 2 ![0, 1, 0]) one_ne_zero (by decide : 7 ≤ 8)
  rw [← htraj] at hquad
  have heq : WithLp.toLp 2 ![(1 : ℝ), 0, 0] + (((8 : ℝ) - 4) * 1) • WithLp.toLp 2 ![0, 1, 0] =
      WithLp.toLp 2 ![1, 4, 0] := by
    ext c; fin_cases c <;> simp; norm_num
  refine ⟨hquad.trans heq, fun hc ↦ ?_⟩
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u.ofLp 1)
    ((hquad.trans heq).symm.trans hc)
  simp at h1

/-- Joint instantiation of `ParameterEstimation` on `sampleTraj3D` at `t = 8`:
`0 < estVelVar`, `estVelMeanNorm = 1 / 8 < 1`, and `0 < estVelKappa`. -/
theorem sampleTraj3D_parameter_estimation_joint :
    0 < estVelVar sampleSpeed3D sampleTraj3D 1 8 ∧
      estVelMeanNorm sampleVelDir3D sampleTraj3D 1 8 = 1 / 8 ∧
      estVelMeanNorm sampleVelDir3D sampleTraj3D 1 8 < 1 ∧
      0 < estVelKappa sampleVelDir3D sampleTraj3D 1 8 := by
  have hvel : centralDiffVelNat sampleTraj3D 1 8 = vec3 1 4 0 :=
    sampleTraj3D_centralDiffVelNat_eight.1
  have hspeed_est : estVelSpeed sampleTraj3D 1 8 = Real.sqrt 17 := by
    rw [estVelSpeed_def, hvel, ← Real.sqrt_sq (norm_nonneg _), vec3_norm_sq]; norm_num
  have hspeed_true : sampleSpeed3D 8 = Real.sqrt 65 := by
    have hv8 : vec3 1 0 0 + (8 : ℝ) • vec3 0 1 0 = vec3 1 8 0 := by
      ext c; fin_cases c <;> simp [vec3_ofLp]
    change ‖vec3 1 0 0 + (8 : ℝ) • vec3 0 1 0‖ = Real.sqrt 65
    rw [hv8, ← Real.sqrt_sq (norm_nonneg _), vec3_norm_sq]; norm_num
  have hvar : 0 < estVelVar sampleSpeed3D sampleTraj3D 1 8 := by
    rw [estVelVar_def, show Finset.Icc 8 8 = {8} by decide, Finset.sum_singleton, hspeed_est,
      hspeed_true]
    have hne : Real.sqrt 65 - Real.sqrt 17 ≠ 0 := fun h ↦ by
      have hsq := congrArg (· ^ 2) (sub_eq_zero.mp h)
      rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
    exact div_pos (sq_pos_of_ne_zero hne) (by norm_num)
  have hdir_ne : sampleVelDir3D 8 ≠ estVelDir sampleTraj3D 1 8 := by
    intro h
    have hest : estVelDir sampleTraj3D 1 8 = (Real.sqrt 17)⁻¹ • vec3 1 4 0 := by
      rw [estVelDir_def, NormedSpace.normalize, ← estVelSpeed_def, hspeed_est, hvel]
    have hs8 : sampleVelDir3D 8 = (Real.sqrt 65)⁻¹ • vec3 1 8 0 := by
      change (sampleSpeed3D 8)⁻¹ • (vec3 1 0 0 + (8 : ℝ) • vec3 0 1 0) = _
      rw [hspeed_true]; congr 1; ext c; fin_cases c <;> simp [vec3_ofLp]
    rw [hs8, hest] at h
    have hc0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u.ofLp 0) h
    have hc1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u.ofLp 1) h
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, vec3_ofLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one] at hc0 hc1
    have hnz : (Real.sqrt 65)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h48 : (Real.sqrt 65)⁻¹ * 8 = (Real.sqrt 65)⁻¹ * 4 := by
      calc (Real.sqrt 65)⁻¹ * 8 = (Real.sqrt 17)⁻¹ * 4 := hc1
        _ = (Real.sqrt 65)⁻¹ * 4 := by rw [← hc0]
    linarith [mul_left_cancel₀ hnz h48]
  have hmean : estVelMeanNorm sampleVelDir3D sampleTraj3D 1 8 = 1 / 8 := by
    rw [estVelMeanNorm_def, show Finset.Icc 8 8 = {8} by decide, Finset.sum_singleton,
      norm_unitDiff_eq_one hdir_ne]
    norm_num
  have hlt := estVelMeanNorm_lt_one sampleVelDir3D sampleTraj3D 1 8
  exact ⟨hvar, hmean, hlt, by
    rw [estVelKappa_def]; exact vmfKappaEst_pos (by decide : 2 ≤ 3) (by rw [hmean]; norm_num) hlt⟩

end Witness3D

/-! ### 3. Genuine-carrier counterexamples for all source discrepancies -/

section DiscrepancyCounterexamples

/-- Orientation of `P_2` on `Fin 2` (`0 → 1`) with unequal anchor subsets. -/
def erratum1Dir : Digraph (Fin 2) where Adj u v := u = 0 ∧ v = 1

/-- Adjacency characterization for `erratum1Dir`. -/
@[simp] theorem erratum1Dir_adj (u v : Fin 2) :
    erratum1Dir.Adj u v ↔ u = 0 ∧ v = 1 := by rfl

/-- Decidability of adjacency in `erratum1Dir`. -/
scoped instance instDecidableRelErratum1DirAdj : DecidableRel erratum1Dir.Adj :=
  fun u v ↦ decidable_of_iff (u = 0 ∧ v = 1) (erratum1Dir_adj u v).symm

/-- Static network (`V = Fin 2`, `K = Fin 2`, `p = 2`) with `anchorBearing 0 ⊂ anchorRange 0`. -/
noncomputable def erratum1Net : LocNetwork (Fin 2) (Fin 2) 2 where
  rangeGraph := SimpleGraph.pathGraph 2
  bearingGraph := ⊥
  bearing_le_range := bot_le
  anchorRange := fun i ↦ if i = 0 then Finset.univ else ∅
  anchorBearing := fun i ↦ if i = 0 then {0} else ∅
  anchorBearing_subset := fun i k hk ↦ by fin_cases i <;> simp_all
  anchorPos := fun _ ↦ vec2 0 1
  distMeas := fun _ _ ↦ 1
  distMeas_symm := fun _ _ ↦ rfl
  distMeas_nonneg := fun _ ↦ zero_le_one
  distMeas_pos_of_bearing := False.elim
  rangeStd := fun _ _ ↦ 1
  rangeStd_symm := fun _ _ ↦ rfl
  rangeStd_pos := fun _ ↦ zero_lt_one
  bearingDir := fun _ _ ↦ 0
  bearingDir_antisymm := fun _ _ ↦ neg_zero.symm
  bearingDir_norm := False.elim
  bearingConc := fun _ _ ↦ 0
  bearingConc_symm := fun _ _ ↦ rfl
  bearingConc_nonneg := False.elim
  anchorDistMeas := fun _ _ ↦ 1
  anchorDistMeas_nonneg := fun _ ↦ zero_le_one
  anchorDistMeas_pos_of_bearing := fun _ ↦ zero_lt_one
  anchorStd := fun _ _ ↦ 1
  anchorStd_pos := fun _ ↦ zero_lt_one
  anchorDir := fun _ _ ↦ vec2 1 0
  anchorDir_norm := fun _ ↦ vec2_norm_of_sq zero_le_one (by norm_num)
  anchorConc := fun _ _ ↦ 1
  anchorConc_nonneg := fun _ ↦ zero_le_one

/-- Bearing adjacency for `erratum1Net`. -/
@[simp] theorem erratum1Net_bearingGraph_adj (u v : Fin 2) :
    erratum1Net.bearingGraph.Adj u v ↔ False := by rfl

/-- Decidability of bearing graph adjacency in `erratum1Net`. -/
scoped instance instDecidableRelErratum1NetBearingAdj :
    DecidableRel erratum1Net.bearingGraph.Adj :=
  fun u v ↦ decidable_of_iff False (erratum1Net_bearingGraph_adj u v).symm

/-- Anchor range neighborhoods of `erratum1Net`. -/
@[simp] theorem erratum1Net_anchorRange (i : Fin 2) :
    erratum1Net.anchorRange i = if i = 0 then Finset.univ else ∅ := by rfl
/-- Anchor bearing neighborhoods of `erratum1Net`. -/
@[simp] theorem erratum1Net_anchorBearing (i : Fin 2) :
    erratum1Net.anchorBearing i = if i = 0 then {0} else ∅ := by rfl
/-- Anchor distance measurements of `erratum1Net`. -/
@[simp] theorem erratum1Net_anchorDistMeas (i k : Fin 2) :
    erratum1Net.anchorDistMeas i k = 1 := by rfl
/-- Anchor bearing unit vectors of `erratum1Net`. -/
@[simp] theorem erratum1Net_anchorDir (i k : Fin 2) :
    erratum1Net.anchorDir i k = WithLp.toLp 2 ![1, 0] := by rfl
/-- Anchor concentration weights of `erratum1Net`. -/
@[simp] theorem erratum1Net_anchorConc (i k : Fin 2) :
    erratum1Net.anchorConc i k = 1 := by rfl

private def erratum1Anc0 : AnchorPair erratum1Net.anchorRange := ⟨0, ⟨0, by simp⟩⟩
private def erratum1Anc1 : AnchorPair erratum1Net.anchorRange := ⟨0, ⟨1, by simp⟩⟩

private lemma sum_erratum1Anc {M : Type*} [AddCommMonoid M]
    (f : AnchorPair erratum1Net.anchorRange → M) :
    ∑ ik : AnchorPair erratum1Net.anchorRange, f ik = f erratum1Anc0 + f erratum1Anc1 := by
  let e : AnchorPair erratum1Net.anchorRange ≃ Fin 2 :=
    ⟨fun ik ↦ ik.2.1, fun k ↦ if k = 0 then erratum1Anc0 else erratum1Anc1,
      fun ⟨i, ⟨k, hk⟩⟩ ↦ by
        have hi : i = 0 := by by_contra h; simp [h] at hk
        subst hi; fin_cases k <;> rfl,
      fun k ↦ by fin_cases k <;> rfl⟩
  rw [← e.symm.sum_comp f, Fin.sum_univ_two]; rfl

/-- On `erratum1Net`, summing node-anchor angular terms over all anchor range pairs `anchorRange`
instead of `anchorBearing` differs strictly from `staticAngObj` on feasible `(y, w)`. -/
theorem erratum1_staticAngObj_ne_literal_range_sum :
    erratum1Net.anchorBearing 0 ⊂ erratum1Net.anchorRange 0 ∧
      ∃ (y : Arc erratum1Dir → EuclideanSpace ℝ (Fin 2))
        (w : AnchorPair erratum1Net.anchorRange → EuclideanSpace ℝ (Fin 2)),
        IsStaticFeasible erratum1Net erratum1Dir y w ∧
        let literalRangeAng :=
          - ((∑ e : Arc erratum1Dir,
              if erratum1Net.bearingGraph.Adj e.1.1 e.1.2 then
                erratum1Net.bearingConc e.1.1 e.1.2 *
                  ⟪erratum1Net.bearingDir e.1.1 e.1.2,
                    (erratum1Net.distMeas e.1.1 e.1.2)⁻¹ • y e⟫_ℝ
              else 0) +
            ∑ ik : AnchorPair erratum1Net.anchorRange,
              erratum1Net.anchorConc ik.1 ik.2.1 *
                ⟪erratum1Net.anchorDir ik.1 ik.2.1,
                  (erratum1Net.anchorDistMeas ik.1 ik.2.1)⁻¹ • w ik⟫_ℝ)
        literalRangeAng < staticAngObj erratum1Net erratum1Dir y w ∧
          staticAngObj erratum1Net erratum1Dir y w ≠ literalRangeAng := by
  have hss : erratum1Net.anchorBearing 0 ⊂ erratum1Net.anchorRange 0 := by
    rw [Finset.ssubset_iff]; exact ⟨1, by simp, fun k hk ↦ by simp at hk ⊢⟩
  let w : AnchorPair erratum1Net.anchorRange → EuclideanSpace ℝ (Fin 2) :=
    fun ik ↦ if ik.2.1 = 0 then 0 else vec2 1 0
  have hfeas : IsStaticFeasible erratum1Net erratum1Dir 0 w := by
    rw [isStaticFeasible_iff]
    refine ⟨fun e ↦ ?_, fun ik ↦ ?_⟩
    · have hdm : erratum1Net.distMeas e.1.1 e.1.2 = 1 := by rfl
      simp [hdm]
    · simp only [w, erratum1Net_anchorDistMeas]; split_ifs
      · simp
      · exact (vec2_norm_of_sq zero_le_one (by norm_num)).le
  refine ⟨hss, 0, w, hfeas, ?_⟩
  have hsum_w : (∑ ik : AnchorPair erratum1Net.anchorRange,
      erratum1Net.anchorConc ik.1 ik.2.1 *
        ⟪erratum1Net.anchorDir ik.1 ik.2.1,
          (erratum1Net.anchorDistMeas ik.1 ik.2.1)⁻¹ • w ik⟫_ℝ) = 1 := by
    rw [sum_erratum1Anc]
    simp only [erratum1Anc0, erratum1Anc1, w, ↓reduceIte, Fin.one_eq_zero_iff,
      erratum1Net_anchorConc, erratum1Net_anchorDir, erratum1Net_anchorDistMeas, inv_one,
      one_smul, inner_zero_right, mul_zero, zero_add, one_mul]
    exact vec2_inner 1 0 1 0 |>.trans (by norm_num)
  have hstatic : staticAngObj erratum1Net erratum1Dir 0 w = 0 := by
    rw [staticAngObj_def, sum_erratum1Anc]
    simp [erratum1Anc0, erratum1Anc1, w]
  dsimp only
  have hbot : (∑ e : Arc erratum1Dir,
      if erratum1Net.bearingGraph.Adj e.1.1 e.1.2 then
        erratum1Net.bearingConc e.1.1 e.1.2 *
          ⟪erratum1Net.bearingDir e.1.1 e.1.2,
            (erratum1Net.distMeas e.1.1 e.1.2)⁻¹ • (0 : Arc erratum1Dir → _) e⟫_ℝ
      else 0) = 0 := by simp
  rw [hbot, zero_add, hsum_w, hstatic]; norm_num

/-- Omitting `anchorConstEnergy` (`\frac{1}{2} \|\Sigma_A \alpha\|^2`) makes `quadObj <
dynRelaxObj` everywhere on `sampleNet2D`. -/
theorem erratum2_quadObj_lt_dynRelaxObj (z : ZVec (Fin 3) sampleNet2D.anchorRange sampleDir2D 2 3) :
    quadObj sampleNet2D sampleDir2D z <
      dynRelaxObj sampleNet2D sampleDir2D (zX z) (zY z) (zW z) (zS z) ∧
      dynRelaxObj sampleNet2D sampleDir2D (zX z) (zY z) (zW z) (zS z) -
        quadObj sampleNet2D sampleDir2D z = anchorConstEnergy sampleNet2D := by
  have heq := dynRelaxObj_eq_quadObj_add sampleNet2D sampleDir2D (zX z) (zY z) (zW z) (zS z)
  rw [mkZ_zX_zY_zW_zS] at heq
  exact ⟨by linarith [sampleNet2D_anchorConstEnergy_pos.2], by linarith⟩

/-- The momentum formula `(κ - 1) / κ` cannot arise from any `TauCeti.IsNesterovWeightSeq`,
differs from `(k - 2) / (k + 1)` at `k = 1` (`1 / 4 ≠ 1 / 2`), and alters `distFistaY ... 2` on
`sampleNet2D`. -/
theorem erratum3_alg1_momentum_mismatch :
    (¬ ∃ t : ℕ → ℝ, TauCeti.IsNesterovWeightSeq t ∧
        ∀ k : ℕ, (t k - 1) / t (k + 1) = (k : ℝ) / ((k : ℝ) + 1)) ∧
      ((TauCeti.chambolleDossalWeight 2 1 - 1) / TauCeti.chambolleDossalWeight 2 2 = (1 : ℝ) / 4 ∧
        ((2 - 1 : ℝ) / 2 = (1 : ℝ) / 2) ∧ (1 : ℝ) / 4 ≠ 1 / 2 ∧
        ((2 - 2 : ℝ) / (2 + 1)) ≠ ((2 - 1 : ℝ) / 2)) ∧
      let L := lipschitzUpperBound 1 1 3 2 2 3
      distFistaY sampleNet2D sampleDir2D L 0 2 ≠
        distFistaX sampleNet2D sampleDir2D L 0 2 +
          ((1 : ℝ) / 2) • (distFistaX sampleNet2D sampleDir2D L 0 2 -
            distFistaX sampleNet2D sampleDir2D L 0 1) := by
  refine ⟨not_exists_isNesterovWeightSeq_eq_alg1_momentum,
    ⟨by rw [chambolleDossalWeight_two_momentum]; norm_num, by norm_num, by norm_num, by norm_num⟩,
    ?_⟩
  dsimp only
  set L := lipschitzUpperBound (1 : ℝ) 1 3 2 2 3
  have hL : L = 77 / 9 := by
    rw [show L = lipschitzUpperBound 1 1 3 2 2 3 from rfl, lipschitzUpperBound_def,
      velMaxDegree_of_two_lt (by decide : 2 < 3)]; norm_num
  have hLpos : 0 < L := by rw [hL]; norm_num
  have hx1_1 : ∀ τ : Fin 3, zX (distFistaX sampleNet2D sampleDir2D L 0 1) τ 1 = 0 := fun τ ↦ by
    rw [distFistaX_succ, distFistaY_zero, zX_distProxGradStep, distUpdateX_def,
      distF3_def, sum_anc_empty_2D one_ne_zero]
    simp [distF1_def, distF2_def, distF4_eq_sum]
  have hx1_0 : zX (distFistaX sampleNet2D sampleDir2D L 0 1) 0 0 = L⁻¹ • vec2 1 2 := by
    rw [distFistaX_succ, distFistaY_zero, zX_distProxGradStep, distUpdateX_def]
    have h1 : distF1 sampleNet2D sampleDir2D L 0 0 0 = 0 := by simp [distF1_def]
    have h2 : distF2 sampleNet2D sampleDir2D 0 0 0 = 0 := by simp [distF2_def]
    have h4 : distF4 sampleNet2D sampleDir2D 0 0 0 = 0 := by simp [distF4_eq_sum]
    have h3 : distF3 sampleNet2D sampleDir2D 0 0 0 = vec2 1 2 := by
      rw [distF3_def, sum_anc0_2D]
      simp only [Fin.isValue, sampleNet2D_anchorStd, one_pow, inv_one, zW_zero, Pi.zero_apply,
        sampleNet2D_anchorPos, ↓reduceIte, Nat.succ_eq_add_one, Nat.reduceAdd, zero_add, one_smul,
        one_ne_zero]
      ext c; fin_cases c <;> simp [vec2_ofLp]
    rw [h1, h2, h3, h4, zero_add, zero_add, add_zero]
  have hy1_x : zX (distFistaY sampleNet2D sampleDir2D L 0 1) =
      zX (distFistaX sampleNet2D sampleDir2D L 0 1) := by
    rw [distFistaY_succ, zX_add, zX_smul]; simp
  have hy1_y : zY (distFistaY sampleNet2D sampleDir2D L 0 1) 0 arc01 = L⁻¹ • vec2 1 0 := by
    rw [distFistaY_succ, zY_add, zY_smul]
    simp only [Nat.cast_zero, zero_add, zero_div, zero_smul, Pi.add_apply,
      distFistaX_succ, distFistaY_zero, zY_distProxGradStep, distUpdateY_def, zY_zero,
      zX_zero, Pi.zero_apply, sub_self, smul_zero, add_zero, zero_add, vecU_def,
      sampleNet2D_bearingGraph_adj, arc01_fst, true_and, true_or, ↓reduceIte,
      sampleNet2D_bearingConc, sampleNet2D_distMeas, sampleNet2D_bearingDir, Fin.zero_lt_one,
      inv_one, mul_one, one_smul]
    exact TauCeti.projClosedBall_of_norm_sub_le (by
      rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hLpos.le),
        show (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) = vec2 1 0 from rfl,
        vec2_norm_of_sq (r := 1) zero_le_one (by norm_num), hL]
      norm_num)
  have hx2_1 : (zX (distFistaX sampleNet2D sampleDir2D L 0 2) 0 1).ofLp 1 = L⁻¹ * (L⁻¹ * 2) := by
    rw [distFistaX_succ, zX_distProxGradStep, distUpdateX_def]
    have hf1 : distF1 sampleNet2D sampleDir2D L (distFistaY sampleNet2D sampleDir2D L 0 1) 1 0 =
        0 := by rw [distF1_def, hy1_x, hx1_1 0, smul_zero]
    have hf3 : distF3 sampleNet2D sampleDir2D (distFistaY sampleNet2D sampleDir2D L 0 1) 1 0 =
        0 := by rw [distF3_def]; exact sum_anc_empty_2D one_ne_zero _
    have hf4_1 : (distF4 sampleNet2D sampleDir2D (distFistaY sampleNet2D sampleDir2D L 0 1) 1
        0).ofLp 1 = 0 := by
      rw [distF4_eq_sum]
      have hzS1 : ∀ k : Fin 2, zS (distFistaY sampleNet2D sampleDir2D L 0 1) k 1 =
          L⁻¹ • vec2 (1 / 10) 0 := fun k ↦ by
        rw [distFistaY_succ, zS_add, zS_smul]
        simp only [Nat.cast_zero, zero_add, zero_div, zero_smul, Pi.add_apply,
          distFistaX_succ, distFistaY_zero, zS_distProxGradStep, distUpdateS_def, zS_zero,
          zX_zero, Pi.zero_apply, sub_self, smul_zero, add_zero, zero_add, vecV_def,
          sampleNet2D_velConc, sampleNet2D_velSpeed, sampleNet2D_deltaT, sampleNet2D_velDir,
          mul_one, one_mul, smul_smul]
        rw [TauCeti.projClosedBall_of_norm_sub_le (by
          rw [sub_zero, norm_smul,
            Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hLpos.le) (by norm_num)),
            show (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) = vec2 1 0 from rfl,
            vec2_norm_of_sq (r := 1) zero_le_one (by norm_num), hL]
          norm_num)]
        ext c; fin_cases c <;> simp [vec2_ofLp]
      simp_rw [hy1_x, hx1_1, hzS1]
      simp [vec2_ofLp]
    have hf2 : distF2 sampleNet2D sampleDir2D (distFistaY sampleNet2D sampleDir2D L 0 1) 1 0 =
        L⁻¹ • vec2 0 2 := by
      rw [distF2_def]
      have hfil : Finset.univ.filter (fun e : Arc sampleDir2D ↦ e.1.1 = 1 ∨ e.1.2 = 1) =
          Finset.univ := by
        ext e; rcases e with ⟨⟨u, v⟩, h⟩; rw [sampleDir2D_adj] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      have hx1_2 : zX (distFistaX sampleNet2D sampleDir2D L 0 1) 0 2 = 0 := by
        rw [distFistaX_succ, distFistaY_zero, zX_distProxGradStep, distUpdateX_def,
          distF3_def, sum_anc_empty_2D (by decide : (2 : Fin 3) ≠ 0)]
        simp [distF1_def, distF2_def, distF4_eq_sum]
      have hy1_y12 : zY (distFistaY sampleNet2D sampleDir2D L 0 1) 0 arc12 = 0 := by
        rw [distFistaY_succ, zY_add, zY_smul]
        simp [distUpdateY_def, vecU_def, arc12_fst]
      rw [hfil, sum_arc_sampleDir2D]
      simp only [otherEnd_def, arc01_fst, arc12_fst, one_ne_zero, ↓reduceIte, hy1_x, hx1_0,
        hx1_2, nodeEdgeMat_apply, hy1_y, hy1_y12, sampleNet2D_rangeStd, true_and]
      ext c; fin_cases c <;> simp [vec2_ofLp]
    rw [hf1, hf2, hf3, zero_add, add_zero, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_add,
      Pi.add_apply, hf4_1, add_zero, WithLp.ofLp_smul, Pi.smul_apply, vec2_ofLp]
    simp [smul_eq_mul]
  intro h
  have hdiff := congrArg (fun z : ZVec (Fin 3) sampleNet2D.anchorRange sampleDir2D 2 3 ↦
    (zX z 0 1).ofLp 1) h
  rw [distFistaY_succ, zX_add, zX_smul, zX_add, zX_smul] at hdiff
  simp only [Nat.cast_one, show (1 : ℕ) + 1 = 2 from rfl, Pi.add_apply, Pi.smul_apply,
    WithLp.ofLp_add, WithLp.ofLp_smul, smul_eq_mul, zX_sub, Pi.sub_apply,
    hx1_1 0, sub_zero, hx2_1] at hdiff
  have hpos : 0 < L⁻¹ * (L⁻¹ * 2) := by positivity
  linarith

private lemma erratum4_proj {c : ℝ} (hc : |c| ≤ 10) :
    TauCeti.projClosedBall 0 (sampleNet2D.velSpeed 0 0 * sampleNet2D.deltaT)
      (c • vec2 1 0) = c • vec2 1 0 := by
  rw [sampleNet2D_velSpeed, sampleNet2D_deltaT, mul_one]
  exact TauCeti.projClosedBall_of_norm_sub_le (by
    rw [sub_zero, norm_smul, Real.norm_eq_abs, vec2_norm_of_sq zero_le_one (by norm_num), mul_one]
    exact hc)

private lemma erratum4_sArg (L a : ℝ) :
    a • vec2 1 0 + (L⁻¹ * (sampleNet2D.velStd 0 0 ^ 2)⁻¹) • ((0 : EuclideanSpace ℝ (Fin 2)) - 0) +
      L⁻¹ • vecV sampleNet2D 0 0 = (a + L⁻¹ * 10⁻¹) • vec2 1 0 := by
  simp only [sub_self, smul_zero, add_zero, vecV_def, sampleNet2D_velConc, sampleNet2D_velSpeed,
    sampleNet2D_deltaT, sampleNet2D_velDir, mul_one, one_mul, smul_smul]
  ext c; fin_cases c <;> simp [vec2_ofLp]

/-- On `sampleNet2D`, omitting `\hat{s}_i^\kappa(\tau)`, broadcasting a scalar entry, or using
edge range variances `rangeStd τ e.1.1 e.1.2 ^ 2` instead of `velStd 0 0 ^ 2` differs strictly from
`zS (distProxGradStep ...)` and `zS (TauCeti.proxGradStep ...)`. -/
theorem erratum4_alg1_sUpdate_mismatch :
    let L := lipschitzUpperBound (minRangeStd sampleNet2D sampleDir2D)
      (minAnchorStd sampleNet2D) (minVelStd sampleNet2D)
      sampleNet2D.rangeGraph.maxDegree (maxAnchorDegree sampleNet2D.anchorRange) 3
    let zHat : ZVec (Fin 3) sampleNet2D.anchorRange sampleDir2D 2 3 :=
      mkZ sampleDir2D 0 0 0 (fun _ _ ↦ WithLp.toLp 2 ![1, 0])
    have hL : 0 < L := lipschitzUpperBound_pos
        (minRangeStd_pos sampleNet2D sampleDir2D_isOrientationOf) (minAnchorStd_pos sampleNet2D)
        (minVelStd_pos sampleNet2D) _ _ _
    let sStep := zS (distProxGradStep sampleNet2D sampleDir2D L zHat) 0 0
    let sProx := zS (TauCeti.proxGradStep (quadGrad sampleNet2D sampleDir2D)
      (TauCeti.erealIndicator (dynConstraintSet sampleNet2D sampleDir2D))
      ⟨L⁻¹, inv_nonneg.mpr hL.le⟩ zHat) 0 0
    let sOmitS := TauCeti.projClosedBall 0 (sampleNet2D.velSpeed 0 0 * sampleNet2D.deltaT)
      ((L⁻¹ * (sampleNet2D.velStd 0 0 ^ 2)⁻¹) •
          (zX zHat (stepCurr 0) 0 - zX zHat (stepPrev 0) 0) + L⁻¹ • vecV sampleNet2D 0 0)
    let sBroadcast := TauCeti.projClosedBall 0 (sampleNet2D.velSpeed 0 0 * sampleNet2D.deltaT)
      (WithLp.toLp 2 (fun _ : Fin 2 ↦ (L - (sampleNet2D.rangeStd 0 0 1 ^ 2)⁻¹) / L) +
        (L⁻¹ * (sampleNet2D.velStd 0 0 ^ 2)⁻¹) •
          (zX zHat (stepCurr 0) 0 - zX zHat (stepPrev 0) 0) + L⁻¹ • vecV sampleNet2D 0 0)
    sStep = sProx ∧ sOmitS ≠ sStep ∧ sOmitS ≠ sProx ∧
      sBroadcast ≠ sStep ∧ sBroadcast ≠ sProx ∧
      ∀ e : Arc sampleDir2D,
        let sWrongStd := TauCeti.projClosedBall 0 (sampleNet2D.velSpeed 0 0 * sampleNet2D.deltaT)
          (((L - (sampleNet2D.rangeStd 0 e.1.1 e.1.2 ^ 2)⁻¹) / L) • zS zHat 0 0 +
            (L⁻¹ * (sampleNet2D.velStd 0 0 ^ 2)⁻¹) •
              (zX zHat (stepCurr 0) 0 - zX zHat (stepPrev 0) 0) +
            L⁻¹ • vecV sampleNet2D 0 0)
        sWrongStd ≠ sStep ∧ sWrongStd ≠ sProx := by
  intro L zHat hL sStep sProx sOmitS sBroadcast
  have hLval : L = 77 / 9 := by
    change lipschitzUpperBound (minRangeStd sampleNet2D sampleDir2D)
      (minAnchorStd sampleNet2D) (minVelStd sampleNet2D)
      sampleNet2D.rangeGraph.maxDegree (maxAnchorDegree sampleNet2D.anchorRange) 3 = 77 / 9
    rw [sampleNet2D_minRangeStd, sampleNet2D_minAnchorStd, sampleNet2D_minVelStd,
      sampleNet2D_maxDegree, sampleNet2D_maxAnchorDegree, lipschitzUpperBound_def,
      velMaxDegree_of_two_lt (by decide : 2 < 3)]; norm_num
  have heq : sStep = sProx := by
    dsimp [sStep, sProx]
    rw [distProxGradStep_eq_proxGradStep sampleNet2D sampleDir2D_isOrientationOf hL zHat]
  have hsStep_val : sStep = ((L - 9⁻¹) / L + L⁻¹ * 10⁻¹) • vec2 1 0 := by
    dsimp [sStep, zHat]; rw [zS_distProxGradStep, distUpdateS_def, zS_mkZ, zX_mkZ]
    simp only [Pi.zero_apply]
    have harg := erratum4_sArg L ((L - (sampleNet2D.velStd 0 0 ^ 2)⁻¹) / L)
    change TauCeti.projClosedBall 0 (sampleNet2D.velSpeed 0 0 * sampleNet2D.deltaT)
      (((L - (sampleNet2D.velStd 0 0 ^ 2)⁻¹) / L) • vec2 1 0 +
        (L⁻¹ * (sampleNet2D.velStd 0 0 ^ 2)⁻¹) • ((0 : EuclideanSpace ℝ (Fin 2)) - 0) +
        L⁻¹ • vecV sampleNet2D 0 0) = _
    rw [harg, sampleNet2D_velStd, show (3 : ℝ) ^ 2 = 9 by norm_num]
    exact erratum4_proj (by rw [hLval]; norm_num)
  have hsOmit_val : sOmitS = (L⁻¹ * 10⁻¹) • vec2 1 0 := by
    dsimp [sOmitS, zHat]; rw [zX_mkZ]; simp only [Pi.zero_apply]
    have harg := erratum4_sArg L 0; rw [zero_smul, zero_add, zero_add] at harg; rw [harg]
    exact erratum4_proj (by rw [hLval]; norm_num)
  have hcoord0 : ∀ a b : ℝ, a • vec2 1 0 = b • vec2 1 0 → a = b := fun a b h ↦ by
    have hc := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) h
    simpa [vec2_ofLp] using hc
  have hOmit_ne : sOmitS ≠ sStep := fun h ↦ by
    have := hcoord0 _ _ (hsOmit_val ▸ hsStep_val ▸ h); rw [hLval] at this; norm_num at this
  have hBcast_ne : sBroadcast ≠ sStep := fun h ↦ by
    let vB : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun _ : Fin 2 ↦ (L - (sampleNet2D.rangeStd 0 0 1 ^ 2)⁻¹) / L) +
        (L⁻¹ * (sampleNet2D.velStd 0 0 ^ 2)⁻¹) •
          (zX zHat (stepCurr 0) 0 - zX zHat (stepPrev 0) 0) + L⁻¹ • vecV sampleNet2D 0 0
    have hvB_eq : vB = vec2 ((L - 1) / L + L⁻¹ * 10⁻¹) ((L - 1) / L) := by
      dsimp [vB, zHat]; rw [zX_mkZ]
      simp only [Pi.zero_apply, sub_self, smul_zero, add_zero, sampleNet2D_rangeStd, true_and,
        vecV_def, sampleNet2D_velConc, sampleNet2D_velSpeed, sampleNet2D_deltaT,
        sampleNet2D_velDir, mul_one, one_mul, smul_smul]
      ext c; fin_cases c <;> simp [vec2_ofLp]
    have hvB_norm : ‖vB - 0‖ ≤ sampleNet2D.velSpeed 0 0 * sampleNet2D.deltaT := by
      rw [sub_zero, hvB_eq, ← Real.sqrt_sq (norm_nonneg _), vec2_norm_sq, hLval]
      refine Real.sqrt_le_iff.mpr ⟨by simp, ?_⟩
      simp only [sampleNet2D_velSpeed, sampleNet2D_deltaT]; norm_num
    have hsB_val : sBroadcast = vB := TauCeti.projClosedBall_of_norm_sub_le hvB_norm
    rw [hsB_val, hvB_eq, hsStep_val] at h
    have hc1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 1) h
    simp only [vec2_ofLp, Matrix.cons_val_one, Matrix.cons_val_fin_one, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, mul_zero] at hc1
    rw [hLval] at hc1; norm_num at hc1
  refine ⟨heq, hOmit_ne, heq ▸ hOmit_ne, hBcast_ne, heq ▸ hBcast_ne, fun e ↦ ?_⟩
  have hWrong_ne :
      TauCeti.projClosedBall 0 (sampleNet2D.velSpeed 0 0 * sampleNet2D.deltaT)
          (((L - (sampleNet2D.rangeStd 0 e.1.1 e.1.2 ^ 2)⁻¹) / L) • zS zHat 0 0 +
            (L⁻¹ * (sampleNet2D.velStd 0 0 ^ 2)⁻¹) •
              (zX zHat (stepCurr 0) 0 - zX zHat (stepPrev 0) 0) +
            L⁻¹ • vecV sampleNet2D 0 0) ≠ sStep := fun h ↦ by
    dsimp [zHat] at h; rw [zS_mkZ, zX_mkZ] at h; simp only [Pi.zero_apply] at h
    rcases e with ⟨⟨u, v⟩, huv⟩; rw [sampleDir2D_adj] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hs01 : sampleNet2D.rangeStd 0 0 1 = 1 := by simp
      change TauCeti.projClosedBall 0 (sampleNet2D.velSpeed 0 0 * sampleNet2D.deltaT)
        (((L - (sampleNet2D.rangeStd 0 0 1 ^ 2)⁻¹) / L) • vec2 1 0 +
          (L⁻¹ * (sampleNet2D.velStd 0 0 ^ 2)⁻¹) • ((0 : EuclideanSpace ℝ (Fin 2)) - 0) +
          L⁻¹ • vecV sampleNet2D 0 0) = sStep at h
      rw [hs01] at h
      have harg := erratum4_sArg L ((L - ((1 : ℝ) ^ 2)⁻¹) / L)
      rw [harg, erratum4_proj (by rw [hLval]; norm_num), hsStep_val] at h
      have := hcoord0 _ _ h; rw [hLval] at this; norm_num at this
    · have hs12 : sampleNet2D.rangeStd 0 1 2 = 2 := by simp
      change TauCeti.projClosedBall 0 (sampleNet2D.velSpeed 0 0 * sampleNet2D.deltaT)
        (((L - (sampleNet2D.rangeStd 0 1 2 ^ 2)⁻¹) / L) • vec2 1 0 +
          (L⁻¹ * (sampleNet2D.velStd 0 0 ^ 2)⁻¹) • ((0 : EuclideanSpace ℝ (Fin 2)) - 0) +
          L⁻¹ • vecV sampleNet2D 0 0) = sStep at h
      rw [hs12] at h
      have harg := erratum4_sArg L ((L - ((2 : ℝ) ^ 2)⁻¹) / L)
      rw [harg, erratum4_proj (by rw [hLval]; norm_num), hsStep_val] at h
      have := hcoord0 _ _ h; rw [hLval] at this; norm_num at this
  exact ⟨hWrong_ne, heq ▸ hWrong_ne⟩

/-- On `sampleNet2D`, `\Sigma_N^2 (A A^T)` is not symmetric, invalidating direct Hermitian Weyl
bounds on `\Sigma_N^2 A A^T`. -/
theorem erratum5_sigN_sq_mul_matA_gram_not_symm :
    ¬ ((sigN sampleNet2D sampleDir2D ^ 2) *
        (matA sampleDir2D 2 3 * (matA sampleDir2D 2 3)ᵀ)).IsSymm := by
  intro hsymm
  let r₁ : YIdx sampleDir2D 3 × Fin 2 := ((0, arc01), 0)
  let r₂ : YIdx sampleDir2D 3 × Fin 2 := ((0, arc12), 0)
  let P : Matrix (YIdx sampleDir2D 3 × Fin 2) (YIdx sampleDir2D 3 × Fin 2) ℝ :=
    (sigN sampleNet2D sampleDir2D ^ 2) * (matA sampleDir2D 2 3 * (matA sampleDir2D 2 3)ᵀ)
  have heq : P r₂ r₁ = P r₁ r₂ := congrFun (congrFun hsymm.eq r₁) r₂
  have hsig_sq : sigN sampleNet2D sampleDir2D ^ 2 =
      Matrix.diagonal fun r : YIdx sampleDir2D 3 × Fin 2 ↦
        (sampleNet2D.rangeStd r.1.1 r.1.2.1.1 r.1.2.1.2)⁻¹ ^ 2 := by
    rw [sigN_eq_diagonal, sq, Matrix.diagonal_mul_diagonal]
    ext a b; simp [Matrix.diagonal_apply, sq]
  have hmul_entry : ∀ r a : YIdx sampleDir2D 3 × Fin 2, P r a =
      (sampleNet2D.rangeStd r.1.1 r.1.2.1.1 r.1.2.1.2)⁻¹ ^ 2 *
        (matA sampleDir2D 2 3 * (matA sampleDir2D 2 3)ᵀ) r a := fun r a ↦ by
    dsimp [P]; rw [hsig_sq, Matrix.diagonal_mul]
  have hgram : ∀ e₁ e₂ : Arc sampleDir2D,
      (matA sampleDir2D 2 3 * (matA sampleDir2D 2 3)ᵀ) ((0, e₁), 0) ((0, e₂), 0) =
      ∑ v : Fin 3, nodeEdgeMat sampleDir2D e₁ v * nodeEdgeMat sampleDir2D e₂ v := fun e₁ e₂ ↦ by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Matrix.transpose_apply, matA_apply]
    rw [Fin.sum_univ_three]; simp
  rw [hmul_entry r₂ r₁, hmul_entry r₁ r₂, hgram arc12 arc01, hgram arc01 arc12] at heq
  dsimp [r₁, r₂] at heq
  simp only [Fin.sum_univ_three, nodeEdgeMat_apply_of_isOrientationOf sampleDir2D_isOrientationOf,
    arc01_fst, arc12_fst, sampleNet2D_rangeStd] at heq
  norm_num at heq

/-- On `sampleNet2D`, taking the upper range std `2` gives `(2 : ℝ)⁻¹ < ‖sigN sampleNet2D
sampleDir2D‖ = 1`, whereas `minRangeStd` yields the valid `l2_opNorm_matM_le_lipschitzUpperBound`
certificate. -/
theorem erratum5_max_std_inv_lt_opNorm_sigN :
    (∀ τ : Fin 3, ∀ e : Arc sampleDir2D, sampleNet2D.rangeStd τ e.1.1 e.1.2 ≤ 2) ∧
      sampleNet2D.rangeStd 0 1 2 = 2 ∧
      ‖sigN sampleNet2D sampleDir2D‖ = 1 ∧ (2 : ℝ)⁻¹ < ‖sigN sampleNet2D sampleDir2D‖ ∧
      ‖matM sampleNet2D sampleDir2D‖ ≤
        lipschitzUpperBound (minRangeStd sampleNet2D sampleDir2D)
          (minAnchorStd sampleNet2D) (minVelStd sampleNet2D)
          sampleNet2D.rangeGraph.maxDegree (maxAnchorDegree sampleNet2D.anchorRange) 3 := by
  have hle : ‖sigN sampleNet2D sampleDir2D‖ ≤ 1 := by
    calc ‖sigN sampleNet2D sampleDir2D‖ ≤ (1 : ℝ)⁻¹ :=
          l2_opNorm_sigN_le sampleNet2D sampleDir2D one_pos
            fun _ _ ↦ by simp only [sampleNet2D_rangeStd]; split_ifs <;> norm_num
      _ = 1 := inv_one
  have hge : 1 ≤ ‖sigN sampleNet2D sampleDir2D‖ := by
    let r₀ : YIdx sampleDir2D 3 × Fin 2 := ((0, arc01), 0)
    let x : EuclideanSpace ℝ (YIdx sampleDir2D 3 × Fin 2) := EuclideanSpace.single r₀ (1 : ℝ)
    have hx : ‖x‖ = 1 := by simp [x]
    have hmul := Matrix.l2_opNorm_mulVec (sigN sampleNet2D sampleDir2D) x
    rw [hx, mul_one] at hmul
    have hcoord : (sigN sampleNet2D sampleDir2D *ᵥ x.ofLp) r₀ = 1 := by
      rw [sigN_mulVec_apply]; simp [r₀, x, arc01_fst]
    calc (1 : ℝ) = ‖(WithLp.toLp 2 (sigN sampleNet2D sampleDir2D *ᵥ x.ofLp)).ofLp r₀‖ := by
          rw [WithLp.ofLp_toLp, hcoord, norm_one]
      _ ≤ ‖WithLp.toLp 2 (sigN sampleNet2D sampleDir2D *ᵥ x.ofLp)‖ := PiLp.norm_apply_le _ r₀
      _ ≤ ‖sigN sampleNet2D sampleDir2D‖ := hmul
  have hnorm : ‖sigN sampleNet2D sampleDir2D‖ = 1 := le_antisymm hle hge
  exact ⟨fun _ _ ↦ by simp only [sampleNet2D_rangeStd]; split_ifs <;> norm_num, by simp, hnorm,
    by rw [hnorm]; norm_num,
    l2_opNorm_matM_le_networkBounds sampleNet2D sampleDir2D_isOrientationOf⟩

/-- Unnormalized velocity differences on 3D unit vectors exceed `1` (`= √2 > 1`) and force
`vmfKappaEst 3 < 0`, while `centralDiffVelNat` evaluates at midpoint `t - 4` and dividing `t - 7`
samples by `t` keeps `estVelMeanNorm < 1` (`= 1 / 8` at `t = 8`). -/
theorem erratum6_unnormalized_vel_and_lag_mismatch :
    (∃ v vHat : ℕ → EuclideanSpace ℝ (Fin 3),
        (∀ τ, ‖v τ‖ = 1) ∧ (∀ τ, ‖vHat τ‖ = 1) ∧
        unnormalizedVelMeanNorm v vHat 8 = Real.sqrt 2 ∧
        1 < unnormalizedVelMeanNorm v vHat 8 ∧
        vmfKappaEst 3 (unnormalizedVelMeanNorm v vHat 8) < 0 ∧
        velResidMeanNorm v vHat 8 = 1) ∧
      centralDiffVelNat sampleTraj3D 1 8 = WithLp.toLp 2 ![1, 4, 0] ∧
      centralDiffVelNat sampleTraj3D 1 8 ≠
        WithLp.toLp 2 ![1, 0, 0] + (8 : ℝ) • WithLp.toLp 2 ![0, 1, 0] ∧
      0 < estVelVar sampleSpeed3D sampleTraj3D 1 8 ∧
      estVelMeanNorm (fun _ ↦ WithLp.toLp 2 ![0, 0, 1]) sampleTraj3D 1 8 = 1 / 8 ∧
      estVelMeanNorm (fun _ ↦ WithLp.toLp 2 ![0, 0, 1]) sampleTraj3D 1 8 < 1 ∧
      estVelMeanNorm sampleVelDir3D sampleTraj3D 1 8 < 1 := by
  have hquad := sampleTraj3D_centralDiffVelNat_eight
  have hjoint := sampleTraj3D_parameter_estimation_joint
  have hmean_unnorm : unnormalizedVelMeanNorm (fun _ ↦ vec3 1 0 0) (fun _ ↦ vec3 0 1 0) 8 =
      Real.sqrt 2 := by
    have hdiff : ‖vec3 1 0 0 - vec3 0 1 0‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), show vec3 1 0 0 - vec3 0 1 0 = vec3 1 (-1) 0 by
        ext c; fin_cases c <;> simp [vec3_ofLp], vec3_norm_sq]; norm_num
    rw [unnormalizedVelMeanNorm_def, Finset.sum_const, Nat.card_Icc,
      show 8 + 1 - 1 = 8 by decide, ← Nat.cast_smul_eq_nsmul ℝ 8, norm_smul,
      Real.norm_of_nonneg (Nat.cast_nonneg 8), hdiff]; norm_num
  have hest_const : estVelMeanNorm (fun _ ↦ vec3 0 0 1) sampleTraj3D 1 8 = 1 / 8 := by
    have hdir_ne : vec3 0 0 1 ≠ estVelDir sampleTraj3D 1 8 := fun hc ↦ by
      have hspeed : estVelSpeed sampleTraj3D 1 8 = Real.sqrt 17 := by
        rw [estVelSpeed_def, show centralDiffVelNat sampleTraj3D 1 8 = vec3 1 4 0 from hquad.1,
          ← Real.sqrt_sq (norm_nonneg _), vec3_norm_sq]; norm_num
      have hest : estVelDir sampleTraj3D 1 8 = (Real.sqrt 17)⁻¹ • vec3 1 4 0 := by
        rw [estVelDir_def, NormedSpace.normalize, ← estVelSpeed_def, hspeed,
          show centralDiffVelNat sampleTraj3D 1 8 = vec3 1 4 0 from hquad.1]
      rw [hest] at hc
      have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u.ofLp 2) hc
      simp [vec3_ofLp] at h2
    rw [estVelMeanNorm_def, show Finset.Icc 8 8 = {8} by decide, Finset.sum_singleton,
      norm_unitDiff_eq_one hdir_ne]; norm_num
  have hsqrt_gt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hkappa_neg : vmfKappaEst 3 (Real.sqrt 2) < 0 := by
    rw [vmfKappaEst_def, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact div_neg_of_pos_of_neg (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num))
      (by norm_num)
  have hvel_res : velResidMeanNorm (fun _ ↦ vec3 1 0 0) (fun _ ↦ vec3 0 1 0) 8 = 1 := by
    have hne : vec3 1 0 0 ≠ vec3 0 1 0 := fun h ↦ by
      have := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u.ofLp 0) h; simp [vec3_ofLp] at this
    rw [velResidMeanNorm_def, Finset.sum_const, Nat.card_Icc, show 8 + 1 - 1 = 8 by decide,
      ← Nat.cast_smul_eq_nsmul ℝ 8, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg 8),
      norm_unitDiff_eq_one hne]; norm_num
  exact ⟨⟨fun _ ↦ vec3 1 0 0, fun _ ↦ vec3 0 1 0,
      fun _ ↦ vec3_norm_of_sq zero_le_one (by norm_num),
      fun _ ↦ vec3_norm_of_sq zero_le_one (by norm_num),
      hmean_unnorm, hmean_unnorm ▸ hsqrt_gt, hmean_unnorm ▸ hkappa_neg, hvel_res⟩,
    hquad.1, hquad.2, hjoint.1, hest_const, estVelMeanNorm_lt_one _ sampleTraj3D 1 8, hjoint.2.2.1⟩

/-- Section 5.1 (`ML_DynRangeBearing.tex:392, 404`) divides residual variances by `t - 1`
whereas Algorithm 2 (`ML_DynRangeBearing.tex:802, 809, 818`) divides by `t`: at `t = 1`,
`residualVarEstBessel` hits the `1 / 0 = 0` singularity while `residualVarEst` is nonzero; at
`t = 2`, constant unit residuals give `residualVarEst = 1 < 2 = residualVarEstBessel` while the
centered Bessel variance `ProbabilityTheory.centeredL2Norm ... ^ 2 / (2 - 1)` is `0`; and on
`sampleTraj3D` at `t = 8`, `estVelVar < estVelVarBessel` with
`estVelVarBessel = (8 / 7) * estVelVar`. -/
theorem erratum7_section5_bessel_divisor_mismatch :
    let r : ℕ → ℝ := fun _ ↦ 1
    let rHat : ℕ → ℝ := fun _ ↦ 0
    (residualVarEstBessel r rHat 1 = 0 ∧ residualVarEst r rHat 1 = 1 ∧
        residualVarEstBessel r rHat 1 ≠ residualVarEst r rHat 1) ∧
      (residualVarEst r rHat 2 = 1 ∧ residualVarEstBessel r rHat 2 = 2 ∧
        residualVarEst r rHat 2 < residualVarEstBessel r rHat 2 ∧
        ProbabilityTheory.centeredL2Norm
            (fun τ : Fin 2 ↦ r (τ.1 + 1) - rHat (τ.1 + 1)) ^ 2 / ((2 : ℝ) - 1) = 0 ∧
        residualVarEstBessel r rHat 2 ≠
          ProbabilityTheory.centeredL2Norm
              (fun τ : Fin 2 ↦ r (τ.1 + 1) - rHat (τ.1 + 1)) ^ 2 / ((2 : ℝ) - 1)) ∧
      (0 < estVelVar sampleSpeed3D sampleTraj3D 1 8 ∧
        estVelVar sampleSpeed3D sampleTraj3D 1 8 <
          estVelVarBessel sampleSpeed3D sampleTraj3D 1 8 ∧
        estVelVar sampleSpeed3D sampleTraj3D 1 8 ≠
          estVelVarBessel sampleSpeed3D sampleTraj3D 1 8 ∧
        estVelVarBessel sampleSpeed3D sampleTraj3D 1 8 =
          ((8 : ℝ) / 7) * estVelVar sampleSpeed3D sampleTraj3D 1 8) := by
  dsimp only
  let r : ℕ → ℝ := fun _ ↦ 1
  let rHat : ℕ → ℝ := fun _ ↦ 0
  have hr1_b : residualVarEstBessel r rHat 1 = 0 := residualVarEstBessel_one r rHat
  have hr1 : residualVarEst r rHat 1 = 1 := by
    rw [residualVarEst_def, show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton]
    norm_num [r, rHat]
  have hr2 : residualVarEst r rHat 2 = 1 := by
    rw [residualVarEst_def, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
    norm_num [r, rHat]
  have hr2_b : residualVarEstBessel r rHat 2 = 2 := by
    rw [residualVarEstBessel_def, show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_pair (by decide)]
    norm_num [r, rHat]
  have hunb : ProbabilityTheory.centeredL2Norm
      (fun τ : Fin 2 ↦ r (τ.1 + 1) - rHat (τ.1 + 1)) ^ 2 / ((2 : ℝ) - 1) = 0 := by
    have hconst : (fun τ : Fin 2 ↦ r (τ.1 + 1) - rHat (τ.1 + 1)) = fun _ ↦ (1 : ℝ) := by
      ext τ; norm_num [r, rHat]
    rw [hconst, ProbabilityTheory.centeredL2Norm_const]; norm_num
  have hvel_pos : 0 < estVelVar sampleSpeed3D sampleTraj3D 1 8 :=
    sampleTraj3D_parameter_estimation_joint.1
  have hvel_scale : estVelVarBessel sampleSpeed3D sampleTraj3D 1 8 =
      ((8 : ℝ) / 7) * estVelVar sampleSpeed3D sampleTraj3D 1 8 := by
    rw [estVelVarBessel_eq_mul_estVelVar]
    norm_num
  have hvel_lt : estVelVar sampleSpeed3D sampleTraj3D 1 8 <
      estVelVarBessel sampleSpeed3D sampleTraj3D 1 8 := by linarith
  refine ⟨⟨hr1_b, hr1, by rw [hr1_b, hr1]; norm_num⟩,
    ⟨hr2, hr2_b, by rw [hr2, hr2_b]; norm_num, hunb, by rw [hr2_b, hunb]; norm_num⟩,
    ⟨hvel_pos, hvel_lt, hvel_lt.ne, hvel_scale⟩⟩

end DiscrepancyCounterexamples

end Papers.arxiv_2304_05988
