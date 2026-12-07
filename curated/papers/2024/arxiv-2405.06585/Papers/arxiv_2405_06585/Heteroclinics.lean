module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Buescu, Emma D'Aniello, Henrique M.
   Oliveira, "Huygens Synchronization of Three Aligned Clocks", arXiv:2405.06585,
   https://arxiv.org/abs/2405.06585, DOI: https://doi.org/10.1007/s11071-024-10524-y. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06585.OrbitCurves
public import Papers.arxiv_2405_06585.Squares

import PaperLib.Dynamics.Hyperbolic.LocalInvariantManifold

/-!
# Huygens Synchronization of Three Aligned Clocks: Heteroclinic Curve $\gamma^L$

Formalization of the left stable heteroclinic curve $\gamma^L$ in Section 4 (*The study of the
dynamics restricted to $S_{10}$*) of *Huygens Synchronization of Three Aligned Clocks*
(`arXiv:2405.06585`, `BuescuDanielloOliveiraSubimission.tex`,
lines 990–993, 1145–1188):

1. **Forward stable sets**: `stableSet`, its step invariance, and image transfer under equivariant
   homeomorphisms.
2. **Left heteroclinic curve $\gamma^L$**: construction of the real-parameterized flow-conjugate
   curve `curveLReal` and compactified topological embedding `curveL : Set.Icc (0 : ℝ) 1 → ℝ × ℝ`
   connecting `(0, 0)` to `(π, 0)` inside `interior smallSquare1`, via
   `Dynamics.exists_localStableGraph_at`, together with the exact characterization of
   `smallSquare1 ∩ stableSet a (π, 0)`.

## Main declarations

- `Papers.arxiv_2405_06585.isFixedPt_pi_zero`,
  `Papers.arxiv_2405_06585.fderiv_stepMap_at_p2`,
  `Papers.arxiv_2405_06585.p2Graph_coords`
- `Papers.arxiv_2405_06585.stableSet`,
  `Papers.arxiv_2405_06585.equivariant_image_stableSet`,
  `Papers.arxiv_2405_06585.stepMap_image_stableSet`
- `Papers.arxiv_2405_06585.curveLReal`,
  `Papers.arxiv_2405_06585.curveLReal_add_one`,
  `Papers.arxiv_2405_06585.curveLReal_mem_interior_smallSquare1`,
  `Papers.arxiv_2405_06585.tendsto_curveLReal_atTop`,
  `Papers.arxiv_2405_06585.tendsto_curveLReal_atBot`,
  `Papers.arxiv_2405_06585.mem_smallSquare1_inter_stableSet_iff`,
  `Papers.arxiv_2405_06585.curveLReal_range_eq`
- `Papers.arxiv_2405_06585.curveL`,
  `Papers.arxiv_2405_06585.isEmbedding_curveL`,
  `Papers.arxiv_2405_06585.curveL_zero`,
  `Papers.arxiv_2405_06585.curveL_one`,
  `Papers.arxiv_2405_06585.range_curveL`

## Source correspondence

`BuescuDanielloOliveiraSubimission.tex` (Section 4):
Lines 990–993 (`\label{Thm: Main}`), lines 1015–1034, lines 1145–1188 (`\eqref{eq_Ws}`).
-/

public section

namespace Papers.arxiv_2405_06585

open scoped Topology NNReal

section P2LocalHelpers

private lemma sqrt3_bounds : 17 / 10 < Real.sqrt 3 ∧ Real.sqrt 3 < 7 / 4 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  exact ⟨by nlinarith, by nlinarith⟩

/-- Fixed-point identity `stepMap a (Real.pi, 0) = (Real.pi, 0)`. -/
theorem isFixedPt_pi_zero (a : ℝ) : stepMap a (Real.pi, 0) = (Real.pi, 0) := by
  have h := isFixedPt_stepMap_fixedPtP2 a 0 0
  rwa [fixedPtP2_def, Int.cast_zero, mul_zero, zero_mul, add_zero] at h

/-- Strict Fréchet derivative of `stepMap a` at `(Real.pi, 0)` conjugated by `p2SplitEquiv`. -/
theorem fderiv_stepMap_at_p2 (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    HasStrictFDerivAt (stepMap a)
      ((p2SplitEquiv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).comp
        ((((p2StableCLE a ha0 ha1 : ℝ →L[ℝ] ℝ).prodMap
            (p2UnstableCLE a ha0 ha1 : ℝ →L[ℝ] ℝ))).comp
          (p2SplitEquiv.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))))
      (Real.pi, 0) := by
  rw [coe_p2StableCLE, coe_p2UnstableCLE, ← jacobianCLM_P2_eq_conj a]
  exact hasStrictFDerivAt_stepMap a (Real.pi, 0)

/-- Cartesian and `(uCoord, vCoord)` formulas for `(Real.pi, 0) + p2SplitEquiv (x, y)`. -/
theorem p2Graph_coords (x y : ℝ) :
    let z := (Real.pi, 0) + p2SplitEquiv (x, y)
    z.1 - Real.pi = (2 + Real.sqrt 3) * x + (2 - Real.sqrt 3) * y ∧
      z.2 = x + y ∧
      uCoord z = Real.pi + (3 + Real.sqrt 3) * x + (3 - Real.sqrt 3) * y ∧
      vCoord z = -Real.pi - (1 + Real.sqrt 3) * x + (Real.sqrt 3 - 1) * y := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [Prod.fst_add, Prod.snd_add, p2SplitEquiv_apply, Prod.smul_fst, Prod.smul_snd,
      vsVec_fst, vsVec_snd, vuVec_fst, vuVec_snd, uCoord_def, vCoord_def, smul_eq_mul];
      ring)

end P2LocalHelpers

section LeftHeteroclinicConstruction

private lemma smallSquare1_tendsto_pi_zero {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {z : ℝ × ℝ} (hz : z ∈ smallSquare1) (hmem : ∀ n : ℕ, (stepMap a)^[n] z ∈ smallSquare1)
    (hz0 : z ≠ (0, 0)) :
    Filter.Tendsto (fun n : ℕ ↦ (stepMap a)^[n] z) Filter.atTop (𝓝 (Real.pi, 0)) := by
  have hu_mono : Monotone (fun n : ℕ ↦ uCoord ((stepMap a)^[n] z)) :=
    monotone_nat_of_le_succ fun n ↦ Function.iterate_succ_apply' (stepMap a) n z ▸ by
      obtain ⟨hu0, hupi, hvpi, hv0⟩ := (mem_smallSquare1_iff_uv ((stepMap a)^[n] z)).mp (hmem n)
      rw [uCoord_stepMap_half, le_add_iff_nonneg_right]
      have hs : 0 ≤ Real.sin (uCoord ((stepMap a)^[n] z) / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hu0]) (by linarith [hupi, Real.pi_pos])
      have hc : 0 ≤ Real.cos (vCoord ((stepMap a)^[n] z) / 2) :=
        Real.cos_nonneg_of_neg_pi_div_two_le_of_le
          (by linarith [hvpi, Real.pi_pos]) (by linarith [hv0])
      positivity
  have hv_anti : Antitone (fun n : ℕ ↦ vCoord ((stepMap a)^[n] z)) :=
    antitone_nat_of_succ_le fun n ↦ Function.iterate_succ_apply' (stepMap a) n z ▸ by
      obtain ⟨hu0, hupi, hvpi, hv0⟩ := (mem_smallSquare1_iff_uv ((stepMap a)^[n] z)).mp (hmem n)
      rw [vCoord_stepMap_half, add_le_iff_nonpos_right, mul_assoc]
      have hc : 0 ≤ Real.cos (uCoord ((stepMap a)^[n] z) / 2) :=
        Real.cos_nonneg_of_neg_pi_div_two_le_of_le
          (by linarith [hu0, Real.pi_pos]) (by linarith [hupi])
      have hs : Real.sin (vCoord ((stepMap a)^[n] z) / 2) ≤ 0 :=
        Real.sin_nonpos_of_nonpos_of_neg_pi_le
          (by linarith [hv0, Real.pi_pos]) (by linarith [hvpi])
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos hc hs)
  have hu_bdd : BddAbove (Set.range fun n : ℕ ↦ uCoord ((stepMap a)^[n] z)) :=
    ⟨Real.pi, Set.forall_mem_range.mpr fun n ↦ ((mem_smallSquare1_iff_uv _).mp (hmem n)).2.1⟩
  have hv_bdd : BddBelow (Set.range fun n : ℕ ↦ vCoord ((stepMap a)^[n] z)) :=
    ⟨-Real.pi, Set.forall_mem_range.mpr fun n ↦ ((mem_smallSquare1_iff_uv _).mp (hmem n)).2.2.1⟩
  let u' := ⨆ n : ℕ, uCoord ((stepMap a)^[n] z)
  let v' := ⨅ n : ℕ, vCoord ((stepMap a)^[n] z)
  let zStar : ℝ × ℝ := ((u' - v') / 2, (u' + v') / 2)
  have hu_lim : Filter.Tendsto (fun n : ℕ ↦ uCoord ((stepMap a)^[n] z)) Filter.atTop (𝓝 u') :=
    tendsto_atTop_ciSup hu_mono hu_bdd
  have hv_lim : Filter.Tendsto (fun n : ℕ ↦ vCoord ((stepMap a)^[n] z)) Filter.atTop (𝓝 v') :=
    tendsto_atTop_ciInf hv_anti hv_bdd
  have ht : Filter.Tendsto (fun n : ℕ ↦ (stepMap a)^[n] z) Filter.atTop (𝓝 zStar) :=
    (((hu_lim.sub hv_lim).div_const 2).congr fun n ↦
      (fst_eq_uCoord_sub_vCoord _).symm).prodMk_nhds
      (((hu_lim.add hv_lim).div_const 2).congr fun n ↦ (snd_eq_uCoord_add_vCoord _).symm)
  have hstar_mem : zStar ∈ smallSquare1 :=
    isClosed_smallSquare1.mem_of_tendsto ht (Filter.Eventually.of_forall hmem)
  have hshift : Filter.Tendsto (fun n : ℕ ↦ stepMap a ((stepMap a)^[n] z)) Filter.atTop (𝓝 zStar) :=
    ((Filter.tendsto_add_atTop_iff_nat 1).mpr ht).congr fun n ↦
      Function.iterate_succ_apply' (stepMap a) n z
  have hstar_fix : Function.IsFixedPt (stepMap a) zStar :=
    tendsto_nhds_unique ((stepHomeomorph a ha0 ha1).continuous.continuousAt.tendsto.comp ht) hshift
  have hstar_ne0 : zStar ≠ (0, 0) := by
    intro h0
    have hle_u : uCoord z ≤ u' := le_ciSup hu_bdd 0
    have hle_v : v' ≤ vCoord z := ciInf_le hv_bdd 0
    have hz_uv := (mem_smallSquare1_iff_uv z).mp hz
    have hu'0 : u' = 0 := by
      have : uCoord zStar = u' := by simp [zStar, uCoord_apply]; ring
      rw [← this, h0]; simp [uCoord_apply]
    have hv'0 : v' = 0 := by
      have : vCoord zStar = v' := by simp [zStar, vCoord_apply]; ring
      rw [← this, h0]; simp [vCoord_apply]
    have hu0 : uCoord z = 0 := le_antisymm (by linarith [hle_u, hu'0]) hz_uv.1
    have hv0 : vCoord z = 0 := le_antisymm hz_uv.2.2.2 (by linarith [hle_v, hv'0])
    exact hz0 (Prod.ext (by rw [fst_eq_uCoord_sub_vCoord, hu0, hv0]; norm_num)
      (by rw [snd_eq_uCoord_add_vCoord, hu0, hv0]; norm_num))
  have hstar_eq : zStar = (Real.pi, 0) :=
    (isFixedPt_stepMap_mem_smallSquare1 ha0.ne' hstar_mem hstar_fix).resolve_left hstar_ne0
  rwa [hstar_eq] at ht

private lemma horizCone_symm_iterate_smallSquare1 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {z₁ z₂ : ℝ × ℝ} (hz₁ : z₁ ∈ smallSquare1) (hz₂ : z₂ ∈ smallSquare1)
    (hx : z₁.1 < z₂.1) (hcone : |z₁.2 - z₂.2| < z₂.1 - z₁.1) (k : ℕ) :
    ((stepHomeomorph a ha0 ha1).symm^[k] z₁).1 < ((stepHomeomorph a ha0 ha1).symm^[k] z₂).1 ∧
      |((stepHomeomorph a ha0 ha1).symm^[k] z₁).2 - ((stepHomeomorph a ha0 ha1).symm^[k] z₂).2| <
        ((stepHomeomorph a ha0 ha1).symm^[k] z₂).1 -
          ((stepHomeomorph a ha0 ha1).symm^[k] z₁).1 := by
  have hind : ∀ m : ℕ,
      (stepHomeomorph a ha0 ha1).symm^[m] z₁ ∈ smallSquare1 ∧
      (stepHomeomorph a ha0 ha1).symm^[m] z₂ ∈ smallSquare1 ∧
      ((stepHomeomorph a ha0 ha1).symm^[m] z₁).1 < ((stepHomeomorph a ha0 ha1).symm^[m] z₂).1 ∧
      |((stepHomeomorph a ha0 ha1).symm^[m] z₁).2 - ((stepHomeomorph a ha0 ha1).symm^[m] z₂).2| <
        ((stepHomeomorph a ha0 ha1).symm^[m] z₂).1 -
          ((stepHomeomorph a ha0 ha1).symm^[m] z₁).1 := by
    intro m
    induction m with
    | zero => exact ⟨hz₁, hz₂, hx, hcone⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact stepHomeomorph_symm_preserves_strictHorizOrder_on_smallSquare1
        ha0 ha1 ih.1 ih.2.1 ih.2.2.1 ih.2.2.2
  exact ⟨(hind k).2.2.1, (hind k).2.2.2⟩

private noncomputable def p2StableGraphPt (τ : ℝ → ℝ) (x : ℝ) : ℝ × ℝ :=
  (Real.pi, 0) + p2SplitEquiv (x, τ x)

private noncomputable def p2StableReturn (a : ℝ) (τ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (p2SplitEquiv.symm (stepMap a (p2StableGraphPt τ x) - (Real.pi, 0))).1

private lemma p2StableGraph_properties {τ : ℝ → ℝ} {r₀ : ℝ} (hr₀_pi : r₀ ≤ Real.pi / 12)
    (hτ0 : τ 0 = 0) (hτ_lip : ∀ x₁ x₂ : ℝ, x₁ ≤ x₂ → |τ x₂ - τ x₁| ≤ (1 / 10) * (x₂ - x₁)) :
    p2StableGraphPt τ 0 = (Real.pi, 0) ∧
      (∀ x₁ x₂ : ℝ, x₁ < x₂ →
        (p2StableGraphPt τ x₁).1 < (p2StableGraphPt τ x₂).1 ∧
          |(p2StableGraphPt τ x₁).2 - (p2StableGraphPt τ x₂).2| <
            (p2StableGraphPt τ x₂).1 - (p2StableGraphPt τ x₁).1) ∧
      (∀ x ∈ Set.Ico (-r₀) 0, p2StableGraphPt τ x ∈ interior smallSquare1) ∧
      (∀ x ∈ Set.Ioc 0 r₀, p2StableGraphPt τ x ∈ interior smallSquare4) := by
  have hzero : p2StableGraphPt τ 0 = (Real.pi, 0) := by
    change (Real.pi, 0) + p2SplitEquiv (0, τ 0) = (Real.pi, 0)
    have hz : ((0 : ℝ), (0 : ℝ)) = 0 := rfl
    rw [hτ0, hz, map_zero, add_zero]
  have hcone : ∀ x₁ x₂ : ℝ, x₁ < x₂ →
      (p2StableGraphPt τ x₁).1 < (p2StableGraphPt τ x₂).1 ∧
        |(p2StableGraphPt τ x₁).2 - (p2StableGraphPt τ x₂).2| <
          (p2StableGraphPt τ x₂).1 - (p2StableGraphPt τ x₁).1 := by
    intro x₁ x₂ hlt
    obtain ⟨h17, h74⟩ := sqrt3_bounds
    obtain ⟨hd1, hd2⟩ := abs_le.mp (hτ_lip x₁ x₂ hlt.le)
    obtain ⟨hx1, hy1, _, _⟩ := p2Graph_coords x₁ (τ x₁)
    obtain ⟨hx2, hy2, _, _⟩ := p2Graph_coords x₂ (τ x₂)
    have hdx : 0 < x₂ - x₁ := sub_pos.mpr hlt
    have hfst : (p2StableGraphPt τ x₂).1 - (p2StableGraphPt τ x₁).1 =
        (2 + Real.sqrt 3) * (x₂ - x₁) + (2 - Real.sqrt 3) * (τ x₂ - τ x₁) := by
      dsimp [p2StableGraphPt] at *; linarith
    have hsnd : (p2StableGraphPt τ x₂).2 - (p2StableGraphPt τ x₁).2 =
        (x₂ - x₁) + (τ x₂ - τ x₁) := by dsimp [p2StableGraphPt] at *; linarith
    have hys : |(p2StableGraphPt τ x₁).2 - (p2StableGraphPt τ x₂).2| ≤ (11 / 10) * (x₂ - x₁) := by
      rw [abs_sub_comm, hsnd, abs_le]; constructor <;> linarith
    have hb1 : (2 + 17 / 10) * (x₂ - x₁) ≤ (2 + Real.sqrt 3) * (x₂ - x₁) := by nlinarith
    have hb2 : -((2 - 17 / 10) * (1 / 10) * (x₂ - x₁)) ≤ (2 - Real.sqrt 3) * (τ x₂ - τ x₁) := by
      nlinarith
    exact ⟨by linarith, by linarith⟩
  have hterm : ∀ y : ℝ, 0 < y → ∀ t : ℝ, |t| ≤ (1 / 10) * y →
      (47 / 10) * y ≤ (3 + Real.sqrt 3) * y ∧ (3 + Real.sqrt 3) * y ≤ (19 / 4) * y ∧
      |(3 - Real.sqrt 3) * t| ≤ (13 / 100) * y ∧
      (27 / 10) * y ≤ (1 + Real.sqrt 3) * y ∧ (1 + Real.sqrt 3) * y ≤ (11 / 4) * y ∧
      |(Real.sqrt 3 - 1) * t| ≤ (3 / 40) * y := by
    intro y hy t ht
    obtain ⟨h17, h74⟩ := sqrt3_bounds; obtain ⟨ht1, ht2⟩ := abs_le.mp ht
    refine ⟨by nlinarith, by nlinarith, abs_le.mpr ⟨by nlinarith, by nlinarith⟩,
      by nlinarith, by nlinarith, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩
  have hs1 : ∀ x ∈ Set.Ico (-r₀) 0, p2StableGraphPt τ x ∈ interior smallSquare1 := by
    intro x hx
    have hτ_bd : |τ x| ≤ (1 / 10) * (-x) := by simpa [hτ0] using hτ_lip x 0 hx.2.le
    obtain ⟨hu1, hu2, htu, hv1, hv2, htv⟩ := hterm (-x) (neg_pos.mpr hx.2) (τ x) hτ_bd
    obtain ⟨_, _⟩ := abs_le.mp htu; obtain ⟨_, _⟩ := abs_le.mp htv
    obtain ⟨_, _, hu, hv⟩ := p2Graph_coords x (τ x)
    have hx_pi : -x ≤ Real.pi / 12 := by linarith [hx.1, hr₀_pi]
    rw [mem_interior_smallSquare1_iff_uv]
    dsimp only [p2StableGraphPt]
    rw [hu, hv]
    have hx_neg1 : (3 + Real.sqrt 3) * x = -((3 + Real.sqrt 3) * -x) := by ring
    have hx_neg2 : (1 + Real.sqrt 3) * x = -((1 + Real.sqrt 3) * -x) := by ring
    exact ⟨by linarith [Real.pi_pos, hx.2], by linarith [hx.2],
      by linarith [hx.2], by linarith [Real.pi_pos, hx.2]⟩
  have hs4 : ∀ x ∈ Set.Ioc 0 r₀, p2StableGraphPt τ x ∈ interior smallSquare4 := by
    intro x hx
    have hτ_bd : |τ x| ≤ (1 / 10) * x := by simpa [hτ0] using hτ_lip 0 x hx.1.le
    obtain ⟨hu1, hu2, htu, hv1, hv2, htv⟩ := hterm x hx.1 (τ x) hτ_bd
    obtain ⟨_, _⟩ := abs_le.mp htu; obtain ⟨_, _⟩ := abs_le.mp htv
    obtain ⟨_, _, hu, hv⟩ := p2Graph_coords x (τ x)
    have hx_pi : x ≤ Real.pi / 12 := hx.2.trans hr₀_pi
    rw [mem_interior_smallSquare4_iff_uv]
    dsimp only [p2StableGraphPt]
    rw [hu, hv]; refine ⟨by linarith [hx.1], by linarith [Real.pi_pos],
      by linarith [Real.pi_pos], by linarith [hx.1]⟩
  exact ⟨hzero, hcone, hs1, hs4⟩

private lemma p2StableReturn_properties {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {τ : ℝ → ℝ} {r μ r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ r) (hμ1 : 1 < μ)
    (hτ_cont : Continuous τ)
    (horbit_τ : ∀ x : ℝ, ‖x‖ ≤ r → (x, τ x) ∈ Metric.closedBall (0 : ℝ × ℝ) r ∧
      ∃ xseq : ℕ → ℝ, xseq 0 = x ∧ (∀ n : ℕ, ‖xseq n‖ ≤ μ⁻¹ ^ n * ‖x‖) ∧
      ∀ n : ℕ, stepMap a (p2StableGraphPt τ (xseq n)) = p2StableGraphPt τ (xseq (n + 1)))
    (hf₀_zero : p2StableGraphPt τ 0 = (Real.pi, 0))
    (hf₀_cone : ∀ x₁ x₂ : ℝ, x₁ < x₂ →
      (p2StableGraphPt τ x₁).1 < (p2StableGraphPt τ x₂).1)
    (hf₀_s1 : ∀ x ∈ Set.Ico (-r₀) 0, p2StableGraphPt τ x ∈ interior smallSquare1)
    (hf₀_s4 : ∀ x ∈ Set.Ioc 0 r₀, p2StableGraphPt τ x ∈ interior smallSquare4) :
    Continuous (p2StableReturn a τ) ∧ p2StableReturn a τ 0 = 0 ∧
      StrictMonoOn (p2StableReturn a τ) (Set.Icc (-r₀) 0) ∧
      (∀ x ∈ Set.Ico (-r₀) 0, stepMap a (p2StableGraphPt τ x) =
          p2StableGraphPt τ (p2StableReturn a τ x) ∧
        x < p2StableReturn a τ x ∧ p2StableReturn a τ x < 0 ∧
        |p2StableReturn a τ x| ≤ μ⁻¹ * |x|) ∧
      (∀ (n : ℕ) {x : ℝ}, x ∈ Set.Ico (-r₀) 0 →
        (p2StableReturn a τ)^[n] x ∈ Set.Ico (-r₀) 0 ∧
        (stepMap a)^[n] (p2StableGraphPt τ x) = p2StableGraphPt τ ((p2StableReturn a τ)^[n] x) ∧
        |(p2StableReturn a τ)^[n] x| ≤ μ⁻¹ ^ n * |x|) := by
  have hf₀_cont : Continuous (p2StableGraphPt τ) :=
    continuous_const.add (p2SplitEquiv.continuous.comp (continuous_id.prodMk hτ_cont))
  have hT₀_cont : Continuous (p2StableReturn a τ) :=
    continuous_fst.comp (p2SplitEquiv.symm.continuous.comp
      (((stepHomeomorph a ha0 ha1).continuous.comp hf₀_cont).sub continuous_const))
  have hT₀_zero : p2StableReturn a τ 0 = 0 := by
    change (p2SplitEquiv.symm (stepMap a (p2StableGraphPt τ 0) - (Real.pi, 0))).1 = 0
    rw [hf₀_zero, isFixedPt_pi_zero, sub_self, map_zero, Prod.fst_zero]
  have hT₀_step : ∀ x : ℝ, |x| ≤ r₀ →
      stepMap a (p2StableGraphPt τ x) = p2StableGraphPt τ (p2StableReturn a τ x) ∧
      |p2StableReturn a τ x| ≤ μ⁻¹ * |x| := by
    intro x hx
    obtain ⟨_, xseq, hx0, hx_bd, hstep⟩ :=
      horbit_τ x (by rw [Real.norm_eq_abs]; exact hx.trans hr₀_le)
    have h0 := hstep 0; rw [hx0, zero_add] at h0
    have hxseq1 : p2StableReturn a τ x = xseq 1 := by
      change (p2SplitEquiv.symm (stepMap a (p2StableGraphPt τ x) - (Real.pi, 0))).1 = xseq 1
      rw [h0]
      change (p2SplitEquiv.symm
        ((Real.pi, 0) + p2SplitEquiv (xseq 1, τ (xseq 1)) - (Real.pi, 0))).1 = xseq 1
      rw [add_sub_cancel_left, p2SplitEquiv.symm_apply_apply]
    have hbd1 := hx_bd 1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, pow_one] at hbd1
    exact ⟨hxseq1 ▸ h0, hxseq1 ▸ hbd1⟩
  have hT₀_neg : ∀ x ∈ Set.Ico (-r₀) 0,
      stepMap a (p2StableGraphPt τ x) = p2StableGraphPt τ (p2StableReturn a τ x) ∧
      x < p2StableReturn a τ x ∧ p2StableReturn a τ x < 0 ∧
      |p2StableReturn a τ x| ≤ μ⁻¹ * |x| := by
    intro x hx
    have hxabs : |x| ≤ r₀ := abs_le.mpr ⟨hx.1, hx.2.le.trans hr₀_pos.le⟩
    obtain ⟨heq, hbd⟩ := hT₀_step x hxabs
    have hμ_inv_lt : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ1
    have hTx_lt_r₀ : |p2StableReturn a τ x| < r₀ := calc
      |p2StableReturn a τ x| ≤ μ⁻¹ * |x| := hbd
      _ < 1 * |x| := mul_lt_mul_of_pos_right hμ_inv_lt (abs_pos.mpr hx.2.ne)
      _ ≤ r₀ := by rw [one_mul]; exact hxabs
    have hTx_ne : p2StableReturn a τ x ≠ 0 := fun h0 ↦ by
      have hinj : p2StableGraphPt τ x = (Real.pi, 0) := (stepHomeomorph a ha0 ha1).injective <| by
        rw [stepHomeomorph_apply, stepHomeomorph_apply, heq, h0, hf₀_zero, isFixedPt_pi_zero]
      have hne := hf₀_cone x 0 hx.2; rw [hinj, hf₀_zero] at hne; exact lt_irrefl _ hne
    have hTx_neg : p2StableReturn a τ x < 0 := by
      by_contra hnonneg
      have hinter : stepMap a (p2StableGraphPt τ x) ∈ stepMap a '' smallSquare1 ∩ smallSquare4 :=
        ⟨⟨p2StableGraphPt τ x, interior_subset (hf₀_s1 x hx), rfl⟩,
          heq ▸ interior_subset (hf₀_s4 (p2StableReturn a τ x)
            ⟨lt_of_le_of_ne (not_lt.mp hnonneg) (Ne.symm hTx_ne), (abs_lt.mp hTx_lt_r₀).2.le⟩)⟩
      rw [stepMap_image_smallSquare1_inter_smallSquare4 ha0 ha1, Set.mem_singleton_iff] at hinter
      have hinj : p2StableGraphPt τ x = (Real.pi, 0) := (stepHomeomorph a ha0 ha1).injective <| by
        rw [stepHomeomorph_apply, stepHomeomorph_apply, hinter, isFixedPt_pi_zero]
      have hne := hf₀_cone x 0 hx.2; rw [hinj, hf₀_zero] at hne; exact lt_irrefl _ hne
    have hx_lt_Tx : x < p2StableReturn a τ x := by
      have habs : -(p2StableReturn a τ x) < -x := calc
        -(p2StableReturn a τ x) = |p2StableReturn a τ x| := (abs_of_neg hTx_neg).symm
        _ ≤ μ⁻¹ * |x| := hbd
        _ < 1 * |x| := mul_lt_mul_of_pos_right hμ_inv_lt (abs_pos.mpr hx.2.ne)
        _ = -x := by rw [one_mul, abs_of_neg hx.2]
      exact neg_lt_neg_iff.mp habs
    exact ⟨heq, hx_lt_Tx, hTx_neg, hbd⟩
  have hT₀_inj : Set.InjOn (p2StableReturn a τ) (Set.Icc (-r₀) 0) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hfeq : p2StableGraphPt τ x₁ = p2StableGraphPt τ x₂ := (stepHomeomorph a ha0 ha1).injective
      (by rw [stepHomeomorph_apply, stepHomeomorph_apply,
        (hT₀_step x₁ (abs_le.mpr ⟨hx₁.1, hx₁.2.trans hr₀_pos.le⟩)).1,
        (hT₀_step x₂ (abs_le.mpr ⟨hx₂.1, hx₂.2.trans hr₀_pos.le⟩)).1, heq])
    rcases lt_trichotomy x₁ x₂ with h | h | h
    · exact absurd (congr_arg Prod.fst hfeq) (hf₀_cone x₁ x₂ h).ne
    · exact h
    · exact absurd (congr_arg Prod.fst hfeq).symm (hf₀_cone x₂ x₁ h).ne
  have hT₀_mono : StrictMonoOn (p2StableReturn a τ) (Set.Icc (-r₀) 0) :=
    strictMonoOn_of_continuousOn_injOn_Icc (by linarith) hT₀_cont.continuousOn hT₀_inj
      (by rw [hT₀_zero]; exact (hT₀_neg (-r₀) ⟨le_rfl, neg_lt_zero.mpr hr₀_pos⟩).2.2.1)
  have hT₀_iter_full : ∀ (n : ℕ) {x : ℝ}, x ∈ Set.Ico (-r₀) 0 →
      (p2StableReturn a τ)^[n] x ∈ Set.Ico (-r₀) 0 ∧
      (stepMap a)^[n] (p2StableGraphPt τ x) = p2StableGraphPt τ ((p2StableReturn a τ)^[n] x) ∧
      |(p2StableReturn a τ)^[n] x| ≤ μ⁻¹ ^ n * |x| := by
    intro n x hx
    obtain ⟨hmem_bd, _⟩ := contractingInterval_iter_neg hμ1 (fun y hy ↦ (hT₀_neg y hy).2) hx
    have hstep_n : ∀ m : ℕ, (stepMap a)^[m] (p2StableGraphPt τ x) =
        p2StableGraphPt τ ((p2StableReturn a τ)^[m] x) := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
          (hT₀_neg _ (hmem_bd m).1).1]
    exact ⟨(hmem_bd n).1, hstep_n n, (hmem_bd n).2⟩
  exact ⟨hT₀_cont, hT₀_zero, hT₀_mono, hT₀_neg, hT₀_iter_full⟩

private lemma piecewiseOrbitCurve_stable_cone {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {τ : ℝ → ℝ} {r₀ : ℝ} (hr₀_pos : 0 < r₀)
    (hf₀_cone : ∀ x₁ x₂ : ℝ, x₁ < x₂ →
      (p2StableGraphPt τ x₁).1 < (p2StableGraphPt τ x₂).1 ∧
      |(p2StableGraphPt τ x₁).2 - (p2StableGraphPt τ x₂).2| <
        (p2StableGraphPt τ x₂).1 - (p2StableGraphPt τ x₁).1)
    (hT₀_zero : p2StableReturn a τ 0 = 0)
    (hT₀_mono : StrictMonoOn (p2StableReturn a τ) (Set.Icc (-r₀) 0))
    (hs_lt : -r₀ < p2StableReturn a τ (-r₀) ∧ p2StableReturn a τ (-r₀) < 0)
    (hL_step : stepMap a (p2StableGraphPt τ (-r₀)) =
      p2StableGraphPt τ (p2StableReturn a τ (-r₀)))
    (hT₀_iter : ∀ (n : ℕ) {x : ℝ}, x ∈ Set.Ico (-r₀) 0 →
      (p2StableReturn a τ)^[n] x ∈ Set.Ico (-r₀) 0 ∧
      (stepMap a)^[n] (p2StableGraphPt τ x) = p2StableGraphPt τ ((p2StableReturn a τ)^[n] x))
    (hγ_mem : ∀ t : ℝ,
      piecewiseOrbitCurve (stepHomeomorph a ha0 ha1) (p2StableGraphPt τ)
        (-r₀) (p2StableReturn a τ (-r₀)) t ∈ interior smallSquare1) :
    ∀ t₁ t₂ : ℝ, t₁ < t₂ →
      let γℝ := piecewiseOrbitCurve (stepHomeomorph a ha0 ha1) (p2StableGraphPt τ)
        (-r₀) (p2StableReturn a τ (-r₀))
      (γℝ t₁).1 < (γℝ t₂).1 ∧ |(γℝ t₁).2 - (γℝ t₂).2| < (γℝ t₂).1 - (γℝ t₁).1 := by
  let H := stepHomeomorph a ha0 ha1
  let s₀ := -r₀
  let s₁ := p2StableReturn a τ (-r₀)
  let γℝ := piecewiseOrbitCurve H (p2StableGraphPt τ) s₀ s₁
  let ψ : ℝ → ℝ := fun t ↦ (p2SplitEquiv.symm (γℝ t - (Real.pi, 0))).1
  have hψ_f₀ : ∀ y : ℝ, (p2SplitEquiv.symm (p2StableGraphPt τ y - (Real.pi, 0))).1 = y := by
    intro y
    change (p2SplitEquiv.symm ((Real.pi, 0) + p2SplitEquiv (y, τ y) - (Real.pi, 0))).1 = y
    rw [add_sub_cancel_left, p2SplitEquiv.symm_apply_apply]
  have hγ_nonneg : ∀ (n : ℕ) (t : ℝ), (n : ℝ) ≤ t → t < (n : ℝ) + 1 →
      γℝ t = p2StableGraphPt τ ((p2StableReturn a τ)^[n] ((1 - (t - n)) * s₀ + (t - n) * s₁)) := by
    intro n t hnt htn1
    have hmem := convex_comb_Ico hs_lt.1 le_rfl hs_lt.2 (u := t - n) (by linarith) (by linarith)
    dsimp only [γℝ]; rw [piecewiseOrbitCurve_nonneg_eval H _ s₀ s₁ hnt htn1]
    exact (hT₀_iter n hmem).2
  have hψ_step : ∀ n : ℕ, StrictMonoOn ψ (Set.Icc (n : ℝ) (n + 1)) := by
    intro n
    have hiter_mono : StrictMonoOn ((p2StableReturn a τ)^[n]) (Set.Icc (-r₀) 0) := by
      induction n with
      | zero => intro _ _ _ _ h; exact h
      | succ m ih =>
        intro x₁ hx₁ x₂ hx₂ hlt
        have hmem_Icc : ∀ x ∈ Set.Icc (-r₀) 0, (p2StableReturn a τ)^[m] x ∈ Set.Icc (-r₀) 0 :=
          fun x hx ↦ by
            rcases eq_or_lt_of_le hx.2 with rfl | hneg
            · rw [Function.IsFixedPt.iterate hT₀_zero m]; exact ⟨neg_nonpos.mpr hr₀_pos.le, le_rfl⟩
            · have hm := (hT₀_iter m ⟨hx.1, hneg⟩).1; exact ⟨hm.1, hm.2.le⟩
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact hT₀_mono (hmem_Icc x₁ hx₁) (hmem_Icc x₂ hx₂) (ih hx₁ hx₂ hlt)
    have hψ_int : ∀ t ∈ Set.Icc (n : ℝ) (n + 1),
        ψ t = (p2StableReturn a τ)^[n] ((1 - (t - n)) * s₀ + (t - n) * s₁) := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · have hn1 : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
        have h1 := piecewiseOrbitCurve_nonneg_eval H (p2StableGraphPt τ) s₀ s₁
          (n := n + 1) (t := (n : ℝ) + 1) (le_of_eq hn1.symm) (by linarith)
        have heq : γℝ ((n : ℝ) + 1) = p2StableGraphPt τ ((p2StableReturn a τ)^[n] s₁) := by
          change piecewiseOrbitCurve H (p2StableGraphPt τ) s₀ s₁ ((n : ℝ) + 1) = _
          rw [h1, show (1 - ((n : ℝ) + 1 - ((n + 1 : ℕ) : ℝ))) * s₀ +
              ((n : ℝ) + 1 - ((n + 1 : ℕ) : ℝ)) * s₁ = s₀ by push_cast; ring]
          change (stepMap a)^[n + 1] (p2StableGraphPt τ s₀) = _
          rw [Function.iterate_succ_apply, hL_step]
          exact (hT₀_iter n ⟨hs_lt.1.le, hs_lt.2⟩).2
        change (p2SplitEquiv.symm (γℝ ((n : ℝ) + 1) - (Real.pi, 0))).1 = _
        rw [heq, hψ_f₀]; congr 1; ring
      · rw [show ψ t = (p2SplitEquiv.symm (γℝ t - (Real.pi, 0))).1 from rfl,
          hγ_nonneg n t ht.1 hlt, hψ_f₀]
    intro t₁ ht₁ t₂ ht₂ hlt
    rw [hψ_int t₁ ht₁, hψ_int t₂ ht₂]
    have hmem1 := convex_comb_Ico hs_lt.1 le_rfl hs_lt.2 (u := t₁ - n)
      (by linarith [ht₁.1]) (by linarith [ht₁.2])
    have hmem2 := convex_comb_Ico hs_lt.1 le_rfl hs_lt.2 (u := t₂ - n)
      (by linarith [ht₂.1]) (by linarith [ht₂.2])
    exact hiter_mono ⟨hmem1.1, hmem1.2.le⟩ ⟨hmem2.1, hmem2.2.le⟩ (by nlinarith [hs_lt.1, hlt])
  have hψ_mono : StrictMonoOn ψ (Set.Ici 0) := strictMonoOn_Ici_of_Icc_steps hψ_step
  have hγ_f₀ : ∀ t : ℝ, 0 ≤ t → γℝ t = p2StableGraphPt τ (ψ t) := fun t ht ↦ by
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Int.floor_nonneg.mpr ht)
    have hnt : (n : ℝ) ≤ t := by exact_mod_cast hn ▸ Int.floor_le t
    have htn1 : t < (n : ℝ) + 1 := by
      have h := Int.lt_floor_add_one t; rw [hn, Int.cast_natCast] at h; exact h
    have heq := hγ_nonneg n t hnt htn1
    change γℝ t = p2StableGraphPt τ (p2SplitEquiv.symm (γℝ t - (Real.pi, 0))).1
    rw [heq, hψ_f₀]
  have hcone_nonneg : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ < t₂ →
      (γℝ t₁).1 < (γℝ t₂).1 ∧ |(γℝ t₁).2 - (γℝ t₂).2| < (γℝ t₂).1 - (γℝ t₁).1 := by
    intro t₁ t₂ ht₁ hlt
    rw [hγ_f₀ t₁ ht₁, hγ_f₀ t₂ (ht₁.trans hlt.le)]
    exact hf₀_cone _ _ (hψ_mono ht₁ (ht₁.trans hlt.le) hlt)
  intro t₁ t₂ hlt
  let K : ℕ := Nat.ceil (-t₁)
  have htK : 0 ≤ t₁ + K := by linarith [Nat.le_ceil (-t₁)]
  have hc := hcone_nonneg (t₁ + K) (t₂ + K) htK (by linarith)
  dsimp only [γℝ] at hc ⊢
  rw [← piecewiseOrbitCurve_iterate H _ s₀ s₁ K t₁,
    ← piecewiseOrbitCurve_iterate H _ s₀ s₁ K t₂] at hc
  have hm1 : H^[K] (piecewiseOrbitCurve H (p2StableGraphPt τ) s₀ s₁ t₁) ∈ smallSquare1 := by
    rw [piecewiseOrbitCurve_iterate]; exact interior_subset (hγ_mem (t₁ + K))
  have hm2 : H^[K] (piecewiseOrbitCurve H (p2StableGraphPt τ) s₀ s₁ t₂) ∈ smallSquare1 := by
    rw [piecewiseOrbitCurve_iterate]; exact interior_subset (hγ_mem (t₂ + K))
  have hinv_k := horizCone_symm_iterate_smallSquare1 ha0 ha1 hm1 hm2 hc.1 hc.2 K
  have hL : ∀ w, (stepHomeomorph a ha0 ha1).symm^[K] (H^[K] w) = w :=
    Function.LeftInverse.iterate (fun w ↦ (stepHomeomorph a ha0 ha1).symm_apply_apply w) K
  rwa [hL, hL] at hinv_k

private lemma piecewiseOrbitCurve_stable_mem_s1 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {τ : ℝ → ℝ} {r₀ : ℝ} (hs_lt : -r₀ < p2StableReturn a τ (-r₀) ∧ p2StableReturn a τ (-r₀) < 0)
    (hf₀_s1 : ∀ x ∈ Set.Ico (-r₀) 0, p2StableGraphPt τ x ∈ interior smallSquare1)
    (hT₀_iter : ∀ (n : ℕ) {x : ℝ}, x ∈ Set.Ico (-r₀) 0 →
      (p2StableReturn a τ)^[n] x ∈ Set.Ico (-r₀) 0 ∧
      (stepMap a)^[n] (p2StableGraphPt τ x) = p2StableGraphPt τ ((p2StableReturn a τ)^[n] x))
    (t : ℝ) :
    piecewiseOrbitCurve (stepHomeomorph a ha0 ha1) (p2StableGraphPt τ)
      (-r₀) (p2StableReturn a τ (-r₀)) t ∈ interior smallSquare1 := by
  let H := stepHomeomorph a ha0 ha1
  by_cases ht0 : 0 ≤ t
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Int.floor_nonneg.mpr ht0)
    have hnt : (n : ℝ) ≤ t := by exact_mod_cast hn ▸ Int.floor_le t
    have htn1 : t < (n : ℝ) + 1 := by
      have h := Int.lt_floor_add_one t; rw [hn, Int.cast_natCast] at h; exact h
    have hmem := convex_comb_Ico hs_lt.1 le_rfl hs_lt.2 (u := t - n) (by linarith) (by linarith)
    rw [piecewiseOrbitCurve_nonneg_eval H _ (-r₀) _ hnt htn1]
    change (stepMap a)^[n] _ ∈ _
    rw [(hT₀_iter n hmem).2]
    exact hf₀_s1 _ (hT₀_iter n hmem).1
  · have hfl_lt : Int.floor t < 0 := Int.floor_lt.mpr (by exact_mod_cast lt_of_not_ge ht0)
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -Int.floor t)
    have hfl : Int.floor t = -(k : ℤ) := by omega
    have hmem := convex_comb_Ico hs_lt.1 le_rfl hs_lt.2 (u := Int.fract t)
      (Int.fract_nonneg t) (Int.fract_lt_one t).le
    rw [piecewiseOrbitCurve_neg_eval H _ (-r₀) _ hfl]
    exact (mapsTo_stepHomeomorph_symm_interior_smallSquare1 ha0 ha1).iterate k (hf₀_s1 _ hmem)

private lemma piecewiseOrbitCurve_stable_tendsto_top {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {τ : ℝ → ℝ} {r₀ μ : ℝ} (hr₀_pos : 0 < r₀) (hμ1 : 1 < μ) (hτ0 : τ 0 = 0)
    (hτ_lip : LipschitzWith ⟨1 / 10, by norm_num⟩ τ)
    (hs_lt : -r₀ < p2StableReturn a τ (-r₀) ∧ p2StableReturn a τ (-r₀) < 0)
    (hT₀_iter_full : ∀ (n : ℕ) {x : ℝ}, x ∈ Set.Ico (-r₀) 0 →
      (p2StableReturn a τ)^[n] x ∈ Set.Ico (-r₀) 0 ∧
      (stepMap a)^[n] (p2StableGraphPt τ x) = p2StableGraphPt τ ((p2StableReturn a τ)^[n] x) ∧
      |(p2StableReturn a τ)^[n] x| ≤ μ⁻¹ ^ n * |x|) :
    Filter.Tendsto (piecewiseOrbitCurve (stepHomeomorph a ha0 ha1) (p2StableGraphPt τ)
      (-r₀) (p2StableReturn a τ (-r₀))) Filter.atTop (𝓝 (Real.pi, 0)) := by
  let H := stepHomeomorph a ha0 ha1
  let s₀ := -r₀
  let s₁ := p2StableReturn a τ (-r₀)
  let γℝ := piecewiseOrbitCurve H (p2StableGraphPt τ) s₀ s₁
  let C : ℝ := ‖(p2SplitEquiv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ * r₀
  have hpow : Filter.Tendsto (fun n : ℕ ↦ C * μ⁻¹ ^ n) Filter.atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr (zero_lt_one.trans hμ1).le) (inv_lt_one_of_one_lt₀ hμ1)).const_mul C
    rwa [mul_zero] at h
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
  rw [Filter.eventually_atTop]; refine ⟨(N : ℝ), fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (Nat.cast_nonneg N).trans ht
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Int.floor_nonneg.mpr ht0)
  have hnt : (n : ℝ) ≤ t := by exact_mod_cast hn ▸ Int.floor_le t
  have htn1 : t < (n : ℝ) + 1 := by
    have h := Int.lt_floor_add_one t; rw [hn, Int.cast_natCast] at h; exact h
  have hNn : N ≤ n := by
    have : (N : ℤ) ≤ Int.floor t := Int.le_floor.mpr (by exact_mod_cast ht)
    omega
  let x := (1 - (t - n)) * s₀ + (t - n) * s₁
  have hmem := convex_comb_Ico hs_lt.1 le_rfl hs_lt.2 (u := t - n) (by linarith) (by linarith)
  obtain ⟨_, hstep_n, hbd_n⟩ := hT₀_iter_full n hmem
  have hγeq : γℝ t = p2StableGraphPt τ ((p2StableReturn a τ)^[n] x) := by
    dsimp only [γℝ]; rw [piecewiseOrbitCurve_nonneg_eval H _ s₀ s₁ hnt htn1]; exact hstep_n
  have hx_abs : |x| ≤ r₀ := abs_le.mpr ⟨hmem.1, hmem.2.le.trans hr₀_pos.le⟩
  have hbd : |(p2StableReturn a τ)^[n] x| ≤ μ⁻¹ ^ n * r₀ := hbd_n.trans
    (mul_le_mul_of_nonneg_left hx_abs (pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans hμ1).le) n))
  have hτ_x : |τ ((p2StableReturn a τ)^[n] x)| ≤ |(p2StableReturn a τ)^[n] x| := by
    simpa [hτ0, Real.dist_eq] using (hτ_lip.dist_le_mul ((p2StableReturn a τ)^[n] x) 0).trans
      (mul_le_mul_of_nonneg_right (by norm_num : ((1 / 10 : ℝ) ≤ 1)) (abs_nonneg _))
  have hpair : ‖((p2StableReturn a τ)^[n] x, τ ((p2StableReturn a τ)^[n] x))‖ ≤
      |(p2StableReturn a τ)^[n] x| := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact max_le le_rfl hτ_x
  have hdist_le : dist (γℝ t) (Real.pi, 0) ≤ C * μ⁻¹ ^ n := by
    rw [hγeq, dist_eq_norm, show p2StableGraphPt τ ((p2StableReturn a τ)^[n] x) - (Real.pi, 0) =
        p2SplitEquiv ((p2StableReturn a τ)^[n] x, τ ((p2StableReturn a τ)^[n] x)) by
          dsimp [p2StableGraphPt]; rw [add_sub_cancel_left]]
    calc ‖(p2SplitEquiv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
            ((p2StableReturn a τ)^[n] x, τ ((p2StableReturn a τ)^[n] x))‖
        ≤ ‖(p2SplitEquiv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ *
            ‖((p2StableReturn a τ)^[n] x, τ ((p2StableReturn a τ)^[n] x))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖(p2SplitEquiv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ * (μ⁻¹ ^ n * r₀) :=
          mul_le_mul_of_nonneg_left (hpair.trans hbd) (norm_nonneg _)
      _ = C * μ⁻¹ ^ n := by dsimp [C]; ring
  have hn_lt := hN n hNn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp [C]; positivity)] at hn_lt
  exact hdist_le.trans_lt hn_lt

private lemma piecewiseOrbitCurve_stable_tendsto_bot {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {τ : ℝ → ℝ} {s₀ s₁ r₀ : ℝ} (hs_lt : s₀ < s₁ ∧ s₁ < 0) (hs₀ : -r₀ ≤ s₀)
    (hf₀_zero : p2StableGraphPt τ 0 = (Real.pi, 0))
    (hf₀_cone : ∀ x₁ x₂ : ℝ, x₁ < x₂ →
      (p2StableGraphPt τ x₁).1 < (p2StableGraphPt τ x₂).1 ∧
      |(p2StableGraphPt τ x₁).2 - (p2StableGraphPt τ x₂).2| <
        (p2StableGraphPt τ x₂).1 - (p2StableGraphPt τ x₁).1)
    (hf₀_s1 : ∀ x ∈ Set.Ico (-r₀) 0, p2StableGraphPt τ x ∈ interior smallSquare1) :
    Filter.Tendsto (piecewiseOrbitCurve (stepHomeomorph a ha0 ha1) (p2StableGraphPt τ) s₀ s₁)
      Filter.atBot (𝓝 (0, 0)) := by
  let H := stepHomeomorph a ha0 ha1
  let γℝ := piecewiseOrbitCurve H (p2StableGraphPt τ) s₀ s₁
  have hs_mem : ∀ {s : ℝ}, s ∈ Set.Icc s₀ s₁ →
      p2StableGraphPt τ s ∈ smallSquare1 ∧ p2StableGraphPt τ s ≠ (Real.pi, 0) :=
    fun hs ↦ ⟨interior_subset (hf₀_s1 _ ⟨hs₀.trans hs.1, hs.2.trans_lt hs_lt.2⟩), fun h ↦ by
      have hlt := (hf₀_cone _ 0 (hs.2.trans_lt hs_lt.2)).1
      rw [h, hf₀_zero] at hlt; exact lt_irrefl _ hlt⟩
  have ht0 := tendsto_stepHomeomorph_symm_iterate_smallSquare1 ha0 ha1
    (hs_mem ⟨le_rfl, hs_lt.1.le⟩).1 (hs_mem ⟨le_rfl, hs_lt.1.le⟩).2
  have ht1 := tendsto_stepHomeomorph_symm_iterate_smallSquare1 ha0 ha1
    (hs_mem ⟨hs_lt.1.le, le_rfl⟩).1 (hs_mem ⟨hs_lt.1.le, le_rfl⟩).2
  have hu0 : Filter.Tendsto (fun n ↦ uCoord (H.symm^[n] (p2StableGraphPt τ s₀)))
      Filter.atTop (𝓝 0) :=
    (((continuous_fst.add continuous_snd).continuousAt.tendsto.comp ht0).congr
      fun _ ↦ (uCoord_def _).symm).trans_eq (by norm_num)
  have hv0 : Filter.Tendsto (fun n ↦ vCoord (H.symm^[n] (p2StableGraphPt τ s₀)))
      Filter.atTop (𝓝 0) :=
    (((continuous_snd.sub continuous_fst).continuousAt.tendsto.comp ht0).congr
      fun _ ↦ (vCoord_def _).symm).trans_eq (by norm_num)
  have hu1 : Filter.Tendsto (fun n ↦ uCoord (H.symm^[n] (p2StableGraphPt τ s₁)))
      Filter.atTop (𝓝 0) :=
    (((continuous_fst.add continuous_snd).continuousAt.tendsto.comp ht1).congr
      fun _ ↦ (uCoord_def _).symm).trans_eq (by norm_num)
  have hv1 : Filter.Tendsto (fun n ↦ vCoord (H.symm^[n] (p2StableGraphPt τ s₁)))
      Filter.atTop (𝓝 0) :=
    (((continuous_snd.sub continuous_fst).continuousAt.tendsto.comp ht1).congr
      fun _ ↦ (vCoord_def _).symm).trans_eq (by norm_num)
  have hsqueeze_uv : ∀ t : ℝ, t < 0 → ∃ k : ℕ, Int.floor t = -(k : ℤ) ∧
      uCoord (H.symm^[k] (p2StableGraphPt τ s₀)) ≤ uCoord (γℝ t) ∧
      uCoord (γℝ t) ≤ uCoord (H.symm^[k] (p2StableGraphPt τ s₁)) ∧
      vCoord (H.symm^[k] (p2StableGraphPt τ s₁)) ≤ vCoord (γℝ t) ∧
      vCoord (γℝ t) ≤ vCoord (H.symm^[k] (p2StableGraphPt τ s₀)) := by
    intro t ht
    have hfl_lt : Int.floor t < 0 := Int.floor_lt.mpr (by exact_mod_cast ht)
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -Int.floor t)
    have hfl : Int.floor t = -(k : ℤ) := by omega
    let x := (1 - Int.fract t) * s₀ + Int.fract t * s₁
    have hx_bd : s₀ ≤ x ∧ x ≤ s₁ :=
      ⟨by nlinarith [hs_lt.1, Int.fract_nonneg t, (Int.fract_lt_one t).le],
        by nlinarith [hs_lt.1, Int.fract_nonneg t, (Int.fract_lt_one t).le]⟩
    have huv : ∀ {a₁ a₂ : ℝ}, s₀ ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ s₁ →
        uCoord (H.symm^[k] (p2StableGraphPt τ a₁)) ≤ uCoord (H.symm^[k] (p2StableGraphPt τ a₂)) ∧
        vCoord (H.symm^[k] (p2StableGraphPt τ a₂)) ≤
          vCoord (H.symm^[k] (p2StableGraphPt τ a₁)) := by
      intro a₁ a₂ h1 h12 h2
      rcases eq_or_lt_of_le h12 with rfl | hlt
      · exact ⟨le_rfl, le_rfl⟩
      · have hc := horizCone_symm_iterate_smallSquare1 ha0 ha1
          (hs_mem ⟨h1, h12.trans h2⟩).1 (hs_mem ⟨h1.trans h12, h2⟩).1
          (hf₀_cone a₁ a₂ hlt).1 (hf₀_cone a₁ a₂ hlt).2 k
        have huv' := (sub_snd_lt_sub_fst_iff_uv _ _).mp hc
        exact ⟨huv'.1.le, huv'.2.le⟩
    dsimp only [γℝ]; rw [piecewiseOrbitCurve_neg_eval H _ s₀ s₁ hfl]
    exact ⟨k, hfl, (huv le_rfl hx_bd.1 hx_bd.2).1, (huv hx_bd.1 hx_bd.2 le_rfl).1,
      (huv hx_bd.1 hx_bd.2 le_rfl).2, (huv le_rfl hx_bd.1 hx_bd.2).2⟩
  have hu_t : Filter.Tendsto (fun t ↦ uCoord (γℝ t)) Filter.atBot (𝓝 0) :=
    tendsto_atBot_of_squeeze hu0 hu1 fun t ht ↦ by
      obtain ⟨k, hfl, hlo, hhi, _, _⟩ := hsqueeze_uv t ht; exact ⟨k, hfl, hlo, hhi⟩
  have hv_t : Filter.Tendsto (fun t ↦ vCoord (γℝ t)) Filter.atBot (𝓝 0) :=
    tendsto_atBot_of_squeeze hv1 hv0 fun t ht ↦ by
      obtain ⟨k, hfl, _, _, hlo, hhi⟩ := hsqueeze_uv t ht; exact ⟨k, hfl, hlo, hhi⟩
  rw [(Prod.ext (by norm_num) (by norm_num) :
    ((0 : ℝ), (0 : ℝ)) = (((0 : ℝ) - 0) / 2, (0 + 0) / 2))]
  exact (((hu_t.sub hv_t).div_const 2).congr fun t ↦
    (fst_eq_uCoord_sub_vCoord (γℝ t)).symm).prodMk_nhds
    (((hu_t.add hv_t).div_const 2).congr fun t ↦ (snd_eq_uCoord_add_vCoord (γℝ t)).symm)

private lemma smallSquare1_orbit_mem_range {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {τ : ℝ → ℝ} {γℝ : ℝ → ℝ × ℝ} {r r₀ : ℝ} (hr_pos : 0 < r) (hr₀_pos : 0 < r₀)
    (hf₀_zero : p2StableGraphPt τ 0 = (Real.pi, 0))
    (hf₀_s4 : ∀ x ∈ Set.Ioc 0 r₀, p2StableGraphPt τ x ∈ interior smallSquare4)
    (huniq_τ : ∀ yseq : ℕ → ℝ × ℝ,
      (∀ m, p2SplitEquiv.symm (yseq m - (Real.pi, 0)) ∈ Metric.closedBall (0 : ℝ × ℝ) r) →
      (∀ m, stepMap a (yseq m) = yseq (m + 1)) →
      ∀ m, (p2SplitEquiv.symm (yseq m - (Real.pi, 0))).2 =
        τ (p2SplitEquiv.symm (yseq m - (Real.pi, 0))).1)
    (hf₀_on_range : ∀ x ∈ Set.Ico (-r₀) 0, p2StableGraphPt τ x ∈ Set.range γℝ)
    (hγ_iter : ∀ (n : ℕ) (t : ℝ), (stepMap a)^[n] (γℝ t) = γℝ (t + n))
    {z : ℝ × ℝ} (hz : z ∈ smallSquare1) (hmem : ∀ n : ℕ, (stepMap a)^[n] z ∈ smallSquare1)
    (hz0 : z ≠ (0, 0)) : z = (Real.pi, 0) ∨ z ∈ Set.range γℝ := by
  let H := stepHomeomorph a ha0 ha1
  by_cases hzpi : z = (Real.pi, 0)
  · exact Or.inl hzpi
  · right
    have ht := smallSquare1_tendsto_pi_zero ha0 ha1 hz hmem hz0
    let ρ : ℝ := min r (r₀ / 2)
    have hρ_pos : 0 < ρ := lt_min hr_pos (half_pos hr₀_pos)
    have hnorm_lim : Filter.Tendsto (fun n : ℕ ↦
        ‖p2SplitEquiv.symm ((stepMap a)^[n] z - (Real.pi, 0))‖) Filter.atTop (𝓝 0) := by
      have hsub : Filter.Tendsto (fun n : ℕ ↦
          p2SplitEquiv.symm ((stepMap a)^[n] z - (Real.pi, 0))) Filter.atTop (𝓝 0) := by
        have ht' := p2SplitEquiv.symm.continuous.continuousAt.tendsto.comp
          (ht.sub (tendsto_const_nhds (x := (Real.pi, 0))))
        rwa [sub_self, map_zero] at ht'
      exact hsub.norm.trans_eq (by rw [norm_zero])
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hnorm_lim) ρ hρ_pos
    have hball_N : ∀ m : ℕ,
        p2SplitEquiv.symm ((stepMap a)^[m] ((stepMap a)^[N] z) - (Real.pi, 0)) ∈
          Metric.closedBall (0 : ℝ × ℝ) r := fun m ↦ by
      have hm := hN (m + N) (Nat.le_add_left N m)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), Function.iterate_add_apply] at hm
      exact Metric.mem_closedBall.mpr
        (by rw [dist_zero_right]; exact hm.le.trans (min_le_left _ _))
    have hgraph := huniq_τ (fun m ↦ (stepMap a)^[m] ((stepMap a)^[N] z)) hball_N
      (fun m ↦ (Function.iterate_succ_apply' (stepMap a) m ((stepMap a)^[N] z)).symm) 0
    rw [Function.iterate_zero_apply] at hgraph
    let w : ℝ × ℝ := (stepMap a)^[N] z
    let xw : ℝ := (p2SplitEquiv.symm (w - (Real.pi, 0))).1
    have hw_eq : w = p2StableGraphPt τ xw := by
      have happly := congr_arg p2SplitEquiv
        (Prod.ext rfl hgraph : p2SplitEquiv.symm (w - (Real.pi, 0)) = (xw, τ xw))
      rw [p2SplitEquiv.apply_symm_apply] at happly
      change w = (Real.pi, 0) + p2SplitEquiv (xw, τ xw)
      rw [← happly]; abel
    have hxw_abs : |xw| < r₀ := by
      have h0 := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h0
      exact (norm_fst_le _).trans_lt
        (h0.trans ((min_le_right r (r₀ / 2)).trans_lt (half_lt_self hr₀_pos)))
    have hxw_ne0 : xw ≠ 0 := fun h0 ↦ by
      have hwpi : w = (Real.pi, 0) := by rw [hw_eq, h0]; exact hf₀_zero
      have hpiN : (stepMap a)^[N] (Real.pi, 0) = (Real.pi, 0) :=
        Function.IsFixedPt.iterate (isFixedPt_pi_zero a) N
      exact hzpi ((H.injective.iterate N) (hwpi.trans hpiN.symm))
    have hxw_neg : xw < 0 := by
      by_contra hnonneg
      have hpos : 0 < xw := lt_of_le_of_ne (not_lt.mp hnonneg) (Ne.symm hxw_ne0)
      have hs4 := (mem_interior_smallSquare4_iff_uv w).mp
        (hw_eq ▸ hf₀_s4 xw ⟨hpos, (abs_lt.mp hxw_abs).2.le⟩)
      have hs1 := (mem_smallSquare1_iff_uv w).mp (hmem N)
      linarith [hs4.1, hs1.2.1]
    obtain ⟨tN, htN⟩ := hf₀_on_range xw ⟨(abs_lt.mp hxw_abs).1.le, hxw_neg⟩
    have hstepN : (stepMap a)^[N] (γℝ (tN - N)) = w := by
      rw [hγ_iter N (tN - N), sub_add_cancel]; exact htN.trans hw_eq.symm
    exact ⟨tN - N, (H.injective.iterate N) hstepN⟩

private lemma exists_localStableCurveMap {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    ∃ (γℝ : ℝ → ℝ × ℝ),
      Continuous γℝ ∧
      (∀ t : ℝ, γℝ (t + 1) = stepMap a (γℝ t)) ∧
      (∀ t : ℝ, γℝ t ∈ interior smallSquare1) ∧
      (∀ t₁ t₂ : ℝ, t₁ < t₂ →
        (γℝ t₁).1 < (γℝ t₂).1 ∧ |(γℝ t₁).2 - (γℝ t₂).2| < (γℝ t₂).1 - (γℝ t₁).1) ∧
      Filter.Tendsto γℝ Filter.atTop (𝓝 (Real.pi, 0)) ∧
      Filter.Tendsto γℝ Filter.atBot (𝓝 (0, 0)) ∧
      (∀ z ∈ smallSquare1, (∀ n : ℕ, (stepMap a)^[n] z ∈ smallSquare1) →
        z ≠ (0, 0) → z = (Real.pi, 0) ∨ z ∈ Set.range γℝ) := by
  let γnn : ℝ≥0 := ⟨1 / 10, by norm_num⟩
  have hγ0 : 0 < γnn := Subtype.coe_lt_coe.mp (by change (0 : ℝ) < 1 / 10; norm_num)
  have hγ1 : (γnn : ℝ) ≤ 1 := by change (1 / 10 : ℝ) ≤ 1; norm_num
  obtain ⟨τ, r, μ, hr, hμ1, hτ0, hτ_lip, _, _, _, horbit_τ, huniq_τ⟩ :=
    Dynamics.exists_localStableGraph_at p2SplitEquiv (isFixedPt_pi_zero a)
      (fderiv_stepMap_at_p2 a ha0 ha1) (norm_p2StableCLE_lt_one ha0 ha1)
      (norm_p2UnstableCLE_symm_lt_one ha0 ha1) hγ0 hγ1
  have hf₀_cont : Continuous (p2StableGraphPt τ) :=
    continuous_const.add (p2SplitEquiv.continuous.comp (continuous_id.prodMk hτ_lip.continuous))
  have hτ_lip_sub : ∀ x₁ x₂ : ℝ, x₁ ≤ x₂ → |τ x₂ - τ x₁| ≤ (1 / 10) * (x₂ - x₁) :=
    fun x₁ x₂ hle ↦ by
      have h := hτ_lip.dist_le_mul x₂ x₁
      rwa [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)] at h
  let r₀ : ℝ := min r (Real.pi / 12)
  have hr₀_pos : 0 < r₀ := lt_min hr (by positivity)
  obtain ⟨hf₀_zero, hf₀_cone, hf₀_s1, hf₀_s4⟩ :=
    p2StableGraph_properties (min_le_right r (Real.pi / 12)) hτ0 hτ_lip_sub
  obtain ⟨hT₀_cont, hT₀_zero, hT₀_mono, hT₀_neg, hT₀_iter_full⟩ :=
    p2StableReturn_properties ha0 ha1 hr₀_pos (min_le_left r (Real.pi / 12)) hμ1
      hτ_lip.continuous horbit_τ hf₀_zero (fun x₁ x₂ h ↦ (hf₀_cone x₁ x₂ h).1) hf₀_s1 hf₀_s4
  let s₀ : ℝ := -r₀
  let s₁ : ℝ := p2StableReturn a τ s₀
  have hT₀_neg' : ∀ x ∈ Set.Ico (-r₀) 0,
      x < p2StableReturn a τ x ∧ p2StableReturn a τ x < 0 ∧
      |p2StableReturn a τ x| ≤ μ⁻¹ * |x| := fun x hx ↦ (hT₀_neg x hx).2
  have hs_lt : s₀ < s₁ ∧ s₁ < 0 :=
    ⟨(hT₀_neg' s₀ ⟨le_rfl, neg_lt_zero.mpr hr₀_pos⟩).1,
      (hT₀_neg' s₀ ⟨le_rfl, neg_lt_zero.mpr hr₀_pos⟩).2.1⟩
  let H := stepHomeomorph a ha0 ha1
  let γℝ : ℝ → ℝ × ℝ := piecewiseOrbitCurve H (p2StableGraphPt τ) s₀ s₁
  have hL_step : H (p2StableGraphPt τ s₀) = p2StableGraphPt τ s₁ :=
    (hT₀_neg s₀ ⟨le_rfl, neg_lt_zero.mpr hr₀_pos⟩).1
  have hγ_mem : ∀ t : ℝ, γℝ t ∈ interior smallSquare1 :=
    piecewiseOrbitCurve_stable_mem_s1 ha0 ha1 hs_lt hf₀_s1
      (fun n {x} hx ↦ ⟨(hT₀_iter_full n hx).1, (hT₀_iter_full n hx).2.1⟩)
  have hγ_cone := piecewiseOrbitCurve_stable_cone ha0 ha1 hr₀_pos hf₀_cone hT₀_zero hT₀_mono hs_lt
    hL_step (fun n {x} hx ↦ ⟨(hT₀_iter_full n hx).1, (hT₀_iter_full n hx).2.1⟩) hγ_mem
  have hf₀_on_range : ∀ x ∈ Set.Ico (-r₀) 0, p2StableGraphPt τ x ∈ Set.range γℝ :=
    fun x hx ↦ by
      obtain ⟨n, u, hu0, hu1, hEq⟩ :=
        contractingInterval_range_cov hr₀_pos hμ1 hT₀_cont hT₀_neg' hx
      refine ⟨(n : ℝ) + u, ?_⟩
      have hmem := convex_comb_Ico hs_lt.1 le_rfl hs_lt.2 hu0 hu1.le
      dsimp only [γℝ]
      rw [piecewiseOrbitCurve_nonneg_eval H (p2StableGraphPt τ) s₀ s₁ (by linarith) (by linarith),
        add_sub_cancel_left]
      change (stepMap a)^[n] _ = _
      rw [(hT₀_iter_full n hmem).2.1]
      exact congr_arg (p2StableGraphPt τ) hEq
  refine ⟨γℝ, piecewiseOrbitCurve_continuous H hf₀_cont hL_step,
    fun t ↦ piecewiseOrbitCurve_add_one H (p2StableGraphPt τ) s₀ s₁ t, hγ_mem, hγ_cone,
    piecewiseOrbitCurve_stable_tendsto_top ha0 ha1 hr₀_pos hμ1 hτ0 hτ_lip hs_lt hT₀_iter_full,
    piecewiseOrbitCurve_stable_tendsto_bot ha0 ha1 hs_lt le_rfl hf₀_zero hf₀_cone hf₀_s1,
    fun z hz hmem hz0 ↦ smallSquare1_orbit_mem_range ha0 ha1 hr hr₀_pos hf₀_zero hf₀_s4
      (fun u hb hs n ↦ huniq_τ u hb hs n) hf₀_on_range
      (fun n t ↦ piecewiseOrbitCurve_iterate H (p2StableGraphPt τ) s₀ s₁ n t) hz hmem hz0⟩

end LeftHeteroclinicConstruction

section StableSetAndLeftHeteroclinic

/-- Forward stable set $W^s(z^*)$ of `zStar` under `stepMap a`. -/
@[expose] def stableSet (a : ℝ) (zStar : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | Filter.Tendsto (fun n : ℕ ↦ (stepMap a)^[n] z) Filter.atTop (𝓝 zStar)}

/-- Definitional equation for `stableSet`. -/
lemma stableSet_def (a : ℝ) (zStar : ℝ × ℝ) :
    stableSet a zStar =
      {z : ℝ × ℝ | Filter.Tendsto (fun n : ℕ ↦ (stepMap a)^[n] z) Filter.atTop (𝓝 zStar)} := rfl

/-- Membership characterization for `stableSet`. -/
@[simp, grind =] lemma mem_stableSet_iff (a : ℝ) (zStar z : ℝ × ℝ) :
    z ∈ stableSet a zStar ↔
      Filter.Tendsto (fun n : ℕ ↦ (stepMap a)^[n] z) Filter.atTop (𝓝 zStar) := Iff.rfl

/-- Forward step invariance of `stableSet` membership. -/
@[grind =] theorem mem_stableSet_stepMap_iff (a : ℝ) (zStar z : ℝ × ℝ) :
    stepMap a z ∈ stableSet a zStar ↔ z ∈ stableSet a zStar := by
  simp only [mem_stableSet_iff, ← Function.iterate_succ_apply (stepMap a), Nat.succ_eq_add_one]
  exact Filter.tendsto_add_atTop_iff_nat (f := fun n ↦ (stepMap a)^[n] z) 1

/-- Strong invariance of `stableSet a zStar` under `stepMap a` for `0 < a < 1 / 6`. -/
theorem stepMap_image_stableSet {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (zStar : ℝ × ℝ) :
    stepMap a '' stableSet a zStar = stableSet a zStar := by
  have hpre : stepMap a ⁻¹' stableSet a zStar = stableSet a zStar :=
    Set.ext fun z ↦ mem_stableSet_stepMap_iff a zStar z
  calc stepMap a '' stableSet a zStar
      = stepMap a '' (stepMap a ⁻¹' stableSet a zStar) := by rw [hpre]
    _ = stableSet a zStar :=
        Set.image_preimage_eq (stableSet a zStar) (bijective_stepMap ha0 ha1).surjective

/-- An equivariant homeomorphism `Φ` maps `stableSet a zStar` onto `stableSet a (Φ zStar)`. -/
theorem equivariant_image_stableSet {a : ℝ} {Φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hcomm : ∀ z, stepMap a (Φ z) = Φ (stepMap a z)) (zStar : ℝ × ℝ) :
    Φ '' stableSet a zStar = stableSet a (Φ zStar) := by
  ext w
  rw [Φ.image_eq_preimage_symm, Set.mem_preimage, mem_stableSet_iff, mem_stableSet_iff]
  constructor
  · intro ht
    simpa [Φ.apply_symm_apply] using equivariant_tendsto_iterate hcomm ht
  · intro ht
    have hcomm_inv : ∀ z, stepMap a (Φ.symm z) = Φ.symm (stepMap a z) := fun z ↦
      Φ.injective (by rw [Φ.apply_symm_apply, ← hcomm, Φ.apply_symm_apply])
    simpa [Φ.symm_apply_apply] using equivariant_tendsto_iterate hcomm_inv ht

/-- Real-parameterized left stable heteroclinic curve $\gamma^L$ inside `interior smallSquare1`
connecting `(0, 0)` (as `t → -∞`) to `(Real.pi, 0)` (as `t → +∞`). -/
noncomputable def curveLReal (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) : ℝ → ℝ × ℝ :=
  Classical.choose (exists_localStableCurveMap ha0 ha1)

private lemma curveLReal_spec {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    let γℝ := curveLReal a ha0 ha1
    Continuous γℝ ∧
      (∀ t : ℝ, γℝ (t + 1) = stepMap a (γℝ t)) ∧
      (∀ t : ℝ, γℝ t ∈ interior smallSquare1) ∧
      (∀ t₁ t₂ : ℝ, t₁ < t₂ →
        (γℝ t₁).1 < (γℝ t₂).1 ∧ |(γℝ t₁).2 - (γℝ t₂).2| < (γℝ t₂).1 - (γℝ t₁).1) ∧
      Filter.Tendsto γℝ Filter.atTop (𝓝 (Real.pi, 0)) ∧
      Filter.Tendsto γℝ Filter.atBot (𝓝 (0, 0)) ∧
      (∀ z ∈ smallSquare1, (∀ n : ℕ, (stepMap a)^[n] z ∈ smallSquare1) →
        z ≠ (0, 0) → z = (Real.pi, 0) ∨ z ∈ Set.range γℝ) :=
  Classical.choose_spec (exists_localStableCurveMap ha0 ha1)

/-- Continuity of `curveLReal a ha0 ha1`. -/
theorem continuous_curveLReal {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Continuous (curveLReal a ha0 ha1) := (curveLReal_spec ha0 ha1).1

/-- Flow conjugacy: shifting `curveLReal` by `1` applies `stepMap a`. -/
theorem curveLReal_add_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (t : ℝ) :
    curveLReal a ha0 ha1 (t + 1) = stepMap a (curveLReal a ha0 ha1 t) :=
  (curveLReal_spec ha0 ha1).2.1 t

/-- Backward step conjugacy on `curveLReal`. -/
theorem stepHomeomorph_symm_curveLReal {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (t : ℝ) :
    (stepHomeomorph a ha0 ha1).symm (curveLReal a ha0 ha1 t) = curveLReal a ha0 ha1 (t - 1) := by
  apply (stepHomeomorph a ha0 ha1).injective
  rw [Homeomorph.apply_symm_apply, stepHomeomorph_apply, ← curveLReal_add_one, sub_add_cancel]

/-- Forward iterate evaluation along `curveLReal`. -/
theorem stepMap_iterate_curveLReal {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (n : ℕ) (t : ℝ) :
    (stepMap a)^[n] (curveLReal a ha0 ha1 t) = curveLReal a ha0 ha1 (t + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Nat.cast_succ, ← add_assoc, curveLReal_add_one]

/-- Backward iterate evaluation along `curveLReal`. -/
theorem stepHomeomorph_symm_iterate_curveLReal {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    (n : ℕ) (t : ℝ) :
    (stepHomeomorph a ha0 ha1).symm^[n] (curveLReal a ha0 ha1 t) =
      curveLReal a ha0 ha1 (t - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Nat.cast_succ, stepHomeomorph_symm_curveLReal]
    ring_nf

/-- Every point on `curveLReal` lies inside `interior smallSquare1`. -/
theorem curveLReal_mem_interior_smallSquare1 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (t : ℝ) :
    curveLReal a ha0 ha1 t ∈ interior smallSquare1 := (curveLReal_spec ha0 ha1).2.2.1 t

/-- Strict horizontal-cone monotonicity along `curveLReal`. -/
theorem curveLReal_horizCone {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) {t₁ t₂ : ℝ} (ht : t₁ < t₂) :
    (curveLReal a ha0 ha1 t₁).1 < (curveLReal a ha0 ha1 t₂).1 ∧
      |(curveLReal a ha0 ha1 t₁).2 - (curveLReal a ha0 ha1 t₂).2| <
        (curveLReal a ha0 ha1 t₂).1 - (curveLReal a ha0 ha1 t₁).1 :=
  (curveLReal_spec ha0 ha1).2.2.2.1 t₁ t₂ ht

/-- Strict monotonicity of `uCoord ∘ curveLReal`. -/
theorem curveLReal_strictMono_uCoord {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    StrictMono (fun t ↦ uCoord (curveLReal a ha0 ha1 t)) := fun _ _ h ↦
  ((sub_snd_lt_sub_fst_iff_uv _ _).mp (curveLReal_horizCone ha0 ha1 h)).1

/-- Strict antitonicity of `vCoord ∘ curveLReal`. -/
theorem curveLReal_strictAnti_vCoord {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    StrictAnti (fun t ↦ vCoord (curveLReal a ha0 ha1 t)) := fun _ _ h ↦
  ((sub_snd_lt_sub_fst_iff_uv _ _).mp (curveLReal_horizCone ha0 ha1 h)).2

/-- Injectivity of `curveLReal`. -/
theorem injective_curveLReal {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Function.Injective (curveLReal a ha0 ha1) := fun _ _ heq ↦
  (curveLReal_strictMono_uCoord ha0 ha1).injective (congr_arg uCoord heq)

/-- Forward limit `(Real.pi, 0)` of `curveLReal t` as `t → +∞`. -/
theorem tendsto_curveLReal_atTop {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Filter.Tendsto (curveLReal a ha0 ha1) Filter.atTop (𝓝 (Real.pi, 0)) :=
  (curveLReal_spec ha0 ha1).2.2.2.2.1

/-- Backward limit `(0, 0)` of `curveLReal t` as `t → -∞`. -/
theorem tendsto_curveLReal_atBot {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Filter.Tendsto (curveLReal a ha0 ha1) Filter.atBot (𝓝 (0, 0)) :=
  (curveLReal_spec ha0 ha1).2.2.2.2.2.1

/-- Every point on `curveLReal` lies in `stableSet a (Real.pi, 0)`. -/
theorem curveLReal_mem_stableSet {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (t : ℝ) :
    curveLReal a ha0 ha1 t ∈ stableSet a (Real.pi, 0) := by
  rw [mem_stableSet_iff]
  refine (tendsto_curveLReal_atTop ha0 ha1).comp ?_ |>.congr fun n ↦
    (stepMap_iterate_curveLReal ha0 ha1 n t).symm
  rw [Filter.tendsto_atTop]
  intro b
  obtain ⟨N, hN⟩ := exists_nat_gt (b - t)
  exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ by
    have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith⟩

/-- Backward-orbit convergence of `curveLReal t` to `(0, 0)`. -/
theorem tendsto_stepHomeomorph_symm_iterate_curveLReal {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    (t : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (stepHomeomorph a ha0 ha1).symm^[n] (curveLReal a ha0 ha1 t))
      Filter.atTop (𝓝 (0, 0)) := by
  refine (tendsto_curveLReal_atBot ha0 ha1).comp ?_ |>.congr fun n ↦
    (stepHomeomorph_symm_iterate_curveLReal ha0 ha1 n t).symm
  rw [Filter.tendsto_atBot]
  intro b
  obtain ⟨N, hN⟩ := exists_nat_gt (t - b)
  exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ by
    have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith⟩

/-- Characterization of `stableSet a (Real.pi, 0)` inside `smallSquare1`. -/
theorem mem_smallSquare1_inter_stableSet_iff {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {z : ℝ × ℝ} (hz : z ∈ smallSquare1) :
    z ∈ stableSet a (Real.pi, 0) ↔
      z = (Real.pi, 0) ∨ z ∈ Set.range (curveLReal a ha0 ha1) := by
  constructor
  · intro hzs
    have hz0 : z ≠ (0, 0) := by
      intro h0
      have hfix0 : Function.IsFixedPt (stepMap a) (0, 0) := by
        simpa [fixedPtP0_zero_zero] using isFixedPt_stepMap_fixedPtP0 a 0 0
      have ht0 : Filter.Tendsto (fun n : ℕ ↦ (stepMap a)^[n] (0, 0)) Filter.atTop (𝓝 (0, 0)) :=
        Filter.Tendsto.congr (fun n ↦ (hfix0.iterate n).symm) tendsto_const_nhds
      have hpi0 : (Real.pi, (0 : ℝ)) = (0, 0) := tendsto_nhds_unique (h0 ▸ hzs) ht0
      exact Real.pi_pos.ne' (congr_arg Prod.fst hpi0)
    have hmem : ∀ n : ℕ, (stepMap a)^[n] z ∈ smallSquare1 := by
      by_contra hnot
      push Not at hnot
      classical
      let m := Nat.find hnot
      have hm_spec : (stepMap a)^[m] z ∉ smallSquare1 := Nat.find_spec hnot
      have hm_ne : m ≠ 0 := fun hm0 ↦ by
        rw [hm0, Function.iterate_zero_apply] at hm_spec; exact hm_spec hz
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
      have hk_mem : (stepMap a)^[k] z ∈ smallSquare1 := by
        by_contra hlt; exact absurd hlt (Nat.find_min hnot (by omega))
      let w := (stepMap a)^[k + 1] z
      have hw_nmem : w ∉ smallSquare1 := by simpa [w, hk] using hm_spec
      have hw_step : w = stepMap a ((stepMap a)^[k] z) := Function.iterate_succ_apply' _ _ _
      have hw_sq : w ∈ squareSet 1 0 :=
        hw_step ▸ mapsTo_stepMap_squareSet ha0 ha1 1 0 (smallSquare1_subset_squareSet hk_mem)
      rw [squareSet_one_zero_eq_union_smallSquares] at hw_sq
      have hw_ne_pi0 : w ≠ (Real.pi, 0) := fun h ↦ hw_nmem <| by
        rw [h, mem_smallSquare1_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [Real.pi_pos]
      have hshift : Filter.Tendsto (fun n : ℕ ↦ (stepMap a)^[n] w) Filter.atTop (𝓝 (Real.pi, 0)) :=
        ((Filter.tendsto_add_atTop_iff_nat (f := fun m ↦ (stepMap a)^[m] z) (k + 1)).mpr hzs).congr
          fun n ↦ by dsimp only [w]; exact Function.iterate_add_apply (stepMap a) n (k + 1) z
      rcases hw_sq with ((hw1 | hw2) | hw3) | hw4
      · exact hw_nmem hw1
      · have hpi := tendsto_nhds_unique hshift
          (tendsto_stepMap_iterate_smallSquare2 ha0 ha1 hw2 hw_ne_pi0)
        exact Real.pi_pos.ne' (congr_arg Prod.snd hpi).symm
      · have hpi := tendsto_nhds_unique hshift
          (tendsto_stepMap_iterate_smallSquare3 ha0 ha1 hw3 hw_ne_pi0)
        exact Real.pi_pos.ne' (by linarith [congr_arg Prod.snd hpi])
      · have hinter : w ∈ stepMap a '' smallSquare1 ∩ smallSquare4 :=
          ⟨⟨(stepMap a)^[k] z, hk_mem, hw_step.symm⟩, hw4⟩
        rw [stepMap_image_smallSquare1_inter_smallSquare4 ha0 ha1, Set.mem_singleton_iff] at hinter
        exact hw_ne_pi0 hinter
    exact (curveLReal_spec ha0 ha1).2.2.2.2.2.2 z hz hmem hz0
  · rintro (rfl | ⟨t, rfl⟩)
    · have hfix : Function.IsFixedPt (stepMap a) (Real.pi, 0) := isFixedPt_pi_zero a
      rw [mem_stableSet_iff]
      exact Filter.Tendsto.congr (fun n ↦ (hfix.iterate n).symm) tendsto_const_nhds
    · exact curveLReal_mem_stableSet ha0 ha1 t

/-- Exact characterization of `Set.range (curveLReal a ha0 ha1)` as
`interior smallSquare1 ∩ stableSet a (Real.pi, 0)`. -/
theorem curveLReal_range_eq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Set.range (curveLReal a ha0 ha1) = interior smallSquare1 ∩ stableSet a (Real.pi, 0) := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨curveLReal_mem_interior_smallSquare1 ha0 ha1 t, curveLReal_mem_stableSet ha0 ha1 t⟩
  · rintro ⟨hz_int, hz_st⟩
    have hpi : z ≠ (Real.pi, 0) := fun h ↦ by
      rw [h, mem_interior_smallSquare1_iff_uv, vCoord_apply] at hz_int
      linarith [hz_int.2.2.1]
    exact ((mem_smallSquare1_inter_stableSet_iff ha0 ha1
      (interior_subset hz_int)).mp hz_st).resolve_left hpi

/-- Compactified topological embedding `curveL : Set.Icc (0 : ℝ) 1 → ℝ × ℝ` representing the left
heteroclinic curve $\gamma^L$ connecting `(0, 0)` to `(Real.pi, 0)`. -/
@[expose] noncomputable def curveL (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6)
    (s : Set.Icc (0 : ℝ) 1) : ℝ × ℝ :=
  compactifyIcc (curveLReal a ha0 ha1) (0, 0) (Real.pi, 0) s

/-- Definitional equation for `curveL`. -/
lemma curveL_def (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) (s : Set.Icc (0 : ℝ) 1) :
    curveL a ha0 ha1 s = compactifyIcc (curveLReal a ha0 ha1) (0, 0) (Real.pi, 0) s := rfl

/-- Left endpoint of `curveL` is `(0, 0)`. -/
@[simp, grind =] theorem curveL_zero (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    curveL a ha0 ha1 ⟨0, le_rfl, zero_le_one⟩ = (0, 0) :=
  compactifyIcc_zero _ _ _

/-- Right endpoint of `curveL` is `(Real.pi, 0)`. -/
@[simp, grind =] theorem curveL_one (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    curveL a ha0 ha1 ⟨1, zero_le_one, le_rfl⟩ = (Real.pi, 0) :=
  compactifyIcc_one _ _ _

/-- Interior evaluation of `curveL` on `s.1 ∈ Set.Ioo 0 1`. -/
lemma curveL_of_mem_Ioo {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) {s : Set.Icc (0 : ℝ) 1}
    (hs : s.1 ∈ Set.Ioo (0 : ℝ) 1) :
    curveL a ha0 ha1 s = curveLReal a ha0 ha1 (unitIntervalEquivReal ⟨s.1, hs⟩) :=
  compactifyIcc_of_mem_Ioo _ _ _ hs

/-- Continuity of `curveL` on `[0, 1]`. -/
theorem continuous_curveL {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Continuous (curveL a ha0 ha1) :=
  continuous_compactifyIcc (continuous_curveLReal ha0 ha1)
    (tendsto_curveLReal_atBot ha0 ha1) (tendsto_curveLReal_atTop ha0 ha1)

/-- Strict monotonicity of `uCoord ∘ curveL` on `[0, 1]`. -/
theorem curveL_strictMono_uCoord {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    StrictMono (fun s ↦ uCoord (curveL a ha0 ha1 s)) :=
  strictMono_comp_compactifyIcc uCoord (curveLReal_strictMono_uCoord ha0 ha1)
    (fun t ↦ by
      have h := (mem_interior_smallSquare1_iff_uv _).mp
        (curveLReal_mem_interior_smallSquare1 ha0 ha1 t)
      simpa [uCoord_apply] using h.1)
    (fun t ↦ by
      have h := (mem_interior_smallSquare1_iff_uv _).mp
        (curveLReal_mem_interior_smallSquare1 ha0 ha1 t)
      simpa [uCoord_apply] using h.2.1)
    (by simp [uCoord_apply, Real.pi_pos])

/-- Strict antitonicity of `vCoord ∘ curveL` on `[0, 1]`. -/
theorem curveL_strictAnti_vCoord {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    StrictAnti (fun s ↦ vCoord (curveL a ha0 ha1 s)) :=
  strictAnti_comp_compactifyIcc vCoord (curveLReal_strictAnti_vCoord ha0 ha1)
    (fun t ↦ by
      have h := (mem_interior_smallSquare1_iff_uv _).mp
        (curveLReal_mem_interior_smallSquare1 ha0 ha1 t)
      simpa [vCoord_apply] using h.2.2.2)
    (fun t ↦ by
      have h := (mem_interior_smallSquare1_iff_uv _).mp
        (curveLReal_mem_interior_smallSquare1 ha0 ha1 t)
      simpa [vCoord_apply] using h.2.2.1)
    (by simp [vCoord_apply, Real.pi_pos])

/-- Injectivity of `curveL`. -/
theorem injective_curveL {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Function.Injective (curveL a ha0 ha1) := fun _ _ heq ↦
  (curveL_strictMono_uCoord ha0 ha1).injective (congr_arg uCoord heq)

/-- `curveL` is a topological embedding of `[0, 1]` into `ℝ × ℝ`. -/
theorem isEmbedding_curveL {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Topology.IsEmbedding (curveL a ha0 ha1) :=
  ((continuous_curveL ha0 ha1).isClosedEmbedding (injective_curveL ha0 ha1)).isEmbedding

/-- Every interior parameter point `s ∈ (0, 1)` of `curveL` lies in `interior smallSquare1`. -/
theorem curveL_Ioo_mem_interior_smallSquare1 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {s : Set.Icc (0 : ℝ) 1} (hs : s.1 ∈ Set.Ioo (0 : ℝ) 1) :
    curveL a ha0 ha1 s ∈ interior smallSquare1 := by
  rw [curveL_of_mem_Ioo ha0 ha1 hs]
  exact curveLReal_mem_interior_smallSquare1 ha0 ha1 _

/-- Every point on `curveL` lies in `smallSquare1`. -/
theorem curveL_mem_smallSquare1 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    (s : Set.Icc (0 : ℝ) 1) : curveL a ha0 ha1 s ∈ smallSquare1 :=
  compactifyIcc_mem_of_subset
    (by rw [mem_smallSquare1_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [Real.pi_pos])
    (by rw [mem_smallSquare1_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [Real.pi_pos])
    (fun t ↦ interior_subset (curveLReal_mem_interior_smallSquare1 ha0 ha1 t)) s

/-- Exact image of `curveL`. -/
theorem range_curveL {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Set.range (curveL a ha0 ha1) =
      insert (0, 0) (insert (Real.pi, 0) (Set.range (curveLReal a ha0 ha1))) :=
  range_compactifyIcc _ _ _

end StableSetAndLeftHeteroclinic

end Papers.arxiv_2405_06585
