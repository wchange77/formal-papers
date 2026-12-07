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

public import Papers.arxiv_2405_06585.Heteroclinics

import PaperLib.Dynamics.Hyperbolic.LocalInvariantManifold

/-!
# Huygens Synchronization of Three Aligned Clocks: Unstable Heteroclinics $\gamma^U$ and $\gamma^D$

Formalization of Theorem 10 (`\label{Thm: Main2}`) and Corollary 13 in Section 4 (*The study of the
dynamics restricted to $S_{10}$*) of *Huygens Synchronization of Three Aligned Clocks*
(`arXiv:2405.06585`, `BuescuDanielloOliveiraSubimission.tex`,
lines 996–999, 1360–1409):

1. **Backward unstable sets**: `unstableSet`, backward and forward step invariance, and image
   transfer under equivariant homeomorphisms.
2. **Positivity on `smallSquare2`**: nonnegativity and interior strict positivity of
   `(x, y) ↦ phiMap y x` on `smallSquare2`, showing that `stepMap a` increases the second
   coordinate strictly on `interior smallSquare2`.
3. **Upward unstable heteroclinic curve $\gamma^U$**: construction of the real-parameterized
   flow-conjugate curve `curveUReal` and compactified topological embedding
   `curveU : Set.Icc (0 : ℝ) 1 → ℝ × ℝ` connecting `(π, 0)` to `(π, π)` inside
   `interior smallSquare2`, via `Dynamics.exists_localUnstableGraph_at`, together with the exact
   characterization of `smallSquare2 ∩ unstableSet a ha0 ha1 (π, 0)`.
4. **Downward unstable heteroclinic curve $\gamma^D$**: symmetric curve `curveDReal` and
   compactified embedding `curveD` obtained via `centerRotSymm`, connecting `(π, 0)` to `(π, -π)`
   inside `interior smallSquare3`, and exact characterization of
   `smallSquare3 ∩ unstableSet a ha0 ha1 (π, 0)`.
5. **Attraction basins**: `interior smallSquare2 ⊆ stableSet a (π, π)` and
   `interior smallSquare3 ⊆ stableSet a (π, -π)`.

## Main declarations

- `Papers.arxiv_2405_06585.unstableSet`,
  `Papers.arxiv_2405_06585.mem_unstableSet_stepHomeomorph_symm_iff`,
  `Papers.arxiv_2405_06585.mem_unstableSet_stepMap_iff`,
  `Papers.arxiv_2405_06585.stepMap_image_unstableSet`,
  `Papers.arxiv_2405_06585.equivariant_image_unstableSet`
- `Papers.arxiv_2405_06585.phiMap_snd_nonneg_on_smallSquare2`,
  `Papers.arxiv_2405_06585.phiMap_snd_pos_on_interior_smallSquare2`,
  `Papers.arxiv_2405_06585.stepMap_snd_gt_on_interior_smallSquare2`
- `Papers.arxiv_2405_06585.curveUReal`,
  `Papers.arxiv_2405_06585.curveUReal_add_one`,
  `Papers.arxiv_2405_06585.curveUReal_mem_interior_smallSquare2`,
  `Papers.arxiv_2405_06585.tendsto_curveUReal_atBot`,
  `Papers.arxiv_2405_06585.tendsto_curveUReal_atTop`,
  `Papers.arxiv_2405_06585.mem_smallSquare2_inter_unstableSet_iff`,
  `Papers.arxiv_2405_06585.curveUReal_range_eq`
- `Papers.arxiv_2405_06585.curveU`,
  `Papers.arxiv_2405_06585.isEmbedding_curveU`,
  `Papers.arxiv_2405_06585.curveU_zero`,
  `Papers.arxiv_2405_06585.curveU_one`,
  `Papers.arxiv_2405_06585.range_curveU`
- `Papers.arxiv_2405_06585.curveDReal`,
  `Papers.arxiv_2405_06585.curveDReal_add_one`,
  `Papers.arxiv_2405_06585.curveDReal_mem_interior_smallSquare3`,
  `Papers.arxiv_2405_06585.mem_smallSquare3_inter_unstableSet_iff`,
  `Papers.arxiv_2405_06585.curveD`,
  `Papers.arxiv_2405_06585.isEmbedding_curveD`,
  `Papers.arxiv_2405_06585.curveD_zero`,
  `Papers.arxiv_2405_06585.curveD_one`,
  `Papers.arxiv_2405_06585.range_curveD`
- `Papers.arxiv_2405_06585.interior_smallSquare2_subset_stableSet`,
  `Papers.arxiv_2405_06585.interior_smallSquare3_subset_stableSet`

## Source correspondence

`BuescuDanielloOliveiraSubimission.tex` (Section 4):
Lines 996–999 (`\label{Thm: Main2}`), lines 1360–1409.
-/

public section

namespace Papers.arxiv_2405_06585

open scoped Topology NNReal

section UnstableSet

/-- Backward unstable set $W^u(z^*)$ of `zStar` under `(stepHomeomorph a ha0 ha1).symm`. -/
@[expose] def unstableSet (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) (zStar : ℝ × ℝ) :
    Set (ℝ × ℝ) :=
  {z : ℝ × ℝ |
    Filter.Tendsto (fun n : ℕ ↦ (stepHomeomorph a ha0 ha1).symm^[n] z) Filter.atTop (𝓝 zStar)}

/-- Definitional equation for `unstableSet`. -/
lemma unstableSet_def (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) (zStar : ℝ × ℝ) :
    unstableSet a ha0 ha1 zStar =
      {z : ℝ × ℝ |
        Filter.Tendsto (fun n : ℕ ↦ (stepHomeomorph a ha0 ha1).symm^[n] z) Filter.atTop
          (𝓝 zStar)} := rfl

/-- Membership characterization for `unstableSet`. -/
@[simp, grind =] lemma mem_unstableSet_iff (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6)
    (zStar z : ℝ × ℝ) :
    z ∈ unstableSet a ha0 ha1 zStar ↔
      Filter.Tendsto (fun n : ℕ ↦ (stepHomeomorph a ha0 ha1).symm^[n] z) Filter.atTop
        (𝓝 zStar) := Iff.rfl

/-- Backward step invariance of `unstableSet` membership. -/
@[grind =] theorem mem_unstableSet_stepHomeomorph_symm_iff (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6)
    (zStar z : ℝ × ℝ) :
    (stepHomeomorph a ha0 ha1).symm z ∈ unstableSet a ha0 ha1 zStar ↔
      z ∈ unstableSet a ha0 ha1 zStar := by
  simp only [mem_unstableSet_iff,
    ← Function.iterate_succ_apply (stepHomeomorph a ha0 ha1).symm, Nat.succ_eq_add_one]
  exact Filter.tendsto_add_atTop_iff_nat
    (f := fun n ↦ (stepHomeomorph a ha0 ha1).symm^[n] z) 1

/-- Forward step invariance of `unstableSet` membership. -/
@[grind =] theorem mem_unstableSet_stepMap_iff (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6)
    (zStar z : ℝ × ℝ) :
    stepMap a z ∈ unstableSet a ha0 ha1 zStar ↔ z ∈ unstableSet a ha0 ha1 zStar := by
  have h := mem_unstableSet_stepHomeomorph_symm_iff a ha0 ha1 zStar (stepMap a z)
  rw [stepHomeomorph_symm_apply_stepMap] at h
  exact h.symm

/-- Strong invariance of `unstableSet a ha0 ha1 zStar` under `stepMap a`. -/
theorem stepMap_image_unstableSet {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (zStar : ℝ × ℝ) :
    stepMap a '' unstableSet a ha0 ha1 zStar = unstableSet a ha0 ha1 zStar := by
  have hpre : stepMap a ⁻¹' unstableSet a ha0 ha1 zStar = unstableSet a ha0 ha1 zStar :=
    Set.ext fun z ↦ mem_unstableSet_stepMap_iff a ha0 ha1 zStar z
  calc stepMap a '' unstableSet a ha0 ha1 zStar
      = stepMap a '' (stepMap a ⁻¹' unstableSet a ha0 ha1 zStar) := by rw [hpre]
    _ = unstableSet a ha0 ha1 zStar :=
        Set.image_preimage_eq (unstableSet a ha0 ha1 zStar) (bijective_stepMap ha0 ha1).surjective

/-- An equivariant homeomorphism `Φ` maps `unstableSet a ha0 ha1 zStar` onto
`unstableSet a ha0 ha1 (Φ zStar)`. -/
theorem equivariant_image_unstableSet {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {Φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hcomm : ∀ z, stepMap a (Φ z) = Φ (stepMap a z))
    (zStar : ℝ × ℝ) :
    Φ '' unstableSet a ha0 ha1 zStar = unstableSet a ha0 ha1 (Φ zStar) := by
  have hsymm_comm : ∀ z, (stepHomeomorph a ha0 ha1).symm (Φ z) =
      Φ ((stepHomeomorph a ha0 ha1).symm z) := fun z ↦ by
    apply (stepHomeomorph a ha0 ha1).injective
    rw [Homeomorph.apply_symm_apply, stepHomeomorph_apply, hcomm, stepMap_stepHomeomorph_symm]
  have hsymm_comm_inv : ∀ z, (stepHomeomorph a ha0 ha1).symm (Φ.symm z) =
      Φ.symm ((stepHomeomorph a ha0 ha1).symm z) := fun z ↦
    Φ.injective (by rw [Φ.apply_symm_apply, ← hsymm_comm, Φ.apply_symm_apply])
  ext w
  rw [Φ.image_eq_preimage_symm, Set.mem_preimage, mem_unstableSet_iff, mem_unstableSet_iff]
  constructor
  · intro ht; simpa [Φ.apply_symm_apply] using equivariant_tendsto_iterate hsymm_comm ht
  · intro ht; simpa [Φ.symm_apply_apply] using equivariant_tendsto_iterate hsymm_comm_inv ht

end UnstableSet

section PhiMapSndPositivity

private lemma phiMap_snd_eq_two_mul_sin_half_cos_half_add_sin (z : ℝ × ℝ) :
    phiMap z.2 z.1 = 2 * Real.sin (uCoord z / 2) * Real.cos (vCoord z / 2) + Real.sin z.2 := by
  rw [phiMap_def, show 2 * Real.sin z.2 + Real.sin z.1 = (Real.sin z.2 + Real.sin z.1) +
      Real.sin z.2 by ring, Real.sin_add_sin, uCoord_def, vCoord_def]
  rw [show (z.2 + z.1) / 2 = (z.1 + z.2) / 2 by ring]

private lemma sin_half_cos_half_nonneg_on_smallSquare2 {z : ℝ × ℝ} (hz : z ∈ smallSquare2) :
    0 ≤ Real.sin (uCoord z / 2) ∧ 0 ≤ Real.cos (vCoord z / 2) := by
  rw [mem_smallSquare2_iff_uv] at hz
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith),
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])⟩

/-- Nonnegativity of `phiMap z.2 z.1` throughout `smallSquare2`. -/
theorem phiMap_snd_nonneg_on_smallSquare2 {z : ℝ × ℝ} (hz : z ∈ smallSquare2) :
    0 ≤ phiMap z.2 z.1 := by
  rw [phiMap_snd_eq_two_mul_sin_half_cos_half_add_sin]
  obtain ⟨hsinu, hcosv⟩ := sin_half_cos_half_nonneg_on_smallSquare2 hz
  rw [mem_smallSquare2_iff_uv] at hz
  have hsiny : 0 ≤ Real.sin z.2 := Real.sin_nonneg_of_nonneg_of_le_pi
    (by rw [snd_eq_uCoord_add_vCoord]; linarith) (by rw [snd_eq_uCoord_add_vCoord]; linarith)
  positivity

/-- Strict positivity of `phiMap z.2 z.1` on `interior smallSquare2`. -/
theorem phiMap_snd_pos_on_interior_smallSquare2 {z : ℝ × ℝ} (hz : z ∈ interior smallSquare2) :
    0 < phiMap z.2 z.1 := by
  rw [phiMap_snd_eq_two_mul_sin_half_cos_half_add_sin]
  obtain ⟨hsinu, hcosv⟩ := sin_half_cos_half_nonneg_on_smallSquare2 (interior_subset hz)
  rw [mem_interior_smallSquare2_iff_uv] at hz
  have hsiny : 0 < Real.sin z.2 := Real.sin_pos_of_pos_of_lt_pi
    (by rw [snd_eq_uCoord_add_vCoord]; linarith) (by rw [snd_eq_uCoord_add_vCoord]; linarith)
  linarith [mul_nonneg (mul_nonneg zero_le_two hsinu) hcosv]

/-- On `interior smallSquare2`, `stepMap a` moves strictly upward for `0 < a`. -/
theorem stepMap_snd_gt_on_interior_smallSquare2 {a : ℝ} (ha0 : 0 < a) {z : ℝ × ℝ}
    (hz : z ∈ interior smallSquare2) : z.2 < (stepMap a z).2 := by
  rw [stepMap_snd, fMap_eq_add_mul_phiMap, lt_add_iff_pos_right]
  exact mul_pos ha0 (phiMap_snd_pos_on_interior_smallSquare2 hz)

end PhiMapSndPositivity

section UnstableHeteroclinicConstruction

private lemma sqrt3_bounds : 17 / 10 < Real.sqrt 3 ∧ Real.sqrt 3 < 7 / 4 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  exact ⟨by nlinarith, by nlinarith⟩

private lemma isFixedPt_pi_pi (a : ℝ) : stepMap a (Real.pi, Real.pi) = (Real.pi, Real.pi) := by
  have h := isFixedPt_stepMap_fixedPtP3 a 0 0; rwa [fixedPtP3_zero_zero] at h

private lemma centerRotSymm_pi_zero : centerRotSymm (Real.pi, 0) = (Real.pi, 0) :=
  Prod.ext (by simp; ring) (by simp)

private lemma centerRotSymm_pi_pi : centerRotSymm (Real.pi, Real.pi) = (Real.pi, -Real.pi) :=
  Prod.ext (by simp; ring) (by simp)

private lemma centerRotSymm_invol (z : ℝ × ℝ) : centerRotSymm (centerRotSymm z) = z :=
  Prod.ext (by simp) (by simp)

private lemma neg_conj_iterate (T : ℝ → ℝ) (m : ℕ) (x : ℝ) :
    (fun t ↦ -T (-t))^[m] x = -(T^[m] (-x)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; simp

private lemma tendsto_atTop_of_squeeze {α : ℝ → ℝ} {l u : ℕ → ℝ} {L : ℝ}
    (hl : Filter.Tendsto l Filter.atTop (𝓝 L)) (hu : Filter.Tendsto u Filter.atTop (𝓝 L))
    (hsq : ∀ (n : ℕ) (t : ℝ), (n : ℝ) ≤ t → t < (n : ℝ) + 1 → l n ≤ α t ∧ α t ≤ u n) :
    Filter.Tendsto α Filter.atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hl) ε hε
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hu) ε hε
  rw [Filter.eventually_atTop]; refine ⟨(max N0 N1 : ℕ), fun t ht ↦ ?_⟩
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Int.floor_nonneg.mpr ((Nat.cast_nonneg _).trans ht))
  have hnt : (n : ℝ) ≤ t := by exact_mod_cast hn ▸ Int.floor_le t
  have htn1 : t < (n : ℝ) + 1 := by
    have h := Int.lt_floor_add_one t; rw [hn, Int.cast_natCast] at h; exact h
  have hn_ge : max N0 N1 ≤ n := by
    have hle : ((max N0 N1 : ℕ) : ℤ) ≤ Int.floor t := Int.le_floor.mpr (by exact_mod_cast ht)
    omega
  obtain ⟨hlo, hhi⟩ := hsq n t hnt htn1
  have ha := hN0 n (hn_ge.trans' (le_max_left _ _))
  have hb := hN1 n (hn_ge.trans' (le_max_right _ _))
  rw [Real.dist_eq, abs_lt] at ha hb ⊢; exact ⟨by linarith, by linarith⟩

private lemma smallSquare2_tendsto_pi_zero_bwd {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {z : ℝ × ℝ} (hz : z ∈ smallSquare2)
    (hmem : ∀ n : ℕ, (stepHomeomorph a ha0 ha1).symm^[n] z ∈ smallSquare2)
    (hzpi : z ≠ (Real.pi, Real.pi)) :
    Filter.Tendsto (fun n : ℕ ↦ (stepHomeomorph a ha0 ha1).symm^[n] z) Filter.atTop
      (𝓝 (Real.pi, 0)) := by
  let g : (ℝ × ℝ) → (ℝ × ℝ) := (stepHomeomorph a ha0 ha1).symm
  have hu_anti : Antitone (fun n : ℕ ↦ uCoord (g^[n] z)) :=
    antitone_nat_of_succ_le fun n ↦ Function.iterate_succ_apply' g n z ▸ by
      have hle := uCoord_le_uCoord_stepMap_on_smallSquare2 ha0.le (hmem (n + 1))
      rwa [Function.iterate_succ_apply' g n z, stepMap_stepHomeomorph_symm] at hle
  have hv_anti : Antitone (fun n : ℕ ↦ vCoord (g^[n] z)) :=
    antitone_nat_of_succ_le fun n ↦ Function.iterate_succ_apply' g n z ▸ by
      have hle := vCoord_le_vCoord_stepMap_on_smallSquare2 ha0.le (hmem (n + 1))
      rwa [Function.iterate_succ_apply' g n z, stepMap_stepHomeomorph_symm] at hle
  have hu_bdd : BddBelow (Set.range fun n : ℕ ↦ uCoord (g^[n] z)) :=
    ⟨Real.pi, Set.forall_mem_range.mpr fun n ↦ ((mem_smallSquare2_iff_uv _).mp (hmem n)).1⟩
  have hv_bdd : BddBelow (Set.range fun n : ℕ ↦ vCoord (g^[n] z)) :=
    ⟨-Real.pi, Set.forall_mem_range.mpr fun n ↦ ((mem_smallSquare2_iff_uv _).mp (hmem n)).2.2.1⟩
  let u' := ⨅ n : ℕ, uCoord (g^[n] z); let v' := ⨅ n : ℕ, vCoord (g^[n] z)
  let zStar : ℝ × ℝ := ((u' - v') / 2, (u' + v') / 2)
  have ht : Filter.Tendsto (fun n : ℕ ↦ g^[n] z) Filter.atTop (𝓝 zStar) :=
    ((((tendsto_atTop_ciInf hu_anti hu_bdd).sub (tendsto_atTop_ciInf hv_anti hv_bdd)).div_const
      2).congr fun n ↦ (fst_eq_uCoord_sub_vCoord _).symm).prodMk_nhds
      ((((tendsto_atTop_ciInf hu_anti hu_bdd).add (tendsto_atTop_ciInf hv_anti hv_bdd)).div_const
        2).congr fun n ↦ (snd_eq_uCoord_add_vCoord _).symm)
  have hstar_mem : zStar ∈ smallSquare2 :=
    isClosed_smallSquare2.mem_of_tendsto ht (Filter.Eventually.of_forall hmem)
  have hshift : Filter.Tendsto (fun n : ℕ ↦ g (g^[n] z)) Filter.atTop (𝓝 zStar) :=
    ((Filter.tendsto_add_atTop_iff_nat 1).mpr ht).congr fun n ↦
      Function.iterate_succ_apply' g n z
  have hstar_fix_g : g zStar = zStar :=
    tendsto_nhds_unique ((stepHomeomorph a ha0 ha1).continuous_invFun.continuousAt.tendsto.comp ht)
      hshift
  have hstar_fix : Function.IsFixedPt (stepMap a) zStar := by
    change stepMap a zStar = zStar
    conv_lhs => rw [← hstar_fix_g]
    exact stepMap_stepHomeomorph_symm a ha0 ha1 zStar
  have hstar_ne : zStar ≠ (Real.pi, Real.pi) := fun hpi ↦ by
    have hle_u : u' ≤ uCoord z := ciInf_le hu_bdd 0
    have hle_v : v' ≤ vCoord z := ciInf_le hv_bdd 0
    have hz_uv := (mem_smallSquare2_iff_uv z).mp hz
    have hu'2 : u' = 2 * Real.pi := by
      have hu_star : uCoord zStar = u' := by simp [zStar, uCoord_apply]; ring
      rw [← hu_star, hpi, uCoord_apply]; ring
    have hv'0 : v' = 0 := by
      have hv_star : vCoord zStar = v' := by simp [zStar, vCoord_apply]; ring
      rw [← hv_star, hpi, vCoord_apply]; ring
    have hu2 : uCoord z = 2 * Real.pi := le_antisymm hz_uv.2.1 (by linarith [hle_u, hu'2])
    have hv0 : vCoord z = 0 := le_antisymm hz_uv.2.2.2 (by linarith [hle_v, hv'0])
    exact hzpi (Prod.ext (by rw [fst_eq_uCoord_sub_vCoord, hu2, hv0]; ring)
      (by rw [snd_eq_uCoord_add_vCoord, hu2, hv0]; ring))
  rwa [(isFixedPt_stepMap_mem_smallSquare2 ha0.ne' hstar_mem hstar_fix).resolve_right hstar_ne]
    at ht

private lemma vertCone_iterate_smallSquare2 {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 6)
    {z₁ z₂ : ℝ × ℝ} (hz₁ : z₁ ∈ smallSquare2) (hz₂ : z₂ ∈ smallSquare2)
    (hy : z₁.2 < z₂.2) (hcone : |z₁.1 - z₂.1| < z₂.2 - z₁.2) (k : ℕ) :
    ((stepMap a)^[k] z₁).2 < ((stepMap a)^[k] z₂).2 ∧
      |((stepMap a)^[k] z₁).1 - ((stepMap a)^[k] z₂).1| <
        ((stepMap a)^[k] z₂).2 - ((stepMap a)^[k] z₁).2 := by
  have hind : ∀ m : ℕ,
      (stepMap a)^[m] z₁ ∈ smallSquare2 ∧ (stepMap a)^[m] z₂ ∈ smallSquare2 ∧
      ((stepMap a)^[m] z₁).2 < ((stepMap a)^[m] z₂).2 ∧
      |((stepMap a)^[m] z₁).1 - ((stepMap a)^[m] z₂).1| <
        ((stepMap a)^[m] z₂).2 - ((stepMap a)^[m] z₁).2 := fun m ↦ by
    induction m with
    | zero => exact ⟨hz₁, hz₂, hy, hcone⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine ⟨mapsTo_stepMap_smallSquare2 ha0 ha1 ih.1,
        mapsTo_stepMap_smallSquare2 ha0 ha1 ih.2.1,
        stepMap_preserves_strictVertOrder_on_smallSquare2 ha0 ha1
          ih.1 ih.2.1 ih.2.2.1 ih.2.2.2⟩
  exact ⟨(hind k).2.2.1, (hind k).2.2.2⟩

private lemma uv_iterate_mono_on_smallSquare2 {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 6)
    {z₁ z₂ : ℝ × ℝ} (hz₁ : z₁ ∈ smallSquare2) (hz₂ : z₂ ∈ smallSquare2)
    (hu : uCoord z₁ ≤ uCoord z₂) (hv : vCoord z₁ ≤ vCoord z₂) (k : ℕ) :
    uCoord ((stepMap a)^[k] z₁) ≤ uCoord ((stepMap a)^[k] z₂) ∧
      vCoord ((stepMap a)^[k] z₁) ≤ vCoord ((stepMap a)^[k] z₂) := by
  have hind : ∀ m : ℕ,
      (stepMap a)^[m] z₁ ∈ smallSquare2 ∧ (stepMap a)^[m] z₂ ∈ smallSquare2 ∧
      uCoord ((stepMap a)^[m] z₁) ≤ uCoord ((stepMap a)^[m] z₂) ∧
      vCoord ((stepMap a)^[m] z₁) ≤ vCoord ((stepMap a)^[m] z₂) := fun m ↦ by
    induction m with
    | zero => exact ⟨hz₁, hz₂, hu, hv⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine ⟨mapsTo_stepMap_smallSquare2 ha0 ha1 ih.1,
        mapsTo_stepMap_smallSquare2 ha0 ha1 ih.2.1,
        stepMap_uv_mono_on_topHalf ha0 ha1 (Or.inr ih.1) (Or.inr ih.2.1) ih.2.2.1 ih.2.2.2⟩
  exact ⟨(hind k).2.2.1, (hind k).2.2.2⟩

private noncomputable def p2UnstableGraphPt (σ : ℝ → ℝ) (y : ℝ) : ℝ × ℝ :=
  (Real.pi, 0) + p2SplitEquiv (σ y, y)

private noncomputable def p2UnstableReturn (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6)
    (σ : ℝ → ℝ) (y : ℝ) : ℝ :=
  (p2SplitEquiv.symm ((stepHomeomorph a ha0 ha1).symm (p2UnstableGraphPt σ y) - (Real.pi, 0))).2

private lemma p2UnstableGraph_properties {σ : ℝ → ℝ} {r₀ : ℝ} (hr₀_pi : r₀ ≤ Real.pi / 12)
    (hσ0 : σ 0 = 0) (hσ_lip : ∀ y₁ y₂ : ℝ, y₁ ≤ y₂ → |σ y₂ - σ y₁| ≤ (1 / 10) * (y₂ - y₁)) :
    p2UnstableGraphPt σ 0 = (Real.pi, 0) ∧
      (∀ y₁ y₂ : ℝ, y₁ < y₂ →
        (p2UnstableGraphPt σ y₁).2 < (p2UnstableGraphPt σ y₂).2 ∧
          |(p2UnstableGraphPt σ y₁).1 - (p2UnstableGraphPt σ y₂).1| <
            (p2UnstableGraphPt σ y₂).2 - (p2UnstableGraphPt σ y₁).2) ∧
      (∀ y ∈ Set.Ioc 0 r₀, p2UnstableGraphPt σ y ∈ interior smallSquare2) ∧
      (∀ y ∈ Set.Ico (-r₀) 0, p2UnstableGraphPt σ y ∈ interior smallSquare3) := by
  have hzero : p2UnstableGraphPt σ 0 = (Real.pi, 0) := by
    change (Real.pi, 0) + p2SplitEquiv (σ 0, 0) = (Real.pi, 0)
    have hz : ((0 : ℝ), (0 : ℝ)) = 0 := rfl
    rw [hσ0, hz, map_zero, add_zero]
  have hcone : ∀ y₁ y₂ : ℝ, y₁ < y₂ →
      (p2UnstableGraphPt σ y₁).2 < (p2UnstableGraphPt σ y₂).2 ∧
        |(p2UnstableGraphPt σ y₁).1 - (p2UnstableGraphPt σ y₂).1| <
          (p2UnstableGraphPt σ y₂).2 - (p2UnstableGraphPt σ y₁).2 := by
    intro y₁ y₂ hlt
    obtain ⟨h17, h74⟩ := sqrt3_bounds; obtain ⟨hd1, hd2⟩ := abs_le.mp (hσ_lip y₁ y₂ hlt.le)
    obtain ⟨hx1, hy1, _, _⟩ := p2Graph_coords (σ y₁) y₁
    obtain ⟨hx2, hy2, _, _⟩ := p2Graph_coords (σ y₂) y₂
    have hdy : 0 < y₂ - y₁ := sub_pos.mpr hlt
    have hfst : (p2UnstableGraphPt σ y₂).1 - (p2UnstableGraphPt σ y₁).1 =
        (2 + Real.sqrt 3) * (σ y₂ - σ y₁) + (2 - Real.sqrt 3) * (y₂ - y₁) := by
      dsimp [p2UnstableGraphPt] at *; linarith
    have hsnd : (p2UnstableGraphPt σ y₂).2 - (p2UnstableGraphPt σ y₁).2 =
        (σ y₂ - σ y₁) + (y₂ - y₁) := by dsimp [p2UnstableGraphPt] at *; linarith
    have hb1 : (2 + Real.sqrt 3) * (σ y₂ - σ y₁) ≤ (3 / 8) * (y₂ - y₁) := by nlinarith
    have hb2 : -((3 / 8) * (y₂ - y₁)) ≤ (2 + Real.sqrt 3) * (σ y₂ - σ y₁) := by nlinarith
    have hb3 : (2 - Real.sqrt 3) * (y₂ - y₁) ≤ (3 / 10) * (y₂ - y₁) := by nlinarith
    have hb4 : 0 ≤ (2 - Real.sqrt 3) * (y₂ - y₁) := by nlinarith
    have habs : |(p2UnstableGraphPt σ y₁).1 - (p2UnstableGraphPt σ y₂).1| ≤
        (27 / 40) * (y₂ - y₁) := by rw [abs_sub_comm, hfst, abs_le]; constructor <;> linarith
    exact ⟨by linarith, by linarith⟩
  have hterm : ∀ t : ℝ, 0 < t → ∀ s : ℝ, |s| ≤ (1 / 10) * t →
      (5 / 4) * t ≤ (3 - Real.sqrt 3) * t ∧ (3 - Real.sqrt 3) * t ≤ (13 / 10) * t ∧
      |(3 + Real.sqrt 3) * s| ≤ (19 / 40) * t ∧
      (7 / 10) * t ≤ (Real.sqrt 3 - 1) * t ∧ (Real.sqrt 3 - 1) * t ≤ (3 / 4) * t ∧
      |(1 + Real.sqrt 3) * s| ≤ (11 / 40) * t := by
    intro t ht s hs
    obtain ⟨h17, h74⟩ := sqrt3_bounds; obtain ⟨hs1, hs2⟩ := abs_le.mp hs
    refine ⟨by nlinarith, by nlinarith, abs_le.mpr ⟨by nlinarith, by nlinarith⟩,
      by nlinarith, by nlinarith, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩
  have hs2 : ∀ y ∈ Set.Ioc 0 r₀, p2UnstableGraphPt σ y ∈ interior smallSquare2 := fun y hy ↦ by
    obtain ⟨hu1, hu2, hsu, hv1, hv2, hsv⟩ :=
      hterm y hy.1 (σ y) (by simpa [hσ0] using hσ_lip 0 y hy.1.le)
    obtain ⟨_, _⟩ := abs_le.mp hsu; obtain ⟨_, _⟩ := abs_le.mp hsv
    obtain ⟨_, _, hu, hv⟩ := p2Graph_coords (σ y) y
    have hy_pi : y ≤ Real.pi / 12 := hy.2.trans hr₀_pi
    rw [mem_interior_smallSquare2_iff_uv]; dsimp only [p2UnstableGraphPt]; rw [hu, hv]
    exact ⟨by linarith [hy.1], by linarith [Real.pi_pos],
      by linarith [hy.1], by linarith [Real.pi_pos]⟩
  have hs3 : ∀ y ∈ Set.Ico (-r₀) 0, p2UnstableGraphPt σ y ∈ interior smallSquare3 := fun y hy ↦ by
    obtain ⟨hu1, hu2, hsu, hv1, hv2, hsv⟩ :=
      hterm (-y) (neg_pos.mpr hy.2) (σ y) (by simpa [hσ0] using hσ_lip y 0 hy.2.le)
    obtain ⟨_, _⟩ := abs_le.mp hsu; obtain ⟨_, _⟩ := abs_le.mp hsv
    obtain ⟨_, _, hu, hv⟩ := p2Graph_coords (σ y) y
    have hy_pi : -y ≤ Real.pi / 12 := by linarith [hy.1, hr₀_pi]
    rw [mem_interior_smallSquare3_iff_uv]; dsimp only [p2UnstableGraphPt]; rw [hu, hv]
    have hy_neg1 : (3 - Real.sqrt 3) * y = -((3 - Real.sqrt 3) * -y) := by ring
    have hy_neg2 : (Real.sqrt 3 - 1) * y = -((Real.sqrt 3 - 1) * -y) := by ring
    exact ⟨by linarith [Real.pi_pos, hy.2], by linarith [hy.2],
      by linarith [Real.pi_pos, hy.2], by linarith [hy.2]⟩
  exact ⟨hzero, hcone, hs2, hs3⟩

private lemma p2UnstableReturn_properties {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {σ : ℝ → ℝ} {r μ r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ r) (hμ1 : 1 < μ)
    (hσ_cont : Continuous σ)
    (horbit_σ : ∀ y : ℝ, ‖y‖ ≤ r → (σ y, y) ∈ Metric.closedBall (0 : ℝ × ℝ) r ∧
      ∃ yseq : ℕ → ℝ, yseq 0 = y ∧ (∀ n : ℕ, ‖yseq n‖ ≤ μ⁻¹ ^ n * ‖y‖) ∧
      ∀ n : ℕ, stepMap a (p2UnstableGraphPt σ (yseq (n + 1))) = p2UnstableGraphPt σ (yseq n))
    (hg_zero : p2UnstableGraphPt σ 0 = (Real.pi, 0))
    (hg_cone : ∀ y₁ y₂ : ℝ, y₁ < y₂ →
      (p2UnstableGraphPt σ y₁).2 < (p2UnstableGraphPt σ y₂).2)
    (hg_s2 : ∀ y ∈ Set.Ioc 0 r₀, p2UnstableGraphPt σ y ∈ interior smallSquare2)
    (hg_s3 : ∀ y ∈ Set.Ico (-r₀) 0, p2UnstableGraphPt σ y ∈ interior smallSquare3) :
    Continuous (p2UnstableReturn a ha0 ha1 σ) ∧ p2UnstableReturn a ha0 ha1 σ 0 = 0 ∧
      StrictMonoOn (p2UnstableReturn a ha0 ha1 σ) (Set.Icc 0 r₀) ∧
      (∀ y ∈ Set.Ioc 0 r₀,
        (stepHomeomorph a ha0 ha1).symm (p2UnstableGraphPt σ y) =
          p2UnstableGraphPt σ (p2UnstableReturn a ha0 ha1 σ y) ∧
        0 < p2UnstableReturn a ha0 ha1 σ y ∧ p2UnstableReturn a ha0 ha1 σ y < y ∧
        |p2UnstableReturn a ha0 ha1 σ y| ≤ μ⁻¹ * |y|) ∧
      (∀ (n : ℕ) {y : ℝ}, y ∈ Set.Ioc 0 r₀ →
        (p2UnstableReturn a ha0 ha1 σ)^[n] y ∈ Set.Ioc 0 r₀ ∧
        (stepHomeomorph a ha0 ha1).symm^[n] (p2UnstableGraphPt σ y) =
          p2UnstableGraphPt σ ((p2UnstableReturn a ha0 ha1 σ)^[n] y) ∧
        |(p2UnstableReturn a ha0 ha1 σ)^[n] y| ≤ μ⁻¹ ^ n * |y|) := by
  let H := stepHomeomorph a ha0 ha1; let T₁ := p2UnstableReturn a ha0 ha1 σ
  have hg_cont : Continuous (p2UnstableGraphPt σ) :=
    continuous_const.add (p2SplitEquiv.continuous.comp (hσ_cont.prodMk continuous_id))
  have hT₁_cont : Continuous T₁ :=
    continuous_snd.comp (p2SplitEquiv.symm.continuous.comp
      ((H.continuous_invFun.comp hg_cont).sub continuous_const))
  have hT₁_zero : T₁ 0 = 0 := by
    change (p2SplitEquiv.symm (H.symm (p2UnstableGraphPt σ 0) - (Real.pi, 0))).2 = 0
    have hsymm_fix : H.symm (Real.pi, 0) = (Real.pi, 0) := H.injective <| by
      rw [H.apply_symm_apply, stepHomeomorph_apply, isFixedPt_pi_zero]
    rw [hg_zero, hsymm_fix, sub_self, map_zero, Prod.snd_zero]
  have hT₁_step : ∀ y : ℝ, |y| ≤ r₀ →
      H.symm (p2UnstableGraphPt σ y) = p2UnstableGraphPt σ (T₁ y) ∧ |T₁ y| ≤ μ⁻¹ * |y| := by
    intro y hy
    obtain ⟨_, yseq, hy0, hy_bd, hstep⟩ :=
      horbit_σ y (by rw [Real.norm_eq_abs]; exact hy.trans hr₀_le)
    have h0 := hstep 0; rw [hy0, zero_add] at h0
    have hsymm0 : H.symm (p2UnstableGraphPt σ y) = p2UnstableGraphPt σ (yseq 1) := by
      rw [← h0]; exact stepHomeomorph_symm_apply_stepMap a ha0 ha1 _
    have hyseq1 : T₁ y = yseq 1 := by
      change (p2SplitEquiv.symm (H.symm (p2UnstableGraphPt σ y) - (Real.pi, 0))).2 = yseq 1
      rw [hsymm0]
      change (p2SplitEquiv.symm
        ((Real.pi, 0) + p2SplitEquiv (σ (yseq 1), yseq 1) - (Real.pi, 0))).2 = yseq 1
      rw [add_sub_cancel_left, p2SplitEquiv.symm_apply_apply]
    have hbd1 := hy_bd 1; rw [Real.norm_eq_abs, Real.norm_eq_abs, pow_one] at hbd1
    exact ⟨hyseq1 ▸ hsymm0, hyseq1 ▸ hbd1⟩
  have hT₁_pos : ∀ y ∈ Set.Ioc 0 r₀,
      H.symm (p2UnstableGraphPt σ y) = p2UnstableGraphPt σ (T₁ y) ∧
      0 < T₁ y ∧ T₁ y < y ∧ |T₁ y| ≤ μ⁻¹ * |y| := by
    intro y hy
    have hyabs : |y| ≤ r₀ := abs_le.mpr ⟨by linarith [hy.1, hr₀_pos], hy.2⟩
    obtain ⟨heq, hbd⟩ := hT₁_step y hyabs
    have hμ_inv_lt : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ1
    have hTy_lt_r₀ : |T₁ y| < r₀ := calc
      |T₁ y| ≤ μ⁻¹ * |y| := hbd
      _ < 1 * |y| := mul_lt_mul_of_pos_right hμ_inv_lt (abs_pos.mpr hy.1.ne')
      _ ≤ r₀ := by rw [one_mul]; exact hyabs
    have hTy_ne : T₁ y ≠ 0 := fun h0 ↦ by
      have hfw : p2UnstableGraphPt σ y = (Real.pi, 0) := by
        rw [← stepMap_stepHomeomorph_symm a ha0 ha1 (p2UnstableGraphPt σ y), heq, h0, hg_zero,
          isFixedPt_pi_zero]
      have hne := hg_cone 0 y hy.1; rw [hfw, hg_zero] at hne; exact lt_irrefl _ hne
    have hTy_pos : 0 < T₁ y := by
      by_contra hnonpos
      have hneg : T₁ y < 0 := lt_of_le_of_ne (not_lt.mp hnonpos) hTy_ne
      have hs3 : p2UnstableGraphPt σ (T₁ y) ∈ smallSquare3 :=
        interior_subset (hg_s3 (T₁ y) ⟨(abs_lt.mp hTy_lt_r₀).1.le, hneg⟩)
      have hstep_s3 : p2UnstableGraphPt σ y ∈ smallSquare3 := by
        have hstep_eq : stepMap a (p2UnstableGraphPt σ (T₁ y)) = p2UnstableGraphPt σ y := by
          rw [← heq]; exact stepMap_stepHomeomorph_symm a ha0 ha1 _
        rw [← hstep_eq]; exact mapsTo_stepMap_smallSquare3 ha0.le ha1 hs3
      have hinter : p2UnstableGraphPt σ y ∈ smallSquare2 ∩ smallSquare3 :=
        ⟨interior_subset (hg_s2 y hy), hstep_s3⟩
      rw [smallSquare2_inter_smallSquare3, Set.mem_singleton_iff] at hinter
      have hne := hg_cone 0 y hy.1; rw [hinter, hg_zero] at hne; exact lt_irrefl _ hne
    have hTy_lt_y : T₁ y < y := calc
      T₁ y = |T₁ y| := (abs_of_pos hTy_pos).symm
      _ ≤ μ⁻¹ * |y| := hbd
      _ < 1 * |y| := mul_lt_mul_of_pos_right hμ_inv_lt (abs_pos.mpr hy.1.ne')
      _ = y := by rw [one_mul, abs_of_pos hy.1]
    exact ⟨heq, hTy_pos, hTy_lt_y, hbd⟩
  have hT₁_inj : Set.InjOn T₁ (Set.Icc 0 r₀) := fun y₁ hy₁ y₂ hy₂ heq ↦ by
    have hfeq : p2UnstableGraphPt σ y₁ = p2UnstableGraphPt σ y₂ := H.symm.injective <| by
      rw [(hT₁_step y₁ (abs_le.mpr ⟨by linarith [hy₁.1, hr₀_pos], hy₁.2⟩)).1,
        (hT₁_step y₂ (abs_le.mpr ⟨by linarith [hy₂.1, hr₀_pos], hy₂.2⟩)).1, heq]
    rcases lt_trichotomy y₁ y₂ with h | h | h
    · exact absurd (congr_arg Prod.snd hfeq) (hg_cone y₁ y₂ h).ne
    · exact h
    · exact absurd (congr_arg Prod.snd hfeq).symm (hg_cone y₂ y₁ h).ne
  have hT₁_mono : StrictMonoOn T₁ (Set.Icc 0 r₀) :=
    strictMonoOn_of_continuousOn_injOn_Icc hr₀_pos.le hT₁_cont.continuousOn hT₁_inj
      (by rw [hT₁_zero]; exact (hT₁_pos r₀ ⟨hr₀_pos, le_rfl⟩).2.1)
  have hT₁_iter_full : ∀ (n : ℕ) {y : ℝ}, y ∈ Set.Ioc 0 r₀ →
      T₁^[n] y ∈ Set.Ioc 0 r₀ ∧ H.symm^[n] (p2UnstableGraphPt σ y) =
        p2UnstableGraphPt σ (T₁^[n] y) ∧ |T₁^[n] y| ≤ μ⁻¹ ^ n * |y| := by
    let T₁neg : ℝ → ℝ := fun x ↦ -T₁ (-x)
    have hT₁neg : ∀ x ∈ Set.Ico (-r₀) 0, x < T₁neg x ∧ T₁neg x < 0 ∧ |T₁neg x| ≤ μ⁻¹ * |x| := by
      intro x hx; have hpos := (hT₁_pos (-x) ⟨neg_pos.mpr hx.2, by linarith [hx.1]⟩).2
      exact ⟨by dsimp [T₁neg]; linarith [hpos.2.1], by dsimp [T₁neg]; linarith [hpos.1],
        by simpa [T₁neg, abs_neg] using hpos.2.2⟩
    intro n y hy
    obtain ⟨hmem_bd, _⟩ := contractingInterval_iter_neg hμ1 hT₁neg
      ⟨by linarith [hy.2], neg_lt_zero.mpr hy.1⟩
    have hmem_pos : ∀ m : ℕ, T₁^[m] y ∈ Set.Ioc 0 r₀ := fun m ↦ by
      have hm := (hmem_bd m).1; rw [neg_conj_iterate T₁ m (-y), neg_neg] at hm
      exact ⟨neg_lt_zero.mp hm.2, by linarith [hm.1]⟩
    have hbd_pos : |T₁^[n] y| ≤ μ⁻¹ ^ n * |y| := by
      have hbd := (hmem_bd n).2; rwa [neg_conj_iterate T₁ n (-y), neg_neg, abs_neg, abs_neg] at hbd
    have hstep_n : ∀ m : ℕ, H.symm^[m] (p2UnstableGraphPt σ y) =
        p2UnstableGraphPt σ (T₁^[m] y) := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
          (hT₁_pos _ (hmem_pos m)).1]
    exact ⟨hmem_pos n, hstep_n n, hbd_pos⟩
  exact ⟨hT₁_cont, hT₁_zero, hT₁_mono, hT₁_pos, hT₁_iter_full⟩

private lemma piecewiseOrbitCurve_unstable_cone {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {σ : ℝ → ℝ} {r₀ : ℝ} (hr₀_pos : 0 < r₀)
    (hg_cone : ∀ y₁ y₂ : ℝ, y₁ < y₂ →
      (p2UnstableGraphPt σ y₁).2 < (p2UnstableGraphPt σ y₂).2 ∧
      |(p2UnstableGraphPt σ y₁).1 - (p2UnstableGraphPt σ y₂).1| <
        (p2UnstableGraphPt σ y₂).2 - (p2UnstableGraphPt σ y₁).2)
    (hT₁_zero : p2UnstableReturn a ha0 ha1 σ 0 = 0)
    (hT₁_mono : StrictMonoOn (p2UnstableReturn a ha0 ha1 σ) (Set.Icc 0 r₀))
    (hs_lt : 0 < p2UnstableReturn a ha0 ha1 σ r₀ ∧ p2UnstableReturn a ha0 ha1 σ r₀ < r₀)
    (hT₁_iter : ∀ (n : ℕ) {y : ℝ}, y ∈ Set.Ioc 0 r₀ →
      (p2UnstableReturn a ha0 ha1 σ)^[n] y ∈ Set.Ioc 0 r₀ ∧
      (stepHomeomorph a ha0 ha1).symm^[n] (p2UnstableGraphPt σ y) =
        p2UnstableGraphPt σ ((p2UnstableReturn a ha0 ha1 σ)^[n] y))
    (hγ_mem : ∀ t : ℝ,
      piecewiseOrbitCurve (stepHomeomorph a ha0 ha1) (p2UnstableGraphPt σ)
        (p2UnstableReturn a ha0 ha1 σ r₀) r₀ t ∈ interior smallSquare2) :
    ∀ t₁ t₂ : ℝ, t₁ < t₂ →
      let γℝ := piecewiseOrbitCurve (stepHomeomorph a ha0 ha1) (p2UnstableGraphPt σ)
        (p2UnstableReturn a ha0 ha1 σ r₀) r₀
      (γℝ t₁).2 < (γℝ t₂).2 ∧ |(γℝ t₁).1 - (γℝ t₂).1| < (γℝ t₂).2 - (γℝ t₁).2 := by
  let H := stepHomeomorph a ha0 ha1; let T₁ := p2UnstableReturn a ha0 ha1 σ
  let s₀ := T₁ r₀; let s₁ := r₀
  let γℝ := piecewiseOrbitCurve H (p2UnstableGraphPt σ) s₀ s₁
  let ψ : ℝ → ℝ := fun t ↦ (p2SplitEquiv.symm (γℝ t - (Real.pi, 0))).2
  let φ : ℝ → ℝ := fun s ↦ -ψ (-s)
  have hψ_g : ∀ y : ℝ, (p2SplitEquiv.symm (p2UnstableGraphPt σ y - (Real.pi, 0))).2 = y := by
    intro y; change (p2SplitEquiv.symm ((Real.pi, 0) + p2SplitEquiv (σ y, y) - (Real.pi, 0))).2 = y
    rw [add_sub_cancel_left, p2SplitEquiv.symm_apply_apply]
  have hγ_nonpos : ∀ (n : ℕ) (s : ℝ), s ∈ Set.Icc (n : ℝ) (n + 1) →
      γℝ (-s) =
        p2UnstableGraphPt σ (T₁^[n + 1] ((1 - (n + 1 - s)) * s₀ + (n + 1 - s) * s₁)) := by
    intro n s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hlt
    · have hfl : Int.floor (-(n : ℝ)) = -(n : ℤ) := by
        rw [show -(n : ℝ) = ((-(n : ℤ) : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
      have hfr : Int.fract (-(n : ℝ)) = 0 := by
        rw [show -(n : ℝ) = ((-(n : ℤ) : ℤ) : ℝ) by push_cast; ring, Int.fract_intCast]
      dsimp only [γℝ]
      rw [piecewiseOrbitCurve_neg_eval H _ s₀ s₁ hfl, hfr,
        show (1 - (0 : ℝ)) * s₀ + 0 * s₁ = s₀ by ring,
        show (1 - ((n : ℝ) + 1 - n)) * s₀ + ((n : ℝ) + 1 - n) * s₁ = s₁ by ring,
        Function.iterate_succ_apply, show T₁ s₁ = s₀ from rfl]
      exact (hT₁_iter n ⟨hs_lt.1, hs_lt.2.le⟩).2
    · have hfl : Int.floor (-s) = -((n + 1 : ℕ) : ℤ) := by
        rw [Int.floor_eq_iff, Int.cast_neg, Int.cast_natCast, Nat.cast_add, Nat.cast_one]
        exact ⟨by linarith [hs.2], by linarith⟩
      have hfr : Int.fract (-s) = (n : ℝ) + 1 - s := by
        rw [Int.fract, hfl, Int.cast_neg, Int.cast_natCast, Nat.cast_add, Nat.cast_one]; ring
      have hu0 : 0 ≤ (n : ℝ) + 1 - s := by linarith [hs.2]
      have hu1 : (n : ℝ) + 1 - s ≤ 1 := by linarith [hs.1]
      have hmem : (1 - ((n : ℝ) + 1 - s)) * s₀ + ((n : ℝ) + 1 - s) * s₁ ∈ Set.Ioc 0 r₀ :=
        ⟨hs_lt.1.trans_le (by nlinarith [hs_lt.2, hu0, hu1]), by nlinarith [hs_lt.2, hu0, hu1]⟩
      dsimp only [γℝ]; rw [piecewiseOrbitCurve_neg_eval H _ s₀ s₁ hfl, hfr]
      exact (hT₁_iter (n + 1) hmem).2
  have hφ_step : ∀ n : ℕ, StrictMonoOn φ (Set.Icc (n : ℝ) (n + 1)) := by
    intro n
    have hiter_mono : ∀ k : ℕ, StrictMonoOn (T₁^[k]) (Set.Icc 0 r₀) := fun k ↦ by
      induction k with
      | zero => intro _ _ _ _ h; exact h
      | succ m ih =>
        intro y₁ hy₁ y₂ hy₂ hlt_y
        have hmem_Icc : ∀ y ∈ Set.Icc 0 r₀, T₁^[m] y ∈ Set.Icc 0 r₀ := fun y hy ↦ by
          rcases eq_or_lt_of_le hy.1 with rfl | hpos
          · rw [Function.IsFixedPt.iterate hT₁_zero m]; exact ⟨le_rfl, hr₀_pos.le⟩
          · have hm' := (hT₁_iter m ⟨hpos, hy.2⟩).1; exact ⟨hm'.1.le, hm'.2⟩
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact hT₁_mono (hmem_Icc y₁ hy₁) (hmem_Icc y₂ hy₂) (ih hy₁ hy₂ hlt_y)
    have hφ_int : ∀ s ∈ Set.Icc (n : ℝ) (n + 1),
        φ s = -(T₁^[n + 1] ((1 - (n + 1 - s)) * s₀ + (n + 1 - s) * s₁)) := fun s hs ↦ by
      change -(p2SplitEquiv.symm (γℝ (-s) - (Real.pi, 0))).2 = _; rw [hγ_nonpos n s hs, hψ_g]
    intro sₐ hsₐ s_b hs_b hlt
    rw [hφ_int sₐ hsₐ, hφ_int s_b hs_b, neg_lt_neg_iff]
    have hmem_comb : ∀ {s : ℝ}, s ∈ Set.Icc (n : ℝ) (n + 1) →
        (1 - (n + 1 - s)) * s₀ + (n + 1 - s) * s₁ ∈ Set.Icc 0 r₀ := fun {s} hs ↦ by
      have hu0 : 0 ≤ (n : ℝ) + 1 - s := by linarith [hs.2]
      have hu1 : (n : ℝ) + 1 - s ≤ 1 := by linarith [hs.1]
      exact ⟨by nlinarith [hs_lt.1, hs_lt.2, hu0, hu1], by nlinarith [hs_lt.2, hu0, hu1]⟩
    exact hiter_mono (n + 1) (hmem_comb hs_b) (hmem_comb hsₐ) (by nlinarith [hs_lt.2, hlt])
  have hψ_mono : StrictMonoOn ψ (Set.Iic 0) := fun t₁ ht₁ t₂ ht₂ hlt ↦ by
    have h := (strictMonoOn_Ici_of_Icc_steps hφ_step)
      (neg_nonneg.mpr ht₂) (neg_nonneg.mpr ht₁) (neg_lt_neg hlt)
    dsimp [φ] at h; rw [neg_neg, neg_neg] at h; exact neg_lt_neg_iff.mp h
  have hγ_g : ∀ t : ℝ, t ≤ 0 → γℝ t = p2UnstableGraphPt σ (ψ t) := fun t ht ↦ by
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Int.floor_nonneg.mpr (neg_nonneg.mpr ht))
    have hnt : (n : ℝ) ≤ -t := by exact_mod_cast hn ▸ Int.floor_le (-t)
    have htn1 : -t < (n : ℝ) + 1 := by
      have h := Int.lt_floor_add_one (-t); rw [hn, Int.cast_natCast] at h; exact h
    have heq := hγ_nonpos n (-t) ⟨hnt, htn1.le⟩; rw [neg_neg] at heq
    change γℝ t = p2UnstableGraphPt σ (p2SplitEquiv.symm (γℝ t - (Real.pi, 0))).2
    rw [heq, hψ_g]
  intro t₁ t₂ hlt
  let K : ℕ := Nat.ceil t₂
  have htK : t₂ - K ≤ 0 := by linarith [Nat.le_ceil t₂]
  have hc : (γℝ (t₁ - K)).2 < (γℝ (t₂ - K)).2 ∧
      |(γℝ (t₁ - K)).1 - (γℝ (t₂ - K)).1| < (γℝ (t₂ - K)).2 - (γℝ (t₁ - K)).2 := by
    have ht₁K : t₁ - K ≤ 0 := by linarith
    have hψ_lt : ψ (t₁ - K) < ψ (t₂ - K) := hψ_mono ht₁K htK (by linarith)
    rw [hγ_g (t₁ - K) ht₁K, hγ_g (t₂ - K) htK]
    exact hg_cone _ _ hψ_lt
  have hiter_eq : ∀ s : ℝ, (stepMap a)^[K] (γℝ (s - K)) = γℝ s := fun s ↦ by
    dsimp only [γℝ]; change H^[K] (piecewiseOrbitCurve H (p2UnstableGraphPt σ) s₀ s₁ (s - K)) = _
    rw [piecewiseOrbitCurve_iterate, sub_add_cancel]
  have hfwd_k := vertCone_iterate_smallSquare2 ha0.le ha1
    (interior_subset (hγ_mem (t₁ - K))) (interior_subset (hγ_mem (t₂ - K))) hc.1 hc.2 K
  rwa [hiter_eq t₁, hiter_eq t₂] at hfwd_k

private lemma piecewiseOrbitCurve_unstable_mem_s2 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {σ : ℝ → ℝ} {r₀ : ℝ}
    (hs_lt : 0 < p2UnstableReturn a ha0 ha1 σ r₀ ∧ p2UnstableReturn a ha0 ha1 σ r₀ < r₀)
    (hg_s2 : ∀ y ∈ Set.Ioc 0 r₀, p2UnstableGraphPt σ y ∈ interior smallSquare2)
    (hT₁_iter : ∀ (n : ℕ) {y : ℝ}, y ∈ Set.Ioc 0 r₀ →
      (p2UnstableReturn a ha0 ha1 σ)^[n] y ∈ Set.Ioc 0 r₀ ∧
      (stepHomeomorph a ha0 ha1).symm^[n] (p2UnstableGraphPt σ y) =
        p2UnstableGraphPt σ ((p2UnstableReturn a ha0 ha1 σ)^[n] y))
    (t : ℝ) :
    piecewiseOrbitCurve (stepHomeomorph a ha0 ha1) (p2UnstableGraphPt σ)
      (p2UnstableReturn a ha0 ha1 σ r₀) r₀ t ∈ interior smallSquare2 := by
  let H := stepHomeomorph a ha0 ha1; let s₀ := p2UnstableReturn a ha0 ha1 σ r₀
  by_cases ht0 : 0 ≤ t
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Int.floor_nonneg.mpr ht0)
    have hnt : (n : ℝ) ≤ t := by exact_mod_cast hn ▸ Int.floor_le t
    have htn1 : t < (n : ℝ) + 1 := by
      have h := Int.lt_floor_add_one t; rw [hn, Int.cast_natCast] at h; exact h
    have hmem : (1 - (t - n)) * s₀ + (t - n) * r₀ ∈ Set.Ioc 0 r₀ :=
      ⟨hs_lt.1.trans_le (by nlinarith [hs_lt.2, hnt, htn1]), by nlinarith [hs_lt.2, hnt, htn1]⟩
    rw [piecewiseOrbitCurve_nonneg_eval H _ s₀ r₀ hnt htn1]
    exact (mapsTo_stepMap_interior_smallSquare2 ha0.le ha1).iterate n (hg_s2 _ hmem)
  · have hfl_lt : Int.floor t < 0 := Int.floor_lt.mpr (by exact_mod_cast lt_of_not_ge ht0)
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -Int.floor t)
    have hfl : Int.floor t = -(k : ℤ) := by omega
    have hmem : (1 - Int.fract t) * s₀ + Int.fract t * r₀ ∈ Set.Ioc 0 r₀ := by
      have hu0 := Int.fract_nonneg t; have hu1 := (Int.fract_lt_one t).le
      exact ⟨hs_lt.1.trans_le (by nlinarith [hs_lt.2, hu0, hu1]),
        by nlinarith [hs_lt.2, hu0, hu1]⟩
    rw [piecewiseOrbitCurve_neg_eval H _ s₀ r₀ hfl, (hT₁_iter k hmem).2]
    exact hg_s2 _ (hT₁_iter k hmem).1

private lemma piecewiseOrbitCurve_unstable_tendsto_bot {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {σ : ℝ → ℝ} {r₀ μ : ℝ} (hμ1 : 1 < μ) (hσ0 : σ 0 = 0)
    (hσ_lip : LipschitzWith ⟨1 / 10, by norm_num⟩ σ)
    (hs_lt : 0 < p2UnstableReturn a ha0 ha1 σ r₀ ∧ p2UnstableReturn a ha0 ha1 σ r₀ < r₀)
    (hT₁_iter_full : ∀ (n : ℕ) {y : ℝ}, y ∈ Set.Ioc 0 r₀ →
      (p2UnstableReturn a ha0 ha1 σ)^[n] y ∈ Set.Ioc 0 r₀ ∧
      (stepHomeomorph a ha0 ha1).symm^[n] (p2UnstableGraphPt σ y) =
        p2UnstableGraphPt σ ((p2UnstableReturn a ha0 ha1 σ)^[n] y) ∧
      |(p2UnstableReturn a ha0 ha1 σ)^[n] y| ≤ μ⁻¹ ^ n * |y|) :
    Filter.Tendsto (piecewiseOrbitCurve (stepHomeomorph a ha0 ha1) (p2UnstableGraphPt σ)
      (p2UnstableReturn a ha0 ha1 σ r₀) r₀) Filter.atBot (𝓝 (Real.pi, 0)) := by
  let H := stepHomeomorph a ha0 ha1; let s₀ := p2UnstableReturn a ha0 ha1 σ r₀
  let γℝ := piecewiseOrbitCurve H (p2UnstableGraphPt σ) s₀ r₀; let B : ℝ := 2 * r₀
  have hpow : Filter.Tendsto (fun k : ℕ ↦ B * μ⁻¹ ^ k) Filter.atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr (zero_lt_one.trans hμ1).le) (inv_lt_one_of_one_lt₀ hμ1)).const_mul B
    rwa [mul_zero] at h
  have hsq : ∀ t : ℝ, t < 0 → ∃ k : ℕ, Int.floor t = -(k : ℤ) ∧
      |(γℝ t).1 - Real.pi| ≤ B * μ⁻¹ ^ k ∧ |(γℝ t).2| ≤ B * μ⁻¹ ^ k := fun t ht ↦ by
    have hfl_lt : Int.floor t < 0 := Int.floor_lt.mpr (by exact_mod_cast ht)
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -Int.floor t)
    have hfl : Int.floor t = -(k : ℤ) := by omega
    let y := (1 - Int.fract t) * s₀ + Int.fract t * r₀
    have hy : y ∈ Set.Ioc 0 r₀ := by
      have hu0 := Int.fract_nonneg t; have hu1 := (Int.fract_lt_one t).le
      exact ⟨hs_lt.1.trans_le (by nlinarith [hs_lt.2, hu0, hu1]),
        by nlinarith [hs_lt.2, hu0, hu1]⟩
    obtain ⟨_, hstep_k, hbd_k⟩ := hT₁_iter_full k hy
    let w := (p2UnstableReturn a ha0 ha1 σ)^[k] y
    have hγeq : γℝ t = p2UnstableGraphPt σ w := by
      dsimp only [γℝ]; rw [piecewiseOrbitCurve_neg_eval H _ s₀ r₀ hfl]; exact hstep_k
    have hw_bd : |w| ≤ μ⁻¹ ^ k * r₀ := hbd_k.trans (mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith [hy.1, hy.2], hy.2⟩)
      (pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans hμ1).le) k))
    have hσ_w : |σ w| ≤ (1 / 10 : ℝ) * |w| := by
      have h := hσ_lip.dist_le_mul w 0
      rw [hσ0, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero] at h
      exact h
    obtain ⟨h17, h74⟩ := sqrt3_bounds; obtain ⟨hx_eq, hy_eq, _, _⟩ := p2Graph_coords (σ w) w
    have habs1 : |(γℝ t).1 - Real.pi| ≤ B * μ⁻¹ ^ k := by
      rw [hγeq]; dsimp [p2UnstableGraphPt] at hx_eq ⊢; rw [hx_eq]
      have htri := (abs_add_le ((2 + Real.sqrt 3) * σ w) ((2 - Real.sqrt 3) * w)).trans_eq
        (by rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 + Real.sqrt 3 by linarith),
          abs_of_pos (show (0 : ℝ) < 2 - Real.sqrt 3 by linarith)])
      have h1 : (2 + Real.sqrt 3) * |σ w| ≤ 4 * ((1 / 10) * |w|) := by nlinarith [abs_nonneg (σ w)]
      have h2 : (2 - Real.sqrt 3) * |w| ≤ 1 * |w| := by nlinarith [abs_nonneg w]
      calc |(2 + Real.sqrt 3) * σ w + (2 - Real.sqrt 3) * w|
          ≤ 4 * ((1 / 10) * |w|) + 1 * |w| := htri.trans (add_le_add h1 h2)
        _ ≤ 2 * (μ⁻¹ ^ k * r₀) := by linarith [abs_nonneg w]
        _ = B * μ⁻¹ ^ k := by dsimp [B]; ring
    have habs2 : |(γℝ t).2| ≤ B * μ⁻¹ ^ k := by
      rw [hγeq]; dsimp [p2UnstableGraphPt] at hy_eq ⊢; rw [hy_eq]
      calc |σ w + w| ≤ (1 / 10) * |w| + |w| := (abs_add_le (σ w) w).trans (add_le_add hσ_w le_rfl)
        _ ≤ 2 * (μ⁻¹ ^ k * r₀) := by linarith [abs_nonneg w]
        _ = B * μ⁻¹ ^ k := by dsimp [B]; ring
    exact ⟨k, hfl, habs1, habs2⟩
  have hfst : Filter.Tendsto (fun t ↦ (γℝ t).1) Filter.atBot (𝓝 Real.pi) :=
    tendsto_atBot_of_squeeze
      (by simpa only [sub_zero] using (tendsto_const_nhds (x := Real.pi)).sub hpow)
      (by simpa only [add_zero] using (tendsto_const_nhds (x := Real.pi)).add hpow)
      fun t ht ↦ by
        obtain ⟨k, hfl, h1, _⟩ := hsq t ht; obtain ⟨hlo, hhi⟩ := abs_le.mp h1
        exact ⟨k, hfl, by linarith, by linarith⟩
  have hsnd : Filter.Tendsto (fun t ↦ (γℝ t).2) Filter.atBot (𝓝 0) :=
    tendsto_atBot_of_squeeze
      (by simpa only [neg_zero] using hpow.neg) hpow fun t ht ↦ by
        obtain ⟨k, hfl, _, h2⟩ := hsq t ht; exact ⟨k, hfl, abs_le.mp h2⟩
  exact hfst.prodMk_nhds hsnd

private lemma piecewiseOrbitCurve_unstable_tendsto_top {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {σ : ℝ → ℝ} {s₀ s₁ r₀ : ℝ} (hs_lt : 0 < s₀ ∧ s₀ < s₁) (hs₁ : s₁ ≤ r₀)
    (hg_zero : p2UnstableGraphPt σ 0 = (Real.pi, 0))
    (hg_cone : ∀ y₁ y₂ : ℝ, y₁ < y₂ →
      (p2UnstableGraphPt σ y₁).2 < (p2UnstableGraphPt σ y₂).2 ∧
      |(p2UnstableGraphPt σ y₁).1 - (p2UnstableGraphPt σ y₂).1| <
        (p2UnstableGraphPt σ y₂).2 - (p2UnstableGraphPt σ y₁).2)
    (hg_s2 : ∀ y ∈ Set.Ioc 0 r₀, p2UnstableGraphPt σ y ∈ interior smallSquare2) :
    Filter.Tendsto (piecewiseOrbitCurve (stepHomeomorph a ha0 ha1) (p2UnstableGraphPt σ) s₀ s₁)
      Filter.atTop (𝓝 (Real.pi, Real.pi)) := by
  let H := stepHomeomorph a ha0 ha1
  let γℝ := piecewiseOrbitCurve H (p2UnstableGraphPt σ) s₀ s₁
  have hs_mem : ∀ {s : ℝ}, s ∈ Set.Icc s₀ s₁ →
      p2UnstableGraphPt σ s ∈ smallSquare2 ∧ p2UnstableGraphPt σ s ≠ (Real.pi, 0) :=
    fun {s} hs ↦ ⟨interior_subset (hg_s2 _ ⟨hs_lt.1.trans_le hs.1, hs.2.trans hs₁⟩), fun h ↦ by
      have hlt := (hg_cone 0 s (hs_lt.1.trans_le hs.1)).1
      rw [h, hg_zero] at hlt; exact lt_irrefl _ hlt⟩
  have ht0 := tendsto_stepMap_iterate_smallSquare2 ha0 ha1
    (hs_mem ⟨le_rfl, hs_lt.2.le⟩).1 (hs_mem ⟨le_rfl, hs_lt.2.le⟩).2
  have ht1 := tendsto_stepMap_iterate_smallSquare2 ha0 ha1
    (hs_mem ⟨hs_lt.2.le, le_rfl⟩).1 (hs_mem ⟨hs_lt.2.le, le_rfl⟩).2
  have hu0 : Filter.Tendsto (fun n ↦ uCoord ((stepMap a)^[n] (p2UnstableGraphPt σ s₀)))
      Filter.atTop (𝓝 (2 * Real.pi)) :=
    (((continuous_fst.add continuous_snd).continuousAt.tendsto.comp ht0).congr
      fun _ ↦ (uCoord_def _).symm).trans_eq (by simp; ring)
  have hv0 : Filter.Tendsto (fun n ↦ vCoord ((stepMap a)^[n] (p2UnstableGraphPt σ s₀)))
      Filter.atTop (𝓝 0) :=
    (((continuous_snd.sub continuous_fst).continuousAt.tendsto.comp ht0).congr
      fun _ ↦ (vCoord_def _).symm).trans_eq (by simp)
  have hu1 : Filter.Tendsto (fun n ↦ uCoord ((stepMap a)^[n] (p2UnstableGraphPt σ s₁)))
      Filter.atTop (𝓝 (2 * Real.pi)) :=
    (((continuous_fst.add continuous_snd).continuousAt.tendsto.comp ht1).congr
      fun _ ↦ (uCoord_def _).symm).trans_eq (by simp; ring)
  have hv1 : Filter.Tendsto (fun n ↦ vCoord ((stepMap a)^[n] (p2UnstableGraphPt σ s₁)))
      Filter.atTop (𝓝 0) :=
    (((continuous_snd.sub continuous_fst).continuousAt.tendsto.comp ht1).congr
      fun _ ↦ (vCoord_def _).symm).trans_eq (by simp)
  have hsqueeze_uv : ∀ (n : ℕ) (t : ℝ), (n : ℝ) ≤ t → t < (n : ℝ) + 1 →
      uCoord ((stepMap a)^[n] (p2UnstableGraphPt σ s₀)) ≤ uCoord (γℝ t) ∧
      uCoord (γℝ t) ≤ uCoord ((stepMap a)^[n] (p2UnstableGraphPt σ s₁)) ∧
      vCoord ((stepMap a)^[n] (p2UnstableGraphPt σ s₀)) ≤ vCoord (γℝ t) ∧
      vCoord (γℝ t) ≤ vCoord ((stepMap a)^[n] (p2UnstableGraphPt σ s₁)) := by
    intro n t hnt htn1
    let y := (1 - (t - n)) * s₀ + (t - n) * s₁
    have hy_bd : s₀ ≤ y ∧ y ≤ s₁ :=
      ⟨by nlinarith [hs_lt.2, hnt, htn1], by nlinarith [hs_lt.2, hnt, htn1]⟩
    have huv : ∀ {a₁ a₂ : ℝ}, s₀ ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ s₁ →
        uCoord ((stepMap a)^[n] (p2UnstableGraphPt σ a₁)) ≤
          uCoord ((stepMap a)^[n] (p2UnstableGraphPt σ a₂)) ∧
        vCoord ((stepMap a)^[n] (p2UnstableGraphPt σ a₁)) ≤
          vCoord ((stepMap a)^[n] (p2UnstableGraphPt σ a₂)) := by
      intro a₁ a₂ h1 h12 h2
      rcases eq_or_lt_of_le h12 with rfl | hlt
      · exact ⟨le_rfl, le_rfl⟩
      · have huv' := (sub_fst_lt_sub_snd_iff_uv _ _).mp (hg_cone a₁ a₂ hlt)
        exact uv_iterate_mono_on_smallSquare2 ha0.le ha1
          (hs_mem ⟨h1, h12.trans h2⟩).1 (hs_mem ⟨h1.trans h12, h2⟩).1 huv'.1.le huv'.2.le n
    dsimp only [γℝ]; rw [piecewiseOrbitCurve_nonneg_eval H _ s₀ s₁ hnt htn1]
    exact ⟨(huv le_rfl hy_bd.1 hy_bd.2).1, (huv hy_bd.1 hy_bd.2 le_rfl).1,
      (huv le_rfl hy_bd.1 hy_bd.2).2, (huv hy_bd.1 hy_bd.2 le_rfl).2⟩
  have hu_t : Filter.Tendsto (fun t ↦ uCoord (γℝ t)) Filter.atTop (𝓝 (2 * Real.pi)) :=
    tendsto_atTop_of_squeeze hu0 hu1 fun n t hnt htn1 ↦
      ⟨(hsqueeze_uv n t hnt htn1).1, (hsqueeze_uv n t hnt htn1).2.1⟩
  have hv_t : Filter.Tendsto (fun t ↦ vCoord (γℝ t)) Filter.atTop (𝓝 0) :=
    tendsto_atTop_of_squeeze hv0 hv1 fun n t hnt htn1 ↦
      ⟨(hsqueeze_uv n t hnt htn1).2.2.1, (hsqueeze_uv n t hnt htn1).2.2.2⟩
  rw [(Prod.ext (by ring) (by ring) :
    (Real.pi, Real.pi) = ((2 * Real.pi - 0) / 2, (2 * Real.pi + 0) / 2))]
  exact (((hu_t.sub hv_t).div_const 2).congr fun t ↦
    (fst_eq_uCoord_sub_vCoord (γℝ t)).symm).prodMk_nhds
    (((hu_t.add hv_t).div_const 2).congr fun t ↦ (snd_eq_uCoord_add_vCoord (γℝ t)).symm)

private lemma smallSquare2_orbit_mem_range {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {σ : ℝ → ℝ} {γℝ : ℝ → ℝ × ℝ} {r r₀ : ℝ} (hr_pos : 0 < r) (hr₀_pos : 0 < r₀)
    (hg_zero : p2UnstableGraphPt σ 0 = (Real.pi, 0))
    (hg_s3 : ∀ y ∈ Set.Ico (-r₀) 0, p2UnstableGraphPt σ y ∈ interior smallSquare3)
    (huniq_σ : ∀ useq : ℕ → ℝ × ℝ,
      (∀ m, p2SplitEquiv.symm (useq m - (Real.pi, 0)) ∈ Metric.closedBall (0 : ℝ × ℝ) r) →
      (∀ m, stepMap a (useq (m + 1)) = useq m) →
      ∀ m, (p2SplitEquiv.symm (useq m - (Real.pi, 0))).1 =
        σ (p2SplitEquiv.symm (useq m - (Real.pi, 0))).2)
    (hg_on_range : ∀ y ∈ Set.Ioc 0 r₀, p2UnstableGraphPt σ y ∈ Set.range γℝ)
    (hγ_iter : ∀ (n : ℕ) (t : ℝ), (stepMap a)^[n] (γℝ t) = γℝ (t + n))
    {z : ℝ × ℝ} (hz : z ∈ smallSquare2)
    (hmem : ∀ n : ℕ, (stepHomeomorph a ha0 ha1).symm^[n] z ∈ smallSquare2)
    (hzpi : z ≠ (Real.pi, Real.pi)) : z = (Real.pi, 0) ∨ z ∈ Set.range γℝ := by
  let H := stepHomeomorph a ha0 ha1
  by_cases hzpi0 : z = (Real.pi, 0)
  · exact Or.inl hzpi0
  · right
    have ht := smallSquare2_tendsto_pi_zero_bwd ha0 ha1 hz hmem hzpi
    let ρ : ℝ := min r (r₀ / 2)
    have hnorm_lim : Filter.Tendsto (fun n : ℕ ↦
        ‖p2SplitEquiv.symm (H.symm^[n] z - (Real.pi, 0))‖) Filter.atTop (𝓝 0) := by
      have hsub : Filter.Tendsto (fun n : ℕ ↦
          p2SplitEquiv.symm (H.symm^[n] z - (Real.pi, 0))) Filter.atTop (𝓝 0) := by
        have ht' := p2SplitEquiv.symm.continuous.continuousAt.tendsto.comp
          (ht.sub (tendsto_const_nhds (x := (Real.pi, 0))))
        rwa [sub_self, map_zero] at ht'
      exact hsub.norm.trans_eq (by rw [norm_zero])
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hnorm_lim) ρ (lt_min hr_pos (half_pos hr₀_pos))
    have hball_N : ∀ m : ℕ,
        p2SplitEquiv.symm (H.symm^[m] (H.symm^[N] z) - (Real.pi, 0)) ∈
          Metric.closedBall (0 : ℝ × ℝ) r := fun m ↦ by
      have hm := hN (m + N) (Nat.le_add_left N m)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), Function.iterate_add_apply] at hm
      exact Metric.mem_closedBall.mpr
        (by rw [dist_zero_right]; exact hm.le.trans (min_le_left _ _))
    have hgraph := huniq_σ (fun m ↦ H.symm^[m] (H.symm^[N] z)) hball_N
      (fun m ↦ by
        rw [Function.iterate_succ_apply']
        exact stepMap_stepHomeomorph_symm a ha0 ha1 (H.symm^[m] (H.symm^[N] z))) 0
    rw [Function.iterate_zero_apply] at hgraph
    let w : ℝ × ℝ := H.symm^[N] z
    let yw : ℝ := (p2SplitEquiv.symm (w - (Real.pi, 0))).2
    have hw_eq : w = p2UnstableGraphPt σ yw := by
      have happly := congr_arg p2SplitEquiv
        (Prod.ext hgraph rfl : p2SplitEquiv.symm (w - (Real.pi, 0)) = (σ yw, yw))
      rw [p2SplitEquiv.apply_symm_apply] at happly
      change w = (Real.pi, 0) + p2SplitEquiv (σ yw, yw)
      rw [← happly]; abel
    have hyw_abs : |yw| < r₀ := by
      have h0 := hN N le_rfl; rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h0
      exact (norm_snd_le _).trans_lt
        (h0.trans ((min_le_right r (r₀ / 2)).trans_lt (half_lt_self hr₀_pos)))
    have hpiN : (stepMap a)^[N] (Real.pi, 0) = (Real.pi, 0) :=
      Function.IsFixedPt.iterate (isFixedPt_pi_zero a) N
    have hzw : (stepMap a)^[N] w = z :=
      Function.RightInverse.iterate (fun u ↦ stepMap_stepHomeomorph_symm a ha0 ha1 u) N z
    have hyw_ne0 : yw ≠ 0 := fun h0 ↦
      hzpi0 (hzw.symm.trans ((by rw [hw_eq, h0]; exact hg_zero : w = (Real.pi, 0)).symm ▸ hpiN))
    have hyw_pos : 0 < yw := by
      by_contra hnonpos
      have hneg : yw < 0 := lt_of_le_of_ne (not_lt.mp hnonpos) hyw_ne0
      have hinter : w ∈ smallSquare2 ∩ smallSquare3 :=
        ⟨hmem N, hw_eq ▸ interior_subset (hg_s3 yw ⟨(abs_lt.mp hyw_abs).1.le, hneg⟩)⟩
      rw [smallSquare2_inter_smallSquare3, Set.mem_singleton_iff] at hinter
      exact hzpi0 (hzw.symm.trans (hinter.symm ▸ hpiN))
    obtain ⟨tN, htN⟩ := hg_on_range yw ⟨hyw_pos, (abs_lt.mp hyw_abs).2.le⟩
    exact ⟨tN + N, by rw [← hγ_iter N tN, htN, ← hw_eq, hzw]⟩

private lemma exists_localUnstableCurveMap {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    ∃ (γℝ : ℝ → ℝ × ℝ),
      Continuous γℝ ∧
      (∀ t : ℝ, γℝ (t + 1) = stepMap a (γℝ t)) ∧
      (∀ t : ℝ, γℝ t ∈ interior smallSquare2) ∧
      (∀ t₁ t₂ : ℝ, t₁ < t₂ →
        (γℝ t₁).2 < (γℝ t₂).2 ∧ |(γℝ t₁).1 - (γℝ t₂).1| < (γℝ t₂).2 - (γℝ t₁).2) ∧
      Filter.Tendsto γℝ Filter.atBot (𝓝 (Real.pi, 0)) ∧
      Filter.Tendsto γℝ Filter.atTop (𝓝 (Real.pi, Real.pi)) ∧
      (∀ z ∈ smallSquare2, (∀ n : ℕ, (stepHomeomorph a ha0 ha1).symm^[n] z ∈ smallSquare2) →
        z ≠ (Real.pi, Real.pi) → z = (Real.pi, 0) ∨ z ∈ Set.range γℝ) := by
  let γnn : ℝ≥0 := ⟨1 / 10, by norm_num⟩
  have hγ0 : 0 < γnn := Subtype.coe_lt_coe.mp (by change (0 : ℝ) < 1 / 10; norm_num)
  have hγ1 : (γnn : ℝ) ≤ 1 := by change (1 / 10 : ℝ) ≤ 1; norm_num
  obtain ⟨σ, r, μ, hr, hμ1, hσ0, hσ_lip, _, _, _, horbit_σ, huniq_σ⟩ :=
    Dynamics.exists_localUnstableGraph_at p2SplitEquiv (isFixedPt_pi_zero a)
      (fderiv_stepMap_at_p2 a ha0 ha1) (norm_p2StableCLE_lt_one ha0 ha1)
      (norm_p2UnstableCLE_symm_lt_one ha0 ha1) hγ0 hγ1
  have hg_cont : Continuous (p2UnstableGraphPt σ) :=
    continuous_const.add (p2SplitEquiv.continuous.comp (hσ_lip.continuous.prodMk continuous_id))
  have hσ_lip_sub : ∀ y₁ y₂ : ℝ, y₁ ≤ y₂ → |σ y₂ - σ y₁| ≤ (1 / 10) * (y₂ - y₁) :=
    fun y₁ y₂ hle ↦ by
      have h := hσ_lip.dist_le_mul y₂ y₁
      rwa [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)] at h
  let r₀ : ℝ := min r (Real.pi / 12)
  have hr₀_pos : 0 < r₀ := lt_min hr (by positivity)
  obtain ⟨hg_zero, hg_cone, hg_s2, hg_s3⟩ :=
    p2UnstableGraph_properties (min_le_right r (Real.pi / 12)) hσ0 hσ_lip_sub
  obtain ⟨hT₁_cont, hT₁_zero, hT₁_mono, hT₁_pos, hT₁_iter_full⟩ :=
    p2UnstableReturn_properties ha0 ha1 hr₀_pos (min_le_left r (Real.pi / 12)) hμ1
      hσ_lip.continuous horbit_σ hg_zero (fun y₁ y₂ h ↦ (hg_cone y₁ y₂ h).1) hg_s2 hg_s3
  let T₁ := p2UnstableReturn a ha0 ha1 σ
  let s₀ : ℝ := T₁ r₀; let s₁ : ℝ := r₀
  have hT₁_pos' : 0 < s₀ ∧ s₀ < s₁ :=
    ⟨(hT₁_pos r₀ ⟨hr₀_pos, le_rfl⟩).2.1, (hT₁_pos r₀ ⟨hr₀_pos, le_rfl⟩).2.2.1⟩
  let H := stepHomeomorph a ha0 ha1
  let γℝ : ℝ → ℝ × ℝ := piecewiseOrbitCurve H (p2UnstableGraphPt σ) s₀ s₁
  have hU_step : H (p2UnstableGraphPt σ s₀) = p2UnstableGraphPt σ s₁ := by
    rw [← (hT₁_pos r₀ ⟨hr₀_pos, le_rfl⟩).1, H.apply_symm_apply]
  have hγ_mem : ∀ t : ℝ, γℝ t ∈ interior smallSquare2 :=
    piecewiseOrbitCurve_unstable_mem_s2 ha0 ha1 hT₁_pos' hg_s2
      (fun n {y} hy ↦ ⟨(hT₁_iter_full n hy).1, (hT₁_iter_full n hy).2.1⟩)
  have hγ_cone := piecewiseOrbitCurve_unstable_cone ha0 ha1 hr₀_pos hg_cone hT₁_zero hT₁_mono
    hT₁_pos' (fun n {y} hy ↦ ⟨(hT₁_iter_full n hy).1, (hT₁_iter_full n hy).2.1⟩) hγ_mem
  have hg_on_range : ∀ y ∈ Set.Ioc 0 r₀, p2UnstableGraphPt σ y ∈ Set.range γℝ := fun y hy ↦ by
    let T₁neg : ℝ → ℝ := fun x ↦ -T₁ (-x)
    have hT₁neg_cont : Continuous T₁neg := (hT₁_cont.comp continuous_neg).neg
    have hT₁neg : ∀ x ∈ Set.Ico (-r₀) 0, x < T₁neg x ∧ T₁neg x < 0 ∧ |T₁neg x| ≤ μ⁻¹ * |x| :=
      fun x hx ↦ by
        have hpos := (hT₁_pos (-x) ⟨neg_pos.mpr hx.2, by linarith [hx.1]⟩).2
        exact ⟨by dsimp [T₁neg]; linarith [hpos.2.1], by dsimp [T₁neg]; linarith [hpos.1],
          by simpa [T₁neg, abs_neg] using hpos.2.2⟩
    obtain ⟨n, u, hu0, hu1, hEq⟩ := contractingInterval_range_cov hr₀_pos hμ1
      hT₁neg_cont hT₁neg ⟨by linarith [hy.2], neg_lt_zero.mpr hy.1⟩
    have hneg_eq : T₁neg (-r₀) = -s₀ := by dsimp [T₁neg, s₀]; rw [neg_neg]
    rw [hneg_eq] at hEq
    change (fun t ↦ -T₁ (-t))^[n] _ = -y at hEq
    rw [neg_conj_iterate T₁ n] at hEq
    have hT₁_eq : T₁^[n] ((1 - u) * s₁ + u * s₀) = y := by
      have h1 : -((1 - u) * (-r₀) + u * -s₀) = (1 - u) * s₁ + u * s₀ := by dsimp [s₁]; ring
      rw [h1] at hEq; linarith
    rcases eq_or_lt_of_le hu0 with rfl | hu_pos
    · simp only [sub_zero, one_mul, zero_mul, add_zero] at hT₁_eq
      cases n with
      | zero =>
        refine ⟨1, ?_⟩
        have h1 : γℝ 1 = H (γℝ 0) := by
          dsimp only [γℝ]; simpa using piecewiseOrbitCurve_add_one H (p2UnstableGraphPt σ) s₀ s₁ 0
        have h0 : γℝ 0 = p2UnstableGraphPt σ s₀ := by
          dsimp only [γℝ]
          rw [piecewiseOrbitCurve_def, Int.floor_zero, Int.fract_zero, zpow_zero,
            Equiv.Perm.coe_one, id_eq]
          simp
        rw [h1, h0, hU_step]; exact congr_arg (p2UnstableGraphPt σ) hT₁_eq
      | succ m =>
        refine ⟨-(m : ℝ), ?_⟩
        have hfl : Int.floor (-(m : ℝ)) = -(m : ℤ) := by
          rw [show -(m : ℝ) = ((-(m : ℤ) : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
        have hfr : Int.fract (-(m : ℝ)) = 0 := by
          rw [show -(m : ℝ) = ((-(m : ℤ) : ℤ) : ℝ) by push_cast; ring, Int.fract_intCast]
        dsimp only [γℝ]
        rw [piecewiseOrbitCurve_neg_eval H _ s₀ s₁ hfl, hfr,
          show (1 - (0 : ℝ)) * s₀ + 0 * s₁ = s₀ by ring,
          (hT₁_iter_full m ⟨hT₁_pos'.1, hT₁_pos'.2.le⟩).2.1]
        rw [Function.iterate_succ_apply] at hT₁_eq; exact congr_arg (p2UnstableGraphPt σ) hT₁_eq
    · let v : ℝ := 1 - u
      refine ⟨-(n : ℝ) + v, ?_⟩
      have hfl : Int.floor (-(n : ℝ) + v) = -(n : ℤ) := by
        rw [Int.floor_eq_iff, Int.cast_neg, Int.cast_natCast]
        exact ⟨by dsimp [v]; linarith, by dsimp [v]; linarith⟩
      have hfr : Int.fract (-(n : ℝ) + v) = v := by
        rw [Int.fract, hfl, Int.cast_neg, Int.cast_natCast]; ring
      have hmem : (1 - u) * s₁ + u * s₀ ∈ Set.Ioc 0 r₀ :=
        ⟨hT₁_pos'.1.trans_le (by nlinarith [hT₁_pos'.2, hu0, hu1]),
          by nlinarith [hT₁_pos'.2, hu0, hu1]⟩
      dsimp only [γℝ]
      rw [piecewiseOrbitCurve_neg_eval H _ s₀ s₁ hfl, hfr,
        show (1 - v) * s₀ + v * s₁ = (1 - u) * s₁ + u * s₀ by dsimp [v]; ring,
        (hT₁_iter_full n hmem).2.1]
      exact congr_arg (p2UnstableGraphPt σ) hT₁_eq
  refine ⟨γℝ, piecewiseOrbitCurve_continuous H hg_cont hU_step,
    fun t ↦ piecewiseOrbitCurve_add_one H (p2UnstableGraphPt σ) s₀ s₁ t, hγ_mem, hγ_cone,
    piecewiseOrbitCurve_unstable_tendsto_bot ha0 ha1 hμ1 hσ0 hσ_lip hT₁_pos' hT₁_iter_full,
    piecewiseOrbitCurve_unstable_tendsto_top ha0 ha1 hT₁_pos' le_rfl hg_zero hg_cone hg_s2,
    fun z hz hmem hzpi ↦ smallSquare2_orbit_mem_range ha0 ha1 hr hr₀_pos hg_zero hg_s3
      (fun u hb hs n ↦ huniq_σ u hb hs n) hg_on_range
      (fun n t ↦ piecewiseOrbitCurve_iterate H (p2UnstableGraphPt σ) s₀ s₁ n t) hz hmem hzpi⟩

end UnstableHeteroclinicConstruction

section UpwardAndDownwardHeteroclinics

/-- Real-parameterized upward unstable heteroclinic curve $\gamma^U$ inside
`interior smallSquare2` connecting `(Real.pi, 0)` (as `t → -∞`) to `(Real.pi, Real.pi)`
(as `t → +∞`). -/
noncomputable def curveUReal (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) : ℝ → ℝ × ℝ :=
  Classical.choose (exists_localUnstableCurveMap ha0 ha1)

private lemma curveUReal_spec {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    let γℝ := curveUReal a ha0 ha1
    Continuous γℝ ∧
      (∀ t : ℝ, γℝ (t + 1) = stepMap a (γℝ t)) ∧
      (∀ t : ℝ, γℝ t ∈ interior smallSquare2) ∧
      (∀ t₁ t₂ : ℝ, t₁ < t₂ →
        (γℝ t₁).2 < (γℝ t₂).2 ∧ |(γℝ t₁).1 - (γℝ t₂).1| < (γℝ t₂).2 - (γℝ t₁).2) ∧
      Filter.Tendsto γℝ Filter.atBot (𝓝 (Real.pi, 0)) ∧
      Filter.Tendsto γℝ Filter.atTop (𝓝 (Real.pi, Real.pi)) ∧
      (∀ z ∈ smallSquare2, (∀ n : ℕ, (stepHomeomorph a ha0 ha1).symm^[n] z ∈ smallSquare2) →
        z ≠ (Real.pi, Real.pi) → z = (Real.pi, 0) ∨ z ∈ Set.range γℝ) :=
  Classical.choose_spec (exists_localUnstableCurveMap ha0 ha1)

/-- Continuity of `curveUReal a ha0 ha1`. -/
theorem continuous_curveUReal {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Continuous (curveUReal a ha0 ha1) := (curveUReal_spec ha0 ha1).1

/-- Flow conjugacy: shifting `curveUReal` by `1` applies `stepMap a`. -/
theorem curveUReal_add_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (t : ℝ) :
    curveUReal a ha0 ha1 (t + 1) = stepMap a (curveUReal a ha0 ha1 t) :=
  (curveUReal_spec ha0 ha1).2.1 t

/-- Backward step conjugacy on `curveUReal`. -/
theorem stepHomeomorph_symm_curveUReal {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (t : ℝ) :
    (stepHomeomorph a ha0 ha1).symm (curveUReal a ha0 ha1 t) = curveUReal a ha0 ha1 (t - 1) := by
  apply (stepHomeomorph a ha0 ha1).injective
  rw [Homeomorph.apply_symm_apply, stepHomeomorph_apply, ← curveUReal_add_one, sub_add_cancel]

/-- Forward iterate evaluation along `curveUReal`. -/
theorem stepMap_iterate_curveUReal {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (n : ℕ) (t : ℝ) :
    (stepMap a)^[n] (curveUReal a ha0 ha1 t) = curveUReal a ha0 ha1 (t + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Nat.cast_succ, ← add_assoc, curveUReal_add_one]

/-- Backward iterate evaluation along `curveUReal`. -/
theorem stepHomeomorph_symm_iterate_curveUReal {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    (n : ℕ) (t : ℝ) :
    (stepHomeomorph a ha0 ha1).symm^[n] (curveUReal a ha0 ha1 t) =
      curveUReal a ha0 ha1 (t - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Nat.cast_succ, stepHomeomorph_symm_curveUReal]; ring_nf

/-- Every point on `curveUReal` lies inside `interior smallSquare2`. -/
theorem curveUReal_mem_interior_smallSquare2 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (t : ℝ) :
    curveUReal a ha0 ha1 t ∈ interior smallSquare2 := (curveUReal_spec ha0 ha1).2.2.1 t

/-- Strict vertical-cone monotonicity along `curveUReal`. -/
theorem curveUReal_vertCone {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) {t₁ t₂ : ℝ} (ht : t₁ < t₂) :
    (curveUReal a ha0 ha1 t₁).2 < (curveUReal a ha0 ha1 t₂).2 ∧
      |(curveUReal a ha0 ha1 t₁).1 - (curveUReal a ha0 ha1 t₂).1| <
        (curveUReal a ha0 ha1 t₂).2 - (curveUReal a ha0 ha1 t₁).2 :=
  (curveUReal_spec ha0 ha1).2.2.2.1 t₁ t₂ ht

/-- Strict monotonicity of `uCoord ∘ curveUReal`. -/
theorem curveUReal_strictMono_uCoord {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    StrictMono (fun t ↦ uCoord (curveUReal a ha0 ha1 t)) := fun _ _ h ↦
  ((sub_fst_lt_sub_snd_iff_uv _ _).mp (curveUReal_vertCone ha0 ha1 h)).1

/-- Strict monotonicity of `vCoord ∘ curveUReal`. -/
theorem curveUReal_strictMono_vCoord {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    StrictMono (fun t ↦ vCoord (curveUReal a ha0 ha1 t)) := fun _ _ h ↦
  ((sub_fst_lt_sub_snd_iff_uv _ _).mp (curveUReal_vertCone ha0 ha1 h)).2

/-- Injectivity of `curveUReal`. -/
theorem injective_curveUReal {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Function.Injective (curveUReal a ha0 ha1) := fun _ _ heq ↦
  (curveUReal_strictMono_uCoord ha0 ha1).injective (congr_arg uCoord heq)

/-- Backward limit `(Real.pi, 0)` of `curveUReal t` as `t → -∞`. -/
theorem tendsto_curveUReal_atBot {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Filter.Tendsto (curveUReal a ha0 ha1) Filter.atBot (𝓝 (Real.pi, 0)) :=
  (curveUReal_spec ha0 ha1).2.2.2.2.1

/-- Forward limit `(Real.pi, Real.pi)` of `curveUReal t` as `t → +∞`. -/
theorem tendsto_curveUReal_atTop {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Filter.Tendsto (curveUReal a ha0 ha1) Filter.atTop (𝓝 (Real.pi, Real.pi)) :=
  (curveUReal_spec ha0 ha1).2.2.2.2.2.1

/-- Every point on `curveUReal` lies in `unstableSet a ha0 ha1 (Real.pi, 0)`. -/
theorem curveUReal_mem_unstableSet {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (t : ℝ) :
    curveUReal a ha0 ha1 t ∈ unstableSet a ha0 ha1 (Real.pi, 0) := by
  rw [mem_unstableSet_iff]
  refine (tendsto_curveUReal_atBot ha0 ha1).comp ?_ |>.congr fun n ↦
    (stepHomeomorph_symm_iterate_curveUReal ha0 ha1 n t).symm
  rw [Filter.tendsto_atBot]; intro b; obtain ⟨N, hN⟩ := exists_nat_gt (t - b)
  exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ by
    have hle : (N : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith⟩

/-- Every point on `curveUReal` lies in `stableSet a (Real.pi, Real.pi)`. -/
theorem curveUReal_mem_stableSet {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (t : ℝ) :
    curveUReal a ha0 ha1 t ∈ stableSet a (Real.pi, Real.pi) := by
  rw [mem_stableSet_iff]
  refine (tendsto_curveUReal_atTop ha0 ha1).comp ?_ |>.congr fun n ↦
    (stepMap_iterate_curveUReal ha0 ha1 n t).symm
  rw [Filter.tendsto_atTop]; intro b; obtain ⟨N, hN⟩ := exists_nat_gt (b - t)
  exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ by
    have hle : (N : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith⟩

/-- Characterization of `unstableSet a ha0 ha1 (Real.pi, 0)` inside `smallSquare2`. -/
theorem mem_smallSquare2_inter_unstableSet_iff {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {z : ℝ × ℝ} (hz : z ∈ smallSquare2) :
    z ∈ unstableSet a ha0 ha1 (Real.pi, 0) ↔
      z = (Real.pi, 0) ∨ z ∈ Set.range (curveUReal a ha0 ha1) := by
  let H := stepHomeomorph a ha0 ha1
  constructor
  · intro hzu
    have hzpi : z ≠ (Real.pi, Real.pi) := fun hpi ↦ by
      have hfix : Function.IsFixedPt H.symm (Real.pi, Real.pi) := H.injective <| by
        rw [H.apply_symm_apply, stepHomeomorph_apply, isFixedPt_pi_pi]
      have htpi : Filter.Tendsto (fun n : ℕ ↦ H.symm^[n] (Real.pi, Real.pi)) Filter.atTop
          (𝓝 (Real.pi, Real.pi)) :=
        Filter.Tendsto.congr (fun n ↦ (hfix.iterate n).symm) tendsto_const_nhds
      exact Real.pi_pos.ne' (congr_arg Prod.snd (tendsto_nhds_unique htpi (hpi ▸ hzu)))
    have hmem : ∀ n : ℕ, H.symm^[n] z ∈ smallSquare2 := by
      by_contra hnot; push Not at hnot; classical
      let m := Nat.find hnot
      have hm_spec : H.symm^[m] z ∉ smallSquare2 := Nat.find_spec hnot
      have hm_ne : m ≠ 0 := fun hm0 ↦ by
        rw [hm0, Function.iterate_zero_apply] at hm_spec; exact hm_spec hz
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
      have hk_mem : H.symm^[k] z ∈ smallSquare2 := by
        by_contra hlt; exact absurd hlt (Nat.find_min hnot (by omega))
      let w := H.symm^[k + 1] z
      have hw_nmem : w ∉ smallSquare2 := by simpa [w, hk] using hm_spec
      have hw_step : stepMap a w = H.symm^[k] z := by
        dsimp only [w]; rw [Function.iterate_succ_apply']
        exact stepMap_stepHomeomorph_symm a ha0 ha1 _
      have hw_sq : w ∈ squareSet 1 0 := (stepMap_mem_squareSet_iff ha0.le ha1 1 0 w).mp
        (hw_step ▸ smallSquare2_subset_squareSet hk_mem)
      rw [squareSet_one_zero_eq_union_smallSquares] at hw_sq
      have hw_ne_pi0 : w ≠ (Real.pi, 0) := fun h ↦ hw_nmem <| by
        rw [h, mem_smallSquare2_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [Real.pi_pos]
      have hshift : Filter.Tendsto (fun n : ℕ ↦ H.symm^[n] w) Filter.atTop (𝓝 (Real.pi, 0)) :=
        ((Filter.tendsto_add_atTop_iff_nat (f := fun n ↦ H.symm^[n] z) (k + 1)).mpr hzu).congr
          fun n ↦ by dsimp only [w]; exact Function.iterate_add_apply H.symm n (k + 1) z
      rcases hw_sq with ((hw1 | hw2) | hw3) | hw4
      · exact Real.pi_pos.ne' (congr_arg Prod.fst (tendsto_nhds_unique hshift
          (tendsto_stepHomeomorph_symm_iterate_smallSquare1 ha0 ha1 hw1 hw_ne_pi0)))
      · exact hw_nmem hw2
      · have hinter : stepMap a w ∈ smallSquare2 ∩ smallSquare3 :=
          ⟨hw_step ▸ hk_mem, mapsTo_stepMap_smallSquare3 ha0.le ha1 hw3⟩
        rw [smallSquare2_inter_smallSquare3, Set.mem_singleton_iff] at hinter
        exact hw_ne_pi0 (H.injective (by
          change stepMap a w = stepMap a (Real.pi, 0); rw [hinter, isFixedPt_pi_zero]))
      · have hrot1 : centerRotSymm w ∈ smallSquare1 := by
          rw [← centerRotSymm_image_smallSquare4]; exact ⟨w, hw4, rfl⟩
        have hrot_ne : centerRotSymm w ≠ (Real.pi, 0) := fun h ↦ hw_ne_pi0 <| by
          have h1 := congr_arg centerRotSymm h
          rw [centerRotSymm_invol, centerRotSymm_pi_zero] at h1
          exact h1
        have hlim_rot := equivariant_tendsto_iterate (stepHomeomorph_symm_centerRotSymm ha0 ha1)
          (tendsto_stepHomeomorph_symm_iterate_smallSquare1 ha0 ha1 hrot1 hrot_ne)
        rw [centerRotSymm_invol] at hlim_rot
        have hfst := congr_arg Prod.fst (tendsto_nhds_unique hshift hlim_rot)
        simp only [centerRotSymm_apply, sub_zero] at hfst; exact Real.pi_pos.ne' (by linarith)
    exact (curveUReal_spec ha0 ha1).2.2.2.2.2.2 z hz hmem hzpi
  · rintro (rfl | ⟨t, rfl⟩)
    · have hfix : Function.IsFixedPt H.symm (Real.pi, 0) := H.injective <| by
        rw [H.apply_symm_apply, stepHomeomorph_apply, isFixedPt_pi_zero]
      rw [mem_unstableSet_iff]
      exact Filter.Tendsto.congr (fun n ↦ (hfix.iterate n).symm) tendsto_const_nhds
    · exact curveUReal_mem_unstableSet ha0 ha1 t

/-- Exact characterization of `Set.range (curveUReal a ha0 ha1)` as
`interior smallSquare2 ∩ unstableSet a ha0 ha1 (Real.pi, 0)`. -/
theorem curveUReal_range_eq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Set.range (curveUReal a ha0 ha1) =
      interior smallSquare2 ∩ unstableSet a ha0 ha1 (Real.pi, 0) := by
  ext z; constructor
  · rintro ⟨t, rfl⟩
    exact ⟨curveUReal_mem_interior_smallSquare2 ha0 ha1 t, curveUReal_mem_unstableSet ha0 ha1 t⟩
  · rintro ⟨hz_int, hz_un⟩
    have hpi : z ≠ (Real.pi, 0) := fun h ↦ by
      rw [h, mem_interior_smallSquare2_iff_uv, uCoord_apply] at hz_int; linarith [hz_int.1]
    exact ((mem_smallSquare2_inter_unstableSet_iff ha0 ha1
      (interior_subset hz_int)).mp hz_un).resolve_left hpi

/-- Compactified topological embedding `curveU : Set.Icc (0 : ℝ) 1 → ℝ × ℝ` representing the
upward unstable heteroclinic curve $\gamma^U$ connecting `(Real.pi, 0)` to `(Real.pi, Real.pi)`. -/
@[expose] noncomputable def curveU (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6)
    (s : Set.Icc (0 : ℝ) 1) : ℝ × ℝ :=
  compactifyIcc (curveUReal a ha0 ha1) (Real.pi, 0) (Real.pi, Real.pi) s

/-- Definitional equation for `curveU`. -/
lemma curveU_def (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) (s : Set.Icc (0 : ℝ) 1) :
    curveU a ha0 ha1 s =
      compactifyIcc (curveUReal a ha0 ha1) (Real.pi, 0) (Real.pi, Real.pi) s := rfl

/-- Left endpoint of `curveU` is `(Real.pi, 0)`. -/
@[simp, grind =] theorem curveU_zero (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    curveU a ha0 ha1 ⟨0, le_rfl, zero_le_one⟩ = (Real.pi, 0) := compactifyIcc_zero _ _ _

/-- Right endpoint of `curveU` is `(Real.pi, Real.pi)`. -/
@[simp, grind =] theorem curveU_one (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    curveU a ha0 ha1 ⟨1, zero_le_one, le_rfl⟩ = (Real.pi, Real.pi) := compactifyIcc_one _ _ _

/-- Interior evaluation of `curveU` on `s.1 ∈ Set.Ioo 0 1`. -/
lemma curveU_of_mem_Ioo {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) {s : Set.Icc (0 : ℝ) 1}
    (hs : s.1 ∈ Set.Ioo (0 : ℝ) 1) :
    curveU a ha0 ha1 s = curveUReal a ha0 ha1 (unitIntervalEquivReal ⟨s.1, hs⟩) :=
  compactifyIcc_of_mem_Ioo _ _ _ hs

/-- Continuity of `curveU` on `[0, 1]`. -/
theorem continuous_curveU {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Continuous (curveU a ha0 ha1) :=
  continuous_compactifyIcc (continuous_curveUReal ha0 ha1)
    (tendsto_curveUReal_atBot ha0 ha1) (tendsto_curveUReal_atTop ha0 ha1)

/-- Strict monotonicity of `uCoord ∘ curveU` on `[0, 1]`. -/
theorem curveU_strictMono_uCoord {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    StrictMono (fun s ↦ uCoord (curveU a ha0 ha1 s)) :=
  strictMono_comp_compactifyIcc uCoord (curveUReal_strictMono_uCoord ha0 ha1)
    (fun t ↦ by
      have h := (mem_interior_smallSquare2_iff_uv _).mp
        (curveUReal_mem_interior_smallSquare2 ha0 ha1 t)
      simp only [uCoord_def] at h ⊢; linarith [h.1])
    (fun t ↦ by
      have h := (mem_interior_smallSquare2_iff_uv _).mp
        (curveUReal_mem_interior_smallSquare2 ha0 ha1 t)
      simp only [uCoord_def] at h ⊢; linarith [h.2.1])
    (by simp [uCoord_apply, Real.pi_pos])

/-- Strict monotonicity of `vCoord ∘ curveU` on `[0, 1]`. -/
theorem curveU_strictMono_vCoord {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    StrictMono (fun s ↦ vCoord (curveU a ha0 ha1 s)) :=
  strictMono_comp_compactifyIcc vCoord (curveUReal_strictMono_vCoord ha0 ha1)
    (fun t ↦ by
      have h := (mem_interior_smallSquare2_iff_uv _).mp
        (curveUReal_mem_interior_smallSquare2 ha0 ha1 t)
      simp only [vCoord_def] at h ⊢; linarith [h.2.2.1])
    (fun t ↦ by
      have h := (mem_interior_smallSquare2_iff_uv _).mp
        (curveUReal_mem_interior_smallSquare2 ha0 ha1 t)
      simp only [vCoord_def] at h ⊢; linarith [h.2.2.2])
    (by simp [vCoord_apply, Real.pi_pos])

/-- Injectivity of `curveU`. -/
theorem injective_curveU {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Function.Injective (curveU a ha0 ha1) := fun _ _ heq ↦
  (curveU_strictMono_uCoord ha0 ha1).injective (congr_arg uCoord heq)

/-- `curveU` is a topological embedding of `[0, 1]` into `ℝ × ℝ`. -/
theorem isEmbedding_curveU {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Topology.IsEmbedding (curveU a ha0 ha1) :=
  ((continuous_curveU ha0 ha1).isClosedEmbedding (injective_curveU ha0 ha1)).isEmbedding

/-- Every interior parameter point `s ∈ (0, 1)` of `curveU` lies in `interior smallSquare2`. -/
theorem curveU_Ioo_mem_interior_smallSquare2 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {s : Set.Icc (0 : ℝ) 1} (hs : s.1 ∈ Set.Ioo (0 : ℝ) 1) :
    curveU a ha0 ha1 s ∈ interior smallSquare2 := by
  rw [curveU_of_mem_Ioo ha0 ha1 hs]; exact curveUReal_mem_interior_smallSquare2 ha0 ha1 _

/-- Every point on `curveU` lies in `smallSquare2`. -/
theorem curveU_mem_smallSquare2 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    (s : Set.Icc (0 : ℝ) 1) : curveU a ha0 ha1 s ∈ smallSquare2 :=
  compactifyIcc_mem_of_subset
    (by rw [mem_smallSquare2_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [Real.pi_pos])
    (by rw [mem_smallSquare2_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [Real.pi_pos])
    (fun t ↦ interior_subset (curveUReal_mem_interior_smallSquare2 ha0 ha1 t)) s

/-- Exact image of `curveU`. -/
theorem range_curveU {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Set.range (curveU a ha0 ha1) =
      insert (Real.pi, 0) (insert (Real.pi, Real.pi) (Set.range (curveUReal a ha0 ha1))) :=
  range_compactifyIcc _ _ _

/-- Real-parameterized downward unstable heteroclinic curve $\gamma^D$ inside
`interior smallSquare3` obtained by applying `centerRotSymm` to `curveUReal`, connecting
`(Real.pi, 0)` (as `t → -∞`) to `(Real.pi, -Real.pi)` (as `t → +∞`). -/
@[expose] noncomputable def curveDReal (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) (t : ℝ) : ℝ × ℝ :=
  centerRotSymm (curveUReal a ha0 ha1 t)

/-- Definitional equation for `curveDReal`. -/
lemma curveDReal_def (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) (t : ℝ) :
    curveDReal a ha0 ha1 t = centerRotSymm (curveUReal a ha0 ha1 t) := rfl

/-- Continuity of `curveDReal a ha0 ha1`. -/
theorem continuous_curveDReal {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Continuous (curveDReal a ha0 ha1) :=
  centerRotSymm.continuous.comp (continuous_curveUReal ha0 ha1)

/-- Flow conjugacy: shifting `curveDReal` by `1` applies `stepMap a`. -/
theorem curveDReal_add_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (t : ℝ) :
    curveDReal a ha0 ha1 (t + 1) = stepMap a (curveDReal a ha0 ha1 t) := by
  rw [curveDReal_def, curveDReal_def, curveUReal_add_one, stepMap_centerRotSymm]

/-- Every point on `curveDReal` lies inside `interior smallSquare3`. -/
theorem curveDReal_mem_interior_smallSquare3 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (t : ℝ) :
    curveDReal a ha0 ha1 t ∈ interior smallSquare3 := by
  rw [curveDReal_def, ← centerRotSymm_image_interior_smallSquare2]
  exact ⟨_, curveUReal_mem_interior_smallSquare2 ha0 ha1 t, rfl⟩

/-- Backward limit `(Real.pi, 0)` of `curveDReal t` as `t → -∞`. -/
theorem tendsto_curveDReal_atBot {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Filter.Tendsto (curveDReal a ha0 ha1) Filter.atBot (𝓝 (Real.pi, 0)) := by
  have hlim := centerRotSymm.continuous.continuousAt.tendsto.comp (tendsto_curveUReal_atBot ha0 ha1)
  simpa only [Function.comp_def, ← curveDReal_def, centerRotSymm_pi_zero] using hlim

/-- Forward limit `(Real.pi, -Real.pi)` of `curveDReal t` as `t → +∞`. -/
theorem tendsto_curveDReal_atTop {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Filter.Tendsto (curveDReal a ha0 ha1) Filter.atTop (𝓝 (Real.pi, -Real.pi)) := by
  have hlim := centerRotSymm.continuous.continuousAt.tendsto.comp (tendsto_curveUReal_atTop ha0 ha1)
  simpa only [Function.comp_def, ← curveDReal_def, centerRotSymm_pi_pi] using hlim

/-- Every point on `curveDReal` lies in `unstableSet a ha0 ha1 (Real.pi, 0)`. -/
theorem curveDReal_mem_unstableSet {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (t : ℝ) :
    curveDReal a ha0 ha1 t ∈ unstableSet a ha0 ha1 (Real.pi, 0) := by
  have himg := equivariant_image_unstableSet ha0 ha1 (stepMap_centerRotSymm a) (Real.pi, 0)
  rw [centerRotSymm_pi_zero] at himg
  rw [curveDReal_def, ← himg]; exact ⟨_, curveUReal_mem_unstableSet ha0 ha1 t, rfl⟩

/-- Every point on `curveDReal` lies in `stableSet a (Real.pi, -Real.pi)`. -/
theorem curveDReal_mem_stableSet {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (t : ℝ) :
    curveDReal a ha0 ha1 t ∈ stableSet a (Real.pi, -Real.pi) := by
  have himg := equivariant_image_stableSet (stepMap_centerRotSymm a) (Real.pi, Real.pi)
  rw [centerRotSymm_pi_pi] at himg
  rw [curveDReal_def, ← himg]; exact ⟨_, curveUReal_mem_stableSet ha0 ha1 t, rfl⟩

/-- Characterization of `unstableSet a ha0 ha1 (Real.pi, 0)` inside `smallSquare3`. -/
theorem mem_smallSquare3_inter_unstableSet_iff {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {z : ℝ × ℝ} (hz : z ∈ smallSquare3) :
    z ∈ unstableSet a ha0 ha1 (Real.pi, 0) ↔
      z = (Real.pi, 0) ∨ z ∈ Set.range (curveDReal a ha0 ha1) := by
  have hrot_s2 : centerRotSymm z ∈ smallSquare2 := by
    rw [← centerRotSymm_image_smallSquare3]; exact ⟨z, hz, rfl⟩
  have himg := equivariant_image_unstableSet ha0 ha1 (stepMap_centerRotSymm a) (Real.pi, 0)
  rw [centerRotSymm_pi_zero] at himg
  have hequiv : z ∈ unstableSet a ha0 ha1 (Real.pi, 0) ↔
      centerRotSymm z ∈ unstableSet a ha0 ha1 (Real.pi, 0) := by
    constructor
    · intro h; rw [← himg]; exact ⟨z, h, rfl⟩
    · intro h; rw [← himg] at h; rcases h with ⟨w, hw, hwu⟩
      have heq := congr_arg centerRotSymm hwu
      rw [centerRotSymm_invol, centerRotSymm_invol] at heq
      rwa [← heq]
  rw [hequiv, mem_smallSquare2_inter_unstableSet_iff ha0 ha1 hrot_s2]
  constructor
  · rintro (h0 | ⟨t, ht⟩)
    · left; have h1 := congr_arg centerRotSymm h0
      rwa [centerRotSymm_invol, centerRotSymm_pi_zero] at h1
    · right; exact ⟨t, by rw [curveDReal_def, ht, centerRotSymm_invol]⟩
  · rintro (rfl | ⟨t, rfl⟩)
    · exact Or.inl centerRotSymm_pi_zero
    · exact Or.inr ⟨t, by rw [curveDReal_def, centerRotSymm_invol]⟩

/-- Compactified topological embedding `curveD : Set.Icc (0 : ℝ) 1 → ℝ × ℝ` representing the
downward unstable heteroclinic curve $\gamma^D$ connecting `(Real.pi, 0)` to `(Real.pi, -Real.pi)`.
-/
@[expose] noncomputable def curveD (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6)
    (s : Set.Icc (0 : ℝ) 1) : ℝ × ℝ :=
  compactifyIcc (curveDReal a ha0 ha1) (Real.pi, 0) (Real.pi, -Real.pi) s

/-- Definitional equation for `curveD`. -/
lemma curveD_def (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) (s : Set.Icc (0 : ℝ) 1) :
    curveD a ha0 ha1 s =
      compactifyIcc (curveDReal a ha0 ha1) (Real.pi, 0) (Real.pi, -Real.pi) s := rfl

/-- Left endpoint of `curveD` is `(Real.pi, 0)`. -/
@[simp, grind =] theorem curveD_zero (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    curveD a ha0 ha1 ⟨0, le_rfl, zero_le_one⟩ = (Real.pi, 0) := compactifyIcc_zero _ _ _

/-- Right endpoint of `curveD` is `(Real.pi, -Real.pi)`. -/
@[simp, grind =] theorem curveD_one (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    curveD a ha0 ha1 ⟨1, zero_le_one, le_rfl⟩ = (Real.pi, -Real.pi) := compactifyIcc_one _ _ _

/-- Interior evaluation of `curveD` on `s.1 ∈ Set.Ioo 0 1`. -/
lemma curveD_of_mem_Ioo {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) {s : Set.Icc (0 : ℝ) 1}
    (hs : s.1 ∈ Set.Ioo (0 : ℝ) 1) :
    curveD a ha0 ha1 s = curveDReal a ha0 ha1 (unitIntervalEquivReal ⟨s.1, hs⟩) :=
  compactifyIcc_of_mem_Ioo _ _ _ hs

/-- Continuity of `curveD` on `[0, 1]`. -/
theorem continuous_curveD {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Continuous (curveD a ha0 ha1) :=
  continuous_compactifyIcc (continuous_curveDReal ha0 ha1)
    (tendsto_curveDReal_atBot ha0 ha1) (tendsto_curveDReal_atTop ha0 ha1)

private lemma curveD_eq_centerRotSymm_curveU {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    curveD a ha0 ha1 = fun s ↦ centerRotSymm (curveU a ha0 ha1 s) := by
  ext1 s
  by_cases hs0 : s.1 = 0
  · rw [curveD_def, compactifyIcc_of_val_eq_zero _ _ _ hs0,
      curveU_def, compactifyIcc_of_val_eq_zero _ _ _ hs0, centerRotSymm_pi_zero]
  · by_cases hs1 : s.1 = 1
    · rw [curveD_def, compactifyIcc_of_val_eq_one _ _ _ hs1,
        curveU_def, compactifyIcc_of_val_eq_one _ _ _ hs1, centerRotSymm_pi_pi]
    · have hs : s.1 ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne s.2.1 (Ne.symm hs0), lt_of_le_of_ne s.2.2 hs1⟩
      rw [curveD_of_mem_Ioo ha0 ha1 hs, curveU_of_mem_Ioo ha0 ha1 hs, curveDReal_def]

/-- Injectivity of `curveD`. -/
theorem injective_curveD {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Function.Injective (curveD a ha0 ha1) := by
  rw [curveD_eq_centerRotSymm_curveU ha0 ha1]
  exact centerRotSymm.injective.comp (injective_curveU ha0 ha1)

/-- `curveD` is a topological embedding of `[0, 1]` into `ℝ × ℝ`. -/
theorem isEmbedding_curveD {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Topology.IsEmbedding (curveD a ha0 ha1) :=
  ((continuous_curveD ha0 ha1).isClosedEmbedding (injective_curveD ha0 ha1)).isEmbedding

/-- Every interior parameter point `s ∈ (0, 1)` of `curveD` lies in `interior smallSquare3`. -/
theorem curveD_Ioo_mem_interior_smallSquare3 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {s : Set.Icc (0 : ℝ) 1} (hs : s.1 ∈ Set.Ioo (0 : ℝ) 1) :
    curveD a ha0 ha1 s ∈ interior smallSquare3 := by
  rw [curveD_of_mem_Ioo ha0 ha1 hs]; exact curveDReal_mem_interior_smallSquare3 ha0 ha1 _

/-- Every point on `curveD` lies in `smallSquare3`. -/
theorem curveD_mem_smallSquare3 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    (s : Set.Icc (0 : ℝ) 1) : curveD a ha0 ha1 s ∈ smallSquare3 := by
  rw [curveD_eq_centerRotSymm_curveU ha0 ha1, ← centerRotSymm_image_smallSquare2]
  exact ⟨_, curveU_mem_smallSquare2 ha0 ha1 s, rfl⟩

/-- Exact image of `curveD`. -/
theorem range_curveD {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Set.range (curveD a ha0 ha1) =
      insert (Real.pi, 0) (insert (Real.pi, -Real.pi) (Set.range (curveDReal a ha0 ha1))) :=
  range_compactifyIcc _ _ _

end UpwardAndDownwardHeteroclinics

section AttractionBasins

/-- `interior smallSquare2` lies in the forward stable set of `(Real.pi, Real.pi)` for
`0 < a < 1 / 6`. -/
theorem interior_smallSquare2_subset_stableSet {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    interior smallSquare2 ⊆ stableSet a (Real.pi, Real.pi) := by
  intro z hz
  have hne : z ≠ (Real.pi, 0) := fun h ↦ by
    rw [h, mem_interior_smallSquare2_iff_uv, uCoord_apply] at hz; linarith [hz.1]
  rw [mem_stableSet_iff]
  exact tendsto_stepMap_iterate_smallSquare2 ha0 ha1 (interior_subset hz) hne

/-- `interior smallSquare3` lies in the forward stable set of `(Real.pi, -Real.pi)` for
`0 < a < 1 / 6`. -/
theorem interior_smallSquare3_subset_stableSet {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    interior smallSquare3 ⊆ stableSet a (Real.pi, -Real.pi) := by
  intro z hz
  have hne : z ≠ (Real.pi, 0) := fun h ↦ by
    rw [h, mem_interior_smallSquare3_iff_uv, uCoord_apply] at hz; linarith [hz.2.1]
  rw [mem_stableSet_iff]
  exact tendsto_stepMap_iterate_smallSquare3 ha0 ha1 (interior_subset hz) hne

end AttractionBasins

end Papers.arxiv_2405_06585
