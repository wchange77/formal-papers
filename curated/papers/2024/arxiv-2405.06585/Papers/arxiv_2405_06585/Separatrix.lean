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

/-!
# Huygens Synchronization of Three Aligned Clocks: Right Heteroclinic, Separatrix, and Splitting

Formalization of the right heteroclinic $\gamma^R$, the graph representation of the separatrix
$\eta = \overline{\gamma^L \cup \gamma^R}$, the invariant regions $S_{10}^+ / S_{10}^-$ and
$s_1^+ / s_1^-$, Corollary 12, and convergence of $S_{10}^\pm$ in Sections 4 and 5 of
*Huygens Synchronization of Three Aligned Clocks* (`arXiv:2405.06585`,
`BuescuDanielloOliveiraSubimission.tex`, lines 990–993,
1015–1034, 1177–1188, 1386–1396, and 1434–1438):

1. **Right heteroclinic $\gamma^R$**: `curveRReal` and `curveR` obtained via internal
   $\pi$-rotation `centerRotSymm`, connecting `(2π, 0)` to `(π, 0)` inside `interior smallSquare4`,
   together with its characterization `mem_smallSquare4_inter_stableSet_iff` and
   `curveRReal_range_eq`.
2. **Graph representation**: strict monotonicity of `curveL` in the first coordinate, Lipschitz
   graph functions `sepCurveL` on `[0, π]` and `sepCurveEta` on `[0, 2π]`, and characterizations
   of `Set.range curveL` and `Set.range curveR`.
3. **Separatrix, split regions, and dynamics**: `separatrixEta`, its compactness and step
   invariance, the open split regions `squareSetPlus`, `squareSetMinus`, `smallSquare1Plus`, and
   `smallSquare1Minus`, exit of orbits from `smallSquare1Plus` / `smallSquare1Minus` into
   `interior smallSquare2` / `interior smallSquare3`, convergence of `squareSetPlus` to `(π, π)`
   and `squareSetMinus` to `(π, -π)`, and strong invariance of `squareSetPlus` and
   `squareSetMinus`.

## Main declarations

- `Papers.arxiv_2405_06585.curveRReal`,
  `Papers.arxiv_2405_06585.curveR`,
  `Papers.arxiv_2405_06585.isEmbedding_curveR`,
  `Papers.arxiv_2405_06585.mem_smallSquare4_inter_stableSet_iff`,
  `Papers.arxiv_2405_06585.curveRReal_range_eq`
- `Papers.arxiv_2405_06585.curveL_strictMono_fst`,
  `Papers.arxiv_2405_06585.sepCurveL`,
  `Papers.arxiv_2405_06585.continuous_sepCurveL`,
  `Papers.arxiv_2405_06585.sepCurveL_sub_abs_lt`,
  `Papers.arxiv_2405_06585.mem_range_curveL_iff`
- `Papers.arxiv_2405_06585.sepCurveEta`,
  `Papers.arxiv_2405_06585.continuous_sepCurveEta`,
  `Papers.arxiv_2405_06585.lipschitzWith_one_sepCurveEta`,
  `Papers.arxiv_2405_06585.mem_range_curveR_iff`
- `Papers.arxiv_2405_06585.separatrixEta`,
  `Papers.arxiv_2405_06585.separatrixEta_eq_graph`,
  `Papers.arxiv_2405_06585.separatrixEta_eq_closure`,
  `Papers.arxiv_2405_06585.stepMap_image_separatrixEta`
- `Papers.arxiv_2405_06585.squareSetPlus`,
  `Papers.arxiv_2405_06585.squareSetMinus`,
  `Papers.arxiv_2405_06585.smallSquare1Plus`,
  `Papers.arxiv_2405_06585.smallSquare1Minus`,
  `Papers.arxiv_2405_06585.smallSquare1Plus_eventually_mem_interior_smallSquare2`,
  `Papers.arxiv_2405_06585.smallSquare1Minus_eventually_mem_interior_smallSquare3`,
  `Papers.arxiv_2405_06585.squareSetPlus_subset_stableSet`,
  `Papers.arxiv_2405_06585.squareSetMinus_subset_stableSet`,
  `Papers.arxiv_2405_06585.stepMap_image_squareSetPlus`,
  `Papers.arxiv_2405_06585.stepMap_image_squareSetMinus`

## Source correspondence

`BuescuDanielloOliveiraSubimission.tex`:
- Section 4, lines 990–993 (`\label{Thm: Main}`), lines 1015–1034 (`\gamma^R`, $S_{10}^\pm$),
  lines 1177–1188 ($s_1^\pm$, $\gamma^R$, $\eta = \overline{\gamma^L \cup \gamma^R}$), and
  lines 1386–1396 (exit from $s_1^\pm$ into $s_2, s_3$).
- Section 5, lines 1434–1438 ($\eta = \overline{\gamma^L \cup \gamma^R \cup \{(\pi, 0)\}}$,
  convergence of $S_{10}^+$ to $(\pi, \pi)$).
-/

public section

namespace Papers.arxiv_2405_06585

open scoped Topology NNReal

section RightHeteroclinic

private lemma centerRotSymm_involutive (z : ℝ × ℝ) : centerRotSymm (centerRotSymm z) = z := by
  simp only [centerRotSymm_apply]; exact Prod.ext (by ring) (neg_neg _)

private lemma centerRotSymm_pi_zero' : centerRotSymm (Real.pi, 0) = (Real.pi, 0) := by
  simp only [centerRotSymm_apply, neg_zero]; exact Prod.ext (by ring) rfl

private lemma centerRotSymm_zero_zero : centerRotSymm (0, 0) = (2 * Real.pi, 0) := by
  simp only [centerRotSymm_apply, sub_zero, neg_zero]

private lemma centerRotSymm_pi_pi : centerRotSymm (Real.pi, Real.pi) = (Real.pi, -Real.pi) := by
  simp only [centerRotSymm_apply]; exact Prod.ext (by ring) rfl

private lemma centerRotSymm_image_interior_smallSquare1 :
    centerRotSymm '' interior smallSquare1 = interior smallSquare4 := by
  rw [centerRotSymm.image_interior, centerRotSymm_image_smallSquare1]

private lemma centerRotSymm_image_interior_smallSquare3 :
    centerRotSymm '' interior smallSquare3 = interior smallSquare2 := by
  rw [centerRotSymm.image_interior, centerRotSymm_image_smallSquare3]

private lemma centerRotSymm_image_interior_squareSet :
    centerRotSymm '' interior (squareSet 1 0) = interior (squareSet 1 0) := by
  rw [centerRotSymm.image_interior, ← centerRotSymm_image_squareSet]

/-- Real-parameterized right stable heteroclinic curve $\gamma^R$ inside `interior smallSquare4`
connecting `(2 * Real.pi, 0)` (as `t → -∞`) to `(Real.pi, 0)` (as `t → +∞`). -/
@[expose] noncomputable def curveRReal (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) (t : ℝ) :
    ℝ × ℝ :=
  centerRotSymm (curveLReal a ha0 ha1 t)

/-- Definitional equation for `curveRReal`. -/
lemma curveRReal_def (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) (t : ℝ) :
    curveRReal a ha0 ha1 t = centerRotSymm (curveLReal a ha0 ha1 t) := rfl

private lemma range_curveRReal_eq_image {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Set.range (curveRReal a ha0 ha1) = centerRotSymm '' Set.range (curveLReal a ha0 ha1) := by
  ext z; simp only [Set.mem_range, Set.mem_image, curveRReal_def]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨_, ⟨t, rfl⟩, ht⟩, fun ⟨_, ⟨t, rfl⟩, ht⟩ ↦ ⟨t, ht⟩⟩

/-- Continuity of `curveRReal a ha0 ha1`. -/
theorem continuous_curveRReal {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Continuous (curveRReal a ha0 ha1) :=
  centerRotSymm.continuous.comp (continuous_curveLReal ha0 ha1)

/-- Flow conjugacy: shifting `curveRReal` by `1` applies `stepMap a`. -/
theorem curveRReal_add_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (t : ℝ) :
    curveRReal a ha0 ha1 (t + 1) = stepMap a (curveRReal a ha0 ha1 t) := by
  rw [curveRReal_def, curveRReal_def, curveLReal_add_one, stepMap_centerRotSymm]

/-- Backward step conjugacy on `curveRReal`. -/
theorem stepHomeomorph_symm_curveRReal {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (t : ℝ) :
    (stepHomeomorph a ha0 ha1).symm (curveRReal a ha0 ha1 t) =
      curveRReal a ha0 ha1 (t - 1) := by
  rw [curveRReal_def, curveRReal_def, stepHomeomorph_symm_centerRotSymm,
    stepHomeomorph_symm_curveLReal]

/-- Forward iterate evaluation along `curveRReal`. -/
theorem stepMap_iterate_curveRReal {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (n : ℕ) (t : ℝ) :
    (stepMap a)^[n] (curveRReal a ha0 ha1 t) = curveRReal a ha0 ha1 (t + n) := by
  rw [curveRReal_def, curveRReal_def, equivariant_iterate_nat (stepMap_centerRotSymm a),
    stepMap_iterate_curveLReal]

/-- Every point on `curveRReal` lies inside `interior smallSquare4`. -/
theorem curveRReal_mem_interior_smallSquare4 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (t : ℝ) :
    curveRReal a ha0 ha1 t ∈ interior smallSquare4 := by
  rw [curveRReal_def, ← centerRotSymm_image_interior_smallSquare1]
  exact Set.mem_image_of_mem _ (curveLReal_mem_interior_smallSquare1 ha0 ha1 t)

/-- Strict horizontal-cone monotonicity along `curveRReal` (decreasing first coordinate). -/
theorem curveRReal_horizCone {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) {t₁ t₂ : ℝ} (ht : t₁ < t₂) :
    (curveRReal a ha0 ha1 t₂).1 < (curveRReal a ha0 ha1 t₁).1 ∧
      |(curveRReal a ha0 ha1 t₁).2 - (curveRReal a ha0 ha1 t₂).2| <
        (curveRReal a ha0 ha1 t₁).1 - (curveRReal a ha0 ha1 t₂).1 := by
  obtain ⟨h1, h2⟩ := curveLReal_horizCone ha0 ha1 ht
  simp only [curveRReal_def, centerRotSymm_apply]
  refine ⟨by linarith, ?_⟩
  rw [show -(curveLReal a ha0 ha1 t₁).2 - -(curveLReal a ha0 ha1 t₂).2 =
    -((curveLReal a ha0 ha1 t₁).2 - (curveLReal a ha0 ha1 t₂).2) by ring, abs_neg]
  linarith

/-- Injectivity of `curveRReal`. -/
theorem injective_curveRReal {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Function.Injective (curveRReal a ha0 ha1) :=
  centerRotSymm.injective.comp (injective_curveLReal ha0 ha1)

/-- Backward limit `(2 * Real.pi, 0)` of `curveRReal t` as `t → -∞`. -/
theorem tendsto_curveRReal_atBot {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Filter.Tendsto (curveRReal a ha0 ha1) Filter.atBot (𝓝 (2 * Real.pi, 0)) := by
  rw [← centerRotSymm_zero_zero]
  exact (centerRotSymm.continuous.continuousAt.tendsto.comp
    (tendsto_curveLReal_atBot ha0 ha1)).congr fun t ↦ (curveRReal_def a ha0 ha1 t).symm

/-- Forward limit `(Real.pi, 0)` of `curveRReal t` as `t → +∞`. -/
theorem tendsto_curveRReal_atTop {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Filter.Tendsto (curveRReal a ha0 ha1) Filter.atTop (𝓝 (Real.pi, 0)) := by
  rw [← centerRotSymm_pi_zero']
  exact (centerRotSymm.continuous.continuousAt.tendsto.comp
    (tendsto_curveLReal_atTop ha0 ha1)).congr fun t ↦ (curveRReal_def a ha0 ha1 t).symm

/-- Every point on `curveRReal` lies in `stableSet a (Real.pi, 0)`. -/
theorem curveRReal_mem_stableSet {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (t : ℝ) :
    curveRReal a ha0 ha1 t ∈ stableSet a (Real.pi, 0) := by
  have h := equivariant_image_stableSet (stepMap_centerRotSymm a) (Real.pi, 0)
  rw [centerRotSymm_pi_zero'] at h
  rw [← h, curveRReal_def]
  exact Set.mem_image_of_mem _ (curveLReal_mem_stableSet ha0 ha1 t)

/-- Characterization of `stableSet a (Real.pi, 0)` inside `smallSquare4`. -/
theorem mem_smallSquare4_inter_stableSet_iff {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {z : ℝ × ℝ} (hz : z ∈ smallSquare4) :
    z ∈ stableSet a (Real.pi, 0) ↔
      z = (Real.pi, 0) ∨ z ∈ Set.range (curveRReal a ha0 ha1) := by
  have hw_mem : centerRotSymm z ∈ smallSquare1 := by
    rw [← centerRotSymm_image_smallSquare4]; exact Set.mem_image_of_mem _ hz
  have hst : z ∈ stableSet a (Real.pi, 0) ↔ centerRotSymm z ∈ stableSet a (Real.pi, 0) := by
    have h := equivariant_image_stableSet (stepMap_centerRotSymm a) (Real.pi, 0)
    rw [centerRotSymm_pi_zero'] at h
    conv_lhs => rw [← h, centerRotSymm.image_eq_preimage_symm]
    simp only [Set.mem_preimage, centerRotSymm_symm_apply, centerRotSymm_apply]
  have hpi : z = (Real.pi, 0) ↔ centerRotSymm z = (Real.pi, 0) :=
    ⟨fun h ↦ h ▸ centerRotSymm_pi_zero', fun h ↦ by
      have h' := congr_arg centerRotSymm h
      rwa [centerRotSymm_involutive, centerRotSymm_pi_zero'] at h'⟩
  have hrng : z ∈ Set.range (curveRReal a ha0 ha1) ↔
      centerRotSymm z ∈ Set.range (curveLReal a ha0 ha1) :=
    ⟨fun ⟨t, ht⟩ ↦ ⟨t, by rw [← ht, curveRReal_def, centerRotSymm_involutive]⟩,
      fun ⟨t, ht⟩ ↦ ⟨t, by rw [curveRReal_def, ht, centerRotSymm_involutive]⟩⟩
  rw [hst, hpi, hrng]
  exact mem_smallSquare1_inter_stableSet_iff ha0 ha1 hw_mem

/-- Exact characterization of `Set.range (curveRReal a ha0 ha1)` as
`interior smallSquare4 ∩ stableSet a (Real.pi, 0)`. -/
theorem curveRReal_range_eq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Set.range (curveRReal a ha0 ha1) = interior smallSquare4 ∩ stableSet a (Real.pi, 0) := by
  have hst := equivariant_image_stableSet (stepMap_centerRotSymm a) (Real.pi, 0)
  rw [centerRotSymm_pi_zero'] at hst
  rw [range_curveRReal_eq_image ha0 ha1, curveLReal_range_eq ha0 ha1,
    Set.image_inter centerRotSymm.injective, centerRotSymm_image_interior_smallSquare1, hst]

/-- Compactified topological embedding `curveR : Set.Icc (0 : ℝ) 1 → ℝ × ℝ` representing the
right heteroclinic curve $\gamma^R$ connecting `(2 * Real.pi, 0)` to `(Real.pi, 0)`. -/
@[expose] noncomputable def curveR (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6)
    (s : Set.Icc (0 : ℝ) 1) : ℝ × ℝ :=
  centerRotSymm (curveL a ha0 ha1 s)

/-- Definitional equation for `curveR`. -/
lemma curveR_def (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) (s : Set.Icc (0 : ℝ) 1) :
    curveR a ha0 ha1 s = centerRotSymm (curveL a ha0 ha1 s) := rfl

/-- Left endpoint of `curveR` is `(2 * Real.pi, 0)`. -/
@[simp, grind =] theorem curveR_zero (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    curveR a ha0 ha1 ⟨0, le_rfl, zero_le_one⟩ = (2 * Real.pi, 0) := by
  rw [curveR_def, curveL_zero, centerRotSymm_zero_zero]

/-- Right endpoint of `curveR` is `(Real.pi, 0)`. -/
@[simp, grind =] theorem curveR_one (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    curveR a ha0 ha1 ⟨1, zero_le_one, le_rfl⟩ = (Real.pi, 0) := by
  rw [curveR_def, curveL_one, centerRotSymm_pi_zero']

/-- Interior evaluation of `curveR` on `s.1 ∈ Set.Ioo 0 1`. -/
lemma curveR_of_mem_Ioo {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) {s : Set.Icc (0 : ℝ) 1}
    (hs : s.1 ∈ Set.Ioo (0 : ℝ) 1) :
    curveR a ha0 ha1 s = curveRReal a ha0 ha1 (unitIntervalEquivReal ⟨s.1, hs⟩) := by
  rw [curveR_def, curveL_of_mem_Ioo ha0 ha1 hs, curveRReal_def]

/-- Continuity of `curveR` on `[0, 1]`. -/
theorem continuous_curveR {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Continuous (curveR a ha0 ha1) :=
  centerRotSymm.continuous.comp (continuous_curveL ha0 ha1)

/-- Injectivity of `curveR`. -/
theorem injective_curveR {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Function.Injective (curveR a ha0 ha1) :=
  centerRotSymm.injective.comp (injective_curveL ha0 ha1)

/-- `curveR` is a topological embedding of `[0, 1]` into `ℝ × ℝ`. -/
theorem isEmbedding_curveR {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Topology.IsEmbedding (curveR a ha0 ha1) :=
  centerRotSymm.isEmbedding.comp (isEmbedding_curveL ha0 ha1)

/-- Every interior parameter point `s ∈ (0, 1)` of `curveR` lies in `interior smallSquare4`. -/
theorem curveR_Ioo_mem_interior_smallSquare4 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {s : Set.Icc (0 : ℝ) 1} (hs : s.1 ∈ Set.Ioo (0 : ℝ) 1) :
    curveR a ha0 ha1 s ∈ interior smallSquare4 := by
  rw [curveR_def, ← centerRotSymm_image_interior_smallSquare1]
  exact Set.mem_image_of_mem _ (curveL_Ioo_mem_interior_smallSquare1 ha0 ha1 hs)

/-- Every point on `curveR` lies in `smallSquare4`. -/
theorem curveR_mem_smallSquare4 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (s : Set.Icc (0 : ℝ) 1) :
    curveR a ha0 ha1 s ∈ smallSquare4 := by
  rw [curveR_def, ← centerRotSymm_image_smallSquare1]
  exact Set.mem_image_of_mem _ (curveL_mem_smallSquare1 ha0 ha1 s)

/-- Exact image of `curveR`. -/
theorem range_curveR {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Set.range (curveR a ha0 ha1) =
      insert (2 * Real.pi, 0) (insert (Real.pi, 0) (Set.range (curveRReal a ha0 ha1))) := by
  have h1 : Set.range (curveR a ha0 ha1) = centerRotSymm '' Set.range (curveL a ha0 ha1) := by
    ext z; simp only [Set.mem_range, Set.mem_image, curveR_def]
    exact ⟨fun ⟨s, hs⟩ ↦ ⟨_, ⟨s, rfl⟩, hs⟩, fun ⟨_, ⟨s, rfl⟩, hs⟩ ↦ ⟨s, hs⟩⟩
  rw [h1, range_curveL ha0 ha1, Set.image_insert_eq, Set.image_insert_eq,
    centerRotSymm_zero_zero, centerRotSymm_pi_zero', ← range_curveRReal_eq_image ha0 ha1]

end RightHeteroclinic

section GraphRepresentation

private lemma mem_interior_squareSet_one_zero_iff_uv (z : ℝ × ℝ) :
    z ∈ interior (squareSet 1 0) ↔
      0 < uCoord z ∧ uCoord z < 2 * Real.pi ∧ -2 * Real.pi < vCoord z ∧ vCoord z < 0 := by
  rw [mem_interior_squareSet_iff_uv]
  simp only [Int.cast_one, Int.cast_zero, sub_self, mul_zero, zero_mul, zero_sub, mul_one]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, by linarith, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, by linarith, h4⟩⟩

private lemma smallSquare1_fst_mem_Icc {z : ℝ × ℝ} (hz : z ∈ smallSquare1) :
    z.1 ∈ Set.Icc 0 Real.pi := by
  rw [mem_smallSquare1_iff] at hz; exact ⟨by linarith, by linarith⟩

private lemma interior_smallSquare1_fst_mem_Ioo {z : ℝ × ℝ} (hz : z ∈ interior smallSquare1) :
    z.1 ∈ Set.Ioo 0 Real.pi := by
  rw [mem_interior_smallSquare1_iff_uv, uCoord_def, vCoord_def] at hz
  exact ⟨by linarith, by linarith⟩

private lemma interior_squareSet_fst_mem_Ioo {z : ℝ × ℝ} (hz : z ∈ interior (squareSet 1 0)) :
    z.1 ∈ Set.Ioo 0 (2 * Real.pi) := by
  rw [mem_interior_squareSet_one_zero_iff_uv, uCoord_def, vCoord_def] at hz
  exact ⟨by linarith, by linarith⟩

/-- Strict monotonicity of the first coordinate of `curveL` on `[0, 1]`. -/
theorem curveL_strictMono_fst {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    StrictMono (fun s ↦ (curveL a ha0 ha1 s).1) := by
  have heq : (fun s ↦ (curveL a ha0 ha1 s).1) =
      fun s ↦ (compactifyIcc (curveLReal a ha0 ha1) (0, 0) (Real.pi, 0) s).1 :=
    funext fun s ↦ congr_arg Prod.fst (curveL_def a ha0 ha1 s)
  rw [heq]
  exact strictMono_comp_compactifyIcc Prod.fst
    (fun _ _ h ↦ (curveLReal_horizCone ha0 ha1 h).1)
    (fun t ↦ (interior_smallSquare1_fst_mem_Ioo
      (curveLReal_mem_interior_smallSquare1 ha0 ha1 t)).1)
    (fun t ↦ (interior_smallSquare1_fst_mem_Ioo
      (curveLReal_mem_interior_smallSquare1 ha0 ha1 t)).2)
    Real.pi_pos

private lemma exists_curveL_fst {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) {x : ℝ}
    (hx : x ∈ Set.Icc 0 Real.pi) :
    ∃ s : Set.Icc (0 : ℝ) 1, (curveL a ha0 ha1 s).1 = x := by
  let p : ℝ → Set.Icc (0 : ℝ) 1 := Set.projIcc 0 1 zero_le_one
  let g : ℝ → ℝ := fun s ↦ (curveL a ha0 ha1 (p s)).1
  have hg_cont : Continuous g :=
    (continuous_fst.comp (continuous_curveL ha0 ha1)).comp continuous_projIcc
  have hp0 : p 0 = ⟨0, le_rfl, zero_le_one⟩ :=
    Set.projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩
  have hp1 : p 1 = ⟨1, zero_le_one, le_rfl⟩ :=
    Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩
  have hg0 : g 0 = 0 := by dsimp [g]; rw [hp0, curveL_zero]
  have hg1 : g 1 = Real.pi := by dsimp [g]; rw [hp1, curveL_one]
  have hiv := intermediate_value_Icc zero_le_one hg_cont.continuousOn
  rw [hg0, hg1] at hiv
  obtain ⟨s, hs, hgs⟩ := hiv hx
  refine ⟨⟨s, hs⟩, ?_⟩
  have hps : p s = ⟨s, hs⟩ := Set.projIcc_of_mem zero_le_one hs
  simpa [g, hps] using hgs

/-- Graph function on `[0, Real.pi]` (extended by `0` outside) whose graph over `[0, Real.pi]`
is `Set.range (curveL a ha0 ha1)`. -/
noncomputable def sepCurveL (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) (x : ℝ) : ℝ :=
  if hx : x ∈ Set.Icc 0 Real.pi then
    (curveL a ha0 ha1 (Classical.choose (exists_curveL_fst ha0 ha1 hx))).2
  else 0

/-- Evaluation of `sepCurveL` at the first coordinate of any point on `curveL`. -/
theorem sepCurveL_curveL {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (s : Set.Icc (0 : ℝ) 1) :
    sepCurveL a ha0 ha1 (curveL a ha0 ha1 s).1 = (curveL a ha0 ha1 s).2 := by
  have hx : (curveL a ha0 ha1 s).1 ∈ Set.Icc 0 Real.pi :=
    smallSquare1_fst_mem_Icc (curveL_mem_smallSquare1 ha0 ha1 s)
  simp only [sepCurveL, hx, ↓reduceDIte]
  have hspec := Classical.choose_spec (exists_curveL_fst ha0 ha1 hx)
  rw [(curveL_strictMono_fst ha0 ha1).injective hspec]

/-- Evaluation `sepCurveL a ha0 ha1 0 = 0`. -/
@[simp, grind =] theorem sepCurveL_zero (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    sepCurveL a ha0 ha1 0 = 0 := by
  have h := sepCurveL_curveL ha0 ha1 ⟨0, le_rfl, zero_le_one⟩
  rw [curveL_zero] at h
  exact h

/-- Evaluation `sepCurveL a ha0 ha1 Real.pi = 0`. -/
@[simp, grind =] theorem sepCurveL_pi (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    sepCurveL a ha0 ha1 Real.pi = 0 := by
  have h := sepCurveL_curveL ha0 ha1 ⟨1, zero_le_one, le_rfl⟩
  rw [curveL_one] at h
  exact h

/-- Outside `[0, Real.pi]` to the left, `sepCurveL` vanishes. -/
theorem sepCurveL_of_le_zero {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) {x : ℝ} (hx : x ≤ 0) :
    sepCurveL a ha0 ha1 x = 0 := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · exact sepCurveL_zero a ha0 ha1
  · have hnx : ¬ x ∈ Set.Icc 0 Real.pi := fun h ↦ absurd h.1 (not_le.mpr hlt)
    simp only [sepCurveL, hnx, ↓reduceDIte]

/-- Outside `[0, Real.pi]` to the right, `sepCurveL` vanishes. -/
theorem sepCurveL_of_pi_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) {x : ℝ} (hx : Real.pi ≤ x) :
    sepCurveL a ha0 ha1 x = 0 := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · exact sepCurveL_pi a ha0 ha1
  · have hnx : ¬ x ∈ Set.Icc 0 Real.pi := fun h ↦ absurd h.2 (not_le.mpr hlt)
    simp only [sepCurveL, hnx, ↓reduceDIte]

/-- Continuity of `sepCurveL a ha0 ha1` on `ℝ`. -/
theorem continuous_sepCurveL {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Continuous (sepCurveL a ha0 ha1) := by
  let f : Set.Icc (0 : ℝ) 1 → Set.Icc 0 Real.pi := fun s ↦
    ⟨(curveL a ha0 ha1 s).1, smallSquare1_fst_mem_Icc (curveL_mem_smallSquare1 ha0 ha1 s)⟩
  have hf_cont : Continuous f :=
    Continuous.subtype_mk (continuous_fst.comp (continuous_curveL ha0 ha1)) _
  have hf_inj : Function.Injective f := fun s₁ s₂ h ↦
    (curveL_strictMono_fst ha0 ha1).injective (congr_arg Subtype.val h)
  have hf_surj : Function.Surjective f := fun ⟨x, hx⟩ ↦ by
    obtain ⟨s, hs⟩ := exists_curveL_fst ha0 ha1 hx
    exact ⟨s, Subtype.ext hs⟩
  have : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let e : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc 0 Real.pi :=
    hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)
  have hIcc_eq : (fun x : Set.Icc 0 Real.pi ↦ sepCurveL a ha0 ha1 x.1) =
      fun x ↦ (curveL a ha0 ha1 (e.symm x)).2 := by
    ext x
    have hx_fst : (curveL a ha0 ha1 (e.symm x)).1 = x.1 :=
      congr_arg Subtype.val (e.apply_symm_apply x)
    conv_lhs => rw [← hx_fst]
    exact sepCurveL_curveL ha0 ha1 (e.symm x)
  have hcont_Icc : ContinuousOn (sepCurveL a ha0 ha1) (Set.Icc 0 Real.pi) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun x : Set.Icc 0 Real.pi ↦ sepCurveL a ha0 ha1 x.1)
    rw [hIcc_eq]
    exact continuous_snd.comp ((continuous_curveL ha0 ha1).comp e.symm.continuous)
  have hcont_Iic : ContinuousOn (sepCurveL a ha0 ha1) (Set.Iic 0) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun x hx ↦ sepCurveL_of_le_zero ha0 ha1 hx
  have hcont_Ici : ContinuousOn (sepCurveL a ha0 ha1) (Set.Ici Real.pi) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun x hx ↦ sepCurveL_of_pi_le ha0 ha1 hx
  have hcont_Iic_pi : ContinuousOn (sepCurveL a ha0 ha1) (Set.Iic Real.pi) := by
    have hunion : Set.Iic (0 : ℝ) ∪ Set.Icc 0 Real.pi = Set.Iic Real.pi := by
      ext x; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun h ↦ h.elim (fun hx ↦ hx.trans Real.pi_pos.le) And.right,
        fun hx ↦ (le_total x 0).imp id fun h0 ↦ ⟨h0, hx⟩⟩
    rw [← hunion]
    exact hcont_Iic.union_of_isClosed hcont_Icc isClosed_Iic isClosed_Icc
  have huniv : Set.Iic Real.pi ∪ Set.Ici Real.pi = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_univ, iff_true]
    exact le_total x Real.pi
  rw [← continuousOn_univ, ← huniv]
  exact hcont_Iic_pi.union_of_isClosed hcont_Ici isClosed_Iic isClosed_Ici

private lemma sepCurveL_eq_curveLReal {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 Real.pi) :
    ∃ t : ℝ, (x, sepCurveL a ha0 ha1 x) = curveLReal a ha0 ha1 t := by
  obtain ⟨s, hs⟩ := exists_curveL_fst ha0 ha1 ⟨hx.1.le, hx.2.le⟩
  have hs0 : s.1 ≠ 0 := fun h0 ↦ by
    have : (curveL a ha0 ha1 s).1 = 0 := by
      rw [show s = ⟨0, le_rfl, zero_le_one⟩ from Subtype.ext h0, curveL_zero]
    linarith [hx.1]
  have hs1 : s.1 ≠ 1 := fun h1 ↦ by
    have : (curveL a ha0 ha1 s).1 = Real.pi := by
      rw [show s = ⟨1, zero_le_one, le_rfl⟩ from Subtype.ext h1, curveL_one]
    linarith [hx.2]
  have hsIoo : s.1 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne s.2.1 (Ne.symm hs0), lt_of_le_of_ne s.2.2 hs1⟩
  refine ⟨unitIntervalEquivReal ⟨s.1, hsIoo⟩, ?_⟩
  rw [← curveL_of_mem_Ioo ha0 ha1 hsIoo]
  exact Prod.ext hs.symm (by rw [← hs, sepCurveL_curveL ha0 ha1 s])

/-- For `x ∈ (0, Real.pi)`, `(x, sepCurveL a ha0 ha1 x)` lies in `interior smallSquare1`. -/
theorem sepCurveL_mem_interior_smallSquare1 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 Real.pi) :
    (x, sepCurveL a ha0 ha1 x) ∈ interior smallSquare1 := by
  obtain ⟨t, ht⟩ := sepCurveL_eq_curveLReal ha0 ha1 hx
  rw [ht]; exact curveLReal_mem_interior_smallSquare1 ha0 ha1 t

/-- For `x ∈ [0, Real.pi]`, `(x, sepCurveL a ha0 ha1 x)` lies in `smallSquare1`. -/
theorem sepCurveL_mem_smallSquare1 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) {x : ℝ}
    (hx : x ∈ Set.Icc 0 Real.pi) :
    (x, sepCurveL a ha0 ha1 x) ∈ smallSquare1 := by
  obtain ⟨s, hs⟩ := exists_curveL_fst ha0 ha1 hx
  rw [show (x, sepCurveL a ha0 ha1 x) = curveL a ha0 ha1 s from
    Prod.ext hs.symm (by rw [← hs, sepCurveL_curveL ha0 ha1 s])]
  exact curveL_mem_smallSquare1 ha0 ha1 s

/-- Strict horizontal-cone contraction of `sepCurveL` on `[0, Real.pi]` (including endpoints). -/
theorem sepCurveL_sub_abs_lt {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) {x₁ x₂ : ℝ}
    (hx₁ : 0 ≤ x₁) (hx : x₁ < x₂) (hx₂ : x₂ ≤ Real.pi) :
    |sepCurveL a ha0 ha1 x₁ - sepCurveL a ha0 ha1 x₂| < x₂ - x₁ := by
  rcases eq_or_lt_of_le hx₁ with rfl | hx₁_pos <;> rcases eq_or_lt_of_le hx₂ with rfl | hx₂_lt
  · simp [Real.pi_pos]
  · have hm := (mem_interior_smallSquare1_iff_uv _).mp
      (sepCurveL_mem_interior_smallSquare1 ha0 ha1 ⟨hx, hx₂_lt⟩)
    rw [uCoord_apply, vCoord_apply] at hm
    rw [sepCurveL_zero, zero_sub, abs_neg, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · have hm := (mem_interior_smallSquare1_iff_uv _).mp
      (sepCurveL_mem_interior_smallSquare1 ha0 ha1 ⟨hx₁_pos, hx⟩)
    rw [uCoord_apply, vCoord_apply] at hm
    rw [sepCurveL_pi, sub_zero, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨t₁, ht₁⟩ := sepCurveL_eq_curveLReal ha0 ha1 ⟨hx₁_pos, hx.trans hx₂_lt⟩
    obtain ⟨t₂, ht₂⟩ := sepCurveL_eq_curveLReal ha0 ha1 ⟨hx₁_pos.trans hx, hx₂_lt⟩
    have ht : t₁ < t₂ := by
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hgt
      · linarith [congr_arg Prod.fst (ht₁.trans ht₂.symm)]
      · have hfst := (curveLReal_horizCone ha0 ha1 hgt).1
        rw [← ht₁, ← ht₂] at hfst; linarith
    have hcone := (curveLReal_horizCone ha0 ha1 ht).2
    rw [← ht₁, ← ht₂] at hcone
    exact hcone

/-- Graph characterization of `Set.range (curveL a ha0 ha1)`. -/
theorem mem_range_curveL_iff {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (z : ℝ × ℝ) :
    z ∈ Set.range (curveL a ha0 ha1) ↔
      z.1 ∈ Set.Icc 0 Real.pi ∧ z.2 = sepCurveL a ha0 ha1 z.1 := by
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨smallSquare1_fst_mem_Icc (curveL_mem_smallSquare1 ha0 ha1 s),
      (sepCurveL_curveL ha0 ha1 s).symm⟩
  · rintro ⟨hx, hy⟩
    obtain ⟨s, hs⟩ := exists_curveL_fst ha0 ha1 hx
    refine ⟨s, Prod.ext hs ?_⟩
    rw [← sepCurveL_curveL ha0 ha1 s, hs, hy]

/-- Graph function on `[0, 2 * Real.pi]` (extended by `0` outside) representing the separatrix
$\eta = \overline{\gamma^L \cup \gamma^R}$. -/
@[expose] noncomputable def sepCurveEta (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) (x : ℝ) : ℝ :=
  if x ≤ Real.pi then sepCurveL a ha0 ha1 x else -sepCurveL a ha0 ha1 (2 * Real.pi - x)

/-- Definitional equation for `sepCurveEta`. -/
lemma sepCurveEta_def (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) (x : ℝ) :
    sepCurveEta a ha0 ha1 x =
      if x ≤ Real.pi then sepCurveL a ha0 ha1 x else -sepCurveL a ha0 ha1 (2 * Real.pi - x) :=
  rfl

/-- On `(-∞, Real.pi]`, `sepCurveEta` agrees with `sepCurveL`. -/
theorem sepCurveEta_eq_sepCurveL {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) {x : ℝ}
    (hx : x ≤ Real.pi) : sepCurveEta a ha0 ha1 x = sepCurveL a ha0 ha1 x := by
  simp only [sepCurveEta_def, hx, ↓reduceIte]

/-- Odd symmetry of `sepCurveEta` around `x = Real.pi`. -/
theorem sepCurveEta_two_pi_sub (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) (x : ℝ) :
    sepCurveEta a ha0 ha1 (2 * Real.pi - x) = -sepCurveEta a ha0 ha1 x := by
  rw [sepCurveEta_def, sepCurveEta_def]
  split_ifs with h1 h2 h2
  · have hpi : x = Real.pi := by linarith
    rw [hpi, show 2 * Real.pi - Real.pi = Real.pi by ring, sepCurveL_pi, neg_zero]
  · rw [neg_neg]
  · rw [show 2 * Real.pi - (2 * Real.pi - x) = x by ring]
  · exfalso; linarith

/-- Evaluation `sepCurveEta a ha0 ha1 0 = 0`. -/
@[simp, grind =] theorem sepCurveEta_zero (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    sepCurveEta a ha0 ha1 0 = 0 := by
  rw [sepCurveEta_eq_sepCurveL ha0 ha1 Real.pi_pos.le, sepCurveL_zero]

/-- Evaluation `sepCurveEta a ha0 ha1 Real.pi = 0`. -/
@[simp, grind =] theorem sepCurveEta_pi (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    sepCurveEta a ha0 ha1 Real.pi = 0 := by
  rw [sepCurveEta_eq_sepCurveL ha0 ha1 le_rfl, sepCurveL_pi]

/-- Evaluation `sepCurveEta a ha0 ha1 (2 * Real.pi) = 0`. -/
@[simp, grind =] theorem sepCurveEta_two_pi (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    sepCurveEta a ha0 ha1 (2 * Real.pi) = 0 := by
  have h := sepCurveEta_two_pi_sub a ha0 ha1 0
  rwa [sub_zero, sepCurveEta_zero, neg_zero] at h

/-- Outside `[0, 2 * Real.pi]` to the left, `sepCurveEta` vanishes. -/
theorem sepCurveEta_of_le_zero {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) {x : ℝ} (hx : x ≤ 0) :
    sepCurveEta a ha0 ha1 x = 0 := by
  rw [sepCurveEta_eq_sepCurveL ha0 ha1 (hx.trans Real.pi_pos.le), sepCurveL_of_le_zero ha0 ha1 hx]

/-- Outside `[0, 2 * Real.pi]` to the right, `sepCurveEta` vanishes. -/
theorem sepCurveEta_of_two_pi_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) {x : ℝ}
    (hx : 2 * Real.pi ≤ x) : sepCurveEta a ha0 ha1 x = 0 := by
  have h := sepCurveEta_two_pi_sub a ha0 ha1 (2 * Real.pi - x)
  rw [show 2 * Real.pi - (2 * Real.pi - x) = x by ring] at h
  rw [h, sepCurveEta_of_le_zero ha0 ha1 (by linarith), neg_zero]

private lemma sepCurveEta_eq_neg_sepCurveL {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) {x : ℝ}
    (hx : Real.pi ≤ x) :
    sepCurveEta a ha0 ha1 x = -sepCurveL a ha0 ha1 (2 * Real.pi - x) := by
  have h := sepCurveEta_two_pi_sub a ha0 ha1 (2 * Real.pi - x)
  rw [show 2 * Real.pi - (2 * Real.pi - x) = x by ring] at h
  rw [h, sepCurveEta_eq_sepCurveL ha0 ha1 (by linarith)]

/-- Continuity of `sepCurveEta a ha0 ha1` on `ℝ`. -/
theorem continuous_sepCurveEta {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Continuous (sepCurveEta a ha0 ha1) := by
  have hfun : sepCurveEta a ha0 ha1 = fun x ↦
      if x ≤ Real.pi then sepCurveL a ha0 ha1 x else -sepCurveL a ha0 ha1 (2 * Real.pi - x) :=
    funext fun x ↦ sepCurveEta_def a ha0 ha1 x
  rw [hfun]
  refine continuous_if_le continuous_id continuous_const
    (continuous_sepCurveL ha0 ha1).continuousOn ?_ fun x hx ↦ ?_
  · exact (((continuous_sepCurveL ha0 ha1).comp
      (continuous_const.sub continuous_id)).neg).continuousOn
  · have hx' : x = Real.pi := hx
    rw [hx', show 2 * Real.pi - Real.pi = Real.pi by ring, sepCurveL_pi, neg_zero]

/-- Strict horizontal-cone contraction of `sepCurveEta` on `[0, 2 * Real.pi]`. -/
theorem sepCurveEta_sub_abs_lt {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) {x₁ x₂ : ℝ}
    (hx₁ : 0 ≤ x₁) (hx : x₁ < x₂) (hx₂ : x₂ ≤ 2 * Real.pi) :
    |sepCurveEta a ha0 ha1 x₁ - sepCurveEta a ha0 ha1 x₂| < x₂ - x₁ := by
  rcases le_or_gt x₂ Real.pi with hx₂_pi | hpi_x₂
  · rw [sepCurveEta_eq_sepCurveL ha0 ha1 (hx.le.trans hx₂_pi),
      sepCurveEta_eq_sepCurveL ha0 ha1 hx₂_pi]
    exact sepCurveL_sub_abs_lt ha0 ha1 hx₁ hx hx₂_pi
  · rcases le_total Real.pi x₁ with hpi_x₁ | hx₁_pi
    · rw [sepCurveEta_eq_neg_sepCurveL ha0 ha1 hpi_x₁,
        sepCurveEta_eq_neg_sepCurveL ha0 ha1 (hpi_x₁.trans hx.le)]
      rw [show -sepCurveL a ha0 ha1 (2 * Real.pi - x₁) -
            -sepCurveL a ha0 ha1 (2 * Real.pi - x₂) =
          sepCurveL a ha0 ha1 (2 * Real.pi - x₂) - sepCurveL a ha0 ha1 (2 * Real.pi - x₁) by ring]
      have hlt := sepCurveL_sub_abs_lt ha0 ha1 (x₁ := 2 * Real.pi - x₂) (x₂ := 2 * Real.pi - x₁)
        (by linarith) (by linarith) (by linarith)
      linarith
    · rcases eq_or_lt_of_le hx₁_pi with rfl | hx₁_lt
      · rw [sepCurveEta_pi, sepCurveEta_eq_neg_sepCurveL ha0 ha1 hpi_x₂.le, zero_sub, neg_neg]
        have hlt := sepCurveL_sub_abs_lt ha0 ha1 (x₁ := 2 * Real.pi - x₂) (x₂ := Real.pi)
          (by linarith) (by linarith) le_rfl
        rw [sepCurveL_pi, sub_zero] at hlt
        linarith
      · have h1 := sepCurveL_sub_abs_lt ha0 ha1 hx₁ hx₁_lt le_rfl
        have h2 := sepCurveL_sub_abs_lt ha0 ha1 (x₁ := 2 * Real.pi - x₂) (x₂ := Real.pi)
          (by linarith) (by linarith) le_rfl
        rw [sepCurveL_pi, sub_zero] at h1 h2
        rw [sepCurveEta_eq_sepCurveL ha0 ha1 hx₁_pi,
          sepCurveEta_eq_neg_sepCurveL ha0 ha1 hpi_x₂.le]
        have htri : |sepCurveL a ha0 ha1 x₁ - -sepCurveL a ha0 ha1 (2 * Real.pi - x₂)| ≤
            |sepCurveL a ha0 ha1 x₁| + |sepCurveL a ha0 ha1 (2 * Real.pi - x₂)| := by
          rw [sub_neg_eq_add]; exact abs_add_le _ _
        linarith

/-- Global `1`-Lipschitz property of `sepCurveEta a ha0 ha1`. -/
theorem lipschitzWith_one_sepCurveEta {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    LipschitzWith 1 (sepCurveEta a ha0 ha1) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  let clamp : ℝ → ℝ := fun x ↦ max 0 (min (2 * Real.pi) x)
  have hclamp_eq : ∀ x : ℝ, sepCurveEta a ha0 ha1 (clamp x) = sepCurveEta a ha0 ha1 x := fun x ↦ by
    dsimp [clamp]
    rcases le_total x 0 with hx0 | h0x
    · rw [min_eq_right (hx0.trans (by linarith [Real.pi_pos])), max_eq_left hx0,
        sepCurveEta_zero, sepCurveEta_of_le_zero ha0 ha1 hx0]
    · rcases le_total x (2 * Real.pi) with hx2 | h2x
      · rw [min_eq_right hx2, max_eq_right h0x]
      · rw [min_eq_left h2x, max_eq_right (by linarith [Real.pi_pos]),
          sepCurveEta_two_pi, sepCurveEta_of_two_pi_le ha0 ha1 h2x]
  have hclamp_mem : ∀ x : ℝ, clamp x ∈ Set.Icc 0 (2 * Real.pi) := fun x ↦
    ⟨le_max_left _ _, max_le (by linarith [Real.pi_pos]) (min_le_left _ _)⟩
  have hclamp_lip : |clamp x₁ - clamp x₂| ≤ |x₁ - x₂| := by
    calc |clamp x₁ - clamp x₂|
        ≤ max |(0 : ℝ) - 0| |min (2 * Real.pi) x₁ - min (2 * Real.pi) x₂| :=
          abs_max_sub_max_le_max _ _ _ _
      _ = |min (2 * Real.pi) x₁ - min (2 * Real.pi) x₂| := by
          rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
      _ ≤ max |2 * Real.pi - 2 * Real.pi| |x₁ - x₂| := abs_min_sub_min_le_max _ _ _ _
      _ = |x₁ - x₂| := by rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  rw [← hclamp_eq x₁, ← hclamp_eq x₂]
  rcases lt_trichotomy (clamp x₁) (clamp x₂) with hlt | heq | hgt
  · have hlt' := sepCurveEta_sub_abs_lt ha0 ha1 (hclamp_mem x₁).1 hlt (hclamp_mem x₂).2
    rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hclamp_lip
    linarith
  · rw [heq, sub_self, abs_zero]; exact abs_nonneg _
  · have hlt' := sepCurveEta_sub_abs_lt ha0 ha1 (hclamp_mem x₂).1 hgt (hclamp_mem x₁).2
    rw [abs_sub_comm] at hlt'
    rw [abs_of_pos (sub_pos.mpr hgt)] at hclamp_lip
    linarith

/-- For `x ∈ (0, 2 * Real.pi)`, `(x, sepCurveEta a ha0 ha1 x)` lies in
`interior (squareSet 1 0)`. -/
theorem sepCurveEta_mem_interior_squareSet {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (2 * Real.pi)) :
    (x, sepCurveEta a ha0 ha1 x) ∈ interior (squareSet 1 0) := by
  have h1 := sepCurveEta_sub_abs_lt ha0 ha1 le_rfl hx.1 hx.2.le
  have h2 := sepCurveEta_sub_abs_lt ha0 ha1 hx.1.le hx.2 le_rfl
  rw [sepCurveEta_zero, zero_sub, abs_neg, abs_lt] at h1
  rw [sepCurveEta_two_pi, sub_zero, abs_lt] at h2
  rw [mem_interior_squareSet_one_zero_iff_uv, uCoord_apply, vCoord_apply]
  exact ⟨by linarith [h1.1], by linarith [h2.2], by linarith [h2.1], by linarith [h1.2]⟩

/-- Graph characterization of `Set.range (curveR a ha0 ha1)`. -/
theorem mem_range_curveR_iff {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (z : ℝ × ℝ) :
    z ∈ Set.range (curveR a ha0 ha1) ↔
      z.1 ∈ Set.Icc Real.pi (2 * Real.pi) ∧ z.2 = sepCurveEta a ha0 ha1 z.1 := by
  have hr : z ∈ Set.range (curveR a ha0 ha1) ↔ centerRotSymm z ∈ Set.range (curveL a ha0 ha1) :=
    ⟨fun ⟨s, hs⟩ ↦ ⟨s, by rw [← hs, curveR_def, centerRotSymm_involutive]⟩,
      fun ⟨s, hs⟩ ↦ ⟨s, by rw [curveR_def, hs, centerRotSymm_involutive]⟩⟩
  rw [hr, mem_range_curveL_iff ha0 ha1, centerRotSymm_apply]
  constructor
  · rintro ⟨⟨h1, h2⟩, hy⟩
    have hx : z.1 ∈ Set.Icc Real.pi (2 * Real.pi) := ⟨by linarith, by linarith⟩
    refine ⟨hx, ?_⟩
    rw [sepCurveEta_eq_neg_sepCurveL ha0 ha1 hx.1]
    linarith
  · rintro ⟨⟨h1, h2⟩, hy⟩
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [hy, sepCurveEta_eq_neg_sepCurveL ha0 ha1 h1, neg_neg]

end GraphRepresentation

section SeparatrixAndInvariantSplits

/-- Global separatrix $\eta = \gamma^L \cup \gamma^R$ inside `squareSet 1 0`. -/
@[expose] noncomputable def separatrixEta (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) : Set (ℝ × ℝ) :=
  Set.range (curveL a ha0 ha1) ∪ Set.range (curveR a ha0 ha1)

/-- Definitional equation for `separatrixEta`. -/
lemma separatrixEta_def (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    separatrixEta a ha0 ha1 = Set.range (curveL a ha0 ha1) ∪ Set.range (curveR a ha0 ha1) := rfl

/-- Graph representation of `separatrixEta` over `[0, 2 * Real.pi]`. -/
theorem separatrixEta_eq_graph {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    separatrixEta a ha0 ha1 =
      {z : ℝ × ℝ | z.1 ∈ Set.Icc 0 (2 * Real.pi) ∧ z.2 = sepCurveEta a ha0 ha1 z.1} := by
  ext z
  rw [separatrixEta_def, Set.mem_union, mem_range_curveL_iff ha0 ha1, mem_range_curveR_iff ha0 ha1]
  change (z.1 ∈ Set.Icc 0 Real.pi ∧ z.2 = sepCurveL a ha0 ha1 z.1) ∨
      (z.1 ∈ Set.Icc Real.pi (2 * Real.pi) ∧ z.2 = sepCurveEta a ha0 ha1 z.1) ↔
    z.1 ∈ Set.Icc 0 (2 * Real.pi) ∧ z.2 = sepCurveEta a ha0 ha1 z.1
  constructor
  · rintro (⟨h, hz⟩ | ⟨h, hz⟩)
    · exact ⟨⟨h.1, h.2.trans (by linarith [Real.pi_pos])⟩,
        hz.trans (sepCurveEta_eq_sepCurveL ha0 ha1 h.2).symm⟩
    · exact ⟨⟨Real.pi_pos.le.trans h.1, h.2⟩, hz⟩
  · rintro ⟨⟨h0, h2⟩, hz⟩
    rcases le_total z.1 Real.pi with hpi | hpi
    · exact Or.inl ⟨⟨h0, hpi⟩, hz.trans (sepCurveEta_eq_sepCurveL ha0 ha1 hpi)⟩
    · exact Or.inr ⟨⟨hpi, h2⟩, hz⟩

/-- Compactness of `separatrixEta`. -/
theorem isCompact_separatrixEta {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    IsCompact (separatrixEta a ha0 ha1) := by
  rw [separatrixEta_def]
  exact (isCompact_range (continuous_curveL ha0 ha1)).union
    (isCompact_range (continuous_curveR ha0 ha1))

/-- Closedness of `separatrixEta` in `ℝ × ℝ`. -/
theorem isClosed_separatrixEta {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    IsClosed (separatrixEta a ha0 ha1) :=
  (isCompact_separatrixEta ha0 ha1).isClosed

/-- Characterization of `separatrixEta` as the closure of the open heteroclinic union. -/
theorem separatrixEta_eq_closure {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    separatrixEta a ha0 ha1 =
      closure (Set.range (curveLReal a ha0 ha1) ∪ Set.range (curveRReal a ha0 ha1)) := by
  apply subset_antisymm
  · rw [separatrixEta_def, range_curveL ha0 ha1, range_curveR ha0 ha1]
    have h00 : (0, (0 : ℝ)) ∈
        closure (Set.range (curveLReal a ha0 ha1) ∪ Set.range (curveRReal a ha0 ha1)) :=
      mem_closure_of_tendsto (tendsto_curveLReal_atBot ha0 ha1)
        (Filter.Eventually.of_forall fun t ↦ Or.inl ⟨t, rfl⟩)
    have hpi0 : (Real.pi, (0 : ℝ)) ∈
        closure (Set.range (curveLReal a ha0 ha1) ∪ Set.range (curveRReal a ha0 ha1)) :=
      mem_closure_of_tendsto (tendsto_curveLReal_atTop ha0 ha1)
        (Filter.Eventually.of_forall fun t ↦ Or.inl ⟨t, rfl⟩)
    have h2pi0 : (2 * Real.pi, (0 : ℝ)) ∈
        closure (Set.range (curveLReal a ha0 ha1) ∪ Set.range (curveRReal a ha0 ha1)) :=
      mem_closure_of_tendsto (tendsto_curveRReal_atBot ha0 ha1)
        (Filter.Eventually.of_forall fun t ↦ Or.inr ⟨t, rfl⟩)
    have hsubL : Set.range (curveLReal a ha0 ha1) ⊆
        closure (Set.range (curveLReal a ha0 ha1) ∪ Set.range (curveRReal a ha0 ha1)) :=
      Set.subset_union_left.trans subset_closure
    have hsubR : Set.range (curveRReal a ha0 ha1) ⊆
        closure (Set.range (curveLReal a ha0 ha1) ∪ Set.range (curveRReal a ha0 ha1)) :=
      Set.subset_union_right.trans subset_closure
    exact Set.union_subset (Set.insert_subset h00 (Set.insert_subset hpi0 hsubL))
      (Set.insert_subset h2pi0 (Set.insert_subset hpi0 hsubR))
  · refine (isClosed_separatrixEta ha0 ha1).closure_subset_iff.mpr ?_
    rw [separatrixEta_def, range_curveL ha0 ha1, range_curveR ha0 ha1]
    exact Set.union_subset
      ((Set.subset_insert _ _).trans ((Set.subset_insert _ _).trans Set.subset_union_left))
      ((Set.subset_insert _ _).trans ((Set.subset_insert _ _).trans Set.subset_union_right))

/-- Strong invariance of `separatrixEta` under `stepMap a`. -/
theorem stepMap_image_separatrixEta {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    stepMap a '' separatrixEta a ha0 ha1 = separatrixEta a ha0 ha1 := by
  have hL : stepMap a '' Set.range (curveLReal a ha0 ha1) = Set.range (curveLReal a ha0 ha1) := by
    ext z; constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t + 1, curveLReal_add_one ha0 ha1 t⟩
    · rintro ⟨t, rfl⟩; refine ⟨curveLReal a ha0 ha1 (t - 1), ⟨t - 1, rfl⟩, ?_⟩
      rw [← curveLReal_add_one ha0 ha1, sub_add_cancel]
  have hR : stepMap a '' Set.range (curveRReal a ha0 ha1) = Set.range (curveRReal a ha0 ha1) := by
    ext z; constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t + 1, curveRReal_add_one ha0 ha1 t⟩
    · rintro ⟨t, rfl⟩; refine ⟨curveRReal a ha0 ha1 (t - 1), ⟨t - 1, rfl⟩, ?_⟩
      rw [← curveRReal_add_one ha0 ha1, sub_add_cancel]
  have h00 : stepMap a (0, 0) = (0, 0) := by
    have h := isFixedPt_stepMap_fixedPtP0 a 0 0; rwa [fixedPtP0_zero_zero] at h
  have h2pi0 : stepMap a (2 * Real.pi, 0) = (2 * Real.pi, 0) := by
    have h := isFixedPt_stepMap_fixedPtP0 a 1 0
    simp only [fixedPtP0_def, Int.cast_one, Int.cast_zero, mul_one, mul_zero, zero_mul] at h
    exact h
  have hpi0 : stepMap a (Real.pi, 0) = (Real.pi, 0) := isFixedPt_pi_zero a
  rw [separatrixEta_def, range_curveL ha0 ha1, range_curveR ha0 ha1, Set.image_union,
    Set.image_insert_eq, Set.image_insert_eq, Set.image_insert_eq, Set.image_insert_eq,
    h00, h2pi0, hpi0, hL, hR]

/-- Internal $\pi$-rotation `centerRotSymm` maps `separatrixEta` onto itself. -/
theorem centerRotSymm_image_separatrixEta {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    centerRotSymm '' separatrixEta a ha0 ha1 = separatrixEta a ha0 ha1 := by
  have hL : centerRotSymm '' Set.range (curveL a ha0 ha1) = Set.range (curveR a ha0 ha1) := by
    ext z; simp only [Set.mem_image, Set.mem_range, curveR_def]
    exact ⟨fun ⟨_, ⟨s, rfl⟩, hs⟩ ↦ ⟨s, hs⟩, fun ⟨s, hs⟩ ↦ ⟨_, ⟨s, rfl⟩, hs⟩⟩
  have hR : centerRotSymm '' Set.range (curveR a ha0 ha1) = Set.range (curveL a ha0 ha1) := by
    ext z; simp only [Set.mem_image, Set.mem_range, curveR_def]
    exact ⟨fun ⟨_, ⟨s, rfl⟩, hs⟩ ↦ ⟨s, by rw [← hs, centerRotSymm_involutive]⟩,
      fun ⟨s, hs⟩ ↦ ⟨_, ⟨s, rfl⟩, by rw [centerRotSymm_involutive, hs]⟩⟩
  rw [separatrixEta_def, Set.image_union, hL, hR, Set.union_comm]

/-- Upper open region $S_{10}^+ \subset \mathrm{int}(S_{10})$ above `separatrixEta`. -/
@[expose] noncomputable def squareSetPlus (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | z ∈ interior (squareSet 1 0) ∧ sepCurveEta a ha0 ha1 z.1 < z.2}

/-- Definitional equation for `squareSetPlus`. -/
lemma squareSetPlus_def (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    squareSetPlus a ha0 ha1 =
      {z : ℝ × ℝ | z ∈ interior (squareSet 1 0) ∧ sepCurveEta a ha0 ha1 z.1 < z.2} := rfl

/-- Membership characterization for `squareSetPlus`. -/
@[simp, grind =] lemma mem_squareSetPlus_iff (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) (z : ℝ × ℝ) :
    z ∈ squareSetPlus a ha0 ha1 ↔
      z ∈ interior (squareSet 1 0) ∧ sepCurveEta a ha0 ha1 z.1 < z.2 := Iff.rfl

/-- Lower open region $S_{10}^- \subset \mathrm{int}(S_{10})$ below `separatrixEta`. -/
@[expose] noncomputable def squareSetMinus (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | z ∈ interior (squareSet 1 0) ∧ z.2 < sepCurveEta a ha0 ha1 z.1}

/-- Definitional equation for `squareSetMinus`. -/
lemma squareSetMinus_def (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    squareSetMinus a ha0 ha1 =
      {z : ℝ × ℝ | z ∈ interior (squareSet 1 0) ∧ z.2 < sepCurveEta a ha0 ha1 z.1} := rfl

/-- Membership characterization for `squareSetMinus`. -/
@[simp, grind =] lemma mem_squareSetMinus_iff (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6)
    (z : ℝ × ℝ) :
    z ∈ squareSetMinus a ha0 ha1 ↔
      z ∈ interior (squareSet 1 0) ∧ z.2 < sepCurveEta a ha0 ha1 z.1 := Iff.rfl

/-- Upper open region $s_1^+ \subset \mathrm{int}(s_1)$ above $\gamma^L$. -/
@[expose] noncomputable def smallSquare1Plus (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | z ∈ interior smallSquare1 ∧ sepCurveL a ha0 ha1 z.1 < z.2}

/-- Definitional equation for `smallSquare1Plus`. -/
lemma smallSquare1Plus_def (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    smallSquare1Plus a ha0 ha1 =
      {z : ℝ × ℝ | z ∈ interior smallSquare1 ∧ sepCurveL a ha0 ha1 z.1 < z.2} := rfl

/-- Membership characterization for `smallSquare1Plus`. -/
@[simp, grind =] lemma mem_smallSquare1Plus_iff (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6)
    (z : ℝ × ℝ) :
    z ∈ smallSquare1Plus a ha0 ha1 ↔
      z ∈ interior smallSquare1 ∧ sepCurveL a ha0 ha1 z.1 < z.2 := Iff.rfl

/-- Lower open region $s_1^- \subset \mathrm{int}(s_1)$ below $\gamma^L$. -/
@[expose] noncomputable def smallSquare1Minus (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | z ∈ interior smallSquare1 ∧ z.2 < sepCurveL a ha0 ha1 z.1}

/-- Definitional equation for `smallSquare1Minus`. -/
lemma smallSquare1Minus_def (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    smallSquare1Minus a ha0 ha1 =
      {z : ℝ × ℝ | z ∈ interior smallSquare1 ∧ z.2 < sepCurveL a ha0 ha1 z.1} := rfl

/-- Membership characterization for `smallSquare1Minus`. -/
@[simp, grind =] lemma mem_smallSquare1Minus_iff (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6)
    (z : ℝ × ℝ) :
    z ∈ smallSquare1Minus a ha0 ha1 ↔
      z ∈ interior smallSquare1 ∧ z.2 < sepCurveL a ha0 ha1 z.1 := Iff.rfl

/-- `squareSetPlus a ha0 ha1` is open in `ℝ × ℝ`. -/
theorem isOpen_squareSetPlus {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    IsOpen (squareSetPlus a ha0 ha1) :=
  isOpen_interior.inter (isOpen_lt ((continuous_sepCurveEta ha0 ha1).comp continuous_fst)
    continuous_snd)

/-- `squareSetMinus a ha0 ha1` is open in `ℝ × ℝ`. -/
theorem isOpen_squareSetMinus {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    IsOpen (squareSetMinus a ha0 ha1) :=
  isOpen_interior.inter (isOpen_lt continuous_snd
    ((continuous_sepCurveEta ha0 ha1).comp continuous_fst))

/-- `smallSquare1Plus a ha0 ha1` is open in `ℝ × ℝ`. -/
theorem isOpen_smallSquare1Plus {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    IsOpen (smallSquare1Plus a ha0 ha1) :=
  isOpen_interior.inter (isOpen_lt ((continuous_sepCurveL ha0 ha1).comp continuous_fst)
    continuous_snd)

/-- `smallSquare1Minus a ha0 ha1` is open in `ℝ × ℝ`. -/
theorem isOpen_smallSquare1Minus {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    IsOpen (smallSquare1Minus a ha0 ha1) :=
  isOpen_interior.inter (isOpen_lt continuous_snd
    ((continuous_sepCurveL ha0 ha1).comp continuous_fst))

/-- `squareSetPlus` and `squareSetMinus` are disjoint. -/
theorem disjoint_squareSetPlus_squareSetMinus {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Disjoint (squareSetPlus a ha0 ha1) (squareSetMinus a ha0 ha1) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2 h2.2

/-- `smallSquare1Plus` and `smallSquare1Minus` are disjoint. -/
theorem disjoint_smallSquare1Plus_smallSquare1Minus {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Disjoint (smallSquare1Plus a ha0 ha1) (smallSquare1Minus a ha0 ha1) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2 h2.2

/-- Removing `separatrixEta` partitions `interior (squareSet 1 0)` into `squareSetPlus` and
`squareSetMinus`. -/
theorem interior_squareSet_diff_separatrixEta {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    interior (squareSet 1 0) \ separatrixEta a ha0 ha1 =
      squareSetPlus a ha0 ha1 ∪ squareSetMinus a ha0 ha1 := by
  ext z
  rw [Set.mem_sdiff, separatrixEta_eq_graph ha0 ha1, Set.mem_union, mem_squareSetPlus_iff,
    mem_squareSetMinus_iff]
  constructor
  · rintro ⟨hz_int, hz_nsep⟩
    have hx : z.1 ∈ Set.Icc 0 (2 * Real.pi) :=
      ⟨(interior_squareSet_fst_mem_Ioo hz_int).1.le,
       (interior_squareSet_fst_mem_Ioo hz_int).2.le⟩
    have hne : z.2 ≠ sepCurveEta a ha0 ha1 z.1 := fun heq ↦ hz_nsep ⟨hx, heq⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inr ⟨hz_int, hlt⟩
    · exact Or.inl ⟨hz_int, hgt⟩
  · rintro (⟨hz_int, hgt⟩ | ⟨hz_int, hlt⟩)
    · exact ⟨hz_int, fun ⟨_, heq⟩ ↦ hgt.ne' heq⟩
    · exact ⟨hz_int, fun ⟨_, heq⟩ ↦ hlt.ne heq⟩

/-- Removing `Set.range (curveL a ha0 ha1)` partitions `interior smallSquare1` into
`smallSquare1Plus` and `smallSquare1Minus`. -/
theorem interior_smallSquare1_diff_range_curveL {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    interior smallSquare1 \ Set.range (curveL a ha0 ha1) =
      smallSquare1Plus a ha0 ha1 ∪ smallSquare1Minus a ha0 ha1 := by
  ext z
  rw [Set.mem_sdiff, mem_range_curveL_iff ha0 ha1, Set.mem_union, mem_smallSquare1Plus_iff,
    mem_smallSquare1Minus_iff]
  constructor
  · rintro ⟨hz_int, hz_nc⟩
    have hx : z.1 ∈ Set.Icc 0 Real.pi := smallSquare1_fst_mem_Icc (interior_subset hz_int)
    have hne : z.2 ≠ sepCurveL a ha0 ha1 z.1 := fun heq ↦ hz_nc ⟨hx, heq⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inr ⟨hz_int, hlt⟩
    · exact Or.inl ⟨hz_int, hgt⟩
  · rintro (⟨hz_int, hgt⟩ | ⟨hz_int, hlt⟩)
    · exact ⟨hz_int, fun ⟨_, heq⟩ ↦ hgt.ne' heq⟩
    · exact ⟨hz_int, fun ⟨_, heq⟩ ↦ hlt.ne heq⟩

/-- Internal $\pi$-rotation `centerRotSymm` maps `squareSetPlus` onto `squareSetMinus`. -/
theorem centerRotSymm_image_squareSetPlus {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    centerRotSymm '' squareSetPlus a ha0 ha1 = squareSetMinus a ha0 ha1 := by
  rw [centerRotSymm.image_eq_preimage_symm]
  ext z
  simp only [Set.mem_preimage, centerRotSymm_symm_apply, mem_squareSetPlus_iff,
    mem_squareSetMinus_iff]
  have hint : (2 * Real.pi - z.1, -z.2) ∈ interior (squareSet 1 0) ↔
      z ∈ interior (squareSet 1 0) := by
    have h := centerRotSymm_image_interior_squareSet
    conv_rhs => rw [← h, centerRotSymm.image_eq_preimage_symm]
    rfl
  rw [hint, sepCurveEta_two_pi_sub, neg_lt_neg_iff]

/-- Internal $\pi$-rotation `centerRotSymm` maps `squareSetMinus` onto `squareSetPlus`. -/
theorem centerRotSymm_image_squareSetMinus {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    centerRotSymm '' squareSetMinus a ha0 ha1 = squareSetPlus a ha0 ha1 := by
  rw [← centerRotSymm_image_squareSetPlus ha0 ha1, ← Set.image_comp,
    show (centerRotSymm ∘ centerRotSymm : (ℝ × ℝ) → (ℝ × ℝ)) = id from
      funext centerRotSymm_involutive, Set.image_id]

/-- Inclusion `smallSquare1Plus a ha0 ha1 ⊆ squareSetPlus a ha0 ha1`. -/
theorem smallSquare1Plus_subset_squareSetPlus {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    smallSquare1Plus a ha0 ha1 ⊆ squareSetPlus a ha0 ha1 := fun z hz ↦ by
  rw [mem_smallSquare1Plus_iff] at hz
  have hz_pi := (interior_smallSquare1_fst_mem_Ioo hz.1).2.le
  rw [mem_squareSetPlus_iff, sepCurveEta_eq_sepCurveL ha0 ha1 hz_pi]
  exact ⟨interior_mono smallSquare1_subset_squareSet hz.1, hz.2⟩

/-- Inclusion `smallSquare1Minus a ha0 ha1 ⊆ squareSetMinus a ha0 ha1`. -/
theorem smallSquare1Minus_subset_squareSetMinus {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    smallSquare1Minus a ha0 ha1 ⊆ squareSetMinus a ha0 ha1 := fun z hz ↦ by
  rw [mem_smallSquare1Minus_iff] at hz
  have hz_pi := (interior_smallSquare1_fst_mem_Ioo hz.1).2.le
  rw [mem_squareSetMinus_iff, sepCurveEta_eq_sepCurveL ha0 ha1 hz_pi]
  exact ⟨interior_mono smallSquare1_subset_squareSet hz.1, hz.2⟩

private lemma sepCurveEta_lt_on_smallSquare2 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {z : ℝ × ℝ} (hz : z ∈ smallSquare2) (hne : z ≠ (Real.pi, 0)) :
    sepCurveEta a ha0 ha1 z.1 < z.2 := by
  have hz_uv := (mem_smallSquare2_iff_uv z).mp hz
  have hz_cart := (mem_smallSquare2_iff z).mp hz
  rcases le_or_gt z.1 Real.pi with hle | hlt
  · rw [sepCurveEta_eq_sepCurveL ha0 ha1 hle]
    rcases eq_or_lt_of_le hle with hz1_eq | hlt_pi
    · rw [hz1_eq, sepCurveL_pi]
      have : z.2 ≠ 0 := fun h0 ↦ hne (Prod.ext hz1_eq h0)
      exact lt_of_le_of_ne (by linarith [hz_cart.1]) this.symm
    · have hx_pos : 0 < z.1 := by
        rw [uCoord_def, vCoord_def] at hz_uv; linarith [Real.pi_pos]
      have hs1 := (mem_interior_smallSquare1_iff_uv _).mp
        (sepCurveL_mem_interior_smallSquare1 ha0 ha1 ⟨hx_pos, hlt_pi⟩)
      rw [uCoord_apply] at hs1
      linarith [hz_cart.2.2.1]
  · have hx_lt : z.1 < 2 * Real.pi := by
      rw [uCoord_def, vCoord_def] at hz_uv; linarith [Real.pi_pos]
    have hx_sub : 2 * Real.pi - z.1 ∈ Set.Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
    have hs1 := (mem_interior_smallSquare1_iff_uv _).mp
      (sepCurveL_mem_interior_smallSquare1 ha0 ha1 hx_sub)
    rw [vCoord_apply] at hs1
    rw [sepCurveEta_eq_neg_sepCurveL ha0 ha1 hlt.le]
    linarith [hz_cart.1]

/-- Inclusion `interior smallSquare2 ⊆ squareSetPlus a ha0 ha1`. -/
theorem interior_smallSquare2_subset_squareSetPlus {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    interior smallSquare2 ⊆ squareSetPlus a ha0 ha1 := fun z hz ↦ by
  have hne : z ≠ (Real.pi, 0) := fun h ↦ by
    rw [h, mem_interior_smallSquare2_iff_uv, uCoord_apply] at hz; linarith [hz.1]
  exact (mem_squareSetPlus_iff a ha0 ha1 z).mpr
    ⟨interior_mono smallSquare2_subset_squareSet hz,
     sepCurveEta_lt_on_smallSquare2 ha0 ha1 (interior_subset hz) hne⟩

/-- Inclusion `interior smallSquare3 ⊆ squareSetMinus a ha0 ha1`. -/
theorem interior_smallSquare3_subset_squareSetMinus {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    interior smallSquare3 ⊆ squareSetMinus a ha0 ha1 := by
  rw [← centerRotSymm_image_interior_smallSquare2, ← centerRotSymm_image_squareSetPlus ha0 ha1]
  exact Set.image_mono (interior_smallSquare2_subset_squareSetPlus ha0 ha1)

/-- `squareSetPlus a ha0 ha1` is disjoint from `smallSquare3`. -/
theorem squareSetPlus_disjoint_smallSquare3 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Disjoint (squareSetPlus a ha0 ha1) smallSquare3 := by
  refine Set.disjoint_left.mpr fun z hz1 hz3 ↦ ?_
  rw [mem_squareSetPlus_iff] at hz1
  have hw2 : centerRotSymm z ∈ smallSquare2 := by
    rw [← centerRotSymm_image_smallSquare3]; exact Set.mem_image_of_mem _ hz3
  have hne : centerRotSymm z ≠ (Real.pi, 0) := fun heq ↦ by
    have hzpi : z = (Real.pi, 0) := by
      have h := congr_arg centerRotSymm heq
      rwa [centerRotSymm_involutive, centerRotSymm_pi_zero'] at h
    rw [hzpi, sepCurveEta_pi] at hz1
    linarith [hz1.2]
  have hlt := sepCurveEta_lt_on_smallSquare2 ha0 ha1 hw2 hne
  rw [centerRotSymm_apply, sepCurveEta_two_pi_sub] at hlt
  linarith [hz1.2]

/-- `squareSetMinus a ha0 ha1` is disjoint from `smallSquare2`. -/
theorem squareSetMinus_disjoint_smallSquare2 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Disjoint (squareSetMinus a ha0 ha1) smallSquare2 := by
  refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
  rw [mem_squareSetMinus_iff] at hz1
  have hne : z ≠ (Real.pi, 0) := fun h ↦ by
    rw [h, sepCurveEta_pi] at hz1; linarith [hz1.2]
  exact lt_asymm hz1.2 (sepCurveEta_lt_on_smallSquare2 ha0 ha1 hz2 hne)

end SeparatrixAndInvariantSplits

section Corollary1AndConvergence

private lemma smallSquare1_always_mem_imp_mem_stableSet {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {z : ℝ × ℝ} (hz : z ∈ smallSquare1) (hz0 : z ≠ (0, 0))
    (hmem : ∀ n : ℕ, (stepMap a)^[n] z ∈ smallSquare1) :
    z ∈ stableSet a (Real.pi, 0) := by
  have hu_mono : Monotone (fun n : ℕ ↦ uCoord ((stepMap a)^[n] z)) :=
    monotone_nat_of_le_succ fun n ↦ Function.iterate_succ_apply' (stepMap a) n z ▸ by
      obtain ⟨hu0, hupi, hvpi, hv0⟩ := (mem_smallSquare1_iff_uv ((stepMap a)^[n] z)).mp (hmem n)
      rw [uCoord_stepMap_half, le_add_iff_nonneg_right]
      have hs : 0 ≤ Real.sin (uCoord ((stepMap a)^[n] z) / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
      have hc : 0 ≤ Real.cos (vCoord ((stepMap a)^[n] z) / 2) :=
        Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith)
      positivity
  have hv_anti : Antitone (fun n : ℕ ↦ vCoord ((stepMap a)^[n] z)) :=
    antitone_nat_of_succ_le fun n ↦ Function.iterate_succ_apply' (stepMap a) n z ▸ by
      obtain ⟨hu0, hupi, hvpi, hv0⟩ := (mem_smallSquare1_iff_uv ((stepMap a)^[n] z)).mp (hmem n)
      rw [vCoord_stepMap_half, add_le_iff_nonpos_right, mul_assoc]
      have hc : 0 ≤ Real.cos (uCoord ((stepMap a)^[n] z) / 2) :=
        Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith)
      have hs : Real.sin (vCoord ((stepMap a)^[n] z) / 2) ≤ 0 :=
        Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [Real.pi_pos]) (by linarith)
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
  rw [mem_stableSet_iff]; rwa [hstar_eq] at ht

private lemma smallSquare1_not_always_mem {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {z : ℝ × ℝ} (hz : z ∈ interior smallSquare1) (hnc : z ∉ Set.range (curveL a ha0 ha1)) :
    ¬ ∀ n : ℕ, (stepMap a)^[n] z ∈ smallSquare1 := by
  intro hmem
  have hz0 : z ≠ (0, 0) := fun h0 ↦ by
    rw [h0, mem_interior_smallSquare1_iff_uv, uCoord_apply] at hz; linarith [hz.1]
  have hst := smallSquare1_always_mem_imp_mem_stableSet ha0 ha1 (interior_subset hz) hz0 hmem
  have hz_pi : z ≠ (Real.pi, 0) := fun hpi ↦ by
    rw [hpi, mem_interior_smallSquare1_iff_uv, vCoord_apply] at hz; linarith [hz.2.2.1]
  have hr := ((mem_smallSquare1_inter_stableSet_iff ha0 ha1 (interior_subset hz)).mp
    hst).resolve_left hz_pi
  have hsub : Set.range (curveLReal a ha0 ha1) ⊆ Set.range (curveL a ha0 ha1) := by
    rw [range_curveL ha0 ha1]
    exact (Set.subset_insert _ _).trans (Set.subset_insert _ _)
  exact hnc (hsub hr)

private lemma sepCurveL_lip_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Icc 0 Real.pi) (hx₂ : x₂ ∈ Set.Icc 0 Real.pi) :
    |sepCurveL a ha0 ha1 x₁ - sepCurveL a ha0 ha1 x₂| ≤ |x₁ - x₂| := by
  rcases lt_trichotomy x₁ x₂ with hlt | heq | hgt
  · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
    exact (sepCurveL_sub_abs_lt ha0 ha1 hx₁.1 hlt hx₂.2).le
  · rw [heq, sub_self, abs_zero]; exact abs_nonneg _
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hgt)]
    exact (sepCurveL_sub_abs_lt ha0 ha1 hx₂.1 hgt hx₁.2).le

private lemma curveL_step_at_fst {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) {z : ℝ × ℝ}
    (hz : z ∈ interior smallSquare1) :
    let p : ℝ × ℝ := (z.1, sepCurveL a ha0 ha1 z.1)
    p ∈ interior smallSquare1 ∧ stepMap a p ∈ interior smallSquare1 ∧
      (stepMap a p).2 = sepCurveL a ha0 ha1 (stepMap a p).1 ∧
      stepMap a z ∈ interior (squareSet 1 0) := by
  intro p
  obtain ⟨t, ht⟩ := sepCurveL_eq_curveLReal ha0 ha1 (interior_smallSquare1_fst_mem_Ioo hz)
  have hp_eq : p = curveLReal a ha0 ha1 t := ht
  have hp_int : p ∈ interior smallSquare1 := hp_eq ▸ curveLReal_mem_interior_smallSquare1 ha0 ha1 t
  have hstep_p : stepMap a p = curveLReal a ha0 ha1 (t + 1) := by
    rw [hp_eq, ← curveLReal_add_one ha0 ha1 t]
  have hstep_p_int : stepMap a p ∈ interior smallSquare1 :=
    hstep_p ▸ curveLReal_mem_interior_smallSquare1 ha0 ha1 (t + 1)
  have hstep_p_snd : (stepMap a p).2 = sepCurveL a ha0 ha1 (stepMap a p).1 := by
    have hr : stepMap a p ∈ Set.range (curveL a ha0 ha1) := by
      rw [range_curveL ha0 ha1]; exact Or.inr (Or.inr ⟨t + 1, hstep_p.symm⟩)
    exact ((mem_range_curveL_iff ha0 ha1 _).mp hr).2
  have hsq : stepMap a z ∈ interior (squareSet 1 0) := by
    rw [← stepMap_image_interior_squareSet ha0 ha1 1 0]
    exact Set.mem_image_of_mem _ (interior_mono smallSquare1_subset_squareSet hz)
  exact ⟨hp_int, hstep_p_int, hstep_p_snd, hsq⟩

private lemma smallSquare1Plus_step {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) {z : ℝ × ℝ}
    (hz : z ∈ smallSquare1Plus a ha0 ha1) :
    stepMap a z ∈ smallSquare1Plus a ha0 ha1 ∨ stepMap a z ∈ edgeL1 ∨
      stepMap a z ∈ interior smallSquare2 := by
  rw [mem_smallSquare1Plus_iff] at hz
  obtain ⟨hp_int, hstep_p_int, hstep_p_snd, hsq⟩ := curveL_step_at_fst ha0 ha1 hz.1
  let p : ℝ × ℝ := (z.1, sepCurveL a ha0 ha1 z.1)
  have huv_lt := stepMap_uv_strictMono_on_topHalf ha0.le ha1
    (Or.inl (interior_subset hp_int)) (Or.inl (interior_subset hz.1))
    (by dsimp [p]; rw [uCoord_def]; linarith [hz.2])
    (by dsimp [p]; rw [vCoord_def]; linarith [hz.2])
  have hp_uv := (mem_interior_smallSquare1_iff_uv _).mp hstep_p_int
  have hsq_uv := (mem_interior_squareSet_one_zero_iff_uv _).mp hsq
  have hu_pos : 0 < uCoord (stepMap a z) := hp_uv.1.trans huv_lt.1
  have hv_gt : -Real.pi < vCoord (stepMap a z) := hp_uv.2.2.1.trans huv_lt.2
  have hv_lt : vCoord (stepMap a z) < 0 := hsq_uv.2.2.2
  have hu_lt2 : uCoord (stepMap a z) < 2 * Real.pi := hsq_uv.2.1
  rcases lt_trichotomy (uCoord (stepMap a z)) Real.pi with hu_pi | hu_eq | hu_gt
  · left
    have hz'_int : stepMap a z ∈ interior smallSquare1 :=
      (mem_interior_smallSquare1_iff_uv _).mpr ⟨hu_pos, hu_pi, hv_gt, hv_lt⟩
    have hcone := (sub_fst_lt_sub_snd_iff_uv (stepMap a p) (stepMap a z)).mpr huv_lt
    have hlip := sepCurveL_lip_le ha0 ha1
      (smallSquare1_fst_mem_Icc (interior_subset hz'_int))
      (smallSquare1_fst_mem_Icc (interior_subset hstep_p_int))
    rw [abs_sub_comm (stepMap a z).1] at hlip
    have hle : sepCurveL a ha0 ha1 (stepMap a z).1 - sepCurveL a ha0 ha1 (stepMap a p).1 ≤
        |(stepMap a p).1 - (stepMap a z).1| := le_trans (le_abs_self _) hlip
    refine (mem_smallSquare1Plus_iff a ha0 ha1 _).mpr ⟨hz'_int, ?_⟩
    linarith [hcone.2, hstep_p_snd]
  · right; left
    rw [mem_edgeL1_iff, uCoord_def, vCoord_def] at *
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · right; right
    exact (mem_interior_smallSquare2_iff_uv _).mpr ⟨hu_gt, hu_lt2, hv_gt, hv_lt⟩

private lemma smallSquare1Minus_step {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) {z : ℝ × ℝ}
    (hz : z ∈ smallSquare1Minus a ha0 ha1) :
    stepMap a z ∈ smallSquare1Minus a ha0 ha1 ∨ stepMap a z ∈ edgeL2 ∨
      stepMap a z ∈ interior smallSquare3 := by
  rw [mem_smallSquare1Minus_iff] at hz
  obtain ⟨hp_int, hstep_p_int, hstep_p_snd, hsq⟩ := curveL_step_at_fst ha0 ha1 hz.1
  let p : ℝ × ℝ := (z.1, sepCurveL a ha0 ha1 z.1)
  have huv_lt := stepMap_uv_strictMono_on_topHalf ha0.le ha1
    (Or.inl (interior_subset hz.1)) (Or.inl (interior_subset hp_int))
    (by dsimp [p]; rw [uCoord_def]; linarith [hz.2])
    (by dsimp [p]; rw [vCoord_def]; linarith [hz.2])
  have hp_uv := (mem_interior_smallSquare1_iff_uv _).mp hstep_p_int
  have hsq_uv := (mem_interior_squareSet_one_zero_iff_uv _).mp hsq
  have hu_pos : 0 < uCoord (stepMap a z) := hsq_uv.1
  have hu_lt : uCoord (stepMap a z) < Real.pi := huv_lt.1.trans hp_uv.2.1
  have hv_gt2 : -2 * Real.pi < vCoord (stepMap a z) := hsq_uv.2.2.1
  have hv_lt : vCoord (stepMap a z) < 0 := huv_lt.2.trans hp_uv.2.2.2
  rcases lt_trichotomy (vCoord (stepMap a z)) (-Real.pi) with hv_pi | hv_eq | hv_gt
  · right; right
    exact (mem_interior_smallSquare3_iff_uv _).mpr ⟨hu_pos, hu_lt, hv_gt2, hv_pi⟩
  · right; left
    rw [mem_edgeL2_iff, uCoord_def, vCoord_def] at *
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · left
    have hz'_int : stepMap a z ∈ interior smallSquare1 :=
      (mem_interior_smallSquare1_iff_uv _).mpr ⟨hu_pos, hu_lt, hv_gt, hv_lt⟩
    have hcone := (sub_fst_lt_sub_snd_iff_uv (stepMap a z) (stepMap a p)).mpr huv_lt
    have hlip := sepCurveL_lip_le ha0 ha1
      (smallSquare1_fst_mem_Icc (interior_subset hstep_p_int))
      (smallSquare1_fst_mem_Icc (interior_subset hz'_int))
    have hle : sepCurveL a ha0 ha1 (stepMap a p).1 - sepCurveL a ha0 ha1 (stepMap a z).1 ≤
        |(stepMap a p).1 - (stepMap a z).1| := le_trans (le_abs_self _) hlip
    rw [abs_sub_comm (stepMap a p).1] at hle
    refine (mem_smallSquare1Minus_iff a ha0 ha1 _).mpr ⟨hz'_int, ?_⟩
    linarith [hcone.2, hstep_p_snd]

private lemma smallSquare1_exit_of_step {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {S E T : Set (ℝ × ℝ)} {z : ℝ × ℝ} (hz : z ∈ S)
    (hS_int : S ⊆ interior smallSquare1) (hS_nc : S ∩ Set.range (curveL a ha0 ha1) = ∅)
    (hstep : ∀ w ∈ S, stepMap a w ∈ S ∨ stepMap a w ∈ E ∨ stepMap a w ∈ T)
    (hET : stepMap a '' E ⊆ T) :
    ∃ N : ℕ, (stepMap a)^[N] z ∈ T ∧ ∀ k < N, (stepMap a)^[k] z ∈ S ∪ E := by
  classical
  have hz_int : z ∈ interior smallSquare1 := hS_int hz
  have hz_nc : z ∉ Set.range (curveL a ha0 ha1) := fun hr ↦ by
    have h0 : z ∈ S ∩ Set.range (curveL a ha0 ha1) := ⟨hz, hr⟩
    rwa [hS_nc] at h0
  have hnot_all : ∃ n : ℕ, (stepMap a)^[n] z ∉ S := by
    by_contra hall; push Not at hall
    exact smallSquare1_not_always_mem ha0 ha1 hz_int hz_nc fun n ↦ interior_subset (hS_int (hall n))
  let m : ℕ := Nat.find hnot_all
  have hm_spec : (stepMap a)^[m] z ∉ S := Nat.find_spec hnot_all
  have hm_ne : m ≠ 0 := fun h0 ↦ hm_spec (by simpa [h0] using hz)
  obtain ⟨k₀, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  have hk₀_mem : (stepMap a)^[k₀] z ∈ S := by
    by_contra hnot; exact absurd hnot (Nat.find_min hnot_all (by omega))
  have hlt_mem : ∀ k < k₀ + 1, (stepMap a)^[k] z ∈ S := fun k hk ↦ by
    by_contra hnot; exact absurd hnot (Nat.find_min hnot_all (by omega))
  have hst := hstep _ hk₀_mem
  rw [← Function.iterate_succ_apply' (stepMap a) k₀ z, ← hm_eq] at hst
  rcases hst with hm_S | hm_E | hm_T
  · exact absurd hm_S hm_spec
  · refine ⟨m + 1, ?_, fun k hk ↦ ?_⟩
    · rw [Function.iterate_succ_apply']; exact hET (Set.mem_image_of_mem _ hm_E)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact Or.inl (hlt_mem k (by omega))
      · exact Or.inr hm_E
  · exact ⟨m, hm_T, fun k hk ↦ Or.inl (hlt_mem k (by omega))⟩

/-- Every orbit starting in `smallSquare1Plus` remains in `smallSquare1Plus ∪ edgeL1` until
entering `interior smallSquare2`. -/
theorem smallSquare1Plus_eventually_mem_interior_smallSquare2 {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1 / 6) {z : ℝ × ℝ} (hz : z ∈ smallSquare1Plus a ha0 ha1) :
    ∃ N : ℕ, (stepMap a)^[N] z ∈ interior smallSquare2 ∧
      ∀ k < N, (stepMap a)^[k] z ∈ smallSquare1Plus a ha0 ha1 ∪ edgeL1 :=
  smallSquare1_exit_of_step ha0 ha1 hz (fun _ h ↦ h.1)
    (Set.eq_empty_iff_forall_notMem.mpr fun w ⟨hw1, hw2⟩ ↦ by
      have h := (mem_range_curveL_iff ha0 ha1 w).mp hw2
      linarith [((mem_smallSquare1Plus_iff a ha0 ha1 w).mp hw1).2, h.2])
    (fun _ hw ↦ smallSquare1Plus_step ha0 ha1 hw) (stepMap_image_edgeL1_subset ha0 ha1)

/-- Every orbit starting in `smallSquare1Minus` remains in `smallSquare1Minus ∪ edgeL2` until
entering `interior smallSquare3`. -/
theorem smallSquare1Minus_eventually_mem_interior_smallSquare3 {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1 / 6) {z : ℝ × ℝ} (hz : z ∈ smallSquare1Minus a ha0 ha1) :
    ∃ N : ℕ, (stepMap a)^[N] z ∈ interior smallSquare3 ∧
      ∀ k < N, (stepMap a)^[k] z ∈ smallSquare1Minus a ha0 ha1 ∪ edgeL2 :=
  smallSquare1_exit_of_step ha0 ha1 hz (fun _ h ↦ h.1)
    (Set.eq_empty_iff_forall_notMem.mpr fun w ⟨hw1, hw2⟩ ↦ by
      have h := (mem_range_curveL_iff ha0 ha1 w).mp hw2
      linarith [((mem_smallSquare1Minus_iff a ha0 ha1 w).mp hw1).2, h.2])
    (fun _ hw ↦ smallSquare1Minus_step ha0 ha1 hw) (stepMap_image_edgeL2_subset ha0 ha1)

private lemma stableSet_of_iterate_smallSquare2 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {z : ℝ × ℝ} {N : ℕ} (hN : (stepMap a)^[N] z ∈ interior smallSquare2) :
    z ∈ stableSet a (Real.pi, Real.pi) := by
  have hne : (stepMap a)^[N] z ≠ (Real.pi, 0) := fun h ↦ by
    rw [h, mem_interior_smallSquare2_iff_uv, uCoord_apply] at hN; linarith [hN.1]
  have ht := tendsto_stepMap_iterate_smallSquare2 ha0 ha1 (interior_subset hN) hne
  rw [mem_stableSet_iff, ← Filter.tendsto_add_atTop_iff_nat N]
  exact ht.congr fun n ↦ (Function.iterate_add_apply (stepMap a) n N z).symm

/-- Every point in `squareSetPlus a ha0 ha1` converges to `(Real.pi, Real.pi)` under iteration of
`stepMap a`. -/
theorem squareSetPlus_subset_stableSet {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    squareSetPlus a ha0 ha1 ⊆ stableSet a (Real.pi, Real.pi) := by
  intro z hz
  have hz_plus := (mem_squareSetPlus_iff a ha0 ha1 z).mp hz
  have hz_uv := (mem_interior_squareSet_one_zero_iff_uv z).mp hz_plus.1
  have hz_sq : z ∈ smallSquare1 ∪ smallSquare2 ∪ smallSquare3 ∪ smallSquare4 := by
    rw [← squareSet_one_zero_eq_union_smallSquares]; exact interior_subset hz_plus.1
  have hnot3 : z ∉ smallSquare3 :=
    Set.disjoint_left.mp (squareSetPlus_disjoint_smallSquare3 ha0 ha1) hz
  have hne : z ≠ (Real.pi, 0) := fun h ↦ by
    rw [h, sepCurveEta_pi] at hz_plus; linarith [hz_plus.2]
  have of_s2 : z ∈ smallSquare2 → z ∈ stableSet a (Real.pi, Real.pi) :=
    fun hz2 ↦ tendsto_stepMap_iterate_smallSquare2 ha0 ha1 hz2 hne
  rcases hz_sq with ((hz1 | hz2) | hz3) | hz4
  · have hz1_uv := (mem_smallSquare1_iff_uv z).mp hz1
    have hv_gt : -Real.pi < vCoord z := lt_of_le_of_ne hz1_uv.2.2.1 fun hv_eq ↦ hnot3 <|
      (mem_smallSquare3_iff_uv z).mpr
        ⟨hz1_uv.1, hz1_uv.2.1, by linarith [Real.pi_pos], hv_eq.symm.le⟩
    rcases eq_or_lt_of_le hz1_uv.2.1 with hu_eq | hu_lt
    · exact of_s2 ((mem_smallSquare2_iff_uv z).mpr
        ⟨hu_eq.ge, by linarith [Real.pi_pos], hz1_uv.2.2.1, hz1_uv.2.2.2⟩)
    · have hz1_int : z ∈ interior smallSquare1 :=
        (mem_interior_smallSquare1_iff_uv z).mpr ⟨hz_uv.1, hu_lt, hv_gt, hz_uv.2.2.2⟩
      have hz1_plus : z ∈ smallSquare1Plus a ha0 ha1 := (mem_smallSquare1Plus_iff a ha0 ha1 z).mpr
        ⟨hz1_int, by
          rw [← sepCurveEta_eq_sepCurveL ha0 ha1 (smallSquare1_fst_mem_Icc hz1).2]
          exact hz_plus.2⟩
      obtain ⟨N, hN, _⟩ := smallSquare1Plus_eventually_mem_interior_smallSquare2 ha0 ha1 hz1_plus
      exact stableSet_of_iterate_smallSquare2 ha0 ha1 hN
  · exact of_s2 hz2
  · exact absurd hz3 hnot3
  · let w := centerRotSymm z
    have hw_minus : w ∈ squareSetMinus a ha0 ha1 := by
      rw [← centerRotSymm_image_squareSetPlus ha0 ha1]; exact Set.mem_image_of_mem _ hz
    have hw1 : w ∈ smallSquare1 := by
      rw [← centerRotSymm_image_smallSquare4]; exact Set.mem_image_of_mem _ hz4
    have hnot2 : w ∉ smallSquare2 :=
      Set.disjoint_left.mp (squareSetMinus_disjoint_smallSquare2 ha0 ha1) hw_minus
    have hw_int_uv := (mem_interior_squareSet_one_zero_iff_uv w).mp
      ((mem_squareSetMinus_iff a ha0 ha1 w).mp hw_minus).1
    have hw1_uv := (mem_smallSquare1_iff_uv w).mp hw1
    have hu_lt : uCoord w < Real.pi := lt_of_le_of_ne hw1_uv.2.1 fun hu_eq ↦ hnot2 <|
      (mem_smallSquare2_iff_uv w).mpr
        ⟨hu_eq.ge, by linarith [Real.pi_pos], hw1_uv.2.2.1, hw1_uv.2.2.2⟩
    rcases eq_or_lt_of_le hw1_uv.2.2.1 with hv_eq | hv_gt
    · have hw3 : w ∈ smallSquare3 := (mem_smallSquare3_iff_uv w).mpr
        ⟨hw1_uv.1, hw1_uv.2.1, by linarith [Real.pi_pos], hv_eq.symm.le⟩
      have hz2 : z ∈ smallSquare2 := by
        rw [← centerRotSymm_image_smallSquare3]
        exact ⟨w, hw3, centerRotSymm_involutive z⟩
      exact of_s2 hz2
    · have hw1_int : w ∈ interior smallSquare1 :=
        (mem_interior_smallSquare1_iff_uv w).mpr ⟨hw_int_uv.1, hu_lt, hv_gt, hw_int_uv.2.2.2⟩
      have hw1_minus : w ∈ smallSquare1Minus a ha0 ha1 :=
        (mem_smallSquare1Minus_iff a ha0 ha1 w).mpr ⟨hw1_int, by
          rw [← sepCurveEta_eq_sepCurveL ha0 ha1 (smallSquare1_fst_mem_Icc hw1).2]
          exact ((mem_squareSetMinus_iff a ha0 ha1 w).mp hw_minus).2⟩
      obtain ⟨N, hN, _⟩ := smallSquare1Minus_eventually_mem_interior_smallSquare3 ha0 ha1 hw1_minus
      have hN' : (stepMap a)^[N] z ∈ interior smallSquare2 := by
        rw [← centerRotSymm_image_interior_smallSquare3]
        refine ⟨(stepMap a)^[N] w, hN, ?_⟩
        rw [show w = centerRotSymm z from rfl,
          equivariant_iterate_nat (stepMap_centerRotSymm a), centerRotSymm_involutive]
      exact stableSet_of_iterate_smallSquare2 ha0 ha1 hN'

/-- Every point in `squareSetMinus a ha0 ha1` converges to `(Real.pi, -Real.pi)` under iteration
of `stepMap a`. -/
theorem squareSetMinus_subset_stableSet {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    squareSetMinus a ha0 ha1 ⊆ stableSet a (Real.pi, -Real.pi) := by
  have h := Set.image_mono (f := centerRotSymm) (squareSetPlus_subset_stableSet ha0 ha1)
  rwa [centerRotSymm_image_squareSetPlus ha0 ha1,
    equivariant_image_stableSet (stepMap_centerRotSymm a) (Real.pi, Real.pi),
    centerRotSymm_pi_pi] at h

/-- Strong invariance of `squareSetPlus` under `stepMap a`. -/
theorem stepMap_image_squareSetPlus {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    stepMap a '' squareSetPlus a ha0 ha1 = squareSetPlus a ha0 ha1 := by
  have hdiff : stepMap a '' (interior (squareSet 1 0) \ separatrixEta a ha0 ha1) =
      interior (squareSet 1 0) \ separatrixEta a ha0 ha1 := by
    rw [Set.image_sdiff (bijective_stepMap ha0 ha1).injective,
      stepMap_image_interior_squareSet ha0 ha1 1 0, stepMap_image_separatrixEta ha0 ha1]
  rw [interior_squareSet_diff_separatrixEta ha0 ha1] at hdiff
  have hdisj : ∀ w : ℝ × ℝ, ¬ (w ∈ stableSet a (Real.pi, Real.pi) ∧
      w ∈ stableSet a (Real.pi, -Real.pi)) := fun w ⟨h1, h2⟩ ↦ by
    have heq := tendsto_nhds_unique ((mem_stableSet_iff _ _ _).mp h1)
      ((mem_stableSet_iff _ _ _).mp h2)
    linarith [congr_arg Prod.snd heq, Real.pi_pos]
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hw_union : stepMap a z ∈ squareSetPlus a ha0 ha1 ∪ squareSetMinus a ha0 ha1 := by
      rw [← hdiff]; exact Set.mem_image_of_mem _ (Or.inl hz)
    refine hw_union.resolve_right fun hw_minus ↦ hdisj (stepMap a z) ⟨?_, ?_⟩
    · rw [mem_stableSet_stepMap_iff]; exact squareSetPlus_subset_stableSet ha0 ha1 hz
    · exact squareSetMinus_subset_stableSet ha0 ha1 hw_minus
  · intro hw
    have hw_mem : w ∈ stepMap a '' (squareSetPlus a ha0 ha1 ∪ squareSetMinus a ha0 ha1) := by
      rw [hdiff]; exact Or.inl hw
    rcases hw_mem with ⟨z, hz | hz, rfl⟩
    · exact ⟨z, hz, rfl⟩
    · exfalso
      refine hdisj (stepMap a z) ⟨squareSetPlus_subset_stableSet ha0 ha1 hw, ?_⟩
      rw [mem_stableSet_stepMap_iff]; exact squareSetMinus_subset_stableSet ha0 ha1 hz

/-- Strong invariance of `squareSetMinus` under `stepMap a`. -/
theorem stepMap_image_squareSetMinus {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    stepMap a '' squareSetMinus a ha0 ha1 = squareSetMinus a ha0 ha1 := by
  rw [← centerRotSymm_image_squareSetPlus ha0 ha1,
    equivariant_image_eq (stepMap_centerRotSymm a) (stepMap_image_squareSetPlus ha0 ha1)]

end Corollary1AndConvergence

end Papers.arxiv_2405_06585
