module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sunder Ram Krishnan,
"Improving Cramér--Rao Bound And Its Variants: An Extrinsic Geometry Perspective",
arXiv:2509.17886, https://arxiv.org/abs/2509.17886.
Original paper copyright (c) 2026 Sunder Ram Krishnan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2509_17886.HigherOrderBounds

/-!
# Augmented Normal Span Containment and Comparison with Score Bounds

Formalization of Section 4.3 of Sunder Ram Krishnan,
*Improving Cramér--Rao Bound And Its Variants: An Extrinsic Geometry Perspective*
(`CRB.tex`, `arXiv:2509.17886`): containment
$\widetilde{\mathcal{T}}_m \subseteq \mathcal{T}_m \oplus \mathcal{N}_m^{\mathrm{aug}}$, universal
dominance $\mathcal{C}_{\mathrm{aug}}^{(m)} \ge \mathcal{B}_{\mathrm{score}}^{(m)}$, equality
characterization, and exact + repaired sufficient criteria for strict improvement
$\mathcal{C}_{\mathrm{aug}}^{(m)} > \mathcal{B}_{\mathrm{score}}^{(m)}$.

## Main declarations

- `Papers.arxiv_2509_17886.bellRemNormal_mem_orthogonal`,
  `Papers.arxiv_2509_17886.augNormalSubspace_le_orthogonal`,
  `Papers.arxiv_2509_17886.starProjection_orthogonal_scoreImageLp_eq`,
  `Papers.arxiv_2509_17886.scoreImageSubspace_le_jetSubspace_sup_augNormalSubspace`.
- `Papers.arxiv_2509_17886.augCurvBound_eq_norm_starProjection_sup_sq`,
  `Papers.arxiv_2509_17886.jetBound_le_augCurvBound`,
  `Papers.arxiv_2509_17886.scoreImageBound_le_augCurvBound`,
  `Papers.arxiv_2509_17886.max_jetBound_scoreImageBound_le_augCurvBound`,
  `Papers.arxiv_2509_17886.augCurvBound_le_variance`,
  `Papers.arxiv_2509_17886.augCurvBound_eq_scoreImageBound_iff`.
- `Papers.arxiv_2509_17886.scoreImageBound_lt_augCurvBound_iff`,
  `Papers.arxiv_2509_17886.scoreImageBound_lt_augCurvBound_iff_not_mem`,
  `Papers.arxiv_2509_17886.scoreImageBound_lt_augCurvBound_of_proj_mem`,
  `Papers.arxiv_2509_17886.augNormalSubspace_two_eq_span_singleton`,
  `Papers.arxiv_2509_17886.scoreImageBound_lt_augCurvBound_two_of_proj_mem`,
  `Papers.arxiv_2509_17886.scoreImageBound_le_jetBound_of_scoreProj_mem_jetSubspace`,
  `Papers.arxiv_2509_17886.scoreImageBound_lt_augCurvBound_of_scoreProj_mem_jetSubspace`.

## Source correspondence

Source file: `CRB.tex` (`arXiv:2509.17886`):
- Section 4.3: all declarations above.

## Formalization Notes

In Section 4.3 (`\label{prop:single-Naug-relations}`, `CRB.tex:864–875`), the stated hypotheses
$\mathrm{Proj}_{\mathcal{N}_m^{\mathrm{aug}}} \widetilde{Z}_0 \neq 0$ and
$\mathcal{N}_m^{\mathrm{aug}} \not\subseteq \widetilde{\mathcal{T}}_m$ alone do not imply strict
inequality $\mathcal{C}_{\mathrm{aug}}^{(m)} > \mathcal{B}_{\mathrm{score}}^{(m)}$ when
$\mathrm{Proj}_{\mathcal{T}_m \oplus \mathcal{N}_m^{\mathrm{aug}}} \widetilde{Z}_0 \in
\widetilde{\mathcal{T}}_m$ (for instance at $m = 3$ in the symmetric quartic location model
`\label{ex:sat3}`, formalized as `counterexample_prop_single_Naug_relations` in
`QuarticCounterexample.lean`). This module proves both the exact equivalences
(`scoreImageBound_lt_augCurvBound_iff` and `scoreImageBound_lt_augCurvBound_iff_not_mem`) and
repaired sufficient criteria (`scoreImageBound_lt_augCurvBound_of_proj_mem`,
`scoreImageBound_lt_augCurvBound_two_of_proj_mem`, and
`scoreImageBound_lt_augCurvBound_of_scoreProj_mem_jetSubspace`); see
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_17886

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix Submodule

section AugmentedNormalComparison
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Each Bell-remainder normal vector $W_j^\perp$ lies in $\mathcal{T}_m(\theta)^\perp$. -/
theorem bellRemNormal_mem_orthogonal (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m j : ℕ) (θ : ℝ) :
    bellRemNormal μ f m j θ ∈ (jetSubspace μ f m θ)ᗮ := by
  rw [bellRemNormal_def]
  exact (jetSubspace μ f m θ)ᗮ.starProjection_apply_mem (bellRemLp μ f j θ)

/-- The augmented normal subspace $\mathcal{N}_m^{\mathrm{aug}}(\theta)$ is contained in the normal
space $\mathcal{T}_m(\theta)^\perp$. -/
theorem augNormalSubspace_le_orthogonal (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ) :
    augNormalSubspace μ f m θ ≤ (jetSubspace μ f m θ)ᗮ := by
  rw [augNormalSubspace_def, Submodule.span_le]
  rintro _ ⟨j, _, rfl⟩
  exact bellRemNormal_mem_orthogonal μ f m j θ

/-- Normal component of the $j$-th score image ($1 \le j \le m$) relative to
$\mathcal{T}_m(\theta)$: $\mathrm{Proj}_{\mathcal{T}_m^\perp} \widetilde{Y}_j = -2 W_j^\perp$. -/
theorem starProjection_orthogonal_scoreImageLp_eq {μ : Measure Ω} {f : ℝ → Ω → ℝ} {m j : ℕ}
    {θ : ℝ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    (jetSubspace μ f m θ)ᗮ.starProjection (scoreImageLp μ f j θ) =
      -(2 : ℝ) • bellRemNormal μ f m j θ := by
  have hjet_mem : jetLp μ f j θ ∈ jetSubspace μ f m θ := by
    rw [jetSubspace_def]
    refine Submodule.subset_span ⟨⟨j - 1, by omega⟩, ?_⟩
    simp only [jetTuple_apply]
    congr 1
    omega
  have hjet_orth : (jetSubspace μ f m θ)ᗮ.starProjection (jetLp μ f j θ) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff]
    exact (jetSubspace μ f m θ).le_orthogonal_orthogonal hjet_mem
  have hscore_eq : scoreImageLp μ f j θ =
      (2 : ℝ) • jetLp μ f j θ - (2 : ℝ) • bellRemLp μ f j θ := by
    rw [jetLp_eq_half_scoreImageLp_add_bellRemLp μ f j θ, smul_add, smul_smul]
    norm_num
  rw [hscore_eq, map_sub, map_smul, map_smul, hjet_orth, smul_zero, zero_sub, ← neg_smul,
    bellRemNormal_def]

/-- Containment of the score-image subspace inside the orthogonal sum of the jet subspace and the
augmented normal span:
$\widetilde{\mathcal{T}}_m(\theta) \subseteq \mathcal{T}_m(\theta) \oplus
\mathcal{N}_m^{\mathrm{aug}}(\theta)$. -/
theorem scoreImageSubspace_le_jetSubspace_sup_augNormalSubspace {μ : Measure Ω} {f : ℝ → Ω → ℝ}
    {N : ℕ} {θ : ℝ} (hM : IsRegularStatisticalModel μ f N θ) (hN : 1 ≤ N) (m : ℕ) :
    scoreImageSubspace μ f m θ ≤ jetSubspace μ f m θ ⊔ augNormalSubspace μ f m θ := by
  rw [scoreImageSubspace_def, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  simp only [scoreImageTuple_apply]
  rcases eq_or_lt_of_le (show 1 ≤ i.val + 1 by omega) with h1 | h2
  · have hi0 : i.val + 1 = 1 := h1.symm
    have hjet1 : jetLp μ f 1 θ ∈ jetSubspace μ f m θ := by
      rw [jetSubspace_def]
      exact Submodule.subset_span ⟨⟨0, i.pos⟩, by simp⟩
    have hscore1 : scoreImageLp μ f 1 θ = (2 : ℝ) • jetLp μ f 1 θ := by
      rw [jetLp_one_eq_half_scoreImageLp hM hN, smul_smul]
      norm_num
    rw [hi0, hscore1]
    exact Submodule.mem_sup_left (Submodule.smul_mem _ _ hjet1)
  · let j := i.val + 1
    have hj2 : 2 ≤ j := h2
    have hjm : j ≤ m := i.isLt
    have hdecomp : scoreImageLp μ f j θ =
        (jetSubspace μ f m θ).starProjection (scoreImageLp μ f j θ) +
          (jetSubspace μ f m θ)ᗮ.starProjection (scoreImageLp μ f j θ) := by
      rw [(jetSubspace μ f m θ).starProjection_orthogonal_val, add_sub_cancel]
    have hbell_mem : bellRemNormal μ f m j θ ∈ augNormalSubspace μ f m θ := by
      rw [augNormalSubspace_def]
      exact Submodule.subset_span ⟨j, ⟨hj2, hjm⟩, rfl⟩
    rw [show i.val + 1 = j from rfl, hdecomp,
      starProjection_orthogonal_scoreImageLp_eq (by omega) hjm]
    exact Submodule.add_mem_sup
      ((jetSubspace μ f m θ).starProjection_apply_mem (scoreImageLp μ f j θ))
      (Submodule.smul_mem _ _ hbell_mem)

/-- Sum-of-squares identity for the augmented curvature bound:
$\mathcal{C}_{\mathrm{aug}}^{(m)} =
\|\mathrm{Proj}_{\mathcal{T}_m \oplus \mathcal{N}_m^{\mathrm{aug}}} \widetilde{Z}_0\|^2$. -/
theorem augCurvBound_eq_norm_starProjection_sup_sq (μ : Measure Ω) (f : ℝ → Ω → ℝ) (T : Ω → ℝ)
    (m : ℕ) (θ : ℝ) :
    augCurvBound μ f T m θ =
      ‖(jetSubspace μ f m θ ⊔ augNormalSubspace μ f m θ).starProjection
        (ambientErrorLp μ f T θ)‖ ^ 2 := by
  rw [augCurvBound_def, jetBound_def,
    Submodule.norm_starProjection_sup_sq_of_le_orthogonal
      (augNormalSubspace_le_orthogonal μ f m θ)]

/-- The augmented curvature bound dominates the jet projection bound:
$\mathcal{B}^{(m)}_{\mathrm{jet}} \le \mathcal{C}_{\mathrm{aug}}^{(m)}$. -/
theorem jetBound_le_augCurvBound (μ : Measure Ω) (f : ℝ → Ω → ℝ) (T : Ω → ℝ) (m : ℕ) (θ : ℝ) :
    jetBound μ f T m θ ≤ augCurvBound μ f T m θ := by
  rw [augCurvBound_def]
  linarith [sq_nonneg ‖(augNormalSubspace μ f m θ).starProjection (ambientErrorLp μ f T θ)‖]

/-- Universal comparison with the augmented normal span: for any regular statistical model
(`1 ≤ N`), $\mathcal{B}^{(m)}_{\mathrm{score}} \le \mathcal{C}_{\mathrm{aug}}^{(m)}$. -/
theorem scoreImageBound_le_augCurvBound {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) (hN : 1 ≤ N) (T : Ω → ℝ) (m : ℕ) :
    scoreImageBound μ f T m θ ≤ augCurvBound μ f T m θ := by
  rw [scoreImageBound_def, augCurvBound_eq_norm_starProjection_sup_sq]
  exact Submodule.norm_starProjection_sq_mono
    (scoreImageSubspace_le_jetSubspace_sup_augNormalSubspace hM hN m) (ambientErrorLp μ f T θ)

/-- The augmented curvature bound dominates both $\mathcal{B}^{(m)}_{\mathrm{jet}}$ and
$\mathcal{B}^{(m)}_{\mathrm{score}}$:
$\max(\mathcal{B}^{(m)}_{\mathrm{jet}}, \mathcal{B}^{(m)}_{\mathrm{score}}) \le
\mathcal{C}_{\mathrm{aug}}^{(m)}$. -/
theorem max_jetBound_scoreImageBound_le_augCurvBound {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ}
    {θ : ℝ} (hM : IsRegularStatisticalModel μ f N θ) (hN : 1 ≤ N) (T : Ω → ℝ) (m : ℕ) :
    max (jetBound μ f T m θ) (scoreImageBound μ f T m θ) ≤ augCurvBound μ f T m θ :=
  max_le (jetBound_le_augCurvBound μ f T m θ) (scoreImageBound_le_augCurvBound hM hN T m)

/-- The augmented curvature bound is a valid variance lower bound for any locally unbiased regular
estimator: $\mathcal{C}_{\mathrm{aug}}^{(m)} \le \mathrm{Var}_\theta[T]$. -/
theorem augCurvBound_le_variance {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ} {T : Ω → ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) (hT : IsUnbiasedRegularEstimator μ f θ T) (m : ℕ) :
    augCurvBound μ f T m θ ≤ Var[T; densityMeasure μ f θ] := by
  rw [augCurvBound_eq_norm_starProjection_sup_sq, variance_eq_norm_ambientErrorLp_sq hM hT]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((jetSubspace μ f m θ ⊔ augNormalSubspace μ f m θ).norm_starProjection_apply_le
      (ambientErrorLp μ f T θ)) 2

/-- Equality criterion for `scoreImageBound_le_augCurvBound`:
$\mathcal{C}_{\mathrm{aug}}^{(m)} = \mathcal{B}^{(m)}_{\mathrm{score}}$ holds if and only if
$\mathrm{Proj}_{(\mathcal{T}_m \oplus \mathcal{N}_m^{\mathrm{aug}}) \ominus
\widetilde{\mathcal{T}}_m} \widetilde{Z}_0 = 0$. -/
theorem augCurvBound_eq_scoreImageBound_iff {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) (hN : 1 ≤ N) (T : Ω → ℝ) (m : ℕ) :
    augCurvBound μ f T m θ = scoreImageBound μ f T m θ ↔
      ((jetSubspace μ f m θ ⊔ augNormalSubspace μ f m θ) ⊓
        (scoreImageSubspace μ f m θ)ᗮ).starProjection (ambientErrorLp μ f T θ) = 0 := by
  rw [eq_comm, scoreImageBound_def, augCurvBound_eq_norm_starProjection_sup_sq]
  exact Submodule.norm_starProjection_sq_eq_iff_inf_orthogonal_eq_zero
    (scoreImageSubspace_le_jetSubspace_sup_augNormalSubspace hM hN m) (ambientErrorLp μ f T θ)

/-- Exact relative-complement criterion for strict improvement of $\mathcal{C}_{\mathrm{aug}}^{(m)}$
over $\mathcal{B}^{(m)}_{\mathrm{score}}$:
$\mathcal{B}^{(m)}_{\mathrm{score}} < \mathcal{C}_{\mathrm{aug}}^{(m)}$ holds if and only if
$\mathrm{Proj}_{(\mathcal{T}_m \oplus \mathcal{N}_m^{\mathrm{aug}}) \ominus
\widetilde{\mathcal{T}}_m} \widetilde{Z}_0 \neq 0$. -/
theorem scoreImageBound_lt_augCurvBound_iff {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) (hN : 1 ≤ N) (T : Ω → ℝ) (m : ℕ) :
    scoreImageBound μ f T m θ < augCurvBound μ f T m θ ↔
      ((jetSubspace μ f m θ ⊔ augNormalSubspace μ f m θ) ⊓
        (scoreImageSubspace μ f m θ)ᗮ).starProjection (ambientErrorLp μ f T θ) ≠ 0 := by
  rw [(scoreImageBound_le_augCurvBound hM hN T m).lt_iff_ne, ne_comm, Ne,
    augCurvBound_eq_scoreImageBound_iff hM hN T m]

/-- Exact subspace-membership criterion for strict improvement of $\mathcal{C}_{\mathrm{aug}}^{(m)}$
over $\mathcal{B}^{(m)}_{\mathrm{score}}$:
$\mathcal{B}^{(m)}_{\mathrm{score}} < \mathcal{C}_{\mathrm{aug}}^{(m)}$ holds if and only if
$\mathrm{Proj}_{\mathcal{T}_m \oplus \mathcal{N}_m^{\mathrm{aug}}} \widetilde{Z}_0 \notin
\widetilde{\mathcal{T}}_m$. -/
theorem scoreImageBound_lt_augCurvBound_iff_not_mem {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ}
    {θ : ℝ} (hM : IsRegularStatisticalModel μ f N θ) (hN : 1 ≤ N) (T : Ω → ℝ) (m : ℕ) :
    scoreImageBound μ f T m θ < augCurvBound μ f T m θ ↔
      (jetSubspace μ f m θ ⊔ augNormalSubspace μ f m θ).starProjection
        (ambientErrorLp μ f T θ) ∉ scoreImageSubspace μ f m θ := by
  rw [scoreImageBound_def, augCurvBound_eq_norm_starProjection_sup_sq]
  exact Submodule.norm_starProjection_sq_lt_iff_of_le
    (scoreImageSubspace_le_jetSubspace_sup_augNormalSubspace hM hN m) (ambientErrorLp μ f T θ)

/-- Sufficient condition for strict improvement $\mathcal{B}^{(m)}_{\mathrm{score}} <
\mathcal{C}_{\mathrm{aug}}^{(m)}$: if $\mathrm{Proj}_{\mathcal{T}_m} \widetilde{Z}_0 \in
\widetilde{\mathcal{T}}_m$ and $\mathrm{Proj}_{\mathcal{N}_m^{\mathrm{aug}}} \widetilde{Z}_0
\notin \widetilde{\mathcal{T}}_m$, then $\mathcal{B}^{(m)}_{\mathrm{score}} <
\mathcal{C}_{\mathrm{aug}}^{(m)}$. -/
theorem scoreImageBound_lt_augCurvBound_of_proj_mem {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N m : ℕ}
    {θ : ℝ} {T : Ω → ℝ} (hM : IsRegularStatisticalModel μ f N θ) (hN : 1 ≤ N)
    (hjet : (jetSubspace μ f m θ).starProjection (ambientErrorLp μ f T θ) ∈
      scoreImageSubspace μ f m θ)
    (haug : (augNormalSubspace μ f m θ).starProjection (ambientErrorLp μ f T θ) ∉
      scoreImageSubspace μ f m θ) :
    scoreImageBound μ f T m θ < augCurvBound μ f T m θ := by
  rw [scoreImageBound_lt_augCurvBound_iff_not_mem hM hN T m,
    Submodule.starProjection_sup_of_le_orthogonal (augNormalSubspace_le_orthogonal μ f m θ)]
  intro hsum
  exact haug (by simpa only [add_sub_cancel_left] using
    (scoreImageSubspace μ f m θ).sub_mem hsum hjet)

/-- At order $m = 2$, the augmented normal subspace is spanned by the single vector $W_2^\perp$:
$\mathcal{N}_2^{\mathrm{aug}}(\theta) = \mathbb{R} \cdot W_2^\perp$. -/
theorem augNormalSubspace_two_eq_span_singleton (μ : Measure Ω) (f : ℝ → Ω → ℝ) (θ : ℝ) :
    augNormalSubspace μ f 2 θ = ℝ ∙ bellRemNormal μ f 2 2 θ := by
  rw [augNormalSubspace_def, Set.Icc_self, Set.image_singleton]

/-- Second-order ($m = 2$) sufficient condition for strict improvement
$\mathcal{B}^{(2)}_{\mathrm{score}} < \mathcal{C}_{\mathrm{aug}}^{(2)}$: since
$\mathcal{N}_2^{\mathrm{aug}} = \mathbb{R} \cdot W_2^\perp$ is at most one-dimensional, if
$\mathrm{Proj}_{\mathcal{T}_2} \widetilde{Z}_0 \in \widetilde{\mathcal{T}}_2$,
$\mathrm{Proj}_{\mathcal{N}_2^{\mathrm{aug}}} \widetilde{Z}_0 \neq 0$, and
$\mathcal{N}_2^{\mathrm{aug}} \not\subseteq \widetilde{\mathcal{T}}_2$, then
$\mathcal{B}^{(2)}_{\mathrm{score}} < \mathcal{C}_{\mathrm{aug}}^{(2)}$. -/
theorem scoreImageBound_lt_augCurvBound_two_of_proj_mem {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ}
    {θ : ℝ} {T : Ω → ℝ} (hM : IsRegularStatisticalModel μ f N θ) (hN : 1 ≤ N)
    (hjet : (jetSubspace μ f 2 θ).starProjection (ambientErrorLp μ f T θ) ∈
      scoreImageSubspace μ f 2 θ)
    (hproj : (augNormalSubspace μ f 2 θ).starProjection (ambientErrorLp μ f T θ) ≠ 0)
    (hnotle : ¬ augNormalSubspace μ f 2 θ ≤ scoreImageSubspace μ f 2 θ) :
    scoreImageBound μ f T 2 θ < augCurvBound μ f T 2 θ := by
  refine scoreImageBound_lt_augCurvBound_of_proj_mem hM hN hjet fun hmem ↦ hnotle ?_
  have hspan_mem : (augNormalSubspace μ f 2 θ).starProjection (ambientErrorLp μ f T θ) ∈
      ℝ ∙ bellRemNormal μ f 2 2 θ := by
    rw [← augNormalSubspace_two_eq_span_singleton]
    exact (augNormalSubspace μ f 2 θ).starProjection_apply_mem (ambientErrorLp μ f T θ)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hspan_mem
  have hc_ne : c ≠ 0 := by
    rintro rfl
    exact hproj (by simp [← hc])
  rw [augNormalSubspace_two_eq_span_singleton, Submodule.span_singleton_le_iff_mem]
  have hbell : bellRemNormal μ f 2 2 θ =
      c⁻¹ • (augNormalSubspace μ f 2 θ).starProjection (ambientErrorLp μ f T θ) := by
    rw [← hc, inv_smul_smul₀ hc_ne]
  rw [hbell]
  exact (scoreImageSubspace μ f 2 θ).smul_mem c⁻¹ hmem

/-- Whenever $\mathrm{Proj}_{\widetilde{\mathcal{T}}_m} \widetilde{Z}_0 \in \mathcal{T}_m$ (for
example when $\mathrm{Proj}_{\widetilde{\mathcal{T}}_m} \widetilde{Z}_0 = 0$ or lies in
$\mathrm{span}\{\eta_1\}$), the jet bound dominates the score-image bound:
$\mathcal{B}^{(m)}_{\mathrm{score}} \le \mathcal{B}^{(m)}_{\mathrm{jet}}$. -/
theorem scoreImageBound_le_jetBound_of_scoreProj_mem_jetSubspace {μ : Measure Ω} {f : ℝ → Ω → ℝ}
    {m : ℕ} {θ : ℝ} {T : Ω → ℝ}
    (hscore : (scoreImageSubspace μ f m θ).starProjection (ambientErrorLp μ f T θ) ∈
      jetSubspace μ f m θ) :
    scoreImageBound μ f T m θ ≤ jetBound μ f T m θ := by
  let z := ambientErrorLp μ f T θ
  let u := (scoreImageSubspace μ f m θ).starProjection z
  let v := (jetSubspace μ f m θ).starProjection z
  have hu_norm : ‖u‖ ^ 2 = ⟪z, u⟫_ℝ := by
    have h0 : ⟪z - u, u⟫_ℝ = 0 :=
      (scoreImageSubspace μ f m θ).starProjection_inner_eq_zero z u
        ((scoreImageSubspace μ f m θ).starProjection_apply_mem z)
    rw [inner_sub_left, sub_eq_zero] at h0
    rw [← real_inner_self_eq_norm_sq, h0]
  have hv_inner : ⟪v, u⟫_ℝ = ⟪z, u⟫_ℝ := by
    have h0 : ⟪z - v, u⟫_ℝ = 0 :=
      (jetSubspace μ f m θ).starProjection_inner_eq_zero z u hscore
    rw [inner_sub_left, sub_eq_zero] at h0
    exact h0.symm
  have hsub := norm_sub_sq_real v u
  have hnn : 0 ≤ ‖v - u‖ ^ 2 := sq_nonneg _
  rw [scoreImageBound_def, jetBound_def]
  change ‖u‖ ^ 2 ≤ ‖v‖ ^ 2
  linarith

/-- Sufficient condition for strict improvement $\mathcal{B}^{(m)}_{\mathrm{score}} <
\mathcal{C}_{\mathrm{aug}}^{(m)}$ when $\mathrm{Proj}_{\widetilde{\mathcal{T}}_m} \widetilde{Z}_0
\in \mathcal{T}_m$ (in particular when $\mathcal{B}^{(m)}_{\mathrm{score}} = 0$): any nonzero
projection onto $\mathcal{N}_m^{\mathrm{aug}}$ yields $\mathcal{B}^{(m)}_{\mathrm{score}} <
\mathcal{C}_{\mathrm{aug}}^{(m)}$. -/
theorem scoreImageBound_lt_augCurvBound_of_scoreProj_mem_jetSubspace {μ : Measure Ω}
    {f : ℝ → Ω → ℝ} {m : ℕ} {θ : ℝ} {T : Ω → ℝ}
    (hscore : (scoreImageSubspace μ f m θ).starProjection (ambientErrorLp μ f T θ) ∈
      jetSubspace μ f m θ)
    (hproj : (augNormalSubspace μ f m θ).starProjection (ambientErrorLp μ f T θ) ≠ 0) :
    scoreImageBound μ f T m θ < augCurvBound μ f T m θ := by
  have hle := scoreImageBound_le_jetBound_of_scoreProj_mem_jetSubspace hscore
  have hpos : 0 < ‖(augNormalSubspace μ f m θ).starProjection (ambientErrorLp μ f T θ)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hproj)
  rw [augCurvBound_def]
  linarith

end AugmentedNormalComparison

end Papers.arxiv_2509_17886
