/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Tsinias, Constantinos Kitsos,
   "Observability and State Estimation for a Class of Nonlinear Systems", arXiv:1803.08386,
   https://arxiv.org/abs/1803.08386. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1803_08386.GramianOperator

/-!
# Persistence of Excitation, Contraction Operator, and Approximate SEDP Convergence

Section II of Tsinias–Kitsos (`arXiv:1803.08386v1`): persistence-of-excitation assumption **A1**
(2.11), contraction assumption **A2** (2.12), contraction time selection (2.21), Case I and Case II
constructive estimation algorithms (2.28)–(2.35), Proposition 2.1, and Remark 2.1(i)–(ii) (2.7).

## Main declarations

* `HasPersistenceOfExcitationA1`, `HasContractionPropertyA2`: Assumptions **A1** and **A2**.
* `exists_contraction_time_of_A2`: contraction time selection (2.21).
* `caseOne_algorithm_converges`, `caseTwo_algorithm_converges`: constructive state estimation
  algorithms (2.28)–(2.35).
* `proposition_2_1`: Proposition 2.1 (solvability of approximate SEDP and observability under
  Assumptions **A1** and **A2**).
* `uniform_traj_approx_of_approxSEDP`, `approxSEDP_history_over_Ici_of_complete`: Remark 2.1(i)–(ii)
  and equation (2.7) (with Remark 2.1(ii) repaired as `[t₀, τ]`-history propagation).

## Source correspondence

* `Observability_and_State_Estimation_for_a_Class_of_Nonlinear_Systems.tex` (`arXiv:1803.08386v1`):
  Section II, equations (2.7), (2.11)–(2.12), (2.18)–(2.35), Proposition 2.1, and Remark 2.1.

## Formalization Notes

* Equations (2.12) and (2.21) write $\|\cdot\|_{(t_0, \tau]}$ and $\|\cdot\|_{(t_0, T]}$ on the
  left-hand side; by continuity of $\mathcal{F}_T$ on $[t_0, T]$, (2.21) holds on $[t_0, T]$.
* Remark 2.1(i) refers to "Definition 2.2" for the sequence $\{\xi_\nu\}$, which is Definition 2.3.
* `caseTwo_algorithm_converges` makes explicit the mathematically necessary diagonal-limit
  hypothesis `htSeq_diag_lim : Tendsto (fun ν ↦ tSeq ν ν) atTop (𝓝 t₀)` (omitted at line 282,
  which only stated $\lim_{\nu \to \infty} t_\nu^i = t_0$ for each fixed $i$; `proposition_2_1`
  constructs `tSeq` with $t_\nu^i \le t_0 + 1 / (\nu + 1)$, which satisfies both).
* Literal Remark 2.1(ii) (line 117) claims local $[s, \tau]$-approximate SEDP and observability
  over $\mathbb{R}_{\ge 0}$, which fails even for forward- and backward-complete systems
  (`remark21ii_not_isObservableOver_Ici` in `Counterexamples.lean`). The valid content proved in
  `approxSEDP_history_over_Ici_of_complete` reconstructs $x(s)$ from full $[t_0, \tau]$-histories.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_1803_08386

attribute [local instance] Matrix.instL2OpNormedAddCommGroup Matrix.instL2OpNormedRing
  Matrix.instL2OpNormedSpace Matrix.instL2OpNormedAlgebra

/-! ### Assumptions A1 and A2 (eqs. 2.11–2.12) -/

section Assumptions

/-- **Assumption A1 (Persistence of Excitation, equation (2.11)):**
For every `t₀ ∈ I` and all `τ > t₀` sufficiently close to `t₀`, every admissible input
`u ∈ U_{[t₀, τ]}` and output `y ∈ Y_{[t₀, τ], u}`, the observability Gramian `Ψ(t; t₀, y, u)`
is positive definite for all `t ∈ (t₀, τ]`. -/
def HasPersistenceOfExcitationA1 {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (hreg : IsCaratheodoryRegular sys)
    (U : InputFamily m) (I : Set ℝ) : Prop :=
  I.Nonempty ∧ ∃ hI0 : I ⊆ Ici 0,
    ∀ t₀ (ht₀ : t₀ ∈ I), ∃ δ > 0, ∀ τ (hτ : τ ∈ Ioo t₀ (t₀ + δ)),
      ∀ u ∈ U t₀ τ, ∀ y ∈ outputSet sys t₀ τ u,
        ∀ (hu : IsBoundedMeasurableOn u t₀ τ) (hy : IsBoundedMeasurableOn y t₀ τ),
          ∀ t ∈ Ioc t₀ τ,
            (gramianPsi sys hreg (hI0 ht₀) (le_of_lt hτ.1) hy hu t).PosDef

theorem hasPersistenceOfExcitationA1_def {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (hreg : IsCaratheodoryRegular sys)
    (U : InputFamily m) (I : Set ℝ) :
    HasPersistenceOfExcitationA1 sys hreg U I =
      (I.Nonempty ∧ ∃ hI0 : I ⊆ Ici 0,
        ∀ t₀ (ht₀ : t₀ ∈ I), ∃ δ > 0, ∀ τ (hτ : τ ∈ Ioo t₀ (t₀ + δ)),
          ∀ u ∈ U t₀ τ, ∀ y ∈ outputSet sys t₀ τ u,
            ∀ (hu : IsBoundedMeasurableOn u t₀ τ) (hy : IsBoundedMeasurableOn y t₀ τ),
              ∀ t ∈ Ioc t₀ τ,
                (gramianPsi sys hreg (hI0 ht₀) (le_of_lt hτ.1) hy hu t).PosDef) := rfl

/-- **Assumption A2 (Contraction Property, equation (2.12)):**
For every `t₀ ∈ I`, `T > t₀` sufficiently close to `t₀`, `u ∈ U_{[t₀, T]}`, `y ∈ Y_{[t₀, T], u}`,
`ℓ ∈ (0, 1)`, and `R, θ > 0`, there exists `τ ∈ (t₀, min (t₀ + θ) T)` such that
`‖Ψ⁻¹(t) [Ξ(t, d₁) - Ξ(t, d₂)]‖ ≤ ℓ ‖d₁ - d₂‖_{[t₀, τ]}` for all `t ∈ (t₀, τ]` and all
continuous `d₁, d₂` on `[t₀, τ]` bounded by `R`. -/
def HasContractionPropertyA2 {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (hreg : IsCaratheodoryRegular sys)
    (U : InputFamily m) (I : Set ℝ) : Prop :=
  I.Nonempty ∧ ∃ hI0 : I ⊆ Ici 0,
    ∀ t₀ (ht₀ : t₀ ∈ I), ∃ δ > 0, ∀ T (hT : T ∈ Ioo t₀ (t₀ + δ)),
      ∀ u ∈ U t₀ T, ∀ y ∈ outputSet sys t₀ T u,
        ∀ (hu : IsBoundedMeasurableOn u t₀ T) (hy : IsBoundedMeasurableOn y t₀ T),
          ∀ ℓ R θ : ℝ, 0 < ℓ → ℓ < 1 → 0 < R → 0 < θ →
            ∃ τ ∈ Ioo t₀ (min (t₀ + θ) T),
              ∀ d₁ d₂ : ℝ → EuclideanSpace ℝ (Fin n),
                ContinuousOn d₁ (Icc t₀ τ) → ContinuousOn d₂ (Icc t₀ τ) →
                supNormOn d₁ t₀ τ ≤ R → supNormOn d₂ t₀ τ ≤ R →
                ∀ t ∈ Ioc t₀ τ,
                  ‖Matrix.toEuclideanLin
                      (gramianPsi sys hreg (hI0 ht₀) (le_of_lt hT.1) hy hu t)⁻¹
                      (nonlinearOpXi sys hreg (hI0 ht₀) (le_of_lt hT.1) hy hu d₁ t -
                       nonlinearOpXi sys hreg (hI0 ht₀) (le_of_lt hT.1) hy hu d₂ t)‖ ≤
                    ℓ * supNormOn (fun s ↦ d₁ s - d₂ s) t₀ τ

theorem hasContractionPropertyA2_def {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (hreg : IsCaratheodoryRegular sys)
    (U : InputFamily m) (I : Set ℝ) :
    HasContractionPropertyA2 sys hreg U I =
      (I.Nonempty ∧ ∃ hI0 : I ⊆ Ici 0,
        ∀ t₀ (ht₀ : t₀ ∈ I), ∃ δ > 0, ∀ T (hT : T ∈ Ioo t₀ (t₀ + δ)),
          ∀ u ∈ U t₀ T, ∀ y ∈ outputSet sys t₀ T u,
            ∀ (hu : IsBoundedMeasurableOn u t₀ T) (hy : IsBoundedMeasurableOn y t₀ T),
              ∀ ℓ R θ : ℝ, 0 < ℓ → ℓ < 1 → 0 < R → 0 < θ →
                ∃ τ ∈ Ioo t₀ (min (t₀ + θ) T),
                  ∀ d₁ d₂ : ℝ → EuclideanSpace ℝ (Fin n),
                    ContinuousOn d₁ (Icc t₀ τ) → ContinuousOn d₂ (Icc t₀ τ) →
                    supNormOn d₁ t₀ τ ≤ R → supNormOn d₂ t₀ τ ≤ R →
                    ∀ t ∈ Ioc t₀ τ,
                      ‖Matrix.toEuclideanLin
                          (gramianPsi sys hreg (hI0 ht₀) (le_of_lt hT.1) hy hu t)⁻¹
                          (nonlinearOpXi sys hreg (hI0 ht₀) (le_of_lt hT.1) hy hu d₁ t -
                           nonlinearOpXi sys hreg (hI0 ht₀) (le_of_lt hT.1) hy hu d₂ t)‖ ≤
                        ℓ * supNormOn (fun s ↦ d₁ s - d₂ s) t₀ τ) := rfl

end Assumptions

/-! ### Contraction Time Selection from Assumption A2 (eq. 2.21) -/

section ContractionTime

/-- **Contraction time selection (equation (2.21)):**
Under Assumption **A2**, for every `t₀ ∈ I`, `τ > t₀` in the **A2**-neighborhood of `t₀`,
`u ∈ U_{[t₀, τ]}`, `y ∈ Y_{[t₀, τ], u}`, `ℓ ∈ (0, 1)`, `R > 0`, and `θ > 0`, there exists
`T ∈ (t₀, min (t₀ + θ) τ)` such that `\mathcal{F}_T(\cdot; t_0, y, \cdot, u)` is an
`ℓ`-contraction in the supremum norm on `{d ∈ C^0([t₀, T]; ℝ^n) | ‖d‖_{[t₀, T]} ≤ R}`. -/
theorem exists_contraction_time_of_A2 {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (hreg : IsCaratheodoryRegular sys)
    (U : InputFamily m) (I : Set ℝ)
    (hA2 : HasContractionPropertyA2 sys hreg U I)
    (t₀ : ℝ) (ht₀ : t₀ ∈ I) :
    ∃ δ > 0, ∀ τ (hτ : τ ∈ Ioo t₀ (t₀ + δ)),
      ∀ u ∈ U t₀ τ, ∀ y ∈ outputSet sys t₀ τ u,
        ∀ (hu : IsBoundedMeasurableOn u t₀ τ) (hy : IsBoundedMeasurableOn y t₀ τ),
          ∀ ℓ R θ : ℝ, 0 < ℓ → ℓ < 1 → 0 < R → 0 < θ →
            ∃ T ∈ Ioo t₀ (min (t₀ + θ) τ),
              ∀ d₁ d₂ : ℝ → EuclideanSpace ℝ (Fin n),
                ContinuousOn d₁ (Icc t₀ T) → ContinuousOn d₂ (Icc t₀ T) →
                supNormOn d₁ t₀ T ≤ R → supNormOn d₂ t₀ T ≤ R →
                supNormOn
                  (fun t ↦ fixedPointOp sys hreg (hA2.2.choose ht₀) (le_of_lt hτ.1) hy hu T d₁ t -
                    fixedPointOp sys hreg (hA2.2.choose ht₀) (le_of_lt hτ.1) hy hu T d₂ t)
                  t₀ T ≤ ℓ * supNormOn (fun t ↦ d₁ t - d₂ t) t₀ T := by
  obtain ⟨_, hI0, hA2_spec⟩ := hA2
  obtain ⟨δ, hδ, hA2_τ⟩ := hA2_spec t₀ ht₀
  refine ⟨δ, hδ, fun τ hτ u hu y hy hu_bm hy_bm ℓ R θ hℓ₀ hℓ₁ hR hθ ↦ ?_⟩
  have ht₀_nn : 0 ≤ t₀ := hI0 ht₀
  have ht₀τ : t₀ ≤ τ := le_of_lt hτ.1
  obtain ⟨B, hB, hΦ_bound⟩ := norm_sysFundamentalMatrix_le sys hreg ht₀_nn ht₀τ hy_bm hu_bm
  obtain ⟨Ry, hRy0, hRy⟩ := hy_bm.exists_nonneg_norm_le
  obtain ⟨Ru, hRu0, hRu⟩ := hu_bm.exists_nonneg_norm_le
  obtain ⟨L, hL, hLip⟩ := hreg.2.2.2.2.2.2.1 t₀ τ Ry Ru R ht₀_nn ht₀τ hRy0 hRu0 (le_of_lt hR)
  let θ₁ : ℝ := min θ (min (Real.log (3 / 2) / B) (ℓ / (6 * L)))
  have hlog : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hθ₁ : 0 < θ₁ := lt_min hθ (lt_min (div_pos hlog hB) (div_pos hℓ₀ (by positivity)))
  obtain ⟨T, hT, hA2_bound⟩ := hA2_τ τ hτ u hu y hy hu_bm hy_bm
    (ℓ / 2) R θ₁ (by linarith) (by linarith) hR hθ₁
  have hT_lt_θ₁ : T < t₀ + θ₁ := lt_of_lt_of_le hT.2 (min_le_left _ _)
  have hT_lt_τ : T < τ := lt_of_lt_of_le hT.2 (min_le_right _ _)
  have hsub_T : Icc t₀ T ⊆ Icc t₀ τ := Icc_subset_Icc_right (le_of_lt hT_lt_τ)
  have hT_sub_log : T - t₀ ≤ Real.log (3 / 2) / B := by
    have := (min_le_right θ (min (Real.log (3 / 2) / B) (ℓ / (6 * L)))).trans
      (min_le_left (Real.log (3 / 2) / B) (ℓ / (6 * L)))
    dsimp only [θ₁] at hT_lt_θ₁; linarith
  have hT_sub_L : T - t₀ ≤ ℓ / (6 * L) := by
    have := (min_le_right θ (min (Real.log (3 / 2) / B) (ℓ / (6 * L)))).trans
      (min_le_right (Real.log (3 / 2) / B) (ℓ / (6 * L)))
    dsimp only [θ₁] at hT_lt_θ₁; linarith
  have hexp_le : Real.exp (B * (T - t₀)) ≤ 3 / 2 := by
    calc Real.exp (B * (T - t₀))
      _ ≤ Real.exp (B * (Real.log (3 / 2) / B)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT_sub_log (le_of_lt hB))
      _ = 3 / 2 := by rw [mul_div_cancel₀ _ (ne_of_gt hB), Real.exp_log (by norm_num)]
  have hBL_le : (3 / 2) * L * (T - t₀) ≤ ℓ / 4 := by
    calc (3 / 2) * L * (T - t₀)
      _ ≤ (3 / 2) * L * (ℓ / (6 * L)) := mul_le_mul_of_nonneg_left hT_sub_L (by positivity)
      _ = ℓ / 4 := by field_simp [ne_of_gt hL]; ring
  have hT_lt_θ : T < t₀ + θ := by
    have := min_le_left θ (min (Real.log (3 / 2) / B) (ℓ / (6 * L)))
    dsimp only [θ₁] at hT_lt_θ₁; linarith
  refine ⟨T, ⟨hT.1, lt_min hT_lt_θ hT_lt_τ⟩, fun d₁ d₂ hd₁ hd₂ _ _ ↦ ?_⟩
  let D : ℝ := supNormOn (fun s ↦ d₁ s - d₂ s) t₀ T
  have hD0 : 0 ≤ D := supNormOn_nonneg t₀ T (hd₁.sub hd₂) (le_of_lt hT.1)
  refine supNormOn_le t₀ T (mul_nonneg (le_of_lt hℓ₀) hD0) fun t ht ↦ ?_
  let Φ := sysFundamentalMatrix sys hreg ht₀_nn ht₀τ hy_bm hu_bm
  let Ψ := gramianPsi sys hreg ht₀_nn ht₀τ hy_bm hu_bm
  let Ξ := nonlinearOpXi sys hreg ht₀_nn ht₀τ hy_bm hu_bm
  have hdiff_eq :
      fixedPointOp sys hreg ht₀_nn ht₀τ hy_bm hu_bm T d₁ t -
        fixedPointOp sys hreg ht₀_nn ht₀τ hy_bm hu_bm T d₂ t =
      -(Matrix.toEuclideanLin (Φ t t₀)
        (Matrix.toEuclideanLin (Ψ T)⁻¹ (Ξ d₁ T - Ξ d₂ T))) +
      ∫ ρ in t₀..t,
        Matrix.toEuclideanLin (Φ t ρ)
          (sys.f ρ (y ρ) (d₁ ρ) (u ρ) - sys.f ρ (y ρ) (d₂ ρ) (u ρ)) := by
    simp only [fixedPointOp_def, toEuclideanLin_mul_apply]
    dsimp only [Φ, Ψ, Ξ]
    have hint_f (d : ℝ → EuclideanSpace ℝ (Fin n)) (hd : ContinuousOn d (Icc t₀ T)) :
        IntervalIntegrable
          (fun ρ ↦ Matrix.toEuclideanLin (Φ t ρ) (sys.f ρ (y ρ) (d ρ) (u ρ))) volume t₀ t :=
      intervalIntegrable_of_integrableOn_sub
        (integrableOn_toEuclideanLin_of_cont
          ((continuousOn_sysFundamentalMatrix_right sys hreg ht₀_nn ht₀τ hy_bm hu_bm
            (hsub_T ht)).mono hsub_T)
          (integrableOn_f_of_cont hreg ht₀_nn (le_of_lt hT.1)
            (hy_bm.mono_Icc le_rfl (le_of_lt hT_lt_τ)) hd
            (hu_bm.mono_Icc le_rfl (le_of_lt hT_lt_τ)))) ht
    rw [add_sub_add_comm, ← (Matrix.toEuclideanLin (Φ t t₀)).map_sub,
      ← (Matrix.toEuclideanLin (Ψ T)⁻¹).map_sub, sub_sub_sub_cancel_left,
      ← neg_sub (Ξ d₁ T) (Ξ d₂ T), (Matrix.toEuclideanLin (Ψ T)⁻¹).map_neg,
      (Matrix.toEuclideanLin (Φ t t₀)).map_neg,
      ← intervalIntegral.integral_sub (hint_f d₁ hd₁) (hint_f d₂ hd₂)]
    congr 1
    exact intervalIntegral.integral_congr fun ρ _ ↦
      ((Matrix.toEuclideanLin (Φ t ρ)).map_sub _ _).symm
  have hΦ_t_t₀ : ‖Φ t t₀‖ ≤ 3 / 2 := by
    have h1 := hΦ_bound t (hsub_T ht) t₀ (left_mem_Icc.mpr ht₀τ)
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)] at h1
    exact h1.trans ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (sub_le_sub_right ht.2 t₀) (le_of_lt hB))).trans hexp_le)
  have hterm1 :
      ‖-(Matrix.toEuclideanLin (Φ t t₀)
        (Matrix.toEuclideanLin (Ψ T)⁻¹ (Ξ d₁ T - Ξ d₂ T)))‖ ≤ (3 * ℓ / 4) * D := by
    rw [norm_neg]
    have hA2_T := hA2_bound d₁ d₂ hd₁ hd₂ ‹_› ‹_› T ⟨hT.1, le_rfl⟩
    calc ‖Matrix.toEuclideanLin (Φ t t₀) (Matrix.toEuclideanLin (Ψ T)⁻¹ (Ξ d₁ T - Ξ d₂ T))‖
      _ ≤ ‖Φ t t₀‖ * ‖Matrix.toEuclideanLin (Ψ T)⁻¹ (Ξ d₁ T - Ξ d₂ T)‖ :=
          norm_toEuclideanLin_le _ _
      _ ≤ (3 / 2) * ((ℓ / 2) * D) := mul_le_mul hΦ_t_t₀ hA2_T (norm_nonneg _) (by positivity)
      _ = (3 * ℓ / 4) * D := by ring
  let C₂ : ℝ := (3 / 2) * (L * D)
  have hterm2 :
      ‖∫ ρ in t₀..t,
        Matrix.toEuclideanLin (Φ t ρ)
          (sys.f ρ (y ρ) (d₁ ρ) (u ρ) - sys.f ρ (y ρ) (d₂ ρ) (u ρ))‖ ≤
      (ℓ / 4) * D := by
    have hle :
        ‖∫ ρ in t₀..t,
          Matrix.toEuclideanLin (Φ t ρ)
            (sys.f ρ (y ρ) (d₁ ρ) (u ρ) - sys.f ρ (y ρ) (d₂ ρ) (u ρ))‖ ≤
        ∫ _ in t₀..t, C₂ := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_
        (intervalIntegrable_const (μ := volume))
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hRy,
        (ae_restrict_iff' measurableSet_Icc).mp hRu] with ρ hyρ huρ hρu
      have hρT : ρ ∈ Icc t₀ T := ⟨le_of_lt hρu.1, hρu.2.trans ht.2⟩
      have hρτ : ρ ∈ Icc t₀ τ := hsub_T hρT
      have hΦ_t_ρ : ‖Φ t ρ‖ ≤ 3 / 2 := by
        have h1 := hΦ_bound t (hsub_T ht) ρ hρτ
        rw [abs_of_nonneg (sub_nonneg.mpr hρu.2)] at h1
        exact h1.trans ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (by linarith [hρu.1, ht.2]) (le_of_lt hB))).trans hexp_le)
      have hf_diff : ‖sys.f ρ (y ρ) (d₁ ρ) (u ρ) - sys.f ρ (y ρ) (d₂ ρ) (u ρ)‖ ≤ L * D :=
        (hLip ρ hρτ (y ρ) (u ρ) (hyρ hρτ) (huρ hρτ) (d₁ ρ) (d₂ ρ)
          ((norm_le_supNormOn hd₁ hρT).trans ‹_›)
          ((norm_le_supNormOn hd₂ hρT).trans ‹_›)).trans
          (mul_le_mul_of_nonneg_left (norm_le_supNormOn (hd₁.sub hd₂) hρT) (le_of_lt hL))
      exact (norm_toEuclideanLin_le _ _).trans
        (mul_le_mul hΦ_t_ρ hf_diff (norm_nonneg _) (by positivity))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    calc ‖∫ ρ in t₀..t,
          Matrix.toEuclideanLin (Φ t ρ)
            (sys.f ρ (y ρ) (d₁ ρ) (u ρ) - sys.f ρ (y ρ) (d₂ ρ) (u ρ))‖
      _ ≤ (t - t₀) * C₂ := hle
      _ ≤ (T - t₀) * C₂ := mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 t₀) (by positivity)
      _ = ((3 / 2) * L * (T - t₀)) * D := by dsimp only [C₂]; ring
      _ ≤ (ℓ / 4) * D := mul_le_mul_of_nonneg_right hBL_le hD0
  rw [hdiff_eq]
  calc ‖-(Matrix.toEuclideanLin (Φ t t₀) (Matrix.toEuclideanLin (Ψ T)⁻¹ (Ξ d₁ T - Ξ d₂ T))) +
        ∫ ρ in t₀..t,
          Matrix.toEuclideanLin (Φ t ρ)
            (sys.f ρ (y ρ) (d₁ ρ) (u ρ) - sys.f ρ (y ρ) (d₂ ρ) (u ρ))‖
    _ ≤ ‖-(Matrix.toEuclideanLin (Φ t t₀) (Matrix.toEuclideanLin (Ψ T)⁻¹ (Ξ d₁ T - Ξ d₂ T)))‖ +
        ‖∫ ρ in t₀..t,
          Matrix.toEuclideanLin (Φ t ρ)
            (sys.f ρ (y ρ) (d₁ ρ) (u ρ) - sys.f ρ (y ρ) (d₂ ρ) (u ρ))‖ := norm_add_le _ _
    _ ≤ (3 * ℓ / 4) * D + (ℓ / 4) * D := add_le_add hterm1 hterm2
    _ = ℓ * D := by ring

end ContractionTime

/-! ### Constructive Algorithms (Cases I & II), Proposition 2.1, and Remark 2.1 -/

section AlgorithmsAndMainResults

/-- **Case I Constructive Algorithm Convergence (equations (2.28)–(2.32)):**
When an a priori bound `‖x‖_{[t₀, τ]} < R` is known, setting `R_ν := R · 2^ν` (`ν = 0, 1, ...`),
`ℓ = 1/2`, and iterating `z_{ν+1} := \mathcal{F}_{t_ν}(\cdot; t_0, y, z_ν, u)` from any continuous
`z_0` with `‖z_0‖_{[t₀, t_0]} < R` yields geometric convergence `‖z_{ν+1} - x‖_{[t₀, t_{ν+1}]}
≤ (1/2)^{ν+1} ‖z_0 - x‖_{[t₀, t_0]}` and `z_ν(t_ν) → x₀`. -/
theorem caseOne_algorithm_converges {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (hreg : IsCaratheodoryRegular sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ ≤ τ)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → EuclideanSpace ℝ (Fin k)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hy : IsBoundedMeasurableOn y t₀ τ) (hu : IsBoundedMeasurableOn u t₀ τ)
    (hxy : IsOutputTrajectoryPair sys t₀ τ x₀ u y x)
    (hPsi : ∀ t ∈ Ioc t₀ τ, (gramianPsi sys hreg ht₀ ht₀τ hy hu t).PosDef)
    {R : ℝ} (hR : 0 < R) (hxR : supNormOn x t₀ τ < R)
    (tSeq : ℕ → ℝ) (htSeq_mem : ∀ ν, tSeq ν ∈ Ioc t₀ τ)
    (htSeq_anti : Antitone tSeq) (htSeq_lim : Tendsto tSeq atTop (𝓝 t₀))
    (htSeq_contr : ∀ ν, ∀ d₁ d₂ : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn d₁ (Icc t₀ (tSeq ν)) → ContinuousOn d₂ (Icc t₀ (tSeq ν)) →
      supNormOn d₁ t₀ (tSeq ν) ≤ R * (2 : ℝ) ^ ν →
      supNormOn d₂ t₀ (tSeq ν) ≤ R * (2 : ℝ) ^ ν →
      supNormOn
        (fun t ↦ fixedPointOp sys hreg ht₀ ht₀τ hy hu (tSeq ν) d₁ t -
          fixedPointOp sys hreg ht₀ ht₀τ hy hu (tSeq ν) d₂ t)
        t₀ (tSeq ν) ≤ (1 / 2 : ℝ) * supNormOn (fun t ↦ d₁ t - d₂ t) t₀ (tSeq ν))
    (z₁ : ℝ → EuclideanSpace ℝ (Fin n))
    (hz₁_cont : ContinuousOn z₁ (Icc t₀ (tSeq 0)))
    (hz₁R : supNormOn z₁ t₀ (tSeq 0) < R) :
    let zSeq : ℕ → ℝ → EuclideanSpace ℝ (Fin n) :=
      Nat.rec z₁ fun ν zPrev ↦ fixedPointOp sys hreg ht₀ ht₀τ hy hu (tSeq ν) zPrev
    (∀ ν : ℕ, ContinuousOn (zSeq ν) (Icc t₀ (tSeq ν)) ∧
      supNormOn (zSeq ν) t₀ (tSeq ν) ≤ R * (2 : ℝ) ^ ν ∧
      supNormOn (fun t ↦ zSeq ν t - x t) t₀ (tSeq ν) ≤
        (1 / 2 : ℝ) ^ ν * supNormOn (fun t ↦ z₁ t - x t) t₀ (tSeq 0)) ∧
    Tendsto (fun ν ↦ zSeq ν (tSeq ν)) atTop (𝓝 x₀) := by
  dsimp only
  let zSeq : ℕ → ℝ → EuclideanSpace ℝ (Fin n) :=
    Nat.rec z₁ fun ν zPrev ↦ fixedPointOp sys hreg ht₀ ht₀τ hy hu (tSeq ν) zPrev
  have hx_cl := (isOutputTrajectoryPair_def sys t₀ τ x₀ u y x ▸ hxy).1
  have hx_props := isClosedLoopTrajectory_def sys t₀ τ x₀ u y x ▸ hx_cl
  have hx_cont : ContinuousOn x (Icc t₀ τ) := hx_props.2.1
  have hx_init : x t₀ = x₀ := hx_props.2.2.1
  have hxR_ν : ∀ ν : ℕ, supNormOn x t₀ (tSeq ν) ≤ R * (2 : ℝ) ^ ν := by
    intro ν
    have h1 := supNormOn_mono_right t₀ (tSeq ν) τ hx_cont (le_of_lt (htSeq_mem ν).1) (htSeq_mem ν).2
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ ν := one_le_pow₀ (by norm_num)
    nlinarith
  have hind : ∀ ν : ℕ, ContinuousOn (zSeq ν) (Icc t₀ (tSeq ν)) ∧
      supNormOn (zSeq ν) t₀ (tSeq ν) ≤ R * (2 : ℝ) ^ ν ∧
      supNormOn (fun t ↦ zSeq ν t - x t) t₀ (tSeq ν) ≤
        (1 / 2 : ℝ) ^ ν * supNormOn (fun t ↦ z₁ t - x t) t₀ (tSeq 0) := by
    intro ν
    induction ν with
    | zero =>
        exact ⟨hz₁_cont, by dsimp only [zSeq]; simpa using le_of_lt hz₁R, by simp [zSeq]⟩
    | succ ν ih =>
        obtain ⟨hz_cont, hzR, hz_err⟩ := ih
        have hstep_cont_ν : ContinuousOn (zSeq (ν + 1)) (Icc t₀ (tSeq ν)) :=
          continuousOn_fixedPointOp sys hreg ht₀ ht₀τ hy hu
            (Ioc_subset_Icc_self (htSeq_mem ν)) hz_cont
        have hle_t : tSeq (ν + 1) ≤ tSeq ν := htSeq_anti (Nat.le_succ ν)
        have hstep_cont : ContinuousOn (zSeq (ν + 1)) (Icc t₀ (tSeq (ν + 1))) :=
          hstep_cont_ν.mono (Icc_subset_Icc_right hle_t)
        have hx_cont_ν : ContinuousOn x (Icc t₀ (tSeq ν)) :=
          hx_cont.mono (Icc_subset_Icc_right (htSeq_mem ν).2)
        have hx_cont_succ : ContinuousOn x (Icc t₀ (tSeq (ν + 1))) :=
          hx_cont.mono (Icc_subset_Icc_right (htSeq_mem (ν + 1)).2)
        have herr_ν : supNormOn (fun t ↦ zSeq (ν + 1) t - x t) t₀ (tSeq ν) ≤
            (1 / 2 : ℝ) * supNormOn (fun t ↦ zSeq ν t - x t) t₀ (tSeq ν) := by
          have hcongr : supNormOn (fun t ↦ zSeq (ν + 1) t - x t) t₀ (tSeq ν) =
              supNormOn
                (fun t ↦ fixedPointOp sys hreg ht₀ ht₀τ hy hu (tSeq ν) (zSeq ν) t -
                  fixedPointOp sys hreg ht₀ ht₀τ hy hu (tSeq ν) x t) t₀ (tSeq ν) := by
            simp only [supNormOn_def]
            congr 1; ext s
            rw [fixedPointOp_self_eq sys hreg ht₀ ht₀τ hy hu hxy (htSeq_mem ν)
              (hPsi (tSeq ν) (htSeq_mem ν)) s.2]
          rw [hcongr]
          exact htSeq_contr ν (zSeq ν) x hz_cont hx_cont_ν hzR (hxR_ν ν)
        have herr_sub : supNormOn (fun t ↦ zSeq (ν + 1) t - x t) t₀ (tSeq (ν + 1)) ≤
            supNormOn (fun t ↦ zSeq (ν + 1) t - x t) t₀ (tSeq ν) :=
          supNormOn_mono_right t₀ (tSeq (ν + 1)) (tSeq ν) (hstep_cont_ν.sub hx_cont_ν)
            (le_of_lt (htSeq_mem (ν + 1)).1) hle_t
        have herr_succ : supNormOn (fun t ↦ zSeq (ν + 1) t - x t) t₀ (tSeq (ν + 1)) ≤
            (1 / 2 : ℝ) ^ (ν + 1) * supNormOn (fun t ↦ z₁ t - x t) t₀ (tSeq 0) :=
          herr_sub.trans (herr_ν.trans ((mul_le_mul_of_nonneg_left hz_err (by norm_num)).trans_eq
            (by rw [pow_succ']; ring)))
        have htri : supNormOn (zSeq (ν + 1)) t₀ (tSeq (ν + 1)) ≤
            supNormOn x t₀ (tSeq (ν + 1)) +
              supNormOn (fun t ↦ zSeq (ν + 1) t - x t) t₀ (tSeq (ν + 1)) := by
          simpa [supNormOn_def, add_sub_cancel] using
            supNormOn_add_le t₀ (tSeq (ν + 1)) hx_cont_succ (hstep_cont.sub hx_cont_succ)
              (le_of_lt (htSeq_mem (ν + 1)).1)
        have hdiff_bound : supNormOn (fun t ↦ zSeq ν t - x t) t₀ (tSeq ν) ≤
            2 * (R * (2 : ℝ) ^ ν) :=
          (supNormOn_sub_le t₀ (tSeq ν) hz_cont hx_cont_ν (le_of_lt (htSeq_mem ν).1)).trans
            ((add_le_add hzR (hxR_ν ν)).trans_eq (by ring))
        have hx_part : supNormOn x t₀ (tSeq (ν + 1)) ≤ R * (2 : ℝ) ^ ν :=
          (supNormOn_mono_right t₀ (tSeq (ν + 1)) (tSeq ν) hx_cont_ν
            (le_of_lt (htSeq_mem (ν + 1)).1) hle_t).trans (hxR_ν ν)
        have hz_succ_R : supNormOn (zSeq (ν + 1)) t₀ (tSeq (ν + 1)) ≤ R * (2 : ℝ) ^ (ν + 1) :=
          htri.trans ((add_le_add hx_part (herr_sub.trans (herr_ν.trans
            (mul_le_mul_of_nonneg_left hdiff_bound (by norm_num))))).trans_eq
            (by rw [pow_succ]; ring))
        exact ⟨hstep_cont, hz_succ_R, herr_succ⟩
  refine ⟨hind, ?_⟩
  let D₀ := supNormOn (fun t ↦ z₁ t - x t) t₀ (tSeq 0)
  have hdiff_tendsto : Tendsto (fun ν ↦ zSeq ν (tSeq ν) - x (tSeq ν)) atTop (𝓝 0) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (g := fun ν ↦ (1 / 2 : ℝ) ^ ν * D₀) (fun _ ↦ norm_nonneg _) ?_ ?_)
    · intro ν
      rw [sub_zero]
      obtain ⟨hz_cont, _, hz_err⟩ := hind ν
      exact (norm_le_supNormOn (hz_cont.sub (hx_cont.mono (Icc_subset_Icc_right (htSeq_mem ν).2)))
        (right_mem_Icc.mpr (le_of_lt (htSeq_mem ν).1))).trans hz_err
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).mul_const D₀
  have hx_tendsto : Tendsto (fun ν ↦ x (tSeq ν)) atTop (𝓝 x₀) := by
    rw [← hx_init]
    exact (hx_cont t₀ (left_mem_Icc.mpr ht₀τ)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htSeq_lim
        (Eventually.of_forall fun ν ↦ Ioc_subset_Icc_self (htSeq_mem ν)))
  simpa using hdiff_tendsto.add hx_tendsto

/-- **Case II Constructive Algorithm Convergence (equations (2.33)–(2.35)):**
Running the Case I iteration from `z_0^i := 0` for each candidate radius `R^{(i)} := i + 1`
(`i = 0, 1, ...`) and taking the diagonal evaluation `X_ν := z_ν^ν(t_ν^ν)` converges to `x₀`
for every trajectory `x` without any a priori bound on `‖x‖_{[t₀, τ]}`.
Here `htSeq_diag_lim` makes explicit the diagonal-limit condition `t_ν^ν → t₀` required for
`x(t_ν^ν) → x₀` (omitted in the source prose at line 282, which states only `t_ν^i → t₀` per
fixed `i`; `proposition_2_1` satisfies it via `tSeq i ν < t₀ + 1 / (ν + 1)`). -/
theorem caseTwo_algorithm_converges {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (hreg : IsCaratheodoryRegular sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ ≤ τ)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → EuclideanSpace ℝ (Fin k)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hy : IsBoundedMeasurableOn y t₀ τ) (hu : IsBoundedMeasurableOn u t₀ τ)
    (hxy : IsOutputTrajectoryPair sys t₀ τ x₀ u y x)
    (hPsi : ∀ t ∈ Ioc t₀ τ, (gramianPsi sys hreg ht₀ ht₀τ hy hu t).PosDef)
    (tSeq : ℕ → ℕ → ℝ)
    (htSeq_mem : ∀ i ν, tSeq i ν ∈ Ioc t₀ τ)
    (htSeq_anti : ∀ i, Antitone (tSeq i))
    (htSeq_lim : ∀ i, Tendsto (tSeq i) atTop (𝓝 t₀))
    (htSeq_diag_lim : Tendsto (fun ν ↦ tSeq ν ν) atTop (𝓝 t₀))
    (htSeq_contr : ∀ i ν, ∀ d₁ d₂ : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn d₁ (Icc t₀ (tSeq i ν)) → ContinuousOn d₂ (Icc t₀ (tSeq i ν)) →
      supNormOn d₁ t₀ (tSeq i ν) ≤ ((i : ℝ) + 1) * (2 : ℝ) ^ ν →
      supNormOn d₂ t₀ (tSeq i ν) ≤ ((i : ℝ) + 1) * (2 : ℝ) ^ ν →
      supNormOn
        (fun t ↦ fixedPointOp sys hreg ht₀ ht₀τ hy hu (tSeq i ν) d₁ t -
          fixedPointOp sys hreg ht₀ ht₀τ hy hu (tSeq i ν) d₂ t)
        t₀ (tSeq i ν) ≤ (1 / 2 : ℝ) * supNormOn (fun t ↦ d₁ t - d₂ t) t₀ (tSeq i ν)) :
    let zSeq : ℕ → ℕ → ℝ → EuclideanSpace ℝ (Fin n) :=
      fun i ↦ Nat.rec 0 fun ν zPrev ↦ fixedPointOp sys hreg ht₀ ht₀τ hy hu (tSeq i ν) zPrev
    (∃ k₀ : ℕ, ∀ ν ≥ k₀,
      ‖zSeq ν ν (tSeq ν ν) - x (tSeq ν ν)‖ ≤
        (1 / 2 : ℝ) ^ ν * ((k₀ : ℝ) + 1)) ∧
    Tendsto (fun ν ↦ zSeq ν ν (tSeq ν ν)) atTop (𝓝 x₀) := by
  dsimp only
  let zSeq : ℕ → ℕ → ℝ → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ Nat.rec 0 fun ν zPrev ↦ fixedPointOp sys hreg ht₀ ht₀τ hy hu (tSeq i ν) zPrev
  have hx_cl := (isOutputTrajectoryPair_def sys t₀ τ x₀ u y x ▸ hxy).1
  have hx_props := isClosedLoopTrajectory_def sys t₀ τ x₀ u y x ▸ hx_cl
  have hx_cont : ContinuousOn x (Icc t₀ τ) := hx_props.2.1
  have hx_init : x t₀ = x₀ := hx_props.2.2.1
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (supNormOn x t₀ τ)
  have hxR_k₀ : supNormOn x t₀ τ < (k₀ : ℝ) + 1 := by linarith
  have hdiag_bound : ∀ ν ≥ k₀,
      ‖zSeq ν ν (tSeq ν ν) - x (tSeq ν ν)‖ ≤ (1 / 2 : ℝ) ^ ν * ((k₀ : ℝ) + 1) := by
    intro ν hν
    have hRν : (0 : ℝ) < (ν : ℝ) + 1 := by positivity
    have hxR_ν : supNormOn x t₀ τ < (ν : ℝ) + 1 := by
      have : (k₀ : ℝ) ≤ (ν : ℝ) := Nat.cast_le.mpr hν; linarith
    obtain ⟨hz_cont, _, hz_err⟩ := (caseOne_algorithm_converges sys hreg ht₀ ht₀τ hy hu hxy hPsi
      hRν hxR_ν (tSeq ν) (htSeq_mem ν) (htSeq_anti ν) (htSeq_lim ν) (htSeq_contr ν)
      0 continuousOn_const (by simpa [supNormOn_def] using hRν)).1 ν
    have hpt := (norm_le_supNormOn
      (hz_cont.sub (hx_cont.mono (Icc_subset_Icc_right (htSeq_mem ν ν).2)))
      (right_mem_Icc.mpr (le_of_lt (htSeq_mem ν ν).1))).trans hz_err
    have hD₀ : supNormOn (fun t ↦ (0 : EuclideanSpace ℝ (Fin n)) - x t) t₀ (tSeq ν 0) ≤
        (k₀ : ℝ) + 1 := by
      have heq : supNormOn (fun t ↦ (0 : EuclideanSpace ℝ (Fin n)) - x t) t₀ (tSeq ν 0) =
          supNormOn x t₀ (tSeq ν 0) := by simp [supNormOn_def]
      rw [heq]
      exact (supNormOn_mono_right t₀ (tSeq ν 0) τ hx_cont (le_of_lt (htSeq_mem ν 0).1)
        (htSeq_mem ν 0).2).trans (le_of_lt hxR_k₀)
    exact hpt.trans (mul_le_mul_of_nonneg_left hD₀ (by positivity))
  refine ⟨⟨k₀, hdiag_bound⟩, ?_⟩
  have hdiff_tendsto : Tendsto (fun ν ↦ zSeq ν ν (tSeq ν ν) - x (tSeq ν ν)) atTop (𝓝 0) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.mono (eventually_ge_atTop k₀) fun ν hν ↦ by simpa using hdiag_bound ν hν) ?_)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_const ((k₀ : ℝ) + 1)
  have hx_tendsto : Tendsto (fun ν ↦ x (tSeq ν ν)) atTop (𝓝 x₀) := by
    rw [← hx_init]
    exact (hx_cont t₀ (left_mem_Icc.mpr ht₀τ)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htSeq_diag_lim
        (Eventually.of_forall fun ν ↦ Ioc_subset_Icc_self (htSeq_mem ν ν)))
  simpa using hdiff_tendsto.add hx_tendsto

private def aeEqSetoid {E : Type*} (t₀ τ : ℝ) : Setoid (ℝ → E) where
  r f g := ∀ᵐ t ∂volume.restrict (Icc t₀ τ), f t = g t
  iseqv :=
    { refl := fun _ ↦ Eventually.of_forall fun _ ↦ rfl
      symm := fun h ↦ h.mono fun _ ht ↦ ht.symm
      trans := fun h₁ h₂ ↦ by filter_upwards [h₁, h₂] with t ht₁ ht₂; exact ht₁.trans ht₂ }

private def aePairSetoid (k m : ℕ) (t₀ τ : ℝ) :
    Setoid ((ℝ → EuclideanSpace ℝ (Fin k)) × (ℝ → EuclideanSpace ℝ (Fin m))) where
  r p₁ p₂ :=
    (∀ᵐ t ∂volume.restrict (Icc t₀ τ), p₁.1 t = p₂.1 t) ∧
    (∀ᵐ t ∂volume.restrict (Icc t₀ τ), p₁.2 t = p₂.2 t)
  iseqv :=
    { refl := fun _ ↦ ⟨Eventually.of_forall fun _ ↦ rfl, Eventually.of_forall fun _ ↦ rfl⟩
      symm := fun h ↦ ⟨h.1.mono fun _ ht ↦ ht.symm, h.2.mono fun _ ht ↦ ht.symm⟩
      trans := fun h₁ h₂ ↦
        ⟨by filter_upwards [h₁.1, h₂.1] with t ht₁ ht₂; exact ht₁.trans ht₂,
         by filter_upwards [h₁.2, h₂.2] with t ht₁ ht₂; exact ht₁.trans ht₂⟩ }

private noncomputable def canonicalAeRep {E : Type*} (t₀ τ : ℝ) (g : ℝ → E) :
    ℝ → E :=
  Quotient.out (Quotient.mk (aeEqSetoid t₀ τ) g)

private lemma canonicalAeRep_congr {E : Type*} {t₀ τ : ℝ} {g₁ g₂ : ℝ → E}
    (hae : ∀ᵐ t ∂volume.restrict (Icc t₀ τ), g₁ t = g₂ t) :
    canonicalAeRep t₀ τ g₁ = canonicalAeRep t₀ τ g₂ := by
  dsimp only [canonicalAeRep]
  rw [Quotient.sound (α := ℝ → E) (s := aeEqSetoid t₀ τ) hae]

private lemma canonicalAeRep_ae_eq {E : Type*} (t₀ τ : ℝ) (g : ℝ → E) :
    ∀ᵐ t ∂volume.restrict (Icc t₀ τ), canonicalAeRep t₀ τ g t = g t :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (aeEqSetoid t₀ τ) g))

private lemma isOutputTrajectoryPair_congr_ae {n m k : ℕ}
    {sys : NonlinearControlSystem n m k} {t₀ τ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)} {y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin k)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ᵐ t ∂volume.restrict (Icc t₀ τ), u₁ t = u₂ t)
    (hy : ∀ᵐ t ∂volume.restrict (Icc t₀ τ), y₁ t = y₂ t)
    (hxy : IsOutputTrajectoryPair sys t₀ τ x₀ u₁ y₁ x) :
    IsOutputTrajectoryPair sys t₀ τ x₀ u₂ y₂ x := by
  have hx_cl := (isOutputTrajectoryPair_def sys t₀ τ x₀ u₁ y₁ x ▸ hxy).1
  have hy_out := (isOutputTrajectoryPair_def sys t₀ τ x₀ u₁ y₁ x ▸ hxy).2
  have hx_props := isClosedLoopTrajectory_def sys t₀ τ x₀ u₁ y₁ x ▸ hx_cl
  rw [isOutputTrajectoryPair_def, isClosedLoopTrajectory_def]
  refine ⟨⟨hx_props.1, hx_props.2.1, hx_props.2.2.1, fun t ht ↦ ?_⟩, ?_⟩
  · rw [hx_props.2.2.2 t ht]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    have hsub : uIoc t₀ t ⊆ Icc t₀ τ :=
      Ioc_subset_Icc_self.trans (uIcc_subset_Icc (left_mem_Icc.mpr hx_props.1) ht)
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hy,
      (ae_restrict_iff' measurableSet_Icc).mp hu] with s hys hus hsu
    have hs : s ∈ Icc t₀ τ := hsub hsu
    rw [hys hs, hus hs]
  · filter_upwards [hy, hu, hy_out] with t hyt hut hyout
    rw [← hyt, ← hut, hyout]

/-- **Proposition 2.1 (Solvability of Approximate SEDP and Observability):**
If Assumptions **A1** and **A2** hold for a Carathéodory-regular system (1.1), then the
approximate State Estimation Design Problem (Definition 2.3) is solvable over `I`, and
consequently system (1.1) is observable over `I` (Definition 2.1). -/
theorem proposition_2_1 {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (hreg : IsCaratheodoryRegular sys)
    (U : InputFamily m) (hU : IsValidInputFamily U) (I : Set ℝ)
    (hA1 : HasPersistenceOfExcitationA1 sys hreg U I)
    (hA2 : HasContractionPropertyA2 sys hreg U I) :
    IsApproxSEDPSolvableOver sys U I ∧ IsObservableOver sys U I := by
  have happrox : IsApproxSEDPSolvableOver sys U I := by
    obtain ⟨hI, hI0, hA1_spec⟩ := hA1
    have hA2_contr := exists_contraction_time_of_A2 sys hreg U I hA2
    rw [isApproxSEDPSolvableOver_def]
    refine ⟨hI, hI0, fun t₀ ht₀ ↦ ?_⟩
    obtain ⟨δ₁, hδ₁, hA1_τ⟩ := hA1_spec t₀ ht₀
    obtain ⟨δ₂, hδ₂, hA2_τ⟩ := hA2_contr t₀ ht₀
    let δ := min δ₁ δ₂
    refine ⟨δ, lt_min hδ₁ hδ₂, Ioo t₀ (t₀ + δ), Subset.rfl, by simp, ?_⟩
    classical
    let StepProp (τ : ℝ) (ht₀τ : t₀ ≤ τ)
        (y : ℝ → EuclideanSpace ℝ (Fin k)) (u : ℝ → EuclideanSpace ℝ (Fin m))
        (hy : IsBoundedMeasurableOn y t₀ τ) (hu : IsBoundedMeasurableOn u t₀ τ) : Prop :=
      ∀ ℓ R θ : ℝ, 0 < ℓ → ℓ < 1 → 0 < R → 0 < θ →
        ∃ T ∈ Ioo t₀ (min (t₀ + θ) τ),
          ∀ d₁ d₂ : ℝ → EuclideanSpace ℝ (Fin n),
            ContinuousOn d₁ (Icc t₀ T) → ContinuousOn d₂ (Icc t₀ T) →
            supNormOn d₁ t₀ T ≤ R → supNormOn d₂ t₀ T ≤ R →
            supNormOn
              (fun t ↦ fixedPointOp sys hreg (hI0 ht₀) ht₀τ hy hu T d₁ t -
                fixedPointOp sys hreg (hI0 ht₀) ht₀τ hy hu T d₂ t)
              t₀ T ≤ ℓ * supNormOn (fun t ↦ d₁ t - d₂ t) t₀ T
    let buildTSeq : ∀ (τ : ℝ) (ht₀τ : t₀ ≤ τ)
        (y : ℝ → EuclideanSpace ℝ (Fin k)) (u : ℝ → EuclideanSpace ℝ (Fin m))
        (hy : IsBoundedMeasurableOn y t₀ τ) (hu : IsBoundedMeasurableOn u t₀ τ),
        StepProp τ ht₀τ y u hy hu → ℕ → ℕ → {T : ℝ // T ∈ Ioo t₀ (min (t₀ + 1) τ)} :=
      fun τ ht₀τ y u hy hu hstep i ↦
        Nat.rec
          (let hex := hstep (1 / 2) ((i : ℝ) + 1) 1 (by norm_num) (by norm_num)
            (by positivity) zero_lt_one;
            ⟨hex.choose, hex.choose_spec.1⟩)
          (fun ν tPrev ↦
            let θ := min (tPrev.1 - t₀) (1 / ((ν : ℝ) + 2))
            have hθ : 0 < θ := lt_min (sub_pos.mpr tPrev.2.1) (by positivity)
            let hex := hstep (1 / 2) (((i : ℝ) + 1) * (2 : ℝ) ^ (ν + 1)) θ
              (by norm_num) (by norm_num) (by positivity) hθ
            have hθ_le : θ ≤ 1 :=
              (min_le_right _ _).trans ((div_le_one (by positivity)).mpr (by linarith))
            ⟨hex.choose, hex.choose_spec.1.1,
              lt_of_lt_of_le hex.choose_spec.1.2 (min_le_min_right τ (by linarith))⟩)
    let ValidRep (τ : ℝ) (q : Quotient (aePairSetoid k m t₀ τ))
        (p : (ℝ → EuclideanSpace ℝ (Fin k)) × (ℝ → EuclideanSpace ℝ (Fin m))) : Prop :=
      Quotient.mk (aePairSetoid k m t₀ τ) p = q ∧
      ∃ (ht₀τ : t₀ ≤ τ) (hu_in : p.2 ∈ U t₀ τ) (hy_out : p.1 ∈ outputSet sys t₀ τ p.2)
        (hy : IsBoundedMeasurableOn p.1 t₀ τ) (hu : IsBoundedMeasurableOn p.2 t₀ τ),
        StepProp τ ht₀τ p.1 p.2 hy hu
    let evalClass : ℕ → ∀ τ : ℝ, Quotient (aePairSetoid k m t₀ τ) → EuclideanSpace ℝ (Fin n) :=
      fun ν τ q ↦
        if h : ∃ p, ValidRep τ q p then
          let p := h.choose
          let hp := h.choose_spec.2
          let ht₀τ := hp.choose
          let hy := hp.choose_spec.choose_spec.choose_spec.choose
          let hu := hp.choose_spec.choose_spec.choose_spec.choose_spec.choose
          let hstep := hp.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
          let tSeq : ℕ → ℕ → ℝ := fun i m ↦ (buildTSeq τ ht₀τ p.1 p.2 hy hu hstep i m).1
          let zSeq : ℕ → ℕ → ℝ → EuclideanSpace ℝ (Fin n) :=
            fun i ↦ Nat.rec 0 fun m zPrev ↦
              fixedPointOp sys hreg (hI0 ht₀) ht₀τ hy hu (tSeq i m) zPrev
          zSeq ν ν (tSeq ν ν)
        else 0
    let X : ℕ → ℝ → (ℝ → EuclideanSpace ℝ (Fin k)) →
        (ℝ → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n) :=
      fun ν τ y u ↦ evalClass ν τ (Quotient.mk (aePairSetoid k m t₀ τ) (y, u))
    refine ⟨X, fun ν ↦ ?_, fun τ hτ u hu y hy x₀ x hxy ↦ ?_⟩
    · rw [isAeInvariantFunctional_def]
      intro τ _ y₁ y₂ u₁ u₂ hy_ae hu_ae
      dsimp only [X]
      have hq : Quotient.mk (aePairSetoid k m t₀ τ) (y₁, u₁) =
          Quotient.mk (aePairSetoid k m t₀ τ) (y₂, u₂) :=
        Quotient.sound (s := aePairSetoid k m t₀ τ) (a := (y₁, u₁)) (b := (y₂, u₂))
          ⟨hy_ae, hu_ae⟩
      rw [hq]
    · have hτ₁ : τ ∈ Ioo t₀ (t₀ + δ₁) := ⟨hτ.1, by linarith [hτ.2, min_le_left δ₁ δ₂]⟩
      have hτ₂ : τ ∈ Ioo t₀ (t₀ + δ₂) := ⟨hτ.1, by linarith [hτ.2, min_le_right δ₁ δ₂]⟩
      have ht₀τ : t₀ ≤ τ := le_of_lt hτ.1
      have hy_bm : IsBoundedMeasurableOn y t₀ τ := (mem_outputSet_iff.mp hy).1
      have hu_bm : IsBoundedMeasurableOn u t₀ τ :=
        (isValidInputFamily_def U ▸ hU).2.1 t₀ τ u (hI0 ht₀) hτ.1 hu
      have hex : ∃ p, ValidRep τ (Quotient.mk (aePairSetoid k m t₀ τ) (y, u)) p :=
        ⟨(y, u), rfl, ht₀τ, hu, hy, hy_bm, hu_bm, hA2_τ τ hτ₂ u hu y hy hu_bm hy_bm⟩
      let p' := hex.choose
      let hmk : Quotient.mk (aePairSetoid k m t₀ τ) p' =
          Quotient.mk (aePairSetoid k m t₀ τ) (y, u) := hex.choose_spec.1
      let hp' := hex.choose_spec.2
      let ht₀τ' := hp'.choose
      let hu' : p'.2 ∈ U t₀ τ := hp'.choose_spec.choose
      let hy' : p'.1 ∈ outputSet sys t₀ τ p'.2 := hp'.choose_spec.choose_spec.choose
      let hy'_bm := hp'.choose_spec.choose_spec.choose_spec.choose
      let hu'_bm := hp'.choose_spec.choose_spec.choose_spec.choose_spec.choose
      let hstep' := hp'.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
      have hae : (∀ᵐ t ∂volume.restrict (Icc t₀ τ), p'.1 t = y t) ∧
          (∀ᵐ t ∂volume.restrict (Icc t₀ τ), p'.2 t = u t) :=
        Quotient.exact (s := aePairSetoid k m t₀ τ) hmk
      have hy_ae' : ∀ᵐ t ∂volume.restrict (Icc t₀ τ), y t = p'.1 t :=
        hae.1.mono fun _ h ↦ h.symm
      have hu_ae' : ∀ᵐ t ∂volume.restrict (Icc t₀ τ), u t = p'.2 t :=
        hae.2.mono fun _ h ↦ h.symm
      have hxy' : IsOutputTrajectoryPair sys t₀ τ x₀ p'.2 p'.1 x :=
        isOutputTrajectoryPair_congr_ae hu_ae' hy_ae' hxy
      have hX_eq : ∀ ν, X ν τ y u =
          (let tSeq : ℕ → ℕ → ℝ :=
             fun i m ↦ (buildTSeq τ ht₀τ' p'.1 p'.2 hy'_bm hu'_bm hstep' i m).1;
           let zSeq : ℕ → ℕ → ℝ → EuclideanSpace ℝ (Fin n) :=
             fun i ↦ Nat.rec 0 fun m zPrev ↦
               fixedPointOp sys hreg (hI0 ht₀) ht₀τ' hy'_bm hu'_bm (tSeq i m) zPrev;
           zSeq ν ν (tSeq ν ν)) :=
        fun ν ↦ dite_eq_left hex
      simp only [hX_eq]
      let tSeq : ℕ → ℕ → ℝ := fun i m ↦ (buildTSeq τ ht₀τ' p'.1 p'.2 hy'_bm hu'_bm hstep' i m).1
      have htSeq_mem : ∀ i m, tSeq i m ∈ Ioc t₀ τ := fun i m ↦
        have hm := (buildTSeq τ ht₀τ' p'.1 p'.2 hy'_bm hu'_bm hstep' i m).2
        ⟨hm.1, le_of_lt (lt_of_lt_of_le hm.2 (min_le_right _ _))⟩
      have hstep_succ : ∀ i m,
          let tPrev := buildTSeq τ ht₀τ' p'.1 p'.2 hy'_bm hu'_bm hstep' i m
          tSeq i (m + 1) < t₀ + min (tPrev.1 - t₀) (1 / ((m : ℝ) + 2)) := by
        intro i m
        let tPrev := buildTSeq τ ht₀τ' p'.1 p'.2 hy'_bm hu'_bm hstep' i m
        let θ := min (tPrev.1 - t₀) (1 / ((m : ℝ) + 2))
        have hθ : 0 < θ := lt_min (sub_pos.mpr tPrev.2.1) (by positivity)
        exact lt_of_lt_of_le
          (hstep' (1 / 2) (((i : ℝ) + 1) * (2 : ℝ) ^ (m + 1)) θ
            (by norm_num) (by norm_num) (by positivity) hθ).choose_spec.1.2
          (min_le_left _ _)
      have htSeq_upper : ∀ i m, tSeq i m < t₀ + 1 / ((m : ℝ) + 1) := by
        intro i m
        cases m with
        | zero =>
            simpa using lt_of_lt_of_le
              (buildTSeq τ ht₀τ' p'.1 p'.2 hy'_bm hu'_bm hstep' i 0).2.2 (min_le_left _ _)
        | succ m =>
            have h1 := hstep_succ i m
            have h3 : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1) = 1 / ((m : ℝ) + 2) := by
              push_cast; ring
            have h2 : t₀ + min ((buildTSeq τ ht₀τ' p'.1 p'.2 hy'_bm hu'_bm hstep' i m).1 - t₀)
                (1 / ((m : ℝ) + 2)) ≤ t₀ + 1 / (((m + 1 : ℕ) : ℝ) + 1) := by
              rw [h3]
              linarith [min_le_right
                ((buildTSeq τ ht₀τ' p'.1 p'.2 hy'_bm hu'_bm hstep' i m).1 - t₀) (1 / ((m : ℝ) + 2))]
            exact lt_of_lt_of_le h1 h2
      have htSeq_anti : ∀ i, Antitone (tSeq i) := by
        refine fun i ↦ antitone_nat_of_succ_le fun m ↦ le_of_lt ?_
        have h1 := hstep_succ i m
        linarith [min_le_left ((buildTSeq τ ht₀τ' p'.1 p'.2 hy'_bm hu'_bm hstep' i m).1 - t₀)
          (1 / ((m : ℝ) + 2))]
      have htend_of : ∀ f : ℕ → ℝ, (∀ m, t₀ < f m) → (∀ m, f m < t₀ + 1 / ((m : ℝ) + 1)) →
          Tendsto f atTop (𝓝 t₀) := by
        intro f hf0 hf1
        refine tendsto_iff_norm_sub_tendsto_zero.mpr
          (squeeze_zero (f := fun m ↦ ‖f m - t₀‖) (g := fun m ↦ 1 / ((m : ℝ) + 1))
            (fun _ ↦ norm_nonneg _) ?_ ?_)
        · intro m; rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (hf0 m))]; linarith [hf1 m]
        · simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      have htSeq_contr : ∀ i m, ∀ d₁ d₂ : ℝ → EuclideanSpace ℝ (Fin n),
          ContinuousOn d₁ (Icc t₀ (tSeq i m)) → ContinuousOn d₂ (Icc t₀ (tSeq i m)) →
          supNormOn d₁ t₀ (tSeq i m) ≤ ((i : ℝ) + 1) * (2 : ℝ) ^ m →
          supNormOn d₂ t₀ (tSeq i m) ≤ ((i : ℝ) + 1) * (2 : ℝ) ^ m →
          supNormOn
            (fun t ↦ fixedPointOp sys hreg (hI0 ht₀) ht₀τ' hy'_bm hu'_bm (tSeq i m) d₁ t -
              fixedPointOp sys hreg (hI0 ht₀) ht₀τ' hy'_bm hu'_bm (tSeq i m) d₂ t)
            t₀ (tSeq i m) ≤ (1 / 2 : ℝ) * supNormOn (fun t ↦ d₁ t - d₂ t) t₀ (tSeq i m) := by
        intro i m
        cases m with
        | zero =>
            have h0 := (hstep' (1 / 2) ((i : ℝ) + 1) 1 (by norm_num) (by norm_num)
              (by positivity) zero_lt_one).choose_spec.2
            intro d₁ d₂ hd₁ hd₂ hd₁R hd₂R
            rw [pow_zero, mul_one] at hd₁R hd₂R
            exact h0 d₁ d₂ hd₁ hd₂ hd₁R hd₂R
        | succ m =>
            let tPrev := buildTSeq τ ht₀τ' p'.1 p'.2 hy'_bm hu'_bm hstep' i m
            let θ := min (tPrev.1 - t₀) (1 / ((m : ℝ) + 2))
            have hθ : 0 < θ := lt_min (sub_pos.mpr tPrev.2.1) (by positivity)
            exact (hstep' (1 / 2) (((i : ℝ) + 1) * (2 : ℝ) ^ (m + 1)) θ
              (by norm_num) (by norm_num) (by positivity) hθ).choose_spec.2
      exact (caseTwo_algorithm_converges sys hreg (hI0 ht₀) ht₀τ' hy'_bm hu'_bm hxy'
        (hA1_τ τ hτ₁ p'.2 hu' p'.1 hy' hu'_bm hy'_bm) tSeq htSeq_mem htSeq_anti
        (fun i ↦ htend_of (tSeq i) (fun m ↦ (htSeq_mem i m).1) (htSeq_upper i))
        (htend_of (fun m ↦ tSeq m m) (fun m ↦ (htSeq_mem m m).1) (fun m ↦ htSeq_upper m m))
        htSeq_contr).2
  exact ⟨happrox, happrox.isObservableOver⟩

/-- **Remark 2.1(i) & Equation (2.7) (Uniform Trajectory Approximation):**
Whenever initial-state estimates `ξ_ν → x₀` converge (in particular, from any solution
`{X_ν}` of the approximate SEDP), the closed-loop trajectories `x̂_ν(·; t₀, ξ_ν, u)` converge
uniformly on `[t₀, T]` to `x(·; t₀, x₀, u)` for every `T ≥ t₀` on which the trajectories exist. -/
theorem uniform_traj_approx_of_approxSEDP {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (hreg : IsCaratheodoryRegular sys)
    {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin n)} {ξ : ℕ → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → EuclideanSpace ℝ (Fin k)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {xHat : ℕ → ℝ → EuclideanSpace ℝ (Fin n)}
    (hy : IsBoundedMeasurableOn y t₀ T) (hu : IsBoundedMeasurableOn u t₀ T)
    (hx : IsClosedLoopTrajectory sys t₀ T x₀ u y x)
    (hxHat : ∀ ν : ℕ, IsClosedLoopTrajectory sys t₀ T (ξ ν) u y (xHat ν))
    (hξ : Tendsto ξ atTop (𝓝 x₀)) :
    Tendsto (fun ν ↦ supNormOn (fun s ↦ xHat ν s - x s) t₀ T) atTop (𝓝 0) := by
  have hx_props := isClosedLoopTrajectory_def sys t₀ T x₀ u y x ▸ hx
  have hx_cont : ContinuousOn x (Icc t₀ T) := hx_props.2.1
  have hx_init : x t₀ = x₀ := hx_props.2.2.1
  obtain ⟨Cx, hCx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  let Rx : ℝ := max Cx 0 + 1
  have hRx_pos : 0 < Rx := by positivity
  obtain ⟨Ry, hRy0, hRy⟩ := hy.exists_nonneg_norm_le
  obtain ⟨Ru, hRu0, hRu⟩ := hu.exists_nonneg_norm_le
  obtain ⟨B, hB, _, _, hB_ae⟩ := hreg.exists_bound_A_C_comp ht₀ ht₀T hy hu
  obtain ⟨L, hL, hLip⟩ := hreg.2.2.2.2.2.2.1 t₀ T Ry Ru Rx ht₀ ht₀T hRy0 hRu0 (le_of_lt hRx_pos)
  let K := B + L
  have hK : 0 < K := add_pos hB hL
  let E := Real.exp (K * (T - t₀))
  have hE : 1 ≤ E := Real.one_le_exp (mul_nonneg (le_of_lt hK) (sub_nonneg.mpr ht₀T))
  have h_est : ∀ ν : ℕ, ‖ξ ν - x₀‖ * E < 1 →
      supNormOn (fun s ↦ xHat ν s - x s) t₀ T ≤ ‖ξ ν - x₀‖ * E := by
    intro ν hsmall
    have hxHat_props := isClosedLoopTrajectory_def sys t₀ T (ξ ν) u y (xHat ν) ▸ hxHat ν
    have hxHat_cont : ContinuousOn (xHat ν) (Icc t₀ T) := hxHat_props.2.1
    have hxHat_init : xHat ν t₀ = ξ ν := hxHat_props.2.2.1
    have hξ_lt_one : ‖ξ ν - x₀‖ < 1 := by nlinarith [norm_nonneg (ξ ν - x₀)]
    have hgronwall_on : ∀ t₁ ∈ Icc t₀ T,
        (∀ s ∈ Icc t₀ t₁, ‖xHat ν s - x s‖ ≤ 1) →
        ∀ r ∈ Icc t₀ t₁, ‖xHat ν r - x r‖ ≤ ‖ξ ν - x₀‖ * Real.exp (K * (r - t₀)) := by
      intro t₁ ht₁ hball
      have hsub₁ : Icc t₀ t₁ ⊆ Icc t₀ T := Icc_subset_Icc_right ht₁.2
      have hgr : ∀ r ∈ Icc t₀ t₁,
          ‖xHat ν r - x r‖ ≤ ‖ξ ν - x₀‖ + ∫ s in t₀..r, K * ‖xHat ν s - x s‖ := by
        intro r hr
        have hrT : r ∈ Icc t₀ T := hsub₁ hr
        have hsub_r : Icc t₀ r ⊆ Icc t₀ T := Icc_subset_Icc_right hrT.2
        have hint_rhs (z : ℝ → EuclideanSpace ℝ (Fin n)) (hz_cont : ContinuousOn z (Icc t₀ T)) :
            IntervalIntegrable
              (fun s ↦ Matrix.toEuclideanLin (sys.A s (y s) (u s)) (z s) +
                sys.f s (y s) (z s) (u s)) volume t₀ r := by
          obtain ⟨Cz, hCz⟩ := isCompact_Icc.exists_bound_of_continuousOn hz_cont
          have hAz := integrableOn_toEuclideanLin_of_ae_bound (le_of_lt hB)
            (hreg.aestronglyMeasurable_A_comp ht₀ hy.1 hu.1) (hB_ae.mono fun _ h ↦ h.1)
            (hz_cont.aestronglyMeasurable measurableSet_Icc)
            (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦
              (hCz s hs).trans (le_max_left Cz 0))
          exact intervalIntegrable_of_integrableOn_sub
            (hAz.add (integrableOn_f_of_cont hreg ht₀ ht₀T hy hz_cont hu)) hrT
        have hdiff_eq : xHat ν r - x r = (ξ ν - x₀) +
            ∫ s in t₀..r,
              ((Matrix.toEuclideanLin (sys.A s (y s) (u s)) (xHat ν s) +
                  sys.f s (y s) (xHat ν s) (u s)) -
                (Matrix.toEuclideanLin (sys.A s (y s) (u s)) (x s) +
                  sys.f s (y s) (x s) (u s))) := by
          rw [hxHat_props.2.2.2 r hrT, hx_props.2.2.2 r hrT, add_sub_add_comm]
          congr 1
          exact (intervalIntegral.integral_sub (hint_rhs (xHat ν) hxHat_cont)
            (hint_rhs x hx_cont)).symm
        have hnorm_ii : IntervalIntegrable (fun s ↦ K * ‖xHat ν s - x s‖) volume t₀ r :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
            ((continuousOn_const.mul ((hxHat_cont.sub hx_cont).norm.mono hsub_r)).integrableOn_Icc)
        rw [hdiff_eq]
        refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
        refine intervalIntegral.norm_integral_le_of_norm_le hr.1 ?_ hnorm_ii
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hB_ae,
          (ae_restrict_iff' measurableSet_Icc).mp hRy,
          (ae_restrict_iff' measurableSet_Icc).mp hRu] with s hsB hys hus hsr
        have hsT : s ∈ Icc t₀ T := hsub_r ⟨hsr.1.le, hsr.2⟩
        have hx_Rx : ‖x s‖ ≤ Rx := by
          have := (hCx s hsT).trans (le_max_left Cx 0); dsimp only [Rx]; linarith
        have hxHat_Rx : ‖xHat ν s‖ ≤ Rx := by
          have h1 : ‖xHat ν s‖ ≤ ‖xHat ν s - x s‖ + ‖x s‖ := by
            simpa using norm_add_le (xHat ν s - x s) (x s)
          have h2 := hball s ⟨hsr.1.le, hsr.2.trans hr.2⟩
          have h3 := (hCx s hsT).trans (le_max_left Cx 0)
          dsimp only [Rx]
          linarith
        have hA_term :
            ‖Matrix.toEuclideanLin (sys.A s (y s) (u s)) (xHat ν s) -
              Matrix.toEuclideanLin (sys.A s (y s) (u s)) (x s)‖ ≤
            B * ‖xHat ν s - x s‖ := by
          rw [← map_sub]
          exact (norm_toEuclideanLin_le _ _).trans
            (mul_le_mul_of_nonneg_right (hsB hsT).1 (norm_nonneg _))
        have hf_term :
            ‖sys.f s (y s) (xHat ν s) (u s) - sys.f s (y s) (x s) (u s)‖ ≤
            L * ‖xHat ν s - x s‖ :=
          hLip s hsT (y s) (u s) (hys hsT) (hus hsT) (xHat ν s) (x s) hxHat_Rx hx_Rx
        calc ‖(Matrix.toEuclideanLin (sys.A s (y s) (u s)) (xHat ν s) +
                sys.f s (y s) (xHat ν s) (u s)) -
              (Matrix.toEuclideanLin (sys.A s (y s) (u s)) (x s) +
                sys.f s (y s) (x s) (u s))‖
          _ = ‖(Matrix.toEuclideanLin (sys.A s (y s) (u s)) (xHat ν s) -
                  Matrix.toEuclideanLin (sys.A s (y s) (u s)) (x s)) +
                (sys.f s (y s) (xHat ν s) (u s) - sys.f s (y s) (x s) (u s))‖ := by
              congr 1; abel
          _ ≤ B * ‖xHat ν s - x s‖ + L * ‖xHat ν s - x s‖ :=
              (norm_add_le _ _).trans (add_le_add hA_term hf_term)
          _ = K * ‖xHat ν s - x s‖ := by dsimp only [K]; ring
      have hb := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
        ((hxHat_cont.sub hx_cont).norm.mono hsub₁)
        (integrableOn_const (hs := measure_Icc_lt_top.ne))
        (Eventually.of_forall fun _ ↦ le_of_lt hK) hgr
      intro r hr
      have hbr := hb r hr
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (r - t₀) K] at hbr
      exact hbr
    have hball_all : ∀ s ∈ Icc t₀ T, ‖xHat ν s - x s‖ ≤ 1 := by
      by_contra hnot
      push Not at hnot
      let S : Set ℝ := {t ∈ Icc t₀ T | 1 ≤ ‖xHat ν t - x t‖}
      have hS_ne : S.Nonempty := by obtain ⟨s, hs, hgt⟩ := hnot; exact ⟨s, hs, le_of_lt hgt⟩
      have hS_bdd : BddBelow S := ⟨t₀, fun _ h ↦ h.1.1⟩
      have hS_closed : IsClosed S := by
        have hS_eq : S = Icc t₀ T ∩ (fun t ↦ ‖xHat ν t - x t‖) ⁻¹' Ici 1 := by ext t; simp [S]
        rw [hS_eq]
        exact (hxHat_cont.sub hx_cont).norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have ht₁_mem : sInf S ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
      have ht₁_gt : t₀ < sInf S := by
        refine lt_of_le_of_ne ht₁_mem.1.1 fun heq ↦ ?_
        have h0 : ‖xHat ν t₀ - x t₀‖ < 1 := by rw [hxHat_init, hx_init]; exact hξ_lt_one
        rw [heq] at h0
        linarith [ht₁_mem.2]
      have hball_t₁ : ∀ s ∈ Icc t₀ (sInf S), ‖xHat ν s - x s‖ ≤ 1 := by
        intro s hs
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · have hnhd : ∀ᶠ r in 𝓝[<] sInf S, ‖xHat ν r - x r‖ ≤ 1 := by
            filter_upwards [Ioo_mem_nhdsLT ht₁_gt] with r hr
            by_contra hgt; push Not at hgt
            have hrS : r ∈ S :=
              ⟨⟨le_of_lt hr.1, le_of_lt (lt_of_lt_of_le hr.2 ht₁_mem.1.2)⟩, le_of_lt hgt⟩
            linarith [csInf_le hS_bdd hrS, hr.2]
          have hsub_ioo : Ioo t₀ (sInf S) ⊆ Icc t₀ T :=
            fun r hr ↦ ⟨le_of_lt hr.1, le_of_lt (lt_of_lt_of_le hr.2 ht₁_mem.1.2)⟩
          have hlim : Tendsto (fun r ↦ ‖xHat ν r - x r‖) (𝓝[<] sInf S)
              (𝓝 ‖xHat ν (sInf S) - x (sInf S)‖) :=
            ((hxHat_cont.sub hx_cont).norm (sInf S) ht₁_mem.1).tendsto.mono_left
              ((nhdsWithin_le_of_mem (Ioo_mem_nhdsLT ht₁_gt)).trans (nhdsWithin_mono _ hsub_ioo))
          exact le_of_tendsto hlim hnhd
        · by_contra hgt; push Not at hgt
          have hsS : s ∈ S :=
            ⟨⟨hs.1, le_of_lt (lt_of_lt_of_le hlt ht₁_mem.1.2)⟩, le_of_lt hgt⟩
          linarith [csInf_le hS_bdd hsS]
      have hcontra := hgronwall_on (sInf S) ht₁_mem.1 hball_t₁ (sInf S) ⟨le_of_lt ht₁_gt, le_rfl⟩
      have hexp_le : Real.exp (K * (sInf S - t₀)) ≤ E :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (sub_le_sub_right ht₁_mem.1.2 t₀) (le_of_lt hK))
      have hlt_one : ‖xHat ν (sInf S) - x (sInf S)‖ < 1 :=
        hcontra.trans_lt ((mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)).trans_lt hsmall)
      linarith [ht₁_mem.2]
    refine supNormOn_le t₀ T (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) fun r hr ↦ ?_
    exact (hgronwall_on T (right_mem_Icc.mpr ht₀T) hball_all r hr).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (sub_le_sub_right hr.2 t₀) (le_of_lt hK))) (norm_nonneg _))
  have h_ev : ∀ᶠ ν in atTop,
      supNormOn (fun s ↦ xHat ν s - x s) t₀ T ≤ ‖ξ ν - x₀‖ * E := by
    have hlim : Tendsto (fun ν ↦ ‖ξ ν - x₀‖ * E) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hξ).mul_const E
    filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with ν hν
    exact h_est ν hν
  refine squeeze_zero' (Eventually.of_forall fun ν ↦
    supNormOn_nonneg t₀ T ((isClosedLoopTrajectory_def sys t₀ T (ξ ν) u y (xHat ν) ▸
      hxHat ν).2.1.sub hx_cont) ht₀T) h_ev ?_
  simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hξ).mul_const E

/-- **Remark 2.1(ii) (Repaired as `[t₀, τ]`-History State Propagation over `[t₀, ∞)`):**
Literal Remark 2.1(ii) (line 117) claims local `[s, τ]`-approximate SEDP and observability
over `[t₀, ∞)`, which fails in general (`remark21ii_not_isObservableOver_Ici`). When system
(1.1) is forward complete on `[t₀, ∞)` and the approximate SEDP is solvable at `t₀`,
propagating the initial-state estimates via (2.7) produces derivative-free functionals
`X_ν(τ, y, u)` on the full history `[t₀, τ]` (`τ > s`) reconstructing `x(s)` for every
`s ≥ t₀` and almost all `τ > s` near `s` (yielding `[t₀, τ]`-history state uniqueness at `s`). -/
theorem approxSEDP_history_over_Ici_of_complete {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (hreg : IsCaratheodoryRegular sys)
    (U : InputFamily m) (hU : IsValidInputFamily U)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (happrox₀ : IsApproxSEDPSolvableOver sys U {t₀})
    (hfwd : ∀ (s : ℝ) (_hs : t₀ ≤ s) (ξ : EuclideanSpace ℝ (Fin n))
      (u : ℝ → EuclideanSpace ℝ (Fin m)) (y : ℝ → EuclideanSpace ℝ (Fin k)),
      IsBoundedMeasurableOn u t₀ s → IsBoundedMeasurableOn y t₀ s →
      ∃ z : ℝ → EuclideanSpace ℝ (Fin n), IsClosedLoopTrajectory sys t₀ s ξ u y z) :
    (∀ s ∈ Ici t₀, ∃ δ > 0, ∃ J ⊆ Ioo s (s + δ), volume (Ioo s (s + δ) \ J) = 0 ∧
      ∃ X : ℕ → ℝ → (ℝ → EuclideanSpace ℝ (Fin k)) → (ℝ → EuclideanSpace ℝ (Fin m)) →
        EuclideanSpace ℝ (Fin n),
        (∀ ν, ∀ τ' > s, ∀ y₁ y₂ u₁ u₂,
          (∀ᵐ t ∂volume.restrict (Icc t₀ τ'), y₁ t = y₂ t) →
          (∀ᵐ t ∂volume.restrict (Icc t₀ τ'), u₁ t = u₂ t) →
          X ν τ' y₁ u₁ = X ν τ' y₂ u₂) ∧
        ∀ τ ∈ J, ∀ u ∈ U t₀ τ, ∀ y ∈ outputSet sys t₀ τ u,
          ∀ x₀ x, IsOutputTrajectoryPair sys t₀ τ x₀ u y x →
            Tendsto (fun ν ↦ X ν τ y u) atTop (𝓝 (x s))) ∧
    (∀ s ∈ Ici t₀, ∃ δ > 0, ∃ J ⊆ Ioo s (s + δ), volume (Ioo s (s + δ) \ J) = 0 ∧
      ∀ τ ∈ J, ∀ u ∈ U t₀ τ, ∀ y ∈ outputSet sys t₀ τ u,
        ∀ x₀ x x₀' x',
          IsOutputTrajectoryPair sys t₀ τ x₀ u y x →
          IsOutputTrajectoryPair sys t₀ τ x₀' u y x' →
          x s = x' s) := by
  have hprop_Ici : ∀ s ∈ Ici t₀, ∃ δ > 0, ∃ J ⊆ Ioo s (s + δ), volume (Ioo s (s + δ) \ J) = 0 ∧
      ∃ X : ℕ → ℝ → (ℝ → EuclideanSpace ℝ (Fin k)) → (ℝ → EuclideanSpace ℝ (Fin m)) →
        EuclideanSpace ℝ (Fin n),
        (∀ ν, ∀ τ' > s, ∀ y₁ y₂ u₁ u₂,
          (∀ᵐ t ∂volume.restrict (Icc t₀ τ'), y₁ t = y₂ t) →
          (∀ᵐ t ∂volume.restrict (Icc t₀ τ'), u₁ t = u₂ t) →
          X ν τ' y₁ u₁ = X ν τ' y₂ u₂) ∧
        ∀ τ ∈ J, ∀ u ∈ U t₀ τ, ∀ y ∈ outputSet sys t₀ τ u,
          ∀ x₀ x, IsOutputTrajectoryPair sys t₀ τ x₀ u y x →
            Tendsto (fun ν ↦ X ν τ y u) atTop (𝓝 (x s)) := by
    obtain ⟨_, _, hspec₀⟩ := happrox₀
    obtain ⟨δ₀, hδ₀, D₀, hD₀_sub, hD₀_null, X₀, hX₀_inv, hX₀_conv⟩ := hspec₀ t₀ (mem_singleton t₀)
    intro s hs
    rcases eq_or_lt_of_le hs with rfl | hts_lt
    · refine ⟨δ₀, hδ₀, D₀, hD₀_sub, hD₀_null, X₀,
        fun ν τ' hτ' y₁ y₂ u₁ u₂ hy_ae hu_ae ↦
          (isAeInvariantFunctional_def t₀ (X₀ ν) ▸ hX₀_inv ν) τ' hτ' y₁ y₂ u₁ u₂ hy_ae hu_ae, ?_⟩
      intro τ hτ u hu y hy x₀ x hxy
      have hx₀ : x t₀ = x₀ := (isClosedLoopTrajectory_def sys t₀ τ x₀ u y x ▸ hxy.1).2.2.1
      rw [hx₀]
      exact hX₀_conv τ hτ u hu y hy x₀ x hxy
    · have hmin_pos : 0 < min δ₀ (s - t₀) := lt_min hδ₀ (sub_pos.mpr hts_lt)
      have hne_inter : (Ioo t₀ (t₀ + min δ₀ (s - t₀)) ∩ D₀).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have hsub_null : Ioo t₀ (t₀ + min δ₀ (s - t₀)) ⊆ Ioo t₀ (t₀ + δ₀) \ D₀ := by
          intro r hr
          refine ⟨⟨hr.1, by linarith [hr.2, min_le_left δ₀ (s - t₀)]⟩, fun hrD ↦ ?_⟩
          have : r ∈ Ioo t₀ (t₀ + min δ₀ (s - t₀)) ∩ D₀ := ⟨hr, hrD⟩
          rw [hempty] at this
          exact this
        have hvol_zero : volume (Ioo t₀ (t₀ + min δ₀ (s - t₀))) = 0 :=
          measure_mono_null hsub_null hD₀_null
        rw [Real.volume_Ioo] at hvol_zero
        have hpos : (0 : ℝ) < t₀ + min δ₀ (s - t₀) - t₀ := by linarith
        exact (ENNReal.ofReal_pos.mpr hpos).ne' hvol_zero
      obtain ⟨τ₂, hτ₂_ioo, hτ₂_D₀⟩ := hne_inter
      have hτ₂_gt : t₀ < τ₂ := hτ₂_ioo.1
      have hτ₂_lt_s : τ₂ < s := by linarith [hτ₂_ioo.2, min_le_right δ₀ (s - t₀)]
      refine ⟨δ₀, hδ₀, Ioo s (s + δ₀), Subset.rfl, by simp, ?_⟩
      classical
      let propTraj (y : ℝ → EuclideanSpace ℝ (Fin k)) (u : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
        IsBoundedMeasurableOn u t₀ s ∧ IsBoundedMeasurableOn y t₀ s
      let fwdMap (ν : ℕ) (y : ℝ → EuclideanSpace ℝ (Fin k))
          (u : ℝ → EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
        if h : propTraj y u then
          let ξ₀ := X₀ ν τ₂ y u
          (hfwd s hs ξ₀ u y h.1 h.2).choose s
        else 0
      let X : ℕ → ℝ → (ℝ → EuclideanSpace ℝ (Fin k)) →
          (ℝ → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n) :=
        fun ν _ y u ↦ fwdMap ν (canonicalAeRep t₀ s y) (canonicalAeRep t₀ s u)
      refine ⟨X, fun ν τ' hτ' y₁ y₂ u₁ u₂ hy_ae hu_ae ↦ ?_, fun τ hτ u hu y hy x₀ x hxy ↦ ?_⟩
      · have hsτ' : s ≤ τ' := le_of_lt hτ'
        have hsub : Icc t₀ s ⊆ Icc t₀ τ' := Icc_subset_Icc_right hsτ'
        have hy_ae' : ∀ᵐ t ∂volume.restrict (Icc t₀ s), y₁ t = y₂ t :=
          ae_restrict_of_ae_restrict_of_subset hsub hy_ae
        have hu_ae' : ∀ᵐ t ∂volume.restrict (Icc t₀ s), u₁ t = u₂ t :=
          ae_restrict_of_ae_restrict_of_subset hsub hu_ae
        dsimp only [X]
        rw [canonicalAeRep_congr hy_ae', canonicalAeRep_congr hu_ae']
      · have hsτ : s ≤ τ := le_of_lt hτ.1
        have ht₀τ : t₀ ≤ τ := hs.trans hsτ
        have hy_bm : IsBoundedMeasurableOn y t₀ τ := (mem_outputSet_iff.mp hy).1
        have hu_bm : IsBoundedMeasurableOn u t₀ τ :=
          (isValidInputFamily_def U ▸ hU).2.1 t₀ τ u ht₀ (hs.trans_lt hτ.1) hu
        let y' := canonicalAeRep t₀ s y
        let u' := canonicalAeRep t₀ s u
        have hy_ae_rep : ∀ᵐ r ∂volume.restrict (Icc t₀ s), y r = y' r :=
          (canonicalAeRep_ae_eq t₀ s y).mono fun _ h ↦ h.symm
        have hu_ae_rep : ∀ᵐ r ∂volume.restrict (Icc t₀ s), u r = u' r :=
          (canonicalAeRep_ae_eq t₀ s u).mono fun _ h ↦ h.symm
        have hy_bm_s : IsBoundedMeasurableOn y t₀ s := hy_bm.mono_Icc le_rfl hsτ
        have hu_bm_s : IsBoundedMeasurableOn u t₀ s := hu_bm.mono_Icc le_rfl hsτ
        have hprop : propTraj y' u' :=
          ⟨hu_bm_s.congr_ae hu_ae_rep, hy_bm_s.congr_ae hy_ae_rep⟩
        have hX_eq : ∀ ν, X ν τ y u =
            (hfwd s hs (X₀ ν τ₂ y' u') u' y' hprop.1 hprop.2).choose s :=
          fun ν ↦ dite_eq_left hprop
        simp only [hX_eq]
        have hτ₂_le_s : τ₂ ≤ s := le_of_lt hτ₂_lt_s
        have hτ₂_le_τ : τ₂ ≤ τ := hτ₂_le_s.trans hsτ
        have hsub_τ₂ : Icc t₀ τ₂ ⊆ Icc t₀ s := Icc_subset_Icc_right hτ₂_le_s
        have hX₀_eq : ∀ ν, X₀ ν τ₂ y' u' = X₀ ν τ₂ y u := by
          intro ν
          have hinv := hX₀_inv ν
          rw [isAeInvariantFunctional_def] at hinv
          exact hinv τ₂ hτ₂_gt y' y u' u
            (ae_restrict_of_ae_restrict_of_subset hsub_τ₂ (canonicalAeRep_ae_eq t₀ s y))
            (ae_restrict_of_ae_restrict_of_subset hsub_τ₂ (canonicalAeRep_ae_eq t₀ s u))
        have hxy_τ₂ : IsOutputTrajectoryPair sys t₀ τ₂ x₀ u y x :=
          hxy.mono_right (le_of_lt hτ₂_gt) hτ₂_le_τ
        have hy_out_τ₂ : y ∈ outputSet sys t₀ τ₂ u :=
          mem_outputSet_iff.mpr ⟨hy_bm.mono_Icc le_rfl hτ₂_le_τ, x₀, x, hxy_τ₂⟩
        have hu_in_τ₂ : u ∈ U t₀ τ₂ :=
          (isValidInputFamily_def U ▸ hU).2.2 t₀ τ₂ τ u ht₀ hτ₂_gt hτ₂_le_τ hu
        have hξ_conv : Tendsto (fun ν ↦ X₀ ν τ₂ y' u') atTop (𝓝 x₀) := by
          simp_rw [hX₀_eq]
          exact hX₀_conv τ₂ hτ₂_D₀ u hu_in_τ₂ y hy_out_τ₂ x₀ x hxy_τ₂
        let xHat : ℕ → ℝ → EuclideanSpace ℝ (Fin n) := fun ν ↦
          (hfwd s hs (X₀ ν τ₂ y' u') u' y' hprop.1 hprop.2).choose
        have hxHat_cl : ∀ ν, IsClosedLoopTrajectory sys t₀ s (X₀ ν τ₂ y' u') u' y' (xHat ν) :=
          fun ν ↦ (hfwd s hs (X₀ ν τ₂ y' u') u' y' hprop.1 hprop.2).choose_spec
        have hxy_s : IsOutputTrajectoryPair sys t₀ s x₀ u y x := hxy.mono_right hs hsτ
        have hx_cl_rep : IsClosedLoopTrajectory sys t₀ s x₀ u' y' x :=
          (isOutputTrajectoryPair_def sys t₀ s x₀ u' y' x ▸
            isOutputTrajectoryPair_congr_ae hu_ae_rep hy_ae_rep hxy_s).1
        have hsup_conv := uniform_traj_approx_of_approxSEDP sys hreg ht₀ hs
          hprop.2 hprop.1 hx_cl_rep hxHat_cl hξ_conv
        have hpt_conv : Tendsto (fun ν ↦ xHat ν s - x s) atTop (𝓝 0) := by
          refine tendsto_iff_norm_sub_tendsto_zero.mpr
            (squeeze_zero (g := fun ν ↦ supNormOn (fun r ↦ xHat ν r - x r) t₀ s)
              (fun _ ↦ norm_nonneg _) ?_ ?_)
          · intro ν
            rw [sub_zero]
            have hcont_diff : ContinuousOn (fun r ↦ xHat ν r - x r) (Icc t₀ s) :=
              (isClosedLoopTrajectory_def sys t₀ s _ _ _ (xHat ν) ▸ hxHat_cl ν).2.1.sub
                (isClosedLoopTrajectory_def sys t₀ s _ _ _ x ▸ hx_cl_rep).2.1
            exact norm_le_supNormOn hcont_diff (right_mem_Icc.mpr hs)
          · exact hsup_conv
        simpa only [sub_add_cancel, zero_add] using hpt_conv.add (tendsto_const_nhds (x := x s))
  refine ⟨hprop_Ici, fun s hs ↦ ?_⟩
  obtain ⟨δ, hδ, J, hJsub, hJnull, X, _, hX⟩ := hprop_Ici s hs
  refine ⟨δ, hδ, J, hJsub, hJnull, fun τ hτ u hu y hy x₀ x x₀' x' hxy hxy' ↦ ?_⟩
  exact unique_initialState_of_tendsto_approxSEDP
    (hX τ hτ u hu y hy x₀ x hxy) (hX τ hτ u hu y hy x₀' x' hxy')

end AlgorithmsAndMainResults

end Papers.arxiv_1803_08386
