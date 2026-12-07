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

public import Papers.arxiv_1803_08386.MainEstimation
public import Papers.arxiv_1803_08386.TriangularFundamental

import PaperLib.Analysis.Matrix.HilbertCholesky

/-!
# Observability and State Estimation for Triangular Control Systems (Proposition 3.1 & Example 3.1)

Completion of Section III of Tsinias–Kitsos (`arXiv:1803.08386v1`):

* Hypothesis **H2** (`HasNonvanishingSuperdiagH2`, equation (3.3) with right-Lebesgue-point
  nonvanishing (3.5)–(3.6)).
* Persistence of excitation **A1** (equation (2.11)) and inverse Gramian asymptotic bounds
  (equations (3.8), (3.13)) via rescaling to the $n \times n$ Hilbert matrix
  (`Matrix.hilbertMatrix` from `PaperLib.Analysis.Matrix.HilbertCholesky`).
* Contraction property **A2** (equation (2.12)) via triangular forcing estimates (3.9)–(3.14).
* `proposition_3_1`: Proposition 3.1 (solvability of the approximate SEDP and observability of
  triangular systems (3.1) under **H1** and **H2**).
* `example31System`, `example_3_1`: Example 3.1 ($\dot{x}_1 = x_2 u$, $\dot{x}_2 = x_1 - x_2^3$,
  $y = x_1$, initial state $(2, 0)$).

## Main declarations

* `HasNonvanishingSuperdiagH2`, `hasNonvanishingSuperdiagH2_def`: observability hypothesis **H2**.
* `triangular_hasPersistenceOfExcitationA1`, `triangular_hasContractionPropertyA2`: verification of
  **A1** and **A2** under **H1** and **H2**.
* `proposition_3_1`: Proposition 3.1.
* `example31System`, `example_3_1`: Example 3.1.

## Source correspondence

* `Observability_and_State_Estimation_for_a_Class_of_Nonlinear_Systems.tex` (`arXiv:1803.08386v1`):
  Section III, equations (3.3), (3.8)–(3.14), Proposition 3.1 (line 342), and Example 3.1
  (lines 421–444).

## Formalization Notes

* Hypothesis **H2** includes right-Lebesgue-point nonvanishing (3.5)–(3.6) of `a_r(·, y 0, u)` at
  `t₀` for `L_∞` inputs (see `README.md`, `## Formalization Notes`).
* `example_3_1` strengthens Example 3.1's nonzero $L_\infty$ inputs (line 425) to right-continuous
  nonzero inputs `hU_rc` (consistent with repaired **H2**) and takes closed-loop trajectory
  existence `hxHat` on `[0, T]` as a hypothesis rather than proving global forward completeness
  (`example_3_1_nonvacuous` in `Nonvacuity.lean` witnesses concrete existence on `[0, 1]`).
-/

public section

open Filter Function MeasureTheory Set
open scoped Interval Matrix Topology

namespace Papers.arxiv_1803_08386

attribute [local instance] Matrix.instL2OpNormedAddCommGroup Matrix.instL2OpNormedRing
  Matrix.instL2OpNormedSpace Matrix.instL2OpNormedAlgebra

/-! ### Hypothesis H2 (eqs. 3.3, 3.5–3.6) -/

section HypothesisH2

/-- **Hypothesis H2 (Nonvanishing Superdiagonal Coefficients and Right Lebesgue Points,
equations (3.3), (3.5)–(3.6)):**
`I ⊆ [0, ∞)` is measurable with nonempty interior, and for every `t₀ ∈ I`, all `τ > t₀`
sufficiently close to `t₀`, every admissible input `u ∈ U_{[t₀, τ]}`, and every output
`y ∈ Y_{[t₀, τ], u}`, the superdiagonal coefficients `a_r(t₀, y(t₀) 0, u(t₀))` (`r > 0`) are
nonzero and each `s ↦ a_r(s, y(s) 0, u(s))` has `t₀` as a right Lebesgue point with nonzero
limit `a₀(r)`. -/
@[expose] def HasNonvanishingSuperdiagH2 {n m : ℕ}
    (sys : TriangularControlSystem n m) (U : InputFamily m) (I : Set ℝ) : Prop :=
  MeasurableSet I ∧ (interior I).Nonempty ∧ ∃ _hI0 : I ⊆ Ici 0,
    ∀ t₀ (_ht₀ : t₀ ∈ I), ∃ δ > 0, ∀ τ (_hτ : τ ∈ Ioo t₀ (t₀ + δ)),
      ∀ u ∈ U t₀ τ, ∀ y ∈ outputSet sys.toNonlinearControlSystem t₀ τ u,
        (∀ r : Fin n, 0 < r.1 → sys.a r t₀ (y t₀ 0) (u t₀) ≠ 0) ∧
        ∃ a₀ : Fin n → ℝ,
          (∀ r : Fin n, 0 < r.1 → a₀ r ≠ 0) ∧
          (∀ r : Fin n, 0 < r.1 →
            IsRightLebesguePointAt (fun s ↦ sys.a r s (y s 0) (u s)) t₀ (a₀ r))

/-- Definitional unfolding equation for `HasNonvanishingSuperdiagH2`. -/
theorem hasNonvanishingSuperdiagH2_def {n m : ℕ}
    (sys : TriangularControlSystem n m) (U : InputFamily m) (I : Set ℝ) :
    HasNonvanishingSuperdiagH2 sys U I =
      (MeasurableSet I ∧ (interior I).Nonempty ∧ ∃ _hI0 : I ⊆ Ici 0,
        ∀ t₀ (_ht₀ : t₀ ∈ I), ∃ δ > 0, ∀ τ (_hτ : τ ∈ Ioo t₀ (t₀ + δ)),
          ∀ u ∈ U t₀ τ, ∀ y ∈ outputSet sys.toNonlinearControlSystem t₀ τ u,
            (∀ r : Fin n, 0 < r.1 → sys.a r t₀ (y t₀ 0) (u t₀) ≠ 0) ∧
            ∃ a₀ : Fin n → ℝ,
              (∀ r : Fin n, 0 < r.1 → a₀ r ≠ 0) ∧
              (∀ r : Fin n, 0 < r.1 →
                IsRightLebesguePointAt (fun s ↦ sys.a r s (y s 0) (u s)) t₀ (a₀ r))) := rfl

end HypothesisH2

/-! ### Gramian Positivity (A1) and Inverse Gramian Asymptotics (eqs. 3.8, 3.13) -/

section GramianInverseBound

private lemma toEuclideanLin_apply_eq_sum {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (v : EuclideanSpace ℝ (Fin q)) (i : Fin p) :
    Matrix.toEuclideanLin A v i = ∑ j : Fin q, A i j * v j := by
  simp [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_apply, Matrix.mulVec,
    dotProduct, EuclideanSpace.basisFun_apply, Pi.single_apply]

private lemma triangularGramianIntegrand_apply {n m : ℕ} (hn : 0 < n)
    (sys : TriangularControlSystem n m) (Φ : Matrix (Fin n) (Fin n) ℝ)
    (s : ℝ) (u : EuclideanSpace ℝ (Fin m)) (i j : Fin n) :
    ((Φᵀ * (sys.toNonlinearControlSystem.C s u)ᵀ *
        sys.toNonlinearControlSystem.C s u * Φ) i j) =
      Φ ⟨0, hn⟩ i * Φ ⟨0, hn⟩ j := by
  let i₀ : Fin n := ⟨0, hn⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply,
    TriangularControlSystem.toNonlinearControlSystem_C_apply, Fin.sum_univ_one]
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single i₀]
    · simp [i₀]
    · intro k _ hne
      have hk : k.1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
      simp [hk]
    · intro hm; exact absurd (Finset.mem_univ i₀) hm
  · intro k _ hne
    have hk : k.1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
    simp [hk]
  · intro hm; exact absurd (Finset.mem_univ i₀) hm

private lemma posDef_dotProduct_mulVec_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) {v : Fin n → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ (M *ᵥ v) := by
  simpa [star_trivial] using hM.dotProduct_mulVec_pos hv

private lemma integrableOn_triangularGramianIntegrand {n m : ℕ} (hn : 0 < n)
    (sys : TriangularControlSystem n m) (hH1 : HasTriangularRegularityH1 sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ ≤ τ)
    {y : ℝ → EuclideanSpace ℝ (Fin 1)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IsBoundedMeasurableOn y t₀ τ) (hu : IsBoundedMeasurableOn u t₀ τ) :
    IntegrableOn
      (fun s ↦
        (sysFundamentalMatrix sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
            ht₀ ht₀τ hy hu s t₀)ᵀ *
          (sys.toNonlinearControlSystem.C s (u s))ᵀ *
          sys.toNonlinearControlSystem.C s (u s) *
          sysFundamentalMatrix sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
            ht₀ ht₀τ hy hu s t₀)
      (Icc t₀ τ) := by
  let Φ := sysFundamentalMatrix sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
    ht₀ ht₀τ hy hu
  have hΦ_cont : ContinuousOn (fun s ↦ Φ s t₀) (Icc t₀ τ) :=
    continuousOn_sysFundamentalMatrix sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
      ht₀ ht₀τ hy hu (left_mem_Icc.mpr ht₀τ)
  let i₀ : Fin n := ⟨0, hn⟩
  have hG_cont : ContinuousOn
      (fun s ↦ (Φ s t₀)ᵀ * (sys.toNonlinearControlSystem.C s (u s))ᵀ *
        sys.toNonlinearControlSystem.C s (u s) * Φ s t₀)
      (Icc t₀ τ) := by
    refine continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ ?_
    refine ContinuousOn.congr ?_ (fun s _ ↦
      triangularGramianIntegrand_apply hn sys (Φ s t₀) s (u s) i j)
    exact (continuousOn_pi.mp (continuousOn_pi.mp hΦ_cont i₀) i).mul
      (continuousOn_pi.mp (continuousOn_pi.mp hΦ_cont i₀) j)
  exact hG_cont.integrableOn_Icc

private lemma gramianPsi_entry_eq {n m : ℕ} (hn : 0 < n)
    (sys : TriangularControlSystem n m) (hH1 : HasTriangularRegularityH1 sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ ≤ τ)
    {y : ℝ → EuclideanSpace ℝ (Fin 1)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IsBoundedMeasurableOn y t₀ τ) (hu : IsBoundedMeasurableOn u t₀ τ)
    {t : ℝ} (ht : t ∈ Icc t₀ τ) (i j : Fin n) :
    gramianPsi sys.toNonlinearControlSystem hH1.isCaratheodoryRegular ht₀ ht₀τ hy hu t i j =
      ∫ s in t₀..t,
        sysFundamentalMatrix sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
            ht₀ ht₀τ hy hu s t₀ ⟨0, hn⟩ i *
          sysFundamentalMatrix sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
            ht₀ ht₀τ hy hu s t₀ ⟨0, hn⟩ j := by
  let Φ := sysFundamentalMatrix sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
    ht₀ ht₀τ hy hu
  let G : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦
    (Φ s t₀)ᵀ * (sys.toNonlinearControlSystem.C s (u s))ᵀ *
      sys.toNonlinearControlSystem.C s (u s) * Φ s t₀
  have hG_ii : IntervalIntegrable G volume t₀ t :=
    intervalIntegrable_of_integrableOn_sub
      (integrableOn_triangularGramianIntegrand hn sys hH1 ht₀ ht₀τ hy hu) ht
  let evalIJ : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun M ↦ M i j
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      cont := (continuous_apply j).comp (continuous_apply i) }
  rw [gramianPsi_def]
  change evalIJ (∫ s in t₀..t, G s) = ∫ s in t₀..t, Φ s t₀ ⟨0, hn⟩ i * Φ s t₀ ⟨0, hn⟩ j
  rw [← evalIJ.intervalIntegral_comp_comm hG_ii]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  exact triangularGramianIntegrand_apply hn sys (Φ s t₀) s (u s) i j

private lemma rescaledGramian_tendsto_hilbertMatrix {n m : ℕ} (hn : 0 < n)
    (sys : TriangularControlSystem n m) (hH1 : HasTriangularRegularityH1 sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ < τ)
    {y : ℝ → EuclideanSpace ℝ (Fin 1)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IsBoundedMeasurableOn y t₀ τ) (hu : IsBoundedMeasurableOn u t₀ τ)
    {a₀ : Fin n → ℝ} (ha₀ : ∀ r : Fin n, 0 < r.1 → a₀ r ≠ 0)
    (hLeb : ∀ r : Fin n, 0 < r.1 →
      IsRightLebesguePointAt (fun s ↦ sys.a r s (y s 0) (u s)) t₀ (a₀ r))
    (i j : Fin n) :
    let hreg := hH1.isCaratheodoryRegular
    let i₀ : Fin n := ⟨0, hn⟩
    let E₁ : Fin n → ℝ := fun k ↦ triangularCoeffLimit a₀ i₀ k
    let M : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦
      Matrix.of fun r c ↦
        ((t - t₀) ^ (r.1 + c.1 + 1))⁻¹ *
          (gramianPsi sys.toNonlinearControlSystem hreg ht₀ (le_of_lt ht₀τ) hy hu t r c) /
          (E₁ r * E₁ c)
    Tendsto (fun t ↦ M t i j) (𝓝[>] t₀) (𝓝 (Matrix.hilbertMatrix ℝ n i j)) := by
  dsimp only
  let Φ := sysFundamentalMatrix sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
    ht₀ (le_of_lt ht₀τ) hy hu
  let i₀ : Fin n := ⟨0, hn⟩
  let E₁ : Fin n → ℝ := fun k ↦ triangularCoeffLimit a₀ i₀ k
  let ε₁ : Fin n → ℝ → ℝ := fun k s ↦ Φ s t₀ i₀ k / (s - t₀) ^ k.1
  have hE_ne : ∀ k : Fin n, E₁ k ≠ 0 := fun k ↦ triangularCoeffLimit_ne_zero ha₀ (Nat.zero_le k.1)
  have hasymp : ∀ k : Fin n,
      (∀ s : ℝ, t₀ < s → Φ s t₀ i₀ k = ε₁ k s * (s - t₀) ^ k.1) ∧
      Tendsto (ε₁ k) (𝓝[>] t₀) (𝓝 (E₁ k)) := by
    intro k
    have h := triangular_fundamentalMatrix_row0_asymptotic hn sys hH1 ht₀ ht₀τ hy hu ha₀ hLeb k
    exact ⟨h.1, h.2.1⟩
  let d : ℕ := i.1 + j.1
  have hprod_tend : Tendsto (fun s ↦ |ε₁ i s * ε₁ j s - E₁ i * E₁ j|) (𝓝[>] t₀) (𝓝 0) := by
    have h1 := ((hasymp i).2.mul (hasymp j).2).sub_const (E₁ i * E₁ j)
    rw [sub_self] at h1
    simpa using h1.abs
  have hΦ_cont : ContinuousOn (fun s ↦ Φ s t₀) (Icc t₀ τ) :=
    continuousOn_sysFundamentalMatrix sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
      ht₀ (le_of_lt ht₀τ) hy hu (left_mem_Icc.mpr (le_of_lt ht₀τ))
  have hε_cont : ∀ k : Fin n, ContinuousOn (ε₁ k) (Ioc t₀ τ) := fun k ↦
    ((continuousOn_pi.mp (continuousOn_pi.mp hΦ_cont i₀) k).mono Ioc_subset_Icc_self).div
      ((continuous_id.sub continuous_const).pow k.1).continuousOn
      fun s hs ↦ pow_ne_zero k.1 (ne_of_gt (sub_pos.mpr hs.1))
  have hprod_meas : ∀ᶠ t in 𝓝[>] t₀,
      AEStronglyMeasurable (fun s ↦ |ε₁ i s * ε₁ j s - E₁ i * E₁ j|)
        (volume.restrict (Ioc t₀ t)) := by
    filter_upwards [Ioo_mem_nhdsGT ht₀τ] with t ht
    exact ((((hε_cont i).mul (hε_cont j)).sub continuousOn_const).abs.mono
      (Ioc_subset_Ioc_right (le_of_lt ht.2))).aestronglyMeasurable measurableSet_Ioc
  have havg_tend : Tendsto
      (fun t ↦ |E₁ i * E₁ j|⁻¹ * ((t - t₀)⁻¹ * ∫ s in t₀..t, |ε₁ i s * ε₁ j s - E₁ i * E₁ j|))
      (𝓝[>] t₀) (𝓝 0) := by
    simpa using
      (tendsto_right_average_of_tendsto_nhdsGT (fun _ ↦ abs_nonneg _) hprod_tend
        hprod_meas).const_mul (|E₁ i * E₁ j|⁻¹)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ havg_tend)
  obtain ⟨B, hB, hB_ae⟩ := hH1.exists_bound_superdiag ht₀ (le_of_lt ht₀τ) hy hu
  have hε_bound : ∀ k : Fin n,
      (∀ t ∈ Icc t₀ τ, IntervalIntegrable (fun s ↦ ε₁ k s) volume t₀ t) ∧
      ContinuousOn (ε₁ k) (Ioc t₀ τ) := by
    intro k
    have hcont_k : ContinuousOn (ε₁ k) (Ioc t₀ τ) := hε_cont k
    refine ⟨fun t ht ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr ?_, hcont_k⟩
    let Ck : ℝ := B ^ k.1 / (k.1.factorial : ℝ)
    refine (integrableOn_const (C := Ck) (hs := measure_Ioc_lt_top.ne)).mono'
      ((hcont_k.mono (Ioc_subset_Ioc_right ht.2)).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs_pos : 0 < s - t₀ := sub_pos.mpr hs.1
    have hs_t₀τ : s ∈ Icc t₀ τ := ⟨le_of_lt hs.1, hs.2.trans ht.2⟩
    have hfac := abs_triangular_fundamentalMatrix_le sys hH1 ht₀ (le_of_lt ht₀τ) hy hu
      (le_of_lt hB) hB_ae hs_t₀τ (left_mem_Icc.mpr (le_of_lt ht₀τ))
      (i := i₀) (j := k) (Nat.zero_le k.1)
    rw [Nat.sub_zero, abs_of_pos hs_pos, mul_pow] at hfac
    rw [Real.norm_eq_abs]
    dsimp only [ε₁, Φ, Ck]
    rw [abs_div, abs_of_pos (pow_pos hs_pos k.1), div_le_iff₀ (pow_pos hs_pos k.1)]
    calc |sysFundamentalMatrix sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
            ht₀ (le_of_lt ht₀τ) hy hu s t₀ i₀ k|
      _ ≤ B ^ k.1 * (s - t₀) ^ k.1 / (k.1.factorial : ℝ) := hfac
      _ = B ^ k.1 / (k.1.factorial : ℝ) * (s - t₀) ^ k.1 := by ring
  filter_upwards [Ioo_mem_nhdsGT ht₀τ] with t ht
  have ht_mem : t ∈ Icc t₀ τ := Ioo_subset_Icc_self ht
  have hpos : 0 < t - t₀ := sub_pos.mpr ht.1
  have hpow_pos : 0 < (t - t₀) ^ (d + 1) := pow_pos hpos (d + 1)
  have hEij_ne : E₁ i * E₁ j ≠ 0 := mul_ne_zero (hE_ne i) (hE_ne j)
  have hPsi_ij :
      gramianPsi sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
          ht₀ (le_of_lt ht₀τ) hy hu t i j =
        ∫ s in t₀..t, (ε₁ i s * ε₁ j s) * (s - t₀) ^ d := by
    rw [gramianPsi_entry_eq hn sys hH1 ht₀ (le_of_lt ht₀τ) hy hu ht_mem i j]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ s : ℝ, s ≠ t₀ := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with s hs_ne hs_mem
    rw [uIoc_of_le (le_of_lt ht.1)] at hs_mem
    change Φ s t₀ i₀ i * Φ s t₀ i₀ j = (ε₁ i s * ε₁ j s) * (s - t₀) ^ d
    rw [(hasymp i).1 s hs_mem.1, (hasymp j).1 s hs_mem.1]
    dsimp only [d]; rw [pow_add]; ring
  have hHilb_eq : Matrix.hilbertMatrix ℝ n i j =
      ((t - t₀) ^ (d + 1))⁻¹ *
        (∫ s in t₀..t, (E₁ i * E₁ j) * (s - t₀) ^ d) / (E₁ i * E₁ j) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral_sub_left_pow t₀ t d,
      Matrix.hilbertMatrix_apply, inv_eq_one_div]
    have hd_cast : ((d + 1 : ℕ) : ℝ) = (i.1 : ℝ) + (j.1 : ℝ) + 1 := by
      dsimp only [d]; push_cast; ring
    rw [hd_cast]
    have h1 : (i.1 : ℝ) + (j.1 : ℝ) + 1 ≠ 0 := by positivity
    field_simp [ne_of_gt hpow_pos, hEij_ne, h1]
    exact (div_self hEij_ne).symm
  have hint_prod : IntervalIntegrable (fun s ↦ ε₁ i s * ε₁ j s) volume t₀ t := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt ht.1)).mpr ?_
    have hCi : IntegrableOn (ε₁ i) (Ioc t₀ t) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt ht.1)).mp ((hε_bound i).1 t ht_mem)
    let Cj : ℝ := B ^ j.1 / (j.1.factorial : ℝ)
    have hj_bound : ∀ᵐ s ∂volume.restrict (Ioc t₀ t), ‖ε₁ j s‖ ≤ Cj := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs_pos : 0 < s - t₀ := sub_pos.mpr hs.1
      have hs_t₀τ : s ∈ Icc t₀ τ := ⟨le_of_lt hs.1, hs.2.trans ht_mem.2⟩
      have hfac := abs_triangular_fundamentalMatrix_le sys hH1 ht₀ (le_of_lt ht₀τ) hy hu
        (le_of_lt hB) hB_ae hs_t₀τ (left_mem_Icc.mpr (le_of_lt ht₀τ))
        (i := i₀) (j := j) (Nat.zero_le j.1)
      rw [Nat.sub_zero, abs_of_pos hs_pos, mul_pow] at hfac
      rw [Real.norm_eq_abs]
      dsimp only [ε₁, Φ, Cj]
      rw [abs_div, abs_of_pos (pow_pos hs_pos j.1), div_le_iff₀ (pow_pos hs_pos j.1)]
      exact hfac.trans_eq (by ring)
    have hCj_meas : AEStronglyMeasurable (ε₁ j) (volume.restrict (Ioc t₀ t)) :=
      ((hε_bound j).2.mono (Ioc_subset_Ioc_right ht_mem.2)).aestronglyMeasurable measurableSet_Ioc
    have h_mul := hCi.norm.mul_const Cj
    refine h_mul.mono' (hCi.1.mul hCj_meas) ?_
    filter_upwards [hj_bound] with s hsj
    rw [Real.norm_eq_abs, abs_mul]
    rw [Real.norm_eq_abs] at hsj
    exact mul_le_mul_of_nonneg_left hsj (abs_nonneg _)
  have hint_pow_cont : ContinuousOn (fun s ↦ (s - t₀) ^ d) [[t₀, t]] :=
    ((continuous_id.sub continuous_const).pow d).continuousOn
  have hint_eps : IntervalIntegrable (fun s ↦ (ε₁ i s * ε₁ j s) * (s - t₀) ^ d) volume t₀ t :=
    hint_prod.mul_continuousOn hint_pow_cont
  have hint_const : IntervalIntegrable (fun s ↦ (E₁ i * E₁ j) * (s - t₀) ^ d) volume t₀ t :=
    (continuous_const.mul ((continuous_id.sub continuous_const).pow d)).intervalIntegrable t₀ t
  have hint_abs : IntervalIntegrable (fun s ↦ |ε₁ i s * ε₁ j s - E₁ i * E₁ j|) volume t₀ t :=
    (hint_prod.sub intervalIntegrable_const).norm
  simp only [Matrix.of_apply]
  change ‖((t - t₀) ^ (d + 1))⁻¹ *
      gramianPsi sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
        ht₀ (le_of_lt ht₀τ) hy hu t i j /
      (E₁ i * E₁ j) - Matrix.hilbertMatrix ℝ n i j‖ ≤
    |E₁ i * E₁ j|⁻¹ * ((t - t₀)⁻¹ * ∫ s in t₀..t, |ε₁ i s * ε₁ j s - E₁ i * E₁ j|)
  rw [hHilb_eq, hPsi_ij, ← sub_div, ← mul_sub,
    ← intervalIntegral.integral_sub hint_eps hint_const]
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (inv_pos.mpr hpow_pos), div_eq_inv_mul]
  calc |E₁ i * E₁ j|⁻¹ *
        (((t - t₀) ^ (d + 1))⁻¹ *
          |∫ s in t₀..t, (ε₁ i s * ε₁ j s * (s - t₀) ^ d - E₁ i * E₁ j * (s - t₀) ^ d)|)
    _ ≤ |E₁ i * E₁ j|⁻¹ * ((t - t₀)⁻¹ * ∫ s in t₀..t, |ε₁ i s * ε₁ j s - E₁ i * E₁ j|) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (abs_nonneg (E₁ i * E₁ j)))
        have hint_le : |∫ s in t₀..t, ((ε₁ i s * ε₁ j s) * (s - t₀) ^ d -
            (E₁ i * E₁ j) * (s - t₀) ^ d)| ≤
            ∫ s in t₀..t, |ε₁ i s * ε₁ j s - E₁ i * E₁ j| * (t - t₀) ^ d := by
          rw [← Real.norm_eq_abs]
          refine intervalIntegral.norm_integral_le_of_norm_le (le_of_lt ht.1) ?_
            (hint_abs.mul_const _)
          filter_upwards with s hs
          have hs_pos : 0 < s - t₀ := sub_pos.mpr hs.1
          have hpow_le : (s - t₀) ^ d ≤ (t - t₀) ^ d :=
            pow_le_pow_left₀ (le_of_lt hs_pos) (sub_le_sub_right hs.2 t₀) d
          rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_pos (pow_pos hs_pos d)]
          exact mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
        rw [intervalIntegral.integral_mul_const] at hint_le
        calc ((t - t₀) ^ (d + 1))⁻¹ *
              |∫ s in t₀..t, ((ε₁ i s * ε₁ j s) * (s - t₀) ^ d - (E₁ i * E₁ j) * (s - t₀) ^ d)|
          _ ≤ ((t - t₀) ^ (d + 1))⁻¹ *
                ((∫ s in t₀..t, |ε₁ i s * ε₁ j s - E₁ i * E₁ j|) * (t - t₀) ^ d) :=
              mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (le_of_lt hpow_pos))
          _ = (t - t₀)⁻¹ * ∫ s in t₀..t, |ε₁ i s * ε₁ j s - E₁ i * E₁ j| := by
              rw [pow_succ']; field_simp [ne_of_gt hpos]

private lemma hilbertMatrix_quadForm_lower_bound {n : ℕ} (hn : 0 < n) :
    ∃ μ > 0, ∀ w : EuclideanSpace ℝ (Fin n),
      2 * μ * ‖w‖ ^ 2 ≤ w.ofLp ⬝ᵥ (Matrix.hilbertMatrix ℝ n *ᵥ w.ofLp) := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1
  have hS_ne : S.Nonempty := ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp [S]⟩
  let q : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun w ↦ w.ofLp ⬝ᵥ (Matrix.hilbertMatrix ℝ n *ᵥ w.ofLp)
  have hq_cont : Continuous q := by
    change Continuous fun w : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin n, w.ofLp i * ∑ j : Fin n, Matrix.hilbertMatrix ℝ n i j * w.ofLp j
    fun_prop
  obtain ⟨w₀, hw₀S, hw₀_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn
      hS_ne hq_cont.continuousOn
  have hw₀_norm : ‖w₀‖ = 1 := by simpa [S] using hw₀S
  have hw₀_ne : w₀.ofLp ≠ 0 := by
    intro h0
    have hzero : w₀ = 0 := WithLp.ofLp_injective 2 h0
    rw [hzero, norm_zero] at hw₀_norm
    norm_num at hw₀_norm
  have hq_pos : 0 < q w₀ :=
    posDef_dotProduct_mulVec_pos (Matrix.posDef_hilbertMatrix n) hw₀_ne
  refine ⟨q w₀ / 2, half_pos hq_pos, fun w ↦ ?_⟩
  by_cases hw : w = 0
  · subst hw; simp [q]
  · have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    let u : EuclideanSpace ℝ (Fin n) := (‖w‖⁻¹) • w
    have huS : u ∈ S := by
      simp only [S, Metric.mem_sphere, dist_zero_right, u, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hw))]
      exact inv_mul_cancel₀ hwn
    have hmin_u : q w₀ ≤ q u := hw₀_min huS
    have hqu_eq : q u = (‖w‖⁻¹) ^ 2 * q w := by
      simp only [q, u, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hqu_eq] at hmin_u
    have hmul : q w₀ * ‖w‖ ^ 2 ≤ q w := by
      have h1 := mul_le_mul_of_nonneg_right hmin_u (sq_nonneg ‖w‖)
      have hcancel : (‖w‖⁻¹) ^ 2 * q w * ‖w‖ ^ 2 = q w := by field_simp [hwn]
      rwa [hcancel] at h1
    linarith

private lemma triangular_gramianPsi_posDef_and_inv_bound {n m : ℕ} (hn : 0 < n)
    (sys : TriangularControlSystem n m) (hH1 : HasTriangularRegularityH1 sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ < τ)
    {y : ℝ → EuclideanSpace ℝ (Fin 1)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IsBoundedMeasurableOn y t₀ τ) (hu : IsBoundedMeasurableOn u t₀ τ)
    {a₀ : Fin n → ℝ} (ha₀ : ∀ r : Fin n, 0 < r.1 → a₀ r ≠ 0)
    (hLeb : ∀ r : Fin n, 0 < r.1 →
      IsRightLebesguePointAt (fun s ↦ sys.a r s (y s 0) (u s)) t₀ (a₀ r)) :
    let hreg := hH1.isCaratheodoryRegular
    ∃ δ > 0, ∃ C_Ψ > 0, ∀ t ∈ Ioc t₀ τ, t - t₀ < δ →
      (gramianPsi sys.toNonlinearControlSystem hreg ht₀ (le_of_lt ht₀τ) hy hu t).PosDef ∧
      ∀ i j : Fin n,
        |(gramianPsi sys.toNonlinearControlSystem hreg ht₀ (le_of_lt ht₀τ) hy hu t)⁻¹ i j| ≤
          C_Ψ * (t - t₀) ^ (-(i.1 + j.1 + 1 : ℤ)) := by
  dsimp only
  let Ψ := gramianPsi sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
    ht₀ (le_of_lt ht₀τ) hy hu
  let i₀ : Fin n := ⟨0, hn⟩
  let E₁ : Fin n → ℝ := fun k ↦ triangularCoeffLimit a₀ i₀ k
  have hE_ne : ∀ k : Fin n, E₁ k ≠ 0 := fun k ↦ triangularCoeffLimit_ne_zero ha₀ (Nat.zero_le k.1)
  let H : Matrix (Fin n) (Fin n) ℝ := Matrix.hilbertMatrix ℝ n
  obtain ⟨μ, hμ, hHilb_lb⟩ := hilbertMatrix_quadForm_lower_bound hn
  let M : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦
    Matrix.of fun r c ↦
      ((t - t₀) ^ (r.1 + c.1 + 1))⁻¹ * (Ψ t r c) / (E₁ r * E₁ c)
  have hM_tend : ∀ i j : Fin n,
      Tendsto (fun t ↦ M t i j) (𝓝[>] t₀) (𝓝 (H i j)) :=
    fun i j ↦ rescaledGramian_tendsto_hilbertMatrix hn sys hH1 ht₀ ht₀τ hy hu ha₀ hLeb i j
  let tol : ℝ := μ / ((n : ℝ) ^ 2)
  have htol : 0 < tol := by positivity
  have hev_all : ∀ᶠ t in 𝓝[>] t₀, ∀ i j : Fin n, |M t i j - H i j| < tol := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    exact Metric.tendsto_nhds.mp (hM_tend i j) tol htol
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_all
  obtain ⟨δ, hδ, hball⟩ := hev_all
  let maxInvE : ℝ :=
    Finset.univ.sup' ⟨(i₀, i₀), Finset.mem_univ _⟩ fun p : Fin n × Fin n ↦ |E₁ p.1 * E₁ p.2|⁻¹
  have hmaxInvE_pos : 0 < maxInvE := by
    have h0 : 0 < |E₁ i₀ * E₁ i₀|⁻¹ :=
      inv_pos.mpr (abs_pos.mpr (mul_ne_zero (hE_ne i₀) (hE_ne i₀)))
    exact lt_of_lt_of_le h0 (Finset.le_sup'
      (fun p : Fin n × Fin n ↦ |E₁ p.1 * E₁ p.2|⁻¹) (Finset.mem_univ (i₀, i₀)))
  refine ⟨δ, hδ, maxInvE * μ⁻¹, by positivity, fun t ht htd ↦ ?_⟩
  have ht_pos : 0 < t - t₀ := sub_pos.mpr ht.1
  have ht_mem : t ∈ Icc t₀ τ := Ioc_subset_Icc_self ht
  have hdist : dist t t₀ < δ := by
    rw [Real.dist_eq, abs_of_pos ht_pos]
    exact htd
  have hM_close : ∀ i j : Fin n, |M t i j - H i j| ≤ tol :=
    fun i j ↦ le_of_lt (hball hdist ht.1 i j)
  have hPsi_symm : (Ψ t).IsHermitian :=
    (gramianPsi_posSemidef sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
      ht₀ (le_of_lt ht₀τ) hy hu ht_mem).isHermitian
  have hM_symm : (M t).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, M, Matrix.of_apply]
    have hPsi_ji : Ψ t j i = Ψ t i j := by
      have h := congrFun (congrFun hPsi_symm i) j
      simpa using h
    rw [hPsi_ji, Nat.add_comm j.1 i.1, mul_comm (E₁ j) (E₁ i)]
  have hM_coercive : ∀ w : EuclideanSpace ℝ (Fin n),
      μ * ‖w‖ ^ 2 ≤ w.ofLp ⬝ᵥ (M t *ᵥ w.ofLp) := by
    intro w
    have hdiff_le : |w.ofLp ⬝ᵥ ((M t - H) *ᵥ w.ofLp)| ≤ μ * ‖w‖ ^ 2 := by
      have hsum_eq : w.ofLp ⬝ᵥ ((M t - H) *ᵥ w.ofLp) =
          ∑ i : Fin n, ∑ j : Fin n,
            w.ofLp i * (M t i j - H i j) * w.ofLp j := by
        simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hsum_eq]
      calc |∑ i : Fin n, ∑ j : Fin n, w.ofLp i * (M t i j - H i j) * w.ofLp j|
        _ ≤ ∑ i : Fin n,
              |∑ j : Fin n, w.ofLp i * (M t i j - H i j) * w.ofLp j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, ‖w‖ * tol * ‖w‖ := by
            refine Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_mul]
            exact mul_le_mul (mul_le_mul (PiLp.norm_apply_le w i) (hM_close i j)
              (abs_nonneg _) (norm_nonneg w)) (PiLp.norm_apply_le w j) (abs_nonneg _)
              (mul_nonneg (norm_nonneg w) (le_of_lt htol))
        _ = (n : ℝ) ^ 2 * tol * ‖w‖ ^ 2 := by simp [sq]; ring
        _ = μ * ‖w‖ ^ 2 := by
            have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
            dsimp only [tol]
            field_simp [hn_ne]
    have hsplit : w.ofLp ⬝ᵥ (M t *ᵥ w.ofLp) =
        w.ofLp ⬝ᵥ (H *ᵥ w.ofLp) +
        w.ofLp ⬝ᵥ ((M t - H) *ᵥ w.ofLp) := by
      rw [Matrix.sub_mulVec, dotProduct_sub]
      ring
    have habs_lb := neg_abs_le (w.ofLp ⬝ᵥ ((M t - H) *ᵥ w.ofLp))
    have hH_lb := hHilb_lb w
    linarith
  have hM_posDef : (M t).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hM_symm fun v hv ↦ ?_
    rw [star_trivial]
    let w : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm v
    have hw_ne : w ≠ 0 := fun h ↦ hv (congrArg (WithLp.equiv 2 (Fin n → ℝ)) h)
    have hw_pos : 0 < μ * ‖w‖ ^ 2 := mul_pos hμ (sq_pos_of_pos (norm_pos_iff.mpr hw_ne))
    exact lt_of_lt_of_le hw_pos (hM_coercive w)
  have hPsi_posDef : (Ψ t).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hPsi_symm fun v hv ↦ ?_
    rw [star_trivial]
    let uVec : Fin n → ℝ := fun k ↦ (E₁ k * (t - t₀) ^ k.1) * v k
    have hu_ne : uVec ≠ 0 := by
      intro h0
      apply hv
      ext k
      have hk0 : uVec k = 0 := congrFun h0 k
      have hfac_ne : E₁ k * (t - t₀) ^ k.1 ≠ 0 :=
        mul_ne_zero (hE_ne k) (pow_ne_zero k.1 (ne_of_gt ht_pos))
      exact (mul_eq_zero.mp hk0).resolve_left hfac_ne
    have hquad_eq : v ⬝ᵥ (Ψ t *ᵥ v) = (t - t₀) * (uVec ⬝ᵥ (M t *ᵥ uVec)) := by
      simp only [dotProduct, Matrix.mulVec, M, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hpow_eq : (t - t₀) ^ (i.1 + j.1 + 1) =
          (t - t₀) * (t - t₀) ^ i.1 * (t - t₀) ^ j.1 := by
        rw [pow_succ', pow_add]; ring
      have hEij_ne : E₁ i * E₁ j ≠ 0 := mul_ne_zero (hE_ne i) (hE_ne j)
      have hpow_ne : (t - t₀) ^ (i.1 + j.1 + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt ht_pos)
      dsimp only [uVec]
      rw [hpow_eq]
      field_simp [hpow_ne]
      rw [eq_div_iff hEij_ne]
      ring
    rw [hquad_eq]
    exact mul_pos ht_pos (posDef_dotProduct_mulVec_pos hM_posDef hu_ne)
  refine ⟨hPsi_posDef, fun i j ↦ ?_⟩
  have hM_det_unit : IsUnit (M t).det := hM_posDef.det_pos.ne'.isUnit
  have hMinv_entry : ∀ r c : Fin n, |(M t)⁻¹ r c| ≤ μ⁻¹ := by
    intro r c
    let ec : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single c 1
    let w : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin (M t)⁻¹ ec
    have hMw : Matrix.toEuclideanLin (M t) w = ec := by
      dsimp only [w]
      rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv (M t) hM_det_unit]
      ext k
      rw [toEuclideanLin_apply_eq_sum]
      simp [Matrix.one_apply]
    have hinner : w.ofLp ⬝ᵥ (M t *ᵥ w.ofLp) =
        inner ℝ w (Matrix.toEuclideanLin (M t) w) := by
      rw [PiLp.inner_apply]
      simp_rw [Real.inner_apply, toEuclideanLin_apply_eq_sum]
      simp only [dotProduct, Matrix.mulVec]
    have hle_norm : μ * ‖w‖ ^ 2 ≤ ‖w‖ * ‖ec‖ := by
      calc μ * ‖w‖ ^ 2
        _ ≤ w.ofLp ⬝ᵥ (M t *ᵥ w.ofLp) := hM_coercive w
        _ = inner ℝ w (Matrix.toEuclideanLin (M t) w) := hinner
        _ ≤ ‖w‖ * ‖Matrix.toEuclideanLin (M t) w‖ := real_inner_le_norm _ _
        _ = ‖w‖ * ‖ec‖ := by rw [hMw]
    have hec_norm : ‖ec‖ = 1 := by simp [ec]
    rw [hec_norm, mul_one] at hle_norm
    have hw_bound : ‖w‖ ≤ μ⁻¹ := by
      by_cases hw0 : w = 0
      · rw [hw0, norm_zero]; exact inv_nonneg.mpr (le_of_lt hμ)
      · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        have h1 : μ * ‖w‖ ≤ 1 := by nlinarith
        rw [← one_div, le_div_iff₀' hμ]
        exact h1
    have hwr : w r = (M t)⁻¹ r c := by
      dsimp only [w]
      rw [toEuclideanLin_apply_eq_sum]
      simp [ec, PiLp.single_apply]
    rw [← hwr]
    exact (PiLp.norm_apply_le w r).trans hw_bound
  let PsiInvCand : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r c ↦
    (E₁ r * E₁ c)⁻¹ * (M t)⁻¹ r c * (t - t₀) ^ (-(r.1 + c.1 + 1 : ℤ))
  have hPsi_mul_cand : Ψ t * PsiInvCand = 1 := by
    ext r c
    simp only [Matrix.mul_apply, PsiInvCand, Matrix.of_apply, Matrix.one_apply]
    have hterm : ∀ k : Fin n,
        Ψ t r k * ((E₁ k * E₁ c)⁻¹ * (M t)⁻¹ k c * (t - t₀) ^ (-(k.1 + c.1 + 1 : ℤ))) =
          (E₁ r * (E₁ c)⁻¹ * (t - t₀) ^ ((r.1 : ℤ) - (c.1 : ℤ))) * (M t r k * (M t)⁻¹ k c) := by
      intro k
      have hPsi_rk : Ψ t r k = (t - t₀) ^ (r.1 + k.1 + 1) * (E₁ r * E₁ k) * M t r k := by
        simp only [M, Matrix.of_apply]
        have h1 : (t - t₀) ^ (r.1 + k.1 + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt ht_pos)
        have h2 : E₁ r * E₁ k ≠ 0 := mul_ne_zero (hE_ne r) (hE_ne k)
        field_simp [h1]
        rw [eq_div_iff h2]
        ring
      rw [hPsi_rk]
      have hzpow : (t - t₀) ^ (r.1 + k.1 + 1) * (t - t₀) ^ (-(k.1 + c.1 + 1 : ℤ)) =
          (t - t₀) ^ ((r.1 : ℤ) - (c.1 : ℤ)) := by
        rw [← zpow_natCast (t - t₀) (r.1 + k.1 + 1), ← zpow_add₀ (ne_of_gt ht_pos)]
        congr 1; push_cast; ring
      have hEk : E₁ k * (E₁ k)⁻¹ = 1 := mul_inv_cancel₀ (hE_ne k)
      calc (t - t₀) ^ (r.1 + k.1 + 1) * (E₁ r * E₁ k) * M t r k *
            ((E₁ k * E₁ c)⁻¹ * (M t)⁻¹ k c * (t - t₀) ^ (-(k.1 + c.1 + 1 : ℤ)))
        _ = (E₁ r * (E₁ c)⁻¹ * (E₁ k * (E₁ k)⁻¹)) *
              ((t - t₀) ^ (r.1 + k.1 + 1) * (t - t₀) ^ (-(k.1 + c.1 + 1 : ℤ))) *
              (M t r k * (M t)⁻¹ k c) := by rw [mul_inv]; ring
        _ = (E₁ r * (E₁ c)⁻¹ * (t - t₀) ^ ((r.1 : ℤ) - (c.1 : ℤ))) *
              (M t r k * (M t)⁻¹ k c) := by rw [hEk, mul_one, hzpow]
    simp_rw [hterm, ← Finset.mul_sum]
    have hMM : (∑ k : Fin n, M t r k * (M t)⁻¹ k c) = if r = c then 1 else 0 := by
      have h := congrFun (congrFun (Matrix.mul_nonsing_inv (M t) hM_det_unit) r) c
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    rw [hMM]
    split_ifs with hrc
    · subst hrc; simp [mul_inv_cancel₀ (hE_ne r)]
    · simp
  have hPsi_inv_eq : (Ψ t)⁻¹ = PsiInvCand :=
    Matrix.inv_eq_right_inv hPsi_mul_cand
  rw [hPsi_inv_eq]
  simp only [PsiInvCand, Matrix.of_apply, abs_mul, abs_inv, abs_of_pos (zpow_pos ht_pos _)]
  have hE_le : |E₁ i * E₁ j|⁻¹ ≤ maxInvE :=
    Finset.le_sup' (fun p : Fin n × Fin n ↦ |E₁ p.1 * E₁ p.2|⁻¹) (Finset.mem_univ (i, j))
  calc (|E₁ i| * |E₁ j|)⁻¹ * |(M t)⁻¹ i j| * (t - t₀) ^ (-(i.1 + j.1 + 1 : ℤ))
    _ = |E₁ i * E₁ j|⁻¹ * |(M t)⁻¹ i j| * (t - t₀) ^ (-(i.1 + j.1 + 1 : ℤ)) := by rw [abs_mul]
    _ ≤ (maxInvE * μ⁻¹) * (t - t₀) ^ (-(i.1 + j.1 + 1 : ℤ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hE_le (hMinv_entry i j) (abs_nonneg _) (le_of_lt hmaxInvE_pos))
          (zpow_nonneg (le_of_lt ht_pos) _)

end GramianInverseBound

/-! ### Nonlinear Forcing Estimates (eqs. 3.9–3.14), Contraction (A2), and Proposition 3.1 -/

section ContractionAndProposition31

private lemma triangular_innerIntegral_coord_bound {n m : ℕ} (hn : 0 < n)
    (sys : TriangularControlSystem n m) (hH1 : HasTriangularRegularityH1 sys)
    {t₀ T τ R L B_a : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ ≤ τ) (hτT : τ ≤ T)
    (_hR : 0 < R) (hL : 0 < L) (hBa : 1 ≤ B_a)
    {y : ℝ → EuclideanSpace ℝ (Fin 1)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IsBoundedMeasurableOn y t₀ T) (hu : IsBoundedMeasurableOn u t₀ T)
    (hBa_ae : ∀ᵐ s ∂volume.restrict (Icc t₀ T),
      ∀ k : Fin n, 0 < k.1 → |sys.a k s (y s 0) (u s)| ≤ B_a)
    (hLip_ae : ∀ᵐ s ∂volume.restrict (Icc t₀ T),
      ∀ z₁ z₂ : EuclideanSpace ℝ (Fin n), ‖z₁‖ ≤ R → ‖z₂‖ ≤ R →
        |sys.fLast s z₁ (u s) - sys.fLast s z₂ (u s)| ≤ L * ‖z₁ - z₂‖)
    {d₁ d₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hd₁ : ContinuousOn d₁ (Icc t₀ τ)) (hd₂ : ContinuousOn d₂ (Icc t₀ τ))
    (hd₁R : supNormOn d₁ t₀ τ ≤ R) (hd₂R : supNormOn d₂ t₀ τ ≤ R)
    {ρ : ℝ} (hρ : ρ ∈ Icc t₀ τ) (k : Fin n) :
    let hreg := hH1.isCaratheodoryRegular
    let Φ := sysFundamentalMatrix sys.toNonlinearControlSystem hreg ht₀ (ht₀τ.trans hτT) hy hu
    let D := supNormOn (fun s ↦ d₁ s - d₂ s) t₀ τ
    |(∫ s in t₀..ρ,
        Matrix.toEuclideanLin (Φ t₀ s)
          (sys.toNonlinearControlSystem.f s (y s) (d₁ s) (u s) -
            sys.toNonlinearControlSystem.f s (y s) (d₂ s) (u s))) k| ≤
      (B_a ^ n * L) * D * (ρ - t₀) ^ (n - k.1) := by
  dsimp only
  let Φ := sysFundamentalMatrix sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
    ht₀ (ht₀τ.trans hτT) hy hu
  let D := supNormOn (fun s ↦ d₁ s - d₂ s) t₀ τ
  have hD0 : 0 ≤ D := supNormOn_nonneg t₀ τ (hd₁.sub hd₂) ht₀τ
  let Δf : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
    sys.toNonlinearControlSystem.f s (y s) (d₁ s) (u s) -
      sys.toNonlinearControlSystem.f s (y s) (d₂ s) (u s)
  have ht₀T : t₀ ≤ T := ht₀τ.trans hτT
  have hsub_τ : Icc t₀ τ ⊆ Icc t₀ T := Icc_subset_Icc_right hτT
  have hsub_ρ : Icc t₀ ρ ⊆ Icc t₀ τ := Icc_subset_Icc_right hρ.2
  have ht₀_mem : t₀ ∈ Icc t₀ T := left_mem_Icc.mpr ht₀T
  have hint_f (d : ℝ → EuclideanSpace ℝ (Fin n)) (hd : ContinuousOn d (Icc t₀ τ)) :
      IntervalIntegrable
        (fun s ↦ Matrix.toEuclideanLin (Φ t₀ s)
          (sys.toNonlinearControlSystem.f s (y s) (d s) (u s)))
        volume t₀ ρ :=
    intervalIntegrable_of_integrableOn_sub
      (integrableOn_toEuclideanLin_of_cont
        ((continuousOn_sysFundamentalMatrix_right sys.toNonlinearControlSystem
          hH1.isCaratheodoryRegular ht₀ ht₀T hy hu ht₀_mem).mono hsub_τ)
        (integrableOn_f_of_cont hH1.isCaratheodoryRegular ht₀ ht₀τ
          (hy.mono_Icc le_rfl hτT) hd (hu.mono_Icc le_rfl hτT))) hρ
  have hint_Δ : IntervalIntegrable (fun s ↦ Matrix.toEuclideanLin (Φ t₀ s) (Δf s)) volume t₀ ρ := by
    refine ((hint_f d₁ hd₁).sub (hint_f d₂ hd₂)).congr (fun s _ ↦ ?_)
    exact ((Matrix.toEuclideanLin (Φ t₀ s)).map_sub _ _).symm
  let pk : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n ↦ ℝ) k
  change |pk (∫ s in t₀..ρ, Matrix.toEuclideanLin (Φ t₀ s) (Δf s))| ≤
    (B_a ^ n * L) * D * (ρ - t₀) ^ (n - k.1)
  rw [← pk.intervalIntegral_comp_comm hint_Δ]
  have hnorm_ii : IntervalIntegrable
      (fun _ : ℝ ↦ (B_a ^ n * L) * D * (ρ - t₀) ^ (n - 1 - k.1)) volume t₀ ρ :=
    intervalIntegrable_const
  have hle : |∫ s in t₀..ρ, pk (Matrix.toEuclideanLin (Φ t₀ s) (Δf s))| ≤
      ∫ _ in t₀..ρ, (B_a ^ n * L) * D * (ρ - t₀) ^ (n - 1 - k.1) := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hρ.1 ?_ hnorm_ii
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hBa_ae,
      (ae_restrict_iff' measurableSet_Icc).mp hLip_ae] with s hsB hsLip hs_mem
    have hsτ : s ∈ Icc t₀ τ := hsub_ρ ⟨hs_mem.1.le, hs_mem.2⟩
    have hsT : s ∈ Icc t₀ T := hsub_τ hsτ
    let lLast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    have hcoord_eq : pk (Matrix.toEuclideanLin (Φ t₀ s) (Δf s)) =
        Φ t₀ s k lLast * Δf s lLast := by
      change Matrix.toEuclideanLin (Φ t₀ s) (Δf s) k = Φ t₀ s k lLast * Δf s lLast
      rw [toEuclideanLin_apply_eq_sum, Finset.sum_eq_single lLast]
      · intro l _ hne
        have hl_lt : l.1 + 1 < n := by
          have : l.1 ≠ n - 1 := fun h1 ↦ hne (Fin.ext h1)
          omega
        simp [Δf, PiLp.sub_apply, TriangularControlSystem.toNonlinearControlSystem_f_apply, hl_lt]
      · intro hm; exact absurd (Finset.mem_univ lLast) hm
    rw [Real.norm_eq_abs, hcoord_eq, abs_mul]
    have hΦ_le : |Φ t₀ s k lLast| ≤ B_a ^ n * (ρ - t₀) ^ (n - 1 - k.1) := by
      dsimp only [Φ]
      have hfac := abs_triangular_fundamentalMatrix_le sys hH1 ht₀ ht₀T hy hu
        (zero_le_one.trans hBa) hBa_ae ht₀_mem hsT (i := k) (j := lLast) (by dsimp [lLast]; omega)
      rw [abs_of_nonpos (sub_nonpos.mpr hsT.1), neg_sub] at hfac
      have hpow_B : B_a ^ (lLast.1 - k.1) ≤ B_a ^ n :=
        pow_le_pow_right₀ hBa (by dsimp [lLast]; omega)
      have hpow_s : (s - t₀) ^ (lLast.1 - k.1) ≤ (ρ - t₀) ^ (n - 1 - k.1) := by
        have heq : lLast.1 - k.1 = n - 1 - k.1 := rfl
        rw [heq]
        exact pow_le_pow_left₀ (sub_nonneg.mpr hsτ.1) (sub_le_sub_right hs_mem.2 t₀) _
      have hfact_ge : (1 : ℝ) ≤ ((lLast.1 - k.1).factorial : ℝ) :=
        Nat.one_le_cast.mpr (Nat.factorial_pos _)
      calc |sysFundamentalMatrix sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
              ht₀ ht₀T hy hu t₀ s k lLast|
        _ ≤ (B_a * (s - t₀)) ^ (lLast.1 - k.1) / ((lLast.1 - k.1).factorial : ℝ) := hfac
        _ ≤ (B_a * (s - t₀)) ^ (lLast.1 - k.1) :=
            div_le_self (pow_nonneg (mul_nonneg (zero_le_one.trans hBa) (sub_nonneg.mpr hsτ.1)) _)
              hfact_ge
        _ = B_a ^ (lLast.1 - k.1) * (s - t₀) ^ (lLast.1 - k.1) := mul_pow _ _ _
        _ ≤ B_a ^ n * (ρ - t₀) ^ (n - 1 - k.1) :=
            mul_le_mul hpow_B hpow_s (pow_nonneg (sub_nonneg.mpr hsτ.1) _) (by positivity)
    have hΔf_le : |Δf s lLast| ≤ L * D := by
      have hnot : ¬ (lLast.1 + 1 < n) := by dsimp [lLast]; omega
      simp only [Δf, PiLp.sub_apply, TriangularControlSystem.toNonlinearControlSystem_f_apply,
        hnot, ↓reduceIte]
      have hd₁s : ‖d₁ s‖ ≤ R := (norm_le_supNormOn hd₁ hsτ).trans hd₁R
      have hd₂s : ‖d₂ s‖ ≤ R := (norm_le_supNormOn hd₂ hsτ).trans hd₂R
      exact (hsLip hsT (d₁ s) (d₂ s) hd₁s hd₂s).trans
        (mul_le_mul_of_nonneg_left (norm_le_supNormOn (hd₁.sub hd₂) hsτ) (le_of_lt hL))
    calc |Φ t₀ s k lLast| * |Δf s lLast|
      _ ≤ (B_a ^ n * (ρ - t₀) ^ (n - 1 - k.1)) * (L * D) :=
          mul_le_mul hΦ_le hΔf_le (abs_nonneg _)
            (mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hρ.1) _))
      _ = (B_a ^ n * L) * D * (ρ - t₀) ^ (n - 1 - k.1) := by ring
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  refine hle.trans_eq ?_
  have hexp : (n - 1 - k.1) + 1 = n - k.1 := by omega
  calc (ρ - t₀) * ((B_a ^ n * L) * D * (ρ - t₀) ^ (n - 1 - k.1))
    _ = (B_a ^ n * L) * D * ((ρ - t₀) ^ (n - 1 - k.1) * (ρ - t₀)) := by ring
    _ = (B_a ^ n * L) * D * (ρ - t₀) ^ ((n - 1 - k.1) + 1) := by rw [← pow_succ]
    _ = (B_a ^ n * L) * D * (ρ - t₀) ^ (n - k.1) := by rw [hexp]

private lemma triangular_nonlinearOpXi_diff_coord_bound {n m : ℕ} (hn : 0 < n)
    (sys : TriangularControlSystem n m) (hH1 : HasTriangularRegularityH1 sys)
    {t₀ T τ R L B_a : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ ≤ τ) (hτT : τ ≤ T)
    (hR : 0 < R) (hL : 0 < L) (hBa : 1 ≤ B_a)
    {y : ℝ → EuclideanSpace ℝ (Fin 1)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IsBoundedMeasurableOn y t₀ T) (hu : IsBoundedMeasurableOn u t₀ T)
    (hBa_ae : ∀ᵐ s ∂volume.restrict (Icc t₀ T),
      ∀ k : Fin n, 0 < k.1 → |sys.a k s (y s 0) (u s)| ≤ B_a)
    (hLip_ae : ∀ᵐ s ∂volume.restrict (Icc t₀ T),
      ∀ z₁ z₂ : EuclideanSpace ℝ (Fin n), ‖z₁‖ ≤ R → ‖z₂‖ ≤ R →
        |sys.fLast s z₁ (u s) - sys.fLast s z₂ (u s)| ≤ L * ‖z₁ - z₂‖)
    {d₁ d₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hd₁ : ContinuousOn d₁ (Icc t₀ τ)) (hd₂ : ContinuousOn d₂ (Icc t₀ τ))
    (hd₁R : supNormOn d₁ t₀ τ ≤ R) (hd₂R : supNormOn d₂ t₀ τ ≤ R)
    {t : ℝ} (ht : t ∈ Icc t₀ τ) (j : Fin n) :
    let hreg := hH1.isCaratheodoryRegular
    let Ξ := nonlinearOpXi sys.toNonlinearControlSystem hreg ht₀ (ht₀τ.trans hτT) hy hu
    let D := supNormOn (fun s ↦ d₁ s - d₂ s) t₀ τ
    |(Ξ d₁ t - Ξ d₂ t) j| ≤
      ((n : ℝ) * B_a ^ (3 * n) * L) * D * (t - t₀) ^ (n + j.1 + 1) := by
  dsimp only
  let Φ := sysFundamentalMatrix sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
    ht₀ (ht₀τ.trans hτT) hy hu
  let Ξ := nonlinearOpXi sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
    ht₀ (ht₀τ.trans hτT) hy hu
  let D := supNormOn (fun s ↦ d₁ s - d₂ s) t₀ τ
  have hD0 : 0 ≤ D := supNormOn_nonneg t₀ τ (hd₁.sub hd₂) ht₀τ
  have ht₀T : t₀ ≤ T := ht₀τ.trans hτT
  have hsub_τ : Icc t₀ τ ⊆ Icc t₀ T := Icc_subset_Icc_right hτT
  have hsub_t : Icc t₀ t ⊆ Icc t₀ τ := Icc_subset_Icc_right ht.2
  have ht₀_mem : t₀ ∈ Icc t₀ T := left_mem_Icc.mpr ht₀T
  let G : ℝ → Matrix (Fin n) (Fin n) ℝ := fun ρ ↦
    (Φ ρ t₀)ᵀ * (sys.toNonlinearControlSystem.C ρ (u ρ))ᵀ *
      sys.toNonlinearControlSystem.C ρ (u ρ) * Φ ρ t₀
  let vIn : ℝ → EuclideanSpace ℝ (Fin n) := fun ρ ↦
    ∫ s in t₀..ρ,
      Matrix.toEuclideanLin (Φ t₀ s)
        (sys.toNonlinearControlSystem.f s (y s) (d₁ s) (u s) -
          sys.toNonlinearControlSystem.f s (y s) (d₂ s) (u s))
  let i₀ : Fin n := ⟨0, hn⟩
  have hG_entry : ∀ ρ : ℝ, ∀ r c : Fin n, G ρ r c = Φ ρ t₀ i₀ r * Φ ρ t₀ i₀ c :=
    fun ρ r c ↦ triangularGramianIntegrand_apply hn sys (Φ ρ t₀) ρ (u ρ) r c
  let fIn (d : ℝ → EuclideanSpace ℝ (Fin n)) (s : ℝ) : EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanLin (Φ t₀ s) (sys.toNonlinearControlSystem.f s (y s) (d s) (u s))
  have hfIn_int (d : ℝ → EuclideanSpace ℝ (Fin n)) (hd : ContinuousOn d (Icc t₀ τ)) :
      IntegrableOn (fIn d) (Icc t₀ τ) :=
    integrableOn_toEuclideanLin_of_cont
      ((continuousOn_sysFundamentalMatrix_right sys.toNonlinearControlSystem
        hH1.isCaratheodoryRegular ht₀ ht₀T hy hu ht₀_mem).mono hsub_τ)
      (integrableOn_f_of_cont hH1.isCaratheodoryRegular ht₀ ht₀τ
        (hy.mono_Icc le_rfl hτT) hd (hu.mono_Icc le_rfl hτT))
  have hG_cont : ContinuousOn G (Icc t₀ τ) := by
    have hΦ_cont : ContinuousOn (fun ρ ↦ Φ ρ t₀) (Icc t₀ τ) :=
      (continuousOn_sysFundamentalMatrix sys.toNonlinearControlSystem
        hH1.isCaratheodoryRegular ht₀ ht₀T hy hu ht₀_mem).mono hsub_τ
    dsimp only [G]
    refine continuousOn_pi.2 fun r ↦ continuousOn_pi.2 fun c ↦ ?_
    refine ContinuousOn.congr ?_ (fun ρ _ ↦
      triangularGramianIntegrand_apply hn sys (Φ ρ t₀) ρ (u ρ) r c)
    exact (continuousOn_pi.mp (continuousOn_pi.mp hΦ_cont i₀) r).mul
      (continuousOn_pi.mp (continuousOn_pi.mp hΦ_cont i₀) c)
  have houter_int (d : ℝ → EuclideanSpace ℝ (Fin n)) (hd : ContinuousOn d (Icc t₀ τ)) :
      IntervalIntegrable
        (fun ρ ↦ Matrix.toEuclideanLin (G ρ) (∫ s in t₀..ρ, fIn d s)) volume t₀ t :=
    intervalIntegrable_of_integrableOn_sub
      (integrableOn_toEuclideanLin_of_cont hG_cont
        (continuousOn_primitive_Icc ht₀τ (hfIn_int d hd)).integrableOn_Icc) ht
  have hdiff_pt : ∀ ρ ∈ Icc t₀ t,
      Matrix.toEuclideanLin (G ρ) (∫ s in t₀..ρ, fIn d₁ s) -
        Matrix.toEuclideanLin (G ρ) (∫ s in t₀..ρ, fIn d₂ s) =
      Matrix.toEuclideanLin (G ρ) (vIn ρ) := by
    intro ρ hρ
    have hρ_mem : ρ ∈ Icc t₀ τ := hsub_t hρ
    rw [← (Matrix.toEuclideanLin (G ρ)).map_sub]
    congr 1
    rw [← intervalIntegral.integral_sub
      (intervalIntegrable_of_integrableOn_sub (hfIn_int d₁ hd₁) hρ_mem)
      (intervalIntegrable_of_integrableOn_sub (hfIn_int d₂ hd₂) hρ_mem)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    exact ((Matrix.toEuclideanLin (Φ t₀ s)).map_sub _ _).symm
  have hdiff_eq : Ξ d₁ t - Ξ d₂ t = ∫ ρ in t₀..t, Matrix.toEuclideanLin (G ρ) (vIn ρ) := by
    simp only [Ξ, nonlinearOpXi_def]
    rw [← intervalIntegral.integral_sub (houter_int d₁ hd₁) (houter_int d₂ hd₂)]
    refine intervalIntegral.integral_congr fun ρ hρ ↦ hdiff_pt ρ (uIcc_of_le ht.1 ▸ hρ)
  let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n ↦ ℝ) j
  have houter_vIn :
      IntervalIntegrable (fun ρ ↦ Matrix.toEuclideanLin (G ρ) (vIn ρ)) volume t₀ t :=
    ((houter_int d₁ hd₁).sub (houter_int d₂ hd₂)).congr fun ρ hρ ↦
      hdiff_pt ρ (Ioc_subset_Icc_self (uIoc_of_le ht.1 ▸ hρ))
  change |pj (Ξ d₁ t - Ξ d₂ t)| ≤ ((n : ℝ) * B_a ^ (3 * n) * L) * D * (t - t₀) ^ (n + j.1 + 1)
  rw [hdiff_eq, ← pj.intervalIntegral_comp_comm houter_vIn]
  have hnorm_ii : IntervalIntegrable
      (fun _ : ℝ ↦ ((n : ℝ) * B_a ^ (3 * n) * L) * D * (t - t₀) ^ (n + j.1)) volume t₀ t :=
    intervalIntegrable_const
  have hle : |∫ ρ in t₀..t, pj (Matrix.toEuclideanLin (G ρ) (vIn ρ))| ≤
      ∫ _ in t₀..t, ((n : ℝ) * B_a ^ (3 * n) * L) * D * (t - t₀) ^ (n + j.1) := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_ hnorm_ii
    filter_upwards with ρ hρ
    have hρτ : ρ ∈ Icc t₀ τ := hsub_t ⟨hρ.1.le, hρ.2⟩
    have hρT : ρ ∈ Icc t₀ T := hsub_τ hρτ
    have hsum_eq : pj (Matrix.toEuclideanLin (G ρ) (vIn ρ)) =
        ∑ k : Fin n, G ρ j k * vIn ρ k :=
      toEuclideanLin_apply_eq_sum (G ρ) (vIn ρ) j
    rw [Real.norm_eq_abs, hsum_eq]
    have hterm_le : ∀ k : Fin n,
        |G ρ j k * vIn ρ k| ≤ (B_a ^ (3 * n) * L) * D * (t - t₀) ^ (n + j.1) := by
      intro k
      rw [hG_entry ρ j k, abs_mul, abs_mul]
      have hΦ_bound_col (c : Fin n) : |Φ ρ t₀ i₀ c| ≤ B_a ^ n * (ρ - t₀) ^ c.1 := by
        dsimp only [Φ]
        have hfac := abs_triangular_fundamentalMatrix_le sys hH1 ht₀ ht₀T hy hu
          (zero_le_one.trans hBa) hBa_ae hρT ht₀_mem (i := i₀) (j := c) (Nat.zero_le c.1)
        rw [Nat.sub_zero, abs_of_nonneg (sub_nonneg.mpr hρτ.1), mul_pow] at hfac
        have hpow_B : B_a ^ c.1 ≤ B_a ^ n := pow_le_pow_right₀ hBa (le_of_lt c.2)
        have hfact_ge : (1 : ℝ) ≤ (c.1.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos _)
        calc |sysFundamentalMatrix sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
                ht₀ ht₀T hy hu ρ t₀ i₀ c|
          _ ≤ B_a ^ c.1 * (ρ - t₀) ^ c.1 / (c.1.factorial : ℝ) := hfac
          _ ≤ B_a ^ c.1 * (ρ - t₀) ^ c.1 :=
              div_le_self (mul_nonneg (pow_nonneg (zero_le_one.trans hBa) _)
                (pow_nonneg (sub_nonneg.mpr hρτ.1) _)) hfact_ge
          _ ≤ B_a ^ n * (ρ - t₀) ^ c.1 :=
              mul_le_mul_of_nonneg_right hpow_B (pow_nonneg (sub_nonneg.mpr hρτ.1) _)
      have hv_k := triangular_innerIntegral_coord_bound hn sys hH1 ht₀ ht₀τ hτT hR hL hBa
        hy hu hBa_ae hLip_ae hd₁ hd₂ hd₁R hd₂R hρτ k
      have hpow_ρ_t : (ρ - t₀) ^ (n + j.1) ≤ (t - t₀) ^ (n + j.1) :=
        pow_le_pow_left₀ (sub_nonneg.mpr hρτ.1) (sub_le_sub_right hρ.2 t₀) _
      have hexp_k : j.1 + k.1 + (n - k.1) = n + j.1 := by omega
      have hBa_pow : B_a ^ n * B_a ^ n * B_a ^ n = B_a ^ (3 * n) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      have hnonneg_c : 0 ≤ (B_a ^ (3 * n) * L) * D := mul_nonneg (by positivity) hD0
      have hnonneg_Φ : 0 ≤ (B_a ^ n * (ρ - t₀) ^ j.1) * (B_a ^ n * (ρ - t₀) ^ k.1) :=
        mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hρτ.1) _))
          (mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hρτ.1) _))
      calc |Φ ρ t₀ i₀ j| * |Φ ρ t₀ i₀ k| * |vIn ρ k|
        _ ≤ (B_a ^ n * (ρ - t₀) ^ j.1) * (B_a ^ n * (ρ - t₀) ^ k.1) *
              ((B_a ^ n * L) * D * (ρ - t₀) ^ (n - k.1)) :=
            mul_le_mul (mul_le_mul (hΦ_bound_col j) (hΦ_bound_col k) (abs_nonneg _)
              (mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hρτ.1) _)))
              hv_k (abs_nonneg _) hnonneg_Φ
        _ = (B_a ^ n * B_a ^ n * B_a ^ n * L) * D *
              ((ρ - t₀) ^ j.1 * (ρ - t₀) ^ k.1 * (ρ - t₀) ^ (n - k.1)) := by ring
        _ = (B_a ^ (3 * n) * L) * D * (ρ - t₀) ^ (j.1 + k.1 + (n - k.1)) := by
            rw [hBa_pow, pow_add, pow_add]
        _ = (B_a ^ (3 * n) * L) * D * (ρ - t₀) ^ (n + j.1) := by rw [hexp_k]
        _ ≤ (B_a ^ (3 * n) * L) * D * (t - t₀) ^ (n + j.1) :=
            mul_le_mul_of_nonneg_left hpow_ρ_t hnonneg_c
    calc |∑ k : Fin n, G ρ j k * vIn ρ k|
      _ ≤ ∑ k : Fin n, |G ρ j k * vIn ρ k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin n, (B_a ^ (3 * n) * L) * D * (t - t₀) ^ (n + j.1) :=
          Finset.sum_le_sum fun k _ ↦ hterm_le k
      _ = ((n : ℝ) * B_a ^ (3 * n) * L) * D * (t - t₀) ^ (n + j.1) := by simp [mul_assoc]
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  refine hle.trans_eq ?_
  calc (t - t₀) * (((n : ℝ) * B_a ^ (3 * n) * L) * D * (t - t₀) ^ (n + j.1))
    _ = ((n : ℝ) * B_a ^ (3 * n) * L) * D * ((t - t₀) ^ (n + j.1) * (t - t₀)) := by ring
    _ = ((n : ℝ) * B_a ^ (3 * n) * L) * D * (t - t₀) ^ (n + j.1 + 1) := by rw [← pow_succ]

/-- Under **H1** and **H2**, a triangular control system (3.1) satisfies the
persistence-of-excitation condition **A1** (equation (2.11)) over `I`. -/
theorem triangular_hasPersistenceOfExcitationA1 {n m : ℕ}
    (sys : TriangularControlSystem n m) (hH1 : HasTriangularRegularityH1 sys)
    (U : InputFamily m) (I : Set ℝ)
    (hH2 : HasNonvanishingSuperdiagH2 sys U I) :
    HasPersistenceOfExcitationA1 sys.toNonlinearControlSystem hH1.isCaratheodoryRegular U I := by
  obtain ⟨_, hI_int, hI0, hH2_spec⟩ := hH2
  have hI_ne : I.Nonempty := hI_int.mono interior_subset
  rw [hasPersistenceOfExcitationA1_def]
  refine ⟨hI_ne, hI0, fun t₀ ht₀ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, zero_lt_one, fun τ hτ _ _ _ _ hu_bm hy_bm t ht ↦ ?_⟩
    have hsymm : (gramianPsi sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
        (hI0 ht₀) (le_of_lt hτ.1) hy_bm hu_bm t).IsHermitian :=
      (gramianPsi_posSemidef sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
        (hI0 ht₀) (le_of_lt hτ.1) hy_bm hu_bm (Ioc_subset_Icc_self ht)).isHermitian
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
    exact absurd (Subsingleton.elim v 0) hv
  · obtain ⟨δ₀, hδ₀, hH2_τ⟩ := hH2_spec t₀ ht₀
    refine ⟨δ₀, hδ₀, fun τ hτ u hu y hy hu_bm hy_bm ↦ ?_⟩
    obtain ⟨_, a₀, ha₀, hLeb⟩ := hH2_τ τ hτ u hu y hy
    obtain ⟨δ_Ψ, hδ_Ψ, _, _, hPsi_bound⟩ :=
      triangular_gramianPsi_posDef_and_inv_bound hn sys hH1 (hI0 ht₀) hτ.1 hy_bm hu_bm ha₀ hLeb
    let Φ := sysFundamentalMatrix sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
      (hI0 ht₀) (le_of_lt hτ.1) hy_bm hu_bm
    let Ψ := gramianPsi sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
      (hI0 ht₀) (le_of_lt hτ.1) hy_bm hu_bm
    let G : ℝ → Matrix (Fin n) (Fin n) ℝ := fun r ↦
      (Φ r t₀)ᵀ * (sys.toNonlinearControlSystem.C r (u r))ᵀ *
        sys.toNonlinearControlSystem.C r (u r) * Φ r t₀
    have hG_int : IntegrableOn G (Icc t₀ τ) :=
      integrableOn_triangularGramianIntegrand hn sys hH1 (hI0 ht₀) (le_of_lt hτ.1) hy_bm hu_bm
    intro t ht
    have hsymm : (Ψ t).IsHermitian :=
      (gramianPsi_posSemidef sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
        (hI0 ht₀) (le_of_lt hτ.1) hy_bm hu_bm (Ioc_subset_Icc_self ht)).isHermitian
    let s : ℝ := t₀ + min (δ_Ψ / 2) (t - t₀)
    have hs_gt : t₀ < s := by
      have : 0 < min (δ_Ψ / 2) (t - t₀) := lt_min (half_pos hδ_Ψ) (sub_pos.mpr ht.1)
      dsimp only [s]; linarith
    have hs_le_t : s ≤ t := by
      have := min_le_right (δ_Ψ / 2) (t - t₀)
      dsimp only [s]; linarith
    have hs_lt_δ : s - t₀ < δ_Ψ := by
      have := min_le_left (δ_Ψ / 2) (t - t₀)
      dsimp only [s]; linarith
    have hs_posDef : (Ψ s).PosDef :=
      (hPsi_bound s ⟨hs_gt, hs_le_t.trans ht.2⟩ hs_lt_δ).1
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
    rw [star_trivial]
    have hs_pos : 0 < v ⬝ᵥ (Ψ s *ᵥ v) :=
      posDef_dotProduct_mulVec_pos hs_posDef hv
    have hPsi_split : Ψ t = Ψ s + ∫ r in s..t, G r :=
      (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_integrableOn_sub hG_int ⟨le_of_lt hs_gt, hs_le_t.trans ht.2⟩)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hs_le_t).mpr
          (hG_int.mono_set (Icc_subset_Icc (le_of_lt hs_gt) ht.2)))).symm
    let qCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ v ⬝ᵥ (M *ᵥ v)
          map_add' := fun A B ↦ by rw [Matrix.add_mulVec, dotProduct_add]
          map_smul' := fun c A ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
    have htail_nonneg : 0 ≤ v ⬝ᵥ ((∫ r in s..t, G r) *ᵥ v) := by
      change 0 ≤ qCLM (∫ r in s..t, G r)
      rw [← qCLM.intervalIntegral_comp_comm
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hs_le_t).mpr
          (hG_int.mono_set (Icc_subset_Icc (le_of_lt hs_gt) ht.2)))]
      refine intervalIntegral.integral_nonneg hs_le_t fun r _ ↦ ?_
      dsimp only [qCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, G]
      let B := sys.toNonlinearControlSystem.C r (u r) * Φ r t₀
      have hfactor : (Φ r t₀)ᵀ * (sys.toNonlinearControlSystem.C r (u r))ᵀ *
          sys.toNonlinearControlSystem.C r (u r) * Φ r t₀ = Bᵀ * B := by
        simp only [B, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hfactor, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _
    change 0 < v ⬝ᵥ (Ψ t *ᵥ v)
    rw [hPsi_split, Matrix.add_mulVec, dotProduct_add]
    linarith

/-- Under **H1** and **H2**, a triangular control system (3.1) satisfies the contraction condition
**A2** (equation (2.12)) over `I`. -/
theorem triangular_hasContractionPropertyA2 {n m : ℕ}
    (sys : TriangularControlSystem n m) (hH1 : HasTriangularRegularityH1 sys)
    (U : InputFamily m) (I : Set ℝ)
    (hH2 : HasNonvanishingSuperdiagH2 sys U I) :
    HasContractionPropertyA2 sys.toNonlinearControlSystem hH1.isCaratheodoryRegular U I := by
  obtain ⟨_, hI_int, hI0, hH2_spec⟩ := hH2
  have hI_ne : I.Nonempty := hI_int.mono interior_subset
  rw [hasContractionPropertyA2_def]
  refine ⟨hI_ne, hI0, fun t₀ ht₀ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, zero_lt_one, fun T hT _ _ _ _ hu_bm hy_bm ℓ _ θ hℓ₀ _ _ hθ ↦ ?_⟩
    refine ⟨t₀ + min θ (T - t₀) / 2, ⟨by linarith [lt_min hθ (sub_pos.mpr hT.1)], ?_⟩, ?_⟩
    · have hmin : min θ (T - t₀) / 2 < min θ (T - t₀) :=
        half_lt_self (lt_min hθ (sub_pos.mpr hT.1))
      exact lt_min (by linarith [min_le_left θ (T - t₀)]) (by linarith [min_le_right θ (T - t₀)])
    · intro d₁ d₂ hd₁ hd₂ _ _ t ht
      have hzero : Matrix.toEuclideanLin
          (gramianPsi sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
            (hI0 ht₀) (le_of_lt hT.1) hy_bm hu_bm t)⁻¹
          (nonlinearOpXi sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
            (hI0 ht₀) (le_of_lt hT.1) hy_bm hu_bm d₁ t -
           nonlinearOpXi sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
            (hI0 ht₀) (le_of_lt hT.1) hy_bm hu_bm d₂ t) = 0 := Subsingleton.elim _ _
      rw [hzero, norm_zero]
      exact mul_nonneg (le_of_lt hℓ₀)
        (supNormOn_nonneg t₀ _ (hd₁.sub hd₂) (le_of_lt (lt_of_lt_of_le ht.1 ht.2)))
  · obtain ⟨δ₀, hδ₀, hH2_T⟩ := hH2_spec t₀ ht₀
    refine ⟨δ₀, hδ₀, fun T hT u hu y hy hu_bm hy_bm ℓ R θ hℓ₀ _ hR hθ ↦ ?_⟩
    obtain ⟨_, a₀, ha₀, hLeb⟩ := hH2_T T hT u hu y hy
    obtain ⟨δ_Ψ, hδ_Ψ, C_Ψ, hC_Ψ, hPsi_bound⟩ :=
      triangular_gramianPsi_posDef_and_inv_bound hn sys hH1 (hI0 ht₀) hT.1 hy_bm hu_bm ha₀ hLeb
    obtain ⟨B_a0, _, hBa0_ae⟩ := hH1.exists_bound_superdiag (hI0 ht₀) (le_of_lt hT.1) hy_bm hu_bm
    let B_a : ℝ := max B_a0 1
    have hBa : 1 ≤ B_a := le_max_right B_a0 1
    have hBa_ae : ∀ᵐ s ∂volume.restrict (Icc t₀ T),
        ∀ k : Fin n, 0 < k.1 → |sys.a k s (y s 0) (u s)| ≤ B_a :=
      hBa0_ae.mono fun s hs k hk ↦ (hs k hk).trans (le_max_left B_a0 1)
    obtain ⟨Ru, hRu0, hRu⟩ := hu_bm.exists_nonneg_norm_le
    obtain ⟨L, hL, hLip⟩ := hH1.2.2.2.2.2.2.2.2.1 t₀ T R Ru (hI0 ht₀) (le_of_lt hT.1)
      (le_of_lt hR) hRu0
    have hLip_ae : ∀ᵐ s ∂volume.restrict (Icc t₀ T),
        ∀ z₁ z₂ : EuclideanSpace ℝ (Fin n), ‖z₁‖ ≤ R → ‖z₂‖ ≤ R →
          |sys.fLast s z₁ (u s) - sys.fLast s z₂ (u s)| ≤ L * ‖z₁ - z₂‖ := by
      rw [ae_restrict_iff' measurableSet_Icc] at hRu ⊢
      filter_upwards [hRu] with s hus hsT z₁ z₂ hz₁ hz₂
      exact hLip s hsT (u s) (hus hsT) z₁ z₂ hz₁ hz₂
    let C₃ : ℝ := (n : ℝ) ^ 2 * C_Ψ * ((n : ℝ) * B_a ^ (3 * n) * L)
    have hC₃ : 0 < C₃ := by positivity
    let η : ℝ := min 1 (min δ_Ψ (min (ℓ / C₃) (min θ (T - t₀)))) / 2
    have hη : 0 < η := by
      have : 0 < min 1 (min δ_Ψ (min (ℓ / C₃) (min θ (T - t₀)))) :=
        lt_min zero_lt_one (lt_min hδ_Ψ (lt_min (div_pos hℓ₀ hC₃) (lt_min hθ (sub_pos.mpr hT.1))))
      dsimp only [η]; linarith
    let τ : ℝ := t₀ + η
    have hη_lt : η < min 1 (min δ_Ψ (min (ℓ / C₃) (min θ (T - t₀)))) := by
      have : 0 < min 1 (min δ_Ψ (min (ℓ / C₃) (min θ (T - t₀)))) :=
        lt_min zero_lt_one (lt_min hδ_Ψ (lt_min (div_pos hℓ₀ hC₃) (lt_min hθ (sub_pos.mpr hT.1))))
      dsimp only [η]; linarith
    have hτ_lt_θ : τ < t₀ + θ := by
      have := hη_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
      dsimp only [τ]; linarith
    have hτ_lt_T : τ < T := by
      have := hη_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
      dsimp only [τ]; linarith
    refine ⟨τ, ⟨by dsimp only [τ]; linarith, lt_min hτ_lt_θ hτ_lt_T⟩,
      fun d₁ d₂ hd₁ hd₂ hd₁R hd₂R t ht ↦ ?_⟩
    have ht_pos : 0 < t - t₀ := sub_pos.mpr ht.1
    have ht_le_τ : t - t₀ ≤ η := by dsimp only [τ] at ht; linarith [ht.2]
    have ht_lt_δ : t - t₀ < δ_Ψ :=
      ht_le_τ.trans_lt (hη_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have ht_le_one : t - t₀ ≤ 1 :=
      ht_le_τ.trans (le_of_lt (hη_lt.trans_le (min_le_left _ _)))
    have ht_le_C₃ : t - t₀ ≤ ℓ / C₃ :=
      ht_le_τ.trans (le_of_lt (hη_lt.trans_le
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
    let D := supNormOn (fun s ↦ d₁ s - d₂ s) t₀ τ
    have hD0 : 0 ≤ D := supNormOn_nonneg t₀ τ (hd₁.sub hd₂) (by dsimp only [τ]; linarith)
    let Ψ := gramianPsi sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
      (hI0 ht₀) (le_of_lt hT.1) hy_bm hu_bm
    let Ξ := nonlinearOpXi sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
      (hI0 ht₀) (le_of_lt hT.1) hy_bm hu_bm
    have hPsi_t := (hPsi_bound t ⟨ht.1, ht.2.trans (le_of_lt hτ_lt_T)⟩ ht_lt_δ).2
    have hXi_t := triangular_nonlinearOpXi_diff_coord_bound hn sys hH1 (hI0 ht₀)
      (by dsimp only [τ]; linarith) (le_of_lt hτ_lt_T) hR hL hBa hy_bm hu_bm hBa_ae hLip_ae
      hd₁ hd₂ hd₁R hd₂R (Ioc_subset_Icc_self ht)
    let w : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin (Ψ t)⁻¹ (Ξ d₁ t - Ξ d₂ t)
    have hw_coord : ∀ i : Fin n,
        |w i| ≤ ((n : ℝ) * C_Ψ * ((n : ℝ) * B_a ^ (3 * n) * L)) * D * (t - t₀) := by
      intro i
      dsimp only [w]
      rw [toEuclideanLin_apply_eq_sum]
      have hnonneg_base : 0 ≤ C_Ψ * ((n : ℝ) * B_a ^ (3 * n) * L) * D :=
        mul_nonneg (by positivity) hD0
      calc |∑ j : Fin n, (Ψ t)⁻¹ i j * (Ξ d₁ t - Ξ d₂ t) j|
        _ ≤ ∑ j : Fin n, |(Ψ t)⁻¹ i j * (Ξ d₁ t - Ξ d₂ t) j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin n, C_Ψ * ((n : ℝ) * B_a ^ (3 * n) * L) * D * (t - t₀) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]
            have hzpow_mul : (t - t₀) ^ (-(i.1 + j.1 + 1 : ℤ)) * (t - t₀) ^ (n + j.1 + 1) =
                (t - t₀) ^ (n - i.1) := by
              rw [← zpow_natCast (t - t₀) (n + j.1 + 1),
                ← zpow_natCast (t - t₀) (n - i.1), ← zpow_add₀ (ne_of_gt ht_pos)]
              congr 1
              omega
            have hpow_le : (t - t₀) ^ (n - i.1) ≤ t - t₀ := by
              have h1 : 1 ≤ n - i.1 := by omega
              calc (t - t₀) ^ (n - i.1)
                _ ≤ (t - t₀) ^ 1 := pow_le_pow_of_le_one (le_of_lt ht_pos) ht_le_one h1
                _ = t - t₀ := pow_one _
            have hnonneg_psi : 0 ≤ C_Ψ * (t - t₀) ^ (-(i.1 + j.1 + 1 : ℤ)) :=
              mul_nonneg (le_of_lt hC_Ψ) (zpow_nonneg (le_of_lt ht_pos) _)
            calc |(Ψ t)⁻¹ i j| * |(Ξ d₁ t - Ξ d₂ t) j|
              _ ≤ (C_Ψ * (t - t₀) ^ (-(i.1 + j.1 + 1 : ℤ))) *
                    (((n : ℝ) * B_a ^ (3 * n) * L) * D * (t - t₀) ^ (n + j.1 + 1)) :=
                  mul_le_mul (hPsi_t i j) (hXi_t j) (abs_nonneg _) hnonneg_psi
              _ = C_Ψ * ((n : ℝ) * B_a ^ (3 * n) * L) * D *
                    ((t - t₀) ^ (-(i.1 + j.1 + 1 : ℤ)) * (t - t₀) ^ (n + j.1 + 1)) := by ring
              _ = C_Ψ * ((n : ℝ) * B_a ^ (3 * n) * L) * D * (t - t₀) ^ (n - i.1) := by
                  rw [hzpow_mul]
              _ ≤ C_Ψ * ((n : ℝ) * B_a ^ (3 * n) * L) * D * (t - t₀) :=
                  mul_le_mul_of_nonneg_left hpow_le hnonneg_base
        _ = ((n : ℝ) * C_Ψ * ((n : ℝ) * B_a ^ (3 * n) * L)) * D * (t - t₀) := by simp [mul_assoc]
    have hnorm_w : ‖w‖ ≤ C₃ * (t - t₀) * D := by
      have hcoord_le : ∀ i : Fin n,
          |w i| ≤ ((n : ℝ) * C_Ψ * ((n : ℝ) * B_a ^ (3 * n) * L)) * (t - t₀) * D := by
        intro i
        exact (hw_coord i).trans_eq (by ring)
      have hB₀_nonneg :
          0 ≤ ((n : ℝ) * C_Ψ * ((n : ℝ) * B_a ^ (3 * n) * L)) * (t - t₀) * D :=
        mul_nonneg (by positivity) hD0
      have h1 : ‖w‖ ≤
          (n : ℝ) * (((n : ℝ) * C_Ψ * ((n : ℝ) * B_a ^ (3 * n) * L)) * (t - t₀) * D) := by
        have hsq : ‖w‖ ^ 2 ≤ ((n : ℝ) * (((n : ℝ) * C_Ψ * ((n : ℝ) * B_a ^ (3 * n) * L)) *
            (t - t₀) * D)) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          let B₀ := ((n : ℝ) * C_Ψ * ((n : ℝ) * B_a ^ (3 * n) * L)) * (t - t₀) * D
          calc ∑ i : Fin n, ‖w i‖ ^ 2
            _ ≤ ∑ _i : Fin n, B₀ ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                rw [Real.norm_eq_abs]
                exact sq_le_sq' (by nlinarith [abs_nonneg (w i), hcoord_le i]) (hcoord_le i)
            _ = (n : ℝ) * B₀ ^ 2 := by simp
            _ ≤ ((n : ℝ) * B₀) ^ 2 := by
                have hn1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
                  have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
                  nlinarith
                nlinarith [sq_nonneg B₀]
        nlinarith [norm_nonneg w, mul_nonneg (Nat.cast_nonneg n) hB₀_nonneg]
      exact h1.trans_eq (by dsimp only [C₃]; ring)
    have hC₃_le : C₃ * (t - t₀) ≤ ℓ := by
      calc C₃ * (t - t₀)
        _ ≤ C₃ * (ℓ / C₃) := mul_le_mul_of_nonneg_left ht_le_C₃ (le_of_lt hC₃)
        _ = ℓ := mul_div_cancel₀ _ (ne_of_gt hC₃)
    exact hnorm_w.trans (mul_le_mul_of_nonneg_right hC₃_le hD0)

/-- **Proposition 3.1 (Solvability of Approximate SEDP and Observability for Triangular Systems,
line 342):**
Assume that a triangular nonlinear control system (3.1) satisfies regularity hypothesis **H1**
and superdiagonal nonvanishing hypothesis **H2** over `I ⊆ ℝ≥0`. Then there exists a dense subset
`I_hat ⊆ I` (`I ⊆ closure I_hat`) such that the approximate SEDP is solvable over `I_hat`, and
consequently the triangular system is observable over `I_hat`. -/
theorem proposition_3_1 {n m : ℕ}
    (sys : TriangularControlSystem n m) (hH1 : HasTriangularRegularityH1 sys)
    (U : InputFamily m) (hU : IsValidInputFamily U) (I : Set ℝ)
    (hH2 : HasNonvanishingSuperdiagH2 sys U I) :
    ∃ I_hat ⊆ I, I ⊆ closure I_hat ∧
      IsApproxSEDPSolvableOver sys.toNonlinearControlSystem U I_hat ∧
      IsObservableOver sys.toNonlinearControlSystem U I_hat := by
  have hA1 := triangular_hasPersistenceOfExcitationA1 sys hH1 U I hH2
  have hA2 := triangular_hasContractionPropertyA2 sys hH1 U I hH2
  obtain ⟨happrox, hobs⟩ := proposition_2_1 sys.toNonlinearControlSystem
    hH1.isCaratheodoryRegular U hU I hA1 hA2
  exact ⟨I, Subset.rfl, subset_closure, happrox, hobs⟩

end ContractionAndProposition31

/-! ### Example 3.1 (lines 421–444) -/

section Example31

/-- Planar single-input triangular system of Example 3.1 (lines 421–425):
`ẋ₁ = x₂ u`, `ẋ₂ = x₁ - x₂³`, `y = x₁`. -/
@[expose] noncomputable def example31System : TriangularControlSystem 2 1 where
  a _ _ _ u := u 0
  fInit _ _ _ _ := 0
  fLast _ x _ := x 0 - (x 1) ^ 3

/-- Superdiagonal coefficient evaluation for `example31System`. -/
@[simp]
theorem example31System_a_apply (j : Fin 2) (t y₁ : ℝ) (u : EuclideanSpace ℝ (Fin 1)) :
    example31System.a j t y₁ u = u 0 := rfl

/-- Initial drift coordinate evaluation for `example31System`. -/
@[simp]
theorem example31System_fInit_apply (i : Fin 2) (t y₁ : ℝ) (u : EuclideanSpace ℝ (Fin 1)) :
    example31System.fInit i t y₁ u = 0 := rfl

/-- Last drift coordinate evaluation for `example31System`. -/
@[simp]
theorem example31System_fLast_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) :
    example31System.fLast t x u = x 0 - (x 1) ^ 3 := rfl

/-- Example 3.1 satisfies the triangular regularity hypothesis **H1**. -/
theorem example31System_hasTriangularRegularityH1 :
    HasTriangularRegularityH1 example31System := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _
    exact (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_snd
  · intro _ _ _ _
    exact continuous_const
  · intro _ _
    exact ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_fst).sub
      (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_fst).pow 3)
  · intro _ _ _ _
    exact aestronglyMeasurable_const
  · intro _ _ _ _
    exact aestronglyMeasurable_const
  · intro _ _
    exact aestronglyMeasurable_const
  · intro _ _ _ _ _ _ _ _ _ _
    refine ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ _ ↦ ?_⟩
    simp [example31System_a_apply]
  · intro _ _ _ _ _ _ _ _ _ _
    refine ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ _ ↦ ?_⟩
    simp [example31System_fInit_apply]
  · intro _ _ Rx _ _ _ hRx _
    refine ⟨1 + 3 * Rx ^ 2, by positivity, fun _ _ _ _ z₁ z₂ hz₁ hz₂ ↦ ?_⟩
    simp only [example31System_fLast_apply]
    have hdiff0 : |z₁ 0 - z₂ 0| ≤ ‖z₁ - z₂‖ := PiLp.norm_apply_le (z₁ - z₂) 0
    have hdiff1 : |z₁ 1 - z₂ 1| ≤ ‖z₁ - z₂‖ := PiLp.norm_apply_le (z₁ - z₂) 1
    have hz₁1 : |z₁ 1| ≤ Rx := (PiLp.norm_apply_le z₁ 1).trans hz₁
    have hz₂1 : |z₂ 1| ≤ Rx := (PiLp.norm_apply_le z₂ 1).trans hz₂
    have hcub : (z₁ 1) ^ 3 - (z₂ 1) ^ 3 =
        (z₁ 1 - z₂ 1) * ((z₁ 1) ^ 2 + z₁ 1 * z₂ 1 + (z₂ 1) ^ 2) := by ring
    have hquad : |(z₁ 1) ^ 2 + z₁ 1 * z₂ 1 + (z₂ 1) ^ 2| ≤ 3 * Rx ^ 2 := by
      calc |(z₁ 1) ^ 2 + z₁ 1 * z₂ 1 + (z₂ 1) ^ 2|
        _ ≤ |(z₁ 1) ^ 2 + z₁ 1 * z₂ 1| + |(z₂ 1) ^ 2| := abs_add_le _ _
        _ ≤ |(z₁ 1) ^ 2| + |z₁ 1 * z₂ 1| + |(z₂ 1) ^ 2| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ = |z₁ 1| ^ 2 + |z₁ 1| * |z₂ 1| + |z₂ 1| ^ 2 := by simp [sq, abs_mul]
        _ ≤ Rx ^ 2 + Rx * Rx + Rx ^ 2 := by nlinarith [abs_nonneg (z₁ 1), abs_nonneg (z₂ 1)]
        _ = 3 * Rx ^ 2 := by ring
    calc |(z₁ 0 - (z₁ 1) ^ 3) - (z₂ 0 - (z₂ 1) ^ 3)|
      _ = |(z₁ 0 - z₂ 0) - ((z₁ 1) ^ 3 - (z₂ 1) ^ 3)| := by congr 1; ring
      _ ≤ |z₁ 0 - z₂ 0| + |(z₁ 1) ^ 3 - (z₂ 1) ^ 3| := abs_sub _ _
      _ = |z₁ 0 - z₂ 0| + |z₁ 1 - z₂ 1| * |(z₁ 1) ^ 2 + z₁ 1 * z₂ 1 + (z₂ 1) ^ 2| := by
          rw [hcub, abs_mul]
      _ ≤ ‖z₁ - z₂‖ + ‖z₁ - z₂‖ * (3 * Rx ^ 2) :=
          add_le_add hdiff0 (mul_le_mul hdiff1 hquad (abs_nonneg _) (norm_nonneg _))
      _ = (1 + 3 * Rx ^ 2) * ‖z₁ - z₂‖ := by ring
  · intro _ _ _ Ru _ _ _ _
    refine ⟨Ru + 1, by positivity,
      ae_restrict_of_forall_mem measurableSet_Icc fun _ _ _ u _ hu ↦ ?_⟩
    refine ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_, ?_⟩
    · simp only [example31System_a_apply]
      exact (PiLp.norm_apply_le u 0).trans (by linarith)
    · simp only [example31System_fInit_apply, abs_zero]
      positivity
    · simp only [example31System_fLast_apply, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, sub_self, abs_zero]
      positivity

/-- Example 3.1 satisfies **H2** on any measurable `I ⊆ [0, ∞)` with nonempty interior for any
valid input family `U` whose inputs are right-continuous and nonzero at each `t₀ ∈ I` (including
inputs equal to `1` near `t₀`). -/
theorem example31System_hasNonvanishingSuperdiagH2
    (U : InputFamily 1) (hU : IsValidInputFamily U) (I : Set ℝ)
    (hI_meas : MeasurableSet I) (hI_int : (interior I).Nonempty) (hI0 : I ⊆ Ici 0)
    (hU_rc : ∀ t₀ ∈ I, ∃ δ > 0, ∀ τ ∈ Ioo t₀ (t₀ + δ), ∀ u ∈ U t₀ τ,
      u t₀ 0 ≠ 0 ∧ ContinuousWithinAt (fun s ↦ u s 0) (Ici t₀) t₀) :
    HasNonvanishingSuperdiagH2 example31System U I := by
  refine ⟨hI_meas, hI_int, hI0, fun t₀ ht₀ ↦ ?_⟩
  obtain ⟨δ, hδ, hU_t₀⟩ := hU_rc t₀ ht₀
  refine ⟨δ, hδ, fun τ hτ u hu y _ ↦ ?_⟩
  obtain ⟨hu0, hu_cont⟩ := hU_t₀ τ hτ u hu
  have hu_bm : IsBoundedMeasurableOn u t₀ τ := hU.2.1 t₀ τ u (hI0 ht₀) hτ.1 hu
  refine ⟨fun _ _ ↦ hu0, fun _ ↦ u t₀ 0, fun _ _ ↦ hu0, fun _ _ ↦ ?_⟩
  simp only [isRightLebesguePointAt_def, example31System_a_apply]
  have hu_meas : ∀ᶠ t in 𝓝[>] t₀,
      AEStronglyMeasurable (fun s ↦ |u s 0 - u t₀ 0|) (volume.restrict (Ioc t₀ t)) := by
    filter_upwards [Ioo_mem_nhdsGT hτ.1] with t ht
    have hcont_eval : Continuous (fun v : EuclideanSpace ℝ (Fin 1) ↦ |v 0 - u t₀ 0|) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).sub continuous_const).abs
    exact hcont_eval.comp_aestronglyMeasurable
      (hu_bm.1.mono_measure (Measure.restrict_mono
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (le_of_lt ht.2))) le_rfl))
  refine tendsto_right_average_of_tendsto_nhdsGT (fun _ ↦ abs_nonneg _) ?_ hu_meas
  have hlim : Tendsto (fun s ↦ u s 0 - u t₀ 0) (𝓝[>] t₀) (𝓝 0) := by
    have h1 : Tendsto (fun s ↦ u s 0) (𝓝[>] t₀) (𝓝 (u t₀ 0)) :=
      hu_cont.tendsto.mono_left (nhdsWithin_mono t₀ Ioi_subset_Ici_self)
    simpa using h1.sub_const (u t₀ 0)
  simpa using hlim.abs

/-- **Example 3.1 (lines 421–444):**
For the planar triangular system `ẋ₁ = x₂ u`, `ẋ₂ = x₁ - x₂³`, `y = x₁`:
1. Over any measurable `I ⊆ [0, ∞)` with nonempty interior and any valid input family `U` whose
   inputs are right-continuous and nonzero at each `t₀ ∈ I` (e.g., `u(t) = 1` near `t₀`,
   strengthening line 425's nonzero `L_∞` inputs to match repaired **H2**), the approximate SEDP is
   solvable and the system is observable on a dense subset `I_hat ⊆ I`.
2. For initial condition `x(0) = (2, 0)` on `[0, T]` (`T > 0`), given closed-loop trajectories
   `x` and `x̂_ν` on `[0, T]` (taking trajectory existence `hxHat` as an explicit hypothesis rather
   than proving global forward completeness; concrete `[0, 1]` existence is proved in
   `example_3_1_nonvacuous`) and any convergent sequence of initial-state estimates
   `ξ_ν → (2, 0)`, `x̂_ν(·; 0, ξ_ν, u)` converges uniformly on `[0, T]` to `x(·; 0, (2, 0), u)`. -/
theorem example_3_1
    (U : InputFamily 1) (hU : IsValidInputFamily U) (I : Set ℝ)
    (hI_meas : MeasurableSet I) (hI_int : (interior I).Nonempty) (hI0 : I ⊆ Ici 0)
    (hU_rc : ∀ t₀ ∈ I, ∃ δ > 0, ∀ τ ∈ Ioo t₀ (t₀ + δ), ∀ u ∈ U t₀ τ,
      u t₀ 0 ≠ 0 ∧ ContinuousWithinAt (fun s ↦ u s 0) (Ici t₀) t₀)
    {T : ℝ} (hT : 0 < T)
    {u : ℝ → EuclideanSpace ℝ (Fin 1)} {y : ℝ → EuclideanSpace ℝ (Fin 1)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    {ξ : ℕ → EuclideanSpace ℝ (Fin 2)} {xHat : ℕ → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : IsBoundedMeasurableOn u 0 T) (hy : IsBoundedMeasurableOn y 0 T)
    (hx : IsClosedLoopTrajectory example31System.toNonlinearControlSystem 0 T
      ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2, 0]) u y x)
    (hxHat : ∀ ν : ℕ, IsClosedLoopTrajectory example31System.toNonlinearControlSystem 0 T
      (ξ ν) u y (xHat ν))
    (hξ : Tendsto ξ atTop (𝓝 ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2, 0]))) :
    (∃ I_hat ⊆ I, I ⊆ closure I_hat ∧
      IsApproxSEDPSolvableOver example31System.toNonlinearControlSystem U I_hat ∧
      IsObservableOver example31System.toNonlinearControlSystem U I_hat) ∧
    Tendsto (fun ν ↦ supNormOn (fun s ↦ xHat ν s - x s) 0 T) atTop (𝓝 0) :=
  ⟨proposition_3_1 example31System example31System_hasTriangularRegularityH1 U hU I
      (example31System_hasNonvanishingSuperdiagH2 U hU I hI_meas hI_int hI0 hU_rc),
    uniform_traj_approx_of_approxSEDP example31System.toNonlinearControlSystem
      example31System_hasTriangularRegularityH1.isCaratheodoryRegular
      le_rfl (le_of_lt hT) hy hu hx hxHat hξ⟩

end Example31

end Papers.arxiv_1803_08386
