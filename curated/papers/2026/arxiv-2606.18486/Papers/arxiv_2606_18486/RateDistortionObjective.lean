module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Baris Basaran, "Rendering
   Separoid Information: Rate-Distortion Reconstruction of Convex Apartness Scenes",
   arXiv:2606.18486 (v1), https://arxiv.org/abs/2606.18486v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18486.Distortion
public import Papers.arxiv_2606_18486.SupportChannel
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Differentiable Separation Channel, Geometry Rate, and Full Reconstruction Objective

Formalizes Sections 6 and 7 (`sec:rate`, `sec:objective`) of *Rendering Separoid Information:
Rate--Distortion Reconstruction of Convex Apartness Scenes* (`arXiv:2606.18486v1`):

1. **Smooth max margin (`softMaxMargin`, Equation `eq:softsep`)**: log-sum-exp approximation
   `Δ = τ log ∑_ℓ exp(s_ℓ / τ)`, sandwich bounds
   `max_ℓ s_ℓ ≤ Δ ≤ max_ℓ s_ℓ + τ log L` for `τ > 0`, and zero-temperature convergence
   `Δ → max_ℓ s_ℓ` as `τ → 0⁺` (`tendsto_softMaxMargin_zero`).
2. **Softmax directional distribution and directional entropy (`directionDistribution`,
   `directionPMF`, `directionalEntropy`, Equations `eq:softsep`, `eq:hdir`)**:
   probability mass function `p(ℓ) = exp(s_ℓ / τ) / ∑_k exp(s_k / τ)` and Shannon entropy bounds
   `0 ≤ H_dir ≤ log L`.
3. **Geometry rate (`coordinateRate`, `turningAngle`, `turningAngleProfileEntropy`,
   `geometryRate`, Equation `eq:rate`)**: quantised vertex-coordinate code length
   `∑_{e,j} log(1 + ‖v_{e,j}‖^2 / Δ_q^2)` plus normalized boundary turning-angle entropy
   `∑_e H(κ_e)`, together with non-negativity.
4. **Separation loss (`separationLoss`, Equation `eq:lsep`), certificate loss
   (`certificateLoss`), viewpoint robustness (`viewpointRobustness`, Equation `eq:rview`),
   graphics regularity (`graphicsRegularity`), and full objective (`fullObjective`,
   Equation `eq:objective`)**: non-negativity of all objective terms and exact zero-loss
   characterization of `separationLoss`.

## Main declarations

* `Papers.arxiv_2606_18486.softMaxMargin`,
  `Papers.arxiv_2606_18486.finset_sup'_le_softMaxMargin`,
  `Papers.arxiv_2606_18486.softMaxMargin_le_finset_sup'_add`,
  `Papers.arxiv_2606_18486.tendsto_softMaxMargin_zero`.
* `Papers.arxiv_2606_18486.directionDistribution`, `Papers.arxiv_2606_18486.directionPMF`,
  `Papers.arxiv_2606_18486.directionalEntropy`,
  `Papers.arxiv_2606_18486.directionalEntropy_nonneg`,
  `Papers.arxiv_2606_18486.directionalEntropy_le_log`.
* `Papers.arxiv_2606_18486.coordinateRate`, `Papers.arxiv_2606_18486.turningAngle`,
  `Papers.arxiv_2606_18486.turningAngleProfileEntropy`, `Papers.arxiv_2606_18486.geometryRate`.
* `Papers.arxiv_2606_18486.separationLoss`, `Papers.arxiv_2606_18486.separationLoss_nonneg`,
  `Papers.arxiv_2606_18486.separationLoss_eq_zero_iff`.
* `Papers.arxiv_2606_18486.certificateLoss`, `Papers.arxiv_2606_18486.viewpointRobustness`,
  `Papers.arxiv_2606_18486.graphicsRegularity`, `Papers.arxiv_2606_18486.fullObjective`,
  `Papers.arxiv_2606_18486.fullObjective_nonneg`.

## Source correspondence

* `main.tex` (`arXiv:2606.18486v1`), Sections 6 and 7,
  Equations `\label{eq:rate}`, and `\label{eq:objective}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_18486

section SoftMaxAndDirectionalEntropy

/-- Log-sum-exp smooth maximum margin `τ * log (∑_ℓ exp(s ℓ / τ))` across `L` directions. -/
@[expose] noncomputable def softMaxMargin {L : ℕ} (s : Fin L → ℝ) (τ : ℝ) : ℝ :=
  τ * Real.log (∑ l : Fin L, Real.exp (s l / τ))

/-- Definitional unfolding of `softMaxMargin`. -/
theorem softMaxMargin_def {L : ℕ} (s : Fin L → ℝ) (τ : ℝ) :
    softMaxMargin s τ = τ * Real.log (∑ l : Fin L, Real.exp (s l / τ)) :=
  rfl

private lemma sum_exp_div_pos {L : ℕ} [NeZero L] (s : Fin L → ℝ) (τ : ℝ) :
    0 < ∑ l : Fin L, Real.exp (s l / τ) :=
  Finset.sum_pos (fun l _ ↦ Real.exp_pos (s l / τ)) Finset.univ_nonempty

/-- For `0 < τ`, the hard maximum `sup' s` is bounded above by `softMaxMargin s τ`. -/
theorem finset_sup'_le_softMaxMargin {L : ℕ} [NeZero L] (s : Fin L → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    Finset.univ.sup' Finset.univ_nonempty s ≤ softMaxMargin s τ := by
  obtain ⟨l₀, _, hl₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty s
  have hle_sum : Real.exp (s l₀ / τ) ≤ ∑ l : Fin L, Real.exp (s l / τ) :=
    Finset.single_le_sum (f := fun l : Fin L ↦ Real.exp (s l / τ))
      (fun l _ ↦ (Real.exp_pos _).le) (Finset.mem_univ l₀)
  have hlog : s l₀ / τ ≤ Real.log (∑ l : Fin L, Real.exp (s l / τ)) := by
    rw [← Real.log_exp (s l₀ / τ)]
    exact Real.log_le_log (Real.exp_pos _) hle_sum
  have hmul : s l₀ ≤ τ * Real.log (∑ l : Fin L, Real.exp (s l / τ)) := by
    have := mul_le_mul_of_nonneg_left hlog hτ.le
    rwa [mul_div_cancel₀ _ hτ.ne'] at this
  rw [hl₀, softMaxMargin_def]
  exact hmul

/-- For `0 < τ`, `softMaxMargin s τ` exceeds the hard maximum `sup' s` by at most `τ * log L`. -/
theorem softMaxMargin_le_finset_sup'_add {L : ℕ} [NeZero L] (s : Fin L → ℝ) {τ : ℝ}
    (hτ : 0 < τ) :
    softMaxMargin s τ ≤ Finset.univ.sup' Finset.univ_nonempty s + τ * Real.log L := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty s
  have hsum_le : ∑ l : Fin L, Real.exp (s l / τ) ≤ (L : ℝ) * Real.exp (M / τ) := by
    calc
      ∑ l : Fin L, Real.exp (s l / τ) ≤ ∑ _l : Fin L, Real.exp (M / τ) := by
        refine Finset.sum_le_sum fun l _ ↦ Real.exp_le_exp.mpr ?_
        exact div_le_div_of_nonneg_right (Finset.le_sup' s (Finset.mem_univ l)) hτ.le
      _ = (L : ℝ) * Real.exp (M / τ) := by
        simp [Finset.sum_const, Fintype.card_fin]
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hlog : Real.log (∑ l : Fin L, Real.exp (s l / τ)) ≤ Real.log L + M / τ := by
    calc
      Real.log (∑ l : Fin L, Real.exp (s l / τ)) ≤ Real.log ((L : ℝ) * Real.exp (M / τ)) :=
        Real.log_le_log (sum_exp_div_pos s τ) hsum_le
      _ = Real.log L + Real.log (Real.exp (M / τ)) :=
        Real.log_mul hL_pos.ne' (Real.exp_pos _).ne'
      _ = Real.log L + M / τ := by rw [Real.log_exp]
  rw [softMaxMargin_def]
  calc
    τ * Real.log (∑ l : Fin L, Real.exp (s l / τ)) ≤ τ * (Real.log L + M / τ) :=
      mul_le_mul_of_nonneg_left hlog hτ.le
    _ = M + τ * Real.log L := by
      rw [mul_add, mul_div_cancel₀ _ hτ.ne', add_comm]

/-- Zero-temperature limit: as `τ → 0⁺`, `softMaxMargin s τ` converges to the maximum margin
`sup' s`. -/
theorem tendsto_softMaxMargin_zero {L : ℕ} [NeZero L] (s : Fin L → ℝ) :
    Filter.Tendsto (softMaxMargin s) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Finset.univ.sup' Finset.univ_nonempty s)) := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty s
  have hlower :
      ∀ᶠ τ : ℝ in nhdsWithin 0 (Set.Ioi 0), M ≤ softMaxMargin s τ :=
    Filter.Eventually.mono self_mem_nhdsWithin fun _ hτ ↦ finset_sup'_le_softMaxMargin s hτ
  have hupper :
      ∀ᶠ τ : ℝ in nhdsWithin 0 (Set.Ioi 0), softMaxMargin s τ ≤ M + τ * Real.log L :=
    Filter.Eventually.mono self_mem_nhdsWithin fun _ hτ ↦ softMaxMargin_le_finset_sup'_add s hτ
  have ht_upper :
      Filter.Tendsto (fun τ : ℝ ↦ M + τ * Real.log L) (nhdsWithin 0 (Set.Ioi 0)) (nhds M) := by
    have hcont : Continuous (fun τ : ℝ ↦ M + τ * Real.log L) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_upper hlower hupper

/-- Softmax directional weight `exp(s ℓ / τ) / ∑_k exp(s k / τ)` across `L` directions. -/
noncomputable def directionDistribution {L : ℕ} (s : Fin L → ℝ) (τ : ℝ)
    (l : Fin L) : ℝ :=
  Real.exp (s l / τ) / ∑ k : Fin L, Real.exp (s k / τ)

/-- Every softmax directional weight is strictly positive. -/
theorem directionDistribution_pos {L : ℕ} [NeZero L] (s : Fin L → ℝ) (τ : ℝ) (l : Fin L) :
    0 < directionDistribution s τ l :=
  div_pos (Real.exp_pos _) (sum_exp_div_pos s τ)

/-- Every softmax directional weight is non-negative. -/
theorem directionDistribution_nonneg {L : ℕ} [NeZero L] (s : Fin L → ℝ) (τ : ℝ) (l : Fin L) :
    0 ≤ directionDistribution s τ l :=
  (directionDistribution_pos s τ l).le

/-- The softmax directional weights sum to `1`. -/
theorem sum_directionDistribution {L : ℕ} [NeZero L] (s : Fin L → ℝ) (τ : ℝ) :
    ∑ l : Fin L, directionDistribution s τ l = 1 := by
  simp only [directionDistribution, ← Finset.sum_div]
  exact div_self (sum_exp_div_pos s τ).ne'

/-- The softmax directional weights bundled as a probability mass function `PMF (Fin L)`. -/
noncomputable def directionPMF {L : ℕ} [NeZero L] (s : Fin L → ℝ) (τ : ℝ) : PMF (Fin L) :=
  PMF.ofFintype (fun l ↦ ENNReal.ofReal (directionDistribution s τ l)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ ↦ directionDistribution_nonneg s τ l),
      sum_directionDistribution, ENNReal.ofReal_one])

/-- Pointwise evaluation of `(directionPMF s τ l).toReal`. -/
@[simp]
theorem directionPMF_apply_toReal {L : ℕ} [NeZero L] (s : Fin L → ℝ) (τ : ℝ) (l : Fin L) :
    (directionPMF s τ l).toReal = directionDistribution s τ l := by
  simp [directionPMF, ENNReal.toReal_ofReal (directionDistribution_nonneg s τ l)]

/-- Shannon entropy `H_dir(s, τ) = -∑_ℓ p(ℓ) log p(ℓ)` of the softmax direction distribution. -/
noncomputable def directionalEntropy {L : ℕ} [NeZero L] (s : Fin L → ℝ) (τ : ℝ) : ℝ :=
  InformationTheory.pmfShannonEntropyReal (directionPMF s τ)

/-- Explicit sum formula for `directionalEntropy`. -/
theorem directionalEntropy_eq_sum {L : ℕ} [NeZero L] (s : Fin L → ℝ) (τ : ℝ) :
    directionalEntropy s τ =
      -∑ l : Fin L, directionDistribution s τ l * Real.log (directionDistribution s τ l) := by
  simp [directionalEntropy, InformationTheory.pmfShannonEntropyReal_def, Real.negMulLog,
    Finset.sum_neg_distrib]

/-- Directional entropy is non-negative. -/
theorem directionalEntropy_nonneg {L : ℕ} [NeZero L] (s : Fin L → ℝ) (τ : ℝ) :
    0 ≤ directionalEntropy s τ :=
  InformationTheory.pmfShannonEntropyReal_nonneg (directionPMF s τ)

/-- Directional entropy is bounded above by `Real.log L`. -/
theorem directionalEntropy_le_log {L : ℕ} [NeZero L] (s : Fin L → ℝ) (τ : ℝ) :
    directionalEntropy s τ ≤ Real.log L := by
  rw [directionalEntropy]
  simpa [Fintype.card_fin] using
    InformationTheory.pmfShannonEntropyReal_le_log_card (directionPMF s τ)

end SoftMaxAndDirectionalEntropy

section GeometryRate

/-- Quantised vertex-coordinate code length `∑_{e,j} log(1 + ‖V e j‖^2 / delta_q^2)`. -/
noncomputable def coordinateRate {E J : Type*} {d : ℕ} [Fintype E] [Fintype J]
    (V : PolytopeScene E J d) (delta_q : ℝ) : ℝ :=
  ∑ e : E, ∑ j : J, Real.log (1 + ‖V e j‖ ^ 2 / delta_q ^ 2)

/-- Quantised coordinate rate is non-negative for every scene and quantisation step. -/
theorem coordinateRate_nonneg {E J : Type*} {d : ℕ} [Fintype E] [Fintype J]
    (V : PolytopeScene E J d) (delta_q : ℝ) :
    0 ≤ coordinateRate V delta_q := by
  refine Finset.sum_nonneg fun e _ ↦ Finset.sum_nonneg fun j _ ↦ Real.log_nonneg ?_
  have hnonneg : 0 ≤ ‖V e j‖ ^ 2 / delta_q ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith

/-- Discrete exterior turning angle between consecutive edges at vertex `j : Fin m` of a
closed polygonal boundary `v : Fin m → ℝ^d`. -/
noncomputable def turningAngle {d m : ℕ} [NeZero m]
    (v : Fin m → EuclideanSpace ℝ (Fin d)) (j : Fin m) : ℝ :=
  InnerProductGeometry.angle (v (j + 1) - v j) (v j - v (j - 1))

/-- Boundary-curvature Shannon entropy `-∑_j p_{e,j} log p_{e,j}` of site `e`, where
`p_{e,j} = |κ_{e,j}| / ∑_i |κ_{e,i}|` is the normalized turning-angle profile. -/
noncomputable def turningAngleProfileEntropy {E : Type*} {d m : ℕ} [NeZero m]
    (V : PolytopeScene E (Fin m) d) (e : E) : ℝ :=
  ∑ j : Fin m,
    Real.negMulLog (|turningAngle (V e) j| / ∑ i : Fin m, |turningAngle (V e) i|)

/-- Turning-angle profile entropy is non-negative for every site `e`. -/
theorem turningAngleProfileEntropy_nonneg {E : Type*} {d m : ℕ} [NeZero m]
    (V : PolytopeScene E (Fin m) d) (e : E) :
    0 ≤ turningAngleProfileEntropy V e := by
  let S : ℝ := ∑ i : Fin m, |turningAngle (V e) i|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine Finset.sum_nonneg fun j _ ↦ Real.negMulLog_nonneg ?_ ?_
  · exact div_nonneg (abs_nonneg _) hS
  · exact div_le_one_of_le₀
      (Finset.single_le_sum (f := fun i : Fin m ↦ |turningAngle (V e) i|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)) hS

/-- Total geometry rate `R(V) = coordinateRate V delta_q + ∑_e turningAngleProfileEntropy V e`. -/
noncomputable def geometryRate {E : Type*} {d m : ℕ} [Fintype E] [NeZero m]
    (V : PolytopeScene E (Fin m) d) (delta_q : ℝ) : ℝ :=
  coordinateRate V delta_q + ∑ e : E, turningAngleProfileEntropy V e

/-- Geometry rate is non-negative. -/
theorem geometryRate_nonneg {E : Type*} {d m : ℕ} [Fintype E] [NeZero m]
    (V : PolytopeScene E (Fin m) d) (delta_q : ℝ) :
    0 ≤ geometryRate V delta_q :=
  add_nonneg (coordinateRate_nonneg V delta_q)
    (Finset.sum_nonneg fun e _ ↦ turningAngleProfileEntropy_nonneg V e)

end GeometryRate

section ObjectiveAndLosses

/-- Smooth separation loss over all disjoint non-empty site pairs `(A, B) ∈ D(E)` with target
margin `γ` and smoothing temperature `τ`. -/
noncomputable def separationLoss {E J : Type*} {d L : ℕ} [Fintype E] [DecidableEq E]
    [Fintype J] [Nonempty J]
    (tbl : ApartnessTable E) (V : PolytopeScene E J d)
    (u : Fin L → EuclideanSpace ℝ (Fin d)) (τ γ : ℝ) : ℝ :=
  ∑ p ∈ (disjointPairs E).attach,
    let hA := (mem_disjointPairs_iff.mp p.2).1
    let hB := (mem_disjointPairs_iff.mp p.2).2.1
    let delta := softMaxMargin (fun l ↦ signedMargin V hA hB (u l)) τ
    if tbl.bit p.1.1 p.1.2 = true then
      (max 0 (γ - delta)) ^ 2
    else
      (max 0 delta) ^ 2

/-- Smooth separation loss is non-negative. -/
theorem separationLoss_nonneg {E J : Type*} {d L : ℕ} [Fintype E] [DecidableEq E]
    [Fintype J] [Nonempty J]
    (tbl : ApartnessTable E) (V : PolytopeScene E J d)
    (u : Fin L → EuclideanSpace ℝ (Fin d)) (τ γ : ℝ) :
    0 ≤ separationLoss tbl V u τ γ := by
  refine Finset.sum_nonneg fun p _ ↦ ?_
  dsimp only
  split_ifs <;> exact sq_nonneg _

/-- Zero-loss characterization of `separationLoss`: `separationLoss tbl V u τ γ = 0` if and only
if every separated pair `(A, B)` has smooth margin `Δ_{A,B} ≥ γ` and every crossing pair `(A, B)`
has smooth margin `Δ_{A,B} ≤ 0`. -/
theorem separationLoss_eq_zero_iff {E J : Type*} {d L : ℕ} [Fintype E] [DecidableEq E]
    [Fintype J] [Nonempty J]
    (tbl : ApartnessTable E) (V : PolytopeScene E J d)
    (u : Fin L → EuclideanSpace ℝ (Fin d)) (τ γ : ℝ) :
    separationLoss tbl V u τ γ = 0 ↔
      ∀ {A B : Finset E} (hAB : (A, B) ∈ disjointPairs E),
        let hA := (mem_disjointPairs_iff.mp hAB).1
        let hB := (mem_disjointPairs_iff.mp hAB).2.1
        let delta := softMaxMargin (fun l ↦ signedMargin V hA hB (u l)) τ
        (tbl.bit A B = true → γ ≤ delta) ∧ (tbl.bit A B = false → delta ≤ 0) := by
  rw [separationLoss, Finset.sum_eq_zero_iff_of_nonneg (fun p _ ↦ by
    change 0 ≤ ite _ _ _; split_ifs <;> exact sq_nonneg _)]
  constructor
  · intro hzero A B hAB
    have hp := hzero ⟨(A, B), hAB⟩ (Finset.mem_attach _ _)
    dsimp only at hp ⊢
    constructor
    · intro htrue
      simp only [htrue, ↓reduceIte, sq_eq_zero_iff, max_eq_left_iff, sub_nonpos] at hp
      exact hp
    · intro hfalse
      have hne : tbl.bit A B ≠ true := by simp [hfalse]
      simp only [hne, Bool.false_eq_true, ↓reduceIte, sq_eq_zero_iff, max_eq_left_iff] at hp
      exact hp
  · intro hall p _
    obtain ⟨htrue, hfalse⟩ := hall p.2
    dsimp only
    by_cases hbit : tbl.bit p.1.1 p.1.2 = true
    · simp only [hbit, ↓reduceIte, sq_eq_zero_iff, max_eq_left_iff, sub_nonpos]
      exact htrue hbit
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte, sq_eq_zero_iff, max_eq_left_iff]
      have hbf : tbl.bit p.1.1 p.1.2 = false := by
        cases hb : tbl.bit p.1.1 p.1.2
        · rfl
        · exact absurd hb hbit
      exact hfalse hbf

/-- Certificate-weighted smooth separation loss over maximal separations `ℳ(Σ)` and minimal
Radon partitions `𝒫(Σ)` using the logical-consequence weights `downWeight` and `upWeight`. -/
noncomputable def certificateLoss {E J : Type*} {d L : ℕ} [Fintype E] [DecidableEq E]
    [Fintype J] [Nonempty J]
    (tbl : ApartnessTable E) (V : PolytopeScene E J d)
    (u : Fin L → EuclideanSpace ℝ (Fin d)) (τ γ : ℝ) : ℝ :=
  (∑ p ∈ (disjointPairs E).attach.filter fun p ↦ p.1 ∈ maximalSeparations tbl,
      let hA := (mem_disjointPairs_iff.mp p.2).1
      let hB := (mem_disjointPairs_iff.mp p.2).2.1
      let delta := softMaxMargin (fun l ↦ signedMargin V hA hB (u l)) τ
      (downWeight p.1.1 p.1.2 : ℝ) * (max 0 (γ - delta)) ^ 2) +
  (∑ p ∈ (disjointPairs E).attach.filter fun p ↦ p.1 ∈ minimalRadonPartitions tbl,
      let hA := (mem_disjointPairs_iff.mp p.2).1
      let hB := (mem_disjointPairs_iff.mp p.2).2.1
      let delta := softMaxMargin (fun l ↦ signedMargin V hA hB (u l)) τ
      (upWeight E p.1.1 p.1.2 : ℝ) * (max 0 delta) ^ 2)

/-- Certificate-weighted separation loss is non-negative. -/
theorem certificateLoss_nonneg {E J : Type*} {d L : ℕ} [Fintype E] [DecidableEq E]
    [Fintype J] [Nonempty J]
    (tbl : ApartnessTable E) (V : PolytopeScene E J d)
    (u : Fin L → EuclideanSpace ℝ (Fin d)) (τ γ : ℝ) :
    0 ≤ certificateLoss tbl V u τ γ := by
  dsimp only [certificateLoss]
  refine add_nonneg (Finset.sum_nonneg fun p _ ↦ ?_) (Finset.sum_nonneg fun p _ ↦ ?_)
  · exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  · exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- Logistic sigmoid function `(1 + exp(-z))⁻¹`. -/
noncomputable def logisticSigmoid (z : ℝ) : ℝ :=
  (1 + Real.exp (-z))⁻¹

/-- The logistic sigmoid takes strictly positive values. -/
theorem logisticSigmoid_pos (z : ℝ) : 0 < logisticSigmoid z :=
  inv_pos.mpr (by linarith [Real.exp_pos (-z)])

/-- The logistic sigmoid is bounded above by `1`. -/
theorem logisticSigmoid_le_one (z : ℝ) : logisticSigmoid z ≤ 1 := by
  rw [logisticSigmoid]
  exact inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (-z)])

/-- Viewpoint robustness penalty `R_view(V)` encouraging wide witnessing cones across sampled
directions for every separated pair `(A, B)`. -/
noncomputable def viewpointRobustness {E J : Type*} {d L : ℕ} [Fintype E] [DecidableEq E]
    [Fintype J] [Nonempty J]
    (tbl : ApartnessTable E) (V : PolytopeScene E J d)
    (u : Fin L → EuclideanSpace ℝ (Fin d)) (τ_C : ℝ) : ℝ :=
  ∑ p ∈ (disjointPairs E).attach.filter fun p ↦ tbl.bit p.1.1 p.1.2 = true,
    let hA := (mem_disjointPairs_iff.mp p.2).1
    let hB := (mem_disjointPairs_iff.mp p.2).2.1
    1 - (1 / (L : ℝ)) * ∑ l : Fin L, logisticSigmoid (signedMargin V hA hB (u l) / τ_C)

/-- Viewpoint robustness penalty is non-negative. -/
theorem viewpointRobustness_nonneg {E J : Type*} {d L : ℕ} [Fintype E] [DecidableEq E]
    [Fintype J] [Nonempty J] [NeZero L]
    (tbl : ApartnessTable E) (V : PolytopeScene E J d)
    (u : Fin L → EuclideanSpace ℝ (Fin d)) (τ_C : ℝ) :
    0 ≤ viewpointRobustness tbl V u τ_C := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  dsimp only [viewpointRobustness]
  refine Finset.sum_nonneg fun p _ ↦ ?_
  have hsum :
      ∑ l : Fin L, logisticSigmoid
        (signedMargin V (mem_disjointPairs_iff.mp p.2).1
          (mem_disjointPairs_iff.mp p.2).2.1 (u l) / τ_C) ≤ (L : ℝ) := by
    calc
      ∑ l : Fin L, logisticSigmoid
          (signedMargin V (mem_disjointPairs_iff.mp p.2).1
            (mem_disjointPairs_iff.mp p.2).2.1 (u l) / τ_C) ≤
          ∑ _l : Fin L, (1 : ℝ) :=
        Finset.sum_le_sum fun l _ ↦ logisticSigmoid_le_one _
      _ = (L : ℝ) := by simp [Finset.sum_const, Fintype.card_fin]
  have havg :
      (1 / (L : ℝ)) * ∑ l : Fin L, logisticSigmoid
        (signedMargin V (mem_disjointPairs_iff.mp p.2).1
          (mem_disjointPairs_iff.mp p.2).2.1 (u l) / τ_C) ≤ 1 := by
    calc
      (1 / (L : ℝ)) * ∑ l : Fin L, logisticSigmoid
          (signedMargin V (mem_disjointPairs_iff.mp p.2).1
            (mem_disjointPairs_iff.mp p.2).2.1 (u l) / τ_C) ≤
          (1 / (L : ℝ)) * (L : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := one_div_mul_cancel hL_pos.ne'
  linarith

/-- Vertex centroid `(1 / |J|) • ∑_j V e j` of site `e`. -/
noncomputable def siteCentroid {E J : Type*} {d : ℕ} [Fintype J]
    (V : PolytopeScene E J d) (e : E) : EuclideanSpace ℝ (Fin d) :=
  (1 / (Fintype.card J : ℝ)) • ∑ j : J, V e j

/-- Squared coefficient of variation of vertex radii about the centroid of site `e`. -/
noncomputable def siteRadiusSqCV {E J : Type*} {d : ℕ} [Fintype J]
    (V : PolytopeScene E J d) (e : E) : ℝ :=
  let c := siteCentroid V e
  let meanR := (1 / (Fintype.card J : ℝ)) * ∑ j : J, ‖V e j - c‖
  let varR := (1 / (Fintype.card J : ℝ)) * ∑ j : J, (‖V e j - c‖ - meanR) ^ 2
  varR / meanR ^ 2

/-- Graphics regularity shape prior `G(V)` summing the squared coefficient of variation of
vertex radii about each site's centroid. -/
noncomputable def graphicsRegularity {E J : Type*} {d : ℕ} [Fintype E] [Fintype J]
    (V : PolytopeScene E J d) : ℝ :=
  ∑ e : E, siteRadiusSqCV V e

/-- Graphics regularity shape prior is non-negative. -/
theorem graphicsRegularity_nonneg {E J : Type*} {d : ℕ} [Fintype E] [Fintype J]
    (V : PolytopeScene E J d) :
    0 ≤ graphicsRegularity V := by
  refine Finset.sum_nonneg fun e _ ↦ ?_
  dsimp only [siteRadiusSqCV]
  refine div_nonneg ?_ (sq_nonneg _)
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)

/-- Full rate--distortion--regularity reconstruction objective `𝒥` combining separation loss,
certificate loss, geometry rate, graphics regularity, and viewpoint robustness. -/
noncomputable def fullObjective {E : Type*} {d L m : ℕ} [Fintype E] [DecidableEq E]
    [NeZero m]
    (tbl : ApartnessTable E) (V : PolytopeScene E (Fin m) d)
    (u : Fin L → EuclideanSpace ℝ (Fin d))
    (τ τ_C γ delta_q w_sep w_cert lambda_R lambda_G lambda_C : ℝ) : ℝ :=
  w_sep * separationLoss tbl V u τ γ +
  w_cert * certificateLoss tbl V u τ γ +
  lambda_R * geometryRate V delta_q +
  lambda_G * graphicsRegularity V +
  lambda_C * viewpointRobustness tbl V u τ_C

/-- For non-negative objective weights, the full reconstruction objective is non-negative. -/
theorem fullObjective_nonneg {E : Type*} {d L m : ℕ} [Fintype E] [DecidableEq E]
    [NeZero L] [NeZero m]
    (tbl : ApartnessTable E) (V : PolytopeScene E (Fin m) d)
    (u : Fin L → EuclideanSpace ℝ (Fin d))
    (τ τ_C γ delta_q w_sep w_cert lambda_R lambda_G lambda_C : ℝ)
    (hw_sep : 0 ≤ w_sep) (hw_cert : 0 ≤ w_cert)
    (hR : 0 ≤ lambda_R) (hG : 0 ≤ lambda_G) (hC : 0 ≤ lambda_C) :
    0 ≤ fullObjective tbl V u τ τ_C γ delta_q w_sep w_cert lambda_R lambda_G lambda_C := by
  dsimp only [fullObjective]
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_
  · exact mul_nonneg hw_sep (separationLoss_nonneg tbl V u τ γ)
  · exact mul_nonneg hw_cert (certificateLoss_nonneg tbl V u τ γ)
  · exact mul_nonneg hR (geometryRate_nonneg V delta_q)
  · exact mul_nonneg hG (graphicsRegularity_nonneg V)
  · exact mul_nonneg hC (viewpointRobustness_nonneg tbl V u τ_C)

end ObjectiveAndLosses

end Papers.arxiv_2606_18486
