module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengyu Zhao, Xi Chen, Xin Yuan, Shirin
   Jalali, "Untrained Neural Nets for Snapshot Compressive Imaging: Theory and Algorithms",
   arXiv:2406.03694 (v1), https://arxiv.org/abs/2406.03694. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2406_03694.Basic
public import Papers.arxiv_2406_03694.Concentration
public import Papers.arxiv_2406_03694.Noiseless
public import Papers.arxiv_2406_03694.NoisyBounds
public import Papers.arxiv_2406_03694.NoisyMaskOpt

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Real
import Papers.arxiv_2406_03694.Estimates
import Papers.arxiv_2406_03694.NoisyCore

/-!
# Intended-Domain Joint Non-Vacuity Witnesses and Source Discrepancy Counterexamples

Constructs a concrete non-degenerate multi-frame Snapshot Compressive Imaging setup
($B = 2$ frames, $n = 65536 = 256 \times 256$ pixels per frame, $k = 4$ DIP parameters,
$p = 1/4$, $\sigma_z = 1$, $\rho = 2$, $L = 2$, $\delta = 1/2$) on the canonical
Bernoulli-Gaussian product probability space and proves that **all** hypotheses of `DipHypothesis`,
`noiseless_recovery_bound`, `noiseless_frame_bound_corollary`, `noiseless_bound_minimized_lt_half`,
`noisy_recovery_bound`, `noisy_frame_average_recovery_bound`, `noisyUpperBound_minimized_lt_half`,
and `noisyFrameAvgUpperBound_gt_at_one` hold simultaneously on this single object, with strictly
positive high-probability recovery guarantees ($> 3/4$).

Also provides compiling counterexamples on genuine carriers for each mathematical statement or
proof-step discrepancy documented in `README.md#formalization-notes`.

## Main declarations

* `SciSampleSpace`, `sciProductMeasure`, `witnessSignal`, `witnessGenerator`,
  `witnessDipMinimizer`: concrete multi-frame Bernoulli-Gaussian probability space, signal,
  4-parameter Lipschitz generator, and closed-form DIP-SCI minimizer.
* `intended_domain_joint_witness`: joint satisfiability of `DipHypothesis` and all noiseless and
  noisy DIP-SCI recovery and mask-optimization theorems at $B = 2, n = 65536, k = 4$.
* `errata_thm1_unscaled_dip_counterexample`: counterexample to the unscaled $\frac{1}{nB}$ DIP
  distortion hypothesis in Theorem 3.1.
* `errata_cor1_2_lhs_scaling_counterexample`: counterexample to the $\frac{1}{\sqrt{n}}$ (missing
  $\sqrt{B}$) left-hand side scaling in Corollary 3.2.
* `errata_cor1_1_boundary_counterexamples`: counterexamples at $\delta = 0$ and $\rho = L = 0$
  showing necessity of $\delta > 0$ and $\rho > 0 \lor L > 0$ in Corollary 3.3 and
  Corollary 3.6, plus constant behavior of `noisyFrameAvgUpperBound` at
  $\delta = \rho = \sigma_z = 0$.
* `errata_cor1_1_deriv_typo_counterexample`: discrepancy between the printed $-1.5$ exponent (and
  missing $1/2$) in Section 6.3 and the true derivative of $\delta\sqrt{1 + Bp/(1-p)}$.
* `errata_chiSquared_wrong_df_counterexample`: counterexample when $m \neq n$ in
  Lemma 6.1 (`n = 20, m = 1, t = 1`).
* `errata_noisy_epsZ3_one_rate_counterexample`: proof that $\varepsilon_{z3} = 1$ gives
  $(1 - \ln 2)/2 < 0.3$ (failing $e^{-0.3 n}$), whereas $\varepsilon_{z3} = 2$ succeeds.
* `errata_noisy_square_completion_counterexample`: counterexample to the factor $1 / (2p(1-p))$ in
  place of $2 / (p(1-p))$ when completing the square in Section 6.4.
* `errata_noisy_frame_avg_prefactor_counterexample`: proof that at $n = 3$, the isolated
  noise-cross term in Section 6.5 exceeds the $\sqrt{2}$ prefactor expression, demonstrating why
  the residual $(3 - \sqrt{2})\sqrt{\rho\sigma_z}(\log_2 n)^{-1/4}$ is absorbed into
  `noisyUpsilonSeq` to establish Theorem 3.5 verbatim.

## Source correspondence

Corresponds to `README.md#formalization-notes` and `main.tex`:

* Section 3.2: `SciSampleSpace`, `sciProductMeasure`,
  `witnessSignal`, `witnessGenerator`, `witnessDipMinimizer`, `intended_domain_joint_witness`.
* Section 3.2.1 (Theorem 3.1, Equation (4)):
  `errata_thm1_unscaled_dip_counterexample`.
* Section 3.2.1 (Corollary 3.2): `errata_cor1_2_lhs_scaling_counterexample`.
* Sections 3.2.1–3.2.2 (Corollary 3.3, Corollary 3.6):
  `errata_cor1_1_boundary_counterexamples`.
* Section 6.3: `errata_cor1_1_deriv_typo_counterexample`.
* Section 6.1 (Lemma 6.1): `errata_chiSquared_wrong_df_counterexample`.
* Section 6.4: `errata_noisy_epsZ3_one_rate_counterexample`,
  `errata_noisy_square_completion_counterexample`.
* Section 6.5: `errata_noisy_frame_avg_prefactor_counterexample`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal RealInnerProductSpace unitInterval

namespace Papers.arxiv_2406_03694

/-! ### 1. Concrete Multi-Frame Intended-Domain Joint Witness ($B = 2, n = 65536, k = 4$) -/

section IntendedDomainWitness

/-- Product sample space pairing a binary mask realization `(Fin B × Fin n) → ℝ` with an additive
Gaussian noise realization `Fin n → ℝ`. -/
abbrev SciSampleSpace (B n : ℕ) : Type :=
  ((Fin B × Fin n) → ℝ) × (Fin n → ℝ)

/-- Canonical product probability measure `(∏_{i,j} Bern(p)) × (∏_j N(0, σ_z^2))` on
`SciSampleSpace B n`. -/
def sciProductMeasure (B n : ℕ) (p : unitInterval) (σ_z : ℝ) :
    Measure (SciSampleSpace B n) :=
  (Measure.pi fun _ : Fin B × Fin n ↦ bernoulliMeasure (1 : ℝ) 0 p).prod
    (Measure.pi fun _ : Fin n ↦ gaussianReal 0 (Real.toNNReal (σ_z ^ 2)))

lemma sciProductMeasure_def (B n : ℕ) (p : unitInterval) (σ_z : ℝ) :
    sciProductMeasure B n p σ_z =
      (Measure.pi fun _ : Fin B × Fin n ↦ bernoulliMeasure (1 : ℝ) 0 p).prod
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 (Real.toNNReal (σ_z ^ 2))) := by
  rfl

private lemma sciProductMeasure_props (B n : ℕ) (p : unitInterval) (σ_z : ℝ) :
    let μ := sciProductMeasure B n p σ_z
    let D : Fin B → Fin n → SciSampleSpace B n → ℝ := fun i j ω ↦ ω.1 (i, j)
    let Z : Fin n → SciSampleSpace B n → ℝ := fun j ω ↦ ω.2 j
    iIndepFun (Function.uncurry D) μ ∧
      (∀ i j, HasLaw (D i j) (bernoulliMeasure (1 : ℝ) 0 p) μ) ∧
      iIndepFun Z μ ∧
      (∀ j : Fin n, HasLaw (Z j) (gaussianReal 0 (Real.toNNReal (σ_z ^ 2))) μ) ∧
      IndepFun (fun ω i j ↦ D i j ω) (fun ω j ↦ Z j ω) μ := by
  let μD : Measure ((Fin B × Fin n) → ℝ) :=
    Measure.pi fun _ ↦ bernoulliMeasure (1 : ℝ) 0 p
  let μZ : Measure (Fin n → ℝ) :=
    Measure.pi fun _ ↦ gaussianReal 0 (Real.toNNReal (σ_z ^ 2))
  let μ : Measure (SciSampleSpace B n) := μD.prod μZ
  have hmp_fst : MeasurePreserving Prod.fst μ μD := measurePreserving_fst
  have hmp_snd : MeasurePreserving Prod.snd μ μZ := measurePreserving_snd
  have hD_pi : iIndepFun (fun idx (d : (Fin B × Fin n) → ℝ) ↦ d idx) μD :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hZ_pi : iIndepFun (fun j (z : Fin n → ℝ) ↦ z j) μZ :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hD_indep : iIndepFun (fun idx (ω : SciSampleSpace B n) ↦ ω.1 idx) μ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    have hpre : (⋂ i ∈ S, (fun ω : SciSampleSpace B n ↦ ω.1 i) ⁻¹' sets i) =
        Prod.fst ⁻¹' (⋂ i ∈ S, (fun d : (Fin B × Fin n) → ℝ ↦ d i) ⁻¹' sets i) := by
      ext ω; simp
    have hmeas_inter : MeasurableSet (⋂ i ∈ S, (fun d : (Fin B × Fin n) → ℝ ↦ d i) ⁻¹' sets i) :=
      MeasurableSet.biInter S.countable_toSet fun i hi ↦ (measurable_pi_apply i) (hsets i hi)
    rw [hpre, hmp_fst.measure_preimage hmeas_inter.nullMeasurableSet,
      (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hD_pi) S hsets]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hpi : (fun ω : SciSampleSpace B n ↦ ω.1 i) ⁻¹' sets i =
        Prod.fst ⁻¹' ((fun d : (Fin B × Fin n) → ℝ ↦ d i) ⁻¹' sets i) := rfl
    rw [hpi, hmp_fst.measure_preimage ((measurable_pi_apply i) (hsets i hi)).nullMeasurableSet]
  have hZ_indep : iIndepFun (fun j (ω : SciSampleSpace B n) ↦ ω.2 j) μ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    have hpre : (⋂ j ∈ S, (fun ω : SciSampleSpace B n ↦ ω.2 j) ⁻¹' sets j) =
        Prod.snd ⁻¹' (⋂ j ∈ S, (fun z : Fin n → ℝ ↦ z j) ⁻¹' sets j) := by
      ext ω; simp
    have hmeas_inter : MeasurableSet (⋂ j ∈ S, (fun z : Fin n → ℝ ↦ z j) ⁻¹' sets j) :=
      MeasurableSet.biInter S.countable_toSet fun j hj ↦ (measurable_pi_apply j) (hsets j hj)
    rw [hpre, hmp_snd.measure_preimage hmeas_inter.nullMeasurableSet,
      (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hZ_pi) S hsets]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hpj : (fun ω : SciSampleSpace B n ↦ ω.2 j) ⁻¹' sets j =
        Prod.snd ⁻¹' ((fun z : Fin n → ℝ ↦ z j) ⁻¹' sets j) := rfl
    rw [hpj, hmp_snd.measure_preimage ((measurable_pi_apply j) (hsets j hj)).nullMeasurableSet]
  have hD_law : ∀ i j, HasLaw (fun ω : SciSampleSpace B n ↦ ω.1 (i, j))
      (bernoulliMeasure (1 : ℝ) 0 p) μ := fun i j ↦
    ((measurePreserving_eval _ (i, j)).comp hmp_fst).hasLaw
  have hZ_law : ∀ j : Fin n, HasLaw (fun ω : SciSampleSpace B n ↦ ω.2 j)
      (gaussianReal 0 (Real.toNNReal (σ_z ^ 2))) μ := fun j ↦
    ((measurePreserving_eval _ j).comp hmp_snd).hasLaw
  have hDZ_indep : IndepFun (fun (ω : SciSampleSpace B n) (i : Fin B) (j : Fin n) ↦ ω.1 (i, j))
      (fun (ω : SciSampleSpace B n) (j : Fin n) ↦ ω.2 j) μ := by
    have hcurry : Measurable (fun (d : (Fin B × Fin n) → ℝ) (i : Fin B) (j : Fin n) ↦ d (i, j)) :=
      Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ measurable_pi_apply (i, j)
    exact indepFun_prod hcurry measurable_id
  refine ⟨?_, hD_law, hZ_indep, hZ_law, hDZ_indep⟩
  have huncurry : Function.uncurry (fun (i : Fin B) (j : Fin n) (ω : SciSampleSpace B n) ↦
      ω.1 (i, j)) = fun idx ω ↦ ω.1 idx := by
    ext ⟨i, j⟩ ω; rfl
  rwa [huncurry]

/-- Concrete multi-frame signal `x` with entries `1 / 2` on all pixels of all frames. -/
def witnessSignal (B n : ℕ) : EuclideanSpace ℝ (Fin B × Fin n) :=
  WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)

/-- Concrete `k`-parameter linear generator `g θ = ((1 / k) ∑ r, θ r / √(n B)) • 1` on
`EuclideanSpace ℝ (Fin k)` (`k ≥ 1`), which is Lipschitz and bounded by `1` in `ℓ_∞`. -/
def witnessGenerator (B n k : ℕ) (θ : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin B × Fin n) :=
  WithLp.toLp 2 fun _ ↦ ((k : ℝ)⁻¹ * ∑ r : Fin k, θ r) / √((n : ℝ) * B)

/-- Closed-form global minimizer of `θ ↦ ‖y - sciForward D (witnessGenerator B n k θ)‖` over
`θ ∈ EuclideanSpace.unitCube k = [0, 1]^k` (`1 ≤ k`). -/
def witnessDipMinimizer {B n : ℕ} (k : ℕ) (y : EuclideanSpace ℝ (Fin n))
    (D : Fin B → Fin n → ℝ) : EuclideanSpace ℝ (Fin B × Fin n) :=
  let v := sciForward D (WithLp.toLp 2 fun _ ↦ (1 : ℝ) / √((n : ℝ) * B))
  let t_opt : ℝ :=
    if ‖v‖ = 0 then 0 else max 0 (min 1 (⟪y, v⟫ / ‖v‖ ^ 2))
  witnessGenerator B n k (WithLp.toLp 2 fun _ ↦ t_opt)

private lemma witnessDipMinimizer_isDipSciMinimizer {B n k : ℕ} (hk : 1 ≤ k)
    (y : EuclideanSpace ℝ (Fin n)) (D : Fin B → Fin n → ℝ) :
    IsDipSciMinimizer y D (witnessGenerator B n k) (witnessDipMinimizer k y D) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  let e : EuclideanSpace ℝ (Fin B × Fin n) := WithLp.toLp 2 fun _ ↦ (1 : ℝ) / √((n : ℝ) * B)
  let v : EuclideanSpace ℝ (Fin n) := sciForward D e
  let t_opt : ℝ := if ‖v‖ = 0 then 0 else max 0 (min 1 (⟪y, v⟫ / ‖v‖ ^ 2))
  let θhat : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun _ ↦ t_opt
  have hθhat_mem : θhat ∈ EuclideanSpace.unitCube k := by
    rw [EuclideanSpace.mem_unitCube_iff]
    intro _
    change t_opt ∈ Set.Icc (0 : ℝ) 1
    dsimp [t_opt]
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
  let avg : EuclideanSpace ℝ (Fin k) → ℝ := fun θ ↦ (k : ℝ)⁻¹ * ∑ r : Fin k, θ r
  have havg_θhat : avg θhat = t_opt := by
    dsimp [avg, θhat]
    change (k : ℝ)⁻¹ * ∑ _ : Fin k, t_opt = t_opt
    simp [hk_pos.ne']
  have havg_mem : ∀ θ ∈ EuclideanSpace.unitCube k, avg θ ∈ Set.Icc (0 : ℝ) 1 := by
    intro θ hθ
    have hlow : (0 : ℝ) ≤ ∑ r : Fin k, θ r :=
      Finset.sum_nonneg fun r _ ↦ (EuclideanSpace.mem_unitCube_iff.mp hθ r).1
    have hhigh : ∑ r : Fin k, θ r ≤ k := by
      calc ∑ r : Fin k, θ r ≤ ∑ _ : Fin k, (1 : ℝ) :=
            Finset.sum_le_sum fun r _ ↦ (EuclideanSpace.mem_unitCube_iff.mp hθ r).2
        _ = k := by simp
    refine ⟨by dsimp [avg]; positivity, ?_⟩
    dsimp [avg]
    exact (inv_mul_le_iff₀ hk_pos).mpr (by linarith)
  have hgen_smul : ∀ θ : EuclideanSpace ℝ (Fin k), witnessGenerator B n k θ = (avg θ) • e := by
    intro θ; ext p; simp [witnessGenerator, avg, e, div_eq_mul_inv]
  have hsf_smul : ∀ t : ℝ, sciForward D (t • e) = t • v := by
    intro t; ext j; simp [v, sciForward_apply, mul_left_comm, Finset.mul_sum]
  rw [isDipSciMinimizer_iff]
  refine ⟨θhat, hθhat_mem, rfl, fun θ hθ ↦ ?_⟩
  have ht_mem : avg θ ∈ Set.Icc (0 : ℝ) 1 := havg_mem θ hθ
  have hsq_le : ‖y - sciForward D (witnessGenerator B n k θhat)‖ ^ 2 ≤
      ‖y - sciForward D (witnessGenerator B n k θ)‖ ^ 2 := by
    rw [hgen_smul θhat, hgen_smul θ, havg_θhat, hsf_smul t_opt, hsf_smul (avg θ)]
    by_cases hv0 : ‖v‖ = 0
    · have hvz : v = 0 := norm_eq_zero.mp hv0
      simp [hvz]
    · have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_ne_zero hv0
      have ht_opt_eq : t_opt = max 0 (min 1 (⟪y, v⟫ / ‖v‖ ^ 2)) :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hv0
      let c : ℝ := ⟪y, v⟫ / ‖v‖ ^ 2
      have hquad : ∀ s : ℝ, ‖y - s • v‖ ^ 2 =
          ‖y‖ ^ 2 - ⟪y, v⟫ ^ 2 / ‖v‖ ^ 2 + ‖v‖ ^ 2 * (s - c) ^ 2 := by
        intro s
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        dsimp [c]
        field_simp [hv_sq_pos.ne']
        ring
      rw [hquad t_opt, hquad (avg θ)]
      have hdist : (t_opt - c) ^ 2 ≤ (avg θ - c) ^ 2 := by
        rw [ht_opt_eq]
        change (max 0 (min 1 c) - c) ^ 2 ≤ (avg θ - c) ^ 2
        rcases lt_or_ge c 0 with hc0 | hc0
        · rw [min_eq_right (hc0.le.trans zero_le_one), max_eq_left hc0.le]
          nlinarith [ht_mem.1]
        · rcases le_or_gt c 1 with hc1 | hc1
          · rw [min_eq_right hc1, max_eq_right hc0, sub_self, zero_pow (by norm_num)]
            exact sq_nonneg _
          · rw [min_eq_left hc1.le, max_eq_right zero_le_one]
            nlinarith [ht_mem.2]
      nlinarith [mul_le_mul_of_nonneg_left hdist hv_sq_pos.le]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq_le)

/-- Joint intended-domain non-vacuity theorem: at $B = 2$ frames, $n = 65536$ ($256 \times 256$)
pixels per frame, $k = 4$, $p = 1/4$, $\sigma_z = 1$, $\rho = 2$, $L = 2$, and $\delta = 1/2$,
all hypotheses of `DipHypothesis`, `noiseless_recovery_bound`, `noiseless_frame_bound_corollary`,
`noiseless_bound_minimized_lt_half`, `noisy_recovery_bound`, `noisy_frame_average_recovery_bound`,
`noisyUpperBound_minimized_lt_half`, and `noisyFrameAvgUpperBound_gt_at_one` hold simultaneously,
delivering non-trivial high-probability recovery guarantees (with event probability $> 3/4$). -/
theorem intended_domain_joint_witness :
    let B : ℕ := 2
    let n : ℕ := 65536
    let k : ℕ := 4
    let p : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
    let σ_z : ℝ := 1
    let ρ : ℝ := 2
    let L : ℝ := 2
    let δ : ℝ := 1 / 2
    let μ := sciProductMeasure B n p σ_z
    let D : Fin B → Fin n → SciSampleSpace B n → ℝ := fun i j ω ↦ ω.1 (i, j)
    let Z : Fin n → SciSampleSpace B n → ℝ := fun j ω ↦ ω.2 j
    let x := witnessSignal B n
    let g := witnessGenerator B n k
    let xhat_clean : SciSampleSpace B n → EuclideanSpace ℝ (Fin B × Fin n) :=
      fun ω ↦ witnessDipMinimizer k (sciForward (fun i j ↦ D i j ω) x) (fun i j ↦ D i j ω)
    let xhat_noisy : SciSampleSpace B n → EuclideanSpace ℝ (Fin B × Fin n) :=
      fun ω ↦ witnessDipMinimizer k
        (sciForward (fun i j ↦ D i j ω) x + WithLp.toLp 2 (fun j ↦ Z j ω))
        (fun i j ↦ D i j ω)
    DipHypothesis ({x} : Set (EuclideanSpace ℝ (Fin B × Fin n)))
        (fun θ (_ : Fin 1 → ℝ) ↦ g θ) (δ * √((n : ℝ) * B)) ∧
      (3 / 4 : ℝ) < μ.real {ω | (1 / √((n : ℝ) * B)) * ‖x - xhat_clean ω‖ ≤
          noiselessUpperBound B n k δ ρ L (p : ℝ)} ∧
      noiselessFrameBoundSeq ρ L B k n ≤ (2 * ρ + 2 * L) * (Real.logb 2 n) ^ (-(1 : ℝ) / 4) ∧
      (3 / 4 : ℝ) < μ.real {ω | (1 / √((n : ℝ) * B)) * ‖x - xhat_clean ω‖ ≤
          √(1 + (B : ℝ) * (p : ℝ) / (1 - (p : ℝ))) * δ +
            noiselessFrameBoundSeq ρ L B k n / √((p : ℝ) * (1 - (p : ℝ)))} ∧
      (3 / 4 : ℝ) < μ.real {ω | (1 / √((n : ℝ) * B)) * ‖x - xhat_noisy ω‖ ≤
          noisyUpperBound B n k δ ρ σ_z L (p : ℝ)} ∧
      (3 / 4 : ℝ) < μ.real {ω | (1 / √(n : ℝ)) * ‖frameAverage x - frameAverage (xhat_noisy ω)‖ ≤
          noisyFrameAvgUpperBound B n k δ ρ σ_z L (p : ℝ)} ∧
      (∃ p_clean ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ q_p ∈ Set.Ioo (0 : ℝ) 1,
          noiselessUpperBound B n k δ ρ L p_clean ≤ noiselessUpperBound B n k δ ρ L q_p) ∧
      (∃ p_noisy ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ q_p ∈ Set.Ioo (0 : ℝ) 1,
          noisyUpperBound B n k δ ρ σ_z L p_noisy ≤ noisyUpperBound B n k δ ρ σ_z L q_p) ∧
      noisyFrameAvgUpperBound B n k δ ρ σ_z L 1 <
        noisyFrameAvgUpperBound B n k δ ρ σ_z L (p : ℝ) := by
  let B : ℕ := 2
  let n : ℕ := 65536
  let k : ℕ := 4
  let p : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
  let σ_z : ℝ := 1
  let ρ : ℝ := 2
  let L : ℝ := 2
  let δ : ℝ := 1 / 2
  have hB : 1 ≤ B := by decide
  have hn : 3 ≤ n := by decide
  have hk : 1 ≤ k := by decide
  have hp0 : 0 < (p : ℝ) := by change (0 : ℝ) < 1 / 4; norm_num
  have hp1 : (p : ℝ) < 1 := by change (1 / 4 : ℝ) < 1; norm_num
  have hL : 0 ≤ L := by norm_num
  have hρ_pos : 0 < ρ := by norm_num
  have hρ : 0 ≤ ρ := hρ_pos.le
  have hδ : 0 < δ := by norm_num
  have hσ_pos : 0 < σ_z := by norm_num
  have hσ : 0 ≤ σ_z := hσ_pos.le
  have hlog_n : Real.logb 2 (n : ℝ) = 16 := by
    change Real.logb 2 (65536 : ℝ) = 16
    rw [show (65536 : ℝ) = (2 : ℝ) ^ (16 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hloglog_n : Real.logb 2 (Real.logb 2 (n : ℝ)) = 4 := by
    rw [hlog_n, show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hB_le : (B : ℝ) ≤ √((n : ℝ) / ((k : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n))) := by
    rw [hloglog_n, hlog_n]
    change (2 : ℝ) ≤ √((65536 : ℝ) / ((4 : ℝ) * 16 * 4))
    rw [show (65536 : ℝ) / ((4 : ℝ) * 16 * 4) = (16 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  obtain ⟨hD_indep, hD_law, hZ_indep, hZ_law, hDZ_indep⟩ := sciProductMeasure_props B n p σ_z
  let x := witnessSignal B n
  let g := witnessGenerator B n k
  have hx_bdd : ∀ i j, |x (i, j)| ≤ ρ / 2 := by
    intro i j; change |(1 / 2 : ℝ)| ≤ 2 / 2; norm_num
  have hg_bdd : ∀ θ ∈ EuclideanSpace.unitCube k, ∀ i j, |g θ (i, j)| ≤ ρ / 2 := by
    intro θ hθ i j
    have hsum_nn : (0 : ℝ) ≤ ∑ r : Fin k, θ r :=
      Finset.sum_nonneg fun r _ ↦ (EuclideanSpace.mem_unitCube_iff.mp hθ r).1
    have hsum_le : ∑ r : Fin k, θ r ≤ k := by
      calc ∑ r : Fin k, θ r ≤ ∑ _ : Fin k, (1 : ℝ) :=
            Finset.sum_le_sum fun r _ ↦ (EuclideanSpace.mem_unitCube_iff.mp hθ r).2
        _ = k := by simp
    have havg_nn : (0 : ℝ) ≤ (k : ℝ)⁻¹ * ∑ r : Fin k, θ r := by dsimp [k] at *; positivity
    have havg_le : (k : ℝ)⁻¹ * ∑ r : Fin k, θ r ≤ 1 := by
      dsimp [k] at hsum_le ⊢; linarith
    have hsqrt_ge1 : (1 : ℝ) ≤ √((n : ℝ) * B) := by
      have : (1 : ℝ) ^ 2 ≤ (n : ℝ) * B := by dsimp [n, B]; norm_num
      exact (Real.sqrt_sq zero_le_one).symm.trans_le (Real.sqrt_le_sqrt this)
    change |((k : ℝ)⁻¹ * ∑ r : Fin k, θ r) / √((n : ℝ) * B)| ≤ 2 / 2
    rw [abs_div, abs_of_nonneg havg_nn, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc ((k : ℝ)⁻¹ * ∑ r : Fin k, θ r) / √((n : ℝ) * B) ≤ 1 / 1 :=
          div_le_div₀ zero_le_one havg_le zero_lt_one hsqrt_ge1
      _ ≤ 2 / 2 := by norm_num
  have hg_lip : LipschitzOnWith (Real.toNNReal L) g (EuclideanSpace.unitCube k) := by
    have hlip_all : LipschitzWith (Real.toNNReal L) g := by
      rw [lipschitzWith_iff_norm_sub_le]
      intro θ₁ θ₂
      have hcoe : (Real.toNNReal L : ℝ) = 2 := by dsimp [L]; norm_num
      rw [hcoe]
      have hpos : 0 < (n : ℝ) * B := by dsimp [n, B]; norm_num
      have hcard : (Fintype.card (Fin B × Fin n) : ℝ) = (n : ℝ) * B := by
        simp [Fintype.card_prod, mul_comm]
      have hnorm_lhs : ‖g θ₁ - g θ₂‖ ^ 2 ≤ ‖θ₁ - θ₂‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        have hterm : ∀ idx : Fin B × Fin n,
            ‖(g θ₁ - g θ₂) idx‖ ^ 2 =
              ((k : ℝ)⁻¹ * ∑ r : Fin k, (θ₁ r - θ₂ r)) ^ 2 / ((n : ℝ) * B) := by
          intro idx
          change |(((k : ℝ)⁻¹ * ∑ r : Fin k, θ₁ r) / √((n : ℝ) * B)) -
            (((k : ℝ)⁻¹ * ∑ r : Fin k, θ₂ r) / √((n : ℝ) * B))| ^ 2 = _
          rw [sq_abs, ← sub_div, ← mul_sub, ← Finset.sum_sub_distrib, div_pow, Real.sq_sqrt hpos.le]
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
        have hdiv_cancel : (n : ℝ) * B *
            (((k : ℝ)⁻¹ * ∑ r : Fin k, (θ₁ r - θ₂ r)) ^ 2 / ((n : ℝ) * B)) =
            ((k : ℝ)⁻¹ * ∑ r : Fin k, (θ₁ r - θ₂ r)) ^ 2 := by field_simp [hpos.ne']
        rw [hdiv_cancel]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
          (fun _ ↦ (1 : ℝ)) (fun r ↦ θ₁ r - θ₂ r)
        have hsum_sq : ∑ r : Fin k, (θ₁ r - θ₂ r) ^ 2 = ‖θ₁ - θ₂‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          refine Finset.sum_congr rfl fun r _ ↦ by simp [Real.norm_eq_abs]
        have hcs' : (∑ r : Fin k, (θ₁ r - θ₂ r)) ^ 2 ≤ (k : ℝ) * ‖θ₁ - θ₂‖ ^ 2 := by
          simpa [hsum_sq] using hcs
        calc ((k : ℝ)⁻¹ * ∑ r : Fin k, (θ₁ r - θ₂ r)) ^ 2
            = (k : ℝ)⁻¹ ^ 2 * (∑ r : Fin k, (θ₁ r - θ₂ r)) ^ 2 := mul_pow _ _ 2
          _ ≤ (k : ℝ)⁻¹ ^ 2 * ((k : ℝ) * ‖θ₁ - θ₂‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hcs' (sq_nonneg _)
          _ ≤ ‖θ₁ - θ₂‖ ^ 2 := by
              dsimp [k]; nlinarith [sq_nonneg ‖θ₁ - θ₂‖]
      have hnorm_le1 : ‖g θ₁ - g θ₂‖ ≤ ‖θ₁ - θ₂‖ :=
        nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hnorm_lhs)
      linarith [norm_nonneg (θ₁ - θ₂)]
    exact hlip_all.lipschitzOnWith
  have hnorm_x : ‖x‖ = (1 / 2 : ℝ) * √((n : ℝ) * B) := by
    have hsq : ‖x‖ ^ 2 = ((1 / 2 : ℝ) * √((n : ℝ) * B)) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by dsimp [n, B]; positivity)]
      have hcard : (Fintype.card (Fin B × Fin n) : ℝ) = (n : ℝ) * B := by
        simp [Fintype.card_prod, mul_comm]
      have hconst : ∀ idx : Fin B × Fin n, ‖x idx‖ ^ 2 = (1 / 4 : ℝ) := fun _ ↦ by
        change |(1 / 2 : ℝ)| ^ 2 = 1 / 4; norm_num
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      ring
    have hrhs_nn : 0 ≤ (1 / 2 : ℝ) * √((n : ℝ) * B) :=
      mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    exact le_antisymm
      (nonneg_le_nonneg_of_sq_le_sq hrhs_nn (by simpa [sq] using hsq.le))
      (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg x) (by simpa [sq] using hsq.symm.le))
  have hg_zero : g 0 = 0 := by ext idx; simp [g, witnessGenerator]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin k)) ∈ EuclideanSpace.unitCube k :=
    EuclideanSpace.zero_mem_unitCube k
  have hdip : ∃ θtilde ∈ EuclideanSpace.unitCube k,
      (1 / √((n : ℝ) * B)) * ‖x - g θtilde‖ ≤ δ := by
    refine ⟨0, h0_mem, ?_⟩
    rw [hg_zero, sub_zero, hnorm_x]
    have hs_ne : √((n : ℝ) * B) ≠ 0 := by dsimp [n, B]; positivity
    have heq : (1 / √((n : ℝ) * B)) * ((1 / 2 : ℝ) * √((n : ℝ) * B)) = δ := by
      dsimp [δ]; field_simp [hs_ne]
    exact heq.le
  have hdip_hyp : DipHypothesis ({x} : Set (EuclideanSpace ℝ (Fin B × Fin n)))
      (fun θ (_ : Fin 1 → ℝ) ↦ g θ) (δ * √((n : ℝ) * B)) := by
    rw [dipHypothesis_iff]
    intro y hy
    rcases Set.mem_singleton_iff.mp hy with rfl
    exact Filter.Eventually.of_forall fun _ ↦ ⟨0, h0_mem, by
      rw [hg_zero, zero_sub, norm_neg, hnorm_x]⟩
  have hclean := noiseless_recovery_bound hB hn hk hp0 hp1 hD_indep hD_law hL hρ hδ.le
    hx_bdd hg_bdd hg_lip hdip (fun ω ↦ witnessDipMinimizer_isDipSciMinimizer hk _ _)
  have ⟨hclean_seq, hclean_cor⟩ := noiseless_frame_bound_corollary hB hn hk hB_le hp0 hp1
    hD_indep hD_law hL hρ hδ.le hx_bdd hg_bdd hg_lip hdip
    (fun ω ↦ witnessDipMinimizer_isDipSciMinimizer hk _ _)
  have hclean_eq : {ω : SciSampleSpace B n |
      (1 / √((n : ℝ) * B)) * ‖x - witnessDipMinimizer k
        (sciForward (fun i j ↦ ω.1 (i, j)) x) (fun i j ↦ ω.1 (i, j))‖ ≤
      noiselessUpperBound B n k δ ρ L (p : ℝ)} =
      {ω : SciSampleSpace B n |
        (1 / √((n : ℝ) * B)) * ‖x - witnessDipMinimizer k
          (sciForward (fun i j ↦ ω.1 (i, j)) x) (fun i j ↦ ω.1 (i, j))‖ ≤
          √(1 + (B : ℝ) * (p : ℝ) / (1 - (p : ℝ))) * δ +
            (2 * ρ / √((p : ℝ) * (1 - (p : ℝ)))) *
              ((k : ℝ) * (B : ℝ) ^ 2 * Real.logb 2 (Real.logb 2 n) / n) ^ ((1 : ℝ) / 4) +
            (L / Real.logb 2 n) * √((k : ℝ) / ((n : ℝ) * B)) *
              ((B : ℝ) / √((p : ℝ) * (1 - (p : ℝ))) + 1)} := by
    ext ω; simp only [mem_ofPred_eq, noiselessUpperBound_def]
  have hnoisy_ub := (noisy_recovery_bound hB hn hk hB_le hp0 hp1 hD_indep hD_law hZ_indep hσ
    hZ_law hDZ_indep hL hρ hδ.le hx_bdd hg_bdd hg_lip hdip
    (fun ω ↦ witnessDipMinimizer_isDipSciMinimizer hk _ _)).2.2.2.2
  have hnoisy_lb := (noisy_frame_average_recovery_bound hB hn hk hB_le hp0 hD_indep hD_law
    hZ_indep hσ hZ_law hDZ_indep hL hρ hx_bdd hg_bdd hg_lip hdip
    (fun ω ↦ witnessDipMinimizer_isDipSciMinimizer hk _ _)).2
  have hprob_clean_gt : (3 / 4 : ℝ) <
      1 - (2 : ℝ) ^ (-(0.5 : ℝ) * (k : ℝ) * Real.logb 2 (Real.logb 2 n) + 1) := by
    rw [hloglog_n]
    dsimp [k]
    norm_num
  have hprob_noisy_gt : (3 / 4 : ℝ) <
      1 - ((2 : ℝ) ^ (-(0.5 : ℝ) * (k : ℝ) * Real.logb 2 (Real.logb 2 n) + 3) +
        Real.exp (-0.3 * (n : ℝ))) := by
    rw [hloglog_n]
    dsimp [k, n]
    have hexp_lt : Real.exp (-0.3 * (65536 : ℝ)) < 1 / 16 := by
      have hneg : -0.3 * (65536 : ℝ) < -4 := by norm_num
      have he4 : Real.exp (-4 : ℝ) < 1 / 16 := by
        rw [Real.exp_neg]
        have h4 : (16 : ℝ) < (Real.exp 1) ^ (4 : ℕ) := by
          have : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
          nlinarith [pow_lt_pow_left₀ this (by norm_num) (by norm_num : 4 ≠ 0)]
        rw [← Real.exp_nat_mul] at h4
        have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 16) (by simpa using h4)
        simpa [one_div] using hinv
      exact (Real.exp_lt_exp.mpr hneg).trans he4
    have hpow_eq : (2 : ℝ) ^ (-(0.5 : ℝ) * 4 * 4 + 3) = 1 / 32 := by norm_num
    linarith
  refine ⟨hdip_hyp, ?_, hclean_seq, hprob_clean_gt.trans hclean_cor,
    hprob_noisy_gt.trans hnoisy_ub, hprob_noisy_gt.trans hnoisy_lb,
    noiseless_bound_minimized_lt_half hB hn hk hδ hρ hL (Or.inl hρ_pos),
    noisyUpperBound_minimized_lt_half hB hn hk hδ hρ hσ hL (Or.inl hσ_pos),
    noisyFrameAvgUpperBound_gt_at_one hB hn hk hδ.le hρ hσ hL (Or.inl hδ) ⟨hp0, hp1⟩⟩
  rw [hclean_eq]
  exact hprob_clean_gt.trans hclean

end IntendedDomainWitness

/-! ### 2. Compiling Source Discrepancy Counterexamples on Genuine Carriers -/

section SourceErrataCounterexamples

/-- Counterexample to an unscaled $(n B)^{-1} \|x - g(\theta)\|_2 \le \delta$ DIP representation
bound satisfying all standing boundedness and Lipschitz hypotheses: at $B = 1$, $n = 2^{32}$,
$k = 1$, $p = 1/2$, $\rho = 2$, $L = 0$, $\delta = 1/4$, with constant zero generator $g \equiv 0$
and signal $x = (1, \dots, 1) \in \mathbb{R}^{2^{32}}$, the standing bounds
$\|x\|_\infty \le \rho/2$, $\|g(\theta)\|_\infty \le \rho/2$, $0$-Lipschitz continuity, and
unscaled bound $\frac{1}{nB}\|x - 0\|_2 = 2^{-16} \le \delta$ hold, yet for the global DIP-SCI
minimizer $\hat{x} = 0$, $\frac{1}{\sqrt{nB}}\|x - \hat{x}\|_2 = 1 > \text{noiselessUpperBound}$. -/
theorem errata_thm1_unscaled_dip_counterexample :
    let B : ℕ := 1
    let n : ℕ := 2 ^ 32
    let k : ℕ := 1
    let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
    let δ : ℝ := 1 / 4
    let ρ : ℝ := 2
    let L : ℝ := 0
    let x : EuclideanSpace ℝ (Fin B × Fin n) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin B × Fin n) := fun _ ↦ 0
    (∀ i j, |x (i, j)| ≤ ρ / 2) ∧
      (∀ θ ∈ EuclideanSpace.unitCube k, ∀ i j, |g θ (i, j)| ≤ ρ / 2) ∧
      LipschitzOnWith (Real.toNNReal L) g (EuclideanSpace.unitCube k) ∧
      (∃ θ ∈ EuclideanSpace.unitCube k, (1 / ((n : ℝ) * B)) * ‖x - g θ‖ ≤ δ) ∧
      (∀ y D, IsDipSciMinimizer y D g 0) ∧
      noiselessUpperBound B n k δ ρ L (p : ℝ) < (1 / √((n : ℝ) * B)) * ‖x - 0‖ := by
  let B : ℕ := 1
  let n : ℕ := 2 ^ 32
  let k : ℕ := 1
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let δ : ℝ := 1 / 4
  let ρ : ℝ := 2
  let L : ℝ := 0
  let x : EuclideanSpace ℝ (Fin B × Fin n) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin B × Fin n) := fun _ ↦ 0
  have hlog_n : Real.logb 2 (n : ℝ) = 32 := by
    dsimp [n]
    rw [show (4294967296 : ℝ) = (2 : ℝ) ^ (32 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hloglog_n : Real.logb 2 (Real.logb 2 (n : ℝ)) = 5 := by
    rw [hlog_n, show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hcard : (Fintype.card (Fin B × Fin n) : ℝ) = (n : ℝ) * B := by
    dsimp [B, n]; norm_num
  have hx_norm : ‖x‖ = (2 : ℝ) ^ (16 : ℕ) := by
    have hsq : ‖x‖ ^ 2 = ((2 : ℝ) ^ (16 : ℕ)) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hconst : ∀ idx : Fin B × Fin n, ‖x idx‖ ^ 2 = (1 : ℝ) := fun _ ↦ by
        change |(1 : ℝ)| ^ 2 = 1; norm_num
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, mul_one]
      dsimp [B, n]; norm_num
    exact le_antisymm
      (nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hsq.le))
      (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg x) (by simpa [sq] using hsq.symm.le))
  have hlip : LipschitzOnWith (Real.toNNReal L) g (EuclideanSpace.unitCube k) := by
    simp [L, g]
  refine ⟨fun _ _ ↦ by change |(1 : ℝ)| ≤ 2 / 2; norm_num,
    fun _ _ _ _ ↦ by change |(0 : ℝ)| ≤ 2 / 2; norm_num,
    hlip,
    ⟨0, EuclideanSpace.zero_mem_unitCube k, ?_⟩,
    fun y D ↦ isDipSciMinimizer_iff y D g 0 |>.mpr
      ⟨0, EuclideanSpace.zero_mem_unitCube k, rfl, fun _ _ ↦ le_rfl⟩,
    ?_⟩
  · change (1 / ((n : ℝ) * B)) * ‖x - 0‖ ≤ δ
    rw [sub_zero, hx_norm]
    dsimp [B, n, δ]
    norm_num
  · change noiselessUpperBound B n k δ ρ L (p : ℝ) < (1 / √((n : ℝ) * B)) * ‖x - 0‖
    rw [noiselessUpperBound_def, hloglog_n, hlog_n, sub_zero, hx_norm]
    have hp_val : (p : ℝ) = 1 / 2 := rfl
    rw [hp_val]
    dsimp [B, n, k, δ, ρ, L]
    simp only [Nat.cast_one, one_mul, mul_one, zero_div, zero_mul, add_zero]
    rw [show (4294967296 : ℝ) = ((2 : ℝ) ^ (16 : ℕ)) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num),
      show (1 / (2 : ℝ) ^ (16 : ℕ)) * (2 : ℝ) ^ (16 : ℕ) = 1 by norm_num,
      show (1 : ℝ) + (1 / 2) / (1 - 1 / 2) = 2 by norm_num,
      show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    have hsqrt2_lt : √(2 : ℝ) < 2 := by
      have : (2 : ℝ) < (2 : ℝ) ^ 2 := by norm_num
      exact (Real.sqrt_lt_sqrt (by norm_num) this).trans_eq (Real.sqrt_sq (by norm_num))
    have hrpow_lt : ((5 : ℝ) / ((2 : ℝ) ^ (16 : ℕ)) ^ 2) ^ ((1 : ℝ) / 4) < 1 / 32 := by
      have hbase : (5 : ℝ) / ((2 : ℝ) ^ (16 : ℕ)) ^ 2 < (1 / 32 : ℝ) ^ (4 : ℕ) := by norm_num
      calc ((5 : ℝ) / ((2 : ℝ) ^ (16 : ℕ)) ^ 2) ^ ((1 : ℝ) / 4)
          < ((1 / 32 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) :=
            Real.rpow_lt_rpow (by norm_num) hbase (by norm_num)
        _ = 1 / 32 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith

/-- Counterexample to omitting $\sqrt{B}$ from the root-mean-square error normalization
$\frac{1}{\sqrt{n}}\|x - \hat{x}\|_2$: at $B = 4$, $n = 2^{32}$, $k = 1$, $p = 1/4$, $\rho = 2$,
$L = 0$, $\delta = 1$, with $g \equiv 0$ and $x = (1, \dots, 1)$, the frame-count bound
$B \le \sqrt{n / (k \log_2 n \log_2 \log_2 n)}$ and DIP bound $\frac{1}{\sqrt{nB}}\|x - g(0)\|_2 \le
\delta$ hold, yet $\frac{1}{\sqrt{n}}\|x - 0\|_2 = 2$ strictly exceeds
$\sqrt{1 + Bp/(1-p)}\,\delta + c_n / \sqrt{p(1-p)}$. -/
theorem errata_cor1_2_lhs_scaling_counterexample :
    let B : ℕ := 4
    let n : ℕ := 2 ^ 32
    let k : ℕ := 1
    let p : ℝ := 1 / 4
    let δ : ℝ := 1
    let ρ : ℝ := 2
    let L : ℝ := 0
    let x : EuclideanSpace ℝ (Fin B × Fin n) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin B × Fin n) := fun _ ↦ 0
    (B : ℝ) ≤ √((n : ℝ) / ((k : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n))) ∧
      (∀ i j, |x (i, j)| ≤ ρ / 2) ∧
      (∃ θ ∈ EuclideanSpace.unitCube k, (1 / √((n : ℝ) * B)) * ‖x - g θ‖ ≤ δ) ∧
      √(1 + (B : ℝ) * p / (1 - p)) * δ + noiselessFrameBoundSeq ρ L B k n / √(p * (1 - p)) <
        (1 / √(n : ℝ)) * ‖x - 0‖ := by
  let B : ℕ := 4
  let n : ℕ := 2 ^ 32
  let k : ℕ := 1
  let p : ℝ := 1 / 4
  let δ : ℝ := 1
  let ρ : ℝ := 2
  let L : ℝ := 0
  let x : EuclideanSpace ℝ (Fin B × Fin n) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin B × Fin n) := fun _ ↦ 0
  have hlog_n : Real.logb 2 (n : ℝ) = 32 := by
    dsimp [n]
    rw [show (4294967296 : ℝ) = (2 : ℝ) ^ (32 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hloglog_n : Real.logb 2 (Real.logb 2 (n : ℝ)) = 5 := by
    rw [hlog_n, show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hcard : (Fintype.card (Fin B × Fin n) : ℝ) = (n : ℝ) * B := by
    simp [Fintype.card_prod, mul_comm]
  have hx_norm : ‖x‖ = √((n : ℝ) * B) := by
    have hsq : ‖x‖ ^ 2 = (√((n : ℝ) * B)) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Real.sq_sqrt (by dsimp [n, B]; positivity)]
      have hconst : ∀ idx : Fin B × Fin n, ‖x idx‖ ^ 2 = (1 : ℝ) := fun _ ↦ by
        change |(1 : ℝ)| ^ 2 = 1; norm_num
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, mul_one]
    exact le_antisymm
      (nonneg_le_nonneg_of_sq_le_sq (Real.sqrt_nonneg _) (by simpa [sq] using hsq.le))
      (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg x) (by simpa [sq] using hsq.symm.le))
  refine ⟨?_, fun _ _ ↦ by change |(1 : ℝ)| ≤ 2 / 2; norm_num,
    ⟨0, EuclideanSpace.zero_mem_unitCube k, ?_⟩, ?_⟩
  · rw [hloglog_n, hlog_n]
    dsimp [B, n, k]
    simp only [Nat.cast_one]
    have hquot : ((4 : ℝ) ^ 2) ≤ (4294967296 : ℝ) / (1 * 32 * 5) := by norm_num
    exact (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)).symm.trans_le (Real.sqrt_le_sqrt hquot)
  · change (1 / √((n : ℝ) * B)) * ‖x - 0‖ ≤ 1
    rw [sub_zero, hx_norm]
    have hs : √((n : ℝ) * B) ≠ 0 := by dsimp [n, B]; positivity
    have heq : (1 / √((n : ℝ) * B)) * √((n : ℝ) * B) = 1 := by field_simp [hs]
    exact heq.le
  · change √(1 + (B : ℝ) * p / (1 - p)) * δ +
        noiselessFrameBoundSeq ρ L B k n / √(p * (1 - p)) <
      (1 / √(n : ℝ)) * ‖x - 0‖
    rw [noiselessFrameBoundSeq_def, hloglog_n, hlog_n, sub_zero, hx_norm]
    have hn_pos : (0 : ℝ) < n := by dsimp [n]; positivity
    have hsqrt_rhs : (1 / √(n : ℝ)) * √((n : ℝ) * B) = 2 := by
      rw [Real.sqrt_mul hn_pos.le]
      have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      have hB_sqrt : √(B : ℝ) = 2 := by
        dsimp [B]; rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hB_sqrt]; field_simp [hs]
    rw [hsqrt_rhs]
    dsimp [B, n, k, p, δ, ρ, L]
    simp only [Nat.cast_one, one_mul, zero_div, zero_mul, add_zero, mul_one]
    have ht1 : √(1 + (4 : ℝ) * (1 / 4) / (1 - 1 / 4)) < 8 / 5 := by
      have : 1 + (4 : ℝ) * (1 / 4) / (1 - 1 / 4) < (8 / 5 : ℝ) ^ 2 := by norm_num
      exact (Real.sqrt_lt_sqrt (by norm_num) this).trans_eq (Real.sqrt_sq (by norm_num))
    have hrpow : ((4 : ℝ) ^ 2 * 5 / 4294967296) ^ ((1 : ℝ) / 4) < 1 / 40 := by
      have hbase : (4 : ℝ) ^ 2 * 5 / 4294967296 < (1 / 40 : ℝ) ^ (4 : ℕ) := by norm_num
      calc ((4 : ℝ) ^ 2 * 5 / 4294967296) ^ ((1 : ℝ) / 4)
          < ((1 / 40 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) :=
            Real.rpow_lt_rpow (by norm_num) hbase (by norm_num)
        _ = 1 / 40 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have ht2 : (2 * (2 : ℝ) * ((4 ^ 2 * 5 / 4294967296 : ℝ) ^ ((1 : ℝ) / 4))) /
        √((1 / 4 : ℝ) * (1 - 1 / 4)) < 3 / 10 := by
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      have h2 : (2 / 5 : ℝ) < √((1 / 4 : ℝ) * (1 - 1 / 4)) := by
        have : (2 / 5 : ℝ) ^ 2 < (1 / 4 : ℝ) * (1 - 1 / 4) := by norm_num
        exact (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 5)).symm.trans_lt
          (Real.sqrt_lt_sqrt (by norm_num) this)
      linarith
    linarith

/-- Boundary behavior of the mask-density upper bounds at $B = 2, n = 256, k = 1$ (satisfying
Equation (5), $B \le \sqrt{n / (k \log_2 n \log_2 \log_2 n)}$) when positivity hypotheses are
omitted:
1. When $\delta = 0$ and $\rho = 1$, both `noiselessUpperBound` and `noisyUpperBound` achieve their
   global minimum over $(0, 1)$ at $p = 1/2$ rather than strictly below $1/2$.
2. When $\delta = 1$ and $\rho = \sigma_z = L = 0$, both `noiselessUpperBound` and `noisyUpperBound`
   are strictly increasing on $(0, 1)$ and admit no global minimizer in $(0, 1)$.
3. When $\delta = \rho = \sigma_z = 0$, `noisyFrameAvgUpperBound` is constant on $(0, 1]$. -/
theorem errata_cor1_1_boundary_counterexamples :
    ((2 : ℝ) ≤ √((256 : ℝ) / ((1 : ℝ) * Real.logb 2 256 * Real.logb 2 (Real.logb 2 256)))) ∧
    (∀ p ∈ Set.Ioo (0 : ℝ) 1,
      noiselessUpperBound 2 256 1 0 1 0 (1 / 2) ≤ noiselessUpperBound 2 256 1 0 1 0 p) ∧
    (∀ p ∈ Set.Ioo (0 : ℝ) 1,
      noisyUpperBound 2 256 1 0 1 1 0 (1 / 2) ≤ noisyUpperBound 2 256 1 0 1 1 0 p) ∧
    (¬ ∃ p_star ∈ Set.Ioo (0 : ℝ) 1, ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      noiselessUpperBound 2 256 1 1 0 0 p_star ≤ noiselessUpperBound 2 256 1 1 0 0 p) ∧
    (¬ ∃ p_star ∈ Set.Ioo (0 : ℝ) 1, ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      noisyUpperBound 2 256 1 1 0 0 1 p_star ≤ noisyUpperBound 2 256 1 1 0 0 1 p) ∧
    noisyFrameAvgUpperBound 2 256 1 0 0 0 1 (1 / 2) =
      noisyFrameAvgUpperBound 2 256 1 0 0 0 1 1 := by
  have hprod_le : ∀ p ∈ Set.Ioo (0 : ℝ) 1, p * (1 - p) ≤ (1 / 2 : ℝ) * (1 - 1 / 2) :=
    fun p _ ↦ by linarith [sq_nonneg (p - 1 / 2)]
  have hloglog256_pos : 0 < Real.logb 2 (Real.logb 2 ((256 : ℕ) : ℝ)) :=
    (logb_two_logb_two_pos (by decide : 3 ≤ 256)).2
  have hlog256 : Real.logb 2 (256 : ℝ) = 8 := by
    rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hloglog256 : Real.logb 2 (Real.logb 2 (256 : ℝ)) = 3 := by
    rw [hlog256, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hloglog256, hlog256]
    have hquot : ((2 : ℝ) ^ 2) ≤ (256 : ℝ) / ((1 : ℝ) * 8 * 3) := by norm_num
    exact (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm.trans_le (Real.sqrt_le_sqrt hquot)
  · intro p ⟨hp0, hp1⟩
    have hp_prod : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
    rw [noiselessUpperBound_def, noiselessUpperBound_def]
    simp only [mul_zero, zero_div, zero_mul, add_zero, zero_add]
    have hc_nn : 0 ≤ (((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) ^ 2 *
        Real.logb 2 (Real.logb 2 ((256 : ℕ) : ℝ)) / ((256 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) :=
      Real.rpow_nonneg (by positivity) _
    refine mul_le_mul_of_nonneg_right ?_ hc_nn
    exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hp_prod)
      (Real.sqrt_le_sqrt (hprod_le p ⟨hp0, hp1⟩))
  · intro p ⟨hp0, hp1⟩
    have hp_prod : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
    rw [noisyUpperBound_def, noisyUpperBound_def]
    dsimp only
    simp only [zero_mul, zero_div, Real.sqrt_zero, mul_zero, add_zero, zero_add]
    let q := Nat.ceil (Real.logb 2 (Real.logb 2 ((256 : ℕ) : ℝ)))
    have hlead_nn : 0 ≤ noisyNoiseLead 1 2 q 1 256 := by
      rw [noisyNoiseLead_def]; have := noisyEpsZ2_nonneg 2 q 1 256; positivity
    have hes_nn : 0 ≤ noisyEpsSqrtSeq 1 1 0 2 1 256 := by
      rw [noisyEpsSqrtSeq_def]; exact Real.sqrt_nonneg _
    have ht1 : noisyNoiseLead 1 2 q 1 256 / ((1 / 2 : ℝ) * (1 - 1 / 2)) ≤
        noisyNoiseLead 1 2 q 1 256 / (p * (1 - p)) :=
      div_le_div_of_nonneg_left hlead_nn hp_prod (hprod_le p ⟨hp0, hp1⟩)
    have ht2 : noisyEpsSqrtSeq 1 1 0 2 1 256 / √((1 / 2 : ℝ) * (1 - 1 / 2)) ≤
        noisyEpsSqrtSeq 1 1 0 2 1 256 / √(p * (1 - p)) :=
      div_le_div_of_nonneg_left hes_nn (Real.sqrt_pos.mpr hp_prod)
        (Real.sqrt_le_sqrt (hprod_le p ⟨hp0, hp1⟩))
    exact add_le_add (add_le_add ht1 ht2) le_rfl
  · rintro ⟨p_star, ⟨hp0, hp1⟩, hmin⟩
    let q_p := p_star / 2
    have hq_mem : q_p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [q_p]; linarith, by dsimp [q_p]; linarith⟩
    have hle := hmin q_p hq_mem
    rw [noiselessUpperBound_def, noiselessUpperBound_def] at hle
    simp only [mul_one, mul_zero, zero_div, zero_mul, add_zero] at hle
    have h1 : 0 < 1 - p_star := by linarith
    have h2 : 0 < 1 - q_p := by dsimp [q_p]; linarith
    have hq_pos : 0 < q_p := hq_mem.1
    have hlt_rat : 1 + ((2 : ℕ) : ℝ) * q_p / (1 - q_p) <
        1 + ((2 : ℕ) : ℝ) * p_star / (1 - p_star) := by
      have hdiv : ((2 : ℕ) : ℝ) * q_p / (1 - q_p) < ((2 : ℕ) : ℝ) * p_star / (1 - p_star) := by
        rw [div_lt_div_iff₀ h2 h1]; dsimp [q_p]; nlinarith
      linarith
    have hlt_sqrt := Real.sqrt_lt_sqrt (by positivity) hlt_rat
    linarith
  · rintro ⟨p_star, ⟨hp0, hp1⟩, hmin⟩
    let q_p := p_star / 2
    have hq_mem : q_p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [q_p]; linarith, by dsimp [q_p]; linarith⟩
    have hle := hmin q_p hq_mem
    rw [noisyUpperBound_def, noisyUpperBound_def] at hle
    dsimp only at hle
    have hlead0 : noisyNoiseLead 0 2
        (Nat.ceil (Real.logb 2 (Real.logb 2 ((256 : ℕ) : ℝ)))) 1 256 = 0 := by
      rw [noisyNoiseLead_def]; simp
    have hes0 : noisyEpsSqrtSeq 0 0 1 2 1 256 = 0 := by
      rw [noisyEpsSqrtSeq_def]; dsimp only; rw [noisyEpsO_def, noisyQuantRem_def]; simp
    rw [hlead0, hes0] at hle
    simp only [one_mul, zero_div, mul_zero, Real.sqrt_zero, add_zero] at hle
    have h1 : 0 < 1 - p_star := by linarith
    have h2 : 0 < 1 - q_p := by dsimp [q_p]; linarith
    have hq_pos : 0 < q_p := hq_mem.1
    have hlt_rat : 1 + ((2 : ℕ) : ℝ) * q_p / (1 - q_p) <
        1 + ((2 : ℕ) : ℝ) * p_star / (1 - p_star) := by
      have hdiv : ((2 : ℕ) : ℝ) * q_p / (1 - q_p) < ((2 : ℕ) : ℝ) * p_star / (1 - p_star) := by
        rw [div_lt_div_iff₀ h2 h1]; dsimp [q_p]; nlinarith
      linarith
    have hlt_sqrt := Real.sqrt_lt_sqrt (by positivity) hlt_rat
    linarith
  · rw [noisyFrameAvgUpperBound_def, noisyFrameAvgUpperBound_def]
    have hups0 : noisyUpsilonSeq 0 0 1 2 1 256 = 0 := by
      rw [noisyUpsilonSeq_def]; dsimp only; rw [noisyEpsO_def, noisyQuantRem_def]; simp
    rw [hups0]
    simp

/-- At $B = 3$, $\delta = 1$, $\rho = 0$, $L = 0$, and $p = 1/2$, the derivative of
`noiselessUpperBound` equals $3$, whereas the expression $(1 + Bp/(1-p))^{-1.5} B\delta/(1-p)^2$
(with exponent $-1.5$ and without the factor $1/2$) evaluates to $3/2$. -/
theorem errata_cor1_1_deriv_typo_counterexample :
    deriv (noiselessUpperBound 3 16 1 1 0 0) (1 / 2) ≠
      (1 + (3 : ℝ) * (1 / 2) / (1 - 1 / 2)) ^ (-(1.5 : ℝ)) *
        ((3 : ℝ) * 1 / (1 - 1 / 2) ^ 2) := by
  have hd := (hasDerivAt_noiselessUpperBound (B := 3) (n := 16) (k := 1) 1 0 0
    (show (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 by constructor <;> norm_num)).deriv
  rw [hd]
  simp only [Nat.cast_ofNat, mul_one, mul_zero, zero_mul, zero_div, add_zero, sub_zero]
  rw [show (1 : ℝ) + 3 * (1 / 2) / (1 - 1 / 2) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
  norm_num

/-- Counterexample showing that replacing the degrees-of-freedom parameter $n$ by an independent
parameter $m$ invalidates the chi-squared upper tail bound: at $n = 20$, $m = 1$, and $t = 1$,
$\exp(-(m/2)(t - \ln(1 + t))) < 9/10 < \chi^2_{20}([m(1 + t), \infty))$. -/
theorem errata_chiSquared_wrong_df_counterexample :
    let n : ℕ := 20
    let m : ℝ := 1
    let t : ℝ := 1
    Real.exp (-m / 2 * (t - Real.log (1 + t))) <
      (TauCeti.Probability.chiSquaredMeasure (n : ℝ)).real {x : ℝ | m * (1 + t) ≤ x} := by
  let n : ℕ := 20
  let m : ℝ := 1
  let t : ℝ := 1
  let μ := TauCeti.Probability.chiSquaredMeasure (n : ℝ)
  let _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (by positivity)
  have hs_lt : (-1 / 2 : ℝ) < 2⁻¹ := by norm_num
  have hint : Integrable (fun x : ℝ ↦ Real.exp ((-1 / 2 : ℝ) * x)) μ := by
    have hmem : (-1 / 2 : ℝ) ∈ integrableExpSet id μ := by
      rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure (by dsimp [n]; positivity),
        mem_Iio]
      norm_num
    simpa [integrableExpSet] using hmem
  have hmgf : μ[fun x : ℝ ↦ Real.exp ((-1 / 2 : ℝ) * x)] = (2 : ℝ) ^ (-10 : ℝ) := by
    have h := TauCeti.Probability.mgf_id_chiSquaredMeasure (k := (n : ℝ)) (t := -1 / 2)
      (by dsimp [n]; positivity) hs_lt
    dsimp [ProbabilityTheory.mgf] at h
    rw [h]
    dsimp [n]
    norm_num
  let S : Set ℝ := {x : ℝ | m * (1 + t) ≤ x}
  have hS_meas : MeasurableSet S := measurableSet_Ici
  have hcompl_le : μ.real Sᶜ ≤ Real.exp 1 * (2 : ℝ) ^ (-10 : ℝ) := by
    have hmarkov : Real.exp (-1 : ℝ) * μ.real Sᶜ ≤
        μ[fun x : ℝ ↦ Real.exp ((-1 / 2 : ℝ) * x)] := by
      have hset_le : ∫ x in Sᶜ, Real.exp (-1 : ℝ) ∂μ ≤
          ∫ x in Sᶜ, Real.exp ((-1 / 2 : ℝ) * x) ∂μ := by
        refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ Sᶜ))
          hint.integrableOn hS_meas.compl fun x hx ↦ ?_
        simp only [S, mem_compl_iff, mem_ofPred_eq, not_le] at hx
        dsimp [m, t] at hx
        exact Real.exp_le_exp.mpr (by linarith)
      have hsub_all : ∫ x in Sᶜ, Real.exp ((-1 / 2 : ℝ) * x) ∂μ ≤
          ∫ x, Real.exp ((-1 / 2 : ℝ) * x) ∂μ :=
        setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      have hconst_int : ∫ _x in Sᶜ, Real.exp (-1 : ℝ) ∂μ = μ.real Sᶜ * Real.exp (-1 : ℝ) := by
        simp [mul_comm]
      linarith
    rw [hmgf] at hmarkov
    have hmul := mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos 1).le
    have hexp_cancel : Real.exp 1 * (Real.exp (-1 : ℝ) * μ.real Sᶜ) = μ.real Sᶜ := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    linarith
  have hprob_S : 1 - Real.exp 1 * (2 : ℝ) ^ (-10 : ℝ) ≤ μ.real S := by
    have hcompl_real : μ.real Sᶜ = 1 - μ.real S := by
      rw [probReal_compl_eq_one_sub hS_meas]
    linarith
  have hlhs_lt : Real.exp (-m / 2 * (t - Real.log (1 + t))) < 9 / 10 := by
    dsimp [m, t]
    have hneg : -(1 : ℝ) / 2 * (1 - Real.log (1 + 1)) < -1 / 8 := by
      have hln2 : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
      rw [show (1 : ℝ) + 1 = 2 by norm_num]
      linarith
    have he8 : Real.exp (-1 / 8 : ℝ) < 9 / 10 := by
      have hpow : (Real.exp (-1 / 8 : ℝ)) ^ (8 : ℕ) < (9 / 10 : ℝ) ^ (8 : ℕ) := by
        rw [← Real.exp_nat_mul, show (8 : ℕ) * (-1 / 8 : ℝ) = -1 by norm_num, Real.exp_neg]
        have he1 : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have hinv : (Real.exp 1)⁻¹ < (2 / 5 : ℝ) := by
          simpa using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 5 / 2) he1
        linarith [show (2 / 5 : ℝ) < (9 / 10 : ℝ) ^ (8 : ℕ) by norm_num]
      exact lt_of_pow_lt_pow_left₀ 8 (by norm_num) hpow
    exact (Real.exp_lt_exp.mpr hneg).trans he8
  have hrhs_gt : (9 / 10 : ℝ) < 1 - Real.exp 1 * (2 : ℝ) ^ (-10 : ℝ) := by
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : (2 : ℝ) ^ (-10 : ℝ) = 1 / 1024 := by norm_num
    rw [h2]
    linarith
  exact hlhs_lt.trans (hrhs_gt.trans_le hprob_S)

/-- Comparison of chi-squared Chernoff exponents for $t = 1$ versus $t = 2$: for every $n \ge 1$,
$\exp(-0.3 n) < \exp(-(n/2)(1 - \ln 2))$, whereas $\exp(-(n/2)(2 - \ln 3)) < \exp(-0.3 n)$. -/
theorem errata_noisy_epsZ3_one_rate_counterexample {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-0.3 * (n : ℝ)) < Real.exp (-(n : ℝ) / 2 * (1 - Real.log (1 + 1))) ∧
      Real.exp (-(n : ℝ) / 2 * (2 - Real.log (1 + 2))) < Real.exp (-0.3 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · refine Real.exp_lt_exp.mpr ?_
    have hln2 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    rw [show (1 : ℝ) + 1 = 2 by norm_num]
    nlinarith
  · refine Real.exp_lt_exp.mpr ?_
    have hexp1 : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow : (3 : ℝ) ^ (5 : ℕ) < (Real.exp (7 / 5 : ℝ)) ^ (5 : ℕ) := by
      have hexp7 : (Real.exp (7 / 5 : ℝ)) ^ (5 : ℕ) = (Real.exp 1) ^ (7 : ℕ) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
      rw [hexp7]
      calc (3 : ℝ) ^ (5 : ℕ) < (5 / 2 : ℝ) ^ (7 : ℕ) := by norm_num
        _ < (Real.exp 1) ^ (7 : ℕ) := pow_lt_pow_left₀ hexp1 (by norm_num) (by positivity)
    have hlog3 : Real.log 3 < 7 / 5 :=
      (Real.log_lt_iff_lt_exp (by norm_num)).mpr
        (lt_of_pow_lt_pow_left₀ 5 (Real.exp_pos _).le hpow)
    rw [show (1 : ℝ) + 2 = 3 by norm_num]
    nlinarith

/-- Counterexample to completing the square on $(p - p^2)\Delta_q^2 - \sigma_z \varepsilon_{z2}
\sqrt{8 h(p)}\,\Delta_q \le 0$ with $1/(2p(1-p))$ in place of $2/(p(1-p))$: at $B = 1$, $p = 1/2$,
$\sigma_z = 1$, $\varepsilon_{z2} = 1$, and $\Delta_q = 8$, the quadratic inequality holds with
equality, yet $\Delta_q = 8 > 6$. -/
theorem errata_noisy_square_completion_counterexample :
    let B : ℕ := 1
    let p : ℝ := 1 / 2
    let σ_z : ℝ := 1
    let ε_z2 : ℝ := 1
    let Δ_q : ℝ := 8
    ((p - p ^ 2) * Δ_q ^ 2 - σ_z * ε_z2 * √(8 * maskPoly B p) * Δ_q ≤ 0) ∧
      σ_z * ε_z2 * √(2 * maskPoly B p) / (p * (1 - p)) +
          √((1 / (p * (1 - p))) * (σ_z ^ 2 * ε_z2 ^ 2 * maskPoly B p / (2 * (p * (1 - p))))) <
        Δ_q := by
  dsimp only
  have hmp : maskPoly 1 (1 / 2) = 1 / 2 := by rw [maskPoly_def]; norm_num
  constructor
  · rw [hmp, show (8 : ℝ) * (1 / 2) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  · rw [hmp, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.sqrt_one]
    have hrad : (1 / ((1 / 2 : ℝ) * (1 - 1 / 2))) *
        (1 ^ 2 * 1 ^ 2 * (1 / 2) / (2 * ((1 / 2) * (1 - 1 / 2)))) = (2 : ℝ) ^ 2 := by norm_num
    rw [hrad, Real.sqrt_sq (by norm_num)]
    norm_num

/-- At $B = 1$, $n = 3$, $k = 1$, $p = 1$, $\rho = 1$, $\sigma_z = 1$, and
$q = \lceil \log_2 \log_2 3 \rceil = 1$, the exact noise-cross quantity
$\frac{1}{p\sqrt{B}}\sqrt{(\varepsilon_{z1} + \varepsilon_{z2})\rho\sigma_z\sqrt{8 h(p)}}$ strictly
exceeds $\frac{\sqrt{2}}{p}\sqrt{\frac{\rho\sigma_z}{B}}
\bigl(\frac{k \log_2 \log_2 n}{n} h(p)\bigr)^{1/4}$. -/
theorem errata_noisy_frame_avg_prefactor_counterexample :
    let B : ℕ := 1
    let n : ℕ := 3
    let k : ℕ := 1
    let q : ℕ := Nat.ceil (Real.logb 2 (Real.logb 2 (n : ℝ)))
    let p : ℝ := 1
    let ρ : ℝ := 1
    let σ_z : ℝ := 1
    (1 / p) * √(2 * ρ * σ_z / B) *
        (((k : ℝ) * Real.logb 2 (Real.logb 2 n) / n) * maskPoly B p) ^ ((1 : ℝ) / 4) <
      (1 / (p * √(B : ℝ))) *
        √((noisyEpsZ1 B q k n + noisyEpsZ2 B q k n) * ρ * σ_z * √(8 * maskPoly B p)) := by
  have hlog3_lt : Real.logb 2 (3 : ℝ) < 2 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]; norm_num
  have hloglog3_pos : 0 < Real.logb 2 (Real.logb 2 ((3 : ℕ) : ℝ)) :=
    (logb_two_logb_two_pos (by decide : 3 ≤ 3)).2
  have hloglog3_lt1 : Real.logb 2 (Real.logb 2 ((3 : ℕ) : ℝ)) < 1 := by
    change Real.logb 2 (Real.logb 2 (3 : ℝ)) < 1
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (Real.logb_pos (by norm_num) (by norm_num))]
    simpa using hlog3_lt
  have hq1 : Nat.ceil (Real.logb 2 (Real.logb 2 ((3 : ℕ) : ℝ))) = 1 :=
    le_antisymm (Nat.ceil_le.mpr (by simpa using hloglog3_lt1.le))
      (Nat.one_le_ceil_iff.mpr hloglog3_pos)
  dsimp only
  rw [hq1, maskPoly_one, Nat.cast_one, Real.sqrt_one, mul_one, div_one]
  simp only [Nat.cast_ofNat, mul_one, one_mul, div_one]
  have hll3_pos' : 0 < Real.logb 2 (Real.logb 2 (3 : ℝ)) := by simpa using hloglog3_pos
  have hll3_lt1' : Real.logb 2 (Real.logb 2 (3 : ℝ)) < 1 := by simpa using hloglog3_lt1
  have hlhs_le : √2 * (Real.logb 2 (Real.logb 2 3) / 3) ^ ((1 : ℝ) / 4) <
      (4 : ℝ) ^ ((1 : ℝ) / 4) * (1 / 3 : ℝ) ^ ((1 : ℝ) / 4) := by
    have h4 : √(2 : ℝ) = (4 : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h4]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    exact Real.rpow_lt_rpow (by positivity) (by linarith) (by norm_num)
  have hrhs_gt : (4 : ℝ) ^ ((1 : ℝ) / 4) * (1 / 3 : ℝ) ^ ((1 : ℝ) / 4) <
      √((noisyEpsZ1 1 1 1 3 + noisyEpsZ2 1 1 1 3) * √8) := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num),
      show (4 : ℝ) * (1 / 3) = 4 / 3 by norm_num]
    have hpow4 : ((4 / 3 : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) <
        (√((noisyEpsZ1 1 1 1 3 + noisyEpsZ2 1 1 1 3) * √8)) ^ (4 : ℕ) := by
      have hl4 : ((4 / 3 : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = 4 / 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      have hnn_in : 0 ≤ (noisyEpsZ1 1 1 1 3 + noisyEpsZ2 1 1 1 3) * √8 := by
        have := noisyEpsZ1_nonneg 1 1 1 3; have := noisyEpsZ2_nonneg 1 1 1 3; positivity
      have hr4 : (√((noisyEpsZ1 1 1 1 3 + noisyEpsZ2 1 1 1 3) * √8)) ^ (4 : ℕ) =
          (noisyEpsZ1 1 1 1 3 + noisyEpsZ2 1 1 1 3) ^ 2 * 8 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hnn_in, mul_pow,
          Real.sq_sqrt (by norm_num)]
      rw [hl4, hr4, noisyEpsZ1_def, noisyEpsZ2_def]
      simp only [Nat.cast_one, Nat.cast_ofNat, mul_one]
      have hln2 : (2 / 3 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
      have he1 : 1 / 3 < √(0.5 * Real.log 2 / 3) := by
        have : (1 / 3 : ℝ) ^ 2 < 0.5 * Real.log 2 / 3 := by linarith
        exact (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)).symm.trans_lt
          (Real.sqrt_lt_sqrt (by norm_num) this)
      have he2 : 1 / 2 < √(1.5 * Real.log 2 / 3) := by
        have : (1 / 2 : ℝ) ^ 2 < 1.5 * Real.log 2 / 3 := by linarith
        exact (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm.trans_lt
          (Real.sqrt_lt_sqrt (by norm_num) this)
      have hsum_gt : (5 / 6 : ℝ) < √(0.5 * Real.log 2 / 3) + √(1.5 * Real.log 2 / 3) := by
        linarith
      have hsq_gt : (5 / 6 : ℝ) ^ 2 <
          (√(0.5 * Real.log 2 / 3) + √(1.5 * Real.log 2 / 3)) ^ 2 :=
        pow_lt_pow_left₀ hsum_gt (by norm_num) (by norm_num)
      linarith
    exact lt_of_pow_lt_pow_left₀ 4 (Real.sqrt_nonneg _) hpow4
  exact hlhs_le.trans hrhs_gt

end SourceErrataCounterexamples

end Papers.arxiv_2406_03694
