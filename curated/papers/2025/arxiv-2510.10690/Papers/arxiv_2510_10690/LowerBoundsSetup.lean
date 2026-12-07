module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdurakhmon Sadiev, Peter Richtárik, Ilyas
   Fatkhullin, "Second-order Optimization under Heavy-Tailed Noise: Hessian Clipping and Sample
   Complexity Limits", arXiv:2510.10690, https://arxiv.org/abs/2510.10690. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.HighOrder.CarmonZeroChain
public import PaperLib.Optimization.HighOrder.ZeroChain
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2510_10690.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Lower-Bound Building Blocks and Stochastic Zero-Chain Oracle (`arXiv:2510.10690`)

Foundational lower-bound components for Section 3 (`\label{sec:lower_bounds}`,
`main.tex:397-463`) and Appendix D (`\label{app:missing_proofs_lower_bounds}`,
`main.tex:1057-1176`) of:

* Abdurakhmon Sadiev, Peter Richtárik, and Ilyas Fatkhullin,
  *Second-order Optimization under Heavy-Tailed Noise: Hessian Clipping and Sample Complexity
  Limits*, `arXiv:2510.10690`.

## Main declarations

- **Oracle embedding and Lemma 1 (`lem:lower_bound_1`, `main.tex:1095-1113`)**:
  `oracleToChain`, `hasZeroRespectingIterates_iff_isZeroChainAlgorithm`,
  `IsOracleProbZeroChain`, `arjevani_zero_chain_prog_lt`, `arjevani_zero_chain_step_prog_lt`.
- **Carmon zero-chain properties (`lem:lower_bound_2`, `main.tex:1115-1138`)**:
  `carmon_func_subopt_le`, `carmon_func_lipschitz`, `carmon_func_lipschitz_le_exp`,
  `carmon_func_slice_norm_le`, `carmon_func_deriv_prog_le`, `carmon_func_grad_gt_one`,
  `carmon_func_grad_gt_one_of_vecProg_zero_lt`, `carmon_func_grad_ge_one`,
  `carmon_func_lipschitz_pos`.
- **Stochastic zero-chain oracle (`lem:lower_bound_3`, `main.tex:1142-1176`)**:
  `bernoulliProbMeasure`, `prefixProj`, `noisyZeroChainT0`, `noisyZeroChainOracle`,
  `norm_iteratedFDeriv_carmonZeroChain_sub_noisyZeroChainT0_le`,
  `noisyZeroChainOracle_isProbZeroChain`, `noisyZeroChainOracle_unbiased`,
  `noisyZeroChainOracle_moment_bound`.

## Source correspondence

- Lemma `\label{lem:lower_bound_1}` (`main.tex:1095-1113`):
  `oracleToChain`, `hasZeroRespectingIterates_iff_isZeroChainAlgorithm`,
  `IsOracleProbZeroChain`, `arjevani_zero_chain_prog_lt`, `arjevani_zero_chain_step_prog_lt`.
- Lemma `\label{lem:lower_bound_2}` (`main.tex:1115-1138`):
  `carmon_func_subopt_le`, `carmon_func_lipschitz`, `carmon_func_lipschitz_le_exp`,
  `carmon_func_slice_norm_le`, `carmon_func_deriv_prog_le`, `carmon_func_grad_gt_one`.
- Lemma `\label{lem:lower_bound_3}` (`main.tex:1142-1176`):
  `noisyZeroChainOracle`, `noisyZeroChainOracle_isProbZeroChain`,
  `noisyZeroChainOracle_unbiased`, `noisyZeroChainOracle_moment_bound`.

## Formalization Notes

- In `main.tex:432`, the oracle class specification writes `p \in [1, 2)` by typographical slip;
  `thm:lower_bounds` (`main.tex:451, 1208`) divides by `p - 1` and the rest of the paper
  (`main.tex:291, 309, 317, 381, 388, 933`) uses `p \in (1, 2]`, which is used in the main
  theorems (`noisyZeroChainOracle_moment_bound` holds for all `1 ≤ p ≤ 2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_10690

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

/-! ### Section 1: Oracle Embedding and Arjevani Zero-Chain Lemma (`lem:lower_bound_1`) -/

section OracleEmbedding

/-- Embed a `StochasticHighOrderOracle T q Ξ` into the `q`-th order tensor-oracle format of
`Optimization.IsZeroChainAlgorithm`, sending order `0` to `0` and order `r + 1` to `O.deriv r`. -/
def oracleToChain {T q : ℕ} {Ξ : Type*} (O : StochasticHighOrderOracle T q Ξ) :
    EuclideanSpace ℝ (Fin T) → Ξ → ∀ r : Fin (q + 1),
      ContinuousMultilinearMap ℝ (fun _ : Fin r.val ↦ EuclideanSpace ℝ (Fin T)) ℝ
  | _, _, ⟨0, _⟩ => 0
  | x, ξ, ⟨r + 1, hr⟩ => O.deriv ⟨r, Nat.succ_lt_succ_iff.mp hr⟩ x ξ

@[simp, grind =]
theorem oracleToChain_zero {T q : ℕ} {Ξ : Type*} (O : StochasticHighOrderOracle T q Ξ)
    (x : EuclideanSpace ℝ (Fin T)) (ξ : Ξ) :
    oracleToChain O x ξ 0 = 0 := by
  unfold oracleToChain; rfl

@[simp, grind =]
theorem oracleToChain_succ {T q : ℕ} {Ξ : Type*} (O : StochasticHighOrderOracle T q Ξ)
    (x : EuclideanSpace ℝ (Fin T)) (ξ : Ξ) (r : Fin q) :
    oracleToChain O x ξ r.succ = O.deriv r x ξ := by
  unfold oracleToChain; rfl

/-- Coordinate `i` lies in `Optimization.oracleSupport (oracleToChain O x ξ)` iff some derivative
slice `O.deriv r x ξ` is nonzero along `i`. -/
theorem mem_oracleSupport_oracleToChain {T q : ℕ} {Ξ : Type*}
    (O : StochasticHighOrderOracle T q Ξ) (x : EuclideanSpace ℝ (Fin T)) (ξ : Ξ) (i : Fin T) :
    i ∈ Optimization.oracleSupport (oracleToChain O x ξ) ↔
      ∃ r : Fin q, tensorSliceNonzero (O.deriv r x ξ) i := by
  rw [Optimization.mem_oracleSupport]
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · cases r using Fin.cases with
    | zero =>
      rw [oracleToChain_zero, Optimization.tensorSupport_zero] at hr
      simp at hr
    | succ r' =>
      rw [oracleToChain_succ] at hr
      exact ⟨r', by simpa [tensorSliceNonzero_def, Optimization.mem_tensorSupport] using hr⟩
  · exact ⟨r.succ, by simpa [tensorSliceNonzero_def, Optimization.mem_tensorSupport] using hr⟩

/-- Equivalence between `HasZeroRespectingIterates` and `Optimization.IsZeroChainAlgorithm`
under `oracleToChain`. -/
theorem hasZeroRespectingIterates_iff_isZeroChainAlgorithm {Ω Ξ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {T q : ℕ} (O : StochasticHighOrderOracle T q Ξ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin T)) (ξ : ℕ → Ω → Ξ) :
    HasZeroRespectingIterates μ O x ξ ↔
      Optimization.IsZeroChainAlgorithm (oracleToChain O) ξ x μ := by
  rw [hasZeroRespectingIterates_def, Optimization.isZeroChainAlgorithm_iff]
  refine eventually_congr (ae_of_all μ fun ω ↦ ?_)
  refine ⟨fun h t i hi ↦ ?_, fun h t i hi ↦ ?_⟩
  · rw [Optimization.mem_vecSupport, abs_pos] at hi
    obtain ⟨j, hj, r, hr⟩ := h t i hi
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj,
      (mem_oracleSupport_oracleToChain O (x j ω) (ξ j ω) i).mpr ⟨r, hr⟩⟩
  · have hmem : i ∈ Optimization.vecSupport 0 (x t ω) := by
      rw [Optimization.mem_vecSupport, abs_pos]
      exact hi
    obtain ⟨j, hj, hsupp⟩ := Finset.mem_biUnion.mp (h t hmem)
    obtain ⟨r, hr⟩ := (mem_oracleSupport_oracleToChain O (x j ω) (ξ j ω) i).mp hsupp
    exact ⟨j, Finset.mem_range.mp hj, r, hr⟩

/-- Probability-`ρ` zero-chain condition (`main.tex:1095-1104`) for a
`StochasticHighOrderOracle`. -/
def IsOracleProbZeroChain {T q : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (O : StochasticHighOrderOracle T q Ξ) (ν : Measure Ξ) (ρ : ℝ) : Prop :=
  Optimization.IsProbZeroChain (oracleToChain O) ν ρ

lemma isOracleProbZeroChain_def {T q : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (O : StochasticHighOrderOracle T q Ξ) (ν : Measure Ξ) (ρ : ℝ) :
    IsOracleProbZeroChain O ν ρ = Optimization.IsProbZeroChain (oracleToChain O) ν ρ := by
  unfold IsOracleProbZeroChain; rfl

@[simp, grind =]
theorem isOracleProbZeroChain_iff {T q : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (O : StochasticHighOrderOracle T q Ξ) (ν : Measure Ξ) (ρ : ℝ) :
    IsOracleProbZeroChain O ν ρ ↔ Optimization.IsProbZeroChain (oracleToChain O) ν ρ := by
  rw [isOracleProbZeroChain_def]

/-- Arjevani et al. zero-chain progression bound (`\label{lem:lower_bound_1}`,
`main.tex:1107-1113`): all iterates `i ≤ t` stay strictly below progression `T` with probability
at least `1 - δ` whenever `t ≤ (T - Real.log (1 / δ)) / (2 * ρ)`. -/
theorem arjevani_zero_chain_prog_lt {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ξ} {T q : ℕ}
    (O : StochasticHighOrderOracle T q Ξ) (ξ : ℕ → Ω → Ξ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin T)) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hξ_meas : ∀ i : ℕ, Measurable (ξ i)) (hξ_indep : iIndepFun ξ μ)
    (hmap : ∀ i : ℕ, Measure.map (ξ i) μ = ν) (hO : IsOracleProbZeroChain O ν ρ)
    (hx : HasZeroRespectingIterates μ O x ξ) {t : ℕ}
    (ht : (t : ℝ) ≤ ((T : ℝ) - Real.log (1 / δ)) / (2 * ρ)) :
    1 - δ ≤ μ.real {ω : Ω | ∀ i ≤ t, Optimization.vecProg 0 (x i ω) < T} := by
  have ht' : 2 * ρ * (t : ℝ) ≤ (T : ℝ) - Real.log (1 / δ) := by
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ρ)).mp ht
    linarith
  exact Optimization.arjevani_probZeroChain_forall_prog_lt_of_map_eq (oracleToChain O) ξ x
    hξ_meas hξ_indep hmap (isOracleProbZeroChain_iff O ν ρ |>.mp hO)
    ((hasZeroRespectingIterates_iff_isZeroChainAlgorithm O x ξ).mp hx) hδ ht'

/-- Step-`t` corollary of `arjevani_zero_chain_prog_lt` (`main.tex:1111`). -/
theorem arjevani_zero_chain_step_prog_lt {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ξ} {T q : ℕ}
    (O : StochasticHighOrderOracle T q Ξ) (ξ : ℕ → Ω → Ξ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin T)) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hξ_meas : ∀ i : ℕ, Measurable (ξ i)) (hξ_indep : iIndepFun ξ μ)
    (hmap : ∀ i : ℕ, Measure.map (ξ i) μ = ν) (hO : IsOracleProbZeroChain O ν ρ)
    (hx : HasZeroRespectingIterates μ O x ξ) {t : ℕ}
    (ht : (t : ℝ) ≤ ((T : ℝ) - Real.log (1 / δ)) / (2 * ρ)) :
    1 - δ ≤ μ.real {ω : Ω | Optimization.vecProg 0 (x t ω) < T} :=
  (arjevani_zero_chain_prog_lt O ξ x hρ hδ hξ_meas hξ_indep hmap hO hx ht).trans
    (measureReal_mono fun _ hω ↦ hω t le_rfl)

end OracleEmbedding

/-! ### Section 2: Carmon Zero-Chain Properties (`lem:lower_bound_2`) -/

section CarmonProperties

/-- Suboptimality bound for `Optimization.carmonZeroChain T`
(`\label{lem:lower_bound_2}`, bullet 1, `main.tex:1131`). -/
theorem carmon_func_subopt_le (T : ℕ) :
    Optimization.carmonZeroChain T 0 -
        ⨅ x : EuclideanSpace ℝ (Fin T), Optimization.carmonZeroChain T x ≤
      12 * (T : ℝ) :=
  Optimization.carmonZeroChain_zero_sub_iInf_le T

/-- Higher-order Lipschitz smoothness of `Optimization.carmonZeroChain T`
(`\label{lem:lower_bound_2}`, bullet 2, `main.tex:1132`). -/
theorem carmon_func_lipschitz {T q : ℕ} (hq : 1 ≤ q) :
    Optimization.HasLipschitzIteratedFDeriv (Optimization.carmonZeroChain T) q
      (Optimization.carmonLipschitz q) :=
  Optimization.hasLipschitzIteratedFDeriv_carmonZeroChain hq

/-- Dimension-free sub-factorial growth bound on `Optimization.carmonLipschitz q`
(`\label{lem:lower_bound_2}`, bullet 2, `main.tex:1132`). -/
theorem carmon_func_lipschitz_le_exp :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 1 ≤ q →
      Optimization.carmonLipschitz q ≤
        Real.exp ((5 / 2 : ℝ) * (q : ℝ) * Real.log (q : ℝ) + c * (q : ℝ)) :=
  Optimization.carmonLipschitz_le_exp

/-- Coordinate-slice operator-norm bound for `Optimization.carmonZeroChain T`
(`\label{lem:lower_bound_2}`, bullet 3, `main.tex:1133-1134`). -/
theorem carmon_func_slice_norm_le (T q : ℕ) (x : EuclideanSpace ℝ (Fin T)) (i : Fin T) :
    ‖(iteratedFDeriv ℝ (q + 1) (Optimization.carmonZeroChain T) x).curryLeft
        (EuclideanSpace.single i 1)‖ ≤
      Optimization.carmonLipschitz q :=
  Optimization.norm_curryLeft_iteratedFDeriv_carmonZeroChain_le T q x i

/-- Zero-chain derivative progression bound for `Optimization.carmonZeroChain T`
(`\label{lem:lower_bound_2}`, bullet 4, `main.tex:1135`). -/
theorem carmon_func_deriv_prog_le (r T : ℕ) (x : EuclideanSpace ℝ (Fin T)) :
    Optimization.fderivProg r (Optimization.carmonZeroChain T) x ≤
      Optimization.vecProg (1 / 2) x + 1 :=
  Optimization.fderivProg_carmonZeroChain_le r T x

/-- Strict gradient norm lower bound `1 < ‖∇ (carmonZeroChain T) x‖` for `2 ≤ T` and
`vecProg 1 x < T` (`\label{lem:lower_bound_2}`, bullet 5, `main.tex:1136`). -/
theorem carmon_func_grad_gt_one {T : ℕ} (hT : 2 ≤ T) {x : EuclideanSpace ℝ (Fin T)}
    (hprog : Optimization.vecProg 1 x < T) :
    1 < ‖gradient (Optimization.carmonZeroChain T) x‖ :=
  Optimization.one_lt_norm_gradient_carmonZeroChain hT hprog

/-- Strict gradient norm lower bound `1 < ‖∇ (carmonZeroChain T) x‖` for `vecProg 0 x < T`
(including `T = 1`). -/
theorem carmon_func_grad_gt_one_of_vecProg_zero_lt {T : ℕ} {x : EuclideanSpace ℝ (Fin T)}
    (hprog : Optimization.vecProg 0 x < T) :
    1 < ‖gradient (Optimization.carmonZeroChain T) x‖ :=
  Optimization.one_lt_norm_gradient_carmonZeroChain_of_vecProg_zero_lt hprog

/-- Non-strict gradient norm lower bound `1 ≤ ‖∇ (carmonZeroChain T) x‖` for `1 ≤ T` and
`vecProg 1 x < T`. -/
theorem carmon_func_grad_ge_one {T : ℕ} (hT : 1 ≤ T) {x : EuclideanSpace ℝ (Fin T)}
    (hprog : Optimization.vecProg 1 x < T) :
    1 ≤ ‖gradient (Optimization.carmonZeroChain T) x‖ :=
  Optimization.norm_gradient_carmonZeroChain_ge_one hT hprog

/-- Strict positivity `0 < Optimization.carmonLipschitz k` for every `k : ℕ`. -/
theorem carmon_func_lipschitz_pos (k : ℕ) : 0 < Optimization.carmonLipschitz k := by
  cases k with
  | zero => rw [Optimization.carmonLipschitz_zero]; norm_num
  | succ k =>
    rw [Optimization.carmonLipschitz_succ, Optimization.carmonDerivBound_def]
    have hphi : 0 < Optimization.carmonPhiDerivBound (k + 2) := by
      rw [Optimization.carmonPhiDerivBound_def]
      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
      positivity
    have hsum : 0 ≤ ∑ m ∈ Finset.range (k + 3),
        ((k + 2).choose m : ℝ) * Optimization.carmonPsiDerivBound m *
          Optimization.carmonPhiDerivBound (k + 2 - m) := by
      refine Finset.sum_nonneg fun m _ ↦ ?_
      rw [Optimization.carmonPsiDerivBound_def, Optimization.carmonPhiDerivBound_def]
      split_ifs <;> positivity
    linarith

end CarmonProperties

/-! ### Section 3: Stochastic Zero-Chain Oracle (`lem:lower_bound_3`) -/

section StochasticZeroChainOracle

/-- Bernoulli probability measure on `Bool` giving mass `ρ` to `true` and `1 - ρ` to `false`. -/
def bernoulliProbMeasure (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨ρ, hρ₀, hρ₁⟩

theorem bernoulliProbMeasure_def (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    bernoulliProbMeasure ρ hρ₀ hρ₁ =
      ProbabilityTheory.bernoulliMeasure true false ⟨ρ, hρ₀, hρ₁⟩ := by
  unfold bernoulliProbMeasure; rfl

/-- `bernoulliProbMeasure ρ hρ₀ hρ₁` is a probability measure. -/
theorem isProbabilityMeasure_bernoulliProbMeasure {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    IsProbabilityMeasure (bernoulliProbMeasure ρ hρ₀ hρ₁) := by
  rw [bernoulliProbMeasure_def]
  infer_instance

/-- The real probability of `{true}` under `bernoulliProbMeasure ρ hρ₀ hρ₁` equals `ρ`. -/
theorem bernoulliProbMeasure_real_singleton_true {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    (bernoulliProbMeasure ρ hρ₀ hρ₁).real {true} = ρ := by
  rw [bernoulliProbMeasure_def]
  simp

/-- Orthogonal coordinate-prefix projection onto coordinates `< k`
in `EuclideanSpace ℝ (Fin T)`. -/
def prefixProj {T : ℕ} (k : ℕ) :
    EuclideanSpace ℝ (Fin T) →L[ℝ] EuclideanSpace ℝ (Fin T) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 fun i : Fin T ↦ if i.val < k then v i else 0
      map_add' := fun v w ↦ by
        ext i; change (if i.val < k then (v + w) i else 0) =
          (if i.val < k then v i else 0) + (if i.val < k then w i else 0)
        simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun c v ↦ by
        ext i; change (if i.val < k then (c • v) i else 0) =
          c * (if i.val < k then v i else 0)
        simp only [PiLp.smul_apply, smul_eq_mul]; split_ifs <;> ring }
    1
    (fun v ↦ by
      rw [one_mul]
      refine le_of_sq_le_sq ?_ (norm_nonneg v)
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      change (if i.val < k then v i else 0) ^ 2 ≤ (v i) ^ 2
      split_ifs
      · exact le_rfl
      · simp [sq_nonneg])

theorem prefixProj_def {T : ℕ} (k : ℕ) (v : EuclideanSpace ℝ (Fin T)) (i : Fin T) :
    prefixProj k v i = if i.val < k then v i else 0 := by
  unfold prefixProj; rfl

@[simp, grind =]
theorem prefixProj_apply {T : ℕ} (k : ℕ) (v : EuclideanSpace ℝ (Fin T)) (i : Fin T) :
    prefixProj k v i = if i.val < k then v i else 0 := by
  rw [prefixProj_def]

/-- Operator norm bound `‖prefixProj k‖ ≤ 1`. -/
theorem norm_prefixProj_le {T : ℕ} (k : ℕ) :
    ‖(prefixProj k : EuclideanSpace ℝ (Fin T) →L[ℝ] EuclideanSpace ℝ (Fin T))‖ ≤ 1 := by
  unfold prefixProj
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `prefixProj k` is non-expansive on `EuclideanSpace ℝ (Fin T)`. -/
theorem norm_prefixProj_apply_le {T : ℕ} (k : ℕ) (v : EuclideanSpace ℝ (Fin T)) :
    ‖prefixProj k v‖ ≤ ‖v‖ :=
  ((prefixProj k).le_opNorm v).trans
    ((mul_le_mul_of_nonneg_right (norm_prefixProj_le k) (norm_nonneg v)).trans_eq (one_mul _))

@[simp, grind =]
theorem prefixProj_zero {T : ℕ} (v : EuclideanSpace ℝ (Fin T)) : prefixProj 0 v = 0 := by
  ext i; simp

@[simp]
theorem prefixProj_single_of_ge {T : ℕ} {k : ℕ} {i : Fin T} (hi : k ≤ i.val) :
    prefixProj k (EuclideanSpace.single i (1 : ℝ)) = 0 := by
  ext j
  simp only [prefixProj_apply, PiLp.zero_apply]
  split_ifs with hj
  · have hne : j ≠ i := fun h ↦ by subst h; omega
    simp [hne]
  · rfl

/-- Symmetric coordinate-truncated `m`-th derivative `T₀ m x`, restricting every multilinear
slot of `iteratedFDeriv ℝ m (carmonZeroChain T) x` via `prefixProj (vecProg (1 / 4) x)`. -/
def noisyZeroChainT0 (T m : ℕ) (x : EuclideanSpace ℝ (Fin T)) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin T)) ℝ :=
  (iteratedFDeriv ℝ m (Optimization.carmonZeroChain T) x).compContinuousLinearMap
    (fun _ ↦ prefixProj (Optimization.vecProg (1 / 4) x))

theorem noisyZeroChainT0_def (T m : ℕ) (x : EuclideanSpace ℝ (Fin T)) :
    noisyZeroChainT0 T m x =
      (iteratedFDeriv ℝ m (Optimization.carmonZeroChain T) x).compContinuousLinearMap
        (fun _ ↦ prefixProj (Optimization.vecProg (1 / 4) x)) := by
  unfold noisyZeroChainT0; rfl

@[simp, grind =]
theorem noisyZeroChainT0_apply (T m : ℕ) (x : EuclideanSpace ℝ (Fin T))
    (v : Fin m → EuclideanSpace ℝ (Fin T)) :
    noisyZeroChainT0 T m x v =
      iteratedFDeriv ℝ m (Optimization.carmonZeroChain T) x
        (fun i ↦ prefixProj (Optimization.vecProg (1 / 4) x) (v i)) := by
  rw [noisyZeroChainT0_def, ContinuousMultilinearMap.compContinuousLinearMap_apply]

private lemma noisyZeroChainT0_perm_eq (T m : ℕ) (x : EuclideanSpace ℝ (Fin T))
    (σ : Equiv.Perm (Fin m)) (v : Fin m → EuclideanSpace ℝ (Fin T)) :
    noisyZeroChainT0 T m x (v ∘ σ) = noisyZeroChainT0 T m x v := by
  simp only [noisyZeroChainT0_apply]
  exact Optimization.iteratedFDeriv_perm_eq
    ((Optimization.contDiff_carmonZeroChain T).of_le (by simp)).contDiffAt σ
    (fun i ↦ prefixProj (Optimization.vecProg (1 / 4) x) (v i))

/-- Truncating every slot by `prefixProj (vecProg (1 / 4) x)` keeps `tensorProg` at most
`vecProg (1 / 4) x`. -/
theorem tensorProg_noisyZeroChainT0_le (T m : ℕ) (x : EuclideanSpace ℝ (Fin T)) :
    Optimization.tensorProg (noisyZeroChainT0 T m x) ≤ Optimization.vecProg (1 / 4) x := by
  rw [Optimization.tensorProg_le_iff]
  intro j ⟨s, hs⟩
  rw [noisyZeroChainT0_apply]
  refine (iteratedFDeriv ℝ m (Optimization.carmonZeroChain T) x).map_coord_zero s ?_
  exact prefixProj_single_of_ge hs

private lemma abs_coord_le_norm {T : ℕ} (v : EuclideanSpace ℝ (Fin T)) (i : Fin T) :
    |v i| ≤ ‖v‖ := by
  have hsq : (v i) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)
  exact abs_le.mpr ⟨by nlinarith [norm_nonneg v], by nlinarith [norm_nonneg v]⟩

private lemma norm_iteratedFDeriv_carmonZeroChain_sub_T0_order_one_le (T : ℕ)
    (x : EuclideanSpace ℝ (Fin T)) :
    ‖iteratedFDeriv ℝ 1 (Optimization.carmonZeroChain T) x - noisyZeroChainT0 T 1 x‖ ≤ 23 := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by norm_num) fun m ↦ ?_
  set k : ℕ := Optimization.vecProg (1 / 4) x
  set u : EuclideanSpace ℝ (Fin T) := m 0
  have hu_prod : ‖u‖ * 23 = 23 * ∏ s : Fin 1, ‖m s‖ := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, u]; ring
  have hdiff :
      (iteratedFDeriv ℝ 1 (Optimization.carmonZeroChain T) x - noisyZeroChainT0 T 1 x) m =
        fderiv ℝ (Optimization.carmonZeroChain T) x (u - prefixProj k u) := by
    simp only [sub_apply, noisyZeroChainT0_apply, iteratedFDeriv_one_apply]
    change fderiv ℝ (Optimization.carmonZeroChain T) x (m 0) -
        fderiv ℝ (Optimization.carmonZeroChain T) x (prefixProj k (m 0)) = _
    rw [← map_sub]
  have hexp : u - prefixProj k u =
      ∑ i : Fin T, (if k ≤ i.val then u i else 0) • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    have hsum : ∀ (s : Finset (Fin T)) (f : Fin T → EuclideanSpace ℝ (Fin T)),
        (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]
    rw [PiLp.sub_apply, prefixProj_apply, hsum]
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, mul_one]
      split_ifs <;> first | omega | ring
    · intro i _ hij
      simp [hij.symm]
    · simp
  have hprog : Optimization.fderivProg 1 (Optimization.carmonZeroChain T) x ≤ k + 1 :=
    (Optimization.fderivProg_carmonZeroChain_le 1 T x).trans
      (Nat.add_le_add_right (Optimization.vecProg_mono (by norm_num) x) 1)
  have hkill : ∀ i : Fin T, k + 1 ≤ i.val →
      fderiv ℝ (Optimization.carmonZeroChain T) x (EuclideanSpace.single i 1) = 0 := fun i hi ↦ by
    have hp := (Optimization.fderivProg_le_iff_iteratedPartialDeriv 1
      (Optimization.carmonZeroChain T) x).mp hprog (fun _ ↦ i) ⟨0, hi⟩
    simpa [Optimization.iteratedPartialDeriv_def, iteratedFDeriv_one_apply] using hp
  rw [Real.norm_eq_abs, hdiff, hexp, map_sum]
  simp_rw [map_smul, smul_eq_mul]
  by_cases hkT : k < T
  · let i₀ : Fin T := ⟨k, hkT⟩
    have hsum : (∑ i : Fin T, (if k ≤ i.val then u i else 0) *
          fderiv ℝ (Optimization.carmonZeroChain T) x (EuclideanSpace.single i 1)) =
        u i₀ * fderiv ℝ (Optimization.carmonZeroChain T) x (EuclideanSpace.single i₀ 1) := by
      rw [Finset.sum_eq_single i₀]
      · simp [i₀]
      · intro i _ hi
        by_cases hik : k ≤ i.val
        · have hik1 : k + 1 ≤ i.val := by
            have hne : i.val ≠ k := fun h ↦ hi (Fin.ext h)
            omega
          rw [hkill i hik1, mul_zero]
        · simp [hik]
      · simp
    rw [hsum, abs_mul, ← hu_prod]
    exact mul_le_mul (abs_coord_le_norm u i₀)
      (Optimization.abs_fderiv_carmonZeroChain_single_le T x i₀) (abs_nonneg _) (norm_nonneg u)
  · have hsum0 : (∑ i : Fin T, (if k ≤ i.val then u i else 0) *
        fderiv ℝ (Optimization.carmonZeroChain T) x (EuclideanSpace.single i 1)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [show ¬ k ≤ i.val by omega]
    rw [hsum0, abs_zero]
    positivity

private lemma iteratedDeriv_comp_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (r : ℕ) (x v : E) :
    ∀ t : ℝ, iteratedDeriv r (fun s : ℝ ↦ g (x + s • v)) t =
      Optimization.iteratedDirectionalDeriv g r (x + t • v) v := by
  induction r with
  | zero => intro t; simp [Optimization.iteratedDirectionalDeriv_zero]
  | succ r ih =>
    intro t
    rw [iteratedDeriv_succ, show iteratedDeriv r (fun s : ℝ ↦ g (x + s • v)) =
        fun s : ℝ ↦ iteratedFDeriv ℝ r g (x + s • v) (fun _ ↦ v) from funext ih]
    let f_clm : (ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ E) ℝ) →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin r ↦ E) ℝ (fun _ ↦ v)
    have hcd : ContDiff ℝ ((r + 1 : ℕ) : WithTop ℕ∞) g :=
      hg.of_le (WithTop.coe_le_coe.mpr le_top)
    have hF : DifferentiableAt ℝ (iteratedFDeriv ℝ r g) (x + t • v) :=
      hcd.contDiffAt.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self r)
    have hd : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have hcomp := (f_clm.hasFDerivAt.comp (x + t • v) hF.hasFDerivAt).comp_hasDerivAt t hd
    change deriv ((f_clm ∘ iteratedFDeriv ℝ r g) ∘ fun s ↦ x + s • v) t = _
    rw [hcomp.deriv]
    simp only [ContinuousLinearMap.comp_apply, f_clm, ContinuousMultilinearMap.apply_apply,
      Optimization.iteratedDirectionalDeriv_def, iteratedFDeriv_succ_apply_left]
    rfl

private lemma iteratedDeriv_comp_linear {f : ℝ → ℝ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (r : ℕ) (a b t : ℝ) :
    iteratedDeriv r (fun s : ℝ ↦ f (a + b * s)) t = b ^ r * iteratedDeriv r f (a + b * t) := by
  have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u : ℝ ↦ f (a + u)) :=
    hf.comp (contDiff_const.add contDiff_id)
  change iteratedDeriv r (fun s : ℝ ↦ (fun u ↦ f (a + u)) (b * s)) t = _
  rw [iteratedDeriv_comp_const_mul (hc.of_le (WithTop.coe_le_coe.mpr le_top)) b,
    iteratedDeriv_comp_const_add]

private lemma abs_carmonZeroChainPhi_iteratedDeriv_le (j : ℕ) (t : ℝ) :
    |iteratedDeriv j Optimization.carmonZeroChainPhi t| ≤ Optimization.carmonPhiDerivBound j := by
  rw [Optimization.carmonPhiDerivBound_def]
  cases j with
  | zero =>
    simp only [↓reduceIte, iteratedDeriv_zero,
      abs_of_nonneg (Optimization.carmonZeroChainPhi_nonneg t)]
    exact Optimization.carmonZeroChainPhi_le_five t
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact Optimization.abs_iteratedDeriv_succ_carmonZeroChainPhi_le m t

private lemma abs_carmonZeroChainPsi_iteratedDeriv_le (j : ℕ) (t : ℝ) :
    |iteratedDeriv j Optimization.carmonZeroChainPsi t| ≤ Optimization.carmonPsiDerivBound j := by
  rw [Optimization.carmonPsiDerivBound_def]
  exact Optimization.abs_iteratedDeriv_carmonZeroChainPsi_le j t

private lemma carmonPsiDerivBound_nonneg' (j : ℕ) : 0 ≤ Optimization.carmonPsiDerivBound j := by
  rw [Optimization.carmonPsiDerivBound_def]; positivity

private lemma carmonPhiDerivBound_nonneg' (j : ℕ) : 0 ≤ Optimization.carmonPhiDerivBound j := by
  rw [Optimization.carmonPhiDerivBound_def]; split_ifs <;> positivity

private lemma abs_iteratedDirectionalDeriv_carmonZeroChain_sub_proj_unit_le {T m : ℕ} (hm : 2 ≤ m)
    (x u : EuclideanSpace ℝ (Fin T)) (hu : ‖u‖ = 1) :
    |Optimization.iteratedDirectionalDeriv (Optimization.carmonZeroChain T) m x u -
        Optimization.iteratedDirectionalDeriv (Optimization.carmonZeroChain T) m x
          (prefixProj (Optimization.vecProg (1 / 4) x) u)| ≤
      Optimization.carmonDerivBound m := by
  set k : ℕ := Optimization.vecProg (1 / 4) x
  set w : EuclideanSpace ℝ (Fin T) := prefixProj k u
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · have hw0 : w = 0 := by simp [w, hk0]
    rw [hw0, Optimization.iteratedDirectionalDeriv_zero_right _ (by omega), sub_zero,
      Optimization.iteratedDirectionalDeriv_def, ← Real.norm_eq_abs]
    refine ((iteratedFDeriv ℝ m (Optimization.carmonZeroChain T) x).le_opNorm _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hu, one_pow, mul_one]
    exact Optimization.norm_iteratedFDeriv_carmonZeroChain_le hm x
  · cases T with
    | zero =>
      have h0 : Optimization.carmonZeroChain 0 = 0 := funext Optimization.carmonZeroChain_zero
      simp [Optimization.iteratedDirectionalDeriv_def, h0, Optimization.carmonDerivBound_nonneg m]
    | succ n =>
      let F_v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ :=
        fun v s ↦ Optimization.carmonZeroChain (n + 1) (x + s • v)
      let g0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ :=
        fun v s ↦ -Optimization.carmonZeroChainPsi 1 *
          Optimization.carmonZeroChainPhi (x 0 + v 0 * s)
      let gp : ℝ → EuclideanSpace ℝ (Fin (n + 1)) → Fin n → ℝ → ℝ :=
        fun ε v i s ↦
          Optimization.carmonZeroChainPsi (ε * x i.castSucc + (ε * v i.castSucc) * s) *
            Optimization.carmonZeroChainPhi (ε * x i.succ + (ε * v i.succ) * s)
      let gi : EuclideanSpace ℝ (Fin (n + 1)) → Fin n → ℝ → ℝ :=
        fun v i s ↦ gp (-1) v i s - gp 1 v i s
      have heq_F : ∀ v, F_v v = g0 v + fun s ↦ ∑ i : Fin n, gi v i s := fun v ↦ by
        ext s
        simp only [F_v, g0, gi, gp, Optimization.carmonZeroChain_succ, Pi.add_apply,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, neg_one_mul, one_mul]
        ring_nf
      have hcd_pair : ∀ (ε : ℝ) (v : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n),
          ContDiffAt ℝ m (gp ε v i) 0 := fun ε v i ↦
        (((Optimization.contDiff_carmonZeroChainPsi.comp
            (contDiff_const.add (contDiff_const.mul contDiff_id))).mul
          (Optimization.contDiff_carmonZeroChainPhi.comp
            (contDiff_const.add (contDiff_const.mul contDiff_id)))).of_le
          (WithTop.coe_le_coe.mpr le_top)).contDiffAt
      have hcd0 : ∀ v, ContDiffAt ℝ m (g0 v) 0 := fun v ↦
        ((contDiff_const.mul (Optimization.contDiff_carmonZeroChainPhi.comp
          (contDiff_const.add (contDiff_const.mul contDiff_id)))).of_le
          (WithTop.coe_le_coe.mpr le_top)).contDiffAt
      have hcdi : ∀ v (i : Fin n), ContDiffAt ℝ m (gi v i) 0 :=
        fun v i ↦ (hcd_pair (-1) v i).sub (hcd_pair 1 v i)
      have hiter_F : ∀ v,
          Optimization.iteratedDirectionalDeriv (Optimization.carmonZeroChain (n + 1)) m x v =
            iteratedDeriv m (g0 v) 0 + ∑ i : Fin n, iteratedDeriv m (gi v i) 0 := fun v ↦ by
        have hdir := iteratedDeriv_comp_add_smul (Optimization.carmonZeroChain (n + 1))
          (Optimization.contDiff_carmonZeroChain (n + 1)) m x v 0
        simp only [zero_smul, add_zero] at hdir
        rw [← hdir]
        change iteratedDeriv m (F_v v) 0 = _
        rw [heq_F v, iteratedDeriv_add (hcd0 v) (ContDiffAt.sum fun i _ ↦ hcdi v i),
          iteratedDeriv_fun_sum fun i _ ↦ hcdi v i]
      have hg0_eq : g0 u = g0 w := by
        ext s
        have hw0 : w 0 = u 0 := by
          rw [prefixProj_apply]
          split_ifs with h
          · rfl
          · dsimp at h; omega
        simp only [g0, hw0]
      have hdiff_eq :
          Optimization.iteratedDirectionalDeriv (Optimization.carmonZeroChain (n + 1)) m x u -
            Optimization.iteratedDirectionalDeriv (Optimization.carmonZeroChain (n + 1)) m x w =
            ∑ i : Fin n, (iteratedDeriv m (gi u i) 0 - iteratedDeriv m (gi w i) 0) := by
        rw [hiter_F u, hiter_F w, hg0_eq]
        simp [← Finset.sum_sub_distrib]
      have hterm_zero_of_lt : ∀ i : Fin n, i.val + 1 < k →
          iteratedDeriv m (gi u i) 0 - iteratedDeriv m (gi w i) 0 = 0 := fun i hi ↦ by
        have hw1 : w i.castSucc = u i.castSucc := by
          rw [prefixProj_apply]
          split_ifs with h
          · rfl
          · dsimp at h; omega
        have hw2 : w i.succ = u i.succ := by
          rw [prefixProj_apply]
          split_ifs with h
          · rfl
          · dsimp at h; omega
        have hgi_eq : gi u i = gi w i := by
          ext s; simp only [gi, gp, hw1, hw2]
        rw [hgi_eq, sub_self]
      have hterm_zero_of_ge : ∀ i : Fin n, k ≤ i.val →
          iteratedDeriv m (gi u i) 0 - iteratedDeriv m (gi w i) 0 = 0 := fun i hi ↦ by
        have habs : |x i.castSucc| ≤ 1 / 4 :=
          Optimization.abs_le_of_vecProg_le (by simpa [k] using hi)
        have hp_zero : ∀ (ε : ℝ), |ε| = 1 → ∀ v : EuclideanSpace ℝ (Fin (n + 1)),
            iteratedDeriv m (gp ε v i) 0 = 0 := fun ε hε v ↦ by
          have hp1 : ContDiffAt ℝ m (fun s : ℝ ↦
              Optimization.carmonZeroChainPsi (ε * x i.castSucc + (ε * v i.castSucc) * s)) 0 :=
            ((Optimization.contDiff_carmonZeroChainPsi.comp
              (contDiff_const.add (contDiff_const.mul contDiff_id))).of_le
              (WithTop.coe_le_coe.mpr le_top)).contDiffAt
          have hp2 : ContDiffAt ℝ m (fun s : ℝ ↦
              Optimization.carmonZeroChainPhi (ε * x i.succ + (ε * v i.succ) * s)) 0 :=
            ((Optimization.contDiff_carmonZeroChainPhi.comp
              (contDiff_const.add (contDiff_const.mul contDiff_id))).of_le
              (WithTop.coe_le_coe.mpr le_top)).contDiffAt
          dsimp only [gp]
          rw [iteratedDeriv_fun_mul hp1 hp2]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [iteratedDeriv_comp_linear Optimization.contDiff_carmonZeroChainPsi, mul_zero,
            add_zero]
          have hle_half : ε * x i.castSucc ≤ 1 / 2 := by
            have h1 : |ε * x i.castSucc| ≤ 1 / 4 := by rw [abs_mul, hε, one_mul]; exact habs
            linarith [(abs_le.mp h1).2]
          rw [Optimization.iteratedDeriv_carmonZeroChainPsi_of_le j hle_half, mul_zero,
            mul_zero, zero_mul]
        have hgi0 : ∀ v, iteratedDeriv m (gi v i) 0 = 0 := fun v ↦ by
          change iteratedDeriv m (gp (-1) v i - gp 1 v i) 0 = 0
          rw [iteratedDeriv_sub (hcd_pair (-1) v i) (hcd_pair 1 v i),
            hp_zero (-1) (by norm_num) v, hp_zero 1 (by norm_num) v, sub_zero]
        rw [hgi0 u, hgi0 w, sub_zero]
      have hsingle_pair : ∀ i : Fin n, i.val + 1 = k → ∀ (ε : ℝ), |ε| = 1 →
          |iteratedDeriv m (gp ε u i) 0 - iteratedDeriv m (gp ε w i) 0| ≤
            ∑ j ∈ Finset.range (m + 1),
              (m.choose j : ℝ) * Optimization.carmonPsiDerivBound j *
                Optimization.carmonPhiDerivBound (m - j) := fun i hi ε hε ↦ by
        have hw1 : w i.castSucc = u i.castSucc := by
          rw [prefixProj_apply]
          split_ifs with h
          · rfl
          · dsimp at h; omega
        have hw2 : w i.succ = 0 := by
          rw [prefixProj_apply]
          split_ifs with h
          · dsimp at h; omega
          · rfl
        have hexpand : ∀ v : EuclideanSpace ℝ (Fin (n + 1)),
            iteratedDeriv m (gp ε v i) 0 = ∑ j ∈ Finset.range (m + 1),
              (m.choose j : ℝ) *
                ((ε * v i.castSucc) ^ j *
                  iteratedDeriv j Optimization.carmonZeroChainPsi (ε * x i.castSucc)) *
                ((ε * v i.succ) ^ (m - j) *
                  iteratedDeriv (m - j) Optimization.carmonZeroChainPhi (ε * x i.succ)) := by
          intro v
          have hp1 : ContDiffAt ℝ m (fun s : ℝ ↦
              Optimization.carmonZeroChainPsi (ε * x i.castSucc + (ε * v i.castSucc) * s)) 0 :=
            ((Optimization.contDiff_carmonZeroChainPsi.comp
              (contDiff_const.add (contDiff_const.mul contDiff_id))).of_le
              (WithTop.coe_le_coe.mpr le_top)).contDiffAt
          have hp2 : ContDiffAt ℝ m (fun s : ℝ ↦
              Optimization.carmonZeroChainPhi (ε * x i.succ + (ε * v i.succ) * s)) 0 :=
            ((Optimization.contDiff_carmonZeroChainPhi.comp
              (contDiff_const.add (contDiff_const.mul contDiff_id))).of_le
              (WithTop.coe_le_coe.mpr le_top)).contDiffAt
          dsimp only [gp]
          rw [iteratedDeriv_fun_mul hp1 hp2]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [iteratedDeriv_comp_linear Optimization.contDiff_carmonZeroChainPsi,
            iteratedDeriv_comp_linear Optimization.contDiff_carmonZeroChainPhi,
            mul_zero, add_zero, mul_zero, add_zero]
        rw [hexpand u, hexpand w, Finset.sum_range_succ, Finset.sum_range_succ]
        have hlast :
            (m.choose m : ℝ) *
              ((ε * u i.castSucc) ^ m *
                iteratedDeriv m Optimization.carmonZeroChainPsi (ε * x i.castSucc)) *
              ((ε * u i.succ) ^ (m - m) *
                iteratedDeriv (m - m) Optimization.carmonZeroChainPhi (ε * x i.succ)) =
            (m.choose m : ℝ) *
              ((ε * w i.castSucc) ^ m *
                iteratedDeriv m Optimization.carmonZeroChainPsi (ε * x i.castSucc)) *
              ((ε * w i.succ) ^ (m - m) *
                iteratedDeriv (m - m) Optimization.carmonZeroChainPhi (ε * x i.succ)) := by
          rw [Nat.sub_self, pow_zero, pow_zero, hw1]
        have hw_head : (∑ j ∈ Finset.range m,
            (m.choose j : ℝ) *
              ((ε * w i.castSucc) ^ j *
                iteratedDeriv j Optimization.carmonZeroChainPsi (ε * x i.castSucc)) *
              ((ε * w i.succ) ^ (m - j) *
                iteratedDeriv (m - j) Optimization.carmonZeroChainPhi (ε * x i.succ))) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hjm : m - j ≠ 0 := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hj)
          rw [hw2, mul_zero, zero_pow hjm, zero_mul, mul_zero]
        rw [hlast, hw_head, zero_add, add_sub_cancel_right]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hsub_le : ∑ j ∈ Finset.range m,
            |(m.choose j : ℝ) *
              ((ε * u i.castSucc) ^ j *
                iteratedDeriv j Optimization.carmonZeroChainPsi (ε * x i.castSucc)) *
              ((ε * u i.succ) ^ (m - j) *
                iteratedDeriv (m - j) Optimization.carmonZeroChainPhi (ε * x i.succ))| ≤
            ∑ j ∈ Finset.range m,
              (m.choose j : ℝ) * Optimization.carmonPsiDerivBound j *
                Optimization.carmonPhiDerivBound (m - j) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hu1 : |u i.castSucc| ≤ 1 := by simpa [hu] using abs_coord_le_norm u i.castSucc
          have hu2 : |u i.succ| ≤ 1 := by simpa [hu] using abs_coord_le_norm u i.succ
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
            abs_pow, abs_pow, abs_mul, abs_mul, hε, one_mul, one_mul]
          have hp1 : |u i.castSucc| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg _) hu1
          have hp2 : |u i.succ| ^ (m - j) ≤ 1 := pow_le_one₀ (abs_nonneg _) hu2
          calc (m.choose j : ℝ) *
                (|u i.castSucc| ^ j *
                  |iteratedDeriv j Optimization.carmonZeroChainPsi (ε * x i.castSucc)|) *
                (|u i.succ| ^ (m - j) *
                  |iteratedDeriv (m - j) Optimization.carmonZeroChainPhi (ε * x i.succ)|)
              ≤ (m.choose j : ℝ) * (1 * Optimization.carmonPsiDerivBound j) *
                  (1 * Optimization.carmonPhiDerivBound (m - j)) := by
                have hψb := carmonPsiDerivBound_nonneg' j
                have hφb := carmonPhiDerivBound_nonneg' (m - j)
                gcongr
                · exact abs_carmonZeroChainPsi_iteratedDeriv_le j _
                · exact abs_carmonZeroChainPhi_iteratedDeriv_le (m - j) _
            _ = (m.choose j : ℝ) * Optimization.carmonPsiDerivBound j *
                  Optimization.carmonPhiDerivBound (m - j) := by ring
        refine hsub_le.trans ?_
        rw [Finset.sum_range_succ]
        have hlast_nn : 0 ≤ (m.choose m : ℝ) * Optimization.carmonPsiDerivBound m *
            Optimization.carmonPhiDerivBound (m - m) :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (carmonPsiDerivBound_nonneg' m))
            (carmonPhiDerivBound_nonneg' (m - m))
        linarith
      have hsingle_gi : ∀ i : Fin n, i.val + 1 = k →
          |iteratedDeriv m (gi u i) 0 - iteratedDeriv m (gi w i) 0| ≤
            Optimization.carmonDerivBound m := fun i hi ↦ by
        have hrew : iteratedDeriv m (gi u i) 0 - iteratedDeriv m (gi w i) 0 =
            (iteratedDeriv m (gp (-1) u i) 0 - iteratedDeriv m (gp (-1) w i) 0) -
              (iteratedDeriv m (gp 1 u i) 0 - iteratedDeriv m (gp 1 w i) 0) := by
          change iteratedDeriv m (gp (-1) u i - gp 1 u i) 0 -
              iteratedDeriv m (gp (-1) w i - gp 1 w i) 0 = _
          rw [iteratedDeriv_sub (hcd_pair (-1) u i) (hcd_pair 1 u i),
            iteratedDeriv_sub (hcd_pair (-1) w i) (hcd_pair 1 w i)]
          ring
        rw [hrew]
        refine (abs_sub _ _).trans ?_
        have h1 := hsingle_pair i hi (-1) (by norm_num)
        have h2 := hsingle_pair i hi 1 (by norm_num)
        rw [Optimization.carmonDerivBound_def]
        linarith [carmonPhiDerivBound_nonneg' m]
      rw [hdiff_eq]
      by_cases hk_lt : k - 1 < n
      · let i₀ : Fin n := ⟨k - 1, hk_lt⟩
        have hsum : (∑ i : Fin n, (iteratedDeriv m (gi u i) 0 - iteratedDeriv m (gi w i) 0)) =
            iteratedDeriv m (gi u i₀) 0 - iteratedDeriv m (gi w i₀) 0 := by
          rw [Finset.sum_eq_single i₀]
          · intro i _ hi
            have hne : i.val ≠ k - 1 := fun h ↦ hi (Fin.ext h)
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact hterm_zero_of_lt i (by omega)
            · exact hterm_zero_of_ge i (by omega)
          · simp
        rw [hsum]
        exact hsingle_gi i₀ (by dsimp [i₀]; omega)
      · have hsum0 : (∑ i : Fin n, (iteratedDeriv m (gi u i) 0 - iteratedDeriv m (gi w i) 0)) =
            0 := Finset.sum_eq_zero fun i _ ↦ hterm_zero_of_lt i (by omega)
        rw [hsum0, abs_zero]
        exact Optimization.carmonDerivBound_nonneg m

private lemma norm_iteratedFDeriv_carmonZeroChain_sub_T0_order_ge_two_le {T m : ℕ} (hm : 2 ≤ m)
    (x : EuclideanSpace ℝ (Fin T)) :
    ‖iteratedFDeriv ℝ m (Optimization.carmonZeroChain T) x - noisyZeroChainT0 T m x‖ ≤
      Optimization.carmonDerivBound m := by
  let L := iteratedFDeriv ℝ m (Optimization.carmonZeroChain T) x - noisyZeroChainT0 T m x
  have hsym : ∀ (σ : Equiv.Perm (Fin m)) (v : Fin m → EuclideanSpace ℝ (Fin T)),
      L (v ∘ σ) = L v := fun σ v ↦ by
    change iteratedFDeriv ℝ m (Optimization.carmonZeroChain T) x (v ∘ σ) -
        noisyZeroChainT0 T m x (v ∘ σ) =
      iteratedFDeriv ℝ m (Optimization.carmonZeroChain T) x v - noisyZeroChainT0 T m x v
    rw [Optimization.iteratedFDeriv_perm_eq
        ((Optimization.contDiff_carmonZeroChain T).of_le (by simp)).contDiffAt σ v,
      noisyZeroChainT0_perm_eq T m x σ v]
  refine Optimization.norm_le_of_symmetric_diag_bound L hsym
    (Optimization.carmonDerivBound_nonneg m) fun h ↦ ?_
  by_cases hh : h = 0
  · subst hh
    have hm0 : 0 < m := by omega
    have h01 : iteratedFDeriv ℝ m (Optimization.carmonZeroChain T) x (fun _ ↦ 0) = 0 :=
      ContinuousMultilinearMap.map_coord_zero _ ⟨0, hm0⟩ rfl
    have h02 : noisyZeroChainT0 T m x (fun _ ↦ 0) = 0 :=
      ContinuousMultilinearMap.map_coord_zero _ ⟨0, hm0⟩ rfl
    simp only [L, sub_apply, h01, h02, sub_self, abs_zero, norm_zero]
    exact mul_nonneg (Optimization.carmonDerivBound_nonneg m) (by positivity)
  · have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hh
    let u : EuclideanSpace ℝ (Fin T) := (‖h‖⁻¹) • h
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hpos.ne']
    let w : EuclideanSpace ℝ (Fin T) := prefixProj (Optimization.vecProg (1 / 4) x) u
    have hscale : L (fun _ ↦ h) = ‖h‖ ^ m * L (fun _ ↦ u) := by
      have hh' : (fun _ : Fin m ↦ h) = fun _ : Fin m ↦ ‖h‖ • u := by
        ext _; simp [u, smul_smul, mul_inv_cancel₀ hpos.ne']
      rw [hh', L.map_smul_univ, smul_eq_mul, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    have hL_eq : L (fun _ ↦ u) =
        Optimization.iteratedDirectionalDeriv (Optimization.carmonZeroChain T) m x u -
          Optimization.iteratedDirectionalDeriv (Optimization.carmonZeroChain T) m x w := rfl
    rw [hscale, abs_mul, abs_pow, abs_norm, hL_eq, mul_comm (Optimization.carmonDerivBound m)]
    exact mul_le_mul_of_nonneg_left
      (abs_iteratedDirectionalDeriv_carmonZeroChain_sub_proj_unit_le hm x u hu) (by positivity)

/-- Uniform operator-norm bound `‖D^{r+1} h(x) - T₀ (r + 1) x‖ ≤ Optimization.carmonLipschitz r`
for all `r : ℕ` and all `x : EuclideanSpace ℝ (Fin T)`. -/
theorem norm_iteratedFDeriv_carmonZeroChain_sub_noisyZeroChainT0_le (T r : ℕ)
    (x : EuclideanSpace ℝ (Fin T)) :
    ‖iteratedFDeriv ℝ (r + 1) (Optimization.carmonZeroChain T) x -
        noisyZeroChainT0 T (r + 1) x‖ ≤
      Optimization.carmonLipschitz r := by
  cases r with
  | zero =>
    rw [Optimization.carmonLipschitz_zero]
    exact norm_iteratedFDeriv_carmonZeroChain_sub_T0_order_one_le T x
  | succ r =>
    rw [Optimization.carmonLipschitz_succ]
    exact norm_iteratedFDeriv_carmonZeroChain_sub_T0_order_ge_two_le (by omega) x

/-- Stochastic zero-chain oracle (`\label{lem:lower_bound_3}`, `main.tex:1144-1147`) constructed
on `Ξ = Bool` via the symmetric coordinate-prefix truncation `noisyZeroChainT0`. -/
def noisyZeroChainOracle (T q : ℕ) (ρ : ℝ) : StochasticHighOrderOracle T q Bool where
  val x _ := Optimization.carmonZeroChain T x
  deriv r x b :=
    iteratedFDeriv ℝ (r.val + 1) (Optimization.carmonZeroChain T) x +
      ((if b then 1 / ρ else 0) - 1) •
        (iteratedFDeriv ℝ (r.val + 1) (Optimization.carmonZeroChain T) x -
          noisyZeroChainT0 T (r.val + 1) x)

@[simp, grind =]
theorem noisyZeroChainOracle_val (T q : ℕ) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin T)) (b : Bool) :
    (noisyZeroChainOracle T q ρ).val x b = Optimization.carmonZeroChain T x := by
  unfold noisyZeroChainOracle; rfl

@[simp, grind =]
theorem noisyZeroChainOracle_deriv (T q : ℕ) (ρ : ℝ) (r : Fin q)
    (x : EuclideanSpace ℝ (Fin T)) (b : Bool) :
    (noisyZeroChainOracle T q ρ).deriv r x b =
      iteratedFDeriv ℝ (r.val + 1) (Optimization.carmonZeroChain T) x +
        ((if b then 1 / ρ else 0) - 1) •
          (iteratedFDeriv ℝ (r.val + 1) (Optimization.carmonZeroChain T) x -
            noisyZeroChainT0 T (r.val + 1) x) := by
  unfold noisyZeroChainOracle; rfl

private lemma tensorProg_smul_add_smul_le {T m : ℕ}
    {A B : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin T)) ℝ}
    (a c : ℝ) {k : ℕ} (hA : Optimization.tensorProg A ≤ k)
    (hB : Optimization.tensorProg B ≤ k) :
    Optimization.tensorProg (a • A + c • B) ≤ k := by
  rw [Optimization.tensorProg_le_iff] at hA hB ⊢
  intro j hj
  simp [hA j hj, hB j hj]

/-- `noisyZeroChainOracle T q ρ` forms a probability-`ρ` zero-chain under `bernoulliProbMeasure ρ`
(`\label{lem:lower_bound_3}`, part 1, `main.tex:1148-1166`). -/
theorem noisyZeroChainOracle_isProbZeroChain (T q : ℕ) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    IsOracleProbZeroChain (noisyZeroChainOracle T q ρ)
      (bernoulliProbMeasure ρ hρ₀ hρ₁) ρ := by
  rw [isOracleProbZeroChain_iff, Optimization.isProbZeroChain_iff]
  have : IsProbabilityMeasure (bernoulliProbMeasure ρ hρ₀ hρ₁) :=
    isProbabilityMeasure_bernoulliProbMeasure hρ₀ hρ₁
  have hfalse_le : ∀ x (r : Fin q),
      Optimization.tensorProg ((noisyZeroChainOracle T q ρ).deriv r x false) ≤
        Optimization.vecProg (1 / 4) x := fun x r ↦ by
    have heq : (noisyZeroChainOracle T q ρ).deriv r x false =
        noisyZeroChainT0 T (r.val + 1) x := by
      simp [noisyZeroChainOracle_deriv]
    rw [heq]
    exact tensorProg_noisyZeroChainT0_le T (r.val + 1) x
  have htrue_le : ∀ x (r : Fin q),
      Optimization.tensorProg ((noisyZeroChainOracle T q ρ).deriv r x true) ≤
        Optimization.vecProg (1 / 4) x + 1 := fun x r ↦ by
    have heq : (noisyZeroChainOracle T q ρ).deriv r x true =
        (1 / ρ) • iteratedFDeriv ℝ (r.val + 1) (Optimization.carmonZeroChain T) x +
          (1 - 1 / ρ) • noisyZeroChainT0 T (r.val + 1) x := by
      ext v; simp [noisyZeroChainOracle_deriv]; ring
    rw [heq]
    have hD : Optimization.tensorProg
        (iteratedFDeriv ℝ (r.val + 1) (Optimization.carmonZeroChain T) x) ≤
          Optimization.vecProg (1 / 4) x + 1 := by
      rw [← Optimization.fderivProg_def]
      exact (Optimization.fderivProg_carmonZeroChain_le (r.val + 1) T x).trans
        (Nat.add_le_add_right (Optimization.vecProg_mono (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) x) 1)
    have hT0 := (tensorProg_noisyZeroChainT0_le T (r.val + 1) x).trans (Nat.le_succ _)
    exact tensorProg_smul_add_smul_le (1 / ρ) (1 - 1 / ρ) hD hT0
  refine ⟨hρ₀, ae_of_all (bernoulliProbMeasure ρ hρ₀ hρ₁) fun b x ↦ ?_, ?_⟩
  · rw [Optimization.oracleProg_le_iff]
    intro r
    refine Fin.cases ?_ (fun r' ↦ ?_) r
    · rw [oracleToChain_zero, Optimization.tensorProg_zero]
      exact Nat.zero_le _
    · rw [oracleToChain_succ]
      cases b
      · exact (hfalse_le x r').trans (Nat.le_succ _)
      · exact htrue_le x r'
  · have hsub : {b : Bool | ∃ x : EuclideanSpace ℝ (Fin T),
        Optimization.vecProg (1 / 4) x <
          Optimization.oracleProg (oracleToChain (noisyZeroChainOracle T q ρ) x b)} ⊆
        {true} := by
      intro b ⟨x, hx⟩
      cases b
      · exfalso
        have hle : Optimization.oracleProg
            (oracleToChain (noisyZeroChainOracle T q ρ) x false) ≤
              Optimization.vecProg (1 / 4) x := by
          rw [Optimization.oracleProg_le_iff]
          intro r
          refine Fin.cases ?_ (fun r' ↦ ?_) r
          · rw [oracleToChain_zero, Optimization.tensorProg_zero]
            exact Nat.zero_le _
          · rw [oracleToChain_succ]
            exact hfalse_le x r'
        omega
      · exact Set.mem_singleton true
    exact (measureReal_mono hsub).trans_eq (bernoulliProbMeasure_real_singleton_true hρ₀ hρ₁)

/-- Unbiasedness of `noisyZeroChainOracle T q ρ` (`\label{lem:lower_bound_3}`, part 2,
`main.tex:1150`): both value and `r`-th derivative estimators are integrable and unbiased. -/
theorem noisyZeroChainOracle_unbiased (T q : ℕ) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    let ν := bernoulliProbMeasure ρ hρ₀.le hρ₁
    (∀ x, Integrable ((noisyZeroChainOracle T q ρ).val x) ν ∧
        ∫ b, (noisyZeroChainOracle T q ρ).val x b ∂ν = Optimization.carmonZeroChain T x) ∧
      ∀ (r : Fin q) (x : EuclideanSpace ℝ (Fin T)),
        Integrable ((noisyZeroChainOracle T q ρ).deriv r x) ν ∧
          ∫ b, (noisyZeroChainOracle T q ρ).deriv r x b ∂ν =
            iteratedFDeriv ℝ (r.val + 1) (Optimization.carmonZeroChain T) x := by
  intro ν
  have : IsProbabilityMeasure ν := isProbabilityMeasure_bernoulliProbMeasure hρ₀.le hρ₁
  refine ⟨fun x ↦ ⟨integrable_const _, ?_⟩, fun r x ↦ ?_⟩
  · simp_rw [noisyZeroChainOracle_val]
    rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
  · refine ⟨ProbabilityTheory.integrable_bernoulliMeasure true false ⟨ρ, hρ₀.le, hρ₁⟩ _, ?_⟩
    rw [show ν = bernoulliProbMeasure ρ hρ₀.le hρ₁ from rfl, bernoulliProbMeasure_def,
      ProbabilityTheory.integral_bernoulliMeasure]
    ext v
    simp only [noisyZeroChainOracle_deriv, add_apply, smul_apply, smul_eq_mul,
      Bool.false_eq_true, ↓reduceIte]
    field_simp [hρ₀.ne']
    ring

private lemma bernoulli_coeff_rpow_le {ρ p : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hp₁ : 1 ≤ p) :
    ρ * ((1 - ρ) / ρ) ^ p + (1 - ρ) ≤ 2 / ρ ^ (p - 1) := by
  have hp_sub : 0 ≤ p - 1 := sub_nonneg.mpr hp₁
  have ha₀ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ₁
  have ha₁ : 1 - ρ ≤ 1 := by linarith
  have hdiv : ((1 - ρ) / ρ) ^ p = (1 - ρ) ^ p / ρ ^ p := Real.div_rpow ha₀ hρ₀.le p
  have hrp : ρ ^ p = ρ * ρ ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring]
    rw [Real.rpow_add hρ₀, Real.rpow_one]
  have h1 : ρ * ((1 - ρ) / ρ) ^ p = (1 - ρ) ^ p / ρ ^ (p - 1) := by
    rw [hdiv, hrp]
    field_simp [hρ₀.ne', (Real.rpow_pos_of_pos hρ₀ (p - 1)).ne']
  have h2 : 1 - ρ = (1 - ρ) * ρ ^ (p - 1) / ρ ^ (p - 1) := by
    field_simp [(Real.rpow_pos_of_pos hρ₀ (p - 1)).ne']
  have hnum1 : (1 - ρ) ^ p ≤ 1 := Real.rpow_le_one ha₀ ha₁ (by linarith)
  have hnum2 : (1 - ρ) * ρ ^ (p - 1) ≤ 1 :=
    (mul_le_mul ha₁ (Real.rpow_le_one hρ₀.le hρ₁ hp_sub) (Real.rpow_nonneg hρ₀.le _)
      zero_le_one).trans_eq (one_mul 1)
  calc ρ * ((1 - ρ) / ρ) ^ p + (1 - ρ)
      = (1 - ρ) ^ p / ρ ^ (p - 1) + (1 - ρ) * ρ ^ (p - 1) / ρ ^ (p - 1) := by rw [h1, ← h2]
    _ = ((1 - ρ) ^ p + (1 - ρ) * ρ ^ (p - 1)) / ρ ^ (p - 1) := (add_div _ _ _).symm
    _ ≤ 2 / ρ ^ (p - 1) := div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg hρ₀.le _)

/-- `p`-th central moment bound for `noisyZeroChainOracle T q ρ` (`\label{lem:lower_bound_3}`,
part 3, `main.tex:1150, 1168-1175`), valid for all `1 ≤ p` (including `1 ≤ p ≤ 2`). -/
theorem noisyZeroChainOracle_moment_bound (T q : ℕ) {ρ p : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hp₁ : 1 ≤ p) (r : Fin q) (x : EuclideanSpace ℝ (Fin T)) :
    let ν := bernoulliProbMeasure ρ hρ₀.le hρ₁
    let D := iteratedFDeriv ℝ (r.val + 1) (Optimization.carmonZeroChain T) x
    Integrable (fun b ↦ ‖(noisyZeroChainOracle T q ρ).deriv r x b - D‖ ^ p) ν ∧
      ∫ b, ‖(noisyZeroChainOracle T q ρ).deriv r x b - D‖ ^ p ∂ν ≤
        2 * (Optimization.carmonLipschitz r.val) ^ p / ρ ^ (p - 1) := by
  intro ν D
  refine ⟨ProbabilityTheory.integrable_bernoulliMeasure true false ⟨ρ, hρ₀.le, hρ₁⟩ _, ?_⟩
  rw [show ν = bernoulliProbMeasure ρ hρ₀.le hρ₁ from rfl, bernoulliProbMeasure_def,
    ProbabilityTheory.integral_bernoulliMeasure]
  let M := D - noisyZeroChainT0 T (r.val + 1) x
  have hM : ‖M‖ ≤ Optimization.carmonLipschitz r.val :=
    norm_iteratedFDeriv_carmonZeroChain_sub_noisyZeroChainT0_le T r.val x
  have hdiff_true : ‖(noisyZeroChainOracle T q ρ).deriv r x true - D‖ = ((1 - ρ) / ρ) * ‖M‖ := by
    have heq : (noisyZeroChainOracle T q ρ).deriv r x true - D = (1 / ρ - 1) • M := by
      simp [noisyZeroChainOracle_deriv, D, M]
    have hcoeff : 1 / ρ - 1 = (1 - ρ) / ρ := by field_simp [hρ₀.ne']
    rw [heq, norm_smul, Real.norm_eq_abs, hcoeff,
      abs_of_nonneg (div_nonneg (sub_nonneg.mpr hρ₁) hρ₀.le)]
  have hdiff_false : ‖(noisyZeroChainOracle T q ρ).deriv r x false - D‖ = ‖M‖ := by
    have heq : (noisyZeroChainOracle T q ρ).deriv r x false - D = (-1 : ℝ) • M := by
      simp [noisyZeroChainOracle_deriv, D, M]
    rw [heq, norm_smul, norm_neg, norm_one, one_mul]
  rw [smul_eq_mul, smul_eq_mul, hdiff_true, hdiff_false,
    Real.mul_rpow (div_nonneg (sub_nonneg.mpr hρ₁) hρ₀.le) (norm_nonneg M)]
  have hfac : ρ * (((1 - ρ) / ρ) ^ p * ‖M‖ ^ p) + (1 - ρ) * ‖M‖ ^ p =
      (ρ * ((1 - ρ) / ρ) ^ p + (1 - ρ)) * ‖M‖ ^ p := by ring
  rw [hfac]
  have hMp : ‖M‖ ^ p ≤ (Optimization.carmonLipschitz r.val) ^ p :=
    Real.rpow_le_rpow (norm_nonneg M) hM (by linarith)
  have hcoeff := bernoulli_coeff_rpow_le hρ₀ hρ₁ hp₁
  calc (ρ * ((1 - ρ) / ρ) ^ p + (1 - ρ)) * ‖M‖ ^ p
      ≤ (2 / ρ ^ (p - 1)) * (Optimization.carmonLipschitz r.val) ^ p :=
        mul_le_mul hcoeff hMp (Real.rpow_nonneg (norm_nonneg M) p)
          (div_nonneg (by norm_num) (Real.rpow_nonneg hρ₀.le _))
    _ = 2 * (Optimization.carmonLipschitz r.val) ^ p / ρ ^ (p - 1) := by ring

end StochasticZeroChainOracle

end Papers.arxiv_2510_10690

end
