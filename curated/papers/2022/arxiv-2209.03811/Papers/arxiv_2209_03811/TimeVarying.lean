module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Chung-Yiu Yau, Hoi-To Wai,
   "Multi-agent Performative Prediction with Greedy Deployment and Consensus Seeking Agents",
   arXiv:2209.03811 (v1), https://arxiv.org/abs/2209.03811. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03811.Trajectory

import Papers.arxiv_2209_03811.Auxiliary
import Papers.arxiv_2209_03811.Consensus
import Papers.arxiv_2209_03811.Descent
import Papers.arxiv_2209_03811.Lyapunov

/-!
# Time-Varying Graph Extension for DSGD-GD (`arXiv:2209.03811v1`, Appendix F)

Block-connected time-varying mixing (`IsBConnectedMixing`, Assumption `A7` at `main.tex:1288`), the
periodic-strong-connectivity bridge via `Matrix.norm_kronIdMap_timeVaryingTransition_sub_le`
and concrete witness `Matrix.lazyPeriodicFinThree`, block error functionals, repaired block
descent (`Lemma 8`, `main.tex:1304`) and block consensus (`Lemma 9`, `main.tex:1352`), and the
weighted block Lyapunov convergence analysis under standard Lean axioms, from Qiang Li, Chung-Yiu
Yau, and Hoi-To Wai, *Multi-agent Performative Prediction with Greedy Deployment and Consensus
Seeking Agents* (`arXiv:2209.03811v1`, 2022-09-08).

## Main declarations

* Mixing & bridge: `Papers.arxiv_2209_03811.IsBConnectedMixing`,
  `Papers.arxiv_2209_03811.timeVaryingTransition_sub_completeConsensus_eq`,
  `Papers.arxiv_2209_03811.isBConnectedMixing_of_isPeriodicStronglyConnected`,
  `Papers.arxiv_2209_03811.isBConnectedMixing_lazyPeriodicFinThree`.
* Block errors & Lemmas 8--9: `Papers.arxiv_2209_03811.blockIterateError`,
  `Papers.arxiv_2209_03811.blockConsensusError`,
  `Papers.arxiv_2209_03811.descent_lemma_block`,
  `Papers.arxiv_2209_03811.consensus_lemma_block`,
  `Papers.arxiv_2209_03811.consensus_lemma_block_contraction`.
* Block Lyapunov & convergence: `Papers.arxiv_2209_03811.blockLyapSeq`,
  `Papers.arxiv_2209_03811.blockLyapSeq_one_step`,
  `Papers.arxiv_2209_03811.blockLyapSeq_unroll`,
  `Papers.arxiv_2209_03811.dsgdGd_timeVarying_convergence`.

## Source correspondence

* Appendix F (`main.tex:1283-1528`): Assumption `A7` (`main.tex:1288`), `Lemma 8`
  (`main.tex:1304`), `Lemma 9` (`main.tex:1352`), and Eq. (52) (`main.tex:1472`).
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator MeasureTheory ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2209_03811

/-! ### 1. B-Connected Mixing Assumption and Periodic Connectivity Bridge -/

section TimeVaryingMixing

/-- Assumption **A7** (`main.tex:1288`, Appendix F): the sequence `W` of mixing matrices on
`n` agents is doubly stochastic at every step and contracts the consensus-orthogonal subspace
uniformly over every `B`-step window `[s, s + B - 1]` with `B ≥ 1` and `ρbar ∈ (0, 1]`. -/
@[expose, nolint defsWithUnderscore]
def IsBConnectedMixing {n : ℕ} (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (B : ℕ)
    (ρbar : ℝ) : Prop :=
  1 ≤ B ∧ (∀ s : ℕ, W s ∈ doublyStochastic ℝ (Fin n)) ∧ 0 < ρbar ∧ ρbar ≤ 1 ∧
    ∀ s : ℕ,
      ‖Matrix.timeVaryingTransition W (s + B - 1) s - Matrix.completeConsensus (Fin n)‖ ≤ 1 - ρbar

/-- Definitional unfolding of `IsBConnectedMixing`. -/
theorem isBConnectedMixing_def {n : ℕ} (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (B : ℕ)
    (ρbar : ℝ) :
    IsBConnectedMixing W B ρbar ↔
      1 ≤ B ∧ (∀ s : ℕ, W s ∈ doublyStochastic ℝ (Fin n)) ∧ 0 < ρbar ∧ ρbar ≤ 1 ∧
        ∀ s : ℕ,
          ‖Matrix.timeVaryingTransition W (s + B - 1) s - Matrix.completeConsensus (Fin n)‖ ≤
            1 - ρbar := Iff.rfl

/-- Equivalence unfolding `IsBConnectedMixing` for `simp` and `grind`. -/
@[simp, grind =] theorem isBConnectedMixing_iff {n : ℕ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {B : ℕ} {ρbar : ℝ} :
    IsBConnectedMixing W B ρbar ↔
      1 ≤ B ∧ (∀ s : ℕ, W s ∈ doublyStochastic ℝ (Fin n)) ∧ 0 < ρbar ∧ ρbar ≤ 1 ∧
        ∀ s : ℕ,
          ‖Matrix.timeVaryingTransition W (s + B - 1) s - Matrix.completeConsensus (Fin n)‖ ≤
            1 - ρbar := Iff.rfl

private lemma transitionProd_sub_completeConsensus_eq {n : ℕ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} (hW : ∀ r : ℕ, W r ∈ doublyStochastic ℝ (Fin n))
    (s : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    Matrix.transitionProd (fun r ↦ W r - Matrix.completeConsensus (Fin n)) s d =
      Matrix.transitionProd W s d - Matrix.completeConsensus (Fin n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  induction m with
  | zero => simp
  | succ m ih =>
    conv_lhs => rw [Matrix.transitionProd_succ, ih (by omega)]
    conv_rhs => rw [Matrix.transitionProd_succ]
    have hP := Matrix.transitionProd_mem_doublyStochastic hW s (m + 1)
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.mul_completeConsensus_of_mem_doublyStochastic (hW (s + (m + 1))),
      Matrix.completeConsensus_mul_of_mem_doublyStochastic hP,
      Matrix.completeConsensus_mul_self]
    abel

/-- The `timeVaryingTransition` product of the centered matrices `A r = W r - completeConsensus`
equals `timeVaryingTransition W k s - completeConsensus` for all `s ≤ k`. -/
theorem timeVaryingTransition_sub_completeConsensus_eq {n : ℕ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} (hW : ∀ r : ℕ, W r ∈ doublyStochastic ℝ (Fin n))
    {k s : ℕ} (hsk : s ≤ k) :
    Matrix.timeVaryingTransition (fun r ↦ W r - Matrix.completeConsensus (Fin n)) k s =
      Matrix.timeVaryingTransition W k s - Matrix.completeConsensus (Fin n) := by
  rw [Matrix.timeVaryingTransition_of_le _ hsk, Matrix.timeVaryingTransition_of_le _ hsk]
  exact transitionProd_sub_completeConsensus_eq hW s (by omega)

/-- On zero-sum vectors `∑ i, x i = 0`, `kronIdMap (M - completeConsensus)` agrees with
`kronIdMap M`. -/
theorem kronIdMap_sub_completeConsensus_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {x : PiLp 2 fun _ : Fin n ↦ E} (hx : ∑ i : Fin n, x i = 0) :
    Matrix.kronIdMap (M - Matrix.completeConsensus (Fin n)) x = Matrix.kronIdMap M x := by
  ext i
  have hzero : Matrix.kronIdMap (Matrix.completeConsensus (Fin n)) x i = 0 := by
    rw [Matrix.kronIdMap_apply]
    simp only [Matrix.completeConsensus_apply, Fintype.card_fin, ← Finset.smul_sum, hx,
      smul_zero]
  rw [Matrix.kronIdMap_sub, LinearMap.sub_apply, PiLp.sub_apply, hzero, sub_zero]

/-- Upstream bridge from Nedić--Ozdaglar periodic strong connectivity
(`Matrix.IsPeriodicStronglyConnected`) to `IsBConnectedMixing`. -/
theorem isBConnectedMixing_of_isPeriodicStronglyConnected {n B₀ : ℕ} [NeZero n]
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1)
    (hW : ∀ k : ℕ, W k ∈ doublyStochastic ℝ (Fin n))
    (hdiag : ∀ k : ℕ, ∀ i : Fin n, η ≤ W k i i)
    (hpos : ∀ k : ℕ, ∀ i j : Fin n, 0 < W k i j → η ≤ W k i j)
    (hconn : Matrix.IsPeriodicStronglyConnected W B₀) :
    ∃ B : ℕ, ∃ ρbar : ℝ, IsBConnectedMixing W B ρbar := by
  let q : ℝ := 1 - η / (4 * (n : ℝ) ^ 2)
  have h1_le_n : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have hden : 4 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
  have hq₀ : 0 < q := by
    have : η / (4 * (n : ℝ) ^ 2) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    dsimp [q]; linarith
  have hq₁ : q < 1 := by
    have : 0 < η / (4 * (n : ℝ) ^ 2) := by positivity
    dsimp [q]; linarith
  have hB₀_pos : (0 : ℝ) < B₀ := Nat.cast_pos.mpr hconn.one_le
  let r : ℝ := q ^ ((B₀ : ℝ)⁻¹)
  have hr₀ : 0 ≤ r := Real.rpow_nonneg hq₀.le _
  have hr₁ : r < 1 := Real.rpow_lt_one hq₀.le hq₁ (inv_pos.mpr hB₀_pos)
  let C₀ : ℝ := q⁻¹ ^ 2
  have htend : Tendsto (fun M : ℕ ↦ C₀ * r ^ M) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).const_mul C₀
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (htend (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨M + 1, 1 / 2, by omega, hW, by norm_num, by norm_num, fun s ↦ ?_⟩
  let Φdiff :=
    Matrix.timeVaryingTransition W (s + (M + 1) - 1) s - Matrix.completeConsensus (Fin n)
  have hnorm_op : ‖Φdiff‖ ≤ C₀ * r ^ M := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have hmap : ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) Φdiff) x =
        Matrix.kronIdMap (E := ℝ) Φdiff x := by
      ext i; simp [Matrix.kronIdMap_apply, Matrix.mulVec, dotProduct]
    rw [hmap]
    have hkron := Matrix.norm_kronIdMap_timeVaryingTransition_sub_le (E := ℝ) hη₀ hη₁ hW hdiag
      hpos hconn (k := s + (M + 1) - 1) (s := s) (by omega) x
    simpa only [Fintype.card_fin, show s + (M + 1) - 1 - s = M by omega, C₀, r, q] using hkron
  linarith only [hnorm_op, (hM M le_rfl).le]

private lemma lazyPeriodicFinThree_entry {k : ℕ} (hk : Even k) :
    Matrix.lazyPeriodicFinThree k = Matrix.of fun i j : Fin 3 ↦
      if i = 2 ∧ j = 2 then 1 else if i ≠ 2 ∧ j ≠ 2 then 1 / 2 else 0 := by
  rw [Matrix.lazyPeriodicFinThree_def]; simp [hk]

private lemma lazyPeriodicFinThree_entry_odd {k : ℕ} (hk : ¬ Even k) :
    Matrix.lazyPeriodicFinThree k = Matrix.of fun i j : Fin 3 ↦
      if i = 0 ∧ j = 0 then 1 else if i ≠ 0 ∧ j ≠ 0 then 1 / 2 else 0 := by
  rw [Matrix.lazyPeriodicFinThree_def]; simp [hk]

/-- Explicit `B = 2`, `ρbar = 1 / 2` mixing witness on `Matrix.lazyPeriodicFinThree`,
showing `IsBConnectedMixing` holds with `B = 2` despite `lazyPeriodicFinThree` failing `B = 1`
connectivity (`Matrix.lazyPeriodicFinThree_properties`). -/
theorem isBConnectedMixing_lazyPeriodicFinThree :
    IsBConnectedMixing Matrix.lazyPeriodicFinThree 2 (1 / 2) := by
  have hprops := Matrix.lazyPeriodicFinThree_properties (E := ℝ)
  refine ⟨by norm_num, hprops.1, by norm_num, by norm_num, fun s ↦ ?_⟩
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.lazyPeriodicFinThree (s + 1) * Matrix.lazyPeriodicFinThree s -
      Matrix.completeConsensus (Fin 3)
  have hM_def : Matrix.timeVaryingTransition Matrix.lazyPeriodicFinThree (s + 2 - 1) s -
      Matrix.completeConsensus (Fin 3) = M := by
    dsimp [M]
    rw [Matrix.timeVaryingTransition_succ_left _ (by omega), Matrix.timeVaryingTransition_self]
  rw [hM_def, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
  have hmap : ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M) x =
      (WithLp.toLp 2 (M *ᵥ x.ofLp) : EuclideanSpace ℝ (Fin 3)) := by ext i; simp
  rw [hmap]
  have hsq : ‖(WithLp.toLp 2 (M *ᵥ x.ofLp) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 ≤
      ((1 - 1 / 2 : ℝ) * ‖x‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three, Matrix.mulVec, dotProduct]
    change (M 0 0 * x 0 + M 0 1 * x 1 + M 0 2 * x 2) ^ 2 +
        (M 1 0 * x 0 + M 1 1 * x 1 + M 1 2 * x 2) ^ 2 +
        (M 2 0 * x 0 + M 2 1 * x 1 + M 2 2 * x 2) ^ 2 ≤
      (1 - 1 / 2) ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)
    by_cases hs : Even s
    · have hs1 : ¬ Even (s + 1) := by simp [Nat.even_add_one, hs]
      have h0 := lazyPeriodicFinThree_entry hs
      have h1 := lazyPeriodicFinThree_entry_odd hs1
      have hr0 : M 0 0 * x 0 + M 0 1 * x 1 + M 0 2 * x 2 = (x 0 + x 1 - 2 * x 2) / 6 := by
        simp [M, h0, h1, Matrix.mul_apply, Fin.sum_univ_three]; ring
      have hr1 : M 1 0 * x 0 + M 1 1 * x 1 + M 1 2 * x 2 = -(x 0 + x 1 - 2 * x 2) / 12 := by
        simp [M, h0, h1, Matrix.mul_apply, Fin.sum_univ_three]; ring
      have hr2 : M 2 0 * x 0 + M 2 1 * x 1 + M 2 2 * x 2 = -(x 0 + x 1 - 2 * x 2) / 12 := by
        simp [M, h0, h1, Matrix.mul_apply, Fin.sum_univ_three]; ring
      rw [hr0, hr1, hr2]
      have hcs : (x 0 + x 1 - 2 * x 2) ^ 2 ≤ 6 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
        linarith only [sq_nonneg (x 0 - x 1), sq_nonneg (2 * x 0 + x 2),
          sq_nonneg (2 * x 1 + x 2)]
      linarith only [hcs]
    · have hs1 : Even (s + 1) := by simp [Nat.even_add_one, hs]
      have h0 := lazyPeriodicFinThree_entry_odd hs
      have h1 := lazyPeriodicFinThree_entry hs1
      have hr0 : M 0 0 * x 0 + M 0 1 * x 1 + M 0 2 * x 2 = (2 * x 0 - x 1 - x 2) / 12 := by
        simp [M, h0, h1, Matrix.mul_apply, Fin.sum_univ_three]; ring
      have hr1 : M 1 0 * x 0 + M 1 1 * x 1 + M 1 2 * x 2 = (2 * x 0 - x 1 - x 2) / 12 := by
        simp [M, h0, h1, Matrix.mul_apply, Fin.sum_univ_three]; ring
      have hr2 : M 2 0 * x 0 + M 2 1 * x 1 + M 2 2 * x 2 = -(2 * x 0 - x 1 - x 2) / 6 := by
        simp [M, h0, h1, Matrix.mul_apply, Fin.sum_univ_three]; ring
      rw [hr0, hr1, hr2]
      have hcs : (2 * x 0 - x 1 - x 2) ^ 2 ≤ 6 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
        linarith only [sq_nonneg (x 1 - x 2), sq_nonneg (x 0 + 2 * x 1),
          sq_nonneg (x 0 + 2 * x 2)]
      linarith only [hcs]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Existential witness linking `Matrix.lazyPeriodicFinThree` to
`isBConnectedMixing_of_isPeriodicStronglyConnected`. -/
theorem exists_isBConnectedMixing_lazyPeriodicFinThree :
    ∃ B : ℕ, ∃ ρbar : ℝ, IsBConnectedMixing Matrix.lazyPeriodicFinThree B ρbar :=
  ⟨2, 1 / 2, isBConnectedMixing_lazyPeriodicFinThree⟩

end TimeVaryingMixing

/-! ### 2. Block Error Functionals -/

section BlockErrors

variable {Ω : Type*} {d n : ℕ} [MeasurableSpace Ω]

/-- Block iterate error `\Tprm(m, m + B - 1) = ∑ b < B, E[‖θ̄_{m + b} - θps‖^2]` (`L1299`). -/
@[nolint defsWithUnderscore]
noncomputable def blockIterateError (P : Measure Ω)
    (θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)) (θps : EuclideanSpace ℝ (Fin d))
    (B m : ℕ) : ℝ :=
  ∑ b ∈ Finset.range B, ∫ ω, ‖avgIterate (fun i ↦ θ (m + b) i ω) - θps‖ ^ 2 ∂P

/-- Definitional unfolding of `blockIterateError`. -/
theorem blockIterateError_def (P : Measure Ω)
    (θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)) (θps : EuclideanSpace ℝ (Fin d))
    (B m : ℕ) :
    blockIterateError P θ θps B m =
      ∑ b ∈ Finset.range B, ∫ ω, ‖avgIterate (fun i ↦ θ (m + b) i ω) - θps‖ ^ 2 ∂P := by rfl

/-- Nonnegativity of `blockIterateError`. -/
theorem blockIterateError_nonneg (P : Measure Ω)
    (θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)) (θps : EuclideanSpace ℝ (Fin d))
    (B m : ℕ) : 0 ≤ blockIterateError P θ θps B m :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- Block consensus error `\Prm(m, m + B - 1) = ∑ b < B, E[‖Θ_o^{m + b}‖^2]` (`L1299`). -/
@[nolint defsWithUnderscore]
noncomputable def blockConsensusError (P : Measure Ω)
    (θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)) (B m : ℕ) : ℝ :=
  ∑ b ∈ Finset.range B, ∫ ω, ‖consensusError (fun i ↦ θ (m + b) i ω)‖ ^ 2 ∂P

/-- Definitional unfolding of `blockConsensusError`. -/
theorem blockConsensusError_def (P : Measure Ω)
    (θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)) (B m : ℕ) :
    blockConsensusError P θ B m =
      ∑ b ∈ Finset.range B, ∫ ω, ‖consensusError (fun i ↦ θ (m + b) i ω)‖ ^ 2 ∂P := by rfl

/-- Nonnegativity of `blockConsensusError`. -/
theorem blockConsensusError_nonneg (P : Measure Ω)
    (θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)) (B m : ℕ) :
    0 ≤ blockConsensusError P θ B m :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

private lemma blockSum_shift_le {f : ℕ → ℝ} (hf : ∀ k : ℕ, 0 ≤ f k) {B m b : ℕ}
    (hb : b ≤ B) :
    ∑ j ∈ Finset.range B, f (m + b + j) ≤
      (∑ j ∈ Finset.range B, f (m + j)) + ∑ j ∈ Finset.range B, f (m + B + j) := by
  have hsplit : ∑ j ∈ Finset.range (2 * B), f (m + j) =
      (∑ j ∈ Finset.range B, f (m + j)) + ∑ j ∈ Finset.range B, f (m + B + j) := by
    rw [two_mul, Finset.sum_range_add]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_assoc]
  have hshift : ∑ j ∈ Finset.range B, f (m + b + j) =
      ∑ k ∈ Finset.Ico b (b + B), f (m + k) := by
    refine Finset.sum_bij (fun j _ ↦ b + j)
      (fun j hj ↦ Finset.mem_Ico.mpr ⟨Nat.le_add_right b j,
        Nat.add_lt_add_left (Finset.mem_range.mp hj) b⟩)
      (fun _ _ _ _ h ↦ Nat.add_left_cancel h)
      (fun k hk ↦ ⟨k - b, Finset.mem_range.mpr (by
        have := Finset.mem_Ico.mp hk; omega), by
        have := Finset.mem_Ico.mp hk; omega⟩)
      (fun j _ ↦ by rw [Nat.add_assoc])
  rw [← hsplit, hshift]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_range.mpr (by
    have := Finset.mem_Ico.mp hk; omega)) fun k _ _ ↦ hf (m + k)

private lemma antitone_on_ge_one {γ : ℕ → ℝ} (hγ_anti : ∀ j ≥ 1, γ (j + 1) ≤ γ j)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : γ b ≤ γ a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hab
  clear hab
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + a = (k + a) + 1 by omega]
    exact (hγ_anti (k + a) (by omega)).trans ih

private lemma effStrongConvexity_nonneg_of_le {μ L δ εavg : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hε : εavg ≤ μ / ((1 + δ) * L)) : 0 ≤ effStrongConvexity μ L δ εavg := by
  rw [effStrongConvexity_def]
  linarith only [(le_div_iff₀ (mul_pos (by linarith) hL)).mp hε]

private lemma effStrongConvexity_pos_of_lt {μ L δ εavg : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hε : εavg < μ / ((1 + δ) * L)) : 0 < effStrongConvexity μ L δ εavg := by
  rw [effStrongConvexity_def]
  linarith only [(lt_div_iff₀ (mul_pos (by linarith) hL)).mp hε]

end BlockErrors

/-! ### 3. Repaired Block Descent Lemma (`Lemma 8`, `main.tex:1304`) -/

section BlockDescent

variable {Ω Z : Type*} {d n : ℕ} [mΩ : MeasurableSpace Ω]

/-- **Repaired Lemma 8 (`main.tex:1304`, Appendix F)**:
block iterate-error descent across consecutive `B`-step blocks `[m, m + B - 1]` and
`[m + B, m + 2B - 1]`, with the missing factor of `B` restored on the variance term
`2 * B^2 * σ^2 / n * γ (m + 1)^2` and step size `γ (m + 1)` replacing `γ (t + 1)`. -/
theorem descent_lemma_block [NeZero n] [StandardBorelSpace Ω] [MeasurableSpace Z]
    [PseudoMetricSpace Z] [SecondCountableTopology Z] [BorelSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {γ : ℕ → ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Zrv : ℕ → Fin n → Ω → Z}
    {μ L σ δ : ℝ} {ε : Fin n → ℝ} {θps : EuclideanSpace ℝ (Fin d)}
    (hgrad : HasExpectedGradient D ℓ g)
    (hsc : IsExpectedStronglyConvex D ℓ μ)
    (hsmooth : IsJointlySmoothLoss L ℓ g)
    (hsens : IsAgentSensitive D ε)
    (hmom : HasLinearGrowthSecondMoment D g θps σ)
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv)
    (hθps : avgExpectedGrad D g θps θps = 0)
    (hδ : 0 < δ)
    (hε_le : avgSensitivity ε ≤ μ / ((1 + δ) * L))
    (hW : ∀ s : ℕ, W s ∈ doublyStochastic ℝ (Fin n))
    {B m : ℕ} (hB : 1 ≤ B)
    (hγ_nn : ∀ j ≥ 1, 0 ≤ γ j)
    (hγ_anti : ∀ j ≥ 1, γ (j + 1) ≤ γ j)
    (hγ_c2 : γ (m + 1) ≤
      effStrongConvexity μ L δ (avgSensitivity ε) / lyapC2 L σ n (maxSensitivity ε))
    (hγ_inv : γ (m + 1) ≤ 1 / effStrongConvexity μ L δ (avgSensitivity ε)) :
    blockIterateError P θ θps B (m + B) ≤
      (1 - effStrongConvexity μ L δ (avgSensitivity ε) * γ (m + 2 * B - 1)) ^ B *
          blockIterateError P θ θps B m +
        (2 * (B : ℝ) ^ 2 * σ ^ 2 / (n : ℝ)) * γ (m + 1) ^ 2 +
        (B : ℝ) * (repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) * γ (m + 1) / (n : ℝ) +
          lyapC2 L σ n (maxSensitivity ε) * γ (m + 1) ^ 2 / (n : ℝ)) *
          (blockConsensusError P θ B m + blockConsensusError P θ B (m + B)) := by
  let μtilde := effStrongConvexity μ L δ (avgSensitivity ε)
  let c₁ := repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε)
  let c₂ := lyapC2 L σ n (maxSensitivity ε)
  have hμt_nn := effStrongConvexity_nonneg_of_le hsmooth.1 hδ hε_le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hc₁_nn : 0 ≤ c₁ := (repairedC1_pos hsmooth.1 hδ (avgSensitivity_pos fun i ↦ (hsens i).1)
    (maxSensitivity_pos fun i ↦ (hsens i).1).le).le
  have hc₂_pos : 0 < c₂ := lyapC2_pos hsmooth.1 (maxSensitivity_pos fun i ↦ (hsens i).1).le
  let γend := γ (m + 2 * B - 1)
  have hγend_nn : 0 ≤ γend := hγ_nn _ (by omega)
  have hγend_le : γend ≤ γ (m + 1) := antitone_on_ge_one hγ_anti (by omega) (by omega)
  let q : ℝ := 1 - μtilde * γend
  have hq0 : 0 ≤ q := by
    have h1 := mul_le_mul_of_nonneg_left (hγend_le.trans hγ_inv) hμt_nn
    have h2 : μtilde * (1 / μtilde) ≤ 1 := by rw [one_div]; exact mul_inv_le_one
    dsimp [q]; linarith only [h1, h2]
  have hq1 : q ≤ 1 := by
    have := mul_nonneg hμt_nn hγend_nn
    dsimp [q]; linarith only [this]
  let α : ℝ := c₁ * γ (m + 1) / (n : ℝ) + c₂ * γ (m + 1) ^ 2 / (n : ℝ)
  let β : ℝ := (2 * σ ^ 2 / (n : ℝ)) * γ (m + 1) ^ 2
  have hγm1_nn : 0 ≤ γ (m + 1) := hγ_nn (m + 1) (by omega)
  have hα_nn : 0 ≤ α := by positivity
  have hβ_nn : 0 ≤ β := by positivity
  have hstep_s : ∀ {s : ℕ}, m ≤ s → s ≤ m + B - 1 →
      blockIterateError P θ θps B (s + 1) ≤
        q * blockIterateError P θ θps B s + α * blockConsensusError P θ B s + (B : ℝ) * β := by
    intro s hms hs_ub
    rw [blockIterateError_def, blockIterateError_def, blockConsensusError_def]
    have hpt : ∀ b ∈ Finset.range B,
        ∫ ω, ‖avgIterate (fun i ↦ θ (s + 1 + b) i ω) - θps‖ ^ 2 ∂P ≤
          q * ∫ ω, ‖avgIterate (fun i ↦ θ (s + b) i ω) - θps‖ ^ 2 ∂P +
            α * ∫ ω, ‖consensusError (fun i ↦ θ (s + b) i ω)‖ ^ 2 ∂P + β := by
      intro b hb
      have hb_lt := Finset.mem_range.mp hb
      have hle_m := antitone_on_ge_one hγ_anti (by omega) (show m + 1 ≤ s + b + 1 by omega)
      have hge_end := antitone_on_ge_one hγ_anti (by omega)
        (show s + b + 1 ≤ m + 2 * B - 1 by omega)
      have hsb_nn : 0 ≤ γ (s + b + 1) := hγ_nn _ (by omega)
      have hdes := descent_lemma_expectation hgrad hsc hsmooth hsens hmom htraj hθps hδ hε_le
        (hW (s + b)) hsb_nn (hle_m.trans hγ_c2)
      have hΔ_nn : 0 ≤ ∫ ω, ‖avgIterate (fun i ↦ θ (s + b) i ω) - θps‖ ^ 2 ∂P :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hΘ_nn : 0 ≤ ∫ ω, ‖consensusError (fun i ↦ θ (s + b) i ω)‖ ^ 2 ∂P :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have h1 : (1 - μtilde * γ (s + b + 1)) *
            ∫ ω, ‖avgIterate (fun i ↦ θ (s + b) i ω) - θps‖ ^ 2 ∂P ≤
          q * ∫ ω, ‖avgIterate (fun i ↦ θ (s + b) i ω) - θps‖ ^ 2 ∂P :=
        mul_le_mul_of_nonneg_right (by dsimp [q]; nlinarith only [hμt_nn, hge_end]) hΔ_nn
      have hsq_le : γ (s + b + 1) ^ 2 ≤ γ (m + 1) ^ 2 := pow_le_pow_left₀ hsb_nn hle_m 2
      have h2 : (c₁ * γ (s + b + 1) + c₂ * γ (s + b + 1) ^ 2) *
            ((n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ (s + b) i ω)‖ ^ 2 ∂P) ≤
          α * ∫ ω, ‖consensusError (fun i ↦ θ (s + b) i ω)‖ ^ 2 ∂P := by
        have halg : (c₁ * γ (s + b + 1) + c₂ * γ (s + b + 1) ^ 2) *
              ((n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ (s + b) i ω)‖ ^ 2 ∂P) =
            (c₁ * γ (s + b + 1) / (n : ℝ) + c₂ * γ (s + b + 1) ^ 2 / (n : ℝ)) *
              ∫ ω, ‖consensusError (fun i ↦ θ (s + b) i ω)‖ ^ 2 ∂P := by
          field_simp [hn_pos.ne']
        rw [halg]
        exact mul_le_mul_of_nonneg_right (by dsimp [α]; gcongr) hΘ_nn
      have h3 : (2 * σ ^ 2 / (n : ℝ)) * γ (s + b + 1) ^ 2 ≤ β := by dsimp [β]; gcongr
      rw [show s + 1 + b = s + b + 1 by omega]
      dsimp [μtilde, c₁, c₂] at h1 h2
      linarith only [hdes, h1, h2, h3]
    have hsum := Finset.sum_le_sum hpt
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] using hsum
  have hunr : ∀ k ≤ B, blockIterateError P θ θps B (m + k) ≤
      q ^ k * blockIterateError P θ θps B m +
        α * (∑ r ∈ Finset.range k, blockConsensusError P θ B (m + r)) +
        (k : ℝ) * ((B : ℝ) * β) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := hstep_s (s := m + k) (by omega) (by omega)
      rw [show m + k + 1 = m + (k + 1) by omega] at hstep
      have hmul := mul_le_mul_of_nonneg_left (ih (by omega)) hq0
      have hpow_s : q * (α * ∑ r ∈ Finset.range k, blockConsensusError P θ B (m + r)) ≤
          α * ∑ r ∈ Finset.range k, blockConsensusError P θ B (m + r) :=
        mul_le_of_le_one_left (mul_nonneg hα_nn
          (Finset.sum_nonneg fun r _ ↦ blockConsensusError_nonneg P θ B (m + r))) hq1
      have hβ_s : q * ((k : ℝ) * ((B : ℝ) * β)) ≤ (k : ℝ) * ((B : ℝ) * β) :=
        mul_le_of_le_one_left (by positivity) hq1
      have hid : q * (q ^ k * blockIterateError P θ θps B m +
            α * ∑ r ∈ Finset.range k, blockConsensusError P θ B (m + r) +
            (k : ℝ) * ((B : ℝ) * β)) =
          q ^ (k + 1) * blockIterateError P θ θps B m +
            q * (α * ∑ r ∈ Finset.range k, blockConsensusError P θ B (m + r)) +
            q * ((k : ℝ) * ((B : ℝ) * β)) := by rw [pow_succ']; ring
      have hsum_s : α * ∑ r ∈ Finset.range (k + 1), blockConsensusError P θ B (m + r) =
          α * ∑ r ∈ Finset.range k, blockConsensusError P θ B (m + r) +
            α * blockConsensusError P θ B (m + k) := by rw [Finset.sum_range_succ, mul_add]
      have hcast : ((k + 1 : ℕ) : ℝ) * ((B : ℝ) * β) =
          (k : ℝ) * ((B : ℝ) * β) + (B : ℝ) * β := by push_cast; ring
      rw [hcast, hsum_s]
      linarith only [hstep, hmul, hid, hpow_s, hβ_s]
  have hcons_sum : ∑ r ∈ Finset.range B, blockConsensusError P θ B (m + r) ≤
      (B : ℝ) * (blockConsensusError P θ B m + blockConsensusError P θ B (m + B)) := by
    have hsum : ∑ r ∈ Finset.range B, blockConsensusError P θ B (m + r) ≤
        ∑ _r ∈ Finset.range B,
          (blockConsensusError P θ B m + blockConsensusError P θ B (m + B)) :=
      Finset.sum_le_sum fun r hr ↦ by
        simp only [blockConsensusError_def]
        exact blockSum_shift_le (f := fun k ↦ ∫ ω, ‖consensusError (fun i ↦ θ k i ω)‖ ^ 2 ∂P)
          (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_range.mp hr).le
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hsum
  have h1 : α * ∑ r ∈ Finset.range B, blockConsensusError P θ B (m + r) ≤
      (B : ℝ) * α * (blockConsensusError P θ B m + blockConsensusError P θ B (m + B)) :=
    (mul_le_mul_of_nonneg_left hcons_sum hα_nn).trans_eq (by ring)
  have h2 : (B : ℝ) * ((B : ℝ) * β) = (2 * (B : ℝ) ^ 2 * σ ^ 2 / (n : ℝ)) * γ (m + 1) ^ 2 := by
    dsimp [β]; ring
  have hB_unr := hunr B le_rfl
  dsimp [q, α, μtilde, c₁, c₂, γend] at hB_unr h1
  linarith only [hB_unr, h1, h2]

end BlockDescent

/-! ### 4. Repaired Block Consensus Lemma (`Lemma 9`, `main.tex:1352`) -/

section BlockConsensus

variable {Ω Z : Type*} {d n : ℕ} [mΩ : MeasurableSpace Ω]

private lemma young_one_sub_sq_le {a b ρbar : ℝ} (hρ0 : 0 < ρbar) (hρ1 : ρbar ≤ 1) :
    ((1 - ρbar) * a + b) ^ 2 ≤ (1 - ρbar) * a ^ 2 + (1 / ρbar) * b ^ 2 := by
  rcases hρ1.eq_or_lt with rfl | hρ_lt
  · simp
  · have h1ρ_pos : 0 < 1 - ρbar := sub_pos.mpr hρ_lt
    let α : ℝ := ρbar / (1 - ρbar)
    have hα_pos : 0 < α := div_pos hρ0 h1ρ_pos
    have hsq : 0 ≤ α⁻¹ * (α * ((1 - ρbar) * a) - b) ^ 2 :=
      mul_nonneg (inv_nonneg.mpr hα_pos.le) (sq_nonneg _)
    have hid : α⁻¹ * (α * ((1 - ρbar) * a) - b) ^ 2 =
        ((1 + α) * ((1 - ρbar) * a) ^ 2 + (1 + α⁻¹) * b ^ 2) -
          ((1 - ρbar) * a + b) ^ 2 := by
      field_simp [hα_pos.ne']; ring
    have hc1 : (1 + α) * ((1 - ρbar) * a) ^ 2 = (1 - ρbar) * a ^ 2 := by
      dsimp [α]; field_simp [h1ρ_pos.ne']; ring
    have hc2 : (1 + α⁻¹) * b ^ 2 = (1 / ρbar) * b ^ 2 := by
      dsimp [α]; field_simp [hρ0.ne', h1ρ_pos.ne']; ring
    linarith only [hsq, hid, hc1, hc2]

private lemma consensusError_duhamel_norm_sq_le [NeZero n] [StandardBorelSpace Ω]
    [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {γ : ℕ → ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Zrv : ℕ → Fin n → Ω → Z}
    {B : ℕ} {ρbar : ℝ}
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv)
    (hW : IsBConnectedMixing W B ρbar)
    (hγ_nn : ∀ j ≥ 1, 0 ≤ γ j) (hγ_anti : ∀ j ≥ 1, γ (j + 1) ≤ γ j)
    {m s : ℕ} (hms : m ≤ s) (ω : Ω) :
    ‖consensusError (fun i ↦ θ (s + B) i ω)‖ ^ 2 ≤
      (1 - ρbar) * ‖consensusError (fun i ↦ θ s i ω)‖ ^ 2 +
        ((B : ℝ) * γ (m + 1) ^ 2 / ρbar) *
          ∑ r ∈ Finset.Ico s (s + B),
            ‖Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin n))
              (WithLp.toLp 2 fun i ↦ g (θ r i ω) (Zrv (r + 1) i ω))‖ ^ 2 := by
  have hB : 1 ≤ B := hW.1
  let A : ℕ → Matrix (Fin n) (Fin n) ℝ := fun r ↦ W r - Matrix.completeConsensus (Fin n)
  let y : ℕ → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d) :=
    fun t ↦ consensusError (fun i ↦ θ t i ω)
  let Gp : ℕ → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d) := fun r ↦
    Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin n))
      (WithLp.toLp 2 fun i ↦ g (θ r i ω) (Zrv (r + 1) i ω))
  let u : ℕ → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d) := fun r ↦ -(γ (r + 1) • Gp r)
  have hy : ∀ t : ℕ, y (t + 1) = Matrix.kronIdMap (A t) (y t) + u t := fun t ↦ by
    dsimp [y, A, u, Gp]; rw [consensusError_dsgdGd htraj (hW.2.1 t) ω, sub_eq_add_neg]
  have hduh := Matrix.kronIdMap_recurrence_eq_timeVaryingTransition A y u hy
    (k := s + B - 1) (s := s) (by omega)
  rw [show s + B - 1 + 1 = s + B by omega] at hduh
  have hhom : ‖Matrix.kronIdMap (Matrix.timeVaryingTransition A (s + B - 1) s) (y s)‖ ≤
      (1 - ρbar) * ‖y s‖ := by
    rw [show A = fun r ↦ W r - Matrix.completeConsensus (Fin n) from rfl,
      timeVaryingTransition_sub_completeConsensus_eq hW.2.1 (by omega)]
    exact (norm_kronIdMap_le_opNorm _ (y s)).trans
      (mul_le_mul_of_nonneg_right (hW.2.2.2.2 s) (norm_nonneg _))
  have hterm : ∀ r ∈ Finset.Ico s (s + B),
      ‖Matrix.kronIdMap (Matrix.timeVaryingTransition A (s + B - 1) (r + 1)) (u r)‖ ≤
        γ (m + 1) * ‖Gp r‖ := by
    intro r hr
    have hr_lt := (Finset.mem_Ico.mp hr).2
    have hr_ge := (Finset.mem_Ico.mp hr).1
    have hnorm_u : ‖u r‖ ≤ γ (m + 1) * ‖Gp r‖ := by
      have hr1_le := antitone_on_ge_one hγ_anti (by omega) (show m + 1 ≤ r + 1 by omega)
      dsimp [u]
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (hγ_nn _ (by omega))]
      exact mul_le_mul_of_nonneg_right hr1_le (norm_nonneg _)
    rcases eq_or_lt_of_le (show r + 1 ≤ s + B by omega) with h_eq | h_lt
    · rw [h_eq, Matrix.timeVaryingTransition_of_lt _ (by omega), Matrix.kronIdMap_id,
        LinearMap.id_apply]
      exact hnorm_u
    · rw [show A = fun q ↦ W q - Matrix.completeConsensus (Fin n) from rfl,
        timeVaryingTransition_sub_completeConsensus_eq hW.2.1 (by omega)]
      have hop := l2_opNorm_sub_completeConsensus_le_one
        (Matrix.timeVaryingTransition_mem_doublyStochastic hW.2.1 (s + B - 1) (r + 1))
      calc ‖Matrix.kronIdMap _ (u r)‖ ≤ _ * ‖u r‖ := norm_kronIdMap_le_opNorm _ (u r)
        _ ≤ 1 * ‖u r‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg _)
        _ ≤ γ (m + 1) * ‖Gp r‖ := by simpa only [one_mul] using hnorm_u
  have hnorm_sum :
      ‖y (s + B)‖ ≤ (1 - ρbar) * ‖y s‖ + ∑ r ∈ Finset.Ico s (s + B), γ (m + 1) * ‖Gp r‖ := by
    rw [hduh]
    exact (norm_add_le _ _).trans (add_le_add hhom
      ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)))
  have hsq1 : ‖y (s + B)‖ ^ 2 ≤
      ((1 - ρbar) * ‖y s‖ + ∑ r ∈ Finset.Ico s (s + B), γ (m + 1) * ‖Gp r‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2
  have hyoung := young_one_sub_sq_le (a := ‖y s‖)
    (b := ∑ r ∈ Finset.Ico s (s + B), γ (m + 1) * ‖Gp r‖) hW.2.2.1 hW.2.2.2.1
  have hcs :
      (∑ r ∈ Finset.Ico s (s + B), γ (m + 1) * ‖Gp r‖) ^ 2 ≤
        (B : ℝ) * ∑ r ∈ Finset.Ico s (s + B), (γ (m + 1) * ‖Gp r‖) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico s (s + B)) (fun _ ↦ (1 : ℝ))
      (fun r ↦ γ (m + 1) * ‖Gp r‖)
    simpa only [one_pow, one_mul, Finset.sum_const, Nat.card_Ico,
      show s + B - s = B by omega, nsmul_eq_mul, mul_one] using h
  have hcs' :
      (1 / ρbar) * (∑ r ∈ Finset.Ico s (s + B), γ (m + 1) * ‖Gp r‖) ^ 2 ≤
        ((B : ℝ) * γ (m + 1) ^ 2 / ρbar) * ∑ r ∈ Finset.Ico s (s + B), ‖Gp r‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hcs (one_div_nonneg.mpr hW.2.2.1.le)
    refine hmul.trans_eq ?_
    simp_rw [mul_pow, ← Finset.mul_sum]; ring
  dsimp [y, Gp] at hsq1 hyoung hcs'
  linarith only [hsq1, hyoung, hcs']

private lemma integral_proj_grad_norm_sq_le [NeZero n] [StandardBorelSpace Ω] [MeasurableSpace Z]
    [PseudoMetricSpace Z] [SecondCountableTopology Z] [BorelSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {γ : ℕ → ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Zrv : ℕ → Fin n → Ω → Z}
    {L σ ς : ℝ} {ε : Fin n → ℝ} (θps : EuclideanSpace ℝ (Fin d))
    (hgrad : HasExpectedGradient D ℓ g)
    (hsmooth : IsJointlySmoothLoss L ℓ g)
    (hsens : IsAgentSensitive D ε)
    (hmom : HasLinearGrowthSecondMoment D g θps σ)
    (hhet : HasLinearGrowthHeterogeneity D g θps ς)
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv)
    (r : ℕ) :
    ∫ ω, ‖Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin n))
        (WithLp.toLp 2 fun i ↦ g (θ r i ω) (Zrv (r + 1) i ω))‖ ^ 2 ∂P ≤
      9 * (n : ℝ) * (σ ^ 2 + ς ^ 2) +
        12 * (n : ℝ) * (σ ^ 2 + ς ^ 2) * ∫ ω, ‖avgIterate (fun i ↦ θ r i ω) - θps‖ ^ 2 ∂P +
        lyapC3 L σ (maxSensitivity ε) * ∫ ω, ‖consensusError (fun i ↦ θ r i ω)‖ ^ 2 ∂P := by
  have hce := condExp_proj_grad_norm_sq_ae_le hgrad hsmooth hsens hmom hhet htraj r
  have hint_a := (integrable_norm_avgIterate_sub_sq htraj θps r).const_mul
    (12 * (n : ℝ) * (σ ^ 2 + ς ^ 2))
  have hint_b := (integrable_norm_consensusError_sq htraj r).const_mul
    (lyapC3 L σ (maxSensitivity ε))
  have hint_ab : Integrable (fun ω ↦ 9 * (n : ℝ) * (σ ^ 2 + ς ^ 2) +
      12 * (n : ℝ) * (σ ^ 2 + ς ^ 2) * ‖avgIterate (fun i ↦ θ r i ω) - θps‖ ^ 2) P :=
    (integrable_const _).add hint_a
  have hmono := integral_mono_ae integrable_condExp (hint_ab.add hint_b) hce
  simp only [Pi.add_apply] at hmono
  rw [integral_condExp (ℱ.le r), integral_add hint_ab hint_b,
    integral_add (integrable_const _) hint_a, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul] at hmono
  exact hmono

/-- **Repaired Lemma 9 (`main.tex:1352`, pre-division form)**:
for `B`-connected time-varying mixing `IsBConnectedMixing W B ρbar`, the squared block consensus
error satisfies the Duhamel--Cauchy--Schwarz inequality with the missing factor of `B` restored
on all gradient-norm terms (`B^2 c₃`, `B^3 d₁`, and `B^2 d₂`). -/
theorem consensus_lemma_block [NeZero n] [StandardBorelSpace Ω] [MeasurableSpace Z]
    [PseudoMetricSpace Z] [SecondCountableTopology Z] [BorelSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {γ : ℕ → ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Zrv : ℕ → Fin n → Ω → Z}
    {L σ ς ρbar : ℝ} {ε : Fin n → ℝ} {θps : EuclideanSpace ℝ (Fin d)} {B : ℕ}
    (hgrad : HasExpectedGradient D ℓ g)
    (hsmooth : IsJointlySmoothLoss L ℓ g)
    (hsens : IsAgentSensitive D ε)
    (hmom : HasLinearGrowthSecondMoment D g θps σ)
    (hhet : HasLinearGrowthHeterogeneity D g θps ς)
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv)
    (hW : IsBConnectedMixing W B ρbar)
    (m : ℕ)
    (hγ_nn : ∀ j ≥ 1, 0 ≤ γ j)
    (hγ_anti : ∀ j ≥ 1, γ (j + 1) ≤ γ j) :
    (1 - (B : ℝ) ^ 2 * lyapC3 L σ (maxSensitivity ε) * γ (m + 1) ^ 2 / ρbar) *
        blockConsensusError P θ B (m + B) ≤
      (1 - ρbar + (B : ℝ) ^ 2 * lyapC3 L σ (maxSensitivity ε) * γ (m + 1) ^ 2 / ρbar) *
          blockConsensusError P θ B m +
        (B : ℝ) ^ 3 * (9 * (n : ℝ) * (σ ^ 2 + ς ^ 2)) * γ (m + 1) ^ 2 / ρbar +
        ((B : ℝ) ^ 2 * (12 * (n : ℝ) * (σ ^ 2 + ς ^ 2)) * γ (m + 1) ^ 2 / ρbar) *
          (blockIterateError P θ θps B m + blockIterateError P θ θps B (m + B)) := by
  let d₁ : ℝ := 9 * (n : ℝ) * (σ ^ 2 + ς ^ 2)
  let d₂ : ℝ := 12 * (n : ℝ) * (σ ^ 2 + ς ^ 2)
  let c₃ : ℝ := lyapC3 L σ (maxSensitivity ε)
  have hρ0 : 0 < ρbar := hW.2.2.1
  have hcoeff_nn : 0 ≤ (B : ℝ) * γ (m + 1) ^ 2 / ρbar := by positivity
  have hstep_b : ∀ b ∈ Finset.range B,
      ∫ ω, ‖consensusError (fun i ↦ θ (m + B + b) i ω)‖ ^ 2 ∂P ≤
        (1 - ρbar) * ∫ ω, ‖consensusError (fun i ↦ θ (m + b) i ω)‖ ^ 2 ∂P +
          ((B : ℝ) * γ (m + 1) ^ 2 / ρbar) *
            ((B : ℝ) * d₁ +
              d₂ * (blockIterateError P θ θps B m + blockIterateError P θ θps B (m + B)) +
              c₃ * (blockConsensusError P θ B m + blockConsensusError P θ B (m + B))) := by
    intro b hb
    have hb_lt := Finset.mem_range.mp hb
    have hpw : ∀ ω, ‖consensusError (fun i ↦ θ (m + B + b) i ω)‖ ^ 2 ≤
        (1 - ρbar) * ‖consensusError (fun i ↦ θ (m + b) i ω)‖ ^ 2 +
          ((B : ℝ) * γ (m + 1) ^ 2 / ρbar) *
            ∑ r ∈ Finset.Ico (m + b) (m + b + B),
              ‖Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin n))
                (WithLp.toLp 2 fun i ↦ g (θ r i ω) (Zrv (r + 1) i ω))‖ ^ 2 := fun ω ↦ by
      rw [show m + B + b = m + b + B by omega]
      exact consensusError_duhamel_norm_sq_le htraj hW hγ_nn hγ_anti (Nat.le_add_right m b) ω
    have hint_lhs := integrable_norm_consensusError_sq htraj (m + B + b)
    have hint_s := (integrable_norm_consensusError_sq htraj (m + b)).const_mul (1 - ρbar)
    have hint_gp : Integrable (fun ω ↦ ∑ r ∈ Finset.Ico (m + b) (m + b + B),
        ‖Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin n))
          (WithLp.toLp 2 fun i ↦ g (θ r i ω) (Zrv (r + 1) i ω))‖ ^ 2) P :=
      integrable_finsetSum _ fun r _ ↦ memLp_proj_grad hgrad hsmooth hsens hmom htraj r
    have hint_mul := hint_gp.const_mul ((B : ℝ) * γ (m + 1) ^ 2 / ρbar)
    have hint_exp := integral_mono hint_lhs (hint_s.add hint_mul) hpw
    simp only [Pi.add_apply] at hint_exp
    rw [integral_add hint_s hint_mul, integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun r _ ↦ memLp_proj_grad hgrad hsmooth hsens hmom htraj r]
      at hint_exp
    have hsum_gp :
        ∑ r ∈ Finset.Ico (m + b) (m + b + B),
            ∫ ω, ‖Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin n))
              (WithLp.toLp 2 fun i ↦ g (θ r i ω) (Zrv (r + 1) i ω))‖ ^ 2 ∂P ≤
          (B : ℝ) * d₁ +
            d₂ * (blockIterateError P θ θps B m + blockIterateError P θ θps B (m + B)) +
            c₃ * (blockConsensusError P θ B m + blockConsensusError P θ B (m + B)) := by
      have h_each := Finset.sum_le_sum fun r (_ : r ∈ Finset.Ico (m + b) (m + b + B)) ↦
        integral_proj_grad_norm_sq_le θps hgrad hsmooth hsens hmom hhet htraj r
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
        show m + b + B - (m + b) = B by omega, nsmul_eq_mul, ← Finset.mul_sum] at h_each
      have h_it_sum :
          ∑ r ∈ Finset.Ico (m + b) (m + b + B),
              ∫ ω, ‖avgIterate (fun i ↦ θ r i ω) - θps‖ ^ 2 ∂P ≤
            blockIterateError P θ θps B m + blockIterateError P θ θps B (m + B) := by
        rw [Finset.sum_Ico_eq_sum_range, show m + b + B - (m + b) = B by omega]
        simp only [blockIterateError_def]
        exact blockSum_shift_le (f := fun k ↦ ∫ ω, ‖avgIterate (fun i ↦ θ k i ω) - θps‖ ^ 2 ∂P)
          (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hb_lt.le
      have h_cs_sum :
          ∑ r ∈ Finset.Ico (m + b) (m + b + B),
              ∫ ω, ‖consensusError (fun i ↦ θ r i ω)‖ ^ 2 ∂P ≤
            blockConsensusError P θ B m + blockConsensusError P θ B (m + B) := by
        rw [Finset.sum_Ico_eq_sum_range, show m + b + B - (m + b) = B by omega]
        simp only [blockConsensusError_def]
        exact blockSum_shift_le (f := fun k ↦ ∫ ω, ‖consensusError (fun i ↦ θ k i ω)‖ ^ 2 ∂P)
          (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hb_lt.le
      have hc₃_nn : 0 ≤ c₃ :=
        (lyapC3_pos hsmooth.1 (maxSensitivity_pos fun i ↦ (hsens i).1).le).le
      linarith only [h_each, mul_le_mul_of_nonneg_left h_it_sum (by positivity : 0 ≤ d₂),
        mul_le_mul_of_nonneg_left h_cs_sum hc₃_nn]
    linarith only [hint_exp, mul_le_mul_of_nonneg_left hsum_gp hcoeff_nn]
  have hsum := Finset.sum_le_sum hstep_b
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← blockConsensusError_def] at hsum
  have halg : (B : ℝ) * (((B : ℝ) * γ (m + 1) ^ 2 / ρbar) *
        ((B : ℝ) * d₁ +
          d₂ * (blockIterateError P θ θps B m + blockIterateError P θ θps B (m + B)) +
          c₃ * (blockConsensusError P θ B m + blockConsensusError P θ B (m + B)))) =
      ((B : ℝ) ^ 2 * c₃ * γ (m + 1) ^ 2 / ρbar) * blockConsensusError P θ B m +
        ((B : ℝ) ^ 2 * c₃ * γ (m + 1) ^ 2 / ρbar) * blockConsensusError P θ B (m + B) +
        (B : ℝ) ^ 3 * d₁ * γ (m + 1) ^ 2 / ρbar +
        ((B : ℝ) ^ 2 * d₂ * γ (m + 1) ^ 2 / ρbar) *
          (blockIterateError P θ θps B m + blockIterateError P θ θps B (m + B)) := by ring
  linarith only [hsum, halg]

/-- **Repaired Lemma 9 (`main.tex:1352`, divided contraction form)**:
when `(B^2 c₃ / ρbar) * γ (m + 1)^2 ≤ ρbar / (4 - ρbar)`, dividing `consensus_lemma_block`
by `1 - B^2 c₃ γ (m + 1)^2 / ρbar ≥ 1 / 2` yields block contraction rate `1 - ρbar / 4` and
scaling factor `2 / ρbar`. -/
theorem consensus_lemma_block_contraction [NeZero n] [StandardBorelSpace Ω] [MeasurableSpace Z]
    [PseudoMetricSpace Z] [SecondCountableTopology Z] [BorelSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {γ : ℕ → ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Zrv : ℕ → Fin n → Ω → Z}
    {L σ ς ρbar : ℝ} {ε : Fin n → ℝ} {θps : EuclideanSpace ℝ (Fin d)} {B : ℕ}
    (hgrad : HasExpectedGradient D ℓ g) (hsmooth : IsJointlySmoothLoss L ℓ g)
    (hsens : IsAgentSensitive D ε) (hmom : HasLinearGrowthSecondMoment D g θps σ)
    (hhet : HasLinearGrowthHeterogeneity D g θps ς)
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv) (hW : IsBConnectedMixing W B ρbar) (m : ℕ)
    (hγ_nn : ∀ j ≥ 1, 0 ≤ γ j) (hγ_anti : ∀ j ≥ 1, γ (j + 1) ≤ γ j)
    (hγ_c3 : (B : ℝ) ^ 2 * lyapC3 L σ (maxSensitivity ε) * γ (m + 1) ^ 2 / ρbar ≤
      ρbar / (4 - ρbar)) :
    blockConsensusError P θ B (m + B) ≤
      (1 - ρbar / 4) * blockConsensusError P θ B m +
        (2 / ρbar) * ((B : ℝ) ^ 3 * (9 * (n : ℝ) * (σ ^ 2 + ς ^ 2)) * γ (m + 1) ^ 2) +
        (2 / ρbar) * ((B : ℝ) ^ 2 * (12 * (n : ℝ) * (σ ^ 2 + ς ^ 2)) * γ (m + 1) ^ 2) *
          (blockIterateError P θ θps B m + blockIterateError P θ θps B (m + B)) := by
  let η : ℝ := (B : ℝ) ^ 2 * lyapC3 L σ (maxSensitivity ε) * γ (m + 1) ^ 2 / ρbar
  have hρ0 : 0 < ρbar := hW.2.2.1
  have hρ1 : ρbar ≤ 1 := hW.2.2.2.1
  have h4ρ_ge : 3 ≤ 4 - ρbar := by linarith only [hρ1]
  have hη_le_third : η ≤ 1 / 3 := hγ_c3.trans (by
    rw [div_le_div_iff₀ (by linarith only [h4ρ_ge]) (by norm_num)]; nlinarith only [hρ1])
  have hden_pos : 0 < 1 - η := by linarith only [hη_le_third]
  have hinv_le : (1 - η)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hden_pos (by norm_num)]; linarith only [hη_le_third]
  have hcontr_num : 1 - ρbar + η ≤ (1 - ρbar / 4) * (1 - η) := by
    have hmul := mul_le_mul_of_nonneg_left hγ_c3 (by linarith only [hρ1] : 0 ≤ 8 - ρbar)
    have hid : (8 - ρbar) * (ρbar / (4 - ρbar)) =
        3 * ρbar - ρbar * (4 - 2 * ρbar) / (4 - ρbar) := by
      field_simp [(by linarith only [h4ρ_ge] : 4 - ρbar ≠ 0)]; ring
    have hnonneg : 0 ≤ ρbar * (4 - 2 * ρbar) / (4 - ρbar) :=
      div_nonneg (mul_nonneg hρ0.le (by linarith only [hρ1])) (by linarith only [h4ρ_ge])
    linarith only [hmul, hid, hnonneg]
  have hbase := consensus_lemma_block hgrad hsmooth hsens hmom hhet htraj hW m hγ_nn hγ_anti
  have hscaled := mul_le_mul_of_nonneg_left hbase (inv_nonneg.mpr hden_pos.le)
  have hlhs : (1 - η)⁻¹ * ((1 - η) * blockConsensusError P θ B (m + B)) =
      blockConsensusError P θ B (m + B) := by field_simp [hden_pos.ne']
  have hc_term : (1 - η)⁻¹ * ((1 - ρbar + η) * blockConsensusError P θ B m) ≤
      (1 - ρbar / 4) * blockConsensusError P θ B m := by
    have h1 : (1 - η)⁻¹ * (1 - ρbar + η) ≤ 1 - ρbar / 4 := by
      rw [← div_eq_inv_mul, div_le_iff₀ hden_pos]; linarith only [hcontr_num]
    calc (1 - η)⁻¹ * ((1 - ρbar + η) * blockConsensusError P θ B m)
        = ((1 - η)⁻¹ * (1 - ρbar + η)) * blockConsensusError P θ B m := by ring
      _ ≤ (1 - ρbar / 4) * blockConsensusError P θ B m :=
          mul_le_mul_of_nonneg_right h1 (blockConsensusError_nonneg P θ B m)
  have hd1_le :
      (1 - η)⁻¹ * ((B : ℝ) ^ 3 * (9 * (n : ℝ) * (σ ^ 2 + ς ^ 2)) * γ (m + 1) ^ 2 / ρbar) ≤
        (2 / ρbar) * ((B : ℝ) ^ 3 * (9 * (n : ℝ) * (σ ^ 2 + ς ^ 2)) * γ (m + 1) ^ 2) :=
    (mul_le_mul_of_nonneg_right hinv_le (by positivity)).trans_eq (by ring)
  have hd2_nn : 0 ≤ ((B : ℝ) ^ 2 * (12 * (n : ℝ) * (σ ^ 2 + ς ^ 2)) * γ (m + 1) ^ 2 / ρbar) *
      (blockIterateError P θ θps B m + blockIterateError P θ θps B (m + B)) :=
    mul_nonneg (by positivity)
      (add_nonneg (blockIterateError_nonneg _ _ _ _ _) (blockIterateError_nonneg _ _ _ _ _))
  have hd2_le :
      (1 - η)⁻¹ * (((B : ℝ) ^ 2 * (12 * (n : ℝ) * (σ ^ 2 + ς ^ 2)) * γ (m + 1) ^ 2 / ρbar) *
          (blockIterateError P θ θps B m + blockIterateError P θ θps B (m + B))) ≤
        (2 / ρbar) * ((B : ℝ) ^ 2 * (12 * (n : ℝ) * (σ ^ 2 + ς ^ 2)) * γ (m + 1) ^ 2) *
          (blockIterateError P θ θps B m + blockIterateError P θ θps B (m + B)) :=
    (mul_le_mul_of_nonneg_right hinv_le hd2_nn).trans_eq (by ring)
  rw [hlhs, mul_add, mul_add] at hscaled
  linarith only [hscaled, hc_term, hd1_le, hd2_le]

end BlockConsensus

/-! ### 5. Repaired Weighted Block Lyapunov and Convergence (Eq. (52), `main.tex:1472`) -/

section BlockLyapunov

variable {Ω Z : Type*} {d n : ℕ} [mΩ : MeasurableSpace Ω]

/-- Weighted block Lyapunov energy sequence (Eq. (52) at `main.tex:1472`, repaired):
`blockLyapSeq ... m = blockIterateError ... m + (32 * B * c₁ / (n * ρbar)) * γ (m + 1) *`
`blockConsensusError ... m`, ensuring uniform contraction of both errors for all parameters. -/
@[nolint defsWithUnderscore]
noncomputable def blockLyapSeq [NeZero n] (P : Measure Ω) (γ : ℕ → ℝ)
    (θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d))
    (θps : EuclideanSpace ℝ (Fin d)) (L δ : ℝ) (ε : Fin n → ℝ)
    (B : ℕ) (ρbar : ℝ) (m : ℕ) : ℝ :=
  blockIterateError P θ θps B m +
    (32 * (B : ℝ) * repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) / ((n : ℝ) * ρbar)) *
      γ (m + 1) * blockConsensusError P θ B m

/-- Definitional unfolding of `blockLyapSeq`. -/
theorem blockLyapSeq_def [NeZero n] (P : Measure Ω) (γ : ℕ → ℝ)
    (θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d))
    (θps : EuclideanSpace ℝ (Fin d)) (L δ : ℝ) (ε : Fin n → ℝ)
    (B : ℕ) (ρbar : ℝ) (m : ℕ) :
    blockLyapSeq P γ θ θps L δ ε B ρbar m =
      blockIterateError P θ θps B m +
        (32 * (B : ℝ) * repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) /
            ((n : ℝ) * ρbar)) *
          γ (m + 1) * blockConsensusError P θ B m := by rfl

/-- Nonnegativity of `blockLyapSeq`. -/
theorem blockLyapSeq_nonneg [NeZero n] (P : Measure Ω) {γ : ℕ → ℝ}
    (θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)) (θps : EuclideanSpace ℝ (Fin d))
    {L δ ρbar : ℝ} {ε : Fin n → ℝ} (hL : 0 < L) (hδ : 0 < δ) (hε : ∀ i, 0 < ε i)
    (hρ : 0 < ρbar) {m : ℕ} (hγ : 0 ≤ γ (m + 1)) (B : ℕ) :
    0 ≤ blockLyapSeq P γ θ θps L δ ε B ρbar m := by
  rw [blockLyapSeq_def]
  have hc₁ := repairedC1_pos hL hδ (avgSensitivity_pos hε) (maxSensitivity_pos hε).le
  have h1 := blockIterateError_nonneg P θ θps B m; have h2 := blockConsensusError_nonneg P θ B m
  positivity

/-- Upper bound on `blockIterateError` from `blockLyapSeq`. -/
theorem blockIterateError_le_blockLyapSeq [NeZero n] (P : Measure Ω) {γ : ℕ → ℝ}
    (θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)) (θps : EuclideanSpace ℝ (Fin d))
    {L δ ρbar : ℝ} {ε : Fin n → ℝ} (hL : 0 < L) (hδ : 0 < δ) (hε : ∀ i, 0 < ε i)
    (hρ : 0 < ρbar) {m : ℕ} (hγ : 0 ≤ γ (m + 1)) (B : ℕ) :
    blockIterateError P θ θps B m ≤ blockLyapSeq P γ θ θps L δ ε B ρbar m := by
  rw [blockLyapSeq_def]
  have hc₁ := repairedC1_pos hL hδ (avgSensitivity_pos hε) (maxSensitivity_pos hε).le
  have hcs := blockConsensusError_nonneg P θ B m
  exact le_add_of_nonneg_right (by positivity)

private lemma timeVaryingBlock_setup [NeZero n] {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {B : ℕ}
    {ρbar μ L σ δ : ℝ} {ε : Fin n → ℝ} (hW : IsBConnectedMixing W B ρbar)
    (hL : 0 < L) (hδ : 0 < δ) (hε : ∀ i, 0 < ε i)
    (hε_lt : avgSensitivity ε < μ / ((1 + δ) * L)) :
    1 ≤ B ∧ 0 < ρbar ∧ ρbar ≤ 1 ∧ (0 : ℝ) < n ∧
      0 < effStrongConvexity μ L δ (avgSensitivity ε) ∧
      0 < repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) ∧
      0 < lyapC2 L σ n (maxSensitivity ε) :=
  ⟨hW.1, hW.2.2.1, hW.2.2.2.1, Nat.cast_pos.mpr (NeZero.pos n),
    effStrongConvexity_pos_of_lt hL hδ hε_lt,
    repairedC1_pos hL hδ (avgSensitivity_pos hε) (maxSensitivity_pos hε).le,
    lyapC2_pos hL (maxSensitivity_pos hε).le⟩

/-- **One-step block Lyapunov contraction (Eq. (52) at `main.tex:1472`, repaired)**:
combining `1 * descent_lemma_block` with `(W_P + α_P) * consensus_lemma_block_contraction`
cancels the forward consensus term and contracts `blockLyapSeq` at rate
`1 - μtilde * γ (m + 2 * B - 1) / 2` across all parameter regimes. -/
theorem blockLyapSeq_one_step [NeZero n] [StandardBorelSpace Ω] [MeasurableSpace Z]
    [PseudoMetricSpace Z] [SecondCountableTopology Z] [BorelSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {γ : ℕ → ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Zrv : ℕ → Fin n → Ω → Z}
    {μ L σ ς δ ρbar : ℝ} {ε : Fin n → ℝ} {θps : EuclideanSpace ℝ (Fin d)} {B : ℕ}
    (hgrad : HasExpectedGradient D ℓ g) (hsc : IsExpectedStronglyConvex D ℓ μ)
    (hsmooth : IsJointlySmoothLoss L ℓ g) (hsens : IsAgentSensitive D ε)
    (hmom : HasLinearGrowthSecondMoment D g θps σ)
    (hhet : HasLinearGrowthHeterogeneity D g θps ς)
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv) (hθps : avgExpectedGrad D g θps θps = 0)
    (hδ : 0 < δ) (hε_lt : avgSensitivity ε < μ / ((1 + δ) * L))
    (hW : IsBConnectedMixing W B ρbar) (m : ℕ)
    (hγ_nn : ∀ j ≥ 1, 0 ≤ γ j) (hγ_anti : ∀ j ≥ 1, γ (j + 1) ≤ γ j)
    (hγ_c2 : γ (m + 1) ≤
      effStrongConvexity μ L δ (avgSensitivity ε) / lyapC2 L σ n (maxSensitivity ε))
    (hγ_c1c2 : γ (m + 1) ≤
      repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) / lyapC2 L σ n (maxSensitivity ε))
    (hγ_c3 : (B : ℝ) ^ 2 * lyapC3 L σ (maxSensitivity ε) * γ (m + 1) ^ 2 / ρbar ≤
      ρbar / (4 - ρbar))
    (hγ_rho : γ (m + 1) ≤ ρbar / (8 * effStrongConvexity μ L δ (avgSensitivity ε)))
    (hγ_quad : 3264 * (B : ℝ) ^ 3 * repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) *
      (σ ^ 2 + ς ^ 2) * γ (m + 1) ^ 3 ≤
      ρbar ^ 2 * effStrongConvexity μ L δ (avgSensitivity ε) * γ (m + 2 * B - 1)) :
    blockLyapSeq P γ θ θps L δ ε B ρbar (m + B) ≤
      (1 - effStrongConvexity μ L δ (avgSensitivity ε) * γ (m + 2 * B - 1) / 2) *
          blockLyapSeq P γ θ θps L δ ε B ρbar m +
        1224 * (B : ℝ) ^ 4 * repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) *
          (σ ^ 2 + ς ^ 2) / ρbar ^ 2 * γ (m + 1) ^ 3 +
        4 * (B : ℝ) ^ 2 * σ ^ 2 / (n : ℝ) * γ (m + 1) ^ 2 := by
  let μtilde := effStrongConvexity μ L δ (avgSensitivity ε)
  let c₁ := repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε)
  let c₂ := lyapC2 L σ n (maxSensitivity ε)
  obtain ⟨hB, hρ0, hρ1, hn_pos, hμt_pos, hc₁_pos, hc₂_pos⟩ :
      1 ≤ B ∧ 0 < ρbar ∧ ρbar ≤ 1 ∧ (0 : ℝ) < n ∧
        0 < effStrongConvexity μ L δ (avgSensitivity ε) ∧ 0 < c₁ ∧ 0 < c₂ :=
    timeVaryingBlock_setup hW hsmooth.1 hδ (fun i ↦ (hsens i).1) hε_lt
  let γm := γ (m + 1)
  let γend := γ (m + 2 * B - 1)
  have hγm_nn : 0 ≤ γm := hγ_nn _ (by omega)
  have hγend_nn : 0 ≤ γend := hγ_nn _ (by omega)
  have hγend_le : γend ≤ γm := antitone_on_ge_one hγ_anti (by omega) (by omega)
  have hγnext_le : γ (m + B + 1) ≤ γm := antitone_on_ge_one hγ_anti (by omega) (by omega)
  have hγm_inv : γm ≤ 1 / μtilde := hγ_rho.trans (by
    rw [div_le_div_iff₀ (by positivity) hμt_pos]; nlinarith only [hρ1, hμt_pos])
  have hdes := descent_lemma_block hgrad hsc hsmooth hsens hmom htraj hθps hδ hε_lt.le
    hW.2.1 hB hγ_nn hγ_anti hγ_c2 hγm_inv
  have hcons := consensus_lemma_block_contraction hgrad hsmooth hsens hmom hhet htraj hW m
    hγ_nn hγ_anti hγ_c3
  let T₀ := blockIterateError P θ θps B m
  let T₁ := blockIterateError P θ θps B (m + B)
  let P₀ := blockConsensusError P θ B m
  let P₁ := blockConsensusError P θ B (m + B)
  have hT₀_nn : 0 ≤ T₀ := blockIterateError_nonneg _ _ _ _ _
  have hP₀_nn : 0 ≤ P₀ := blockConsensusError_nonneg _ _ _ _
  have hP₁_nn : 0 ≤ P₁ := blockConsensusError_nonneg _ _ _ _
  have hμγ_le_rho8 : μtilde * γm ≤ ρbar / 8 :=
    (mul_le_mul_of_nonneg_left hγ_rho hμt_pos.le).trans_eq (by field_simp [hμt_pos.ne'])
  have hμγend_nn : 0 ≤ μtilde * γend := mul_nonneg hμt_pos.le hγend_nn
  have hμγend_le : μtilde * γend ≤ ρbar / 8 :=
    (mul_le_mul_of_nonneg_left hγend_le hμt_pos.le).trans hμγ_le_rho8
  have hμγend_le1 : μtilde * γend ≤ 1 := by linarith only [hμγend_le, hρ1]
  have hpow_le : (1 - μtilde * γend) ^ B ≤ 1 - μtilde * γend :=
    pow_le_of_le_one (by linarith only [hμγend_le1]) (by linarith only [hμγend_nn]) (by omega)
  have hdes' : T₁ ≤ (1 - μtilde * γend) * T₀ + (2 * (B : ℝ) ^ 2 * σ ^ 2 / (n : ℝ)) * γm ^ 2 +
      (B : ℝ) * (c₁ * γm / (n : ℝ) + c₂ * γm ^ 2 / (n : ℝ)) * (P₀ + P₁) := by
    have hmul := mul_le_mul_of_nonneg_right hpow_le hT₀_nn
    dsimp [T₀, T₁, P₀, P₁, μtilde, c₁, c₂, γm, γend] at hmul ⊢
    linarith only [hdes, hmul]
  let W_P : ℝ := (32 * (B : ℝ) * c₁ / ((n : ℝ) * ρbar)) * γm
  let α_P : ℝ := (B : ℝ) * (c₁ * γm / (n : ℝ) + c₂ * γm ^ 2 / (n : ℝ))
  let M : ℝ := W_P + α_P
  have hW_P_nn : 0 ≤ W_P := by dsimp [W_P]; positivity
  have hα_P_nn : 0 ≤ α_P := by dsimp [α_P]; positivity
  have hα_P_le : α_P ≤ 2 * (B : ℝ) * c₁ * γm / (n : ℝ) := by
    have hc21 : c₂ * γm ≤ c₁ :=
      (mul_le_mul_of_nonneg_left hγ_c1c2 hc₂_pos.le).trans_eq (mul_div_cancel₀ _ hc₂_pos.ne')
    have hsq : c₂ * γm ^ 2 ≤ c₁ * γm := by nlinarith only [hc21, hγm_nn]
    have hdiv : c₁ * γm / (n : ℝ) + c₂ * γm ^ 2 / (n : ℝ) ≤
        c₁ * γm / (n : ℝ) + c₁ * γm / (n : ℝ) :=
      add_le_add le_rfl (div_le_div_of_nonneg_right hsq hn_pos.le)
    calc α_P ≤ (B : ℝ) * (c₁ * γm / (n : ℝ) + c₁ * γm / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg B)
      _ = 2 * (B : ℝ) * c₁ * γm / (n : ℝ) := by ring
  have hM_le : M ≤ (34 * (B : ℝ) * c₁ / ((n : ℝ) * ρbar)) * γm := by
    have hρ_le : 2 * (B : ℝ) * c₁ * γm / (n : ℝ) ≤ 2 * (B : ℝ) * c₁ * γm / ((n : ℝ) * ρbar) := by
      rw [div_le_div_iff₀ hn_pos (mul_pos hn_pos hρ0)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hn_pos.le hρ1) (by positivity)
    exact (add_le_add le_rfl (hα_P_le.trans hρ_le)).trans_eq (by dsimp [W_P]; ring)
  let d₁ : ℝ := 9 * (n : ℝ) * (σ ^ 2 + ς ^ 2)
  let d₂ : ℝ := 12 * (n : ℝ) * (σ ^ 2 + ς ^ 2)
  let β_T : ℝ := M * ((2 / ρbar) * ((B : ℝ) ^ 2 * d₂ * γm ^ 2))
  let noise_c : ℝ := M * ((2 / ρbar) * ((B : ℝ) ^ 3 * d₁ * γm ^ 2))
  have hβ_nn : 0 ≤ β_T := by dsimp [β_T, d₂]; positivity
  have hβ_le : β_T ≤ 816 * (B : ℝ) ^ 3 * c₁ * (σ ^ 2 + ς ^ 2) * γm ^ 3 / ρbar ^ 2 :=
    (mul_le_mul_of_nonneg_right hM_le (by dsimp [d₂]; positivity)).trans_eq
      (by dsimp [d₂]; field_simp [hn_pos.ne', hρ0.ne']; ring)
  have h4β : 4 * β_T ≤ μtilde * γend := by
    have h2 : 3264 * (B : ℝ) ^ 3 * c₁ * (σ ^ 2 + ς ^ 2) * γm ^ 3 / ρbar ^ 2 ≤ μtilde * γend := by
      rw [div_le_iff₀ (sq_pos_of_pos hρ0)]
      exact hγ_quad.trans_eq (by dsimp [μtilde, γend]; ring)
    exact ((mul_le_mul_of_nonneg_left hβ_le (by norm_num)).trans_eq (by ring)).trans h2
  have hden_ge : 1 / 2 ≤ 1 - β_T := by linarith only [h4β, hμγend_le1]
  have hden_pos : 0 < 1 - β_T := by linarith only [hden_ge]
  have hinv_le : (1 - β_T)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hden_pos (by norm_num)]; linarith only [hden_ge]
  have hnoise_c_le : noise_c ≤ 612 * (B : ℝ) ^ 4 * c₁ * (σ ^ 2 + ς ^ 2) / ρbar ^ 2 * γm ^ 3 :=
    (mul_le_mul_of_nonneg_right hM_le (by dsimp [d₁]; positivity)).trans_eq
      (by dsimp [d₁]; field_simp [hn_pos.ne', hρ0.ne']; ring)
  have hcons_scaled := mul_le_mul_of_nonneg_left hcons (add_nonneg hW_P_nn hα_P_nn)
  have hcomb : (1 - β_T) * T₁ + W_P * P₁ ≤
      (1 - μtilde * γend + β_T) * T₀ + (M * (1 - ρbar / 4) + α_P) * P₀ +
        (noise_c + (2 * (B : ℝ) ^ 2 * σ ^ 2 / (n : ℝ)) * γm ^ 2) := by
    dsimp [M, β_T, noise_c, d₁, d₂, T₀, T₁, P₀, P₁, γm] at hdes' hcons_scaled ⊢
    linarith only [hdes', hcons_scaled]
  have hT₀_coef : 1 - μtilde * γend + β_T ≤ (1 - β_T) * (1 - μtilde * γend / 2) := by
    nlinarith only [h4β, hβ_nn, hμγend_nn]
  have hP₀_coef : M * (1 - ρbar / 4) + α_P ≤ (1 - β_T) * (1 - μtilde * γend / 2) * W_P := by
    have h1 : M * (1 - ρbar / 4) + α_P ≤ W_P * (1 - ρbar / 8) := by
      have h2ρ := mul_le_mul_of_nonneg_left (by linarith only [hρ0] : 2 - ρbar / 4 ≤ 2) hα_P_nn
      have hW_id : W_P * (ρbar / 8) = 4 * (B : ℝ) * c₁ * γm / (n : ℝ) := by
        dsimp [W_P]; field_simp [hn_pos.ne', hρ0.ne']; ring
      have hid : 2 * (2 * (B : ℝ) * c₁ * γm / (n : ℝ)) =
          4 * (B : ℝ) * c₁ * γm / (n : ℝ) := by ring
      dsimp [M]; linarith only [h2ρ, hα_P_le, hW_id, hid]
    have h2 : 1 - ρbar / 8 ≤ (1 - β_T) * (1 - μtilde * γend / 2) := by
      have h34 : β_T + μtilde * γend / 2 ≤ ρbar / 8 := by
        linarith only [h4β, hμγend_le, hμγend_nn]
      nlinarith only [h34, hβ_nn, hμγend_nn]
    exact h1.trans (by nlinarith only [h2, hW_P_nn])
  have hlhs_lyap : blockLyapSeq P γ θ θps L δ ε B ρbar (m + B) ≤ T₁ + W_P * P₁ := by
    rw [blockLyapSeq_def]
    have h1 : (32 * (B : ℝ) * c₁ / ((n : ℝ) * ρbar)) * γ (m + B + 1) * P₁ ≤ W_P * P₁ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hγnext_le (by positivity)) hP₁_nn
    dsimp [T₁, P₁, c₁] at h1 ⊢; linarith only [h1]
  have hstep1 : (1 - β_T) * blockLyapSeq P γ θ θps L δ ε B ρbar (m + B) ≤
      (1 - β_T) * T₁ + W_P * P₁ := by
    have h1 := mul_le_mul_of_nonneg_left hlhs_lyap hden_pos.le
    have h2 : (1 - β_T) * (W_P * P₁) ≤ W_P * P₁ :=
      mul_le_of_le_one_left (mul_nonneg hW_P_nn hP₁_nn) (by linarith only [hβ_nn])
    linarith only [h1, h2]
  have hstep2 : (1 - β_T) * blockLyapSeq P γ θ θps L δ ε B ρbar (m + B) ≤
      (1 - β_T) * (1 - μtilde * γend / 2) * (T₀ + W_P * P₀) +
        (noise_c + (2 * (B : ℝ) ^ 2 * σ ^ 2 / (n : ℝ)) * γm ^ 2) :=
    by linarith only [hstep1, hcomb, mul_le_mul_of_nonneg_right hT₀_coef hT₀_nn,
      mul_le_mul_of_nonneg_right hP₀_coef hP₀_nn]
  have hscaled := mul_le_mul_of_nonneg_left hstep2 (inv_nonneg.mpr hden_pos.le)
  have hlhs_id : (1 - β_T)⁻¹ * ((1 - β_T) * blockLyapSeq P γ θ θps L δ ε B ρbar (m + B)) =
      blockLyapSeq P γ θ θps L δ ε B ρbar (m + B) := by field_simp [hden_pos.ne']
  have hrhs_id : (1 - β_T)⁻¹ * ((1 - β_T) * (1 - μtilde * γend / 2) * (T₀ + W_P * P₀)) =
      (1 - μtilde * γend / 2) * blockLyapSeq P γ θ θps L δ ε B ρbar m := by
    rw [blockLyapSeq_def]; dsimp [T₀, W_P, P₀, c₁, γm]; field_simp [hden_pos.ne']
  have hnoise_inv :
      (1 - β_T)⁻¹ * (noise_c + (2 * (B : ℝ) ^ 2 * σ ^ 2 / (n : ℝ)) * γm ^ 2) ≤
        2 * (612 * (B : ℝ) ^ 4 * c₁ * (σ ^ 2 + ς ^ 2) / ρbar ^ 2 * γm ^ 3 +
          (2 * (B : ℝ) ^ 2 * σ ^ 2 / (n : ℝ)) * γm ^ 2) := by
    have hnn : 0 ≤ noise_c + (2 * (B : ℝ) ^ 2 * σ ^ 2 / (n : ℝ)) * γm ^ 2 := by
      dsimp [noise_c, d₁]; positivity
    linarith only [mul_le_mul_of_nonneg_right hinv_le hnn, hnoise_c_le]
  have h2_id :
      2 * (612 * (B : ℝ) ^ 4 * c₁ * (σ ^ 2 + ς ^ 2) / ρbar ^ 2 * γm ^ 3 +
          (2 * (B : ℝ) ^ 2 * σ ^ 2 / (n : ℝ)) * γm ^ 2) =
        1224 * (B : ℝ) ^ 4 * c₁ * (σ ^ 2 + ς ^ 2) / ρbar ^ 2 * γm ^ 3 +
          4 * (B : ℝ) ^ 2 * σ ^ 2 / (n : ℝ) * γm ^ 2 := by ring
  rw [hlhs_id, mul_add, hrhs_id] at hscaled
  dsimp [μtilde, c₁, γm, γend] at hscaled hnoise_inv h2_id ⊢
  linarith only [hscaled, hnoise_inv, h2_id]

/-- **Unrolled block Lyapunov contraction (`Appendix F`, Eq. (52) at `main.tex:1472` unrolled)**:
unrolling `blockLyapSeq_one_step` along `m = k * B` via `scalar_lya_unroll` and `Lemma 6`
(`stepSizeProdSum_le_p1` and `stepSizeProdSum_le_linearRatio`) gives the explicit non-asymptotic
bound at time `(t + 1) * B` for all `t : ℕ`. -/
theorem blockLyapSeq_unroll [NeZero n] [StandardBorelSpace Ω] [MeasurableSpace Z]
    [PseudoMetricSpace Z] [SecondCountableTopology Z] [BorelSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {γ : ℕ → ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Zrv : ℕ → Fin n → Ω → Z}
    {μ L σ ς δ ρbar : ℝ} {ε : Fin n → ℝ} {θps : EuclideanSpace ℝ (Fin d)} {B : ℕ}
    (hgrad : HasExpectedGradient D ℓ g) (hsc : IsExpectedStronglyConvex D ℓ μ)
    (hsmooth : IsJointlySmoothLoss L ℓ g) (hsens : IsAgentSensitive D ε)
    (hmom : HasLinearGrowthSecondMoment D g θps σ)
    (hhet : HasLinearGrowthHeterogeneity D g θps ς)
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv) (hθps : avgExpectedGrad D g θps θps = 0)
    (hδ : 0 < δ) (hε_lt : avgSensitivity ε < μ / ((1 + δ) * L))
    (hW : IsBConnectedMixing W B ρbar)
    (hγ_nn : ∀ j ≥ 1, 0 ≤ γ j) (hγ_anti : ∀ j ≥ 1, γ (j + 1) ≤ γ j)
    (hγ1_c2 : γ 1 ≤
      effStrongConvexity μ L δ (avgSensitivity ε) / lyapC2 L σ n (maxSensitivity ε))
    (hγ1_c1c2 : γ 1 ≤
      repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) / lyapC2 L σ n (maxSensitivity ε))
    (hγ1_c3 : (B : ℝ) ^ 2 * lyapC3 L σ (maxSensitivity ε) * γ 1 ^ 2 / ρbar ≤ ρbar / (4 - ρbar))
    (hγ1_rho : γ 1 ≤ ρbar / (8 * effStrongConvexity μ L δ (avgSensitivity ε)))
    (hγ1_quad : 6528 * (B : ℝ) ^ 3 * repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) *
      (σ ^ 2 + ς ^ 2) * γ 1 ^ 2 ≤ ρbar ^ 2 * effStrongConvexity μ L δ (avgSensitivity ε))
    (hratio_end : ∀ k : ℕ, γ (k * B + 1) ≤ 2 * γ ((k + 2) * B - 1))
    (hratio_lya : ∀ j ≥ 1, γ ((j + 1) * B - 1) ^ 2 ≤
      (1 + effStrongConvexity μ L δ (avgSensitivity ε) / 4 * γ ((j + 2) * B - 1)) *
        γ ((j + 2) * B - 1) ^ 2)
    (t : ℕ) :
    blockLyapSeq P γ θ θps L δ ε B ρbar ((t + 1) * B) ≤
      (∏ i ∈ Finset.Icc 1 (t + 1),
          (1 - effStrongConvexity μ L δ (avgSensitivity ε) * γ ((i + 1) * B - 1) / 2)) *
        blockLyapSeq P γ θ θps L δ ε B ρbar 0 +
        39168 * (B : ℝ) ^ 4 * repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) *
          (σ ^ 2 + ς ^ 2) / (ρbar ^ 2 * effStrongConvexity μ L δ (avgSensitivity ε)) *
          γ ((t + 2) * B - 1) ^ 2 +
        64 * (B : ℝ) ^ 2 * σ ^ 2 / (effStrongConvexity μ L δ (avgSensitivity ε) * (n : ℝ)) *
          γ ((t + 2) * B - 1) := by
  let μtilde := effStrongConvexity μ L δ (avgSensitivity ε)
  let c₁ := repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε)
  let c₃ := lyapC3 L σ (maxSensitivity ε)
  have hB : 1 ≤ B := hW.1
  have hρ0 : 0 < ρbar := hW.2.2.1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hμt_pos := effStrongConvexity_pos_of_lt hsmooth.1 hδ hε_lt
  have hc₁_pos : 0 < c₁ := repairedC1_pos hsmooth.1 hδ (avgSensitivity_pos fun i ↦ (hsens i).1)
    (maxSensitivity_pos fun i ↦ (hsens i).1).le
  have hc₃_nn : 0 ≤ c₃ := (lyapC3_pos hsmooth.1 (maxSensitivity_pos fun i ↦ (hsens i).1).le).le
  let dseq : ℕ → ℝ := fun j ↦ γ ((j + 1) * B - 1)
  have hd_nn : ∀ j ≥ 1, 0 ≤ dseq j := fun j hj ↦ hγ_nn _ (Nat.le_sub_of_add_le (by nlinarith))
  have hd_anti : ∀ j ≥ 1, dseq (j + 1) ≤ dseq j := fun j hj ↦ antitone_on_ge_one hγ_anti
    (Nat.le_sub_of_add_le (by nlinarith)) (Nat.sub_le_sub_right (by nlinarith) 1)
  have hstep : ∀ k : ℕ,
      blockLyapSeq P γ θ θps L δ ε B ρbar ((k + 1) * B) ≤
        (1 - (μtilde / 2) * dseq (k + 1)) * blockLyapSeq P γ θ θps L δ ε B ρbar (k * B) +
          (1224 * (B : ℝ) ^ 4 * c₁ * (σ ^ 2 + ς ^ 2) / ρbar ^ 2 * γ (k * B + 1) ^ 3 +
            4 * (B : ℝ) ^ 2 * σ ^ 2 / (n : ℝ) * γ (k * B + 1) ^ 2) := fun k ↦ by
    have hk_le1 := antitone_on_ge_one hγ_anti le_rfl (show 1 ≤ k * B + 1 by omega)
    have hk_nn : 0 ≤ γ (k * B + 1) := hγ_nn _ (by omega)
    have hsq : γ (k * B + 1) ^ 2 ≤ γ 1 ^ 2 := pow_le_pow_left₀ hk_nn hk_le1 2
    have hk_c3 : (B : ℝ) ^ 2 * c₃ * γ (k * B + 1) ^ 2 / ρbar ≤ ρbar / (4 - ρbar) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) hρ0.le).trans
        hγ1_c3
    have hk_quad : 3264 * (B : ℝ) ^ 3 * c₁ * (σ ^ 2 + ς ^ 2) * γ (k * B + 1) ^ 3 ≤
        ρbar ^ 2 * μtilde * γ (k * B + 2 * B - 1) := by
      have hcub : γ (k * B + 1) ^ 3 ≤ γ 1 ^ 2 * (2 * γ ((k + 2) * B - 1)) := by
        rw [pow_succ]; exact mul_le_mul hsq (hratio_end k) hk_nn (sq_nonneg _)
      have h1 : 3264 * (B : ℝ) ^ 3 * c₁ * (σ ^ 2 + ς ^ 2) * γ (k * B + 1) ^ 3 ≤
          (6528 * (B : ℝ) ^ 3 * c₁ * (σ ^ 2 + ς ^ 2) * γ 1 ^ 2) * γ ((k + 2) * B - 1) :=
        (mul_le_mul_of_nonneg_left hcub (by positivity)).trans_eq (by ring)
      have h2 := mul_le_mul_of_nonneg_right hγ1_quad
        (hγ_nn ((k + 2) * B - 1) (Nat.le_sub_of_add_le (by nlinarith)))
      rw [show (k + 2) * B - 1 = k * B + 2 * B - 1 by
        rw [show (k + 2) * B = k * B + 2 * B by ring]] at h1 h2
      exact h1.trans h2
    have hone := blockLyapSeq_one_step hgrad hsc hsmooth hsens hmom hhet htraj hθps hδ hε_lt
      hW (k * B) hγ_nn hγ_anti (hk_le1.trans hγ1_c2) (hk_le1.trans hγ1_c1c2) hk_c3
      (hk_le1.trans hγ1_rho) hk_quad
    rw [show (k + 1) * B = k * B + B by ring, show dseq (k + 1) = γ (k * B + 2 * B - 1) by
      dsimp [dseq]; rw [show (k + 1 + 1) * B = k * B + 2 * B by ring]]
    linarith only [hone]
  have hd1_le : dseq 1 ≤ 1 / (μtilde / 2) :=
    (antitone_on_ge_one hγ_anti le_rfl (show 1 ≤ 2 * B - 1 by omega)).trans
      (hγ1_rho.trans (by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hW.2.2.2.1]))
  have hd1_le2 : dseq 1 ≤ 2 / (μtilde / 2) :=
    hd1_le.trans (div_le_div_of_nonneg_right one_le_two (half_pos hμt_pos).le)
  have hfac : ∀ j ≥ 1, 0 ≤ 1 - (μtilde / 2) * dseq j := fun j hj ↦ by
    have hmul := mul_le_mul_of_nonneg_left ((antitone_on_ge_one hd_anti le_rfl hj).trans hd1_le)
      (half_pos hμt_pos).le
    rw [mul_one_div, div_self (half_pos hμt_pos).ne'] at hmul; linarith only [hmul]
  have hunroll := scalar_lya_unroll (a := μtilde / 2) (d := dseq)
    (s₁ := fun k ↦ blockLyapSeq P γ θ θps L δ ε B ρbar (k * B))
    (s₂ := fun j ↦
      1224 * (B : ℝ) ^ 4 * c₁ * (σ ^ 2 + ς ^ 2) / ρbar ^ 2 * γ ((j - 1) * B + 1) ^ 3 +
        4 * (B : ℝ) ^ 2 * σ ^ 2 / (n : ℝ) * γ ((j - 1) * B + 1) ^ 2)
    (blockLyapSeq P γ θ θps L δ ε B ρbar 0) (by rw [Nat.zero_mul])
    (fun k ↦ by simpa only [Nat.add_sub_cancel] using hstep k) hfac t
  have hs2_le : ∀ j ∈ Finset.Icc 1 (t + 1),
      1224 * (B : ℝ) ^ 4 * c₁ * (σ ^ 2 + ς ^ 2) / ρbar ^ 2 * γ ((j - 1) * B + 1) ^ 3 +
          4 * (B : ℝ) ^ 2 * σ ^ 2 / (n : ℝ) * γ ((j - 1) * B + 1) ^ 2 ≤
        9792 * (B : ℝ) ^ 4 * c₁ * (σ ^ 2 + ς ^ 2) / ρbar ^ 2 * dseq j ^ 3 +
          16 * (B : ℝ) ^ 2 * σ ^ 2 / (n : ℝ) * dseq j ^ 2 := fun j hj ↦ by
    have hj1 := (Finset.mem_Icc.mp hj).1
    have hrat := hratio_end (j - 1)
    rw [show j - 1 + 2 = j + 1 by omega] at hrat
    have hj_nn : 0 ≤ γ ((j - 1) * B + 1) := hγ_nn _ (by omega)
    have hsq : γ ((j - 1) * B + 1) ^ 2 ≤ 4 * dseq j ^ 2 :=
      (pow_le_pow_left₀ hj_nn hrat 2).trans_eq (by dsimp [dseq]; ring)
    have hcub : γ ((j - 1) * B + 1) ^ 3 ≤ 8 * dseq j ^ 3 :=
      (pow_le_pow_left₀ hj_nn hrat 3).trans_eq (by dsimp [dseq]; ring)
    exact (add_le_add (mul_le_mul_of_nonneg_left hcub (by positivity))
      (mul_le_mul_of_nonneg_left hsq (by positivity))).trans_eq (by ring)
  have hsum_le :
      ∑ s ∈ Finset.Icc 1 (t + 1),
          (1224 * (B : ℝ) ^ 4 * c₁ * (σ ^ 2 + ς ^ 2) / ρbar ^ 2 * γ ((s - 1) * B + 1) ^ 3 +
            4 * (B : ℝ) ^ 2 * σ ^ 2 / (n : ℝ) * γ ((s - 1) * B + 1) ^ 2) *
            ∏ i ∈ Finset.Icc (s + 1) (t + 1), (1 - (μtilde / 2) * dseq i) ≤
        ∑ s ∈ Finset.Icc 1 (t + 1),
          (9792 * (B : ℝ) ^ 4 * c₁ * (σ ^ 2 + ς ^ 2) / ρbar ^ 2 * dseq s ^ 3 +
            16 * (B : ℝ) ^ 2 * σ ^ 2 / (n : ℝ) * dseq s ^ 2) *
            ∏ i ∈ Finset.Icc (s + 1) (t + 1), (1 - (μtilde / 2) * dseq i) :=
    Finset.sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_right (hs2_le s hs)
      (Finset.prod_nonneg fun i hi ↦ hfac i (by have := Finset.mem_Icc.mp hi; omega))
  have hsum_split :
      ∑ s ∈ Finset.Icc 1 (t + 1),
          (9792 * (B : ℝ) ^ 4 * c₁ * (σ ^ 2 + ς ^ 2) / ρbar ^ 2 * dseq s ^ 3 +
            16 * (B : ℝ) ^ 2 * σ ^ 2 / (n : ℝ) * dseq s ^ 2) *
            ∏ i ∈ Finset.Icc (s + 1) (t + 1), (1 - (μtilde / 2) * dseq i) =
        (9792 * (B : ℝ) ^ 4 * c₁ * (σ ^ 2 + ς ^ 2) / ρbar ^ 2) *
            ∑ s ∈ Finset.Icc 1 (t + 1),
              dseq s ^ (2 + 1) * ∏ i ∈ Finset.Icc (s + 1) (t + 1), (1 - dseq i * (μtilde / 2)) +
          (16 * (B : ℝ) ^ 2 * σ ^ 2 / (n : ℝ)) *
            ∑ s ∈ Finset.Icc 1 (t + 1),
              dseq s ^ 2 * ∏ i ∈ Finset.Icc (s + 1) (t + 1), (1 - dseq i * (μtilde / 2)) := by
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun s _ ↦ ?_ <;>
      · have hp : ∏ i ∈ Finset.Icc (s + 1) (t + 1), (1 - (μtilde / 2) * dseq i) =
            ∏ i ∈ Finset.Icc (s + 1) (t + 1), (1 - dseq i * (μtilde / 2)) :=
          Finset.prod_congr rfl fun i _ ↦ by ring
        rw [hp]; ring
  have hratio_d : ∀ j ≥ 1,
      dseq j ^ 2 ≤ (1 + (μtilde / 2) / 2 * dseq (j + 1)) * dseq (j + 1) ^ 2 := fun j hj ↦ by
    have h := hratio_lya j hj; dsimp [dseq]; linarith only [h]
  have hp2 := stepSizeProdSum_le_linearRatio (half_pos hμt_pos) (p := 2) (by norm_num)
    hd_nn hd_anti hd1_le hratio_d (Nat.succ_pos t)
  have hp1 := (stepSizeProdSum_le_p1 (half_pos hμt_pos) hd_nn hd_anti hd1_le2
    (linearRatio_p1_of_sq (div_nonneg (half_pos hμt_pos).le zero_le_two) hd_nn hd_anti hratio_d)
    (Nat.succ_pos t)).2
  have hterm1 : (9792 * (B : ℝ) ^ 4 * c₁ * (σ ^ 2 + ς ^ 2) / ρbar ^ 2) *
        ∑ s ∈ Finset.Icc 1 (t + 1),
          dseq s ^ (2 + 1) * ∏ i ∈ Finset.Icc (s + 1) (t + 1), (1 - dseq i * (μtilde / 2)) ≤
      39168 * (B : ℝ) ^ 4 * c₁ * (σ ^ 2 + ς ^ 2) / (ρbar ^ 2 * μtilde) *
        γ ((t + 2) * B - 1) ^ 2 :=
    (mul_le_mul_of_nonneg_left hp2 (by positivity)).trans_eq
      (by dsimp [μtilde, dseq]; field_simp [hρ0.ne', hμt_pos.ne']; ring)
  have hterm2 : (16 * (B : ℝ) ^ 2 * σ ^ 2 / (n : ℝ)) *
        ∑ s ∈ Finset.Icc 1 (t + 1),
          dseq s ^ 2 * ∏ i ∈ Finset.Icc (s + 1) (t + 1), (1 - dseq i * (μtilde / 2)) ≤
      64 * (B : ℝ) ^ 2 * σ ^ 2 / (μtilde * (n : ℝ)) * γ ((t + 2) * B - 1) :=
    (mul_le_mul_of_nonneg_left hp1 (by positivity)).trans_eq
      (by dsimp [μtilde, dseq]; field_simp [hμt_pos.ne', hn_pos.ne']; ring)
  have hprod_id : ∏ i ∈ Finset.Icc 1 (t + 1), (1 - (μtilde / 2) * dseq i) =
      ∏ i ∈ Finset.Icc 1 (t + 1), (1 - μtilde * γ ((i + 1) * B - 1) / 2) :=
    Finset.prod_congr rfl fun i _ ↦ by dsimp [dseq]; ring
  rw [hprod_id] at hunroll
  have hsum_cmp := hsum_le.trans_eq hsum_split
  dsimp [μtilde, c₁] at hunroll hsum_cmp hterm1 hterm2
  linarith only [hunroll, hsum_cmp, hterm1, hterm2]

private lemma blockIterateError_le_deltabar [NeZero n] [StandardBorelSpace Ω] [MeasurableSpace Z]
    [PseudoMetricSpace Z] [SecondCountableTopology Z] [BorelSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {γ : ℕ → ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Zrv : ℕ → Fin n → Ω → Z}
    {μ L σ ς δ ρbar : ℝ} {ε : Fin n → ℝ} {θps : EuclideanSpace ℝ (Fin d)} {B : ℕ}
    (hgrad : HasExpectedGradient D ℓ g) (hsc : IsExpectedStronglyConvex D ℓ μ)
    (hsmooth : IsJointlySmoothLoss L ℓ g) (hsens : IsAgentSensitive D ε)
    (hmom : HasLinearGrowthSecondMoment D g θps σ)
    (hhet : HasLinearGrowthHeterogeneity D g θps ς)
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv) (hθps : avgExpectedGrad D g θps θps = 0)
    (hδ : 0 < δ) (hε_lt : avgSensitivity ε < μ / ((1 + δ) * L))
    (hW : IsBConnectedMixing W B ρbar)
    (hγ_nn : ∀ j ≥ 1, 0 ≤ γ j) (hγ_anti : ∀ j ≥ 1, γ (j + 1) ≤ γ j)
    (hγ1_c2 : γ 1 ≤
      effStrongConvexity μ L δ (avgSensitivity ε) / lyapC2 L σ n (maxSensitivity ε))
    (hγ1_c1c2 : γ 1 ≤
      repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) / lyapC2 L σ n (maxSensitivity ε))
    (hγ1_c3 : (B : ℝ) ^ 2 * lyapC3 L σ (maxSensitivity ε) * γ 1 ^ 2 / ρbar ≤ ρbar / (4 - ρbar))
    (hγ1_rho : γ 1 ≤ ρbar / (8 * effStrongConvexity μ L δ (avgSensitivity ε)))
    (hγ1_quad : 6528 * (B : ℝ) ^ 3 * repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) *
      (σ ^ 2 + ς ^ 2) * γ 1 ^ 2 ≤ ρbar ^ 2 * effStrongConvexity μ L δ (avgSensitivity ε))
    (hratio_end : ∀ k : ℕ, γ (k * B + 1) ≤ 2 * γ ((k + 2) * B - 1))
    (hratio_lya : ∀ j ≥ 1, γ ((j + 1) * B - 1) ^ 2 ≤
      (1 + effStrongConvexity μ L δ (avgSensitivity ε) / 4 * γ ((j + 2) * B - 1)) *
        γ ((j + 2) * B - 1) ^ 2)
    (j : ℕ) :
    blockIterateError P θ θps B (j * B) ≤
      blockLyapSeq P γ θ θps L δ ε B ρbar 0 + 6 * (B : ℝ) +
        64 * (B : ℝ) ^ 2 * σ ^ 2 / (lyapC2 L σ n (maxSensitivity ε) * (n : ℝ)) := by
  let μtilde := effStrongConvexity μ L δ (avgSensitivity ε)
  let c₁ := repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε)
  let c₂ := lyapC2 L σ n (maxSensitivity ε)
  obtain ⟨hB, hρ0, hρ1, hn_pos, hμt_pos, hc₁_pos, hc₂_pos⟩ :
      1 ≤ B ∧ 0 < ρbar ∧ ρbar ≤ 1 ∧ (0 : ℝ) < n ∧
        0 < effStrongConvexity μ L δ (avgSensitivity ε) ∧ 0 < c₁ ∧ 0 < c₂ :=
    timeVaryingBlock_setup hW hsmooth.1 hδ (fun i ↦ (hsens i).1) hε_lt
  rcases j with _ | j
  · rw [Nat.zero_mul]
    have h0 := blockIterateError_le_blockLyapSeq P θ θps hsmooth.1 hδ (fun i ↦ (hsens i).1)
      hρ0 (hγ_nn 1 le_rfl) B
    have hpos : 0 ≤ 6 * (B : ℝ) + 64 * (B : ℝ) ^ 2 * σ ^ 2 / (c₂ * (n : ℝ)) := by positivity
    linarith only [h0, hpos]
  · have hj_le := blockIterateError_le_blockLyapSeq P θ θps hsmooth.1 hδ (fun i ↦ (hsens i).1)
      hρ0 (hγ_nn ((j + 1) * B + 1) (by omega)) B
    have hunr := blockLyapSeq_unroll hgrad hsc hsmooth hsens hmom hhet htraj hθps hδ hε_lt hW
      hγ_nn hγ_anti hγ1_c2 hγ1_c1c2 hγ1_c3 hγ1_rho hγ1_quad hratio_end hratio_lya j
    have hprod_le : ∏ i ∈ Finset.Icc 1 (j + 1), (1 - μtilde * γ ((i + 1) * B - 1) / 2) ≤ 1 := by
      refine Finset.prod_le_one₀ (fun i hi ↦ ?_) (fun i hi ↦ ?_)
      · have hi1 := (Finset.mem_Icc.mp hi).1
        have hi_le1 : γ ((i + 1) * B - 1) ≤ γ 1 :=
          antitone_on_ge_one hγ_anti le_rfl (Nat.le_sub_of_add_le (by nlinarith))
        have hi_inv : γ ((i + 1) * B - 1) ≤ 2 / μtilde := hi_le1.trans
          (hγ1_rho.trans (by rw [div_le_div_iff₀ (by positivity) hμt_pos]; nlinarith [hρ1]))
        have hmul := mul_le_mul_of_nonneg_left hi_inv hμt_pos.le
        rw [mul_div_cancel₀ _ hμt_pos.ne'] at hmul; linarith only [hmul]
      · have hi1 := (Finset.mem_Icc.mp hi).1
        have := mul_nonneg hμt_pos.le
          (hγ_nn ((i + 1) * B - 1) (Nat.le_sub_of_add_le (by nlinarith)))
        linarith only [this]
    have hL₀_nn := blockLyapSeq_nonneg P θ θps hsmooth.1 hδ (fun i ↦ (hsens i).1)
      hρ0 (hγ_nn 1 le_rfl) B
    have hprod_mul : (∏ i ∈ Finset.Icc 1 (j + 1), (1 - μtilde * γ ((i + 1) * B - 1) / 2)) *
        blockLyapSeq P γ θ θps L δ ε B ρbar 0 ≤ blockLyapSeq P γ θ θps L δ ε B ρbar 0 :=
      mul_le_of_le_one_left hL₀_nn hprod_le
    have hj_le1 : γ ((j + 2) * B - 1) ≤ γ 1 :=
      antitone_on_ge_one hγ_anti le_rfl (Nat.le_sub_of_add_le (by nlinarith))
    have hsq_le := pow_le_pow_left₀ (hγ_nn _ (Nat.le_sub_of_add_le (by nlinarith))) hj_le1 2
    have hb1 : 39168 * (B : ℝ) ^ 4 * c₁ * (σ ^ 2 + ς ^ 2) / (ρbar ^ 2 * μtilde) *
        γ ((j + 2) * B - 1) ^ 2 ≤ 6 * (B : ℝ) := by
      have h2 := (div_le_iff₀ (by positivity : 0 < ρbar ^ 2 * μtilde)).mpr
        (by linarith only [mul_le_mul_of_nonneg_left hγ1_quad (by positivity : 0 ≤ 6 * (B : ℝ))] :
          39168 * (B : ℝ) ^ 4 * c₁ * (σ ^ 2 + ς ^ 2) * γ 1 ^ 2 ≤
            6 * (B : ℝ) * (ρbar ^ 2 * μtilde))
      refine (mul_le_mul_of_nonneg_left hsq_le (by positivity)).trans ?_
      rw [show 39168 * (B : ℝ) ^ 4 * c₁ * (σ ^ 2 + ς ^ 2) / (ρbar ^ 2 * μtilde) * γ 1 ^ 2 =
        39168 * (B : ℝ) ^ 4 * c₁ * (σ ^ 2 + ς ^ 2) * γ 1 ^ 2 / (ρbar ^ 2 * μtilde) by ring]
      exact h2
    have hb2 : 64 * (B : ℝ) ^ 2 * σ ^ 2 / (μtilde * (n : ℝ)) * γ ((j + 2) * B - 1) ≤
        64 * (B : ℝ) ^ 2 * σ ^ 2 / (c₂ * (n : ℝ)) :=
      (mul_le_mul_of_nonneg_left (hj_le1.trans hγ1_c2) (by positivity)).trans_eq
        (by dsimp [μtilde, c₂]; field_simp [hμt_pos.ne', hc₂_pos.ne', hn_pos.ne'])
    dsimp [μtilde, c₁, c₂] at hj_le hunr hprod_mul hb1 hb2 ⊢
    linarith only [hj_le, hunr, hprod_mul, hb1, hb2]

/-- **Main Time-Varying Graph Convergence Theorem (`Appendix F`, `L1465-1526`)**:
for any `k : ℕ`, both the `B`-block iterate error `blockIterateError ... (k * B)` and the
`B`-block consensus error `blockConsensusError ... (k * B)` admit explicit non-asymptotic
geometric-plus-step-size bounds under `IsBConnectedMixing W B ρbar` and standard Lean axioms. -/
theorem dsgdGd_timeVarying_convergence [NeZero n] [StandardBorelSpace Ω] [MeasurableSpace Z]
    [PseudoMetricSpace Z] [SecondCountableTopology Z] [BorelSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {γ : ℕ → ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Zrv : ℕ → Fin n → Ω → Z}
    {μ L σ ς δ ρbar : ℝ} {ε : Fin n → ℝ} {θps : EuclideanSpace ℝ (Fin d)} {B : ℕ}
    (hgrad : HasExpectedGradient D ℓ g) (hsc : IsExpectedStronglyConvex D ℓ μ)
    (hsmooth : IsJointlySmoothLoss L ℓ g) (hsens : IsAgentSensitive D ε)
    (hmom : HasLinearGrowthSecondMoment D g θps σ)
    (hhet : HasLinearGrowthHeterogeneity D g θps ς)
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv) (hθps : avgExpectedGrad D g θps θps = 0)
    (hδ : 0 < δ) (hε_lt : avgSensitivity ε < μ / ((1 + δ) * L))
    (hW : IsBConnectedMixing W B ρbar)
    (hγ_nn : ∀ j ≥ 1, 0 ≤ γ j) (hγ_anti : ∀ j ≥ 1, γ (j + 1) ≤ γ j)
    (hγ1_c2 : γ 1 ≤
      effStrongConvexity μ L δ (avgSensitivity ε) / lyapC2 L σ n (maxSensitivity ε))
    (hγ1_c1c2 : γ 1 ≤
      repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) / lyapC2 L σ n (maxSensitivity ε))
    (hγ1_c3 : (B : ℝ) ^ 2 * lyapC3 L σ (maxSensitivity ε) * γ 1 ^ 2 / ρbar ≤ ρbar / (4 - ρbar))
    (hγ1_rho : γ 1 ≤ ρbar / (8 * effStrongConvexity μ L δ (avgSensitivity ε)))
    (hγ1_quad : 6528 * (B : ℝ) ^ 3 * repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) *
      (σ ^ 2 + ς ^ 2) * γ 1 ^ 2 ≤ ρbar ^ 2 * effStrongConvexity μ L δ (avgSensitivity ε))
    (hratio_end : ∀ k : ℕ, γ (k * B + 1) ≤ 2 * γ ((k + 2) * B - 1))
    (hratio_lya : ∀ j ≥ 1, γ ((j + 1) * B - 1) ^ 2 ≤
      (1 + effStrongConvexity μ L δ (avgSensitivity ε) / 4 * γ ((j + 2) * B - 1)) *
        γ ((j + 2) * B - 1) ^ 2)
    (hratio_cs : ∀ j ≥ 1,
      γ ((j - 1) * B + 1) ^ 2 ≤ (1 + ρbar / (8 - 2 * ρbar)) * γ (j * B + 1) ^ 2)
    (k : ℕ) :
    let μtilde := effStrongConvexity μ L δ (avgSensitivity ε)
    let c₁ := repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε)
    let c₂ := lyapC2 L σ n (maxSensitivity ε)
    let L₀ := blockLyapSeq P γ θ θps L δ ε B ρbar 0
    let Δbar := L₀ + 6 * (B : ℝ) + 64 * (B : ℝ) ^ 2 * σ ^ 2 / (c₂ * (n : ℝ))
    (blockIterateError P θ θps B (k * B) ≤
      (∏ i ∈ Finset.Icc 1 k, (1 - μtilde * γ ((i + 1) * B - 1) / 2)) * L₀ +
        39168 * (B : ℝ) ^ 4 * c₁ * (σ ^ 2 + ς ^ 2) / (ρbar ^ 2 * μtilde) *
          γ (max ((k + 1) * B - 1) 1) ^ 2 +
        64 * (B : ℝ) ^ 2 * σ ^ 2 / (μtilde * (n : ℝ)) * γ (max ((k + 1) * B - 1) 1)) ∧
    (blockConsensusError P θ B (k * B) ≤
      (1 - ρbar / 4) ^ k * blockConsensusError P θ B 0 +
        16 * (B : ℝ) ^ 2 *
          (9 * (B : ℝ) * (n : ℝ) * (σ ^ 2 + ς ^ 2) + 24 * (n : ℝ) * (σ ^ 2 + ς ^ 2) * Δbar) /
          ρbar ^ 2 * γ ((k - 1) * B + 1) ^ 2) := by
  let μtilde := effStrongConvexity μ L δ (avgSensitivity ε)
  let c₁ := repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε)
  let c₂ := lyapC2 L σ n (maxSensitivity ε)
  let c₃ := lyapC3 L σ (maxSensitivity ε)
  let L₀ := blockLyapSeq P γ θ θps L δ ε B ρbar 0
  let Δbar := L₀ + 6 * (B : ℝ) + 64 * (B : ℝ) ^ 2 * σ ^ 2 / (c₂ * (n : ℝ))
  obtain ⟨hB, hρ0, hρ1, hn_pos, hμt_pos, hc₁_pos, hc₂_pos⟩ :
      1 ≤ B ∧ 0 < ρbar ∧ ρbar ≤ 1 ∧ (0 : ℝ) < n ∧
        0 < effStrongConvexity μ L δ (avgSensitivity ε) ∧ 0 < c₁ ∧ 0 < c₂ :=
    timeVaryingBlock_setup hW hsmooth.1 hδ (fun i ↦ (hsens i).1) hε_lt
  have hc₃_nn : 0 ≤ c₃ := (lyapC3_pos hsmooth.1 (maxSensitivity_pos fun i ↦ (hsens i).1).le).le
  have hL₀_nn := blockLyapSeq_nonneg P θ θps hsmooth.1 hδ (fun i ↦ (hsens i).1)
    hρ0 (hγ_nn 1 le_rfl) B
  have hΔbar_nn : 0 ≤ Δbar := by dsimp [Δbar]; positivity
  have hΔ_all : ∀ j : ℕ, blockIterateError P θ θps B (j * B) ≤ Δbar := fun j ↦
    blockIterateError_le_deltabar hgrad hsc hsmooth hsens hmom hhet htraj hθps hδ hε_lt hW
      hγ_nn hγ_anti hγ1_c2 hγ1_c1c2 hγ1_c3 hγ1_rho hγ1_quad hratio_end hratio_lya j
  cases k with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one,
      Finset.prod_empty, one_mul, pow_zero, Nat.zero_sub]
    have h0 := blockIterateError_le_blockLyapSeq P θ θps hsmooth.1 hδ (fun i ↦ (hsens i).1)
      hρ0 (hγ_nn 1 le_rfl) B
    have hmax_nn := hγ_nn _ (le_max_right (B - 1) 1)
    have hadd1 : 0 ≤ 39168 * (B : ℝ) ^ 4 * c₁ * (σ ^ 2 + ς ^ 2) / (ρbar ^ 2 * μtilde) *
        γ (max (B - 1) 1) ^ 2 + 64 * (B : ℝ) ^ 2 * σ ^ 2 / (μtilde * (n : ℝ)) *
        γ (max (B - 1) 1) := by positivity
    have hadd2 : 0 ≤ 16 * (B : ℝ) ^ 2 *
        (9 * (B : ℝ) * (n : ℝ) * (σ ^ 2 + ς ^ 2) + 24 * (n : ℝ) * (σ ^ 2 + ς ^ 2) * Δbar) /
        ρbar ^ 2 * γ 1 ^ 2 := by positivity
    refine ⟨?_, ?_⟩
    · dsimp [L₀, μtilde, c₁] at h0 hadd1 ⊢; linarith only [h0, hadd1]
    · have hP0 := blockConsensusError_nonneg P θ B 0
      dsimp [Δbar, L₀, c₂] at hadd2 ⊢; linarith only [hP0, hadd2]
  | succ t =>
    have h_it : blockIterateError P θ θps B ((t + 1) * B) ≤
        (∏ i ∈ Finset.Icc 1 (t + 1), (1 - μtilde * γ ((i + 1) * B - 1) / 2)) * L₀ +
          39168 * (B : ℝ) ^ 4 * c₁ * (σ ^ 2 + ς ^ 2) / (ρbar ^ 2 * μtilde) *
            γ (max ((t + 1 + 1) * B - 1) 1) ^ 2 +
          64 * (B : ℝ) ^ 2 * σ ^ 2 / (μtilde * (n : ℝ)) *
            γ (max ((t + 1 + 1) * B - 1) 1) := by
      rw [Nat.max_eq_left (Nat.le_sub_of_add_le (by nlinarith))]
      exact (blockIterateError_le_blockLyapSeq P θ θps hsmooth.1 hδ (fun i ↦ (hsens i).1)
        hρ0 (hγ_nn ((t + 1) * B + 1) (by omega)) B).trans
        (blockLyapSeq_unroll hgrad hsc hsmooth hsens hmom hhet htraj hθps hδ hε_lt hW
          hγ_nn hγ_anti hγ1_c2 hγ1_c1c2 hγ1_c3 hγ1_rho hγ1_quad hratio_end hratio_lya t)
    let γcs : ℕ → ℝ := fun j ↦ γ ((j - 1) * B + 1)
    let Ccs : ℝ := 2 * (B : ℝ) ^ 2 *
      (9 * (B : ℝ) * (n : ℝ) * (σ ^ 2 + ς ^ 2) + 24 * (n : ℝ) * (σ ^ 2 + ς ^ 2) * Δbar) / ρbar
    have hcons_step : ∀ j : ℕ, blockConsensusError P θ B ((j + 1) * B) ≤
        (1 - ρbar / 4) * blockConsensusError P θ B (j * B) + Ccs * γcs (j + 1) ^ 2 := fun j ↦ by
      have hsq := pow_le_pow_left₀ (hγ_nn _ (by omega))
        (antitone_on_ge_one hγ_anti le_rfl (show 1 ≤ j * B + 1 by omega)) 2
      have hj_c3 : (B : ℝ) ^ 2 * c₃ * γ (j * B + 1) ^ 2 / ρbar ≤ ρbar / (4 - ρbar) :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) hρ0.le).trans
          hγ1_c3
      have hcon := consensus_lemma_block_contraction hgrad hsmooth hsens hmom hhet htraj hW
        (j * B) hγ_nn hγ_anti hj_c3
      rw [show j * B + B = (j + 1) * B by ring] at hcon
      have hmul_Δ := mul_le_mul_of_nonneg_left (show blockIterateError P θ θps B (j * B) +
          blockIterateError P θ θps B ((j + 1) * B) ≤ 2 * Δbar by
        linarith only [hΔ_all j, hΔ_all (j + 1)])
        (by positivity : 0 ≤ (2 / ρbar) *
          ((B : ℝ) ^ 2 * (12 * (n : ℝ) * (σ ^ 2 + ς ^ 2)) * γ (j * B + 1) ^ 2))
      have hid : (2 / ρbar) *
            ((B : ℝ) ^ 3 * (9 * (n : ℝ) * (σ ^ 2 + ς ^ 2)) * γ (j * B + 1) ^ 2) +
            (2 / ρbar) * ((B : ℝ) ^ 2 * (12 * (n : ℝ) * (σ ^ 2 + ς ^ 2)) * γ (j * B + 1) ^ 2) *
              (2 * Δbar) = Ccs * γcs (j + 1) ^ 2 := by
        dsimp [Ccs, γcs]; ring
      linarith only [hcon, hmul_Δ, hid]
    have hunr_cs := scalar_geom_unroll (by linarith only [hρ1] : 0 ≤ 1 - ρbar / 4)
      (u := fun j ↦ blockConsensusError P θ B (j * B)) (b := fun j ↦ Ccs * γcs j ^ 2)
      hcons_step t
    have hratio_cs' : ∀ j ≥ 1,
        γcs j ^ 2 ≤ (1 + (ρbar / 2) / (4 - 2 * (ρbar / 2))) * γcs (j + 1) ^ 2 := fun j hj ↦ by
      have heq : 1 + (ρbar / 2) / (4 - 2 * (ρbar / 2)) = 1 + ρbar / (8 - 2 * ρbar) := by
        rw [show 4 - 2 * (ρbar / 2) = (8 - 2 * ρbar) / 2 by ring,
          div_div_div_cancel_right₀ two_ne_zero]
      rw [heq]; exact hratio_cs j hj
    have hgeom := stepSizeGeomSum_le (half_pos hρ0) (by linarith only [hρ1]) 2
      (fun j _ ↦ hγ_nn _ (by omega)) hratio_cs' t
    rw [show ∑ i ∈ Finset.Icc 1 (t + 1), (1 - (ρbar / 2) / 2) ^ (t + 1 - i) * γcs i ^ 2 =
        ∑ i ∈ Finset.Icc 1 (t + 1), (1 - ρbar / 4) ^ (t + 1 - i) * γcs i ^ 2 from
      Finset.sum_congr rfl fun i _ ↦ by ring] at hgeom
    have hsum_rew : ∑ s ∈ Finset.Icc 1 (t + 1), (1 - ρbar / 4) ^ (t + 1 - s) * (Ccs * γcs s ^ 2) =
        Ccs * ∑ s ∈ Finset.Icc 1 (t + 1), (1 - ρbar / 4) ^ (t + 1 - s) * γcs s ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ by ring
    have hmult := mul_le_mul_of_nonneg_left hgeom (by dsimp [Ccs]; positivity : 0 ≤ Ccs)
    have hid_cs : Ccs * (4 / (ρbar / 2) * γcs (t + 1) ^ 2) =
        16 * (B : ℝ) ^ 2 *
          (9 * (B : ℝ) * (n : ℝ) * (σ ^ 2 + ς ^ 2) + 24 * (n : ℝ) * (σ ^ 2 + ς ^ 2) * Δbar) /
          ρbar ^ 2 * γ ((t + 1 - 1) * B + 1) ^ 2 := by
      dsimp [Ccs, γcs]; field_simp [hρ0.ne']; ring
    rw [Nat.zero_mul] at hunr_cs
    refine ⟨h_it, ?_⟩
    dsimp [Δbar, L₀, c₂] at hid_cs ⊢
    linarith only [hunr_cs, hsum_rew, hmult, hid_cs]

end BlockLyapunov

end Papers.arxiv_2209_03811
