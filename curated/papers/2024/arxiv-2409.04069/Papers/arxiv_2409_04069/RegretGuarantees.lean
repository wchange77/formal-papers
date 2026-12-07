module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Vlachos, Anastasios Tsiamis,
   Aren Karapetyan, Efe C. Balta, John Lygeros, "Online Residual Learning from Offline Experts
   for Pedestrian Tracking", arXiv:2409.04069 (v1), https://arxiv.org/abs/2409.04069. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04069.RLSAnalysis

/-!
# Multi-Expert Regret Guarantees, Static Baselines, and Erratum Witness

This module proves the multi-expert regret theorems and baseline corollaries of Vlachos, Tsiamis,
Karapetyan, Balta, and Lygeros (*Online Residual Learning from Offline Experts for Pedestrian
Tracking*, `arXiv:2409.04069v1`, `Section 4`, `Section 5.3`, and `Appendix A`):

1. **Multi-expert Hedge regret and exponential concavity of squared loss**
   (`Appendix A`, `Lemma 1` / `lem:MOE` and `Lemma 2` / `lem:exp_concavity`):
   `orl_multi_expert_regret`, `sqLoss_isExpConcaveOn`, `orl_sqLoss_isExpConcaveOn`, and
   `orl_expert_meta_regret`.
2. **Dynamic regret guarantees for ORL** (`Section 4`, `Theorem 1` / `thm:regret_guarantees`,
   `Equations (11)–(12)`): `tunedForgettingFactor`, `orl_dynamic_regret_theorem_explicit`, and
   `orl_dynamic_regret_theorem_tuned`, bounding
   `ℒ_T - ℒ_T(M_{1:T,i}) ≤ max{O(log T), O(√(T V_T))} + O(log N)` unconditionally under standard
   Lean axioms.
3. **Static benchmark sanity checks and Average Displacement Error** (`Section 4`,
   `Section 5.3`): `orl_static_regret_bound`, `zeroPredictorMatrix`,
   `orl_static_regret_vs_offline_baseline`, `lastResidualMatrix`,
   `orl_static_regret_vs_constant_residual_baseline`, and `orl_ade_bound`.
4. **Compiling counterexample to the omitted memory factor `p` in `Equation (12)`**
   (`erratum_omitted_memory_factor_counterexample`): demonstrates that for `p ≥ 2` (specifically
   `p = 16, D = 1, D_r = 1`), `‖ê_{t,i}‖` can reach `√p D D_r = 4 > D D_r` and
   `λ = (4 (D_r^2 + D^2 D_r^2))⁻¹` violates exponential concavity on feasible predictions.
-/

public section

namespace Papers.arxiv_2409_04069

/-! ### Multi-Expert Hedge Regret and Exponential Concavity (`Appendix A`, Lemmas 1–2) -/

private lemma hedge_expConcave_regret_timeVarying {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype ι] [Nonempty ι] {D : ℕ → Set E} {f : ℕ → E → ℝ} {expertPred : ℕ → ι → E} {η : ℝ}
    (hη : 0 < η) (T : ℕ) (hmem : ∀ t < T, ∀ i : ι, expertPred t i ∈ D t)
    (hexp : ∀ t < T, Optimization.IsExpConcaveOn (D t) (f t) η) (i : ι) :
    ∑ t ∈ Finset.range T,
        f t (Optimization.hedgePred (fun s j ↦ f s (expertPred s j)) η expertPred t) ≤
      ∑ t ∈ Finset.range T, f t (expertPred t i) + Real.log (Fintype.card ι) / η := by
  let loss : ℕ → ι → ℝ := fun s j ↦ f s (expertPred s j)
  let Φ : ℕ → ℝ := fun t ↦ ∑ j : ι, Real.exp (-η * ∑ s ∈ Finset.range t, loss s j)
  have hΦ_pos : ∀ t : ℕ, 0 < Φ t := fun t ↦
    Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hΦ_zero : Φ 0 = (Fintype.card ι : ℝ) := by
    simp [Φ]
  have hstep : ∀ t < T,
      Real.log (Φ (t + 1)) - Real.log (Φ t) ≤
        -η * f t (Optimization.hedgePred loss η expertPred t) := by
    intro t ht
    have hjensen :
        ∑ j : ι, Optimization.hedgeWeights loss η t j * Real.exp (-η * f t (expertPred t j)) ≤
          Real.exp (-η * f t (Optimization.hedgePred loss η expertPred t)) := by
      simpa only [smul_eq_mul, Optimization.hedgePred_apply] using
        (hexp t ht).concaveOn_exp.le_map_sum
          (fun j _ ↦ Optimization.hedgeWeights_nonneg loss η t j)
          (Optimization.sum_hedgeWeights loss η t)
          (fun j _ ↦ hmem t ht j)
    have hratio :
        ∑ j : ι, Optimization.hedgeWeights loss η t j * Real.exp (-η * f t (expertPred t j)) =
          Φ (t + 1) / Φ t := by
      have hterm : ∀ j : ι,
          Optimization.hedgeWeights loss η t j * Real.exp (-η * f t (expertPred t j)) =
            Real.exp (-η * ∑ s ∈ Finset.range (t + 1), loss s j) / Φ t := by
        intro j
        rw [Optimization.hedgeWeights_eq_softmax loss η t j]
        dsimp [Φ, loss]
        rw [div_mul_eq_mul_div, ← Real.exp_add, Finset.sum_range_succ, mul_add]
      simp_rw [hterm]
      rw [← Finset.sum_div]
    rw [hratio] at hjensen
    have hlog := Real.log_le_log (div_pos (hΦ_pos (t + 1)) (hΦ_pos t)) hjensen
    rwa [Real.log_div (hΦ_pos (t + 1)).ne' (hΦ_pos t).ne', Real.log_exp] at hlog
  have hsum_steps :
      Real.log (Φ T) - Real.log (Φ 0) ≤
        -η * ∑ t ∈ Finset.range T, f t (Optimization.hedgePred loss η expertPred t) := by
    calc Real.log (Φ T) - Real.log (Φ 0)
        = ∑ t ∈ Finset.range T, (Real.log (Φ (t + 1)) - Real.log (Φ t)) :=
          (Finset.sum_range_sub (fun t ↦ Real.log (Φ t)) T).symm
      _ ≤ ∑ t ∈ Finset.range T, (-η * f t (Optimization.hedgePred loss η expertPred t)) :=
          Finset.sum_le_sum fun t ht ↦ hstep t (Finset.mem_range.mp ht)
      _ = -η * ∑ t ∈ Finset.range T, f t (Optimization.hedgePred loss η expertPred t) := by
          rw [← Finset.mul_sum]
  have hlower :
      -η * ∑ s ∈ Finset.range T, f s (expertPred s i) ≤ Real.log (Φ T) := by
    have hle : Real.exp (-η * ∑ s ∈ Finset.range T, loss s i) ≤ Φ T :=
      Finset.single_le_sum
        (f := fun j ↦ Real.exp (-η * ∑ s ∈ Finset.range T, loss s j))
        (fun j _ ↦ Real.exp_nonneg _) (Finset.mem_univ i)
    have hlog := Real.log_le_log (Real.exp_pos _) hle
    rwa [Real.log_exp] at hlog
  have hcombined :
      η * ∑ t ∈ Finset.range T, f t (Optimization.hedgePred loss η expertPred t) ≤
        η * ∑ s ∈ Finset.range T, f s (expertPred s i) + Real.log (Fintype.card ι) := by
    rw [hΦ_zero] at hsum_steps
    linarith
  calc ∑ t ∈ Finset.range T, f t (Optimization.hedgePred loss η expertPred t)
      = (η * ∑ t ∈ Finset.range T, f t (Optimization.hedgePred loss η expertPred t)) / η := by
        field_simp [hη.ne']
    _ ≤ (η * ∑ s ∈ Finset.range T, f s (expertPred s i) + Real.log (Fintype.card ι)) / η :=
        div_le_div_of_nonneg_right hcombined hη.le
    _ = ∑ t ∈ Finset.range T, f t (expertPred t i) + Real.log (Fintype.card ι) / η := by
        rw [add_div]
        congr 1
        field_simp [hη.ne']

/-- **Lemma 1 (`Multiple experts, exp-concavity`, `Appendix A`, `lem:MOE`)**: if for each round
`1 ≤ t ≤ T` the squared loss `x ↦ ℓ_t(x)` is `α`-exponentially concave (`α > 0`) on a set `Dset`
containing every expert prediction `expertPred t i`, then with learning rate `λ = α` the aggregate
ORL prediction satisfies `ℒ_T ≤ ℒ_{T,i} + (1 / α) log N` for every expert `i`. -/
theorem orl_multi_expert_regret {n N : ℕ} [NeZero N]
    (r : ℤ → EuclideanSpace ℝ (Fin n))
    (expertPred : ℕ → Fin N → EuclideanSpace ℝ (Fin n))
    {Dset : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ}
    (hα : 0 < α) (T : ℕ)
    (hmem : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin N, expertPred t i ∈ Dset)
    (hexp : ∀ t ∈ Finset.Icc 1 T,
      Optimization.IsExpConcaveOn Dset (fun x ↦ sqLoss (r (t : ℤ)) x) α)
    (i : Fin N) :
    orlCumulativeLoss r expertPred α T ≤
      cumulativeLoss (fun t ↦ r (t : ℤ)) (fun t ↦ expertPred t i) T +
        Real.log (N : ℝ) / α := by
  rw [orlCumulativeLoss_def, cumulativeLoss_eq_sum_range, cumulativeLoss_eq_sum_range]
  have hmem0 : ∀ s < T, ∀ j : Fin N, expertPred (s + 1) j ∈ Dset := fun s hs j ↦
    hmem (s + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) j
  have hexp0 : ∀ s < T,
      Optimization.IsExpConcaveOn Dset (fun x ↦ sqLoss (r ((s + 1 : ℕ) : ℤ)) x) α :=
    fun s hs ↦ hexp (s + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hhedge := Optimization.hedge_expConcave_regret
    (f := fun s x ↦ sqLoss (r ((s + 1 : ℕ) : ℤ)) x)
    (expertPred := fun s j ↦ expertPred (s + 1) j)
    hα T hmem0 hexp0 i
  have hpred_eq : ∀ s ∈ Finset.range T,
      orlAggregatePred r expertPred α (s + 1) =
        Optimization.hedgePred
          (fun u j ↦ sqLoss (r ((u + 1 : ℕ) : ℤ)) (expertPred (u + 1) j))
          α (fun u j ↦ expertPred (u + 1) j) s := by
    intro s _
    rw [orlAggregatePred_def]
    have hloss_eq :
        expertLossSeq r expertPred =
          fun u j ↦ sqLoss (r ((u + 1 : ℕ) : ℤ)) (expertPred (u + 1) j) := by
      funext u j
      exact expertLossSeq_def r expertPred u j
    rw [hloss_eq, Nat.add_sub_cancel]
  have hsum_lhs :
      ∑ s ∈ Finset.range T,
        sqLoss (r ((s + 1 : ℕ) : ℤ)) (orlAggregatePred r expertPred α (s + 1)) =
      ∑ s ∈ Finset.range T,
        sqLoss (r ((s + 1 : ℕ) : ℤ))
          (Optimization.hedgePred
            (fun u j ↦ sqLoss (r ((u + 1 : ℕ) : ℤ)) (expertPred (u + 1) j))
            α (fun u j ↦ expertPred (u + 1) j) s) :=
    Finset.sum_congr rfl fun s hs ↦ by rw [hpred_eq s hs]
  rw [hsum_lhs]
  simpa only [Fintype.card_fin] using hhedge

/-- **Lemma 2 (`Exp-Concavity of square loss`, `Appendix A`, `lem:exp_concavity`)**: for any
`y ∈ EuclideanSpace ℝ (Fin n)` and `C > 0`, the squared loss `x ↦ ‖y - x‖^2` restricted to
`{x | ‖y - x‖^2 ≤ C}` is `(2 * C)⁻¹`-exponentially concave (and hence `lam`-exponentially concave
for every `0 < lam ≤ (2 * C)⁻¹`). -/
theorem sqLoss_isExpConcaveOn {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) {C lam : ℝ}
    (hC : 0 < C) (hlam0 : 0 < lam) (hlamC : lam ≤ (2 * C)⁻¹) :
    Optimization.IsExpConcaveOn {x : EuclideanSpace ℝ (Fin n) | sqLoss y x ≤ C}
      (fun x ↦ sqLoss y x) lam := by
  have hbase := Optimization.isExpConcaveOn_norm_sq_sub y hC hlam0 hlamC
  have hset :
      {x : EuclideanSpace ℝ (Fin n) | sqLoss y x ≤ C} =
        {x : EuclideanSpace ℝ (Fin n) | ‖x - y‖ ^ 2 ≤ C} := by
    ext x
    simp only [Set.mem_ofPred_eq, sqLoss_def, norm_sub_rev]
  have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦ sqLoss y x) = fun x ↦ ‖x - y‖ ^ 2 := by
    funext x
    rw [sqLoss_def, norm_sub_rev]
  rw [hset, hfun]
  exact hbase

/-- Sharp exp-concavity of the ORL squared loss with learning rate
`0 < lam ≤ (4 * (D_r^2 + p * D^2 * D_r^2))⁻¹` on the bounded-loss sublevel set containing all
augmented ORL expert predictions (`Appendix A`, corrected for memory `p`). -/
theorem orl_sqLoss_isExpConcaveOn {n p : ℕ} (r_t : EuclideanSpace ℝ (Fin n))
    {D Dr lam : ℝ} (hDr : 0 < Dr) (hlam0 : 0 < lam)
    (hlam : lam ≤ (4 * (Dr ^ 2 + (p : ℝ) * D ^ 2 * Dr ^ 2))⁻¹) :
    Optimization.IsExpConcaveOn
      {x : EuclideanSpace ℝ (Fin n) | sqLoss r_t x ≤ 2 * (Dr ^ 2 + (p : ℝ) * D ^ 2 * Dr ^ 2)}
      (fun x ↦ sqLoss r_t x) lam := by
  set C : ℝ := 2 * (Dr ^ 2 + (p : ℝ) * D ^ 2 * Dr ^ 2)
  have hC : 0 < C := by
    have : 0 ≤ (p : ℝ) * D ^ 2 * Dr ^ 2 := by positivity
    dsimp [C]
    linarith [sq_pos_of_pos hDr]
  have hlamC : lam ≤ (2 * C)⁻¹ := by
    have h2C : 2 * C = 4 * (Dr ^ 2 + (p : ℝ) * D ^ 2 * Dr ^ 2) := by
      dsimp [C]
      ring
    rwa [h2C]
  exact sqLoss_isExpConcaveOn r_t hC hlam0 hlamC

/-- Meta-algorithm regret bound for ORL experts (`Appendix A`, Step 1 of `Theorem 1`): when
`0 < lam ≤ (4 * (D_r^2 + p * D^2 * D_r^2))⁻¹` and each expert's RLS iterates lie in `𝒮`, the
aggregate ORL prediction incurs at most `Real.log N / lam` extra cumulative loss over any single
expert `i`. -/
theorem orl_expert_meta_regret (n p N : ℕ) [NeZero N]
    (r : ℤ → EuclideanSpace ℝ (Fin n))
    (rOff : Fin N → ℤ → EuclideanSpace ℝ (Fin n))
    (Mhat : Fin N → ℕ → Matrix (Fin n) (Fin (n * p)) ℝ)
    {D Dr lam : ℝ} (hDr : 0 < Dr)
    (hlam0 : 0 < lam)
    (hlam : lam ≤ (4 * (Dr ^ 2 + (p : ℝ) * D ^ 2 * Dr ^ 2))⁻¹)
    (T : ℕ)
    (hres : ∀ i : Fin N, ∀ s : ℤ, -((p : ℤ) - 1) ≤ s → s ≤ (T : ℤ) → ‖r s - rOff i s‖ ≤ Dr)
    (hMhat : ∀ i : Fin N, ∀ t ∈ Finset.Icc 1 T, Mhat i t ∈ predictorConstraintSet n p D)
    (i : Fin N) :
    orlCumulativeLoss r (fun t j ↦ orlExpertPred n p r (rOff j) (Mhat j) t) lam T ≤
      cumulativeLoss (fun t ↦ r (t : ℤ)) (orlExpertPred n p r (rOff i) (Mhat i)) T +
        Real.log (N : ℝ) / lam := by
  let Dset : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun s ↦
    {x | sqLoss (r ((s + 1 : ℕ) : ℤ)) x ≤ 2 * (Dr ^ 2 + (p : ℝ) * D ^ 2 * Dr ^ 2)}
  have hmem0 : ∀ s < T, ∀ j : Fin N,
      orlExpertPred n p r (rOff j) (Mhat j) (s + 1) ∈ Dset s := by
    intro s hs j
    dsimp [Dset]
    have hreg :
        ‖residualRegressor n p r (rOff j) (((s + 1 : ℕ) : ℤ) - 1)‖ ^ 2 ≤ (p : ℝ) * Dr ^ 2 :=
      norm_sq_residualRegressor_le n p r (rOff j) hDr.le (((s + 1 : ℕ) : ℤ) - 1) fun lag ↦
        hres j _ (by omega) (by omega)
    exact sqLoss_orlExpertPred_le n p r (rOff j) (Mhat j) hDr.le (s + 1)
      (hMhat j (s + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      (hres j ((s + 1 : ℕ) : ℤ) (by omega) (by omega)) hreg
  have hexp0 : ∀ s < T,
      Optimization.IsExpConcaveOn (Dset s) (fun x ↦ sqLoss (r ((s + 1 : ℕ) : ℤ)) x) lam :=
    fun s _ ↦ orl_sqLoss_isExpConcaveOn (r ((s + 1 : ℕ) : ℤ)) hDr hlam0 hlam
  rw [orlCumulativeLoss_def, cumulativeLoss_eq_sum_range, cumulativeLoss_eq_sum_range]
  have hhedge := hedge_expConcave_regret_timeVarying
    (D := Dset)
    (f := fun s x ↦ sqLoss (r ((s + 1 : ℕ) : ℤ)) x)
    (expertPred := fun s j ↦ orlExpertPred n p r (rOff j) (Mhat j) (s + 1))
    hlam0 T hmem0 hexp0 i
  have hpred_eq : ∀ s ∈ Finset.range T,
      orlAggregatePred r (fun t j ↦ orlExpertPred n p r (rOff j) (Mhat j) t) lam (s + 1) =
        Optimization.hedgePred
          (fun u j ↦ sqLoss (r ((u + 1 : ℕ) : ℤ))
            (orlExpertPred n p r (rOff j) (Mhat j) (u + 1)))
          lam (fun u j ↦ orlExpertPred n p r (rOff j) (Mhat j) (u + 1)) s := by
    intro s _
    rw [orlAggregatePred_def]
    have hloss_eq :
        expertLossSeq r (fun t j ↦ orlExpertPred n p r (rOff j) (Mhat j) t) =
          fun u j ↦ sqLoss (r ((u + 1 : ℕ) : ℤ))
            (orlExpertPred n p r (rOff j) (Mhat j) (u + 1)) := by
      funext u j
      exact expertLossSeq_def r _ u j
    rw [hloss_eq, Nat.add_sub_cancel]
  have hsum_lhs :
      ∑ s ∈ Finset.range T,
        sqLoss (r ((s + 1 : ℕ) : ℤ))
          (orlAggregatePred r (fun t j ↦ orlExpertPred n p r (rOff j) (Mhat j) t) lam
            (s + 1)) =
      ∑ s ∈ Finset.range T,
        sqLoss (r ((s + 1 : ℕ) : ℤ))
          (Optimization.hedgePred
            (fun u j ↦ sqLoss (r ((u + 1 : ℕ) : ℤ))
              (orlExpertPred n p r (rOff j) (Mhat j) (u + 1)))
            lam (fun u j ↦ orlExpertPred n p r (rOff j) (Mhat j) (u + 1)) s) :=
    Finset.sum_congr rfl fun s hs ↦ by rw [hpred_eq s hs]
  rw [hsum_lhs]
  simpa only [Fintype.card_fin] using hhedge

/-! ### Dynamic Regret Guarantees for ORL (`Section 4`, Theorem 1) -/

/-- Tuned forgetting factor `γ_i = 1 - (1 / 2) * √(max{V_T, log^2 T / T} / (2 D T))`
(`Section 4`, `Equation (12)`). -/
noncomputable def tunedForgettingFactor (D VT : ℝ) (T : ℕ) : ℝ :=
  1 - (1 / 2) * Real.sqrt (max VT ((Real.log (T : ℝ)) ^ 2 / (T : ℝ)) / (2 * D * (T : ℝ)))

/-- Definitional unfolding of `tunedForgettingFactor`. -/
theorem tunedForgettingFactor_def (D VT : ℝ) (T : ℕ) :
    tunedForgettingFactor D VT T =
      1 - (1 / 2) *
        Real.sqrt (max VT ((Real.log (T : ℝ)) ^ 2 / (T : ℝ)) / (2 * D * (T : ℝ))) := by
  unfold tunedForgettingFactor
  rfl

/-- For `D > 0` and `T ≥ 3`, the tuned forgetting factor satisfies `γ < 1`. -/
theorem tunedForgettingFactor_lt_one {D VT : ℝ} (hD : 0 < D) {T : ℕ} (hT : 3 ≤ T) :
    tunedForgettingFactor D VT T < 1 := by
  rw [tunedForgettingFactor_def]
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hmax_pos : 0 < max VT ((Real.log (T : ℝ)) ^ 2 / (T : ℝ)) :=
    lt_of_lt_of_le (div_pos (sq_pos_of_pos hlog_pos) hTpos) (le_max_right _ _)
  have hrad_pos : 0 < max VT ((Real.log (T : ℝ)) ^ 2 / (T : ℝ)) / (2 * D * (T : ℝ)) :=
    div_pos hmax_pos (by positivity)
  have hsqrt_pos : 0 < Real.sqrt (max VT ((Real.log (T : ℝ)) ^ 2 / (T : ℝ)) / (2 * D * (T : ℝ))) :=
    Real.sqrt_pos.mpr hrad_pos
  linarith

/-- For `D > 0`, `T ≥ 3`, and `max{V_T, log^2 T / T} < 8 D T`, the tuned forgetting factor
satisfies `0 < γ`. -/
theorem tunedForgettingFactor_pos {D VT : ℝ} (hD : 0 < D) {T : ℕ} (hT : 3 ≤ T)
    (hVT : max VT ((Real.log (T : ℝ)) ^ 2 / (T : ℝ)) < 8 * D * (T : ℝ)) :
    0 < tunedForgettingFactor D VT T := by
  rw [tunedForgettingFactor_def]
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < 2 * D * (T : ℝ) := by positivity
  have hrad_lt : max VT ((Real.log (T : ℝ)) ^ 2 / (T : ℝ)) / (2 * D * (T : ℝ)) < 4 := by
    rw [div_lt_iff₀ hden_pos]
    linarith
  have hsqrt_lt :
      Real.sqrt (max VT ((Real.log (T : ℝ)) ^ 2 / (T : ℝ)) / (2 * D * (T : ℝ))) < 2 := by
    calc Real.sqrt (max VT ((Real.log (T : ℝ)) ^ 2 / (T : ℝ)) / (2 * D * (T : ℝ)))
        < Real.sqrt 4 := Real.sqrt_lt_sqrt (by positivity) hrad_lt
      _ = Real.sqrt (2 ^ 2) := by norm_num
      _ = 2 := Real.sqrt_sq (by norm_num)
  linarith

/-- **Theorem 1 (`Regret guarantees`, `Section 4`, finite-sample form)**: for `ε_i = 1`,
forgetting factor `0 < γ < 1`, learning rate `0 < λ ≤ (4 (D_r^2 + p D^2 D_r^2))⁻¹`, bounded
residuals `D_r > 0`, valid Algorithm 1 iterates `Mhat i` for each expert `i ∈ {1, ..., N}`, and
any expert `i` and admissible comparator `Mseq` with Frobenius path length `≤ V_T`, the aggregate
ORL prediction satisfies the explicit finite-sample regret bound. -/
theorem orl_dynamic_regret_theorem_explicit (n p N : ℕ) [NeZero N]
    (r : ℤ → EuclideanSpace ℝ (Fin n))
    (rOff : Fin N → ℤ → EuclideanSpace ℝ (Fin n))
    {γ D Dr VT lam : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hD : 0 ≤ D) (hDr : 0 < Dr)
    (hlam0 : 0 < lam)
    (hlam : lam ≤ (4 * (Dr ^ 2 + (p : ℝ) * D ^ 2 * Dr ^ 2))⁻¹)
    (T : ℕ)
    (hres : ∀ j : Fin N, ∀ s : ℤ, -((p : ℤ) - 1) ≤ s → s ≤ (T : ℤ) → ‖r s - rOff j s‖ ≤ Dr)
    {Mhat : Fin N → ℕ → Matrix (Fin n) (Fin (n * p)) ℝ}
    (hMhat : ∀ j : Fin N, IsRLSIterateSeq n p r (rOff j) γ 1 D (Mhat j))
    (i : Fin N)
    {Mseq : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ}
    (hMseq : IsAdmissibleComparator n p D VT T Mseq) :
    orlCumulativeLoss r (fun t j ↦ orlExpertPred n p r (rOff j) (Mhat j) t) lam T -
      comparatorCumulativeLoss n p r (rOff i) Mseq T ≤
        4 * γ * (n : ℝ) * D ^ 2 +
        4 * Real.sqrt n * D * (1 + (p : ℝ) * Dr ^ 2 / (1 - γ)) * VT +
        2 * (Dr ^ 2 + (p : ℝ) * D ^ 2 * Dr ^ 2) * ((n * p : ℕ) : ℝ) *
          (Real.log (1 + (p : ℝ) * Dr ^ 2 / (1 - γ)) + ((1 - γ) / γ) * (T : ℝ)) +
        Real.log (N : ℝ) / lam := by
  have hMhat_mem : ∀ j : Fin N, ∀ t ∈ Finset.Icc 1 T, Mhat j t ∈ predictorConstraintSet n p D := by
    intro j t ht
    rw [Finset.mem_Icc] at ht
    have hseq := hMhat j
    rw [isRLSIterateSeq_iff] at hseq
    rcases t with _ | s
    · omega
    · rcases s with _ | s'
      · exact hseq.1
      · have hp := hseq.2 (s' + 1) (by omega)
        rw [isWeightedFrobeniusProj_iff] at hp
        exact hp.1
  have hmeta := orl_expert_meta_regret n p N r rOff Mhat hDr hlam0 hlam T hres hMhat_mem i
  have hrls := rls_dynamic_regret_bound n p r (rOff i) zero_lt_one hγ0 hγ1 hD hDr T
    (hres i) (hMhat i) hMseq
  simp only [mul_one, one_mul] at hrls
  linarith

private lemma sqrt_T_mul_max_eq {VT : ℝ} {T : ℕ} (hT : 3 ≤ T) :
    Real.sqrt ((T : ℝ) * max VT ((Real.log (T : ℝ)) ^ 2 / (T : ℝ))) =
      max (Real.sqrt ((T : ℝ) * VT)) (Real.log (T : ℝ)) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_nonneg : 0 ≤ Real.log (T : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))
  have hmul_max :
      (T : ℝ) * max VT ((Real.log (T : ℝ)) ^ 2 / (T : ℝ)) =
        max ((T : ℝ) * VT) ((Real.log (T : ℝ)) ^ 2) := by
    rw [mul_max_of_nonneg _ _ hTpos.le]
    congr 1
    field_simp [hTpos.ne']
  rw [hmul_max]
  rcases le_total ((T : ℝ) * VT) ((Real.log (T : ℝ)) ^ 2) with hle | hge
  · rw [max_eq_right hle, Real.sqrt_sq hlog_nonneg,
      max_eq_right ((Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq hlog_nonneg))]
  · rw [max_eq_left hge,
      max_eq_left ((Real.sqrt_sq hlog_nonneg).symm.trans_le (Real.sqrt_le_sqrt hge))]

/-- **Theorem 1 (`Regret guarantees`, `Section 4`, tuned forgetting factor `Equation (12)`)**:
with `ε_i = 1`, `0 < λ ≤ (4 (D_r^2 + p D^2 D_r^2))⁻¹`, `D > 0`, `T ≥ 3`, and the tuned forgetting
factor `γ = 1 - (1 / 2) * √(max{V_T, log^2 T / T} / (2 D T))`, ORL achieves the dynamic regret
bound `max{O(log T), O(√(T V_T))} + O(log N)`. -/
theorem orl_dynamic_regret_theorem_tuned (n p N : ℕ) [NeZero N]
    (r : ℤ → EuclideanSpace ℝ (Fin n))
    (rOff : Fin N → ℤ → EuclideanSpace ℝ (Fin n))
    {D Dr VT lam : ℝ} (hD : 0 < D) (hDr : 0 < Dr)
    (hVT0 : 0 ≤ VT)
    (hlam0 : 0 < lam)
    (hlam : lam ≤ (4 * (Dr ^ 2 + (p : ℝ) * D ^ 2 * Dr ^ 2))⁻¹)
    {T : ℕ} (hT : 3 ≤ T)
    (hVT_lt : max VT ((Real.log (T : ℝ)) ^ 2 / (T : ℝ)) < 8 * D * (T : ℝ))
    (hres : ∀ j : Fin N, ∀ s : ℤ, -((p : ℤ) - 1) ≤ s → s ≤ (T : ℤ) → ‖r s - rOff j s‖ ≤ Dr)
    {Mhat : Fin N → ℕ → Matrix (Fin n) (Fin (n * p)) ℝ}
    (hMhat : ∀ j : Fin N,
      IsRLSIterateSeq n p r (rOff j) (tunedForgettingFactor D VT T) 1 D (Mhat j))
    (i : Fin N)
    {Mseq : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ}
    (hMseq : IsAdmissibleComparator n p D VT T Mseq) :
    let γ := tunedForgettingFactor D VT T
    let R := max (Real.log (T : ℝ)) (Real.sqrt ((T : ℝ) * VT))
    orlCumulativeLoss r (fun t j ↦ orlExpertPred n p r (rOff j) (Mhat j) t) lam T -
      comparatorCumulativeLoss n p r (rOff i) Mseq T ≤
        4 * γ * (n : ℝ) * D ^ 2 +
        4 * Real.sqrt n * D * VT +
        8 * Real.sqrt (2 * D) * Real.sqrt n * D * (p : ℝ) * Dr ^ 2 * R +
        2 * (Dr ^ 2 + (p : ℝ) * D ^ 2 * Dr ^ 2) * ((n * p : ℕ) : ℝ) *
          (Real.log (1 + (p : ℝ) * Dr ^ 2 / (1 - γ)) +
            (1 / (2 * γ * Real.sqrt (2 * D))) * R) +
        Real.log (N : ℝ) / lam := by
  intro γ R
  have hγ0 : 0 < γ := tunedForgettingFactor_pos hD hT hVT_lt
  have hγ1 : γ < 1 := tunedForgettingFactor_lt_one hD hT
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  set M : ℝ := max VT ((Real.log (T : ℝ)) ^ 2 / (T : ℝ))
  have hM_pos : 0 < M := lt_of_lt_of_le (div_pos (sq_pos_of_pos hlog_pos) hTpos) (le_max_right _ _)
  have h1γ_eq : 1 - γ = (1 / 2) * Real.sqrt (M / (2 * D * (T : ℝ))) := by
    dsimp [γ, M]
    rw [tunedForgettingFactor_def]
    ring
  have hR_eq : Real.sqrt ((T : ℝ) * M) = R := by
    dsimp [M, R]
    rw [sqrt_T_mul_max_eq hT, max_comm]
  have hT_term :
      ((1 - γ) / γ) * (T : ℝ) = (1 / (2 * γ * Real.sqrt (2 * D))) * R := by
    rw [h1γ_eq, ← hR_eq]
    have hsqrt_split :
        Real.sqrt (M / (2 * D * (T : ℝ))) * (T : ℝ) =
          Real.sqrt ((T : ℝ) * M) / Real.sqrt (2 * D) := by
      have h2D : 0 < 2 * D := by positivity
      rw [Real.sqrt_div hM_pos.le, Real.sqrt_mul h2D.le, Real.sqrt_mul hTpos.le]
      have hsqT : Real.sqrt (T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hTpos.le
      have hsqT_ne : Real.sqrt (T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hTpos).ne'
      have h2D_ne : Real.sqrt (2 * D) ≠ 0 := (Real.sqrt_pos.mpr h2D).ne'
      calc (Real.sqrt M / (Real.sqrt (2 * D) * Real.sqrt (T : ℝ))) * (T : ℝ)
          = (Real.sqrt M / (Real.sqrt (2 * D) * Real.sqrt (T : ℝ))) * (Real.sqrt (T : ℝ) ^ 2) := by
              rw [hsqT]
        _ = (Real.sqrt (T : ℝ) * Real.sqrt M) / Real.sqrt (2 * D) := by
              field_simp [hsqT_ne, h2D_ne]
    calc (((1 / 2) * Real.sqrt (M / (2 * D * (T : ℝ)))) / γ) * (T : ℝ)
        = (1 / (2 * γ)) * (Real.sqrt (M / (2 * D * (T : ℝ))) * (T : ℝ)) := by ring
      _ = (1 / (2 * γ)) * (Real.sqrt ((T : ℝ) * M) / Real.sqrt (2 * D)) := by rw [hsqrt_split]
      _ = (1 / (2 * γ * Real.sqrt (2 * D))) * Real.sqrt ((T : ℝ) * M) := by ring
  have hVT_div : VT / (1 - γ) ≤ 2 * Real.sqrt (2 * D) * R := by
    have hVT_le_M : VT ≤ M := le_max_left _ _
    have hVT_sqrt : VT ≤ Real.sqrt VT * Real.sqrt M := by
      calc VT = Real.sqrt VT * Real.sqrt VT := (Real.mul_self_sqrt hVT0).symm
        _ ≤ Real.sqrt VT * Real.sqrt M :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hVT_le_M) (Real.sqrt_nonneg VT)
    have h2D : 0 < 2 * D := by positivity
    have hden_pos : 0 < (1 / 2) * Real.sqrt (M / (2 * D * (T : ℝ))) := by
      rw [← h1γ_eq]; exact h1γ
    have hquot :
        (Real.sqrt VT * Real.sqrt M) / ((1 / 2) * Real.sqrt (M / (2 * D * (T : ℝ)))) =
          2 * Real.sqrt (2 * D) * Real.sqrt ((T : ℝ) * VT) := by
      rw [Real.sqrt_div hM_pos.le, Real.sqrt_mul h2D.le, Real.sqrt_mul hTpos.le]
      have hM_ne : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM_pos).ne'
      field_simp [hM_ne]
    have hR_ge : Real.sqrt ((T : ℝ) * VT) ≤ R := le_max_right _ _
    calc VT / (1 - γ)
        = VT / ((1 / 2) * Real.sqrt (M / (2 * D * (T : ℝ)))) := by rw [h1γ_eq]
      _ ≤ (Real.sqrt VT * Real.sqrt M) / ((1 / 2) * Real.sqrt (M / (2 * D * (T : ℝ)))) :=
          div_le_div_of_nonneg_right hVT_sqrt hden_pos.le
      _ = 2 * Real.sqrt (2 * D) * Real.sqrt ((T : ℝ) * VT) := hquot
      _ ≤ 2 * Real.sqrt (2 * D) * R := by
          have : 0 ≤ 2 * Real.sqrt (2 * D) := by positivity
          exact mul_le_mul_of_nonneg_left hR_ge this
  have hexp := orl_dynamic_regret_theorem_explicit n p N r rOff hγ0 hγ1 hD.le hDr hlam0 hlam
    T hres hMhat i hMseq
  have hVT_expand :
      4 * Real.sqrt n * D * (1 + (p : ℝ) * Dr ^ 2 / (1 - γ)) * VT ≤
        4 * Real.sqrt n * D * VT +
        8 * Real.sqrt (2 * D) * Real.sqrt n * D * (p : ℝ) * Dr ^ 2 * R := by
    have hcoeff : 0 ≤ 4 * Real.sqrt n * D * ((p : ℝ) * Dr ^ 2) := by positivity
    have hmul :
        4 * Real.sqrt n * D * ((p : ℝ) * Dr ^ 2) * (VT / (1 - γ)) ≤
          4 * Real.sqrt n * D * ((p : ℝ) * Dr ^ 2) * (2 * Real.sqrt (2 * D) * R) :=
      mul_le_mul_of_nonneg_left hVT_div hcoeff
    calc 4 * Real.sqrt n * D * (1 + (p : ℝ) * Dr ^ 2 / (1 - γ)) * VT
        = 4 * Real.sqrt n * D * VT +
            4 * Real.sqrt n * D * ((p : ℝ) * Dr ^ 2) * (VT / (1 - γ)) := by ring
      _ ≤ 4 * Real.sqrt n * D * VT +
            4 * Real.sqrt n * D * ((p : ℝ) * Dr ^ 2) * (2 * Real.sqrt (2 * D) * R) := by
          linarith
      _ = 4 * Real.sqrt n * D * VT +
            8 * Real.sqrt (2 * D) * Real.sqrt n * D * (p : ℝ) * Dr ^ 2 * R := by ring
  rw [hT_term] at hexp
  linarith

/-! ### Static Benchmark Sanity Checks (`Section 4`) and ADE (`Section 5.3`) -/

/-- Any constant comparator sequence `t ↦ M₀` with `M₀ ∈ 𝒮` has zero path length (`V_T = 0`) and is
admissible for `V_T = 0`. -/
theorem isAdmissibleComparator_const {n p : ℕ} {D : ℝ} (T : ℕ)
    {M₀ : Matrix (Fin n) (Fin (n * p)) ℝ} (hM₀ : M₀ ∈ predictorConstraintSet n p D) :
    IsAdmissibleComparator n p D 0 T (fun _ ↦ M₀) := by
  rw [isAdmissibleComparator_iff]
  refine ⟨fun _ _ ↦ hM₀, ?_⟩
  rw [pathLength_def]
  have hzero : ∀ t ∈ Finset.Icc 1 (T - 1), frobeniusNorm (M₀ - M₀) = 0 := by
    intro t _
    rw [sub_self, frobeniusNorm_def, Matrix.colWeightedFrobeniusNorm_zero]
  rw [Finset.sum_eq_zero hzero]

/-- **Static regret guarantee (`Section 4`, `V_T = 0`)**: against any time-invariant predictor
`M₀ ∈ 𝒮`, tuning `γ = tunedForgettingFactor D 0 T` yields `ℛ_T(0) ≤ O(log T) + O(log N)`. -/
theorem orl_static_regret_bound (n p N : ℕ) [NeZero N]
    (r : ℤ → EuclideanSpace ℝ (Fin n))
    (rOff : Fin N → ℤ → EuclideanSpace ℝ (Fin n))
    {D Dr lam : ℝ} (hD : 0 < D) (hDr : 0 < Dr)
    (hlam0 : 0 < lam)
    (hlam : lam ≤ (4 * (Dr ^ 2 + (p : ℝ) * D ^ 2 * Dr ^ 2))⁻¹)
    {T : ℕ} (hT : 3 ≤ T)
    (hVT_lt : max 0 ((Real.log (T : ℝ)) ^ 2 / (T : ℝ)) < 8 * D * (T : ℝ))
    (hres : ∀ j : Fin N, ∀ s : ℤ, -((p : ℤ) - 1) ≤ s → s ≤ (T : ℤ) → ‖r s - rOff j s‖ ≤ Dr)
    {Mhat : Fin N → ℕ → Matrix (Fin n) (Fin (n * p)) ℝ}
    (hMhat : ∀ j : Fin N, IsRLSIterateSeq n p r (rOff j) (tunedForgettingFactor D 0 T) 1 D (Mhat j))
    (i : Fin N)
    {M₀ : Matrix (Fin n) (Fin (n * p)) ℝ}
    (hM₀ : M₀ ∈ predictorConstraintSet n p D) :
    let γ := tunedForgettingFactor D 0 T
    orlCumulativeLoss r (fun t j ↦ orlExpertPred n p r (rOff j) (Mhat j) t) lam T -
      comparatorCumulativeLoss n p r (rOff i) (fun _ ↦ M₀) T ≤
        4 * γ * (n : ℝ) * D ^ 2 +
        8 * Real.sqrt (2 * D) * Real.sqrt n * D * (p : ℝ) * Dr ^ 2 * Real.log (T : ℝ) +
        2 * (Dr ^ 2 + (p : ℝ) * D ^ 2 * Dr ^ 2) * ((n * p : ℕ) : ℝ) *
          (Real.log (1 + (p : ℝ) * Dr ^ 2 / (1 - γ)) +
            (1 / (2 * γ * Real.sqrt (2 * D))) * Real.log (T : ℝ)) +
        Real.log (N : ℝ) / lam := by
  intro γ
  have hlog_nonneg : 0 ≤ Real.log (T : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))
  have hR : max (Real.log (T : ℝ)) (Real.sqrt ((T : ℝ) * 0)) = Real.log (T : ℝ) := by
    simp [hlog_nonneg]
  have h := orl_dynamic_regret_theorem_tuned n p N r rOff hD hDr le_rfl hlam0 hlam hT
    hVT_lt hres hMhat i (isAdmissibleComparator_const T hM₀)
  dsimp only at h
  rw [hR] at h
  linarith

/-- Static baseline matrix `M = 0` (`Section 4`, trusting offline predictions directly). -/
def zeroPredictorMatrix (n p : ℕ) : Matrix (Fin n) (Fin (n * p)) ℝ :=
  0

/-- With `M = 0`, the comparator prediction equals the raw offline prediction `r̂^{off}_{t,i}`. -/
theorem comparatorPred_zeroPredictorMatrix (n p : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (t : ℕ) :
    comparatorPred n p r rOff_i (fun _ ↦ zeroPredictorMatrix n p) t = rOff_i (t : ℤ) := by
  rw [comparatorPred_def]
  unfold zeroPredictorMatrix
  simp

/-- Static baseline matrix `M = [I_n  0  ⋯  0]` (`Section 4`, predicting constant residual error
`ê_{t+1,i} = e_{t,i}`). In our `stackPast` ordering where lag index `p - 1` holds `e_t`, this
selects the `p - 1` block via the identity matrix. -/
def lastResidualMatrix (n p : ℕ) : Matrix (Fin n) (Fin (n * p)) ℝ :=
  fun a idx ↦
    let q := finProdFinEquiv.symm idx
    if q.2.1 = p - 1 ∧ a = q.1 then 1 else 0

/-- `lastResidualMatrix n p` has spectral norm at most `1`. -/
theorem spectralNorm_lastResidualMatrix_le_one (n p : ℕ) :
    spectralNorm (lastResidualMatrix n p) ≤ 1 := by
  rw [spectralNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, LinearMap.coe_toContinuousLinearMap', ← matMulVecEuc_eq_toEuclideanLin]
  have hnonneg : 0 ≤ ‖x‖ := norm_nonneg x
  have hsq : ‖matMulVecEuc (lastResidualMatrix n p) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    by_cases hp : p = 0
    · subst hp
      simp
    · have hrow : ∀ a : Fin n,
          ‖(matMulVecEuc (lastResidualMatrix n p) x) a‖ ^ 2 ≤
            (x.ofLp (finProdFinEquiv (a, (⟨p - 1, by omega⟩ : Fin p)))) ^ 2 := by
        intro a
        have hval :
            (matMulVecEuc (lastResidualMatrix n p) x) a =
              x.ofLp (finProdFinEquiv (a, (⟨p - 1, by omega⟩ : Fin p))) := by
          rw [matMulVecEuc_apply, Matrix.mulVec, dotProduct]
          unfold lastResidualMatrix
          have hidx : ∀ idx : Fin (n * p),
              (let q := finProdFinEquiv.symm idx
               if q.2.1 = p - 1 ∧ a = q.1 then (1 : ℝ) else 0) * x.ofLp idx =
              (if (finProdFinEquiv.symm idx).2.1 = p - 1 ∧
                  a = (finProdFinEquiv.symm idx).1 then (1 : ℝ) else 0) *
                x.ofLp (finProdFinEquiv (finProdFinEquiv.symm idx)) := by
            intro idx
            rw [finProdFinEquiv.apply_symm_apply]
          simp_rw [hidx]
          rw [Equiv.sum_comp finProdFinEquiv.symm
            (fun q : Fin n × Fin p ↦
              (if q.2.1 = p - 1 ∧ a = q.1 then (1 : ℝ) else 0) *
                x.ofLp (finProdFinEquiv q))]
          rw [Fintype.sum_prod_type]
          have hinner : ∀ u : Fin n,
              ∑ y : Fin p,
                (if y.1 = p - 1 ∧ a = u then (1 : ℝ) else 0) *
                  x.ofLp (finProdFinEquiv (u, y)) =
              if a = u then
                x.ofLp (finProdFinEquiv (a, (⟨p - 1, by omega⟩ : Fin p)))
              else 0 := by
            intro u
            by_cases hau : a = u
            · subst hau
              rw [Finset.sum_eq_single (⟨p - 1, by omega⟩ : Fin p)]
              · simp
              · intro y _ hy
                have hy1 : y.1 ≠ p - 1 := fun h ↦ hy (Fin.ext h)
                simp [hy1]
              · intro hmem
                exact False.elim (hmem (Finset.mem_univ _))
            · simp [hau]
          simp_rw [hinner]
          simp
        rw [hval, Real.norm_eq_abs, sq_abs]
      calc ∑ a : Fin n, ‖(matMulVecEuc (lastResidualMatrix n p) x) a‖ ^ 2
          ≤ ∑ a : Fin n,
              (x.ofLp (finProdFinEquiv (a, (⟨p - 1, by omega⟩ : Fin p)))) ^ 2 :=
            Finset.sum_le_sum fun a _ ↦ hrow a
        _ ≤ ∑ q : Fin n × Fin p, (x.ofLp (finProdFinEquiv q)) ^ 2 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_le_sum fun a _ ↦ ?_
            exact Finset.single_le_sum
              (f := fun j : Fin p ↦ (x.ofLp (finProdFinEquiv (a, j))) ^ 2)
              (fun j _ ↦ sq_nonneg _) (Finset.mem_univ (⟨p - 1, by omega⟩ : Fin p))
        _ = ∑ idx : Fin (n * p), ‖x idx‖ ^ 2 := by
            rw [Equiv.sum_comp finProdFinEquiv (fun idx ↦ (x.ofLp idx) ^ 2)]
            refine Finset.sum_congr rfl fun idx _ ↦ ?_
            simp [Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (matMulVecEuc (lastResidualMatrix n p) x)]

/-- For `1 ≤ p`, `lastResidualMatrix n p` acts on `z_{t,i}` as `e_{t,i}`, so the comparator
prediction is `e_{t-1,i} + r̂^{off}_{t,i}` (`Section 4`). -/
theorem matMulVecEuc_lastResidualMatrix_eq (n p : ℕ) (hp : 1 ≤ p)
    (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n)) (t : ℤ) :
    matMulVecEuc (lastResidualMatrix n p) (residualRegressor n p r rOff_i t) =
      residualError r rOff_i t := by
  ext a
  rw [matMulVecEuc_apply, Matrix.mulVec, dotProduct]
  unfold lastResidualMatrix
  have hidx : ∀ idx : Fin (n * p),
      (let q := finProdFinEquiv.symm idx
       if q.2.1 = p - 1 ∧ a = q.1 then (1 : ℝ) else 0) *
        (residualRegressor n p r rOff_i t).ofLp idx =
      (if (finProdFinEquiv.symm idx).2.1 = p - 1 ∧
          a = (finProdFinEquiv.symm idx).1 then (1 : ℝ) else 0) *
        (residualRegressor n p r rOff_i t).ofLp
          (finProdFinEquiv (finProdFinEquiv.symm idx)) := by
    intro idx
    rw [finProdFinEquiv.apply_symm_apply]
  simp_rw [hidx]
  rw [Equiv.sum_comp finProdFinEquiv.symm
    (fun q : Fin n × Fin p ↦
      (if q.2.1 = p - 1 ∧ a = q.1 then (1 : ℝ) else 0) *
        (residualRegressor n p r rOff_i t).ofLp (finProdFinEquiv q))]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ x : Fin n,
      ∑ y : Fin p,
        (if y.1 = p - 1 ∧ a = x then (1 : ℝ) else 0) *
          (residualRegressor n p r rOff_i t).ofLp (finProdFinEquiv (x, y)) =
      if a = x then (residualError r rOff_i t).ofLp a else 0 := by
    intro x
    by_cases hax : a = x
    · subst hax
      rw [Finset.sum_eq_single (⟨p - 1, by omega⟩ : Fin p)]
      · simp only [↓reduceIte]
        rw [residualRegressor_def, stackPast_def]
        simp
      · intro y _ hy
        have hy1 : y.1 ≠ p - 1 := fun h ↦ hy (Fin.ext h)
        simp [hy1]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    · simp [hax]
  simp_rw [hinner]
  simp

/-- Average Displacement Error (`Section 5.3`, `ADE_i = (1 / T) ∑_{t=1}^T ℓ_t(r̂_{t,i})`) is bounded
by the comparator's ADE plus `(1 / T)` times the cumulative regret bound. -/
theorem orl_ade_bound {n : ℕ} (r rHat z : ℕ → EuclideanSpace ℝ (Fin n)) (T : ℕ) {B : ℝ}
    (hreg : cumulativeLoss r rHat T - cumulativeLoss r z T ≤ B) :
    averageDisplacementError r rHat T ≤
      averageDisplacementError r z T + (1 / (T : ℝ)) * B := by
  rw [averageDisplacementError_def, averageDisplacementError_def]
  have hT : 0 ≤ (1 / (T : ℝ)) := by positivity
  calc (1 / (T : ℝ)) * cumulativeLoss r rHat T
      ≤ (1 / (T : ℝ)) * (cumulativeLoss r z T + B) :=
        mul_le_mul_of_nonneg_left (by linarith) hT
    _ = (1 / (T : ℝ)) * cumulativeLoss r z T + (1 / (T : ℝ)) * B := by ring

/-! ### Compiling Counterexample to Omitted Memory Factor `p` in `Equation (12)` -/

/-- **Erratum counterexample (`Section 4`, `Equation (12)`, and `Appendix A`)**:
for `n = 1`, `p = 16`, `D = 1`, `D_r = 1`, there exist a target trajectory `r`, offline expert
`rOff_i` satisfying `∀ t : ℤ, ‖r t - rOff_i t‖ ≤ 1`, and a matrix `M ∈ 𝒮` (`spectralNorm M ≤ 1`)
such that:
1. `‖M z_{0,i}‖ = 4 > 1 = D * D_r` (refuting `‖ê_{t,i}‖ ≤ D D_r`),
2. `ℓ_1(M z_{0,i} + r̂^{off}_{1,i}) = 9 > 4 = 2 D_r^2 + 2 D^2 D_r^2`, and
3. the paper's learning rate `λ = (4 (D_r^2 + D^2 D_r^2))⁻¹ = 1/8` violates exponential concavity
   of `x ↦ ℓ_1(x)` on `{x | ‖x‖ ≤ 4}` (feasible augmented predictions when `r̂^{off}_1 = 0`). -/
theorem erratum_omitted_memory_factor_counterexample :
    ∃ (r rOff_i : ℤ → EuclideanSpace ℝ (Fin 1)) (M : Matrix (Fin 1) (Fin (1 * 16)) ℝ),
      (∀ t : ℤ, ‖r t - rOff_i t‖ ≤ 1) ∧
      M ∈ predictorConstraintSet 1 16 1 ∧
      ‖matMulVecEuc M (residualRegressor 1 16 r rOff_i 0)‖ = 4 ∧
      sqLoss (r 1) (matMulVecEuc M (residualRegressor 1 16 r rOff_i 0) + rOff_i 1) = 9 ∧
      ¬ Optimization.IsExpConcaveOn {x : EuclideanSpace ℝ (Fin 1) | ‖x‖ ≤ 4}
          (fun x ↦ sqLoss (r 1) x) ((4 * ((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2))⁻¹) := by
  let r : ℤ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let rOff_i : ℤ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let M : Matrix (Fin 1) (Fin (1 * 16)) ℝ := fun _ _ ↦ (1 / 4 : ℝ)
  refine ⟨r, rOff_i, M, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [EuclideanSpace.norm_eq]
    simp [r, rOff_i]
  · rw [mem_predictorConstraintSet_iff, spectralNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul (a := ‖x‖), LinearMap.coe_toContinuousLinearMap']
    rw [← matMulVecEuc_eq_toEuclideanLin]
    have hnonneg : 0 ≤ ‖x‖ := norm_nonneg x
    have hsq : ‖matMulVecEuc M x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        matMulVecEuc_apply, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
      have hcs :
          (∑ j : Fin (1 * 16), (1 / 4 : ℝ) * x.ofLp j) ^ 2 ≤
            (∑ _j : Fin (1 * 16), (1 / 4 : ℝ) ^ 2) * ∑ j : Fin (1 * 16), x.ofLp j ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 / 4 : ℝ)) (fun j ↦ x.ofLp j)
      have hconst : ∑ _j : Fin (1 * 16), (1 / 4 : ℝ) ^ 2 = (1 : ℝ) := by
        simp [Finset.sum_const]
        norm_num
      dsimp [M]
      linarith
    nlinarith [norm_nonneg (matMulVecEuc M x)]
  · have hval :
        matMulVecEuc M (residualRegressor 1 16 r rOff_i 0) =
          WithLp.toLp 2 (fun _ : Fin 1 ↦ (4 : ℝ)) := by
      ext i
      fin_cases i
      rw [matMulVecEuc_apply, Matrix.mulVec, dotProduct, residualRegressor_def, stackPast_def]
      simp [M, r, rOff_i, residualError_def, Finset.sum_const]
      norm_num
    have hsq : ‖matMulVecEuc M (residualRegressor 1 16 r rOff_i 0)‖ ^ 2 = 16 := by
      rw [hval, EuclideanSpace.norm_sq_eq]
      simp
      norm_num
    nlinarith [norm_nonneg (matMulVecEuc M (residualRegressor 1 16 r rOff_i 0)),
      sq_nonneg (‖matMulVecEuc M (residualRegressor 1 16 r rOff_i 0)‖ - 4)]
  · have hval :
        matMulVecEuc M (residualRegressor 1 16 r rOff_i 0) =
          WithLp.toLp 2 (fun _ : Fin 1 ↦ (4 : ℝ)) := by
      ext i
      fin_cases i
      rw [matMulVecEuc_apply, Matrix.mulVec, dotProduct, residualRegressor_def, stackPast_def]
      simp [M, r, rOff_i, residualError_def, Finset.sum_const]
      norm_num
    rw [hval, sqLoss_def, EuclideanSpace.norm_sq_eq]
    simp [r, rOff_i]
    norm_num
  · intro hconc_all
    have hconc := hconc_all.concaveOn_exp
    let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-4 : ℝ))
    let x₂ : EuclideanSpace ℝ (Fin 1) := 0
    have hx₁ : x₁ ∈ {x : EuclideanSpace ℝ (Fin 1) | ‖x‖ ≤ 4} := by
      rw [Set.mem_ofPred_eq, EuclideanSpace.norm_eq]
      simp [x₁]
    have hx₂ : x₂ ∈ {x : EuclideanSpace ℝ (Fin 1) | ‖x‖ ≤ 4} := by
      rw [Set.mem_ofPred_eq]
      simp [x₂]
    have hmid := hconc.2 hx₁ hx₂
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    dsimp only at hmid
    have hloss1 : sqLoss (r 1) x₁ = 25 := by
      rw [sqLoss_def, EuclideanSpace.norm_sq_eq]
      simp [r, x₁]
      norm_num
    have hloss2 : sqLoss (r 1) x₂ = 1 := by
      rw [sqLoss_def, EuclideanSpace.norm_sq_eq]
      simp [r, x₂]
    have hloss_mid : sqLoss (r 1) ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) = 9 := by
      rw [sqLoss_def, EuclideanSpace.norm_sq_eq]
      simp [r, x₁, x₂]
      norm_num
    have hlam_val : ((4 * ((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2))⁻¹) = (1 / 8 : ℝ) := by
      norm_num
    rw [hlam_val, hloss1, hloss2, hloss_mid] at hmid
    simp only [smul_eq_mul] at hmid
    have hexp_neg1 : (7 / 8 : ℝ) < Real.exp (-(1 / 8 : ℝ)) := by
      have h1 := Real.add_one_lt_exp (show (-(1 / 8 : ℝ)) ≠ 0 by norm_num)
      linarith
    have hexp_neg25 : (0 : ℝ) < Real.exp (-(1 / 8 : ℝ) * 25) := Real.exp_pos _
    have hexp_9_16 : (25 / 16 : ℝ) < Real.exp (9 / 16 : ℝ) := by
      have h1 := Real.add_one_lt_exp (show (9 / 16 : ℝ) ≠ 0 by norm_num)
      linarith
    have hexp_9_8 : (625 / 256 : ℝ) < Real.exp (9 / 8 : ℝ) := by
      have heq : (9 / 8 : ℝ) = (9 / 16 : ℝ) + (9 / 16 : ℝ) := by ring
      rw [heq, Real.exp_add]
      nlinarith
    have hexp_neg9_8 : Real.exp (-(1 / 8 : ℝ) * 9) < (256 / 625 : ℝ) := by
      have heq : -(1 / 8 : ℝ) * 9 = -(9 / 8 : ℝ) := by ring
      rw [heq, Real.exp_neg]
      calc (Real.exp (9 / 8 : ℝ))⁻¹ < (625 / 256 : ℝ)⁻¹ :=
            inv_strictAnti₀ (by norm_num) hexp_9_8
        _ = 256 / 625 := by norm_num
    linarith

end Papers.arxiv_2409_04069

end
