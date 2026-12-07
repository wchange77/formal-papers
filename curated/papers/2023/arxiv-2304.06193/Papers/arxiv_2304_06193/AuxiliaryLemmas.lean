module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas H. Barbara, Ruigang Wang, Ian R.
   Manchester, "Learning Over Contracting and Lipschitz Closed-Loops for Partially-Observed
   Nonlinear Systems (Extended Version)", arXiv:2304.06193 (v1),
   https://arxiv.org/abs/2304.06193. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06193.Defs

/-!
# Auxiliary Contraction Lemmas (`arXiv:2304.06193v1`, Appendix: `proof.tex`)

This module formalizes the first two auxiliary discrete-time contraction lemmas proved in the
Appendix (`proof.tex`) of `arXiv:2304.06193v1`:
* **Lemma 3 (`lem:contracting-uniform`)**: Any two state trajectories of a contracting system
  under the same input sequence exponentially converge to each other with uniform rate
  `√α ∈ [0, 1)` and overshoot `β = √(c₂ / c₁)` (`lyapunov_decay_pow`,
  `lem_contracting_uniform_explicit`, `lem_contracting_uniform`,
  `IsContracting.isContractingWithTransients`).
* **Lemma 4 (`lem:bounded-states`)**: For a contracting system with Lipschitz state transition map
  `f`, bounded input sequences produce bounded state trajectories for all `t ∈ ℕ` (including the
  autonomous decomposition `x_{t+1} = f̃(x_t) + d(x_t, t)`, the unique equilibrium `x⋆` of `f̃`,
  the multi-step Lipschitz deviation bound `norm_stateTraj_sub_le_of_lipschitz`, and the uniform
  state bound `lem_bounded_states_uniform`).
-/

public section

namespace Papers.arxiv_2304_06193

open scoped NNReal

/-! ## Lemma 3 (`lem:contracting-uniform`): Uniform Exponential Convergence -/

/-- By induction on `t`, a contraction Lyapunov function `V` satisfying `V(x¹_{t+1}, x²_{t+1}) ≤
α V(x¹_t, x²_t)` decays exponentially as `V(x¹_t, x²_t) ≤ α^t V(x¹_0, x²_0)`. -/
theorem lyapunov_decay_pow {n m p : ℕ} (T : System n m p)
    {V : Euc n × Euc n → ℝ} {α : ℝ} (hα₀ : 0 ≤ α)
    (hstep : ∀ (u : Signal m) (x₀₁ x₀₂ : Euc n) (t : ℕ),
      V (T.stateTraj x₀₁ u (t + 1), T.stateTraj x₀₂ u (t + 1)) ≤
        α * V (T.stateTraj x₀₁ u t, T.stateTraj x₀₂ u t))
    (u : Signal m) (x₀₁ x₀₂ : Euc n) (t : ℕ) :
    V (T.stateTraj x₀₁ u t, T.stateTraj x₀₂ u t) ≤ α ^ t * V (x₀₁, x₀₂) := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc V (T.stateTraj x₀₁ u (t + 1), T.stateTraj x₀₂ u (t + 1))
        ≤ α * V (T.stateTraj x₀₁ u t, T.stateTraj x₀₂ u t) := hstep u x₀₁ x₀₂ t
      _ ≤ α * (α ^ t * V (x₀₁, x₀₂)) := mul_le_mul_of_nonneg_left ih hα₀
      _ = α ^ (t + 1) * V (x₀₁, x₀₂) := by rw [pow_succ']; ring

/-- **Lemma 3 (`lem:contracting-uniform`, explicit constants)**:
Given contraction bounds `c₁ |x¹ - x²|^2 ≤ V(x¹, x²) ≤ c₂ |x¹ - x²|^2` and contraction rate
`α ∈ [0, 1)`, any two state trajectories under the same input `u ∈ ℓ_{2e}^m` satisfy
`|x¹_t - x²_t| ≤ √(c₂ / c₁) · (√α)^t · |x¹_0 - x²_0|` for all `t ∈ ℕ`. -/
theorem lem_contracting_uniform_explicit {n m p : ℕ} (T : System n m p)
    {V : Euc n × Euc n → ℝ} {c₁ c₂ α : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hα₀ : 0 ≤ α)
    (htraj : ∀ (u : Signal m) (x₀₁ x₀₂ : Euc n) (t : ℕ),
      let x₁ := T.stateTraj x₀₁ u
      let x₂ := T.stateTraj x₀₂ u
      c₁ * ‖x₁ t - x₂ t‖ ^ 2 ≤ V (x₁ t, x₂ t) ∧
      V (x₁ t, x₂ t) ≤ c₂ * ‖x₁ t - x₂ t‖ ^ 2 ∧
      V (x₁ (t + 1), x₂ (t + 1)) ≤ α * V (x₁ t, x₂ t))
    (u : Signal m) (x₀₁ x₀₂ : Euc n) (t : ℕ) :
    ‖T.stateTraj x₀₁ u t - T.stateTraj x₀₂ u t‖ ≤
      Real.sqrt (c₂ / c₁) * (Real.sqrt α) ^ t * ‖x₀₁ - x₀₂‖ := by
  have hV_decay : V (T.stateTraj x₀₁ u t, T.stateTraj x₀₂ u t) ≤ α ^ t * V (x₀₁, x₀₂) :=
    lyapunov_decay_pow T hα₀ (fun u' a b k => (htraj u' a b k).2.2) u x₀₁ x₀₂ t
  have hlow := (htraj u x₀₁ x₀₂ t).1
  have hhigh := (htraj u x₀₁ x₀₂ 0).2.1
  simp only [System.stateTraj_zero] at hhigh
  have hc₂_nonneg : 0 ≤ c₂ := le_of_lt (lt_of_lt_of_le hc₁ hc₁₂)
  have hsq : ‖T.stateTraj x₀₁ u t - T.stateTraj x₀₂ u t‖ ^ 2 ≤
      (c₂ / c₁) * α ^ t * ‖x₀₁ - x₀₂‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc₁]
    calc ‖T.stateTraj x₀₁ u t - T.stateTraj x₀₂ u t‖ ^ 2 * c₁
        = c₁ * ‖T.stateTraj x₀₁ u t - T.stateTraj x₀₂ u t‖ ^ 2 := mul_comm _ _
      _ ≤ V (T.stateTraj x₀₁ u t, T.stateTraj x₀₂ u t) := hlow
      _ ≤ α ^ t * V (x₀₁, x₀₂) := hV_decay
      _ ≤ α ^ t * (c₂ * ‖x₀₁ - x₀₂‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hhigh (pow_nonneg hα₀ t)
      _ = c₂ * α ^ t * ‖x₀₁ - x₀₂‖ ^ 2 := by ring
  have hrhs_nonneg : 0 ≤ Real.sqrt (c₂ / c₁) * (Real.sqrt α) ^ t * ‖x₀₁ - x₀₂‖ := by
    positivity
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hrhs_nonneg]
  apply Real.sqrt_le_sqrt
  have hpow : (Real.sqrt α ^ t) ^ 2 = α ^ t := by
    rw [← pow_mul, mul_comm t 2, pow_mul, Real.sq_sqrt hα₀]
  calc ‖T.stateTraj x₀₁ u t - T.stateTraj x₀₂ u t‖ ^ 2
      ≤ (c₂ / c₁) * α ^ t * ‖x₀₁ - x₀₂‖ ^ 2 := hsq
    _ = (Real.sqrt (c₂ / c₁)) ^ 2 * (Real.sqrt α ^ t) ^ 2 * ‖x₀₁ - x₀₂‖ ^ 2 := by
        rw [Real.sq_sqrt (div_nonneg hc₂_nonneg (le_of_lt hc₁)), hpow]
    _ = (Real.sqrt (c₂ / c₁) * Real.sqrt α ^ t * ‖x₀₁ - x₀₂‖) ^ 2 := by ring

/-- **Lemma 3 (`lem:contracting-uniform`)**:
For any contracting system `T`, there exist a uniform overshoot `β > 0` and contraction rate
`σ ∈ [0, 1)` such that for any fixed input sequence `u ∈ ℓ_{2e}^m` and any two initial states
`x₀₁, x₀₂ ∈ ℝ^n`, `|x¹_t - x²_t| ≤ β σ^t |x₀₁ - x₀₂|` for all `t ∈ ℕ`. -/
theorem lem_contracting_uniform {n m p : ℕ} {T : System n m p} (hT : IsContracting T) :
    ∃ (β σ : ℝ), 0 < β ∧ 0 ≤ σ ∧ σ < 1 ∧
      ∀ (u : Signal m) (x₀₁ x₀₂ : Euc n) (t : ℕ),
        ‖T.stateTraj x₀₁ u t - T.stateTraj x₀₂ u t‖ ≤ β * σ ^ t * ‖x₀₁ - x₀₂‖ := by
  rw [isContracting_def] at hT
  rcases hT with ⟨V, c₁, c₂, α, _, hc₁, hc₁₂, hα₀, hα₁, htraj⟩
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  refine ⟨Real.sqrt (c₂ / c₁), Real.sqrt α, Real.sqrt_pos.mpr (div_pos hc₂ hc₁),
    Real.sqrt_nonneg α, ?_, ?_⟩
  · rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hα₀ hα₁
  · intro u x₀₁ x₀₂ t
    exact lem_contracting_uniform_explicit T hc₁ hc₁₂ hα₀ htraj u x₀₁ x₀₂ t

/-- Every contracting system (Definition 1) is contracting with transients (Definition 2). -/
theorem IsContracting.isContractingWithTransients {n m p : ℕ} {T : System n m p}
    (hT : IsContracting T) : IsContractingWithTransients T := by
  obtain ⟨β, σ, hβ, hσ₀, hσ₁, hunif⟩ := lem_contracting_uniform hT
  rw [isContractingWithTransients_def]
  refine ⟨σ, ?_⟩
  rw [isContractingWithTransientsAt_def]
  refine ⟨hσ₀, hσ₁, fun p => β * ‖p.1 - p.2‖,
    fun x₀₁ x₀₂ => mul_nonneg (le_of_lt hβ) (norm_nonneg _), fun u x₀₁ x₀₂ t => ?_⟩
  calc ‖T.stateTraj x₀₁ u t - T.stateTraj x₀₂ u t‖
      ≤ β * σ ^ t * ‖x₀₁ - x₀₂‖ := hunif u x₀₁ x₀₂ t
    _ = β * ‖x₀₁ - x₀₂‖ * σ ^ t := by ring

/-! ## Lemma 4 (`lem:bounded-states`): Bounded Inputs Produce Bounded State Trajectories -/

namespace System

variable {n m p : ℕ}

/-- Autonomous (zero-input) state transition map `f̃(x) := f(x, 0)` in the proof of Lemma 4
(Equation 15, `eqn:dynamics-plusd`). -/
def autonomousMap (T : System n m p) (x : Euc n) : Euc n :=
  T.f x 0

theorem autonomousMap_def (T : System n m p) :
    T.autonomousMap = fun x => T.f x 0 := by rfl

@[simp]
theorem autonomousMap_apply (T : System n m p) (x : Euc n) :
    T.autonomousMap x = T.f x 0 := by rfl

/-- Additive input-induced perturbation `d(x, t) := f(x, u_t) - f(x, 0)` in the proof of Lemma 4
(Equation 15, `eqn:dynamics-plusd`). -/
def inputPerturbation (T : System n m p) (u : Signal m) (x : Euc n) (t : ℕ) : Euc n :=
  T.f x (u t) - T.f x 0

theorem inputPerturbation_def (T : System n m p) (u : Signal m) :
    T.inputPerturbation u = fun x t => T.f x (u t) - T.f x 0 := by rfl

@[simp]
theorem inputPerturbation_apply (T : System n m p) (u : Signal m) (x : Euc n) (t : ℕ) :
    T.inputPerturbation u x t = T.f x (u t) - T.f x 0 := by rfl

/-- Equation (15) (`eqn:dynamics-plusd`): `x_{t+1} = f̃(x_t) + d(x_t, t)`. -/
theorem stateTraj_succ_eq_autonomous_add_perturbation
    (T : System n m p) (x₀ : Euc n) (u : Signal m) (t : ℕ) :
    T.stateTraj x₀ u (t + 1) =
      T.autonomousMap (T.stateTraj x₀ u t) +
        T.inputPerturbation u (T.stateTraj x₀ u t) t := by
  simp [autonomousMap_apply, inputPerturbation_apply]

/-- The zero-input trajectory `T.stateTraj x₀ 0 t` coincides with the `t`-fold iterate
`T.autonomousMap^[t] x₀`. -/
theorem stateTraj_zero_input_eq_iterate (T : System n m p) (x₀ : Euc n) (t : ℕ) :
    T.stateTraj x₀ 0 t = (T.autonomousMap^[t]) x₀ := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp [Function.iterate_succ_apply', ← ih]

/-- Shifting the start time of `stateTraj` by `t` steps. -/
theorem stateTraj_add (T : System n m p) (x₀ : Euc n) (u : Signal m) (t k : ℕ) :
    T.stateTraj x₀ u (t + k) =
      T.stateTraj (T.stateTraj x₀ u t) (fun s => u (t + s)) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, System.stateTraj_succ, ih, System.stateTraj_succ]

end System

/-- Fact 2 in the proof of Lemma 4 (`proof.tex` line 31):
If `f` is Lipschitz with constant `L_f` and `u` is bounded by `M_u`, then the input perturbation
`d(x, t) = f(x, u_t) - f(x, 0)` is uniformly bounded by `d̄ = L_f M_u` for all `x` and `t`. -/
theorem norm_inputPerturbation_le {n m p : ℕ} (T : System n m p)
    {L_f : ℝ} (hf : IsLipschitzMapWith L_f (fun xu : Euc n × Euc m => T.f xu.1 xu.2))
    {u : Signal m} {M_u : ℝ} (hu : ∀ t : ℕ, ‖u t‖ ≤ M_u) (x : Euc n) (t : ℕ) :
    ‖T.inputPerturbation u x t‖ ≤ L_f * M_u := by
  rw [System.inputPerturbation_apply]
  rcases (isLipschitzMapWith_def _ _).mp hf with ⟨hL_pos, hLf⟩
  have h1 := hLf (x, u t) (x, 0)
  have hnorm : ‖((x, u t) : Euc n × Euc m) - (x, 0)‖ = ‖u t‖ := by
    simp [Prod.norm_def]
  rw [hnorm] at h1
  exact le_trans h1 (mul_le_mul_of_nonneg_left (hu t) (le_of_lt hL_pos))

/-- Separate Lipschitz inequality for a two-argument map `g : ℝ^n → ℝ^m → ℝ^q` from joint
Lipschitz continuity on `ℝ^n × ℝ^m`. -/
theorem norm_map2_sub_le_add {n m q : ℕ} {g : Euc n → Euc m → Euc q}
    {L : ℝ} (hg : IsLipschitzMapWith L (fun xu : Euc n × Euc m => g xu.1 xu.2))
    (x₁ x₂ : Euc n) (u₁ u₂ : Euc m) :
    ‖g x₁ u₁ - g x₂ u₂‖ ≤ L * ‖x₁ - x₂‖ + L * ‖u₁ - u₂‖ := by
  rcases (isLipschitzMapWith_def _ _).mp hg with ⟨hL_pos, hLg⟩
  calc ‖g x₁ u₁ - g x₂ u₂‖
      ≤ L * ‖((x₁, u₁) : Euc n × Euc m) - (x₂, u₂)‖ := hLg (x₁, u₁) (x₂, u₂)
    _ = L * max ‖x₁ - x₂‖ ‖u₁ - u₂‖ := by simp [Prod.norm_def]
    _ ≤ L * (‖x₁ - x₂‖ + ‖u₁ - u₂‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hL_pos)
        exact max_le (le_add_of_nonneg_right (norm_nonneg _))
          (le_add_of_nonneg_left (norm_nonneg _))
    _ = L * ‖x₁ - x₂‖ + L * ‖u₁ - u₂‖ := by ring

/-- Separate Lipschitz inequality for `f : ℝ^n → ℝ^m → ℝ^n` from joint Lipschitz continuity. -/
theorem norm_f_sub_le_add {n m p : ℕ} (T : System n m p)
    {L_f : ℝ} (hf : IsLipschitzMapWith L_f (fun xu : Euc n × Euc m => T.f xu.1 xu.2))
    (x₁ x₂ : Euc n) (u₁ u₂ : Euc m) :
    ‖T.f x₁ u₁ - T.f x₂ u₂‖ ≤ L_f * ‖x₁ - x₂‖ + L_f * ‖u₁ - u₂‖ :=
  norm_map2_sub_le_add hf x₁ x₂ u₁ u₂

/-- Multi-step Lipschitz deviation bound over `k` steps between two trajectories starting from
`a, b ∈ ℝ^n` under inputs `u₁, u₂ ∈ ℓ_{2e}^m` satisfying `‖u₁ s - u₂ s‖ ≤ M_u` for `s < k`. -/
theorem norm_stateTraj_sub_le_of_lipschitz {n m p : ℕ} (T : System n m p)
    {L_f : ℝ} (hf : IsLipschitzMapWith L_f (fun xu : Euc n × Euc m => T.f xu.1 xu.2))
    {u₁ u₂ : Signal m} {M_u : ℝ} (a b : Euc n) (k : ℕ)
    (hu : ∀ s : ℕ, s < k → ‖u₁ s - u₂ s‖ ≤ M_u) :
    ‖T.stateTraj a u₁ k - T.stateTraj b u₂ k‖ ≤
      L_f ^ k * ‖a - b‖ + (∑ j ∈ Finset.range k, L_f ^ (j + 1)) * M_u := by
  have hL : 0 ≤ L_f := le_of_lt ((isLipschitzMapWith_def _ _).mp hf).1
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih (fun s hs => hu s (Nat.lt_succ_of_lt hs))
    have hstep :=
      norm_f_sub_le_add T hf (T.stateTraj a u₁ k) (T.stateTraj b u₂ k) (u₁ k) (u₂ k)
    have hu_k : ‖u₁ k - u₂ k‖ ≤ M_u := hu k (Nat.lt_succ_self k)
    have hsum_eq :
        L_f * (∑ j ∈ Finset.range k, L_f ^ (j + 1)) + L_f =
          ∑ j ∈ Finset.range (k + 1), L_f ^ (j + 1) := by
      rw [Finset.sum_range_succ', pow_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← pow_succ']
    calc ‖T.stateTraj a u₁ (k + 1) - T.stateTraj b u₂ (k + 1)‖
        = ‖T.f (T.stateTraj a u₁ k) (u₁ k) - T.f (T.stateTraj b u₂ k) (u₂ k)‖ := by
          simp only [System.stateTraj_succ]
      _ ≤ L_f * ‖T.stateTraj a u₁ k - T.stateTraj b u₂ k‖ + L_f * ‖u₁ k - u₂ k‖ := hstep
      _ ≤ L_f * (L_f ^ k * ‖a - b‖ + (∑ j ∈ Finset.range k, L_f ^ (j + 1)) * M_u) +
            L_f * M_u := by
          refine add_le_add (mul_le_mul_of_nonneg_left ih' hL)
            (mul_le_mul_of_nonneg_left hu_k hL)
      _ = (L_f * L_f ^ k) * ‖a - b‖ +
            (L_f * (∑ j ∈ Finset.range k, L_f ^ (j + 1)) + L_f) * M_u := by ring
      _ = L_f ^ (k + 1) * ‖a - b‖ + (∑ j ∈ Finset.range (k + 1), L_f ^ (j + 1)) * M_u := by
          rw [← pow_succ', hsum_eq]

/-- Multi-step Lipschitz deviation bound over `k` steps between a trajectory driven by `u`
(bounded by `M_u`) and a zero-input trajectory. -/
theorem norm_stateTraj_sub_zero_step {n m p : ℕ} (T : System n m p)
    {L_f : ℝ} (hf : IsLipschitzMapWith L_f (fun xu : Euc n × Euc m => T.f xu.1 xu.2))
    {u : Signal m} {M_u : ℝ} (hu : ∀ t : ℕ, ‖u t‖ ≤ M_u)
    (a b : Euc n) (k : ℕ) :
    ‖T.stateTraj a u k - T.stateTraj b 0 k‖ ≤
      L_f ^ k * ‖a - b‖ + (∑ j ∈ Finset.range k, L_f ^ (j + 1)) * M_u := by
  refine norm_stateTraj_sub_le_of_lipschitz T hf a b k (fun s _ => ?_)
  simpa using hu s

/-- For any `β` and `σ ∈ [0, 1)`, there exists an integer horizon `N ≥ 1` such that
`β σ^N ≤ 1 / 2`. -/
theorem exists_pow_mul_le_half (β : ℝ) {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1) :
    ∃ N : ℕ, 1 ≤ N ∧ β * σ ^ N ≤ 1 / 2 := by
  have hlim : Filter.Tendsto (fun N : ℕ => β * σ ^ N) Filter.atTop (nhds (β * 0)) :=
    Filter.Tendsto.const_mul β (tendsto_pow_atTop_nhds_zero_of_lt_one hσ₀ hσ₁)
  rw [mul_zero] at hlim
  have hev : ∀ᶠ N : ℕ in Filter.atTop, β * σ ^ N < 1 / 2 :=
    hlim.eventually (gt_mem_nhds (by norm_num))
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N₀, hN₀⟩
  refine ⟨max N₀ 1, le_max_right N₀ 1, le_of_lt (hN₀ (max N₀ 1) (le_max_left N₀ 1))⟩

/-- Fact 1 in the proof of Lemma 4 (`proof.tex` line 30):
For a contracting system `T`, the autonomous system `x_{t+1} = f(x_t, 0)` converges exponentially
to a unique equilibrium `x⋆ ∈ ℝ^n` satisfying `f(x⋆, 0) = x⋆`. -/
theorem existsUnique_autonomous_equilibrium {n m p : ℕ} {T : System n m p}
    (hT : IsContracting T) :
    ∃! x_star : Euc n, T.autonomousMap x_star = x_star := by
  obtain ⟨β, σ, _, hσ₀, hσ₁, hunif⟩ := lem_contracting_uniform hT
  obtain ⟨N, _, hN_half⟩ := exists_pow_mul_le_half β hσ₀ hσ₁
  let F := T.autonomousMap^[N]
  have hF_bound : ∀ a b : Euc n, ‖F a - F b‖ ≤ (1 / 2 : ℝ) * ‖a - b‖ := by
    intro a b
    dsimp [F]
    rw [← T.stateTraj_zero_input_eq_iterate a N, ← T.stateTraj_zero_input_eq_iterate b N]
    calc ‖T.stateTraj a 0 N - T.stateTraj b 0 N‖
        ≤ β * σ ^ N * ‖a - b‖ := hunif 0 a b N
      _ ≤ (1 / 2 : ℝ) * ‖a - b‖ :=
          mul_le_mul_of_nonneg_right hN_half (norm_nonneg _)
  have hlip : LipschitzWith (1 / 2 : ℝ≥0) F := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro a b
    simpa using hF_bound a b
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) F := ⟨by norm_num, hlip⟩
  let x_star := ContractingWith.fixedPoint F hcontr
  have hx_fixN : F x_star = x_star := ContractingWith.fixedPoint_isFixedPt hcontr
  have hx_fix : T.autonomousMap x_star = x_star := by
    have hcomm : F (T.autonomousMap x_star) = T.autonomousMap x_star := by
      dsimp [F]
      rw [← Function.iterate_succ_apply T.autonomousMap N x_star,
        Function.iterate_succ_apply' T.autonomousMap N x_star]
      exact congrArg T.autonomousMap hx_fixN
    have hdist := hF_bound (T.autonomousMap x_star) x_star
    rw [hcomm, hx_fixN] at hdist
    have hzero : ‖T.autonomousMap x_star - x_star‖ = 0 := by
      linarith [norm_nonneg (T.autonomousMap x_star - x_star)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  refine ⟨x_star, hx_fix, fun y hy => ?_⟩
  have hyN : F y = y := Function.IsFixedPt.iterate hy N
  have hdist := hF_bound y x_star
  rw [hyN, hx_fixN] at hdist
  have hzero : ‖y - x_star‖ = 0 := by linarith [norm_nonneg (y - x_star)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Quantitative uniform state bound for **Lemma 4 (`lem:bounded-states`)**:
For any contracting system `T` with Lipschitz `f`, there exists a bound function
`stateBound : ℝ^n → ℝ → ℝ` (depending only on the initial state `x₀` and the input bound `M_u`)
such that for any input `u ∈ ℓ_{2e}^m` satisfying `‖u_t‖ ≤ M_u` for all `t`, we have
`‖x_t‖ ≤ stateBound x₀ M_u` for all `t ∈ ℕ`. -/
theorem lem_bounded_states_uniform {n m p : ℕ} {T : System n m p}
    (hT : IsContracting T) (hf : IsLipschitzMap (fun xu : Euc n × Euc m => T.f xu.1 xu.2)) :
    ∃ (stateBound : Euc n → ℝ → ℝ),
      (∀ x₀ : Euc n, ∀ M_u : ℝ, 0 < stateBound x₀ M_u) ∧
      ∀ (x₀ : Euc n) (M_u : ℝ), 0 ≤ M_u →
        ∀ (u : Signal m), (∀ t : ℕ, ‖u t‖ ≤ M_u) →
          ∀ t : ℕ, ‖T.stateTraj x₀ u t‖ ≤ stateBound x₀ M_u := by
  obtain ⟨β, σ, _, hσ₀, hσ₁, hunif⟩ := lem_contracting_uniform hT
  obtain ⟨N, hN₁, hN_half⟩ := exists_pow_mul_le_half β hσ₀ hσ₁
  rw [isLipschitzMap_def] at hf
  rcases hf with ⟨L_f, hLf⟩
  have hL_pos : 0 < L_f := (isLipschitzMapWith_def _ _).mp hLf |>.1
  let A_N : ℝ := ∑ j ∈ Finset.range N, L_f ^ (j + 1)
  let B_N : ℝ := ∑ k ∈ Finset.range N, L_f ^ k
  let zN0 : ℝ := ‖T.stateTraj 0 0 N‖
  let zMax0 : ℝ := ∑ k ∈ Finset.range N, ‖T.stateTraj 0 0 k‖
  let stateBound : Euc n → ℝ → ℝ := fun x₀ M_u =>
    B_N * (‖x₀‖ + 2 * (A_N * max M_u 0 + zN0)) + A_N * max M_u 0 + zMax0 + 1
  have hBN_pos : 1 ≤ B_N := by
    have h0 : (0 : ℕ) ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    have hle : L_f ^ 0 ≤ ∑ k ∈ Finset.range N, L_f ^ k :=
      Finset.single_le_sum (fun k _ => by positivity) h0
    simpa using hle
  have hAN_nonneg : 0 ≤ A_N := Finset.sum_nonneg (fun j _ => by positivity)
  refine ⟨stateBound, ?_, ?_⟩
  · intro x₀ M_u
    dsimp [stateBound]
    have : 0 ≤ B_N * (‖x₀‖ + 2 * (A_N * max M_u 0 + zN0)) + A_N * max M_u 0 + zMax0 := by
      positivity
    linarith
  · intro x₀ M_u hM_u u hu t
    have hmax_eq : max M_u 0 = M_u := max_eq_left hM_u
    have hblock : ∀ s : ℕ,
        ‖T.stateTraj x₀ u (s + N)‖ ≤
          (1 / 2 : ℝ) * ‖T.stateTraj x₀ u s‖ + (A_N * M_u + zN0) := by
      intro s
      rw [T.stateTraj_add x₀ u s N]
      let xs := T.stateTraj x₀ u s
      let us : Signal m := fun k => u (s + k)
      have hus : ∀ k : ℕ, ‖us k‖ ≤ M_u := fun k => hu (s + k)
      have hdev := norm_stateTraj_sub_zero_step T hLf hus xs xs N
      simp only [sub_self, norm_zero, mul_zero, zero_add] at hdev
      have hcontr := hunif 0 xs 0 N
      simp only [sub_zero] at hcontr
      have hcontr' : ‖T.stateTraj xs 0 N - T.stateTraj 0 0 N‖ ≤ (1 / 2 : ℝ) * ‖xs‖ :=
        le_trans hcontr (mul_le_mul_of_nonneg_right hN_half (norm_nonneg xs))
      calc ‖T.stateTraj xs us N‖
          ≤ ‖T.stateTraj xs us N - T.stateTraj xs 0 N‖ +
            ‖T.stateTraj xs 0 N - T.stateTraj 0 0 N‖ +
            ‖T.stateTraj 0 0 N‖ := by
            have h3 : T.stateTraj xs us N =
              (T.stateTraj xs us N - T.stateTraj xs 0 N) +
              (T.stateTraj xs 0 N - T.stateTraj 0 0 N) +
              T.stateTraj 0 0 N := by abel
            calc ‖T.stateTraj xs us N‖
                ≤ ‖(T.stateTraj xs us N - T.stateTraj xs 0 N) +
                    (T.stateTraj xs 0 N - T.stateTraj 0 0 N)‖ + ‖T.stateTraj 0 0 N‖ := by
                  conv_lhs => rw [h3]
                  exact norm_add_le _ _
              _ ≤ ‖T.stateTraj xs us N - T.stateTraj xs 0 N‖ +
                    ‖T.stateTraj xs 0 N - T.stateTraj 0 0 N‖ + ‖T.stateTraj 0 0 N‖ := by
                  linarith [norm_add_le (T.stateTraj xs us N - T.stateTraj xs 0 N)
                    (T.stateTraj xs 0 N - T.stateTraj 0 0 N)]
        _ ≤ A_N * M_u + (1 / 2 : ℝ) * ‖xs‖ + zN0 := add_le_add (add_le_add hdev hcontr') le_rfl
        _ = (1 / 2 : ℝ) * ‖xs‖ + (A_N * M_u + zN0) := by ring
    have hqN : ∀ q : ℕ,
        ‖T.stateTraj x₀ u (q * N)‖ ≤ ‖x₀‖ + 2 * (A_N * M_u + zN0) := by
      intro q
      induction q with
      | zero =>
        simp only [zero_mul, System.stateTraj_zero]
        have : 0 ≤ A_N * M_u + zN0 := by positivity
        linarith
      | succ q ih =>
        rw [Nat.succ_mul]
        calc ‖T.stateTraj x₀ u (q * N + N)‖
            ≤ (1 / 2 : ℝ) * ‖T.stateTraj x₀ u (q * N)‖ + (A_N * M_u + zN0) := hblock (q * N)
          _ ≤ (1 / 2 : ℝ) * (‖x₀‖ + 2 * (A_N * M_u + zN0)) + (A_N * M_u + zN0) := by
              linarith
          _ ≤ ‖x₀‖ + 2 * (A_N * M_u + zN0) := by
              linarith [norm_nonneg x₀]
    have hdiv : (t / N) * N + t % N = t := by
      rw [mul_comm, Nat.div_add_mod]
    let q := t / N
    let r := t % N
    have hr_lt : r < N := Nat.mod_lt t (by omega)
    have hr_mem : r ∈ Finset.range N := Finset.mem_range.mpr hr_lt
    rw [← hdiv, T.stateTraj_add x₀ u (q * N) r]
    let xq := T.stateTraj x₀ u (q * N)
    let uq : Signal m := fun s => u (q * N + s)
    have huq : ∀ s : ℕ, ‖uq s‖ ≤ M_u := fun s => hu (q * N + s)
    have hstep_r := norm_stateTraj_sub_zero_step T hLf huq xq 0 r
    simp only [sub_zero] at hstep_r
    have hLr_le : L_f ^ r ≤ B_N :=
      Finset.single_le_sum (fun k _ => by positivity) hr_mem
    have hsum_r_le : ∑ j ∈ Finset.range r, L_f ^ (j + 1) ≤ A_N :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (le_of_lt hr_lt)) (fun j _ _ => by positivity)
    have hz0_le : ‖T.stateTraj 0 0 r‖ ≤ zMax0 :=
      Finset.single_le_sum (fun k _ => norm_nonneg _) hr_mem
    have htri : ‖T.stateTraj xq uq r‖ ≤
        ‖T.stateTraj xq uq r - T.stateTraj 0 0 r‖ + ‖T.stateTraj 0 0 r‖ := by
      have h1 := norm_add_le (T.stateTraj xq uq r - T.stateTraj 0 0 r) (T.stateTraj 0 0 r)
      simpa using h1
    dsimp [stateBound]
    rw [hmax_eq]
    calc ‖T.stateTraj xq uq r‖
        ≤ ‖T.stateTraj xq uq r - T.stateTraj 0 0 r‖ + ‖T.stateTraj 0 0 r‖ := htri
      _ ≤ (L_f ^ r * ‖xq‖ + (∑ j ∈ Finset.range r, L_f ^ (j + 1)) * M_u) + zMax0 :=
          add_le_add hstep_r hz0_le
      _ ≤ (B_N * ‖xq‖ + A_N * M_u) + zMax0 := by
          refine add_le_add (add_le_add ?_ ?_) le_rfl
          · exact mul_le_mul_of_nonneg_right hLr_le (norm_nonneg xq)
          · exact mul_le_mul_of_nonneg_right hsum_r_le hM_u
      _ ≤ B_N * (‖x₀‖ + 2 * (A_N * M_u + zN0)) + A_N * M_u + zMax0 + 1 := by
          have hxq_le := hqN q
          have hB_nonneg : 0 ≤ B_N := by linarith
          have hmul : B_N * ‖xq‖ ≤ B_N * (‖x₀‖ + 2 * (A_N * M_u + zN0)) :=
            mul_le_mul_of_nonneg_left hxq_le hB_nonneg
          linarith

/-- **Lemma 4 (`lem:bounded-states`)**:
Consider a contracting system `T` given by `eqn:generic-system` with Lipschitz dynamics `f`.
Then for any initial condition `x₀ ∈ ℝ^n` and any bounded input sequence `u ∈ ℓ_{2e}^m`,
the state trajectory `x_t` is bounded for all `t ∈ ℕ`. -/
theorem lem_bounded_states {n m p : ℕ} {T : System n m p}
    (hT : IsContracting T) (hf : IsLipschitzMap (fun xu : Euc n × Euc m => T.f xu.1 xu.2))
    (x₀ : Euc n) {u : Signal m} (hu : IsBoundedSignal u) :
    IsBoundedSignal (T.stateTraj x₀ u) := by
  obtain ⟨stateBound, hpos, hbound⟩ := lem_bounded_states_uniform hT hf
  rw [isBoundedSignal_def] at hu ⊢
  rcases hu with ⟨M_u, hM_pos, hu_le⟩
  exact ⟨stateBound x₀ M_u, hpos x₀ M_u, hbound x₀ M_u (le_of_lt hM_pos) u hu_le⟩

/-- Fact 1 in the proof of Lemma 4 (`proof.tex` line 30):
Every autonomous trajectory `x_{t+1} = f(x_t, 0)` of a contracting system converges to its unique
equilibrium `x⋆`. -/
theorem autonomous_tendsto_equilibrium {n m p : ℕ} {T : System n m p} (hT : IsContracting T) :
    ∃! x_star : Euc n, T.autonomousMap x_star = x_star ∧
      ∀ x₀ : Euc n, Filter.Tendsto (T.stateTraj x₀ 0) Filter.atTop (nhds x_star) := by
  obtain ⟨x_star, hfix, huniq⟩ := existsUnique_autonomous_equilibrium hT
  obtain ⟨β, σ, _, hσ₀, hσ₁, hunif⟩ := lem_contracting_uniform hT
  have hfixed_traj : ∀ t : ℕ, T.stateTraj x_star 0 t = x_star := fun t => by
    induction t with
    | zero => simp
    | succ t ih => simp [ih, ← System.autonomousMap_apply, hfix]
  refine ⟨x_star, ⟨hfix, fun x₀ => ?_⟩, fun y hy => huniq y hy.1⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Filter.Tendsto (fun t : ℕ => β * σ ^ t * ‖x₀ - x_star‖) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hσ₀ hσ₁).const_mul β).mul_const
      ‖x₀ - x_star‖
  refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) hlim
  simpa only [hfixed_traj t] using hunif 0 x₀ x_star t

/-- Multi-step Lipschitz deviation bound over `k` steps between an additively perturbed trajectory
`z` (`‖z(s+1) - f(z s, u₁ s)‖ ≤ M_d`) and an unperturbed trajectory `T.stateTraj b u₂` when
`‖u₁ s - u₂ s‖ ≤ M_u` for `s < k`. -/
theorem norm_perturbed_sub_stateTraj_le {n m p : ℕ} (T : System n m p)
    {L_f M_d M_u : ℝ} (hf : IsLipschitzMapWith L_f (fun xu : Euc n × Euc m => T.f xu.1 xu.2))
    (z : Signal n) (u₁ u₂ : Signal m) (b : Euc n) (k : ℕ)
    (hd : ∀ s : ℕ, s < k → ‖z (s + 1) - T.f (z s) (u₁ s)‖ ≤ M_d)
    (hu : ∀ s : ℕ, s < k → ‖u₁ s - u₂ s‖ ≤ M_u) :
    ‖z k - T.stateTraj b u₂ k‖ ≤
      L_f ^ k * ‖z 0 - b‖ + (∑ j ∈ Finset.range k, L_f ^ j) * (M_d + L_f * M_u) := by
  have hL : 0 ≤ L_f := le_of_lt ((isLipschitzMapWith_def _ _).mp hf).1
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih (fun s hs => hd s (Nat.lt_succ_of_lt hs))
      (fun s hs => hu s (Nat.lt_succ_of_lt hs))
    have hdk := hd k (Nat.lt_succ_self k)
    have huk := hu k (Nat.lt_succ_self k)
    have hstep := norm_f_sub_le_add T hf (z k) (T.stateTraj b u₂ k) (u₁ k) (u₂ k)
    have hsum_eq : 1 + L_f * (∑ j ∈ Finset.range k, L_f ^ j) =
        ∑ j ∈ Finset.range (k + 1), L_f ^ j := by
      rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl (fun j _ => by rw [← pow_succ'])
    calc ‖z (k + 1) - T.stateTraj b u₂ (k + 1)‖
        = ‖z (k + 1) - T.f (T.stateTraj b u₂ k) (u₂ k)‖ := by rw [System.stateTraj_succ]
      _ ≤ ‖z (k + 1) - T.f (z k) (u₁ k)‖ +
            ‖T.f (z k) (u₁ k) - T.f (T.stateTraj b u₂ k) (u₂ k)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ M_d + (L_f * ‖z k - T.stateTraj b u₂ k‖ + L_f * ‖u₁ k - u₂ k‖) :=
          add_le_add hdk hstep
      _ ≤ M_d + (L_f * (L_f ^ k * ‖z 0 - b‖ +
            (∑ j ∈ Finset.range k, L_f ^ j) * (M_d + L_f * M_u)) + L_f * M_u) :=
          add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left ih' hL)
            (mul_le_mul_of_nonneg_left huk hL))
      _ = (L_f * L_f ^ k) * ‖z 0 - b‖ +
            (1 + L_f * (∑ j ∈ Finset.range k, L_f ^ j)) * (M_d + L_f * M_u) := by ring
      _ = L_f ^ (k + 1) * ‖z 0 - b‖ +
            (∑ j ∈ Finset.range (k + 1), L_f ^ j) * (M_d + L_f * M_u) := by
          rw [← pow_succ', hsum_eq]

/-- **Boundedness under bounded additive perturbations** (used for Remark 1, `main.tex` line 287):
For a contracting system `T` with Lipschitz `f`, if a trajectory `z` satisfies
`‖z(t+1) - T.f(z t, u₁ t)‖ ≤ M_d` and `‖u₁ t - u₂ t‖ ≤ M_u` uniformly for all `t`, then the
difference `z - T.stateTraj w₀ u₂` is bounded for all `t ∈ ℕ` (without requiring `u₁` or `u₂`
themselves to be bounded). -/
theorem lem_perturbed_bounded_diff {n m p : ℕ} {T : System n m p}
    (hT : IsContracting T) (hf : IsLipschitzMap (fun xu : Euc n × Euc m => T.f xu.1 xu.2))
    (z : Signal n) (w₀ : Euc n) (u₁ u₂ : Signal m) {M_d M_u : ℝ}
    (hMd : 0 ≤ M_d) (hMu : 0 ≤ M_u)
    (hd : ∀ t : ℕ, ‖z (t + 1) - T.f (z t) (u₁ t)‖ ≤ M_d)
    (hu : ∀ t : ℕ, ‖u₁ t - u₂ t‖ ≤ M_u) :
    IsBoundedSignal (z - T.stateTraj w₀ u₂) := by
  obtain ⟨β, σ, _, hσ₀, hσ₁, hunif⟩ := lem_contracting_uniform hT
  obtain ⟨N, hN₁, hN_half⟩ := exists_pow_mul_le_half β hσ₀ hσ₁
  obtain ⟨L_f, hLf⟩ := (isLipschitzMap_def _).mp hf
  have hL_pos : 0 < L_f := ((isLipschitzMapWith_def _ _).mp hLf).1
  let B_N : ℝ := ∑ j ∈ Finset.range N, L_f ^ j
  have hBN_nonneg : 0 ≤ B_N := Finset.sum_nonneg (fun j _ => by positivity)
  let D : ℝ := B_N * (M_d + L_f * M_u)
  have hD_nonneg : 0 ≤ D := by dsimp [D]; positivity
  let w : Signal n := T.stateTraj w₀ u₂
  have hblock : ∀ s : ℕ, ‖z (s + N) - w (s + N)‖ ≤ (1 / 2 : ℝ) * ‖z s - w s‖ + D := by
    intro s
    have hdev := norm_perturbed_sub_stateTraj_le T hLf (fun k => z (s + k))
      (fun k => u₁ (s + k)) (fun k => u₂ (s + k)) (z s) N
      (fun k _ => by simpa [Nat.add_assoc] using hd (s + k)) (fun k _ => hu (s + k))
    simp only [Nat.add_zero, sub_self, norm_zero, mul_zero, zero_add] at hdev
    have hcontr : ‖T.stateTraj (z s) (fun k => u₂ (s + k)) N -
        T.stateTraj (w s) (fun k => u₂ (s + k)) N‖ ≤ (1 / 2 : ℝ) * ‖z s - w s‖ :=
      le_trans (hunif (fun k => u₂ (s + k)) (z s) (w s) N)
        (mul_le_mul_of_nonneg_right hN_half (norm_nonneg _))
    have hw_shift : w (s + N) = T.stateTraj (w s) (fun k => u₂ (s + k)) N :=
      T.stateTraj_add w₀ u₂ s N
    rw [hw_shift]
    calc ‖z (s + N) - T.stateTraj (w s) (fun k => u₂ (s + k)) N‖
        ≤ ‖z (s + N) - T.stateTraj (z s) (fun k => u₂ (s + k)) N‖ +
            ‖T.stateTraj (z s) (fun k => u₂ (s + k)) N -
              T.stateTraj (w s) (fun k => u₂ (s + k)) N‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ D + (1 / 2 : ℝ) * ‖z s - w s‖ := add_le_add hdev hcontr
      _ = (1 / 2 : ℝ) * ‖z s - w s‖ + D := by ring
  have hqN : ∀ q : ℕ, ‖z (q * N) - w (q * N)‖ ≤ ‖z 0 - w 0‖ + 2 * D := by
    intro q
    induction q with
    | zero => simp only [zero_mul]; linarith
    | succ q ih =>
      rw [Nat.succ_mul]
      linarith [hblock (q * N), norm_nonneg (z 0 - w 0)]
  refine (isBoundedSignal_def _).mpr
    ⟨B_N * (‖z 0 - w 0‖ + 2 * D) + D + 1, by positivity, fun t => ?_⟩
  let q := t / N; let r := t % N
  have hdiv : q * N + r = t := by dsimp [q, r]; rw [mul_comm, Nat.div_add_mod]
  have hr_lt : r < N := Nat.mod_lt t (by omega)
  have hLr : L_f ^ r ≤ B_N :=
    Finset.single_le_sum (fun j _ => by positivity) (Finset.mem_range.mpr hr_lt)
  have hBr : ∑ j ∈ Finset.range r, L_f ^ j ≤ B_N :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_of_lt hr_lt))
      (fun j _ _ => by positivity)
  have hrem := norm_perturbed_sub_stateTraj_le T hLf (fun k => z (q * N + k))
    (fun k => u₁ (q * N + k)) (fun k => u₂ (q * N + k)) (w (q * N)) r
    (fun k _ => by simpa [Nat.add_assoc] using hd (q * N + k)) (fun k _ => hu (q * N + k))
  simp only [Nat.add_zero] at hrem
  have hw_eq : w (q * N + r) = T.stateTraj (w (q * N)) (fun k => u₂ (q * N + k)) r :=
    T.stateTraj_add w₀ u₂ (q * N) r
  rw [Pi.sub_apply]
  change ‖z t - w t‖ ≤ _
  rw [← hdiv, hw_eq]
  calc ‖z (q * N + r) - T.stateTraj (w (q * N)) (fun k => u₂ (q * N + k)) r‖
      ≤ L_f ^ r * ‖z (q * N) - w (q * N)‖ +
          (∑ j ∈ Finset.range r, L_f ^ j) * (M_d + L_f * M_u) := hrem
    _ ≤ B_N * (‖z 0 - w 0‖ + 2 * D) + D := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul hLr (hqN q) (norm_nonneg _) hBN_nonneg
        · exact mul_le_mul_of_nonneg_right hBr (by positivity)
    _ ≤ B_N * (‖z 0 - w 0‖ + 2 * D) + D + 1 := by linarith

end Papers.arxiv_2304_06193
