module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Chiara Cicolani, Elisa Continelli, and Cristina Pignotti, "Asymptotic consensus and flocking under
decaying persistent excitation on rooted digraphs", arXiv:2608.27263 (v1),
https://arxiv.org/abs/2608.27263. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2608_27263.Preliminaries
public import Papers.arxiv_2608_27263.DelayedComparison
public import Papers.arxiv_2608_27263.PathContraction
public import Papers.arxiv_2608_27263.SecondOrderEstimates

/-!
# Zero-Decay (`β = 0`) Lyapunov Analysis for Second-Order Flocking (`arXiv:2608.27263v1`)

Lyapunov functional analysis establishing uniform position diameter boundedness and exponential
velocity diameter decay for the second-order delayed Cucker–Smale model on rooted digraphs in the
classical persistent excitation case `β = 0` under the weaker integral divergence condition
`\eqref{infint2}`, from C. Cicolani, E. Continelli, and C. Pignotti (`arXiv:2608.27263v1`,
Section 4, Remark 4.8, lines 841–878).

## Main declarations

- `DelayedAlignment.lyapTheta`, `DelayedAlignment.lyapEnergy`, `DelayedAlignment.lyapE`,
  `DelayedAlignment.lyapW`
- `DelayedAlignment.epochGenDiam_le_lyapEnergy`, `DelayedAlignment.lyapW_le_lyapW_epochStep`
- `DelayedAlignment.secondOrder_posDiam_bdd_of_zero_beta_integral_tendsto`
- `DelayedAlignment.secondOrder_velDiam_le_exp_decay_of_zero_beta`
- `DelayedAlignment.exhibitsAsymptoticFlocking_of_zero_beta_integral_tendsto`

## Source correspondence

- Remark `4.8` (`\label{beta=0}`, lines
  841–878): piecewise-linear energy `ℰ(t)`, Lyapunov functional `𝒲(t)`, uniform position diameter
  bound under `\eqref{infint2}`, and exponential velocity diameter decay.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_27263

namespace DelayedAlignment

open Filter MeasureTheory Set

private lemma card_sub_one_pos_zb {V : Type*} [Fintype V] [Nontrivial V] :
    (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
  have h1 : (1 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.one_lt_card
  linarith

private lemma intervalIntegrable_Ici_zb {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {c a b : ℝ} (hf : ContinuousOn f (Set.Ici c)) (hca : c ≤ a) (hab : a ≤ b) :
    IntervalIntegrable f volume a b :=
  (hf.mono fun _ (hx : _ ∈ Set.Icc a b) ↦ hca.trans hx.1).intervalIntegrable_of_Icc hab

/-! ### Case `β = 0` under the weaker integral condition (`Remark 4.8`) -/

section ZeroBetaLyapunov

variable {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}

/-- Slope rate `Θ_n := Γ̃_n / (γ_r (T + τ) + τ)` in the `β = 0` Lyapunov energy `ℰ(t)`. -/
noncomputable def lyapTheta (G : Digraph V) (r : V) (ψ_tilde : ℝ → ℝ) (T τ α_tilde : ℝ)
    (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) : ℝ :=
  secondOrderContractionFactor G r ψ_tilde T τ 0 α_tilde x v n / epochStep G r T τ

lemma lyapTheta_def (G : Digraph V) (r : V) (ψ_tilde : ℝ → ℝ) (T τ α_tilde : ℝ)
    (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    lyapTheta G r ψ_tilde T τ α_tilde x v n =
      secondOrderContractionFactor G r ψ_tilde T τ 0 α_tilde x v n / epochStep G r T τ := by rfl

/-- Discrete energy values `ℰ(n (γ_r (T + τ) + τ))` at epoch endpoints for `β = 0`. -/
noncomputable def lyapEnergy (G : Digraph V) (r : V) (ψ_tilde : ℝ → ℝ) (T τ α_tilde : ℝ)
    (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) : ℕ → ℝ
  | 0 => epochGenDiam G r T τ 0 v
  | 1 => epochGenDiam G r T τ 0 v
  | n + 2 => lyapEnergy G r ψ_tilde T τ α_tilde x v (n + 1) *
      (1 - secondOrderContractionFactor G r ψ_tilde T τ 0 α_tilde x v (n + 1))

/-- Continuous piecewise-linear Lyapunov energy `ℰ(t)` (`Remark 4.8`, `\eqref{boundIn}`). -/
noncomputable def lyapE (G : Digraph V) (r : V) (ψ_tilde : ℝ → ℝ) (T τ α_tilde : ℝ)
    (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  let L := epochStep G r T τ
  if t ≤ L then epochGenDiam G r T τ 0 v
  else
    let n := ⌊t / L⌋₊
    lyapEnergy G r ψ_tilde T τ α_tilde x v n *
      (1 - lyapTheta G r ψ_tilde T τ α_tilde x v n * (t - (n : ℝ) * L))

/-- Lyapunov functional `𝒲(t)` for `β = 0` (`Remark 4.8`, `\eqref{negder}`–`\eqref{2tau1}`). -/
noncomputable def lyapW (G : Digraph V) (r : V) (ψ_tilde : ℝ → ℝ) (T τ α_tilde : ℝ)
    (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  let L := epochStep G r T τ
  L * lyapE G r ψ_tilde T τ α_tilde x v t +
    baseContractionConst G r (radialSupNorm ψ_tilde) T τ α_tilde *
      ∫ u in (0 : ℝ)..secondOrderArgBound τ x v (t + L),
        (minInfluencePrefix ψ_tilde u) ^ G.ecc r

lemma lyapW_def (G : Digraph V) (r : V) (ψ_tilde : ℝ → ℝ) (T τ α_tilde : ℝ)
    (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    lyapW G r ψ_tilde T τ α_tilde x v t =
      epochStep G r T τ * lyapE G r ψ_tilde T τ α_tilde x v t +
        baseContractionConst G r (radialSupNorm ψ_tilde) T τ α_tilde *
          ∫ u in (0 : ℝ)..secondOrderArgBound τ x v (t + epochStep G r T τ),
            (minInfluencePrefix ψ_tilde u) ^ G.ecc r := by rfl

private lemma lyapE_eq_on_epoch {G : Digraph V} {r : V} {ψ_tilde : ℝ → ℝ}
    {T τ α_tilde : ℝ} (hT : 0 < T) (hτ_pos : 0 < τ)
    {x v : V → ℝ → EuclideanSpace ℝ (Fin d)}
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht1 : (n : ℝ) * epochStep G r T τ ≤ t) (ht2 : t ≤ ((n + 1 : ℕ) : ℝ) * epochStep G r T τ) :
    lyapE G r ψ_tilde T τ α_tilde x v t =
      lyapEnergy G r ψ_tilde T τ α_tilde x v n *
        (1 - lyapTheta G r ψ_tilde T τ α_tilde x v n * (t - (n : ℝ) * epochStep G r T τ)) := by
  have hS_pos := epochStep_pos G r hT.le hτ_pos
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hL_le_t : epochStep G r T τ ≤ t := by nlinarith
  rcases eq_or_lt_of_le hL_le_t with rfl | hgt
  · have hn_eq : n = 1 := by
      have : (n : ℝ) ≤ 1 := by nlinarith
      exact le_antisymm (by exact_mod_cast this) hn
    subst hn_eq
    simp [lyapE, lyapEnergy]
  · simp only [lyapE, not_le.mpr hgt, ↓reduceIte]
    rcases eq_or_lt_of_le ht2 with rfl | hlt
    · have hfl : ⌊((n + 1 : ℕ) : ℝ) * epochStep G r T τ / epochStep G r T τ⌋₊ = n + 1 := by
        rw [mul_div_cancel_right₀ _ hS_pos.ne']
        exact_mod_cast Nat.floor_natCast (n + 1)
      rw [hfl]
      have hθ :
          lyapTheta G r ψ_tilde T τ α_tilde x v (n + 1) *
            (((n + 1 : ℕ) : ℝ) * epochStep G r T τ -
              ((n + 1 : ℕ) : ℝ) * epochStep G r T τ) = 0 := by
        ring
      have hθn :
          lyapTheta G r ψ_tilde T τ α_tilde x v n *
            (((n + 1 : ℕ) : ℝ) * epochStep G r T τ - (n : ℝ) * epochStep G r T τ) =
          secondOrderContractionFactor G r ψ_tilde T τ 0 α_tilde x v n := by
        rw [lyapTheta_def]
        have hdiff : ((n + 1 : ℕ) : ℝ) * epochStep G r T τ - (n : ℝ) * epochStep G r T τ =
            epochStep G r T τ := by push_cast; ring
        rw [hdiff, div_mul_cancel₀ _ hS_pos.ne']
      rw [hθ, sub_zero, mul_one, hθn]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
      rfl
    · have hfl : ⌊t / epochStep G r T τ⌋₊ = n := by
        rw [Nat.floor_eq_iff (div_nonneg (by linarith) hS_pos.le)]
        refine ⟨(le_div_iff₀ hS_pos).mpr ht1, (div_lt_iff₀ hS_pos).mpr ?_⟩
        simpa [Nat.cast_add, Nat.cast_one] using hlt
      rw [hfl]

private lemma lyapE_mul_epochStep {G : Digraph V} {r : V} {ψ_tilde : ℝ → ℝ}
    {T τ α_tilde : ℝ} (hT : 0 < T) (hτ_pos : 0 < τ)
    {x v : V → ℝ → EuclideanSpace ℝ (Fin d)} {n : ℕ} (hn : 1 ≤ n) :
    lyapE G r ψ_tilde T τ α_tilde x v ((n : ℝ) * epochStep G r T τ) =
      lyapEnergy G r ψ_tilde T τ α_tilde x v n := by
  have hS_pos := epochStep_pos G r hT.le hτ_pos
  rw [lyapE_eq_on_epoch hT hτ_pos hn le_rfl (by push_cast; nlinarith)]
  simp

section ZeroBetaProofs

variable [Nontrivial V] {G : Digraph V} {r : V} (hroot : Digraph.IsRootedAt G r)
  {τ : ℝ} {τ_d : V → V → ℝ → ℝ} (hτ : IsBoundedDelayFamily τ τ_d)
  {ψ_tilde : ℝ → ℝ} (hψ_pos : ∀ s ≥ 0, 0 < ψ_tilde s)
  (hψ_bdd : ∃ M, ∀ s ≥ 0, |ψ_tilde s| ≤ M) (hψ_cont : ContinuousOn ψ_tilde (Set.Ici 0))
  {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
  {T α_tilde : ℝ} (hPE : IsPersistentlyExcited G α 0 T α_tilde)
  {x₀ v₀ x v : V → ℝ → EuclideanSpace ℝ (Fin d)}
  (hsol : IsSecondOrderAlignmentSol G α ψ_tilde τ τ_d x₀ v₀ x v)

include hroot hτ hψ_pos hψ_bdd hψ_cont hα_bdd hPE hsol

theorem lyapEnergy_nonneg (n : ℕ) : 0 ≤ lyapEnergy G r ψ_tilde T τ α_tilde x v n := by
  have hF0_nn : 0 ≤ epochGenDiam G r T τ 0 v := by
    rw [epochGenDiam_zero]
    exact windowGenDiam_nonneg (by linarith [hτ.delay_pos])
      fun k ↦ (hsol.continuousOn_vel k).mono fun _ hs ↦ hs.1
  induction n using Nat.twoStepInduction with
  | zero => exact hF0_nn
  | one => exact hF0_nn
  | more k _ ih1 =>
      have hΓ := secondOrderContractionFactor_mem_Ioo hroot hα_bdd hPE hτ.delay_pos hψ_pos hψ_bdd
        hψ_cont hsol.continuousOn_pos hsol.continuousOn_vel (k + 1)
      dsimp [lyapEnergy]
      exact mul_nonneg ih1 (by linarith [hΓ.2])

/-- Upper bound `F_n ≤ ℰ_n` for all `n : ℕ` (`\eqref{boundIn}` at epoch endpoints). -/
theorem epochGenDiam_le_lyapEnergy (n : ℕ) :
    epochGenDiam G r T τ n v ≤ lyapEnergy G r ψ_tilde T τ α_tilde x v n := by
  have hF0_nn : 0 ≤ epochGenDiam G r T τ 0 v := by
    rw [epochGenDiam_zero]
    exact windowGenDiam_nonneg (by linarith [hτ.delay_pos])
      fun k ↦ (hsol.continuousOn_vel k).mono fun _ hs ↦ hs.1
  induction n using Nat.twoStepInduction with
  | zero => exact le_rfl
  | one =>
      have hstep := secondOrder_epochGenDiam_succ_le_one_sub_mul hroot hτ hψ_pos hψ_bdd hψ_cont
        hα_bdd hPE hsol 0
      have hΓ := secondOrderContractionFactor_mem_Ioo hroot hα_bdd hPE hτ.delay_pos hψ_pos hψ_bdd
        hψ_cont hsol.continuousOn_pos hsol.continuousOn_vel 0
      dsimp [lyapEnergy]
      nlinarith [hΓ.1]
  | more k _ ih1 =>
      have hstep := secondOrder_epochGenDiam_succ_le_one_sub_mul hroot hτ hψ_pos hψ_bdd hψ_cont
        hα_bdd hPE hsol (k + 1)
      have hΓ := secondOrderContractionFactor_mem_Ioo hroot hα_bdd hPE hτ.delay_pos hψ_pos hψ_bdd
        hψ_cont hsol.continuousOn_pos hsol.continuousOn_vel (k + 1)
      dsimp [lyapEnergy]
      exact hstep.trans ((mul_le_mul_of_nonneg_left ih1
        (by linarith [hΓ.2] :
          0 ≤ 1 - secondOrderContractionFactor G r ψ_tilde T τ 0 α_tilde x v (k + 1))).trans_eq
        (mul_comm _ _))

private lemma lyapE_antitoneOn_epoch {n : ℕ} (hn : 1 ≤ n) {t₁ t₂ : ℝ}
    (ht1 : (n : ℝ) * epochStep G r T τ ≤ t₁) (h12 : t₁ ≤ t₂)
    (ht2 : t₂ ≤ ((n + 1 : ℕ) : ℝ) * epochStep G r T τ) :
    lyapE G r ψ_tilde T τ α_tilde x v t₂ ≤ lyapE G r ψ_tilde T τ α_tilde x v t₁ := by
  have hS_pos := epochStep_pos G r hPE.horizon_pos.le hτ.delay_pos
  have hΓ := secondOrderContractionFactor_mem_Ioo hroot hα_bdd hPE hτ.delay_pos hψ_pos hψ_bdd
    hψ_cont hsol.continuousOn_pos hsol.continuousOn_vel n
  have hEn := lyapEnergy_nonneg hroot hτ hψ_pos hψ_bdd hψ_cont hα_bdd hPE hsol n
  rw [lyapE_eq_on_epoch hPE.horizon_pos hτ.delay_pos hn (ht1.trans h12) ht2,
    lyapE_eq_on_epoch hPE.horizon_pos hτ.delay_pos hn ht1 (h12.trans ht2)]
  have hθ_nn : 0 ≤ lyapTheta G r ψ_tilde T τ α_tilde x v n :=
    div_nonneg hΓ.1.le hS_pos.le
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub_right h12 _) hθ_nn) 1) hEn

theorem lyapE_nonneg (t : ℝ) : 0 ≤ lyapE G r ψ_tilde T τ α_tilde x v t := by
  have hS_pos := epochStep_pos G r hPE.horizon_pos.le hτ.delay_pos
  have hF0_nn : 0 ≤ epochGenDiam G r T τ 0 v := by
    rw [epochGenDiam_zero]
    exact windowGenDiam_nonneg (by linarith [hτ.delay_pos])
      fun k ↦ (hsol.continuousOn_vel k).mono fun _ hs ↦ hs.1
  rcases le_or_gt t (epochStep G r T τ) with hle | hgt
  · simp only [lyapE, hle, ↓reduceIte]
    exact hF0_nn
  · let n := ⌊t / epochStep G r T τ⌋₊
    have hn1 : 1 ≤ n := by
      dsimp [n]
      rw [Nat.one_le_floor_iff]
      exact ((one_lt_div hS_pos).mpr hgt).le
    have h1 : (n : ℝ) * epochStep G r T τ ≤ t :=
      (le_div_iff₀ hS_pos).mp (Nat.floor_le (div_nonneg (by linarith [hS_pos]) hS_pos.le))
    have h2 : t ≤ ((n + 1 : ℕ) : ℝ) * epochStep G r T τ := by
      have hlt : t / epochStep G r T τ < ((n + 1 : ℕ) : ℝ) := by
        dsimp [n]; push_cast; exact Nat.lt_floor_add_one _
      exact ((div_lt_iff₀ hS_pos).mp hlt).le
    calc
      (0 : ℝ) ≤ lyapEnergy G r ψ_tilde T τ α_tilde x v (n + 1) :=
        lyapEnergy_nonneg hroot hτ hψ_pos hψ_bdd hψ_cont hα_bdd hPE hsol (n + 1)
      _ = lyapE G r ψ_tilde T τ α_tilde x v (((n + 1 : ℕ) : ℝ) * epochStep G r T τ) :=
        (lyapE_mul_epochStep hPE.horizon_pos hτ.delay_pos (by omega)).symm
      _ ≤ lyapE G r ψ_tilde T τ α_tilde x v t :=
        lyapE_antitoneOn_epoch hroot hτ hψ_pos hψ_bdd hψ_cont hα_bdd hPE hsol hn1 h1 h2 le_rfl

/-- Monotonicity of `lyapW` across an epoch `[n L, (n + 1) L]` (`n ≥ 1`) (`\eqref{negder}`). -/
theorem lyapW_antitoneOn_epoch {n : ℕ} (hn : 1 ≤ n) {t₁ t₂ : ℝ}
    (ht1 : (n : ℝ) * epochStep G r T τ ≤ t₁) (h12 : t₁ ≤ t₂)
    (ht2 : t₂ ≤ ((n + 1 : ℕ) : ℝ) * epochStep G r T τ) :
    lyapW G r ψ_tilde T τ α_tilde x v t₂ ≤ lyapW G r ψ_tilde T τ α_tilde x v t₁ := by
  have hT := hPE.horizon_pos
  have hτ_pos := hτ.delay_pos
  have hS_pos := epochStep_pos G r hT.le hτ_pos
  have hC_pos := baseContractionConst_pos G r (radialSupNorm ψ_tilde) T τ hPE.alpha_tilde_pos
  have hψ_nn : ∀ s ≥ 0, 0 ≤ ψ_tilde s := fun s hs ↦ (hψ_pos s hs).le
  let L := epochStep G r T τ
  let u₁ := secondOrderArgBound τ x v (t₁ + L)
  let u₂ := secondOrderArgBound τ x v (t₂ + L)
  have ht1_nn : 0 ≤ t₁ := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hu1_nn : 0 ≤ u₁ := secondOrderArgBound_nonneg hτ_pos.le hsol.continuousOn_pos
    hsol.continuousOn_vel (by linarith)
  have hu2_nn : 0 ≤ u₂ := secondOrderArgBound_nonneg hτ_pos.le hsol.continuousOn_pos
    hsol.continuousOn_vel (by linarith)
  have hu12 : u₁ ≤ u₂ := by
    dsimp [u₁, u₂]
    rw [secondOrderArgBound_def, secondOrderArgBound_def]
    linarith [monotoneOn_maxPosDiam hsol.continuousOn_pos
      (by rw [Set.mem_Ici]; linarith) (by rw [Set.mem_Ici]; linarith)
      (by linarith : t₁ + L ≤ t₂ + L)]
  have hint_cont : ContinuousOn (fun u ↦ (minInfluencePrefix ψ_tilde u) ^ G.ecc r) (Set.Ici 0) :=
    (continuousOn_minInfluencePrefix hψ_cont).pow (G.ecc r)
  have hadj :
      (∫ u in (0 : ℝ)..u₂, (minInfluencePrefix ψ_tilde u) ^ G.ecc r) -
        (∫ u in (0 : ℝ)..u₁, (minInfluencePrefix ψ_tilde u) ^ G.ecc r) =
        ∫ u in u₁..u₂, (minInfluencePrefix ψ_tilde u) ^ G.ecc r :=
    sub_eq_iff_eq_add'.mpr
      (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_Ici_zb hint_cont le_rfl hu1_nn)
        (intervalIntegrable_Ici_zb hint_cont hu1_nn hu12)).symm
  let Φ_n := secondOrderAuxPhi ψ_tilde τ x v (epochRight G r T τ (n + 1))
  have hΦ_nn : 0 ≤ Φ_n :=
    (secondOrderAuxPhi_pos hψ_pos hψ_cont hτ_pos.le hsol.continuousOn_pos hsol.continuousOn_vel
      (by linarith [epochRight_nonneg G r hT.le hτ_pos (n + 1)])).le
  have hΦ_le : ∀ u ∈ Set.Icc u₁ u₂,
      (minInfluencePrefix ψ_tilde u) ^ G.ecc r ≤ Φ_n ^ G.ecc r := by
    intro u hu
    refine pow_le_pow_left₀
      (minInfluencePrefix_pos hψ_pos hψ_cont (hu1_nn.trans hu.1)).le ?_ (G.ecc r)
    have hrt_le : epochRight G r T τ (n + 1) ≤ t₁ + L := by
      rw [epochRight_def]
      dsimp [L] at ht1 ⊢
      push_cast
      linarith
    have hle_arg : secondOrderArgBound τ x v (epochRight G r T τ (n + 1)) ≤ u := by
      rw [secondOrderArgBound_def]
      have hmax := monotoneOn_maxPosDiam hsol.continuousOn_pos
        (by rw [Set.mem_Ici]; linarith [epochRight_nonneg G r hT.le hτ_pos (n + 1)])
        (by rw [Set.mem_Ici]; linarith) hrt_le
      have hu1' : τ * initNormBound τ v + initOscBound τ x + maxPosDiam τ x (t₁ + L) ≤ u := by
        simpa [u₁, secondOrderArgBound_def] using hu.1
      linarith
    dsimp [Φ_n]
    rw [secondOrderAuxPhi_def]
    exact antitoneOn_minInfluencePrefix hψ_cont
      (secondOrderArgBound_nonneg hτ_pos.le hsol.continuousOn_pos hsol.continuousOn_vel
        (by linarith [epochRight_nonneg G r hT.le hτ_pos (n + 1)]))
      (hu1_nn.trans hu.1) hle_arg
  have hint_ub :
      (∫ u in u₁..u₂, (minInfluencePrefix ψ_tilde u) ^ G.ecc r) ≤
        Φ_n ^ G.ecc r * (u₂ - u₁) := by
    have hmono := intervalIntegral.integral_mono_on hu12
      (intervalIntegrable_Ici_zb hint_cont hu1_nn hu12) intervalIntegrable_const hΦ_le
    simpa [mul_comm] using hmono
  have hu_diff : u₂ - u₁ ≤ ∫ s in (t₁ + L)..(t₂ + L), solDiam v s := by
    dsimp [u₁, u₂]
    rw [secondOrderArgBound_def, secondOrderArgBound_def]
    linarith [maxPosDiam_sub_le_integral_velDiam hsol hτ_pos.le (by linarith : 0 ≤ t₁ + L)
      (by linarith : t₁ + L ≤ t₂ + L)]
  have hdV_ub : (∫ s in (t₁ + L)..(t₂ + L), solDiam v s) ≤
      lyapEnergy G r ψ_tilde T τ α_tilde x v n * (t₂ - t₁) := by
    have hmono := intervalIntegral.integral_mono_on (by linarith : t₁ + L ≤ t₂ + L)
      (intervalIntegrable_Ici_zb (ContinuousOn.solDiam hsol.continuousOn_vel)
        (by linarith) (by linarith))
      intervalIntegrable_const fun s hs ↦ by
        have hs_ge : epochLeft G r T τ n ≤ s := by
          rw [epochLeft_def, epochRight_def]; dsimp [L] at ht1 hs ⊢; linarith [hs.1, hτ_pos]
        exact (secondOrder_velDiam_le_epochGenDiam hτ hψ_nn hψ_cont hα_bdd hsol r
          hT.le n hs_ge).trans
          (epochGenDiam_le_lyapEnergy hroot hτ hψ_pos hψ_bdd hψ_cont hα_bdd hPE hsol n)
    simpa [show (t₂ + L) - (t₁ + L) = t₂ - t₁ by ring, mul_comm] using hmono
  have hE_diff :
      L * (lyapE G r ψ_tilde T τ α_tilde x v t₂ - lyapE G r ψ_tilde T τ α_tilde x v t₁) =
        -lyapEnergy G r ψ_tilde T τ α_tilde x v n *
          (baseContractionConst G r (radialSupNorm ψ_tilde) T τ α_tilde * Φ_n ^ G.ecc r) *
          (t₂ - t₁) := by
    rw [lyapE_eq_on_epoch hT hτ_pos hn (ht1.trans h12) ht2,
      lyapE_eq_on_epoch hT hτ_pos hn ht1 (h12.trans ht2), lyapTheta_def,
      secondOrderContractionFactor_zero_beta]
    dsimp [L, Φ_n]
    have hS_ne : epochStep G r T τ ≠ 0 := hS_pos.ne'
    field_simp
    ring
  have hΦ_pow_nn : 0 ≤ Φ_n ^ G.ecc r := pow_nonneg hΦ_nn (G.ecc r)
  rw [lyapW_def, lyapW_def]
  dsimp [L, u₁, u₂] at hadj hint_ub hu_diff hdV_ub hE_diff ⊢
  have h1 :
      baseContractionConst G r (radialSupNorm ψ_tilde) T τ α_tilde *
        ((∫ u in (0 : ℝ)..secondOrderArgBound τ x v (t₂ + epochStep G r T τ),
            (minInfluencePrefix ψ_tilde u) ^ G.ecc r) -
          ∫ u in (0 : ℝ)..secondOrderArgBound τ x v (t₁ + epochStep G r T τ),
            (minInfluencePrefix ψ_tilde u) ^ G.ecc r) ≤
        lyapEnergy G r ψ_tilde T τ α_tilde x v n *
          (baseContractionConst G r (radialSupNorm ψ_tilde) T τ α_tilde * Φ_n ^ G.ecc r) *
          (t₂ - t₁) := by
    calc
      baseContractionConst G r (radialSupNorm ψ_tilde) T τ α_tilde *
          ((∫ u in (0 : ℝ)..secondOrderArgBound τ x v (t₂ + epochStep G r T τ),
              (minInfluencePrefix ψ_tilde u) ^ G.ecc r) -
            ∫ u in (0 : ℝ)..secondOrderArgBound τ x v (t₁ + epochStep G r T τ),
              (minInfluencePrefix ψ_tilde u) ^ G.ecc r)
        = baseContractionConst G r (radialSupNorm ψ_tilde) T τ α_tilde *
            ∫ u in secondOrderArgBound τ x v (t₁ + epochStep G r T τ)..
              secondOrderArgBound τ x v (t₂ + epochStep G r T τ),
              (minInfluencePrefix ψ_tilde u) ^ G.ecc r := by rw [hadj]
      _ ≤ baseContractionConst G r (radialSupNorm ψ_tilde) T τ α_tilde *
            (Φ_n ^ G.ecc r *
              (secondOrderArgBound τ x v (t₂ + epochStep G r T τ) -
                secondOrderArgBound τ x v (t₁ + epochStep G r T τ))) :=
            mul_le_mul_of_nonneg_left hint_ub hC_pos.le
      _ ≤ baseContractionConst G r (radialSupNorm ψ_tilde) T τ α_tilde *
            (Φ_n ^ G.ecc r *
              (lyapEnergy G r ψ_tilde T τ α_tilde x v n * (t₂ - t₁))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hu_diff.trans hdV_ub) hΦ_pow_nn) hC_pos.le
      _ = lyapEnergy G r ψ_tilde T τ α_tilde x v n *
            (baseContractionConst G r (radialSupNorm ψ_tilde) T τ α_tilde * Φ_n ^ G.ecc r) *
            (t₂ - t₁) := by ring
  linarith [hE_diff, h1]

/-- Global decay `𝒲(t) ≤ 𝒲(γ_r (T + τ) + τ)` for all `t ≥ γ_r (T + τ) + τ` (`\eqref{2tau1}`). -/
theorem lyapW_le_lyapW_epochStep {t : ℝ} (ht : epochStep G r T τ ≤ t) :
    lyapW G r ψ_tilde T τ α_tilde x v t ≤
      lyapW G r ψ_tilde T τ α_tilde x v (epochStep G r T τ) := by
  have hS_pos := epochStep_pos G r hPE.horizon_pos.le hτ.delay_pos
  let n := ⌊t / epochStep G r T τ⌋₊
  have hn1 : 1 ≤ n := by
    dsimp [n]
    rw [Nat.one_le_floor_iff]
    exact (one_le_div hS_pos).mpr ht
  have h_epoch : ∀ k : ℕ, 1 ≤ k →
      lyapW G r ψ_tilde T τ α_tilde x v ((k : ℝ) * epochStep G r T τ) ≤
        lyapW G r ψ_tilde T τ α_tilde x v (epochStep G r T τ) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
        have hstep := lyapW_antitoneOn_epoch hroot hτ hψ_pos hψ_bdd hψ_cont hα_bdd hPE hsol hm
          le_rfl (by push_cast; linarith [hS_pos]) le_rfl
        exact hstep.trans ih
  have h1 : (n : ℝ) * epochStep G r T τ ≤ t :=
    (le_div_iff₀ hS_pos).mp (Nat.floor_le (div_nonneg (by linarith [hS_pos]) hS_pos.le))
  have h2 : t ≤ ((n + 1 : ℕ) : ℝ) * epochStep G r T τ := by
    have hlt : t / epochStep G r T τ < ((n + 1 : ℕ) : ℝ) := by
      dsimp [n]; push_cast; exact Nat.lt_floor_add_one _
    exact ((div_lt_iff₀ hS_pos).mp hlt).le
  exact (
    lyapW_antitoneOn_epoch hroot hτ hψ_pos hψ_bdd hψ_cont hα_bdd hPE hsol hn1 le_rfl h1 h2).trans
    (h_epoch n hn1)

/-- Uniform position diameter bound for `β = 0` under the weaker divergence condition
`∫_0^∞ (min_{r ∈ [0, t]} ψ̃(r))^{γ_r} dt = +∞` (`\eqref{infint2}`). -/
theorem secondOrder_posDiam_bdd_of_zero_beta_integral_tendsto
    (h_int_div : Tendsto (fun t : ℝ ↦
      ∫ u in (0 : ℝ)..t, (minInfluencePrefix ψ_tilde u) ^ G.ecc r) atTop atTop) :
    ∃ d_star > 0, ∀ t ≥ -τ, solDiam x t ≤ d_star := by
  have hT := hPE.horizon_pos
  have hτ_pos := hτ.delay_pos
  have hS_pos := epochStep_pos G r hT.le hτ_pos
  have hC_pos := baseContractionConst_pos G r (radialSupNorm ψ_tilde) T τ hPE.alpha_tilde_pos
  let B : ℝ := lyapW G r ψ_tilde T τ α_tilde x v (epochStep G r T τ) /
    baseContractionConst G r (radialSupNorm ψ_tilde) T τ α_tilde
  have hint_ub : ∀ t ≥ epochStep G r T τ,
      (∫ u in (0 : ℝ)..secondOrderArgBound τ x v (t + epochStep G r T τ),
        (minInfluencePrefix ψ_tilde u) ^ G.ecc r) ≤ B := by
    intro t ht
    have hW := lyapW_le_lyapW_epochStep hroot hτ hψ_pos hψ_bdd hψ_cont hα_bdd hPE hsol ht
    have hE_nn := lyapE_nonneg hroot hτ hψ_pos hψ_bdd hψ_cont hα_bdd hPE hsol t
    rw [lyapW_def] at hW
    have hprod :
        baseContractionConst G r (radialSupNorm ψ_tilde) T τ α_tilde *
          (∫ u in (0 : ℝ)..secondOrderArgBound τ x v (t + epochStep G r T τ),
            (minInfluencePrefix ψ_tilde u) ^ G.ecc r) ≤
          lyapW G r ψ_tilde T τ α_tilde x v (epochStep G r T τ) := by nlinarith
    exact (le_div_iff₀' hC_pos).mpr hprod
  obtain ⟨R₀, hR₀⟩ := tendsto_atTop_atTop.mp h_int_div (B + 1)
  let d_star : ℝ := max R₀ (maxPosDiam τ x (2 * epochStep G r T τ)) + 1
  have hd_pos : 0 < d_star := by
    have hmax_nn := maxPosDiam_nonneg hsol.continuousOn_pos
      (by linarith : -τ ≤ 2 * epochStep G r T τ)
    dsimp [d_star]
    linarith [le_max_right R₀ (maxPosDiam τ x (2 * epochStep G r T τ))]
  refine ⟨d_star, hd_pos, fun t ht ↦ ?_⟩
  rcases le_or_gt t (2 * epochStep G r T τ) with hle | hgt
  · have h1 := solDiam_le_maxPosDiam hsol.continuousOn_pos ⟨ht, hle⟩
    dsimp [d_star]
    linarith [le_max_right R₀ (maxPosDiam τ x (2 * epochStep G r T τ))]
  · by_contra hnot
    push Not at hnot
    let t' : ℝ := t - epochStep G r T τ
    have ht'_ge : epochStep G r T τ ≤ t' := by dsimp [t']; linarith
    have ht'_add : t' + epochStep G r T τ = t := by dsimp [t']; ring
    have harg_ge_R₀ : R₀ ≤ secondOrderArgBound τ x v (t' + epochStep G r T τ) := by
      rw [ht'_add, secondOrderArgBound_def]
      have hC0_nn := initNormBound_nonneg hτ_pos.le
        fun k ↦ (hsol.continuousOn_vel k).mono fun _ hs ↦ hs.1
      have hM0_nn := initOscBound_nonneg hτ_pos.le
        fun k ↦ (hsol.continuousOn_pos k).mono fun _ hs ↦ hs.1
      have hd_le := solDiam_le_maxPosDiam hsol.continuousOn_pos ⟨ht, le_rfl⟩
      have hR_le : R₀ ≤ d_star := by
        dsimp [d_star]; linarith [le_max_left R₀ (maxPosDiam τ x (2 * epochStep G r T τ))]
      nlinarith
    linarith [hR₀ _ harg_ge_R₀, hint_ub t' ht'_ge]

/-- Exponential velocity diameter decay for `β = 0` once `solDiam x` is uniformly bounded by `d^*`
(`Remark 4.8`, `\eqref{F_neq}`). -/
theorem secondOrder_velDiam_le_exp_decay_of_zero_beta {d_star : ℝ}
    (hd_pos : 0 < d_star) (hd_ub : ∀ t ≥ -τ, solDiam x t ≤ d_star) {t : ℝ} (ht : 0 ≤ t) :
    let phi_hat := minInfluencePrefix ψ_tilde (τ * initNormBound τ v + initOscBound τ x + d_star)
    let gamma_hat := baseContractionConst G r (radialSupNorm ψ_tilde) T τ α_tilde *
      phi_hat ^ G.ecc r
    solDiam v t ≤
      Real.exp (-(1 / epochStep G r T τ) * Real.log (1 / (1 - gamma_hat)) *
        (t - epochStep G r T τ)) * epochGenDiam G r T τ 0 v := by
  intro phi_hat gamma_hat
  have _ := hd_pos
  have hT := hPE.horizon_pos
  have hτ_pos := hτ.delay_pos
  have hψ_nn : ∀ s ≥ 0, 0 ≤ ψ_tilde s := fun s hs ↦ (hψ_pos s hs).le
  have hC0_nn := initNormBound_nonneg hτ_pos.le
    fun k ↦ (hsol.continuousOn_vel k).mono fun _ hs ↦ hs.1
  have hM0_nn := initOscBound_nonneg hτ_pos.le
    fun k ↦ (hsol.continuousOn_pos k).mono fun _ hs ↦ hs.1
  let R_star : ℝ := τ * initNormBound τ v + initOscBound τ x + d_star
  have hR_nn : 0 ≤ R_star := by dsimp [R_star]; nlinarith
  have hphi_pos : 0 < phi_hat := minInfluencePrefix_pos hψ_pos hψ_cont hR_nn
  have hphi_le_K : phi_hat ≤ radialSupNorm ψ_tilde :=
    minInfluencePrefix_le_radialSupNorm hψ_bdd hψ_cont hR_nn
  have hΓ_hat_mem : gamma_hat ∈ Set.Ioo (0 : ℝ) 1 := by
    have h0 := epochContractionFactor_mem_Ioo hroot hα_bdd hPE hτ_pos hphi_pos hphi_le_K 0
    have heq : epochContractionFactor G r (radialSupNorm ψ_tilde) T τ 0 α_tilde phi_hat 0 =
        gamma_hat := by
      rw [epochContractionFactor_eq_baseContractionConst_mul, Real.rpow_zero, div_one]
    rwa [heq] at h0
  have hstep_const : ∀ k : ℕ, epochGenDiam G r T τ (k + 1) v ≤
      (1 - gamma_hat) * epochGenDiam G r T τ k v := by
    intro k
    have hstep := secondOrder_epochGenDiam_succ_le_one_sub_mul hroot hτ hψ_pos hψ_bdd hψ_cont
      hα_bdd hPE hsol k
    have hrt_ge : -τ ≤ epochRight G r T τ (k + 1) := by
      linarith [epochRight_nonneg G r hT.le hτ_pos (k + 1)]
    have harg_le : secondOrderArgBound τ x v (epochRight G r T τ (k + 1)) ≤ R_star := by
      rw [secondOrderArgBound_def]
      have hmax := (maxPosDiam_le_iff hsol.continuousOn_pos hrt_ge).mpr
        fun s hs ↦ hd_ub s hs.1
      dsimp [R_star]
      linarith
    have hphi_le : phi_hat ≤ secondOrderAuxPhi ψ_tilde τ x v (epochRight G r T τ (k + 1)) := by
      dsimp [phi_hat]
      rw [secondOrderAuxPhi_def]
      exact antitoneOn_minInfluencePrefix hψ_cont
        (secondOrderArgBound_nonneg hτ_pos.le hsol.continuousOn_pos hsol.continuousOn_vel hrt_ge)
        hR_nn harg_le
    have hΓ_le : gamma_hat ≤ secondOrderContractionFactor G r ψ_tilde T τ 0 α_tilde x v k := by
      rw [secondOrderContractionFactor_zero_beta]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hphi_pos.le hphi_le _)
        (baseContractionConst_pos G r (radialSupNorm ψ_tilde) T τ hPE.alpha_tilde_pos).le
    have hFk_nn : 0 ≤ epochGenDiam G r T τ k v := by
      rw [epochGenDiam_def]
      exact windowGenDiam_nonneg (epochLeft_le_epochRight G r T hτ_pos.le k)
        fun j ↦ (hsol.continuousOn_vel j).mono fun _ hs ↦ by
          rw [Set.mem_Ici]
          linarith [hs.1, epochLeft_def G r T τ k, epochRight_nonneg G r hT.le hτ_pos k]
    exact hstep.trans (mul_le_mul_of_nonneg_right (by linarith) hFk_nn)
  exact solDiam_le_exp_decay_of_const_contraction hsol.velocitySol hτ_pos
    (fun i' j' _ hξ ↦ hτ.mem_Icc i' j' hξ)
    (fun i' j' T₁ _ ↦
      (integrableOn_secondOrderCommRate hα_bdd hτ hψ_cont
        hsol.continuousOn_pos i' j' T₁).const_mul _)
    (fun i' j' ↦ by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.Ioi_subset_Ici_self
        (hα_bdd.ae_mem_Icc_Ici i' j')] with s hs
      rw [mul_nonneg_iff]
      left
      refine ⟨Digraph.adjIndicator_nonneg G i' j', ?_⟩
      rw [secondOrderCommRate_def]
      have hN : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := card_sub_one_pos_zb
      exact mul_nonneg (mul_nonneg (one_div_nonneg.mpr hN.le) hs.1)
        (hψ_nn _ (norm_nonneg _)))
    G r hT.le hΓ_hat_mem hstep_const ht

/-- **Remark 4.8 (`\label{beta=0}`, `arXiv:2608.27263v1`): Unconditional exponential flocking for
`β = 0` under the weaker integral condition `\eqref{infint2}`.** -/
theorem exhibitsAsymptoticFlocking_of_zero_beta_integral_tendsto
    (h_int_div : Tendsto (fun t : ℝ ↦
      ∫ u in (0 : ℝ)..t, (minInfluencePrefix ψ_tilde u) ^ G.ecc r) atTop atTop) :
    ExhibitsAsymptoticFlocking τ x v := by
  obtain ⟨d_star, hd_pos, hd_ub⟩ := secondOrder_posDiam_bdd_of_zero_beta_integral_tendsto hroot hτ
    hψ_pos hψ_bdd hψ_cont hα_bdd hPE hsol h_int_div
  rw [exhibitsAsymptoticFlocking_iff]
  refine ⟨⟨d_star, hd_pos, hd_ub⟩, ?_⟩
  have hT := hPE.horizon_pos
  have hτ_pos := hτ.delay_pos
  have hS_pos := epochStep_pos G r hT.le hτ_pos
  have hC0_nn := initNormBound_nonneg hτ_pos.le
    fun k ↦ (hsol.continuousOn_vel k).mono fun _ hs ↦ hs.1
  have hM0_nn := initOscBound_nonneg hτ_pos.le
    fun k ↦ (hsol.continuousOn_pos k).mono fun _ hs ↦ hs.1
  let R_star : ℝ := τ * initNormBound τ v + initOscBound τ x + d_star
  have hR_nn : 0 ≤ R_star := by dsimp [R_star]; nlinarith
  let phi_hat := minInfluencePrefix ψ_tilde R_star
  let gamma_hat := baseContractionConst G r (radialSupNorm ψ_tilde) T τ α_tilde *
    phi_hat ^ G.ecc r
  have hphi_pos : 0 < phi_hat := minInfluencePrefix_pos hψ_pos hψ_cont hR_nn
  have hphi_le_K : phi_hat ≤ radialSupNorm ψ_tilde :=
    minInfluencePrefix_le_radialSupNorm hψ_bdd hψ_cont hR_nn
  have hΓ_hat_mem : gamma_hat ∈ Set.Ioo (0 : ℝ) 1 := by
    have h0 := epochContractionFactor_mem_Ioo hroot hα_bdd hPE hτ_pos hphi_pos hphi_le_K 0
    have heq : epochContractionFactor G r (radialSupNorm ψ_tilde) T τ 0 α_tilde phi_hat 0 =
        gamma_hat := by
      rw [epochContractionFactor_eq_baseContractionConst_mul, Real.rpow_zero, div_one]
    rwa [heq] at h0
  have h1Γ_pos : 0 < 1 - gamma_hat := sub_pos.mpr hΓ_hat_mem.2
  have h1Γ_lt1 : 1 - gamma_hat < 1 := by linarith [hΓ_hat_mem.1]
  have hlog_pos : 0 < Real.log (1 / (1 - gamma_hat)) := by
    rw [one_div, Real.log_inv, neg_pos]
    exact Real.log_neg h1Γ_pos h1Γ_lt1
  have hrate_pos : 0 < (1 / epochStep G r T τ) * Real.log (1 / (1 - gamma_hat)) :=
    mul_pos (one_div_pos.mpr hS_pos) hlog_pos
  have hF0_nn : 0 ≤ epochGenDiam G r T τ 0 v := by
    rw [epochGenDiam_zero]
    exact windowGenDiam_nonneg (by linarith)
      fun k ↦ (hsol.continuousOn_vel k).mono fun _ hs ↦ hs.1
  have hupper :
      Tendsto (fun t : ℝ ↦
        Real.exp (-(1 / epochStep G r T τ) * Real.log (1 / (1 - gamma_hat)) *
          (t - epochStep G r T τ)) * epochGenDiam G r T τ 0 v) atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ ↦
        ((1 / epochStep G r T τ) * Real.log (1 / (1 - gamma_hat))) *
          (t - epochStep G r T τ)) atTop atTop :=
      Tendsto.const_mul_atTop hrate_pos (tendsto_id.atTop_add (tendsto_const_nhds))
    have harg : Tendsto (fun t : ℝ ↦
        -(1 / epochStep G r T τ) * Real.log (1 / (1 - gamma_hat)) *
          (t - epochStep G r T τ)) atTop atBot := by
      have heq :
          (fun t : ℝ ↦ -(1 / epochStep G r T τ) * Real.log (1 / (1 - gamma_hat)) *
            (t - epochStep G r T τ)) =
            fun t : ℝ ↦ -(((1 / epochStep G r T τ) * Real.log (1 / (1 - gamma_hat))) *
              (t - epochStep G r T τ)) := by
        ext t
        ring
      rw [heq]
      exact tendsto_neg_atTop_atBot.comp h1
    have hexp :
        Tendsto (fun t : ℝ ↦
          Real.exp (-(1 / epochStep G r T τ) * Real.log (1 / (1 - gamma_hat)) *
            (t - epochStep G r T τ))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp harg
    simpa only [zero_mul] using hexp.mul_const (epochGenDiam G r T τ 0 v)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun t ↦ solDiam_nonneg v t)
    (Eventually.mono (eventually_ge_atTop (0 : ℝ)) fun t ht ↦
      secondOrder_velDiam_le_exp_decay_of_zero_beta hroot hτ hψ_pos hψ_bdd hψ_cont hα_bdd hPE
        hsol hd_pos hd_ub ht)

end ZeroBetaProofs

end ZeroBetaLyapunov

end DelayedAlignment

end Papers.arxiv_2608_27263
