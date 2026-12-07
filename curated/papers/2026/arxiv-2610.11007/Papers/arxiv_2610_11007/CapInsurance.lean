module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zexuan Liu, Yuning Yang, Tiancheng Zhao,
   "Curating Always-Loaded Context for LLM Agents: A Capacitated Assortment Model with Censored
   Feedback", arXiv:2610.11007 (v1), https://arxiv.org/abs/2610.11007. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2610_11007.Sharpness
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Token-Price Envelope Bound and Cap Insurance

Formalizes the uncapped optimal value function $R^\star_\mu$, the token-price envelope bound
(Lemma A.8), and token-budget cap insurance against underestimated and overestimated token prices
(Corollary A.9) from Appendix A.3 of Zexuan Liu, Yuning Yang, and Tiancheng Zhao, *Curating
Always-Loaded Context for LLM Agents: A Capacitated Assortment Model with Censored Feedback*
(`arXiv:2610.11007v1`), under standard Lean axioms.

## Main declarations

- `uncappedOptValue`: uncapped optimal value $R^\star_\mu = \max_{S \subseteq [N]} R_\mu(S)$.
- `SharedDilutionModel.envelope_bound_of_bddAbove`, `SharedDilutionModel.envelope_bound`:
  $R^\star_\kappa - R^\star_\mu \le a_g \ln(\mu / \kappa)$ for $0 < \kappa \le \mu$.
- `SharedDilutionModel.cap_insurance_underestimate`,
  `SharedDilutionModel.cap_insurance_underestimate_pos`,
  `SharedDilutionModel.cap_insurance_underestimate_unified`,
  `SharedDilutionModel.cap_insurance_underestimate_tight`: cap-insurance bounds when
  $\hat\kappa \le \kappa$ and $B \ge a_g / \kappa$.
- `SharedDilutionModel.cap_insurance_overestimate_cost`,
  `SharedDilutionModel.cap_insurance_overestimate_uncapped`,
  `SharedDilutionModel.cap_insurance_overestimate_loss`: slack cap and loss bound when
  $\hat\kappa \ge \kappa$ and $B \ge a_g / \kappa$.
- `SharedDilutionModel.uncapped_underestimate_loss`: unbounded-loss scaling $a_g(\kappa/\hat\kappa
  - 1)$ when no cap is imposed and $0 < \hat\kappa \le \kappa$.

## Source correspondence

- Token-price envelope bound and cap insurance: Appendix A.3 (`\label{app:sharp}`,
  `\label{lem:envelope}`, `\label{cor:insure}`).
-/

@[expose] public section

namespace Papers.arxiv_2610_11007

/-! ### Uncapped Optimal Value -/

/-- Uncapped optimal value $R^\star_\mu = \max_{S \subseteq [N]} R_\mu(S)$ at price $\mu$. -/
noncomputable def uncappedOptValue (M : SharedDilutionModel) (N : ℕ) (μ : ℝ) : ℝ :=
  sSup ((M.toAssortmentModel.netValueAt μ) '' {S : Finset ℕ | S ⊆ pool N})

/-- Definitional unfolding lemma for `uncappedOptValue`. -/
theorem uncappedOptValue_def (M : SharedDilutionModel) (N : ℕ) (μ : ℝ) :
    uncappedOptValue M N μ =
      sSup ((M.toAssortmentModel.netValueAt μ) '' {S : Finset ℕ | S ⊆ pool N}) := rfl

private theorem bddAbove_image_netValueAt (M : SharedDilutionModel) (N : ℕ) (μ : ℝ) :
    BddAbove ((M.toAssortmentModel.netValueAt μ) '' {S : Finset ℕ | S ⊆ pool N}) := by
  rw [show {S : Finset ℕ | S ⊆ pool N} = ↑(pool N).powerset from by ext S; simp]
  exact ((pool N).powerset.finite_toSet.image _).bddAbove

/-- Every subset of `pool N` has net value at most $R^\star_\mu$. -/
theorem netValueAt_le_uncappedOptValue (M : SharedDilutionModel) {N : ℕ} {S : Finset ℕ}
    (hS : S ⊆ pool N) (μ : ℝ) : M.toAssortmentModel.netValueAt μ S ≤ uncappedOptValue M N μ :=
  le_csSup (bddAbove_image_netValueAt M N μ) ⟨S, hS, rfl⟩

/-- Uncapped optimal value $R^\star_\mu$ is always nonnegative. -/
theorem nonneg_uncappedOptValue (M : SharedDilutionModel) (N : ℕ) (μ : ℝ) :
    0 ≤ uncappedOptValue M N μ :=
  (show M.toAssortmentModel.netValueAt μ ∅ = 0 by simp [AssortmentModel.netValueAt_def]) ▸
    netValueAt_le_uncappedOptValue M (Finset.empty_subset _) μ

/-- An uncapped optimal file at price $\mu$ attains $R^\star_\mu$. -/
theorem uncappedOptValue_eq_of_isUncappedOptimalFileAt (M : SharedDilutionModel) {N : ℕ}
    {μ : ℝ} {S : Finset ℕ} (hOpt : M.toAssortmentModel.IsUncappedOptimalFileAt μ N S) :
    uncappedOptValue M N μ = M.toAssortmentModel.netValueAt μ S :=
  le_antisymm
    (csSup_le ⟨M.toAssortmentModel.netValueAt μ ∅, ⟨∅, Finset.empty_subset _, rfl⟩⟩
      (by rintro x ⟨S', hS', rfl⟩; exact hOpt.2 S' hS'))
    (netValueAt_le_uncappedOptValue M hOpt.1 μ)

/-- For every pool horizon $N$ and price $\mu$, some uncapped optimal file attains $R^\star_\mu$. -/
theorem exists_uncappedOptValue_attained (M : SharedDilutionModel) (N : ℕ) (μ : ℝ) :
    ∃ S, M.toAssortmentModel.IsUncappedOptimalFileAt μ N S ∧
      uncappedOptValue M N μ = M.toAssortmentModel.netValueAt μ S := by
  obtain ⟨S, hOpt, _⟩ :=
    exists_isUncappedOptimalFile M.tokenCost M.toAssortmentModel.itemValue M.compliance μ N
  exact ⟨S, hOpt, uncappedOptValue_eq_of_isUncappedOptimalFileAt M hOpt⟩

namespace SharedDilutionModel

/-! ### Envelope Bound -/

private theorem uncappedOptValue_sub_le_step (M : SharedDilutionModel)
    (hBdd : BddAbove M.sharpCapacityTermSet) (N : ℕ) {μ₁ μ₂ : ℝ} (hMu₁ : 0 < μ₁)
    (hLe : μ₁ ≤ μ₂) :
    uncappedOptValue M N μ₁ - uncappedOptValue M N μ₂ ≤ M.sharpCostBound * (μ₂ / μ₁ - 1) := by
  obtain ⟨S₁, hOpt₁, hEq₁⟩ := exists_uncappedOptValue_attained M N μ₁
  have hLe₂ := netValueAt_le_uncappedOptValue M hOpt₁.1 μ₂
  have hRel : M.toAssortmentModel.netValueAt μ₁ S₁ =
      M.toAssortmentModel.netValueAt μ₂ S₁ + (μ₂ - μ₁) * M.fileCost S₁ := by
    rw [AssortmentModel.netValueAt_def, AssortmentModel.netValueAt_def, fileCost_def]
    exact netValue_eq_add_sub_price M.tokenCost M.toAssortmentModel.itemValue M.compliance μ₁ μ₂ S₁
  have hCostLe : M.fileCost S₁ ≤ M.sharpCostBound / μ₁ := (le_div_iff₀ hMu₁).mpr (by
    simpa [mul_comm] using M.mul_fileCost_le_sharpCostBound_uncapped_of_bddAbove hBdd hMu₁ hOpt₁)
  have hProdLe := mul_le_mul_of_nonneg_left hCostLe (sub_nonneg.mpr hLe)
  have hMu₁Ne : μ₁ ≠ 0 := ne_of_gt hMu₁
  rw [show (μ₂ - μ₁) * (M.sharpCostBound / μ₁) = M.sharpCostBound * (μ₂ / μ₁ - 1) by
    field_simp] at hProdLe
  linarith

private theorem tendsto_nat_mul_rpow_inv_sub_one_log {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (x ^ (1 / (n : ℝ)) - 1))
      Filter.atTop (nhds (Real.log x)) := by
  have hDeriv : HasDerivAt (fun t : ℝ ↦ Real.exp (t * Real.log x)) (Real.log x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Real.log x)).exp
  have hInv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop
      (nhdsWithin 0 (Set.Ioi 0)) := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    tendsto_one_div_atTop_nhds_zero_nat
    (Filter.eventually_ge_atTop 1 |>.mono fun n hn ↦ one_div_pos.mpr (Nat.cast_pos.mpr hn))
  refine hDeriv.tendsto_slope_zero_right.comp hInv |>.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hnNe : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [Function.comp_apply, zero_add, smul_eq_mul, zero_mul, Real.exp_zero,
    show Real.exp (((1 : ℝ) / (n : ℝ)) * Real.log x) = x ^ (1 / (n : ℝ)) by
      rw [Real.rpow_def_of_pos hx, mul_comm]]
  field_simp

/-- Envelope bound under finite sharpened cost: for $0 < \kappa \le \mu$,
$R^\star_\kappa - R^\star_\mu \le a_g \ln(\mu / \kappa)$. -/
theorem envelope_bound_of_bddAbove (M : SharedDilutionModel)
    (hBdd : BddAbove M.sharpCapacityTermSet) (N : ℕ) {κ μ : ℝ} (hKappa : 0 < κ) (hLe : κ ≤ μ) :
    uncappedOptValue M N κ - uncappedOptValue M N μ ≤ M.sharpCostBound * Real.log (μ / κ) := by
  have hRatioGeOne : 1 ≤ μ / κ := (one_le_div hKappa).mpr hLe
  have hRatioPos : 0 < μ / κ := div_pos (lt_of_lt_of_le hKappa hLe) hKappa
  refine ge_of_tendsto
    (tendsto_const_nhds.mul (tendsto_nat_mul_rpow_inv_sub_one_log hRatioPos)) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hnNe : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  set r : ℝ := (μ / κ) ^ (1 / (n : ℝ))
  have hrGeOne : 1 ≤ r := Real.one_le_rpow hRatioGeOne (by positivity)
  have hrPos : 0 < r := lt_of_lt_of_le zero_lt_one hrGeOne
  let muSeq : ℕ → ℝ := fun j ↦ κ * r ^ j
  have hMuN : muSeq n = μ := by
    have hrPow : r ^ n = μ / κ := by
      rw [← Real.rpow_natCast r n, ← Real.rpow_mul hRatioPos.le,
        show (1 / (n : ℝ)) * (n : ℝ) = 1 by field_simp, Real.rpow_one]
    dsimp [muSeq]; rw [hrPow]; field_simp [hKappa.ne']
  have hTele : uncappedOptValue M N κ - uncappedOptValue M N μ =
      ∑ j ∈ Finset.range n,
        (uncappedOptValue M N (muSeq j) - uncappedOptValue M N (muSeq (j + 1))) := by
    rw [← show muSeq 0 = κ by simp [muSeq], ← hMuN]
    exact (Finset.sum_range_sub' (fun j ↦ uncappedOptValue M N (muSeq j)) n).symm
  have hSumLe : ∑ j ∈ Finset.range n,
        (uncappedOptValue M N (muSeq j) - uncappedOptValue M N (muSeq (j + 1))) ≤
      ∑ _j ∈ Finset.range n, M.sharpCostBound * (r - 1) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hMuJPos : 0 < muSeq j := mul_pos hKappa (pow_pos hrPos j)
    have hMuJLe : muSeq j ≤ muSeq (j + 1) := by
      dsimp [muSeq]; rw [pow_succ]
      exact mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right (pow_pos hrPos j).le hrGeOne) hKappa.le
    have hRatioStep : muSeq (j + 1) / muSeq j = r := by
      dsimp [muSeq]; rw [pow_succ]; field_simp [hKappa.ne', hrPos.ne']
    simpa [hRatioStep] using M.uncappedOptValue_sub_le_step hBdd N hMuJPos hMuJLe
  rw [hTele]; exact le_trans hSumLe (by simp [Finset.sum_const, nsmul_eq_mul]; ring_nf; rfl)

/-- Envelope bound: under finite $\chi$ and $\bar G$, for $0 < \kappa \le \mu$,
$R^\star_\kappa - R^\star_\mu \le a_g \ln(\mu / \kappa)$. -/
theorem envelope_bound (M : SharedDilutionModel)
    (hChi : BddAbove (Set.range fun i ↦ M.intrinsicCompliance i / M.attentionLoad i))
    (hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0))
    (N : ℕ) {κ μ : ℝ} (hKappa : 0 < κ) (hLe : κ ≤ μ) :
    uncappedOptValue M N κ - uncappedOptValue M N μ ≤ M.sharpCostBound * Real.log (μ / κ) :=
  M.envelope_bound_of_bddAbove (M.bddAbove_sharpCapacityTermSet hChi hG) N hKappa hLe

/-! ### Cap Insurance Corollary -/

private theorem loss_le_price_diff_of_netValueAt_le_of_bddAbove (M : SharedDilutionModel)
    (hBdd : BddAbove M.sharpCapacityTermSet) {κ κHat : ℝ} (hKappa : 0 < κ) (hLe : κHat ≤ κ)
    {N : ℕ} {S : Finset ℕ}
    (hOpt : ∀ S', S' ⊆ pool N → M.fileCost S' ≤ M.sharpCostBound / κ →
      M.toAssortmentModel.netValueAt κHat S' ≤ M.toAssortmentModel.netValueAt κHat S) :
    uncappedOptValue M N κ - M.toAssortmentModel.netValueAt κ S ≤ (κ - κHat) * M.fileCost S := by
  obtain ⟨S_κ, hS_κOpt, hS_κEq⟩ := exists_uncappedOptValue_attained M N κ
  have hHatLe := hOpt S_κ hS_κOpt.1 ((le_div_iff₀ hKappa).mpr (by
    simpa [mul_comm] using
      M.mul_fileCost_le_sharpCostBound_uncapped_of_bddAbove hBdd hKappa hS_κOpt))
  have hTel : M.toAssortmentModel.netValueAt κ S_κ - M.toAssortmentModel.netValueAt κ S =
      (M.toAssortmentModel.netValueAt κHat S_κ - M.toAssortmentModel.netValueAt κHat S) +
        (κ - κHat) * (M.fileCost S - M.fileCost S_κ) := by
    rw [AssortmentModel.netValueAt_def, AssortmentModel.netValueAt_def,
      AssortmentModel.netValueAt_def, AssortmentModel.netValueAt_def, fileCost_def]
    exact netValue_sub_netValue M.tokenCost M.toAssortmentModel.itemValue M.compliance κ κHat S_κ S
  have hCostNonneg : 0 ≤ M.fileCost S_κ :=
    fileCost_nonneg M.toAssortmentModel.tokenCost_nonneg S_κ
  have hCostTermLe := mul_le_mul_of_nonneg_left (sub_le_self (M.fileCost S) hCostNonneg)
    (sub_nonneg.mpr hLe)
  rw [hS_κEq]; linarith

/-- Cap insurance, part (i) at price $\kappa > 0$ under `BddAbove M.sharpCapacityTermSet`. -/
theorem cap_insurance_underestimate_at_of_bddAbove (M : SharedDilutionModel)
    (hBdd : BddAbove M.sharpCapacityTermSet) {κ κHat B : ℝ}
    (hKappa : 0 < κ) (hLe : κHat ≤ κ) (hB : M.sharpCostBound / κ ≤ B) {N : ℕ}
    {S : Finset ℕ} (hOpt : M.toAssortmentModel.IsOptimalFileAt κHat B N S) :
    uncappedOptValue M N κ - M.toAssortmentModel.netValueAt κ S ≤ (κ - κHat) * B :=
  le_trans (M.loss_le_price_diff_of_netValueAt_le_of_bddAbove hBdd hKappa hLe
    fun S' hSub hCost ↦ hOpt.2 S' ⟨hSub, le_trans hCost hB⟩)
    (mul_le_mul_of_nonneg_left hOpt.1.2 (sub_nonneg.mpr hLe))

/-- Cap insurance, part (i) at price $\kappa > 0$: $R^\star_\kappa - R_\kappa(S) \le
(\kappa - \hat\kappa) B$ when $\hat\kappa \le \kappa$ and $B \ge a_g / \kappa$. -/
theorem cap_insurance_underestimate_at (M : SharedDilutionModel)
    (hChi : BddAbove (Set.range fun i ↦ M.intrinsicCompliance i / M.attentionLoad i))
    (hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0)) {κ κHat B : ℝ}
    (hKappa : 0 < κ) (hLe : κHat ≤ κ) (hB : M.sharpCostBound / κ ≤ B) {N : ℕ}
    {S : Finset ℕ} (hOpt : M.toAssortmentModel.IsOptimalFileAt κHat B N S) :
    uncappedOptValue M N κ - M.toAssortmentModel.netValueAt κ S ≤ (κ - κHat) * B :=
  M.cap_insurance_underestimate_at_of_bddAbove
    (M.bddAbove_sharpCapacityTermSet hChi hG) hKappa hLe hB hOpt

/-- Cap insurance, part (i) at `M.tokenPrice`. -/
theorem cap_insurance_underestimate (M : SharedDilutionModel)
    (hChi : BddAbove (Set.range fun i ↦ M.intrinsicCompliance i / M.attentionLoad i))
    (hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0)) {κHat B : ℝ}
    (hLe : κHat ≤ M.tokenPrice) (hB : M.sharpCostBound / M.tokenPrice ≤ B) {N : ℕ}
    {S : Finset ℕ} (hOpt : M.toAssortmentModel.IsOptimalFileAt κHat B N S) :
    uncappedOptValue M N M.tokenPrice - M.toAssortmentModel.netValue S ≤
      (M.tokenPrice - κHat) * B :=
  M.cap_insurance_underestimate_at hChi hG M.tokenPrice_pos hLe hB hOpt

/-- Cap insurance, part (i) for $\hat\kappa > 0$ at price $\kappa > 0$ under
`BddAbove M.sharpCapacityTermSet`. -/
theorem cap_insurance_underestimate_pos_at_of_bddAbove (M : SharedDilutionModel)
    (hBdd : BddAbove M.sharpCapacityTermSet) {κ κHat B : ℝ}
    (hKappa : 0 < κ) (hKappaHat : 0 < κHat) (hLe : κHat ≤ κ) (hB : M.sharpCostBound / κ ≤ B)
    {N : ℕ} {S : Finset ℕ} (hOpt : M.toAssortmentModel.IsOptimalFileAt κHat B N S) :
    uncappedOptValue M N κ - M.toAssortmentModel.netValueAt κ S ≤
      (κ - κHat) * min B (M.sharpCostBound / κHat) :=
  le_trans (M.loss_le_price_diff_of_netValueAt_le_of_bddAbove hBdd hKappa hLe
    fun S' hSub hCost ↦ hOpt.2 S' ⟨hSub, le_trans hCost hB⟩)
    (mul_le_mul_of_nonneg_left (le_min hOpt.1.2 ((le_div_iff₀ hKappaHat).mpr
      (by simpa [mul_comm] using
        M.mul_fileCost_le_sharpCostBound_of_bddAbove hBdd hKappaHat hOpt)))
      (sub_nonneg.mpr hLe))

/-- Cap insurance, part (i) for $\hat\kappa > 0$ at price $\kappa > 0$. -/
theorem cap_insurance_underestimate_pos_at (M : SharedDilutionModel)
    (hChi : BddAbove (Set.range fun i ↦ M.intrinsicCompliance i / M.attentionLoad i))
    (hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0)) {κ κHat B : ℝ}
    (hKappa : 0 < κ) (hKappaHat : 0 < κHat) (hLe : κHat ≤ κ) (hB : M.sharpCostBound / κ ≤ B)
    {N : ℕ} {S : Finset ℕ} (hOpt : M.toAssortmentModel.IsOptimalFileAt κHat B N S) :
    uncappedOptValue M N κ - M.toAssortmentModel.netValueAt κ S ≤
      (κ - κHat) * min B (M.sharpCostBound / κHat) :=
  M.cap_insurance_underestimate_pos_at_of_bddAbove
    (M.bddAbove_sharpCapacityTermSet hChi hG) hKappa hKappaHat hLe hB hOpt

/-- Cap insurance, part (i) for $\hat\kappa > 0$ at `M.tokenPrice`. -/
theorem cap_insurance_underestimate_pos (M : SharedDilutionModel)
    (hChi : BddAbove (Set.range fun i ↦ M.intrinsicCompliance i / M.attentionLoad i))
    (hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0)) {κHat B : ℝ}
    (hKappaHat : 0 < κHat) (hLe : κHat ≤ M.tokenPrice) (hB : M.sharpCostBound / M.tokenPrice ≤ B)
    {N : ℕ} {S : Finset ℕ} (hOpt : M.toAssortmentModel.IsOptimalFileAt κHat B N S) :
    uncappedOptValue M N M.tokenPrice - M.toAssortmentModel.netValue S ≤
      (M.tokenPrice - κHat) * min B (M.sharpCostBound / κHat) :=
  M.cap_insurance_underestimate_pos_at hChi hG M.tokenPrice_pos hKappaHat hLe hB hOpt

/-- Unified cap insurance, part (i) for all $0 \le \hat\kappa \le \kappa$ at `M.tokenPrice`,
interpreting $a_g / 0 = \infty$ via `if κHat = 0 then B else min B (a_g / κHat)`. -/
theorem cap_insurance_underestimate_unified (M : SharedDilutionModel)
    (hBdd : BddAbove M.sharpCapacityTermSet) {κHat B : ℝ}
    (hKappaHat : 0 ≤ κHat) (hLe : κHat ≤ M.tokenPrice)
    (hB : M.sharpCostBound / M.tokenPrice ≤ B) {N : ℕ} {S : Finset ℕ}
    (hOpt : M.toAssortmentModel.IsOptimalFileAt κHat B N S) :
    uncappedOptValue M N M.tokenPrice - M.toAssortmentModel.netValue S ≤
      (M.tokenPrice - κHat) * (if κHat = 0 then B else min B (M.sharpCostBound / κHat)) := by
  by_cases h0 : κHat = 0
  · rw [ite_eq_left h0]
    exact M.cap_insurance_underestimate_at_of_bddAbove hBdd M.tokenPrice_pos hLe hB hOpt
  · rw [ite_eq_right h0]
    exact M.cap_insurance_underestimate_pos_at_of_bddAbove hBdd M.tokenPrice_pos
      (lt_of_le_of_ne hKappaHat (Ne.symm h0)) hLe hB hOpt

/-- Cap insurance, part (i) at tight cap $B = a_g / \kappa$ for price $\kappa > 0$. -/
theorem cap_insurance_underestimate_tight_at (M : SharedDilutionModel)
    (hChi : BddAbove (Set.range fun i ↦ M.intrinsicCompliance i / M.attentionLoad i))
    (hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0)) {κ κHat B : ℝ}
    (hKappa : 0 < κ) (hKappaHat : 0 ≤ κHat) (hLe : κHat ≤ κ)
    (hBEq : B = M.sharpCostBound / κ) {N : ℕ} {S : Finset ℕ}
    (hOpt : M.toAssortmentModel.IsOptimalFileAt κHat B N S) :
    uncappedOptValue M N κ - M.toAssortmentModel.netValueAt κ S ≤
        M.sharpCostBound * (1 - κHat / κ) ∧
      M.sharpCostBound * (1 - κHat / κ) ≤ M.sharpCostBound := by
  have hBase := M.cap_insurance_underestimate_at hChi hG hKappa hLe (le_of_eq hBEq.symm) hOpt
  have hKappaNe : κ ≠ 0 := hKappa.ne'
  rw [show (κ - κHat) * B = M.sharpCostBound * (1 - κHat / κ) by rw [hBEq]; field_simp] at hBase
  have hLe1 : M.sharpCostBound * (1 - κHat / κ) ≤ M.sharpCostBound := by
    simpa using mul_le_mul_of_nonneg_left
      (sub_le_self 1 (div_nonneg hKappaHat (le_of_lt hKappa))) M.nonneg_sharpCostBound
  exact ⟨hBase, hLe1⟩

/-- Cap insurance, part (i) at tight cap $B = a_g / \kappa$ for `M.tokenPrice`. -/
theorem cap_insurance_underestimate_tight (M : SharedDilutionModel)
    (hChi : BddAbove (Set.range fun i ↦ M.intrinsicCompliance i / M.attentionLoad i))
    (hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0)) {κHat B : ℝ}
    (hKappaHat : 0 ≤ κHat) (hLe : κHat ≤ M.tokenPrice) (hBEq : B = M.sharpCostBound / M.tokenPrice)
    {N : ℕ} {S : Finset ℕ} (hOpt : M.toAssortmentModel.IsOptimalFileAt κHat B N S) :
    uncappedOptValue M N M.tokenPrice - M.toAssortmentModel.netValue S ≤
        M.sharpCostBound * (1 - κHat / M.tokenPrice) ∧
      M.sharpCostBound * (1 - κHat / M.tokenPrice) ≤ M.sharpCostBound :=
  M.cap_insurance_underestimate_tight_at hChi hG M.tokenPrice_pos hKappaHat hLe hBEq hOpt

/-- Cap insurance, part (ii) under `BddAbove`: when $0 < \kappa \le \hat\kappa$,
$C(S) \le a_g / \hat\kappa$. -/
theorem cap_insurance_overestimate_cost_of_bddAbove (M : SharedDilutionModel)
    (hBdd : BddAbove M.sharpCapacityTermSet) {κ κHat B : ℝ}
    (hKappa : 0 < κ) (hLe : κ ≤ κHat) {N : ℕ} {S : Finset ℕ}
    (hOpt : M.toAssortmentModel.IsOptimalFileAt κHat B N S) :
    M.fileCost S ≤ M.sharpCostBound / κHat :=
  (le_div_iff₀ (lt_of_lt_of_le hKappa hLe)).mpr (by
    simpa [mul_comm] using
      M.mul_fileCost_le_sharpCostBound_of_bddAbove hBdd (lt_of_lt_of_le hKappa hLe) hOpt)

/-- Cap insurance, part (ii): when $0 < \kappa \le \hat\kappa$, $C(S) \le a_g / \hat\kappa$. -/
theorem cap_insurance_overestimate_cost (M : SharedDilutionModel)
    (hChi : BddAbove (Set.range fun i ↦ M.intrinsicCompliance i / M.attentionLoad i))
    (hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0)) {κ κHat B : ℝ}
    (hKappa : 0 < κ) (hLe : κ ≤ κHat) {N : ℕ} {S : Finset ℕ}
    (hOpt : M.toAssortmentModel.IsOptimalFileAt κHat B N S) :
    M.fileCost S ≤ M.sharpCostBound / κHat :=
  M.cap_insurance_overestimate_cost_of_bddAbove
    (M.bddAbove_sharpCapacityTermSet hChi hG) hKappa hLe hOpt

/-- Cap insurance, part (ii) under `BddAbove`: when $0 < \kappa \le \hat\kappa$ and
$B \ge a_g / \kappa$, $S$ is uncapped optimal at $\hat\kappa$. -/
theorem cap_insurance_overestimate_uncapped_of_bddAbove (M : SharedDilutionModel)
    (hBdd : BddAbove M.sharpCapacityTermSet) {κ κHat B : ℝ}
    (hKappa : 0 < κ) (hLe : κ ≤ κHat) (hB : M.sharpCostBound / κ ≤ B)
    {N : ℕ} {S : Finset ℕ} (hOpt : M.toAssortmentModel.IsOptimalFileAt κHat B N S) :
    M.toAssortmentModel.IsUncappedOptimalFileAt κHat N S :=
  (M.isOptimalFileAt_iff_isUncappedOptimalFileAt_of_bddAbove
    hBdd (lt_of_lt_of_le hKappa hLe)
    (le_trans (div_le_div_of_nonneg_left M.nonneg_sharpCostBound hKappa hLe) hB) N S).mp hOpt

/-- Cap insurance, part (ii): when $0 < \kappa \le \hat\kappa$ and $B \ge a_g / \kappa$, $S$ is
uncapped optimal at $\hat\kappa$. -/
theorem cap_insurance_overestimate_uncapped (M : SharedDilutionModel)
    (hChi : BddAbove (Set.range fun i ↦ M.intrinsicCompliance i / M.attentionLoad i))
    (hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0)) {κ κHat B : ℝ}
    (hKappa : 0 < κ) (hLe : κ ≤ κHat) (hB : M.sharpCostBound / κ ≤ B)
    {N : ℕ} {S : Finset ℕ} (hOpt : M.toAssortmentModel.IsOptimalFileAt κHat B N S) :
    M.toAssortmentModel.IsUncappedOptimalFileAt κHat N S :=
  M.cap_insurance_overestimate_uncapped_of_bddAbove
    (M.bddAbove_sharpCapacityTermSet hChi hG) hKappa hLe hB hOpt

/-- Cap insurance, part (ii) at price $\kappa > 0$ under `BddAbove M.sharpCapacityTermSet`. -/
theorem cap_insurance_overestimate_loss_at_of_bddAbove (M : SharedDilutionModel)
    (hBdd : BddAbove M.sharpCapacityTermSet) {κ κHat B : ℝ}
    (hKappa : 0 < κ) (hLe : κ ≤ κHat) (hB : M.sharpCostBound / κ ≤ B)
    {N : ℕ} {S : Finset ℕ} (hOpt : M.toAssortmentModel.IsOptimalFileAt κHat B N S) :
    uncappedOptValue M N κ - M.toAssortmentModel.netValueAt κ S ≤
      min (M.sharpCostBound * Real.log (κHat / κ)) (uncappedOptValue M N κ) := by
  have hUncap := M.cap_insurance_overestimate_uncapped_of_bddAbove hBdd hKappa hLe hB hOpt
  have hEqHat := uncappedOptValue_eq_of_isUncappedOptimalFileAt M hUncap
  have hRel : M.toAssortmentModel.netValueAt κ S =
      M.toAssortmentModel.netValueAt κHat S + (κHat - κ) * M.fileCost S := by
    rw [AssortmentModel.netValueAt_def, AssortmentModel.netValueAt_def, fileCost_def]
    exact netValue_eq_add_sub_price M.tokenCost M.toAssortmentModel.itemValue M.compliance κ κHat S
  have hExtra : 0 ≤ (κHat - κ) * M.fileCost S :=
    mul_nonneg (sub_nonneg.mpr hLe) (fileCost_nonneg M.toAssortmentModel.tokenCost_nonneg S)
  have hEnv := M.envelope_bound_of_bddAbove hBdd N hKappa hLe
  have hHatNonneg : 0 ≤ M.toAssortmentModel.netValueAt κHat S :=
    IsUncappedOptimalFile.nonneg_netValue hUncap
  exact le_min (by linarith) (sub_le_self _ (by linarith))

/-- Cap insurance, part (ii) at price $\kappa > 0$: $R^\star_\kappa - R_\kappa(S) \le
\min\{a_g \ln(\hat\kappa / \kappa),\ R^\star_\kappa\}$. -/
theorem cap_insurance_overestimate_loss_at (M : SharedDilutionModel)
    (hChi : BddAbove (Set.range fun i ↦ M.intrinsicCompliance i / M.attentionLoad i))
    (hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0)) {κ κHat B : ℝ}
    (hKappa : 0 < κ) (hLe : κ ≤ κHat) (hB : M.sharpCostBound / κ ≤ B)
    {N : ℕ} {S : Finset ℕ} (hOpt : M.toAssortmentModel.IsOptimalFileAt κHat B N S) :
    uncappedOptValue M N κ - M.toAssortmentModel.netValueAt κ S ≤
      min (M.sharpCostBound * Real.log (κHat / κ)) (uncappedOptValue M N κ) :=
  M.cap_insurance_overestimate_loss_at_of_bddAbove
    (M.bddAbove_sharpCapacityTermSet hChi hG) hKappa hLe hB hOpt

/-- Cap insurance, part (ii) at `M.tokenPrice`. -/
theorem cap_insurance_overestimate_loss (M : SharedDilutionModel)
    (hChi : BddAbove (Set.range fun i ↦ M.intrinsicCompliance i / M.attentionLoad i))
    (hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0)) {κHat B : ℝ}
    (hLe : M.tokenPrice ≤ κHat) (hB : M.sharpCostBound / M.tokenPrice ≤ B) {N : ℕ}
    {S : Finset ℕ} (hOpt : M.toAssortmentModel.IsOptimalFileAt κHat B N S) :
    uncappedOptValue M N M.tokenPrice - M.toAssortmentModel.netValue S ≤
      min (M.sharpCostBound * Real.log (κHat / M.tokenPrice)) (uncappedOptValue M N M.tokenPrice) :=
  M.cap_insurance_overestimate_loss_at hChi hG M.tokenPrice_pos hLe hB hOpt

/-- Cap insurance, part (iii) at price $\kappa > 0$ under `BddAbove M.sharpCapacityTermSet`. -/
theorem uncapped_underestimate_loss_at_of_bddAbove (M : SharedDilutionModel)
    (hBdd : BddAbove M.sharpCapacityTermSet) {κ κHat : ℝ}
    (hKappaHat : 0 < κHat) (hLe : κHat ≤ κ) {N : ℕ} {S : Finset ℕ}
    (hUncap : M.toAssortmentModel.IsUncappedOptimalFileAt κHat N S) :
    uncappedOptValue M N κ - M.toAssortmentModel.netValueAt κ S ≤
      M.sharpCostBound * (κ / κHat - 1) := by
  have hKappa : 0 < κ := lt_of_lt_of_le hKappaHat hLe
  have hCostLe : M.fileCost S ≤ M.sharpCostBound / κHat := (le_div_iff₀ hKappaHat).mpr (by
    simpa [mul_comm] using
      M.mul_fileCost_le_sharpCostBound_uncapped_of_bddAbove hBdd hKappaHat hUncap)
  have hBase := M.loss_le_price_diff_of_netValueAt_le_of_bddAbove hBdd hKappa hLe
    fun S' hSub _ ↦ hUncap.2 S' hSub
  have hProdLe := mul_le_mul_of_nonneg_left hCostLe (sub_nonneg.mpr hLe)
  have hKappaHatNe : κHat ≠ 0 := hKappaHat.ne'
  rw [show (κ - κHat) * (M.sharpCostBound / κHat) = M.sharpCostBound * (κ / κHat - 1) by
    field_simp] at hProdLe
  linarith

/-- Cap insurance, part (iii) at price $\kappa > 0$: without a cap, for
$0 < \hat\kappa \le \kappa$, $R^\star_\kappa - R_\kappa(S) \le a_g (\kappa / \hat\kappa - 1)$. -/
theorem uncapped_underestimate_loss_at (M : SharedDilutionModel)
    (hChi : BddAbove (Set.range fun i ↦ M.intrinsicCompliance i / M.attentionLoad i))
    (hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0)) {κ κHat : ℝ}
    (hKappaHat : 0 < κHat) (hLe : κHat ≤ κ) {N : ℕ} {S : Finset ℕ}
    (hUncap : M.toAssortmentModel.IsUncappedOptimalFileAt κHat N S) :
    uncappedOptValue M N κ - M.toAssortmentModel.netValueAt κ S ≤
      M.sharpCostBound * (κ / κHat - 1) :=
  M.uncapped_underestimate_loss_at_of_bddAbove
    (M.bddAbove_sharpCapacityTermSet hChi hG) hKappaHat hLe hUncap

/-- Cap insurance, part (iii) at `M.tokenPrice`. -/
theorem uncapped_underestimate_loss (M : SharedDilutionModel)
    (hChi : BddAbove (Set.range fun i ↦ M.intrinsicCompliance i / M.attentionLoad i))
    (hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0)) {κHat : ℝ}
    (hKappaHat : 0 < κHat) (hLe : κHat ≤ M.tokenPrice) {N : ℕ} {S : Finset ℕ}
    (hUncap : M.toAssortmentModel.IsUncappedOptimalFileAt κHat N S) :
    uncappedOptValue M N M.tokenPrice - M.toAssortmentModel.netValue S ≤
      M.sharpCostBound * (M.tokenPrice / κHat - 1) :=
  M.uncapped_underestimate_loss_at hChi hG hKappaHat hLe hUncap

end SharedDilutionModel

end Papers.arxiv_2610_11007
