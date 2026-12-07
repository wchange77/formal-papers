module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu,
   "Observer-Quotient Security: Composable Leakage Bounds for Hidden State Continuations",
   arXiv:2607.03610 (v1), https://arxiv.org/abs/2607.03610. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Probability.Process.Adapted

/-!
# Formalization Notes: Entropy-Spending Boundary Functional and ISS Leakage Floor

Formalizes concrete counterexamples on genuine carriers (satisfying every standing and local
assumption of `arXiv:2607.03610v1`) together with sharp repaired statements for:

1. **Entropy-spending boundary functional**: `entropyDeficit`, `entropyDeficit_def`,
   `entropyDeficit_nonneg`, `entropySpending_counterexample`,
   `entropySpending_trajectory_counterexample`, `entropySpending_repaired`.
2. **Input-to-state leakage floor overshoot**: `iss_leakage_floor_overshoot_counterexample`,
   `iss_leakage_floor_repaired`, `iss_leakage_floor_finite_horizon_repaired`,
   `iss_leakage_floor_linear_pl_repaired`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology BigOperators ENNReal

namespace Papers.arxiv_2607_03610

/-! ### 1. Entropy-Spending Boundary Functional -/

/-- The entropy-deficit boundary functional `Z_t = max 0 (h_req - H_t)`. -/
def entropyDeficit (h_req H : ℝ) : ℝ := max 0 (h_req - H)

/-- Definitional unfolding of `entropyDeficit`. -/
theorem entropyDeficit_def (h_req H : ℝ) :
    entropyDeficit h_req H = max 0 (h_req - H) := by rfl

/-- Nonnegativity of the entropy-deficit functional. -/
@[simp] theorem entropyDeficit_nonneg (h_req H : ℝ) :
    0 ≤ entropyDeficit h_req H := le_max_left 0 (h_req - H)

/-- Concrete counterexample to the unclipped entropy-spending boundary inequality:
with `h_req = 4`, `H_0 = 6`, `r_0 = 2`, `ℓ_0 = 1`, `ξ_0 = 0`, and `H_1 = H_0 + r_0 - ℓ_0 = 7`,
we have `Z_0 = 0` and `Z_1 = 0`, so `Z_1 ≤ Z_0 - (r_0 - ℓ_0) + ξ_0` asserts `0 ≤ -1`. -/
theorem entropySpending_counterexample :
    ∃ h_req H₀ H₁ r₀ ℓ₀ ξ₀ : ℝ,
      0 ≤ h_req ∧ 0 ≤ H₀ ∧ 0 ≤ r₀ ∧ 0 ≤ ℓ₀ ∧ 0 ≤ ξ₀ ∧
      H₁ = H₀ + r₀ - ℓ₀ ∧
      entropyDeficit h_req H₀ = 0 ∧
      entropyDeficit h_req H₁ = 0 ∧
      ¬ (entropyDeficit h_req H₁ ≤ entropyDeficit h_req H₀ - (r₀ - ℓ₀) + ξ₀) := by
  refine ⟨4, 6, 7, 2, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, ?_, ?_⟩
  · simp [entropyDeficit]; norm_num
  · simp [entropyDeficit]; norm_num
  · simp [entropyDeficit]; norm_num

/-- Trajectory counterexample showing the unclipped entropy-spending boundary inequality fails at
every step `t : ℕ` along `H_t = 6 + t`, `r_t = 2`, `ℓ_t = 1`, `ξ_t = 0`. -/
theorem entropySpending_trajectory_counterexample :
    ∃ (h_req : ℝ) (H r ℓ ξ : ℕ → ℝ),
      0 ≤ h_req ∧
      (∀ t, 0 ≤ H t ∧ 0 ≤ r t ∧ 0 ≤ ℓ t ∧ 0 ≤ ξ t) ∧
      (∀ t, H (t + 1) = H t + r t - ℓ t) ∧
      (∀ t, ¬ (entropyDeficit h_req (H (t + 1)) ≤
        entropyDeficit h_req (H t) - (r t - ℓ t) + ξ t)) := by
  refine ⟨4, fun t ↦ 6 + (t : ℝ), fun _ ↦ 2, fun _ ↦ 1, fun _ ↦ 0, by norm_num, ?_, ?_, ?_⟩
  · intro t
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    exact ⟨by linarith, by norm_num, by norm_num, by norm_num⟩
  · intro t
    push_cast
    ring
  · intro t
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    simp only [entropyDeficit_def, Nat.cast_add, Nat.cast_one]
    have h1 : (4 : ℝ) - (6 + ((t : ℝ) + 1)) ≤ 0 := by linarith
    have h0 : (4 : ℝ) - (6 + (t : ℝ)) ≤ 0 := by linarith
    rw [max_eq_left h1, max_eq_left h0]
    linarith

/-- Sharp repaired entropy-spending boundary inequality: clipping at zero yields
`Z_{t+1} ≤ max 0 (Z_t - (r_t - ℓ_t) + ξ_t)` whenever `H_{t+1} ≥ H_t + r_t - ℓ_t - ξ_t`. -/
theorem entropySpending_repaired
    (h_req H_t H_next r_t ℓ_t ξ_t : ℝ)
    (hstep : H_next ≥ H_t + r_t - ℓ_t - ξ_t) :
    entropyDeficit h_req H_next ≤
      max 0 (entropyDeficit h_req H_t - (r_t - ℓ_t) + ξ_t) := by
  simp only [entropyDeficit_def]
  refine max_le (le_max_left 0 _) ?_
  have h1 : h_req - H_t ≤ max 0 (h_req - H_t) := le_max_right 0 _
  have h2 : max 0 (h_req - H_t) - (r_t - ℓ_t) + ξ_t ≤
      max 0 (max 0 (h_req - H_t) - (r_t - ℓ_t) + ξ_t) := le_max_right 0 _
  linarith

/-! ### 2. Input-to-State Leakage Floor Overshoot -/

private lemma condExp_dirac_zero (m : MeasurableSpace ℝ)
    (hm : m ≤ Real.measurableSpace) (f : ℝ → ℝ) :
    condExp m (@Measure.dirac ℝ Real.measurableSpace 0) f
      =ᵐ[@Measure.dirac ℝ Real.measurableSpace 0] fun _ ↦ f 0 := by
  have hf : f =ᵐ[@Measure.dirac ℝ Real.measurableSpace 0] fun _ ↦ f 0 := by
    change ∀ᵐ x ∂(@Measure.dirac ℝ Real.measurableSpace 0), f x = f 0
    rw [@ae_dirac_eq ℝ Real.measurableSpace _ 0]
    rfl
  exact (condExp_congr_ae hf).trans (condExp_const hm (f 0)).eventuallyEq

private lemma scalar_iss_limsup_le
    (m : ℕ → ℝ) (φ : ℝ → ℝ) (a χ_bar r_star : ℝ)
    (ha_pos : 0 < a) (hφ_cont : Continuous φ)
    (hφ_mono : StrictMonoOn φ (Set.Ici 0))
    (hm_nonneg : ∀ k, 0 ≤ m k)
    (hr_nonneg : 0 ≤ r_star) (hr_eq : φ r_star = χ_bar / a)
    (hm_rec : ∀ k, m (k + 1) ≤ m k - a * φ (m k) + χ_bar)
    (hno_overshoot : ∀ x y, 0 ≤ x → x ≤ y → x - a * φ x ≤ y - a * φ y) :
    Filter.limsup m Filter.atTop ≤ r_star := by
  have hχ_eq : χ_bar = a * φ r_star := by rw [hr_eq, mul_div_cancel₀ _ ha_pos.ne']
  by_cases hex : ∃ k₀, m k₀ ≤ r_star
  · obtain ⟨k₀, hk₀⟩ := hex
    have hinv : ∀ n : ℕ, m (k₀ + n) ≤ r_star := by
      intro n
      induction n with
      | zero => simpa using hk₀
      | succ n ih =>
        have h1 : m (k₀ + n + 1) ≤ m (k₀ + n) - a * φ (m (k₀ + n)) + χ_bar :=
          hm_rec (k₀ + n)
        have h2 : m (k₀ + n) - a * φ (m (k₀ + n)) ≤ r_star - a * φ r_star :=
          hno_overshoot (m (k₀ + n)) r_star (hm_nonneg (k₀ + n)) ih
        rw [← add_assoc]
        linarith [hχ_eq]
    refine Filter.limsup_le_of_le
      ⟨0, fun b hb ↦ by
        obtain ⟨k, hk⟩ := (eventually_map.1 hb).exists
        exact (hm_nonneg k).trans hk⟩ ?_
    refine eventually_atTop.2 ⟨k₀, fun k hk ↦ ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact hinv n
  · push Not at hex
    have hstrict : ∀ k, m (k + 1) < m k := by
      intro k
      have hlt : φ r_star < φ (m k) := hφ_mono hr_nonneg (hm_nonneg k) (hex k)
      have hmul : a * φ r_star < a * φ (m k) := mul_lt_mul_of_pos_left hlt ha_pos
      linarith [hm_rec k, hχ_eq]
    have hm_anti : Antitone m := antitone_nat_of_succ_le fun k ↦ (hstrict k).le
    have hm_bdd : BddBelow (Set.range m) := ⟨r_star, forall_mem_range.2 fun k ↦ (hex k).le⟩
    let L : ℝ := ⨅ k, m k
    have hm_tendsto : Tendsto m atTop (𝓝 L) := tendsto_atTop_ciInf hm_anti hm_bdd
    have hL_ge : r_star ≤ L := le_ciInf fun k ↦ (hex k).le
    have hm_succ : Tendsto (fun k ↦ m (k + 1)) atTop (𝓝 L) :=
      (tendsto_add_atTop_iff_nat 1).2 hm_tendsto
    have hm_rhs : Tendsto (fun k ↦ m k - a * φ (m k) + χ_bar) atTop (𝓝 (L - a * φ L + χ_bar)) :=
      ((hm_tendsto.sub ((hφ_cont.tendsto L).comp hm_tendsto |>.const_mul a)).add_const χ_bar)
    have hL_ineq : L ≤ L - a * φ L + χ_bar :=
      le_of_tendsto_of_tendsto' hm_succ hm_rhs hm_rec
    have haφ : a * φ L ≤ a * φ r_star := by linarith [hχ_eq]
    have hφL : φ L ≤ φ r_star := le_of_mul_le_mul_left haφ ha_pos
    have hL_le : L ≤ r_star := by
      by_contra hgt
      push Not at hgt
      exact absurd (hφ_mono hr_nonneg (hr_nonneg.trans hL_ge) hgt) (not_lt.2 hφL)
    have hL_eq : L = r_star := le_antisymm hL_le hL_ge
    rw [hL_eq] at hm_tendsto
    exact hm_tendsto.limsup_eq.le

/-- Counterexample to the transient-free and asymptotic input-to-state leakage floor without the
non-overshoot step-size bound: on the deterministic Markov chain `X_{k+1} = max 0 (1 - X_k)`
started at `X_0 = 0` under `Measure.dirac 0` with identity observer `Π = {id}`, separating
boundary gap `B_gap(x) = |x|`, oracle-free surrogate `z_k(ω) = max 0 (X_k(ω))`, linear PL
function `φ(r) = r` (`μ = 1`), constant gain `a_k = 2`, and residual `χ_k = 1 = χ_bar`,
every dissipativity and regularity hypothesis holds, yet `𝔼[z_1] = 1 > 1 / 2 = χ_bar / (a * μ)`
and `limsup_{k → ∞} 𝔼[z_k] = 1 > 1 / 2 = φ⁻¹(χ_bar / a)`. -/
theorem iss_leakage_floor_overshoot_counterexample :
    ∃ (ℙ : Measure ℝ) (_ : IsProbabilityMeasure ℙ)
      (K : ProbabilityTheory.Kernel ℝ ℝ) (X_proc z : ℕ → ℝ → ℝ)
      (ℱ : Filtration ℕ inferInstance)
      (B_gap φ : ℝ → ℝ) (a_seq χ_seq : ℕ → ℝ) (a μ χ_bar r_star : ℝ),
      -- Genuine Markov kernel, separating boundary gap, and oracle-free surrogate
      (∀ k ω, X_proc (k + 1) ω = max 0 (1 - X_proc k ω)) ∧
      (∀ k, Measure.map (X_proc (k + 1)) ℙ = ℙ.bind fun ω ↦ K (X_proc k ω)) ∧
      Continuous B_gap ∧ (∀ x, 0 ≤ B_gap x) ∧ (∀ x, B_gap x = 0 ↔ x = 0) ∧
      (∀ ε > 0, ε ≤ sInf {r : ℝ | ∃ x, ε ≤ |x| ∧ B_gap x = r}) ∧
      (∀ k, StronglyMeasurable[ℱ k] (z k)) ∧
      (∀ k ω, 0 ≤ z k ω) ∧
      (∀ k, Integrable (z k) ℙ) ∧
      (∀ᵐ ω ∂ℙ, Tendsto (fun k ↦ |z k ω - B_gap (X_proc k ω)|) atTop (𝓝 0)) ∧
      -- Convex strictly increasing positive-definite linear-PL φ and gain/residual bounds
      Continuous φ ∧ StrictMono φ ∧ ConvexOn ℝ (Set.Ici 0) φ ∧
      φ 0 = 0 ∧ (∀ r > 0, 0 < φ r) ∧
      0 < μ ∧ (∀ r ≥ 0, μ * r ≤ φ r) ∧
      0 < a ∧ (∀ k, a ≤ a_seq k) ∧
      0 ≤ χ_bar ∧ (∀ k, χ_seq k ≤ χ_bar) ∧
      0 ≤ r_star ∧ φ r_star = χ_bar / a ∧
      -- Boundary dissipativity holds at every step k
      (∀ k, ℙ[z (k + 1) | ℱ k] ≤ᵐ[ℙ] fun ω ↦ z k ω - a_seq k * φ (z k ω) + χ_seq k) ∧
      -- Yet transient-free T = 1 bound and asymptotic floor fail
      ∫ ω, z 0 ω ∂ℙ = 0 ∧
      χ_bar / (a * μ) < ∫ ω, z 1 ω ∂ℙ ∧
      Filter.limsup (fun k ↦ ∫ ω, z k ω ∂ℙ) Filter.atTop = 1 ∧
      r_star < Filter.limsup (fun k ↦ ∫ ω, z k ω ∂ℙ) Filter.atTop := by
  let ℙ : Measure ℝ := Measure.dirac 0
  have : IsProbabilityMeasure ℙ := Measure.dirac.isProbabilityMeasure
  let T : ℝ → ℝ := fun x ↦ max 0 (1 - x)
  have hT_cont : Continuous T := continuous_const.max (continuous_const.sub continuous_id)
  let K : ProbabilityTheory.Kernel ℝ ℝ :=
    ProbabilityTheory.Kernel.deterministic T hT_cont.measurable
  let X_proc : ℕ → ℝ → ℝ := Nat.rec id fun _ prev ω ↦ T (prev ω)
  have hX_cont : ∀ k, Continuous (X_proc k) := by
    intro k
    induction k with
    | zero => exact continuous_id
    | succ k ih => exact hT_cont.comp ih
  let z : ℕ → ℝ → ℝ := fun k ω ↦ max 0 (X_proc k ω)
  have hz_cont : ∀ k, Continuous (z k) := fun k ↦ continuous_const.max (hX_cont k)
  let ℱ : Filtration ℕ inferInstance :=
    Filtration.natural z fun k ↦ (hz_cont k).measurable.stronglyMeasurable
  let B_gap : ℝ → ℝ := fun x ↦ |x|
  let φ : ℝ → ℝ := id
  let a_seq : ℕ → ℝ := fun _ ↦ 2
  let χ_seq : ℕ → ℝ := fun _ ↦ 1
  have hX01 : ∀ k, X_proc k 0 = if k % 2 = 0 then (0 : ℝ) else 1 := by
    intro k
    induction k with
    | zero => simp [X_proc]
    | succ k ih =>
      change T (X_proc k 0) = _
      rw [ih]
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [T, hk, Nat.add_mod]
  have hm : ∀ k, ∫ ω, z k ω ∂ℙ = if k % 2 = 0 then (0 : ℝ) else 1 := by
    intro k
    rw [integral_dirac]
    simp only [z, hX01]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [hk]
  have hlim : Filter.limsup (fun k ↦ ∫ ω, z k ω ∂ℙ) Filter.atTop = 1 := by
    refine le_antisymm ?_ ?_
    · refine Filter.limsup_le_of_le
        ⟨0, fun b hb ↦ by
          obtain ⟨k, hk⟩ := (eventually_map.1 hb).exists
          have h0 : 0 ≤ ∫ ω, z k ω ∂ℙ := by rw [hm k]; split_ifs <;> norm_num
          exact h0.trans hk⟩
        (Eventually.of_forall fun k ↦ by rw [hm k]; split_ifs <;> norm_num)
    · refine Filter.le_limsup_of_frequently_le
        (Filter.frequently_atTop.2 fun N ↦ ⟨2 * N + 1, by omega, by
          rw [hm (2 * N + 1)]
          have hmod : (2 * N + 1) % 2 = 1 := by omega
          simp [hmod]⟩)
        ⟨1, eventually_map.2 (Eventually.of_forall fun k ↦ by rw [hm k]; split_ifs <;> norm_num)⟩
  refine ⟨ℙ, inferInstance, K, X_proc, z, ℱ, B_gap, φ, a_seq, χ_seq, 2, 1, 1, 1 / 2,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, hlim, by linarith⟩
  · intro k ω; rfl
  · intro k
    change Measure.map (X_proc (k + 1)) (Measure.dirac 0) =
      (Measure.dirac 0).bind (K ∘ X_proc k)
    rw [Measure.map_dirac' (hX_cont (k + 1)).measurable,
      Measure.dirac_bind (K.measurable.comp (hX_cont k).measurable)]
    rfl
  · exact continuous_abs
  · intro x; exact abs_nonneg x
  · intro x; exact abs_eq_zero
  · intro ε hε
    dsimp only [B_gap]
    refine le_csInf ⟨ε, ⟨ε, le_abs_self ε, abs_of_pos hε⟩⟩ ?_
    rintro r ⟨x, hx, rfl⟩
    exact hx
  · intro k; exact Filtration.stronglyAdapted_natural _ k
  · intro k ω; exact le_max_left 0 _
  · intro k; exact integrable_dirac (by simp)
  · have heq : ∀ k, |z k 0 - B_gap (X_proc k 0)| = 0 := by
      intro k
      have hnonneg : 0 ≤ X_proc k 0 := by
        rw [hX01 k]
        split_ifs <;> norm_num
      simp [z, B_gap, max_eq_right hnonneg, abs_of_nonneg hnonneg]
    simp [ℙ, heq]
  · exact continuous_id
  · exact strictMono_id
  · exact convexOn_id (convex_Ici 0)
  · rfl
  · intro r hr; exact hr
  · norm_num
  · intro r _; simp [φ]
  · norm_num
  · intro _; exact le_rfl
  · norm_num
  · intro _; exact le_rfl
  · norm_num
  · simp [φ]
  · intro k
    have hce := condExp_dirac_zero (ℱ k) (ℱ.le k) (z (k + 1))
    have hzero : ∀ᵐ ω ∂ℙ, ω = 0 := by simp [ℙ]
    filter_upwards [hce, hzero] with ω hω rfl
    rw [hω]
    simp only [z, φ, a_seq, χ_seq, id_eq, hX01]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · simp [hk, Nat.add_mod]
    · simp [hk, Nat.add_mod]; norm_num
  · simp [ℙ, z, X_proc, integral_dirac]
  · simp [ℙ, z, X_proc, T, integral_dirac]; norm_num

/-- Sharp repaired input-to-state leakage floor: adding the non-overshoot monotonicity condition
`∀ x y, 0 ≤ x → x ≤ y → x - a * φ x ≤ y - a * φ y` prevents oscillatory overshoot across the
equilibrium `r⋆ = φ⁻¹(χ_bar / a)` and restores `limsup_{k → ∞} 𝔼[z_k] ≤ r⋆`. -/
theorem iss_leakage_floor_repaired
    {Ω : Type*} {m0 : MeasurableSpace Ω} (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (ℱ : Filtration ℕ m0) (z : ℕ → Ω → ℝ)
    (hz_nonneg : ∀ k ω, 0 ≤ z k ω)
    (hz_int : ∀ k, Integrable (z k) ℙ)
    (φ : ℝ → ℝ) (hφ_cont : Continuous φ)
    (hφ_mono : StrictMonoOn φ (Set.Ici 0))
    (hφ_conv : ConvexOn ℝ (Set.Ici 0) φ)
    (hφ_zero : φ 0 = 0)
    (a_seq χ_seq : ℕ → ℝ) (a χ_bar r_star : ℝ)
    (ha_pos : 0 < a) (ha_le : ∀ k, a ≤ a_seq k)
    (hχ_le : ∀ k, χ_seq k ≤ χ_bar)
    (hr_nonneg : 0 ≤ r_star) (hr_eq : φ r_star = χ_bar / a)
    (hdiss : ∀ k, ℙ[z (k + 1) | ℱ k] ≤ᵐ[ℙ] fun ω ↦ z k ω - a_seq k * φ (z k ω) + χ_seq k)
    (hno_overshoot : ∀ x y, 0 ≤ x → x ≤ y → x - a * φ x ≤ y - a * φ y) :
    Filter.limsup (fun k ↦ ∫ ω, z k ω ∂ℙ) Filter.atTop ≤ r_star := by
  let m : ℕ → ℝ := fun k ↦ ∫ ω, z k ω ∂ℙ
  have hm_nonneg : ∀ k, 0 ≤ m k := fun k ↦ integral_nonneg (hz_nonneg k)
  have hφ_nonneg : ∀ r ≥ 0, 0 ≤ φ r := fun r hr ↦
    hφ_zero ▸ hφ_mono.monotoneOn le_rfl hr hr
  have hm_rec : ∀ k, m (k + 1) ≤ m k - a * φ (m k) + χ_bar := by
    intro k
    have hφ_int : Integrable (fun ω ↦ φ (z k ω)) ℙ := by
      have hmeas : AEStronglyMeasurable (fun ω ↦ φ (z k ω)) ℙ :=
        hφ_cont.measurable.aestronglyMeasurable.comp_aemeasurable (hz_int k).aemeasurable
      have hdom : Integrable (fun ω ↦ a⁻¹ * (z k ω - (ℙ[z (k + 1) | ℱ k]) ω + χ_seq k)) ℙ :=
        (((hz_int k).sub integrable_condExp).add (integrable_const _)).const_mul _
      refine hdom.mono' hmeas ?_
      filter_upwards [hdiss k] with ω hω
      have h0 : 0 ≤ φ (z k ω) := hφ_nonneg _ (hz_nonneg k ω)
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      have ha1 : a * φ (z k ω) ≤ a_seq k * φ (z k ω) :=
        mul_le_mul_of_nonneg_right (ha_le k) h0
      have ha2 : a * φ (z k ω) ≤ z k ω - (ℙ[z (k + 1) | ℱ k]) ω + χ_seq k := by linarith
      calc
        φ (z k ω) = a⁻¹ * (a * φ (z k ω)) := by rw [inv_mul_cancel_left₀ ha_pos.ne']
        _ ≤ a⁻¹ * (z k ω - (ℙ[z (k + 1) | ℱ k]) ω + χ_seq k) :=
          mul_le_mul_of_nonneg_left ha2 (inv_nonneg.2 ha_pos.le)
    have hjensen : φ (m k) ≤ ∫ ω, φ (z k ω) ∂ℙ :=
      hφ_conv.map_integral_le hφ_cont.continuousOn isClosed_Ici
        (Eventually.of_forall (hz_nonneg k)) (hz_int k) hφ_int
    have hint_rhs : Integrable (fun ω ↦ z k ω - a * φ (z k ω) + χ_bar) ℙ :=
      (((hz_int k).sub (hφ_int.const_mul a)).add (integrable_const χ_bar))
    have hae_le : ℙ[z (k + 1) | ℱ k] ≤ᵐ[ℙ] fun ω ↦ z k ω - a * φ (z k ω) + χ_bar := by
      filter_upwards [hdiss k] with ω hω
      have h0 : 0 ≤ φ (z k ω) := hφ_nonneg _ (hz_nonneg k ω)
      have ha1 : a * φ (z k ω) ≤ a_seq k * φ (z k ω) :=
        mul_le_mul_of_nonneg_right (ha_le k) h0
      linarith [hχ_le k]
    have hstep_int : m (k + 1) ≤ ∫ ω, (z k ω - a * φ (z k ω) + χ_bar) ∂ℙ := by
      calc
        m (k + 1) = ∫ ω, (ℙ[z (k + 1) | ℱ k]) ω ∂ℙ := (integral_condExp (ℱ.le k)).symm
        _ ≤ ∫ ω, (z k ω - a * φ (z k ω) + χ_bar) ∂ℙ :=
          integral_mono_ae integrable_condExp hint_rhs hae_le
    have hlin : ∫ ω, (z k ω - a * φ (z k ω) + χ_bar) ∂ℙ =
        m k - a * (∫ ω, φ (z k ω) ∂ℙ) + χ_bar := by
      rw [integral_add (f := fun ω ↦ z k ω - a * φ (z k ω)) (g := fun _ ↦ χ_bar)
          ((hz_int k).sub (hφ_int.const_mul a)) (integrable_const χ_bar),
        integral_sub (f := z k) (g := fun ω ↦ a * φ (z k ω)) (hz_int k) (hφ_int.const_mul a),
        integral_const_mul, integral_const]
      simp [m]
    rw [hlin] at hstep_int
    have ha_jensen : a * φ (m k) ≤ a * ∫ ω, φ (z k ω) ∂ℙ :=
      mul_le_mul_of_nonneg_left hjensen ha_pos.le
    linarith
  exact scalar_iss_limsup_le m φ a χ_bar r_star ha_pos hφ_cont hφ_mono
    hm_nonneg hr_nonneg hr_eq hm_rec hno_overshoot

private lemma linear_pl_expectation_rec
    {Ω : Type*} {m0 : MeasurableSpace Ω} (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (ℱ : Filtration ℕ m0) (z : ℕ → Ω → ℝ)
    (hz_nonneg : ∀ k ω, 0 ≤ z k ω)
    (hz_int : ∀ k, Integrable (z k) ℙ)
    (φ : ℝ → ℝ)
    (a_seq χ_seq : ℕ → ℝ) (a μ χ_bar : ℝ)
    (ha_pos : 0 < a) (hμ_pos : 0 < μ)
    (ha_le : ∀ k, a ≤ a_seq k)
    (hpl : ∀ r ≥ 0, μ * r ≤ φ r)
    (hχ_le : ∀ k, χ_seq k ≤ χ_bar)
    (hdiss : ∀ k, ℙ[z (k + 1) | ℱ k] ≤ᵐ[ℙ] fun ω ↦ z k ω - a_seq k * φ (z k ω) + χ_seq k)
    (k : ℕ) :
    ∫ ω, z (k + 1) ω ∂ℙ ≤
      (∫ ω, z k ω ∂ℙ) - a * (μ * ∫ ω, z k ω ∂ℙ) + χ_bar := by
  have hint_rhs : Integrable (fun ω ↦ z k ω - a * (μ * z k ω) + χ_bar) ℙ :=
    (((hz_int k).sub ((hz_int k).const_mul μ |>.const_mul a)).add (integrable_const χ_bar))
  have hae_le : ℙ[z (k + 1) | ℱ k] ≤ᵐ[ℙ] fun ω ↦ z k ω - a * (μ * z k ω) + χ_bar := by
    filter_upwards [hdiss k] with ω hω
    have h0 : 0 ≤ μ * z k ω := mul_nonneg hμ_pos.le (hz_nonneg k ω)
    have h1 : μ * z k ω ≤ φ (z k ω) := hpl (z k ω) (hz_nonneg k ω)
    have h2 : a * (μ * z k ω) ≤ a * φ (z k ω) := mul_le_mul_of_nonneg_left h1 ha_pos.le
    have h3 : a * φ (z k ω) ≤ a_seq k * φ (z k ω) :=
      mul_le_mul_of_nonneg_right (ha_le k) (h0.trans h1)
    linarith [hχ_le k]
  have hstep_int : ∫ ω, z (k + 1) ω ∂ℙ ≤ ∫ ω, (z k ω - a * (μ * z k ω) + χ_bar) ∂ℙ := by
    calc
      ∫ ω, z (k + 1) ω ∂ℙ = ∫ ω, (ℙ[z (k + 1) | ℱ k]) ω ∂ℙ :=
        (integral_condExp (ℱ.le k)).symm
      _ ≤ ∫ ω, (z k ω - a * (μ * z k ω) + χ_bar) ∂ℙ :=
        integral_mono_ae integrable_condExp hint_rhs hae_le
  have hlin : ∫ ω, (z k ω - a * (μ * z k ω) + χ_bar) ∂ℙ =
      (∫ ω, z k ω ∂ℙ) - a * (μ * ∫ ω, z k ω ∂ℙ) + χ_bar := by
    rw [integral_add (f := fun ω ↦ z k ω - a * (μ * z k ω)) (g := fun _ ↦ χ_bar)
        ((hz_int k).sub ((hz_int k).const_mul μ |>.const_mul a)) (integrable_const χ_bar),
      integral_sub (f := z k) (g := fun ω ↦ a * (μ * z k ω)) (hz_int k)
        ((hz_int k).const_mul μ |>.const_mul a),
      integral_const_mul, integral_const_mul, integral_const]
    simp
  linarith

private lemma linear_pl_chi_bar_nonneg
    (m : ℕ → ℝ) (a μ χ_bar : ℝ)
    (ha_pos : 0 < a) (hμ_pos : 0 < μ)
    (hm_nonneg : ∀ k, 0 ≤ m k)
    (hm_rec : ∀ k, m (k + 1) ≤ m k - a * (μ * m k) + χ_bar) :
    0 ≤ χ_bar := by
  by_contra hχ_lt
  push Not at hχ_lt
  have hχ_neg_pos : 0 < -χ_bar := neg_pos.2 hχ_lt
  have hm_step : ∀ k, m (k + 1) ≤ m k + χ_bar := by
    intro k
    have h1 : 0 ≤ a * (μ * m k) := mul_nonneg ha_pos.le (mul_nonneg hμ_pos.le (hm_nonneg k))
    linarith [hm_rec k]
  have hm_bound : ∀ k : ℕ, m k ≤ m 0 + (k : ℝ) * χ_bar := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      linarith [hm_step k]
  obtain ⟨k, hk⟩ := exists_nat_gt (m 0 / (-χ_bar))
  have hk' : m 0 < (k : ℝ) * (-χ_bar) := (div_lt_iff₀ hχ_neg_pos).1 hk
  have hmk_neg : m k < 0 := by linarith [hm_bound k]
  exact absurd (hm_nonneg k) (not_le.2 hmk_neg)

/-- Sharp repaired finite-horizon input-to-state leakage bound under linear PL lower bound
`φ(r) ≥ μ r` and non-overshoot step-size condition `a * μ ≤ 1`: includes the decaying transient
term `(1 - a * μ) ^ T * 𝔼[z_0]`. -/
theorem iss_leakage_floor_finite_horizon_repaired
    {Ω : Type*} {m0 : MeasurableSpace Ω} (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (ℱ : Filtration ℕ m0) (z : ℕ → Ω → ℝ)
    (hz_nonneg : ∀ k ω, 0 ≤ z k ω)
    (hz_int : ∀ k, Integrable (z k) ℙ)
    (φ : ℝ → ℝ)
    (a_seq χ_seq : ℕ → ℝ) (a μ χ_bar : ℝ)
    (ha_pos : 0 < a) (hμ_pos : 0 < μ)
    (ha_le : ∀ k, a ≤ a_seq k)
    (hpl : ∀ r ≥ 0, μ * r ≤ φ r)
    (hχ_le : ∀ k, χ_seq k ≤ χ_bar)
    (hno_overshoot : a * μ ≤ 1)
    (hdiss : ∀ k, ℙ[z (k + 1) | ℱ k] ≤ᵐ[ℙ] fun ω ↦ z k ω - a_seq k * φ (z k ω) + χ_seq k)
    (T : ℕ) :
    ∫ ω, z T ω ∂ℙ ≤ (1 - a * μ) ^ T * (∫ ω, z 0 ω ∂ℙ) + χ_bar / (a * μ) := by
  let m : ℕ → ℝ := fun k ↦ ∫ ω, z k ω ∂ℙ
  have hm_nonneg : ∀ k, 0 ≤ m k := fun k ↦ integral_nonneg (hz_nonneg k)
  have hm_rec : ∀ k, m (k + 1) ≤ m k - a * (μ * m k) + χ_bar :=
    linear_pl_expectation_rec ℙ ℱ z hz_nonneg hz_int φ a_seq χ_seq a μ χ_bar
      ha_pos hμ_pos ha_le hpl hχ_le hdiss
  have hχ_nonneg : 0 ≤ χ_bar :=
    linear_pl_chi_bar_nonneg m a μ χ_bar ha_pos hμ_pos hm_nonneg hm_rec
  have haμ_pos : 0 < a * μ := mul_pos ha_pos hμ_pos
  let r_star : ℝ := χ_bar / (a * μ)
  have hr_nonneg : 0 ≤ r_star := div_nonneg hχ_nonneg haμ_pos.le
  have hχ_eq : χ_bar = a * μ * r_star := (mul_div_cancel₀ χ_bar haμ_pos.ne').symm
  let ρ : ℝ := 1 - a * μ
  have hρ_nonneg : 0 ≤ ρ := sub_nonneg.2 hno_overshoot
  have hdiff : ∀ k : ℕ, m k - r_star ≤ ρ ^ k * (m 0 - r_star) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : m (k + 1) - r_star ≤ ρ * (m k - r_star) := by
        have h1 : m (k + 1) ≤ m k - a * (μ * m k) + χ_bar := hm_rec k
        rw [hχ_eq] at h1
        have h2 : m k - a * (μ * m k) + a * μ * r_star - r_star = ρ * (m k - r_star) := by
          dsimp only [ρ]
          ring
        linarith
      calc
        m (k + 1) - r_star ≤ ρ * (m k - r_star) := hstep
        _ ≤ ρ * (ρ ^ k * (m 0 - r_star)) := mul_le_mul_of_nonneg_left ih hρ_nonneg
        _ = ρ ^ (k + 1) * (m 0 - r_star) := by ring
  have hT := hdiff T
  have hrem : 0 ≤ ρ ^ T * r_star := mul_nonneg (pow_nonneg hρ_nonneg T) hr_nonneg
  have hT' : m T ≤ ρ ^ T * m 0 + r_star := by linarith
  exact hT'

/-- Sharp repaired linear PL input-to-state leakage floor: under `φ(r) ≥ μ r` and the
non-overshoot step-size condition `a * μ ≤ 1`, `limsup_{k → ∞} 𝔼[z_k] ≤ χ_bar / (a * μ)`. -/
theorem iss_leakage_floor_linear_pl_repaired
    {Ω : Type*} {m0 : MeasurableSpace Ω} (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (ℱ : Filtration ℕ m0) (z : ℕ → Ω → ℝ)
    (hz_nonneg : ∀ k ω, 0 ≤ z k ω)
    (hz_int : ∀ k, Integrable (z k) ℙ)
    (φ : ℝ → ℝ)
    (a_seq χ_seq : ℕ → ℝ) (a μ χ_bar : ℝ)
    (ha_pos : 0 < a) (hμ_pos : 0 < μ)
    (ha_le : ∀ k, a ≤ a_seq k)
    (hpl : ∀ r ≥ 0, μ * r ≤ φ r)
    (hχ_le : ∀ k, χ_seq k ≤ χ_bar)
    (hno_overshoot : a * μ ≤ 1)
    (hdiss : ∀ k, ℙ[z (k + 1) | ℱ k] ≤ᵐ[ℙ] fun ω ↦ z k ω - a_seq k * φ (z k ω) + χ_seq k) :
    Filter.limsup (fun k ↦ ∫ ω, z k ω ∂ℙ) Filter.atTop ≤ χ_bar / (a * μ) := by
  let m : ℕ → ℝ := fun k ↦ ∫ ω, z k ω ∂ℙ
  have hm_nonneg : ∀ k, 0 ≤ m k := fun k ↦ integral_nonneg (hz_nonneg k)
  have hm_rec : ∀ k, m (k + 1) ≤ m k - a * (μ * m k) + χ_bar :=
    linear_pl_expectation_rec ℙ ℱ z hz_nonneg hz_int φ a_seq χ_seq a μ χ_bar
      ha_pos hμ_pos ha_le hpl hχ_le hdiss
  have hχ_nonneg : 0 ≤ χ_bar :=
    linear_pl_chi_bar_nonneg m a μ χ_bar ha_pos hμ_pos hm_nonneg hm_rec
  have hr_nonneg : 0 ≤ χ_bar / (a * μ) := div_nonneg hχ_nonneg (mul_pos ha_pos hμ_pos).le
  refine scalar_iss_limsup_le m (fun r ↦ μ * r) a χ_bar (χ_bar / (a * μ)) ha_pos
    (continuous_const.mul continuous_id) ((strictMono_id.const_mul hμ_pos).strictMonoOn (Set.Ici 0))
    hm_nonneg hr_nonneg ?_ hm_rec ?_
  · field_simp [ha_pos.ne', hμ_pos.ne']
  · intro x y _ hxy
    have h1 : 0 ≤ 1 - a * μ := sub_nonneg.2 hno_overshoot
    nlinarith

end Papers.arxiv_2607_03610
