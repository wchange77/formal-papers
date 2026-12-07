module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangyu Li, Xin Sun, Tianwei Hou, Anna Li,
   Yuanwei Liu, Arumugam Nallanathan, "Rate Maximization for Multi-Waveguide PASS: A
   Hierarchical User Scheduling and Joint Optimization Framework", arXiv:2605.29627 (v1),
   https://arxiv.org/abs/2605.29627v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29627.PhysicalModel
public import Papers.arxiv_2605_29627.BipartiteRounding
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signal Model and Joint Optimization Problem Formulation

This module formalizes the multi-pinching-antenna (PA) recursive directional-coupler signal model,
received SINR and TDMA sum-rate expressions, active-user schedule bijection, sequential PA
placement constraints, and joint optimization problem formulation for multi-waveguide
pinching-antenna systems (PASS).

## Main declarations
- `couplingCoeff`, `couplingCoeff_zero`, `couplingCoeff_succ`, `couplingCoeff_eq_prod`:
  Recursive multi-PA coupling coefficient `\xi_{m,n}` along a dielectric waveguide.
- `sum_sq_couplingCoeff_add_prod_cos_sq`, `couplingCoeff_eq_inv_sqrt`,
  `sum_sq_couplingCoeff_equalPower`: Power conservation across `N` sequentially coupled PAs and
  the equal-power coupling law `\xi_{m,n} = 1 / \sqrt{N}`.
- `precodingVec`, `propagatedSignal`, `powerBudgetLeft`, `radiatedSignal`,
  `effectiveWaveguideGain`, `sum_normSq_effectiveWaveguideGain_le`: Waveguide precoding,
  propagated and radiated PA signals, and passive waveguide energy bound.
- `channelInner`, `activeSlotSignal`, `receivedSignal`, `userSignalPower`, `userInterfPower`,
  `userSinr`, `userRate`, `sumRate`: Received signal, SINR, user rate, and system sum rate.
- `activeUser_unique_of_schedule`, `activeUserEquiv`, `sinr_eq_activeUser_form`: Unique active
  user per `(waveguide, time slot)` pair under orthogonal TDMA scheduling and equivalent SINR form.
- `erratum2_literal_eq42_discrepancy`: Explicit `M = 2`, `T = 2`, `K = 4` counterexample showing
  that replacing the interfering waveguide's scheduled user weight `w_{\kappa(i,t), i}` by
  `w_{k, i}` vanishes under `precodingVec` and disagrees with the true interference and SINR.
- `IsSeqPositions`, `posConstraintVec`, `posLowerBoundVec`, `isSeqPositions_iff_vec_ge`,
  `sum_lengths_le_of_isSeqPositions`, `strictMono_of_isSeqPositions`: Sequential PA placement
  constraints and vector representation `\mathbf{p}_m \ge \mathbf{a}_m`.
- `IsJointFeasible`, `jointSumRate`, `userSignalPower_le_upperBound`,
  `jointSumRate_le_upperBound`: Full joint optimization problem and information-theoretic sum-rate
  upper bound.

## Source correspondence
Formalizes Section II-C and Section III-A of Guangyu Li, Xin Sun, Tianwei Hou, Anna Li, Yuanwei
Liu, and Arumugam Nallanathan, *Rate Maximization for Multi-Waveguide PASS: A Hierarchical User
Scheduling and Joint Optimization Framework* (`arXiv:2605.29627v1`).

## Formalization Notes
In the power-allocation SINR formula of `arXiv:2605.29627v1`, the inter-waveguide interference
sum writes `w_{k,i}` (indexed by the victim user `k`) in place of `w_{\kappa(i,t), i}` (indexed by
the active user served by waveguide `i` in time slot `t`). As shown in
`erratum2_literal_eq42_discrepancy`, when user `k` is not paired with waveguide `i`
(`\delta_{k,i} = 0`), the precoding entry `w_{k,i} \delta_{k,i} \delta_{k,t}` vanishes while
waveguide `i` actually radiates `w_{\kappa(i,t), i}`.
-/

@[expose] public section

namespace Papers.arxiv_2605_29627

/-! ### Recursive Multi-PA Coupling Coefficient -/

/-- Recursive directional-coupler amplitude coefficient `\xi_{m,n}` of the `n`-th pinching
antenna along a waveguide with `N` PAs, coupling parameter `\chi`, and coupling lengths `L`. -/
noncomputable def couplingCoeff {N : ℕ} (χ : ℝ) (L : Fin N → ℝ) (n : Fin N) : ℝ :=
  (∏ i : Fin n.val, Real.cos (χ * L ⟨i.val, Nat.lt_trans i.isLt n.isLt⟩)) * Real.sin (χ * L n)

/-- Definitional unfolding of `couplingCoeff`. -/
theorem couplingCoeff_def {N : ℕ} (χ : ℝ) (L : Fin N → ℝ) (n : Fin N) :
    couplingCoeff χ L n =
      (∏ i : Fin n.val, Real.cos (χ * L ⟨i.val, Nat.lt_trans i.isLt n.isLt⟩)) *
        Real.sin (χ * L n) := rfl

/-- The first PA on a waveguide (`n = 0`) couples with amplitude `\sin(\chi L_0)`. -/
@[simp]
theorem couplingCoeff_zero {M : ℕ} (χ : ℝ) (L : Fin (M + 1) → ℝ) :
    couplingCoeff χ L 0 = Real.sin (χ * L 0) := by rw [← Fin.zero_eta]; simp [couplingCoeff]

/-- Indexed version of `couplingCoeff_zero` for arbitrary `0 < N`. -/
theorem couplingCoeff_mk_zero {N : ℕ} (χ : ℝ) (L : Fin N → ℝ) (hn : 0 < N) :
    couplingCoeff χ L ⟨0, hn⟩ = Real.sin (χ * L ⟨0, hn⟩) := by simp [couplingCoeff]

/-- Recursive step for `couplingCoeff`: shifting past PA `0` multiplies by `\cos(\chi L_0)`. -/
theorem couplingCoeff_succ {M : ℕ} (χ : ℝ) (L : Fin (M + 1) → ℝ) (n : Fin M) :
    couplingCoeff χ L n.succ = Real.cos (χ * L 0) * couplingCoeff χ (fun i => L i.succ) n := by
  simp only [couplingCoeff, Fin.val_succ, Fin.prod_univ_succ]; rw [mul_assoc]; rfl

/-- Equivalent `Finset.Iio` product form of `couplingCoeff`. -/
theorem couplingCoeff_eq_prod {N : ℕ} (χ : ℝ) (L : Fin N → ℝ) (n : Fin N) :
    couplingCoeff χ L n = (∏ i ∈ Finset.Iio n, Real.cos (χ * L i)) * Real.sin (χ * L n) := by
  rw [couplingCoeff_def]; congr 1
  refine Finset.prod_bij (fun (i : Fin n.val) _ => ⟨i.val, Nat.lt_trans i.isLt n.isLt⟩)
    (fun i _ => Finset.mem_Iio.mpr i.isLt) (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
    (fun b hb => ⟨⟨b.val, Fin.lt_def.mp (Finset.mem_Iio.mp hb)⟩,
      Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)

/-- Power conservation across `N` sequentially coupled PAs: the sum of squared coupling
coefficients plus the squared residual waveguide transmission factor equals `1`. -/
theorem sum_sq_couplingCoeff_add_prod_cos_sq (N : ℕ) (χ : ℝ) (L : Fin N → ℝ) :
    (∑ n : Fin N, (couplingCoeff χ L n) ^ 2) + (∏ i : Fin N, (Real.cos (χ * L i)) ^ 2) = 1 := by
  induction N with
  | zero => simp
  | succ M ih =>
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ]; simp only [couplingCoeff_zero, couplingCoeff_succ]
    have hsum : (∑ n : Fin M, (Real.cos (χ * L 0) * couplingCoeff χ (fun i => L i.succ) n) ^ 2) =
        (Real.cos (χ * L 0)) ^ 2 * ∑ n : Fin M, (couplingCoeff χ (fun i => L i.succ) n) ^ 2 := by
      simp_rw [mul_pow, ← Finset.mul_sum]
    calc
      Real.sin (χ * L 0) ^ 2 +
          (∑ n : Fin M, (Real.cos (χ * L 0) * couplingCoeff χ (fun i => L i.succ) n) ^ 2) +
          Real.cos (χ * L 0) ^ 2 * ∏ i : Fin M, Real.cos (χ * L i.succ) ^ 2
          = Real.sin (χ * L 0) ^ 2 + Real.cos (χ * L 0) ^ 2 *
              ((∑ n : Fin M, couplingCoeff χ (fun i => L i.succ) n ^ 2) +
                ∏ i : Fin M, Real.cos (χ * L i.succ) ^ 2) := by rw [hsum]; ring
      _ = 1 := by rw [ih (fun i => L i.succ), mul_one]; exact Real.sin_sq_add_cos_sq _

private lemma prod_cos_eq_sqrt_div {N : ℕ} (χ : ℝ) (L : Fin N → ℝ)
    (hsin : ∀ n : Fin N, Real.sin (χ * L n) = 1 / Real.sqrt (N - n.val))
    (hcos : ∀ n : Fin N, 0 ≤ Real.cos (χ * L n)) (hN : 0 < N) :
    ∀ (m : ℕ) (hm : m ≤ N),
      (∏ i : Fin m, Real.cos (χ * L ⟨i.val, lt_of_lt_of_le i.isLt hm⟩)) =
        Real.sqrt (((N : ℝ) - m) / N)
  | 0, _ => by have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; simp [div_self hN']
  | m + 1, hm => by
    have hm' : m ≤ N := Nat.le_of_succ_le hm; have ih := prod_cos_eq_sqrt_div χ L hsin hcos hN m hm'
    rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc]
    change (∏ i : Fin m, Real.cos (χ * L ⟨i.val, lt_of_lt_of_le i.isLt hm'⟩)) *
      Real.cos (χ * L ⟨m, hm⟩) = Real.sqrt (((N : ℝ) - ((m + 1 : ℕ) : ℝ)) / N)
    rw [ih]; let k : Fin N := ⟨m, hm⟩
    have hNm_pos : (0 : ℝ) < (N : ℝ) - m := by have : (m : ℝ) < N := Nat.cast_lt.mpr hm; linarith
    have hcos_sq : Real.cos (χ * L k) ^ 2 = ((N : ℝ) - m - 1) / ((N : ℝ) - m) := by
      rw [Real.cos_sq', hsin k, one_div_pow, Real.sq_sqrt hNm_pos.le]; field_simp [hNm_pos.ne']
    rw [← Real.sqrt_sq (hcos k), hcos_sq,
      ← Real.sqrt_mul (div_nonneg hNm_pos.le (Nat.cast_nonneg N))]
    have hmul : (((N : ℝ) - m) / N) * (((N : ℝ) - m - 1) / ((N : ℝ) - m)) =
        ((N : ℝ) - ((m + 1 : ℕ) : ℝ)) / N := by push_cast; field_simp [hNm_pos.ne']; ring
    rw [hmul]

/-- Equal-power coupling law: when `\sin(\chi L_{m,n}) = 1 / \sqrt{N - n}` and
`\cos(\chi L_{m,n}) \ge 0` for every PA `n`, every PA radiates an equal fraction `1 / \sqrt{N}`
of the incident amplitude. -/
theorem couplingCoeff_eq_inv_sqrt {N : ℕ} (χ : ℝ) (L : Fin N → ℝ)
    (hsin : ∀ n : Fin N, Real.sin (χ * L n) = 1 / Real.sqrt (N - n.val))
    (hcos : ∀ n : Fin N, 0 ≤ Real.cos (χ * L n)) (n : Fin N) :
    couplingCoeff χ L n = 1 / Real.sqrt N := by
  rw [couplingCoeff_def, prod_cos_eq_sqrt_div χ L hsin hcos
    (lt_of_le_of_lt (Nat.zero_le _) n.isLt) n.val n.isLt.le, hsin n]
  have hNn_pos : (0 : ℝ) < (N : ℝ) - n.val := by
    have : (n.val : ℝ) < N := Nat.cast_lt.mpr n.isLt; linarith
  rw [Real.sqrt_div hNn_pos.le N]; field_simp [(Real.sqrt_pos.mpr hNn_pos).ne']

/-- Under equal-power coupling (`0 < N`), the squared coupling coefficients across all `N` PAs
on a waveguide sum to `1`. -/
theorem sum_sq_couplingCoeff_equalPower {N : ℕ} (χ : ℝ) (L : Fin N → ℝ)
    (hsin : ∀ n : Fin N, Real.sin (χ * L n) = 1 / Real.sqrt (N - n.val))
    (hcos : ∀ n : Fin N, 0 ≤ Real.cos (χ * L n)) (hN : 0 < N) :
    ∑ n : Fin N, (couplingCoeff χ L n) ^ 2 = 1 := by
  simp_rw [couplingCoeff_eq_inv_sqrt χ L hsin hcos]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_div_pow]
  rw [Real.sq_sqrt (Nat.cast_nonneg N)]
  exact mul_one_div_cancel (Nat.cast_ne_zero.mpr hN.ne')

/-! ### Precoding, Propagated & Radiated Signals, and Effective Waveguide Gain -/

/-- Precoding vector entry `w_{k,m} \delta_{k,m} \delta_{k,t}` for waveguide `m`, time slot
`t`, and user `k`. -/
def precodingVec (K M T : ℕ) (w : Fin K → Fin M → ℂ) (δM : Fin K → Fin M → ℝ)
    (δT : Fin K → Fin T → ℝ) (m : Fin M) (t : Fin T) (k : Fin K) : ℂ :=
  w k m * (δM k m : ℂ) * (δT k t : ℂ)

@[simp, grind =]
theorem precodingVec_apply (K M T : ℕ) (w : Fin K → Fin M → ℂ) (δM : Fin K → Fin M → ℝ)
    (δT : Fin K → Fin T → ℝ) (m : Fin M) (t : Fin T) (k : Fin K) :
    precodingVec K M T w δM δT m t k = w k m * (δM k m : ℂ) * (δT k t : ℂ) := rfl

/-- Baseband signal `S_m(t) = \mathbf{w}_m(t)^T \mathbf{C}` propagated into waveguide `m` in
time slot `t`. -/
def propagatedSignal (K M T : ℕ) (w : Fin K → Fin M → ℂ) (δM : Fin K → Fin M → ℝ)
    (δT : Fin K → Fin T → ℝ) (code : Fin K → ℂ) (m : Fin M) (t : Fin T) : ℂ :=
  ∑ k : Fin K, precodingVec K M T w δM δT m t k * code k

@[simp, grind =]
theorem propagatedSignal_def (K M T : ℕ) (w : Fin K → Fin M → ℂ) (δM : Fin K → Fin M → ℝ)
    (δT : Fin K → Fin T → ℝ) (code : Fin K → ℂ) (m : Fin M) (t : Fin T) :
    propagatedSignal K M T w δM δT code m t =
      ∑ k : Fin K, precodingVec K M T w δM δT m t k * code k := rfl

/-- Total transmit power `\sum_{m=1}^M \|\mathbf{w}_m(t)\|^2` across all `M` waveguides in time
slot `t`. -/
noncomputable def powerBudgetLeft (K M T : ℕ) (w : Fin K → Fin M → ℂ) (δM : Fin K → Fin M → ℝ)
    (δT : Fin K → Fin T → ℝ) (t : Fin T) : ℝ :=
  ∑ m : Fin M, ∑ k : Fin K, ‖precodingVec K M T w δM δT m t k‖ ^ 2

@[simp, grind =]
theorem powerBudgetLeft_def (K M T : ℕ) (w : Fin K → Fin M → ℂ) (δM : Fin K → Fin M → ℝ)
    (δT : Fin K → Fin T → ℝ) (t : Fin T) :
    powerBudgetLeft K M T w δM δT t =
      ∑ m : Fin M, ∑ k : Fin K, ‖precodingVec K M T w δM δT m t k‖ ^ 2 := rfl

/-- Signal `s_{m,n}(t)` radiated by the `n`-th PA on waveguide `m` in time slot `t`. -/
noncomputable def radiatedSignal (g : PassGeometry) (γ_g : ℂ) (x_m L_m : Fin g.N → ℝ)
    (S_mt : ℂ) (n : Fin g.N) : ℂ :=
  (couplingCoeff g.chi L_m n : ℂ) *
    Complex.exp (-γ_g * (x_m n : ℂ) - Complex.I * (Real.pi / 2)) * S_mt

@[simp, grind =]
theorem radiatedSignal_apply (g : PassGeometry) (γ_g : ℂ) (x_m L_m : Fin g.N → ℝ)
    (S_mt : ℂ) (n : Fin g.N) :
    radiatedSignal g γ_g x_m L_m S_mt n = (couplingCoeff g.chi L_m n : ℂ) *
      Complex.exp (-γ_g * (x_m n : ℂ) - Complex.I * (Real.pi / 2)) * S_mt := rfl

/-- Under equal-power coupling, the radiated signal at the `n`-th PA simplifies to
`(1 / \sqrt{N}) e^{-\gamma_g x_{m,n} - j \pi / 2} S_m(t)`. -/
theorem radiatedSignal_eq_equalPower (g : PassGeometry) (γ_g : ℂ) (x_m L_m : Fin g.N → ℝ)
    (S_mt : ℂ) (hsin : ∀ n : Fin g.N, Real.sin (g.chi * L_m n) = 1 / Real.sqrt (g.N - n.val))
    (hcos : ∀ n : Fin g.N, 0 ≤ Real.cos (g.chi * L_m n)) (n : Fin g.N) :
    radiatedSignal g γ_g x_m L_m S_mt n = (1 / (Real.sqrt g.N : ℂ)) *
      Complex.exp (-γ_g * (x_m n : ℂ) - Complex.I * (Real.pi / 2)) * S_mt := by
  rw [radiatedSignal_apply, couplingCoeff_eq_inv_sqrt g.chi L_m hsin hcos n]; push_cast; rfl

/-- Effective in-waveguide propagation and coupling gain `g_{m,n}` for the `n`-th PA on
waveguide `m`. -/
noncomputable def effectiveWaveguideGain (g : PassGeometry) (γ_g : ℂ)
    (x_m L_m : Fin g.N → ℝ) (n : Fin g.N) : ℂ :=
  (couplingCoeff g.chi L_m n : ℂ) * Complex.exp (-γ_g * (x_m n : ℂ) - Complex.I * (Real.pi / 2))

@[simp, grind =]
theorem effectiveWaveguideGain_apply (g : PassGeometry) (γ_g : ℂ)
    (x_m L_m : Fin g.N → ℝ) (n : Fin g.N) :
    effectiveWaveguideGain g γ_g x_m L_m n = (couplingCoeff g.chi L_m n : ℂ) *
      Complex.exp (-γ_g * (x_m n : ℂ) - Complex.I * (Real.pi / 2)) := rfl

theorem radiatedSignal_eq_effectiveGain (g : PassGeometry) (γ_g : ℂ)
    (x_m L_m : Fin g.N → ℝ) (S_mt : ℂ) (n : Fin g.N) :
    radiatedSignal g γ_g x_m L_m S_mt n = effectiveWaveguideGain g γ_g x_m L_m n * S_mt := rfl

/-- Passive waveguide energy bound: for `\mathrm{Re}(\gamma_g) \ge 0` and `x_{m,n} \ge 0`, the
total squared effective waveguide gain across all `N` PAs on waveguide `m` is at most `1`. -/
theorem sum_normSq_effectiveWaveguideGain_le (g : PassGeometry) (γ_g : ℂ)
    (x_m L_m : Fin g.N → ℝ) (hγ : 0 ≤ γ_g.re) (hx : ∀ n : Fin g.N, 0 ≤ x_m n) :
    ∑ n : Fin g.N, ‖effectiveWaveguideGain g γ_g x_m L_m n‖ ^ 2 ≤ 1 := by
  have hterm : ∀ n : Fin g.N,
      ‖effectiveWaveguideGain g γ_g x_m L_m n‖ ^ 2 ≤ (couplingCoeff g.chi L_m n) ^ 2 := by
    intro n
    rw [effectiveWaveguideGain_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Complex.norm_exp]
    have hre : (-γ_g * (x_m n : ℂ) - Complex.I * (Real.pi / 2)).re = -(γ_g.re * x_m n) := by
      simp [Complex.mul_re]
    rw [hre]
    have hexp_le : Real.exp (-(γ_g.re * x_m n)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hγ (hx n)))
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [Real.exp_pos (-(γ_g.re * x_m n))])
  have hprod_nonneg : 0 ≤ ∏ i : Fin g.N, (Real.cos (g.chi * L_m i)) ^ 2 :=
    Finset.prod_nonneg (fun i _ => sq_nonneg _)
  linarith [Finset.sum_le_sum (fun n (_ : n ∈ Finset.univ) => hterm n),
    sum_sq_couplingCoeff_add_prod_cos_sq g.N g.chi L_m]

/-! ### Received Signal, SINR, Sum Rate, and Active-User Schedule Equivalence -/

/-- Inner product `\mathbf{h}_{i,k}^T \mathbf{g}_i` combining the free-space LoS channel
vector and the effective waveguide gain between waveguide `i` and user `k`. -/
noncomputable def channelInner (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ)
    (paX : Fin g.M → Fin g.N → ℝ) (i : Fin g.M) (k : Fin g.numUsers) : ℂ :=
  ∑ n : Fin g.N, losChannelVec g (userXY k 0) (userXY k 1) i (paX i) n *
    effectiveWaveguideGain g γ_g (paX i) (g.paLength i) n

@[simp, grind =]
theorem channelInner_apply (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ)
    (paX : Fin g.M → Fin g.N → ℝ) (i : Fin g.M) (k : Fin g.numUsers) :
    channelInner g userXY γ_g paX i k =
      ∑ n : Fin g.N, losChannelVec g (userXY k 0) (userXY k 1) i (paX i) n *
        effectiveWaveguideGain g γ_g (paX i) (g.paLength i) n := rfl

/-- Unit-symbol waveguide input signal `\sum_{u} w_{u,i} \delta_{u,i} \delta_{u,t}` on
waveguide `i` in time slot `t`. -/
def activeSlotSignal (g : PassGeometry) (w : Fin g.numUsers → Fin g.M → ℂ)
    (δM : Fin g.numUsers → Fin g.M → ℝ) (δT : Fin g.numUsers → Fin g.T → ℝ)
    (i : Fin g.M) (t : Fin g.T) : ℂ :=
  ∑ u : Fin g.numUsers, precodingVec g.numUsers g.M g.T w δM δT i t u

@[simp, grind =]
theorem activeSlotSignal_apply (g : PassGeometry) (w : Fin g.numUsers → Fin g.M → ℂ)
    (δM : Fin g.numUsers → Fin g.M → ℝ) (δT : Fin g.numUsers → Fin g.T → ℝ)
    (i : Fin g.M) (t : Fin g.T) :
    activeSlotSignal g w δM δT i t =
      ∑ u : Fin g.numUsers, precodingVec g.numUsers g.M g.T w δM δT i t u := rfl

/-- Received baseband signal `y_{m,k}(t)` at user `k` paired with waveguide `m` in time slot
`t`, decomposing into desired signal, inter-waveguide interference, and additive noise `n_k`. -/
noncomputable def receivedSignal (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ)
    (paX : Fin g.M → Fin g.N → ℝ) (w : Fin g.numUsers → Fin g.M → ℂ)
    (δM : Fin g.numUsers → Fin g.M → ℝ) (δT : Fin g.numUsers → Fin g.T → ℝ)
    (code : Fin g.numUsers → ℂ) (n_k : ℂ) (m : Fin g.M) (k : Fin g.numUsers) (t : Fin g.T) : ℂ :=
  (∑ n : Fin g.N, losChannelVec g (userXY k 0) (userXY k 1) m (paX m) n *
    radiatedSignal g γ_g (paX m) (g.paLength m)
      (propagatedSignal g.numUsers g.M g.T w δM δT code m t) n) +
  (∑ i ∈ Finset.univ.erase m, ∑ n : Fin g.N,
    losChannelVec g (userXY k 0) (userXY k 1) i (paX i) n *
      radiatedSignal g γ_g (paX i) (g.paLength i)
        (propagatedSignal g.numUsers g.M g.T w δM δT code i t) n) + n_k

theorem receivedSignal_def (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ)
    (paX : Fin g.M → Fin g.N → ℝ) (w : Fin g.numUsers → Fin g.M → ℂ)
    (δM : Fin g.numUsers → Fin g.M → ℝ) (δT : Fin g.numUsers → Fin g.T → ℝ)
    (code : Fin g.numUsers → ℂ) (n_k : ℂ) (m : Fin g.M) (k : Fin g.numUsers) (t : Fin g.T) :
    receivedSignal g userXY γ_g paX w δM δT code n_k m k t =
      (∑ n : Fin g.N, losChannelVec g (userXY k 0) (userXY k 1) m (paX m) n *
        radiatedSignal g γ_g (paX m) (g.paLength m)
          (propagatedSignal g.numUsers g.M g.T w δM δT code m t) n) +
      (∑ i ∈ Finset.univ.erase m, ∑ n : Fin g.N,
        losChannelVec g (userXY k 0) (userXY k 1) i (paX i) n *
          radiatedSignal g γ_g (paX i) (g.paLength i)
            (propagatedSignal g.numUsers g.M g.T w δM δT code i t) n) + n_k := rfl

/-- Compact representation of `receivedSignal` in terms of `channelInner` and
`propagatedSignal`. -/
theorem receivedSignal_eq_sum (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ)
    (paX : Fin g.M → Fin g.N → ℝ) (w : Fin g.numUsers → Fin g.M → ℂ)
    (δM : Fin g.numUsers → Fin g.M → ℝ) (δT : Fin g.numUsers → Fin g.T → ℝ)
    (code : Fin g.numUsers → ℂ) (n_k : ℂ) (m : Fin g.M) (k : Fin g.numUsers) (t : Fin g.T) :
    receivedSignal g userXY γ_g paX w δM δT code n_k m k t =
      (∑ i : Fin g.M, channelInner g userXY γ_g paX i k *
        propagatedSignal g.numUsers g.M g.T w δM δT code i t) + n_k := by
  rw [receivedSignal_def]
  have hterm : ∀ i : Fin g.M,
      (∑ n : Fin g.N, losChannelVec g (userXY k 0) (userXY k 1) i (paX i) n *
        radiatedSignal g γ_g (paX i) (g.paLength i)
          (propagatedSignal g.numUsers g.M g.T w δM δT code i t) n) =
        channelInner g userXY γ_g paX i k *
          propagatedSignal g.numUsers g.M g.T w δM δT code i t := fun i => by
    simp_rw [radiatedSignal_eq_effectiveGain, ← mul_assoc, ← Finset.sum_mul, channelInner_apply]
  rw [hterm m, Finset.sum_congr rfl (fun i _ => hterm i), Finset.add_sum_erase Finset.univ
    (fun i => channelInner g userXY γ_g paX i k *
      propagatedSignal g.numUsers g.M g.T w δM δT code i t) (Finset.mem_univ m)]

/-- Desired signal power `|\mathbf{h}_{m,k}^T \mathbf{s}_m(t)|^2` received by user `k` from
waveguide `m` in time slot `t`. -/
noncomputable def userSignalPower (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ)
    (γ_g : ℂ) (paX : Fin g.M → Fin g.N → ℝ) (w : Fin g.numUsers → Fin g.M → ℂ)
    (δM : Fin g.numUsers → Fin g.M → ℝ) (δT : Fin g.numUsers → Fin g.T → ℝ) (m : Fin g.M)
    (k : Fin g.numUsers) (t : Fin g.T) : ℝ :=
  ‖∑ n : Fin g.N, losChannelVec g (userXY k 0) (userXY k 1) m (paX m) n *
    radiatedSignal g γ_g (paX m) (g.paLength m) (activeSlotSignal g w δM δT m t) n‖ ^ 2

theorem userSignalPower_def (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ)
    (paX : Fin g.M → Fin g.N → ℝ) (w : Fin g.numUsers → Fin g.M → ℂ)
    (δM : Fin g.numUsers → Fin g.M → ℝ) (δT : Fin g.numUsers → Fin g.T → ℝ) (m : Fin g.M)
    (k : Fin g.numUsers) (t : Fin g.T) :
    userSignalPower g userXY γ_g paX w δM δT m k t =
      ‖∑ n : Fin g.N, losChannelVec g (userXY k 0) (userXY k 1) m (paX m) n *
        radiatedSignal g γ_g (paX m) (g.paLength m) (activeSlotSignal g w δM δT m t) n‖ ^ 2 := rfl

@[simp, grind =]
theorem userSignalPower_eq (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ)
    (paX : Fin g.M → Fin g.N → ℝ) (w : Fin g.numUsers → Fin g.M → ℂ)
    (δM : Fin g.numUsers → Fin g.M → ℝ) (δT : Fin g.numUsers → Fin g.T → ℝ) (m : Fin g.M)
    (k : Fin g.numUsers) (t : Fin g.T) :
    userSignalPower g userXY γ_g paX w δM δT m k t =
      ‖channelInner g userXY γ_g paX m k * activeSlotSignal g w δM δT m t‖ ^ 2 := by
  rw [userSignalPower_def]; congr 2
  simp_rw [radiatedSignal_eq_effectiveGain, ← mul_assoc, ← Finset.sum_mul, channelInner_apply]

/-- Inter-waveguide interference power
`\left|\sum_{i \neq m} \mathbf{h}_{i,k}^T \mathbf{s}_i(t)\right|^2` experienced by user `k`
paired with waveguide `m` in time slot `t`. -/
noncomputable def userInterfPower (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ)
    (γ_g : ℂ) (paX : Fin g.M → Fin g.N → ℝ) (w : Fin g.numUsers → Fin g.M → ℂ)
    (δM : Fin g.numUsers → Fin g.M → ℝ) (δT : Fin g.numUsers → Fin g.T → ℝ) (m : Fin g.M)
    (k : Fin g.numUsers) (t : Fin g.T) : ℝ :=
  ‖∑ i ∈ Finset.univ.erase m, ∑ n : Fin g.N,
    losChannelVec g (userXY k 0) (userXY k 1) i (paX i) n *
      radiatedSignal g γ_g (paX i) (g.paLength i) (activeSlotSignal g w δM δT i t) n‖ ^ 2

theorem userInterfPower_def (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ)
    (paX : Fin g.M → Fin g.N → ℝ) (w : Fin g.numUsers → Fin g.M → ℂ)
    (δM : Fin g.numUsers → Fin g.M → ℝ) (δT : Fin g.numUsers → Fin g.T → ℝ) (m : Fin g.M)
    (k : Fin g.numUsers) (t : Fin g.T) :
    userInterfPower g userXY γ_g paX w δM δT m k t =
      ‖∑ i ∈ Finset.univ.erase m, ∑ n : Fin g.N,
        losChannelVec g (userXY k 0) (userXY k 1) i (paX i) n *
          radiatedSignal g γ_g (paX i) (g.paLength i)
            (activeSlotSignal g w δM δT i t) n‖ ^ 2 := rfl

@[simp, grind =]
theorem userInterfPower_eq (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ)
    (paX : Fin g.M → Fin g.N → ℝ) (w : Fin g.numUsers → Fin g.M → ℂ)
    (δM : Fin g.numUsers → Fin g.M → ℝ) (δT : Fin g.numUsers → Fin g.T → ℝ) (m : Fin g.M)
    (k : Fin g.numUsers) (t : Fin g.T) :
    userInterfPower g userXY γ_g paX w δM δT m k t =
      ‖∑ i ∈ Finset.univ.erase m,
        channelInner g userXY γ_g paX i k * activeSlotSignal g w δM δT i t‖ ^ 2 := by
  rw [userInterfPower_def]; congr 2; refine Finset.sum_congr rfl (fun i _ => ?_)
  simp_rw [radiatedSignal_eq_effectiveGain, ← mul_assoc, ← Finset.sum_mul, channelInner_apply]

/-- Signal-to-interference-plus-noise ratio `\mathrm{SINR}_{m,k}(t)` for user `k` served by
waveguide `m` in time slot `t` with AWGN noise power `\sigma^2`. -/
noncomputable def userSinr (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ)
    (paX : Fin g.M → Fin g.N → ℝ) (σSq : ℝ) (w : Fin g.numUsers → Fin g.M → ℂ)
    (δM : Fin g.numUsers → Fin g.M → ℝ) (δT : Fin g.numUsers → Fin g.T → ℝ) (m : Fin g.M)
    (k : Fin g.numUsers) (t : Fin g.T) : ℝ :=
  userSignalPower g userXY γ_g paX w δM δT m k t /
    (userInterfPower g userXY γ_g paX w δM δT m k t + σSq)

theorem userSinr_def (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ)
    (paX : Fin g.M → Fin g.N → ℝ) (σSq : ℝ) (w : Fin g.numUsers → Fin g.M → ℂ)
    (δM : Fin g.numUsers → Fin g.M → ℝ) (δT : Fin g.numUsers → Fin g.T → ℝ) (m : Fin g.M)
    (k : Fin g.numUsers) (t : Fin g.T) :
    userSinr g userXY γ_g paX σSq w δM δT m k t =
      userSignalPower g userXY γ_g paX w δM δT m k t /
        (userInterfPower g userXY γ_g paX w δM δT m k t + σSq) := rfl

/-- Achievable TDMA user information rate `(1 / T) \log_2(1 + \mathrm{SINR})` in bps/Hz. -/
noncomputable def userRate (T : ℕ) (sinr : ℝ) : ℝ := (1 / (T : ℝ)) * Real.logb 2 (1 + sinr)

@[simp, grind =]
theorem userRate_def (T : ℕ) (sinr : ℝ) :
    userRate T sinr = (1 / (T : ℝ)) * Real.logb 2 (1 + sinr) := rfl

/-- System sum rate `\sum_{k=1}^K R_k` across all `K = T \cdot M` users given waveguide
pairing `m_of` and time-slot assignment `t_of`. -/
noncomputable def sumRate (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ)
    (paX : Fin g.M → Fin g.N → ℝ) (σSq : ℝ) (w : Fin g.numUsers → Fin g.M → ℂ)
    (δM : Fin g.numUsers → Fin g.M → ℝ) (δT : Fin g.numUsers → Fin g.T → ℝ)
    (m_of : Fin g.numUsers → Fin g.M) (t_of : Fin g.numUsers → Fin g.T) : ℝ :=
  ∑ k : Fin g.numUsers, userRate g.T (userSinr g userXY γ_g paX σSq w δM δT (m_of k) k (t_of k))

@[simp, grind =]
theorem sumRate_def (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ)
    (paX : Fin g.M → Fin g.N → ℝ) (σSq : ℝ) (w : Fin g.numUsers → Fin g.M → ℂ)
    (δM : Fin g.numUsers → Fin g.M → ℝ) (δT : Fin g.numUsers → Fin g.T → ℝ)
    (m_of : Fin g.numUsers → Fin g.M) (t_of : Fin g.numUsers → Fin g.T) :
    sumRate g userXY γ_g paX σSq w δM δT m_of t_of =
      ∑ k : Fin g.numUsers,
        userRate g.T (userSinr g userXY γ_g paX σSq w δM δT (m_of k) k (t_of k)) := rfl

/-- Under feasible binary waveguide pairing `\delta_M`, feasible binary slot selection
`\delta_T`, and single-user-per-(waveguide, slot) orthogonality, each `(m, t)` pair serves a
unique user `u`. -/
theorem activeUser_unique_of_schedule (M T : ℕ) (δM : Fin (T * M) → Fin M → ℝ)
    (δT : Fin (T * M) → Fin T → ℝ) (hδM : IsBinaryBipartiteAssign (T * M) M T δM)
    (hδT : IsBinarySlotAssign (T * M) M T δT)
    (horth : ∀ m : Fin M, ∀ t : Fin T, (∑ u : Fin (T * M), δM u m * δT u t) ≤ 1)
    (m : Fin M) (t : Fin T) : ∃! u : Fin (T * M), δM u m = 1 ∧ δT u t = 1 := by
  classical
  rw [isBinaryBipartiteAssign_def] at hδM
  rw [isBinarySlotAssign_iff_bipartite, isBinaryBipartiteAssign_def] at hδT
  rcases hδM with ⟨hM01, hMrow, _⟩; rcases hδT with ⟨hT01, hTrow, _⟩
  let S : Fin M → Fin T → Finset (Fin (T * M)) :=
    fun m' t' => Finset.univ.filter (fun u => δM u m' = 1 ∧ δT u t' = 1)
  have hsum_card : ∀ m' t', (∑ u : Fin (T * M), δM u m' * δT u t') = ((S m' t').card : ℝ) := by
    intro m' t'
    have hterm : ∀ u : Fin (T * M),
        δM u m' * δT u t' = if u ∈ S m' t' then (1 : ℝ) else 0 := fun u => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h
      · rw [h.1, h.2, mul_one]
      · rcases hM01 u m' with h0 | h1
        · rw [h0, zero_mul]
        · rcases hT01 u t' with h0' | h1'
          · rw [h0', mul_zero]
          · exact False.elim (h ⟨h1, h1'⟩)
    simp_rw [hterm]; simp
  have hcard_le : ∀ p : Fin M × Fin T, (S p.1 p.2).card ≤ 1 := fun p =>
    Nat.cast_le.mp (by rw [← hsum_card p.1 p.2]; simpa using horth p.1 p.2)
  have htotal_real : (∑ p : Fin M × Fin T, ((S p.1 p.2).card : ℝ)) = ((T * M : ℕ) : ℝ) := by
    rw [Fintype.sum_prod_type]; simp_rw [← hsum_card]
    calc
      (∑ m' : Fin M, ∑ t' : Fin T, ∑ u : Fin (T * M), δM u m' * δT u t')
          = ∑ m' : Fin M, ∑ u : Fin (T * M), ∑ t' : Fin T, δM u m' * δT u t' :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ u : Fin (T * M), (∑ m' : Fin M, δM u m') * (∑ t' : Fin T, δT u t') := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl
                (fun _ _ => by simp_rw [← Finset.mul_sum, ← Finset.sum_mul])
      _ = ((T * M : ℕ) : ℝ) := by simp [hMrow, hTrow]
  have htotal_nat : (∑ p : Fin M × Fin T, (S p.1 p.2).card) = ∑ _p : Fin M × Fin T, 1 := by
    have hcast : ((∑ p : Fin M × Fin T, (S p.1 p.2).card : ℕ) : ℝ) = ((T * M : ℕ) : ℝ) := by
      rw [Nat.cast_sum]; exact htotal_real
    simpa [mul_comm] using (Nat.cast_injective hcast)
  obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp
    ((Finset.sum_eq_sum_iff_of_le (fun p _ => hcard_le p)).mp htotal_nat (m, t) (Finset.mem_univ _))
  have hu₀_mem : u₀ ∈ S m t := by rw [hu₀]; exact Finset.mem_singleton_self u₀
  refine ⟨u₀, (Finset.mem_filter.mp hu₀_mem).2, fun u hu => ?_⟩
  have hmem : u ∈ S m t := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
  rw [hu₀, Finset.mem_singleton] at hmem; exact hmem

/-- Bijection between `(waveguide, time slot)` pairs `Fin M × Fin T` and users `Fin (T * M)`
induced by a feasible orthogonal schedule `(δM, δT)`. -/
noncomputable def activeUserEquiv (M T : ℕ) (δM : Fin (T * M) → Fin M → ℝ)
    (δT : Fin (T * M) → Fin T → ℝ) (hδM : IsBinaryBipartiteAssign (T * M) M T δM)
    (hδT : IsBinarySlotAssign (T * M) M T δT)
    (horth : ∀ m : Fin M, ∀ t : Fin T, (∑ u : Fin (T * M), δM u m * δT u t) ≤ 1) :
    Fin M × Fin T ≃ Fin (T * M) := by
  classical
  let toFun : Fin M × Fin T → Fin (T * M) := fun p =>
    Classical.choose (activeUser_unique_of_schedule M T δM δT hδM hδT horth p.1 p.2).exists
  have hspec : ∀ p : Fin M × Fin T, δM (toFun p) p.1 = 1 ∧ δT (toFun p) p.2 = 1 := fun p =>
    Classical.choose_spec (activeUser_unique_of_schedule M T δM δT hδM hδT horth p.1 p.2).exists
  have huniq : ∀ {B : Type} [Fintype B] (f : B → ℝ), (∀ b, f b = 0 ∨ f b = 1) →
      ∑ b, f b = 1 → ∀ b₁ b₂, f b₁ = 1 → f b₂ = 1 → b₁ = b₂ := by
    intro B _ f h01 hsum b₁ b₂ hb₁ hb₂; by_contra hne
    have hnonneg : ∀ b, 0 ≤ f b := fun b => by rcases h01 b with h0 | h1 <;> linarith
    linarith [Finset.add_le_sum (fun b _ => hnonneg b)
      (Finset.mem_univ b₁) (Finset.mem_univ b₂) hne]
  have hM' := (isBinaryBipartiteAssign_def (T * M) M T δM).mp hδM
  have hT' := (isBinaryBipartiteAssign_def (T * M) T M δT).mp
    ((isBinarySlotAssign_iff_bipartite (T * M) M T δT).mp hδT)
  have hinj : Function.Injective toFun := by
    rintro ⟨m₁, t₁⟩ ⟨m₂, t₂⟩ heq
    have hs₁ := hspec (m₁, t₁); have hs₂ := hspec (m₂, t₂); rw [heq] at hs₁
    exact Prod.ext (huniq (δM _) (hM'.1 _) (hM'.2.1 _) _ _ hs₁.1 hs₂.1)
      (huniq (δT _) (hT'.1 _) (hT'.2.1 _) _ _ hs₁.2 hs₂.2)
  exact Equiv.ofBijective toFun
    ((Fintype.bijective_iff_injective_and_card toFun).mpr ⟨hinj, by simp [mul_comm]⟩)

theorem activeUserEquiv_apply_spec (M T : ℕ) (δM : Fin (T * M) → Fin M → ℝ)
    (δT : Fin (T * M) → Fin T → ℝ) (hδM : IsBinaryBipartiteAssign (T * M) M T δM)
    (hδT : IsBinarySlotAssign (T * M) M T δT)
    (horth : ∀ m : Fin M, ∀ t : Fin T, (∑ u : Fin (T * M), δM u m * δT u t) ≤ 1)
    (m : Fin M) (t : Fin T) :
    δM (activeUserEquiv M T δM δT hδM hδT horth (m, t)) m = 1 ∧
      δT (activeUserEquiv M T δM δT hδM hδT horth (m, t)) t = 1 := by
  classical
  dsimp only [activeUserEquiv]; rw [Equiv.ofBijective_apply]
  exact Classical.choose_spec (activeUser_unique_of_schedule M T δM δT hδM hδT horth m t).exists

theorem activeUserEquiv_eq_iff (M T : ℕ) (δM : Fin (T * M) → Fin M → ℝ)
    (δT : Fin (T * M) → Fin T → ℝ) (hδM : IsBinaryBipartiteAssign (T * M) M T δM)
    (hδT : IsBinarySlotAssign (T * M) M T δT)
    (horth : ∀ m : Fin M, ∀ t : Fin T, (∑ u : Fin (T * M), δM u m * δT u t) ≤ 1)
    (m : Fin M) (t : Fin T) (u : Fin (T * M)) :
    activeUserEquiv M T δM δT hδM hδT horth (m, t) = u ↔ δM u m = 1 ∧ δT u t = 1 :=
  ⟨fun h => h ▸ activeUserEquiv_apply_spec M T δM δT hδM hδT horth m t,
   fun hu => (activeUser_unique_of_schedule M T δM δT hδM hδT horth m t).unique
     (activeUserEquiv_apply_spec M T δM δT hδM hδT horth m t) hu⟩

/-- Bijection between `(waveguide, time slot)` pairs `Fin g.M × Fin g.T` and users
`Fin g.numUsers` induced by a feasible orthogonal schedule on `g`. -/
noncomputable def passScheduleEquiv (g : PassGeometry) (δM : Fin g.numUsers → Fin g.M → ℝ)
    (δT : Fin g.numUsers → Fin g.T → ℝ) (hδM : IsBinaryBipartiteAssign g.numUsers g.M g.T δM)
    (hδT : IsBinarySlotAssign g.numUsers g.M g.T δT)
    (horth : ∀ m : Fin g.M, ∀ t : Fin g.T, (∑ u : Fin g.numUsers, δM u m * δT u t) ≤ 1) :
    Fin g.M × Fin g.T ≃ Fin g.numUsers :=
  let e : Fin (g.T * g.M) ≃ Fin g.numUsers := (Fin.castOrderIso g.numUsers_def.symm).toEquiv
  let δM' : Fin (g.T * g.M) → Fin g.M → ℝ := fun u m => δM (e u) m
  let δT' : Fin (g.T * g.M) → Fin g.T → ℝ := fun u t => δT (e u) t
  have hδM' : IsBinaryBipartiteAssign (g.T * g.M) g.M g.T δM' := by
    rw [isBinaryBipartiteAssign_def] at hδM ⊢
    exact ⟨fun u m => hδM.1 (e u) m, fun u => hδM.2.1 (e u), fun m => by
      rw [Fintype.sum_equiv e (fun u => δM' u m) (fun u => δM u m) (fun _ => rfl)]; exact hδM.2.2 m⟩
  have hδT' : IsBinarySlotAssign (g.T * g.M) g.M g.T δT' := by
    rw [isBinarySlotAssign_iff_bipartite, isBinaryBipartiteAssign_def] at hδT ⊢
    exact ⟨fun u t => hδT.1 (e u) t, fun u => hδT.2.1 (e u), fun t => by
      rw [Fintype.sum_equiv e (fun u => δT' u t) (fun u => δT u t) (fun _ => rfl)]; exact hδT.2.2 t⟩
  have horth' : ∀ m t, (∑ u : Fin (g.T * g.M), δM' u m * δT' u t) ≤ 1 := fun m t => by
    rw [Fintype.sum_equiv e (fun u => δM' u m * δT' u t) (fun u => δM u m * δT u t)
      (fun _ => rfl)]; exact horth m t
  (activeUserEquiv g.M g.T δM' δT' hδM' hδT' horth').trans e

theorem passScheduleEquiv_spec (g : PassGeometry) (δM : Fin g.numUsers → Fin g.M → ℝ)
    (δT : Fin g.numUsers → Fin g.T → ℝ) (hδM : IsBinaryBipartiteAssign g.numUsers g.M g.T δM)
    (hδT : IsBinarySlotAssign g.numUsers g.M g.T δT)
    (horth : ∀ m : Fin g.M, ∀ t : Fin g.T, (∑ u : Fin g.numUsers, δM u m * δT u t) ≤ 1)
    (m : Fin g.M) (t : Fin g.T) :
    δM (passScheduleEquiv g δM δT hδM hδT horth (m, t)) m = 1 ∧
      δT (passScheduleEquiv g δM δT hδM hδT horth (m, t)) t = 1 := by
  dsimp only [passScheduleEquiv]; rw [Equiv.trans_apply]
  exact activeUserEquiv_apply_spec g.M g.T _ _ _ _ _ m t

theorem passScheduleEquiv_eq_iff (g : PassGeometry) (δM : Fin g.numUsers → Fin g.M → ℝ)
    (δT : Fin g.numUsers → Fin g.T → ℝ) (hδM : IsBinaryBipartiteAssign g.numUsers g.M g.T δM)
    (hδT : IsBinarySlotAssign g.numUsers g.M g.T δT)
    (horth : ∀ m : Fin g.M, ∀ t : Fin g.T, (∑ u : Fin g.numUsers, δM u m * δT u t) ≤ 1)
    (m : Fin g.M) (t : Fin g.T) (u : Fin g.numUsers) :
    passScheduleEquiv g δM δT hδM hδT horth (m, t) = u ↔ δM u m = 1 ∧ δT u t = 1 := by
  dsimp only [passScheduleEquiv]
  let e : Fin (g.T * g.M) ≃ Fin g.numUsers := (Fin.castOrderIso g.numUsers_def.symm).toEquiv
  change e ((activeUserEquiv g.M g.T _ _ _ _ _) (m, t)) = u ↔ δM u m = 1 ∧ δT u t = 1
  rw [← Equiv.eq_symm_apply, activeUserEquiv_eq_iff]
  change δM (e (e.symm u)) m = 1 ∧ δT (e (e.symm u)) t = 1 ↔ δM u m = 1 ∧ δT u t = 1
  rw [e.apply_symm_apply]

/-- Under an orthogonal binary schedule, the unit-symbol signal fed into waveguide `i` during
time slot `t` reduces to `w_{\kappa(i,t), i}`. -/
theorem activeSlotSignal_eq_activeUser (g : PassGeometry) (w : Fin g.numUsers → Fin g.M → ℂ)
    (δM : Fin g.numUsers → Fin g.M → ℝ) (δT : Fin g.numUsers → Fin g.T → ℝ)
    (hδM : IsBinaryBipartiteAssign g.numUsers g.M g.T δM)
    (hδT : IsBinarySlotAssign g.numUsers g.M g.T δT)
    (horth : ∀ m : Fin g.M, ∀ t : Fin g.T, (∑ u : Fin g.numUsers, δM u m * δT u t) ≤ 1)
    (i : Fin g.M) (t : Fin g.T) :
    activeSlotSignal g w δM δT i t = w (passScheduleEquiv g δM δT hδM hδT horth (i, t)) i := by
  rw [activeSlotSignal_apply]
  let u₀ := passScheduleEquiv g δM δT hδM hδT horth (i, t)
  have hspec := passScheduleEquiv_spec g δM δT hδM hδT horth i t
  have hM01 := ((isBinaryBipartiteAssign_def g.numUsers g.M g.T δM).mp hδM).1
  have hT01 := ((isBinaryBipartiteAssign_def g.numUsers g.T g.M δT).mp
    ((isBinarySlotAssign_iff_bipartite g.numUsers g.M g.T δT).mp hδT)).1
  have hsingle :
      (∑ u : Fin g.numUsers, precodingVec g.numUsers g.M g.T w δM δT i t u) =
        precodingVec g.numUsers g.M g.T w δM δT i t u₀ := by
    refine Finset.sum_eq_single u₀ (fun u _ hne => ?_)
      (fun hmem => False.elim (hmem (Finset.mem_univ _)))
    have hnot : ¬ (δM u i = 1 ∧ δT u t = 1) := fun hu =>
      hne ((passScheduleEquiv_eq_iff g δM δT hδM hδT horth i t u).mpr hu).symm
    rw [precodingVec_apply]
    rcases hM01 u i with h0 | h1
    · rw [h0]; simp
    · rcases hT01 u t with h0' | h1'
      · rw [h0']; simp
      · exact False.elim (hnot ⟨h1, h1'⟩)
  rw [hsingle, precodingVec_apply, hspec.1, hspec.2]
  change w u₀ i * 1 * 1 = w u₀ i; rw [mul_one, mul_one]

/-- Equivalent active-user SINR expression when user `k` is paired with waveguide `m` in time
slot `t`: the signal term uses `w_{k,m}` and each interfering waveguide `i \ne m` radiates the
precoding coefficient `w_{\kappa(i,t), i}` of the user active on waveguide `i` in slot `t`. -/
theorem sinr_eq_activeUser_form (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ)
    (paX : Fin g.M → Fin g.N → ℝ) (σSq : ℝ) (w : Fin g.numUsers → Fin g.M → ℂ)
    (δM : Fin g.numUsers → Fin g.M → ℝ) (δT : Fin g.numUsers → Fin g.T → ℝ)
    (hδM : IsBinaryBipartiteAssign g.numUsers g.M g.T δM)
    (hδT : IsBinarySlotAssign g.numUsers g.M g.T δT)
    (horth : ∀ m : Fin g.M, ∀ t : Fin g.T, (∑ u : Fin g.numUsers, δM u m * δT u t) ≤ 1)
    {m : Fin g.M} {k : Fin g.numUsers} {t : Fin g.T} (hkm : δM k m = 1) (hkt : δT k t = 1) :
    let κ := fun i t' => passScheduleEquiv g δM δT hδM hδT horth (i, t')
    userSinr g userXY γ_g paX σSq w δM δT m k t =
      ‖channelInner g userXY γ_g paX m k * w k m‖ ^ 2 /
        (‖∑ i ∈ Finset.univ.erase m,
            channelInner g userXY γ_g paX i k * w (κ i t) i‖ ^ 2 + σSq) := by
  dsimp only
  have hκmt : passScheduleEquiv g δM δT hδM hδT horth (m, t) = k :=
    (passScheduleEquiv_eq_iff g δM δT hδM hδT horth m t k).mpr ⟨hkm, hkt⟩
  rw [userSinr_def, userSignalPower_eq, userInterfPower_eq]
  simp_rw [activeSlotSignal_eq_activeUser g w δM δT hδM hδT horth]; rw [hκmt]

private noncomputable def erratum2Geom : PassGeometry :=
  { M := 2, N := 1, T := 2, hM := by norm_num, hN := by norm_num, hT := by norm_num,
    d1 := 10, d2 := 20, h := 3, Dwg := 10, D := 10, hd1 := by norm_num, hd2 := by norm_num,
    hh := by norm_num, hDwg := by norm_num, hD := by norm_num, paLength := fun _ _ => Real.pi / 2,
    hpaLength := fun _ _ => div_pos Real.pi_pos (by norm_num), freq := 28e9, hfreq := by norm_num,
    cLight := 3e8, hcLight := by norm_num, epsC := 2.08, hepsC := by norm_num,
    tanDelta := 0.0004, htanDelta := by norm_num, chi := 1 }

private def erratum2DeltaM (k : Fin erratum2Geom.numUsers) (m : Fin erratum2Geom.M) : ℝ :=
  if k.val / 2 = m.val then 1 else 0

private def erratum2DeltaT (k : Fin erratum2Geom.numUsers) (t : Fin erratum2Geom.T) : ℝ :=
  if k.val % 2 = t.val then 1 else 0

private def erratum2W (k : Fin erratum2Geom.numUsers) (m : Fin erratum2Geom.M) : ℂ :=
  if (k.val = 0 ∧ m.val = 0) ∨ (k.val = 2 ∧ m.val = 1) then 1 else 0

private lemma fin_sum_cast {M : Type*} [AddCommMonoid M] {n m : ℕ} (h : n = m) (f : Fin n → M) :
    ∑ i : Fin n, f i = ∑ i : Fin m, f (Fin.cast h.symm i) :=
  Fintype.sum_equiv (Fin.castOrderIso h).toEquiv f (fun i => f (Fin.cast h.symm i)) (fun _ => rfl)

private lemma erratum2_channelInner_normSq (userXY : Fin erratum2Geom.numUsers → Fin 2 → ℝ)
    (m : Fin erratum2Geom.M) (k : Fin erratum2Geom.numUsers) :
    0 < ‖channelInner erratum2Geom userXY 0 (fun _ _ => Real.pi / 2) m k‖ ^ 2 := by
  have hN : erratum2Geom.N = 1 := rfl; let n0 : Fin erratum2Geom.N := ⟨0, erratum2Geom.hN⟩
  rw [channelInner_apply, fin_sum_cast hN, Fin.sum_univ_one]
  have hmk : Fin.cast hN.symm (0 : Fin 1) = n0 := rfl
  rw [hmk, norm_mul, effectiveWaveguideGain_apply, norm_mul, couplingCoeff_mk_zero,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  have hsin : Real.sin (erratum2Geom.chi * erratum2Geom.paLength m n0) = 1 := by
    change Real.sin (1 * (Real.pi / 2)) = 1; rw [one_mul, Real.sin_pi_div_two]
  have hre : (-(0 : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) - Complex.I * (Real.pi / 2)).re = 0 := by simp
  rw [hsin, abs_one, hre, Real.exp_zero, mul_one, mul_one]
  have hsq : 0 < ‖losChannelVec erratum2Geom (userXY k 0) (userXY k 1) m
      (fun _ => Real.pi / 2) n0‖ ^ 2 := by
    rw [normSq_losChannelVec_entry]
    exact div_pos (sq_pos_of_pos erratum2Geom.pathLossConst_pos)
      (sq_pos_of_pos (userPaDist_pos erratum2Geom _ _ _ _))
  exact sq_pos_of_pos ((sq_pos_iff.mp hsq).lt_of_le' (norm_nonneg _))

/-- Counterexample showing that in the power-allocation SINR formula (`M = 2`, `T = 2`, `K = 4`),
replacing the interfering waveguide's scheduled user weight `w_{\kappa(i,t), i}` by `w_{k,i}`
vanishes under `precodingVec` when `\delta_{k,i} = 0` and yields a strictly different
interference power and SINR whenever `w_{0,1} \ne w_{2,1}`. -/
theorem erratum2_literal_eq42_discrepancy :
    ∃ (g : PassGeometry) (hM : g.M = 2) (hT : g.T = 2) (userXY : Fin g.numUsers → Fin 2 → ℝ)
      (γ_g : ℂ) (paX : Fin g.M → Fin g.N → ℝ) (σSq : ℝ) (w : Fin g.numUsers → Fin g.M → ℂ)
      (δM : Fin g.numUsers → Fin g.M → ℝ) (δT : Fin g.numUsers → Fin g.T → ℝ),
      let m0 : Fin g.M := ⟨0, g.hM⟩
      let m1 : Fin g.M := ⟨1, by omega⟩
      let t0 : Fin g.T := ⟨0, g.hT⟩
      let k0 : Fin g.numUsers := ⟨0, g.numUsers_pos⟩
      let k2 : Fin g.numUsers := ⟨2, by rw [g.numUsers_def, hM, hT]; norm_num⟩
      0 < σSq ∧ 0 ≤ γ_g.re ∧ Pairwise (fun i k => userXY i ≠ userXY k) ∧
      (∀ m : Fin g.M, ∀ hN : 0 < g.N,
        g.paLength m ⟨0, hN⟩ ≤ paX m ⟨0, hN⟩ ∧
        paX m ⟨g.N - 1, Nat.sub_lt hN Nat.one_pos⟩ ≤ g.D ∧
        ∀ i : Fin (g.N - 1), g.paLength m ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ ≤
          paX m ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
            paX m ⟨i.val, Nat.lt_trans i.isLt (Nat.sub_lt hN Nat.one_pos)⟩) ∧
      IsBinaryBipartiteAssign g.numUsers g.M g.T δM ∧
      IsBinarySlotAssign g.numUsers g.M g.T δT ∧
      (∀ m t, (∑ u : Fin g.numUsers, δM u m * δT u t) = 1) ∧
      δM k0 m0 = 1 ∧ δM k0 m1 = 0 ∧ δT k0 t0 = 1 ∧
      precodingVec g.numUsers g.M g.T w δM δT m1 t0 k0 = 0 ∧
      activeSlotSignal g w δM δT m1 t0 = w k2 m1 ∧ w k2 m1 ≠ 0 ∧
      userInterfPower g userXY γ_g paX w δM δT m0 k0 t0 ≠
        ‖channelInner g userXY γ_g paX m1 k0 * w k0 m1‖ ^ 2 ∧
      userSinr g userXY γ_g paX σSq w δM δT m0 k0 t0 ≠
        ‖channelInner g userXY γ_g paX m0 k0 * w k0 m0‖ ^ 2 /
          (‖channelInner g userXY γ_g paX m1 k0 * w k0 m1‖ ^ 2 + σSq) := by
  have hM : erratum2Geom.M = 2 := rfl; have hT : erratum2Geom.T = 2 := rfl
  have hK : erratum2Geom.numUsers = 4 := by simp [erratum2Geom, numUsers_def]
  let m0 : Fin erratum2Geom.M := ⟨0, erratum2Geom.hM⟩; let m1 : Fin erratum2Geom.M := ⟨1, by omega⟩
  let t0 : Fin erratum2Geom.T := ⟨0, erratum2Geom.hT⟩
  let k0 : Fin erratum2Geom.numUsers := ⟨0, erratum2Geom.numUsers_pos⟩
  let k2 : Fin erratum2Geom.numUsers := ⟨2, by omega⟩
  let userXY : Fin erratum2Geom.numUsers → Fin 2 → ℝ := fun k => ![(k.val : ℝ) + 1, 5]
  let paX : Fin erratum2Geom.M → Fin erratum2Geom.N → ℝ := fun _ _ => Real.pi / 2
  have hpair : Pairwise (fun i k => userXY i ≠ userXY k) := by
    intro i k hik hEq
    have h0 : userXY i 0 = userXY k 0 := congrArg (· 0) hEq
    dsimp [userXY] at h0
    have hval : (i.val : ℝ) = (k.val : ℝ) := by linarith
    exact hik (Fin.ext (Nat.cast_injective hval))
  have hseq : ∀ m : Fin erratum2Geom.M, ∀ hN : 0 < erratum2Geom.N,
      erratum2Geom.paLength m ⟨0, hN⟩ ≤ paX m ⟨0, hN⟩ ∧
      paX m ⟨erratum2Geom.N - 1, Nat.sub_lt hN Nat.one_pos⟩ ≤ erratum2Geom.D ∧
      ∀ i : Fin (erratum2Geom.N - 1),
        erratum2Geom.paLength m ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ ≤
          paX m ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
            paX m ⟨i.val, Nat.lt_trans i.isLt (Nat.sub_lt hN Nat.one_pos)⟩ := by
    intro m _
    refine ⟨le_rfl, ?_, fun i => Fin.elim0 i⟩
    change Real.pi / 2 ≤ 10
    linarith [Real.pi_le_four]
  have hδM : IsBinaryBipartiteAssign erratum2Geom.numUsers erratum2Geom.M erratum2Geom.T
      erratum2DeltaM := by
    rw [isBinaryBipartiteAssign_def]; refine ⟨?_, ?_, ?_⟩
    · rintro ⟨kv, hkv⟩ ⟨mv, hmv⟩; rw [hK] at hkv; rw [hM] at hmv
      interval_cases kv <;> interval_cases mv <;> simp [erratum2DeltaM]
    · rintro ⟨kv, hkv⟩; rw [hK] at hkv; rw [fin_sum_cast hM, Fin.sum_univ_two]
      dsimp [Fin.cast]; interval_cases kv <;> simp [erratum2DeltaM]
    · rintro ⟨mv, hmv⟩; rw [hM] at hmv; rw [fin_sum_cast hK, Fin.sum_univ_four]
      dsimp [Fin.cast]; interval_cases mv <;> simp [erratum2DeltaM, hT] <;> norm_num
  have hδT : IsBinarySlotAssign erratum2Geom.numUsers erratum2Geom.M erratum2Geom.T
      erratum2DeltaT := by
    rw [isBinarySlotAssign_iff_bipartite, isBinaryBipartiteAssign_def]; refine ⟨?_, ?_, ?_⟩
    · rintro ⟨kv, hkv⟩ ⟨tv, htv⟩; rw [hK] at hkv; rw [hT] at htv
      interval_cases kv <;> interval_cases tv <;> simp [erratum2DeltaT]
    · rintro ⟨kv, hkv⟩; rw [hK] at hkv; rw [fin_sum_cast hT, Fin.sum_univ_two]
      dsimp [Fin.cast]; interval_cases kv <;> simp [erratum2DeltaT]
    · rintro ⟨tv, htv⟩; rw [hT] at htv; rw [fin_sum_cast hK, Fin.sum_univ_four]
      dsimp [Fin.cast]; interval_cases tv <;> simp [erratum2DeltaT, hM] <;> norm_num
  have horth : ∀ m t, (∑ u : Fin erratum2Geom.numUsers,
      erratum2DeltaM u m * erratum2DeltaT u t) = 1 := by
    rintro ⟨mv, hmv⟩ ⟨tv, htv⟩; rw [hM] at hmv; rw [hT] at htv
    rw [fin_sum_cast hK, Fin.sum_univ_four]; dsimp [Fin.cast]
    interval_cases mv <;> interval_cases tv <;> simp [erratum2DeltaM, erratum2DeltaT]
  have h00 : erratum2DeltaM k0 m0 = 1 := by simp [erratum2DeltaM, k0, m0]
  have h01 : erratum2DeltaM k0 m1 = 0 := by simp [erratum2DeltaM, k0, m1]
  have ht0 : erratum2DeltaT k0 t0 = 1 := by simp [erratum2DeltaT, k0, t0]
  have hprec : precodingVec erratum2Geom.numUsers erratum2Geom.M erratum2Geom.T
      erratum2W erratum2DeltaM erratum2DeltaT m1 t0 k0 = 0 := by rw [precodingVec_apply, h01]; simp
  have hact1 : activeSlotSignal erratum2Geom erratum2W erratum2DeltaM erratum2DeltaT m1 t0 =
      erratum2W k2 m1 := by
    rw [activeSlotSignal_apply]; simp_rw [precodingVec_apply]
    rw [fin_sum_cast hK, Fin.sum_univ_four]; dsimp [Fin.cast]
    simp [erratum2DeltaM, erratum2DeltaT, erratum2W, m1, t0, k2]
  have hact0 : activeSlotSignal erratum2Geom erratum2W erratum2DeltaM erratum2DeltaT m0 t0 =
      erratum2W k0 m0 := by
    rw [activeSlotSignal_apply]; simp_rw [precodingVec_apply]
    rw [fin_sum_cast hK, Fin.sum_univ_four]; dsimp [Fin.cast]
    simp [erratum2DeltaM, erratum2DeltaT, erratum2W, m0, t0, k0]
  have hw21 : erratum2W k2 m1 ≠ 0 := by simp [erratum2W, k2, m1]
  have hw01 : erratum2W k0 m1 = 0 := by simp [erratum2W, k0, m1]
  have hw00 : erratum2W k0 m0 = 1 := by simp [erratum2W, k0, m0]
  have hch1_pos := erratum2_channelInner_normSq userXY m1 k0
  have hch0_pos := erratum2_channelInner_normSq userXY m0 k0
  have hinterf_eq :
      userInterfPower erratum2Geom userXY 0 paX erratum2W erratum2DeltaM erratum2DeltaT m0 k0 t0 =
        ‖channelInner erratum2Geom userXY 0 paX m1 k0‖ ^ 2 := by
    rw [userInterfPower_eq]
    have herase : (Finset.univ.erase m0) = {m1} := by
      ext ⟨mv, hmv⟩; rw [hM] at hmv
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton, ne_eq,
        Fin.ext_iff]
      change ¬(mv = 0) ↔ mv = 1; omega
    rw [herase, Finset.sum_singleton, hact1, (by simp [erratum2W, k2, m1] : erratum2W k2 m1 = 1),
      mul_one]
  have hinterf_ne :
      userInterfPower erratum2Geom userXY 0 paX erratum2W erratum2DeltaM erratum2DeltaT m0 k0 t0 ≠
        ‖channelInner erratum2Geom userXY 0 paX m1 k0 * erratum2W k0 m1‖ ^ 2 := by
    rw [hinterf_eq, hw01, mul_zero, norm_zero, zero_pow (by norm_num)]; exact hch1_pos.ne'
  have hsinr_ne :
      userSinr erratum2Geom userXY 0 paX 1 erratum2W erratum2DeltaM erratum2DeltaT m0 k0 t0 ≠
        ‖channelInner erratum2Geom userXY 0 paX m0 k0 * erratum2W k0 m0‖ ^ 2 /
          (‖channelInner erratum2Geom userXY 0 paX m1 k0 * erratum2W k0 m1‖ ^ 2 + 1) := by
    rw [userSinr_def, userSignalPower_eq, hact0, hinterf_eq, hw01, hw00]
    simp only [mul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add, div_one, mul_one]
    intro heq
    have hlt : ‖channelInner erratum2Geom userXY 0 paX m0 k0‖ ^ 2 /
        (‖channelInner erratum2Geom userXY 0 paX m1 k0‖ ^ 2 + 1) <
        ‖channelInner erratum2Geom userXY 0 paX m0 k0‖ ^ 2 := div_lt_self hch0_pos (by linarith)
    linarith
  exact ⟨erratum2Geom, hM, hT, userXY, 0, paX, 1, erratum2W, erratum2DeltaM, erratum2DeltaT,
    one_pos, le_rfl, hpair, hseq, hδM, hδT, horth, h00, h01, ht0, hprec, hact1, hw21,
    hinterf_ne, hsinr_ne⟩

/-! ### Sequential PA Position Constraints & Joint Optimization Problem -/

/-- Sequential PA placement feasibility predicate along a waveguide of length `D` with PA
coupling lengths `L`: `L_0 \le x_0`, `x_{N-1} \le D`, and `L_{i+1} \le x_{i+1} - x_i` for
all adjacent PA pairs. -/
def IsSeqPositions (N : ℕ) (L : Fin N → ℝ) (D : ℝ) (x : Fin N → ℝ) : Prop :=
  ∀ hN : 0 < N, L ⟨0, hN⟩ ≤ x ⟨0, hN⟩ ∧ x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ ≤ D ∧
    ∀ i : Fin (N - 1), L ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ ≤
      x ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
        x ⟨i.val, Nat.lt_trans i.isLt (Nat.sub_lt hN Nat.one_pos)⟩

theorem isSeqPositions_def (N : ℕ) (L : Fin N → ℝ) (D : ℝ) (x : Fin N → ℝ) :
    IsSeqPositions N L D x ↔
      ∀ hN : 0 < N, L ⟨0, hN⟩ ≤ x ⟨0, hN⟩ ∧ x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ ≤ D ∧
        ∀ i : Fin (N - 1), L ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ ≤
          x ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
            x ⟨i.val, Nat.lt_trans i.isLt (Nat.sub_lt hN Nat.one_pos)⟩ := Iff.rfl

/-- Sequential placement is vacuously satisfied for `N = 0` PAs. -/
@[simp]
theorem isSeqPositions_zero (L : Fin 0 → ℝ) (D : ℝ) (x : Fin 0 → ℝ) :
    IsSeqPositions 0 L D x ↔ True := by simp [IsSeqPositions]

/-- Vector `\mathbf{p}_m = [x_{m,1}, x_{m,2} - x_{m,1}, \dots, x_{m,N} - x_{m,N-1}, -x_{m,N}]^T`
of sequential PA spacing and waveguide boundary expressions. -/
def posConstraintVec (N : ℕ) (x : Fin N → ℝ) (i : Fin (N + 1)) : ℝ :=
  if hiN : i.val < N then
    if hi0 : i.val = 0 then x ⟨0, hi0 ▸ hiN⟩
    else x ⟨i.val, hiN⟩ - x ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) hiN⟩
  else if hN : 0 < N then -x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ else 0

@[simp, grind =]
theorem posConstraintVec_apply (N : ℕ) (x : Fin N → ℝ) (i : Fin (N + 1)) :
    posConstraintVec N x i =
      if hiN : i.val < N then
        if hi0 : i.val = 0 then x ⟨0, hi0 ▸ hiN⟩
        else x ⟨i.val, hiN⟩ - x ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) hiN⟩
      else if hN : 0 < N then -x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ else 0 := rfl

/-- Lower-bound vector `\mathbf{a}_m = [L_{m,1}, \dots, L_{m,N}, -D]^T` for the sequential PA
placement constraint `\mathbf{p}_m \ge \mathbf{a}_m`. -/
def posLowerBoundVec (N : ℕ) (L : Fin N → ℝ) (D : ℝ) (i : Fin (N + 1)) : ℝ :=
  if hiN : i.val < N then L ⟨i.val, hiN⟩ else -D

@[simp, grind =]
theorem posLowerBoundVec_apply (N : ℕ) (L : Fin N → ℝ) (D : ℝ) (i : Fin (N + 1)) :
    posLowerBoundVec N L D i = if hiN : i.val < N then L ⟨i.val, hiN⟩ else -D := rfl

/-- Equivalence between the componentwise vector inequality `\mathbf{p}_m \ge \mathbf{a}_m`
and `IsSeqPositions` for `0 < N`. -/
theorem isSeqPositions_iff_vec_ge {N : ℕ} (hN : 0 < N) (L : Fin N → ℝ) (D : ℝ) (x : Fin N → ℝ) :
    (∀ i : Fin (N + 1), posLowerBoundVec N L D i ≤ posConstraintVec N x i) ↔
      IsSeqPositions N L D x := by
  refine ⟨fun h _ => ⟨?_, ?_, ?_⟩, fun h i => ?_⟩
  · have h0 := h ⟨0, Nat.zero_lt_succ N⟩
    simp only [posLowerBoundVec_apply, posConstraintVec_apply, dite_eq_left hN] at h0; exact h0
  · have hlast := h ⟨N, Nat.lt_succ_self N⟩
    simp only [posLowerBoundVec_apply, posConstraintVec_apply, dite_eq_right (lt_irrefl N),
      dite_eq_left hN] at hlast; linarith
  · intro j; have hj_lt : j.val + 1 < N := Nat.add_lt_of_lt_sub j.isLt
    have hj := h ⟨j.val + 1, Nat.lt_succ_of_lt hj_lt⟩
    simp only [posLowerBoundVec_apply, posConstraintVec_apply, dite_eq_left hj_lt,
      dite_eq_right (Nat.succ_ne_zero j.val), Nat.add_sub_cancel] at hj; exact hj
  · have hseq := h hN
    by_cases hiN : i.val < N
    · by_cases hi0 : i.val = 0
      · simp only [posLowerBoundVec_apply, posConstraintVec_apply, dite_eq_left hiN,
          dite_eq_left hi0]
        rw [(Fin.ext hi0 : (⟨i.val, hiN⟩ : Fin N) = ⟨0, hN⟩),
          (Fin.ext rfl : (⟨0, hi0 ▸ hiN⟩ : Fin N) = ⟨0, hN⟩)]; exact hseq.1
      · simp only [posLowerBoundVec_apply, posConstraintVec_apply, dite_eq_left hiN,
          dite_eq_right hi0]
        let j : Fin (N - 1) := ⟨i.val - 1, by omega⟩; have hj := hseq.2.2 j
        rw [(Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)) :
              (⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩ : Fin N) = ⟨i.val, hiN⟩),
          (Fin.ext rfl : (⟨j.val, Nat.lt_trans j.isLt (Nat.sub_lt hN Nat.one_pos)⟩ : Fin N) =
              ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) hiN⟩)] at hj; exact hj
    · simp only [posLowerBoundVec_apply, posConstraintVec_apply, dite_eq_right hiN,
        dite_eq_left hN]; linarith [hseq.2.1]

private lemma prefix_sum_lengths_le {N : ℕ} (L : Fin N → ℝ) (D : ℝ) (x : Fin N → ℝ)
    (hseq : IsSeqPositions N L D x) (hN : 0 < N) :
    ∀ (k : ℕ) (hk : k < N),
      (∑ i : Fin (k + 1), L ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) ≤ x ⟨k, hk⟩
  | 0, hk => by simpa using (hseq hN).1
  | k + 1, hk => by
    have hk' : k < N := Nat.lt_of_succ_lt hk; have ih := prefix_sum_lengths_le L D x hseq hN k hk'
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    change (∑ i : Fin (k + 1), L ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk'⟩) +
      L ⟨k + 1, hk⟩ ≤ x ⟨k + 1, hk⟩
    linarith [(hseq hN).2.2 ⟨k, Nat.lt_sub_of_add_lt hk⟩]

/-- Necessary total-length feasibility condition: if `N > 0` PAs are placed sequentially along
a waveguide of length `D`, the sum of their coupling lengths cannot exceed `D`. -/
theorem sum_lengths_le_of_isSeqPositions {N : ℕ} (L : Fin N → ℝ) (D : ℝ) (x : Fin N → ℝ)
    (hseq : IsSeqPositions N L D x) (hN : 0 < N) : (∑ n : Fin N, L n) ≤ D := by
  have hk : N - 1 < N := Nat.sub_lt hN Nat.one_pos
  have hsum_eq :
      (∑ n : Fin N, L n) = ∑ i : Fin ((N - 1) + 1), L ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ :=
    Finset.sum_bij (fun (n : Fin N) _ => ⟨n.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
      (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
  rw [hsum_eq]; exact le_trans (prefix_sum_lengths_le L D x hseq hN (N - 1) hk) (hseq hN).2.1

/-- Monotonicity of sequential PA positions whenever all coupling lengths are nonnegative. -/
theorem monotone_of_isSeqPositions {N : ℕ} (L : Fin N → ℝ) (D : ℝ) (x : Fin N → ℝ)
    (hseq : IsSeqPositions N L D x) (hL : ∀ n : Fin N, 0 ≤ L n) : Monotone x := by
  intro a b hab; have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) b.isLt
  have hstep : ∀ k : ℕ, ∀ hk : k + 1 < N, x ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ x ⟨k + 1, hk⟩ :=
    fun k hk => by linarith [(hseq hN).2.2 ⟨k, Nat.lt_sub_of_add_lt hk⟩, hL ⟨k + 1, hk⟩]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hab)
  have haux : ∀ d' : ℕ, ∀ hlt : a.val + d' < N, x a ≤ x ⟨a.val + d', hlt⟩ := by
    intro d'; induction d' with
    | zero => intro hlt; rw [(Fin.ext (add_zero _) : (⟨a.val + 0, hlt⟩ : Fin N) = a)]
    | succ d' ih => intro hlt; exact le_trans (ih (Nat.lt_of_succ_lt hlt)) (hstep (a.val + d') hlt)
  rw [(Fin.ext hd : b = ⟨a.val + d, hd ▸ b.isLt⟩)]; exact haux d (hd ▸ b.isLt)

/-- Strict monotonicity of sequential PA positions whenever all coupling lengths are strictly
positive. -/
theorem strictMono_of_isSeqPositions {N : ℕ} (L : Fin N → ℝ) (D : ℝ) (x : Fin N → ℝ)
    (hseq : IsSeqPositions N L D x) (hL : ∀ n : Fin N, 0 < L n) : StrictMono x := by
  intro a b hab; have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) b.isLt
  have hstep : ∀ k : ℕ, ∀ hk : k + 1 < N, x ⟨k, Nat.lt_of_succ_lt hk⟩ < x ⟨k + 1, hk⟩ :=
    fun k hk => by linarith [(hseq hN).2.2 ⟨k, Nat.lt_sub_of_add_lt hk⟩, hL ⟨k + 1, hk⟩]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.lt_def.mp hab)
  have hb_lt : b.val < N := b.isLt; rw [hd, Nat.succ_eq_add_one] at hb_lt
  have haux : ∀ d' : ℕ, ∀ hlt : a.val + 1 + d' < N,
      x ⟨a.val, by omega⟩ < x ⟨a.val + 1 + d', hlt⟩ := by
    intro d'; induction d' with
    | zero => intro hlt; exact hstep a.val hlt
    | succ d' ih =>
      intro hlt; exact lt_trans (ih (Nat.lt_of_succ_lt hlt)) (hstep (a.val + 1 + d') hlt)
  rw [(Fin.ext rfl : a = ⟨a.val, by omega⟩),
    (Fin.ext (by rw [hd, Nat.succ_eq_add_one]) : b = ⟨a.val + 1 + d, hb_lt⟩)]
  exact haux d hb_lt

/-- Nonnegativity of sequential PA positions when all coupling lengths are nonnegative. -/
theorem nonneg_of_isSeqPositions {N : ℕ} (L : Fin N → ℝ) (D : ℝ) (x : Fin N → ℝ)
    (hseq : IsSeqPositions N L D x) (hL : ∀ n : Fin N, 0 ≤ L n) (n : Fin N) : 0 ≤ x n := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) n.isLt
  exact le_trans (le_trans (hL ⟨0, hN⟩) (hseq hN).1)
    (monotone_of_isSeqPositions L D x hseq hL (Fin.mk_le_of_le_val (Nat.zero_le _)))

/-- Waveguide index assigned to user `k` under pairing matrix `\delta_M`. -/
noncomputable def scheduledWaveguide {K M : ℕ} (hM : 0 < M) (δM : Fin K → Fin M → ℝ)
    (k : Fin K) : Fin M :=
  if h : ∃ m : Fin M, δM k m = 1 then Classical.choose h else ⟨0, hM⟩

theorem scheduledWaveguide_def {K M : ℕ} (hM : 0 < M) (δM : Fin K → Fin M → ℝ) (k : Fin K) :
    scheduledWaveguide hM δM k =
      if h : ∃ m : Fin M, δM k m = 1 then Classical.choose h else ⟨0, hM⟩ := rfl

/-- Time-slot index assigned to user `k` under slot-selection matrix `\delta_T`. -/
noncomputable def scheduledSlot {K T : ℕ} (hT : 0 < T) (δT : Fin K → Fin T → ℝ)
    (k : Fin K) : Fin T :=
  if h : ∃ t : Fin T, δT k t = 1 then Classical.choose h else ⟨0, hT⟩

theorem scheduledSlot_def {K T : ℕ} (hT : 0 < T) (δT : Fin K → Fin T → ℝ) (k : Fin K) :
    scheduledSlot hT δT k =
      if h : ∃ t : Fin T, δT k t = 1 then Classical.choose h else ⟨0, hT⟩ := rfl

/-- System sum rate evaluated at the waveguide and slot assignment determined by
`(\delta_M, \delta_T)`. -/
noncomputable def jointSumRate (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ)
    (paX : Fin g.M → Fin g.N → ℝ) (σSq : ℝ) (w : Fin g.numUsers → Fin g.M → ℂ)
    (δM : Fin g.numUsers → Fin g.M → ℝ) (δT : Fin g.numUsers → Fin g.T → ℝ) : ℝ :=
  sumRate g userXY γ_g paX σSq w δM δT (scheduledWaveguide g.hM δM) (scheduledSlot g.hT δT)

@[simp, grind =]
theorem jointSumRate_def (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ)
    (paX : Fin g.M → Fin g.N → ℝ) (σSq : ℝ) (w : Fin g.numUsers → Fin g.M → ℂ)
    (δM : Fin g.numUsers → Fin g.M → ℝ) (δT : Fin g.numUsers → Fin g.T → ℝ) :
    jointSumRate g userXY γ_g paX σSq w δM δT =
      sumRate g userXY γ_g paX σSq w δM δT
        (scheduledWaveguide g.hM δM) (scheduledSlot g.hT δT) := rfl

/-- Joint feasibility predicate for the multi-waveguide PASS sum-rate maximization problem,
combining sequential PA placement (`C1`), minimum user rates (`C2`), per-slot transmit power
budgets (`C3`), binary waveguide pairing (`C4`, `C5a`, `C5b`), binary slot selection (`C4`,
`C6a`, `C6b`), and single-user-per-(waveguide, slot) orthogonality. -/
def IsJointFeasible (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ)
    (σSq P R_min : ℝ) (paX : Fin g.M → Fin g.N → ℝ) (w : Fin g.numUsers → Fin g.M → ℂ)
    (δM : Fin g.numUsers → Fin g.M → ℝ) (δT : Fin g.numUsers → Fin g.T → ℝ) : Prop :=
  (∀ m : Fin g.M, IsSeqPositions g.N (g.paLength m) g.D (paX m)) ∧
  (∀ k : Fin g.numUsers, R_min ≤ userRate g.T (userSinr g userXY γ_g paX σSq w δM δT
    (scheduledWaveguide g.hM δM k) k (scheduledSlot g.hT δT k))) ∧
  (∀ t : Fin g.T, powerBudgetLeft g.numUsers g.M g.T w δM δT t ≤ P) ∧
  IsBinaryBipartiteAssign g.numUsers g.M g.T δM ∧ IsBinarySlotAssign g.numUsers g.M g.T δT ∧
  (∀ m : Fin g.M, ∀ t : Fin g.T, ∑ k : Fin g.numUsers, δM k m * δT k t = 1)

theorem isJointFeasible_def (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ)
    (σSq P R_min : ℝ) (paX : Fin g.M → Fin g.N → ℝ) (w : Fin g.numUsers → Fin g.M → ℂ)
    (δM : Fin g.numUsers → Fin g.M → ℝ) (δT : Fin g.numUsers → Fin g.T → ℝ) :
    IsJointFeasible g userXY γ_g σSq P R_min paX w δM δT ↔
      (∀ m : Fin g.M, IsSeqPositions g.N (g.paLength m) g.D (paX m)) ∧
      (∀ k : Fin g.numUsers, R_min ≤ userRate g.T (userSinr g userXY γ_g paX σSq w δM δT
        (scheduledWaveguide g.hM δM k) k (scheduledSlot g.hT δT k))) ∧
      (∀ t : Fin g.T, powerBudgetLeft g.numUsers g.M g.T w δM δT t ≤ P) ∧
      IsBinaryBipartiteAssign g.numUsers g.M g.T δM ∧ IsBinarySlotAssign g.numUsers g.M g.T δT ∧
      (∀ m : Fin g.M, ∀ t : Fin g.T, ∑ k : Fin g.numUsers, δM k m * δT k t = 1) := Iff.rfl

/-- Upper bound on each user's received signal power under nonnegative PA positions, passive
waveguide propagation (`\mathrm{Re}(\gamma_g) \ge 0`), per-slot power budget `P`, and
orthogonal user scheduling: `|\mathbf{h}_{m,k}^T \mathbf{s}_m(t)|^2 \le N \eta^2 P / h^2`. -/
theorem userSignalPower_le_upperBound (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ)
    (γ_g : ℂ) (paX : Fin g.M → Fin g.N → ℝ) (P : ℝ) (w : Fin g.numUsers → Fin g.M → ℂ)
    (δM : Fin g.numUsers → Fin g.M → ℝ) (δT : Fin g.numUsers → Fin g.T → ℝ)
    (hγ : 0 ≤ γ_g.re) (hpaX : ∀ m : Fin g.M, ∀ n : Fin g.N, 0 ≤ paX m n)
    (hδM : IsBinaryBipartiteAssign g.numUsers g.M g.T δM)
    (hδT : IsBinarySlotAssign g.numUsers g.M g.T δT)
    (horth : ∀ m : Fin g.M, ∀ t : Fin g.T, (∑ u : Fin g.numUsers, δM u m * δT u t) ≤ 1)
    (hC3 : ∀ t : Fin g.T, powerBudgetLeft g.numUsers g.M g.T w δM δT t ≤ P)
    (m : Fin g.M) (k : Fin g.numUsers) (t : Fin g.T) :
    userSignalPower g userXY γ_g paX w δM δT m k t ≤ g.N * g.pathLossConst ^ 2 * P / g.h ^ 2 := by
  rw [userSignalPower_eq, norm_mul, mul_pow]
  have hlos_le : ∀ n : Fin g.N,
      ‖losChannelVec g (userXY k 0) (userXY k 1) m (paX m) n‖ ≤ g.pathLossConst / g.h := by
    intro n
    have hsq : ‖losChannelVec g (userXY k 0) (userXY k 1) m (paX m) n‖ ^ 2 ≤
        (g.pathLossConst / g.h) ^ 2 := by
      rw [normSq_losChannelVec_entry, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos g.hh)
        (pow_le_pow_left₀ g.hh.le (h_le_userPaDist g (userXY k 0) (userXY k 1) m (paX m n)) 2)
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (div_nonneg g.pathLossConst_pos.le g.hh.le)] at hsqrt
  have hch_norm : ‖channelInner g userXY γ_g paX m k‖ ≤
      (g.pathLossConst / g.h) *
        ∑ n : Fin g.N, ‖effectiveWaveguideGain g γ_g (paX m) (g.paLength m) n‖ := by
    rw [channelInner_apply, Finset.mul_sum]
    have htri := norm_sum_le (Finset.univ : Finset (Fin g.N)) (fun n =>
      losChannelVec g (userXY k 0) (userXY k 1) m (paX m) n *
        effectiveWaveguideGain g γ_g (paX m) (g.paLength m) n)
    refine le_trans htri (Finset.sum_le_sum (fun n _ => ?_))
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hlos_le n) (norm_nonneg _)
  have hch_sq : ‖channelInner g userXY γ_g paX m k‖ ^ 2 ≤ g.N * g.pathLossConst ^ 2 / g.h ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hch_norm 2; rw [mul_pow] at h1
    have hcs : (∑ n : Fin g.N, ‖effectiveWaveguideGain g γ_g (paX m) (g.paLength m) n‖) ^ 2 ≤
        g.N * ∑ n : Fin g.N, ‖effectiveWaveguideGain g γ_g (paX m) (g.paLength m) n‖ ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin g.N)))
        (f := fun n => ‖effectiveWaveguideGain g γ_g (paX m) (g.paLength m) n‖)
    have hgain := sum_normSq_effectiveWaveguideGain_le g γ_g (paX m) (g.paLength m) hγ (hpaX m)
    have h2 : (∑ n : Fin g.N, ‖effectiveWaveguideGain g γ_g (paX m) (g.paLength m) n‖) ^ 2 ≤
        (g.N : ℝ) * 1 := le_trans hcs (mul_le_mul_of_nonneg_left hgain (Nat.cast_nonneg g.N))
    exact (le_trans h1 (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))).trans_eq (by ring)
  have hsig_le_P : ‖activeSlotSignal g w δM δT m t‖ ^ 2 ≤ P := by
    let u₀ := passScheduleEquiv g δM δT hδM hδT horth (m, t)
    have hspec := passScheduleEquiv_spec g δM δT hδM hδT horth m t
    rw [activeSlotSignal_eq_activeUser g w δM δT hδM hδT horth m t]
    have hprec : ‖precodingVec g.numUsers g.M g.T w δM δT m t u₀‖ ^ 2 = ‖w u₀ m‖ ^ 2 := by
      rw [precodingVec_apply, hspec.1, hspec.2]; simp
    have hle_u : ‖w u₀ m‖ ^ 2 ≤
        ∑ u : Fin g.numUsers, ‖precodingVec g.numUsers g.M g.T w δM δT m t u‖ ^ 2 :=
      hprec ▸ Finset.single_le_sum
        (f := fun u => ‖precodingVec g.numUsers g.M g.T w δM δT m t u‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ u₀)
    have hle_m : (∑ u : Fin g.numUsers, ‖precodingVec g.numUsers g.M g.T w δM δT m t u‖ ^ 2) ≤
        powerBudgetLeft g.numUsers g.M g.T w δM δT t :=
      Finset.single_le_sum
        (f := fun m' => ∑ u : Fin g.numUsers, ‖precodingVec g.numUsers g.M g.T w δM δT m' t u‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ m)
    exact le_trans hle_u (le_trans hle_m (hC3 t))
  exact (mul_le_mul hch_sq hsig_le_P (sq_nonneg _) (by positivity)).trans_eq (by ring)

/-- Information-theoretic upper bound on the achievable system sum rate for any jointly feasible
multi-waveguide PASS configuration with passive waveguides (`\mathrm{Re}(\gamma_g) \ge 0`) and
positive noise variance `\sigma^2 > 0`. -/
theorem jointSumRate_le_upperBound (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ)
    (γ_g : ℂ) (σSq P R_min : ℝ) (paX : Fin g.M → Fin g.N → ℝ) (w : Fin g.numUsers → Fin g.M → ℂ)
    (δM : Fin g.numUsers → Fin g.M → ℝ) (δT : Fin g.numUsers → Fin g.T → ℝ)
    (hfeas : IsJointFeasible g userXY γ_g σSq P R_min paX w δM δT)
    (hγ : 0 ≤ γ_g.re) (hσ : 0 < σSq) :
    jointSumRate g userXY γ_g paX σSq w δM δT ≤
      (g.numUsers : ℝ) / (g.T : ℝ) *
        Real.logb 2 (1 + g.N * g.pathLossConst ^ 2 * P / (g.h ^ 2 * σSq)) := by
  rcases (isJointFeasible_def g userXY γ_g σSq P R_min paX w δM δT).mp hfeas with
    ⟨hC1, _, hC3, hδM, hδT, horth⟩
  have hpaX : ∀ m : Fin g.M, ∀ n : Fin g.N, 0 ≤ paX m n := fun m =>
    nonneg_of_isSeqPositions (g.paLength m) g.D (paX m) (hC1 m) (fun n => (g.hpaLength m n).le)
  have hP : 0 ≤ P := by
    have h0 := hC3 ⟨0, g.hT⟩; rw [powerBudgetLeft_def] at h0
    exact le_trans (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))) h0
  have horth_le : ∀ m : Fin g.M, ∀ t : Fin g.T,
      (∑ u : Fin g.numUsers, δM u m * δT u t) ≤ 1 := fun m t => (horth m t).le
  let ub : ℝ := g.N * g.pathLossConst ^ 2 * P / (g.h ^ 2 * σSq)
  have hrate_le : ∀ k : Fin g.numUsers,
      userRate g.T (userSinr g userXY γ_g paX σSq w δM δT
        (scheduledWaveguide g.hM δM k) k (scheduledSlot g.hT δT k)) ≤
        (1 / (g.T : ℝ)) * Real.logb 2 (1 + ub) := by
    intro k; let m := scheduledWaveguide g.hM δM k; let t := scheduledSlot g.hT δT k
    have hsig := userSignalPower_le_upperBound g userXY γ_g paX P w δM δT hγ hpaX hδM hδT
      horth_le hC3 m k t
    have hsinr_nonneg : 0 ≤ userSinr g userXY γ_g paX σSq w δM δT m k t := by
      rw [userSinr_def]; exact div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) hσ.le)
    have hsinr_le : userSinr g userXY γ_g paX σSq w δM δT m k t ≤ ub := by
      have hub : ub = (g.N * g.pathLossConst ^ 2 * P / g.h ^ 2) / σSq := by simp only [ub]; ring
      rw [userSinr_def, hub]
      exact div_le_div₀ (by positivity) hsig hσ (le_add_of_nonneg_left (sq_nonneg _))
    rw [userRate_def]
    refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (Nat.cast_nonneg g.T))
    exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  rw [jointSumRate_def, sumRate_def]
  have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hrate_le k)
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
  exact le_trans hsum (le_of_eq (by ring))

end Papers.arxiv_2605_29627
