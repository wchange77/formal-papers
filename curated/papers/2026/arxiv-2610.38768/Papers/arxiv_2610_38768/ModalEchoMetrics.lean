module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Facundo Franchino, Karolina Prawda,
   "Structured Pruning of Feedback Delay Networks", arXiv:2610.38768 (v1),
   https://arxiv.org/abs/2610.38768. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Group
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Modal Decomposition, Modal Excitation Spread, and Normalized Echo Density

Formalization of the acoustic evaluation measures from Section VI.C
(*Established Acoustic Measures*) of Facundo Franchino and Karolina Prawda,
*"Structured Pruning of Feedback Delay Networks"* (`arXiv:2610.38768v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2610.38768».modalTerm`: polar modal component
  $h_i(n) = |\rho_i|\,|\lambda_i|^n e^{j(n\angle\lambda_i + \angle\rho_i)}$ for residue $\rho_i$ and
  pole $\lambda_i$.
- `Papers.«arxiv-2610.38768».modalTerm_eq_mul_pow`: equivalence between the polar modal expression
  and $\rho_i \lambda_i^n$.
- `Papers.«arxiv-2610.38768».modalImpulseResponse`: discrete-time impulse response $h(0) = d$ and
  $h(n) = \sum_{i=1}^{\mathfrak{N}} h_i(n)$ for $n \ge 1$.
- `Papers.«arxiv-2610.38768».hasSum_modalImpulseResponse_zpow` and
  `Papers.«arxiv-2610.38768».hasSum_modalImpulseResponse_zpow_of_sum_residue_eq_zero`: Z-transform
  convergence outside the spectral radius $\max_i |\lambda_i|$ and partial-fraction expansion.
- `Papers.«arxiv-2610.38768».maxResidueNorm`, `Papers.«arxiv-2610.38768».modalExcitationDb`, and
  `Papers.«arxiv-2610.38768».modalExcitationSpread`: normalized modal excitation in decibels and
  its standard deviation $\sigma_\rho$.
- `Papers.«arxiv-2610.38768».modalExcitationSpread_nonneg`,
  `Papers.«arxiv-2610.38768».modalExcitationDb_le_zero`,
  `Papers.«arxiv-2610.38768».modalExcitationSpread_smul`, and
  `Papers.«arxiv-2610.38768».modalExcitationSpread_eq_zero_of_const_norm`: nonnegativity, upper
  bound, uniform-scaling invariance, and vanishing for equal-magnitude residues.
- `Papers.«arxiv-2610.38768».windowRms`, `Papers.«arxiv-2610.38768».gaussianEchoRef`,
  `Papers.«arxiv-2610.38768».windowEchoDensity`, `Papers.«arxiv-2610.38768».normalizedEchoDensity`,
  and `Papers.«arxiv-2610.38768».echoMixingTime`: Abel--Huang normalized echo density and mixing
  time $t_{\mathrm{mix}}$ defined by the first window reaching threshold $0.95$.
- `Papers.«arxiv-2610.38768».echoMixingTime_eq_some_iff` and
  `Papers.«arxiv-2610.38768».echoMixingTime_eq_none_iff`: exact minimality characterization of
  $t_{\mathrm{mix}}$.

## Source correspondence

- Equation (12) (`\eqref{eq:modal_decomposition}`): `modalTerm`, `modalTerm_eq_mul_pow`,
  `modalImpulseResponse`, `hasSum_modalImpulseResponse_zpow`.
- Equation (13) (`\eqref{eq:modal_spread}`): `maxResidueNorm`, `modalExcitationDb`,
  `modalExcitationSpread`, `modalExcitationSpread_smul`.
- Section VI.C, Abel--Huang normalized echo density and $t_{\mathrm{mix}}$: `windowRms`,
  `gaussianEchoRef`, `windowEchoDensity`, `normalizedEchoDensity`, `echoMixingTime`,
  `echoMixingTime_eq_some_iff`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_38768

open scoped BigOperators

/-! ### Modal Decomposition of the Impulse Response -/

/-- Polar representation of a single modal component
$h_i(n) = |\rho_i|\,|\lambda_i|^n e^{j(n\angle\lambda_i + \angle\rho_i)}$ at sample $n \ge 1$. -/
noncomputable def modalTerm (ρ lam : ℂ) (n : ℕ) : ℂ :=
  ((‖ρ‖ * ‖lam‖ ^ n : ℝ) : ℂ) *
    Complex.exp (Complex.I * (((n : ℝ) * Complex.arg lam + Complex.arg ρ : ℝ) : ℂ))

/-- Polar-to-Cartesian equivalence for a modal component:
$|\rho|\,|\lambda|^n e^{j(n\angle\lambda + \angle\rho)} = \rho \lambda^n$. -/
theorem modalTerm_eq_mul_pow (ρ lam : ℂ) (n : ℕ) :
    modalTerm ρ lam n = ρ * lam ^ n := by
  unfold modalTerm
  have hexp :
      Complex.exp (Complex.I * (((n : ℝ) * Complex.arg lam + Complex.arg ρ : ℝ) : ℂ)) =
        (Complex.exp ((Complex.arg lam : ℂ) * Complex.I)) ^ n *
          Complex.exp ((Complex.arg ρ : ℂ) * Complex.I) := by
    have harg :
        Complex.I * (((n : ℝ) * Complex.arg lam + Complex.arg ρ : ℝ) : ℂ) =
          (n : ℂ) * ((Complex.arg lam : ℂ) * Complex.I) +
            (Complex.arg ρ : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_add, Complex.exp_nat_mul]
  rw [hexp, Complex.ofReal_mul, Complex.ofReal_pow]
  have hrearrange :
      ((‖ρ‖ : ℂ) * (‖lam‖ : ℂ) ^ n) *
          ((Complex.exp ((Complex.arg lam : ℂ) * Complex.I)) ^ n *
            Complex.exp ((Complex.arg ρ : ℂ) * Complex.I)) =
        ((‖ρ‖ : ℂ) * Complex.exp ((Complex.arg ρ : ℂ) * Complex.I)) *
          ((‖lam‖ : ℂ) * Complex.exp ((Complex.arg lam : ℂ) * Complex.I)) ^ n := by
    rw [mul_pow]
    ring
  rw [hrearrange, Complex.norm_mul_exp_arg_mul_I, Complex.norm_mul_exp_arg_mul_I]

/-- Modulus of a single modal component: $\|h_i(n)\| = \|\rho_i\|\,\|\lambda_i\|^n$. -/
@[simp]
theorem norm_modalTerm (ρ lam : ℂ) (n : ℕ) :
    ‖modalTerm ρ lam n‖ = ‖ρ‖ * ‖lam‖ ^ n := by
  rw [modalTerm_eq_mul_pow, norm_mul, norm_pow]

/-- Discrete-time FDN impulse response from its modal decomposition: $h(0) = d$ for the direct path
and $h(n) = \sum_{i=1}^{\mathfrak{N}} h_i(n)$ for $n \ge 1$. -/
noncomputable def modalImpulseResponse {M : ℕ} (ρ lam : Fin M → ℂ) (d : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then d else ∑ i : Fin M, modalTerm (ρ i) (lam i) n

/-- At sample $n = 0$, the modal impulse response equals the direct-path gain $d$. -/
@[simp]
theorem modalImpulseResponse_zero {M : ℕ} (ρ lam : Fin M → ℂ) (d : ℂ) :
    modalImpulseResponse ρ lam d 0 = d :=
  rfl

/-- At any positive sample $n \ne 0$, the modal impulse response equals
$\sum_{i} \rho_i \lambda_i^n$. -/
theorem modalImpulseResponse_of_ne_zero {M : ℕ} (ρ lam : Fin M → ℂ) (d : ℂ) {n : ℕ}
    (hn : n ≠ 0) :
    modalImpulseResponse ρ lam d n = ∑ i : Fin M, ρ i * lam i ^ n := by
  simp [modalImpulseResponse, hn, modalTerm_eq_mul_pow]

/-- At sample $n + 1$, the modal impulse response equals $\sum_{i} \rho_i \lambda_i^{n+1}$. -/
@[simp]
theorem modalImpulseResponse_succ {M : ℕ} (ρ lam : Fin M → ℂ) (d : ℂ) (n : ℕ) :
    modalImpulseResponse ρ lam d (n + 1) = ∑ i : Fin M, ρ i * lam i ^ (n + 1) :=
  modalImpulseResponse_of_ne_zero ρ lam d (Nat.succ_ne_zero n)

/-- Triangle-inequality upper bound on the impulse response magnitude at $n \ge 1$. -/
theorem norm_modalImpulseResponse_le {M : ℕ} (ρ lam : Fin M → ℂ) (d : ℂ) {n : ℕ}
    (hn : n ≠ 0) :
    ‖modalImpulseResponse ρ lam d n‖ ≤ ∑ i : Fin M, ‖ρ i‖ * ‖lam i‖ ^ n := by
  rw [modalImpulseResponse_of_ne_zero ρ lam d hn]
  refine (norm_sum_le Finset.univ _).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [norm_mul, norm_pow]

/-- Asymptotic decay of the modal impulse response when all poles lie strictly inside the open
unit disk ($\|\lambda_i\| < 1$). -/
theorem tendsto_modalImpulseResponse_zero {M : ℕ} (ρ lam : Fin M → ℂ) (d : ℂ)
    (hstable : ∀ i : Fin M, ‖lam i‖ < 1) :
    Filter.Tendsto (modalImpulseResponse ρ lam d) Filter.atTop (nhds 0) := by
  have hsum :
      Filter.Tendsto (fun n : ℕ ↦ ∑ i : Fin M, ρ i * lam i ^ n) Filter.atTop (nhds 0) := by
    classical
    have hfin : ∀ s : Finset (Fin M),
        Filter.Tendsto (fun n : ℕ ↦ ∑ i ∈ s, ρ i * lam i ^ n) Filter.atTop (nhds 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          have hpow : Filter.Tendsto (fun n : ℕ ↦ lam a ^ n) Filter.atTop (nhds 0) :=
            tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hstable a)
          have ha_lim : Filter.Tendsto (fun n : ℕ ↦ ρ a * lam a ^ n) Filter.atTop (nhds 0) := by
            simpa using hpow.const_mul (ρ a)
          simpa using ha_lim.add ih
    exact hfin Finset.univ
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ne_atTop 0] with n hn
  exact (modalImpulseResponse_of_ne_zero ρ lam d hn).symm

/-- Z-transform series identity for the modal impulse response outside the spectral radius
($\|\lambda_i\| < \|z\|$ for all $i$):
$$\sum_{n=0}^{\infty} h(n) z^{-n} = \left(d - \sum_{i=1}^{\mathfrak{N}} \rho_i\right)
  + \sum_{i=1}^{\mathfrak{N}} \frac{\rho_i}{1 - \lambda_i z^{-1}}.$$ -/
theorem hasSum_modalImpulseResponse_zpow {M : ℕ} (ρ lam : Fin M → ℂ) (d z : ℂ)
    (hz : z ≠ 0) (hdom : ∀ i : Fin M, ‖lam i‖ < ‖z‖) :
    HasSum (fun n : ℕ ↦ modalImpulseResponse ρ lam d n * z⁻¹ ^ n)
      ((d - ∑ i : Fin M, ρ i) + ∑ i : Fin M, ρ i * (1 - lam i * z⁻¹)⁻¹) := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hmode : ∀ i : Fin M,
      HasSum (fun n : ℕ ↦ (ρ i * lam i ^ n) * z⁻¹ ^ n) (ρ i * (1 - lam i * z⁻¹)⁻¹) := by
    intro i
    have hlt : ‖lam i * z⁻¹‖ < 1 := by
      rw [norm_mul, norm_inv]
      exact (div_lt_one hzpos).mpr (hdom i)
    have hgeom := (hasSum_geometric_of_norm_lt_one hlt).mul_left (ρ i)
    refine hgeom.congr_fun fun n ↦ ?_
    rw [mul_pow, mul_assoc]
  have hall :
      HasSum (fun n : ℕ ↦ ∑ i : Fin M, (ρ i * lam i ^ n) * z⁻¹ ^ n)
        (∑ i : Fin M, ρ i * (1 - lam i * z⁻¹)⁻¹) :=
    hasSum_sum fun i _ ↦ hmode i
  have hzero :
      HasSum (fun n : ℕ ↦ if n = 0 then d - ∑ i : Fin M, ρ i else 0)
        (d - ∑ i : Fin M, ρ i) :=
    hasSum_single 0 fun n hn ↦ ite_eq_right fun h ↦ absurd h hn
  refine (hzero.add hall).congr_fun fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn
    simp
  · simp [modalImpulseResponse_of_ne_zero ρ lam d hn, hn, Finset.sum_mul]

/-- Partial-fraction Z-transform identity for a strictly proper FDN transfer function whose
residues satisfy $\sum_{i=1}^{\mathfrak{N}} \rho_i = 0$:
$$\sum_{n=0}^{\infty} h(n) z^{-n} = d + \sum_{i=1}^{\mathfrak{N}}
  \frac{\rho_i}{1 - \lambda_i z^{-1}}.$$ -/
theorem hasSum_modalImpulseResponse_zpow_of_sum_residue_eq_zero {M : ℕ} (ρ lam : Fin M → ℂ)
    (d z : ℂ) (hz : z ≠ 0) (hdom : ∀ i : Fin M, ‖lam i‖ < ‖z‖)
    (hsumρ : ∑ i : Fin M, ρ i = 0) :
    HasSum (fun n : ℕ ↦ modalImpulseResponse ρ lam d n * z⁻¹ ^ n)
      (d + ∑ i : Fin M, ρ i * (1 - lam i * z⁻¹)⁻¹) := by
  have h := hasSum_modalImpulseResponse_zpow ρ lam d z hz hdom
  rwa [hsumρ, sub_zero] at h

/-! ### Modal Excitation Spread -/

/-- Maximum residue modulus $\max_j |\rho_j|$ across all $\mathfrak{N} \ge 1$ modes. -/
noncomputable def maxResidueNorm {M : ℕ} [NeZero M] (ρ : Fin M → ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖ρ i‖)

/-- Definitional unfolding of `maxResidueNorm`. -/
theorem maxResidueNorm_def {M : ℕ} [NeZero M] (ρ : Fin M → ℂ) :
    maxResidueNorm ρ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖ρ i‖) := rfl

/-- Every residue modulus is bounded above by `maxResidueNorm`. -/
theorem norm_le_maxResidueNorm {M : ℕ} [NeZero M] (ρ : Fin M → ℂ) (i : Fin M) :
    ‖ρ i‖ ≤ maxResidueNorm ρ :=
  Finset.le_sup' (fun j ↦ ‖ρ j‖) (Finset.mem_univ i)

/-- The maximum residue modulus is nonnegative. -/
theorem maxResidueNorm_nonneg {M : ℕ} [NeZero M] (ρ : Fin M → ℂ) :
    0 ≤ maxResidueNorm ρ :=
  (norm_nonneg (ρ 0)).trans (norm_le_maxResidueNorm ρ 0)

/-- The maximum residue modulus is strictly positive if and only if at least one residue is
nonzero. -/
theorem maxResidueNorm_pos_iff {M : ℕ} [NeZero M] (ρ : Fin M → ℂ) :
    0 < maxResidueNorm ρ ↔ ∃ i : Fin M, ρ i ≠ 0 := by
  constructor
  · intro hpos
    by_contra hall
    push Not at hall
    have hle : maxResidueNorm ρ ≤ 0 :=
      Finset.sup'_le _ _ fun i _ ↦ by simp [hall i]
    linarith
  · rintro ⟨i, hi⟩
    exact lt_of_lt_of_le (norm_pos_iff.mpr hi) (norm_le_maxResidueNorm ρ i)

/-- Uniform scaling scales the maximum residue modulus by $\|\alpha\|$. -/
theorem maxResidueNorm_smul {M : ℕ} [NeZero M] (α : ℂ) (ρ : Fin M → ℂ) :
    maxResidueNorm (fun i ↦ α * ρ i) = ‖α‖ * maxResidueNorm ρ := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_maxResidueNorm ρ i) (norm_nonneg α)
  · obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ ‖ρ i‖)
    calc
      ‖α‖ * maxResidueNorm ρ = ‖α‖ * ‖ρ i₀‖ := by
        unfold maxResidueNorm
        rw [hi₀]
      _ = ‖α * ρ i₀‖ := (norm_mul α (ρ i₀)).symm
      _ ≤ maxResidueNorm (fun i ↦ α * ρ i) :=
        norm_le_maxResidueNorm (fun i ↦ α * ρ i) i₀

/-- Normalized modal excitation in decibels: $20 \log_{10}(|\rho_i| / \max_j |\rho_j|)$. -/
noncomputable def modalExcitationDb {M : ℕ} [NeZero M] (ρ : Fin M → ℂ) (i : Fin M) : ℝ :=
  20 * Real.logb 10 (‖ρ i‖ / maxResidueNorm ρ)

/-- Definitional unfolding of `modalExcitationDb`. -/
theorem modalExcitationDb_def {M : ℕ} [NeZero M] (ρ : Fin M → ℂ) (i : Fin M) :
    modalExcitationDb ρ i = 20 * Real.logb 10 (‖ρ i‖ / maxResidueNorm ρ) := rfl

/-- Every normalized modal excitation level in decibels is nonpositive when at least one residue
is nonzero. -/
theorem modalExcitationDb_le_zero {M : ℕ} [NeZero M] (ρ : Fin M → ℂ)
    (hρ : ∃ i : Fin M, ρ i ≠ 0) (i : Fin M) :
    modalExcitationDb ρ i ≤ 0 := by
  unfold modalExcitationDb
  by_cases hi : ρ i = 0
  · simp [hi]
  · have hmax : 0 < maxResidueNorm ρ := (maxResidueNorm_pos_iff ρ).mpr hρ
    have hpos : 0 < ‖ρ i‖ / maxResidueNorm ρ := div_pos (norm_pos_iff.mpr hi) hmax
    have hle1 : ‖ρ i‖ / maxResidueNorm ρ ≤ 1 :=
      (div_le_one hmax).mpr (norm_le_maxResidueNorm ρ i)
    have hlog : Real.logb 10 (‖ρ i‖ / maxResidueNorm ρ) ≤ 0 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) hpos, Real.rpow_zero]
      exact hle1
    linarith

/-- Normalized modal excitation in decibels is invariant under uniform nonzero scaling of all
residues. -/
theorem modalExcitationDb_smul {M : ℕ} [NeZero M] {α : ℂ} (hα : α ≠ 0) (ρ : Fin M → ℂ)
    (i : Fin M) :
    modalExcitationDb (fun j ↦ α * ρ j) i = modalExcitationDb ρ i := by
  unfold modalExcitationDb
  rw [maxResidueNorm_smul, norm_mul, mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hα)]

/-- If all residues have equal modulus, every normalized modal excitation level is
$0\,\mathrm{dB}$. -/
theorem modalExcitationDb_eq_zero_of_const_norm {M : ℕ} [NeZero M] (ρ : Fin M → ℂ)
    (hconst : ∀ i j : Fin M, ‖ρ i‖ = ‖ρ j‖) (i : Fin M) :
    modalExcitationDb ρ i = 0 := by
  unfold modalExcitationDb
  by_cases hi : ρ i = 0
  · simp [hi]
  · have hmax : maxResidueNorm ρ = ‖ρ i‖ := by
      refine le_antisymm ?_ (norm_le_maxResidueNorm ρ i)
      exact Finset.sup'_le _ _ fun j _ ↦ (hconst j i).le
    rw [hmax, div_self (norm_ne_zero_iff.mpr hi), Real.logb_one, mul_zero]

/-- Modal excitation spread $\sigma_\rho$, defined as the population standard deviation of the
normalized modal excitation levels $20 \log_{10}(|\rho_i| / \max_j |\rho_j|)$. -/
noncomputable def modalExcitationSpread {M : ℕ} [NeZero M] (ρ : Fin M → ℂ) : ℝ :=
  Real.sqrt (((1 : ℝ) / (M : ℝ)) *
    ∑ i : Fin M, (modalExcitationDb ρ i - ((1 : ℝ) / (M : ℝ)) *
      ∑ j : Fin M, modalExcitationDb ρ j) ^ 2)

/-- Definitional unfolding of `modalExcitationSpread`. -/
theorem modalExcitationSpread_def {M : ℕ} [NeZero M] (ρ : Fin M → ℂ) :
    modalExcitationSpread ρ =
      Real.sqrt (((1 : ℝ) / (M : ℝ)) *
        ∑ i : Fin M, (modalExcitationDb ρ i - ((1 : ℝ) / (M : ℝ)) *
          ∑ j : Fin M, modalExcitationDb ρ j) ^ 2) := rfl

/-- The modal excitation spread $\sigma_\rho$ is nonnegative. -/
theorem modalExcitationSpread_nonneg {M : ℕ} [NeZero M] (ρ : Fin M → ℂ) :
    0 ≤ modalExcitationSpread ρ :=
  Real.sqrt_nonneg _

/-- The modal excitation spread $\sigma_\rho$ is invariant under uniform nonzero scaling of the
residues ($\rho_i \mapsto \alpha \rho_i$ for $\alpha \ne 0$). -/
theorem modalExcitationSpread_smul {M : ℕ} [NeZero M] {α : ℂ} (hα : α ≠ 0) (ρ : Fin M → ℂ) :
    modalExcitationSpread (fun i ↦ α * ρ i) = modalExcitationSpread ρ := by
  unfold modalExcitationSpread
  simp_rw [modalExcitationDb_smul hα ρ]

/-- When all modes have equal residue magnitude, the modal excitation spread vanishes
($\sigma_\rho = 0$). -/
theorem modalExcitationSpread_eq_zero_of_const_norm {M : ℕ} [NeZero M] (ρ : Fin M → ℂ)
    (hconst : ∀ i j : Fin M, ‖ρ i‖ = ‖ρ j‖) :
    modalExcitationSpread ρ = 0 := by
  unfold modalExcitationSpread
  simp [modalExcitationDb_eq_zero_of_const_norm ρ hconst]

/-! ### Abel--Huang Normalized Echo Density and Mixing Time -/

/-- Root-mean-square amplitude $\sqrt{\frac{1}{W}\sum_{n=0}^{W-1} x(n)^2}$ of a finite window of
length $W$. -/
noncomputable def windowRms {W : ℕ} (x : Fin W → ℝ) : ℝ :=
  Real.sqrt (((1 : ℝ) / (W : ℝ)) * ∑ n : Fin W, x n ^ 2)

/-- The window RMS amplitude is nonnegative. -/
theorem windowRms_nonneg {W : ℕ} (x : Fin W → ℝ) : 0 ≤ windowRms x :=
  Real.sqrt_nonneg _

/-- Gaussian reference echo density value $0.3173$ ($\mathrm{erfc}(1/\sqrt{2})$) used in
Abel--Huang normalized echo density. -/
def gaussianEchoRef : ℝ := 0.3173

/-- The Gaussian reference echo density is strictly positive. -/
theorem gaussianEchoRef_pos : 0 < gaussianEchoRef := by
  norm_num [gaussianEchoRef]

/-- Fraction of samples in a window whose magnitude strictly exceeds the window RMS. -/
noncomputable def windowEchoDensity {W : ℕ} (x : Fin W → ℝ) : ℝ :=
  ((@Finset.filter _ (fun n : Fin W ↦ windowRms x < |x n|) (Classical.decPred _)
    Finset.univ).card : ℝ) / (W : ℝ)

/-- The raw window echo density is nonnegative. -/
theorem windowEchoDensity_nonneg {W : ℕ} (x : Fin W → ℝ) : 0 ≤ windowEchoDensity x := by
  unfold windowEchoDensity
  positivity

/-- The raw window echo density is at most $1$. -/
theorem windowEchoDensity_le_one {W : ℕ} (x : Fin W → ℝ) : windowEchoDensity x ≤ 1 := by
  classical
  unfold windowEchoDensity
  rcases Nat.eq_zero_or_pos W with rfl | hW
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hW)]
    exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin W)

/-- Abel--Huang normalized echo density: window echo density divided by the Gaussian reference
value `gaussianEchoRef` ($0.3173$). -/
noncomputable def normalizedEchoDensity {W : ℕ} (x : Fin W → ℝ) : ℝ :=
  windowEchoDensity x / gaussianEchoRef

/-- The Abel--Huang normalized echo density is nonnegative. -/
theorem normalizedEchoDensity_nonneg {W : ℕ} (x : Fin W → ℝ) : 0 ≤ normalizedEchoDensity x :=
  div_nonneg (windowEchoDensity_nonneg x) gaussianEchoRef_pos.le

/-- Upper bound $1 / 0.3173$ on the Abel--Huang normalized echo density. -/
theorem normalizedEchoDensity_le {W : ℕ} (x : Fin W → ℝ) :
    normalizedEchoDensity x ≤ 1 / gaussianEchoRef :=
  div_le_div_of_nonneg_right (windowEchoDensity_le_one x) gaussianEchoRef_pos.le

/-- Extract the $w$-th non-overlapping window of length `windowLen` from an impulse response
sequence $h : \mathbb{N} \to \mathbb{R}$. -/
def windowSlice (windowLen : ℕ) (h : ℕ → ℝ) (w : ℕ) : Fin windowLen → ℝ :=
  fun k ↦ h (w * windowLen + k.1)

/-- Center time $((w + 1/2) \cdot W) / f_s$ of the $w$-th non-overlapping window of length $W$ at
sample rate $f_s$. -/
noncomputable def windowCenterTime (windowLen : ℕ) (sampleRate : ℝ) (w : ℕ) : ℝ :=
  ((w : ℝ) + 1 / 2) * (windowLen : ℝ) / sampleRate

/-- Mixing time $t_{\mathrm{mix}}$ derived from Abel--Huang normalized echo density: finds the
earliest non-overlapping window $w < \text{numWindows}$ whose normalized echo density reaches
$0.95$ and returns its center time $((w + 1/2) \cdot W) / f_s$. -/
noncomputable def echoMixingTime (numWindows windowLen : ℕ) (sampleRate : ℝ)
    (h : ℕ → ℝ) : Option ℝ :=
  let P : Fin numWindows → Prop := fun w ↦
    (0.95 : ℝ) ≤ normalizedEchoDensity (windowSlice windowLen h w.1)
  @dite _ (∃ w : Fin numWindows, P w) (Classical.propDecidable _)
    (fun hex ↦
      some (windowCenterTime windowLen sampleRate
        (@Fin.find numWindows P (Classical.decPred _) hex).1))
    (fun _ ↦ none)

/-- Exact specification of `echoMixingTime`: it returns `some t` if and only if $t$ is the center
time of a window $w$ whose normalized echo density is at least $0.95$ while all earlier windows
$w' < w$ remain strictly below $0.95$. -/
theorem echoMixingTime_eq_some_iff (numWindows windowLen : ℕ) (sampleRate : ℝ)
    (h : ℕ → ℝ) (t : ℝ) :
    echoMixingTime numWindows windowLen sampleRate h = some t ↔
      ∃ w : Fin numWindows,
        (0.95 : ℝ) ≤ normalizedEchoDensity (windowSlice windowLen h w.1) ∧
        (∀ w' : Fin numWindows, w' < w →
          normalizedEchoDensity (windowSlice windowLen h w'.1) < 0.95) ∧
        t = windowCenterTime windowLen sampleRate w.1 := by
  classical
  let P : Fin numWindows → Prop := fun w ↦
    (0.95 : ℝ) ≤ normalizedEchoDensity (windowSlice windowLen h w.1)
  constructor
  · intro hmix
    dsimp only [echoMixingTime] at hmix
    by_cases hex : ∃ w : Fin numWindows, P w
    · dsimp only [P] at hex
      rw [dite_eq_left] at hmix
      swap
      · exact hex
      injection hmix with ht
      refine ⟨Fin.find P hex, Fin.find_spec hex, ?_, ht.symm⟩
      intro w' hw'
      exact lt_of_not_ge (Fin.find_min hex hw')
    · dsimp only [P] at hex
      rw [dite_eq_right] at hmix
      swap
      · exact hex
      cases hmix
  · rintro ⟨w, hw, hmin, rfl⟩
    have hex : ∃ u : Fin numWindows,
        (0.95 : ℝ) ≤ normalizedEchoDensity (windowSlice windowLen h u.1) := ⟨w, hw⟩
    dsimp only [echoMixingTime]
    rw [dite_eq_left]
    swap
    · exact hex
    congr 2
    have heq : Fin.find P hex = w := by
      rcases lt_trichotomy (Fin.find P hex) w with hlt | heq | hgt
      · exact absurd (Fin.find_spec hex) (not_le_of_gt (hmin _ hlt))
      · exact heq
      · exact absurd hw (Fin.find_min hex hgt)
    exact congrArg Fin.val heq

/-- `echoMixingTime` returns `none` if and only if every window in `Fin numWindows` has
normalized echo density strictly below $0.95$. -/
theorem echoMixingTime_eq_none_iff (numWindows windowLen : ℕ) (sampleRate : ℝ)
    (h : ℕ → ℝ) :
    echoMixingTime numWindows windowLen sampleRate h = none ↔
      ∀ w : Fin numWindows, normalizedEchoDensity (windowSlice windowLen h w.1) < 0.95 := by
  classical
  dsimp only [echoMixingTime]
  by_cases hex : ∃ w : Fin numWindows,
      (0.95 : ℝ) ≤ normalizedEchoDensity (windowSlice windowLen h w.1)
  · rw [dite_eq_left]
    swap
    · exact hex
    simp only [reduceCtorEq, false_iff, not_forall, not_lt]
    exact hex
  · rw [dite_eq_right]
    swap
    · exact hex
    push Not at hex
    simp only [true_iff]
    exact hex

/-- Any constant-magnitude window has zero raw and zero normalized echo density. -/
theorem normalizedEchoDensity_eq_zero_of_const_abs {W : ℕ} (x : Fin W → ℝ) (c : ℝ)
    (hconst : ∀ n : Fin W, |x n| = c) :
    normalizedEchoDensity x = 0 := by
  classical
  have hempty : (Finset.univ.filter fun n : Fin W ↦ windowRms x < |x n|) = ∅ := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_lt]
    rw [hconst n]
    rcases Nat.eq_zero_or_pos W with rfl | hW
    · exact Fin.elim0 n
    · have hc : 0 ≤ c := by
        rw [← hconst n]
        exact abs_nonneg _
      have hsq : ∀ k : Fin W, x k ^ 2 = c ^ 2 := fun k ↦ by
        rw [← sq_abs, hconst k]
      have hrms : windowRms x = c := by
        unfold windowRms
        simp_rw [hsq]
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hWne : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
        have hcancel : (1 : ℝ) / (W : ℝ) * ((W : ℝ) * c ^ 2) = c ^ 2 := by
          field_simp [hWne]
        rw [hcancel, Real.sqrt_sq hc]
      rw [hrms]
  simp [normalizedEchoDensity, windowEchoDensity, hempty]

/-- Non-vacuity witness for `echoMixingTime`: on an alternating impulse signal `n % 2` with
window length $2$, the normalized echo density reaches $0.5 / 0.3173 \ge 0.95$ in the first
window, yielding $t_{\mathrm{mix}} = 1 / f_s$. -/
theorem echoMixingTime_alternating_witness (sampleRate : ℝ) :
    echoMixingTime 1 2 sampleRate (fun n ↦ if n % 2 = 0 then 0 else 1) =
      some (1 / sampleRate) := by
  classical
  let h : ℕ → ℝ := fun n ↦ if n % 2 = 0 then 0 else 1
  have hrms : windowRms (windowSlice 2 h 0) = Real.sqrt (1 / 2) := by
    unfold windowRms windowSlice
    simp [Fin.sum_univ_two, h]
  have hlt1 : windowRms (windowSlice 2 h 0) < |(1 : ℝ)| := by
    rw [hrms, abs_one]
    have hhalf : (1 : ℝ) / 2 < 1 := by norm_num
    simpa using Real.sqrt_lt_sqrt (by norm_num) hhalf
  have hle0 : ¬ windowRms (windowSlice 2 h 0) < |(0 : ℝ)| := by
    rw [abs_zero]
    exact not_lt_of_ge (windowRms_nonneg _)
  have hdens : normalizedEchoDensity (windowSlice 2 h 0) = (1 / 2 : ℝ) / gaussianEchoRef := by
    unfold normalizedEchoDensity windowEchoDensity
    have hcard :
        (Finset.univ.filter fun k : Fin 2 ↦
          windowRms (windowSlice 2 h 0) < |windowSlice 2 h 0 k|).card = 1 := by
      have hset :
          (Finset.univ.filter fun k : Fin 2 ↦
            windowRms (windowSlice 2 h 0) < |windowSlice 2 h 0 k|) = {1} := by
        ext k
        fin_cases k
        · simp only [Fin.zero_eta, Fin.isValue, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton, zero_ne_one, iff_false]
          simpa [windowSlice, h] using hle0
        · simp only [Fin.mk_one, Fin.isValue, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton, iff_true]
          simpa [windowSlice, h] using hlt1
      rw [hset, Finset.card_singleton]
    rw [hcard]
    norm_num
  have hge : (0.95 : ℝ) ≤ normalizedEchoDensity (windowSlice 2 h 0) := by
    rw [hdens, gaussianEchoRef]
    norm_num
  rw [echoMixingTime_eq_some_iff]
  refine ⟨0, hge, fun w' hw' ↦ absurd hw' (Fin.not_lt_zero w'), ?_⟩
  unfold windowCenterTime
  norm_num

end Papers.arxiv_2610_38768
