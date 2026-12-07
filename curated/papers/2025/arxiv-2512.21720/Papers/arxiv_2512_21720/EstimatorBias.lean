module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shizhe He, Avanika Narayan, Ishan S. Khare,
   Scott W. Linderman, Christopher Ré, Dan Biderman, "An Information Theoretic Perspective on
   Agentic System Design", arXiv:2512.21720 (v1), https://arxiv.org/abs/2512.21720v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2512_21720.MonteCarloEstimator
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Population Bias, InfoNCE KL Sandwich, and Asymptotic Consistency of the MI Estimator

This module analyzes the population expectation $\mathbb{E}[\hat{I}_{N, M}(X; Z)]$ of the
leave-one-in Monte Carlo mutual information estimator from He, Narayan, Khare, Linderman, Ré, and
Biderman, *"An Information Theoretic Perspective on Agentic System Design"* (`arXiv:2512.21720v1`),
under i.i.d. context draws $x_1, \dots, x_N \sim p$ and independent summary draws
$z_{ij} \sim W(\cdot \mid x_i)$ on finite alphabets.

All declarations rely solely on standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_21720.empMarginal`,
  `Papers.arxiv_2512_21720.expectedPMFMCEstimator`,
  `Papers.arxiv_2512_21720.sum_joint_pmfMCMutualInfoEstimator_eq_expectedPMFMCEstimator`:
  empirical marginal distribution $\hat{p}_x(z) = \frac{1}{N} \sum_{l=1}^N W(z \mid x_l)$,
  population expectation, and exact joint expectation identity (showing invariance in $M \ge 1$).
- `Papers.arxiv_2512_21720.expectedPMFMCEstimator_eq_sum_avg_discreteKLDiv`,
  `Papers.arxiv_2512_21720.expectedPMFMCEstimator_nonneg`,
  `Papers.arxiv_2512_21720.channelMutualInfoNat_sub_expectedPMFMCEstimator`,
  `Papers.arxiv_2512_21720.expectedPMFMCEstimator_le_channelMutualInfoNat`,
  `Papers.arxiv_2512_21720.expectedPMFMCEstimator_le_log`: conditional KL representation,
  exact KL bias decomposition
  $I(X; Z) - \mathbb{E}[\hat{I}_N] = \mathbb{E}_x[D_{\mathrm{KL}}(\hat{p}_x \Vert p_Z)]$,
  and multi-sample InfoNCE sandwich $0 \le \mathbb{E}[\hat{I}_N] \le \min(I(X; Z), \log N)$.
- `Papers.arxiv_2512_21720.expectedPMFMCEstimator_eq_channelMutualInfoNat_iff`,
  `Papers.arxiv_2512_21720.erratum_intro_unbiased_counterexample`: finite-$N$ unbiasedness holds
  if and only if $I(X; Z) = 0$, together with an explicit `Bool` counterexample at $N = 2$.
- `Papers.arxiv_2512_21720.channelMutualInfoNat_sub_expectedPMFMCEstimator_le_div_N`,
  `Papers.arxiv_2512_21720.tendsto_expectedPMFMCEstimator_atTop`: uniform $(|Z| - 1)/N$ upper
  bound on the downward bias and asymptotic unbiasedness as $N \to \infty$.

## Source correspondence

- `sections/preliminaries.tex` (`\label{sec:info-theoretic-setup}`, lines 74–78): plug-in Monte
  Carlo approximation of $I(X; Z)$ under $x_l \sim p(x)$ and $z_{ij} \sim p(z \mid x_i)$.
- `sections/introduction.tex` (`\label{introduction}`, line 18): bias vs asymptotic consistency of
  the Monte Carlo mutual information estimator.

## Formalization Notes

In `arXiv:2512.21720v1`, `sections/introduction.tex` (line 18) describes $\hat{I}(X; Z)$ as an
"unbiased estimator" of $I(X; Z)$. Because the positive context $x_i$ is included in the empirical
marginal $\frac{1}{N} \sum_{l=1}^N p(z_{ij} \mid x_l)$ (`sections/preliminaries.tex`, line 75),
the estimator is a multi-sample variational lower bound whose finite-$N$ expectation satisfies
$I(X; Z) - \mathbb{E}[\hat{I}_{N, M}] = \mathbb{E}_x[D_{\mathrm{KL}}(\hat{p}_x \Vert p_Z)] \ge 0$,
with equality if and only if $I(X; Z) = 0$
(`expectedPMFMCEstimator_eq_channelMutualInfoNat_iff`, `erratum_intro_unbiased_counterexample`);
it is asymptotically unbiased at rate $O(1/N)$ as $N \to \infty$
(`channelMutualInfoNat_sub_expectedPMFMCEstimator_le_div_N`,
`tendsto_expectedPMFMCEstimator_atTop`). See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_21720

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

private lemma prod_mul_single {ι α : Type*} [Fintype ι] [DecidableEq ι] (w : ι → α → ℝ) (i₀ : ι)
    (g : α → ℝ) (ζ : ι → α) : (∏ k : ι, w k (ζ k)) * g (ζ i₀) =
      ∏ k : ι, (fun k a ↦ if k = i₀ then w k a * g a else w k a) k (ζ k) := by
  dsimp only; rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ w k (ζ k)) (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.prod_congr rfl fun k hk ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hk).1]; ring

private lemma sum_pi_prod_one {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    {w : ι → α → ℝ} (hw : ∀ k, ∑ a : α, w k a = 1) : (∑ ζ : ι → α, ∏ k : ι, w k (ζ k)) = 1 := by
  rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun k _ ↦ hw k

private lemma sum_pi_prod_mul_gen {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (w : ι → α → ℝ) (i₀ : ι) (g : α → ℝ) : (∑ ζ : ι → α, (∏ k : ι, w k (ζ k)) * g (ζ i₀)) =
      (∑ a : α, w i₀ a * g a) * ∏ k ∈ Finset.univ.erase i₀, ∑ a : α, w k a := by
  rw [Finset.sum_congr rfl fun ζ _ ↦ prod_mul_single w i₀ g ζ,
    ← Fintype.prod_sum (fun k a ↦ if k = i₀ then w k a * g a else w k a),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]; congr 1
  · exact Finset.sum_congr rfl fun a _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  · exact Finset.prod_congr rfl fun k hk ↦ Finset.sum_congr rfl fun a _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hk).1

private lemma sum_pi_prod_mul_eval {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    {w : ι → α → ℝ} (hw : ∀ k, ∑ a : α, w k a = 1) (i₀ : ι) (g : α → ℝ) :
    (∑ ζ : ι → α, (∏ k : ι, w k (ζ k)) * g (ζ i₀)) = ∑ a : α, w i₀ a * g a := by
  rw [sum_pi_prod_mul_gen, Finset.prod_eq_one fun k _ ↦ hw k, mul_one]

private lemma sum_pi_prod_mul_eval₂ {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    {w : ι → α → ℝ} (hw : ∀ k, ∑ a : α, w k a = 1) {i₀ i₁ : ι} (hne : i₀ ≠ i₁) (g₀ g₁ : α → ℝ) :
    (∑ ζ : ι → α, (∏ k : ι, w k (ζ k)) * (g₀ (ζ i₀) * g₁ (ζ i₁))) =
      (∑ a : α, w i₀ a * g₀ a) * (∑ a : α, w i₁ a * g₁ a) := by
  let w' : ι → α → ℝ := fun k a ↦ if k = i₁ then w k a * g₁ a else w k a
  simp_rw [show ∀ ζ : ι → α, (∏ k : ι, w k (ζ k)) * (g₀ (ζ i₀) * g₁ (ζ i₁)) =
    (∏ k : ι, w' k (ζ k)) * g₀ (ζ i₀) from fun ζ ↦ by
      rw [← mul_assoc, mul_right_comm, prod_mul_single w i₁ g₁ ζ]]
  rw [sum_pi_prod_mul_gen w' i₀ g₀,
    ← Finset.mul_prod_erase (Finset.univ.erase i₀) _ (Finset.mem_erase.mpr ⟨hne.symm,
      Finset.mem_univ i₁⟩), Finset.prod_eq_one fun k hk ↦ by
      simp_rw [w', ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hk).1]; exact hw k]
  simp [w', hne]

private lemma discreteKLDiv_le_chiSq {Z : Type*} [Fintype Z] {u q : Z → ℝ}
    (hu₀ : ∀ z, 0 ≤ u z) (hq₀ : ∀ z, 0 ≤ q z) (hu₁ : ∑ z, u z = 1) (hq₁ : ∑ z, q z = 1)
    (hsupp : ∀ z, q z = 0 → u z = 0) :
    discreteKLDiv u q ≤ ∑ z : Z, if q z = 0 then 0 else (u z - q z) ^ 2 / q z := by
  rw [discreteKLDiv_eq_sum]; refine (Finset.sum_le_sum (g := fun z ↦
    (if q z = 0 then 0 else (u z - q z) ^ 2 / q z) + (u z - q z)) fun z _ ↦ ?_).trans_eq ?_
  · rcases eq_or_lt_of_le (hq₀ z) with hq0 | hq_pos; · rw [hq0.symm, hsupp z hq0.symm]; simp
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq_pos.ne']
    rcases eq_or_lt_of_le (hu₀ z) with hu0 | hu_pos
    · rw [hu0.symm, zero_mul]; exact le_of_eq (by field_simp [hq_pos.ne']; ring)
    · refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hu_pos hq_pos))
        hu_pos.le).trans_eq (by field_simp [hq_pos.ne']; ring)
  · rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hu₁, hq₁, sub_self, add_zero]

/-! ### Empirical Marginal Distribution -/

section EmpMarginal

variable {X Z : Type*}

/-- Empirical marginal distribution $\hat{p}_x(z) = \frac{1}{N} \sum_{l=1}^N W(z \mid x_l)$
induced by $N$ sampled contexts `x : Fin N → X` under channel `W`. -/
def empMarginal (N : ℕ) (W : DiscreteChannel X Z) (x : Fin N → X) (z : Z) : ℝ :=
  (N : ℝ)⁻¹ * ∑ l : Fin N, (W (x l) z).toReal

/-- Definitional unfolding of `empMarginal`. -/
lemma empMarginal_def (N : ℕ) (W : DiscreteChannel X Z) (x : Fin N → X) :
    empMarginal N W x = fun z ↦ (N : ℝ)⁻¹ * ∑ l : Fin N, (W (x l) z).toReal := by rfl

/-- Pointwise evaluation of `empMarginal N W x z`. -/
@[simp, grind =]
theorem empMarginal_apply (N : ℕ) (W : DiscreteChannel X Z) (x : Fin N → X)
    (z : Z) : empMarginal N W x z = (N : ℝ)⁻¹ * ∑ l : Fin N, (W (x l) z).toReal := by rfl

private lemma empMarginal_nonneg (N : ℕ) (W : DiscreteChannel X Z) (x : Fin N → X) (z : Z) :
    0 ≤ empMarginal N W x z := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
  (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)

private lemma sum_empMarginal_eq_one [Fintype Z] {N : ℕ} (hN : 0 < N) (W : DiscreteChannel X Z)
    (x : Fin N → X) : ∑ z : Z, empMarginal N W x z = 1 := by
  simp_rw [empMarginal_apply, ← Finset.mul_sum]; rw [Finset.sum_comm]
  simp_rw [show ∀ l, ∑ z : Z, (W (x l) z).toReal = 1 from fun l ↦ (W (x l)).sum_toReal_eq_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    inv_mul_cancel₀ ((Nat.cast_ne_zero (R := ℝ)).mpr hN.ne')]

private lemma toReal_apply_eq_zero_of_empMarginal_eq_zero {N : ℕ} (hN : 0 < N)
    (W : DiscreteChannel X Z) (x : Fin N → X) (i : Fin N) (z : Z)
    (hm : empMarginal N W x z = 0) : (W (x i) z).toReal = 0 := by
  rw [empMarginal_apply] at hm; exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    ENNReal.toReal_nonneg).mp ((mul_eq_zero.mp hm).resolve_left
      (inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne'))) i (Finset.mem_univ i)

private lemma empMarginal_eq_zero_of_output_eq_zero [Finite X] {N : ℕ} (p : PMF X)
    (W : DiscreteChannel X Z) {x : Fin N → X} (hpx : ∏ k : Fin N, (p (x k)).toReal ≠ 0) (z : Z)
    (hq : (channelOutputPMF p W z).toReal = 0) : empMarginal N W x z = 0 := by
  cases nonempty_fintype X; rw [toReal_channelOutputPMF_apply] at hq
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp hq
  rw [empMarginal_apply, Finset.sum_eq_zero fun l _ ↦
    (mul_eq_zero.mp (h0 (x l) (Finset.mem_univ _))).resolve_left fun hp0 ↦
      hpx (Finset.prod_eq_zero (Finset.mem_univ l) hp0), mul_zero]

private lemma mul_discreteKLDiv_empMarginal_nonneg [Finite X] [Fintype Z] {N : ℕ} (hN : 0 < N)
    (p : PMF X) (W : DiscreteChannel X Z) (x : Fin N → X) :
    0 ≤ (∏ k : Fin N, (p (x k)).toReal) *
      discreteKLDiv (empMarginal N W x) (fun z ↦ (channelOutputPMF p W z).toReal) :=
  if hpx : (∏ k : Fin N, (p (x k)).toReal) = 0 then by simp [hpx]
  else mul_nonneg (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    (discreteKLDiv_nonneg (empMarginal_nonneg N W x) (fun _ ↦ ENNReal.toReal_nonneg)
      (sum_empMarginal_eq_one hN W x) (channelOutputPMF p W).sum_toReal_eq_one
      (empMarginal_eq_zero_of_output_eq_zero p W hpx))

private lemma sum_mse_empMarginal_le [Fintype X] {N : ℕ} (hN : 0 < N) (p : PMF X)
    (W : DiscreteChannel X Z) (z : Z) :
    (∑ x : Fin N → X, (∏ k : Fin N, (p (x k)).toReal) *
      (empMarginal N W x z - (channelOutputPMF p W z).toReal) ^ 2) ≤
      (N : ℝ)⁻¹ * ((channelOutputPMF p W z).toReal * (1 - (channelOutputPMF p W z).toReal)) := by
  let qz := (channelOutputPMF p W z).toReal; let Y : X → ℝ := fun x₀ ↦ (W x₀ z).toReal - qz
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hmean0 : ∑ x₀ : X, (p x₀).toReal * Y x₀ = 0 := by
    simp_rw [Y, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul,
      ← toReal_channelOutputPMF_apply]; exact sub_self qz
  have hvar_le : ∑ x₀ : X, (p x₀).toReal * (Y x₀) ^ 2 ≤ qz * (1 - qz) := by
    refine (Finset.sum_le_sum (g := fun x₀ ↦
      (p x₀).toReal * ((W x₀ z).toReal * (1 - 2 * qz) + qz ^ 2)) fun x₀ _ ↦
      mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg).trans_eq ?_
    · have hw1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (W x₀).coe_le_one z)
      dsimp [Y]; nlinarith [ENNReal.toReal_nonneg (a := W x₀ z)]
    · simp_rw [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← toReal_channelOutputPMF_apply, p.sum_toReal_eq_one]; ring
  have hsub (x : Fin N → X) : empMarginal N W x z - qz = (N : ℝ)⁻¹ * ∑ l : Fin N, Y (x l) := by
    simp_rw [Y, qz, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hN0, empMarginal_apply]
  have hx (x : Fin N → X) : (∏ k : Fin N, (p (x k)).toReal) * (empMarginal N W x z - qz) ^ 2 =
      ((N : ℝ) ^ 2)⁻¹ * ∑ l : Fin N, ∑ l' : Fin N,
        (∏ k : Fin N, (p (x k)).toReal) * (Y (x l) * Y (x l')) := by
    rw [hsub x, mul_pow, inv_pow, sq (∑ l : Fin N, Y (x l)), Finset.sum_mul_sum,
      ← mul_left_comm (((N : ℝ) ^ 2)⁻¹), Finset.mul_sum]
    exact congr_arg _ (Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _)
  rw [Finset.sum_congr rfl fun x _ ↦ hx x, ← Finset.mul_sum, Finset.sum_comm]
  have hpair (l : Fin N) : (∑ x : Fin N → X, ∑ l' : Fin N, (∏ k : Fin N, (p (x k)).toReal) *
      (Y (x l) * Y (x l'))) = ∑ x₀ : X, (p x₀).toReal * (Y x₀) ^ 2 := by
    have hoff : (∑ l' ∈ Finset.univ.erase l, ∑ x : Fin N → X,
        (∏ k : Fin N, (p (x k)).toReal) * (Y (x l) * Y (x l'))) = 0 :=
      Finset.sum_eq_zero fun l' hl' ↦ by
        rw [sum_pi_prod_mul_eval₂ (fun _ ↦ p.sum_toReal_eq_one) (Finset.mem_erase.mp hl').1.symm,
          hmean0, zero_mul]
    rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ l), hoff, add_zero,
      sum_pi_prod_mul_eval (fun _ ↦ p.sum_toReal_eq_one) l (fun x₀ ↦ Y x₀ * Y x₀)]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← sq]
  simp_rw [hpair, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sq (N : ℝ), mul_inv, mul_assoc, inv_mul_cancel_left₀ hN0]
  exact mul_le_mul_of_nonneg_left hvar_le (inv_nonneg.mpr (Nat.cast_nonneg N))

end EmpMarginal

/-! ### Population Expectation, KL Bias Identity, and Consistency -/

section Population

variable {X Z : Type*} [Fintype X] [Fintype Z]

/-- Population expectation of the Monte Carlo mutual information estimator on finite alphabets
under i.i.d. context draws $x_1, \dots, x_N \sim p$ and summary draws $z \sim W(\cdot \mid x_i)$. -/
def expectedPMFMCEstimator (N : ℕ) (p : PMF X) (W : DiscreteChannel X Z) : ℝ :=
  ∑ x : Fin N → X, (∏ k : Fin N, (p (x k)).toReal) *
    ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ z : Z, (W (x i) z).toReal *
      (Real.log (W (x i) z).toReal - Real.log (empMarginal N W x z)))

/-- Definitional unfolding of `expectedPMFMCEstimator`. -/
lemma expectedPMFMCEstimator_def (N : ℕ) (p : PMF X) :
    expectedPMFMCEstimator (Z := Z) N p = fun W ↦ ∑ x : Fin N → X,
      (∏ k : Fin N, (p (x k)).toReal) * ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ z : Z, (W (x i) z).toReal *
        (Real.log (W (x i) z).toReal - Real.log (empMarginal N W x z))) := by rfl

/-- Pointwise formula for `expectedPMFMCEstimator N p W`. -/
@[grind =]
theorem expectedPMFMCEstimator_apply (N : ℕ) (p : PMF X) (W : DiscreteChannel X Z) :
    expectedPMFMCEstimator N p W = ∑ x : Fin N → X, (∏ k : Fin N, (p (x k)).toReal) *
      ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ z : Z, (W (x i) z).toReal *
        (Real.log (W (x i) z).toReal - Real.log (empMarginal N W x z))) := by rfl

/-- Full joint finite-sum expectation identity: for every $M > 0$, the exact expectation of
`pmfMCMutualInfoEstimator W x z` over $x \sim p^{\otimes N}$ and independent summaries
$z_{ij} \sim W(x_i)$ equals `expectedPMFMCEstimator N p W` (and is invariant in $M$). -/
theorem sum_joint_pmfMCMutualInfoEstimator_eq_expectedPMFMCEstimator {N M : ℕ} (hM : 0 < M)
    (p : PMF X) (W : DiscreteChannel X Z) :
    (∑ x : Fin N → X, ∑ z : Fin N → Fin M → Z,
      (∏ k : Fin N, (p (x k)).toReal) * (∏ a : Fin N, ∏ b : Fin M, (W (x a) (z a b)).toReal) *
        pmfMCMutualInfoEstimator W x z) = expectedPMFMCEstimator N p W := by
  rw [expectedPMFMCEstimator_apply]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp_rw [pmfMCMutualInfoEstimator_apply, mcMutualInfoEstimator_apply, ← empMarginal_apply,
    mul_assoc, ← Finset.mul_sum]; congr 1
  have hw_row (a : Fin N) : ∑ row : Fin M → Z, ∏ b : Fin M, (W (x a) (row b)).toReal = 1 :=
    sum_pi_prod_one fun _ ↦ (W (x a)).sum_toReal_eq_one
  let g (i : Fin N) (z₀ : Z) := Real.log (W (x i) z₀).toReal - Real.log (empMarginal N W x z₀)
  have hz (z : Fin N → Fin M → Z) : (∏ a : Fin N, ∏ b : Fin M, (W (x a) (z a b)).toReal) *
      (((N : ℝ) * (M : ℝ))⁻¹ * ∑ i : Fin N, ∑ j : Fin M, g i (z i j)) =
      ((N : ℝ) * (M : ℝ))⁻¹ * ∑ i : Fin N, ∑ j : Fin M,
        (∏ a : Fin N, ∏ b : Fin M, (W (x a) (z a b)).toReal) * g i (z i j) := by
    rw [← mul_left_comm, Finset.mul_sum]
    exact congr_arg _ (Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _)
  rw [Finset.sum_congr rfl fun z _ ↦ hz z, ← Finset.mul_sum, Finset.sum_comm]
  have hrow_i (i : Fin N) : (∑ z : Fin N → Fin M → Z, ∑ j : Fin M,
      (∏ a : Fin N, ∏ b : Fin M, (W (x a) (z a b)).toReal) * g i (z i j)) =
      ∑ _j : Fin M, ∑ z₀ : Z, (W (x i) z₀).toReal * g i z₀ := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_pi_prod_mul_eval hw_row i (fun row ↦ g i (row j)),
      sum_pi_prod_mul_eval (fun _ ↦ (W (x i)).sum_toReal_eq_one) j (g i)]
  rw [Finset.sum_congr rfl fun i _ ↦ hrow_i i]
  simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  dsimp [g]; field_simp [Nat.cast_ne_zero.mpr hM.ne']

/-- Conditional KL representation of `expectedPMFMCEstimator` for $N > 0$: given contexts $x$, the
inner conditional expectation over $z_{ij}$ equals
$\frac{1}{N} \sum_{i=1}^N D_{\mathrm{KL}}(W_{x_i} \Vert \hat{p}_x)$. -/
theorem expectedPMFMCEstimator_eq_sum_avg_discreteKLDiv {N : ℕ} (hN : 0 < N) (p : PMF X)
    (W : DiscreteChannel X Z) : expectedPMFMCEstimator N p W = ∑ x : Fin N → X,
      (∏ k : Fin N, (p (x k)).toReal) * ((N : ℝ)⁻¹ * ∑ i : Fin N,
        discreteKLDiv (fun z ↦ (W (x i) z).toReal) (empMarginal N W x)) := by
  rw [expectedPMFMCEstimator_apply]; refine Finset.sum_congr rfl fun x _ ↦ congr_arg _
    (congr_arg _ (Finset.sum_congr rfl fun i _ ↦ ?_))
  rw [discreteKLDiv_eq_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := W (x i) z)) with h0 | h; · simp [h0.symm]
  rw [Real.log_div h.ne' fun hm0 ↦
    h.ne' (toReal_apply_eq_zero_of_empMarginal_eq_zero hN W x i z hm0)]

/-- Population expectation `expectedPMFMCEstimator N p W` is always nonnegative. -/
theorem expectedPMFMCEstimator_nonneg (N : ℕ) (p : PMF X) (W : DiscreteChannel X Z) :
    0 ≤ expectedPMFMCEstimator N p W := by
  rcases Nat.eq_zero_or_pos N with rfl | hN; · simp [expectedPMFMCEstimator_apply]
  rw [expectedPMFMCEstimator_eq_sum_avg_discreteKLDiv hN]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦
    ENNReal.toReal_nonneg) (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun i _ ↦ discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
      (empMarginal_nonneg N W x) (W (x i)).sum_toReal_eq_one (sum_empMarginal_eq_one hN W x)
      (toReal_apply_eq_zero_of_empMarginal_eq_zero hN W x i)))

/-- Exact finite-$N$ InfoNCE bias identity:
$I_{\mathrm{nat}}(p, W) - \mathbb{E}[\hat{I}_N(p, W)] =
\mathbb{E}_{x \sim p^{\otimes N}}[D_{\mathrm{KL}}(\hat{p}_x \Vert p_Z)]$. -/
theorem channelMutualInfoNat_sub_expectedPMFMCEstimator {N : ℕ} (hN : 0 < N) (p : PMF X)
    (W : DiscreteChannel X Z) : channelMutualInfoNat p W - expectedPMFMCEstimator N p W =
      ∑ x : Fin N → X, (∏ k : Fin N, (p (x k)).toReal) *
        discreteKLDiv (empMarginal N W x) (fun z ↦ (channelOutputPMF p W z).toReal) := by
  let q : Z → ℝ := fun z ↦ (channelOutputPMF p W z).toReal
  let f (x₀ : X) : ℝ := ∑ z : Z, (W x₀ z).toReal * Real.log ((W x₀ z).toReal / q z)
  have hmi : channelMutualInfoNat p W = ∑ x : Fin N → X, (∏ k : Fin N, (p (x k)).toReal) *
      ((N : ℝ)⁻¹ * ∑ i : Fin N, f (x i)) := by
    have hx (x : Fin N → X) : (∏ k : Fin N, (p (x k)).toReal) * ((N : ℝ)⁻¹ * ∑ i : Fin N,
        f (x i)) = (N : ℝ)⁻¹ * ∑ i : Fin N, (∏ k : Fin N, (p (x k)).toReal) * f (x i) := by
      rw [← mul_left_comm, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun x _ ↦ hx x, ← Finset.mul_sum, Finset.sum_comm]
    have hi (i : Fin N) : (∑ x : Fin N → X, (∏ k : Fin N, (p (x k)).toReal) * f (x i)) =
        channelMutualInfoNat p W := by
      rw [sum_pi_prod_mul_eval (fun _ ↦ p.sum_toReal_eq_one) i f, channelMutualInfoNat_def]
      exact Finset.sum_congr rfl fun x₀ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by dsimp [q]; ring
    simp_rw [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ ((Nat.cast_ne_zero (R := ℝ)).mpr hN.ne')]
  rw [hmi, expectedPMFMCEstimator_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hpx : (∏ k : Fin N, (p (x k)).toReal) = 0; · simp [hpx]
  rw [← mul_sub]; congr 1; rw [← mul_sub, ← Finset.sum_sub_distrib]
  trans (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ z : Z, (W (x i) z).toReal *
    (Real.log (empMarginal N W x z) - Real.log (q z))
  · congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := W (x i) z)) with h0 | h; · simp [h0.symm]
    rw [Real.log_div h.ne' fun hq0 ↦ h.ne'
      (toReal_apply_eq_zero_of_empMarginal_eq_zero hN W x i z
        (empMarginal_eq_zero_of_output_eq_zero p W hpx z hq0))]; ring
  · rw [Finset.sum_comm, Finset.mul_sum, discreteKLDiv_eq_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← Finset.sum_mul, ← mul_assoc, ← empMarginal_apply]
    rcases eq_or_lt_of_le (empMarginal_nonneg N W x z) with hm0 | hm_pos
    · rw [hm0.symm, zero_mul, zero_mul]
    · rw [Real.log_div hm_pos.ne' fun hq0 ↦
        hm_pos.ne' (empMarginal_eq_zero_of_output_eq_zero p W hpx z hq0)]

/-- Multi-sample InfoNCE lower bound: `expectedPMFMCEstimator N p W ≤ channelMutualInfoNat p W`. -/
theorem expectedPMFMCEstimator_le_channelMutualInfoNat {N : ℕ} (hN : 0 < N) (p : PMF X)
    (W : DiscreteChannel X Z) : expectedPMFMCEstimator N p W ≤ channelMutualInfoNat p W := by
  linarith [channelMutualInfoNat_sub_expectedPMFMCEstimator hN p W,
    Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) ↦ mul_discreteKLDiv_empMarginal_nonneg hN p W x]

/-- Population expectation upper bound: `expectedPMFMCEstimator N p W ≤ Real.log N` for $N > 0$. -/
theorem expectedPMFMCEstimator_le_log {N : ℕ} (hN : 0 < N) (p : PMF X) (W : DiscreteChannel X Z) :
    expectedPMFMCEstimator N p W ≤ Real.log N := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN; rw [expectedPMFMCEstimator_apply]
  have hterm (x : Fin N → X) (i : Fin N) (z : Z) :
      (W (x i) z).toReal * (Real.log (W (x i) z).toReal - Real.log (empMarginal N W x z)) ≤
        (W (x i) z).toReal * Real.log N := by
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := W (x i) z)) with hw0 | hw_pos
    · simp [hw0.symm]
    · refine mul_le_mul_of_nonneg_left ?_ hw_pos.le
      have hm_ge : (N : ℝ)⁻¹ * (W (x i) z).toReal ≤ empMarginal N W x z := by
        rw [empMarginal_apply]; exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
          (f := fun l : Fin N ↦ (W (x l) z).toReal) (fun _ _ ↦ ENNReal.toReal_nonneg)
          (Finset.mem_univ i)) (inv_nonneg.mpr hN_pos.le)
      have hlog := Real.log_le_log (mul_pos (inv_pos.mpr hN_pos) hw_pos) hm_ge
      rw [Real.log_mul (inv_ne_zero hN_pos.ne') hw_pos.ne', Real.log_inv] at hlog; linarith
  have hi (x : Fin N → X) (i : Fin N) : (∑ z : Z, (W (x i) z).toReal *
      (Real.log (W (x i) z).toReal - Real.log (empMarginal N W x z))) ≤ Real.log N :=
    (Finset.sum_le_sum fun z _ ↦ hterm x i z).trans_eq (by
      rw [← Finset.sum_mul, (W (x i)).sum_toReal_eq_one, one_mul])
  have hx (x : Fin N → X) : (N : ℝ)⁻¹ * (∑ i : Fin N, ∑ z : Z, (W (x i) z).toReal *
      (Real.log (W (x i) z).toReal - Real.log (empMarginal N W x z))) ≤ Real.log N :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hi x i)
      (inv_nonneg.mpr hN_pos.le)).trans_eq (by
        simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hN_pos.ne'])
  exact (Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hx x)
    (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)).trans_eq (by
      rw [← Finset.sum_mul, sum_pi_prod_one fun _ ↦ p.sum_toReal_eq_one, one_mul])

/-- Finite-$N$ unbiasedness holds if and only if `channelMutualInfoNat p W = 0`. -/
theorem expectedPMFMCEstimator_eq_channelMutualInfoNat_iff {N : ℕ} (hN : 0 < N) (p : PMF X)
    (W : DiscreteChannel X Z) :
    expectedPMFMCEstimator N p W = channelMutualInfoNat p W ↔ channelMutualInfoNat p W = 0 := by
  refine ⟨fun heq ↦ ?_, fun h0 ↦ le_antisymm
    (h0 ▸ expectedPMFMCEstimator_le_channelMutualInfoNat hN p W)
    (h0.symm ▸ expectedPMFMCEstimator_nonneg N p W)⟩
  have hbias0 : channelMutualInfoNat p W - expectedPMFMCEstimator N p W = 0 := by linarith
  rw [channelMutualInfoNat_sub_expectedPMFMCEstimator hN] at hbias0
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
    mul_discreteKLDiv_empMarginal_nonneg hN p W x).mp hbias0
  rw [channelMutualInfoNat_eq_sum_discreteKLDiv]; refine Finset.sum_eq_zero fun x₀ _ ↦ ?_
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p x₀)) with hp0 | hp_pos; · simp [hp0.symm]
  have hkl0 := (mul_eq_zero.mp (hall0 (fun _ ↦ x₀) (Finset.mem_univ _))).resolve_left
    (by simp [Finset.prod_const, pow_ne_zero N hp_pos.ne'])
  have hemp : empMarginal N W (fun _ : Fin N ↦ x₀) = fun z ↦ (W x₀ z).toReal := funext fun z ↦ by
    simp only [empMarginal_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, inv_mul_cancel_left₀ ((Nat.cast_ne_zero (R := ℝ)).mpr hN.ne')]
  rw [hemp] at hkl0; rw [hkl0, mul_zero]

/-- Uniform $(|Z| - 1) / N$ upper bound on the finite-$N$ downward InfoNCE bias via the
$\chi^2$-divergence bound on empirical marginals. -/
theorem channelMutualInfoNat_sub_expectedPMFMCEstimator_le_div_N {N : ℕ} (hN : 0 < N) (p : PMF X)
    (W : DiscreteChannel X Z) : channelMutualInfoNat p W - expectedPMFMCEstimator N p W ≤
      ((Fintype.card Z : ℝ) - 1) / (N : ℝ) := by
  let q : Z → ℝ := fun z ↦ (channelOutputPMF p W z).toReal
  rw [channelMutualInfoNat_sub_expectedPMFMCEstimator hN]
  refine (Finset.sum_le_sum (g := fun x ↦ ∑ z : Z, if q z = 0 then 0
    else (∏ k : Fin N, (p (x k)).toReal) * ((empMarginal N W x z - q z) ^ 2 / q z)) fun x _ ↦ by
    by_cases hpx : (∏ k : Fin N, (p (x k)).toReal) = 0; · simp [hpx]
    refine (mul_le_mul_of_nonneg_left (discreteKLDiv_le_chiSq (empMarginal_nonneg N W x)
      (fun _ ↦ ENNReal.toReal_nonneg) (sum_empMarginal_eq_one hN W x)
      (channelOutputPMF p W).sum_toReal_eq_one (empMarginal_eq_zero_of_output_eq_zero p W hpx))
      (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)).trans_eq ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_; split_ifs <;> ring).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun z : Z ↦ (N : ℝ)⁻¹ * (1 - q z)) fun z _ ↦ ?_).trans_eq ?_
  · rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := channelOutputPMF p W z)) with hq0 | hq_pos
    · have hqz0 : q z = 0 := hq0.symm
      rw [Finset.sum_eq_zero fun _ _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hqz0 h, hqz0, sub_zero,
        mul_one]; exact inv_nonneg.mpr (Nat.cast_nonneg N)
    · have hqz : ¬ q z = 0 := hq_pos.ne'
      simp only [hqz, ↓reduceIte]; simp_rw [← mul_div_assoc]; rw [← Finset.sum_div]
      refine (div_le_div_of_nonneg_right (sum_mse_empMarginal_le hN p W z) hq_pos.le).trans_eq ?_
      dsimp [q]; field_simp [hq_pos.ne']
  · rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, (channelOutputPMF p W).sum_toReal_eq_one, div_eq_inv_mul]

/-- Asymptotic unbiasedness (consistency) of `expectedPMFMCEstimator N p W` as $N \to \infty$. -/
theorem tendsto_expectedPMFMCEstimator_atTop (p : PMF X) (W : DiscreteChannel X Z) :
    Filter.Tendsto (fun N ↦ expectedPMFMCEstimator N p W) Filter.atTop
      (nhds (channelMutualInfoNat p W)) := by
  have hup : Filter.Tendsto
      (fun N : ℕ ↦ channelMutualInfoNat p W - ((Fintype.card Z : ℝ) - 1) / (N : ℝ))
      Filter.atTop (nhds (channelMutualInfoNat p W)) := by
    simpa [sub_zero] using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hup tendsto_const_nhds
    (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ by
      linarith [channelMutualInfoNat_sub_expectedPMFMCEstimator_le_div_N hN p W]⟩)
    (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦
      expectedPMFMCEstimator_le_channelMutualInfoNat hN p W⟩)

end Population

/-- Explicit genuine-carrier counterexample to finite-sample unbiasedness on `Bool` at $N = 2$ (for
any $M > 0$): under uniform input `PMF.uniformFintype Bool` and noiseless identity channel
`fun b ↦ PMF.pure b`, the true mutual information is $\log 2$, whereas the exact joint expectation
of $\hat{I}_{2, M}$ is $(\log 2) / 2 < \log 2$. -/
theorem erratum_intro_unbiased_counterexample {M : ℕ} (hM : 0 < M) :
    let p := PMF.uniformFintype Bool
    let W : DiscreteChannel Bool Bool := fun b ↦ PMF.pure b
    channelMutualInfoNat p W = Real.log 2 ∧ expectedPMFMCEstimator 2 p W = Real.log 2 / 2 ∧
      (∑ x : Fin 2 → Bool, ∑ z : Fin 2 → Fin M → Bool,
        (∏ k : Fin 2, (p (x k)).toReal) * (∏ a : Fin 2, ∏ b : Fin M, (W (x a) (z a b)).toReal) *
          pmfMCMutualInfoEstimator W x z) = Real.log 2 / 2 ∧
      expectedPMFMCEstimator 2 p W < channelMutualInfoNat p W := by
  dsimp only; let p := PMF.uniformFintype Bool
  let W : DiscreteChannel Bool Bool := fun b ↦ PMF.pure b
  have hp_val (b : Bool) : (p b).toReal = (2 : ℝ)⁻¹ := by simp [p, PMF.uniformFintype_apply]
  have hmi : channelMutualInfoNat p W = Real.log 2 := by
    rw [channelMutualInfoNat_idChannel, (pmfShannonEntropyReal_eq_log_card_iff p).mpr rfl,
      Fintype.card_bool, Nat.cast_ofNat]
  have hexp : expectedPMFMCEstimator 2 p W = Real.log 2 / 2 := by
    rw [expectedPMFMCEstimator_apply, ← (finTwoArrowEquiv Bool).symm.sum_comp,
      Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, finTwoArrowEquiv_symm_apply, Fin.sum_univ_two, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hp_val, W,
      PMF.pure_apply, empMarginal_apply]
    norm_num; simp_rw [one_div, Real.log_inv]; ring
  exact ⟨hmi, hexp,
    (sum_joint_pmfMCMutualInfoEstimator_eq_expectedPMFMCEstimator hM p W).trans hexp,
    by linarith [Real.log_pos one_lt_two]⟩

end Papers.arxiv_2512_21720
