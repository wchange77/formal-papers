module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongsheng Chen, Wei Guo, Qi Tang, Xinghui
   Zhong, "Reduced-Order Modeling of Hamiltonian Dynamics Based on Symplectic Neural Networks",
   arXiv:2508.11911, https://arxiv.org/abs/2508.11911, DOI: https://doi.org/10.1137/25m1791238.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11911.SymplecticAutoencoder

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Calculus.Gradient

/-!
# Unified Symplectic ROM Training Losses, Multi-Step Unrolling, and Noise Stability

Formalization of Section 4.3 (lines 1317–1427, `\label{eq:loss-rom}`–`\label{eq:loss-ham-new}`) of
Yongsheng Chen, Wei Guo, Qi Tang, and Xinghui Zhong, *Reduced-Order Modeling of Hamiltonian
Dynamics Based on Symplectic Neural Networks* (`arXiv:2508.11911`,
`ex_article.tex`) under standard Lean axioms, together with
global Lipschitz perturbation bounds for HénonNets, symplectic autoencoders, and multi-step losses
under additive input noise, plus a joint intended-domain non-vacuity witness.

## Main declarations

- **Unified one-step & multi-step losses**:
  `Papers.arxiv_2508_11911.autoregressiveState`,
  `Papers.arxiv_2508_11911.romOneStepLoss`,
  `Papers.arxiv_2508_11911.hamiltonianConservationLoss`,
  `Papers.arxiv_2508_11911.romTotalLoss`,
  `Papers.arxiv_2508_11911.romTotalLoss_eq_zero_iff`,
  `Papers.arxiv_2508_11911.autoregressiveState_succ_eq_of_leftInverse`,
  `Papers.arxiv_2508_11911.romMultiStepLoss`,
  `Papers.arxiv_2508_11911.hamiltonianMultiStepLoss`,
  `Papers.arxiv_2508_11911.romTotalMultiStepLoss`,
  `Papers.arxiv_2508_11911.romMultiStepLoss_one`,
  `Papers.arxiv_2508_11911.hamiltonianMultiStepLoss_one`,
  `Papers.arxiv_2508_11911.romMultiStepLoss_eq_zero_iff`,
  `Papers.arxiv_2508_11911.printedRomMultiStepLoss`,
  `Papers.arxiv_2508_11911.printedHamiltonianMultiStepLoss`,
  `Papers.arxiv_2508_11911.romMultiStepLoss_eq_printedRomMultiStepLoss_add`,
  `Papers.arxiv_2508_11911.not_printedRomMultiStepLoss_one_eq_romOneStepLoss`.
- **Lipschitz noise stability & intended-domain witness**:
  `Papers.arxiv_2508_11911.lipschitzWith_henonComp`,
  `Papers.arxiv_2508_11911.lipschitzWith_henonCompInv`,
  `Papers.arxiv_2508_11911.lipschitzWith_symplecticEncoder`,
  `Papers.arxiv_2508_11911.lipschitzWith_symplecticDecoder`,
  `Papers.arxiv_2508_11911.lipschitzWith_symplecticLatentFlow`,
  `Papers.arxiv_2508_11911.norm_autoregressiveState_sub_le`,
  `Papers.arxiv_2508_11911.norm_autoregressiveState_add_const_sub_le`,
  `Papers.arxiv_2508_11911.abs_romMultiStepLoss_sub_le`,
  `Papers.arxiv_2508_11911.nonlinearSymplecticROMWitness_joint_nonvacuity`.

## Source correspondence

- Section 4.3 (lines 1317–1427, `\label{eq:loss-rom}`–`\label{eq:loss-ham-new}`):
  `Papers.arxiv_2508_11911.romOneStepLoss`,
  `Papers.arxiv_2508_11911.hamiltonianConservationLoss`,
  `Papers.arxiv_2508_11911.romTotalLoss`,
  `Papers.arxiv_2508_11911.autoregressiveState`,
  `Papers.arxiv_2508_11911.romMultiStepLoss`,
  `Papers.arxiv_2508_11911.hamiltonianMultiStepLoss`,
  `Papers.arxiv_2508_11911.romTotalMultiStepLoss`,
  `Papers.arxiv_2508_11911.printedRomMultiStepLoss`,
  `Papers.arxiv_2508_11911.printedHamiltonianMultiStepLoss`,
  `Papers.arxiv_2508_11911.norm_autoregressiveState_add_const_sub_le`,
  `Papers.arxiv_2508_11911.abs_romMultiStepLoss_sub_le`.

## Formalization Notes

- **Multi-step summation index (lines 1386, 1398, 1426)**: Valid `M`-step windows satisfy
  `0 ≤ i ≤ T - M`; the printed upper bound `T - M - 1` omits `i = T - M`. Both printed
  (`Papers.arxiv_2508_11911.printedRomMultiStepLoss`,
  `Papers.arxiv_2508_11911.printedHamiltonianMultiStepLoss`,
  `Papers.arxiv_2508_11911.not_printedRomMultiStepLoss_one_eq_romOneStepLoss`) and
  complete-horizon losses (`Papers.arxiv_2508_11911.romMultiStepLoss`,
  `Papers.arxiv_2508_11911.hamiltonianMultiStepLoss`) are formalized.
- **Hamiltonian notation (lines 1354–1358)**: `\label{eq:loss-ham}` alternates `\tilde{H}` and `H`
  for the full-order Hamiltonian `H : ℝ^{2n} → ℝ`.
- **Unnormalized norms (lines 1345–1387)**: `\label{eq:loss-rom}`–`\label{eq:loss-ham-new}` sum
  unsquared Euclidean norms `‖·‖_2` without `1 / (T + 1)` or `1 / T` normalization factors.
-/

public section

namespace Papers.arxiv_2508_11911

open Dynamics Filter Function InnerProductSpace Matrix Metric Set
open scoped ContDiff Gradient NNReal RealInnerProductSpace Topology

/-! ### Unified training losses, autoregressive multi-step unrolling, and noise stability -/

section UnifiedTraining
/-- Recursive `M`-step autoregressive state `\hat{x}_{i+j}` starting from `x_i` at `j = 0`. -/
def autoregressiveState {ι κ : Type*} (f_enc : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (f_flow : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
    (f_dec : EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    {T : ℕ} (x : Fin (T + 1) → EuclideanSpace ℝ ι) (i : Fin (T + 1)) : ℕ → EuclideanSpace ℝ ι
  | 0 => x i
  | j + 1 => f_dec (f_flow (f_enc (autoregressiveState f_enc f_flow f_dec x i j)))

section LossDefinitions
variable {ι κ : Type*} (f_enc : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
  (f_dec : EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
  (f_flow : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
/-- One-step reduced-order modeling loss summing reconstruction and one-step prediction norms. -/
noncomputable def romOneStepLoss [Fintype ι] (T : ℕ) (x : Fin (T + 1) → EuclideanSpace ℝ ι) : ℝ :=
  (∑ i : Fin (T + 1), ‖x i - f_dec (f_enc (x i))‖) +
    ∑ i : Fin T, ‖f_dec (f_flow (f_enc (x i.castSucc))) - x i.succ‖
/-- One-step Hamiltonian conservation loss penalizing deviations from `H (x 0)`. -/
noncomputable def hamiltonianConservationLoss (H : EuclideanSpace ℝ ι → ℝ) (T : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ ι) : ℝ :=
  (∑ i : Fin (T + 1), ‖H (f_dec (f_enc (x i))) - H (x 0)‖) +
    ∑ i : Fin T, ‖H (f_dec (f_flow (f_enc (x i.castSucc)))) - H (x 0)‖
/-- Weighted total one-step loss `lam1 * romOneStepLoss + lam2 * hamiltonianConservationLoss`. -/
noncomputable def romTotalLoss [Fintype ι] (H : EuclideanSpace ℝ ι → ℝ) (lam1 lam2 : ℝ) (T : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ ι) : ℝ :=
  lam1 * romOneStepLoss f_enc f_dec f_flow T x +
    lam2 * hamiltonianConservationLoss f_enc f_dec f_flow H T x
/-- Complete-horizon `M`-step unrolled ROM loss over all valid windows `0 ≤ i ≤ T - M`. -/
noncomputable def romMultiStepLoss [Fintype ι] (T M : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ ι) : ℝ :=
  (∑ i : Fin (T + 1), ‖x i - f_dec (f_enc (x i))‖) + ∑ i : Fin (T + 1 - M), ∑ j : Fin M,
    ‖f_dec (f_flow (f_enc (autoregressiveState f_enc f_flow f_dec x ⟨i.val, by omega⟩ j.val))) -
      x ⟨i.val + j.val + 1, by omega⟩‖
/-- Complete-horizon `M`-step unrolled Hamiltonian conservation loss over `0 ≤ i ≤ T - M`. -/
noncomputable def hamiltonianMultiStepLoss (H : EuclideanSpace ℝ ι → ℝ) (T M : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ ι) : ℝ :=
  (∑ i : Fin (T + 1), ‖H (f_dec (f_enc (x i))) - H (x 0)‖) + ∑ i : Fin (T + 1 - M), ∑ j : Fin M,
    ‖H (f_dec (f_flow (f_enc
      (autoregressiveState f_enc f_flow f_dec x ⟨i.val, by omega⟩ j.val)))) - H (x 0)‖
/-- Weighted total `M`-step unrolled ROM and Hamiltonian conservation loss. -/
noncomputable def romTotalMultiStepLoss [Fintype ι] (H : EuclideanSpace ℝ ι → ℝ) (lam1 lam2 : ℝ)
    (T M : ℕ) (x : Fin (T + 1) → EuclideanSpace ℝ ι) : ℝ :=
  lam1 * romMultiStepLoss f_enc f_dec f_flow T M x +
    lam2 * hamiltonianMultiStepLoss f_enc f_dec f_flow H T M x
/-- Literally printed multi-step ROM loss with truncated upper index `T - M - 1` (`Fin (T - M)`). -/
noncomputable def printedRomMultiStepLoss [Fintype ι] (T M : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ ι) : ℝ :=
  (∑ i : Fin (T + 1), ‖x i - f_dec (f_enc (x i))‖) + ∑ i : Fin (T - M), ∑ j : Fin M,
    ‖f_dec (f_flow (f_enc (autoregressiveState f_enc f_flow f_dec x ⟨i.val, by omega⟩ j.val))) -
      x ⟨i.val + j.val + 1, by omega⟩‖
/-- Literally printed multi-step Hamiltonian conservation loss with upper index `T - M - 1`. -/
noncomputable def printedHamiltonianMultiStepLoss (H : EuclideanSpace ℝ ι → ℝ) (T M : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ ι) : ℝ :=
  (∑ i : Fin (T + 1), ‖H (f_dec (f_enc (x i))) - H (x 0)‖) + ∑ i : Fin (T - M), ∑ j : Fin M,
    ‖H (f_dec (f_flow (f_enc
      (autoregressiveState f_enc f_flow f_dec x ⟨i.val, by omega⟩ j.val)))) - H (x 0)‖
end LossDefinitions
section PrivateLossHelpers
variable {ι κ : Type*} {f_enc : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
  {f_flow : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
  {f_dec : EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
private lemma sum_norm_sub_eq_zero_iff {α E : Type*} [Fintype α] [NormedAddCommGroup E]
    (f g : α → E) : (∑ a : α, ‖f a - g a‖) = 0 ↔ ∀ a : α, f a = g a := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ norm_nonneg _)]
  exact ⟨fun h a ↦ sub_eq_zero.mp (norm_eq_zero.mp (h a (Finset.mem_univ a))),
    fun h a _ ↦ by rw [h a, sub_self, norm_zero]⟩
private lemma oneStep_apply {T : ℕ} {x : Fin (T + 1) → EuclideanSpace ℝ ι}
    (hpred : ∀ i : Fin T, f_dec (f_flow (f_enc (x i.castSucc))) = x i.succ) {a : ℕ} (ha : a < T) :
    f_dec (f_flow (f_enc (x ⟨a, by omega⟩))) = x ⟨a + 1, by omega⟩ := hpred ⟨a, ha⟩
private lemma autoregressiveState_eq_of_oneStep {T : ℕ} {x : Fin (T + 1) → EuclideanSpace ℝ ι}
    (hpred : ∀ i : Fin T, f_dec (f_flow (f_enc (x i.castSucc))) = x i.succ)
    {i₀ M : ℕ} (hi₀ : i₀ + M ≤ T) (r : ℕ) (hr : r ≤ M) :
    autoregressiveState f_enc f_flow f_dec x ⟨i₀, by omega⟩ r = x ⟨i₀ + r, by omega⟩ := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [autoregressiveState, ih (Nat.le_of_succ_le hr)]; exact oneStep_apply hpred (by omega)
private lemma nonneg_sum_add_sum_sum {α β E : Type*} [Fintype α] [Fintype β]
    [SeminormedAddCommGroup E] (f : α → E) (g : β → E) : 0 ≤ (∑ a, ‖f a‖) + ∑ b, ‖g b‖ :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
private lemma nonneg_double_sum {α β γ E : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [SeminormedAddCommGroup E] (f : α → E) (g : β → γ → E) :
    0 ≤ (∑ a, ‖f a‖) + ∑ b, ∑ c, ‖g b c‖ :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
end PrivateLossHelpers
section LossAndRolloutAPI
variable {ι κ : Type*} (f_enc : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
  (f_dec : EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
  (f_flow : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
theorem romOneStepLoss_def [Fintype ι] (T : ℕ) (x : Fin (T + 1) → EuclideanSpace ℝ ι) :
    romOneStepLoss f_enc f_dec f_flow T x = (∑ i : Fin (T + 1), ‖x i - f_dec (f_enc (x i))‖) +
      ∑ i : Fin T, ‖f_dec (f_flow (f_enc (x i.castSucc))) - x i.succ‖ := by rfl
theorem hamiltonianConservationLoss_def (H : EuclideanSpace ℝ ι → ℝ) (T : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ ι) : hamiltonianConservationLoss f_enc f_dec f_flow H T x =
      (∑ i : Fin (T + 1), ‖H (f_dec (f_enc (x i))) - H (x 0)‖) +
        ∑ i : Fin T, ‖H (f_dec (f_flow (f_enc (x i.castSucc)))) - H (x 0)‖ := by rfl
theorem romTotalLoss_def [Fintype ι] (H : EuclideanSpace ℝ ι → ℝ) (lam1 lam2 : ℝ) (T : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ ι) : romTotalLoss f_enc f_dec f_flow H lam1 lam2 T x =
      lam1 * romOneStepLoss f_enc f_dec f_flow T x +
        lam2 * hamiltonianConservationLoss f_enc f_dec f_flow H T x := by rfl
/-- `romOneStepLoss` is nonnegative for all snapshot sequences `x`. -/
theorem romOneStepLoss_nonneg [Fintype ι] (T : ℕ) (x : Fin (T + 1) → EuclideanSpace ℝ ι) :
    0 ≤ romOneStepLoss f_enc f_dec f_flow T x := nonneg_sum_add_sum_sum _ _
/-- `hamiltonianConservationLoss` is nonnegative for all Hamiltonians `H` and sequences `x`. -/
theorem hamiltonianConservationLoss_nonneg (H : EuclideanSpace ℝ ι → ℝ) (T : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ ι) :
    0 ≤ hamiltonianConservationLoss f_enc f_dec f_flow H T x := nonneg_sum_add_sum_sum _ _
/-- `romTotalLoss` is nonnegative for nonnegative weights `0 ≤ lam1`, `0 ≤ lam2`. -/
theorem romTotalLoss_nonneg [Fintype ι] (H : EuclideanSpace ℝ ι → ℝ) {lam1 lam2 : ℝ}
    (h1 : 0 ≤ lam1) (h2 : 0 ≤ lam2) (T : ℕ) (x : Fin (T + 1) → EuclideanSpace ℝ ι) :
    0 ≤ romTotalLoss f_enc f_dec f_flow H lam1 lam2 T x :=
  add_nonneg (mul_nonneg h1 (romOneStepLoss_nonneg _ _ _ T x))
    (mul_nonneg h2 (hamiltonianConservationLoss_nonneg _ _ _ H T x))
@[simp, grind =] theorem romOneStepLoss_eq_zero_iff [Fintype ι] {T : ℕ}
    {x : Fin (T + 1) → EuclideanSpace ℝ ι} : romOneStepLoss f_enc f_dec f_flow T x = 0 ↔
      (∀ i : Fin (T + 1), f_dec (f_enc (x i)) = x i) ∧
        (∀ i : Fin T, f_dec (f_flow (f_enc (x i.castSucc))) = x i.succ) := by
  rw [romOneStepLoss_def, add_eq_zero_iff_of_nonneg
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
    sum_norm_sub_eq_zero_iff, sum_norm_sub_eq_zero_iff]
  exact and_congr ⟨fun h i ↦ (h i).symm, fun h i ↦ (h i).symm⟩ Iff.rfl
@[simp, grind =] theorem hamiltonianConservationLoss_eq_zero_iff {H : EuclideanSpace ℝ ι → ℝ}
    {T : ℕ} {x : Fin (T + 1) → EuclideanSpace ℝ ι} :
    hamiltonianConservationLoss f_enc f_dec f_flow H T x = 0 ↔
      (∀ i : Fin (T + 1), H (f_dec (f_enc (x i))) = H (x 0)) ∧
        (∀ i : Fin T, H (f_dec (f_flow (f_enc (x i.castSucc)))) = H (x 0)) := by
  rw [hamiltonianConservationLoss_def, add_eq_zero_iff_of_nonneg
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
    sum_norm_sub_eq_zero_iff, sum_norm_sub_eq_zero_iff]
/-- Exact zero-loss optimality for positive weights `0 < lam1`, `0 < lam2`. -/
theorem romTotalLoss_eq_zero_iff [Fintype ι] {H : EuclideanSpace ℝ ι → ℝ}
    {lam1 lam2 : ℝ} (h1 : 0 < lam1) (h2 : 0 < lam2)
    {T : ℕ} {x : Fin (T + 1) → EuclideanSpace ℝ ι} :
    romTotalLoss f_enc f_dec f_flow H lam1 lam2 T x = 0 ↔
      (∀ i : Fin (T + 1), f_dec (f_enc (x i)) = x i) ∧
        (∀ i : Fin T, f_dec (f_flow (f_enc (x i.castSucc))) = x i.succ) ∧
        (∀ i : Fin (T + 1), H (f_dec (f_enc (x i))) = H (x 0)) ∧
        (∀ i : Fin T, H (f_dec (f_flow (f_enc (x i.castSucc)))) = H (x 0)) := by
  rw [romTotalLoss_def, add_eq_zero_iff_of_nonneg
    (mul_nonneg h1.le (romOneStepLoss_nonneg _ _ _ _ _))
    (mul_nonneg h2.le (hamiltonianConservationLoss_nonneg _ _ _ _ _ _)),
    mul_eq_zero, or_iff_right h1.ne', mul_eq_zero, or_iff_right h2.ne',
    romOneStepLoss_eq_zero_iff, hamiltonianConservationLoss_eq_zero_iff, and_assoc]
/-- If `romOneStepLoss = 0` and `H` is constant along `x`, then `romTotalLoss = 0`. -/
theorem romTotalLoss_eq_zero_of_exact_trajectory [Fintype ι] {H : EuclideanSpace ℝ ι → ℝ}
    (lam1 lam2 : ℝ) {T : ℕ} {x : Fin (T + 1) → EuclideanSpace ℝ ι}
    (hrom : romOneStepLoss f_enc f_dec f_flow T x = 0)
    (hH : ∀ i : Fin (T + 1), H (x i) = H (x 0)) :
    romTotalLoss f_enc f_dec f_flow H lam1 lam2 T x = 0 := by
  obtain ⟨hrec, hpred⟩ := (romOneStepLoss_eq_zero_iff f_enc f_dec f_flow).mp hrom
  have hham : hamiltonianConservationLoss f_enc f_dec f_flow H T x = 0 :=
    (hamiltonianConservationLoss_eq_zero_iff f_enc f_dec f_flow).mpr
      ⟨fun i ↦ by rw [hrec i, hH i], fun i ↦ by rw [hpred i, hH i.succ]⟩
  rw [romTotalLoss_def, hrom, hham, mul_zero, mul_zero, add_zero]
@[simp, grind =] theorem autoregressiveState_zero {T : ℕ} (x : Fin (T + 1) → EuclideanSpace ℝ ι)
    (i : Fin (T + 1)) : autoregressiveState f_enc f_flow f_dec x i 0 = x i := by rfl
@[simp, grind =] theorem autoregressiveState_succ {T : ℕ} (x : Fin (T + 1) → EuclideanSpace ℝ ι)
    (i : Fin (T + 1)) (j : ℕ) : autoregressiveState f_enc f_flow f_dec x i (j + 1) =
      f_dec (f_flow (f_enc (autoregressiveState f_enc f_flow f_dec x i j))) := by rfl
theorem autoregressiveState_eq_iterate {T : ℕ} (x : Fin (T + 1) → EuclideanSpace ℝ ι)
    (i : Fin (T + 1)) (j : ℕ) :
    autoregressiveState f_enc f_flow f_dec x i j = (f_dec ∘ f_flow ∘ f_enc)^[j] (x i) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [autoregressiveState_succ, ih, Function.iterate_succ_apply']; rfl
theorem romMultiStepLoss_def [Fintype ι] (T M : ℕ) (x : Fin (T + 1) → EuclideanSpace ℝ ι) :
    romMultiStepLoss f_enc f_dec f_flow T M x = (∑ i : Fin (T + 1), ‖x i - f_dec (f_enc (x i))‖) +
      ∑ i : Fin (T + 1 - M), ∑ j : Fin M, ‖f_dec (f_flow (f_enc (autoregressiveState f_enc f_flow
        f_dec x ⟨i.val, by omega⟩ j.val))) - x ⟨i.val + j.val + 1, by omega⟩‖ := by rfl
theorem hamiltonianMultiStepLoss_def (H : EuclideanSpace ℝ ι → ℝ) (T M : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ ι) : hamiltonianMultiStepLoss f_enc f_dec f_flow H T M x =
      (∑ i : Fin (T + 1), ‖H (f_dec (f_enc (x i))) - H (x 0)‖) + ∑ i : Fin (T + 1 - M),
        ∑ j : Fin M, ‖H (f_dec (f_flow (f_enc (autoregressiveState f_enc f_flow f_dec x
          ⟨i.val, by omega⟩ j.val)))) - H (x 0)‖ := by rfl
theorem romTotalMultiStepLoss_def [Fintype ι] (H : EuclideanSpace ℝ ι → ℝ) (lam1 lam2 : ℝ)
    (T M : ℕ) (x : Fin (T + 1) → EuclideanSpace ℝ ι) :
    romTotalMultiStepLoss f_enc f_dec f_flow H lam1 lam2 T M x =
      lam1 * romMultiStepLoss f_enc f_dec f_flow T M x +
        lam2 * hamiltonianMultiStepLoss f_enc f_dec f_flow H T M x := by rfl
theorem printedRomMultiStepLoss_def [Fintype ι] (T M : ℕ) (x : Fin (T + 1) → EuclideanSpace ℝ ι) :
    printedRomMultiStepLoss f_enc f_dec f_flow T M x =
      (∑ i : Fin (T + 1), ‖x i - f_dec (f_enc (x i))‖) + ∑ i : Fin (T - M), ∑ j : Fin M,
        ‖f_dec (f_flow (f_enc (autoregressiveState f_enc f_flow f_dec x ⟨i.val, by omega⟩ j.val))) -
          x ⟨i.val + j.val + 1, by omega⟩‖ := by rfl
theorem printedHamiltonianMultiStepLoss_def (H : EuclideanSpace ℝ ι → ℝ) (T M : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ ι) :
    printedHamiltonianMultiStepLoss f_enc f_dec f_flow H T M x =
      (∑ i : Fin (T + 1), ‖H (f_dec (f_enc (x i))) - H (x 0)‖) + ∑ i : Fin (T - M), ∑ j : Fin M,
        ‖H (f_dec (f_flow (f_enc (autoregressiveState f_enc f_flow f_dec x ⟨i.val, by omega⟩
          j.val)))) - H (x 0)‖ := by rfl
/-- `romMultiStepLoss` is nonnegative for all horizons `T, M` and sequences `x`. -/
theorem romMultiStepLoss_nonneg [Fintype ι] (T M : ℕ) (x : Fin (T + 1) → EuclideanSpace ℝ ι) :
    0 ≤ romMultiStepLoss f_enc f_dec f_flow T M x := nonneg_double_sum _ _
/-- `hamiltonianMultiStepLoss` is nonnegative for all Hamiltonians `H` and sequences `x`. -/
theorem hamiltonianMultiStepLoss_nonneg (H : EuclideanSpace ℝ ι → ℝ) (T M : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ ι) :
    0 ≤ hamiltonianMultiStepLoss f_enc f_dec f_flow H T M x := nonneg_double_sum _ _
/-- `romTotalMultiStepLoss` is nonnegative for nonnegative weights `0 ≤ lam1`, `0 ≤ lam2`. -/
theorem romTotalMultiStepLoss_nonneg [Fintype ι] (H : EuclideanSpace ℝ ι → ℝ) {lam1 lam2 : ℝ}
    (h1 : 0 ≤ lam1) (h2 : 0 ≤ lam2) (T M : ℕ) (x : Fin (T + 1) → EuclideanSpace ℝ ι) :
    0 ≤ romTotalMultiStepLoss f_enc f_dec f_flow H lam1 lam2 T M x :=
  add_nonneg (mul_nonneg h1 (romMultiStepLoss_nonneg _ _ _ T M x))
    (mul_nonneg h2 (hamiltonianMultiStepLoss_nonneg _ _ _ H T M x))
theorem printedRomMultiStepLoss_nonneg [Fintype ι] (T M : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ ι) :
    0 ≤ printedRomMultiStepLoss f_enc f_dec f_flow T M x := nonneg_double_sum _ _
theorem printedHamiltonianMultiStepLoss_nonneg (H : EuclideanSpace ℝ ι → ℝ) (T M : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ ι) :
    0 ≤ printedHamiltonianMultiStepLoss f_enc f_dec f_flow H T M x := nonneg_double_sum _ _
@[simp] theorem romMultiStepLoss_one [Fintype ι] (T : ℕ) (x : Fin (T + 1) → EuclideanSpace ℝ ι) :
    romMultiStepLoss f_enc f_dec f_flow T 1 x = romOneStepLoss f_enc f_dec f_flow T x := by
  rw [romMultiStepLoss_def, romOneStepLoss_def]; congr 1
  simp only [Fin.sum_univ_one, Fin.val_zero, add_zero]; exact Finset.sum_congr rfl fun i _ ↦ rfl
@[simp] theorem hamiltonianMultiStepLoss_one (H : EuclideanSpace ℝ ι → ℝ) (T : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ ι) : hamiltonianMultiStepLoss f_enc f_dec f_flow H T 1 x =
      hamiltonianConservationLoss f_enc f_dec f_flow H T x := by
  rw [hamiltonianMultiStepLoss_def, hamiltonianConservationLoss_def]; congr 1
  simp only [Fin.sum_univ_one, Fin.val_zero]; exact Finset.sum_congr rfl fun i _ ↦ rfl
@[simp] theorem romTotalMultiStepLoss_one [Fintype ι] (H : EuclideanSpace ℝ ι → ℝ)
    (lam1 lam2 : ℝ) (T : ℕ) (x : Fin (T + 1) → EuclideanSpace ℝ ι) :
    romTotalMultiStepLoss f_enc f_dec f_flow H lam1 lam2 T 1 x =
      romTotalLoss f_enc f_dec f_flow H lam1 lam2 T x := by
  rw [romTotalMultiStepLoss_def, romMultiStepLoss_one, hamiltonianMultiStepLoss_one]
  exact (romTotalLoss_def f_enc f_dec f_flow H lam1 lam2 T x).symm
end LossAndRolloutAPI
private lemma double_sum_norm_sub_eq_zero_iff {α β γ E : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [NormedAddCommGroup E] (f₁ g₁ : α → E) (f₂ g₂ : β → γ → E) :
    (∑ a, ‖f₁ a - g₁ a‖) + (∑ b, ∑ c, ‖f₂ b c - g₂ b c‖) = 0 ↔
      (∀ a, f₁ a = g₁ a) ∧ (∀ b c, f₂ b c = g₂ b c) := by
  rw [add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
    sum_norm_sub_eq_zero_iff]
  simp only [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ norm_nonneg _),
    Finset.mem_univ, true_implies, norm_eq_zero, sub_eq_zero]
section ImplicitRolloutAPI
variable {ι κ : Type*} {f_enc : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
  {f_dec : EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
  {f_flow : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
/-- **Latent-space conjugacy for positive autoregressive steps**. -/
theorem autoregressiveState_succ_eq_of_leftInverse (hinv : ∀ y, f_enc (f_dec y) = y)
    {T : ℕ} (x : Fin (T + 1) → EuclideanSpace ℝ ι) (i : Fin (T + 1)) (j : ℕ) :
    autoregressiveState f_enc f_flow f_dec x i (j + 1) =
      f_dec (latentFlowRollout f_flow (j + 1) (f_enc (x i))) := by
  rw [autoregressiveState_eq_iterate]; exact fullRollout_succ_eq_decoder_latentRollout hinv j (x i)
theorem autoregressiveState_eq_of_leftInverse_of_mem_range (hinv : ∀ y, f_enc (f_dec y) = y)
    {T : ℕ} (x : Fin (T + 1) → EuclideanSpace ℝ ι) (i : Fin (T + 1))
    {y₀ : EuclideanSpace ℝ κ} (hy₀ : x i = f_dec y₀) (j : ℕ) :
    autoregressiveState f_enc f_flow f_dec x i j = f_dec (latentFlowRollout f_flow j y₀) := by
  rw [autoregressiveState_eq_iterate, hy₀]
  exact fullRollout_decoder_eq_decoder_latentRollout hinv j y₀
theorem autoregressiveState_symplecticEncoder_symplecticDecoder_succ {k n : ℕ} (hkn : k ≤ n)
    {G_full : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hG : G_full ∈ Matrix.symplecticGroup (Fin n) ℝ)
    (layers : List ((EuclideanSpace ℝ (Fin n) → ℝ) × EuclideanSpace ℝ (Fin n)))
    (f_flow : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin k ⊕ Fin k))
    {T : ℕ} (x : Fin (T + 1) → EuclideanSpace ℝ (Fin n ⊕ Fin n)) (i : Fin (T + 1)) (j : ℕ) :
    autoregressiveState (symplecticEncoder hkn G_full layers) f_flow
        (symplecticDecoder hkn G_full layers) x i (j + 1) =
      symplecticDecoder hkn G_full layers
        (latentFlowRollout f_flow (j + 1) (symplecticEncoder hkn G_full layers (x i))) :=
  autoregressiveState_succ_eq_of_leftInverse (symplecticEncoder_symplecticDecoder hG) x i j
/-- Exact zero-loss equivalence for `romMultiStepLoss` for `1 ≤ M ≤ T`. -/
theorem romMultiStepLoss_eq_zero_iff [Fintype ι] {T M : ℕ} (hM : 1 ≤ M) (hMT : M ≤ T)
    {x : Fin (T + 1) → EuclideanSpace ℝ ι} : romMultiStepLoss f_enc f_dec f_flow T M x = 0 ↔
      (∀ i : Fin (T + 1), f_dec (f_enc (x i)) = x i) ∧
        (∀ i : Fin T, f_dec (f_flow (f_enc (x i.castSucc))) = x i.succ) := by
  rw [romMultiStepLoss_def, double_sum_norm_sub_eq_zero_iff]; constructor
  · rintro ⟨hrec, hwin⟩; refine ⟨fun i ↦ (hrec i).symm, fun i ↦ ?_⟩
    by_cases hi : i.val ≤ T - M
    · exact hwin ⟨i.val, by omega⟩ ⟨0, hM⟩
    · have hstep : ∀ (k : ℕ) (hk : k ≤ M), autoregressiveState f_enc f_flow f_dec x
          ⟨T - M, by omega⟩ k = x ⟨T - M + k, by omega⟩ := fun k hk ↦ by
        induction k with
        | zero => rfl
        | succ k ih =>
          have hw := hwin ⟨T - M, by omega⟩ ⟨k, hk⟩; dsimp only at hw
          rw [autoregressiveState_succ]; simpa [Nat.add_assoc] using hw
      set k : ℕ := i.val - (T - M); have hk : k < M := by omega
      have h1 : (⟨T - M + k, by omega⟩ : Fin (T + 1)) = i.castSucc := by
        ext; simp [k, Fin.val_castSucc]; omega
      have h2 : (⟨T - M + k + 1, by omega⟩ : Fin (T + 1)) = i.succ := by ext; simp [k]; omega
      have hwk := hwin ⟨T - M, by omega⟩ ⟨k, hk⟩; dsimp only at hwk
      rw [hstep k hk.le, h1, h2] at hwk; exact hwk
  · rintro ⟨hrec, hpred⟩; refine ⟨fun i ↦ (hrec i).symm, fun i j ↦ ?_⟩
    have hi := i.isLt
    rw [autoregressiveState_eq_of_oneStep hpred (by omega) j.val j.isLt.le]
    exact oneStep_apply hpred (by omega)
theorem hamiltonianMultiStepLoss_eq_zero_iff {H : EuclideanSpace ℝ ι → ℝ} {T M : ℕ}
    {x : Fin (T + 1) → EuclideanSpace ℝ ι} :
    hamiltonianMultiStepLoss f_enc f_dec f_flow H T M x = 0 ↔
      (∀ i : Fin (T + 1), H (f_dec (f_enc (x i))) = H (x 0)) ∧
        (∀ (i : Fin (T + 1 - M)) (j : Fin M), H (f_dec (f_flow (f_enc
          (autoregressiveState f_enc f_flow f_dec x ⟨i.val, by omega⟩ j.val)))) = H (x 0)) := by
  rw [hamiltonianMultiStepLoss_def, double_sum_norm_sub_eq_zero_iff]
/-- If `romOneStepLoss = 0` and `H` is conserved along `x`, then `romTotalMultiStepLoss = 0`. -/
theorem romTotalMultiStepLoss_eq_zero_of_exact_trajectory [Fintype ι]
    {H : EuclideanSpace ℝ ι → ℝ} (lam1 lam2 : ℝ) {T : ℕ} (M : ℕ)
    {x : Fin (T + 1) → EuclideanSpace ℝ ι} (hrom1 : romOneStepLoss f_enc f_dec f_flow T x = 0)
    (hH : ∀ i : Fin (T + 1), H (x i) = H (x 0)) :
    romTotalMultiStepLoss f_enc f_dec f_flow H lam1 lam2 T M x = 0 := by
  obtain ⟨hrec, hpred⟩ := (romOneStepLoss_eq_zero_iff f_enc f_dec f_flow).mp hrom1
  have hstep : ∀ (i : Fin (T + 1 - M)) (j : Fin M),
      f_dec (f_flow (f_enc (autoregressiveState f_enc f_flow f_dec x ⟨i.val, by omega⟩ j.val))) =
        x ⟨i.val + j.val + 1, by omega⟩ := fun i j ↦ by
    have hi := i.isLt; rw [autoregressiveState_eq_of_oneStep hpred (by omega) j.val j.isLt.le]
    exact oneStep_apply hpred (by omega)
  have hromM : romMultiStepLoss f_enc f_dec f_flow T M x = 0 := by
    rw [romMultiStepLoss_def, double_sum_norm_sub_eq_zero_iff]
    exact ⟨fun i ↦ (hrec i).symm, hstep⟩
  have hhamM : hamiltonianMultiStepLoss f_enc f_dec f_flow H T M x = 0 :=
    hamiltonianMultiStepLoss_eq_zero_iff.mpr
      ⟨fun i ↦ by rw [hrec i, hH i], fun i j ↦ by rw [hstep i j, hH ⟨i.val + j.val + 1, by omega⟩]⟩
  rw [romTotalMultiStepLoss_def, hromM, hhamM, mul_zero, mul_zero, add_zero]
/-- Exact zero-loss optimality of `romTotalMultiStepLoss` for `0 < lam1`, `0 < lam2`, and
`1 ≤ M ≤ T`. -/
theorem romTotalMultiStepLoss_eq_zero_iff [Fintype ι] {H : EuclideanSpace ℝ ι → ℝ}
    {lam1 lam2 : ℝ} (h1 : 0 < lam1) (h2 : 0 < lam2) {T M : ℕ} (hM : 1 ≤ M) (hMT : M ≤ T)
    {x : Fin (T + 1) → EuclideanSpace ℝ ι} :
    romTotalMultiStepLoss f_enc f_dec f_flow H lam1 lam2 T M x = 0 ↔
      (∀ i : Fin (T + 1), f_dec (f_enc (x i)) = x i) ∧
        (∀ i : Fin T, f_dec (f_flow (f_enc (x i.castSucc))) = x i.succ) ∧
        (∀ i : Fin (T + 1), H (f_dec (f_enc (x i))) = H (x 0)) ∧
        (∀ (i : Fin (T + 1 - M)) (j : Fin M), H (f_dec (f_flow (f_enc
          (autoregressiveState f_enc f_flow f_dec x ⟨i.val, by omega⟩ j.val)))) = H (x 0)) := by
  rw [romTotalMultiStepLoss_def, add_eq_zero_iff_of_nonneg
    (mul_nonneg h1.le (romMultiStepLoss_nonneg _ _ _ _ _ _))
    (mul_nonneg h2.le (hamiltonianMultiStepLoss_nonneg _ _ _ _ _ _ _)),
    mul_eq_zero, or_iff_right h1.ne', mul_eq_zero, or_iff_right h2.ne',
    romMultiStepLoss_eq_zero_iff hM hMT, hamiltonianMultiStepLoss_eq_zero_iff, and_assoc]
/-- Exact relation between `romMultiStepLoss` and `printedRomMultiStepLoss` when `M ≤ T`. -/
theorem romMultiStepLoss_eq_printedRomMultiStepLoss_add [Fintype ι]
    {T M : ℕ} (hMT : M ≤ T) (x : Fin (T + 1) → EuclideanSpace ℝ ι) :
    romMultiStepLoss f_enc f_dec f_flow T M x =
      printedRomMultiStepLoss f_enc f_dec f_flow T M x +
        ∑ j : Fin M, ‖f_dec (f_flow (f_enc
          (autoregressiveState f_enc f_flow f_dec x ⟨T - M, by omega⟩ j.val))) -
          x ⟨T - M + j.val + 1, by omega⟩‖ := by
  rw [romMultiStepLoss_def, printedRomMultiStepLoss_def]
  set F : ℕ → ℝ := fun k ↦ if hk : k < T + 1 - M then ∑ j : Fin M, ‖f_dec (f_flow (f_enc
    (autoregressiveState f_enc f_flow f_dec x ⟨k, by omega⟩ j.val))) -
    x ⟨k + j.val + 1, by omega⟩‖ else 0
  have h1 : ∑ i : Fin (T + 1 - M), ∑ j : Fin M, ‖f_dec (f_flow (f_enc (autoregressiveState
      f_enc f_flow f_dec x ⟨i.val, by omega⟩ j.val))) - x ⟨i.val + j.val + 1, by omega⟩‖ =
      ∑ k ∈ Finset.range (T + 1 - M), F k := by
    rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun i _ ↦ by simp [F, i.isLt]
  have h2 : ∑ i : Fin (T - M), ∑ j : Fin M, ‖f_dec (f_flow (f_enc (autoregressiveState
      f_enc f_flow f_dec x ⟨i.val, by omega⟩ j.val))) - x ⟨i.val + j.val + 1, by omega⟩‖ =
      ∑ k ∈ Finset.range (T - M), F k := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [F, show i.val < T + 1 - M by omega]
  rw [h1, h2, show T + 1 - M = (T - M) + 1 by omega, Finset.sum_range_succ, add_assoc]
  simp [F, show T - M < T + 1 - M by omega]
/-- Explicit counterexample showing `printedRomMultiStepLoss` with upper index `T - M - 1` fails to
reduce to `romOneStepLoss` at `T = 1, M = 1`. -/
theorem not_printedRomMultiStepLoss_one_eq_romOneStepLoss :
    let x : Fin 2 → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := ![0, EuclideanSpace.single (Sum.inl 0) 1]
    printedRomMultiStepLoss id id id 1 1 x ≠ romOneStepLoss id id id 1 x := by
  intro x h
  have hpr : printedRomMultiStepLoss id id id 1 1 x = 0 := by simp [printedRomMultiStepLoss_def]
  have h1 : romOneStepLoss id id id 1 x = 1 := by
    simp [romOneStepLoss_def, x, EuclideanSpace.single]
  linarith
end ImplicitRolloutAPI

/-! #### Lipschitz bounds for HénonNets, autoencoder, and noise perturbation stability -/

section LipschitzNoiseStability
private lemma norm_phasePair_swap {n : ℕ} (w : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ‖phasePair (phaseP w) (phaseQ w)‖ = ‖w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_phasePair,
    norm_sq_eq_phaseQ_add_phaseP, add_comm]
section HenonLipschitz
variable {n : ℕ} {K : ℝ≥0}
/-- A single Hénon step with `K`-Lipschitz potential gradient is `(1 + K)`-Lipschitz. -/
theorem lipschitzWith_henonStep {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : LipschitzWith K (gradient V)) (η : EuclideanSpace ℝ (Fin n)) :
    LipschitzWith (1 + K) (henonStep V η) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, henonStep_def, henonStep_def, phasePair_sub]
  set w := z₁ - z₂
  rw [show phasePair (phaseP z₁ + η - (phaseP z₂ + η))
      (phaseQ z₁ + gradient V (phaseP z₁) - (phaseQ z₂ + gradient V (phaseP z₂))) =
      phasePair (phaseP w) (phaseQ w) +
        phasePair 0 (gradient V (phaseP z₁) - gradient V (phaseP z₂)) by
    simp [w, phasePair_add, map_sub]; abel_nf]
  have hg := ((hV.norm_sub_le (phaseP z₁) (phaseP z₂)).trans_eq (by rw [← map_sub])).trans
    (mul_le_mul_of_nonneg_left (norm_phaseP_le w) K.coe_nonneg)
  have h1 : ‖phasePair (phaseP w) (phaseQ w) +
      phasePair 0 (gradient V (phaseP z₁) - gradient V (phaseP z₂))‖ ≤
      ‖w‖ + ‖gradient V (phaseP z₁) - gradient V (phaseP z₂)‖ :=
    (norm_add_le _ _).trans_eq (by rw [norm_phasePair_swap w, norm_phasePair_zero_left])
  push_cast; linarith
/-- The inverse Hénon step with `K`-Lipschitz potential gradient is `(1 + K)`-Lipschitz. -/
theorem lipschitzWith_henonStepInv {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : LipschitzWith K (gradient V)) (η : EuclideanSpace ℝ (Fin n)) :
    LipschitzWith (1 + K) (henonStepInv V η) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, henonStepInv_def, henonStepInv_def, phasePair_sub]
  set w := z₁ - z₂
  rw [show phasePair (phaseP z₁ - gradient V (phaseQ z₁ - η) -
        (phaseP z₂ - gradient V (phaseQ z₂ - η))) (phaseQ z₁ - η - (phaseQ z₂ - η)) =
      phasePair (phaseP w) (phaseQ w) -
        phasePair (gradient V (phaseQ z₁ - η) - gradient V (phaseQ z₂ - η)) 0 by
    simp [w, phasePair_sub, map_sub]; abel_nf]
  have hgrad : ‖gradient V (phaseQ z₁ - η) - gradient V (phaseQ z₂ - η)‖ ≤ (K : ℝ) * ‖w‖ := by
    have hlip := hV.norm_sub_le (phaseQ z₁ - η) (phaseQ z₂ - η)
    rw [show (phaseQ z₁ - η) - (phaseQ z₂ - η) = phaseQ w by rw [map_sub]; abel] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left (norm_phaseQ_le w) K.coe_nonneg)
  have h1 : ‖phasePair (phaseP w) (phaseQ w) -
      phasePair (gradient V (phaseQ z₁ - η) - gradient V (phaseQ z₂ - η)) 0‖ ≤
      ‖w‖ + ‖gradient V (phaseQ z₁ - η) - gradient V (phaseQ z₂ - η)‖ :=
    (norm_sub_le _ _).trans_eq (by rw [norm_phasePair_swap w, norm_phasePair_zero_right])
  push_cast; linarith
/-- A four-fold Hénon layer with `K`-Lipschitz potential gradient is `(1 + K) ^ 4`-Lipschitz. -/
theorem lipschitzWith_henonLayer {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : LipschitzWith K (gradient V)) (η : EuclideanSpace ℝ (Fin n)) :
    LipschitzWith ((1 + K) ^ 4) (henonLayer V η) := by
  rw [henonLayer_def]; exact (lipschitzWith_henonStep hV η).iterate 4
/-- The inverse Hénon layer with `K`-Lipschitz potential gradient is `(1 + K) ^ 4`-Lipschitz. -/
theorem lipschitzWith_henonLayerInv {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : LipschitzWith K (gradient V)) (η : EuclideanSpace ℝ (Fin n)) :
    LipschitzWith ((1 + K) ^ 4) (henonLayerInv V η) := by
  rw [henonLayerInv_def]; exact (lipschitzWith_henonStepInv hV η).iterate 4
/-- A HénonNet `henonComp layers` with uniformly `K`-Lipschitz potential gradients is
`((1 + K) ^ 4) ^ layers.length`-Lipschitz globally. -/
theorem lipschitzWith_henonComp
    {layers : List ((EuclideanSpace ℝ (Fin n) → ℝ) × EuclideanSpace ℝ (Fin n))}
    (hlayers : ∀ p ∈ layers, LipschitzWith K (gradient p.1)) :
    LipschitzWith (((1 + K) ^ 4) ^ layers.length) (henonComp layers) := by
  induction layers with
  | nil => simpa using (LipschitzWith.id :
      LipschitzWith 1 (id : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)))
  | cons p rest ih =>
    rcases p with ⟨V, η⟩; rw [henonComp_cons, List.length_cons, pow_succ]
    exact (ih fun q hq ↦ hlayers q (List.mem_cons_of_mem _ hq)).comp
      (lipschitzWith_henonLayer (hlayers (V, η) List.mem_cons_self) η)
/-- The inverse HénonNet `henonCompInv layers` with uniformly `K`-Lipschitz potential gradients is
`((1 + K) ^ 4) ^ layers.length`-Lipschitz globally. -/
theorem lipschitzWith_henonCompInv
    {layers : List ((EuclideanSpace ℝ (Fin n) → ℝ) × EuclideanSpace ℝ (Fin n))}
    (hlayers : ∀ p ∈ layers, LipschitzWith K (gradient p.1)) :
    LipschitzWith (((1 + K) ^ 4) ^ layers.length) (henonCompInv layers) := by
  induction layers with
  | nil => simpa using (LipschitzWith.id :
      LipschitzWith 1 (id : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)))
  | cons p rest ih =>
    rcases p with ⟨V, η⟩; rw [henonCompInv_cons, List.length_cons, pow_succ']
    exact (lipschitzWith_henonLayerInv (hlayers (V, η) List.mem_cons_self) η).comp
      (ih fun q hq ↦ hlayers q (List.mem_cons_of_mem _ hq))
end HenonLipschitz
/-- Global Lipschitz bound for `symplecticEncoder`. -/
theorem lipschitzWith_symplecticEncoder {k n : ℕ} (hkn : k ≤ n)
    {G_full : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} {K_G K : ℝ≥0}
    (hG_lip : LipschitzWith K_G (fun z ↦ Matrix.toEuclideanLin G_full z))
    {layers : List ((EuclideanSpace ℝ (Fin n) → ℝ) × EuclideanSpace ℝ (Fin n))}
    (hlayers : ∀ p ∈ layers, LipschitzWith K (gradient p.1)) :
    LipschitzWith (K_G * ((1 + K) ^ 4) ^ layers.length) (symplecticEncoder hkn G_full layers) := by
  rw [show symplecticEncoder hkn G_full layers = phaseTruncation k n hkn ∘
      (fun z ↦ Matrix.toEuclideanLin G_full z) ∘ henonComp layers from
    funext fun x ↦ by rw [symplecticEncoder_def]; rfl]
  simpa only [one_mul] using
    (lipschitzWith_phaseTruncation hkn).comp (hG_lip.comp (lipschitzWith_henonComp hlayers))
/-- Global Lipschitz bound for `symplecticDecoder`. -/
theorem lipschitzWith_symplecticDecoder {k n : ℕ} (hkn : k ≤ n)
    {G_full : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} {K_Ginv K : ℝ≥0}
    (hGinv_lip : LipschitzWith K_Ginv (fun z ↦ Matrix.toEuclideanLin G_full⁻¹ z))
    {layers : List ((EuclideanSpace ℝ (Fin n) → ℝ) × EuclideanSpace ℝ (Fin n))}
    (hlayers : ∀ p ∈ layers, LipschitzWith K (gradient p.1)) :
    LipschitzWith (((1 + K) ^ 4) ^ layers.length * K_Ginv)
      (symplecticDecoder hkn G_full layers) := by
  rw [show symplecticDecoder hkn G_full layers = henonCompInv layers ∘
      (fun z ↦ Matrix.toEuclideanLin G_full⁻¹ z) ∘
      (fun y ↦ Matrix.toEuclideanLin (Matrix.symplecticStiefelInclusion hkn) y) from
    funext fun y ↦ by rw [symplecticDecoder_def]; rfl]
  simpa only [mul_one] using (lipschitzWith_henonCompInv hlayers).comp
    (hGinv_lip.comp (lipschitzWith_toEuclideanLin_symplecticStiefelInclusion hkn))
/-- Global Lipschitz bound for `symplecticLatentFlow`. -/
theorem lipschitzWith_symplecticLatentFlow {k : ℕ} {K : ℝ≥0}
    {flowLayers : List ((EuclideanSpace ℝ (Fin k) → ℝ) × EuclideanSpace ℝ (Fin k))}
    (hflow : ∀ p ∈ flowLayers, LipschitzWith K (gradient p.1)) :
    LipschitzWith (((1 + K) ^ 4) ^ flowLayers.length) (symplecticLatentFlow flowLayers) := by
  rw [symplecticLatentFlow_def]; exact lipschitzWith_henonComp hflow
section NoiseBounds
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {f_enc : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
  {f_dec : EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
  {f_flow : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ} {K_enc K_flow K_dec : ℝ≥0}
/-- **Quantitative autoregressive perturbation bound**: perturbing `x i` to `xTilde i` propagates
over `j` steps by `(K_dec * K_flow * K_enc) ^ j * ‖xTilde i - x i‖`. -/
theorem norm_autoregressiveState_sub_le (henc : LipschitzWith K_enc f_enc)
    (hflow : LipschitzWith K_flow f_flow) (hdec : LipschitzWith K_dec f_dec)
    {T : ℕ} (xTilde x : Fin (T + 1) → EuclideanSpace ℝ ι) (i : Fin (T + 1)) (j : ℕ) :
    ‖autoregressiveState f_enc f_flow f_dec xTilde i j -
        autoregressiveState f_enc f_flow f_dec x i j‖ ≤
      ((K_dec : ℝ) * K_flow * K_enc) ^ j * ‖xTilde i - x i‖ := by
  have hstep : LipschitzWith (K_dec * K_flow * K_enc) (f_dec ∘ f_flow ∘ f_enc) := by
    rw [mul_assoc]; exact hdec.comp (hflow.comp henc)
  have hiter := (hstep.iterate j).norm_sub_le (xTilde i) (x i)
  rw [autoregressiveState_eq_iterate, autoregressiveState_eq_iterate]
  simpa [NNReal.coe_pow, NNReal.coe_mul, mul_assoc] using hiter
/-- **Input noise-injection stability bound**: under additive input noise `x m + ε`, the `j`-step
autoregressive rollout deviates by at most `(K_dec * K_flow * K_enc) ^ j * ‖ε‖`. -/
theorem norm_autoregressiveState_add_const_sub_le (henc : LipschitzWith K_enc f_enc)
    (hflow : LipschitzWith K_flow f_flow) (hdec : LipschitzWith K_dec f_dec)
    {T : ℕ} (x : Fin (T + 1) → EuclideanSpace ℝ ι) (ε : EuclideanSpace ℝ ι)
    (i : Fin (T + 1)) (j : ℕ) :
    ‖autoregressiveState f_enc f_flow f_dec (fun m ↦ x m + ε) i j -
        autoregressiveState f_enc f_flow f_dec x i j‖ ≤
      ((K_dec : ℝ) * K_flow * K_enc) ^ j * ‖ε‖ := by
  simpa using norm_autoregressiveState_sub_le henc hflow hdec (fun m ↦ x m + ε) x i j
private lemma abs_sum_fin_sub_le {m : ℕ} (f g : Fin m → ℝ) (c : ℝ)
    (h : ∀ i, |f i - g i| ≤ c) : |∑ i, f i - ∑ i, g i| ≤ (m : ℝ) * c := by
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ h i).trans_eq (by simp [nsmul_eq_mul]))
private lemma abs_norm_sub_sub_norm_sub_le {E : Type*} [SeminormedAddCommGroup E]
    (a b c d : E) : |‖a - b‖ - ‖c - d‖| ≤ ‖a - c‖ + ‖b - d‖ :=
  (abs_norm_sub_norm_le _ _).trans
    (by rw [show (a - b) - (c - d) = (a - c) - (b - d) by abel]; exact norm_sub_le _ _)
/-- **Multi-step ROM loss perturbation bound under input noise injection**. -/
theorem abs_romMultiStepLoss_sub_le (henc : LipschitzWith K_enc f_enc)
    (hflow : LipschitzWith K_flow f_flow) (hdec : LipschitzWith K_dec f_dec)
    (T M : ℕ) (x : Fin (T + 1) → EuclideanSpace ℝ ι) (ε : EuclideanSpace ℝ ι) :
    |romMultiStepLoss f_enc f_dec f_flow T M (fun m ↦ x m + ε) -
        romMultiStepLoss f_enc f_dec f_flow T M x| ≤
      (((T : ℝ) + 1) * (1 + (K_dec : ℝ) * K_enc) + ((T + 1 - M : ℕ) : ℝ) *
        ∑ j : Fin M, (((K_dec : ℝ) * K_flow * K_enc) ^ ((j : ℕ) + 1) + 1)) * ‖ε‖ := by
  set xTilde : Fin (T + 1) → EuclideanSpace ℝ ι := fun m ↦ x m + ε
  set L : ℝ := (K_dec : ℝ) * K_flow * K_enc
  have hrec : ∀ i : Fin (T + 1), |‖xTilde i - f_dec (f_enc (xTilde i))‖ -
      ‖x i - f_dec (f_enc (x i))‖| ≤ (1 + (K_dec : ℝ) * K_enc) * ‖ε‖ := fun i ↦ by
    refine (abs_norm_sub_sub_norm_sub_le _ _ _ _).trans ?_
    have hlip := (hdec.comp henc).norm_sub_le (xTilde i) (x i)
    rw [Function.comp_apply, Function.comp_apply] at hlip
    have hd : xTilde i - x i = ε := by simp [xTilde]
    rw [hd] at hlip ⊢; push_cast at hlip; linarith
  have hwin : ∀ (i : Fin (T + 1 - M)) (j : Fin M),
      |‖f_dec (f_flow (f_enc (autoregressiveState f_enc f_flow f_dec xTilde ⟨i.val, by omega⟩
          j.val))) - xTilde ⟨i.val + j.val + 1, by omega⟩‖ -
        ‖f_dec (f_flow (f_enc (autoregressiveState f_enc f_flow f_dec x ⟨i.val, by omega⟩
          j.val))) - x ⟨i.val + j.val + 1, by omega⟩‖| ≤ (L ^ ((j : ℕ) + 1) + 1) * ‖ε‖ :=
    fun i j ↦ by
      change |‖autoregressiveState f_enc f_flow f_dec xTilde ⟨i.val, by omega⟩ (j.val + 1) -
            xTilde ⟨i.val + j.val + 1, by omega⟩‖ -
          ‖autoregressiveState f_enc f_flow f_dec x ⟨i.val, by omega⟩ (j.val + 1) -
            x ⟨i.val + j.val + 1, by omega⟩‖| ≤ _
      refine (abs_norm_sub_sub_norm_sub_le _ _ _ _).trans ?_
      have hb := norm_autoregressiveState_add_const_sub_le henc hflow hdec x ε
        ⟨i.val, by omega⟩ (j.val + 1)
      have hd : xTilde ⟨i.val + j.val + 1, by omega⟩ - x ⟨i.val + j.val + 1, by omega⟩ = ε := by
        simp [xTilde]
      linarith [add_le_add hb (le_of_eq (congrArg norm hd))]
  let rT : Fin (T + 1) → ℝ := fun i ↦ ‖xTilde i - f_dec (f_enc (xTilde i))‖
  let r0 : Fin (T + 1) → ℝ := fun i ↦ ‖x i - f_dec (f_enc (x i))‖
  let wT : Fin (T + 1 - M) → ℝ := fun i ↦ ∑ j : Fin M, ‖f_dec (f_flow (f_enc
    (autoregressiveState f_enc f_flow f_dec xTilde ⟨i.val, by omega⟩ j.val))) -
    xTilde ⟨i.val + j.val + 1, by omega⟩‖
  let w0 : Fin (T + 1 - M) → ℝ := fun i ↦ ∑ j : Fin M, ‖f_dec (f_flow (f_enc
    (autoregressiveState f_enc f_flow f_dec x ⟨i.val, by omega⟩ j.val))) -
    x ⟨i.val + j.val + 1, by omega⟩‖
  have hS1 : |∑ i, rT i - ∑ i, r0 i| ≤ ((T : ℝ) + 1) * (1 + (K_dec : ℝ) * K_enc) * ‖ε‖ :=
    (abs_sum_fin_sub_le rT r0 _ hrec).trans_eq (by push_cast; ring)
  have hS2 : |∑ i, wT i - ∑ i, w0 i| ≤
      ((T + 1 - M : ℕ) : ℝ) * (∑ j : Fin M, (L ^ ((j : ℕ) + 1) + 1)) * ‖ε‖ :=
    (abs_sum_fin_sub_le wT w0 (∑ j : Fin M, (L ^ ((j : ℕ) + 1) + 1) * ‖ε‖) fun i ↦ by
      rw [← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hwin i j)).trans_eq
      (by rw [← Finset.sum_mul]; ring)
  rw [romMultiStepLoss_def, romMultiStepLoss_def]
  change |(∑ i, rT i + ∑ i, wT i) - (∑ i, r0 i + ∑ i, w0 i)| ≤ _
  rw [show (∑ i, rT i + ∑ i, wT i) - (∑ i, r0 i + ∑ i, w0 i) =
    (∑ i, rT i - ∑ i, r0 i) + (∑ i, wT i - ∑ i, w0 i) by ring]
  exact (abs_add_le _ _).trans ((add_le_add hS1 hS2).trans_eq (by ring))
end NoiseBounds
end LipschitzNoiseStability
end UnifiedTraining

/-! ### Intended-domain joint non-vacuity witness (`k = 1`, `n = 2`, nonlinear symplectic ROM) -/

section IntendedDomainWitness
private noncomputable def witnessPotential (q : EuclideanSpace ℝ (Fin 2)) : ℝ := Real.cos (q.ofLp 0)
private lemma contDiff_witnessPotential : ContDiff ℝ ∞ witnessPotential := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  rw [show witnessPotential = Real.cos ∘ fun q : EuclideanSpace ℝ (Fin 2) ↦ ⟪e₀, q⟫_ℝ from
    funext fun q ↦ by simp [witnessPotential, e₀, EuclideanSpace.inner_single_left]]
  exact Real.contDiff_cos.comp (innerSL ℝ e₀).contDiff
private lemma gradient_witnessPotential (q : EuclideanSpace ℝ (Fin 2)) :
    gradient witnessPotential q = (-Real.sin (q.ofLp 0)) • EuclideanSpace.single 0 (1 : ℝ) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hinner : HasGradientAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ ⟪e₀, u⟫_ℝ) e₀ q := by
    rw [hasGradientAt_iff_hasFDerivAt]; change HasFDerivAt (innerSL ℝ e₀) _ q
    exact (innerSL ℝ e₀).hasFDerivAt.congr_fderiv (by ext v; simp)
  have hcos := (Real.hasDerivAt_cos ⟪e₀, q⟫_ℝ).comp_hasGradientAt hinner
  rw [show (Real.cos ∘ fun u : EuclideanSpace ℝ (Fin 2) ↦ ⟪e₀, u⟫_ℝ) = witnessPotential from
    funext fun u ↦ by simp [witnessPotential, e₀, EuclideanSpace.inner_single_left]] at hcos
  simpa [e₀, EuclideanSpace.inner_single_left] using hcos.gradient
private lemma lipschitzWith_gradient_witnessPotential :
    LipschitzWith 1 (gradient witnessPotential) := by
  refine LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, gradient_witnessPotential,
    gradient_witnessPotential, ← sub_smul, norm_smul, Real.norm_eq_abs,
    show ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 by
      simp [EuclideanSpace.single], mul_one,
    show (-Real.sin (q₁.ofLp 0)) - (-Real.sin (q₂.ofLp 0)) =
      -(Real.sin (q₁.ofLp 0) - Real.sin (q₂.ofLp 0)) by ring, abs_neg]
  exact (Real.abs_sin_sub_sin_le _ _).trans
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (q₁ - q₂) 0)
private lemma henonLayer_witnessPotential_nonlinear :
    henonLayer witnessPotential 0 (phasePair (EuclideanSpace.single 0 (Real.pi / 2)) 0) ≠
      phasePair (EuclideanSpace.single 0 (Real.pi / 2)) 0 := by
  intro heq
  simp only [henonLayer_apply, henonStep_phasePair, add_zero, zero_add,
    show gradient witnessPotential 0 = 0 by simp [gradient_witnessPotential],
    show gradient witnessPotential (EuclideanSpace.single 0 (Real.pi / 2)) =
      -(EuclideanSpace.single 0 (1 : ℝ)) by simp [gradient_witnessPotential, EuclideanSpace.single],
    show gradient witnessPotential (-(EuclideanSpace.single 0 (1 : ℝ))) =
      (Real.sin 1) • EuclideanSpace.single 0 (1 : ℝ) by
        simp [gradient_witnessPotential, EuclideanSpace.single, Real.sin_neg]] at heq
  have hq0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) (phasePair_inj.mp heq).1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply,
    ↓reduceIte, mul_one] at hq0
  linarith [Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.two_le_pi])]
private lemma witness_lift_fix (u₀ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))
    (hu₀ : u₀ = phasePair (EuclideanSpace.single 0 1) 0) (c : ℝ) :
    Matrix.toEuclideanLin (gReflectorProd [(1, u₀)])⁻¹
      (Matrix.toEuclideanLin (Matrix.symplecticStiefelInclusion (R := ℝ) (by decide : 1 ≤ 2))
        (phasePair (EuclideanSpace.single 0 c) 0)) = phasePair (EuclideanSpace.single 0 c) 0 := by
  have hι : Matrix.toEuclideanLin (Matrix.symplecticStiefelInclusion (R := ℝ) (by decide : 1 ≤ 2))
      (phasePair (EuclideanSpace.single 0 c) 0) = phasePair (EuclideanSpace.single 0 c) 0 := by
    ext (i | i) <;> fin_cases i <;> simp [Matrix.toLpLin_apply,
      Matrix.symplecticStiefelInclusion_apply, phasePair_def, EuclideanSpace.single]
  rw [hι, gReflectorProd_cons, gReflectorProd_nil, Matrix.mul_one, gReflectorMatrix_inv,
    toEuclideanLin_gReflectorMatrix_eq_canonicalSymplecticForm, hu₀]
  change phasePair (EuclideanSpace.single 0 c) 0 +
    (-1 * canonicalSymplecticForm 2 (phasePair (EuclideanSpace.single 0 1) 0)
      (phasePair (EuclideanSpace.single 0 c) 0)) • phasePair (EuclideanSpace.single 0 1) 0 = _
  rw [canonicalSymplecticForm_phasePair, inner_zero_right, inner_zero_left, sub_self, mul_zero,
    zero_smul, add_zero]
/-- **Intended-domain joint non-vacuity witness (`k = 1`, `n = 2`)**: concrete nonlinear
symplectic autoencoder (`cos`-potential + `G`-reflector `G ≠ 1`), symplectic latent flow, and
non-constant conserved Hamiltonian `H` jointly satisfying symplecticity, nonlinearity, exact
round-trip reconstruction, zero reconstruction/flow/multi-step losses, and noise stability. -/
theorem nonlinearSymplecticROMWitness_joint_nonvacuity :
    ∃ (G_full : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
      (layers : List ((EuclideanSpace ℝ (Fin 2) → ℝ) × EuclideanSpace ℝ (Fin 2)))
      (flowLayers : List ((EuclideanSpace ℝ (Fin 1) → ℝ) × EuclideanSpace ℝ (Fin 1)))
      (H : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) → ℝ)
      (x : Fin 4 → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) (K_enc K_flow K_dec : ℝ≥0),
      G_full ∈ Matrix.symplecticGroup (Fin 2) ℝ ∧ G_full ≠ 1 ∧
      (∀ p ∈ layers, ContDiff ℝ 2 p.1) ∧ (∀ p ∈ flowLayers, ContDiff ℝ 2 p.1) ∧
      IsSymplecticMap (symplecticDecoder (by decide : 1 ≤ 2) G_full layers) ∧
      (∃ y, symplecticDecoder (by decide : 1 ≤ 2) G_full layers ((2 : ℝ) • y) ≠
        (2 : ℝ) • symplecticDecoder (by decide : 1 ≤ 2) G_full layers y) ∧
      IsSymplecticMap (symplecticLatentFlow flowLayers) ∧
      (∀ y, symplecticEncoder (by decide : 1 ≤ 2) G_full layers
        (symplecticDecoder (by decide : 1 ≤ 2) G_full layers y) = y) ∧
      (∃ z₁ z₂, H z₁ ≠ H z₂) ∧
      autoencoderReconstructionLoss (symplecticEncoder (by decide : 1 ≤ 2) G_full layers)
        (symplecticDecoder (by decide : 1 ≤ 2) G_full layers) 3 x = 0 ∧
      latentFlowPredictionLoss (symplecticLatentFlow flowLayers) 3
        (fun i ↦ symplecticEncoder (by decide : 1 ≤ 2) G_full layers (x i)) = 0 ∧
      romTotalMultiStepLoss (symplecticEncoder (by decide : 1 ≤ 2) G_full layers)
        (symplecticDecoder (by decide : 1 ≤ 2) G_full layers)
        (symplecticLatentFlow flowLayers) H 1 1 3 2 x = 0 ∧
      LipschitzWith K_enc (symplecticEncoder (by decide : 1 ≤ 2) G_full layers) ∧
      LipschitzWith K_flow (symplecticLatentFlow flowLayers) ∧
      LipschitzWith K_dec (symplecticDecoder (by decide : 1 ≤ 2) G_full layers) ∧
      ∀ (ε : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)),
        |romMultiStepLoss (symplecticEncoder (by decide : 1 ≤ 2) G_full layers)
            (symplecticDecoder (by decide : 1 ≤ 2) G_full layers)
            (symplecticLatentFlow flowLayers) 3 2 (fun m ↦ x m + ε) -
          romMultiStepLoss (symplecticEncoder (by decide : 1 ≤ 2) G_full layers)
            (symplecticDecoder (by decide : 1 ≤ 2) G_full layers)
            (symplecticLatentFlow flowLayers) 3 2 x| ≤
          ((4 : ℝ) * (1 + (K_dec : ℝ) * K_enc) + (2 : ℝ) * ∑ j : Fin 2,
            (((K_dec : ℝ) * K_flow * K_enc) ^ ((j : ℕ) + 1) + 1)) * ‖ε‖ := by
  let h12 : 1 ≤ 2 := by decide
  let u₀ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := phasePair (EuclideanSpace.single 0 1) 0
  let reflectors : List (ℝ × EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) := [((1 : ℝ), u₀)]
  let G_full := gReflectorProd reflectors
  let layers : List ((EuclideanSpace ℝ (Fin 2) → ℝ) × EuclideanSpace ℝ (Fin 2)) :=
    [(witnessPotential, 0)]
  let η_flow : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let flowLayers : List ((EuclideanSpace ℝ (Fin 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) := [(0, η_flow)]
  let f_enc := symplecticEncoder h12 G_full layers; let f_dec := symplecticDecoder h12 G_full layers
  let f_flow := symplecticLatentFlow flowLayers
  let H : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) → ℝ := fun z ↦ ‖phaseQ (f_enc z) - phaseP (f_enc z)‖ ^ 2
  let y₀ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := phasePair (EuclideanSpace.single 0 1) 0
  let x : Fin 4 → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := fun i ↦ f_dec (latentFlowRollout f_flow i y₀)
  let K_enc := reflectorListLipschitzBound reflectors * ((1 + 1) ^ 4) ^ 1
  let K_flow : ℝ≥0 := ((1 + 0) ^ 4) ^ 1
  let K_dec := ((1 + 1) ^ 4) ^ 1 *
    reflectorListLipschitzBound (reflectors.reverse.map fun p ↦ (-p.1, p.2))
  have hG_mem := gReflectorProd_mem_symplecticGroup reflectors
  have hG_ne : G_full ≠ 1 := fun h1 ↦ by
    let w₀ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := phasePair 0 (EuclideanSpace.single 0 1)
    have hc : canonicalSymplecticForm 2 u₀ w₀ = 1 := by
      rw [canonicalSymplecticForm_phasePair, inner_zero_right, sub_zero,
        EuclideanSpace.inner_single_left]; simp [EuclideanSpace.single]
    have hv := congrArg (fun M ↦ Matrix.toEuclideanLin M w₀) h1
    rw [show G_full = gReflectorMatrix u₀ 1 from by
        simp [G_full, reflectors, gReflectorProd_cons, gReflectorProd_nil],
      toEuclideanLin_gReflectorMatrix_eq_canonicalSymplecticForm, hc, mul_one, one_smul,
      Matrix.toLpLin_one, LinearMap.id_apply] at hv
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ (phaseQ v).ofLp 0)
      (add_eq_left.mp hv)
    simp [u₀, EuclideanSpace.single] at h00
  have hlayers : ∀ p ∈ layers, ContDiff ℝ 2 p.1 := by
    rintro p hp; rw [List.mem_singleton.mp hp]; exact contDiff_witnessPotential.of_le (by decide)
  have hflow_cd : ∀ p ∈ flowLayers, ContDiff ℝ 2 p.1 := by
    rintro p hp; rw [List.mem_singleton.mp hp]; exact contDiff_const
  have hlayers_lip : ∀ p ∈ layers, LipschitzWith 1 (gradient p.1) := by
    rintro p hp; rw [List.mem_singleton.mp hp]; exact lipschitzWith_gradient_witnessPotential
  have hflow_lip : ∀ p ∈ flowLayers, LipschitzWith 0 (gradient p.1) := by
    rintro p hp; rw [List.mem_singleton.mp hp]
    rw [show gradient (0 : EuclideanSpace ℝ (Fin 1) → ℝ) = 0 from funext fun _ ↦ by
      simp [_root_.gradient]]; exact LipschitzWith.const 0
  have hGinv_lip : LipschitzWith (reflectorListLipschitzBound (reflectors.reverse.map fun p ↦
      (-p.1, p.2))) (fun z ↦ Matrix.toEuclideanLin G_full⁻¹ z) := by
    simpa [G_full, gReflectorProd_inv reflectors] using
      lipschitzWith_toEuclideanLin_gReflectorProd (reflectors.reverse.map fun p ↦ (-p.1, p.2))
  have henc_lip : LipschitzWith K_enc f_enc := lipschitzWith_symplecticEncoder h12
    (lipschitzWith_toEuclideanLin_gReflectorProd reflectors) hlayers_lip
  have hflow_lip' : LipschitzWith K_flow f_flow := lipschitzWith_symplecticLatentFlow hflow_lip
  have hdec_lip : LipschitzWith K_dec f_dec :=
    lipschitzWith_symplecticDecoder h12 hGinv_lip hlayers_lip
  have hround : ∀ y, f_enc (f_dec y) = y := symplecticEncoder_symplecticDecoder hG_mem
  have hdec_nonlin : ∃ y, f_dec ((2 : ℝ) • y) ≠ (2 : ℝ) • f_dec y := by
    let y₁ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := phasePair (EuclideanSpace.single 0 (Real.pi / 2)) 0
    refine ⟨y₁, fun heq ↦ ?_⟩; have hl := witness_lift_fix u₀ rfl
    have h2 : f_dec ((2 : ℝ) • y₁) = phasePair (EuclideanSpace.single 0 Real.pi) 0 := by
      have h2y : (2 : ℝ) • y₁ = phasePair (EuclideanSpace.single 0 Real.pi) 0 := by
        simp only [y₁, phasePair_smul, smul_zero]; congr 1
        ext i; fin_cases i; simp [EuclideanSpace.single]; ring
      change symplecticDecoder h12 G_full layers ((2 : ℝ) • y₁) = _
      rw [symplecticDecoder_def, h2y, hl Real.pi]
      simp [layers, henonCompInv_cons, henonCompInv_nil, henonLayerInv_apply, henonStepInv_def,
        show gradient witnessPotential 0 = 0 by simp [gradient_witnessPotential],
        show gradient witnessPotential (EuclideanSpace.single 0 Real.pi) = 0 by
          simp [gradient_witnessPotential]]
    have h2f : (2 : ℝ) • f_dec y₁ =
        (2 : ℝ) • phasePair (EuclideanSpace.single 0 (Real.pi / 2)) 0 := by
      rw [← heq, h2, phasePair_smul, smul_zero]; congr 1
      ext i; fin_cases i <;> simp [EuclideanSpace.single]; ring
    have hcomp := congrArg (henonComp layers)
      (smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) h2f)
    rw [show henonComp layers (f_dec y₁) = phasePair (EuclideanSpace.single 0 (Real.pi / 2)) 0 from
      by change henonComp layers (symplecticDecoder h12 G_full layers y₁) = _
         rw [symplecticDecoder_def, henonComp_henonCompInv, hl (Real.pi / 2)]] at hcomp
    simp only [layers, henonComp_singleton] at hcomp
    exact henonLayer_witnessPotential_nonlinear hcomp.symm
  have hflow_eval : ∀ q p : EuclideanSpace ℝ (Fin 1), f_flow (phasePair q p) =
      phasePair (q + (2 : ℝ) • η_flow) (p + (2 : ℝ) • η_flow) := fun q p ↦ by
    have hg0 : ∀ u : EuclideanSpace ℝ (Fin 1), gradient (0 : EuclideanSpace ℝ (Fin 1) → ℝ) u = 0 :=
      fun _ ↦ by simp [_root_.gradient]
    change symplecticLatentFlow flowLayers (phasePair q p) = _
    rw [symplecticLatentFlow_def, henonComp_singleton, henonLayer_apply]
    simp only [henonStep_phasePair, hg0, add_zero]; exact phasePair_inj.mpr ⟨by module, by module⟩
  have hH_const : ∀ i : Fin 4, H (x i) = H (x 0) := fun i ↦ by
    have hstep_H : ∀ y, phaseQ (f_flow y) - phaseP (f_flow y) = phaseQ y - phaseP y := fun y ↦ by
      conv_lhs => rw [← phasePair_phaseQ_phaseP y, hflow_eval, phaseQ_phasePair, phaseP_phasePair]
      abel
    have hroll_H : ∀ m : ℕ, phaseQ (latentFlowRollout f_flow m y₀) -
        phaseP (latentFlowRollout f_flow m y₀) = phaseQ y₀ - phaseP y₀ := fun m ↦ by
      induction m with
      | zero => rw [latentFlowRollout_zero]
      | succ m ih => rw [latentFlowRollout_succ, hstep_H, ih]
    simp only [H, x, hround, Fin.val_zero, latentFlowRollout_zero, hroll_H]
  have hrom1 : romOneStepLoss f_enc f_dec f_flow 3 x = 0 :=
    (romOneStepLoss_eq_zero_iff f_enc f_dec f_flow).mpr ⟨fun i ↦ by simp [x, hround], fun i ↦ by
      simp [x, hround, Fin.val_castSucc, Fin.val_succ, latentFlowRollout_succ]⟩
  have hL_r : autoencoderReconstructionLoss f_enc f_dec 3 x = 0 :=
    autoencoderReconstructionLoss_symplectic_eq_zero_of_range h12 hG_mem layers fun i ↦
      ⟨latentFlowRollout f_flow i y₀, rfl⟩
  have hL_f : latentFlowPredictionLoss f_flow 3 (fun i ↦ f_enc (x i)) = 0 :=
    (latentFlowPredictionLoss_eq_zero_iff (by decide : 0 < 3)).mpr fun i ↦ by
      simp [x, hround, Fin.val_castSucc, Fin.val_succ, latentFlowRollout_succ]
  refine ⟨G_full, layers, flowLayers, H, x, K_enc, K_flow, K_dec, hG_mem, hG_ne, hlayers,
    hflow_cd, symplecticDecoder_isSymplecticMap hG_mem hlayers, hdec_nonlin,
    isSymplecticMap_symplecticLatentFlow hflow_cd, hround,
    ⟨f_dec y₀, f_dec 0, by simp [H, hround, y₀, EuclideanSpace.single]⟩, hL_r, hL_f,
    romTotalMultiStepLoss_eq_zero_of_exact_trajectory 1 1 2 hrom1 hH_const,
    henc_lip, hflow_lip', hdec_lip, fun ε ↦ ?_⟩
  have hb := abs_romMultiStepLoss_sub_le henc_lip hflow_lip' hdec_lip 3 2 x ε
  norm_num at hb ⊢; exact hb
end IntendedDomainWitness

end Papers.arxiv_2508_11911
end
