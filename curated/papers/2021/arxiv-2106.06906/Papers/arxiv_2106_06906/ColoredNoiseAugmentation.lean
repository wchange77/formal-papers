module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niladri Das, Raktim Bhattacharya,
   "Optimal Sensor Precision for Multi-Rate Sensing for Bounded Estimation Error",
   arXiv:2106.06906 (v1), https://arxiv.org/abs/2106.06906. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06906.MultiRateLifting
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Periodic Multi-Rate Feedthrough Model and Colored-Noise State Augmentation

Formalization under standard Lean axioms of the direct process-noise feedthrough measurement
model, $m$-periodic multi-rate lifting, Kronecker-product colored-noise filter dynamics, and
time-invariant augmented state-space representation $(\mathcal{A}_m, \mathcal{B}_m, \mathcal{C}_m,
M_x)$ from Section 4.1 of Das and Bhattacharya, *Optimal Sensor Precision for Multi-Rate Sensing
for Bounded Estimation Error* (arXiv:2106.06906v1).

## Main declarations

- `Papers.arxiv_2106_06906.feedthroughMeas`,
  `Papers.arxiv_2106_06906.liftedFeedthroughMatrix`,
  `Papers.arxiv_2106_06906.liftedFeedthroughMeasVec_eq`,
  `Papers.arxiv_2106_06906.feedthrough_index_shift_witness`: feedthrough observation model
  $y_t = C_t x_t + D_t w_{t-1} + n_t$, lifted multi-rate observation identity, and index-shift
  discrepancy witness.
- `Papers.arxiv_2106_06906.periodicMeasIdxEquiv`,
  `Papers.arxiv_2106_06906.periodicLiftedStateMatrix`,
  `Papers.arxiv_2106_06906.periodicLiftedProcessMatrix`,
  `Papers.arxiv_2106_06906.periodicLiftedObsMatrix`,
  `Papers.arxiv_2106_06906.periodicLiftedFeedthroughMatrix`,
  `Papers.arxiv_2106_06906.liftedStateMatrix_eq_of_periodic`,
  `Papers.arxiv_2106_06906.liftedProcessMatrix_eq_of_periodic`,
  `Papers.arxiv_2106_06906.liftedObsMatrix_reindex_of_periodic`,
  `Papers.arxiv_2106_06906.liftedFeedthroughMatrix_reindex_of_periodic`: periodicity invariance
  of the lifted system matrices.
- `Papers.arxiv_2106_06906.coloredNoiseStateMat`,
  `Papers.arxiv_2106_06906.coloredNoiseInputMat`,
  `Papers.arxiv_2106_06906.macroStepColoredNoiseFilter_eq`,
  `Papers.arxiv_2106_06906.stepColoredNoiseFilter_one_eq`,
  `Papers.arxiv_2106_06906.stepColoredNoiseFilter_two_ne`: Kronecker-product colored-noise
  filter matrices $(I_m \otimes G, I_m \otimes H)$ and comparison with step-by-step filtering.
- `Papers.arxiv_2106_06906.augColoredStateMatrix`,
  `Papers.arxiv_2106_06906.augColoredInputMatrix`,
  `Papers.arxiv_2106_06906.augColoredObsMatrix`,
  `Papers.arxiv_2106_06906.stateMask`,
  `Papers.arxiv_2106_06906.stateMask_mulVec_sumElim`,
  `Papers.arxiv_2106_06906.stateMask_mul_transpose`,
  `Papers.arxiv_2106_06906.augColoredState_step_eq`,
  `Papers.arxiv_2106_06906.augColoredMeas_eq`: augmented state-space representation
  $(\mathcal{A}_m, \mathcal{B}_m, \mathcal{C}_m, M_x)$ and its evolution/observation identities.

## Source correspondence

- `\label{eqn:sensing:D}`, `\label{eqn:augmeas}`: feedthrough measurement equation and lifted
  observation identity (`feedthroughMeas`, `liftedFeedthroughMatrix`,
  `liftedFeedthroughMeasVec_eq`).
- `\label{eqn:coloredNoise}`,
  `\label{eqn:Mx}`: periodic lifting, colored-noise filter, and augmented state space
  (`coloredNoiseStateMat`, `coloredNoiseInputMat`, `augColoredStateMatrix`,
  `augColoredInputMatrix`, `augColoredObsMatrix`, `stateMask`, `augColoredState_step_eq`,
  `augColoredMeas_eq`).

## Formalization Notes

- In `\eqnlabel{filter}` and `\eqnlabel{gamDyn}`–`\eqnlabel{Mx}` of
  `double.tex` (`arXiv:2106.06906v1`), the window length is written
  as `q` instead of `m`, and `(I_m ⊗ G, I_m ⊗ H)` corresponds to macro-step channelwise
  filtering `z_{(k+1)m+j} = G z_{km+j} + H λ_{km+j}` (`macroStepColoredNoiseFilter_eq`), which
  coincides with step-by-step filtering `z_{t+1} = G z_t + H λ_t` when `m = 1`
  (`stepColoredNoiseFilter_one_eq`) but differs by lower-triangular powers when `m ≥ 2`
  (`stepColoredNoiseFilter_two_ne`).
- In `\eqnlabel{sensing:D}` vs `\eqnlabel{augmeas}`, aligning `Y_k` with `W_k = [w_{km}; ...;
  w_{km+m-1}]` requires pairing `y_{t+1}` with `w_t` (`liftedFeedthroughMeasVec_eq`), whereas
  pairing `y_t` with `w_t` shifts `w` by one step (`feedthrough_index_shift_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2106_06906

open Matrix
open scoped Kronecker

section AugmentedColoredSystem

/-- Step measurement with direct process-noise feedthrough `y = C x + D w + n`. -/
def feedthroughMeas {nx nw ny : ℕ} (C : Matrix (Fin ny) (Fin nx) ℝ)
    (D : Matrix (Fin ny) (Fin nw) ℝ) (x : Fin nx → ℝ) (w : Fin nw → ℝ)
    (n : Fin ny → ℝ) : Fin ny → ℝ :=
  C *ᵥ x + D *ᵥ w + n

/-- Definitional unfolding of `feedthroughMeas`. -/
lemma feedthroughMeas_def {nx nw ny : ℕ} (C : Matrix (Fin ny) (Fin nx) ℝ)
    (D : Matrix (Fin ny) (Fin nw) ℝ) (x : Fin nx → ℝ) (w : Fin nw → ℝ)
    (n : Fin ny → ℝ) :
    feedthroughMeas C D x w n = C *ᵥ x + D *ᵥ w + n := rfl

/-- Coordinate `i` of `feedthroughMeas C D x w n`. -/
@[simp, grind =] lemma feedthroughMeas_apply {nx nw ny : ℕ}
    (C : Matrix (Fin ny) (Fin nx) ℝ) (D : Matrix (Fin ny) (Fin nw) ℝ)
    (x : Fin nx → ℝ) (w : Fin nw → ℝ) (n : Fin ny → ℝ) (i : Fin ny) :
    feedthroughMeas C D x w n i = (C *ᵥ x + D *ᵥ w + n) i := rfl

/-- Block-diagonal lifted feedthrough matrix
$\mathcal{D}_k = \mathrm{diag}(D_{km+1}, \dots, D_{(k+1)m})$. -/
def liftedFeedthroughMatrix {nw : ℕ} {ny : ℕ → ℕ}
    (D : ∀ t, Matrix (Fin (ny t)) (Fin nw) ℝ) (k m : ℕ) :
    Matrix (LiftedMeasIdx ny k m) (Fin m × Fin nw) ℝ :=
  Matrix.of fun ji cb ↦ if ji.1 = cb.1 then D (k * m + ji.1.1 + 1) ji.2 cb.2 else 0

/-- Definitional unfolding of `liftedFeedthroughMatrix`. -/
lemma liftedFeedthroughMatrix_def {nw : ℕ} {ny : ℕ → ℕ}
    (D : ∀ t, Matrix (Fin (ny t)) (Fin nw) ℝ) (k m : ℕ) :
    liftedFeedthroughMatrix D k m =
      Matrix.of fun ji cb ↦ if ji.1 = cb.1 then D (k * m + ji.1.1 + 1) ji.2 cb.2 else 0 := rfl

/-- Entry `(⟨j, a⟩, (c, b))` of `liftedFeedthroughMatrix D k m`. -/
@[simp, grind =] lemma liftedFeedthroughMatrix_apply {nw : ℕ} {ny : ℕ → ℕ}
    (D : ∀ t, Matrix (Fin (ny t)) (Fin nw) ℝ) (k m : ℕ) (j : Fin m)
    (a : Fin (ny (k * m + j.1 + 1))) (c : Fin m) (b : Fin nw) :
    liftedFeedthroughMatrix D k m ⟨j, a⟩ (c, b) =
      if j = c then D (k * m + j.1 + 1) a b else 0 := rfl

/-- Lifted feedthrough observation equation: when $y_{t+1} = C_{t+1} x_{t+1} + D_{t+1} w_t +
n_{t+1}$ and $x_{t+1} = A_t x_t + B_t w_t$, the stacked $m$-step observation vector satisfies
$Y_k = \mathcal{C}_k \mathcal{A}_k x_{km} + (\mathcal{C}_k \mathcal{B}_k + \mathcal{D}_k) W_k +
N_k$. -/
theorem liftedFeedthroughMeasVec_eq {nx nw : ℕ} {ny : ℕ → ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nw) ℝ)
    (C : ∀ t, Matrix (Fin (ny t)) (Fin nx) ℝ) (D : ∀ t, Matrix (Fin (ny t)) (Fin nw) ℝ)
    (x : ℕ → Fin nx → ℝ) (w : ℕ → Fin nw → ℝ)
    (n : ∀ t, Fin (ny t) → ℝ) (y : ∀ t, Fin (ny t) → ℝ)
    (hx : ∀ t, x (t + 1) = A t *ᵥ x t + B t *ᵥ w t)
    (hy : ∀ t, y (t + 1) = feedthroughMeas (C (t + 1)) (D (t + 1)) (x (t + 1)) (w t) (n (t + 1)))
    (k m : ℕ) :
    liftedMeasVec y k m =
      (liftedObsMatrix C k m * liftedStateMatrix A k m) *ᵥ x (k * m) +
        (liftedObsMatrix C k m * liftedProcessMatrix A B k m +
          liftedFeedthroughMatrix D k m) *ᵥ liftedProcessVec w k m +
        liftedNoiseVec n k m := by
  have hY : liftedMeasVec y k m =
      liftedObsMatrix C k m *ᵥ liftedStateVec x k m +
        liftedFeedthroughMatrix D k m *ᵥ liftedProcessVec w k m +
        liftedNoiseVec n k m := by
    ext ⟨j, i⟩
    have hyj := congr_fun (hy (k * m + j.1)) i
    simp only [liftedMeasVec_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type]
    have h1 : (∑ j' : Fin m, ∑ a : Fin nx,
        liftedObsMatrix C k m ⟨j, i⟩ (j', a) * liftedStateVec x k m (j', a)) =
        (C (k * m + j.1 + 1) *ᵥ x (k * m + j.1 + 1)) i := by
      rw [Finset.sum_eq_single j]
      · simp [Matrix.mulVec, dotProduct]
      · intro j' _ hj'
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        rw [liftedObsMatrix_apply, ite_eq_right hj'.symm, zero_mul]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    have h2 : (∑ j' : Fin m, ∑ b : Fin nw,
        liftedFeedthroughMatrix D k m ⟨j, i⟩ (j', b) * liftedProcessVec w k m (j', b)) =
        (D (k * m + j.1 + 1) *ᵥ w (k * m + j.1)) i := by
      rw [Finset.sum_eq_single j]
      · simp [Matrix.mulVec, dotProduct]
      · intro j' _ hj'
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [liftedFeedthroughMatrix_apply, ite_eq_right hj'.symm, zero_mul]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    rw [h1, h2]
    simpa [feedthroughMeas_apply] using hyj
  rw [hY, liftedStateVec_eq_of_step A B x w hx k m, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.add_mulVec]
  ext ⟨j, i⟩
  simp only [Pi.add_apply]
  ring

/-- Index-shift discrepancy between `\eqnlabel{sensing:D}` and `\eqnlabel{augmeas}`: if `y_t =
C_t x_t + D_t w_t + n_t` rather than `y_{t+1} = C_{t+1} x_{t+1} + D_{t+1} w_t + n_{t+1}`, then
even for `m = 1` and `k = 0`, the stacked measurement vector `Y_0` depends on `w_1` rather than
`W_0 = w_0`. -/
theorem feedthrough_index_shift_witness :
    let nx := 1
    let nw := 1
    let ny : ℕ → ℕ := fun _ ↦ 1
    let A : ℕ → Matrix (Fin nx) (Fin nx) ℝ := fun _ ↦ 0
    let B : ℕ → Matrix (Fin nx) (Fin nw) ℝ := fun _ ↦ 0
    let C : ∀ t, Matrix (Fin (ny t)) (Fin nx) ℝ := fun _ ↦ 0
    let D : ∀ t, Matrix (Fin (ny t)) (Fin nw) ℝ := fun _ ↦ 1
    let x : ℕ → Fin nx → ℝ := fun _ _ ↦ 0
    let w : ℕ → Fin nw → ℝ := fun t _ ↦ if t = 1 then 1 else 0
    let n : ∀ t, Fin (ny t) → ℝ := fun _ _ ↦ 0
    let y : ∀ t, Fin (ny t) → ℝ := fun t ↦ feedthroughMeas (C t) (D t) (x t) (w t) (n t)
    liftedMeasVec y 0 1 ⟨⟨0, Nat.one_pos⟩, ⟨0, Nat.one_pos⟩⟩ = 1 ∧
      ((liftedObsMatrix C 0 1 * liftedStateMatrix A 0 1) *ᵥ x 0 +
        (liftedObsMatrix C 0 1 * liftedProcessMatrix A B 0 1 +
          liftedFeedthroughMatrix D 0 1) *ᵥ liftedProcessVec w 0 1 +
        liftedNoiseVec n 0 1) ⟨⟨0, Nat.one_pos⟩, ⟨0, Nat.one_pos⟩⟩ = 0 := by
  refine ⟨?_, ?_⟩
  · simp [feedthroughMeas]
  · simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type]

private lemma periodic_add_mul {α : Type*} (f : ℕ → α) (m : ℕ) (hper : ∀ t, f (t + m) = f t)
    (a k : ℕ) : f (a + k * m) = f a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_mul, Nat.one_mul, ← add_assoc, hper (a + k * m), ih]

private lemma transitionProd_add_mul {nx : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (m : ℕ)
    (hper : ∀ t, A (t + m) = A t) (k i₁ i₂ : ℕ) :
    transitionProd A (i₁ + k * m) (i₂ + k * m) = transitionProd A i₁ i₂ := by
  induction i₂ with
  | zero =>
    rcases eq_or_ne i₁ 0 with rfl | hi₁
    · rw [zero_add, transitionProd_self, transitionProd_self]
      simpa using periodic_add_mul A m hper 0 k
    · rw [transitionProd_of_lt A (by omega), transitionProd_of_lt A (Nat.pos_of_ne_zero hi₁)]
  | succ i₂ ih =>
    rcases le_or_gt i₁ (i₂ + 1) with hle | hgt
    · have hsucc : (i₂ + 1) + k * m = (i₂ + k * m) + 1 := by omega
      rw [hsucc, transitionProd_succ_right A (by omega), transitionProd_succ_right A hle, ih]
      congr 1
      simpa [Nat.add_right_comm] using periodic_add_mul A m hper (i₂ + 1) k
    · have hsucc : (i₂ + 1) + k * m = (i₂ + k * m) + 1 := by omega
      rw [transitionProd_of_lt A (by omega), transitionProd_of_lt A hgt]

/-- For an `m`-periodic matrix sequence `A`, the lifted state-transition matrix `liftedStateMatrix A
k m` is independent of the block index `k`. -/
theorem liftedStateMatrix_eq_of_periodic {nx : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (m : ℕ)
    (hA : ∀ t, A (t + m) = A t) (k : ℕ) :
    liftedStateMatrix A k m = liftedStateMatrix A 0 m := by
  ext ⟨r, a⟩ b
  simp only [liftedStateMatrix_apply, zero_mul, zero_add]
  have hkm : transitionProd A (0 + k * m) (r.1 + k * m) = transitionProd A 0 r.1 :=
    transitionProd_add_mul A m hA k 0 r.1
  rw [Nat.zero_add, Nat.add_comm r.1 (k * m)] at hkm
  exact congrFun₂ hkm a b

/-- For `m`-periodic matrix sequences `(A, B)`, the lifted process-noise matrix
`liftedProcessMatrix A B k m` is independent of the block index `k`. -/
theorem liftedProcessMatrix_eq_of_periodic {nx nw : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nw) ℝ) (m : ℕ)
    (hA : ∀ t, A (t + m) = A t) (hB : ∀ t, B (t + m) = B t) (k : ℕ) :
    liftedProcessMatrix A B k m = liftedProcessMatrix A B 0 m := by
  ext ⟨r, a⟩ ⟨c, b⟩
  simp only [liftedProcessMatrix_apply, zero_mul, zero_add]
  split_ifs with hcr
  · have hr : k * m + r.1 = r.1 + k * m := Nat.add_comm _ _
    have hc1 : k * m + c.1 + 1 = (c.1 + 1) + k * m := by omega
    have hc : k * m + c.1 = c.1 + k * m := Nat.add_comm _ _
    rw [hr, hc1, hc, transitionProd_add_mul A m hA k (c.1 + 1) r.1, periodic_add_mul B m hB c.1 k]
  · rfl

/-- Canonical equivalence identifying `LiftedMeasIdx ny k m` with the `k`-independent periodic
measurement index `Σ j : Fin m, Fin (ny (j.1 + 1))` when `ny` is `m`-periodic. -/
def periodicMeasIdxEquiv (ny : ℕ → ℕ) (m : ℕ) (hny : ∀ t, ny (t + m) = ny t) (k : ℕ) :
    LiftedMeasIdx ny k m ≃ Σ j : Fin m, Fin (ny (j.1 + 1)) where
  toFun p := ⟨p.1, Fin.cast (by
    have hidx : k * m + p.1.1 + 1 = (p.1.1 + 1) + k * m := by omega
    rw [hidx, periodic_add_mul ny m hny (p.1.1 + 1) k]) p.2⟩
  invFun p := ⟨p.1, Fin.cast (by
    have hidx : k * m + p.1.1 + 1 = (p.1.1 + 1) + k * m := by omega
    rw [hidx, periodic_add_mul ny m hny (p.1.1 + 1) k]) p.2⟩
  left_inv p := by ext <;> rfl
  right_inv p := by ext <;> rfl

/-- Forward application of `periodicMeasIdxEquiv`. -/
@[simp, grind =] lemma periodicMeasIdxEquiv_apply (ny : ℕ → ℕ) (m : ℕ)
    (hny : ∀ t, ny (t + m) = ny t) (k : ℕ) (p : LiftedMeasIdx ny k m) :
    periodicMeasIdxEquiv ny m hny k p = ⟨p.1, Fin.cast (by
      have hidx : k * m + p.1.1 + 1 = (p.1.1 + 1) + k * m := by omega
      rw [hidx, periodic_add_mul ny m hny (p.1.1 + 1) k]) p.2⟩ := rfl

/-- Inverse application of `periodicMeasIdxEquiv`. -/
@[simp, grind =] lemma periodicMeasIdxEquiv_symm_apply (ny : ℕ → ℕ) (m : ℕ)
    (hny : ∀ t, ny (t + m) = ny t) (k : ℕ) (p : Σ j : Fin m, Fin (ny (j.1 + 1))) :
    (periodicMeasIdxEquiv ny m hny k).symm p = ⟨p.1, Fin.cast (by
      have hidx : k * m + p.1.1 + 1 = (p.1.1 + 1) + k * m := by omega
      rw [hidx, periodic_add_mul ny m hny (p.1.1 + 1) k]) p.2⟩ := rfl

/-- Time-invariant periodic lifted state transition matrix $\mathcal{A}_{0} \in
\mathbb{R}^{mn_x \times n_x}$. -/
def periodicLiftedStateMatrix {nx : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (m : ℕ) :
    Matrix (Fin m × Fin nx) (Fin nx) ℝ :=
  liftedStateMatrix A 0 m

/-- Definitional unfolding of `periodicLiftedStateMatrix`. -/
lemma periodicLiftedStateMatrix_def {nx : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (m : ℕ) :
    periodicLiftedStateMatrix A m = liftedStateMatrix A 0 m := rfl

/-- Time-invariant periodic lifted process-noise matrix $\mathcal{B}_{0} \in
\mathbb{R}^{mn_x \times mn_w}$. -/
def periodicLiftedProcessMatrix {nx nw : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nw) ℝ) (m : ℕ) :
    Matrix (Fin m × Fin nx) (Fin m × Fin nw) ℝ :=
  liftedProcessMatrix A B 0 m

/-- Definitional unfolding of `periodicLiftedProcessMatrix`. -/
lemma periodicLiftedProcessMatrix_def {nx nw : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nw) ℝ) (m : ℕ) :
    periodicLiftedProcessMatrix A B m = liftedProcessMatrix A B 0 m := rfl

/-- Time-invariant periodic lifted observation matrix $\mathcal{C}_{0}$ on
`Σ j : Fin m, Fin (ny (j.1 + 1))`. -/
def periodicLiftedObsMatrix {nx : ℕ} {ny : ℕ → ℕ}
    (C : ∀ t, Matrix (Fin (ny t)) (Fin nx) ℝ) (m : ℕ) :
    Matrix (Σ j : Fin m, Fin (ny (j.1 + 1))) (Fin m × Fin nx) ℝ :=
  Matrix.of fun ji ra ↦ if ji.1 = ra.1 then C (ji.1.1 + 1) ji.2 ra.2 else 0

/-- Definitional unfolding of `periodicLiftedObsMatrix`. -/
lemma periodicLiftedObsMatrix_def {nx : ℕ} {ny : ℕ → ℕ}
    (C : ∀ t, Matrix (Fin (ny t)) (Fin nx) ℝ) (m : ℕ) :
    periodicLiftedObsMatrix C m =
      Matrix.of fun ji ra ↦ if ji.1 = ra.1 then C (ji.1.1 + 1) ji.2 ra.2 else 0 := rfl

/-- Entry `(⟨j, i⟩, (r, a))` of `periodicLiftedObsMatrix C m`. -/
@[simp, grind =] lemma periodicLiftedObsMatrix_apply {nx : ℕ} {ny : ℕ → ℕ}
    (C : ∀ t, Matrix (Fin (ny t)) (Fin nx) ℝ) (m : ℕ) (j : Fin m)
    (i : Fin (ny (j.1 + 1))) (r : Fin m) (a : Fin nx) :
    periodicLiftedObsMatrix C m ⟨j, i⟩ (r, a) =
      if j = r then C (j.1 + 1) i a else 0 := rfl

/-- Time-invariant periodic lifted feedthrough matrix $\mathcal{D}_{0}$ on
`Σ j : Fin m, Fin (ny (j.1 + 1))`. -/
def periodicLiftedFeedthroughMatrix {nw : ℕ} {ny : ℕ → ℕ}
    (D : ∀ t, Matrix (Fin (ny t)) (Fin nw) ℝ) (m : ℕ) :
    Matrix (Σ j : Fin m, Fin (ny (j.1 + 1))) (Fin m × Fin nw) ℝ :=
  Matrix.of fun ji ra ↦ if ji.1 = ra.1 then D (ji.1.1 + 1) ji.2 ra.2 else 0

/-- Definitional unfolding of `periodicLiftedFeedthroughMatrix`. -/
lemma periodicLiftedFeedthroughMatrix_def {nw : ℕ} {ny : ℕ → ℕ}
    (D : ∀ t, Matrix (Fin (ny t)) (Fin nw) ℝ) (m : ℕ) :
    periodicLiftedFeedthroughMatrix D m =
      Matrix.of fun ji ra ↦ if ji.1 = ra.1 then D (ji.1.1 + 1) ji.2 ra.2 else 0 := rfl

/-- Entry `(⟨j, a⟩, (r, b))` of `periodicLiftedFeedthroughMatrix D m`. -/
@[simp, grind =] lemma periodicLiftedFeedthroughMatrix_apply {nw : ℕ} {ny : ℕ → ℕ}
    (D : ∀ t, Matrix (Fin (ny t)) (Fin nw) ℝ) (m : ℕ) (j : Fin m)
    (a : Fin (ny (j.1 + 1))) (r : Fin m) (b : Fin nw) :
    periodicLiftedFeedthroughMatrix D m ⟨j, a⟩ (r, b) =
      if j = r then D (j.1 + 1) a b else 0 := rfl

private lemma periodic_finCast_apply {nc : ℕ} {ny : ℕ → ℕ}
    (M : ∀ t, Matrix (Fin (ny t)) (Fin nc) ℝ) (m : ℕ) (hny : ∀ t, ny (t + m) = ny t)
    (hM : ∀ t (i : Fin (ny (t + m))) (j : Fin nc),
      M (t + m) i j = M t (Fin.cast (hny t) i) j) :
    ∀ a k' (i : Fin (ny (a + k' * m))) (j : Fin nc),
      M (a + k' * m) i j = M a (Fin.cast (periodic_add_mul ny m hny a k') i) j := by
  have hcast : ∀ {p q : ℕ} (hpq : p = q) (i : Fin (ny p)) (j : Fin nc),
      M p i j = M q (Fin.cast (congrArg ny hpq) i) j := by
    rintro p q rfl i j
    rfl
  intro a k'
  induction k' with
  | zero =>
    intro i j
    have h0 : a + 0 * m = a := by simp
    rw [hcast h0 i j]
  | succ k' ih =>
    intro i j
    have hidx : a + (k' + 1) * m = (a + k' * m) + m := by
      rw [Nat.add_mul, Nat.one_mul, ← add_assoc]
    rw [hcast hidx i j, hM (a + k' * m) _ j, ih]
    congr 1

/-- Under `m`-periodicity, reindexing `liftedObsMatrix C k m` along `periodicMeasIdxEquiv`
yields `periodicLiftedObsMatrix C m`. -/
theorem liftedObsMatrix_reindex_of_periodic {nx : ℕ} {ny : ℕ → ℕ}
    (C : ∀ t, Matrix (Fin (ny t)) (Fin nx) ℝ) (m : ℕ) (hny : ∀ t, ny (t + m) = ny t)
    (hC : ∀ t (i : Fin (ny (t + m))) (j : Fin nx),
      C (t + m) i j = C t (Fin.cast (hny t) i) j) (k : ℕ) :
    (liftedObsMatrix C k m).submatrix (periodicMeasIdxEquiv ny m hny k).symm id =
      periodicLiftedObsMatrix C m := by
  have hCk := periodic_finCast_apply C m hny hC
  have hcast : ∀ {p q : ℕ} (hpq : p = q) (u : Fin (ny p)) (j : Fin nx),
      C p u j = C q (Fin.cast (congrArg ny hpq) u) j := by
    rintro p q rfl u j
    rfl
  ext ⟨r, a⟩ ⟨c, b⟩
  rcases eq_or_ne r c with rfl | hrc
  · have hidx : k * m + r.1 + 1 = (r.1 + 1) + k * m := by omega
    simp only [Matrix.submatrix_apply, periodicMeasIdxEquiv_symm_apply, id_eq,
      liftedObsMatrix_apply, periodicLiftedObsMatrix_apply, ↓reduceIte]
    rw [hcast hidx _ b, hCk (r.1 + 1) k _ b]
    congr 1
  · simp [periodicMeasIdxEquiv_symm_apply, hrc]

/-- Under `m`-periodicity, reindexing `liftedFeedthroughMatrix D k m` along `periodicMeasIdxEquiv`
yields `periodicLiftedFeedthroughMatrix D m`. -/
theorem liftedFeedthroughMatrix_reindex_of_periodic {nw : ℕ} {ny : ℕ → ℕ}
    (D : ∀ t, Matrix (Fin (ny t)) (Fin nw) ℝ) (m : ℕ) (hny : ∀ t, ny (t + m) = ny t)
    (hD : ∀ t (i : Fin (ny (t + m))) (j : Fin nw),
      D (t + m) i j = D t (Fin.cast (hny t) i) j) (k : ℕ) :
    (liftedFeedthroughMatrix D k m).submatrix (periodicMeasIdxEquiv ny m hny k).symm id =
      periodicLiftedFeedthroughMatrix D m := by
  have hDk := periodic_finCast_apply D m hny hD
  have hcast : ∀ {p q : ℕ} (hpq : p = q) (u : Fin (ny p)) (j : Fin nw),
      D p u j = D q (Fin.cast (congrArg ny hpq) u) j := by
    rintro p q rfl u j
    rfl
  ext ⟨r, a⟩ ⟨c, b⟩
  rcases eq_or_ne r c with rfl | hrc
  · have hidx : k * m + r.1 + 1 = (r.1 + 1) + k * m := by omega
    simp only [Matrix.submatrix_apply, periodicMeasIdxEquiv_symm_apply, id_eq,
      liftedFeedthroughMatrix_apply, periodicLiftedFeedthroughMatrix_apply, ↓reduceIte]
    rw [hcast hidx _ b, hDk (r.1 + 1) k _ b]
    congr 1
  · simp [periodicMeasIdxEquiv_symm_apply, hrc]

/-- Colored-noise filter state matrix $\mathcal{G} = I_m \otimes G$. -/
def coloredNoiseStateMat (nw m : ℕ) (G : Matrix (Fin nw) (Fin nw) ℝ) :
    Matrix (Fin m × Fin nw) (Fin m × Fin nw) ℝ :=
  (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ G

/-- Definitional unfolding of `coloredNoiseStateMat`. -/
lemma coloredNoiseStateMat_def (nw m : ℕ) (G : Matrix (Fin nw) (Fin nw) ℝ) :
    coloredNoiseStateMat nw m G = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ G := rfl

/-- Entry `((r, a), (c, b))` of `coloredNoiseStateMat nw m G`. -/
@[simp, grind =] lemma coloredNoiseStateMat_apply (nw m : ℕ)
    (G : Matrix (Fin nw) (Fin nw) ℝ) (r c : Fin m) (a b : Fin nw) :
    coloredNoiseStateMat nw m G (r, a) (c, b) = if r = c then G a b else 0 := by
  simp [coloredNoiseStateMat, Matrix.one_apply]

/-- Colored-noise filter input matrix $\mathcal{H} = I_m \otimes H$. -/
def coloredNoiseInputMat (nw m : ℕ) (H : Matrix (Fin nw) (Fin nw) ℝ) :
    Matrix (Fin m × Fin nw) (Fin m × Fin nw) ℝ :=
  (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ H

/-- Definitional unfolding of `coloredNoiseInputMat`. -/
lemma coloredNoiseInputMat_def (nw m : ℕ) (H : Matrix (Fin nw) (Fin nw) ℝ) :
    coloredNoiseInputMat nw m H = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ H := rfl

/-- Entry `((r, a), (c, b))` of `coloredNoiseInputMat nw m H`. -/
@[simp, grind =] lemma coloredNoiseInputMat_apply (nw m : ℕ)
    (H : Matrix (Fin nw) (Fin nw) ℝ) (r c : Fin m) (a b : Fin nw) :
    coloredNoiseInputMat nw m H (r, a) (c, b) = if r = c then H a b else 0 := by
  simp [coloredNoiseInputMat, Matrix.one_apply]

/-- Macro-step channelwise colored-noise filtering
$z_{(k+1)m + j} = G z_{km + j} + H \lambda_{km + j}$ yields the block-diagonal lifted dynamics
$Z_{k+1} = (I_m \otimes G) Z_k + (I_m \otimes H) \Lambda_k$ for every window size $m$. -/
theorem macroStepColoredNoiseFilter_eq {nw : ℕ}
    (G H : Matrix (Fin nw) (Fin nw) ℝ) (z lam : ℕ → Fin nw → ℝ) (m : ℕ)
    (hz : ∀ k (j : Fin m), z ((k + 1) * m + j.1) = G *ᵥ z (k * m + j.1) + H *ᵥ lam (k * m + j.1))
    (k : ℕ) :
    liftedProcessVec z (k + 1) m =
      coloredNoiseStateMat nw m G *ᵥ liftedProcessVec z k m +
        coloredNoiseInputMat nw m H *ᵥ liftedProcessVec lam k m := by
  ext ⟨r, a⟩
  have hzr := congr_fun (hz k r) a
  simp only [liftedProcessVec_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, coloredNoiseStateMat_apply, coloredNoiseInputMat_apply, ite_mul,
    zero_mul]
  have h1 : (∑ x : Fin m, ∑ y : Fin nw,
      (if r = x then G a y * z (k * m + x.1) y else 0)) =
      ∑ y : Fin nw, G a y * z (k * m + r.1) y := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro x _ hxr
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      simp [hxr.symm]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  have h2 : (∑ x : Fin m, ∑ y : Fin nw,
      (if r = x then H a y * lam (k * m + x.1) y else 0)) =
      ∑ y : Fin nw, H a y * lam (k * m + r.1) y := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro x _ hxr
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      simp [hxr.symm]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  rw [h1, h2]
  simpa only [Pi.add_apply, Matrix.mulVec, dotProduct] using hzr

/-- When $m = 1$, step-by-step colored-noise filtering $z_{t+1} = G z_t + H \lambda_t$ satisfies
$Z_{k+1} = (I_1 \otimes G) Z_k + (I_1 \otimes H) \Lambda_k$. -/
theorem stepColoredNoiseFilter_one_eq {nw : ℕ}
    (G H : Matrix (Fin nw) (Fin nw) ℝ) (z lam : ℕ → Fin nw → ℝ)
    (hz : ∀ t, z (t + 1) = G *ᵥ z t + H *ᵥ lam t) (k : ℕ) :
    liftedProcessVec z (k + 1) 1 =
      coloredNoiseStateMat nw 1 G *ᵥ liftedProcessVec z k 1 +
        coloredNoiseInputMat nw 1 H *ᵥ liftedProcessVec lam k 1 :=
  macroStepColoredNoiseFilter_eq G H z lam 1 (fun k' j ↦ by
    have hj : j.1 = 0 := Fin.val_eq_zero j
    rw [hj, add_zero, add_zero, Nat.add_one_mul]
    exact hz (k' * 1 + 0)) k

/-- When $m = 2$, iterating step-by-step filtering $z_{t+1} = G z_t + H \lambda_t$ introduces
lower-triangular powers $G^2 z_{2k} + G H \lambda_{2k} + H \lambda_{2k+1}$, differing from
$(I_2 \otimes G) Z_k + (I_2 \otimes H) \Lambda_k$. -/
theorem stepColoredNoiseFilter_two_ne :
    let G : Matrix (Fin 1) (Fin 1) ℝ := 1
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    let z : ℕ → Fin 1 → ℝ := fun t _ ↦ (t : ℝ)
    let lam : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1
    (∀ t, z (t + 1) = G *ᵥ z t + H *ᵥ lam t) ∧
      liftedProcessVec z 1 2 (⟨1, by decide⟩, 0) ≠
        (coloredNoiseStateMat 1 2 G *ᵥ liftedProcessVec z 0 2 +
          coloredNoiseInputMat 1 2 H *ᵥ liftedProcessVec lam 0 2) (⟨1, by decide⟩, 0) := by
  refine ⟨fun t ↦ ?_, ?_⟩
  · ext i
    fin_cases i
    simp
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    norm_num

/-- Augmented colored-noise state matrix
$\mathcal{A}_m = \begin{bmatrix} M_m \mathcal{A} & M_m \mathcal{B} \\ 0 & \mathcal{G}
\end{bmatrix}$. -/
def augColoredStateMatrix {nx nw m : ℕ} (Am0 : Matrix (Fin nx) (Fin nx) ℝ)
    (Bm0 : Matrix (Fin nx) (Fin m × Fin nw) ℝ)
    (Gmat : Matrix (Fin m × Fin nw) (Fin m × Fin nw) ℝ) :
    Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ :=
  Matrix.fromBlocks Am0 Bm0 0 Gmat

/-- Definitional unfolding of `augColoredStateMatrix`. -/
lemma augColoredStateMatrix_def {nx nw m : ℕ} (Am0 : Matrix (Fin nx) (Fin nx) ℝ)
    (Bm0 : Matrix (Fin nx) (Fin m × Fin nw) ℝ)
    (Gmat : Matrix (Fin m × Fin nw) (Fin m × Fin nw) ℝ) :
    augColoredStateMatrix Am0 Bm0 Gmat = Matrix.fromBlocks Am0 Bm0 0 Gmat := rfl

/-- Entry `(i, j)` of `augColoredStateMatrix Am0 Bm0 Gmat`. -/
@[simp, grind =] lemma augColoredStateMatrix_apply {nx nw m : ℕ}
    (Am0 : Matrix (Fin nx) (Fin nx) ℝ) (Bm0 : Matrix (Fin nx) (Fin m × Fin nw) ℝ)
    (Gmat : Matrix (Fin m × Fin nw) (Fin m × Fin nw) ℝ)
    (i j : Fin nx ⊕ (Fin m × Fin nw)) :
    augColoredStateMatrix Am0 Bm0 Gmat i j = Matrix.fromBlocks Am0 Bm0 0 Gmat i j := rfl

/-- Augmented colored-noise input matrix
$\mathcal{B}_m = \begin{bmatrix} 0_{n_x \times m n_w} \\ \mathcal{H} \end{bmatrix}$. -/
def augColoredInputMatrix (nx nw m : ℕ)
    (Hmat : Matrix (Fin m × Fin nw) (Fin m × Fin nw) ℝ) :
    Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin m × Fin nw) ℝ :=
  Matrix.fromRows 0 Hmat

/-- Definitional unfolding of `augColoredInputMatrix`. -/
lemma augColoredInputMatrix_def (nx nw m : ℕ)
    (Hmat : Matrix (Fin m × Fin nw) (Fin m × Fin nw) ℝ) :
    augColoredInputMatrix nx nw m Hmat = Matrix.fromRows 0 Hmat := rfl

/-- Entry `(i, j)` of `augColoredInputMatrix nx nw m Hmat`. -/
@[simp, grind =] lemma augColoredInputMatrix_apply (nx nw m : ℕ)
    (Hmat : Matrix (Fin m × Fin nw) (Fin m × Fin nw) ℝ)
    (i : Fin nx ⊕ (Fin m × Fin nw)) (j : Fin m × Fin nw) :
    augColoredInputMatrix nx nw m Hmat i j = Matrix.fromRows 0 Hmat i j := rfl

/-- Augmented colored-noise observation matrix
$\mathcal{C}_m = \begin{bmatrix} \mathcal{C}\mathcal{A} & \mathcal{C}\mathcal{B} + \mathcal{D}
\end{bmatrix}$. -/
def augColoredObsMatrix {nx nw m : ℕ} {ny : Type*} (CA : Matrix ny (Fin nx) ℝ)
    (CBD : Matrix ny (Fin m × Fin nw) ℝ) :
    Matrix ny (Fin nx ⊕ (Fin m × Fin nw)) ℝ :=
  Matrix.fromCols CA CBD

/-- Definitional unfolding of `augColoredObsMatrix`. -/
lemma augColoredObsMatrix_def {nx nw m : ℕ} {ny : Type*} (CA : Matrix ny (Fin nx) ℝ)
    (CBD : Matrix ny (Fin m × Fin nw) ℝ) :
    augColoredObsMatrix CA CBD = Matrix.fromCols CA CBD := rfl

/-- Entry `(i, j)` of `augColoredObsMatrix CA CBD`. -/
@[simp, grind =] lemma augColoredObsMatrix_apply {nx nw m : ℕ} {ny : Type*}
    (CA : Matrix ny (Fin nx) ℝ) (CBD : Matrix ny (Fin m × Fin nw) ℝ)
    (i : ny) (j : Fin nx ⊕ (Fin m × Fin nw)) :
    augColoredObsMatrix CA CBD i j = Matrix.fromCols CA CBD i j := rfl

/-- Plant-state selection mask $M_x = \begin{bmatrix} I_{n_x} & 0_{n_x \times m n_w}
\end{bmatrix}$. -/
def stateMask (nx nw m : ℕ) : Matrix (Fin nx) (Fin nx ⊕ (Fin m × Fin nw)) ℝ :=
  Matrix.fromCols 1 0

/-- Definitional unfolding of `stateMask`. -/
lemma stateMask_def (nx nw m : ℕ) :
    stateMask nx nw m = Matrix.fromCols 1 0 := rfl

/-- Entry `(a, j)` of `stateMask nx nw m`. -/
@[simp, grind =] lemma stateMask_apply (nx nw m : ℕ)
    (a : Fin nx) (j : Fin nx ⊕ (Fin m × Fin nw)) :
    stateMask nx nw m a j = Matrix.fromCols (1 : Matrix (Fin nx) (Fin nx) ℝ) 0 a j := rfl

/-- Multiplying `stateMask nx nw m` by `Sum.elim x z` extracts the plant state `x`. -/
@[simp, grind =] theorem stateMask_mulVec_sumElim (nx nw m : ℕ)
    (x : Fin nx → ℝ) (z : Fin m × Fin nw → ℝ) :
    stateMask nx nw m *ᵥ Sum.elim x z = x := by
  rw [stateMask_def, Matrix.fromCols_mulVec_sumElim, Matrix.one_mulVec, Matrix.zero_mulVec,
    add_zero]

/-- Row orthonormality $M_x M_x^\top = I_{n_x}$ of `stateMask`. -/
theorem stateMask_mul_transpose (nx nw m : ℕ) :
    stateMask nx nw m * (stateMask nx nw m)ᵀ = 1 := by
  rw [stateMask_def, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows, Matrix.transpose_one,
    Matrix.one_mul, Matrix.zero_mul, add_zero]

/-- Orthogonality $M_x \mathcal{B}_m = 0$ of the plant-state mask against the augmented
colored-noise input matrix. -/
@[simp] theorem stateMask_mul_augColoredInputMatrix (nx nw m : ℕ)
    (Hmat : Matrix (Fin m × Fin nw) (Fin m × Fin nw) ℝ) :
    stateMask nx nw m * augColoredInputMatrix nx nw m Hmat = 0 := by
  rw [stateMask_def, augColoredInputMatrix_def, Matrix.fromCols_mul_fromRows, Matrix.one_mul,
    Matrix.zero_mul, add_zero]

/-- Augmented colored-noise state evolution $\Gamma_{k+1} = \mathcal{A}_m \Gamma_k +
\mathcal{B}_m \Lambda_k$ for $\Gamma_k = [x_{km}; Z_k]$ when $W_k = Z_k$. -/
theorem augColoredState_step_eq {nx nw m : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nw) ℝ)
    (Gmat Hmat : Matrix (Fin m × Fin nw) (Fin m × Fin nw) ℝ)
    (x : ℕ → Fin nx → ℝ) (w : ℕ → Fin nw → ℝ) (Z lam : ℕ → Fin m × Fin nw → ℝ)
    (hm : 0 < m)
    (hA : ∀ t, A (t + m) = A t) (hB : ∀ t, B (t + m) = B t)
    (hx : ∀ t, x (t + 1) = A t *ᵥ x t + B t *ᵥ w t)
    (hwZ : ∀ k, liftedProcessVec w k m = Z k)
    (hZ : ∀ k, Z (k + 1) = Gmat *ᵥ Z k + Hmat *ᵥ lam k) (k : ℕ) :
    let Mm := terminalStateMask nx m hm
    let Am := augColoredStateMatrix (Mm * periodicLiftedStateMatrix A m)
      (Mm * periodicLiftedProcessMatrix A B m) Gmat
    let Bm := augColoredInputMatrix nx nw m Hmat
    Sum.elim (x ((k + 1) * m)) (Z (k + 1)) =
      Am *ᵥ Sum.elim (x (k * m)) (Z k) + Bm *ᵥ lam k := by
  intro Mm Am Bm
  have hX : x ((k + 1) * m) =
      (Mm * periodicLiftedStateMatrix A m) *ᵥ x (k * m) +
        (Mm * periodicLiftedProcessMatrix A B m) *ᵥ Z k := by
    rw [← terminalStateMask_mulVec x k m hm, liftedStateVec_eq_of_step A B x w hx k m,
      liftedStateMatrix_eq_of_periodic A m hA k, liftedProcessMatrix_eq_of_periodic A B m hA hB k,
      hwZ k, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rfl
  ext (a | b) <;> simp [Am, Bm, augColoredStateMatrix, augColoredInputMatrix,
    Matrix.fromBlocks_mulVec, Matrix.fromRows_mulVec, hX, hZ k]

/-- Augmented colored-noise measurement equation $Y_k = \mathcal{C}_m \Gamma_k + N_k$ in periodic
coordinates. -/
theorem augColoredMeas_eq {nx nw m : ℕ} {ny : ℕ → ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nw) ℝ)
    (C : ∀ t, Matrix (Fin (ny t)) (Fin nx) ℝ) (D : ∀ t, Matrix (Fin (ny t)) (Fin nw) ℝ)
    (x : ℕ → Fin nx → ℝ) (w : ℕ → Fin nw → ℝ) (Z : ℕ → Fin m × Fin nw → ℝ)
    (n : ∀ t, Fin (ny t) → ℝ) (y : ∀ t, Fin (ny t) → ℝ)
    (hny : ∀ t, ny (t + m) = ny t)
    (hA : ∀ t, A (t + m) = A t) (hB : ∀ t, B (t + m) = B t)
    (hC : ∀ t (i : Fin (ny (t + m))) (j : Fin nx),
      C (t + m) i j = C t (Fin.cast (hny t) i) j)
    (hD : ∀ t (i : Fin (ny (t + m))) (j : Fin nw),
      D (t + m) i j = D t (Fin.cast (hny t) i) j)
    (hx : ∀ t, x (t + 1) = A t *ᵥ x t + B t *ᵥ w t)
    (hy : ∀ t, y (t + 1) = feedthroughMeas (C (t + 1)) (D (t + 1)) (x (t + 1)) (w t) (n (t + 1)))
    (hwZ : ∀ k, liftedProcessVec w k m = Z k) (k : ℕ) :
    let e := (periodicMeasIdxEquiv ny m hny k).symm
    let Cm := augColoredObsMatrix (periodicLiftedObsMatrix C m * periodicLiftedStateMatrix A m)
      (periodicLiftedObsMatrix C m * periodicLiftedProcessMatrix A B m +
        periodicLiftedFeedthroughMatrix D m)
    liftedMeasVec y k m ∘ e =
      Cm *ᵥ Sum.elim (x (k * m)) (Z k) + liftedNoiseVec n k m ∘ e := by
  intro e Cm
  have hY := liftedFeedthroughMeasVec_eq A B C D x w n y hx hy k m
  have hsub1 : ((liftedObsMatrix C k m * liftedStateMatrix A k m) *ᵥ x (k * m)) ∘ e =
      (periodicLiftedObsMatrix C m * periodicLiftedStateMatrix A m) *ᵥ x (k * m) := by
    rw [liftedStateMatrix_eq_of_periodic A m hA k, ← periodicLiftedStateMatrix_def]
    ext p
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    congr 1
    exact congrFun₂ (liftedObsMatrix_reindex_of_periodic C m hny hC k) p u
  have hsub2 : ((liftedObsMatrix C k m * liftedProcessMatrix A B k m +
      liftedFeedthroughMatrix D k m) *ᵥ liftedProcessVec w k m) ∘ e =
      (periodicLiftedObsMatrix C m * periodicLiftedProcessMatrix A B m +
        periodicLiftedFeedthroughMatrix D m) *ᵥ Z k := by
    rw [liftedProcessMatrix_eq_of_periodic A B m hA hB k, hwZ k,
      ← periodicLiftedProcessMatrix_def]
    ext p
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      congr 1
      exact congrFun₂ (liftedObsMatrix_reindex_of_periodic C m hny hC k) p u
    · exact congrFun₂ (liftedFeedthroughMatrix_reindex_of_periodic D m hny hD k) p b
  ext p
  have hp := congr_fun hY (e p)
  simpa only [Function.comp_apply, Pi.add_apply, Cm, augColoredObsMatrix,
    Matrix.fromCols_mulVec_sumElim, ← hsub1, ← hsub2] using hp

end AugmentedColoredSystem

end Papers.arxiv_2106_06906
