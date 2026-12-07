module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marvin Geiselhart, Marc Gauger, Felix
   Krieg, Jannis Clausius, Stephan ten Brink, "Phase-Equivariant Polar Coded Modulation",
   arXiv:2305.01972 (v1), https://arxiv.org/abs/2305.01972. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2305_01972.Constellations
public import Papers.arxiv_2305_01972.PolarCodes
public import Papers.arxiv_2305_01972.BlindPhaseEstimation
public import TauCeti.InformationTheory.Coding.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Joint Decoding, Phase Ambiguity Resolution, and List/Ensemble Decoding

This module formalizes Sections II-B and II-C of Geiselhart, Gauger, Krieg, Clausius, and
ten Brink (*Phase-Equivariant Polar Coded Modulation*):

1. Rotation-discriminating bit channels $\mathcal{R} = \{N-2, N-1\}$ for QPSK and
   $\mathcal{R} = \{N-4, N-3\}$ for 16-QAM ($N = 2^{n+2} = 4 \cdot 2^n$, via
   `two_pow_add_two_eq_four_mul`), binary quadrant readout
   $m = 2 \hat{u}'_{\mathrm{R}, 1} + \hat{u}'_{\mathrm{R}, 0}$, and total phase recovery
   $\hat{\phi} = \hat{\phi}_{\mathrm{i}} + \hat{\phi}_{\mathrm{f}}$ (Steps 5–6).
2. Message-domain quarter-turn transformations induced by $e^{-j\pi/2}$ for QPSK and 16-QAM,
   proving exact codeword rotation equivariance, binary readout of $m \in \{0, 1, 2, 3\}$,
   message recovery via $\hat{\mathbf{u}} = \hat{\mathbf{u}}' \tilde{S}^{\hat{u}'_{\mathrm{R}, 0}}$,
   support preservation in enlarged 2-cyclic information sets $\mathcal{I}' = \mathcal{I} \cup
   \mathcal{R}$, and the BPSK $\pi$-ambiguity remark.
3. Blind-phase-estimator-free list and ensemble decoding over the uniform fine phase grid
   $\hat{\phi}_{\mathrm{f}, l} = -\frac{l \pi}{2 L}$, quadrant ambiguity resolution prior to
   outer CRC verification, minimum-path-metric candidate selection, and a concrete $N = 4$
   example demonstrating why outer CRC membership must be checked after ambiguity resolution.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2305_01972

open scoped BigOperators Matrix

public section

/-! ### Index Arithmetic Helpers -/

/-- Blocklength identity $2^{n+2} = 4 \cdot 2^n$ relating bit indices to 16-QAM symbols. -/
theorem two_pow_add_two_eq_four_mul (n : ℕ) : 2 ^ (n + 2) = 4 * 2 ^ n := by
  ring

private lemma four_le_two_pow_add_two (n : ℕ) : 4 ≤ 2 ^ (n + 2) := by
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 := two_pow_add_two_eq_four_mul n
  omega

private lemma zmod2_cases_local (u : ZMod 2) : u = 0 ∨ u = 1 := by
  rcases u with ⟨n, hu⟩
  rcases n with _ | _ | n
  · left; rfl
  · right; rfl
  · simp at hu

/-! ### Rotation-Discriminating Bits and Phase Recovery (Steps 5–6) -/

/-- Rotation-discriminating bit pair $\mathbf{u}_{\mathrm{R,QPSK}} = (u_{N-2}, u_{N-1})$
extracted from $\mathcal{R} = \{N-2, N-1\}$ for QPSK ($N = 2^{n+2}$). -/
def qpskPhaseBits {n : ℕ} (u : Fin (2 ^ (n + 2)) → ZMod 2) : ZMod 2 × ZMod 2 :=
  (u ⟨2 ^ (n + 2) - 2, Nat.sub_lt (Nat.two_pow_pos (n + 2)) (by decide)⟩,
   u ⟨2 ^ (n + 2) - 1, Nat.sub_lt (Nat.two_pow_pos (n + 2)) (by decide)⟩)

theorem qpskPhaseBits_def {n : ℕ} :
    (qpskPhaseBits : (Fin (2 ^ (n + 2)) → ZMod 2) → ZMod 2 × ZMod 2) =
      fun u ↦
        (u ⟨2 ^ (n + 2) - 2, Nat.sub_lt (Nat.two_pow_pos (n + 2)) (by decide)⟩,
         u ⟨2 ^ (n + 2) - 1, Nat.sub_lt (Nat.two_pow_pos (n + 2)) (by decide)⟩) := by
  unfold qpskPhaseBits
  rfl

@[simp]
theorem qpskPhaseBits_apply {n : ℕ} (u : Fin (2 ^ (n + 2)) → ZMod 2) :
    qpskPhaseBits u =
      (u ⟨2 ^ (n + 2) - 2, Nat.sub_lt (Nat.two_pow_pos (n + 2)) (by decide)⟩,
       u ⟨2 ^ (n + 2) - 1, Nat.sub_lt (Nat.two_pow_pos (n + 2)) (by decide)⟩) := by
  unfold qpskPhaseBits
  rfl

/-- Rotation-discriminating bit pair $\mathbf{u}_{\mathrm{R,16-QAM}} = (u_{N-4}, u_{N-3})$
extracted from $\mathcal{R} = \{N-4, N-3\}$ for 16-QAM ($N = 2^{n+2}$). -/
def qam16PhaseBits {n : ℕ} (u : Fin (2 ^ (n + 2)) → ZMod 2) : ZMod 2 × ZMod 2 :=
  (u ⟨2 ^ (n + 2) - 4, Nat.sub_lt (Nat.two_pow_pos (n + 2)) (by decide)⟩,
   u ⟨2 ^ (n + 2) - 3, Nat.sub_lt (Nat.two_pow_pos (n + 2)) (by decide)⟩)

theorem qam16PhaseBits_def {n : ℕ} :
    (qam16PhaseBits : (Fin (2 ^ (n + 2)) → ZMod 2) → ZMod 2 × ZMod 2) =
      fun u ↦
        (u ⟨2 ^ (n + 2) - 4, Nat.sub_lt (Nat.two_pow_pos (n + 2)) (by decide)⟩,
         u ⟨2 ^ (n + 2) - 3, Nat.sub_lt (Nat.two_pow_pos (n + 2)) (by decide)⟩) := by
  unfold qam16PhaseBits
  rfl

@[simp]
theorem qam16PhaseBits_apply {n : ℕ} (u : Fin (2 ^ (n + 2)) → ZMod 2) :
    qam16PhaseBits u =
      (u ⟨2 ^ (n + 2) - 4, Nat.sub_lt (Nat.two_pow_pos (n + 2)) (by decide)⟩,
       u ⟨2 ^ (n + 2) - 3, Nat.sub_lt (Nat.two_pow_pos (n + 2)) (by decide)⟩) := by
  unfold qam16PhaseBits
  rfl

/-- Quadrant rotation index $m = 2 \hat{u}'_{\mathrm{R}, 1} + \hat{u}'_{\mathrm{R}, 0} \in
\mathbb{Z}/4\mathbb{Z}$ decoded from the rotation-discriminating bits (Step 5). -/
def phaseIndexFromBits (uR : ZMod 2 × ZMod 2) : ZMod 4 :=
  ((2 * uR.2.val + uR.1.val : ℕ) : ZMod 4)

theorem phaseIndexFromBits_def :
    phaseIndexFromBits = fun uR : ZMod 2 × ZMod 2 ↦ ((2 * uR.2.val + uR.1.val : ℕ) : ZMod 4) := by
  unfold phaseIndexFromBits
  rfl

@[simp]
theorem phaseIndexFromBits_apply (uR : ZMod 2 × ZMod 2) :
    phaseIndexFromBits uR = ((2 * uR.2.val + uR.1.val : ℕ) : ZMod 4) := by
  unfold phaseIndexFromBits
  rfl

theorem phaseIndexFromBits_zero_zero : phaseIndexFromBits (0, 0) = 0 := by
  rw [phaseIndexFromBits_apply]
  rfl

theorem phaseIndexFromBits_one_zero : phaseIndexFromBits (1, 0) = 1 := by
  rw [phaseIndexFromBits_apply]
  rfl

theorem phaseIndexFromBits_zero_one : phaseIndexFromBits (0, 1) = 2 := by
  rw [phaseIndexFromBits_apply]
  rfl

theorem phaseIndexFromBits_one_one : phaseIndexFromBits (1, 1) = 3 := by
  rw [phaseIndexFromBits_apply]
  rfl

/-- Coarse quadrant phase estimate $\hat{\phi}_{\mathrm{i}} = m \frac{\pi}{2}$ recovered from
the rotation-discriminating bits (Step 5). -/
noncomputable def recoveredIntegerPhase (uR : ZMod 2 × ZMod 2) : ℝ :=
  phaseIntegerPart (phaseIndexFromBits uR)

theorem recoveredIntegerPhase_def :
    recoveredIntegerPhase = fun uR ↦ phaseIntegerPart (phaseIndexFromBits uR) := by
  unfold recoveredIntegerPhase
  rfl

@[simp]
theorem recoveredIntegerPhase_apply (uR : ZMod 2 × ZMod 2) :
    recoveredIntegerPhase uR = phaseIntegerPart (phaseIndexFromBits uR) := by
  unfold recoveredIntegerPhase
  rfl

/-- Total recovered carrier phase offset $\hat{\phi} = \hat{\phi}_{\mathrm{i}} +
\hat{\phi}_{\mathrm{f}}$ combining quadrant recovery with fine phase estimation (Step 5). -/
noncomputable def recoveredTotalPhase (ϕf_hat : ℝ) (uR : ZMod 2 × ZMod 2) : ℝ :=
  recoveredIntegerPhase uR + ϕf_hat

theorem recoveredTotalPhase_def :
    recoveredTotalPhase = fun ϕf_hat uR ↦ recoveredIntegerPhase uR + ϕf_hat := by
  unfold recoveredTotalPhase
  rfl

@[simp]
theorem recoveredTotalPhase_apply (ϕf_hat : ℝ) (uR : ZMod 2 × ZMod 2) :
    recoveredTotalPhase ϕf_hat uR = recoveredIntegerPhase uR + ϕf_hat := by
  unfold recoveredTotalPhase
  rfl

/-- Receiver phase-ambiguity resolution operator $\hat{\mathbf{u}} = \hat{\mathbf{u}}' \cdot
\tilde{S}^{\hat{u}'_{\mathrm{R}, 0}}$ (Step 6). -/
def resolveMessageAmbiguity {n : ℕ} (u' : Fin (2 ^ (n + 2)) → ZMod 2) (uR0 : ZMod 2) :
    Fin (2 ^ (n + 2)) → ZMod 2 :=
  if uR0 = 0 then u' else u' ᵥ* polarScrambleFull (n + 1)

theorem resolveMessageAmbiguity_def {n : ℕ} :
    (resolveMessageAmbiguity :
      (Fin (2 ^ (n + 2)) → ZMod 2) → ZMod 2 → Fin (2 ^ (n + 2)) → ZMod 2) =
      fun u' uR0 ↦ if uR0 = 0 then u' else u' ᵥ* polarScrambleFull (n + 1) := by
  unfold resolveMessageAmbiguity
  rfl

@[simp]
theorem resolveMessageAmbiguity_apply {n : ℕ} (u' : Fin (2 ^ (n + 2)) → ZMod 2) (uR0 : ZMod 2) :
    resolveMessageAmbiguity u' uR0 = if uR0 = 0 then u' else u' ᵥ* polarScrambleFull (n + 1) := by
  unfold resolveMessageAmbiguity
  rfl

theorem resolveMessageAmbiguity_zero {n : ℕ} (u' : Fin (2 ^ (n + 2)) → ZMod 2) :
    resolveMessageAmbiguity u' 0 = u' := by
  simp [resolveMessageAmbiguity_apply]

theorem resolveMessageAmbiguity_one {n : ℕ} (u' : Fin (2 ^ (n + 2)) → ZMod 2) :
    resolveMessageAmbiguity u' 1 = u' ᵥ* polarScrambleFull (n + 1) := by
  rw [resolveMessageAmbiguity_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]

theorem resolveMessageAmbiguity_involutive {n : ℕ}
    (u' : Fin (2 ^ (n + 2)) → ZMod 2) (uR0 : ZMod 2) :
    resolveMessageAmbiguity (resolveMessageAmbiguity u' uR0) uR0 = u' := by
  rcases zmod2_cases_local uR0 with rfl | rfl
  · simp
  · simp [Matrix.vecMul_vecMul, polarScrambleFull_mul_self]

/-! ### Message-Domain Quarter-Turn Steps and Scrambling Algebra -/

/-- One quarter-turn ($e^{-j\pi/2}$) step in the QPSK message domain:
$\mathbf{u} \mapsto \mathbf{u}\tilde{S} + \mathbf{e}_{N-2}$. -/
def qpskMsgStep {n : ℕ} (u : Fin (2 ^ (n + 2)) → ZMod 2) : Fin (2 ^ (n + 2)) → ZMod 2 :=
  u ᵥ* polarScrambleFull (n + 1) +
    Pi.single ⟨2 ^ (n + 2) - 2, Nat.sub_lt (Nat.two_pow_pos (n + 2)) (by decide)⟩ 1

theorem qpskMsgStep_def {n : ℕ} :
    (qpskMsgStep : (Fin (2 ^ (n + 2)) → ZMod 2) → Fin (2 ^ (n + 2)) → ZMod 2) =
      fun u ↦ u ᵥ* polarScrambleFull (n + 1) +
        Pi.single ⟨2 ^ (n + 2) - 2, Nat.sub_lt (Nat.two_pow_pos (n + 2)) (by decide)⟩ 1 := by
  unfold qpskMsgStep
  rfl

@[simp]
theorem qpskMsgStep_apply {n : ℕ} (u : Fin (2 ^ (n + 2)) → ZMod 2) :
    qpskMsgStep u = u ᵥ* polarScrambleFull (n + 1) +
      Pi.single ⟨2 ^ (n + 2) - 2, Nat.sub_lt (Nat.two_pow_pos (n + 2)) (by decide)⟩ 1 := by
  unfold qpskMsgStep
  rfl

/-- One quarter-turn ($e^{-j\pi/2}$) step in the 16-QAM message domain:
$\mathbf{u} \mapsto \mathbf{u}\tilde{S} + \mathbf{e}_{N-4}$. -/
def qam16MsgStep {n : ℕ} (u : Fin (2 ^ (n + 2)) → ZMod 2) : Fin (2 ^ (n + 2)) → ZMod 2 :=
  u ᵥ* polarScrambleFull (n + 1) +
    Pi.single ⟨2 ^ (n + 2) - 4, Nat.sub_lt (Nat.two_pow_pos (n + 2)) (by decide)⟩ 1

theorem qam16MsgStep_def {n : ℕ} :
    (qam16MsgStep : (Fin (2 ^ (n + 2)) → ZMod 2) → Fin (2 ^ (n + 2)) → ZMod 2) =
      fun u ↦ u ᵥ* polarScrambleFull (n + 1) +
        Pi.single ⟨2 ^ (n + 2) - 4, Nat.sub_lt (Nat.two_pow_pos (n + 2)) (by decide)⟩ 1 := by
  unfold qam16MsgStep
  rfl

@[simp]
theorem qam16MsgStep_apply {n : ℕ} (u : Fin (2 ^ (n + 2)) → ZMod 2) :
    qam16MsgStep u = u ᵥ* polarScrambleFull (n + 1) +
      Pi.single ⟨2 ^ (n + 2) - 4, Nat.sub_lt (Nat.two_pow_pos (n + 2)) (by decide)⟩ 1 := by
  unfold qam16MsgStep
  rfl

private lemma vecMul_polarScrambleFull_even {n : ℕ} (u : Fin (2 ^ (n + 2)) → ZMod 2)
    (k : Fin (2 ^ (n + 2))) (hk : k.val % 2 = 0) :
    (u ᵥ* polarScrambleFull (n + 1)) k = u k := by
  have hk_eq : k = polarProdEquiv (n + 1) (((polarProdEquiv (n + 1)).symm k).1, 0) := by
    ext
    simp only [polarProdEquiv_val, polarProdEquiv_symm_fst_val, Fin.val_zero]
    omega
  rw [hk_eq, Matrix.vecMul, dotProduct]
  rw [← Fintype.sum_equiv (polarProdEquiv (n + 1))
    (fun p ↦ u (polarProdEquiv (n + 1) p) *
      polarScrambleFull (n + 1) (polarProdEquiv (n + 1) p)
        (polarProdEquiv (n + 1) (((polarProdEquiv (n + 1)).symm k).1, 0)))
    (fun j ↦ u j *
      polarScrambleFull (n + 1) j
        (polarProdEquiv (n + 1) (((polarProdEquiv (n + 1)).symm k).1, 0)))
    (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  simp only [polarScrambleFull_apply_prod, Fin.sum_univ_two]
  simp

private lemma vecMul_polarScrambleFull_odd {n : ℕ} (u : Fin (2 ^ (n + 2)) → ZMod 2)
    (k : Fin (2 ^ (n + 2))) (hk : k.val % 2 = 1) :
    (u ᵥ* polarScrambleFull (n + 1)) k = u (twoCyclicPerm (n + 1) k) + u k := by
  have hk_eq : k = polarProdEquiv (n + 1) (((polarProdEquiv (n + 1)).symm k).1, 1) := by
    ext
    simp only [polarProdEquiv_val, polarProdEquiv_symm_fst_val, Fin.val_one]
    omega
  rw [hk_eq, Matrix.vecMul, dotProduct]
  rw [← Fintype.sum_equiv (polarProdEquiv (n + 1))
    (fun p ↦ u (polarProdEquiv (n + 1) p) *
      polarScrambleFull (n + 1) (polarProdEquiv (n + 1) p)
        (polarProdEquiv (n + 1) (((polarProdEquiv (n + 1)).symm k).1, 1)))
    (fun j ↦ u j *
      polarScrambleFull (n + 1) j
        (polarProdEquiv (n + 1) (((polarProdEquiv (n + 1)).symm k).1, 1)))
    (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  simp only [polarScrambleFull_apply_prod, Fin.sum_univ_two]
  rw [Finset.sum_add_distrib]
  have hswap : Equiv.swap (0 : Fin 2) 1 1 = 0 := Equiv.swap_apply_right 0 1
  simp [twoCyclicPerm_apply_prod, hswap]

private lemma pi_single_even_vecMul_polarScrambleFull {n : ℕ}
    (r : Fin (2 ^ (n + 2))) (hr : r.val % 2 = 0) :
    Pi.single r (1 : ZMod 2) ᵥ* polarScrambleFull (n + 1) =
      Pi.single r 1 + Pi.single (twoCyclicPerm (n + 1) r) 1 := by
  ext k
  have htau_odd : (twoCyclicPerm (n + 1) r).val % 2 = 1 := by
    rw [twoCyclicPerm_val, ite_eq_left_iff.mpr (fun h ↦ absurd hr h)]
    omega
  rcases Nat.mod_two_eq_zero_or_one k.val with hk0 | hk1
  · rw [vecMul_polarScrambleFull_even _ k hk0, Pi.add_apply]
    have hne : k ≠ twoCyclicPerm (n + 1) r := fun h ↦ by
      have hv := congrArg Fin.val h
      omega
    simp [hne]
  · rw [vecMul_polarScrambleFull_odd _ k hk1, Pi.add_apply]
    have hne_r : k ≠ r := fun h ↦ by
      have hv := congrArg Fin.val h
      omega
    have hiff : twoCyclicPerm (n + 1) k = r ↔ k = twoCyclicPerm (n + 1) r := by
      constructor
      · intro h; rw [← h, twoCyclicPerm_involutive]
      · intro h; rw [h, twoCyclicPerm_involutive]
    simp only [Pi.single_apply, hne_r, ↓reduceIte, add_zero, zero_add, hiff]

private lemma pi_single_odd_vecMul_polarScrambleFull {n : ℕ}
    (r : Fin (2 ^ (n + 2))) (hr : r.val % 2 = 1) :
    Pi.single r (1 : ZMod 2) ᵥ* polarScrambleFull (n + 1) = Pi.single r 1 := by
  ext k
  rcases Nat.mod_two_eq_zero_or_one k.val with hk0 | hk1
  · rw [vecMul_polarScrambleFull_even _ k hk0]
  · rw [vecMul_polarScrambleFull_odd _ k hk1]
    have htau_even : (twoCyclicPerm (n + 1) k).val % 2 = 0 := by
      rw [twoCyclicPerm_val, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
      omega
    have hne : twoCyclicPerm (n + 1) k ≠ r := fun h ↦ by
      have hv := congrArg Fin.val h
      omega
    simp [hne]

private def msgStepWith {n : ℕ} (r : Fin (2 ^ (n + 2)))
    (u : Fin (2 ^ (n + 2)) → ZMod 2) : Fin (2 ^ (n + 2)) → ZMod 2 :=
  u ᵥ* polarScrambleFull (n + 1) + Pi.single r 1

private lemma zmod2_vec_add_self {α : Type*} (v : α → ZMod 2) : v + v = 0 := by
  ext i
  rcases zmod2_cases_local (v i) with h | h
  · simp [h]
  · simp [h]; rfl

private lemma zmod2_vec_add_cancel_right {α : Type*} (u v : α → ZMod 2) :
    u + v + v = u := by
  rw [add_assoc, zmod2_vec_add_self, add_zero]

private lemma msgStepWith_two {n : ℕ} (r : Fin (2 ^ (n + 2))) (hr : r.val % 2 = 0)
    (u : Fin (2 ^ (n + 2)) → ZMod 2) :
    msgStepWith r (msgStepWith r u) = u + Pi.single (twoCyclicPerm (n + 1) r) 1 := by
  dsimp [msgStepWith]
  rw [Matrix.add_vecMul, Matrix.vecMul_vecMul, polarScrambleFull_mul_self, Matrix.vecMul_one,
    pi_single_even_vecMul_polarScrambleFull r hr, ← add_assoc, add_right_comm u,
    zmod2_vec_add_cancel_right]

private lemma msgStepWith_three {n : ℕ} (r : Fin (2 ^ (n + 2))) (hr : r.val % 2 = 0)
    (u : Fin (2 ^ (n + 2)) → ZMod 2) :
    msgStepWith r (msgStepWith r (msgStepWith r u)) =
      u ᵥ* polarScrambleFull (n + 1) + Pi.single (twoCyclicPerm (n + 1) r) 1 + Pi.single r 1 := by
  rw [msgStepWith_two r hr]
  dsimp [msgStepWith]
  exact add_right_comm _ _ _

private lemma msgStepWith_phaseBits {n : ℕ} (r : Fin (2 ^ (n + 2))) (hr : r.val % 2 = 0)
    (u : Fin (2 ^ (n + 2)) → ZMod 2) (hu0 : u r = 0)
    (hu1 : u (twoCyclicPerm (n + 1) r) = 0) (m : Fin 4) :
    phaseIndexFromBits
      (((msgStepWith r)^[m.val] u) r, ((msgStepWith r)^[m.val] u) (twoCyclicPerm (n + 1) r)) =
      (m.val : ZMod 4) := by
  have hne : twoCyclicPerm (n + 1) r ≠ r := fun h ↦ by
    have hv := congrArg Fin.val h
    rw [twoCyclicPerm_val, ite_eq_left_iff.mpr (fun h0 ↦ absurd hr h0)] at hv
    omega
  have htau_odd : (twoCyclicPerm (n + 1) r).val % 2 = 1 := by
    rw [twoCyclicPerm_val, ite_eq_left_iff.mpr (fun h ↦ absurd hr h)]
    omega
  have hSu_r : (u ᵥ* polarScrambleFull (n + 1)) r = 0 := by
    rw [vecMul_polarScrambleFull_even u r hr, hu0]
  have hSu_tau : (u ᵥ* polarScrambleFull (n + 1)) (twoCyclicPerm (n + 1) r) = 0 := by
    rw [vecMul_polarScrambleFull_odd u _ htau_odd, twoCyclicPerm_involutive, hu0, hu1, add_zero]
  fin_cases m
  · simp [hu0, hu1]
  · change phaseIndexFromBits
      ((msgStepWith r u) r, (msgStepWith r u) (twoCyclicPerm (n + 1) r)) = 1
    dsimp [msgStepWith]
    rw [phaseIndexFromBits_apply, hSu_r, hSu_tau, Pi.single_eq_same,
      Pi.single_eq_of_ne hne, zero_add, zero_add]
    rfl
  · change phaseIndexFromBits
      ((msgStepWith r (msgStepWith r u)) r,
       (msgStepWith r (msgStepWith r u)) (twoCyclicPerm (n + 1) r)) = 2
    rw [msgStepWith_two r hr, phaseIndexFromBits_apply, Pi.add_apply, Pi.add_apply,
      hu0, hu1, Pi.single_eq_of_ne hne.symm, Pi.single_eq_same, zero_add, zero_add]
    rfl
  · change phaseIndexFromBits
      ((msgStepWith r (msgStepWith r (msgStepWith r u))) r,
       (msgStepWith r (msgStepWith r (msgStepWith r u))) (twoCyclicPerm (n + 1) r)) = 3
    rw [msgStepWith_three r hr, phaseIndexFromBits_apply, Pi.add_apply, Pi.add_apply,
      Pi.add_apply, Pi.add_apply, hSu_r, hSu_tau, Pi.single_eq_of_ne hne.symm,
      Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_of_ne hne]
    rfl

private lemma msgStepWith_resolve_eq {n : ℕ} (r : Fin (2 ^ (n + 2))) (hr : r.val % 2 = 0)
    (u : Fin (2 ^ (n + 2)) → ZMod 2) (hu0 : u r = 0) (m : Fin 4)
    {i : Fin (2 ^ (n + 2))} (hir : i ≠ r) (hitau : i ≠ twoCyclicPerm (n + 1) r) :
    resolveMessageAmbiguity
      ((msgStepWith r)^[m.val] u) (((msgStepWith r)^[m.val] u) r) i = u i := by
  have hne : twoCyclicPerm (n + 1) r ≠ r := fun h ↦ by
    have hv := congrArg Fin.val h
    rw [twoCyclicPerm_val, ite_eq_left_iff.mpr (fun h0 ↦ absurd hr h0)] at hv
    omega
  have htau_odd : (twoCyclicPerm (n + 1) r).val % 2 = 1 := by
    rw [twoCyclicPerm_val, ite_eq_left_iff.mpr (fun h ↦ absurd hr h)]
    omega
  have hSu_r : (u ᵥ* polarScrambleFull (n + 1)) r = 0 := by
    rw [vecMul_polarScrambleFull_even u r hr, hu0]
  fin_cases m
  · simp [hu0]
  · change resolveMessageAmbiguity (msgStepWith r u) ((msgStepWith r u) r) i = u i
    have hr1 : (msgStepWith r u) r = 1 := by
      dsimp [msgStepWith]
      rw [hSu_r, Pi.single_eq_same, zero_add]
    rw [hr1, resolveMessageAmbiguity_one]
    dsimp [msgStepWith]
    rw [Matrix.add_vecMul, Matrix.vecMul_vecMul, polarScrambleFull_mul_self, Matrix.vecMul_one,
      pi_single_even_vecMul_polarScrambleFull r hr, Pi.add_apply, Pi.add_apply,
      Pi.single_eq_of_ne hir, Pi.single_eq_of_ne hitau, add_zero, add_zero]
  · change resolveMessageAmbiguity (msgStepWith r (msgStepWith r u))
      ((msgStepWith r (msgStepWith r u)) r) i = u i
    rw [msgStepWith_two r hr, resolveMessageAmbiguity_apply]
    split_ifs with h
    · rw [Pi.add_apply, Pi.single_eq_of_ne hitau, add_zero]
    · exfalso
      apply h
      rw [Pi.add_apply, hu0, Pi.single_eq_of_ne hne.symm, add_zero]
  · change resolveMessageAmbiguity (msgStepWith r (msgStepWith r (msgStepWith r u)))
      ((msgStepWith r (msgStepWith r (msgStepWith r u))) r) i = u i
    rw [msgStepWith_three r hr, resolveMessageAmbiguity_apply]
    split_ifs with h
    · exfalso
      rw [Pi.add_apply, Pi.add_apply, hSu_r, Pi.single_eq_of_ne hne.symm,
        Pi.single_eq_same, zero_add, zero_add] at h
      exact absurd h (by decide)
    · rw [Matrix.add_vecMul, Matrix.add_vecMul, Matrix.vecMul_vecMul, polarScrambleFull_mul_self,
        Matrix.vecMul_one, pi_single_odd_vecMul_polarScrambleFull _ htau_odd,
        pi_single_even_vecMul_polarScrambleFull r hr, Pi.add_apply, Pi.add_apply,
        Pi.add_apply, Pi.single_eq_of_ne hitau, Pi.single_eq_of_ne hir,
        add_zero, add_zero, add_zero]

/-! ### Main Joint Phase-Equivariance and Ambiguity-Resolution Theorems -/

private lemma complex_exp_neg_I_mul_nat_pi_div_two (m : ℕ) :
    Complex.exp (-Complex.I * (((m : ℕ) : ℝ) * (Real.pi / 2))) =
      (Complex.exp (-Complex.I * (Real.pi / 2))) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have harg :
        -Complex.I * (((m + 1 : ℕ) : ℂ) * ((Real.pi : ℂ) / 2)) =
          -Complex.I * (((m : ℕ) : ℂ) * ((Real.pi : ℂ) / 2)) +
            -Complex.I * ((Real.pi : ℂ) / 2) := by
      push_cast
      ring
    simp only [Complex.ofReal_natCast] at ih ⊢
    rw [harg, Complex.exp_add, ih, pow_succ]

private lemma pi_single_vecMul_polarMatrix {n : ℕ} (r : Fin (2 ^ n)) :
    Pi.single r (1 : ZMod 2) ᵥ* polarMatrix n = fun j ↦ polarMatrix n r j := by
  ext j
  simp [Matrix.vecMul, dotProduct, Pi.single_apply]

/-- A single QPSK message-domain quarter-turn step rotates the QPSK-mapped polar codeword by
$e^{-j\pi/2}$. -/
theorem qpskMsgStep_one_map {n : ℕ} (u : Fin (2 ^ (n + 2)) → ZMod 2) (i : Fin (2 ^ (n + 1))) :
    qpskMap ((qpskMsgStep u ᵥ* polarMatrix (n + 2)) ∘
        (finCongr (pow_succ' 2 (n + 1))).symm) i =
      qpskMap ((u ᵥ* polarMatrix (n + 2)) ∘
        (finCongr (pow_succ' 2 (n + 1))).symm) i *
        Complex.exp (-Complex.I * (Real.pi / 2)) := by
  rw [qpskMap_mul_exp_neg_pi_div_two]
  congr 1
  ext k
  have hk_lt : k.val < 2 ^ (n + 2) :=
    Nat.lt_of_lt_of_eq k.isLt (pow_succ' 2 (n + 1)).symm
  let k' : Fin (2 ^ (n + 2)) := ⟨k.val, hk_lt⟩
  have hcode :
      (qpskMsgStep u ᵥ* polarMatrix (n + 2)) k' =
        ((u ᵥ* polarMatrix (n + 2)) ᵥ* twoCyclicMatrix (n + 1)) k' +
          polarMatrix (n + 2)
            ⟨2 ^ (n + 2) - 2, Nat.sub_lt (Nat.two_pow_pos (n + 2)) (by decide)⟩ k' := by
    rw [qpskMsgStep_apply, Matrix.add_vecMul, Pi.add_apply,
      (polarScrambleFull_vecMul_iff (n + 1) u (u ᵥ* polarMatrix (n + 2))).mp rfl,
      pi_single_vecMul_polarMatrix]
  simp only [Function.comp_apply, finCongr_symm, finCongr_apply, qpskRotCodeword_apply]
  have hfin : (Fin.cast (pow_succ' 2 (n + 1)).symm k : Fin (2 ^ (n + 2))) = k' := rfl
  rw [hfin, hcode, vecMul_twoCyclicMatrix, Function.comp_apply, polarMatrix_sub_two_row]
  have hk_bound := k.isLt
  have hk'_val : k'.val = k.val := rfl
  rcases Nat.mod_two_eq_zero_or_one k.val with hk0 | hk1
  · have htau : twoCyclicPerm (n + 1) k' =
        Fin.cast (pow_succ' 2 (n + 1)).symm ⟨k.val + 1, by omega⟩ := by
      ext
      rw [twoCyclicPerm_val]
      change (if k.val % 2 = 0 then k.val + 1 else k.val - 1) = k.val + 1
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk0 h)]
    rw [htau]
    split_ifs <;> exact add_comm _ _
  · have htau : twoCyclicPerm (n + 1) k' =
        Fin.cast (pow_succ' 2 (n + 1)).symm ⟨k.val - 1, by omega⟩ := by
      ext
      rw [twoCyclicPerm_val]
      change (if k.val % 2 = 0 then k.val + 1 else k.val - 1) = k.val - 1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    rw [htau]
    split_ifs <;> first | exact add_zero _ | (rw [hk'_val] at *; omega)

/-- **Main QPSK Joint Equivariance Theorem**: Applying $m \in \{0, 1, 2, 3\}$ quarter-turn steps
in the message domain rotates the QPSK-mapped polar codeword by $e^{-j m \pi / 2}$. -/
theorem qpskMsgStep_iterate_map {n : ℕ} (m : Fin 4) (u : Fin (2 ^ (n + 2)) → ZMod 2)
    (i : Fin (2 ^ (n + 1))) :
    qpskMap (((qpskMsgStep^[m.val] u) ᵥ* polarMatrix (n + 2)) ∘
        (finCongr (pow_succ' 2 (n + 1))).symm) i =
      qpskMap ((u ᵥ* polarMatrix (n + 2)) ∘
        (finCongr (pow_succ' 2 (n + 1))).symm) i *
        Complex.exp (-Complex.I * ((m.val : ℝ) * (Real.pi / 2))) := by
  rw [complex_exp_neg_I_mul_nat_pi_div_two]
  induction m.val with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rw [qpskMsgStep_one_map (qpskMsgStep^[k] u) i]
    rw [ih]
    rw [pow_succ (Complex.exp (-Complex.I * (Real.pi / 2))) k, mul_assoc]

/-- When the transmitter freezes the QPSK rotation bits $\mathbf{u}_{\mathrm{R,QPSK}} = (0, 0)$,
$m \in \{0, 1, 2, 3\}$ quarter-turn rotations produce exact binary quadrant readout
$2 \hat{u}'_{\mathrm{R}, 1} + \hat{u}'_{\mathrm{R}, 0} = m$. -/
theorem qpsk_phaseIndex_readout {n : ℕ} {u : Fin (2 ^ (n + 2)) → ZMod 2}
    (hu : qpskPhaseBits u = (0, 0)) (m : Fin 4) :
    phaseIndexFromBits (qpskPhaseBits (qpskMsgStep^[m.val] u)) = (m.val : ZMod 4) := by
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 := two_pow_add_two_eq_four_mul n
  let r : Fin (2 ^ (n + 2)) := ⟨2 ^ (n + 2) - 2, by omega⟩
  have hr : r.val % 2 = 0 := by dsimp [r]; omega
  have htau : twoCyclicPerm (n + 1) r = ⟨2 ^ (n + 2) - 1, by omega⟩ := by
    ext
    rw [twoCyclicPerm_val, ite_eq_left_iff.mpr (fun h ↦ absurd hr h)]
    dsimp [r]
    omega
  have hu0 : u r = 0 := congrArg Prod.fst hu
  have hu1 : u (twoCyclicPerm (n + 1) r) = 0 := by
    rw [htau]
    exact congrArg Prod.snd hu
  have hstep : (qpskMsgStep : (Fin (2 ^ (n + 2)) → ZMod 2) → _) = msgStepWith r := rfl
  rw [hstep]
  have hread := msgStepWith_phaseBits r hr u hu0 hu1 m
  simpa [qpskPhaseBits_apply, r, htau] using hread

/-- Under $\mathbf{u}_{\mathrm{R,QPSK}} = (0, 0)$, applying
$\hat{\mathbf{u}} = \hat{\mathbf{u}}' \tilde{S}^{\hat{u}'_{\mathrm{R}, 0}}$ recovers
every non-rotation coordinate $i \notin \{N-2, N-1\}$ exactly for all $m \in \{0, 1, 2, 3\}$. -/
theorem qpsk_resolveMessageAmbiguity_eq {n : ℕ} {u : Fin (2 ^ (n + 2)) → ZMod 2}
    (hu : qpskPhaseBits u = (0, 0)) (m : Fin 4) {i : Fin (2 ^ (n + 2))}
    (hi2 : i ≠ ⟨2 ^ (n + 2) - 2, Nat.sub_lt (Nat.two_pow_pos (n + 2)) (by decide)⟩)
    (hi1 : i ≠ ⟨2 ^ (n + 2) - 1, Nat.sub_lt (Nat.two_pow_pos (n + 2)) (by decide)⟩) :
    resolveMessageAmbiguity (qpskMsgStep^[m.val] u)
      (qpskPhaseBits (qpskMsgStep^[m.val] u)).1 i = u i := by
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 := two_pow_add_two_eq_four_mul n
  let r : Fin (2 ^ (n + 2)) := ⟨2 ^ (n + 2) - 2, by omega⟩
  have hr : r.val % 2 = 0 := by dsimp [r]; omega
  have htau : twoCyclicPerm (n + 1) r = ⟨2 ^ (n + 2) - 1, by omega⟩ := by
    ext
    rw [twoCyclicPerm_val, ite_eq_left_iff.mpr (fun h ↦ absurd hr h)]
    dsimp [r]
    omega
  have hu0 : u r = 0 := congrArg Prod.fst hu
  have hstep : (qpskMsgStep : (Fin (2 ^ (n + 2)) → ZMod 2) → _) = msgStepWith r := rfl
  rw [hstep]
  exact msgStepWith_resolve_eq r hr u hu0 m hi2 (htau ▸ hi1)

/-- A single 16-QAM message-domain quarter-turn step rotates the 16-QAM-mapped polar codeword by
$e^{-j\pi/2}$. -/
theorem qam16MsgStep_one_map {n : ℕ} (u : Fin (2 ^ (n + 2)) → ZMod 2) (i : Fin (2 ^ n)) :
    qam16Map ((qam16MsgStep u ᵥ* polarMatrix (n + 2)) ∘
        (finCongr (two_pow_add_two_eq_four_mul n)).symm) i =
      qam16Map ((u ᵥ* polarMatrix (n + 2)) ∘
        (finCongr (two_pow_add_two_eq_four_mul n)).symm) i *
        Complex.exp (-Complex.I * (Real.pi / 2)) := by
  rw [qam16Map_mul_exp_neg_pi_div_two]
  congr 1
  ext k
  have hk_lt : k.val < 2 ^ (n + 2) :=
    Nat.lt_of_lt_of_eq k.isLt (two_pow_add_two_eq_four_mul n).symm
  let k' : Fin (2 ^ (n + 2)) := ⟨k.val, hk_lt⟩
  have hcode :
      (qam16MsgStep u ᵥ* polarMatrix (n + 2)) k' =
        ((u ᵥ* polarMatrix (n + 2)) ᵥ* twoCyclicMatrix (n + 1)) k' +
          polarMatrix (n + 2)
            ⟨2 ^ (n + 2) - 4, Nat.sub_lt (Nat.two_pow_pos (n + 2)) (by decide)⟩ k' := by
    rw [qam16MsgStep_apply, Matrix.add_vecMul, Pi.add_apply,
      (polarScrambleFull_vecMul_iff (n + 1) u (u ᵥ* polarMatrix (n + 2))).mp rfl,
      pi_single_vecMul_polarMatrix]
  simp only [Function.comp_apply, finCongr_symm, finCongr_apply, qam16RotCodeword_apply]
  have hfin :
      (Fin.cast (two_pow_add_two_eq_four_mul n).symm k : Fin (2 ^ (n + 2))) = k' := rfl
  rw [hfin, hcode, vecMul_twoCyclicMatrix, Function.comp_apply, polarMatrix_sub_four_row]
  have hk_bound := k.isLt
  have hk'_val : k'.val = k.val := rfl
  have hmod4 : k.val % 4 = 0 ∨ k.val % 4 = 1 ∨ k.val % 4 = 2 ∨ k.val % 4 = 3 := by omega
  rcases hmod4 with h0 | h1 | h2 | h3
  · have htau : twoCyclicPerm (n + 1) k' =
        Fin.cast (two_pow_add_two_eq_four_mul n).symm ⟨k.val + 1, by omega⟩ := by
      ext
      rw [twoCyclicPerm_val]
      change (if k.val % 2 = 0 then k.val + 1 else k.val - 1) = k.val + 1
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
    rw [htau]
    split_ifs <;> exact add_comm _ _
  · have htau : twoCyclicPerm (n + 1) k' =
        Fin.cast (two_pow_add_two_eq_four_mul n).symm ⟨k.val - 1, by omega⟩ := by
      ext
      rw [twoCyclicPerm_val]
      change (if k.val % 2 = 0 then k.val + 1 else k.val - 1) = k.val - 1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    rw [htau]
    split_ifs <;> first | exact add_zero _ | (rw [hk'_val] at *; omega)
  · have htau : twoCyclicPerm (n + 1) k' =
        Fin.cast (two_pow_add_two_eq_four_mul n).symm ⟨k.val + 1, by omega⟩ := by
      ext
      rw [twoCyclicPerm_val]
      change (if k.val % 2 = 0 then k.val + 1 else k.val - 1) = k.val + 1
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
    rw [htau]
    split_ifs <;> first | exact add_zero _ | (rw [hk'_val] at *; omega)
  · have htau : twoCyclicPerm (n + 1) k' =
        Fin.cast (two_pow_add_two_eq_four_mul n).symm ⟨k.val - 1, by omega⟩ := by
      ext
      rw [twoCyclicPerm_val]
      change (if k.val % 2 = 0 then k.val + 1 else k.val - 1) = k.val - 1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    rw [htau]
    split_ifs <;> first | exact add_zero _ | (rw [hk'_val] at *; omega)

/-- Applying $m \in \{0, 1, 2, 3\}$ quarter-turn steps in the message domain rotates the
16-QAM-mapped polar codeword by $e^{-j m \pi / 2}$. -/
theorem qam16MsgStep_iterate_map {n : ℕ} (m : Fin 4) (u : Fin (2 ^ (n + 2)) → ZMod 2)
    (i : Fin (2 ^ n)) :
    qam16Map (((qam16MsgStep^[m.val] u) ᵥ* polarMatrix (n + 2)) ∘
        (finCongr (two_pow_add_two_eq_four_mul n)).symm) i =
      qam16Map ((u ᵥ* polarMatrix (n + 2)) ∘
        (finCongr (two_pow_add_two_eq_four_mul n)).symm) i *
        Complex.exp (-Complex.I * ((m.val : ℝ) * (Real.pi / 2))) := by
  rw [complex_exp_neg_I_mul_nat_pi_div_two]
  induction m.val with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rw [qam16MsgStep_one_map (qam16MsgStep^[k] u) i]
    rw [ih]
    rw [pow_succ (Complex.exp (-Complex.I * (Real.pi / 2))) k, mul_assoc]

/-- When the transmitter freezes the 16-QAM rotation bits $\mathbf{u}_{\mathrm{R,16-QAM}} = (0, 0)$,
$m \in \{0, 1, 2, 3\}$ quarter-turn rotations produce exact binary quadrant readout
$2 \hat{u}'_{\mathrm{R}, 1} + \hat{u}'_{\mathrm{R}, 0} = m$. -/
theorem qam16_phaseIndex_readout {n : ℕ} {u : Fin (2 ^ (n + 2)) → ZMod 2}
    (hu : qam16PhaseBits u = (0, 0)) (m : Fin 4) :
    phaseIndexFromBits (qam16PhaseBits (qam16MsgStep^[m.val] u)) = (m.val : ZMod 4) := by
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 := two_pow_add_two_eq_four_mul n
  let r : Fin (2 ^ (n + 2)) := ⟨2 ^ (n + 2) - 4, by omega⟩
  have hr : r.val % 2 = 0 := by dsimp [r]; omega
  have htau : twoCyclicPerm (n + 1) r = ⟨2 ^ (n + 2) - 3, by omega⟩ := by
    ext
    rw [twoCyclicPerm_val, ite_eq_left_iff.mpr (fun h ↦ absurd hr h)]
    dsimp [r]
    omega
  have hu0 : u r = 0 := congrArg Prod.fst hu
  have hu1 : u (twoCyclicPerm (n + 1) r) = 0 := by
    rw [htau]
    exact congrArg Prod.snd hu
  have hstep : (qam16MsgStep : (Fin (2 ^ (n + 2)) → ZMod 2) → _) = msgStepWith r := rfl
  rw [hstep]
  have hread := msgStepWith_phaseBits r hr u hu0 hu1 m
  simpa [qam16PhaseBits_apply, r, htau] using hread

/-- Under $\mathbf{u}_{\mathrm{R,16-QAM}} = (0, 0)$, applying
$\hat{\mathbf{u}} = \hat{\mathbf{u}}' \tilde{S}^{\hat{u}'_{\mathrm{R}, 0}}$ recovers
every non-rotation coordinate $i \notin \{N-4, N-3\}$ exactly for all $m \in \{0, 1, 2, 3\}$. -/
theorem qam16_resolveMessageAmbiguity_eq {n : ℕ} {u : Fin (2 ^ (n + 2)) → ZMod 2}
    (hu : qam16PhaseBits u = (0, 0)) (m : Fin 4) {i : Fin (2 ^ (n + 2))}
    (hi4 : i ≠ ⟨2 ^ (n + 2) - 4, Nat.sub_lt (Nat.two_pow_pos (n + 2)) (by decide)⟩)
    (hi3 : i ≠ ⟨2 ^ (n + 2) - 3, Nat.sub_lt (Nat.two_pow_pos (n + 2)) (by decide)⟩) :
    resolveMessageAmbiguity (qam16MsgStep^[m.val] u)
      (qam16PhaseBits (qam16MsgStep^[m.val] u)).1 i = u i := by
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 := two_pow_add_two_eq_four_mul n
  let r : Fin (2 ^ (n + 2)) := ⟨2 ^ (n + 2) - 4, by omega⟩
  have hr : r.val % 2 = 0 := by dsimp [r]; omega
  have htau : twoCyclicPerm (n + 1) r = ⟨2 ^ (n + 2) - 3, by omega⟩ := by
    ext
    rw [twoCyclicPerm_val, ite_eq_left_iff.mpr (fun h ↦ absurd hr h)]
    dsimp [r]
    omega
  have hu0 : u r = 0 := congrArg Prod.fst hu
  have hstep : (qam16MsgStep : (Fin (2 ^ (n + 2)) → ZMod 2) → _) = msgStepWith r := rfl
  rw [hstep]
  exact msgStepWith_resolve_eq r hr u hu0 m hi4 (htau ▸ hi3)

/-! ### Support Preservation in Enlarged 2-Cyclic Information Sets -/

private lemma vecMul_polarMatrix_mem_polarCode_of_support {n : ℕ}
    {I' : Finset (Fin (2 ^ n))} {w : Fin (2 ^ n) → ZMod 2} (hw : ∀ i ∉ I', w i = 0) :
    w ᵥ* polarMatrix n ∈ polarCode n I' := by
  rw [mem_polarCode_iff]
  refine ⟨fun r : I' ↦ w r.1, ?_⟩
  ext j
  simp only [Matrix.vecMul, dotProduct, polarGeneratorMatrix_apply]
  rw [Finset.sum_coe_sort I' (fun i ↦ w i * polarMatrix n i j)]
  refine Finset.sum_subset (Finset.subset_univ I') fun i _ hi ↦ ?_
  rw [hw i hi, zero_mul]

private lemma vecMul_polarScrambleFull_support {n : ℕ}
    {I' : Finset (Fin (2 ^ (n + 2)))} (hI' : IsTwoCyclicInfoSet (n + 1) I')
    {u : Fin (2 ^ (n + 2)) → ZMod 2} (hu : ∀ i ∉ I', u i = 0) :
    ∀ i ∉ I', (u ᵥ* polarScrambleFull (n + 1)) i = 0 := by
  intro i hi
  rcases Nat.mod_two_eq_zero_or_one i.val with hi0 | hi1
  · rw [vecMul_polarScrambleFull_even u i hi0, hu i hi]
  · rw [vecMul_polarScrambleFull_odd u i hi1]
    have htau_even : (twoCyclicPerm (n + 1) i).val % 2 = 0 := by
      rw [twoCyclicPerm_val, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
      omega
    have htau_not : twoCyclicPerm (n + 1) i ∉ I' := by
      intro hmem
      have hback := hI'.twoCyclicPerm_of_even htau_even hmem
      rw [twoCyclicPerm_involutive] at hback
      exact hi hback
    rw [hu _ htau_not, hu i hi, add_zero]

private lemma msgStepWith_iterate_support {n : ℕ}
    {I I' : Finset (Fin (2 ^ (n + 2)))} (hI' : IsTwoCyclicInfoSet (n + 1) I')
    (hsub : I ⊆ I') {r : Fin (2 ^ (n + 2))} (hrI' : r ∈ I')
    {u : Fin (2 ^ (n + 2)) → ZMod 2} (hu : ∀ i ∉ I, u i = 0) (m : ℕ) :
    ∀ i ∉ I', ((msgStepWith r)^[m] u) i = 0 := by
  induction m with
  | zero =>
    intro i hi
    exact hu i fun hmem ↦ hi (hsub hmem)
  | succ m ih =>
    intro i hi
    rw [Function.iterate_succ_apply']
    dsimp [msgStepWith]
    have hne : i ≠ r := fun h ↦ hi (h ▸ hrI')
    simp [vecMul_polarScrambleFull_support hI' ih i hi, hne]

/-- If $\mathcal{I}' \supseteq \mathcal{I} \cup \{N-2, N-1\}$ is 2-cyclic and $\mathbf{u}$
vanishes outside $\mathcal{I}$, then every quarter-turn rotated message $\mathbf{u}^{(m)}$
vanishes outside $\mathcal{I}'$. -/
theorem qpskMsgStep_iterate_support {n : ℕ}
    {I I' : Finset (Fin (2 ^ (n + 2)))} (hI' : IsTwoCyclicInfoSet (n + 1) I')
    (hsub : I ⊆ I')
    (hrI' : ⟨2 ^ (n + 2) - 2, Nat.sub_lt (Nat.two_pow_pos (n + 2)) (by decide)⟩ ∈ I')
    {u : Fin (2 ^ (n + 2)) → ZMod 2} (hu : ∀ i ∉ I, u i = 0) (m : ℕ) :
    ∀ i ∉ I', (qpskMsgStep^[m] u) i = 0 :=
  msgStepWith_iterate_support hI' hsub hrI' hu m

/-- Every quarter-turn-rotated QPSK codeword lies in the enlarged polar code
$\mathcal{C}(N, \mathcal{I}')$. -/
theorem qpskMsgStep_iterate_mem_polarCode {n : ℕ}
    {I I' : Finset (Fin (2 ^ (n + 2)))} (hI' : IsTwoCyclicInfoSet (n + 1) I')
    (hsub : I ⊆ I')
    (hrI' : ⟨2 ^ (n + 2) - 2, Nat.sub_lt (Nat.two_pow_pos (n + 2)) (by decide)⟩ ∈ I')
    {u : Fin (2 ^ (n + 2)) → ZMod 2} (hu : ∀ i ∉ I, u i = 0) (m : ℕ) :
    (qpskMsgStep^[m] u) ᵥ* polarMatrix (n + 2) ∈ polarCode (n + 2) I' :=
  vecMul_polarMatrix_mem_polarCode_of_support
    (qpskMsgStep_iterate_support hI' hsub hrI' hu m)

/-- If $\mathcal{I}' \supseteq \mathcal{I} \cup \{N-4, N-3\}$ is 2-cyclic and $\mathbf{u}$
vanishes outside $\mathcal{I}$, then every quarter-turn rotated message $\mathbf{u}^{(m)}$
vanishes outside $\mathcal{I}'$. -/
theorem qam16MsgStep_iterate_support {n : ℕ}
    {I I' : Finset (Fin (2 ^ (n + 2)))} (hI' : IsTwoCyclicInfoSet (n + 1) I')
    (hsub : I ⊆ I')
    (hrI' : ⟨2 ^ (n + 2) - 4, Nat.sub_lt (Nat.two_pow_pos (n + 2)) (by decide)⟩ ∈ I')
    {u : Fin (2 ^ (n + 2)) → ZMod 2} (hu : ∀ i ∉ I, u i = 0) (m : ℕ) :
    ∀ i ∉ I', (qam16MsgStep^[m] u) i = 0 :=
  msgStepWith_iterate_support hI' hsub hrI' hu m

/-- Every quarter-turn-rotated 16-QAM codeword lies in the enlarged polar code
$\mathcal{C}(N, \mathcal{I}')$. -/
theorem qam16MsgStep_iterate_mem_polarCode {n : ℕ}
    {I I' : Finset (Fin (2 ^ (n + 2)))} (hI' : IsTwoCyclicInfoSet (n + 1) I')
    (hsub : I ⊆ I')
    (hrI' : ⟨2 ^ (n + 2) - 4, Nat.sub_lt (Nat.two_pow_pos (n + 2)) (by decide)⟩ ∈ I')
    {u : Fin (2 ^ (n + 2)) → ZMod 2} (hu : ∀ i ∉ I, u i = 0) (m : ℕ) :
    (qam16MsgStep^[m] u) ᵥ* polarMatrix (n + 2) ∈ polarCode (n + 2) I' :=
  vecMul_polarMatrix_mem_polarCode_of_support
    (qam16MsgStep_iterate_support hI' hsub hrI' hu m)

/-! ### BPSK $\pi$-Rotation Remark (`main.tex:317`) -/

/-- One half-turn ($\pi$) step in the BPSK message domain with $\mathcal{R} = \{N-1\}$:
$\mathbf{u} \mapsto \mathbf{u} + \mathbf{e}_{N-1}$ (`main.tex:317`). -/
def bpskMsgStep {n : ℕ} (u : Fin (2 ^ (n + 1)) → ZMod 2) : Fin (2 ^ (n + 1)) → ZMod 2 :=
  u + Pi.single ⟨2 ^ (n + 1) - 1, Nat.sub_lt (Nat.two_pow_pos (n + 1)) Nat.one_pos⟩ 1

theorem bpskMsgStep_def {n : ℕ} :
    (bpskMsgStep : (Fin (2 ^ (n + 1)) → ZMod 2) → Fin (2 ^ (n + 1)) → ZMod 2) =
      fun u ↦ u +
        Pi.single ⟨2 ^ (n + 1) - 1, Nat.sub_lt (Nat.two_pow_pos (n + 1)) Nat.one_pos⟩ 1 := by
  unfold bpskMsgStep
  rfl

@[simp]
theorem bpskMsgStep_apply {n : ℕ} (u : Fin (2 ^ (n + 1)) → ZMod 2) :
    bpskMsgStep u = u +
      Pi.single ⟨2 ^ (n + 1) - 1, Nat.sub_lt (Nat.two_pow_pos (n + 1)) Nat.one_pos⟩ 1 := by
  unfold bpskMsgStep
  rfl

/-- **BPSK Remark (`main.tex:317`)**: With $\mathcal{R} = \{N-1\}$ and $u_{N-1} = 0$,
$m \in \{0, 1\}$ half-turn rotations flip all coded bits when $m = 1$, read out
$u'_{N-1} = m$, and leave every information/frozen coordinate $i \ne N-1$ unchanged without
requiring any scrambling matrix. -/
theorem bpsk_phase_readout_and_invariant {n : ℕ} {u : Fin (2 ^ (n + 1)) → ZMod 2}
    (hu : u ⟨2 ^ (n + 1) - 1, Nat.sub_lt (Nat.two_pow_pos (n + 1)) Nat.one_pos⟩ = 0)
    (m : Fin 2) :
    ((bpskMsgStep^[m.val] u) ᵥ* polarMatrix (n + 1) =
      (u ᵥ* polarMatrix (n + 1)) + (if m = 0 then 0 else fun _ ↦ 1)) ∧
    ((bpskMsgStep^[m.val] u)
      ⟨2 ^ (n + 1) - 1, Nat.sub_lt (Nat.two_pow_pos (n + 1)) Nat.one_pos⟩ =
        (m.val : ZMod 2)) ∧
    (∀ i ≠ ⟨2 ^ (n + 1) - 1, Nat.sub_lt (Nat.two_pow_pos (n + 1)) Nat.one_pos⟩,
      (bpskMsgStep^[m.val] u) i = u i) := by
  rcases m with ⟨_ | _ | m, hm⟩
  · simp [hu]
  · refine ⟨?_, ?_, ?_⟩
    · ext j
      rw [Function.iterate_one, bpskMsgStep_apply, Matrix.add_vecMul, Pi.add_apply,
        pi_single_vecMul_polarMatrix]
      dsimp only
      rw [polarMatrix_last_row]
      simp
    · simp [hu]
    · intro i hi
      simp [hi]
  · omega

/-! ### List and Ensemble Decoding without Blind Phase Estimation -/

/-- Candidate fine phase hypothesis $\hat{\phi}_{\mathrm{f}, l} = -\frac{l \pi}{2 L}$
($l \in \{0, \dots, L-1\}$) initializing the $L$ branches of the list or ensemble polar
decoder without blind phase estimation (`fig/block_diagram_rscl.tex`). -/
noncomputable def listPhaseHypothesis (L : ℕ) (l : Fin L) : ℝ :=
  -((l.val : ℝ) * Real.pi / (2 * (L : ℝ)))

theorem listPhaseHypothesis_def (L : ℕ) :
    listPhaseHypothesis L = fun l : Fin L ↦ -((l.val : ℝ) * Real.pi / (2 * (L : ℝ))) := by
  unfold listPhaseHypothesis
  rfl

@[simp]
theorem listPhaseHypothesis_apply (L : ℕ) (l : Fin L) :
    listPhaseHypothesis L l = -((l.val : ℝ) * Real.pi / (2 * (L : ℝ))) := by
  unfold listPhaseHypothesis
  rfl

/-- Adjacent hypotheses on the $L$-point phase grid are separated by $\frac{\pi}{2L}$. -/
theorem listPhaseHypothesis_step {L l : ℕ} (hl : l + 1 < L) :
    listPhaseHypothesis L ⟨l, by omega⟩ - listPhaseHypothesis L ⟨l + 1, hl⟩ =
      Real.pi / (2 * (L : ℝ)) := by
  simp only [listPhaseHypothesis_apply, Nat.cast_add, Nat.cast_one]
  ring

/-- For any fine phase offset $\phi_{\mathrm{f}} \in [0, \pi/2)$ and list size $L > 0$, at
least one hypothesis $\hat{\phi}_{\mathrm{f}, l}$ aligns $\phi_{\mathrm{f}}$ within
$\frac{\pi}{2L}$. -/
theorem exists_listPhaseHypothesis_near {L : ℕ} (hL : 0 < L)
    {ϕf : ℝ} (hϕf : ϕf ∈ Set.Ico 0 (Real.pi / 2)) :
    ∃ l : Fin L, |ϕf + listPhaseHypothesis L l| ≤ Real.pi / (2 * (L : ℝ)) := by
  have hLR : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  set Δ : ℝ := Real.pi / (2 * (L : ℝ))
  have hΔ : 0 < Δ := by positivity
  set k : ℕ := ⌊ϕf / Δ⌋₊
  have hk_lt : k < L := by
    rw [Nat.floor_lt (div_nonneg hϕf.1 hΔ.le), div_lt_iff₀ hΔ]
    have hLΔ : (L : ℝ) * Δ = Real.pi / 2 := by
      dsimp [Δ]
      field_simp
    linarith [hϕf.2]
  refine ⟨⟨k, hk_lt⟩, ?_⟩
  have hk_le : (k : ℝ) * Δ ≤ ϕf := by
    have hfl : (k : ℝ) ≤ ϕf / Δ := Nat.floor_le (div_nonneg hϕf.1 hΔ.le)
    exact (le_div_iff₀ hΔ).mp hfl
  have hk_gt : ϕf < ((k : ℝ) + 1) * Δ := by
    have hfl : ϕf / Δ < (k : ℝ) + 1 := Nat.lt_floor_add_one (ϕf / Δ)
    exact (div_lt_iff₀ hΔ).mp hfl
  have hdiff_eq : ϕf + listPhaseHypothesis L ⟨k, hk_lt⟩ = ϕf - (k : ℝ) * Δ := by
    rw [listPhaseHypothesis_apply]
    dsimp [Δ]
    ring
  rw [hdiff_eq, abs_of_nonneg (by linarith)]
  linarith

/-- A candidate decoded message vector $\hat{\mathbf{u}}'$ paired with its path metric
$\mathrm{PM}$ in a polar list or ensemble decoder (`fig/block_diagram_rscl.tex`). -/
structure ListCandidate (N : ℕ) where
  /-- Decoded binary message vector of length $N$. -/
  uHat : Fin N → ZMod 2
  /-- Decoder path metric $\mathrm{PM}$ (smaller values indicate higher likelihood). -/
  pathMetric : ℝ

/-- Resolves the fourfold quadrant ambiguity on a list-decoder candidate $\hat{\mathbf{u}}'$
using its rotation-discriminating bit $\hat{u}'_{\mathrm{R}, 0}$ before outer CRC verification
(`main.tex:326, 330`, `fig/block_diagram_rscl.tex`). -/
def resolveListCandidate {n : ℕ} (isQam16 : Bool)
    (c : ListCandidate (2 ^ (n + 2))) : ListCandidate (2 ^ (n + 2)) :=
  let uR0 := if isQam16 then (qam16PhaseBits c.uHat).1 else (qpskPhaseBits c.uHat).1
  { uHat := resolveMessageAmbiguity c.uHat uR0, pathMetric := c.pathMetric }

theorem resolveListCandidate_def {n : ℕ} :
    (resolveListCandidate :
      Bool → ListCandidate (2 ^ (n + 2)) → ListCandidate (2 ^ (n + 2))) =
      fun isQam16 c ↦
        let uR0 := if isQam16 then (qam16PhaseBits c.uHat).1 else (qpskPhaseBits c.uHat).1
        { uHat := resolveMessageAmbiguity c.uHat uR0, pathMetric := c.pathMetric } := by
  unfold resolveListCandidate
  rfl

@[simp]
theorem resolveListCandidate_apply {n : ℕ} (isQam16 : Bool)
    (c : ListCandidate (2 ^ (n + 2))) :
    resolveListCandidate isQam16 c =
      { uHat := resolveMessageAmbiguity c.uHat
          (if isQam16 then (qam16PhaseBits c.uHat).1 else (qpskPhaseBits c.uHat).1),
        pathMetric := c.pathMetric } := by
  unfold resolveListCandidate
  rfl

/-- Filters resolved candidates by outer CRC subcode membership `uHat ∈ crcSubcode` and
selects one with minimum `pathMetric` (`fig/block_diagram_rscl.tex`). -/
@[expose] noncomputable def selectBestListCandidate {N : ℕ}
    (crcSubcode : TauCeti.LinearCode (ZMod 2) (Fin N)) :
    List (ListCandidate N) → Option (ListCandidate N)
  | [] => none
  | c :: cs => by
    classical
    exact if c.uHat ∈ crcSubcode then
      match selectBestListCandidate crcSubcode cs with
      | none => some c
      | some best => some (if c.pathMetric ≤ best.pathMetric then c else best)
    else
      selectBestListCandidate crcSubcode cs

@[simp]
theorem selectBestListCandidate_nil {N : ℕ}
    (crcSubcode : TauCeti.LinearCode (ZMod 2) (Fin N)) :
    selectBestListCandidate crcSubcode [] = none := by
  unfold selectBestListCandidate
  rfl

theorem selectBestListCandidate_cons {N : ℕ}
    (crcSubcode : TauCeti.LinearCode (ZMod 2) (Fin N))
    (c : ListCandidate N) (cs : List (ListCandidate N)) :
    selectBestListCandidate crcSubcode (c :: cs) =
      (by
        classical
        exact if c.uHat ∈ crcSubcode then
          match selectBestListCandidate crcSubcode cs with
          | none => some c
          | some best => some (if c.pathMetric ≤ best.pathMetric then c else best)
        else
          selectBestListCandidate crcSubcode cs) :=
  rfl

/-- `selectBestListCandidate` returns `none` iff no candidate lies in `crcSubcode`. -/
theorem selectBestListCandidate_eq_none_iff {N : ℕ}
    (crcSubcode : TauCeti.LinearCode (ZMod 2) (Fin N))
    (candidates : List (ListCandidate N)) :
    selectBestListCandidate crcSubcode candidates = none ↔
      ∀ c ∈ candidates, c.uHat ∉ crcSubcode := by
  induction candidates with
  | nil => simp
  | cons c cs ih =>
    unfold selectBestListCandidate
    split_ifs with hmem
    · cases selectBestListCandidate crcSubcode cs with
      | none => simp [hmem]
      | some best => simp [hmem]
    · rw [ih]
      simp [hmem]

/-- Any candidate returned by `selectBestListCandidate` belongs to `candidates`, satisfies the
outer CRC check, and achieves the minimum path metric among valid candidates. -/
theorem selectBestListCandidate_mem {N : ℕ}
    {crcSubcode : TauCeti.LinearCode (ZMod 2) (Fin N)}
    {candidates : List (ListCandidate N)} {best : ListCandidate N}
    (h : selectBestListCandidate crcSubcode candidates = some best) :
    best ∈ candidates ∧ best.uHat ∈ crcSubcode ∧
      ∀ c ∈ candidates, c.uHat ∈ crcSubcode → best.pathMetric ≤ c.pathMetric := by
  induction candidates generalizing best with
  | nil => simp at h
  | cons a cs ih =>
    unfold selectBestListCandidate at h
    split_ifs at h with ha
    · cases hcs : selectBestListCandidate crcSubcode cs with
      | none =>
        rw [hcs] at h
        injection h with hbest
        subst hbest
        have hnone := (selectBestListCandidate_eq_none_iff crcSubcode cs).mp hcs
        refine ⟨List.mem_cons_self, ha, fun c hc hcrc ↦ ?_⟩
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact le_rfl
        · exact absurd hcrc (hnone c hc')
      | some b =>
        rw [hcs] at h
        injection h with hite
        obtain ⟨hb_mem, hb_crc, hb_min⟩ := ih hcs
        split_ifs at hite with hle
        · subst hite
          refine ⟨List.mem_cons_self, ha, fun c hc hcrc ↦ ?_⟩
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact le_rfl
          · exact hle.trans (hb_min c hc' hcrc)
        · subst hite
          refine ⟨List.mem_cons_of_mem a hb_mem, hb_crc, fun c hc hcrc ↦ ?_⟩
          rcases List.mem_cons.mp hc with rfl | hc'
          · linarith
          · exact hb_min c hc' hcrc
    · obtain ⟨hb_mem, hb_crc, hb_min⟩ := ih h
      refine ⟨List.mem_cons_of_mem a hb_mem, hb_crc, fun c hc hcrc ↦ ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact absurd hcrc ha
      · exact hb_min c hc' hcrc

/-- **Outer CRC Check Ordering Theorem (`main.tex:326`)**: Concrete $N = 4$ ($n = 0$, QPSK with
$\mathcal{I} = \{0, 1\}$, $\mathcal{R} = \{2, 3\}$) example of a linear outer CRC code
$\mathcal{C}_{\mathrm{CRC}} = \{\mathbf{v} \in \mathbb{F}_2^4 : v_1 = 0\}$ where a
$\pi/2$-rotated valid codeword $\hat{\mathbf{u}}' = \mathbf{u}_0 \tilde{S} + \mathbf{e}_2$
fails $\hat{\mathbf{u}}' \in \mathcal{C}_{\mathrm{CRC}}$, whereas resolving the phase ambiguity
first produces $\hat{\mathbf{u}} \in \mathcal{C}_{\mathrm{CRC}}$. -/
theorem crc_check_after_ambiguity_resolution_necessary (pm : ℝ) :
    let crcSubcode : TauCeti.LinearCode (ZMod 2) (Fin 4) :=
      LinearMap.ker (LinearMap.proj (1 : Fin 4))
    let u₀ : Fin 4 → ZMod 2 := ![1, 0, 0, 0]
    let u' : Fin 4 → ZMod 2 := qpskMsgStep (n := 0) u₀
    let c' : ListCandidate 4 := { uHat := u', pathMetric := pm }
    let cResolved : ListCandidate 4 := resolveListCandidate (n := 0) false c'
    u₀ ∈ crcSubcode ∧
      u' ∉ crcSubcode ∧
      cResolved.uHat ∈ crcSubcode ∧
      selectBestListCandidate crcSubcode [c'] = none ∧
      selectBestListCandidate crcSubcode [cResolved] = some cResolved := by
  intro crcSubcode u₀ u' c' cResolved
  have hu₀_mem : u₀ ∈ crcSubcode := by
    change u₀ 1 = 0
    rfl
  have hu'_one : u' ⟨1, by decide⟩ = 1 := by
    change qpskMsgStep (n := 0) u₀ ⟨1, by decide⟩ = 1
    rw [qpskMsgStep_apply]
    decide
  have hu'_not_mem : u' ∉ crcSubcode := by
    intro hmem
    change u' ⟨1, by decide⟩ = 0 at hmem
    rw [hu'_one] at hmem
    exact absurd hmem (by decide)
  have huR0 : (qpskPhaseBits (n := 0) u').1 = 1 := by
    change qpskMsgStep (n := 0) u₀ ⟨2, by decide⟩ = 1
    rw [qpskMsgStep_apply]
    decide
  have hcRes_mem : cResolved.uHat ∈ crcSubcode := by
    change resolveMessageAmbiguity (n := 0) u' (qpskPhaseBits (n := 0) u').1 ⟨1, by decide⟩ = 0
    rw [huR0, resolveMessageAmbiguity_one (n := 0) u',
      vecMul_polarScrambleFull_odd (n := 0) u' ⟨1, by decide⟩ rfl]
    have htau1 : twoCyclicPerm 1 ⟨1, by decide⟩ = ⟨0, by decide⟩ := by decide
    have hu'_zero : u' ⟨0, by decide⟩ = 1 := by
      change qpskMsgStep (n := 0) u₀ ⟨0, by decide⟩ = 1
      rw [qpskMsgStep_apply]
      decide
    rw [htau1, hu'_zero, hu'_one]
    rfl
  refine ⟨hu₀_mem, hu'_not_mem, hcRes_mem, ?_, ?_⟩
  · rw [selectBestListCandidate_eq_none_iff]
    intro c hc
    rw [List.mem_singleton] at hc
    subst hc
    exact hu'_not_mem
  · classical
    unfold selectBestListCandidate
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcRes_mem h), selectBestListCandidate_nil]

end

end Papers.arxiv_2305_01972
