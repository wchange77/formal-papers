/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Tsinias, Constantinos Kitsos,
   "Observability and State Estimation for a Class of Nonlinear Systems", arXiv:1803.08386v1,
   https://arxiv.org/abs/1803.08386. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1803_08386.HybridObserverFlow

/-!
# Hybrid Observer Convergence Proof (Proposition 4.1)

Convergence proof for the impulsive hybrid observer (`proposition_4_1`, equations (4.4)–(4.9))
of Section IV in Tsinias–Kitsos (`arXiv:1803.08386v1`), built on the global Lipschitz condition,
canonical Carathéodory flow `closedLoopFlow`, and Gronwall estimates in `HybridObserverFlow.lean`.

## Main declarations

* `proposition_4_1`: Proposition 4.1 (equations (4.4)–(4.9)), establishing an $h$-independent,
  a.e.-invariant initial-state estimator sequence `ξ_ν(t₀, y, u) → x₀` together with global
  asymptotic state estimation `lim_{t → ∞} ‖x̂(t) - x(t)‖ = 0` for every sampling step `h > t₀`.

## Source correspondence

* `Observability_and_State_Estimation_for_a_Class_of_Nonlinear_Systems.tex` (`arXiv:1803.08386v1`):
  Section IV, Proposition 4.1 and equations (4.4)–(4.9).

## Formalization Notes

* The proof of Proposition 4.1 (line 477) defines $C_\nu := (\exp h C)^{\nu + 1}$ using only the
  global Lipschitz constant $C$ of $f$ in (4.1) without accounting for the linear growth of
  $A(t, y(t), u(t))$ on $[t_0, t_0 + (\nu + 1)\sigma]$ (`unboundedA_superexponential_growth` in
  `Counterexamples.lean`). By local uniform essential boundedness in `IsCaratheodoryRegular`, the
  bounded-horizon essential bound of $\|A(t, y(t), u(t))\|$ on $[t_0, t_0 + (\nu + 1)^2]$ still
  yields the contraction schedule and Proposition 4.1 as stated.
* Equations (4.7) and (4.9) (lines 487–498) write $\xi_0$ in (4.9) instead of the diagonal
  initial-state estimate $\xi_\nu = z_\nu(t_\nu)$ from (4.7).
-/

public section

open Filter Function MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_1803_08386

attribute [local instance] Matrix.instL2OpNormedAddCommGroup Matrix.instL2OpNormedRing
  Matrix.instL2OpNormedSpace Matrix.instL2OpNormedAlgebra

/-! ### Contraction Schedule and Proposition 4.1 (eqs. 4.4–4.9) -/

section HybridConvergence

private noncomputable def hybridCSeq (Bbar : ℕ → ℝ) (C : ℝ) (ν : ℕ) : ℝ :=
  Real.exp ((Bbar ν + C) * ((ν + 1 : ℕ) : ℝ) ^ 2)

private noncomputable def hybridEllSeq (Bbar : ℕ → ℝ) (C : ℝ) (ν : ℕ) : ℝ :=
  (1 / 2 : ℝ) / (hybridCSeq Bbar C (ν + 1) * ((ν : ℝ) + 1))

private lemma hybridCSeq_gt_one {Bbar : ℕ → ℝ} {C : ℝ}
    (hB : ∀ ν, 0 < Bbar ν) (hC : 0 < C) (ν : ℕ) :
    1 < hybridCSeq Bbar C ν :=
  Real.one_lt_exp_iff.mpr (mul_pos (add_pos (hB ν) hC) (by positivity))

private lemma hybridCSeq_pos (Bbar : ℕ → ℝ) (C : ℝ) (ν : ℕ) : 0 < hybridCSeq Bbar C ν :=
  Real.exp_pos _

private lemma hybridCSeq_mono {Bbar : ℕ → ℝ} {C : ℝ}
    (hB : ∀ ν, 0 < Bbar ν) (hB_mono : Monotone Bbar) (hC : 0 < C) :
    Monotone (hybridCSeq Bbar C) := by
  refine monotone_nat_of_le_succ fun ν ↦ Real.exp_le_exp.mpr ?_
  have hK : Bbar ν + C ≤ Bbar (ν + 1) + C := add_le_add (hB_mono (Nat.le_succ ν)) le_rfl
  have hK_pos : 0 ≤ Bbar (ν + 1) + C := le_of_lt (add_pos (hB (ν + 1)) hC)
  have hsq : ((ν + 1 : ℕ) : ℝ) ^ 2 ≤ ((ν + 1 + 1 : ℕ) : ℝ) ^ 2 := by
    have hnat : ((ν + 1 : ℕ) : ℝ) ≤ ((ν + 1 + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_succ (ν + 1)
    exact pow_le_pow_left₀ (by positivity) hnat 2
  exact mul_le_mul hK hsq (by positivity) hK_pos

private lemma hybridEllSeq_pos (Bbar : ℕ → ℝ) (C : ℝ) (ν : ℕ) :
    0 < hybridEllSeq Bbar C ν := by
  dsimp only [hybridEllSeq]
  have hC := hybridCSeq_pos Bbar C (ν + 1)
  positivity

private lemma hybridEllSeq_le_half {Bbar : ℕ → ℝ} {C : ℝ}
    (hB : ∀ ν, 0 < Bbar ν) (hC : 0 < C) (ν : ℕ) :
    hybridEllSeq Bbar C ν ≤ 1 / 2 := by
  dsimp only [hybridEllSeq]
  have h1 : 1 ≤ hybridCSeq Bbar C (ν + 1) := le_of_lt (hybridCSeq_gt_one hB hC (ν + 1))
  have h2 : (1 : ℝ) ≤ (ν : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) ν]
  have hden : 1 ≤ hybridCSeq Bbar C (ν + 1) * ((ν : ℝ) + 1) := by nlinarith
  exact div_le_self (by norm_num) hden

private lemma hybridEllSeq_lt_one {Bbar : ℕ → ℝ} {C : ℝ}
    (hB : ∀ ν, 0 < Bbar ν) (hC : 0 < C) (ν : ℕ) :
    hybridEllSeq Bbar C ν < 1 :=
  lt_of_le_of_lt (hybridEllSeq_le_half hB hC ν) (by norm_num)

private lemma hybridEllSeq_anti {Bbar : ℕ → ℝ} {C : ℝ}
    (hB : ∀ ν, 0 < Bbar ν) (hB_mono : Monotone Bbar) (hC : 0 < C) :
    Antitone (hybridEllSeq Bbar C) := by
  refine antitone_nat_of_succ_le fun ν ↦ ?_
  dsimp only [hybridEllSeq]
  have hC1 : 0 < hybridCSeq Bbar C (ν + 1) := hybridCSeq_pos Bbar C (ν + 1)
  have hC2 : 0 < hybridCSeq Bbar C (ν + 1 + 1) := hybridCSeq_pos Bbar C (ν + 1 + 1)
  refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
  have hC_le := hybridCSeq_mono hB hB_mono hC (Nat.le_succ (ν + 1))
  have hlin : (ν : ℝ) + 1 ≤ ((ν + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
  exact mul_le_mul hC_le hlin (by positivity) (le_of_lt hC2)

private lemma hybridEllSeq_le_inv {Bbar : ℕ → ℝ} {C : ℝ}
    (hB : ∀ ν, 0 < Bbar ν) (hC : 0 < C) (ν : ℕ) :
    hybridEllSeq Bbar C ν ≤ 1 / ((ν : ℝ) + 1) := by
  dsimp only [hybridEllSeq]
  have h1 : 1 ≤ hybridCSeq Bbar C (ν + 1) := le_of_lt (hybridCSeq_gt_one hB hC (ν + 1))
  have hC1 : 0 < hybridCSeq Bbar C (ν + 1) := hybridCSeq_pos Bbar C (ν + 1)
  have hden : (ν : ℝ) + 1 ≤ hybridCSeq Bbar C (ν + 1) * ((ν : ℝ) + 1) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) ν]
  calc (1 / 2 : ℝ) / (hybridCSeq Bbar C (ν + 1) * ((ν : ℝ) + 1))
    _ ≤ 1 / (hybridCSeq Bbar C (ν + 1) * ((ν : ℝ) + 1)) :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ 1 / ((ν : ℝ) + 1) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) hden

private lemma hybridEllSeq_mul_hybridCSeq (Bbar : ℕ → ℝ) (C : ℝ) (m : ℕ) :
    hybridEllSeq Bbar C m * hybridCSeq Bbar C (m + 1) = (1 / 2 : ℝ) / ((m : ℝ) + 1) := by
  dsimp only [hybridEllSeq]
  have hC_ne : hybridCSeq Bbar C (m + 1) ≠ 0 := ne_of_gt (hybridCSeq_pos Bbar C (m + 1))
  have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hC_ne, hm_ne]

private lemma hybrid_diag_tendsto {n m k : ℕ}
    {sys : NonlinearControlSystem n m k} (hreg : IsCaratheodoryRegular sys)
    {t₀ τ₀ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ₀ : t₀ ≤ τ₀)
    {y' : ℝ → EuclideanSpace ℝ (Fin k)} {u' : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy' : IsBoundedMeasurableOn y' t₀ τ₀) (hu' : IsBoundedMeasurableOn u' t₀ τ₀)
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hxy' : IsOutputTrajectoryPair sys t₀ τ₀ x₀ u' y' x)
    (hPsi' : ∀ t ∈ Ioc t₀ τ₀, (gramianPsi sys hreg ht₀ ht₀τ₀ hy' hu' t).PosDef)
    {Bbar : ℕ → ℝ} {C : ℝ} (hBbar_pos : ∀ ν, 0 < Bbar ν) (hC : 0 < C)
    (tSeq : ℕ → ℕ → ℝ)
    (htSeq_mem : ∀ i ν, tSeq i ν ∈ Ioc t₀ τ₀)
    (htSeq_anti : ∀ i, Antitone (tSeq i))
    (htSeq_lt_ell : ∀ i ν, tSeq i ν < t₀ + hybridEllSeq Bbar C ν)
    (hcontr : ∀ i ν : ℕ, ∀ d₁ d₂ : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn d₁ (Icc t₀ (tSeq i ν)) → ContinuousOn d₂ (Icc t₀ (tSeq i ν)) →
      supNormOn d₁ t₀ (tSeq i ν) ≤ ((i : ℝ) + 1) * (2 : ℝ) ^ ν →
      supNormOn d₂ t₀ (tSeq i ν) ≤ ((i : ℝ) + 1) * (2 : ℝ) ^ ν →
      supNormOn
        (fun t ↦ fixedPointOp sys hreg ht₀ ht₀τ₀ hy' hu' (tSeq i ν) d₁ t -
          fixedPointOp sys hreg ht₀ ht₀τ₀ hy' hu' (tSeq i ν) d₂ t)
        t₀ (tSeq i ν) ≤ hybridEllSeq Bbar C ν * supNormOn (fun t ↦ d₁ t - d₂ t) t₀ (tSeq i ν)) :
    let zSeq : ℕ → ℕ → ℝ → EuclideanSpace ℝ (Fin n) :=
      fun i ↦ Nat.rec 0 fun ν zPrev ↦
        fixedPointOp sys hreg ht₀ ht₀τ₀ hy' hu' (tSeq i ν) zPrev
    let ξ : ℕ → EuclideanSpace ℝ (Fin n) := fun ν ↦ zSeq ν ν (tSeq ν ν)
    Tendsto ξ atTop (𝓝 x₀) ∧
    ∃ k₀ : ℕ, supNormOn x t₀ τ₀ < (k₀ : ℝ) + 1 ∧
      ∀ ν ≥ k₀ + 1,
        ‖ξ ν - x (tSeq ν ν)‖ ≤ hybridEllSeq Bbar C (ν - 1) * ((k₀ : ℝ) + 1) := by
  dsimp only
  let zSeq : ℕ → ℕ → ℝ → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ Nat.rec 0 fun ν zPrev ↦ fixedPointOp sys hreg ht₀ ht₀τ₀ hy' hu' (tSeq i ν) zPrev
  let ξ : ℕ → EuclideanSpace ℝ (Fin n) := fun ν ↦ zSeq ν ν (tSeq ν ν)
  let prodL : ℕ → ℝ := Nat.rec 1 fun ν acc ↦ acc * hybridEllSeq Bbar C ν
  have hℓ_pos : ∀ ν, 0 < hybridEllSeq Bbar C ν := hybridEllSeq_pos Bbar C
  have hℓ_half : ∀ ν, hybridEllSeq Bbar C ν ≤ 1 / 2 := hybridEllSeq_le_half hBbar_pos hC
  have hprodL_le_one : ∀ ν : ℕ, prodL ν ≤ 1 := by
    intro ν
    induction ν with
    | zero => exact le_rfl
    | succ ν ih =>
        calc prodL ν * hybridEllSeq Bbar C ν
          _ ≤ 1 * (1 / 2) := mul_le_mul ih (hℓ_half ν) (le_of_lt (hℓ_pos ν)) zero_le_one
          _ ≤ 1 := by norm_num
  have hprodL_le_prev : ∀ ν : ℕ, prodL (ν + 1) ≤ hybridEllSeq Bbar C ν := by
    intro ν
    calc prodL ν * hybridEllSeq Bbar C ν
      _ ≤ 1 * hybridEllSeq Bbar C ν :=
          mul_le_mul_of_nonneg_right (hprodL_le_one ν) (le_of_lt (hℓ_pos ν))
      _ = hybridEllSeq Bbar C ν := one_mul _
  have hx_cl := (isOutputTrajectoryPair_def sys t₀ τ₀ x₀ u' y' x ▸ hxy').1
  have hx_props := isClosedLoopTrajectory_def sys t₀ τ₀ x₀ u' y' x ▸ hx_cl
  have hx_cont : ContinuousOn x (Icc t₀ τ₀) := hx_props.2.1
  have hx_init : x t₀ = x₀ := hx_props.2.2.1
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (supNormOn x t₀ τ₀)
  have hx_lt_k₀ : supNormOn x t₀ τ₀ < (k₀ : ℝ) + 1 := by linarith
  have hrow_est : ∀ i ≥ k₀, ∀ ν : ℕ,
      ContinuousOn (zSeq i ν) (Icc t₀ (tSeq i ν)) ∧
      supNormOn (zSeq i ν) t₀ (tSeq i ν) ≤ ((i : ℝ) + 1) * (2 : ℝ) ^ ν ∧
      supNormOn (fun t ↦ zSeq i ν t - x t) t₀ (tSeq i ν) ≤ prodL ν * ((k₀ : ℝ) + 1) := by
    intro i hi ν
    have hx_lt_i : supNormOn x t₀ τ₀ < (i : ℝ) + 1 := by
      have : (k₀ : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hi
      linarith
    have hx_iν : ∀ r : ℕ, supNormOn x t₀ (tSeq i r) ≤ ((i : ℝ) + 1) * (2 : ℝ) ^ r := by
      intro r
      have h1 := supNormOn_mono_right t₀ (tSeq i r) τ₀ hx_cont
        (le_of_lt (htSeq_mem i r).1) (htSeq_mem i r).2
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      nlinarith
    induction ν with
    | zero =>
        have h0_le : supNormOn (fun t ↦ (0 : EuclideanSpace ℝ (Fin n)) - x t) t₀ (tSeq i 0) ≤
            (k₀ : ℝ) + 1 := by
          have heq : supNormOn (fun t ↦ (0 : EuclideanSpace ℝ (Fin n)) - x t) t₀ (tSeq i 0) =
              supNormOn x t₀ (tSeq i 0) := by simp [supNormOn_def]
          rw [heq]
          exact (supNormOn_mono_right t₀ (tSeq i 0) τ₀ hx_cont
            (le_of_lt (htSeq_mem i 0).1) (htSeq_mem i 0).2).trans (le_of_lt hx_lt_k₀)
        refine ⟨continuousOn_const, ?_, ?_⟩
        · dsimp only [zSeq]
          simpa [supNormOn_def] using (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1)
        · dsimp only [zSeq, prodL]
          simpa using h0_le
    | succ ν ih =>
        obtain ⟨hz_cont, hzR, hz_err⟩ := ih
        have hstep_cont_ν : ContinuousOn (zSeq i (ν + 1)) (Icc t₀ (tSeq i ν)) :=
          continuousOn_fixedPointOp sys hreg ht₀ ht₀τ₀ hy' hu'
            (Ioc_subset_Icc_self (htSeq_mem i ν)) hz_cont
        have hle_t : tSeq i (ν + 1) ≤ tSeq i ν := htSeq_anti i (Nat.le_succ ν)
        have hstep_cont : ContinuousOn (zSeq i (ν + 1)) (Icc t₀ (tSeq i (ν + 1))) :=
          hstep_cont_ν.mono (Icc_subset_Icc_right hle_t)
        have hx_cont_ν : ContinuousOn x (Icc t₀ (tSeq i ν)) :=
          hx_cont.mono (Icc_subset_Icc_right (htSeq_mem i ν).2)
        have hx_cont_succ : ContinuousOn x (Icc t₀ (tSeq i (ν + 1))) :=
          hx_cont.mono (Icc_subset_Icc_right (htSeq_mem i (ν + 1)).2)
        have herr_ν : supNormOn (fun t ↦ zSeq i (ν + 1) t - x t) t₀ (tSeq i ν) ≤
            hybridEllSeq Bbar C ν * supNormOn (fun t ↦ zSeq i ν t - x t) t₀ (tSeq i ν) := by
          have hcongr : supNormOn (fun t ↦ zSeq i (ν + 1) t - x t) t₀ (tSeq i ν) =
              supNormOn
                (fun t ↦ fixedPointOp sys hreg ht₀ ht₀τ₀ hy' hu' (tSeq i ν) (zSeq i ν) t -
                  fixedPointOp sys hreg ht₀ ht₀τ₀ hy' hu' (tSeq i ν) x t) t₀ (tSeq i ν) := by
            simp only [supNormOn_def]
            congr 1; ext s
            rw [fixedPointOp_self_eq sys hreg ht₀ ht₀τ₀ hy' hu' hxy' (htSeq_mem i ν)
              (hPsi' (tSeq i ν) (htSeq_mem i ν)) s.2]
          rw [hcongr]
          exact hcontr i ν (zSeq i ν) x hz_cont hx_cont_ν hzR (hx_iν ν)
        have herr_sub : supNormOn (fun t ↦ zSeq i (ν + 1) t - x t) t₀ (tSeq i (ν + 1)) ≤
            supNormOn (fun t ↦ zSeq i (ν + 1) t - x t) t₀ (tSeq i ν) :=
          supNormOn_mono_right t₀ (tSeq i (ν + 1)) (tSeq i ν) (hstep_cont_ν.sub hx_cont_ν)
            (le_of_lt (htSeq_mem i (ν + 1)).1) hle_t
        have herr_succ : supNormOn (fun t ↦ zSeq i (ν + 1) t - x t) t₀ (tSeq i (ν + 1)) ≤
            prodL (ν + 1) * ((k₀ : ℝ) + 1) := by
          calc supNormOn (fun t ↦ zSeq i (ν + 1) t - x t) t₀ (tSeq i (ν + 1))
            _ ≤ hybridEllSeq Bbar C ν * supNormOn (fun t ↦ zSeq i ν t - x t) t₀ (tSeq i ν) :=
                herr_sub.trans herr_ν
            _ ≤ hybridEllSeq Bbar C ν * (prodL ν * ((k₀ : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left hz_err (le_of_lt (hℓ_pos ν))
            _ = prodL (ν + 1) * ((k₀ : ℝ) + 1) := by
                dsimp only [prodL]; ring
        have htri : supNormOn (zSeq i (ν + 1)) t₀ (tSeq i (ν + 1)) ≤
            supNormOn x t₀ (tSeq i (ν + 1)) +
              supNormOn (fun t ↦ zSeq i (ν + 1) t - x t) t₀ (tSeq i (ν + 1)) := by
          simpa [supNormOn_def, add_sub_cancel] using
            supNormOn_add_le t₀ (tSeq i (ν + 1)) hx_cont_succ (hstep_cont.sub hx_cont_succ)
              (le_of_lt (htSeq_mem i (ν + 1)).1)
        have hdiff_bound : supNormOn (fun t ↦ zSeq i ν t - x t) t₀ (tSeq i ν) ≤
            2 * (((i : ℝ) + 1) * (2 : ℝ) ^ ν) :=
          (supNormOn_sub_le t₀ (tSeq i ν) hz_cont hx_cont_ν (le_of_lt (htSeq_mem i ν).1)).trans
            ((add_le_add hzR (hx_iν ν)).trans_eq (by ring))
        have hx_part : supNormOn x t₀ (tSeq i (ν + 1)) ≤ ((i : ℝ) + 1) * (2 : ℝ) ^ ν :=
          (supNormOn_mono_right t₀ (tSeq i (ν + 1)) (tSeq i ν) hx_cont_ν
            (le_of_lt (htSeq_mem i (ν + 1)).1) hle_t).trans (hx_iν ν)
        have hz_succ_R :
            supNormOn (zSeq i (ν + 1)) t₀ (tSeq i (ν + 1)) ≤
              ((i : ℝ) + 1) * (2 : ℝ) ^ (ν + 1) := by
          have hstep_le :
              supNormOn (fun t ↦ zSeq i (ν + 1) t - x t) t₀ (tSeq i (ν + 1)) ≤
                ((i : ℝ) + 1) * (2 : ℝ) ^ ν := by
            calc supNormOn (fun t ↦ zSeq i (ν + 1) t - x t) t₀ (tSeq i (ν + 1))
              _ ≤ hybridEllSeq Bbar C ν *
                    supNormOn (fun t ↦ zSeq i ν t - x t) t₀ (tSeq i ν) :=
                  herr_sub.trans herr_ν
              _ ≤ (1 / 2) * (2 * (((i : ℝ) + 1) * (2 : ℝ) ^ ν)) :=
                  mul_le_mul (hℓ_half ν) hdiff_bound
                    (supNormOn_nonneg t₀ (tSeq i ν) (hz_cont.sub hx_cont_ν)
                      (le_of_lt (htSeq_mem i ν).1)) (by norm_num)
              _ = ((i : ℝ) + 1) * (2 : ℝ) ^ ν := by ring
          exact htri.trans ((add_le_add hx_part hstep_le).trans_eq (by rw [pow_succ]; ring))
        exact ⟨hstep_cont, hz_succ_R, herr_succ⟩
  have hξ_diag_bound : ∀ ν ≥ k₀ + 1,
      ‖ξ ν - x (tSeq ν ν)‖ ≤ hybridEllSeq Bbar C (ν - 1) * ((k₀ : ℝ) + 1) := by
    intro ν hν
    obtain ⟨hz_cont, _, hz_err⟩ := hrow_est ν (by omega) ν
    have hnorm := (norm_le_supNormOn
      (hz_cont.sub (hx_cont.mono (Icc_subset_Icc_right (htSeq_mem ν ν).2)))
      (right_mem_Icc.mpr (le_of_lt (htSeq_mem ν ν).1))).trans hz_err
    obtain ⟨m, rfl⟩ : ∃ m, ν = m + 1 := ⟨ν - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    exact hnorm.trans (mul_le_mul_of_nonneg_right (hprodL_le_prev m) (by positivity))
  have htSeq_diag_lim : Tendsto (fun ν ↦ tSeq ν ν) atTop (𝓝 t₀) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (f := fun ν ↦ ‖tSeq ν ν - t₀‖) (g := fun ν ↦ 1 / ((ν : ℝ) + 1))
        (fun _ ↦ norm_nonneg _) ?_ tendsto_one_div_add_atTop_nhds_zero_nat)
    intro ν
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (htSeq_mem ν ν).1)]
    linarith [htSeq_lt_ell ν ν, hybridEllSeq_le_inv hBbar_pos hC ν]
  have hξ_tendsto : Tendsto ξ atTop (𝓝 x₀) := by
    have hdiff_tendsto : Tendsto (fun ν ↦ ξ ν - x (tSeq ν ν)) atTop (𝓝 0) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero' (g := fun ν ↦ hybridEllSeq Bbar C (ν - 1) * ((k₀ : ℝ) + 1))
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.mono (eventually_ge_atTop (k₀ + 1)) fun ν hν ↦ ?_) ?_)
      · rw [sub_zero]; exact hξ_diag_bound ν hν
      · have hℓ_lim : Tendsto (hybridEllSeq Bbar C) atTop (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mpr
            (squeeze_zero (fun _ ↦ norm_nonneg _) (fun ν ↦ by
              rw [sub_zero, Real.norm_eq_abs, abs_of_pos (hℓ_pos ν)]
              exact hybridEllSeq_le_inv hBbar_pos hC ν) tendsto_one_div_add_atTop_nhds_zero_nat)
        simpa using (hℓ_lim.comp (tendsto_sub_atTop_nat 1)).mul_const ((k₀ : ℝ) + 1)
    have hx_tendsto : Tendsto (fun ν ↦ x (tSeq ν ν)) atTop (𝓝 x₀) := by
      rw [← hx_init]
      exact (hx_cont t₀ (left_mem_Icc.mpr ht₀τ₀)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htSeq_diag_lim
          (Eventually.of_forall fun ν ↦ Ioc_subset_Icc_self (htSeq_mem ν ν)))
    simpa using hdiff_tendsto.add hx_tendsto
  exact ⟨hξ_tendsto, k₀, hx_lt_k₀, hξ_diag_bound⟩

private lemma hybridObserver_converges {n m k : ℕ}
    {sys : NonlinearControlSystem n m k} (hreg : IsCaratheodoryRegular sys)
    {t₀ τ₀ σ : ℝ} (ht₀ : 0 ≤ t₀) (hτ₀_gt : t₀ < τ₀) (hτ₀_le : τ₀ ≤ t₀ + 1) (hσ : 0 < σ)
    {y : ℝ → EuclideanSpace ℝ (Fin k)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy_τ₀ : IsBoundedMeasurableOn y t₀ τ₀) (hu_τ₀ : IsBoundedMeasurableOn u t₀ τ₀)
    (hy_all : ∀ ν : ℕ, IsBoundedMeasurableOn y t₀ (t₀ + ((ν + 1 : ℕ) : ℝ) * σ))
    (hu_all : ∀ ν : ℕ, IsBoundedMeasurableOn u t₀ (t₀ + ((ν + 1 : ℕ) : ℝ) * σ))
    (hLip_u : IsGloballyLipschitzInState sys t₀ u)
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx_pair : ∀ τ > t₀, IsOutputTrajectoryPair sys t₀ τ x₀ u y x)
    {Bbar : ℕ → ℝ} {C : ℝ} (hBbar_pos : ∀ ν, 0 < Bbar ν)
    (hBbar_mono : Monotone Bbar) (hC : 0 < C)
    (hBbar_ae : ∀ ν : ℕ,
      ∀ᵐ s ∂volume.restrict (Icc t₀ (t₀ + ((ν + 1 : ℕ) : ℝ) ^ 2)),
        ‖sys.A s (y s) (u s)‖ ≤ Bbar ν)
    (hC_lip : ∀ ν : ℕ,
      ∀ᵐ s ∂volume.restrict (Icc t₀ (t₀ + ((ν + 1 : ℕ) : ℝ) ^ 2)),
        ∀ (y₁ : EuclideanSpace ℝ (Fin k)) (z₁ z₂ : EuclideanSpace ℝ (Fin n)),
        ‖sys.f s y₁ z₁ (u s) - sys.f s y₁ z₂ (u s)‖ ≤ C * ‖z₁ - z₂‖)
    {tSeq : ℕ → ℕ → ℝ} {ξ : ℕ → EuclideanSpace ℝ (Fin n)} {k₀ : ℕ}
    (htSeq_mem : ∀ i ν, tSeq i ν ∈ Ioc t₀ τ₀)
    (htSeq_lt_ell : ∀ i ν, tSeq i ν < t₀ + hybridEllSeq Bbar C ν)
    (hx_lt_k₀ : supNormOn x t₀ τ₀ < (k₀ : ℝ) + 1)
    (hξ_diag : ∀ ν ≥ k₀ + 1,
      ‖ξ ν - x (tSeq ν ν)‖ ≤ hybridEllSeq Bbar C (ν - 1) * ((k₀ : ℝ) + 1))
    (xHat : ℝ → EuclideanSpace ℝ (Fin n))
    (hxHat : IsHybridObserverTrajectory sys t₀ σ u y
      (hybridResetState (closedLoopFlow sys hreg u y) t₀ σ ξ) xHat) :
    Tendsto (fun t ↦ ‖xHat t - x t‖) atTop (𝓝 0) := by
  let flow := closedLoopFlow sys hreg u y
  have ht₀τ₀ : t₀ ≤ τ₀ := le_of_lt hτ₀_gt
  have hxy_τ₀ := hx_pair τ₀ hτ₀_gt
  have hx_props := isClosedLoopTrajectory_def sys t₀ τ₀ x₀ u y x ▸
    (isOutputTrajectoryPair_def sys t₀ τ₀ x₀ u y x ▸ hxy_τ₀).1
  have hx_cont : ContinuousOn x (Icc t₀ τ₀) := hx_props.2.1
  have hx_init : x t₀ = x₀ := hx_props.2.2.1
  have hflow : ∀ (ν : ℕ) (ζ : EuclideanSpace ℝ (Fin n)),
      let a := t₀ + (ν : ℝ) * σ
      let b := t₀ + ((ν + 1 : ℕ) : ℝ) * σ
      ∃ z : ℝ → EuclideanSpace ℝ (Fin n),
        IsClosedLoopTrajectory sys a b ζ u y z ∧ z b = flow a b ζ := by
    intro ν ζ
    dsimp only
    let a := t₀ + (ν : ℝ) * σ
    let b := t₀ + ((ν + 1 : ℕ) : ℝ) * σ
    have ht₀a : t₀ ≤ a := by dsimp only [a]; nlinarith [Nat.cast_nonneg (α := ℝ) ν]
    have ha : 0 ≤ a := ht₀.trans ht₀a
    have hab : a ≤ b := by dsimp only [a, b]; push_cast; linarith
    exact closedLoopFlow_spec sys hreg ha hab (hLip_u.mono_left ht₀a)
      ((hu_all ν).mono_Icc ht₀a le_rfl) ((hy_all ν).mono_Icc ht₀a le_rfl) ζ
  have hx_flow_all : ∀ ν : ℕ,
      let a := t₀ + (ν : ℝ) * σ
      let b := t₀ + ((ν + 1 : ℕ) : ℝ) * σ
      IsClosedLoopTrajectory sys a b (x a) u y x := by
    intro ν
    dsimp only
    let a := t₀ + (ν : ℝ) * σ
    let b := t₀ + ((ν + 1 : ℕ) : ℝ) * σ
    have hb : t₀ < b := by
      have : (0 : ℝ) < ((ν + 1 : ℕ) : ℝ) * σ := by positivity
      dsimp only [b]; linarith
    have hab : a ≤ b := by dsimp only [a, b]; push_cast; linarith
    have hsub : Icc a b ⊆ Icc t₀ b :=
      Icc_subset_Icc_left (by dsimp only [a]; nlinarith [Nat.cast_nonneg (α := ℝ) ν])
    have hx_props_b := isClosedLoopTrajectory_def sys t₀ b x₀ u y x ▸ (hx_pair b hb).1
    rw [isClosedLoopTrajectory_def]
    refine ⟨hab, hx_props_b.2.1.mono hsub, rfl, fun t ht ↦ ?_⟩
    have ha_mem : a ∈ Icc t₀ b := hsub (left_mem_Icc.mpr hab)
    have ht_mem : t ∈ Icc t₀ b := hsub ht
    have hint_b := integrableOn_rhs_of_cont hreg ht₀ le_rfl (le_of_lt hb)
      (hy_all ν) (hu_all ν) hx_props_b.2.1
    rw [hx_props_b.2.2.2 t ht_mem, hx_props_b.2.2.2 a ha_mem]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ha_mem.1).mpr
        (hint_b.mono_set (Icc_subset_Icc_right ha_mem.2)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hint_b.mono_set (Icc_subset_Icc ha_mem.1 ht.2)))
    rw [← hsplit, add_assoc]
  obtain ⟨Ry, hRy0, hRy⟩ := hy_τ₀.exists_nonneg_norm_le
  obtain ⟨Ru, hRu0, hRu⟩ := hu_τ₀.exists_nonneg_norm_le
  let Rx := (k₀ : ℝ) + 1
  have hRx0 : 0 ≤ Rx := by positivity
  obtain ⟨Lf, hLf, hLip_loc⟩ := hreg.2.2.2.2.2.2.1 t₀ τ₀ Ry Ru Rx ht₀ ht₀τ₀ hRy0 hRu0 hRx0
  obtain ⟨Bf, hBf, hBf_ae⟩ := hreg.2.2.2.2.2.2.2 t₀ τ₀ Ry Ru ht₀ ht₀τ₀ hRy0 hRu0
  let Mx : ℝ := Bbar 0 * Rx + Lf * Rx + Bf
  have hMx0 : 0 ≤ Mx := add_nonneg
    (add_nonneg (mul_nonneg (le_of_lt (hBbar_pos 0)) hRx0) (mul_nonneg (le_of_lt hLf) hRx0))
    (le_of_lt hBf)
  have hsub_τ₀_0 : Icc t₀ τ₀ ⊆ Icc t₀ (t₀ + ((0 + 1 : ℕ) : ℝ) ^ 2) :=
    Icc_subset_Icc_right (by norm_num; linarith)
  have hB0_ae_τ₀ : ∀ᵐ s ∂volume.restrict (Icc t₀ τ₀), ‖sys.A s (y s) (u s)‖ ≤ Bbar 0 :=
    ae_restrict_of_ae_restrict_of_subset hsub_τ₀_0 (hBbar_ae 0)
  have hx_lip_t₀ : ∀ s ∈ Icc t₀ τ₀, ‖x s - x₀‖ ≤ Mx * (s - t₀) := by
    intro s hs
    have hsub_s : Icc t₀ s ⊆ Icc t₀ τ₀ := Icc_subset_Icc_right hs.2
    rw [hx_props.2.2.2 s hs, add_sub_cancel_left]
    have hconst_ii : IntervalIntegrable (fun _ : ℝ ↦ Mx) volume t₀ s := intervalIntegrable_const
    refine (intervalIntegral.norm_integral_le_of_norm_le hs.1 ?_ hconst_ii).trans ?_
    · filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hB0_ae_τ₀,
        (ae_restrict_iff' measurableSet_Icc).mp hRy,
        (ae_restrict_iff' measurableSet_Icc).mp hRu,
        (ae_restrict_iff' measurableSet_Icc).mp hBf_ae] with r hrB hry hru hrBf hr
      have hr_τ : r ∈ Icc t₀ τ₀ := hsub_s ⟨hr.1.le, hr.2⟩
      have hxr : ‖x r‖ ≤ Rx := (norm_le_supNormOn hx_cont hr_τ).trans (le_of_lt hx_lt_k₀)
      have h1 : ‖Matrix.toEuclideanLin (sys.A r (y r) (u r)) (x r)‖ ≤ Bbar 0 * Rx :=
        (norm_toEuclideanLin_le _ _).trans
          (mul_le_mul (hrB hr_τ) hxr (norm_nonneg _) (le_of_lt (hBbar_pos 0)))
      have h2 : ‖sys.f r (y r) (x r) (u r) - sys.f r (y r) 0 (u r)‖ ≤ Lf * Rx := by
        have := hLip_loc r hr_τ (y r) (u r) (hry hr_τ) (hru hr_τ) (x r) 0 hxr (by simpa using hRx0)
        rw [sub_zero] at this
        exact this.trans (mul_le_mul_of_nonneg_left hxr (le_of_lt hLf))
      have h3 : ‖sys.f r (y r) 0 (u r)‖ ≤ Bf := (hrBf hr_τ (y r) (u r) (hry hr_τ) (hru hr_τ)).2.2
      have hf_tri : ‖sys.f r (y r) (x r) (u r)‖ ≤
          ‖sys.f r (y r) (x r) (u r) - sys.f r (y r) 0 (u r)‖ + ‖sys.f r (y r) 0 (u r)‖ := by
        simpa [sub_add_cancel] using norm_add_le
          (sys.f r (y r) (x r) (u r) - sys.f r (y r) 0 (u r)) (sys.f r (y r) 0 (u r))
      calc ‖Matrix.toEuclideanLin (sys.A r (y r) (u r)) (x r) + sys.f r (y r) (x r) (u r)‖
        _ ≤ ‖Matrix.toEuclideanLin (sys.A r (y r) (u r)) (x r)‖ +
              ‖sys.f r (y r) (x r) (u r)‖ := norm_add_le _ _
        _ ≤ Bbar 0 * Rx + (‖sys.f r (y r) (x r) (u r) - sys.f r (y r) 0 (u r)‖ +
              ‖sys.f r (y r) 0 (u r)‖) := add_le_add h1 hf_tri
        _ ≤ Bbar 0 * Rx + (Lf * Rx + Bf) := add_le_add le_rfl (add_le_add h2 h3)
        _ = Mx := by dsimp only [Mx]; ring
    · rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hxHat_spec := (isHybridObserverTrajectory_def sys t₀ σ u y
    (hybridResetState flow t₀ σ ξ) xHat ▸ hxHat).2
  have hinterval_bound : ∀ ν : ℕ, k₀ + 1 ≤ ν → Nat.ceil σ ≤ ν →
      ∀ t ∈ Ico (t₀ + (ν : ℝ) * σ) (t₀ + ((ν + 1 : ℕ) : ℝ) * σ),
      ‖xHat t - x t‖ ≤ hybridEllSeq Bbar C (ν - 1) * hybridCSeq Bbar C ν *
        ((k₀ : ℝ) + 1 + Mx) := by
    intro ν hν_k hν_sig t ht
    let a := t₀ + (ν : ℝ) * σ
    let b := t₀ + ((ν + 1 : ℕ) : ℝ) * σ
    have ht₀a : t₀ ≤ a := by dsimp only [a]; nlinarith [Nat.cast_nonneg (α := ℝ) ν]
    have hab : a < b := by dsimp only [a, b]; push_cast; linarith
    have hσ_le : σ ≤ ((ν + 1 : ℕ) : ℝ) := by
      have hceil : σ ≤ (Nat.ceil σ : ℝ) := Nat.le_ceil σ
      have hcast : (Nat.ceil σ : ℝ) ≤ (ν : ℝ) := Nat.cast_le.mpr hν_sig
      push_cast; linarith
    have hmul_le_sq : ((ν + 1 : ℕ) : ℝ) * σ ≤ ((ν + 1 : ℕ) : ℝ) ^ 2 := by
      calc ((ν + 1 : ℕ) : ℝ) * σ
        _ ≤ ((ν + 1 : ℕ) : ℝ) * ((ν + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hσ_le (by positivity)
        _ = ((ν + 1 : ℕ) : ℝ) ^ 2 := (sq _).symm
    have hsub_sq : Icc t₀ b ⊆ Icc t₀ (t₀ + ((ν + 1 : ℕ) : ℝ) ^ 2) :=
      Icc_subset_Icc_right (by dsimp only [b]; linarith)
    have hBν_t₀ : ∀ᵐ s ∂volume.restrict (Icc t₀ b), ‖sys.A s (y s) (u s)‖ ≤ Bbar ν :=
      ae_restrict_of_ae_restrict_of_subset hsub_sq (hBbar_ae ν)
    have hCν_t₀ : ∀ᵐ s ∂volume.restrict (Icc t₀ b),
        ∀ (y₁ : EuclideanSpace ℝ (Fin k)) (z₁ z₂ : EuclideanSpace ℝ (Fin n)),
        ‖sys.f s y₁ z₁ (u s) - sys.f s y₁ z₂ (u s)‖ ≤ C * ‖z₁ - z₂‖ :=
      ae_restrict_of_ae_restrict_of_subset hsub_sq (hC_lip ν)
    have hsub_ab : Icc a b ⊆ Icc t₀ b := Icc_subset_Icc_left ht₀a
    have hBν_sub : ∀ᵐ s ∂volume.restrict (Icc a b), ‖sys.A s (y s) (u s)‖ ≤ Bbar ν :=
      ae_restrict_of_ae_restrict_of_subset hsub_ab hBν_t₀
    have hCν_sub : ∀ᵐ s ∂volume.restrict (Icc a b),
        ∀ (y₁ : EuclideanSpace ℝ (Fin k)) (z₁ z₂ : EuclideanSpace ℝ (Fin n)),
        ‖sys.f s y₁ z₁ (u s) - sys.f s y₁ z₂ (u s)‖ ≤ C * ‖z₁ - z₂‖ :=
      ae_restrict_of_ae_restrict_of_subset hsub_ab hCν_t₀
    obtain ⟨hxHat_init, hxHat_cont, hxHat_sol⟩ := hxHat_spec ν
    have hx_props_ν := isClosedLoopTrajectory_def sys a b (x a) u y x ▸ hx_flow_all ν
    have hgr := gronwall_closedLoop_diff_on_Ico hreg ht₀ ht₀a hab
      (hy_all ν) (hu_all ν) (le_of_lt (hBbar_pos ν)) (le_of_lt hC) hBν_sub hCν_sub
      hxHat_cont (hx_props_ν.2.1.mono Ico_subset_Icc_self)
      (fun s hs ↦ by rw [hxHat_init]; exact hxHat_sol s hs)
      (fun s hs ↦ hx_props_ν.2.2.2 s (Ico_subset_Icc_self hs)) t ht
    rw [hxHat_init, hybridResetState_def] at hgr
    have hm_bound : ‖hybridFlowIter flow t₀ σ ν (ξ ν) - x a‖ ≤
        ‖ξ ν - x₀‖ * Real.exp ((Bbar ν + C) * ((ν : ℝ) * σ)) := by
      have hω := hybridFlowIter_dist_le hreg ht₀ hσ hy_all hu_all
        (le_of_lt (hBbar_pos ν)) (le_of_lt hC) hBν_t₀ hCν_t₀ flow hflow x hx_flow_all
        ν (Nat.le_succ ν) (ξ ν)
      simpa [a, hx_init] using hω
    obtain ⟨m, rfl⟩ : ∃ m, ν = m + 1 := ⟨ν - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have hξ_x₀ : ‖ξ (m + 1) - x₀‖ ≤ hybridEllSeq Bbar C m * ((k₀ : ℝ) + 1 + Mx) := by
      have h1 : ‖ξ (m + 1) - x (tSeq (m + 1) (m + 1))‖ ≤
          hybridEllSeq Bbar C m * ((k₀ : ℝ) + 1) := by
        simpa using hξ_diag (m + 1) hν_k
      have h2 : ‖x (tSeq (m + 1) (m + 1)) - x₀‖ ≤ Mx * hybridEllSeq Bbar C m := by
        have hlt_ell : tSeq (m + 1) (m + 1) - t₀ ≤ hybridEllSeq Bbar C (m + 1) := by
          linarith [htSeq_lt_ell (m + 1) (m + 1)]
        have hanti_ell : hybridEllSeq Bbar C (m + 1) ≤ hybridEllSeq Bbar C m :=
          hybridEllSeq_anti hBbar_pos hBbar_mono hC (Nat.le_succ m)
        exact (hx_lip_t₀ _ (Ioc_subset_Icc_self (htSeq_mem (m + 1) (m + 1)))).trans
          (mul_le_mul_of_nonneg_left (hlt_ell.trans hanti_ell) hMx0)
      calc ‖ξ (m + 1) - x₀‖
        _ = ‖(ξ (m + 1) - x (tSeq (m + 1) (m + 1))) +
              (x (tSeq (m + 1) (m + 1)) - x₀)‖ := by congr 1; abel
        _ ≤ ‖ξ (m + 1) - x (tSeq (m + 1) (m + 1))‖ +
              ‖x (tSeq (m + 1) (m + 1)) - x₀‖ := norm_add_le _ _
        _ ≤ hybridEllSeq Bbar C m * ((k₀ : ℝ) + 1) + Mx * hybridEllSeq Bbar C m :=
            add_le_add h1 h2
        _ = hybridEllSeq Bbar C m * ((k₀ : ℝ) + 1 + Mx) := by ring
    have hK_pos : 0 < Bbar (m + 1) + C := add_pos (hBbar_pos (m + 1)) hC
    have hexp_t : Real.exp ((Bbar (m + 1) + C) * (t - a)) ≤
        Real.exp ((Bbar (m + 1) + C) * σ) := by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (le_of_lt hK_pos))
      have : t < b := ht.2
      dsimp only [a, b] at this ⊢
      push_cast at this ⊢
      linarith
    have hexp_prod :
        Real.exp ((Bbar (m + 1) + C) * (((m + 1 : ℕ) : ℝ) * σ)) *
            Real.exp ((Bbar (m + 1) + C) * σ) ≤
          hybridCSeq Bbar C (m + 1) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have heq : (Bbar (m + 1) + C) * (((m + 1 : ℕ) : ℝ) * σ) + (Bbar (m + 1) + C) * σ =
          (Bbar (m + 1) + C) * (((m + 1 + 1 : ℕ) : ℝ) * σ) := by
        push_cast; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hmul_le_sq (le_of_lt hK_pos)
    calc ‖xHat t - x t‖
      _ ≤ ‖hybridFlowIter flow t₀ σ (m + 1) (ξ (m + 1)) - x a‖ *
            Real.exp ((Bbar (m + 1) + C) * (t - a)) := hgr
      _ ≤ (‖ξ (m + 1) - x₀‖ * Real.exp ((Bbar (m + 1) + C) * (((m + 1 : ℕ) : ℝ) * σ))) *
            Real.exp ((Bbar (m + 1) + C) * σ) :=
          mul_le_mul hm_bound hexp_t (Real.exp_nonneg _)
            (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
      _ = ‖ξ (m + 1) - x₀‖ *
            (Real.exp ((Bbar (m + 1) + C) * (((m + 1 : ℕ) : ℝ) * σ)) *
              Real.exp ((Bbar (m + 1) + C) * σ)) := by ring
      _ ≤ ‖ξ (m + 1) - x₀‖ * hybridCSeq Bbar C (m + 1) :=
          mul_le_mul_of_nonneg_left hexp_prod (norm_nonneg _)
      _ ≤ (hybridEllSeq Bbar C m * ((k₀ : ℝ) + 1 + Mx)) * hybridCSeq Bbar C (m + 1) :=
          mul_le_mul_of_nonneg_right hξ_x₀ (le_of_lt (hybridCSeq_pos Bbar C (m + 1)))
      _ = hybridEllSeq Bbar C m * hybridCSeq Bbar C (m + 1) * ((k₀ : ℝ) + 1 + Mx) := by ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  let Ctot : ℝ := ((k₀ : ℝ) + 1 + Mx) / 2
  have hCtot_pos : 0 < Ctot := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Ctot / ε)
  let N : ℕ := max (k₀ + 1) (max (Nat.ceil σ) (N₀ + 1))
  refine ⟨t₀ + (N : ℝ) * σ, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hNσ : 0 ≤ (N : ℝ) * σ := by positivity
  have hs_nn : 0 ≤ (t - t₀) / σ := div_nonneg (by linarith) (le_of_lt hσ)
  let ν : ℕ := ⌊(t - t₀) / σ⌋₊
  have hν_ge_N : N ≤ ν := by
    rw [Nat.le_floor_iff hs_nn, le_div_iff₀ hσ]
    linarith
  have hν_ge_k1 : k₀ + 1 ≤ ν := (le_max_left _ _).trans hν_ge_N
  have hν_ge_sig : Nat.ceil σ ≤ ν :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hν_ge_N
  have hν_gt_N₀ : N₀ < ν :=
    Nat.lt_of_succ_le (((le_max_right _ _).trans (le_max_right _ _)).trans hν_ge_N)
  have ht_mem : t ∈ Ico (t₀ + (ν : ℝ) * σ) (t₀ + ((ν + 1 : ℕ) : ℝ) * σ) := by
    refine ⟨?_, ?_⟩
    · have hfl := Nat.floor_le hs_nn
      rw [le_div_iff₀ hσ] at hfl
      linarith
    · have hfl := Nat.lt_floor_add_one ((t - t₀) / σ)
      rw [div_lt_iff₀ hσ] at hfl
      push_cast
      linarith
  have h1 := hinterval_bound ν hν_ge_k1 hν_ge_sig t ht_mem
  obtain ⟨m, hm⟩ : ∃ m, ν = m + 1 := ⟨ν - 1, by omega⟩
  have hm_sub : ν - 1 = m := by omega
  rw [hm_sub, hm] at h1
  have hcancel :
      hybridEllSeq Bbar C m * hybridCSeq Bbar C (m + 1) * ((k₀ : ℝ) + 1 + Mx) =
        Ctot / ((m : ℝ) + 1) := by
    rw [hybridEllSeq_mul_hybridCSeq]
    dsimp only [Ctot]
    ring
  rw [hcancel] at h1
  have hm_cast : ((m : ℝ) + 1) = (ν : ℝ) := by rw [hm]; push_cast; ring
  rw [hm_cast] at h1
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCtot_lt : Ctot / (ν : ℝ) < ε := by
    rw [div_lt_iff₀ hν_pos]
    have hN₀_lt : (N₀ : ℝ) < (ν : ℝ) := Nat.cast_lt.mpr hν_gt_N₀
    have hdiv : Ctot / ε < (ν : ℝ) := hN₀.trans hN₀_lt
    rw [div_lt_iff₀ hε] at hdiv
    linarith
  exact h1.trans_lt hCtot_lt

/-- **Proposition 4.1 (Hybrid Observer for Global State Estimation, equations (4.4)–(4.9)):**
Under the assumptions of Proposition 2.1 together with the global Lipschitz condition (4.1) on
`f(t, y, ·, u(t))` over `[t₀, ∞)`, for every `t₀ ∈ I` there exists an a.e.-invariant sequence
of initial-state estimation functionals `ξ_ν = X_ν(y, u)` (depending solely on `(t₀, y, u)`,
independent of `h, x₀, x`) such that `ξ_ν → x₀` and for every sampling step `σ = h - t₀ > 0`,
a hybrid observer trajectory `x̂(t₀ + ν σ) := m_ν = ω_ν(ξ_ν)` (4.2)–(4.3) constructed from
the canonical closed-loop flow exists and every such observer yields global asymptotic state
estimation: `lim_{t → ∞} ‖x̂(t) - x(t)‖ = 0` (equation (4.4)). -/
theorem proposition_4_1 {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (hreg : IsCaratheodoryRegular sys)
    (U : InputFamily m) (hU : IsValidInputFamily U) (I : Set ℝ)
    (hA1 : HasPersistenceOfExcitationA1 sys hreg U I)
    (hA2 : HasContractionPropertyA2 sys hreg U I)
    (hLip_glob : ∀ t₀ ∈ I, ∀ u, (∀ τ > t₀, u ∈ U t₀ τ) → IsGloballyLipschitzInState sys t₀ u)
    (t₀ : ℝ) (ht₀ : t₀ ∈ I) :
    ∃ X : ℕ → (ℝ → EuclideanSpace ℝ (Fin k)) → (ℝ → EuclideanSpace ℝ (Fin m)) →
        EuclideanSpace ℝ (Fin n),
      (∀ ν y₁ y₂ u₁ u₂,
        (∀ τ > t₀, ∀ᵐ t ∂volume.restrict (Icc t₀ τ), y₁ t = y₂ t) →
        (∀ τ > t₀, ∀ᵐ t ∂volume.restrict (Icc t₀ τ), u₁ t = u₂ t) →
        X ν y₁ u₁ = X ν y₂ u₂) ∧
      ∀ u y,
        (∀ τ > t₀, u ∈ U t₀ τ) →
        (∀ τ > t₀, y ∈ outputSet sys t₀ τ u) →
        let ξ : ℕ → EuclideanSpace ℝ (Fin n) := fun ν ↦ X ν y u
        let flow := closedLoopFlow sys hreg u y
        (∀ x₀ x, (∀ τ > t₀, IsOutputTrajectoryPair sys t₀ τ x₀ u y x) →
          Tendsto ξ atTop (𝓝 x₀)) ∧
        ∀ h, t₀ < h →
          let σ := h - t₀
          (∃ xHat : ℝ → EuclideanSpace ℝ (Fin n),
            IsHybridObserverTrajectory sys t₀ σ u y
              (hybridResetState flow t₀ σ ξ) xHat) ∧
          ∀ x₀ x, (∀ τ > t₀, IsOutputTrajectoryPair sys t₀ τ x₀ u y x) →
            ∀ xHat : ℝ → EuclideanSpace ℝ (Fin n),
              IsHybridObserverTrajectory sys t₀ σ u y
                (hybridResetState flow t₀ σ ξ) xHat →
              Tendsto (fun t ↦ ‖xHat t - x t‖) atTop (𝓝 0) := by
  classical
  obtain ⟨_, hI0, hA1_spec⟩ := hA1
  have ht₀_nn : 0 ≤ t₀ := hI0 ht₀
  have hA2_contr := exists_contraction_time_of_A2 sys hreg U I hA2
  obtain ⟨δ₁, hδ₁, hA1_τ⟩ := hA1_spec t₀ ht₀
  obtain ⟨δ₂, hδ₂, hA2_τ⟩ := hA2_contr t₀ ht₀
  let τ₀ : ℝ := t₀ + min (min δ₁ δ₂) 1 / 2
  have hτ₀_gt : t₀ < τ₀ := by
    dsimp only [τ₀]
    have : 0 < min (min δ₁ δ₂) 1 := lt_min (lt_min hδ₁ hδ₂) zero_lt_one
    linarith
  have hτ₀_le_1 : τ₀ ≤ t₀ + 1 := by
    dsimp only [τ₀]
    have : min (min δ₁ δ₂) 1 ≤ 1 := min_le_right _ _
    linarith
  have ht₀τ₀ : t₀ ≤ τ₀ := le_of_lt hτ₀_gt
  have hτ₀₁ : τ₀ ∈ Ioo t₀ (t₀ + δ₁) := by
    refine ⟨hτ₀_gt, ?_⟩
    dsimp only [τ₀]
    have : min (min δ₁ δ₂) 1 ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hτ₀₂ : τ₀ ∈ Ioo t₀ (t₀ + δ₂) := by
    refine ⟨hτ₀_gt, ?_⟩
    dsimp only [τ₀]
    have : min (min δ₁ δ₂) 1 ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  let ValidRep (q : Quotient (aePairSetoidIci k m t₀))
      (p : (ℝ → EuclideanSpace ℝ (Fin k)) × (ℝ → EuclideanSpace ℝ (Fin m))) : Prop :=
    Quotient.mk (aePairSetoidIci k m t₀) p = q ∧
    (∀ τ > t₀, p.2 ∈ U t₀ τ) ∧
    (∀ τ > t₀, p.1 ∈ outputSet sys t₀ τ p.2) ∧
    IsGloballyLipschitzInState sys t₀ p.2
  let buildBbar (y' : ℝ → EuclideanSpace ℝ (Fin k)) (u' : ℝ → EuclideanSpace ℝ (Fin m))
      (hy_sq : ∀ r : ℕ, IsBoundedMeasurableOn y' t₀ (t₀ + ((r + 1 : ℕ) : ℝ) ^ 2))
      (hu_sq : ∀ r : ℕ, IsBoundedMeasurableOn u' t₀ (t₀ + ((r + 1 : ℕ) : ℝ) ^ 2)) :
      ℕ → ℝ :=
    let exB : ∀ r : ℕ,
        {B : ℝ // 0 < B ∧
          ∀ᵐ s ∂volume.restrict (Icc t₀ (t₀ + ((r + 1 : ℕ) : ℝ) ^ 2)),
            ‖sys.A s (y' s) (u' s)‖ ≤ B} := fun r ↦
      let hb : t₀ ≤ t₀ + ((r + 1 : ℕ) : ℝ) ^ 2 := by
        have : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 := by positivity
        linarith
      let hex := hreg.exists_bound_A_C_comp ht₀_nn hb (hy_sq r) (hu_sq r)
      ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2.2.2.mono fun _ h ↦ h.1⟩
    Nat.rec (exB 0).1 fun r acc ↦ max acc (exB (r + 1)).1
  let evalClass : ℕ → Quotient (aePairSetoidIci k m t₀) → EuclideanSpace ℝ (Fin n) :=
    fun ν q ↦
      if h : ∃ p, ValidRep q p then
        let p := h.choose
        let hp := h.choose_spec
        let hu_in' := hp.2.1
        let hy_out' := hp.2.2.1
        let hLip' := hp.2.2.2
        let hy_sq' : ∀ r : ℕ, IsBoundedMeasurableOn p.1 t₀ (t₀ + ((r + 1 : ℕ) : ℝ) ^ 2) :=
          fun r ↦
            have hb : t₀ < t₀ + ((r + 1 : ℕ) : ℝ) ^ 2 := by
              have : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) ^ 2 := by positivity
              linarith
            (mem_outputSet_iff.mp (hy_out' _ hb)).1
        let hu_sq' : ∀ r : ℕ, IsBoundedMeasurableOn p.2 t₀ (t₀ + ((r + 1 : ℕ) : ℝ) ^ 2) :=
          fun r ↦
            have hb : t₀ < t₀ + ((r + 1 : ℕ) : ℝ) ^ 2 := by
              have : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) ^ 2 := by positivity
              linarith
            (isValidInputFamily_def U ▸ hU).2.1 t₀ _ p.2 ht₀_nn hb (hu_in' _ hb)
        let Bbar' := buildBbar p.1 p.2 hy_sq' hu_sq'
        let C' := hLip'.choose
        let hy'_τ₀ : IsBoundedMeasurableOn p.1 t₀ τ₀ :=
          (mem_outputSet_iff.mp (hy_out' τ₀ hτ₀_gt)).1
        let hu'_τ₀ : IsBoundedMeasurableOn p.2 t₀ τ₀ :=
          (isValidInputFamily_def U ▸ hU).2.1 t₀ τ₀ p.2 ht₀_nn hτ₀_gt (hu_in' τ₀ hτ₀_gt)
        let stepFn := hA2_τ τ₀ hτ₀₂ p.2 (hu_in' τ₀ hτ₀_gt) p.1 (hy_out' τ₀ hτ₀_gt) hu'_τ₀ hy'_τ₀
        let buildT : ℕ → ℕ → {T : ℝ // T ∈ Ioo t₀ (min (t₀ + 1) τ₀)} :=
          fun i ↦ Nat.rec
            (let hex := stepFn (hybridEllSeq Bbar' C' 0) ((i : ℝ) + 1) (hybridEllSeq Bbar' C' 0)
              (hybridEllSeq_pos Bbar' C' 0)
              (hybridEllSeq_lt_one (fun r ↦ by
                induction r with
                | zero => exact (hreg.exists_bound_A_C_comp ht₀_nn
                    (le_add_of_nonneg_right (by positivity))
                    (hy_sq' 0) (hu_sq' 0)).choose_spec.1
                | succ r ih => exact lt_of_lt_of_le ih (le_max_left _ _)) hLip'.choose_spec.1 0)
              (by positivity) (hybridEllSeq_pos Bbar' C' 0)
             have hℓ0_le : hybridEllSeq Bbar' C' 0 ≤ 1 := by
               have hB0 : ∀ r, 0 < Bbar' r := fun r ↦ by
                 induction r with
                 | zero => exact (hreg.exists_bound_A_C_comp ht₀_nn
                     (le_add_of_nonneg_right (by positivity))
                     (hy_sq' 0) (hu_sq' 0)).choose_spec.1
                 | succ r ih => exact lt_of_lt_of_le ih (le_max_left _ _)
               exact (hybridEllSeq_le_half hB0 hLip'.choose_spec.1 0).trans (by norm_num)
             ⟨hex.choose, hex.choose_spec.1.1,
               lt_of_lt_of_le hex.choose_spec.1.2 (min_le_min_right τ₀ (by linarith))⟩)
            (fun r tPrev ↦
              let θ := min (tPrev.1 - t₀) (hybridEllSeq Bbar' C' (r + 1))
              have hθ : 0 < θ := lt_min (sub_pos.mpr tPrev.2.1) (hybridEllSeq_pos Bbar' C' (r + 1))
              have hB0 : ∀ m, 0 < Bbar' m := fun m ↦ by
                induction m with
                | zero => exact (hreg.exists_bound_A_C_comp ht₀_nn
                    (le_add_of_nonneg_right (by positivity))
                    (hy_sq' 0) (hu_sq' 0)).choose_spec.1
                | succ m ih => exact lt_of_lt_of_le ih (le_max_left _ _)
              let hex := stepFn (hybridEllSeq Bbar' C' (r + 1))
                (((i : ℝ) + 1) * (2 : ℝ) ^ (r + 1)) θ
                (hybridEllSeq_pos Bbar' C' (r + 1))
                (hybridEllSeq_lt_one hB0 hLip'.choose_spec.1 (r + 1)) (by positivity) hθ
              have hθ_le : θ ≤ 1 := (min_le_right _ _).trans
                ((hybridEllSeq_le_half hB0 hLip'.choose_spec.1 (r + 1)).trans (by norm_num))
              ⟨hex.choose, hex.choose_spec.1.1,
                lt_of_lt_of_le hex.choose_spec.1.2 (min_le_min_right τ₀ (by linarith))⟩)
        let tSeq : ℕ → ℕ → ℝ := fun i r ↦ (buildT i r).1
        let zSeq : ℕ → ℕ → ℝ → EuclideanSpace ℝ (Fin n) :=
          fun i ↦ Nat.rec 0 fun r zPrev ↦
            fixedPointOp sys hreg ht₀_nn ht₀τ₀ hy'_τ₀ hu'_τ₀ (tSeq i r) zPrev
        zSeq ν ν (tSeq ν ν)
      else 0
  let X : ℕ → (ℝ → EuclideanSpace ℝ (Fin k)) → (ℝ → EuclideanSpace ℝ (Fin m)) →
      EuclideanSpace ℝ (Fin n) :=
    fun ν y u ↦ evalClass ν (Quotient.mk (aePairSetoidIci k m t₀) (y, u))
  refine ⟨X, fun ν y₁ y₂ u₁ u₂ hy_ae hu_ae ↦ ?_, fun u y hu_in hy_out ↦ ?_⟩
  · dsimp only [X]
    have hq : Quotient.mk (aePairSetoidIci k m t₀) (y₁, u₁) =
        Quotient.mk (aePairSetoidIci k m t₀) (y₂, u₂) :=
      Quotient.sound (s := aePairSetoidIci k m t₀) (a := (y₁, u₁)) (b := (y₂, u₂))
        ⟨hy_ae, hu_ae⟩
    rw [hq]
  · have hLip_u : IsGloballyLipschitzInState sys t₀ u := hLip_glob t₀ ht₀ u hu_in
    have hex : ∃ p, ValidRep (Quotient.mk (aePairSetoidIci k m t₀) (y, u)) p :=
      ⟨(y, u), rfl, hu_in, hy_out, hLip_u⟩
    let p' := hex.choose
    let hp' := hex.choose_spec
    have hae : (∀ τ > t₀, ∀ᵐ t ∂volume.restrict (Icc t₀ τ), p'.1 t = y t) ∧
        (∀ τ > t₀, ∀ᵐ t ∂volume.restrict (Icc t₀ τ), p'.2 t = u t) :=
      Quotient.exact (s := aePairSetoidIci k m t₀) hp'.1
    have hy_ae' : ∀ τ > t₀, ∀ᵐ t ∂volume.restrict (Icc t₀ τ), y t = p'.1 t :=
      fun τ hτ ↦ (hae.1 τ hτ).mono fun _ h ↦ h.symm
    have hu_ae' : ∀ τ > t₀, ∀ᵐ t ∂volume.restrict (Icc t₀ τ), u t = p'.2 t :=
      fun τ hτ ↦ (hae.2 τ hτ).mono fun _ h ↦ h.symm
    let hu_in' := hp'.2.1
    let hy_out' := hp'.2.2.1
    let hLip' := hp'.2.2.2
    let hy_sq' : ∀ r : ℕ, IsBoundedMeasurableOn p'.1 t₀ (t₀ + ((r + 1 : ℕ) : ℝ) ^ 2) :=
      fun r ↦
        have hb : t₀ < t₀ + ((r + 1 : ℕ) : ℝ) ^ 2 := by
          have : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) ^ 2 := by positivity
          linarith
        (mem_outputSet_iff.mp (hy_out' _ hb)).1
    let hu_sq' : ∀ r : ℕ, IsBoundedMeasurableOn p'.2 t₀ (t₀ + ((r + 1 : ℕ) : ℝ) ^ 2) :=
      fun r ↦
        have hb : t₀ < t₀ + ((r + 1 : ℕ) : ℝ) ^ 2 := by
          have : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) ^ 2 := by positivity
          linarith
        (isValidInputFamily_def U ▸ hU).2.1 t₀ _ p'.2 ht₀_nn hb (hu_in' _ hb)
    let Bbar' := buildBbar p'.1 p'.2 hy_sq' hu_sq'
    let C' := hLip'.choose
    have hC' : 0 < C' := hLip'.choose_spec.1
    have hBbar'_pos : ∀ r : ℕ, 0 < Bbar' r := by
      intro r
      induction r with
      | zero =>
          exact (hreg.exists_bound_A_C_comp ht₀_nn
            (le_add_of_nonneg_right (by positivity))
            (hy_sq' 0) (hu_sq' 0)).choose_spec.1
      | succ r ih => exact lt_of_lt_of_le ih (le_max_left _ _)
    have hBbar'_mono : Monotone Bbar' := monotone_nat_of_le_succ fun r ↦ le_max_left _ _
    have hBbar'_ae : ∀ r : ℕ,
        ∀ᵐ s ∂volume.restrict (Icc t₀ (t₀ + ((r + 1 : ℕ) : ℝ) ^ 2)),
          ‖sys.A s (p'.1 s) (p'.2 s)‖ ≤ Bbar' r := by
      intro r
      cases r with
      | zero =>
          exact (hreg.exists_bound_A_C_comp ht₀_nn
            (le_add_of_nonneg_right (by positivity))
            (hy_sq' 0) (hu_sq' 0)).choose_spec.2.2.2.mono fun _ h ↦ h.1
      | succ r =>
          exact (hreg.exists_bound_A_C_comp ht₀_nn
            (le_add_of_nonneg_right (by positivity))
            (hy_sq' (r + 1)) (hu_sq' (r + 1))).choose_spec.2.2.2.mono fun s h ↦
              h.1.trans (le_max_right _ _)
    let hy'_τ₀ : IsBoundedMeasurableOn p'.1 t₀ τ₀ :=
      (mem_outputSet_iff.mp (hy_out' τ₀ hτ₀_gt)).1
    let hu'_τ₀ : IsBoundedMeasurableOn p'.2 t₀ τ₀ :=
      (isValidInputFamily_def U ▸ hU).2.1 t₀ τ₀ p'.2 ht₀_nn hτ₀_gt (hu_in' τ₀ hτ₀_gt)
    let stepFn := hA2_τ τ₀ hτ₀₂ p'.2 (hu_in' τ₀ hτ₀_gt) p'.1 (hy_out' τ₀ hτ₀_gt) hu'_τ₀ hy'_τ₀
    let buildT : ℕ → ℕ → {T : ℝ // T ∈ Ioo t₀ (min (t₀ + 1) τ₀)} :=
      fun i ↦ Nat.rec
        (let hex := stepFn (hybridEllSeq Bbar' C' 0) ((i : ℝ) + 1) (hybridEllSeq Bbar' C' 0)
          (hybridEllSeq_pos Bbar' C' 0) (hybridEllSeq_lt_one hBbar'_pos hC' 0)
          (by positivity) (hybridEllSeq_pos Bbar' C' 0)
         have hℓ0_le : hybridEllSeq Bbar' C' 0 ≤ 1 :=
           (hybridEllSeq_le_half hBbar'_pos hC' 0).trans (by norm_num)
         ⟨hex.choose, hex.choose_spec.1.1,
           lt_of_lt_of_le hex.choose_spec.1.2 (min_le_min_right τ₀ (by linarith))⟩)
        (fun r tPrev ↦
          let θ := min (tPrev.1 - t₀) (hybridEllSeq Bbar' C' (r + 1))
          have hθ : 0 < θ := lt_min (sub_pos.mpr tPrev.2.1) (hybridEllSeq_pos Bbar' C' (r + 1))
          let hex := stepFn (hybridEllSeq Bbar' C' (r + 1))
            (((i : ℝ) + 1) * (2 : ℝ) ^ (r + 1)) θ
            (hybridEllSeq_pos Bbar' C' (r + 1)) (hybridEllSeq_lt_one hBbar'_pos hC' (r + 1))
            (by positivity) hθ
          have hθ_le : θ ≤ 1 := (min_le_right _ _).trans
            ((hybridEllSeq_le_half hBbar'_pos hC' (r + 1)).trans (by norm_num))
          ⟨hex.choose, hex.choose_spec.1.1,
            lt_of_lt_of_le hex.choose_spec.1.2 (min_le_min_right τ₀ (by linarith))⟩)
    let tSeq : ℕ → ℕ → ℝ := fun i r ↦ (buildT i r).1
    let zSeq : ℕ → ℕ → ℝ → EuclideanSpace ℝ (Fin n) :=
      fun i ↦ Nat.rec 0 fun r zPrev ↦
        fixedPointOp sys hreg ht₀_nn ht₀τ₀ hy'_τ₀ hu'_τ₀ (tSeq i r) zPrev
    have hX_eq : ∀ ν : ℕ, X ν y u = zSeq ν ν (tSeq ν ν) := fun ν ↦ dite_eq_left hex
    have htSeq_mem : ∀ i r : ℕ, tSeq i r ∈ Ioc t₀ τ₀ := fun i r ↦
      ⟨(buildT i r).2.1, le_of_lt (lt_of_lt_of_le (buildT i r).2.2 (min_le_right _ _))⟩
    have htSeq_anti : ∀ i : ℕ, Antitone (tSeq i) := by
      intro i
      refine antitone_nat_of_succ_le fun r ↦ le_of_lt ?_
      have h1 := (stepFn (hybridEllSeq Bbar' C' (r + 1)) (((i : ℝ) + 1) * (2 : ℝ) ^ (r + 1))
        (min ((buildT i r).1 - t₀) (hybridEllSeq Bbar' C' (r + 1)))
        (hybridEllSeq_pos Bbar' C' (r + 1)) (hybridEllSeq_lt_one hBbar'_pos hC' (r + 1))
        (by positivity)
        (lt_min (sub_pos.mpr (buildT i r).2.1) (hybridEllSeq_pos Bbar' C' (r + 1)))).choose_spec.1.2
      have h2 : min (t₀ + min ((buildT i r).1 - t₀) (hybridEllSeq Bbar' C' (r + 1))) τ₀ ≤
          (buildT i r).1 :=
        (min_le_left _ _).trans (by
          linarith [min_le_left ((buildT i r).1 - t₀) (hybridEllSeq Bbar' C' (r + 1))])
      exact lt_of_lt_of_le h1 h2
    have htSeq_lt_ell : ∀ i r : ℕ, tSeq i r < t₀ + hybridEllSeq Bbar' C' r := by
      intro i r
      cases r with
      | zero =>
          exact lt_of_lt_of_le
            (stepFn (hybridEllSeq Bbar' C' 0) ((i : ℝ) + 1) (hybridEllSeq Bbar' C' 0)
              (hybridEllSeq_pos Bbar' C' 0) (hybridEllSeq_lt_one hBbar'_pos hC' 0)
              (by positivity) (hybridEllSeq_pos Bbar' C' 0)).choose_spec.1.2
            (min_le_left _ _)
      | succ r =>
          have h1 : tSeq i (r + 1) <
              t₀ + min ((buildT i r).1 - t₀) (hybridEllSeq Bbar' C' (r + 1)) :=
            lt_of_lt_of_le
              (stepFn (hybridEllSeq Bbar' C' (r + 1)) (((i : ℝ) + 1) * (2 : ℝ) ^ (r + 1))
                (min ((buildT i r).1 - t₀) (hybridEllSeq Bbar' C' (r + 1)))
                (hybridEllSeq_pos Bbar' C' (r + 1)) (hybridEllSeq_lt_one hBbar'_pos hC' (r + 1))
                (by positivity)
                (lt_min (sub_pos.mpr (buildT i r).2.1)
                  (hybridEllSeq_pos Bbar' C' (r + 1)))).choose_spec.1.2
              (min_le_left _ _)
          have h2 : min ((buildT i r).1 - t₀) (hybridEllSeq Bbar' C' (r + 1)) ≤
              hybridEllSeq Bbar' C' (r + 1) := min_le_right _ _
          linarith
    have hcontr : ∀ i r : ℕ, ∀ d₁ d₂ : ℝ → EuclideanSpace ℝ (Fin n),
        ContinuousOn d₁ (Icc t₀ (tSeq i r)) → ContinuousOn d₂ (Icc t₀ (tSeq i r)) →
        supNormOn d₁ t₀ (tSeq i r) ≤ ((i : ℝ) + 1) * (2 : ℝ) ^ r →
        supNormOn d₂ t₀ (tSeq i r) ≤ ((i : ℝ) + 1) * (2 : ℝ) ^ r →
        supNormOn
          (fun t ↦ fixedPointOp sys hreg ht₀_nn ht₀τ₀ hy'_τ₀ hu'_τ₀ (tSeq i r) d₁ t -
            fixedPointOp sys hreg ht₀_nn ht₀τ₀ hy'_τ₀ hu'_τ₀ (tSeq i r) d₂ t)
          t₀ (tSeq i r) ≤
          hybridEllSeq Bbar' C' r * supNormOn (fun t ↦ d₁ t - d₂ t) t₀ (tSeq i r) := by
      intro i r d₁ d₂ hd₁ hd₂ hd₁R hd₂R
      cases r with
      | zero =>
          have h0 := (stepFn (hybridEllSeq Bbar' C' 0) ((i : ℝ) + 1) (hybridEllSeq Bbar' C' 0)
            (hybridEllSeq_pos Bbar' C' 0) (hybridEllSeq_lt_one hBbar'_pos hC' 0)
            (by positivity) (hybridEllSeq_pos Bbar' C' 0)).choose_spec.2
            d₁ d₂ hd₁ hd₂ (by simpa [tSeq, buildT] using hd₁R) (by simpa [tSeq, buildT] using hd₂R)
          simpa [tSeq, buildT] using h0
      | succ r =>
          have hs := (stepFn (hybridEllSeq Bbar' C' (r + 1)) (((i : ℝ) + 1) * (2 : ℝ) ^ (r + 1))
            (min ((buildT i r).1 - t₀) (hybridEllSeq Bbar' C' (r + 1)))
            (hybridEllSeq_pos Bbar' C' (r + 1)) (hybridEllSeq_lt_one hBbar'_pos hC' (r + 1))
            (by positivity)
            (lt_min (sub_pos.mpr (buildT i r).2.1)
              (hybridEllSeq_pos Bbar' C' (r + 1)))).choose_spec.2
            d₁ d₂ hd₁ hd₂ (by simpa [tSeq, buildT] using hd₁R) (by simpa [tSeq, buildT] using hd₂R)
          simpa [tSeq, buildT] using hs
    have hPsi' := hA1_τ τ₀ hτ₀₁ p'.2 (hu_in' τ₀ hτ₀_gt) p'.1 (hy_out' τ₀ hτ₀_gt) hu'_τ₀ hy'_τ₀
    have hdiag : ∀ x₀ x, (∀ τ > t₀, IsOutputTrajectoryPair sys t₀ τ x₀ u y x) →
        Tendsto (fun ν ↦ X ν y u) atTop (𝓝 x₀) ∧
        ∃ k₀ : ℕ, supNormOn x t₀ τ₀ < (k₀ : ℝ) + 1 ∧
          ∀ ν ≥ k₀ + 1,
            ‖X ν y u - x (tSeq ν ν)‖ ≤ hybridEllSeq Bbar' C' (ν - 1) * ((k₀ : ℝ) + 1) := by
      intro x₀ x hx_pair
      have hxy'_τ₀ : IsOutputTrajectoryPair sys t₀ τ₀ x₀ p'.2 p'.1 x :=
        isOutputTrajectoryPair_congr_ae (hu_ae' τ₀ hτ₀_gt) (hy_ae' τ₀ hτ₀_gt) (hx_pair τ₀ hτ₀_gt)
      simp_rw [hX_eq]
      exact hybrid_diag_tendsto hreg ht₀_nn ht₀τ₀ hy'_τ₀ hu'_τ₀ hxy'_τ₀ hPsi'
        hBbar'_pos hC' tSeq htSeq_mem htSeq_anti htSeq_lt_ell hcontr
    refine ⟨fun x₀ x hx_pair ↦ (hdiag x₀ x hx_pair).1, fun h hh ↦ ?_⟩
    dsimp only
    let σ : ℝ := h - t₀
    have hσ : 0 < σ := sub_pos.mpr hh
    let flow := closedLoopFlow sys hreg u y
    have hy_all : ∀ r : ℕ, IsBoundedMeasurableOn y t₀ (t₀ + ((r + 1 : ℕ) : ℝ) * σ) := fun r ↦
      have hb : t₀ < t₀ + ((r + 1 : ℕ) : ℝ) * σ := by
        have : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) * σ := by positivity
        linarith
      (mem_outputSet_iff.mp (hy_out _ hb)).1
    have hu_all : ∀ r : ℕ, IsBoundedMeasurableOn u t₀ (t₀ + ((r + 1 : ℕ) : ℝ) * σ) := fun r ↦
      have hb : t₀ < t₀ + ((r + 1 : ℕ) : ℝ) * σ := by
        have : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) * σ := by positivity
        linarith
      (isValidInputFamily_def U ▸ hU).2.1 t₀ _ u ht₀_nn hb (hu_in _ hb)
    have hflow_all : ∀ (r : ℕ) (ζ : EuclideanSpace ℝ (Fin n)),
        let a := t₀ + (r : ℝ) * σ
        let b := t₀ + ((r + 1 : ℕ) : ℝ) * σ
        ∃ z : ℝ → EuclideanSpace ℝ (Fin n),
          IsClosedLoopTrajectory sys a b ζ u y z ∧ z b = flow a b ζ := by
      intro r ζ
      dsimp only
      let a := t₀ + (r : ℝ) * σ
      let b := t₀ + ((r + 1 : ℕ) : ℝ) * σ
      have ht₀a : t₀ ≤ a := by dsimp only [a]; nlinarith [Nat.cast_nonneg (α := ℝ) r]
      have ha : 0 ≤ a := ht₀_nn.trans ht₀a
      have hab : a ≤ b := by dsimp only [a, b]; push_cast; linarith
      exact closedLoopFlow_spec sys hreg ha hab (hLip_u.mono_left ht₀a)
        ((hu_all r).mono_Icc ht₀a le_rfl) ((hy_all r).mono_Icc ht₀a le_rfl) ζ
    refine ⟨exists_hybridObserverTrajectory_of_flow sys t₀ σ hσ u y
        (hybridResetState flow t₀ σ (fun ν ↦ X ν y u)) flow hflow_all,
      fun x₀ x hx_pair xHat hxHat ↦ ?_⟩
    obtain ⟨_, k₀, hx_lt_k₀, hξ_diag⟩ := hdiag x₀ x hx_pair
    have hy_τ₀ : IsBoundedMeasurableOn y t₀ τ₀ := (mem_outputSet_iff.mp (hy_out τ₀ hτ₀_gt)).1
    have hu_τ₀ : IsBoundedMeasurableOn u t₀ τ₀ :=
      (isValidInputFamily_def U ▸ hU).2.1 t₀ τ₀ u ht₀_nn hτ₀_gt (hu_in τ₀ hτ₀_gt)
    have hBbar_ae : ∀ r : ℕ,
        ∀ᵐ s ∂volume.restrict (Icc t₀ (t₀ + ((r + 1 : ℕ) : ℝ) ^ 2)),
          ‖sys.A s (y s) (u s)‖ ≤ Bbar' r := by
      intro r
      have hb : t₀ < t₀ + ((r + 1 : ℕ) : ℝ) ^ 2 := by
        have : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) ^ 2 := by positivity
        linarith
      filter_upwards [hy_ae' _ hb, hu_ae' _ hb, hBbar'_ae r] with s hsy hsu hsB
      simpa [hsy, hsu] using hsB
    have hC_lip : ∀ r : ℕ,
        ∀ᵐ s ∂volume.restrict (Icc t₀ (t₀ + ((r + 1 : ℕ) : ℝ) ^ 2)),
          ∀ (y₁ : EuclideanSpace ℝ (Fin k)) (z₁ z₂ : EuclideanSpace ℝ (Fin n)),
          ‖sys.f s y₁ z₁ (u s) - sys.f s y₁ z₂ (u s)‖ ≤ C' * ‖z₁ - z₂‖ := by
      intro r
      have hb : t₀ < t₀ + ((r + 1 : ℕ) : ℝ) ^ 2 := by
        have : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) ^ 2 := by positivity
        linarith
      filter_upwards [hu_ae' _ hb, ae_restrict_mem measurableSet_Icc] with s hsu hs y₁ z₁ z₂
      rw [hsu]
      exact hLip'.choose_spec.2 s hs.1 y₁ z₁ z₂
    exact hybridObserver_converges hreg ht₀_nn hτ₀_gt hτ₀_le_1 hσ hy_τ₀ hu_τ₀ hy_all hu_all
      hLip_u hx_pair hBbar'_pos hBbar'_mono hC' hBbar_ae hC_lip htSeq_mem htSeq_lt_ell
      hx_lt_k₀ hξ_diag xHat hxHat

end HybridConvergence

end Papers.arxiv_1803_08386
