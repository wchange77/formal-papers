module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesús J. Domenech, Samir Genaim,
   "Termination Analysis of Programs with Multiphase Control-Flow", arXiv:2109.04630,
   https://arxiv.org/abs/2109.04630, DOI: https://doi.org/10.4204/EPTCS.344.2. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_04630.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Multiphase Ranking Functions, Nested Ranking Functions, and Displacement Witnesses

This module formalizes the Section 2 equivalence theorems for rational Single-Path
Linear-Constraint (SLC) loops from *Termination Analysis of Programs with Multiphase
Control-Flow* (`arXiv:2109.04630`, `main.tex`, lines 430–533),
using algebraic Farkas' lemma over `ℚ` from `CslibFrontier`.

## Main definitions

* `Papers.arxiv_2109_04630.IsDispChain`, `DispWitness`, `HasDispChain`: satisfying assignments
  of the depth-`d` displacement linear constraint system (`main.tex:527-532`).

## Main results

* `not_exists_isMPhiRF_of_dispWitness`: any satisfying assignment of the depth-`d` displacement
  linear constraint system certifies the non-existence of a depth-`d` MΦRF (`main.tex:529-532`).
* `exists_isNRF_of_not_dispWitness`: unsatisfiability of the depth-`d` displacement system yields
  a depth-`d` Nested Ranking Function via Farkas' lemma (`main.tex:452-455, 527-532`).
* `exists_isMPhiRF_iff_not_dispWitness`: depth-`d` MΦRF existence is equivalent to
  unsatisfiability of the depth-`d` displacement constraint system (`main.tex:527-532`).
* `exists_isMPhiRF_iff_exists_isNRF`: MΦRFs and Nested Ranking Functions have the exact same
  power at every depth `d` for rational SLC loops (`main.tex:452-455`).
* `exists_isMPhiRF_not_isNRF`: Nested Ranking Functions form a strict subclass of MΦRFs
  (`main.tex:453-455`).
* `exists_isMPhiRF_iff_exists_isLLRF`: MΦRFs and general Lexicographic-Linear Ranking Functions
  have the same power for rational SLC loops (`main.tex:457-458`).
-/

public section

open Matrix

namespace Papers.arxiv_2109_04630

/-! ### Displacement Chains and Linear Constraint System Witnesses -/

section DisplacementSystem

variable {m n : ℕ}

/-- A length-`d` displacement chain `(x, y₀, y₁, ..., y_d)` for a displacement loop `D`
(`main.tex:527-532`): `(x, y₀) ∈ D` and every consecutive pair `(y_k, y_{k+1})` lies in the
recession cone `D.matX *ᵥ y_k + D.matY *ᵥ y_{k+1} ≤ 0`. -/
def IsDispChain (D : DispLoop ℚ m n) (d : ℕ) (x : Fin n → ℚ)
    (y : Fin (d + 1) → Fin n → ℚ) : Prop :=
  D.mem x (y 0) ∧ ∀ k : Fin d, D.homMem (y k.castSucc) (y k.succ)

/-- Characterization of `IsDispChain`. -/
theorem isDispChain_iff {D : DispLoop ℚ m n} {d : ℕ} {x : Fin n → ℚ}
    {y : Fin (d + 1) → Fin n → ℚ} :
    IsDispChain D d x y ↔ D.mem x (y 0) ∧ ∀ k : Fin d, D.homMem (y k.castSucc) (y k.succ) := by
  rfl

/-- A satisfying assignment of the depth-`d` displacement linear constraint system for `D`,
serving as an explicit witness that `D` admits no MΦRF of depth `d` (`main.tex:529-532`). -/
@[ext]
structure DispWitness (D : DispLoop ℚ m n) (d : ℕ) where
  /-- Initial state vector `x`. -/
  state : Fin n → ℚ
  /-- Displacement chain `y₀, ..., y_d`. -/
  disps : Fin (d + 1) → Fin n → ℚ
  /-- Proof that `(state, disps)` satisfies the linear constraint system. -/
  isChain : IsDispChain D d state disps

/-- Predicate asserting that `(x, y₀)` extends to a length-`d` displacement chain. -/
def HasDispChain (D : DispLoop ℚ m n) (d : ℕ) (x y₀ : Fin n → ℚ) : Prop :=
  ∃ y : Fin (d + 1) → Fin n → ℚ, y 0 = y₀ ∧ IsDispChain D d x y

/-- Characterization of `HasDispChain`. -/
theorem hasDispChain_iff {D : DispLoop ℚ m n} {d : ℕ} {x y₀ : Fin n → ℚ} :
    HasDispChain D d x y₀ ↔ ∃ y : Fin (d + 1) → Fin n → ℚ, y 0 = y₀ ∧ IsDispChain D d x y := by
  rfl

/-- Helper: adding a single linear constraint `a ⬝ᵥ x + b ⬝ᵥ y ≤ c` to a displacement loop. -/
private def DispLoop.addRow (D : DispLoop ℚ m n) (a b : Fin n → ℚ) (c : ℚ) :
    DispLoop ℚ (m + 1) n where
  matX := Matrix.of fun i j ↦ Fin.lastCases (a j) (fun k ↦ D.matX k j) i
  matY := Matrix.of fun i j ↦ Fin.lastCases (b j) (fun k ↦ D.matY k j) i
  rhs := Fin.lastCases c D.rhs

private theorem DispLoop.addRow_mem_iff (D : DispLoop ℚ m n) (a b : Fin n → ℚ) (c : ℚ)
    (x y : Fin n → ℚ) :
    (D.addRow a b c).mem x y ↔ D.mem x y ∧ a ⬝ᵥ x + b ⬝ᵥ y ≤ c := by
  rw [DispLoop.mem_iff, DispLoop.mem_iff]
  constructor
  · intro h
    refine ⟨fun k ↦ ?_, ?_⟩
    · simpa [DispLoop.addRow, mulVec, dotProduct] using h k.castSucc
    · simpa [DispLoop.addRow, mulVec, dotProduct] using h (Fin.last m)
  · rintro ⟨hD, hlast⟩ i
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simpa [DispLoop.addRow, mulVec, dotProduct] using hlast
    · simpa [DispLoop.addRow, mulVec, dotProduct] using hD k

private theorem DispLoop.addRow_homMem_iff (D : DispLoop ℚ m n) (a b : Fin n → ℚ) (c : ℚ)
    (u v : Fin n → ℚ) :
    (D.addRow a b c).homMem u v ↔ D.homMem u v ∧ a ⬝ᵥ u + b ⬝ᵥ v ≤ 0 := by
  rw [DispLoop.homMem_iff, DispLoop.homMem_iff]
  constructor
  · intro h
    refine ⟨fun k ↦ ?_, ?_⟩
    · simpa [DispLoop.addRow, mulVec, dotProduct] using h k.castSucc
    · simpa [DispLoop.addRow, mulVec, dotProduct] using h (Fin.last m)
  · rintro ⟨hD, hlast⟩ i
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simpa [DispLoop.addRow, mulVec, dotProduct] using hlast
    · simpa [DispLoop.addRow, mulVec, dotProduct] using hD k

/-- Along any displacement chain `(x, y₀, ..., y_d)`, if an affine function `ρ` is non-increasing
on all transitions of `D`, then `ρ.coeff ⬝ᵥ y_k ≤ 0` for every `k : Fin (d + 1)`. -/
private theorem dotProduct_disp_nonpos_of_noninc {D : DispLoop ℚ m n} {d : ℕ}
    {x : Fin n → ℚ} {y : Fin (d + 1) → Fin n → ℚ}
    (hchain : IsDispChain D d x y) {ρ : AffineFun ℚ n}
    (hnoninc : ∀ u v, D.mem u v → 0 ≤ ρ.eval u - ρ.eval (u + v)) (k : Fin (d + 1)) :
    ρ.coeff ⬝ᵥ y k ≤ 0 := by
  by_cases hk : k.val = 0
  · have hk0 : k = 0 := Fin.ext hk
    subst hk0
    have h0 := hnoninc x (y 0) hchain.1
    rw [AffineFun.eval_sub_eval_add] at h0
    linarith
  · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk
    let j : Fin d := ⟨k.val - 1, by omega⟩
    have hj_succ : j.succ = k := Fin.ext (by simp [j]; omega)
    have hhom : D.homMem (y j.castSucc) (y k) := hj_succ ▸ hchain.2 j
    by_contra hpos
    push Not at hpos
    let t : ℚ := (|ρ.coeff ⬝ᵥ y 0| + 1) / (ρ.coeff ⬝ᵥ y k)
    have ht0 : 0 ≤ t := by positivity
    have hmem : D.mem (x + t • y j.castSucc) (y 0 + t • y k) :=
      D.mem_add_smul_homMem hchain.1 hhom ht0
    have hstep := hnoninc _ _ hmem
    rw [AffineFun.eval_sub_eval_add, dotProduct_add, dotProduct_smul, smul_eq_mul] at hstep
    have hmul : t * (ρ.coeff ⬝ᵥ y k) = |ρ.coeff ⬝ᵥ y 0| + 1 :=
      div_mul_cancel₀ _ hpos.ne'
    have habs : -(ρ.coeff ⬝ᵥ y 0) ≤ |ρ.coeff ⬝ᵥ y 0| := neg_le_abs _
    linarith

/-- No MΦRF of depth `d` can exist if the depth-`d` displacement linear constraint system has a
satisfying assignment (`main.tex:529-532`). -/
theorem not_exists_isMPhiRF_of_dispWitness {D : DispLoop ℚ m n} {d : ℕ}
    (w : DispWitness D d) : ¬∃ ρ : Fin d → AffineFun ℚ n, IsMPhiRF D.toSLC.step ρ := by
  rintro ⟨ρ, hρ⟩
  induction d generalizing m with
  | zero =>
    have hstep : D.toSLC.step w.state (w.state + w.disps 0) :=
      (D.mem_iff_toSLC_step _ _).mp w.isChain.1
    obtain ⟨i, _⟩ := (isMPhiRF_iff.mp hρ) w.state (w.state + w.disps 0) hstep
    exact i.elim0
  | succ d ih =>
    have hnoninc : ∀ u v, D.mem u v → 0 ≤ (ρ 0).eval u - (ρ 0).eval (u + v) := by
      intro u v huv
      have hstep := (D.mem_iff_toSLC_step u v).mp huv
      have hdrop : 1 ≤ (ρ 0).eval u - (ρ 0).eval (u + v) :=
        isMPhiRF_first_decreases (Nat.zero_lt_succ d) hρ hstep
      linarith
    have hle : ∀ k : Fin (d + 2), (ρ 0).coeff ⬝ᵥ w.disps k ≤ 0 :=
      dotProduct_disp_nonpos_of_noninc w.isChain hnoninc
    have h0drop : (ρ 0).coeff ⬝ᵥ w.disps 0 ≤ -1 := by
      have hstep := (D.mem_iff_toSLC_step w.state (w.disps 0)).mp w.isChain.1
      have h1 : 1 ≤ (ρ 0).eval w.state - (ρ 0).eval (w.state + w.disps 0) :=
        isMPhiRF_first_decreases (Nat.zero_lt_succ d) hρ hstep
      rw [AffineFun.eval_sub_eval_add] at h1
      linarith
    -- Shift along `w.disps 0` so `(ρ 0).eval x' ≤ -1`, forcing phase 0 to be inactive on `D'`.
    let T : ℚ := max 0 (((ρ 0).eval w.state + 1) / -((ρ 0).coeff ⬝ᵥ w.disps 0))
    have hT0 : 0 ≤ T := le_max_left _ _
    let D' : DispLoop ℚ (m + 1) n := D.addRow (ρ 0).coeff 0 (-1 - (ρ 0).const)
    let x' : Fin n → ℚ := w.state + T • w.disps 0
    let y' : Fin (d + 1) → Fin n → ℚ := fun j ↦ w.disps j.castSucc + T • w.disps j.succ
    have hchain' : IsDispChain D' d x' y' := by
      refine ⟨(D.addRow_mem_iff _ _ _ _ _).mpr ⟨?_, ?_⟩, fun k ↦
        (D.addRow_homMem_iff _ _ _ _ _).mpr ⟨?_, ?_⟩⟩
      · exact D.mem_add_smul_homMem w.isChain.1 (w.isChain.2 0) hT0
      · simp only [x', zero_dotProduct, add_zero, dotProduct_add, dotProduct_smul, smul_eq_mul]
        have hTge : ((ρ 0).eval w.state + 1) / -((ρ 0).coeff ⬝ᵥ w.disps 0) ≤ T := le_max_right _ _
        have hpos : 0 < -((ρ 0).coeff ⬝ᵥ w.disps 0) := by linarith
        have hmul : (ρ 0).eval w.state + 1 ≤ T * -((ρ 0).coeff ⬝ᵥ w.disps 0) :=
          (div_le_iff₀ hpos).mp hTge
        have heval := (ρ 0).eval_eq_dotProduct_add w.state
        linarith
      · exact D.homMem_add_smul (w.isChain.2 k.castSucc) (w.isChain.2 k.succ) hT0
      · simp only [y', zero_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul]
        have h1 := hle k.castSucc.castSucc
        have h2 := hle k.castSucc.succ
        nlinarith
    have hρ' : IsMPhiRF D'.toSLC.step (fun j : Fin d ↦ ρ j.succ) := by
      rw [isMPhiRF_iff]
      intro u u' huu'
      have hmem' : D'.mem u (u' - u) := by
        rw [D'.mem_iff_toSLC_step, add_sub_cancel]
        exact huu'
      obtain ⟨hDmem, hneg0⟩ := (D.addRow_mem_iff _ _ _ _ _).mp hmem'
      have hDstep : D.toSLC.step u u' := by
        rw [D.mem_iff_toSLC_step] at hDmem
        simpa [add_sub_cancel] using hDmem
      obtain ⟨i, hi_nn, hdec, hprev⟩ := (isMPhiRF_iff.mp hρ) u u' hDstep
      have hρ0_neg : (ρ 0).eval u < 0 := by
        simp only [zero_dotProduct, add_zero] at hneg0
        have heval := (ρ 0).eval_eq_dotProduct_add u
        linarith
      have hi_ne : i ≠ 0 := by
        intro h0
        subst h0
        linarith
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi_ne
      exact ⟨j, hi_nn,
        fun r hr ↦ hdec r.succ (Fin.succ_le_succ_iff.mpr hr),
        fun r hr ↦ hprev r.succ (Fin.succ_lt_succ_iff.mpr hr)⟩
    exact ih ⟨x', y', hchain'⟩ (fun j : Fin d ↦ ρ j.succ) hρ'

/-- Unsatisfiability of the depth-`d` displacement linear constraint system implies existence of
a depth-`d` Nested Ranking Function via a single application of Farkas' lemma
(`main.tex:452-455, 527-532`). -/
theorem exists_isNRF_of_not_dispWitness {D : DispLoop ℚ m n} {d : ℕ}
    (h : ¬ Nonempty (DispWitness D d)) :
    ∃ ρ : Fin d → AffineFun ℚ n, IsNRF D.toSLC.step ρ := by
  classical
  cases d with
  | zero =>
    refine ⟨Fin.elim0, isNRF_iff.mpr fun x x' hstep ↦ ?_⟩
    exfalso
    apply h
    refine ⟨⟨x, fun _ ↦ x' - x, ?_, fun k ↦ k.elim0⟩⟩
    rw [D.mem_iff_toSLC_step, add_sub_cancel]
    exact hstep
  | succ p =>
    -- Assemble the single block matrix system `H *ᵥ z ≤ b` for `(x, y₀, ..., y_{p+1})`.
    let H : Matrix (Fin (p + 2) × Fin m) (Fin (p + 3) × Fin n) ℚ :=
      Matrix.of fun (r, i) (c, j) ↦
        (if c = r.castSucc then D.matX i j else 0) +
        (if c = r.succ then D.matY i j else 0)
    let b : Fin (p + 2) × Fin m → ℚ :=
      fun (r, i) ↦ if r = 0 then D.rhs i else 0
    have hmul : ∀ (z : Fin (p + 3) × Fin n → ℚ) (r : Fin (p + 2)) (i : Fin m),
        (H *ᵥ z) (r, i) =
          (D.matX *ᵥ fun j ↦ z (r.castSucc, j)) i +
          (D.matY *ᵥ fun j ↦ z (r.succ, j)) i := by
      intro z r i
      simp only [H, mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, add_mul,
        Finset.sum_add_distrib, ite_mul, zero_mul]
      congr 1
      · rw [Finset.sum_eq_single r.castSucc]
        · simp
        · intro c _ hc
          exact Finset.sum_eq_zero fun j _ ↦ by simp [hc]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_single r.succ]
        · simp
        · intro c _ hc
          exact Finset.sum_eq_zero fun j _ ↦ by simp [hc]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    have hinfeas : ¬∃ z, H *ᵥ z ≤ b := by
      rintro ⟨z, hz⟩
      apply h
      refine ⟨⟨fun j ↦ z (0, j), fun k j ↦ z (k.succ, j), ?_, ?_⟩⟩
      · rw [DispLoop.mem_iff]
        intro i
        have h0 := hz (0, i)
        rw [hmul] at h0
        simpa [b] using h0
      · intro k
        rw [DispLoop.homMem_iff]
        intro i
        have hk := hz (k.succ, i)
        rw [hmul] at hk
        simpa [b] using hk
    obtain ⟨μ, hμ_nn, hμH, hμb⟩ := (Matrix.not_exists_mulVec_le_iff H b).mp hinfeas
    -- Rescale `μ` so that `μ₀ ⬝ᵥ D.rhs = -1`.
    have hμb_eq : μ ⬝ᵥ b = (fun i ↦ μ (0, i)) ⬝ᵥ D.rhs := by
      simp only [dotProduct, b, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (0 : Fin (p + 2))]
      · simp
      · intro r _ hr
        exact Finset.sum_eq_zero fun i _ ↦ by simp [hr]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [hμb_eq] at hμb
    let scale : ℚ := (-((fun i ↦ μ (0, i)) ⬝ᵥ D.rhs))⁻¹
    have hscale_pos : 0 < scale := inv_pos.mpr (by linarith)
    let lam : Fin (p + 2) → Fin m → ℚ := fun r i ↦ scale * μ (r, i)
    have hlam_nn : ∀ r i, 0 ≤ lam r i :=
      fun r i ↦ mul_nonneg hscale_pos.le (hμ_nn (r, i))
    have hlam0_rhs : lam 0 ⬝ᵥ D.rhs = -1 := by
      have hne : (fun i ↦ μ (0, i)) ⬝ᵥ D.rhs ≠ 0 := hμb.ne
      calc lam 0 ⬝ᵥ D.rhs = scale * ((fun i ↦ μ (0, i)) ⬝ᵥ D.rhs) := by
            simp only [lam, dotProduct, Finset.mul_sum, mul_assoc]
        _ = -1 := by
            simp only [scale, inv_neg, neg_mul, inv_mul_cancel₀ hne]
    -- Extract the column-cancellation identities from `μ ᵥ* H = 0`.
    have hcol : ∀ (c : Fin (p + 3)) (j : Fin n),
        (∑ r : Fin (p + 2), if c = r.castSucc then (lam r ᵥ* D.matX) j else 0) +
        (∑ r : Fin (p + 2), if c = r.succ then (lam r ᵥ* D.matY) j else 0) = 0 := by
      intro c j
      have hcj := congr_fun hμH (c, j)
      simp only [vecMul, dotProduct, H, Matrix.of_apply, Pi.zero_apply, Fintype.sum_prod_type,
        mul_add, Finset.sum_add_distrib, mul_ite, mul_zero] at hcj
      have hscaled : scale * ((∑ r : Fin (p + 2), ∑ i : Fin m,
          if c = r.castSucc then μ (r, i) * D.matX i j else 0) +
        (∑ r : Fin (p + 2), ∑ i : Fin m,
          if c = r.succ then μ (r, i) * D.matY i j else 0)) = 0 := by
        rw [hcj, mul_zero]
      rw [mul_add, Finset.mul_sum, Finset.mul_sum] at hscaled
      convert hscaled using 2 <;>
        · refine Finset.sum_congr rfl fun r _ ↦ ?_
          split_ifs
          · simp only [lam, vecMul, dotProduct, Finset.mul_sum, mul_assoc]
          · simp
    have hcol0 : lam 0 ᵥ* D.matX = 0 := by
      ext j
      have h0 := hcol 0 j
      have hs1 : (∑ r : Fin (p + 2), if (0 : Fin (p + 3)) = r.castSucc then
          (lam r ᵥ* D.matX) j else 0) = (lam 0 ᵥ* D.matX) j := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro r _ hr
          have hne : (0 : Fin (p + 3)) ≠ r.castSucc := fun heq ↦
            hr (Fin.ext (congr_arg Fin.val heq).symm)
          simp only [hne, ↓reduceIte]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      have hs2 : (∑ r : Fin (p + 2), if (0 : Fin (p + 3)) = r.succ then
          (lam r ᵥ* D.matY) j else 0) = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hne : (0 : Fin (p + 3)) ≠ r.succ := (Fin.succ_ne_zero r).symm
        simp only [hne, ↓reduceIte]
      rw [hs1, hs2, add_zero] at h0
      exact h0
    have hcolMid : ∀ k : Fin (p + 1),
        lam k.succ ᵥ* D.matX + lam k.castSucc ᵥ* D.matY = 0 := by
      intro k
      ext j
      have hm := hcol k.succ.castSucc j
      have hs1 : (∑ r : Fin (p + 2), if k.succ.castSucc = r.castSucc then
          (lam r ᵥ* D.matX) j else 0) = (lam k.succ ᵥ* D.matX) j := by
        rw [Finset.sum_eq_single k.succ]
        · simp
        · intro r _ hr
          have hne : k.succ.castSucc ≠ r.castSucc := fun heq ↦
            hr (Fin.ext (congr_arg Fin.val heq).symm)
          simp only [hne, ↓reduceIte]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      have hs2 : (∑ r : Fin (p + 2), if k.succ.castSucc = r.succ then
          (lam r ᵥ* D.matY) j else 0) = (lam k.castSucc ᵥ* D.matY) j := by
        rw [Finset.sum_eq_single k.castSucc]
        · simp
        · intro r _ hr
          have hne : k.succ.castSucc ≠ r.succ := fun heq ↦ by
            have hv : k.val + 1 = r.val + 1 := by simpa using congr_arg Fin.val heq
            exact hr (Fin.ext (by simp; omega))
          simp only [hne, ↓reduceIte]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      rw [hs1, hs2] at hm
      exact hm
    have hcolLast : lam (Fin.last (p + 1)) ᵥ* D.matY = 0 := by
      ext j
      have hL := hcol (Fin.last (p + 2)) j
      have hs1 : (∑ r : Fin (p + 2), if Fin.last (p + 2) = r.castSucc then
          (lam r ᵥ* D.matX) j else 0) = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hne : Fin.last (p + 2) ≠ r.castSucc := fun heq ↦ by
          have hv : p + 2 = r.val := by simpa using congr_arg Fin.val heq
          omega
        simp only [hne, ↓reduceIte]
      have hs2 : (∑ r : Fin (p + 2), if Fin.last (p + 2) = r.succ then
          (lam r ᵥ* D.matY) j else 0) = (lam (Fin.last (p + 1)) ᵥ* D.matY) j := by
        rw [Finset.sum_eq_single (Fin.last (p + 1))]
        · simp
        · intro r _ hr
          have hne : Fin.last (p + 2) ≠ r.succ := fun heq ↦ by
            have hv : p + 2 = r.val + 1 := by simpa using congr_arg Fin.val heq
            exact hr (Fin.ext (by simp; omega))
          simp only [hne, ↓reduceIte]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      rw [hs1, hs2, zero_add] at hL
      exact hL
    -- Define the depth-`(p + 1)` NRF directly from `lam 1, ..., lam (p + 1)` with constant shift.
    let f : Fin (p + 1) → AffineFun ℚ n := fun k ↦
      ⟨-(lam k.succ ᵥ* D.matX), lam k.succ ⬝ᵥ D.rhs + ((p - k.val : ℕ) : ℚ)⟩
    refine ⟨f, isNRF_iff.mpr fun x x' hstep ↦ ?_⟩
    have hmem : D.mem x (x' - x) := by
      rw [D.mem_iff_toSLC_step, add_sub_cancel]
      exact hstep
    set y := x' - x
    have hdot_le : ∀ r : Fin (p + 2),
        (lam r ᵥ* D.matX) ⬝ᵥ x + (lam r ᵥ* D.matY) ⬝ᵥ y ≤ lam r ⬝ᵥ D.rhs := by
      intro r
      have h1 : lam r ⬝ᵥ (D.matX *ᵥ x + D.matY *ᵥ y) ≤ lam r ⬝ᵥ D.rhs :=
        dotProduct_le_dotProduct_of_nonneg_left (D.mem_iff x y |>.mp hmem) (hlam_nn r)
      rwa [dotProduct_add, dotProduct_mulVec, dotProduct_mulVec] at h1
    refine ⟨Nat.zero_lt_succ p, ?_, ?_, ?_⟩
    · -- First component decreases by at least 1.
      have h0 := hdot_le 0
      rw [hcol0, zero_dotProduct, zero_add, hlam0_rhs] at h0
      have hm0 := hcolMid 0
      have hY0 : lam 0 ᵥ* D.matY = -(lam (0 : Fin (p + 1)).succ ᵥ* D.matX) :=
        eq_neg_of_add_eq_zero_right hm0
      rw [hY0, neg_dotProduct] at h0
      have hdrop : (f 0).eval x - (f 0).eval x' = (lam (0 : Fin (p + 1)).succ ᵥ* D.matX) ⬝ᵥ y := by
        have hxy : x' = x + y := (add_sub_cancel x x').symm
        rw [hxy, AffineFun.eval_sub_eval_add]
        simp [f]
      rw [show (⟨0, Nat.zero_lt_succ p⟩ : Fin (p + 1)) = 0 from rfl, hdrop]
      linarith
    · -- Nested decrease for every `i > 0`.
      intro i hi
      let iPrev : Fin (p + 1) := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
      have hi_eq : iPrev.succ = i.castSucc := Fin.ext (by simp [iPrev]; omega)
      have hle := hdot_le iPrev.succ
      have hm := hcolMid ⟨i.val, i.isLt⟩
      have hmid : lam i.succ ᵥ* D.matX + lam iPrev.succ ᵥ* D.matY = 0 := by
        simpa [hi_eq] using hm
      have hY : lam iPrev.succ ᵥ* D.matY = -(lam i.succ ᵥ* D.matX) :=
        eq_neg_of_add_eq_zero_right hmid
      rw [hY, neg_dotProduct] at hle
      have hdrop : (f i).eval x - (f i).eval x' = (lam i.succ ᵥ* D.matX) ⬝ᵥ y := by
        have hxy : x' = x + y := (add_sub_cancel x x').symm
        rw [hxy, AffineFun.eval_sub_eval_add]
        simp [f]
      have hprev_eval : (f iPrev).eval x =
          -((lam iPrev.succ ᵥ* D.matX) ⬝ᵥ x) +
            lam iPrev.succ ⬝ᵥ D.rhs + ((p - iPrev.val : ℕ) : ℚ) := by
        rw [AffineFun.eval_eq_dotProduct_add]
        simp [f, neg_dotProduct, add_assoc]
      have hshift_ge : (1 : ℚ) ≤ ((p - iPrev.val : ℕ) : ℚ) := by
        have h1 : 1 ≤ p - iPrev.val := by
          simp only [iPrev]
          omega
        exact_mod_cast h1
      rw [hdrop]
      change 1 ≤ (lam i.succ ᵥ* D.matX) ⬝ᵥ y + (f iPrev).eval x
      rw [hprev_eval]
      linarith
    · -- Last component is nonnegative on all enabled states.
      have hL := hdot_le (Fin.last (p + 1))
      rw [hcolLast, zero_dotProduct, add_zero] at hL
      have hlast_eq : (⟨p + 1 - 1, Nat.sub_lt (Nat.zero_lt_succ p) Nat.zero_lt_one⟩ :
          Fin (p + 1)) = Fin.last p := Fin.ext (by simp)
      rw [hlast_eq]
      have hsuc : (Fin.last p).succ = Fin.last (p + 1) := Fin.ext (by simp)
      rw [AffineFun.eval_eq_dotProduct_add]
      simp only [f, neg_dotProduct, Fin.val_last, Nat.sub_self, Nat.cast_zero, add_zero, hsuc]
      linarith

/-- Equivalence between depth-`d` MΦRFs, depth-`d` NRFs, and unsatisfiability of the depth-`d`
displacement linear constraint system for rational SLC loops (`main.tex:452-455, 527-532`). -/
theorem exists_isMPhiRF_iff_not_dispWitness (L : SLCLoop ℚ m n) (d : ℕ) :
    (∃ ρ : Fin d → AffineFun ℚ n, IsMPhiRF L.step ρ) ↔ ¬ Nonempty (DispWitness L.toDisp d) := by
  constructor
  · intro hM hW
    obtain ⟨w⟩ := hW
    have hM' : ∃ ρ : Fin d → AffineFun ℚ n, IsMPhiRF L.toDisp.toSLC.step ρ := by
      simpa using hM
    exact not_exists_isMPhiRF_of_dispWitness w hM'
  · intro hno
    obtain ⟨ρ, hρ⟩ := exists_isNRF_of_not_dispWitness hno
    refine ⟨ρ, isNRF_imp_isMPhiRF ?_⟩
    simpa using hρ

/-- For rational SLC loops, MΦRFs and Nested Ranking Functions have the exact same power at every
depth `d` (`main.tex:452-455`). -/
theorem exists_isMPhiRF_iff_exists_isNRF (L : SLCLoop ℚ m n) (d : ℕ) :
    (∃ ρ : Fin d → AffineFun ℚ n, IsMPhiRF L.step ρ) ↔
      (∃ ρ : Fin d → AffineFun ℚ n, IsNRF L.step ρ) := by
  constructor
  · intro hM
    have hno := (exists_isMPhiRF_iff_not_dispWitness L d).mp hM
    obtain ⟨ρ, hρ⟩ := exists_isNRF_of_not_dispWitness hno
    exact ⟨ρ, by simpa using hρ⟩
  · rintro ⟨ρ, hρ⟩
    exact ⟨ρ, isNRF_imp_isMPhiRF hρ⟩

/-- Strictness of the inclusion NRF ⊂ MΦRF (`main.tex:453-455`): there exist a rational SLC loop
and a depth-2 MΦRF that is not a Nested Ranking Function. -/
theorem exists_isMPhiRF_not_isNRF :
    ∃ (L : SLCLoop ℚ 5 2) (ρ : Fin 2 → AffineFun ℚ 2),
      IsMPhiRF L.step ρ ∧ ¬ IsNRF L.step ρ := by
  -- Loop: `x ≥ 0, x' = x + y, y' = y - 1`.
  let L : SLCLoop ℚ 5 2 :=
    { matX := Matrix.of ![![-1, 0], ![-1, -1], ![1, 1], ![0, -1], ![0, 1]]
      matX' := Matrix.of ![![0, 0], ![1, 0], ![-1, 0], ![0, 1], ![0, -1]]
      rhs := ![0, 0, 0, -1, 1] }
  -- `ρ₀(x, y) = y + 1`, `ρ₁(x, y) = 2 * x`.
  let ρ : Fin 2 → AffineFun ℚ 2 := ![⟨![0, 1], 1⟩, ⟨![2, 0], 0⟩]
  have hstep_iff : ∀ u v : Fin 2 → ℚ,
      L.step u v ↔ 0 ≤ u 0 ∧ v 0 = u 0 + u 1 ∧ v 1 = u 1 - 1 := by
    intro u v
    rw [SLCLoop.step_iff]
    constructor
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
      simp only [L, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Pi.add_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hx, hx', hy'⟩ i
      fin_cases i <;>
        simp [L, mulVec, dotProduct, Fin.sum_univ_two] <;> linarith
  refine ⟨L, ρ, isMPhiRF_iff.mpr ?_, ?_⟩
  · intro u v huv
    obtain ⟨hx, hx', hy'⟩ := (hstep_iff u v).mp huv
    by_cases hy : 0 ≤ u 1 + 1
    · refine ⟨0, ?_, ?_, fun j hj ↦ (Nat.not_lt_zero j.val hj).elim⟩
      · simp [ρ, dotProduct, Fin.sum_univ_two]; linarith
      · intro j hj
        have hj0 : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj)
        subst hj0
        simp [ρ, dotProduct, Fin.sum_univ_two]; linarith
    · push Not at hy
      refine ⟨1, ?_, ?_, ?_⟩
      · simp [ρ, dotProduct, Fin.sum_univ_two]; linarith
      · intro j _
        fin_cases j <;> simp [ρ, dotProduct, Fin.sum_univ_two] <;> linarith
      · intro j hj
        have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj)
        subst hj0
        simp [ρ, dotProduct, Fin.sum_univ_two]; linarith
  · intro hN
    -- At `u = (0, 2), v = (2, 1)`, `ρ₁(u) - ρ₁(v) + ρ₀(u) = -4 + 3 = -1 < 1`.
    let u : Fin 2 → ℚ := ![0, 2]
    let v : Fin 2 → ℚ := ![2, 1]
    have huv : L.step u v :=
      (hstep_iff u v).mpr ⟨by simp [u], by simp [u, v], by simp [u, v]; norm_num⟩
    obtain ⟨_, _, hnest, _⟩ := (isNRF_iff.mp hN) u v huv
    have h1 := hnest 1 Nat.zero_lt_one
    simp [ρ, u, v, dotProduct, Fin.sum_univ_two] at h1

end DisplacementSystem

/-! ### Equivalence of MΦRFs and General LLRFs for Rational SLC Loops -/

section LLRFEquivalence

variable {m n : ℕ}

/-- A rational SLC loop admitting a depth-`d` LLRF cannot have a displacement witness of depth
`2^d - 1` (`main.tex:457-458`). -/
theorem not_dispWitness_of_isLLRF {D : DispLoop ℚ m n} {d : ℕ}
    {ρ : Fin d → AffineFun ℚ n} (h : IsLLRF D.toSLC.step ρ) :
    ¬ Nonempty (DispWitness D (2 ^ d - 1)) := by
  induction d generalizing m with
  | zero =>
    rintro ⟨w⟩
    have hstep := (D.mem_iff_toSLC_step w.state (w.disps 0)).mp w.isChain.1
    obtain ⟨i, _⟩ := (isLLRF_iff.mp h) w.state (w.state + w.disps 0) hstep
    exact i.elim0
  | succ d ih =>
    rintro ⟨w⟩
    set M := 2 ^ d - 1
    have hpow : 2 ^ (d + 1) - 1 = 2 * M + 1 := by
      have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
      omega
    -- First component `ρ 0` is non-increasing on every transition of `D`.
    have hnoninc : ∀ u v, D.mem u v → 0 ≤ (ρ 0).eval u - (ρ 0).eval (u + v) := by
      intro u v huv
      have hstep := (D.mem_iff_toSLC_step u v).mp huv
      obtain ⟨i, _, hdec, hprev⟩ := (isLLRF_iff.mp h) u (u + v) hstep
      by_cases hi : i = 0
      · subst hi; linarith
      · exact hprev 0 (Fin.pos_of_ne_zero hi)
    have hle : ∀ k : Fin (2 ^ (d + 1) - 1 + 1), (ρ 0).coeff ⬝ᵥ w.disps k ≤ 0 :=
      dotProduct_disp_nonpos_of_noninc w.isChain hnoninc
    by_cases hex : ∃ k : Fin (M + 1), (ρ 0).coeff ⬝ᵥ w.disps ⟨k.val, by omega⟩ < 0
    · -- Case 2: some `k₀ ≤ M` has `(ρ 0).coeff ⬝ᵥ y_{k₀} < 0`; shift into `{ρ₀(u) ≤ -1}`.
      obtain ⟨k₀, hk₀_neg⟩ := hex
      let T : ℚ := max 0 (((ρ 0).eval w.state + 1) / -((ρ 0).coeff ⬝ᵥ w.disps ⟨k₀.val, by omega⟩))
      have hT0 : 0 ≤ T := le_max_left _ _
      let D' : DispLoop ℚ (m + 1) n := D.addRow (ρ 0).coeff 0 (-1 - (ρ 0).const)
      let x' : Fin n → ℚ := w.state + T • w.disps ⟨k₀.val, by omega⟩
      let y' : Fin (M + 1) → Fin n → ℚ := fun j ↦
        w.disps ⟨j.val, by omega⟩ + T • w.disps ⟨k₀.val + 1 + j.val, by omega⟩
      have hchain' : IsDispChain D' M x' y' := by
        refine ⟨(D.addRow_mem_iff _ _ _ _ _).mpr ⟨?_, ?_⟩, fun j ↦
          (D.addRow_homMem_iff _ _ _ _ _).mpr ⟨?_, ?_⟩⟩
        · have hk_hom : D.homMem (w.disps ⟨k₀.val, by omega⟩) (w.disps ⟨k₀.val + 1, by omega⟩) :=
            w.isChain.2 ⟨k₀.val, by omega⟩
          simpa [x', y'] using D.mem_add_smul_homMem w.isChain.1 hk_hom hT0
        · simp only [x', zero_dotProduct, add_zero, dotProduct_add, dotProduct_smul, smul_eq_mul]
          have hTge :
              ((ρ 0).eval w.state + 1) / -((ρ 0).coeff ⬝ᵥ w.disps ⟨k₀.val, by omega⟩) ≤ T :=
            le_max_right _ _
          have hpos : 0 < -((ρ 0).coeff ⬝ᵥ w.disps ⟨k₀.val, by omega⟩) := by linarith
          have hmul : (ρ 0).eval w.state + 1 ≤
              T * -((ρ 0).coeff ⬝ᵥ w.disps ⟨k₀.val, by omega⟩) := (div_le_iff₀ hpos).mp hTge
          have heval := (ρ 0).eval_eq_dotProduct_add w.state
          linarith
        · have h1 := w.isChain.2 ⟨j.val, by omega⟩
          have h2 := w.isChain.2 ⟨k₀.val + 1 + j.val, by omega⟩
          simpa [y', Nat.add_assoc] using D.homMem_add_smul h1 h2 hT0
        · simp only [y', zero_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul,
            Fin.val_castSucc]
          have h1 := hle ⟨j.val, by omega⟩
          have h2 := hle ⟨k₀.val + 1 + j.val, by omega⟩
          nlinarith
      have hllrf' : IsLLRF D'.toSLC.step (fun j : Fin d ↦ ρ j.succ) := by
        rw [isLLRF_iff]
        intro u u' huu'
        have hmem' : D'.mem u (u' - u) := by
          rw [D'.mem_iff_toSLC_step, add_sub_cancel]; exact huu'
        obtain ⟨hDmem, hneg0⟩ := (D.addRow_mem_iff _ _ _ _ _).mp hmem'
        have hDstep : D.toSLC.step u u' := by
          rw [D.mem_iff_toSLC_step] at hDmem; simpa [add_sub_cancel] using hDmem
        obtain ⟨i, hi0, hdec, hprev⟩ := (isLLRF_iff.mp h) u u' hDstep
        have hi_ne : i ≠ 0 := by
          intro h0; subst h0
          simp only [zero_dotProduct, add_zero] at hneg0
          have heval := (ρ 0).eval_eq_dotProduct_add u
          linarith
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi_ne
        exact ⟨j, hi0, hdec, fun r hr ↦ hprev r.succ (Fin.succ_lt_succ_iff.mpr hr)⟩
      exact ih hllrf' ⟨⟨x', y', hchain'⟩⟩
    · -- Case 1: `(ρ 0).coeff ⬝ᵥ y_k = 0` for all `k ≤ M`; restrict to `{Δρ₀ = 0}`.
      push Not at hex
      have heq0 : ∀ k : Fin (M + 1), (ρ 0).coeff ⬝ᵥ w.disps ⟨k.val, by omega⟩ = 0 :=
        fun k ↦ le_antisymm (hle ⟨k.val, by omega⟩) (hex k)
      let D' : DispLoop ℚ (m + 1) n := D.addRow 0 (-(ρ 0).coeff) 0
      let y' : Fin (M + 1) → Fin n → ℚ := fun j ↦ w.disps ⟨j.val, by omega⟩
      have hchain' : IsDispChain D' M w.state y' := by
        refine ⟨(D.addRow_mem_iff _ _ _ _ _).mpr ⟨w.isChain.1, ?_⟩, fun j ↦
          (D.addRow_homMem_iff _ _ _ _ _).mpr ⟨w.isChain.2 ⟨j.val, by omega⟩, ?_⟩⟩
        · have h0 := heq0 0
          simp only [Fin.val_zero] at h0
          simp only [y', zero_dotProduct, zero_add, neg_dotProduct, Fin.val_zero]
          linarith
        · have hs := heq0 j.succ
          simp only [Fin.val_succ] at hs
          simp only [y', zero_dotProduct, zero_add, neg_dotProduct, Fin.val_succ]
          linarith
      have hllrf' : IsLLRF D'.toSLC.step (fun j : Fin d ↦ ρ j.succ) := by
        rw [isLLRF_iff]
        intro u u' huu'
        have hmem' : D'.mem u (u' - u) := by
          rw [D'.mem_iff_toSLC_step, add_sub_cancel]; exact huu'
        obtain ⟨hDmem, hzero0⟩ := (D.addRow_mem_iff _ _ _ _ _).mp hmem'
        have hDstep : D.toSLC.step u u' := by
          rw [D.mem_iff_toSLC_step] at hDmem; simpa [add_sub_cancel] using hDmem
        obtain ⟨i, hi0, hdec, hprev⟩ := (isLLRF_iff.mp h) u u' hDstep
        have hi_ne : i ≠ 0 := by
          intro h0; subst h0
          simp only [zero_dotProduct, zero_add, neg_dotProduct] at hzero0
          have hdrop : (ρ 0).eval u - (ρ 0).eval u' = -((ρ 0).coeff ⬝ᵥ (u' - u)) := by
            rw [AffineFun.eval_sub_eval, show u - u' = -(u' - u) by abel, dotProduct_neg]
          linarith
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi_ne
        exact ⟨j, hi0, hdec, fun r hr ↦ hprev r.succ (Fin.succ_lt_succ_iff.mpr hr)⟩
      exact ih hllrf' ⟨⟨w.state, y', hchain'⟩⟩

/-- For rational SLC loops, MΦRFs and general Lexicographic-Linear Ranking Functions have the exact
same power (`main.tex:457-458`; Ben-Amram & Genaim 2017). -/
theorem exists_isMPhiRF_iff_exists_isLLRF (L : SLCLoop ℚ m n) :
    (∃ d, ∃ ρ : Fin d → AffineFun ℚ n, IsMPhiRF L.step ρ) ↔
      (∃ d, ∃ ρ : Fin d → AffineFun ℚ n, IsLLRF L.step ρ) := by
  constructor
  · rintro ⟨d, ρ, hρ⟩
    exact ⟨d, ρ, isMPhiRF_imp_isLLRF hρ⟩
  · rintro ⟨d, ρ, hρ⟩
    have hρ' : IsLLRF L.toDisp.toSLC.step ρ := by simpa using hρ
    have hno := not_dispWitness_of_isLLRF hρ'
    exact ⟨2 ^ d - 1, (exists_isMPhiRF_iff_not_dispWitness L (2 ^ d - 1)).mpr hno⟩

end LLRFEquivalence

end Papers.arxiv_2109_04630
