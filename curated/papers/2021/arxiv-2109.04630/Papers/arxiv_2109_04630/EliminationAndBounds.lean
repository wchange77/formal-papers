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

public import Papers.arxiv_2109_04630.MultiphaseTheory
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import CslibFrontier.Foundations.LinearAlgebra.Matrix.FourierMotzkin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Iteration Bounds and Iterative Transition Elimination

This module formalizes the linear runtime bounds of multiphase ranking functions and the
iterative polyhedral elimination algorithm (with its recurrent-set characterization) from
Section 2 of *Termination Analysis of Programs with Multiphase Control-Flow*
(`arXiv:2109.04630`, `main.tex`, lines 457–533).

## Main definitions

* `Papers.arxiv_2109_04630.elimStep`, `elimIter`: iterative polyhedral transition elimination
  algorithm (`main.tex:485-505`).

## Main results

* `nrf_binomial_descent`, `nrf_step_bound`, `nrf_linear_iteration_bound`: every depth-`d` NRF
  induces an explicit linear iteration bound (`main.tex:458-459`).
* `mPhiRF_linear_iteration_bound`: every rational SLC loop admitting an MΦRF has a linear
  iteration bound (`main.tex:458-459`).
* `mem_elimIter_iff_hasDispChain`: exact characterization of the `d`-th elimination iterate by
  length-`d` displacement chains (`main.tex:527-532`).
* `exists_isMPhiRF_iff_elimIter_empty`: depth-`d` MΦRF existence is equivalent to emptying the
  transition polyhedron in `d` elimination steps (`main.tex:497-498`).
* `elimIter_is_polyhedron`: every elimination iterate of a rational SLC loop is a polyhedron
  (`main.tex:499-500`).
* `recurrentSet_of_elimStep_fixed`, `not_terminating_of_elimIter_fixed`: any nonempty fixed
  point of transition elimination yields a recurrent set witnessing non-termination
  (`main.tex:498-501`).
-/

public section

open Matrix

namespace Papers.arxiv_2109_04630

/-! ### Linear Iteration Bounds from NRFs and MΦRFs -/

section LinearBounds

variable {m n : ℕ}

private theorem choose_zero_of_pos : ∀ {a : ℕ}, 0 < a → Nat.choose 0 a = 0
  | a + 1, _ => Nat.choose_zero_succ a

/-- Binomial induction for a Nested Ranking Function (`main.tex:458-459`), indexed by `r < d`. -/
private theorem nrf_binomial_descent_aux {R : (Fin n → ℚ) → (Fin n → ℚ) → Prop} {d : ℕ}
    {ρ : Fin d → AffineFun ℚ n} (h : IsNRF R ρ)
    {x₀ : Fin n → ℚ} {k : ℕ} {s : Fin (k + 1) → Fin n → ℚ} (hs : IsRun R x₀ k s)
    (r : ℕ) (hr : r < d) (t : ℕ) (ht : t ≤ k) :
    (ρ ⟨r, hr⟩).eval (s ⟨t, Nat.lt_succ_of_le ht⟩) ≤
      (∑ j : Fin (r + 1),
        (Nat.choose t (r - j.val) : ℚ) * (ρ ⟨j.val, by omega⟩).eval x₀) -
        (Nat.choose t (r + 1) : ℚ) := by
  induction r generalizing t with
  | zero =>
    have hdec0 : ∀ ⦃u v⦄, R u v → 1 ≤ (ρ ⟨0, hr⟩).eval u - (ρ ⟨0, hr⟩).eval v := by
      intro u v huv
      obtain ⟨_, h0, _, _⟩ := (isNRF_iff.mp h) u v huv
      exact h0
    have hd0 := field_ranking_descent (ρ ⟨0, hr⟩).eval hdec0 hs t ht
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, Nat.sub_zero, Nat.zero_add, Nat.choose_zero_right, Nat.cast_one,
      one_mul, Nat.choose_one_right]
    linarith
  | succ r ih =>
    induction t with
    | zero =>
      rw [Fin.sum_univ_castSucc]
      have h0 : ∑ x : Fin (r + 1),
          (Nat.choose 0 (r + 1 - x.castSucc.val) : ℚ) *
            (ρ ⟨x.castSucc.val, by omega⟩).eval x₀ = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hpos : 0 < r + 1 - x.castSucc.val := by
          rw [Fin.val_castSucc]; omega
        rw [choose_zero_of_pos hpos, Nat.cast_zero, zero_mul]
      have hsub : r + 1 - (Fin.last (r + 1)).val = 0 := by simp
      have hlast : (⟨(Fin.last (r + 1)).val, by omega⟩ : Fin d) = ⟨r + 1, hr⟩ :=
        Fin.ext (by simp)
      have hs0 : s ⟨0, Nat.zero_lt_succ k⟩ = x₀ := hs.start
      rw [h0, zero_add, hsub, hlast, Nat.choose_zero_right, Nat.cast_one, one_mul,
        choose_zero_of_pos (Nat.succ_pos _), Nat.cast_zero, sub_zero, hs0]
    | succ t iht =>
      have ht_lt : t < k := ht
      have hstep := hs.step ⟨t, ht_lt⟩
      obtain ⟨_, _, hnest, _⟩ := (isNRF_iff.mp h) _ _ hstep
      have hnest_i : 1 ≤ (ρ ⟨r + 1, hr⟩).eval (s ⟨t, Nat.lt_succ_of_le ht_lt.le⟩) -
          (ρ ⟨r + 1, hr⟩).eval (s ⟨t + 1, Nat.lt_succ_of_le ht⟩) +
          (ρ ⟨r, by omega⟩).eval (s ⟨t, Nat.lt_succ_of_le ht_lt.le⟩) :=
        hnest ⟨r + 1, hr⟩ (Nat.succ_pos r)
      have h1 := iht ht_lt.le
      have h2 := ih (by omega) t ht_lt.le
      have hsum :
          (∑ j : Fin (r + 2),
            (Nat.choose t (r + 1 - j.val) : ℚ) * (ρ ⟨j.val, by omega⟩).eval x₀) +
          (∑ j : Fin (r + 1),
            (Nat.choose t (r - j.val) : ℚ) * (ρ ⟨j.val, by omega⟩).eval x₀) =
          ∑ j : Fin (r + 2),
            (Nat.choose (t + 1) (r + 1 - j.val) : ℚ) * (ρ ⟨j.val, by omega⟩).eval x₀ := by
        conv_lhs => arg 1; rw [Fin.sum_univ_castSucc]
        conv_rhs => rw [Fin.sum_univ_castSucc]
        rw [add_right_comm, ← Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hjeq : (⟨j.castSucc.val, by omega⟩ : Fin d) = ⟨j.val, by omega⟩ :=
            Fin.ext (by simp)
          have hsub : r + 1 - j.castSucc.val = (r - j.val) + 1 := by simp; omega
          rw [hjeq, hsub, ← add_mul, Nat.choose_succ_succ, Nat.cast_add, add_comm]
        · simp
      have hchoose_last :
          (Nat.choose (t + 1) (r + 2) : ℚ) =
            (Nat.choose t (r + 1) : ℚ) + (Nat.choose t (r + 2) : ℚ) := by
        rw [Nat.choose_succ_succ, Nat.cast_add]
      linarith

/-- Binomial induction for a Nested Ranking Function (`main.tex:458-459`): along any run of length
`k`, every phase `i` satisfies `ρᵢ(s t) ≤ ∑_{j ≤ i} C(t, i - j) ρⱼ(x₀) - C(t, i + 1)`. -/
theorem nrf_binomial_descent {R : (Fin n → ℚ) → (Fin n → ℚ) → Prop} {d : ℕ}
    {ρ : Fin d → AffineFun ℚ n} (h : IsNRF R ρ)
    {x₀ : Fin n → ℚ} {k : ℕ} {s : Fin (k + 1) → Fin n → ℚ} (hs : IsRun R x₀ k s)
    (i : Fin d) (t : ℕ) (ht : t ≤ k) :
    (ρ i).eval (s ⟨t, Nat.lt_succ_of_le ht⟩) ≤
      (∑ j : Fin (i.val + 1),
        (Nat.choose t (i.val - j.val) : ℚ) * (ρ ⟨j.val, by omega⟩).eval x₀) -
        (Nat.choose t (i.val + 1) : ℚ) :=
  nrf_binomial_descent_aux h hs i.val i.isLt t ht

/-- Elementary binomial comparison: for `m ≥ 2 * d` and `r < d`,
`(m - d + 1) * C(m, r) ≤ d * C(m, d)`. -/
private theorem choose_ratio_le {m d r : ℕ} (hmd : 2 * d ≤ m) (hrd : r < d) :
    (m - d + 1) * Nat.choose m r ≤ d * Nat.choose m d := by
  have hmono : ∀ a, a + 1 < d → Nat.choose m a ≤ Nat.choose m (a + 1) := by
    intro a ha
    have h1 := Nat.choose_succ_right_eq m a
    have hle : a + 1 ≤ m - a := by omega
    have hmul : Nat.choose m a * (a + 1) ≤ Nat.choose m (a + 1) * (a + 1) := by
      calc Nat.choose m a * (a + 1) ≤ Nat.choose m a * (m - a) := Nat.mul_le_mul_left _ hle
        _ = Nat.choose m (a + 1) * (a + 1) := h1.symm
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos a)
  have hle_last : Nat.choose m r ≤ Nat.choose m (d - 1) := by
    have hstep : ∀ k, r + k ≤ d - 1 → Nat.choose m r ≤ Nat.choose m (r + k) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        exact (ih (by omega)).trans (hmono (r + k) (by omega))
    simpa [Nat.add_sub_of_le (Nat.le_sub_one_of_lt hrd)] using
      hstep ((d - 1) - r) (by omega)
  have hlast : (m - d + 1) * Nat.choose m (d - 1) = d * Nat.choose m d := by
    have hdpos : 0 < d := Nat.pos_of_ne_zero (by omega)
    have h1 := Nat.choose_succ_right_eq m (d - 1)
    have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel hdpos
    have hm1 : m - (d - 1) = m - d + 1 := by omega
    rw [hd1, hm1] at h1
    linarith
  calc (m - d + 1) * Nat.choose m r ≤ (m - d + 1) * Nat.choose m (d - 1) :=
        Nat.mul_le_mul_left _ hle_last
    _ = d * Nat.choose m d := hlast

/-- Every depth-`d` Nested Ranking Function induces an explicit linear bound on execution length
in terms of the positive parts of `ρ_j(x₀)` (`main.tex:458-459`). -/
theorem nrf_step_bound {R : (Fin n → ℚ) → (Fin n → ℚ) → Prop} {d : ℕ}
    {ρ : Fin d → AffineFun ℚ n} (h : IsNRF R ρ)
    {x₀ : Fin n → ℚ} {k : ℕ} {s : Fin (k + 1) → Fin n → ℚ} (hs : IsRun R x₀ k s) :
    (k : ℚ) ≤ (d : ℚ) * (∑ j : Fin d, max ((ρ j).eval x₀) 0) + (2 * d : ℚ) := by
  have hM_nn : 0 ≤ ∑ j : Fin d, max ((ρ j).eval x₀) 0 :=
    Finset.sum_nonneg fun j _ ↦ le_max_right _ _
  by_cases hk0 : k = 0
  · subst hk0
    positivity
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
  set m := k - 1
  have hm_lt : m < k := Nat.sub_lt hk1 Nat.zero_lt_one
  have hstep_m := hs.step ⟨m, hm_lt⟩
  obtain ⟨hd, _, _, hlast_nn⟩ := (isNRF_iff.mp h) _ _ hstep_m
  by_cases hsmall : m < 2 * d
  · have hkm : k ≤ 2 * d := by omega
    have hkmq : (k : ℚ) ≤ (2 * d : ℚ) := by exact_mod_cast hkm
    have hdm : 0 ≤ (d : ℚ) * (∑ j : Fin d, max ((ρ j).eval x₀) 0) := by positivity
    linarith
  push Not at hsmall
  let lastIdx : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩
  have hdesc := nrf_binomial_descent h hs lastIdx m hm_lt.le
  have hlast_eq : lastIdx.val + 1 = d := Nat.sub_add_cancel hd
  have hchoose_pos : (0 : ℚ) < (Nat.choose m d : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : d ≤ m)
  have hmul_nn : (0 : ℚ) ≤ ((m - d + 1 : ℕ) : ℚ) := by positivity
  have hsum_bound :
      ((m - d + 1 : ℕ) : ℚ) *
        (∑ j : Fin (lastIdx.val + 1),
          (Nat.choose m (lastIdx.val - j.val) : ℚ) * (ρ ⟨j.val, by omega⟩).eval x₀) ≤
      (d : ℚ) * (Nat.choose m d : ℚ) * (∑ j : Fin d, max ((ρ j).eval x₀) 0) := by
    rw [Finset.mul_sum]
    have heq_sum : ∑ j : Fin d, max ((ρ j).eval x₀) 0 =
        ∑ j : Fin (lastIdx.val + 1), max ((ρ ⟨j.val, by omega⟩).eval x₀) 0 := by
      let e : Fin d ≃ Fin (lastIdx.val + 1) := finCongr hlast_eq.symm
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ ↦ by
        congr 2
    rw [heq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hmax : (ρ ⟨j.val, by omega⟩).eval x₀ ≤ max ((ρ ⟨j.val, by omega⟩).eval x₀) 0 :=
      le_max_left _ _
    have hmax0 : 0 ≤ max ((ρ ⟨j.val, by omega⟩).eval x₀) 0 := le_max_right _ _
    have hc_le : ((m - d + 1 : ℕ) : ℚ) * (Nat.choose m (lastIdx.val - j.val) : ℚ) ≤
        (d : ℚ) * (Nat.choose m d : ℚ) := by
      exact_mod_cast choose_ratio_le hsmall (by omega : lastIdx.val - j.val < d)
    calc ((m - d + 1 : ℕ) : ℚ) *
          ((Nat.choose m (lastIdx.val - j.val) : ℚ) * (ρ ⟨j.val, by omega⟩).eval x₀)
        = (((m - d + 1 : ℕ) : ℚ) * (Nat.choose m (lastIdx.val - j.val) : ℚ)) *
            (ρ ⟨j.val, by omega⟩).eval x₀ := by ring
      _ ≤ (((m - d + 1 : ℕ) : ℚ) * (Nat.choose m (lastIdx.val - j.val) : ℚ)) *
            max ((ρ ⟨j.val, by omega⟩).eval x₀) 0 := by
          exact mul_le_mul_of_nonneg_left hmax (by positivity)
      _ ≤ ((d : ℚ) * (Nat.choose m d : ℚ)) * max ((ρ ⟨j.val, by omega⟩).eval x₀) 0 :=
          mul_le_mul_of_nonneg_right hc_le hmax0
  have h1 : (Nat.choose m d : ℚ) ≤
      ∑ j : Fin (lastIdx.val + 1),
        (Nat.choose m (lastIdx.val - j.val) : ℚ) * (ρ ⟨j.val, by omega⟩).eval x₀ := by
    have hch : (Nat.choose m (lastIdx.val + 1) : ℚ) = (Nat.choose m d : ℚ) := by
      rw [hlast_eq]
    have hnn : 0 ≤ (ρ lastIdx).eval (s ⟨m, Nat.lt_succ_of_le hm_lt.le⟩) := hlast_nn
    linarith
  have h2 : ((m - d + 1 : ℕ) : ℚ) * (Nat.choose m d : ℚ) ≤
      ((d : ℚ) * (∑ j : Fin d, max ((ρ j).eval x₀) 0)) * (Nat.choose m d : ℚ) := by
    have hmul := mul_le_mul_of_nonneg_left h1 hmul_nn
    linarith
  have h3 : ((m - d + 1 : ℕ) : ℚ) ≤ (d : ℚ) * (∑ j : Fin d, max ((ρ j).eval x₀) 0) :=
    le_of_mul_le_mul_right h2 hchoose_pos
  have hk_cast : (k : ℚ) = ((m - d + 1 : ℕ) : ℚ) + (d : ℚ) := by
    have hnat : k = m - d + 1 + d := by omega
    exact_mod_cast hnat
  have hd_nn : (0 : ℚ) ≤ (d : ℚ) := Nat.cast_nonneg d
  linarith

/-- Every depth-`d` NRF induces a linear iteration bound in the `ℓ¹` norm `∑ i, |x₀ i|` of the
initial state (`main.tex:458-459`). -/
theorem nrf_linear_iteration_bound {R : (Fin n → ℚ) → (Fin n → ℚ) → Prop} {d : ℕ}
    {ρ : Fin d → AffineFun ℚ n} (h : IsNRF R ρ) :
    ∃ C B : ℚ, 0 ≤ C ∧ 0 ≤ B ∧
      ∀ x₀ k s, IsRun R x₀ k s → (k : ℚ) ≤ C * (∑ i : Fin n, |x₀ i|) + B := by
  let C₀ : ℚ := ∑ j : Fin d, ∑ i : Fin n, |(ρ j).coeff i|
  let B₀ : ℚ := ∑ j : Fin d, |(ρ j).const|
  refine ⟨(d : ℚ) * C₀, (d : ℚ) * B₀ + (2 * d : ℚ), ?_, ?_, ?_⟩
  · exact mul_nonneg (Nat.cast_nonneg d)
      (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
  · exact add_nonneg (mul_nonneg (Nat.cast_nonneg d)
      (Finset.sum_nonneg fun j _ ↦ abs_nonneg _)) (by positivity)
  · intro x₀ k s hs
    have hstep := nrf_step_bound h hs
    have hsum : ∑ j : Fin d, max ((ρ j).eval x₀) 0 ≤
        C₀ * (∑ i : Fin n, |x₀ i|) + B₀ := by
      have hterm : ∀ j : Fin d, max ((ρ j).eval x₀) 0 ≤
          (∑ i : Fin n, |(ρ j).coeff i|) * (∑ i : Fin n, |x₀ i|) + |(ρ j).const| := by
        intro j
        have hdot : (ρ j).coeff ⬝ᵥ x₀ ≤
            (∑ i : Fin n, |(ρ j).coeff i|) * (∑ i : Fin n, |x₀ i|) := by
          calc (ρ j).coeff ⬝ᵥ x₀ = ∑ i : Fin n, (ρ j).coeff i * x₀ i := rfl
            _ ≤ ∑ i : Fin n, |(ρ j).coeff i| * |x₀ i| :=
                Finset.sum_le_sum fun i _ ↦ by
                  rw [← abs_mul]; exact le_abs_self _
            _ ≤ ∑ i : Fin n, |(ρ j).coeff i| * (∑ r : Fin n, |x₀ r|) :=
                Finset.sum_le_sum fun i _ ↦
                  mul_le_mul_of_nonneg_left
                    (Finset.single_le_sum (fun r _ ↦ abs_nonneg (x₀ r)) (Finset.mem_univ i))
                    (abs_nonneg _)
            _ = (∑ i : Fin n, |(ρ j).coeff i|) * (∑ r : Fin n, |x₀ r|) := by
                rw [Finset.sum_mul]
        have heval : (ρ j).eval x₀ ≤
            (∑ i : Fin n, |(ρ j).coeff i|) * (∑ i : Fin n, |x₀ i|) + |(ρ j).const| := by
          have := (ρ j).eval_eq_dotProduct_add x₀
          linarith [le_abs_self (ρ j).const]
        exact max_le heval (add_nonneg
          (mul_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
            (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)) (abs_nonneg _))
      calc ∑ j : Fin d, max ((ρ j).eval x₀) 0
          ≤ ∑ j : Fin d,
              ((∑ i : Fin n, |(ρ j).coeff i|) * (∑ i : Fin n, |x₀ i|) + |(ρ j).const|) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = C₀ * (∑ i : Fin n, |x₀ i|) + B₀ := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    have hd_nn : (0 : ℚ) ≤ (d : ℚ) := Nat.cast_nonneg d
    nlinarith

/-- Every rational SLC loop admitting an MΦRF has a linear iteration bound (`main.tex:458-459`;
Ben-Amram & Genaim 2017). -/
theorem mPhiRF_linear_iteration_bound {L : SLCLoop ℚ m n} {d : ℕ}
    (h : ∃ ρ : Fin d → AffineFun ℚ n, IsMPhiRF L.step ρ) :
    ∃ C B : ℚ, 0 ≤ C ∧ 0 ≤ B ∧
      ∀ x₀ k s, IsRun L.step x₀ k s → (k : ℚ) ≤ C * (∑ i : Fin n, |x₀ i|) + B := by
  obtain ⟨f, hf⟩ := (exists_isMPhiRF_iff_exists_isNRF L d).mp h
  exact nrf_linear_iteration_bound hf

end LinearBounds

/-! ### Iterative Transition Elimination and Recurrent Sets -/

section IterativeElimination

variable {m n : ℕ}

/-- One iteration of the Ben-Amram–Domenech–Genaim elimination algorithm (`main.tex:485-496`):
remove every transition `(x, x') ∈ Q` for which some affine function `ρ`, nonnegative on all
enabled states of `Q`, strictly decreases (`ρ(x) - ρ(x') > 0`). -/
def elimStep (Q : Set ((Fin n → ℚ) × (Fin n → ℚ))) :
    Set ((Fin n → ℚ) × (Fin n → ℚ)) :=
  { p ∈ Q | ∀ ρ : AffineFun ℚ n,
      (∀ q ∈ Q, 0 ≤ ρ.eval q.1) → ρ.eval p.1 ≤ ρ.eval p.2 }

/-- Characterization of membership in `elimStep Q`. -/
theorem mem_elimStep_iff {Q : Set ((Fin n → ℚ) × (Fin n → ℚ))}
    {p : (Fin n → ℚ) × (Fin n → ℚ)} :
    p ∈ elimStep Q ↔ p ∈ Q ∧ ∀ ρ : AffineFun ℚ n,
      (∀ q ∈ Q, 0 ≤ ρ.eval q.1) → ρ.eval p.1 ≤ ρ.eval p.2 := by
  rfl

/-- The `d`-th iterate of the transition elimination operator. -/
def elimIter (d : ℕ) (Q : Set ((Fin n → ℚ) × (Fin n → ℚ))) :
    Set ((Fin n → ℚ) × (Fin n → ℚ)) :=
  elimStep^[d] Q

/-- `elimIter 0` is the identity. -/
@[simp]
theorem elimIter_zero (Q : Set ((Fin n → ℚ) × (Fin n → ℚ))) :
    elimIter 0 Q = Q := by
  rfl

/-- Unfolding `elimIter (d + 1)` as `elimStep (elimIter d Q)`. -/
theorem elimIter_succ (d : ℕ) (Q : Set ((Fin n → ℚ) × (Fin n → ℚ))) :
    elimIter (d + 1) Q = elimStep (elimIter d Q) := by
  exact Function.iterate_succ_apply' elimStep d Q

/-- `elimStep` always produces a subset of its input. -/
theorem elimStep_subset (Q : Set ((Fin n → ℚ) × (Fin n → ℚ))) : elimStep Q ⊆ Q :=
  fun _ hp ↦ hp.1

/-- Every `elimIter d Q` is a subset of `Q`. -/
theorem elimIter_subset (d : ℕ) (Q : Set ((Fin n → ℚ) × (Fin n → ℚ))) :
    elimIter d Q ⊆ Q := by
  induction d with
  | zero => exact Set.Subset.rfl
  | succ d ih =>
    rw [elimIter_succ]
    exact (elimStep_subset _).trans ih

/-- Exact characterization of `elimIter d L.polyhedron` in terms of length-`d` displacement
chains (`main.tex:527-532`; Ben-Amram, Domenech, Genaim 2019). -/
theorem mem_elimIter_iff_hasDispChain (L : SLCLoop ℚ m n) (d : ℕ) (x x' : Fin n → ℚ) :
    (x, x') ∈ elimIter d L.polyhedron ↔ HasDispChain L.toDisp d x (x' - x) := by
  classical
  set D := L.toDisp
  induction d generalizing x x' with
  | zero =>
    rw [elimIter_zero, SLCLoop.mem_polyhedron_iff, L.step_iff_toDisp_mem, hasDispChain_iff]
    constructor
    · intro h
      exact ⟨fun _ ↦ x' - x, rfl, isDispChain_iff.mpr ⟨h, fun k ↦ k.elim0⟩⟩
    · rintro ⟨y, hy0, hchain⟩
      exact hy0 ▸ (isDispChain_iff.mp hchain).1
  | succ d ih =>
    rw [elimIter_succ, mem_elimStep_iff]
    constructor
    · rintro ⟨hmem_d, helim⟩
      obtain ⟨yOld, hyOld0, hchainOld⟩ := hasDispChain_iff.mp ((ih x x').mp hmem_d)
      set y₀ := x' - x
      have hDxy : D.mem x y₀ := hyOld0 ▸ (isDispChain_iff.mp hchainOld).1
      -- Build the homogeneous system for `w₀, ..., w_d` starting from `y₀`.
      let M : Matrix (Fin (d + 1) × Fin m) (Fin (d + 1) × Fin n) ℚ :=
        Matrix.of fun (r, i) (c, j) ↦
          (if r.val = c.val + 1 then D.matX i j else 0) +
          (if r = c then D.matY i j else 0)
      let rhsVec : Fin (d + 1) × Fin m → ℚ :=
        fun (r, i) ↦ if r = 0 then -(D.matX *ᵥ y₀) i else 0
      have hMmul : ∀ (w : Fin (d + 1) × Fin n → ℚ) (r : Fin (d + 1)) (i : Fin m),
          (M *ᵥ w) (r, i) =
            (if hr : 0 < r.val then
              (D.matX *ᵥ fun j ↦ w (⟨r.val - 1, by omega⟩, j)) i else 0) +
            (D.matY *ᵥ fun j ↦ w (r, j)) i := by
        intro w r i
        simp only [M, mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, add_mul,
          Finset.sum_add_distrib, ite_mul, zero_mul]
        congr 1
        · split_ifs with hr
          · rw [Finset.sum_eq_single (⟨r.val - 1, by omega⟩ : Fin (d + 1))]
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              split_ifs with heq
              · rfl
              · exfalso; apply heq; simp; omega
            · intro c _ hc
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              have hne : r.val ≠ c.val + 1 := fun heq ↦ hc (Fin.ext (by simp; omega))
              simp only [hne, ↓reduceIte]
            · intro hmem; exact (hmem (Finset.mem_univ _)).elim
          · refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
            have hne : r.val ≠ c.val + 1 := by omega
            simp only [hne, ↓reduceIte]
        · rw [Finset.sum_eq_single r]
          · simp
          · intro c _ hc
            exact Finset.sum_eq_zero fun j _ ↦ by simp only [hc.symm, ↓reduceIte]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      by_cases hfeas : ∃ w, M *ᵥ w ≤ rhsVec
      · obtain ⟨w, hw⟩ := hfeas
        let yNew : Fin (d + 2) → Fin n → ℚ :=
          Fin.cases y₀ (fun k j ↦ w (k, j))
        refine hasDispChain_iff.mpr ⟨yNew, rfl, isDispChain_iff.mpr ⟨hDxy, fun k ↦ ?_⟩⟩
        rw [DispLoop.homMem_iff]
        intro i
        refine Fin.cases ?_ (fun k' ↦ ?_) k
        · have h0 := hw (0, i)
          rw [hMmul] at h0
          simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add, rhsVec,
            ↓reduceIte] at h0
          have hy1 : yNew (0 : Fin (d + 1)).succ = fun j ↦ w (0, j) := rfl
          have hy0' : yNew (0 : Fin (d + 1)).castSucc = y₀ := by
            simp [yNew]
          rw [Pi.add_apply, Pi.zero_apply, hy0', hy1]
          linarith
        · have hs := hw (k'.succ, i)
          rw [hMmul] at hs
          have hpos : 0 < k'.succ.val := Nat.succ_pos _
          simp only [hpos, ↓reduceDIte, rhsVec, Fin.succ_ne_zero, ↓reduceIte] at hs
          have hidx : (⟨k'.succ.val - 1, by omega⟩ : Fin (d + 1)) = k'.castSucc :=
            Fin.ext (by simp)
          rw [hidx] at hs
          have hyA : yNew k'.succ.castSucc = fun j ↦ w (k'.castSucc, j) := by
            have hcc : k'.succ.castSucc = k'.castSucc.succ := Fin.ext (by simp)
            rw [hcc]
            rfl
          have hyB : yNew k'.succ.succ = fun j ↦ w (k'.succ, j) := rfl
          rw [Pi.add_apply, Pi.zero_apply, hyA, hyB]
          exact hs
      · -- By Farkas' lemma, construct an affine `ρ ≥ 0` on `elimIter d` with `ρ(x) > ρ(x')`.
        exfalso
        obtain ⟨μ, hμ_nn, hμM, hμb⟩ := (Matrix.not_exists_mulVec_le_iff M rhsVec).mp hfeas
        have hμb_eq : μ ⬝ᵥ rhsVec = -(((fun i ↦ μ (0, i)) ᵥ* D.matX) ⬝ᵥ y₀) := by
          simp only [dotProduct, rhsVec, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single (0 : Fin (d + 1))]
          · simp only [↓reduceIte, mul_neg, Finset.sum_neg_distrib]
            congr 1
            exact dotProduct_mulVec (fun i ↦ μ (0, i)) D.matX y₀
          · intro r _ hr
            exact Finset.sum_eq_zero fun i _ ↦ by simp only [hr, ↓reduceIte, mul_zero]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        rw [hμb_eq] at hμb
        have hcol_M : ∀ (c : Fin (d + 1)) (j : Fin n),
            (∑ r : Fin (d + 1), if r.val = c.val + 1 then
              (fun i ↦ μ (r, i)) ⬝ᵥ (fun i ↦ D.matX i j) else 0) +
            ((fun i ↦ μ (c, i)) ⬝ᵥ (fun i ↦ D.matY i j)) = 0 := by
          intro c j
          have hcj := congr_fun hμM (c, j)
          simp only [vecMul, dotProduct, M, Matrix.of_apply, Pi.zero_apply, Fintype.sum_prod_type,
            mul_add, Finset.sum_add_distrib, mul_ite, mul_zero] at hcj
          rw [Finset.sum_eq_single c (s := Finset.univ)
            (f := fun r ↦ ∑ i : Fin m, if r = c then μ (r, i) * D.matY i j else 0)] at hcj
          · simp only [↓reduceIte] at hcj
            refine Eq.trans ?_ hcj
            refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ ↦ ?_) rfl
            by_cases hr : r.val = c.val + 1
            · simp only [hr, ↓reduceIte, dotProduct]
            · simp only [hr, ↓reduceIte, Finset.sum_const_zero]
          · intro r _ hr
            exact Finset.sum_eq_zero fun i _ ↦ by simp only [hr, ↓reduceIte]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        have hcolMid : ∀ k : Fin d,
            (fun i ↦ μ (k.succ, i)) ᵥ* D.matX + (fun i ↦ μ (k.castSucc, i)) ᵥ* D.matY = 0 := by
          intro k
          ext j
          have hm := hcol_M k.castSucc j
          have hs1 : (∑ r : Fin (d + 1), if r.val = k.castSucc.val + 1 then
              (fun i ↦ μ (r, i)) ⬝ᵥ (fun i ↦ D.matX i j) else 0) =
              ((fun i ↦ μ (k.succ, i)) ᵥ* D.matX) j := by
            rw [Finset.sum_eq_single k.succ]
            · simp [vecMul, dotProduct]
            · intro r _ hr
              have hne : r.val ≠ k.castSucc.val + 1 := fun heq ↦
                hr (Fin.ext (by simpa using heq))
              simp only [hne, ↓reduceIte]
            · intro hmem; exact (hmem (Finset.mem_univ _)).elim
          rw [hs1] at hm
          simpa [vecMul, dotProduct] using hm
        have hcolLast : (fun i ↦ μ (Fin.last d, i)) ᵥ* D.matY = 0 := by
          ext j
          have hL := hcol_M (Fin.last d) j
          have hs1 : (∑ r : Fin (d + 1), if r.val = (Fin.last d).val + 1 then
              (fun i ↦ μ (r, i)) ⬝ᵥ (fun i ↦ D.matX i j) else 0) = 0 := by
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            have hne : r.val ≠ (Fin.last d).val + 1 := by simp; omega
            simp only [hne, ↓reduceIte]
          rw [hs1, zero_add] at hL
          simpa [vecMul, dotProduct] using hL
        let ρ : AffineFun ℚ n :=
          ⟨-((fun i ↦ μ (0, i)) ᵥ* D.matX), (fun i ↦ μ (0, i)) ⬝ᵥ D.rhs⟩
        have hρ_nn : ∀ q ∈ elimIter d L.polyhedron, 0 ≤ ρ.eval q.1 := by
          intro q hq
          obtain ⟨z, _, hcz⟩ := hasDispChain_iff.mp ((ih q.1 q.2).mp hq)
          obtain ⟨hcz1, hcz2⟩ := isDispChain_iff.mp hcz
          have h0 : ((fun i ↦ μ (0, i)) ᵥ* D.matX) ⬝ᵥ q.1 +
              ((fun i ↦ μ (0, i)) ᵥ* D.matY) ⬝ᵥ z 0 ≤ (fun i ↦ μ (0, i)) ⬝ᵥ D.rhs := by
            have h := dotProduct_le_dotProduct_of_nonneg_left
              ((D.mem_iff q.1 (z 0)).mp hcz1) (fun i ↦ hμ_nn (0, i))
            rwa [dotProduct_add, dotProduct_mulVec, dotProduct_mulVec] at h
          have hstep_sum : ∀ k : Fin d,
              ((fun i ↦ μ (k.succ, i)) ᵥ* D.matX) ⬝ᵥ z k.castSucc +
              ((fun i ↦ μ (k.succ, i)) ᵥ* D.matY) ⬝ᵥ z k.succ ≤ 0 := by
            intro k
            have h := dotProduct_le_dotProduct_of_nonneg_left
              ((D.homMem_iff _ _).mp (hcz2 k)) (fun i ↦ hμ_nn (k.succ, i))
            simpa [dotProduct_add, dotProduct_mulVec] using h
          have htelescope : ∀ r : ℕ, (hr : r ≤ d) →
              ((fun i ↦ μ (⟨r, Nat.lt_succ_of_le hr⟩, i)) ᵥ* D.matY) ⬝ᵥ
                z ⟨r, Nat.lt_succ_of_le hr⟩ ≥ 0 := by
            intro r hr
            obtain ⟨t, ht⟩ : ∃ t, r + t = d := ⟨d - r, Nat.add_sub_of_le hr⟩
            induction t generalizing r with
            | zero =>
              have hrd : r = d := by omega
              subst hrd
              have hlast : (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) = Fin.last r :=
                Fin.ext rfl
              rw [hlast, hcolLast, zero_dotProduct]
            | succ t iht =>
              have hr_lt : r < d := by omega
              let k : Fin d := ⟨r, hr_lt⟩
              have hnext := iht (r + 1) (by omega) (by omega)
              have hk_step := hstep_sum k
              have hk_mid := hcolMid k
              have hY : (fun i ↦ μ (k.castSucc, i)) ᵥ* D.matY =
                  -((fun i ↦ μ (k.succ, i)) ᵥ* D.matX) :=
                eq_neg_of_add_eq_zero_right hk_mid
              change 0 ≤ ((fun i ↦ μ (k.castSucc, i)) ᵥ* D.matY) ⬝ᵥ z k.castSucc
              rw [hY, neg_dotProduct]
              have hnext' : 0 ≤ ((fun i ↦ μ (k.succ, i)) ᵥ* D.matY) ⬝ᵥ z k.succ := hnext
              linarith
          have hY0 : 0 ≤ ((fun i ↦ μ (0, i)) ᵥ* D.matY) ⬝ᵥ z 0 := htelescope 0 (Nat.zero_le d)
          rw [AffineFun.eval_eq_dotProduct_add]
          simp only [ρ, neg_dotProduct]
          linarith
        have hbad := helim ρ hρ_nn
        have hdrop : ρ.eval x - ρ.eval x' = ((fun i ↦ μ (0, i)) ᵥ* D.matX) ⬝ᵥ y₀ := by
          have hxy : x' = x + y₀ := (add_sub_cancel x x').symm
          rw [hxy, AffineFun.eval_sub_eval_add]
          simp [ρ]
        linarith
    · intro hhas
      obtain ⟨y, hy0, hchain⟩ := hasDispChain_iff.mp hhas
      obtain ⟨hc1, hc2⟩ := isDispChain_iff.mp hchain
      refine ⟨(ih x x').mpr (hasDispChain_iff.mpr
        ⟨fun k ↦ y k.castSucc, hy0, isDispChain_iff.mpr ⟨hc1, fun k ↦ hc2 k.castSucc⟩⟩),
        fun ρ hρ_nn ↦ ?_⟩
      by_contra hlt
      push Not at hlt
      have hneg : ρ.coeff ⬝ᵥ y 0 < 0 := by
        have : ρ.eval x - ρ.eval x' = -(ρ.coeff ⬝ᵥ y 0) := by
          rw [show x' = x + y 0 by simp [hy0], AffineFun.eval_sub_eval_add]
        linarith
      have hpos : 0 < -(ρ.coeff ⬝ᵥ y 0) := by linarith
      let t : ℚ := (|ρ.eval x| + 1) / -(ρ.coeff ⬝ᵥ y 0)
      have ht0 : 0 ≤ t := by positivity
      let x_t : Fin n → ℚ := x + t • y 0
      let z : Fin (d + 1) → Fin n → ℚ := fun k ↦ y k.castSucc + t • y k.succ
      have hmem_t : (x_t, x_t + z 0) ∈ elimIter d L.polyhedron := by
        rw [ih x_t (x_t + z 0), add_sub_cancel_left, hasDispChain_iff]
        refine ⟨z, rfl, isDispChain_iff.mpr ⟨D.mem_add_smul_homMem hc1 (hc2 0) ht0, fun k ↦ ?_⟩⟩
        exact D.homMem_add_smul (hc2 k.castSucc) (hc2 k.succ) ht0
      have hge := hρ_nn _ hmem_t
      have heval : ρ.eval x_t = ρ.eval x + t * (ρ.coeff ⬝ᵥ y 0) := by
        rw [AffineFun.eval_eq_dotProduct_add, AffineFun.eval_eq_dotProduct_add]
        simp only [x_t, dotProduct_add, dotProduct_smul, smul_eq_mul]
        ring
      have hmul : t * -(ρ.coeff ⬝ᵥ y 0) = |ρ.eval x| + 1 :=
        div_mul_cancel₀ _ (by linarith)
      have habs : ρ.eval x ≤ |ρ.eval x| := le_abs_self _
      linarith

/-- An SLC loop admits an MΦRF of depth `d` iff `d` iterations of the elimination algorithm
eliminate all transitions (`main.tex:497-498`). -/
theorem exists_isMPhiRF_iff_elimIter_empty (L : SLCLoop ℚ m n) (d : ℕ) :
    (∃ ρ : Fin d → AffineFun ℚ n, IsMPhiRF L.step ρ) ↔ elimIter d L.polyhedron = ∅ := by
  rw [exists_isMPhiRF_iff_not_dispWitness, Set.eq_empty_iff_forall_notMem]
  constructor
  · intro hno ⟨x, x'⟩ hmem
    obtain ⟨y, _, hchain⟩ := hasDispChain_iff.mp ((mem_elimIter_iff_hasDispChain L d x x').mp hmem)
    exact hno ⟨⟨x, y, hchain⟩⟩
  · intro hemp ⟨w⟩
    exact hemp (w.state, w.state + w.disps 0)
      ((mem_elimIter_iff_hasDispChain L d w.state (w.state + w.disps 0)).mpr
        (hasDispChain_iff.mpr ⟨w.disps, by simp, w.isChain⟩))

/-- Every iterate `elimIter d L.polyhedron` of a rational SLC loop is itself a rational
polyhedron (by Fourier–Motzkin projection of the displacement chain variables,
`main.tex:499-500`). -/
theorem elimIter_is_polyhedron (L : SLCLoop ℚ m n) (d : ℕ) :
    ∃ (m' : ℕ) (L' : SLCLoop ℚ m' n), elimIter d L.polyhedron = L'.polyhedron := by
  classical
  set D := L.toDisp
  -- Variables to eliminate: `w : Fin d × Fin n → ℚ` (representing `y₁, ..., y_d`).
  -- Remaining variables: `z : (Fin n ⊕ Fin n) → ℚ` (representing `(x, x')`).
  let A : Matrix (Fin (d + 1) × Fin m) (Fin d × Fin n) ℚ :=
    Matrix.of fun (r, i) (c, j) ↦
      (if r.val = c.val + 2 then D.matX i j else 0) +
      (if r.val = c.val + 1 then D.matY i j else 0)
  let B : Matrix (Fin (d + 1) × Fin m) (Fin n ⊕ Fin n) ℚ :=
    Matrix.of fun (r, i) s ↦
      match s with
      | .inl j =>
        (if r.val = 0 then (D.matX - D.matY) i j else 0) +
        (if r.val = 1 then -D.matX i j else 0)
      | .inr j =>
        (if r.val = 0 then D.matY i j else 0) +
        (if r.val = 1 then D.matX i j else 0)
  let rhsVec : Fin (d + 1) × Fin m → ℚ := fun (r, i) ↦ if r = 0 then D.rhs i else 0
  obtain ⟨ρ, hfin, T, _, _, hproj⟩ := Matrix.FourierMotzkin.exists_projection A B rhsVec
  let e : Fin (Fintype.card ρ) ≃ ρ := (Fintype.equivFin ρ).symm
  let TB := T * B
  let Trhs := T *ᵥ rhsVec
  let L' : SLCLoop ℚ (Fintype.card ρ) n :=
    { matX := Matrix.of fun r j ↦ TB (e r) (.inl j)
      matX' := Matrix.of fun r j ↦ TB (e r) (.inr j)
      rhs := fun r ↦ Trhs (e r) }
  refine ⟨Fintype.card ρ, L', ?_⟩
  ext ⟨x, x'⟩
  rw [mem_elimIter_iff_hasDispChain, SLCLoop.mem_polyhedron_iff]
  have hL'_iff : L'.step x x' ↔ (T * B) *ᵥ (Sum.elim x x') ≤ T *ᵥ rhsVec := by
    rw [SLCLoop.step_iff]
    constructor
    · intro h r
      have hr := h (e.symm r)
      simpa [L', TB, Trhs, mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.of_apply, Equiv.apply_symm_apply] using hr
    · intro h r
      have hr := h (e r)
      simpa [L', TB, Trhs, mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.of_apply] using hr
  rw [hL'_iff, ← hproj (Sum.elim x x')]
  -- Match `∃ w, A *ᵥ w + B *ᵥ (Sum.elim x x') ≤ rhsVec` with `HasDispChain D d x (x' - x)`.
  have hAB : ∀ (w : Fin d × Fin n → ℚ) (r : Fin (d + 1)) (i : Fin m),
      (A *ᵥ w + B *ᵥ Sum.elim x x') (r, i) =
        if hr0 : r.val = 0 then (D.matX *ᵥ x + D.matY *ᵥ (x' - x)) i
        else if hr1 : r.val = 1 then
          (D.matX *ᵥ (x' - x) + D.matY *ᵥ fun j ↦ w (⟨0, by have := r.isLt; omega⟩, j)) i
        else
          (D.matX *ᵥ (fun j ↦ w (⟨r.val - 2, by have := r.isLt; omega⟩, j)) +
            D.matY *ᵥ (fun j ↦ w (⟨r.val - 1, by have := r.isLt; omega⟩, j))) i := by
    intro w r i
    have hAw : (A *ᵥ w) (r, i) =
        (if h2 : 2 ≤ r.val then (D.matX *ᵥ fun j ↦ w (⟨r.val - 2, by omega⟩, j)) i else 0) +
        (if h1 : 1 ≤ r.val then (D.matY *ᵥ fun j ↦ w (⟨r.val - 1, by omega⟩, j)) i else 0) := by
      simp only [A, mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, add_mul,
        Finset.sum_add_distrib, ite_mul, zero_mul]
      congr 1
      · split_ifs with h2
        · rw [Finset.sum_eq_single (⟨r.val - 2, by omega⟩ : Fin d)]
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs with heq
            · rfl
            · exfalso; apply heq; simp; omega
          · intro c _ hc
            exact Finset.sum_eq_zero fun j _ ↦ by
              have hne : r.val ≠ c.val + 2 := fun heq ↦ hc (Fin.ext (by simp; omega))
              simp only [hne, ↓reduceIte]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        · exact Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun j _ ↦ by
            have hne : r.val ≠ c.val + 2 := by omega
            simp only [hne, ↓reduceIte]
      · split_ifs with h1
        · rw [Finset.sum_eq_single (⟨r.val - 1, by omega⟩ : Fin d)]
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs with heq
            · rfl
            · exfalso; apply heq; simp; omega
          · intro c _ hc
            exact Finset.sum_eq_zero fun j _ ↦ by
              have hne : r.val ≠ c.val + 1 := fun heq ↦ hc (Fin.ext (by simp; omega))
              simp only [hne, ↓reduceIte]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        · exact Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun j _ ↦ by
            have hne : r.val ≠ c.val + 1 := by omega
            simp only [hne, ↓reduceIte]
    have hBz : (B *ᵥ Sum.elim x x') (r, i) =
        if r.val = 0 then (D.matX *ᵥ x + D.matY *ᵥ (x' - x)) i
        else if r.val = 1 then (D.matX *ᵥ (x' - x)) i
        else 0 := by
      by_cases hr0 : r.val = 0
      · simp only [B, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl,
          Sum.elim_inr, hr0, zero_ne_one, ↓reduceIte, add_zero, Matrix.sub_apply, sub_mul,
          Finset.sum_sub_distrib, Pi.add_apply, mulVec_sub, Pi.sub_apply]
        ring
      · by_cases hr1 : r.val = 1
        · simp only [B, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl,
            Sum.elim_inr, hr1, one_ne_zero, ↓reduceIte, zero_add, neg_mul, Finset.sum_neg_distrib,
            Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
          ring
        · simp only [B, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl,
            Sum.elim_inr, hr0, hr1, ↓reduceIte, add_zero, zero_mul, Finset.sum_const_zero]
    rw [Pi.add_apply, hAw, hBz]
    by_cases hr0 : r.val = 0
    · have h2 : ¬ 2 ≤ r.val := by omega
      have h1 : ¬ 1 ≤ r.val := by omega
      rw [dite_eq_left_of_eq_true (eq_true hr0), dite_eq_right_of_eq_false (eq_false h2),
        dite_eq_right_of_eq_false (eq_false h1)]
      simp only [hr0, ↓reduceIte, add_zero, zero_add]
    · by_cases hr1 : r.val = 1
      · have h2 : ¬ 2 ≤ r.val := by omega
        have h1 : 1 ≤ r.val := by omega
        rw [dite_eq_right_of_eq_false (eq_false hr0), dite_eq_left_of_eq_true (eq_true hr1),
          dite_eq_right_of_eq_false (eq_false h2), dite_eq_left_of_eq_true (eq_true h1)]
        simp only [hr1, ↓reduceIte, zero_add, Pi.add_apply]
        rw [add_comm]
        congr 2
      · have h2 : 2 ≤ r.val := by omega
        have h1 : 1 ≤ r.val := by omega
        rw [dite_eq_right_of_eq_false (eq_false hr0), dite_eq_right_of_eq_false (eq_false hr1),
          dite_eq_left_of_eq_true (eq_true h2), dite_eq_left_of_eq_true (eq_true h1)]
        simp only [hr0, hr1, ↓reduceIte, add_zero, Pi.add_apply]
  constructor
  · intro hhas
    obtain ⟨y, hy0, hchain⟩ := hasDispChain_iff.mp hhas
    obtain ⟨hc1, hc2⟩ := isDispChain_iff.mp hchain
    refine ⟨fun (k, j) ↦ y k.succ j, fun (r, i) ↦ ?_⟩
    rw [hAB]
    by_cases hr0 : r.val = 0
    · have hr0' : r = 0 := Fin.ext hr0
      subst hr0'
      have h0 := (D.mem_iff x (y 0)).mp hc1 i
      simpa [rhsVec, hy0] using h0
    · by_cases hr1 : r.val = 1
      · have hne0 : r ≠ 0 := fun h ↦ by simp [h] at hr1
        have h0 := (D.homMem_iff _ _).mp (hc2 ⟨0, by have := r.isLt; omega⟩) i
        simpa [hr0, hr1, rhsVec, hne0, hy0] using h0
      · have hne0 : r ≠ 0 := fun h ↦ by simp [h] at hr0
        have hlt : r.val - 1 < d := by omega
        have hk := (D.homMem_iff _ _).mp (hc2 ⟨r.val - 1, hlt⟩) i
        have hc1' : (⟨r.val - 1, hlt⟩ : Fin d).castSucc = (⟨r.val - 2, by omega⟩ : Fin d).succ :=
          Fin.ext (by simp; omega)
        have hc2' : (⟨r.val - 1, hlt⟩ : Fin d).succ = (⟨r.val - 1, by omega⟩ : Fin d).succ :=
          Fin.ext (by simp)
        rw [hc1', hc2'] at hk
        simpa [hr0, hr1, rhsVec, hne0] using hk
  · rintro ⟨w, hw⟩
    let y : Fin (d + 1) → Fin n → ℚ := Fin.cases (x' - x) (fun k j ↦ w (k, j))
    refine hasDispChain_iff.mpr ⟨y, rfl, isDispChain_iff.mpr ⟨?_, ?_⟩⟩
    · rw [DispLoop.mem_iff]
      intro i
      have h0 := hw (0, i)
      rw [hAB] at h0
      simpa [y, rhsVec] using h0
    · intro k
      rw [DispLoop.homMem_iff]
      intro i
      have hk := hw (k.succ, i)
      rw [hAB] at hk
      have hne0 : k.succ ≠ 0 := Fin.succ_ne_zero k
      have hval0 : k.succ.val ≠ 0 := by simp
      simp only [hval0, ↓reduceDIte, rhsVec, hne0, ↓reduceIte] at hk
      by_cases hk0 : k.val = 0
      · have hk1 : k.succ.val = 1 := by simp [hk0]
        simp only [hk1, ↓reduceDIte] at hk
        have hyA : y k.castSucc = x' - x := by
          have hc : k.castSucc = 0 := Fin.ext (by simp [hk0])
          rw [hc]; rfl
        have hyB : y k.succ = fun j ↦ w (⟨0, k.pos⟩, j) := by
          have hs : k.succ = (⟨0, k.pos⟩ : Fin d).succ := Fin.ext (by simp [hk0])
          rw [hs]; rfl
        rw [Pi.add_apply, Pi.zero_apply, hyA, hyB]
        exact hk
      · have hk1 : k.succ.val ≠ 1 := by simp; omega
        simp only [hk1, ↓reduceDIte] at hk
        have hyA : y k.castSucc = fun j ↦ w (⟨k.succ.val - 2, by omega⟩, j) := by
          have hc : k.castSucc = (⟨k.succ.val - 2, by omega⟩ : Fin d).succ :=
            Fin.ext (by simp; omega)
          rw [hc]; rfl
        have hyB : y k.succ = fun j ↦ w (⟨k.succ.val - 1, by omega⟩, j) := by
          have h1 : y k.succ = fun j ↦ w (k, j) := rfl
          have hk_eq : k = ⟨k.succ.val - 1, by omega⟩ := Fin.ext (by simp)
          rw [h1, ← hk_eq]
        rw [Pi.add_apply, Pi.zero_apply, hyA, hyB]
        exact hk

/-- If no transition can be eliminated from a nonempty rational SLC polyhedron `L`, then its
enabled states form a nonempty recurrent set (`main.tex:498-501`). -/
theorem recurrentSet_of_elimStep_fixed {L : SLCLoop ℚ m n}
    (hne : L.polyhedron.Nonempty) (hfix : elimStep L.polyhedron = L.polyhedron) :
    RecurrentSet L.step L.enabled := by
  classical
  set D := L.toDisp
  obtain ⟨ρ, _, T, _, _, hproj⟩ := Matrix.FourierMotzkin.exists_projection D.matY D.matX D.rhs
  have hen_iff : ∀ z : Fin n → ℚ, z ∈ L.enabled ↔ (T * D.matX) *ᵥ z ≤ T *ᵥ D.rhs := by
    intro z
    rw [SLCLoop.mem_enabled_iff, ← hproj z]
    constructor
    · rintro ⟨z', hstep⟩
      refine ⟨z' - z, ?_⟩
      have hmem := (D.mem_iff z (z' - z)).mp ((L.step_iff_toDisp_mem z z').mp hstep)
      simpa [add_comm] using hmem
    · rintro ⟨y, hy⟩
      refine ⟨z + y, (L.step_iff_toDisp_mem z (z + y)).mpr ?_⟩
      rw [DispLoop.mem_iff]
      simpa [add_comm, add_sub_cancel_left] using hy
  obtain ⟨⟨x₀, x₀'⟩, h0⟩ := hne
  refine RecurrentSet.of_nonempty
    ⟨x₀, (SLCLoop.mem_enabled_iff L x₀).mpr ⟨x₀', (SLCLoop.mem_polyhedron_iff L _).mp h0⟩⟩
    fun x hx ↦ ?_
  obtain ⟨x', hxx'⟩ := (SLCLoop.mem_enabled_iff L x).mp hx
  refine ⟨x', ?_, hxx'⟩
  rw [hen_iff]
  intro r
  let φ : AffineFun ℚ n := ⟨-(T * D.matX) r, (T *ᵥ D.rhs) r⟩
  have hφ_nn : ∀ q ∈ L.polyhedron, 0 ≤ φ.eval q.1 := by
    intro q hq
    have hq_en : q.1 ∈ L.enabled :=
      (SLCLoop.mem_enabled_iff L q.1).mpr ⟨q.2, (SLCLoop.mem_polyhedron_iff L q).mp hq⟩
    have hle := (hen_iff q.1).mp hq_en r
    rw [AffineFun.eval_eq_dotProduct_add]
    simp only [φ, neg_dotProduct]
    change 0 ≤ -(((T * D.matX) *ᵥ q.1) r) + (T *ᵥ D.rhs) r
    linarith
  have hmem_poly : (x, x') ∈ L.polyhedron := (SLCLoop.mem_polyhedron_iff L _).mpr hxx'
  have hmem_elim : (x, x') ∈ elimStep L.polyhedron := hfix.symm ▸ hmem_poly
  have hle_step : φ.eval x ≤ φ.eval x' := (mem_elimStep_iff.mp hmem_elim).2 φ hφ_nn
  have hnn_x : 0 ≤ φ.eval x := hφ_nn (x, x') hmem_poly
  rw [AffineFun.eval_eq_dotProduct_add, AffineFun.eval_eq_dotProduct_add] at hle_step
  rw [AffineFun.eval_eq_dotProduct_add] at hnn_x
  simp only [φ, neg_dotProduct] at hle_step hnn_x
  change (T * D.matX) r ⬝ᵥ x' ≤ (T *ᵥ D.rhs) r
  linarith

/-- If the iterative elimination algorithm reaches a nonempty fixed point at iteration `d`, then
the remaining enabled states form a recurrent set and `L` is non-terminating
(`main.tex:498-501`). -/
theorem not_terminating_of_elimIter_fixed {L : SLCLoop ℚ m n} {d : ℕ}
    (hne : (elimIter d L.polyhedron).Nonempty)
    (hfix : elimIter (d + 1) L.polyhedron = elimIter d L.polyhedron) :
    ¬ Relation.Terminating L.step := by
  obtain ⟨m', L', hpoly⟩ := elimIter_is_polyhedron L d
  rw [elimIter_succ, hpoly] at hfix
  rw [hpoly] at hne
  have hrec := recurrentSet_of_elimStep_fixed hne hfix
  have hsub : ∀ x x', L'.step x x' → L.step x x' := by
    intro x x' hstep
    have hmem : (x, x') ∈ elimIter d L.polyhedron :=
      hpoly ▸ (SLCLoop.mem_polyhedron_iff L' _).mpr hstep
    exact (SLCLoop.mem_polyhedron_iff L _).mp (elimIter_subset d L.polyhedron hmem)
  exact not_terminating_of_recurrentSet
    (RecurrentSet.of_nonempty hrec.nonempty fun x hx ↦
      let ⟨y, hy, hxy⟩ := hrec.exists_succ hx
      ⟨y, hy, hsub x y hxy⟩)

end IterativeElimination

end Papers.arxiv_2109_04630
