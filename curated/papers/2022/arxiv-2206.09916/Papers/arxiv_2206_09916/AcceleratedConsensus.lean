module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir-Salar Esteki, Hossein Moradian, and Solmaz S. Kia, "The fastest linearly converging
discrete-time average consensus using buffered information", arXiv:2206.09916 (v1),
https://arxiv.org/abs/2206.09916. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2206_09916.GraphLaplacianBasis

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Agreement Potential and NAG-C Accelerated Average Consensus

Formalization of the agreement potential and Nesterov's accelerated gradient method for convex
objectives (NAG-C) from Section V of Esteki, Moradian, and Kia, *The fastest linearly converging
discrete-time average consensus using buffered information* (`arXiv:2206.09916v1`), covering the
agreement potential $f(x) = \frac{1}{2} x^\top L x$ (Dirichlet identity, modal expansion, and
Rayleigh sandwich) and the NAG-C ($O(1/(\delta k^2))$) accelerated average consensus algorithm.

## Main declarations

All declarations live in `namespace Papers.arxiv_2206_09916`:

- **Potential**: `consensusAvgVec`, `consensusPotential`, `consensusPotential_eq_dirichlet`,
  `consensusPotential_nonneg`, `consensusPotential_eq_zero_iff`,
  `consensusEigenbasis_zero_proj_eq`, `norm_sq_sub_consensusAvgVec_eq_sum_modes`,
  `consensusPotential_eq_sum_modes`, `consensusPotential_sandwich`,
  `eq_consensusAvgVec_of_modes_zero`, `tendsto_apply_of_exp_consensusPotential`.
- **NAG-C**: `nagCState`, `nagCX`, `nagCY`, `consensusAvgVec_nagCX`,
  `consensusPotential_nagCX_le`, `consensusPotential_nagCX_le_inv_sq`, `tendsto_nagCX`.

## Source correspondence

- `main.tex` (`arXiv:2206.09916v1`, Section V):
  - Agreement potential $f(x) = \frac{1}{2} x^\top L x$: `consensusPotential`,
    `consensusPotential_eq_zero_iff`, `consensusPotential_eq_sum_modes`,
    `consensusPotential_sandwich`.
  - Eq. (17): `nagCState`, `nagCX`, `nagCY`, `consensusPotential_nagCX_le`,
    `consensusPotential_nagCX_le_inv_sq`, `tendsto_nagCX`.
-/

public section

namespace Papers.arxiv_2206_09916

open Filter Topology Matrix
open scoped Matrix InnerProductSpace

/-! ### 1. Agreement Potential and Consensus Average -/

section ConsensusPotential

/-- Constant vector on `V` whose every coordinate equals `(∑ v, r v) / Fintype.card V`. -/
noncomputable def consensusAvgVec {V : Type*} [Fintype V] (r : V → ℝ) : V → ℝ :=
  fun _ ↦ (∑ v, r v) / Fintype.card V

/-- Definitional unfolding of `consensusAvgVec`. -/
lemma consensusAvgVec_def {V : Type*} [Fintype V] (r : V → ℝ) :
    consensusAvgVec r = fun _ ↦ (∑ v, r v) / Fintype.card V := by
  funext v
  rw [consensusAvgVec]

/-- Pointwise evaluation of `consensusAvgVec`. -/
@[simp, grind =]
lemma consensusAvgVec_apply {V : Type*} [Fintype V] (r : V → ℝ) (v : V) :
    consensusAvgVec r v = (∑ w, r w) / Fintype.card V := by
  rw [consensusAvgVec]

private lemma sum_sub_consensusAvgVec {V : Type*} [Fintype V] [Nonempty V] (r : V → ℝ) :
    ∑ v, (r - consensusAvgVec r) v = 0 := by
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, consensusAvgVec_apply, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hne, sub_self]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For any weight-balanced matrix `A`, the coordinate sum of `A.outLaplacian *ᵥ x` vanishes. -/
lemma sum_outLaplacian_mulVec_eq_zero {A : Matrix V V ℝ} (hbal : A.IsWeightBalanced)
    (x : V → ℝ) : ∑ v, (A.outLaplacian *ᵥ x) v = 0 := by
  have hvec : (fun _ : V ↦ (1 : ℝ)) ᵥ* A.outLaplacian = 0 :=
    (A.isWeightBalanced_iff_vecMul_one_outLaplacian).mp hbal
  calc
    ∑ v, (A.outLaplacian *ᵥ x) v = (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (A.outLaplacian *ᵥ x) := by
      simp [dotProduct]
    _ = ((fun _ : V ↦ (1 : ℝ)) ᵥ* A.outLaplacian) ⬝ᵥ x := dotProduct_mulVec _ _ _
    _ = 0 := by rw [hvec, zero_dotProduct]

/-- Symmetry of the bilinear form `(x, y) ↦ (A.outLaplacian *ᵥ x) ⬝ᵥ y` when `A` is
symmetric. -/
lemma dotProduct_outLaplacian_comm {A : Matrix V V ℝ} (hA : A.IsSymm) (x y : V → ℝ) :
    (A.outLaplacian *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A.outLaplacian *ᵥ y) := by
  have hL : A.outLaplacian.IsSymm := (A.isSymm_outLaplacian_iff).mpr hA
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hL.eq, dotProduct_comm]

/-- The quadratic agreement potential $f(x) = \frac{1}{2} x^\top L x$ associated with `A`. -/
noncomputable def consensusPotential (A : Matrix V V ℝ) (x : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ (A.outLaplacian *ᵥ x))

/-- Definitional unfolding of `consensusPotential`. -/
lemma consensusPotential_def (A : Matrix V V ℝ) (x : V → ℝ) :
    consensusPotential A x = (1 / 2 : ℝ) * (x ⬝ᵥ (A.outLaplacian *ᵥ x)) := by
  rw [consensusPotential]

/-- Dirichlet-sum representation of `consensusPotential` for any weight-balanced matrix. -/
theorem consensusPotential_eq_dirichlet {A : Matrix V V ℝ} (hbal : A.IsWeightBalanced)
    (x : V → ℝ) :
    consensusPotential A x = (1 / 4 : ℝ) * ∑ i, ∑ j, A i j * (x i - x j) ^ 2 := by
  rw [consensusPotential_def, dotProduct_outLaplacian_mulVec_eq_dirichlet hbal]; ring

/-- Nonnegativity of `consensusPotential` on any undirected connected weighted graph. -/
theorem consensusPotential_nonneg {A : Matrix V V ℝ} (hA : IsUndirectedConnectedGraph A)
    (x : V → ℝ) : 0 ≤ consensusPotential A x := by
  rw [consensusPotential_eq_dirichlet hA.isWeightBalanced]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA.nonneg i j) (sq_nonneg _))

/-- `consensusPotential` vanishes on every constant vector. -/
@[simp]
theorem consensusPotential_const (A : Matrix V V ℝ) (c : ℝ) :
    consensusPotential A (fun _ ↦ c) = 0 := by
  rw [consensusPotential_def, outLaplacian_mulVec_const, dotProduct_zero, mul_zero]

/-- `consensusPotential` vanishes on `consensusAvgVec r`. -/
@[simp]
theorem consensusPotential_consensusAvgVec (A : Matrix V V ℝ) (r : V → ℝ) :
    consensusPotential A (consensusAvgVec r) = 0 := consensusPotential_const A _

/-- On an undirected connected weighted graph, `consensusPotential A x = 0` holds iff `x` is
constant across all vertices. -/
theorem consensusPotential_eq_zero_iff_forall_eq {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) {x : V → ℝ} :
    consensusPotential A x = 0 ↔ ∀ i j, x i = x j := by
  rw [consensusPotential_def, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  exact dotProduct_outLaplacian_mulVec_eq_zero_iff_forall_eq hA.nonneg hA.isWeightBalanced
    hA.stronglyConnected

/-- On a nonempty finite vertex set, the global minimizers (`consensusPotential = 0`) of an
undirected connected weighted graph are precisely the consensus vectors `x = consensusAvgVec x`. -/
theorem consensusPotential_eq_zero_iff [Nonempty V] {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) {x : V → ℝ} :
    consensusPotential A x = 0 ↔ x = consensusAvgVec x := by
  rw [consensusPotential_eq_zero_iff_forall_eq hA]
  refine ⟨fun hconst ↦ ?_, fun hx i j ↦ by rw [hx, consensusAvgVec_apply, consensusAvgVec_apply]⟩
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext v
  have hsum : ∑ w, x w = (Fintype.card V : ℝ) * x v₀ := by
    simpa using Finset.sum_congr rfl fun w (_ : w ∈ Finset.univ) ↦ hconst w v₀
  rw [consensusAvgVec_apply, hsum, mul_div_cancel_left₀ _ hne, hconst v v₀]

/-- Projection onto the zeroth vector of `consensusEigenbasis` equals `consensusAvgVec`. -/
theorem consensusEigenbasis_zero_proj_eq [Nonempty V] {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) (x : V → ℝ) :
    (x ⬝ᵥ ⇑(consensusEigenbasis A hA ⟨0, Fintype.card_pos⟩)) •
        ⇑(consensusEigenbasis A hA ⟨0, Fintype.card_pos⟩) = consensusAvgVec x := by
  ext v
  rw [Pi.smul_apply, smul_eq_mul, consensusEigenbasis_zero_apply A hA v, ← div_eq_mul_inv,
    dotProduct_consensusEigenbasis_zero A hA x, consensusAvgVec_apply]

/-- Parseval identity for `x - consensusAvgVec x` along higher modes of `consensusEigenbasis`. -/
theorem norm_sq_sub_consensusAvgVec_eq_sum_modes [Nonempty V] {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) (x : V → ℝ) :
    ‖WithLp.toLp 2 (x - consensusAvgVec x)‖ ^ 2 =
      ∑ m : Fin (Fintype.card V - 1),
        (x ⬝ᵥ ⇑(consensusEigenbasis A hA ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)) ^ 2 := by
  let b := consensusEigenbasis A hA
  let y : V → ℝ := x - consensusAvgVec x
  have hparseval : ‖WithLp.toLp 2 y‖ ^ 2 = ∑ k : Fin (Fintype.card V), (y ⬝ᵥ ⇑(b k)) ^ 2 := by
    rw [← LinearIsometryEquiv.norm_map b.repr, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, b.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct_comm]
  let e : Fin (Fintype.card V - 1 + 1) ≃ Fin (Fintype.card V) :=
    finCongr (Nat.sub_add_cancel Fintype.card_pos)
  have h0 : y ⬝ᵥ ⇑(b (e 0)) = 0 := by
    rw [show e 0 = ⟨0, Fintype.card_pos⟩ from Fin.ext (by simp [e])]
    simp only [b, dotProduct, consensusEigenbasis_zero_apply, ← Finset.sum_mul]
    rw [show ∑ v, y v = 0 from sum_sub_consensusAvgVec x, zero_mul]
  have hsucc : ∀ m : Fin (Fintype.card V - 1),
      y ⬝ᵥ ⇑(b (e m.succ)) = x ⬝ᵥ ⇑(b ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) := fun m ↦ by
    rw [show e m.succ = ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩ from Fin.ext (by simp [e])]
    simp only [y, sub_dotProduct]
    have horth : consensusAvgVec x ⬝ᵥ ⇑(b ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) = 0 := by
      simp only [dotProduct, consensusAvgVec_apply, ← Finset.mul_sum]
      rw [consensusEigenbasis_orth_one A hA (Nat.succ_pos m.val), mul_zero]
    rw [horth, sub_zero]
  rw [hparseval, ← Equiv.sum_comp e (fun k ↦ (y ⬝ᵥ ⇑(b k)) ^ 2), Fin.sum_univ_succ, h0]
  simp [hsucc, b]

/-- Modal quadratic expansion of `consensusPotential` along `consensusEigenbasis`. -/
theorem consensusPotential_eq_sum_modes [Nonempty V] {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) (x : V → ℝ) :
    consensusPotential A x =
      (1 / 2 : ℝ) * ∑ m : Fin (Fintype.card V - 1),
        ascOutLapEigenvalues A ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩ *
          (x ⬝ᵥ ⇑(consensusEigenbasis A hA ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)) ^ 2 := by
  let b := consensusEigenbasis A hA
  have hquad : x ⬝ᵥ (A.outLaplacian *ᵥ x) =
      ∑ k : Fin (Fintype.card V), ascOutLapEigenvalues A k * (x ⬝ᵥ ⇑(b k)) ^ 2 := by
    calc
      x ⬝ᵥ (A.outLaplacian *ᵥ x) = ⟪WithLp.toLp 2 x, WithLp.toLp 2 (A.outLaplacian *ᵥ x)⟫_ℝ := by
        rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
      _ = ⟪b.repr (WithLp.toLp 2 x), b.repr (WithLp.toLp 2 (A.outLaplacian *ᵥ x))⟫_ℝ :=
        (b.repr.inner_map_map _ _).symm
      _ = ∑ k : Fin (Fintype.card V), ascOutLapEigenvalues A k * (x ⬝ᵥ ⇑(b k)) ^ 2 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [b.repr_apply_apply, b.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        change (A.outLaplacian *ᵥ x) ⬝ᵥ ⇑(b k) * (x ⬝ᵥ ⇑(b k)) = _
        rw [dotProduct_outLaplacian_comm hA.symm, outLaplacian_mulVec_consensusEigenbasis A hA k,
          dotProduct_smul, smul_eq_mul]; ring
  let e : Fin (Fintype.card V - 1 + 1) ≃ Fin (Fintype.card V) :=
    finCongr (Nat.sub_add_cancel Fintype.card_pos)
  rw [consensusPotential_def, hquad,
    ← Equiv.sum_comp e (fun k ↦ ascOutLapEigenvalues A k * (x ⬝ᵥ ⇑(b k)) ^ 2),
    Fin.sum_univ_succ, show e 0 = ⟨0, Fintype.card_pos⟩ from Fin.ext (by simp [e]),
    ascOutLapEigenvalues_zero hA, zero_mul, zero_add]
  have hesucc : ∀ m : Fin (Fintype.card V - 1),
      e m.succ = ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩ := fun m ↦ Fin.ext (by simp [e])
  simp only [hesucc, b]

/-- Two-sided spectral Rayleigh sandwich for `consensusPotential` on a nontrivial connected
undirected weighted graph:
`(λ_2 / 2) ‖x - x_avg‖_2^2 ≤ consensusPotential A x ≤ (λ_N / 2) ‖x - x_avg‖_2^2`. -/
theorem consensusPotential_sandwich [Nontrivial V] {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) (x : V → ℝ) :
    (lapLambdaTwo A / 2) * ‖WithLp.toLp 2 (x - consensusAvgVec x)‖ ^ 2 ≤ consensusPotential A x ∧
      consensusPotential A x ≤
        (lapLambdaMax A / 2) * ‖WithLp.toLp 2 (x - consensusAvgVec x)‖ ^ 2 := by
  rw [consensusPotential_eq_sum_modes hA x, norm_sq_sub_consensusAvgVec_eq_sum_modes hA x]
  refine ⟨?_, ?_⟩
  · have hsum : lapLambdaTwo A * ∑ m : Fin (Fintype.card V - 1),
          (x ⬝ᵥ ⇑(consensusEigenbasis A hA ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)) ^ 2 ≤
        ∑ m : Fin (Fintype.card V - 1),
          ascOutLapEigenvalues A ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩ *
            (x ⬝ᵥ ⇑(consensusEigenbasis A hA ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right
        (ascOutLapEigenvalues_mem_Icc A (i := ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)
          (Nat.succ_pos m.val)).1 (sq_nonneg _)
    linarith
  · have hsum : ∑ m : Fin (Fintype.card V - 1),
          ascOutLapEigenvalues A ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩ *
            (x ⬝ᵥ ⇑(consensusEigenbasis A hA ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)) ^ 2 ≤
        lapLambdaMax A * ∑ m : Fin (Fintype.card V - 1),
          (x ⬝ᵥ ⇑(consensusEigenbasis A hA ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right
        (ascOutLapEigenvalues_mem_Icc A (i := ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)
          (Nat.succ_pos m.val)).2 (sq_nonneg _)
    linarith

/-- A vector whose consensus average equals `consensusAvgVec r` and whose projections onto all
higher eigenvectors of `consensusEigenbasis` vanish equals `consensusAvgVec r`. -/
lemma eq_consensusAvgVec_of_modes_zero [Nonempty V] {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) {z r : V → ℝ}
    (havg : consensusAvgVec z = consensusAvgVec r)
    (hmodes : ∀ m : Fin (Fintype.card V - 1),
      z ⬝ᵥ ⇑(consensusEigenbasis A hA ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) = 0) :
    z = consensusAvgVec r := by
  rw [consensusEigenbasis_expansion A hA z, consensusEigenbasis_zero_proj_eq hA, havg,
    Finset.sum_eq_zero fun m _ ↦ by rw [hmodes m, zero_smul], add_zero]

private lemma tendsto_apply_of_tendsto_consensusPotential [Nontrivial V] {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) {r : V → ℝ} {z : ℕ → V → ℝ}
    (havg : ∀ k, consensusAvgVec (z k) = consensusAvgVec r)
    (hpot : Tendsto (fun k ↦ consensusPotential A (z k)) atTop (𝓝 0)) (v : V) :
    Tendsto (fun k ↦ z k v) atTop (𝓝 ((∑ w, r w) / Fintype.card V)) := by
  have hlam2 : 0 < lapLambdaTwo A := lapLambdaTwo_pos hA
  have hsq_le : ∀ k, (z k v - (∑ w, r w) / Fintype.card V) ^ 2 ≤
      (2 / lapLambdaTwo A) * consensusPotential A (z k) := fun k ↦ by
    have hcoord : (z k v - consensusAvgVec (z k) v) ^ 2 ≤
        ‖WithLp.toLp 2 (z k - consensusAvgVec (z k))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
        Finset.single_le_sum (f := fun u ↦ ‖(z k - consensusAvgVec (z k)) u‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ v)
    have hnorm_le : ‖WithLp.toLp 2 (z k - consensusAvgVec (z k))‖ ^ 2 ≤
        (2 / lapLambdaTwo A) * consensusPotential A (z k) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlam2]
      linarith [(consensusPotential_sandwich hA (z k)).1]
    have havg_v : consensusAvgVec (z k) v = (∑ w, r w) / Fintype.card V := by
      rw [havg k, consensusAvgVec_apply]
    rw [← havg_v]; exact hcoord.trans hnorm_le
  have hsq0 : Tendsto (fun k ↦ (z k v - (∑ w, r w) / Fintype.card V) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) hsq_le (by simpa using hpot.const_mul (2 / lapLambdaTwo A))
  have habs0 : Tendsto (fun k ↦ |z k v - (∑ w, r w) / Fintype.card V|) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using (Real.continuous_sqrt.tendsto 0).comp hsq0
  rw [tendsto_iff_norm_sub_tendsto_zero]; simpa [Real.norm_eq_abs] using habs0

/-- Coordinatewise asymptotic average consensus deduced from exponential decay of
`consensusPotential` along a consensus-average-preserving trajectory. -/
theorem tendsto_apply_of_exp_consensusPotential [Nontrivial V] {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) {r : V → ℝ} {z : ℕ → V → ℝ} {D r₀ : ℝ}
    (hr₀_nn : 0 ≤ r₀) (hr₀_lt : r₀ < 1)
    (havg : ∀ k, consensusAvgVec (z k) = consensusAvgVec r)
    (hbound : ∀ k, 2 ≤ k → consensusPotential A (z k) ≤ D * r₀ ^ k) (v : V) :
    Tendsto (fun k ↦ z k v) atTop (𝓝 ((∑ w, r w) / Fintype.card V)) := by
  refine tendsto_apply_of_tendsto_consensusPotential hA havg ?_ v
  have hrhs0 : Tendsto (fun k : ℕ ↦ D * r₀ ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀_nn hr₀_lt).const_mul D
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs0
    (Eventually.of_forall fun k ↦ consensusPotential_nonneg hA (z k)) ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  exact hbound k hk

end ConsensusPotential

/-! ### 2. NAG-C Accelerated Average Consensus -/

section NAGC

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Paired state `(x(k), y(k))` of the NAG-C accelerated average consensus iteration. -/
noncomputable def nagCState (A : Matrix V V ℝ) (δ : ℝ) (r : V → ℝ) : ℕ → (V → ℝ) × (V → ℝ)
  | 0 => (r, r)
  | k + 1 =>
    let ynext := (nagCState A δ r k).1 - δ • (A.outLaplacian *ᵥ (nagCState A δ r k).1)
    (ynext + (((k : ℝ) + 1) / ((k : ℝ) + 3)) • (ynext - (nagCState A δ r k).2), ynext)

/-- Definitional unfolding of `nagCState`. -/
lemma nagCState_def (A : Matrix V V ℝ) (δ : ℝ) (r : V → ℝ) (k : ℕ) :
    nagCState A δ r k = match k with
      | 0 => (r, r)
      | k + 1 =>
        let ynext := (nagCState A δ r k).1 - δ • (A.outLaplacian *ᵥ (nagCState A δ r k).1)
        (ynext + (((k : ℝ) + 1) / ((k : ℝ) + 3)) • (ynext - (nagCState A δ r k).2), ynext) := by
  cases k <;> rw [nagCState]

/-- Primary extrapolated state `x(k)` of the NAG-C accelerated average consensus algorithm. -/
noncomputable def nagCX (A : Matrix V V ℝ) (δ : ℝ) (r : V → ℝ) (k : ℕ) : V → ℝ :=
  (nagCState A δ r k).1

/-- Definitional unfolding of `nagCX`. -/
lemma nagCX_def (A : Matrix V V ℝ) (δ : ℝ) (r : V → ℝ) (k : ℕ) :
    nagCX A δ r k = (nagCState A δ r k).1 := by
  rw [nagCX]

/-- Auxiliary gradient-step state `y(k)` of the NAG-C accelerated average consensus algorithm. -/
noncomputable def nagCY (A : Matrix V V ℝ) (δ : ℝ) (r : V → ℝ) (k : ℕ) : V → ℝ :=
  (nagCState A δ r k).2

/-- Definitional unfolding of `nagCY`. -/
lemma nagCY_def (A : Matrix V V ℝ) (δ : ℝ) (r : V → ℝ) (k : ℕ) :
    nagCY A δ r k = (nagCState A δ r k).2 := by
  rw [nagCY]

@[simp, grind =] lemma nagCState_zero (A : Matrix V V ℝ) (δ : ℝ) (r : V → ℝ) :
    nagCState A δ r 0 = (r, r) := by rw [nagCState]
@[simp, grind =] lemma nagCX_zero (A : Matrix V V ℝ) (δ : ℝ) (r : V → ℝ) : nagCX A δ r 0 = r := by
  rw [nagCX, nagCState_zero]
@[simp, grind =] lemma nagCY_zero (A : Matrix V V ℝ) (δ : ℝ) (r : V → ℝ) : nagCY A δ r 0 = r := by
  rw [nagCY, nagCState_zero]
@[simp, grind =] lemma nagCY_succ (A : Matrix V V ℝ) (δ : ℝ) (r : V → ℝ) (k : ℕ) :
    nagCY A δ r (k + 1) = nagCX A δ r k - δ • (A.outLaplacian *ᵥ nagCX A δ r k) := by
  rw [nagCY, nagCState, nagCX_def]
@[simp, grind =] lemma nagCX_succ (A : Matrix V V ℝ) (δ : ℝ) (r : V → ℝ) (k : ℕ) :
    nagCX A δ r (k + 1) = nagCY A δ r (k + 1) +
      (((k : ℝ) + 1) / ((k : ℝ) + 3)) • (nagCY A δ r (k + 1) - nagCY A δ r k) := by
  rw [nagCX, nagCState, nagCY_def, nagCY_def, nagCState]

private lemma sum_nagCX_and_nagCY_eq {A : Matrix V V ℝ} (hbal : A.IsWeightBalanced)
    (δ : ℝ) (r : V → ℝ) (k : ℕ) :
    (∑ v, nagCX A δ r k v = ∑ v, r v) ∧ (∑ v, nagCY A δ r k v = ∑ v, r v) := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have hy : ∑ v, nagCY A δ r (k + 1) v = ∑ v, r v := by
      simp only [nagCY_succ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, sum_outLaplacian_mulVec_eq_zero hbal, mul_zero, sub_zero, ih.1]
    refine ⟨?_, hy⟩
    simp only [nagCX_succ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hy, ih.2, sub_self,
      mul_zero, add_zero]

/-- Consensus-average preservation for `nagCX` on any weight-balanced graph. -/
theorem consensusAvgVec_nagCX {A : Matrix V V ℝ} (hbal : A.IsWeightBalanced) (δ : ℝ) (r : V → ℝ)
    (k : ℕ) : consensusAvgVec (nagCX A δ r k) = consensusAvgVec r := by
  ext v; rw [consensusAvgVec_apply, (sum_nagCX_and_nagCY_eq hbal δ r k).1, consensusAvgVec_apply]

/-- Consensus-average preservation for `nagCY` on any weight-balanced graph. -/
theorem consensusAvgVec_nagCY {A : Matrix V V ℝ} (hbal : A.IsWeightBalanced) (δ : ℝ) (r : V → ℝ)
    (k : ℕ) : consensusAvgVec (nagCY A δ r k) = consensusAvgVec r := by
  ext v; rw [consensusAvgVec_apply, (sum_nagCX_and_nagCY_eq hbal δ r k).2, consensusAvgVec_apply]

/-- Modal decoupling of `nagCY` along `consensusEigenbasis`. -/
theorem nagCY_succ_dotProduct_consensusEigenbasis [Nonempty V] {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) (δ : ℝ) (r : V → ℝ) (k : ℕ)
    (i : Fin (Fintype.card V)) :
    nagCY A δ r (k + 1) ⬝ᵥ ⇑(consensusEigenbasis A hA i) =
      (1 - δ * ascOutLapEigenvalues A i) * (nagCX A δ r k ⬝ᵥ ⇑(consensusEigenbasis A hA i)) := by
  rw [nagCY_succ, sub_dotProduct, smul_dotProduct, dotProduct_outLaplacian_comm hA.symm,
    outLaplacian_mulVec_consensusEigenbasis A hA i, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

/-- Modal decoupling of `nagCX` along `consensusEigenbasis`. -/
theorem nagCX_succ_dotProduct_consensusEigenbasis [Nonempty V] {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) (δ : ℝ) (r : V → ℝ) (k : ℕ)
    (i : Fin (Fintype.card V)) :
    nagCX A δ r (k + 1) ⬝ᵥ ⇑(consensusEigenbasis A hA i) =
      (nagCY A δ r (k + 1) ⬝ᵥ ⇑(consensusEigenbasis A hA i)) + (((k : ℝ) + 1) / ((k : ℝ) + 3)) *
        ((nagCY A δ r (k + 1) ⬝ᵥ ⇑(consensusEigenbasis A hA i)) -
          (nagCY A δ r k ⬝ᵥ ⇑(consensusEigenbasis A hA i))) := by
  rw [nagCX_succ, add_dotProduct, smul_dotProduct, sub_dotProduct, smul_eq_mul]

private lemma nagC_scalar_lyapunov_sub (a : ℝ) (k : ℕ) (xk yk : ℝ) :
    let ynext := (1 - a) * xk
    let xnext := ynext + (((k : ℝ) + 1) / ((k : ℝ) + 3)) * (ynext - yk)
    let Vk := a * ((k : ℝ) + 1) * ((k : ℝ) + 2) * yk ^ 2 +
      (((k : ℝ) + 2) * xk - ((k : ℝ) + 1) * yk) ^ 2
    let Vnext := a * ((k : ℝ) + 2) * ((k : ℝ) + 3) * ynext ^ 2 +
      (((k : ℝ) + 3) * xnext - ((k : ℝ) + 2) * ynext) ^ 2
    Vk - Vnext = a * ((k : ℝ) + 2) * (((k : ℝ) + 1) * (xk - yk) ^ 2 +
      a * (((k : ℝ) + 4) - ((k : ℝ) + 3) * a) * xk ^ 2) := by
  intro ynext xnext Vk Vnext; have hk3 : ((k : ℝ) + 3) ≠ 0 := by positivity
  have hlin : ((k : ℝ) + 3) * xnext - ((k : ℝ) + 2) * ynext =
      (((k : ℝ) + 2) * xk - ((k : ℝ) + 1) * yk) - a * ((k : ℝ) + 2) * xk := by
    dsimp [xnext, ynext]; field_simp [hk3]; ring
  dsimp [Vk, Vnext]; rw [hlin]; dsimp [ynext]; ring

private lemma nagC_scalar_mode_bound {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {x y : ℕ → ℝ} (hx0 : x 0 = y 0) (hy : ∀ k, y (k + 1) = (1 - a) * x k)
    (hx : ∀ k, x (k + 1) = y (k + 1) + (((k : ℝ) + 1) / ((k : ℝ) + 3)) * (y (k + 1) - y k))
    (k : ℕ) : a * ((k : ℝ) + 2) ^ 2 * (x k) ^ 2 ≤ 6 * (x 0) ^ 2 := by
  let V : ℕ → ℝ := fun n ↦ a * ((n : ℝ) + 1) * ((n : ℝ) + 2) * (y n) ^ 2 +
    (((n : ℝ) + 2) * x n - ((n : ℝ) + 1) * y n) ^ 2
  have hV_le : V k ≤ V 0 := by
    induction k with
    | zero => exact le_rfl
    | succ n ih =>
      have hsub := nagC_scalar_lyapunov_sub a n (x n) (y n)
      dsimp only at hsub; rw [← hy n, ← hx n] at hsub
      have hdiff_eq : V n - V (n + 1) = a * ((n : ℝ) + 2) * (((n : ℝ) + 1) * (x n - y n) ^ 2 +
          a * (((n : ℝ) + 4) - ((n : ℝ) + 3) * a) * (x n) ^ 2) := by
        dsimp [V]; push_cast; linarith [hsub]
      have hcoef : 0 ≤ ((n : ℝ) + 4) - ((n : ℝ) + 3) * a := by nlinarith
      have hdiff_nn : 0 ≤ V n - V (n + 1) := by
        rw [hdiff_eq]
        exact mul_nonneg (mul_nonneg ha0 (by positivity))
          (add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
            (mul_nonneg (mul_nonneg ha0 hcoef) (sq_nonneg _)))
      linarith
  have hV0 : V 0 ≤ 3 * (x 0) ^ 2 := by
    dsimp [V]; rw [← hx0]; push_cast; nlinarith [sq_nonneg (x 0)]
  set c : ℝ := (k : ℝ) + 1; set d : ℝ := (k : ℝ) + 2
  have hc : 0 < c := by positivity
  have hd : 0 < d := by positivity
  have hadc : 0 < a * d + c := add_pos_of_nonneg_of_pos (mul_nonneg ha0 hd.le) hc
  have hid : (a * d + c) * (2 * V k - a * d ^ 2 * (x k) ^ 2) =
      2 * c * ((a * d + c) * y k - d * x k) ^ 2 + a * d ^ 2 * ((1 - a) * d + 1) * (x k) ^ 2 := by
    dsimp [V]
    change (a * d + c) * (2 * (a * c * d * (y k) ^ 2 + (d * x k - c * y k) ^ 2) -
        a * d ^ 2 * (x k) ^ 2) = _
    rw [show d = c + 1 by dsimp [c, d]; ring]; ring
  have hrhs_nn : 0 ≤ (a * d + c) * (2 * V k - a * d ^ 2 * (x k) ^ 2) := by
    rw [hid]
    exact add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (mul_nonneg ha0 (sq_nonneg _))
        (add_nonneg (mul_nonneg (sub_nonneg.mpr ha1) hd.le) zero_le_one)) (sq_nonneg _))
  linarith [nonneg_of_mul_nonneg_right hrhs_nn hadc]

/-- Inverse-quadratic potential convergence bound for NAG-C average consensus: for any nontrivial
connected undirected weighted graph and stepsize `0 < δ ≤ 1 / lapLambdaMax A`,
`consensusPotential A (nagCX A δ r k) ≤ 6 / (δ * (k + 2)^2) * ‖r - consensusAvgVec r‖_2^2`. -/
theorem consensusPotential_nagCX_le [Nontrivial V] {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ 1 / lapLambdaMax A) (r : V → ℝ) (k : ℕ) :
    consensusPotential A (nagCX A δ r k) ≤
      6 / (δ * ((k : ℝ) + 2) ^ 2) * ‖WithLp.toLp 2 (r - consensusAvgVec r)‖ ^ 2 := by
  have hmax_pos : 0 < lapLambdaMax A :=
    lt_of_lt_of_le (lapLambdaTwo_pos hA) (lapLambdaTwo_le_lapLambdaMax A)
  have hδmax : δ * lapLambdaMax A ≤ 1 := (le_div_iff₀ hmax_pos).mp hδ_le
  rw [consensusPotential_eq_sum_modes hA, norm_sq_sub_consensusAvgVec_eq_sum_modes hA,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  let idx : Fin (Fintype.card V) := ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩
  let lam : ℝ := ascOutLapEigenvalues A idx
  let vm : V → ℝ := ⇑(consensusEigenbasis A hA idx)
  have hlam_pos : 0 < lam := ascOutLapEigenvalues_pos_of_ne_zero hA (Nat.succ_pos m.val)
  have hlam_le : lam ≤ lapLambdaMax A := (ascOutLapEigenvalues_mem_Icc A (Nat.succ_pos m.val)).2
  have hmode := nagC_scalar_mode_bound (by positivity : 0 ≤ δ * lam)
    ((mul_le_mul_of_nonneg_left hlam_le hδ_pos.le).trans hδmax)
    (x := fun n ↦ nagCX A δ r n ⬝ᵥ vm) (y := fun n ↦ nagCY A δ r n ⬝ᵥ vm) rfl
    (fun n ↦ nagCY_succ_dotProduct_consensusEigenbasis hA δ r n idx)
    (fun n ↦ nagCX_succ_dotProduct_consensusEigenbasis hA δ r n idx) k
  simp only [nagCX_zero] at hmode
  rw [div_mul_eq_mul_div 6, le_div_iff₀ (by positivity : 0 < δ * ((k : ℝ) + 2) ^ 2)]
  change (1 / 2 : ℝ) * (lam * (nagCX A δ r k ⬝ᵥ vm) ^ 2) * (δ * ((k : ℝ) + 2) ^ 2) ≤
    6 * (r ⬝ᵥ vm) ^ 2
  nlinarith [hmode, sq_nonneg (r ⬝ᵥ vm)]

/-- Explicit $O(1 / (\delta k^2))$ potential decay for NAG-C average consensus for all `1 ≤ k`. -/
theorem consensusPotential_nagCX_le_inv_sq [Nontrivial V] {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ 1 / lapLambdaMax A) (r : V → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    consensusPotential A (nagCX A δ r k) ≤
      6 / (δ * (k : ℝ) ^ 2) * ‖WithLp.toLp 2 (r - consensusAvgVec r)‖ ^ 2 := by
  refine (consensusPotential_nagCX_le hA hδ_pos hδ_le r k).trans ?_
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (by nlinarith) hδ_pos.le)) (sq_nonneg _)

/-- Asymptotic average consensus of `nagCX` on any nontrivial connected undirected weighted
graph with stepsize `0 < δ ≤ 1 / lapLambdaMax A`. -/
theorem tendsto_nagCX [Nontrivial V] {A : Matrix V V ℝ} (hA : IsUndirectedConnectedGraph A)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / lapLambdaMax A) (r : V → ℝ) (v : V) :
    Tendsto (fun k ↦ nagCX A δ r k v) atTop (𝓝 ((∑ w, r w) / Fintype.card V)) := by
  refine tendsto_apply_of_tendsto_consensusPotential hA
    (fun k ↦ consensusAvgVec_nagCX hA.isWeightBalanced δ r k) ?_ v
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hbound : Tendsto (fun k : ℕ ↦
      6 / (δ * ((k : ℝ) + 2) ^ 2) * ‖WithLp.toLp 2 (r - consensusAvgVec r)‖ ^ 2) atTop (𝓝 0) := by
    have hrew : (fun k : ℕ ↦
          6 / (δ * ((k : ℝ) + 2) ^ 2) * ‖WithLp.toLp 2 (r - consensusAvgVec r)‖ ^ 2) =
        fun k : ℕ ↦ (6 / δ * ‖WithLp.toLp 2 (r - consensusAvgVec r)‖ ^ 2) *
          (((k : ℝ) + 2)⁻¹ * ((k : ℝ) + 2)⁻¹) := by ext k; field_simp
    rw [hrew]
    simpa using (hinv.mul hinv).const_mul (6 / δ * ‖WithLp.toLp 2 (r - consensusAvgVec r)‖ ^ 2)
  exact squeeze_zero (fun k ↦ consensusPotential_nonneg hA (nagCX A δ r k))
    (fun k ↦ consensusPotential_nagCX_le hA hδ_pos hδ_le r k) hbound

end NAGC

end Papers.arxiv_2206_09916
