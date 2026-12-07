module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Służalec, Marcin Łoś, Askold Vilkha,
   Maciej Paszyński, "Python library supporting Discrete Variational Formulations and training
   solutions with Collocation-based Robust Variational Physics Informed Neural Networks
   (DVF-CRVPINN)", arXiv:2604.15398 (v1), https://arxiv.org/abs/2604.15398v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15398.DiscreteStokesSpaces
public import Papers.arxiv_2604_15398.DiscreteSpectralBasis

/-!
# Spectral Neumann Poisson Potential and $H^{1/2}$ Boundary Trace Bounds

Given a zero-mean interior pressure $q \in P_h$ vanishing on $\partial\Omega_h$, this module
constructs the Neumann discrete Poisson velocity potential `poissonPotentialVel` satisfying
$\mathrm{div}_h \bm{u}^\varphi = q$, establishes its interior $H^1$ bounds via 2D DCT/DST
Parseval identities, computes the exact 1D sine-series traces along the four inner boundary edges,
and proves the mesh-uniform $H^{1/2}$ trace bound needed for the boundary streamfunction curl
corrector in `DiscreteBabuskaAziz`.

## Main declarations

* `Papers.arxiv_2604_15398.poissonPotentialVel`: Neumann discrete Poisson potential velocity in
  $V_h$ for $q \in P_h$.
* `Papers.arxiv_2604_15398.divH_poissonPotentialVel`: exact identity
  $\mathrm{div}_h(\mathrm{poissonPotentialVel}\; q) = q$ when $q|_{\partial\Omega_h} = 0$.
* `Papers.arxiv_2604_15398.norm_diffXPos_poissonPotentialUx_sq_le`,
  `Papers.arxiv_2604_15398.norm_diffYPos_poissonPotentialUy_sq_le`,
  `Papers.arxiv_2604_15398.interior_diffYPos_poissonPotentialUx_sq_le`,
  `Papers.arxiv_2604_15398.interior_diffXPos_poissonPotentialUy_sq_le`: mesh-uniform $L_2^h$
  bounds for all interior derivatives of `poissonPotentialVel`.
* `Papers.arxiv_2604_15398.traceBot`, `Papers.arxiv_2604_15398.traceTop`,
  `Papers.arxiv_2604_15398.traceLeft`, `Papers.arxiv_2604_15398.traceRight`: 1D DST trace
  coefficients along the four inner boundary lines and their uniform $H^{1/2}$ norm bounds.

## Source correspondence

Supports Section 3 (`lem:babuska-aziz`, `lem:div-bound`, `paper.tex`,
`arXiv:2604.15398v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators RealInnerProductSpace
open NumericalAnalysis

namespace Papers.arxiv_2604_15398

/-- Interior cell restriction $f(a, b) = q(a + 1, b + 1)$ of $q \in P_h$ on
$\mathrm{Fin}\, (N - 1)^2$. -/
def interiorRestriction {N : ℕ} [NeZero N] (q : Ph N) (p : Fin (N - 1) × Fin (N - 1)) : ℝ :=
  q.val (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩)

lemma sum_grid_eq_interior_fin {N : ℕ} (f : Dh N)
    (hf : ∀ pt : GridPoint N, isBoundaryPoint pt → f pt = 0) :
    ∑ pt : GridPoint N, f pt =
      ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
        f (⟨a.1 + 1, by omega⟩, ⟨b.1 + 1, by omega⟩) := by
  by_cases hN2 : N < 2
  · have hm : N - 1 = 0 := by omega
    rw [Fintype.sum_prod_type]
    have hzero : ∀ i : Fin (N + 1), ∑ j : Fin (N + 1), f (i, j) = 0 := by
      intro i
      refine Finset.sum_eq_zero fun j _ ↦ hf (i, j) ?_
      rw [isBoundaryPoint_iff]
      dsimp only
      omega
    simp [hzero, hm]
  · obtain ⟨m, hm⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    subst hm
    rw [Fintype.sum_prod_type]
    have hrow : ∀ i : Fin (m + 1 + 1),
        ∑ j : Fin (m + 1 + 1), f (i, j) =
          if 1 ≤ i.1 ∧ i.1 ≤ m then
            ∑ b : Fin m, f (i, ⟨b.1 + 1, by omega⟩)
          else 0 := by
      intro i
      by_cases hi : 1 ≤ i.1 ∧ i.1 ≤ m
      · simp only [hi, and_self, ↓reduceIte]
        rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
        have h0 : f (i, 0) = 0 := hf (i, 0) (by rw [isBoundaryPoint_iff]; simp)
        have hlast : f (i, (Fin.last m).succ) = 0 :=
          hf (i, (Fin.last m).succ) (by rw [isBoundaryPoint_iff]; simp)
        rw [h0, hlast, zero_add, add_zero]
        rfl
      · simp only [hi, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ ↦ hf (i, j) ?_
        rw [isBoundaryPoint_iff]
        dsimp only
        omega
    simp_rw [hrow]
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.val_zero, nonpos_iff_eq_zero, one_ne_zero, false_and, ↓reduceIte, Fin.val_succ,
      Fin.val_last, add_le_iff_nonpos_right, and_false, zero_add, add_zero]
    refine Finset.sum_bij (fun (x : Fin m) _ ↦ (⟨x.1, by omega⟩ : Fin (m + 1 - 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun a _ ↦ ⟨⟨a.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun x _ ↦ ?_)
    have hx : 1 ≤ x.castSucc.1 + 1 ∧ x.castSucc.1 + 1 ≤ m := by
      simp only [Fin.val_castSucc]; omega
    simp only [hx, and_self, ↓reduceIte]
    rfl

lemma interiorRestriction_sum_eq_zero {N : ℕ} [NeZero N] (q : Ph N)
    (hq_bd : ∀ pt : GridPoint N, isBoundaryPoint pt → q.val pt = 0) :
    ∑ a : Fin (N - 1), ∑ b : Fin (N - 1), interiorRestriction q (a, b) = 0 := by
  have hmean := q.mem.2
  rw [DiscreteL2Space.inner_eq_sum] at hmean
  have hh2 : (gridStep N) ^ 2 ≠ 0 := (gridStep_sq_pos N).ne'
  have hsum0 : ∑ pt : GridPoint N, q.val pt * oneDh N pt = 0 :=
    (mul_eq_zero.mp hmean).resolve_left hh2
  simp only [oneDh_apply, mul_one] at hsum0
  rw [sum_grid_eq_interior_fin q.val hq_bd] at hsum0
  exact hsum0

lemma norm_Ph_sq_eq_interior_sum {N : ℕ} [NeZero N] (q : Ph N)
    (hq_bd : ∀ pt : GridPoint N, isBoundaryPoint pt → q.val pt = 0) :
    ‖q‖ ^ 2 = (gridStep N) ^ 2 *
      ∑ a : Fin (N - 1), ∑ b : Fin (N - 1), interiorRestriction q (a, b) ^ 2 := by
  rw [Ph.norm_eq, ← real_inner_self_eq_norm_sq, DiscreteL2Space.inner_eq_sum]
  have hbd_sq : ∀ pt : GridPoint N, isBoundaryPoint pt → q.val pt * q.val pt = 0 := by
    intro pt hpt; rw [hq_bd pt hpt, mul_zero]
  let qsq : Dh N := ⟨fun pt ↦ q.val pt * q.val pt⟩
  rw [show (∑ pt : GridPoint N, q.val pt * q.val pt) = ∑ pt : GridPoint N, qsq pt from rfl]
  rw [sum_grid_eq_interior_fin qsq hbd_sq]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  dsimp only [qsq, interiorRestriction, DiscreteL2Space.mk_apply]
  ring

/-- Spectral coefficient $\hat{\psi}_{k,l} = -\hat{f}_{k,l} / (\sigma_k^2 + \sigma_l^2)$ for
$(k, l) \ne (0, 0)$ and $0$ at $(0, 0)$. -/
def spectralPsiHat {N : ℕ} [NeZero N] (q : Ph N) (k l : Fin (N - 1)) : ℝ :=
  if k.1 = 0 ∧ l.1 = 0 then 0
  else -dctCoeff2D (N - 1) (interiorRestriction q) k l /
    (sinHalfFreq (N - 1) k.1 ^ 2 + sinHalfFreq (N - 1) l.1 ^ 2)

lemma spectralPsiHat_zero_zero {N : ℕ} [NeZero N] (q : Ph N) (hm : 0 < N - 1) :
    spectralPsiHat q ⟨0, hm⟩ ⟨0, hm⟩ = 0 := by
  simp [spectralPsiHat]

lemma spectralPsiHat_denom_pos {N : ℕ} {k l : Fin (N - 1)}
    (hkl : ¬(k.1 = 0 ∧ l.1 = 0)) :
    0 < sinHalfFreq (N - 1) k.1 ^ 2 + sinHalfFreq (N - 1) l.1 ^ 2 := by
  by_cases hk : k.1 = 0
  · have hl0 : 0 < l.1 := by omega
    have hsl := sinHalfFreq_pos hl0 l.2
    positivity
  · have hk0 : 0 < k.1 := Nat.pos_of_ne_zero hk
    have hsk := sinHalfFreq_pos hk0 k.2
    positivity

lemma spectralPsiHat_mul_denom {N : ℕ} [NeZero N] (q : Ph N)
    (hq_bd : ∀ pt : GridPoint N, isBoundaryPoint pt → q.val pt = 0) (k l : Fin (N - 1)) :
    -(sinHalfFreq (N - 1) k.1 ^ 2 + sinHalfFreq (N - 1) l.1 ^ 2) * spectralPsiHat q k l =
      dctCoeff2D (N - 1) (interiorRestriction q) k l := by
  by_cases hkl : k.1 = 0 ∧ l.1 = 0
  · rcases hkl with ⟨hk0, hl0⟩
    have hm : 0 < N - 1 := Nat.lt_of_le_of_lt (Nat.zero_le _) k.2
    have hkeq : k = ⟨0, hm⟩ := Fin.ext hk0
    have hleq : l = ⟨0, hm⟩ := Fin.ext hl0
    subst hkeq; subst hleq
    have h00 := dctCoeff2D_zero_zero (interiorRestriction q)
      (interiorRestriction_sum_eq_zero q hq_bd) hm
    simp [spectralPsiHat, sinHalfFreq_zero, h00]
  · have hpos := spectralPsiHat_denom_pos hkl
    dsimp only [spectralPsiHat]
    simp only [hkl, ↓reduceIte]
    field_simp [hpos.ne']

/-- Horizontal component of the spectral Neumann Poisson potential velocity field. -/
def poissonPotentialUxVal {N : ℕ} [NeZero N] (q : Ph N) (pt : GridPoint N) : ℝ :=
  if 1 ≤ pt.1.1 ∧ pt.1.1 ≤ N - 2 ∧ 1 ≤ pt.2.1 ∧ pt.2.1 ≤ N - 1 then
    gridStep N * ∑ k : Fin (N - 1), ∑ l : Fin (N - 1),
      spectralPsiHat q k l * (-sinHalfFreq (N - 1) k.1 * sinMode (N - 1) k.1 pt.1.1) *
        cosMode (N - 1) l.1 (pt.2.1 - 1)
  else 0

/-- Vertical component of the spectral Neumann Poisson potential velocity field. -/
def poissonPotentialUyVal {N : ℕ} [NeZero N] (q : Ph N) (pt : GridPoint N) : ℝ :=
  if 1 ≤ pt.1.1 ∧ pt.1.1 ≤ N - 1 ∧ 1 ≤ pt.2.1 ∧ pt.2.1 ≤ N - 2 then
    gridStep N * ∑ k : Fin (N - 1), ∑ l : Fin (N - 1),
      spectralPsiHat q k l * cosMode (N - 1) k.1 (pt.1.1 - 1) *
        (-sinHalfFreq (N - 1) l.1 * sinMode (N - 1) l.1 pt.2.1)
  else 0

lemma poissonPotentialUxVal_mem_D0h {N : ℕ} [NeZero N] (q : Ph N) :
    (⟨poissonPotentialUxVal q⟩ : Dh N) ∈ D0hSubmodule N := by
  intro pt hp
  simp only [poissonPotentialUxVal, DiscreteL2Space.mk_apply, isBoundaryPoint_iff] at hp ⊢
  split_ifs with h
  · omega
  · rfl

lemma poissonPotentialUyVal_mem_D0h {N : ℕ} [NeZero N] (q : Ph N) :
    (⟨poissonPotentialUyVal q⟩ : Dh N) ∈ D0hSubmodule N := by
  intro pt hp
  simp only [poissonPotentialUyVal, DiscreteL2Space.mk_apply, isBoundaryPoint_iff] at hp ⊢
  split_ifs with h
  · omega
  · rfl

/-- Spectral Neumann discrete Poisson potential velocity $\bm{u}^\varphi \in V_h$ solving
$\mathrm{div}_h \bm{u}^\varphi = q$ for any $q \in P_h$ vanishing on $\partial\Omega_h$. -/
def poissonPotentialVel {N : ℕ} [NeZero N] (q : Ph N) : Vh N :=
  ⟨⟨⟨poissonPotentialUxVal q⟩, poissonPotentialUxVal_mem_D0h q⟩,
   ⟨⟨poissonPotentialUyVal q⟩, poissonPotentialUyVal_mem_D0h q⟩⟩

lemma poissonPotentialVel_x_apply {N : ℕ} [NeZero N] (q : Ph N) (pt : GridPoint N) :
    (poissonPotentialVel q).x.val pt = poissonPotentialUxVal q pt := by
  dsimp only [poissonPotentialVel, DiscreteL2Space.mk_apply]

lemma poissonPotentialVel_y_apply {N : ℕ} [NeZero N] (q : Ph N) (pt : GridPoint N) :
    (poissonPotentialVel q).y.val pt = poissonPotentialUyVal q pt := by
  dsimp only [poissonPotentialVel, DiscreteL2Space.mk_apply]

private lemma neumannDiff_cosMode {m : ℕ} (hm : 2 ≤ m) (k a : Fin m) :
    (if a.1 + 1 < m then -sinHalfFreq m k.1 * sinMode m k.1 (a.1 + 1) else 0) -
      (if 0 < a.1 then -sinHalfFreq m k.1 * sinMode m k.1 a.1 else 0) =
      -(sinHalfFreq m k.1 ^ 2) * cosMode m k.1 a.1 := by
  by_cases ha0 : a.1 = 0
  · have ha_lt : 0 + 1 < m := by omega
    simp only [ha0, zero_add, Nat.lt_irrefl, ha_lt, ↓reduceIte, sub_zero]
    have hdiff := sinMode_succ_sub (by omega : m ≠ 0) k.1 0
    rw [sinMode_zero, sub_zero] at hdiff
    rw [hdiff]
    ring
  · by_cases ha_last : a.1 + 1 = m
    · have ha_pos : 0 < a.1 := Nat.pos_of_ne_zero ha0
      have hnot : ¬(a.1 + 1 < m) := by omega
      simp only [hnot, ite_false, ha_pos, ite_true, zero_sub]
      have hdiff := sinMode_succ_sub (by omega : m ≠ 0) k.1 a.1
      have hm_eq : a.1 + 1 = m := ha_last
      rw [hm_eq, sinMode_self (by omega : m ≠ 0), zero_sub] at hdiff
      have hsin : sinMode m k.1 a.1 = -sinHalfFreq m k.1 * cosMode m k.1 a.1 := by linarith
      rw [hsin]
      ring
    · have ha_pos : 0 < a.1 := Nat.pos_of_ne_zero ha0
      have ha_lt : a.1 + 1 < m := by omega
      simp only [ha_lt, ha_pos, ite_true]
      have hdiff := sinMode_succ_sub (by omega : m ≠ 0) k.1 a.1
      calc -sinHalfFreq m k.1 * sinMode m k.1 (a.1 + 1) -
            (-sinHalfFreq m k.1 * sinMode m k.1 a.1)
          = -sinHalfFreq m k.1 * (sinMode m k.1 (a.1 + 1) - sinMode m k.1 a.1) := by ring
        _ = -sinHalfFreq m k.1 * (sinHalfFreq m k.1 * cosMode m k.1 a.1) := by rw [hdiff]
        _ = -(sinHalfFreq m k.1 ^ 2) * cosMode m k.1 a.1 := by ring

lemma poissonPotentialUx_diffXNeg_eq {N : ℕ} [NeZero N] (hN : 3 ≤ N) (q : Ph N)
    (a b : Fin (N - 1)) :
    diffXNeg N (poissonPotentialVel q).x.val (⟨a.1 + 1, by omega⟩, ⟨b.1 + 1, by omega⟩) =
      ∑ k : Fin (N - 1), ∑ l : Fin (N - 1),
        -(sinHalfFreq (N - 1) k.1 ^ 2) * spectralPsiHat q k l *
          cosMode (N - 1) k.1 a.1 * cosMode (N - 1) l.1 b.1 := by
  have hh : gridStep N ≠ 0 := gridStep_ne_zero N
  rw [diffXNeg_apply]
  have hpos : 0 < (⟨a.1 + 1, by omega⟩ : Fin (N + 1)).1 := by dsimp only; omega
  rw [dite_eq_left hpos]
  simp only [poissonPotentialVel, DiscreteL2Space.mk_apply, poissonPotentialUxVal,
    Nat.add_sub_cancel]
  have hhi_eq : (if 1 ≤ a.1 + 1 ∧ a.1 + 1 ≤ N - 2 ∧ 1 ≤ b.1 + 1 ∧ b.1 + 1 ≤ N - 1 then
      gridStep N * ∑ k : Fin (N - 1), ∑ l : Fin (N - 1),
        spectralPsiHat q k l * (-sinHalfFreq (N - 1) k.1 * sinMode (N - 1) k.1 (a.1 + 1)) *
          cosMode (N - 1) l.1 b.1 else 0) =
      gridStep N * ∑ k : Fin (N - 1), ∑ l : Fin (N - 1),
        spectralPsiHat q k l *
          (if a.1 + 1 < N - 1 then -sinHalfFreq (N - 1) k.1 * sinMode (N - 1) k.1 (a.1 + 1)
           else 0) * cosMode (N - 1) l.1 b.1 := by
    by_cases ha : a.1 + 1 < N - 1
    · have hc : 1 ≤ a.1 + 1 ∧ a.1 + 1 ≤ N - 2 ∧ 1 ≤ b.1 + 1 ∧ b.1 + 1 ≤ N - 1 := by
        have := b.2; omega
      simp only [hc, ha, and_self, ↓reduceIte]
    · have hc : ¬(1 ≤ a.1 + 1 ∧ a.1 + 1 ≤ N - 2 ∧ 1 ≤ b.1 + 1 ∧ b.1 + 1 ≤ N - 1) := by omega
      simp only [hc, ha, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero]
  have hlo_eq : (if 1 ≤ a.1 ∧ a.1 ≤ N - 2 ∧ 1 ≤ b.1 + 1 ∧ b.1 + 1 ≤ N - 1 then
      gridStep N * ∑ k : Fin (N - 1), ∑ l : Fin (N - 1),
        spectralPsiHat q k l * (-sinHalfFreq (N - 1) k.1 * sinMode (N - 1) k.1 a.1) *
          cosMode (N - 1) l.1 b.1 else 0) =
      gridStep N * ∑ k : Fin (N - 1), ∑ l : Fin (N - 1),
        spectralPsiHat q k l *
          (if 0 < a.1 then -sinHalfFreq (N - 1) k.1 * sinMode (N - 1) k.1 a.1 else 0) *
          cosMode (N - 1) l.1 b.1 := by
    by_cases ha : 0 < a.1
    · have hc : 1 ≤ a.1 ∧ a.1 ≤ N - 2 ∧ 1 ≤ b.1 + 1 ∧ b.1 + 1 ≤ N - 1 := by
        have := a.2; have := b.2; omega
      simp only [hc, ha, and_self, ↓reduceIte]
    · have hc : ¬(1 ≤ a.1 ∧ a.1 ≤ N - 2 ∧ 1 ≤ b.1 + 1 ∧ b.1 + 1 ≤ N - 1) := by omega
      simp only [hc, ha, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero]
  rw [hhi_eq, hlo_eq, ← mul_sub, mul_div_cancel_left₀ _ hh, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hdiff := neumannDiff_cosMode (by omega : 2 ≤ N - 1) k a
  calc spectralPsiHat q k l *
        (if a.1 + 1 < N - 1 then -sinHalfFreq (N - 1) k.1 * sinMode (N - 1) k.1 (a.1 + 1) else 0) *
        cosMode (N - 1) l.1 b.1 -
      spectralPsiHat q k l *
        (if 0 < a.1 then -sinHalfFreq (N - 1) k.1 * sinMode (N - 1) k.1 a.1 else 0) *
        cosMode (N - 1) l.1 b.1
      = spectralPsiHat q k l *
          ((if a.1 + 1 < N - 1 then -sinHalfFreq (N - 1) k.1 * sinMode (N - 1) k.1 (a.1 + 1)
            else 0) -
           (if 0 < a.1 then -sinHalfFreq (N - 1) k.1 * sinMode (N - 1) k.1 a.1 else 0)) *
          cosMode (N - 1) l.1 b.1 := by ring
    _ = -(sinHalfFreq (N - 1) k.1 ^ 2) * spectralPsiHat q k l *
          cosMode (N - 1) k.1 a.1 * cosMode (N - 1) l.1 b.1 := by rw [hdiff]; ring

lemma poissonPotentialUy_diffYNeg_eq {N : ℕ} [NeZero N] (hN : 3 ≤ N) (q : Ph N)
    (a b : Fin (N - 1)) :
    diffYNeg N (poissonPotentialVel q).y.val (⟨a.1 + 1, by omega⟩, ⟨b.1 + 1, by omega⟩) =
      ∑ k : Fin (N - 1), ∑ l : Fin (N - 1),
        -(sinHalfFreq (N - 1) l.1 ^ 2) * spectralPsiHat q k l *
          cosMode (N - 1) k.1 a.1 * cosMode (N - 1) l.1 b.1 := by
  have hh : gridStep N ≠ 0 := gridStep_ne_zero N
  rw [diffYNeg_apply]
  have hpos : 0 < (⟨b.1 + 1, by omega⟩ : Fin (N + 1)).1 := by dsimp only; omega
  rw [dite_eq_left hpos]
  simp only [poissonPotentialVel, DiscreteL2Space.mk_apply, poissonPotentialUyVal,
    Nat.add_sub_cancel]
  have hhi_eq : (if 1 ≤ a.1 + 1 ∧ a.1 + 1 ≤ N - 1 ∧ 1 ≤ b.1 + 1 ∧ b.1 + 1 ≤ N - 2 then
      gridStep N * ∑ k : Fin (N - 1), ∑ l : Fin (N - 1),
        spectralPsiHat q k l * cosMode (N - 1) k.1 a.1 *
          (-sinHalfFreq (N - 1) l.1 * sinMode (N - 1) l.1 (b.1 + 1)) else 0) =
      gridStep N * ∑ k : Fin (N - 1), ∑ l : Fin (N - 1),
        spectralPsiHat q k l * cosMode (N - 1) k.1 a.1 *
          (if b.1 + 1 < N - 1 then -sinHalfFreq (N - 1) l.1 * sinMode (N - 1) l.1 (b.1 + 1)
           else 0) := by
    by_cases hb : b.1 + 1 < N - 1
    · have hc : 1 ≤ a.1 + 1 ∧ a.1 + 1 ≤ N - 1 ∧ 1 ≤ b.1 + 1 ∧ b.1 + 1 ≤ N - 2 := by
        have := a.2; omega
      simp only [hc, hb, and_self, ↓reduceIte]
    · have hc : ¬(1 ≤ a.1 + 1 ∧ a.1 + 1 ≤ N - 1 ∧ 1 ≤ b.1 + 1 ∧ b.1 + 1 ≤ N - 2) := by omega
      simp only [hc, hb, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  have hlo_eq : (if 1 ≤ a.1 + 1 ∧ a.1 + 1 ≤ N - 1 ∧ 1 ≤ b.1 ∧ b.1 ≤ N - 2 then
      gridStep N * ∑ k : Fin (N - 1), ∑ l : Fin (N - 1),
        spectralPsiHat q k l * cosMode (N - 1) k.1 a.1 *
          (-sinHalfFreq (N - 1) l.1 * sinMode (N - 1) l.1 b.1) else 0) =
      gridStep N * ∑ k : Fin (N - 1), ∑ l : Fin (N - 1),
        spectralPsiHat q k l * cosMode (N - 1) k.1 a.1 *
          (if 0 < b.1 then -sinHalfFreq (N - 1) l.1 * sinMode (N - 1) l.1 b.1 else 0) := by
    by_cases hb : 0 < b.1
    · have hc : 1 ≤ a.1 + 1 ∧ a.1 + 1 ≤ N - 1 ∧ 1 ≤ b.1 ∧ b.1 ≤ N - 2 := by
        have := a.2; have := b.2; omega
      simp only [hc, hb, and_self, ↓reduceIte]
    · have hc : ¬(1 ≤ a.1 + 1 ∧ a.1 + 1 ≤ N - 1 ∧ 1 ≤ b.1 ∧ b.1 ≤ N - 2) := by omega
      simp only [hc, hb, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  rw [hhi_eq, hlo_eq, ← mul_sub, mul_div_cancel_left₀ _ hh, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hdiff := neumannDiff_cosMode (by omega : 2 ≤ N - 1) l b
  calc spectralPsiHat q k l * cosMode (N - 1) k.1 a.1 *
        (if b.1 + 1 < N - 1 then -sinHalfFreq (N - 1) l.1 * sinMode (N - 1) l.1 (b.1 + 1) else 0) -
      spectralPsiHat q k l * cosMode (N - 1) k.1 a.1 *
        (if 0 < b.1 then -sinHalfFreq (N - 1) l.1 * sinMode (N - 1) l.1 b.1 else 0)
      = spectralPsiHat q k l * cosMode (N - 1) k.1 a.1 *
          ((if b.1 + 1 < N - 1 then -sinHalfFreq (N - 1) l.1 * sinMode (N - 1) l.1 (b.1 + 1)
            else 0) -
           (if 0 < b.1 then -sinHalfFreq (N - 1) l.1 * sinMode (N - 1) l.1 b.1 else 0)) := by ring
    _ = -(sinHalfFreq (N - 1) l.1 ^ 2) * spectralPsiHat q k l *
          cosMode (N - 1) k.1 a.1 * cosMode (N - 1) l.1 b.1 := by rw [hdiff]; ring

lemma poissonPotentialUxVal_eq_zero_of {N : ℕ} [NeZero N] (hN : 3 ≤ N) (q : Ph N)
    (pt : GridPoint N) (h : pt.1.1 = 0 ∨ N - 1 ≤ pt.1.1 ∨ pt.2.1 = 0 ∨ pt.2.1 = N) :
    poissonPotentialUxVal q pt = 0 := by
  simp only [poissonPotentialUxVal]
  split_ifs with hc
  · exfalso; omega
  · rfl

lemma poissonPotentialUyVal_eq_zero_of {N : ℕ} [NeZero N] (hN : 3 ≤ N) (q : Ph N)
    (pt : GridPoint N) (h : pt.1.1 = 0 ∨ pt.1.1 = N ∨ pt.2.1 = 0 ∨ N - 1 ≤ pt.2.1) :
    poissonPotentialUyVal q pt = 0 := by
  simp only [poissonPotentialUyVal]
  split_ifs with hc
  · exfalso; omega
  · rfl

theorem divH_poissonPotentialVel {N : ℕ} [NeZero N] (hN : 3 ≤ N) (q : Ph N)
    (hq_bd : ∀ pt : GridPoint N, isBoundaryPoint pt → q.val pt = 0) :
    divH N (poissonPotentialVel q) = q.val := by
  ext ⟨i, j⟩
  by_cases hbd : isBoundaryPoint (i, j)
  · rw [hq_bd (i, j) hbd]
    rw [isBoundaryPoint_iff] at hbd
    dsimp only at hbd
    rw [divH_apply, DiscreteL2Space.add_apply, diffXNeg_apply, diffYNeg_apply]
    dsimp only [poissonPotentialVel, DiscreteL2Space.mk_apply]
    have hux_zero : ∀ i' j' : Fin (N + 1),
        (i'.1 = 0 ∨ N - 1 ≤ i'.1 ∨ j'.1 = 0 ∨ j'.1 = N) →
          poissonPotentialUxVal q (i', j') = 0 :=
      fun i' j' h ↦ poissonPotentialUxVal_eq_zero_of hN q (i', j') h
    have huy_zero : ∀ i' j' : Fin (N + 1),
        (i'.1 = 0 ∨ i'.1 = N ∨ j'.1 = 0 ∨ N - 1 ≤ j'.1) →
          poissonPotentialUyVal q (i', j') = 0 :=
      fun i' j' h ↦ poissonPotentialUyVal_eq_zero_of hN q (i', j') h
    rcases hbd with hi0 | hiN | hj0 | hjN
    · have hdx : (if h : 0 < i.1 then
          (poissonPotentialUxVal q (i, j) -
            poissonPotentialUxVal q (⟨i.1 - 1, by omega⟩, j)) / gridStep N
          else 0) = 0 := by rw [dite_eq_right (by omega)]
      have hdy : (if h : 0 < j.1 then
          (poissonPotentialUyVal q (i, j) -
            poissonPotentialUyVal q (i, ⟨j.1 - 1, by omega⟩)) / gridStep N
          else 0) = 0 := by
        split_ifs with hy
        · rw [huy_zero i j (Or.inl hi0), huy_zero i ⟨j.1 - 1, by omega⟩ (Or.inl hi0),
            sub_self, zero_div]
        · rfl
      rw [hdx, hdy, zero_add]
    · have hdx : (if h : 0 < i.1 then
          (poissonPotentialUxVal q (i, j) -
            poissonPotentialUxVal q (⟨i.1 - 1, by omega⟩, j)) / gridStep N
          else 0) = 0 := by
        split_ifs with hx
        · rw [hux_zero i j (Or.inr (Or.inl (by omega))),
            hux_zero ⟨i.1 - 1, by omega⟩ j (Or.inr (Or.inl (by dsimp only; omega))),
            sub_self, zero_div]
        · rfl
      have hdy : (if h : 0 < j.1 then
          (poissonPotentialUyVal q (i, j) -
            poissonPotentialUyVal q (i, ⟨j.1 - 1, by omega⟩)) / gridStep N
          else 0) = 0 := by
        split_ifs with hy
        · rw [huy_zero i j (Or.inr (Or.inl hiN)),
            huy_zero i ⟨j.1 - 1, by omega⟩ (Or.inr (Or.inl hiN)), sub_self, zero_div]
        · rfl
      rw [hdx, hdy, zero_add]
    · have hdx : (if h : 0 < i.1 then
          (poissonPotentialUxVal q (i, j) -
            poissonPotentialUxVal q (⟨i.1 - 1, by omega⟩, j)) / gridStep N
          else 0) = 0 := by
        split_ifs with hx
        · rw [hux_zero i j (Or.inr (Or.inr (Or.inl hj0))),
            hux_zero ⟨i.1 - 1, by omega⟩ j (Or.inr (Or.inr (Or.inl hj0))), sub_self, zero_div]
        · rfl
      have hdy : (if h : 0 < j.1 then
          (poissonPotentialUyVal q (i, j) -
            poissonPotentialUyVal q (i, ⟨j.1 - 1, by omega⟩)) / gridStep N
          else 0) = 0 := by rw [dite_eq_right (by omega)]
      rw [hdx, hdy, zero_add]
    · have hdx : (if h : 0 < i.1 then
          (poissonPotentialUxVal q (i, j) -
            poissonPotentialUxVal q (⟨i.1 - 1, by omega⟩, j)) / gridStep N
          else 0) = 0 := by
        split_ifs with hx
        · rw [hux_zero i j (Or.inr (Or.inr (Or.inr hjN))),
            hux_zero ⟨i.1 - 1, by omega⟩ j (Or.inr (Or.inr (Or.inr hjN))), sub_self, zero_div]
        · rfl
      have hdy : (if h : 0 < j.1 then
          (poissonPotentialUyVal q (i, j) -
            poissonPotentialUyVal q (i, ⟨j.1 - 1, by omega⟩)) / gridStep N
          else 0) = 0 := by
        split_ifs with hy
        · rw [huy_zero i j (Or.inr (Or.inr (Or.inr (by omega)))),
            huy_zero i ⟨j.1 - 1, by omega⟩ (Or.inr (Or.inr (Or.inr (by dsimp only; omega)))),
            sub_self, zero_div]
        · rfl
      rw [hdx, hdy, zero_add]
  · rw [isBoundaryPoint_iff] at hbd
    push Not at hbd
    have hi_lt : i.1 < N := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hbd.2.1
    have hj_lt : j.1 < N := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hbd.2.2.2
    have hi1 : 1 ≤ i.1 := Nat.pos_of_ne_zero hbd.1
    have hj1 : 1 ≤ j.1 := Nat.pos_of_ne_zero hbd.2.2.1
    have hi_eq : i = ⟨(i.1 - 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
    have hj_eq : j = ⟨(j.1 - 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [hi_eq, hj_eq, divH_apply, DiscreteL2Space.add_apply]
    let a : Fin (N - 1) := ⟨i.1 - 1, by omega⟩
    let b : Fin (N - 1) := ⟨j.1 - 1, by omega⟩
    rw [poissonPotentialUx_diffXNeg_eq hN q a b, poissonPotentialUy_diffYNeg_eq hN q a b,
      ← Finset.sum_add_distrib]
    have hcongr : ∑ k : Fin (N - 1), (∑ l : Fin (N - 1),
          -(sinHalfFreq (N - 1) k.1 ^ 2) * spectralPsiHat q k l *
            cosMode (N - 1) k.1 a.1 * cosMode (N - 1) l.1 b.1 +
          ∑ l : Fin (N - 1), -(sinHalfFreq (N - 1) l.1 ^ 2) * spectralPsiHat q k l *
            cosMode (N - 1) k.1 a.1 * cosMode (N - 1) l.1 b.1) =
        ∑ k : Fin (N - 1), ∑ l : Fin (N - 1),
          dctCoeff2D (N - 1) (interiorRestriction q) k l *
            cosMode (N - 1) k.1 a.1 * cosMode (N - 1) l.1 b.1 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hmul := spectralPsiHat_mul_denom q hq_bd k l
      calc -(sinHalfFreq (N - 1) k.1 ^ 2) * spectralPsiHat q k l *
            cosMode (N - 1) k.1 a.1 * cosMode (N - 1) l.1 b.1 +
          -(sinHalfFreq (N - 1) l.1 ^ 2) * spectralPsiHat q k l *
            cosMode (N - 1) k.1 a.1 * cosMode (N - 1) l.1 b.1
          = (-(sinHalfFreq (N - 1) k.1 ^ 2 + sinHalfFreq (N - 1) l.1 ^ 2) *
              spectralPsiHat q k l) * cosMode (N - 1) k.1 a.1 * cosMode (N - 1) l.1 b.1 := by ring
        _ = dctCoeff2D (N - 1) (interiorRestriction q) k l *
              cosMode (N - 1) k.1 a.1 * cosMode (N - 1) l.1 b.1 := by rw [hmul]
    rw [hcongr, dct_reconstruct_2d (by omega : 0 < N - 1) (interiorRestriction q) a b]
    rfl

private lemma spectralPsiHat_k_sq_le {N : ℕ} [NeZero N] (q : Ph N)
    (hq_bd : ∀ pt : GridPoint N, isBoundaryPoint pt → q.val pt = 0) (k l : Fin (N - 1)) :
    (sinHalfFreq (N - 1) k.1 ^ 2 * spectralPsiHat q k l) ^ 2 ≤
      dctCoeff2D (N - 1) (interiorRestriction q) k l ^ 2 := by
  by_cases hkl : k.1 = 0 ∧ l.1 = 0
  · have h0 : sinHalfFreq (N - 1) k.1 ^ 2 * spectralPsiHat q k l = 0 := by
      simp [hkl.1, hkl.2, spectralPsiHat, sinHalfFreq_zero]
    rw [h0, zero_pow two_ne_zero]
    positivity
  · have hmul := spectralPsiHat_mul_denom q hq_bd k l
    have hle : sinHalfFreq (N - 1) k.1 ^ 2 ≤
        sinHalfFreq (N - 1) k.1 ^ 2 + sinHalfFreq (N - 1) l.1 ^ 2 := by
      linarith [sq_nonneg (sinHalfFreq (N - 1) l.1)]
    have hsq1 : (sinHalfFreq (N - 1) k.1 ^ 2 * spectralPsiHat q k l) ^ 2 ≤
        ((sinHalfFreq (N - 1) k.1 ^ 2 + sinHalfFreq (N - 1) l.1 ^ 2) *
          spectralPsiHat q k l) ^ 2 := by
      rw [mul_pow, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact pow_le_pow_left₀ (sq_nonneg _) hle 2
    have heq : (-(sinHalfFreq (N - 1) k.1 ^ 2 + sinHalfFreq (N - 1) l.1 ^ 2) *
        spectralPsiHat q k l) ^ 2 =
        ((sinHalfFreq (N - 1) k.1 ^ 2 + sinHalfFreq (N - 1) l.1 ^ 2) *
          spectralPsiHat q k l) ^ 2 := by ring
    rw [← hmul, heq]
    exact hsq1

theorem norm_diffXPos_poissonPotentialUx_sq_le {N : ℕ} [NeZero N] (hN : 3 ≤ N) (q : Ph N)
    (hq_bd : ∀ pt : GridPoint N, isBoundaryPoint pt → q.val pt = 0) :
    ‖diffXPos N (poissonPotentialVel q).x.val‖ ^ 2 ≤ ‖q‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, DiscreteL2Space.inner_eq_sum, Fintype.sum_prod_type]
  let c : Fin (N - 1) → Fin (N - 1) → ℝ := fun k l ↦
    -(sinHalfFreq (N - 1) k.1 ^ 2) * spectralPsiHat q k l
  have hpt : ∀ (i j : Fin (N + 1)),
      diffXPos N (poissonPotentialVel q).x.val (i, j) *
        diffXPos N (poissonPotentialVel q).x.val (i, j) =
      if h : i.1 ≤ N - 2 ∧ 1 ≤ j.1 ∧ j.1 ≤ N - 1 then
        (∑ k : Fin (N - 1), ∑ l : Fin (N - 1),
          c k l * cosMode (N - 1) k.1 i.1 * cosMode (N - 1) l.1 (j.1 - 1)) ^ 2
      else 0 := by
    intro i j
    by_cases h1 : i.1 ≤ N - 2 ∧ 1 ≤ j.1 ∧ j.1 ≤ N - 1
    · rw [dite_eq_left h1]
      have hsucc : i.1 + 1 ≤ N - 1 := by omega
      have hstep : diffXPos N (poissonPotentialVel q).x.val (i, j) =
          diffXNeg N (poissonPotentialVel q).x.val (⟨i.1 + 1, by omega⟩, j) := by
        rw [diffXPos_apply, diffXNeg_apply, dite_eq_left (by omega : i.1 < N),
          dite_eq_left (by dsimp only; omega : 0 < (⟨i.1 + 1, by omega⟩ : Fin (N + 1)).1)]
        simp only [Nat.add_sub_cancel]
      have hval := poissonPotentialUx_diffXNeg_eq hN q ⟨i.1, by omega⟩ ⟨j.1 - 1, by omega⟩
      have hjeq : (⟨(⟨j.1 - 1, by omega⟩ : Fin (N - 1)).1 + 1, by omega⟩ : Fin (N + 1)) = j :=
        Fin.ext (by dsimp only; omega)
      rw [hjeq] at hval
      rw [hstep, hval]
      dsimp only [c]
      rw [sq]
    · rw [dite_eq_right h1]
      have hzero : diffXPos N (poissonPotentialVel q).x.val (i, j) = 0 := by
        rw [diffXPos_apply]
        split_ifs with hilt
        · dsimp only [poissonPotentialVel, DiscreteL2Space.mk_apply]
          have hi_lt : i.1 < N := hilt
          have hj_lt : j.1 ≤ N := Nat.lt_succ_iff.mp j.isLt
          have hhi : poissonPotentialUxVal q (⟨i.1 + 1, by omega⟩, j) = 0 := by
            apply poissonPotentialUxVal_eq_zero_of hN q
            dsimp only
            omega
          have hlo : poissonPotentialUxVal q (i, j) = 0 := by
            apply poissonPotentialUxVal_eq_zero_of hN q
            dsimp only
            omega
          rw [hhi, hlo, sub_self, zero_div]
        · rfl
      rw [hzero, mul_zero]
  simp_rw [hpt]
  have hsum_eq : (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
      if h : i.1 ≤ N - 2 ∧ 1 ≤ j.1 ∧ j.1 ≤ N - 1 then
        (∑ k : Fin (N - 1), ∑ l : Fin (N - 1),
          c k l * cosMode (N - 1) k.1 i.1 * cosMode (N - 1) l.1 (j.1 - 1)) ^ 2
      else 0) =
      ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
        (∑ k : Fin (N - 1), ∑ l : Fin (N - 1),
          c k l * cosMode (N - 1) k.1 a.1 * cosMode (N - 1) l.1 b.1) ^ 2 := by
    have hrow : ∀ i : Fin (N + 1),
        (∑ j : Fin (N + 1),
          if h : i.1 ≤ N - 2 ∧ 1 ≤ j.1 ∧ j.1 ≤ N - 1 then
            (∑ k : Fin (N - 1), ∑ l : Fin (N - 1),
              c k l * cosMode (N - 1) k.1 i.1 * cosMode (N - 1) l.1 (j.1 - 1)) ^ 2
          else 0) =
        if hi : i.1 ≤ N - 2 then
          ∑ b : Fin (N - 1),
            (∑ k : Fin (N - 1), ∑ l : Fin (N - 1),
              c k l * cosMode (N - 1) k.1 i.1 * cosMode (N - 1) l.1 b.1) ^ 2
        else 0 := by
      intro i
      by_cases hi : i.1 ≤ N - 2
      · rw [dite_eq_left hi]
        have hsub : (∑ j : Fin (N + 1),
            if h : i.1 ≤ N - 2 ∧ 1 ≤ j.1 ∧ j.1 ≤ N - 1 then
              (∑ k : Fin (N - 1), ∑ l : Fin (N - 1),
                c k l * cosMode (N - 1) k.1 i.1 * cosMode (N - 1) l.1 (j.1 - 1)) ^ 2
            else 0) =
            ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 1) Finset.univ,
              (∑ k : Fin (N - 1), ∑ l : Fin (N - 1),
                c k l * cosMode (N - 1) k.1 i.1 * cosMode (N - 1) l.1 (j.1 - 1)) ^ 2 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : 1 ≤ j.1 ∧ j.1 ≤ N - 1
          · simp [hi, hj]
          · simp [hi, hj]
        rw [hsub]
        refine Finset.sum_bij (fun (j : Fin (N + 1)) hj ↦
            (⟨j.1 - 1, by have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (N - 1)))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun j₁ hj₁ j₂ hj₂ h ↦ by
            have h1 := (Finset.mem_filter.mp hj₁).2
            have h2 := (Finset.mem_filter.mp hj₂).2
            have := Fin.mk.inj h
            exact Fin.ext (by omega))
          (fun b _ ↦ ⟨⟨b.1 + 1, by have hb := b.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have hb := b.2; dsimp only; omega⟩,
            Fin.ext (by dsimp only; omega)⟩)
          (fun _ _ ↦ rfl)
      · rw [dite_eq_right hi]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [hi]
    simp_rw [hrow]
    have hfilt : (∑ i : Fin (N + 1),
        if hi : i.1 ≤ N - 2 then
          ∑ b : Fin (N - 1),
            (∑ k : Fin (N - 1), ∑ l : Fin (N - 1),
              c k l * cosMode (N - 1) k.1 i.1 * cosMode (N - 1) l.1 b.1) ^ 2
        else 0) =
        ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ i.1 ≤ N - 2) Finset.univ,
          ∑ b : Fin (N - 1),
            (∑ k : Fin (N - 1), ∑ l : Fin (N - 1),
              c k l * cosMode (N - 1) k.1 i.1 * cosMode (N - 1) l.1 b.1) ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> rfl
    rw [hfilt]
    refine Finset.sum_bij (fun (i : Fin (N + 1)) hi ↦
        (⟨i.1, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin (N - 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun a _ ↦ ⟨⟨a.1, by have ha := a.2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have ha := a.2; dsimp only; omega⟩,
        Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_eq]
  have hparseval_c : ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
      (∑ k : Fin (N - 1), ∑ l : Fin (N - 1),
        c k l * cosMode (N - 1) k.1 a.1 * cosMode (N - 1) l.1 b.1) ^ 2 =
      ∑ k : Fin (N - 1), ∑ l : Fin (N - 1),
        c k l ^ 2 / (dctWeight (N - 1) k * dctWeight (N - 1) l) := by
    have hm : 0 < N - 1 := by omega
    have h1 : ∀ a : Fin (N - 1),
        (∑ b : Fin (N - 1),
          (∑ k : Fin (N - 1), ∑ l : Fin (N - 1),
            c k l * cosMode (N - 1) k.1 a.1 * cosMode (N - 1) l.1 b.1) ^ 2) =
        ∑ l : Fin (N - 1),
          (∑ k : Fin (N - 1), c k l * cosMode (N - 1) k.1 a.1) ^ 2 / dctWeight (N - 1) l := by
      intro a
      have hc1 : ∀ b : Fin (N - 1),
          ∑ k : Fin (N - 1), ∑ l : Fin (N - 1),
            c k l * cosMode (N - 1) k.1 a.1 * cosMode (N - 1) l.1 b.1 =
          ∑ l : Fin (N - 1),
            (∑ k : Fin (N - 1), c k l * cosMode (N - 1) k.1 a.1) * cosMode (N - 1) l.1 b.1 := by
        intro b
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_mul]
      simp_rw [hc1]
      exact sum_cosMode_expansion_sq hm _
    simp_rw [h1]
    rw [Finset.sum_comm]
    calc ∑ l : Fin (N - 1), ∑ a : Fin (N - 1),
          (∑ k : Fin (N - 1), c k l * cosMode (N - 1) k.1 a.1) ^ 2 / dctWeight (N - 1) l
        = ∑ l : Fin (N - 1),
            (∑ a : Fin (N - 1), (∑ k : Fin (N - 1), c k l * cosMode (N - 1) k.1 a.1) ^ 2) /
              dctWeight (N - 1) l := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_div]
      _ = ∑ l : Fin (N - 1),
            (∑ k : Fin (N - 1), c k l ^ 2 / dctWeight (N - 1) k) / dctWeight (N - 1) l := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [sum_cosMode_expansion_sq hm]
      _ = ∑ k : Fin (N - 1), ∑ l : Fin (N - 1),
            c k l ^ 2 / (dctWeight (N - 1) k * dctWeight (N - 1) l) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [div_div]
  rw [hparseval_c, norm_Ph_sq_eq_interior_sum q hq_bd, dct_parseval_2d (by omega : 0 < N - 1)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
  have hw_pos : 0 < dctWeight (N - 1) k * dctWeight (N - 1) l :=
    mul_pos (dctWeight_pos (by omega) k) (dctWeight_pos (by omega) l)
  refine div_le_div_of_nonneg_right ?_ hw_pos.le
  have hle := spectralPsiHat_k_sq_le q hq_bd k l
  dsimp only [c]
  rw [neg_mul, neg_sq]
  exact hle

private def swapPhPot {N : ℕ} [NeZero N] (q : Ph N) : Ph N where
  val := ⟨fun pt ↦ q.val (pt.2, pt.1)⟩
  mem := by
    rw [mem_PhSubmodule_iff]
    refine ⟨fun pt hpt ↦ q.mem.1 (pt.2, pt.1) ?_, ?_⟩
    · simp only [isPressureBoundaryPoint_iff] at hpt ⊢
      tauto
    · have h0 := q.mem.2
      rw [DiscreteL2Space.inner_eq_sum, Fintype.sum_prod_type] at h0
      rw [DiscreteL2Space.inner_eq_sum, Fintype.sum_prod_type_right]
      convert h0 using 3
      simp [oneDh_apply]

private lemma norm_swapPhPot_sq {N : ℕ} [NeZero N] (q : Ph N) :
    ‖swapPhPot q‖ ^ 2 = ‖q‖ ^ 2 := by
  rw [Ph.norm_eq, Ph.norm_eq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    DiscreteL2Space.inner_eq_sum, DiscreteL2Space.inner_eq_sum]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ rfl

private lemma swapPhPot_bd {N : ℕ} [NeZero N] (q : Ph N)
    (hq_bd : ∀ pt : GridPoint N, isBoundaryPoint pt → q.val pt = 0) :
    ∀ pt : GridPoint N, isBoundaryPoint pt → (swapPhPot q).val pt = 0 := by
  intro ⟨i, j⟩ hpt
  apply hq_bd (j, i)
  rw [isBoundaryPoint_iff] at hpt ⊢
  dsimp only at hpt ⊢
  tauto

private lemma spectralPsiHat_swapPhPot {N : ℕ} [NeZero N] (q : Ph N) (k l : Fin (N - 1)) :
    spectralPsiHat (swapPhPot q) l k = spectralPsiHat q k l := by
  have hint : interiorRestriction (swapPhPot q) =
      fun p : Fin (N - 1) × Fin (N - 1) ↦ interiorRestriction q (p.2, p.1) := by
    ext ⟨a, b⟩
    rfl
  simp only [spectralPsiHat, hint]
  by_cases hkl : k.1 = 0 ∧ l.1 = 0
  · have hlk : l.1 = 0 ∧ k.1 = 0 := ⟨hkl.2, hkl.1⟩
    simp [hkl]
  · have hlk : ¬(l.1 = 0 ∧ k.1 = 0) := fun h ↦ hkl ⟨h.2, h.1⟩
    simp only [hkl, hlk, ↓reduceIte]
    rw [dctCoeff2D_swap (N - 1) (interiorRestriction q) k l,
      add_comm (sinHalfFreq (N - 1) l.1 ^ 2)]

/-- Symmetry relating the vertical velocity component `poissonPotentialUyVal` to
`poissonPotentialUxVal` of the transposed pressure `swapPhPot q`. -/
private lemma poissonPotentialUyVal_eq_swap {N : ℕ} [NeZero N] (q : Ph N) (i j : Fin (N + 1)) :
    poissonPotentialUyVal q (i, j) = poissonPotentialUxVal (swapPhPot q) (j, i) := by
  simp only [poissonPotentialUyVal, poissonPotentialUxVal]
  have hcond : (1 ≤ i.1 ∧ i.1 ≤ N - 1 ∧ 1 ≤ j.1 ∧ j.1 ≤ N - 2) ↔
      (1 ≤ j.1 ∧ j.1 ≤ N - 2 ∧ 1 ≤ i.1 ∧ i.1 ≤ N - 1) := by tauto
  by_cases h1 : 1 ≤ i.1 ∧ i.1 ≤ N - 1 ∧ 1 ≤ j.1 ∧ j.1 ≤ N - 2
  · have h2 : 1 ≤ j.1 ∧ j.1 ≤ N - 2 ∧ 1 ≤ i.1 ∧ i.1 ≤ N - 1 := hcond.mp h1
    simp only [h1, and_self, ↓reduceIte]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [spectralPsiHat_swapPhPot q k l]
    ring
  · have h2 : ¬(1 ≤ j.1 ∧ j.1 ≤ N - 2 ∧ 1 ≤ i.1 ∧ i.1 ≤ N - 1) := fun h ↦ h1 (hcond.mpr h)
    simp only [h1, h2, ↓reduceIte]

theorem norm_diffYPos_poissonPotentialUy_sq_le {N : ℕ} [NeZero N] (hN : 3 ≤ N) (q : Ph N)
    (hq_bd : ∀ pt : GridPoint N, isBoundaryPoint pt → q.val pt = 0) :
    ‖diffYPos N (poissonPotentialVel q).y.val‖ ^ 2 ≤ ‖q‖ ^ 2 := by
  have heq : ‖diffYPos N (poissonPotentialVel q).y.val‖ ^ 2 =
      ‖diffXPos N (poissonPotentialVel (swapPhPot q)).x.val‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      DiscreteL2Space.inner_eq_sum, DiscreteL2Space.inner_eq_sum]
    congr 1
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [diffYPos_apply, diffXPos_apply, poissonPotentialVel, DiscreteL2Space.mk_apply,
      poissonPotentialUyVal_eq_swap]
  rw [heq, ← norm_swapPhPot_sq q]
  exact norm_diffXPos_poissonPotentialUx_sq_le hN (swapPhPot q) (swapPhPot_bd q hq_bd)

private lemma sum_fin_succ_eq_tail {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℝ)
    (hf0 : f ⟨0, hn⟩ = 0) :
    ∑ k : Fin n, f k = ∑ k : Fin (n - 1), f ⟨k.1 + 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Fin.sum_univ_succ]
  have h0 : f 0 = 0 := hf0
  rw [h0, zero_add]
  rfl

private lemma sum_fin_tail_le {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℝ) (hf : ∀ k, 0 ≤ f k) :
    ∑ k : Fin (n - 1), f ⟨k.1 + 1, by omega⟩ ≤ ∑ k : Fin n, f k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Fin.sum_univ_succ]
  exact le_add_of_nonneg_left (hf 0)

lemma poissonPotentialUx_diffYPos_eq {N : ℕ} [NeZero N] (hN : 4 ≤ N) (q : Ph N)
    (a b : Fin (N - 2)) :
    diffYPos N (poissonPotentialVel q).x.val (⟨a.1 + 1, by omega⟩, ⟨b.1 + 1, by omega⟩) =
      ∑ k : Fin (N - 2), ∑ l : Fin (N - 2),
        (sinHalfFreq (N - 1) (k.1 + 1) * sinHalfFreq (N - 1) (l.1 + 1) *
          spectralPsiHat q ⟨k.1 + 1, by omega⟩ ⟨l.1 + 1, by omega⟩) *
          sinMode (N - 1) (k.1 + 1) (a.1 + 1) *
          sinMode (N - 1) (l.1 + 1) (b.1 + 1) := by
  have hh : gridStep N ≠ 0 := gridStep_ne_zero N
  have ha2 := a.2
  have hb2 := b.2
  rw [diffYPos_apply,
    dite_eq_left (by dsimp only; omega : (⟨b.1 + 1, by omega⟩ : Fin (N + 1)).1 < N)]
  dsimp only [poissonPotentialVel, DiscreteL2Space.mk_apply, poissonPotentialUxVal]
  have hhi_cond : 1 ≤ a.1 + 1 ∧ a.1 + 1 ≤ N - 2 ∧ 1 ≤ b.1 + 1 + 1 ∧ b.1 + 1 + 1 ≤ N - 1 := by
    omega
  have hlo_cond : 1 ≤ a.1 + 1 ∧ a.1 + 1 ≤ N - 2 ∧ 1 ≤ b.1 + 1 ∧ b.1 + 1 ≤ N - 1 := by
    omega
  simp only [hhi_cond, hlo_cond, and_true, ↓reduceIte, Nat.add_sub_cancel]
  rw [← mul_sub, mul_div_cancel_left₀ _ hh, ← Finset.sum_sub_distrib]
  have hraw :
      ∑ k : Fin (N - 1),
        (∑ l : Fin (N - 1),
          spectralPsiHat q k l * (-sinHalfFreq (N - 1) k.1 * sinMode (N - 1) k.1 (a.1 + 1)) *
            cosMode (N - 1) l.1 (b.1 + 1) -
         ∑ l : Fin (N - 1),
          spectralPsiHat q k l * (-sinHalfFreq (N - 1) k.1 * sinMode (N - 1) k.1 (a.1 + 1)) *
            cosMode (N - 1) l.1 b.1) =
      ∑ k : Fin (N - 1), ∑ l : Fin (N - 1),
        (sinHalfFreq (N - 1) k.1 * sinHalfFreq (N - 1) l.1 * spectralPsiHat q k l) *
          sinMode (N - 1) k.1 (a.1 + 1) * sinMode (N - 1) l.1 (b.1 + 1) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hdiff := cosMode_succ_sub (by omega : N - 1 ≠ 0) l.1 b.1
    calc spectralPsiHat q k l *
          (-sinHalfFreq (N - 1) k.1 * sinMode (N - 1) k.1 (a.1 + 1)) *
          cosMode (N - 1) l.1 (b.1 + 1) -
        spectralPsiHat q k l *
          (-sinHalfFreq (N - 1) k.1 * sinMode (N - 1) k.1 (a.1 + 1)) *
          cosMode (N - 1) l.1 b.1
        = spectralPsiHat q k l * (-sinHalfFreq (N - 1) k.1 * sinMode (N - 1) k.1 (a.1 + 1)) *
            (cosMode (N - 1) l.1 (b.1 + 1) - cosMode (N - 1) l.1 b.1) := by ring
      _ = (sinHalfFreq (N - 1) k.1 * sinHalfFreq (N - 1) l.1 * spectralPsiHat q k l) *
            sinMode (N - 1) k.1 (a.1 + 1) * sinMode (N - 1) l.1 (b.1 + 1) := by
          rw [hdiff]; ring
  rw [hraw]
  rw [sum_fin_succ_eq_tail (by omega : 1 ≤ N - 1) _ (by simp)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact sum_fin_succ_eq_tail (by omega : 1 ≤ N - 1) _ (by simp)

theorem interior_diffYPos_poissonPotentialUx_sq_le {N : ℕ} [NeZero N] (hN : 4 ≤ N) (q : Ph N)
    (hq_bd : ∀ pt : GridPoint N, isBoundaryPoint pt → q.val pt = 0) :
    (gridStep N) ^ 2 * ∑ i : Fin (N + 1),
      ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
        diffYPos N (poissonPotentialVel q).x.val (i, j) ^ 2 ≤ (1 / 4 : ℝ) * ‖q‖ ^ 2 := by
  let d : Fin (N - 2) → Fin (N - 2) → ℝ := fun k l ↦
    sinHalfFreq (N - 1) (k.1 + 1) * sinHalfFreq (N - 1) (l.1 + 1) *
      spectralPsiHat q ⟨k.1 + 1, by omega⟩ ⟨l.1 + 1, by omega⟩
  have hrow : ∀ i : Fin (N + 1),
      (∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
        diffYPos N (poissonPotentialVel q).x.val (i, j) ^ 2) =
      if hi : 1 ≤ i.1 ∧ i.1 ≤ N - 2 then
        ∑ b : Fin (N - 2),
          (∑ k : Fin (N - 2), ∑ l : Fin (N - 2),
            d k l * sinMode (N - 1) (k.1 + 1) ((i.1 - 1) + 1) *
              sinMode (N - 1) (l.1 + 1) (b.1 + 1)) ^ 2
      else 0 := by
    intro i
    by_cases hi : 1 ≤ i.1 ∧ i.1 ≤ N - 2
    · rw [dite_eq_left hi]
      refine Finset.sum_bij (fun (j : Fin (N + 1)) hj ↦
          (⟨j.1 - 1, by have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (N - 2)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          have h1 := (Finset.mem_filter.mp hj₁).2
          have h2 := (Finset.mem_filter.mp hj₂).2
          have := Fin.mk.inj h
          exact Fin.ext (by omega))
        (fun b _ ↦ ⟨⟨b.1 + 1, by have hb := b.2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have hb := b.2; dsimp only; omega⟩,
          Fin.ext (by dsimp only; omega)⟩)
        (fun j hj ↦ ?_)
      have hj' := (Finset.mem_filter.mp hj).2
      have hieq : i = ⟨(i.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hjeq : j = ⟨(j.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      conv_lhs => rw [hieq, hjeq]
      rw [poissonPotentialUx_diffYPos_eq hN q ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩]
    · rw [dite_eq_right hi]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj' := (Finset.mem_filter.mp hj).2
      have hlo : (poissonPotentialVel q).x.val (i, j) = 0 := by
        dsimp only [poissonPotentialVel, DiscreteL2Space.mk_apply]
        apply poissonPotentialUxVal_eq_zero_of (by omega : 3 ≤ N) q
        dsimp only
        have hi_lt := i.isLt
        omega
      rw [diffYPos_apply]
      split_ifs with hj_lt
      · have hzero : (poissonPotentialVel q).x.val (i, ⟨j.1 + 1, by dsimp only at hj_lt; omega⟩) =
            0 := by
          dsimp only [poissonPotentialVel, DiscreteL2Space.mk_apply]
          apply poissonPotentialUxVal_eq_zero_of (by omega : 3 ≤ N) q
          dsimp only
          have hi_lt := i.isLt
          omega
        rw [hzero, hlo, sub_self, zero_div, sq, mul_zero]
      · simp
  have hsum_i : (∑ i : Fin (N + 1),
      ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
        diffYPos N (poissonPotentialVel q).x.val (i, j) ^ 2) =
      ∑ a : Fin (N - 2), ∑ b : Fin (N - 2),
        (∑ k : Fin (N - 2), ∑ l : Fin (N - 2),
          d k l * sinMode (N - 1) (k.1 + 1) (a.1 + 1) *
            sinMode (N - 1) (l.1 + 1) (b.1 + 1)) ^ 2 := by
    simp_rw [hrow]
    have hfilt : (∑ i : Fin (N + 1),
        if hi : 1 ≤ i.1 ∧ i.1 ≤ N - 2 then
          ∑ b : Fin (N - 2),
            (∑ k : Fin (N - 2), ∑ l : Fin (N - 2),
              d k l * sinMode (N - 1) (k.1 + 1) ((i.1 - 1) + 1) *
                sinMode (N - 1) (l.1 + 1) (b.1 + 1)) ^ 2
        else 0) =
        ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
          ∑ b : Fin (N - 2),
            (∑ k : Fin (N - 2), ∑ l : Fin (N - 2),
              d k l * sinMode (N - 1) (k.1 + 1) ((i.1 - 1) + 1) *
                sinMode (N - 1) (l.1 + 1) (b.1 + 1)) ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> rfl
    rw [hfilt]
    refine Finset.sum_bij (fun (i : Fin (N + 1)) hi ↦
        (⟨i.1 - 1, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin (N - 2)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        have h1 := (Finset.mem_filter.mp hi₁).2
        have h2 := (Finset.mem_filter.mp hi₂).2
        have := Fin.mk.inj h
        exact Fin.ext (by omega))
      (fun a _ ↦ ⟨⟨a.1 + 1, by have ha := a.2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have ha := a.2; dsimp only; omega⟩,
        Fin.ext (by dsimp only; omega)⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_i]
  have hm2 : 2 ≤ N - 1 := by omega
  have hm_pos : 0 < N - 1 := by omega
  have hparseval_d : ∑ a : Fin (N - 2), ∑ b : Fin (N - 2),
      (∑ k : Fin (N - 2), ∑ l : Fin (N - 2),
        d k l * sinMode (N - 1) (k.1 + 1) (a.1 + 1) *
          sinMode (N - 1) (l.1 + 1) (b.1 + 1)) ^ 2 =
      ((N - 1 : ℕ) : ℝ) ^ 2 / 4 * ∑ k : Fin (N - 2), ∑ l : Fin (N - 2), d k l ^ 2 := by
    have h1 : ∀ a : Fin (N - 2),
        (∑ b : Fin (N - 2),
          (∑ k : Fin (N - 2), ∑ l : Fin (N - 2),
            d k l * sinMode (N - 1) (k.1 + 1) (a.1 + 1) *
              sinMode (N - 1) (l.1 + 1) (b.1 + 1)) ^ 2) =
        (((N - 1 : ℕ) : ℝ) / 2) * ∑ l : Fin (N - 2),
          (∑ k : Fin (N - 2), d k l * sinMode (N - 1) (k.1 + 1) (a.1 + 1)) ^ 2 := by
      intro a
      have hc : ∀ b : Fin (N - 2),
          ∑ k : Fin (N - 2), ∑ l : Fin (N - 2),
            d k l * sinMode (N - 1) (k.1 + 1) (a.1 + 1) *
              sinMode (N - 1) (l.1 + 1) (b.1 + 1) =
          ∑ l : Fin (N - 2),
            (∑ k : Fin (N - 2), d k l * sinMode (N - 1) (k.1 + 1) (a.1 + 1)) *
              sinMode (N - 1) (l.1 + 1) (b.1 + 1) := by
        intro b
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_mul]
      simp_rw [hc]
      exact sum_sinMode_expansion_sq hm2 _
    simp_rw [h1, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have h2 : ∑ l : Fin (N - 2), ∑ a : Fin (N - 2),
        (∑ k : Fin (N - 2), d k l * sinMode (N - 1) (k.1 + 1) (a.1 + 1)) ^ 2 =
        (((N - 1 : ℕ) : ℝ) / 2) * ∑ k : Fin (N - 2), ∑ l : Fin (N - 2), d k l ^ 2 := by
      calc ∑ l : Fin (N - 2), ∑ a : Fin (N - 2),
            (∑ k : Fin (N - 2), d k l * sinMode (N - 1) (k.1 + 1) (a.1 + 1)) ^ 2
          = ∑ l : Fin (N - 2), (((N - 1 : ℕ) : ℝ) / 2) * ∑ k : Fin (N - 2), d k l ^ 2 := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              exact sum_sinMode_expansion_sq hm2 (fun k ↦ d k l)
        _ = (((N - 1 : ℕ) : ℝ) / 2) * ∑ l : Fin (N - 2), ∑ k : Fin (N - 2), d k l ^ 2 :=
            (Finset.mul_sum _ _ _).symm
        _ = (((N - 1 : ℕ) : ℝ) / 2) * ∑ k : Fin (N - 2), ∑ l : Fin (N - 2), d k l ^ 2 := by
            rw [Finset.sum_comm]
    rw [h2]
    ring
  rw [hparseval_d, norm_Ph_sq_eq_interior_sum q hq_bd, dct_parseval_2d hm_pos]
  have hstep1 : (((N - 1 : ℕ) : ℝ) ^ 2 / 4) *
      ∑ k : Fin (N - 2), ∑ l : Fin (N - 2), d k l ^ 2 ≤
      (1 / 4 : ℝ) * ∑ k : Fin (N - 1), ∑ l : Fin (N - 1),
        dctCoeff2D (N - 1) (interiorRestriction q) k l ^ 2 /
          (dctWeight (N - 1) k * dctWeight (N - 1) l) := by
    have hterm : ∀ k l : Fin (N - 2),
        ((N - 1 : ℕ) : ℝ) ^ 2 / 4 * d k l ^ 2 ≤
          (1 / 4 : ℝ) * (dctCoeff2D (N - 1) (interiorRestriction q)
            ⟨k.1 + 1, by omega⟩ ⟨l.1 + 1, by omega⟩ ^ 2 /
            (dctWeight (N - 1) ⟨k.1 + 1, by omega⟩ *
              dctWeight (N - 1) ⟨l.1 + 1, by omega⟩)) := by
      intro k l
      let k₁ : Fin (N - 1) := ⟨k.1 + 1, by omega⟩
      let l₁ : Fin (N - 1) := ⟨l.1 + 1, by omega⟩
      have hwk := dctWeight_of_ne_zero (k := k₁) (by dsimp only [k₁]; omega)
      have hwl := dctWeight_of_ne_zero (k := l₁) (by dsimp only [l₁]; omega)
      have hm_ne : ((N - 1 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm_pos).ne'
      have hdiv_w : dctCoeff2D (N - 1) (interiorRestriction q) k₁ l₁ ^ 2 /
          (dctWeight (N - 1) k₁ * dctWeight (N - 1) l₁) =
          (((N - 1 : ℕ) : ℝ) ^ 2 / 4) *
            dctCoeff2D (N - 1) (interiorRestriction q) k₁ l₁ ^ 2 := by
        rw [hwk, hwl]
        field_simp [hm_ne]
        norm_num
      rw [hdiv_w]
      have hmul := spectralPsiHat_mul_denom q hq_bd k₁ l₁
      have h4ab : 4 * (sinHalfFreq (N - 1) k₁.1 ^ 2 * sinHalfFreq (N - 1) l₁.1 ^ 2) ≤
          (sinHalfFreq (N - 1) k₁.1 ^ 2 + sinHalfFreq (N - 1) l₁.1 ^ 2) ^ 2 := by
        nlinarith [sq_nonneg (sinHalfFreq (N - 1) k₁.1 ^ 2 - sinHalfFreq (N - 1) l₁.1 ^ 2)]
      have hd_sq : d k l ^ 2 ≤
          (1 / 4 : ℝ) * dctCoeff2D (N - 1) (interiorRestriction q) k₁ l₁ ^ 2 := by
        dsimp only [d]
        rw [← hmul]
        have h1 : (sinHalfFreq (N - 1) (k.1 + 1) * sinHalfFreq (N - 1) (l.1 + 1) *
            spectralPsiHat q k₁ l₁) ^ 2 =
            (sinHalfFreq (N - 1) k₁.1 ^ 2 * sinHalfFreq (N - 1) l₁.1 ^ 2) *
              spectralPsiHat q k₁ l₁ ^ 2 := by
          dsimp only [k₁, l₁]; ring
        have h2 : (-(sinHalfFreq (N - 1) k₁.1 ^ 2 + sinHalfFreq (N - 1) l₁.1 ^ 2) *
            spectralPsiHat q k₁ l₁) ^ 2 =
            (sinHalfFreq (N - 1) k₁.1 ^ 2 + sinHalfFreq (N - 1) l₁.1 ^ 2) ^ 2 *
              spectralPsiHat q k₁ l₁ ^ 2 := by ring
        rw [h1, h2]
        nlinarith [sq_nonneg (spectralPsiHat q k₁ l₁)]
      nlinarith [sq_nonneg ((N - 1 : ℕ) : ℝ)]
    have hsum1 : ((N - 1 : ℕ) : ℝ) ^ 2 / 4 *
        ∑ k : Fin (N - 2), ∑ l : Fin (N - 2), d k l ^ 2 ≤
        (1 / 4 : ℝ) * ∑ k : Fin (N - 2), ∑ l : Fin (N - 2),
          dctCoeff2D (N - 1) (interiorRestriction q)
            ⟨k.1 + 1, by omega⟩ ⟨l.1 + 1, by omega⟩ ^ 2 /
            (dctWeight (N - 1) ⟨k.1 + 1, by omega⟩ *
              dctWeight (N - 1) ⟨l.1 + 1, by omega⟩) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun l _ ↦ hterm k l
    refine hsum1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine le_trans ?_ (sum_fin_tail_le (by omega : 1 ≤ N - 1) _ fun k ↦
      Finset.sum_nonneg fun l _ ↦ div_nonneg (sq_nonneg _)
        (mul_pos (dctWeight_pos hm_pos k) (dctWeight_pos hm_pos l)).le)
    refine Finset.sum_le_sum fun k _ ↦ sum_fin_tail_le (by omega : 1 ≤ N - 1) _ fun l ↦
      div_nonneg (sq_nonneg _)
        (mul_pos (dctWeight_pos hm_pos ⟨k.1 + 1, by omega⟩) (dctWeight_pos hm_pos l)).le
  calc (gridStep N) ^ 2 * (((N - 1 : ℕ) : ℝ) ^ 2 / 4 *
        ∑ k : Fin (N - 2), ∑ l : Fin (N - 2), d k l ^ 2)
      ≤ (gridStep N) ^ 2 * ((1 / 4 : ℝ) * ∑ k : Fin (N - 1), ∑ l : Fin (N - 1),
          dctCoeff2D (N - 1) (interiorRestriction q) k l ^ 2 /
            (dctWeight (N - 1) k * dctWeight (N - 1) l)) :=
        mul_le_mul_of_nonneg_left hstep1 (sq_nonneg _)
    _ = (1 / 4 : ℝ) * ((gridStep N) ^ 2 * ∑ k : Fin (N - 1), ∑ l : Fin (N - 1),
          dctCoeff2D (N - 1) (interiorRestriction q) k l ^ 2 /
            (dctWeight (N - 1) k * dctWeight (N - 1) l)) := by ring

theorem interior_diffXPos_poissonPotentialUy_sq_le {N : ℕ} [NeZero N] (hN : 4 ≤ N) (q : Ph N)
    (hq_bd : ∀ pt : GridPoint N, isBoundaryPoint pt → q.val pt = 0) :
    (gridStep N) ^ 2 *
      ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
        ∑ j : Fin (N + 1), diffXPos N (poissonPotentialVel q).y.val (i, j) ^ 2 ≤
      (1 / 4 : ℝ) * ‖q‖ ^ 2 := by
  have heq : (∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
        ∑ j : Fin (N + 1), diffXPos N (poissonPotentialVel q).y.val (i, j) ^ 2) =
      ∑ j : Fin (N + 1),
        ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
          diffYPos N (poissonPotentialVel (swapPhPot q)).x.val (j, i) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [diffXPos_apply, diffYPos_apply, poissonPotentialVel, DiscreteL2Space.mk_apply,
      poissonPotentialUyVal_eq_swap]
  rw [heq, ← norm_swapPhPot_sq q]
  exact interior_diffYPos_poissonPotentialUx_sq_le hN (swapPhPot q) (swapPhPot_bd q hq_bd)

/-- Bottom inner-line ($j = 1$) 1D sine-series coefficients of `(poissonPotentialVel q).x`. -/
def traceBot {N : ℕ} [NeZero N] (q : Ph N) (k : Fin (N - 2)) : ℝ :=
  gridStep N * ∑ l : Fin (N - 1),
    spectralPsiHat q ⟨k.1 + 1, by omega⟩ l *
      (-sinHalfFreq (N - 1) (k.1 + 1)) * cosMode (N - 1) l.1 0

/-- Top inner-line ($j = N - 1$) 1D sine-series coefficients of `(poissonPotentialVel q).x`. -/
def traceTop {N : ℕ} [NeZero N] (q : Ph N) (k : Fin (N - 2)) : ℝ :=
  gridStep N * ∑ l : Fin (N - 1),
    spectralPsiHat q ⟨k.1 + 1, by omega⟩ l *
      (-sinHalfFreq (N - 1) (k.1 + 1)) * cosMode (N - 1) l.1 (N - 2)

/-- Left inner-line ($i = 1$) 1D sine-series coefficients of `(poissonPotentialVel q).y`. -/
def traceLeft {N : ℕ} [NeZero N] (q : Ph N) (l : Fin (N - 2)) : ℝ :=
  gridStep N * ∑ k : Fin (N - 1),
    spectralPsiHat q k ⟨l.1 + 1, by omega⟩ *
      (-sinHalfFreq (N - 1) (l.1 + 1)) * cosMode (N - 1) k.1 0

/-- Right inner-line ($i = N - 1$) 1D sine-series coefficients of `(poissonPotentialVel q).y`. -/
def traceRight {N : ℕ} [NeZero N] (q : Ph N) (l : Fin (N - 2)) : ℝ :=
  gridStep N * ∑ k : Fin (N - 1),
    spectralPsiHat q k ⟨l.1 + 1, by omega⟩ *
      (-sinHalfFreq (N - 1) (l.1 + 1)) * cosMode (N - 1) k.1 (N - 2)

private lemma traceLeft_eq_traceBot_swap {N : ℕ} [NeZero N] (q : Ph N) (l : Fin (N - 2)) :
    traceLeft q l = traceBot (swapPhPot q) l := by
  simp only [traceLeft, traceBot]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [spectralPsiHat_swapPhPot]

private lemma traceRight_eq_traceTop_swap {N : ℕ} [NeZero N] (q : Ph N) (l : Fin (N - 2)) :
    traceRight q l = traceTop (swapPhPot q) l := by
  simp only [traceRight, traceTop]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [spectralPsiHat_swapPhPot]

private lemma poissonPotentialUxVal_row_gen {N : ℕ} [NeZero N] (hN : 4 ≤ N) (q : Ph N)
    (i : Fin (N + 1)) (hi : i.1 < N) {j0 : Fin (N + 1)} (hj1 : 1 ≤ j0.1) (hj2 : j0.1 ≤ N - 1) :
    poissonPotentialUxVal q (i, j0) =
      ∑ k : Fin (N - 2),
        (gridStep N * ∑ l : Fin (N - 1),
          spectralPsiHat q ⟨k.1 + 1, by omega⟩ l *
            (-sinHalfFreq (N - 1) (k.1 + 1)) * cosMode (N - 1) l.1 (j0.1 - 1)) *
          sinMode (N - 1) (k.1 + 1) i.1 := by
  by_cases hi_in : 1 ≤ i.1 ∧ i.1 ≤ N - 2
  · simp only [poissonPotentialUxVal, hi_in, hj1, hj2, and_self, ↓reduceIte]
    rw [Finset.mul_sum]
    rw [sum_fin_succ_eq_tail (by omega : 1 ≤ N - 1) _ (by simp)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  · have hi_bd : i.1 = 0 ∨ i.1 = N - 1 := by omega
    have hleft : poissonPotentialUxVal q (i, j0) = 0 :=
      poissonPotentialUxVal_eq_zero_of (by omega : 3 ≤ N) q (i, j0)
        (by dsimp only; rcases hi_bd with h0 | hm <;> omega)
    have hright : ∀ k : Fin (N - 2), sinMode (N - 1) (k.1 + 1) i.1 = 0 := by
      intro k
      rcases hi_bd with h0 | hm
      · rw [h0, sinMode_zero]
      · rw [hm, sinMode_self (by omega : N - 1 ≠ 0)]
    rw [hleft]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hright k, mul_zero]

theorem poissonPotentialUxVal_row_one {N : ℕ} [NeZero N] (hN : 4 ≤ N) (q : Ph N)
    (i : Fin (N + 1)) (hi : i.1 < N) :
    poissonPotentialUxVal q (i, ⟨1, by omega⟩) =
      ∑ k : Fin (N - 2), traceBot q k * sinMode (N - 1) (k.1 + 1) i.1 :=
  poissonPotentialUxVal_row_gen hN q i hi (by dsimp only; omega) (by dsimp only; omega)

theorem poissonPotentialUxVal_row_top {N : ℕ} [NeZero N] (hN : 4 ≤ N) (q : Ph N)
    (i : Fin (N + 1)) (hi : i.1 < N) :
    poissonPotentialUxVal q (i, ⟨N - 1, by omega⟩) =
      ∑ k : Fin (N - 2), traceTop q k * sinMode (N - 1) (k.1 + 1) i.1 := by
  simpa [traceTop, Nat.sub_sub] using
    poissonPotentialUxVal_row_gen hN q i hi (j0 := ⟨N - 1, by omega⟩)
      (by dsimp only; omega) (by dsimp only; omega)

theorem poissonPotentialUyVal_col_one {N : ℕ} [NeZero N] (hN : 4 ≤ N) (q : Ph N)
    (j : Fin (N + 1)) (hj : j.1 < N) :
    poissonPotentialUyVal q (⟨1, by omega⟩, j) =
      ∑ l : Fin (N - 2), traceLeft q l * sinMode (N - 1) (l.1 + 1) j.1 := by
  rw [poissonPotentialUyVal_eq_swap]
  simp_rw [traceLeft_eq_traceBot_swap]
  exact poissonPotentialUxVal_row_one hN (swapPhPot q) j hj

theorem poissonPotentialUyVal_col_right {N : ℕ} [NeZero N] (hN : 4 ≤ N) (q : Ph N)
    (j : Fin (N + 1)) (hj : j.1 < N) :
    poissonPotentialUyVal q (⟨N - 1, by omega⟩, j) =
      ∑ l : Fin (N - 2), traceRight q l * sinMode (N - 1) (l.1 + 1) j.1 := by
  rw [poissonPotentialUyVal_eq_swap]
  simp_rw [traceRight_eq_traceTop_swap]
  exact poissonPotentialUxVal_row_top hN (swapPhPot q) j hj

private lemma traceHoriz_weighted_sum_le {N : ℕ} [NeZero N] (hN : 4 ≤ N) (q : Ph N)
    (hq_bd : ∀ pt : GridPoint N, isBoundaryPoint pt → q.val pt = 0) (b₀ : ℕ) :
    ∑ k : Fin (N - 2), ((k.1 + 1 : ℕ) : ℝ) *
      (gridStep N * ∑ l : Fin (N - 1),
        spectralPsiHat q ⟨k.1 + 1, by omega⟩ l *
          (-sinHalfFreq (N - 1) (k.1 + 1)) * cosMode (N - 1) l.1 b₀) ^ 2 ≤
      (Real.pi ^ 2 / 2) * ‖q‖ ^ 2 := by
  let m := N - 1
  have hm_pos : 0 < m := by omega
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm_pos).ne'
  have hmode_bound : ∀ k : Fin (N - 2),
      (gridStep N * ∑ l : Fin m,
        spectralPsiHat q ⟨k.1 + 1, by omega⟩ l *
          (-sinHalfFreq m (k.1 + 1)) * cosMode m l.1 b₀) ^ 2 ≤
      (gridStep N) ^ 2 *
        ((∑ l : Fin m, dctCoeff2D m (interiorRestriction q) ⟨k.1 + 1, by omega⟩ l ^ 2) *
          ∑ l : Fin m, (sinHalfFreq m (k.1 + 1) /
            (sinHalfFreq m (k.1 + 1) ^ 2 + sinHalfFreq m l.1 ^ 2)) ^ 2) := by
    intro k
    let k₁ : Fin m := ⟨k.1 + 1, by omega⟩
    have hsum_abs : |∑ l : Fin m, spectralPsiHat q k₁ l * (-sinHalfFreq m (k.1 + 1)) *
        cosMode m l.1 b₀| ≤
        ∑ l : Fin m, |dctCoeff2D m (interiorRestriction q) k₁ l| *
          (sinHalfFreq m (k.1 + 1) /
            (sinHalfFreq m (k.1 + 1) ^ 2 + sinHalfFreq m l.1 ^ 2)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      have hkl : ¬(k₁.1 = 0 ∧ l.1 = 0) := by dsimp only [k₁]; omega
      have hpos := spectralPsiHat_denom_pos hkl
      have hmul := spectralPsiHat_mul_denom q hq_bd k₁ l
      have hpsi : |spectralPsiHat q k₁ l| =
          |dctCoeff2D m (interiorRestriction q) k₁ l| /
            (sinHalfFreq m (k.1 + 1) ^ 2 + sinHalfFreq m l.1 ^ 2) := by
        have heq : dctCoeff2D m (interiorRestriction q) k₁ l =
            -(sinHalfFreq m (k.1 + 1) ^ 2 + sinHalfFreq m l.1 ^ 2) * spectralPsiHat q k₁ l :=
          hmul.symm
        rw [heq, abs_mul, abs_neg, abs_of_pos hpos, mul_div_cancel_left₀ _ hpos.ne']
      have hsk_nonneg : 0 ≤ sinHalfFreq m (k.1 + 1) :=
        (sinHalfFreq_pos (by omega : 0 < k.1 + 1) (by omega : k.1 + 1 < m)).le
      have hcos := abs_cosMode_le_one m l.1 b₀
      calc |spectralPsiHat q k₁ l * (-sinHalfFreq m (k.1 + 1)) * cosMode m l.1 b₀|
          = |spectralPsiHat q k₁ l| * sinHalfFreq m (k.1 + 1) * |cosMode m l.1 b₀| := by
            rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hsk_nonneg]
        _ ≤ |spectralPsiHat q k₁ l| * sinHalfFreq m (k.1 + 1) * 1 :=
            mul_le_mul_of_nonneg_left hcos (mul_nonneg (abs_nonneg _) hsk_nonneg)
        _ = |dctCoeff2D m (interiorRestriction q) k₁ l| *
              (sinHalfFreq m (k.1 + 1) /
                (sinHalfFreq m (k.1 + 1) ^ 2 + sinHalfFreq m l.1 ^ 2)) := by
            rw [mul_one, hpsi, div_mul_eq_mul_div, mul_div_assoc]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun l : Fin m ↦ |dctCoeff2D m (interiorRestriction q) k₁ l|)
      (fun l : Fin m ↦ sinHalfFreq m (k.1 + 1) /
        (sinHalfFreq m (k.1 + 1) ^ 2 + sinHalfFreq m l.1 ^ 2))
    simp_rw [sq_abs] at hcs
    have hsq1 : (∑ l : Fin m, spectralPsiHat q k₁ l * (-sinHalfFreq m (k.1 + 1)) *
        cosMode m l.1 b₀) ^ 2 ≤
        (∑ l : Fin m, dctCoeff2D m (interiorRestriction q) k₁ l ^ 2) *
          ∑ l : Fin m, (sinHalfFreq m (k.1 + 1) /
            (sinHalfFreq m (k.1 + 1) ^ 2 + sinHalfFreq m l.1 ^ 2)) ^ 2 := by
      have h1 : (∑ l : Fin m, spectralPsiHat q k₁ l * (-sinHalfFreq m (k.1 + 1)) *
          cosMode m l.1 b₀) ^ 2 ≤
          (∑ l : Fin m, |dctCoeff2D m (interiorRestriction q) k₁ l| *
            (sinHalfFreq m (k.1 + 1) /
              (sinHalfFreq m (k.1 + 1) ^ 2 + sinHalfFreq m l.1 ^ 2))) ^ 2 := by
        rw [← sq_abs (∑ l : Fin m, _)]
        exact pow_le_pow_left₀ (abs_nonneg _) hsum_abs 2
      exact h1.trans hcs
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hsq1 (sq_nonneg _)
  have hfreq_bound : ∀ k : Fin (N - 2),
      ∑ l : Fin m, (sinHalfFreq m (k.1 + 1) /
        (sinHalfFreq m (k.1 + 1) ^ 2 + sinHalfFreq m l.1 ^ 2)) ^ 2 ≤
      (Real.pi ^ 2 / 8) * ((m : ℝ) ^ 2 / ((k.1 + 1 : ℕ) : ℝ)) := by
    intro k
    have hk_le : k.1 + 1 ≤ m := by omega
    have hsk_le : sinHalfFreq m (k.1 + 1) ≤ ((k.1 + 1 : ℕ) : ℝ) * Real.pi / m :=
      sinHalfFreq_le hm_pos
    have hsk_nonneg : 0 ≤ sinHalfFreq m (k.1 + 1) :=
      (sinHalfFreq_pos (by omega : 0 < k.1 + 1) (by omega : k.1 + 1 < m)).le
    have hsk_sq : sinHalfFreq m (k.1 + 1) ^ 2 ≤
        (((k.1 + 1 : ℕ) : ℝ) * Real.pi / m) ^ 2 := pow_le_pow_left₀ hsk_nonneg hsk_le 2
    have hterm_le : ∀ l : Fin m,
        (sinHalfFreq m (k.1 + 1) /
          (sinHalfFreq m (k.1 + 1) ^ 2 + sinHalfFreq m l.1 ^ 2)) ^ 2 ≤
        ((((k.1 + 1 : ℕ) : ℝ) * Real.pi / m) ^ 2 * ((m : ℝ) ^ 4 / 16)) *
          ((((k.1 + 1 : ℕ) : ℝ) ^ 2 + (l.1 : ℝ) ^ 2)⁻¹ ^ 2) := by
      intro l
      have hsl_low : 2 * ((l.1 : ℝ) / m) ≤ sinHalfFreq m l.1 :=
        two_mul_div_le_sinHalfFreq hm_pos (le_of_lt l.2)
      have hsk_low : 2 * (((k.1 + 1 : ℕ) : ℝ) / m) ≤ sinHalfFreq m (k.1 + 1) :=
        two_mul_div_le_sinHalfFreq hm_pos hk_le
      have hden_low : (4 / (m : ℝ) ^ 2) * (((k.1 + 1 : ℕ) : ℝ) ^ 2 + (l.1 : ℝ) ^ 2) ≤
          sinHalfFreq m (k.1 + 1) ^ 2 + sinHalfFreq m l.1 ^ 2 := by
        have h1 : (2 * (((k.1 + 1 : ℕ) : ℝ) / m)) ^ 2 ≤ sinHalfFreq m (k.1 + 1) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsk_low 2
        have h2 : (2 * ((l.1 : ℝ) / m)) ^ 2 ≤ sinHalfFreq m l.1 ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsl_low 2
        linarith [show (4 / (m : ℝ) ^ 2) * (((k.1 + 1 : ℕ) : ℝ) ^ 2 + (l.1 : ℝ) ^ 2) =
          (2 * (((k.1 + 1 : ℕ) : ℝ) / m)) ^ 2 + (2 * ((l.1 : ℝ) / m)) ^ 2 by ring]
      have hden_pos : 0 < (4 / (m : ℝ) ^ 2) * (((k.1 + 1 : ℕ) : ℝ) ^ 2 + (l.1 : ℝ) ^ 2) := by
        positivity
      have hinv : (sinHalfFreq m (k.1 + 1) ^ 2 + sinHalfFreq m l.1 ^ 2)⁻¹ ^ 2 ≤
          ((m : ℝ) ^ 4 / 16) * ((((k.1 + 1 : ℕ) : ℝ) ^ 2 + (l.1 : ℝ) ^ 2)⁻¹ ^ 2) := by
        have h1 := inv_anti₀ hden_pos hden_low
        have h2 : ((sinHalfFreq m (k.1 + 1) ^ 2 + sinHalfFreq m l.1 ^ 2)⁻¹) ^ 2 ≤
            (((4 / (m : ℝ) ^ 2) * (((k.1 + 1 : ℕ) : ℝ) ^ 2 + (l.1 : ℝ) ^ 2))⁻¹) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
        have heq : (((4 / (m : ℝ) ^ 2) * (((k.1 + 1 : ℕ) : ℝ) ^ 2 + (l.1 : ℝ) ^ 2))⁻¹) ^ 2 =
            ((m : ℝ) ^ 4 / 16) * ((((k.1 + 1 : ℕ) : ℝ) ^ 2 + (l.1 : ℝ) ^ 2)⁻¹ ^ 2) := by
          field_simp [hm_ne]
          norm_num
        linarith
      calc (sinHalfFreq m (k.1 + 1) /
            (sinHalfFreq m (k.1 + 1) ^ 2 + sinHalfFreq m l.1 ^ 2)) ^ 2
          = sinHalfFreq m (k.1 + 1) ^ 2 *
              ((sinHalfFreq m (k.1 + 1) ^ 2 + sinHalfFreq m l.1 ^ 2)⁻¹ ^ 2) := by
            rw [div_pow, div_eq_mul_inv, inv_pow]
        _ ≤ (((k.1 + 1 : ℕ) : ℝ) * Real.pi / m) ^ 2 *
              (((m : ℝ) ^ 4 / 16) * ((((k.1 + 1 : ℕ) : ℝ) ^ 2 + (l.1 : ℝ) ^ 2)⁻¹ ^ 2)) :=
            mul_le_mul hsk_sq hinv (by positivity) (by positivity)
        _ = ((((k.1 + 1 : ℕ) : ℝ) * Real.pi / m) ^ 2 * ((m : ℝ) ^ 4 / 16)) *
              ((((k.1 + 1 : ℕ) : ℝ) ^ 2 + (l.1 : ℝ) ^ 2)⁻¹ ^ 2) := by ring
    have hsum_inv := sum_inv_sq_add_sq_sq_le m (k.1 + 1) (by omega)
    calc ∑ l : Fin m, (sinHalfFreq m (k.1 + 1) /
            (sinHalfFreq m (k.1 + 1) ^ 2 + sinHalfFreq m l.1 ^ 2)) ^ 2
        ≤ ∑ l : Fin m, ((((k.1 + 1 : ℕ) : ℝ) * Real.pi / m) ^ 2 * ((m : ℝ) ^ 4 / 16)) *
            ((((k.1 + 1 : ℕ) : ℝ) ^ 2 + (l.1 : ℝ) ^ 2)⁻¹ ^ 2) :=
          Finset.sum_le_sum fun l _ ↦ hterm_le l
      _ = ((((k.1 + 1 : ℕ) : ℝ) * Real.pi / m) ^ 2 * ((m : ℝ) ^ 4 / 16)) *
            ∑ l : Fin m, ((((k.1 + 1 : ℕ) : ℝ) ^ 2 + (l.1 : ℝ) ^ 2)⁻¹ ^ 2) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((((k.1 + 1 : ℕ) : ℝ) * Real.pi / m) ^ 2 * ((m : ℝ) ^ 4 / 16)) *
            (2 / ((k.1 + 1 : ℕ) : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hsum_inv (by positivity)
      _ = (Real.pi ^ 2 / 8) * ((m : ℝ) ^ 2 / ((k.1 + 1 : ℕ) : ℝ)) := by
          have hk_ne : ((k.1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hm_ne, hk_ne]
          ring
  have hdct_bound : ∀ k : Fin (N - 2),
      ∑ l : Fin m, dctCoeff2D m (interiorRestriction q) ⟨k.1 + 1, by omega⟩ l ^ 2 ≤
      (4 / (m : ℝ) ^ 2) * ∑ l : Fin m,
        dctCoeff2D m (interiorRestriction q) ⟨k.1 + 1, by omega⟩ l ^ 2 /
          (dctWeight m ⟨k.1 + 1, by omega⟩ * dctWeight m l) := by
    intro k
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    let k₁ : Fin m := ⟨k.1 + 1, by omega⟩
    have hwk : dctWeight m k₁ = 2 / (m : ℝ) :=
      dctWeight_of_ne_zero (k := k₁) (by dsimp only [k₁]; omega)
    have hwl : dctWeight m l ≤ 2 / (m : ℝ) := dctWeight_le_two_div l
    have hwl_pos : 0 < dctWeight m l := dctWeight_pos hm_pos l
    have hprod : dctWeight m k₁ * dctWeight m l ≤ 4 / (m : ℝ) ^ 2 := by
      rw [hwk]
      calc (2 / (m : ℝ)) * dctWeight m l ≤ (2 / (m : ℝ)) * (2 / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hwl (by positivity)
        _ = 4 / (m : ℝ) ^ 2 := by ring
    have heq : dctCoeff2D m (interiorRestriction q) k₁ l ^ 2 =
        (dctWeight m k₁ * dctWeight m l) *
          (dctCoeff2D m (interiorRestriction q) k₁ l ^ 2 / (dctWeight m k₁ * dctWeight m l)) := by
      have hpos : dctWeight m k₁ * dctWeight m l ≠ 0 := by
        rw [hwk]; exact mul_ne_zero (by positivity) hwl_pos.ne'
      exact (mul_div_cancel₀ _ hpos).symm
    conv_lhs => rw [heq]
    refine mul_le_mul_of_nonneg_right hprod ?_
    exact div_nonneg (sq_nonneg _) (mul_pos (dctWeight_pos hm_pos k₁) hwl_pos).le
  have hmode_final : ∀ k : Fin (N - 2),
      ((k.1 + 1 : ℕ) : ℝ) *
        (gridStep N * ∑ l : Fin m,
          spectralPsiHat q ⟨k.1 + 1, by omega⟩ l *
            (-sinHalfFreq m (k.1 + 1)) * cosMode m l.1 b₀) ^ 2 ≤
      (Real.pi ^ 2 / 2) * (gridStep N) ^ 2 *
        ∑ l : Fin m, dctCoeff2D m (interiorRestriction q) ⟨k.1 + 1, by omega⟩ l ^ 2 /
          (dctWeight m ⟨k.1 + 1, by omega⟩ * dctWeight m l) := by
    intro k
    have h1 := hmode_bound k
    have h2 := hdct_bound k
    have h3 := hfreq_bound k
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hprod_le : (∑ l : Fin m, dctCoeff2D m (interiorRestriction q) ⟨k.1 + 1, by omega⟩ l ^ 2) *
          (∑ l : Fin m, (sinHalfFreq m (k.1 + 1) /
            (sinHalfFreq m (k.1 + 1) ^ 2 + sinHalfFreq m l.1 ^ 2)) ^ 2) ≤
        ((4 / (m : ℝ) ^ 2) * ∑ l : Fin m,
          dctCoeff2D m (interiorRestriction q) ⟨k.1 + 1, by omega⟩ l ^ 2 /
            (dctWeight m ⟨k.1 + 1, by omega⟩ * dctWeight m l)) *
          ((Real.pi ^ 2 / 8) * ((m : ℝ) ^ 2 / ((k.1 + 1 : ℕ) : ℝ))) :=
      mul_le_mul h2 h3 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ ↦ div_nonneg (sq_nonneg _)
          (mul_pos (dctWeight_pos hm_pos _) (dctWeight_pos hm_pos l)).le))
    have hstep1 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hprod_le
      (sq_nonneg _))) (Nat.cast_nonneg (k.1 + 1))
    have hk_ne : ((k.1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    calc ((k.1 + 1 : ℕ) : ℝ) * (gridStep N * ∑ l : Fin m,
            spectralPsiHat q ⟨k.1 + 1, by omega⟩ l *
              (-sinHalfFreq m (k.1 + 1)) * cosMode m l.1 b₀) ^ 2
        ≤ ((k.1 + 1 : ℕ) : ℝ) * ((gridStep N) ^ 2 *
            (((4 / (m : ℝ) ^ 2) * ∑ l : Fin m,
              dctCoeff2D m (interiorRestriction q) ⟨k.1 + 1, by omega⟩ l ^ 2 /
                (dctWeight m ⟨k.1 + 1, by omega⟩ * dctWeight m l)) *
              ((Real.pi ^ 2 / 8) * ((m : ℝ) ^ 2 / ((k.1 + 1 : ℕ) : ℝ))))) := hstep1
      _ = (Real.pi ^ 2 / 2) * (gridStep N) ^ 2 *
            ∑ l : Fin m, dctCoeff2D m (interiorRestriction q) ⟨k.1 + 1, by omega⟩ l ^ 2 /
              (dctWeight m ⟨k.1 + 1, by omega⟩ * dctWeight m l) := by
          field_simp [hm_ne, hk_ne]
          ring
  calc ∑ k : Fin (N - 2), ((k.1 + 1 : ℕ) : ℝ) *
        (gridStep N * ∑ l : Fin (N - 1),
          spectralPsiHat q ⟨k.1 + 1, by omega⟩ l *
            (-sinHalfFreq (N - 1) (k.1 + 1)) * cosMode (N - 1) l.1 b₀) ^ 2
      ≤ ∑ k : Fin (N - 2), (Real.pi ^ 2 / 2) * (gridStep N) ^ 2 *
          ∑ l : Fin m, dctCoeff2D m (interiorRestriction q) ⟨k.1 + 1, by omega⟩ l ^ 2 /
            (dctWeight m ⟨k.1 + 1, by omega⟩ * dctWeight m l) :=
        Finset.sum_le_sum fun k _ ↦ hmode_final k
    _ = (Real.pi ^ 2 / 2) * (gridStep N) ^ 2 *
          ∑ k : Fin (N - 2), ∑ l : Fin m,
            dctCoeff2D m (interiorRestriction q) ⟨k.1 + 1, by omega⟩ l ^ 2 /
              (dctWeight m ⟨k.1 + 1, by omega⟩ * dctWeight m l) := by
        rw [← Finset.mul_sum]
    _ ≤ (Real.pi ^ 2 / 2) * (gridStep N) ^ 2 *
          ∑ k : Fin m, ∑ l : Fin m,
            dctCoeff2D m (interiorRestriction q) k l ^ 2 / (dctWeight m k * dctWeight m l) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact sum_fin_tail_le (by omega : 1 ≤ m) _ fun k ↦ Finset.sum_nonneg fun l _ ↦
          div_nonneg (sq_nonneg _) (mul_pos (dctWeight_pos hm_pos k) (dctWeight_pos hm_pos l)).le
    _ = (Real.pi ^ 2 / 2) * ‖q‖ ^ 2 := by
        rw [norm_Ph_sq_eq_interior_sum q hq_bd, dct_parseval_2d hm_pos]
        ring

theorem traceBot_weighted_sum_le {N : ℕ} [NeZero N] (hN : 4 ≤ N) (q : Ph N)
    (hq_bd : ∀ pt : GridPoint N, isBoundaryPoint pt → q.val pt = 0) :
    ∑ k : Fin (N - 2), ((k.1 + 1 : ℕ) : ℝ) * traceBot q k ^ 2 ≤
      (Real.pi ^ 2 / 2) * ‖q‖ ^ 2 :=
  traceHoriz_weighted_sum_le hN q hq_bd 0

theorem traceTop_weighted_sum_le {N : ℕ} [NeZero N] (hN : 4 ≤ N) (q : Ph N)
    (hq_bd : ∀ pt : GridPoint N, isBoundaryPoint pt → q.val pt = 0) :
    ∑ k : Fin (N - 2), ((k.1 + 1 : ℕ) : ℝ) * traceTop q k ^ 2 ≤
      (Real.pi ^ 2 / 2) * ‖q‖ ^ 2 :=
  traceHoriz_weighted_sum_le hN q hq_bd (N - 2)

theorem traceLeft_weighted_sum_le {N : ℕ} [NeZero N] (hN : 4 ≤ N) (q : Ph N)
    (hq_bd : ∀ pt : GridPoint N, isBoundaryPoint pt → q.val pt = 0) :
    ∑ l : Fin (N - 2), ((l.1 + 1 : ℕ) : ℝ) * traceLeft q l ^ 2 ≤
      (Real.pi ^ 2 / 2) * ‖q‖ ^ 2 := by
  simp_rw [traceLeft_eq_traceBot_swap]
  rw [← norm_swapPhPot_sq q]
  exact traceBot_weighted_sum_le hN (swapPhPot q) (swapPhPot_bd q hq_bd)

theorem traceRight_weighted_sum_le {N : ℕ} [NeZero N] (hN : 4 ≤ N) (q : Ph N)
    (hq_bd : ∀ pt : GridPoint N, isBoundaryPoint pt → q.val pt = 0) :
    ∑ l : Fin (N - 2), ((l.1 + 1 : ℕ) : ℝ) * traceRight q l ^ 2 ≤
      (Real.pi ^ 2 / 2) * ‖q‖ ^ 2 := by
  simp_rw [traceRight_eq_traceTop_swap]
  rw [← norm_swapPhPot_sq q]
  exact traceTop_weighted_sum_le hN (swapPhPot q) (swapPhPot_bd q hq_bd)

end Papers.arxiv_2604_15398
