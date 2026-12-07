module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clauson Carvalho da Silva, Christian
   Lessig, "Variational symplectic diagonally implicit Runge-Kutta methods for isospectral
   systems", arXiv:2112.13721v1, https://arxiv.org/abs/2112.13721v1, DOI:
   https://doi.org/10.1007/s10543-022-00932-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13721.ErrataVariational

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-!
# Periodic Toda Lattice Isospectral & Lie--Poisson Extension (`arXiv:2112.13721`, Section 5.3)

Formalization of the periodic Toda lattice from Section 5.3
(`numerics.tex`, lines 53--100):

1. Periodic tridiagonal matrix structure `IsPeriodicTridiagonal`, linear closure, and
   verification on the `4 × 4` initial matrix `todaW0`.
2. Skew-symmetry of `todaBOp` on symmetric matrices (`n ≥ 3`), Lax pair closure
   `⁅todaBOp L, L⁆` on symmetric periodic tridiagonal matrices, and continuous Casimir and kinetic
   energy conservation.
3. Extended Lie--Poisson generator `todaExtendedB W = 4 • W + todaBOp W` on `gl(n, ℝ)` matching
   `⁅todaExtendedB W, W⁆ = ⁅todaBOp W, W⁆` and bridging to the repaired extended Toda Hamiltonian
   `todaHtildeRepaired` (`ErrataVariational.lean`).

## Main declarations

* `IsPeriodicTridiagonal`, `isPeriodicTridiagonal_def`, `isPeriodicTridiagonal_iff`,
  `isPeriodicTridiagonal_zero`, `IsPeriodicTridiagonal.add`, `IsPeriodicTridiagonal.smul`,
  `IsPeriodicTridiagonal.transpose`, `isPeriodicTridiagonal_todaW0`, `todaW0_transpose`.
* `transpose_todaBOp_of_symm`, `todaBOp_mem_so_of_symm`, `transpose_bracket_todaBOp_of_symm`,
  `isPeriodicTridiagonal_bracket_todaBOp_of_isPeriodicTridiagonal`,
  `isPeriodicTridiagonal_bracket_todaBOp`, `hasDerivAt_toda_trace_pow_eq_zero`,
  `hasDerivAt_todaH_eq_zero`.
* `todaExtendedB`, `todaExtendedB_def`, `todaExtendedB_apply`, `bracket_todaExtendedB_eq`,
  `todaExtendedB_eq_grad_transpose_repaired`, `todaExtendedB_liePoisson_bridge`,
  `bracket_todaBOp_todaW0_ne_zero`.

## Source correspondence

* `numerics.tex`: lines 53--100 (periodic Toda Lax pair
  $\dot{L} = [B(L), L]$, Hamiltonian $H(L) = 2\,\mathrm{tr}(L^2)$, extended Lie--Poisson system
  on $\mathfrak{gl}(n)$, and `4 × 4` witness `todaW0` with $a_i = b_i = (-1)^i$).

## Formalization notes

* `numerics.tex:94`: omits the factor `1 / 2` in the extended Toda Hamiltonian (disproved and
  repaired in `ErrataVariational.erratum6_toda_repaired_flow`, bridged by
  `todaExtendedB_liePoisson_bridge`).
-/

public section

namespace Papers.arxiv_2112_13721

open Matrix
open scoped Matrix Matrix.Norms.Frobenius

attribute [local instance 100] LieRing.ofAssociativeRing

section PeriodicToda

/-- Predicate asserting that an `n × n` real matrix vanishes outside the main diagonal,
super/sub-diagonal (`j = i + 1` or `i = j + 1`), and periodic corners `(0, n - 1)`, `(n - 1, 0)`.
-/
def IsPeriodicTridiagonal {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, i ≠ j → j.1 ≠ i.1 + 1 → i.1 ≠ j.1 + 1 →
    ¬(i.1 = 0 ∧ j.1 + 1 = n) → ¬(j.1 = 0 ∧ i.1 + 1 = n) → L i j = 0

/-- Definitional unfolding of `IsPeriodicTridiagonal`. -/
theorem isPeriodicTridiagonal_def {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) :
    IsPeriodicTridiagonal L =
      (∀ i j : Fin n, i ≠ j → j.1 ≠ i.1 + 1 → i.1 ≠ j.1 + 1 →
        ¬(i.1 = 0 ∧ j.1 + 1 = n) → ¬(j.1 = 0 ∧ i.1 + 1 = n) → L i j = 0) := by rfl

/-- Characterization of `IsPeriodicTridiagonal`. -/
@[grind =]
theorem isPeriodicTridiagonal_iff {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) :
    IsPeriodicTridiagonal L ↔
      ∀ i j : Fin n, i ≠ j → j.1 ≠ i.1 + 1 → i.1 ≠ j.1 + 1 →
        ¬(i.1 = 0 ∧ j.1 + 1 = n) → ¬(j.1 = 0 ∧ i.1 + 1 = n) → L i j = 0 := by rfl

@[simp]
theorem isPeriodicTridiagonal_zero {n : ℕ} :
    IsPeriodicTridiagonal (0 : Matrix (Fin n) (Fin n) ℝ) := fun _ _ _ _ _ _ _ ↦ rfl

/-- Sum of periodic tridiagonal matrices is periodic tridiagonal. -/
theorem IsPeriodicTridiagonal.add {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPeriodicTridiagonal A) (hB : IsPeriodicTridiagonal B) :
    IsPeriodicTridiagonal (A + B) := fun i j h1 h2 h3 h4 h5 ↦ by
  simp [hA i j h1 h2 h3 h4 h5, hB i j h1 h2 h3 h4 h5]

/-- Scalar multiple of a periodic tridiagonal matrix is periodic tridiagonal. -/
theorem IsPeriodicTridiagonal.smul {n : ℕ} (c : ℝ) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPeriodicTridiagonal A) : IsPeriodicTridiagonal (c • A) :=
  fun i j h1 h2 h3 h4 h5 ↦ by simp [hA i j h1 h2 h3 h4 h5]

/-- Transpose of a periodic tridiagonal matrix is periodic tridiagonal. -/
theorem IsPeriodicTridiagonal.transpose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPeriodicTridiagonal A) : IsPeriodicTridiagonal Aᵀ :=
  fun i j h1 h2 h3 h4 h5 ↦ hA j i h1.symm h3 h2 h5 h4

/-- The `4 × 4` Toda initial matrix `todaW0` is periodic tridiagonal. -/
theorem isPeriodicTridiagonal_todaW0 : IsPeriodicTridiagonal todaW0 := by
  intro i j h1 h2 h3 h4 h5
  fin_cases i <;> fin_cases j <;> simp_all [todaW0_apply]

/-- The `4 × 4` Toda initial matrix `todaW0` is symmetric. -/
theorem todaW0_transpose : todaW0ᵀ = todaW0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [todaW0_apply]

private lemma todaBOp_eq_self_of_cycNext {n : ℕ} (hn : 3 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ)
    {a b : Fin n} (h : b.1 = a.1 + 1 ∨ (b.1 = 0 ∧ a.1 + 1 = n)) :
    todaBOp L a b = L a b := by
  have ha := a.isLt; have hb := b.isLt; rw [todaBOp_apply]
  rcases h with h1 | ⟨h1, h2⟩
  · simp only [eq_true h1, ↓reduceIte]
  · simp only [eq_false (by omega : ¬(b.1 = a.1 + 1)), eq_false (by omega : ¬(a.1 = b.1 + 1)),
      eq_false (by omega : ¬(a.1 = 0 ∧ b.1 + 1 = n)), eq_true (⟨h1, h2⟩ : b.1 = 0 ∧ a.1 + 1 = n),
      ↓reduceIte]

private lemma todaBOp_eq_neg_of_cycPrev {n : ℕ} (hn : 3 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ)
    {a b : Fin n} (h : a.1 = b.1 + 1 ∨ (a.1 = 0 ∧ b.1 + 1 = n)) :
    todaBOp L a b = -L a b := by
  have ha := a.isLt; have hb := b.isLt; rw [todaBOp_apply]
  rcases h with h1 | ⟨h1, h2⟩
  · simp only [eq_false (by omega : ¬(b.1 = a.1 + 1)), eq_true h1, ↓reduceIte]
  · simp only [eq_false (by omega : ¬(b.1 = a.1 + 1)), eq_false (by omega : ¬(a.1 = b.1 + 1)),
      eq_true (⟨h1, h2⟩ : a.1 = 0 ∧ b.1 + 1 = n), ↓reduceIte]

private lemma todaBOp_eq_zero_of_not_adj {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) {a b : Fin n}
    (h1 : b.1 ≠ a.1 + 1) (h2 : a.1 ≠ b.1 + 1) (h3 : ¬(a.1 = 0 ∧ b.1 + 1 = n))
    (h4 : ¬(b.1 = 0 ∧ a.1 + 1 = n)) : todaBOp L a b = 0 := by
  rw [todaBOp_apply]
  simp only [eq_false h1, eq_false h2, eq_false h3, eq_false h4, ↓reduceIte]

/-- For `3 ≤ n` and `Lᵀ = L`, `(todaBOp L)ᵀ = -todaBOp L`. -/
theorem transpose_todaBOp_of_symm {n : ℕ} (hn : 3 ≤ n) {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : Lᵀ = L) : (todaBOp L)ᵀ = -todaBOp L := by
  ext i j; have hsym : L j i = L i j := congrFun (congrFun hL i) j
  rw [Matrix.transpose_apply, Matrix.neg_apply]
  by_cases h1 : j.1 = i.1 + 1 ∨ (j.1 = 0 ∧ i.1 + 1 = n)
  · rw [todaBOp_eq_self_of_cycNext hn L h1, todaBOp_eq_neg_of_cycPrev hn L h1, hsym]
  · by_cases h2 : i.1 = j.1 + 1 ∨ (i.1 = 0 ∧ j.1 + 1 = n)
    · rw [todaBOp_eq_neg_of_cycPrev hn L h2, todaBOp_eq_self_of_cycNext hn L h2, hsym, neg_neg]
    · rw [not_or] at h1 h2
      rw [todaBOp_eq_zero_of_not_adj L h1.1 h2.1 h2.2 h1.2,
        todaBOp_eq_zero_of_not_adj L h2.1 h1.1 h1.2 h2.2, neg_zero]

/-- For `3 ≤ n` and `Lᵀ = L`, `todaBOp L ∈ so(n, ℝ)`. -/
theorem todaBOp_mem_so_of_symm {n : ℕ} (hn : 3 ≤ n) {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : Lᵀ = L) : todaBOp L ∈ LieAlgebra.Orthogonal.so (Fin n) ℝ :=
  (LieAlgebra.Orthogonal.mem_so _ _ _).mpr (transpose_todaBOp_of_symm hn hL)

/-- For `3 ≤ n` and `Lᵀ = L`, `[todaBOp L, L]` is symmetric. -/
theorem transpose_bracket_todaBOp_of_symm {n : ℕ} (hn : 3 ≤ n) {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : Lᵀ = L) : ⁅todaBOp L, L⁆ᵀ = ⁅todaBOp L, L⁆ := by
  have hB := transpose_todaBOp_of_symm hn hL
  change (todaBOp L * L - L * todaBOp L)ᵀ = todaBOp L * L - L * todaBOp L
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hB, hL]; noncomm_ring

/-- For any periodic tridiagonal `L`, `[todaBOp L, L]` is periodic tridiagonal. -/
theorem isPeriodicTridiagonal_bracket_todaBOp_of_isPeriodicTridiagonal {n : ℕ}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsPeriodicTridiagonal L) :
    IsPeriodicTridiagonal ⁅todaBOp L, L⁆ := by
  intro i j hij hji hij1 hc1 hc2
  have hij' : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
  have h4 : 4 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  change (todaBOp L * L - L * todaBOp L) i j = 0
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hki : k = i
  · subst hki
    rw [todaBOp_eq_zero_of_not_adj L (a := k) (b := k) (by omega) (by omega) (by omega) (by omega),
      hL k j hij hji hij1 hc1 hc2,
      todaBOp_eq_zero_of_not_adj L (a := k) (b := j) hji hij1 hc1 hc2,
      zero_mul, mul_zero, sub_self]
  · by_cases hkj : k = j
    · subst hkj
      rw [hL i k hij hji hij1 hc1 hc2,
        todaBOp_eq_zero_of_not_adj L (a := k) (b := k) (by omega) (by omega) (by omega) (by omega),
        todaBOp_eq_zero_of_not_adj L (a := i) (b := k) hji hij1 hc1 hc2,
        mul_zero, zero_mul, sub_self]
    · by_cases hiN : k.1 = i.1 + 1 ∨ (k.1 = 0 ∧ i.1 + 1 = n)
      · by_cases hjNext : j.1 = k.1 + 1 ∨ (j.1 = 0 ∧ k.1 + 1 = n)
        · rw [todaBOp_eq_self_of_cycNext hn3 L hiN, todaBOp_eq_self_of_cycNext hn3 L hjNext,
            sub_self]
        · by_cases hjPrev : k.1 = j.1 + 1 ∨ (k.1 = 0 ∧ j.1 + 1 = n)
          · exfalso; rcases hiN with h | ⟨h, h'⟩ <;> rcases hjPrev with g | ⟨g, g'⟩ <;> omega
          · rw [not_or] at hjNext hjPrev
            rw [hL k j hkj hjNext.1 hjPrev.1 hjPrev.2 hjNext.2,
              todaBOp_eq_zero_of_not_adj L hjNext.1 hjPrev.1 hjPrev.2 hjNext.2,
              mul_zero, mul_zero, sub_self]
      · by_cases hiP : i.1 = k.1 + 1 ∨ (i.1 = 0 ∧ k.1 + 1 = n)
        · by_cases hjPrev : k.1 = j.1 + 1 ∨ (k.1 = 0 ∧ j.1 + 1 = n)
          · rw [todaBOp_eq_neg_of_cycPrev hn3 L hiP, todaBOp_eq_neg_of_cycPrev hn3 L hjPrev]
            ring
          · by_cases hjNext : j.1 = k.1 + 1 ∨ (j.1 = 0 ∧ k.1 + 1 = n)
            · exfalso; rcases hiP with h | ⟨h, h'⟩ <;> rcases hjNext with g | ⟨g, g'⟩ <;> omega
            · rw [not_or] at hjNext hjPrev
              rw [hL k j hkj hjNext.1 hjPrev.1 hjPrev.2 hjNext.2,
                todaBOp_eq_zero_of_not_adj L hjNext.1 hjPrev.1 hjPrev.2 hjNext.2,
                mul_zero, mul_zero, sub_self]
        · rw [not_or] at hiN hiP
          rw [hL i k (Ne.symm hki) hiN.1 hiP.1 hiP.2 hiN.2,
            todaBOp_eq_zero_of_not_adj L hiN.1 hiP.1 hiP.2 hiN.2, zero_mul, zero_mul, sub_self]

/-- **Lax pair closure for the periodic Toda lattice (`numerics.tex:57, 64-80`)**: for `3 ≤ n`,
symmetric periodic tridiagonal matrices are preserved by `[todaBOp L, L]`. -/
theorem isPeriodicTridiagonal_bracket_todaBOp {n : ℕ} (hn : 3 ≤ n)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : Lᵀ = L) (hpt : IsPeriodicTridiagonal L) :
    IsPeriodicTridiagonal ⁅todaBOp L, L⁆ ∧ ⁅todaBOp L, L⁆ᵀ = ⁅todaBOp L, L⁆ :=
  ⟨isPeriodicTridiagonal_bracket_todaBOp_of_isPeriodicTridiagonal hpt,
    transpose_bracket_todaBOp_of_symm hn hL⟩

/-- Continuous Casimir conservation `d/dt tr(L(t)^k) = 0` along the periodic Toda Lax flow. -/
theorem hasDerivAt_toda_trace_pow_eq_zero {n : ℕ} {L : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hL : HasDerivAt L ⁅todaBOp (L t), L t⁆ t) (k : ℕ) :
    HasDerivAt (fun s ↦ (L s ^ k).trace) 0 t :=
  Matrix.hasDerivAt_trace_pow_eq_zero_of_bracket hL k

/-- Continuous energy conservation `d/dt todaH (L t) = 0` along the periodic Toda Lax flow. -/
theorem hasDerivAt_todaH_eq_zero {n : ℕ} {L : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hL : HasDerivAt L ⁅todaBOp (L t), L t⁆ t) :
    HasDerivAt (fun s ↦ todaH (L s)) 0 t := by
  have heq : (fun s ↦ todaH (L s)) = fun s ↦ 2 * (L s ^ 2).trace :=
    funext fun s ↦ by rw [todaH_def, pow_two]
  rw [heq]; simpa using (hasDerivAt_toda_trace_pow_eq_zero hL 2).const_mul 2

/-- Extended Toda Lie--Poisson generator `B_ext(W) = 4 • W + todaBOp W` on `gl(n)`. -/
def todaExtendedB {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (4 : ℝ) • W + todaBOp W

/-- Definitional unfolding of `todaExtendedB`. -/
theorem todaExtendedB_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    todaExtendedB W = (4 : ℝ) • W + todaBOp W := by rfl

/-- Entrywise evaluation of `todaExtendedB`. -/
@[simp, grind =]
theorem todaExtendedB_apply {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    todaExtendedB W i j = 4 * W i j + todaBOp W i j := by
  simp [todaExtendedB_def]

/-- For every matrix `W`, `[todaExtendedB W, W] = [todaBOp W, W]`. -/
theorem bracket_todaExtendedB_eq {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    ⁅todaExtendedB W, W⁆ = ⁅todaBOp W, W⁆ := by
  rw [todaExtendedB_def, add_lie, smul_lie, lie_self, smul_zero, zero_add]

/-- For `3 ≤ n` and `Wᵀ = W`, `(4 • Wᵀ - todaBOp W)ᵀ = todaExtendedB W`. -/
theorem todaExtendedB_eq_grad_transpose_repaired {n : ℕ} (hn : 3 ≤ n)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : Wᵀ = W) :
    ((4 : ℝ) • Wᵀ - todaBOp W)ᵀ = todaExtendedB W := by
  have hB := transpose_todaBOp_of_symm hn hW
  have hsm : ((4 : ℝ) • Wᵀ)ᵀ = (4 : ℝ) • W := by ext i j; simp
  rw [Matrix.transpose_sub, hsm, hB, sub_neg_eq_add, todaExtendedB_def]

section TodaBridgeCalculus

attribute [local instance 1050] Matrix.frobeniusTopologicalSpace

/-- Bridge from `todaExtendedB` to `erratum6_toda_repaired_flow`. -/
theorem todaExtendedB_liePoisson_bridge {n : ℕ} (hn : 3 ≤ n)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : Wᵀ = W) :
    todaHtildeRepaired W = todaH W ∧
      HasFDerivAt todaHtildeRepaired (frobeniusRealDualCLM ((4 : ℝ) • Wᵀ - todaBOp W)) W ∧
      ((4 : ℝ) • Wᵀ - todaBOp W)ᵀ = todaExtendedB W ∧
      ⁅todaExtendedB W, W⁆ = ⁅todaBOp W, W⁆ := by
  obtain ⟨hH, hfd, _⟩ := erratum6_toda_repaired_flow hn hW
  exact ⟨hH, hfd, todaExtendedB_eq_grad_transpose_repaired hn hW, bracket_todaExtendedB_eq W⟩

end TodaBridgeCalculus

/-- The Toda Lax vector field is nonzero at `todaW0`. -/
theorem bracket_todaBOp_todaW0_ne_zero : ⁅todaBOp todaW0, todaW0⁆ ≠ 0 := by
  intro h; have h01 := congrFun (congrFun h 0) 1
  have hbr : ∀ X Y : Matrix (Fin 4) (Fin 4) ℝ, ⁅X, Y⁆ = X * Y - Y * X := fun _ _ ↦ rfl
  simp only [hbr, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four,
    todaBOp_apply, todaW0_apply] at h01
  norm_num at h01

end PeriodicToda

end Papers.arxiv_2112_13721

end
