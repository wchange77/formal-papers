module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Achleitner, Anton Arnold, Ansgar
   Jüngel, "Hypocoercivity for Linear ODEs and Strong Stability for Runge--Kutta Methods",
   arXiv:2310.19758, https://arxiv.org/abs/2310.19758. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19758.Hypocoercivity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Staircase Counterexample Matrix, HC-Index, and Appendix Inner Products

Formalizes the staircase matrix $\mathbf{L} \in \mathbb{R}^{N \times N}$ from Achleitner,
Arnold, and Jüngel (`arXiv:2310.19758`, `\eqref{L}`) and its Appendix properties
(`\eqref{kerL}`–`\eqref{Lp}`):
1. `staircaseMatrix`, `staircaseMatrixC`: $N \times N$ matrix with $-1$ on the superdiagonal,
   $+1$ on the subdiagonal, $-1$ at $(N - 1, N - 1)$, and $0$ elsewhere.
2. `hermitianPart_staircaseMatrixC`, `skewPart_staircaseMatrixC`,
   `staircaseMatrixC_isSemiDissipative`: Hermitian part
   $\mathbf{L}_H = -\mathbf{e}_{N-1}\mathbf{e}_{N-1}^T \le 0$ and skew-Hermitian tridiagonal
   part $\mathbf{L}_S$.
3. `staircaseMatrixC_hasHCIndex`, `staircaseMatrixC_hcIndex_eq`,
   `staircaseMatrixC_isAsymptoticallyStable`: for $N \ge 1$, $\mathbf{L}$ is semi-dissipative and
   asymptotically stable with maximal hypocoercivity index $m_{HC}(\mathbf{L}) = N - 1$.
4. `staircaseMatrixC_pow_basis_last`, `staircaseMatrixC_hermitianPart_inner_eq`,
   `staircaseMatrixC_pow_two_mul_add_one_zero_zero`: Appendix inner product identities
   `\eqref{I1_ij}` and `\eqref{Lp}` for $N = m + 1$.

## Source correspondence

* `RK-kreta_arXiv.tex`:
  - `\label{L}` -> `staircaseMatrix`, `staircaseMatrixC`, `staircaseMatrixC_hasHCIndex`,
    `staircaseMatrixC_hcIndex_eq`, `staircaseMatrixC_isAsymptoticallyStable`
  - `\label{kerL}` -> `hermitianPart_staircaseMatrixC`,
    `staircaseMatrixC_hermitianPart_mulVec_pow_eq_zero`,
    `staircaseMatrixC_hermitianPart_mulVec_pow_ne_zero`
  - `\label{I1_ij}` -> `staircaseMatrixC_hermitianPart_inner_eq`
  - `\label{Lp}` -> `staircaseMatrixC_pow_two_mul_add_one_zero_zero`
-/

public section

namespace Papers.arxiv_2310_19758

open scoped ComplexOrder Matrix

/-! ### 1. Definition and Hermitian / Skew-Hermitian Splitting -/

section Definitions

/-- The $N \times N$ staircase matrix $\mathbf{L} \in \mathbb{R}^{N \times N}$ from `\eqref{L}`. -/
@[expose] def staircaseMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i.1 + 1 = j.1 then -1
    else if j.1 + 1 = i.1 then 1
    else if i.1 + 1 = N ∧ j.1 + 1 = N then -1
    else 0

theorem staircaseMatrix_def (N : ℕ) :
    staircaseMatrix N =
      Matrix.of fun i j ↦
        if i.1 + 1 = j.1 then -1
        else if j.1 + 1 = i.1 then 1
        else if i.1 + 1 = N ∧ j.1 + 1 = N then -1
        else 0 := rfl

@[simp]
theorem staircaseMatrix_apply (N : ℕ) (i j : Fin N) :
    staircaseMatrix N i j =
      if i.1 + 1 = j.1 then -1
      else if j.1 + 1 = i.1 then 1
      else if i.1 + 1 = N ∧ j.1 + 1 = N then -1
      else 0 := rfl

/-- Complex-valued staircase matrix $\mathbf{L} \in \mathbb{C}^{N \times N}$. -/
@[expose] def staircaseMatrixC (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  (staircaseMatrix N).map Complex.ofReal

theorem staircaseMatrixC_def (N : ℕ) :
    staircaseMatrixC N = (staircaseMatrix N).map Complex.ofReal := rfl

@[simp]
theorem staircaseMatrixC_apply (N : ℕ) (i j : Fin N) :
    staircaseMatrixC N i j =
      if i.1 + 1 = j.1 then -1
      else if j.1 + 1 = i.1 then 1
      else if i.1 + 1 = N ∧ j.1 + 1 = N then -1
      else 0 := by
  simp only [staircaseMatrixC, Matrix.map_apply, staircaseMatrix_apply]
  split_ifs <;> simp

/-- Pure skew-symmetric tridiagonal matrix $\mathbf{L}_S \in \mathbb{C}^{N \times N}$. -/
@[expose] def skewTridiagMatrixC (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦
    if i.1 + 1 = j.1 then -1
    else if j.1 + 1 = i.1 then 1
    else 0

theorem skewTridiagMatrixC_def (N : ℕ) :
    skewTridiagMatrixC N =
      Matrix.of fun i j ↦
        if i.1 + 1 = j.1 then -1
        else if j.1 + 1 = i.1 then 1
        else 0 := rfl

@[simp]
theorem skewTridiagMatrixC_apply (N : ℕ) (i j : Fin N) :
    skewTridiagMatrixC N i j =
      if i.1 + 1 = j.1 then -1
      else if j.1 + 1 = i.1 then 1
      else 0 := rfl

/-- For $N \ge 1$, the Hermitian part of `staircaseMatrixC N` is
$-\mathbf{e}_{N-1}\mathbf{e}_{N-1}^T$. -/
theorem hermitianPart_staircaseMatrixC {N : ℕ} (hN : 1 ≤ N) :
    Matrix.hermitianPart (staircaseMatrixC N) =
      Matrix.single ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩
        ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ (-1) := by
  ext i j
  rw [Matrix.hermitianPart_def]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
    staircaseMatrixC_apply, Matrix.single_apply, Fin.ext_iff, smul_eq_mul]
  by_cases h1 : i.1 + 1 = j.1
  · simp only [eq_true h1, eq_false (by omega : ¬ j.1 + 1 = i.1),
      eq_false (by omega : ¬ (N - 1 = i.1 ∧ N - 1 = j.1)), ↓reduceIte]; simp
  · by_cases h2 : j.1 + 1 = i.1
    · simp only [eq_false h1, eq_true h2,
        eq_false (by omega : ¬ (N - 1 = i.1 ∧ N - 1 = j.1)), ↓reduceIte]; simp
    · by_cases hNij : i.1 + 1 = N ∧ j.1 + 1 = N
      · simp only [eq_false h1, eq_false h2, eq_true hNij,
          eq_true (⟨hNij.2, hNij.1⟩ : j.1 + 1 = N ∧ i.1 + 1 = N),
          eq_true (⟨by omega, by omega⟩ : N - 1 = i.1 ∧ N - 1 = j.1), ↓reduceIte]; simp; ring
      · simp only [eq_false h1, eq_false h2, eq_false hNij,
          eq_false (fun (h : j.1 + 1 = N ∧ i.1 + 1 = N) ↦ hNij ⟨h.2, h.1⟩),
          eq_false (by omega : ¬ (N - 1 = i.1 ∧ N - 1 = j.1)), ↓reduceIte]; simp

/-- The staircase matrix `staircaseMatrixC N` is semi-dissipative for every $N \in \mathbb{N}$. -/
theorem staircaseMatrixC_isSemiDissipative (N : ℕ) :
    IsSemiDissipative (staircaseMatrixC N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · change (-Matrix.hermitianPart (staircaseMatrixC 0)).PosSemidef
    rw [Subsingleton.elim (-Matrix.hermitianPart (staircaseMatrixC 0)) 0]
    exact Matrix.PosSemidef.zero
  · change (-Matrix.hermitianPart (staircaseMatrixC N)).PosSemidef
    rw [hermitianPart_staircaseMatrixC hN]
    let k : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩
    have hneg : -(Matrix.single k k (-1 : ℂ)) = Matrix.single k k (1 : ℂ) := by
      ext i j; simp only [Matrix.neg_apply, Matrix.single_apply]; split_ifs <;> ring
    rw [hneg]
    refine ⟨?_, fun x ↦ ?_⟩
    · ext i j; simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
      by_cases h : k = i ∧ k = j
      · rcases h with ⟨rfl, rfl⟩; simp
      · have h' : ¬ (k = j ∧ k = i) := fun ⟨hj, hi⟩ ↦ h ⟨hi, hj⟩
        simp only [eq_false h, eq_false h', ↓reduceIte, star_zero]
    · simp only [Finsupp.sum, Matrix.single_apply]
      rw [Finset.sum_eq_single k
            (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hi])
            (fun h ↦ by simp [Finsupp.notMem_support_iff.mp h]),
          Finset.sum_eq_single k (fun j _ hj ↦ by simp [Ne.symm hj])
            (fun h ↦ by simp [Finsupp.notMem_support_iff.mp h])]
      simp only [and_self, ↓reduceIte, mul_one]
      exact star_mul_self_nonneg (x k)

/-- The skew-Hermitian part of `staircaseMatrixC N` is `skewTridiagMatrixC N`. -/
theorem skewPart_staircaseMatrixC (N : ℕ) :
    skewPart (staircaseMatrixC N) = skewTridiagMatrixC N := by
  ext i j
  rw [skewPart_def]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
    staircaseMatrixC_apply, skewTridiagMatrixC_apply, smul_eq_mul]
  by_cases h1 : i.1 + 1 = j.1
  · simp only [eq_true h1, eq_false (by omega : ¬ j.1 + 1 = i.1), ↓reduceIte]; simp; ring
  · by_cases h2 : j.1 + 1 = i.1
    · simp only [eq_false h1, eq_true h2, ↓reduceIte]; simp; ring
    · by_cases hNij : i.1 + 1 = N ∧ j.1 + 1 = N
      · simp only [eq_false h1, eq_false h2, eq_true hNij,
          eq_true (⟨hNij.2, hNij.1⟩ : j.1 + 1 = N ∧ i.1 + 1 = N), ↓reduceIte]; simp
      · simp only [eq_false h1, eq_false h2, eq_false hNij,
          eq_false (fun (h : j.1 + 1 = N ∧ i.1 + 1 = N) ↦ hNij ⟨h.2, h.1⟩), ↓reduceIte]; simp

@[simp]
theorem skewPart_staircaseMatrixC_apply (N : ℕ) (i j : Fin N) :
    skewPart (staircaseMatrixC N) i j =
      if i.1 + 1 = j.1 then -1
      else if j.1 + 1 = i.1 then 1
      else 0 := by
  rw [skewPart_staircaseMatrixC, skewTridiagMatrixC_apply]

end Definitions

/-! ### 2. Basis Action, HC-Index $N - 1$, and Asymptotic Stability -/

section HCIndexAndStability

private def tridiagCornerC (N : ℕ) (c : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦
    if i.1 + 1 = j.1 then -1
    else if j.1 + 1 = i.1 then 1
    else if i.1 + 1 = N ∧ j.1 + 1 = N then c
    else 0

private lemma staircaseMatrixC_eq_tridiagCornerC (N : ℕ) :
    staircaseMatrixC N = tridiagCornerC N (-1) := by
  ext i j; simp [staircaseMatrixC_apply, tridiagCornerC]

private lemma skewTridiagMatrixC_eq_tridiagCornerC (N : ℕ) :
    skewTridiagMatrixC N = tridiagCornerC N 0 := by
  ext i j; simp only [skewTridiagMatrixC_apply, tridiagCornerC, Matrix.of_apply]; split_ifs <;> rfl

private def HasLeadingOneAt (N r : ℕ) (v : Fin N → ℂ) : Prop :=
  ∃ hr : r < N, v ⟨r, hr⟩ = 1 ∧ ∀ i : Fin N, r < i.1 → v i = 0

private lemma hasLeadingOneAt_single {N : ℕ} (j : Fin N) :
    HasLeadingOneAt N j.1 (Pi.single j 1) := by
  refine ⟨j.2, by simp, fun i hi ↦ ?_⟩
  have hne : i ≠ j := fun h ↦ by subst h; exact Nat.lt_irrefl _ hi
  simp [hne]

private lemma tridiagCornerC_mulVec_apply (N : ℕ) (c : ℂ) (v : Fin N → ℂ) (i : Fin N) :
    (tridiagCornerC N c *ᵥ v) i =
      (if hi : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0) -
        (if hi' : i.1 + 1 < N then v ⟨i.1 + 1, hi'⟩ else -c * v i) := by
  simp only [Matrix.mulVec, dotProduct, tridiagCornerC, Matrix.of_apply]
  have hsplit :
      (∑ j : Fin N,
        (if i.1 + 1 = j.1 then (-1 : ℂ) else if j.1 + 1 = i.1 then 1
          else if i.1 + 1 = N ∧ j.1 + 1 = N then c else 0) * v j) =
      (∑ j : Fin N, (if i.1 + 1 = j.1 then (-1 : ℂ) else 0) * v j) +
        (∑ j : Fin N, (if j.1 + 1 = i.1 then (1 : ℂ) else 0) * v j) +
        (∑ j : Fin N, (if i.1 + 1 = N ∧ j.1 + 1 = N then c else 0) * v j) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h1 : i.1 + 1 = j.1
    · simp only [eq_true h1, eq_false (by omega : ¬ j.1 + 1 = i.1),
        eq_false (by omega : ¬ (i.1 + 1 = N ∧ j.1 + 1 = N)), ↓reduceIte]; ring
    · by_cases h2 : j.1 + 1 = i.1
      · simp only [eq_false h1, eq_true h2,
          eq_false (by omega : ¬ (i.1 + 1 = N ∧ j.1 + 1 = N)), ↓reduceIte]; ring
      · simp only [eq_false h1, eq_false h2, ↓reduceIte]; split_ifs <;> ring
  have h1 : (∑ j : Fin N, (if i.1 + 1 = j.1 then (-1 : ℂ) else 0) * v j) =
      -(if hi' : i.1 + 1 < N then v ⟨i.1 + 1, hi'⟩ else 0) := by
    by_cases hi' : i.1 + 1 < N
    · have hc : ∀ j : Fin N, (i.1 + 1 = j.1) ↔ ⟨i.1 + 1, hi'⟩ = j :=
        fun j ↦ ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
      simp [hi', hc]
    · simp [hi', show ∀ j : Fin N, ¬ i.1 + 1 = j.1 from fun j h ↦ hi' (h ▸ j.2)]
  have h2 : (∑ j : Fin N, (if j.1 + 1 = i.1 then (1 : ℂ) else 0) * v j) =
      if hi : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0 := by
    by_cases hi : 0 < i.1
    · have hc : ∀ j : Fin N, (j.1 + 1 = i.1) ↔ ⟨i.1 - 1, by omega⟩ = j :=
        fun j ↦ ⟨fun h ↦ Fin.ext (by dsimp; omega),
          fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
      simp [hi, hc]
    · simp [hi, show ∀ j : Fin N, ¬ j.1 + 1 = i.1 from fun j h ↦ hi (by omega)]
  have h3 : (∑ j : Fin N, (if i.1 + 1 = N ∧ j.1 + 1 = N then c else 0) * v j) =
      if i.1 + 1 = N then c * v i else 0 := by
    by_cases hiN : i.1 + 1 = N
    · have hc : ∀ j : Fin N, (j.1 + 1 = N) ↔ i = j :=
        fun j ↦ ⟨fun h ↦ Fin.ext (by omega), fun h ↦ h ▸ hiN⟩
      simp [hiN, hc]
    · simp [hiN]
  rw [hsplit, h1, h2, h3]
  by_cases hi' : i.1 + 1 < N
  · simp [hi', show i.1 + 1 ≠ N by omega, sub_eq_add_neg, add_comm]
  · simp only [show i.1 + 1 = N by omega, lt_irrefl, ↓reduceDIte, ↓reduceIte, neg_zero, zero_add]
    ring

private lemma hasLeadingOneAt_tridiagCornerC_mulVec {N r : ℕ} {c : ℂ} {v : Fin N → ℂ}
    (hv : HasLeadingOneAt N r v) (hr1 : r + 1 < N) :
    HasLeadingOneAt N (r + 1) (tridiagCornerC N c *ᵥ v) := by
  rcases hv with ⟨hr, hv_one, hv_zero⟩
  refine ⟨hr1, ?_, fun i hi ↦ ?_⟩
  · rw [tridiagCornerC_mulVec_apply]
    split_ifs with h0 hr2
    · have hv1 : v ⟨(⟨r + 1, hr1⟩ : Fin N).1 - 1, by omega⟩ = 1 := hv_one
      rw [hv1, hv_zero ⟨r + 1 + 1, hr2⟩ (by dsimp only; omega), sub_zero]
    · have hv1 : v ⟨(⟨r + 1, hr1⟩ : Fin N).1 - 1, by omega⟩ = 1 := hv_one
      rw [hv1, hv_zero ⟨r + 1, hr1⟩ (by dsimp only; omega), mul_zero, sub_zero]
    · dsimp only at h0; omega
    · dsimp only at h0; omega
  · rw [tridiagCornerC_mulVec_apply]
    split_ifs with h0 hi'
    · rw [hv_zero ⟨i.1 - 1, by omega⟩ (by dsimp only; omega),
        hv_zero ⟨i.1 + 1, hi'⟩ (by dsimp only; omega), sub_zero]
    · rw [hv_zero ⟨i.1 - 1, by omega⟩ (by dsimp only; omega), hv_zero i (by omega), mul_zero,
        sub_self]
    · omega
    · omega

private lemma tridiagCornerC_pow_hasLeadingOneAt {N : ℕ} (c : ℂ) (j : Fin N) (k : ℕ)
    (hjk : j.1 + k < N) :
    HasLeadingOneAt N (j.1 + k) ((tridiagCornerC N c) ^ k *ᵥ Pi.single j 1) := by
  induction k with
  | zero => rw [pow_zero, Matrix.one_mulVec]; exact hasLeadingOneAt_single j
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    simpa [Nat.add_assoc] using hasLeadingOneAt_tridiagCornerC_mulVec (ih (by omega)) (by omega)

private lemma skewPart_conjTranspose_pow_mulVec (N k : ℕ) (v : Fin N → ℂ) :
    (skewPart (staircaseMatrixC N))ᴴ ^ k *ᵥ v =
      (-1 : ℂ) ^ k • ((skewTridiagMatrixC N) ^ k *ᵥ v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
      skewPart_conjTranspose, skewPart_staircaseMatrixC,
      Matrix.neg_mulVec, smul_neg, ← neg_smul, neg_eq_neg_one_mul, ← pow_succ',
      pow_succ' (skewTridiagMatrixC N), Matrix.mulVec_mulVec]

private lemma skewTridiagMatrixC_pow_last_eq_zero {N : ℕ} (hN : 1 ≤ N) (j : Fin N) {k : ℕ}
    (hk : k < N - 1 - j.1) :
    ((skewTridiagMatrixC N) ^ k *ᵥ Pi.single j 1) ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ = 0 := by
  rw [skewTridiagMatrixC_eq_tridiagCornerC]
  exact (tridiagCornerC_pow_hasLeadingOneAt 0 j k (by omega)).2.2
    ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ (by dsimp only; omega)

private lemma skewTridiagMatrixC_pow_last_eq_one {N : ℕ} (hN : 1 ≤ N) (j : Fin N) :
    ((skewTridiagMatrixC N) ^ (N - 1 - j.1) *ᵥ Pi.single j 1)
      ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ = 1 := by
  rw [skewTridiagMatrixC_eq_tridiagCornerC]
  obtain ⟨hjk, hone, _⟩ := tridiagCornerC_pow_hasLeadingOneAt 0 j (N - 1 - j.1) (by omega)
  have heq : (⟨j.1 + (N - 1 - j.1), hjk⟩ : Fin N) = ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ :=
    Fin.ext (by dsimp only; omega)
  rwa [heq] at hone

private lemma hermitianPart_staircaseMatrixC_mulVec {N : ℕ} (hN : 1 ≤ N) (w : Fin N → ℂ) :
    Matrix.hermitianPart (staircaseMatrixC N) *ᵥ w =
      Pi.single ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩
        (-w ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩) := by
  ext i; rw [hermitianPart_staircaseMatrixC hN]
  simp only [Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.single_apply]
  by_cases hi : i = ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩
  · subst hi; simp
  · simp [hi, Ne.symm hi]

private lemma re_star_mul_self_nonneg (z : ℂ) : 0 ≤ (star z * z).re := by
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

/-- For $N \ge 1$, `staircaseMatrixC N` has maximal HC-index $N - 1$ (`RK-kreta_arXiv.tex:189`). -/
theorem staircaseMatrixC_hasHCIndex {N : ℕ} (hN : 1 ≤ N) :
    HasHCIndex (staircaseMatrixC N) (N - 1) := by
  let L := staircaseMatrixC N
  let last : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩
  constructor
  · change (-hcOperator L (N - 1)).PosDef
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    have hherm : (-hcOperator L (N - 1)).IsHermitian := by
      change (-(∑ j ∈ Finset.range (N - 1 + 1),
        skewPart L ^ j * Matrix.hermitianPart L * (skewPart L)ᴴ ^ j))ᴴ = _
      rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_pow,
        Matrix.conjTranspose_pow, Matrix.conjTranspose_conjTranspose,
        (Matrix.isHermitian_hermitianPart L).eq, Matrix.mul_assoc]
    refine ⟨hherm, fun v hv0 ↦ ?_⟩
    let term : ℕ → ℂ := fun r ↦
      star (((skewPart L)ᴴ ^ r *ᵥ v) last) * (((skewPart L)ᴴ ^ r *ᵥ v) last)
    have hquad : star v ⬝ᵥ (-hcOperator L (N - 1) *ᵥ v) = ∑ r ∈ Finset.range N, term r := by
      change star v ⬝ᵥ (-(∑ r ∈ Finset.range (N - 1 + 1),
        skewPart L ^ r * Matrix.hermitianPart L * (skewPart L)ᴴ ^ r) *ᵥ v) = _
      rw [Nat.sub_add_cancel hN, ← Finset.sum_neg_distrib, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hterm :
          -(skewPart L ^ r * Matrix.hermitianPart L * (skewPart L)ᴴ ^ r) *ᵥ v =
            skewPart L ^ r *ᵥ
              (-Matrix.hermitianPart L *ᵥ ((skewPart L)ᴴ ^ r *ᵥ v)) := by
        simp only [Matrix.neg_mulVec, Matrix.mulVec_neg, ← Matrix.mulVec_mulVec]
      rw [hterm, Matrix.dotProduct_mulVec,
        ← Matrix.conjTranspose_conjTranspose (skewPart L), ← Matrix.conjTranspose_pow,
        ← Matrix.star_mulVec, Matrix.neg_mulVec, hermitianPart_staircaseMatrixC_mulVec hN]
      simp [dotProduct, Pi.single_apply, last, term]
    rw [hquad, RCLike.pos_iff]
    refine ⟨?_, ?_⟩
    · change 0 < (∑ r ∈ Finset.range N, term r).re
      rw [Complex.re_sum]
      have hnonneg : ∀ r ∈ Finset.range N, 0 ≤ (term r).re := fun r _ ↦ re_star_mul_self_nonneg _
      refine lt_of_le_of_ne (Finset.sum_nonneg hnonneg) fun heq ↦ hv0 ?_
      rw [eq_comm, Finset.sum_eq_zero_iff_of_nonneg hnonneg] at heq
      have hlast0 : ∀ r < N, ((skewTridiagMatrixC N) ^ r *ᵥ v) last = 0 := by
        intro r hr
        have hstar0 : term r = 0 :=
          Complex.ext (heq r (Finset.mem_range.mpr hr)) (by simp [term, Complex.mul_im, mul_comm])
        have hw0 : ((skewPart L)ᴴ ^ r *ᵥ v) last = 0 := by
          by_contra h; exact mul_ne_zero (star_ne_zero.mpr h) h hstar0
        rw [skewPart_conjTranspose_pow_mulVec, Pi.smul_apply, smul_eq_mul,
          mul_eq_zero] at hw0
        exact hw0.resolve_left (pow_ne_zero r (by norm_num))
      have hdown : ∀ k : ℕ, ∀ d : Fin N, N - 1 - d.1 ≤ k → v d = 0 := by
        intro k; induction k with
        | zero =>
          intro d hd; have hd_last : d = last := Fin.ext (by simp [last]; omega)
          subst hd_last; simpa using hlast0 0 hN
        | succ k ih =>
          intro d hd; let r := N - 1 - d.1
          have hv_sum : v = ∑ i : Fin N, v i • Pi.single i 1 := by
            ext x; simp [Finset.sum_apply, Pi.single_apply]
          have h0 := hlast0 r (by omega)
          rw [hv_sum, Matrix.mulVec_sum, Finset.sum_apply, Finset.sum_eq_single d] at h0
          · rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
              skewTridiagMatrixC_pow_last_eq_one hN d, mul_one] at h0; exact h0
          · intro i _ hne; rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
            rcases Nat.lt_trichotomy i.1 d.1 with hlt | heq | hgt
            · rw [skewTridiagMatrixC_pow_last_eq_zero hN i (by omega), mul_zero]
            · exact absurd (Fin.ext heq) hne
            · rw [ih i (by omega), zero_mul]
          · intro hmem; exact absurd (Finset.mem_univ d) hmem
      ext d; exact hdown (N - 1) d (by omega)
    · change (∑ r ∈ Finset.range N, term r).im = 0; rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun r _ ↦ by simp [term, Complex.mul_im, mul_comm]
  · intro k hk hle
    change (-hcOperator L k).PosDef at hle
    rw [Matrix.posDef_iff_dotProduct_mulVec] at hle
    let e0 : Fin N → ℂ := Pi.single ⟨0, hN⟩ 1
    have he0 : e0 ≠ 0 := fun h ↦ by have := congrFun h ⟨0, hN⟩; simp [e0] at this
    have hzero : star e0 ⬝ᵥ (-hcOperator L k *ᵥ e0) = 0 := by
      change star e0 ⬝ᵥ (-(∑ r ∈ Finset.range (k + 1),
        skewPart L ^ r * Matrix.hermitianPart L * (skewPart L)ᴴ ^ r) *ᵥ e0) = 0
      rw [← Finset.sum_neg_distrib, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hlast0 : ((skewPart L)ᴴ ^ r *ᵥ e0) last = 0 := by
        rw [skewPart_conjTranspose_pow_mulVec, Pi.smul_apply, smul_eq_mul,
          skewTridiagMatrixC_pow_last_eq_zero hN ⟨0, hN⟩ (by simp; omega), mul_zero]
      have hterm :
          -(skewPart L ^ r * Matrix.hermitianPart L * (skewPart L)ᴴ ^ r) *ᵥ e0 = 0 := by
        rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          hermitianPart_staircaseMatrixC_mulVec hN, hlast0, neg_zero, Pi.single_zero,
          Matrix.mulVec_zero, neg_zero]
      rw [hterm, dotProduct_zero]
    exact lt_irrefl 0 (hzero ▸ hle.2 he0)

/-- Exact value $m_{HC}(\mathbf{L}) = N - 1$ for $N \ge 1$. -/
theorem staircaseMatrixC_hcIndex_eq {N : ℕ} (hN : 1 ≤ N) : hcIndex (staircaseMatrixC N) = N - 1 :=
  (staircaseMatrixC_hasHCIndex hN).hcIndex_eq

/-- For $N \ge 1$, `staircaseMatrixC N` is asymptotically stable (`RK-kreta_arXiv.tex:189`). -/
theorem staircaseMatrixC_isAsymptoticallyStable {N : ℕ} (hN : 1 ≤ N) :
    IsAsymptoticallyStable (staircaseMatrixC N) :=
  (staircaseMatrixC_isSemiDissipative N).isAsymptoticallyStable_of_hasHCIndexLe
    (staircaseMatrixC_hasHCIndex hN).1

end HCIndexAndStability

/-! ### 3. Appendix Kernel and Inner Product Formulas -/

section AppendixInnerProducts

private lemma single_last_dotProduct {N : ℕ} (hN : 1 ≤ N) (u w : Fin N → ℂ) :
    star u ⬝ᵥ (Pi.single ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩
      (-w ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩)) =
      -(star (u ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩) *
        w ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩) := by
  simp [dotProduct, Pi.single_apply]

/-- For $N = m + 1$ and $j : \mathrm{Fin}\,(m + 1)$, $(\mathbf{L}^{m-j} e_j)_m = 1$ and
$(\mathbf{L}^k e_j)_m = 0$ for $k < m - j$. -/
theorem staircaseMatrixC_pow_basis_last (m : ℕ) (j : Fin (m + 1)) :
    ((staircaseMatrixC (m + 1)) ^ (m - j.1) *ᵥ Pi.single j 1) ⟨m, Nat.lt_succ_self m⟩ = 1 ∧
      ∀ k < m - j.1,
        ((staircaseMatrixC (m + 1)) ^ k *ᵥ Pi.single j 1) ⟨m, Nat.lt_succ_self m⟩ = 0 := by
  rw [staircaseMatrixC_eq_tridiagCornerC]
  refine ⟨?_, fun k hk ↦ ?_⟩
  · obtain ⟨hjk, hone, _⟩ := tridiagCornerC_pow_hasLeadingOneAt (-1) j (m - j.1) (by omega)
    have heq : (⟨j.1 + (m - j.1), hjk⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ :=
      Fin.ext (by dsimp only; omega)
    rwa [heq] at hone
  · exact (tridiagCornerC_pow_hasLeadingOneAt (-1) j k (by omega)).2.2
      ⟨m, Nat.lt_succ_self m⟩ (by dsimp only; omega)

/-- Kernel propagation `\eqref{kerL}`: for $k < m - j$, $\mathbf{L}_H \mathbf{L}^k e_j = 0$. -/
theorem staircaseMatrixC_hermitianPart_mulVec_pow_eq_zero (m : ℕ) (j : Fin (m + 1)) {k : ℕ}
    (hk : k < m - j.1) :
    Matrix.hermitianPart (staircaseMatrixC (m + 1)) *ᵥ
      ((staircaseMatrixC (m + 1)) ^ k *ᵥ Pi.single j 1) = 0 := by
  rw [hermitianPart_staircaseMatrixC_mulVec (Nat.succ_pos m)]
  simp [(staircaseMatrixC_pow_basis_last m j).2 k hk]

/-- Non-vanishing at threshold `\eqref{kerL}`: $\mathbf{L}_H \mathbf{L}^{m - j} e_j \ne 0$. -/
theorem staircaseMatrixC_hermitianPart_mulVec_pow_ne_zero (m : ℕ) (j : Fin (m + 1)) :
    Matrix.hermitianPart (staircaseMatrixC (m + 1)) *ᵥ
      ((staircaseMatrixC (m + 1)) ^ (m - j.1) *ᵥ Pi.single j 1) ≠ 0 := by
  intro h0; have hi := congrFun h0 ⟨m, Nat.lt_succ_self m⟩
  rw [hermitianPart_staircaseMatrixC_mulVec (Nat.succ_pos m)] at hi
  simp [(staircaseMatrixC_pow_basis_last m j).1] at hi

private lemma staircaseMatrixC_hermitianPart_inner_formula (m : ℕ) (i j : Fin (m + 1)) (k r : ℕ) :
    star (Pi.single i 1) ⬝ᵥ
      (((staircaseMatrixC (m + 1))ᴴ ^ k *
        Matrix.hermitianPart (staircaseMatrixC (m + 1)) *
        (staircaseMatrixC (m + 1)) ^ r) *ᵥ Pi.single j 1) =
    -(star (((staircaseMatrixC (m + 1)) ^ k *ᵥ Pi.single i 1) ⟨m, Nat.lt_succ_self m⟩) *
      ((staircaseMatrixC (m + 1)) ^ r *ᵥ Pi.single j 1) ⟨m, Nat.lt_succ_self m⟩) := by
  let L := staircaseMatrixC (m + 1)
  have hmul : (Lᴴ ^ k * Matrix.hermitianPart L * L ^ r) *ᵥ Pi.single j 1 =
      Lᴴ ^ k *ᵥ (Matrix.hermitianPart L *ᵥ (L ^ r *ᵥ Pi.single j 1)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hmul, Matrix.dotProduct_mulVec, ← Matrix.conjTranspose_pow, ← Matrix.star_mulVec,
    hermitianPart_staircaseMatrixC_mulVec (Nat.succ_pos m),
    single_last_dotProduct (Nat.succ_pos m)]; rfl

/-- Appendix leading inner product identity `\eqref{I1_ij}`:
$\langle e_i, (\mathbf{L}^*)^{m - i} \mathbf{L}_H \mathbf{L}^{m - j} e_j \rangle = -1$. -/
theorem staircaseMatrixC_hermitianPart_inner_eq (m : ℕ) (i j : Fin (m + 1)) :
    star (Pi.single i 1) ⬝ᵥ
      (((staircaseMatrixC (m + 1))ᴴ ^ (m - i.1) *
        Matrix.hermitianPart (staircaseMatrixC (m + 1)) *
        (staircaseMatrixC (m + 1)) ^ (m - j.1)) *ᵥ Pi.single j 1) = -1 := by
  rw [staircaseMatrixC_hermitianPart_inner_formula,
    (staircaseMatrixC_pow_basis_last m i).1, (staircaseMatrixC_pow_basis_last m j).1]; simp

/-- Vanishing of sub-leading inner products in `\eqref{I1_ij}` when $k < m - i$ or $r < m - j$. -/
theorem staircaseMatrixC_hermitianPart_inner_eq_zero_of_lt (m : ℕ) (i j : Fin (m + 1))
    {k r : ℕ} (hkr : k < m - i.1 ∨ r < m - j.1) :
    star (Pi.single i 1) ⬝ᵥ
      (((staircaseMatrixC (m + 1))ᴴ ^ k *
        Matrix.hermitianPart (staircaseMatrixC (m + 1)) *
        (staircaseMatrixC (m + 1)) ^ r) *ᵥ Pi.single j 1) = 0 := by
  rw [staircaseMatrixC_hermitianPart_inner_formula]
  rcases hkr with hk | hr
  · rw [(staircaseMatrixC_pow_basis_last m i).2 k hk]; simp
  · rw [(staircaseMatrixC_pow_basis_last m j).2 r hr]; simp

private lemma star_staircaseMatrixC_pow_mulVec_single (N k : ℕ) (j : Fin N) :
    star ((staircaseMatrixC N) ^ k *ᵥ Pi.single j 1) =
      (staircaseMatrixC N) ^ k *ᵥ Pi.single j 1 := by
  induction k with
  | zero =>
    ext i; simp only [pow_zero, Matrix.one_mulVec, Pi.star_apply, Pi.single_apply]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]; ext i
    change star (∑ r : Fin N,
      staircaseMatrixC N i r * ((staircaseMatrixC N) ^ k *ᵥ Pi.single j 1) r) = _
    rw [star_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hstar : star (staircaseMatrixC N i r) = staircaseMatrixC N i r := by
      simp only [staircaseMatrixC_apply]; split_ifs <;> simp
    rw [star_mul', hstar, ← Pi.star_apply, ih]

/-- Appendix $(0, 0)$ correction identity `\eqref{Lp}`: for even $m \in \mathbb{N}$ and
$N = m + 1$, $\langle e_0, ((\mathbf{L}^*)^{2m+1} + \mathbf{L}^{2m+1}) e_0 \rangle = -2$. -/
theorem staircaseMatrixC_pow_two_mul_add_one_zero_zero {m : ℕ} (hm : Even m) :
    star (Pi.single 0 1) ⬝ᵥ
      (((staircaseMatrixC (m + 1))ᴴ ^ (2 * m + 1) +
        (staircaseMatrixC (m + 1)) ^ (2 * m + 1)) *ᵥ Pi.single 0 1) = -2 := by
  let L := staircaseMatrixC (m + 1)
  let e0 : Fin (m + 1) → ℂ := Pi.single 0 1
  have hpow_eq : ∀ k ≤ m, L ^ k *ᵥ e0 = (skewTridiagMatrixC (m + 1)) ^ k *ᵥ e0 := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < m := Nat.lt_of_succ_le hk
      calc
        L ^ (k + 1) *ᵥ e0 = (Matrix.hermitianPart L + skewPart L) *ᵥ (L ^ k *ᵥ e0) := by
            rw [pow_succ', ← Matrix.mulVec_mulVec, hermitianPart_add_skewPart]
        _ = skewTridiagMatrixC (m + 1) ^ (k + 1) *ᵥ e0 := by
            rw [Matrix.add_mulVec,
              staircaseMatrixC_hermitianPart_mulVec_pow_eq_zero m 0 (by simp; omega), zero_add,
              skewPart_staircaseMatrixC, ih hk_lt.le, pow_succ', Matrix.mulVec_mulVec]
  have hconj_pow_eq : ∀ k ≤ m, Lᴴ ^ k *ᵥ e0 = (-1 : ℂ) ^ k • (L ^ k *ᵥ e0) := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < m := Nat.lt_of_succ_le hk
      have hL_conj : Lᴴ = Matrix.hermitianPart L - skewPart L := by
        have h2 := congrArg Matrix.conjTranspose (hermitianPart_add_skewPart L)
        rw [Matrix.conjTranspose_add, (Matrix.isHermitian_hermitianPart L).eq,
          skewPart_conjTranspose] at h2
        rw [← h2, sub_eq_add_neg]
      calc
        Lᴴ ^ (k + 1) *ᵥ e0 = (-1 : ℂ) ^ k • (Lᴴ *ᵥ (L ^ k *ᵥ e0)) := by
            rw [pow_succ', ← Matrix.mulVec_mulVec, ih hk_lt.le, Matrix.mulVec_smul]
        _ = (-1 : ℂ) ^ k • (-(skewTridiagMatrixC (m + 1) *ᵥ (L ^ k *ᵥ e0))) := by
            rw [hL_conj, Matrix.sub_mulVec,
              staircaseMatrixC_hermitianPart_mulVec_pow_eq_zero m 0 (by simp; omega), zero_sub,
              skewPart_staircaseMatrixC]
        _ = (-1 : ℂ) ^ (k + 1) • (L ^ (k + 1) *ᵥ e0) := by
            rw [hpow_eq k hk_lt.le, Matrix.mulVec_mulVec, ← pow_succ' (skewTridiagMatrixC (m + 1)),
              ← hpow_eq (k + 1) hk, smul_neg, ← neg_smul, neg_eq_neg_one_mul, ← pow_succ']
  let y := L ^ m *ᵥ e0
  have hy_conj : Lᴴ ^ m *ᵥ e0 = y := by rw [hconj_pow_eq m le_rfl, hm.neg_one_pow, one_smul]
  have hy_star : star y = y := star_staircaseMatrixC_pow_mulVec_single (m + 1) m 0
  have hskew0 : star y ⬝ᵥ (skewTridiagMatrixC (m + 1) *ᵥ y) = 0 := by
    have hT : (skewTridiagMatrixC (m + 1)) ᵀ = -skewTridiagMatrixC (m + 1) := by
      ext a b; simp only [Matrix.transpose_apply, Matrix.neg_apply, skewTridiagMatrixC_apply]
      by_cases h1 : b.1 + 1 = a.1
      · simp [h1, show ¬ a.1 + 1 = b.1 by omega]
      · by_cases h2 : a.1 + 1 = b.1 <;> simp [h1, h2]
    have hneg : star y ⬝ᵥ (skewTridiagMatrixC (m + 1) *ᵥ y) =
        -(star y ⬝ᵥ (skewTridiagMatrixC (m + 1) *ᵥ y)) := by
      calc
        star y ⬝ᵥ (skewTridiagMatrixC (m + 1) *ᵥ y)
            = y ⬝ᵥ ((skewTridiagMatrixC (m + 1)) ᵀ *ᵥ y) := by
              rw [Matrix.dotProduct_mulVec, hy_star, dotProduct_comm, ← Matrix.mulVec_transpose]
        _ = -(star y ⬝ᵥ (skewTridiagMatrixC (m + 1) *ᵥ y)) := by
              rw [hT, Matrix.neg_mulVec, dotProduct_neg, hy_star]
    exact (mul_eq_zero.mp (by linear_combination hneg :
      (2 : ℂ) * (star y ⬝ᵥ (skewTridiagMatrixC (m + 1) *ᵥ y)) = 0)).resolve_left (by norm_num)
  have hherm_neg1 : star y ⬝ᵥ (Matrix.hermitianPart L *ᵥ y) = -1 := by
    rw [hermitianPart_staircaseMatrixC_mulVec (Nat.succ_pos m),
      single_last_dotProduct (Nat.succ_pos m)]
    have h1 : (L ^ m *ᵥ e0) ⟨m.succ - 1, Nat.sub_lt (Nat.succ_pos m) Nat.zero_lt_one⟩ = 1 := by
      simpa [L, e0] using (staircaseMatrixC_pow_basis_last m 0).1
    dsimp only [y]
    rw [h1]
    simp
  have hsingle : star e0 ⬝ᵥ (L ^ (2 * m + 1) *ᵥ e0) = -1 := by
    have hpow2 : L ^ (2 * m + 1) *ᵥ e0 = L ^ m *ᵥ (L *ᵥ y) := by
      rw [show 2 * m + 1 = m + (1 + m) by omega, pow_add, pow_add, pow_one,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hL_split : L *ᵥ y = Matrix.hermitianPart L *ᵥ y + skewPart L *ᵥ y := by
      rw [← Matrix.add_mulVec, hermitianPart_add_skewPart]
    rw [hpow2, Matrix.dotProduct_mulVec, ← Matrix.conjTranspose_conjTranspose L,
      ← Matrix.conjTranspose_pow, ← Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
      hy_conj, hL_split, dotProduct_add, skewPart_staircaseMatrixC,
      hherm_neg1, hskew0, add_zero]
  have hconj_single : star e0 ⬝ᵥ (Lᴴ ^ (2 * m + 1) *ᵥ e0) = -1 := by
    have he0_star : star e0 = e0 := by simp [e0]
    rw [Matrix.dotProduct_mulVec, ← Matrix.conjTranspose_pow, ← Matrix.star_mulVec,
      star_staircaseMatrixC_pow_mulVec_single, dotProduct_comm, ← he0_star, hsingle]
  rw [Matrix.add_mulVec, dotProduct_add, hconj_single, hsingle]
  ring

end AppendixInnerProducts

end Papers.arxiv_2310_19758
