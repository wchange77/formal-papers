module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuancheng Luo, "Gauss Circle Lattices with
   Geometric Convolutions for Synthesizing High Dimensional Image-Source Room Impulse
   Responses", arXiv:2606.04358, https://arxiv.org/abs/2606.04358. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04358.GaussCircle
public import Papers.arxiv_2606_04358.BoundsAndExtrema
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real


/-!
# Image-Source Room Transfer Function, Slice Recurrences, and Area Memoization

Formalization of the image-source room transfer function (`EQ:RTF`), reflection weight factors
(`EQ:IS_GCP_MEMO_WT`), unweighted image-source slice recurrences (`EQ:IS_GCP`), and area-indexed
memoization (`EQ:IS_GCP_COUNT_MEMO`) from Section 2 (`\label{SEC:GCP}`, `\label{SEC:ISM_GCP}`)
of Yuancheng Luo, *Gauss Circle Lattices with Geometric Convolutions for Synthesizing High
Dimensional Image-Source Room Impulse Responses* (`arXiv:2606.04358v2`).

## Main declarations

- `posWallCount`, `negWallCount`, `reflWeight1D`, `reflWeight`: wall-reflection bounce exponents
  $\lvert \lfloor (m + 1)/2 \rfloor \rvert$, $\lvert \lfloor (1 - m)/2 \rfloor \rvert$, exact
  parity evaluations, and 1D/ND complex reflection weights (`EQ:RTF`, `EQ:IS_GCP_MEMO_WT`).
- `distAtten`, `ismBall`, `ismCount`, `roomTransferFunction`, `roomTransferFunction_eq_sum_init`:
  spherical distance attenuation $A(\boldsymbol{\nu}) = d^{-(N-1)/2}$, finite image-source ball,
  unweighted lattice count $S(k, N)$, room transfer function $H(\omega)$, and coordinate slice
  decomposition (`EQ:RTF`).
- `ismCount_zero_dim`, `ismCount_one`, `ismCount_succ`, `ismCount_eq_tsum`,
  `ismCount_unitOrthotopeRoom`: base cases, finite and infinite-sum slice recurrences (`EQ:IS_GCP`),
  and specialization to `gcpCount`.
- `ismArea`, `ismArea_zero_dim`, `ismArea_one`, `ismArea_succ`, `ismArea_eq_ismCount_sqrt`,
  `ismCount_eq_ismArea_sq`, `ismArea_unitOrthotopeRoom`: area-indexed recurrence $\hat{S}(q, N)$
  (`EQ:IS_GCP_COUNT_MEMO`) and exact equivalence with `ismCount R (Real.sqrt q)`.
- `ismCount_fig4Room_zero`, `one_le_ismCount_fig4Room_two`, `roomTransferFunction_fig4Room_re_pos`:
  concrete non-vacuity checks on `fig4Room`.

## Source correspondence

- `luo_lattice_sub_camera_2.tex` (`arXiv:2606.04358v2`):
  - `EQ:RTF`, `EQ:IS_GCP_MEMO_WT`: `posWallCount`, `negWallCount`, `reflWeight1D`, `reflWeight`,
    `distAtten`, `roomTransferFunction`, `roomTransferFunction_eq_sum_init`
  - `EQ:IS_GCP`: `ismBall`, `ismCount`, `ismCount_zero_dim`, `ismCount_one`, `ismCount_succ`,
    `ismCount_eq_tsum`, `ismCount_unitOrthotopeRoom`
  - `EQ:IS_GCP_COUNT_MEMO`: `ismArea`, `ismArea_zero_dim`, `ismArea_one`, `ismArea_succ`,
    `ismArea_eq_ismCount_sqrt`, `ismCount_eq_ismArea_sq`, `ismArea_unitOrthotopeRoom`
  - `FIG:FORWARD_INVERSE_GCP`: `ismCount_fig4Room_zero`, `one_le_ismCount_fig4Room_two`,
    `roomTransferFunction_fig4Room_re_pos`
-/

@[expose] public section

namespace Papers.arxiv_2606_04358

open scoped BigOperators

/-! ### Wall-Reflection Exponents and Weights -/

section WallReflectionWeights

/-- Number of positive-wall reflections along one axis for image-source coordinate `m`:
$\lvert \lfloor (m + 1) / 2 \rfloor \rvert$. -/
noncomputable def posWallCount (m : ℤ) : ℕ :=
  (Int.floor (((m + 1 : ℤ) : ℝ) / 2)).natAbs

lemma posWallCount_def (m : ℤ) :
    posWallCount m = (Int.floor (((m + 1 : ℤ) : ℝ) / 2)).natAbs := rfl

/-- Number of negative-wall reflections along one axis for image-source coordinate `m`:
$\lvert \lfloor (1 - m) / 2 \rfloor \rvert$. -/
noncomputable def negWallCount (m : ℤ) : ℕ :=
  (Int.floor (((1 - m : ℤ) : ℝ) / 2)).natAbs

lemma negWallCount_def (m : ℤ) :
    negWallCount m = (Int.floor (((1 - m : ℤ) : ℝ) / 2)).natAbs := rfl

private lemma floor_half_eq {a z : ℤ} (h1 : 2 * z ≤ a) (h2 : a < 2 * z + 2) :
    Int.floor ((a : ℝ) / 2) = z := by
  rw [Int.floor_eq_iff]
  have h1r : (2 * z : ℝ) ≤ (a : ℝ) := by exact_mod_cast h1
  have h2r : (a : ℝ) < (2 * z + 2 : ℝ) := by exact_mod_cast h2
  constructor <;> linarith

@[simp] theorem posWallCount_zero : posWallCount 0 = 0 := by
  rw [posWallCount_def, floor_half_eq (z := 0) (by omega) (by omega)]
  rfl

/-- Symmetrization identity relating negative-wall and positive-wall bounce counts:
`negWallCount m = posWallCount (-m)`. -/
theorem negWallCount_eq_posWallCount_neg (m : ℤ) : negWallCount m = posWallCount (-m) := by
  rw [negWallCount_def, posWallCount_def, show (1 - m : ℤ) = -m + 1 by omega]

@[simp] theorem negWallCount_zero : negWallCount 0 = 0 := by
  simp [negWallCount_eq_posWallCount_neg]

/-- Positive-wall reflection count at an even nonnegative index `2 * k`. -/
theorem posWallCount_two_mul (k : ℕ) : posWallCount (2 * (k : ℤ)) = k := by
  rw [posWallCount_def, floor_half_eq (z := (k : ℤ)) (by omega) (by omega), Int.natAbs_natCast]

/-- Positive-wall reflection count at an odd nonnegative index `2 * k + 1`. -/
theorem posWallCount_two_mul_add_one (k : ℕ) : posWallCount (2 * (k : ℤ) + 1) = k + 1 := by
  rw [posWallCount_def, floor_half_eq (z := (k : ℤ) + 1) (by omega) (by omega)]
  exact Int.natAbs_natCast (k + 1)

/-- Positive-wall reflection count at an even nonpositive index `-(2 * k)`. -/
theorem posWallCount_neg_two_mul (k : ℕ) : posWallCount (-(2 * (k : ℤ))) = k := by
  rw [posWallCount_def, floor_half_eq (z := -(k : ℤ)) (by omega) (by omega)]
  simp

/-- Positive-wall reflection count at an odd negative index `-(2 * k + 1)`. -/
theorem posWallCount_neg_two_mul_add_one (k : ℕ) : posWallCount (-(2 * (k : ℤ) + 1)) = k := by
  rw [posWallCount_def, floor_half_eq (z := -(k : ℤ)) (by omega) (by omega)]
  simp

/-- Negative-wall reflection count at an even nonnegative index `2 * k`. -/
theorem negWallCount_two_mul (k : ℕ) : negWallCount (2 * (k : ℤ)) = k := by
  rw [negWallCount_eq_posWallCount_neg, posWallCount_neg_two_mul]

/-- Negative-wall reflection count at an odd nonnegative index `2 * k + 1`. -/
theorem negWallCount_two_mul_add_one (k : ℕ) : negWallCount (2 * (k : ℤ) + 1) = k := by
  rw [negWallCount_eq_posWallCount_neg, posWallCount_neg_two_mul_add_one]

/-- Negative-wall reflection count at an even nonpositive index `-(2 * k)`. -/
theorem negWallCount_neg_two_mul (k : ℕ) : negWallCount (-(2 * (k : ℤ))) = k := by
  rw [negWallCount_eq_posWallCount_neg, neg_neg, posWallCount_two_mul]

/-- Negative-wall reflection count at an odd negative index `-(2 * k + 1)`. -/
theorem negWallCount_neg_two_mul_add_one (k : ℕ) :
    negWallCount (-(2 * (k : ℤ) + 1)) = k + 1 := by
  rw [negWallCount_eq_posWallCount_neg, neg_neg, posWallCount_two_mul_add_one]

/-- Total axial wall-reflection count equals `m.natAbs`. -/
theorem posWallCount_add_negWallCount (m : ℤ) :
    posWallCount m + negWallCount m = m.natAbs := by
  rcases Int.natAbs_eq m with hm | hm <;>
    rcases Nat.even_or_odd' m.natAbs with ⟨k, hk | hk⟩
  · rw [hm, hk, Nat.cast_mul, Nat.cast_ofNat, posWallCount_two_mul, negWallCount_two_mul]
    omega
  · rw [hm, hk, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      posWallCount_two_mul_add_one, negWallCount_two_mul_add_one]
    omega
  · rw [hm, hk, Nat.cast_mul, Nat.cast_ofNat, posWallCount_neg_two_mul,
      negWallCount_neg_two_mul]
    omega
  · rw [hm, hk, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      posWallCount_neg_two_mul_add_one, negWallCount_neg_two_mul_add_one]
    omega

/-- One-dimensional wall-reflection weight
$W(m, n) = \Gamma_+^{\lvert \lfloor (m + 1)/2 \rfloor \rvert}
\Gamma_-^{\lvert \lfloor (1 - m)/2 \rfloor \rvert}$. -/
noncomputable def reflWeight1D (γPos γNeg : ℂ) (m : ℤ) : ℂ :=
  γPos ^ posWallCount m * γNeg ^ negWallCount m

lemma reflWeight1D_def (γPos γNeg : ℂ) (m : ℤ) :
    reflWeight1D γPos γNeg m = γPos ^ posWallCount m * γNeg ^ negWallCount m := rfl

@[simp] theorem reflWeight1D_zero (γPos γNeg : ℂ) : reflWeight1D γPos γNeg 0 = 1 := by
  simp [reflWeight1D_def]

@[simp] theorem reflWeight1D_ones (m : ℤ) : reflWeight1D 1 1 m = 1 := by
  simp [reflWeight1D_def]

/-- Real reflection coefficients yield real coerced `reflWeight1D`. -/
theorem reflWeight1D_ofReal (γPos γNeg : ℝ) (m : ℤ) :
    reflWeight1D (γPos : ℂ) (γNeg : ℂ) m =
      ((γPos ^ posWallCount m * γNeg ^ negWallCount m : ℝ) : ℂ) := by
  rw [reflWeight1D_def]; push_cast; rfl

/-- Nonnegative real reflection coefficients give a nonnegative real 1D reflection weight. -/
theorem reflWeight1D_nonneg {γPos γNeg : ℝ} (hPos : 0 ≤ γPos) (hNeg : 0 ≤ γNeg) (m : ℤ) :
    0 ≤ (reflWeight1D (γPos : ℂ) (γNeg : ℂ) m).re ∧
      (reflWeight1D (γPos : ℂ) (γNeg : ℂ) m).im = 0 := by
  rw [reflWeight1D_ofReal]
  exact ⟨mul_nonneg (pow_nonneg hPos _) (pow_nonneg hNeg _), rfl⟩

/-- Parity evaluation of `reflWeight1D` at `2 * k` (`k : ℕ`). -/
theorem reflWeight1D_two_mul (γPos γNeg : ℂ) (k : ℕ) :
    reflWeight1D γPos γNeg (2 * (k : ℤ)) = (γPos * γNeg) ^ k := by
  rw [reflWeight1D_def, posWallCount_two_mul, negWallCount_two_mul, mul_pow]

/-- Parity evaluation of `reflWeight1D` at `2 * k + 1` (`k : ℕ`). -/
theorem reflWeight1D_two_mul_add_one (γPos γNeg : ℂ) (k : ℕ) :
    reflWeight1D γPos γNeg (2 * (k : ℤ) + 1) = (γPos * γNeg) ^ k * γPos := by
  rw [reflWeight1D_def, posWallCount_two_mul_add_one, negWallCount_two_mul_add_one,
    pow_succ, mul_pow]
  ring

/-- Parity evaluation of `reflWeight1D` at `-(2 * k)` (`k : ℕ`). -/
theorem reflWeight1D_neg_two_mul (γPos γNeg : ℂ) (k : ℕ) :
    reflWeight1D γPos γNeg (-(2 * (k : ℤ))) = (γPos * γNeg) ^ k := by
  rw [reflWeight1D_def, posWallCount_neg_two_mul, negWallCount_neg_two_mul, mul_pow]

/-- Parity evaluation of `reflWeight1D` at `-(2 * k + 1)` (`k : ℕ`). -/
theorem reflWeight1D_neg_two_mul_add_one (γPos γNeg : ℂ) (k : ℕ) :
    reflWeight1D γPos γNeg (-(2 * (k : ℤ) + 1)) = (γPos * γNeg) ^ k * γNeg := by
  rw [reflWeight1D_def, posWallCount_neg_two_mul_add_one, negWallCount_neg_two_mul_add_one,
    pow_succ, mul_pow]
  ring

/-- $N$-dimensional image-source wall-reflection weight $R(\omega, \boldsymbol{\nu}) =
\prod_{n=0}^{N-1} W(\nu_n, n)$. -/
noncomputable def reflWeight {N : ℕ} (γPos γNeg : Fin N → ℂ) (ν : Fin N → ℤ) : ℂ :=
  ∏ n : Fin N, reflWeight1D (γPos n) (γNeg n) (ν n)

lemma reflWeight_def {N : ℕ} (γPos γNeg : Fin N → ℂ) (ν : Fin N → ℤ) :
    reflWeight γPos γNeg ν = ∏ n : Fin N, reflWeight1D (γPos n) (γNeg n) (ν n) := rfl

@[simp] theorem reflWeight_zero_dim (γPos γNeg : Fin 0 → ℂ) (ν : Fin 0 → ℤ) :
    reflWeight γPos γNeg ν = 1 := by
  simp [reflWeight_def]

/-- Product splitting of `reflWeight` along `Fin.snoc` into prefix coordinates and the final
axis `Fin.last N`. -/
theorem reflWeight_snoc {N : ℕ} (γPos γNeg : Fin (N + 1) → ℂ) (ν' : Fin N → ℤ) (m : ℤ) :
    reflWeight γPos γNeg (Fin.snoc ν' m) =
      reflWeight (Fin.init γPos) (Fin.init γNeg) ν' *
        reflWeight1D (γPos (Fin.last N)) (γNeg (Fin.last N)) m := by
  rw [reflWeight_def, reflWeight_def, Fin.prod_univ_castSucc]
  simp [Fin.init_def]

@[simp] theorem reflWeight_zero {N : ℕ} (γPos γNeg : Fin N → ℂ) :
    reflWeight γPos γNeg 0 = 1 := by
  simp [reflWeight_def]

@[simp] theorem reflWeight_ones {N : ℕ} (ν : Fin N → ℤ) :
    reflWeight (fun _ ↦ 1) (fun _ ↦ 1) ν = 1 := by
  simp [reflWeight_def]

/-- Nonnegative real reflection coefficients give a nonnegative real ND reflection weight. -/
theorem reflWeight_nonneg {N : ℕ} {γPos γNeg : Fin N → ℝ} (hPos : ∀ n, 0 ≤ γPos n)
    (hNeg : ∀ n, 0 ≤ γNeg n) (ν : Fin N → ℤ) :
    0 ≤ (reflWeight (fun n ↦ (γPos n : ℂ)) (fun n ↦ (γNeg n : ℂ)) ν).re ∧
      (reflWeight (fun n ↦ (γPos n : ℂ)) (fun n ↦ (γNeg n : ℂ)) ν).im = 0 := by
  rw [reflWeight_def]
  have hprod :
      ∏ n : Fin N, reflWeight1D (γPos n : ℂ) (γNeg n : ℂ) (ν n) =
        ((∏ n : Fin N, (γPos n ^ posWallCount (ν n) *
          γNeg n ^ negWallCount (ν n)) : ℝ) : ℂ) := by
    rw [Finset.prod_congr rfl fun n _ ↦ reflWeight1D_ofReal (γPos n) (γNeg n) (ν n),
      Complex.ofReal_prod]
  rw [hprod, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨Finset.prod_nonneg fun n _ ↦
    mul_nonneg (pow_nonneg (hPos n) _) (pow_nonneg (hNeg n) _), rfl⟩

end WallReflectionWeights

/-! ### Distance Attenuation, Image-Source Balls, and Room Transfer Function -/

section ImageSourceBallsAndRTF

/-- Spherical energy distance attenuation $A(\boldsymbol{\nu}) = d^{-(N-1)/2}$, guarded to `0` at
$d = 0$. -/
noncomputable def distAtten (N : ℕ) (d : ℝ) : ℝ :=
  if d = 0 then 0 else d ^ (-((N : ℝ) - 1) / 2)

lemma distAtten_def (N : ℕ) (d : ℝ) :
    distAtten N d = if d = 0 then 0 else d ^ (-((N : ℝ) - 1) / 2) := rfl

@[simp] theorem distAtten_zero (N : ℕ) : distAtten N 0 = 0 := by
  simp [distAtten_def]

/-- Strict positivity of `distAtten N d` for `0 < d`. -/
theorem distAtten_pos {N : ℕ} {d : ℝ} (hd : 0 < d) : 0 < distAtten N d := by
  rw [distAtten_def, ite_eq_right_iff.mpr fun h ↦ absurd h hd.ne']
  exact Real.rpow_pos_of_pos hd _

/-- Nonnegativity of `distAtten N d` for `0 ≤ d`. -/
theorem distAtten_nonneg {N : ℕ} {d : ℝ} (hd : 0 ≤ d) : 0 ≤ distAtten N d := by
  rcases eq_or_lt_of_le hd with rfl | hd0
  · simp
  · exact (distAtten_pos hd0).le

/-- Inverse-power form `distAtten N d = 1 / d ^ (((N : ℝ) - 1) / 2)` for `0 < d`. -/
theorem distAtten_eq_inv_rpow {N : ℕ} {d : ℝ} (hd : 0 < d) :
    distAtten N d = 1 / d ^ (((N : ℝ) - 1) / 2) := by
  rw [distAtten_def, ite_eq_right_iff.mpr fun h ↦ absurd h hd.ne', neg_div,
    Real.rpow_neg hd.le, one_div]

/-- Finite set of integer lattice coordinates $\boldsymbol{\nu} \in \mathbb{Z}^N$ whose
image-source distance `imageDist R.dim R.source R.receiver ν` is at most $k$ (empty for $k < 0$). -/
noncomputable def ismBall {N : ℕ} (R : OrthotopeRoom N) (k : ℝ) : Finset (Fin N → ℤ) := by
  classical
  exact if k < 0 then ∅
    else (Combinatorics.Grid.intLInfBall (0 : Fin N → ℤ) (ismBoxRadius R k)).filter
      fun ν ↦ imageDist R.dim R.source R.receiver ν ≤ k

/-- Membership in `ismBall R k` characterizes `imageDist R.dim R.source R.receiver ν ≤ k`. -/
@[simp] theorem mem_ismBall_iff {N : ℕ} {R : OrthotopeRoom N} {k : ℝ} {ν : Fin N → ℤ} :
    ν ∈ ismBall R k ↔ imageDist R.dim R.source R.receiver ν ≤ k := by
  classical
  by_cases hk : k < 0
  · simp only [ismBall, hk, ↓reduceIte, Finset.notMem_empty, false_iff, not_le]
    exact hk.trans_le (imageDist_nonneg _ _ _ _)
  · rw [ismBall, ite_eq_right_iff.mpr fun h ↦ absurd h hk, Finset.mem_filter,
      Combinatorics.Grid.mem_intLInfBall, Combinatorics.Grid.intLInfDist_zero_left,
      Combinatorics.Grid.intLInfNorm_le_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ natAbs_le_ismBoxRadius_of_imageDist_le R h i, h⟩⟩

/-- Negative radii yield an empty image-source ball. -/
@[simp] theorem ismBall_of_neg {N : ℕ} (R : OrthotopeRoom N) {k : ℝ} (hk : k < 0) :
    ismBall R k = ∅ := by
  ext ν
  simp only [mem_ismBall_iff, Finset.notMem_empty, iff_false, not_le]
  exact hk.trans_le (imageDist_nonneg _ _ _ _)

/-- Monotonicity of `ismBall R` with respect to radius `k`. -/
theorem ismBall_mono {N : ℕ} (R : OrthotopeRoom N) {k₁ k₂ : ℝ} (hk : k₁ ≤ k₂) :
    ismBall R k₁ ⊆ ismBall R k₂ := by
  intro ν hν
  exact mem_ismBall_iff.mpr ((mem_ismBall_iff.mp hν).trans hk)

/-- On `unitOrthotopeRoom N`, `imageDist` equals `‖latticePoint ν‖`. -/
theorem imageDist_unitOrthotopeRoom {N : ℕ} (ν : Fin N → ℤ) :
    imageDist (unitOrthotopeRoom N).dim (unitOrthotopeRoom N).source
      (unitOrthotopeRoom N).receiver ν = ‖latticePoint ν‖ := by
  have hsq : imageDist (unitOrthotopeRoom N).dim (unitOrthotopeRoom N).source
      (unitOrthotopeRoom N).receiver ν ^ 2 = ‖latticePoint ν‖ ^ 2 := by
    rw [imageDist_unitOrthotopeRoom_sq, norm_latticePoint_sq]
  rw [← Real.sqrt_sq (imageDist_nonneg _ _ _ _), hsq, Real.sqrt_sq (norm_nonneg _)]

/-- On `unitOrthotopeRoom N`, `ismBall (unitOrthotopeRoom N) k` coincides with `gcpBall k N`. -/
theorem ismBall_unitOrthotopeRoom (N : ℕ) (k : ℝ) :
    ismBall (unitOrthotopeRoom N) k = gcpBall k N := by
  ext ν
  rw [mem_ismBall_iff, mem_gcpBall_iff, imageDist_unitOrthotopeRoom]

/-- Number $S(k, N)$ of image-source lattice points within closed distance `k` of the receiver. -/
noncomputable def ismCount {N : ℕ} (R : OrthotopeRoom N) (k : ℝ) : ℕ :=
  (ismBall R k).card

lemma ismCount_def {N : ℕ} (R : OrthotopeRoom N) (k : ℝ) :
    ismCount R k = (ismBall R k).card := rfl

/-- Negative radii yield zero in `ismCount`. -/
@[simp] theorem ismCount_of_neg {N : ℕ} (R : OrthotopeRoom N) {k : ℝ} (hk : k < 0) :
    ismCount R k = 0 := by
  simp [ismCount_def, ismBall_of_neg R hk]

/-- Monotonicity of `ismCount R` with respect to radius `k`. -/
theorem ismCount_mono {N : ℕ} (R : OrthotopeRoom N) {k₁ k₂ : ℝ} (hk : k₁ ≤ k₂) :
    ismCount R k₁ ≤ ismCount R k₂ :=
  Finset.card_le_card (ismBall_mono R hk)

/-- On `unitOrthotopeRoom N`, `ismCount (unitOrthotopeRoom N) k` coincides with `gcpCount k N`. -/
theorem ismCount_unitOrthotopeRoom (N : ℕ) (k : ℝ) :
    ismCount (unitOrthotopeRoom N) k = gcpCount k N :=
  congrArg Finset.card (ismBall_unitOrthotopeRoom N k)

private lemma imageDist_snoc_sq {N : ℕ} (R : OrthotopeRoom (N + 1)) (ν' : Fin N → ℤ) (m : ℤ) :
    imageDist R.dim R.source R.receiver (Fin.snoc ν' m) ^ 2 =
      imageDist (roomInit R).dim (roomInit R).source (roomInit R).receiver ν' ^ 2 +
        signedOffset1D (R.dim (Fin.last N)) (R.source (Fin.last N))
          (R.receiver (Fin.last N)) m ^ 2 := by
  rw [imageDist_sq_succ, Fin.init_snoc, Fin.snoc_last]

private lemma snoc_mem_ismBall_iff {N : ℕ} (R : OrthotopeRoom (N + 1)) {k : ℝ} (hk : 0 ≤ k)
    {m : ℤ}
    (hm : m ∈ Finset.Icc
      (ismLowerIdx (R.dim (Fin.last N)) (R.source (Fin.last N))
        (R.receiver (Fin.last N)) (k ^ 2))
      (ismUpperIdx (R.dim (Fin.last N)) (R.source (Fin.last N))
        (R.receiver (Fin.last N)) (k ^ 2)))
    (ν' : Fin N → ℤ) :
    Fin.snoc ν' m ∈ ismBall R k ↔
      ν' ∈ ismBall (roomInit R) (Real.sqrt (k ^ 2 - signedOffset1D (R.dim (Fin.last N))
        (R.source (Fin.last N)) (R.receiver (Fin.last N)) m ^ 2)) := by
  have hsub : 0 ≤ k ^ 2 - signedOffset1D (R.dim (Fin.last N)) (R.source (Fin.last N))
      (R.receiver (Fin.last N)) m ^ 2 :=
    sub_nonneg.mpr ((mem_Icc_ismBounds_iff_sq (R.dim_pos (Fin.last N))
      (R.source_mem (Fin.last N)) (sq_nonneg k)).mp hm)
  rw [mem_ismBall_iff, mem_ismBall_iff, ← sq_le_sq₀ (imageDist_nonneg _ _ _ _) hk,
    ← sq_le_sq₀ (imageDist_nonneg _ _ _ _) (Real.sqrt_nonneg _), Real.sq_sqrt hsub,
    imageDist_snoc_sq]
  constructor <;> intro h <;> linarith

/-- Splitting a sum over `ismBall R k` along the last coordinate `m = ν (Fin.last N)` when
`0 ≤ k`. -/
theorem sum_ismBall_succ {N : ℕ} {M : Type*} [AddCommMonoid M]
    (R : OrthotopeRoom (N + 1)) {k : ℝ} (hk : 0 ≤ k) (f : (Fin (N + 1) → ℤ) → M) :
    ∑ ν ∈ ismBall R k, f ν =
      ∑ m ∈ Finset.Icc
          (ismLowerIdx (R.dim (Fin.last N)) (R.source (Fin.last N))
            (R.receiver (Fin.last N)) (k ^ 2))
          (ismUpperIdx (R.dim (Fin.last N)) (R.source (Fin.last N))
            (R.receiver (Fin.last N)) (k ^ 2)),
        ∑ ν' ∈ ismBall (roomInit R)
            (Real.sqrt (k ^ 2 - signedOffset1D (R.dim (Fin.last N))
              (R.source (Fin.last N)) (R.receiver (Fin.last N)) m ^ 2)),
          f (Fin.snoc ν' m) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun ν _ ↦ ⟨ν (Fin.last N), Fin.init ν⟩)
    (fun ν hν ↦ ?_) (fun ν₁ _ ν₂ _ h ↦ ?_) (fun ⟨m, ν'⟩ hmem ↦ ?_) (fun ν _ ↦ ?_)
  · have hsn := imageDist_sq_succ R ν
    have hsq : imageDist (roomInit R).dim (roomInit R).source (roomInit R).receiver
          (Fin.init ν) ^ 2 +
        signedOffset1D (R.dim (Fin.last N)) (R.source (Fin.last N))
          (R.receiver (Fin.last N)) (ν (Fin.last N)) ^ 2 ≤ k ^ 2 :=
      hsn ▸ (sq_le_sq₀ (imageDist_nonneg _ _ _ _) hk).mpr (mem_ismBall_iff.mp hν)
    have hm : ν (Fin.last N) ∈ Finset.Icc
        (ismLowerIdx (R.dim (Fin.last N)) (R.source (Fin.last N))
          (R.receiver (Fin.last N)) (k ^ 2))
        (ismUpperIdx (R.dim (Fin.last N)) (R.source (Fin.last N))
          (R.receiver (Fin.last N)) (k ^ 2)) :=
      (mem_Icc_ismBounds_iff_sq (R.dim_pos (Fin.last N)) (R.source_mem (Fin.last N))
        (sq_nonneg k)).mpr (by linarith [sq_nonneg (imageDist (roomInit R).dim
          (roomInit R).source (roomInit R).receiver (Fin.init ν))])
    refine Finset.mem_sigma.mpr ⟨hm, (snoc_mem_ismBall_iff R hk hm (Fin.init ν)).mp ?_⟩
    rwa [Fin.snoc_init_self]
  · have h₁ : ν₁ (Fin.last N) = ν₂ (Fin.last N) := congrArg Sigma.fst h
    have h₂ : Fin.init ν₁ = Fin.init ν₂ := by simpa using congrArg Sigma.snd h
    rw [← Fin.snoc_init_self ν₁, ← Fin.snoc_init_self ν₂, h₁, h₂]
  · rw [Finset.mem_sigma] at hmem
    refine ⟨Fin.snoc ν' m, (snoc_mem_ismBall_iff R hk hmem.1 ν').mpr hmem.2, ?_⟩
    ext <;> simp
  · rw [Fin.snoc_init_self]

/-- Acoustic room transfer function $H(\omega)$ of an $N$-dimensional orthotope room `R` up to
horizon distance $c T$. -/
noncomputable def roomTransferFunction {N : ℕ} (R : OrthotopeRoom N) (γPos γNeg : Fin N → ℂ)
    (c Ts ω T : ℝ) : ℂ :=
  ∑ ν ∈ ismBall R (c * T),
    (distAtten N (imageDist R.dim R.source R.receiver ν) : ℂ) *
      reflWeight γPos γNeg ν *
      Complex.exp (-Complex.I *
        ((ω * imageDist R.dim R.source R.receiver ν / (c * Ts) : ℝ) : ℂ))

lemma roomTransferFunction_def {N : ℕ} (R : OrthotopeRoom N) (γPos γNeg : Fin N → ℂ)
    (c Ts ω T : ℝ) :
    roomTransferFunction R γPos γNeg c Ts ω T =
      ∑ ν ∈ ismBall R (c * T),
        (distAtten N (imageDist R.dim R.source R.receiver ν) : ℂ) *
          reflWeight γPos γNeg ν *
          Complex.exp (-Complex.I *
            ((ω * imageDist R.dim R.source R.receiver ν / (c * Ts) : ℝ) : ℂ)) := rfl

/-- Coordinate slice decomposition of `roomTransferFunction` along the final axis `Fin.last N`
when `0 ≤ c * T`. -/
theorem roomTransferFunction_eq_sum_init {N : ℕ} (R : OrthotopeRoom (N + 1))
    (γPos γNeg : Fin (N + 1) → ℂ) {c Ts ω T : ℝ} (hk : 0 ≤ c * T) :
    roomTransferFunction R γPos γNeg c Ts ω T =
      ∑ m ∈ Finset.Icc
          (ismLowerIdx (R.dim (Fin.last N)) (R.source (Fin.last N))
            (R.receiver (Fin.last N)) ((c * T) ^ 2))
          (ismUpperIdx (R.dim (Fin.last N)) (R.source (Fin.last N))
            (R.receiver (Fin.last N)) ((c * T) ^ 2)),
        reflWeight1D (γPos (Fin.last N)) (γNeg (Fin.last N)) m *
          ∑ ν' ∈ ismBall (roomInit R)
              (Real.sqrt ((c * T) ^ 2 -
                signedOffset1D (R.dim (Fin.last N)) (R.source (Fin.last N))
                  (R.receiver (Fin.last N)) m ^ 2)),
            (distAtten (N + 1) (imageDist R.dim R.source R.receiver (Fin.snoc ν' m)) : ℂ) *
              reflWeight (Fin.init γPos) (Fin.init γNeg) ν' *
              Complex.exp (-Complex.I *
                ((ω * imageDist R.dim R.source R.receiver (Fin.snoc ν' m) /
                  (c * Ts) : ℝ) : ℂ)) := by
  rw [roomTransferFunction_def, sum_ismBall_succ R hk]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν' _ ↦ ?_
  rw [reflWeight_snoc]
  ring

end ImageSourceBallsAndRTF

/-! ### Unweighted Image-Source Slice Recurrence and Area Memoization -/

section SliceRecurrenceAndArea

/-- In dimension `N = 0`, `ismCount R k` is `1` when `0 ≤ k` and `0` otherwise. -/
theorem ismCount_zero_dim (R : OrthotopeRoom 0) (k : ℝ) :
    ismCount R k = if 0 ≤ k then 1 else 0 := by
  by_cases hk : 0 ≤ k
  · have huniv : ismBall R k = Finset.univ := by
      ext ν
      have h0 : imageDist R.dim R.source R.receiver ν = 0 :=
        sq_eq_zero_iff.mp (by simp [imageDist_sq])
      rw [mem_ismBall_iff, h0]
      exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ hk⟩
    rw [ismCount_def, huniv, Finset.card_univ, Fintype.card_unique]
    simp [hk]
  · simp [hk, ismCount_of_neg R (lt_of_not_ge hk)]

/-- Unweighted slice recurrence for `ismCount` in `N + 1` dimensions when `0 ≤ k`. -/
theorem ismCount_succ {N : ℕ} (R : OrthotopeRoom (N + 1)) {k : ℝ} (hk : 0 ≤ k) :
    ismCount R k =
      ∑ m ∈ Finset.Icc
          (ismLowerIdx (R.dim (Fin.last N)) (R.source (Fin.last N))
            (R.receiver (Fin.last N)) (k ^ 2))
          (ismUpperIdx (R.dim (Fin.last N)) (R.source (Fin.last N))
            (R.receiver (Fin.last N)) (k ^ 2)),
        ismCount (roomInit R) (Real.sqrt (k ^ 2 - signedOffset1D (R.dim (Fin.last N))
          (R.source (Fin.last N)) (R.receiver (Fin.last N)) m ^ 2)) := by
  simpa [ismCount_def] using sum_ismBall_succ R hk (fun _ ↦ (1 : ℕ))

/-- In dimension `N = 1`, `ismCount R k` equals the cardinality of the integer interval
`[ismLowerIdx ..., ismUpperIdx ...]` when `0 ≤ k`. -/
theorem ismCount_one_eq_card_Icc (R : OrthotopeRoom 1) {k : ℝ} (hk : 0 ≤ k) :
    ismCount R k = (Finset.Icc
      (ismLowerIdx (R.dim 0) (R.source 0) (R.receiver 0) (k ^ 2))
      (ismUpperIdx (R.dim 0) (R.source 0) (R.receiver 0) (k ^ 2))).card := by
  rw [ismCount_succ R hk]
  have h1 : ∀ m, ismCount (roomInit R)
      (Real.sqrt (k ^ 2 - signedOffset1D (R.dim 0) (R.source 0)
        (R.receiver 0) m ^ 2)) = 1 := fun m ↦ by
    rw [ismCount_zero_dim, ite_eq_left_iff.mpr fun h ↦ absurd (Real.sqrt_nonneg _) h]
  refine (Finset.sum_congr rfl fun m _ ↦ h1 m).trans ?_
  simp

/-- In dimension `N = 1`, for `0 ≤ k`, `ismCount R k` equals `0` if `b < a` and `(b - a + 1).toNat`
otherwise. -/
theorem ismCount_one (R : OrthotopeRoom 1) {k : ℝ} (hk : 0 ≤ k) :
    ismCount R k =
      if ismUpperIdx (R.dim 0) (R.source 0) (R.receiver 0) (k ^ 2) <
          ismLowerIdx (R.dim 0) (R.source 0) (R.receiver 0) (k ^ 2) then 0
      else (ismUpperIdx (R.dim 0) (R.source 0) (R.receiver 0) (k ^ 2) -
        ismLowerIdx (R.dim 0) (R.source 0) (R.receiver 0) (k ^ 2) + 1).toNat := by
  rw [ismCount_one_eq_card_Icc R hk, Int.card_Icc]
  split_ifs with hlt
  · exact Int.toNat_of_nonpos (by omega)
  · congr 1; omega

/-- Infinite-sum slice recurrence `EQ:IS_GCP` for `ismCount` when `0 ≤ k`. -/
theorem ismCount_eq_tsum {N : ℕ} (R : OrthotopeRoom (N + 1)) {k : ℝ} (hk : 0 ≤ k) :
    ismCount R k =
      ∑' m : ℤ,
        if signedOffset1D (R.dim (Fin.last N)) (R.source (Fin.last N))
            (R.receiver (Fin.last N)) m ^ 2 ≤ k ^ 2
        then ismCount (roomInit R)
          (Real.sqrt (k ^ 2 - signedOffset1D (R.dim (Fin.last N))
            (R.source (Fin.last N)) (R.receiver (Fin.last N)) m ^ 2))
        else 0 := by
  rw [ismCount_succ R hk]
  symm
  refine (tsum_eq_sum (s := Finset.Icc
      (ismLowerIdx (R.dim (Fin.last N)) (R.source (Fin.last N))
        (R.receiver (Fin.last N)) (k ^ 2))
      (ismUpperIdx (R.dim (Fin.last N)) (R.source (Fin.last N))
        (R.receiver (Fin.last N)) (k ^ 2))) fun m hm ↦ ?_).trans
    (Finset.sum_congr rfl fun m hm ↦ ?_)
  · exact ite_eq_right_iff.mpr fun h ↦ absurd ((mem_Icc_ismBounds_iff_sq (R.dim_pos (Fin.last N))
      (R.source_mem (Fin.last N)) (sq_nonneg k)).mpr h) hm
  · exact ite_eq_left_iff.mpr fun h ↦ absurd ((mem_Icc_ismBounds_iff_sq (R.dim_pos (Fin.last N))
      (R.source_mem (Fin.last N)) (sq_nonneg k)).mp hm) h

/-- Area-indexed unweighted image-source count $\hat{S}(q, N)$ matching `EQ:IS_GCP_COUNT_MEMO`
for squared radius `q : ℝ` (`0` when `q < 0`). -/
noncomputable def ismArea : {N : ℕ} → OrthotopeRoom N → ℝ → ℕ
  | 0, _, q => if q < 0 then 0 else 1
  | 1, R, q =>
    if q < 0 then 0
    else if ismUpperIdx (R.dim 0) (R.source 0) (R.receiver 0) q <
        ismLowerIdx (R.dim 0) (R.source 0) (R.receiver 0) q then 0
    else (1 + ismUpperIdx (R.dim 0) (R.source 0) (R.receiver 0) q -
      ismLowerIdx (R.dim 0) (R.source 0) (R.receiver 0) q).toNat
  | N + 2, R, q =>
    if q < 0 then 0
    else if ismUpperIdx (R.dim (Fin.last (N + 1))) (R.source (Fin.last (N + 1)))
        (R.receiver (Fin.last (N + 1))) q <
        ismLowerIdx (R.dim (Fin.last (N + 1))) (R.source (Fin.last (N + 1)))
          (R.receiver (Fin.last (N + 1))) q then 0
    else ∑ m ∈ Finset.Icc
        (ismLowerIdx (R.dim (Fin.last (N + 1))) (R.source (Fin.last (N + 1)))
          (R.receiver (Fin.last (N + 1))) q)
        (ismUpperIdx (R.dim (Fin.last (N + 1))) (R.source (Fin.last (N + 1)))
          (R.receiver (Fin.last (N + 1))) q),
      ismArea (roomInit R) (q - signedOffset1D (R.dim (Fin.last (N + 1)))
        (R.source (Fin.last (N + 1))) (R.receiver (Fin.last (N + 1))) m ^ 2)

/-- Negative squared radius yields zero in `ismArea`. -/
@[simp] theorem ismArea_of_neg :
    ∀ {N : ℕ} (R : OrthotopeRoom N) {q : ℝ}, q < 0 → ismArea R q = 0
  | 0, _, _, hq => by dsimp [ismArea]; simp [hq]
  | 1, _, _, hq => by dsimp [ismArea]; simp [hq]
  | _ + 2, _, _, hq => by dsimp [ismArea]; simp [hq]

/-- Zero-dimensional evaluation of `ismArea` for `0 ≤ q`. -/
@[simp] theorem ismArea_zero_dim (R : OrthotopeRoom 0) {q : ℝ} (hq : 0 ≤ q) :
    ismArea R q = 1 := by
  dsimp [ismArea]; simp [hq.not_gt]

/-- One-dimensional evaluation of `ismArea` for `0 ≤ q`. -/
theorem ismArea_one (R : OrthotopeRoom 1) {q : ℝ} (hq : 0 ≤ q) :
    ismArea R q =
      if ismUpperIdx (R.dim 0) (R.source 0) (R.receiver 0) q <
          ismLowerIdx (R.dim 0) (R.source 0) (R.receiver 0) q then 0
      else (1 + ismUpperIdx (R.dim 0) (R.source 0) (R.receiver 0) q -
        ismLowerIdx (R.dim 0) (R.source 0) (R.receiver 0) q).toNat := by
  dsimp [ismArea]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq.not_gt]

/-- Recursive slice identity for `ismArea` in `N + 1` dimensions when `0 ≤ q`. -/
theorem ismArea_succ :
    ∀ {N : ℕ} (R : OrthotopeRoom (N + 1)) {q : ℝ}, 0 ≤ q →
      ismArea R q =
        ∑ m ∈ Finset.Icc
            (ismLowerIdx (R.dim (Fin.last N)) (R.source (Fin.last N))
              (R.receiver (Fin.last N)) q)
            (ismUpperIdx (R.dim (Fin.last N)) (R.source (Fin.last N))
              (R.receiver (Fin.last N)) q),
          ismArea (roomInit R) (q - signedOffset1D (R.dim (Fin.last N))
            (R.source (Fin.last N)) (R.receiver (Fin.last N)) m ^ 2)
  | 0, R, q, hq => by
    rw [ismArea_one R hq]
    have hsum : ∀ m ∈ Finset.Icc
          (ismLowerIdx (R.dim (Fin.last 0)) (R.source (Fin.last 0))
            (R.receiver (Fin.last 0)) q)
          (ismUpperIdx (R.dim (Fin.last 0)) (R.source (Fin.last 0))
            (R.receiver (Fin.last 0)) q),
        ismArea (roomInit R) (q - signedOffset1D (R.dim (Fin.last 0))
          (R.source (Fin.last 0)) (R.receiver (Fin.last 0)) m ^ 2) = 1 := by
      intro m hm
      have hsub : 0 ≤ q - signedOffset1D (R.dim (Fin.last 0)) (R.source (Fin.last 0))
          (R.receiver (Fin.last 0)) m ^ 2 :=
        sub_nonneg.mpr ((mem_Icc_ismBounds_iff_sq (R.dim_pos (Fin.last 0))
          (R.source_mem (Fin.last 0)) hq).mp hm)
      exact ismArea_zero_dim (roomInit R) hsub
    rw [Finset.sum_congr rfl hsum, Finset.sum_const, smul_eq_mul, mul_one, Int.card_Icc]
    change (if ismUpperIdx (R.dim 0) (R.source 0) (R.receiver 0) q <
        ismLowerIdx (R.dim 0) (R.source 0) (R.receiver 0) q then 0
      else (1 + ismUpperIdx (R.dim 0) (R.source 0) (R.receiver 0) q -
        ismLowerIdx (R.dim 0) (R.source 0) (R.receiver 0) q).toNat) =
      (ismUpperIdx (R.dim 0) (R.source 0) (R.receiver 0) q + 1 -
        ismLowerIdx (R.dim 0) (R.source 0) (R.receiver 0) q).toNat
    split_ifs with hlt
    · exact (Int.toNat_of_nonpos (by omega)).symm
    · congr 1; omega
  | N + 1, R, q, hq => by
    dsimp [ismArea]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq.not_gt]
    split_ifs with hlt
    · rw [Finset.Icc_eq_empty (not_le.mpr hlt), Finset.sum_empty]
    · rfl

/-- Exact equivalence $\hat{S}(q, N) = S(\sqrt{q}, N)$ for all `N : ℕ`, `R : OrthotopeRoom N`,
and `0 ≤ q`. -/
theorem ismArea_eq_ismCount_sqrt :
    ∀ {N : ℕ} (R : OrthotopeRoom N) {q : ℝ}, 0 ≤ q →
      ismArea R q = ismCount R (Real.sqrt q)
  | 0, R, q, hq => by
    rw [ismArea_zero_dim R hq, ismCount_zero_dim,
      ite_eq_left_iff.mpr fun h ↦ absurd (Real.sqrt_nonneg q) h]
  | N + 1, R, q, hq => by
    rw [ismArea_succ R hq, ismCount_succ R (Real.sqrt_nonneg q), Real.sq_sqrt hq]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hsub : 0 ≤ q - signedOffset1D (R.dim (Fin.last N)) (R.source (Fin.last N))
        (R.receiver (Fin.last N)) m ^ 2 :=
      sub_nonneg.mpr ((mem_Icc_ismBounds_iff_sq (R.dim_pos (Fin.last N))
        (R.source_mem (Fin.last N)) hq).mp hm)
    exact ismArea_eq_ismCount_sqrt (roomInit R) hsub

/-- Squared-radius identification $S(k, N) = \hat{S}(k^2, N)$ for `0 ≤ k`. -/
theorem ismCount_eq_ismArea_sq {N : ℕ} (R : OrthotopeRoom N) {k : ℝ} (hk : 0 ≤ k) :
    ismCount R k = ismArea R (k ^ 2) := by
  rw [ismArea_eq_ismCount_sqrt R (sq_nonneg k), Real.sqrt_sq hk]

/-- On `unitOrthotopeRoom N`, `ismArea (unitOrthotopeRoom N) q` coincides with `gcpArea q N` for
`q : ℕ`. -/
theorem ismArea_unitOrthotopeRoom (N q : ℕ) :
    ismArea (unitOrthotopeRoom N) (q : ℝ) = gcpArea q N := by
  rw [ismArea_eq_ismCount_sqrt _ (Nat.cast_nonneg q), ismCount_unitOrthotopeRoom,
    gcpArea_eq_gcpCount_sqrt]

end SliceRecurrenceAndArea

/-! ### Concrete Non-Vacuity Evaluations on `fig4Room` -/

section NonVacuity

/-- Since `fig4Room.source ≠ fig4Room.receiver`, no image source lies at distance `0`. -/
theorem ismCount_fig4Room_zero : ismCount fig4Room 0 = 0 := by
  have hempty : ismBall fig4Room 0 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro ν hν
    exact (fig4Room_imageDist_pos ν).not_ge (mem_ismBall_iff.mp hν)
  rw [ismCount_def, hempty, Finset.card_empty]

/-- The direct path `ν = 0` in `fig4Room` has squared distance `2 ≤ 4`, hence lies in
`ismBall fig4Room 2`. -/
theorem zero_mem_ismBall_fig4Room_two : (0 : Fin 3 → ℤ) ∈ ismBall fig4Room 2 := by
  rw [mem_ismBall_iff, ← sq_le_sq₀ (imageDist_nonneg _ _ _ _) (by norm_num), imageDist_sq,
    Fin.sum_univ_three]
  simp only [Pi.zero_apply, signedOffset1D_zero, fig4Room_source, fig4Room_receiver]
  norm_num

/-- Non-vacuity check: `fig4Room` contains at least one image source within radius `2`. -/
theorem one_le_ismCount_fig4Room_two : 1 ≤ ismCount fig4Room 2 := by
  rw [ismCount_def]
  exact Finset.card_pos.mpr ⟨0, zero_mem_ismBall_fig4Room_two⟩

/-- Zero-area evaluation on `fig4Room`: `ismArea fig4Room 0 = 0`. -/
theorem ismArea_fig4Room_zero : ismArea fig4Room 0 = 0 := by
  rw [ismArea_eq_ismCount_sqrt _ le_rfl, Real.sqrt_zero, ismCount_fig4Room_zero]

/-- Positive-area evaluation on `fig4Room`: `1 ≤ ismArea fig4Room 4`. -/
theorem one_le_ismArea_fig4Room_four : 1 ≤ ismArea fig4Room 4 := by
  rw [ismArea_eq_ismCount_sqrt _ (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  exact one_le_ismCount_fig4Room_two

/-- Non-vacuity of the room transfer function on `fig4Room` with unit reflection coefficients at
DC (`ω = 0`): the real part is strictly positive. -/
theorem roomTransferFunction_fig4Room_re_pos :
    0 < (roomTransferFunction fig4Room (fun _ ↦ 1) (fun _ ↦ 1) 1 1 0 2).re := by
  rw [roomTransferFunction_def]
  have hsum :
      (∑ ν ∈ ismBall fig4Room (1 * 2),
          (distAtten 3 (imageDist fig4Room.dim fig4Room.source fig4Room.receiver ν) : ℂ) *
            reflWeight (fun _ ↦ 1) (fun _ ↦ 1) ν *
            Complex.exp (-Complex.I *
              ((0 * imageDist fig4Room.dim fig4Room.source fig4Room.receiver ν /
                (1 * 1) : ℝ) : ℂ))).re =
        ∑ ν ∈ ismBall fig4Room 2,
          distAtten 3 (imageDist fig4Room.dim fig4Room.source fig4Room.receiver ν) := by
    simp only [one_mul, zero_mul, zero_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one, reflWeight_ones, Complex.re_sum, Complex.ofReal_re]
  rw [hsum]
  exact Finset.sum_pos
    (fun ν _ ↦ distAtten_pos (fig4Room_imageDist_pos ν))
    ⟨0, zero_mem_ismBall_fig4Room_two⟩

end NonVacuity

end Papers.arxiv_2606_04358
