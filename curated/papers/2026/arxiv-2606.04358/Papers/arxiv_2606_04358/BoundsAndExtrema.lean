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

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Int.ConditionallyCompleteOrder

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.SuccPred
import Mathlib.Algebra.Ring.Int.Parity


/-!
# Orthotope Image-Source Geometry, Parity Extrema, and Tight Bounding Intervals

This module formalizes the geometric orthotope room carrier, reflected image-source coordinates,
signed offsets, Euclidean path lengths, parity-split integer extrema, monotonicity thresholds, and
tight coordinate bounding intervals for the image-source model (`arXiv:2606.04358v2`).

## Main declarations

- `OrthotopeRoom`, `OrthotopeRoom.IsStrictInterior`, `roomInit`: geometric $N$-dimensional
  orthotope room with positive side lengths $\boldsymbol{\ell}$ and source-receiver bounds
  $\lvert s_n \rvert, \lvert r_n \rvert \le \ell_n / 2$, plus leading-$(N)$-coordinate projection.
- `unitOrthotopeRoom`, `fig4Room`, `fig6Room`: concrete intended-domain room instances.
- `reflectedCoord1D`, `signedOffset1D`, `imageCoord`, `imageDist`, `imageDist_sq`:
  image-source coordinates $p_n(\nu_n) = \ell_n \nu_n + (-1)^{\nu_n} s_n$, signed offsets
  $u(m, n) = p_n(m) - r_n$, and Euclidean distances $d(\boldsymbol{\nu})$.
- `reflectedUnit`, `upperBoundG`, `lowerBoundG`, `reflectedUnit_upperBoundG_le`,
  `le_upperBoundG_of_reflectedUnit_le`, `upperBoundG_eq_sSup`, `le_reflectedUnit_lowerBoundG`,
  `lowerBoundG_le_of_le_reflectedUnit`, `lowerBoundG_eq_sInf`: normalized reflection and exact
  $\mathrm{argmax}$ / $\mathrm{argmin}$ parity-split extrema formulas.
- `monotone_reflectedUnit_iff`, `strictMono_reflectedUnit_iff`, `directSource_closest_1D`,
  `imageDist_pos_of_ne`: monotonicity threshold $\lvert y \rvert \le 1/2$ (strict iff $< 1/2$),
  closest direct-path inequality, and positivity of $d(\boldsymbol{\nu})$ for
  $\boldsymbol{s} \ne \boldsymbol{r}$.
- `ismLowerIdx`, `ismUpperIdx`, `mem_Icc_ismBounds_of_abs_le`, `mem_Icc_ismBounds_iff`,
  `mem_Icc_ismBounds_iff_sq`, `ismBounds_chain_ineq`, `zero_mem_ismBounds`, `ismBoxRadius`:
  tight integer index intervals $[a(q), b(q)]$, chain monotonicity, $0 \in [a(q), b(q)]$, and
  uniform integer box bounds.

## Source correspondence

- `luo_lattice_sub_camera_2.tex` (`arXiv:2606.04358v2`):
  - `EQ:LATTICE`, `EQ:IMAGE_COORDS`, `FIG:ISM`: `OrthotopeRoom`, `reflectedCoord1D`,
    `signedOffset1D`, `imageCoord`, `imageDist`, `imageDist_sq`
  - `EQ:IS_GCP_COUNT_MEMO_BOUNDS`: `ismLowerIdx`, `ismUpperIdx`, `mem_Icc_ismBounds_of_abs_le`,
    `mem_Icc_ismBounds_iff`, `mem_Icc_ismBounds_iff_sq`, `ismBounds_chain_ineq`,
    `zero_mem_ismBounds`, `directSource_closest_1D`
  - `EQ:APP:MAX_INT`, `EQ:APP:MIN_INT`: `reflectedUnit`, `upperBoundG`, `lowerBoundG`,
    `reflectedUnit_upperBoundG_le`, `le_upperBoundG_of_reflectedUnit_le`, `upperBoundG_eq_sSup`,
    `le_reflectedUnit_lowerBoundG`, `lowerBoundG_le_of_le_reflectedUnit`, `lowerBoundG_eq_sInf`
  - `FIG:FORWARD_INVERSE_GCP`, `FIG:INVERSE_GCP_HIGH`: `fig4Room`, `fig6Room`
-/

@[expose] public section

namespace Papers.arxiv_2606_04358

section OrthotopeRoom

/-- An $N$-dimensional orthotope room centered at the origin with positive side lengths `dim`,
sound source `source`, and receiver `receiver` satisfying
$\lvert s_n \rvert, \lvert r_n \rvert \le \ell_n / 2$ along each coordinate axis. -/
@[ext]
structure OrthotopeRoom (N : ℕ) where
  /-- Positive orthotope side lengths $\boldsymbol{\ell} \in \mathbb{R}^N$. -/
  dim : EuclideanSpace ℝ (Fin N)
  /-- Source position $\boldsymbol{s} \in \mathbb{R}^N$ inside the orthotope. -/
  source : EuclideanSpace ℝ (Fin N)
  /-- Receiver position $\boldsymbol{r} \in \mathbb{R}^N$ inside the orthotope. -/
  receiver : EuclideanSpace ℝ (Fin N)
  /-- Every orthotope side length is strictly positive. -/
  dim_pos : ∀ n : Fin N, 0 < dim n
  /-- Every source coordinate lies in $[-\ell_n / 2, \ell_n / 2]$. -/
  source_mem : ∀ n : Fin N, |source n| ≤ dim n / 2
  /-- Every receiver coordinate lies in $[-\ell_n / 2, \ell_n / 2]$. -/
  receiver_mem : ∀ n : Fin N, |receiver n| ≤ dim n / 2

/-- Strict-interior condition for an orthotope room: both source and receiver coordinates lie
strictly inside $(-\ell_n / 2, \ell_n / 2)$ along every axis. -/
def OrthotopeRoom.IsStrictInterior {N : ℕ} (R : OrthotopeRoom N) : Prop :=
  ∀ n : Fin N, |R.source n| < R.dim n / 2 ∧ |R.receiver n| < R.dim n / 2

lemma OrthotopeRoom.isStrictInterior_def {N : ℕ} (R : OrthotopeRoom N) :
    R.IsStrictInterior ↔
      ∀ n : Fin N, |R.source n| < R.dim n / 2 ∧ |R.receiver n| < R.dim n / 2 := Iff.rfl

@[simp] lemma OrthotopeRoom.isStrictInterior_iff {N : ℕ} (R : OrthotopeRoom N) :
    R.IsStrictInterior ↔
      ∀ n : Fin N, |R.source n| < R.dim n / 2 ∧ |R.receiver n| < R.dim n / 2 := Iff.rfl

/-- Restriction of an $(N + 1)$-dimensional orthotope room to its first $N$ coordinates via
`Fin.init`. -/
def roomInit {N : ℕ} (R : OrthotopeRoom (N + 1)) : OrthotopeRoom N where
  dim := WithLp.toLp 2 (Fin.init R.dim)
  source := WithLp.toLp 2 (Fin.init R.source)
  receiver := WithLp.toLp 2 (Fin.init R.receiver)
  dim_pos n := R.dim_pos n.castSucc
  source_mem n := R.source_mem n.castSucc
  receiver_mem n := R.receiver_mem n.castSucc

lemma roomInit_def {N : ℕ} (R : OrthotopeRoom (N + 1)) :
    roomInit R =
      { dim := WithLp.toLp 2 (Fin.init R.dim)
        source := WithLp.toLp 2 (Fin.init R.source)
        receiver := WithLp.toLp 2 (Fin.init R.receiver)
        dim_pos := fun n ↦ R.dim_pos n.castSucc
        source_mem := fun n ↦ R.source_mem n.castSucc
        receiver_mem := fun n ↦ R.receiver_mem n.castSucc } := rfl

@[simp] lemma roomInit_dim {N : ℕ} (R : OrthotopeRoom (N + 1)) (n : Fin N) :
    (roomInit R).dim n = R.dim n.castSucc := rfl

@[simp] lemma roomInit_source {N : ℕ} (R : OrthotopeRoom (N + 1)) (n : Fin N) :
    (roomInit R).source n = R.source n.castSucc := rfl

@[simp] lemma roomInit_receiver {N : ℕ} (R : OrthotopeRoom (N + 1)) (n : Fin N) :
    (roomInit R).receiver n = R.receiver n.castSucc := rfl

/-- Restricting a strictly interior orthotope room via `roomInit` preserves strict interiority. -/
lemma OrthotopeRoom.IsStrictInterior.init {N : ℕ} {R : OrthotopeRoom (N + 1)}
    (h : R.IsStrictInterior) : (roomInit R).IsStrictInterior :=
  fun n ↦ h n.castSucc

/-- The $N$-dimensional unit orthotope room with side lengths $1$ and coincident source and
receiver at the origin. -/
def unitOrthotopeRoom (N : ℕ) : OrthotopeRoom N where
  dim := WithLp.toLp 2 fun _ ↦ 1
  source := 0
  receiver := 0
  dim_pos _ := one_pos
  source_mem _ := by norm_num
  receiver_mem _ := by norm_num

@[simp] lemma unitOrthotopeRoom_dim (N : ℕ) (n : Fin N) :
    (unitOrthotopeRoom N).dim n = 1 := rfl
@[simp] lemma unitOrthotopeRoom_source (N : ℕ) : (unitOrthotopeRoom N).source = 0 := rfl
@[simp] lemma unitOrthotopeRoom_receiver (N : ℕ) : (unitOrthotopeRoom N).receiver = 0 := rfl

/-- The unit orthotope room at the origin is strictly interior. -/
lemma unitOrthotopeRoom_isStrictInterior (N : ℕ) :
    (unitOrthotopeRoom N).IsStrictInterior := by intro n; simp

/-- Concrete 3-dimensional room with side lengths $[5, 4, 3]$, source $[1, 0, 1]$, and receiver
$[2, 1, 1]$. -/
def fig4Room : OrthotopeRoom 3 where
  dim := !₂[5, 4, 3]
  source := !₂[1, 0, 1]
  receiver := !₂[2, 1, 1]
  dim_pos n := by fin_cases n <;> norm_num
  source_mem n := by fin_cases n <;> norm_num
  receiver_mem n := by fin_cases n <;> norm_num

@[simp] lemma fig4Room_dim : fig4Room.dim = !₂[5, 4, 3] := rfl
@[simp] lemma fig4Room_source : fig4Room.source = !₂[1, 0, 1] := rfl
@[simp] lemma fig4Room_receiver : fig4Room.receiver = !₂[2, 1, 1] := rfl

/-- The 3-dimensional room `fig4Room` is strictly interior. -/
lemma fig4Room_isStrictInterior : fig4Room.IsStrictInterior := by
  intro n; fin_cases n <;> norm_num

/-- Source and receiver are distinct in `fig4Room`. -/
lemma fig4Room_source_ne_receiver : fig4Room.source ≠ fig4Room.receiver := by
  intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h; norm_num at h0

/-- Concrete 6-dimensional room with side lengths $[5, 4, 3, 7, 6, 8]$, source
$[1, 0, 1, 0, 1, 3]$, and receiver $[2, 1, 1, 3, 2, 2]$. -/
def fig6Room : OrthotopeRoom 6 where
  dim := !₂[5, 4, 3, 7, 6, 8]
  source := !₂[1, 0, 1, 0, 1, 3]
  receiver := !₂[2, 1, 1, 3, 2, 2]
  dim_pos n := by fin_cases n <;> norm_num
  source_mem n := by fin_cases n <;> norm_num
  receiver_mem n := by fin_cases n <;> norm_num

@[simp] lemma fig6Room_dim : fig6Room.dim = !₂[5, 4, 3, 7, 6, 8] := rfl
@[simp] lemma fig6Room_source : fig6Room.source = !₂[1, 0, 1, 0, 1, 3] := rfl
@[simp] lemma fig6Room_receiver : fig6Room.receiver = !₂[2, 1, 1, 3, 2, 2] := rfl

/-- The 6-dimensional room `fig6Room` is strictly interior. -/
lemma fig6Room_isStrictInterior : fig6Room.IsStrictInterior := by
  intro n; fin_cases n <;> norm_num

/-- Source and receiver are distinct in `fig6Room`. -/
lemma fig6Room_source_ne_receiver : fig6Room.source ≠ fig6Room.receiver := by
  intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v 0) h; norm_num at h0

end OrthotopeRoom

section ImageCoordinates

/-- One-dimensional reflected image-source coordinate $p(\ell, s, m) = \ell m + (-1)^m s$. -/
noncomputable def reflectedCoord1D (ℓ s : ℝ) (m : ℤ) : ℝ := ℓ * (m : ℝ) + (-1 : ℝ) ^ m * s

lemma reflectedCoord1D_def (ℓ s : ℝ) (m : ℤ) :
    reflectedCoord1D ℓ s m = ℓ * (m : ℝ) + (-1 : ℝ) ^ m * s := rfl

@[simp] lemma reflectedCoord1D_zero (ℓ s : ℝ) : reflectedCoord1D ℓ s 0 = s := by
  simp [reflectedCoord1D]

/-- Evaluation of `reflectedCoord1D` at an even reflection index. -/
lemma reflectedCoord1D_even {m : ℤ} (hm : Even m) (ℓ s : ℝ) :
    reflectedCoord1D ℓ s m = ℓ * (m : ℝ) + s := by
  rw [reflectedCoord1D_def, hm.neg_one_zpow, one_mul]

/-- Evaluation of `reflectedCoord1D` at an odd reflection index. -/
lemma reflectedCoord1D_odd {m : ℤ} (hm : Odd m) (ℓ s : ℝ) :
    reflectedCoord1D ℓ s m = ℓ * (m : ℝ) - s := by
  rw [reflectedCoord1D_def, hm.neg_one_zpow, neg_one_mul, sub_eq_add_neg]

/-- Linear scaling of `reflectedCoord1D` under simultaneous scaling of $\ell$ and $s$. -/
lemma reflectedCoord1D_mul (c ℓ s : ℝ) (m : ℤ) :
    reflectedCoord1D (c * ℓ) (c * s) m = c * reflectedCoord1D ℓ s m := by
  simp only [reflectedCoord1D_def]; ring

/-- One-dimensional signed offset $u(\ell, s, r, m) = p(\ell, s, m) - r$. -/
noncomputable def signedOffset1D (ℓ s r : ℝ) (m : ℤ) : ℝ := reflectedCoord1D ℓ s m - r

lemma signedOffset1D_def (ℓ s r : ℝ) (m : ℤ) :
    signedOffset1D ℓ s r m = reflectedCoord1D ℓ s m - r := rfl

@[simp] lemma signedOffset1D_zero (ℓ s r : ℝ) : signedOffset1D ℓ s r 0 = s - r := by
  simp [signedOffset1D]

/-- Linear scaling of `signedOffset1D` under simultaneous scaling of $\ell$, $s$, and $r$. -/
lemma signedOffset1D_mul (c ℓ s r : ℝ) (m : ℤ) :
    signedOffset1D (c * ℓ) (c * s) (c * r) m = c * signedOffset1D ℓ s r m := by
  simp only [signedOffset1D_def, reflectedCoord1D_mul]; ring

/-- $N$-dimensional image-source coordinate vector $\boldsymbol{p}(\boldsymbol{\nu})$ in
`EuclideanSpace ℝ (Fin N)`. -/
noncomputable def imageCoord {N : ℕ} (ℓ s : EuclideanSpace ℝ (Fin N)) (ν : Fin N → ℤ) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun n ↦ reflectedCoord1D (ℓ n) (s n) (ν n)

lemma imageCoord_def {N : ℕ} (ℓ s : EuclideanSpace ℝ (Fin N)) (ν : Fin N → ℤ) :
    imageCoord ℓ s ν = WithLp.toLp 2 fun n ↦ reflectedCoord1D (ℓ n) (s n) (ν n) := rfl

@[simp] lemma imageCoord_apply {N : ℕ} (ℓ s : EuclideanSpace ℝ (Fin N)) (ν : Fin N → ℤ)
    (n : Fin N) : imageCoord ℓ s ν n = reflectedCoord1D (ℓ n) (s n) (ν n) := rfl

/-- Euclidean distance $d(\boldsymbol{\nu}) = \|\boldsymbol{p}(\boldsymbol{\nu}) -
\boldsymbol{r}\|_2$ between an image source and the receiver. -/
noncomputable def imageDist {N : ℕ} (ℓ s r : EuclideanSpace ℝ (Fin N)) (ν : Fin N → ℤ) : ℝ :=
  ‖imageCoord ℓ s ν - r‖

lemma imageDist_def {N : ℕ} (ℓ s r : EuclideanSpace ℝ (Fin N)) (ν : Fin N → ℤ) :
    imageDist ℓ s r ν = ‖imageCoord ℓ s ν - r‖ := rfl

/-- `imageDist` is always nonnegative. -/
lemma imageDist_nonneg {N : ℕ} (ℓ s r : EuclideanSpace ℝ (Fin N)) (ν : Fin N → ℤ) :
    0 ≤ imageDist ℓ s r ν := norm_nonneg _

/-- Squared Euclidean distance $d(\boldsymbol{\nu})^2$ equals the sum of squared coordinate
signed offsets. -/
theorem imageDist_sq {N : ℕ} (ℓ s r : EuclideanSpace ℝ (Fin N)) (ν : Fin N → ℤ) :
    imageDist ℓ s r ν ^ 2 = ∑ n : Fin N, signedOffset1D (ℓ n) (s n) (r n) (ν n) ^ 2 := by
  rw [imageDist_def, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Splitting `imageDist ^ 2` on an $(N + 1)$-dimensional room into the `roomInit` prefix and the
final coordinate `Fin.last N`. -/
lemma imageDist_sq_succ {N : ℕ} (R : OrthotopeRoom (N + 1)) (ν : Fin (N + 1) → ℤ) :
    imageDist R.dim R.source R.receiver ν ^ 2 =
      imageDist (roomInit R).dim (roomInit R).source (roomInit R).receiver (Fin.init ν) ^ 2 +
        signedOffset1D (R.dim (Fin.last N)) (R.source (Fin.last N))
          (R.receiver (Fin.last N)) (ν (Fin.last N)) ^ 2 := by
  rw [imageDist_sq, imageDist_sq, Fin.sum_univ_castSucc]; rfl

/-- Every coordinate signed offset is bounded in absolute value by `imageDist`. -/
lemma abs_signedOffset1D_le_imageDist {N : ℕ} (ℓ s r : EuclideanSpace ℝ (Fin N))
    (ν : Fin N → ℤ) (n : Fin N) :
    |signedOffset1D (ℓ n) (s n) (r n) (ν n)| ≤ imageDist ℓ s r ν := by
  have hsq : signedOffset1D (ℓ n) (s n) (r n) (ν n) ^ 2 ≤ imageDist ℓ s r ν ^ 2 := by
    rw [imageDist_sq]
    exact Finset.single_le_sum (f := fun j : Fin N ↦ signedOffset1D (ℓ j) (s j) (r j) (ν j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ n)
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (imageDist_nonneg ℓ s r ν)]
  exact Real.sqrt_le_sqrt hsq

/-- Positive homogeneity of `imageDist` under nonnegative scaling. -/
lemma imageDist_mul {N : ℕ} {c : ℝ} (hc : 0 ≤ c) (ℓ s r : EuclideanSpace ℝ (Fin N))
    (ν : Fin N → ℤ) : imageDist (c • ℓ) (c • s) (c • r) ν = c * imageDist ℓ s r ν := by
  have hsq : imageDist (c • ℓ) (c • s) (c • r) ν ^ 2 = (c * imageDist ℓ s r ν) ^ 2 := by
    rw [imageDist_sq, mul_pow, imageDist_sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    change signedOffset1D (c * ℓ n) (c * s n) (c * r n) (ν n) ^ 2 =
      c ^ 2 * signedOffset1D (ℓ n) (s n) (r n) (ν n) ^ 2
    rw [signedOffset1D_mul, mul_pow]
  rw [← Real.sqrt_sq (imageDist_nonneg _ _ _ _), hsq,
    Real.sqrt_sq (mul_nonneg hc (imageDist_nonneg _ _ _ _))]

/-- On `unitOrthotopeRoom N`, `imageDist` reduces to the Euclidean norm of $\boldsymbol{\nu}$. -/
theorem imageDist_unitOrthotopeRoom_sq {N : ℕ} (ν : Fin N → ℤ) :
    imageDist (unitOrthotopeRoom N).dim (unitOrthotopeRoom N).source
      (unitOrthotopeRoom N).receiver ν ^ 2 = ∑ n : Fin N, (ν n : ℝ) ^ 2 := by
  rw [imageDist_sq]
  exact Finset.sum_congr rfl fun n _ ↦ by simp [signedOffset1D, reflectedCoord1D]

end ImageCoordinates

section ReflectedUnitAndExtrema

/-- Normalized one-dimensional reflected coordinate $m + (-1)^m y$. -/
noncomputable def reflectedUnit (y : ℝ) (m : ℤ) : ℝ := (m : ℝ) + (-1 : ℝ) ^ m * y

lemma reflectedUnit_def (y : ℝ) (m : ℤ) :
    reflectedUnit y m = (m : ℝ) + (-1 : ℝ) ^ m * y := rfl

@[simp] lemma reflectedUnit_zero (y : ℝ) : reflectedUnit y 0 = y := by simp [reflectedUnit]

/-- Evaluation of `reflectedUnit` at an even integer index. -/
lemma reflectedUnit_even {m : ℤ} (hm : Even m) (y : ℝ) :
    reflectedUnit y m = (m : ℝ) + y := by
  rw [reflectedUnit_def, hm.neg_one_zpow, one_mul]

/-- Evaluation of `reflectedUnit` at an odd integer index. -/
lemma reflectedUnit_odd {m : ℤ} (hm : Odd m) (y : ℝ) :
    reflectedUnit y m = (m : ℝ) - y := by
  rw [reflectedUnit_def, hm.neg_one_zpow, neg_one_mul, sub_eq_add_neg]

/-- Reduction of `reflectedCoord1D` to `reflectedUnit` when $\ell \ne 0$. -/
lemma reflectedCoord1D_eq_mul_reflectedUnit {ℓ : ℝ} (hℓ : ℓ ≠ 0) (s : ℝ) (m : ℤ) :
    reflectedCoord1D ℓ s m = ℓ * reflectedUnit (s / ℓ) m := by
  rw [reflectedCoord1D_def, reflectedUnit_def, mul_add, ← mul_assoc,
    mul_comm ℓ ((-1 : ℝ) ^ m), mul_assoc, mul_div_cancel₀ _ hℓ]

/-- Reduction of `signedOffset1D` to `reflectedUnit` when $\ell \ne 0$. -/
lemma signedOffset1D_eq_mul_reflectedUnit {ℓ : ℝ} (hℓ : ℓ ≠ 0) (s r : ℝ) (m : ℤ) :
    signedOffset1D ℓ s r m = ℓ * (reflectedUnit (s / ℓ) m - r / ℓ) := by
  rw [signedOffset1D_def, reflectedCoord1D_eq_mul_reflectedUnit hℓ, mul_sub,
    mul_div_cancel₀ _ hℓ]

/-- Parity-split upper extremum
$\bar{g}(x, y) = \max \{ 2 \lfloor (x - y)/2 \rfloor, \, 2 \lfloor (x + y - 1)/2 \rfloor + 1 \}$. -/
noncomputable def upperBoundG (x y : ℝ) : ℤ :=
  max (2 * ⌊(x - y) / 2⌋) (2 * ⌊(x + y - 1) / 2⌋ + 1)

lemma upperBoundG_def (x y : ℝ) :
    upperBoundG x y = max (2 * ⌊(x - y) / 2⌋) (2 * ⌊(x + y - 1) / 2⌋ + 1) := rfl

/-- Parity-split lower extremum
$\underline{g}(x, y) = \min \{ 2 \lceil (x - y)/2 \rceil, \,
2 \lceil (x + y - 1)/2 \rceil + 1 \}$. -/
noncomputable def lowerBoundG (x y : ℝ) : ℤ :=
  min (2 * ⌈(x - y) / 2⌉) (2 * ⌈(x + y - 1) / 2⌉ + 1)

lemma lowerBoundG_def (x y : ℝ) :
    lowerBoundG x y = min (2 * ⌈(x - y) / 2⌉) (2 * ⌈(x + y - 1) / 2⌉ + 1) := rfl

/-- The upper extremum `upperBoundG x y` satisfies `reflectedUnit y (upperBoundG x y) ≤ x`. -/
theorem reflectedUnit_upperBoundG_le (x y : ℝ) :
    reflectedUnit y (upperBoundG x y) ≤ x := by
  rw [upperBoundG_def]
  rcases le_total (2 * ⌊(x - y) / 2⌋) (2 * ⌊(x + y - 1) / 2⌋ + 1) with hle | hle
  · rw [max_eq_right hle, reflectedUnit_odd (odd_two_mul_add_one _)]
    have hf : (⌊(x + y - 1) / 2⌋ : ℝ) ≤ (x + y - 1) / 2 := Int.floor_le _
    push_cast; linarith
  · rw [max_eq_left hle, reflectedUnit_even (even_two_mul _)]
    have hf : (⌊(x - y) / 2⌋ : ℝ) ≤ (x - y) / 2 := Int.floor_le _
    push_cast; linarith

/-- Every integer $m$ with `reflectedUnit y m ≤ x` satisfies $m \le \bar{g}(x, y)$. -/
theorem le_upperBoundG_of_reflectedUnit_le {x y : ℝ} {m : ℤ}
    (hm : reflectedUnit y m ≤ x) : m ≤ upperBoundG x y := by
  rw [upperBoundG_def]
  rcases Int.even_or_odd m with hpar | hpar
  · rw [reflectedUnit_even hpar] at hm; obtain ⟨k, rfl⟩ := hpar
    refine le_max_of_le_left ?_
    have hkf : k ≤ ⌊(x - y) / 2⌋ := Int.le_floor.mpr (by push_cast at hm; linarith)
    omega
  · rw [reflectedUnit_odd hpar] at hm; obtain ⟨k, rfl⟩ := hpar
    refine le_max_of_le_right ?_
    have hkf : k ≤ ⌊(x + y - 1) / 2⌋ := Int.le_floor.mpr (by push_cast at hm; linarith)
    omega

/-- `upperBoundG x y` is the greatest element of `{m : ℤ | reflectedUnit y m ≤ x}`. -/
theorem isGreatest_reflectedUnit_le (x y : ℝ) :
    IsGreatest {m : ℤ | reflectedUnit y m ≤ x} (upperBoundG x y) :=
  ⟨reflectedUnit_upperBoundG_le x y, fun _ hm ↦ le_upperBoundG_of_reflectedUnit_le hm⟩

/-- Exact $\mathrm{argmax}$ characterization: `upperBoundG x y` equals `sSup` over
`{m : ℤ | reflectedUnit y m ≤ x}`. -/
theorem upperBoundG_eq_sSup (x y : ℝ) :
    upperBoundG x y = sSup {m : ℤ | reflectedUnit y m ≤ x} :=
  (isGreatest_reflectedUnit_le x y).csSup_eq.symm

/-- The lower extremum `lowerBoundG x y` satisfies `x ≤ reflectedUnit y (lowerBoundG x y)`. -/
theorem le_reflectedUnit_lowerBoundG (x y : ℝ) :
    x ≤ reflectedUnit y (lowerBoundG x y) := by
  rw [lowerBoundG_def]
  rcases le_total (2 * ⌈(x - y) / 2⌉) (2 * ⌈(x + y - 1) / 2⌉ + 1) with hle | hle
  · rw [min_eq_left hle, reflectedUnit_even (even_two_mul _)]
    have hc : (x - y) / 2 ≤ (⌈(x - y) / 2⌉ : ℝ) := Int.le_ceil _
    push_cast; linarith
  · rw [min_eq_right hle, reflectedUnit_odd (odd_two_mul_add_one _)]
    have hc : (x + y - 1) / 2 ≤ (⌈(x + y - 1) / 2⌉ : ℝ) := Int.le_ceil _
    push_cast; linarith

/-- Every integer $m$ with `x ≤ reflectedUnit y m` satisfies $\underline{g}(x, y) \le m$. -/
theorem lowerBoundG_le_of_le_reflectedUnit {x y : ℝ} {m : ℤ}
    (hm : x ≤ reflectedUnit y m) : lowerBoundG x y ≤ m := by
  rw [lowerBoundG_def]
  rcases Int.even_or_odd m with hpar | hpar
  · rw [reflectedUnit_even hpar] at hm; obtain ⟨k, rfl⟩ := hpar
    refine min_le_of_left_le ?_
    have hkc : ⌈(x - y) / 2⌉ ≤ k := Int.ceil_le.mpr (by push_cast at hm; linarith)
    omega
  · rw [reflectedUnit_odd hpar] at hm; obtain ⟨k, rfl⟩ := hpar
    refine min_le_of_right_le ?_
    have hkc : ⌈(x + y - 1) / 2⌉ ≤ k := Int.ceil_le.mpr (by push_cast at hm; linarith)
    omega

/-- `lowerBoundG x y` is the least element of `{m : ℤ | x ≤ reflectedUnit y m}`. -/
theorem isLeast_le_reflectedUnit (x y : ℝ) :
    IsLeast {m : ℤ | x ≤ reflectedUnit y m} (lowerBoundG x y) :=
  ⟨le_reflectedUnit_lowerBoundG x y, fun _ hm ↦ lowerBoundG_le_of_le_reflectedUnit hm⟩

/-- Exact $\mathrm{argmin}$ characterization: `lowerBoundG x y` equals `sInf` over
`{m : ℤ | x ≤ reflectedUnit y m}`. -/
theorem lowerBoundG_eq_sInf (x y : ℝ) :
    lowerBoundG x y = sInf {m : ℤ | x ≤ reflectedUnit y m} :=
  (isLeast_le_reflectedUnit x y).csInf_eq.symm

/-- `upperBoundG x y` is monotone in $x$. -/
lemma upperBoundG_mono_left {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) (y : ℝ) :
    upperBoundG x₁ y ≤ upperBoundG x₂ y :=
  le_upperBoundG_of_reflectedUnit_le ((reflectedUnit_upperBoundG_le x₁ y).trans hx)

/-- `lowerBoundG x y` is monotone in $x$. -/
lemma lowerBoundG_mono_left {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) (y : ℝ) :
    lowerBoundG x₁ y ≤ lowerBoundG x₂ y :=
  lowerBoundG_le_of_le_reflectedUnit (hx.trans (le_reflectedUnit_lowerBoundG x₂ y))

/-- At $y = 0$, `upperBoundG x 0` reduces to the integer floor $\lfloor x \rfloor$. -/
@[simp] lemma upperBoundG_zero (x : ℝ) : upperBoundG x 0 = ⌊x⌋ :=
  le_antisymm
    (Int.le_floor.mpr (by simpa [reflectedUnit] using reflectedUnit_upperBoundG_le x 0))
    (le_upperBoundG_of_reflectedUnit_le (by simpa [reflectedUnit] using Int.floor_le x))

/-- At $y = 0$, `lowerBoundG x 0` reduces to the integer ceiling $\lceil x \rceil$. -/
@[simp] lemma lowerBoundG_zero (x : ℝ) : lowerBoundG x 0 = ⌈x⌉ :=
  le_antisymm
    (lowerBoundG_le_of_le_reflectedUnit (by simpa [reflectedUnit] using Int.le_ceil x))
    (Int.ceil_le.mpr (by simpa [reflectedUnit] using le_reflectedUnit_lowerBoundG x 0))

private lemma reflectedUnit_one (y : ℝ) : reflectedUnit y 1 = 1 - y := by
  simpa using reflectedUnit_odd (by decide : Odd (1 : ℤ)) y

private lemma reflectedUnit_two (y : ℝ) : reflectedUnit y 2 = 2 + y := by
  simpa using reflectedUnit_even (by decide : Even (2 : ℤ)) y

/-- Monotonicity of `reflectedUnit y` holds if and only if $\lvert y \rvert \le 1/2$. -/
theorem monotone_reflectedUnit_iff (y : ℝ) :
    Monotone (reflectedUnit y) ↔ |y| ≤ 1 / 2 := by
  constructor
  · intro h
    have h01 : reflectedUnit y 0 ≤ reflectedUnit y 1 := h (by norm_num)
    have h12 : reflectedUnit y 1 ≤ reflectedUnit y 2 := h (by norm_num)
    rw [reflectedUnit_zero, reflectedUnit_one] at h01
    rw [reflectedUnit_one, reflectedUnit_two] at h12
    rw [abs_le]; constructor <;> linarith
  · intro hy
    rw [monotone_iff_forall_covBy]
    intro m n hmn
    rw [Order.covBy_iff_add_one_eq] at hmn; subst hmn
    rw [reflectedUnit_def, reflectedUnit_def, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    have hbd : |(-1 : ℝ) ^ m * y| ≤ 1 / 2 := by simpa [abs_mul, abs_neg_one_zpow] using hy
    have hle : (-1 : ℝ) ^ m * y ≤ 1 / 2 := (abs_le.mp hbd).2
    push_cast; linarith

/-- Strict monotonicity of `reflectedUnit y` holds if and only if $\lvert y \rvert < 1/2$. -/
theorem strictMono_reflectedUnit_iff (y : ℝ) :
    StrictMono (reflectedUnit y) ↔ |y| < 1 / 2 := by
  constructor
  · intro h
    have h01 : reflectedUnit y 0 < reflectedUnit y 1 := h (by norm_num)
    have h12 : reflectedUnit y 1 < reflectedUnit y 2 := h (by norm_num)
    rw [reflectedUnit_zero, reflectedUnit_one] at h01
    rw [reflectedUnit_one, reflectedUnit_two] at h12
    rw [abs_lt]; constructor <;> linarith
  · intro hy
    rw [strictMono_iff_forall_covBy]
    intro m n hmn
    rw [Order.covBy_iff_add_one_eq] at hmn; subst hmn
    rw [reflectedUnit_def, reflectedUnit_def, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    have hbd : |(-1 : ℝ) ^ m * y| < 1 / 2 := by simpa [abs_mul, abs_neg_one_zpow] using hy
    have hlt : (-1 : ℝ) ^ m * y < 1 / 2 := (abs_lt.mp hbd).2
    push_cast; linarith

/-- For $\ell > 0$, `signedOffset1D ℓ s r` is monotone iff $\lvert s \rvert \le \ell/2$. -/
theorem monotone_signedOffset1D_iff {ℓ : ℝ} (hℓ : 0 < ℓ) (s r : ℝ) :
    Monotone (signedOffset1D ℓ s r) ↔ |s| ≤ ℓ / 2 := by
  have hconv : Monotone (signedOffset1D ℓ s r) ↔ Monotone (reflectedUnit (s / ℓ)) :=
    ⟨fun h _ _ hab ↦ by
      have hle := h hab
      rwa [signedOffset1D_eq_mul_reflectedUnit hℓ.ne',
        signedOffset1D_eq_mul_reflectedUnit hℓ.ne', mul_le_mul_iff_right₀ hℓ,
        sub_le_sub_iff_right] at hle,
     fun h _ _ hab ↦ by
      rw [signedOffset1D_eq_mul_reflectedUnit hℓ.ne',
        signedOffset1D_eq_mul_reflectedUnit hℓ.ne', mul_le_mul_iff_right₀ hℓ,
        sub_le_sub_iff_right]
      exact h hab⟩
  rw [hconv, monotone_reflectedUnit_iff, abs_div, abs_of_pos hℓ, div_le_div_iff₀ hℓ two_pos]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For $\ell > 0$, `signedOffset1D ℓ s r` is strictly monotone iff $\lvert s \rvert < \ell/2$. -/
theorem strictMono_signedOffset1D_iff {ℓ : ℝ} (hℓ : 0 < ℓ) (s r : ℝ) :
    StrictMono (signedOffset1D ℓ s r) ↔ |s| < ℓ / 2 := by
  have hconv : StrictMono (signedOffset1D ℓ s r) ↔ StrictMono (reflectedUnit (s / ℓ)) :=
    ⟨fun h _ _ hab ↦ by
      have hlt := h hab
      rwa [signedOffset1D_eq_mul_reflectedUnit hℓ.ne',
        signedOffset1D_eq_mul_reflectedUnit hℓ.ne', mul_lt_mul_iff_right₀ hℓ,
        sub_lt_sub_iff_right] at hlt,
     fun h _ _ hab ↦ by
      rw [signedOffset1D_eq_mul_reflectedUnit hℓ.ne',
        signedOffset1D_eq_mul_reflectedUnit hℓ.ne', mul_lt_mul_iff_right₀ hℓ,
        sub_lt_sub_iff_right]
      exact h hab⟩
  rw [hconv, strictMono_reflectedUnit_iff, abs_div, abs_of_pos hℓ, div_lt_div_iff₀ hℓ two_pos]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- The direct path ($m = 0$) minimizes $\lvert u(\ell, s, r, m) \rvert$ over all $m \in \mathbb{Z}$
whenever $\ell > 0$ and $\lvert s \rvert, \lvert r \rvert \le \ell / 2$. -/
theorem directSource_closest_1D {ℓ s r : ℝ} (hℓ : 0 < ℓ) (hs : |s| ≤ ℓ / 2)
    (hr : |r| ≤ ℓ / 2) (m : ℤ) :
    |signedOffset1D ℓ s r 0| ≤ |signedOffset1D ℓ s r m| := by
  let y := s / ℓ; let z := r / ℓ
  have hy : |y| ≤ 1 / 2 := by
    change |s / ℓ| ≤ 1 / 2
    rw [abs_div, abs_of_pos hℓ, div_le_div_iff₀ hℓ two_pos]; linarith
  have hz : |z| ≤ 1 / 2 := by
    change |r / ℓ| ≤ 1 / 2
    rw [abs_div, abs_of_pos hℓ, div_le_div_iff₀ hℓ two_pos]; linarith
  have hmono : Monotone (reflectedUnit y) := (monotone_reflectedUnit_iff y).mpr hy
  have hyb := abs_le.mp hy; have hzb := abs_le.mp hz
  have hunit : |reflectedUnit y 0 - z| ≤ |reflectedUnit y m - z| := by
    rw [reflectedUnit_zero]
    rcases lt_trichotomy m 0 with hm | rfl | hm
    · have hle := hmono (by omega : m ≤ -1)
      have hm1 : reflectedUnit y (-1) = -1 - y := by
        simpa using reflectedUnit_odd (by decide : Odd (-1 : ℤ)) y
      rw [hm1] at hle
      have hneg : reflectedUnit y m - z ≤ 0 := by linarith
      rw [abs_of_nonpos hneg, abs_le]; constructor <;> linarith
    · simp
    · have hle := hmono (by omega : 1 ≤ m)
      rw [reflectedUnit_one] at hle
      have hpos : 0 ≤ reflectedUnit y m - z := by linarith
      rw [abs_of_nonneg hpos, abs_le]; constructor <;> linarith
  rw [signedOffset1D_eq_mul_reflectedUnit hℓ.ne', signedOffset1D_eq_mul_reflectedUnit hℓ.ne',
    abs_mul, abs_mul, abs_of_pos hℓ]
  exact mul_le_mul_of_nonneg_left hunit hℓ.le

/-- When source and receiver differ (`R.source ≠ R.receiver`), every image-source distance
$d(\boldsymbol{\nu})$ is strictly positive. -/
theorem imageDist_pos_of_ne {N : ℕ} (R : OrthotopeRoom N) (hne : R.source ≠ R.receiver)
    (ν : Fin N → ℤ) : 0 < imageDist R.dim R.source R.receiver ν := by
  have hex : ∃ n : Fin N, R.source n ≠ R.receiver n := by
    by_contra! h; exact hne (by ext n; exact h n)
  obtain ⟨n, hn⟩ := hex
  have h0 : 0 < |signedOffset1D (R.dim n) (R.source n) (R.receiver n) 0| := by
    rw [signedOffset1D_zero, abs_pos, sub_ne_zero]; exact hn
  have hcl := directSource_closest_1D (R.dim_pos n) (R.source_mem n) (R.receiver_mem n) (ν n)
  exact lt_of_lt_of_le (lt_of_lt_of_le h0 hcl) (abs_signedOffset1D_le_imageDist _ _ _ ν n)

/-- Every image-source in `fig4Room` has strictly positive distance from the receiver. -/
theorem fig4Room_imageDist_pos (ν : Fin 3 → ℤ) :
    0 < imageDist fig4Room.dim fig4Room.source fig4Room.receiver ν :=
  imageDist_pos_of_ne fig4Room fig4Room_source_ne_receiver ν

/-- Every image-source in `fig6Room` has strictly positive distance from the receiver. -/
theorem fig6Room_imageDist_pos (ν : Fin 6 → ℤ) :
    0 < imageDist fig6Room.dim fig6Room.source fig6Room.receiver ν :=
  imageDist_pos_of_ne fig6Room fig6Room_source_ne_receiver ν

end ReflectedUnitAndExtrema

section BoundingIntervals

/-- Lower bounding integer index $a(q) = \underline{g}((r - \sqrt{q})/\ell, \, s/\ell)$ for
$\lvert u(\ell, s, r, m) \rvert \le \sqrt{q}$. -/
noncomputable def ismLowerIdx (ℓ s r q : ℝ) : ℤ :=
  lowerBoundG ((r - Real.sqrt q) / ℓ) (s / ℓ)

lemma ismLowerIdx_def (ℓ s r q : ℝ) :
    ismLowerIdx ℓ s r q = lowerBoundG ((r - Real.sqrt q) / ℓ) (s / ℓ) := rfl

/-- Upper bounding integer index $b(q) = \bar{g}((r + \sqrt{q})/\ell, \, s/\ell)$ for
$\lvert u(\ell, s, r, m) \rvert \le \sqrt{q}$. -/
noncomputable def ismUpperIdx (ℓ s r q : ℝ) : ℤ :=
  upperBoundG ((r + Real.sqrt q) / ℓ) (s / ℓ)

lemma ismUpperIdx_def (ℓ s r q : ℝ) :
    ismUpperIdx ℓ s r q = upperBoundG ((r + Real.sqrt q) / ℓ) (s / ℓ) := rfl

/-- Scaling invariance of `ismLowerIdx` under $(c\ell, cs, cr, c^2 q)$ for $c > 0$. -/
lemma ismLowerIdx_mul {c ℓ s r q : ℝ} (hc : 0 < c) :
    ismLowerIdx (c * ℓ) (c * s) (c * r) (c ^ 2 * q) = ismLowerIdx ℓ s r q := by
  rw [ismLowerIdx_def, ismLowerIdx_def, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le,
    ← mul_sub, mul_div_mul_left _ _ hc.ne', mul_div_mul_left _ _ hc.ne']

/-- Scaling invariance of `ismUpperIdx` under $(c\ell, cs, cr, c^2 q)$ for $c > 0$. -/
lemma ismUpperIdx_mul {c ℓ s r q : ℝ} (hc : 0 < c) :
    ismUpperIdx (c * ℓ) (c * s) (c * r) (c ^ 2 * q) = ismUpperIdx ℓ s r q := by
  rw [ismUpperIdx_def, ismUpperIdx_def, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le,
    ← mul_add, mul_div_mul_left _ _ hc.ne', mul_div_mul_left _ _ hc.ne']

/-- Antitonicity of `ismLowerIdx` with respect to $q$ for $\ell > 0$. -/
lemma ismLowerIdx_antitone_q {ℓ s r q₁ q₂ : ℝ} (hℓ : 0 < ℓ) (hq : q₁ ≤ q₂) :
    ismLowerIdx ℓ s r q₂ ≤ ismLowerIdx ℓ s r q₁ :=
  lowerBoundG_mono_left
    (div_le_div_of_nonneg_right (sub_le_sub_left (Real.sqrt_le_sqrt hq) r) hℓ.le) (s / ℓ)

/-- Monotonicity of `ismUpperIdx` with respect to $q$ for $\ell > 0$. -/
lemma ismUpperIdx_mono_q {ℓ s r q₁ q₂ : ℝ} (hℓ : 0 < ℓ) (hq : q₁ ≤ q₂) :
    ismUpperIdx ℓ s r q₁ ≤ ismUpperIdx ℓ s r q₂ :=
  upperBoundG_mono_left
    (div_le_div_of_nonneg_right (add_le_add le_rfl (Real.sqrt_le_sqrt hq)) hℓ.le) (s / ℓ)

/-- On the unit orthotope at the origin, `ismUpperIdx 1 0 0 q` equals $\lfloor \sqrt{q} \rfloor$. -/
@[simp] lemma ismUpperIdx_unit (q : ℝ) : ismUpperIdx 1 0 0 q = ⌊Real.sqrt q⌋ := by
  simp [ismUpperIdx_def]

/-- On the unit orthotope at the origin, `ismLowerIdx 1 0 0 q` equals
$-\lfloor \sqrt{q} \rfloor$. -/
@[simp] lemma ismLowerIdx_unit (q : ℝ) : ismLowerIdx 1 0 0 q = -⌊Real.sqrt q⌋ := by
  simp [ismLowerIdx_def, Int.ceil_neg]

/-- Any index $m \in \mathbb{Z}$ satisfying $\lvert u(\ell, s, r, m) \rvert \le \sqrt{q}$ lies in
the interval $[a(q), b(q)]$, without requiring $\lvert s \rvert \le \ell / 2$. -/
theorem mem_Icc_ismBounds_of_abs_le {ℓ s r q : ℝ} {m : ℤ} (hℓ : 0 < ℓ)
    (hm : |signedOffset1D ℓ s r m| ≤ Real.sqrt q) :
    m ∈ Finset.Icc (ismLowerIdx ℓ s r q) (ismUpperIdx ℓ s r q) := by
  rw [abs_le, signedOffset1D_eq_mul_reflectedUnit hℓ.ne'] at hm
  rw [Finset.mem_Icc, ismLowerIdx_def, ismUpperIdx_def]
  refine ⟨lowerBoundG_le_of_le_reflectedUnit ?_, le_upperBoundG_of_reflectedUnit_le ?_⟩
  · rw [div_le_iff₀ hℓ]
    have hmul : -Real.sqrt q ≤ ℓ * reflectedUnit (s / ℓ) m - r := by
      have h1 := hm.1; rwa [mul_sub, mul_div_cancel₀ _ hℓ.ne'] at h1
    linarith
  · rw [le_div_iff₀ hℓ]
    have hmul : ℓ * reflectedUnit (s / ℓ) m - r ≤ Real.sqrt q := by
      have h2 := hm.2; rwa [mul_sub, mul_div_cancel₀ _ hℓ.ne'] at h2
    linarith

/-- Chain inequality on $[a(q), b(q)]$: for $\ell > 0$, $\lvert s \rvert \le \ell / 2$, and
$a(q) \le m \le b(q)$, $-\sqrt{q} \le u(a(q)) \le u(m) \le u(b(q)) \le \sqrt{q}$. -/
theorem ismBounds_chain_ineq {ℓ s r q : ℝ} {m : ℤ} (hℓ : 0 < ℓ) (hs : |s| ≤ ℓ / 2)
    (hlo : ismLowerIdx ℓ s r q ≤ m) (hhi : m ≤ ismUpperIdx ℓ s r q) :
    -Real.sqrt q ≤ signedOffset1D ℓ s r (ismLowerIdx ℓ s r q) ∧
      signedOffset1D ℓ s r (ismLowerIdx ℓ s r q) ≤ signedOffset1D ℓ s r m ∧
      signedOffset1D ℓ s r m ≤ signedOffset1D ℓ s r (ismUpperIdx ℓ s r q) ∧
      signedOffset1D ℓ s r (ismUpperIdx ℓ s r q) ≤ Real.sqrt q := by
  have hmono : Monotone (signedOffset1D ℓ s r) := (monotone_signedOffset1D_iff hℓ s r).mpr hs
  refine ⟨?_, hmono hlo, hmono hhi, ?_⟩
  · have hlow := le_reflectedUnit_lowerBoundG ((r - Real.sqrt q) / ℓ) (s / ℓ)
    rw [div_le_iff₀ hℓ, ← ismLowerIdx_def] at hlow
    rw [signedOffset1D_eq_mul_reflectedUnit hℓ.ne', mul_sub, mul_div_cancel₀ _ hℓ.ne']
    linarith
  · have hup := reflectedUnit_upperBoundG_le ((r + Real.sqrt q) / ℓ) (s / ℓ)
    rw [le_div_iff₀ hℓ, ← ismUpperIdx_def] at hup
    rw [signedOffset1D_eq_mul_reflectedUnit hℓ.ne', mul_sub, mul_div_cancel₀ _ hℓ.ne']
    linarith

/-- Exact interval characterization: for $\ell > 0$ and $\lvert s \rvert \le \ell / 2$,
$m \in [a(q), b(q)]$ if and only if $\lvert u(\ell, s, r, m) \rvert \le \sqrt{q}$. -/
theorem mem_Icc_ismBounds_iff {ℓ s r q : ℝ} {m : ℤ} (hℓ : 0 < ℓ) (hs : |s| ≤ ℓ / 2) :
    m ∈ Finset.Icc (ismLowerIdx ℓ s r q) (ismUpperIdx ℓ s r q) ↔
      |signedOffset1D ℓ s r m| ≤ Real.sqrt q := by
  refine ⟨fun hm ↦ ?_, mem_Icc_ismBounds_of_abs_le hℓ⟩
  rw [Finset.mem_Icc] at hm
  obtain ⟨h1, h2, h3, h4⟩ := ismBounds_chain_ineq hℓ hs hm.1 hm.2
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

/-- Squared-radius interval characterization: for $\ell > 0$, $\lvert s \rvert \le \ell / 2$, and
$q \ge 0$, $m \in [a(q), b(q)]$ if and only if $u(\ell, s, r, m)^2 \le q$. -/
theorem mem_Icc_ismBounds_iff_sq {ℓ s r q : ℝ} {m : ℤ} (hℓ : 0 < ℓ) (hs : |s| ≤ ℓ / 2)
    (hq : 0 ≤ q) :
    m ∈ Finset.Icc (ismLowerIdx ℓ s r q) (ismUpperIdx ℓ s r q) ↔
      signedOffset1D ℓ s r m ^ 2 ≤ q := by
  rw [mem_Icc_ismBounds_iff hℓ hs, Real.le_sqrt (abs_nonneg _) hq, sq_abs]

/-- Whenever $[a(q), b(q)]$ is nonempty ($a(q) \le b(q)$) for an interior/boundary
source-receiver pair ($\lvert s \rvert, \lvert r \rvert \le \ell / 2$, $\ell > 0$), it contains
$m = 0$. -/
theorem zero_mem_ismBounds {ℓ s r q : ℝ} (hℓ : 0 < ℓ) (hs : |s| ≤ ℓ / 2)
    (hr : |r| ≤ ℓ / 2) (hle : ismLowerIdx ℓ s r q ≤ ismUpperIdx ℓ s r q) :
    ismLowerIdx ℓ s r q ≤ 0 ∧ 0 ≤ ismUpperIdx ℓ s r q := by
  have ha : ismLowerIdx ℓ s r q ∈ Finset.Icc (ismLowerIdx ℓ s r q) (ismUpperIdx ℓ s r q) :=
    Finset.mem_Icc.mpr ⟨le_rfl, hle⟩
  have h0_abs := (directSource_closest_1D hℓ hs hr _).trans ((mem_Icc_ismBounds_iff hℓ hs).mp ha)
  exact Finset.mem_Icc.mp (mem_Icc_ismBounds_of_abs_le hℓ h0_abs)

/-- Explicit coordinate bound $\lvert m \rvert \le (k + \lvert r \rvert + \lvert s \rvert) / \ell$
whenever $\ell > 0$ and $\lvert u(\ell, s, r, m) \rvert \le k$. -/
theorem abs_le_of_abs_signedOffset1D_le {ℓ s r k : ℝ} {m : ℤ} (hℓ : 0 < ℓ)
    (hm : |signedOffset1D ℓ s r m| ≤ k) :
    |(m : ℝ)| ≤ (k + |r| + |s|) / ℓ := by
  rw [le_div_iff₀ hℓ, mul_comm, ← abs_of_pos hℓ, ← abs_mul]
  have hdecomp : ℓ * (m : ℝ) = signedOffset1D ℓ s r m + r - (-1 : ℝ) ^ m * s := by
    rw [signedOffset1D_def, reflectedCoord1D_def]; ring
  rw [hdecomp]
  have h1 := abs_sub (signedOffset1D ℓ s r m + r) ((-1 : ℝ) ^ m * s)
  have h2 := abs_add_le (signedOffset1D ℓ s r m) r
  have h3 : |(-1 : ℝ) ^ m * s| = |s| := by rw [abs_mul, abs_neg_one_zpow, one_mul]
  linarith

/-- Integer-magnitude bound on $m$ whenever $\ell > 0$ and
$\lvert u(\ell, s, r, m) \rvert \le k$. -/
theorem natAbs_le_floor_of_abs_signedOffset1D_le {ℓ s r k : ℝ} {m : ℤ} (hℓ : 0 < ℓ)
    (hm : |signedOffset1D ℓ s r m| ≤ k) :
    m.natAbs ≤ Nat.floor ((k + |r| + |s|) / ℓ) := by
  refine Nat.le_floor ?_
  have hcast : (m.natAbs : ℝ) = |(m : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [hcast]
  exact abs_le_of_abs_signedOffset1D_le hℓ hm

/-- Coordinatewise `natAbs` bound for lattice points inside the Euclidean ball
`imageDist R.dim R.source R.receiver ν ≤ k`. -/
theorem natAbs_coord_le_of_imageDist_le {N : ℕ} (R : OrthotopeRoom N) {k : ℝ}
    {ν : Fin N → ℤ} (hdist : imageDist R.dim R.source R.receiver ν ≤ k) (n : Fin N) :
    (ν n).natAbs ≤ Nat.floor ((k + |R.receiver n| + |R.source n|) / R.dim n) :=
  natAbs_le_floor_of_abs_signedOffset1D_le (R.dim_pos n)
    ((abs_signedOffset1D_le_imageDist _ _ _ ν n).trans hdist)

/-- Explicit uniform $\ell_\infty$ integer bounding radius for the image-source ball of Euclidean
radius $k$ in room `R`. -/
noncomputable def ismBoxRadius {N : ℕ} (R : OrthotopeRoom N) (k : ℝ) : ℕ :=
  Finset.univ.sup fun n : Fin N ↦ Nat.floor ((k + |R.receiver n| + |R.source n|) / R.dim n)

lemma ismBoxRadius_def {N : ℕ} (R : OrthotopeRoom N) (k : ℝ) :
    ismBoxRadius R k =
      Finset.univ.sup fun n : Fin N ↦ Nat.floor ((k + |R.receiver n| + |R.source n|) / R.dim n) :=
  rfl

/-- Every lattice point $\boldsymbol{\nu}$ with `imageDist R.dim R.source R.receiver ν ≤ k` has
all coordinates bounded in magnitude by `ismBoxRadius R k`. -/
theorem natAbs_le_ismBoxRadius_of_imageDist_le {N : ℕ} (R : OrthotopeRoom N) {k : ℝ}
    {ν : Fin N → ℤ} (hdist : imageDist R.dim R.source R.receiver ν ≤ k) (n : Fin N) :
    (ν n).natAbs ≤ ismBoxRadius R k :=
  (natAbs_coord_le_of_imageDist_le R hdist n).trans
    (Finset.le_sup (f := fun j : Fin N ↦
      Nat.floor ((k + |R.receiver j| + |R.source j|) / R.dim j)) (Finset.mem_univ n))

end BoundingIntervals

end Papers.arxiv_2606_04358
