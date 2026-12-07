module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Muca Cirone, Cristopher Salvi,
   "ParallelFlow: Parallelizing Linear Transformers via Flow Discretization", arXiv:2504.00492
   (v1), https://arxiv.org/abs/2504.00492v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Analysis.ODE.DysonSeries
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Matrix.Basis

/-!
# Matrix-Valued Controlled Differential Equations and Parallel Flows

This module formalizes the continuous-time controlled differential equation (CDE) flow
representation and the three-step Chunk-Compute-Scan decomposition from `arXiv:2504.00492v1`,
proven under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

For continuous matrix drivers $\omega', \xi' : \mathbb{R} \to \mathbb{R}^{d \times d}$, the linear
matrix CDE $d\mathbf{S}_t = \mathbf{S}_t \cdot d\omega_t + d\xi_t$ is solved via the
two-parameter Dyson-series propagator
$\mathbb{P}_{s,t} = \sum_{n=0}^{\infty} \int_{s < r_1 < \cdots < r_n < t}
\omega'_{r_1} \cdots \omega'_{r_n}\,dr_1 \cdots dr_n$,
satisfying $\mathbb{P}_{s,s} = I$, $\partial_t \mathbb{P}_{s,t} = \mathbb{P}_{s,t}\,\omega'_t$,
$\partial_s \mathbb{P}_{s,t} = -\omega'_s\,\mathbb{P}_{s,t}$, the cocycle law
$\mathbb{P}_{s,u}\,\mathbb{P}_{u,t} = \mathbb{P}_{s,t}$, and the Volterra integral equations.
Expanding $V_{i,j}(A) = A(\mathbf{e}_i \otimes \mathbf{e}_j)$ in matrix units yields
$\mathbb{W}_{s,t}(A) = A \cdot \mathbb{P}_{s,t}$, variation of constants yields
$\mathbf{S}_t = \mathbf{S}_s\,\mathbb{P}_{s,t} + \int_s^t \xi'_r\,\mathbb{P}_{r,t}\,dr$, and each
subinterval $[s, t]$ induces an affine flow operator
$(\mathbb{P}_{s,t}, \int_s^t \xi'_r\,\mathbb{P}_{r,t}\,dr)$ with associative composition
$(P_1, b_1) \star (P_2, b_2) = (P_1 P_2, b_1 P_2 + b_2)$.

## Main declarations

* `Papers.arxiv_2504_00492.iteratedMatrixIntegral` and
  `Papers.arxiv_2504_00492.cdePropagator`: $n$-fold simplex integrals and propagator
  $\mathbb{P}_{s,t}$, identified with `TauCeti.dysonTerm` and `TauCeti.dysonSeries`.
* `Papers.arxiv_2504_00492.cdePropagator_mul_propagator`,
  `Papers.arxiv_2504_00492.hasDerivAt_cdePropagator_right`,
  `Papers.arxiv_2504_00492.hasDerivAt_cdePropagator_left`, and
  `Papers.arxiv_2504_00492.cdePropagator_eq_one_add_integral_right`:
  cocycle, differential, and Volterra equations for $\mathbb{P}_{s,t}$.
* `Papers.arxiv_2504_00492.wronskianTerm` and
  `Papers.arxiv_2504_00492.wronskianSeries_eq_mul_cdePropagator`:
  Wronskian series expansion $\mathbb{W}_{s,t}(A) = A \cdot \mathbb{P}_{s,t}$.
* `Papers.arxiv_2504_00492.cdeFlowSolution`,
  `Papers.arxiv_2504_00492.hasDerivAt_cdeFlowSolution`,
  `Papers.arxiv_2504_00492.cdeFlowSolution_eq_integral`, and
  `Papers.arxiv_2504_00492.eq_cdeFlowSolution_of_hasDerivAt`:
  existence, integral representation, and uniqueness for
  $d\mathbf{S}_t = \mathbf{S}_t\,d\omega_t + d\xi_t$.
* `Papers.arxiv_2504_00492.ChunkFlowOp`, `Papers.arxiv_2504_00492.chunkFlowPropagator`,
  `Papers.arxiv_2504_00492.chunkFlowPropagator_compose`, and
  `Papers.arxiv_2504_00492.chunkFlowPropagator_fold_partition`:
  associative affine flow monoid and Chunk-Compute-Scan decomposition on $[0, 1]$.

## Source correspondence

* Section 2.1, `prop:flow_body` (equations (238)--(243)) & Appendix A.1, `app:proofs` (equations
  (599)--(649)): `cdePropagator`, `wronskianSeries_eq_mul_cdePropagator`, `cdeFlowSolution`,
  `hasDerivAt_cdeFlowSolution`, `cdeFlowSolution_eq_integral`, `eq_cdeFlowSolution_of_hasDerivAt`,
  and `eqOn_cdeFlowSolution_of_hasDerivAt_Icc`.
* Section 3, `sec:Parallel_Flows` (Chunk-Compute-Scan steps 1--3, lines 262--268): `ChunkFlowOp`,
  `ChunkFlowOp.compose_assoc`, `chunkFlowPropagator_compose`,
  `chunkFlowPropagator_fold_partition`, and `chunkFlowPropagator_scanl_partition`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2504_00492

open Set intervalIntegral
open scoped Matrix.Norms.Operator Nat Interval Topology

attribute [local instance] Matrix.linftyOpTopologicalSpace

section Helpers

variable {d : ℕ}

private lemma mul_intervalIntegral {f : ℝ → Matrix (Fin d) (Fin d) ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume a b) (A : Matrix (Fin d) (Fin d) ℝ) :
    A * ∫ r in a..b, f r = ∫ r in a..b, A * f r :=
  ((ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) ℝ) A).intervalIntegral_comp_comm hf).symm

private lemma intervalIntegral_mul {f : ℝ → Matrix (Fin d) (Fin d) ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume a b) (B : Matrix (Fin d) (Fin d) ℝ) :
    (∫ r in a..b, f r) * B = ∫ r in a..b, f r * B :=
  (((ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) ℝ)).flip B).intervalIntegral_comp_comm
    hf).symm

private lemma continuous_matrix_entry {ω' : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hω : Continuous ω') (i j : Fin d) : Continuous (fun r ↦ ω' r i j) :=
  (LipschitzWith.of_dist_le_mul (f := fun A : Matrix (Fin d) (Fin d) ℝ ↦ A i j) (K := 1)
    fun A B ↦ by
      simpa [dist_eq_norm] using Matrix.norm_apply_le_linfty_opNorm (A - B) i j).continuous.comp hω

private lemma continuous_shift {ω' : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hω : Continuous ω') (s : ℝ) : Continuous (fun u ↦ ω' (s + u)) :=
  hω.comp (continuous_const.add continuous_id)

end Helpers

/-! ### Section 1: Iterated Matrix Integrals and Two-Parameter CDE Propagator -/

section Propagator

variable {d : ℕ}

/-- The `n`-fold iterated matrix integral of `ω'` over the simplex between `s` and `t`. -/
def iteratedMatrixIntegral (ω' : ℝ → Matrix (Fin d) (Fin d) ℝ) :
    ℕ → ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ
  | 0 => fun _ _ ↦ 1
  | n + 1 => fun s t ↦ ∫ r in s..t, iteratedMatrixIntegral ω' n s r * ω' r

/-- The zeroth iterated matrix integral is the identity matrix. -/
@[simp] theorem iteratedMatrixIntegral_zero (ω' : ℝ → Matrix (Fin d) (Fin d) ℝ) (s t : ℝ) :
    iteratedMatrixIntegral ω' 0 s t = 1 := rfl

/-- Recursive step defining `iteratedMatrixIntegral` at order `n + 1`. -/
theorem iteratedMatrixIntegral_succ (ω' : ℝ → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (s t : ℝ) :
    iteratedMatrixIntegral ω' (n + 1) s t =
      ∫ r in s..t, iteratedMatrixIntegral ω' n s r * ω' r := rfl

/-- Every positive-order iterated matrix integral over a zero-length interval `[s, s]` vanishes. -/
@[simp] theorem iteratedMatrixIntegral_succ_self (ω' : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (n : ℕ) (s : ℝ) : iteratedMatrixIntegral ω' (n + 1) s s = 0 := by
  simp [iteratedMatrixIntegral_succ]

/-- Translation invariance identifies `iteratedMatrixIntegral ω' n s t` with
`TauCeti.dysonTerm (fun u ↦ ω' (s + u)) n (t - s)`. -/
theorem iteratedMatrixIntegral_eq_dysonTerm (ω' : ℝ → Matrix (Fin d) (Fin d) ℝ) (n : ℕ)
    (s t : ℝ) :
    iteratedMatrixIntegral ω' n s t = TauCeti.dysonTerm (fun u ↦ ω' (s + u)) n (t - s) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedMatrixIntegral_succ, TauCeti.dysonTerm_succ]
    have hcongr : (∫ r in s..t, iteratedMatrixIntegral ω' n s r * ω' r) =
        ∫ r in s..t, TauCeti.dysonTerm (fun u ↦ ω' (s + u)) n (r - s) * ω' (s + (r - s)) :=
      intervalIntegral.integral_congr fun r _ ↦ by rw [ih r, add_sub_cancel]
    rw [hcongr, intervalIntegral.integral_comp_sub_right
      (fun u ↦ TauCeti.dysonTerm (fun v ↦ ω' (s + v)) n u * ω' (s + u)) s, sub_self]

/-- For continuous `ω'`, `t ↦ iteratedMatrixIntegral ω' n s t` is continuous. -/
theorem continuous_iteratedMatrixIntegral {ω' : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hω : Continuous ω') (n : ℕ) (s : ℝ) :
    Continuous (fun t ↦ iteratedMatrixIntegral ω' n s t) := by
  rw [show (fun t ↦ iteratedMatrixIntegral ω' n s t) =
      fun t ↦ TauCeti.dysonTerm (fun u ↦ ω' (s + u)) n (t - s) from
    funext fun t ↦ iteratedMatrixIntegral_eq_dysonTerm ω' n s t]
  exact (TauCeti.continuous_dysonTerm (continuous_shift hω s) n).comp
    (continuous_id.sub continuous_const)

/-- For continuous `ω'`, the iterated matrix integrals are summable in norm at all `(s, t)`. -/
theorem summable_iteratedMatrixIntegral {ω' : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hω : Continuous ω') (s t : ℝ) : Summable fun n ↦ iteratedMatrixIntegral ω' n s t := by
  simpa only [iteratedMatrixIntegral_eq_dysonTerm] using
    TauCeti.summable_dysonTerm (continuous_shift hω s) (t - s)

/-- The two-parameter CDE propagator `ℙ_{s,t} = ∑' n, iteratedMatrixIntegral ω' n s t`. -/
def cdePropagator (ω' : ℝ → Matrix (Fin d) (Fin d) ℝ) (s t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑' n, iteratedMatrixIntegral ω' n s t

/-- Unfolding lemma for `cdePropagator`. -/
theorem cdePropagator_def (ω' : ℝ → Matrix (Fin d) (Fin d) ℝ) (s t : ℝ) :
    cdePropagator ω' s t = ∑' n, iteratedMatrixIntegral ω' n s t := rfl

/-- Identification of `cdePropagator ω' s t` with `TauCeti.dysonSeries`. -/
theorem cdePropagator_eq_dysonSeries {ω' : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hω : Continuous ω') (s t : ℝ) :
    cdePropagator ω' s t = TauCeti.dysonSeries (fun u ↦ ω' (s + u)) (t - s) := by
  simp only [cdePropagator_def, iteratedMatrixIntegral_eq_dysonTerm]
  exact (TauCeti.hasSum_dysonSeries (continuous_shift hω s) (t - s)).tsum_eq

/-- Over a zero-length interval `[s, s]`, the CDE propagator is the identity matrix. -/
@[simp] theorem cdePropagator_self (ω' : ℝ → Matrix (Fin d) (Fin d) ℝ) (s : ℝ) :
    cdePropagator ω' s s = 1 := by
  rw [cdePropagator_def, tsum_eq_single 0]
  · simp
  · exact fun n hn ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      exact iteratedMatrixIntegral_succ_self ω' m s

/-- Right-endpoint derivative `∂_t ℙ_{s,t} = ℙ_{s,t} * ω'_t`. -/
theorem hasDerivAt_cdePropagator_right {ω' : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hω : Continuous ω') (s t : ℝ) :
    HasDerivAt (fun t ↦ cdePropagator ω' s t) (cdePropagator ω' s t * ω' t) t := by
  have hfn : (fun r ↦ cdePropagator ω' s r) =
      (TauCeti.dysonSeries (fun u ↦ ω' (s + u))) ∘ (fun r : ℝ ↦ r - s) :=
    funext fun r ↦ cdePropagator_eq_dysonSeries hω s r
  rw [hfn, cdePropagator_eq_dysonSeries hω]
  simpa [add_sub_cancel] using HasDerivAt.scomp_of_eq t
    (TauCeti.hasDerivAt_dysonSeries (continuous_shift hω s) (t - s))
    ((hasDerivAt_id' t).sub_const s) rfl

/-- Continuity of `t ↦ cdePropagator ω' s t` for continuous `ω'`. -/
theorem continuous_cdePropagator_right {ω' : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hω : Continuous ω') (s : ℝ) : Continuous (fun t ↦ cdePropagator ω' s t) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_cdePropagator_right hω s t).continuousAt

/-- **Cocycle / flow property:** `ℙ_{s,u} * ℙ_{u,t} = ℙ_{s,t}`. -/
theorem cdePropagator_mul_propagator {ω' : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hω : Continuous ω') (s u t : ℝ) :
    cdePropagator ω' s u * cdePropagator ω' u t = cdePropagator ω' s t :=
  congrFun (TauCeti.eq_of_hasDerivAt_mul hω
    (f := fun r ↦ cdePropagator ω' s u * cdePropagator ω' u r)
    (g := fun r ↦ cdePropagator ω' s r)
    (fun r ↦ by
      rw [mul_assoc]
      exact (hasDerivAt_cdePropagator_right hω u r).const_mul (cdePropagator ω' s u))
    (fun r ↦ hasDerivAt_cdePropagator_right hω s r) (t₀ := u) (by simp)) t

/-- Endpoint reversal gives the matrix inverse `ℙ_{s,t} * ℙ_{t,s} = 1`. -/
theorem cdePropagator_mul_rev {ω' : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hω : Continuous ω') (s t : ℝ) : cdePropagator ω' s t * cdePropagator ω' t s = 1 := by
  rw [cdePropagator_mul_propagator hω s t s, cdePropagator_self]

/-- Every CDE propagator matrix `cdePropagator ω' s t` is invertible for continuous `ω'`. -/
theorem isUnit_cdePropagator {ω' : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hω : Continuous ω') (s t : ℝ) : IsUnit (cdePropagator ω' s t) :=
  ⟨⟨cdePropagator ω' s t, cdePropagator ω' t s,
    cdePropagator_mul_rev hω s t, cdePropagator_mul_rev hω t s⟩, rfl⟩

private lemma cdePropagator_zero_eq_dysonSeriesLeft {ω' : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hω : Continuous ω') (r : ℝ) : cdePropagator ω' r 0 = TauCeti.dysonSeriesLeft (-ω') r := by
  have h0 : cdePropagator ω' 0 r = TauCeti.dysonSeries ω' r := by
    rw [cdePropagator_eq_dysonSeries hω]; simp
  have hinv : TauCeti.dysonSeries ω' r * TauCeti.dysonSeriesLeft (-ω') r = 1 := by
    simpa using TauCeti.dysonSeries_neg_mul_dysonSeriesLeft hω.neg r
  rw [← mul_one (cdePropagator ω' r 0), ← hinv, ← h0, ← mul_assoc,
    cdePropagator_mul_rev hω r 0, one_mul]

/-- Left-endpoint derivative `∂_s ℙ_{s,t} = -ω'_s * ℙ_{s,t}`. -/
theorem hasDerivAt_cdePropagator_left {ω' : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hω : Continuous ω') (s t : ℝ) :
    HasDerivAt (fun s ↦ cdePropagator ω' s t) (-ω' s * cdePropagator ω' s t) s := by
  have hfn : (fun r ↦ cdePropagator ω' r t) =
      fun r ↦ TauCeti.dysonSeriesLeft (-ω') r * cdePropagator ω' 0 t :=
    funext fun r ↦ by
      rw [← cdePropagator_mul_propagator hω r 0 t, cdePropagator_zero_eq_dysonSeriesLeft hω r]
  rw [hfn]
  refine ((TauCeti.hasDerivAt_dysonSeriesLeft hω.neg s).mul_const
    (cdePropagator ω' 0 t)).congr_deriv ?_
  simp only [Pi.neg_apply, mul_assoc, ← cdePropagator_zero_eq_dysonSeriesLeft hω s,
    cdePropagator_mul_propagator hω s 0 t]

/-- Continuity of `s ↦ cdePropagator ω' s t` for continuous `ω'`. -/
theorem continuous_cdePropagator_left {ω' : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hω : Continuous ω') (t : ℝ) : Continuous (fun s ↦ cdePropagator ω' s t) :=
  continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_cdePropagator_left hω s t).continuousAt

/-- Forward Volterra equation `ℙ_{s,t} = 1 + ∫_s^t ℙ_{s,r} * ω'_r dr`. -/
theorem cdePropagator_eq_one_add_integral_right {ω' : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hω : Continuous ω') (s t : ℝ) :
    cdePropagator ω' s t = 1 + ∫ r in s..t, cdePropagator ω' s r * ω' r := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ hasDerivAt_cdePropagator_right hω s r)
    (((continuous_cdePropagator_right hω s).mul hω).intervalIntegrable s t)
  rw [cdePropagator_self] at hftc; rw [hftc, add_sub_cancel]

/-- Backward Volterra equation `ℙ_{s,t} = 1 + ∫_s^t ω'_r * ℙ_{r,t} dr`. -/
theorem cdePropagator_eq_one_add_integral_left {ω' : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hω : Continuous ω') (s t : ℝ) :
    cdePropagator ω' s t = 1 + ∫ r in s..t, ω' r * cdePropagator ω' r t := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ hasDerivAt_cdePropagator_left hω r t)
    (((hω.neg).mul (continuous_cdePropagator_left hω t)).intervalIntegrable s t)
  have hneg : (∫ r in s..t, -ω' r * cdePropagator ω' r t) =
      -(∫ r in s..t, ω' r * cdePropagator ω' r t) := by
    simp_rw [neg_mul]; exact intervalIntegral.integral_neg
  rw [cdePropagator_self, hneg] at hftc
  rw [← add_sub_cancel 1 (∫ r in s..t, ω' r * cdePropagator ω' r t),
    ← neg_neg (∫ r in s..t, ω' r * cdePropagator ω' r t), hftc]; abel

end Propagator

/-! ### Section 2: Wronskian Series Expansion -/

section Wronskian

variable {d : ℕ}

/-- Right-multiplication vector field `V_{i,j}(A) = A * (e_i ⊗ e_j)` for matrix unit `(i, j)`. -/
def rightMulFieldOp (i j : Fin d) (A : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  A * Matrix.single i j 1

/-- Unfolding lemma for `rightMulFieldOp`. -/
theorem rightMulFieldOp_def (i j : Fin d) (A : Matrix (Fin d) (Fin d) ℝ) :
    rightMulFieldOp i j A = A * Matrix.single i j 1 := rfl

/-- Expansion of `A * B` in the matrix-unit vector fields `rightMulFieldOp i j`. -/
theorem mul_eq_sum_rightMulFieldOp (A B : Matrix (Fin d) (Fin d) ℝ) :
    A * B = ∑ i : Fin d, ∑ j : Fin d, B i j • rightMulFieldOp i j A := by
  nth_rw 1 [Matrix.matrix_eq_sum_single B]
  simp only [Finset.mul_sum, rightMulFieldOp]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : B i j = B i j • (1 : ℝ) := ((smul_eq_mul _ _).trans (mul_one _)).symm
  nth_rw 1 [h1]
  rw [← Matrix.smul_single, mul_smul_comm]

/-- Iterated composition `V_{w_{n-1}} ∘ ⋯ ∘ V_{w_0}` along `w : Fin n → Fin d × Fin d`. -/
def wronskianWordFieldOp {n : ℕ} (w : Fin n → Fin d × Fin d)
    (A : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  match n with
  | 0 => A
  | m + 1 =>
    rightMulFieldOp (w (Fin.last m)).1 (w (Fin.last m)).2
      (wronskianWordFieldOp (Fin.init w) A)

/-- For the empty word, `wronskianWordFieldOp` is the identity map. -/
@[simp] theorem wronskianWordFieldOp_zero (w : Fin 0 → Fin d × Fin d)
    (A : Matrix (Fin d) (Fin d) ℝ) : wronskianWordFieldOp w A = A := rfl

/-- Recursive unfolding of `wronskianWordFieldOp` on words of length `m + 1`. -/
theorem wronskianWordFieldOp_succ {m : ℕ} (w : Fin (m + 1) → Fin d × Fin d)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    wronskianWordFieldOp w A =
      rightMulFieldOp (w (Fin.last m)).1 (w (Fin.last m)).2
        (wronskianWordFieldOp (Fin.init w) A) := rfl

/-- Appending `p` to `v` composes `rightMulFieldOp p.1 p.2` on the outside. -/
@[simp] theorem wronskianWordFieldOp_snoc {m : ℕ} (v : Fin m → Fin d × Fin d)
    (p : Fin d × Fin d) (A : Matrix (Fin d) (Fin d) ℝ) :
    wronskianWordFieldOp (Fin.snoc v p) A =
      rightMulFieldOp p.1 p.2 (wronskianWordFieldOp v A) := by
  rw [wronskianWordFieldOp_succ, Fin.init_snoc, Fin.snoc_last]

/-- Contraction identity: `V_{i_n, j_n} ∘ ⋯ ∘ V_{i_1, j_1}(A)` equals
`(∏_{k=1}^{n-1} δ_{j_k, i_{k+1}}) • (A * (e_{i_1} ⊗ e_{j_n}))`. -/
theorem wronskianWordFieldOp_eq_single {n : ℕ} (w : Fin (n + 1) → Fin d × Fin d)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    wronskianWordFieldOp w A =
      (∏ k : Fin n, if (w k.castSucc).2 = (w k.succ).1 then (1 : ℝ) else 0) •
        rightMulFieldOp (w 0).1 (w (Fin.last n)).2 A := by
  induction n with
  | zero =>
    rw [wronskianWordFieldOp_succ]
    change rightMulFieldOp (w 0).1 (w 0).2 A = _; simp
  | succ n ih =>
    rw [wronskianWordFieldOp_succ, ih (Fin.init w), Fin.prod_univ_castSucc]
    have hstep : ∀ k : Fin n,
        (if (Fin.init w k.castSucc).2 = (Fin.init w k.succ).1 then (1 : ℝ) else 0) =
          if (w k.castSucc.castSucc).2 = (w k.castSucc.succ).1 then (1 : ℝ) else 0 := fun k ↦ by
      change (if (w k.castSucc.castSucc).2 = (w k.succ.castSucc).1 then (1 : ℝ) else 0) = _
      rw [← Fin.castSucc_succ k]
    simp_rw [hstep]
    change _ = (_ * if (w (Fin.last n).castSucc).2 = (w (Fin.last (n + 1))).1
      then (1 : ℝ) else 0) • _
    simp only [rightMulFieldOp, Fin.init_def, Fin.castSucc_zero, smul_mul_assoc, mul_assoc]
    by_cases hmatch : (w (Fin.last n).castSucc).2 = (w (Fin.last (n + 1))).1
    · rw [ite_eq_left hmatch, mul_one, hmatch, Matrix.single_mul_single_same, mul_one]
    · rw [ite_eq_right hmatch, mul_zero, zero_smul,
        Matrix.single_mul_single_of_ne (1 : ℝ) (w 0).1 (w (Fin.last n).castSucc).2
          (w (Fin.last (n + 1))).1 hmatch (1 : ℝ), mul_zero, smul_zero]

/-- Scalar `n`-fold iterated signature integral of `r ↦ ω' r (w k).1 (w k).2`. -/
def coordIteratedIntegral (ω' : ℝ → Matrix (Fin d) (Fin d) ℝ) {n : ℕ}
    (w : Fin n → Fin d × Fin d) (s t : ℝ) : ℝ :=
  match n with
  | 0 => 1
  | m + 1 =>
    ∫ r in s..t,
      coordIteratedIntegral ω' (Fin.init w) s r * ω' r (w (Fin.last m)).1 (w (Fin.last m)).2

/-- For the empty word, `coordIteratedIntegral` equals `1`. -/
@[simp] theorem coordIteratedIntegral_zero (ω' : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (w : Fin 0 → Fin d × Fin d) (s t : ℝ) : coordIteratedIntegral ω' w s t = 1 := rfl

/-- Recursive unfolding of `coordIteratedIntegral` on words of length `m + 1`. -/
theorem coordIteratedIntegral_succ (ω' : ℝ → Matrix (Fin d) (Fin d) ℝ) {m : ℕ}
    (w : Fin (m + 1) → Fin d × Fin d) (s t : ℝ) :
    coordIteratedIntegral ω' w s t =
      ∫ r in s..t,
        coordIteratedIntegral ω' (Fin.init w) s r *
          ω' r (w (Fin.last m)).1 (w (Fin.last m)).2 := rfl

/-- Appending `p` to `v` integrates `coordIteratedIntegral ω' v s r` against `ω' r p.1 p.2`. -/
@[simp] theorem coordIteratedIntegral_snoc (ω' : ℝ → Matrix (Fin d) (Fin d) ℝ) {m : ℕ}
    (v : Fin m → Fin d × Fin d) (p : Fin d × Fin d) (s t : ℝ) :
    coordIteratedIntegral ω' (Fin.snoc v p) s t =
      ∫ r in s..t, coordIteratedIntegral ω' v s r * ω' r p.1 p.2 := by
  rw [coordIteratedIntegral_succ, Fin.init_snoc, Fin.snoc_last]

/-- Continuity of `t ↦ coordIteratedIntegral ω' w s t` for continuous `ω'`. -/
theorem continuous_coordIteratedIntegral {ω' : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hω : Continuous ω') {n : ℕ} (w : Fin n → Fin d × Fin d) (s : ℝ) :
    Continuous (fun t ↦ coordIteratedIntegral ω' w s t) := by
  induction n with
  | zero => exact continuous_const
  | succ m ih =>
    exact intervalIntegral.continuous_primitive (fun a b ↦ ((ih (Fin.init w)).mul
      (continuous_matrix_entry hω (w (Fin.last m)).1 (w (Fin.last m)).2)).intervalIntegrable
      a b) s

/-- The `n`-th homogeneous term of the Wronskian series `W_{s,t}(A)`. -/
def wronskianTerm (ω' : ℝ → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (s t : ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ w : Fin n → Fin d × Fin d, coordIteratedIntegral ω' w s t • wronskianWordFieldOp w A

/-- Unfolding lemma for `wronskianTerm`. -/
theorem wronskianTerm_def (ω' : ℝ → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (s t : ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    wronskianTerm ω' n s t A =
      ∑ w : Fin n → Fin d × Fin d, coordIteratedIntegral ω' w s t • wronskianWordFieldOp w A :=
  rfl

/-- The zeroth Wronskian term evaluates to `A`. -/
@[simp] theorem wronskianTerm_zero (ω' : ℝ → Matrix (Fin d) (Fin d) ℝ) (s t : ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) : wronskianTerm ω' 0 s t A = A := by
  rw [wronskianTerm_def, Fintype.sum_unique]; exact one_smul ℝ A

/-- **Termwise Wronskian factorization:**
`wronskianTerm ω' n s t A = A * iteratedMatrixIntegral ω' n s t`. -/
theorem wronskianTerm_eq_mul_iteratedMatrixIntegral {ω' : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hω : Continuous ω') (n : ℕ) (s t : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    wronskianTerm ω' n s t A = A * iteratedMatrixIntegral ω' n s t := by
  induction n generalizing t with
  | zero => rw [wronskianTerm_zero, iteratedMatrixIntegral_zero, mul_one]
  | succ n ih =>
    let e := Fin.snocEquiv (fun _ : Fin (n + 1) ↦ Fin d × Fin d)
    rw [wronskianTerm_def, iteratedMatrixIntegral_succ, ← e.sum_comp]
    have hsnoc : ∀ q : (Fin d × Fin d) × (Fin n → Fin d × Fin d),
        coordIteratedIntegral ω' (e q) s t • wronskianWordFieldOp (e q) A =
        ∫ r in s..t, (coordIteratedIntegral ω' q.2 s r * ω' r q.1.1 q.1.2) •
          rightMulFieldOp q.1.1 q.1.2 (wronskianWordFieldOp q.2 A) := fun q ↦ by
      change coordIteratedIntegral ω' (Fin.snoc q.2 q.1) s t •
        wronskianWordFieldOp (Fin.snoc q.2 q.1) A = _
      rw [coordIteratedIntegral_snoc, wronskianWordFieldOp_snoc,
        ← intervalIntegral.integral_smul_const]
    have hint : ∀ q : (Fin d × Fin d) × (Fin n → Fin d × Fin d),
        IntervalIntegrable (fun r ↦ (coordIteratedIntegral ω' q.2 s r * ω' r q.1.1 q.1.2) •
          rightMulFieldOp q.1.1 q.1.2 (wronskianWordFieldOp q.2 A)) MeasureTheory.volume s t :=
      fun q ↦ (((continuous_coordIteratedIntegral hω q.2 s).mul
        (continuous_matrix_entry hω q.1.1 q.1.2)).smul continuous_const).intervalIntegrable s t
    simp_rw [hsnoc]
    rw [← intervalIntegral.integral_finsetSum (fun q _ ↦ hint q),
      mul_intervalIntegral (f := fun r ↦ iteratedMatrixIntegral ω' n s r * ω' r)
        (((continuous_iteratedMatrixIntegral hω n s).mul hω).intervalIntegrable s t) A]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hstep : ∀ v : Fin n → Fin d × Fin d,
        (∑ p : Fin d × Fin d, (coordIteratedIntegral ω' v s r * ω' r p.1 p.2) •
          rightMulFieldOp p.1 p.2 (wronskianWordFieldOp v A)) =
        (coordIteratedIntegral ω' v s r • wronskianWordFieldOp v A) * ω' r := fun v ↦ by
      rw [Fintype.sum_prod_type]
      simp_rw [mul_smul, ← Finset.smul_sum, ← mul_eq_sum_rightMulFieldOp, smul_mul_assoc]
    simp_rw [hstep, ← Finset.sum_mul, ← wronskianTerm_def, ih r, mul_assoc]

/-- Summability of the Wronskian series terms for continuous `ω'`. -/
theorem summable_wronskianTerm {ω' : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hω : Continuous ω') (s t : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    Summable fun n ↦ wronskianTerm ω' n s t A := by
  simpa only [wronskianTerm_eq_mul_iteratedMatrixIntegral hω] using
    (summable_iteratedMatrixIntegral hω s t).mul_left A

/-- The Wronskian flow operator `𝕎_{s,t}(A) = ∑' n, wronskianTerm ω' n s t A`. -/
def wronskianSeries (ω' : ℝ → Matrix (Fin d) (Fin d) ℝ) (s t : ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑' n, wronskianTerm ω' n s t A

/-- Unfolding lemma for `wronskianSeries`. -/
theorem wronskianSeries_def (ω' : ℝ → Matrix (Fin d) (Fin d) ℝ) (s t : ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    wronskianSeries ω' s t A = ∑' n, wronskianTerm ω' n s t A := rfl

/-- **Wronskian series identity:** `wronskianSeries ω' s t A = A * cdePropagator ω' s t`. -/
theorem wronskianSeries_eq_mul_cdePropagator {ω' : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hω : Continuous ω') (s t : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    wronskianSeries ω' s t A = A * cdePropagator ω' s t := by
  rw [wronskianSeries_def, cdePropagator_def,
    ← (summable_iteratedMatrixIntegral hω s t).tsum_mul_left A]
  exact tsum_congr fun n ↦ wronskianTerm_eq_mul_iteratedMatrixIntegral hω n s t A

/-- Series form of the Wronskian identity `∑' n, wronskianTerm ω' n s t A = A * ℙ_{s,t}`. -/
theorem tsum_wronskianTerm_eq_mul_cdePropagator {ω' : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hω : Continuous ω') (s t : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    (∑' n, wronskianTerm ω' n s t A) = A * cdePropagator ω' s t :=
  wronskianSeries_eq_mul_cdePropagator hω s t A

end Wronskian

/-! ### Section 3: Solution of Linear Matrix CDEs -/

section FlowSolution

variable {d : ℕ}

/-- Variation-of-constants solution `S_s * ℙ_{s,t} + ∫_s^t ξ'_r * ℙ_{r,t} dr` of the linear CDE. -/
def cdeFlowSolution (ω' ξ' : ℝ → Matrix (Fin d) (Fin d) ℝ) (s : ℝ)
    (S_s : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  S_s * cdePropagator ω' s t + ∫ r in s..t, ξ' r * cdePropagator ω' r t

/-- Unfolding lemma for `cdeFlowSolution`. -/
theorem cdeFlowSolution_def (ω' ξ' : ℝ → Matrix (Fin d) (Fin d) ℝ) (s : ℝ)
    (S_s : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    cdeFlowSolution ω' ξ' s S_s t =
      S_s * cdePropagator ω' s t + ∫ r in s..t, ξ' r * cdePropagator ω' r t := rfl

/-- At the initial time `s`, `cdeFlowSolution ω' ξ' s S_s s` equals `S_s`. -/
@[simp] theorem cdeFlowSolution_self (ω' ξ' : ℝ → Matrix (Fin d) (Fin d) ℝ) (s : ℝ)
    (S_s : Matrix (Fin d) (Fin d) ℝ) : cdeFlowSolution ω' ξ' s S_s s = S_s := by
  simp [cdeFlowSolution]

private lemma cdeFlowSolution_factor {ω' ξ' : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hω : Continuous ω') (hξ : Continuous ξ') (s : ℝ)
    (S_s : Matrix (Fin d) (Fin d) ℝ) (r : ℝ) :
    cdeFlowSolution ω' ξ' s S_s r =
      (S_s + ∫ u in s..r, ξ' u * cdePropagator ω' u s) * cdePropagator ω' s r := by
  have hint : IntervalIntegrable (fun u ↦ ξ' u * cdePropagator ω' u s)
      MeasureTheory.volume s r :=
    (hξ.mul (continuous_cdePropagator_left hω s)).intervalIntegrable s r
  have hcongr : (∫ u in s..r, ξ' u * cdePropagator ω' u r) =
      ∫ u in s..r, (ξ' u * cdePropagator ω' u s) * cdePropagator ω' s r :=
    intervalIntegral.integral_congr fun u _ ↦ by
      rw [mul_assoc, cdePropagator_mul_propagator hω u s r]
  rw [cdeFlowSolution_def, hcongr, ← intervalIntegral_mul hint (cdePropagator ω' s r), add_mul]

/-- Derivative `S'_t = S_t * ω'_t + ξ'_t` of `cdeFlowSolution`. -/
theorem hasDerivAt_cdeFlowSolution {ω' ξ' : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hω : Continuous ω') (hξ : Continuous ξ') (s : ℝ)
    (S_s : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    HasDerivAt (cdeFlowSolution ω' ξ' s S_s) (cdeFlowSolution ω' ξ' s S_s t * ω' t + ξ' t) t := by
  have hfn : cdeFlowSolution ω' ξ' s S_s =
      fun r ↦ (S_s + ∫ u in s..r, ξ' u * cdePropagator ω' u s) * cdePropagator ω' s r :=
    funext fun r ↦ cdeFlowSolution_factor hω hξ s S_s r
  rw [hfn]
  have hF : HasDerivAt (fun r ↦ S_s + ∫ u in s..r, ξ' u * cdePropagator ω' u s)
      (ξ' t * cdePropagator ω' t s) t :=
    ((hξ.mul (continuous_cdePropagator_left hω s)).integral_hasStrictDerivAt
      s t).hasDerivAt.const_add S_s
  refine (hF.mul (hasDerivAt_cdePropagator_right hω s t)).congr_deriv ?_
  dsimp only
  rw [mul_assoc (ξ' t), cdePropagator_mul_rev hω t s, mul_one,
    ← mul_assoc _ (cdePropagator ω' s t) (ω' t), ← cdeFlowSolution_factor hω hξ s S_s t, add_comm]

/-- Continuity of `t ↦ cdeFlowSolution ω' ξ' s S_s t` for continuous `ω', ξ'`. -/
theorem continuous_cdeFlowSolution {ω' ξ' : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hω : Continuous ω') (hξ : Continuous ξ') (s : ℝ) (S_s : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (cdeFlowSolution ω' ξ' s S_s) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_cdeFlowSolution hω hξ s S_s t).continuousAt

/-- Volterra integral equation satisfied by `cdeFlowSolution`. -/
theorem cdeFlowSolution_eq_integral {ω' ξ' : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hω : Continuous ω') (hξ : Continuous ξ') (s : ℝ)
    (S_s : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    cdeFlowSolution ω' ξ' s S_s t =
      S_s + (∫ r in s..t, cdeFlowSolution ω' ξ' s S_s r * ω' r) + ∫ r in s..t, ξ' r := by
  have hint1 : IntervalIntegrable (fun r ↦ cdeFlowSolution ω' ξ' s S_s r * ω' r)
      MeasureTheory.volume s t :=
    ((continuous_cdeFlowSolution hω hξ s S_s).mul hω).intervalIntegrable s t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ hasDerivAt_cdeFlowSolution hω hξ s S_s r) (hint1.add (hξ.intervalIntegrable s t))
  rw [cdeFlowSolution_self, intervalIntegral.integral_add hint1 (hξ.intervalIntegrable s t)]
    at hftc
  rw [← add_sub_cancel S_s (cdeFlowSolution ω' ξ' s S_s t), ← hftc, add_assoc]

/-- **Global uniqueness** for solutions of `S'_t = S_t * ω'_t + ξ'_t` on `ℝ`. -/
theorem eq_cdeFlowSolution_of_hasDerivAt {ω' ξ' : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hω : Continuous ω') (hξ : Continuous ξ') {s : ℝ} {S_s : Matrix (Fin d) (Fin d) ℝ}
    {S : ℝ → Matrix (Fin d) (Fin d) ℝ} (hS0 : S s = S_s)
    (hS : ∀ r, HasDerivAt S (S r * ω' r + ξ' r) r) : S = cdeFlowSolution ω' ξ' s S_s := by
  have hdiff := TauCeti.eq_of_hasDerivAt_mul hω
    (f := fun r ↦ S r - cdeFlowSolution ω' ξ' s S_s r) (g := fun _ ↦ 0)
    (fun r ↦ ((hS r).sub (hasDerivAt_cdeFlowSolution hω hξ s S_s r)).congr_deriv
      (by rw [sub_mul]; abel))
    (fun r ↦ by simpa using hasDerivAt_const r (0 : Matrix (Fin d) (Fin d) ℝ))
    (t₀ := s) (by simp [hS0])
  exact funext fun r ↦ sub_eq_zero.1 (congrFun hdiff r)

/-- **Interval uniqueness** for solutions of `S'_t = S_t * ω'_t + ξ'_t` on `[a, b]`. -/
theorem eqOn_cdeFlowSolution_of_hasDerivAt_Icc {ω' ξ' : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hω : Continuous ω') (hξ : Continuous ξ') {a b s : ℝ} (hs : s ∈ Set.Icc a b)
    {S_s : Matrix (Fin d) (Fin d) ℝ} {S : ℝ → Matrix (Fin d) (Fin d) ℝ} (hS0 : S s = S_s)
    (hS : ∀ r ∈ Set.Icc a b, HasDerivAt S (S r * ω' r + ξ' r) r) :
    Set.EqOn S (cdeFlowSolution ω' ξ' s S_s) (Set.Icc a b) := by
  obtain ⟨C, hC⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hω.continuousOn (s := Set.Icc a b))
  have hLip : ∀ r ∈ Set.Icc a b,
      LipschitzOnWith (Real.toNNReal C) (fun X : Matrix (Fin d) (Fin d) ℝ ↦ X * ω' r + ξ' r)
        Set.univ := fun r hr ↦
    (LipschitzWith.of_dist_le_mul fun X Y ↦ by
      simp only [dist_eq_norm, add_sub_add_right_eq_sub, ← sub_mul]
      exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left
        ((hC r hr).trans (Real.le_coe_toNNReal C)) (norm_nonneg _)).trans_eq
        (mul_comm _ _))).lipschitzOnWith
  have hScont : ContinuousOn S (Set.Icc a b) :=
    fun r hr ↦ (hS r hr).continuousAt.continuousWithinAt
  have hΦcont : ContinuousOn (cdeFlowSolution ω' ξ' s S_s) (Set.Icc a b) :=
    (continuous_cdeFlowSolution hω hξ s S_s).continuousOn
  have h0 : S s = cdeFlowSolution ω' ξ' s S_s s := hS0.trans (cdeFlowSolution_self ω' ξ' s S_s).symm
  intro t ht
  rcases le_total s t with hst | hts
  · have hsub : Set.Icc s t ⊆ Set.Icc a b := Set.Icc_subset_Icc hs.1 ht.2
    exact ODE_solution_unique_of_mem_Icc_right
      (fun r hr ↦ hLip r (hsub (Set.Ico_subset_Icc_self hr))) (hScont.mono hsub)
      (fun r hr ↦ (hS r (hsub (Set.Ico_subset_Icc_self hr))).hasDerivWithinAt) (fun _ _ ↦ trivial)
      (hΦcont.mono hsub) (fun r _ ↦ (hasDerivAt_cdeFlowSolution hω hξ s S_s r).hasDerivWithinAt)
      (fun _ _ ↦ trivial) h0 ⟨hst, le_rfl⟩
  · have hsub : Set.Icc t s ⊆ Set.Icc a b := Set.Icc_subset_Icc ht.1 hs.2
    exact ODE_solution_unique_of_mem_Icc_left
      (fun r hr ↦ hLip r (hsub (Set.Ioc_subset_Icc_self hr))) (hScont.mono hsub)
      (fun r hr ↦ (hS r (hsub (Set.Ioc_subset_Icc_self hr))).hasDerivWithinAt) (fun _ _ ↦ trivial)
      (hΦcont.mono hsub) (fun r _ ↦ (hasDerivAt_cdeFlowSolution hω hξ s S_s r).hasDerivWithinAt)
      (fun _ _ ↦ trivial) h0 ⟨le_rfl, hts⟩

end FlowSolution

/-! ### Section 4: Parallel Flows Chunk-Compute-Scan Decomposition -/

section ParallelFlows

/-- Affine flow operator `(P, b)` acting on `d × d` state matrices via `S ↦ S * P + b`. -/
@[ext]
structure ChunkFlowOp (d : ℕ) where
  /-- Linear state-transition propagator matrix `P`. -/
  propagator : Matrix (Fin d) (Fin d) ℝ
  /-- Accumulated affine forcing matrix `b`. -/
  forcing : Matrix (Fin d) (Fin d) ℝ

/-- Identity affine flow operator `(I, 0)`. -/
def ChunkFlowOp.id (d : ℕ) : ChunkFlowOp d := ⟨1, 0⟩

/-- Propagator of the identity flow operator. -/
@[simp] theorem ChunkFlowOp.id_propagator (d : ℕ) : (ChunkFlowOp.id d).propagator = 1 := rfl

/-- Forcing of the identity flow operator. -/
@[simp] theorem ChunkFlowOp.id_forcing (d : ℕ) : (ChunkFlowOp.id d).forcing = 0 := rfl

section Ops

variable {d : ℕ}

/-- Sequential composition `(P₁, b₁) ⋆ (P₂, b₂) = (P₁ * P₂, b₁ * P₂ + b₂)`. -/
def ChunkFlowOp.compose (op₁ op₂ : ChunkFlowOp d) : ChunkFlowOp d :=
  ⟨op₁.propagator * op₂.propagator, op₁.forcing * op₂.propagator + op₂.forcing⟩

/-- Propagator of a composed flow operator. -/
@[simp] theorem ChunkFlowOp.compose_propagator (op₁ op₂ : ChunkFlowOp d) :
    (op₁.compose op₂).propagator = op₁.propagator * op₂.propagator := rfl

/-- Forcing of a composed flow operator. -/
@[simp] theorem ChunkFlowOp.compose_forcing (op₁ op₂ : ChunkFlowOp d) :
    (op₁.compose op₂).forcing = op₁.forcing * op₂.propagator + op₂.forcing := rfl

/-- Left identity law for `ChunkFlowOp.compose`. -/
@[simp] theorem ChunkFlowOp.id_compose (op : ChunkFlowOp d) :
    (ChunkFlowOp.id d).compose op = op := by refine ChunkFlowOp.ext ?_ ?_ <;> simp

/-- Right identity law for `ChunkFlowOp.compose`. -/
@[simp] theorem ChunkFlowOp.compose_id (op : ChunkFlowOp d) :
    op.compose (ChunkFlowOp.id d) = op := by refine ChunkFlowOp.ext ?_ ?_ <;> simp

/-- **Associativity** of chunk flow composition:
`(op₁.compose op₂).compose op₃ = op₁.compose (op₂.compose op₃)`. -/
theorem ChunkFlowOp.compose_assoc (op₁ op₂ op₃ : ChunkFlowOp d) :
    (op₁.compose op₂).compose op₃ = op₁.compose (op₂.compose op₃) := by
  refine ChunkFlowOp.ext ?_ ?_ <;> simp [mul_assoc, add_mul, add_assoc]

/-- Action of a `ChunkFlowOp` on a state matrix `S`: `S * op.propagator + op.forcing`. -/
def ChunkFlowOp.apply (op : ChunkFlowOp d) (S : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ := S * op.propagator + op.forcing

/-- Unfolding lemma for `ChunkFlowOp.apply`. -/
theorem ChunkFlowOp.apply_def (op : ChunkFlowOp d) (S : Matrix (Fin d) (Fin d) ℝ) :
    op.apply S = S * op.propagator + op.forcing := rfl

/-- Applying the identity flow operator leaves any state matrix unchanged. -/
@[simp] theorem ChunkFlowOp.apply_id (S : Matrix (Fin d) (Fin d) ℝ) :
    (ChunkFlowOp.id d).apply S = S := by simp [ChunkFlowOp.apply]

/-- Composition compatibility `(op₁.compose op₂).apply S = op₂.apply (op₁.apply S)`. -/
theorem ChunkFlowOp.apply_compose (op₁ op₂ : ChunkFlowOp d) (S : Matrix (Fin d) (Fin d) ℝ) :
    (op₁.compose op₂).apply S = op₂.apply (op₁.apply S) := by
  simp [ChunkFlowOp.apply, mul_assoc, add_mul, add_assoc]

/-- Affine flow operator `(ℙ_{s,t}, ∫_s^t ξ'_r * ℙ_{r,t} dr)` on `[s, t]`. -/
def chunkFlowPropagator (ω' ξ' : ℝ → Matrix (Fin d) (Fin d) ℝ) (s t : ℝ) : ChunkFlowOp d :=
  ⟨cdePropagator ω' s t, ∫ r in s..t, ξ' r * cdePropagator ω' r t⟩

/-- Unfolding lemma for `chunkFlowPropagator`. -/
theorem chunkFlowPropagator_def (ω' ξ' : ℝ → Matrix (Fin d) (Fin d) ℝ) (s t : ℝ) :
    chunkFlowPropagator ω' ξ' s t =
      ⟨cdePropagator ω' s t, ∫ r in s..t, ξ' r * cdePropagator ω' r t⟩ := rfl

/-- Over a degenerate subinterval `[s, s]`, `chunkFlowPropagator` is the identity operator. -/
@[simp] theorem chunkFlowPropagator_self (ω' ξ' : ℝ → Matrix (Fin d) (Fin d) ℝ) (s : ℝ) :
    chunkFlowPropagator ω' ξ' s s = ChunkFlowOp.id d := by
  refine ChunkFlowOp.ext ?_ ?_ <;> simp [chunkFlowPropagator]

/-- Applying `chunkFlowPropagator ω' ξ' s t` to `S_s` produces `cdeFlowSolution ω' ξ' s S_s t`. -/
theorem chunkFlowPropagator_apply (ω' ξ' : ℝ → Matrix (Fin d) (Fin d) ℝ) (s t : ℝ)
    (S_s : Matrix (Fin d) (Fin d) ℝ) :
    (chunkFlowPropagator ω' ξ' s t).apply S_s = cdeFlowSolution ω' ξ' s S_s t := rfl

/-- **Semigroup composition** of `chunkFlowPropagator` across adjacent intervals. -/
theorem chunkFlowPropagator_compose {ω' ξ' : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hω : Continuous ω') (hξ : Continuous ξ') (s u t : ℝ) :
    (chunkFlowPropagator ω' ξ' s u).compose (chunkFlowPropagator ω' ξ' u t) =
      chunkFlowPropagator ω' ξ' s t := by
  refine ChunkFlowOp.ext (cdePropagator_mul_propagator hω s u t) ?_
  simp only [ChunkFlowOp.compose_forcing, chunkFlowPropagator]
  have hint : ∀ v a b : ℝ, IntervalIntegrable (fun r ↦ ξ' r * cdePropagator ω' r v)
      MeasureTheory.volume a b := fun v a b ↦
    (hξ.mul (continuous_cdePropagator_left hω v)).intervalIntegrable a b
  have hcongr : (∫ r in s..u, (ξ' r * cdePropagator ω' r u) * cdePropagator ω' u t) =
      ∫ r in s..u, ξ' r * cdePropagator ω' r t :=
    intervalIntegral.integral_congr fun r _ ↦ by
      rw [mul_assoc, cdePropagator_mul_propagator hω r u t]
  rw [intervalIntegral_mul (hint u s u) (cdePropagator ω' u t), hcongr,
    intervalIntegral.integral_add_adjacent_intervals (hint t s u) (hint t u t)]

private lemma list_scanl_append {α β : Type*} (f : β → α → β) (b : β) (l : List α) (x : α) :
    List.scanl f b (l ++ [x]) = List.scanl f b l ++ [f (List.foldl f b l) x] := by
  induction l generalizing b with
  | nil => simp [List.scanl_nil, List.scanl_cons]
  | cons a as ih => simp [List.scanl_cons, ih (f b a)]

private lemma chunkFlowPropagator_ofFn_succ (ω' ξ' : ℝ → Matrix (Fin d) (Fin d) ℝ)
    {L : ℕ} (t : Fin (L + 2) → ℝ) :
    (List.ofFn fun k : Fin (L + 1) ↦ chunkFlowPropagator ω' ξ' (t k.castSucc) (t k.succ)) =
      (List.ofFn fun k : Fin L ↦
        chunkFlowPropagator ω' ξ' (t k.castSucc.castSucc) (t k.succ.castSucc)) ++
        [chunkFlowPropagator ω' ξ' (t (Fin.last L).castSucc) (t (Fin.last (L + 1)))] := by
  simpa using List.ofFn_succ'
    (fun k : Fin (L + 1) ↦ chunkFlowPropagator ω' ξ' (t k.castSucc) (t k.succ))

/-- Folding `chunkFlowPropagator` along a grid `t : Fin (L + 1) → ℝ`. -/
theorem chunkFlowPropagator_fold_grid {ω' ξ' : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hω : Continuous ω') (hξ : Continuous ξ') {L : ℕ} (t : Fin (L + 1) → ℝ) :
    List.foldl ChunkFlowOp.compose (ChunkFlowOp.id d)
        (List.ofFn fun k : Fin L ↦ chunkFlowPropagator ω' ξ' (t k.castSucc) (t k.succ)) =
      chunkFlowPropagator ω' ξ' (t 0) (t (Fin.last L)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [chunkFlowPropagator_ofFn_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih (fun k ↦ t k.castSucc)]
    exact chunkFlowPropagator_compose hω hξ (t 0) (t (Fin.last L).castSucc) (t (Fin.last (L + 1)))

/-- **Chunk-Compute-Scan decomposition** of `cdeFlowSolution` on `[0, 1]`. -/
theorem chunkFlowPropagator_fold_partition {ω' ξ' : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hω : Continuous ω') (hξ : Continuous ξ') {L : ℕ} (t : Fin (L + 1) → ℝ)
    (ht0 : t 0 = 0) (htL : t (Fin.last L) = 1) (S_0 : Matrix (Fin d) (Fin d) ℝ) :
    (List.foldl ChunkFlowOp.compose (ChunkFlowOp.id d)
        (List.ofFn fun k : Fin L ↦ chunkFlowPropagator ω' ξ' (t k.castSucc) (t k.succ))).apply
      S_0 = cdeFlowSolution ω' ξ' 0 S_0 1 := by
  rw [chunkFlowPropagator_fold_grid hω hξ t, ht0, htL, chunkFlowPropagator_apply]

/-- Prefix scan of `chunkFlowPropagator` recovering cumulative flow operators on a grid. -/
theorem chunkFlowPropagator_scanl_partition {ω' ξ' : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hω : Continuous ω') (hξ : Continuous ξ') {L : ℕ} (t : Fin (L + 1) → ℝ) :
    List.scanl ChunkFlowOp.compose (ChunkFlowOp.id d)
        (List.ofFn fun k : Fin L ↦ chunkFlowPropagator ω' ξ' (t k.castSucc) (t k.succ)) =
      List.ofFn fun k : Fin (L + 1) ↦ chunkFlowPropagator ω' ξ' (t 0) (t k) := by
  induction L with
  | zero => simp [List.scanl_nil]
  | succ L ih =>
    rw [chunkFlowPropagator_ofFn_succ, list_scanl_append, ih (fun k ↦ t k.castSucc),
      chunkFlowPropagator_fold_grid hω hξ (fun k ↦ t k.castSucc)]
    simp only [Fin.castSucc_zero]
    rw [chunkFlowPropagator_compose hω hξ (t 0) (t (Fin.last L).castSucc) (t (Fin.last (L + 1))),
      List.ofFn_succ' (fun k : Fin (L + 2) ↦ chunkFlowPropagator ω' ξ' (t 0) (t k))]
    simp only [List.concat_eq_append]

end Ops

end ParallelFlows

end Papers.arxiv_2504_00492
