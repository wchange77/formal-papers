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
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded SLC Loops and Unbounded MΦRF Depth

This module formalizes two structural results from Section 2 of Domenech and Genaim
(`arXiv:2109.04630`):

1. **Bounded SLC loops** (`main.tex:534-542`): for any bounded rational SLC loop `L`, its
   recession cone is trivial whenever `L` is nonempty, so termination is equivalent to the
   existence of a single linear ranking function (depth-1 MΦRF), and non-termination is equivalent
   to the existence of a fixpoint transition `L.step x x`.
2. **Unbounded depth dependence on coefficients** (`main.tex:469-475`): there is an explicit
   family `spiralLoop k` (`k ≥ 1`) of 2-variable, 5-constraint rational SLC loops such that
   `spiralLoop k` admits an MΦRF (of depth `7 * k`) yet admits no MΦRF of depth `≤ k`. Thus no
   upper bound on MΦRF depth can depend solely on the number of variables and constraints.

## Main definitions

* `Papers.arxiv_2109_04630.spiralLoop`: 2-variable, 5-inequality rational SLC loop family whose
  displacement map acts as multiplication by `k + i` on `ℂ`.

## Main results

* `Papers.arxiv_2109_04630.recession_eq_zero_of_isBounded`: triviality of the recession cone for
  nonempty bounded displacement loops.
* `Papers.arxiv_2109_04630.bounded_slc_terminating_iff_exists_isLRF`: bounded rational SLC loops
  terminate if and only if they admit an LRF (`main.tex:539`).
* `Papers.arxiv_2109_04630.bounded_slc_not_terminating_iff_exists_fixpoint`: bounded rational SLC
  loops fail to terminate if and only if they admit a fixpoint transition (`main.tex:539-541`).
* `Papers.arxiv_2109_04630.spiralLoop_no_mPhiRF_of_le` and
  `Papers.arxiv_2109_04630.spiralLoop_exists_mPhiRF`: depth lower and upper bounds for
  `spiralLoop k`.
* `Papers.arxiv_2109_04630.no_depth_bound_of_vars_and_constraints`: no MΦRF depth bound depends
  only on the number of variables and constraints (`main.tex:469-475`).
-/

namespace Papers.arxiv_2109_04630

open scoped Matrix

public section

/-! ### Bounded Rational SLC Loops (`main.tex:534-542`) -/

section BoundedLoops

variable {m n : ℕ}

/-- A vector `(u, v)` belongs to the recession cone of a nonempty rational displacement loop
`D` (witnessed by `D.mem x₀ y₀`) if and only if adding every nonnegative scalar multiple
`t • (u, v)` remains in `D`. -/
theorem DispLoop.homMem_iff_forall_mem {D : DispLoop ℚ m n}
    {x₀ y₀ : Fin n → ℚ} (hxy₀ : D.mem x₀ y₀) (u v : Fin n → ℚ) :
    D.homMem u v ↔ ∀ t : ℚ, 0 ≤ t → D.mem (x₀ + t • u) (y₀ + t • v) := by
  constructor
  · intro huv t ht
    exact D.mem_add_smul_homMem hxy₀ huv ht
  · intro hall
    rw [D.homMem_iff]
    intro i
    by_contra hpos
    push Not at hpos
    have hpos' : 0 < (D.matX *ᵥ u + D.matY *ᵥ v) i := by simpa using hpos
    let gap : ℚ := D.rhs i - (D.matX *ᵥ x₀ + D.matY *ᵥ y₀) i
    have hgap0 : 0 ≤ gap := by
      have h0 := (D.mem_iff x₀ y₀).mp hxy₀ i
      linarith
    let t : ℚ := (gap + 1) / (D.matX *ᵥ u + D.matY *ᵥ v) i
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hpos')
    have hmem := (D.mem_iff _ _).mp (hall t ht0) i
    have hlin : (D.matX *ᵥ (x₀ + t • u) + D.matY *ᵥ (y₀ + t • v)) i =
        (D.matX *ᵥ x₀ + D.matY *ᵥ y₀) i + t * (D.matX *ᵥ u + D.matY *ᵥ v) i := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hmul : t * (D.matX *ᵥ u + D.matY *ᵥ v) i = gap + 1 :=
      div_mul_cancel₀ _ (ne_of_gt hpos')
    linarith

/-- A nonempty bounded rational displacement loop has trivial recession cone: any `(u, v)` in the
recession cone satisfies `u = 0 ∧ v = 0`. -/
theorem recession_eq_zero_of_isBounded {D : DispLoop ℚ m n}
    (hb : D.IsBounded) (hne : ∃ x₀ y₀, D.mem x₀ y₀)
    {u v : Fin n → ℚ} (huv : D.homMem u v) : u = 0 ∧ v = 0 := by
  obtain ⟨R, hR⟩ := (D.isBounded_iff).mp hb
  obtain ⟨x₀, y₀, hxy₀⟩ := hne
  have hzero : ∀ (z₀ w : Fin n → ℚ),
      (∀ t : ℚ, 0 ≤ t → ∀ i, |z₀ i + t * w i| ≤ R) → w = 0 := by
    intro z₀ w hbound
    ext i
    by_contra hwi
    have habs_pos : 0 < |w i| := abs_pos.mpr hwi
    let t : ℚ := (max R 0 + |z₀ i| + 1) / |w i|
    have ht_nonneg : 0 ≤ t := by
      have hnum : 0 ≤ max R 0 + |z₀ i| + 1 := by
        have h1 : 0 ≤ max R 0 := le_max_right R 0
        have h2 : 0 ≤ |z₀ i| := abs_nonneg _
        linarith
      exact div_nonneg hnum (le_of_lt habs_pos)
    have hti := hbound t ht_nonneg i
    have htw : t * |w i| = max R 0 + |z₀ i| + 1 := div_mul_cancel₀ _ (ne_of_gt habs_pos)
    have htri : |t * w i| ≤ |z₀ i + t * w i| + |z₀ i| := by
      calc |t * w i| = |(z₀ i + t * w i) + -(z₀ i)| := congrArg abs (by ring)
        _ ≤ |z₀ i + t * w i| + |-(z₀ i)| := abs_add_le _ _
        _ = |z₀ i + t * w i| + |z₀ i| := by rw [abs_neg]
    rw [abs_mul, abs_of_nonneg ht_nonneg, htw] at htri
    have hRm : R ≤ max R 0 := le_max_left R 0
    linarith
  refine ⟨hzero x₀ u fun t ht i ↦ ?_, hzero y₀ v fun t ht i ↦ ?_⟩
  · have hmem := D.mem_add_smul_homMem hxy₀ huv ht
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using (hR _ _ hmem i).1
  · have hmem := D.mem_add_smul_homMem hxy₀ huv ht
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using (hR _ _ hmem i).2

/-- A bounded rational SLC loop fails to terminate if and only if it admits a fixpoint transition
`L.step x x` (`main.tex:539-541`). -/
theorem bounded_slc_not_terminating_iff_exists_fixpoint {L : SLCLoop ℚ m n} (hb : L.IsBounded) :
    ¬ Relation.Terminating L.step ↔ ∃ x, L.step x x := by
  constructor
  · intro hnt
    have hne : ∃ x₀ x₀', L.step x₀ x₀' := by
      by_contra hempty
      push Not at hempty
      apply hnt
      refine terminating_of_isLRF (ρ := AffineFun.zero) ?_
      rw [isLRF_iff]
      intro x x' hstep
      exact (hempty x x' hstep).elim
    obtain ⟨x₀, x₀', hx₀⟩ := hne
    have hno_lrf : ¬ ∃ ρ : AffineFun ℚ n, IsLRF L.step ρ := fun ⟨ρ, hρ⟩ ↦
      hnt (terminating_of_isLRF hρ)
    have hno_m1 : ¬ ∃ ρ : Fin 1 → AffineFun ℚ n, IsMPhiRF L.step ρ := by
      rintro ⟨ρ, hρ⟩
      have hρeq : ρ = fun _ : Fin 1 ↦ ρ 0 := funext fun i ↦ by fin_cases i; rfl
      rw [hρeq] at hρ
      exact hno_lrf ⟨ρ 0, (isMPhiRF_one_iff_isLRF (R := L.step) (ρ 0)).mp hρ⟩
    have hw_ne : Nonempty (DispWitness L.toDisp 1) := by
      by_contra hno
      exact hno_m1 ((exists_isMPhiRF_iff_not_dispWitness L 1).mpr hno)
    obtain ⟨w⟩ := hw_ne
    have hbD : L.toDisp.IsBounded := (L.isBounded_iff_toDisp).mp hb
    have hneD : ∃ x y, L.toDisp.mem x y :=
      ⟨x₀, x₀' - x₀, (L.step_iff_toDisp_mem x₀ x₀').mp hx₀⟩
    obtain ⟨hinit, hstep⟩ := isDispChain_iff.mp w.isChain
    have hhom : L.toDisp.homMem (w.disps 0) (w.disps 1) := hstep 0
    have ⟨hy0, _⟩ := recession_eq_zero_of_isBounded hbD hneD hhom
    have hmem0 : L.toDisp.mem w.state 0 := hy0 ▸ hinit
    refine ⟨w.state, ?_⟩
    rw [L.step_iff_toDisp_mem, sub_self]
    exact hmem0
  · rintro ⟨x, hxx⟩
    refine not_terminating_of_recurrentSet
      (RecurrentSet.of_nonempty (S := {x}) ⟨x, rfl⟩ ?_)
    intro u hu
    rw [Set.mem_singleton_iff] at hu
    rw [hu]
    exact ⟨x, rfl, hxx⟩

/-- A bounded rational SLC loop terminates if and only if it admits a linear ranking function
(`main.tex:539`). -/
theorem bounded_slc_terminating_iff_exists_isLRF {L : SLCLoop ℚ m n} (hb : L.IsBounded) :
    Relation.Terminating L.step ↔ ∃ ρ : AffineFun ℚ n, IsLRF L.step ρ := by
  constructor
  · intro hterm
    by_cases hne : ∃ x₀ x₀', L.step x₀ x₀'
    · obtain ⟨x₀, x₀', hx₀⟩ := hne
      have hno_w : ¬ Nonempty (DispWitness L.toDisp 1) := by
        rintro ⟨w⟩
        have hbD : L.toDisp.IsBounded := (L.isBounded_iff_toDisp).mp hb
        have hneD : ∃ x y, L.toDisp.mem x y :=
          ⟨x₀, x₀' - x₀, (L.step_iff_toDisp_mem x₀ x₀').mp hx₀⟩
        obtain ⟨hinit, hstep⟩ := isDispChain_iff.mp w.isChain
        have ⟨hy0, _⟩ := recession_eq_zero_of_isBounded hbD hneD (hstep 0)
        have hmem0 : L.toDisp.mem w.state 0 := hy0 ▸ hinit
        have hfix : L.step w.state w.state := by
          rw [L.step_iff_toDisp_mem, sub_self]
          exact hmem0
        exact ((bounded_slc_not_terminating_iff_exists_fixpoint hb).mpr ⟨w.state, hfix⟩) hterm
      obtain ⟨ρ, hρ⟩ := (exists_isMPhiRF_iff_not_dispWitness L 1).mpr hno_w
      have hρeq : ρ = fun _ : Fin 1 ↦ ρ 0 := funext fun i ↦ by fin_cases i; rfl
      rw [hρeq] at hρ
      exact ⟨ρ 0, (isMPhiRF_one_iff_isLRF (R := L.step) (ρ 0)).mp hρ⟩
    · push Not at hne
      refine ⟨AffineFun.zero, ?_⟩
      rw [isLRF_iff]
      intro x x' hstep
      exact (hne x x' hstep).elim
  · rintro ⟨ρ, hρ⟩
    exact terminating_of_isLRF hρ

/-- For a bounded rational SLC loop, having an MΦRF of any depth collapses to having a depth-1
LRF (`main.tex:539`). -/
theorem bounded_slc_exists_isMPhiRF_iff_exists_isLRF {L : SLCLoop ℚ m n} (hb : L.IsBounded) :
    (∃ d, ∃ ρ : Fin d → AffineFun ℚ n, IsMPhiRF L.step ρ) ↔
      ∃ ρ : AffineFun ℚ n, IsLRF L.step ρ := by
  constructor
  · rintro ⟨d, ρ, hρ⟩
    exact (bounded_slc_terminating_iff_exists_isLRF hb).mp (terminating_of_isMPhiRF hρ)
  · rintro ⟨ρ, hρ⟩
    exact ⟨1, fun _ ↦ ρ, (isMPhiRF_one_iff_isLRF (R := L.step) ρ).mpr hρ⟩

end BoundedLoops

/-! ### Unbounded MΦRF Depth Dependence on Coefficients (`main.tex:469-475`) -/

section SpiralDepth

/-- Two-variable, 5-constraint rational SLC loop whose displacement map acts on `(x, y)` as
`(x' - x, y' - y) = (k*x - y, x + k*y)` under guard `x ≥ 1`. This family witnesses that no upper
bound on MΦRF depth can depend solely on the numbers of variables and constraints
(`main.tex:469-475`). -/
def spiralLoop (k : ℕ) : SLCLoop ℚ 5 2 where
  matX := ![
    ![-1, 0],
    ![(k : ℚ) + 1, -1],
    ![-((k : ℚ) + 1), 1],
    ![1, (k : ℚ) + 1],
    ![-1, -((k : ℚ) + 1)]
  ]
  matX' := ![
    ![0, 0],
    ![-1, 0],
    ![1, 0],
    ![0, -1],
    ![0, 1]
  ]
  rhs := ![-1, 0, 0, 0, 0]

/-- Explicit characterization of transitions of `spiralLoop k`. -/
theorem spiralLoop_step_iff (k : ℕ) (x x' : Fin 2 → ℚ) :
    (spiralLoop k).step x x' ↔
      1 ≤ x 0 ∧
        x' 0 = ((k : ℚ) + 1) * x 0 - x 1 ∧
        x' 1 = x 0 + ((k : ℚ) + 1) * x 1 := by
  rw [SLCLoop.step_iff]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    simp [spiralLoop, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1 h2 h3 h4
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hx0, hx'0, hx'1⟩ i
    fin_cases i <;>
      simp [spiralLoop, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      linarith

/-- Explicit characterization of displacement membership for `(spiralLoop k).toDisp`. -/
theorem spiralLoop_toDisp_mem_iff (k : ℕ) (x y : Fin 2 → ℚ) :
    (spiralLoop k).toDisp.mem x y ↔
      1 ≤ x 0 ∧
        y 0 = (k : ℚ) * x 0 - x 1 ∧
        y 1 = x 0 + (k : ℚ) * x 1 := by
  have h := (spiralLoop k).step_iff_toDisp_mem x (x + y)
  rw [add_sub_cancel_left] at h
  rw [← h, spiralLoop_step_iff]
  simp only [Pi.add_apply]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, by linarith, by linarith⟩

/-- Explicit characterization of the recession cone of `(spiralLoop k).toDisp`. -/
theorem spiralLoop_toDisp_homMem_iff (k : ℕ) (u v : Fin 2 → ℚ) :
    (spiralLoop k).toDisp.homMem u v ↔
      0 ≤ u 0 ∧
        v 0 = (k : ℚ) * u 0 - u 1 ∧
        v 1 = u 0 + (k : ℚ) * u 1 := by
  have hbase : (spiralLoop k).toDisp.mem ![1, 0] ![(k : ℚ), 1] := by
    rw [spiralLoop_toDisp_mem_iff]
    simp
  rw [DispLoop.homMem_iff_forall_mem hbase]
  constructor
  · intro hall
    have h1 := (spiralLoop_toDisp_mem_iff k _ _).mp (hall 1 zero_le_one)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_add] at h1
    refine ⟨?_, by linarith, by linarith⟩
    by_contra hu0
    push Not at hu0
    let t : ℚ := 1 / (-u 0)
    have ht0 : 0 ≤ t := div_nonneg zero_le_one (by linarith)
    have ht := ((spiralLoop_toDisp_mem_iff k _ _).mp (hall t ht0)).1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at ht
    have hmul : t * (-u 0) = 1 := div_mul_cancel₀ 1 (by linarith)
    linarith
  · rintro ⟨hu0, hv0, hv1⟩ t ht
    rw [spiralLoop_toDisp_mem_iff]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_add]
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

private def toComplex (v : Fin 2 → ℚ) : ℂ :=
  ⟨(v 0 : ℝ), (v 1 : ℝ)⟩

private def spiralRot (k : ℕ) (v : Fin 2 → ℚ) : Fin 2 → ℚ :=
  ![(k : ℚ) * v 0 - v 1, v 0 + (k : ℚ) * v 1]

private theorem toComplex_spiralRot (k : ℕ) (v : Fin 2 → ℚ) :
    toComplex (spiralRot k v) = ((k : ℂ) + Complex.I) * toComplex v := by
  apply Complex.ext
  · simp [toComplex, spiralRot]
  · simp [toComplex, spiralRot]
    ring

private theorem toComplex_mul_step (k : ℕ) {u v : Fin 2 → ℚ}
    (hv0 : v 0 = (k : ℚ) * u 0 - u 1) (hv1 : v 1 = u 0 + (k : ℚ) * u 1) :
    toComplex v = ((k : ℂ) + Complex.I) * toComplex u := by
  have hv : v = spiralRot k u := by
    ext i
    fin_cases i <;> simp [spiralRot, hv0, hv1]
  rw [hv, toComplex_spiralRot]

private theorem sqrt_sum_sq_factor {a b : ℝ} (ha : 0 < a) :
    Real.sqrt (a ^ 2 + b ^ 2) = a * Real.sqrt (1 + (b / a) ^ 2) := by
  have ha_ne : a ≠ 0 := ne_of_gt ha
  calc Real.sqrt (a ^ 2 + b ^ 2)
      = Real.sqrt (a ^ 2 * (1 + (b / a) ^ 2)) := by
          congr 1
          field_simp
    _ = Real.sqrt (a ^ 2) * Real.sqrt (1 + (b / a) ^ 2) := Real.sqrt_mul (sq_nonneg a) _
    _ = a * Real.sqrt (1 + (b / a) ^ 2) := by rw [Real.sqrt_sq (le_of_lt ha)]

private theorem spiralBase_polar {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℂ) + Complex.I) =
      (Real.sqrt ((k : ℝ) ^ 2 + 1) : ℂ) *
        Complex.exp ((Real.arctan (1 / (k : ℝ)) : ℂ) * Complex.I) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hsq_pos : 0 < 1 + (1 / (k : ℝ)) ^ 2 := by positivity
  have hsqrt_eq : Real.sqrt ((k : ℝ) ^ 2 + 1) = (k : ℝ) * Real.sqrt (1 + (1 / (k : ℝ)) ^ 2) := by
    simpa [one_pow] using sqrt_sum_sq_factor (a := (k : ℝ)) (b := 1) hk_pos
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_arctan, Real.sin_arctan]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.natCast_re, zero_mul]
    rw [hsqrt_eq]
    have hne : Real.sqrt (1 + (1 / (k : ℝ)) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsq_pos)
    field_simp
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_mul, Complex.natCast_im,
      mul_one, zero_add]
    rw [hsqrt_eq]
    have hne : Real.sqrt (1 + (1 / (k : ℝ)) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsq_pos)
    field_simp

private theorem polar_of_re_pos (z : ℂ) (hz : 0 < z.re) :
    z = (Real.sqrt (z.re ^ 2 + z.im ^ 2) : ℂ) *
      Complex.exp ((Real.arctan (z.im / z.re) : ℂ) * Complex.I) := by
  have hre_ne : z.re ≠ 0 := ne_of_gt hz
  have hsq_pos : 0 < 1 + (z.im / z.re) ^ 2 := by positivity
  have hsqrt_eq : Real.sqrt (z.re ^ 2 + z.im ^ 2) = z.re * Real.sqrt (1 + (z.im / z.re) ^ 2) :=
    sqrt_sum_sq_factor hz
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_arctan, Real.sin_arctan]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul]
    rw [hsqrt_eq]
    have hne : Real.sqrt (1 + (z.im / z.re) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsq_pos)
    field_simp
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_mul, mul_one]
    rw [hsqrt_eq]
    have hne : Real.sqrt (1 + (z.im / z.re) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsq_pos)
    field_simp
    ring

private theorem exp_pow_re_eq (r : ℝ) (α : ℝ) (m : ℕ) :
    (((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) ^ m).re = r ^ m * Real.cos ((m : ℝ) * α) := by
  rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
  have hexp : (m : ℂ) * ((α : ℂ) * Complex.I) = (((m : ℝ) * α : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul]

private theorem exp_pow_mul_re_eq (r R α θ : ℝ) (m : ℕ) :
    (((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) ^ m *
      ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re =
      r ^ m * R * Real.cos (θ + (m : ℝ) * α) := by
  rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
  have hmul :
      ((r ^ m : ℝ) : ℂ) * Complex.exp ((m : ℂ) * ((α : ℂ) * Complex.I)) *
        ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      ((r ^ m * R : ℝ) : ℂ) * Complex.exp (((θ + (m : ℝ) * α : ℝ) : ℂ) * Complex.I) := by
    calc ((r ^ m : ℝ) : ℂ) * Complex.exp ((m : ℂ) * ((α : ℂ) * Complex.I)) *
            ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        = (((r ^ m : ℝ) : ℂ) * (R : ℂ)) *
            (Complex.exp ((θ : ℂ) * Complex.I) *
              Complex.exp ((m : ℂ) * ((α : ℂ) * Complex.I))) := by ring
      _ = ((r ^ m * R : ℝ) : ℂ) *
            Complex.exp ((θ : ℂ) * Complex.I + (m : ℂ) * ((α : ℂ) * Complex.I)) := by
          rw [Complex.ofReal_mul, ← Complex.exp_add]
      _ = ((r ^ m * R : ℝ) : ℂ) *
            Complex.exp (((θ + (m : ℝ) * α : ℝ) : ℂ) * Complex.I) := by
          congr 2
          push_cast
          ring
  rw [hmul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul]

/-- For every `k ≥ 1` and `d ≤ k`, `spiralLoop k` admits no MΦRF of depth `d`
(`main.tex:469-475`). -/
theorem spiralLoop_no_mPhiRF_of_le {k : ℕ} (hk : 1 ≤ k) {d : ℕ} (hd : d ≤ k) :
    ¬ ∃ ρ : Fin d → AffineFun ℚ 2, IsMPhiRF (spiralLoop k).step ρ := by
  rw [exists_isMPhiRF_iff_not_dispWitness]
  push Not
  let x₀ : Fin 2 → ℚ := ![1, 0]
  let seq : ℕ → Fin 2 → ℚ := fun j ↦ (spiralRot k)^[j + 1] x₀
  have hseq_complex : ∀ j : ℕ, toComplex (seq j) = ((k : ℂ) + Complex.I) ^ (j + 1) := by
    intro j
    induction j with
    | zero =>
      simp only [seq, zero_add, Function.iterate_one, toComplex_spiralRot, pow_one]
      have hx : toComplex x₀ = 1 := by
        apply Complex.ext <;> simp [toComplex, x₀]
      rw [hx, mul_one]
    | succ j ih =>
      have hstep : seq (j + 1) = spiralRot k (seq j) := Function.iterate_succ_apply' _ _ _
      rw [hstep, toComplex_spiralRot, ih]
      ring
  have hseq_pos : ∀ j : ℕ, j < k → 0 ≤ (seq j) 0 := by
    intro j hj
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hα_nonneg : 0 ≤ Real.arctan (1 / (k : ℝ)) :=
      Real.arctan_nonneg.mpr (by positivity)
    have hα_le : Real.arctan (1 / (k : ℝ)) ≤ 1 / (k : ℝ) :=
      Real.arctan_le_self (by positivity)
    have hj_le : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
    have hprod_nonneg : 0 ≤ ((j + 1 : ℕ) : ℝ) * Real.arctan (1 / (k : ℝ)) := by positivity
    have hprod_le : ((j + 1 : ℕ) : ℝ) * Real.arctan (1 / (k : ℝ)) ≤ 1 := by
      calc ((j + 1 : ℕ) : ℝ) * Real.arctan (1 / (k : ℝ))
          ≤ (k : ℝ) * (1 / (k : ℝ)) :=
            mul_le_mul hj_le hα_le hα_nonneg (le_of_lt hk_pos)
        _ = 1 := mul_one_div_cancel (ne_of_gt hk_pos)
    have hcos_pos : 0 < Real.cos (((j + 1 : ℕ) : ℝ) * Real.arctan (1 / (k : ℝ))) :=
      Real.cos_pos_of_le_one (by rwa [abs_of_nonneg hprod_nonneg])
    have hr_pos : 0 < Real.sqrt ((k : ℝ) ^ 2 + 1) := by positivity
    have hre : ((seq j) 0 : ℝ) =
        (Real.sqrt ((k : ℝ) ^ 2 + 1)) ^ (j + 1) *
          Real.cos (((j + 1 : ℕ) : ℝ) * Real.arctan (1 / (k : ℝ))) := by
      have hc := hseq_complex j
      rw [spiralBase_polar hk] at hc
      have hre' := congrArg Complex.re hc
      rw [exp_pow_re_eq] at hre'
      exact hre'
    have hreal_nonneg : (0 : ℝ) ≤ ((seq j) 0 : ℝ) := by
      rw [hre]
      positivity
    exact_mod_cast hreal_nonneg
  refine ⟨⟨x₀, fun j ↦ seq j.val, isDispChain_iff.mpr ⟨?_, ?_⟩⟩⟩
  · rw [spiralLoop_toDisp_mem_iff]
    refine ⟨by simp [x₀], ?_, ?_⟩ <;> simp [seq, spiralRot, x₀]
  · intro j
    rw [spiralLoop_toDisp_homMem_iff]
    have hstep : seq (j.val + 1) = spiralRot k (seq j.val) := Function.iterate_succ_apply' _ _ _
    refine ⟨hseq_pos j.val (lt_of_lt_of_le j.isLt hd), ?_, ?_⟩
    · simp [Fin.val_succ, hstep, spiralRot]
    · simp [Fin.val_succ, hstep, spiralRot]

/-- For every `k ≥ 1`, `spiralLoop k` admits an MΦRF of depth `7 * k` (hence terminates). -/
theorem spiralLoop_exists_mPhiRF {k : ℕ} (hk : 1 ≤ k) :
    ∃ ρ : Fin (7 * k) → AffineFun ℚ 2, IsMPhiRF (spiralLoop k).step ρ := by
  rw [exists_isMPhiRF_iff_not_dispWitness]
  rintro ⟨w⟩
  obtain ⟨hw_init, hw_step⟩ := isDispChain_iff.mp w.isChain
  have hmem := (spiralLoop_toDisp_mem_iff k w.state (w.disps 0)).mp hw_init
  have hpow : ∀ (j : ℕ) (hj : j ≤ 7 * k),
      toComplex (w.disps ⟨j, Nat.lt_succ_of_le hj⟩) =
        ((k : ℂ) + Complex.I) ^ (j + 1) * toComplex w.state := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [pow_one]
      exact toComplex_mul_step k hmem.2.1 hmem.2.2
    | succ j ih =>
      intro hj
      have hj' : j < 7 * k := Nat.lt_of_succ_le hj
      have hhom := (spiralLoop_toDisp_homMem_iff k _ _).mp (hw_step ⟨j, hj'⟩)
      have hmul := toComplex_mul_step k hhom.2.1 hhom.2.2
      have hcast : (⟨j, hj'⟩ : Fin (7 * k)).castSucc = ⟨j, Nat.lt_succ_of_le (le_of_lt hj')⟩ := rfl
      have hsucc : (⟨j, hj'⟩ : Fin (7 * k)).succ = ⟨j + 1, Nat.lt_succ_of_le hj⟩ := rfl
      rw [hcast, hsucc] at hmul
      rw [hmul, ih (le_of_lt hj'), ← mul_assoc, ← pow_succ']
  have hz_re : (0 : ℝ) < (toComplex w.state).re := by
    simp only [toComplex]
    have h1 : (1 : ℝ) ≤ (w.state 0 : ℝ) := by exact_mod_cast hmem.1
    linarith
  let α : ℝ := Real.arctan (1 / (k : ℝ))
  let θ : ℝ := Real.arctan ((toComplex w.state).im / (toComplex w.state).re)
  let r : ℝ := Real.sqrt ((k : ℝ) ^ 2 + 1)
  let R : ℝ := Real.sqrt ((toComplex w.state).re ^ 2 + (toComplex w.state).im ^ 2)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hr_pos : 0 < r := by positivity
  have hR_pos : 0 < R := by positivity
  have hα_pos : 0 < α := Real.arctan_pos.mpr (by positivity)
  have hα_le_pi4 : α ≤ Real.pi / 4 := by
    rw [← Real.arctan_one]
    exact Real.arctan_le_arctan_iff.mpr (div_le_one_of_le₀ hk_ge1 (le_of_lt hk_pos))
  have hα_ge : 1 / (2 * (k : ℝ)) ≤ α := by
    have hsin_le : Real.sin α ≤ α := Real.sin_le (le_of_lt hα_pos)
    have hsin_eq : Real.sin α = 1 / r := by
      have hsq : Real.sqrt ((k : ℝ) ^ 2 + 1) = (k : ℝ) * Real.sqrt (1 + (1 / (k : ℝ)) ^ 2) := by
        simpa [one_pow] using sqrt_sum_sq_factor (a := (k : ℝ)) (b := 1) hk_pos
      simp only [α, r, Real.sin_arctan, hsq]
      have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
      have hs_ne : Real.sqrt (1 + (1 / (k : ℝ)) ^ 2) ≠ 0 := by positivity
      field_simp
    have hr_le : r ≤ 2 * (k : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have hdiv : 1 / (2 * (k : ℝ)) ≤ 1 / r :=
      one_div_le_one_div_of_le hr_pos hr_le
    linarith
  have hθ_gt : -(Real.pi / 2) < θ := Real.neg_pi_div_two_lt_arctan _
  have hθ_lt : θ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hex : ∃ m : ℕ, Real.pi / 2 < θ + (m : ℝ) * α := by
    refine ⟨7 * k, ?_⟩
    have hstep : (7 : ℝ) / 2 ≤ ((7 * k : ℕ) : ℝ) * α := by
      have hcast : ((7 * k : ℕ) : ℝ) = 7 * (k : ℝ) := by push_cast; ring
      rw [hcast]
      calc (7 : ℝ) / 2 = (7 * (k : ℝ)) * (1 / (2 * (k : ℝ))) := by field_simp
        _ ≤ (7 * (k : ℝ)) * α := mul_le_mul_of_nonneg_left hα_ge (by positivity)
    linarith
  classical
  let m₀ : ℕ := Nat.find hex
  have hm₀_gt : Real.pi / 2 < θ + (m₀ : ℝ) * α := Nat.find_spec hex
  have hm₀_pos : 0 < m₀ := by
    by_contra h0
    have hm0 : m₀ = 0 := by omega
    rw [hm0] at hm₀_gt
    simp only [Nat.cast_zero, zero_mul, add_zero] at hm₀_gt
    linarith
  have hm₀_le : m₀ ≤ 7 * k := by
    apply Nat.find_min' hex
    have hstep : (7 : ℝ) / 2 ≤ ((7 * k : ℕ) : ℝ) * α := by
      have hcast : ((7 * k : ℕ) : ℝ) = 7 * (k : ℝ) := by push_cast; ring
      rw [hcast]
      calc (7 : ℝ) / 2 = (7 * (k : ℝ)) * (1 / (2 * (k : ℝ))) := by field_simp
        _ ≤ (7 * (k : ℝ)) * α := mul_le_mul_of_nonneg_left hα_ge (by positivity)
    linarith
  have hprev_le : θ + ((m₀ - 1 : ℕ) : ℝ) * α ≤ Real.pi / 2 := by
    have hmin := Nat.find_min hex (show m₀ - 1 < m₀ by omega)
    linarith
  have hm₀_lt : θ + (m₀ : ℝ) * α < Real.pi + Real.pi / 2 := by
    have hcast : (m₀ : ℝ) = ((m₀ - 1 : ℕ) : ℝ) + 1 := by
      have : m₀ = (m₀ - 1) + 1 := by omega
      exact_mod_cast this
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    rw [hcast]
    linarith
  have hcos_neg : Real.cos (θ + (m₀ : ℝ) * α) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hm₀_gt hm₀_lt
  have hre_eq : ((w.disps ⟨m₀ - 1, by omega⟩) 0 : ℝ) =
      r ^ m₀ * R * Real.cos (θ + (m₀ : ℝ) * α) := by
    have hp := hpow (m₀ - 1) (by omega)
    have hsub : m₀ - 1 + 1 = m₀ := by omega
    rw [hsub, spiralBase_polar hk, polar_of_re_pos (toComplex w.state) hz_re] at hp
    have hre' := congrArg Complex.re hp
    rw [exp_pow_mul_re_eq] at hre'
    exact hre'
  have hnonneg : (0 : ℚ) ≤ (w.disps ⟨m₀ - 1, by omega⟩) 0 := by
    have hhom := (spiralLoop_toDisp_homMem_iff k _ _).mp
      (hw_step ⟨m₀ - 1, by omega⟩)
    exact hhom.1
  have hreal_nonneg : (0 : ℝ) ≤ ((w.disps ⟨m₀ - 1, by omega⟩) 0 : ℝ) := by
    exact_mod_cast hnonneg
  have hneg : r ^ m₀ * R * Real.cos (θ + (m₀ : ℝ) * α) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hcos_neg
  linarith

/-- No upper bound on MΦRF depth can depend solely on the number of variables and constraints
(`main.tex:469-475`): for every bound `B`, there is a 2-variable, 5-constraint rational SLC loop
that admits an MΦRF yet admits no MΦRF of depth `≤ B`. -/
theorem no_depth_bound_of_vars_and_constraints (B : ℕ) :
    ∃ L : SLCLoop ℚ 5 2,
      (∃ d, ∃ ρ : Fin d → AffineFun ℚ 2, IsMPhiRF L.step ρ) ∧
      ∀ d ≤ B, ¬ ∃ ρ : Fin d → AffineFun ℚ 2, IsMPhiRF L.step ρ := by
  let k := max B 1
  have hk : 1 ≤ k := le_max_right B 1
  have hBk : B ≤ k := le_max_left B 1
  refine ⟨spiralLoop k, ⟨7 * k, spiralLoop_exists_mPhiRF hk⟩, fun d hd ↦
    spiralLoop_no_mPhiRF_of_le hk (le_trans hd hBk)⟩

end SpiralDepth

end

end Papers.arxiv_2109_04630
