module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuheng Liu, Xiyue Huang, Pavlos
   Protopapas, "Residual-based error bound for physics-informed neural networks",
   arXiv:2306.03786 (v1), https://arxiv.org/abs/2306.03786v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2306_03786.LinearSystemODE

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2306_03786.Operators

/-!
# Section 7.2: Six-Dimensional Linear ODE System Verification

This module formalizes the Section 7.2 (`section:high-dimension`, `ms.tex:611–627`)
6-dimensional linear ODE system verification model of Shuheng Liu, Xiyue Huang, and Pavlos
Protopapas, *Residual-Based Error Bound for Physics-Informed Neural Networks*
(`arXiv:2306.03786v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Modal trajectory and Jordan canonical matrix (`ms.tex:615, 618`)**:
   `sec72BlockSizes`, `sec72Eigenvalues`, `sec72RealEigenvalues`, `sec72RealJordan`,
   `sec72ModalSol`, `sec72ModalForcing`, and `sec72_modal_ode`.
2. **Invertible and orthogonal similarity bounds (`ms.tex:614–627`, Algorithm 3)**:
   `sec72_system_bounds` for general $P \in \mathrm{GL}_6(\mathbb{R})$,
   `sec72_orthogonal_system_bounds` for orthogonal similarity matrices $P \in O(6)$
   (complexified to $P_{\mathbb{C}} \in U(6)$ with $\kappa_2(P_{\mathbb{C}}) = 1$), and the
   explicit non-identity witness `sec72_orthogonal_witness`.

## Main declarations

* `Papers.arxiv_2306_03786.sec72BlockSizes`,
  `Papers.arxiv_2306_03786.sec72Eigenvalues`,
  `Papers.arxiv_2306_03786.sec72RealEigenvalues`,
  `Papers.arxiv_2306_03786.sec72RealJordan`,
  `Papers.arxiv_2306_03786.sec72ModalSol`,
  `Papers.arxiv_2306_03786.sec72ModalForcing`.
* `Papers.arxiv_2306_03786.sec72_modal_ode`,
  `Papers.arxiv_2306_03786.sec72_system_bounds`,
  `Papers.arxiv_2306_03786.sec72_orthogonal_system_bounds`,
  `Papers.arxiv_2306_03786.sec72_orthogonal_witness`.

## Source correspondence

* `ms.tex` Section 7.2 (`section:high-dimension`, lines 611–627).

## Formalization Notes

None in this module (see `ErrataCounterexamples.lean` and `README.md` (`## Formalization Notes`)
for paper-level errata).
-/

public section

namespace Papers.arxiv_2306_03786

open MeasureTheory Set Filter
open scoped Matrix Topology

/-- Jordan block sizes $(3, 2, 1)$ for the 6D system in Section 7.2 (`ms.tex:615`). -/
@[nolint defsWithUnderscore]
def sec72BlockSizes : Fin 3 → ℕ := ![3, 2, 1]

/-- Eigenvalues $(4, 3, 2)$ of the three Jordan blocks in Section 7.2 (`ms.tex:615`). -/
@[nolint defsWithUnderscore]
def sec72Eigenvalues : Fin 3 → ℂ := ![(4 : ℂ), (3 : ℂ), (2 : ℂ)]

/-- Real eigenvalues $(4, 3, 2)$ of the three Jordan blocks in Section 7.2 (`ms.tex:615`). -/
@[nolint defsWithUnderscore]
def sec72RealEigenvalues : Fin 3 → ℝ := ![4, 3, 2]

/-- Real $6 \times 6$ Jordan canonical matrix $J = \mathrm{diag}(J_1(4), J_2(3), J_3(2))$
(`ms.tex:615`). -/
@[nolint defsWithUnderscore]
noncomputable def sec72RealJordan : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.jordanNormalMatrix sec72BlockSizes sec72RealEigenvalues (by decide)

/-- Manufactured modal solution
$\mathbf{w}(t) = (\sin t, \ln(t + 1), t + 1, t^2, e^t, \cos t)^T$ in Section 7.2 (`ms.tex:618`). -/
@[nolint defsWithUnderscore]
noncomputable def sec72ModalSol (t : ℝ) : Fin 6 → ℝ :=
  ![Real.sin t, Real.log (t + 1), t + 1, t ^ 2, Real.exp t, Real.cos t]

/-- Manufactured modal forcing vector in Section 7.2 (`ms.tex:618`). -/
@[nolint defsWithUnderscore]
noncomputable def sec72ModalForcing (t : ℝ) : Fin 6 → ℝ :=
  ![Real.cos t + 4 * Real.sin t + Real.log (t + 1),
    (t + 1)⁻¹ + 4 * Real.log (t + 1) + (t + 1),
    4 * t + 5,
    2 * t + 3 * t ^ 2 + Real.exp t,
    4 * Real.exp t,
    2 * Real.cos t - Real.sin t]

private lemma sec72RealJordan_mulVec (w : Fin 6 → ℝ) :
    sec72RealJordan *ᵥ w =
      ![4 * w 0 + w 1, 4 * w 1 + w 2, 4 * w 2, 3 * w 3 + w 4, 3 * w 4, 2 * w 5] := by
  let hsum : ∑ k : Fin 3, sec72BlockSizes k = 6 := by decide
  let e : (Σ k : Fin 3, Fin (sec72BlockSizes k)) ≃ Fin 6 :=
    finSigmaFinEquiv.trans (finCongr hsum)
  let i00 : Fin (sec72BlockSizes 0) := ⟨0, by decide⟩
  let i01 : Fin (sec72BlockSizes 0) := ⟨1, by decide⟩
  let i02 : Fin (sec72BlockSizes 0) := ⟨2, by decide⟩
  let i10 : Fin (sec72BlockSizes 1) := ⟨0, by decide⟩
  let i11 : Fin (sec72BlockSizes 1) := ⟨1, by decide⟩
  let i20 : Fin (sec72BlockSizes 2) := ⟨0, by decide⟩
  have he00 : e ⟨0, i00⟩ = 0 := by decide
  have he01 : e ⟨0, i01⟩ = 1 := by decide
  have he02 : e ⟨0, i02⟩ = 2 := by decide
  have he10 : e ⟨1, i10⟩ = 3 := by decide
  have he11 : e ⟨1, i11⟩ = 4 := by decide
  have he20 : e ⟨2, i20⟩ = 5 := by decide
  have hmul_row : ∀ (k : Fin 3) (a : Fin (sec72BlockSizes k)),
      (sec72RealJordan *ᵥ w) (e ⟨k, a⟩) =
        ∑ l : Fin (sec72BlockSizes k),
          Matrix.upperJordanBlock (sec72BlockSizes k) (sec72RealEigenvalues k) a l *
            w (e ⟨k, l⟩) := by
    intro k a
    rw [Matrix.mulVec, dotProduct, ← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single k]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      change Matrix.jordanNormalMatrix sec72BlockSizes sec72RealEigenvalues hsum
          (Fin.cast hsum (finSigmaFinEquiv ⟨k, a⟩))
          (Fin.cast hsum (finSigmaFinEquiv ⟨k, l⟩)) * w (e ⟨k, l⟩) = _
      rw [Matrix.jordanNormalMatrix_apply_same]
    · intro k' _ hk'
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      change Matrix.jordanNormalMatrix sec72BlockSizes sec72RealEigenvalues hsum
          (Fin.cast hsum (finSigmaFinEquiv ⟨k, a⟩))
          (Fin.cast hsum (finSigmaFinEquiv ⟨k', l⟩)) * w (e ⟨k', l⟩) = 0
      rw [Matrix.jordanNormalMatrix_apply_ne _ _ hsum hk'.symm, zero_mul]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ k))
  have hsum0 : ∀ g : Fin (sec72BlockSizes 0) → ℝ,
      ∑ l : Fin (sec72BlockSizes 0), g l = g i00 + g i01 + g i02 := by
    intro g
    let equiv0 : Fin 3 ≃ Fin (sec72BlockSizes 0) := finCongr (by decide)
    rw [← equiv0.sum_comp, Fin.sum_univ_three]
    rfl
  have hsum1 : ∀ g : Fin (sec72BlockSizes 1) → ℝ,
      ∑ l : Fin (sec72BlockSizes 1), g l = g i10 + g i11 := by
    intro g
    let equiv1 : Fin 2 ≃ Fin (sec72BlockSizes 1) := finCongr (by decide)
    rw [← equiv1.sum_comp, Fin.sum_univ_two]
    rfl
  have hsum2 : ∀ g : Fin (sec72BlockSizes 2) → ℝ,
      ∑ l : Fin (sec72BlockSizes 2), g l = g i20 := by
    intro g
    let equiv2 : Fin 1 ≃ Fin (sec72BlockSizes 2) := finCongr (by decide)
    rw [← equiv2.sum_comp, Fin.sum_univ_one]
    rfl
  ext i
  fin_cases i
  · change (sec72RealJordan *ᵥ w) 0 = 4 * w 0 + w 1
    rw [← he00, ← he01, hmul_row 0 i00, hsum0]
    simp [Matrix.upperJordanBlock_apply, sec72RealEigenvalues, he00, he01,
      Fin.ext_iff, i00, i01, i02]
  · change (sec72RealJordan *ᵥ w) 1 = 4 * w 1 + w 2
    rw [← he01, ← he02, hmul_row 0 i01, hsum0]
    simp [Matrix.upperJordanBlock_apply, sec72RealEigenvalues, he01, he02,
      Fin.ext_iff, i00, i01, i02]
  · change (sec72RealJordan *ᵥ w) 2 = 4 * w 2
    rw [← he02, hmul_row 0 i02, hsum0]
    simp [Matrix.upperJordanBlock_apply, sec72RealEigenvalues, he02,
      Fin.ext_iff, i00, i01, i02]
  · change (sec72RealJordan *ᵥ w) 3 = 3 * w 3 + w 4
    rw [← he10, ← he11, hmul_row 1 i10, hsum1]
    simp [Matrix.upperJordanBlock_apply, sec72RealEigenvalues, he10, he11,
      Fin.ext_iff, i10, i11]
  · change (sec72RealJordan *ᵥ w) 4 = 3 * w 4
    rw [← he11, hmul_row 1 i11, hsum1]
    simp [Matrix.upperJordanBlock_apply, sec72RealEigenvalues, he11,
      Fin.ext_iff, i10, i11]
  · change (sec72RealJordan *ᵥ w) 5 = 2 * w 5
    rw [← he20, hmul_row 2 i20, hsum2]
    simp [Matrix.upperJordanBlock_apply, sec72RealEigenvalues, he20]

/-- The modal trajectory `sec72ModalSol` satisfies $\mathbf{w}(0) = (0, 0, 1, 0, 1, 1)^T$ and
$\mathbf{w}'(t) + J\mathbf{w}(t) = \mathbf{f}_{\mathrm{modal}}(t)$ on $[0, 1]$ (`ms.tex:618`). -/
theorem sec72_modal_ode :
    sec72ModalSol 0 = ![0, 0, 1, 0, 1, 1] ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt sec72ModalSol
          (-(sec72RealJordan *ᵥ sec72ModalSol t) + sec72ModalForcing t) t := by
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i <;> simp [sec72ModalSol]
  · intro t ht
    have ht1 : t + 1 ≠ 0 := by linarith [ht.1]
    have hd0 : HasDerivAt (fun s : ℝ ↦ Real.sin s) (Real.cos t) t := Real.hasDerivAt_sin t
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.log (s + 1)) ((t + 1)⁻¹ * 1) t := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_log ht1).comp t ((hasDerivAt_id' t).add_const (1 : ℝ))
    have hd2 : HasDerivAt (fun s : ℝ ↦ s + 1) 1 t := (hasDerivAt_id' t).add_const (1 : ℝ)
    have hd3 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t ^ (2 - 1)) t := hasDerivAt_pow 2 t
    have hd4 : HasDerivAt (fun s : ℝ ↦ Real.exp s) (Real.exp t) t := Real.hasDerivAt_exp t
    have hd5 : HasDerivAt (fun s : ℝ ↦ Real.cos s) (-Real.sin t) t := Real.hasDerivAt_cos t
    have hpi : HasDerivAt sec72ModalSol
        ![Real.cos t, (t + 1)⁻¹ * 1, 1, 2 * t ^ (2 - 1), Real.exp t, -Real.sin t] t := by
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      fin_cases i <;> assumption
    convert hpi using 1
    ext i
    rw [Pi.add_apply, Pi.neg_apply, sec72RealJordan_mulVec]
    fin_cases i <;> simp [sec72ModalSol, sec72ModalForcing] <;> ring

private lemma sec72_complex_jordan_eq (P : (Matrix (Fin 6) (Fin 6) ℝ)ˣ) :
    let A : Matrix (Fin 6) (Fin 6) ℝ := P.val * sec72RealJordan * P.inv
    let PC : (Matrix (Fin 6) (Fin 6) ℂ)ˣ :=
      ⟨P.val.map (algebraMap ℝ ℂ), P.inv.map (algebraMap ℝ ℂ),
        by rw [← Matrix.map_mul]; simp, by rw [← Matrix.map_mul]; simp⟩
    PC.inv * A.map (algebraMap ℝ ℂ) * PC.val =
      Matrix.jordanNormalMatrix sec72BlockSizes sec72Eigenvalues (by decide) := by
  intro A PC
  have hmul : P.inv * A * P.val = sec72RealJordan := by
    calc
      P.inv * A * P.val = (P.inv * P.val) * sec72RealJordan * (P.inv * P.val) := by
        simp only [A, Matrix.mul_assoc]
      _ = sec72RealJordan := by simp
  have hmap : (P.inv * A * P.val).map (algebraMap ℝ ℂ) =
      PC.inv * A.map (algebraMap ℝ ℂ) * PC.val := by
    simp only [PC, Matrix.map_mul]
  rw [← hmap, hmul]
  have hre : ∀ k : Fin 3, algebraMap ℝ ℂ (sec72RealEigenvalues k) = sec72Eigenvalues k := by
    intro k
    fin_cases k <;> simp [sec72RealEigenvalues, sec72Eigenvalues]
  ext i j
  rw [Matrix.map_apply]
  dsimp only [sec72RealJordan]
  rw [Matrix.jordanNormalMatrix_apply, Matrix.jordanNormalMatrix_apply]
  dsimp only
  split_ifs with h
  · simp only [Matrix.upperJordanBlock_apply]
    split_ifs <;> simp [hre]
  · simp

private lemma sec72_modal_continuousOn :
    ContinuousOn sec72ModalSol (Icc 0 1) := by
  refine continuousOn_pi.mpr fun j ↦ ?_
  fin_cases j
  · exact Real.continuous_sin.continuousOn
  · refine ContinuousOn.log (continuous_id.add continuous_const).continuousOn fun t ht ↦ ?_
    linarith [ht.1]
  · exact (continuous_id.add continuous_const).continuousOn
  · exact (continuous_pow 2).continuousOn
  · exact Real.continuous_exp.continuousOn
  · exact Real.continuous_cos.continuousOn

private lemma sec72_transformed_modal_cont (P : Matrix (Fin 6) (Fin 6) ℝ) :
    ContinuousOn (fun t ↦ P *ᵥ sec72ModalSol t) (Icc 0 1) := by
  refine continuousOn_pi.mpr fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  refine continuousOn_finsetSum Finset.univ fun j _ ↦ continuousOn_const.mul ?_
  exact (continuous_apply j).comp_continuousOn sec72_modal_continuousOn

private lemma sec72_transformed_modal_ode (P : (Matrix (Fin 6) (Fin 6) ℝ)ˣ) :
    let A : Matrix (Fin 6) (Fin 6) ℝ := P.val * sec72RealJordan * P.inv
    let v : ℝ → Fin 6 → ℝ := fun t ↦ P.val *ᵥ sec72ModalSol t
    ∀ t ∈ Ico (0 : ℝ) 1,
      ∃ v', HasDerivWithinAt v v' (Ici t) t ∧ v' + A *ᵥ v t = P.val *ᵥ sec72ModalForcing t := by
  intro A v t ht
  obtain ⟨_, hmodal⟩ := sec72_modal_ode
  have hm := hmodal t (mem_Icc_of_Ico ht)
  refine ⟨P.val *ᵥ (-(sec72RealJordan *ᵥ sec72ModalSol t) + sec72ModalForcing t), ?_, ?_⟩
  · have hlin : HasDerivAt v
        (P.val *ᵥ (-(sec72RealJordan *ᵥ sec72ModalSol t) + sec72ModalForcing t)) t := by
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      have hcomp : ∀ j : Fin 6,
          HasDerivAt (fun s ↦ P.val i j * sec72ModalSol s j)
            (P.val i j * (-(sec72RealJordan *ᵥ sec72ModalSol t) + sec72ModalForcing t) j) t :=
        fun j ↦ ((hasDerivAt_pi.mp hm) j).const_mul (P.val i j)
      have hsum_deriv :
          HasDerivAt (fun s ↦ ∑ j : Fin 6, P.val i j * sec72ModalSol s j)
            (∑ j : Fin 6, P.val i j *
              (-(sec72RealJordan *ᵥ sec72ModalSol t) + sec72ModalForcing t) j) t :=
        HasDerivAt.fun_sum fun j _ ↦ hcomp j
      simpa only [v, Matrix.mulVec, dotProduct] using hsum_deriv
    exact hlin.hasDerivWithinAt
  · dsimp only [v]
    rw [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hAP : A * P.val = P.val * sec72RealJordan := by
      calc
        A * P.val = P.val * sec72RealJordan * (P.inv * P.val) := by
          simp only [A, Matrix.mul_assoc]
        _ = P.val * sec72RealJordan := by simp
    rw [hAP]
    ext i
    simp

private lemma sec72_system_bounds_core (P : (Matrix (Fin 6) (Fin 6) ℝ)ˣ)
    {u r : ℝ → Fin 6 → ℝ}
    (h0 : u 0 = P.val *ᵥ ![0, 0, 1, 0, 1, 1])
    (hu_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt u (-((P.val * sec72RealJordan * P.inv) *ᵥ u t) +
        (P.val *ᵥ sec72ModalForcing t + r t)) t) :
    let v : ℝ → Fin 6 → ℝ := fun t ↦ P.val *ᵥ sec72ModalSol t
    let A : Matrix (Fin 6) (Fin 6) ℝ := P.val * sec72RealJordan * P.inv
    ContinuousOn u (Icc 0 1) ∧ ContinuousOn v (Icc 0 1) ∧ u 0 = v 0 ∧
      (∀ t ∈ Ico (0 : ℝ) 1,
        ∃ v', HasDerivWithinAt v v' (Ici t) t ∧ v' + A *ᵥ v t = P.val *ᵥ sec72ModalForcing t) ∧
      (∀ t ∈ Ico (0 : ℝ) 1,
        ∃ u', HasDerivWithinAt u u' (Ici t) t ∧
          u' + A *ᵥ u t = P.val *ᵥ sec72ModalForcing t + r t) := by
  intro v A
  have hu_cont : ContinuousOn u (Icc 0 1) :=
    fun t ht ↦ (hu_eq t ht).continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn v (Icc 0 1) := sec72_transformed_modal_cont P.val
  have hv0 : u 0 = v 0 := by
    rw [h0]
    simp [v, sec72_modal_ode.1]
  have hv_ode := sec72_transformed_modal_ode P
  have hu_ode : ∀ t ∈ Ico (0 : ℝ) 1,
      ∃ u', HasDerivWithinAt u u' (Ici t) t ∧
        u' + A *ᵥ u t = P.val *ᵥ sec72ModalForcing t + r t := by
    intro t ht
    refine ⟨-(A *ᵥ u t) + (P.val *ᵥ sec72ModalForcing t + r t),
      (hu_eq t (mem_Icc_of_Ico ht)).hasDerivWithinAt, ?_⟩
    ext i
    simp
  exact ⟨hu_cont, hv_cont, hv0, hv_ode, hu_ode⟩

/-- Section 7.2 6D linear ODE system verification (`ms.tex:614–627`, Algorithm 3): for any
invertible real matrix $P \in \mathrm{GL}_6(\mathbb{R})$ with $A = P J P^{-1}$, exact solution
$\mathbf{v}(t) = P\mathbf{w}(t)$, forcing $\mathbf{f}(t) = P\mathbf{f}_{\mathrm{modal}}(t)$, and
any differentiable-on-$[0, 1]$ candidate $\mathbf{u}$ matching $\mathbf{u}(0) = \mathbf{v}(0)$,
both the componentwise bound $\pmb{\mathcal{B}}(t)$ and the Euclidean norm bound
$\mathcal{B}_2(t)$ hold on $[0, 1]$. -/
theorem sec72_system_bounds (P : (Matrix (Fin 6) (Fin 6) ℝ)ˣ)
    {u r : ℝ → Fin 6 → ℝ}
    (hr_cont : ContinuousOn r (Icc 0 1))
    (h0 : u 0 = P.val *ᵥ ![0, 0, 1, 0, 1, 1])
    (hu_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt u (-((P.val * sec72RealJordan * P.inv) *ᵥ u t) +
        (P.val *ᵥ sec72ModalForcing t + r t)) t) :
    let v : ℝ → Fin 6 → ℝ := fun t ↦ P.val *ᵥ sec72ModalSol t
    let PC : (Matrix (Fin 6) (Fin 6) ℂ)ˣ :=
      ⟨P.val.map (algebraMap ℝ ℂ), P.inv.map (algebraMap ℝ ℂ),
        by rw [← Matrix.map_mul]; simp, by rw [← Matrix.map_mul]; simp⟩
    ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ i : Fin 6, |errFun u v t i| ≤
        systemComponentBound PC.val sec72BlockSizes sec72Eigenvalues (by decide) r t i ∧
        errFun u v t i ≤
          systemComponentBound PC.val sec72BlockSizes sec72Eigenvalues (by decide) r t i) ∧
      ‖WithLp.toLp 2 (fun i ↦ (errFun u v t i : ℂ))‖ ≤
        systemL2NormBound PC.val sec72BlockSizes sec72Eigenvalues (by decide) r t := by
  intro v PC
  obtain ⟨hu_cont, hv_cont, hv0, hv_ode, hu_ode⟩ :=
    sec72_system_bounds_core P h0 hu_eq
  let A : Matrix (Fin 6) (Fin 6) ℝ := P.val * sec72RealJordan * P.inv
  have hJ_complex := sec72_complex_jordan_eq P
  intro t ht
  exact ⟨system_componentwise_bound A PC sec72BlockSizes sec72Eigenvalues (by decide)
      hJ_complex zero_le_one hu_cont hv_cont hr_cont hv0 hv_ode hu_ode ht,
    system_l2_norm_bound A PC sec72BlockSizes sec72Eigenvalues (by decide)
      hJ_complex zero_le_one hu_cont hv_cont hr_cont hv0 hv_ode hu_ode ht⟩

/-- Section 7.2 6D linear ODE system verification specialized to an orthogonal similarity matrix
$P \in O(6)$ (`ms.tex:615`): complexifies $P$ to a unitary matrix $P_{\mathbb{C}} \in U(6)$ with
$\kappa_2(P_{\mathbb{C}}) = 1$, establishing both the componentwise bound $\pmb{\mathcal{B}}(t)$
and the simplified $\ell^2$ bound
$\|\boldsymbol{\eta}(t)\|_2 \le \|\pmb{\mathcal{I}}[\|\mathbf{r}\|_2 \mathbf{1}](t)\|_2$ on
$[0, 1]$. -/
theorem sec72_orthogonal_system_bounds (P : Matrix.orthogonalGroup (Fin 6) ℝ)
    {u r : ℝ → Fin 6 → ℝ}
    (hr_cont : ContinuousOn r (Icc 0 1))
    (h0 : u 0 = P.1 *ᵥ ![0, 0, 1, 0, 1, 1])
    (hu_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt u (-((P.1 * sec72RealJordan * P.1ᵀ) *ᵥ u t) +
        (P.1 *ᵥ sec72ModalForcing t + r t)) t) :
    let v : ℝ → Fin 6 → ℝ := fun t ↦ P.1 *ᵥ sec72ModalSol t
    let PC : (Matrix (Fin 6) (Fin 6) ℂ)ˣ :=
      ⟨P.1.map (algebraMap ℝ ℂ), P.1ᵀ.map (algebraMap ℝ ℂ),
        by rw [← Matrix.map_mul, (Matrix.mem_orthogonalGroup_iff _ _).mp P.2]; simp,
        by rw [← Matrix.map_mul, (Matrix.mem_orthogonalGroup_iff' _ _).mp P.2]; simp⟩
    PC.val ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      PC.val.l2CondNumber = 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        (∀ i : Fin 6,
          |errFun u v t i| ≤
            systemComponentBound PC.val sec72BlockSizes sec72Eigenvalues (by decide) r t i ∧
          errFun u v t i ≤
            systemComponentBound PC.val sec72BlockSizes sec72Eigenvalues (by decide) r t i) ∧
        ‖WithLp.toLp 2 (errFun u v t)‖ ≤
          ‖WithLp.toLp 2 (fun a : Fin 6 ↦
            jordanSystemIntOp sec72BlockSizes sec72Eigenvalues (by decide)
              (fun _ s ↦ ‖WithLp.toLp 2 (r s)‖) a t)‖ := by
  intro v PC
  let PU : (Matrix (Fin 6) (Fin 6) ℝ)ˣ :=
    ⟨P.1, P.1ᵀ, (Matrix.mem_orthogonalGroup_iff _ _).mp P.2,
      (Matrix.mem_orthogonalGroup_iff' _ _).mp P.2⟩
  let A : Matrix (Fin 6) (Fin 6) ℝ := PU.val * sec72RealJordan * PU.inv
  have hPC_unitary : PC.val ∈ Matrix.unitaryGroup (Fin 6) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    have hstar : star PC.val = P.1ᵀ.map (algebraMap ℝ ℂ) := by
      ext i j
      simp [PC]
    rw [hstar]
    exact PC.val_inv
  have hJ_complex := sec72_complex_jordan_eq PU
  obtain ⟨hu_cont, hv_cont, hv0, hv_ode, hu_ode⟩ :=
    sec72_system_bounds_core PU h0 hu_eq
  have hsys := sec72_system_bounds PU hr_cont h0 hu_eq
  have hunit := system_l2_norm_bound_unitary A PC hPC_unitary sec72BlockSizes sec72Eigenvalues
    (by decide) hJ_complex zero_le_one hu_cont hv_cont hr_cont hv0 hv_ode hu_ode
    (left_mem_Icc.mpr zero_le_one)
  refine ⟨hPC_unitary, hunit.1, fun t ht ↦ ⟨(hsys t ht).1, ?_⟩⟩
  exact (system_l2_norm_bound_unitary A PC hPC_unitary sec72BlockSizes sec72Eigenvalues
    (by decide) hJ_complex zero_le_one hu_cont hv_cont hr_cont hv0 hv_ode hu_ode ht).2

/-- Non-vacuity witness for Section 7.2 (`ms.tex:611–627`): constructs an explicit non-identity
orthogonal matrix $P \in O(6)$ (swapping coordinates $0$ and $1$), candidate trajectory
$\mathbf{u}(t) = P(\mathbf{w}(t) + t\,\mathbf{1})$, and nonzero residual $\mathbf{r}$
($\mathbf{r}(1) \ne 0$), verifying all hypotheses and bounds of
`sec72_orthogonal_system_bounds`. -/
theorem sec72_orthogonal_witness :
    ∃ (P : Matrix.orthogonalGroup (Fin 6) ℝ) (u r : ℝ → Fin 6 → ℝ),
      P.1 ≠ 1 ∧
      P.1 ∈ Matrix.orthogonalGroup (Fin 6) ℝ ∧
      r 1 ≠ 0 ∧
      ContinuousOn r (Icc 0 1) ∧
      u 0 = P.1 *ᵥ ![0, 0, 1, 0, 1, 1] ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt u (-((P.1 * sec72RealJordan * P.1ᵀ) *ᵥ u t) +
          (P.1 *ᵥ sec72ModalForcing t + r t)) t) ∧
      let v : ℝ → Fin 6 → ℝ := fun t ↦ P.1 *ᵥ sec72ModalSol t
      let PC : (Matrix (Fin 6) (Fin 6) ℂ)ˣ :=
        ⟨P.1.map (algebraMap ℝ ℂ), P.1ᵀ.map (algebraMap ℝ ℂ),
          by rw [← Matrix.map_mul, (Matrix.mem_orthogonalGroup_iff _ _).mp P.2]; simp,
          by rw [← Matrix.map_mul, (Matrix.mem_orthogonalGroup_iff' _ _).mp P.2]; simp⟩
      PC.val ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
        PC.val.l2CondNumber = 1 ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          (∀ i : Fin 6, |errFun u v t i| ≤
              systemComponentBound PC.val sec72BlockSizes sec72Eigenvalues (by decide) r t i ∧
            errFun u v t i ≤
              systemComponentBound PC.val sec72BlockSizes sec72Eigenvalues (by decide) r t i) ∧
          ‖WithLp.toLp 2 (errFun u v t)‖ ≤
            ‖WithLp.toLp 2 (fun a : Fin 6 ↦
              jordanSystemIntOp sec72BlockSizes sec72Eigenvalues (by decide)
                (fun _ s ↦ ‖WithLp.toLp 2 (r s)‖) a t)‖ := by
  let sw : Equiv.Perm (Fin 6) := Equiv.swap (0 : Fin 6) 1
  let Pmat : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i j ↦ if i = sw j then 1 else 0
  have hP_orth : Pmat ∈ Matrix.orthogonalGroup (Fin 6) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (sw.symm i)]
    · by_cases hij : i = j
      · subst hij
        simp [Pmat, Matrix.transpose_apply]
      · simp [Pmat, Matrix.transpose_apply, hij, Ne.symm hij]
    · intro k _ hk
      have hne : i ≠ sw k := by
        intro h
        apply hk
        rw [h, Equiv.symm_apply_apply]
      simp [Pmat, hne]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
  let P : Matrix.orthogonalGroup (Fin 6) ℝ := ⟨Pmat, hP_orth⟩
  have hP_ne_one : P.1 ≠ 1 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    have hsw1 : sw 1 = 0 := by simp [sw]
    simp [P, Pmat, hsw1] at h01
  let e : ℝ → Fin 6 → ℝ := fun t _ ↦ t
  let u : ℝ → Fin 6 → ℝ := fun t ↦ P.1 *ᵥ (sec72ModalSol t + e t)
  let r : ℝ → Fin 6 → ℝ := fun t ↦ P.1 *ᵥ ((fun _ ↦ (1 : ℝ)) + sec72RealJordan *ᵥ e t)
  have hr_ne : r 1 ≠ 0 := by
    intro hr0
    have hmul0 : P.1ᵀ *ᵥ r 1 = 0 := by rw [hr0, Matrix.mulVec_zero]
    have horth' : P.1ᵀ * P.1 = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp P.2
    have hleft : P.1ᵀ *ᵥ r 1 = (fun _ ↦ (1 : ℝ)) + sec72RealJordan *ᵥ e 1 := by
      dsimp only [r]
      rw [Matrix.mulVec_mulVec, horth', Matrix.one_mulVec]
    have h5 := congrFun (hleft.symm.trans hmul0) 5
    rw [Pi.add_apply, sec72RealJordan_mulVec] at h5
    simp [e] at h5
    norm_num at h5
  have hr_cont : ContinuousOn r (Icc 0 1) := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    dsimp only [r, Matrix.mulVec, dotProduct, Pi.add_apply]
    refine continuousOn_finsetSum Finset.univ fun j _ ↦ continuousOn_const.mul ?_
    refine continuousOn_const.add ?_
    refine continuousOn_finsetSum Finset.univ fun k _ ↦ ?_
    exact continuousOn_const.mul continuousOn_id
  have hu0 : u 0 = P.1 *ᵥ ![0, 0, 1, 0, 1, 1] := by
    have he0 : e 0 = 0 := rfl
    simp [u, he0, sec72_modal_ode.1]
  have hu_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt u (-((P.1 * sec72RealJordan * P.1ᵀ) *ᵥ u t) +
        (P.1 *ᵥ sec72ModalForcing t + r t)) t := by
    intro t ht
    have hmod := sec72_modal_ode.2 t ht
    have he_deriv : HasDerivAt e (fun _ ↦ (1 : ℝ)) t :=
      hasDerivAt_pi.mpr fun _ ↦ hasDerivAt_id' t
    have hsum_deriv : HasDerivAt (fun s ↦ sec72ModalSol s + e s)
        (-(sec72RealJordan *ᵥ sec72ModalSol t) + sec72ModalForcing t +
          (fun _ : Fin 6 ↦ (1 : ℝ))) t :=
      hmod.add he_deriv
    have hlin : HasDerivAt u
        (P.1 *ᵥ (-(sec72RealJordan *ᵥ sec72ModalSol t) + sec72ModalForcing t +
          (fun _ : Fin 6 ↦ (1 : ℝ)))) t := by
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      have hcomp : ∀ j : Fin 6,
          HasDerivAt (fun s ↦ P.1 i j * (sec72ModalSol s j + e s j))
            (P.1 i j *
              (-(sec72RealJordan *ᵥ sec72ModalSol t) + sec72ModalForcing t +
                (fun _ : Fin 6 ↦ (1 : ℝ))) j) t :=
        fun j ↦ ((hasDerivAt_pi.mp hsum_deriv) j).const_mul (P.1 i j)
      simpa only [u, Matrix.mulVec, dotProduct, Pi.add_apply] using
        HasDerivAt.fun_sum fun j _ ↦ hcomp j
    have hderiv_eq :
        -((P.1 * sec72RealJordan * P.1ᵀ) *ᵥ u t) + (P.1 *ᵥ sec72ModalForcing t + r t) =
          P.1 *ᵥ (-(sec72RealJordan *ᵥ sec72ModalSol t) + sec72ModalForcing t +
            (fun _ : Fin 6 ↦ (1 : ℝ))) := by
      have horth' : P.1ᵀ * P.1 = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp P.2
      have hmat : (P.1 * sec72RealJordan * P.1ᵀ) * P.1 = P.1 * sec72RealJordan := by
        simp only [Matrix.mul_assoc, horth', Matrix.mul_one]
      have hA : (P.1 * sec72RealJordan * P.1ᵀ) *ᵥ u t =
          P.1 *ᵥ (sec72RealJordan *ᵥ sec72ModalSol t + sec72RealJordan *ᵥ e t) := by
        dsimp only [u]
        rw [Matrix.mulVec_mulVec, hmat, ← Matrix.mulVec_mulVec, Matrix.mulVec_add]
      rw [hA]
      dsimp only [r]
      ext i
      simp only [Pi.add_apply, Pi.neg_apply, Matrix.mulVec_add, Matrix.mulVec_neg]
      ring
    rw [hderiv_eq]
    exact hlin
  exact ⟨P, u, r, hP_ne_one, P.2, hr_ne, hr_cont, hu0, hu_eq,
    sec72_orthogonal_system_bounds P hr_cont hu0 hu_eq⟩

end Papers.arxiv_2306_03786
