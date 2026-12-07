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

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Papers.arxiv_2306_03786.Operators
public import Papers.arxiv_2306_03786.LinearODE

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Initial-Condition Parametrization, Inhomogeneous Extensions, and Section 7.1 Models

This module formalizes the initial-condition trial-function parametrization of Section 2.1, the
inhomogeneous initial-condition operator norm bound of Footnote 1 (`ms.tex:275–279`), the
1D/2D `tanh` PINN architecture of Section 7 (`ms.tex:585–587`), and the Section 7.1
manufactured-solution second-order constant-coefficient ODE verification models of
Shuheng Liu, Xiyue Huang, and Pavlos Protopapas, *Residual-Based Error Bound for
Physics-Informed Neural Networks* (`arXiv:2306.03786v1`), all under standard Lean axioms:

1. **Initial-condition trial parametrization, 1D/2D `ANN` smoothness & 2×32 `tanh` architecture
   (`ms.tex:127–134, 275–279, 585–587`)**:
   `icParametrization1D`, `icParametrization1D_def`, `icParametrization1D_apply`,
   `icParametrization1D_zero`, `icParametrization1D_contDiff`, `icParametrization1D_surjective_pos`,
   `ann1D_icParametrization_contDiff`, `ann2D_contDiff`, `ann2D_realizeAt_contDiff`,
   `exists_sec7_pinn_architecture`, and `norm_intOpWithIC_le`.
2. **Section 7.1 constant-coefficient second-order ODEs (`ms.tex:594–609`)**:
   `sec71ManufacturedSol`, `sec71ManufacturedSol_def`, `sec71ManufacturedSol_apply`,
   `sec71ManufacturedSol_ic`, `sec71_eq1_verification`, `sec71_eq2_verification`,
   `sec71_eq3_verification`, and `sec71_verification_witness`.

## Main declarations

* `Papers.arxiv_2306_03786.icParametrization1D`,
  `Papers.arxiv_2306_03786.icParametrization1D_zero`,
  `Papers.arxiv_2306_03786.icParametrization1D_contDiff`,
  `Papers.arxiv_2306_03786.icParametrization1D_surjective_pos`,
  `Papers.arxiv_2306_03786.ann1D_icParametrization_contDiff`,
  `Papers.arxiv_2306_03786.ann2D_contDiff`,
  `Papers.arxiv_2306_03786.ann2D_realizeAt_contDiff`,
  `Papers.arxiv_2306_03786.exists_sec7_pinn_architecture`,
  `Papers.arxiv_2306_03786.norm_intOpWithIC_le`.
* `Papers.arxiv_2306_03786.sec71ManufacturedSol`,
  `Papers.arxiv_2306_03786.sec71ManufacturedSol_ic`,
  `Papers.arxiv_2306_03786.sec71_eq1_verification`,
  `Papers.arxiv_2306_03786.sec71_eq2_verification`,
  `Papers.arxiv_2306_03786.sec71_eq3_verification`,
  `Papers.arxiv_2306_03786.sec71_verification_witness`.

## Source correspondence

* `ms.tex` Section 2.1 (`section:initial-and-boundary-conditions`, lines 127–134) and Section 7
  architecture (`ms.tex:585–587`).
* `ms.tex` Section 5.1.1 Footnote 1 (`ms.tex:275–279`).
* `ms.tex` Section 7.1 (`ms.tex:594–609`).

## Formalization Notes

None in this module (see `ErrataCounterexamples.lean` and `README.md` (`## Formalization Notes`)
for paper-level errata).
-/

public section

namespace Papers.arxiv_2306_03786

open MeasureTheory Polynomial Set Filter
open scoped ContDiff Matrix Topology

/-! ### 1. Initial-Condition Trial Parametrization and Inhomogeneous IC Extension -/

/-- First-order initial-condition trial parametrization
$u(t) := (1 - e^{-t})\,\mathrm{Net}(t) + v_0$ (`ms.tex:129`, Section 2.1). -/
@[nolint defsWithUnderscore]
noncomputable def icParametrization1D (net : ℝ → ℝ) (v₀ t : ℝ) : ℝ :=
  (1 - Real.exp (-t)) * net t + v₀

/-- Function-level defining formula for `icParametrization1D`. -/
theorem icParametrization1D_def (net : ℝ → ℝ) (v₀ : ℝ) :
    icParametrization1D net v₀ = fun t : ℝ ↦ (1 - Real.exp (-t)) * net t + v₀ := by
  rfl

/-- Pointwise evaluation of `icParametrization1D`. -/
@[simp, grind =]
theorem icParametrization1D_apply (net : ℝ → ℝ) (v₀ t : ℝ) :
    icParametrization1D net v₀ t = (1 - Real.exp (-t)) * net t + v₀ := by
  rfl

/-- Exact satisfaction of the initial condition $u(0) = v_0$ regardless of the network
$\mathrm{Net}(\cdot)$ (`ms.tex:129`). -/
theorem icParametrization1D_zero (net : ℝ → ℝ) (v₀ : ℝ) :
    icParametrization1D net v₀ 0 = v₀ := by
  simp [icParametrization1D_apply]

/-- Smoothness preservation for `icParametrization1D`. -/
theorem icParametrization1D_contDiff {m : WithTop ℕ∞} {net : ℝ → ℝ}
    (hnet : ContDiff ℝ m net) (v₀ : ℝ) :
    ContDiff ℝ m (icParametrization1D net v₀) := by
  rw [icParametrization1D_def]
  have hexp : ContDiff ℝ m (fun t : ℝ ↦ 1 - Real.exp (-t)) :=
    contDiff_const.sub (Real.contDiff_exp.comp contDiff_neg)
  exact (hexp.mul hnet).add contDiff_const

/-- Universality / surjectivity of the trial parametrization away from $t = 0$ (`ms.tex:130`):
for any target function $v : \mathbb{R} \to \mathbb{R}$ with $v(0) = v_0$, setting
$\mathrm{Net}(t) := (v(t) - v_0) / (1 - e^{-t})$ yields
$\mathrm{icParametrization1D}(\mathrm{Net}, v_0, t) = v(t)$ for all $t \ne 0$ (and $v_0 = v(0)$ at
$t = 0$). -/
theorem icParametrization1D_surjective_pos {v : ℝ → ℝ} {v₀ : ℝ} (hv0 : v 0 = v₀) :
    let net : ℝ → ℝ := fun t ↦ (v t - v₀) / (1 - Real.exp (-t))
    icParametrization1D net v₀ 0 = v 0 ∧
      ∀ {t : ℝ}, t ≠ 0 → icParametrization1D net v₀ t = v t := by
  intro net
  refine ⟨by rw [icParametrization1D_zero, hv0], fun {t} ht ↦ ?_⟩
  have hne : 1 - Real.exp (-t) ≠ 0 := by
    intro h
    have hexp : Real.exp (-t) = 1 := by linarith
    have ht0 : -t = 0 := Real.exp_injective (hexp.trans Real.exp_zero.symm)
    exact ht (neg_eq_zero.mp ht0)
  rw [icParametrization1D_apply]
  dsimp only [net]
  rw [mul_div_cancel₀ _ hne]
  ring

/-- Any feedforward `NeuralNetwork.ANN` with `Real.tanh` activation produces a $C^\infty$
initial-condition-parametrized trial function satisfying $u(0) = v_0$
(`ms.tex:129, 585–587`). -/
theorem ann1D_icParametrization_contDiff (Φ : NeuralNetwork.ANN) (k : Fin Φ.outDim)
    (v₀ : ℝ) (m : WithTop ℕ∞) :
    let net : ℝ → ℝ := fun t ↦ Φ.realize Real.tanh (fun _ ↦ t) k
    ContDiff ℝ m (icParametrization1D net v₀) ∧ icParametrization1D net v₀ 0 = v₀ := by
  intro net
  have hnet : ContDiff ℝ m net := by
    have hin : ContDiff ℝ m (fun t : ℝ ↦ (fun _ : Fin Φ.inDim ↦ t)) :=
      contDiff_pi.mpr fun _ ↦ contDiff_id
    have hreal := (Φ.contDiff_realize_tanh (k := m)).comp hin
    exact (contDiff_pi.mp hreal) k
  exact ⟨icParametrization1D_contDiff hnet v₀, icParametrization1D_zero net v₀⟩

/-- Any feedforward `NeuralNetwork.ANN` with `Real.tanh` activation evaluated on 2D coordinates
$(x, y) \in \mathbb{R} \times \mathbb{R}$ via `![p.1, p.2]` is `ContDiff ℝ m`
(`ms.tex:585–587`). -/
theorem ann2D_contDiff (Φ : NeuralNetwork.ANN) (k : Fin Φ.outDim) (m : WithTop ℕ∞) :
    ContDiff ℝ m (fun p : ℝ × ℝ ↦
      Φ.realize Real.tanh (fun i : Fin Φ.inDim ↦
        (![p.1, p.2] : Fin 2 → ℝ) ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩) k) := by
  have hin : ContDiff ℝ m
      (fun p : ℝ × ℝ ↦ (fun i : Fin Φ.inDim ↦
        (![p.1, p.2] : Fin 2 → ℝ) ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩)) := by
    refine contDiff_pi.mpr fun i ↦ ?_
    rcases Nat.mod_two_eq_zero_or_one i.1 with h | h
    · have hj : (⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0 := Fin.ext h
      simp only [hj, Matrix.cons_val_zero]
      exact contDiff_fst
    · have hj : (⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 1 := Fin.ext h
      simp only [hj, Matrix.cons_val_one]
      exact contDiff_snd
  exact (contDiff_pi.mp ((Φ.contDiff_realize_tanh (k := m)).comp hin)) k

/-- Dimension-transported 2D `tanh` realization `(p : ℝ × ℝ) ↦ Φ.realizeAt Real.tanh hin hout
![p.1, p.2] 0` is `ContDiff ℝ m` when `Φ.inDim = 2` and `Φ.outDim = 1` (`ms.tex:585–587`). -/
theorem ann2D_realizeAt_contDiff (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 2) (hout : Φ.outDim = 1) (m : WithTop ℕ∞) :
    ContDiff ℝ m (fun p : ℝ × ℝ ↦ Φ.realizeAt Real.tanh hin hout ![p.1, p.2] 0) := by
  have hpi : ContDiff ℝ m (fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ)) := by
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i
    · simpa using contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (n := m)
    · simpa using contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (n := m)
  have hreal : ContDiff ℝ m (Φ.realizeAt Real.tanh hin hout) :=
    Φ.contDiff_realizeAt NeuralNetwork.contDiff_tanh hin hout
  exact (contDiff_pi.mp (hreal.comp hpi)) 0

/-- Explicit instantiation of the Section 7 `tanh` PINN architectures (`ms.tex:585–587`):
two hidden layers of 32 units each (`hiddenDim = [32, 32]`, `hiddenLength = 2`, `HasPosDims`)
with single output (`outDim = 1`), for both 1D ODEs (`inDim = 1`) and 2D PDEs (`inDim = 2`),
producing $C^\infty$ realizations (and exact $u(0) = v_0$ under `icParametrization1D`). -/
theorem exists_sec7_pinn_architecture (v₀ : ℝ) :
    ∃ (Φ₁ Φ₂ : NeuralNetwork.ANN)
      (h1_in : Φ₁.inDim = 1) (h1_out : Φ₁.outDim = 1)
      (h2_in : Φ₂.inDim = 2) (h2_out : Φ₂.outDim = 1),
      Φ₁.hiddenDim = [32, 32] ∧ Φ₁.hiddenLength = 2 ∧ Φ₁.HasPosDims ∧
      Φ₂.hiddenDim = [32, 32] ∧ Φ₂.hiddenLength = 2 ∧ Φ₂.HasPosDims ∧
      ContDiff ℝ ⊤ (icParametrization1D (fun t ↦ Φ₁.realizeAt Real.tanh h1_in h1_out ![t] 0) v₀) ∧
      icParametrization1D (fun t ↦ Φ₁.realizeAt Real.tanh h1_in h1_out ![t] 0) v₀ 0 = v₀ ∧
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Φ₂.realizeAt Real.tanh h2_in h2_out ![p.1, p.2] 0) := by
  let L10 : NeuralNetwork.AffineLayer 1 32 := ⟨0, 0⟩
  let L11 : NeuralNetwork.AffineLayer 32 32 := ⟨0, 0⟩
  let L12 : NeuralNetwork.AffineLayer 32 1 := ⟨0, 0⟩
  let Φ₁ : NeuralNetwork.ANN :=
    ⟨1, 1, NeuralNetwork.ANNChain.cons L10
      (NeuralNetwork.ANNChain.cons L11 (NeuralNetwork.ANNChain.single L12))⟩
  let L20 : NeuralNetwork.AffineLayer 2 32 := ⟨0, 0⟩
  let Φ₂ : NeuralNetwork.ANN :=
    ⟨2, 1, NeuralNetwork.ANNChain.cons L20
      (NeuralNetwork.ANNChain.cons L11 (NeuralNetwork.ANNChain.single L12))⟩
  have h1_cd : ContDiff ℝ ⊤ (fun t : ℝ ↦ Φ₁.realizeAt Real.tanh rfl rfl ![t] 0) := by
    have hin : ContDiff ℝ ⊤ (fun t : ℝ ↦ (![t] : Fin 1 → ℝ)) := by
      refine contDiff_pi.mpr fun i ↦ ?_
      fin_cases i
      exact contDiff_id
    have hreal : ContDiff ℝ ⊤ (Φ₁.realizeAt Real.tanh rfl rfl) :=
      Φ₁.contDiff_realizeAt NeuralNetwork.contDiff_tanh rfl rfl
    exact (contDiff_pi.mp (hreal.comp hin)) 0
  refine ⟨Φ₁, Φ₂, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, ?_,
    icParametrization1D_contDiff h1_cd v₀, icParametrization1D_zero _ v₀,
    ann2D_realizeAt_contDiff Φ₂ rfl rfl ⊤⟩
  · simp [Φ₁]
  · simp [Φ₂]

/-- Norm bound for the inhomogeneous initial-condition operator
$\mathcal{I}_{\lambda,\delta} \psi(t) = \mathcal{I}_\lambda \psi(t) + \delta e^{\lambda t}$
of Footnote 1 (`ms.tex:278`):
$\|\mathcal{I}_{\lambda,\delta}\psi(t)\| \le \mathcal{I}_{\mathrm{Re}(\lambda)}\|\psi\|(t) +
\|\delta\| e^{\mathrm{Re}(\lambda)t}$ for $t \ge 0$. -/
theorem norm_intOpWithIC_le (lam delta : ℂ) (psi : ℝ → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖intOpWithIC lam delta psi t‖ ≤
      realIntOp lam.re (fun tau ↦ ‖psi tau‖) t + ‖delta‖ * Real.exp (lam.re * t) := by
  rw [intOpWithIC_apply]
  refine (norm_add_le _ _).trans (add_le_add (norm_intOp_le_realIntOp lam psi ht) ?_)
  rw [norm_mul, Complex.norm_exp]
  have hre : (lam * (t : ℂ)).re = lam.re * t := by simp
  rw [hre]

/-! ### 2. Section 7.1: Second-Order Constant-Coefficient ODE Verification -/

/-- Manufactured exact solution $v(t) = t^2 + t + 1$ used for all three second-order equations in
Section 7.1 (`ms.tex:599`). -/
@[nolint defsWithUnderscore]
def sec71ManufacturedSol (t : ℝ) : ℝ := t ^ 2 + t + 1

/-- Function-level defining formula for `sec71ManufacturedSol`. -/
theorem sec71ManufacturedSol_def :
    sec71ManufacturedSol = fun t : ℝ ↦ t ^ 2 + t + 1 := by
  rfl

/-- Pointwise evaluation of `sec71ManufacturedSol`. -/
@[simp, grind =]
theorem sec71ManufacturedSol_apply (t : ℝ) :
    sec71ManufacturedSol t = t ^ 2 + t + 1 := by
  rfl

private lemma sec71ManufacturedSol_contDiff (m : WithTop ℕ∞) :
    ContDiff ℝ m sec71ManufacturedSol := by
  rw [sec71ManufacturedSol_def]
  exact ((contDiff_id.pow 2).add contDiff_id).add contDiff_const

private lemma sec71ManufacturedSol_deriv1 (t : ℝ) :
    deriv sec71ManufacturedSol t = 2 * t + 1 := by
  have hd : HasDerivAt sec71ManufacturedSol (2 * t ^ (2 - 1) + 1 + 0) t :=
    ((hasDerivAt_pow 2 t).add (hasDerivAt_id' t)).add (hasDerivAt_const t (1 : ℝ))
  convert hd.deriv using 1
  ring

private lemma sec71ManufacturedSol_deriv2 (t : ℝ) :
    iteratedDeriv 2 sec71ManufacturedSol t = 2 := by
  have h1 : deriv sec71ManufacturedSol = fun s : ℝ ↦ 2 * s + 1 :=
    funext sec71ManufacturedSol_deriv1
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
  have hd : HasDerivAt (fun s : ℝ ↦ 2 * s + 1) (2 * 1 + 0) t :=
    ((hasDerivAt_id' t).const_mul 2).add (hasDerivAt_const t (1 : ℝ))
  convert hd.deriv using 1
  ring

/-- Initial conditions $v(0) = 1$ and $v'(0) = 1$ for `sec71ManufacturedSol` (`ms.tex:598`). -/
theorem sec71ManufacturedSol_ic :
    sec71ManufacturedSol 0 = 1 ∧ iteratedDeriv 1 sec71ManufacturedSol 0 = 1 := by
  refine ⟨by norm_num [sec71ManufacturedSol_apply], ?_⟩
  rw [iteratedDeriv_one, sec71ManufacturedSol_deriv1]
  norm_num

/-- Section 7.1 Equation 1 (`ms.tex:595, 599`):
$v'' + 3v' + 2v = 2t^2 + 8t + 7$ on $I = [0, 1]$ with $v(0) = v'(0) = 1$, roots $\{-1, -2\}$,
$Z = 0$, $C = 1/2$, and both tight and loose bounds valid for any $C^2$-on-$[0, 1]$ candidate $u$
with $u(0) = u'(0) = 1$. -/
theorem sec71_eq1_verification {u r : ℝ → ℝ} {Rmax : ℝ}
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 u t)
    (hic : u 0 = 1 ∧ iteratedDeriv 1 u 0 = 1)
    (hr_cont : ContinuousOn r (Icc 0 1))
    (hr_le : ∀ tau ∈ Icc 0 1, |r tau| ≤ Rmax)
    (hu_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      PaperLib.ODE.realPolyDiffOp (X ^ 2 + 3 * X + 2) u t = (2 * t ^ 2 + 8 * t + 7) + r t) :
    let roots : Fin 2 → ℂ := ![(-1 : ℂ), (-2 : ℂ)]
    zeroRealPartCount roots = 0 ∧
      looseConstCoeff roots = 1 / 2 ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        |errFun u sec71ManufacturedSol t| ≤ realTightConstBound roots r t ∧
          realTightConstBound roots r t ≤ looseConstBound roots Rmax t := by
  intro roots
  let P : ℝ[X] := X ^ 2 + 3 * X + 2
  have hP_fac : P.map (algebraMap ℝ ℂ) = ∏ j : Fin 2, (X - C (roots j)) := by
    rw [Fin.prod_univ_two]
    simp only [P, roots, Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_ofNat, map_neg, map_one, map_ofNat]
    ring
  have hsemi : ∀ j : Fin 2, (roots j).re ≤ 0 := by
    intro j
    fin_cases j <;> norm_num [roots]
  have hz : zeroRealPartCount roots = 0 := by
    rw [zeroRealPartCount_apply]
    have hemp : Finset.univ.filter (fun j : Fin 2 ↦ (roots j).re = 0) = ∅ := by
      ext j
      fin_cases j <;> norm_num [roots]
    simp [hemp]
  have hc : looseConstCoeff roots = 1 / 2 := by
    have huniv : Finset.univ.filter (fun j : Fin 2 ↦ (roots j).re ≠ 0) = Finset.univ := by
      ext j
      fin_cases j <;> norm_num [roots]
    simp only [looseConstCoeff_apply, hz, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
      huniv, Fin.prod_univ_two, roots, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.neg_re, Complex.one_re]
    norm_num
  have hv_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      PaperLib.ODE.realPolyDiffOp P sec71ManufacturedSol t = 2 * t ^ 2 + 8 * t + 7 := by
    intro t _
    have hP_eq : P = X ^ 2 + C 3 * X + C 2 := by simp [P, map_ofNat]
    rw [hP_eq]
    simp only [PaperLib.ODE.realPolyDiffOp_add_left, PaperLib.ODE.realPolyDiffOp_X_pow 2,
      PaperLib.ODE.realPolyDiffOp_C_mul, PaperLib.ODE.realPolyDiffOp_X,
      PaperLib.ODE.realPolyDiffOp_C, sec71ManufacturedSol_deriv2,
      sec71ManufacturedSol_deriv1, sec71ManufacturedSol_apply]
    ring
  have hic' : ∀ k < 2, iteratedDeriv k u 0 = iteratedDeriv k sec71ManufacturedSol 0 := by
    intro k hk
    interval_cases k
    · simp [hic.1]
    · simp [hic.2, sec71ManufacturedSol_ic.2]
  have hR_nonneg : 0 ≤ Rmax := (abs_nonneg (r 0)).trans (hr_le 0 (left_mem_Icc.mpr zero_le_one))
  refine ⟨hz, hc, fun t ht ↦ ⟨?_, ?_⟩⟩
  · exact abs_errFun_le_realTightConstBound roots hP_fac zero_le_one
      hu (fun _ _ ↦ (sec71ManufacturedSol_contDiff 2).contDiffAt)
      hic' hr_cont hv_eq hu_eq t ht
  · exact realTightConstBound_le_looseConstBound hsemi hR_nonneg zero_le_one hr_cont hr_le t ht

/-- Section 7.1 Equation 2 (`ms.tex:595, 599`):
$v'' + v = t^2 + t + 3$ on $I = [0, 1]$ with $v(0) = v'(0) = 1$, roots $\{\pm i\}$, $Z = 2$,
$C = 1/2$, and both tight and loose bounds valid for any $C^2$-on-$[0, 1]$ candidate $u$ with
$u(0) = u'(0) = 1$. -/
theorem sec71_eq2_verification {u r : ℝ → ℝ} {Rmax : ℝ}
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 u t)
    (hic : u 0 = 1 ∧ iteratedDeriv 1 u 0 = 1)
    (hr_cont : ContinuousOn r (Icc 0 1))
    (hr_le : ∀ tau ∈ Icc 0 1, |r tau| ≤ Rmax)
    (hu_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      PaperLib.ODE.realPolyDiffOp (X ^ 2 + 1) u t = (t ^ 2 + t + 3) + r t) :
    let roots : Fin 2 → ℂ := ![Complex.I, -Complex.I]
    zeroRealPartCount roots = 2 ∧
      looseConstCoeff roots = 1 / 2 ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        |errFun u sec71ManufacturedSol t| ≤ realTightConstBound roots r t ∧
          realTightConstBound roots r t ≤ looseConstBound roots Rmax t := by
  intro roots
  let P : ℝ[X] := X ^ 2 + 1
  have hP_fac : P.map (algebraMap ℝ ℂ) = ∏ j : Fin 2, (X - C (roots j)) := by
    rw [Fin.prod_univ_two]
    simp only [P, roots, Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      map_neg, sub_neg_eq_add]
    have hI : (C Complex.I : ℂ[X]) ^ 2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    calc
      (X ^ 2 + 1 : ℂ[X]) = X ^ 2 - (-1) := by ring
      _ = X ^ 2 - C Complex.I ^ 2 := by rw [hI]
      _ = (X - C Complex.I) * (X + C Complex.I) := by ring
  have hsemi : ∀ j : Fin 2, (roots j).re ≤ 0 := by
    intro j
    fin_cases j <;> simp [roots]
  have hz : zeroRealPartCount roots = 2 := by
    rw [zeroRealPartCount_apply]
    have huniv : Finset.univ.filter (fun j : Fin 2 ↦ (roots j).re = 0) = Finset.univ := by
      ext j
      fin_cases j <;> simp [roots]
    simp [huniv]
  have hc : looseConstCoeff roots = 1 / 2 := by
    have hemp : Finset.univ.filter (fun j : Fin 2 ↦ (roots j).re ≠ 0) = ∅ := by
      ext j
      fin_cases j <;> simp [roots]
    simp only [looseConstCoeff_apply, hz, hemp, Finset.prod_empty, mul_one]
    norm_num
  have hv_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      PaperLib.ODE.realPolyDiffOp P sec71ManufacturedSol t = t ^ 2 + t + 3 := by
    intro t _
    simp only [P, PaperLib.ODE.realPolyDiffOp_add_left, PaperLib.ODE.realPolyDiffOp_X_pow 2,
      PaperLib.ODE.realPolyDiffOp_one, sec71ManufacturedSol_deriv2, sec71ManufacturedSol_apply]
    ring
  have hic' : ∀ k < 2, iteratedDeriv k u 0 = iteratedDeriv k sec71ManufacturedSol 0 := by
    intro k hk
    interval_cases k
    · simp [hic.1]
    · simp [hic.2, sec71ManufacturedSol_ic.2]
  have hR_nonneg : 0 ≤ Rmax := (abs_nonneg (r 0)).trans (hr_le 0 (left_mem_Icc.mpr zero_le_one))
  refine ⟨hz, hc, fun t ht ↦ ⟨?_, ?_⟩⟩
  · exact abs_errFun_le_realTightConstBound roots hP_fac zero_le_one
      hu (fun _ _ ↦ (sec71ManufacturedSol_contDiff 2).contDiffAt)
      hic' hr_cont hv_eq hu_eq t ht
  · exact realTightConstBound_le_looseConstBound hsemi hR_nonneg zero_le_one hr_cont hr_le t ht

/-- Section 7.1 Equation 3 (`ms.tex:595, 599, 607`):
$v'' - v' = 1 - 2t$ on $I = [0, 1]$ with $v(0) = v'(0) = 1$, unstable roots $\{0, 1\}$
($\mathrm{Re}(1) = 1 > 0$), and tight error bound valid for any $C^2$-on-$[0, 1]$ candidate $u$
with $u(0) = u'(0) = 1$. -/
theorem sec71_eq3_verification {u r : ℝ → ℝ}
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 u t)
    (hic : u 0 = 1 ∧ iteratedDeriv 1 u 0 = 1)
    (hr_cont : ContinuousOn r (Icc 0 1))
    (hu_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      PaperLib.ODE.realPolyDiffOp (X ^ 2 - X) u t = (1 - 2 * t) + r t) :
    let roots : Fin 2 → ℂ := ![(0 : ℂ), (1 : ℂ)]
    ¬ (∀ j : Fin 2, (roots j).re ≤ 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, |errFun u sec71ManufacturedSol t| ≤ realTightConstBound roots r t := by
  intro roots
  let P : ℝ[X] := X ^ 2 - X
  have hP_fac : P.map (algebraMap ℝ ℂ) = ∏ j : Fin 2, (X - C (roots j)) := by
    rw [Fin.prod_univ_two]
    simp only [P, roots, Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, map_zero, map_one]
    ring
  have hunstable : ¬ (∀ j : Fin 2, (roots j).re ≤ 0) := by
    intro hsemi
    have h1 := hsemi 1
    norm_num [roots] at h1
  have hv_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      PaperLib.ODE.realPolyDiffOp P sec71ManufacturedSol t = 1 - 2 * t := by
    intro t _
    simp only [P, PaperLib.ODE.realPolyDiffOp_sub_left, PaperLib.ODE.realPolyDiffOp_X_pow 2,
      PaperLib.ODE.realPolyDiffOp_X, sec71ManufacturedSol_deriv2, sec71ManufacturedSol_deriv1]
    ring
  have hic' : ∀ k < 2, iteratedDeriv k u 0 = iteratedDeriv k sec71ManufacturedSol 0 := by
    intro k hk
    interval_cases k
    · simp [hic.1]
    · simp [hic.2, sec71ManufacturedSol_ic.2]
  exact ⟨hunstable, abs_errFun_le_realTightConstBound roots hP_fac zero_le_one
    hu (fun _ _ ↦ (sec71ManufacturedSol_contDiff 2).contDiffAt)
    hic' hr_cont hv_eq hu_eq⟩

/-- Non-vacuity witness for Section 7.1 (`ms.tex:594–609`): constructs an explicit candidate
$u(t) = v(t) + t^2$ with nonzero residuals, $R_{\max} > 0$, and nonzero error
$\eta(1) = 1 \ne 0$, simultaneously satisfying all hypotheses and conclusions of
`sec71_eq1_verification`, `sec71_eq2_verification`, and `sec71_eq3_verification`. -/
theorem sec71_verification_witness :
    ∃ (u r₁ r₂ r₃ : ℝ → ℝ) (Rmax : ℝ),
      0 < Rmax ∧
      errFun u sec71ManufacturedSol 1 = 1 ∧
      errFun u sec71ManufacturedSol 1 ≠ 0 ∧
      r₁ ≠ 0 ∧ r₂ ≠ 0 ∧ r₃ ≠ 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 u t) ∧
      (u 0 = 1 ∧ iteratedDeriv 1 u 0 = 1) ∧
      ContinuousOn r₁ (Icc 0 1) ∧ ContinuousOn r₂ (Icc 0 1) ∧ ContinuousOn r₃ (Icc 0 1) ∧
      (∀ tau ∈ Icc (0 : ℝ) 1, |r₁ tau| ≤ Rmax) ∧
      (∀ tau ∈ Icc (0 : ℝ) 1, |r₂ tau| ≤ Rmax) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        PaperLib.ODE.realPolyDiffOp (X ^ 2 + 3 * X + 2) u t = (2 * t ^ 2 + 8 * t + 7) + r₁ t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        PaperLib.ODE.realPolyDiffOp (X ^ 2 + 1) u t = (t ^ 2 + t + 3) + r₂ t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        PaperLib.ODE.realPolyDiffOp (X ^ 2 - X) u t = (1 - 2 * t) + r₃ t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        |errFun u sec71ManufacturedSol t| ≤ realTightConstBound ![(-1 : ℂ), (-2 : ℂ)] r₁ t ∧
          realTightConstBound ![(-1 : ℂ), (-2 : ℂ)] r₁ t ≤
            looseConstBound ![(-1 : ℂ), (-2 : ℂ)] Rmax t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        |errFun u sec71ManufacturedSol t| ≤ realTightConstBound ![Complex.I, -Complex.I] r₂ t ∧
          realTightConstBound ![Complex.I, -Complex.I] r₂ t ≤
            looseConstBound ![Complex.I, -Complex.I] Rmax t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        |errFun u sec71ManufacturedSol t| ≤ realTightConstBound ![(0 : ℂ), (1 : ℂ)] r₃ t) := by
  let u : ℝ → ℝ := fun t ↦ sec71ManufacturedSol t + t ^ 2
  let r₁ : ℝ → ℝ := fun t ↦ 2 * t ^ 2 + 6 * t + 2
  let r₂ : ℝ → ℝ := fun t ↦ t ^ 2 + 2
  let r₃ : ℝ → ℝ := fun t ↦ 2 - 2 * t
  let Rmax : ℝ := 10
  have hu_cd : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 u t := fun t _ ↦
    ((sec71ManufacturedSol_contDiff 2).add (contDiff_id.pow 2)).contDiffAt
  have hu_ic : u 0 = 1 ∧ iteratedDeriv 1 u 0 = 1 := by
    refine ⟨by simp [u, sec71ManufacturedSol_apply], ?_⟩
    rw [iteratedDeriv_one]
    have hcd0 : DifferentiableAt ℝ sec71ManufacturedSol 0 :=
      (sec71ManufacturedSol_contDiff 2).differentiable (by simp) 0
    have hd : HasDerivAt u (deriv sec71ManufacturedSol 0 + 2 * (0 : ℝ) ^ (2 - 1)) 0 :=
      hcd0.hasDerivAt.add (hasDerivAt_pow 2 0)
    rw [hd.deriv, sec71ManufacturedSol_deriv1]
    norm_num
  have hsq_d1 : ∀ t : ℝ, deriv (fun s : ℝ ↦ s ^ 2) t = 2 * t := fun t ↦ by
    have h := (hasDerivAt_pow 2 t).deriv
    simp at h ⊢
  have hsq_d2 : ∀ t : ℝ, iteratedDeriv 2 (fun s : ℝ ↦ s ^ 2) t = 2 := fun t ↦ by
    have hf : deriv (fun s : ℝ ↦ s ^ 2) = fun s : ℝ ↦ 2 * s := funext hsq_d1
    rw [iteratedDeriv_succ, iteratedDeriv_one, hf]
    have h := ((hasDerivAt_id' t).const_mul 2).deriv
    simp at h ⊢
  have hadd_op : ∀ (P : ℝ[X]) (t : ℝ), P.natDegree ≤ 2 →
      PaperLib.ODE.realPolyDiffOp P u t =
        PaperLib.ODE.realPolyDiffOp P sec71ManufacturedSol t +
          PaperLib.ODE.realPolyDiffOp P (fun s : ℝ ↦ s ^ 2) t := fun P t hdeg ↦ by
    have h1 : ContDiffAt ℝ P.natDegree sec71ManufacturedSol t :=
      (sec71ManufacturedSol_contDiff 2).contDiffAt.of_le (by exact_mod_cast hdeg)
    have h2 : ContDiffAt ℝ P.natDegree (fun s : ℝ ↦ s ^ 2) t :=
      (contDiff_id.pow 2).contDiffAt
    exact PaperLib.ODE.realPolyDiffOp_add P h1 h2
  have hu_eq1 : ∀ t ∈ Icc (0 : ℝ) 1,
      PaperLib.ODE.realPolyDiffOp (X ^ 2 + 3 * X + 2) u t = (2 * t ^ 2 + 8 * t + 7) + r₁ t := by
    intro t _
    have hP_eq : (X ^ 2 + 3 * X + 2 : ℝ[X]) = X ^ 2 + C 3 * X + C 2 := by simp [map_ofNat]
    have hdeg : (X ^ 2 + 3 * X + 2 : ℝ[X]).natDegree ≤ 2 := by compute_degree!
    rw [hadd_op _ t hdeg, hP_eq]
    simp only [PaperLib.ODE.realPolyDiffOp_add_left, PaperLib.ODE.realPolyDiffOp_X_pow 2,
      PaperLib.ODE.realPolyDiffOp_C_mul, PaperLib.ODE.realPolyDiffOp_X,
      PaperLib.ODE.realPolyDiffOp_C, sec71ManufacturedSol_deriv2, sec71ManufacturedSol_deriv1,
      sec71ManufacturedSol_apply, hsq_d2, hsq_d1]
    dsimp only [r₁]
    ring
  have hu_eq2 : ∀ t ∈ Icc (0 : ℝ) 1,
      PaperLib.ODE.realPolyDiffOp (X ^ 2 + 1) u t = (t ^ 2 + t + 3) + r₂ t := by
    intro t _
    have hdeg : (X ^ 2 + 1 : ℝ[X]).natDegree ≤ 2 := by compute_degree!
    rw [hadd_op _ t hdeg]
    simp only [PaperLib.ODE.realPolyDiffOp_add_left, PaperLib.ODE.realPolyDiffOp_X_pow 2,
      PaperLib.ODE.realPolyDiffOp_one, sec71ManufacturedSol_deriv2, sec71ManufacturedSol_apply,
      hsq_d2]
    dsimp only [r₂]
    ring
  have hu_eq3 : ∀ t ∈ Icc (0 : ℝ) 1,
      PaperLib.ODE.realPolyDiffOp (X ^ 2 - X) u t = (1 - 2 * t) + r₃ t := by
    intro t _
    have hdeg : (X ^ 2 - X : ℝ[X]).natDegree ≤ 2 := by compute_degree!
    rw [hadd_op _ t hdeg]
    simp only [PaperLib.ODE.realPolyDiffOp_sub_left, PaperLib.ODE.realPolyDiffOp_X_pow 2,
      PaperLib.ODE.realPolyDiffOp_X, sec71ManufacturedSol_deriv2, sec71ManufacturedSol_deriv1,
      hsq_d2, hsq_d1]
    dsimp only [r₃]
    ring
  have hr1_cont : ContinuousOn r₁ (Icc 0 1) :=
    (((continuous_const.mul (continuous_pow 2)).add
      (continuous_const.mul continuous_id)).add continuous_const).continuousOn
  have hr2_cont : ContinuousOn r₂ (Icc 0 1) :=
    ((continuous_pow 2).add continuous_const).continuousOn
  have hr3_cont : ContinuousOn r₃ (Icc 0 1) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
  have hr1_le : ∀ tau ∈ Icc (0 : ℝ) 1, |r₁ tau| ≤ Rmax := fun tau htau ↦ by
    rw [abs_le]
    dsimp only [r₁, Rmax]
    constructor <;> nlinarith [htau.1, htau.2, sq_nonneg tau]
  have hr2_le : ∀ tau ∈ Icc (0 : ℝ) 1, |r₂ tau| ≤ Rmax := fun tau htau ↦ by
    rw [abs_le]
    dsimp only [r₂, Rmax]
    constructor <;> nlinarith [htau.1, htau.2, sq_nonneg tau]
  have hr1_ne : r₁ ≠ 0 := fun h ↦ by
    have := congrFun h 0
    norm_num [r₁] at this
  have hr2_ne : r₂ ≠ 0 := fun h ↦ by
    have := congrFun h 0
    norm_num [r₂] at this
  have hr3_ne : r₃ ≠ 0 := fun h ↦ by
    have := congrFun h 0
    norm_num [r₃] at this
  have herr1 : errFun u sec71ManufacturedSol 1 = 1 := by
    simp [errFun_apply, u]
  have hv1 := sec71_eq1_verification hu_cd hu_ic hr1_cont hr1_le hu_eq1
  have hv2 := sec71_eq2_verification hu_cd hu_ic hr2_cont hr2_le hu_eq2
  have hv3 := sec71_eq3_verification hu_cd hu_ic hr3_cont hu_eq3
  exact ⟨u, r₁, r₂, r₃, Rmax, by norm_num, herr1, by rw [herr1]; norm_num,
    hr1_ne, hr2_ne, hr3_ne, hu_cd, hu_ic, hr1_cont, hr2_cont, hr3_cont,
    hr1_le, hr2_le, hu_eq1, hu_eq2, hu_eq3, hv1.2.2, hv2.2.2, hv3.2⟩

end Papers.arxiv_2306_03786
