module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Łoś, Tomasz Służalec, Paweł Maczuga,
   Askold Vilkha, Carlos Uriarte, Maciej Paszyński, "Collocation-based Robust Variational
   Physics-Informed Neural Networks (CRVPINN)", arXiv:2401.02300 (v1),
   https://arxiv.org/abs/2401.02300. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02300.Grid
public import Papers.arxiv_2401_02300.DiscreteCalculus
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.Dual

import Mathlib.Tactic

/-!
# Discrete Advection–Diffusion Variational Formulation, Well-Posedness, and Robustness

This module formalizes the discrete advection–diffusion formulation, Lax–Milgram boundedness and
coercivity analysis, Riesz residual representative, and Theorem 1 robustness error bounds from
Section 2 (`main.tex` lines 377–517) and their specializations in Section 3 (`main.tex` lines 655,
715, 733, 804–808) of `arXiv:2401.02300v1`:

- strong operator `advDiffStrongOp`, forms `advDiffBilinLinear`, `advDiffBilin`, `advDiffRhs`,
  and equivalence `l2Inner_advDiffStrongOp_eq_advDiffBilin`;
- boundedness `discreteBoundedness` (`lem:discrete-boundedness`) and sharp constant variants;
- coercivity `discreteCoercivity` (`lem:discrete-inf-sup`), `isCoercive_advDiffBilin`, and sharp
  constant-advection coercivity `advDiffBilin_const_self` / `isCoercive_advDiffBilin_const`;
- Lax–Milgram well-posedness (`advDiffSolution`, `existsUnique_advDiffSolution`) and Riesz
  residual representative (`resRep`, `gradInner_resRep_eq`, `existsUnique_resRep`);
- Theorem 1 robustness (`robustness_estimate`), Laplace specialization
  (`laplace_exact_robustness`), and the Section 3.3 discrepancy witness and sharp repair
  (`ej_coercivity_pointOne_fails`, `ej_coercivity_sharp`, `ej_robustness_sharp`).
-/

namespace Papers.arxiv_2401_02300

open scoped BigOperators InnerProductSpace

public section

private lemma gradInner_add_right (N : ℕ) (u v₁ v₂ : Dh N) :
    gradInner N u (v₁ + v₂) = gradInner N u v₁ + gradInner N u v₂ := by
  rw [gradInner_comm, gradInner_add_left, gradInner_comm N v₁ u, gradInner_comm N v₂ u]

private lemma gradInner_smul_right (N : ℕ) (c : ℝ) (u v : Dh N) :
    gradInner N u (c • v) = c * gradInner N u v := by
  rw [gradInner_comm, gradInner_smul_left, gradInner_comm]

private lemma mulDh_add_right (N : ℕ) (β u v : Dh N) :
    mulDh N β (u + v) = mulDh N β u + mulDh N β v := by
  ext p; simp only [mulDh_apply, NumericalAnalysis.DiscreteL2Space.add_apply]; ring

private lemma mulDh_smul_right (N : ℕ) (c : ℝ) (β u : Dh N) :
    mulDh N β (c • u) = c • mulDh N β u := by
  ext p; simp only [mulDh_apply, NumericalAnalysis.DiscreteL2Space.smul_apply]; ring

private lemma mulDh_const_left (N : ℕ) (c : ℝ) (u : Dh N) :
    mulDh N ⟨fun _ ↦ c⟩ u = c • u := by
  ext p; simp [mulDh_apply, NumericalAnalysis.DiscreteL2Space.smul_apply]

/-! ### 1. Discrete Advection–Diffusion Operators and Variational Forms -/

/-- Strong discrete advection–diffusion operator `β_x ∇_{x+} u + β_y ∇_{y+} u - ε Δ_h u` on
`Dh N` (`main.tex` line 379). -/
noncomputable def advDiffStrongOp (N : ℕ) (βx βy : Dh N) (ε : ℝ) : Dh N →ₗ[ℝ] Dh N where
  toFun u :=
    mulDh N βx (nablaXPos N u) + mulDh N βy (nablaYPos N u) - ε • discreteLaplacian N u
  map_add' u v := by
    ext p
    simp only [NumericalAnalysis.DiscreteL2Space.sub_apply,
      NumericalAnalysis.DiscreteL2Space.add_apply, NumericalAnalysis.DiscreteL2Space.smul_apply,
      mulDh_apply, map_add]
    ring
  map_smul' c u := by
    ext p
    simp only [NumericalAnalysis.DiscreteL2Space.sub_apply,
      NumericalAnalysis.DiscreteL2Space.add_apply, NumericalAnalysis.DiscreteL2Space.smul_apply,
      mulDh_apply, map_smul, RingHom.id_apply]
    ring

@[simp]
theorem advDiffStrongOp_apply (N : ℕ) (βx βy : Dh N) (ε : ℝ) (u : Dh N) :
    advDiffStrongOp N βx βy ε u =
      mulDh N βx (nablaXPos N u) + mulDh N βy (nablaYPos N u) - ε • discreteLaplacian N u := by
  rfl

/-- Discrete weak advection–diffusion bilinear map on `D0h N` (`main.tex` lines 397–399). -/
noncomputable def advDiffBilinLinear (N : ℕ) (βx βy : Dh N) (ε : ℝ) :
    D0h N →ₗ[ℝ] D0h N →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦
        l2Inner N (mulDh N βx (nablaXPos N u.toDh) + mulDh N βy (nablaYPos N u.toDh)) v.toDh +
          ε * gradInner N u.toDh v.toDh
      map_add' := fun v₁ v₂ ↦ by
        simp only [D0h.toDh_add, l2Inner_add_right, gradInner_add_right]; ring
      map_smul' := fun c v ↦ by
        simp only [D0h.toDh_smul, l2Inner_smul_right, gradInner_smul_right, RingHom.id_apply,
          smul_eq_mul]; ring }
  map_add' u₁ u₂ := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, D0h.toDh_add, map_add,
      mulDh_add_right, l2Inner_add_left, gradInner_add_left]; ring
  map_smul' c u := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      smul_eq_mul, D0h.toDh_smul, map_smul, mulDh_smul_right, l2Inner_add_left,
      l2Inner_smul_left, gradInner_smul_left]; ring

@[simp]
theorem advDiffBilinLinear_apply (N : ℕ) (βx βy : Dh N) (ε : ℝ) (u v : D0h N) :
    advDiffBilinLinear N βx βy ε u v =
      l2Inner N (mulDh N βx (nablaXPos N u.toDh) + mulDh N βy (nablaYPos N u.toDh)) v.toDh +
        ε * gradInner N u.toDh v.toDh := by
  rfl

/-- Continuous discrete advection–diffusion bilinear form `b : D0h N →L[ℝ] D0h N →L[ℝ] ℝ`
(`main.tex` eqs. (396)–(400)). -/
noncomputable def advDiffBilin (N : ℕ) [NeZero N] (βx βy : Dh N) (ε : ℝ) :
    D0h N →L[ℝ] D0h N →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap :
        (D0h N →ₗ[ℝ] ℝ) ≃ₗ[ℝ] StrongDual ℝ (D0h N)).toLinearMap.comp
      (advDiffBilinLinear N βx βy ε))

theorem advDiffBilin_def (N : ℕ) [NeZero N] (βx βy : Dh N) (ε : ℝ) :
    advDiffBilin N βx βy ε =
      LinearMap.toContinuousLinearMap
        ((LinearMap.toContinuousLinearMap :
            (D0h N →ₗ[ℝ] ℝ) ≃ₗ[ℝ] StrongDual ℝ (D0h N)).toLinearMap.comp
          (advDiffBilinLinear N βx βy ε)) := by
  rfl

@[simp]
theorem advDiffBilin_apply (N : ℕ) [NeZero N] (βx βy : Dh N) (ε : ℝ) (u v : D0h N) :
    advDiffBilin N βx βy ε u v =
      l2Inner N (mulDh N βx (nablaXPos N u.toDh) + mulDh N βy (nablaYPos N u.toDh)) v.toDh +
        ε * gradInner N u.toDh v.toDh := by
  rfl

/-- Continuous right-hand linear functional `l(v) = (f, v)_h` on `D0h N` (`main.tex` line 399).
-/
noncomputable def advDiffRhs (N : ℕ) [NeZero N] (f : Dh N) : StrongDual ℝ (D0h N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v : D0h N ↦ l2Inner N f v.toDh
      map_add' := fun v₁ v₂ ↦ by simp [D0h.toDh_add, l2Inner_add_right]
      map_smul' := fun c v ↦ by simp [D0h.toDh_smul, l2Inner_smul_right] }

@[simp]
theorem advDiffRhs_apply (N : ℕ) [NeZero N] (f : Dh N) (v : D0h N) :
    advDiffRhs N f v = l2Inner N f v.toDh := by rfl

/-- Equivalence of `(L_h u, v)_h` and the weak bilinear form `b(u, v)` on `D0h N` (`main.tex`
lines 386–399). -/
theorem l2Inner_advDiffStrongOp_eq_advDiffBilin (N : ℕ) [NeZero N] (βx βy : Dh N) (ε : ℝ)
    (u v : D0h N) :
    l2Inner N (advDiffStrongOp N βx βy ε u.toDh) v.toDh = advDiffBilin N βx βy ε u v := by
  rw [advDiffStrongOp_apply, advDiffBilin_apply, sub_eq_add_neg, l2Inner_add_left, ← smul_neg,
    l2Inner_smul_left, l2Inner_neg_discreteLaplacian_d0h]

/-! ### 2. Discrete Boundedness (`lem:discrete-boundedness`) -/

/-- Grid sup-norm `‖β‖_∞ = max_{p ∈ Ω_h} max(|β_x(p)|, |β_y(p)|)` (`main.tex` line 465). -/
noncomputable def advectionInfNorm (N : ℕ) (βx βy : Dh N) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : GridPt N ↦ max |βx p| |βy p|

theorem advectionInfNorm_def (N : ℕ) (βx βy : Dh N) :
    advectionInfNorm N βx βy =
      Finset.univ.sup' Finset.univ_nonempty fun p : GridPt N ↦ max |βx p| |βy p| := by
  rfl

lemma advectionInfNorm_nonneg (N : ℕ) (βx βy : Dh N) : 0 ≤ advectionInfNorm N βx βy := by
  rw [advectionInfNorm_def]
  exact (abs_nonneg (βx (0, 0))).trans <| (le_max_left _ _).trans
    (Finset.le_sup' (f := fun p : GridPt N ↦ max |βx p| |βy p|) (Finset.mem_univ (0, 0)))

lemma abs_fst_le_advectionInfNorm (N : ℕ) (βx βy : Dh N) (p : GridPt N) :
    |βx p| ≤ advectionInfNorm N βx βy := by
  rw [advectionInfNorm_def]
  exact (le_max_left _ _).trans
    (Finset.le_sup' (f := fun q : GridPt N ↦ max |βx q| |βy q|) (Finset.mem_univ p))

lemma abs_snd_le_advectionInfNorm (N : ℕ) (βx βy : Dh N) (p : GridPt N) :
    |βy p| ≤ advectionInfNorm N βx βy := by
  rw [advectionInfNorm_def]
  exact (le_max_right _ _).trans
    (Finset.le_sup' (f := fun q : GridPt N ↦ max |βx q| |βy q|) (Finset.mem_univ p))

private lemma l2Norm_mulDh_le (N : ℕ) (β w : Dh N) {M : ℝ} (hβ : ∀ p : GridPt N, |β p| ≤ M) :
    l2Norm N (mulDh N β w) ≤ M * l2Norm N w := by
  have hM : 0 ≤ M := (abs_nonneg (β (0, 0))).trans (hβ (0, 0))
  rw [← sq_le_sq₀ (l2Norm_nonneg _ _) (mul_nonneg hM (l2Norm_nonneg _ _)),
    mul_pow, l2Norm_sq, l2Norm_sq]
  calc l2Inner N (mulDh N β w) (mulDh N β w)
      = stepSize N ^ 2 * ∑ p : GridPt N, mulDh N β w p * mulDh N β w p := l2Inner_def _ _ _
    _ ≤ stepSize N ^ 2 * ∑ p : GridPt N, M ^ 2 * (w p * w p) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) (sq_nonneg _)
        have hsq : β p ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs (β p)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hβ p) 2
        calc mulDh N β w p * mulDh N β w p
            = β p ^ 2 * (w p * w p) := by rw [mulDh_apply]; ring
          _ ≤ M ^ 2 * (w p * w p) := mul_le_mul_of_nonneg_right hsq (mul_self_nonneg _)
    _ = M ^ 2 * l2Inner N w w := by rw [← Finset.mul_sum, l2Inner_def]; ring

private lemma abs_l2Inner_mulDh_le (N : ℕ) (β w : Dh N) (u v : D0h N) {M : ℝ}
    (hM : 0 ≤ M) (hβ : ∀ p : GridPt N, |β p| ≤ M) (hw : l2Norm N w ≤ gradNorm N u.toDh) :
    |l2Inner N (mulDh N β w) v.toDh| ≤ M * gradNorm N u.toDh * l2Norm N v.toDh :=
  (abs_l2Inner_le _ _ _).trans <|
    (mul_le_mul_of_nonneg_right (l2Norm_mulDh_le N β w hβ) (l2Norm_nonneg _ _)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hM) (l2Norm_nonneg _ _))

private lemma abs_convection_le_l2Norm (N : ℕ) (βx βy : Dh N) (u v : D0h N) :
    |l2Inner N (mulDh N βx (nablaXPos N u.toDh) + mulDh N βy (nablaYPos N u.toDh)) v.toDh| ≤
      2 * advectionInfNorm N βx βy * gradNorm N u.toDh * l2Norm N v.toDh := by
  rw [l2Inner_add_left]
  have hβ := advectionInfNorm_nonneg N βx βy
  have hwx : l2Norm N (nablaXPos N u.toDh) ≤ gradNorm N u.toDh := by
    rw [l2Norm_def, gradNorm_def]; refine Real.sqrt_le_sqrt ?_; rw [gradInner_def]
    linarith [l2Inner_self_nonneg N (nablaYPos N u.toDh)]
  have hwy : l2Norm N (nablaYPos N u.toDh) ≤ gradNorm N u.toDh := by
    rw [l2Norm_def, gradNorm_def]; refine Real.sqrt_le_sqrt ?_; rw [gradInner_def]
    linarith [l2Inner_self_nonneg N (nablaXPos N u.toDh)]
  have hx := abs_l2Inner_mulDh_le N βx (nablaXPos N u.toDh) u v hβ
    (abs_fst_le_advectionInfNorm N βx βy) hwx
  have hy := abs_l2Inner_mulDh_le N βy (nablaYPos N u.toDh) u v hβ
    (abs_snd_le_advectionInfNorm N βx βy) hwy
  linarith [abs_add_le
    (l2Inner N (mulDh N βx (nablaXPos N u.toDh)) v.toDh)
    (l2Inner N (mulDh N βy (nablaYPos N u.toDh)) v.toDh)]

private lemma abs_gradInner_le (N : ℕ) [NeZero N] (u v : D0h N) :
    |gradInner N u.toDh v.toDh| ≤ gradNorm N u.toDh * gradNorm N v.toDh := by
  rw [← D0h.inner_eq_gradInner, ← D0h.norm_eq_gradNorm, ← D0h.norm_eq_gradNorm]
  exact abs_real_inner_le_norm u v

/-- Explicit-constant discrete boundedness of `advDiffBilin` parameterized by any Poincaré
constant `C` (`main.tex` lines 459–469). -/
theorem discreteBoundedness_withConst (N : ℕ) [NeZero N] (βx βy : Dh N) {ε C : ℝ}
    (hε : 0 ≤ ε) (hC : ∀ v : D0h N, l2Norm N v.toDh ≤ C * gradNorm N v.toDh)
    (u v : D0h N) :
    |advDiffBilin N βx βy ε u v| ≤
      (2 * C * advectionInfNorm N βx βy + ε) * gradNorm N u.toDh * gradNorm N v.toDh := by
  rw [advDiffBilin_apply]
  have hβ := advectionInfNorm_nonneg N βx βy
  have hgu := gradNorm_nonneg N u.toDh
  have hconv :
      |l2Inner N (mulDh N βx (nablaXPos N u.toDh) + mulDh N βy (nablaYPos N u.toDh)) v.toDh| ≤
        2 * C * advectionInfNorm N βx βy * gradNorm N u.toDh * gradNorm N v.toDh :=
    (abs_convection_le_l2Norm N βx βy u v).trans <|
      (mul_le_mul_of_nonneg_left (hC v) (by positivity)).trans_eq (by ring)
  have hdiff : |ε * gradInner N u.toDh v.toDh| ≤ ε * gradNorm N u.toDh * gradNorm N v.toDh := by
    rw [abs_mul, abs_of_nonneg hε, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_gradInner_le N u v) hε
  calc |l2Inner N (mulDh N βx (nablaXPos N u.toDh) + mulDh N βy (nablaYPos N u.toDh)) v.toDh +
          ε * gradInner N u.toDh v.toDh|
      ≤ |l2Inner N (mulDh N βx (nablaXPos N u.toDh) + mulDh N βy (nablaYPos N u.toDh)) v.toDh| +
          |ε * gradInner N u.toDh v.toDh| := abs_add_le _ _
    _ ≤ (2 * C * advectionInfNorm N βx βy + ε) * gradNorm N u.toDh * gradNorm N v.toDh := by
          linarith

/-- Sharp boundedness of `advDiffBilin` with constant `2 ‖β‖_∞ + ε` (via `C = 1`). -/
theorem discreteBoundedness_sharp (N : ℕ) [NeZero N] (βx βy : Dh N) {ε : ℝ} (hε : 0 ≤ ε)
    (u v : D0h N) :
    |advDiffBilin N βx βy ε u v| ≤
      (2 * advectionInfNorm N βx βy + ε) * gradNorm N u.toDh * gradNorm N v.toDh := by
  simpa using discreteBoundedness_withConst N βx βy (C := 1) hε
    (fun w ↦ by simpa using l2Norm_le_gradNorm N w) u v

/-- Boundedness of `advDiffBilin` using the paper's Poincaré constant `C = 2`, giving
`μ = 4 ‖β‖_∞ + ε` (`main.tex` line 467). -/
theorem discreteBoundedness_poincare (N : ℕ) [NeZero N] (βx βy : Dh N) {ε : ℝ} (hε : 0 ≤ ε)
    (u v : D0h N) :
    |advDiffBilin N βx βy ε u v| ≤
      (4 * advectionInfNorm N βx βy + ε) * gradNorm N u.toDh * gradNorm N v.toDh := by
  have h := discreteBoundedness_withConst N βx βy hε (l2Norm_le_two_mul_gradNorm N) u v
  linarith

/-- Hilbert-space norm version of sharp discrete boundedness on `D0h N`. -/
theorem discreteBoundedness_norm (N : ℕ) [NeZero N] (βx βy : Dh N) {ε : ℝ} (hε : 0 ≤ ε)
    (u v : D0h N) :
    |advDiffBilin N βx βy ε u v| ≤ (2 * advectionInfNorm N βx βy + ε) * ‖u‖ * ‖v‖ := by
  simpa [D0h.norm_eq_gradNorm] using discreteBoundedness_sharp N βx βy hε u v

/-- Boundedness of `b` (`lem:discrete-boundedness`, `main.tex` lines 405–411). -/
theorem discreteBoundedness (N : ℕ) [NeZero N] (βx βy : Dh N) (ε : ℝ) (hε : 0 ≤ ε) :
    ∃ μ > 0, ∀ u v : D0h N,
      advDiffBilin N βx βy ε u v ≤ μ * gradNorm N u.toDh * gradNorm N v.toDh := by
  refine ⟨2 * advectionInfNorm N βx βy + ε + 1, ?_, fun u v ↦ ?_⟩
  · linarith [advectionInfNorm_nonneg N βx βy]
  · have hsharp := (le_abs_self _).trans (discreteBoundedness_sharp N βx βy hε u v)
    have hgn : 0 ≤ gradNorm N u.toDh * gradNorm N v.toDh :=
      mul_nonneg (gradNorm_nonneg N u.toDh) (gradNorm_nonneg N v.toDh)
    exact hsharp.trans (by nlinarith)

/-! ### 3. Discrete Coercivity (`lem:discrete-inf-sup`) and Sharp Constant-Advection Analysis -/

/-- Explicit-constant discrete coercivity parameterized by any Poincaré constant `C`
(`main.tex` lines 473–492). -/
theorem discreteCoercivity_withConst (N : ℕ) [NeZero N] (βx βy : Dh N) (C ε : ℝ)
    (hC : ∀ u : D0h N, l2Norm N u.toDh ≤ C * gradNorm N u.toDh)
    (hε : 2 * C * advectionInfNorm N βx βy < ε) :
    0 < ε - 2 * C * advectionInfNorm N βx βy ∧
      ∀ u : D0h N,
        (ε - 2 * C * advectionInfNorm N βx βy) * gradNorm N u.toDh ^ 2 ≤
          advDiffBilin N βx βy ε u u := by
  refine ⟨sub_pos.mpr hε, fun u ↦ ?_⟩
  rw [advDiffBilin_apply, ← gradNorm_sq N u.toDh]
  have hβ := advectionInfNorm_nonneg N βx βy
  have hgu := gradNorm_nonneg N u.toDh
  have hconv :
      |l2Inner N (mulDh N βx (nablaXPos N u.toDh) + mulDh N βy (nablaYPos N u.toDh)) u.toDh| ≤
        2 * C * advectionInfNorm N βx βy * gradNorm N u.toDh ^ 2 :=
    (abs_convection_le_l2Norm N βx βy u u).trans <|
      (mul_le_mul_of_nonneg_left (hC u) (by positivity)).trans_eq (by ring)
  linarith [(abs_le.mp hconv).1]

/-- Discrete coercivity (`lem:discrete-inf-sup`, `main.tex` lines 473–479) using `C = 2` whenever
`4 ‖β‖_∞ < ε`. -/
theorem discreteCoercivity (N : ℕ) [NeZero N] (βx βy : Dh N) {ε : ℝ}
    (hε : 4 * advectionInfNorm N βx βy < ε) :
    ∃ α > 0, ∀ u : D0h N, α * gradNorm N u.toDh ^ 2 ≤ advDiffBilin N βx βy ε u u := by
  have h := discreteCoercivity_withConst N βx βy 2 ε (l2Norm_le_two_mul_gradNorm N) (by linarith)
  exact ⟨ε - 2 * 2 * advectionInfNorm N βx βy, h.1, h.2⟩

/-- Sharp general discrete coercivity using `C = 1` whenever `2 ‖β‖_∞ < ε`. -/
theorem discreteCoercivity_sharp (N : ℕ) [NeZero N] (βx βy : Dh N) {ε : ℝ}
    (hε : 2 * advectionInfNorm N βx βy < ε) :
    0 < ε - 2 * advectionInfNorm N βx βy ∧
      ∀ u : D0h N,
        (ε - 2 * advectionInfNorm N βx βy) * gradNorm N u.toDh ^ 2 ≤
          advDiffBilin N βx βy ε u u := by
  simpa using discreteCoercivity_withConst N βx βy 1 ε
    (fun w ↦ by simpa using l2Norm_le_gradNorm N w) (by linarith)

/-- Construct `IsCoercive (advDiffBilin N βx βy ε)` from a positive `gradNorm` bound. -/
theorem isCoercive_advDiffBilin_of_bound {N : ℕ} [NeZero N] {βx βy : Dh N} {ε α : ℝ}
    (hα : 0 < α)
    (hbound : ∀ u : D0h N, α * gradNorm N u.toDh ^ 2 ≤ advDiffBilin N βx βy ε u u) :
    IsCoercive (advDiffBilin N βx βy ε) :=
  ⟨α, hα, fun u ↦ by simpa [D0h.norm_eq_gradNorm, sq, mul_assoc] using hbound u⟩

/-- `IsCoercive` from `discreteCoercivity_withConst`. -/
theorem isCoercive_advDiffBilin_withConst (N : ℕ) [NeZero N] (βx βy : Dh N) (C ε : ℝ)
    (hC : ∀ u : D0h N, l2Norm N u.toDh ≤ C * gradNorm N u.toDh)
    (hε : 2 * C * advectionInfNorm N βx βy < ε) :
    IsCoercive (advDiffBilin N βx βy ε) :=
  let h := discreteCoercivity_withConst N βx βy C ε hC hε
  isCoercive_advDiffBilin_of_bound h.1 h.2

/-- Coercivity of `advDiffBilin` in Mathlib's `IsCoercive` predicate under `2 ‖β‖_∞ < ε`. -/
theorem isCoercive_advDiffBilin (N : ℕ) [NeZero N] (βx βy : Dh N) {ε : ℝ}
    (hε : 2 * advectionInfNorm N βx βy < ε) :
    IsCoercive (advDiffBilin N βx βy ε) :=
  let h := discreteCoercivity_sharp N βx βy hε
  isCoercive_advDiffBilin_of_bound h.1 h.2

/-- Exact diagonal identity for constant advection `(βx₀, βy₀)`:
`b(u, u) = (ε - h βx₀ / 2) ‖∇_{x+} u‖_h^2 + (ε - h βy₀ / 2) ‖∇_{y+} u‖_h^2`. -/
theorem advDiffBilin_const_self (N : ℕ) [NeZero N] (βx₀ βy₀ ε : ℝ) (u : D0h N) :
    advDiffBilin N ⟨fun _ ↦ βx₀⟩ ⟨fun _ ↦ βy₀⟩ ε u u =
      (ε - stepSize N * βx₀ / 2) * l2Inner N (nablaXPos N u.toDh) (nablaXPos N u.toDh) +
        (ε - stepSize N * βy₀ / 2) * l2Inner N (nablaYPos N u.toDh) (nablaYPos N u.toDh) := by
  rw [advDiffBilin_apply, mulDh_const_left, mulDh_const_left, l2Inner_add_left,
    l2Inner_smul_left, l2Inner_smul_left, gradInner_def]
  have hx : l2Inner N (nablaXPos N u.toDh) u.toDh =
      -(stepSize N / 2) * l2Inner N (nablaXPos N u.toDh) (nablaXPos N u.toDh) := by
    linarith [two_mul_l2Inner_nablaXPos_self N u]
  have hy : l2Inner N (nablaYPos N u.toDh) u.toDh =
      -(stepSize N / 2) * l2Inner N (nablaYPos N u.toDh) (nablaYPos N u.toDh) := by
    linarith [two_mul_l2Inner_nablaYPos_self N u]
  rw [hx, hy]; ring

/-- Sharp constant-advection coercivity bound when `h max(βx₀, βy₀) / 2 < ε`. -/
theorem discreteCoercivity_const_of_max (N : ℕ) [NeZero N] (βx₀ βy₀ ε : ℝ)
    (hε : stepSize N * max βx₀ βy₀ / 2 < ε) :
    0 < ε - stepSize N * max βx₀ βy₀ / 2 ∧
      ∀ u : D0h N,
        (ε - stepSize N * max βx₀ βy₀ / 2) * gradNorm N u.toDh ^ 2 ≤
          advDiffBilin N ⟨fun _ ↦ βx₀⟩ ⟨fun _ ↦ βy₀⟩ ε u u := by
  refine ⟨sub_pos.mpr hε, fun u ↦ ?_⟩
  rw [advDiffBilin_const_self, gradNorm_sq, gradInner_def, mul_add]
  have hh : 0 ≤ stepSize N := (stepSize_pos N).le
  have hcx : ε - stepSize N * max βx₀ βy₀ / 2 ≤ ε - stepSize N * βx₀ / 2 := by
    nlinarith [le_max_left βx₀ βy₀]
  have hcy : ε - stepSize N * max βx₀ βy₀ / 2 ≤ ε - stepSize N * βy₀ / 2 := by
    nlinarith [le_max_right βx₀ βy₀]
  exact add_le_add
    (mul_le_mul_of_nonneg_right hcx (l2Inner_self_nonneg N (nablaXPos N u.toDh)))
    (mul_le_mul_of_nonneg_right hcy (l2Inner_self_nonneg N (nablaYPos N u.toDh)))

/-- Sharp `IsCoercive` for constant advection when `h max(|βx₀|, |βy₀|) / 2 < ε`. -/
theorem isCoercive_advDiffBilin_const (N : ℕ) [NeZero N] (βx₀ βy₀ ε : ℝ)
    (hε : stepSize N * max |βx₀| |βy₀| / 2 < ε) :
    IsCoercive (advDiffBilin N ⟨fun _ ↦ βx₀⟩ ⟨fun _ ↦ βy₀⟩ ε) := by
  have hh : 0 ≤ stepSize N := (stepSize_pos N).le
  have hmax : max βx₀ βy₀ ≤ max |βx₀| |βy₀| :=
    max_le ((le_abs_self _).trans (le_max_left _ _)) ((le_abs_self _).trans (le_max_right _ _))
  have hlt : stepSize N * max βx₀ βy₀ / 2 < ε :=
    (by nlinarith : stepSize N * max βx₀ βy₀ / 2 ≤ stepSize N * max |βx₀| |βy₀| / 2).trans_lt hε
  have h := discreteCoercivity_const_of_max N βx₀ βy₀ ε hlt
  exact isCoercive_advDiffBilin_of_bound h.1 h.2

/-- Sharp `IsCoercive` for constant advection when `h max(βx₀, βy₀) / 2 < ε`. -/
theorem isCoercive_advDiffBilin_const_of_max (N : ℕ) [NeZero N] (βx₀ βy₀ ε : ℝ)
    (hε : stepSize N * max βx₀ βy₀ / 2 < ε) :
    IsCoercive (advDiffBilin N ⟨fun _ ↦ βx₀⟩ ⟨fun _ ↦ βy₀⟩ ε) :=
  have h := discreteCoercivity_const_of_max N βx₀ βy₀ ε hε
  isCoercive_advDiffBilin_of_bound h.1 h.2

/-! ### 4. Lax–Milgram Well-Posedness and Riesz Residual Representative -/

/-- Unique Lax–Milgram solution `u_EXACT ∈ D0h N` to `b(u, v) = l(v)` (`main.tex` line 494). -/
noncomputable def advDiffSolution (N : ℕ) [NeZero N] {βx βy : Dh N} {ε : ℝ}
    (hB : IsCoercive (advDiffBilin N βx βy ε)) (f : Dh N) : D0h N :=
  hB.solutionOfFunctional (advDiffRhs N f)

theorem advDiffSolution_def (N : ℕ) [NeZero N] {βx βy : Dh N} {ε : ℝ}
    (hB : IsCoercive (advDiffBilin N βx βy ε)) (f : Dh N) :
    advDiffSolution N hB f = hB.solutionOfFunctional (advDiffRhs N f) := by
  rfl

/-- Variational identity satisfied by `advDiffSolution`. -/
theorem advDiffSolution_spec (N : ℕ) [NeZero N] {βx βy : Dh N} {ε : ℝ}
    (hB : IsCoercive (advDiffBilin N βx βy ε)) (f : Dh N) (v : D0h N) :
    advDiffBilin N βx βy ε (advDiffSolution N hB f) v = advDiffRhs N f v :=
  hB.apply_solutionOfFunctional_eq (advDiffRhs N f) v

/-- Existence and uniqueness of the discrete weak solution in `D0h N` (`main.tex` line 494). -/
theorem existsUnique_advDiffSolution (N : ℕ) [NeZero N] {βx βy : Dh N} {ε : ℝ}
    (hB : IsCoercive (advDiffBilin N βx βy ε)) (f : Dh N) :
    ∃! u : D0h N, ∀ v : D0h N, advDiffBilin N βx βy ε u v = advDiffRhs N f v :=
  hB.existsUnique_forall_eq (advDiffRhs N f)

/-- Residual functional `v ↦ b(u, v) - l(v)` on `D0h N` (`main.tex` line 499). -/
noncomputable def residualFunctional (N : ℕ) [NeZero N] (βx βy : Dh N) (ε : ℝ) (f : Dh N)
    (u : D0h N) : StrongDual ℝ (D0h N) :=
  advDiffBilin N βx βy ε u - advDiffRhs N f

theorem residualFunctional_def (N : ℕ) [NeZero N] (βx βy : Dh N) (ε : ℝ) (f : Dh N)
    (u : D0h N) :
    residualFunctional N βx βy ε f u = advDiffBilin N βx βy ε u - advDiffRhs N f := by rfl

@[simp]
theorem residualFunctional_apply (N : ℕ) [NeZero N] (βx βy : Dh N) (ε : ℝ) (f : Dh N)
    (u v : D0h N) :
    residualFunctional N βx βy ε f u v = advDiffBilin N βx βy ε u v - advDiffRhs N f v := by
  rfl

/-- Riesz residual representative `r(u) ∈ D0h N` (`main.tex` lines 496–500). -/
noncomputable def resRep (N : ℕ) [NeZero N] (βx βy : Dh N) (ε : ℝ) (f : Dh N) (u : D0h N) :
    D0h N :=
  (InnerProductSpace.toDual ℝ (D0h N)).symm (residualFunctional N βx βy ε f u)

theorem resRep_def (N : ℕ) [NeZero N] (βx βy : Dh N) (ε : ℝ) (f : Dh N) (u : D0h N) :
    resRep N βx βy ε f u =
      (InnerProductSpace.toDual ℝ (D0h N)).symm (residualFunctional N βx βy ε f u) := by rfl

/-- Defining identity `(r(u), v)_{∇,h} = b(u, v) - l(v)` (`main.tex` line 499). -/
theorem gradInner_resRep_eq (N : ℕ) [NeZero N] (βx βy : Dh N) (ε : ℝ) (f : Dh N)
    (u v : D0h N) :
    gradInner N (resRep N βx βy ε f u).toDh v.toDh =
      advDiffBilin N βx βy ε u v - advDiffRhs N f v := by
  rw [← D0h.inner_eq_gradInner, resRep_def, InnerProductSpace.toDual_symm_apply,
    residualFunctional_apply]

/-- Existence and uniqueness of the Riesz residual representative `r(u)` (`main.tex` lines
496–500). -/
theorem existsUnique_resRep (N : ℕ) [NeZero N] (βx βy : Dh N) (ε : ℝ) (f : Dh N) (u : D0h N) :
    ∃! r : D0h N, ∀ v : D0h N,
      gradInner N r.toDh v.toDh = advDiffBilin N βx βy ε u v - advDiffRhs N f v := by
  refine ⟨resRep N βx βy ε f u, gradInner_resRep_eq N βx βy ε f u, fun r' hr' ↦ ?_⟩
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [D0h.inner_eq_gradInner, D0h.inner_eq_gradInner, hr' v, gradInner_resRep_eq]

/-! ### 5. Theorem 1 (Robustness), Laplace Specialization, and Section 3.3 Repair -/

/-- **Theorem 1 (Robustness, `main.tex` lines 503–516)**:
`(1 / μ) ‖r(u)‖_{∇,h} ≤ ‖u - u_EXACT‖_{∇,h} ≤ (1 / α) ‖r(u)‖_{∇,h}`. -/
theorem robustness_estimate (N : ℕ) [NeZero N] (βx βy : Dh N) {ε μ α : ℝ}
    (hμ_pos : 0 < μ) (hα_pos : 0 < α)
    (hμ : ∀ v w : D0h N,
      |advDiffBilin N βx βy ε v w| ≤ μ * gradNorm N v.toDh * gradNorm N w.toDh)
    (hα : ∀ v : D0h N, α * gradNorm N v.toDh ^ 2 ≤ advDiffBilin N βx βy ε v v)
    {f : Dh N} {uExact : D0h N}
    (huExact : ∀ v : D0h N, advDiffBilin N βx βy ε uExact v = advDiffRhs N f v)
    (u : D0h N) :
    (1 / μ) * gradNorm N (resRep N βx βy ε f u).toDh ≤ gradNorm N (u - uExact).toDh ∧
      gradNorm N (u - uExact).toDh ≤ (1 / α) * gradNorm N (resRep N βx βy ε f u).toDh := by
  set r := resRep N βx βy ε f u
  set e := u - uExact
  have hres : ∀ v : D0h N, gradInner N r.toDh v.toDh = advDiffBilin N βx βy ε e v := by
    intro v
    rw [gradInner_resRep_eq, ← huExact v]
    change advDiffBilin N βx βy ε u v - advDiffBilin N βx βy ε uExact v =
      advDiffBilin N βx βy ε (u - uExact) v
    rw [map_sub, sub_apply]
  have hr_nonneg := gradNorm_nonneg N r.toDh
  have he_nonneg := gradNorm_nonneg N e.toDh
  constructor
  · by_cases hr0 : gradNorm N r.toDh = 0
    · rw [hr0, mul_zero]; exact he_nonneg
    · have hr_pos : 0 < gradNorm N r.toDh := lt_of_le_of_ne hr_nonneg (Ne.symm hr0)
      have hsq : gradNorm N r.toDh ^ 2 ≤ μ * gradNorm N e.toDh * gradNorm N r.toDh := by
        rw [gradNorm_sq, hres r]; exact (le_abs_self _).trans (hμ e r)
      have hlin : gradNorm N r.toDh ≤ μ * gradNorm N e.toDh := by nlinarith
      rwa [one_div, inv_mul_le_iff₀ hμ_pos]
  · by_cases he0 : gradNorm N e.toDh = 0
    · rw [he0]; positivity
    · have he_pos : 0 < gradNorm N e.toDh := lt_of_le_of_ne he_nonneg (Ne.symm he0)
      have hsq : α * gradNorm N e.toDh ^ 2 ≤ gradNorm N r.toDh * gradNorm N e.toDh :=
        (hα e).trans (by rw [← hres e]; exact (le_abs_self _).trans (abs_gradInner_le N r e))
      have hlin : α * gradNorm N e.toDh ≤ gradNorm N r.toDh := by nlinarith
      rwa [one_div, le_inv_mul_iff₀ hα_pos]

/-- Theorem 1 robustness specialized to the canonical Lax–Milgram solution `advDiffSolution`. -/
theorem robustness_estimate_of_isCoercive (N : ℕ) [NeZero N] (βx βy : Dh N) {ε μ α : ℝ}
    (hμ_pos : 0 < μ) (hα_pos : 0 < α)
    (hμ : ∀ v w : D0h N,
      |advDiffBilin N βx βy ε v w| ≤ μ * gradNorm N v.toDh * gradNorm N w.toDh)
    (hα : ∀ v : D0h N, α * gradNorm N v.toDh ^ 2 ≤ advDiffBilin N βx βy ε v v)
    (f : Dh N) (u : D0h N) :
    let hB := isCoercive_advDiffBilin_of_bound hα_pos hα
    (1 / μ) * gradNorm N (resRep N βx βy ε f u).toDh ≤
        gradNorm N (u - advDiffSolution N hB f).toDh ∧
      gradNorm N (u - advDiffSolution N hB f).toDh ≤
        (1 / α) * gradNorm N (resRep N βx βy ε f u).toDh := by
  intro hB
  exact robustness_estimate N βx βy hμ_pos hα_pos hμ hα (advDiffSolution_spec N hB f) u

/-- Exact robustness for the Laplace problem `β = 0, ε = 1` (`main.tex` lines 655, 715):
`μ = α = 1`, `r(u) = u - u_EXACT`, and `‖r(u)‖_{∇,h} = ‖u - u_EXACT‖_{∇,h}`. -/
theorem laplace_exact_robustness (N : ℕ) [NeZero N] {f : Dh N} {u uExact : D0h N}
    (huExact : ∀ v : D0h N, advDiffBilin N 0 0 1 uExact v = advDiffRhs N f v) :
    resRep N 0 0 1 f u = u - uExact ∧
      gradNorm N (resRep N 0 0 1 f u).toDh = gradNorm N (u - uExact).toDh := by
  have hrep : resRep N 0 0 1 f u = u - uExact := by
    refine ext_inner_right ℝ fun v ↦ ?_
    have h0 : ∀ w : D0h N, advDiffBilin N 0 0 1 w v = gradInner N w.toDh v.toDh := by
      intro w
      rw [advDiffBilin_apply]
      have hz : mulDh N (0 : Dh N) (nablaXPos N w.toDh) +
          mulDh N (0 : Dh N) (nablaYPos N w.toDh) = 0 := by
        ext p
        simp [NumericalAnalysis.DiscreteL2Space.add_apply, mulDh_apply,
          NumericalAnalysis.DiscreteL2Space.zero_apply]
      rw [hz, l2Inner_zero_left, zero_add, one_mul]
    rw [D0h.inner_eq_gradInner, gradInner_resRep_eq, ← huExact v, h0 u, h0 uExact,
      ← D0h.inner_eq_gradInner, ← D0h.inner_eq_gradInner, ← inner_sub_left]
  exact ⟨hrep, by rw [hrep]⟩

/-! ### Section 3.3: Eriksson–Johnson Discrepancy Witness and Sharp Repair -/

/-- Eriksson–Johnson x-advection coefficient `β_x ≡ 1` (`main.tex` line 733). -/
noncomputable def ejBetaX (N : ℕ) : Dh N := ⟨fun _ ↦ 1⟩

theorem ejBetaX_def (N : ℕ) : ejBetaX N = ⟨fun _ ↦ 1⟩ := by rfl

@[simp]
theorem ejBetaX_apply (N : ℕ) (p : GridPt N) : ejBetaX N p = 1 := by rfl

/-- Eriksson–Johnson y-advection coefficient `β_y ≡ 0` (`main.tex` line 733). -/
noncomputable def ejBetaY (N : ℕ) : Dh N := 0

theorem ejBetaY_def (N : ℕ) : ejBetaY N = 0 := by rfl

@[simp]
theorem ejBetaY_apply (N : ℕ) (p : GridPt N) : ejBetaY N p = 0 := by rfl

/-- Eriksson–Johnson viscosity parameter `ε = 0.1 = 1 / 10` (`main.tex` line 733). -/
noncomputable def ejEps : ℝ := 1 / 10

theorem ejEps_def : ejEps = 1 / 10 := by rfl

private lemma l2Inner_nablaXPos_delta_interior (N : ℕ) [NeZero N] {p : GridPt N}
    (hp0 : 0 < p.1.1) (hpN : p.1.1 < N) :
    l2Inner N (nablaXPos N (delta N p)) (nablaXPos N (delta N p)) = 2 := by
  let pPrev : GridPt N := (⟨p.1.1 - 1, by omega⟩, p.2)
  have hne : pPrev ≠ p := fun h ↦ by
    have := congrArg (fun r : GridPt N ↦ r.1.1) h; dsimp [pPrev] at this; omega
  have hh := stepSize_ne_zero N
  rw [l2Inner_def]
  have hsum : ∑ q : GridPt N, nablaXPos N (delta N p) q * nablaXPos N (delta N p) q =
      ∑ q : GridPt N, ((if q = pPrev then 1 / stepSize N ^ 2 else 0) +
        (if q = p then 1 / stepSize N ^ 2 else 0)) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [nablaXPos_delta_interior N p q hp0 hpN]
    change (if q = pPrev then 1 / stepSize N else if q = p then -(1 / stepSize N) else 0) *
        (if q = pPrev then 1 / stepSize N else if q = p then -(1 / stepSize N) else 0) = _
    split_ifs with h1 h2
    · exact False.elim (hne (h1.symm.trans h2))
    all_goals ring
  rw [hsum, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  field_simp [hh]; ring

private lemma l2Inner_nablaYPos_delta_interior (N : ℕ) [NeZero N] {p : GridPt N}
    (hp0 : 0 < p.2.1) (hpN : p.2.1 < N) :
    l2Inner N (nablaYPos N (delta N p)) (nablaYPos N (delta N p)) = 2 := by
  let pPrev : GridPt N := (p.1, ⟨p.2.1 - 1, by omega⟩)
  have hne : pPrev ≠ p := fun h ↦ by
    have := congrArg (fun r : GridPt N ↦ r.2.1) h; dsimp [pPrev] at this; omega
  have hh := stepSize_ne_zero N
  rw [l2Inner_def]
  have hsum : ∑ q : GridPt N, nablaYPos N (delta N p) q * nablaYPos N (delta N p) q =
      ∑ q : GridPt N, ((if q = pPrev then 1 / stepSize N ^ 2 else 0) +
        (if q = p then 1 / stepSize N ^ 2 else 0)) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [nablaYPos_delta_interior N p q hp0 hpN]
    change (if q = pPrev then 1 / stepSize N else if q = p then -(1 / stepSize N) else 0) *
        (if q = pPrev then 1 / stepSize N else if q = p then -(1 / stepSize N) else 0) = _
    split_ifs with h1 h2
    · exact False.elim (hne (h1.symm.trans h2))
    all_goals ring
  rw [hsum, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  field_simp [hh]; ring

private lemma ej_deltaInterior_zero_eval (N : ℕ) (hN : 2 ≤ N) :
    let u := D0h.deltaInterior N (⟨0, by omega⟩, ⟨0, by omega⟩)
    gradNorm N u.toDh ^ 2 = 4 ∧
      @advDiffBilin N ⟨by omega⟩ (ejBetaX N) (ejBetaY N) (1 / 10) u u = 4 / 10 - stepSize N := by
  have : NeZero N := ⟨by omega⟩
  let q : InteriorPt N := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let u : D0h N := D0h.deltaInterior N q
  let p : GridPt N := interiorToGrid N q
  have hx : l2Inner N (nablaXPos N u.toDh) (nablaXPos N u.toDh) = 2 := by
    simpa [u, p] using l2Inner_nablaXPos_delta_interior N (p := p) (by simp [p, q])
      (by simp [p, q]; omega)
  have hy : l2Inner N (nablaYPos N u.toDh) (nablaYPos N u.toDh) = 2 := by
    simpa [u, p] using l2Inner_nablaYPos_delta_interior N (p := p) (by simp [p, q])
      (by simp [p, q]; omega)
  have hgn : gradNorm N u.toDh ^ 2 = 4 := by rw [gradNorm_sq, gradInner_def, hx, hy]; norm_num
  refine ⟨hgn, ?_⟩
  have hbx : ejBetaX N = ⟨fun _ ↦ 1⟩ := ejBetaX_def N
  have hby : ejBetaY N = ⟨fun _ ↦ 0⟩ := by ext r; simp [ejBetaY_apply]
  change advDiffBilin N (ejBetaX N) (ejBetaY N) (1 / 10) u u = 4 / 10 - stepSize N
  rw [hbx, hby, advDiffBilin_const_self, hx, hy]; ring

/-- **Discrepancy witness (`main.tex:805`)**: for every `N ≥ 2`, the paper's claimed
coercivity constant `α = ε = 0.1` fails at `u = δ_{1,1} ∈ D0h N` because the discrete forward
convection term contributes `-h ‖∇_{x+} u‖_h^2 / 2 < 0`. -/
theorem ej_coercivity_pointOne_fails (N : ℕ) (hN : 2 ≤ N) :
    let u := D0h.deltaInterior N (⟨0, by omega⟩, ⟨0, by omega⟩)
    @advDiffBilin N ⟨by omega⟩ (ejBetaX N) (ejBetaY N) (1 / 10) u u <
      (1 / 10) * gradNorm N u.toDh ^ 2 := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨hgn, hbil⟩ := ej_deltaInterior_zero_eval N hN
  have hh := stepSize_pos N
  dsimp only at hgn hbil ⊢
  rw [hgn, hbil]; linarith

/-- At `N = 2`, the Eriksson–Johnson discrete bilinear form with `ε = 1/10` is strictly negative at
`δ_{1,1}` (`b(δ_{1,1}, δ_{1,1}) = -1/10 < 0`), hence non-coercive. -/
theorem ej_coercivity_two_neg :
    let u := D0h.deltaInterior 2 (⟨0, by omega⟩, ⟨0, by omega⟩)
    advDiffBilin 2 (ejBetaX 2) (ejBetaY 2) (1 / 10) u u < 0 := by
  obtain ⟨_, hbil⟩ := ej_deltaInterior_zero_eval 2 (le_refl 2)
  dsimp only at hbil ⊢
  rw [hbil, stepSize_def]; norm_num

/-- **Sharp repair of Section 3.3 (`main.tex:733, 804–808`)**: for all `N > 5`,
`α = 1 / 10 - h / 2 > 0` is a valid coercivity constant for the Eriksson–Johnson bilinear form.
-/
theorem ej_coercivity_sharp (N : ℕ) (hN : 5 < N) :
    0 < (1 / 10 : ℝ) - stepSize N / 2 ∧
      ∀ u : D0h N,
        ((1 / 10 : ℝ) - stepSize N / 2) * gradNorm N u.toDh ^ 2 ≤
          @advDiffBilin N ⟨by omega⟩ (ejBetaX N) (ejBetaY N) (1 / 10) u u := by
  have : NeZero N := ⟨by omega⟩
  have hbx : ejBetaX N = ⟨fun _ ↦ 1⟩ := ejBetaX_def N
  have hby : ejBetaY N = ⟨fun _ ↦ 0⟩ := by ext p; simp [ejBetaY_apply]
  have hlt : stepSize N * max (1 : ℝ) 0 / 2 < 1 / 10 := by
    have hNreal : (5 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    rw [max_eq_left zero_le_one, stepSize_def]
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    calc (1 : ℝ) / (N : ℝ) * 1 / 2 = 1 / (2 * (N : ℝ)) := by ring
      _ < 1 / 10 := div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith)
  have h := discreteCoercivity_const_of_max N 1 0 (1 / 10) hlt
  rw [max_eq_left zero_le_one, mul_one] at h
  simpa [hbx, hby] using h

/-- Sharp `IsCoercive` for the Eriksson–Johnson bilinear form whenever `N > 5`. -/
theorem ej_isCoercive_sharp (N : ℕ) [NeZero N] (hN : 5 < N) :
    IsCoercive (advDiffBilin N (ejBetaX N) (ejBetaY N) (1 / 10)) :=
  have h := ej_coercivity_sharp N hN
  isCoercive_advDiffBilin_of_bound h.1 h.2

private lemma ej_advectionInfNorm (N : ℕ) :
    advectionInfNorm N (ejBetaX N) (ejBetaY N) = 1 := by
  rw [advectionInfNorm_def]
  have hpt : ∀ p : GridPt N, max |ejBetaX N p| |ejBetaY N p| = 1 := fun p ↦ by
    simp [ejBetaX_apply, ejBetaY_apply]
  simp_rw [hpt]
  exact Finset.sup'_const Finset.univ_nonempty 1

/-- Tighter Section 3.3 robustness using the sharp Poincaré constant `C = 1`, giving `μ = 21 / 10`
and `α = 1 / 10 - h / 2` for all `N > 5`. -/
theorem ej_robustness_tight (N : ℕ) (hN : 5 < N) (f : Dh N) {uExact : D0h N}
    (huExact : ∀ v : D0h N,
      @advDiffBilin N ⟨by omega⟩ (ejBetaX N) (ejBetaY N) (1 / 10) uExact v =
        @advDiffRhs N ⟨by omega⟩ f v)
    (u : D0h N) :
    (1 / (21 / 10 : ℝ)) *
        gradNorm N (@resRep N ⟨by omega⟩ (ejBetaX N) (ejBetaY N) (1 / 10) f u).toDh ≤
        gradNorm N (u - uExact).toDh ∧
      gradNorm N (u - uExact).toDh ≤
        (1 / ((1 / 10 : ℝ) - stepSize N / 2)) *
          gradNorm N (@resRep N ⟨by omega⟩ (ejBetaX N) (ejBetaY N) (1 / 10) f u).toDh := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨hα_pos, hα⟩ := ej_coercivity_sharp N hN
  have hμ : ∀ v w : D0h N,
      |advDiffBilin N (ejBetaX N) (ejBetaY N) (1 / 10) v w| ≤
        (21 / 10 : ℝ) * gradNorm N v.toDh * gradNorm N w.toDh := fun v w ↦ by
    have hs := discreteBoundedness_sharp N (ejBetaX N) (ejBetaY N) (ε := 1 / 10) (by norm_num) v w
    rw [ej_advectionInfNorm] at hs; norm_num at hs; exact hs
  exact robustness_estimate N (ejBetaX N) (ejBetaY N) (by norm_num) hα_pos hμ hα huExact u

/-- Sharp Section 3.3 robustness with `μ = 41 / 10` (`4.1`, as in `main.tex:805`) and sharp
`α = 1 / 10 - h / 2` for all `N > 5`. -/
theorem ej_robustness_sharp (N : ℕ) (hN : 5 < N) (f : Dh N) {uExact : D0h N}
    (huExact : ∀ v : D0h N,
      @advDiffBilin N ⟨by omega⟩ (ejBetaX N) (ejBetaY N) (1 / 10) uExact v =
        @advDiffRhs N ⟨by omega⟩ f v)
    (u : D0h N) :
    (1 / (41 / 10 : ℝ)) *
        gradNorm N (@resRep N ⟨by omega⟩ (ejBetaX N) (ejBetaY N) (1 / 10) f u).toDh ≤
        gradNorm N (u - uExact).toDh ∧
      gradNorm N (u - uExact).toDh ≤
        (1 / ((1 / 10 : ℝ) - stepSize N / 2)) *
          gradNorm N (@resRep N ⟨by omega⟩ (ejBetaX N) (ejBetaY N) (1 / 10) f u).toDh := by
  have ht := ej_robustness_tight N hN f huExact u
  have hnr := gradNorm_nonneg N (@resRep N ⟨by omega⟩ (ejBetaX N) (ejBetaY N) (1 / 10) f u).toDh
  exact ⟨(mul_le_mul_of_nonneg_right (by norm_num) hnr).trans ht.1, ht.2⟩

end

end Papers.arxiv_2401_02300
