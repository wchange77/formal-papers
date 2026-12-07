module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Haotian, Xinquan Shao, Liu Shuai,
   "Simple Verification and Implementation of Observer Error Dynamics Linearization: A Pascal's
   Triangle--Hessian Matrix Criterion", arXiv:2608.18804 (v1), https://arxiv.org/abs/2608.18804.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions for the Pascal's Triangle--Hessian Matrix Criterion

Defines the differential-geometric and multivariable calculus operators, observer canonical form
(OCF), high-order fully measured system (FMS) representation, Pascal--Hessian condition, explicit
indefinite integral formulas for the output-injection generators `B_r`, and multi-output block
extensions for `arXiv:2608.18804v1`.

## Main declarations

- `Papers.arxiv_2608_18804.partialCoord`, `secondPartialCoord`: coordinate partial derivatives.
- `Papers.arxiv_2608_18804.lieDeriv`, `iterLieDeriv`: Lie derivative `L_f^k h` along a vector
  field.
- `Papers.arxiv_2608_18804.obsCodistributionMatrix`, `HasFullObservabilityRank`,
  `obsTransformMap`: observability codistribution `Δ⊥` and coordinate map `Ψ(χ)`.
- `Papers.arxiv_2608_18804.ocfMatrixA`, `ocfRowC`, `ocfVectorField`, `IsTransformableToOCF`:
  single-output Observer Canonical Form (OCF) and local OCF linearizability.
- `Papers.arxiv_2608_18804.totalDerivOp`, `iterTotalDeriv`: total derivative operator `D` in
  observer coordinates.
- `Papers.arxiv_2608_18804.IsFullyMeasuredSingleOutput`, `SatisfiesPascalHessian`,
  `pascalHessianB`, `fmsToOcfCoord`: single-output FMS condition, Pascal--Hessian condition,
  integral generators `B_r`, and FMS-to-OCF diffeomorphism.
- `Papers.arxiv_2608_18804.multiBlockStart`, `multiOutputIdx`, `multiOffsetIdx`,
  `multiTotalDerivOp`, `iterMultiTotalDeriv`, `IsFullyMeasuredMultiOutput`,
  `SatisfiesMultiPascalHessian`, `multiPascalHessianB`, `multiOcfMatrixA`, `multiOcfMatrixC`,
  `multiObsCodistributionMatrix`, `HasFullMultiObservabilityRank`, `multiObsTransformMap`,
  `multiOcfVectorField`, `IsTransformableToMultiOCF`:
  multi-output equal-observability-index extensions and Kronecker block OCF.

## Source correspondence

- `FMCF_arXiv.tex` §1.1 (`sys11`--`sys2`, `sys3`, `fms-p`), §2.1--2.3 (`eq:ch2-vector field`,
  `Lie-bracket`, `lem:ocf`, `observerform-trans`, `eq:chain`, `fms`, `transform1`--`transform2`).
- `FMCF_arXiv.tex` §3.1--3.2 (`def:PH`, `eq:PH`, `thm:PH`, `eq:B0`--`eq:Br`, `eq:D`).
- `FMCF_arXiv.tex` §4 (`fms:mo`, `lem:D-multi`, `FMS-MO`, `PH:MO`, `thm:PHm`, `eq:B0m`--`eq:Brm`)
  and Appendix C (`app3`).

For the multi-output block coordinates, `multiBlockStart v a = v * a` implements the consistent
block-start convention `s_i = v (i - 1) + 1` matching `FMCF_arXiv.tex:709` and §5.2 rather than the
printed `s_i = (v - 1) i + 1` at `FMCF_arXiv.tex:663`; see `README.md` for full details.
-/

public section

namespace Papers.arxiv_2608_18804

open scoped Matrix

/-- First-order partial derivative `∂g/∂x_i` at `x ∈ ℝⁿ`. -/
noncomputable def partialCoord {n : ℕ} (i : Fin n) (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ g x (Pi.single i 1)

theorem partialCoord_def {n : ℕ} (i : Fin n) (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    partialCoord i g x = fderiv ℝ g x (Pi.single i 1) := by
  unfold partialCoord
  rfl

/-- Second-order partial derivative `∂²g/(∂x_i ∂x_j)` at `x ∈ ℝⁿ`. -/
noncomputable def secondPartialCoord {n : ℕ} (i j : Fin n) (g : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  partialCoord i (partialCoord j g) x

theorem secondPartialCoord_def {n : ℕ} (i j : Fin n) (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    secondPartialCoord i j g x = partialCoord i (partialCoord j g) x := by
  unfold secondPartialCoord
  rfl

/-- Lie derivative `L_f h(χ) = (∂h/∂χᵀ) f(χ)` of a scalar function `h` along a vector field `f`. -/
noncomputable def lieDeriv {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ) (χ : Fin n → ℝ) : ℝ :=
  fderiv ℝ h χ (f χ)

theorem lieDeriv_def {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ) (χ : Fin n → ℝ) :
    lieDeriv f h χ = fderiv ℝ h χ (f χ) := by
  unfold lieDeriv
  rfl

/-- Iterated Lie derivative `L_f^k h` defined recursively by `L_f^0 h = h` and
`L_f^{k+1} h = L_f(L_f^k h)`. -/
noncomputable def iterLieDeriv {n : ℕ} (k : ℕ) (f : (Fin n → ℝ) → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  Nat.rec h (fun _ ih ↦ lieDeriv f ih) k

@[simp]
theorem iterLieDeriv_zero {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (h : (Fin n → ℝ) → ℝ) :
    iterLieDeriv 0 f h = h := by
  unfold iterLieDeriv
  rfl

@[simp]
theorem iterLieDeriv_succ {n : ℕ} (k : ℕ) (f : (Fin n → ℝ) → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ) :
    iterLieDeriv (k + 1) f h = lieDeriv f (iterLieDeriv k f h) := by
  unfold iterLieDeriv
  rfl

/-- Coefficient matrix whose `r`-th row (`0 ≤ r < n`) is the covector `d(L_f^r h)(χ)`. -/
noncomputable def obsCodistributionMatrix (n : ℕ) (f : (Fin n → ℝ) → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ) (χ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r j ↦ partialCoord j (iterLieDeriv r.val f h) χ

theorem obsCodistributionMatrix_apply (n : ℕ) (f : (Fin n → ℝ) → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ) (χ : Fin n → ℝ) (r j : Fin n) :
    obsCodistributionMatrix n f h χ r j = partialCoord j (iterLieDeriv r.val f h) χ := by
  unfold obsCodistributionMatrix
  rfl

/-- Complete observability on `U`: the observability codistribution
`Δ⊥ = span {dh, dL_f h, ..., dL_f^{n-1} h}` has full rank `n` at every `χ ∈ U`. -/
def HasFullObservabilityRank (n : ℕ) (f : (Fin n → ℝ) → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ) (U : Set (Fin n → ℝ)) : Prop :=
  ∀ χ ∈ U, (obsCodistributionMatrix n f h χ).det ≠ 0

theorem hasFullObservabilityRank_def (n : ℕ) (f : (Fin n → ℝ) → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ) (U : Set (Fin n → ℝ)) :
    HasFullObservabilityRank n f h U =
      ∀ χ ∈ U, (obsCodistributionMatrix n f h χ).det ≠ 0 := by
  unfold HasFullObservabilityRank
  rfl

/-- Coordinate map `Ψ(χ) = (h(χ), L_f h(χ), ..., L_f^{n-1} h(χ))` sending `χ` to observer
coordinates `x`. -/
noncomputable def obsTransformMap (n : ℕ) (f : (Fin n → ℝ) → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ) (χ : Fin n → ℝ) : Fin n → ℝ :=
  fun r ↦ iterLieDeriv r.val f h χ

theorem obsTransformMap_apply (n : ℕ) (f : (Fin n → ℝ) → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ) (χ : Fin n → ℝ) (r : Fin n) :
    obsTransformMap n f h χ r = iterLieDeriv r.val f h χ := by
  unfold obsTransformMap
  rfl

/-- Lower-shift matrix `A ∈ ℝ^{n×n}` in the Observer Canonical Form, with `A_{i,j} = δ_{i, j+1}`. -/
def ocfMatrixA (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val + 1 then 1 else 0

theorem ocfMatrixA_apply (n : ℕ) (i j : Fin n) :
    ocfMatrixA n i j = if i.val = j.val + 1 then 1 else 0 := by
  unfold ocfMatrixA
  rfl

/-- Output row vector `C = [0, ..., 0, 1] ∈ ℝ^n` in the Observer Canonical Form. -/
def ocfRowC (n : ℕ) : Fin n → ℝ :=
  fun j ↦ if j.val + 1 = n then 1 else 0

theorem ocfRowC_apply (n : ℕ) (j : Fin n) :
    ocfRowC n j = if j.val + 1 = n then 1 else 0 := by
  unfold ocfRowC
  rfl

/-- Observer Canonical Form vector field `z ↦ A z + α(C z)`. -/
def ocfVectorField (n : ℕ) (α : ℝ → (Fin n → ℝ)) (z : Fin n → ℝ) : Fin n → ℝ :=
  ocfMatrixA n *ᵥ z + α (ocfRowC n ⬝ᵥ z)

theorem ocfVectorField_def (n : ℕ) (α : ℝ → (Fin n → ℝ)) (z : Fin n → ℝ) :
    ocfVectorField n α z = ocfMatrixA n *ᵥ z + α (ocfRowC n ⬝ᵥ z) := by
  unfold ocfVectorField
  rfl

/-- Local transformability of `(f, h)` into Observer Canonical Form (OCF) on an open set `U`:
around every `χ₀ ∈ U`, there exist a smooth local diffeomorphism `Φ` on an open neighborhood
`Φ.source ⊆ U` of `χ₀` and smooth output-injection functions `α : ℝ → ℝⁿ` pushing `f` forward to
`ocfVectorField n α` and pulling `z ↦ C z` back to `h`. -/
def IsTransformableToOCF (n : ℕ) (f : (Fin n → ℝ) → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ) (U : Set (Fin n → ℝ)) : Prop :=
  ∀ χ₀ ∈ U, ∃ (Φ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)) (α : ℝ → (Fin n → ℝ)),
    χ₀ ∈ Φ.source ∧
    Φ.source ⊆ U ∧
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ Φ.source ∧
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ.symm Φ.target ∧
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) α
      ((fun z : Fin n → ℝ ↦ ocfRowC n ⬝ᵥ z) '' Φ.target) ∧
    (∀ χ ∈ Φ.source, fderiv ℝ Φ χ (f χ) = ocfVectorField n α (Φ χ)) ∧
    (∀ χ ∈ Φ.source, h χ = ocfRowC n ⬝ᵥ Φ χ)

theorem isTransformableToOCF_def (n : ℕ) (f : (Fin n → ℝ) → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ) (U : Set (Fin n → ℝ)) :
    IsTransformableToOCF n f h U =
      ∀ χ₀ ∈ U, ∃ (Φ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)) (α : ℝ → (Fin n → ℝ)),
        χ₀ ∈ Φ.source ∧
        Φ.source ⊆ U ∧
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ Φ.source ∧
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ.symm Φ.target ∧
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) α
          ((fun z : Fin n → ℝ ↦ ocfRowC n ⬝ᵥ z) '' Φ.target) ∧
        (∀ χ ∈ Φ.source, fderiv ℝ Φ χ (f χ) = ocfVectorField n α (Φ χ)) ∧
        (∀ χ ∈ Φ.source, h χ = ocfRowC n ⬝ᵥ Φ χ) := by
  unfold IsTransformableToOCF
  rfl

/-- Observer-form vector field `f_p(x) = col{x₂, ..., xₙ, p(x)}` on `ℝⁿ`. -/
def observerVectorField (n : ℕ) (p : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if h : i.val + 1 < n then x ⟨i.val + 1, h⟩ else p x

theorem observerVectorField_apply_lt {n : ℕ} (p : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (i : Fin n) (hi : i.val + 1 < n) :
    observerVectorField n p x i = x ⟨i.val + 1, hi⟩ := by
  unfold observerVectorField
  simp [hi]

theorem observerVectorField_apply_last {n : ℕ} (hn : 0 < n) (p : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) :
    observerVectorField n p x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = p x := by
  unfold observerVectorField
  have hnot : ¬ (n - 1 + 1 < n) := by omega
  simp [hnot]

/-- Total derivative operator `D = ∑_{ℓ=1}^{n-1} x_{ℓ+1} ∂/∂x_ℓ` in observer coordinates. -/
noncomputable def totalDerivOp (n : ℕ) (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ l : Fin (n - 1), x ⟨l.val + 1, by omega⟩ * partialCoord ⟨l.val, by omega⟩ g x

theorem totalDerivOp_def (n : ℕ) (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    totalDerivOp n g x =
      ∑ l : Fin (n - 1), x ⟨l.val + 1, by omega⟩ * partialCoord ⟨l.val, by omega⟩ g x := by
  unfold totalDerivOp
  rfl

/-- Iterated total derivative operator `D^m g`. -/
noncomputable def iterTotalDeriv (n m : ℕ) (g : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  (totalDerivOp n)^[m] g

@[simp]
theorem iterTotalDeriv_zero (n : ℕ) (g : (Fin n → ℝ) → ℝ) :
    iterTotalDeriv n 0 g = g := by
  unfold iterTotalDeriv
  rfl

@[simp]
theorem iterTotalDeriv_succ (n m : ℕ) (g : (Fin n → ℝ) → ℝ) :
    iterTotalDeriv n (m + 1) g = totalDerivOp n (iterTotalDeriv n m g) := by
  unfold iterTotalDeriv
  exact Function.iterate_succ_apply' (totalDerivOp n) m g

/-- High-order fully measured system (FMS) property on `Ω ⊆ ℝⁿ`: there exist univariate
functions `B_0, ..., B_{n-1}` smooth on the output projection `{x₁ | x ∈ Ω}` such that
`p(x) = ∑_{r=0}^{n-1} D^r B_r(x₁)` for all `x ∈ Ω`. -/
def IsFullyMeasuredSingleOutput (n : ℕ) (p : (Fin n → ℝ) → ℝ) (Ω : Set (Fin n → ℝ)) : Prop :=
  ∃ B : Fin n → ℝ → ℝ,
    (∀ r, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B r)
      ((fun x : Fin n → ℝ ↦ x ⟨0, r.pos⟩) '' Ω)) ∧
    ∀ x ∈ Ω, p x = ∑ r : Fin n, iterTotalDeriv n r.val (fun y ↦ B r (y ⟨0, r.pos⟩)) x

theorem isFullyMeasuredSingleOutput_def (n : ℕ) (p : (Fin n → ℝ) → ℝ) (Ω : Set (Fin n → ℝ)) :
    IsFullyMeasuredSingleOutput n p Ω =
      ∃ B : Fin n → ℝ → ℝ,
        (∀ r, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B r)
          ((fun x : Fin n → ℝ ↦ x ⟨0, r.pos⟩) '' Ω)) ∧
        ∀ x ∈ Ω, p x = ∑ r : Fin n,
          iterTotalDeriv n r.val (fun y ↦ B r (y ⟨0, r.pos⟩)) x := by
  unfold IsFullyMeasuredSingleOutput
  rfl

/-- **Pascal--Hessian condition** (`def:PH`): for all `x ∈ Ω` and `0 ≤ i, j < n` (1-based
`i+1, j+1`), `∂²p/(∂x_i ∂x_j)(x) = Nat.choose (i + j) i * ∂²p/(∂x_0 ∂x_{i+j})(x)` when `i + j < n`,
and `0` when `i + j ≥ n`. -/
def SatisfiesPascalHessian (n : ℕ) (p : (Fin n → ℝ) → ℝ) (Ω : Set (Fin n → ℝ)) : Prop :=
  ∀ x ∈ Ω, ∀ i j : Fin n,
    if h : i.val + j.val < n then
      secondPartialCoord i j p x =
        (Nat.choose (i.val + j.val) i.val : ℝ) *
          secondPartialCoord ⟨0, by omega⟩ ⟨i.val + j.val, h⟩ p x
    else
      secondPartialCoord i j p x = 0

theorem satisfiesPascalHessian_def (n : ℕ) (p : (Fin n → ℝ) → ℝ) (Ω : Set (Fin n → ℝ)) :
    SatisfiesPascalHessian n p Ω =
      ∀ x ∈ Ω, ∀ i j : Fin n,
        if h : i.val + j.val < n then
          secondPartialCoord i j p x =
            (Nat.choose (i.val + j.val) i.val : ℝ) *
              secondPartialCoord ⟨0, by omega⟩ ⟨i.val + j.val, h⟩ p x
        else
          secondPartialCoord i j p x = 0 := by
  unfold SatisfiesPascalHessian
  rfl

/-- Explicit integral formulas (`eq:B0`--`eq:Br`) for the univariate functions `B_r(x₁)`:
`B_0(x₁) = p(x₁, 0, ..., 0)` and `B_r(x₁) = ∫_0^{x₁} (∂p/∂x_{r+1})(s, 0, ..., 0) ds` for `r ≥ 1`. -/
noncomputable def pascalHessianB (n : ℕ) (p : (Fin n → ℝ) → ℝ) (r : Fin n) (x₁ : ℝ) : ℝ :=
  if r.val = 0 then
    p (Pi.single ⟨0, r.pos⟩ x₁)
  else
    ∫ s in (0 : ℝ)..x₁, partialCoord r p (Pi.single ⟨0, r.pos⟩ s)

theorem pascalHessianB_zero {n : ℕ} (hn : 0 < n) (p : (Fin n → ℝ) → ℝ) (x₁ : ℝ) :
    pascalHessianB n p ⟨0, hn⟩ x₁ = p (Pi.single ⟨0, hn⟩ x₁) := by
  unfold pascalHessianB
  simp

theorem pascalHessianB_pos {n : ℕ} (p : (Fin n → ℝ) → ℝ) (r : Fin n) (hr : 0 < r.val)
    (x₁ : ℝ) :
    pascalHessianB n p r x₁ =
      ∫ s in (0 : ℝ)..x₁, partialCoord r p (Pi.single ⟨0, r.pos⟩ s) := by
  unfold pascalHessianB
  have hne : r.val ≠ 0 := Nat.ne_of_gt hr
  simp [hne]

/-- Coordinate transformation `z = Ψ'(x)` (`transform1`--`transform2`) from observer coordinates `x`
to Observer Canonical Form coordinates `z` generated by `B_0, ..., B_{n-1}`. -/
noncomputable def fmsToOcfCoord (n : ℕ) (B : Fin n → ℝ → ℝ) (x : Fin n → ℝ) (k : Fin n) : ℝ :=
  if hk : k.val + 1 = n then
    x ⟨0, by omega⟩
  else
    x ⟨n - 1 - k.val, by omega⟩ -
      ∑ r ∈ (Finset.Ico (k.val + 1) n).attach,
        iterTotalDeriv n (r.val - (k.val + 1))
          (fun y ↦ B ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩ (y ⟨0, by omega⟩)) x

theorem fmsToOcfCoord_last {n : ℕ} (hn : 0 < n) (B : Fin n → ℝ → ℝ) (x : Fin n → ℝ) :
    fmsToOcfCoord n B x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = x ⟨0, hn⟩ := by
  unfold fmsToOcfCoord
  have hk : n - 1 + 1 = n := Nat.sub_add_cancel hn
  simp [hk]

theorem fmsToOcfCoord_lt {n : ℕ} (B : Fin n → ℝ → ℝ) (x : Fin n → ℝ)
    (k : Fin n) (hk : k.val + 1 < n) :
    fmsToOcfCoord n B x k =
      x ⟨n - 1 - k.val, by omega⟩ -
        ∑ r ∈ (Finset.Ico (k.val + 1) n).attach,
          iterTotalDeriv n (r.val - (k.val + 1))
            (fun y ↦ B ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩ (y ⟨0, by omega⟩)) x := by
  unfold fmsToOcfCoord
  have hne : k.val + 1 ≠ n := Nat.ne_of_lt hk
  simp [hne]

/-- Start index `v * a` of the `a`-th output block (`0 ≤ a < ω`) in `Fin (ω * v)`
(corresponding to 1-based `s_i = v(i - 1) + 1`). -/
def multiBlockStart (v a : ℕ) : ℕ :=
  v * a

@[simp]
theorem multiBlockStart_def (v a : ℕ) : multiBlockStart v a = v * a := by
  unfold multiBlockStart
  rfl

/-- Output channel index `i / v` for coordinate `i` (`0 ≤ i < ω * v`), corresponding to
1-based `a(i) = ⌈i / v⌉`. -/
def multiOutputIdx (v i : ℕ) : ℕ :=
  i / v

@[simp]
theorem multiOutputIdx_def (v i : ℕ) : multiOutputIdx v i = i / v := by
  unfold multiOutputIdx
  rfl

/-- Within-block derivative offset `i % v` for coordinate `i` (`0 ≤ i < ω * v`), corresponding to
1-based `î = i - s_{a(i)}`. -/
def multiOffsetIdx (v i : ℕ) : ℕ :=
  i % v

@[simp]
theorem multiOffsetIdx_def (v i : ℕ) : multiOffsetIdx v i = i % v := by
  unfold multiOffsetIdx
  rfl

/-- Multi-output total derivative operator
`D = ∑_{a=0}^{ω-1} ∑_{ℓ=0}^{v-2} x_{v a + ℓ + 1} ∂_{v a + ℓ}` for equal observability index `v`. -/
noncomputable def multiTotalDerivOp (ω v : ℕ) (g : (Fin (ω * v) → ℝ) → ℝ)
    (x : Fin (ω * v) → ℝ) : ℝ :=
  ∑ a : Fin ω, ∑ l : Fin (v - 1),
    x ⟨v * a.val + l.val + 1, by
      have ha : a.val + 1 ≤ ω := a.isLt
      have hl : l.val + 1 < v := by omega
      calc v * a.val + l.val + 1
          < v * a.val + v := by omega
        _ = v * (a.val + 1) := by ring
        _ ≤ v * ω := Nat.mul_le_mul_left v ha
        _ = ω * v := Nat.mul_comm v ω⟩ *
      partialCoord ⟨v * a.val + l.val, by
        have ha : a.val + 1 ≤ ω := a.isLt
        have hl : l.val < v := by omega
        calc v * a.val + l.val
            < v * a.val + v := by omega
          _ = v * (a.val + 1) := by ring
          _ ≤ v * ω := Nat.mul_le_mul_left v ha
          _ = ω * v := Nat.mul_comm v ω⟩ g x

theorem multiTotalDerivOp_def (ω v : ℕ) (g : (Fin (ω * v) → ℝ) → ℝ) (x : Fin (ω * v) → ℝ) :
    multiTotalDerivOp ω v g x =
      ∑ a : Fin ω, ∑ l : Fin (v - 1),
        x ⟨v * a.val + l.val + 1, by
          have ha : a.val + 1 ≤ ω := a.isLt
          have hl : l.val + 1 < v := by omega
          calc v * a.val + l.val + 1
              < v * a.val + v := by omega
            _ = v * (a.val + 1) := by ring
            _ ≤ v * ω := Nat.mul_le_mul_left v ha
            _ = ω * v := Nat.mul_comm v ω⟩ *
          partialCoord ⟨v * a.val + l.val, by
            have ha : a.val + 1 ≤ ω := a.isLt
            have hl : l.val < v := by omega
            calc v * a.val + l.val
                < v * a.val + v := by omega
              _ = v * (a.val + 1) := by ring
              _ ≤ v * ω := Nat.mul_le_mul_left v ha
              _ = ω * v := Nat.mul_comm v ω⟩ g x := by
  unfold multiTotalDerivOp
  rfl

/-- Iterated multi-output total derivative operator `D^m g`. -/
noncomputable def iterMultiTotalDeriv (ω v m : ℕ) (g : (Fin (ω * v) → ℝ) → ℝ) :
    (Fin (ω * v) → ℝ) → ℝ :=
  (multiTotalDerivOp ω v)^[m] g

@[simp]
theorem iterMultiTotalDeriv_zero (ω v : ℕ) (g : (Fin (ω * v) → ℝ) → ℝ) :
    iterMultiTotalDeriv ω v 0 g = g := by
  unfold iterMultiTotalDeriv
  rfl

@[simp]
theorem iterMultiTotalDeriv_succ (ω v m : ℕ) (g : (Fin (ω * v) → ℝ) → ℝ) :
    iterMultiTotalDeriv ω v (m + 1) g = multiTotalDerivOp ω v (iterMultiTotalDeriv ω v m g) := by
  unfold iterMultiTotalDeriv
  exact Function.iterate_succ_apply' (multiTotalDerivOp ω v) m g

/-- Extract the `ω`-dimensional output vector `x₁ = (x_{s₁}, ..., x_{s_ω})` from `x ∈ ℝ^{ω v}`. -/
def multiOutputProj (ω v : ℕ) (hv : 0 < v) (x : Fin (ω * v) → ℝ) : Fin ω → ℝ :=
  fun a ↦ x ⟨v * a.val, by
    calc v * a.val
        < v * (a.val + 1) := Nat.lt_add_of_pos_right hv
      _ ≤ v * ω := Nat.mul_le_mul_left v a.isLt
      _ = ω * v := Nat.mul_comm v ω⟩

theorem multiOutputProj_apply (ω v : ℕ) (hv : 0 < v) (x : Fin (ω * v) → ℝ) (a : Fin ω) :
    multiOutputProj ω v hv x a =
      x ⟨v * a.val, by
        calc v * a.val
            < v * (a.val + 1) := Nat.lt_add_of_pos_right hv
          _ ≤ v * ω := Nat.mul_le_mul_left v a.isLt
          _ = ω * v := Nat.mul_comm v ω⟩ := by
  unfold multiOutputProj
  rfl

/-- Embed an output vector `y ∈ ℝ^ω` onto the section
`Σ = {x ∈ ℝ^{ω v} | x_i = 0 for i ∉ {s_a}}`. -/
def multiSectionEmbed (ω v : ℕ) (hv : 0 < v) (y : Fin ω → ℝ) : Fin (ω * v) → ℝ :=
  fun i ↦ if i.val % v = 0 then y ⟨i.val / v, (Nat.div_lt_iff_lt_mul hv).mpr i.isLt⟩ else 0

theorem multiSectionEmbed_apply (ω v : ℕ) (hv : 0 < v) (y : Fin ω → ℝ) (i : Fin (ω * v)) :
    multiSectionEmbed ω v hv y i =
      if i.val % v = 0 then y ⟨i.val / v, (Nat.div_lt_iff_lt_mul hv).mpr i.isLt⟩ else 0 := by
  unfold multiSectionEmbed
  rfl

theorem multiSectionEmbed_blockStart (ω v : ℕ) (hv : 0 < v) (y : Fin ω → ℝ) (a : Fin ω) :
    multiSectionEmbed ω v hv y ⟨v * a.val, by
      calc v * a.val
          < v * (a.val + 1) := Nat.lt_add_of_pos_right hv
        _ ≤ v * ω := Nat.mul_le_mul_left v a.isLt
        _ = ω * v := Nat.mul_comm v ω⟩ = y a := by
  unfold multiSectionEmbed
  have hmod : (v * a.val) % v = 0 := Nat.mul_mod_right v a.val
  have hdiv : (v * a.val) / v = a.val := Nat.mul_div_cancel_left a.val hv
  simp [hmod, hdiv]

/-- Multi-output high-order fully measured system (`FMS-MO`, Definition 3) for equal
observability index `v` on `Ω ⊆ ℝ^{ω v}`. -/
def IsFullyMeasuredMultiOutput (ω v : ℕ) (hv : 0 < v)
    (p : Fin ω → (Fin (ω * v) → ℝ) → ℝ) (Ω : Set (Fin (ω * v) → ℝ)) : Prop :=
  ∃ B : Fin ω → Fin v → (Fin ω → ℝ) → ℝ,
    (∀ k r, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B k r)
      (multiOutputProj ω v hv '' Ω)) ∧
    ∀ k, ∀ x ∈ Ω,
      p k x = ∑ r : Fin v,
        iterMultiTotalDeriv ω v r.val (fun z ↦ B k r (multiOutputProj ω v hv z)) x

theorem isFullyMeasuredMultiOutput_def (ω v : ℕ) (hv : 0 < v)
    (p : Fin ω → (Fin (ω * v) → ℝ) → ℝ) (Ω : Set (Fin (ω * v) → ℝ)) :
    IsFullyMeasuredMultiOutput ω v hv p Ω =
      ∃ B : Fin ω → Fin v → (Fin ω → ℝ) → ℝ,
        (∀ k r, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B k r)
          (multiOutputProj ω v hv '' Ω)) ∧
        ∀ k, ∀ x ∈ Ω,
          p k x = ∑ r : Fin v,
            iterMultiTotalDeriv ω v r.val (fun z ↦ B k r (multiOutputProj ω v hv z)) x := by
  unfold IsFullyMeasuredMultiOutput
  rfl

/-- Multi-output Pascal--Hessian condition (`PH:MO`, Definition 4) for equal observability index
`v`: for every `k < ω` and every `i, j < ω * v`, writing `a = i / v`, `b = j / v`, `î = i % v`,
`ĵ = j % v`, the Hessian entry `∂²p_k/(∂x_i ∂x_j)` equals `Nat.choose (î + ĵ) î *
∂²p_k/(∂x_{v a} ∂x_{v b + î + ĵ})` when `î + ĵ < v` and `0` when `î + ĵ ≥ v`. -/
def SatisfiesMultiPascalHessian (ω v : ℕ) (hv : 0 < v)
    (p : Fin ω → (Fin (ω * v) → ℝ) → ℝ) (Ω : Set (Fin (ω * v) → ℝ)) : Prop :=
  ∀ k : Fin ω, ∀ x ∈ Ω, ∀ i j : Fin (ω * v),
    let a := i.val / v
    let b := j.val / v
    let ihat := i.val % v
    let jhat := j.val % v
    if h : ihat + jhat < v then
      have ha : v * a < ω * v := by
        have hadiv : a < ω := (Nat.div_lt_iff_lt_mul hv).mpr i.isLt
        calc v * a < v * (a + 1) := Nat.lt_add_of_pos_right hv
          _ ≤ v * ω := Nat.mul_le_mul_left v hadiv
          _ = ω * v := Nat.mul_comm v ω
      have hb : v * b + (ihat + jhat) < ω * v := by
        have hbdiv : b < ω := (Nat.div_lt_iff_lt_mul hv).mpr j.isLt
        calc v * b + (ihat + jhat) < v * b + v := by omega
          _ = v * (b + 1) := by ring
          _ ≤ v * ω := Nat.mul_le_mul_left v hbdiv
          _ = ω * v := Nat.mul_comm v ω
      secondPartialCoord i j (p k) x =
        (Nat.choose (ihat + jhat) ihat : ℝ) *
          secondPartialCoord ⟨v * a, ha⟩ ⟨v * b + (ihat + jhat), hb⟩ (p k) x
    else
      secondPartialCoord i j (p k) x = 0

theorem satisfiesMultiPascalHessian_def (ω v : ℕ) (hv : 0 < v)
    (p : Fin ω → (Fin (ω * v) → ℝ) → ℝ) (Ω : Set (Fin (ω * v) → ℝ)) :
    SatisfiesMultiPascalHessian ω v hv p Ω =
      ∀ k : Fin ω, ∀ x ∈ Ω, ∀ i j : Fin (ω * v),
        let a := i.val / v
        let b := j.val / v
        let ihat := i.val % v
        let jhat := j.val % v
        if h : ihat + jhat < v then
          have ha : v * a < ω * v := by
            have hadiv : a < ω := (Nat.div_lt_iff_lt_mul hv).mpr i.isLt
            calc v * a < v * (a + 1) := Nat.lt_add_of_pos_right hv
              _ ≤ v * ω := Nat.mul_le_mul_left v hadiv
              _ = ω * v := Nat.mul_comm v ω
          have hb : v * b + (ihat + jhat) < ω * v := by
            have hbdiv : b < ω := (Nat.div_lt_iff_lt_mul hv).mpr j.isLt
            calc v * b + (ihat + jhat) < v * b + v := by omega
              _ = v * (b + 1) := by ring
              _ ≤ v * ω := Nat.mul_le_mul_left v hbdiv
              _ = ω * v := Nat.mul_comm v ω
          secondPartialCoord i j (p k) x =
            (Nat.choose (ihat + jhat) ihat : ℝ) *
              secondPartialCoord ⟨v * a, ha⟩ ⟨v * b + (ihat + jhat), hb⟩ (p k) x
        else
          secondPartialCoord i j (p k) x = 0 := by
  unfold SatisfiesMultiPascalHessian
  rfl

/-- Truncated output vector `y_{1..j}` keeping coordinates `0 .. j` of `y ∈ ℝ^ω` and zeroing
out coordinates `> j` (used in the path-integral formula `eq:Brm`). -/
def prefixOutputVec {ω : ℕ} (j : Fin ω) (y : Fin ω → ℝ) (s : ℝ) : Fin ω → ℝ :=
  fun m ↦ if m.val < j.val then y m else if m = j then s else 0

theorem prefixOutputVec_lt {ω : ℕ} (j m : Fin ω) (hm : m.val < j.val) (y : Fin ω → ℝ) (s : ℝ) :
    prefixOutputVec j y s m = y m := by
  unfold prefixOutputVec
  simp [hm]

theorem prefixOutputVec_self {ω : ℕ} (j : Fin ω) (y : Fin ω → ℝ) (s : ℝ) :
    prefixOutputVec j y s j = s := by
  unfold prefixOutputVec
  simp

theorem prefixOutputVec_gt {ω : ℕ} (j m : Fin ω) (hm : j.val < m.val) (y : Fin ω → ℝ) (s : ℝ) :
    prefixOutputVec j y s m = 0 := by
  unfold prefixOutputVec
  have h1 : ¬ (m.val < j.val) := by omega
  have h2 : m ≠ j := fun h ↦ by subst h; exact Nat.lt_irrefl _ hm
  simp [h1, h2]

/-- Explicit path-integral formulas (`eq:B0m`--`eq:Brm`) for the multi-output generators
`B_{k, r}(y)` (`0 ≤ k < ω`, `0 ≤ r < v`). -/
noncomputable def multiPascalHessianB (ω v : ℕ) (hv : 0 < v)
    (p : Fin ω → (Fin (ω * v) → ℝ) → ℝ) (k : Fin ω) (r : Fin v) (y : Fin ω → ℝ) : ℝ :=
  if r.val = 0 then
    p k (multiSectionEmbed ω v hv y)
  else
    ∑ j : Fin ω,
      ∫ s in (0 : ℝ)..y j,
        partialCoord ⟨v * j.val + r.val, by
          have hj : j.val + 1 ≤ ω := j.isLt
          calc v * j.val + r.val
              < v * j.val + v := by omega
            _ = v * (j.val + 1) := by ring
            _ ≤ v * ω := Nat.mul_le_mul_left v hj
            _ = ω * v := Nat.mul_comm v ω⟩ (p k)
          (multiSectionEmbed ω v hv (prefixOutputVec j y s))

theorem multiPascalHessianB_zero {ω v : ℕ} (hv : 0 < v)
    (p : Fin ω → (Fin (ω * v) → ℝ) → ℝ) (k : Fin ω) (y : Fin ω → ℝ) :
    multiPascalHessianB ω v hv p k ⟨0, hv⟩ y = p k (multiSectionEmbed ω v hv y) := by
  unfold multiPascalHessianB
  simp

theorem multiPascalHessianB_pos {ω v : ℕ} (hv : 0 < v)
    (p : Fin ω → (Fin (ω * v) → ℝ) → ℝ) (k : Fin ω) (r : Fin v) (hr : 0 < r.val)
    (y : Fin ω → ℝ) :
    multiPascalHessianB ω v hv p k r y =
      ∑ j : Fin ω,
        ∫ s in (0 : ℝ)..y j,
          partialCoord ⟨v * j.val + r.val, by
            have hj : j.val + 1 ≤ ω := j.isLt
            calc v * j.val + r.val
                < v * j.val + v := by omega
              _ = v * (j.val + 1) := by ring
              _ ≤ v * ω := Nat.mul_le_mul_left v hj
              _ = ω * v := Nat.mul_comm v ω⟩ (p k)
            (multiSectionEmbed ω v hv (prefixOutputVec j y s)) := by
  unfold multiPascalHessianB
  have hne : r.val ≠ 0 := Nat.ne_of_gt hr
  simp [hne]

/-- Multi-output Observer Canonical Form block matrix `A = I_ω ⊗ A_0 ∈ ℝ^{(ω v)×(ω v)}`
(`app3`). -/
def multiOcfMatrixA (ω v : ℕ) : Matrix (Fin (ω * v)) (Fin (ω * v)) ℝ :=
  Matrix.of fun i j ↦
    if i.val / v = j.val / v ∧ i.val % v = j.val % v + 1 then 1 else 0

theorem multiOcfMatrixA_apply (ω v : ℕ) (i j : Fin (ω * v)) :
    multiOcfMatrixA ω v i j =
      if i.val / v = j.val / v ∧ i.val % v = j.val % v + 1 then 1 else 0 := by
  unfold multiOcfMatrixA
  rfl

/-- Multi-output Observer Canonical Form output matrix `C = I_ω ⊗ C_0 ∈ ℝ^{ω×(ω v)}`
(`app3`). -/
def multiOcfMatrixC (ω v : ℕ) : Matrix (Fin ω) (Fin (ω * v)) ℝ :=
  Matrix.of fun a j ↦
    if j.val / v = a.val ∧ j.val % v + 1 = v then 1 else 0

theorem multiOcfMatrixC_apply (ω v : ℕ) (a : Fin ω) (j : Fin (ω * v)) :
    multiOcfMatrixC ω v a j =
      if j.val / v = a.val ∧ j.val % v + 1 = v then 1 else 0 := by
  unfold multiOcfMatrixC
  rfl

/-- Multi-output observability codistribution matrix (`mspan`, `FMCF_arXiv.tex:655--662`),
whose `(v * a + ℓ)`-th row (`a : Fin ω`, `ℓ : Fin v`) is `d(L_f^ℓ h_a)(χ)`. -/
noncomputable def multiObsCodistributionMatrix (ω v : ℕ) (hv : 0 < v)
    (f : (Fin (ω * v) → ℝ) → (Fin (ω * v) → ℝ))
    (h : Fin ω → (Fin (ω * v) → ℝ) → ℝ) (χ : Fin (ω * v) → ℝ) :
    Matrix (Fin (ω * v)) (Fin (ω * v)) ℝ :=
  Matrix.of fun r c ↦
    partialCoord c
      (iterLieDeriv (r.val % v) f (h ⟨r.val / v, (Nat.div_lt_iff_lt_mul hv).mpr r.isLt⟩)) χ

theorem multiObsCodistributionMatrix_apply (ω v : ℕ) (hv : 0 < v)
    (f : (Fin (ω * v) → ℝ) → (Fin (ω * v) → ℝ))
    (h : Fin ω → (Fin (ω * v) → ℝ) → ℝ) (χ : Fin (ω * v) → ℝ) (r c : Fin (ω * v)) :
    multiObsCodistributionMatrix ω v hv f h χ r c =
      partialCoord c
        (iterLieDeriv (r.val % v) f (h ⟨r.val / v, (Nat.div_lt_iff_lt_mul hv).mpr r.isLt⟩)) χ := by
  unfold multiObsCodistributionMatrix
  rfl

/-- Complete multi-output observability on `U` with equal observability indices `v`: the
codistribution spanned by `{d(L_f^ℓ h_a)(χ) | a < ω, ℓ < v}` has full rank `n = ω * v` at every
`χ ∈ U` (`mspan`, `app3`). -/
def HasFullMultiObservabilityRank (ω v : ℕ) (hv : 0 < v)
    (f : (Fin (ω * v) → ℝ) → (Fin (ω * v) → ℝ))
    (h : Fin ω → (Fin (ω * v) → ℝ) → ℝ) (U : Set (Fin (ω * v) → ℝ)) : Prop :=
  ∀ χ ∈ U, (multiObsCodistributionMatrix ω v hv f h χ).det ≠ 0

theorem hasFullMultiObservabilityRank_def (ω v : ℕ) (hv : 0 < v)
    (f : (Fin (ω * v) → ℝ) → (Fin (ω * v) → ℝ))
    (h : Fin ω → (Fin (ω * v) → ℝ) → ℝ) (U : Set (Fin (ω * v) → ℝ)) :
    HasFullMultiObservabilityRank ω v hv f h U =
      ∀ χ ∈ U, (multiObsCodistributionMatrix ω v hv f h χ).det ≠ 0 := by
  unfold HasFullMultiObservabilityRank
  rfl

/-- Multi-output observability coordinate map `Ψ(χ)` sending coordinate `v * a + ℓ` to
`L_f^ℓ h_a(χ)` (`FMCF_arXiv.tex:663`, using the repaired block start `s_i = v(i - 1) + 1`). -/
noncomputable def multiObsTransformMap (ω v : ℕ) (hv : 0 < v)
    (f : (Fin (ω * v) → ℝ) → (Fin (ω * v) → ℝ))
    (h : Fin ω → (Fin (ω * v) → ℝ) → ℝ) (χ : Fin (ω * v) → ℝ) : Fin (ω * v) → ℝ :=
  fun r ↦
    iterLieDeriv (r.val % v) f (h ⟨r.val / v, (Nat.div_lt_iff_lt_mul hv).mpr r.isLt⟩) χ

theorem multiObsTransformMap_apply (ω v : ℕ) (hv : 0 < v)
    (f : (Fin (ω * v) → ℝ) → (Fin (ω * v) → ℝ))
    (h : Fin ω → (Fin (ω * v) → ℝ) → ℝ) (χ : Fin (ω * v) → ℝ) (r : Fin (ω * v)) :
    multiObsTransformMap ω v hv f h χ r =
      iterLieDeriv (r.val % v) f (h ⟨r.val / v, (Nat.div_lt_iff_lt_mul hv).mpr r.isLt⟩) χ := by
  unfold multiObsTransformMap
  rfl

/-- Kronecker multi-output Observer Canonical Form vector field
`z ↦ (I_ω ⊗ A_0) z + α((I_ω ⊗ C_0) z)` (`app3`, `FMCF_arXiv.tex:1109--1126`). -/
def multiOcfVectorField (ω v : ℕ) (α : (Fin ω → ℝ) → (Fin (ω * v) → ℝ))
    (z : Fin (ω * v) → ℝ) : Fin (ω * v) → ℝ :=
  multiOcfMatrixA ω v *ᵥ z + α (multiOcfMatrixC ω v *ᵥ z)

theorem multiOcfVectorField_def (ω v : ℕ) (α : (Fin ω → ℝ) → (Fin (ω * v) → ℝ))
    (z : Fin (ω * v) → ℝ) :
    multiOcfVectorField ω v α z =
      multiOcfMatrixA ω v *ᵥ z + α (multiOcfMatrixC ω v *ᵥ z) := by
  unfold multiOcfVectorField
  rfl

/-- Local transformability of a multi-output system `(f, h)` into Kronecker Observer Canonical Form
(`app3`, `FMCF_arXiv.tex:1109--1128`) on an open set `U ⊆ ℝ^{ω v}`: around every `χ₀ ∈ U`, there
exist a smooth local diffeomorphism `Φ` on an open neighborhood `Φ.source ⊆ U` of `χ₀` and smooth
output-injection functions `α : ℝ^ω → ℝ^{ω v}` pushing `f` forward to `multiOcfVectorField ω v α`
and pulling `z ↦ (I_ω ⊗ C_0) z` back to `h`. -/
def IsTransformableToMultiOCF (ω v : ℕ)
    (f : (Fin (ω * v) → ℝ) → (Fin (ω * v) → ℝ))
    (h : Fin ω → (Fin (ω * v) → ℝ) → ℝ) (U : Set (Fin (ω * v) → ℝ)) : Prop :=
  ∀ χ₀ ∈ U,
    ∃ (Φ : OpenPartialHomeomorph (Fin (ω * v) → ℝ) (Fin (ω * v) → ℝ))
      (α : (Fin ω → ℝ) → (Fin (ω * v) → ℝ)),
      χ₀ ∈ Φ.source ∧
      Φ.source ⊆ U ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ Φ.source ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ.symm Φ.target ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) α
        ((fun z : Fin (ω * v) → ℝ ↦ multiOcfMatrixC ω v *ᵥ z) '' Φ.target) ∧
      (∀ χ ∈ Φ.source, fderiv ℝ Φ χ (f χ) = multiOcfVectorField ω v α (Φ χ)) ∧
      (∀ χ ∈ Φ.source, ∀ a : Fin ω, h a χ = (multiOcfMatrixC ω v *ᵥ Φ χ) a)

theorem isTransformableToMultiOCF_def (ω v : ℕ)
    (f : (Fin (ω * v) → ℝ) → (Fin (ω * v) → ℝ))
    (h : Fin ω → (Fin (ω * v) → ℝ) → ℝ) (U : Set (Fin (ω * v) → ℝ)) :
    IsTransformableToMultiOCF ω v f h U =
      ∀ χ₀ ∈ U,
        ∃ (Φ : OpenPartialHomeomorph (Fin (ω * v) → ℝ) (Fin (ω * v) → ℝ))
          (α : (Fin ω → ℝ) → (Fin (ω * v) → ℝ)),
          χ₀ ∈ Φ.source ∧
          Φ.source ⊆ U ∧
          ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ Φ.source ∧
          ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ.symm Φ.target ∧
          ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) α
            ((fun z : Fin (ω * v) → ℝ ↦ multiOcfMatrixC ω v *ᵥ z) '' Φ.target) ∧
          (∀ χ ∈ Φ.source, fderiv ℝ Φ χ (f χ) = multiOcfVectorField ω v α (Φ χ)) ∧
          (∀ χ ∈ Φ.source, ∀ a : Fin ω, h a χ = (multiOcfMatrixC ω v *ᵥ Φ χ) a) := by
  unfold IsTransformableToMultiOCF
  rfl

end Papers.arxiv_2608_18804
