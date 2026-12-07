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

public import Papers.arxiv_2608_18804.Defs
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Total Derivative Operator Calculus and Pascal--Hessian Identities

Proves smoothness, linearity, Schwarz symmetry, prefix-variable dependence, commutation
identities with coordinate partial derivatives, the Pascal--Hessian property of iterated total
derivatives `D^m B(x₁)`, and smoothness/differentiation of the integral generators `B_r(x₁)` for
`arXiv:2608.18804v1`.

## Main declarations

- `Papers.arxiv_2608_18804.contDiff_partialCoord`,
  `Papers.arxiv_2608_18804.contDiff_totalDerivOp`,
  `Papers.arxiv_2608_18804.contDiff_iterTotalDeriv`: smoothness preservation under partial
  derivatives and `D^m`.
- `Papers.arxiv_2608_18804.partialCoord_comm`: Schwarz symmetry of second coordinate partial
  derivatives for smooth functions.
- `Papers.arxiv_2608_18804.iterTotalDeriv_depends_on_prefix`,
  `Papers.arxiv_2608_18804.iterTotalDeriv_univariate_piSingle_zero`: prefix-coordinate
  dependence of `D^r F(x₁)` and vanishing of `D^m F(x₁)` (`m ≥ 1`) on the section
  `Σ = {x | x₂ = ⋯ = xₙ = 0}`.
- `Papers.arxiv_2608_18804.partialCoord_totalDerivOp`,
  `Papers.arxiv_2608_18804.partialCoord_iterTotalDeriv_leibniz`,
  `Papers.arxiv_2608_18804.partialCoord_iterTotalDeriv`: commutator `[∂_i, D]`, binomial Leibniz
  expansion, and univariate formula `∂_i D^m F(x₁) = choose m i * D^{m-i} F'(x₁)`.
- `Papers.arxiv_2608_18804.secondPartialCoord_iterTotalDeriv_univariate`,
  `Papers.arxiv_2608_18804.iterTotalDeriv_univariate_satisfiesPascalHessian`: Pascal--Hessian
  identity for `D^m B(x₁)` (`m < n`).
- `Papers.arxiv_2608_18804.contDiff_pascalHessianB`,
  `Papers.arxiv_2608_18804.deriv_pascalHessianB_pos`: smoothness and derivative identity
  `B_r'(x₁) = (∂p/∂x_{r+1})(x₁, 0, ..., 0)` for `r ≥ 1`.

## Source correspondence

- `FMCF_arXiv.tex` §3.1 (`eq:B0`--`eq:Br`), §3.2 (`eq:D`, `lem-1`, `lem-D`, `binom`,
  `binom1`--`binom3`, `eq:res`).
-/

public section

namespace Papers.arxiv_2608_18804

/-! ### Smoothness, Linearity, and Schwarz Symmetry of Coordinate Derivatives -/

private lemma differentiable_of_contDiff_infty {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    Differentiable ℝ f :=
  (contDiff_infty_iff_fderiv.mp hf).1

/-- Coordinate partial derivatives of a smooth function on `ℝⁿ` are smooth. -/
theorem contDiff_partialCoord {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (i : Fin n) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (partialCoord i g) := by
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x ↦ fderiv ℝ g x (Pi.single i 1)) :=
    (contDiff_infty_iff_fderiv.mp hg).2.clm_apply contDiff_const
  have heq : partialCoord i g = fun x ↦ fderiv ℝ g x (Pi.single i 1) :=
    funext fun x ↦ partialCoord_def i g x
  rwa [heq]

/-- Second-order coordinate partial derivatives of a smooth function on `ℝⁿ` are smooth. -/
theorem contDiff_secondPartialCoord {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (i j : Fin n) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (secondPartialCoord i j g) := by
  have heq : secondPartialCoord i j g = partialCoord i (partialCoord j g) :=
    funext fun x ↦ secondPartialCoord_def i j g x
  rw [heq]
  exact contDiff_partialCoord (contDiff_partialCoord hg j) i

/-- Coordinate partial derivative of the zero function is zero. -/
theorem partialCoord_zero {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    partialCoord i (fun _ : Fin n → ℝ ↦ (0 : ℝ)) x = 0 := by
  have h0 : (fun _ : Fin n → ℝ ↦ (0 : ℝ)) = Function.const (Fin n → ℝ) (0 : ℝ) := rfl
  rw [partialCoord_def, h0, fderiv_const]
  simp

/-- Linearity of `partialCoord` under addition of smooth functions. -/
theorem partialCoord_add {n : ℕ} {g₁ g₂ : (Fin n → ℝ) → ℝ}
    (hg₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g₁)
    (hg₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g₂) (i : Fin n) (x : Fin n → ℝ) :
    partialCoord i (fun y ↦ g₁ y + g₂ y) x = partialCoord i g₁ x + partialCoord i g₂ x := by
  rw [partialCoord_def, partialCoord_def, partialCoord_def]
  change (fderiv ℝ (g₁ + g₂) x) (Pi.single i 1) =
    (fderiv ℝ g₁ x) (Pi.single i 1) + (fderiv ℝ g₂ x) (Pi.single i 1)
  rw [fderiv_add ((differentiable_of_contDiff_infty hg₁) x)
    ((differentiable_of_contDiff_infty hg₂) x)]
  rfl

/-- Linearity of `partialCoord` under scalar multiplication. -/
theorem partialCoord_smul {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (c : ℝ) (i : Fin n) (x : Fin n → ℝ) :
    partialCoord i (fun y ↦ c * g y) x = c * partialCoord i g x := by
  rw [partialCoord_def, partialCoord_def,
    fderiv_const_mul ((differentiable_of_contDiff_infty hg) x) c]
  rfl

/-- Linearity of `partialCoord` under subtraction of smooth functions. -/
theorem partialCoord_sub {n : ℕ} {g₁ g₂ : (Fin n → ℝ) → ℝ}
    (hg₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g₁)
    (hg₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g₂) (i : Fin n) (x : Fin n → ℝ) :
    partialCoord i (fun y ↦ g₁ y - g₂ y) x = partialCoord i g₁ x - partialCoord i g₂ x := by
  rw [partialCoord_def, partialCoord_def, partialCoord_def]
  change (fderiv ℝ (g₁ - g₂) x) (Pi.single i 1) =
    (fderiv ℝ g₁ x) (Pi.single i 1) - (fderiv ℝ g₂ x) (Pi.single i 1)
  rw [fderiv_sub ((differentiable_of_contDiff_infty hg₁) x)
    ((differentiable_of_contDiff_infty hg₂) x)]
  rfl

private lemma contDiff_finset_sum_apply {n : ℕ} {ι : Type*} (S : Finset ι)
    {g : ι → (Fin n → ℝ) → ℝ} (hg : ∀ s ∈ S, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g s))
    (T : ((Fin n → ℝ) → ℝ) → ℝ)
    (hzero : T (fun _ : Fin n → ℝ ↦ (0 : ℝ)) = 0)
    (hadd : ∀ f₁ f₂ : (Fin n → ℝ) → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₁ → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₂ →
      T (fun y ↦ f₁ y + f₂ y) = T f₁ + T f₂) :
    T (fun y ↦ ∑ s ∈ S, g s y) = ∑ s ∈ S, T (g s) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [hzero]
  | @insert a S ha ih =>
    have hga : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g a) := hg a (Finset.mem_insert_self a S)
    have hgS : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y ↦ ∑ s ∈ S, g s y) :=
      ContDiff.sum fun s hs ↦ hg s (Finset.mem_insert_of_mem hs)
    have hfun : (fun y ↦ ∑ s ∈ insert a S, g s y) = fun y ↦ g a y + ∑ s ∈ S, g s y :=
      funext fun y ↦ Finset.sum_insert ha
    rw [hfun, hadd (g a) (fun y ↦ ∑ s ∈ S, g s y) hga hgS, Finset.sum_insert ha,
      ih fun s hs ↦ hg s (Finset.mem_insert_of_mem hs)]

/-- Linearity of `partialCoord` over finite sums of smooth functions. -/
theorem partialCoord_finset_sum {n : ℕ} {ι : Type*} (S : Finset ι)
    {g : ι → (Fin n → ℝ) → ℝ} (hg : ∀ s ∈ S, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g s))
    (i : Fin n) (x : Fin n → ℝ) :
    partialCoord i (fun y ↦ ∑ s ∈ S, g s y) x = ∑ s ∈ S, partialCoord i (g s) x :=
  contDiff_finset_sum_apply S hg (fun f ↦ partialCoord i f x) (partialCoord_zero i x)
    (fun _ _ hf₁ hf₂ ↦ partialCoord_add hf₁ hf₂ i x)

/-- Linearity of `secondPartialCoord` under addition of smooth functions. -/
theorem secondPartialCoord_add {n : ℕ} {g₁ g₂ : (Fin n → ℝ) → ℝ}
    (hg₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g₁)
    (hg₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g₂) (i j : Fin n) (x : Fin n → ℝ) :
    secondPartialCoord i j (fun y ↦ g₁ y + g₂ y) x =
      secondPartialCoord i j g₁ x + secondPartialCoord i j g₂ x := by
  rw [secondPartialCoord_def, secondPartialCoord_def, secondPartialCoord_def]
  have hfun : partialCoord j (fun y ↦ g₁ y + g₂ y) =
      fun y ↦ partialCoord j g₁ y + partialCoord j g₂ y :=
    funext fun y ↦ partialCoord_add hg₁ hg₂ j y
  rw [hfun, partialCoord_add (contDiff_partialCoord hg₁ j) (contDiff_partialCoord hg₂ j) i x]

/-- Linearity of `secondPartialCoord` under scalar multiplication. -/
theorem secondPartialCoord_smul {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (c : ℝ) (i j : Fin n) (x : Fin n → ℝ) :
    secondPartialCoord i j (fun y ↦ c * g y) x = c * secondPartialCoord i j g x := by
  rw [secondPartialCoord_def, secondPartialCoord_def]
  have hfun : partialCoord j (fun y ↦ c * g y) = fun y ↦ c * partialCoord j g y :=
    funext fun y ↦ partialCoord_smul hg c j y
  rw [hfun, partialCoord_smul (contDiff_partialCoord hg j) c i x]

/-- Linearity of `secondPartialCoord` under subtraction of smooth functions. -/
theorem secondPartialCoord_sub {n : ℕ} {g₁ g₂ : (Fin n → ℝ) → ℝ}
    (hg₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g₁)
    (hg₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g₂) (i j : Fin n) (x : Fin n → ℝ) :
    secondPartialCoord i j (fun y ↦ g₁ y - g₂ y) x =
      secondPartialCoord i j g₁ x - secondPartialCoord i j g₂ x := by
  rw [secondPartialCoord_def, secondPartialCoord_def, secondPartialCoord_def]
  have hfun : partialCoord j (fun y ↦ g₁ y - g₂ y) =
      fun y ↦ partialCoord j g₁ y - partialCoord j g₂ y :=
    funext fun y ↦ partialCoord_sub hg₁ hg₂ j y
  rw [hfun, partialCoord_sub (contDiff_partialCoord hg₁ j) (contDiff_partialCoord hg₂ j) i x]

/-- Linearity of `secondPartialCoord` over finite sums of smooth functions. -/
theorem secondPartialCoord_finset_sum {n : ℕ} {ι : Type*} (S : Finset ι)
    {g : ι → (Fin n → ℝ) → ℝ} (hg : ∀ s ∈ S, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g s))
    (i j : Fin n) (x : Fin n → ℝ) :
    secondPartialCoord i j (fun y ↦ ∑ s ∈ S, g s y) x =
      ∑ s ∈ S, secondPartialCoord i j (g s) x := by
  rw [secondPartialCoord_def]
  have hfun : partialCoord j (fun y ↦ ∑ s ∈ S, g s y) = fun y ↦ ∑ s ∈ S, partialCoord j (g s) y :=
    funext fun y ↦ partialCoord_finset_sum S hg j y
  rw [hfun, partialCoord_finset_sum S (fun s hs ↦ contDiff_partialCoord (hg s hs) j) i x]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [secondPartialCoord_def]

private lemma secondPartialCoord_eq_fderiv_fderiv {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (i j : Fin n) (x : Fin n → ℝ) :
    secondPartialCoord i j g x =
      fderiv ℝ (fderiv ℝ g) x (Pi.single i 1) (Pi.single j 1) := by
  let L : ((Fin n → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)
  have hfun : partialCoord j g = L ∘ fderiv ℝ g :=
    funext fun y ↦ partialCoord_def j g y
  have hf' : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (differentiable_of_contDiff_infty (contDiff_infty_iff_fderiv.mp hg).2) x
  rw [secondPartialCoord_def, partialCoord_def, hfun,
    fderiv_comp x L.differentiableAt hf', L.fderiv]
  rfl

/-- Schwarz symmetry: second-order coordinate partial derivatives of a smooth function commute. -/
theorem partialCoord_comm {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (i j : Fin n) (x : Fin n → ℝ) :
    secondPartialCoord i j g x = secondPartialCoord j i g x := by
  rw [secondPartialCoord_eq_fderiv_fderiv hg i j x, secondPartialCoord_eq_fderiv_fderiv hg j i x]
  have hsymm : IsSymmSndFDerivAt ℝ g x := hg.contDiffAt.isSymmSndFDerivAt (by simp)
  exact hsymm.eq (Pi.single i 1) (Pi.single j 1)

/-- Partial derivative of the `k`-th coordinate projection `z ↦ z k`. -/
theorem partialCoord_coordProj {n : ℕ} (i k : Fin n) (x : Fin n → ℝ) :
    partialCoord i (fun z : Fin n → ℝ ↦ z k) x = if i = k then 1 else 0 := by
  let p : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k
  have hp : (fun z : Fin n → ℝ ↦ z k) = p := rfl
  rw [partialCoord_def, hp, p.fderiv]
  simp [p, Pi.single_apply, eq_comm]

/-- Smoothness of `z ↦ F (z ⟨0, hn⟩)` for smooth univariate `F : ℝ → ℝ`. -/
theorem contDiff_univariate_coord0 {n : ℕ} (hn : 0 < n) {F : ℝ → ℝ}
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : Fin n → ℝ ↦ F (z ⟨0, hn⟩)) :=
  hF.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).contDiff

/-- Partial derivative of a univariate function `z ↦ F (z ⟨0, hn⟩)` with respect to `x_i`. -/
theorem partialCoord_univariate {n : ℕ} (hn : 0 < n) {F : ℝ → ℝ}
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (i : Fin n) (x : Fin n → ℝ) :
    partialCoord i (fun z : Fin n → ℝ ↦ F (z ⟨0, hn⟩)) x =
      if i = ⟨0, hn⟩ then deriv F (x ⟨0, hn⟩) else 0 := by
  let p : (Fin n → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨0, hn⟩
  have hF_diff : HasDerivAt F (deriv F (x ⟨0, hn⟩)) (p x) :=
    ((differentiable_of_contDiff_infty hF) (p x)).hasDerivAt
  have hcomp : HasFDerivAt (fun z : Fin n → ℝ ↦ F (z ⟨0, hn⟩))
      ((deriv F (x ⟨0, hn⟩)) • p) x :=
    hF_diff.comp_hasFDerivAt x p.hasFDerivAt
  rw [partialCoord_def, hcomp.fderiv]
  simp [p, Pi.single_apply, eq_comm]

/-! ### Smoothness and Linearity of `totalDerivOp` and `iterTotalDeriv` -/

/-- The total derivative operator `D` preserves smoothness. -/
theorem contDiff_totalDerivOp {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (totalDerivOp n g) := by
  have heq : totalDerivOp n g = fun x ↦
      ∑ l : Fin (n - 1), x ⟨l.val + 1, by omega⟩ * partialCoord ⟨l.val, by omega⟩ g x :=
    funext fun x ↦ totalDerivOp_def n g x
  rw [heq]
  refine ContDiff.sum fun l _ ↦ ?_
  have hcoord : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Fin n → ℝ ↦ x ⟨l.val + 1, by omega⟩) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨l.val + 1, by omega⟩).contDiff
  exact hcoord.mul (contDiff_partialCoord hg ⟨l.val, by omega⟩)

/-- Iterated total derivative `D^m g` preserves smoothness for all `m : ℕ`. -/
theorem contDiff_iterTotalDeriv {n : ℕ} (m : ℕ) {g : (Fin n → ℝ) → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (iterTotalDeriv n m g) := by
  induction m with
  | zero =>
    rw [iterTotalDeriv_zero]
    exact hg
  | succ m ih =>
    rw [iterTotalDeriv_succ]
    exact contDiff_totalDerivOp ih

/-- `totalDerivOp` applied to the zero function is zero. -/
theorem totalDerivOp_zero_fn (n : ℕ) (x : Fin n → ℝ) :
    totalDerivOp n (fun _ : Fin n → ℝ ↦ (0 : ℝ)) x = 0 := by
  rw [totalDerivOp_def]
  simp [partialCoord_zero]

/-- Linearity of `totalDerivOp` under addition of smooth functions. -/
theorem totalDerivOp_add {n : ℕ} {g₁ g₂ : (Fin n → ℝ) → ℝ}
    (hg₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g₁)
    (hg₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g₂) (x : Fin n → ℝ) :
    totalDerivOp n (fun y ↦ g₁ y + g₂ y) x = totalDerivOp n g₁ x + totalDerivOp n g₂ x := by
  rw [totalDerivOp_def, totalDerivOp_def, totalDerivOp_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [partialCoord_add hg₁ hg₂ ⟨l.val, by omega⟩ x]
  ring

/-- Linearity of `totalDerivOp` under scalar multiplication. -/
theorem totalDerivOp_smul {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (c : ℝ) (x : Fin n → ℝ) :
    totalDerivOp n (fun y ↦ c * g y) x = c * totalDerivOp n g x := by
  rw [totalDerivOp_def, totalDerivOp_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [partialCoord_smul hg c ⟨l.val, by omega⟩ x]
  ring

/-- Linearity of `totalDerivOp` under subtraction of smooth functions. -/
theorem totalDerivOp_sub {n : ℕ} {g₁ g₂ : (Fin n → ℝ) → ℝ}
    (hg₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g₁)
    (hg₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g₂) (x : Fin n → ℝ) :
    totalDerivOp n (fun y ↦ g₁ y - g₂ y) x = totalDerivOp n g₁ x - totalDerivOp n g₂ x := by
  rw [totalDerivOp_def, totalDerivOp_def, totalDerivOp_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [partialCoord_sub hg₁ hg₂ ⟨l.val, by omega⟩ x]
  ring

/-- Linearity of `totalDerivOp` over finite sums of smooth functions. -/
theorem totalDerivOp_finset_sum {n : ℕ} {ι : Type*} (S : Finset ι)
    {g : ι → (Fin n → ℝ) → ℝ} (hg : ∀ s ∈ S, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g s))
    (x : Fin n → ℝ) :
    totalDerivOp n (fun y ↦ ∑ s ∈ S, g s y) x = ∑ s ∈ S, totalDerivOp n (g s) x :=
  contDiff_finset_sum_apply S hg (fun f ↦ totalDerivOp n f x) (totalDerivOp_zero_fn n x)
    (fun _ _ hf₁ hf₂ ↦ totalDerivOp_add hf₁ hf₂ x)

/-- `iterTotalDeriv` applied to the zero function is zero. -/
theorem iterTotalDeriv_zero_fn (n m : ℕ) (x : Fin n → ℝ) :
    iterTotalDeriv n m (fun _ : Fin n → ℝ ↦ (0 : ℝ)) x = 0 := by
  induction m generalizing x with
  | zero =>
    rw [iterTotalDeriv_zero]
  | succ m ih =>
    rw [iterTotalDeriv_succ]
    have hfun : iterTotalDeriv n m (fun _ : Fin n → ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 :=
      funext fun y ↦ ih y
    rw [hfun, totalDerivOp_zero_fn]

/-- Linearity of `iterTotalDeriv` under addition of smooth functions. -/
theorem iterTotalDeriv_add {n : ℕ} (m : ℕ) {g₁ g₂ : (Fin n → ℝ) → ℝ}
    (hg₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g₁)
    (hg₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g₂) (x : Fin n → ℝ) :
    iterTotalDeriv n m (fun y ↦ g₁ y + g₂ y) x =
      iterTotalDeriv n m g₁ x + iterTotalDeriv n m g₂ x := by
  induction m generalizing x with
  | zero =>
    rw [iterTotalDeriv_zero, iterTotalDeriv_zero, iterTotalDeriv_zero]
  | succ m ih =>
    rw [iterTotalDeriv_succ, iterTotalDeriv_succ, iterTotalDeriv_succ]
    have hfun : iterTotalDeriv n m (fun y ↦ g₁ y + g₂ y) =
        fun y ↦ iterTotalDeriv n m g₁ y + iterTotalDeriv n m g₂ y :=
      funext fun y ↦ ih y
    rw [hfun, totalDerivOp_add (contDiff_iterTotalDeriv m hg₁) (contDiff_iterTotalDeriv m hg₂) x]

/-- Linearity of `iterTotalDeriv` under scalar multiplication. -/
theorem iterTotalDeriv_smul {n : ℕ} (m : ℕ) {g : (Fin n → ℝ) → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (c : ℝ) (x : Fin n → ℝ) :
    iterTotalDeriv n m (fun y ↦ c * g y) x = c * iterTotalDeriv n m g x := by
  induction m generalizing x with
  | zero =>
    rw [iterTotalDeriv_zero, iterTotalDeriv_zero]
  | succ m ih =>
    rw [iterTotalDeriv_succ, iterTotalDeriv_succ]
    have hfun : iterTotalDeriv n m (fun y ↦ c * g y) = fun y ↦ c * iterTotalDeriv n m g y :=
      funext fun y ↦ ih y
    rw [hfun, totalDerivOp_smul (contDiff_iterTotalDeriv m hg) c x]

/-- Linearity of `iterTotalDeriv` under subtraction of smooth functions. -/
theorem iterTotalDeriv_sub {n : ℕ} (m : ℕ) {g₁ g₂ : (Fin n → ℝ) → ℝ}
    (hg₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g₁)
    (hg₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g₂) (x : Fin n → ℝ) :
    iterTotalDeriv n m (fun y ↦ g₁ y - g₂ y) x =
      iterTotalDeriv n m g₁ x - iterTotalDeriv n m g₂ x := by
  induction m generalizing x with
  | zero =>
    rw [iterTotalDeriv_zero, iterTotalDeriv_zero, iterTotalDeriv_zero]
  | succ m ih =>
    rw [iterTotalDeriv_succ, iterTotalDeriv_succ, iterTotalDeriv_succ]
    have hfun : iterTotalDeriv n m (fun y ↦ g₁ y - g₂ y) =
        fun y ↦ iterTotalDeriv n m g₁ y - iterTotalDeriv n m g₂ y :=
      funext fun y ↦ ih y
    rw [hfun, totalDerivOp_sub (contDiff_iterTotalDeriv m hg₁) (contDiff_iterTotalDeriv m hg₂) x]

/-- Linearity of `iterTotalDeriv` over finite sums of smooth functions. -/
theorem iterTotalDeriv_finset_sum {n : ℕ} (m : ℕ) {ι : Type*} (S : Finset ι)
    {g : ι → (Fin n → ℝ) → ℝ} (hg : ∀ s ∈ S, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g s))
    (x : Fin n → ℝ) :
    iterTotalDeriv n m (fun y ↦ ∑ s ∈ S, g s y) x = ∑ s ∈ S, iterTotalDeriv n m (g s) x :=
  contDiff_finset_sum_apply S hg (fun f ↦ iterTotalDeriv n m f x) (iterTotalDeriv_zero_fn n m x)
    (fun _ _ hf₁ hf₂ ↦ iterTotalDeriv_add m hf₁ hf₂ x)

/-! ### Prefix-Variable Dependence and Vanishing on `Σ` -/

private lemma hasDerivAt_line_single {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (i : Fin n) (x : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ ↦ g (x + t • Pi.single i 1)) (partialCoord i g x) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • Pi.single i 1) (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add x
  have hg0 : HasFDerivAt g (fderiv ℝ g (x + (0 : ℝ) • Pi.single i 1))
      (x + (0 : ℝ) • Pi.single i 1) :=
    ((differentiable_of_contDiff_infty hg) _).hasFDerivAt
  have hpt : (fderiv ℝ g (x + (0 : ℝ) • Pi.single i 1)) (Pi.single i 1) = partialCoord i g x := by
    simp [partialCoord_def]
  rw [← hpt]
  exact hg0.comp_hasDerivAt 0 hline

private lemma partialCoord_eq_zero_of_prefix {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (r : ℕ)
    (hpref : ∀ x y : Fin n → ℝ, (∀ j : Fin n, j.val ≤ r → x j = y j) → g x = g y)
    {i : Fin n} (hi : r < i.val) (x : Fin n → ℝ) :
    partialCoord i g x = 0 := by
  have hconst : (fun t : ℝ ↦ g (x + t • Pi.single i 1)) = fun _ : ℝ ↦ g x := by
    funext t
    refine hpref (x + t • Pi.single i 1) x fun j hj ↦ ?_
    have hne : j ≠ i := fun h ↦ by subst h; omega
    simp [Pi.single_eq_of_ne hne]
  have hd1 := hasDerivAt_line_single hg i x
  have hd2 : HasDerivAt (fun t : ℝ ↦ g (x + t • Pi.single i 1)) 0 0 := by
    rw [hconst]
    exact hasDerivAt_const 0 (g x)
  exact hd1.unique hd2

private lemma partialCoord_congr_of_prefix {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (r : ℕ)
    (hpref : ∀ x y : Fin n → ℝ, (∀ j : Fin n, j.val ≤ r → x j = y j) → g x = g y)
    (i : Fin n) {x y : Fin n → ℝ} (hxy : ∀ j : Fin n, j.val ≤ r → x j = y j) :
    partialCoord i g x = partialCoord i g y := by
  have hline_eq : (fun t : ℝ ↦ g (x + t • Pi.single i 1)) =
      fun t : ℝ ↦ g (y + t • Pi.single i 1) := by
    funext t
    refine hpref _ _ fun j hj ↦ ?_
    simp [hxy j hj]
  have hd1 := hasDerivAt_line_single hg i x
  have hd2 := hasDerivAt_line_single hg i y
  rw [hline_eq] at hd1
  exact hd1.unique hd2

/-- **Lemma 2**: for smooth `F : ℝ → ℝ` and `0 < n`, `D^r F(x₁)` depends at most
on the prefix coordinates `x₀, ..., x_r`. -/
theorem iterTotalDeriv_depends_on_prefix {n : ℕ} (hn : 0 < n) {F : ℝ → ℝ}
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (r : ℕ) (x y : Fin n → ℝ)
    (hxy : ∀ j : Fin n, j.val ≤ r → x j = y j) :
    iterTotalDeriv n r (fun z ↦ F (z ⟨0, hn⟩)) x =
      iterTotalDeriv n r (fun z ↦ F (z ⟨0, hn⟩)) y := by
  induction r generalizing x y with
  | zero =>
    rw [iterTotalDeriv_zero]
    exact congrArg F (hxy ⟨0, hn⟩ (Nat.le_refl 0))
  | succ r ih =>
    rw [iterTotalDeriv_succ, totalDerivOp_def, totalDerivOp_def]
    let g := iterTotalDeriv n r (fun z ↦ F (z ⟨0, hn⟩))
    have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g :=
      contDiff_iterTotalDeriv r (contDiff_univariate_coord0 hn hF)
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hlr : l.val ≤ r
    · have hx1 : x ⟨l.val + 1, by omega⟩ = y ⟨l.val + 1, by omega⟩ :=
        hxy ⟨l.val + 1, by omega⟩ (Nat.succ_le_succ hlr)
      have hx2 : partialCoord ⟨l.val, by omega⟩ g x = partialCoord ⟨l.val, by omega⟩ g y :=
        partialCoord_congr_of_prefix hg r ih ⟨l.val, by omega⟩ fun j hj ↦
          hxy j (Nat.le_succ_of_le hj)
      rw [hx1, hx2]
    · have hgt : r < l.val := Nat.lt_of_not_ge hlr
      have hz1 : partialCoord ⟨l.val, by omega⟩ g x = 0 :=
        partialCoord_eq_zero_of_prefix hg r ih hgt x
      have hz2 : partialCoord ⟨l.val, by omega⟩ g y = 0 :=
        partialCoord_eq_zero_of_prefix hg r ih hgt y
      rw [hz1, hz2, mul_zero, mul_zero]

/-- If all partial derivatives of a smooth function `g` with respect to coordinates `i > r` vanish
everywhere, then `g` depends only on coordinates `j ≤ r`. -/
theorem eq_of_partialCoord_gt_eq_zero {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (r : ℕ)
    (hzero : ∀ (i : Fin n) (z : Fin n → ℝ), r < i.val → partialCoord i g z = 0)
    {x y : Fin n → ℝ} (hxy : ∀ j : Fin n, j.val ≤ r → x j = y j) :
    g x = g y := by
  let φ : ℝ → ℝ := fun t ↦ g (x + t • (y - x))
  have hφ : ∀ t : ℝ, HasDerivAt φ 0 t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hg_at : HasFDerivAt g (fderiv ℝ g (x + t • (y - x))) (x + t • (y - x)) :=
      ((differentiable_of_contDiff_infty hg) _).hasFDerivAt
    have hd := hg_at.comp_hasDerivAt t hline
    have hsum : y - x = ∑ i : Fin n, (y i - x i) • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hval : fderiv ℝ g (x + t • (y - x)) (y - x) = 0 := by
      rw [hsum, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, ← partialCoord_def]
      by_cases hir : i.val ≤ r
      · simp [hxy i hir]
      · rw [hzero i _ (Nat.lt_of_not_ge hir), mul_zero]
    rwa [hval] at hd
  have hdiff : Differentiable ℝ φ := fun t ↦ (hφ t).differentiableAt
  have hderiv0 : ∀ t : ℝ, deriv φ t = 0 := fun t ↦ (hφ t).deriv
  have heq := is_const_of_deriv_eq_zero hdiff hderiv0 0 1
  simpa [φ] using heq

/-- On the section `Σ = {x | x₂ = ⋯ = xₙ = 0}`, the total derivative operator `D g` vanishes
identically. -/
theorem totalDerivOp_piSingle_zero {n : ℕ} (hn : 0 < n) (g : (Fin n → ℝ) → ℝ) (x₁ : ℝ) :
    totalDerivOp n g (Pi.single ⟨0, hn⟩ x₁) = 0 := by
  rw [totalDerivOp_def]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  have hne : (⟨l.val + 1, by omega⟩ : Fin n) ≠ ⟨0, hn⟩ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  rw [Pi.single_eq_of_ne hne, zero_mul]

/-- For every `m ≥ 1`, `D^m g` vanishes on the section `Σ = {x | x₂ = ⋯ = xₙ = 0}`. -/
theorem iterTotalDeriv_piSingle_zero {n : ℕ} (hn : 0 < n) (g : (Fin n → ℝ) → ℝ)
    {m : ℕ} (hm : 1 ≤ m) (x₁ : ℝ) :
    iterTotalDeriv n m g (Pi.single ⟨0, hn⟩ x₁) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [iterTotalDeriv_succ]
  exact totalDerivOp_piSingle_zero hn _ x₁

/-- For every `m ≥ 1` and univariate `F : ℝ → ℝ`, `D^m F(x₁)` vanishes on the section
`Σ = {x | x₂ = ⋯ = xₙ = 0}`. -/
theorem iterTotalDeriv_univariate_piSingle_zero {n : ℕ} (hn : 0 < n) (F : ℝ → ℝ)
    {m : ℕ} (hm : 1 ≤ m) (x₁ : ℝ) :
    iterTotalDeriv n m (fun z ↦ F (z ⟨0, hn⟩)) (Pi.single ⟨0, hn⟩ x₁) = 0 :=
  iterTotalDeriv_piSingle_zero hn _ hm x₁

/-! ### Commutation `[∂_i, D]`, Leibniz Expansion, and Lemma 3 -/

private lemma partialCoord_coordMul {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (k i : Fin n) (x : Fin n → ℝ) :
    partialCoord i (fun z : Fin n → ℝ ↦ z k * g z) x =
      (if i = k then 1 else 0) * g x + x k * partialCoord i g x := by
  let p : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k
  have h1 : HasFDerivAt (fun z : Fin n → ℝ ↦ z k) p x := p.hasFDerivAt
  have h2 : HasFDerivAt g (fderiv ℝ g x) x := ((differentiable_of_contDiff_infty hg) x).hasFDerivAt
  have hmul := h1.mul h2
  rw [partialCoord_def]
  change (fderiv ℝ ((fun z : Fin n → ℝ ↦ z k) * g) x) (Pi.single i 1) =
    (if i = k then 1 else 0) * g x + x k * partialCoord i g x
  rw [hmul.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ← partialCoord_def]
  have hp_single : p (Pi.single i 1) = if i = k then 1 else 0 := by
    simp [p, Pi.single_apply, eq_comm]
  rw [hp_single, mul_comm (g x), add_comm]

/-- Commutation relation `[∂_0, D] = 0` at the first coordinate `i = 0`. -/
theorem partialCoord_zero_totalDerivOp {n : ℕ} (hn : 0 < n) {g : (Fin n → ℝ) → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (x : Fin n → ℝ) :
    partialCoord ⟨0, hn⟩ (totalDerivOp n g) x =
      totalDerivOp n (partialCoord ⟨0, hn⟩ g) x := by
  have hfun : totalDerivOp n g = fun z ↦
      ∑ l : Fin (n - 1), z ⟨l.val + 1, by omega⟩ * partialCoord ⟨l.val, by omega⟩ g z :=
    funext fun z ↦ totalDerivOp_def n g z
  rw [hfun, partialCoord_finset_sum _ (fun l _ ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨l.val + 1, by omega⟩).contDiff.mul
      (contDiff_partialCoord hg ⟨l.val, by omega⟩)), totalDerivOp_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [partialCoord_coordMul (contDiff_partialCoord hg ⟨l.val, by omega⟩)
    ⟨l.val + 1, by omega⟩ ⟨0, hn⟩ x]
  have hne : (⟨0, hn⟩ : Fin n) ≠ ⟨l.val + 1, by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  simp only [hne, ↓reduceIte, zero_mul, zero_add]
  have hcomm : partialCoord ⟨0, hn⟩ (partialCoord ⟨l.val, by omega⟩ g) x =
      partialCoord ⟨l.val, by omega⟩ (partialCoord ⟨0, hn⟩ g) x := by
    rw [← secondPartialCoord_def, ← secondPartialCoord_def]
    exact partialCoord_comm hg ⟨0, hn⟩ ⟨l.val, by omega⟩ x
  rw [hcomm]

/-- Commutation relation `[∂_i, D] = ∂_{i-1}` for `0 < i.val`. -/
theorem partialCoord_pos_totalDerivOp {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (i : Fin n) (hi : 0 < i.val) (x : Fin n → ℝ) :
    partialCoord i (totalDerivOp n g) x =
      totalDerivOp n (partialCoord i g) x + partialCoord ⟨i.val - 1, by omega⟩ g x := by
  have hfun : totalDerivOp n g = fun z ↦
      ∑ l : Fin (n - 1), z ⟨l.val + 1, by omega⟩ * partialCoord ⟨l.val, by omega⟩ g z :=
    funext fun z ↦ totalDerivOp_def n g z
  rw [hfun, partialCoord_finset_sum _ (fun l _ ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨l.val + 1, by omega⟩).contDiff.mul
      (contDiff_partialCoord hg ⟨l.val, by omega⟩)), totalDerivOp_def]
  have hterm : ∀ l : Fin (n - 1),
      partialCoord i (fun z ↦ z ⟨l.val + 1, by omega⟩ * partialCoord ⟨l.val, by omega⟩ g z) x =
        x ⟨l.val + 1, by omega⟩ * partialCoord ⟨l.val, by omega⟩ (partialCoord i g) x +
          (if i = ⟨l.val + 1, by omega⟩ then partialCoord ⟨l.val, by omega⟩ g x else 0) := by
    intro l
    rw [partialCoord_coordMul (contDiff_partialCoord hg ⟨l.val, by omega⟩)
      ⟨l.val + 1, by omega⟩ i x]
    have hcomm : partialCoord i (partialCoord ⟨l.val, by omega⟩ g) x =
        partialCoord ⟨l.val, by omega⟩ (partialCoord i g) x := by
      rw [← secondPartialCoord_def, ← secondPartialCoord_def]
      exact partialCoord_comm hg i ⟨l.val, by omega⟩ x
    rw [hcomm, add_comm]
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  let l₀ : Fin (n - 1) := ⟨i.val - 1, by omega⟩
  rw [Finset.sum_eq_single l₀]
  · have heq : i = ⟨l₀.val + 1, by omega⟩ := by
      ext
      simp [l₀]
      omega
    simp [heq]
  · intro l _ hne
    have hne' : i ≠ ⟨l.val + 1, by omega⟩ := by
      intro heq
      apply hne
      ext
      have := congrArg Fin.val heq
      simp [l₀] at this ⊢
      omega
    simp [hne']
  · intro hmem
    exact absurd (Finset.mem_univ l₀) hmem

/-- Unified commutation relation `[∂_i, D]` for `0 ≤ i < n`. -/
theorem partialCoord_totalDerivOp {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (i : Fin n) (x : Fin n → ℝ) :
    partialCoord i (totalDerivOp n g) x =
      if i.val = 0 then
        totalDerivOp n (partialCoord i g) x
      else
        totalDerivOp n (partialCoord i g) x + partialCoord ⟨i.val - 1, by omega⟩ g x := by
  split_ifs with hi
  · have hi_eq : i = ⟨0, i.pos⟩ := Fin.ext hi
    rw [hi_eq]
    exact partialCoord_zero_totalDerivOp i.pos hg x
  · exact partialCoord_pos_totalDerivOp hg i (Nat.pos_of_ne_zero hi) x

/-- Binomial Leibniz expansion for `∂_i D^m g`. -/
theorem partialCoord_iterTotalDeriv_leibniz {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (m : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    partialCoord i (iterTotalDeriv n m g) x =
      ∑ k ∈ Finset.range (m + 1),
        if hk : k ≤ i.val then
          (Nat.choose m k : ℝ) *
            iterTotalDeriv n (m - k) (partialCoord ⟨i.val - k, by omega⟩ g) x
        else 0 := by
  let term : ℕ → Fin n → ℕ → (Fin n → ℝ) → ℝ := fun m i k y ↦
    if hk : k ≤ i.val then
      (Nat.choose m k : ℝ) *
        iterTotalDeriv n (m - k) (partialCoord ⟨i.val - k, by omega⟩ g) y
    else 0
  have hterm_smooth : ∀ m i k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (term m i k) := by
    intro m i k
    dsimp [term]
    split_ifs with hk
    · exact contDiff_const.mul (contDiff_iterTotalDeriv (m - k) (contDiff_partialCoord hg _))
    · exact contDiff_const
  have hterm_D : ∀ m i k y, k ∈ Finset.range (m + 1) →
      totalDerivOp n (term m i k) y =
        if hk : k ≤ i.val then
          (Nat.choose m k : ℝ) *
            iterTotalDeriv n (m + 1 - k) (partialCoord ⟨i.val - k, by omega⟩ g) y
        else 0 := by
    intro m i k y hk_mem
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
    dsimp [term]
    split_ifs with hk
    · rw [totalDerivOp_smul (contDiff_iterTotalDeriv (m - k) (contDiff_partialCoord hg _)),
        ← iterTotalDeriv_succ]
      have hsub : m - k + 1 = m + 1 - k := by omega
      rw [hsub]
    · exact totalDerivOp_zero_fn n y
  change partialCoord i (iterTotalDeriv n m g) x = ∑ k ∈ Finset.range (m + 1), term m i k x
  induction m generalizing i x with
  | zero =>
    rw [iterTotalDeriv_zero, Finset.sum_range_one]
    have h0 : 0 ≤ i.val := Nat.zero_le _
    simp [term, h0]
  | succ m ih =>
    let G := iterTotalDeriv n m g
    have hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G := contDiff_iterTotalDeriv m hg
    rw [iterTotalDeriv_succ]
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, i.pos⟩ := Fin.ext hi0
      rw [hi_eq, partialCoord_zero_totalDerivOp i.pos hG x]
      have hG_fun : partialCoord ⟨0, i.pos⟩ G =
          fun y ↦ ∑ k ∈ Finset.range (m + 1), term m ⟨0, i.pos⟩ k y :=
        funext fun y ↦ ih ⟨0, i.pos⟩ y
      rw [hG_fun, totalDerivOp_finset_sum _ (fun k _ ↦ hterm_smooth m ⟨0, i.pos⟩ k) x]
      change ∑ k ∈ Finset.range (m + 1), totalDerivOp n (term m ⟨0, i.pos⟩ k) x =
        ∑ k ∈ Finset.range (m + 1 + 1), term (m + 1) ⟨0, i.pos⟩ k x
      rw [Finset.sum_range_succ (fun k ↦ term (m + 1) ⟨0, i.pos⟩ k x) (m + 1)]
      have hlast : term (m + 1) ⟨0, i.pos⟩ (m + 1) x = 0 := by
        simp [term]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hterm_D m ⟨0, i.pos⟩ k x hk]
      dsimp [term]
      split_ifs with hk0
      · have hk_eq : k = 0 := Nat.eq_zero_of_le_zero hk0
        subst hk_eq
        simp
      · rfl
    · have hipos : 0 < i.val := Nat.pos_of_ne_zero hi0
      let i' : Fin n := ⟨i.val - 1, by omega⟩
      rw [partialCoord_pos_totalDerivOp hG i hipos x]
      have hG_fun1 : partialCoord i G = fun y ↦ ∑ k ∈ Finset.range (m + 1), term m i k y :=
        funext fun y ↦ ih i y
      rw [hG_fun1, totalDerivOp_finset_sum _ (fun k _ ↦ hterm_smooth m i k) x, ih i' x]
      let term_shift : ℕ → ℝ := fun k ↦
        if hk : k ≤ i.val then
          (Nat.choose m k : ℝ) *
            iterTotalDeriv n (m + 1 - k) (partialCoord ⟨i.val - k, by omega⟩ g) x
        else 0
      have hsum1 : ∑ k ∈ Finset.range (m + 1), totalDerivOp n (term m i k) x =
          ∑ k ∈ Finset.range (m + 1 + 1), term_shift k := by
        rw [Finset.sum_range_succ term_shift (m + 1)]
        have hlast : term_shift (m + 1) = 0 := by
          dsimp [term_shift]
          split_ifs
          · simp
          · rfl
        rw [hlast, add_zero]
        exact Finset.sum_congr rfl fun k hk ↦ hterm_D m i k x hk
      rw [hsum1]
      change ∑ k ∈ Finset.range (m + 1 + 1), term_shift k +
          ∑ k ∈ Finset.range (m + 1), term m i' k x =
        ∑ k ∈ Finset.range (m + 1 + 1), term (m + 1) i k x
      rw [Finset.sum_range_succ' term_shift (m + 1),
        add_comm (∑ k ∈ Finset.range (m + 1), term_shift (k + 1)),
        Finset.sum_range_succ' (fun k ↦ term (m + 1) i k x) (m + 1),
        add_comm (∑ k ∈ Finset.range (m + 1), term (m + 1) i (k + 1) x)]
      have hzero : term_shift 0 = term (m + 1) i 0 x := by
        simp [term_shift, term]
      rw [hzero, add_assoc]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [term_shift, term, i']
      by_cases hk1 : k + 1 ≤ i.val
      · have hk' : k ≤ i.val - 1 := by omega
        simp only [hk1, hk', ↓reduceDIte]
        have hidx : (⟨i.val - 1 - k, by omega⟩ : Fin n) = ⟨i.val - (k + 1), by omega⟩ := by
          ext
          simp
          omega
        have hsub : m - k = m + 1 - (k + 1) := by omega
        rw [hidx, hsub, Nat.choose_succ_succ]
        push_cast
        ring
      · have hnot' : ¬ (k ≤ i.val - 1) := by omega
        simp only [hk1, hnot', ↓reduceDIte, add_zero]

/-- **Lemma 3**: for smooth univariate `F : ℝ → ℝ`, `0 < n`, `m : ℕ`, and
`i : Fin n`, `∂_i D^m F(x₁) = choose m i * D^{m - i} F'(x₁)` for `i ≤ m`, and `0` otherwise. -/
theorem partialCoord_iterTotalDeriv {n : ℕ} (hn : 0 < n) {F : ℝ → ℝ}
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (m : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    partialCoord i (iterTotalDeriv n m (fun z ↦ F (z ⟨0, hn⟩))) x =
      if i.val ≤ m then
        (Nat.choose m i.val : ℝ) *
          iterTotalDeriv n (m - i.val) (fun z ↦ deriv F (z ⟨0, hn⟩)) x
      else 0 := by
  rw [partialCoord_iterTotalDeriv_leibniz (contDiff_univariate_coord0 hn hF) m i x]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      (if hk : k ≤ i.val then
        (Nat.choose m k : ℝ) *
          iterTotalDeriv n (m - k)
            (partialCoord ⟨i.val - k, by omega⟩ (fun z ↦ F (z ⟨0, hn⟩))) x
      else 0) =
      if k = i.val then
        (Nat.choose m i.val : ℝ) *
          iterTotalDeriv n (m - i.val) (fun z ↦ deriv F (z ⟨0, hn⟩)) x
      else 0 := by
    intro k _
    rcases eq_or_ne k i.val with rfl | hki
    · simp only [Nat.le_refl, ↓reduceDIte, ↓reduceIte]
      have hfun : partialCoord ⟨i.val - i.val, by omega⟩ (fun z ↦ F (z ⟨0, hn⟩)) =
          fun z ↦ deriv F (z ⟨0, hn⟩) := by
        funext z
        rw [partialCoord_univariate hn hF]
        simp
      rw [hfun]
    · simp only [hki, ↓reduceIte]
      split_ifs with hk
      · have hfun : partialCoord ⟨i.val - k, by omega⟩ (fun z ↦ F (z ⟨0, hn⟩)) =
            fun _ ↦ (0 : ℝ) := by
          funext z
          rw [partialCoord_univariate hn hF]
          have hne : (⟨i.val - k, by omega⟩ : Fin n) ≠ ⟨0, hn⟩ := by
            intro h
            have := congrArg Fin.val h
            simp at this
            omega
          simp [hne]
        rw [hfun, iterTotalDeriv_zero_fn, mul_zero]
      · rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp

/-! ### Second-Order Pascal Identity (`(475)`--`(494)`) -/

private lemma secondPartialCoord_iterTotalDeriv_formula {n : ℕ} (hn : 0 < n) {B : ℝ → ℝ}
    (hB : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B) (m : ℕ) (i j : Fin n) (x : Fin n → ℝ) :
    secondPartialCoord i j (iterTotalDeriv n m (fun z ↦ B (z ⟨0, hn⟩))) x =
      if i.val + j.val ≤ m then
        (Nat.choose m (i.val + j.val) : ℝ) * (Nat.choose (i.val + j.val) i.val : ℝ) *
          iterTotalDeriv n (m - (i.val + j.val)) (fun z ↦ deriv (deriv B) (z ⟨0, hn⟩)) x
      else 0 := by
  have hB' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv B) :=
    (contDiff_infty_iff_deriv.mp hB).2
  rw [secondPartialCoord_def]
  have hinner : partialCoord j (iterTotalDeriv n m (fun z ↦ B (z ⟨0, hn⟩))) =
      fun y ↦ if hj : j.val ≤ m then
        (Nat.choose m j.val : ℝ) *
          iterTotalDeriv n (m - j.val) (fun z ↦ deriv B (z ⟨0, hn⟩)) y
      else 0 :=
    funext fun y ↦ partialCoord_iterTotalDeriv hn hB m j y
  rw [hinner]
  split_ifs with hj hij hij
  · rw [partialCoord_smul (contDiff_iterTotalDeriv (m - j.val) (contDiff_univariate_coord0 hn hB'))
      _ i x, partialCoord_iterTotalDeriv hn hB' (m - j.val) i x]
    have hi_le : i.val ≤ m - j.val := by omega
    simp only [hi_le, ↓reduceIte]
    have hsub : m - j.val - i.val = m - (i.val + j.val) := by omega
    have hchoose : Nat.choose m j.val * Nat.choose (m - j.val) i.val =
        Nat.choose m (i.val + j.val) * Nat.choose (i.val + j.val) i.val := by
      have hmul := Nat.choose_mul (n := m) (k := i.val + j.val) (s := j.val) (by omega)
      have hsymm : (i.val + j.val).choose j.val = (i.val + j.val).choose i.val := by
        have h1 := Nat.choose_symm (n := i.val + j.val) (k := j.val) (by omega)
        have hsub2 : i.val + j.val - j.val = i.val := by omega
        rw [hsub2] at h1
        exact h1.symm
      rw [hsymm] at hmul
      have hsub3 : i.val + j.val - j.val = i.val := by omega
      rw [hsub3] at hmul
      exact hmul.symm
    have hchoose_cast : (Nat.choose m j.val : ℝ) * (Nat.choose (m - j.val) i.val : ℝ) =
        (Nat.choose m (i.val + j.val) : ℝ) * (Nat.choose (i.val + j.val) i.val : ℝ) := by
      exact_mod_cast hchoose
    rw [hsub, ← mul_assoc, hchoose_cast]
  · rw [partialCoord_smul (contDiff_iterTotalDeriv (m - j.val) (contDiff_univariate_coord0 hn hB'))
      _ i x, partialCoord_iterTotalDeriv hn hB' (m - j.val) i x]
    have hnot : ¬ (i.val ≤ m - j.val) := by omega
    simp [hnot]
  · exfalso
    omega
  · exact partialCoord_zero i x

/-- Second-order Pascal identity: for smooth `B : ℝ → ℝ`, `0 < n`, and `m < n`,
`∂_i ∂_j D^m B(x₁) = choose (i + j) i * ∂_0 ∂_{i+j} D^m B(x₁)` when `i + j < n`, and `0` when
`i + j ≥ n`. -/
theorem secondPartialCoord_iterTotalDeriv_univariate {n : ℕ} (hn : 0 < n) {B : ℝ → ℝ}
    (hB : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B) {m : ℕ} (hm : m < n)
    (i j : Fin n) (x : Fin n → ℝ) :
    if h : i.val + j.val < n then
      secondPartialCoord i j (iterTotalDeriv n m (fun z ↦ B (z ⟨0, hn⟩))) x =
        (Nat.choose (i.val + j.val) i.val : ℝ) *
          secondPartialCoord ⟨0, hn⟩ ⟨i.val + j.val, h⟩
            (iterTotalDeriv n m (fun z ↦ B (z ⟨0, hn⟩))) x
    else
      secondPartialCoord i j (iterTotalDeriv n m (fun z ↦ B (z ⟨0, hn⟩))) x = 0 := by
  split_ifs with h
  · rw [secondPartialCoord_iterTotalDeriv_formula hn hB m i j x,
      secondPartialCoord_iterTotalDeriv_formula hn hB m ⟨0, hn⟩ ⟨i.val + j.val, h⟩ x]
    simp only [zero_add, Nat.choose_zero_right, Nat.cast_one, mul_one]
    split_ifs <;> ring
  · rw [secondPartialCoord_iterTotalDeriv_formula hn hB m i j x]
    have hnot : ¬ (i.val + j.val ≤ m) := by omega
    simp [hnot]

/-- Every monomial `D^m B(x₁)` with `m < n` and smooth `B` satisfies the Pascal--Hessian condition
on any region `Ω ⊆ ℝⁿ`. -/
theorem iterTotalDeriv_univariate_satisfiesPascalHessian {n : ℕ} (hn : 0 < n) {B : ℝ → ℝ}
    (hB : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B) {m : ℕ} (hm : m < n)
    (Ω : Set (Fin n → ℝ)) :
    SatisfiesPascalHessian n (iterTotalDeriv n m (fun z ↦ B (z ⟨0, hn⟩))) Ω := by
  rw [satisfiesPascalHessian_def]
  intro x _ i j
  exact secondPartialCoord_iterTotalDeriv_univariate hn hB hm i j x

/-- Linearity of `SatisfiesPascalHessian` under addition of smooth functions. -/
theorem satisfiesPascalHessian_add {n : ℕ} {p₁ p₂ : (Fin n → ℝ) → ℝ}
    (hp₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p₁)
    (hp₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p₂) {Ω : Set (Fin n → ℝ)}
    (h1 : SatisfiesPascalHessian n p₁ Ω) (h2 : SatisfiesPascalHessian n p₂ Ω) :
    SatisfiesPascalHessian n (fun x ↦ p₁ x + p₂ x) Ω := by
  rw [satisfiesPascalHessian_def] at h1 h2 ⊢
  intro x hx i j
  have h1' := h1 x hx i j
  have h2' := h2 x hx i j
  split_ifs at h1' h2' ⊢ with h
  · rw [secondPartialCoord_add hp₁ hp₂ i j x,
      secondPartialCoord_add hp₁ hp₂ ⟨0, by omega⟩ ⟨i.val + j.val, h⟩ x, h1', h2']
    ring
  · rw [secondPartialCoord_add hp₁ hp₂ i j x, h1', h2', add_zero]

/-- Linearity of `SatisfiesPascalHessian` under subtraction of smooth functions. -/
theorem satisfiesPascalHessian_sub {n : ℕ} {p₁ p₂ : (Fin n → ℝ) → ℝ}
    (hp₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p₁)
    (hp₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p₂) {Ω : Set (Fin n → ℝ)}
    (h1 : SatisfiesPascalHessian n p₁ Ω) (h2 : SatisfiesPascalHessian n p₂ Ω) :
    SatisfiesPascalHessian n (fun x ↦ p₁ x - p₂ x) Ω := by
  rw [satisfiesPascalHessian_def] at h1 h2 ⊢
  intro x hx i j
  have h1' := h1 x hx i j
  have h2' := h2 x hx i j
  split_ifs at h1' h2' ⊢ with h
  · rw [secondPartialCoord_sub hp₁ hp₂ i j x,
      secondPartialCoord_sub hp₁ hp₂ ⟨0, by omega⟩ ⟨i.val + j.val, h⟩ x, h1', h2']
    ring
  · rw [secondPartialCoord_sub hp₁ hp₂ i j x, h1', h2', sub_zero]

/-- Linearity of `SatisfiesPascalHessian` over finite sums of smooth functions. -/
theorem satisfiesPascalHessian_finset_sum {n : ℕ} {ι : Type*} (S : Finset ι)
    {p : ι → (Fin n → ℝ) → ℝ} (hp : ∀ s ∈ S, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (p s))
    {Ω : Set (Fin n → ℝ)} (hS : ∀ s ∈ S, SatisfiesPascalHessian n (p s) Ω) :
    SatisfiesPascalHessian n (fun x ↦ ∑ s ∈ S, p s x) Ω := by
  rw [satisfiesPascalHessian_def]
  intro x hx i j
  split_ifs with h
  · rw [secondPartialCoord_finset_sum S hp i j x,
      secondPartialCoord_finset_sum S hp ⟨0, by omega⟩ ⟨i.val + j.val, h⟩ x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs' := hS s hs
    rw [satisfiesPascalHessian_def] at hs'
    have hsi := hs' x hx i j
    simp only [h, ↓reduceDIte] at hsi
    exact hsi
  · rw [secondPartialCoord_finset_sum S hp i j x]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hs' := hS s hs
    rw [satisfiesPascalHessian_def] at hs'
    have hsi := hs' x hx i j
    simp only [h, ↓reduceDIte] at hsi
    exact hsi

/-! ### Smoothness and Derivative of `pascalHessianB` (`(322)`--`(323)`, `(524)`) -/

private lemma contDiff_piSingle {n : ℕ} (i : Fin n) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s : ℝ ↦ (Pi.single i s : Fin n → ℝ)) := by
  refine contDiff_pi' fun j ↦ ?_
  by_cases hji : j = i
  · subst hji
    simp only [Pi.single_eq_same]
    exact contDiff_id
  · have hfun : (fun s : ℝ ↦ (Pi.single i s : Fin n → ℝ) j) = fun _ : ℝ ↦ (0 : ℝ) := by
      funext s
      simp [Pi.single_eq_of_ne hji]
    rw [hfun]
    exact contDiff_const

private lemma hasDerivAt_pascalHessianB_pos {n : ℕ} {p : (Fin n → ℝ) → ℝ}
    (hp : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p) (r : Fin n) (hr : 0 < r.val) (x₁ : ℝ) :
    HasDerivAt (pascalHessianB n p r) (partialCoord r p (Pi.single ⟨0, r.pos⟩ x₁)) x₁ := by
  let g : ℝ → ℝ := fun s ↦ partialCoord r p (Pi.single ⟨0, r.pos⟩ s)
  have hg_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g :=
    (contDiff_partialCoord hp r).comp (contDiff_piSingle ⟨0, r.pos⟩)
  have hg_cont : Continuous g := hg_smooth.continuous
  have hfun : pascalHessianB n p r = fun u ↦ ∫ s in (0 : ℝ)..u, g s :=
    funext fun u ↦ pascalHessianB_pos p r hr u
  rw [hfun]
  exact intervalIntegral.integral_hasDerivAt_right
    (hg_cont.intervalIntegrable 0 x₁)
    (hg_cont.stronglyMeasurableAtFilter _ _)
    hg_cont.continuousAt

/-- Derivative identity: for smooth `p` and `0 < r.val`,
`B_r'(x₁) = (∂p/∂x_{r+1})(x₁, 0, ..., 0)`. -/
theorem deriv_pascalHessianB_pos {n : ℕ} {p : (Fin n → ℝ) → ℝ}
    (hp : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p) (r : Fin n) (hr : 0 < r.val) (x₁ : ℝ) :
    deriv (pascalHessianB n p r) x₁ = partialCoord r p (Pi.single ⟨0, r.pos⟩ x₁) :=
  (hasDerivAt_pascalHessianB_pos hp r hr x₁).deriv

/-- For every smooth `p`, the generator functions `B_r(x₁) = pascalHessianB n p r x₁` are smooth
for all `r : Fin n`. -/
theorem contDiff_pascalHessianB {n : ℕ} {p : (Fin n → ℝ) → ℝ}
    (hp : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p) (r : Fin n) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (pascalHessianB n p r) := by
  rcases Nat.eq_zero_or_pos r.val with hr0 | hrpos
  · have hr_eq : r = ⟨0, r.pos⟩ := Fin.ext hr0
    have hfun : pascalHessianB n p r = fun x₁ ↦ p (Pi.single ⟨0, r.pos⟩ x₁) := by
      funext x₁
      rw [hr_eq]
      exact pascalHessianB_zero r.pos p x₁
    rw [hfun]
    exact hp.comp (contDiff_piSingle ⟨0, r.pos⟩)
  · have hhas : ∀ x₁ : ℝ, HasDerivAt (pascalHessianB n p r)
        (partialCoord r p (Pi.single ⟨0, r.pos⟩ x₁)) x₁ :=
      hasDerivAt_pascalHessianB_pos hp r hrpos
    have hdiff : Differentiable ℝ (pascalHessianB n p r) := fun x₁ ↦ (hhas x₁).differentiableAt
    have hderiv : deriv (pascalHessianB n p r) =
        fun x₁ ↦ partialCoord r p (Pi.single ⟨0, r.pos⟩ x₁) :=
      funext fun x₁ ↦ (hhas x₁).deriv
    refine contDiff_infty_iff_deriv.mpr ⟨hdiff, ?_⟩
    rw [hderiv]
    exact (contDiff_partialCoord hp r).comp (contDiff_piSingle ⟨0, r.pos⟩)

/-! ### Local Smooth Extensions and Germ Congruence for `iterTotalDeriv` -/

private lemma contDiff_finset_prod_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (S : Finset ι) {g : ι → E → ℝ}
    (hg : ∀ i ∈ S, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g i)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x ↦ ∏ i ∈ S, g i x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using (contDiff_const : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun _ : E ↦ (1 : ℝ)))
  | @insert a S ha ih =>
    have hfun : (fun x ↦ ∏ i ∈ insert a S, g i x) = fun x ↦ g a x * ∏ i ∈ S, g i x :=
      funext fun x ↦ Finset.prod_insert ha
    rw [hfun]
    exact (hg a (Finset.mem_insert_self a S)).mul (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private noncomputable def coordBoxCutoffOp {n : ℕ} (x₀ : Fin n → ℝ) {r : ℝ} (hr : 0 < r)
    (x : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n,
    ({ rIn := r / 4, rOut := r / 2, rIn_pos := by linarith,
       rIn_lt_rOut := by linarith } : ContDiffBump (x₀ i)) (x i)

private lemma contDiff_coordBoxCutoffOp {n : ℕ} (x₀ : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (coordBoxCutoffOp x₀ hr) := by
  have hfun : coordBoxCutoffOp x₀ hr = fun x ↦
      ∏ i : Fin n,
        ({ rIn := r / 4, rOut := r / 2, rIn_pos := by linarith,
           rIn_lt_rOut := by linarith } : ContDiffBump (x₀ i)) (x i) := rfl
  rw [hfun]
  refine contDiff_finset_prod_local Finset.univ fun i _ ↦ ?_
  let b : ContDiffBump (x₀ i) :=
    { rIn := r / 4, rOut := r / 2, rIn_pos := by linarith, rIn_lt_rOut := by linarith }
  exact b.contDiff.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff

private lemma coordBoxCutoffOp_eq_one {n : ℕ} (x₀ : Fin n → ℝ) {r : ℝ} (hr : 0 < r)
    {x : Fin n → ℝ} (hx : x ∈ Metric.ball x₀ (r / 4)) :
    coordBoxCutoffOp x₀ hr x = 1 := by
  unfold coordBoxCutoffOp
  refine Finset.prod_eq_one fun i _ ↦ ?_
  let b : ContDiffBump (x₀ i) :=
    { rIn := r / 4, rOut := r / 2, rIn_pos := by linarith, rIn_lt_rOut := by linarith }
  exact b.one_of_mem_closedBall (Metric.mem_closedBall.mpr
    ((dist_le_pi_dist x x₀ i).trans (le_of_lt (Metric.mem_ball.mp hx))))

private lemma coordBoxCutoffOp_eq_zero {n : ℕ} (x₀ : Fin n → ℝ) {r : ℝ} (hr : 0 < r)
    {x : Fin n → ℝ} (hx : x ∉ Metric.closedBall x₀ (r / 2)) :
    coordBoxCutoffOp x₀ hr x = 0 := by
  rw [Metric.mem_closedBall, not_le] at hx
  have hex : ∃ i : Fin n, r / 2 < dist (x i) (x₀ i) := by
    by_contra hall; push Not at hall
    have hle : dist x x₀ ≤ r / 2 := (dist_pi_le_iff (by positivity)).mpr fun i ↦ hall i
    linarith
  obtain ⟨i, hi⟩ := hex
  unfold coordBoxCutoffOp
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  let b : ContDiffBump (x₀ i) :=
    { rIn := r / 4, rOut := r / 2, rIn_pos := by linarith, rIn_lt_rOut := by linarith }
  have hnot_supp : x i ∉ Function.support b := by
    rw [b.support_eq, Metric.mem_ball, not_lt]
    exact le_of_lt hi
  exact Function.notMem_support.mp hnot_supp

/-- Smooth extension of a `C^∞` function on `Metric.ball x₀ r ⊆ ℝⁿ` to all of `ℝⁿ`, agreeing
identically on `Metric.ball x₀ (r / 4)`. -/
theorem exists_smooth_extension_from_ball {n : ℕ} (x₀ : Fin n → ℝ) {r : ℝ} (hr : 0 < r)
    {g : (Fin n → ℝ) → ℝ} (hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g (Metric.ball x₀ r)) :
    ∃ g_ext : (Fin n → ℝ) → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g_ext ∧
      ∀ x ∈ Metric.ball x₀ (r / 4), g_ext x = g x := by
  classical
  let g_ext : (Fin n → ℝ) → ℝ := fun x ↦
    if hx : x ∈ Metric.ball x₀ r then coordBoxCutoffOp x₀ hr x * g x else 0
  refine ⟨g_ext, contDiff_iff_contDiffAt.mpr fun x ↦ ?_, fun x hx ↦ ?_⟩
  · by_cases hx_ball : x ∈ Metric.ball x₀ r
    · have hev : g_ext =ᶠ[nhds x] fun y ↦ coordBoxCutoffOp x₀ hr y * g y := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx_ball] with y hy
        dsimp [g_ext]; split_ifs; rfl
      exact ((contDiff_coordBoxCutoffOp x₀ hr).contDiffAt.mul
        (hg.contDiffAt (Metric.isOpen_ball.mem_nhds hx_ball))).congr_of_eventuallyEq hev
    · have hnot_closed : x ∉ Metric.closedBall x₀ (r / 2) := fun hmem ↦
        hx_ball (Metric.mem_ball.mpr (by have := Metric.mem_closedBall.mp hmem; linarith))
      have hev : g_ext =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot_closed] with y hy
        dsimp [g_ext]; split_ifs
        · rw [coordBoxCutoffOp_eq_zero x₀ hr hy, zero_mul]
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hsub : x ∈ Metric.ball x₀ r :=
      Metric.mem_ball.mpr (by have := Metric.mem_ball.mp hx; linarith)
    dsimp [g_ext]; split_ifs; rw [coordBoxCutoffOp_eq_one x₀ hr hx, one_mul]

/-- One-dimensional smooth extension of a `C^∞` function on `Metric.ball y₀ r ⊆ ℝ` to all of `ℝ`,
agreeing identically on `Metric.ball y₀ (r / 4)`. -/
theorem exists_smooth_extension_from_ball_1d (y₀ : ℝ) {r : ℝ} (hr : 0 < r)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g (Metric.ball y₀ r)) :
    ∃ g_ext : ℝ → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g_ext ∧
      ∀ y ∈ Metric.ball y₀ (r / 4), g_ext y = g y := by
  classical
  let b : ContDiffBump y₀ :=
    { rIn := r / 4, rOut := r / 2, rIn_pos := by linarith, rIn_lt_rOut := by linarith }
  let g_ext : ℝ → ℝ := fun y ↦ if hy : y ∈ Metric.ball y₀ r then b y * g y else 0
  refine ⟨g_ext, contDiff_iff_contDiffAt.mpr fun y ↦ ?_, fun y hy ↦ ?_⟩
  · by_cases hy_ball : y ∈ Metric.ball y₀ r
    · have hev : g_ext =ᶠ[nhds y] fun z ↦ b z * g z := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy_ball] with z hz
        dsimp [g_ext]; split_ifs; rfl
      exact (b.contDiff.contDiffAt.mul
        (hg.contDiffAt (Metric.isOpen_ball.mem_nhds hy_ball))).congr_of_eventuallyEq hev
    · have hnot_closed : y ∉ Metric.closedBall y₀ (r / 2) := fun hmem ↦
        hy_ball (Metric.mem_ball.mpr (by have := Metric.mem_closedBall.mp hmem; linarith))
      have hev : g_ext =ᶠ[nhds y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot_closed] with z hz
        dsimp [g_ext]; split_ifs
        · have hnot_supp : z ∉ Function.support b := by
            rw [b.support_eq, Metric.mem_ball, not_lt]
            rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hz; exact le_of_lt hz
          rw [Function.notMem_support.mp hnot_supp, zero_mul]
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hsub : y ∈ Metric.ball y₀ r :=
      Metric.mem_ball.mpr (by have := Metric.mem_ball.mp hy; linarith)
    dsimp [g_ext]; split_ifs
    rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]

/-- Local germ invariance of `iterTotalDeriv n m`: if `g₁ =ᶠ[nhds x] g₂`, then
`iterTotalDeriv n m g₁ =ᶠ[nhds x] iterTotalDeriv n m g₂`. -/
theorem iterTotalDeriv_congr_eventuallyEq {n : ℕ} (m : ℕ)
    {g₁ g₂ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (h : g₁ =ᶠ[nhds x] g₂) :
    iterTotalDeriv n m g₁ =ᶠ[nhds x] iterTotalDeriv n m g₂ := by
  induction m with
  | zero => simpa only [iterTotalDeriv_zero] using h
  | succ m ih =>
    simp only [iterTotalDeriv_succ]
    obtain ⟨U, hU_eq, hU_open, hxU⟩ := eventually_nhds_iff.mp ih
    filter_upwards [hU_open.mem_nhds hxU] with y hy
    rw [totalDerivOp_def, totalDerivOp_def]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hev_y : iterTotalDeriv n m g₁ =ᶠ[nhds y] iterTotalDeriv n m g₂ :=
      Filter.eventuallyEq_of_mem (hU_open.mem_nhds hy) fun z hz ↦ hU_eq z hz
    rw [partialCoord_def, partialCoord_def, hev_y.fderiv_eq]

end Papers.arxiv_2608_18804
