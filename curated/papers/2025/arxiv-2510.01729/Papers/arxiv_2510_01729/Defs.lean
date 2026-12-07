module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Ene, Ta Duy Nguyen, Adrian Vladu,
   "Improved $\ell_{p}$ Regression via Iteratively Reweighted Least Squares", arXiv:2510.01729
   (v1), https://arxiv.org/abs/2510.01729. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.LpStrongConvex
public import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedEnergy
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.MeanInequalities

/-!
# Shared Vector Norms, Regression Attainment, and Electrical Energy for $\ell_p$ IRLS

This module establishes the shared vector-norm, regression-attainment, electrical-energy, and
initialization-range infrastructure underlying the formalization of Ene–Nguyen–Vladu
(`arXiv:2510.01729v1`). Primal-dual theorems and the concave product lower bound live in
`Papers.arxiv_2510_01729.Duality`.

## Main declarations

- **Canonical $\ell_p$ vector norms and elementwise operations**: `lpNormVec`, `lpInfNormVec`,
  `vecSq`, `vecSignedPow`, `lpNormVec_sq_eq`, `abs_dotProduct_le_lpNormVec_mul`,
  `lpNormVec_le_lpNormVec_two`, `lpNormVec_two_le_card_mul`.
- **Regression objective, attainment, and electrical energy**: `lpMinVal`, `regLpObj`,
  `regLpMinVal`, `exists_isMinOn_lpNormVec`, `exists_isMinOn_regLpObj`, `energy`,
  `energyMinimizer`, `energy_eq_energyMinimizer`, `energy_sub_ge`, `initL2Sol`,
  `init_norm_range`.

## Source correspondence

- `intro.tex`, `low-precision.tex`, `high-precision.tex`, and `omitted-proofs.tex`
  (`arXiv:2510.01729v1`):
  - `omitted-proofs.tex:6-9`: `energy`.
  - `omitted-proofs.tex:10-16`: `energyMinimizer`, `energy_eq_energyMinimizer`.
  - `omitted-proofs.tex:19-29` (Lemma A.2): `energy_sub_ge`.
  - `low-precision.tex:122-123`, `omitted-proofs.tex:231, 449`: `initL2Sol`, `init_norm_range`.
-/

public section

namespace Papers.arxiv_2510_01729

open Filter Finset Real Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix

/-! ### 1. Canonical $\ell_p$ Vector Norms and Elementwise Vector Operations -/

section VectorOps

variable {n : ℕ}

/-- Coordinatewise square `x ↦ (fun i ↦ x i ^ 2)` on `Fin n → ℝ`. -/
def vecSq (x : Fin n → ℝ) : Fin n → ℝ := fun i ↦ x i ^ 2

/-- Definitional formula for `vecSq`. -/
theorem vecSq_def (x : Fin n → ℝ) : vecSq x = fun i ↦ x i ^ 2 := by rfl

/-- Coordinate evaluation of `vecSq`. -/
@[simp, grind =]
theorem vecSq_apply (x : Fin n → ℝ) (i : Fin n) : vecSq x i = x i ^ 2 := by rfl

/-- Coordinatewise nonnegativity of `vecSq`. -/
theorem vecSq_nonneg (x : Fin n → ℝ) (i : Fin n) : 0 ≤ vecSq x i := sq_nonneg (x i)

/-- Coordinatewise signed power `|x i| ^ (p - 2) * x i` on `Fin n → ℝ`. -/
noncomputable def vecSignedPow (p : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ |x i| ^ (p - 2) * x i

/-- Definitional formula for `vecSignedPow`. -/
theorem vecSignedPow_def (p : ℝ) (x : Fin n → ℝ) :
    vecSignedPow p x = fun i ↦ |x i| ^ (p - 2) * x i := by rfl

/-- Coordinate evaluation of `vecSignedPow`. -/
@[simp, grind =]
theorem vecSignedPow_apply (p : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    vecSignedPow p x i = |x i| ^ (p - 2) * x i := by rfl

/-- Canonical $\ell_p$ norm on `Fin n → ℝ` via `Convex.lpNorm` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def lpNormVec (p : ℝ) (x : Fin n → ℝ) : ℝ :=
  Convex.lpNorm (ENNReal.ofReal p) (WithLp.toLp 2 x)

/-- Definitional formula for `lpNormVec`. -/
theorem lpNormVec_def (p : ℝ) (x : Fin n → ℝ) :
    lpNormVec p x = Convex.lpNorm (ENNReal.ofReal p) (WithLp.toLp 2 x) := by rfl

/-- Canonical $\ell_\infty$ norm on `Fin n → ℝ` via `Convex.lpNorm ⊤`. -/
noncomputable def lpInfNormVec (x : Fin n → ℝ) : ℝ :=
  Convex.lpNorm ⊤ (WithLp.toLp 2 x)

/-- Definitional formula for `lpInfNormVec`. -/
theorem lpInfNormVec_def (x : Fin n → ℝ) :
    lpInfNormVec x = Convex.lpNorm ⊤ (WithLp.toLp 2 x) := by rfl

/-- Evaluation formula for `lpInfNormVec`. -/
theorem lpInfNormVec_eq_iSup (x : Fin n → ℝ) :
    lpInfNormVec x = ⨆ i : Fin n, |x i| := by
  rw [lpInfNormVec_def, Convex.lpNorm_top_eq]

/-- Nonnegativity of `lpInfNormVec`. -/
theorem lpInfNormVec_nonneg (x : Fin n → ℝ) : 0 ≤ lpInfNormVec x :=
  Convex.lpNorm_nonneg ⊤ (WithLp.toLp 2 x)

/-- Coordinate bound by `lpInfNormVec`. -/
theorem abs_apply_le_lpInfNormVec (x : Fin n → ℝ) (i : Fin n) : |x i| ≤ lpInfNormVec x := by
  rw [lpInfNormVec_def]
  exact Convex.abs_apply_le_lpNorm WithTop.top_pos (WithLp.toLp 2 x) i

/-- Upper bound for `lpInfNormVec` from pointwise bounds. -/
theorem lpInfNormVec_le_of_forall {x : Fin n → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hx : ∀ i, |x i| ≤ c) : lpInfNormVec x ≤ c := by
  rw [lpInfNormVec_eq_iSup]
  rcases isEmpty_or_nonempty (Fin n) with hE | hNE
  · simp [hc]
  · exact ciSup_le hx

/-- Nonnegativity of `lpNormVec`. -/
theorem lpNormVec_nonneg (p : ℝ) (x : Fin n → ℝ) : 0 ≤ lpNormVec p x :=
  Convex.lpNorm_nonneg (ENNReal.ofReal p) (WithLp.toLp 2 x)

/-- `lpNormVec p 0 = 0`. -/
@[simp, grind =]
theorem lpNormVec_zero (p : ℝ) : lpNormVec p (0 : Fin n → ℝ) = 0 := by
  rw [lpNormVec_def, WithLp.toLp_zero, Convex.lpNorm_zero]

/-- Symmetry `lpNormVec p (-x) = lpNormVec p x`. -/
@[simp, grind =]
theorem lpNormVec_neg (p : ℝ) (x : Fin n → ℝ) : lpNormVec p (-x) = lpNormVec p x := by
  rw [lpNormVec_def, WithLp.toLp_neg, Convex.lpNorm_neg, lpNormVec_def]

/-- `lpNormVec p x = 0 ↔ x = 0`. -/
@[simp]
theorem lpNormVec_eq_zero_iff (p : ℝ) (x : Fin n → ℝ) : lpNormVec p x = 0 ↔ x = 0 := by
  rw [lpNormVec_def, Convex.lpNorm_eq_zero_iff]
  exact ⟨fun h ↦ funext fun i ↦ congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) h,
    fun h ↦ by subst h; rfl⟩

/-- `0 < lpNormVec p x ↔ x ≠ 0`. -/
theorem lpNormVec_pos_iff (p : ℝ) (x : Fin n → ℝ) : 0 < lpNormVec p x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (lpNormVec_nonneg p x), ne_comm, ne_eq,
    lpNormVec_eq_zero_iff]

/-- Homogeneity of `lpNormVec p` for `1 ≤ p`. -/
theorem lpNormVec_smul {p : ℝ} (hp : 1 ≤ p) (c : ℝ) (x : Fin n → ℝ) :
    lpNormVec p (c • x) = |c| * lpNormVec p x := by
  rw [lpNormVec_def, WithLp.toLp_smul,
    Convex.lpNorm_smul (ENNReal.one_le_ofReal.mpr hp) c (WithLp.toLp 2 x), lpNormVec_def]

/-- Triangle inequality for `lpNormVec p` when `1 ≤ p`. -/
theorem lpNormVec_add_le {p : ℝ} (hp : 1 ≤ p) (x y : Fin n → ℝ) :
    lpNormVec p (x + y) ≤ lpNormVec p x + lpNormVec p y := by
  rw [lpNormVec_def, WithLp.toLp_add]
  exact Convex.lpNorm_add_le (ENNReal.one_le_ofReal.mpr hp) (WithLp.toLp 2 x) (WithLp.toLp 2 y)

/-- Power sum identity `lpNormVec p x ^ p = ∑ i, |x i| ^ p` for `0 < p`. -/
theorem lpNormVec_rpow_eq_sum {p : ℝ} (hp : 0 < p) (x : Fin n → ℝ) :
    lpNormVec p x ^ p = ∑ i : Fin n, |x i| ^ p := by
  rw [lpNormVec_def, Convex.lpNorm_ofReal_rpow_eq_sum hp]

/-- Explicit power-sum formula `lpNormVec p x = (∑ i, |x i| ^ p) ^ (1 / p)` for `0 < p`. -/
theorem lpNormVec_eq_sum {p : ℝ} (hp : 0 < p) (x : Fin n → ℝ) :
    lpNormVec p x = (∑ i : Fin n, |x i| ^ p) ^ (1 / p) := by
  rw [lpNormVec_def, Convex.lpNorm_ofReal_eq_sum hp]

/-- At `p = 1`, `lpNormVec 1 x = ∑ i, |x i|`. -/
@[simp, grind =]
theorem lpNormVec_one_eq (x : Fin n → ℝ) : lpNormVec 1 x = ∑ i : Fin n, |x i| := by
  rw [lpNormVec_def, ENNReal.ofReal_one, Convex.lpNorm_one_eq]

/-- At `p = 2`, `lpNormVec 2 x = ‖WithLp.toLp 2 x‖`. -/
@[simp, grind =]
theorem lpNormVec_two_eq (x : Fin n → ℝ) : lpNormVec 2 x = ‖WithLp.toLp 2 x‖ := by
  rw [lpNormVec_def, ENNReal.ofReal_ofNat, Convex.lpNorm_two_eq]

/-- Squared `ℓ₂` norm equals the sum of squares. -/
theorem lpNormVec_two_sq_eq (x : Fin n → ℝ) : lpNormVec 2 x ^ 2 = ∑ i : Fin n, x i ^ 2 := by
  have h := lpNormVec_rpow_eq_sum (p := 2) (by norm_num) x
  simpa only [rpow_two, sq_abs] using h

/-- Coordinate bound `|x i| ≤ lpNormVec p x` for `0 < p`. -/
theorem abs_apply_le_lpNormVec {p : ℝ} (hp : 0 < p) (x : Fin n → ℝ) (i : Fin n) :
    |x i| ≤ lpNormVec p x := by
  rw [lpNormVec_def]
  exact Convex.abs_apply_le_lpNorm (ENNReal.ofReal_pos.mpr hp) (WithLp.toLp 2 x) i

/-- Coordinatewise monotonicity of `lpNormVec p` for `0 < p`. -/
theorem lpNormVec_le_lpNormVec_of_abs_le {p : ℝ} (hp : 0 < p) {x y : Fin n → ℝ}
    (hxy : ∀ i, |x i| ≤ |y i|) : lpNormVec p x ≤ lpNormVec p y := by
  rw [lpNormVec_eq_sum hp x, lpNormVec_eq_sum hp y]
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ rpow_nonneg (abs_nonneg _) _)
    (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (abs_nonneg _) (hxy i) hp.le)
    (one_div_pos.mpr hp).le

/-- Monotonicity in exponent: `1 ≤ p₁ ≤ p₂ → lpNormVec p₂ x ≤ lpNormVec p₁ x`. -/
theorem lpNormVec_le_of_le {p₁ p₂ : ℝ} (hp₁ : 1 ≤ p₁) (hp₁₂ : p₁ ≤ p₂) (x : Fin n → ℝ) :
    lpNormVec p₂ x ≤ lpNormVec p₁ x := by
  rw [lpNormVec_def, lpNormVec_def]
  exact Convex.lpNorm_le_of_le (ENNReal.one_le_ofReal.mpr hp₁)
    (ENNReal.ofReal_le_ofReal hp₁₂) (WithLp.toLp 2 x)

/-- Dimension-dependent Hölder norm comparison `lpNormVec p₁ x ≤ n ^ (1 / p₁ - 1 / p₂) *
lpNormVec p₂ x` for `1 ≤ p₁ ≤ p₂`. -/
theorem lpNormVec_le_card_rpow_mul {p₁ p₂ : ℝ} (hp₁ : 1 ≤ p₁) (hp₁₂ : p₁ ≤ p₂)
    (x : Fin n → ℝ) :
    lpNormVec p₁ x ≤ (n : ℝ) ^ (1 / p₁ - 1 / p₂) * lpNormVec p₂ x := by
  rw [lpNormVec_def, lpNormVec_def]
  exact Convex.lpNorm_le_card_rpow_mul hp₁ hp₁₂ (WithLp.toLp 2 x)

/-- Equivalence of `‖x‖_{2p} ^ 2` and `‖x^2‖_p` (`low-precision.tex:21`). -/
theorem lpNormVec_sq_eq {p : ℝ} (hp : 0 < p) (x : Fin n → ℝ) :
    lpNormVec (2 * p) x ^ 2 = lpNormVec p (vecSq x) := by
  have h2p : 0 < 2 * p := by positivity
  rw [lpNormVec_eq_sum h2p, lpNormVec_eq_sum hp]
  have hnonneg : 0 ≤ ∑ i : Fin n, |x i| ^ (2 * p) :=
    Finset.sum_nonneg fun i _ ↦ rpow_nonneg (abs_nonneg _) _
  rw [← Real.rpow_two, ← Real.rpow_mul hnonneg]
  have hsum : ∑ i : Fin n, |x i| ^ (2 * p) = ∑ i : Fin n, |vecSq x i| ^ p := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [vecSq_apply, abs_of_nonneg (sq_nonneg (x i)), ← sq_abs (x i),
      ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _), mul_comm 2 p]
  rw [hsum]
  congr 1
  field_simp [hp.ne']

/-- Hölder inequality for `dotProduct` when `1 < p` and `q = p / (p - 1)`. -/
theorem abs_dotProduct_le_lpNormVec_mul {p : ℝ} (hp : 1 < p) (u v : Fin n → ℝ) :
    |u ⬝ᵥ v| ≤ lpNormVec p u * lpNormVec (p / (p - 1)) v := by
  let q := p / (p - 1)
  have hpq : Real.HolderConjugate p q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    have hp1 : p - 1 ≠ 0 := by linarith
    simp only [q]
    field_simp
    ring
  have hq_pos : 0 < q := div_pos (by linarith) (by linarith)
  have habs : |u ⬝ᵥ v| ≤ ∑ i : Fin n, |u i| * |v i| := by
    simpa only [dotProduct, abs_mul] using
      Finset.abs_sum_le_sum_abs (fun i ↦ u i * v i) Finset.univ
  have hhol := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.univ : Finset (Fin n)) hpq
    (fun i _ ↦ abs_nonneg (u i)) (fun i _ ↦ abs_nonneg (v i))
  refine habs.trans (hhol.trans_eq ?_)
  rw [lpNormVec_eq_sum (by linarith), lpNormVec_eq_sum hq_pos]

/-- One-sided Hölder inequality `u ⬝ᵥ v ≤ lpNormVec p u * lpNormVec (p / (p - 1)) v`. -/
theorem dotProduct_le_lpNormVec_mul {p : ℝ} (hp : 1 < p) (u v : Fin n → ℝ) :
    u ⬝ᵥ v ≤ lpNormVec p u * lpNormVec (p / (p - 1)) v :=
  (le_abs_self _).trans (abs_dotProduct_le_lpNormVec_mul hp u v)

/-- Endpoint `ℓ₁–ℓ_∞` Hölder inequality `u ⬝ᵥ v ≤ lpNormVec 1 u * lpInfNormVec v`. -/
theorem dotProduct_le_lpNormVec_one_mul_inf (u v : Fin n → ℝ) :
    u ⬝ᵥ v ≤ lpNormVec 1 u * lpInfNormVec v := by
  have h := Convex.abs_inner_le_lpNorm_mul (p := 1) (q := ⊤)
    (WithLp.toLp 2 u) (WithLp.toLp 2 v)
  have hinner : ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℝ = u ⬝ᵥ v := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact mul_comm (v i) (u i)
  rw [hinner, Convex.lpNorm_one_eq, Convex.lpNorm_top_eq] at h
  have h1 : lpNormVec 1 u = ∑ i : Fin n, |u i| := lpNormVec_one_eq u
  have h2 : lpInfNormVec v = ⨆ i : Fin n, |v i| := lpInfNormVec_eq_iSup v
  rw [h1, h2]
  exact (le_abs_self _).trans h

/-- Dimension comparison against the Euclidean norm: `lpNormVec r x ≤ lpNormVec 2 x`
for `2 ≤ r`. -/
theorem lpNormVec_le_lpNormVec_two {r : ℝ} (hr : 2 ≤ r) (x : Fin n → ℝ) :
    lpNormVec r x ≤ lpNormVec 2 x :=
  lpNormVec_le_of_le (by norm_num) hr x

/-- Dimension comparison `lpNormVec 2 x ≤ n ^ (1 / 2 - 1 / r) * lpNormVec r x` for `2 ≤ r`. -/
theorem lpNormVec_two_le_card_mul {r : ℝ} (hr : 2 ≤ r) (x : Fin n → ℝ) :
    lpNormVec 2 x ≤ (n : ℝ) ^ (1 / 2 - 1 / r) * lpNormVec r x :=
  lpNormVec_le_card_rpow_mul (by norm_num) hr x

private lemma continuous_sum_finset {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).fun_add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `lpNormVec p` for `0 < p`. -/
theorem continuous_lpNormVec {p : ℝ} (hp : 0 < p) : Continuous (lpNormVec p : (Fin n → ℝ) → ℝ) := by
  have hfun : (lpNormVec p : (Fin n → ℝ) → ℝ) =
      fun x ↦ (∑ i : Fin n, |x i| ^ p) ^ (1 / p) := funext (lpNormVec_eq_sum hp)
  rw [hfun]
  refine Continuous.rpow_const ?_ fun x ↦ Or.inr (one_div_pos.mpr hp).le
  refine continuous_sum_finset _ _ fun i _ ↦ ?_
  exact (continuous_abs.comp (continuous_apply i)).rpow_const fun _ ↦ Or.inr hp.le

end VectorOps

/-! ### 2. Regression Values, Attainment, Electrical Energy, and Initialization Bounds -/

section EnergyAndAttainment

variable {d n : ℕ}

/-- Minimum `ℓ_p` norm value `inf {‖x‖_p | A *ᵥ x = b}`. -/
noncomputable def lpMinVal (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) (p : ℝ) : ℝ :=
  sInf (lpNormVec p '' {x : Fin n → ℝ | A *ᵥ x = b})

/-- Definitional formula for `lpMinVal`. -/
theorem lpMinVal_def (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) (p : ℝ) :
    lpMinVal A b p = sInf (lpNormVec p '' {x : Fin n → ℝ | A *ᵥ x = b}) := by rfl

/-- Nonnegativity of `lpMinVal`. -/
theorem lpMinVal_nonneg (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) (p : ℝ) :
    0 ≤ lpMinVal A b p := by
  rw [lpMinVal_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨x, _, rfl⟩
  exact lpNormVec_nonneg p x

/-- Upper bound on `lpMinVal` from any feasible point. -/
theorem lpMinVal_le {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ} (p : ℝ)
    {x : Fin n → ℝ} (hx : A *ᵥ x = b) : lpMinVal A b p ≤ lpNormVec p x := by
  rw [lpMinVal_def]
  exact csInf_le ⟨0, by rintro _ ⟨y, _, rfl⟩; exact lpNormVec_nonneg p y⟩ ⟨x, hx, rfl⟩

/-- Regularized objective `‖x^2‖_p + ⟨θ, x^2⟩` (`high-precision.tex:163`). -/
noncomputable def regLpObj (p : ℝ) (θ x : Fin n → ℝ) : ℝ :=
  lpNormVec p (vecSq x) + θ ⬝ᵥ vecSq x

/-- Definitional formula for `regLpObj`. -/
theorem regLpObj_def (p : ℝ) (θ x : Fin n → ℝ) :
    regLpObj p θ x = lpNormVec p (vecSq x) + θ ⬝ᵥ vecSq x := by rfl

/-- Nonnegativity of `regLpObj` when `0 ≤ θ`. -/
theorem regLpObj_nonneg (p : ℝ) {θ : Fin n → ℝ} (hθ : ∀ i, 0 ≤ θ i) (x : Fin n → ℝ) :
    0 ≤ regLpObj p θ x :=
  add_nonneg (lpNormVec_nonneg p _)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hθ i) (vecSq_nonneg x i))

/-- Continuity of `regLpObj` for `0 < p`. -/
theorem continuous_regLpObj {p : ℝ} (hp : 0 < p) (θ : Fin n → ℝ) :
    Continuous (regLpObj p θ : (Fin n → ℝ) → ℝ) := by
  have hsq : Continuous (vecSq : (Fin n → ℝ) → (Fin n → ℝ)) :=
    continuous_pi fun i ↦ (continuous_apply i).pow 2
  refine (continuous_lpNormVec hp).comp hsq |>.add ?_
  exact continuous_sum_finset _ _ fun i _ ↦ continuous_const.mul ((continuous_apply i).pow 2)

/-- Minimum value of the regularized objective `inf {‖x^2‖_p + ⟨θ, x^2⟩ | A *ᵥ x = b}`. -/
noncomputable def regLpMinVal (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (p : ℝ) (θ : Fin n → ℝ) : ℝ :=
  sInf (regLpObj p θ '' {x : Fin n → ℝ | A *ᵥ x = b})

/-- Definitional formula for `regLpMinVal`. -/
theorem regLpMinVal_def (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (p : ℝ) (θ : Fin n → ℝ) :
    regLpMinVal A b p θ = sInf (regLpObj p θ '' {x : Fin n → ℝ | A *ᵥ x = b}) := by rfl

/-- Nonnegativity of `regLpMinVal` when `0 ≤ θ`. -/
theorem regLpMinVal_nonneg (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (p : ℝ) {θ : Fin n → ℝ} (hθ : ∀ i, 0 ≤ θ i) : 0 ≤ regLpMinVal A b p θ := by
  rw [regLpMinVal_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨x, _, rfl⟩
  exact regLpObj_nonneg p hθ x

/-- Upper bound on `regLpMinVal` from any feasible point. -/
theorem regLpMinVal_le {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    (p : ℝ) {θ : Fin n → ℝ} (hθ : ∀ i, 0 ≤ θ i) {x : Fin n → ℝ} (hx : A *ᵥ x = b) :
    regLpMinVal A b p θ ≤ regLpObj p θ x := by
  rw [regLpMinVal_def]
  exact csInf_le ⟨0, by rintro _ ⟨y, _, rfl⟩; exact regLpObj_nonneg p hθ y⟩ ⟨x, hx, rfl⟩

private lemma isClosed_feasible (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) :
    IsClosed {x : Fin n → ℝ | A *ᵥ x = b} := by
  have hcont : Continuous (fun x : Fin n → ℝ ↦ A *ᵥ x) := by
    refine continuous_pi fun i ↦ ?_
    simpa only [Matrix.mulVec, dotProduct] using
      continuous_sum_finset Finset.univ (fun j (x : Fin n → ℝ) ↦ A i j * x j)
        fun j _ ↦ continuous_const.mul (continuous_apply j)
  exact isClosed_singleton.preimage hcont

private lemma isCompact_sublevel_lpNormVec (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    {p : ℝ} (hp : 0 < p) (C : ℝ) :
    IsCompact ({x : Fin n → ℝ | A *ᵥ x = b} ∩ {x : Fin n → ℝ | lpNormVec p x ≤ C}) := by
  have hsub : {x : Fin n → ℝ | A *ᵥ x = b} ∩ {x : Fin n → ℝ | lpNormVec p x ≤ C} ⊆
      Set.pi Set.univ fun _ ↦ Set.Icc (-C) C := by
    intro x ⟨_, hxC⟩ i _
    have hxi := (abs_apply_le_lpNormVec hp x i).trans hxC
    exact abs_le.mp hxi
  have hclosed_sub : IsClosed {x : Fin n → ℝ | lpNormVec p x ≤ C} :=
    isClosed_Iic.preimage (continuous_lpNormVec hp)
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    ((isClosed_feasible A b).inter hclosed_sub) hsub

/-- Existence of a minimizer `x*` for `min_{Ax=b} ‖x‖_p` when `0 < p` and `b ∈ range A`. -/
theorem exists_isMinOn_lpNormVec {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {p : ℝ} (hp : 0 < p) (hb : ∃ x : Fin n → ℝ, A *ᵥ x = b) :
    ∃ xStar : Fin n → ℝ, A *ᵥ xStar = b ∧
      (∀ x : Fin n → ℝ, A *ᵥ x = b → lpNormVec p xStar ≤ lpNormVec p x) ∧
      lpNormVec p xStar = lpMinVal A b p := by
  obtain ⟨x₀, hx₀⟩ := hb
  let K : Set (Fin n → ℝ) := {x | A *ᵥ x = b} ∩ {x | lpNormVec p x ≤ lpNormVec p x₀}
  have hK_comp : IsCompact K := isCompact_sublevel_lpNormVec A b hp (lpNormVec p x₀)
  have hK_ne : K.Nonempty := ⟨x₀, hx₀, show lpNormVec p x₀ ≤ lpNormVec p x₀ from le_rfl⟩
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ :=
    hK_comp.exists_isMinOn hK_ne (continuous_lpNormVec hp).continuousOn
  have hmin : ∀ x : Fin n → ℝ, A *ᵥ x = b → lpNormVec p xStar ≤ lpNormVec p x := by
    intro x hx
    by_cases hle : lpNormVec p x ≤ lpNormVec p x₀
    · exact hxStar_min ⟨hx, hle⟩
    · have h0 : lpNormVec p xStar ≤ lpNormVec p x₀ :=
        hxStar_min ⟨hx₀, show lpNormVec p x₀ ≤ lpNormVec p x₀ from le_rfl⟩
      linarith
  have heq : lpNormVec p xStar = lpMinVal A b p := by
    refine le_antisymm ?_ (lpMinVal_le p hxStar_mem.1)
    rw [lpMinVal_def]
    refine le_csInf ⟨_, x₀, hx₀, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hmin x hx
  exact ⟨xStar, hxStar_mem.1, hmin, heq⟩

/-- Existence of a minimizer `x*` for `min_{Ax=b} ‖x^2‖_p + ⟨θ, x^2⟩` when `0 < p`,
`0 ≤ θ`, and `b ∈ range A`. -/
theorem exists_isMinOn_regLpObj {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {p : ℝ} (hp : 0 < p) {θ : Fin n → ℝ} (hθ : ∀ i, 0 ≤ θ i)
    (hb : ∃ x : Fin n → ℝ, A *ᵥ x = b) :
    ∃ xStar : Fin n → ℝ, A *ᵥ xStar = b ∧
      (∀ x : Fin n → ℝ, A *ᵥ x = b → regLpObj p θ xStar ≤ regLpObj p θ x) ∧
      regLpObj p θ xStar = regLpMinVal A b p θ := by
  obtain ⟨x₀, hx₀⟩ := hb
  let C := regLpObj p θ x₀
  let K : Set (Fin n → ℝ) := {x | A *ᵥ x = b} ∩ {x | regLpObj p θ x ≤ C}
  have hK_sub : K ⊆ {x | A *ᵥ x = b} ∩ {x | lpNormVec (2 * p) x ≤ Real.sqrt C} := by
    intro x ⟨hx, hxC⟩
    refine ⟨hx, ?_⟩
    have hθ_nn : 0 ≤ θ ⬝ᵥ vecSq x :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hθ i) (vecSq_nonneg x i)
    have hlp : lpNormVec (2 * p) x ^ 2 ≤ C := by
      rw [lpNormVec_sq_eq hp]
      have hxC' : regLpObj p θ x ≤ C := hxC
      rw [regLpObj_def] at hxC'
      linarith
    exact Real.le_sqrt_of_sq_le hlp
  have hK_closed : IsClosed K :=
    (isClosed_feasible A b).inter (isClosed_Iic.preimage (continuous_regLpObj hp θ))
  have hK_comp : IsCompact K :=
    (isCompact_sublevel_lpNormVec A b (by positivity) (Real.sqrt C)).of_isClosed_subset
      hK_closed hK_sub
  have hK_ne : K.Nonempty := ⟨x₀, hx₀, show regLpObj p θ x₀ ≤ C from le_rfl⟩
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ :=
    hK_comp.exists_isMinOn hK_ne (continuous_regLpObj hp θ).continuousOn
  have hmin : ∀ x : Fin n → ℝ, A *ᵥ x = b → regLpObj p θ xStar ≤ regLpObj p θ x := by
    intro x hx
    by_cases hle : regLpObj p θ x ≤ C
    · exact hxStar_min ⟨hx, hle⟩
    · have h0 : regLpObj p θ xStar ≤ C :=
        hxStar_min ⟨hx₀, show regLpObj p θ x₀ ≤ C from le_rfl⟩
      linarith
  have heq : regLpObj p θ xStar = regLpMinVal A b p θ := by
    refine le_antisymm ?_ (regLpMinVal_le p hθ hxStar_mem.1)
    rw [regLpMinVal_def]
    refine le_csInf ⟨_, x₀, hx₀, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hmin x hx
  exact ⟨xStar, hxStar_mem.1, hmin, heq⟩

/-- Electrical energy `E(r) = min_{x : Ax = b} ⟨r, x^2⟩` (`omitted-proofs.tex:6-9`). -/
noncomputable def energy (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) (r : Fin n → ℝ) : ℝ :=
  Matrix.weightedMinEnergy A b r

/-- Definitional formula for `energy`. -/
theorem energy_def (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) (r : Fin n → ℝ) :
    energy A b r = Matrix.weightedMinEnergy A b r := by rfl

/-- Explicit weighted least-squares energy minimizer
`D(r)⁻¹ Aᵀ (A D(r)⁻¹ Aᵀ)^+ b` (`omitted-proofs.tex:10-16`). -/
noncomputable def energyMinimizer (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (r : Fin n → ℝ) : Fin n → ℝ :=
  Matrix.weightedMinNormSolPinv (Matrix.diagonal (fun i ↦ (r i)⁻¹)) A b

/-- Definitional formula for `energyMinimizer`. -/
theorem energyMinimizer_def (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) (r : Fin n → ℝ) :
    energyMinimizer A b r =
      Matrix.weightedMinNormSolPinv (Matrix.diagonal (fun i ↦ (r i)⁻¹)) A b := by rfl

/-- Feasibility of `energyMinimizer` when `∀ i, 0 < r i` and `∃ x, A *ᵥ x = b`. -/
theorem mulVec_energyMinimizer {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) (hb : ∃ x : Fin n → ℝ, A *ᵥ x = b) :
    A *ᵥ energyMinimizer A b r = b := by
  have hW : (Matrix.diagonal (fun i ↦ (r i)⁻¹)).PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun i ↦ inv_pos.mpr (hr i)
  exact Matrix.mulVec_weightedMinNormSolPinv hW hb

/-- Exact attainment `energy A b r = ⟨r, (energyMinimizer A b r)^2⟩` (`omitted-proofs.tex:10-16`).
-/
theorem energy_eq_energyMinimizer {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) (hb : ∃ x : Fin n → ℝ, A *ᵥ x = b) :
    energy A b r = ∑ i : Fin n, r i * energyMinimizer A b r i ^ 2 :=
  Matrix.weightedMinEnergy_eq_weightedMinNormSolPinv hr hb

/-- Variational minimality of `energyMinimizer` over `{x | A *ᵥ x = b}`. -/
theorem energy_le_of_mulVec_eq {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) {x : Fin n → ℝ} (hx : A *ᵥ x = b) :
    energy A b r ≤ ∑ i : Fin n, r i * x i ^ 2 :=
  Matrix.weightedMinEnergy_le_of_mulVec_eq hr hx

/-- Nonnegativity of `energy` when `∀ i, 0 ≤ r i`. -/
theorem energy_nonneg (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) {r : Fin n → ℝ}
    (hr : ∀ i, 0 ≤ r i) : 0 ≤ energy A b r :=
  Matrix.weightedMinEnergy_nonneg A b hr

/-- Zero weights yield zero electrical energy. -/
@[simp, grind =]
theorem energy_zero_weights (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) :
    energy A b 0 = 0 :=
  Matrix.weightedMinEnergy_zero_weights A b

/-- Homogeneous right-hand side `b = 0` yields zero electrical energy for nonnegative weights. -/
theorem energy_zero_rhs (A : Matrix (Fin d) (Fin n) ℝ) {r : Fin n → ℝ}
    (hr : ∀ i, 0 ≤ r i) : energy A 0 r = 0 :=
  Matrix.weightedMinEnergy_zero_rhs A hr

/-- Monotonicity of `energy` in `r`. -/
theorem energy_mono (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) {r r' : Fin n → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hrr' : ∀ i, r i ≤ r' i) :
    energy A b r ≤ energy A b r' :=
  Matrix.weightedMinEnergy_mono A b hr hrr'

/-- Scaling-addition inequality for `energy` (`omitted-proofs.tex:592`):
if `1 ≤ c`, `0 ≤ r`, `0 ≤ θ`, then `c⁻¹ * E(r + θ) ≤ E(c⁻¹ • r + θ)`. -/
theorem energy_add_smul_ge (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    {r θ : Fin n → ℝ} {c : ℝ} (hc : 1 ≤ c) (hr : ∀ i, 0 ≤ r i) (hθ : ∀ i, 0 ≤ θ i) :
    c⁻¹ * energy A b (r + θ) ≤ energy A b (c⁻¹ • r + θ) :=
  Matrix.weightedMinEnergy_add_smul_ge A b hc hr hθ

/-- Energy-increase lower bound (Lemma A.2, `omitted-proofs.tex:19-29`). -/
theorem energy_sub_ge {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {r r' : Fin n → ℝ} (hr : ∀ i, 0 < r i) (hr' : ∀ i, 0 < r' i)
    (hb : ∃ x : Fin n → ℝ, A *ᵥ x = b) :
    ∑ i : Fin n, r i * energyMinimizer A b r i ^ 2 * (1 - r i / r' i) ≤
      energy A b r' - energy A b r :=
  Matrix.weightedMinEnergy_sub_ge hr hr' hb

/-- Initial `ℓ₂` minimizer `x^{(0)} = argmin_{Ax=b} ‖x‖₂` (`low-precision.tex:37`,
`high-precision.tex:24`). -/
noncomputable def initL2Sol (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) : Fin n → ℝ :=
  energyMinimizer A b (fun _ ↦ 1)

/-- Definitional formula for `initL2Sol`. -/
theorem initL2Sol_def (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) :
    initL2Sol A b = energyMinimizer A b (fun _ ↦ 1) := by rfl

/-- Feasibility and `ℓ₂` optimality of `initL2Sol`. -/
theorem mulVec_initL2Sol {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    (hb : ∃ x : Fin n → ℝ, A *ᵥ x = b) :
    A *ᵥ initL2Sol A b = b ∧
      ∀ x : Fin n → ℝ, A *ᵥ x = b → lpNormVec 2 (initL2Sol A b) ≤ lpNormVec 2 x := by
  have h1 : ∀ _ : Fin n, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  refine ⟨mulVec_energyMinimizer h1 hb, fun x hx ↦ ?_⟩
  have heq : energy A b (fun _ ↦ 1) = lpNormVec 2 (initL2Sol A b) ^ 2 := by
    rw [initL2Sol_def, energy_eq_energyMinimizer h1 hb, lpNormVec_two_sq_eq]
    simp
  have hle : energy A b (fun _ ↦ 1) ≤ lpNormVec 2 x ^ 2 := by
    rw [lpNormVec_two_sq_eq]
    simpa only [one_mul] using energy_le_of_mulVec_eq (fun _ ↦ zero_le_one) hx
  have hsq : lpNormVec 2 (initL2Sol A b) ^ 2 ≤ lpNormVec 2 x ^ 2 := heq ▸ hle
  nlinarith [lpNormVec_nonneg 2 (initL2Sol A b), lpNormVec_nonneg 2 x]

/-- Initial norm range (`low-precision.tex:123`, `omitted-proofs.tex:231, 449`):
`‖x^{(0)}‖₂ / n^(1/2 - 1/r) ≤ min_{Ax=b} ‖x‖_r ≤ ‖x^{(0)}‖₂` for `2 ≤ r`. -/
theorem init_norm_range {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {r : ℝ} (hr : 2 ≤ r) (hb : ∃ x : Fin n → ℝ, A *ᵥ x = b) :
    lpNormVec 2 (initL2Sol A b) / (n : ℝ) ^ (1 / 2 - 1 / r) ≤ lpMinVal A b r ∧
      lpMinVal A b r ≤ lpNormVec 2 (initL2Sol A b) := by
  obtain ⟨hx₀_feas, hx₀_min⟩ := mulVec_initL2Sol hb
  have hrpos : 0 < r := by linarith
  obtain ⟨xStar, hxStar_feas, _, hxStar_val⟩ := exists_isMinOn_lpNormVec hrpos hb
  refine ⟨?_, (lpMinVal_le r hx₀_feas).trans (lpNormVec_le_lpNormVec_two hr _)⟩
  · rw [← hxStar_val]
    have h2 : lpNormVec 2 (initL2Sol A b) ≤ lpNormVec 2 xStar := hx₀_min xStar hxStar_feas
    have hcomp := h2.trans (lpNormVec_two_le_card_mul hr xStar)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hx₀_zero : initL2Sol A b = 0 := funext fun i ↦ Fin.elim0 i
      rw [hx₀_zero, lpNormVec_zero, zero_div]
      exact lpNormVec_nonneg _ _
    · have hpow_pos : 0 < (n : ℝ) ^ (1 / 2 - 1 / r) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
      exact (div_le_iff₀ hpow_pos).mpr (by simpa only [mul_comm] using hcomp)

end EnergyAndAttainment

end Papers.arxiv_2510_01729
