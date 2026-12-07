module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ji-Lie Zhang, Xiang Chen, Guoxiang Gu,
   "State Consensus for Discrete-time Multi-agent Systems over Time-varying Graphs",
   arXiv:1710.03398 (v2), https://arxiv.org/abs/1710.03398. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Semisimple
public import Papers.arxiv_1710_03398.Defs

import PaperLib.Optimization.Control.Controllability.Gramian
import PaperLib.Optimization.Control.Controllability.Steering
import PaperLib.Optimization.Control.DiscreteLyapunov.Detectable
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import PaperLib.Optimization.Control.Riccati.Basic
import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Section IV Algebraic Riccati Equation Properties and Existence (Lemma 4)

Formalization of Section IV (Neutrally Unstable MAS) of `arXiv:1710.03398v2`:

1. **Non-semi-simple obstruction**: if there exists a positive definite matrix $X > 0$ solving
   the unitary Lyapunov equation $X = A^\top X A$, then $A$ is semisimple over $\mathbb{C}$
   (`not_exists_unitary_lyapunov_of_not_semisimple` and
   `not_exists_posDef_lyapunov_of_not_isSemisimple`).
2. **Closed-loop Schur stability and strict $\mathcal{H}_\infty$ bounded realness**: for any
   solution $X > 0$ of the algebraic Riccati equation (ARE, Eq. (22)) with
   $B^\top X B < \gamma^2 I$ and gain $F$ in Eq. (23), the closed-loop matrix $A - B F$ is
   Schur stable and its transfer matrix $T_F(z) = F(z I - A + B F)^{-1} B$ satisfies
   $\|T_F\|_{\mathcal{H}_\infty} < \gamma$ (`steinLinearMap_are_closedLoop`,
   `lemma4_schur_and_hinf_of_are`).
3. **Existence of stabilizing ARE solutions**: under standing Assumption (A), for every
   $\gamma > 1$ there exists $\varepsilon_\gamma > 0$ such that the ARE (Eq. (22)) admits a
   positive definite stabilizing solution $X > 0$ satisfying $B^\top X B < \gamma^2 I$
   (`lemma4_exists_are_solution`, `lemma4`).

## Main declarations

- `Papers.arxiv_1710_03398.not_exists_unitary_lyapunov_of_not_semisimple`
- `Papers.arxiv_1710_03398.not_exists_posDef_lyapunov_of_not_isSemisimple`
- `Papers.arxiv_1710_03398.steinLinearMap_are_closedLoop`
- `Papers.arxiv_1710_03398.lemma4_schur_and_hinf_of_are`
- `Papers.arxiv_1710_03398.lemma4_exists_are_solution`
- `Papers.arxiv_1710_03398.lemma4`

## Source correspondence

Compiled source `Discrete2017_draft_one_colume.tex` (`arXiv:1710.03398v2`, Section IV):
- Obstruction to $X > 0$ solving Eq. (13) when $A$ has non-semi-simple eigenvalues:
  `not_exists_unitary_lyapunov_of_not_semisimple`,
  `not_exists_posDef_lyapunov_of_not_isSemisimple`.
- Lemma 4 (Eqs. (22)–(23)): `steinLinearMap_are_closedLoop`,
  `lemma4_schur_and_hinf_of_are`, `lemma4_exists_are_solution`, `lemma4`.
-/

public section

open Filter Matrix
open scoped Topology ComplexOrder

namespace Papers.arxiv_1710_03398

/-! ### Private quadratic-form and push-through helpers -/

section PrivateHelpers

private lemma re_star_dotProduct_map_ofReal_mulVec {S : Type*} [Fintype S]
    (X : Matrix S S ℝ) (v : S → ℂ) :
    (star v ⬝ᵥ ((X.map Complex.ofRealHom) *ᵥ v)).re =
      (fun i ↦ (v i).re) ⬝ᵥ (X *ᵥ fun i ↦ (v i).re) +
        (fun i ↦ (v i).im) ⬝ᵥ (X *ᵥ fun i ↦ (v i).im) := by
  simp only [dotProduct, mulVec, map_apply, Complex.ofRealHom_eq_coe, Complex.re_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.star_apply, RCLike.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma posDef_re_map_ofReal_eq_zero_iff {S : Type*} [Fintype S]
    {X : Matrix S S ℝ} (hX : X.PosDef) (v : S → ℂ) :
    (star v ⬝ᵥ ((X.map Complex.ofRealHom) *ᵥ v)).re = 0 ↔ v = 0 := by
  rw [re_star_dotProduct_map_ofReal_mulVec]
  have hre_nn : 0 ≤ (fun i ↦ (v i).re) ⬝ᵥ (X *ᵥ fun i ↦ (v i).re) := by
    simpa using hX.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ (v i).re)
  have him_nn : 0 ≤ (fun i ↦ (v i).im) ⬝ᵥ (X *ᵥ fun i ↦ (v i).im) := by
    simpa using hX.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ (v i).im)
  refine ⟨fun h ↦ ?_, fun hv ↦ by simp [hv]⟩
  have hre0 : (fun i ↦ (v i).re) ⬝ᵥ (X *ᵥ fun i ↦ (v i).re) = 0 := by linarith
  have him0 : (fun i ↦ (v i).im) ⬝ᵥ (X *ᵥ fun i ↦ (v i).im) = 0 := by linarith
  have hvre : (fun i ↦ (v i).re) = 0 := by
    have hXre : X *ᵥ (fun i ↦ (v i).re) = 0 :=
      hX.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using hre0)
    exact hX.mulVec_injective (by simpa using hXre)
  have hvim : (fun i ↦ (v i).im) = 0 := by
    have hXim : X *ᵥ (fun i ↦ (v i).im) = 0 :=
      hX.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using him0)
    exact hX.mulVec_injective (by simpa using hXim)
  ext i
  exact Complex.ext (congrFun hvre i) (congrFun hvim i)

private lemma exists_pos_real_quad_lower_bound {S : Type*} [Fintype S]
    {X : Matrix S S ℝ} (hX : X.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : S → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (X *ᵥ x) := by
  classical
  obtain ⟨c, _, hc, _, hbds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ X) continuous_const fun _ ↦ hX
  refine ⟨c, hc, fun x ↦ ?_⟩
  have hnorm_sq : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ S)‖ ^ 2 = x ⬝ᵥ x := by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
  simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using (hbds () (WithLp.toLp 2 x)).1

private lemma exists_pos_complex_quad_lower_bound {U : Type*} [Fintype U]
    {K : Matrix U U ℝ} (hK : K.PosDef) :
    ∃ c : ℝ, 0 < c ∧
      ∀ w : U → ℂ, c * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ ((K.map Complex.ofRealHom) *ᵥ w)).re := by
  classical
  obtain ⟨c, hc, hK_lo⟩ := exists_pos_real_quad_lower_bound hK
  refine ⟨c, hc, fun w ↦ ?_⟩
  have h1 : (star w ⬝ᵥ w).re =
      (fun i ↦ (w i).re) ⬝ᵥ (fun i ↦ (w i).re) + (fun i ↦ (w i).im) ⬝ᵥ (fun i ↦ (w i).im) := by
    have h := re_star_dotProduct_map_ofReal_mulVec (1 : Matrix U U ℝ) w
    have hone : (1 : Matrix U U ℝ).map Complex.ofRealHom = 1 := by
      ext i j; simp [Matrix.one_apply]
    simpa [hone, one_mulVec] using h
  rw [re_star_dotProduct_map_ofReal_mulVec, h1, mul_add]
  exact add_le_add (hK_lo _) (hK_lo _)

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Fintype m]
    (M : Matrix m n ℝ) {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]; exact hS.conjTranspose_mul_mul_same M

private lemma posSemidef_conjTranspose_mul_mul_complex {n m : Type*} [Fintype m]
    (M : Matrix m n ℂ) {S : Matrix m m ℂ} (hS : S.PosSemidef) : (Mᴴ * S * M).PosSemidef :=
  hS.conjTranspose_mul_mul_same M

private lemma posDef_map_ofRealHom {S : Type*} [Finite S]
    {K : Matrix S S ℝ} (hK : K.PosDef) : (K.map Complex.ofRealHom).PosDef := by
  have : Fintype S := Fintype.ofFinite S
  have hH : (K.map Complex.ofRealHom).IsHermitian := by
    ext i j
    have hij := congrFun (congrFun hK.isHermitian.isSymm.eq i) j
    simp only [conjTranspose_apply, map_apply, Complex.ofRealHom_eq_coe, RCLike.star_def,
      Complex.conj_ofReal]
    exact congrArg Complex.ofReal hij
  refine PosDef.of_dotProduct_mulVec_pos hH fun v hv ↦ ?_
  have hre_nn : 0 ≤ (star v ⬝ᵥ ((K.map Complex.ofRealHom) *ᵥ v)).re := by
    rw [re_star_dotProduct_map_ofReal_mulVec]
    exact add_nonneg
      (by simpa using hK.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ (v i).re))
      (by simpa using hK.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ (v i).im))
  have hne0 : (star v ⬝ᵥ ((K.map Complex.ofRealHom) *ᵥ v)).re ≠ 0 :=
    fun h0 ↦ hv ((posDef_re_map_ofReal_eq_zero_iff hK v).mp h0)
  have hreal : star v ⬝ᵥ ((K.map Complex.ofRealHom) *ᵥ v) =
      ((star v ⬝ᵥ ((K.map Complex.ofRealHom) *ᵥ v)).re : ℂ) := by
    have him := hH.im_star_dotProduct_mulVec_self v
    exact Complex.ext rfl (by simpa using him)
  rw [hreal]
  exact_mod_cast lt_of_le_of_ne hre_nn hne0.symm

private lemma pushThrough_one_add_smul_inv {S U : Type*} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] (B : Matrix S U ℝ) {X : Matrix S S ℝ} (hX : X.PosDef)
    {α : ℝ} (hα : 0 < α) :
    ((1 : Matrix S S ℝ) + α • (B * Bᵀ * X))⁻¹ =
      1 - α • (B * ((1 : Matrix U U ℝ) + α • (Bᵀ * X * B))⁻¹ * Bᵀ * X) := by
  let M_U : Matrix U U ℝ := 1 + α • (Bᵀ * X * B)
  have hM_U : M_U.PosDef :=
    PosDef.one.add_posSemidef ((posSemidef_transpose_mul_mul B hX.posSemidef).smul hα.le)
  have hMU_mul : M_U * M_U⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM_U.isUnit)
  refine Matrix.inv_eq_right_inv ?_
  calc ((1 : Matrix S S ℝ) + α • (B * Bᵀ * X)) * (1 - α • (B * M_U⁻¹ * Bᵀ * X))
      = 1 - α • (B * M_U⁻¹ * Bᵀ * X) + α • (B * Bᵀ * X) -
          (α * α) • (B * (Bᵀ * X * B) * M_U⁻¹ * Bᵀ * X) := by
          simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul, Matrix.mul_assoc]
          abel
    _ = 1 + α • (B * ((1 - (1 + α • (Bᵀ * X * B)) * M_U⁻¹) * (Bᵀ * X))) := by
          rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, sub_add_eq_sub_sub]
          simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sub,
            Matrix.mul_smul, smul_sub, smul_smul, Matrix.mul_assoc]
          abel
    _ = 1 := by
          change 1 + α • (B * ((1 - M_U * M_U⁻¹) * (Bᵀ * X))) = 1
          rw [hMU_mul, sub_self, Matrix.zero_mul, Matrix.mul_zero, smul_zero, add_zero]

private lemma dotProduct_mulVec_self_le_frobenius {S U : Type*} [Fintype S] [Fintype U]
    (M : Matrix S U ℝ) (u : U → ℝ) :
    open scoped Matrix.Norms.Frobenius in
    (M *ᵥ u) ⬝ᵥ (M *ᵥ u) ≤ (‖M‖ + 1) ^ 2 * (u ⬝ᵥ u) := by
  open scoped Matrix.Norms.Frobenius in
  have h1 : ‖WithLp.toLp 2 (M *ᵥ u)‖ ≤ (‖M‖ + 1) * ‖WithLp.toLp 2 u‖ := by
    have hrep : M * replicateCol Unit u = replicateCol Unit (M *ᵥ u) := by
      ext i _; simp [mulVec, dotProduct, Matrix.mul_apply]
    rw [← frobenius_norm_replicateCol (ι := Unit) (M *ᵥ u),
      ← frobenius_norm_replicateCol (ι := Unit) u, ← hrep]
    exact (frobenius_norm_mul M (replicateCol Unit u)).trans
      (by nlinarith [norm_nonneg (replicateCol Unit u)])
  have hMu_sq : ‖WithLp.toLp 2 (M *ᵥ u)‖ ^ 2 = (M *ᵥ u) ⬝ᵥ (M *ᵥ u) := by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (M *ᵥ u))
  have hu_sq : ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 u)
  rw [← hMu_sq, ← hu_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

end PrivateHelpers

/-! ### 1. Non-semi-simple obstruction to unitary Lyapunov solutions -/

section NonSemisimpleObstruction

/-- **Non-semi-simple obstruction**: if a real square matrix $A$ admits a positive definite
solution $X > 0$ to $X = A^\top X A$, then $A$ is semisimple over $\mathbb{C}$. Equivalently,
when $A$ has a non-semi-simple eigenvalue, no $X > 0$ satisfies $X = A^\top X A$. -/
theorem not_exists_unitary_lyapunov_of_not_semisimple
    {S : Type*} [Fintype S] [DecidableEq S] {A X : Matrix S S ℝ}
    (hX : X.PosDef) (hlyap : X = Aᵀ * X * A) :
    Module.End.IsSemisimple (Matrix.toLin' (A.map Complex.ofRealHom)) := by
  let Aℂ : Matrix S S ℂ := A.map Complex.ofRealHom
  let Xℂ : Matrix S S ℂ := X.map Complex.ofRealHom
  let f : Module.End ℂ (S → ℂ) := Matrix.toLin' Aℂ
  have hXℂ_eq : Xℂ = Aℂᴴ * Xℂ * Aℂ := by
    ext i j
    have hij := congrFun (congrFun hlyap i) j
    simp only [Xℂ, Aℂ, map_apply, Complex.ofRealHom_eq_coe, conjTranspose_apply,
      transpose_apply, RCLike.star_def, Complex.conj_ofReal, Matrix.mul_apply, hij]
    push_cast; rfl
  have hquad_inv : ∀ u w : S → ℂ,
      star (Aℂ *ᵥ u) ⬝ᵥ (Xℂ *ᵥ (Aℂ *ᵥ w)) = star u ⬝ᵥ (Xℂ *ᵥ w) := fun u w ↦ by
    calc star (Aℂ *ᵥ u) ⬝ᵥ (Xℂ *ᵥ (Aℂ *ᵥ w))
        = (star u ᵥ* Aℂᴴ) ⬝ᵥ ((Xℂ * Aℂ) *ᵥ w) := by rw [star_mulVec, ← mulVec_mulVec]
      _ = star u ⬝ᵥ ((Aℂᴴ * (Xℂ * Aℂ)) *ᵥ w) := by rw [← dotProduct_mulVec, mulVec_mulVec]
      _ = star u ⬝ᵥ (Xℂ *ᵥ w) := by rw [← Matrix.mul_assoc, ← hXℂ_eq]
  have hf_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hv0 : Aℂ *ᵥ v = 0 := LinearMap.mem_ker.mp hv
    have hre0 : (star v ⬝ᵥ (Xℂ *ᵥ v)).re = 0 := by
      rw [← hquad_inv v v, hv0, mulVec_zero, dotProduct_zero, Complex.zero_re]
    exact (posDef_re_map_ofReal_eq_zero_iff hX v).mp hre0
  rw [Module.End.isSemisimple_iff]
  intro p hp
  have hp_le : Submodule.map f p ≤ p :=
    Submodule.map_le_iff_le_comap.mpr ((Module.End.mem_invtSubmodule f).mp hp)
  have hp_finrank : Module.finrank ℂ (Submodule.map f p) = Module.finrank ℂ p := by
    have hrange : Submodule.map f p = LinearMap.range (f.domRestrict p) := by
      ext x; simp [Submodule.mem_map]
    rw [hrange]; exact LinearMap.finrank_range_of_inj (hf_inj.comp Subtype.val_injective)
  have hp_map : Submodule.map f p = p := Submodule.eq_of_le_of_finrank_eq hp_le hp_finrank
  let q : Submodule ℂ (S → ℂ) :=
    { carrier := { w : S → ℂ | ∀ v ∈ p, star v ⬝ᵥ (Xℂ *ᵥ w) = 0 }
      zero_mem' := fun v _ ↦ by simp
      add_mem' := fun {w₁ w₂} hw₁ hw₂ v hv ↦ by
        rw [mulVec_add, dotProduct_add, hw₁ v hv, hw₂ v hv, add_zero]
      smul_mem' := fun c {w} hw v hv ↦ by
        rw [mulVec_smul, dotProduct_smul, hw v hv, smul_zero] }
  have hq_inv : q ∈ f.invtSubmodule := by
    rw [Module.End.mem_invtSubmodule]
    intro w hw v hv
    obtain ⟨u, hu, rfl⟩ := (hp_map.symm ▸ hv : v ∈ Submodule.map f p)
    change star (Aℂ *ᵥ u) ⬝ᵥ (Xℂ *ᵥ (Aℂ *ᵥ w)) = 0
    rw [hquad_inv]; exact hw u hu
  refine ⟨q, hq_inv, ?_⟩
  have hdisj : Disjoint p q := by
    rw [disjoint_iff, Submodule.eq_bot_iff]
    intro v hv
    obtain ⟨hvp, hvq⟩ := Submodule.mem_inf.mp hv
    exact (posDef_re_map_ofReal_eq_zero_iff hX v).mp (by rw [hvq v hvp, Complex.zero_re])
  let b := Module.finBasis ℂ p
  let φ : (S → ℂ) →ₗ[ℂ] (Fin (Module.finrank ℂ p) → ℂ) :=
    { toFun := fun w i ↦ star (b i : S → ℂ) ⬝ᵥ (Xℂ *ᵥ w)
      map_add' := fun w₁ w₂ ↦ by ext i; simp [mulVec_add, dotProduct_add]
      map_smul' := fun c w ↦ by ext i; simp [mulVec_smul, dotProduct_smul] }
  have hker_φ : LinearMap.ker φ = q := by
    ext w
    refine ⟨fun h v hv ↦ ?_, fun h ↦ ?_⟩
    · have hrepr : (∑ i, b.repr ⟨v, hv⟩ i • (b i : S → ℂ)) = v := by
        have hsub : Submodule.subtype p (∑ i, b.repr ⟨v, hv⟩ i • b i) = v := by
          rw [b.sum_repr ⟨v, hv⟩]; rfl
        simpa only [map_sum, map_smul, Submodule.coe_subtype] using hsub
      rw [← hrepr, star_sum, sum_dotProduct]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : star (b i : S → ℂ) ⬝ᵥ (Xℂ *ᵥ w) = 0 := congrFun (LinearMap.mem_ker.mp h) i
      rw [star_smul, smul_dotProduct, hi, smul_zero]
    · ext i; exact h (b i) (b i).2
  have hcodisj : Codisjoint p q := by
    rw [codisjoint_iff]
    refine Submodule.eq_top_of_finrank_eq ?_
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [hker_φ] at hrk
    have hrange_le : Module.finrank ℂ (LinearMap.range φ) ≤ Module.finrank ℂ p :=
      (Submodule.finrank_le _).trans_eq (by simp)
    have hsup_inf := Submodule.finrank_sup_add_finrank_inf_eq p q
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at hsup_inf
    exact le_antisymm (Submodule.finrank_le _) (by omega)
  exact ⟨hdisj, hcodisj⟩

/-- Contrapositive form of `not_exists_unitary_lyapunov_of_not_semisimple`: if
$A \otimes_{\mathbb{R}} \mathbb{C}$ is not semisimple, then no $X > 0$ satisfies
$X = A^\top X A$. -/
theorem not_exists_posDef_lyapunov_of_not_isSemisimple
    {S : Type*} [Fintype S] [DecidableEq S] {A : Matrix S S ℝ}
    (hnot : ¬ Module.End.IsSemisimple (Matrix.toLin' (A.map Complex.ofRealHom))) :
    ¬ ∃ X : Matrix S S ℝ, X.PosDef ∧ X = Aᵀ * X * A :=
  fun ⟨_, hX, hlyap⟩ ↦ hnot (not_exists_unitary_lyapunov_of_not_semisimple hX hlyap)

end NonSemisimpleObstruction

/-! ### 2. Closed-loop Schur stability and strict $\mathcal{H}_\infty$ bounded realness -/

section AreClosedLoopProperties

/-- Exact closed-loop Stein identity for an ARE solution $X$ with feedback gain
$F = [I + (1 - \gamma^{-2}) B^\top X B]^{-1} B^\top X A$:
$$X - (A - BF)^\top X (A - BF) = \varepsilon_\gamma I +
  F^\top \bigl[(1 + \gamma^{-2}) I - \gamma^{-4} B^\top X B\bigr] F.$$ -/
theorem steinLinearMap_are_closedLoop
    {S U : Type*} [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
    {A : Matrix S S ℝ} {B : Matrix S U ℝ} {γ εγ : ℝ} {X : Matrix S S ℝ}
    (hare : IsAreSolution A B γ εγ X) :
    let F := areFeedbackGain A B X γ
    steinLinearMap (A - B * F) X =
      εγ • (1 : Matrix S S ℝ) +
        Fᵀ * (((1 + γ ^ (-2 : ℤ)) • (1 : Matrix U U ℝ)) -
          (γ ^ (-4 : ℤ)) • (Bᵀ * X * B)) * F := by
  intro F
  obtain ⟨hγ, -, hX, -, hricc⟩ := hare
  have hγ2_gt : 1 < γ ^ 2 := by nlinarith
  let α : ℝ := 1 - γ ^ (-2 : ℤ)
  have hα_pos : 0 < α := by
    dsimp only [α]; rw [_root_.zpow_neg, zpow_ofNat, sub_pos]; exact inv_lt_one_of_one_lt₀ hγ2_gt
  let M_U : Matrix U U ℝ := 1 + α • (Bᵀ * X * B)
  have hM_U : M_U.PosDef :=
    PosDef.one.add_posSemidef ((posSemidef_transpose_mul_mul B hX.posSemidef).smul hα_pos.le)
  have hMU_mul : M_U * M_U⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM_U.isUnit)
  have hMU_F : M_U * F = Bᵀ * X * A := by
    dsimp only [F, M_U, α]; rw [areFeedbackGain_def, ← Matrix.mul_assoc, hMU_mul, Matrix.one_mul]
  have hX_symm : Xᵀ = X := hX.isHermitian.isSymm.eq
  have hMU_symm : M_Uᵀ = M_U := by
    dsimp only [M_U]
    rw [transpose_add, transpose_one, transpose_smul, transpose_mul, transpose_mul,
      transpose_transpose, hX_symm, Matrix.mul_assoc]
  have hFT_MU : Fᵀ * M_U = Aᵀ * X * B := by
    have htr := congrArg Matrix.transpose hMU_F
    rwa [Matrix.transpose_mul, hMU_symm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hX_symm, ← Matrix.mul_assoc] at htr
  have hpush := pushThrough_one_add_smul_inv B hX hα_pos
  have hX_are : X = Aᵀ * X * A - α • (Fᵀ * M_U * F) + εγ • (1 : Matrix S S ℝ) := by
    calc X = Aᵀ * X * ((1 : Matrix S S ℝ) + α • (B * Bᵀ * X))⁻¹ * A + εγ • 1 := hricc
      _ = Aᵀ * (X * (1 - α • (B * M_U⁻¹ * Bᵀ * X))) * A + εγ • 1 := by
            rw [hpush, Matrix.mul_assoc Aᵀ X]
      _ = Aᵀ * X * A - α • (Aᵀ * X * B * (M_U⁻¹ * (Bᵀ * X * A))) + εγ • 1 := by
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_sub,
              Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
            simp only [Matrix.mul_assoc]
      _ = Aᵀ * X * A - α • (Fᵀ * M_U * F) + εγ • 1 := by
            change Aᵀ * X * A - α • (Aᵀ * X * B * F) + εγ • 1 = _; rw [← hFT_MU]
  have hcl : (A - B * F)ᵀ * X * (A - B * F) =
      Aᵀ * X * A - Fᵀ * M_U * F - Fᵀ * M_U * F + Fᵀ * (Bᵀ * X * B) * F := by
    calc (A - B * F)ᵀ * X * (A - B * F)
        = (Aᵀ * X - Fᵀ * (Bᵀ * X)) * (A - B * F) := by
            rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_assoc]
      _ = Aᵀ * X * A - Aᵀ * X * B * F - Fᵀ * (Bᵀ * X * A) + Fᵀ * (Bᵀ * X) * (B * F) := by
            rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
            simp only [Matrix.mul_assoc]; abel
      _ = Aᵀ * X * A - Fᵀ * M_U * F - Fᵀ * M_U * F + Fᵀ * (Bᵀ * X * B) * F := by
            rw [← hMU_F, ← Matrix.mul_assoc Fᵀ M_U F, hFT_MU]
            simp only [Matrix.mul_assoc]
  have hcoeff1 : 2 - α = 1 + γ ^ (-2 : ℤ) := by dsimp only [α]; ring
  have hcoeff2 : (2 - α) * α - 1 = -(γ ^ (-4 : ℤ)) := by
    dsimp only [α]
    have hpow : (γ ^ (-2 : ℤ)) ^ 2 = γ ^ (-4 : ℤ) := by
      rw [← zpow_natCast, ← _root_.zpow_mul]; norm_num
    linear_combination -hpow
  have hdiff : Aᵀ * X * A - α • (Fᵀ * M_U * F) + εγ • 1 -
      (Aᵀ * X * A - Fᵀ * M_U * F - Fᵀ * M_U * F + Fᵀ * (Bᵀ * X * B) * F) =
      εγ • 1 + ((2 - α) • (Fᵀ * M_U * F) - Fᵀ * (Bᵀ * X * B) * F) := by
    have h2a : (2 - α) • (Fᵀ * M_U * F) =
        Fᵀ * M_U * F + Fᵀ * M_U * F - α • (Fᵀ * M_U * F) := by rw [sub_smul, two_smul]
    rw [h2a]; abel
  conv_lhs => rw [steinLinearMap_apply, hcl]; lhs; rw [hX_are]
  rw [hdiff]
  congr 1
  calc (2 - α) • (Fᵀ * M_U * F) - Fᵀ * (Bᵀ * X * B) * F
      = Fᵀ * ((2 - α) • (1 + α • (Bᵀ * X * B)) - Bᵀ * X * B) * F := by
          dsimp only [M_U]; rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = Fᵀ * (((1 + γ ^ (-2 : ℤ)) • (1 : Matrix U U ℝ)) -
          (γ ^ (-4 : ℤ)) • (Bᵀ * X * B)) * F := by
          rw [smul_add, smul_smul, add_sub_assoc]
          have hsub : ((2 - α) * α) • (Bᵀ * X * B) - Bᵀ * X * B =
              (((2 - α) * α) - 1) • (Bᵀ * X * B) := by rw [sub_smul, one_smul]
          rw [hsub, hcoeff2, hcoeff1, neg_smul, ← sub_eq_add_neg]

private lemma posDef_one_sub_zpow_neg_two_smul {U : Type*} [DecidableEq U]
    {B_X_B : Matrix U U ℝ} {γ : ℝ} (hγ : 1 < γ)
    (hBXB : ((γ ^ 2) • (1 : Matrix U U ℝ) - B_X_B).PosDef) :
    ((1 : Matrix U U ℝ) - (γ ^ (-2 : ℤ)) • B_X_B).PosDef := by
  have hγ_pos : 0 < γ := by linarith
  have heq : (1 : Matrix U U ℝ) - (γ ^ (-2 : ℤ)) • B_X_B =
      (γ ^ (-2 : ℤ)) • ((γ ^ 2) • (1 : Matrix U U ℝ) - B_X_B) := by
    rw [smul_sub, smul_smul, _root_.zpow_neg, zpow_ofNat,
      inv_mul_cancel₀ (pow_ne_zero 2 hγ_pos.ne'), one_smul]
  rw [heq]; exact hBXB.smul (zpow_pos hγ_pos _)

private lemma posDef_one_add_zpow_sub_zpow_four {U : Type*} [DecidableEq U]
    {B_X_B : Matrix U U ℝ} {γ : ℝ} (hγ : 1 < γ)
    (hBXB : ((γ ^ 2) • (1 : Matrix U U ℝ) - B_X_B).PosDef) :
    (((1 + γ ^ (-2 : ℤ)) • (1 : Matrix U U ℝ)) - (γ ^ (-4 : ℤ)) • B_X_B).PosDef := by
  have hγ_pos : 0 < γ := by linarith
  have hK := posDef_one_sub_zpow_neg_two_smul hγ hBXB
  have heq : ((1 + γ ^ (-2 : ℤ)) • (1 : Matrix U U ℝ)) - (γ ^ (-4 : ℤ)) • B_X_B =
      (1 : Matrix U U ℝ) + (γ ^ (-2 : ℤ)) • ((1 : Matrix U U ℝ) - (γ ^ (-2 : ℤ)) • B_X_B) := by
    rw [add_smul, one_smul, smul_sub, smul_smul]
    have hpow : γ ^ (-2 : ℤ) * γ ^ (-2 : ℤ) = γ ^ (-4 : ℤ) := by
      rw [← zpow_add₀ hγ_pos.ne']; norm_num
    rw [hpow, add_sub_assoc]
  rw [heq]; exact PosDef.one.add_posSemidef (hK.smul (zpow_pos hγ_pos _)).posSemidef

private lemma isSchurStable_are_closedLoop
    {S U : Type*} [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
    {A : Matrix S S ℝ} {B : Matrix S U ℝ} {γ εγ : ℝ} {X : Matrix S S ℝ}
    (hare : IsAreSolution A B γ εγ X) :
    Matrix.IsSchurStable (A - B * areFeedbackGain A B X γ) := by
  obtain ⟨hγ, hε, hX, hBXB, -⟩ := id hare
  let F := areFeedbackGain A B X γ
  let W : Matrix U U ℝ :=
    ((1 + γ ^ (-2 : ℤ)) • (1 : Matrix U U ℝ)) - (γ ^ (-4 : ℤ)) • (Bᵀ * X * B)
  have hW : W.PosDef := posDef_one_add_zpow_sub_zpow_four hγ hBXB
  have hRHS_pos : (εγ • (1 : Matrix S S ℝ) + Fᵀ * W * F).PosDef :=
    (PosDef.one.smul hε).add_posSemidef (posSemidef_transpose_mul_mul F hW.posSemidef)
  exact Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
    ⟨X, εγ • (1 : Matrix S S ℝ) + Fᵀ * W * F, hX, hRHS_pos, steinLinearMap_are_closedLoop hare⟩

private lemma isStrictlyBoundedRealBy_are_closedLoop
    {S U : Type*} [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
    {A : Matrix S S ℝ} {B : Matrix S U ℝ} {γ εγ : ℝ} {X : Matrix S S ℝ}
    (hare : IsAreSolution A B γ εγ X) :
    IsStrictlyBoundedRealBy (A - B * areFeedbackGain A B X γ) B
      (areFeedbackGain A B X γ) γ := by
  obtain ⟨hγ, hε, hX, hBXB, -⟩ := id hare
  have hγ_pos : 0 < γ := by linarith
  have hγ_ne : γ ≠ 0 := hγ_pos.ne'
  have hγ2_gt : 1 < γ ^ 2 := by nlinarith
  let F := areFeedbackGain A B X γ
  let Acl : Matrix S S ℝ := A - B * F
  have hAcl_stab : Acl.IsSchurStable := isSchurStable_are_closedLoop hare
  let W : Matrix U U ℝ :=
    ((1 + γ ^ (-2 : ℤ)) • (1 : Matrix U U ℝ)) - (γ ^ (-4 : ℤ)) • (Bᵀ * X * B)
  let Aclℂ : Matrix S S ℂ := Acl.map Complex.ofRealHom
  let Bℂ : Matrix S U ℂ := B.map Complex.ofRealHom
  let Fℂ : Matrix U S ℂ := F.map Complex.ofRealHom
  let Xℂ : Matrix S S ℂ := X.map Complex.ofRealHom
  let Wℂ : Matrix U U ℂ := W.map Complex.ofRealHom
  let K : Matrix U U ℝ := (1 : Matrix U U ℝ) - (γ ^ (-2 : ℤ)) • (Bᵀ * X * B)
  have hK : K.PosDef := posDef_one_sub_zpow_neg_two_smul hγ hBXB
  let Kℂ : Matrix U U ℂ := K.map Complex.ofRealHom
  have hKℂ_pos : Kℂ.PosDef := posDef_map_ofRealHom hK
  have hXℂ_pos : Xℂ.PosDef := posDef_map_ofRealHom hX
  have hsteinℂ : Xℂ - Aclℂᴴ * Xℂ * Aclℂ =
      (εγ : ℂ) • (1 : Matrix S S ℂ) + Fℂᴴ * Wℂ * Fℂ := by
    have h1 : steinLinearMap Acl X = εγ • (1 : Matrix S S ℝ) + Fᵀ * W * F :=
      steinLinearMap_are_closedLoop hare
    rw [steinLinearMap_apply] at h1
    ext i j
    have hij := congrArg Complex.ofReal (congrFun (congrFun h1 i) j)
    simpa [Xℂ, Aclℂ, Fℂ, Wℂ, map_apply, Complex.ofRealHom_eq_coe, conjTranspose_apply,
      RCLike.star_def, Complex.conj_ofReal, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply, apply_ite] using hij
  have hBXAcl : Bℂᴴ * Xℂ * Aclℂ = Kℂ * Fℂ := by
    let α : ℝ := 1 - γ ^ (-2 : ℤ)
    have hα_pos : 0 < α := by
      dsimp only [α]; rw [_root_.zpow_neg, zpow_ofNat, sub_pos]; exact inv_lt_one_of_one_lt₀ hγ2_gt
    let M_U : Matrix U U ℝ := 1 + α • (Bᵀ * X * B)
    have hM_U : M_U.PosDef :=
      PosDef.one.add_posSemidef ((posSemidef_transpose_mul_mul B hX.posSemidef).smul hα_pos.le)
    have hMU_mul : M_U * M_U⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM_U.isUnit)
    have hMU_F : M_U * F = Bᵀ * X * A := by
      dsimp only [F, M_U, α]; rw [areFeedbackGain_def, ← Matrix.mul_assoc, hMU_mul, Matrix.one_mul]
    have hreal : Bᵀ * X * Acl = K * F := by
      dsimp only [Acl, K]
      rw [Matrix.mul_sub, ← Matrix.mul_assoc (Bᵀ * X) B F, ← hMU_F]
      dsimp only [M_U, α]
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.one_mul,
        Matrix.smul_mul, Matrix.smul_mul, sub_smul, one_smul]
      abel
    ext i j
    have hij := congrArg Complex.ofReal (congrFun (congrFun hreal i) j)
    simpa [Bℂ, Xℂ, Aclℂ, Kℂ, Fℂ, map_apply, Complex.ofRealHom_eq_coe, conjTranspose_apply,
      RCLike.star_def, Complex.conj_ofReal, Matrix.mul_apply] using hij
  have hAclXB : Aclℂᴴ * Xℂ * Bℂ = Fℂᴴ * Kℂ := by
    have h1 := congrArg conjTranspose hBXAcl
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hXℂ_pos.isHermitian.eq, ← Matrix.mul_assoc, conjTranspose_mul,
      hKℂ_pos.isHermitian.eq] at h1
  obtain ⟨cK, hcK, hK_quad⟩ := exists_pos_complex_quad_lower_bound hK
  open scoped Matrix.Norms.Frobenius in
  let normF : ℝ := ‖Fℂ‖
  let η : ℝ := min (cK * (γ / 2) ^ 2) (εγ * (γ ^ 2 / (2 * (normF + 1))) ^ 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  refine ⟨hAcl_stab, hγ_pos, η, hη_pos, fun z hz ↦ ?_⟩
  have hz_not_spec : z ∉ spectrum ℂ Aclℂ := fun hmem ↦ by
    have hlt := Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hAcl_stab z hmem
    linarith
  let Z : Matrix S S ℂ := z • (1 : Matrix S S ℂ) - Aclℂ
  have hZ_unit : IsUnit Z := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, not_not] at hz_not_spec
    exact hz_not_spec
  have hZ_mul : Z * Z⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hZ_unit)
  have hZ_H_mul : (Z⁻¹)ᴴ * Zᴴ = 1 := by
    have := congrArg conjTranspose hZ_mul; rwa [conjTranspose_mul, conjTranspose_one] at this
  let Rz : Matrix S U ℂ := Z⁻¹ * Bℂ
  have hZR : Z * Rz = Bℂ := by dsimp only [Rz]; rw [← Matrix.mul_assoc, hZ_mul, Matrix.one_mul]
  have hRZH : Rzᴴ * Zᴴ = Bℂᴴ := by
    dsimp only [Rz]; rw [conjTranspose_mul, Matrix.mul_assoc, hZ_H_mul, Matrix.mul_one]
  let Tf : Matrix U U ℂ := transferMatrix Acl B F z
  have hTf_eq : Tf = Fℂ * Rz := by
    dsimp only [Tf, Rz, Fℂ, Aclℂ, Bℂ, Z]; rw [transferMatrix_def, Matrix.mul_assoc]
  have hkyp_Z : Xℂ - Aclℂᴴ * Xℂ * Aclℂ =
      ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) • Xℂ + Aclℂᴴ * Xℂ * Z + Zᴴ * Xℂ * Aclℂ + Zᴴ * Xℂ * Z := by
    have hAclZ : Aclℂ = z • (1 : Matrix S S ℂ) - Z := by dsimp only [Z]; abel
    have hAclZH : Aclℂᴴ = star z • (1 : Matrix S S ℂ) - Zᴴ := by
      rw [hAclZ, conjTranspose_sub, conjTranspose_smul, conjTranspose_one]
    have hzz : (star z * z : ℂ) = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    calc Xℂ - Aclℂᴴ * Xℂ * Aclℂ
        = Xℂ - (star z • (1 : Matrix S S ℂ) - Zᴴ) * Xℂ * (z • (1 : Matrix S S ℂ) - Z) := by
            conv_lhs => rw [hAclZH, hAclZ]
      _ = Xℂ - (star z * z) • Xℂ + star z • (Xℂ * Z) + z • (Zᴴ * Xℂ) - Zᴴ * Xℂ * Z := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.one_mul, Matrix.mul_one, smul_sub, smul_smul]
            rw [mul_comm z (star z)]; abel
      _ = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) • Xℂ + Aclℂᴴ * Xℂ * Z + Zᴴ * Xℂ * Aclℂ + Zᴴ * Xℂ * Z := by
            rw [hzz, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
            conv_rhs => rw [hAclZH, hAclZ]
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.one_mul, Matrix.mul_one]; abel
  have hcomb : (εγ : ℂ) • (1 : Matrix S S ℂ) + Fℂᴴ * Wℂ * Fℂ =
      ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) • Xℂ + Aclℂᴴ * Xℂ * Z + Zᴴ * Xℂ * Aclℂ + Zᴴ * Xℂ * Z :=
    hsteinℂ.symm.trans hkyp_Z
  have hcong := congrArg (fun M : Matrix S S ℂ ↦ Rzᴴ * M * Rz) hcomb
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul] at hcong
  have hTfH : Tfᴴ = Rzᴴ * Fℂᴴ := by rw [hTf_eq, conjTranspose_mul]
  have hterm1 : Rzᴴ * (Fℂᴴ * Wℂ * Fℂ) * Rz = Tfᴴ * Wℂ * Tf := by
    rw [hTfH, hTf_eq]; simp only [Matrix.mul_assoc]
  have hterm2 : Rzᴴ * (Aclℂᴴ * Xℂ * Z) * Rz = Tfᴴ * Kℂ := by
    rw [hTfH]
    calc Rzᴴ * (Aclℂᴴ * Xℂ * Z) * Rz
        = Rzᴴ * (Aclℂᴴ * Xℂ * (Z * Rz)) := by simp only [Matrix.mul_assoc]
      _ = Rzᴴ * (Fℂᴴ * Kℂ) := by rw [hZR, hAclXB]
      _ = Rzᴴ * Fℂᴴ * Kℂ := by rw [Matrix.mul_assoc]
  have hterm3 : Rzᴴ * (Zᴴ * Xℂ * Aclℂ) * Rz = Kℂ * Tf := by
    calc Rzᴴ * (Zᴴ * Xℂ * Aclℂ) * Rz
        = ((Rzᴴ * Zᴴ) * Xℂ * Aclℂ) * Rz := by simp only [Matrix.mul_assoc]
      _ = (Kℂ * Fℂ) * Rz := by rw [hRZH, hBXAcl]
      _ = Kℂ * Tf := by rw [hTf_eq, Matrix.mul_assoc]
  have hterm4 : Rzᴴ * (Zᴴ * Xℂ * Z) * Rz = Bℂᴴ * Xℂ * Bℂ := by
    calc Rzᴴ * (Zᴴ * Xℂ * Z) * Rz
        = ((Rzᴴ * Zᴴ) * Xℂ) * (Z * Rz) := by simp only [Matrix.mul_assoc]
      _ = Bℂᴴ * Xℂ * Bℂ := by rw [hRZH, hZR]
  rw [Matrix.mul_one, hterm1, hterm2, hterm3, hterm4] at hcong
  have hWℂ_eq : Wℂ = 1 + ((γ ^ (-2 : ℤ) : ℝ) : ℂ) • Kℂ := by
    have hW_real : W = 1 + (γ ^ (-2 : ℤ)) • K := by
      dsimp only [W, K]; rw [add_smul, one_smul, smul_sub, smul_smul]
      have hpow : γ ^ (-2 : ℤ) * γ ^ (-2 : ℤ) = γ ^ (-4 : ℤ) := by
        rw [← zpow_add₀ hγ_ne]; norm_num
      rw [hpow, add_sub_assoc]
    ext i j
    have hij := congrArg Complex.ofReal (congrFun (congrFun hW_real i) j)
    simpa [Wℂ, Kℂ, map_apply, Complex.ofRealHom_eq_coe, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, apply_ite] using hij
  have hBXBℂ_eq : Bℂᴴ * Xℂ * Bℂ = ((γ ^ 2 : ℝ) : ℂ) • (1 - Kℂ) := by
    have hBXB_real : Bᵀ * X * B = (γ ^ 2) • (1 - K) := by
      dsimp only [K]; rw [sub_sub_cancel, smul_smul, _root_.zpow_neg, zpow_ofNat,
        mul_inv_cancel₀ (pow_ne_zero 2 hγ_ne), one_smul]
    ext i j
    have hij := congrArg Complex.ofReal (congrFun (congrFun hBXB_real i) j)
    simpa [Bℂ, Xℂ, Kℂ, map_apply, Complex.ofRealHom_eq_coe, conjTranspose_apply,
      RCLike.star_def, Complex.conj_ofReal, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.mul_apply, apply_ite] using hij
  let Lz : Matrix U U ℂ := (γ : ℂ) • (1 : Matrix U U ℂ) - ((γ⁻¹ : ℝ) : ℂ) • Tf
  have hL_id : Lzᴴ * Kℂ * Lz =
      ((γ ^ 2 : ℝ) : ℂ) • Kℂ - Tfᴴ * Kℂ - Kℂ * Tf +
        ((γ ^ (-2 : ℤ) : ℝ) : ℂ) • (Tfᴴ * Kℂ * Tf) := by
    have hLzH : Lzᴴ = (γ : ℂ) • (1 : Matrix U U ℂ) - ((γ⁻¹ : ℝ) : ℂ) • Tfᴴ := by
      dsimp only [Lz]
      rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, conjTranspose_smul]
      simp [RCLike.star_def]
    rw [hLzH]; dsimp only [Lz]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
    rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
    have h1 : (γ : ℂ) * (γ : ℂ) = ((γ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have h2 : (γ : ℂ) * ((γ⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hγ_ne, Complex.ofReal_one]
    have h3 : ((γ⁻¹ : ℝ) : ℂ) * (γ : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hγ_ne, Complex.ofReal_one]
    have h4 : ((γ⁻¹ : ℝ) : ℂ) * ((γ⁻¹ : ℝ) : ℂ) = ((γ ^ (-2 : ℤ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, _root_.zpow_neg, zpow_ofNat, ← mul_inv, sq]
    rw [h1, h2, h3, h4, one_smul, one_smul]; abel
  have h2 : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) • (Rzᴴ * Xℂ * Rz) =
      -(((‖z‖ ^ 2 - 1 : ℝ) : ℂ) • (Rzᴴ * Xℂ * Rz)) := by
    rw [← neg_smul]; congr 1; push_cast; ring
  have hmaster : ((γ ^ 2 : ℝ) : ℂ) • (1 : Matrix U U ℂ) - Tfᴴ * Tf =
      (εγ : ℂ) • (Rzᴴ * Rz) + ((‖z‖ ^ 2 - 1 : ℝ) : ℂ) • (Rzᴴ * Xℂ * Rz) +
        Lzᴴ * Kℂ * Lz := by
    calc ((γ ^ 2 : ℝ) : ℂ) • (1 : Matrix U U ℂ) - Tfᴴ * Tf
        = ((γ ^ 2 : ℝ) : ℂ) • (1 : Matrix U U ℂ) - Tfᴴ * Tf +
            ((εγ : ℂ) • (Rzᴴ * Rz) + Tfᴴ * Wℂ * Tf) -
            (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) • (Rzᴴ * Xℂ * Rz) +
              Tfᴴ * Kℂ + Kℂ * Tf + Bℂᴴ * Xℂ * Bℂ) := by
            rw [hcong]; abel
      _ = (εγ : ℂ) • (Rzᴴ * Rz) + ((‖z‖ ^ 2 - 1 : ℝ) : ℂ) • (Rzᴴ * Xℂ * Rz) +
            Lzᴴ * Kℂ * Lz := by
            rw [hWℂ_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul,
              Matrix.smul_mul, hBXBℂ_eq, smul_sub, h2, hL_id]
            simp only [Matrix.mul_assoc]; abel
  have hHerm : ((((γ ^ 2 - η : ℝ) : ℂ) • (1 : Matrix U U ℂ)) - Tfᴴ * Tf).IsHermitian := by
    refine IsHermitian.sub ?_ (isHermitian_conjTranspose_mul_self Tf)
    ext i j; by_cases hij : i = j <;> simp [conjTranspose_apply, hij, eq_comm]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun u ↦ ?_
  have hreal : star u ⬝ᵥ (((((γ ^ 2 - η : ℝ) : ℂ) • (1 : Matrix U U ℂ)) - Tfᴴ * Tf) *ᵥ u) =
      ((star u ⬝ᵥ (((((γ ^ 2 - η : ℝ) : ℂ) • (1 : Matrix U U ℂ)) - Tfᴴ * Tf) *ᵥ u)).re : ℂ) :=
    Complex.ext rfl (by simpa using hHerm.im_star_dotProduct_mulVec_self u)
  rw [hreal]
  suffices hre_nn :
      0 ≤ (star u ⬝ᵥ (((((γ ^ 2 - η : ℝ) : ℂ) • (1 : Matrix U U ℂ)) - Tfᴴ * Tf) *ᵥ u)).re by
    exact_mod_cast hre_nn
  have hsplit : (((γ ^ 2 - η : ℝ) : ℂ) • (1 : Matrix U U ℂ)) - Tfᴴ * Tf =
      (((γ ^ 2 : ℝ) : ℂ) • (1 : Matrix U U ℂ) - Tfᴴ * Tf) - (η : ℂ) • 1 := by
    rw [Complex.ofReal_sub, sub_smul]; abel
  rw [hsplit, hmaster, sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg,
    add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, Complex.add_re, Complex.add_re,
    smul_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_smul, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have ht1 : (star u ⬝ᵥ ((Rzᴴ * Rz) *ᵥ u)).re = (star (Rz *ᵥ u) ⬝ᵥ (Rz *ᵥ u)).re := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
  have ht2 : (star u ⬝ᵥ ((Rzᴴ * Xℂ * Rz) *ᵥ u)).re =
      (star (Rz *ᵥ u) ⬝ᵥ (Xℂ *ᵥ (Rz *ᵥ u))).re := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_conjTranspose, star_star]
  have ht3 : (star u ⬝ᵥ ((Lzᴴ * Kℂ * Lz) *ᵥ u)).re =
      (star (Lz *ᵥ u) ⬝ᵥ (Kℂ *ᵥ (Lz *ᵥ u))).re := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_conjTranspose, star_star]
  rw [ht1, ht2, ht3]
  have hterm2_nn : 0 ≤ (‖z‖ ^ 2 - 1) * (star (Rz *ᵥ u) ⬝ᵥ (Xℂ *ᵥ (Rz *ᵥ u))).re :=
    mul_nonneg (by nlinarith [norm_nonneg z])
      (by simpa using (Complex.le_def.mp (hXℂ_pos.posSemidef.dotProduct_mulVec_nonneg (Rz *ᵥ u))).1)
  have hRz_nn : 0 ≤ (star (Rz *ᵥ u) ⬝ᵥ (Rz *ᵥ u)).re := by
    have h1 :=
      (posSemidef_conjTranspose_mul_mul_complex Rz PosSemidef.one).dotProduct_mulVec_nonneg u
    simpa [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star] using
      (Complex.le_def.mp h1).1
  have hLz_nn : 0 ≤ (star (Lz *ᵥ u) ⬝ᵥ (Kℂ *ᵥ (Lz *ᵥ u))).re := by
    simpa using (Complex.le_def.mp (hKℂ_pos.posSemidef.dotProduct_mulVec_nonneg (Lz *ᵥ u))).1
  have hnorm_sq_U : ∀ v : U → ℂ, ‖WithLp.toLp 2 v‖ ^ 2 = (star v ⬝ᵥ v).re := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, sq]
  have hnorm_sq_S : ∀ v : S → ℂ, ‖WithLp.toLp 2 v‖ ^ 2 = (star v ⬝ᵥ v).re := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, sq]
  by_cases hsmall : ‖WithLp.toLp 2 (Tf *ᵥ u)‖ ≤ (γ ^ 2 / 2) * ‖WithLp.toLp 2 u‖
  · have hLz_norm : (γ / 2) * ‖WithLp.toLp 2 u‖ ≤ ‖WithLp.toLp 2 (Lz *ᵥ u)‖ := by
      have hLz_vec : WithLp.toLp 2 (Lz *ᵥ u) =
          γ • WithLp.toLp 2 u - γ⁻¹ • WithLp.toLp 2 (Tf *ᵥ u) := by
        ext i; simp [Lz, sub_mulVec, smul_mulVec]
      calc (γ / 2) * ‖WithLp.toLp 2 u‖
          = γ * ‖WithLp.toLp 2 u‖ - γ⁻¹ * ((γ ^ 2 / 2) * ‖WithLp.toLp 2 u‖) := by
              field_simp [hγ_ne]; ring
        _ ≤ ‖γ • WithLp.toLp 2 u‖ - ‖γ⁻¹ • WithLp.toLp 2 (Tf *ᵥ u)‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hγ_pos.le,
                Real.norm_of_nonneg (inv_nonneg.mpr hγ_pos.le)]; gcongr
        _ ≤ ‖γ • WithLp.toLp 2 u - γ⁻¹ • WithLp.toLp 2 (Tf *ᵥ u)‖ := norm_sub_norm_le _ _
        _ = ‖WithLp.toLp 2 (Lz *ᵥ u)‖ := by rw [hLz_vec]
    have hLz_sq : (γ / 2) ^ 2 * (star u ⬝ᵥ u).re ≤ (star (Lz *ᵥ u) ⬝ᵥ (Lz *ᵥ u)).re := by
      rw [← hnorm_sq_U u, ← hnorm_sq_U (Lz *ᵥ u), ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hLz_norm 2
    have hK_low := hK_quad (Lz *ᵥ u)
    have hη_le : η ≤ cK * (γ / 2) ^ 2 := min_le_left _ _
    nlinarith [sq_nonneg (γ / 2), hnorm_sq_U u]
  · push Not at hsmall
    open scoped Matrix.Norms.Frobenius in
    have hTf_le : ‖WithLp.toLp 2 (Tf *ᵥ u)‖ ≤ (normF + 1) * ‖WithLp.toLp 2 (Rz *ᵥ u)‖ := by
      rw [show WithLp.toLp 2 (Tf *ᵥ u) = WithLp.toLp 2 (Fℂ *ᵥ (Rz *ᵥ u)) by
        rw [hTf_eq, mulVec_mulVec]]
      have h1 : ‖WithLp.toLp 2 (Fℂ *ᵥ (Rz *ᵥ u))‖ ≤ ‖Fℂ‖ * ‖WithLp.toLp 2 (Rz *ᵥ u)‖ := by
        have hrep : Fℂ * replicateCol Unit (Rz *ᵥ u) =
            replicateCol Unit (Fℂ *ᵥ (Rz *ᵥ u)) := by
          ext i _
          simp only [mulVec, dotProduct, Matrix.mul_apply, replicateCol_apply, Finset.mul_sum]
        rw [← frobenius_norm_replicateCol (ι := Unit) (Fℂ *ᵥ (Rz *ᵥ u)),
          ← frobenius_norm_replicateCol (ι := Unit) (Rz *ᵥ u), ← hrep]
        exact frobenius_norm_mul Fℂ (replicateCol Unit (Rz *ᵥ u))
      exact h1.trans (by nlinarith [norm_nonneg (WithLp.toLp 2 (Rz *ᵥ u))])
    have hF1_pos : 0 < normF + 1 := by have : 0 ≤ normF := norm_nonneg _; linarith
    have hRz_norm : (γ ^ 2 / (2 * (normF + 1))) * ‖WithLp.toLp 2 u‖ ≤
        ‖WithLp.toLp 2 (Rz *ᵥ u)‖ := by
      have hhalf : γ ^ 2 * ‖WithLp.toLp 2 u‖ ≤ 2 * ‖WithLp.toLp 2 (Tf *ᵥ u)‖ := by linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
    have hRz_sq : (γ ^ 2 / (2 * (normF + 1))) ^ 2 * (star u ⬝ᵥ u).re ≤
        (star (Rz *ᵥ u) ⬝ᵥ (Rz *ᵥ u)).re := by
      rw [← hnorm_sq_U u, ← hnorm_sq_S (Rz *ᵥ u), ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hRz_norm 2
    have hη_le : η ≤ εγ * (γ ^ 2 / (2 * (normF + 1))) ^ 2 := min_le_right _ _
    nlinarith [hnorm_sq_U u]

private lemma hinfNorm_lt_of_isStrictlyBoundedRealBy
    {S U Y : Type*} [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U] [Fintype Y]
    {A : Matrix S S ℝ} {B : Matrix S U ℝ} {C : Matrix Y S ℝ} {γ : ℝ}
    (hsbr : IsStrictlyBoundedRealBy A B C γ) :
    hinfNorm A B C < γ := by
  obtain ⟨-, hγ, η, hη, hmat⟩ := hsbr
  let r₀ : ℝ := Real.sqrt (max 0 (γ ^ 2 - η))
  have hr₀_nn : 0 ≤ r₀ := Real.sqrt_nonneg _
  have hr₀_lt : r₀ < γ := by
    rw [Real.sqrt_lt' hγ]; exact max_lt (sq_pos_of_pos hγ) (by linarith)
  have hbound : ∀ z : ℂ, 1 ≤ ‖z‖ → maxSingularValue (transferMatrix A B C z) ≤ r₀ := by
    intro z hz
    rw [maxSingularValue_def, ContinuousLinearMap.opNorm_le_iff hr₀_nn]
    intro u
    let T := transferMatrix A B C z
    have hquad : 0 ≤ (star u.ofLp ⬝ᵥ
        (((((γ ^ 2 - η : ℝ) : ℂ) • (1 : Matrix U U ℂ)) - Tᴴ * T) *ᵥ u.ofLp)).re := by
      simpa using (Complex.le_def.mp ((hmat z hz).dotProduct_mulVec_nonneg u.ofLp)).1
    have hnorm_u : (star u.ofLp ⬝ᵥ u.ofLp).re = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, sq]
    have hnorm_Tu : (star (T *ᵥ u.ofLp) ⬝ᵥ (T *ᵥ u.ofLp)).re = ‖T.toEuclideanLin u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, sq,
        Matrix.toEuclideanLin]
    rw [sub_mulVec, dotProduct_sub, Complex.sub_re, smul_mulVec, dotProduct_smul,
      one_mulVec, smul_eq_mul, Complex.re_ofReal_mul, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_conjTranspose, star_star, hnorm_u, hnorm_Tu] at hquad
    have hsq_le : ‖T.toEuclideanLin u‖ ^ 2 ≤ (r₀ * ‖u‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_max_left _ _)]
      nlinarith [le_max_right (0 : ℝ) (γ ^ 2 - η), sq_nonneg ‖u‖]
    exact le_of_sq_le_sq hsq_le (mul_nonneg hr₀_nn (norm_nonneg u))
  have hne :
      { r : ℝ | ∃ z : ℂ, 1 < ‖z‖ ∧ r = maxSingularValue (transferMatrix A B C z) }.Nonempty :=
    ⟨maxSingularValue (transferMatrix A B C 2), 2, by norm_num, rfl⟩
  rw [hinfNorm_def]
  exact (csSup_le hne (by rintro _ ⟨z, hz, rfl⟩; exact hbound z hz.le)).trans_lt hr₀_lt

/-- **Lemma 4** (Section IV, stability and $\mathcal{H}_\infty$ gain
bound): for any solution $X > 0$ of Eq. (22) satisfying $B^\top X B < \gamma^2 I$ and feedback gain
$F$ in Eq. (23), the closed-loop matrix $A - B F$ is Schur stable and its transfer matrix satisfies
`IsStrictlyBoundedRealBy (A - B * F) B F γ` and $\|T_F\|_{\mathcal{H}_\infty} < \gamma$. -/
theorem lemma4_schur_and_hinf_of_are
    {S U : Type*} [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
    {A : Matrix S S ℝ} {B : Matrix S U ℝ} {γ εγ : ℝ} {X : Matrix S S ℝ}
    (hare : IsAreSolution A B γ εγ X) :
    let F := areFeedbackGain A B X γ
    Matrix.IsSchurStable (A - B * F) ∧
      IsStrictlyBoundedRealBy (A - B * F) B F γ ∧
      hinfNorm (A - B * F) B F < γ :=
  ⟨isSchurStable_are_closedLoop hare, isStrictlyBoundedRealBy_are_closedLoop hare,
    hinfNorm_lt_of_isStrictlyBoundedRealBy (isStrictlyBoundedRealBy_are_closedLoop hare)⟩

end AreClosedLoopProperties

/-! ### 3. Existence of stabilizing ARE solutions under Assumption (A) -/

section AreExistence

private lemma riccatiStep_eq_are_rhs {S U : Type*} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] (A : Matrix S S ℝ) (B : Matrix S U ℝ)
    {γ ε : ℝ} (hγ : 1 < γ) {X : Matrix S S ℝ} (hX : X.PosDef) :
    Matrix.riccatiStep A B (ε • (1 : Matrix S S ℝ))
        (((1 - γ ^ (-2 : ℤ))⁻¹) • (1 : Matrix U U ℝ)) X =
      Aᵀ * X * ((1 : Matrix S S ℝ) + (1 - γ ^ (-2 : ℤ)) • (B * Bᵀ * X))⁻¹ * A +
        ε • (1 : Matrix S S ℝ) := by
  have hγ2_gt : 1 < γ ^ 2 := by nlinarith
  let α : ℝ := 1 - γ ^ (-2 : ℤ)
  have hα_pos : 0 < α := by
    dsimp only [α]; rw [_root_.zpow_neg, zpow_ofNat, sub_pos]; exact inv_lt_one_of_one_lt₀ hγ2_gt
  have hα_ne : α ≠ 0 := hα_pos.ne'
  let M_U : Matrix U U ℝ := 1 + α • (Bᵀ * X * B)
  have hMU_pos : M_U.PosDef :=
    PosDef.one.add_posSemidef ((posSemidef_transpose_mul_mul B hX.posSemidef).smul hα_pos.le)
  have hMU_mul : M_U * M_U⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hMU_pos.isUnit)
  have hhess : Matrix.lqrControlHessian B ((α⁻¹) • (1 : Matrix U U ℝ)) X = (α⁻¹) • M_U := by
    rw [Matrix.lqrControlHessian_def]; dsimp only [M_U]
    rw [smul_add, smul_smul, inv_mul_cancel₀ hα_ne, one_smul]
  have hinv : (Matrix.lqrControlHessian B ((α⁻¹) • (1 : Matrix U U ℝ)) X)⁻¹ = α • M_U⁻¹ := by
    rw [hhess]; refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hα_ne, one_smul, hMU_mul]
  rw [Matrix.riccatiStep_def, hinv, add_comm (ε • (1 : Matrix S S ℝ)),
    pushThrough_one_add_smul_inv B hX hα_pos, Matrix.mul_sub (Aᵀ * X), Matrix.mul_one,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    add_sub_right_comm]
  simp only [Matrix.mul_assoc, M_U]

private lemma isUnit_of_spectrum_norm_eq_one {S : Type*} [Fintype S] [DecidableEq S]
    {A : Matrix S S ℝ} (hspec : ∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), ‖μ‖ = 1) :
    IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  have h0_mem : (0 : ℂ) ∈ spectrum ℂ (A.map Complex.ofRealHom) := by
    rw [spectrum.mem_iff, map_zero, zero_sub, Matrix.isUnit_iff_isUnit_det, Matrix.det_neg]
    intro hunit
    have hneg : IsUnit (A.map Complex.ofRealHom).det := isUnit_of_mul_isUnit_right hunit
    change IsUnit (Complex.ofRealHom.mapMatrix A).det at hneg
    rw [← Complex.ofRealHom.map_det, hdet, map_zero] at hneg
    exact not_isUnit_zero hneg
  have h0 := hspec 0 h0_mem; simp at h0

private lemma spectrum_inv_norm_eq_one {S : Type*} [Fintype S] [DecidableEq S]
    {A : Matrix S S ℝ} (hspec : ∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), ‖μ‖ = 1) :
    ∀ μ ∈ spectrum ℂ (A⁻¹.map Complex.ofRealHom), ‖μ‖ = 1 := by
  have hA_mul : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_of_spectrum_norm_eq_one hspec))
  intro μ hμ
  obtain ⟨v, hv_ne, hAv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  let Aℂ : Matrix S S ℂ := A.map Complex.ofRealHom
  have hAℂ_inv : Aℂ * (A⁻¹.map Complex.ofRealHom) = 1 := by
    ext i j
    have hij : ((∑ k, A i k * A⁻¹ k j : ℝ) : ℂ) = ((if i = j then (1 : ℝ) else 0 : ℝ) : ℂ) := by
      simpa only [Matrix.mul_apply, Matrix.one_apply] using
        congrArg Complex.ofReal (congrFun (congrFun hA_mul i) j)
    simpa [Aℂ, map_apply, Complex.ofRealHom_eq_coe, Matrix.one_apply, Matrix.mul_apply,
      apply_ite] using hij
  have hv_eq : v = μ • (Aℂ *ᵥ v) := by
    calc v = (Aℂ * (A⁻¹.map Complex.ofRealHom)) *ᵥ v := by rw [hAℂ_inv, one_mulVec]
      _ = Aℂ *ᵥ ((A⁻¹.map Complex.ofRealHom) *ᵥ v) := by rw [mulVec_mulVec]
      _ = μ • (Aℂ *ᵥ v) := by rw [hAv, mulVec_smul]
  have hμ_ne : μ ≠ 0 := fun h0 ↦ hv_ne (by rw [hv_eq, h0, zero_smul])
  have hAv_eig : Aℂ *ᵥ v = μ⁻¹ • v := by
    calc Aℂ *ᵥ v = μ⁻¹ • (μ • (Aℂ *ᵥ v)) := by rw [smul_smul, inv_mul_cancel₀ hμ_ne, one_smul]
      _ = μ⁻¹ • v := by rw [← hv_eq]
  have hnorm_inv : ‖μ⁻¹‖ = 1 :=
    hspec μ⁻¹ (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, hAv_eig⟩)
  rw [norm_inv] at hnorm_inv; exact inv_eq_one.mp hnorm_inv

private lemma spectrum_transpose_norm_eq_one {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} (hspec : ∀ μ ∈ spectrum ℂ (M.map Complex.ofRealHom), ‖μ‖ = 1) :
    ∀ μ ∈ spectrum ℂ (Mᵀ.map Complex.ofRealHom), ‖μ‖ = 1 := by
  intro μ hμ; apply hspec μ
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det] at hμ ⊢
  have htr : (μ • (1 : Matrix S S ℂ) - Mᵀ.map Complex.ofRealHom)ᵀ =
      μ • (1 : Matrix S S ℂ) - M.map Complex.ofRealHom := by
    ext i j; simp [Matrix.one_apply, eq_comm]
  rw [Algebra.algebraMap_eq_smul_one, ← Matrix.det_transpose, htr] at hμ
  rwa [Algebra.algebraMap_eq_smul_one]

private lemma spectrum_pow_norm_eq_one {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} (hspec : ∀ μ ∈ spectrum ℂ (M.map Complex.ofRealHom), ‖μ‖ = 1)
    {m : ℕ} (hm : 1 ≤ m) :
    ∀ μ ∈ spectrum ℂ ((M ^ m).map Complex.ofRealHom), ‖μ‖ = 1 := by
  intro μ hμ
  let Mℂ : Matrix S S ℂ := M.map Complex.ofRealHom
  have hpow_map : (M ^ m).map Complex.ofRealHom = Mℂ ^ m := by
    simpa [Mℂ] using map_pow Complex.ofRealHom.mapMatrix M m
  rw [hpow_map] at hμ
  let p : Polynomial ℂ := Polynomial.X ^ m - Polynomial.C μ
  have hp_splits : p.Splits := IsAlgClosed.splits p
  have hp_hms := hp_splits.eq_prod_roots_of_monic (Polynomial.monic_X_pow_sub_C μ (by omega))
  rcases hroots : p.roots with ⟨l⟩
  rw [hroots] at hp_hms
  change p =
    (Multiset.map (fun x : ℂ ↦ Polynomial.X - Polynomial.C x) (l : Multiset ℂ)).prod at hp_hms
  rw [Multiset.map_coe, Multiset.prod_coe] at hp_hms
  have haeval : Polynomial.aeval Mℂ p = Mℂ ^ m - μ • (1 : Matrix S S ℂ) := by
    simp [p, Algebra.algebraMap_eq_smul_one]
  have hp_aeval_prod : Polynomial.aeval Mℂ p =
      (l.map fun a ↦ Mℂ - a • (1 : Matrix S S ℂ)).prod := by
    conv_lhs => rw [hp_hms]
    rw [map_list_prod, List.map_map]
    exact congrArg List.prod
      (List.map_congr_left fun a _ ↦ by simp [Algebra.algebraMap_eq_smul_one])
  have hnot_unit : ¬ IsUnit (Mℂ ^ m - μ • (1 : Matrix S S ℂ)) := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ
    exact fun hunit ↦ hμ (by simpa [neg_sub] using hunit.neg)
  rw [← haeval, hp_aeval_prod] at hnot_unit
  have hex_not_unit : ∃ a ∈ (l : Multiset ℂ), ¬ IsUnit (Mℂ - a • (1 : Matrix S S ℂ)) := by
    by_contra! hall
    have hprod_unit : ∀ xs : List (Matrix S S ℂ), (∀ B ∈ xs, IsUnit B) → IsUnit xs.prod := by
      intro xs; induction xs with
      | nil => intro _; exact isUnit_one
      | cons B tl ih =>
        intro hB; rw [List.prod_cons]
        exact (hB B List.mem_cons_self).mul (ih fun C hC ↦ hB C (List.mem_cons_of_mem _ hC))
    exact hnot_unit (hprod_unit _ fun B hB ↦ by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hB
      exact hall a (Multiset.mem_coe.mpr ha))
  obtain ⟨a, ha_root, ha_not_unit⟩ := hex_not_unit
  have ha_mem : a ∈ spectrum ℂ Mℂ := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    exact fun hunit ↦ ha_not_unit (by simpa [neg_sub] using hunit.neg)
  have ha_eval : Polynomial.eval a p = 0 :=
    Polynomial.isRoot_of_mem_roots (hroots ▸ ha_root)
  simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at ha_eval
  rw [← ha_eval, norm_pow, hspec a ha_mem, one_pow]

private lemma coeff_bounds_of_unit_circle_roots (s : Multiset ℂ)
    (hs : ∀ a ∈ s, ‖a‖ = 1) :
    let P : Polynomial ℂ := (s.map fun a ↦ Polynomial.X - Polynomial.C a).prod
    ‖P.coeff 0‖ = 1 ∧ ∀ k : ℕ, ‖P.coeff k‖ ≤ (Nat.choose s.card k : ℝ) := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one, ↓reduceIte, norm_one,
      Multiset.card_zero, true_and]
    intro k; cases k <;> simp
  | @cons a t ih =>
    have ha : ‖a‖ = 1 := hs a (Multiset.mem_cons_self a t)
    obtain ⟨ih0, ihk⟩ := ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
    let Q : Polynomial ℂ := (t.map fun b ↦ Polynomial.X - Polynomial.C b).prod
    have hP_eq : ((a ::ₘ t).map fun b ↦ Polynomial.X - Polynomial.C b).prod =
        (Polynomial.X - Polynomial.C a) * Q := by simp [Q]
    simp only [hP_eq, Multiset.card_cons]
    refine ⟨?_, ?_⟩
    · simp [Polynomial.coeff_zero_eq_eval_zero, ha]
      simpa [Polynomial.coeff_zero_eq_eval_zero] using ih0
    · intro k; cases k with
      | zero =>
        simp only [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, zero_sub, Nat.choose_zero_right, Nat.cast_one]
        rw [norm_mul, norm_neg, ha, one_mul]
        simpa [Polynomial.coeff_zero_eq_eval_zero] using ih0.le
      | succ k =>
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
        calc ‖Q.coeff k - a * Q.coeff (k + 1)‖
            ≤ ‖Q.coeff k‖ + ‖a * Q.coeff (k + 1)‖ := norm_sub_le _ _
          _ = ‖Q.coeff k‖ + ‖Q.coeff (k + 1)‖ := by rw [norm_mul, ha, one_mul]
          _ ≤ (Nat.choose t.card k : ℝ) + (Nat.choose t.card (k + 1) : ℝ) :=
              add_le_add (ihk k) (ihk (k + 1))
          _ = (Nat.choose (t.card + 1) (k + 1) : ℝ) := by rw [Nat.choose_succ_succ, Nat.cast_add]

private lemma exists_pow_mulVec_lower_bound_of_unit_circle
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {B_mat : Matrix S S ℝ} (hspec : ∀ μ ∈ spectrum ℂ (B_mat.map Complex.ofRealHom), ‖μ‖ = 1)
    {m : ℕ} (hm : 1 ≤ m) (v : S → ℝ) :
    ∃ k ∈ Finset.Icc 1 (Fintype.card S),
      (v ⬝ᵥ v) / ((2 : ℝ) ^ Fintype.card S) ^ 2 ≤
        ((B_mat ^ (k * m)) *ᵥ v) ⬝ᵥ ((B_mat ^ (k * m)) *ᵥ v) := by
  let n : ℕ := Fintype.card S
  have hn_pos : 0 < n := Fintype.card_pos
  let M : Matrix S S ℝ := B_mat ^ m
  let p : Polynomial ℝ := M.charpoly
  let pℂ : Polynomial ℂ := p.map Complex.ofRealHom
  have hp_deg : p.natDegree = n := Matrix.charpoly_natDegree_eq_dim M
  have hpℂ_splits : pℂ.Splits := IsAlgClosed.splits pℂ
  have hpℂ_prod : pℂ = (pℂ.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod :=
    hpℂ_splits.eq_prod_roots_of_monic ((Matrix.charpoly_monic M).map Complex.ofRealHom)
  have hroots_card : pℂ.roots.card = n := by
    rw [← hpℂ_splits.natDegree_eq_card_roots, Polynomial.natDegree_map, hp_deg]
  have hroots_norm : ∀ a ∈ pℂ.roots, ‖a‖ = 1 := by
    intro a ha
    have ha_mem : a ∈ spectrum ℂ (M.map Complex.ofRealHom) := by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
      have hchar_map : (M.map Complex.ofRealHom).charpoly = pℂ := by
        simpa [pℂ, p] using Matrix.charpoly_map M Complex.ofRealHom
      rw [hchar_map]; exact Polynomial.isRoot_of_mem_roots ha
    exact spectrum_pow_norm_eq_one hspec hm a ha_mem
  obtain ⟨hc0_norm, hck_norm⟩ := coeff_bounds_of_unit_circle_roots pℂ.roots hroots_norm
  rw [← hpℂ_prod] at hc0_norm hck_norm
  have hc0_abs : |p.coeff 0| = 1 := by
    have h0 : ‖(p.coeff 0 : ℂ)‖ = 1 := by simpa [pℂ] using hc0_norm
    rwa [Complex.norm_real, Real.norm_eq_abs] at h0
  have hck_abs : ∀ k : ℕ, |p.coeff k| ≤ (Nat.choose n k : ℝ) := fun k ↦ by
    have hk : ‖(p.coeff k : ℂ)‖ ≤ (Nat.choose pℂ.roots.card k : ℝ) := by simpa [pℂ] using hck_norm k
    rwa [Complex.norm_real, Real.norm_eq_abs, hroots_card] at hk
  have hch_expand : (∑ k ∈ Finset.range (n + 1), p.coeff k • (M ^ k)) = 0 := by
    rw [← hp_deg, ← Polynomial.aeval_eq_sum_range]; exact Matrix.aeval_self_charpoly M
  rw [Finset.sum_range_succ', pow_zero] at hch_expand
  have hshift :
      (∑ k ∈ Finset.range n, p.coeff (k + 1) • (M ^ (k + 1))) =
        ∑ k ∈ Finset.Icc 1 n, p.coeff k • (M ^ k) := by
    refine Finset.sum_nbij' (fun k ↦ k + 1) (fun k ↦ k - 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
      (fun _ _ ↦ by omega) (fun k hk ↦ by have := Finset.mem_Icc.mp hk; omega) (fun _ _ ↦ rfl)
  rw [hshift] at hch_expand
  have hv_eq : p.coeff 0 • v = -(∑ k ∈ Finset.Icc 1 n, p.coeff k • ((M ^ k) *ᵥ v)) := by
    have h1 := congrArg (fun A : Matrix S S ℝ ↦ A *ᵥ v) (eq_neg_of_add_eq_zero_right hch_expand)
    simpa [smul_mulVec, one_mulVec, neg_mulVec, Matrix.sum_mulVec] using h1
  let normV : ℝ := ‖WithLp.toLp 2 v‖
  have hnorm_sq : ∀ w : S → ℝ, ‖WithLp.toLp 2 w‖ ^ 2 = w ⬝ᵥ w := fun w ↦ by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 w)
  have hnorm_lhs : ‖WithLp.toLp 2 (p.coeff 0 • v)‖ = normV := by
    rw [show WithLp.toLp 2 (p.coeff 0 • v) = p.coeff 0 • WithLp.toLp 2 v from rfl,
      norm_smul, Real.norm_eq_abs, hc0_abs, one_mul]
  have hnorm_rhs : normV ≤
      ∑ k ∈ Finset.Icc 1 n, (Nat.choose n k : ℝ) * ‖WithLp.toLp 2 ((M ^ k) *ᵥ v)‖ := by
    rw [← hnorm_lhs, hv_eq]
    have hneg : WithLp.toLp 2 (-(∑ k ∈ Finset.Icc 1 n, p.coeff k • ((M ^ k) *ᵥ v))) =
        -(∑ k ∈ Finset.Icc 1 n, p.coeff k • WithLp.toLp 2 ((M ^ k) *ᵥ v)) := by
      ext i; simp [Finset.sum_apply]
    rw [hneg, norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hck_abs k) (norm_nonneg _)
  by_contra! hall
  have hlt_each : ∀ k ∈ Finset.Icc 1 n,
      ‖WithLp.toLp 2 ((M ^ k) *ᵥ v)‖ < normV / (2 : ℝ) ^ n := by
    intro k hk
    have hpow_eq : M ^ k = B_mat ^ (k * m) := by dsimp only [M]; rw [← pow_mul, mul_comm]
    have hlt_sq := hall k hk
    rw [← hpow_eq, ← hnorm_sq, ← hnorm_sq v, ← div_pow] at hlt_sq
    by_contra! hge
    have hsq_ge : (normV / (2 : ℝ) ^ n) ^ 2 ≤ ‖WithLp.toLp 2 ((M ^ k) *ᵥ v)‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hge 2
    linarith
  have hsum_choose : (∑ k ∈ Finset.Icc 1 n, (Nat.choose n k : ℝ)) ≤ (2 : ℝ) ^ n := by
    have hfull : (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ)) = (2 : ℝ) ^ n := by
      exact_mod_cast Nat.sum_range_choose n
    rw [Finset.sum_range_succ'] at hfull
    have hshift_c :
        (∑ k ∈ Finset.range n, (Nat.choose n (k + 1) : ℝ)) =
          ∑ k ∈ Finset.Icc 1 n, (Nat.choose n k : ℝ) := by
      refine Finset.sum_nbij' (fun k ↦ k + 1) (fun k ↦ k - 1)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
        (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
        (fun _ _ ↦ by omega) (fun k hk ↦ by have := Finset.mem_Icc.mp hk; omega) (fun _ _ ↦ rfl)
    rw [hshift_c] at hfull
    have h0 : (0 : ℝ) ≤ (Nat.choose n 0 : ℝ) := Nat.cast_nonneg _
    linarith
  have hsum_strict :
      (∑ k ∈ Finset.Icc 1 n, (Nat.choose n k : ℝ) * ‖WithLp.toLp 2 ((M ^ k) *ᵥ v)‖) <
        (∑ k ∈ Finset.Icc 1 n, (Nat.choose n k : ℝ) * (normV / (2 : ℝ) ^ n)) := by
    refine Finset.sum_lt_sum (fun k hk ↦ mul_le_mul_of_nonneg_left (hlt_each k hk).le
      (Nat.cast_nonneg _)) ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hn_pos⟩, ?_⟩
    exact mul_lt_mul_of_pos_left (hlt_each 1 (Finset.mem_Icc.mpr ⟨le_refl 1, hn_pos⟩))
      (by simp [hn_pos])
  rw [← Finset.sum_mul] at hsum_strict
  have hle_normV :
      (∑ k ∈ Finset.Icc 1 n, (Nat.choose n k : ℝ)) * (normV / (2 : ℝ) ^ n) ≤ normV :=
    (mul_le_mul_of_nonneg_right hsum_choose (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  linarith

private lemma sum_pow_mulVec_lower_bound_of_unit_circle
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {B_mat : Matrix S S ℝ} (hspec : ∀ μ ∈ spectrum ℂ (B_mat.map Complex.ofRealHom), ‖μ‖ = 1)
    (s : ℕ) (v : S → ℝ) :
    let n : ℕ := Fintype.card S
    ((s : ℝ) / (n : ℝ)) * ((v ⬝ᵥ v) / ((2 : ℝ) ^ n) ^ 2) ≤
      ∑ t ∈ Finset.Icc 1 (n * s), ((B_mat ^ t) *ᵥ v) ⬝ᵥ ((B_mat ^ t) *ᵥ v) := by
  intro n
  have hn_pos : 0 < n := Fintype.card_pos
  have hex : ∀ m ∈ Finset.Icc 1 s, ∃ k ∈ Finset.Icc 1 n,
      (v ⬝ᵥ v) / ((2 : ℝ) ^ n) ^ 2 ≤
        ((B_mat ^ (k * m)) *ᵥ v) ⬝ᵥ ((B_mat ^ (k * m)) *ᵥ v) := fun m hm ↦
    exists_pow_mulVec_lower_bound_of_unit_circle hspec (Finset.mem_Icc.mp hm).1 v
  choose k_fn hk_mem hk_bound using hex
  let I_s : Finset ℕ := Finset.Icc 1 s
  let f : ℕ → ℕ := fun m ↦ if hm : m ∈ I_s then k_fn m hm * m else 0
  have hf_eq : ∀ {m : ℕ} (hm : m ∈ I_s), f m = k_fn m hm * m := fun hm ↦ by
    dsimp only [f]; split_ifs; rfl
  let Img : Finset ℕ := I_s.image f
  have hImg_sub : Img ⊆ Finset.Icc 1 (n * s) := by
    intro t ht; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ht; rw [hf_eq hm]
    obtain ⟨hm1, hms⟩ := Finset.mem_Icc.mp hm
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp (hk_mem m hm)
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hk1 hm1, Nat.mul_le_mul hkn hms⟩
  have hcard_bound : s ≤ n * Img.card := by
    have hpart : I_s.card = ∑ t ∈ Img, (I_s.filter fun m ↦ f m = t).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext m; simp only [Finset.mem_biUnion, Finset.mem_filter, Img, Finset.mem_image]
        exact ⟨fun hm ↦ ⟨f m, ⟨m, hm, rfl⟩, hm, rfl⟩, fun ⟨_, _, hm, _⟩ ↦ hm⟩
      · intro t₁ _ t₂ _ hne
        exact Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦
          hne ((Finset.mem_filter.mp hm₁).2.symm.trans (Finset.mem_filter.mp hm₂).2)
    have hfiber : ∀ t ∈ Img, (I_s.filter fun m ↦ f m = t).card ≤ n := by
      intro t _
      let g : ℕ → ℕ := fun m ↦ if hm : m ∈ I_s then k_fn m hm else 0
      have hg_eq : ∀ {m : ℕ} (hm : m ∈ I_s), g m = k_fn m hm := fun hm ↦ by
        dsimp only [g]; split_ifs; rfl
      have hg_inj : Set.InjOn g (I_s.filter fun m ↦ f m = t) := by
        intro m₁ hm₁ m₂ hm₂ hgeq
        obtain ⟨hm₁I, hf₁⟩ := Finset.mem_filter.mp hm₁
        obtain ⟨hm₂I, hf₂⟩ := Finset.mem_filter.mp hm₂
        rw [hg_eq hm₁I, hg_eq hm₂I] at hgeq; rw [hf_eq hm₁I] at hf₁; rw [hf_eq hm₂I] at hf₂
        have hk1_pos : 0 < k_fn m₁ hm₁I := (Finset.mem_Icc.mp (hk_mem m₁ hm₁I)).1
        exact Nat.eq_of_mul_eq_mul_left hk1_pos (hf₁.trans (hf₂.symm.trans (by rw [hgeq])))
      have hg_sub : (I_s.filter fun m ↦ f m = t).image g ⊆ Finset.Icc 1 n := by
        intro k hk; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
        have hmI := (Finset.mem_filter.mp hm).1; rw [hg_eq hmI]; exact hk_mem m hmI
      calc (I_s.filter fun m ↦ f m = t).card
          = ((I_s.filter fun m ↦ f m = t).image g).card := (Finset.card_image_of_injOn hg_inj).symm
        _ ≤ (Finset.Icc 1 n).card := Finset.card_le_card hg_sub
        _ = n := by simp
    calc s = I_s.card := by simp [I_s]
      _ = ∑ t ∈ Img, (I_s.filter fun m ↦ f m = t).card := hpart
      _ ≤ ∑ _t ∈ Img, n := Finset.sum_le_sum hfiber
      _ = n * Img.card := by simp [mul_comm]
  have hImg_each : ∀ t ∈ Img,
      (v ⬝ᵥ v) / ((2 : ℝ) ^ n) ^ 2 ≤ ((B_mat ^ t) *ᵥ v) ⬝ᵥ ((B_mat ^ t) *ᵥ v) := by
    intro t ht; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ht; rw [hf_eq hm]; exact hk_bound m hm
  have hsum_ge :
      (Img.card : ℝ) * ((v ⬝ᵥ v) / ((2 : ℝ) ^ n) ^ 2) ≤
        ∑ t ∈ Finset.Icc 1 (n * s), ((B_mat ^ t) *ᵥ v) ⬝ᵥ ((B_mat ^ t) *ᵥ v) := by
    calc (Img.card : ℝ) * ((v ⬝ᵥ v) / ((2 : ℝ) ^ n) ^ 2)
        = ∑ _t ∈ Img, (v ⬝ᵥ v) / ((2 : ℝ) ^ n) ^ 2 := by simp
      _ ≤ ∑ t ∈ Img, ((B_mat ^ t) *ᵥ v) ⬝ᵥ ((B_mat ^ t) *ᵥ v) := Finset.sum_le_sum hImg_each
      _ ≤ ∑ t ∈ Finset.Icc 1 (n * s), ((B_mat ^ t) *ᵥ v) ⬝ᵥ ((B_mat ^ t) *ᵥ v) :=
          Finset.sum_le_sum_of_subset_of_nonneg hImg_sub fun t _ _ ↦ dotProduct_self_nonneg _
  have hs_le : (s : ℝ) / (n : ℝ) ≤ (Img.card : ℝ) := by
    rw [div_le_iff₀ (by positivity), mul_comm]; exact_mod_cast hcard_bound
  exact (mul_le_mul_of_nonneg_right hs_le
    (div_nonneg (dotProduct_self_nonneg v) (sq_nonneg _))).trans hsum_ge

private lemma exists_multiblock_steering_bounds
    {S U : Type*} [Fintype S] [DecidableEq S] [Fintype U] [Nonempty S]
    {A : Matrix S S ℝ} {B : Matrix S U ℝ}
    (hspec : ∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), ‖μ‖ = 1)
    (hctrl : Matrix.IsControllable A B) {B_inv : ℝ} (hBinv : 0 < B_inv) :
    ∃ (N : ℕ) (C_traj : ℝ), 0 < C_traj ∧
      ∀ x₀ : S → ℝ, ∃ u : ℕ → U → ℝ,
        (∀ j : ℕ, N ≤ j → Matrix.controlTrajectory A B x₀ u j = 0) ∧
        (∀ j : ℕ, N ≤ j → u j = 0) ∧
        Matrix.controlEnergy N u ≤ B_inv * (x₀ ⬝ᵥ x₀) ∧
        (∑ j ∈ Finset.range N,
            Matrix.controlTrajectory A B x₀ u j ⬝ᵥ Matrix.controlTrajectory A B x₀ u j) ≤
          C_traj * (x₀ ⬝ᵥ x₀) := by
  let n : ℕ := Fintype.card S
  have hn_pos : 0 < n := Fintype.card_pos
  let W : Matrix S S ℝ := Matrix.controllabilityGramian A B n
  have hW : W.PosDef := Matrix.isControllable_iff_posDef_controllabilityGramian_card.mp hctrl
  obtain ⟨cW, hcW, hW_lo⟩ := exists_pos_real_quad_lower_bound hW
  have hA_unit := isUnit_of_spectrum_norm_eq_one hspec
  have hA_mul_inv : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA_unit)
  let B_mat : Matrix S S ℝ := (A⁻¹ ^ n)ᵀ
  have hBmat_spec : ∀ μ ∈ spectrum ℂ (B_mat.map Complex.ofRealHom), ‖μ‖ = 1 :=
    spectrum_transpose_norm_eq_one
      (spectrum_pow_norm_eq_one (spectrum_inv_norm_eq_one hspec) hn_pos)
  let s : ℕ := Nat.ceil ((n : ℝ) * ((2 : ℝ) ^ n) ^ 2 / (cW * B_inv)) + 1
  have hs_pos : 1 ≤ s := by omega
  let K : ℕ := n * s
  let N : ℕ := K * n
  have hN_pos : 0 < N := Nat.mul_pos (Nat.mul_pos hn_pos hs_pos) hn_pos
  let WN : Matrix S S ℝ := Matrix.controllabilityGramian A B N
  have hWN_pos : WN.PosDef :=
    Matrix.posDef_of_posDef_of_posSemidef_sub hW
      (Matrix.posSemidef_sub_controllabilityGramian_of_le A B
        (Nat.le_mul_of_pos_left n (Nat.mul_pos hn_pos hs_pos)))
  let Wtilde : Matrix S S ℝ :=
    ∑ m ∈ Finset.Icc 1 K, (A⁻¹ ^ (m * n)) * W * ((A⁻¹ ^ (m * n))ᵀ)
  have hWtilde_symm : Wtilde.IsSymm := by
    rw [Matrix.IsSymm]; dsimp only [Wtilde]; rw [transpose_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [transpose_mul, transpose_mul, transpose_transpose,
      (Matrix.isSymm_controllabilityGramian A B n).eq, Matrix.mul_assoc]
  let cK : ℝ := cW * (((s : ℝ) / (n : ℝ)) / ((2 : ℝ) ^ n) ^ 2)
  have hcK_pos : 0 < cK := by positivity
  have hWtilde_lo : ∀ v : S → ℝ, cK * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Wtilde *ᵥ v) := fun v ↦ by
    have hsum_v : v ⬝ᵥ (Wtilde *ᵥ v) =
        ∑ m ∈ Finset.Icc 1 K, ((B_mat ^ m) *ᵥ v) ⬝ᵥ (W *ᵥ ((B_mat ^ m) *ᵥ v)) := by
      dsimp only [Wtilde]; rw [Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hpow_tr : (A⁻¹ ^ (m * n))ᵀ = B_mat ^ m := by
        dsimp only [B_mat]; rw [mul_comm m n, pow_mul, Matrix.transpose_pow]
      rw [Matrix.mul_assoc (A⁻¹ ^ (m * n)), ← mulVec_mulVec, dotProduct_mulVec,
        ← transpose_transpose (A⁻¹ ^ (m * n)), vecMul_transpose, transpose_transpose,
        ← mulVec_mulVec, hpow_tr]
    rw [hsum_v]
    have hlow := sum_pow_mulVec_lower_bound_of_unit_circle hBmat_spec s v
    calc cK * (v ⬝ᵥ v)
        = cW * (((s : ℝ) / (n : ℝ)) * ((v ⬝ᵥ v) / ((2 : ℝ) ^ n) ^ 2)) := by dsimp only [cK]; ring
      _ ≤ cW * ∑ m ∈ Finset.Icc 1 K, ((B_mat ^ m) *ᵥ v) ⬝ᵥ ((B_mat ^ m) *ᵥ v) :=
            mul_le_mul_of_nonneg_left hlow hcW.le
      _ = ∑ m ∈ Finset.Icc 1 K, cW * (((B_mat ^ m) *ᵥ v) ⬝ᵥ ((B_mat ^ m) *ᵥ v)) :=
            Finset.mul_sum _ _ _
      _ ≤ ∑ m ∈ Finset.Icc 1 K, ((B_mat ^ m) *ᵥ v) ⬝ᵥ (W *ᵥ ((B_mat ^ m) *ᵥ v)) :=
            Finset.sum_le_sum fun m _ ↦ hW_lo _
  have hWtilde_pos : Wtilde.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hWtilde_symm) fun v hv ↦ ?_
    have hv_pos : 0 < v ⬝ᵥ v :=
      lt_of_le_of_ne (dotProduct_self_nonneg v) (Ne.symm (dotProduct_self_eq_zero.not.mpr hv))
    simpa only [star_trivial] using (mul_pos hcK_pos hv_pos).trans_le (hWtilde_lo v)
  have hpow_inv_cancel : ∀ a b : ℕ, b ≤ a → A ^ a * A⁻¹ ^ b = A ^ (a - b) := by
    intro a b hba; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
    rw [Nat.add_sub_cancel_left]; clear hba; induction b with
    | zero => simp
    | succ b ih =>
      calc A ^ (b + 1 + d) * A⁻¹ ^ (b + 1)
          = A ^ (b + d) * (A * A⁻¹) * A⁻¹ ^ b := by
              rw [show b + 1 + d = (b + d) + 1 by omega, pow_succ, pow_succ']
              simp only [Matrix.mul_assoc]
        _ = A ^ (b + d) * A⁻¹ ^ b := by rw [hA_mul_inv, Matrix.mul_one]
        _ = A ^ d := ih
  have hWN_decomp : WN = (A ^ N) * Wtilde * (A ^ N)ᵀ := by
    have hsplit_all : ∀ m : ℕ, Matrix.controllabilityGramian A B (m * n) =
        ∑ j ∈ Finset.range m, (A ^ (j * n)) * W * ((A ^ (j * n))ᵀ) := by
      intro m; induction m with
      | zero => simp [W]
      | succ m ih =>
        rw [Nat.succ_mul, Finset.sum_range_succ, ← ih]
        dsimp only [W]
        rw [Matrix.controllabilityGramian_def, Matrix.controllabilityGramian_def,
          Matrix.controllabilityGramian_def, Finset.sum_range_add, Matrix.mul_sum, Matrix.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [pow_add, Matrix.mul_assoc (A ^ (m * n)) (A ^ t) B, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
    rw [show WN = Matrix.controllabilityGramian A B (K * n) from rfl, hsplit_all K]
    dsimp only [Wtilde]; rw [Matrix.mul_sum, Matrix.sum_mul]
    have hbij : (∑ m ∈ Finset.Icc 1 K,
          (A ^ N) * ((A⁻¹ ^ (m * n)) * W * ((A⁻¹ ^ (m * n))ᵀ)) * (A ^ N)ᵀ) =
        ∑ j ∈ Finset.range K, (A ^ (j * n)) * W * ((A ^ (j * n))ᵀ) := by
      refine Finset.sum_nbij' (fun m ↦ K - m) (fun j ↦ K - j)
        (fun m hm ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega))
        (fun j hj ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hj; omega))
        (fun m hm ↦ by have := Finset.mem_Icc.mp hm; omega)
        (fun j hj ↦ by have := Finset.mem_range.mp hj; omega) (fun m hm ↦ ?_)
      obtain ⟨_, hmK⟩ := Finset.mem_Icc.mp hm
      have hleft : A ^ N * A⁻¹ ^ (m * n) = A ^ ((K - m) * n) := by
        rw [hpow_inv_cancel N (m * n) (Nat.mul_le_mul_right n hmK),
          show N - m * n = (K - m) * n by dsimp only [N]; rw [Nat.sub_mul]]
      have hright : (A⁻¹ ^ (m * n))ᵀ * (A ^ N)ᵀ = (A ^ ((K - m) * n))ᵀ := by
        rw [← Matrix.transpose_mul, hleft]
      calc (A ^ N) * ((A⁻¹ ^ (m * n)) * W * ((A⁻¹ ^ (m * n))ᵀ)) * (A ^ N)ᵀ
          = (A ^ N * A⁻¹ ^ (m * n)) * W * ((A⁻¹ ^ (m * n))ᵀ * (A ^ N)ᵀ) := by
              simp only [Matrix.mul_assoc]
        _ = (A ^ ((K - m) * n)) * W * ((A ^ ((K - m) * n))ᵀ) := by rw [hleft, hright]
    exact hbij.symm
  let F_steer : ℕ → Matrix U S ℝ := fun j ↦
    if j < N then -(Bᵀ * (Aᵀ ^ (N - 1 - j)) * WN⁻¹ * (A ^ N)) else 0
  let G_steer : ℕ → Matrix S S ℝ := fun j ↦ Nat.rec 1 (fun i Gi ↦ A * Gi + B * F_steer i) j
  open scoped Matrix.Norms.Frobenius in
  let C_traj : ℝ := ∑ j ∈ Finset.range N, (‖G_steer j‖ + 1) ^ 2
  have hCtraj_pos : 0 < C_traj := by
    dsimp only [C_traj]; rw [← Nat.sub_add_cancel hN_pos, Finset.sum_range_succ']
    have h0 : 0 < (‖G_steer 0‖ + 1) ^ 2 := by positivity
    have hrest : 0 ≤ ∑ j ∈ Finset.range (N - 1), (‖G_steer (j + 1)‖ + 1) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hinv_cK_le : 1 / cK ≤ B_inv := by
    have hs_ge : (n : ℝ) * ((2 : ℝ) ^ n) ^ 2 / (cW * B_inv) ≤ (s : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp only [s]; push_cast; linarith)
    rw [show cK = cW * (s : ℝ) / ((n : ℝ) * ((2 : ℝ) ^ n) ^ 2) by dsimp only [cK]; ring,
      one_div_div, div_le_iff₀ (by positivity)]
    have hmul := (div_le_iff₀ (by positivity)).mp hs_ge; nlinarith
  refine ⟨N, C_traj, hCtraj_pos, fun x₀ ↦ ?_⟩
  let u : ℕ → U → ℝ := Matrix.gramianSteeringControl A B N (WN⁻¹ *ᵥ (0 - (A ^ N) *ᵥ x₀))
  have hWN_inv_mul : WN *ᵥ (WN⁻¹ *ᵥ (0 - (A ^ N) *ᵥ x₀)) = 0 - (A ^ N) *ᵥ x₀ := by
    rw [mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hWN_pos.isUnit), one_mulVec]
  have hu_F : ∀ j : ℕ, u j = F_steer j *ᵥ x₀ := fun j ↦ by
    by_cases hj : j < N
    · simp only [u, F_steer, hj, ↓reduceIte, Matrix.gramianSteeringControl_of_lt A B N _ hj,
        zero_sub, mulVec_neg, Matrix.neg_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    · simp only [u, F_steer, hj, ↓reduceIte,
        Matrix.gramianSteeringControl_of_le A B N _ (Nat.le_of_not_lt hj), zero_mulVec]
  have hx_G : ∀ j : ℕ, Matrix.controlTrajectory A B x₀ u j = G_steer j *ᵥ x₀ := by
    intro j; induction j with
    | zero => simp [G_steer]
    | succ j ih =>
      change Matrix.controlTrajectory A B x₀ u (j + 1) = (A * G_steer j + B * F_steer j) *ᵥ x₀
      rw [Matrix.controlTrajectory_succ, ih, hu_F j, add_mulVec, mulVec_mulVec, mulVec_mulVec]
  refine ⟨u, fun j hj ↦ ?_, fun j hj ↦ Matrix.gramianSteeringControl_of_le A B N _ hj, ?_, ?_⟩
  · rw [Matrix.controlTrajectory_gramianSteeringControl_eq_pow_mulVec_of_le hWN_inv_mul hj,
      mulVec_zero]
  · have henergy_cK : Matrix.controlEnergy N u ≤ (1 / cK) * (x₀ ⬝ᵥ x₀) := by
      rw [Matrix.controlEnergy_gramianSteeringControl_inv hWN_pos x₀ 0, zero_sub,
        mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
      have hAN_unit : IsUnit (A ^ N) := hA_unit.pow N
      have hANT_unit : IsUnit ((A ^ N)ᵀ) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
        exact (Matrix.isUnit_iff_isUnit_det _).mp hAN_unit
      have hAN_inv_mul : (A ^ N)⁻¹ * (A ^ N) = 1 :=
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hAN_unit)
      have hAN_mul_inv : (A ^ N) * (A ^ N)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hAN_unit)
      have hANT_mul_inv : (A ^ N)ᵀ * ((A ^ N)ᵀ)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hANT_unit)
      have hWtilde_inv_mul : Wtilde * Wtilde⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hWtilde_pos.isUnit)
      have hWN_inv : WN⁻¹ = ((A ^ N)ᵀ)⁻¹ * Wtilde⁻¹ * (A ^ N)⁻¹ := by
        refine Matrix.inv_eq_right_inv ?_
        calc WN * (((A ^ N)ᵀ)⁻¹ * Wtilde⁻¹ * (A ^ N)⁻¹)
            = (A ^ N) * Wtilde * ((A ^ N)ᵀ * ((A ^ N)ᵀ)⁻¹) * Wtilde⁻¹ * (A ^ N)⁻¹ := by
                rw [hWN_decomp]; simp only [Matrix.mul_assoc]
          _ = (A ^ N) * (Wtilde * Wtilde⁻¹) * (A ^ N)⁻¹ := by
                rw [hANT_mul_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hWtilde_inv_mul, Matrix.mul_one, hAN_mul_inv]
      have hquad_eq : ((A ^ N) *ᵥ x₀) ⬝ᵥ (WN⁻¹ *ᵥ ((A ^ N) *ᵥ x₀)) =
          x₀ ⬝ᵥ (Wtilde⁻¹ *ᵥ x₀) := by
        have h1 : WN⁻¹ *ᵥ ((A ^ N) *ᵥ x₀) = ((A ^ N)ᵀ)⁻¹ *ᵥ (Wtilde⁻¹ *ᵥ x₀) := by
          calc WN⁻¹ *ᵥ ((A ^ N) *ᵥ x₀)
              = ((A ^ N)ᵀ)⁻¹ *ᵥ (Wtilde⁻¹ *ᵥ (((A ^ N)⁻¹ * (A ^ N)) *ᵥ x₀)) := by
                  rw [hWN_inv, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
            _ = ((A ^ N)ᵀ)⁻¹ *ᵥ (Wtilde⁻¹ *ᵥ x₀) := by rw [hAN_inv_mul, one_mulVec]
        have hANT_inv_tr : (((A ^ N)ᵀ)⁻¹)ᵀ * (A ^ N) = 1 := by
          calc (((A ^ N)ᵀ)⁻¹)ᵀ * (A ^ N)
              = (((A ^ N)ᵀ)⁻¹)ᵀ * ((A ^ N)ᵀ)ᵀ := by rw [Matrix.transpose_transpose]
            _ = ((A ^ N)ᵀ * ((A ^ N)ᵀ)⁻¹)ᵀ := (Matrix.transpose_mul _ _).symm
            _ = 1 := by rw [hANT_mul_inv, Matrix.transpose_one]
        calc ((A ^ N) *ᵥ x₀) ⬝ᵥ (WN⁻¹ *ᵥ ((A ^ N) *ᵥ x₀))
            = ((A ^ N) *ᵥ x₀) ⬝ᵥ (((A ^ N)ᵀ)⁻¹ *ᵥ (Wtilde⁻¹ *ᵥ x₀)) := by rw [h1]
          _ = (((((A ^ N)ᵀ)⁻¹)ᵀ * (A ^ N)) *ᵥ x₀) ⬝ᵥ (Wtilde⁻¹ *ᵥ x₀) := by
                rw [dotProduct_mulVec, ← Matrix.transpose_transpose (((A ^ N)ᵀ)⁻¹),
                  vecMul_transpose, Matrix.transpose_transpose, ← mulVec_mulVec]
          _ = x₀ ⬝ᵥ (Wtilde⁻¹ *ᵥ x₀) := by rw [hANT_inv_tr, one_mulVec]
      rw [hquad_eq]
      let z : S → ℝ := Wtilde⁻¹ *ᵥ x₀
      have hz_x₀ : z ⬝ᵥ (Wtilde *ᵥ z) = x₀ ⬝ᵥ z := by
        rw [show Wtilde *ᵥ z = x₀ by
          dsimp only [z]; rw [mulVec_mulVec, hWtilde_inv_mul, one_mulVec], dotProduct_comm]
      have hcs : x₀ ⬝ᵥ z ≤ Real.sqrt (x₀ ⬝ᵥ x₀) * Real.sqrt (z ⬝ᵥ z) := by
        have hnorm_eq : ∀ w : S → ℝ, ‖WithLp.toLp 2 w‖ = Real.sqrt (w ⬝ᵥ w) := fun w ↦ by
          simpa [dotProduct, sq] using EuclideanSpace.norm_eq (WithLp.toLp 2 w)
        simpa [hnorm_eq, PiLp.inner_apply, dotProduct, mul_comm] using
          real_inner_le_norm (WithLp.toLp 2 x₀) (WithLp.toLp 2 z)
      have hcz : cK * (z ⬝ᵥ z) ≤ Real.sqrt (x₀ ⬝ᵥ x₀) * Real.sqrt (z ⬝ᵥ z) :=
        (hWtilde_lo z).trans (le_of_eq_of_le hz_x₀ hcs)
      have hsqrt_z : cK * Real.sqrt (z ⬝ᵥ z) ≤ Real.sqrt (x₀ ⬝ᵥ x₀) := by
        by_cases hz0 : z ⬝ᵥ z = 0
        · simp [hz0, Real.sqrt_nonneg]
        · have hsq_pos : 0 < Real.sqrt (z ⬝ᵥ z) :=
            Real.sqrt_pos.mpr (lt_of_le_of_ne (dotProduct_self_nonneg z) (Ne.symm hz0))
          have hmul : (cK * Real.sqrt (z ⬝ᵥ z)) * Real.sqrt (z ⬝ᵥ z) ≤
              Real.sqrt (x₀ ⬝ᵥ x₀) * Real.sqrt (z ⬝ᵥ z) := by
            calc (cK * Real.sqrt (z ⬝ᵥ z)) * Real.sqrt (z ⬝ᵥ z)
                = cK * (Real.sqrt (z ⬝ᵥ z) * Real.sqrt (z ⬝ᵥ z)) := by ring
              _ = cK * (z ⬝ᵥ z) := by rw [Real.mul_self_sqrt (dotProduct_self_nonneg z)]
              _ ≤ Real.sqrt (x₀ ⬝ᵥ x₀) * Real.sqrt (z ⬝ᵥ z) := hcz
          exact le_of_mul_le_mul_right hmul hsq_pos
      calc x₀ ⬝ᵥ z
          ≤ Real.sqrt (x₀ ⬝ᵥ x₀) * Real.sqrt (z ⬝ᵥ z) := hcs
        _ = (Real.sqrt (x₀ ⬝ᵥ x₀) * (cK * Real.sqrt (z ⬝ᵥ z))) / cK := by field_simp [hcK_pos.ne']
        _ ≤ (Real.sqrt (x₀ ⬝ᵥ x₀) * Real.sqrt (x₀ ⬝ᵥ x₀)) / cK :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsqrt_z (Real.sqrt_nonneg _)) hcK_pos.le
        _ = (1 / cK) * (x₀ ⬝ᵥ x₀) := by
            rw [Real.mul_self_sqrt (dotProduct_self_nonneg x₀)]; ring
    exact henergy_cK.trans (mul_le_mul_of_nonneg_right hinv_cK_le (dotProduct_self_nonneg x₀))
  · dsimp only [C_traj]; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hx_G j]; exact dotProduct_mulVec_self_le_frobenius (G_steer j) x₀

/-- **Lemma 4** (Section IV, existence of stabilizing ARE solution): under
standing Assumption (A), for every $\gamma > 1$ there exists $\varepsilon_\gamma > 0$ such that
the algebraic Riccati equation (Eq. (22)) admits a positive definite stabilizing solution $X > 0$
satisfying $B^\top X B < \gamma^2 I$. -/
theorem lemma4_exists_are_solution
    {S U : Type*} [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
    {A : Matrix S S ℝ} {B : Matrix S U ℝ}
    (hA : AssumptionA A B) {γ : ℝ} (hγ : 1 < γ) :
    ∃ εγ : ℝ, 0 < εγ ∧ ∃ X : Matrix S S ℝ, IsAreSolution A B γ εγ X := by
  obtain ⟨hspec, hctrl⟩ := hA
  have hγ_pos : 0 < γ := by linarith
  have hγ2_gt : 1 < γ ^ 2 := by nlinarith
  let α : ℝ := 1 - γ ^ (-2 : ℤ)
  have hα_pos : 0 < α := by
    dsimp only [α]; rw [_root_.zpow_neg, zpow_ofNat, sub_pos]; exact inv_lt_one_of_one_lt₀ hγ2_gt
  let r : ℝ := α⁻¹
  have hr_pos : 0 < r := inv_pos.mpr hα_pos
  let R : Matrix U U ℝ := r • (1 : Matrix U U ℝ)
  have hR : R.PosDef := PosDef.one.smul hr_pos
  have hstab : Matrix.IsStabilizable A B := hctrl.isStabilizable
  let Q_of : ℝ → Matrix S S ℝ := fun ε ↦ ε • (1 : Matrix S S ℝ)
  let C_of : ℝ → Matrix S S ℝ := fun ε ↦ Real.sqrt ε • (1 : Matrix S S ℝ)
  let X_of : ℝ → Matrix S S ℝ := fun ε ↦ Matrix.loewnerLim (Matrix.riccatiIter A B (Q_of ε) R 0)
  have hC_sq : ∀ {ε : ℝ}, 0 < ε → (C_of ε)ᵀ * C_of ε = Q_of ε := fun {ε} hε ↦ by
    dsimp only [C_of, Q_of]
    rw [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      smul_smul, Real.mul_self_sqrt hε.le]
  have hC_obs : ∀ {ε : ℝ}, 0 < ε → Matrix.IsObservable A (C_of ε) := fun {ε} hε ↦ by
    rw [Matrix.isObservable_iff_forall_eq_zero]; intro x hx
    have h0 := hx 0; simp only [pow_zero, Matrix.mul_one, C_of, smul_mulVec, one_mulVec] at h0
    exact (smul_eq_zero.mp h0).resolve_left (Real.sqrt_pos.mpr hε).ne'
  have hX_are_base : ∀ {ε : ℝ}, 0 < ε →
      (X_of ε).PosDef ∧ Matrix.IsStabilizingDARE A B (Q_of ε) R (X_of ε) ∧
        X_of ε = Aᵀ * X_of ε * ((1 : Matrix S S ℝ) + α • (B * Bᵀ * X_of ε))⁻¹ * A +
          ε • (1 : Matrix S S ℝ) := by
    intro ε hε
    have hdare : Matrix.IsStabilizingDARE A B (Q_of ε) R (X_of ε) := by
      have h1 := Matrix.isStabilizingDARE_loewnerLim_riccatiIter hR hstab (hC_obs hε).isDetectable
      rwa [hC_sq hε] at h1
    have hX_pos : (X_of ε).PosDef := by
      have h1 := Matrix.posDef_loewnerLim_riccatiIter_of_isObservable hR hstab (hC_obs hε)
      rwa [hC_sq hε] at h1
    have hricc : Matrix.riccatiStep A B (Q_of ε) R (X_of ε) = X_of ε :=
      (Matrix.isStabilizingDARE_iff.mp hdare).2.1
    rw [riccatiStep_eq_are_rhs A B hγ hX_pos] at hricc
    exact ⟨hX_pos, hdare, hricc.symm⟩
  by_cases h_empty : IsEmpty U ∨ IsEmpty S
  · obtain ⟨hX1, -, hare1⟩ := hX_are_base zero_lt_one
    refine ⟨1, zero_lt_one, X_of 1, hγ, zero_lt_one, hX1, ?_, hare1⟩
    rcases h_empty with hU_empty | hS_empty
    · refine PosDef.of_dotProduct_mulVec_pos ?_ fun u hu ↦ False.elim (hu (Subsingleton.elim u 0))
      ext i; exact False.elim (hU_empty.false i)
    · rw [show Bᵀ * X_of 1 * B = 0 by ext i j; simp [Matrix.mul_apply], sub_zero]
      exact PosDef.one.smul (sq_pos_of_pos hγ_pos)
  rw [not_or] at h_empty
  have : Nonempty U := not_isEmpty_iff.mp h_empty.1
  have : Nonempty S := not_isEmpty_iff.mp h_empty.2
  open scoped Matrix.Norms.Frobenius in
  let M_B : ℝ := (‖B‖ + 1) ^ 2
  have hMB_pos : 0 < M_B := by positivity
  let B_inv : ℝ := γ ^ 2 / (4 * r * M_B)
  have hBinv_pos : 0 < B_inv := by positivity
  obtain ⟨N, C_traj, hCtraj_pos, hsteer⟩ := exists_multiblock_steering_bounds hspec hctrl hBinv_pos
  let ε : ℝ := γ ^ 2 / (4 * C_traj * M_B)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨hXε_pos, hdareε, hareε⟩ := hX_are_base hε_pos
  have hXε_quad : ∀ x₀ : S → ℝ,
      x₀ ⬝ᵥ (X_of ε *ᵥ x₀) ≤ (ε * C_traj + r * B_inv) * (x₀ ⬝ᵥ x₀) := by
    intro x₀
    obtain ⟨u, hx_zero, hu_zero, henergy_le, htraj_le⟩ := hsteer x₀
    let stage : ℕ → ℝ := fun j ↦
      Matrix.controlTrajectory A B x₀ u j ⬝ᵥ (Q_of ε *ᵥ Matrix.controlTrajectory A B x₀ u j) +
        u j ⬝ᵥ (R *ᵥ u j)
    have hstage_out : ∀ j ∉ Finset.range N, stage j = 0 := fun j hj ↦ by
      have hNj : N ≤ j := Nat.le_of_not_lt (Finset.mem_range.not.mp hj)
      simp only [stage, hx_zero j hNj, hu_zero j hNj, mulVec_zero, zero_dotProduct, add_zero]
    have hopt := Matrix.le_tsum_stageCost_of_isStabilizingDARE hR hdareε
      (tendsto_atTop_of_eventually_const hx_zero) (summable_of_ne_finset_zero hstage_out)
    rw [tsum_eq_sum hstage_out] at hopt
    have hsum_rewrite : ∑ j ∈ Finset.range N, stage j =
        ε * (∑ j ∈ Finset.range N,
          Matrix.controlTrajectory A B x₀ u j ⬝ᵥ Matrix.controlTrajectory A B x₀ u j) +
          r * Matrix.controlEnergy N u := by
      simp only [stage, Q_of, R, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, Matrix.controlEnergy_def]
    calc x₀ ⬝ᵥ (X_of ε *ᵥ x₀) ≤ ∑ j ∈ Finset.range N, stage j := hopt
      _ ≤ ε * (C_traj * (x₀ ⬝ᵥ x₀)) + r * (B_inv * (x₀ ⬝ᵥ x₀)) := by
          rw [hsum_rewrite]
          exact add_le_add (mul_le_mul_of_nonneg_left htraj_le hε_pos.le)
            (mul_le_mul_of_nonneg_left henergy_le hr_pos.le)
      _ = (ε * C_traj + r * B_inv) * (x₀ ⬝ᵥ x₀) := by ring
  have hcoeff_bound : (ε * C_traj + r * B_inv) * M_B ≤ γ ^ 2 / 2 := by
    have h1 : ε * C_traj * M_B = γ ^ 2 / 4 := by dsimp only [ε]; field_simp
    have h2 : r * B_inv * M_B = γ ^ 2 / 4 := by dsimp only [B_inv]; field_simp
    linarith
  refine ⟨ε, hε_pos, X_of ε, hγ, hε_pos, hXε_pos, ?_, hareε⟩
  have hsymm : ((γ ^ 2) • (1 : Matrix U U ℝ) - Bᵀ * X_of ε * B).IsSymm :=
    (isSymm_one.smul (γ ^ 2)).sub (by
      rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose,
        hXε_pos.isHermitian.isSymm.eq, Matrix.mul_assoc])
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hsymm) fun u hu ↦ ?_
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_pos]
  have hBu_quad : u ⬝ᵥ ((Bᵀ * X_of ε * B) *ᵥ u) = (B *ᵥ u) ⬝ᵥ (X_of ε *ᵥ (B *ᵥ u)) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec u Bᵀ (X_of ε *ᵥ (B *ᵥ u)), vecMul_transpose]
  have hu_pos : 0 < u ⬝ᵥ u :=
    lt_of_le_of_ne (dotProduct_self_nonneg u) (Ne.symm (dotProduct_self_eq_zero.not.mpr hu))
  calc u ⬝ᵥ ((Bᵀ * X_of ε * B) *ᵥ u) = (B *ᵥ u) ⬝ᵥ (X_of ε *ᵥ (B *ᵥ u)) := hBu_quad
    _ ≤ (ε * C_traj + r * B_inv) * ((B *ᵥ u) ⬝ᵥ (B *ᵥ u)) := hXε_quad (B *ᵥ u)
    _ ≤ (ε * C_traj + r * B_inv) * (M_B * (u ⬝ᵥ u)) :=
        mul_le_mul_of_nonneg_left (dotProduct_mulVec_self_le_frobenius B u) (by positivity)
    _ ≤ (γ ^ 2 / 2) * (u ⬝ᵥ u) := by
        nlinarith [mul_le_mul_of_nonneg_right hcoeff_bound hu_pos.le]
    _ < γ ^ 2 * (u ⬝ᵥ u) := by nlinarith [sq_pos_of_pos hγ_pos]

/-- **Lemma 4** (Section IV, combined existence and closed-loop
synthesis): under standing Assumption (A), for every $\gamma > 1$ there exist
$\varepsilon_\gamma > 0$ and a positive definite solution $X > 0$ to Eq. (22) satisfying
$B^\top X B < \gamma^2 I$ such that the state-feedback gain
$F = [I + (1 - \gamma^{-2}) B^\top X B]^{-1} B^\top X A$ (Eq. (23)) stabilizes $A - B F$ and
achieves $\|T_F\|_{\mathcal{H}_\infty} < \gamma$. -/
theorem lemma4
    {S U : Type*} [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
    {A : Matrix S S ℝ} {B : Matrix S U ℝ}
    (hA : AssumptionA A B) {γ : ℝ} (hγ : 1 < γ) :
    ∃ εγ : ℝ, 0 < εγ ∧ ∃ X : Matrix S S ℝ,
      IsAreSolution A B γ εγ X ∧
        let F := areFeedbackGain A B X γ
        Matrix.IsSchurStable (A - B * F) ∧
          IsStrictlyBoundedRealBy (A - B * F) B F γ ∧
          hinfNorm (A - B * F) B F < γ := by
  obtain ⟨εγ, hε, X, hare⟩ := lemma4_exists_are_solution hA hγ
  exact ⟨εγ, hε, X, hare, lemma4_schur_and_hinf_of_are hare⟩

end AreExistence

end Papers.arxiv_1710_03398
