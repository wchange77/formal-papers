module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saul Schleimer, Henry Segerman, "Squares
   that Look Round: Transforming Spherical Images", arXiv:1605.01396 (v1),
   https://arxiv.org/abs/1605.01396. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.CoronaCauchyBeltrami.RiemannUniformization
public import PaperLib.Dynamics.Complex.ClassK
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.RingTheory.Coprime.Basic
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Complex.RiemannSurface.RationalFunction
import TauCeti.Geometry.Manifold.Complex.Chart

/-!
# Pulling Back, Pushing Forward, and Branch Points on the Riemann Sphere

This module formalizes Section *"Pulling back, pushing forward, and branch points"* of Saul
Schleimer and Henry Segerman, *Squares that Look Round: Transforming Spherical Images*
(`arXiv:1605.01396v1`):

1. **Image pullback and pushforward**: for an arbitrary pixel color type $C$, a spherical image
   is a function $I : \widehat{\mathbb{C}} \to C$. Pulling back along a single-valued inverse
   transformation $S : \widehat{\mathbb{C}} \to \widehat{\mathbb{C}}$ gives $I \circ S$, which
   agrees with pushing forward along $T$ when $S = T^{-1}$ is invertible.
2. **The squaring map and order-two branch points**: $S(z) = z^2$ ($\infty \mapsto \infty$) is
   continuous on $\widehat{\mathbb{C}}$, has unique preimages at $0$ and $\infty$, and has two
   distinct antipodal preimages $\pm \sqrt{w}$ at every $w \in \mathbb{C}^\times$, producing
   order-two branch points at $0$ and $\infty$.
3. **Rational self-maps of $\widehat{\mathbb{C}}$ and maps conformal off finitely many points**:
   every continuous self-map of $\widehat{\mathbb{C}}$ that is complex-differentiable away from a
   finite set (and not identically $\infty$) is a coprime rational map $P(z)/Q(z)$ (Ahlfors,
   §4.3.2); any non-constant coprime rational map of degree $\max(\deg P, \deg Q) = 1$ is a
   nondegenerate Möbius transformation, whereas if $\max(\deg P, \deg Q) \ge 2$ it fails to be
   injective and possesses a branch point (a finite root of the Wronskian $P'Q - PQ'$ away from
   poles, a multiple pole of $Q$, or a branch point of order $\deg P - \deg Q \ge 2$ at $\infty$).
4. **Cayley $\pi/2$-rotation and the exponential variant map**: the order-4 Möbius rotation
   $M(z) = (1 + z)/(1 - z)$ fixing $\pm i$ conjugates $z \mapsto -e^{-\lambda z}$ into
   $S_\lambda(z) = -e^{-\lambda (1 + z)/(1 - z)}$, which maps $\widehat{\mathbb{C}} \setminus \{1\}$
   into $\mathbb{C}^\times$, is infinitely periodic under Cayley-conjugated shifts by
   $2\pi i k / \lambda$, and admits infinitely many logarithmic right-inverse branches.

## Main declarations

* `Papers.arxiv_1605_01396.SphericalImage`, `Papers.arxiv_1605_01396.imagePullback`,
  `Papers.arxiv_1605_01396.imagePushforward`,
  `Papers.arxiv_1605_01396.imagePullback_symm_eq_pushforward`
* `Papers.arxiv_1605_01396.sphereSq`, `Papers.arxiv_1605_01396.continuous_sphereSq`,
  `Papers.arxiv_1605_01396.sphereSq_preimage_zero`,
  `Papers.arxiv_1605_01396.sphereSq_preimage_infty`,
  `Papers.arxiv_1605_01396.exists_two_preimages_sphereSq`
* `Papers.arxiv_1605_01396.rationalSphereMap`,
  `Papers.arxiv_1605_01396.continuous_rationalSphereMap`,
  `Papers.arxiv_1605_01396.rationalSphereMap_eq_mobius_of_deg_eq_one`,
  `Papers.arxiv_1605_01396.rationalSphereMap_has_branch_point_of_two_le_deg`,
  `Papers.arxiv_1605_01396.exists_rationalSphereMap_of_mdifferentiableAt_compl_finite`,
  `Papers.arxiv_1605_01396.mobius_or_branch_point_of_mdifferentiableAt_compl_finite`
* `Papers.arxiv_1605_01396.cayleyQuarterTurn`,
  `Papers.arxiv_1605_01396.cayleyQuarterTurn_iterate_four`,
  `Papers.arxiv_1605_01396.expVariantMap`,
  `Papers.arxiv_1605_01396.expVariantMap_periodic_cayley`,
  `Papers.arxiv_1605_01396.logVariantBranch`,
  `Papers.arxiv_1605_01396.expVariantMap_logVariantBranch`

## Source correspondence

Corresponds to `spherical_image_effects.tex` lines 321–427 (and lines 748–750): Section *"Pulling
back, pushing forward, and branch points"* and Figure 4 (including Figures 4b, 4c, and 4d).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1605_01396

open Filter Function OnePoint Polynomial Set Topology
open scoped Manifold OnePoint

/-! ### Image Pullback and Pushforward -/

section PullbackPushforward

/-- A spherical image assigning a pixel value in `C` to each point of `OnePoint ℂ`. -/
abbrev SphericalImage (C : Type*) := OnePoint ℂ → C

/-- Pull back a spherical image `I` along a single-valued inverse transformation `S`. -/
def imagePullback {C : Type*} (S : OnePoint ℂ → OnePoint ℂ) (I : SphericalImage C) :
    SphericalImage C :=
  I ∘ S

theorem imagePullback_def {C : Type*} (S : OnePoint ℂ → OnePoint ℂ) (I : SphericalImage C) :
    imagePullback S I = I ∘ S := rfl

@[simp, grind =]
theorem imagePullback_apply {C : Type*} (S : OnePoint ℂ → OnePoint ℂ) (I : SphericalImage C)
    (p : OnePoint ℂ) : imagePullback S I p = I (S p) := rfl

/-- Push forward a spherical image `I` along an invertible transformation `T` via `I ∘ T.symm`. -/
def imagePushforward {C : Type*} (T : OnePoint ℂ ≃ OnePoint ℂ) (I : SphericalImage C) :
    SphericalImage C :=
  I ∘ T.symm

theorem imagePushforward_def {C : Type*} (T : OnePoint ℂ ≃ OnePoint ℂ) (I : SphericalImage C) :
    imagePushforward T I = I ∘ T.symm := rfl

@[simp, grind =]
theorem imagePushforward_apply {C : Type*} (T : OnePoint ℂ ≃ OnePoint ℂ) (I : SphericalImage C)
    (p : OnePoint ℂ) : imagePushforward T I p = I (T.symm p) := rfl

/-- Pulling back along the identity transformation leaves a spherical image unchanged. -/
theorem imagePullback_id {C : Type*} (I : SphericalImage C) :
    imagePullback id I = I := rfl

/-- Contravariant functoriality of image pullback under composition of inverse maps. -/
theorem imagePullback_comp {C : Type*} (S₁ S₂ : OnePoint ℂ → OnePoint ℂ) (I : SphericalImage C) :
    imagePullback (S₁ ∘ S₂) I = imagePullback S₂ (imagePullback S₁ I) := rfl

/-- Pulling back along `T.symm` agrees identically with pushing forward along `T`. -/
theorem imagePullback_symm_eq_pushforward {C : Type*} (T : OnePoint ℂ ≃ OnePoint ℂ)
    (I : SphericalImage C) : imagePullback T.symm I = imagePushforward T I := rfl

/-- Every preimage point `p` with `S p = q` receives the pixel value `I q` under pullback. -/
theorem imagePullback_eq_of_apply_eq {C : Type*} {S : OnePoint ℂ → OnePoint ℂ}
    {I : SphericalImage C} {p q : OnePoint ℂ} (hpq : S p = q) :
    imagePullback S I p = I q := by
  rw [imagePullback_apply, hpq]

end PullbackPushforward

/-! ### The Squaring Map and Order-Two Branch Points -/

section SquaringMap

/-- The squaring transformation $S(z) = z^2$ extended to `OnePoint ℂ` by $\infty \mapsto \infty$. -/
def sphereSq : OnePoint ℂ → OnePoint ℂ := Dynamics.sqSphere

theorem sphereSq_def : sphereSq = Dynamics.sqSphere := rfl

@[simp, grind =]
theorem sphereSq_coe (z : ℂ) : sphereSq (z : OnePoint ℂ) = ((z ^ 2 : ℂ) : OnePoint ℂ) := rfl

@[simp, grind =]
theorem sphereSq_infty : sphereSq ∞ = ∞ := rfl

/-- The squaring map `sphereSq` is holomorphic on the entire Riemann sphere `OnePoint ℂ`. -/
theorem mdifferentiable_sphereSq : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) sphereSq :=
  Dynamics.mdifferentiable_powSphere (by omega)

/-- The squaring map `sphereSq` is continuous on `OnePoint ℂ`. -/
theorem continuous_sphereSq : Continuous sphereSq :=
  mdifferentiable_sphereSq.continuous

/-- The origin `0` is a branch point of `sphereSq` with unique preimage `{0}`. -/
theorem sphereSq_preimage_zero :
    sphereSq ⁻¹' {((0 : ℂ) : OnePoint ℂ)} = {((0 : ℂ) : OnePoint ℂ)} := by
  ext p
  induction p using OnePoint.rec with
  | infty => simp [OnePoint.infty_ne_coe]
  | coe z =>
    simp only [mem_preimage, mem_singleton_iff, sphereSq_coe, OnePoint.coe_eq_coe,
      sq_eq_zero_iff]

/-- The point `∞` is a branch point of `sphereSq` with unique preimage `{∞}`. -/
theorem sphereSq_preimage_infty :
    sphereSq ⁻¹' {(∞ : OnePoint ℂ)} = {(∞ : OnePoint ℂ)} := by
  ext p
  induction p using OnePoint.rec with
  | infty => simp
  | coe z => simp [OnePoint.coe_ne_infty]

/-- Away from the branch points `0` and `∞`, every `w ≠ 0` has exactly two distinct preimages
`z₁ ≠ z₂` under `sphereSq`. -/
theorem exists_two_preimages_sphereSq {w : ℂ} (hw : w ≠ 0) :
    ∃ z₁ z₂ : ℂ, z₁ ≠ z₂ ∧
      sphereSq (z₁ : OnePoint ℂ) = (w : OnePoint ℂ) ∧
      sphereSq (z₂ : OnePoint ℂ) = (w : OnePoint ℂ) ∧
      ∀ p : OnePoint ℂ, sphereSq p = (w : OnePoint ℂ) →
        p = (z₁ : OnePoint ℂ) ∨ p = (z₂ : OnePoint ℂ) := by
  let z₁ : ℂ := Complex.exp (Complex.log w / 2)
  have hz₁_sq : z₁ ^ 2 = w := by
    dsimp [z₁]
    rw [← Complex.exp_nat_mul]
    have hmul : ((2 : ℕ) : ℂ) * (Complex.log w / 2) = Complex.log w := by ring
    rw [hmul, Complex.exp_log hw]
  have hz₁_ne : z₁ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hz₁_sq
    exact hw hz₁_sq.symm
  refine ⟨z₁, -z₁, ?_, ?_, ?_, ?_⟩
  · intro heq
    have h2 : (2 : ℂ) * z₁ = 0 := by linear_combination heq
    exact hz₁_ne ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
  · simp [hz₁_sq]
  · simp [hz₁_sq]
  · intro p hp
    induction p using OnePoint.rec with
    | infty =>
      simp only [sphereSq_infty, OnePoint.infty_ne_coe] at hp
    | coe z =>
      simp only [sphereSq_coe, OnePoint.coe_eq_coe] at hp
      rw [← hz₁_sq, sq_eq_sq_iff_eq_or_eq_neg] at hp
      rcases hp with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl

/-- Pulling back a spherical image by `sphereSq` duplicates antipodal points `z` and `-z`. -/
theorem imagePullback_sphereSq_neg {C : Type*} (I : SphericalImage C) (z : ℂ) :
    imagePullback sphereSq I ((-z : ℂ) : OnePoint ℂ) =
      imagePullback sphereSq I (z : OnePoint ℂ) := by
  simp

end SquaringMap

/-! ### Conformal Rational Self-Maps of the Riemann Sphere -/

section RationalMaps

/-- Extend a rational function $P(z)/Q(z)$ to `OnePoint ℂ`, sending roots of $Q$ to $\infty$
and $\infty$ to $\infty$, $0$, or the ratio of leading coefficients according to $\deg P$ vs
$\deg Q$. -/
noncomputable def rationalSphereMap (P Q : Polynomial ℂ) (p : OnePoint ℂ) : OnePoint ℂ :=
  OnePoint.rec
    (if Q.natDegree < P.natDegree then ∞
     else if P.natDegree < Q.natDegree then ((0 : ℂ) : OnePoint ℂ)
     else ((P.leadingCoeff / Q.leadingCoeff : ℂ) : OnePoint ℂ))
    (fun z : ℂ ↦ if Q.eval z = 0 then ∞ else ((P.eval z / Q.eval z : ℂ) : OnePoint ℂ)) p

theorem rationalSphereMap_def (P Q : Polynomial ℂ) (p : OnePoint ℂ) :
    rationalSphereMap P Q p =
      OnePoint.rec
        (if Q.natDegree < P.natDegree then ∞
         else if P.natDegree < Q.natDegree then ((0 : ℂ) : OnePoint ℂ)
         else ((P.leadingCoeff / Q.leadingCoeff : ℂ) : OnePoint ℂ))
        (fun z : ℂ ↦ if Q.eval z = 0 then ∞ else ((P.eval z / Q.eval z : ℂ) : OnePoint ℂ)) p :=
  rfl

@[simp, grind =]
theorem rationalSphereMap_coe (P Q : Polynomial ℂ) (z : ℂ) :
    rationalSphereMap P Q (z : OnePoint ℂ) =
      if Q.eval z = 0 then ∞ else ((P.eval z / Q.eval z : ℂ) : OnePoint ℂ) := rfl

@[simp, grind =]
theorem rationalSphereMap_infty (P Q : Polynomial ℂ) :
    rationalSphereMap P Q ∞ =
      if Q.natDegree < P.natDegree then ∞
      else if P.natDegree < Q.natDegree then ((0 : ℂ) : OnePoint ℂ)
      else ((P.leadingCoeff / Q.leadingCoeff : ℂ) : OnePoint ℂ) := rfl

private lemma det_ne_zero_of_isCoprime_deg_one_aux {A B : Polynomial ℂ}
    (hcop : IsCoprime A B) (hA : A.natDegree = 1) (hB1 : B.natDegree ≤ 1) :
    A.coeff 1 * B.coeff 0 - A.coeff 0 * B.coeff 1 ≠ 0 := by
  have hAeq : A = C (A.coeff 1) * X + C (A.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one (by omega)
  have hBeq : B = C (B.coeff 1) * X + C (B.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one hB1
  intro hdet
  have had : A.coeff 1 * B.coeff 0 = A.coeff 0 * B.coeff 1 := sub_eq_zero.mp hdet
  obtain ⟨U, V, hUV⟩ := hcop
  have ha : A.coeff 1 ≠ 0 := by
    have hlc : A.leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (by intro h0; simp [h0] at hA)
    rwa [Polynomial.leadingCoeff, hA] at hlc
  have hrel : C (A.coeff 1) * B = C (B.coeff 1) * A := by
    conv_lhs => rw [hBeq]
    conv_rhs => rw [hAeq]
    simp only [mul_add, ← mul_assoc, ← map_mul]
    rw [had]
    ring
  have hmul : C (A.coeff 1) = (C (A.coeff 1) * U + V * C (B.coeff 1)) * A := by
    calc C (A.coeff 1) = C (A.coeff 1) * (U * A + V * B) := by rw [hUV, mul_one]
      _ = C (A.coeff 1) * U * A + V * (C (A.coeff 1) * B) := by ring
      _ = (C (A.coeff 1) * U + V * C (B.coeff 1)) * A := by rw [hrel]; ring
  have hne : (C (A.coeff 1) * U + V * C (B.coeff 1)) * A ≠ 0 := by
    rw [← hmul]
    exact Polynomial.C_ne_zero.mpr ha
  have hnd := congrArg Polynomial.natDegree hmul
  rw [Polynomial.natDegree_C,
    Polynomial.natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne), hA] at hnd
  omega

/-- Any coprime rational map of degree $\max(\deg P, \deg Q) = 1$ is a nondegenerate Möbius
transformation on `OnePoint ℂ`. -/
theorem rationalSphereMap_eq_mobius_of_deg_eq_one {P Q : Polynomial ℂ}
    (hcop : IsCoprime P Q) (hdeg : max P.natDegree Q.natDegree = 1) :
    ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧ rationalSphereMap P Q = Complex.mobiusMap a b c d := by
  have hP1 : P.natDegree ≤ 1 := hdeg ▸ le_max_left _ _
  have hQ1 : Q.natDegree ≤ 1 := hdeg ▸ le_max_right _ _
  have hdet : P.coeff 1 * Q.coeff 0 - P.coeff 0 * Q.coeff 1 ≠ 0 := by
    rcases max_eq_iff.mp hdeg with ⟨hP, _⟩ | ⟨hQ, _⟩
    · exact det_ne_zero_of_isCoprime_deg_one_aux hcop hP hQ1
    · have h := det_ne_zero_of_isCoprime_deg_one_aux hcop.symm hQ hP1
      intro h0
      apply h
      linear_combination -h0
  refine ⟨P.coeff 1, P.coeff 0, Q.coeff 1, Q.coeff 0, hdet, ?_⟩
  have hPeq : P = C (P.coeff 1) * X + C (P.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one hP1
  have hQeq : Q = C (Q.coeff 1) * X + C (Q.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one hQ1
  funext p
  induction p using OnePoint.rec with
  | coe z =>
    rw [rationalSphereMap_coe, Complex.mobiusMap_coe]
    have hPz : P.eval z = P.coeff 1 * z + P.coeff 0 := by rw [hPeq]; simp
    have hQz : Q.eval z = Q.coeff 1 * z + Q.coeff 0 := by rw [hQeq]; simp
    rw [hPz, hQz]
  | infty =>
    rw [rationalSphereMap_infty, Complex.mobiusMap_infty]
    rcases max_eq_iff.mp hdeg with ⟨hP, _⟩ | ⟨hQ, _⟩
    · interval_cases hQ : Q.natDegree
      · have hc0 : Q.coeff 1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hP, hc0]
      · have hc : Q.coeff 1 = Q.leadingCoeff := by rw [Polynomial.leadingCoeff, hQ]
        have ha : P.coeff 1 = P.leadingCoeff := by rw [Polynomial.leadingCoeff, hP]
        have hQne : Q ≠ 0 := by intro h0; simp [h0] at hQ
        simp [hP, ha, hc, hQne]
    · interval_cases hP : P.natDegree
      · have ha0 : P.coeff 1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hc : Q.coeff 1 = Q.leadingCoeff := by rw [Polynomial.leadingCoeff, hQ]
        have hQne : Q ≠ 0 := by intro h0; simp [h0] at hQ
        simp [hQ, ha0, hc, hQne]
      · have hc : Q.coeff 1 = Q.leadingCoeff := by rw [Polynomial.leadingCoeff, hQ]
        have ha : P.coeff 1 = P.leadingCoeff := by rw [Polynomial.leadingCoeff, hP]
        have hQne : Q ≠ 0 := by intro h0; simp [h0] at hQ
        simp [hQ, ha, hc, hQne]

private lemma exists_root_of_natDegree_pos {F : Polynomial ℂ} (hdeg : 1 ≤ F.natDegree) :
    ∃ z : ℂ, F.eval z = 0 := by
  have hFne : F ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  obtain ⟨z, hz⟩ := Complex.exists_root (by
    rw [Polynomial.degree_eq_natDegree hFne]
    exact Nat.cast_pos.mpr hdeg)
  exact ⟨z, hz⟩

private lemma natDegree_eq_zero_of_derivative_eq_zero {F : Polynomial ℂ}
    (hd : F.derivative = 0) : F.natDegree = 0 := by
  by_contra hne
  have hpos : 0 < F.natDegree := Nat.pos_of_ne_zero hne
  have hFne : F ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have hcoeff := congrArg (fun p : Polynomial ℂ ↦ p.coeff (F.natDegree - 1)) hd
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hpos, Polynomial.coeff_zero,
    ← Polynomial.leadingCoeff, mul_eq_zero] at hcoeff
  rcases hcoeff with hlc | hcast
  · exact Polynomial.leadingCoeff_ne_zero.mpr hFne hlc
  · norm_cast at hcast

private lemma wronskian_ne_zero_of_isCoprime {P Q : Polynomial ℂ}
    (hcop : IsCoprime P Q) (hdeg : 2 ≤ max P.natDegree Q.natDegree) :
    P.derivative * Q - P * Q.derivative ≠ 0 := by
  intro hw
  have heq : P.derivative * Q = P * Q.derivative := sub_eq_zero.mp hw
  have hPdvd : P ∣ P.derivative := hcop.dvd_of_dvd_mul_right ⟨Q.derivative, heq⟩
  have hQdvd : Q ∣ Q.derivative :=
    hcop.symm.dvd_of_dvd_mul_right ⟨P.derivative, by rw [mul_comm, ← heq, mul_comm Q]⟩
  have hzero : ∀ {F : Polynomial ℂ}, F ∣ F.derivative → F.natDegree = 0 := by
    intro F hdvd
    by_cases hFd0 : F.derivative = 0
    · exact natDegree_eq_zero_of_derivative_eq_zero hFd0
    · by_contra hne
      have hpos : 0 < F.natDegree := Nat.pos_of_ne_zero hne
      have hle := Polynomial.natDegree_le_of_dvd hdvd hFd0
      rw [Polynomial.natDegree_derivative] at hle
      exact Nat.not_lt.mpr hle (Nat.sub_lt hpos Nat.zero_lt_one)
  have hP0 := hzero hPdvd
  have hQ0 := hzero hQdvd
  simp [hP0, hQ0] at hdeg

private lemma wronskian_natDegree_pos_of_ne_natDegree {A B : Polynomial ℂ}
    (hAne : A ≠ 0) (hBne : B ≠ 0) (hmax : 2 ≤ max A.natDegree B.natDegree)
    (hAB : A.natDegree ≠ B.natDegree) :
    1 ≤ (A.derivative * B - A * B.derivative).natDegree := by
  have hconst_case : ∀ {U V : Polynomial ℂ}, U ≠ 0 → V ≠ 0 → U.natDegree = 0 →
      2 ≤ V.natDegree → 1 ≤ (U.derivative * V - U * V.derivative).natDegree := by
    intro U V hUne hVne hU0 hV2
    obtain ⟨u, hu⟩ := Polynomial.natDegree_eq_zero.mp hU0
    have hune : u ≠ 0 := fun h ↦ hUne (by rw [← hu, h, map_zero])
    rw [← hu, Polynomial.derivative_C, zero_mul, zero_sub, Polynomial.natDegree_neg,
      Polynomial.natDegree_C_mul hune, Polynomial.natDegree_derivative]
    omega
  by_cases hA0 : A.natDegree = 0
  · exact hconst_case hAne hBne hA0 (by omega)
  by_cases hB0 : B.natDegree = 0
  · have hneg : A.derivative * B - A * B.derivative =
        -(B.derivative * A - B * A.derivative) := by ring
    rw [hneg, Polynomial.natDegree_neg]
    exact hconst_case hBne hAne hB0 (by omega)
  let k := A.natDegree + B.natDegree - 1
  have hcoeff_ne : (A.derivative * B - A * B.derivative).coeff k ≠ 0 := by
    rw [Polynomial.coeff_sub]
    have hc1 : (A.derivative * B).coeff k =
        (A.natDegree : ℂ) * A.leadingCoeff * B.leadingCoeff := by
      have hk1 : A.derivative.natDegree + B.natDegree = k := by
        rw [Polynomial.natDegree_derivative]; dsimp [k]; omega
      rw [← hk1, Polynomial.coeff_mul_add_eq_of_natDegree_le le_rfl le_rfl]
      change A.derivative.leadingCoeff * B.leadingCoeff = _
      rw [Polynomial.leadingCoeff_derivative, mul_comm A.leadingCoeff]
    have hc2 : (A * B.derivative).coeff k =
        A.leadingCoeff * ((B.natDegree : ℂ) * B.leadingCoeff) := by
      have hk2 : A.natDegree + B.derivative.natDegree = k := by
        rw [Polynomial.natDegree_derivative]; dsimp [k]; omega
      rw [← hk2, Polynomial.coeff_mul_add_eq_of_natDegree_le le_rfl le_rfl]
      change A.leadingCoeff * B.derivative.leadingCoeff = _
      rw [Polynomial.leadingCoeff_derivative, mul_comm B.leadingCoeff]
    rw [hc1, hc2]
    have hdiff : ((A.natDegree : ℂ) - (B.natDegree : ℂ)) *
        (A.leadingCoeff * B.leadingCoeff) ≠ 0 := by
      refine mul_ne_zero (sub_ne_zero.mpr ?_)
        (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hAne)
          (Polynomial.leadingCoeff_ne_zero.mpr hBne))
      exact Nat.cast_injective.ne hAB
    intro h0
    apply hdiff
    linear_combination h0
  have hk_le : k ≤ (A.derivative * B - A * B.derivative).natDegree :=
    Polynomial.le_natDegree_of_ne_zero hcoeff_ne
  dsimp [k] at hk_le
  omega

private lemma wronskian_natDegree_pos_of_isCoprime {P Q : Polynomial ℂ}
    (hcop : IsCoprime P Q) (hdeg : 2 ≤ max P.natDegree Q.natDegree) :
    1 ≤ (P.derivative * Q - P * Q.derivative).natDegree := by
  have hPne : P ≠ 0 := by
    intro h0; subst h0
    rw [Polynomial.natDegree_zero,
      Polynomial.natDegree_eq_zero_of_isUnit (isCoprime_zero_left.mp hcop)] at hdeg
    omega
  have hQne : Q ≠ 0 := by
    intro h0; subst h0
    rw [Polynomial.natDegree_zero,
      Polynomial.natDegree_eq_zero_of_isUnit (isCoprime_zero_right.mp hcop)] at hdeg
    omega
  by_cases hPQ : P.natDegree = Q.natDegree
  · let c := P.leadingCoeff / Q.leadingCoeff
    let R := P - C c * Q
    have hRne : R ≠ 0 := by
      intro hR0
      have hQdvdP : Q ∣ P := ⟨C c, by rw [sub_eq_zero.mp hR0, mul_comm]⟩
      have hQ0 := Polynomial.natDegree_eq_zero_of_isUnit
        (hcop.symm.isUnit_of_dvd' (dvd_refl Q) hQdvdP)
      simp [hPQ, hQ0] at hdeg
    have hR_lt : R.natDegree < Q.natDegree := by
      by_contra hge
      push Not at hge
      have hR_le : R.natDegree ≤ Q.natDegree := by
        simpa [R, hPQ] using
          (Polynomial.natDegree_sub_le P (C c * Q)).trans (max_le le_rfl (by
            rw [hPQ]; exact Polynomial.natDegree_C_mul_le c Q))
      have hReq_deg : R.natDegree = Q.natDegree := le_antisymm hR_le hge
      have hQlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQne
      have hRlc_zero : R.leadingCoeff = 0 := by
        rw [Polynomial.leadingCoeff, hReq_deg]
        dsimp [R, c]
        rw [Polynomial.coeff_C_mul, ← hPQ, ← Polynomial.leadingCoeff, hPQ,
          ← Polynomial.leadingCoeff, div_mul_cancel₀ _ hQlc, sub_self]
      exact Polynomial.leadingCoeff_ne_zero.mpr hRne hRlc_zero
    have hW_eq : P.derivative * Q - P * Q.derivative = R.derivative * Q - R * Q.derivative := by
      have hP_repr : P = R + C c * Q := (sub_add_cancel P (C c * Q)).symm
      rw [hP_repr]
      simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul]
      ring
    rw [hW_eq]
    exact wronskian_natDegree_pos_of_ne_natDegree hRne hQne (by omega) (Nat.ne_of_lt hR_lt)
  · exact wronskian_natDegree_pos_of_ne_natDegree hPne hQne hdeg hPQ

private lemma eq_C_mul_X_sub_C_pow_of_unique_root {F : Polynomial ℂ}
    (hdeg : 1 ≤ F.natDegree)
    (huniq : ∀ z₁ z₂ : ℂ, F.eval z₁ = 0 → F.eval z₂ = 0 → z₁ = z₂) :
    ∃ z₀ : ℂ, F = C F.leadingCoeff * (X - C z₀) ^ F.natDegree := by
  obtain ⟨z₀, hz₀⟩ := exists_root_of_natDegree_pos hdeg
  refine ⟨z₀, ?_⟩
  generalize hn : F.natDegree = n
  induction n generalizing F with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have hF1 : F = C (F.coeff 1) * X + C (F.coeff 0) :=
        Polynomial.eq_X_add_C_of_natDegree_le_one (by omega)
      have hev : F.coeff 1 * z₀ + F.coeff 0 = 0 := by
        have h := hz₀; rw [hF1] at h; simpa using h
      have hc0 : F.coeff 0 = -(F.coeff 1 * z₀) := eq_neg_of_add_eq_zero_right hev
      have hlc : F.leadingCoeff = F.coeff 1 := by rw [Polynomial.leadingCoeff, hn]
      rw [hlc, pow_one]
      conv_lhs => rw [hF1]
      rw [hc0, map_neg, map_mul, mul_sub]
      ring
    | succ k =>
      obtain ⟨G, hFG⟩ := Polynomial.dvd_iff_isRoot.mpr hz₀
      have hFne : F ≠ 0 := by intro h; simp [h] at hn
      have hGne : G ≠ 0 := right_ne_zero_of_mul (hFG ▸ hFne)
      have hGdeg : G.natDegree = k + 1 := by
        have hnd := congrArg Polynomial.natDegree hFG
        rw [hn, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z₀) hGne,
          Polynomial.natDegree_X_sub_C] at hnd
        omega
      have hGuniq : ∀ z₁ z₂ : ℂ, G.eval z₁ = 0 → G.eval z₂ = 0 → z₁ = z₂ := by
        intro z₁ z₂ h1 h2
        apply huniq
        · rw [hFG, Polynomial.eval_mul, h1, mul_zero]
        · rw [hFG, Polynomial.eval_mul, h2, mul_zero]
      have hGr0 : G.eval z₀ = 0 := by
        obtain ⟨w, hw⟩ := exists_root_of_natDegree_pos (by omega : 1 ≤ G.natDegree)
        have hFw : F.eval w = 0 := by rw [hFG, Polynomial.eval_mul, hw, mul_zero]
        rwa [← huniq w z₀ hFw hz₀]
      have hGeq := ih (by omega) hGuniq hGr0 hGdeg
      have hFlc : F.leadingCoeff = G.leadingCoeff := by
        rw [hFG, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X_sub_C, one_mul]
      conv_lhs => rw [hFG, hGeq, ← hFlc]
      rw [pow_succ']
      ring

private lemma exists_two_roots_C_mul_pow_sub_C {a r z₀ : ℂ} (ha : a ≠ 0) (hr : r ≠ 0)
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ z₁ z₂ : ℂ, z₁ ≠ z₂ ∧
      (C a * (X - C z₀) ^ d - C r).eval z₁ = 0 ∧
      (C a * (X - C z₀) ^ d - C r).eval z₂ = 0 := by
  obtain ⟨u, hu⟩ := exists_root_of_natDegree_pos (F := X ^ d - C (r / a)) (by
    rw [Polynomial.natDegree_X_pow_sub_C]; omega)
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    sub_eq_zero] at hu
  have hune : u ≠ 0 := fun h0 ↦ div_ne_zero hr ha (by rw [← hu, h0, zero_pow (by omega)])
  let Φ : Polynomial ℂ := ∑ i ∈ Finset.range d, X ^ i
  have hΦ_deg : Φ.natDegree = d - 1 := by
    dsimp [Φ]
    have hsplit : d = (d - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ d)).symm
    rw [hsplit, Finset.sum_range_succ, add_comm]
    have hlt : (∑ i ∈ Finset.range (d - 1), (X : Polynomial ℂ) ^ i).natDegree <
        ((X : Polynomial ℂ) ^ (d - 1)).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      apply lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _)
      rw [Finset.fold_max_lt]
      refine ⟨by omega, fun i hi ↦ ?_⟩
      rw [Finset.mem_range] at hi
      dsimp [Function.comp]
      rw [Polynomial.natDegree_X_pow]
      omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    omega
  obtain ⟨ζ, hζ⟩ := exists_root_of_natDegree_pos (by omega : 1 ≤ Φ.natDegree)
  have hζ_pow : ζ ^ d = 1 := by
    have hgeom : (ζ - 1) * Φ.eval ζ = ζ ^ d - 1 := by simpa [Φ] using mul_geom_sum ζ d
    rw [hζ, mul_zero] at hgeom
    exact sub_eq_zero.mp hgeom.symm
  have hζ_ne_one : ζ ≠ 1 := by
    intro h1
    have hev : Φ.eval 1 = (d : ℂ) := by simp [Φ]
    rw [h1, hev] at hζ
    exact Nat.cast_ne_zero.mpr (by omega : d ≠ 0) hζ
  refine ⟨z₀ + u, z₀ + ζ * u, ?_, ?_, ?_⟩
  · intro heq
    have hmul : (ζ - 1) * u = 0 := by linear_combination -heq
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact hζ_ne_one (sub_eq_zero.mp h1)
    · exact hune h2
  · simp [hu, mul_div_cancel₀ _ ha]
  · simp [mul_pow, hζ_pow, hu, mul_div_cancel₀ _ ha]

private lemma not_injective_rationalSphereMap_of_two_le_deg {P Q : Polynomial ℂ}
    (hcop : IsCoprime P Q) (hdeg : 2 ≤ max P.natDegree Q.natDegree) :
    ¬ Function.Injective (rationalSphereMap P Q) := by
  intro hinj
  have hPne : P ≠ 0 := by
    intro h0; subst h0
    rw [Polynomial.natDegree_zero,
      Polynomial.natDegree_eq_zero_of_isUnit (isCoprime_zero_left.mp hcop)] at hdeg
    omega
  have hQne : Q ≠ 0 := by
    intro h0; subst h0
    rw [Polynomial.natDegree_zero,
      Polynomial.natDegree_eq_zero_of_isUnit (isCoprime_zero_right.mp hcop)] at hdeg
    omega
  have hQ_uniq : ∀ z₁ z₂ : ℂ, Q.eval z₁ = 0 → Q.eval z₂ = 0 → z₁ = z₂ := by
    intro z₁ z₂ h1 h2
    exact OnePoint.coe_eq_coe.mp (hinj (by simp [h1, h2]))
  by_cases hQ0 : Q.natDegree = 0
  · obtain ⟨q₀, hq₀⟩ := Polynomial.natDegree_eq_zero.mp hQ0
    have hq₀_ne : q₀ ≠ 0 := fun h ↦ hQne (by rw [← hq₀, h, map_zero])
    have hP_uniq : ∀ z₁ z₂ : ℂ, P.eval z₁ = 0 → P.eval z₂ = 0 → z₁ = z₂ := by
      intro z₁ z₂ h1 h2
      exact OnePoint.coe_eq_coe.mp (hinj (by simp [← hq₀, hq₀_ne, h1, h2]))
    obtain ⟨z₀, hP_pow⟩ := eq_C_mul_X_sub_C_pow_of_unique_root (by omega) hP_uniq
    obtain ⟨z₁, z₂, hz12, hr1, hr2⟩ := exists_two_roots_C_mul_pow_sub_C
      (Polynomial.leadingCoeff_ne_zero.mpr hPne) hq₀_ne (by omega : 2 ≤ P.natDegree)
    rw [← hP_pow] at hr1 hr2
    have h1 : P.eval z₁ / q₀ = 1 :=
      (div_eq_one_iff_eq hq₀_ne).mpr (sub_eq_zero.mp (by simpa using hr1))
    have h2 : P.eval z₂ / q₀ = 1 :=
      (div_eq_one_iff_eq hq₀_ne).mpr (sub_eq_zero.mp (by simpa using hr2))
    exact hz12 (OnePoint.coe_eq_coe.mp (hinj (by simp [← hq₀, hq₀_ne, h1, h2])))
  · have hQ1 : 1 ≤ Q.natDegree := Nat.pos_of_ne_zero hQ0
    obtain ⟨zQ, hzQ⟩ := eq_C_mul_X_sub_C_pow_of_unique_root hQ1 hQ_uniq
    have hQzQ : Q.eval zQ = 0 := by rw [hzQ]; simp [zero_pow (by omega : Q.natDegree ≠ 0)]
    have hltPQ : ¬ Q.natDegree < P.natDegree := fun hlt ↦
      OnePoint.coe_ne_infty zQ (hinj (by simp [hQzQ, hlt]))
    let c : ℂ := if P.natDegree < Q.natDegree then 0 else P.leadingCoeff / Q.leadingCoeff
    have hinf_eq : rationalSphereMap P Q ∞ = (c : OnePoint ℂ) := by
      rw [rationalSphereMap_infty, ite_eq_right_iff.mpr (fun h ↦ absurd h hltPQ)]
      split_ifs with hPQ <;> simp [c, hPQ]
    let R := P - C c * Q
    have hR_no_root : ∀ z : ℂ, R.eval z ≠ 0 := by
      intro z hRz
      have hPz : P.eval z = c * Q.eval z := by
        dsimp [R] at hRz; simp only [Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_C] at hRz
        exact sub_eq_zero.mp hRz
      have hQz_ne : Q.eval z ≠ 0 := by
        intro hQz
        rw [hQz, mul_zero] at hPz
        obtain ⟨U, V, hUV⟩ := hcop
        have h1 := congrArg (Polynomial.eval z) hUV
        simp [hPz, hQz] at h1
      have heq : rationalSphereMap P Q (z : OnePoint ℂ) = rationalSphereMap P Q ∞ := by
        rw [hinf_eq]
        simp [hQz_ne, hPz, mul_div_cancel_right₀ _ hQz_ne]
      exact OnePoint.coe_ne_infty z (hinj heq)
    have hRne : R ≠ 0 := fun hR0 ↦ hR_no_root 0 (by simp [hR0])
    have hR0 : R.natDegree = 0 := by
      by_contra hRpos
      obtain ⟨z, hz⟩ := exists_root_of_natDegree_pos (Nat.pos_of_ne_zero hRpos)
      exact hR_no_root z hz
    obtain ⟨r₀, hr₀⟩ := Polynomial.natDegree_eq_zero.mp hR0
    have hr₀_ne : r₀ ≠ 0 := fun h ↦ hRne (by rw [← hr₀, h, map_zero])
    obtain ⟨z₁, z₂, hz12, hr1, hr2⟩ := exists_two_roots_C_mul_pow_sub_C
      (Polynomial.leadingCoeff_ne_zero.mpr hQne) hr₀_ne (by omega : 2 ≤ Q.natDegree)
    rw [← hzQ] at hr1 hr2
    have hQ1_ne : Q.eval z₁ ≠ 0 := fun h0 ↦ by have := hr1; simp [h0, hr₀_ne] at this
    have hQ2_ne : Q.eval z₂ ≠ 0 := fun h0 ↦ by have := hr2; simp [h0, hr₀_ne] at this
    have hP1_eq : P.eval z₁ = (c + 1) * Q.eval z₁ := by
      have hR1 : P.eval z₁ - c * Q.eval z₁ = r₀ := by
        have := congrArg (Polynomial.eval z₁) hr₀; simpa [R] using this.symm
      have hQ1_val : Q.eval z₁ = r₀ := sub_eq_zero.mp (by simpa using hr1)
      linear_combination hR1 - hQ1_val
    have hP2_eq : P.eval z₂ = (c + 1) * Q.eval z₂ := by
      have hR2 : P.eval z₂ - c * Q.eval z₂ = r₀ := by
        have := congrArg (Polynomial.eval z₂) hr₀; simpa [R] using this.symm
      have hQ2_val : Q.eval z₂ = r₀ := sub_eq_zero.mp (by simpa using hr2)
      linear_combination hR2 - hQ2_val
    have heq : rationalSphereMap P Q (z₁ : OnePoint ℂ) =
        rationalSphereMap P Q (z₂ : OnePoint ℂ) := by
      simp [hQ1_ne, hQ2_ne, hP1_eq, hP2_eq, mul_div_cancel_right₀ _ hQ1_ne,
        mul_div_cancel_right₀ _ hQ2_ne]
    exact hz12 (OnePoint.coe_eq_coe.mp (hinj heq))

/-- Any coprime rational map of degree $\max(\deg P, \deg Q) \ge 2$ fails to be injective on
`OnePoint ℂ` and possesses at least one branch point: a finite critical point where
$P'Q - PQ' = 0$ with $Q \ne 0$, a multiple pole where $Q = Q' = 0$, or a branch point at
$\infty$ of order $\deg P - \deg Q \ge 2$. -/
theorem rationalSphereMap_has_branch_point_of_two_le_deg {P Q : Polynomial ℂ}
    (hcop : IsCoprime P Q) (hdeg : 2 ≤ max P.natDegree Q.natDegree) :
    ¬ Function.Injective (rationalSphereMap P Q) ∧
      ((∃ z₀ : ℂ, (P.derivative * Q - P * Q.derivative).eval z₀ = 0 ∧ Q.eval z₀ ≠ 0) ∨
        (∃ z₀ : ℂ, Q.eval z₀ = 0 ∧ Q.derivative.eval z₀ = 0) ∨
        2 ≤ (P.natDegree : ℤ) - Q.natDegree) := by
  refine ⟨not_injective_rationalSphereMap_of_two_le_deg hcop hdeg, ?_⟩
  let W := P.derivative * Q - P * Q.derivative
  obtain ⟨z₀, hz₀⟩ := exists_root_of_natDegree_pos (wronskian_natDegree_pos_of_isCoprime hcop hdeg)
  by_cases hQz₀ : Q.eval z₀ = 0
  · refine Or.inr (Or.inl ⟨z₀, hQz₀, ?_⟩)
    have hWz₀ : P.derivative.eval z₀ * Q.eval z₀ - P.eval z₀ * Q.derivative.eval z₀ = 0 := by
      simpa [W] using hz₀
    rw [hQz₀, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at hWz₀
    rcases hWz₀ with hPz₀ | hQdz₀
    · obtain ⟨U, V, hUV⟩ := hcop
      have h1 := congrArg (Polynomial.eval z₀) hUV
      simp [hPz₀, hQz₀] at h1
    · exact hQdz₀
  · exact Or.inl ⟨z₀, hz₀, hQz₀⟩

private lemma tendsto_norm_coclosedCompact_atTop_pullpush :
    Tendsto (fun z : ℂ ↦ ‖z‖) (coclosedCompact ℂ) atTop := by
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
    tendsto_norm_atTop_iff_cobounded]
  exact tendsto_id

private lemma tendsto_inv_pow_coclosedCompact {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun z : ℂ ↦ (z ^ k)⁻¹) (coclosedCompact ℂ) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_inv, norm_pow]
  exact tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop (by omega : k ≠ 0)).comp tendsto_norm_coclosedCompact_atTop_pullpush)

private lemma tendsto_eval_div_pow_natDegree (A : Polynomial ℂ) :
    Tendsto (fun z : ℂ ↦ A.eval z / z ^ A.natDegree) (coclosedCompact ℂ) (𝓝 A.leadingCoeff) := by
  have hzero_ev : ∀ᶠ z : ℂ in coclosedCompact ℂ, z ≠ 0 := by
    filter_upwards [tendsto_norm_coclosedCompact_atTop_pullpush.eventually_gt_atTop 0] with z hz
    exact norm_pos_iff.mp hz
  have hsum_zero : ∀ n ≤ A.natDegree,
      Tendsto (fun z : ℂ ↦ ∑ i ∈ Finset.range n, A.coeff i * (z ^ (A.natDegree - i))⁻¹)
        (coclosedCompact ℂ) (𝓝 0) := by
    intro n hn
    induction n with
    | zero => simp
    | succ m ih =>
      simp_rw [Finset.sum_range_succ]
      simpa only [add_zero, mul_zero] using (ih (by omega)).add
        (tendsto_const_nhds.mul (tendsto_inv_pow_coclosedCompact (by omega)))
  have hsum : Tendsto (fun z : ℂ ↦
      (∑ i ∈ Finset.range A.natDegree, A.coeff i * (z ^ (A.natDegree - i))⁻¹) + A.leadingCoeff)
      (coclosedCompact ℂ) (𝓝 A.leadingCoeff) := by
    simpa only [zero_add] using (hsum_zero A.natDegree le_rfl).add tendsto_const_nhds
  refine hsum.congr' (hzero_ev.mono fun z hz ↦ ?_)
  dsimp only
  symm
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_div, Finset.sum_div,
    mul_div_cancel_right₀ _ (pow_ne_zero A.natDegree hz), Polynomial.leadingCoeff]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ A.natDegree := (Finset.mem_range.mp hi).le
  have hpow : z ^ A.natDegree = z ^ i * z ^ (A.natDegree - i) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [hpow]
  field_simp [pow_ne_zero i hz, pow_ne_zero (A.natDegree - i) hz]

private lemma tendsto_coe_infty_of_tendsto_norm {α : Type*} {l : Filter α} {g : α → ℂ}
    (hg : Tendsto (fun a ↦ ‖g a‖) l atTop) :
    Tendsto (fun a ↦ (g a : OnePoint ℂ)) l (𝓝 (∞ : OnePoint ℂ)) :=
  OnePoint.tendsto_coe_infty.comp
    (by rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
        exact tendsto_norm_atTop_iff_cobounded.mp hg)

/-- Every coprime rational self-map `rationalSphereMap P Q` with `Q ≠ 0` is continuous on
`OnePoint ℂ`. -/
theorem continuous_rationalSphereMap {P Q : Polynomial ℂ} (hcop : IsCoprime P Q) (hQ : Q ≠ 0) :
    Continuous (rationalSphereMap P Q) := by
  have hroots : {z : ℂ | Q.eval z = 0}.Finite := by
    refine (Q.roots.toFinset.finite_toSet).subset fun z hz ↦ ?_
    simp only [Set.mem_ofPred_eq] at hz
    simp [Polynomial.mem_roots hQ, Polynomial.IsRoot.def, hz]
  rw [OnePoint.continuous_iff]
  refine ⟨?_, continuous_iff_continuousAt.mpr fun z ↦ ?_⟩
  · -- Continuity at `∞`.
    have hQev : ∀ᶠ z : ℂ in coclosedCompact ℂ, Q.eval z ≠ 0 := by
      rw [coclosedCompact_eq_cocompact, Filter.hasBasis_cocompact.eventually_iff]
      exact ⟨{z : ℂ | Q.eval z = 0}, hroots.isCompact, fun z hz ↦ hz⟩
    have heq : (fun z : ℂ ↦ rationalSphereMap P Q (z : OnePoint ℂ)) =ᶠ[coclosedCompact ℂ]
        fun z : ℂ ↦ ((P.eval z / Q.eval z : ℂ) : OnePoint ℂ) :=
      hQev.mono fun z hz ↦ by simp [hz]
    rw [tendsto_congr' heq, rationalSphereMap_infty]
    by_cases hP : P = 0
    · subst hP
      have hQ0 : Q.natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit (isCoprime_zero_left.mp hcop)
      simp only [Polynomial.eval_zero, zero_div, Polynomial.natDegree_zero, hQ0, lt_self_iff_false,
        ↓reduceIte, Polynomial.leadingCoeff_zero]
      exact tendsto_const_nhds
    · have hQlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
      have hPlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
      have hratio : Tendsto (fun z : ℂ ↦ (P.eval z / z ^ P.natDegree) /
          (Q.eval z / z ^ Q.natDegree)) (coclosedCompact ℂ) (𝓝 (P.leadingCoeff / Q.leadingCoeff)) :=
        (tendsto_eval_div_pow_natDegree P).div (tendsto_eval_div_pow_natDegree Q) hQlc
      have hz0 : ∀ᶠ z : ℂ in coclosedCompact ℂ, z ≠ 0 := by
        filter_upwards [tendsto_norm_coclosedCompact_atTop_pullpush.eventually_gt_atTop 0] with z hz
        exact norm_pos_iff.mp hz
      split_ifs with hQP hPQ
      · -- `Q.natDegree < P.natDegree`: `‖P(z) / Q(z)‖ → ∞`.
        refine tendsto_coe_infty_of_tendsto_norm ?_
        have hnorm_ratio : Tendsto (fun z : ℂ ↦ ‖(P.eval z / z ^ P.natDegree) /
            (Q.eval z / z ^ Q.natDegree)‖) (coclosedCompact ℂ)
            (𝓝 ‖P.leadingCoeff / Q.leadingCoeff‖) := hratio.norm
        have hpos : 0 < ‖P.leadingCoeff / Q.leadingCoeff‖ :=
          norm_pos_iff.mpr (div_ne_zero hPlc hQlc)
        have hpow : Tendsto (fun z : ℂ ↦ ‖z‖ ^ (P.natDegree - Q.natDegree))
            (coclosedCompact ℂ) atTop :=
          (tendsto_pow_atTop (by omega : P.natDegree - Q.natDegree ≠ 0)).comp
            tendsto_norm_coclosedCompact_atTop_pullpush
        have hprod := Filter.Tendsto.pos_mul_atTop hpos hnorm_ratio hpow
        refine hprod.congr' (hz0.mono fun z hz ↦ ?_)
        have hpow_eq : z ^ P.natDegree = z ^ Q.natDegree * z ^ (P.natDegree - Q.natDegree) := by
          rw [← pow_add, Nat.add_sub_of_le hQP.le]
        rw [← norm_pow, ← norm_mul]
        congr 1
        rw [hpow_eq]
        field_simp [pow_ne_zero Q.natDegree hz, pow_ne_zero (P.natDegree - Q.natDegree) hz]
      · -- `P.natDegree < Q.natDegree`: `P(z) / Q(z) → 0`.
        refine OnePoint.continuous_coe.continuousAt.tendsto.comp ?_
        have hinv := tendsto_inv_pow_coclosedCompact (k := Q.natDegree - P.natDegree) (by omega)
        have hprod : Tendsto (fun z : ℂ ↦ ((P.eval z / z ^ P.natDegree) /
            (Q.eval z / z ^ Q.natDegree)) * (z ^ (Q.natDegree - P.natDegree))⁻¹)
            (coclosedCompact ℂ) (𝓝 ((P.leadingCoeff / Q.leadingCoeff) * 0)) := hratio.mul hinv
        rw [mul_zero] at hprod
        refine hprod.congr' (hz0.mono fun z hz ↦ ?_)
        have hpow_eq : z ^ Q.natDegree = z ^ P.natDegree * z ^ (Q.natDegree - P.natDegree) := by
          rw [← pow_add, Nat.add_sub_of_le hPQ.le]
        rw [hpow_eq]
        field_simp [pow_ne_zero P.natDegree hz, pow_ne_zero (Q.natDegree - P.natDegree) hz]
      · -- `P.natDegree = Q.natDegree`: `P(z) / Q(z) → P.leadingCoeff / Q.leadingCoeff`.
        have hdeg : P.natDegree = Q.natDegree := by omega
        refine OnePoint.continuous_coe.continuousAt.tendsto.comp ?_
        refine hratio.congr' (hz0.mono fun z hz ↦ ?_)
        rw [hdeg, div_div_div_cancel_right₀ (pow_ne_zero Q.natDegree hz)]
  · -- Continuity at finite `z : ℂ`.
    by_cases hQz : Q.eval z = 0
    · have hPz : P.eval z ≠ 0 := by
        intro hP0
        obtain ⟨U, V, hUV⟩ := hcop
        have h1 := congrArg (Polynomial.eval z) hUV
        simp [hP0, hQz] at h1
      rw [← continuousWithinAt_compl_self, ContinuousWithinAt, rationalSphereMap_coe,
        ite_eq_left_iff.mpr (fun h ↦ absurd hQz h)]
      have hQne_ev : ∀ᶠ w : ℂ in 𝓝[≠] z, Q.eval w ≠ 0 := by
        have hcl : IsClosed ({w : ℂ | Q.eval w = 0} \ {z}) := hroots.sdiff.isClosed
        filter_upwards [nhdsWithin_le_nhds (hcl.compl_mem_nhds (fun h ↦ h.2 rfl)),
          self_mem_nhdsWithin] with w hw hwz hQ0
        exact hw ⟨hQ0, hwz⟩
      have heq : (fun w : ℂ ↦ rationalSphereMap P Q (w : OnePoint ℂ)) =ᶠ[𝓝[≠] z]
          fun w : ℂ ↦ ((P.eval w / Q.eval w : ℂ) : OnePoint ℂ) :=
        hQne_ev.mono fun w hw ↦ by simp [hw]
      rw [tendsto_congr' heq]
      refine tendsto_coe_infty_of_tendsto_norm ?_
      have hPnorm : Tendsto (fun w : ℂ ↦ ‖P.eval w‖) (𝓝[≠] z) (𝓝 ‖P.eval z‖) :=
        ((P.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).norm)
      have hQnorm : Tendsto (fun w : ℂ ↦ ‖Q.eval w‖) (𝓝[≠] z) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have h0 : Tendsto (fun w : ℂ ↦ ‖Q.eval w‖) (𝓝[≠] z) (𝓝 ‖Q.eval z‖) :=
            (Q.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).norm
          simpa [hQz] using h0
        · exact hQne_ev.mono fun w hw ↦ norm_pos_iff.mpr hw
      have hdiv := Filter.Tendsto.pos_mul_atTop (norm_pos_iff.mpr hPz) hPnorm
        (tendsto_inv_nhdsGT_zero.comp hQnorm)
      refine hdiv.congr fun w ↦ ?_
      rw [norm_div, div_eq_mul_inv]; rfl
    · have hopen : IsOpen {w : ℂ | Q.eval w ≠ 0} :=
        isOpen_ne.preimage Q.continuous
      have heq : (fun w : ℂ ↦ rationalSphereMap P Q (w : OnePoint ℂ)) =ᶠ[𝓝 z]
          fun w : ℂ ↦ ((P.eval w / Q.eval w : ℂ) : OnePoint ℂ) :=
        Filter.eventually_of_mem (hopen.mem_nhds hQz) fun w hw ↦ by
          simp only [Set.mem_ofPred_eq] at hw
          simp [hw]
      exact (OnePoint.continuous_coe.continuousAt.comp
        (P.continuous.continuousAt.div Q.continuous.continuousAt hQz)).congr heq.symm

/-- **Rationality of maps conformal away from finitely many points (Ahlfors, §4.3.2):**
every continuous self-map `f : OnePoint ℂ → OnePoint ℂ` that is complex-differentiable away from a
finite set `S` and not identically `∞` is a coprime rational map `rationalSphereMap P Q` with
`Q ≠ 0`. -/
theorem exists_rationalSphereMap_of_mdifferentiableAt_compl_finite
    {f : OnePoint ℂ → OnePoint ℂ} (hf_cont : Continuous f)
    {S : Set (OnePoint ℂ)} (hS : S.Finite)
    (hf_diff : ∀ p ∉ S, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p)
    (hf_ne : ∃ p, f p ≠ (∞ : OnePoint ℂ)) :
    ∃ P Q : Polynomial ℂ, IsCoprime P Q ∧ Q ≠ 0 ∧ f = rationalSphereMap P Q := by
  have hf_all : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := fun p ↦ by
    refine TauCeti.mdifferentiableAt_of_continuousAt_of_eventually_nhdsNE
      hf_cont.continuousAt ?_
    have hcl : IsClosed (S \ {p}) := hS.sdiff.isClosed
    filter_upwards [nhdsWithin_le_nhds (hcl.compl_mem_nhds (fun h ↦ h.2 rfl)),
      self_mem_nhdsWithin] with q hq hqp
    exact hf_diff q fun hqS ↦ hq ⟨hqS, hqp⟩
  let F : TauCeti.RiemannSurface.MeromorphicFunction (OnePoint ℂ) :=
    ⟨f, hf_all, fun h ↦ by obtain ⟨p, hp⟩ := hf_ne; exact hp (congrFun h p)⟩
  obtain ⟨r, hr⟩ := TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv.surjective F
  refine ⟨r.num, r.denom, r.isCoprime_num_denom, r.denom_ne_zero, ?_⟩
  have hcont_rat : Continuous (rationalSphereMap r.num r.denom) :=
    continuous_rationalSphereMap r.isCoprime_num_denom r.denom_ne_zero
  let bad : Set (OnePoint ℂ) :=
    (((↑) : ℂ → OnePoint ℂ) '' {z : ℂ | r.denom.eval z = 0}) ∪ {(∞ : OnePoint ℂ)}
  have hbad_fin : bad.Finite := by
    refine (((r.denom.roots.toFinset.finite_toSet).subset fun z hz ↦ ?_).image _).union
      (Set.finite_singleton ∞)
    simp only [Set.mem_ofPred_eq] at hz
    simp [Polynomial.mem_roots r.denom_ne_zero, Polynomial.IsRoot.def, hz]
  have hdense : Dense badᶜ := by
    rw [dense_iff_inter_open]
    intro U hU hUne
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hUsub : U ⊆ bad := fun x hx ↦ by
      by_contra hxc
      exact Set.eq_empty_iff_forall_notMem.mp hemp x ⟨hx, hxc⟩
    obtain ⟨x, hx⟩ := hUne
    have hxU : x ∈ U := hx
    have hfinU : U.Finite := hbad_fin.subset hUsub
    -- Any nonempty open subset of `OnePoint ℂ` contains a nonempty open subset of `ℂ`, hence is
    -- infinite.
    have hVopen : IsOpen (((↑) : ℂ → OnePoint ℂ) ⁻¹' U) := hU.preimage OnePoint.continuous_coe
    have hVne : (((↑) : ℂ → OnePoint ℂ) ⁻¹' U).Nonempty := by
      by_contra hVemp
      rw [Set.not_nonempty_iff_eq_empty] at hVemp
      have hUinf : U ⊆ {∞} := fun y hy ↦ by
        induction y using OnePoint.rec with
        | infty => rfl
        | coe z => exact False.elim (Set.eq_empty_iff_forall_notMem.mp hVemp z hy)
      have hEqInf : U = {∞} := Set.Subset.antisymm hUinf (Set.singleton_subset_iff.mpr (by
        have := hUinf hxU; rwa [Set.mem_singleton_iff.mp this] at hxU))
      rw [hEqInf] at hU
      have hmem : (∞ : OnePoint ℂ) ∈ ({∞} : Set (OnePoint ℂ)) := rfl
      have hnhds := hU.mem_nhds hmem
      have hcomp := (OnePoint.nhds_infty_eq (X := ℂ) ▸ hnhds)
      rw [Filter.mem_sup] at hcomp
      have hccl : ({∞} : Set (OnePoint ℂ)) ∈
          Filter.map ((↑) : ℂ → OnePoint ℂ) (coclosedCompact ℂ) := hcomp.1
      rw [Filter.mem_map] at hccl
      have hemp_c : ((↑) : ℂ → OnePoint ℂ) ⁻¹' {∞} = ∅ := by ext z; simp
      rw [hemp_c] at hccl
      exact Filter.empty_notMem (coclosedCompact ℂ) hccl
    obtain ⟨z₀, hz₀⟩ := hVne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVopen z₀ hz₀
    have hinf_ball : (Metric.ball z₀ ε).Infinite := by
      refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ z₀ + ((ε / (n + 2) : ℝ) : ℂ))
        (fun m n hmn ↦ ?_) fun n ↦ ?_
      · have h1 : ((ε / (m + 2) : ℝ) : ℂ) = ((ε / (n + 2) : ℝ) : ℂ) := add_left_cancel hmn
        have h2 : ε / (m + 2 : ℝ) = ε / (n + 2 : ℝ) := Complex.ofReal_injective h1
        have hm : (m + 2 : ℝ) ≠ 0 := by positivity
        have hn : (n + 2 : ℝ) ≠ 0 := by positivity
        have h3 : (m + 2 : ℝ) = (n + 2 : ℝ) := by
          have := (div_eq_div_iff hm hn).mp h2
          exact mul_left_cancel₀ hε.ne' (by linarith)
        exact Nat.cast_injective (by linarith : (m : ℝ) = (n : ℝ))
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        exact div_lt_self hε (by linarith : (1 : ℝ) < (n : ℝ) + 2)
    exact hinf_ball ((hfinU.preimage OnePoint.coe_injective.injOn).subset hball)
  refine hf_cont.ext_on hdense hcont_rat fun p hp ↦ ?_
  induction p using OnePoint.rec with
  | infty => exact False.elim (hp (Or.inr rfl))
  | coe z =>
    have hQz : r.denom.eval z ≠ 0 := fun h0 ↦ hp (Or.inl ⟨z, h0, rfl⟩)
    have hF : F (z : OnePoint ℂ) = f (z : OnePoint ℂ) := rfl
    rw [← hF, ← hr, TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv_apply_coe r hQz,
      rationalSphereMap_coe, ite_eq_right_iff.mpr (fun h ↦ absurd h hQz),
      RatFunc.eval, Polynomial.eval₂_id, Polynomial.eval₂_id]

/-- **Conformal self-map dichotomy (Ahlfors, §4.3.2):** every non-constant continuous self-map
`f : OnePoint ℂ → OnePoint ℂ` that is complex-differentiable outside a finite set `S` is either a
nondegenerate Möbius transformation or fails to be injective and possesses a branch point. -/
theorem mobius_or_branch_point_of_mdifferentiableAt_compl_finite
    {f : OnePoint ℂ → OnePoint ℂ} (hf_cont : Continuous f)
    {S : Set (OnePoint ℂ)} (hS : S.Finite)
    (hf_diff : ∀ p ∉ S, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p)
    (hf_nc : ∃ p q, f p ≠ f q) :
    (∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧ f = Complex.mobiusMap a b c d) ∨
      (¬ Function.Injective f ∧ ∃ P Q : Polynomial ℂ, IsCoprime P Q ∧ Q ≠ 0 ∧
        2 ≤ max P.natDegree Q.natDegree ∧ f = rationalSphereMap P Q ∧
        ((∃ z₀ : ℂ, (P.derivative * Q - P * Q.derivative).eval z₀ = 0 ∧ Q.eval z₀ ≠ 0) ∨
          (∃ z₀ : ℂ, Q.eval z₀ = 0 ∧ Q.derivative.eval z₀ = 0) ∨
          2 ≤ (P.natDegree : ℤ) - Q.natDegree)) := by
  have hf_ne : ∃ p, f p ≠ (∞ : OnePoint ℂ) := by
    obtain ⟨p, q, hpq⟩ := hf_nc
    by_cases hp : f p = ∞
    · exact ⟨q, fun hq ↦ hpq (hp.trans hq.symm)⟩
    · exact ⟨p, hp⟩
  obtain ⟨P, Q, hcop, hQ, rfl⟩ :=
    exists_rationalSphereMap_of_mdifferentiableAt_compl_finite hf_cont hS hf_diff hf_ne
  have hdeg_pos : 1 ≤ max P.natDegree Q.natDegree := by
    by_contra hlt
    have hP0 : P.natDegree = 0 := by omega
    have hQ0 : Q.natDegree = 0 := by omega
    obtain ⟨p₀, hp₀⟩ := Polynomial.natDegree_eq_zero.mp hP0
    obtain ⟨q₀, hq₀⟩ := Polynomial.natDegree_eq_zero.mp hQ0
    have hq₀_ne : q₀ ≠ 0 := fun h ↦ hQ (by rw [← hq₀, h, map_zero])
    have hconst : ∀ x : OnePoint ℂ, rationalSphereMap P Q x = ((p₀ / q₀ : ℂ) : OnePoint ℂ) := by
      intro x
      induction x using OnePoint.rec with
      | infty =>
        rw [rationalSphereMap_infty, hP0, hQ0]
        simp [← hp₀, ← hq₀]
      | coe z =>
        rw [rationalSphereMap_coe, ← hp₀, ← hq₀]
        simp [hq₀_ne]
    obtain ⟨p, q, hpq⟩ := hf_nc
    exact hpq ((hconst p).trans (hconst q).symm)
  by_cases h1 : max P.natDegree Q.natDegree = 1
  · exact Or.inl (rationalSphereMap_eq_mobius_of_deg_eq_one hcop h1)
  · have h2 : 2 ≤ max P.natDegree Q.natDegree := by omega
    obtain ⟨hninj, hbr⟩ := rationalSphereMap_has_branch_point_of_two_le_deg hcop h2
    exact Or.inr ⟨hninj, P, Q, hcop, hQ, h2, rfl, hbr⟩

end RationalMaps

/-! ### Cayley Quarter-Turn and Exponential Variant Map -/

section CayleyAndExponential

/-- The Cayley Möbius transformation $M(z) = (1 + z)/(1 - z)$, a $\pi/2$-rotation of the Riemann
sphere fixing $\pm i$. -/
noncomputable def cayleyQuarterTurn : OnePoint ℂ → OnePoint ℂ :=
  Complex.mobiusMap 1 1 (-1) 1

theorem cayleyQuarterTurn_def :
    cayleyQuarterTurn = Complex.mobiusMap 1 1 (-1) 1 := rfl

@[simp, grind =]
theorem cayleyQuarterTurn_coe (z : ℂ) :
    cayleyQuarterTurn (z : OnePoint ℂ) =
      if (1 : ℂ) - z = 0 then ∞ else (((1 + z) / (1 - z) : ℂ) : OnePoint ℂ) := by
  rw [cayleyQuarterTurn_def, Complex.mobiusMap_coe]
  have hden : (-1 : ℂ) * z + 1 = 1 - z := by ring
  have hnum : (1 : ℂ) * z + 1 = 1 + z := by ring
  rw [hden, hnum]

@[simp, grind =]
theorem cayleyQuarterTurn_infty :
    cayleyQuarterTurn ∞ = ((-1 : ℂ) : OnePoint ℂ) := by
  rw [cayleyQuarterTurn_def, Complex.mobiusMap_infty]
  norm_num

/-- `cayleyQuarterTurn` maps `0` to `1`. -/
theorem cayleyQuarterTurn_zero :
    cayleyQuarterTurn ((0 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
  simp

/-- `cayleyQuarterTurn` maps `1` to `∞`. -/
theorem cayleyQuarterTurn_one :
    cayleyQuarterTurn ((1 : ℂ) : OnePoint ℂ) = ∞ := by
  simp

/-- `cayleyQuarterTurn` maps `-1` to `0`. -/
theorem cayleyQuarterTurn_neg_one :
    cayleyQuarterTurn ((-1 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
  rw [cayleyQuarterTurn_coe]
  norm_num

/-- `cayleyQuarterTurn` fixes `Complex.I`. -/
theorem cayleyQuarterTurn_I :
    cayleyQuarterTurn (Complex.I : OnePoint ℂ) = (Complex.I : OnePoint ℂ) := by
  rw [cayleyQuarterTurn_coe]
  have hne : (1 : ℂ) - Complex.I ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), OnePoint.coe_eq_coe, div_eq_iff hne]
  calc (1 : ℂ) + Complex.I = Complex.I - Complex.I ^ 2 := by rw [Complex.I_sq]; ring
    _ = Complex.I * (1 - Complex.I) := by ring

/-- `cayleyQuarterTurn` fixes `-Complex.I`. -/
theorem cayleyQuarterTurn_neg_I :
    cayleyQuarterTurn ((-Complex.I : ℂ) : OnePoint ℂ) = ((-Complex.I : ℂ) : OnePoint ℂ) := by
  rw [cayleyQuarterTurn_coe]
  have hne : (1 : ℂ) - (-Complex.I) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), OnePoint.coe_eq_coe, div_eq_iff hne]
  calc (1 : ℂ) + -Complex.I = -Complex.I - Complex.I ^ 2 := by rw [Complex.I_sq]; ring
    _ = -Complex.I * (1 - -Complex.I) := by ring

/-- `cayleyQuarterTurn` has order four on `OnePoint ℂ`. -/
theorem cayleyQuarterTurn_iterate_four : cayleyQuarterTurn^[4] = id := by
  funext p
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  induction p using OnePoint.rec with
  | infty =>
    rw [cayleyQuarterTurn_infty, cayleyQuarterTurn_neg_one, cayleyQuarterTurn_zero,
      cayleyQuarterTurn_one]
  | coe z =>
    by_cases hz1 : z = 1
    · subst hz1
      rw [cayleyQuarterTurn_one, cayleyQuarterTurn_infty, cayleyQuarterTurn_neg_one,
        cayleyQuarterTurn_zero]
    · by_cases hzm1 : z = -1
      · subst hzm1
        rw [cayleyQuarterTurn_neg_one, cayleyQuarterTurn_zero, cayleyQuarterTurn_one,
          cayleyQuarterTurn_infty]
      · by_cases hz0 : z = 0
        · subst hz0
          rw [cayleyQuarterTurn_zero, cayleyQuarterTurn_one, cayleyQuarterTurn_infty,
            cayleyQuarterTurn_neg_one]
        · have h1z : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
          have h1pz : (1 : ℂ) + z ≠ 0 := fun h ↦ hzm1 (eq_neg_of_add_eq_zero_right h)
          have hs1 : cayleyQuarterTurn (z : OnePoint ℂ) =
              (((1 + z) / (1 - z) : ℂ) : OnePoint ℂ) := by
            rw [cayleyQuarterTurn_coe, ite_eq_right_iff.mpr (fun h ↦ absurd h h1z)]
          have h1_w1 : (1 : ℂ) - (1 + z) / (1 - z) ≠ 0 := by
            intro h
            have heq : (1 + z) / (1 - z) = 1 := (sub_eq_zero.mp h).symm
            have hmul := (div_eq_iff h1z).mp heq
            have h2z : (2 : ℂ) * z = 0 := by linear_combination hmul
            exact hz0 ((mul_eq_zero.mp h2z).resolve_left two_ne_zero)
          have hw2 : (1 + (1 + z) / (1 - z)) / (1 - (1 + z) / (1 - z)) = -1 / z := by
            rw [div_eq_div_iff h1_w1 hz0]
            field_simp [h1z]
            ring
          have hs2 : cayleyQuarterTurn (((1 + z) / (1 - z) : ℂ) : OnePoint ℂ) =
              ((-1 / z : ℂ) : OnePoint ℂ) := by
            rw [cayleyQuarterTurn_coe, ite_eq_right_iff.mpr (fun h ↦ absurd h h1_w1), hw2]
          have h1_w2 : (1 : ℂ) - (-1 / z) ≠ 0 := by
            intro h
            have heq : -1 / z = 1 := (sub_eq_zero.mp h).symm
            have hmul := (div_eq_iff hz0).mp heq
            have hz_eq : z = -1 := by linear_combination -hmul
            exact hzm1 hz_eq
          have hz1_plus : z + 1 ≠ 0 := by
            intro h
            apply h1pz
            linear_combination h
          have hw3 : (1 + -1 / z) / (1 - -1 / z) = (z - 1) / (z + 1) := by
            rw [div_eq_div_iff h1_w2 hz1_plus]
            field_simp [hz0]
            ring
          have hs3 : cayleyQuarterTurn ((-1 / z : ℂ) : OnePoint ℂ) =
              (((z - 1) / (z + 1) : ℂ) : OnePoint ℂ) := by
            rw [cayleyQuarterTurn_coe, ite_eq_right_iff.mpr (fun h ↦ absurd h h1_w2), hw3]
          have h1_w3 : (1 : ℂ) - (z - 1) / (z + 1) ≠ 0 := by
            intro h
            have heq : (z - 1) / (z + 1) = 1 := (sub_eq_zero.mp h).symm
            have hmul := (div_eq_iff hz1_plus).mp heq
            have h2 : (-2 : ℂ) = 0 := by linear_combination hmul
            norm_num at h2
          have hw4 : (1 + (z - 1) / (z + 1)) / (1 - (z - 1) / (z + 1)) = z := by
            rw [div_eq_iff h1_w3]
            field_simp [hz1_plus]
            ring
          rw [hs1, hs2, hs3, cayleyQuarterTurn_coe,
            ite_eq_right_iff.mpr (fun h ↦ absurd h h1_w3), hw4]

/-- The exponential variant transformation $S_\lambda(z) = -e^{-\lambda \frac{1 + z}{1 - z}}$ on
`OnePoint ℂ`, sending $1 \mapsto \infty$ and $\infty \mapsto -e^\lambda$. -/
noncomputable def expVariantMap (lam : ℂ) (p : OnePoint ℂ) : OnePoint ℂ :=
  OnePoint.rec ((-Complex.exp lam : ℂ) : OnePoint ℂ)
    (fun z : ℂ ↦ if z = 1 then ∞
      else ((-Complex.exp (-lam * ((1 + z) / (1 - z))) : ℂ) : OnePoint ℂ)) p

theorem expVariantMap_def (lam : ℂ) (p : OnePoint ℂ) :
    expVariantMap lam p =
      OnePoint.rec ((-Complex.exp lam : ℂ) : OnePoint ℂ)
        (fun z : ℂ ↦ if z = 1 then ∞
          else ((-Complex.exp (-lam * ((1 + z) / (1 - z))) : ℂ) : OnePoint ℂ)) p := rfl

@[simp, grind =]
theorem expVariantMap_infty (lam : ℂ) :
    expVariantMap lam ∞ = ((-Complex.exp lam : ℂ) : OnePoint ℂ) := rfl

@[simp, grind =]
theorem expVariantMap_coe (lam z : ℂ) :
    expVariantMap lam (z : OnePoint ℂ) =
      if z = 1 then ∞
      else ((-Complex.exp (-lam * ((1 + z) / (1 - z))) : ℂ) : OnePoint ℂ) := rfl

/-- `expVariantMap lam` sends `1` to `∞`. -/
theorem expVariantMap_one (lam : ℂ) :
    expVariantMap lam ((1 : ℂ) : OnePoint ℂ) = ∞ := by
  simp

/-- `expVariantMap lam` never takes the value `0` on `OnePoint ℂ`. -/
theorem expVariantMap_ne_zero (lam : ℂ) (p : OnePoint ℂ) :
    expVariantMap lam p ≠ ((0 : ℂ) : OnePoint ℂ) := by
  induction p using OnePoint.rec with
  | infty =>
    rw [expVariantMap_infty, ne_eq, OnePoint.coe_eq_coe, neg_eq_zero]
    exact Complex.exp_ne_zero lam
  | coe z =>
    rw [expVariantMap_coe]
    split_ifs with hz
    · exact OnePoint.infty_ne_coe _
    · rw [ne_eq, OnePoint.coe_eq_coe, neg_eq_zero]
      exact Complex.exp_ne_zero _

/-- Away from the essential singularity `1`, `expVariantMap lam` never takes the value `∞`. -/
theorem expVariantMap_ne_infty_of_ne_one (lam : ℂ) {p : OnePoint ℂ}
    (hp : p ≠ ((1 : ℂ) : OnePoint ℂ)) : expVariantMap lam p ≠ ∞ := by
  induction p using OnePoint.rec with
  | infty =>
    rw [expVariantMap_infty]
    exact OnePoint.coe_ne_infty _
  | coe z =>
    have hz : z ≠ 1 := fun h ↦ hp (congrArg OnePoint.some h)
    rw [expVariantMap_coe, ite_eq_right_iff.mpr (fun h ↦ absurd h hz)]
    exact OnePoint.coe_ne_infty _

/-- Shifting the Cayley coordinate $w = (1 + z)/(1 - z)$ by $2\pi i k / \lambda$
($k \in \mathbb{Z}$) produces infinitely many distinct preimages $z' = (w' - 1)/(w' + 1)$ with
the same value under `expVariantMap lam`. -/
theorem expVariantMap_periodic_cayley {lam z : ℂ} (hlam : lam ≠ 0) (hz : z ≠ 1) (k : ℤ)
    {w : ℂ} (hw : w = ((1 + z) / (1 - z)) + 2 * Real.pi * Complex.I * k / lam)
    (hw1 : w ≠ -1) :
    let z' : ℂ := (w - 1) / (w + 1)
    z' ≠ 1 ∧ expVariantMap lam (z' : OnePoint ℂ) = expVariantMap lam (z : OnePoint ℂ) := by
  dsimp only
  have hw_plus : w + 1 ≠ 0 := fun h ↦ hw1 (eq_neg_of_add_eq_zero_left h)
  have hz' : (w - 1) / (w + 1) ≠ 1 := by
    intro h
    have hmul := (div_eq_iff hw_plus).mp h
    have h2 : (-2 : ℂ) = 0 := by linear_combination hmul
    norm_num at h2
  refine ⟨hz', ?_⟩
  rw [expVariantMap_coe, ite_eq_right_iff.mpr (fun h ↦ absurd h hz'),
    expVariantMap_coe, ite_eq_right_iff.mpr (fun h ↦ absurd h hz),
    OnePoint.coe_eq_coe, neg_inj]
  have h1mz' : (1 : ℂ) - (w - 1) / (w + 1) ≠ 0 := sub_ne_zero.mpr (Ne.symm hz')
  have hcayley : (1 + (w - 1) / (w + 1)) / (1 - (w - 1) / (w + 1)) = w := by
    rw [div_eq_iff h1mz']
    field_simp [hw_plus]
    ring
  rw [hcayley, hw]
  have hexp_arg : -lam * (((1 + z) / (1 - z)) + 2 * Real.pi * Complex.I * k / lam) =
      -lam * ((1 + z) / (1 - z)) + ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [Int.cast_neg]
    field_simp [hlam]
    ring
  rw [hexp_arg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The $k$-th logarithmic branch ($k \in \mathbb{Z}$) of the multi-valued inverse of
`expVariantMap lam`. -/
noncomputable def logVariantBranch (lam : ℂ) (k : ℤ) (w : ℂ) : OnePoint ℂ :=
  (((Complex.log (-w) + 2 * Real.pi * Complex.I * k + lam) /
    (Complex.log (-w) + 2 * Real.pi * Complex.I * k - lam) : ℂ) : OnePoint ℂ)

theorem logVariantBranch_def (lam : ℂ) (k : ℤ) (w : ℂ) :
    logVariantBranch lam k w =
      (((Complex.log (-w) + 2 * Real.pi * Complex.I * k + lam) /
        (Complex.log (-w) + 2 * Real.pi * Complex.I * k - lam) : ℂ) : OnePoint ℂ) := rfl

/-- When $\lambda \ne 0$, every $k$-th logarithmic branch `logVariantBranch lam k w` is a right
inverse of `expVariantMap lam` on $w \in \mathbb{C}^\times$ away from the singularity locus
$\log(-w) + 2\pi i k = \lambda$. -/
theorem expVariantMap_logVariantBranch {lam w : ℂ} (hlam : lam ≠ 0) (hw : w ≠ 0) (k : ℤ)
    (hL : Complex.log (-w) + 2 * Real.pi * Complex.I * k ≠ lam) :
    expVariantMap lam (logVariantBranch lam k w) = (w : OnePoint ℂ) := by
  let L : ℂ := Complex.log (-w) + 2 * Real.pi * Complex.I * k
  have hL_sub : L - lam ≠ 0 := sub_ne_zero.mpr hL
  let z : ℂ := (L + lam) / (L - lam)
  have hz : z ≠ 1 := by
    intro h
    have hmul := (div_eq_iff hL_sub).mp h
    have h2 : (2 : ℂ) * lam = 0 := by linear_combination hmul
    exact hlam ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
  change expVariantMap lam (z : OnePoint ℂ) = (w : OnePoint ℂ)
  rw [expVariantMap_coe, ite_eq_right_iff.mpr (fun h ↦ absurd h hz), OnePoint.coe_eq_coe]
  have h1mz : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have hcayley : (1 + z) / (1 - z) = -L / lam := by
    dsimp [z] at h1mz ⊢
    rw [div_eq_div_iff h1mz hlam]
    field_simp [hL_sub]
    ring
  rw [hcayley]
  have harg : -lam * (-L / lam) = Complex.log (-w) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    dsimp [L]
    field_simp [hlam]
  rw [harg, Complex.exp_add, Complex.exp_log (neg_ne_zero.mpr hw),
    Complex.exp_int_mul_two_pi_mul_I, mul_one, neg_neg]

end CayleyAndExponential

end Papers.arxiv_1605_01396
