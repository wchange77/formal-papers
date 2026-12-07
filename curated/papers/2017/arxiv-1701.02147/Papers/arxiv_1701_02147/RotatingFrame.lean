module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: S. Breiter and K. Langner,
"Kustaanheimo-Stiefel transformation with an arbitrary defining vector",
arXiv:1701.02147v1 (2017-01-09), https://arxiv.org/abs/1701.02147,
DOI 10.1007/s10569-017-9754-z. Original paper copyright (c) 2017 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors or copyright holders is implied.
See README.md. -/

public import Papers.arxiv_1701_02147.KeplerInvariants

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Rotating Reference Frame and Kustaanheimo–Stiefel Regularization

Formalization of Section 5 (*Kepler problem in rotating reference frame*, Section 5,
lines 951–1095) and the concluding-remarks quaternion conjugation identity (Eq. (116)–
Eq. (117), lines 1105–1117) of S. Breiter and K. Langner (2017),
*Kustaanheimo–Stiefel transformation with an arbitrary defining vector* (`arXiv:1701.02147v1`,
`main.tex`):

1. **Rotating frame transformation and time-dependent remainder (§5.1)**:
   axis–angle quaternion `rotFrameQuat`, canonical map `rotFrameMap`, kinematic derivative and
   time-dependent remainder `rotFrameRemainder` (including `keplerCartesianHamiltonian`), and
   raw KS perturbation `rotPerturbRaw`.
2. **Simplification to `P_m` and verified source erratum in Eq. (97) (§5.2)**:
   angular invariant `rotAngularInvariant` (`H`), modified perturbation `rotPerturbMod`,
   repaired Eq. (97) identity `rotPerturbMod_eq_sub_repaired`, constraint-manifold coincidence,
   and counterexample `rotPerturb_paper_sign_counterexample` to the printed `(x · c + r)` factor.
3. **Modified rotating-frame KS Hamiltonian and split equations of motion (§5.2)**:
   `rotKSHamiltonian` on `(ℍ × ℍ) × (ℝ × ℝ)` under `stdSymplecticForm.extended`, frequencies
   `rotFreqSq` / `rotFreq`, exact Fréchet derivative and Hamiltonian vector field, split
   scalar/vector/time-energy ODEs, and Poisson bracket conservation `{H, K} = 0`.
4. **Matrix form and explicit analytical solution (§5.2)**:
   skew-symmetric matrix `rotCrossMatrix`, matrix ODE `dA/dt + C A = 0`, explicit solutions
   `rotKSSolScalar`, `rotKSSolVec`, `rotKSSolQuat`, radius invariance, `H` conservation, and
   integral-curve verification.
5. **Special case `c = e₃` decoupling**, **concluding-remarks conjugation equivalence**, and a
   **non-axis concrete benchmark witness**.

## Main declarations

* `Papers.arxiv_1701_02147.rotFrameQuat`, `Papers.arxiv_1701_02147.rotFrameMap`,
  `Papers.arxiv_1701_02147.stdSymplecticForm_rotFrameMap`,
  `Papers.arxiv_1701_02147.rotFrameRemainder`,
  `Papers.arxiv_1701_02147.hasDerivAt_rotFrameMap_hamiltonianVectorField`,
  `Papers.arxiv_1701_02147.rotPerturbRaw`.
* `Papers.arxiv_1701_02147.rotAngularInvariant`, `Papers.arxiv_1701_02147.rotPerturbMod`,
  `Papers.arxiv_1701_02147.rotPerturbMod_eq_sub_repaired`,
  `Papers.arxiv_1701_02147.rotPerturb_paper_sign_counterexample`.
* `Papers.arxiv_1701_02147.rotKSHamiltonian`, `Papers.arxiv_1701_02147.rotFreq`,
  `Papers.arxiv_1701_02147.hamiltonianVectorField_rotKSHamiltonian`,
  `Papers.arxiv_1701_02147.poissonBracket_rotAngularInvariant_rotKSHamiltonian`.
* `Papers.arxiv_1701_02147.rotCrossMatrix`,
  `Papers.arxiv_1701_02147.hasDerivAt_rotMatrix_rotFrameQuat`,
  `Papers.arxiv_1701_02147.rotKSSolScalar`, `Papers.arxiv_1701_02147.rotKSSolVec`,
  `Papers.arxiv_1701_02147.rotKSSolQuat`,
  `Papers.arxiv_1701_02147.hasDerivAt_rotKSSolQuat_extended`.
* `Papers.arxiv_1701_02147.rotFrameQuat_e3_fix_coord2`,
  `Papers.arxiv_1701_02147.rotKSSolQuat_e3_imK`,
  `Papers.arxiv_1701_02147.unit_conj_eq_iff_ks1`, `Papers.arxiv_1701_02147.rotKS_benchmark_witness`.

## Source correspondence

* `main.tex` (Section 5, lines 951–1095, 1105–1117):
  - Eq. (94), (Eq. (95)): `rotFrameQuat`, `rotFrameQuat_eq_mkVec`, `rotFrameMap`,
    `rotFrameMap_eq_toLp_rotMatrix_mulVec`, `stdSymplecticForm_rotFrameMap`.
  - Lines 974–979: `rotFrameRemainder`, `hamiltonianVectorField_rotFrameRemainder`,
    `hasDerivAt_rotFrameMap_hamiltonianVectorField`, `keplerCartesianHamiltonian`,
    `hasDerivAt_rotFrameMap_kepler`, `rotPerturbRaw`.
  - Eq. (97), (Eq. (98)): `rotAngularInvariant`, `rotPerturbMod`,
    `vecPart_quatWedge_add_star`, `rotPerturbMod_eq_sub_repaired`,
    `rotPerturbMod_eq_rotPerturbRaw_of_constraint`, `rotPerturbRaw_eq_keplerAngMom`,
    `rotPerturbMod_eq_sub_ksBilinear`, `rotPerturb_paper_sign_counterexample`.
  - Eq. (99), (Eq. (100)), (Eq. (101)), (Eq. (102)), (Eq. (103)),
    line 1015: `rotKSHamiltonian`, `rotFreqSq`, `rotFreq`, `rotFreq_sq`,
    `hasFDerivAt_rotKSHamiltonian`, `hamiltonianVectorField_rotKSHamiltonian`,
    `hasDerivAt_re_of_rotKSHamiltonian`, `hasDerivAt_vecPart_of_rotKSHamiltonian`,
    `hasDerivAt_ext_of_rotKSHamiltonian`,
    `poissonBracket_rotAngularInvariant_rotKSHamiltonian`,
    `rotAngularInvariant_eq_of_integralCurve`.
  - Eq. (106), (Eq. (107)), (Eq. (108)), (Eq. (109))–(Eq. (110)),
    (Eq. (105)), (Eq. (112)), lines 1079–1083, (Eq. (115)), line 1090:
    `rotCrossMatrix`, `rotCrossMatrix_apply`, `rotCrossMatrix_mulVec`,
    `hasDerivAt_rotMatrix_rotFrameQuat`, `hasDerivAt_rotMatrix_rotFrameQuat_add_mul`,
    `rotKSSolScalar`, `rotKSSolVec`, `rotKSSolQuat`, `rotAngularInvariant_rotKSSolQuat`,
    `ksRadius_rotKSSolQuat_fst`, `ksRadius_rotKSSolQuat_fst_eq_unperturbed`,
    `hasDerivAt_rotKSSolQuat_extended`.
  - Lines 1093–1095: `rotFrameQuat_e3_fix_coord2`, `rotKSSolQuat_e3_imK`.
  - Eq. (116), (Eq. (117)): `unit_conj_eq_iff_ks1`.

## Implementation notes

* `main.tex` (Eq. (97), line 988): the printed equation writes
  `\mathcal{P}_\mathrm{m} = \mathcal{P} - (2 \Omega / \alpha) (\vv{x} \cdot \vv{c} + r)
  (\vv{J} \cdot \vv{c})`. Under Eq. (84) and Eq. (50), the factor is
  `r - \vv{x} \cdot \vv{c}` (`rotPerturbMod_eq_sub_repaired`);
  `rotPerturb_paper_sign_counterexample` gives an explicit witness where the printed right-hand
  side equals `4` while both `rotPerturbMod` and `rotPerturbRaw` equal `0`.
-/

public section

open scoped Matrix Quaternion RealInnerProductSpace

namespace Papers.arxiv_1701_02147

/-! ### Internal Euclidean, Cross-Product, and Quaternion Calculus Helpers -/

private lemma inner_fin3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring

private lemma cross_smul_left (r : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 (WithLp.ofLp (r • u) ⨯₃ WithLp.ofLp v) =
      r • WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v) := by
  change WithLp.toLp 2 ((r • WithLp.ofLp u) ⨯₃ WithLp.ofLp v) = _
  rw [LinearMap.map_smul₂, WithLp.toLp_smul]

private lemma cross_smul_right (r : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp (r • v)) =
      r • WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v) := by
  change WithLp.toLp 2 (WithLp.ofLp u ⨯₃ (r • WithLp.ofLp v)) = _
  rw [map_smul, WithLp.toLp_smul]

private lemma cross_add_left (u v w : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 (WithLp.ofLp (u + v) ⨯₃ WithLp.ofLp w) =
      WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp w) +
        WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp w) := by
  change WithLp.toLp 2 ((WithLp.ofLp u + WithLp.ofLp v) ⨯₃ WithLp.ofLp w) = _
  rw [LinearMap.map_add₂, WithLp.toLp_add]

private lemma cross_add_right (u v w : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp (v + w)) =
      WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v) +
        WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp w) := by
  change WithLp.toLp 2 (WithLp.ofLp u ⨯₃ (WithLp.ofLp v + WithLp.ofLp w)) = _
  rw [map_add, WithLp.toLp_add]

private lemma cross_anticomm_lp (u v : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v) =
      -WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp u) := by rw [← WithLp.toLp_neg, cross_anticomm]

private lemma cross_self_lp (u : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp u) = 0 := by rw [cross_self, WithLp.toLp_zero]

private lemma cross_cross_right_eq (u v w : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 (WithLp.ofLp u ⨯₃ (WithLp.ofLp v ⨯₃ WithLp.ofLp w)) =
      ⟪u, w⟫ • v - ⟪v, u⟫ • w := by
  ext i; rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply]
  change (WithLp.ofLp u ⨯₃ (WithLp.ofLp v ⨯₃ WithLp.ofLp w)) i = ⟪u, w⟫ • v i - ⟪v, u⟫ • w i
  rw [cross_cross_eq_smul_sub_smul', inner_fin3, inner_fin3]
  simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

private lemma inner_cross_comm_left (a b c : EuclideanSpace ℝ (Fin 3)) :
    ⟪WithLp.toLp 2 (WithLp.ofLp a ⨯₃ WithLp.ofLp b), c⟫ =
      -⟪WithLp.toLp 2 (WithLp.ofLp c ⨯₃ WithLp.ofLp b), a⟫ := by
  simp [inner_fin3, cross_apply]; ring

private lemma inner_ofVec_left (u : EuclideanSpace ℝ (Fin 3)) (q : ℍ) :
    ⟪Quaternion.ofVec u, q⟫ = ⟪u, q.vecPart⟫ := by
  rw [inner_eq_re_mul_add_inner_vecPart, Quaternion.re_ofVec, Quaternion.vecPart_ofVec,
    zero_mul, zero_add]

private lemma norm_unit_vec_mk {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    ‖(WithLp.toLp 2 ![x, y, z] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![x, y, z] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_fin3]; simpa [sq] using h
  nlinarith [norm_nonneg (WithLp.toLp 2 ![x, y, z] : EuclideanSpace ℝ (Fin 3))]

private noncomputable def crossLeftCLM (c : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (WithLp.ofLp c ⨯₃ WithLp.ofLp v)
      map_add' := fun u v ↦ cross_add_right c u v
      map_smul' := fun r v ↦ cross_smul_right r c v }

@[simp] private lemma crossLeftCLM_apply (c v : EuclideanSpace ℝ (Fin 3)) :
    crossLeftCLM c v = WithLp.toLp 2 (WithLp.ofLp c ⨯₃ WithLp.ofLp v) := rfl

private noncomputable def projInnerCLM (c : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ⟪c, v⟫ • c
      map_add' := fun u v ↦ by rw [inner_add_right, add_smul]
      map_smul' := fun r v ↦ by rw [real_inner_smul_right, smul_smul]; rfl }

@[simp] private lemma projInnerCLM_apply (c v : EuclideanSpace ℝ (Fin 3)) :
    projInnerCLM c v = ⟪c, v⟫ • c := rfl

private noncomputable def vecPartCLM : ℍ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := Quaternion.vecPart, map_add' := Quaternion.vecPart_add,
      map_smul' := Quaternion.vecPart_smul }

@[simp] private lemma vecPartCLM_apply (q : ℍ) : vecPartCLM q = q.vecPart := rfl

private noncomputable def reCLM : ℍ →L[ℝ] ℝ where
  toFun q := q.re; map_add' _ _ := rfl; map_smul' _ _ := rfl; cont := Quaternion.continuous_re

@[simp] private lemma reCLM_apply (q : ℍ) : reCLM q = q.re := rfl

private lemma hasFDerivAt_inner_cross (c : EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        ⟪WithLp.toLp 2 (WithLp.ofLp q.1 ⨯₃ WithLp.ofLp q.2), c⟫)
      ((innerSL ℝ (WithLp.toLp 2 (WithLp.ofLp p.2 ⨯₃ WithLp.ofLp c))).coprod
        (innerSL ℝ (WithLp.toLp 2 (WithLp.ofLp c ⨯₃ WithLp.ofLp p.1)))) p := by
  let fstE := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
  let sndE := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
  let proj (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ ↦ ℝ) i
  let a (i : Fin 3) := (proj i).comp fstE; let b (i : Fin 3) := (proj i).comp sndE
  have ha (i : Fin 3) : HasFDerivAt (a i) (a i) p := (a i).hasFDerivAt
  have hb (i : Fin 3) : HasFDerivAt (b i) (b i) p := (b i).hasFDerivAt
  have h0 := ((ha 1).mul (hb 2)).sub ((ha 2).mul (hb 1))
  have h1 := ((ha 2).mul (hb 0)).sub ((ha 0).mul (hb 2))
  have h2 := ((ha 0).mul (hb 1)).sub ((ha 1).mul (hb 0))
  have hsum := ((h0.mul_const (c 0)).add (h1.mul_const (c 1))).add (h2.mul_const (c 2))
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)).congr_fderiv ?_
  · simp [inner_fin3, cross_apply, a, b, proj, fstE, sndE]
  · refine ContinuousLinearMap.ext fun ⟨δ₁, δ₂⟩ ↦ ?_
    simp [inner_fin3, cross_apply, a, b, proj, fstE, sndE]; ring

private lemma eq_of_hasDerivWithinAt_zero (f : ℝ → ℝ) {s : Set ℝ} (hs : IsPreconnected s)
    (hf : ∀ t ∈ s, HasDerivWithinAt f 0 s t) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    f t = f t₀ := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hf
    (fun _ _ ↦ by simp) (isPreconnected_iff_ordConnected.1 hs).convex ht₀ ht
  simpa [sub_eq_zero] using h

private lemma hasFDerivAt_div_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f f' x) (c : ℝ) :
    HasFDerivAt (fun y ↦ f y / c) (c⁻¹ • f') x := by
  simpa only [div_eq_inv_mul] using hf.const_mul c⁻¹

/-! ### 1. Rotating Frame Transformation and Time-Dependent Remainder (§5.1) -/

section RotatingFrame

/-- Rotating-frame axis–angle quaternion `q(t) = axisAngleQuat c (-(Ω * t / 2))` (Eq. (95)). -/
@[expose]
noncomputable def rotFrameQuat (c : EuclideanSpace ℝ (Fin 3)) (Ω t : ℝ) : ℍ :=
  Quaternion.axisAngleQuat c (-(Ω * t / 2))

/-- Definitional formula for `Papers.arxiv_1701_02147.rotFrameQuat`. -/
theorem rotFrameQuat_def (c : EuclideanSpace ℝ (Fin 3)) (Ω t : ℝ) :
    rotFrameQuat c Ω t = Quaternion.axisAngleQuat c (-(Ω * t / 2)) := rfl

/-- Scalar–vector formula `(cos (Ω t / 2), -sin (Ω t / 2) • c)` (Eq. (95)). -/
theorem rotFrameQuat_eq_mkVec (c : EuclideanSpace ℝ (Fin 3)) (Ω t : ℝ) :
    rotFrameQuat c Ω t =
      Quaternion.mkVec (Real.cos (Ω * t / 2)) (-Real.sin (Ω * t / 2) • c) := by
  rw [rotFrameQuat_def, Quaternion.axisAngleQuat_def, Real.cos_neg, Real.sin_neg, neg_smul]

@[simp, grind =] theorem re_rotFrameQuat (c : EuclideanSpace ℝ (Fin 3)) (Ω t : ℝ) :
    (rotFrameQuat c Ω t).re = Real.cos (Ω * t / 2) := by
  rw [rotFrameQuat_def, Quaternion.re_axisAngleQuat, Real.cos_neg]

@[simp, grind =] theorem vecPart_rotFrameQuat (c : EuclideanSpace ℝ (Fin 3)) (Ω t : ℝ) :
    (rotFrameQuat c Ω t).vecPart = -Real.sin (Ω * t / 2) • c := by
  rw [rotFrameQuat_def, Quaternion.vecPart_axisAngleQuat, Real.sin_neg, neg_smul]

@[simp, grind =] theorem star_rotFrameQuat (c : EuclideanSpace ℝ (Fin 3)) (Ω t : ℝ) :
    star (rotFrameQuat c Ω t) = rotFrameQuat c Ω (-t) := by
  rw [rotFrameQuat_def, Quaternion.star_axisAngleQuat, rotFrameQuat_def]; ring_nf

@[simp, grind =] theorem rotFrameQuat_zero (c : EuclideanSpace ℝ (Fin 3)) (Ω : ℝ) :
    rotFrameQuat c Ω 0 = 1 := by
  rw [rotFrameQuat_def, mul_zero, zero_div, neg_zero, Quaternion.axisAngleQuat_zero]

/-- For a unit rotation axis `‖c‖ = 1`, `rotFrameQuat c Ω t` is a unit quaternion. -/
theorem normSq_rotFrameQuat {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) (Ω t : ℝ) :
    Quaternion.normSq (rotFrameQuat c Ω t) = 1 :=
  Quaternion.normSq_axisAngleQuat hc (-(Ω * t / 2))

/-- Group composition law for `rotFrameQuat` when `‖c‖ = 1`. -/
theorem rotFrameQuat_add {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) (Ω t₁ t₂ : ℝ) :
    rotFrameQuat c Ω t₁ * rotFrameQuat c Ω t₂ = rotFrameQuat c Ω (t₁ + t₂) := by
  rw [rotFrameQuat_def, rotFrameQuat_def, rotFrameQuat_def, Quaternion.axisAngleQuat_add hc]
  ring_nf

/-- For `‖c‖ = 1`, `Quaternion.rotMatrix (rotFrameQuat c Ω t)` lies in `SO(3)`. -/
theorem rotMatrix_rotFrameQuat_mem_SO3 {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1)
    (Ω t : ℝ) :
    Quaternion.rotMatrix (rotFrameQuat c Ω t) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Quaternion.rotMatrix_mem_specialOrthogonalGroup (normSq_rotFrameQuat hc Ω t)

@[grind =] theorem rotMatrix_rotFrameQuat_zero (c : EuclideanSpace ℝ (Fin 3)) (Ω : ℝ) :
    Quaternion.rotMatrix (rotFrameQuat c Ω 0) = 1 := by
  rw [rotFrameQuat_zero, Quaternion.rotMatrix_one]

/-- Rotating-frame coordinate and momentum transformation `(x_f, X_f) ↦ (R x_f, R X_f)`
(Eq. (94)). -/
@[expose]
noncomputable def rotFrameMap (c : EuclideanSpace ℝ (Fin 3)) (Ω t : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (Quaternion.rotateVec (rotFrameQuat c Ω t) z.1, Quaternion.rotateVec (rotFrameQuat c Ω t) z.2)

/-- Definitional formula for `Papers.arxiv_1701_02147.rotFrameMap`. -/
theorem rotFrameMap_def (c : EuclideanSpace ℝ (Fin 3)) (Ω t : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotFrameMap c Ω t z =
      (Quaternion.rotateVec (rotFrameQuat c Ω t) z.1,
        Quaternion.rotateVec (rotFrameQuat c Ω t) z.2) := rfl

@[simp, grind =] theorem rotFrameMap_zero (c : EuclideanSpace ℝ (Fin 3)) (Ω : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : rotFrameMap c Ω 0 z = z := by
  rw [rotFrameMap_def, rotFrameQuat_zero, Quaternion.rotateVec_one, Quaternion.rotateVec_one]

/-- Matrix–vector form of `rotFrameMap` via `Quaternion.rotMatrix` (Eq. (94)). -/
theorem rotFrameMap_eq_toLp_rotMatrix_mulVec (c : EuclideanSpace ℝ (Fin 3)) (Ω t : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotFrameMap c Ω t z =
      (WithLp.toLp 2 (Quaternion.rotMatrix (rotFrameQuat c Ω t) *ᵥ WithLp.ofLp z.1),
        WithLp.toLp 2 (Quaternion.rotMatrix (rotFrameQuat c Ω t) *ᵥ WithLp.ofLp z.2)) := by
  rw [rotFrameMap_def, rotateVec_eq_toLp_rotMatrix_mulVec, rotateVec_eq_toLp_rotMatrix_mulVec]

/-- Additivity of `rotFrameMap` in the phase point. -/
theorem rotFrameMap_add (c : EuclideanSpace ℝ (Fin 3)) (Ω t : ℝ)
    (z₁ z₂ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotFrameMap c Ω t (z₁ + z₂) = rotFrameMap c Ω t z₁ + rotFrameMap c Ω t z₂ := by
  rw [rotFrameMap_def, rotFrameMap_def, rotFrameMap_def, Prod.fst_add, Prod.snd_add,
    Quaternion.rotateVec_add, Quaternion.rotateVec_add, Prod.mk_add_mk]

/-- Scalar homogeneity of `rotFrameMap` in the phase point. -/
theorem rotFrameMap_smul (c : EuclideanSpace ℝ (Fin 3)) (Ω t r : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotFrameMap c Ω t (r • z) = r • rotFrameMap c Ω t z := by
  rw [rotFrameMap_def, rotFrameMap_def, Prod.smul_fst, Prod.smul_snd,
    Quaternion.rotateVec_smul, Quaternion.rotateVec_smul, Prod.smul_mk]

/-- Composition law for `rotFrameMap` along a unit rotation axis `‖c‖ = 1`. -/
theorem rotFrameMap_comp {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) (Ω t₁ t₂ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotFrameMap c Ω t₁ (rotFrameMap c Ω t₂ z) = rotFrameMap c Ω (t₁ + t₂) z := by
  rw [rotFrameMap_def, rotFrameMap_def, rotFrameMap_def]
  simp only [← Quaternion.rotateVec_mul, rotFrameQuat_add hc]

/-- `rotFrameMap c Ω t` is canonical (preserves `TauCeti.stdSymplecticForm`) when `‖c‖ = 1`. -/
theorem stdSymplecticForm_rotFrameMap {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1)
    (Ω t : ℝ) (z₁ z₂ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    TauCeti.stdSymplecticForm (rotFrameMap c Ω t z₁) (rotFrameMap c Ω t z₂) =
      TauCeti.stdSymplecticForm z₁ z₂ := by
  rw [rotFrameMap_def, rotFrameMap_def, TauCeti.stdSymplecticForm_apply,
    TauCeti.stdSymplecticForm_apply, Quaternion.inner_rotateVec (normSq_rotFrameQuat hc Ω t),
    Quaternion.inner_rotateVec (normSq_rotFrameQuat hc Ω t)]

private noncomputable def rotFrameLinearEquiv {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1)
    (Ω t : ℝ) :
    (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := rotFrameMap c Ω t
      invFun := rotFrameMap c Ω (-t)
      left_inv := fun z ↦ by rw [rotFrameMap_comp hc, neg_add_cancel, rotFrameMap_zero]
      right_inv := fun z ↦ by rw [rotFrameMap_comp hc, add_neg_cancel, rotFrameMap_zero]
      map_add' := rotFrameMap_add c Ω t
      map_smul' := rotFrameMap_smul c Ω t }

private lemma hasFDerivAt_comp_rotFrameMap {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1)
    (Ω t : ℝ) {H_f : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hinv : ∀ z, H_f (rotFrameMap c Ω t z) = H_f z)
    {z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hdiff : DifferentiableAt ℝ H_f z) :
    HasFDerivAt H_f ((fderiv ℝ H_f z).comp
      (rotFrameLinearEquiv hc Ω t).symm.toContinuousLinearMap) (rotFrameMap c Ω t z) := by
  let Φ := rotFrameLinearEquiv hc Ω t
  have hsym : ∀ y, H_f y = H_f (Φ.symm y) := fun y ↦ by
    have h1 := hinv (Φ.symm y)
    have h2 : rotFrameMap c Ω t (Φ.symm y) = y := Φ.apply_symm_apply y
    rwa [h2] at h1
  have hderiv' : HasFDerivAt H_f (fderiv ℝ H_f z) (Φ.symm (Φ z)) := by
    simpa [Φ.symm_apply_apply] using hdiff.hasFDerivAt
  exact (hderiv'.comp (Φ z) Φ.symm.hasFDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hsym)

/-- Equivariance of Hamiltonian vector fields under `rotFrameMap`: for any Hamiltonian `H_f`
invariant under `rotFrameMap c Ω t`, `X_{H_f}(Φ z) = Φ (X_{H_f}(z))`. -/
theorem hamiltonianVectorField_comp_rotFrameMap {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1)
    (Ω t : ℝ) {H_f : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hinv : ∀ z, H_f (rotFrameMap c Ω t z) = H_f z)
    {z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hdiff : DifferentiableAt ℝ H_f z) :
    TauCeti.stdSymplecticForm.hamiltonianVectorField H_f (rotFrameMap c Ω t z) =
      rotFrameMap c Ω t (TauCeti.stdSymplecticForm.hamiltonianVectorField H_f z) := by
  have hderiv := hasFDerivAt_comp_rotFrameMap hc Ω t hinv hdiff
  rw [eq_comm, TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff]
  intro w
  rw [hderiv.fderiv, ContinuousLinearMap.comp_apply,
    show ((rotFrameLinearEquiv hc Ω t).symm : _ →L[ℝ] _) w = rotFrameMap c Ω (-t) w from rfl,
    ← TauCeti.SymplecticForm.apply_hamiltonianVectorField TauCeti.stdSymplecticForm]
  have hsymp := stdSymplecticForm_rotFrameMap hc Ω t
    (TauCeti.stdSymplecticForm.hamiltonianVectorField H_f z) (rotFrameMap c Ω (-t) w)
  rw [rotFrameMap_comp hc, add_neg_cancel, rotFrameMap_zero] at hsymp
  exact hsymp

/-- Time-dependent generating remainder `-Ω * ⟪x × X, c⟫` in the rotating frame. -/
@[expose]
noncomputable def rotFrameRemainder (Ω : ℝ) (c : EuclideanSpace ℝ (Fin 3))
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -Ω * ⟪WithLp.toLp 2 (WithLp.ofLp z.1 ⨯₃ WithLp.ofLp z.2), c⟫

/-- Definitional formula for `Papers.arxiv_1701_02147.rotFrameRemainder`. -/
theorem rotFrameRemainder_def (Ω : ℝ) (c : EuclideanSpace ℝ (Fin 3))
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotFrameRemainder Ω c z =
      -Ω * ⟪WithLp.toLp 2 (WithLp.ofLp z.1 ⨯₃ WithLp.ofLp z.2), c⟫ := rfl

/-- Exact Fréchet derivative of `rotFrameRemainder Ω c`. -/
theorem hasFDerivAt_rotFrameRemainder (Ω : ℝ) (c : EuclideanSpace ℝ (Fin 3))
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (rotFrameRemainder Ω c)
      ((innerSL ℝ (Ω • WithLp.toLp 2 (WithLp.ofLp c ⨯₃ WithLp.ofLp z.2))).coprod
        (innerSL ℝ (-(Ω • WithLp.toLp 2 (WithLp.ofLp c ⨯₃ WithLp.ofLp z.1))))) z := by
  refine ((hasFDerivAt_inner_cross c z).const_mul (-Ω)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨δ₁, δ₂⟩ ↦ ?_
  simp only [smul_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply, smul_eq_mul,
    real_inner_smul_left, inner_neg_left]
  rw [cross_anticomm_lp z.2 c, inner_neg_left]
  ring

/-- Hamiltonian vector field of `rotFrameRemainder Ω c` under `TauCeti.stdSymplecticForm`:
`X_{rem}(x, X) = (-Ω (c × x), -Ω (c × X))`. -/
theorem hamiltonianVectorField_rotFrameRemainder (Ω : ℝ) (c : EuclideanSpace ℝ (Fin 3))
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    TauCeti.stdSymplecticForm.hamiltonianVectorField (rotFrameRemainder Ω c) z =
      (-(Ω • WithLp.toLp 2 (WithLp.ofLp c ⨯₃ WithLp.ofLp z.1)),
        -(Ω • WithLp.toLp 2 (WithLp.ofLp c ⨯₃ WithLp.ofLp z.2))) :=
  TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_rotFrameRemainder Ω c z)

private lemma rotateVec_rotFrameQuat_eq {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1)
    (Ω t : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    Quaternion.rotateVec (rotFrameQuat c Ω t) u =
      Real.cos (Ω * t) • u - Real.sin (Ω * t) • crossLeftCLM c u +
        (1 - Real.cos (Ω * t)) • projInnerCLM c u := by
  rw [rotFrameQuat_def, Quaternion.rotateVec_axisAngleQuat hc, crossLeftCLM_apply,
    projInnerCLM_apply]
  have hmul : 2 * -(Ω * t / 2) = -(Ω * t) := by ring
  rw [hmul, Real.cos_neg, Real.sin_neg, neg_smul, ← sub_eq_add_neg]

/-- Kinematic derivative of `s ↦ Quaternion.rotateVec (rotFrameQuat c Ω (tFun s)) (v s)` when
`‖c‖ = 1`: equals `R(tFun τ) v' - t' • ((Ω • c) × (R(tFun τ) (v τ)))`. -/
theorem hasDerivAt_rotateVec_rotFrameQuat {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) (Ω : ℝ)
    {v : ℝ → EuclideanSpace ℝ (Fin 3)} {v' : EuclideanSpace ℝ (Fin 3)} {tFun : ℝ → ℝ}
    {t' τ : ℝ} (hv : HasDerivAt v v' τ) (ht : HasDerivAt tFun t' τ) :
    HasDerivAt (fun s ↦ Quaternion.rotateVec (rotFrameQuat c Ω (tFun s)) (v s))
      (Quaternion.rotateVec (rotFrameQuat c Ω (tFun τ)) v' -
        t' • WithLp.toLp 2
          (WithLp.ofLp (Ω • c) ⨯₃
            WithLp.ofLp (Quaternion.rotateVec (rotFrameQuat c Ω (tFun τ)) (v τ)))) τ := by
  have hθ : HasDerivAt (fun s ↦ Ω * tFun s) (Ω * t') τ := ht.const_mul Ω
  have hcos : HasDerivAt (fun s ↦ Real.cos (Ω * tFun s))
      (-Real.sin (Ω * tFun τ) * (Ω * t')) τ := HasDerivAt.cos hθ
  have hsin : HasDerivAt (fun s ↦ Real.sin (Ω * tFun s))
      (Real.cos (Ω * tFun τ) * (Ω * t')) τ := HasDerivAt.sin hθ
  have h1cos : HasDerivAt (fun s ↦ 1 - Real.cos (Ω * tFun s))
      (-(-Real.sin (Ω * tFun τ) * (Ω * t'))) τ := by
    simpa using (hasDerivAt_const τ (1 : ℝ)).fun_sub hcos
  have hv_cross : HasDerivAt (fun s ↦ crossLeftCLM c (v s)) (crossLeftCLM c v') τ :=
    (crossLeftCLM c).hasFDerivAt.comp_hasDerivAt τ hv
  have hv_proj : HasDerivAt (fun s ↦ projInnerCLM c (v s)) (projInnerCLM c v') τ :=
    (projInnerCLM c).hasFDerivAt.comp_hasDerivAt τ hv
  have hsum := ((hcos.fun_smul hv).fun_sub (hsin.fun_smul hv_cross)).fun_add
    (h1cos.fun_smul hv_proj)
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦
    rotateVec_rotFrameQuat_eq hc Ω (tFun s) (v s))).congr_deriv ?_
  have hcc : ⟪c, c⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hc, one_pow]
  have hcross_rot :
      WithLp.toLp 2 (WithLp.ofLp (Ω • c) ⨯₃
          WithLp.ofLp (Quaternion.rotateVec (rotFrameQuat c Ω (tFun τ)) (v τ))) =
        Ω • (Real.sin (Ω * tFun τ) • v τ + Real.cos (Ω * tFun τ) • crossLeftCLM c (v τ) -
          Real.sin (Ω * tFun τ) • projInnerCLM c (v τ)) := by
    rw [rotateVec_rotFrameQuat_eq hc, cross_smul_left, sub_eq_add_neg, cross_add_right,
      cross_add_right]
    simp only [← neg_smul, cross_smul_right, crossLeftCLM_apply, projInnerCLM_apply,
      cross_cross_right_eq, hcc, one_smul, cross_self_lp, smul_zero, add_zero]
    module
  rw [hcross_rot, rotateVec_rotFrameQuat_eq hc]
  module

/-- Kinematic derivative of `s ↦ rotFrameMap c Ω s (z_f s)` when `‖c‖ = 1`:
`(x'(t), X'(t)) = rotFrameMap c Ω t (z_f') - (Ω (c × x(t)), Ω (c × X(t)))`. -/
theorem hasDerivAt_rotFrameMap_comp {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) (Ω : ℝ)
    {z_f : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    {z_f' : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hz : HasDerivAt z_f z_f' t) :
    HasDerivAt (fun s ↦ rotFrameMap c Ω s (z_f s))
      (rotFrameMap c Ω t z_f' +
        (-(Ω • WithLp.toLp 2 (WithLp.ofLp c ⨯₃ WithLp.ofLp (rotFrameMap c Ω t (z_f t)).1)),
          -(Ω • WithLp.toLp 2 (WithLp.ofLp c ⨯₃ WithLp.ofLp (rotFrameMap c Ω t (z_f t)).2))))
      t := by
  have h1 := hasDerivAt_rotateVec_rotFrameQuat hc Ω
    ((ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp_hasDerivAt t hz) (hasDerivAt_id t)
  have h2 := hasDerivAt_rotateVec_rotFrameQuat hc Ω
    ((ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp_hasDerivAt t hz) (hasDerivAt_id t)
  refine (h1.prodMk h2).congr_deriv ?_
  ext i <;> simp [rotFrameMap_def, sub_eq_add_neg]

/-- Time-dependent generating remainder theorem (lines 974–975): if `z_f` evolves under a
rotationally invariant Hamiltonian `H_f`, then `z(t) = rotFrameMap c Ω t (z_f t)` evolves under
`H_f + rotFrameRemainder Ω c`. -/
theorem hasDerivAt_rotFrameMap_hamiltonianVectorField {c : EuclideanSpace ℝ (Fin 3)}
    (hc : ‖c‖ = 1) (Ω : ℝ) {H_f : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ}
    {z_f : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hinv : ∀ z, H_f (rotFrameMap c Ω t z) = H_f z)
    (hdiff : DifferentiableAt ℝ H_f (z_f t))
    (hz : HasDerivAt z_f (TauCeti.stdSymplecticForm.hamiltonianVectorField H_f (z_f t)) t) :
    HasDerivAt (fun s ↦ rotFrameMap c Ω s (z_f s))
      (TauCeti.stdSymplecticForm.hamiltonianVectorField
        (fun y ↦ H_f y + rotFrameRemainder Ω c y) (rotFrameMap c Ω t (z_f t))) t := by
  have hdiff_rot : DifferentiableAt ℝ H_f (rotFrameMap c Ω t (z_f t)) :=
    (hasFDerivAt_comp_rotFrameMap hc Ω t hinv hdiff).differentiableAt
  have hadd : TauCeti.stdSymplecticForm.hamiltonianVectorField
        (fun y ↦ H_f y + rotFrameRemainder Ω c y) (rotFrameMap c Ω t (z_f t)) =
      TauCeti.stdSymplecticForm.hamiltonianVectorField H_f (rotFrameMap c Ω t (z_f t)) +
        TauCeti.stdSymplecticForm.hamiltonianVectorField (rotFrameRemainder Ω c)
          (rotFrameMap c Ω t (z_f t)) := by
    simpa only [one_mul, one_smul] using
      TauCeti.SymplecticForm.hamiltonianVectorField_const_mul_add_const_mul
        TauCeti.stdSymplecticForm hdiff_rot
        (hasFDerivAt_rotFrameRemainder Ω c _).differentiableAt 1 1
  rw [hadd, hamiltonianVectorField_comp_rotFrameMap hc Ω t hinv hdiff,
    hamiltonianVectorField_rotFrameRemainder]
  exact hasDerivAt_rotFrameMap_comp hc Ω hz

/-- Cartesian Kepler Hamiltonian `‖X‖² / 2 - μ / ‖x‖`. -/
@[expose]
noncomputable def keplerCartesianHamiltonian (μ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖z.2‖ ^ 2 / 2 - μ / ‖z.1‖

/-- Definitional formula for `Papers.arxiv_1701_02147.keplerCartesianHamiltonian`. -/
theorem keplerCartesianHamiltonian_def (μ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    keplerCartesianHamiltonian μ z = ‖z.2‖ ^ 2 / 2 - μ / ‖z.1‖ := rfl

/-- `keplerCartesianHamiltonian μ` is invariant under `rotFrameMap c Ω t` when `‖c‖ = 1`. -/
theorem keplerCartesianHamiltonian_rotFrameMap {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1)
    (μ Ω t : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    keplerCartesianHamiltonian μ (rotFrameMap c Ω t z) = keplerCartesianHamiltonian μ z := by
  rw [keplerCartesianHamiltonian_def, keplerCartesianHamiltonian_def, rotFrameMap_def,
    Quaternion.norm_rotateVec (normSq_rotFrameQuat hc Ω t),
    Quaternion.norm_rotateVec (normSq_rotFrameQuat hc Ω t)]

/-- Differentiability of `keplerCartesianHamiltonian μ` away from collision `z.1 ≠ 0`. -/
theorem differentiableAt_keplerCartesianHamiltonian (μ : ℝ)
    {z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} (hz : z.1 ≠ 0) :
    DifferentiableAt ℝ (keplerCartesianHamiltonian μ) z := by
  have hsnd : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      y.2) z := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).differentiableAt
  have hfst : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      y.1) z := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).differentiableAt
  have h1 : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ ‖y.2‖ ^ 2 / 2) z :=
    (hasFDerivAt_div_const (DifferentiableAt.norm_sq ℝ hsnd).hasFDerivAt 2).differentiableAt
  have hn : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ ‖y.1‖) z :=
    DifferentiableAt.norm ℝ hfst hz
  have hinv : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ ‖y.1‖⁻¹) z :=
    DifferentiableAt.inv hn (norm_ne_zero_iff.mpr hz)
  have h2 : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ μ / ‖y.1‖) z := by
    simpa only [div_eq_mul_inv] using (hinv.hasFDerivAt.const_mul μ).differentiableAt
  exact h1.sub h2

/-- Rotating-frame Kepler equation: if `z_f` solves the fixed-frame Kepler Hamiltonian flow away
from collision, `rotFrameMap c Ω t (z_f t)` solves `keplerCartesianHamiltonian μ +
rotFrameRemainder Ω c`. -/
theorem hasDerivAt_rotFrameMap_kepler {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1)
    (μ Ω : ℝ) {z_f : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hne : (z_f t).1 ≠ 0)
    (hz : HasDerivAt z_f
      (TauCeti.stdSymplecticForm.hamiltonianVectorField (keplerCartesianHamiltonian μ) (z_f t))
      t) :
    HasDerivAt (fun s ↦ rotFrameMap c Ω s (z_f s))
      (TauCeti.stdSymplecticForm.hamiltonianVectorField
        (fun y ↦ keplerCartesianHamiltonian μ y + rotFrameRemainder Ω c y)
        (rotFrameMap c Ω t (z_f t))) t :=
  hasDerivAt_rotFrameMap_hamiltonianVectorField hc Ω
    (keplerCartesianHamiltonian_rotFrameMap hc μ Ω t)
    (differentiableAt_keplerCartesianHamiltonian μ hne) hz

/-- Raw rotating-frame KS perturbation `𝒫 = -(4 r Ω / α) (G · c)` (eq. 978). -/
@[expose]
noncomputable def rotPerturbRaw (α Ω : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) : ℝ :=
  -(4 * ksRadius α v * Ω / α) *
    ⟪(1 / 2 : ℝ) • (quatWedge v V).vecPart +
      (⟪(quatWedge (star v) (star V)).vecPart, c⟫ / (2 * ksRadius α v)) •
        ksForward α c v, c⟫

/-- Definitional formula for `Papers.arxiv_1701_02147.rotPerturbRaw`. -/
theorem rotPerturbRaw_def (α Ω : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) :
    rotPerturbRaw α Ω c v V =
      -(4 * ksRadius α v * Ω / α) *
        ⟪(1 / 2 : ℝ) • (quatWedge v V).vecPart +
          (⟪(quatWedge (star v) (star V)).vecPart, c⟫ / (2 * ksRadius α v)) •
            ksForward α c v, c⟫ := rfl

end RotatingFrame

/-! ### 2. Simplification to `P_m` and Verified Source Erratum in Eq. (97) (§5.2) -/

section Simplification

/-- Angular invariant `H = (v.vecPart × V.vecPart) · c` (Eq. (98)). -/
@[expose]
noncomputable def rotAngularInvariant (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) : ℝ :=
  ⟪WithLp.toLp 2 (WithLp.ofLp v.vecPart ⨯₃ WithLp.ofLp V.vecPart), c⟫

/-- Definitional formula for `Papers.arxiv_1701_02147.rotAngularInvariant`. -/
theorem rotAngularInvariant_def (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) :
    rotAngularInvariant c v V =
      ⟪WithLp.toLp 2 (WithLp.ofLp v.vecPart ⨯₃ WithLp.ofLp V.vecPart), c⟫ := rfl

/-- Modified rotating-frame KS perturbation `𝒫_m = -(4 r / α) Ω H` (Eq. (98)). -/
@[expose]
noncomputable def rotPerturbMod (α Ω : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) : ℝ :=
  -(4 * ksRadius α v / α) * Ω * rotAngularInvariant c v V

/-- Definitional formula for `Papers.arxiv_1701_02147.rotPerturbMod`. -/
theorem rotPerturbMod_def (α Ω : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) :
    rotPerturbMod α Ω c v V = -(4 * ksRadius α v / α) * Ω * rotAngularInvariant c v V := rfl

/-- Sum of `quatWedge v V` and `quatWedge (star v) (star V)` cancels scalar-part terms and
equals `2 • (v.vecPart × V.vecPart)`. -/
theorem vecPart_quatWedge_add_star (v V : ℍ) :
    (quatWedge v V).vecPart + (quatWedge (star v) (star V)).vecPart =
      (2 : ℝ) • WithLp.toLp 2 (WithLp.ofLp v.vecPart ⨯₃ WithLp.ofLp V.vecPart) := by
  rw [vecPart_quatWedge, quatWedge_star_star, Quaternion.vecPart_ofVec]; module

/-- Projection of `quatWedge v V + quatWedge (star v) (star V)` onto `c` equals
`2 * rotAngularInvariant c v V`. -/
theorem inner_vecPart_quatWedge_add_star (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) :
    ⟪(quatWedge v V).vecPart, c⟫ + ⟪(quatWedge (star v) (star V)).vecPart, c⟫ =
      2 * rotAngularInvariant c v V := by
  rw [← inner_add_left, vecPart_quatWedge_add_star, real_inner_smul_left, rotAngularInvariant_def]

/-- Repaired Eq. (97) identity (correcting the sign of `⟪x, c⟫`): for `α ≠ 0` and `v ≠ 0`,
`rotPerturbMod α Ω c v V = rotPerturbRaw α Ω c v V -
(2 * Ω / α) * (ksRadius α v - ⟪ksForward α c v, c⟫) * ⟪(quatWedge (star v) (star V)).vecPart, c⟫`.
-/
theorem rotPerturbMod_eq_sub_repaired {α : ℝ} (hα : α ≠ 0) (Ω : ℝ)
    (c : EuclideanSpace ℝ (Fin 3)) {v : ℍ} (hv : v ≠ 0) (V : ℍ) :
    rotPerturbMod α Ω c v V =
      rotPerturbRaw α Ω c v V -
        (2 * Ω / α) * (ksRadius α v - ⟪ksForward α c v, c⟫) *
          ⟪(quatWedge (star v) (star V)).vecPart, c⟫ := by
  have hr : ksRadius α v ≠ 0 := by
    rw [ksRadius_def]; exact div_ne_zero (Quaternion.normSq_ne_zero.mpr hv) hα
  have hw : ⟪(quatWedge v V).vecPart, c⟫ =
      2 * rotAngularInvariant c v V - ⟪(quatWedge (star v) (star V)).vecPart, c⟫ := by
    linarith [inner_vecPart_quatWedge_add_star c v V]
  rw [rotPerturbMod_def, rotPerturbRaw_def, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, hw]
  field_simp [hα, hr]; ring

/-- On the KS bilinear constraint manifold `⟪(quatWedge (star v) (star V)).vecPart, c⟫ = 0`,
`rotPerturbMod` coincides with `rotPerturbRaw`. -/
theorem rotPerturbMod_eq_rotPerturbRaw_of_constraint {α Ω : ℝ} {c : EuclideanSpace ℝ (Fin 3)}
    {v V : ℍ} (hJ : ⟪(quatWedge (star v) (star V)).vecPart, c⟫ = 0) :
    rotPerturbMod α Ω c v V = rotPerturbRaw α Ω c v V := by
  by_cases hα : α = 0
  · subst hα; simp [rotPerturbMod_def, rotPerturbRaw_def]
  · by_cases hv : v = 0
    · subst hv; simp [rotPerturbMod_def, rotPerturbRaw_def]
    · rw [rotPerturbMod_eq_sub_repaired hα Ω c hv V, hJ, mul_zero, sub_zero]

/-- Equivalence of `rotPerturbRaw` with the exact Cartesian angular-momentum formula
`-(4 * ksRadius α v * Ω / α) * ⟪keplerAngMom (ksForward α c v) (ksMomentum α c v V), c⟫`
(`α ≠ 0`, `‖c‖ = 1`, `v ≠ 0`). -/
theorem rotPerturbRaw_eq_keplerAngMom {α : ℝ} (hα : α ≠ 0) (Ω : ℝ)
    {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) {v : ℍ} (hv : v ≠ 0) (V : ℍ) :
    rotPerturbRaw α Ω c v V =
      -(4 * ksRadius α v * Ω / α) *
        ⟪keplerAngMom (ksForward α c v) (ksMomentum α c v V), c⟫ := by
  rw [rotPerturbRaw_def, keplerAngMom_eq_wedge hα hc hv V, ksBilinear_def, ksBilinearVec_def,
    ksBilinearQuat_def]

/-- Repaired Eq. (97) identity phrased directly in terms of `ksBilinear c v V` (`α ≠ 0`,
`v ≠ 0`). -/
theorem rotPerturbMod_eq_sub_ksBilinear {α : ℝ} (hα : α ≠ 0) (Ω : ℝ)
    (c : EuclideanSpace ℝ (Fin 3)) {v : ℍ} (hv : v ≠ 0) (V : ℍ) :
    rotPerturbMod α Ω c v V =
      rotPerturbRaw α Ω c v V -
        (2 * Ω / α) * (ksRadius α v - ⟪ksForward α c v, c⟫) * ksBilinear c v V := by
  rw [rotPerturbMod_eq_sub_repaired hα Ω c hv V, ksBilinear_def, ksBilinearVec_def,
    ksBilinearQuat_def]

/-- Compiling counterexample to the printed `(x · c + r)` factor in Eq. (97) (line 988):
at `α = 1`, `Ω = 1`, `c = e₁`, `v = 1`, `V = ⟨0, 1, 0, 0⟩`, `rotPerturbRaw = rotPerturbMod = 0`
whereas the printed right-hand side evaluates to `4`. -/
theorem rotPerturb_paper_sign_counterexample :
    let α : ℝ := 1; let Ω : ℝ := 1
    let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let v : ℍ := 1; let V : ℍ := ⟨0, 1, 0, 0⟩
    ‖c‖ = 1 ∧ ksRadius α v = 1 ∧ ksForward α c v = c ∧
      rotPerturbRaw α Ω c v V = 0 ∧ rotPerturbMod α Ω c v V = 0 ∧
      rotPerturbRaw α Ω c v V - (2 * Ω / α) * (⟪ksForward α c v, c⟫ + ksRadius α v) *
          ⟪(quatWedge (star v) (star V)).vecPart, c⟫ = 4 ∧
      rotPerturbRaw α Ω c v V - (2 * Ω / α) * (⟪ksForward α c v, c⟫ + ksRadius α v) *
          ⟪(quatWedge (star v) (star V)).vecPart, c⟫ ≠ rotPerturbMod α Ω c v V := by
  intro α Ω c v V
  have hc : ‖c‖ = 1 := norm_unit_vec_mk (by norm_num)
  have hrad : ksRadius α v = 1 := by rw [ksRadius_def]; norm_num [α, v]
  have hfw : ksForward α c v = c := by rw [ksForward_eq_inv_smul_rotateVec]; simp [α, v]
  have hcc : ⟪c, c⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hc, one_pow]
  have hv_vec : v.vecPart = 0 := Quaternion.vecPart_one
  have hV_vec : V.vecPart = c := by ext i; fin_cases i <;> simp [Quaternion.vecPart_def, V, c]
  have h0c : WithLp.toLp 2 (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin 3)) ⨯₃ WithLp.ofLp c) = 0 := by
    ext i; fin_cases i <;> simp
  have hw : ⟪(quatWedge v V).vecPart, c⟫ = 1 := by
    rw [vecPart_quatWedge, hv_vec, Quaternion.re_one, one_smul, hV_vec, smul_zero, sub_zero,
      h0c, add_zero, hcc]
  have hJ : ⟪(quatWedge (star v) (star V)).vecPart, c⟫ = -1 := by
    have hreV : V.re = 0 := rfl
    rw [quatWedge_star_star, Quaternion.vecPart_ofVec, hreV, Quaternion.re_one, hv_vec, hV_vec,
      zero_smul, one_smul, zero_sub, h0c, add_zero, inner_neg_left, hcc]
  have hH : rotAngularInvariant c v V = 0 := by rw [rotAngularInvariant_def, hv_vec]; simp
  have hraw : rotPerturbRaw α Ω c v V = 0 := by
    rw [rotPerturbRaw_def, inner_add_left, real_inner_smul_left, real_inner_smul_left, hw, hJ,
      hrad, hfw, hcc]; norm_num [α, Ω]
  have hmod : rotPerturbMod α Ω c v V = 0 := by rw [rotPerturbMod_def, hH]; ring
  have hprinted : rotPerturbRaw α Ω c v V - (2 * Ω / α) * (⟪ksForward α c v, c⟫ + ksRadius α v) *
        ⟪(quatWedge (star v) (star V)).vecPart, c⟫ = 4 := by
    rw [hraw, hfw, hcc, hrad, hJ]; norm_num [α, Ω]
  refine ⟨hc, hrad, hfw, hraw, hmod, hprinted, ?_⟩
  rw [hprinted, hmod]; norm_num

end Simplification

/-! ### 3. Modified Rotating-Frame KS Hamiltonian and Split Equations of Motion (§5.2) -/

section HamiltonianAndODE

/-- Modified rotating-frame KS Hamiltonian on extended phase space `(ℍ × ℍ) × (ℝ × ℝ)`
(Eq. (99)). -/
@[expose]
noncomputable def rotKSHamiltonian (α μ Ω : ℝ) (c : EuclideanSpace ℝ (Fin 3)) :
    (ℍ × ℍ) × (ℝ × ℝ) → ℝ :=
  fun ((v, V), (_, Vstar)) ↦
    ⟪V, V⟫ / 2 + (4 * Vstar * ⟪v, v⟫) / α ^ 2 - 4 * μ / α -
      (4 * Ω * ⟪v, v⟫ / α ^ 2) * rotAngularInvariant c v V

/-- Definitional formula for `Papers.arxiv_1701_02147.rotKSHamiltonian`. -/
theorem rotKSHamiltonian_def (α μ Ω : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ)
    (vstar Vstar : ℝ) :
    rotKSHamiltonian α μ Ω c ((v, V), (vstar, Vstar)) =
      ⟪V, V⟫ / 2 + (4 * Vstar * ⟪v, v⟫) / α ^ 2 - 4 * μ / α -
        (4 * Ω * ⟪v, v⟫ / α ^ 2) * rotAngularInvariant c v V := rfl

/-- Decomposition of `rotKSHamiltonian` as unperturbed KS Hamiltonian plus `rotPerturbMod`. -/
theorem rotKSHamiltonian_eq_add_rotPerturbMod {α : ℝ} (hα : α ≠ 0) (μ Ω : ℝ)
    (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) (vstar Vstar : ℝ) :
    rotKSHamiltonian α μ Ω c ((v, V), (vstar, Vstar)) =
      (⟪V, V⟫ / 2 + 4 * Vstar * ksRadius α v / α - 4 * μ / α) +
        rotPerturbMod α Ω c v V := by
  rw [rotKSHamiltonian_def, rotPerturbMod_def, ksRadius_def]
  simp only [Quaternion.inner_self]; field_simp [hα]; ring

/-- Squared frequency `w² = 8 (V* - Ω H) / α²` of the rotating-frame KS oscillator (Eq. (102)).
-/
@[expose]
noncomputable def rotFreqSq (α Ω : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (Vstar : ℝ) (v V : ℍ) : ℝ :=
  8 * (Vstar - Ω * rotAngularInvariant c v V) / α ^ 2

/-- Definitional formula for `Papers.arxiv_1701_02147.rotFreqSq`. -/
theorem rotFreqSq_def (α Ω : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (Vstar : ℝ) (v V : ℍ) :
    rotFreqSq α Ω c Vstar v V = 8 * (Vstar - Ω * rotAngularInvariant c v V) / α ^ 2 := rfl

/-- Frequency `w = 2 √(2 (V* - Ω H)) / α` of the rotating-frame KS oscillator (Eq. (102)). -/
@[expose]
noncomputable def rotFreq (α Ω : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (Vstar : ℝ) (v V : ℍ) : ℝ :=
  2 * Real.sqrt (2 * (Vstar - Ω * rotAngularInvariant c v V)) / α

/-- Definitional formula for `Papers.arxiv_1701_02147.rotFreq`. -/
theorem rotFreq_def (α Ω : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (Vstar : ℝ) (v V : ℍ) :
    rotFreq α Ω c Vstar v V = 2 * Real.sqrt (2 * (Vstar - Ω * rotAngularInvariant c v V)) / α :=
  rfl

/-- Squaring `rotFreq` recovers `rotFreqSq` whenever `0 ≤ V* - Ω H`. -/
theorem rotFreq_sq (α Ω : ℝ) (c : EuclideanSpace ℝ (Fin 3)) {Vstar : ℝ} {v V : ℍ}
    (hpos : 0 ≤ Vstar - Ω * rotAngularInvariant c v V) :
    rotFreq α Ω c Vstar v V ^ 2 = rotFreqSq α Ω c Vstar v V := by
  rw [rotFreq_def, rotFreqSq_def, div_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring

/-- Exact Fréchet derivative of `rotAngularInvariant c` on `ℍ × ℍ`. -/
theorem hasFDerivAt_rotAngularInvariant (c : EuclideanSpace ℝ (Fin 3)) (p : ℍ × ℍ) :
    HasFDerivAt (fun q : ℍ × ℍ ↦ rotAngularInvariant c q.1 q.2)
      ((innerSL ℝ (Quaternion.ofVec
          (-(WithLp.toLp 2 (WithLp.ofLp c ⨯₃ WithLp.ofLp p.2.vecPart))))).coprod
        (innerSL ℝ (Quaternion.ofVec
          (WithLp.toLp 2 (WithLp.ofLp c ⨯₃ WithLp.ofLp p.1.vecPart))))) p := by
  let vpProd := (vecPartCLM.comp (ContinuousLinearMap.fst ℝ ℍ ℍ)).prod
    (vecPartCLM.comp (ContinuousLinearMap.snd ℝ ℍ ℍ))
  refine ((hasFDerivAt_inner_cross c (p.1.vecPart, p.2.vecPart)).comp p
    vpProd.hasFDerivAt).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨δv, δV⟩ ↦ ?_
  simp [vpProd, inner_ofVec_left, cross_anticomm_lp p.2.vecPart c, inner_neg_left]

private lemma hasFDerivAt_rotAngularInvariant_ext (c : EuclideanSpace ℝ (Fin 3))
    (y : (ℍ × ℍ) × (ℝ × ℝ)) :
    HasFDerivAt (fun z : (ℍ × ℍ) × (ℝ × ℝ) ↦ rotAngularInvariant c z.1.1 z.1.2)
      (((innerSL ℝ (Quaternion.ofVec
          (-(WithLp.toLp 2 (WithLp.ofLp c ⨯₃ WithLp.ofLp y.1.2.vecPart))))).coprod
        (innerSL ℝ (Quaternion.ofVec
          (WithLp.toLp 2 (WithLp.ofLp c ⨯₃ WithLp.ofLp y.1.1.vecPart))))).comp
        (ContinuousLinearMap.fst ℝ (ℍ × ℍ) (ℝ × ℝ))) y :=
  (hasFDerivAt_rotAngularInvariant c y.1).comp y
    (ContinuousLinearMap.fst ℝ (ℍ × ℍ) (ℝ × ℝ)).hasFDerivAt

/-- Exact Fréchet derivative of `rotKSHamiltonian α μ Ω c` on `(ℍ × ℍ) × (ℝ × ℝ)`. -/
theorem hasFDerivAt_rotKSHamiltonian (α μ Ω : ℝ) (c : EuclideanSpace ℝ (Fin 3))
    (y : (ℍ × ℍ) × (ℝ × ℝ)) :
    HasFDerivAt (rotKSHamiltonian α μ Ω c)
      (((innerSL ℝ (rotFreqSq α Ω c y.2.2 y.1.1 y.1.2 • y.1.1 +
            (4 * ksRadius α y.1.1 / α) • Quaternion.ofVec
              (WithLp.toLp 2 (WithLp.ofLp (Ω • c) ⨯₃ WithLp.ofLp y.1.2.vecPart)))).coprod
          (innerSL ℝ (y.1.2 - (4 * ksRadius α y.1.1 / α) • Quaternion.ofVec
              (WithLp.toLp 2 (WithLp.ofLp (Ω • c) ⨯₃ WithLp.ofLp y.1.1.vecPart))))).coprod
        ((0 : ℝ →L[ℝ] ℝ).coprod ((4 * ksRadius α y.1.1 / α) • ContinuousLinearMap.id ℝ ℝ)))
      y := by
  rcases y with ⟨⟨v, V⟩, ⟨vstar, Vstar⟩⟩
  let fP : ((ℍ × ℍ) × (ℝ × ℝ)) →L[ℝ] (ℍ × ℍ) := ContinuousLinearMap.fst ℝ (ℍ × ℍ) (ℝ × ℝ)
  let fv : ((ℍ × ℍ) × (ℝ × ℝ)) →L[ℝ] ℍ := (ContinuousLinearMap.fst ℝ ℍ ℍ).comp fP
  let fV : ((ℍ × ℍ) × (ℝ × ℝ)) →L[ℝ] ℍ := (ContinuousLinearMap.snd ℝ ℍ ℍ).comp fP
  let fVstar : ((ℍ × ℍ) × (ℝ × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℍ × ℍ) (ℝ × ℝ))
  let y0 : (ℍ × ℍ) × (ℝ × ℝ) := ((v, V), (vstar, Vstar))
  have hfV : HasFDerivAt fV fV y0 := fV.hasFDerivAt
  have hfv : HasFDerivAt fv fv y0 := fv.hasFDerivAt
  have hfVstar : HasFDerivAt fVstar fVstar y0 := fVstar.hasFDerivAt
  have hVV := hasFDerivAt_div_const (HasFDerivAt.inner ℝ hfV hfV) 2
  have hvv := HasFDerivAt.inner ℝ hfv hfv
  have hVstarvv := hasFDerivAt_div_const ((hfVstar.const_mul 4).mul hvv) (α ^ 2)
  have hH := hasFDerivAt_rotAngularInvariant_ext c y0
  have hpert := (hasFDerivAt_div_const (hvv.const_mul (4 * Ω)) (α ^ 2)).mul hH
  have hall := ((hVV.add hVstarvv).sub (hasFDerivAt_const (4 * μ / α) y0)).sub hpert
  refine hall.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨⟨δv, δV⟩, ⟨δvstar, δVstar⟩⟩ ↦ ?_
  simp only [sub_apply, add_apply, smul_apply, zero_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    fderivInnerCLM_apply, innerSL_apply_apply, smul_eq_mul, fP, fv, fV, fVstar, inner_add_left,
    inner_sub_left, real_inner_smul_left, inner_ofVec_left, cross_smul_left, inner_neg_left,
    ksRadius_def, Quaternion.inner_self, rotFreqSq_def, rotAngularInvariant_def]
  rw [real_inner_comm v δv, real_inner_comm V δV]; ring

/-- `rotKSHamiltonian α μ Ω c` is everywhere Fréchet differentiable. -/
theorem differentiable_rotKSHamiltonian (α μ Ω : ℝ) (c : EuclideanSpace ℝ (Fin 3)) :
    Differentiable ℝ (rotKSHamiltonian α μ Ω c) := fun y ↦
  (hasFDerivAt_rotKSHamiltonian α μ Ω c y).differentiableAt

/-- Exact Hamiltonian vector field of `rotKSHamiltonian α μ Ω c` under
`(TauCeti.stdSymplecticForm (V := ℍ)).extended`. -/
theorem hamiltonianVectorField_rotKSHamiltonian (α μ Ω : ℝ) (c : EuclideanSpace ℝ (Fin 3))
    (v V : ℍ) (vstar Vstar : ℝ) :
    (TauCeti.stdSymplecticForm (V := ℍ)).extended.hamiltonianVectorField
        (rotKSHamiltonian α μ Ω c) ((v, V), (vstar, Vstar)) =
      ((V - (4 * ksRadius α v / α) •
          Quaternion.ofVec (WithLp.toLp 2 (WithLp.ofLp (Ω • c) ⨯₃ WithLp.ofLp v.vecPart)),
        -rotFreqSq α Ω c Vstar v V • v - (4 * ksRadius α v / α) •
          Quaternion.ofVec (WithLp.toLp 2 (WithLp.ofLp (Ω • c) ⨯₃ WithLp.ofLp V.vecPart))),
        (4 * ksRadius α v / α, 0)) := by
  rw [eq_comm, TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff,
    (hasFDerivAt_rotKSHamiltonian α μ Ω c ((v, V), (vstar, Vstar))).fderiv]
  rintro ⟨⟨δv, δV⟩, ⟨δvstar, δVstar⟩⟩
  rw [TauCeti.SymplecticForm.extended_apply, TauCeti.stdSymplecticForm_apply]
  simp only [ContinuousLinearMap.coprod_apply, zero_apply, smul_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, inner_add_left,
    inner_sub_left, real_inner_smul_left, inner_neg_left, neg_smul]
  ring

private lemma hasDerivAt_fst_snd_of_rotKSHamiltonian {α μ Ω : ℝ}
    {c : EuclideanSpace ℝ (Fin 3)} {γ : ℝ → (ℍ × ℍ) × (ℝ × ℝ)} {τ : ℝ}
    (hγ : HasDerivAt γ
      ((TauCeti.stdSymplecticForm (V := ℍ)).extended.hamiltonianVectorField
        (rotKSHamiltonian α μ Ω c) (γ τ)) τ) :
    HasDerivAt (fun s ↦ (γ s).1.1)
        ((γ τ).1.2 - (4 * ksRadius α (γ τ).1.1 / α) • Quaternion.ofVec
          (WithLp.toLp 2 (WithLp.ofLp (Ω • c) ⨯₃ WithLp.ofLp (γ τ).1.1.vecPart))) τ ∧
      HasDerivAt (fun s ↦ (γ s).1.2)
        (-rotFreqSq α Ω c (γ τ).2.2 (γ τ).1.1 (γ τ).1.2 • (γ τ).1.1 -
          (4 * ksRadius α (γ τ).1.1 / α) • Quaternion.ofVec
            (WithLp.toLp 2 (WithLp.ofLp (Ω • c) ⨯₃ WithLp.ofLp (γ τ).1.2.vecPart))) τ := by
  have hv := ((ContinuousLinearMap.fst ℝ ℍ ℍ).comp
    (ContinuousLinearMap.fst ℝ (ℍ × ℍ) (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt τ hγ
  have hV := ((ContinuousLinearMap.snd ℝ ℍ ℍ).comp
    (ContinuousLinearMap.fst ℝ (ℍ × ℍ) (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt τ hγ
  rw [← Prod.mk.eta (p := γ τ), ← Prod.mk.eta (p := (γ τ).1), ← Prod.mk.eta (p := (γ τ).2),
    hamiltonianVectorField_rotKSHamiltonian] at hv hV
  exact ⟨hv, hV⟩

/-- Scalar part (Eq. (100)) of the equations of motion along any integral curve of
`rotKSHamiltonian`. -/
theorem hasDerivAt_re_of_rotKSHamiltonian {α μ Ω : ℝ} {c : EuclideanSpace ℝ (Fin 3)}
    {γ : ℝ → (ℍ × ℍ) × (ℝ × ℝ)} {τ : ℝ}
    (hγ : HasDerivAt γ
      ((TauCeti.stdSymplecticForm (V := ℍ)).extended.hamiltonianVectorField
        (rotKSHamiltonian α μ Ω c) (γ τ)) τ) :
    HasDerivAt (fun s ↦ (γ s).1.1.re) (γ τ).1.2.re τ ∧
      HasDerivAt (fun s ↦ (γ s).1.2.re)
        (-rotFreqSq α Ω c (γ τ).2.2 (γ τ).1.1 (γ τ).1.2 * (γ τ).1.1.re) τ := by
  have ⟨hv, hV⟩ := hasDerivAt_fst_snd_of_rotKSHamiltonian hγ
  exact ⟨(reCLM.hasFDerivAt.comp_hasDerivAt τ hv).congr_deriv (by simp [reCLM_apply]),
    (reCLM.hasFDerivAt.comp_hasDerivAt τ hV).congr_deriv (by simp [reCLM_apply])⟩

/-- Vector part (Eq. (101)) of the equations of motion along any integral curve of
`rotKSHamiltonian`. -/
theorem hasDerivAt_vecPart_of_rotKSHamiltonian {α μ Ω : ℝ} {c : EuclideanSpace ℝ (Fin 3)}
    {γ : ℝ → (ℍ × ℍ) × (ℝ × ℝ)} {τ : ℝ}
    (hγ : HasDerivAt γ
      ((TauCeti.stdSymplecticForm (V := ℍ)).extended.hamiltonianVectorField
        (rotKSHamiltonian α μ Ω c) (γ τ)) τ) :
    HasDerivAt (fun s ↦ (γ s).1.1.vecPart)
        ((γ τ).1.2.vecPart - (4 * ksRadius α (γ τ).1.1 / α) •
          WithLp.toLp 2 (WithLp.ofLp (Ω • c) ⨯₃ WithLp.ofLp (γ τ).1.1.vecPart)) τ ∧
      HasDerivAt (fun s ↦ (γ s).1.2.vecPart)
        (-rotFreqSq α Ω c (γ τ).2.2 (γ τ).1.1 (γ τ).1.2 • (γ τ).1.1.vecPart -
          (4 * ksRadius α (γ τ).1.1 / α) •
            WithLp.toLp 2 (WithLp.ofLp (Ω • c) ⨯₃ WithLp.ofLp (γ τ).1.2.vecPart)) τ := by
  have ⟨hv, hV⟩ := hasDerivAt_fst_snd_of_rotKSHamiltonian hγ
  exact ⟨(vecPartCLM.hasFDerivAt.comp_hasDerivAt τ hv).congr_deriv
      (by simp [vecPartCLM_apply, sub_eq_add_neg]),
    (vecPartCLM.hasFDerivAt.comp_hasDerivAt τ hV).congr_deriv
      (by simp [vecPartCLM_apply, sub_eq_add_neg])⟩

/-- Extended time and energy equations (Eq. (103)) along any integral curve of
`rotKSHamiltonian`: `(v*)' = 4 r / α` and `(V*)' = 0`. -/
theorem hasDerivAt_ext_of_rotKSHamiltonian {α μ Ω : ℝ} {c : EuclideanSpace ℝ (Fin 3)}
    {γ : ℝ → (ℍ × ℍ) × (ℝ × ℝ)} {τ : ℝ}
    (hγ : HasDerivAt γ
      ((TauCeti.stdSymplecticForm (V := ℍ)).extended.hamiltonianVectorField
        (rotKSHamiltonian α μ Ω c) (γ τ)) τ) :
    HasDerivAt (fun s ↦ (γ s).2.1) (4 * ksRadius α (γ τ).1.1 / α) τ ∧
      HasDerivAt (fun s ↦ (γ s).2.2) 0 τ := by
  have h2 := (ContinuousLinearMap.snd ℝ (ℍ × ℍ) (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt τ hγ
  rw [← Prod.mk.eta (p := γ τ), ← Prod.mk.eta (p := (γ τ).1), ← Prod.mk.eta (p := (γ τ).2),
    hamiltonianVectorField_rotKSHamiltonian] at h2
  have hv := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ h2
  have hV := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ h2
  refine ⟨by convert hv using 1 <;> [rfl; simp], by convert hV using 1 <;> [rfl; simp]⟩

/-- Poisson bracket conservation (line 1015):
`{rotAngularInvariant c v V, rotKSHamiltonian α μ Ω c} = 0`. -/
theorem poissonBracket_rotAngularInvariant_rotKSHamiltonian (α μ Ω : ℝ)
    (c : EuclideanSpace ℝ (Fin 3)) (y : (ℍ × ℍ) × (ℝ × ℝ)) :
    (TauCeti.stdSymplecticForm (V := ℍ)).extended.poissonBracket
        (fun z ↦ rotAngularInvariant c z.1.1 z.1.2) (rotKSHamiltonian α μ Ω c) y = 0 := by
  rcases y with ⟨⟨v, V⟩, ⟨vstar, Vstar⟩⟩
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv, hamiltonianVectorField_rotKSHamiltonian,
    (hasFDerivAt_rotAngularInvariant_ext c ((v, V), (vstar, Vstar))).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_ofVec_left, sub_eq_add_neg,
    Quaternion.vecPart_ofVec, inner_add_right, inner_neg_right, real_inner_smul_right,
    inner_neg_left, inner_cross_comm_left c V.vecPart V.vecPart,
    inner_cross_comm_left c v.vecPart v.vecPart, cross_self_lp, inner_zero_left, neg_zero,
    mul_zero, zero_add]
  rw [cross_smul_left, cross_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm (WithLp.toLp 2 (WithLp.ofLp c ⨯₃ WithLp.ofLp V.vecPart))
      (WithLp.toLp 2 (WithLp.ofLp c ⨯₃ WithLp.ofLp v.vecPart))]
  ring

/-- Along any integral curve of `rotKSHamiltonian` on a preconnected set `s`, `H` is constant. -/
theorem rotAngularInvariant_eq_of_integralCurve {α μ Ω : ℝ} {c : EuclideanSpace ℝ (Fin 3)}
    {γ : ℝ → (ℍ × ℍ) × (ℝ × ℝ)} {s : Set ℝ} (hs : IsPreconnected s)
    (hγ : ∀ τ ∈ s, HasDerivAt γ
      ((TauCeti.stdSymplecticForm (V := ℍ)).extended.hamiltonianVectorField
        (rotKSHamiltonian α μ Ω c) (γ τ)) τ)
    {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ s) (hτ : τ ∈ s) :
    rotAngularInvariant c (γ τ).1.1 (γ τ).1.2 =
      rotAngularInvariant c (γ τ₀).1.1 (γ τ₀).1.2 := by
  refine eq_of_hasDerivWithinAt_zero (fun u ↦ rotAngularInvariant c (γ u).1.1 (γ u).1.2)
    hs (fun t ht ↦ ?_) hτ₀ hτ
  have hF := hasFDerivAt_rotAngularInvariant_ext c (γ t)
  refine (hF.comp_hasDerivWithinAt t (hγ t ht).hasDerivWithinAt).congr_deriv ?_
  have hpb := poissonBracket_rotAngularInvariant_rotKSHamiltonian α μ Ω c (γ t)
  rwa [TauCeti.SymplecticForm.poissonBracket_eq_fderiv, hF.fderiv] at hpb

/-- Along any integral curve of `rotKSHamiltonian` on a preconnected set `s`, `V*` is constant. -/
theorem vstarMom_eq_of_integralCurve {α μ Ω : ℝ} {c : EuclideanSpace ℝ (Fin 3)}
    {γ : ℝ → (ℍ × ℍ) × (ℝ × ℝ)} {s : Set ℝ} (hs : IsPreconnected s)
    (hγ : ∀ τ ∈ s, HasDerivAt γ
      ((TauCeti.stdSymplecticForm (V := ℍ)).extended.hamiltonianVectorField
        (rotKSHamiltonian α μ Ω c) (γ τ)) τ)
    {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ s) (hτ : τ ∈ s) :
    (γ τ).2.2 = (γ τ₀).2.2 :=
  eq_of_hasDerivWithinAt_zero (fun u ↦ (γ u).2.2) hs
    (fun t ht ↦ (hasDerivAt_ext_of_rotKSHamiltonian (hγ t ht)).2.hasDerivWithinAt) hτ₀ hτ

/-- Along any integral curve of `rotKSHamiltonian` on a preconnected set `s`, `rotFreqSq` is
constant. -/
theorem rotFreqSq_eq_of_integralCurve {α μ Ω : ℝ} {c : EuclideanSpace ℝ (Fin 3)}
    {γ : ℝ → (ℍ × ℍ) × (ℝ × ℝ)} {s : Set ℝ} (hs : IsPreconnected s)
    (hγ : ∀ τ ∈ s, HasDerivAt γ
      ((TauCeti.stdSymplecticForm (V := ℍ)).extended.hamiltonianVectorField
        (rotKSHamiltonian α μ Ω c) (γ τ)) τ) {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ s) (hτ : τ ∈ s) :
    rotFreqSq α Ω c (γ τ).2.2 (γ τ).1.1 (γ τ).1.2 =
      rotFreqSq α Ω c (γ τ₀).2.2 (γ τ₀).1.1 (γ τ₀).1.2 := by
  rw [rotFreqSq_def, rotFreqSq_def, rotAngularInvariant_eq_of_integralCurve hs hγ hτ₀ hτ,
    vstarMom_eq_of_integralCurve hs hγ hτ₀ hτ]

/-- Along any integral curve of `rotKSHamiltonian` on a preconnected set `s`, `rotFreq` is
constant. -/
theorem rotFreq_eq_of_integralCurve {α μ Ω : ℝ} {c : EuclideanSpace ℝ (Fin 3)}
    {γ : ℝ → (ℍ × ℍ) × (ℝ × ℝ)} {s : Set ℝ} (hs : IsPreconnected s)
    (hγ : ∀ τ ∈ s, HasDerivAt γ
      ((TauCeti.stdSymplecticForm (V := ℍ)).extended.hamiltonianVectorField
        (rotKSHamiltonian α μ Ω c) (γ τ)) τ) {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ s) (hτ : τ ∈ s) :
    rotFreq α Ω c (γ τ).2.2 (γ τ).1.1 (γ τ).1.2 =
      rotFreq α Ω c (γ τ₀).2.2 (γ τ₀).1.1 (γ τ₀).1.2 := by
  rw [rotFreq_def, rotFreq_def, rotAngularInvariant_eq_of_integralCurve hs hγ hτ₀ hτ,
    vstarMom_eq_of_integralCurve hs hγ hτ₀ hτ]

end HamiltonianAndODE

/-! ### 4. Matrix Form and Analytical Solution (§5.2) -/

section MatrixAndSolution

/-- Angular-velocity cross-product matrix `C = Ω c^` (Eq. (106)), defined via
`TauCeti.crossProductMatrix`. -/
@[expose]
noncomputable def rotCrossMatrix (Ω : ℝ) (c : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Ω • TauCeti.crossProductMatrix ℝ (WithLp.ofLp c)

/-- Definitional formula for `Papers.arxiv_1701_02147.rotCrossMatrix`. -/
theorem rotCrossMatrix_def (Ω : ℝ) (c : EuclideanSpace ℝ (Fin 3)) :
    rotCrossMatrix Ω c = Ω • TauCeti.crossProductMatrix ℝ (WithLp.ofLp c) := rfl

/-- Explicit `3 × 3` entry representation of `rotCrossMatrix Ω c` (Eq. (106)). -/
theorem rotCrossMatrix_apply (Ω : ℝ) (c : EuclideanSpace ℝ (Fin 3)) :
    rotCrossMatrix Ω c =
      Matrix.of ![![0, -(Ω * c 2), Ω * c 1], ![Ω * c 2, 0, -(Ω * c 0)],
        ![-(Ω * c 1), Ω * c 0, 0]] := by
  rw [rotCrossMatrix_def, TauCeti.crossProductMatrix_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Action of `rotCrossMatrix Ω c` on vectors equals `(Ω • c) × v`. -/
theorem rotCrossMatrix_mulVec (Ω : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v : Fin 3 → ℝ) :
    rotCrossMatrix Ω c *ᵥ v = (Ω • WithLp.ofLp c) ⨯₃ v := by
  rw [rotCrossMatrix_def]
  ext i
  fin_cases i <;>
    (simp [TauCeti.crossProductMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      cross_apply]; ring)

@[simp, grind =] theorem transpose_rotCrossMatrix (Ω : ℝ) (c : EuclideanSpace ℝ (Fin 3)) :
    (rotCrossMatrix Ω c)ᵀ = -rotCrossMatrix Ω c := by
  rw [rotCrossMatrix_def, Matrix.transpose_smul, TauCeti.transpose_crossProductMatrix,
    smul_neg, ← rotCrossMatrix_def]

/-- Matrix ODE for the rotating frame (lines 1080–1083): for `‖c‖ = 1`,
`d/dt R(q(t)) = - C R(q(t))`. -/
theorem hasDerivAt_rotMatrix_rotFrameQuat {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1)
    (Ω t : ℝ) :
    HasDerivAt (fun s ↦ Quaternion.rotMatrix (rotFrameQuat c Ω s))
      (-(rotCrossMatrix Ω c * Quaternion.rotMatrix (rotFrameQuat c Ω t))) t := by
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  let e : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (Pi.single j 1)
  have h1 := hasDerivAt_rotateVec_rotFrameQuat hc Ω (hasDerivAt_const t e) (hasDerivAt_id t)
  have hcoord := (PiLp.proj 2 (fun _ ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t h1
  refine (hcoord.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · have hm := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u i)
      (rotateVec_eq_toLp_rotMatrix_mulVec (rotFrameQuat c Ω s) e)
    simpa [e, Matrix.mulVec_single_one] using hm.symm
  · have hmul : (-(rotCrossMatrix Ω c * Quaternion.rotMatrix (rotFrameQuat c Ω t))) i j =
        -((rotCrossMatrix Ω c *ᵥ
          (Quaternion.rotMatrix (rotFrameQuat c Ω t) *ᵥ Pi.single j 1)) i) := by
      rw [Matrix.neg_apply, ← Matrix.col_apply
        (rotCrossMatrix Ω c * Quaternion.rotMatrix (rotFrameQuat c Ω t)) j i,
        ← Matrix.mulVec_single_one, ← Matrix.mulVec_mulVec]
    have hzero : Quaternion.rotateVec (rotFrameQuat c Ω t) 0 = 0 := by
      simpa using Quaternion.rotateVec_smul (rotFrameQuat c Ω t) 0 e
    dsimp only [id_eq]; rw [hmul, rotCrossMatrix_mulVec, hzero, zero_sub]
    simp only [PiLp.proj_apply, PiLp.neg_apply, one_smul]; congr 1
    have hrot : WithLp.ofLp (Quaternion.rotateVec (rotFrameQuat c Ω t) e) =
        Quaternion.rotMatrix (rotFrameQuat c Ω t) *ᵥ Pi.single j 1 := by
      simpa [e] using ofLp_rotateVec (rotFrameQuat c Ω t) e
    rw [hrot]; rfl

/-- Equivalent `dA/dt + C A = 0` form of `hasDerivAt_rotMatrix_rotFrameQuat` (lines 1080–1083). -/
theorem hasDerivAt_rotMatrix_rotFrameQuat_add_mul {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1)
    (Ω t : ℝ) :
    HasDerivAt (fun s ↦ Quaternion.rotMatrix (rotFrameQuat c Ω s) +
        s • (rotCrossMatrix Ω c * Quaternion.rotMatrix (rotFrameQuat c Ω t))) 0 t := by
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  have hM := hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_rotMatrix_rotFrameQuat hc Ω t) i) j
  have hlin := (hasDerivAt_id t).mul_const
    ((rotCrossMatrix Ω c * Quaternion.rotMatrix (rotFrameQuat c Ω t)) i j)
  refine (hM.add hlin).congr_deriv ?_; simp

/-- Scalar-part harmonic oscillator solution (Eq. (105)). -/
@[expose]
noncomputable def rotKSSolScalar (w u₀ U₀ τ : ℝ) : ℝ × ℝ :=
  (Real.cos (w * τ) * u₀ + Real.sin (w * τ) * (U₀ / w),
    -w * Real.sin (w * τ) * u₀ + Real.cos (w * τ) * U₀)

/-- Definitional formula for `Papers.arxiv_1701_02147.rotKSSolScalar`. -/
theorem rotKSSolScalar_def (w u₀ U₀ τ : ℝ) :
    rotKSSolScalar w u₀ U₀ τ =
      (Real.cos (w * τ) * u₀ + Real.sin (w * τ) * (U₀ / w),
        -w * Real.sin (w * τ) * u₀ + Real.cos (w * τ) * U₀) := rfl

@[simp, grind =] theorem rotKSSolScalar_zero (w u₀ U₀ : ℝ) :
    rotKSSolScalar w u₀ U₀ 0 = (u₀, U₀) := by simp [rotKSSolScalar_def]

/-- Scalar harmonic oscillator ODE verification for `rotKSSolScalar` when `w ≠ 0`. -/
theorem hasDerivAt_rotKSSolScalar {w : ℝ} (hw : w ≠ 0) (u₀ U₀ τ : ℝ) :
    HasDerivAt (fun s ↦ (rotKSSolScalar w u₀ U₀ s).1) (rotKSSolScalar w u₀ U₀ τ).2 τ ∧
      HasDerivAt (fun s ↦ (rotKSSolScalar w u₀ U₀ s).2)
        (-w ^ 2 * (rotKSSolScalar w u₀ U₀ τ).1) τ := by
  have hθ : HasDerivAt (fun s ↦ w * s) w τ := by simpa using (hasDerivAt_id τ).const_mul w
  have hcos := HasDerivAt.cos hθ; have hsin := HasDerivAt.sin hθ
  refine ⟨((hcos.mul_const u₀).add (hsin.mul_const (U₀ / w))).congr_deriv ?_,
    (((hsin.const_mul (-w)).mul_const u₀).add (hcos.mul_const U₀)).congr_deriv ?_⟩
  · rw [rotKSSolScalar_def]; field_simp [hw]
  · rw [rotKSSolScalar_def]; field_simp [hw]; ring

/-- Vector-part rotating-frame KS solution (Eq. (115)). -/
@[expose]
noncomputable def rotKSSolVec (c : EuclideanSpace ℝ (Fin 3)) (Ω w : ℝ)
    (u_vec U_vec : EuclideanSpace ℝ (Fin 3)) (t τ : ℝ) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (Quaternion.rotateVec (rotFrameQuat c Ω t)
      (Real.cos (w * τ) • u_vec + (Real.sin (w * τ) / w) • U_vec),
    Quaternion.rotateVec (rotFrameQuat c Ω t)
      ((-w * Real.sin (w * τ)) • u_vec + Real.cos (w * τ) • U_vec))

/-- Definitional formula for `Papers.arxiv_1701_02147.rotKSSolVec`. -/
theorem rotKSSolVec_def (c : EuclideanSpace ℝ (Fin 3)) (Ω w : ℝ)
    (u_vec U_vec : EuclideanSpace ℝ (Fin 3)) (t τ : ℝ) :
    rotKSSolVec c Ω w u_vec U_vec t τ =
      (Quaternion.rotateVec (rotFrameQuat c Ω t)
          (Real.cos (w * τ) • u_vec + (Real.sin (w * τ) / w) • U_vec),
        Quaternion.rotateVec (rotFrameQuat c Ω t)
          ((-w * Real.sin (w * τ)) • u_vec + Real.cos (w * τ) • U_vec)) := rfl

@[simp, grind =] theorem rotKSSolVec_zero (c : EuclideanSpace ℝ (Fin 3)) (Ω w : ℝ)
    (u_vec U_vec : EuclideanSpace ℝ (Fin 3)) :
    rotKSSolVec c Ω w u_vec U_vec 0 0 = (u_vec, U_vec) := by simp [rotKSSolVec_def]

/-- Matrix–vector representation of `rotKSSolVec` via `Quaternion.rotMatrix` (Eq. (115)). -/
theorem rotKSSolVec_eq_toLp_rotMatrix_mulVec (c : EuclideanSpace ℝ (Fin 3)) (Ω w : ℝ)
    (u_vec U_vec : EuclideanSpace ℝ (Fin 3)) (t τ : ℝ) :
    rotKSSolVec c Ω w u_vec U_vec t τ =
      (WithLp.toLp 2 (Quaternion.rotMatrix (rotFrameQuat c Ω t) *ᵥ
          WithLp.ofLp (Real.cos (w * τ) • u_vec + (Real.sin (w * τ) / w) • U_vec)),
        WithLp.toLp 2 (Quaternion.rotMatrix (rotFrameQuat c Ω t) *ᵥ
          WithLp.ofLp ((-w * Real.sin (w * τ)) • u_vec + Real.cos (w * τ) • U_vec))) := by
  rw [rotKSSolVec_def, rotateVec_eq_toLp_rotMatrix_mulVec, rotateVec_eq_toLp_rotMatrix_mulVec]

/-- Combined quaternion analytical solution `(v(τ), V(τ)) : ℍ × ℍ` (Eq. (105), Eq. (115)).
-/
@[expose]
noncomputable def rotKSSolQuat (c : EuclideanSpace ℝ (Fin 3)) (Ω w : ℝ) (u U : ℍ) (t τ : ℝ) :
    ℍ × ℍ :=
  (Quaternion.mkVec (rotKSSolScalar w u.re U.re τ).1 (rotKSSolVec c Ω w u.vecPart U.vecPart t τ).1,
    Quaternion.mkVec (rotKSSolScalar w u.re U.re τ).2 (rotKSSolVec c Ω w u.vecPart U.vecPart t τ).2)

/-- Definitional formula for `Papers.arxiv_1701_02147.rotKSSolQuat`. -/
theorem rotKSSolQuat_def (c : EuclideanSpace ℝ (Fin 3)) (Ω w : ℝ) (u U : ℍ) (t τ : ℝ) :
    rotKSSolQuat c Ω w u U t τ =
      (Quaternion.mkVec (rotKSSolScalar w u.re U.re τ).1
          (rotKSSolVec c Ω w u.vecPart U.vecPart t τ).1,
        Quaternion.mkVec (rotKSSolScalar w u.re U.re τ).2
          (rotKSSolVec c Ω w u.vecPart U.vecPart t τ).2) := rfl

@[simp, grind =] theorem re_rotKSSolQuat_fst (c : EuclideanSpace ℝ (Fin 3)) (Ω w : ℝ)
    (u U : ℍ) (t τ : ℝ) : (rotKSSolQuat c Ω w u U t τ).1.re = (rotKSSolScalar w u.re U.re τ).1 :=
  by rw [rotKSSolQuat_def, Quaternion.re_mkVec]

@[simp, grind =] theorem vecPart_rotKSSolQuat_fst (c : EuclideanSpace ℝ (Fin 3)) (Ω w : ℝ)
    (u U : ℍ) (t τ : ℝ) :
    (rotKSSolQuat c Ω w u U t τ).1.vecPart = (rotKSSolVec c Ω w u.vecPart U.vecPart t τ).1 := by
  rw [rotKSSolQuat_def, Quaternion.vecPart_mkVec]

@[simp, grind =] theorem re_rotKSSolQuat_snd (c : EuclideanSpace ℝ (Fin 3)) (Ω w : ℝ)
    (u U : ℍ) (t τ : ℝ) : (rotKSSolQuat c Ω w u U t τ).2.re = (rotKSSolScalar w u.re U.re τ).2 :=
  by rw [rotKSSolQuat_def, Quaternion.re_mkVec]

@[simp, grind =] theorem vecPart_rotKSSolQuat_snd (c : EuclideanSpace ℝ (Fin 3)) (Ω w : ℝ)
    (u U : ℍ) (t τ : ℝ) :
    (rotKSSolQuat c Ω w u U t τ).2.vecPart = (rotKSSolVec c Ω w u.vecPart U.vecPart t τ).2 := by
  rw [rotKSSolQuat_def, Quaternion.vecPart_mkVec]

@[simp, grind =] theorem rotKSSolQuat_zero (c : EuclideanSpace ℝ (Fin 3)) (Ω w : ℝ)
    (u U : ℍ) : rotKSSolQuat c Ω w u U 0 0 = (u, U) := by
  rw [rotKSSolQuat_def, rotKSSolScalar_zero, rotKSSolVec_zero,
    Quaternion.mkVec_re_vecPart, Quaternion.mkVec_re_vecPart]

/-- Exact invariance of `rotAngularInvariant c` along `rotKSSolQuat` when `‖c‖ = 1` and
`w ≠ 0`. -/
theorem rotAngularInvariant_rotKSSolQuat {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) (Ω : ℝ)
    {w : ℝ} (hw : w ≠ 0) (u U : ℍ) (t τ : ℝ) :
    rotAngularInvariant c (rotKSSolQuat c Ω w u U t τ).1 (rotKSSolQuat c Ω w u U t τ).2 =
      rotAngularInvariant c u U := by
  let q := rotFrameQuat c Ω t
  have hq : Quaternion.normSq q = 1 := normSq_rotFrameQuat hc Ω t
  have hqc : Quaternion.rotateVec q c = c := by
    simpa [q, rotFrameQuat_def] using Quaternion.rotateVec_axisAngleQuat_self hc (-(Ω * t / 2))
  let x_f := Real.cos (w * τ) • u.vecPart + (Real.sin (w * τ) / w) • U.vecPart
  let X_f := (-w * Real.sin (w * τ)) • u.vecPart + Real.cos (w * τ) • U.vecPart
  rw [rotAngularInvariant_def, vecPart_rotKSSolQuat_fst, vecPart_rotKSSolQuat_snd, rotKSSolVec_def]
  change ⟪WithLp.toLp 2 (WithLp.ofLp (Quaternion.rotateVec q x_f) ⨯₃
      WithLp.ofLp (Quaternion.rotateVec q X_f)), c⟫ = _
  conv_lhs => rw [← Quaternion.rotateVec_cross hq, ← hqc, Quaternion.inner_rotateVec hq]
  have hcross : WithLp.toLp 2 (WithLp.ofLp x_f ⨯₃ WithLp.ofLp X_f) =
      WithLp.toLp 2 (WithLp.ofLp u.vecPart ⨯₃ WithLp.ofLp U.vecPart) := by
    simp only [x_f, X_f, cross_add_left, cross_add_right, cross_smul_left, cross_smul_right,
      cross_self_lp, smul_zero, zero_add, add_zero]
    rw [cross_anticomm_lp U.vecPart u.vecPart, smul_neg, smul_neg, neg_mul, neg_smul, neg_neg,
      smul_smul, smul_smul, ← add_smul]
    have htrig : (w * Real.sin (w * τ)) * (Real.sin (w * τ) / w) +
        Real.cos (w * τ) * Real.cos (w * τ) = 1 := by
      field_simp [hw]; simpa only [sq] using Real.sin_sq_add_cos_sq (w * τ)
    rw [htrig, one_smul]
  rw [hcross, rotAngularInvariant_def]

/-- Independence of `Quaternion.normSq (rotKSSolQuat ...).1` from `Ω` and `t` at fixed `w`
(remark line 1090). -/
theorem normSq_rotKSSolQuat_fst {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) (Ω w : ℝ)
    (u U : ℍ) (t τ : ℝ) :
    Quaternion.normSq (rotKSSolQuat c Ω w u U t τ).1 =
      Quaternion.normSq (Real.cos (w * τ) • u + (Real.sin (w * τ) / w) • U) := by
  rw [rotKSSolQuat_def, Quaternion.normSq_mkVec, rotKSSolVec_def,
    Quaternion.norm_rotateVec (normSq_rotFrameQuat hc Ω t)]
  have hlin : Real.cos (w * τ) • u + (Real.sin (w * τ) / w) • U =
      Quaternion.mkVec (Real.cos (w * τ) * u.re + Real.sin (w * τ) * (U.re / w))
        (Real.cos (w * τ) • u.vecPart + (Real.sin (w * τ) / w) • U.vecPart) := by
    ext <;> simp [Quaternion.mkVec_def, Quaternion.vecPart_def]; ring
  rw [hlin, Quaternion.normSq_mkVec, rotKSSolScalar_def]

/-- Radial distance `ksRadius α (rotKSSolQuat ...).1` equals that of the unperturbed oscillator
at the same frequency `w` (line 1090). -/
theorem ksRadius_rotKSSolQuat_fst {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) (α Ω w : ℝ)
    (u U : ℍ) (t τ : ℝ) :
    ksRadius α (rotKSSolQuat c Ω w u U t τ).1 =
      ksRadius α (Real.cos (w * τ) • u + (Real.sin (w * τ) / w) • U) := by
  rw [ksRadius_def, ksRadius_def, normSq_rotKSSolQuat_fst hc]

/-- `ksRadius α (rotKSSolQuat c Ω w u U t τ).1` coincides with the `Ω = 0, t = 0` solution. -/
theorem ksRadius_rotKSSolQuat_fst_eq_unperturbed {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1)
    (α Ω w : ℝ) (u U : ℍ) (t τ : ℝ) :
    ksRadius α (rotKSSolQuat c Ω w u U t τ).1 =
      ksRadius α (rotKSSolQuat c 0 w u U 0 τ).1 := by
  rw [ksRadius_rotKSSolQuat_fst hc, ksRadius_rotKSSolQuat_fst hc]

private lemma hasDerivAt_mkVec_comp {a : ℝ → ℝ} {b : ℝ → EuclideanSpace ℝ (Fin 3)}
    {a' : ℝ} {b' : EuclideanSpace ℝ (Fin 3)} {τ : ℝ}
    (ha : HasDerivAt a a' τ) (hb : HasDerivAt b b' τ) :
    HasDerivAt (fun s ↦ Quaternion.mkVec (a s) (b s)) (Quaternion.mkVec a' b') τ :=
  (LinearMap.toContinuousLinearMap
    { toFun := fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ Quaternion.mkVec p.1 p.2
      map_add' := fun p q ↦ (Quaternion.mkVec_add p.1 q.1 p.2 q.2).symm
      map_smul' := fun r p ↦ (Quaternion.mkVec_smul r p.1 p.2).symm }).hasFDerivAt.comp_hasDerivAt
    τ (ha.prodMk hb)

/-- Full ODE verification for `rotKSSolQuat`: if `tFun` solves `(v*)' = 4 r / α` at `τ`, `‖c‖ = 1`,
`w ≠ 0`, and `w² = 8 (V* - Ω H(u, U)) / α²`, then `(rotKSSolQuat ... (tFun s) s, (tFun s, V*))`
is an exact integral curve of `rotKSHamiltonian α μ Ω c`'s Hamiltonian vector field under
`(TauCeti.stdSymplecticForm (V := ℍ)).extended`. -/
theorem hasDerivAt_rotKSSolQuat_extended (α μ Ω : ℝ)
    {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) {w : ℝ} (hw : w ≠ 0) (u U : ℍ)
    {Vstar : ℝ} (hw2 : w ^ 2 = 8 * (Vstar - Ω * rotAngularInvariant c u U) / α ^ 2)
    {tFun : ℝ → ℝ} {τ : ℝ}
    (ht : HasDerivAt tFun (4 * ksRadius α (rotKSSolQuat c Ω w u U (tFun τ) τ).1 / α) τ) :
    HasDerivAt (fun s ↦ (rotKSSolQuat c Ω w u U (tFun s) s, (tFun s, Vstar)))
      ((TauCeti.stdSymplecticForm (V := ℍ)).extended.hamiltonianVectorField
        (rotKSHamiltonian α μ Ω c) (rotKSSolQuat c Ω w u U (tFun τ) τ, (tFun τ, Vstar))) τ := by
  let vτ := (rotKSSolQuat c Ω w u U (tFun τ) τ).1
  let Vτ := (rotKSSolQuat c Ω w u U (tFun τ) τ).2
  have hw2' : rotFreqSq α Ω c Vstar vτ Vτ = w ^ 2 := by
    rw [rotFreqSq_def, rotAngularInvariant_rotKSSolQuat hc Ω hw u U (tFun τ) τ, hw2]
  have hscal := hasDerivAt_rotKSSolScalar hw u.re U.re τ
  have hθ : HasDerivAt (fun s ↦ w * s) w τ := by simpa using (hasDerivAt_id τ).const_mul w
  have hcos := HasDerivAt.cos hθ; have hsin := HasDerivAt.sin hθ
  let x_f := fun s ↦ Real.cos (w * s) • u.vecPart + (Real.sin (w * s) / w) • U.vecPart
  let X_f := fun s ↦ (-w * Real.sin (w * s)) • u.vecPart + Real.cos (w * s) • U.vecPart
  have hx_f : HasDerivAt x_f (X_f τ) τ := by
    refine ((hcos.smul_const u.vecPart).add
      ((hsin.div_const w).smul_const U.vecPart)).congr_deriv ?_
    simp only [X_f]; congr 1
    · congr 1; ring
    · congr 1; field_simp [hw]
  have hX_f : HasDerivAt X_f (-w ^ 2 • x_f τ) τ := by
    refine (((hsin.const_mul (-w)).smul_const u.vecPart).add
      (hcos.smul_const U.vecPart)).congr_deriv ?_
    simp only [x_f, smul_add, smul_smul]; congr 1
    · congr 1; ring
    · congr 1; field_simp [hw]
  have hfull := ((hasDerivAt_mkVec_comp hscal.1
      (hasDerivAt_rotateVec_rotFrameQuat hc Ω hx_f ht)).prodMk
    (hasDerivAt_mkVec_comp hscal.2 (hasDerivAt_rotateVec_rotFrameQuat hc Ω hX_f ht))).prodMk
    (ht.prodMk (hasDerivAt_const τ Vstar))
  refine hfull.congr_deriv ?_
  rw [← Prod.mk.eta (p := rotKSSolQuat c Ω w u U (tFun τ) τ),
    hamiltonianVectorField_rotKSHamiltonian, hw2']
  have hv_eq :
      Quaternion.mkVec (rotKSSolScalar w u.re U.re τ).2
          (Quaternion.rotateVec (rotFrameQuat c Ω (tFun τ)) (X_f τ) -
            (4 * ksRadius α vτ / α) • WithLp.toLp 2 (WithLp.ofLp (Ω • c) ⨯₃
              WithLp.ofLp (Quaternion.rotateVec (rotFrameQuat c Ω (tFun τ)) (x_f τ)))) =
        Vτ - (4 * ksRadius α vτ / α) •
          Quaternion.ofVec (WithLp.toLp 2 (WithLp.ofLp (Ω • c) ⨯₃ WithLp.ofLp vτ.vecPart)) := by
    rw [← Quaternion.mkVec_re_vecPart (Vτ - _), Quaternion.mkVec_inj]
    refine ⟨by rw [Quaternion.re_sub, Quaternion.re_smul, Quaternion.re_ofVec, smul_zero, sub_zero,
        re_rotKSSolQuat_snd], ?_⟩
    simp only [vτ, Vτ, sub_eq_add_neg, Quaternion.vecPart_add, Quaternion.vecPart_neg,
      Quaternion.vecPart_smul, Quaternion.vecPart_ofVec, vecPart_rotKSSolQuat_snd,
      vecPart_rotKSSolQuat_fst, rotKSSolVec_def, x_f, X_f]
  have hV_eq :
      Quaternion.mkVec (-w ^ 2 * (rotKSSolScalar w u.re U.re τ).1)
          (Quaternion.rotateVec (rotFrameQuat c Ω (tFun τ)) (-w ^ 2 • x_f τ) -
            (4 * ksRadius α vτ / α) • WithLp.toLp 2 (WithLp.ofLp (Ω • c) ⨯₃
              WithLp.ofLp (Quaternion.rotateVec (rotFrameQuat c Ω (tFun τ)) (X_f τ)))) =
        -w ^ 2 • vτ - (4 * ksRadius α vτ / α) •
          Quaternion.ofVec (WithLp.toLp 2 (WithLp.ofLp (Ω • c) ⨯₃ WithLp.ofLp Vτ.vecPart)) := by
    have hrot_neg : Quaternion.rotateVec (rotFrameQuat c Ω (tFun τ)) (-(w ^ 2 • x_f τ)) =
        -(w ^ 2 • Quaternion.rotateVec (rotFrameQuat c Ω (tFun τ)) (x_f τ)) := by
      rw [← neg_one_smul ℝ (w ^ 2 • x_f τ), Quaternion.rotateVec_smul, neg_one_smul,
        Quaternion.rotateVec_smul]
    rw [← Quaternion.mkVec_re_vecPart (-w ^ 2 • vτ - _), Quaternion.mkVec_inj]
    refine ⟨by simp only [vτ, Quaternion.re_sub, Quaternion.re_smul, Quaternion.re_ofVec,
        smul_eq_mul, re_rotKSSolQuat_fst]; ring, ?_⟩
    simp only [vτ, Vτ, sub_eq_add_neg, Quaternion.vecPart_add, Quaternion.vecPart_neg,
      Quaternion.vecPart_smul, Quaternion.vecPart_ofVec, vecPart_rotKSSolQuat_fst,
      vecPart_rotKSSolQuat_snd, rotKSSolVec_def, neg_smul, hrot_neg, x_f, X_f]
  rw [hv_eq, hV_eq]

end MatrixAndSolution

/-! ### 5. Special Case `c = e₃` Decoupling -/

section SpecialCaseE3

/-- For `c = e₃ = (0, 0, 1)`, `Quaternion.rotateVec (rotFrameQuat c Ω t)` fixes `u 2`. -/
theorem rotFrameQuat_e3_fix_coord2 (Ω t : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    (Quaternion.rotateVec (rotFrameQuat (WithLp.toLp 2 ![0, 0, 1]) Ω t) u) 2 = u 2 := by
  let e3 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have he3 : ‖e3‖ = 1 := norm_unit_vec_mk (by norm_num)
  rw [rotFrameQuat_def, Quaternion.rotateVec_axisAngleQuat he3]
  have hin : ⟪e3, u⟫ = u 2 := by rw [inner_fin3]; simp [e3]
  have hcross2 : (WithLp.ofLp e3 ⨯₃ WithLp.ofLp u) 2 = 0 := by simp [cross_apply, e3]
  have he32 : e3 2 = 1 := by simp [e3]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hin]
  change Real.cos (2 * -(Ω * t / 2)) * u 2 + Real.sin (2 * -(Ω * t / 2)) *
      ((WithLp.ofLp e3 ⨯₃ WithLp.ofLp u) 2) +
    (1 - Real.cos (2 * -(Ω * t / 2))) * (u 2 * e3 2) = u 2
  rw [hcross2, he32]; ring

/-- For `c = e₃ = (0, 0, 1)`, `(v τ).imK` and `(V τ).imK` of `rotKSSolQuat` are unaffected by
`Ω` and `t`, evolving as `rotKSSolScalar w u.imK U.imK τ`. -/
theorem rotKSSolQuat_e3_imK (Ω w : ℝ) (u U : ℍ) (t τ : ℝ) :
    (rotKSSolQuat (WithLp.toLp 2 ![0, 0, 1]) Ω w u U t τ).1.imK =
        (rotKSSolScalar w u.imK U.imK τ).1 ∧
      (rotKSSolQuat (WithLp.toLp 2 ![0, 0, 1]) Ω w u U t τ).2.imK =
        (rotKSSolScalar w u.imK U.imK τ).2 := by
  rw [rotKSSolQuat_def, Quaternion.imK_mkVec, Quaternion.imK_mkVec, rotKSSolVec_def,
    rotFrameQuat_e3_fix_coord2, rotFrameQuat_e3_fix_coord2, rotKSSolScalar_def]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Quaternion.vecPart_def]
  change (Real.cos (w * τ) * u.imK + Real.sin (w * τ) / w * U.imK =
      Real.cos (w * τ) * u.imK + Real.sin (w * τ) * (U.imK / w)) ∧
    (-w * Real.sin (w * τ) * u.imK + Real.cos (w * τ) * U.imK =
      -w * Real.sin (w * τ) * u.imK + Real.cos (w * τ) * U.imK)
  exact ⟨by ring, rfl⟩

end SpecialCaseE3

/-! ### 6. Concluding Remarks Quaternion Conjugation Identity (Eq. (116)–Eq. (117)) -/

section ConcludingRemarks

/-- Equivalence between Eq. (116) and Eq. (117) (lines 1110–1115): for any unit
quaternion `m` (`Quaternion.normSq m = 1`),
`α • (m * xq * star m) = v * e₁ * star v ↔ α • xq = star m * v * e₁ * star v * m`. -/
theorem unit_conj_eq_iff_ks1 {m : ℍ} (hm : Quaternion.normSq m = 1) (α : ℝ) (xq v : ℍ) :
    α • (m * xq * star m) = v * (⟨0, 1, 0, 0⟩ : ℍ) * star v ↔
      α • xq = star m * v * (⟨0, 1, 0, 0⟩ : ℍ) * star v * m := by
  have hm1 : star m * m = 1 := by rw [Quaternion.star_mul_self, hm, Quaternion.coe_one]
  have hm2 : m * star m = 1 := by rw [Quaternion.self_mul_star, hm, Quaternion.coe_one]
  constructor <;> intro h
  · have hmul := congrArg (fun q : ℍ ↦ star m * q * m) h
    rw [mul_smul_comm, smul_mul_assoc] at hmul
    have hlhs : star m * (m * xq * star m) * m = xq := by
      calc star m * (m * xq * star m) * m = (star m * m) * xq * (star m * m) := by
              simp only [mul_assoc]
        _ = xq := by rw [hm1, one_mul, mul_one]
    rw [hlhs] at hmul; simpa only [mul_assoc] using hmul
  · have hmul := congrArg (fun q : ℍ ↦ m * q * star m) h
    rw [mul_smul_comm, smul_mul_assoc] at hmul
    have hrhs : m * (star m * v * (⟨0, 1, 0, 0⟩ : ℍ) * star v * m) * star m =
        v * (⟨0, 1, 0, 0⟩ : ℍ) * star v := by
      calc m * (star m * v * (⟨0, 1, 0, 0⟩ : ℍ) * star v * m) * star m
          = (m * star m) * v * (⟨0, 1, 0, 0⟩ : ℍ) * star v * (m * star m) := by
              simp only [mul_assoc]
        _ = v * (⟨0, 1, 0, 0⟩ : ℍ) * star v := by rw [hm2, one_mul, mul_one]
    rwa [hrhs] at hmul

end ConcludingRemarks

/-! ### 7. Non-Axis Concrete Benchmark Witness -/

section Witnesses

/-- Concrete non-axis benchmark witness on `c = (3 / 5, 0, 4 / 5)`, `α = 1`, `Ω = 2`, `w = 4`,
checking `rotFrameQuat`, `rotPerturbMod_eq_sub_repaired`, `H` conservation, radius independence,
and exact integral-curve matching for `rotKSHamiltonian`. -/
theorem rotKS_benchmark_witness (μ t : ℝ) :
    let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3 / 5, 0, 4 / 5]
    let α : ℝ := 1; let Ω : ℝ := 2; let u : ℍ := ⟨1, 2, -1, 3⟩; let U : ℍ := ⟨0, 1, 2, 0⟩
    let Vstar : ℝ := 14 / 5; let w : ℝ := 4
    ‖c‖ = 1 ∧ Quaternion.normSq (rotFrameQuat c Ω t) = 1 ∧
      Quaternion.rotMatrix (rotFrameQuat c Ω t) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      rotAngularInvariant c u U = 2 / 5 ∧ rotFreqSq α Ω c Vstar u U = 16 ∧
      rotFreq α Ω c Vstar u U = 4 ∧ rotPerturbMod α Ω c u U = -48 ∧
      rotPerturbMod α Ω c u U ≠ rotPerturbRaw α Ω c u U ∧
      rotPerturbMod α Ω c u U = rotPerturbRaw α Ω c u U -
        (2 * Ω / α) * (ksRadius α u - ⟪ksForward α c u, c⟫) *
          ⟪(quatWedge (star u) (star U)).vecPart, c⟫ ∧
      ∀ (tFun : ℝ → ℝ) (τ : ℝ), tFun 0 = 0 →
        (∀ s, HasDerivAt tFun (4 * ksRadius α (rotKSSolQuat c Ω w u U (tFun s) s).1 / α) s) →
        rotKSSolQuat c Ω w u U (tFun 0) 0 = (u, U) ∧
          rotAngularInvariant c (rotKSSolQuat c Ω w u U (tFun τ) τ).1
            (rotKSSolQuat c Ω w u U (tFun τ) τ).2 = 2 / 5 ∧
          ksRadius α (rotKSSolQuat c Ω w u U (tFun τ) τ).1 =
            ksRadius α (Real.cos (w * τ) • u + (Real.sin (w * τ) / w) • U) ∧
          HasDerivAt (fun s ↦ (rotKSSolQuat c Ω w u U (tFun s) s, (tFun s, Vstar)))
            ((TauCeti.stdSymplecticForm (V := ℍ)).extended.hamiltonianVectorField
              (rotKSHamiltonian α μ Ω c) (rotKSSolQuat c Ω w u U (tFun τ) τ, (tFun τ, Vstar)))
            τ := by
  intro c α Ω u U Vstar w
  have hc : ‖c‖ = 1 := norm_unit_vec_mk (by norm_num)
  have hu : u ≠ 0 := fun h0 ↦ by have hre := congrArg QuaternionAlgebra.re h0; norm_num [u] at hre
  have hH : rotAngularInvariant c u U = 2 / 5 := by
    rw [rotAngularInvariant_def, inner_fin3]
    simp [c, u, U, Quaternion.vecPart_def, cross_apply]; norm_num
  have hw2 : rotFreqSq α Ω c Vstar u U = 16 := by
    rw [rotFreqSq_def, hH]; norm_num [α, Ω, Vstar]
  have hw : rotFreq α Ω c Vstar u U = 4 := by
    rw [rotFreq_def, hH, show 2 * (Vstar - Ω * (2 / 5)) = 2 ^ 2 by norm_num [Vstar, Ω],
      Real.sqrt_sq (by norm_num)]; norm_num [α]
  have hrad : ksRadius α u = 15 := by rw [ksRadius_def, Quaternion.normSq_def']; norm_num [α, u]
  have hmod : rotPerturbMod α Ω c u U = -48 := by
    rw [rotPerturbMod_def, hrad, hH]; norm_num [α, Ω]
  have hrep := rotPerturbMod_eq_sub_repaired (one_ne_zero : α ≠ 0) Ω c hu U
  have hJ : ⟪(quatWedge (star u) (star U)).vecPart, c⟫ = -1 / 5 := by
    rw [quatWedge_star_star, Quaternion.vecPart_ofVec, inner_fin3]
    simp [c, u, U, Quaternion.vecPart_def, cross_apply]; norm_num
  have hxc : ⟪ksForward α c u, c⟫ = 323 / 25 := by
    rw [ksForward_eq_toLp_rotMatrix_mulVec]; simp [α, c, u, inner_fin3, Quaternion.rotMatrix_def]
    norm_num
  have hne_raw : rotPerturbMod α Ω c u U ≠ rotPerturbRaw α Ω c u U := by
    intro heq; rw [heq] at hrep
    have hzero : (2 * Ω / α) * (ksRadius α u - ⟪ksForward α c u, c⟫) *
        ⟪(quatWedge (star u) (star U)).vecPart, c⟫ = 0 := by linarith
    rw [hrad, hxc, hJ] at hzero; norm_num [α, Ω] at hzero
  refine ⟨hc, normSq_rotFrameQuat hc Ω t, rotMatrix_rotFrameQuat_mem_SO3 hc Ω t, hH, hw2, hw,
    hmod, hne_raw, hrep, fun tFun τ ht0 ht ↦ ⟨?_, ?_,
      ksRadius_rotKSSolQuat_fst hc α Ω w u U (tFun τ) τ, ?_⟩⟩
  · rw [ht0, rotKSSolQuat_zero]
  · rw [rotAngularInvariant_rotKSSolQuat hc Ω (by norm_num : w ≠ 0) u U (tFun τ) τ, hH]
  · refine hasDerivAt_rotKSSolQuat_extended α μ Ω hc (by norm_num : w ≠ 0) u U ?_ (ht τ)
    rw [hH]; norm_num [w, Vstar, Ω, α]

end Witnesses

end Papers.arxiv_1701_02147
