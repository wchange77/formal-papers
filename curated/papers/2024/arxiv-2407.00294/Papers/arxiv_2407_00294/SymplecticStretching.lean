module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qing He and Wei Cai,
"Deep Neural Networks with Symplectic Preservation Properties", arXiv:2407.00294 (v1),
https://arxiv.org/abs/2407.00294v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2407_00294.SymplecticPreliminaries
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Geometry.Manifold.DeRham.NormedSpace
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Coordinate Stretching, Poincaré Characterization, and Symplectic Stretching

This module formalizes general coordinate stretching, its differential-form and Poincaré-lemma
symplecticity criteria, and nonlinear symplectic stretching (`arXiv:2407.00294v1`, Sections 2.1.2,
3.1, and 3.2):

1. **General coordinate stretching and Poincaré characterization (`coordStretch`)**:
   - The coordinatewise scaling map $(q, p) \mapsto (k(q, p) \odot q, p / k(q, p))$, the smooth
     $1$-forms $\mathrm{d}(p_i q_i)$ (`dpqForm`), $\mathrm{d}k_i$ (`dkForm`),
     $\mathrm{d}\ln|k_i|$ (`dlogAbsKForm`), and
     $\sum_{i=1}^n \ln|k_i|\,\mathrm{d}(p_i q_i)$ (`stretchLogOneForm`).
   - Exact smooth pullback identity
     $\varphi^* \omega = \omega - \sum_{i=1}^n \frac{\mathrm{d}(p_i q_i)}{k_i} \wedge \mathrm{d}k_i$
     (`mpullback_stdSymplecticForm_coordStretch`), equivalence with the $C^1$ Fréchet
     pointwise bilinear criterion (`isSymplecticAt_coordStretch_iff`), equivalence with
     vanishing of `coordStretchDefectForm` (`isSymplecticMap_coordStretch_iff`),
     and the full Poincaré-lemma characterization
     (`isSymplecticMap_coordStretch_iff_exists_primitive`).
2. **Symplectic stretching (`symplecticStretch`, `signedSymplecticStretch`)**:
   - Specialization $k(q, p) = \mathrm{e}^{\nabla \Phi(q \odot p)}$ (and signed factors
     $k_i(q, p) = \sigma_i \mathrm{e}^{\partial_i \Phi(q \odot p)}$), Hadamard product invariant
     $Q \odot P = q \odot p$, explicit coordinate recovery, unconditional algebraic inverse
     `symplecticStretch (-Φ)`, homeomorphism/diffeomorphism packaging, symplecticity for $C^2$
     potentials, and verification of the Poincaré primitive $\psi(q, p) = \Phi(q \odot p)$ and
     $\varphi^* \omega = \omega$ for $C^\infty$ potentials.

## Main declarations

- `coordStretch`, `dpqForm`, `dkForm`, `dlogAbsKForm`,
  `stretchLogOneForm`, `coordStretchDefectForm`,
  `coordStretchDefectForm_eq_sum_wedge_dlogAbsKForm`,
  `mextDerivₗ_stretchLogOneForm`, `stdSymplecticForm_fderiv_coordStretch`,
  `mpullback_stdSymplecticForm_coordStretch`, `isSymplecticAt_coordStretch_iff`,
  `isSymplecticMap_coordStretch_iff`,
  `isSymplecticMap_coordStretch_iff_exists_smoothForm_primitive`,
  `isSymplecticMap_coordStretch_iff_exists_primitive`.
- `signedSymplecticStretch`, `symplecticStretch`,
  `hadamardProd_symplecticStretch`, `symplecticStretch_recover_coords`,
  `symplecticStretch_neg_symplecticStretch`, `symplecticStretchEquiv`,
  `symplecticStretchHomeomorph`, `symplecticStretchDiffeomorph`,
  `isSymplecticMap_signedSymplecticStretch`, `isSymplecticMap_symplecticStretch`,
  `stretchLogOneForm_symplecticStretch_eq_mextDerivₗ`,
  `mpullback_stdSymplecticForm_symplecticStretch`.

## Source correspondence

- `main.tex` (`arXiv:2407.00294v1`):
  - Section 2.1.2, Eqs. (10) and (15)
    (lines 123–163):
    `coordStretch`, `mpullback_stdSymplecticForm_coordStretch`,
    `isSymplecticMap_coordStretch_iff`,
    `isSymplecticMap_coordStretch_iff_exists_primitive`,
    `signedSymplecticStretch`.
  - Section 3.1, Eq. (23) (lines 259–273): `symplecticStretch`.
  - Section 3.2, Eqs. (24) and (25)
    (lines 321–340): `hadamardProd_symplecticStretch`,
    `symplecticStretch_recover_coords`, `symplecticStretch_neg_symplecticStretch`,
    `symplecticStretchEquiv`.

## Formalization Notes

None.
-/

public section

open scoped ContDiff Gradient InnerProductSpace Manifold

namespace Papers.arxiv_2407_00294

/-! ### General Coordinate Stretching and Differential-Form Characterization -/

section CoordinateStretching

/-- General coordinate stretching transformation
$(q, p) \mapsto (k(q, p) \odot q, p / k(q, p))$ associated to a scaling field
$k : \mathbb{R}^{2n} \to \mathbb{R}^n$. -/
@[expose]
noncomputable def coordStretch {n : ℕ}
    (k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (hadamardProd (k z) z.1, WithLp.toLp 2 (fun i ↦ z.2.ofLp i / (k z).ofLp i))

/-- Definitional equation for `coordStretch`. -/
lemma coordStretch_def {n : ℕ}
    (k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    coordStretch k z =
      (hadamardProd (k z) z.1, WithLp.toLp 2 (fun i ↦ z.2.ofLp i / (k z).ofLp i)) := rfl

/-- Position component of `coordStretch`: $Q = k(q, p) \odot q$. -/
@[simp, grind =]
lemma coordStretch_fst {n : ℕ}
    (k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (coordStretch k z).1 = hadamardProd (k z) z.1 := rfl

/-- Momentum component of `coordStretch`: $P_i = p_i / k_i(q, p)$. -/
@[simp, grind =]
lemma coordStretch_snd {n : ℕ}
    (k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (coordStretch k z).2 = WithLp.toLp 2 (fun i ↦ z.2.ofLp i / (k z).ofLp i) := rfl

/-- Coordinatewise regularity of a map into $\mathbb{R}^n$:
$f$ is $C^r$ at $z$ if and only if every coordinate $z \mapsto f(z)_i$ is $C^r$ at $z$. -/
private lemma contDiffAt_euclideanSpace_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {r : WithTop ℕ∞} {f : E → EuclideanSpace ℝ (Fin n)} {z : E} :
    ContDiffAt ℝ r f z ↔ ∀ i : Fin n, ContDiffAt ℝ r (fun w ↦ (f w).ofLp i) z := by
  constructor
  · intro hf i
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp z hf
  · intro h
    let e := EuclideanSpace.equiv (Fin n) ℝ
    have heq : f = e.symm ∘ (fun w i ↦ (f w).ofLp i) := by
      funext w
      ext i
      rfl
    rw [heq]
    exact e.symm.contDiff.contDiffAt.comp z (contDiffAt_pi.mpr h)

/-- Differentiability of `coordStretch k` at $z$ when $k$ is differentiable at $z$ and
nowhere zero in any coordinate at $z$. -/
theorem differentiableAt_coordStretch {n : ℕ}
    {k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hk : DifferentiableAt ℝ k z) (hnz : ∀ i : Fin n, (k z).ofLp i ≠ 0) :
    DifferentiableAt ℝ (coordStretch k) z := by
  have h1 : DifferentiableAt ℝ (fun w ↦ hadamardProd (k w) w.1) z :=
    ((hadamardProdCLM n).hasFDerivAt_of_bilinear hk.hasFDerivAt
      differentiableAt_fst.hasFDerivAt).differentiableAt
  have hpi : DifferentiableAt ℝ (fun w (i : Fin n) ↦ w.2.ofLp i / (k w).ofLp i) z := by
    refine differentiableAt_pi.mpr fun i ↦ ?_
    have h2i : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        w.2.ofLp i) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp z differentiableAt_snd
    have hki : DifferentiableAt ℝ (fun w ↦ (k w).ofLp i) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp z hk
    have hinv : DifferentiableAt ℝ (fun w ↦ ((k w).ofLp i)⁻¹) z :=
      (differentiableAt_inv (hnz i)).comp z hki
    have hmul : DifferentiableAt ℝ (fun w ↦ w.2.ofLp i * ((k w).ofLp i)⁻¹) z := h2i.mul hinv
    simpa only [div_eq_mul_inv] using hmul
  have h2 : DifferentiableAt ℝ (fun w ↦ WithLp.toLp 2 (fun i ↦ w.2.ofLp i / (k w).ofLp i)) z :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.differentiableAt.comp z hpi
  exact h1.prodMk h2

/-- Smoothness ($C^r$) of `coordStretch k` when $k$ is $C^r$ and nowhere vanishing in any
coordinate. -/
theorem contDiff_coordStretch {n : ℕ} {r : WithTop ℕ∞}
    {k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hk : ContDiff ℝ r k) (hnz : ∀ z i, (k z).ofLp i ≠ 0) :
    ContDiff ℝ r (coordStretch k) := by
  have h1 : ContDiff ℝ r (fun w ↦ hadamardProd (k w) w.1) :=
    contDiff_hadamardProd hk contDiff_fst
  have h2 : ContDiff ℝ r (fun w ↦ WithLp.toLp 2 (fun i ↦ w.2.ofLp i / (k w).ofLp i)) := by
    refine contDiff_iff_contDiffAt.mpr fun z ↦ contDiffAt_euclideanSpace_iff.mpr fun i ↦ ?_
    have h2i : ContDiffAt ℝ r (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        w.2.ofLp i) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp z contDiffAt_snd
    have hki : ContDiffAt ℝ r (fun w ↦ (k w).ofLp i) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp z hk.contDiffAt
    exact h2i.div hki (hnz z i)
  exact h1.prodMk h2

/-- Smooth coordinate product function $(q, p) \mapsto p_i q_i$ as a bundled smooth map. -/
@[expose]
noncomputable def pqMap {n : ℕ} (i : Fin n) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n); 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ z.2.ofLp i * z.1.ofLp i, by
    refine ContDiff.contMDiff ?_
    have h1 : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        w.1.ofLp i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        w.2.ofLp i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
    exact h2.mul h1⟩

/-- Smooth $i$-th coordinate of the scaling map $k$ as a bundled smooth map. -/
@[expose]
noncomputable def kCoordMap {n : ℕ}
    {k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hk : ContDiff ℝ ∞ k) (i : Fin n) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n); 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun z ↦ (k z).ofLp i, ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hk).contMDiff⟩

/-- Smooth map $\ln |k_i|$ as a bundled smooth map. -/
@[expose]
noncomputable def logAbsKMap {n : ℕ}
    {k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hk : ContDiff ℝ ∞ k) (hnz : ∀ z i, (k z).ofLp i ≠ 0) (i : Fin n) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n); ℝ⟯ :=
  ⟨fun z ↦ Real.log |(k z).ofLp i|, by
    refine ContDiff.contMDiff (contDiff_iff_contDiffAt.mpr fun z ↦ ?_)
    have hki : ContDiffAt ℝ ∞ (fun w ↦ (k w).ofLp i) z :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hk).contDiffAt
    simpa [Real.log_abs] using hki.log (hnz z i)⟩

/-- Smooth reciprocal $k_i^{-1}$ as a bundled smooth map. -/
@[expose]
noncomputable def invKMap {n : ℕ}
    {k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hk : ContDiff ℝ ∞ k) (hnz : ∀ z i, (k z).ofLp i ≠ 0) (i : Fin n) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n); ℝ⟯ :=
  ⟨fun z ↦ ((k z).ofLp i)⁻¹, by
    refine ContDiff.contMDiff (contDiff_iff_contDiffAt.mpr fun z ↦ ?_)
    have hki : ContDiffAt ℝ ∞ (fun w ↦ (k w).ofLp i) z :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hk).contDiffAt
    exact hki.inv (hnz z i)⟩

/-- Smooth coordinate product $1$-form $\mathrm{d}(p_i q_i)$ on phase space. -/
@[expose]
noncomputable def dpqForm {n : ℕ} (i : Fin n) :
    TauCeti.SmoothForm
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ℝ 1 :=
  TauCeti.mextDerivₗ
    𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) 0
    (TauCeti.SmoothForm.ofFunction (pqMap i))

/-- Definitional equation for `dpqForm`. -/
lemma dpqForm_def {n : ℕ} (i : Fin n) :
    dpqForm i =
      TauCeti.mextDerivₗ
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) 0
        (TauCeti.SmoothForm.ofFunction (pqMap i)) := rfl

/-- Evaluation of $\mathrm{d}(p_i q_i)$ on a tangent vector $v$ at $(q, p)$:
$\mathrm{d}(p_i q_i)(v) = q_i v_{p_i} + p_i v_{q_i}$. -/
@[simp, grind =]
lemma dpqForm_apply {n : ℕ} (i : Fin n)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (v : Fin 1 → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) z) :
    (dpqForm i).1 z v =
      z.1.ofLp i * (NormedSpace.fromTangentSpace z (v 0)).2.ofLp i +
        z.2.ofLp i * (NormedSpace.fromTangentSpace z (v 0)).1.ofLp i := by
  have hv : v = ![v 0] := funext fun j ↦ by rw [Subsingleton.elim j 0]; rfl
  rw [dpqForm_def, hv, TauCeti.mextDerivₗ_zero_apply]
  have h1 : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ w.1.ofLp i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.fst ℝ _ _)) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z hasFDerivAt_fst
  have h2 : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ w.2.ofLp i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.snd ℝ _ _)) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z hasFDerivAt_snd
  have hmul : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ w.2.ofLp i * w.1.ofLp i)
      (z.2.ofLp i • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.fst ℝ _ _)) +
        z.1.ofLp i • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.snd ℝ _ _))) z :=
    h2.mul h1
  rw [TauCeti.SmoothForm.ofFunction_apply_zero (pqMap i)]
  change mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ w.2.ofLp i * w.1.ofLp i) z
    (v 0) = _
  rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_eq_fderiv, hmul.fderiv]
  change (z.2.ofLp i • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))) +
      z.1.ofLp i • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))))
    (NormedSpace.fromTangentSpace z (v 0)) = _
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj,
    smul_eq_mul]
  rw [add_comm]
  rfl

/-- Exterior derivative relation $\mathrm{d}(p_i q_i) = q_i\,\mathrm{d}p_i + p_i\,\mathrm{d}q_i$. -/
lemma dpqForm_apply_eq_add {n : ℕ} (i : Fin n)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (v : Fin 1 → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) z) :
    (dpqForm i).1 z v = z.1.ofLp i * (dpForm i).1 z v + z.2.ofLp i * (dqForm i).1 z v := by
  simp

/-- Smooth $1$-form $\mathrm{d}k_i$ associated to the $i$-th coordinate of a smooth scaling map
$k : \mathbb{R}^{2n} \to \mathbb{R}^n$. -/
@[expose]
noncomputable def dkForm {n : ℕ}
    {k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hk : ContDiff ℝ ∞ k) (i : Fin n) :
    TauCeti.SmoothForm
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ℝ 1 :=
  TauCeti.mextDerivₗ
    𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) 0
    (TauCeti.SmoothForm.ofFunction (kCoordMap hk i))

/-- Definitional equation for `dkForm`. -/
lemma dkForm_def {n : ℕ}
    {k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hk : ContDiff ℝ ∞ k) (i : Fin n) :
    dkForm hk i =
      TauCeti.mextDerivₗ
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) 0
        (TauCeti.SmoothForm.ofFunction (kCoordMap hk i)) := rfl

/-- Evaluation of $\mathrm{d}k_i$ on a tangent vector $v$ at $z$. -/
@[simp, grind =]
lemma dkForm_apply {n : ℕ}
    {k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hk : ContDiff ℝ ∞ k) (i : Fin n)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (v : Fin 1 → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) z) :
    (dkForm hk i).1 z v =
      fderiv ℝ (fun w ↦ (k w).ofLp i) z (NormedSpace.fromTangentSpace z (v 0)) := by
  have hv : v = ![v 0] := funext fun j ↦ by rw [Subsingleton.elim j 0]; rfl
  rw [dkForm_def, hv, TauCeti.mextDerivₗ_zero_apply,
    TauCeti.SmoothForm.ofFunction_apply_zero (kCoordMap hk i),
    mvfderiv_apply_eq_mfderiv_apply, mfderiv_eq_fderiv]
  exact congrArg (fderiv ℝ (fun w ↦ (k w).ofLp i) z)
    (NormedSpace.fromTangentSpace_apply z (v 0)).symm

/-- Smooth $1$-form $\mathrm{d}\ln |k_i| = \frac{1}{k_i}\,\mathrm{d}k_i$ for a smooth nowhere-zero
scaling map $k$. -/
@[expose]
noncomputable def dlogAbsKForm {n : ℕ}
    {k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hk : ContDiff ℝ ∞ k) (hnz : ∀ z i, (k z).ofLp i ≠ 0) (i : Fin n) :
    TauCeti.SmoothForm
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ℝ 1 :=
  TauCeti.mextDerivₗ
    𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) 0
    (TauCeti.SmoothForm.ofFunction (logAbsKMap hk hnz i))

/-- Definitional equation for `dlogAbsKForm`. -/
lemma dlogAbsKForm_def {n : ℕ}
    {k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hk : ContDiff ℝ ∞ k) (hnz : ∀ z i, (k z).ofLp i ≠ 0) (i : Fin n) :
    dlogAbsKForm hk hnz i =
      TauCeti.mextDerivₗ
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) 0
        (TauCeti.SmoothForm.ofFunction (logAbsKMap hk hnz i)) := rfl

/-- Evaluation of $\mathrm{d}\ln |k_i|$ on a tangent vector $v$ at $z$:
$\mathrm{d}\ln |k_i|(v) = k_i(z)^{-1} \mathrm{d}k_i(v)$. -/
@[simp, grind =]
lemma dlogAbsKForm_apply {n : ℕ}
    {k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hk : ContDiff ℝ ∞ k) (hnz : ∀ z i, (k z).ofLp i ≠ 0) (i : Fin n)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (v : Fin 1 → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) z) :
    (dlogAbsKForm hk hnz i).1 z v = ((k z).ofLp i)⁻¹ * (dkForm hk i).1 z v := by
  have hv : v = ![v 0] := funext fun j ↦ by rw [Subsingleton.elim j 0]; rfl
  rw [dlogAbsKForm_def, hv, TauCeti.mextDerivₗ_zero_apply,
    TauCeti.SmoothForm.ofFunction_apply_zero (logAbsKMap hk hnz i),
    mvfderiv_apply_eq_mfderiv_apply, mfderiv_eq_fderiv]
  have hki : DifferentiableAt ℝ (fun w ↦ (k w).ofLp i) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hk).differentiable (by simp) z
  have hlog := (Real.hasDerivAt_log (hnz z i)).comp_hasFDerivAt z hki.hasFDerivAt
  have hfn : ⇑(logAbsKMap hk hnz i) = Real.log ∘ (fun w ↦ (k w).ofLp i) := by
    funext w
    exact Real.log_abs _
  rw [hfn, hlog.fderiv]
  change (((k z).ofLp i)⁻¹ • fderiv ℝ (fun w ↦ (k w).ofLp i) z)
    (NormedSpace.fromTangentSpace z (v 0)) = _
  simp only [smul_apply, smul_eq_mul, dkForm_apply]
  rfl

/-- Smooth logarithmic $1$-form $\sum_{i=1}^n \ln |k_i|\,\mathrm{d}(p_i q_i)$ associated to a
smooth nowhere-zero scaling map $k$. -/
@[expose]
noncomputable def stretchLogOneForm {n : ℕ}
    {k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hk : ContDiff ℝ ∞ k) (hnz : ∀ z i, (k z).ofLp i ≠ 0) :
    TauCeti.SmoothForm
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ℝ 1 :=
  ∑ i : Fin n, TauCeti.SmoothForm.funSMulₗ (logAbsKMap hk hnz i) (dpqForm i)

/-- Definitional equation for `stretchLogOneForm`. -/
lemma stretchLogOneForm_def {n : ℕ}
    {k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hk : ContDiff ℝ ∞ k) (hnz : ∀ z i, (k z).ofLp i ≠ 0) :
    stretchLogOneForm hk hnz =
      ∑ i : Fin n, TauCeti.SmoothForm.funSMulₗ (logAbsKMap hk hnz i) (dpqForm i) := rfl

/-- Evaluation of `stretchLogOneForm` on a tangent vector $v$ at $z$. -/
@[simp, grind =]
lemma stretchLogOneForm_apply {n : ℕ}
    {k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hk : ContDiff ℝ ∞ k) (hnz : ∀ z i, (k z).ofLp i ≠ 0)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (v : Fin 1 → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) z) :
    (stretchLogOneForm hk hnz).1 z v =
      ∑ i : Fin n, Real.log |(k z).ofLp i| * (dpqForm i).1 z v := by
  rw [stretchLogOneForm_def]
  have hsum : ∀ (s : Finset (Fin n))
      (f : Fin n → TauCeti.SmoothForm
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ℝ 1),
      (∑ i ∈ s, f i).1 z v = ∑ i ∈ s, (f i).1 z v := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons, TauCeti.SmoothForm.add_toRoughForm, Pi.add_apply,
        ContinuousAlternatingMap.add_apply, ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.SmoothForm.coe_funSMulₗ]
  simp [logAbsKMap, smul_eq_mul]

/-- Smooth symplectic defect $2$-form $\sum_{i=1}^n \frac{\mathrm{d}(p_i q_i)}{k_i} \wedge
\mathrm{d}k_i$ for a smooth nowhere-zero coordinate stretching map $k$. -/
@[expose]
noncomputable def coordStretchDefectForm {n : ℕ}
    {k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hk : ContDiff ℝ ∞ k) (hnz : ∀ z i, (k z).ofLp i ≠ 0) :
    TauCeti.SmoothForm
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ℝ 2 :=
  ∑ i : Fin n,
    TauCeti.SmoothForm.wedge (TauCeti.SmoothForm.funSMulₗ (invKMap hk hnz i) (dpqForm i))
      (dkForm hk i)

/-- Definitional equation for `coordStretchDefectForm`. -/
lemma coordStretchDefectForm_def {n : ℕ}
    {k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hk : ContDiff ℝ ∞ k) (hnz : ∀ z i, (k z).ofLp i ≠ 0) :
    coordStretchDefectForm hk hnz =
      ∑ i : Fin n,
        TauCeti.SmoothForm.wedge (TauCeti.SmoothForm.funSMulₗ (invKMap hk hnz i) (dpqForm i))
          (dkForm hk i) := rfl

private lemma eval₂_sum {n : ℕ} (s : Finset (Fin n))
    (f : Fin n → TauCeti.SmoothForm
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ℝ 2)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) z) :
    TauCeti.SmoothBundleForm.eval₂ (∑ i ∈ s, f i) z v w =
      ∑ i ∈ s, TauCeti.SmoothBundleForm.eval₂ (f i) z v w := by
  induction s using Finset.cons_induction with
  | empty => simp [TauCeti.SmoothBundleForm.eval₂_apply]
  | cons a s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, TauCeti.SmoothBundleForm.eval₂_add, ih]

/-- Ordered-pair evaluation of `coordStretchDefectForm`. -/
lemma coordStretchDefectForm_eval₂ {n : ℕ}
    {k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hk : ContDiff ℝ ∞ k) (hnz : ∀ z i, (k z).ofLp i ≠ 0)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) z) :
    TauCeti.SmoothBundleForm.eval₂ (coordStretchDefectForm hk hnz) z v w =
      ∑ i : Fin n, ((k z).ofLp i)⁻¹ *
        ((dpqForm i).1 z ![v] * (dkForm hk i).1 z ![w] -
          (dpqForm i).1 z ![w] * (dkForm hk i).1 z ![v]) := by
  rw [coordStretchDefectForm_def, eval₂_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.SmoothForm.eval₂_wedge_one_one, TauCeti.SmoothForm.coe_funSMulₗ]
  simp only [invKMap, ContMDiffMap.coeFn_mk, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ring

/-- Equivalence of the two forms of the stretching defect $2$-form:
$\sum_{i=1}^n \frac{\mathrm{d}(p_i q_i)}{k_i} \wedge \mathrm{d}k_i =
\sum_{i=1}^n \mathrm{d}(p_i q_i) \wedge \mathrm{d}\ln |k_i|$. -/
theorem coordStretchDefectForm_eq_sum_wedge_dlogAbsKForm {n : ℕ}
    {k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hk : ContDiff ℝ ∞ k) (hnz : ∀ z i, (k z).ofLp i ≠ 0) :
    coordStretchDefectForm hk hnz =
      ∑ i : Fin n, TauCeti.SmoothForm.wedge (dpqForm i) (dlogAbsKForm hk hnz i) := by
  rw [TauCeti.SmoothBundleForm.ext_eval₂_iff]
  intro z v w
  rw [coordStretchDefectForm_eval₂, eval₂_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.SmoothForm.eval₂_wedge_one_one, dlogAbsKForm_apply, dlogAbsKForm_apply]
  ring

/-- Exterior derivative relation between `stretchLogOneForm` and `coordStretchDefectForm`:
$\mathrm{d}\left(\sum_{i=1}^n \ln |k_i|\,\mathrm{d}(p_i q_i)\right) =
-\sum_{i=1}^n \frac{\mathrm{d}(p_i q_i)}{k_i} \wedge \mathrm{d}k_i$. -/
theorem mextDerivₗ_stretchLogOneForm {n : ℕ}
    {k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hk : ContDiff ℝ ∞ k) (hnz : ∀ z i, (k z).ofLp i ≠ 0) :
    TauCeti.mextDerivₗ
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) 1
        (stretchLogOneForm hk hnz) =
      -coordStretchDefectForm hk hnz := by
  rw [TauCeti.SmoothBundleForm.ext_eval₂_iff]
  intro z v w
  rw [TauCeti.SmoothBundleForm.eval₂_neg, coordStretchDefectForm_eval₂,
    TauCeti.SmoothBundleForm.eval₂_apply, stretchLogOneForm_def, map_sum]
  have hsum_eval : ∀ (s : Finset (Fin n))
      (f : Fin n → TauCeti.SmoothForm
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ℝ 2),
      (∑ i ∈ s, f i).1 z ![v, w] = ∑ i ∈ s, (f i).1 z ![v, w] := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons, TauCeti.SmoothForm.add_toRoughForm, Pi.add_apply,
        ContinuousAlternatingMap.add_apply, ih]
  rw [hsum_eval, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.mextDerivₗ_apply, TauCeti.SmoothForm.coe_funSMulₗ]
  have hlog_mdiff : MDifferentiableAt
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ)
      (logAbsKMap hk hnz i) z :=
    (logAbsKMap hk hnz i).contMDiff.mdifferentiable (by simp) z
  have hdpq_mdiff : MDifferentiableAt
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)).prod
        𝓘(ℝ, (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ Bundle.TotalSpace.mk'
        ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) [⋀^Fin 1]→L[ℝ] ℝ)
        y ((dpqForm i).1 y)) z :=
    (dpqForm i).mdifferentiableAt z
  rw [TauCeti.mextDeriv_fun_smul_apply hlog_mdiff hdpq_mdiff]
  have hddpq : TauCeti.mextDeriv (dpqForm i).1 = 0 := by
    rw [dpqForm_def]
    simpa only [TauCeti.mextDerivₗ_apply] using
      TauCeti.SmoothForm.mextDeriv_mextDeriv (TauCeti.SmoothForm.ofFunction (pqMap i))
  rw [hddpq, Pi.zero_apply]
  change mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (logAbsKMap hk hnz i) z v * (dpqForm i).1 z ![w] -
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (logAbsKMap hk hnz i) z w * (dpqForm i).1 z ![v] +
    (logAbsKMap hk hnz i) z * (0 : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      [⋀^Fin 2]→L[ℝ] ℝ) ![v, w] = _
  have h0 : (0 : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      [⋀^Fin 2]→L[ℝ] ℝ) ![v, w] = 0 := rfl
  rw [h0, mul_zero, add_zero]
  have hmvf (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) z) :
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
        (logAbsKMap hk hnz i) z u = ((k z).ofLp i)⁻¹ * (dkForm hk i).1 z ![u] := by
    have h2 := dlogAbsKForm_apply hk hnz i z ![u]
    rw [dlogAbsKForm_def, TauCeti.mextDerivₗ_zero_apply,
      TauCeti.SmoothForm.ofFunction_apply_zero (logAbsKMap hk hnz i)] at h2
    exact h2
  rw [hmvf v, hmvf w]
  ring

/-- Exact pointwise bilinear pullback formula for `coordStretch k` when $k$ is differentiable
at $z$ with nonzero coordinates:
$\omega_0(D\varphi(z) u, D\varphi(z) v) = \omega_0(u, v) -
\sum_{i=1}^n \frac{1}{k_i(z)} \bigl(\mathrm{d}(p_i q_i)(u)\,\mathrm{d}k_i(v) -
\mathrm{d}(p_i q_i)(v)\,\mathrm{d}k_i(u)\bigr)$. -/
theorem stdSymplecticForm_fderiv_coordStretch {n : ℕ}
    {k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hk : DifferentiableAt ℝ k z) (hnz : ∀ i : Fin n, (k z).ofLp i ≠ 0)
    (u v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    TauCeti.stdSymplecticForm (fderiv ℝ (coordStretch k) z u)
        (fderiv ℝ (coordStretch k) z v) =
      TauCeti.stdSymplecticForm u v -
        ∑ i : Fin n, ((k z).ofLp i)⁻¹ *
          ((z.1.ofLp i * u.2.ofLp i + z.2.ofLp i * u.1.ofLp i) *
              (fderiv ℝ k z v).ofLp i -
            (z.1.ofLp i * v.2.ofLp i + z.2.ofLp i * v.1.ofLp i) *
              (fderiv ℝ k z u).ofLp i) := by
  have hQ_coord (i : Fin n) :
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          (coordStretch k w).1.ofLp i)
        ((k z).ofLp i • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
            (ContinuousLinearMap.fst ℝ _ _)) +
          z.1.ofLp i • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ k z))) z := by
    have hki : HasFDerivAt (fun w ↦ (k w).ofLp i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ k z)) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z hk.hasFDerivAt
    have hqi : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        w.1.ofLp i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.fst ℝ _ _)) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z hasFDerivAt_fst
    exact (hki.mul hqi).congr_fderiv (ContinuousLinearMap.ext fun w ↦ by
      simp [add_comm, mul_comm])
  have hP_coord (i : Fin n) :
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          (coordStretch k w).2.ofLp i)
        (((k z).ofLp i)⁻¹ • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
            (ContinuousLinearMap.snd ℝ _ _)) -
          (z.2.ofLp i / ((k z).ofLp i) ^ 2) •
            ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ k z))) z := by
    have hki : HasFDerivAt (fun w ↦ (k w).ofLp i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ k z)) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z hk.hasFDerivAt
    have hpi : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        w.2.ofLp i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.snd ℝ _ _)) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z hasFDerivAt_snd
    have hinv : HasFDerivAt (fun w ↦ ((k w).ofLp i)⁻¹)
        ((-((k z).ofLp i ^ 2)⁻¹) • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ k z))) z := by
      have h1 := (hasFDerivAt_inv (hnz i)).comp z hki
      refine h1.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
    have hmul : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        w.2.ofLp i * ((k w).ofLp i)⁻¹)
        (z.2.ofLp i • ((-((k z).ofLp i ^ 2)⁻¹) •
            ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ k z))) +
          ((k z).ofLp i)⁻¹ • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
            (ContinuousLinearMap.snd ℝ _ _))) z :=
      hpi.mul hinv
    have hfun : (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        w.2.ofLp i * ((k w).ofLp i)⁻¹) =
        fun w ↦ (coordStretch k w).2.ofLp i := by
      funext w
      simp [coordStretch_snd, div_eq_mul_inv]
    rw [hfun] at hmul
    refine hmul.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    have hki0 : (k z).ofLp i ≠ 0 := hnz i
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      EuclideanSpace.coe_proj, smul_eq_mul]
    have hsnd : (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n))) w = w.2 := rfl
    rw [hsnd]
    field_simp
    ring
  have hdiff := differentiableAt_coordStretch hk hnz
  have hfst_i (i : Fin n) (w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
      (fderiv ℝ (coordStretch k) z w).1.ofLp i =
        (k z).ofLp i * w.1.ofLp i + z.1.ofLp i * (fderiv ℝ k z w).ofLp i := by
    have h1 := hasFDerivAt_fst.comp z hdiff.hasFDerivAt
    have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          (coordStretch k y).1.ofLp i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp (fderiv ℝ (coordStretch k) z))) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z h1
    have heq := hcomp.unique (hQ_coord i)
    simpa using congrArg (fun L : _ →L[ℝ] ℝ ↦ L w) heq
  have hsnd_i (i : Fin n) (w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
      (fderiv ℝ (coordStretch k) z w).2.ofLp i =
        ((k z).ofLp i)⁻¹ * w.2.ofLp i -
          (z.2.ofLp i / ((k z).ofLp i) ^ 2) * (fderiv ℝ k z w).ofLp i := by
    have h2 := hasFDerivAt_snd.comp z hdiff.hasFDerivAt
    have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          (coordStretch k y).2.ofLp i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ (coordStretch k) z))) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z h2
    have heq := hcomp.unique (hP_coord i)
    simpa using congrArg (fun L : _ →L[ℝ] ℝ ↦ L w) heq
  rw [TauCeti.stdSymplecticForm_apply, TauCeti.stdSymplecticForm_apply,
    PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hki0 : (k z).ofLp i ≠ 0 := hnz i
  simp only [Real.inner_apply, hfst_i, hsnd_i]
  field_simp
  ring

/-- **Exact smooth pullback formula for coordinate stretching.**
For any smooth nowhere-zero scaling map $k : \mathbb{R}^{2n} \to \mathbb{R}^n$, the pullback of
the standard symplectic $2$-form $\omega$ along $\varphi(q, p) = (k \odot q, p / k)$ equals
$\omega - \sum_{i=1}^n \frac{\mathrm{d}(p_i q_i)}{k_i} \wedge \mathrm{d}k_i$. -/
theorem mpullback_stdSymplecticForm_coordStretch {n : ℕ}
    {k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hk : ContDiff ℝ ∞ k) (hnz : ∀ z i, (k z).ofLp i ≠ 0) :
    TauCeti.SmoothForm.mpullback (coordStretch k) (contDiff_coordStretch hk hnz).contMDiff
        (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth =
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth -
        coordStretchDefectForm hk hnz := by
  rw [TauCeti.SmoothBundleForm.ext_eval₂_iff]
  intro z v w
  rw [TauCeti.SmoothForm.eval₂_mpullback, TauCeti.SymplecticForm.eval₂_constSmooth_mfderiv_eq,
    TauCeti.SmoothBundleForm.eval₂_apply, Submodule.coe_sub, Pi.sub_apply,
    ContinuousAlternatingMap.sub_apply, ← TauCeti.SmoothBundleForm.eval₂_apply,
    ← TauCeti.SmoothBundleForm.eval₂_apply,
    TauCeti.SymplecticForm.fromTangentSpace_constSmooth_apply, coordStretchDefectForm_eval₂]
  have hdiff_k : DifferentiableAt ℝ k z := (hk.differentiable (by simp)) z
  have hm_eq (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) z) :
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (coordStretch k) z u =
        fderiv ℝ (coordStretch k) z (NormedSpace.fromTangentSpace z u) := by
    rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_eq_fderiv]
    rfl
  rw [hm_eq v, hm_eq w, stdSymplecticForm_fderiv_coordStretch hdiff_k (hnz z)]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hki (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) z) :
      (dkForm hk i).1 z ![u] =
        (fderiv ℝ k z (NormedSpace.fromTangentSpace z u)).ofLp i := by
    rw [dkForm_apply]
    have hcomp : HasFDerivAt (fun y ↦ (k y).ofLp i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ k z)) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z hdiff_k.hasFDerivAt
    rw [hcomp.fderiv]
    simp
  rw [dpqForm_apply, dpqForm_apply, hki v, hki w]
  rfl

/-- Pointwise $C^1$ Fréchet criterion for symplecticity of `coordStretch k` at $z$. -/
theorem isSymplecticAt_coordStretch_iff {n : ℕ}
    {k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hk : DifferentiableAt ℝ k z) (hnz : ∀ i : Fin n, (k z).ofLp i ≠ 0) :
    IsSymplecticAt (coordStretch k) z ↔
      ∀ u v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        ∑ i : Fin n, ((k z).ofLp i)⁻¹ *
          ((z.1.ofLp i * u.2.ofLp i + z.2.ofLp i * u.1.ofLp i) *
              (fderiv ℝ k z v).ofLp i -
            (z.1.ofLp i * v.2.ofLp i + z.2.ofLp i * v.1.ofLp i) *
              (fderiv ℝ k z u).ofLp i) = 0 := by
  rw [isSymplecticAt_iff, and_iff_right (differentiableAt_coordStretch hk hnz)]
  constructor
  · intro h u v
    have huv := h u v
    rw [stdSymplecticForm_fderiv_coordStretch hk hnz] at huv
    linarith
  · intro h u v
    rw [stdSymplecticForm_fderiv_coordStretch hk hnz, h u v, sub_zero]

/-- Smooth differential-form characterization of symplecticity for coordinate stretching:
for smooth nowhere-zero $k$, `coordStretch k` is symplectic if and only if
`coordStretchDefectForm hk hnz = 0`. -/
theorem isSymplecticMap_coordStretch_iff {n : ℕ}
    {k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hk : ContDiff ℝ ∞ k) (hnz : ∀ z i, (k z).ofLp i ≠ 0) :
    IsSymplecticMap (coordStretch k) ↔ coordStretchDefectForm hk hnz = 0 := by
  rw [← mpullback_stdSymplecticForm_eq_iff_isSymplecticMap (contDiff_coordStretch hk hnz).contMDiff,
    mpullback_stdSymplecticForm_coordStretch hk hnz, sub_eq_self]

/-- **Poincaré Lemma Characterization of Symplectic Coordinate Stretching.**
For any smooth nowhere-zero scaling map $k : \mathbb{R}^{2n} \to \mathbb{R}^n$, the coordinate
stretching $(q, p) \mapsto (k(q, p) \odot q, p / k(q, p))$ is symplectic if and only if there
exists a smooth $0$-form $\varphi$ on phase space such that
$\sum_{i=1}^n \ln |k_i|\,\mathrm{d}(p_i q_i) = \mathrm{d}\varphi$. -/
theorem isSymplecticMap_coordStretch_iff_exists_smoothForm_primitive {n : ℕ}
    {k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hk : ContDiff ℝ ∞ k) (hnz : ∀ z i, (k z).ofLp i ≠ 0) :
    IsSymplecticMap (coordStretch k) ↔
      ∃ φ : TauCeti.SmoothForm
          𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ℝ 0,
        stretchLogOneForm hk hnz =
          TauCeti.mextDerivₗ
            𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) 0 φ := by
  rw [isSymplecticMap_coordStretch_iff hk hnz,
    ← neg_eq_zero, ← mextDerivₗ_stretchLogOneForm hk hnz,
    ← TauCeti.mem_closedForms_iff_mextDerivₗ_eq_zero,
    ← TauCeti.exactForms_succ_eq_closedForms_normedSpace
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) 0,
    TauCeti.exactForms_succ, LinearMap.mem_range]
  simp_rw [eq_comm]

/-- **Poincaré Lemma Characterization of Symplectic Coordinate Stretching (Smooth Function Form).**
For any smooth nowhere-zero scaling map $k : \mathbb{R}^{2n} \to \mathbb{R}^n$, the coordinate
stretching $(q, p) \mapsto (k(q, p) \odot q, p / k(q, p))$ is symplectic if and only if there
exists a smooth scalar function $\varphi : \mathbb{R}^{2n} \to \mathbb{R}$ such that
$\sum_{i=1}^n \ln |k_i|\,\mathrm{d}(p_i q_i) = \mathrm{d}\varphi$. -/
theorem isSymplecticMap_coordStretch_iff_exists_primitive {n : ℕ}
    {k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hk : ContDiff ℝ ∞ k) (hnz : ∀ z i, (k z).ofLp i ≠ 0) :
    IsSymplecticMap (coordStretch k) ↔
      ∃ φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ,
        ∃ hφ : ContDiff ℝ ∞ φ,
          stretchLogOneForm hk hnz =
            TauCeti.mextDerivₗ
              𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) 0
              (TauCeti.SmoothForm.ofFunction ⟨φ, hφ.contMDiff⟩) := by
  rw [isSymplecticMap_coordStretch_iff_exists_smoothForm_primitive hk hnz]
  constructor
  · rintro ⟨φ0, hφ0⟩
    have hs := φ0.isSmoothForm
    rw [TauCeti.RoughForm.eq_ofFunction (φ0.1),
      TauCeti.isSmoothForm_ofFunction_iff] at hs
    have hcont : ContDiff ℝ ∞ (fun z ↦ φ0.1 z 0) := contMDiff_iff_contDiff.mp hs
    refine ⟨fun z ↦ φ0.1 z 0, hcont, ?_⟩
    rw [hφ0]
    congr 1
    apply Subtype.ext
    have hcoe : ((TauCeti.SmoothForm.ofFunction (⟨fun z ↦ φ0.1 z 0, hcont.contMDiff⟩ :
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
          EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n); ℝ⟯) :
        TauCeti.RoughForm
          𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ℝ 0)) =
        TauCeti.RoughForm.ofFunction
          𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
          (fun z ↦ φ0.1 z 0) :=
      TauCeti.SmoothForm.coe_ofFunction _
    rw [hcoe, ← TauCeti.RoughForm.eq_ofFunction φ0.1]
  · rintro ⟨φ, hφ, heq⟩
    exact ⟨TauCeti.SmoothForm.ofFunction ⟨φ, hφ.contMDiff⟩, heq⟩

end CoordinateStretching

/-! ### Symplectic Stretching Transformations -/

section SymplecticStretching

/-- Signed symplectic stretching transformation
$\sigma_i \mathrm{e}^{\partial_i \Phi(q \odot p)} q_i$,
$\frac{p_i}{\sigma_i \mathrm{e}^{\partial_i \Phi(q \odot p)}}$ associated to signs
$\sigma : \mathrm{Fin}\,n \to \mathbb{R}$ and a scalar potential $\Phi : \mathbb{R}^n \to
\mathbb{R}$. -/
@[expose]
noncomputable def signedSymplecticStretch {n : ℕ} (σ : Fin n → ℝ)
    (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  coordStretch
    (fun w ↦ WithLp.toLp 2 (fun i ↦ σ i * (hadamardExp (∇ Φ (hadamardProd w.1 w.2))).ofLp i))
    z

/-- Symplectic stretching transformation
$\mathrm{St}_\Phi(q, p) = (\mathrm{e}^{\nabla \Phi(q \odot p)} \odot q,
\mathrm{e}^{-\nabla \Phi(q \odot p)} \odot p)$ associated to a scalar potential
$\Phi : \mathbb{R}^n \to \mathbb{R}$. -/
@[expose]
noncomputable def symplecticStretch {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (hadamardProd (hadamardExp (∇ Φ (hadamardProd z.1 z.2))) z.1,
    hadamardProd (hadamardExp (-∇ Φ (hadamardProd z.1 z.2))) z.2)

/-- Definitional equation for `signedSymplecticStretch`. -/
lemma signedSymplecticStretch_def {n : ℕ} (σ : Fin n → ℝ)
    (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    signedSymplecticStretch σ Φ z =
      coordStretch
        (fun w ↦ WithLp.toLp 2 (fun i ↦ σ i * (hadamardExp (∇ Φ (hadamardProd w.1 w.2))).ofLp i))
        z := rfl

/-- Definitional equation for `symplecticStretch`. -/
lemma symplecticStretch_def {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    symplecticStretch Φ z =
      (hadamardProd (hadamardExp (∇ Φ (hadamardProd z.1 z.2))) z.1,
        hadamardProd (hadamardExp (-∇ Φ (hadamardProd z.1 z.2))) z.2) := rfl

/-- First component of `symplecticStretch`:
$Q = \mathrm{e}^{\nabla \Phi(q \odot p)} \odot q$. -/
@[simp, grind =]
lemma symplecticStretch_fst {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (symplecticStretch Φ z).1 = hadamardProd (hadamardExp (∇ Φ (hadamardProd z.1 z.2))) z.1 := rfl

/-- Second component of `symplecticStretch`:
$P = \mathrm{e}^{-\nabla \Phi(q \odot p)} \odot p$. -/
@[simp, grind =]
lemma symplecticStretch_snd {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (symplecticStretch Φ z).2 = hadamardProd (hadamardExp (-∇ Φ (hadamardProd z.1 z.2))) z.2 :=
  rfl

/-- Agreement of `symplecticStretch Φ` with `coordStretch` using scaling field
$k(q, p) = \mathrm{e}^{\nabla \Phi(q \odot p)}$. -/
theorem symplecticStretch_eq_coordStretch {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    symplecticStretch Φ =
      coordStretch (fun z ↦ hadamardExp (∇ Φ (hadamardProd z.1 z.2))) := by
  funext z
  ext i
  · rfl
  · simp [symplecticStretch_snd, coordStretch_snd, hadamardProd_apply, hadamardExp_apply,
      Real.exp_neg, div_eq_mul_inv, mul_comm]

/-- Unit-sign specialization: `signedSymplecticStretch (fun _ ↦ 1) Φ` equals
`symplecticStretch Φ`. -/
@[simp, grind =]
theorem signedSymplecticStretch_one {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    signedSymplecticStretch (fun _ ↦ 1) Φ = symplecticStretch Φ := by
  rw [symplecticStretch_eq_coordStretch]
  funext z
  rw [signedSymplecticStretch_def]
  congr 1
  funext w
  ext i
  simp

/-- Zero-potential symplectic stretching is the identity map. -/
@[simp, grind =]
lemma symplecticStretch_zero {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    symplecticStretch (0 : EuclideanSpace ℝ (Fin n) → ℝ) z = z := by
  ext i <;> simp

/-- Hadamard product conservation under `symplecticStretch`:
$Q \odot P = q \odot p$. -/
@[grind =]
theorem hadamardProd_symplecticStretch {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    hadamardProd (symplecticStretch Φ z).1 (symplecticStretch Φ z).2 = hadamardProd z.1 z.2 := by
  simpa [symplecticStretch_fst, symplecticStretch_snd] using
    hadamardProd_scale_inv_scale (∇ Φ (hadamardProd z.1 z.2)) z.1 z.2

/-- Hadamard product conservation under `signedSymplecticStretch` when $\sigma_i = \pm 1$:
$Q \odot P = q \odot p$. -/
theorem hadamardProd_signedSymplecticStretch {n : ℕ} {σ : Fin n → ℝ}
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    hadamardProd (signedSymplecticStretch σ Φ z).1 (signedSymplecticStretch σ Φ z).2 =
      hadamardProd z.1 z.2 := by
  ext i
  have hsi : σ i ≠ 0 := by rcases hσ i with h | h <;> simp [h]
  simp only [signedSymplecticStretch_def, coordStretch_fst, coordStretch_snd, hadamardProd_apply,
    hadamardExp_apply]
  field_simp [hsi, Real.exp_ne_zero]

/-- Explicit coordinate recovery formulas for `symplecticStretch`:
$q = \mathrm{e}^{-\nabla \Phi(Q \odot P)} \odot Q$ and
$p = \mathrm{e}^{\nabla \Phi(Q \odot P)} \odot P$. -/
theorem symplecticStretch_recover_coords {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    z.1 = hadamardProd (hadamardExp (-∇ Φ (hadamardProd (symplecticStretch Φ z).1
        (symplecticStretch Φ z).2))) (symplecticStretch Φ z).1 ∧
      z.2 = hadamardProd (hadamardExp (∇ Φ (hadamardProd (symplecticStretch Φ z).1
        (symplecticStretch Φ z).2))) (symplecticStretch Φ z).2 := by
  rw [hadamardProd_symplecticStretch]
  refine ⟨?_, ?_⟩
  · rw [symplecticStretch_fst, hadamardProd_hadamardExp_neg_left]
  · rw [symplecticStretch_snd, ← neg_neg (∇ Φ (hadamardProd z.1 z.2)),
      hadamardProd_hadamardExp_neg_right]

/-- Unconditional left inverse law for symplectic stretching:
$\mathrm{St}_{-\Phi}(\mathrm{St}_\Phi(z)) = z$. -/
@[simp, grind =]
theorem symplecticStretch_neg_symplecticStretch {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    symplecticStretch (-Φ) (symplecticStretch Φ z) = z := by
  rw [symplecticStretch_def, hadamardProd_symplecticStretch]
  ext i
  · simp [TauCeti.gradient_neg]
  · simp [TauCeti.gradient_neg]

/-- Unconditional right inverse law for symplectic stretching:
$\mathrm{St}_\Phi(\mathrm{St}_{-\Phi}(z)) = z$. -/
@[simp, grind =]
theorem symplecticStretch_symplecticStretch_neg {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    symplecticStretch Φ (symplecticStretch (-Φ) z) = z := by
  rw [symplecticStretch_def, hadamardProd_symplecticStretch]
  ext i
  · simp [TauCeti.gradient_neg]
  · simp [TauCeti.gradient_neg]

/-- Unconditional left inverse law for signed symplectic stretching when $\sigma_i = \pm 1$. -/
theorem signedSymplecticStretch_neg_signedSymplecticStretch {n : ℕ} {σ : Fin n → ℝ}
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    signedSymplecticStretch σ (-Φ) (signedSymplecticStretch σ Φ z) = z := by
  have hinv : hadamardProd (signedSymplecticStretch σ Φ z).1
      (signedSymplecticStretch σ Φ z).2 = hadamardProd z.1 z.2 :=
    hadamardProd_signedSymplecticStretch hσ Φ z
  ext i
  · change σ i * Real.exp ((∇ (-Φ) (hadamardProd (signedSymplecticStretch σ Φ z).1
        (signedSymplecticStretch σ Φ z).2)).ofLp i) *
      (σ i * Real.exp ((∇ Φ (hadamardProd z.1 z.2)).ofLp i) * z.1.ofLp i) = z.1.ofLp i
    rw [hinv]
    simp only [TauCeti.gradient_neg, PiLp.neg_apply, Real.exp_neg]
    rcases hσ i with h | h
    · simp [h]
    · simp [h]
  · change (z.2.ofLp i / (σ i * Real.exp ((∇ Φ (hadamardProd z.1 z.2)).ofLp i))) /
      (σ i * Real.exp ((∇ (-Φ) (hadamardProd (signedSymplecticStretch σ Φ z).1
        (signedSymplecticStretch σ Φ z).2)).ofLp i)) = z.2.ofLp i
    rw [hinv]
    simp only [TauCeti.gradient_neg, PiLp.neg_apply, Real.exp_neg]
    rcases hσ i with h | h <;> simp [h, div_eq_mul_inv, mul_comm]

/-- Algebraic permutation equivalence on phase space induced by `symplecticStretch Φ`
with inverse `symplecticStretch (-Φ)`. -/
@[expose]
noncomputable def symplecticStretchEquiv {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    Equiv.Perm (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) where
  toFun := symplecticStretch Φ
  invFun := symplecticStretch (-Φ)
  left_inv := symplecticStretch_neg_symplecticStretch Φ
  right_inv := symplecticStretch_symplecticStretch_neg Φ

/-- Definitional equation for `symplecticStretchEquiv`. -/
lemma symplecticStretchEquiv_def {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    (symplecticStretchEquiv Φ : _ → _) = symplecticStretch Φ := rfl

/-- Forward evaluation of `symplecticStretchEquiv`. -/
@[simp, grind =]
lemma symplecticStretchEquiv_apply {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    symplecticStretchEquiv Φ z = symplecticStretch Φ z := rfl

/-- Inverse evaluation of `symplecticStretchEquiv`. -/
@[simp, grind =]
lemma symplecticStretchEquiv_symm_apply {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (symplecticStretchEquiv Φ).symm z = symplecticStretch (-Φ) z := rfl

/-- Regularity transfer for `symplecticStretch`: if $\Phi$ is $C^k$ with $m + 1 \le k$,
then `symplecticStretch Φ` is $C^m$. -/
theorem contDiff_symplecticStretch {n : ℕ} {m k : WithTop ℕ∞}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΦ : ContDiff ℝ k Φ) (hmk : m + 1 ≤ k) :
    ContDiff ℝ m (symplecticStretch Φ) := by
  have hgrad : ContDiff ℝ m (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ∇ Φ (hadamardProd z.1 z.2)) :=
    (hΦ.gradient_right hmk).comp (contDiff_hadamardProd contDiff_fst contDiff_snd)
  have hexp : ContDiff ℝ m (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      hadamardExp (∇ Φ (hadamardProd z.1 z.2))) :=
    contDiff_hadamardExp.comp hgrad
  have hexp_neg : ContDiff ℝ m (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      hadamardExp (-∇ Φ (hadamardProd z.1 z.2))) :=
    contDiff_hadamardExp.comp hgrad.neg
  exact (contDiff_hadamardProd hexp contDiff_fst).prodMk
    (contDiff_hadamardProd hexp_neg contDiff_snd)

/-- Continuity of `symplecticStretch Φ` when $\Phi$ is $C^1$. -/
theorem continuous_symplecticStretch {n : ℕ} {Φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : ContDiff ℝ 1 Φ) : Continuous (symplecticStretch Φ) :=
  (contDiff_symplecticStretch hΦ (m := 0) (by norm_num)).continuous

/-- Homeomorphism on phase space induced by `symplecticStretch Φ` for a $C^1$ potential
$\Phi$. -/
@[expose]
noncomputable def symplecticStretchHomeomorph {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hΦ : ContDiff ℝ 1 Φ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₜ
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) where
  toEquiv := symplecticStretchEquiv Φ
  continuous_toFun := continuous_symplecticStretch hΦ
  continuous_invFun := continuous_symplecticStretch hΦ.neg

/-- Definitional equation for `symplecticStretchHomeomorph`. -/
lemma symplecticStretchHomeomorph_def {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hΦ : ContDiff ℝ 1 Φ) :
    (symplecticStretchHomeomorph Φ hΦ : _ → _) = symplecticStretch Φ := rfl

/-- Forward evaluation of `symplecticStretchHomeomorph`. -/
@[simp, grind =]
lemma symplecticStretchHomeomorph_apply {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hΦ : ContDiff ℝ 1 Φ) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    symplecticStretchHomeomorph Φ hΦ z = symplecticStretch Φ z := rfl

/-- Inverse evaluation of `symplecticStretchHomeomorph`. -/
@[simp, grind =]
lemma symplecticStretchHomeomorph_symm_apply {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hΦ : ContDiff ℝ 1 Φ) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (symplecticStretchHomeomorph Φ hΦ).symm z = symplecticStretch (-Φ) z := rfl

/-- Smooth diffeomorphism on phase space induced by `symplecticStretch Φ` for a
$C^\infty$ potential $\Phi$. -/
@[expose]
noncomputable def symplecticStretchDiffeomorph {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hΦ : ContDiff ℝ ∞ Φ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₘ⟮
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))⟯
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) where
  toEquiv := symplecticStretchEquiv Φ
  contMDiff_toFun := (contDiff_symplecticStretch hΦ le_rfl).contMDiff
  contMDiff_invFun := (contDiff_symplecticStretch hΦ.neg le_rfl).contMDiff

/-- Definitional equation for `symplecticStretchDiffeomorph`. -/
lemma symplecticStretchDiffeomorph_def {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hΦ : ContDiff ℝ ∞ Φ) :
    (symplecticStretchDiffeomorph Φ hΦ : _ → _) = symplecticStretch Φ := rfl

/-- Forward evaluation of `symplecticStretchDiffeomorph`. -/
@[simp, grind =]
lemma symplecticStretchDiffeomorph_apply {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hΦ : ContDiff ℝ ∞ Φ) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    symplecticStretchDiffeomorph Φ hΦ z = symplecticStretch Φ z := rfl

/-- Inverse evaluation of `symplecticStretchDiffeomorph`. -/
@[simp, grind =]
lemma symplecticStretchDiffeomorph_symm_apply {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hΦ : ContDiff ℝ ∞ Φ) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (symplecticStretchDiffeomorph Φ hΦ).symm z = symplecticStretch (-Φ) z := rfl

/-- Pointwise symplecticity of `signedSymplecticStretch σ Φ` at $z$ when
$\sigma_i = \pm 1$ and $\Phi$ is $C^2$ at $z_q \odot z_p$. -/
theorem isSymplecticAt_signedSymplecticStretch {n : ℕ} {σ : Fin n → ℝ}
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) {Φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiffAt ℝ 2 Φ (hadamardProd z.1 z.2)) :
    IsSymplecticAt (signedSymplecticStretch σ Φ) z := by
  let k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun w ↦ WithLp.toLp 2 (fun i ↦ σ i * (hadamardExp (∇ Φ (hadamardProd w.1 w.2))).ofLp i)
  let s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun w ↦ ∇ Φ (hadamardProd w.1 w.2)
  have hp_diff : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      hadamardProd w.1 w.2) z :=
    ((hadamardProdCLM n).hasFDerivAt_of_bilinear
      differentiableAt_fst.hasFDerivAt differentiableAt_snd.hasFDerivAt).differentiableAt
  have hs_diff : DifferentiableAt ℝ s z := by
    have hgrad : DifferentiableAt ℝ (∇ Φ) (hadamardProd z.1 z.2) :=
      (hΦ.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
    exact DifferentiableAt.comp (g := ∇ Φ) (f := fun w ↦ hadamardProd w.1 w.2) z hgrad hp_diff
  have hk_diff : DifferentiableAt ℝ k z := by
    have hexp_diff : DifferentiableAt ℝ (fun w ↦ hadamardExp (s w)) z :=
      differentiable_hadamardExp.differentiableAt.comp z hs_diff
    have hpi : DifferentiableAt ℝ (fun w (i : Fin n) ↦
        σ i * (hadamardExp (s w)).ofLp i) z :=
      differentiableAt_pi.mpr fun i ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp z hexp_diff).const_mul (σ i)
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.differentiableAt.comp z hpi
  have hnz : ∀ i : Fin n, (k z).ofLp i ≠ 0 := fun i ↦ by
    have hsi : σ i ≠ 0 := by rcases hσ i with h | h <;> simp [h]
    exact mul_ne_zero hsi (Real.exp_ne_zero _)
  change IsSymplecticAt (coordStretch k) z
  rw [isSymplecticAt_coordStretch_iff hk_diff hnz]
  intro u v
  have hp_fderiv (w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (i : Fin n) :
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          hadamardProd y.1 y.2) z w).ofLp i =
        z.1.ofLp i * w.2.ofLp i + z.2.ofLp i * w.1.ofLp i := by
    have hf := hasFDerivAt_hadamardProd
      (hasFDerivAt_fst (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) (F := EuclideanSpace ℝ (Fin n))
        (p := z))
      (hasFDerivAt_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) (F := EuclideanSpace ℝ (Fin n))
        (p := z))
    have hval := congrArg (fun L : _ →L[ℝ] EuclideanSpace ℝ (Fin n) ↦ (L w).ofLp i) hf.fderiv
    simpa [mul_comm, add_comm] using hval
  have hk_fderiv (w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (i : Fin n) :
      (fderiv ℝ k z w).ofLp i =
        (k z).ofLp i * (fderiv ℝ s z w).ofLp i := by
    have hki : HasFDerivAt (fun y ↦ (k y).ofLp i)
        ((σ i * (hadamardExp (s z)).ofLp i) •
          ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ s z))) z := by
      have hexp_i : HasFDerivAt (fun y ↦ (hadamardExp (s y)).ofLp i)
          ((hadamardExp (s z)).ofLp i •
            ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ s z))) z := by
        have hce := (hasFDerivAt_hadamardExp (s z)).comp z hs_diff.hasFDerivAt
        have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z hce
        refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun y ↦ ?_)
        simp [hadamardProd_apply]
      simpa [k, smul_smul] using hexp_i.const_mul (σ i)
    have hcomp : HasFDerivAt (fun y ↦ (k y).ofLp i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ k z)) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z hk_diff.hasFDerivAt
    have heq := hcomp.unique hki
    have hval := congrArg (fun L : _ →L[ℝ] ℝ ↦ L w) heq
    simpa [k, smul_eq_mul] using hval
  have hs_fderiv (w₁ w₂ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
      ∑ i : Fin n, (fderiv ℝ s z w₁).ofLp i *
          (z.1.ofLp i * w₂.2.ofLp i + z.2.ofLp i * w₂.1.ofLp i) =
        ∑ i : Fin n, (fderiv ℝ s z w₂).ofLp i *
          (z.1.ofLp i * w₁.2.ofLp i + z.2.ofLp i * w₁.1.ofLp i) := by
    let p_map : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun y ↦ hadamardProd y.1 y.2
    have hpsym : ∀ a b : EuclideanSpace ℝ (Fin n),
        ⟪fderiv ℝ (∇ Φ) (p_map z) a, b⟫_ℝ = ⟪a, fderiv ℝ (∇ Φ) (p_map z) b⟫_ℝ := by
      intro a b
      exact TauCeti.isSymmetric_of_hasFDerivAt_gradient
        ((hΦ.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt two_ne_zero)
        ((hΦ.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt a b
    have hs_eq (w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
        fderiv ℝ s z w = fderiv ℝ (∇ Φ) (p_map z) (fderiv ℝ p_map z w) := by
      have hgrad_at : HasFDerivAt (∇ Φ) (fderiv ℝ (∇ Φ) (p_map z)) (p_map z) :=
        ((hΦ.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
      have hcomp := HasFDerivAt.comp (g := ∇ Φ) (f := p_map) z hgrad_at hp_diff.hasFDerivAt
      exact congrArg (fun L : _ →L[ℝ] EuclideanSpace ℝ (Fin n) ↦ L w) hcomp.fderiv
    calc
      ∑ i : Fin n, (fderiv ℝ s z w₁).ofLp i *
          (z.1.ofLp i * w₂.2.ofLp i + z.2.ofLp i * w₂.1.ofLp i)
        = ⟪fderiv ℝ s z w₁, fderiv ℝ p_map z w₂⟫_ℝ := by
          rw [PiLp.inner_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.inner_apply, hp_fderiv, mul_comm]
      _ = ⟪fderiv ℝ (∇ Φ) (p_map z) (fderiv ℝ p_map z w₁), fderiv ℝ p_map z w₂⟫_ℝ := by
          rw [hs_eq]
      _ = ⟪fderiv ℝ p_map z w₁, fderiv ℝ (∇ Φ) (p_map z) (fderiv ℝ p_map z w₂)⟫_ℝ :=
          hpsym _ _
      _ = ⟪fderiv ℝ p_map z w₁, fderiv ℝ s z w₂⟫_ℝ := by rw [← hs_eq]
      _ = ⟪fderiv ℝ s z w₂, fderiv ℝ p_map z w₁⟫_ℝ := real_inner_comm _ _
      _ = ∑ i : Fin n, (fderiv ℝ s z w₂).ofLp i *
          (z.1.ofLp i * w₁.2.ofLp i + z.2.ofLp i * w₁.1.ofLp i) := by
          rw [PiLp.inner_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.inner_apply, hp_fderiv, mul_comm]
  have hsum_cancel :
      ∑ i : Fin n, ((k z).ofLp i)⁻¹ *
          ((z.1.ofLp i * u.2.ofLp i + z.2.ofLp i * u.1.ofLp i) * (fderiv ℝ k z v).ofLp i -
            (z.1.ofLp i * v.2.ofLp i + z.2.ofLp i * v.1.ofLp i) * (fderiv ℝ k z u).ofLp i) =
        (∑ i : Fin n, (fderiv ℝ s z v).ofLp i *
            (z.1.ofLp i * u.2.ofLp i + z.2.ofLp i * u.1.ofLp i)) -
          (∑ i : Fin n, (fderiv ℝ s z u).ofLp i *
            (z.1.ofLp i * v.2.ofLp i + z.2.ofLp i * v.1.ofLp i)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hki0 := hnz i
    rw [hk_fderiv v i, hk_fderiv u i]
    field_simp
  rw [hsum_cancel, hs_fderiv v u, sub_self]

/-- Pointwise symplecticity of `symplecticStretch Φ` at $z$ when $\Phi$ is $C^2$ at
$z_q \odot z_p$. -/
theorem isSymplecticAt_symplecticStretch {n : ℕ} {Φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiffAt ℝ 2 Φ (hadamardProd z.1 z.2)) :
    IsSymplecticAt (symplecticStretch Φ) z := by
  rw [← signedSymplecticStretch_one]
  exact isSymplecticAt_signedSymplecticStretch (fun _ ↦ Or.inl rfl) hΦ

/-- Global symplecticity of `signedSymplecticStretch σ Φ` when $\sigma_i = \pm 1$ and
$\Phi$ is $C^2$. -/
theorem isSymplecticMap_signedSymplecticStretch {n : ℕ} {σ : Fin n → ℝ}
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) {Φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΦ : ContDiff ℝ 2 Φ) :
    IsSymplecticMap (signedSymplecticStretch σ Φ) :=
  fun z ↦ isSymplecticAt_signedSymplecticStretch hσ (hΦ.contDiffAt (x := hadamardProd z.1 z.2))

/-- Global symplecticity of `symplecticStretch Φ` for any $C^2$ potential $\Phi$. -/
theorem isSymplecticMap_symplecticStretch {n : ℕ} {Φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) : IsSymplecticMap (symplecticStretch Φ) :=
  fun z ↦ isSymplecticAt_symplecticStretch (hΦ.contDiffAt (x := hadamardProd z.1 z.2))

/-- Smooth scalar potential $(q, p) \mapsto \Phi(q \odot p)$ as a bundled smooth map. -/
@[expose]
noncomputable def phiHadamardMap {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΦ : ContDiff ℝ ∞ Φ) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n); 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun z ↦ Φ (hadamardProd z.1 z.2),
    (hΦ.comp (contDiff_hadamardProd contDiff_fst contDiff_snd)).contMDiff⟩

/-- Smoothness of the symplectic stretching scaling map
$k(q, p) = \mathrm{e}^{\nabla \Phi(q \odot p)}$ for a $C^\infty$ potential $\Phi$. -/
theorem contDiff_symplecticStretch_scaling {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      hadamardExp (∇ Φ (hadamardProd z.1 z.2))) :=
  contDiff_hadamardExp.comp
    ((hΦ.gradient_right (m := ∞) (by simp)).comp
      (contDiff_hadamardProd contDiff_fst contDiff_snd))

/-- Explicit Poincaré primitive for `symplecticStretch`: when $\Phi$ is $C^\infty$,
the potential $\varphi(q, p) = \Phi(q \odot p)$ satisfies
$\sum_{i=1}^n \ln |k_i|\,\mathrm{d}(p_i q_i) = \mathrm{d}\varphi$ where
$k(q, p) = \mathrm{e}^{\nabla \Phi(q \odot p)}$. -/
theorem stretchLogOneForm_symplecticStretch_eq_mextDerivₗ {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΦ : ContDiff ℝ ∞ Φ) :
    stretchLogOneForm
        (k := fun z ↦ hadamardExp (∇ Φ (hadamardProd z.1 z.2)))
        (contDiff_symplecticStretch_scaling hΦ)
        (fun _ _ ↦ Real.exp_ne_zero _) =
      TauCeti.mextDerivₗ
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) 0
        (TauCeti.SmoothForm.ofFunction (phiHadamardMap hΦ)) := by
  ext z v
  have hv : v = ![v 0] := funext fun j ↦ by rw [Subsingleton.elim j 0]; rfl
  rw [hv, stretchLogOneForm_apply (contDiff_symplecticStretch_scaling hΦ)
      (fun _ _ ↦ Real.exp_ne_zero _),
    TauCeti.mextDerivₗ_zero_apply,
    TauCeti.SmoothForm.ofFunction_apply_zero (phiHadamardMap hΦ),
    mvfderiv_apply_eq_mfderiv_apply, mfderiv_eq_fderiv]
  simp only [hadamardExp_apply, abs_of_pos (Real.exp_pos _), Real.log_exp]
  have hp_diff : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      hadamardProd w.1 w.2) z :=
    ((hadamardProdCLM n).hasFDerivAt_of_bilinear
      differentiableAt_fst.hasFDerivAt differentiableAt_snd.hasFDerivAt).differentiableAt
  have hΦ_diff : DifferentiableAt ℝ Φ (hadamardProd z.1 z.2) :=
    hΦ.differentiable (by simp) _
  have hcomp : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      Φ (hadamardProd w.1 w.2)) z =
      (fderiv ℝ Φ (hadamardProd z.1 z.2)).comp
        (fderiv ℝ (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          hadamardProd w.1 w.2) z) :=
    (hΦ_diff.hasFDerivAt.comp z hp_diff.hasFDerivAt).fderiv
  change ∑ i : Fin n, (∇ Φ (hadamardProd z.1 z.2)).ofLp i * (dpqForm i).1 z ![v 0] =
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) (Φ (hadamardProd z.1 z.2))).symm
      (fderiv ℝ (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        Φ (hadamardProd w.1 w.2)) z (NormedSpace.fromTangentSpace z (v 0)))
  rw [NormedSpace.fromTangentSpace_symm_apply, hcomp, ContinuousLinearMap.comp_apply,
    ← inner_gradient_left, PiLp.inner_apply]
  have hf_hp : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      hadamardProd w.1 w.2)
      ((hadamardProdCLM n z.1).comp (ContinuousLinearMap.snd ℝ _ _) +
        ((hadamardProdCLM n).flip z.2).comp (ContinuousLinearMap.fst ℝ _ _)) z :=
    hasFDerivAt_hadamardProd
      (hasFDerivAt_fst (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) (F := EuclideanSpace ℝ (Fin n))
        (p := z))
      (hasFDerivAt_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) (F := EuclideanSpace ℝ (Fin n))
        (p := z))
  rw [hf_hp.fderiv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dpqForm_apply]
  set w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
    NormedSpace.fromTangentSpace z (v 0)
  let L : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
      EuclideanSpace ℝ (Fin n) :=
    (hadamardProdCLM n z.1).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) +
      ((hadamardProdCLM n).flip z.2).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
  change (∇ Φ (hadamardProd z.1 z.2)).ofLp i * (z.1.ofLp i * w.2.ofLp i + z.2.ofLp i * w.1.ofLp i) =
    inner ℝ ((∇ Φ (hadamardProd z.1 z.2)).ofLp i) ((L w).ofLp i)
  have hrhs : (L w).ofLp i = z.1.ofLp i * w.2.ofLp i + z.2.ofLp i * w.1.ofLp i := by
    dsimp [L]
    rw [add_apply, PiLp.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, hadamardProdCLM_apply, hadamardProdCLM_apply,
      hadamardProd_apply, hadamardProd_apply]
    simp [mul_comm]
  rw [hrhs, Real.inner_apply, mul_comm]

/-- Smooth pullback preservation $(\mathrm{St}_\Phi)^* \omega = \omega$ for any $C^\infty$
potential $\Phi$. -/
theorem mpullback_stdSymplecticForm_symplecticStretch {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΦ : ContDiff ℝ ∞ Φ) :
    TauCeti.SmoothForm.mpullback (symplecticStretch Φ)
        (contDiff_symplecticStretch hΦ le_rfl).contMDiff
        (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth =
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth :=
  (mpullback_stdSymplecticForm_eq_iff_isSymplecticMap
    (contDiff_symplecticStretch hΦ le_rfl).contMDiff).mpr
    (isSymplecticMap_symplecticStretch (hΦ.of_le (by simp)))

end SymplecticStretching

end Papers.arxiv_2407_00294
