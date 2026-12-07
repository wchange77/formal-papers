module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ji-Lie Zhang, Xiang Chen, Guoxiang Gu,
   "State Consensus for Discrete-time Multi-agent Systems over Time-varying Graphs",
   arXiv:1710.03398 (v2), https://arxiv.org/abs/1710.03398. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Hautus
public import PaperLib.Optimization.Control.DiscreteLyapunov.Detectable
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Optimization.Control.Riccati.Basic
public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Papers.arxiv_1710_03398.Defs

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Neutrally Stable Multi-Agent Systems: Section III Lemmas 2 & 3 and Remark 4

Formalization of the neutral-stability Lyapunov synthesis, positive-real and bounded-real
transfer-function properties, and uniform-connectedness deduction from Section III of
`arXiv:1710.03398v2`:

1. **Lyapunov existence and feedback properties (Lemma 2)**:
   - `Papers.arxiv_1710_03398.lemma2_exists_lyapunov`: under Assumption (A) and semisimplicity of
     the eigenvalues of $A$, existence of $X > 0$ solving $X = A^\top X A$ with
     $I - B^\top X B \ge 0$.
   - `Papers.arxiv_1710_03398.lemma2_positiveReal`: for $F = B^\top X A$, the shifted open-loop
     transfer matrix $G(z) + \frac{1}{2} I = F(zI - A)^{-1} B + \frac{1}{2} I$ is positive real on
     $\{|z| \ge 1\} \setminus \mathrm{spec}(A)$.
   - `Papers.arxiv_1710_03398.lemma2_observable`: observability of $(A, F)$ from reachability of
     $(A, B)$, invertibility of $A$ (unit-modulus spectrum), and positive definiteness of $X$.
   - `Papers.arxiv_1710_03398.lemma2_schurStable`: Schur stability of $A - BF$ via Stein's
     equation $X - (A - BF)^\top X (A - BF) = F^\top (2I - B^\top X B) F \ge F^\top F$.
2. **Closed-loop bounded realness and $\mathcal{H}_\infty$ optimality (Lemma 3)**:
   - `Papers.arxiv_1710_03398.lemma3_boundedReal`: $T_F(z) = F(zI - A + BF)^{-1} B$ is bounded
     real with $\|T_F\|_{\mathcal{H}_\infty} \le 1$, extending continuously across the unit-circle
     eigenvalues of $A$.
   - `Papers.arxiv_1710_03398.lemma3_hinf_norm_eq_one`: exact $\mathcal{H}_\infty$ norm equality
     $\|T_F\|_{\mathcal{H}_\infty} = 1$ via a unit-modulus PBH left eigenvector of $A$.
3. **Uniform connectedness from weak uniform observability (Remark 4)**:
   - `Papers.arxiv_1710_03398.remark4_uniformlyConnected_of_weaklyUniformlyObservable`: under
     Assumptions (A) and (L) and Lemma 2, weak uniform observability of
     $\{\widehat{\mathcal{L}}_m(k)\widehat{F}, \widehat{A}\}$ implies uniform connectedness of the
     time-varying digraph sequence $\mathcal{L}(k)$.

## Main declarations

- `Papers.arxiv_1710_03398.lemma2_exists_lyapunov`,
  `Papers.arxiv_1710_03398.lemma2_positiveReal`,
  `Papers.arxiv_1710_03398.lemma2_observable`,
  `Papers.arxiv_1710_03398.lemma2_schurStable`.
- `Papers.arxiv_1710_03398.lemma3_boundedReal`,
  `Papers.arxiv_1710_03398.lemma3_hinf_norm_eq_one`.
- `Papers.arxiv_1710_03398.remark4_uniformlyConnected_of_weaklyUniformlyObservable`.

## Source correspondence

Compiled source `Discrete2017_draft_one_colume.tex` (`arXiv:1710.03398v2`, Section III):
- Lemma 2 (Eq. (13)): `lemma2_exists_lyapunov`, `lemma2_positiveReal`,
  `lemma2_observable`, `lemma2_schurStable`.
- Lemma 3 (Eqs. (17)–(18)): `lemma3_boundedReal`, `lemma3_hinf_norm_eq_one`.
- Remark 4: `remark4_uniformlyConnected_of_weaklyUniformlyObservable`.
-/

public section

open Filter Matrix
open scoped Topology Kronecker ComplexOrder

namespace Papers.arxiv_1710_03398

/-! ### Private matrix, complexification, and transfer-function helpers -/

section Helpers

private lemma posSemidef_of_isSymm_of_quad_nonneg {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) (hquad : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (M *ᵥ x)) :
    M.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hM) fun x ↦ by
    simpa using hquad x

private lemma eq_of_isSymm_of_quad_eq {n : Type*} [Fintype n]
    {M₁ M₂ : Matrix n n ℝ} (h₁ : M₁.IsSymm) (h₂ : M₂.IsSymm)
    (hquad : ∀ x : n → ℝ, x ⬝ᵥ (M₁ *ᵥ x) = x ⬝ᵥ (M₂ *ᵥ x)) : M₁ = M₂ := by
  classical
  have h12 : (M₂ - M₁).PosSemidef := posSemidef_of_isSymm_of_quad_nonneg (h₂.sub h₁) fun x ↦ by
    rw [sub_mulVec, dotProduct_sub, hquad x, sub_self]
  have h21 : (M₁ - M₂).PosSemidef := posSemidef_of_isSymm_of_quad_nonneg (h₁.sub h₂) fun x ↦ by
    rw [sub_mulVec, dotProduct_sub, hquad x, sub_self]
  have hdiag : ∀ v : n → ℝ, v ⬝ᵥ ((M₁ - M₂) *ᵥ v) = 0 := fun v ↦ by
    have ha : 0 ≤ v ⬝ᵥ ((M₁ - M₂) *ᵥ v) := by simpa using h21.dotProduct_mulVec_nonneg v
    have hb : 0 ≤ v ⬝ᵥ ((M₂ - M₁) *ᵥ v) := by simpa using h12.dotProduct_mulVec_nonneg v
    have hsub : v ⬝ᵥ ((M₂ - M₁) *ᵥ v) = -(v ⬝ᵥ ((M₁ - M₂) *ᵥ v)) := by
      rw [sub_mulVec, sub_mulVec, dotProduct_sub, dotProduct_sub]
      ring
    linarith
  have h_diag_entry : ∀ i : n, (M₁ - M₂) i i = 0 := fun i ↦ by
    simpa [dotProduct, mulVec, Pi.single_apply] using hdiag (Pi.single i 1)
  ext i j
  by_cases hij : i = j
  · subst hij; exact sub_eq_zero.mp (h_diag_entry i)
  · have h := hdiag (Pi.single i 1 + Pi.single j 1)
    simp [dotProduct, mulVec, Pi.add_apply, Pi.single_apply, Finset.sum_add_distrib,
      mul_add, add_mul, Finset.mem_univ] at h
    have hsymm12 : (M₁ - M₂).IsSymm := h₁.sub h₂
    have hji : (M₁ - M₂) j i = (M₁ - M₂) i j := hsymm12.apply i j
    have hii := h_diag_entry i
    have hjj := h_diag_entry j
    simp only [Matrix.sub_apply] at hji hii hjj
    exact sub_eq_zero.mp (by linarith)

private lemma re_star_dotProduct_map_ofReal {n : Type*} [Fintype n]
    (M : Matrix n n ℝ) (z : n → ℂ) :
    (star z ⬝ᵥ ((M.map Complex.ofRealHom) *ᵥ z)).re =
      (fun i ↦ (z i).re) ⬝ᵥ (M *ᵥ fun i ↦ (z i).re) +
        (fun i ↦ (z i).im) ⬝ᵥ (M *ᵥ fun i ↦ (z i).im) := by
  simp only [dotProduct, mulVec, map_apply, Complex.ofRealHom_eq_coe, Complex.re_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.star_apply, RCLike.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma posSemidef_map_ofReal {n : Type*}
    {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    (M.map Complex.ofRealHom).PosSemidef := by
  have hsymm : M.IsSymm := isHermitian_iff_isSymm.mp hM.isHermitian
  have hherm : (M.map Complex.ofRealHom).IsHermitian := by
    ext i j; simp [hsymm.apply i j]
  refine ⟨hherm, fun z ↦ ?_⟩
  let zr : n →₀ ℝ := z.mapRange Complex.re Complex.zero_re
  let zi : n →₀ ℝ := z.mapRange Complex.im Complex.zero_im
  have hqr := hM.2 zr
  have hqi := hM.2 zi
  have hzr_sum :
      (zr.sum fun i ri ↦ zr.sum fun j rj ↦ star ri * M i j * rj) =
        ∑ i ∈ z.support, ∑ j ∈ z.support, (z i).re * M i j * (z j).re := by
    rw [Finsupp.sum_of_support_subset zr Finsupp.support_mapRange _ (fun _ _ ↦ by simp)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_of_support_subset zr Finsupp.support_mapRange _ (fun _ _ ↦ by simp)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [zr]
  have hzi_sum :
      (zi.sum fun i ii ↦ zi.sum fun j ij ↦ star ii * M i j * ij) =
        ∑ i ∈ z.support, ∑ j ∈ z.support, (z i).im * M i j * (z j).im := by
    rw [Finsupp.sum_of_support_subset zi Finsupp.support_mapRange _ (fun _ _ ↦ by simp)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_of_support_subset zi Finsupp.support_mapRange _ (fun _ _ ↦ by simp)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [zi]
  have hsum_eq :
      z.sum (fun i zi' ↦ z.sum fun j zj' ↦ star zi' * (M.map Complex.ofRealHom) i j * zj') =
        (((zr.sum fun i ri ↦ zr.sum fun j rj ↦ star ri * M i j * rj) +
          (zi.sum fun i ii ↦ zi.sum fun j ij ↦ star ii * M i j * ij) : ℝ) : ℂ) := by
    rw [hzr_sum, hzi_sum]
    simp only [Finsupp.sum, map_apply, Complex.ofRealHom_eq_coe]
    apply Complex.ext
    · simp only [Complex.re_sum, Complex.ofReal_re, Complex.mul_re, Complex.mul_im,
        RCLike.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_im,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    · simp only [Complex.im_sum, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
        RCLike.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re]
      have hneg :
          (∑ i ∈ z.support, ∑ j ∈ z.support,
            ((z i).re * M i j * (z j).im - (z i).im * M i j * (z j).re)) =
          -(∑ i ∈ z.support, ∑ j ∈ z.support,
            ((z i).re * M i j * (z j).im - (z i).im * M i j * (z j).re)) := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hMij : M j i = M i j := hsymm.apply i j
        rw [hMij]
        ring
      have hzero :
          (∑ i ∈ z.support, ∑ j ∈ z.support,
            ((z i).re * M i j * (z j).im - (z i).im * M i j * (z j).re)) = 0 := by
        linarith
      convert hzero using 3 with i _ j _
      ring
  rw [hsum_eq]
  exact_mod_cast add_nonneg hqr hqi

private lemma posDef_map_ofReal {n : Type*} [Finite n]
    {M : Matrix n n ℝ} (hM : M.PosDef) :
    (M.map Complex.ofRealHom).PosDef := by
  have := Fintype.ofFinite n
  have hpsd := posSemidef_map_ofReal hM.posSemidef
  refine PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun z hz ↦ ?_
  have him : (star z ⬝ᵥ ((M.map Complex.ofRealHom) *ᵥ z)).im = 0 := by
    refine Complex.conj_eq_iff_im.mp ?_
    change star (star z ⬝ᵥ ((M.map Complex.ofRealHom) *ᵥ z)) =
      star z ⬝ᵥ ((M.map Complex.ofRealHom) *ᵥ z)
    rw [star_dotProduct, star_star, dotProduct_comm]
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, star_sum, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij := congrFun (congrFun hpsd.isHermitian.eq i) j
    simp only [conjTranspose_apply] at hij
    rw [← hij, star_star, star_star]
    ring
  have hre : 0 < (star z ⬝ᵥ ((M.map Complex.ofRealHom) *ᵥ z)).re := by
    rw [re_star_dotProduct_map_ofReal]
    by_cases hre0 : (fun i ↦ (z i).re) = 0
    · have him_ne : (fun i ↦ (z i).im) ≠ 0 := by
        intro him0
        apply hz
        ext i
        exact Complex.ext (congrFun hre0 i) (congrFun him0 i)
      have h1 : 0 ≤ (fun i ↦ (z i).re) ⬝ᵥ (M *ᵥ fun i ↦ (z i).re) := by
        simpa using hM.posSemidef.dotProduct_mulVec_nonneg _
      have h2 : 0 < (fun i ↦ (z i).im) ⬝ᵥ (M *ᵥ fun i ↦ (z i).im) := by
        simpa using hM.dotProduct_mulVec_pos him_ne
      linarith
    · have h1 : 0 < (fun i ↦ (z i).re) ⬝ᵥ (M *ᵥ fun i ↦ (z i).re) := by
        simpa using hM.dotProduct_mulVec_pos hre0
      have h2 : 0 ≤ (fun i ↦ (z i).im) ⬝ᵥ (M *ᵥ fun i ↦ (z i).im) := by
        simpa using hM.posSemidef.dotProduct_mulVec_nonneg _
      linarith
  rw [Complex.lt_def]
  exact ⟨hre, by simp [him]⟩

private lemma mem_spectrum_iff_exists_mulVec_eq_smul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} {lam : ℂ} :
    lam ∈ spectrum ℂ A ↔ ∃ v : n → ℂ, v ≠ 0 ∧ A *ᵥ v = lam • v := by
  constructor
  · intro h
    rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, by simpa using hv.apply_eq_smul⟩
  · rintro ⟨v, hv_ne, hAv⟩
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    intro hu
    apply hv_ne
    have h0 : (lam • (1 : Matrix n n ℂ) - A) *ᵥ v = 0 := by
      rw [sub_mulVec, smul_mulVec, one_mulVec, hAv, sub_self]
    exact (Matrix.mulVec_injective_iff_isUnit.mpr hu) (by simpa using h0)

private lemma map_ofReal_mul {m n p : Type*} [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    (A * B).map Complex.ofRealHom = (A.map Complex.ofRealHom) * (B.map Complex.ofRealHom) := by
  ext i j
  simp [Matrix.mul_apply]

private lemma map_ofReal_transpose {m n : Type*} (A : Matrix m n ℝ) :
    Aᵀ.map Complex.ofRealHom = (A.map Complex.ofRealHom)ᴴ := by
  ext i j
  simp

private lemma isUnit_smul_one_sub_of_not_mem_spectrum {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} {z : ℂ} (hz : z ∉ spectrum ℂ A) :
    IsUnit (z • (1 : Matrix n n ℂ) - A) := by
  rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one] at hz
  exact hz

private lemma continuousAt_smul_one_sub_inv {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) {z : ℂ} (hz : IsUnit (z • (1 : Matrix n n ℂ) - A)) :
    ContinuousAt (fun w : ℂ ↦ (w • (1 : Matrix n n ℂ) - A)⁻¹) z := by
  have hlin : Continuous (fun w : ℂ ↦ w • (1 : Matrix n n ℂ) - A) := by fun_prop
  have hdet_cont : Continuous (fun w : ℂ ↦ (w • (1 : Matrix n n ℂ) - A).det) :=
    hlin.matrix_det
  have hadj_cont : Continuous (fun w : ℂ ↦ (w • (1 : Matrix n n ℂ) - A).adjugate) :=
    hlin.matrix_adjugate
  have hdet_ne : (z • (1 : Matrix n n ℂ) - A).det ≠ 0 :=
    ((isUnit_iff_isUnit_det _).mp hz).ne_zero
  have heq : (fun w : ℂ ↦ (w • (1 : Matrix n n ℂ) - A)⁻¹) =
      fun w : ℂ ↦ ((w • (1 : Matrix n n ℂ) - A).det)⁻¹ • (w • (1 : Matrix n n ℂ) - A).adjugate := by
    ext w
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact ((hdet_cont.continuousAt.inv₀ hdet_ne).smul hadj_cont.continuousAt)

private lemma continuousAt_const_matrix_mul_const {m n p : Type*}
    [Fintype n] [Fintype p]
    (L : Matrix m n ℂ) (R : Matrix p m ℂ) {g : ℂ → Matrix n p ℂ} {z : ℂ}
    (hg : ContinuousAt g z) :
    ContinuousAt (fun w : ℂ ↦ L * g w * R) z :=
  (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).continuousAt).comp hg

private lemma maxSingularValue_le_one_of_posSemidef {U : Type*} [Fintype U] [DecidableEq U]
    {M : Matrix U U ℂ} (hM : ((1 : Matrix U U ℂ) - Mᴴ * M).PosSemidef) :
    maxSingularValue M ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  have hnorm_eq : maxSingularValue M = ‖M‖ := by
    rw [maxSingularValue_def, Matrix.l2_opNorm_def]
    rfl
  rw [hnorm_eq]
  refine (Matrix.toEuclideanCLM (n := U) (𝕜 := ℂ) M).opNorm_le_bound zero_le_one fun x ↦ ?_
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hquad := hM.dotProduct_mulVec_nonneg x.ofLp
  rw [Complex.le_def] at hquad
  have hre : 0 ≤ (star x.ofLp ⬝ᵥ (((1 : Matrix U U ℂ) - Mᴴ * M) *ᵥ x.ofLp)).re := hquad.1
  rw [sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg] at hre
  have hx_norm : (star x.ofLp ⬝ᵥ x.ofLp).re = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def, mul_comm,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    norm_cast
  have hMx_norm : (star x.ofLp ⬝ᵥ ((Mᴴ * M) *ᵥ x.ofLp)).re =
      ‖Matrix.toEuclideanCLM (n := U) (𝕜 := ℂ) M x‖ ^ 2 := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star,
      EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def, mul_comm,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    norm_cast
  linarith

end Helpers

/-! ### Section III, Lemma 2: Lyapunov existence, positive realness, observability, stability -/

section Lemma2

/-- **Section III, Lemma 2** (part 1): under Assumption (A) and
semisimplicity of all eigenvalues of $A$, there exists a symmetric positive definite matrix $X > 0$
such that $X = A^\top X A$ and $I - B^\top X B \ge 0$. -/
theorem lemma2_exists_lyapunov {S U : Type*} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ)
    (hA : AssumptionA A B)
    (hss : Module.End.IsSemisimple (Matrix.toLin' (A.map Complex.ofRealHom))) :
    ∃ X : Matrix S S ℝ, X.PosDef ∧ X = Aᵀ * X * A ∧
      ((1 : Matrix U U ℝ) - Bᵀ * X * B).PosSemidef := by
  classical
  by_cases hS : Nonempty S
  · let Aℂ : Matrix S S ℂ := A.map Complex.ofRealHom
    let f : Module.End ℂ (S → ℂ) := Matrix.toLin' Aℂ
    let E : Set (S → ℂ) := {v | ∃ μ : ℂ, v ∈ f.eigenspace μ}
    have hE : Submodule.span ℂ E = ⊤ := by
      refine le_antisymm le_top ?_
      rw [← hss.iSup_eigenspace_eq_top]
      refine iSup_le fun μ v hv ↦ Submodule.subset_span ⟨μ, hv⟩
    obtain ⟨bset, hbsub, hbspan, hbli⟩ := exists_linearIndependent ℂ E
    let b : Module.Basis bset ℂ (S → ℂ) :=
      Module.Basis.mk hbli (by rw [Subtype.range_coe, hbspan, hE])
    have hb_fintype : Fintype bset := FiniteDimensional.fintypeBasisIndex b
    have heig : ∀ i : bset, ∃ μ : ℂ, Aℂ *ᵥ b i = μ • b i ∧ ‖μ‖ = 1 := by
      intro i
      have hi_mem : b i ∈ E := by
        rw [Module.Basis.mk_apply]
        exact hbsub i.2
      obtain ⟨μ, hμ⟩ := hi_mem
      rw [Module.End.mem_eigenspace_iff] at hμ
      have hAv : Aℂ *ᵥ b i = μ • b i := by simpa [f] using hμ
      have hμ_spec : μ ∈ spectrum ℂ Aℂ :=
        mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨b i, b.ne_zero i, hAv⟩
      exact ⟨μ, hAv, hA.1 μ hμ_spec⟩
    choose μ hμ_eig hμ_norm using heig
    let emb : (S → ℝ) →ₗ[ℝ] (S → ℂ) :=
      { toFun := fun x s ↦ (x s : ℂ)
        map_add' := fun x y ↦ by ext s; simp
        map_smul' := fun r x ↦ by ext s; simp }
    let ip : (S → ℂ) → (S → ℂ) → ℂ :=
      fun u v ↦ ∑ i : bset, star (b.coord i u) * b.coord i v
    have hip_inv : ∀ u v : S → ℂ, ip (Aℂ *ᵥ u) (Aℂ *ᵥ v) = ip u v := by
      intro u v
      have hrepr : ∀ w : S → ℂ, ∀ i : bset, b.coord i (Aℂ *ᵥ w) = μ i * b.coord i w := by
        intro w i
        have hw : Aℂ *ᵥ w = f w := by simp [f]
        rw [hw]
        have hw_sum : w = ∑ j : bset, b.coord j w • b j := by
          simp [Module.Basis.coord_apply]
        conv_lhs => rw [hw_sum]
        have hfi : ∀ j : bset, f (b j) = μ j • b j := fun j ↦ by
          simpa [f] using hμ_eig j
        simp only [map_sum, map_smul, hfi, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      dsimp only [ip]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hrepr u i, hrepr v i, star_mul']
      have hunit : star (μ i) * μ i = 1 := by
        rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ_norm i]
        norm_num
      calc star (μ i) * star (b.coord i u) * (μ i * b.coord i v)
          = (star (μ i) * μ i) * (star (b.coord i u) * b.coord i v) := by ring
        _ = star (b.coord i u) * b.coord i v := by rw [hunit, one_mul]
    let X₀ : Matrix S S ℝ := Matrix.of fun s t ↦ (ip (emb (Pi.single s 1)) (emb (Pi.single t 1))).re
    have hX₀_quad : ∀ x y : S → ℝ, x ⬝ᵥ (X₀ *ᵥ y) = (ip (emb x) (emb y)).re := by
      intro x y
      have hx_sum : emb x = ∑ s : S, (x s : ℂ) • emb (Pi.single s 1) := by
        ext r
        simp only [emb, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
          Pi.single_apply, smul_eq_mul]
        rw [Finset.sum_eq_single r]
        · simp
        · intro s _ hs; simp [hs.symm]
        · intro hr; exact (hr (Finset.mem_univ r)).elim
      have hy_sum : emb y = ∑ t : S, (y t : ℂ) • emb (Pi.single t 1) := by
        ext r
        simp only [emb, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
          Pi.single_apply, smul_eq_mul]
        rw [Finset.sum_eq_single r]
        · simp
        · intro t _ ht; simp [ht.symm]
        · intro hr; exact (hr (Finset.mem_univ r)).elim
      have hip_bilin : ip (emb x) (emb y) =
          ∑ s : S, ∑ t : S, ((x s * y t : ℝ) : ℂ) *
            ip (emb (Pi.single s 1)) (emb (Pi.single t 1)) := by
        rw [hx_sum, hy_sum]
        dsimp only [ip]
        simp only [map_sum, map_smul, smul_eq_mul, star_sum, star_mul', RCLike.star_def,
          Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum, Complex.ofReal_mul]
        conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hip_bilin]
      simp only [dotProduct, mulVec, X₀, Matrix.of_apply, Complex.re_sum,
        Complex.re_ofReal_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
    have hX₀_symm : X₀.IsSymm := by
      ext s t
      simp only [transpose_apply, X₀, Matrix.of_apply, ip, Complex.re_sum,
        RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hX₀_pos : X₀.PosDef := by
      refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hX₀_symm) fun x hx ↦ ?_
      rw [star_trivial, hX₀_quad x x]
      have hsum_eq : (ip (emb x) (emb x)).re = ∑ i : bset, ‖b.coord i (emb x)‖ ^ 2 := by
        simp only [ip, Complex.re_sum, RCLike.star_def, mul_comm (starRingEnd ℂ _),
          Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hsum_eq]
      have hne_repr : ∃ i : bset, b.coord i (emb x) ≠ 0 := by
        by_contra! hall
        have hemb0 : emb x = 0 := by
          have hsum0 : emb x = ∑ j : bset, b.coord j (emb x) • b j := by
            simp [Module.Basis.coord_apply]
          rw [hsum0]
          simp [hall]
        apply hx
        ext s
        have hs := congrFun hemb0 s
        simp only [Pi.zero_apply] at hs
        exact Complex.ofReal_eq_zero.mp hs
      obtain ⟨i₀, hi₀⟩ := hne_repr
      exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
        ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩
    have hX₀_eq : X₀ = Aᵀ * X₀ * A := by
      symm
      refine eq_of_isSymm_of_quad_eq ?_ hX₀_symm fun x ↦ ?_
      · rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hX₀_symm.eq,
          Matrix.mul_assoc]
      · have hconj : x ⬝ᵥ ((Aᵀ * X₀ * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (X₀ *ᵥ (A *ᵥ x)) := by
          rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
            dotProduct_mulVec x Aᵀ (X₀ *ᵥ (A *ᵥ x)), vecMul_transpose]
        have hembA : emb (A *ᵥ x) = Aℂ *ᵥ emb x := by
          ext s
          simp [emb, Aℂ, mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
        rw [hconj, hX₀_quad, hembA, hip_inv, ← hX₀_quad]
    let M : Matrix U U ℝ := Bᵀ * X₀ * B
    let C : ℝ := (∑ i : U, ∑ j : U, |M i j|) + 1
    have hC_pos : 0 < C := by positivity
    let ρ : ℝ := C⁻¹
    have hρ_pos : 0 < ρ := inv_pos.mpr hC_pos
    refine ⟨ρ • X₀, hX₀_pos.smul hρ_pos, ?_, ?_⟩
    · calc ρ • X₀ = ρ • (Aᵀ * X₀ * A) := by rw [← hX₀_eq]
        _ = Aᵀ * (ρ • X₀) * A := by simp
    · have hM_symm : M.IsSymm := by
        dsimp only [M]
        rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hX₀_symm.eq,
          Matrix.mul_assoc]
      have h1 : Bᵀ * (ρ • X₀) * B = ρ • M := by
        dsimp only [M]; simp
      have hsub_symm : ((1 : Matrix U U ℝ) - Bᵀ * (ρ • X₀) * B).IsSymm := by
        rw [h1]; exact isSymm_one.sub (hM_symm.smul ρ)
      refine posSemidef_of_isSymm_of_quad_nonneg hsub_symm fun u ↦ ?_
      rw [h1, sub_mulVec, one_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, sub_nonneg]
      have hquad_le : u ⬝ᵥ (M *ᵥ u) ≤ C * (u ⬝ᵥ u) := by
        have hterm : ∀ i j : U, u i * (M i j * u j) ≤ |M i j| * ((u i ^ 2 + u j ^ 2) / 2) := by
          intro i j
          have habs : u i * (M i j * u j) ≤ |M i j| * (|u i| * |u j|) := by
            calc u i * (M i j * u j) ≤ |u i * (M i j * u j)| := le_abs_self _
              _ = |M i j| * (|u i| * |u j|) := by rw [abs_mul, abs_mul]; ring
          have hamgm : |u i| * |u j| ≤ (u i ^ 2 + u j ^ 2) / 2 := by
            nlinarith [sq_nonneg (|u i| - |u j|), sq_abs (u i), sq_abs (u j)]
          exact habs.trans (mul_le_mul_of_nonneg_left hamgm (abs_nonneg _))
        have hsum1 : (∑ i : U, ∑ j : U, |M i j| * u i ^ 2) ≤
            (∑ i : U, ∑ j : U, |M i j|) * (u ⬝ᵥ u) := by
          simp_rw [← Finset.sum_mul, dotProduct, sq, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (f := fun a : U ↦ ∑ b : U, |M a b|)
              (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg _)
              (Finset.mem_univ i)) (mul_self_nonneg _)
        have hsum2 : (∑ i : U, ∑ j : U, |M i j| * u j ^ 2) ≤
            (∑ i : U, ∑ j : U, |M i j|) * (u ⬝ᵥ u) := by
          rw [Finset.sum_comm]
          simp_rw [← Finset.sum_mul, dotProduct, sq, Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hle : (∑ a : U, |M a j|) ≤ ∑ a : U, ∑ b : U, |M a b| :=
            Finset.sum_le_sum fun a _ ↦
              Finset.single_le_sum (f := fun b : U ↦ |M a b|)
                (fun b _ ↦ abs_nonneg _) (Finset.mem_univ j)
          exact mul_le_mul_of_nonneg_right hle (mul_self_nonneg _)
        have huu : 0 ≤ u ⬝ᵥ u := dotProduct_self_star_nonneg u
        calc u ⬝ᵥ (M *ᵥ u)
            = ∑ i : U, ∑ j : U, u i * (M i j * u j) := by
                simp only [dotProduct, mulVec, Finset.mul_sum]
          _ ≤ ∑ i : U, ∑ j : U, |M i j| * ((u i ^ 2 + u j ^ 2) / 2) :=
                Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
          _ = ((∑ i : U, ∑ j : U, |M i j| * u i ^ 2) +
                (∑ i : U, ∑ j : U, |M i j| * u j ^ 2)) / 2 := by
                simp only [mul_div_assoc', ← Finset.sum_div, mul_add, Finset.sum_add_distrib]
          _ ≤ ((∑ i : U, ∑ j : U, |M i j|) * (u ⬝ᵥ u) +
                (∑ i : U, ∑ j : U, |M i j|) * (u ⬝ᵥ u)) / 2 := by linarith
          _ = (∑ i : U, ∑ j : U, |M i j|) * (u ⬝ᵥ u) := by ring
          _ ≤ C * (u ⬝ᵥ u) := by dsimp only [C]; nlinarith
      calc ρ * (u ⬝ᵥ (M *ᵥ u)) ≤ ρ * (C * (u ⬝ᵥ u)) :=
            mul_le_mul_of_nonneg_left hquad_le hρ_pos.le
        _ = u ⬝ᵥ u := by dsimp only [ρ]; field_simp [hC_pos.ne']
  · have : IsEmpty S := not_nonempty_iff.mp hS
    refine ⟨0, PosDef.of_dotProduct_mulVec_pos isHermitian_zero fun x hx ↦ ?_,
      Subsingleton.elim _ _, ?_⟩
    · exact (hx (funext fun s ↦ (IsEmpty.false s).elim)).elim
    · have hB0 : Bᵀ * (0 : Matrix S S ℝ) * B = 0 := by simp
      rw [hB0, sub_zero]
      exact PosSemidef.one

/-- **Section III, Lemma 2** (part 2): if $X > 0$, $X = A^\top X A$,
$I - B^\top X B \ge 0$, and $F = B^\top X A$, then $G(z) + \frac{1}{2} I = F(zI - A)^{-1} B +
\frac{1}{2} I$ is positive real on $\{|z| \ge 1\} \setminus \mathrm{spec}(A)$. -/
theorem lemma2_positiveReal {S U : Type*} [Fintype S] [DecidableEq S] [DecidableEq U]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (X : Matrix S S ℝ) (F : Matrix U S ℝ)
    (hX : X.PosDef) (hXeq : X = Aᵀ * X * A)
    (hBXB : ((1 : Matrix U U ℝ) - Bᵀ * X * B).PosSemidef)
    (hF : F = Bᵀ * X * A) :
    IsPositiveRealShifted A B F := by
  rw [isPositiveRealShifted_def]
  intro z hz hz_spec
  dsimp only
  let Aℂ : Matrix S S ℂ := A.map Complex.ofRealHom
  let Bℂ : Matrix S U ℂ := B.map Complex.ofRealHom
  let Xℂ : Matrix S S ℂ := X.map Complex.ofRealHom
  let Fℂ : Matrix U S ℂ := F.map Complex.ofRealHom
  have hunit : IsUnit (z • (1 : Matrix S S ℂ) - Aℂ) :=
    isUnit_smul_one_sub_of_not_mem_spectrum hz_spec
  let R : Matrix S S ℂ := (z • (1 : Matrix S S ℂ) - Aℂ)⁻¹
  have hR_right : (z • (1 : Matrix S S ℂ) - Aℂ) * R = 1 :=
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hunit)
  have hRH_left : Rᴴ * (star z • (1 : Matrix S S ℂ) - Aℂᴴ) = 1 := by
    have htr := congrArg Matrix.conjTranspose hR_right
    simpa [conjTranspose_mul, conjTranspose_sub, conjTranspose_smul] using htr
  have hX_symm : Xᵀ = X := (isHermitian_iff_isSymm.mp hX.isHermitian).eq
  have hXℂ_eq : Aℂᴴ * Xℂ * Aℂ = Xℂ := by
    have hm := congrArg (fun M : Matrix S S ℝ ↦ M.map Complex.ofRealHom) hXeq
    simpa [Aℂ, Xℂ, map_ofReal_mul, map_ofReal_transpose, Matrix.mul_assoc] using hm.symm
  have hFℂ_eq : Fℂ = Bℂᴴ * Xℂ * Aℂ := by
    have hm := congrArg (fun M : Matrix U S ℝ ↦ M.map Complex.ofRealHom) hF
    simpa [Aℂ, Bℂ, Xℂ, Fℂ, map_ofReal_mul, map_ofReal_transpose, Matrix.mul_assoc] using hm
  have hFℂH_eq : Fℂᴴ = Aℂᴴ * Xℂ * Bℂ := by
    have htr : Fᵀ = Aᵀ * X * B := by
      rw [hF, transpose_mul, transpose_mul, transpose_transpose, hX_symm, Matrix.mul_assoc]
    have hm := congrArg (fun M : Matrix S U ℝ ↦ M.map Complex.ofRealHom) htr
    simpa [Aℂ, Bℂ, Xℂ, Fℂ, map_ofReal_mul, map_ofReal_transpose, Matrix.mul_assoc] using hm
  let G : Matrix U U ℂ := transferMatrix A B F z
  have hG : G = Fℂ * R * Bℂ := by simp [G, transferMatrix_def, Aℂ, Bℂ, Fℂ, R]
  let H : Matrix U U ℂ := G + ((1 / 2 : ℂ) • (1 : Matrix U U ℂ))
  have hHH : Hᴴ + H = Bℂᴴ * Rᴴ * Fℂᴴ + Fℂ * R * Bℂ + (1 : Matrix U U ℂ) := by
    dsimp only [H]
    rw [hG, conjTranspose_add, conjTranspose_smul, conjTranspose_one, conjTranspose_mul,
      conjTranspose_mul]
    have hhalf : star (1 / 2 : ℂ) • (1 : Matrix U U ℂ) + (1 / 2 : ℂ) • (1 : Matrix U U ℂ) =
        (1 : Matrix U U ℂ) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> norm_num
    calc Bℂᴴ * (Rᴴ * Fℂᴴ) + star (1 / 2 : ℂ) • (1 : Matrix U U ℂ) +
            (Fℂ * R * Bℂ + (1 / 2 : ℂ) • (1 : Matrix U U ℂ))
        = Bℂᴴ * Rᴴ * Fℂᴴ + Fℂ * R * Bℂ +
            (star (1 / 2 : ℂ) • (1 : Matrix U U ℂ) + (1 / 2 : ℂ) • (1 : Matrix U U ℂ)) := by
            simp only [Matrix.mul_assoc]; abel
      _ = Bℂᴴ * Rᴴ * Fℂᴴ + Fℂ * R * Bℂ + (1 : Matrix U U ℂ) := by rw [hhalf]
  let Z : Matrix S S ℂ := z • (1 : Matrix S S ℂ) - Aℂ
  let ZH : Matrix S S ℂ := star z • (1 : Matrix S S ℂ) - Aℂᴴ
  have hmid :
      Aℂᴴ * Xℂ * Z + ZH * Xℂ * Aℂ + ZH * Xℂ * Z = (star z * z - 1) • Xℂ := by
    simp only [Z, ZH, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, hXℂ_eq, sub_smul, one_smul, smul_sub,
      smul_smul, mul_comm z (star z)]
    abel
  have hres :
      Bℂᴴ * Rᴴ * (Aℂᴴ * Xℂ * Z + ZH * Xℂ * Aℂ + ZH * Xℂ * Z) * R * Bℂ =
        Bℂᴴ * Rᴴ * Fℂᴴ + Fℂ * R * Bℂ + Bℂᴴ * Xℂ * Bℂ := by
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
      Matrix.add_mul]
    have ht1 : Bℂᴴ * Rᴴ * (Aℂᴴ * Xℂ * Z) * R * Bℂ = Bℂᴴ * Rᴴ * Fℂᴴ := by
      calc Bℂᴴ * Rᴴ * (Aℂᴴ * Xℂ * Z) * R * Bℂ
          = Bℂᴴ * Rᴴ * (Aℂᴴ * Xℂ * (Z * R)) * Bℂ := by simp only [Matrix.mul_assoc]
        _ = Bℂᴴ * Rᴴ * (Aℂᴴ * Xℂ * Bℂ) := by
            rw [show Z * R = 1 from hR_right, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = Bℂᴴ * Rᴴ * Fℂᴴ := by rw [← hFℂH_eq]
    have ht2 : Bℂᴴ * Rᴴ * (ZH * Xℂ * Aℂ) * R * Bℂ = Fℂ * R * Bℂ := by
      calc Bℂᴴ * Rᴴ * (ZH * Xℂ * Aℂ) * R * Bℂ
          = Bℂᴴ * ((Rᴴ * ZH) * Xℂ * Aℂ) * R * Bℂ := by simp only [Matrix.mul_assoc]
        _ = (Bℂᴴ * Xℂ * Aℂ) * R * Bℂ := by
            rw [show Rᴴ * ZH = 1 from hRH_left, Matrix.one_mul]
            simp only [Matrix.mul_assoc]
        _ = Fℂ * R * Bℂ := by rw [← hFℂ_eq]
    have ht3 : Bℂᴴ * Rᴴ * (ZH * Xℂ * Z) * R * Bℂ = Bℂᴴ * Xℂ * Bℂ := by
      calc Bℂᴴ * Rᴴ * (ZH * Xℂ * Z) * R * Bℂ
          = Bℂᴴ * ((Rᴴ * ZH) * Xℂ * (Z * R)) * Bℂ := by simp only [Matrix.mul_assoc]
        _ = Bℂᴴ * Xℂ * Bℂ := by
            rw [show Rᴴ * ZH = 1 from hRH_left, Matrix.one_mul,
              show Z * R = 1 from hR_right, Matrix.mul_one]
    rw [ht1, ht2, ht3]
  have hdecomp : Hᴴ + H =
      ((1 : Matrix U U ℝ) - Bᵀ * X * B).map Complex.ofRealHom +
        ((‖z‖ ^ 2 - 1 : ℝ) : ℂ) • ((R * Bℂ)ᴴ * Xℂ * (R * Bℂ)) := by
    have hmap_sub :
        ((1 : Matrix U U ℝ) - Bᵀ * X * B).map Complex.ofRealHom =
          (1 : Matrix U U ℂ) - Bℂᴴ * Xℂ * Bℂ := by
      ext i j
      simp only [map_apply, Complex.ofRealHom_eq_coe, Matrix.sub_apply, Matrix.one_apply,
        Complex.ofReal_sub, Bℂ, Xℂ, Matrix.mul_apply, conjTranspose_apply, RCLike.star_def,
        Complex.conj_ofReal, Complex.ofReal_sum, Complex.ofReal_mul]
      split_ifs <;> simp
    have hnorm_id : (star z * z - 1 : ℂ) = ((‖z‖ ^ 2 - 1 : ℝ) : ℂ) := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    have hquad_term :
        (star z * z - 1) • ((R * Bℂ)ᴴ * Xℂ * (R * Bℂ)) =
          Bℂᴴ * Rᴴ * ((star z * z - 1) • Xℂ) * R * Bℂ := by
      rw [conjTranspose_mul]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [hmap_sub, ← hnorm_id, hquad_term, ← hmid, hres, hHH]
    abel
  change (Hᴴ + H).PosSemidef
  rw [hdecomp]
  refine (posSemidef_map_ofReal hBXB).add ?_
  have hz2 : 0 ≤ ‖z‖ ^ 2 - 1 := by nlinarith [norm_nonneg z]
  have hz2ℂ : (0 : ℂ) ≤ ((‖z‖ ^ 2 - 1 : ℝ) : ℂ) := by exact_mod_cast hz2
  exact ((posDef_map_ofReal hX).posSemidef.conjTranspose_mul_mul_same (R * Bℂ)).smul hz2ℂ

/-- **Section III, Lemma 2** (part 3): under Assumption (A), if $X > 0$,
$X = A^\top X A$, and $F = B^\top X A$, then the pair $(A, F)$ is observable. -/
theorem lemma2_observable {S U : Type*} [Fintype S] [DecidableEq S] [Fintype U]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (X : Matrix S S ℝ) (F : Matrix U S ℝ)
    (hA : AssumptionA A B) (hX : X.PosDef) (hXeq : X = Aᵀ * X * A)
    (hF : F = Bᵀ * X * A) :
    Matrix.IsObservable A F := by
  rw [Matrix.isObservable_real_iff_pbh]
  intro lam v hv_ne hAv hFv
  let Aℂ : Matrix S S ℂ := A.map Complex.ofRealHom
  let Bℂ : Matrix S U ℂ := B.map Complex.ofRealHom
  let Xℂ : Matrix S S ℂ := X.map Complex.ofRealHom
  let Fℂ : Matrix U S ℂ := F.map Complex.ofRealHom
  have hAv' : Aℂ *ᵥ v = lam • v := hAv
  have hFv' : Fℂ *ᵥ v = 0 := hFv
  have hlam_spec : lam ∈ spectrum ℂ Aℂ :=
    mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, hAv'⟩
  have hlam_norm : ‖lam‖ = 1 := hA.1 lam hlam_spec
  have hlam_ne : lam ≠ 0 := fun h0 ↦ by simp [h0] at hlam_norm
  have hFℂ_eq : Fℂ = Bℂᴴ * Xℂ * Aℂ := by
    have hm := congrArg (fun M : Matrix U S ℝ ↦ M.map Complex.ofRealHom) hF
    simpa [Aℂ, Bℂ, Xℂ, Fℂ, map_ofReal_mul, map_ofReal_transpose, Matrix.mul_assoc] using hm
  have hXℂ_eq : Aℂᴴ * Xℂ * Aℂ = Xℂ := by
    have hm := congrArg (fun M : Matrix S S ℝ ↦ M.map Complex.ofRealHom) hXeq
    simpa [Aℂ, Xℂ, map_ofReal_mul, map_ofReal_transpose, Matrix.mul_assoc] using hm.symm
  let y : S → ℂ := Xℂ *ᵥ v
  have hBy : Bℂᴴ *ᵥ y = 0 := by
    have h1 : lam • (Bℂᴴ *ᵥ y) = 0 := by
      calc lam • (Bℂᴴ *ᵥ y)
          = Bℂᴴ *ᵥ (Xℂ *ᵥ (lam • v)) := by simp [y, mulVec_smul]
        _ = Bℂᴴ *ᵥ (Xℂ *ᵥ (Aℂ *ᵥ v)) := by rw [← hAv']
        _ = Fℂ *ᵥ v := by rw [hFℂ_eq, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
        _ = 0 := hFv'
    exact (smul_eq_zero.mp h1).resolve_left hlam_ne
  have hAy : Aℂᴴ *ᵥ y = lam⁻¹ • y := by
    have h1 : lam • (Aℂᴴ *ᵥ y) = y := by
      calc lam • (Aℂᴴ *ᵥ y)
          = Aℂᴴ *ᵥ (Xℂ *ᵥ (lam • v)) := by simp [y, mulVec_smul]
        _ = Aℂᴴ *ᵥ (Xℂ *ᵥ (Aℂ *ᵥ v)) := by rw [← hAv']
        _ = (Aℂᴴ * Xℂ * Aℂ) *ᵥ v := by
              rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
        _ = y := by rw [hXℂ_eq]
    calc Aℂᴴ *ᵥ y = (lam⁻¹ * lam) • (Aℂᴴ *ᵥ y) := by rw [inv_mul_cancel₀ hlam_ne, one_smul]
      _ = lam⁻¹ • (lam • (Aℂᴴ *ᵥ y)) := mul_smul _ _ _
      _ = lam⁻¹ • y := by rw [h1]
  have hy_ne : y ≠ 0 := by
    intro hy0
    exact hv_ne ((posDef_map_ofReal hX).mulVec_injective (by simpa [y] using hy0))
  have hstary_ne : star y ≠ 0 := fun h0 ↦ hy_ne (star_eq_zero.mp h0)
  have hAty : (Aᵀ.map Complex.ofRealHom) *ᵥ (star y) = (star lam⁻¹) • (star y) := by
    have hconj : star (Aℂᴴ *ᵥ y) = (Aᵀ.map Complex.ofRealHom) *ᵥ (star y) := by
      ext i
      simp [Aℂ, mulVec, dotProduct, star_sum, star_mul']
    rw [← hconj, hAy, star_smul]
  have hBty : (Bᵀ.map Complex.ofRealHom) *ᵥ (star y) = 0 := by
    have hconj : star (Bℂᴴ *ᵥ y) = (Bᵀ.map Complex.ofRealHom) *ᵥ (star y) := by
      ext i
      simp [Bℂ, mulVec, dotProduct, star_sum, star_mul']
    rw [← hconj, hBy, star_zero]
  exact Matrix.isControllable_real_iff_pbh.mp hA.2 (star lam⁻¹) (star y) hstary_ne hAty hBty

/-- **Section III, Lemma 2** (part 4): under Assumption (A), if $X > 0$,
$X = A^\top X A$, $I - B^\top X B \ge 0$, and $F = B^\top X A$, then the closed-loop state matrix
$A - BF$ is Schur stable. -/
theorem lemma2_schurStable {S U : Type*} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (X : Matrix S S ℝ) (F : Matrix U S ℝ)
    (hA : AssumptionA A B) (hX : X.PosDef) (hXeq : X = Aᵀ * X * A)
    (hBXB : ((1 : Matrix U U ℝ) - Bᵀ * X * B).PosSemidef)
    (hF : F = Bᵀ * X * A) :
    Matrix.IsSchurStable (A - B * F) := by
  have hX_symm : Xᵀ = X := (isHermitian_iff_isSymm.mp hX.isHermitian).eq
  have hFt : Aᵀ * X * B = Fᵀ := by
    rw [hF, transpose_mul, transpose_mul, transpose_transpose, hX_symm, Matrix.mul_assoc]
  have hstein_eq :
      steinLinearMap (A - B * F) X - Fᵀ * F = Fᵀ * ((1 : Matrix U U ℝ) - Bᵀ * X * B) * F := by
    rw [steinLinearMap_apply, transpose_sub, transpose_mul, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub]
    have h1 : Aᵀ * X * A = X := hXeq.symm
    have h2 : Aᵀ * X * (B * F) = Fᵀ * F := by
      calc Aᵀ * X * (B * F) = (Aᵀ * X * B) * F := by simp only [Matrix.mul_assoc]
        _ = Fᵀ * F := by rw [hFt]
    have h3 : Fᵀ * Bᵀ * X * A = Fᵀ * F := by
      calc Fᵀ * Bᵀ * X * A = Fᵀ * (Bᵀ * X * A) := by simp only [Matrix.mul_assoc]
        _ = Fᵀ * F := by rw [← hF]
    have h4 : Fᵀ * Bᵀ * X * (B * F) = Fᵀ * (Bᵀ * X * B) * F := by
      simp only [Matrix.mul_assoc]
    rw [h1, h2, h3, h4, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    abel
  have hstein_psd : (steinLinearMap (A - B * F) X - Fᵀ * F).PosSemidef := by
    rw [hstein_eq, ← conjTranspose_eq_transpose_of_trivial]
    exact hBXB.conjTranspose_mul_mul_same F
  have hobs_cl : Matrix.IsObservable (A - B * F) F := by
    rw [sub_eq_add_neg, ← Matrix.neg_mul]
    exact (Matrix.isObservable_add_mul_iff (-B)).mpr
      (lemma2_observable A B X F hA hX hXeq hF)
  exact Matrix.isSchurStable_of_posSemidef_steinLinearMap_sub_of_isDetectable
    hX.posSemidef hstein_psd hobs_cl.isDetectable

end Lemma2

/-! ### Section III, Lemma 3: Bounded realness and exact $\mathcal{H}_\infty$ norm -/

section Lemma3

private lemma isUnit_closedLoop_resolvent_of_one_le_norm {S U : Type*} [Fintype S] [DecidableEq S]
    [Fintype U]
    {A : Matrix S S ℝ} {B : Matrix S U ℝ} {F : Matrix U S ℝ}
    (hcl : Matrix.IsSchurStable (A - B * F)) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    IsUnit (z • (1 : Matrix S S ℂ) - (A - B * F).map Complex.ofRealHom) := by
  refine isUnit_smul_one_sub_of_not_mem_spectrum fun hz_spec ↦ ?_
  have hlt := Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hcl z hz_spec
  linarith

private lemma closedLoop_transfer_posSemidef_of_not_mem_spectrum {S U : Type*}
    [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (X : Matrix S S ℝ) (F : Matrix U S ℝ)
    (hA : AssumptionA A B) (hX : X.PosDef) (hXeq : X = Aᵀ * X * A)
    (hBXB : ((1 : Matrix U U ℝ) - Bᵀ * X * B).PosSemidef)
    (hF : F = Bᵀ * X * A) {z : ℂ} (hz : 1 ≤ ‖z‖)
    (hz_spec : z ∉ spectrum ℂ (A.map Complex.ofRealHom)) :
    (((1 : Matrix U U ℂ)) -
      (transferMatrix (A - B * F) B F z)ᴴ * transferMatrix (A - B * F) B F z).PosSemidef := by
  let Aℂ : Matrix S S ℂ := A.map Complex.ofRealHom
  let Bℂ : Matrix S U ℂ := B.map Complex.ofRealHom
  let Fℂ : Matrix U S ℂ := F.map Complex.ofRealHom
  let Aclℂ : Matrix S S ℂ := (A - B * F).map Complex.ofRealHom
  have hAclℂ : Aclℂ = Aℂ - Bℂ * Fℂ := by
    ext i j
    simp [Aclℂ, Aℂ, Bℂ, Fℂ, Matrix.mul_apply]
  have hunit_open : IsUnit (z • (1 : Matrix S S ℂ) - Aℂ) :=
    isUnit_smul_one_sub_of_not_mem_spectrum hz_spec
  have hcl_stab : Matrix.IsSchurStable (A - B * F) :=
    lemma2_schurStable A B X F hA hX hXeq hBXB hF
  have hunit_cl : IsUnit (z • (1 : Matrix S S ℂ) - Aclℂ) :=
    isUnit_closedLoop_resolvent_of_one_le_norm hcl_stab hz
  let R₀ : Matrix S S ℂ := (z • (1 : Matrix S S ℂ) - Aℂ)⁻¹
  let R₁ : Matrix S S ℂ := (z • (1 : Matrix S S ℂ) - Aclℂ)⁻¹
  have hR₀_right : (z • (1 : Matrix S S ℂ) - Aℂ) * R₀ = 1 :=
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hunit_open)
  have hR₁_left : R₁ * (z • (1 : Matrix S S ℂ) - Aclℂ) = 1 :=
    Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hunit_cl)
  let G : Matrix U U ℂ := transferMatrix A B F z
  let T : Matrix U U ℂ := transferMatrix (A - B * F) B F z
  have hG : G = Fℂ * R₀ * Bℂ := by simp [G, transferMatrix_def, Aℂ, Bℂ, Fℂ, R₀]
  have hT : T = Fℂ * R₁ * Bℂ := by simp [T, transferMatrix_def, Aclℂ, Bℂ, Fℂ, R₁]
  have hTG : T * ((1 : Matrix U U ℂ) + G) = G := by
    have hdiff : (z • (1 : Matrix S S ℂ) - Aclℂ) - (z • (1 : Matrix S S ℂ) - Aℂ) = Bℂ * Fℂ := by
      rw [hAclℂ]; abel
    have h1 : Fℂ * R₁ * ((z • (1 : Matrix S S ℂ) - Aclℂ) - (z • (1 : Matrix S S ℂ) - Aℂ)) *
        R₀ * Bℂ = G - T := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]
      have hl : Fℂ * R₁ * (z • (1 : Matrix S S ℂ) - Aclℂ) * R₀ * Bℂ = G := by
        calc Fℂ * R₁ * (z • (1 : Matrix S S ℂ) - Aclℂ) * R₀ * Bℂ
            = Fℂ * (R₁ * (z • (1 : Matrix S S ℂ) - Aclℂ)) * R₀ * Bℂ := by
                simp only [Matrix.mul_assoc]
          _ = G := by simp [hR₁_left, hG]
      have hr : Fℂ * R₁ * (z • (1 : Matrix S S ℂ) - Aℂ) * R₀ * Bℂ = T := by
        calc Fℂ * R₁ * (z • (1 : Matrix S S ℂ) - Aℂ) * R₀ * Bℂ
            = Fℂ * R₁ * ((z • (1 : Matrix S S ℂ) - Aℂ) * R₀) * Bℂ := by
                simp only [Matrix.mul_assoc]
          _ = T := by simp [hR₀_right, hT]
      rw [hl, hr]
    have h2 : Fℂ * R₁ * (Bℂ * Fℂ) * R₀ * Bℂ = T * G := by
      rw [hT, hG]; simp only [Matrix.mul_assoc]
    rw [hdiff, h2] at h1
    rw [Matrix.mul_add, Matrix.mul_one, h1]
    abel
  have hPR := (isPositiveRealShifted_def A B F).mp
    (lemma2_positiveReal A B X F hX hXeq hBXB hF) z hz hz_spec
  let H : Matrix U U ℂ := G + ((1 / 2 : ℂ) • (1 : Matrix U U ℂ))
  have hHH : Hᴴ + H = Gᴴ + G + (1 : Matrix U U ℂ) := by
    dsimp only [H]
    rw [conjTranspose_add, conjTranspose_smul, conjTranspose_one]
    have hhalf : star (1 / 2 : ℂ) • (1 : Matrix U U ℂ) + (1 / 2 : ℂ) • (1 : Matrix U U ℂ) =
        (1 : Matrix U U ℂ) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> norm_num
    calc Gᴴ + star (1 / 2 : ℂ) • (1 : Matrix U U ℂ) + (G + (1 / 2 : ℂ) • (1 : Matrix U U ℂ))
        = Gᴴ + G + (star (1 / 2 : ℂ) • (1 : Matrix U U ℂ) +
            (1 / 2 : ℂ) • (1 : Matrix U U ℂ)) := by abel
      _ = Gᴴ + G + (1 : Matrix U U ℂ) := by rw [hhalf]
  let M : Matrix U U ℂ := (1 : Matrix U U ℂ) + G
  have hM_unit : IsUnit M := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    refine (injective_iff_map_eq_zero M.mulVecLin).mpr fun u hu ↦ ?_
    change M *ᵥ u = 0 at hu
    have hGu : G *ᵥ u = -u := by
      have hsum : u + G *ᵥ u = 0 := by simpa [M, add_mulVec, one_mulVec] using hu
      exact eq_neg_of_add_eq_zero_right hsum
    have hquad_PR : 0 ≤ star u ⬝ᵥ ((Hᴴ + H) *ᵥ u) := hPR.dotProduct_mulVec_nonneg u
    have hquad_id : star u ⬝ᵥ ((Hᴴ + H) *ᵥ u) = -(star u ⬝ᵥ u) := by
      rw [hHH, add_mulVec, add_mulVec, one_mulVec, dotProduct_add, dotProduct_add,
        dotProduct_mulVec, vecMul_conjTranspose, star_star, hGu, star_neg, neg_dotProduct,
        dotProduct_neg]
      abel
    rw [hquad_id] at hquad_PR
    have hu_nonneg : 0 ≤ star u ⬝ᵥ u := by
      rw [dotProduct_comm]
      exact dotProduct_self_star_nonneg u
    have hu_zero : star u ⬝ᵥ u = 0 := le_antisymm (neg_nonneg.mp hquad_PR) hu_nonneg
    exact dotProduct_self_star_eq_zero.mp (by rwa [dotProduct_comm] at hu_zero)
  let Minv : Matrix U U ℂ := M⁻¹
  have hMinv_right : M * Minv = 1 :=
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hM_unit)
  have hMinvH_left : Minvᴴ * Mᴴ = 1 := by
    have htr := congrArg Matrix.conjTranspose hMinv_right
    simpa [conjTranspose_mul] using htr
  have hM_quad : Mᴴ * M - (T * M)ᴴ * (T * M) = Hᴴ + H := by
    rw [hTG, hHH]
    dsimp only [M]
    rw [conjTranspose_add, conjTranspose_one, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
    abel
  have hconj : Minvᴴ * (Mᴴ * M - (T * M)ᴴ * (T * M)) * Minv =
      (1 : Matrix U U ℂ) - Tᴴ * T := by
    rw [Matrix.mul_sub, Matrix.sub_mul, conjTranspose_mul]
    have ht1 : Minvᴴ * (Mᴴ * M) * Minv = 1 := by
      calc Minvᴴ * (Mᴴ * M) * Minv = (Minvᴴ * Mᴴ) * (M * Minv) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hMinvH_left, hMinv_right, Matrix.mul_one]
    have ht2 : Minvᴴ * (Mᴴ * Tᴴ * (T * M)) * Minv = Tᴴ * T := by
      calc Minvᴴ * (Mᴴ * Tᴴ * (T * M)) * Minv
          = (Minvᴴ * Mᴴ) * Tᴴ * T * (M * Minv) := by simp only [Matrix.mul_assoc]
        _ = Tᴴ * T := by rw [hMinvH_left, hMinv_right, Matrix.one_mul, Matrix.mul_one]
    rw [ht1, ht2]
  rw [← hconj, hM_quad]
  exact hPR.conjTranspose_mul_mul_same Minv

/-- **Section III, Lemma 3** (Eq. (11), bounded-real part): under
Assumption (A) and Lemma 2, $T_F(z) = F(zI - A + BF)^{-1} B$ is bounded real with gain bound
$\gamma = 1$, i.e. $A - BF$ is Schur stable and $T_F(z)^* T_F(z) \le I$ for all $|z| \ge 1$. -/
theorem lemma3_boundedReal {S U : Type*} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (X : Matrix S S ℝ) (F : Matrix U S ℝ)
    (hA : AssumptionA A B) (hX : X.PosDef) (hXeq : X = Aᵀ * X * A)
    (hBXB : ((1 : Matrix U U ℝ) - Bᵀ * X * B).PosSemidef)
    (hF : F = Bᵀ * X * A) :
    IsBoundedRealBy (A - B * F) B F 1 := by
  rw [isBoundedRealBy_def]
  have hcl_stab : Matrix.IsSchurStable (A - B * F) :=
    lemma2_schurStable A B X F hA hX hXeq hBXB hF
  have h1_id : ((1 : ℝ) : ℂ) ^ 2 • (1 : Matrix U U ℂ) = 1 := by simp
  refine ⟨hcl_stab, zero_lt_one, fun z hz ↦ ?_⟩
  rw [h1_id]
  by_cases hz_spec : z ∈ spectrum ℂ (A.map Complex.ofRealHom)
  · let f : ℝ → Matrix U U ℂ := fun r ↦
      (1 : Matrix U U ℂ) -
        (transferMatrix (A - B * F) B F ((r : ℂ) * z))ᴴ *
          transferMatrix (A - B * F) B F ((r : ℂ) * z)
    have hcont_T : ContinuousAt (transferMatrix (A - B * F) B F) z := by
      have hunit := isUnit_closedLoop_resolvent_of_one_le_norm hcl_stab hz
      have hinv := continuousAt_smul_one_sub_inv ((A - B * F).map Complex.ofRealHom) hunit
      have hmul := continuousAt_const_matrix_mul_const
        (F.map Complex.ofRealHom) (B.map Complex.ofRealHom) hinv
      have heq : transferMatrix (A - B * F) B F = fun w : ℂ ↦
          F.map Complex.ofRealHom * (w • (1 : Matrix S S ℂ) -
            (A - B * F).map Complex.ofRealHom)⁻¹ * B.map Complex.ofRealHom := by
        ext w; simp [transferMatrix_def]
      rwa [heq]
    have hcont_f : ContinuousAt f 1 := by
      have hray : ContinuousAt (fun r : ℝ ↦ (r : ℂ) * z) 1 :=
        (Complex.continuous_ofReal.continuousAt).mul continuousAt_const
      have hcont_Tz : ContinuousAt (transferMatrix (A - B * F) B F) ((1 : ℂ) * z) := by
        simpa using hcont_T
      have hT_comp : ContinuousAt (fun r : ℝ ↦ transferMatrix (A - B * F) B F ((r : ℂ) * z)) 1 :=
        ContinuousAt.comp (g := transferMatrix (A - B * F) B F) (f := fun r : ℝ ↦ (r : ℂ) * z)
          hcont_Tz hray
      have hTH : ContinuousAt
          (fun r : ℝ ↦ (transferMatrix (A - B * F) B F ((r : ℂ) * z))ᴴ) 1 :=
        continuous_id.matrix_conjTranspose.continuousAt.comp hT_comp
      exact continuousAt_const.sub (hTH.mul hT_comp)
    have hlim : Tendsto f (𝓝[>] 1) (𝓝 (f 1)) :=
      hcont_f.continuousWithinAt.tendsto
    have hf1 : f 1 = (1 : Matrix U U ℂ) -
        (transferMatrix (A - B * F) B F z)ᴴ * transferMatrix (A - B * F) B F z := by
      simp [f]
    rw [← hf1]
    refine isClosed_setOfPred_posSemidef.mem_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
    have hrz_norm : 1 < ‖(r : ℂ) * z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      nlinarith
    have hrz_spec : (r : ℂ) * z ∉ spectrum ℂ (A.map Complex.ofRealHom) := by
      intro hmem
      have h1 := hA.1 ((r : ℂ) * z) hmem
      linarith
    exact closedLoop_transfer_posSemidef_of_not_mem_spectrum A B X F hA hX hXeq hBXB hF
      hrz_norm.le hrz_spec
  · exact closedLoop_transfer_posSemidef_of_not_mem_spectrum A B X F hA hX hXeq hBXB hF hz hz_spec

/-- **Section III, Lemma 3** ($\mathcal{H}_\infty$ norm equality): under
Assumption (A), Lemma 2, and nonemptiness of the state space, $\|T_F\|_{\mathcal{H}_\infty} = 1$. -/
theorem lemma3_hinf_norm_eq_one {S U : Type*} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] [Nonempty S]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (X : Matrix S S ℝ) (F : Matrix U S ℝ)
    (hA : AssumptionA A B) (hX : X.PosDef) (hXeq : X = Aᵀ * X * A)
    (hBXB : ((1 : Matrix U U ℝ) - Bᵀ * X * B).PosSemidef)
    (hF : F = Bᵀ * X * A) :
    hinfNorm (A - B * F) B F = 1 := by
  rw [hinfNorm_def]
  let E : Set ℝ :=
    { r : ℝ | ∃ z : ℂ, 1 < ‖z‖ ∧ r = maxSingularValue (transferMatrix (A - B * F) B F z) }
  have hbr := (isBoundedRealBy_def (A - B * F) B F 1).mp
    (lemma3_boundedReal A B X F hA hX hXeq hBXB hF)
  have h1_id : ((1 : ℝ) : ℂ) ^ 2 • (1 : Matrix U U ℂ) = 1 := by simp
  have hE_bdd : BddAbove E := by
    refine ⟨1, ?_⟩
    rintro r ⟨z, hz, rfl⟩
    have hpsd := hbr.2.2 z hz.le
    rw [h1_id] at hpsd
    exact maxSingularValue_le_one_of_posSemidef hpsd
  have hE_nonempty : E.Nonempty :=
    ⟨maxSingularValue (transferMatrix (A - B * F) B F 2), 2, by norm_num, rfl⟩
  refine le_antisymm (csSup_le hE_nonempty fun r ⟨z, hz, hr⟩ ↦ ?_) ?_
  · rw [hr]
    have hpsd := hbr.2.2 z hz.le
    rw [h1_id] at hpsd
    exact maxSingularValue_le_one_of_posSemidef hpsd
  · let Aℂ : Matrix S S ℂ := A.map Complex.ofRealHom
    let Bℂ : Matrix S U ℂ := B.map Complex.ofRealHom
    let Fℂ : Matrix U S ℂ := F.map Complex.ofRealHom
    let Aclℂ : Matrix S S ℂ := (A - B * F).map Complex.ofRealHom
    obtain ⟨lam, hlam_eig⟩ := Module.End.exists_eigenvalue (Matrix.toLin' Aℂ)
    obtain ⟨v₀, hv₀_eig⟩ := hlam_eig.exists_hasEigenvector
    have hlam_spec : lam ∈ spectrum ℂ Aℂ :=
      mem_spectrum_iff_exists_mulVec_eq_smul.mpr
        ⟨v₀, hv₀_eig.2, by simpa using hv₀_eig.apply_eq_smul⟩
    have hlam_norm : ‖lam‖ = 1 := hA.1 lam hlam_spec
    have hlam_spec_tr : lam ∈ spectrum ℂ (Aᵀ.map Complex.ofRealHom) := by
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hlam_spec ⊢
      intro hu
      apply hlam_spec
      have htr : (lam • (1 : Matrix S S ℂ) - Aℂ)ᵀ =
          lam • (1 : Matrix S S ℂ) - (Aᵀ.map Complex.ofRealHom) := by
        ext i j; simp [Aℂ, Matrix.one_apply, eq_comm]
      rw [isUnit_iff_isUnit_det] at hu ⊢
      rwa [← Matrix.det_transpose, htr]
    obtain ⟨y, hy_ne, hAty⟩ :=
      mem_spectrum_iff_exists_mulVec_eq_smul.mp hlam_spec_tr
    have hBy_ne : (Bᵀ.map Complex.ofRealHom) *ᵥ y ≠ 0 :=
      Matrix.isControllable_real_iff_pbh.mp hA.2 lam y hy_ne hAty
    have hyA : y ᵥ* Aℂ = lam • y := by
      have htr : (Aᵀ.map Complex.ofRealHom) = Aℂᵀ := by ext i j; simp [Aℂ]
      rwa [htr, mulVec_transpose] at hAty
    let uRow : U → ℂ := y ᵥ* Bℂ
    have huRow_ne : uRow ≠ 0 := by
      have htr : (Bᵀ.map Complex.ofRealHom) = Bℂᵀ := by ext i j; simp [Bℂ]
      rwa [htr, mulVec_transpose] at hBy_ne
    have hunit_cl : IsUnit (lam • (1 : Matrix S S ℂ) - Aclℂ) :=
      isUnit_closedLoop_resolvent_of_one_le_norm hbr.1 hlam_norm.ge
    let R₁ : Matrix S S ℂ := (lam • (1 : Matrix S S ℂ) - Aclℂ)⁻¹
    have hR₁_right : (lam • (1 : Matrix S S ℂ) - Aclℂ) * R₁ = 1 :=
      Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hunit_cl)
    have hy_cl : y ᵥ* (lam • (1 : Matrix S S ℂ) - Aclℂ) = uRow ᵥ* Fℂ := by
      have hAclℂ : Aclℂ = Aℂ - Bℂ * Fℂ := by
        ext i j; simp [Aclℂ, Aℂ, Bℂ, Fℂ, Matrix.mul_apply]
      rw [hAclℂ, sub_sub_eq_add_sub, ← sub_add_eq_add_sub, vecMul_add, vecMul_sub,
        vecMul_smul, vecMul_one, hyA, sub_self, zero_add, vecMul_vecMul]
    have huRow_fixed : uRow ᵥ* transferMatrix (A - B * F) B F lam = uRow := by
      rw [transferMatrix_def]
      change uRow ᵥ* (Fℂ * R₁ * Bℂ) = uRow
      calc uRow ᵥ* (Fℂ * R₁ * Bℂ)
          = ((uRow ᵥ* Fℂ) ᵥ* R₁) ᵥ* Bℂ := by simp [vecMul_vecMul, Matrix.mul_assoc]
        _ = ((y ᵥ* (lam • (1 : Matrix S S ℂ) - Aclℂ)) ᵥ* R₁) ᵥ* Bℂ := by rw [← hy_cl]
        _ = (y ᵥ* ((lam • (1 : Matrix S S ℂ) - Aclℂ) * R₁)) ᵥ* Bℂ := by
            simp only [vecMul_vecMul, Matrix.mul_assoc]
        _ = uRow := by rw [hR₁_right, vecMul_one]
    have hT_ge_one : 1 ≤ maxSingularValue (transferMatrix (A - B * F) B F lam) := by
      open scoped Matrix.Norms.L2Operator in
      let Tlam := transferMatrix (A - B * F) B F lam
      have hnorm_eq : maxSingularValue Tlam = ‖Tlamᴴ‖ := by
        rw [Matrix.l2_opNorm_conjTranspose, maxSingularValue_def, Matrix.l2_opNorm_def]
        rfl
      rw [hnorm_eq, ← Matrix.l2_opNorm_toEuclideanCLM]
      let w : EuclideanSpace ℂ U := WithLp.toLp 2 (star uRow)
      have hw_ne : w ≠ 0 := by
        intro hw0
        apply huRow_ne
        have hstar0 : star uRow = 0 := congrArg WithLp.ofLp hw0
        exact star_eq_zero.mp hstar0
      have hw_eig : Matrix.toEuclideanCLM (n := U) (𝕜 := ℂ) Tlamᴴ w = w := by
        ext i
        have hconj := congrFun (congrArg star huRow_fixed) i
        simpa [w, Tlam, mulVec, vecMul, dotProduct, star_sum, star_mul', mul_comm] using hconj
      have hle := (Matrix.toEuclideanCLM (n := U) (𝕜 := ℂ) Tlamᴴ).le_opNorm w
      rw [hw_eig] at hle
      exact le_of_mul_le_mul_right (by simpa using hle) (norm_pos_iff.mpr hw_ne)
    let seq : ℕ → ℂ := fun n ↦ ((1 + 1 / (n + 1 : ℝ) : ℝ) : ℂ) * lam
    have hseq_gt : ∀ n : ℕ, 1 < ‖seq n‖ := by
      intro n
      dsimp only [seq]
      have hpos : (0 : ℝ) < 1 + 1 / (n + 1 : ℝ) := by positivity
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le, hlam_norm, mul_one]
      have hfrac : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      linarith
    have hseq_tendsto : Tendsto seq atTop (𝓝 lam) := by
      have hr : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n + 1 : ℝ)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa [seq] using ((Complex.continuous_ofReal.tendsto 1).comp hr).mul_const lam
    have hcont_msv :
        ContinuousAt (fun w : ℂ ↦ maxSingularValue (transferMatrix (A - B * F) B F w)) lam := by
      open scoped Matrix.Norms.L2Operator in
      have heq : (fun w : ℂ ↦ maxSingularValue (transferMatrix (A - B * F) B F w)) =
          fun w : ℂ ↦ ‖transferMatrix (A - B * F) B F w‖ := by
        ext w; rw [maxSingularValue_def, Matrix.l2_opNorm_def]; rfl
      rw [heq]
      have hinv := continuousAt_smul_one_sub_inv Aclℂ hunit_cl
      have hT_cont : ContinuousAt (transferMatrix (A - B * F) B F) lam := by
        have hmul := continuousAt_const_matrix_mul_const Fℂ Bℂ hinv
        have heqT : transferMatrix (A - B * F) B F =
            fun w : ℂ ↦ Fℂ * (w • (1 : Matrix S S ℂ) - Aclℂ)⁻¹ * Bℂ := by
          ext w; simp [transferMatrix_def, Aclℂ, Bℂ, Fℂ]
        rwa [heqT]
      exact hT_cont.norm
    have hmsv_tendsto :
        Tendsto (fun n : ℕ ↦ maxSingularValue (transferMatrix (A - B * F) B F (seq n)))
          atTop (𝓝 (maxSingularValue (transferMatrix (A - B * F) B F lam))) :=
      hcont_msv.tendsto.comp hseq_tendsto
    have hle_sSup : maxSingularValue (transferMatrix (A - B * F) B F lam) ≤ sSup E :=
      le_of_tendsto hmsv_tendsto (Eventually.of_forall fun n ↦
        le_csSup hE_bdd ⟨seq n, hseq_gt n, rfl⟩)
    exact hT_ge_one.trans hle_sSup

end Lemma3

/-! ### Section III, Remark 4: Uniform connectedness from weak uniform observability -/

section Remark4

private lemma reducedA_pow {V_red S : Type*} [Fintype V_red] [DecidableEq V_red]
    [Fintype S] [DecidableEq S] (A : Matrix S S ℝ) (k : ℕ) :
    (reducedA (V_red := V_red) A) ^ k = (1 : Matrix V_red V_red ℝ) ⊗ₖ (A ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, one_kronecker_one]
  | succ k ih =>
    rw [pow_succ, ih, reducedA_def, ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← pow_succ]

/-- **Section III, Remark 4**: under Assumptions (A) and (L) and Lemma 2, weak
uniform observability of $\{\widehat{\mathcal{L}}_m(k)\widehat{F}, \widehat{A}\}$ implies that
the time-varying digraph sequence $\mathcal{L}(k)$ is uniformly connected. -/
theorem remark4_uniformlyConnected_of_weaklyUniformlyObservable
    {V V_red S U : Type*} [Fintype V] [DecidableEq V] [Fintype V_red] [DecidableEq V_red]
    [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U] [Nonempty S]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (X : Matrix S S ℝ) (F : Matrix U S ℝ)
    (L : ℕ → Matrix V V ℝ) (μ μBar : ℝ)
    (hA : AssumptionA A B) (hL : AssumptionL L μ μBar)
    (hX : X.PosDef) (hXeq : X = Aᵀ * X * A)
    (hF : F = Bᵀ * X * A)
    (frame : OrthogonalConsensusFrame V V_red)
    (hobs : IsWeaklyUniformlyObservable A F (fun k ↦ reducedLaplacian frame (L k))) :
    IsUniformlyConnected L := by
  rw [isWeaklyUniformlyObservable_def] at hobs
  obtain ⟨To, _, hGram⟩ := hobs
  rw [isUniformlyConnected_def]
  refine ⟨To + 1, Nat.succ_pos To, fun k₀ w hw_sum hw_avg ↦ ?_⟩
  rw [assumptionL_def] at hL
  obtain ⟨hμ_pos, hμ_lt, _, hL_psd⟩ := hL
  have hμBar_pos : 0 < μBar := hμ_pos.trans hμ_lt
  have hsum_L : ∑ i ∈ Finset.range (To + 1), L (k₀ + i) *ᵥ w = 0 := by
    rw [avgLaplacian_def, smul_mulVec] at hw_avg
    have hne : (((To + 1 : ℕ) : ℝ))⁻¹ ≠ 0 := by positivity
    have hsmul0 := (smul_eq_zero.mp hw_avg).resolve_left hne
    rwa [sum_mulVec] at hsmul0
  have hquad_zero : ∀ i ∈ Finset.range (To + 1), w ⬝ᵥ (L (k₀ + i) *ᵥ w) = 0 := by
    have hsum_quad : ∑ i ∈ Finset.range (To + 1), w ⬝ᵥ (L (k₀ + i) *ᵥ w) = 0 := by
      rw [← dotProduct_sum, hsum_L, dotProduct_zero]
    rw [Finset.sum_eq_zero_iff_of_nonneg] at hsum_quad
    · exact hsum_quad
    · intro i _
      have hpsd := (hL_psd (k₀ + i)).dotProduct_mulVec_nonneg w
      rw [star_trivial, sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add, smul_mulVec,
        dotProduct_smul, smul_eq_mul] at hpsd
      have htr : w ⬝ᵥ ((L (k₀ + i))ᵀ *ᵥ w) = w ⬝ᵥ (L (k₀ + i) *ᵥ w) := by
        rw [dotProduct_comm, mulVec_transpose, dotProduct_mulVec]
      have hsq : 0 ≤ w ⬝ᵥ (((L (k₀ + i))ᵀ * L (k₀ + i)) *ᵥ w) := by
        rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
        exact dotProduct_self_star_nonneg _
      rw [htr] at hpsd
      nlinarith
  have hLk_w : ∀ k ∈ Finset.Icc k₀ (k₀ + To), L k *ᵥ w = 0 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hi : k - k₀ ∈ Finset.range (To + 1) := Finset.mem_range.mpr (by omega)
    have hki : k₀ + (k - k₀) = k := Nat.add_sub_of_le hk.1
    have hq0 : w ⬝ᵥ (L k *ᵥ w) = 0 := hki ▸ hquad_zero (k - k₀) hi
    have hpsd := (hL_psd k).dotProduct_mulVec_nonneg w
    rw [star_trivial, sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add, smul_mulVec,
      dotProduct_smul, smul_eq_mul] at hpsd
    have htr : w ⬝ᵥ ((L k)ᵀ *ᵥ w) = w ⬝ᵥ (L k *ᵥ w) := by
      rw [dotProduct_comm, mulVec_transpose, dotProduct_mulVec]
    have hsq : w ⬝ᵥ (((L k)ᵀ * L k) *ᵥ w) = (L k *ᵥ w) ⬝ᵥ (L k *ᵥ w) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    rw [htr, hq0, hsq] at hpsd
    have hdot_le : (L k *ᵥ w) ⬝ᵥ (L k *ᵥ w) ≤ 0 := by nlinarith
    have hdot_nonneg : 0 ≤ (L k *ᵥ w) ⬝ᵥ (L k *ᵥ w) := dotProduct_self_star_nonneg _
    exact dotProduct_self_eq_zero.mp (le_antisymm hdot_le hdot_nonneg)
  let wHat : V_red → ℝ := frame.vHatᵀ *ᵥ w
  have hw_decomp : w = frame.vHat *ᵥ wHat := by
    have h1 := congrArg (fun M : Matrix V V ℝ ↦ M *ᵥ w) frame.outer_add_outer_eq_one
    rw [one_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at h1
    have hv1_w : (Matrix.replicateCol (Fin 1) frame.v₁)ᵀ *ᵥ w = 0 := by
      ext z
      fin_cases z
      simp only [mulVec, dotProduct, transpose_apply, replicateCol_apply, frame.v₁_eq,
        Pi.zero_apply, ← Finset.mul_sum, hw_sum, mul_zero]
    rw [hv1_w, mulVec_zero, zero_add] at h1
    exact h1.symm
  have hLHat_wHat : ∀ k ∈ Finset.Icc k₀ (k₀ + To), reducedLaplacian frame (L k) *ᵥ wHat = 0 := by
    intro k hk
    rw [reducedLaplacian_def, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, ← hw_decomp,
      hLk_w k hk, mulVec_zero]
  have hF_ne : F ≠ 0 := by
    intro hF0
    have hobsF := lemma2_observable A B X F hA hX hXeq hF
    rw [hF0, Matrix.isObservable_iff_forall_eq_zero] at hobsF
    obtain ⟨s₀⟩ := ‹Nonempty S›
    have he0 : (Pi.single s₀ (1 : ℝ) : S → ℝ) = 0 :=
      hobsF (Pi.single s₀ (1 : ℝ)) fun k ↦ by ext i; simp
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun he0 s₀)
  obtain ⟨u₀, s₁, hFu₀s₁⟩ : ∃ (u₀ : U) (s₁ : S), F u₀ s₁ ≠ 0 := by
    by_contra! hall
    exact hF_ne (Matrix.ext hall)
  let e₁ : S → ℝ := Pi.single s₁ 1
  let z₀ : V_red × S → ℝ := fun p ↦ wHat p.1 * e₁ p.2
  have hGram_zero :
      z₀ ⬝ᵥ (obsGramian A F (fun k ↦ reducedLaplacian frame (L k)) k₀ To *ᵥ z₀) = 0 := by
    rw [obsGramian_def, sum_mulVec, dotProduct_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hstep :
        reducedLaplacianM (U := U) (reducedLaplacian frame (L k)) *ᵥ
          (reducedF (V_red := V_red) F *ᵥ ((reducedA (V_red := V_red) A ^ k) *ᵥ z₀)) = 0 := by
      rw [reducedA_pow, reducedF_def, reducedLaplacianM_def, mulVec_mulVec, mulVec_mulVec,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one,
        Matrix.one_mul]
      ext ⟨r, u⟩
      have hr0 := congrFun (hLHat_wHat k hk) r
      simp only [mulVec, dotProduct, kronecker_apply, Fintype.sum_prod_type, Pi.zero_apply] at hr0 ⊢
      calc (∑ r' : V_red, ∑ s' : S,
            reducedLaplacian frame (L k) r r' * (F * A ^ k) u s' * (wHat r' * e₁ s'))
          = (∑ r' : V_red, reducedLaplacian frame (L k) r r' * wHat r') *
              (∑ s' : S, (F * A ^ k) u s' * e₁ s') := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun r' _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s' _ ↦ by ring
        _ = 0 := by rw [hr0, zero_mul]
    have hterm :
        z₀ ⬝ᵥ ((((reducedA (V_red := V_red) A)ᵀ ^ k) * (reducedF (V_red := V_red) F)ᵀ *
          (reducedLaplacianM (U := U) (reducedLaplacian frame (L k)))ᵀ *
          reducedLaplacianM (U := U) (reducedLaplacian frame (L k)) *
          reducedF (V_red := V_red) F * (reducedA (V_red := V_red) A ^ k)) *ᵥ z₀) = 0 := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hstep, mulVec_zero, dotProduct_zero]
    exact hterm
  have hz₀_zero : z₀ = 0 := by
    have hGv : obsGramian A F (fun k ↦ reducedLaplacian frame (L k)) k₀ To *ᵥ z₀ = 0 :=
      (hGram k₀).posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using hGram_zero)
    exact (hGram k₀).mulVec_injective (by simpa using hGv)
  have hwHat_zero : wHat = 0 := by
    ext r
    have hr := congrFun hz₀_zero (r, s₁)
    simpa [z₀, e₁] using hr
  rw [hw_decomp, hwHat_zero, mulVec_zero]

end Remark4

end Papers.arxiv_1710_03398
