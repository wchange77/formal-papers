module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Achleitner, Anton Arnold, Ansgar
   Jüngel, "Hypocoercivity for Linear ODEs and Strong Stability for Runge--Kutta Methods",
   arXiv:2310.19758, https://arxiv.org/abs/2310.19758. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19758.ShortTimeDecayExpansion

import PaperLib.Analysis.Matrix.HilbertCholesky
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Short-Time Decay Rate of Hypocoercive Linear ODEs

This module formalizes Proposition 1 (`\label{prop:ODE-short}`, equation `\eqref{short-t-decay}`)
of Achleitner, Arnold, and Jüngel (`arXiv:2310.19758`): for a semi-dissipative matrix
$\mathbf{L} \in \mathbb{C}^{n \times n}$ ($n \ge 1$), asymptotic stability (equivalently, finite
hypocoercivity index $m_{HC}(\mathbf{L}) \in \mathbb{N}_0$) holds if and only if the Euclidean
propagator norm satisfies
$$\|e^{t\mathbf{L}}\|_2 = 1 - c t^a + \mathcal{O}(t^{a+1}) \qquad (t \in [0, \varepsilon))$$
for some $a, c, \varepsilon > 0$, in which case necessarily $a = 2 m_{HC}(\mathbf{L}) + 1$.

## Main declarations

* `shortTimeBound_of_hasHCIndex`
* `prop_ode_short`

## Source correspondence

* `RK-kreta_arXiv.tex` (`\section{Hypocoercive ODEs}`):
  - `\label{prop:ODE-short}`, `\eqref{short-t-decay}` -> `shortTimeBound_of_hasHCIndex`,
    `prop_ode_short`
-/

public section

namespace Papers.arxiv_2310_19758

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Kernel Filtration, Hilbert Positivity, and General (`m ≥ 1`) Case -/

section GeneralHCIndexCase

private lemma ker_hermitianPart_pow_aux {n : ℕ} (L : Matrix (Fin n) (Fin n) ℂ) (r : ℕ)
    (v : Fin n → ℂ) :
    ((∀ j ≤ r, Matrix.hermitianPart L *ᵥ (L ^ j *ᵥ v) = 0) ↔
      (∀ j ≤ r, Matrix.hermitianPart L *ᵥ ((skewPart L)ᴴ ^ j *ᵥ v) = 0)) ∧
    ((∀ j ≤ r, Matrix.hermitianPart L *ᵥ ((skewPart L)ᴴ ^ j *ᵥ v) = 0) →
      ∀ j ≤ r, L ^ j *ᵥ v = (-1 : ℂ) ^ j • ((skewPart L)ᴴ ^ j *ᵥ v)) := by
  induction r with
  | zero =>
    refine ⟨⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩, fun _ j hj ↦ ?_⟩
    · obtain rfl := Nat.eq_zero_of_le_zero hj; simpa using h 0 le_rfl
    · obtain rfl := Nat.eq_zero_of_le_zero hj; simpa using h 0 le_rfl
    · obtain rfl := Nat.eq_zero_of_le_zero hj; simp
  | succ r ih =>
    have hstep :
        (∀ j ≤ r, Matrix.hermitianPart L *ᵥ ((skewPart L)ᴴ ^ j *ᵥ v) = 0) →
          L ^ (r + 1) *ᵥ v = (-1 : ℂ) ^ (r + 1) • ((skewPart L)ᴴ ^ (r + 1) *ᵥ v) := by
      intro hR
      have hr := ih.2 hR r le_rfl
      have hLh : Matrix.hermitianPart L *ᵥ ((skewPart L)ᴴ ^ r *ᵥ v) = 0 := hR r le_rfl
      have hLs :
          skewPart L *ᵥ ((skewPart L)ᴴ ^ r *ᵥ v) =
            -((skewPart L)ᴴ ^ (r + 1) *ᵥ v) := by
        have hskew : skewPart L = -(skewPart L)ᴴ := by
          rw [skewPart_conjTranspose, neg_neg]
        rw [pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.neg_mulVec, ← hskew]
      calc L ^ (r + 1) *ᵥ v = L *ᵥ (L ^ r *ᵥ v) := by rw [pow_succ', ← Matrix.mulVec_mulVec]
        _ = L *ᵥ ((-1 : ℂ) ^ r • ((skewPart L)ᴴ ^ r *ᵥ v)) := by rw [hr]
        _ = (-1 : ℂ) ^ r • (L *ᵥ ((skewPart L)ᴴ ^ r *ᵥ v)) := Matrix.mulVec_smul _ _ _
        _ = (-1 : ℂ) ^ r •
              ((Matrix.hermitianPart L + skewPart L) *ᵥ ((skewPart L)ᴴ ^ r *ᵥ v)) := by
          rw [hermitianPart_add_skewPart]
        _ = (-1 : ℂ) ^ r • (-((skewPart L)ᴴ ^ (r + 1) *ᵥ v)) := by
          rw [Matrix.add_mulVec, hLh, zero_add, hLs]
        _ = (-1 : ℂ) ^ (r + 1) • ((skewPart L)ᴴ ^ (r + 1) *ᵥ v) := by
          rw [smul_neg, ← neg_smul, neg_eq_neg_one_mul, ← pow_succ']
    have hvec :
        (∀ j ≤ r + 1, Matrix.hermitianPart L *ᵥ ((skewPart L)ᴴ ^ j *ᵥ v) = 0) →
          ∀ j ≤ r + 1, L ^ j *ᵥ v = (-1 : ℂ) ^ j • ((skewPart L)ᴴ ^ j *ᵥ v) := by
      intro hR j hj
      rcases Nat.of_le_succ hj with hjr | rfl
      · exact ih.2 (fun i hi ↦ hR i (Nat.le_succ_of_le hi)) j hjr
      · exact hstep (fun i hi ↦ hR i (Nat.le_succ_of_le hi))
    refine ⟨⟨fun hL j hj ↦ ?_, fun hR j hj ↦ ?_⟩, hvec⟩
    · have hRr : ∀ i ≤ r, Matrix.hermitianPart L *ᵥ ((skewPart L)ᴴ ^ i *ᵥ v) = 0 :=
        (ih.1).mp (fun i hi ↦ hL i (Nat.le_succ_of_le hi))
      rcases Nat.of_le_succ hj with hjr | rfl
      · exact hRr j hjr
      · have h0 : Matrix.hermitianPart L *ᵥ (L ^ (r + 1) *ᵥ v) = 0 := hL (r + 1) le_rfl
        rw [hstep hRr, Matrix.mulVec_smul, smul_eq_zero] at h0
        exact h0.resolve_left (pow_ne_zero _ (by norm_num))
    · rw [hvec hR j hj, Matrix.mulVec_smul, hR j hj, smul_zero]

private lemma ker_hermitianPart_pow_iff {n : ℕ} (L : Matrix (Fin n) (Fin n) ℂ) (r : ℕ)
    (v : Fin n → ℂ) :
    (∀ j ≤ r, Matrix.hermitianPart L *ᵥ (L ^ j *ᵥ v) = 0) ↔
      (∀ j ≤ r, Matrix.hermitianPart L *ᵥ ((skewPart L)ᴴ ^ j *ᵥ v) = 0) :=
  (ker_hermitianPart_pow_aux L r v).1

private noncomputable def hilbertWeight (m : ℕ) (a b : Fin (m + 1)) : ℝ :=
  (2 : ℝ) / ((2 * m + 1 - (a.1 + b.1)).factorial : ℝ) *
    ((2 * m - (a.1 + b.1)).choose (m - a.1) : ℝ)

private lemma hilbertWeight_eq_hilbertMatrix (m : ℕ) (a b : Fin (m + 1)) :
    hilbertWeight m a b =
      (2 : ℝ) * ((1 : ℝ) / ((m - a.1).factorial : ℝ)) *
        Matrix.hilbertMatrix ℝ (m + 1) a.rev b.rev *
        ((1 : ℝ) / ((m - b.1).factorial : ℝ)) := by
  unfold hilbertWeight
  have ha : a.1 ≤ m := Nat.lt_succ_iff.mp a.2
  have hb : b.1 ≤ m := Nat.lt_succ_iff.mp b.2
  have hle : m - a.1 ≤ 2 * m - (a.1 + b.1) := by omega
  have hsub : 2 * m - (a.1 + b.1) - (m - a.1) = m - b.1 := by omega
  have hsucc : 2 * m + 1 - (a.1 + b.1) = (2 * m - (a.1 + b.1)) + 1 := by omega
  have hch := Nat.choose_mul_factorial_mul_factorial hle
  rw [hsub] at hch
  have hch_r :
      (((2 * m - (a.1 + b.1)).choose (m - a.1) : ℝ) *
        ((m - a.1).factorial : ℝ) * ((m - b.1).factorial : ℝ)) =
      ((2 * m - (a.1 + b.1)).factorial : ℝ) := by exact_mod_cast hch
  have hfac_succ :
      ((2 * m + 1 - (a.1 + b.1)).factorial : ℝ) =
        ((2 * m + 1 - (a.1 + b.1) : ℕ) : ℝ) * ((2 * m - (a.1 + b.1)).factorial : ℝ) := by
    rw [hsucc, Nat.factorial_succ]; push_cast; ring
  simp only [Matrix.hilbertMatrix_apply, Fin.val_rev]
  have hdenom :
      (((m + 1 - (a.1 + 1) : ℕ) : ℝ) + ((m + 1 - (b.1 + 1) : ℕ) : ℝ) + 1) =
        ((2 * m + 1 - (a.1 + b.1) : ℕ) : ℝ) := by
    have : (m + 1 - (a.1 + 1)) + (m + 1 - (b.1 + 1)) + 1 = 2 * m + 1 - (a.1 + b.1) := by omega
    exact_mod_cast this
  rw [hdenom, hfac_succ, ← hch_r]
  have h1 : ((2 * m + 1 - (a.1 + b.1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : ((m - a.1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3 : ((m - b.1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h4 : (((2 * m - (a.1 + b.1)).choose (m - a.1) : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hle))
  field_simp

private lemma hilbertWeight_posDef (m : ℕ) : (Matrix.of (hilbertWeight m)).PosDef := by
  let d : Fin (m + 1) → ℝ := fun a ↦ (1 : ℝ) / ((m - a.1).factorial : ℝ)
  have hd_ne : ∀ a, d a ≠ 0 := fun a ↦
    one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  let Hrev : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    (Matrix.hilbertMatrix ℝ (m + 1)).submatrix Fin.revPerm Fin.revPerm
  have hHrev : Hrev.PosDef :=
    (Matrix.posDef_hilbertMatrix (m + 1)).submatrix Fin.revPerm.injective
  have heq :
      Matrix.of (hilbertWeight m) =
        (2 : ℝ) • ((Matrix.diagonal d)ᴴ * Hrev * Matrix.diagonal d) := by
    ext a b
    simp only [Matrix.of_apply, hilbertWeight_eq_hilbertMatrix, Matrix.smul_apply,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal, star_trivial,
      Hrev, Matrix.submatrix_apply, Fin.revPerm_apply, smul_eq_mul, d]
    ring
  rw [heq]
  have hinj : Function.Injective (Matrix.diagonal d).mulVec := fun x y hxy ↦ by
    ext a; have ha := congrFun hxy a; simp only [Matrix.mulVec_diagonal] at ha
    exact mul_left_cancel₀ (hd_ne a) ha
  exact (hHrev.conjTranspose_mul_mul_same hinj).smul (by norm_num : (0 : ℝ) < 2)

private lemma hilbertWeighted_nonneg_and_eq_zero_imp {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosSemidef) (m : ℕ)
    (z : Fin (m + 1) → (Fin n → ℂ)) :
    0 ≤ ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
          hilbertWeight m a b * (star (z a) ⬝ᵥ (M *ᵥ z b)).re ∧
      ((∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
          hilbertWeight m a b * (star (z a) ⬝ᵥ (M *ᵥ z b)).re = 0) →
        ∀ a : Fin (m + 1), M *ᵥ z a = 0) := by
  let H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of (hilbertWeight m)
  have hH : H.PosDef := hilbertWeight_posDef m
  have hC : ∀ y : Fin (m + 1) → ℂ,
      0 ≤ ∑ a : Fin (m + 1), ∑ b : Fin (m + 1), hilbertWeight m a b * (star (y a) * y b).re ∧
        ((∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
            hilbertWeight m a b * (star (y a) * y b).re = 0) → y = 0) := by
    intro y
    let yr : Fin (m + 1) → ℝ := fun a ↦ (y a).re
    let yi : Fin (m + 1) → ℝ := fun a ↦ (y a).im
    have hdecomp :
        (∑ a : Fin (m + 1), ∑ b : Fin (m + 1), hilbertWeight m a b * (star (y a) * y b).re) =
          (yr ⬝ᵥ (H *ᵥ yr)) + (yi ⬝ᵥ (H *ᵥ yi)) := by
      simp only [dotProduct, Matrix.mulVec, H, Matrix.of_apply, Finset.mul_sum,
        ← Finset.sum_add_distrib, Complex.star_def, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, yr, yi]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_; ring
    rw [hdecomp]
    have hyr_nn := hH.posSemidef.dotProduct_mulVec_nonneg yr
    have hyi_nn := hH.posSemidef.dotProduct_mulVec_nonneg yi
    simp only [star_trivial] at hyr_nn hyi_nn
    refine ⟨add_nonneg hyr_nn hyi_nn, fun h0 ↦ ?_⟩
    have hr0 : yr = 0 := by
      by_contra hne
      have hpos := hH.dotProduct_mulVec_pos hne; simp only [star_trivial] at hpos; linarith
    have hi0 : yi = 0 := by
      by_contra hne
      have hpos := hH.dotProduct_mulVec_pos hne; simp only [star_trivial] at hpos; linarith
    ext a; exact Complex.ext (congrFun hr0 a) (congrFun hi0 a)
  let U : Matrix (Fin n) (Fin n) ℂ := Matrix.IsHermitian.eigenvectorUnitary hM.isHermitian
  let ev : Fin n → ℝ := Matrix.IsHermitian.eigenvalues hM.isHermitian
  have hspec : M = U * Matrix.diagonal (fun i ↦ (ev i : ℂ)) * Uᴴ := by
    simpa [U, ev, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hM.isHermitian.spectral_theorem
  let y : Fin n → Fin (m + 1) → ℂ := fun i a ↦ (Uᴴ *ᵥ z a) i
  have hdot : ∀ a b : Fin (m + 1),
      (star (z a) ⬝ᵥ (M *ᵥ z b)).re = ∑ i : Fin n, ev i * (star (y i a) * y i b).re := by
    intro a b
    have h1 : star (z a) ⬝ᵥ (M *ᵥ z b) =
        ∑ i : Fin n, (ev i : ℂ) * (star (y i a) * y i b) := by
      have hstar : star (z a) ᵥ* U = star (Uᴴ *ᵥ z a) := by
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hstar]
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, y]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [h1, Complex.re_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp
  have htotal :
      (∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
          hilbertWeight m a b * (star (z a) ⬝ᵥ (M *ᵥ z b)).re) =
        ∑ i : Fin n, ev i *
          (∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
            hilbertWeight m a b * (star (y i a) * y i b).re) := by
    simp_rw [hdot, Finset.mul_sum]
    conv_lhs => enter [2, a]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ by ring
  rw [htotal]
  have hterm_nn : ∀ i : Fin n,
      0 ≤ ev i *
        (∑ a : Fin (m + 1), ∑ b : Fin (m + 1), hilbertWeight m a b * (star (y i a) * y i b).re) :=
    fun i ↦ mul_nonneg (hM.eigenvalues_nonneg i) (hC (y i)).1
  refine ⟨Finset.sum_nonneg fun i _ ↦ hterm_nn i, fun h0 a ↦ ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hterm_nn i)] at h0
  have hdiag : Matrix.diagonal (fun i ↦ (ev i : ℂ)) *ᵥ (Uᴴ *ᵥ z a) = 0 := by
    ext i; simp only [Matrix.mulVec_diagonal, Pi.zero_apply]
    rcases mul_eq_zero.mp (h0 i (Finset.mem_univ i)) with hev0 | hyi0
    · simp [hev0]
    · have hy0 := congrFun ((hC (y i)).2 hyi0) a; simp [y, hy0]
  rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdiag, Matrix.mulVec_zero]

private def hcFiltration {n : ℕ} (L : Matrix (Fin n) (Fin n) ℂ) (m k : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (Fin n)) :=
  if k < m then
    { carrier := {x | ∀ j ≤ m - 1 - k, Matrix.hermitianPart L *ᵥ (L ^ j *ᵥ WithLp.ofLp x) = 0}
      zero_mem' := fun j _ ↦ by simp
      add_mem' := fun {a b} ha hb j hj ↦ by
        have ha' : ∀ j ≤ m - 1 - k, Matrix.hermitianPart L *ᵥ (L ^ j *ᵥ WithLp.ofLp a) = 0 := ha
        have hb' : ∀ j ≤ m - 1 - k, Matrix.hermitianPart L *ᵥ (L ^ j *ᵥ WithLp.ofLp b) = 0 := hb
        rw [WithLp.ofLp_add, Matrix.mulVec_add, Matrix.mulVec_add, ha' j hj, hb' j hj, add_zero]
      smul_mem' := fun c {x} ha j hj ↦ by
        have ha' : ∀ j ≤ m - 1 - k, Matrix.hermitianPart L *ᵥ (L ^ j *ᵥ WithLp.ofLp x) = 0 := ha
        rw [WithLp.ofLp_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, ha' j hj, smul_zero] }
  else ⊤

private lemma hcFiltration_mono {n : ℕ} (L : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) :
    Monotone (hcFiltration L m) := by
  intro k₁ k₂ hk; dsimp only [hcFiltration]
  split_ifs with h1 h2 h2
  · intro x hx j hj; exact hx j (by omega)
  · exact le_top
  · omega
  · exact le_rfl

private noncomputable def hcSliceProj {n : ℕ} (L : Matrix (Fin n) (Fin n) ℂ) (m : ℕ)
    (a : Fin (m + 1)) : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  if a.1 = 0 then (hcFiltration L m 0).starProjection
  else (hcFiltration L m a.1).starProjection - (hcFiltration L m (a.1 - 1)).starProjection

private lemma sum_hcSliceProj {n : ℕ} (L : Matrix (Fin n) (Fin n) ℂ) (m : ℕ)
    (x : EuclideanSpace ℂ (Fin n)) :
    (∑ a : Fin (m + 1), hcSliceProj L m a x) = x := by
  let f : ℕ → EuclideanSpace ℂ (Fin n) := fun k ↦
    if k = 0 then (hcFiltration L m 0).starProjection x
    else (hcFiltration L m k).starProjection x - (hcFiltration L m (k - 1)).starProjection x
  have heq : (∑ a : Fin (m + 1), hcSliceProj L m a x) = ∑ a : Fin (m + 1), f a.1 :=
    Finset.sum_congr rfl fun a _ ↦ by dsimp only [hcSliceProj, f]; split_ifs <;> rfl
  rw [heq, Fin.sum_univ_eq_sum_range f, Finset.sum_range_succ']
  simp only [f, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
  rw [Finset.sum_range_sub (fun k ↦ (hcFiltration L m k).starProjection x), sub_add_cancel]
  have htop : hcFiltration L m m = ⊤ := by simp [hcFiltration]
  rw [htop, Submodule.starProjection_top, ContinuousLinearMap.id_apply]

private lemma hcSliceProj_mem_filtration {n : ℕ} (L : Matrix (Fin n) (Fin n) ℂ) (m : ℕ)
    (a : Fin (m + 1)) (x : EuclideanSpace ℂ (Fin n)) :
    hcSliceProj L m a x ∈ hcFiltration L m a.1 := by
  dsimp only [hcSliceProj]
  split_ifs with h0
  · rw [h0, Submodule.starProjection_apply]
    exact ((hcFiltration L m 0).orthogonalProjectionOnto x).2
  · rw [sub_apply, Submodule.starProjection_apply, Submodule.starProjection_apply]
    exact Submodule.sub_mem _ ((hcFiltration L m a.1).orthogonalProjectionOnto x).2
      (hcFiltration_mono L m (Nat.sub_le a.1 1)
        ((hcFiltration L m (a.1 - 1)).orthogonalProjectionOnto x).2)

private lemma hcSliceProj_mem_orthogonal {n : ℕ} (L : Matrix (Fin n) (Fin n) ℂ) (m : ℕ)
    (a : Fin (m + 1)) (ha : 0 < a.1) (x : EuclideanSpace ℂ (Fin n)) :
    hcSliceProj L m a x ∈ Submodule.orthogonal (hcFiltration L m (a.1 - 1)) := by
  dsimp only [hcSliceProj]; rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (Nat.ne_of_gt ha))]
  let y := (hcFiltration L m a.1).starProjection x
  have hproj_eq :
      (hcFiltration L m (a.1 - 1)).starProjection x =
        (hcFiltration L m (a.1 - 1)).starProjection y := by
    symm
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun z hz ↦ ?_
    · rw [Submodule.starProjection_apply]
      exact ((hcFiltration L m (a.1 - 1)).orthogonalProjectionOnto x).2
    · have hz_a : z ∈ hcFiltration L m a.1 := hcFiltration_mono L m (Nat.sub_le a.1 1) hz
      have h0 : inner ℂ z (x - y) = 0 :=
        Submodule.inner_right_of_mem_orthogonal hz_a
          (Submodule.sub_starProjection_mem_orthogonal (K := hcFiltration L m a.1) x)
      have h02 : inner ℂ z (x - (hcFiltration L m (a.1 - 1)).starProjection x) = 0 :=
        Submodule.inner_right_of_mem_orthogonal hz
          (Submodule.sub_starProjection_mem_orthogonal (K := hcFiltration L m (a.1 - 1)) x)
      rw [inner_sub_right, sub_eq_zero] at h0 h02
      have hzy : inner ℂ z (y - (hcFiltration L m (a.1 - 1)).starProjection x) = 0 := by
        rw [inner_sub_right, sub_eq_zero]; exact h0.symm.trans h02
      rw [← inner_conj_symm, hzy, map_zero]
  rw [sub_apply, hproj_eq]
  exact Submodule.sub_starProjection_mem_orthogonal y

private lemma norm_sq_sum_of_pairwise_inner_zero {n : ℕ} {ι : Type*} [Fintype ι]
    (u : ι → EuclideanSpace ℂ (Fin n)) (horth : ∀ a b, a ≠ b → inner ℂ (u a) (u b) = 0) :
    ‖∑ a : ι, u a‖ ^ 2 = ∑ a : ι, ‖u a‖ ^ 2 := by
  classical
  have hinner : inner ℂ (∑ a : ι, u a) (∑ b : ι, u b) = ∑ a : ι, inner ℂ (u a) (u a) := by
    rw [sum_inner]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single a]
    · intro b _ hba; exact horth a b hba.symm
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hre := congrArg Complex.re hinner
  simpa [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), Complex.re_sum, ← Complex.ofReal_pow] using hre

private lemma hexp_scaled_bound {n : ℕ} {L : Matrix (Fin n) (Fin n) ℂ} (_hL : IsSemiDissipative L)
    (m : ℕ) (horth_P : ∀ (a b : Fin (m + 1)) (x y : EuclideanSpace ℂ (Fin n)),
      a ≠ b → inner ℂ (hcSliceProj L m a x) (hcSliceProj L m b y) = 0)
    {C_R : ℝ} (hCR_nonneg : 0 ≤ C_R) (hexp : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u : Fin n → ℂ,
      |(star u ⬝ᵥ u).re -
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • L)) (WithLp.toLp 2 u)‖ ^ 2 -
        ∑ ℓ ∈ Finset.Icc 1 (2 * m + 1),
          t ^ ℓ * (star u ⬝ᵥ (decayCoeff L ℓ *ᵥ u)).re| ≤
        C_R * t ^ (2 * m + 2) * (star u ⬝ᵥ u).re) :
    let E := EuclideanSpace ℂ (Fin n)
    let P := hcSliceProj L m
    let W : Fin (m + 1) → Submodule ℂ E := fun a ↦ LinearMap.range (P a).toLinearMap
    let HW := PiLp 2 (fun _ : Fin (m + 1) ↦ E)
    let inW : HW → Prop := fun w ↦ ∀ a : Fin (m + 1), w a ∈ W a
    let q₀ : HW → ℝ := fun w ↦
      ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
        (star (WithLp.ofLp (w a)) ⬝ᵥ
          (decayCoeff L (2 * m + 1 - (a.1 + b.1)) *ᵥ WithLp.ofLp (w b))).re
    let C_tot : ℝ := C_R * (m + 1 : ℝ) + ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
      ∑ ℓ ∈ (Finset.Icc 1 (2 * m + 1)).filter (fun ℓ ↦ 2 * m + 2 ≤ a.1 + b.1 + ℓ),
        ‖decayCoeff L ℓ‖
    ∀ (t : ℝ) (_ : t ∈ Set.Icc (0 : ℝ) 1) (w : HW), inW w →
      let x : E := ∑ a : Fin (m + 1), ((t ^ a.1 : ℝ) : ℂ) • w a
      |((star (WithLp.ofLp x) ⬝ᵥ WithLp.ofLp x).re -
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • L)) x‖ ^ 2) -
        t ^ (2 * m + 1) * q₀ w| ≤ C_tot * t ^ (2 * m + 2) * ‖w‖ ^ 2 := by
  intro E P W HW inW q₀ C_tot t ht w hwin x
  let V := hcFiltration L m
  have hw_mem : ∀ a : Fin (m + 1), w a ∈ V a.1 := fun a ↦ by
    obtain ⟨y, hy⟩ := hwin a; rw [← hy]; exact hcSliceProj_mem_filtration L m a y
  have hx_norm_le : (star (WithLp.ofLp x) ⬝ᵥ WithLp.ofLp x).re ≤ (m + 1 : ℝ) * ‖w‖ ^ 2 := by
    rw [← norm_sq_toLp_eq_re_dotProduct, norm_sq_sum_of_pairwise_inner_zero _ (fun a b hab ↦ by
      obtain ⟨xa, hxa⟩ := hwin a; obtain ⟨xb, hxb⟩ := hwin b
      dsimp only [P] at hxa hxb
      rw [inner_smul_left, inner_smul_right, ← hxa, ← hxb]
      have horth0 : inner ℂ ((P a).toLinearMap xa) ((P b).toLinearMap xb) = 0 :=
        horth_P a b xa xb hab
      rw [horth0, mul_zero, mul_zero])]
    calc
      ∑ a : Fin (m + 1), ‖((t ^ a.1 : ℝ) : ℂ) • w a‖ ^ 2 ≤
          ∑ a : Fin (m + 1), ‖w a‖ ^ 2 := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg ht.1 _), mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _)
          (pow_le_one₀ (pow_nonneg ht.1 _) (pow_le_one₀ ht.1 ht.2))
      _ = ‖w‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]
      _ ≤ (m + 1 : ℝ) * ‖w‖ ^ 2 := by nlinarith [sq_nonneg ‖w‖]
  have hrem := hexp t ht (WithLp.ofLp x)
  have hx_ofLp : WithLp.ofLp x =
      ∑ a : Fin (m + 1), ((t ^ a.1 : ℝ) : ℂ) • WithLp.ofLp (w a) := by
    dsimp only [x]
    induction (Finset.univ : Finset (Fin (m + 1))) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, WithLp.ofLp_add, WithLp.ofLp_smul, ih]
  have hsum_expand :
      (∑ ℓ ∈ Finset.Icc 1 (2 * m + 1),
        t ^ ℓ * (star (WithLp.ofLp x) ⬝ᵥ (decayCoeff L ℓ *ᵥ WithLp.ofLp x)).re) =
      t ^ (2 * m + 1) * q₀ w +
        ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
          ∑ ℓ ∈ (Finset.Icc 1 (2 * m + 1)).filter (fun ℓ ↦ 2 * m + 2 ≤ a.1 + b.1 + ℓ),
            t ^ (a.1 + b.1 + ℓ) *
              (star (WithLp.ofLp (w a)) ⬝ᵥ (decayCoeff L ℓ *ᵥ WithLp.ofLp (w b))).re := by
    have hbilin : ∀ ℓ : ℕ,
        t ^ ℓ * (star (WithLp.ofLp x) ⬝ᵥ (decayCoeff L ℓ *ᵥ WithLp.ofLp x)).re =
          ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
            t ^ (a.1 + b.1 + ℓ) *
              (star (WithLp.ofLp (w a)) ⬝ᵥ (decayCoeff L ℓ *ᵥ WithLp.ofLp (w b))).re := by
      intro ℓ
      rw [hx_ofLp, star_sum, sum_dotProduct, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Matrix.mulVec_sum, dotProduct_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct,
        Complex.star_def, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul]
      have hmul :
          ((t ^ b.1 : ℝ) : ℂ) * (((t ^ a.1 : ℝ) : ℂ) *
            (star (WithLp.ofLp (w a)) ⬝ᵥ (decayCoeff L ℓ *ᵥ WithLp.ofLp (w b)))) =
          ((t ^ (a.1 + b.1) : ℝ) : ℂ) *
            (star (WithLp.ofLp (w a)) ⬝ᵥ (decayCoeff L ℓ *ᵥ WithLp.ofLp (w b))) := by
        push_cast; rw [pow_add]; ring
      rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      have hp : t ^ ℓ * (t ^ (a.1 + b.1) *
          (star (WithLp.ofLp (w a)) ⬝ᵥ (decayCoeff L ℓ *ᵥ WithLp.ofLp (w b))).re - 0 *
          (star (WithLp.ofLp (w a)) ⬝ᵥ (decayCoeff L ℓ *ᵥ WithLp.ofLp (w b))).im) =
          t ^ (a.1 + b.1 + ℓ) *
            (star (WithLp.ofLp (w a)) ⬝ᵥ (decayCoeff L ℓ *ᵥ WithLp.ofLp (w b))).re := by
        rw [pow_add]; ring
      exact hp
    simp_rw [hbilin]; rw [Finset.sum_comm]
    dsimp only [q₀]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have ha : a.1 ≤ m := Nat.lt_succ_iff.mp a.2; have hb : b.1 ≤ m := Nat.lt_succ_iff.mp b.2
    let ℓ₀ : ℕ := 2 * m + 1 - (a.1 + b.1)
    have hℓ₀_mem : ℓ₀ ∈ Finset.Icc 1 (2 * m + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (2 * m + 1))
      (fun ℓ ↦ 2 * m + 2 ≤ a.1 + b.1 + ℓ), add_comm]
    congr 1; rw [Finset.sum_eq_single ℓ₀]
    · rw [show a.1 + b.1 + ℓ₀ = 2 * m + 1 by omega]
    · intro ℓ hℓ hne
      have hℓ_mem := (Finset.mem_filter.mp hℓ).1
      have hℓ_lt : a.1 + b.1 + ℓ < 2 * m + 1 := by
        have := (Finset.mem_filter.mp hℓ).2; omega
      have hzero : star (WithLp.ofLp (w a)) ⬝ᵥ
          (decayCoeff L ℓ *ᵥ WithLp.ofLp (w b)) = 0 := by
        rw [star_dotProduct_decayCoeff_mulVec L ℓ]
        suffices hs0 :
            ∑ j ∈ Finset.range ℓ, ((ℓ - 1).choose j : ℂ) *
              (star (L ^ j *ᵥ WithLp.ofLp (w a)) ⬝ᵥ
                (-Matrix.hermitianPart L *ᵥ (L ^ (ℓ - 1 - j) *ᵥ WithLp.ofLp (w b)))) = 0 by
          rw [hs0, mul_zero]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_lt : j < ℓ := Finset.mem_range.mp hj
        by_cases hja : a.1 + j < m
        · have hwa := hw_mem a
          simp only [V, hcFiltration, show a.1 < m by omega, ↓reduceIte, Submodule.mem_mk,
            AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk] at hwa
          have h0 : Matrix.hermitianPart L *ᵥ (L ^ j *ᵥ WithLp.ofLp (w a)) = 0 := hwa j (by omega)
          have hstar0 : star (L ^ j *ᵥ WithLp.ofLp (w a)) ᵥ* Matrix.hermitianPart L = 0 := by
            have hs := congrArg star h0
            rw [Matrix.star_mulVec, (Matrix.isHermitian_hermitianPart L).eq, star_zero] at hs
            exact hs
          have hdot0 : star (L ^ j *ᵥ WithLp.ofLp (w a)) ⬝ᵥ
              (-Matrix.hermitianPart L *ᵥ (L ^ (ℓ - 1 - j) *ᵥ WithLp.ofLp (w b))) = 0 := by
            rw [Matrix.neg_mulVec, dotProduct_neg, Matrix.dotProduct_mulVec, hstar0,
              zero_dotProduct, neg_zero]
          rw [hdot0, mul_zero]
        · have hwb := hw_mem b
          simp only [V, hcFiltration, show b.1 < m by omega, ↓reduceIte, Submodule.mem_mk,
            AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk] at hwb
          have h0 :
              (-Matrix.hermitianPart L) *ᵥ (L ^ (ℓ - 1 - j) *ᵥ WithLp.ofLp (w b)) = 0 := by
            rw [Matrix.neg_mulVec, hwb (ℓ - 1 - j) (by omega), neg_zero]
          rw [h0, dotProduct_zero, mul_zero]
      rw [hzero, Complex.zero_re, mul_zero]
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hℓ₀_mem, by omega⟩) hnot
  let B_tail := ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
    ∑ ℓ ∈ (Finset.Icc 1 (2 * m + 1)).filter (fun ℓ ↦ 2 * m + 2 ≤ a.1 + b.1 + ℓ),
      t ^ (a.1 + b.1 + ℓ) *
        (star (WithLp.ofLp (w a)) ⬝ᵥ (decayCoeff L ℓ *ᵥ WithLp.ofLp (w b))).re
  have ht0 : 0 ≤ t := ht.1
  have hB_tail_le :
      |B_tail| ≤ (∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
        ∑ ℓ ∈ (Finset.Icc 1 (2 * m + 1)).filter (fun ℓ ↦ 2 * m + 2 ≤ a.1 + b.1 + ℓ),
          ‖decayCoeff L ℓ‖) * t ^ (2 * m + 2) * ‖w‖ ^ 2 := by
    dsimp only [B_tail]
    calc |∑ a, ∑ b, ∑ ℓ ∈ _, t ^ (a.1 + b.1 + ℓ) *
          (star (WithLp.ofLp (w a)) ⬝ᵥ (decayCoeff L ℓ *ᵥ WithLp.ofLp (w b))).re| ≤
        ∑ a, ∑ b, ∑ ℓ ∈ _, |t ^ (a.1 + b.1 + ℓ) *
          (star (WithLp.ofLp (w a)) ⬝ᵥ (decayCoeff L ℓ *ᵥ WithLp.ofLp (w b))).re| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦
            Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ∑ a, ∑ b, ∑ ℓ ∈ _, ‖decayCoeff L ℓ‖ * t ^ (2 * m + 2) * ‖w‖ ^ 2 := by
        refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
          Finset.sum_le_sum fun ℓ hℓ ↦ ?_
        have hge : 2 * m + 2 ≤ a.1 + b.1 + ℓ := (Finset.mem_filter.mp hℓ).2
        rw [abs_mul, abs_of_nonneg (pow_nonneg ht0 _)]
        have hdot_le :
            |(star (WithLp.ofLp (w a)) ⬝ᵥ (decayCoeff L ℓ *ᵥ WithLp.ofLp (w b))).re| ≤
              ‖decayCoeff L ℓ‖ * ‖w‖ ^ 2 := by
          have h0 := abs_re_dotProduct_mulVec_le_norm (decayCoeff L ℓ) (w a) (w b)
          have hwa_le : ‖w a‖ ≤ ‖w‖ := PiLp.norm_apply_le (p := 2) w a
          have hwb_le : ‖w b‖ ≤ ‖w‖ := PiLp.norm_apply_le (p := 2) w b
          calc |(star (WithLp.ofLp (w a)) ⬝ᵥ (decayCoeff L ℓ *ᵥ WithLp.ofLp (w b))).re| ≤
                ‖decayCoeff L ℓ‖ * ‖w a‖ * ‖w b‖ := h0
            _ ≤ ‖decayCoeff L ℓ‖ * ‖w‖ * ‖w‖ := by gcongr
            _ = ‖decayCoeff L ℓ‖ * ‖w‖ ^ 2 := by ring
        have ht_le : t ^ (a.1 + b.1 + ℓ) ≤ t ^ (2 * m + 2) :=
          pow_le_pow_of_le_one ht0 ht.2 hge
        calc t ^ (a.1 + b.1 + ℓ) *
              |(star (WithLp.ofLp (w a)) ⬝ᵥ (decayCoeff L ℓ *ᵥ WithLp.ofLp (w b))).re| ≤
            t ^ (2 * m + 2) * (‖decayCoeff L ℓ‖ * ‖w‖ ^ 2) := by gcongr
          _ = ‖decayCoeff L ℓ‖ * t ^ (2 * m + 2) * ‖w‖ ^ 2 := by ring
      _ = (∑ a, ∑ b, ∑ ℓ ∈ _, ‖decayCoeff L ℓ‖) * t ^ (2 * m + 2) * ‖w‖ ^ 2 := by
        simp_rw [← Finset.sum_mul]
  rw [hsum_expand] at hrem
  let u_lhs : ℝ := (star (WithLp.ofLp x) ⬝ᵥ WithLp.ofLp x).re -
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • L)) x‖ ^ 2 -
    t ^ (2 * m + 1) * q₀ w
  have hrem' : |u_lhs - B_tail| ≤
      C_R * t ^ (2 * m + 2) * (star (WithLp.ofLp x) ⬝ᵥ WithLp.ofLp x).re := by
    dsimp only [u_lhs, B_tail]
    convert hrem using 2
    ring
  have htri : |u_lhs| ≤ |u_lhs - B_tail| + |B_tail| := by
    have h := abs_add_le (u_lhs - B_tail) B_tail
    rwa [sub_add_cancel] at h
  have hCR_bound : C_R * t ^ (2 * m + 2) * (star (WithLp.ofLp x) ⬝ᵥ WithLp.ofLp x).re ≤
      C_R * (m + 1 : ℝ) * t ^ (2 * m + 2) * ‖w‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hx_norm_le
      (mul_nonneg hCR_nonneg (pow_nonneg ht0 (2 * m + 2)))
    linarith only [h1, show C_R * t ^ (2 * m + 2) * ((m + 1 : ℝ) * ‖w‖ ^ 2) =
      C_R * (m + 1 : ℝ) * t ^ (2 * m + 2) * ‖w‖ ^ 2 by ring]
  dsimp only [u_lhs, C_tot] at htri hrem' ⊢; linarith

private lemma shortTimeBound_of_hasHCIndex_succ {n : ℕ}
    {L : Matrix (Fin n) (Fin n) ℂ} (hL : IsSemiDissipative L) {m' : ℕ}
    (hm : HasHCIndex L (m' + 1)) :
    ∃ c eps C : ℝ, 0 < c ∧ 0 < eps ∧ 0 ≤ C ∧
      ∀ t ∈ Set.Ico (0 : ℝ) eps,
        |‖Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • L))‖ -
            (1 - c * t ^ (2 * ((m' + 1 : ℕ) : ℝ) + 1))| ≤
          C * t ^ (2 * ((m' + 1 : ℕ) : ℝ) + 1 + 1) := by
  let m : ℕ := m' + 1
  let E := EuclideanSpace ℂ (Fin n)
  let V := hcFiltration L m
  let P := hcSliceProj L m
  have hV0_ne_bot : V 0 ≠ ⊥ := by
    have hnot : ¬ HasHCIndexLe L m' := hm.2 m' (Nat.lt_succ_self m')
    rw [hasHCIndexLe_iff_ker_eq_bot hL m'] at hnot; push Not at hnot
    obtain ⟨v, hv_ker, hv_ne⟩ := hnot
    rw [← ker_hermitianPart_pow_iff L m' v] at hv_ker
    intro hbot
    have hx_mem : WithLp.toLp 2 v ∈ V 0 := by
      simp only [V, hcFiltration, m, Nat.zero_lt_succ, ↓reduceIte, Submodule.mem_mk,
        AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk]
      intro j hj; exact hv_ker j (by omega)
    rw [hbot, Submodule.mem_bot] at hx_mem
    exact hv_ne (funext fun i ↦ congrFun (congrArg WithLp.ofLp hx_mem) i)
  have horth_P : ∀ (a b : Fin (m + 1)) (x y : E), a ≠ b → inner ℂ (P a x) (P b y) = 0 := by
    intro a b x y hab
    suffices hlt : ∀ {i j : Fin (m + 1)} (u w : E), i.1 < j.1 → inner ℂ (P i u) (P j w) = 0 by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
      · exact hlt x y h
      · rw [← inner_conj_symm, hlt y x h, map_zero]
    intro i j u w hij
    exact Submodule.inner_right_of_mem_orthogonal
      (hcFiltration_mono L m (by omega) (hcSliceProj_mem_filtration L m i u))
      (hcSliceProj_mem_orthogonal L m j (by omega) w)
  let W : Fin (m + 1) → Submodule ℂ E := fun a ↦ LinearMap.range (P a).toLinearMap
  let HW := PiLp 2 (fun _ : Fin (m + 1) ↦ E)
  let inW : HW → Prop := fun w ↦ ∀ a : Fin (m + 1), w a ∈ W a
  have hinW_closed : IsClosed {w : HW | inW w} := by
    have heq : {w : HW | inW w} = ⋂ a : Fin (m + 1), (fun w : HW ↦ w a) ⁻¹' (W a : Set E) := by
      ext w; simp [inW]
    rw [heq]
    refine isClosed_iInter fun a ↦ (Submodule.isClosed_of_finiteDimensional (W a)).preimage ?_
    exact Metric.continuous_iff.mpr fun w ε hε ↦ ⟨ε, hε, fun w' hw' ↦ by
      have h0 : ‖w' a - w a‖ ≤ ‖w' - w‖ := PiLp.norm_apply_le (p := 2) (w' - w) a
      rw [dist_eq_norm] at hw' ⊢
      exact lt_of_le_of_lt h0 hw'⟩
  let q₀ : HW → ℝ := fun w ↦
    ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
      (star (WithLp.ofLp (w a)) ⬝ᵥ (decayCoeff L (2 * m + 1 - (a.1 + b.1)) *ᵥ WithLp.ofLp (w b))).re
  have hq₀_hilbert : ∀ w : HW, (∀ a, w a ∈ V a.1) →
      q₀ w = ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
        hilbertWeight m a b *
          (star (L ^ (m - a.1) *ᵥ WithLp.ofLp (w a)) ⬝ᵥ
            (-Matrix.hermitianPart L *ᵥ (L ^ (m - b.1) *ᵥ WithLp.ofLp (w b)))).re := by
    intro w hw; dsimp only [q₀]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have ha : a.1 ≤ m := Nat.lt_succ_iff.mp a.2
    have hb : b.1 ≤ m := Nat.lt_succ_iff.mp b.2
    let ℓ : ℕ := 2 * m + 1 - (a.1 + b.1)
    rw [star_dotProduct_decayCoeff_mulVec L ℓ]
    have hsingle :
        ∑ j ∈ Finset.range ℓ, ((ℓ - 1).choose j : ℂ) *
          (star (L ^ j *ᵥ WithLp.ofLp (w a)) ⬝ᵥ
            (-Matrix.hermitianPart L *ᵥ (L ^ (ℓ - 1 - j) *ᵥ WithLp.ofLp (w b)))) =
        ((ℓ - 1).choose (m - a.1) : ℂ) *
          (star (L ^ (m - a.1) *ᵥ WithLp.ofLp (w a)) ⬝ᵥ
            (-Matrix.hermitianPart L *ᵥ (L ^ (m - b.1) *ᵥ WithLp.ofLp (w b)))) := by
      rw [Finset.sum_eq_single (m - a.1)]
      · have hsub : ℓ - 1 - (m - a.1) = m - b.1 := by
          dsimp only [ℓ, m]; have := a.2; have := b.2; omega
        rw [hsub]
      · intro j hj hne
        have hj_lt : j < ℓ := Finset.mem_range.mp hj
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hwa := hw a
          simp only [V, hcFiltration, show a.1 < m by omega, ↓reduceIte, Submodule.mem_mk,
            AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk] at hwa
          have h0 : Matrix.hermitianPart L *ᵥ (L ^ j *ᵥ WithLp.ofLp (w a)) = 0 := hwa j (by omega)
          have hstar0 : star (L ^ j *ᵥ WithLp.ofLp (w a)) ᵥ* Matrix.hermitianPart L = 0 := by
            have hs := congrArg star h0
            rw [Matrix.star_mulVec, (Matrix.isHermitian_hermitianPart L).eq, star_zero] at hs
            exact hs
          have hdot0 : star (L ^ j *ᵥ WithLp.ofLp (w a)) ⬝ᵥ
              (-Matrix.hermitianPart L *ᵥ (L ^ (ℓ - 1 - j) *ᵥ WithLp.ofLp (w b))) = 0 := by
            rw [Matrix.neg_mulVec, dotProduct_neg, Matrix.dotProduct_mulVec, hstar0,
              zero_dotProduct, neg_zero]
          rw [hdot0, mul_zero]
        · have hwb := hw b
          simp only [V, hcFiltration, show b.1 < m by omega, ↓reduceIte, Submodule.mem_mk,
            AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk] at hwb
          have h0 :
              (-Matrix.hermitianPart L) *ᵥ (L ^ (ℓ - 1 - j) *ᵥ WithLp.ofLp (w b)) = 0 := by
            rw [Matrix.neg_mulVec, hwb (ℓ - 1 - j) (by omega), neg_zero]
          rw [h0, dotProduct_zero, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [hsingle]
    have hcoeff :
        ((2 : ℂ) / (ℓ.factorial : ℂ)) * ((ℓ - 1).choose (m - a.1) : ℂ) =
          (hilbertWeight m a b : ℂ) := by
      simp [hilbertWeight, ℓ, show ℓ - 1 = 2 * m - (a.1 + b.1) by omega]
    rw [← mul_assoc, hcoeff, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hcont_coord : ∀ (a : Fin (m + 1)) (i : Fin n),
      Continuous fun w : HW ↦ WithLp.ofLp (w a) i := fun a i ↦
    Metric.continuous_iff.mpr fun w ε hε ↦ ⟨ε, hε, fun w' hw' ↦ by
      have h1 : ‖w' a i - w a i‖ ≤ ‖w' a - w a‖ := PiLp.norm_apply_le (p := 2) (w' a - w a) i
      have h2 : ‖w' a - w a‖ ≤ ‖w' - w‖ := PiLp.norm_apply_le (p := 2) (w' - w) a
      rw [dist_eq_norm] at hw' ⊢
      exact lt_of_le_of_lt (h1.trans h2) hw'⟩
  have hcont_sum : ∀ {ι β : Type} [DecidableEq ι] [AddCommMonoid β] [TopologicalSpace β]
      [ContinuousAdd β] (s : Finset ι) (f : ι → HW → β),
      (∀ k ∈ s, Continuous (f k)) → Continuous fun w ↦ ∑ k ∈ s, f k w := by
    intro ι β _ _ _ _ s
    induction s using Finset.induction_on with
    | empty => intro _ _; simpa using continuous_const
    | @insert k s' hk ih =>
      intro f hf
      have heq : (fun w ↦ ∑ x ∈ insert k s', f x w) = fun w ↦ f k w + ∑ x ∈ s', f x w := by
        ext w; exact Finset.sum_insert hk
      rw [heq]
      exact (hf k (Finset.mem_insert_self k s')).add
        (ih f (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)))
  have hq₀_cont : Continuous q₀ := by
    dsimp only [q₀, dotProduct, Matrix.mulVec]
    refine hcont_sum _ _ fun a _ ↦ hcont_sum _ _ fun b _ ↦
      Complex.continuous_re.comp (hcont_sum _ _ fun i _ ↦ ?_)
    exact (continuous_star.comp (hcont_coord a i)).mul
      (hcont_sum _ _ fun j _ ↦ continuous_const.mul (hcont_coord b j))
  have hq₀_smul : ∀ (r : ℝ) (w : HW), q₀ (r • w) = r ^ 2 * q₀ w := by
    intro r w
    dsimp only [q₀]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hra : WithLp.ofLp ((r • w) a) = r • WithLp.ofLp (w a) := rfl
    have hrb : WithLp.ofLp ((r • w) b) = r • WithLp.ofLp (w b) := rfl
    rw [hra, hrb, Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct, star_trivial,
      smul_smul, Complex.real_smul, Complex.re_ofReal_mul, sq]
  have hq₀_pos : ∀ w : HW, inW w → w ≠ 0 → 0 < q₀ w := by
    intro w hwin hw0
    have hw_mem : ∀ a : Fin (m + 1), w a ∈ V a.1 := fun a ↦ by
      obtain ⟨x, hx⟩ := hwin a; rw [← hx]; exact hcSliceProj_mem_filtration L m a x
    have hnn := (hilbertWeighted_nonneg_and_eq_zero_imp hL m
      (fun a ↦ L ^ (m - a.1) *ᵥ WithLp.ofLp (w a))).1
    have hq_eq := hq₀_hilbert w hw_mem
    refine lt_of_le_of_ne (hq_eq ▸ hnn) fun heq0 ↦ hw0 ?_
    have himp := (hilbertWeighted_nonneg_and_eq_zero_imp hL m
      (fun a ↦ L ^ (m - a.1) *ᵥ WithLp.ofLp (w a))).2 (hq_eq ▸ heq0.symm)
    have hvanish : ∀ (a : Fin (m + 1)) (j : ℕ), j ≤ m - a.1 →
        Matrix.hermitianPart L *ᵥ (L ^ j *ᵥ WithLp.ofLp (w a)) = 0 := by
      intro a j hj
      rcases lt_or_eq_of_le hj with hlt | rfl
      · have hwa := hw_mem a
        simp only [V, hcFiltration, show a.1 < m by omega, ↓reduceIte, Submodule.mem_mk,
          AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk] at hwa
        exact hwa j (by omega)
      · have h0 := himp a; rwa [Matrix.neg_mulVec, neg_eq_zero] at h0
    have hw_zero : ∀ a : Fin (m + 1), w a = 0 := by
      intro a
      rcases eq_or_ne a.1 0 with ha0 | ha_ne
      · have hker : ∀ j ≤ m, Matrix.hermitianPart L *ᵥ (L ^ j *ᵥ WithLp.ofLp (w a)) = 0 :=
          fun j hj ↦ hvanish a j (by omega)
        rw [ker_hermitianPart_pow_iff] at hker
        exact WithLp.ofLp_injective 2 ((hasHCIndexLe_iff_ker_eq_bot hL m).mp hm.1 _ hker)
      · have ha_pos : 0 < a.1 := Nat.pos_of_ne_zero ha_ne
        have hmem_V : w a ∈ V (a.1 - 1) := by
          simp only [V, hcFiltration, show a.1 - 1 < m by omega, ↓reduceIte, Submodule.mem_mk,
            AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk]
          intro j hj; exact hvanish a j (by omega)
        have hmem_orth : w a ∈ Submodule.orthogonal (V (a.1 - 1)) := by
          obtain ⟨x, hx⟩ := hwin a; rw [← hx]; exact hcSliceProj_mem_orthogonal L m a ha_pos x
        have hbot : w a ∈ V (a.1 - 1) ⊓ Submodule.orthogonal (V (a.1 - 1)) :=
          ⟨hmem_V, hmem_orth⟩
        rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hbot; exact hbot
    exact WithLp.ofLp_injective 2 (funext fun a ↦ hw_zero a)
  have hW0_ne_bot : W 0 ≠ ⊥ := by
    intro hbot
    obtain ⟨v0, hv0_mem, hv0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV0_ne_bot
    have hP0 : P 0 v0 = v0 := by
      change (if (0 : Fin (m + 1)).1 = 0 then (hcFiltration L m 0).starProjection
        else (hcFiltration L m (0 : Fin (m + 1)).1).starProjection -
          (hcFiltration L m ((0 : Fin (m + 1)).1 - 1)).starProjection) v0 = v0
      rw [Fin.val_zero, ite_eq_left rfl, Submodule.starProjection_eq_self_iff]
      exact hv0_mem
    have hmem : v0 ∈ W 0 := ⟨v0, hP0⟩
    rw [hbot, Submodule.mem_bot] at hmem; exact hv0_ne hmem
  obtain ⟨u₀_sub, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0_ne_bot
  let u₀ : E := ‖u₀_sub‖⁻¹ • u₀_sub
  have hu₀_mem : u₀ ∈ W 0 := Submodule.smul_of_tower_mem (W 0) _ hu₀_ne.1
  have hu₀_norm : ‖u₀‖ = 1 := by
    dsimp only [u₀]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hu₀_ne.2)),
      inv_mul_cancel₀ (norm_pos_iff.mpr hu₀_ne.2).ne']
  let w_init : HW := WithLp.toLp 2 fun a : Fin (m + 1) ↦ if a = 0 then u₀ else 0
  have hw_init_inW : inW w_init := fun a ↦ by
    dsimp only [w_init]; split_ifs with ha0
    · subst ha0; exact hu₀_mem
    · exact Submodule.zero_mem _
  have hw_init_norm : ‖w_init‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]; dsimp only [w_init]
    rw [Finset.sum_eq_single 0]
    · simp [hu₀_norm]
    · intro a _ ha; simp [ha]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  let S_unit : Set HW := {w : HW | inW w} ∩ Metric.sphere (0 : HW) 1
  have hS_comp : IsCompact S_unit := (isCompact_sphere (0 : HW) 1).inter_left hinW_closed
  obtain ⟨w_min, hw_min_mem, hw_min_isMin⟩ :=
    hS_comp.exists_isMinOn ⟨w_init, hw_init_inW, by simpa using hw_init_norm⟩
      hq₀_cont.continuousOn
  let μ_min : ℝ := q₀ w_min
  have hμ_min_pos : 0 < μ_min := hq₀_pos w_min hw_min_mem.1 fun h0 ↦ by
    have : ‖w_min‖ = 1 := by simpa using hw_min_mem.2
    rw [h0, norm_zero] at this
    norm_num at this
  have hq₀_ge_μ : ∀ w : HW, inW w → μ_min * ‖w‖ ^ 2 ≤ q₀ w := by
    intro w hwin; rcases eq_or_ne w 0 with rfl | hw
    · simp [q₀]
    · have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let u : HW := (‖w‖⁻¹) • w
      have hu_inW : inW u := fun a ↦ by
        change (‖w‖⁻¹) • w a ∈ W a
        exact Submodule.smul_of_tower_mem (W a) (‖w‖⁻¹) (hwin a)
      have hnu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnw), inv_mul_cancel₀ hnw.ne']
      have hmin : q₀ w_min ≤ q₀ u := hw_min_isMin ⟨hu_inW, by simpa using hnu⟩
      rw [hq₀_smul] at hmin
      have h1 : μ_min * ‖w‖ ^ 2 ≤ ((‖w‖⁻¹) ^ 2 * q₀ w) * ‖w‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hmin (sq_nonneg _)
      have h2 : ((‖w‖⁻¹) ^ 2 * q₀ w) * ‖w‖ ^ 2 = q₀ w := by field_simp [hnw.ne']
      linarith
  obtain ⟨w_max, _, hw_max_isMax⟩ :=
    hS_comp.exists_isMaxOn ⟨w_init, hw_init_inW, by simpa using hw_init_norm⟩
      hq₀_cont.continuousOn
  let M_Q : ℝ := max (q₀ w_max) 1
  have hM_Q_pos : 0 < M_Q := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hq₀_le_M : ∀ w : HW, inW w → q₀ w ≤ M_Q * ‖w‖ ^ 2 := by
    intro w hwin; rcases eq_or_ne w 0 with rfl | hw
    · simp [q₀]
    · have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let u : HW := (‖w‖⁻¹) • w
      have hu_inW : inW u := fun a ↦ by
        change (‖w‖⁻¹) • w a ∈ W a
        exact Submodule.smul_of_tower_mem (W a) (‖w‖⁻¹) (hwin a)
      have hnu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnw), inv_mul_cancel₀ hnw.ne']
      have hmax : q₀ u ≤ M_Q :=
        (hw_max_isMax ⟨hu_inW, by simpa using hnu⟩).trans (le_max_left (q₀ w_max) (1 : ℝ))
      rw [hq₀_smul] at hmax
      have h1 : ((‖w‖⁻¹) ^ 2 * q₀ w) * ‖w‖ ^ 2 ≤ M_Q * ‖w‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hmax (sq_nonneg _)
      have h2 : ((‖w‖⁻¹) ^ 2 * q₀ w) * ‖w‖ ^ 2 = q₀ w := by field_simp [hnw.ne']
      linarith
  let R_box : ℝ := Real.sqrt (M_Q / μ_min + 1)
  let K_box : Set HW := {w : HW | inW w ∧ ‖w 0‖ = 1 ∧ ‖w‖ ≤ R_box}
  have hK_comp : IsCompact K_box := by
    rw [show K_box = {w : HW | inW w} ∩ ({w : HW | ‖w 0‖ = 1} ∩ {w : HW | ‖w‖ ≤ R_box}) by
      ext w; simp [K_box]]
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · refine hinW_closed.inter (IsClosed.inter ?_ (isClosed_le continuous_norm continuous_const))
      have hcont0 : Continuous fun w : HW ↦ w 0 :=
        Metric.continuous_iff.mpr fun w ε hε ↦ ⟨ε, hε, fun w' hw' ↦ by
          have h0 : ‖w' 0 - w 0‖ ≤ ‖w' - w‖ := PiLp.norm_apply_le (p := 2) (w' - w) 0
          rw [dist_eq_norm] at hw' ⊢
          exact lt_of_le_of_lt h0 hw'⟩
      exact isClosed_eq (continuous_norm.comp hcont0) continuous_const
    · exact isBounded_iff_forall_norm_le.mpr ⟨R_box, fun _ hw ↦ hw.2.2⟩
  obtain ⟨w_star, hw_star_mem, hw_star_isMin⟩ :=
    hK_comp.exists_isMinOn ⟨w_init, hw_init_inW, by simp [w_init, hu₀_norm], by
      rw [hw_init_norm]; exact Real.le_sqrt_of_sq_le (by linarith [div_pos hM_Q_pos hμ_min_pos])⟩
      hq₀_cont.continuousOn
  let c₀ : ℝ := q₀ w_star
  have hc₀_pos : 0 < c₀ := hq₀_pos w_star hw_star_mem.1 fun h0 ↦ by
    have : ‖w_star 0‖ = 1 := hw_star_mem.2.1; simp [h0] at this
  have hq₀_ge_c₀ : ∀ w : HW, inW w → c₀ * ‖w 0‖ ^ 2 ≤ q₀ w := by
    suffices h1 : ∀ w : HW, inW w → ‖w 0‖ = 1 → c₀ ≤ q₀ w by
      intro w hwin; rcases eq_or_ne (w 0) 0 with hw0 | hw0
      · simp only [hw0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero]
        exact le_trans (mul_nonneg hμ_min_pos.le (sq_nonneg _)) (hq₀_ge_μ w hwin)
      · have hnw0 : 0 < ‖w 0‖ := norm_pos_iff.mpr hw0
        let u : HW := (‖w 0‖⁻¹) • w
        have hu_inW : inW u := fun a ↦ by
          change (‖w 0‖⁻¹) • w a ∈ W a
          exact Submodule.smul_of_tower_mem (W a) (‖w 0‖⁻¹) (hwin a)
        have hnu0 : ‖u 0‖ = 1 := by
          change ‖‖w 0‖⁻¹ • w 0‖ = 1
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnw0), inv_mul_cancel₀ hnw0.ne']
        have hmin : c₀ ≤ q₀ u := h1 u hu_inW hnu0
        rw [hq₀_smul] at hmin
        have hmul : c₀ * ‖w 0‖ ^ 2 ≤ ((‖w 0‖⁻¹) ^ 2 * q₀ w) * ‖w 0‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hmin (sq_nonneg _)
        have h2 : ((‖w 0‖⁻¹) ^ 2 * q₀ w) * ‖w 0‖ ^ 2 = q₀ w := by field_simp [hnw0.ne']
        linarith
    intro w hwin hw0; by_cases hR : ‖w‖ ≤ R_box
    · exact hw_star_isMin ⟨hwin, hw0, hR⟩
    · push Not at hR
      have hsq_gt : M_Q / μ_min + 1 < ‖w‖ ^ 2 := by have := Real.lt_sq_of_sqrt_lt hR; linarith
      have hqw_gt : M_Q < q₀ w := by
        have h1 : M_Q + μ_min ≤ μ_min * ‖w‖ ^ 2 := by
          have := mul_lt_mul_of_pos_left hsq_gt hμ_min_pos
          have hdiv : μ_min * (M_Q / μ_min + 1) = M_Q + μ_min := by field_simp [hμ_min_pos.ne']
          linarith
        linarith [hq₀_ge_μ w hwin]
      let w₀_only : HW := WithLp.toLp 2 fun a : Fin (m + 1) ↦ if a = 0 then w 0 else 0
      have hw₀_inW : inW w₀_only := fun a ↦ by
        dsimp only [w₀_only]; split_ifs with ha0
        · subst ha0; exact hwin 0
        · exact Submodule.zero_mem _
      have hw₀_norm : ‖w₀_only‖ = 1 := by
        rw [PiLp.norm_eq_of_L2]; dsimp only [w₀_only]
        rw [Finset.sum_eq_single 0]
        · simp [hw0]
        · intro a _ ha; simp [ha]
        · intro h0; exact absurd (Finset.mem_univ 0) h0
      have hc₀_le : c₀ ≤ M_Q := by
        have h1 := hw_star_isMin ⟨hw₀_inW, by simp [w₀_only, hw0], by
          rw [hw₀_norm]; exact Real.le_sqrt_of_sq_le (by linarith [div_pos hM_Q_pos hμ_min_pos])⟩
        have h2 := hq₀_le_M w₀_only hw₀_inW
        rw [hw₀_norm, one_pow, mul_one] at h2
        exact h1.trans h2
      linarith
  obtain ⟨C_R, hCR_nonneg, hexp⟩ := exists_exp_quadratic_expansion L m
  let C_tot : ℝ := C_R * (m + 1 : ℝ) + ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
    ∑ ℓ ∈ (Finset.Icc 1 (2 * m + 1)).filter (fun ℓ ↦ 2 * m + 2 ≤ a.1 + b.1 + ℓ),
      ‖decayCoeff L ℓ‖
  have hC_tot_nn : 0 ≤ C_tot := by dsimp only [C_tot]; positivity
  have hexp_scaled := hexp_scaled_bound hL m horth_P hCR_nonneg hexp
  let a_exp : ℝ := 2 * (m : ℝ) + 1
  have ha_ge : 1 ≤ a_exp := by dsimp only [a_exp, m]; push_cast; linarith
  let Kw : ℝ := 2 * c₀ / μ_min + 1
  have hKw_pos : 0 < Kw := by positivity
  let B_fin : ℝ := max ((c₀ + C_tot) * Kw) (C_tot * ‖w_star‖ ^ 2)
  have hB_fin_nn : 0 ≤ B_fin := le_trans (by positivity) (le_max_left _ _)
  let eps₁ : ℝ := min 1 (μ_min / (2 * (C_tot + 1)))
  have heps₁_pos : 0 < eps₁ := lt_min zero_lt_one (div_pos hμ_min_pos (by linarith))
  refine shortTimeBound_of_quadratic_bounds ha_ge hc₀_pos hB_fin_nn heps₁_pos ?_ ?_
  · intro t ht x hnx
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, le_trans ht.2.le (min_le_left _ _)⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have hexp0 : Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((0 : ℝ) • L)) x = x := by
        rw [zero_smul, NormedSpace.exp_zero]
        exact WithLp.ofLp_injective 2 (Matrix.one_mulVec _)
      rw [hexp0, hnx, one_pow, sub_self,
        Real.zero_rpow (show a_exp ≠ 0 by linarith),
        Real.zero_rpow (show a_exp + 1 ≠ 0 by linarith)]
      ring_nf; exact le_rfl
    · let w : HW := WithLp.toLp 2 fun a : Fin (m + 1) ↦ (t ^ a.1)⁻¹ • P a x
      have hw_inW : inW w := fun a ↦ ⟨(t ^ a.1)⁻¹ • x, (P a).map_smul_of_tower (t ^ a.1)⁻¹ x⟩
      have hx_rep : x = ∑ a : Fin (m + 1), ((t ^ a.1 : ℝ) : ℂ) • w a := by
        conv_lhs => rw [← sum_hcSliceProj L m x]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        change P a x = ((t ^ a.1 : ℝ) : ℂ) • ((t ^ a.1)⁻¹ • P a x)
        rw [← Complex.coe_algebraMap, IsScalarTower.algebraMap_smul ℂ (t ^ a.1), smul_smul,
          mul_inv_cancel₀ (pow_pos ht_pos _).ne', one_smul]
      have hhexp := abs_le.mp (hexp_scaled t ht_Icc w hw_inW)
      have hx_norm1 : (star (WithLp.ofLp x) ⬝ᵥ WithLp.ofLp x).re = 1 := by
        rw [← norm_sq_toLp_eq_re_dotProduct, hnx, one_pow]
      have hCtot_t : C_tot * t ≤ μ_min / 2 := by
        have h1 : C_tot * t ≤ (C_tot + 1) * (μ_min / (2 * (C_tot + 1))) :=
          mul_le_mul (by linarith) (le_trans ht.2.le (min_le_right _ _)) ht.1 (by linarith)
        have hC1 : C_tot + 1 ≠ 0 := by linarith
        have h2 : (C_tot + 1) * (μ_min / (2 * (C_tot + 1))) = μ_min / 2 := by field_simp
        linarith only [h1, h2]
      have hinner_ge : c₀ - B_fin * t ≤ q₀ w - C_tot * t * ‖w‖ ^ 2 := by
        by_cases hbig : Kw ≤ ‖w‖ ^ 2
        · have h1 : (μ_min / 2) * ‖w‖ ^ 2 ≤ q₀ w - C_tot * t * ‖w‖ ^ 2 := by
            have := mul_le_mul_of_nonneg_right hCtot_t (sq_nonneg ‖w‖)
            have := hq₀_ge_μ w hw_inW
            linarith only [‹(C_tot * t) * ‖w‖ ^ 2 ≤ (μ_min / 2) * ‖w‖ ^ 2›,
              ‹μ_min * ‖w‖ ^ 2 ≤ q₀ w›]
          have h2 : c₀ ≤ (μ_min / 2) * Kw := by
            have hdiv : (μ_min / 2) * (2 * c₀ / μ_min) = c₀ := by field_simp [hμ_min_pos.ne']
            have : (μ_min / 2) * Kw = c₀ + μ_min / 2 := by dsimp only [Kw]; linarith only [hdiv]
            linarith only [this, hμ_min_pos]
          have h3 : (μ_min / 2) * Kw ≤ (μ_min / 2) * ‖w‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hbig (by positivity)
          linarith only [h1, h2, h3, mul_nonneg hB_fin_nn ht.1]
        · push Not at hbig
          have hw0_sq : 1 - Kw * t ≤ ‖w 0‖ ^ 2 := by
            have hpyth : 1 = ∑ a : Fin (m + 1), (t ^ a.1) ^ 2 * ‖w a‖ ^ 2 := by
              rw [show (1 : ℝ) = ‖x‖ ^ 2 by rw [hnx, one_pow], hx_rep,
                norm_sq_sum_of_pairwise_inner_zero
                  (fun a : Fin (m + 1) ↦ ((t ^ a.1 : ℝ) : ℂ) • w a) (fun a b hab ↦ by
                    obtain ⟨xa, hxa⟩ := hw_inW a; obtain ⟨xb, hxb⟩ := hw_inW b
                    rw [inner_smul_left, inner_smul_right, ← hxa, ← hxb]
                    exact mul_eq_zero_of_right _
                      (mul_eq_zero_of_right _ (horth_P a b xa xb hab)))]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg ht.1 _), mul_pow]
            rw [Fin.sum_univ_succ] at hpyth
            simp only [Fin.val_zero, pow_zero, one_pow, one_mul] at hpyth
            have htail_le :
                (∑ i : Fin m, (t ^ i.succ.1) ^ 2 * ‖w i.succ‖ ^ 2) ≤ t * ‖w‖ ^ 2 := by
              have h1 :
                  (∑ i : Fin m, (t ^ i.succ.1) ^ 2 * ‖w i.succ‖ ^ 2) ≤
                    t * ∑ i : Fin m, ‖w i.succ‖ ^ 2 := by
                rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
                have hpow_le : (t ^ i.succ.1) ^ 2 ≤ t := by
                  rw [← pow_mul]
                  exact (pow_le_pow_of_le_one ht.1 ht_Icc.2
                    (by have := i.2; change 1 ≤ (i.1 + 1) * 2; omega)).trans_eq (pow_one t)
                exact mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)
              have h2 : (∑ i : Fin m, ‖w i.succ‖ ^ 2) ≤ ‖w‖ ^ 2 := by
                have hsum := Fin.sum_univ_succ (fun a : Fin (m + 1) ↦ ‖w a‖ ^ 2)
                rw [PiLp.norm_sq_eq_of_L2, hsum]
                linarith only [sq_nonneg ‖w 0‖]
              exact h1.trans (mul_le_mul_of_nonneg_left h2 ht.1)
            have h3 : t * ‖w‖ ^ 2 ≤ Kw * t := by
              have := mul_le_mul_of_nonneg_left hbig.le ht.1
              linarith only [this, show t * Kw = Kw * t by ring]
            linarith only [hpyth, htail_le, h3]
          have h3a : c₀ * (1 - Kw * t) ≤ q₀ w :=
            (mul_le_mul_of_nonneg_left hw0_sq hc₀_pos.le).trans (hq₀_ge_c₀ w hw_inW)
          have h3b : C_tot * t * ‖w‖ ^ 2 ≤ C_tot * Kw * t := by
            have := mul_le_mul_of_nonneg_left hbig.le (mul_nonneg hC_tot_nn ht.1)
            linarith only [this, show C_tot * t * Kw = C_tot * Kw * t by ring]
          have h4 : (c₀ + C_tot) * Kw ≤ B_fin := le_max_left _ _
          have h5 : (c₀ + C_tot) * Kw * t ≤ B_fin * t :=
            mul_le_mul_of_nonneg_right h4 ht.1
          have h6 : c₀ * (1 - Kw * t) - C_tot * Kw * t = c₀ - (c₀ + C_tot) * Kw * t := by ring
          linarith only [h3a, h3b, h5, h6]
      have hpow_r1 : t ^ a_exp = t ^ (2 * m + 1) := by dsimp only [a_exp]; norm_cast
      have hpow_r2 : t ^ (a_exp + 1) = t ^ (2 * m + 2) := by
        have : a_exp + 1 = ((2 * m + 2 : ℕ) : ℝ) := by dsimp only [a_exp]; push_cast; ring
        rw [this, Real.rpow_natCast]
      rw [hpow_r1, hpow_r2]
      have hmul := mul_le_mul_of_nonneg_right hinner_ge (pow_nonneg ht.1 (2 * m + 1))
      have hpow_split : t ^ (2 * m + 2) = t ^ (2 * m + 1) * t := by rw [pow_succ]
      dsimp only at hhexp
      rw [← hx_rep, hx_norm1] at hhexp
      have hmul_expand : (c₀ - B_fin * t) * t ^ (2 * m + 1) =
          c₀ * t ^ (2 * m + 1) - B_fin * t ^ (2 * m + 2) := by rw [hpow_split]; ring
      have hmul_rhs : (q₀ w - C_tot * t * ‖w‖ ^ 2) * t ^ (2 * m + 1) =
          t ^ (2 * m + 1) * q₀ w - C_tot * t ^ (2 * m + 2) * ‖w‖ ^ 2 := by rw [hpow_split]; ring
      linarith only [hhexp.1, hmul, hmul_expand, hmul_rhs]
  · intro t ht
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, le_trans ht.2.le (min_le_left _ _)⟩
    let x_tilde : E := ∑ a : Fin (m + 1), ((t ^ a.1 : ℝ) : ℂ) • w_star a
    have hx_tilde_sq : 1 ≤ ‖x_tilde‖ ^ 2 := by
      rw [norm_sq_sum_of_pairwise_inner_zero _ (fun a b hab ↦ by
        obtain ⟨xa, hxa⟩ := hw_star_mem.1 a; obtain ⟨xb, hxb⟩ := hw_star_mem.1 b
        rw [inner_smul_left, inner_smul_right, ← hxa, ← hxb]
        exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (horth_P a b xa xb hab))),
        Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Complex.ofReal_one, one_smul, hw_star_mem.2.1, one_pow]
      have hnonneg : 0 ≤ ∑ i : Fin m, ‖((t ^ i.succ.1 : ℝ) : ℂ) • w_star i.succ‖ ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      linarith
    have hx_tilde_pos : 0 < ‖x_tilde‖ := by
      by_contra h0; push Not at h0
      have : ‖x_tilde‖ = 0 := le_antisymm h0 (norm_nonneg _)
      simp [this] at hx_tilde_sq
      linarith
    let x₀ : E := (‖x_tilde‖⁻¹) • x_tilde
    have hnx₀ : ‖x₀‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_tilde_pos),
        inv_mul_cancel₀ hx_tilde_pos.ne']
    refine ⟨x₀, hnx₀, ?_⟩
    have hhexp := abs_le.mp (hexp_scaled t ht_Icc w_star hw_star_mem.1)
    rw [← norm_sq_toLp_eq_re_dotProduct] at hhexp
    dsimp only at hhexp
    have hscale :
        1 - ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • L)) x₀‖ ^ 2 =
          (‖x_tilde‖⁻¹) ^ 2 *
            (‖x_tilde‖ ^ 2 -
              ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • L)) x_tilde‖ ^ 2) := by
      dsimp only [x₀]
      rw [(Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • L))).map_smul_of_tower
          (‖x_tilde‖⁻¹) x_tilde, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hx_tilde_pos), mul_pow]
      have h1 : (‖x_tilde‖⁻¹) ^ 2 * ‖x_tilde‖ ^ 2 = 1 := by field_simp [hx_tilde_pos.ne']
      linarith
    have hinv_le : (‖x_tilde‖⁻¹) ^ 2 ≤ 1 := by
      rw [inv_pow]; exact inv_le_one_of_one_le₀ hx_tilde_sq
    have hpow_r1 : t ^ a_exp = t ^ (2 * m + 1) := by dsimp only [a_exp]; norm_cast
    have hpow_r2 : t ^ (a_exp + 1) = t ^ (2 * m + 2) := by
      have : a_exp + 1 = ((2 * m + 2 : ℕ) : ℝ) := by dsimp only [a_exp]; push_cast; ring
      rw [this, Real.rpow_natCast]
    rw [hscale, hpow_r1, hpow_r2]
    have hB_ge : C_tot * ‖w_star‖ ^ 2 ≤ B_fin := le_max_right _ _
    have hbound_tilde :
        ‖x_tilde‖ ^ 2 -
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • L)) x_tilde‖ ^ 2 ≤
        c₀ * t ^ (2 * m + 1) + B_fin * t ^ (2 * m + 2) := by
      dsimp only [c₀]; nlinarith [pow_nonneg ht.1 (2 * m + 2)]
    have hnonneg_rhs : 0 ≤ c₀ * t ^ (2 * m + 1) + B_fin * t ^ (2 * m + 2) :=
      add_nonneg (mul_nonneg hc₀_pos.le (pow_nonneg ht.1 _))
        (mul_nonneg hB_fin_nn (pow_nonneg ht.1 _))
    nlinarith [sq_nonneg (‖x_tilde‖⁻¹)]

end GeneralHCIndexCase

/-! ### 2. Main Theorem (`\label{prop:ODE-short}`) -/

section MainTheorem

/-- Short-time decay bound $\|e^{t\mathbf{L}}\|_2 = 1 - c t^{2m+1} + \mathcal{O}(t^{2m+2})$
whenever $\mathbf{L} \in \mathbb{C}^{n \times n}$ ($n \ge 1$) is semi-dissipative with
$m_{HC}(\mathbf{L}) = m$. -/
theorem shortTimeBound_of_hasHCIndex {n : ℕ} (hn : 0 < n) {L : Matrix (Fin n) (Fin n) ℂ}
    (hL : IsSemiDissipative L) {m : ℕ} (hm : HasHCIndex L m) :
    ∃ c eps C : ℝ, 0 < c ∧ 0 < eps ∧ 0 ≤ C ∧
      ∀ t ∈ Set.Ico (0 : ℝ) eps,
        |‖Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • L))‖ -
            (1 - c * t ^ (2 * (m : ℝ) + 1))| ≤
          C * t ^ (2 * (m : ℝ) + 1 + 1) := by
  cases m with
  | zero => simpa using shortTimeBound_of_hasHCIndex_zero hn hm
  | succ m' => exact shortTimeBound_of_hasHCIndex_succ hL hm

/-- **Proposition 1** (`\label{prop:ODE-short}`, `\eqref{short-t-decay}`):
For a semi-dissipative matrix $\mathbf{L} \in \mathbb{C}^{n \times n}$ ($n \ge 1$), $\mathbf{L}$
is asymptotically stable if and only if $\|e^{t\mathbf{L}}\|_2 = 1 - c t^a + \mathcal{O}(t^{a+1})$
for $t \in [0, \varepsilon)$ with some $a, c, \varepsilon > 0$; in this case necessarily
$a = 2 m_{HC}(\mathbf{L}) + 1$. -/
theorem prop_ode_short {n : ℕ} (hn : 0 < n) {L : Matrix (Fin n) (Fin n) ℂ}
    (hL : IsSemiDissipative L) :
    (IsAsymptoticallyStable L ↔
      ∃ a c eps C : ℝ, 0 < a ∧ 0 < c ∧ 0 < eps ∧ 0 ≤ C ∧
        ∀ t ∈ Set.Ico (0 : ℝ) eps,
          |‖Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • L))‖ - (1 - c * t ^ a)| ≤
            C * t ^ (a + 1)) ∧
    (∀ a c eps C : ℝ, 0 < a → 0 < c → 0 < eps → 0 ≤ C →
      (∀ t ∈ Set.Ico (0 : ℝ) eps,
        |‖Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • L))‖ - (1 - c * t ^ a)| ≤
          C * t ^ (a + 1)) →
      ∃ m : ℕ, HasHCIndex L m ∧ a = 2 * (m : ℝ) + 1) := by
  refine ⟨⟨fun has ↦ ?_, fun ⟨_, c, eps, C, _, hc, heps, hC, hb⟩ ↦
      isAsymptoticallyStable_of_shortTimeBound hc heps hC hb⟩,
    fun a c eps C ha hc heps hC hb ↦ ?_⟩
  · obtain ⟨m, hm⟩ := (isAsymptoticallyStable_iff_exists_hasHCIndex hL).mp has
    obtain ⟨c, eps, C, hc, heps, hC, hb⟩ := shortTimeBound_of_hasHCIndex hn hL hm
    exact ⟨2 * (m : ℝ) + 1, c, eps, C, by positivity, hc, heps, hC, hb⟩
  · have has := isAsymptoticallyStable_of_shortTimeBound hc heps hC hb
    obtain ⟨m, hm⟩ := (isAsymptoticallyStable_iff_exists_hasHCIndex hL).mp has
    obtain ⟨c', eps', C', hc', heps', hC', hb'⟩ := shortTimeBound_of_hasHCIndex hn hL hm
    exact ⟨m, hm, shortTimeBound_exponent_unique ha hc heps hC hb
      (by positivity) hc' heps' hC' hb'⟩

end MainTheorem

end Papers.arxiv_2310_19758
