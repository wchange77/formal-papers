module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Didier, Toon van Waterschoot, Simon
   Doclo, Jörg Bitzer, Pourya Behmandpoor, Henri Gode, Marc Moonen, "Distributed Multichannel
   Wiener Filtering for Wireless Acoustic Sensor Networks", arXiv:2603.09735 (v2),
   https://arxiv.org/abs/2603.09735v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2603_09735.Defs
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Centralized Multichannel Wiener Filtering and LMMSE Estimation

Completion-of-squares optimality of the linear minimum mean-square error (LMMSE) multichannel
Wiener filter (MWF), positive definiteness and invertibility of WASN spatial covariance matrices,
voice activity detection (VAD) exponential covariance averaging, and Bochner-integral second-order
moment identities for the centralized and distributed observation signal models, following
Didier et al., *Distributed Multichannel Wiener Filtering for Wireless Acoustic Sensor
Networks* (`arXiv:2603.09735v2`).

## Main declarations

* `Papers.arxiv_2603_09735.lmmseObj`, `Papers.arxiv_2603_09735.lmmseObj_eq_add_quad`,
  `Papers.arxiv_2603_09735.lmmseObj_ge_opt`, `Papers.arxiv_2603_09735.lmmseObj_eq_iff`:
  quadratic MSE objective, Wiener–Hopf completion of squares, global lower bound, and unique
  minimizer characterization for complex matrix Wiener filters.
* `Papers.arxiv_2603_09735.WASNModel.posDef_R_yy`,
  `Papers.arxiv_2603_09735.WASNModel.posDef_R_yy_local`,
  `Papers.arxiv_2603_09735.WASNModel.posDef_R_ydot`,
  `Papers.arxiv_2603_09735.WASNModel.posDef_R_ytilde_ytilde`: positive definiteness and
  invertibility (`IsUnit`) of the centralized, local, unshared-residual, and compressed
  observation spatial covariance matrices.
* `Papers.arxiv_2603_09735.WASNModel.R_ss_eq_sub`,
  `Papers.arxiv_2603_09735.WASNModel.R_ytilde_d_eq`,
  `Papers.arxiv_2603_09735.vadExpAvg`,
  `Papers.arxiv_2603_09735.vadExpAvg_isHermitian`: covariance subtraction identities and
  Hermitian-preserving VAD exponential covariance recursion.
* `Papers.arxiv_2603_09735.SignalRealization.desiredSignal_eq_central`,
  `Papers.arxiv_2603_09735.SignalRealization.obsSignal_eq`,
  `Papers.arxiv_2603_09735.SignalRealization.applyEstFilter_eq_applyCentralFilter`,
  `Papers.arxiv_2603_09735.SignalRealization.expect_central_outer`,
  `Papers.arxiv_2603_09735.SignalRealization.expect_central_desired_outer`: realization-level
  and expectation-level signal model identities under standard Lean axioms.

## Source correspondence

* `pd_dmwf2025.tex` Section II and Section III.B.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_09735

open scoped Matrix ComplexOrder

/-! ### Section 1: General LMMSE / Wiener–Hopf Completion of Squares -/

/-- Quadratic mean-square error objective
$\mathrm{tr}(\mathbf{R}_{\mathbf{dd}} - \mathbf{W}^{\mathrm{H}}\mathbf{R}_{\mathbf{yd}} -
\mathbf{R}_{\mathbf{yd}}^{\mathrm{H}}\mathbf{W} +
\mathbf{W}^{\mathrm{H}}\mathbf{R}_{\mathbf{yy}}\mathbf{W})$
for a complex linear filter $\mathbf{W} \in \mathbb{C}^{n \times D}$. -/
@[expose] def lmmseObj {n D : Type*} [Fintype n] [Fintype D]
    (Ryy : Matrix n n ℂ) (Ryd : Matrix n D ℂ) (Rdd : Matrix D D ℂ)
    (W : Matrix n D ℂ) : ℂ :=
  Matrix.trace (Rdd - Wᴴ * Ryd - Rydᴴ * W + Wᴴ * Ryy * W)

@[simp]
theorem lmmseObj_apply {n D : Type*} [Fintype n] [Fintype D]
    (Ryy : Matrix n n ℂ) (Ryd : Matrix n D ℂ) (Rdd : Matrix D D ℂ)
    (W : Matrix n D ℂ) :
    lmmseObj Ryy Ryd Rdd W =
      Matrix.trace (Rdd - Wᴴ * Ryd - Rydᴴ * W + Wᴴ * Ryy * W) := rfl

private lemma conjTranspose_inv_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {Ryy : Matrix n n ℂ} (hRyy : Ryy.PosDef) :
    (Ryy⁻¹)ᴴ = Ryy⁻¹ := by
  rw [Matrix.conjTranspose_nonsing_inv, hRyy.isHermitian.eq]

/-- Completion-of-squares identity for the complex matrix LMMSE objective (Eqs. (4)–(5) and
(18)–(19) of `pd_dmwf2025.tex`): when $\mathbf{R}_{\mathbf{yy}}$ is positive definite, the
quadratic objective decomposes around the Wiener filter
$\mathbf{W}_* = \mathbf{R}_{\mathbf{yy}}^{-1}\mathbf{R}_{\mathbf{yd}}$. -/
theorem lmmseObj_eq_add_quad {n D : Type*} [Fintype n] [Fintype D] [DecidableEq n]
    {Ryy : Matrix n n ℂ} (hRyy : Ryy.PosDef) (Ryd : Matrix n D ℂ) (Rdd : Matrix D D ℂ)
    (W : Matrix n D ℂ) :
    lmmseObj Ryy Ryd Rdd W =
      lmmseObj Ryy Ryd Rdd (Ryy⁻¹ * Ryd) +
        Matrix.trace ((W - Ryy⁻¹ * Ryd)ᴴ * Ryy * (W - Ryy⁻¹ * Ryd)) := by
  let _ : Invertible Ryy := hRyy.isUnit.invertible
  set Wopt : Matrix n D ℂ := Ryy⁻¹ * Ryd
  have hRyyWopt : Ryy * Wopt = Ryd := by
    simp [Wopt, ← Matrix.mul_assoc]
  have hWoptRyy : Woptᴴ * Ryy = Rydᴴ := by
    calc Woptᴴ * Ryy = Rydᴴ * (Ryy⁻¹)ᴴ * Ryy := by simp [Wopt, Matrix.conjTranspose_mul]
      _ = Rydᴴ * Ryy⁻¹ * Ryy := by rw [conjTranspose_inv_of_posDef hRyy]
      _ = Rydᴴ := by simp [Matrix.mul_assoc]
  have hWoptQuad : Woptᴴ * Ryy * Wopt = Rydᴴ * Wopt := by
    rw [hWoptRyy]
  have hSym : Woptᴴ * Ryd = Rydᴴ * Wopt := by
    rw [← hWoptRyy, ← hRyyWopt, ← Matrix.mul_assoc]
  have hQuad :
      (W - Wopt)ᴴ * Ryy * (W - Wopt) =
        Wᴴ * Ryy * W - Wᴴ * Ryd - Rydᴴ * W + Rydᴴ * Wopt := by
    calc (W - Wopt)ᴴ * Ryy * (W - Wopt)
        = (Wᴴ - Woptᴴ) * (Ryy * W - Ryy * Wopt) := by
          rw [Matrix.conjTranspose_sub, Matrix.mul_assoc, Matrix.mul_sub]
      _ = Wᴴ * (Ryy * W) - Wᴴ * (Ryy * Wopt) - Woptᴴ * (Ryy * W) + Woptᴴ * (Ryy * Wopt) := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]
          abel_nf
      _ = Wᴴ * Ryy * W - Wᴴ * Ryd - Rydᴴ * W + Rydᴴ * Wopt := by
          rw [← Matrix.mul_assoc Wᴴ Ryy W, hRyyWopt, ← Matrix.mul_assoc Woptᴴ Ryy W, hWoptRyy,
            hSym]
  simp only [lmmseObj_apply, ← Matrix.trace_add]
  congr 1
  rw [hQuad, hWoptQuad, hSym]
  abel_nf

/-- Global optimality of the Wiener filter $\mathbf{R}_{\mathbf{yy}}^{-1}\mathbf{R}_{\mathbf{yd}}$
with respect to the real part of the quadratic MSE objective. -/
theorem lmmseObj_ge_opt {n D : Type*} [Fintype n] [Fintype D] [DecidableEq n]
    {Ryy : Matrix n n ℂ} (hRyy : Ryy.PosDef) (Ryd : Matrix n D ℂ) (Rdd : Matrix D D ℂ)
    (W : Matrix n D ℂ) :
    (lmmseObj Ryy Ryd Rdd (Ryy⁻¹ * Ryd)).re ≤ (lmmseObj Ryy Ryd Rdd W).re := by
  rw [lmmseObj_eq_add_quad hRyy Ryd Rdd W, Complex.add_re]
  have hpsd : ((W - Ryy⁻¹ * Ryd)ᴴ * Ryy * (W - Ryy⁻¹ * Ryd)).PosSemidef :=
    hRyy.posSemidef.conjTranspose_mul_mul_same (W - Ryy⁻¹ * Ryd)
  have htr : 0 ≤ (Matrix.trace ((W - Ryy⁻¹ * Ryd)ᴴ * Ryy * (W - Ryy⁻¹ * Ryd))).re :=
    (Complex.nonneg_iff.mp hpsd.trace_nonneg).1
  linarith

/-- Strict convexity / uniqueness of the Wiener filter: the LMMSE objective attains its minimum
at $\mathbf{W}$ if and only if
$\mathbf{W} = \mathbf{R}_{\mathbf{yy}}^{-1}\mathbf{R}_{\mathbf{yd}}$. -/
theorem lmmseObj_eq_iff {n D : Type*} [Fintype n] [Fintype D] [DecidableEq n]
    {Ryy : Matrix n n ℂ} (hRyy : Ryy.PosDef) (Ryd : Matrix n D ℂ) (Rdd : Matrix D D ℂ)
    (W : Matrix n D ℂ) :
    lmmseObj Ryy Ryd Rdd W = lmmseObj Ryy Ryd Rdd (Ryy⁻¹ * Ryd) ↔ W = Ryy⁻¹ * Ryd := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  rw [lmmseObj_eq_add_quad hRyy Ryd Rdd W] at h
  have htr0 : Matrix.trace ((W - Ryy⁻¹ * Ryd)ᴴ * Ryy * (W - Ryy⁻¹ * Ryd)) = 0 := by
    simpa using h
  set Δ : Matrix n D ℂ := W - Ryy⁻¹ * Ryd
  have hdiag : ∀ d : D, ((Δᴴ * Ryy * Δ) d d).re = 0 := by
    have hsum : ∑ d : D, ((Δᴴ * Ryy * Δ) d d).re = 0 := by
      have hre := congrArg Complex.re htr0
      simpa [Matrix.trace, Complex.add_re] using hre
    intro d
    refine (Finset.sum_eq_zero_iff_of_nonneg fun d' _ ↦ ?_).mp hsum d (Finset.mem_univ d)
    let col : n → ℂ := fun i ↦ Δ i d'
    have hqf : (Δᴴ * Ryy * Δ) d' d' = star col ⬝ᵥ (Ryy *ᵥ col) := by
      simp only [col, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
        Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      rfl
    rw [hqf]
    exact (Complex.nonneg_iff.mp (hRyy.posSemidef.dotProduct_mulVec_nonneg col)).1
  have hΔ : Δ = 0 := by
    ext i d
    let col : n → ℂ := fun r ↦ Δ r d
    have hcol : col = 0 := by
      by_contra hne
      have hpos := hRyy.dotProduct_mulVec_pos hne
      have hqf : (Δᴴ * Ryy * Δ) d d = star col ⬝ᵥ (Ryy *ᵥ col) := by
        simp only [col, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
          Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        rfl
      have hre0 := hdiag d
      rw [hqf] at hre0
      exact absurd hre0 (ne_of_gt (Complex.pos_iff.mp hpos).1)
    exact congrFun hcol i
  exact sub_eq_zero.mp hΔ

/-! ### Section 2: Positive Definiteness of WASN Spatial Covariance Matrices -/

private lemma posDef_fromBlocks_diag {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℂ} {B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.fromBlocks A 0 0 B).PosDef := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext (i | i) (j | j) <;> simp [hA.isHermitian.apply, hB.isHermitian.apply]
  · set xl : m → ℂ := fun i ↦ x (Sum.inl i)
    set xr : n → ℂ := fun j ↦ x (Sum.inr j)
    have hquad :
        star x ⬝ᵥ (Matrix.fromBlocks A 0 0 B *ᵥ x) =
          star xl ⬝ᵥ (A *ᵥ xl) + star xr ⬝ᵥ (B *ᵥ xr) := by
      simp [xl, xr, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.mul_sum]
    rw [hquad]
    have hnl : 0 ≤ star xl ⬝ᵥ (A *ᵥ xl) := hA.posSemidef.dotProduct_mulVec_nonneg xl
    have hnr : 0 ≤ star xr ⬝ᵥ (B *ᵥ xr) := hB.posSemidef.dotProduct_mulVec_nonneg xr
    by_cases hxl : xl = 0
    · have hxr : xr ≠ 0 := by
        intro hxr0
        apply hx
        ext (i | j)
        · exact congrFun hxl i
        · exact congrFun hxr0 j
      exact add_pos_of_nonneg_of_pos hnl (hB.dotProduct_mulVec_pos hxr)
    · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hxl) hnr

private lemma posDef_blockDiagonal' {ι : Type*} [Finite ι] [DecidableEq ι]
    {m : ι → Type*} [∀ i, Finite (m i)]
    {M : ∀ i, Matrix (m i) (m i) ℂ} (hM : ∀ i, (M i).PosDef) :
    (Matrix.blockDiagonal' M).PosDef := by
  have := Fintype.ofFinite ι
  have := fun i ↦ Fintype.ofFinite (m i)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hij : i = j
    · subst hij
      simp [(hM i).isHermitian.apply]
    · simp [Matrix.blockDiagonal', hij, Ne.symm hij]
  · have hquad :
        star x ⬝ᵥ (Matrix.blockDiagonal' M *ᵥ x) =
          ∑ i : ι, star (fun a ↦ x ⟨i, a⟩) ⬝ᵥ (M i *ᵥ fun a ↦ x ⟨i, a⟩) := by
      simp [dotProduct, Matrix.mulVec, Matrix.blockDiagonal', Fintype.sum_sigma, Finset.mul_sum]
    rw [hquad]
    have hne : ∃ i : ι, (fun a ↦ x ⟨i, a⟩) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx
      ext ⟨i, a⟩
      exact congrFun (hall i) a
    obtain ⟨i₀, hi₀⟩ := hne
    exact Finset.sum_pos'
      (fun i _ ↦ (hM i).posSemidef.dotProduct_mulVec_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, (hM i₀).dotProduct_mulVec_pos hi₀⟩

namespace WASNModel

variable {K : ℕ} {cfg : WASNConfig K} (mod : WASNModel cfg)

/-- The diagonal latent speech covariance matrix $\mathbf{R}_{\mathbf{ss}}^{\mathrm{lat}}$
is positive definite. -/
theorem posDef_R_ss_lat : mod.R_ss_lat.PosDef :=
  Matrix.PosDef.diagonal fun s ↦ Complex.pos_iff.mpr ⟨mod.hSpeechPower s, rfl⟩

/-- The diagonal latent noise covariance matrix $\mathbf{R}_{\mathbf{nn}}^{\mathrm{lat}}$
is positive definite. -/
theorem posDef_R_nn_lat : mod.R_nn_lat.PosDef :=
  Matrix.PosDef.diagonal fun n ↦ Complex.pos_iff.mpr ⟨mod.hNoisePower n, rfl⟩

/-- The combined latent source covariance matrix $\mathbf{R}_{\mathbf{xx}}^{\mathrm{lat}}$
is positive definite. -/
theorem posDef_R_xx_lat : mod.R_xx_lat.PosDef :=
  posDef_fromBlocks_diag mod.posDef_R_ss_lat mod.posDef_R_nn_lat

/-- The network-wide block-diagonal self-noise covariance matrix $\mathbf{R}_{\mathbf{vv}}$
is positive definite. -/
theorem posDef_R_vv : mod.R_vv.PosDef :=
  posDef_blockDiagonal' mod.hSelfNoisePosDef

/-- The centralized received signal covariance matrix $\mathbf{R}_{\mathbf{yy}}$ is positive
definite (Section II.C of `pd_dmwf2025.tex`). -/
theorem posDef_R_yy : mod.R_yy.PosDef := by
  have hss : mod.R_ss.PosSemidef :=
    mod.posDef_R_ss_lat.posSemidef.mul_mul_conjTranspose_same (centralizedSpeechSteering cfg mod.A)
  have hnn : mod.R_nn.PosSemidef :=
    mod.posDef_R_nn_lat.posSemidef.mul_mul_conjTranspose_same (centralizedNoiseSteering cfg mod.B)
  exact mod.posDef_R_vv.posSemidef_add (hss.add hnn)

/-- The centralized received signal covariance matrix $\mathbf{R}_{\mathbf{yy}}$ is invertible. -/
theorem isUnit_R_yy : IsUnit mod.R_yy :=
  mod.posDef_R_yy.isUnit

/-- The local received signal covariance matrix $\mathbf{R}_{\mathbf{y}_q\mathbf{y}_q}$ at
node $q$ is positive definite. -/
theorem posDef_R_yy_local (q : Fin K) : (mod.R_yy_local q).PosDef := by
  have hsig :
      (localSteering mod.A mod.B q * mod.R_xx_lat *
        (localSteering mod.A mod.B q)ᴴ).PosSemidef :=
    mod.posDef_R_xx_lat.posSemidef.mul_mul_conjTranspose_same (localSteering mod.A mod.B q)
  exact (mod.hSelfNoisePosDef q).posSemidef_add hsig

/-- The local received signal covariance matrix $\mathbf{R}_{\mathbf{y}_q\mathbf{y}_q}$ at
node $q$ is invertible. -/
theorem isUnit_R_yy_local (q : Fin K) : IsUnit (mod.R_yy_local q) :=
  (mod.posDef_R_yy_local q).isUnit

/-- The local unshared residual covariance matrix
$\mathbf{R}_{\dot{\mathbf{y}}_q\dot{\mathbf{y}}_q}$ at node $q$ is positive definite. -/
theorem posDef_R_ydot_local (q : Fin K) : (mod.R_ydot_local q).PosDef := by
  have hsig :
      (unsharedLocalSteering cfg mod.A mod.B q * mod.R_xx_lat *
        (unsharedLocalSteering cfg mod.A mod.B q)ᴴ).PosSemidef :=
    mod.posDef_R_xx_lat.posSemidef.mul_mul_conjTranspose_same
      (unsharedLocalSteering cfg mod.A mod.B q)
  exact (mod.hSelfNoisePosDef q).posSemidef_add hsig

/-- The network-wide block-diagonal unshared residual covariance matrix
$\mathbf{R}_{\dot{\mathbf{y}}\dot{\mathbf{y}}}$ is positive definite. -/
theorem posDef_R_ydot : mod.R_ydot.PosDef :=
  posDef_blockDiagonal' mod.posDef_R_ydot_local

/-- The network-wide unshared residual covariance matrix
$\mathbf{R}_{\dot{\mathbf{y}}\dot{\mathbf{y}}}$ is invertible. -/
theorem isUnit_R_ydot : IsUnit mod.R_ydot :=
  mod.posDef_R_ydot.isUnit

private lemma liftMatrix_mulVec_eq_zero
    (P : ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ)
    (hP : ∀ q : Fin K, Function.Injective (P q).mulVec) (k : Fin K)
    {w : ObsIdx cfg k → ℂ} (hw : (liftMatrix cfg P k) *ᵥ w = 0) :
    w = 0 := by
  have hlocal : ∀ m : Fin (cfg.M k), w (Sum.inl m) = 0 := by
    intro m
    have hkm := congrFun hw ⟨k, m⟩
    have hval : ((liftMatrix cfg P k) *ᵥ w) ⟨k, m⟩ = w (Sum.inl m) := by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma,
        liftMatrix_apply_inl, liftMatrix_apply_inr, fun x : {q : Fin K // q ≠ k} ↦ x.2.symm]
    rwa [hval] at hkm
  have hremote : ∀ (q : {q : Fin K // q ≠ k}) (r : Fin (numShared cfg q.1)),
      w (Sum.inr ⟨q, r⟩) = 0 := by
    intro q r
    let v : Fin (numShared cfg q.1) → ℂ := fun r' ↦ w (Sum.inr ⟨q, r'⟩)
    have hPv : (P q.1) *ᵥ v = 0 := by
      ext m'
      have hqm := congrFun hw ⟨q.1, m'⟩
      have hval : ((liftMatrix cfg P k) *ᵥ w) ⟨q.1, m'⟩ = ((P q.1) *ᵥ v) m' := by
        simp only [v, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma,
          liftMatrix_apply_inl, liftMatrix_apply_inr, q.2, ↓reduceDIte, zero_mul,
          Finset.sum_const_zero, zero_add]
        rw [Finset.sum_eq_single q]
        · simp
        · intro q' _ hq'
          have hne : q.1 ≠ q'.1 := fun heq ↦ hq' (Subtype.ext heq.symm)
          simp [hne]
        · intro hmem
          exact absurd (Finset.mem_univ q) hmem
      rwa [hval] at hqm
    have hv0 : v = 0 := ((hP q.1).eq_iff' (Matrix.mulVec_zero (P q.1))).mp hPv
    exact congrFun hv0 r
  ext (m | ⟨q, r⟩)
  · exact hlocal m
  · exact hremote q r

private lemma liftMatrix_mulVec_injective
    (P : ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ)
    (hP : ∀ q : Fin K, Function.Injective (P q).mulVec) (k : Fin K) :
    Function.Injective (liftMatrix cfg P k).mulVec := by
  intro w₁ w₂ hw
  have hsub : (liftMatrix cfg P k) *ᵥ (w₁ - w₂) = 0 := by
    rw [Matrix.mulVec_sub, hw, sub_self]
  exact sub_eq_zero.mp (liftMatrix_mulVec_eq_zero P hP k hsub)

/-- When every node's fusion matrix $\overline{\mathbf{P}}_q$ has full column rank, the
compressed observation covariance matrix
$\mathbf{R}_{\tilde{\mathbf{y}}_k\tilde{\mathbf{y}}_k} =
\mathbf{D}_k^{\mathrm{H}}\mathbf{R}_{\mathbf{yy}}\mathbf{D}_k$ is positive definite. -/
theorem posDef_R_ytilde_ytilde
    (P : ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ)
    (hP : ∀ q : Fin K, Function.Injective (P q).mulVec) (k : Fin K) :
    (mod.R_ytilde_ytilde P k).PosDef :=
  mod.posDef_R_yy.conjTranspose_mul_mul_same (liftMatrix_mulVec_injective P hP k)

/-- Invertibility of $\mathbf{R}_{\tilde{\mathbf{y}}_k\tilde{\mathbf{y}}_k}$ under
full-column-rank fusion matrices. -/
theorem isUnit_R_ytilde_ytilde
    (P : ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ)
    (hP : ∀ q : Fin K, Function.Injective (P q).mulVec) (k : Fin K) :
    IsUnit (mod.R_ytilde_ytilde P k) :=
  (mod.posDef_R_ytilde_ytilde P hP k).isUnit

/-- The centralized MWF
$\hat{\mathbf{W}}_k = \mathbf{R}_{\mathbf{yy}}^{-1}\mathbf{R}_{\mathbf{y}\mathbf{d}_k}$
is the unique minimizer of the centralized LMMSE objective (Eqs. (4)–(5)). -/
theorem centralizedMWF_eq_iff (Rdd : Matrix (Fin cfg.D) (Fin cfg.D) ℂ) (k : Fin K)
    (W : Matrix (SensorIdx cfg) (Fin cfg.D) ℂ) :
    lmmseObj mod.R_yy (mod.R_yd k) Rdd W =
      lmmseObj mod.R_yy (mod.R_yd k) Rdd (mod.centralizedMWF k) ↔
        W = mod.centralizedMWF k :=
  lmmseObj_eq_iff mod.posDef_R_yy (mod.R_yd k) Rdd W

/-- Under full-column-rank fusion matrices, the dMWF estimation filter
$\tilde{\mathbf{W}}_k = \mathbf{R}_{\tilde{\mathbf{y}}_k\tilde{\mathbf{y}}_k}^{-1}
\mathbf{R}_{\tilde{\mathbf{y}}_k\mathbf{d}_k}$ is the unique minimizer of the local LMMSE
objective (Eqs. (18)–(19)). -/
theorem dmwfEstFilter_eq_iff
    (P : ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ)
    (hP : ∀ q : Fin K, Function.Injective (P q).mulVec)
    (Rdd : Matrix (Fin cfg.D) (Fin cfg.D) ℂ) (k : Fin K)
    (Wtilde : Matrix (ObsIdx cfg k) (Fin cfg.D) ℂ) :
    lmmseObj (mod.R_ytilde_ytilde P k) (mod.R_ytilde_d P k) Rdd Wtilde =
      lmmseObj (mod.R_ytilde_ytilde P k) (mod.R_ytilde_d P k) Rdd (mod.dmwfEstFilter P k) ↔
        Wtilde = mod.dmwfEstFilter P k :=
  lmmseObj_eq_iff (mod.posDef_R_ytilde_ytilde P hP k) (mod.R_ytilde_d P k) Rdd Wtilde

/-! ### Section 3: Covariance Subtraction Identities and VAD Exponential Averaging -/

/-- Decomposition $\mathbf{R}_{\mathbf{ss}} = \mathbf{R}_{\mathbf{yy}} -
\mathbf{R}_{\mathbf{nn}} - \mathbf{R}_{\mathbf{vv}}$ under uncorrelated speech, noise, and
self-noise (Section II.C of `pd_dmwf2025.tex`). -/
theorem R_ss_eq_sub :
    mod.R_ss = mod.R_yy - mod.R_nn - mod.R_vv := by
  change mod.R_ss = (mod.R_ss + mod.R_nn + mod.R_vv) - mod.R_nn - mod.R_vv
  abel

/-- Lifting compatibility $\mathbf{D}_k \tilde{\mathbf{E}}_k = \mathbf{E}_k$ between the
dMWF desired-channel selector and the centralized desired-channel selector. -/
theorem liftMatrix_mul_estDesiredSel
    (P : ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ) (k : Fin K) :
    liftMatrix cfg P k * estDesiredSel cfg k = centralDesiredSel cfg k := by
  ext ⟨k', m'⟩ d
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, estDesiredSel_apply_inr, mul_zero,
    Finset.sum_const_zero, add_zero, liftMatrix_apply_inl, estDesiredSel_apply_inl,
    centralDesiredSel_apply]
  by_cases hk : k' = k
  · subst hk
    simp only [↓reduceDIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, true_and]
  · simp [hk]

/-- Compressed cross-covariance identity
$\mathbf{R}_{\tilde{\mathbf{y}}_k\mathbf{d}_k} =
(\mathbf{D}_k^{\mathrm{H}}\mathbf{R}_{\mathbf{ss}}\mathbf{D}_k)\tilde{\mathbf{E}}_k$
(Eq. (23) of `pd_dmwf2025.tex`). -/
theorem R_ytilde_d_eq
    (P : ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ) (k : Fin K) :
    mod.R_ytilde_d P k =
      ((liftMatrix cfg P k)ᴴ * mod.R_ss * liftMatrix cfg P k) * estDesiredSel cfg k := by
  change (liftMatrix cfg P k)ᴴ * (mod.R_ss * centralDesiredSel cfg k) =
    ((liftMatrix cfg P k)ᴴ * mod.R_ss * liftMatrix cfg P k) * estDesiredSel cfg k
  rw [← liftMatrix_mul_estDesiredSel P k]
  simp only [Matrix.mul_assoc]

end WASNModel

/-- Exponential averaging recursion
$\mathbf{R}[t] = \beta \mathbf{R}[t - 1] + (1 - \beta)\mathbf{y}\mathbf{y}^{\mathrm{H}}$
for VAD-based spatial covariance matrix estimation with forgetting factor $\beta \in \mathbb{R}$
(Eq. (8) of `pd_dmwf2025.tex`). -/
@[expose] def vadExpAvg {n : Type*} (β : ℝ) (R_prev yyH : Matrix n n ℂ) : Matrix n n ℂ :=
  (β : ℂ) • R_prev + ((1 - β : ℝ) : ℂ) • yyH

@[simp]
theorem vadExpAvg_apply {n : Type*} (β : ℝ) (R_prev yyH : Matrix n n ℂ) :
    vadExpAvg β R_prev yyH = (β : ℂ) • R_prev + ((1 - β : ℝ) : ℂ) • yyH := rfl

/-- The VAD exponential averaging update preserves Hermitian symmetry. -/
theorem vadExpAvg_isHermitian {n : Type*} (β : ℝ) {R_prev yyH : Matrix n n ℂ}
    (hPrev : R_prev.IsHermitian) (hyy : yyH.IsHermitian) :
    (vadExpAvg β R_prev yyH).IsHermitian := by
  simp only [vadExpAvg_apply, Matrix.IsHermitian, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hPrev.eq, hyy.eq]

/-- For $0 \le \beta \le 1$, the VAD exponential averaging update preserves positive
semidefiniteness. -/
theorem vadExpAvg_posSemidef {n : Type*} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {R_prev yyH : Matrix n n ℂ} (hPrev : R_prev.PosSemidef) (hyy : yyH.PosSemidef) :
    (vadExpAvg β R_prev yyH).PosSemidef := by
  have h1 : (β : ℂ) • R_prev = β • R_prev := by
    ext i j; simp [Complex.real_smul]
  have h2 : ((1 - β : ℝ) : ℂ) • yyH = (1 - β) • yyH := by
    ext i j; simp [Complex.real_smul]
  rw [vadExpAvg_apply, h1, h2]
  exact (hPrev.smul hβ0).add (hyy.smul (sub_nonneg.mpr hβ1))

/-! ### Section 4: Expectation-Level Signal Model Identities -/

namespace SignalRealization

variable {K : ℕ} {cfg : WASNConfig K} {mod : WASNModel cfg} {Ω : Type*}
  [MeasureTheory.MeasureSpace Ω] {μ : MeasureTheory.Measure Ω}
  (sig : SignalRealization mod Ω μ)

/-- Equivalence
$\mathbf{d}_k(\omega) = \mathbf{E}_k^{\mathrm{T}}(\mathbf{A}\mathbf{s}^{\mathrm{lat}}(\omega))$
between local and centralized desired signal extraction (Eq. (3) of `pd_dmwf2025.tex`). -/
theorem desiredSignal_eq_central (k : Fin K) (ω : Ω) :
    sig.desiredSignal k ω =
      (centralDesiredSel cfg k)ᵀ *ᵥ (centralizedSpeechSteering cfg mod.A *ᵥ sig.s_lat ω) := by
  ext d
  change ((localDesiredSel cfg k)ᵀ *ᵥ (mod.A k *ᵥ sig.s_lat ω)) d = _
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    localDesiredSel_apply, centralDesiredSel_apply, centralizedSpeechSteering_apply,
    Fintype.sum_sigma]
  rw [Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'
    simp [hk']
  · intro hmem
    exact absurd (Finset.mem_univ k) hmem

/-- Local sensor component of the node-$k$ observation vector $\tilde{\mathbf{y}}_k(\omega)$
(Eqs. (16)–(17) of `pd_dmwf2025.tex`). -/
@[simp]
theorem obsSignal_apply_inl
    (P : ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ)
    (k : Fin K) (ω : Ω) (m : Fin (cfg.M k)) :
    sig.obsSignal P k ω (Sum.inl m) = sig.localSignal k ω m := by
  change ((liftMatrix cfg P k)ᴴ *ᵥ sig.centralSignal ω) (Sum.inl m) = _
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    liftMatrix_apply_inl, Fintype.sum_sigma]
  rw [Finset.sum_eq_single k]
  · simp only [↓reduceDIte, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  · intro k' _ hk'
    simp [hk']
  · intro hmem
    exact absurd (Finset.mem_univ k) hmem

/-- Incoming fused signal component of the node-$k$ observation vector
$\tilde{\mathbf{y}}_k(\omega)$ (Eqs. (16)–(17) of `pd_dmwf2025.tex`). -/
@[simp]
theorem obsSignal_apply_inr
    (P : ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ)
    (k : Fin K) (ω : Ω) (q : {q : Fin K // q ≠ k}) (r : Fin (numShared cfg q.1)) :
    sig.obsSignal P k ω (Sum.inr ⟨q, r⟩) = sig.fusedSignal P q.1 ω r := by
  change ((liftMatrix cfg P k)ᴴ *ᵥ sig.centralSignal ω) (Sum.inr ⟨q, r⟩) =
    ((P q.1)ᴴ *ᵥ sig.localSignal q.1 ω) r
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    liftMatrix_apply_inr, Fintype.sum_sigma]
  rw [Finset.sum_eq_single q.1]
  · simp only [↓reduceDIte]
    rfl
  · intro k' _ hk'
    simp [hk']
  · intro hmem
    exact absurd (Finset.mem_univ q.1) hmem

/-- Block decomposition $\tilde{\mathbf{y}}_k(\omega) =
[\mathbf{y}_k(\omega)^{\mathrm{T}} \mid \tilde{\mathbf{z}}_{-k}(\omega)^{\mathrm{T}}]^{\mathrm{T}}$
of the observation vector at node $k$ (Eqs. (16)–(17) of `pd_dmwf2025.tex`). -/
theorem obsSignal_eq
    (P : ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ)
    (k : Fin K) (ω : Ω) :
    (∀ m : Fin (cfg.M k), sig.obsSignal P k ω (Sum.inl m) = sig.localSignal k ω m) ∧
      (∀ (q : {q : Fin K // q ≠ k}) (r : Fin (numShared cfg q.1)),
        sig.obsSignal P k ω (Sum.inr ⟨q, r⟩) = sig.fusedSignal P q.1 ω r) :=
  ⟨fun m ↦ sig.obsSignal_apply_inl P k ω m, fun q r ↦ sig.obsSignal_apply_inr P k ω q r⟩

/-- Equivalence $\tilde{\mathbf{W}}_k^{\mathrm{H}}\tilde{\mathbf{y}}_k(\omega) =
(\mathbf{D}_k\tilde{\mathbf{W}}_k)^{\mathrm{H}}\mathbf{y}(\omega)$ between applying a dMWF
estimation filter and applying its lifted network-wide filter. -/
theorem applyEstFilter_eq_applyCentralFilter {k : Fin K}
    (P : ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ)
    (Wtilde : Matrix (ObsIdx cfg k) (Fin cfg.D) ℂ) (ω : Ω) :
    sig.applyEstFilter P Wtilde ω = sig.applyCentralFilter (liftMatrix cfg P k * Wtilde) ω := by
  change Wtildeᴴ *ᵥ ((liftMatrix cfg P k)ᴴ *ᵥ sig.centralSignal ω) =
    (liftMatrix cfg P k * Wtilde)ᴴ *ᵥ sig.centralSignal ω
  simp only [Matrix.mulVec_mulVec, Matrix.conjTranspose_mul]

private noncomputable def speechComp (i : SensorIdx cfg) (ω : Ω) : ℂ :=
  (centralizedSpeechSteering cfg mod.A *ᵥ sig.s_lat ω) i

private noncomputable def noiseComp (i : SensorIdx cfg) (ω : Ω) : ℂ :=
  (centralizedNoiseSteering cfg mod.B *ᵥ sig.n_lat ω) i

private def selfNoiseComp (i : SensorIdx cfg) (ω : Ω) : ℂ :=
  sig.v ω i.1 i.2

private lemma centralSignal_eq_add (i : SensorIdx cfg) (ω : Ω) :
    sig.centralSignal ω i = sig.speechComp i ω + sig.noiseComp i ω + sig.selfNoiseComp i ω := by
  rcases i with ⟨k, m⟩
  change (mod.A k *ᵥ sig.s_lat ω + mod.B k *ᵥ sig.n_lat ω + sig.v ω k) m =
    speechComp sig ⟨k, m⟩ ω + noiseComp sig ⟨k, m⟩ ω + selfNoiseComp sig ⟨k, m⟩ ω
  simp [speechComp, noiseComp, selfNoiseComp, Matrix.mulVec, dotProduct]

private lemma integrable_star_fn {f : Ω → ℂ} (hf : MeasureTheory.Integrable f μ) :
    MeasureTheory.Integrable (fun ω ↦ star (f ω)) μ :=
  Complex.conjCLE.toContinuousLinearMap.integrable_comp hf

private lemma integral_add_fn (f g : Ω → ℂ)
    (hf : MeasureTheory.Integrable f μ) (hg : MeasureTheory.Integrable g μ) :
    ∫ ω, (f ω + g ω) ∂μ = (∫ ω, f ω ∂μ) + (∫ ω, g ω ∂μ) :=
  MeasureTheory.integral_add hf hg

private lemma integrable_finset_sum_complex {ι : Type*} (s : Finset ι)
    {f : ι → Ω → ℂ} (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    MeasureTheory.Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_complex {ι : Type*} (s : Finset ι)
    {f : ι → Ω → ℂ} (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add_fn (f a) (fun ω ↦ ∑ i ∈ s, f i ω)
      (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_complex s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_star_eq_zero {f : Ω → ℂ}
    (h0 : ∫ ω, f ω ∂μ = 0) : ∫ ω, star (f ω) ∂μ = 0 := by
  rw [Complex.star_def, integral_conj, h0, map_zero]

private lemma integrable_speech_speech (i j : SensorIdx cfg) :
    MeasureTheory.Integrable (fun ω ↦ sig.speechComp i ω * star (sig.speechComp j ω)) μ := by
  have hexp : (fun ω ↦ sig.speechComp i ω * star (sig.speechComp j ω)) =
      fun ω ↦ ∑ s₁ : Fin cfg.Q_s, ∑ s₂ : Fin cfg.Q_s,
        (centralizedSpeechSteering cfg mod.A i s₁ *
          star (centralizedSpeechSteering cfg mod.A j s₂)) *
          (sig.s_lat ω s₁ * star (sig.s_lat ω s₂)) := by
    ext ω
    simp only [speechComp, Matrix.mulVec, dotProduct, star_sum, star_mul',
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦ ?_
    ring
  rw [hexp]
  refine integrable_finset_sum_complex _ fun s₁ _ ↦
    integrable_finset_sum_complex _ fun s₂ _ ↦ ?_
  exact (sig.int_ss s₁ s₂).const_mul _

private lemma integrable_noise_noise (i j : SensorIdx cfg) :
    MeasureTheory.Integrable (fun ω ↦ sig.noiseComp i ω * star (sig.noiseComp j ω)) μ := by
  have hexp : (fun ω ↦ sig.noiseComp i ω * star (sig.noiseComp j ω)) =
      fun ω ↦ ∑ n₁ : Fin cfg.Q_n, ∑ n₂ : Fin cfg.Q_n,
        (centralizedNoiseSteering cfg mod.B i n₁ *
          star (centralizedNoiseSteering cfg mod.B j n₂)) *
          (sig.n_lat ω n₁ * star (sig.n_lat ω n₂)) := by
    ext ω
    simp only [noiseComp, Matrix.mulVec, dotProduct, star_sum, star_mul',
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦ ?_
    ring
  rw [hexp]
  refine integrable_finset_sum_complex _ fun n₁ _ ↦
    integrable_finset_sum_complex _ fun n₂ _ ↦ ?_
  exact (sig.int_nn n₁ n₂).const_mul _

private lemma integrable_speech_noise (i j : SensorIdx cfg) :
    MeasureTheory.Integrable (fun ω ↦ sig.speechComp i ω * star (sig.noiseComp j ω)) μ := by
  have hexp : (fun ω ↦ sig.speechComp i ω * star (sig.noiseComp j ω)) =
      fun ω ↦ ∑ s : Fin cfg.Q_s, ∑ n : Fin cfg.Q_n,
        (centralizedSpeechSteering cfg mod.A i s *
          star (centralizedNoiseSteering cfg mod.B j n)) *
          (sig.s_lat ω s * star (sig.n_lat ω n)) := by
    ext ω
    simp only [speechComp, noiseComp, Matrix.mulVec, dotProduct, star_sum, star_mul',
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [hexp]
  refine integrable_finset_sum_complex _ fun s _ ↦
    integrable_finset_sum_complex _ fun n _ ↦ ?_
  exact (sig.int_sn s n).const_mul _

private lemma integrable_speech_selfNoise (i j : SensorIdx cfg) :
    MeasureTheory.Integrable (fun ω ↦ sig.speechComp i ω * star (sig.selfNoiseComp j ω)) μ := by
  have hexp : (fun ω ↦ sig.speechComp i ω * star (sig.selfNoiseComp j ω)) =
      fun ω ↦ ∑ s : Fin cfg.Q_s,
        centralizedSpeechSteering cfg mod.A i s * (sig.s_lat ω s * star (sig.v ω j.1 j.2)) := by
    ext ω
    simp only [speechComp, selfNoiseComp, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  rw [hexp]
  refine integrable_finset_sum_complex _ fun s _ ↦ ?_
  exact (sig.int_sv s j.1 j.2).const_mul _

private lemma integrable_noise_selfNoise (i j : SensorIdx cfg) :
    MeasureTheory.Integrable (fun ω ↦ sig.noiseComp i ω * star (sig.selfNoiseComp j ω)) μ := by
  have hexp : (fun ω ↦ sig.noiseComp i ω * star (sig.selfNoiseComp j ω)) =
      fun ω ↦ ∑ n : Fin cfg.Q_n,
        centralizedNoiseSteering cfg mod.B i n * (sig.n_lat ω n * star (sig.v ω j.1 j.2)) := by
    ext ω
    simp only [noiseComp, selfNoiseComp, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  rw [hexp]
  refine integrable_finset_sum_complex _ fun n _ ↦ ?_
  exact (sig.int_nv n j.1 j.2).const_mul _

private lemma integral_speech_speech (i j : SensorIdx cfg) :
    ∫ ω, sig.speechComp i ω * star (sig.speechComp j ω) ∂μ = mod.R_ss i j := by
  have hexp : (fun ω ↦ sig.speechComp i ω * star (sig.speechComp j ω)) =
      fun ω ↦ ∑ s₁ : Fin cfg.Q_s, ∑ s₂ : Fin cfg.Q_s,
        (centralizedSpeechSteering cfg mod.A i s₁ *
          star (centralizedSpeechSteering cfg mod.A j s₂)) *
          (sig.s_lat ω s₁ * star (sig.s_lat ω s₂)) := by
    ext ω
    simp only [speechComp, Matrix.mulVec, dotProduct, star_sum, star_mul',
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦ ?_
    ring
  rw [hexp, integral_finset_sum_complex _ fun s₁ _ ↦
    integrable_finset_sum_complex _ fun s₂ _ ↦ (sig.int_ss s₁ s₂).const_mul _]
  simp_rw [integral_finset_sum_complex _ fun s₂ _ ↦ (sig.int_ss _ s₂).const_mul _,
    MeasureTheory.integral_const_mul, sig.cov_ss]
  change ∑ s₁, ∑ s₂,
      centralizedSpeechSteering cfg mod.A i s₁ * star (centralizedSpeechSteering cfg mod.A j s₂) *
        mod.R_ss_lat s₁ s₂ =
    (centralizedSpeechSteering cfg mod.A * mod.R_ss_lat *
      (centralizedSpeechSteering cfg mod.A)ᴴ) i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦ ?_
  ring

private lemma integral_noise_noise (i j : SensorIdx cfg) :
    ∫ ω, sig.noiseComp i ω * star (sig.noiseComp j ω) ∂μ = mod.R_nn i j := by
  have hexp : (fun ω ↦ sig.noiseComp i ω * star (sig.noiseComp j ω)) =
      fun ω ↦ ∑ n₁ : Fin cfg.Q_n, ∑ n₂ : Fin cfg.Q_n,
        (centralizedNoiseSteering cfg mod.B i n₁ *
          star (centralizedNoiseSteering cfg mod.B j n₂)) *
          (sig.n_lat ω n₁ * star (sig.n_lat ω n₂)) := by
    ext ω
    simp only [noiseComp, Matrix.mulVec, dotProduct, star_sum, star_mul',
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦ ?_
    ring
  rw [hexp, integral_finset_sum_complex _ fun n₁ _ ↦
    integrable_finset_sum_complex _ fun n₂ _ ↦ (sig.int_nn n₁ n₂).const_mul _]
  simp_rw [integral_finset_sum_complex _ fun n₂ _ ↦ (sig.int_nn _ n₂).const_mul _,
    MeasureTheory.integral_const_mul, sig.cov_nn]
  change ∑ n₁, ∑ n₂,
      centralizedNoiseSteering cfg mod.B i n₁ * star (centralizedNoiseSteering cfg mod.B j n₂) *
        mod.R_nn_lat n₁ n₂ =
    (centralizedNoiseSteering cfg mod.B * mod.R_nn_lat *
      (centralizedNoiseSteering cfg mod.B)ᴴ) i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦ ?_
  ring

private lemma integral_selfNoise_selfNoise (i j : SensorIdx cfg) :
    ∫ ω, sig.selfNoiseComp i ω * star (sig.selfNoiseComp j ω) ∂μ = mod.R_vv i j := by
  rcases i with ⟨k₁, m₁⟩
  rcases j with ⟨k₂, m₂⟩
  change ∫ ω, sig.v ω k₁ m₁ * star (sig.v ω k₂ m₂) ∂μ =
    Matrix.blockDiagonal' mod.selfNoiseCov ⟨k₁, m₁⟩ ⟨k₂, m₂⟩
  simp only [sig.cov_vv, Matrix.blockDiagonal'_apply]
  split_ifs with h
  · subst h
    rfl
  · rfl

private lemma integral_speech_noise (i j : SensorIdx cfg) :
    ∫ ω, sig.speechComp i ω * star (sig.noiseComp j ω) ∂μ = 0 := by
  have hexp : (fun ω ↦ sig.speechComp i ω * star (sig.noiseComp j ω)) =
      fun ω ↦ ∑ s : Fin cfg.Q_s, ∑ n : Fin cfg.Q_n,
        (centralizedSpeechSteering cfg mod.A i s *
          star (centralizedNoiseSteering cfg mod.B j n)) *
          (sig.s_lat ω s * star (sig.n_lat ω n)) := by
    ext ω
    simp only [speechComp, noiseComp, Matrix.mulVec, dotProduct, star_sum, star_mul',
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [hexp, integral_finset_sum_complex _ fun s _ ↦
    integrable_finset_sum_complex _ fun n _ ↦ (sig.int_sn s n).const_mul _]
  simp_rw [integral_finset_sum_complex _ fun n _ ↦ (sig.int_sn _ n).const_mul _,
    MeasureTheory.integral_const_mul, sig.cov_sn]
  simp

private lemma integral_speech_selfNoise (i j : SensorIdx cfg) :
    ∫ ω, sig.speechComp i ω * star (sig.selfNoiseComp j ω) ∂μ = 0 := by
  have hexp : (fun ω ↦ sig.speechComp i ω * star (sig.selfNoiseComp j ω)) =
      fun ω ↦ ∑ s : Fin cfg.Q_s,
        centralizedSpeechSteering cfg mod.A i s * (sig.s_lat ω s * star (sig.v ω j.1 j.2)) := by
    ext ω
    simp only [speechComp, selfNoiseComp, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  rw [hexp, integral_finset_sum_complex _ fun s _ ↦ (sig.int_sv s j.1 j.2).const_mul _]
  simp_rw [MeasureTheory.integral_const_mul, sig.cov_sv]
  simp

private lemma integral_noise_selfNoise (i j : SensorIdx cfg) :
    ∫ ω, sig.noiseComp i ω * star (sig.selfNoiseComp j ω) ∂μ = 0 := by
  have hexp : (fun ω ↦ sig.noiseComp i ω * star (sig.selfNoiseComp j ω)) =
      fun ω ↦ ∑ n : Fin cfg.Q_n,
        centralizedNoiseSteering cfg mod.B i n * (sig.n_lat ω n * star (sig.v ω j.1 j.2)) := by
    ext ω
    simp only [noiseComp, selfNoiseComp, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  rw [hexp, integral_finset_sum_complex _ fun n _ ↦ (sig.int_nv n j.1 j.2).const_mul _]
  simp_rw [MeasureTheory.integral_const_mul, sig.cov_nv]
  simp

private lemma integrable_noise_speech (i j : SensorIdx cfg) :
    MeasureTheory.Integrable (fun ω ↦ sig.noiseComp i ω * star (sig.speechComp j ω)) μ := by
  have h : (fun ω ↦ sig.noiseComp i ω * star (sig.speechComp j ω)) =
      fun ω ↦ star (sig.speechComp j ω * star (sig.noiseComp i ω)) := by
    ext ω; simp [mul_comm]
  rw [h]
  exact integrable_star_fn (sig.integrable_speech_noise j i)

private lemma integrable_selfNoise_speech (i j : SensorIdx cfg) :
    MeasureTheory.Integrable (fun ω ↦ sig.selfNoiseComp i ω * star (sig.speechComp j ω)) μ := by
  have h : (fun ω ↦ sig.selfNoiseComp i ω * star (sig.speechComp j ω)) =
      fun ω ↦ star (sig.speechComp j ω * star (sig.selfNoiseComp i ω)) := by
    ext ω; simp [mul_comm]
  rw [h]
  exact integrable_star_fn (sig.integrable_speech_selfNoise j i)

private lemma integrable_selfNoise_noise (i j : SensorIdx cfg) :
    MeasureTheory.Integrable (fun ω ↦ sig.selfNoiseComp i ω * star (sig.noiseComp j ω)) μ := by
  have h : (fun ω ↦ sig.selfNoiseComp i ω * star (sig.noiseComp j ω)) =
      fun ω ↦ star (sig.noiseComp j ω * star (sig.selfNoiseComp i ω)) := by
    ext ω; simp [mul_comm]
  rw [h]
  exact integrable_star_fn (sig.integrable_noise_selfNoise j i)

private lemma integral_noise_speech (i j : SensorIdx cfg) :
    ∫ ω, sig.noiseComp i ω * star (sig.speechComp j ω) ∂μ = 0 := by
  have h : (fun ω ↦ sig.noiseComp i ω * star (sig.speechComp j ω)) =
      fun ω ↦ star (sig.speechComp j ω * star (sig.noiseComp i ω)) := by
    ext ω; simp [mul_comm]
  rw [h]
  exact integral_star_eq_zero (sig.integral_speech_noise j i)

private lemma integral_selfNoise_speech (i j : SensorIdx cfg) :
    ∫ ω, sig.selfNoiseComp i ω * star (sig.speechComp j ω) ∂μ = 0 := by
  have h : (fun ω ↦ sig.selfNoiseComp i ω * star (sig.speechComp j ω)) =
      fun ω ↦ star (sig.speechComp j ω * star (sig.selfNoiseComp i ω)) := by
    ext ω; simp [mul_comm]
  rw [h]
  exact integral_star_eq_zero (sig.integral_speech_selfNoise j i)

private lemma integral_selfNoise_noise (i j : SensorIdx cfg) :
    ∫ ω, sig.selfNoiseComp i ω * star (sig.noiseComp j ω) ∂μ = 0 := by
  have h : (fun ω ↦ sig.selfNoiseComp i ω * star (sig.noiseComp j ω)) =
      fun ω ↦ star (sig.noiseComp j ω * star (sig.selfNoiseComp i ω)) := by
    ext ω; simp [mul_comm]
  rw [h]
  exact integral_star_eq_zero (sig.integral_noise_selfNoise j i)

private lemma integrable_central_speech (i j : SensorIdx cfg) :
    MeasureTheory.Integrable (fun ω ↦ sig.centralSignal ω i * star (sig.speechComp j ω)) μ := by
  have hexp : (fun ω ↦ sig.centralSignal ω i * star (sig.speechComp j ω)) =
      fun ω ↦ (sig.speechComp i ω * star (sig.speechComp j ω) +
        sig.noiseComp i ω * star (sig.speechComp j ω)) +
          sig.selfNoiseComp i ω * star (sig.speechComp j ω) := by
    ext ω; simp only [centralSignal_eq_add]; ring
  rw [hexp]
  exact ((sig.integrable_speech_speech i j).add (sig.integrable_noise_speech i j)).add
    (sig.integrable_selfNoise_speech i j)

private lemma integral_central_speech (i j : SensorIdx cfg) :
    ∫ ω, sig.centralSignal ω i * star (sig.speechComp j ω) ∂μ = mod.R_ss i j := by
  have hexp : (fun ω ↦ sig.centralSignal ω i * star (sig.speechComp j ω)) =
      fun ω ↦ (sig.speechComp i ω * star (sig.speechComp j ω) +
        sig.noiseComp i ω * star (sig.speechComp j ω)) +
          sig.selfNoiseComp i ω * star (sig.speechComp j ω) := by
    ext ω; simp only [centralSignal_eq_add]; ring
  rw [hexp, integral_add_fn
    (fun ω ↦ sig.speechComp i ω * star (sig.speechComp j ω) +
      sig.noiseComp i ω * star (sig.speechComp j ω))
    (fun ω ↦ sig.selfNoiseComp i ω * star (sig.speechComp j ω))
    ((sig.integrable_speech_speech i j).add (sig.integrable_noise_speech i j))
    (sig.integrable_selfNoise_speech i j),
    integral_add_fn
      (fun ω ↦ sig.speechComp i ω * star (sig.speechComp j ω))
      (fun ω ↦ sig.noiseComp i ω * star (sig.speechComp j ω))
      (sig.integrable_speech_speech i j) (sig.integrable_noise_speech i j),
    sig.integral_speech_speech i j, sig.integral_noise_speech i j,
    sig.integral_selfNoise_speech i j, add_zero, add_zero]

/-- Second-order moment identity
$\mathbb{E}[\mathbf{y}\mathbf{y}^{\mathrm{H}}] = \mathbf{R}_{\mathbf{yy}}$
for the centralized received signal vector (Eq. (5) of `pd_dmwf2025.tex`). -/
theorem expect_central_outer (i j : SensorIdx cfg) :
    ∫ ω, sig.centralSignal ω i * star (sig.centralSignal ω j) ∂μ = mod.R_yy i j := by
  have hsn :
      MeasureTheory.Integrable (fun ω ↦ sig.centralSignal ω i * star (sig.noiseComp j ω)) μ := by
    have hexp : (fun ω ↦ sig.centralSignal ω i * star (sig.noiseComp j ω)) =
        fun ω ↦ (sig.speechComp i ω * star (sig.noiseComp j ω) +
          sig.noiseComp i ω * star (sig.noiseComp j ω)) +
            sig.selfNoiseComp i ω * star (sig.noiseComp j ω) := by
      ext ω; simp only [centralSignal_eq_add]; ring
    rw [hexp]
    exact ((sig.integrable_speech_noise i j).add (sig.integrable_noise_noise i j)).add
      (sig.integrable_selfNoise_noise i j)
  have hsv :
      MeasureTheory.Integrable
        (fun ω ↦ sig.centralSignal ω i * star (sig.selfNoiseComp j ω)) μ := by
    have hexp : (fun ω ↦ sig.centralSignal ω i * star (sig.selfNoiseComp j ω)) =
        fun ω ↦ (sig.speechComp i ω * star (sig.selfNoiseComp j ω) +
          sig.noiseComp i ω * star (sig.selfNoiseComp j ω)) +
            sig.selfNoiseComp i ω * star (sig.selfNoiseComp j ω) := by
      ext ω; simp only [centralSignal_eq_add]; ring
    rw [hexp]
    exact ((sig.integrable_speech_selfNoise i j).add (sig.integrable_noise_selfNoise i j)).add
      (sig.int_vv i.1 i.2 j.1 j.2)
  have hmain : (fun ω ↦ sig.centralSignal ω i * star (sig.centralSignal ω j)) =
      fun ω ↦ (sig.centralSignal ω i * star (sig.speechComp j ω) +
        sig.centralSignal ω i * star (sig.noiseComp j ω)) +
          sig.centralSignal ω i * star (sig.selfNoiseComp j ω) := by
    ext ω
    conv_lhs => rw [centralSignal_eq_add sig j ω]
    simp only [star_add]
    ring
  have int_cn : ∫ ω, sig.centralSignal ω i * star (sig.noiseComp j ω) ∂μ = mod.R_nn i j := by
    have hexp : (fun ω ↦ sig.centralSignal ω i * star (sig.noiseComp j ω)) =
        fun ω ↦ (sig.speechComp i ω * star (sig.noiseComp j ω) +
          sig.noiseComp i ω * star (sig.noiseComp j ω)) +
            sig.selfNoiseComp i ω * star (sig.noiseComp j ω) := by
      ext ω; simp only [centralSignal_eq_add]; ring
    rw [hexp, integral_add_fn
      (fun ω ↦ sig.speechComp i ω * star (sig.noiseComp j ω) +
        sig.noiseComp i ω * star (sig.noiseComp j ω))
      (fun ω ↦ sig.selfNoiseComp i ω * star (sig.noiseComp j ω))
      ((sig.integrable_speech_noise i j).add (sig.integrable_noise_noise i j))
      (sig.integrable_selfNoise_noise i j),
      integral_add_fn
        (fun ω ↦ sig.speechComp i ω * star (sig.noiseComp j ω))
        (fun ω ↦ sig.noiseComp i ω * star (sig.noiseComp j ω))
        (sig.integrable_speech_noise i j) (sig.integrable_noise_noise i j),
      sig.integral_speech_noise i j, sig.integral_noise_noise i j,
      sig.integral_selfNoise_noise i j, zero_add, add_zero]
  have int_cv : ∫ ω, sig.centralSignal ω i * star (sig.selfNoiseComp j ω) ∂μ = mod.R_vv i j := by
    have hexp : (fun ω ↦ sig.centralSignal ω i * star (sig.selfNoiseComp j ω)) =
        fun ω ↦ (sig.speechComp i ω * star (sig.selfNoiseComp j ω) +
          sig.noiseComp i ω * star (sig.selfNoiseComp j ω)) +
            sig.selfNoiseComp i ω * star (sig.selfNoiseComp j ω) := by
      ext ω; simp only [centralSignal_eq_add]; ring
    rw [hexp, integral_add_fn
      (fun ω ↦ sig.speechComp i ω * star (sig.selfNoiseComp j ω) +
        sig.noiseComp i ω * star (sig.selfNoiseComp j ω))
      (fun ω ↦ sig.selfNoiseComp i ω * star (sig.selfNoiseComp j ω))
      ((sig.integrable_speech_selfNoise i j).add (sig.integrable_noise_selfNoise i j))
      (sig.int_vv i.1 i.2 j.1 j.2),
      integral_add_fn
        (fun ω ↦ sig.speechComp i ω * star (sig.selfNoiseComp j ω))
        (fun ω ↦ sig.noiseComp i ω * star (sig.selfNoiseComp j ω))
        (sig.integrable_speech_selfNoise i j) (sig.integrable_noise_selfNoise i j),
      sig.integral_speech_selfNoise i j, sig.integral_noise_selfNoise i j,
      sig.integral_selfNoise_selfNoise i j, zero_add, zero_add]
  rw [hmain, integral_add_fn
    (fun ω ↦ sig.centralSignal ω i * star (sig.speechComp j ω) +
      sig.centralSignal ω i * star (sig.noiseComp j ω))
    (fun ω ↦ sig.centralSignal ω i * star (sig.selfNoiseComp j ω))
    ((sig.integrable_central_speech i j).add hsn) hsv,
    integral_add_fn
      (fun ω ↦ sig.centralSignal ω i * star (sig.speechComp j ω))
      (fun ω ↦ sig.centralSignal ω i * star (sig.noiseComp j ω))
      (sig.integrable_central_speech i j) hsn,
    sig.integral_central_speech i j, int_cn, int_cv]
  rfl

/-- Second-order cross-moment identity
$\mathbb{E}[\mathbf{y}\mathbf{d}_k^{\mathrm{H}}] = \mathbf{R}_{\mathbf{y}\mathbf{d}_k}$
(Eqs. (6)–(7) of `pd_dmwf2025.tex`). -/
theorem expect_central_desired_outer (k : Fin K) (i : SensorIdx cfg) (d : Fin cfg.D) :
    ∫ ω, sig.centralSignal ω i * star (sig.desiredSignal k ω d) ∂μ = mod.R_yd k i d := by
  have hexp : (fun ω ↦ sig.centralSignal ω i * star (sig.desiredSignal k ω d)) =
      fun ω ↦ ∑ j : SensorIdx cfg,
        centralDesiredSel cfg k j d * (sig.centralSignal ω i * star (sig.speechComp j ω)) := by
    ext ω
    rw [sig.desiredSignal_eq_central k ω]
    simp only [speechComp, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      star_sum, star_mul', Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hstar : star (centralDesiredSel cfg k j d) = centralDesiredSel cfg k j d := by
      rcases j with ⟨k', m'⟩
      simp only [centralDesiredSel_apply]
      split_ifs <;> simp
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hstar]
    ring
  rw [hexp, integral_finset_sum_complex _ fun j _ ↦
    (sig.integrable_central_speech i j).const_mul _]
  simp only [MeasureTheory.integral_const_mul, sig.integral_central_speech]
  change ∑ j : SensorIdx cfg, centralDesiredSel cfg k j d * mod.R_ss i j =
    (mod.R_ss * centralDesiredSel cfg k) i d
  simp only [Matrix.mul_apply, mul_comm]

end SignalRealization

end Papers.arxiv_2603_09735
