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
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Discovery Column-Space Equivalence and Fused-Signal Invariance

Formalization of the unshared residual covariance block decomposition, discovery cross-covariance
column-space equivalence, fused-signal linear transformation invariance (Lemma 1), and
reduced-bandwidth discovery extension for the distributed multichannel Wiener filter (dMWF),
following Didier et al., *Distributed Multichannel Wiener Filtering for Wireless Acoustic Sensor
Networks* (`arXiv:2603.09735v2`).

## Main declarations

* `Papers.arxiv_2603_09735.WASNModel.unshared_disjoint_nodes`,
  `Papers.arxiv_2603_09735.WASNModel.R_yy_eq_shared_add_ydot`,
  `Papers.arxiv_2603_09735.WASNModel.R_ydot_inv_eq_blockDiagonal`: cross-node orthogonality of
  unshared steering columns, the decomposition $\mathbf{R}_{\mathbf{yy}} =
  \mathring{\mathbf{C}}\mathbf{R}_{\mathbf{xx}}^{\mathrm{lat}}\mathring{\mathbf{C}}^{\mathrm{H}} +
  \mathbf{R}_{\dot{\mathbf{y}}\dot{\mathbf{y}}}$, and block-diagonal inversion of
  $\mathbf{R}_{\dot{\mathbf{y}}\dot{\mathbf{y}}}$.
* `Papers.arxiv_2603_09735.WASNModel.reducedLatCov`,
  `Papers.arxiv_2603_09735.WASNModel.R_yq_rho_eq_reduced`,
  `Papers.arxiv_2603_09735.WASNModel.R_yq_ycirc_sel_eq_reduced`,
  `Papers.arxiv_2603_09735.WASNModel.columnSpace_ryqRho_eq`,
  `Papers.arxiv_2603_09735.WASNModel.fusionMatrix_mulVec_injective`: reduced shared-source
  factorizations, column-space equivalence between $\mathbf{R}_{\mathbf{y}_q\boldsymbol{\rho}_q}$
  and $\mathbf{R}_{\mathbf{y}_q\mathring{\mathbf{y}}_q}\mathring{\mathbf{E}}_q$, and full column
  rank of the discovery fusion matrix $\overline{\mathbf{P}}_q$.
* `Papers.arxiv_2603_09735.blockTransform`,
  `Papers.arxiv_2603_09735.liftMatrix_right_mul`,
  `Papers.arxiv_2603_09735.lemma1_filter_compensation`,
  `Papers.arxiv_2603_09735.WASNModel.lemma1_dmwf_lmmse_invariance`: invariance of the dMWF
  estimation filter output and network-wide LMMSE solution under invertible linear transformations
  of the fused signals $\tilde{\mathbf{z}}_q$.
* `Papers.arxiv_2603_09735.WASNModel.reducedDiscoveryCrossCov`,
  `Papers.arxiv_2603_09735.WASNModel.reducedDiscoveryCrossCov_factor`: reduced-bandwidth
  discovery cross-covariance factorization and optimality preservation via Lemma 1.

## Source correspondence

* `pd_dmwf2025.tex` Section III.C (`\label{subsec:dmwf_discovery_step}`, Lemma 1 and lines
  544–577), Section III.E, and Appendix A.

## Formalization notes

* In `pd_dmwf2025.tex` (`arXiv:2603.09735v2`, Section III.C, lines 570–577), column-space
  equivalence between $\mathbf{R}_{\mathbf{y}_q\boldsymbol{\rho}_q}$ and
  $\mathbf{R}_{\mathbf{y}_q\mathring{\mathbf{y}}_q}\mathring{\mathbf{E}}_q$ requires both
  `WASNModel.DiscoveryNonDegen` and invertibility of
  $\underline{\mathring{\mathbf{C}}}_q^{\mathrm{H}}\mathring{\mathbf{E}}_q$ (`hIdeal`); see
  `Papers.arxiv_2603_09735.DiscoveryCounterexamples` and `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2603_09735

open scoped Matrix ComplexOrder

variable {K : ℕ}

namespace WASNModel

variable {cfg : WASNConfig K} (mod : WASNModel cfg)

private theorem R_ss_lat_def :
    mod.R_ss_lat = Matrix.diagonal fun s ↦ (mod.speechPower s : ℂ) := rfl

private theorem R_nn_lat_def :
    mod.R_nn_lat = Matrix.diagonal fun n ↦ (mod.noisePower n : ℂ) := rfl

private theorem R_xx_lat_def :
    mod.R_xx_lat = Matrix.fromBlocks mod.R_ss_lat 0 0 mod.R_nn_lat := rfl

private theorem R_vv_def :
    mod.R_vv = Matrix.blockDiagonal' mod.selfNoiseCov := rfl

private theorem R_ss_def :
    mod.R_ss = centralizedSpeechSteering cfg mod.A * mod.R_ss_lat *
      (centralizedSpeechSteering cfg mod.A)ᴴ := rfl

private theorem R_nn_def :
    mod.R_nn = centralizedNoiseSteering cfg mod.B * mod.R_nn_lat *
      (centralizedNoiseSteering cfg mod.B)ᴴ := rfl

private theorem R_yy_def :
    mod.R_yy = mod.R_ss + mod.R_nn + mod.R_vv := rfl

private theorem R_ydot_local_def (q : Fin K) :
    mod.R_ydot_local q = unsharedLocalSteering cfg mod.A mod.B q * mod.R_xx_lat *
      (unsharedLocalSteering cfg mod.A mod.B q)ᴴ + mod.selfNoiseCov q := rfl

private theorem R_ydot_def :
    mod.R_ydot = Matrix.blockDiagonal' mod.R_ydot_local := rfl

private theorem R_yq_rho_def (q : Fin K) :
    mod.R_yq_rho q = ∑ k ∈ otherNodes K q,
      sharedLocalSteering cfg mod.A mod.B q * mod.R_xx_lat *
        (sharedLocalSteering cfg mod.A mod.B k)ᴴ * discoverySel cfg k q := rfl

private theorem R_yq_ycirc_def (q : Fin K) :
    mod.R_yq_ycirc q = sharedLocalSteering cfg mod.A mod.B q * mod.R_xx_lat *
      (sharedLocalSteering cfg mod.A mod.B q)ᴴ := rfl

private theorem idealFusionMatrix_def (q : Fin K) :
    mod.idealFusionMatrix q = (mod.R_yy_local q)⁻¹ * (mod.R_yq_ycirc q * idealSharedSel cfg q) :=
  rfl

private theorem fusionMatrix_def (q : Fin K) :
    mod.fusionMatrix q = (mod.R_yy_local q)⁻¹ * mod.R_yq_rho q := rfl

private theorem R_ytilde_ytilde_def
    (P : ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ) (k : Fin K) :
    mod.R_ytilde_ytilde P k = (liftMatrix cfg P k)ᴴ * mod.R_yy * liftMatrix cfg P k := rfl

private theorem R_ytilde_d_def
    (P : ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ) (k : Fin K) :
    mod.R_ytilde_d P k = (liftMatrix cfg P k)ᴴ * mod.R_yd k := rfl

private theorem dmwfEstFilter_def
    (P : ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ) (k : Fin K) :
    mod.dmwfEstFilter P k = (mod.R_ytilde_ytilde P k)⁻¹ * mod.R_ytilde_d P k := rfl

private theorem networkWideFilter_def
    (P : ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ) (k : Fin K) :
    mod.networkWideFilter P k = liftMatrix cfg P k * mod.dmwfEstFilter P k := rfl

/-! ### Unshared Residual Orthogonality and Block Covariance Decomposition -/

/-- Unshared steering columns at distinct nodes are entrywise orthogonal: any source observed by
two distinct nodes $q_1 \neq q_2$ belongs to both $\mathring{\mathcal{O}}_{q_1}$ and
$\mathring{\mathcal{O}}_{q_2}$, where the unshared steering matrix vanishes. -/
theorem unshared_disjoint_nodes {q₁ q₂ : Fin K} (hq : q₁ ≠ q₂)
    (j : SourceIdx cfg) (m₁ : Fin (cfg.M q₁)) (m₂ : Fin (cfg.M q₂)) :
    unsharedLocalSteering cfg mod.A mod.B q₁ m₁ j *
      star (unsharedLocalSteering cfg mod.A mod.B q₂ m₂ j) = 0 := by
  by_cases hj₁ : j ∈ cfg.obs q₁
  · by_cases hj₂ : j ∈ cfg.obs q₂
    · have hsh : j ∈ sharedObs cfg q₁ :=
        mem_sharedObs.mpr ⟨hj₁, q₂, hq.symm, hj₂⟩
      simp [unsharedLocalSteering_apply, hsh]
    · have hzero : localSteering mod.A mod.B q₂ m₂ j = 0 :=
        mod.hObsZero q₂ j hj₂ m₂
      simp [unsharedLocalSteering_apply, hzero]
  · have hzero : localSteering mod.A mod.B q₁ m₁ j = 0 :=
      mod.hObsZero q₁ j hj₁ m₁
    simp [unsharedLocalSteering_apply, hzero]

private theorem shared_mul_star_unshared_eq_zero (q₁ q₂ : Fin K)
    (j : SourceIdx cfg) (m₁ : Fin (cfg.M q₁)) (m₂ : Fin (cfg.M q₂)) :
    sharedLocalSteering cfg mod.A mod.B q₁ m₁ j *
      star (unsharedLocalSteering cfg mod.A mod.B q₂ m₂ j) = 0 := by
  by_cases hsh₁ : j ∈ sharedObs cfg q₁
  · obtain ⟨hj₁, _, _, _⟩ := mem_sharedObs.mp hsh₁
    by_cases hq : q₁ = q₂
    · subst hq
      simp [unsharedLocalSteering_apply, hsh₁]
    · by_cases hj₂ : j ∈ cfg.obs q₂
      · have hsh₂ : j ∈ sharedObs cfg q₂ :=
          mem_sharedObs.mpr ⟨hj₂, q₁, hq, hj₁⟩
        simp [unsharedLocalSteering_apply, hsh₂]
      · have hzero : localSteering mod.A mod.B q₂ m₂ j = 0 :=
          mod.hObsZero q₂ j hj₂ m₂
        simp [unsharedLocalSteering_apply, hzero]
  · simp [sharedLocalSteering_apply, hsh₁]

private theorem R_xx_lat_apply_ne {j₁ j₂ : SourceIdx cfg} (h : j₁ ≠ j₂) :
    mod.R_xx_lat j₁ j₂ = 0 := by
  cases j₁ <;> cases j₂ <;>
    simp_all [R_xx_lat_def, R_ss_lat_def, R_nn_lat_def]

private theorem posDef_fromBlocks {n₁ n₂ : Type*} [Finite n₁] [Finite n₂]
    {A : Matrix n₁ n₁ ℂ} {B : Matrix n₂ n₂ ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.fromBlocks A 0 0 B).PosDef := by
  have : Fintype n₁ := Fintype.ofFinite n₁
  have : Fintype n₂ := Fintype.ofFinite n₂
  classical
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext j₁ j₂
    cases j₁ <;> cases j₂ <;>
      simp only [Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, star_zero]
    · exact congr_fun (congr_fun hA.1 _) _
    · exact congr_fun (congr_fun hB.1 _) _
  · let x₁ : n₁ →₀ ℂ := Finsupp.equivFunOnFinite.symm (fun i ↦ x (Sum.inl i))
    let x₂ : n₂ →₀ ℂ := Finsupp.equivFunOnFinite.symm (fun j ↦ x (Sum.inr j))
    have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦
        star xi * Matrix.fromBlocks A 0 0 B i j * xj) =
        (x₁.sum fun i ai ↦ x₁.sum fun j aj ↦ star ai * A i j * aj) +
        (x₂.sum fun i ai ↦ x₂.sum fun j aj ↦ star ai * B i j * aj) := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
        Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
        Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      have hinner0 : ∀ i : n₁ ⊕ n₂,
          (x.sum fun j xj ↦ star (x i) * Matrix.fromBlocks A 0 0 B i j * xj) =
          ∑ j : n₁ ⊕ n₂, star (x i) * Matrix.fromBlocks A 0 0 B i j * x j := fun i ↦
        Finsupp.sum_fintype _ _ (fun _ ↦ by simp)
      have hinner1 : ∀ i : n₁,
          (x₁.sum fun j aj ↦ star (x₁ i) * A i j * aj) =
          ∑ j : n₁, star (x₁ i) * A i j * x₁ j := fun i ↦
        Finsupp.sum_fintype _ _ (fun _ ↦ by simp)
      have hinner2 : ∀ i : n₂,
          (x₂.sum fun j aj ↦ star (x₂ i) * B i j * aj) =
          ∑ j : n₂, star (x₂ i) * B i j * x₂ j := fun i ↦
        Finsupp.sum_fintype _ _ (fun _ ↦ by simp)
      simp_rw [hinner0, hinner1, hinner2]
      simp [Fintype.sum_sum_type, x₁, x₂]
    rw [hsum]
    obtain ⟨idx, hidx⟩ : ∃ idx, x idx ≠ 0 := Finsupp.ne_iff.mp hx
    cases idx with
    | inl i₀ =>
      have hx₁ : x₁ ≠ 0 := by
        intro h
        have h0 := congr_fun (congrArg DFunLike.coe h) i₀
        change x (Sum.inl i₀) = 0 at h0
        exact hidx h0
      refine add_pos_of_pos_of_nonneg (hA.2 hx₁) ?_
      by_cases hx₂ : x₂ = 0
      · simp [hx₂]
      · exact (hB.2 hx₂).le
    | inr j₀ =>
      have hx₂ : x₂ ≠ 0 := by
        intro h
        have h0 := congr_fun (congrArg DFunLike.coe h) j₀
        change x (Sum.inr j₀) = 0 at h0
        exact hidx h0
      refine add_pos_of_nonneg_of_pos ?_ (hB.2 hx₂)
      by_cases hx₁ : x₁ = 0
      · simp [hx₁]
      · exact (hA.2 hx₁).le

private theorem R_xx_lat_posDef : mod.R_xx_lat.PosDef := by
  have hs : mod.R_ss_lat.PosDef := by
    refine Matrix.PosDef.diagonal fun s ↦ ?_
    rw [Complex.lt_def]
    simp [mod.hSpeechPower s]
  have hn : mod.R_nn_lat.PosDef := by
    refine Matrix.PosDef.diagonal fun n ↦ ?_
    rw [Complex.lt_def]
    simp [mod.hNoisePower n]
  exact posDef_fromBlocks hs hn

private theorem centralSteering_mul_R_xx_lat :
    centralizedSteering cfg mod.A mod.B * mod.R_xx_lat *
      (centralizedSteering cfg mod.A mod.B)ᴴ = mod.R_ss + mod.R_nn := by
  ext ⟨q₁, m₁⟩ ⟨q₂, m₂⟩
  simp only [Matrix.add_apply, R_ss_def, R_nn_def, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_sum_type, centralizedSteering_apply_inl, centralizedSteering_apply_inr,
    centralizedSpeechSteering_apply, centralizedNoiseSteering_apply,
    R_xx_lat_def, R_ss_lat_def, R_nn_lat_def, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, mul_zero, Matrix.diagonal_apply, Finset.sum_const_zero,
    add_zero, zero_add]

private theorem shared_R_xx_lat_unshared_conjTranspose_eq_zero :
    sharedCentralSteering cfg mod.A mod.B * mod.R_xx_lat *
      (unsharedCentralSteering cfg mod.A mod.B)ᴴ = 0 := by
  ext ⟨q₁, m₁⟩ ⟨q₂, m₂⟩
  simp only [Matrix.zero_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    sharedCentralSteering_apply, unsharedCentralSteering_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [Finset.sum_eq_single j]
  · rw [mul_assoc, mul_left_comm,
      shared_mul_star_unshared_eq_zero mod q₁ q₂ j m₁ m₂, mul_zero]
  · intro i _ hij
    rw [R_xx_lat_apply_ne mod hij, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private theorem unshared_R_xx_lat_shared_conjTranspose_eq_zero :
    unsharedCentralSteering cfg mod.A mod.B * mod.R_xx_lat *
      (sharedCentralSteering cfg mod.A mod.B)ᴴ = 0 := by
  have h := congrArg Matrix.conjTranspose (shared_R_xx_lat_unshared_conjTranspose_eq_zero mod)
  simpa [Matrix.mul_assoc, Matrix.conjTranspose_mul, mod.R_xx_lat_posDef.isHermitian.eq] using h

private theorem unshared_R_xx_lat_unshared_add_R_vv :
    unsharedCentralSteering cfg mod.A mod.B * mod.R_xx_lat *
      (unsharedCentralSteering cfg mod.A mod.B)ᴴ + mod.R_vv = mod.R_ydot := by
  ext ⟨q₁, m₁⟩ ⟨q₂, m₂⟩
  simp only [Matrix.add_apply, R_ydot_def, R_vv_def, Matrix.blockDiagonal'_apply]
  split_ifs with hq
  · subst hq
    simp only [R_ydot_local_def, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      unsharedCentralSteering_apply, cast_eq]
  · simp only [add_zero, Matrix.mul_apply, Matrix.conjTranspose_apply,
      unsharedCentralSteering_apply]
    apply Finset.sum_eq_zero
    intro j _
    rw [Finset.sum_eq_single j]
    · rw [mul_assoc, mul_left_comm, unshared_disjoint_nodes mod hq j m₁ m₂, mul_zero]
    · intro i _ hij
      rw [R_xx_lat_apply_ne mod hij, mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj

/-- Decomposition of the centralized received-signal spatial covariance matrix into shared-source
and block-diagonal unshared residual components:
$\mathbf{R}_{\mathbf{yy}} =
\mathring{\mathbf{C}}\mathbf{R}_{\mathbf{xx}}^{\mathrm{lat}}\mathring{\mathbf{C}}^{\mathrm{H}} +
\mathbf{R}_{\dot{\mathbf{y}}\dot{\mathbf{y}}}$. -/
theorem R_yy_eq_shared_add_ydot :
    mod.R_yy =
      sharedCentralSteering cfg mod.A mod.B * mod.R_xx_lat *
        (sharedCentralSteering cfg mod.A mod.B)ᴴ + mod.R_ydot := by
  have hC : centralizedSteering cfg mod.A mod.B =
      sharedCentralSteering cfg mod.A mod.B + unsharedCentralSteering cfg mod.A mod.B :=
    (sharedCentralSteering_add_unsharedCentralSteering cfg mod.A mod.B).symm
  rw [R_yy_def, ← centralSteering_mul_R_xx_lat mod, hC, Matrix.add_mul, Matrix.conjTranspose_add,
    Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
  rw [shared_R_xx_lat_unshared_conjTranspose_eq_zero mod,
    unshared_R_xx_lat_shared_conjTranspose_eq_zero mod]
  simp only [add_zero, zero_add, add_assoc]
  rw [unshared_R_xx_lat_unshared_add_R_vv mod]

private theorem isUnit_det {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsUnit M) : IsUnit M.det :=
  (Matrix.isUnit_iff_isUnit_det M).mp hM

private theorem isUnit_matrix_inv {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsUnit M) : IsUnit M⁻¹ :=
  ⟨⟨M⁻¹, M, Matrix.nonsing_inv_mul _ (isUnit_det hM),
    Matrix.mul_nonsing_inv _ (isUnit_det hM)⟩, rfl⟩

private theorem isUnit_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsUnit M) : IsUnit Mᴴ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_conjTranspose]
  exact IsUnit.star (isUnit_det hM)

private theorem posSemidef_add_posDef {n : Type*}
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosDef) :
    (A + B).PosDef := by
  refine ⟨hA.1.add hB.1, fun x hx ↦ ?_⟩
  have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (A + B) i j * xj) =
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * A i j * xj) +
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * B i j * xj) := by
    simp only [Finsupp.sum, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  rw [hsum]
  exact add_pos_of_nonneg_of_pos (hA.2 x) (hB.2 hx)

private theorem posDef_blockDiagonal'
    {D : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin (cfg.M k)) ℂ}
    (hD : ∀ k, (D k).PosDef) :
    (Matrix.blockDiagonal' D).PosDef := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext ⟨k₁, m₁⟩ ⟨k₂, m₂⟩
    simp only [Matrix.conjTranspose_apply, Matrix.blockDiagonal'_apply]
    by_cases h1 : k₂ = k₁
    · subst h1
      simp only [↓reduceDIte, cast_eq]
      exact congr_fun (congr_fun (hD k₂).1 m₁) m₂
    · have h1' : k₁ ≠ k₂ := Ne.symm h1
      simp [h1, h1']
  · let xk (k : Fin K) : Fin (cfg.M k) →₀ ℂ :=
      Finsupp.equivFunOnFinite.symm (fun m ↦ x ⟨k, m⟩)
    have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦
        star xi * Matrix.blockDiagonal' D i j * xj) =
        ∑ k : Fin K, (xk k).sum fun m₁ a₁ ↦ (xk k).sum fun m₂ a₂ ↦
          star a₁ * D k m₁ m₂ * a₂ := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      have hinner0 : ∀ i : SensorIdx cfg,
          (x.sum fun j xj ↦ star (x i) * Matrix.blockDiagonal' D i j * xj) =
          ∑ j : SensorIdx cfg, star (x i) * Matrix.blockDiagonal' D i j * x j := fun i ↦
        Finsupp.sum_fintype _ _ (fun _ ↦ by simp)
      have houter : ∀ k : Fin K,
          ((xk k).sum fun m₁ a₁ ↦ (xk k).sum fun m₂ a₂ ↦ star a₁ * D k m₁ m₂ * a₂) =
          ∑ m₁ : Fin (cfg.M k), ∑ m₂ : Fin (cfg.M k), star (xk k m₁) * D k m₁ m₂ * xk k m₂ := by
        intro k
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
        exact Finsupp.sum_fintype _ _ (fun _ ↦ by simp)
      simp_rw [hinner0, houter]
      simp only [Fintype.sum_sigma, Matrix.blockDiagonal'_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · simp [xk]
      · intro k' _ hk'
        simp [Ne.symm hk']
      · intro hmem
        exact absurd (Finset.mem_univ k) hmem
    obtain ⟨⟨k₀, m₀⟩, hxm₀⟩ : ∃ idx, x idx ≠ 0 := Finsupp.ne_iff.mp hx
    have hxk₀ : xk k₀ ≠ 0 := by
      intro h
      have h0 : xk k₀ m₀ = 0 := congr_fun (congrArg DFunLike.coe h) m₀
      change x ⟨k₀, m₀⟩ = 0 at h0
      exact hxm₀ h0
    rw [hsum]
    refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, (hD k₀).2 hxk₀⟩
    by_cases hxk : xk k = 0
    · simp [hxk]
    · exact ((hD k).2 hxk).le

private theorem R_ydot_local_posDef (q : Fin K) : (mod.R_ydot_local q).PosDef := by
  have h1 : (unsharedLocalSteering cfg mod.A mod.B q * mod.R_xx_lat *
      (unsharedLocalSteering cfg mod.A mod.B q)ᴴ).PosSemidef :=
    mod.R_xx_lat_posDef.posSemidef.mul_mul_conjTranspose_same _
  exact posSemidef_add_posDef h1 (mod.hSelfNoisePosDef q)

/-- Block-diagonal inversion of the network-wide unshared residual covariance matrix:
$\mathbf{R}_{\dot{\mathbf{y}}\dot{\mathbf{y}}}^{-1} =
\mathrm{blkdiag}(\mathbf{R}_{\dot{\mathbf{y}}_1\dot{\mathbf{y}}_1}^{-1}, \dots,
\mathbf{R}_{\dot{\mathbf{y}}_K\dot{\mathbf{y}}_K}^{-1})$. -/
theorem R_ydot_inv_eq_blockDiagonal :
    mod.R_ydot⁻¹ = Matrix.blockDiagonal' (fun q ↦ (mod.R_ydot_local q)⁻¹) := by
  have hmul : Matrix.blockDiagonal' mod.R_ydot_local *
      Matrix.blockDiagonal' (fun q ↦ (mod.R_ydot_local q)⁻¹) = 1 := by
    ext ⟨q₁, m₁⟩ ⟨q₂, m₂⟩
    simp only [Matrix.mul_apply, Matrix.blockDiagonal'_apply, Matrix.one_apply,
      Fintype.sum_sigma]
    by_cases hq : q₁ = q₂
    · subst hq
      rw [Finset.sum_eq_single q₁]
      · simp only [↓reduceDIte, cast_eq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
        exact congr_fun (congr_fun
          (Matrix.mul_nonsing_inv _ (isUnit_det (mod.R_ydot_local_posDef q₁).isUnit)) m₁) m₂
      · intro q' _ hq'
        simp [hq', Ne.symm hq']
      · intro hmem
        exact absurd (Finset.mem_univ q₁) hmem
    · have hne : (⟨q₁, m₁⟩ : SensorIdx cfg) ≠ ⟨q₂, m₂⟩ := fun h ↦
        hq (congrArg Sigma.fst h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      apply Finset.sum_eq_zero
      intro q' _
      apply Finset.sum_eq_zero
      intro m' _
      split_ifs with h1 h2
      · exact absurd (h1.trans h2) hq
      · simp
      · simp
      · simp
  rw [R_ydot_def]
  exact Matrix.inv_eq_right_inv hmul

/-! ### Discovery Cross-Covariance Reduction and Column-Space Equivalence -/

/-- Reduced diagonal latent source covariance matrix
$\underline{\mathring{\mathbf{R}}}_{\mathbf{xx},q}^{\mathrm{lat}} \in
\mathbb{C}^{\bar{Q}_q \times \bar{Q}_q}$ restricted to sources in $\mathring{\mathcal{O}}_q$. -/
@[expose] noncomputable def reducedLatCov (q : Fin K) :
    Matrix (Fin (numShared cfg q)) (Fin (numShared cfg q)) ℂ :=
  Matrix.diagonal fun r ↦ mod.R_xx_lat (sharedOrderEmb cfg q r) (sharedOrderEmb cfg q r)

theorem reducedLatCov_def (q : Fin K) :
    reducedLatCov mod q =
      Matrix.diagonal fun r ↦ mod.R_xx_lat (sharedOrderEmb cfg q r) (sharedOrderEmb cfg q r) :=
  rfl

@[simp]
theorem reducedLatCov_apply (q : Fin K) (r₁ r₂ : Fin (numShared cfg q)) :
    reducedLatCov mod q r₁ r₂ =
      if r₁ = r₂ then mod.R_xx_lat (sharedOrderEmb cfg q r₁) (sharedOrderEmb cfg q r₁) else 0 :=
  rfl

private theorem reducedLatCov_posDef (q : Fin K) : (reducedLatCov mod q).PosDef := by
  refine Matrix.PosDef.diagonal fun r ↦ ?_
  cases h : sharedOrderEmb cfg q r with
  | inl s =>
    simp only [R_xx_lat_def, R_ss_lat_def, Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_eq]
    rw [Complex.lt_def]
    simp [mod.hSpeechPower s]
  | inr n =>
    simp only [R_xx_lat_def, R_nn_lat_def, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply_eq]
    rw [Complex.lt_def]
    simp [mod.hNoisePower n]

private theorem shared_mul_R_xx_lat_mul_shared_conjTranspose (q k : Fin K) :
    sharedLocalSteering cfg mod.A mod.B q * mod.R_xx_lat *
      (sharedLocalSteering cfg mod.A mod.B k)ᴴ =
      reducedSharedSteering cfg mod.A mod.B q * reducedLatCov mod q *
        (reducedSharedSteeringAt cfg mod.A mod.B k q)ᴴ := by
  ext m m'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, reducedLatCov_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hdiag : ∀ j : SourceIdx cfg,
      (∑ i : SourceIdx cfg,
        sharedLocalSteering cfg mod.A mod.B q m i * mod.R_xx_lat i j) *
        star (sharedLocalSteering cfg mod.A mod.B k m' j) =
      sharedLocalSteering cfg mod.A mod.B q m j * mod.R_xx_lat j j *
        star (sharedLocalSteering cfg mod.A mod.B k m' j) := by
    intro j
    rw [Finset.sum_eq_single j]
    · intro i _ hij
      rw [R_xx_lat_apply_ne mod hij, mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  simp_rw [hdiag]
  rw [← Finset.sum_subset (Finset.subset_univ (sharedObs cfg q))]
  · refine Finset.sum_bij (fun j hj ↦ (sharedObs cfg q).equivFin ⟨j, hj⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
      (fun r _ ↦ ⟨sharedOrderEmb cfg q r, sharedOrderEmb_mem cfg q r, ?_⟩)
      (fun j hj ↦ ?_)
    · have hsub : (⟨j₁, hj₁⟩ : {x // x ∈ sharedObs cfg q}) = ⟨j₂, hj₂⟩ :=
        (sharedObs cfg q).equivFin.injective h
      exact congrArg Subtype.val hsub
    · exact Equiv.apply_symm_apply (sharedObs cfg q).equivFin r
    · have hemp : sharedOrderEmb cfg q ((sharedObs cfg q).equivFin ⟨j, hj⟩) = j :=
        congrArg Subtype.val (Equiv.symm_apply_apply (sharedObs cfg q).equivFin ⟨j, hj⟩)
      have h1 : reducedSharedSteering cfg mod.A mod.B q m ((sharedObs cfg q).equivFin ⟨j, hj⟩) =
          sharedLocalSteering cfg mod.A mod.B q m j := by
        refine (reducedSharedSteering_apply cfg mod.A mod.B q m _).trans ?_
        rw [hemp, sharedLocalSteering_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
      have h2 : reducedSharedSteeringAt cfg mod.A mod.B k q m'
          ((sharedObs cfg q).equivFin ⟨j, hj⟩) = sharedLocalSteering cfg mod.A mod.B k m' j := by
        refine (reducedSharedSteeringAt_apply cfg mod.A mod.B k q m' _).trans ?_
        rw [hemp]
      rw [h1, h2, hemp]
  · intro j _ hj
    simp [sharedLocalSteering_apply, hj]

/-- Reduced-dimension factorization of the discovery cross-covariance matrix:
$\mathbf{R}_{\mathbf{y}_q\boldsymbol{\rho}_q} =
\underline{\mathring{\mathbf{C}}}_q
\underline{\mathring{\mathbf{R}}}_{\mathbf{xx},q}^{\mathrm{lat}}
\sum_{k \in \mathcal{K}_q} \underline{\mathring{\mathbf{C}}}_{k,q}^{\mathrm{H}}
\mathbf{E}_{k \to q}$. -/
theorem R_yq_rho_eq_reduced (q : Fin K) :
    mod.R_yq_rho q =
      reducedSharedSteering cfg mod.A mod.B q * reducedLatCov mod q *
        (∑ k ∈ otherNodes K q,
          (reducedSharedSteeringAt cfg mod.A mod.B k q)ᴴ * discoverySel cfg k q) := by
  rw [R_yq_rho_def, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [shared_mul_R_xx_lat_mul_shared_conjTranspose mod q k]
  simp only [Matrix.mul_assoc]

/-- Reduced-dimension factorization of the ideal shared-signal cross-covariance product
$\mathbf{R}_{\mathbf{y}_q\mathring{\mathbf{y}}_q}\mathring{\mathbf{E}}_q =
\underline{\mathring{\mathbf{C}}}_q
\underline{\mathring{\mathbf{R}}}_{\mathbf{xx},q}^{\mathrm{lat}}
(\underline{\mathring{\mathbf{C}}}_q^{\mathrm{H}}\mathring{\mathbf{E}}_q)$. -/
theorem R_yq_ycirc_sel_eq_reduced (q : Fin K) :
    mod.R_yq_ycirc q * idealSharedSel cfg q =
      reducedSharedSteering cfg mod.A mod.B q * reducedLatCov mod q *
        ((reducedSharedSteering cfg mod.A mod.B q)ᴴ * idealSharedSel cfg q) := by
  have hself : reducedSharedSteeringAt cfg mod.A mod.B q q =
      reducedSharedSteering cfg mod.A mod.B q := by
    ext m r
    simp only [reducedSharedSteeringAt_apply, sharedLocalSteering_apply, sharedOrderEmb_mem,
      ↓reduceIte, reducedSharedSteering_apply]
  rw [R_yq_ycirc_def, shared_mul_R_xx_lat_mul_shared_conjTranspose mod q q, hself, Matrix.mul_assoc]

/-- Column-space equivalence between the practical discovery cross-covariance
$\mathbf{R}_{\mathbf{y}_q\boldsymbol{\rho}_q}$ and the ideal shared-channel cross-covariance
$\mathbf{R}_{\mathbf{y}_q\mathring{\mathbf{y}}_q}\mathring{\mathbf{E}}_q$ under
`WASNModel.DiscoveryNonDegen` and `hIdeal`, implying
$\overline{\mathbf{P}}_q = \overline{\mathbf{P}}_q^{\mathrm{ideal}} \mathbf{X}_q$ for an
invertible $\bar{Q}_q \times \bar{Q}_q$ matrix $\mathbf{X}_q$ (repaired Section III.C
Eqs. (34)–(37) of `pd_dmwf2025.tex`). -/
theorem columnSpace_ryqRho_eq (hNonDegen : mod.DiscoveryNonDegen) (q : Fin K)
    (hIdeal : IsUnit ((reducedSharedSteering cfg mod.A mod.B q)ᴴ * idealSharedSel cfg q)) :
    ∃ X : Matrix (Fin (numShared cfg q)) (Fin (numShared cfg q)) ℂ,
      IsUnit X ∧
      mod.R_yq_rho q = (mod.R_yq_ycirc q * idealSharedSel cfg q) * X ∧
      mod.fusionMatrix q = mod.idealFusionMatrix q * X := by
  set A_id := (reducedSharedSteering cfg mod.A mod.B q)ᴴ * idealSharedSel cfg q
  set A_ds := ∑ k ∈ otherNodes K q,
    (reducedSharedSteeringAt cfg mod.A mod.B k q)ᴴ * discoverySel cfg k q
  have h1 : mod.R_yq_rho q = (mod.R_yq_ycirc q * idealSharedSel cfg q) * (A_id⁻¹ * A_ds) := by
    calc mod.R_yq_rho q
        = reducedSharedSteering cfg mod.A mod.B q * reducedLatCov mod q * A_ds :=
          R_yq_rho_eq_reduced mod q
      _ = reducedSharedSteering cfg mod.A mod.B q * reducedLatCov mod q *
            ((A_id * A_id⁻¹) * A_ds) := by
          rw [Matrix.mul_nonsing_inv _ (isUnit_det hIdeal), Matrix.one_mul]
      _ = (reducedSharedSteering cfg mod.A mod.B q * reducedLatCov mod q * A_id) *
            (A_id⁻¹ * A_ds) := by
          simp only [Matrix.mul_assoc]
      _ = (mod.R_yq_ycirc q * idealSharedSel cfg q) * (A_id⁻¹ * A_ds) := by
          rw [R_yq_ycirc_sel_eq_reduced mod q]
  refine ⟨A_id⁻¹ * A_ds, (isUnit_matrix_inv hIdeal).mul (hNonDegen q), h1, ?_⟩
  rw [fusionMatrix_def, idealFusionMatrix_def, h1]
  simp only [Matrix.mul_assoc]

private theorem R_yy_local_posDef (q : Fin K) : (mod.R_yy_local q).PosDef := by
  have h1 : (localSteering mod.A mod.B q * mod.R_xx_lat *
      (localSteering mod.A mod.B q)ᴴ).PosSemidef :=
    mod.R_xx_lat_posDef.posSemidef.mul_mul_conjTranspose_same _
  exact posSemidef_add_posDef h1 (mod.hSelfNoisePosDef q)

private theorem mulVec_injective_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsUnit M) : Function.Injective M.mulVec := by
  intro x y hxy
  have h := congrArg (M⁻¹).mulVec hxy
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_det hM), Matrix.one_mulVec, Matrix.one_mulVec] at h
  exact h

/-- Under `WASNModel.DiscoveryNonDegen`, each practical dMWF discovery fusion matrix
$\overline{\mathbf{P}}_q$ has full column rank (injective `.mulVec`). -/
theorem fusionMatrix_mulVec_injective (hNonDegen : mod.DiscoveryNonDegen) (q : Fin K) :
    Function.Injective (mod.fusionMatrix q).mulVec := by
  have hfac : mod.fusionMatrix q =
      (mod.R_yy_local q)⁻¹ * (reducedSharedSteering cfg mod.A mod.B q *
        (reducedLatCov mod q *
          ∑ k ∈ otherNodes K q,
            (reducedSharedSteeringAt cfg mod.A mod.B k q)ᴴ * discoverySel cfg k q)) := by
    rw [fusionMatrix_def, R_yq_rho_eq_reduced mod q]
    simp only [Matrix.mul_assoc]
  rw [hfac]
  have h1 : Function.Injective ((mod.R_yy_local q)⁻¹).mulVec :=
    mulVec_injective_of_isUnit (isUnit_matrix_inv (mod.R_yy_local_posDef q).isUnit)
  have h2 : Function.Injective (reducedSharedSteering cfg mod.A mod.B q).mulVec :=
    mod.hFullColRank q
  have h3 : Function.Injective (reducedLatCov mod q).mulVec :=
    mulVec_injective_of_isUnit (mod.reducedLatCov_posDef q).isUnit
  have h4 : Function.Injective
      (∑ k ∈ otherNodes K q,
        (reducedSharedSteeringAt cfg mod.A mod.B k q)ᴴ * discoverySel cfg k q).mulVec :=
    mulVec_injective_of_isUnit (hNonDegen q)
  have hcomp : Function.Injective
      (((mod.R_yy_local q)⁻¹).mulVec ∘
        ((reducedSharedSteering cfg mod.A mod.B q).mulVec ∘
          ((reducedLatCov mod q).mulVec ∘
            (∑ k ∈ otherNodes K q,
              (reducedSharedSteeringAt cfg mod.A mod.B k q)ᴴ *
                discoverySel cfg k q).mulVec))) :=
    h1.comp (h2.comp (h3.comp h4))
  intro x y hxy
  apply hcomp
  simpa [Function.comp_apply, Matrix.mulVec_mulVec] using hxy

end WASNModel

/-! ### Lemma 1: Fused-Signal Transformation Invariance -/

/-- Block-diagonal transformation on `ObsIdx cfg k` acting as the identity on the local sensor
block $\mathbb{C}^{M_k}$ and as $\mathbf{X}_q \in \mathbb{C}^{\bar{Q}_q \times \bar{Q}_q}$ on
each incoming fused-signal block $q \neq k$. -/
@[expose] def blockTransform (cfg : WASNConfig K) (k : Fin K)
    (X : ∀ q : Fin K, Matrix (Fin (numShared cfg q)) (Fin (numShared cfg q)) ℂ) :
    Matrix (ObsIdx cfg k) (ObsIdx cfg k) ℂ :=
  Matrix.of fun idx₁ idx₂ ↦
    match idx₁, idx₂ with
    | Sum.inl m₁, Sum.inl m₂ => if m₁ = m₂ then 1 else 0
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr _, Sum.inl _ => 0
    | Sum.inr ⟨q₁, r₁⟩, Sum.inr ⟨q₂, r₂⟩ =>
      if h : q₁ = q₂ then X q₂.1 (cast (by rw [h]) r₁) r₂ else 0

theorem blockTransform_def (cfg : WASNConfig K) (k : Fin K)
    (X : ∀ q : Fin K, Matrix (Fin (numShared cfg q)) (Fin (numShared cfg q)) ℂ) :
    blockTransform cfg k X =
      Matrix.of fun idx₁ idx₂ ↦
        match idx₁, idx₂ with
        | Sum.inl m₁, Sum.inl m₂ => if m₁ = m₂ then 1 else 0
        | Sum.inl _, Sum.inr _ => 0
        | Sum.inr _, Sum.inl _ => 0
        | Sum.inr ⟨q₁, r₁⟩, Sum.inr ⟨q₂, r₂⟩ =>
          if h : q₁ = q₂ then X q₂.1 (cast (by rw [h]) r₁) r₂ else 0 :=
  rfl

@[simp]
theorem blockTransform_apply_inl_inl (cfg : WASNConfig K) (k : Fin K)
    (X : ∀ q : Fin K, Matrix (Fin (numShared cfg q)) (Fin (numShared cfg q)) ℂ)
    (m₁ m₂ : Fin (cfg.M k)) :
    blockTransform cfg k X (Sum.inl m₁) (Sum.inl m₂) = if m₁ = m₂ then 1 else 0 := rfl

@[simp]
theorem blockTransform_apply_inl_inr (cfg : WASNConfig K) (k : Fin K)
    (X : ∀ q : Fin K, Matrix (Fin (numShared cfg q)) (Fin (numShared cfg q)) ℂ)
    (m₁ : Fin (cfg.M k)) (qr₂ : (q : {q : Fin K // q ≠ k}) × Fin (numShared cfg q.1)) :
    blockTransform cfg k X (Sum.inl m₁) (Sum.inr qr₂) = 0 := rfl

@[simp]
theorem blockTransform_apply_inr_inl (cfg : WASNConfig K) (k : Fin K)
    (X : ∀ q : Fin K, Matrix (Fin (numShared cfg q)) (Fin (numShared cfg q)) ℂ)
    (qr₁ : (q : {q : Fin K // q ≠ k}) × Fin (numShared cfg q.1)) (m₂ : Fin (cfg.M k)) :
    blockTransform cfg k X (Sum.inr qr₁) (Sum.inl m₂) = 0 := rfl

@[simp]
theorem blockTransform_apply_inr_inr (cfg : WASNConfig K) (k : Fin K)
    (X : ∀ q : Fin K, Matrix (Fin (numShared cfg q)) (Fin (numShared cfg q)) ℂ)
    (q₁ q₂ : {q : Fin K // q ≠ k})
    (r₁ : Fin (numShared cfg q₁.1)) (r₂ : Fin (numShared cfg q₂.1)) :
    blockTransform cfg k X (Sum.inr ⟨q₁, r₁⟩) (Sum.inr ⟨q₂, r₂⟩) =
      if h : q₁ = q₂ then X q₂.1 (cast (by rw [h]) r₁) r₂ else 0 := rfl

private theorem blockTransform_mul (cfg : WASNConfig K) (k : Fin K)
    (X Y : ∀ q : Fin K, Matrix (Fin (numShared cfg q)) (Fin (numShared cfg q)) ℂ) :
    blockTransform cfg k X * blockTransform cfg k Y =
      blockTransform cfg k (fun q ↦ X q * Y q) := by
  ext idx₁ idx₂
  cases idx₁ with
  | inl m₁ =>
    cases idx₂ with
    | inl m₂ => simp [Matrix.mul_apply, Fintype.sum_sum_type]
    | inr qr₂ => simp [Matrix.mul_apply, Fintype.sum_sum_type]
  | inr qr₁ =>
    rcases qr₁ with ⟨q₁, r₁⟩
    cases idx₂ with
    | inl m₂ => simp [Matrix.mul_apply, Fintype.sum_sum_type]
    | inr qr₂ =>
      rcases qr₂ with ⟨q₂, r₂⟩
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, blockTransform_apply_inr_inl,
        blockTransform_apply_inl_inr, mul_zero, Finset.sum_const_zero, zero_add,
        blockTransform_apply_inr_inr, Fintype.sum_sigma]
      split_ifs with hq
      · subst hq
        rw [Finset.sum_eq_single q₁]
        · simp
        · intro q' _ hq'
          simp [hq', Ne.symm hq']
        · intro hmem
          exact absurd (Finset.mem_univ q₁) hmem
      · apply Finset.sum_eq_zero
        intro q' _
        apply Finset.sum_eq_zero
        intro r' _
        split_ifs with h1 h2
        · exact absurd (h1.trans h2) hq
        · simp
        · simp
        · simp

private theorem blockTransform_one (cfg : WASNConfig K) (k : Fin K) :
    blockTransform cfg k (fun _ ↦ 1) = 1 := by
  ext idx₁ idx₂
  cases idx₁ with
  | inl m₁ =>
    cases idx₂ with
    | inl m₂ => simp [Matrix.one_apply]
    | inr qr₂ => simp
  | inr qr₁ =>
    rcases qr₁ with ⟨q₁, r₁⟩
    cases idx₂ with
    | inl m₂ => simp
    | inr qr₂ =>
      rcases qr₂ with ⟨q₂, r₂⟩
      simp only [blockTransform_apply_inr_inr, Matrix.one_apply]
      by_cases h1 : q₁ = q₂
      · subst h1
        simp [cast_eq]
      · have hne : (Sum.inr ⟨q₁, r₁⟩ : ObsIdx cfg k) ≠ Sum.inr ⟨q₂, r₂⟩ := fun h ↦
          h1 (congrArg Sigma.fst (Sum.inr.inj h))
        simp [h1, hne]

private theorem blockTransform_isUnit (cfg : WASNConfig K) (k : Fin K)
    {X : ∀ q : Fin K, Matrix (Fin (numShared cfg q)) (Fin (numShared cfg q)) ℂ}
    (hX : ∀ q, IsUnit (X q)) :
    IsUnit (blockTransform cfg k X) := by
  refine ⟨⟨blockTransform cfg k X, blockTransform cfg k (fun q ↦ (X q)⁻¹), ?_, ?_⟩, rfl⟩
  · rw [blockTransform_mul]
    have h : (fun q ↦ X q * (X q)⁻¹) = fun _ ↦ 1 := by
      ext1 q; exact Matrix.mul_nonsing_inv _ (WASNModel.isUnit_det (hX q))
    rw [h, blockTransform_one]
  · rw [blockTransform_mul]
    have h : (fun q ↦ (X q)⁻¹ * X q) = fun _ ↦ 1 := by
      ext1 q; exact Matrix.nonsing_inv_mul _ (WASNModel.isUnit_det (hX q))
    rw [h, blockTransform_one]

private theorem assembleEstFilter_def {cfg : WASNConfig K} {k : Fin K}
    (Wkk : Matrix (Fin (cfg.M k)) (Fin cfg.D) ℂ)
    (G : ∀ q : Fin K, q ≠ k → Matrix (Fin (numShared cfg q)) (Fin cfg.D) ℂ) :
    WASNModel.assembleEstFilter Wkk G =
      Matrix.of fun idx d ↦
        match idx with
        | Sum.inl m => Wkk m d
        | Sum.inr ⟨q, r⟩ => G q.1 q.2 r d := rfl

private theorem obsSignal_def {cfg : WASNConfig K} {mod : WASNModel cfg}
    {Ω : Type*} [MeasureTheory.MeasureSpace Ω] {μ : MeasureTheory.Measure Ω}
    (sig : SignalRealization mod Ω μ)
    (P : ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ)
    (k : Fin K) (ω : Ω) :
    sig.obsSignal P k ω = (liftMatrix cfg P k)ᴴ *ᵥ sig.centralSignal ω := rfl

private theorem applyCentralFilter_def {cfg : WASNConfig K} {mod : WASNModel cfg}
    {Ω : Type*} [MeasureTheory.MeasureSpace Ω] {μ : MeasureTheory.Measure Ω}
    (sig : SignalRealization mod Ω μ)
    (W : Matrix (SensorIdx cfg) (Fin cfg.D) ℂ) (ω : Ω) :
    sig.applyCentralFilter W ω = Wᴴ *ᵥ sig.centralSignal ω := rfl

private theorem applyEstFilter_def {cfg : WASNConfig K} {mod : WASNModel cfg}
    {Ω : Type*} [MeasureTheory.MeasureSpace Ω] {μ : MeasureTheory.Measure Ω}
    (sig : SignalRealization mod Ω μ)
    (P : ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ)
    {k : Fin K} (Wtilde : Matrix (ObsIdx cfg k) (Fin cfg.D) ℂ) (ω : Ω) :
    sig.applyEstFilter P Wtilde ω = Wtildeᴴ *ᵥ sig.obsSignal P k ω := rfl

private theorem blockTransform_mul_assembleEstFilter {cfg : WASNConfig K} {k : Fin K}
    (X : ∀ q : Fin K, Matrix (Fin (numShared cfg q)) (Fin (numShared cfg q)) ℂ)
    (Wkk : Matrix (Fin (cfg.M k)) (Fin cfg.D) ℂ)
    (G : ∀ q : Fin K, q ≠ k → Matrix (Fin (numShared cfg q)) (Fin cfg.D) ℂ) :
    blockTransform cfg k X * WASNModel.assembleEstFilter Wkk G =
      WASNModel.assembleEstFilter Wkk (fun q hqk ↦ X q * G q hqk) := by
  ext idx d
  cases idx with
  | inl m =>
    simp [assembleEstFilter_def, Matrix.mul_apply, Fintype.sum_sum_type]
  | inr qr =>
    rcases qr with ⟨q, r⟩
    simp only [assembleEstFilter_def, Matrix.mul_apply, Fintype.sum_sum_type,
      blockTransform_apply_inr_inl, zero_mul, Finset.sum_const_zero, zero_add,
      blockTransform_apply_inr_inr, Fintype.sum_sigma]
    rw [Finset.sum_eq_single q]
    · simp
    · intro q' _ hq'
      simp [Ne.symm hq']
    · intro hmem
      exact absurd (Finset.mem_univ q) hmem

/-- Right-multiplying each fusion matrix $\overline{\mathbf{P}}_q$ by $\mathbf{X}_q$ corresponds
to right-multiplying the network-wide lifting matrix $\mathbf{D}_k$ by the block-diagonal
transformation `blockTransform cfg k X`. -/
theorem liftMatrix_right_mul (cfg : WASNConfig K)
    (P : ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ)
    (X : ∀ q : Fin K, Matrix (Fin (numShared cfg q)) (Fin (numShared cfg q)) ℂ)
    (k : Fin K) :
    liftMatrix cfg (fun q ↦ P q * X q) k =
      liftMatrix cfg P k * blockTransform cfg k X := by
  ext ⟨k', m'⟩ idx
  cases idx with
  | inl m =>
    simp [liftMatrix_apply_inl, Matrix.mul_apply, Fintype.sum_sum_type]
  | inr qr =>
    rcases qr with ⟨q, r⟩
    simp only [liftMatrix_apply_inr, Matrix.mul_apply, Fintype.sum_sum_type,
      blockTransform_apply_inl_inr, mul_zero, Finset.sum_const_zero, zero_add,
      blockTransform_apply_inr_inr, Fintype.sum_sigma]
    rw [Finset.sum_eq_single q]
    · simp only [↓reduceDIte, cast_eq]
      split_ifs with hk
      · subst hk
        simp
      · simp
    · intro q' _ hq'
      simp [hq']
    · intro hmem
      exact absurd (Finset.mem_univ q) hmem

/-- Lemma 1 (filter compensation): if $\overline{\mathbf{P}}_q' = \overline{\mathbf{P}}_q
\mathbf{X}_q$ with $\mathbf{X}_q$ invertible for every $q$, setting
$\mathbf{G}_{kq}' = \mathbf{X}_q^{-1} \mathbf{G}_{kq}$ leaves the equivalent network-wide filter
and desired-signal estimate unchanged. -/
theorem lemma1_filter_compensation {cfg : WASNConfig K} {mod : WASNModel cfg}
    (P : ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ)
    (X : ∀ q : Fin K, Matrix (Fin (numShared cfg q)) (Fin (numShared cfg q)) ℂ)
    (hX : ∀ q, IsUnit (X q))
    {k : Fin K}
    (Wkk : Matrix (Fin (cfg.M k)) (Fin cfg.D) ℂ)
    (G : ∀ q : Fin K, q ≠ k → Matrix (Fin (numShared cfg q)) (Fin cfg.D) ℂ) :
    liftMatrix cfg (fun q ↦ P q * X q) k *
        WASNModel.assembleEstFilter Wkk (fun q hqk ↦ (X q)⁻¹ * G q hqk) =
      liftMatrix cfg P k * WASNModel.assembleEstFilter Wkk G ∧
    ∀ {Ω : Type*} [MeasureTheory.MeasureSpace Ω] {μ : MeasureTheory.Measure Ω}
      (sig : SignalRealization mod Ω μ) (ω : Ω),
      sig.applyEstFilter (fun q ↦ P q * X q)
          (WASNModel.assembleEstFilter Wkk (fun q hqk ↦ (X q)⁻¹ * G q hqk)) ω =
        sig.applyEstFilter P (WASNModel.assembleEstFilter Wkk G) ω := by
  have hfilt :
      liftMatrix cfg (fun q ↦ P q * X q) k *
          WASNModel.assembleEstFilter Wkk (fun q hqk ↦ (X q)⁻¹ * G q hqk) =
        liftMatrix cfg P k * WASNModel.assembleEstFilter Wkk G := by
    rw [liftMatrix_right_mul, Matrix.mul_assoc, blockTransform_mul_assembleEstFilter]
    congr 2
    ext1 q; ext1 hqk
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (WASNModel.isUnit_det (hX q)),
      Matrix.one_mul]
  refine ⟨hfilt, fun sig ω ↦ ?_⟩
  simp only [applyEstFilter_def, obsSignal_def,
    Matrix.mulVec_mulVec, ← Matrix.conjTranspose_mul]
  rw [hfilt]

namespace WASNModel

variable {cfg : WASNConfig K} (mod : WASNModel cfg)

private theorem R_yy_posDef : mod.R_yy.PosDef := by
  have hs : mod.R_ss_lat.PosDef := by
    refine Matrix.PosDef.diagonal fun s ↦ ?_
    rw [Complex.lt_def]
    simp [mod.hSpeechPower s]
  have hn : mod.R_nn_lat.PosDef := by
    refine Matrix.PosDef.diagonal fun n ↦ ?_
    rw [Complex.lt_def]
    simp [mod.hNoisePower n]
  have hss : mod.R_ss.PosSemidef := hs.posSemidef.mul_mul_conjTranspose_same _
  have hnn : mod.R_nn.PosSemidef := hn.posSemidef.mul_mul_conjTranspose_same _
  have hvv : mod.R_vv.PosDef := posDef_blockDiagonal' mod.hSelfNoisePosDef
  rw [R_yy_def]
  exact posSemidef_add_posDef (hss.add hnn) hvv

private theorem liftMatrix_mulVec_injective
    {P : ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ}
    (hP : ∀ q, Function.Injective (P q).mulVec) (k : Fin K) :
    Function.Injective (liftMatrix cfg P k).mulVec := by
  have hlin : ∀ v : ObsIdx cfg k → ℂ, (liftMatrix cfg P k).mulVec v = 0 → v = 0 := by
    intro v hv
    ext idx
    cases idx with
    | inl m =>
      have hkm := congr_fun hv ⟨k, m⟩
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, liftMatrix_apply_inl,
        Pi.zero_apply, ↓reduceDIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte] at hkm
      have hright :
          (∑ x : (q : {q : Fin K // q ≠ k}) × Fin (numShared cfg q.1),
            liftMatrix cfg P k ⟨k, m⟩ (Sum.inr x) * v (Sum.inr x)) = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        rw [liftMatrix_apply_inr, dite_eq_right (fun h ↦ absurd h (Ne.symm x.1.2)), zero_mul]
      rw [hright, add_zero] at hkm
      exact hkm
    | inr qr =>
      rcases qr with ⟨⟨q, hqk⟩, r⟩
      have hvec : (P q).mulVec (fun r' ↦ v (Sum.inr ⟨⟨q, hqk⟩, r'⟩)) = 0 := by
        ext m
        have hqm := congr_fun hv ⟨q, m⟩
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.zero_apply] at hqm
        have hleft :
            (∑ x : Fin (cfg.M k),
              liftMatrix cfg P k ⟨q, m⟩ (Sum.inl x) * v (Sum.inl x)) = 0 := by
          apply Finset.sum_eq_zero
          intro x _
          rw [liftMatrix_apply_inl, dite_eq_right (fun h ↦ absurd h hqk), zero_mul]
        rw [hleft, zero_add, Fintype.sum_sigma] at hqm
        rw [Finset.sum_eq_single ⟨q, hqk⟩] at hqm
        · simp only [liftMatrix_apply_inr, ↓reduceDIte] at hqm
          exact hqm
        · intro q' _ hq'
          have hne : q ≠ q'.1 := fun h ↦ hq' (Subtype.ext h.symm)
          apply Finset.sum_eq_zero
          intro r' _
          rw [liftMatrix_apply_inr, dite_eq_right (fun h ↦ absurd h hne), zero_mul]
        · intro hmem
          exact absurd (Finset.mem_univ (⟨q, hqk⟩ : {q' : Fin K // q' ≠ k})) hmem
      have hzero : (fun r' ↦ v (Sum.inr ⟨⟨q, hqk⟩, r'⟩)) = 0 :=
        hP q (hvec.trans (Matrix.mulVec_zero (P q)).symm)
      exact congr_fun hzero r
  intro v₁ v₂ h12
  have hdiff : (liftMatrix cfg P k).mulVec (v₁ - v₂) = 0 := by
    rw [Matrix.mulVec_sub, h12, sub_self]
  exact sub_eq_zero.mp (hlin (v₁ - v₂) hdiff)

private theorem R_ytilde_ytilde_isUnit
    {P : ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ}
    (hP : ∀ q, Function.Injective (P q).mulVec) (k : Fin K) :
    IsUnit (mod.R_ytilde_ytilde P k) := by
  have hpos : (mod.R_ytilde_ytilde P k).PosDef :=
    mod.R_yy_posDef.conjTranspose_mul_mul_same (liftMatrix_mulVec_injective hP k)
  exact hpos.isUnit

/-- Lemma 1 (LMMSE optimality invariance): if $\mathbf{X}_q$ is invertible for every $q$ and
each $\overline{\mathbf{P}}_q$ has full column rank, the optimal dMWF network-wide filter and
desired-signal estimate are invariant under $\overline{\mathbf{P}}_q \mapsto
\overline{\mathbf{P}}_q \mathbf{X}_q$. -/
theorem lemma1_dmwf_lmmse_invariance
    (P : ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ)
    (X : ∀ q : Fin K, Matrix (Fin (numShared cfg q)) (Fin (numShared cfg q)) ℂ)
    (hX : ∀ q, IsUnit (X q))
    (hP : ∀ q, Function.Injective (P q).mulVec)
    (k : Fin K) :
    mod.networkWideFilter (fun q ↦ P q * X q) k = mod.networkWideFilter P k ∧
    (∀ {Ω : Type*} [MeasureTheory.MeasureSpace Ω] {μ : MeasureTheory.Measure Ω}
      (sig : SignalRealization mod Ω μ) (ω : Ω),
      sig.applyEstFilter (fun q ↦ P q * X q)
          (mod.dmwfEstFilter (fun q ↦ P q * X q) k) ω =
        sig.applyEstFilter P (mod.dmwfEstFilter P k) ω) ∧
    IsUnit (mod.R_ytilde_ytilde P k) := by
  have hT : IsUnit (blockTransform cfg k X) := blockTransform_isUnit cfg k hX
  have hTH : IsUnit (blockTransform cfg k X)ᴴ := isUnit_conjTranspose hT
  have hR' : mod.R_ytilde_ytilde (fun q ↦ P q * X q) k =
      (blockTransform cfg k X)ᴴ * mod.R_ytilde_ytilde P k * blockTransform cfg k X := by
    simp only [R_ytilde_ytilde_def, liftMatrix_right_mul, Matrix.conjTranspose_mul,
      Matrix.mul_assoc]
  have hd' : mod.R_ytilde_d (fun q ↦ P q * X q) k =
      (blockTransform cfg k X)ᴴ * mod.R_ytilde_d P k := by
    simp only [R_ytilde_d_def, liftMatrix_right_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hWtilde : mod.dmwfEstFilter (fun q ↦ P q * X q) k =
      (blockTransform cfg k X)⁻¹ * mod.dmwfEstFilter P k := by
    rw [dmwfEstFilter_def, hR', hd', Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    calc (blockTransform cfg k X)⁻¹ *
            ((mod.R_ytilde_ytilde P k)⁻¹ * (blockTransform cfg k X)ᴴ⁻¹) *
            ((blockTransform cfg k X)ᴴ * mod.R_ytilde_d P k)
        = (blockTransform cfg k X)⁻¹ *
            ((mod.R_ytilde_ytilde P k)⁻¹ *
              ((blockTransform cfg k X)ᴴ⁻¹ * (blockTransform cfg k X)ᴴ)) *
            mod.R_ytilde_d P k := by
          simp only [Matrix.mul_assoc]
      _ = (blockTransform cfg k X)⁻¹ * (mod.R_ytilde_ytilde P k)⁻¹ * mod.R_ytilde_d P k := by
          rw [Matrix.nonsing_inv_mul _ (isUnit_det hTH), Matrix.mul_one]
      _ = (blockTransform cfg k X)⁻¹ * mod.dmwfEstFilter P k := by
          rw [dmwfEstFilter_def, Matrix.mul_assoc]
  have hnw : mod.networkWideFilter (fun q ↦ P q * X q) k = mod.networkWideFilter P k := by
    rw [networkWideFilter_def, liftMatrix_right_mul, hWtilde,
      ← Matrix.mul_assoc (liftMatrix cfg P k * blockTransform cfg k X),
      Matrix.mul_assoc (liftMatrix cfg P k),
      Matrix.mul_nonsing_inv _ (isUnit_det hT), Matrix.mul_one, networkWideFilter_def]
  refine ⟨hnw, fun sig ω ↦ ?_, mod.R_ytilde_ytilde_isUnit hP k⟩
  have heq : ∀ (P₀ : ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ),
      sig.applyEstFilter P₀ (mod.dmwfEstFilter P₀ k) ω =
        sig.applyCentralFilter (mod.networkWideFilter P₀ k) ω := by
    intro P₀
    simp only [applyEstFilter_def, obsSignal_def,
      applyCentralFilter_def, networkWideFilter_def, Matrix.mulVec_mulVec,
      Matrix.conjTranspose_mul]
  rw [heq, heq, hnw]

/-! ### Reduced-Bandwidth Discovery Extension -/

/-- Reduced-bandwidth discovery cross-covariance matrix
$\mathbf{R}_{\mathbf{y}_q\boldsymbol{\rho}_q^{\star}} \in
\mathbb{C}^{M_q \times \bar{Q}_q}$ formed from $Q_{kq}$-channel reduced discovery vectors
$\bar{\mathbf{y}}_{k \to q}^{\mathrm{red}}$ zero- or transform-padded to dimension $\bar{Q}_q$. -/
@[expose] def reducedDiscoveryCrossCov
    (pad : ∀ k q : Fin K,
      Matrix (Fin (numShared cfg q - numJointObs cfg k q)) (Fin (numJointObs cfg k q)) ℂ)
    (q : Fin K) : Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ :=
  ∑ k ∈ otherNodes K q,
    sharedLocalSteering cfg mod.A mod.B q * mod.R_xx_lat *
      (sharedLocalSteering cfg mod.A mod.B k)ᴴ *
      reducedDiscoverySel cfg k q *
      (extendedDiscoveryPad cfg k q (pad k q))ᴴ

theorem reducedDiscoveryCrossCov_def
    (pad : ∀ k q : Fin K,
      Matrix (Fin (numShared cfg q - numJointObs cfg k q)) (Fin (numJointObs cfg k q)) ℂ)
    (q : Fin K) :
    mod.reducedDiscoveryCrossCov pad q =
      ∑ k ∈ otherNodes K q,
        sharedLocalSteering cfg mod.A mod.B q * mod.R_xx_lat *
          (sharedLocalSteering cfg mod.A mod.B k)ᴴ *
          reducedDiscoverySel cfg k q *
          (extendedDiscoveryPad cfg k q (pad k q))ᴴ :=
  rfl

/-- Padded reduced-bandwidth discovery fusion matrix
$\overline{\mathbf{P}}_q^{\star} =
\mathbf{R}_{\mathbf{y}_q\mathbf{y}_q}^{-1}
\mathbf{R}_{\mathbf{y}_q\boldsymbol{\rho}_q^{\star}}$ at node $q$. -/
noncomputable def reducedDiscoveryFusionMatrix
    (pad : ∀ k q : Fin K,
      Matrix (Fin (numShared cfg q - numJointObs cfg k q)) (Fin (numJointObs cfg k q)) ℂ)
    (q : Fin K) : Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ :=
  (mod.R_yy_local q)⁻¹ * mod.reducedDiscoveryCrossCov pad q

/-- Factorization of the reduced-bandwidth discovery cross-covariance through
$\underline{\mathring{\mathbf{C}}}_q
\underline{\mathring{\mathbf{R}}}_{\mathbf{xx},q}^{\mathrm{lat}}$, showing that whenever the
reduced discovery sum matrix is invertible, $\overline{\mathbf{P}}_q^{\star} =
\overline{\mathbf{P}}_q \mathbf{Y}_q$ for an invertible $\mathbf{Y}_q$, preserving LMMSE
optimality by Lemma 1. -/
theorem reducedDiscoveryCrossCov_factor
    (pad : ∀ k q : Fin K,
      Matrix (Fin (numShared cfg q - numJointObs cfg k q)) (Fin (numJointObs cfg k q)) ℂ)
    (q : Fin K) :
    mod.reducedDiscoveryCrossCov pad q =
      reducedSharedSteering cfg mod.A mod.B q * reducedLatCov mod q *
        (∑ k ∈ otherNodes K q,
          (reducedSharedSteeringAt cfg mod.A mod.B k q)ᴴ *
            reducedDiscoverySel cfg k q *
            (extendedDiscoveryPad cfg k q (pad k q))ᴴ) := by
  rw [reducedDiscoveryCrossCov, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [shared_mul_R_xx_lat_mul_shared_conjTranspose mod q k]
  simp only [Matrix.mul_assoc]

/-- When both the full-discovery and reduced-bandwidth discovery sums are invertible at every node,
the padded fusion matrices $\overline{\mathbf{P}}_q^{\star}$ differ from $\overline{\mathbf{P}}_q$
by invertible right-multipliers $\mathbf{Y}_q$ and yield the identical network-wide LMMSE filter
and desired-signal estimate. -/
theorem reducedDiscovery_invariance
    (hNonDegen : mod.DiscoveryNonDegen)
    (pad : ∀ k q : Fin K,
      Matrix (Fin (numShared cfg q - numJointObs cfg k q)) (Fin (numJointObs cfg k q)) ℂ)
    (hRed : ∀ q : Fin K,
      IsUnit (∑ k ∈ otherNodes K q,
        (reducedSharedSteeringAt cfg mod.A mod.B k q)ᴴ *
          reducedDiscoverySel cfg k q *
          (extendedDiscoveryPad cfg k q (pad k q))ᴴ)) :
    (∀ q : Fin K, ∃ Y : Matrix (Fin (numShared cfg q)) (Fin (numShared cfg q)) ℂ,
      IsUnit Y ∧
      mod.reducedDiscoveryFusionMatrix pad q = mod.fusionMatrix q * Y) ∧
    (∀ k : Fin K,
      mod.networkWideFilter (mod.reducedDiscoveryFusionMatrix pad) k =
        mod.networkWideFilter mod.fusionMatrix k) ∧
    (∀ (k : Fin K) {Ω : Type*} [MeasureTheory.MeasureSpace Ω] {μ : MeasureTheory.Measure Ω}
      (sig : SignalRealization mod Ω μ) (ω : Ω),
      sig.applyEstFilter (mod.reducedDiscoveryFusionMatrix pad)
          (mod.dmwfEstFilter (mod.reducedDiscoveryFusionMatrix pad) k) ω =
        sig.applyEstFilter mod.fusionMatrix (mod.dmwfEstFilter mod.fusionMatrix k) ω) := by
  have hY : ∀ q : Fin K, ∃ Y : Matrix (Fin (numShared cfg q)) (Fin (numShared cfg q)) ℂ,
      IsUnit Y ∧ mod.reducedDiscoveryFusionMatrix pad q = mod.fusionMatrix q * Y := by
    intro q
    set S_ds := ∑ k ∈ otherNodes K q,
      (reducedSharedSteeringAt cfg mod.A mod.B k q)ᴴ * discoverySel cfg k q
    set S_rd := ∑ k ∈ otherNodes K q,
      (reducedSharedSteeringAt cfg mod.A mod.B k q)ᴴ *
        reducedDiscoverySel cfg k q *
        (extendedDiscoveryPad cfg k q (pad k q))ᴴ
    have hcov : mod.reducedDiscoveryCrossCov pad q = mod.R_yq_rho q * (S_ds⁻¹ * S_rd) := by
      calc mod.reducedDiscoveryCrossCov pad q
          = reducedSharedSteering cfg mod.A mod.B q * reducedLatCov mod q * S_rd :=
            reducedDiscoveryCrossCov_factor mod pad q
        _ = reducedSharedSteering cfg mod.A mod.B q * reducedLatCov mod q *
              ((S_ds * S_ds⁻¹) * S_rd) := by
            rw [Matrix.mul_nonsing_inv _ (isUnit_det (hNonDegen q)), Matrix.one_mul]
        _ = (reducedSharedSteering cfg mod.A mod.B q * reducedLatCov mod q * S_ds) *
              (S_ds⁻¹ * S_rd) := by
            simp only [Matrix.mul_assoc]
        _ = mod.R_yq_rho q * (S_ds⁻¹ * S_rd) := by
            rw [R_yq_rho_eq_reduced mod q]
    refine ⟨S_ds⁻¹ * S_rd, (isUnit_matrix_inv (hNonDegen q)).mul (hRed q), ?_⟩
    rw [reducedDiscoveryFusionMatrix, fusionMatrix_def, hcov, Matrix.mul_assoc]
  choose Y hYUnit hYEq using hY
  have hfun : mod.reducedDiscoveryFusionMatrix pad = fun q ↦ mod.fusionMatrix q * Y q := by
    ext1 q; exact hYEq q
  refine ⟨fun q ↦ ⟨Y q, hYUnit q, hYEq q⟩, fun k ↦ ?_, fun k {Ω} _ {μ} sig ω ↦ ?_⟩
  · rw [hfun]
    exact (mod.lemma1_dmwf_lmmse_invariance.{0} mod.fusionMatrix Y hYUnit
      (mod.fusionMatrix_mulVec_injective hNonDegen) k).1
  · simp only [hfun]
    exact (mod.lemma1_dmwf_lmmse_invariance mod.fusionMatrix Y hYUnit
      (mod.fusionMatrix_mulVec_injective hNonDegen) k).2.1 sig ω

end WASNModel

end Papers.arxiv_2603_09735
